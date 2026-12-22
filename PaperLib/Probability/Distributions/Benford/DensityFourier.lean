module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Fourier Density Bounds, Unimodal Periodization, and $C^1$ Pushforwards

Reusable Fourier-analytic bounds for probability densities on $[0, 1)$, mantissa change-of-variables
estimates on $[1, b)$, additive and multiplicative periodization bounds for unimodal densities,
$C^1$ pushforward absolute continuity with countable critical sets, and exact unit-modulus
characterizations for periodic additive characters.

## Main declarations

- **Density bounds on `[0, 1)`**: `norm_integral_stdExp_le_sinc_of_density_le`,
  `norm_integral_stdExp_le_sqrt_one_sub_inv_sq_of_density_le`,
  `norm_integral_stdExp_le_sqrt_one_sub_inv_four_sq_of_density_le`,
  `norm_integral_stdExp_le_sinc`, `norm_integral_stdExp_le_sqrt_one_sub_inv_sq`,
  `norm_integral_stdExp_le_sqrt_one_sub_inv_four_sq`,
  `norm_integral_stdExp_le_one_sub_of_density_ge`.
- **Mantissa change of variables (`[1, b)` ↔ `[0, 1)`)**: `mantissaLogDensity`,
  `integral_mantissaLogDensity_Ico`, `mantissaLogDensity_le_of_le`, `le_mantissaLogDensity_of_le`,
  `integral_stdExp_logb_Ico_eq_mantissaLogDensity`,
  `norm_integral_stdExp_logb_le_sinc_of_mantissa_density_le`,
  `norm_integral_stdExp_logb_le_sqrt_one_sub_inv_sq_of_mantissa_density_le`,
  `norm_integral_stdExp_logb_le_of_mantissa_density_le`,
  `norm_integral_stdExp_logb_le_of_mantissa_density_ge`.
- **Unimodal periodization**: `IsUnimodalAt`, `IsUnimodalDensity`, `periodizedDensity`,
  `mantissaPeriodizedDensity`, `summable_int_add_of_isUnimodalAt`,
  `periodizedDensity_le_one_add_two_mul`, `integral_periodizedDensity_Ico`,
  `integral_stdExp_eq_integral_periodizedDensity`, `norm_integral_stdExp_le_of_isUnimodalAt`,
  `summable_mantissaPeriodized_of_isUnimodalAt`, `mantissaPeriodizedDensity_le_of_mode_le_zpow`,
  `mantissaPeriodizedDensity_le_of_mode_pos`, `mantissaPeriodizedDensity_le_of_mode_nonpos`,
  `integral_mantissaPeriodizedDensity_Ico`,
  `integral_stdExp_logb_eq_integral_mantissaPeriodizedDensity`.
- **$C^1$ AC & unit modulus**: `absolutelyContinuous_map_of_contDiff_countable_critical`,
  `absolutelyContinuous_map_of_contDiff_finite_critical`, `integral_stdExp_eq_one_iff`,
  `norm_integral_stdExp_eq_one_iff`, `norm_integral_stdExp_lt_one_of_ac`,
  `norm_integral_stdExp_logb_lt_one_of_ac`.
-/

public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Sharp upper Fourier bounds for bounded densities on `[0, 1)` -/

private lemma integrableOn_of_integral_eq_one {s : Set ℝ} {p : ℝ → ℝ}
    (hp : ∫ x in s, p x = 1) : IntegrableOn p s volume := by
  by_contra h; linarith [integral_undef h]

private lemma integrable_ofReal_mul_stdExp {μ : Measure ℝ} {p : ℝ → ℝ}
    (hp : Integrable p μ) (h : ℤ) :
    Integrable (fun x : ℝ ↦ (p x : ℂ) * CircleMethod.stdExp ((h : ℝ) * x)) μ :=
  Integrable.mono' hp.norm
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hp.1).mul (by fun_prop))
    (ae_of_all _ fun x ↦ by simp [Complex.norm_real, CircleMethod.norm_stdExp])

private lemma one_le_of_density_le {p : ℝ → ℝ} {a : ℝ}
    (hp_int : ∫ x in Ico (0 : ℝ) 1, p x = 1)
    (hp_le : ∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)), p x ≤ a) : 1 ≤ a := by
  have hmono := integral_mono_ae (integrableOn_of_integral_eq_one hp_int)
    (integrableOn_const (by simp)) hp_le
  rw [hp_int, setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ico] at hmono
  simpa using hmono

private lemma bathtub_le_of_density_le {s B : Set ℝ} {p f : ℝ → ℝ} {a L : ℝ}
    (hs : MeasurableSet s) (hB : MeasurableSet B) (hBs : B ⊆ s) (hs_fin : volume s ≠ ⊤)
    (hp_int : ∫ x in s, p x = 1)
    (hp_bound : ∀ᵐ x ∂(volume.restrict s), 0 ≤ p x ∧ p x ≤ a)
    (hvol : a * volume.real B = 1) (hf_int : IntegrableOn f s volume)
    (hpf_int : IntegrableOn (fun x ↦ p x * f x) s volume)
    (hge : ∀ x ∈ B, L ≤ f x) (hle : ∀ x ∈ s \ B, f x ≤ L) :
    ∫ x in s, p x * f x ≤ ∫ x in B, a * f x := by
  have hp_i := integrableOn_of_integral_eq_one hp_int
  have hD : MeasurableSet (s \ B) := hs.diff hB
  have ha_B : IntegrableOn (fun _ : ℝ ↦ a) B volume :=
    integrableOn_const (by simp [ne_top_of_le_ne_top hs_fin (measure_mono hBs)])
  have hsplit : ∀ {q : ℝ → ℝ}, IntegrableOn q s volume →
      ∫ x in s, q x = (∫ x in B, q x) + ∫ x in s \ B, q x := fun hq ↦ by
    conv_lhs => rw [← union_sdiff_cancel hBs]
    exact setIntegral_union disjoint_sdiff_self_right hD (hq.mono_set hBs)
      (hq.mono_set sdiff_subset)
  have h1 : ∫ x in s \ B, p x * f x ≤ (∫ x in s \ B, p x) * L := by
    rw [← integral_mul_const]
    refine integral_mono_ae (hpf_int.mono_set sdiff_subset)
      ((hp_i.mono_set sdiff_subset).mul_const L) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset hp_bound,
      ae_restrict_mem hD] with x hx hxD using mul_le_mul_of_nonneg_left (hle x hxD) hx.1
  have h2 : (a * volume.real B - ∫ x in B, p x) * L ≤
      (∫ x in B, a * f x) - ∫ x in B, p x * f x := by
    rw [show (a * volume.real B - ∫ x in B, p x) * L = ∫ x in B, (a - p x) * L by
        rw [integral_mul_const, integral_sub ha_B (hp_i.mono_set hBs), setIntegral_const,
          smul_eq_mul, mul_comm a],
      show (∫ x in B, a * f x) - ∫ x in B, p x * f x = ∫ x in B, (a - p x) * f x by
        rw [← integral_sub ((hf_int.mono_set hBs).const_mul a) (hpf_int.mono_set hBs)]
        exact setIntegral_congr_fun hB (fun _ _ ↦ by ring)]
    refine integral_mono_ae ((ha_B.sub (hp_i.mono_set hBs)).mul_const L)
      ((((hf_int.mono_set hBs).const_mul a).sub (hpf_int.mono_set hBs)).congr
        (ae_of_all _ fun _ ↦ by simp [sub_mul])) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hBs hp_bound,
      ae_restrict_mem hB] with x hx hxB using mul_le_mul_of_nonneg_left (hge x hxB)
        (sub_nonneg.mpr hx.2)
  have hL : (a * volume.real B - ∫ x in B, p x) * L = (∫ x in s \ B, p x) * L := by
    congr 1; linarith [hsplit hp_i]
  linarith [hsplit hpf_int]

private lemma integral_periodic_mul_add_Ico {g : ℝ → ℝ} (hg : Function.Periodic g 1)
    (hg_int : ∀ t₁ t₂ : ℝ, IntervalIntegrable g volume t₁ t₂) {h : ℤ} (hh : h ≠ 0) (φ : ℝ) :
    ∫ x in Ico (0 : ℝ) 1, g ((h : ℝ) * x + φ) = ∫ u in (-1 / 2 : ℝ)..(1 / 2), g u := by
  have hh_r : (h : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hh
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_add g hh_r φ]
  simp only [mul_zero, zero_add, mul_one, smul_eq_mul]
  have hper := hg.intervalIntegral_add_zsmul_eq h φ hg_int
  simp only [zsmul_eq_mul, mul_one] at hper
  rw [show (h : ℝ) + φ = φ + (h : ℝ) by ring, hper,
    show (h : ℝ)⁻¹ * ((h : ℝ) * ∫ x in φ..φ + 1, g x) = ∫ x in φ..φ + 1, g x by field_simp [hh_r]]
  simpa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using hg.intervalIntegral_add_eq φ (-1 / 2)

private lemma cos_levelSet_integral_eq {θ α : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ Real.pi)
    {h : ℤ} (hh : h ≠ 0) {q : ℝ → ℝ} (hq_per : Function.Periodic q 1)
    (hq_meas : Measurable q) (hq_bd : ∀ u, |q u| ≤ 1) :
    let B : Set ℝ := {x ∈ Ico (0 : ℝ) 1 | Real.cos θ ≤ Real.cos (2 * Real.pi * (h : ℝ) * x + α)}
    ∫ x in B, q ((h : ℝ) * x + α / (2 * Real.pi)) =
      ∫ u in (-(θ / (2 * Real.pi)))..(θ / (2 * Real.pi)), q u := by
  intro B
  set φ : ℝ := α / (2 * Real.pi); set δ : ℝ := θ / (2 * Real.pi)
  set S : Set ℝ := {u : ℝ | Real.cos θ ≤ Real.cos (2 * Real.pi * u)}
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi_δ : 2 * Real.pi * δ = θ := by simp only [δ]; field_simp [hpi.ne']
  have hδ_le : δ ≤ 1 / 2 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
  have hB_eq : B = Ico (0 : ℝ) 1 ∩ {x : ℝ | (h : ℝ) * x + φ ∈ S} := by
    ext x; simp only [B, S, mem_ofPred_eq, mem_inter_iff]
    rw [show 2 * Real.pi * ((h : ℝ) * x + φ) = 2 * Real.pi * (h : ℝ) * x + α by
      simp only [φ]; field_simp [hpi.ne']]
  have hS_per : ∀ u : ℝ, (u + 1 ∈ S ↔ u ∈ S) := fun u ↦ by
    simp only [S, mem_ofPred_eq,
      show 2 * Real.pi * (u + 1) = 2 * Real.pi * u + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have hS_Icc : ∀ u ∈ Icc (-1 / 2 : ℝ) (1 / 2), u ∈ S ↔ u ∈ Icc (-δ) δ := fun u hu ↦ by
    simp only [S, mem_ofPred_eq, mem_Icc]
    have h1 : |2 * Real.pi * u| ≤ Real.pi := abs_le.mpr ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    rw [← Real.cos_abs (2 * Real.pi * u)]
    refine ⟨fun hle ↦ ?_, fun huδ ↦ Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, h1⟩
      ⟨hθ_pos.le, hθ_le⟩ (abs_le.mpr ⟨by nlinarith [huδ.1, h2pi_δ], by nlinarith [huδ.2, h2pi_δ]⟩)⟩
    have hle' : |2 * Real.pi * u| ≤ θ := not_lt.mp fun hgt ↦
      (not_le_of_gt (Real.strictAntiOn_cos ⟨hθ_pos.le, hθ_le⟩ ⟨abs_nonneg _, h1⟩ hgt)) hle
    rw [abs_le] at hle'; constructor <;> nlinarith [hle'.1, hle'.2, h2pi_δ]
  set g : ℝ → ℝ := S.indicator q
  have hg_per : Function.Periodic g 1 := fun u ↦ by
    by_cases hu : u ∈ S <;> simp [g, hu, (hS_per u).mpr, mt (hS_per u).mp, hq_per u]
  have hg_int : ∀ t₁ t₂ : ℝ, IntervalIntegrable g volume t₁ t₂ := fun _ _ ↦
    IntervalIntegrable.mono_fun' (g := fun _ ↦ (1 : ℝ)) intervalIntegrable_const
      (hq_meas.indicator hS_meas).aestronglyMeasurable
      (ae_of_all _ fun u ↦ by by_cases hu : u ∈ S <;> simp [g, hu, hq_bd u])
  have h1 : ∫ x in B, q ((h : ℝ) * x + φ) = ∫ x in Ico (0 : ℝ) 1, g ((h : ℝ) * x + φ) := by
    rw [← integral_indicator (hB_eq ▸ measurableSet_Ico.inter (hS_meas.preimage (by fun_prop))),
      ← integral_indicator measurableSet_Ico]
    congr 1; ext x
    by_cases hx : x ∈ Ico (0 : ℝ) 1
    · by_cases hmem : (h : ℝ) * x + φ ∈ S <;> simp [g, hx, hmem, hB_eq]
    · simp [hx, hB_eq]
  rw [h1, integral_periodic_mul_add_Ico hg_per hg_int hh φ]
  have heq : EqOn g ((Icc (-δ) δ).indicator q) (uIcc (-1 / 2 : ℝ) (1 / 2)) := fun u hu ↦ by
    rw [uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hu
    by_cases hmem : u ∈ Icc (-δ) δ <;> simp [g, (hS_Icc u hu).mpr, mt (hS_Icc u hu).mp, hmem]
  have hδ_pos : 0 < δ := div_pos hθ_pos (by positivity)
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_of_le (by norm_num),
    ← integral_Icc_eq_integral_Ioc, setIntegral_indicator measurableSet_Icc,
    inter_eq_right.mpr (Icc_subset_Icc (by linarith) hδ_le), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)]

private lemma cos_levelSet_volume_and_integral {θ α : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ Real.pi)
    {h : ℤ} (hh : h ≠ 0) :
    let B : Set ℝ := {x ∈ Ico (0 : ℝ) 1 | Real.cos θ ≤ Real.cos (2 * Real.pi * (h : ℝ) * x + α)}
    volume.real B = θ / Real.pi ∧
      ∫ x in B, Real.cos (2 * Real.pi * (h : ℝ) * x + α) = Real.sin θ / Real.pi := by
  intro B
  set δ : ℝ := θ / (2 * Real.pi)
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi_δ : 2 * Real.pi * δ = θ := by simp only [δ]; field_simp [hpi.ne']
  constructor
  · have h1 := cos_levelSet_integral_eq (α := α) hθ_pos hθ_le hh (q := fun _ ↦ (1 : ℝ))
      (fun _ ↦ rfl) measurable_const (fun _ ↦ by norm_num)
    simp only [setIntegral_const, smul_eq_mul, mul_one] at h1
    rw [h1, intervalIntegral.integral_const, smul_eq_mul, mul_one]; field_simp [hpi.ne']; ring
  · have h1 := cos_levelSet_integral_eq (α := α) hθ_pos hθ_le hh
      (q := fun u ↦ Real.cos (2 * Real.pi * u))
      (fun u ↦ by dsimp; rw [mul_add, mul_one, Real.cos_add_two_pi])
      (by fun_prop) (fun _ ↦ Real.abs_cos_le_one _)
    rw [show ∫ x in B, Real.cos (2 * Real.pi * (h : ℝ) * x + α) =
        ∫ x in B, Real.cos (2 * Real.pi * ((h : ℝ) * x + α / (2 * Real.pi))) by
        congr 1; ext x; congr 1; field_simp [hpi.ne'], h1]
    have hderiv : ∀ u ∈ uIcc (-δ) δ, HasDerivAt
        (fun t ↦ Real.sin (2 * Real.pi * t) / (2 * Real.pi)) (Real.cos (2 * Real.pi * u)) u :=
      fun u _ ↦ by
        have hd := ((Real.hasDerivAt_sin (2 * Real.pi * u)).comp u
          (by simpa using (hasDerivAt_id u).const_mul (2 * Real.pi))).div_const (2 * Real.pi)
        rwa [mul_div_cancel_right₀ _ (by positivity : 2 * Real.pi ≠ 0)] at hd
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun u ↦ Real.cos (2 * Real.pi * u)).intervalIntegrable _ _),
      show 2 * Real.pi * (-δ) = -θ by linarith, h2pi_δ, Real.sin_neg]
    field_simp [hpi.ne']; ring

private lemma sinc_le_sqrt_one_sub_inv_sq {a : ℝ} (ha : 1 ≤ a) :
    (a / Real.pi) * Real.sin (Real.pi / a) ≤ Real.sqrt (1 - 1 / a ^ 2) := by
  have ha_pos : 0 < a := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  set t : ℝ := Real.pi / (2 * a)
  have ht_pos : 0 < t := div_pos hpi (by positivity)
  have ht_le : t ≤ Real.pi / 2 := by
    rw [show t = Real.pi / (2 * a) from rfl, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  have hsin_eq : (a / Real.pi) * Real.sin (Real.pi / a) = (Real.sin t / t) * Real.cos t := by
    rw [show Real.pi / a = 2 * t by simp only [t]; field_simp [ha_pos.ne'], Real.sin_two_mul]
    simp only [t]; field_simp [ha_pos.ne', hpi.ne']
  have hcos_nn : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith, ht_le⟩
  have hsq : (1 / a) ^ 2 ≤ (Real.sin t) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    simpa [show 2 / Real.pi * t = 1 / a by simp only [t]; field_simp [ha_pos.ne', hpi.ne']] using
      Real.mul_le_sin ht_pos.le ht_le
  calc (a / Real.pi) * Real.sin (Real.pi / a)
      ≤ Real.cos t := by
        rw [hsin_eq]
        exact mul_le_of_le_one_left hcos_nn ((div_le_one ht_pos).mpr (Real.sin_le ht_pos.le))
    _ = Real.sqrt ((Real.cos t) ^ 2) := (Real.sqrt_sq hcos_nn).symm
    _ ≤ Real.sqrt (1 - 1 / a ^ 2) := Real.sqrt_le_sqrt (by
        rw [one_div, inv_pow, ← one_div] at hsq; linarith [Real.cos_sq' t])

section DensityUpperBounds
variable {p : ℝ → ℝ} {a : ℝ} (hp_int : ∫ x in Ico (0 : ℝ) 1, p x = 1)
  (hp_bound : ∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)), 0 ≤ p x ∧ p x ≤ a) {h : ℤ} (hh : h ≠ 0)
include hp_int hp_bound hh

/-- Sharp bathtub sinc bound on the Fourier coefficients of a bounded probability density on
$[0, 1)$: $\left|\int_0^1 p(x)\, e(h x)\, dx\right| \le \frac{a}{\pi} \sin(\pi / a)$. -/
theorem norm_integral_stdExp_le_sinc_of_density_le :
    ‖∫ x in Ico (0 : ℝ) 1, (p x : ℂ) * CircleMethod.stdExp ((h : ℝ) * x)‖ ≤
      (a / Real.pi) * Real.sin (Real.pi / a) := by
  have ha : 1 ≤ a := one_le_of_density_le hp_int (hp_bound.mono fun _ hx ↦ hx.2)
  have ha_pos : 0 < a := by linarith
  have hθ_pos : 0 < Real.pi / a := div_pos Real.pi_pos ha_pos
  have hθ_le : Real.pi / a ≤ Real.pi := div_le_self Real.pi_pos.le ha
  set I : ℂ := ∫ x in Ico (0 : ℝ) 1, (p x : ℂ) * CircleMethod.stdExp ((h : ℝ) * x)
  by_cases hI : I = 0
  · rw [hI, norm_zero]
    exact mul_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi hθ_pos.le hθ_le)
  have hp_i := integrableOn_of_integral_eq_one hp_int
  set u : ℂ := (‖I‖ : ℂ) / I
  have hu_eq : u = Complex.exp (((Complex.arg u : ℝ) : ℂ) * Complex.I) := by
    have hu_norm : ‖u‖ = 1 := by simp [u, div_self (norm_ne_zero_iff.mpr hI)]
    simpa [hu_norm] using (Complex.norm_mul_exp_arg_mul_I u).symm
  set α : ℝ := Complex.arg u
  have hnorm_eq : ‖I‖ = ∫ x in Ico (0 : ℝ) 1, p x * Real.cos (2 * Real.pi * (h : ℝ) * x + α) := by
    rw [← show (u * I).re = ‖I‖ by simp only [u]; field_simp [hI]; simp,
      ← integral_const_mul u, ← Complex.reCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm Complex.reCLM
        ((integrable_ofReal_mul_stdExp hp_i h).const_mul u)]
    refine setIntegral_congr_fun measurableSet_Ico fun x _ ↦ ?_
    have hexp : u * ((p x : ℂ) * CircleMethod.stdExp ((h : ℝ) * x)) =
        (p x : ℂ) * Complex.exp (((2 * Real.pi * (h : ℝ) * x + α : ℝ) : ℂ) * Complex.I) := by
      rw [hu_eq, CircleMethod.stdExp_def, mul_left_comm, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp only [Complex.reCLM_apply, hexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re]; ring
  set θ : ℝ := Real.pi / a
  set B : Set ℝ := {x ∈ Ico (0 : ℝ) 1 | Real.cos θ ≤ Real.cos (2 * Real.pi * (h : ℝ) * x + α)}
  have hcos_cont : Continuous fun x : ℝ ↦ Real.cos (2 * Real.pi * (h : ℝ) * x + α) := by fun_prop
  have ⟨hvolB, hintB⟩ := cos_levelSet_volume_and_integral (α := α) hθ_pos hθ_le hh
  rw [hnorm_eq]
  calc ∫ x in Ico (0 : ℝ) 1, p x * Real.cos (2 * Real.pi * (h : ℝ) * x + α)
      ≤ ∫ x in B, a * Real.cos (2 * Real.pi * (h : ℝ) * x + α) := by
        refine bathtub_le_of_density_le measurableSet_Ico
          (measurableSet_Ico.inter (isClosed_le continuous_const hcos_cont).measurableSet)
          (fun _ hx ↦ hx.1) (by simp) hp_int hp_bound ?_
          ((hcos_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self)
          (Integrable.mono' hp_i.norm (hp_i.1.mul (by fun_prop)) (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)))
          (fun _ hx ↦ hx.2) (fun x hx ↦ by by_contra hgt; exact hx.2 ⟨hx.1, (not_le.mp hgt).le⟩)
        rw [hvolB]; simp only [θ]; field_simp [ha_pos.ne', Real.pi_pos.ne']
    _ = a * ∫ x in B, Real.cos (2 * Real.pi * (h : ℝ) * x + α) := integral_const_mul _ _
    _ = (a / Real.pi) * Real.sin (Real.pi / a) := by rw [hintB]; simp only [θ]; ring

/-- Sharp square-root Fourier bound $\sqrt{1 - 1 / a^2}$ for a bounded probability density on
$[0, 1)$. -/
theorem norm_integral_stdExp_le_sqrt_one_sub_inv_sq_of_density_le :
    ‖∫ x in Ico (0 : ℝ) 1, (p x : ℂ) * CircleMethod.stdExp ((h : ℝ) * x)‖ ≤
      Real.sqrt (1 - 1 / a ^ 2) :=
  (norm_integral_stdExp_le_sinc_of_density_le hp_int hp_bound hh).trans
    (sinc_le_sqrt_one_sub_inv_sq (one_le_of_density_le hp_int (hp_bound.mono fun _ hx ↦ hx.2)))

/-- Standard square-root Fourier bound $\sqrt{1 - 1 / (4 a^2)}$ for a bounded probability density
on $[0, 1)$. -/
theorem norm_integral_stdExp_le_sqrt_one_sub_inv_four_sq_of_density_le :
    ‖∫ x in Ico (0 : ℝ) 1, (p x : ℂ) * CircleMethod.stdExp ((h : ℝ) * x)‖ ≤
      Real.sqrt (1 - 1 / (4 * a ^ 2)) := by
  have ha : 1 ≤ a := one_le_of_density_le hp_int (hp_bound.mono fun _ hx ↦ hx.2)
  refine (norm_integral_stdExp_le_sqrt_one_sub_inv_sq_of_density_le hp_int hp_bound hh).trans
    (Real.sqrt_le_sqrt ?_)
  have : 1 / (4 * a ^ 2) ≤ 1 / a ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith [show 0 < a ^ 2 by positivity]
  linarith

end DensityUpperBounds

section RandomVariable
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → ℝ} {p : ℝ → ℝ} {a : ℝ} (hZm : AEMeasurable Z P)
  (hZ : P.map Z = volume.withDensity (fun x ↦ ENNReal.ofReal ((Ico (0 : ℝ) 1).indicator p x)))
  (hp_meas : AEMeasurable p (volume.restrict (Ico (0 : ℝ) 1)))

include hZm hZ hp_meas

private lemma integral_stdExp_eq_setIntegral_of_map_eq_withDensity
    (hp_nn : ∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)), 0 ≤ p x) (h : ℤ) :
    (∫ x in Ico (0 : ℝ) 1, p x = 1) ∧
      ∫ ω, CircleMethod.stdExp ((h : ℝ) * Z ω) ∂P =
        ∫ x in Ico (0 : ℝ) 1, (p x : ℂ) * CircleMethod.stdExp ((h : ℝ) * x) := by
  set q : ℝ → ℝ := (Ico (0 : ℝ) 1).indicator p
  have hq_meas : AEMeasurable q volume := (aemeasurable_indicator_iff measurableSet_Ico).mpr hp_meas
  have hq_nn : 0 ≤ᵐ[volume] q := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ico).mp hp_nn] with x hx
    by_cases hmem : x ∈ Ico (0 : ℝ) 1 <;> simp [q, hmem, hx]
  have hprob : IsProbabilityMeasure (P.map Z) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hZm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  constructor
  · have h1 := TauCeti.MeasureTheory.integral_withDensity_ofReal (μ := volume) hq_meas hq_nn
      (fun _ : ℝ ↦ (1 : ℝ))
    rw [← hZ] at h1; simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
    rw [← integral_indicator measurableSet_Ico]; exact h1.symm
  · have hcont : Continuous (fun x : ℝ ↦ CircleMethod.stdExp ((h : ℝ) * x)) := by fun_prop
    rw [← integral_map hZm hcont.aestronglyMeasurable, hZ,
      TauCeti.MeasureTheory.integral_withDensity_ofReal hq_meas hq_nn,
      ← integral_indicator measurableSet_Ico]
    congr 1; ext x; by_cases hx : x ∈ Ico (0 : ℝ) 1 <;> simp [q, hx, Complex.real_smul]

section Bounds
variable (hp_bound : ∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)), 0 ≤ p x ∧ p x ≤ a)
  {h : ℤ} (hh : h ≠ 0)
include hp_bound hh

/-- Random-variable form of the sharp bathtub sinc Fourier bound on $[0, 1)$. -/
theorem norm_integral_stdExp_le_sinc :
    ‖∫ ω, CircleMethod.stdExp ((h : ℝ) * Z ω) ∂P‖ ≤ (a / Real.pi) * Real.sin (Real.pi / a) :=
  let ⟨h1, h2⟩ := integral_stdExp_eq_setIntegral_of_map_eq_withDensity
    hZm hZ hp_meas (hp_bound.mono fun _ hx ↦ hx.1) h
  h2 ▸ norm_integral_stdExp_le_sinc_of_density_le h1 hp_bound hh

/-- Random-variable form of the sharp square-root Fourier bound $\sqrt{1 - 1 / a^2}$. -/
theorem norm_integral_stdExp_le_sqrt_one_sub_inv_sq :
    ‖∫ ω, CircleMethod.stdExp ((h : ℝ) * Z ω) ∂P‖ ≤ Real.sqrt (1 - 1 / a ^ 2) :=
  let ⟨h1, h2⟩ := integral_stdExp_eq_setIntegral_of_map_eq_withDensity
    hZm hZ hp_meas (hp_bound.mono fun _ hx ↦ hx.1) h
  h2 ▸ norm_integral_stdExp_le_sqrt_one_sub_inv_sq_of_density_le h1 hp_bound hh

/-- Random-variable form of the Fourier bound $\sqrt{1 - 1 / (4 a^2)}$. -/
theorem norm_integral_stdExp_le_sqrt_one_sub_inv_four_sq :
    ‖∫ ω, CircleMethod.stdExp ((h : ℝ) * Z ω) ∂P‖ ≤ Real.sqrt (1 - 1 / (4 * a ^ 2)) :=
  let ⟨h1, h2⟩ := integral_stdExp_eq_setIntegral_of_map_eq_withDensity
    hZm hZ hp_meas (hp_bound.mono fun _ hx ↦ hx.1) h
  h2 ▸ norm_integral_stdExp_le_sqrt_one_sub_inv_four_sq_of_density_le h1 hp_bound hh

end Bounds
end RandomVariable

/-! ### Section 2: Lower Fourier bound for densities bounded below on `[0, 1)` -/

private lemma integral_Ico_stdExp_eq_zero {h : ℤ} (hh : h ≠ 0) :
    ∫ x in Ico (0 : ℝ) 1, CircleMethod.stdExp ((h : ℝ) * x) = 0 := by
  have hh_c : ((h : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Int.cast_ne_zero.mpr hh)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (h : ℝ)
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ ↦ CircleMethod.stdExp ((h : ℝ) * t) / c) (CircleMethod.stdExp ((h : ℝ) * x)) x :=
    fun x _ ↦ by
      have h3 := ((CircleMethod.hasDerivAt_stdExp ((h : ℝ) * x)).scomp x
        (by simpa using (hasDerivAt_id x).const_mul (h : ℝ))).div_const c
      rwa [show (h : ℝ) • (2 * (Real.pi : ℂ) * Complex.I * CircleMethod.stdExp ((h : ℝ) * x)) / c =
        CircleMethod.stdExp ((h : ℝ) * x) by
        simp only [c, Complex.real_smul]; field_simp [hh_c, hpi, Complex.I_ne_zero]] at h3
  have hcont : Continuous fun x : ℝ ↦ CircleMethod.stdExp ((h : ℝ) * x) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp [CircleMethod.stdExp_intCast]

/-- Fourier bound for densities bounded below on $[0, 1)$: if $p$ integrates to $1$ on $[0, 1)$
and $c \le p(x)$ almost everywhere on $[0, 1)$, then
$\left|\int_0^1 p(x)\, e(h x)\, dx\right| \le 1 - c$ for every nonzero integer $h$. -/
theorem norm_integral_stdExp_le_one_sub_of_density_ge {p : ℝ → ℝ} {c : ℝ}
    (hp_int : ∫ x in Ico (0 : ℝ) 1, p x = 1)
    (hp_ge : ∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)), c ≤ p x) {h : ℤ} (hh : h ≠ 0) :
    ‖∫ x in Ico (0 : ℝ) 1, (p x : ℂ) * CircleMethod.stdExp ((h : ℝ) * x)‖ ≤ 1 - c := by
  have hp_i := integrableOn_of_integral_eq_one hp_int
  have hdiff : ∫ x in Ico (0 : ℝ) 1, (p x : ℂ) * CircleMethod.stdExp ((h : ℝ) * x) =
      ∫ x in Ico (0 : ℝ) 1, ((p x - c : ℝ) : ℂ) * CircleMethod.stdExp ((h : ℝ) * x) := by
    rw [← sub_zero (∫ x in Ico (0 : ℝ) 1, (p x : ℂ) * CircleMethod.stdExp ((h : ℝ) * x)),
      ← show ∫ x in Ico (0 : ℝ) 1, (c : ℂ) * CircleMethod.stdExp ((h : ℝ) * x) = 0 by
        rw [integral_const_mul, integral_Ico_stdExp_eq_zero hh, mul_zero],
      ← integral_sub (integrable_ofReal_mul_stdExp hp_i h)
        (integrable_ofReal_mul_stdExp (integrableOn_const (by simp)) h)]
    exact setIntegral_congr_fun measurableSet_Ico fun x _ ↦ by push_cast; ring
  rw [hdiff]
  calc ‖∫ x in Ico (0 : ℝ) 1, ((p x - c : ℝ) : ℂ) * CircleMethod.stdExp ((h : ℝ) * x)‖
      ≤ ∫ x in Ico (0 : ℝ) 1, ‖((p x - c : ℝ) : ℂ) * CircleMethod.stdExp ((h : ℝ) * x)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x in Ico (0 : ℝ) 1, (p x - c) := by
        refine setIntegral_congr_ae measurableSet_Ico ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ico).mp hp_ge] with x hx hmem
        simp only [norm_mul, Complex.norm_real, CircleMethod.norm_stdExp, mul_one,
          Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hx hmem))]
    _ = (∫ x in Ico (0 : ℝ) 1, p x) - ∫ _ in Ico (0 : ℝ) 1, c :=
        integral_sub hp_i (integrableOn_const (by simp))
    _ = 1 - c := by
        rw [hp_int, setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ico]; simp

/-! ### Section 3: Mantissa density change of variables (`[1, b)` to `[0, 1)`) -/

/-- The log-base-$b$ pullback density $u \mapsto b^u (\log b)\, f(b^u)$ on $[0, 1)$ corresponding
to a mantissa density $f$ on $[1, b)$ under the substitution $x = b^u$. -/
noncomputable def mantissaLogDensity (b : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  b ^ u * Real.log b * f (b ^ u)

/-- Definitional equality for `mantissaLogDensity`. -/
theorem mantissaLogDensity_def (b : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    mantissaLogDensity b f u = b ^ u * Real.log b * f (b ^ u) := by rfl

@[simp, grind =] theorem mantissaLogDensity_zero_arg (b : ℝ) (f : ℝ → ℝ) :
    mantissaLogDensity b f 0 = Real.log b * f 1 := by simp [mantissaLogDensity]

@[simp, grind =] theorem mantissaLogDensity_one_base (f : ℝ → ℝ) (u : ℝ) :
    mantissaLogDensity 1 f u = 0 := by simp [mantissaLogDensity]

@[simp, grind =] theorem mantissaLogDensity_zero_fun (b u : ℝ) :
    mantissaLogDensity b 0 u = 0 := by simp [mantissaLogDensity]

/-- Nonnegativity of `mantissaLogDensity` for $b > 1$ when $f(b^u) \ge 0$. -/
theorem mantissaLogDensity_nonneg {b : ℝ} (hb : 1 < b) {f : ℝ → ℝ} {u : ℝ} (hf : 0 ≤ f (b ^ u)) :
    0 ≤ mantissaLogDensity b f u :=
  mul_nonneg (mul_pos (Real.rpow_pos_of_pos (by linarith) u) (Real.log_pos hb)).le hf

private lemma image_rpow_Ico {b : ℝ} (hb : 1 < b) :
    (fun u : ℝ ↦ b ^ u) '' Ico (0 : ℝ) 1 = Ico 1 b := by
  ext x; constructor
  · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
    exact ⟨by simpa using Real.rpow_le_rpow_of_exponent_le hb.le hu0,
      by simpa using Real.rpow_lt_rpow_of_exponent_lt hb hu1⟩
  · rintro ⟨hx1, hxb⟩
    refine ⟨Real.logb b x, ⟨Real.logb_nonneg hb hx1, ?_⟩,
      Real.rpow_logb (by linarith) hb.ne' (by linarith)⟩
    rw [← Real.logb_self_eq_one hb]; exact Real.logb_lt_logb hb (by linarith) hxb

private lemma hasDerivWithinAt_rpow_Ico {b : ℝ} (hb : 1 < b) (u : ℝ) :
    HasDerivWithinAt (fun t : ℝ ↦ b ^ t) (b ^ u * Real.log b) (Ico (0 : ℝ) 1) u :=
  (Real.hasStrictDerivAt_const_rpow (by linarith) u).hasDerivAt.hasDerivWithinAt

private lemma integral_Ico_eq_integral_rpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℝ} (hb : 1 < b) (g : ℝ → E) :
    ∫ x in Ico 1 b, g x = ∫ u in Ico (0 : ℝ) 1, (b ^ u * Real.log b) • g (b ^ u) := by
  rw [← image_rpow_Ico hb, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ico (fun u _ ↦ hasDerivWithinAt_rpow_Ico hb u)
    (Real.strictMono_rpow_of_base_gt_one hb).injective.injOn g]
  refine setIntegral_congr_fun measurableSet_Ico fun u _ ↦ ?_
  rw [abs_of_pos (mul_pos (Real.rpow_pos_of_pos (by linarith) u) (Real.log_pos hb))]

private lemma ae_rpow_of_ae_Ico {b : ℝ} (hb : 1 < b) {P : ℝ → Prop}
    (hP : ∀ᵐ x ∂(volume.restrict (Ico 1 b)), P x) :
    ∀ᵐ u ∂(volume.restrict (Ico (0 : ℝ) 1)), P (b ^ u) := by
  have hb_pos : 0 < b := by linarith
  rw [ae_iff] at hP ⊢
  obtain ⟨N, hSN, hNmeas, hNvol⟩ := exists_measurable_superset_of_null
    (by rwa [Measure.restrict_apply' measurableSet_Ico] at hP)
  have hlint : ∫⁻ u in Ico (0 : ℝ) 1,
      ENNReal.ofReal |b ^ u * Real.log b| * N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (b ^ u) = 0 := by
    have hch := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ico
      (fun u _ ↦ hasDerivWithinAt_rpow_Ico hb u)
      (Real.strictMono_rpow_of_base_gt_one hb).injective.injOn (N.indicator (fun _ ↦ (1 : ℝ≥0∞)))
    rw [image_rpow_Ico hb] at hch
    rw [← hch, lintegral_indicator hNmeas, setLIntegral_one, Measure.restrict_apply hNmeas]
    exact measure_mono_null inter_subset_left hNvol
  have hcont_pow : Continuous (fun u : ℝ ↦ b ^ u) := Real.continuous_const_rpow hb_pos.ne'
  have hae' : ∀ᵐ u ∂(volume.restrict (Ico (0 : ℝ) 1)), ENNReal.ofReal |b ^ u * Real.log b| *
      N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (b ^ u) = 0 :=
    (lintegral_eq_zero_iff <| (ENNReal.continuous_ofReal.measurable.comp
      (continuous_abs.comp (hcont_pow.mul continuous_const)).measurable).mul
      ((measurable_const.indicator hNmeas).comp hcont_pow.measurable)).mp hlint
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ico] at hae'
  rw [Measure.restrict_apply' measurableSet_Ico]
  refine measure_mono_null ?_ hae'
  intro u ⟨huP, huI⟩
  refine ⟨?_, huI⟩
  have huN : b ^ u ∈ N :=
    hSN ⟨huP, by rw [← image_rpow_Ico hb]; exact mem_image_of_mem _ huI⟩
  simp only [mem_ofPred_eq, indicator_of_mem huN, mul_one]
  exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr
    (mul_pos (Real.rpow_pos_of_pos hb_pos u) (Real.log_pos hb)).ne')).ne'

private lemma nonneg_of_ae_le_Ico {b c : ℝ} (hb : 1 < b) {f : ℝ → ℝ}
    (hf_bound : ∀ᵐ x ∂(volume.restrict (Ico 1 b)), 0 ≤ f x ∧ f x ≤ c) : 0 ≤ c := by
  have : (ae (volume.restrict (Ico 1 b))).NeBot := ae_neBot.mpr fun h0 ↦ by
    have hv : volume (Ico 1 b) = 0 := by simpa [Measure.restrict_eq_zero] using h0
    rw [Real.volume_Ico] at hv; linarith [ENNReal.ofReal_eq_zero.mp hv]
  obtain ⟨x, hx⟩ := hf_bound.exists; linarith [hx.1, hx.2]

private lemma mantissaLogDensity_le_of_val {b c : ℝ} (hb : 1 < b) (hc : 0 ≤ c) {f : ℝ → ℝ}
    {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (hfu : f (b ^ u) ≤ c) :
    mantissaLogDensity b f u ≤ (b * Real.log b) * c := by
  have hlog := Real.log_pos hb
  have hpow : b ^ u ≤ b := le_of_lt (by simpa using Real.rpow_lt_rpow_of_exponent_lt hb hu.2)
  exact (mul_le_mul_of_nonneg_left hfu
    (mul_pos (Real.rpow_pos_of_pos (by linarith) u) hlog).le).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hlog.le) hc)

private lemma le_mantissaLogDensity_of_val {b c' : ℝ} (hb : 1 < b) (hc' : 0 ≤ c') {f : ℝ → ℝ}
    {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (hfu : c' ≤ f (b ^ u)) :
    Real.log b * c' ≤ mantissaLogDensity b f u := by
  have hlog := Real.log_pos hb
  have hpow : 1 ≤ b ^ u := by simpa using Real.rpow_le_rpow_of_exponent_le hb.le hu.1
  calc Real.log b * c' = 1 * Real.log b * c' := by ring
    _ ≤ b ^ u * Real.log b * c' :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hlog.le) hc'
    _ ≤ b ^ u * Real.log b * f (b ^ u) :=
        mul_le_mul_of_nonneg_left hfu (mul_pos (by linarith) hlog).le

/-- Change-of-variables identity $\int_0^1 \mathrm{mantissaLogDensity}_b(f)(u)\,du =
\int_1^b f(x)\,dx$ for $b > 1$. -/
theorem integral_mantissaLogDensity_Ico_eq {b : ℝ} (hb : 1 < b) (f : ℝ → ℝ) :
    ∫ u in Ico (0 : ℝ) 1, mantissaLogDensity b f u = ∫ x in Ico 1 b, f x := by
  rw [integral_Ico_eq_integral_rpow hb f]
  exact setIntegral_congr_fun measurableSet_Ico fun u _ ↦ by simp [mantissaLogDensity_def]

/-- A probability density $f$ on $[1, b)$ pulls back to a probability density on $[0, 1)$. -/
theorem integral_mantissaLogDensity_Ico {b : ℝ} (hb : 1 < b) {f : ℝ → ℝ}
    (hf_int : ∫ x in Ico 1 b, f x = 1) :
    ∫ u in Ico (0 : ℝ) 1, mantissaLogDensity b f u = 1 := by
  rw [integral_mantissaLogDensity_Ico_eq hb f, hf_int]

/-- Pointwise upper bound on `mantissaLogDensity` over $[0, 1)$. -/
theorem mantissaLogDensity_le_of_le {b c : ℝ} (hb : 1 < b) (hc : 0 ≤ c) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Ico 1 b, f x ≤ c) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    mantissaLogDensity b f u ≤ (b * Real.log b) * c :=
  mantissaLogDensity_le_of_val hb hc hu
    (hf _ (by rw [← image_rpow_Ico hb]; exact mem_image_of_mem _ hu))

/-- Almost-everywhere upper bound on `mantissaLogDensity` over $[0, 1)$. -/
theorem mantissaLogDensity_ae_le_of_ae_le {b c : ℝ} (hb : 1 < b) (hc : 0 ≤ c) {f : ℝ → ℝ}
    (hf : ∀ᵐ x ∂(volume.restrict (Ico 1 b)), 0 ≤ f x ∧ f x ≤ c) :
    ∀ᵐ u ∂(volume.restrict (Ico (0 : ℝ) 1)),
      0 ≤ mantissaLogDensity b f u ∧ mantissaLogDensity b f u ≤ (b * Real.log b) * c := by
  filter_upwards [ae_rpow_of_ae_Ico hb hf, ae_restrict_mem measurableSet_Ico] with u hu huI
  exact ⟨mantissaLogDensity_nonneg hb hu.1, mantissaLogDensity_le_of_val hb hc huI hu.2⟩

/-- Pointwise lower bound on `mantissaLogDensity` over $[0, 1)$. -/
theorem le_mantissaLogDensity_of_le {b c' : ℝ} (hb : 1 < b) (hc' : 0 ≤ c') {f : ℝ → ℝ}
    (hf : ∀ x ∈ Ico 1 b, c' ≤ f x) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    Real.log b * c' ≤ mantissaLogDensity b f u :=
  le_mantissaLogDensity_of_val hb hc' hu
    (hf _ (by rw [← image_rpow_Ico hb]; exact mem_image_of_mem _ hu))

/-- Almost-everywhere lower bound on `mantissaLogDensity` over $[0, 1)$. -/
theorem ae_le_mantissaLogDensity_of_ae_le {b c' : ℝ} (hb : 1 < b) (hc' : 0 ≤ c') {f : ℝ → ℝ}
    (hf : ∀ᵐ x ∂(volume.restrict (Ico 1 b)), c' ≤ f x) :
    ∀ᵐ u ∂(volume.restrict (Ico (0 : ℝ) 1)), Real.log b * c' ≤ mantissaLogDensity b f u := by
  filter_upwards [ae_rpow_of_ae_Ico hb hf, ae_restrict_mem measurableSet_Ico] with u hu huI
  exact le_mantissaLogDensity_of_val hb hc' huI hu

/-- Change-of-variables identity for the base-$b$ logarithmic Fourier integral on $[1, b)$. -/
theorem integral_stdExp_logb_Ico_eq_mantissaLogDensity {b : ℝ} (hb : 1 < b) (f : ℝ → ℝ) (h : ℤ) :
    ∫ x in Ico 1 b, (f x : ℂ) * CircleMethod.stdExp ((h : ℝ) * Real.logb b x) =
      ∫ u in Ico (0 : ℝ) 1,
        (mantissaLogDensity b f u : ℂ) * CircleMethod.stdExp ((h : ℝ) * u) := by
  rw [integral_Ico_eq_integral_rpow hb]
  refine setIntegral_congr_fun measurableSet_Ico fun u _ ↦ ?_
  rw [Real.logb_rpow (by linarith) hb.ne', mantissaLogDensity_def, Complex.real_smul]
  push_cast; ring

section MantissaLogBounds
variable {b c : ℝ} (hb : 1 < b) {f : ℝ → ℝ} (hf_int : ∫ x in Ico 1 b, f x = 1)
  (hf_bound : ∀ᵐ x ∂(volume.restrict (Ico 1 b)), 0 ≤ f x ∧ f x ≤ c) {h : ℤ} (hh : h ≠ 0)
include hb hf_int hf_bound hh

/-- Sharp bathtub sinc Fourier bound for an upper-bounded mantissa density on $[1, b)$. -/
theorem norm_integral_stdExp_logb_le_sinc_of_mantissa_density_le :
    ‖∫ x in Ico 1 b, (f x : ℂ) * CircleMethod.stdExp ((h : ℝ) * Real.logb b x)‖ ≤
      ((b * Real.log b * c) / Real.pi) * Real.sin (Real.pi / (b * Real.log b * c)) := by
  rw [integral_stdExp_logb_Ico_eq_mantissaLogDensity hb f h]
  exact norm_integral_stdExp_le_sinc_of_density_le (integral_mantissaLogDensity_Ico hb hf_int)
    (mantissaLogDensity_ae_le_of_ae_le hb (nonneg_of_ae_le_Ico hb hf_bound) hf_bound) hh

/-- Sharp square-root Fourier bound for an upper-bounded mantissa density on $[1, b)$. -/
theorem norm_integral_stdExp_logb_le_sqrt_one_sub_inv_sq_of_mantissa_density_le :
    ‖∫ x in Ico 1 b, (f x : ℂ) * CircleMethod.stdExp ((h : ℝ) * Real.logb b x)‖ ≤
      Real.sqrt (1 - 1 / (b * Real.log b * c) ^ 2) := by
  rw [integral_stdExp_logb_Ico_eq_mantissaLogDensity hb f h]
  exact norm_integral_stdExp_le_sqrt_one_sub_inv_sq_of_density_le
    (integral_mantissaLogDensity_Ico hb hf_int)
    (mantissaLogDensity_ae_le_of_ae_le hb (nonneg_of_ae_le_Ico hb hf_bound) hf_bound) hh

/-- Standard square-root Fourier bound for an upper-bounded mantissa density on $[1, b)$. -/
theorem norm_integral_stdExp_logb_le_of_mantissa_density_le :
    ‖∫ x in Ico 1 b, (f x : ℂ) * CircleMethod.stdExp ((h : ℝ) * Real.logb b x)‖ ≤
      Real.sqrt (1 - 1 / (4 * (b * Real.log b * c) ^ 2)) := by
  rw [integral_stdExp_logb_Ico_eq_mantissaLogDensity hb f h]
  exact norm_integral_stdExp_le_sqrt_one_sub_inv_four_sq_of_density_le
    (integral_mantissaLogDensity_Ico hb hf_int)
    (mantissaLogDensity_ae_le_of_ae_le hb (nonneg_of_ae_le_Ico hb hf_bound) hf_bound) hh

end MantissaLogBounds

/-- Fourier bound for a lower-bounded mantissa density on $[1, b)$. -/
theorem norm_integral_stdExp_logb_le_of_mantissa_density_ge
    {b c' : ℝ} (hb : 1 < b) (hc' : 0 ≤ c') {f : ℝ → ℝ} (hf_int : ∫ x in Ico 1 b, f x = 1)
    (hf_ge : ∀ᵐ x ∂(volume.restrict (Ico 1 b)), c' ≤ f x) {h : ℤ} (hh : h ≠ 0) :
    ‖∫ x in Ico 1 b, (f x : ℂ) * CircleMethod.stdExp ((h : ℝ) * Real.logb b x)‖ ≤
      1 - Real.log b * c' := by
  rw [integral_stdExp_logb_Ico_eq_mantissaLogDensity hb f h]
  exact norm_integral_stdExp_le_one_sub_of_density_ge (integral_mantissaLogDensity_Ico hb hf_int)
    (ae_le_mantissaLogDensity_of_ae_le hb hc' hf_ge) hh

/-! ### Section 4: Unimodal densities and periodization bounds -/

/-- A function $g : \mathbb{R} \to \mathbb{R}$ is unimodal at mode $m_0 \in \mathbb{R}$ if it is
monotone nondecreasing on $(-\infty, m_0]$ and antitone nonincreasing on $[m_0, \infty)$. -/
def IsUnimodalAt (g : ℝ → ℝ) (m₀ : ℝ) : Prop := MonotoneOn g (Iic m₀) ∧ AntitoneOn g (Ici m₀)

/-- Definitional equality for `IsUnimodalAt`. -/
theorem isUnimodalAt_def (g : ℝ → ℝ) (m₀ : ℝ) :
    IsUnimodalAt g m₀ = (MonotoneOn g (Iic m₀) ∧ AntitoneOn g (Ici m₀)) := by rfl

@[simp, grind =] theorem isUnimodalAt_iff (g : ℝ → ℝ) (m₀ : ℝ) :
    IsUnimodalAt g m₀ ↔ MonotoneOn g (Iic m₀) ∧ AntitoneOn g (Ici m₀) := Iff.rfl

/-- A function $g : \mathbb{R} \to \mathbb{R}$ is a unimodal density profile if it is unimodal
at some mode $m_0 \in \mathbb{R}$. -/
def IsUnimodalDensity (g : ℝ → ℝ) : Prop := ∃ m₀ : ℝ, IsUnimodalAt g m₀

/-- Definitional equality for `IsUnimodalDensity`. -/
theorem isUnimodalDensity_def (g : ℝ → ℝ) :
    IsUnimodalDensity g = ∃ m₀ : ℝ, IsUnimodalAt g m₀ := by rfl

@[grind =] theorem isUnimodalDensity_iff (g : ℝ → ℝ) :
    IsUnimodalDensity g ↔ ∃ m₀ : ℝ, IsUnimodalAt g m₀ := Iff.rfl

/-- Every unimodal function attains its global maximum at its mode. -/
theorem IsUnimodalAt.le_mode {g : ℝ → ℝ} {m₀ : ℝ} (hg : IsUnimodalAt g m₀) (x : ℝ) : g x ≤ g m₀ :=
  (le_total x m₀).elim (fun h ↦ hg.1 h le_rfl h) (fun h ↦ hg.2 le_rfl h h)

/-- Right-translation invariance of unimodality. -/
theorem IsUnimodalAt.comp_add {g : ℝ → ℝ} {m₀ : ℝ} (hg : IsUnimodalAt g m₀) (a : ℝ) :
    IsUnimodalAt (fun x ↦ g (x + a)) (m₀ - a) :=
  ⟨fun _ hx _ hy hxy ↦ hg.1 (mem_Iic.mpr (by linarith [mem_Iic.mp hx]))
      (mem_Iic.mpr (by linarith [mem_Iic.mp hy])) (by linarith),
   fun _ hx _ hy hxy ↦ hg.2 (mem_Ici.mpr (by linarith [mem_Ici.mp hx]))
      (mem_Ici.mpr (by linarith [mem_Ici.mp hy])) (by linarith)⟩

/-- Left-translation invariance of unimodality. -/
theorem IsUnimodalAt.comp_add_left {g : ℝ → ℝ} {m₀ : ℝ} (hg : IsUnimodalAt g m₀) (a : ℝ) :
    IsUnimodalAt (fun x ↦ g (a + x)) (m₀ - a) := by simpa [add_comm] using hg.comp_add a

/-- Positive scaling invariance of unimodality. -/
theorem IsUnimodalAt.comp_mul_pos {g : ℝ → ℝ} {m₀ c : ℝ} (hg : IsUnimodalAt g m₀) (hc : 0 < c) :
    IsUnimodalAt (fun x ↦ g (c * x)) (m₀ / c) :=
  ⟨fun _ hx _ hy hxy ↦ hg.1 ((le_div_iff₀' hc).mp hx) ((le_div_iff₀' hc).mp hy)
      (mul_le_mul_of_nonneg_left hxy hc.le),
   fun _ hx _ hy hxy ↦ hg.2 ((div_le_iff₀' hc).mp hx) ((div_le_iff₀' hc).mp hy)
      (mul_le_mul_of_nonneg_left hxy hc.le)⟩

/-- Every function unimodal at a specific mode is a unimodal density profile. -/
theorem IsUnimodalAt.isUnimodalDensity {g : ℝ → ℝ} {m₀ : ℝ} (hg : IsUnimodalAt g m₀) :
    IsUnimodalDensity g := ⟨m₀, hg⟩

/-- Positive witness: the indicator of $[0, 1)$ is unimodal at $0$. -/
theorem isUnimodalAt_indicator_Ico :
    IsUnimodalAt ((Ico (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) 0 := by
  refine ⟨fun x _ y hy hxy ↦ ?_, fun x hx y _ hxy ↦ ?_⟩
  · by_cases hy0 : y ∈ Ico (0 : ℝ) 1
    · by_cases hx0 : x ∈ Ico (0 : ℝ) 1 <;> simp [hx0, hy0]
    · have : x ∉ Ico (0 : ℝ) 1 := fun h ↦ hy0 ⟨le_trans h.1 hxy, lt_of_le_of_lt hy zero_lt_one⟩
      simp [this, hy0]
  · by_cases hy0 : y ∈ Ico (0 : ℝ) 1
    · simp [show x ∈ Ico (0 : ℝ) 1 from ⟨hx, lt_of_le_of_lt hxy hy0.2⟩, hy0]
    · by_cases hx0 : x ∈ Ico (0 : ℝ) 1 <;> simp [hx0, hy0]

/-- Non-vacuity witness for `IsUnimodalDensity`. -/
theorem exists_isUnimodalDensity : ∃ g : ℝ → ℝ, IsUnimodalDensity g :=
  ⟨(Ico (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)), isUnimodalAt_indicator_Ico.isUnimodalDensity⟩

/-- Negative witness: the two-bump indicator on $[0, 1) \cup [2, 3)$ is not unimodal. -/
theorem not_isUnimodalDensity_two_bumps :
    ¬ IsUnimodalDensity ((Ico (0 : ℝ) 1 ∪ Ico (2 : ℝ) 3).indicator (fun _ ↦ (1 : ℝ))) := by
  rintro ⟨m₀, hmono, hanti⟩
  set g : ℝ → ℝ := (Ico (0 : ℝ) 1 ∪ Ico (2 : ℝ) 3).indicator (fun _ ↦ (1 : ℝ))
  have hhalf : g (1 / 2) = 1 := indicator_of_mem (Or.inl ⟨by norm_num, by norm_num⟩) _
  have hmid : g (3 / 2) = 0 := indicator_of_notMem
    (by simp only [mem_union, mem_Ico, not_or]; constructor <;> intro h <;> linarith) _
  have hfive : g (5 / 2) = 1 := indicator_of_mem (Or.inr ⟨by norm_num, by norm_num⟩) _
  rcases le_or_gt m₀ (3 / 2 : ℝ) with hm | hm
  · linarith [hanti hm (by linarith : m₀ ≤ 5 / 2) (by norm_num : (3 / 2 : ℝ) ≤ 5 / 2)]
  · linarith [hmono (by linarith : (1 / 2 : ℝ) ≤ m₀) hm.le (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2)]

/-- Non-tautology witness for `IsUnimodalDensity`. -/
theorem exists_not_isUnimodalDensity : ∃ g : ℝ → ℝ, ¬ IsUnimodalDensity g :=
  ⟨(Ico (0 : ℝ) 1 ∪ Ico (2 : ℝ) 3).indicator (fun _ ↦ (1 : ℝ)), not_isUnimodalDensity_two_bumps⟩

/-! #### Additive periodization -/

/-- Additive $1$-periodization $\sum_{m \in \mathbb{Z}} g(m + x)$ of a real function $g$. -/
noncomputable def periodizedDensity (g : ℝ → ℝ) (x : ℝ) : ℝ := ∑' m : ℤ, g ((m : ℝ) + x)

/-- Definitional equality for `periodizedDensity`. -/
theorem periodizedDensity_def (g : ℝ → ℝ) (x : ℝ) :
    periodizedDensity g x = ∑' m : ℤ, g ((m : ℝ) + x) := by rfl

@[simp, grind =] theorem periodizedDensity_zero_fun (x : ℝ) : periodizedDensity 0 x = 0 := by
  simp [periodizedDensity]

/-- The additive periodization is $1$-periodic for any function $g$. -/
theorem periodizedDensity_periodic (g : ℝ → ℝ) : Function.Periodic (periodizedDensity g) 1 := by
  intro x
  rw [periodizedDensity_def, periodizedDensity_def,
    ← (Equiv.addRight (1 : ℤ)).tsum_eq (fun m : ℤ ↦ g ((m : ℝ) + x))]
  refine tsum_congr fun m ↦ ?_
  simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]; congr 1; ring

/-- Nonnegativity of `periodizedDensity` for a nonnegative function $g$. -/
theorem periodizedDensity_nonneg {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x) (x : ℝ) :
    0 ≤ periodizedDensity g x := tsum_nonneg fun m ↦ hg ((m : ℝ) + x)

private lemma pairwise_disjoint_Ico_shift (x : ℝ) :
    Pairwise (Function.onFun Disjoint fun m : ℤ ↦ Ico ((m : ℝ) + x) ((m : ℝ) + 1 + x)) := by
  intro m n hmn
  rw [Function.onFun, disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
  rintro t ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  rcases lt_or_gt_of_ne hmn with h | h
  · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast (show m + 1 ≤ n by omega)
    linarith
  · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast (show n + 1 ≤ m by omega)
    linarith

private lemma sum_shift_le_setIntegral {g : ℝ → ℝ} (hnn : ∀ x, 0 ≤ g x) (hint : Integrable g volume)
    {x : ℝ} {S : Finset ℤ} {U : Set ℝ} {ψ : ℤ → ℤ} (hψ : Function.Injective ψ)
    (hdom : ∀ m ∈ S, ∀ t ∈ Ico ((ψ m : ℝ) + x) ((ψ m : ℝ) + 1 + x), g ((m : ℝ) + x) ≤ g t)
    (hsub : ∀ m ∈ S, Ico ((ψ m : ℝ) + x) ((ψ m : ℝ) + 1 + x) ⊆ U) :
    ∑ m ∈ S, g ((m : ℝ) + x) ≤ ∫ t in U, g t := by
  have hterm : ∀ m ∈ S,
      g ((m : ℝ) + x) ≤ ∫ t in Ico ((ψ m : ℝ) + x) ((ψ m : ℝ) + 1 + x), g t := fun m hm ↦ by
    rw [← show ∫ _ in Ico ((ψ m : ℝ) + x) ((ψ m : ℝ) + 1 + x), g ((m : ℝ) + x) =
        g ((m : ℝ) + x) by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ico]; simp]
    exact setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn
      measurableSet_Ico (hdom m hm)
  calc ∑ m ∈ S, g ((m : ℝ) + x)
      ≤ ∑ m ∈ S, ∫ t in Ico ((ψ m : ℝ) + x) ((ψ m : ℝ) + 1 + x), g t := Finset.sum_le_sum hterm
    _ = ∫ t in ⋃ m ∈ S, Ico ((ψ m : ℝ) + x) ((ψ m : ℝ) + 1 + x), g t :=
        (integral_biUnion_finset S (fun _ _ ↦ measurableSet_Ico)
          (fun m _ n _ hmn ↦ pairwise_disjoint_Ico_shift x (i := ψ m) (j := ψ n) (hψ.ne hmn))
          (fun _ _ ↦ hint.integrableOn)).symm
    _ ≤ ∫ t in U, g t := by
        refine setIntegral_mono_set hint.integrableOn (ae_of_all _ hnn) ?_
        filter_upwards with t ht
        rcases mem_iUnion₂.mp ht with ⟨m, hm, htm⟩; exact hsub m hm htm

private lemma sum_int_add_le_of_isUnimodalAt {g : ℝ → ℝ} {m₀ d : ℝ}
    (hnn : ∀ x, 0 ≤ g x) (hint : Integrable g volume) (huni : IsUnimodalAt g m₀)
    (hd : ∀ x, g x ≤ d) (x : ℝ) (F : Finset ℤ) :
    ∑ m ∈ F, g ((m : ℝ) + x) ≤ (∫ t, g t) + 2 * d := by
  classical
  set k : ℤ := ⌊m₀ - x⌋
  have hk_le : (k : ℝ) + x ≤ m₀ := by linarith [Int.floor_le (m₀ - x)]
  have hlt_k1 : m₀ < (k : ℝ) + 1 + x := by linarith [Int.lt_floor_add_one (m₀ - x)]
  set F_lt := F.filter (· < k); set F_gt := F.filter (k + 1 < ·)
  have hsplit : ∑ m ∈ F, g ((m : ℝ) + x) ≤ (∑ m ∈ F_lt, g ((m : ℝ) + x)) +
      (∑ m ∈ F_gt, g ((m : ℝ) + x)) + g ((k : ℝ) + x) + g (((k + 1 : ℤ) : ℝ) + x) := by
    have hsub : F ⊆ (F_lt ∪ F_gt) ∪ {k, k + 1} := fun m hm ↦ by
      simp only [F_lt, F_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton]
      by_cases h1 : m < k
      · exact Or.inl (Or.inl ⟨hm, h1⟩)
      · by_cases h2 : k + 1 < m
        · exact Or.inl (Or.inr ⟨hm, h2⟩)
        · exact Or.inr (by omega)
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun m : ℤ ↦ g ((m : ℝ) + x))
      fun _ _ _ ↦ hnn _
    rw [Finset.sum_union (Finset.disjoint_right.mpr fun m hm ↦ by
          simp only [F_lt, F_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton] at hm ⊢; omega),
      Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega),
      Finset.sum_pair (by omega)] at h1; linarith
  have hsum_l : ∑ m ∈ F_lt, g ((m : ℝ) + x) ≤ ∫ t in Iio ((k : ℝ) + x), g t := by
    have hm_le : ∀ m ∈ F_lt, (m : ℝ) + 1 ≤ k := fun m hm ↦ by
      exact_mod_cast (show m + 1 ≤ k by have := (Finset.mem_filter.mp hm).2; omega)
    refine sum_shift_le_setIntegral hnn hint (ψ := fun m ↦ m) (fun _ _ h ↦ h)
      (fun m hm t ht ↦ huni.1 (mem_Iic.mpr (by linarith [hm_le m hm]))
        (mem_Iic.mpr (by linarith [hm_le m hm, ht.2])) ht.1)
      (fun m hm t ht ↦ mem_Iio.mpr (lt_of_lt_of_le ht.2 (by linarith [hm_le m hm])))
  have hsum_r : ∑ m ∈ F_gt, g ((m : ℝ) + x) ≤ ∫ t in Ici ((k : ℝ) + 1 + x), g t := by
    have hm_ge : ∀ m ∈ F_gt, (k : ℝ) + 1 ≤ ((m - 1 : ℤ) : ℝ) := fun m hm ↦ by
      exact_mod_cast (show k + 1 ≤ m - 1 by have := (Finset.mem_filter.mp hm).2; omega)
    refine sum_shift_le_setIntegral hnn hint (ψ := fun m ↦ m - 1) (fun _ _ h ↦ by dsimp at h; omega)
      (fun m hm t ht ↦ ?_) (fun m hm t ht ↦ mem_Ici.mpr (by linarith [hm_ge m hm, ht.1]))
    have hend : ((m - 1 : ℤ) : ℝ) + 1 + x = (m : ℝ) + x := by push_cast; ring
    exact huni.2 (mem_Ici.mpr (by linarith [hm_ge m hm, ht.1]))
      (mem_Ici.mpr (by linarith [hm_ge m hm, hend])) (by linarith [ht.2, hend])
  have htot : (∫ t in Iio ((k : ℝ) + x), g t) + ∫ t in Ici ((k : ℝ) + 1 + x), g t ≤ ∫ t, g t := by
    rw [← setIntegral_union
      (disjoint_left.mpr fun _ h1 h2 ↦ by linarith [mem_Iio.mp h1, mem_Ici.mp h2])
      measurableSet_Ici hint.integrableOn hint.integrableOn]
    exact setIntegral_le_integral hint (ae_of_all _ hnn)
  linarith [hd ((k : ℝ) + x), hd (((k + 1 : ℤ) : ℝ) + x)]

/-- Summability of the integer-shift series for a nonnegative integrable unimodal bounded
function at every point $x \in \mathbb{R}$. -/
theorem summable_int_add_of_isUnimodalAt {g : ℝ → ℝ} {m₀ d : ℝ}
    (hnn : ∀ x, 0 ≤ g x) (hint : Integrable g volume) (huni : IsUnimodalAt g m₀)
    (hd : ∀ x, g x ≤ d) (x : ℝ) : Summable (fun m : ℤ ↦ g ((m : ℝ) + x)) :=
  summable_of_sum_le (fun m ↦ hnn ((m : ℝ) + x)) (sum_int_add_le_of_isUnimodalAt hnn hint huni hd x)

/-- Pointwise upper bound on the additive periodization of an integrable unimodal function. -/
theorem periodizedDensity_le_integral_add_two_mul {g : ℝ → ℝ} {m₀ d : ℝ}
    (hnn : ∀ x, 0 ≤ g x) (hint : Integrable g volume) (huni : IsUnimodalAt g m₀)
    (hd : ∀ x, g x ≤ d) (x : ℝ) : periodizedDensity g x ≤ (∫ t, g t) + 2 * d :=
  Real.tsum_le_of_sum_le (fun m ↦ hnn ((m : ℝ) + x))
    (sum_int_add_le_of_isUnimodalAt hnn hint huni hd x)

/-- Pointwise upper bound $\sum_{m \in \mathbb{Z}} g(m + x) \le 1 + 2 d$ for a unimodal
probability density. -/
theorem periodizedDensity_le_one_add_two_mul {g : ℝ → ℝ} {m₀ d : ℝ}
    (hnn : ∀ x, 0 ≤ g x) (hint : Integrable g volume) (hunit : ∫ t, g t = 1)
    (huni : IsUnimodalAt g m₀) (hd : ∀ x, g x ≤ d) (x : ℝ) :
    periodizedDensity g x ≤ 1 + 2 * d := by
  simpa [hunit] using periodizedDensity_le_integral_add_two_mul hnn hint huni hd x

private lemma iUnion_Ico_int : (⋃ m : ℤ, Ico (m : ℝ) ((m : ℝ) + 1)) = univ := by
  ext x; simp only [mem_iUnion, mem_Ico, mem_univ, iff_true]
  exact ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩

private lemma image_int_shift_Ico (m : ℤ) :
    (fun u : ℝ ↦ (m : ℝ) + u) '' Ico (0 : ℝ) 1 = Ico (m : ℝ) ((m : ℝ) + 1) := by
  ext x; constructor
  · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨x - m, ⟨by linarith, by linarith⟩, by ring⟩

private lemma hasDerivWithinAt_int_shift (m : ℤ) (u : ℝ) :
    HasDerivWithinAt (fun t : ℝ ↦ (m : ℝ) + t) 1 (Ico (0 : ℝ) 1) u :=
  ((hasDerivAt_id u).const_add (m : ℝ)).hasDerivWithinAt

private lemma setIntegral_Ico_int_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (m : ℤ) :
    ∫ x in Ico (m : ℝ) ((m : ℝ) + 1), f x = ∫ u in Ico (0 : ℝ) 1, f ((m : ℝ) + u) := by
  rw [← image_int_shift_Ico m, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ico (fun u _ ↦ hasDerivWithinAt_int_shift m u)
    (add_right_injective (m : ℝ)).injOn]; simp

private lemma integrableOn_int_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Integrable f volume) (m : ℤ) :
    IntegrableOn (fun u : ℝ ↦ f ((m : ℝ) + u)) (Ico (0 : ℝ) 1) volume := by
  have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ico
    (fun u _ ↦ hasDerivWithinAt_int_shift m u) (add_right_injective (m : ℝ)).injOn f).mp
    (by rw [image_int_shift_Ico m]; exact hf.integrableOn)
  simpa using h

private lemma integral_eq_setIntegral_tsum_shift {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : Integrable f volume) :
    ∫ x, f x = ∫ u in Ico (0 : ℝ) 1, ∑' m : ℤ, f ((m : ℝ) + u) := by
  have hdisj : Pairwise (Function.onFun Disjoint fun m : ℤ ↦ Ico (m : ℝ) ((m : ℝ) + 1)) := by
    simpa using pairwise_disjoint_Ico_shift 0
  have hsum_norm : Summable (fun m : ℤ ↦ ∫ u in Ico (0 : ℝ) 1, ‖f ((m : ℝ) + u)‖) :=
    (hasSum_integral_iUnion (fun _ : ℤ ↦ measurableSet_Ico) hdisj
      (by rw [iUnion_Ico_int]; exact hf.norm.integrableOn)).summable.congr fun m ↦
      setIntegral_Ico_int_shift (fun x ↦ ‖f x‖) m
  rw [← setIntegral_univ, ← iUnion_Ico_int,
    integral_iUnion (fun _ : ℤ ↦ measurableSet_Ico) hdisj
      (by rw [iUnion_Ico_int]; exact hf.integrableOn)]
  simp_rw [setIntegral_Ico_int_shift f]
  exact integral_tsum_of_summable_integral_norm (fun m ↦ integrableOn_int_shift hf m) hsum_norm

/-- The integral of the additive periodization over $[0, 1)$ equals the global integral of $g$. -/
theorem integral_periodizedDensity_Ico_eq {g : ℝ → ℝ} (hint : Integrable g volume) :
    ∫ x in Ico (0 : ℝ) 1, periodizedDensity g x = ∫ x, g x :=
  (integral_eq_setIntegral_tsum_shift hint).symm

/-- The additive periodization of an integrable probability density integrates to $1$ on
$[0, 1)$. -/
theorem integral_periodizedDensity_Ico {g : ℝ → ℝ} (hint : Integrable g volume)
    (hunit : ∫ x, g x = 1) : ∫ x in Ico (0 : ℝ) 1, periodizedDensity g x = 1 := by
  rw [integral_periodizedDensity_Ico_eq hint, hunit]

/-- Periodization identity for the Fourier coefficients of an integrable real function $g$. -/
theorem integral_stdExp_eq_integral_periodizedDensity {g : ℝ → ℝ} (hint : Integrable g volume)
    (h : ℤ) :
    ∫ x, (g x : ℂ) * CircleMethod.stdExp ((h : ℝ) * x) =
      ∫ x in Ico (0 : ℝ) 1, (periodizedDensity g x : ℂ) * CircleMethod.stdExp ((h : ℝ) * x) := by
  rw [integral_eq_setIntegral_tsum_shift (integrable_ofReal_mul_stdExp hint h)]
  refine setIntegral_congr_fun measurableSet_Ico fun u _ ↦ ?_
  have hper : ∀ m : ℤ, CircleMethod.stdExp ((h : ℝ) * ((m : ℝ) + u)) =
      CircleMethod.stdExp ((h : ℝ) * u) := fun m ↦ by
    rw [show (h : ℝ) * ((m : ℝ) + u) = (h : ℝ) * u + ((h * m : ℤ) : ℝ) by push_cast; ring,
      CircleMethod.stdExp_add_intCast]
  simp_rw [hper, tsum_mul_right, ← Complex.ofReal_tsum, periodizedDensity_def]

section AdditiveUnimodalBounds
variable {g : ℝ → ℝ} {m₀ d : ℝ} (hnn : ∀ x, 0 ≤ g x) (hint : Integrable g volume)
  (hunit : ∫ x, g x = 1) (huni : IsUnimodalAt g m₀) (hd : ∀ x, g x ≤ d) {h : ℤ} (hh : h ≠ 0)
include hnn hint hunit huni hd hh

/-- Sharp square-root Fourier bound for a unimodal probability density $g$ bounded above by $d$. -/
theorem norm_integral_stdExp_le_sqrt_one_sub_inv_sq_of_isUnimodalAt :
    ‖∫ x, (g x : ℂ) * CircleMethod.stdExp ((h : ℝ) * x)‖ ≤
      Real.sqrt (1 - 1 / (1 + 2 * d) ^ 2) := by
  rw [integral_stdExp_eq_integral_periodizedDensity hint h]
  exact norm_integral_stdExp_le_sqrt_one_sub_inv_sq_of_density_le
    (integral_periodizedDensity_Ico hint hunit)
    (ae_of_all _ fun x ↦ ⟨periodizedDensity_nonneg hnn x,
      periodizedDensity_le_one_add_two_mul hnn hint hunit huni hd x⟩) hh

/-- Standard square-root Fourier bound for a unimodal probability density $g$ bounded above by
$d$: $\left|\int_{\mathbb{R}} g(x)\, e(h x)\, dx\right| \le \sqrt{1 - 1 / (4(1 + 2d)^2)}$. -/
theorem norm_integral_stdExp_le_of_isUnimodalAt :
    ‖∫ x, (g x : ℂ) * CircleMethod.stdExp ((h : ℝ) * x)‖ ≤
      Real.sqrt (1 - 1 / (4 * (1 + 2 * d) ^ 2)) := by
  rw [integral_stdExp_eq_integral_periodizedDensity hint h]
  exact norm_integral_stdExp_le_sqrt_one_sub_inv_four_sq_of_density_le
    (integral_periodizedDensity_Ico hint hunit)
    (ae_of_all _ fun x ↦ ⟨periodizedDensity_nonneg hnn x,
      periodizedDensity_le_one_add_two_mul hnn hint hunit huni hd x⟩) hh

end AdditiveUnimodalBounds

/-! #### Multiplicative mantissa periodization -/

/-- Multiplicative base-$b$ mantissa periodization $\sum_{m \in \mathbb{Z}} b^m g(b^m x)$
mapping a density on $(0, \infty)$ to a mantissa density on $[1, b)$. -/
noncomputable def mantissaPeriodizedDensity (b : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' m : ℤ, b ^ m * g (b ^ m * x)

/-- Definitional equality for `mantissaPeriodizedDensity`. -/
theorem mantissaPeriodizedDensity_def (b : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    mantissaPeriodizedDensity b g x = ∑' m : ℤ, b ^ m * g (b ^ m * x) := by rfl

@[simp, grind =] theorem mantissaPeriodizedDensity_zero_fun (b x : ℝ) :
    mantissaPeriodizedDensity b 0 x = 0 := by simp [mantissaPeriodizedDensity]

/-- Nonnegativity of `mantissaPeriodizedDensity` for $b > 0$ and nonnegative $g$. -/
theorem mantissaPeriodizedDensity_nonneg {b : ℝ} (hb : 0 < b) {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x)
    (x : ℝ) : 0 ≤ mantissaPeriodizedDensity b g x :=
  tsum_nonneg fun m ↦ mul_nonneg (zpow_nonneg hb.le m) (hg _)

private lemma pairwise_disjoint_Ico_zpow_mul {b x : ℝ} (hb : 1 < b) (hx : 0 < x) :
    Pairwise (Function.onFun Disjoint fun m : ℤ ↦ Ico (b ^ (m - 1) * x) (b ^ m * x)) := by
  intro m n hmn
  rw [Function.onFun, disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
  rintro t ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  rcases lt_or_gt_of_ne hmn with h | h
  · nlinarith [mul_le_mul_of_nonneg_right
      (zpow_le_zpow_right₀ hb.le (show m ≤ n - 1 by omega)) hx.le]
  · nlinarith [mul_le_mul_of_nonneg_right
      (zpow_le_zpow_right₀ hb.le (show n ≤ m - 1 by omega)) hx.le]

private lemma sum_zpow_le_of_filter_le {b : ℝ} (hb : 1 < b) (k : ℤ) (F : Finset ℤ)
    (hF : ∀ m ∈ F, m ≤ k) : ∑ m ∈ F, b ^ m ≤ (b / (b - 1)) * b ^ k := by
  have hb_pos : 0 < b := by linarith
  have hb1 : 0 < b - 1 := by linarith
  have hinv_lt : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
  have htsum : ∑' j : ℕ, (b⁻¹ : ℝ) ^ j = b / (b - 1) := by
    rw [tsum_geometric_of_lt_one (by positivity) hinv_lt]; field_simp [hb_pos.ne', hb1.ne']
  set S : Finset ℕ := F.image (fun m : ℤ ↦ (k - m).toNat)
  have hsum_eq : ∑ m ∈ F, b ^ m = b ^ k * ∑ j ∈ S, (b⁻¹ : ℝ) ^ j := by
    rw [Finset.mul_sum, Finset.sum_image fun m hm n hn heq ↦ by
      have := hF m hm; have := hF n hn; omega]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [inv_pow, ← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg (sub_nonneg.mpr (hF m hm)),
      ← zpow_add₀ hb_pos.ne']; congr 1; omega
  rw [hsum_eq, mul_comm (b / (b - 1))]
  exact mul_le_mul_of_nonneg_left (htsum ▸ ((summable_geometric_of_lt_one (by positivity)
    hinv_lt).sum_le_tsum S fun _ _ ↦ by positivity)) (zpow_nonneg hb_pos.le k)

private lemma sum_mantissa_term_le_integral {b x m₀ : ℝ} (hb : 1 < b) (hx : 1 ≤ x)
    {g : ℝ → ℝ} (hnn : ∀ y, 0 ≤ g y) (hint : IntegrableOn g (Ioi 0) volume)
    (huni : IsUnimodalAt g m₀) {F : Finset ℤ} (hF : ∀ m ∈ F, m₀ ≤ b ^ (m - 1) * x) :
    ∑ m ∈ F, b ^ m * g (b ^ m * x) ≤ (b / (b - 1)) * ∫ t in Ioi (0 : ℝ), g t := by
  have hb_pos : 0 < b := by linarith
  have hb1 : 0 < b - 1 := by linarith
  have hx_pos : 0 < x := by linarith
  have hpos_m : ∀ m : ℤ, ∀ t ∈ Ico (b ^ (m - 1) * x) (b ^ m * x), t ∈ Ioi (0 : ℝ) := fun m _ ht ↦
    lt_of_lt_of_le (mul_pos (zpow_pos hb_pos _) hx_pos) ht.1
  have hterm : ∀ m ∈ F, b ^ m * g (b ^ m * x) ≤
      (b / (b - 1)) * ∫ t in Ico (b ^ (m - 1) * x) (b ^ m * x), g t := fun m hm ↦ by
    have hleft : b ^ (m - 1) * x < b ^ m * x :=
      mul_lt_mul_of_pos_right (zpow_lt_zpow_right₀ hb (by omega)) hx_pos
    have hlen : b ^ m * x - b ^ (m - 1) * x = ((b - 1) / b) * (b ^ m * x) := by
      rw [show b ^ (m - 1) = b ^ m / b by rw [zpow_sub₀ hb_pos.ne', zpow_one]]; field_simp
    have hle_int : (b ^ m * x - b ^ (m - 1) * x) * g (b ^ m * x) ≤
        ∫ t in Ico (b ^ (m - 1) * x) (b ^ m * x), g t := by
      rw [← show ∫ _ in Ico (b ^ (m - 1) * x) (b ^ m * x), g (b ^ m * x) =
          (b ^ m * x - b ^ (m - 1) * x) * g (b ^ m * x) by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ico,
          ENNReal.toReal_ofReal (by linarith)]]
      exact setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set (hpos_m m))
        measurableSet_Ico fun t ht ↦ huni.2 (mem_Ici.mpr (le_trans (hF m hm) ht.1))
          (mem_Ici.mpr (le_trans (hF m hm) hleft.le)) ht.2.le
    rw [show b ^ m * g (b ^ m * x) = (b / (b - 1)) * (((b - 1) / b) * (b ^ m * g (b ^ m * x))) by
      field_simp]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hle_int) (by positivity)
    rw [hlen]; simpa [mul_assoc] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (zpow_nonneg hb_pos.le m) hx)
        (div_nonneg hb1.le hb_pos.le)) (hnn _)
  calc ∑ m ∈ F, b ^ m * g (b ^ m * x)
      ≤ ∑ m ∈ F, (b / (b - 1)) * ∫ t in Ico (b ^ (m - 1) * x) (b ^ m * x), g t :=
        Finset.sum_le_sum hterm
    _ = (b / (b - 1)) * ∫ t in ⋃ m ∈ F, Ico (b ^ (m - 1) * x) (b ^ m * x), g t := by
        rw [← Finset.mul_sum, ← integral_biUnion_finset F (fun _ _ ↦ measurableSet_Ico)
          ((pairwise_disjoint_Ico_zpow_mul hb hx_pos).set_pairwise _)
          fun m _ ↦ hint.mono_set (hpos_m m)]
    _ ≤ (b / (b - 1)) * ∫ t in Ioi (0 : ℝ), g t :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_set hint (ae_of_all _ hnn) (ae_of_all _
          fun t ht ↦ by rcases mem_iUnion₂.mp ht with ⟨m, _, ht'⟩; exact hpos_m m t ht'))
          (by positivity)

private lemma sum_mantissa_le_of_mode_le_zpow {b m₀ d : ℝ} {k : ℤ} (hb : 1 < b)
    {g : ℝ → ℝ} (hnn : ∀ y, 0 ≤ g y) (hint : IntegrableOn g (Ioi 0) volume)
    (huni : IsUnimodalAt g m₀) (hd : ∀ y, g y ≤ d) (hmk : m₀ ≤ b ^ k)
    {x : ℝ} (hx : 1 ≤ x) (F : Finset ℤ) :
    ∑ m ∈ F, b ^ m * g (b ^ m * x) ≤ (b / (b - 1)) * ((∫ t in Ioi (0 : ℝ), g t) + b ^ k * d) := by
  classical
  have hb_pos : 0 < b := by linarith
  have hsplit :=
    (Finset.sum_filter_add_sum_filter_not F (· ≤ k) (fun m ↦ b ^ m * g (b ^ m * x))).symm
  have hlo : ∑ m ∈ F.filter (· ≤ k), b ^ m * g (b ^ m * x) ≤ (b / (b - 1)) * (b ^ k * d) := by
    calc ∑ m ∈ F.filter (· ≤ k), b ^ m * g (b ^ m * x)
        ≤ (∑ m ∈ F.filter (· ≤ k), b ^ m) * d := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun m _ ↦
            mul_le_mul_of_nonneg_left (hd _) (zpow_nonneg hb_pos.le m)
      _ ≤ ((b / (b - 1)) * b ^ k) * d := mul_le_mul_of_nonneg_right
          (sum_zpow_le_of_filter_le hb k _ fun _ hm ↦ (Finset.mem_filter.mp hm).2)
          (le_trans (hnn 0) (hd 0))
      _ = (b / (b - 1)) * (b ^ k * d) := by ring
  have hhi : ∑ m ∈ F.filter (fun m ↦ ¬ m ≤ k), b ^ m * g (b ^ m * x) ≤
      (b / (b - 1)) * ∫ t in Ioi (0 : ℝ), g t :=
    sum_mantissa_term_le_integral hb hx hnn hint huni fun m hm ↦ le_trans hmk <|
      le_trans (zpow_le_zpow_right₀ hb.le (by have := (Finset.mem_filter.mp hm).2; omega))
        (le_mul_of_one_le_right (zpow_nonneg hb_pos.le _) hx)
  linarith

private lemma le_zpow_ceil_logb {b m₀ : ℝ} (hb : 1 < b) (hm₀ : 0 < m₀) :
    m₀ ≤ b ^ (⌈Real.logb b m₀⌉ : ℤ) := by
  calc m₀ = b ^ Real.logb b m₀ := (Real.rpow_logb (by linarith) hb.ne' hm₀).symm
    _ ≤ b ^ (⌈Real.logb b m₀⌉ : ℝ) := Real.rpow_le_rpow_of_exponent_le hb.le (Int.le_ceil _)
    _ = b ^ (⌈Real.logb b m₀⌉ : ℤ) := Real.rpow_intCast b _

/-- Summability of the multiplicative mantissa periodization series at every $x \ge 1$. -/
theorem summable_mantissaPeriodized_of_isUnimodalAt {b m₀ d : ℝ} (hb : 1 < b)
    {g : ℝ → ℝ} (hnn : ∀ y, 0 ≤ g y) (hint : IntegrableOn g (Ioi 0) volume)
    (huni : IsUnimodalAt g m₀) (hd : ∀ y, g y ≤ d) {x : ℝ} (hx : 1 ≤ x) :
    Summable (fun m : ℤ ↦ b ^ m * g (b ^ m * x)) := by
  obtain ⟨k, hmk⟩ : ∃ k : ℤ, m₀ ≤ b ^ k := by
    rcases le_or_gt m₀ 0 with hm | hm
    · exact ⟨0, by simp; linarith⟩
    · exact ⟨⌈Real.logb b m₀⌉, le_zpow_ceil_logb hb hm⟩
  exact summable_of_sum_le (fun m ↦ mul_nonneg (zpow_nonneg (by linarith) m) (hnn _)) fun F ↦
    sum_mantissa_le_of_mode_le_zpow hb hnn hint huni hd hmk hx F

section MantissaUnimodalBounds
variable {b m₀ : ℝ} (hb : 1 < b) {g : ℝ → ℝ} (hnn : ∀ y, 0 ≤ g y)
  (hint : IntegrableOn g (Ioi 0) volume) (hunit : ∫ t in Ioi (0 : ℝ), g t = 1)
  (huni : IsUnimodalAt g m₀) {x : ℝ} (hx : x ∈ Ico 1 b)
include hb hnn hint hunit huni hx

/-- Upper bound on the multiplicative mantissa periodization when $m_0 \le b^k$. -/
theorem mantissaPeriodizedDensity_le_of_mode_le_zpow {d : ℝ} {k : ℤ}
    (hd : ∀ y, g y ≤ d) (hmk : m₀ ≤ b ^ k) :
    mantissaPeriodizedDensity b g x ≤ (b / (b - 1)) * (1 + b ^ k * d) := by
  simpa [mantissaPeriodizedDensity_def, hunit] using Real.tsum_le_of_sum_le
    (fun m : ℤ ↦ mul_nonneg (zpow_nonneg (by linarith) m) (hnn (b ^ m * x)))
    (fun F ↦ sum_mantissa_le_of_mode_le_zpow hb hnn hint huni hd hmk hx.1 F)

/-- Scale-invariant upper bound on the multiplicative mantissa periodization for $m_0 > 0$:
$\sum_{m \in \mathbb{Z}} b^m g(b^m x) \le \frac{b}{b - 1}(1 + b m_0 d)$ on $[1, b)$. -/
theorem mantissaPeriodizedDensity_le_of_mode_pos {d : ℝ} (hm₀ : 0 < m₀) (hd : ∀ y, g y ≤ d) :
    mantissaPeriodizedDensity b g x ≤ (b / (b - 1)) * (1 + b * m₀ * d) := by
  have hk_le : b ^ (⌈Real.logb b m₀⌉ : ℤ) ≤ b * m₀ := by
    have hpow := Real.rpow_lt_rpow_of_exponent_lt hb (Int.ceil_lt_add_one (Real.logb b m₀))
    rw [Real.rpow_intCast, Real.rpow_add (by linarith), Real.rpow_logb (by linarith) hb.ne' hm₀,
      Real.rpow_one, mul_comm] at hpow
    exact hpow.le
  refine (mantissaPeriodizedDensity_le_of_mode_le_zpow hb hnn hint hunit huni hx hd
    (le_zpow_ceil_logb hb hm₀)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (by linarith [mul_le_mul_of_nonneg_right hk_le (le_trans (hnn 0) (hd 0))])
    (div_nonneg (by linarith) (by linarith))

/-- Sharp upper bound on the multiplicative mantissa periodization when $m_0 \le 0$ (independent
of any supremum bound $d$). -/
theorem mantissaPeriodizedDensity_le_of_mode_nonpos_sharp (hm₀ : m₀ ≤ 0) :
    mantissaPeriodizedDensity b g x ≤ b / (b - 1) := by
  simpa [mantissaPeriodizedDensity_def, hunit] using Real.tsum_le_of_sum_le
    (fun m : ℤ ↦ mul_nonneg (zpow_nonneg (by linarith) m) (hnn (b ^ m * x)))
    (fun F ↦ sum_mantissa_term_le_integral hb hx.1 hnn hint huni fun m _ ↦
      le_trans hm₀ (mul_nonneg (zpow_nonneg (by linarith) _) (by linarith [hx.1])))

/-- Upper bound on the multiplicative mantissa periodization when $m_0 \le 0$. -/
theorem mantissaPeriodizedDensity_le_of_mode_nonpos {d : ℝ} (hm₀ : m₀ ≤ 0) (hd : ∀ y, g y ≤ d) :
    mantissaPeriodizedDensity b g x ≤ (b / (b - 1)) * (1 + d) := by
  simpa using mantissaPeriodizedDensity_le_of_mode_le_zpow (k := 0) hb hnn hint hunit huni hx hd
    (by simp; linarith)

end MantissaUnimodalBounds

private lemma iUnion_Ico_zpow {b : ℝ} (hb : 1 < b) :
    (⋃ m : ℤ, Ico (b ^ m) (b ^ (m + 1))) = Ioi (0 : ℝ) := by
  have hb_pos : 0 < b := by linarith
  ext y; simp only [mem_iUnion, mem_Ico, mem_Ioi]; constructor
  · rintro ⟨m, h1, _⟩; exact lt_of_lt_of_le (zpow_pos hb_pos m) h1
  · intro hy
    refine ⟨⌊Real.logb b y⌋, ?_, ?_⟩
    · rw [← Real.rpow_intCast]
      exact (Real.rpow_le_rpow_of_exponent_le hb.le (Int.floor_le _)).trans_eq
        (Real.rpow_logb hb_pos hb.ne' hy)
    · rw [← Real.rpow_intCast, Int.cast_add, Int.cast_one]
      exact (Real.rpow_logb hb_pos hb.ne' hy).symm.trans_lt
        (Real.rpow_lt_rpow_of_exponent_lt hb (Int.lt_floor_add_one _))

private lemma pairwise_disjoint_Ico_zpow {b : ℝ} (hb : 1 < b) :
    Pairwise (Function.onFun Disjoint fun m : ℤ ↦ Ico (b ^ m) (b ^ (m + 1))) := fun m n hmn ↦ by
  simpa [mul_one, add_sub_cancel_right] using
    pairwise_disjoint_Ico_zpow_mul hb zero_lt_one (show m + 1 ≠ n + 1 by omega)

private lemma image_zpow_mul_Ico {b : ℝ} (hb : 1 < b) (m : ℤ) :
    (fun x : ℝ ↦ b ^ m * x) '' Ico 1 b = Ico (b ^ m) (b ^ (m + 1)) := by
  have hb_pos : 0 < b := by linarith
  have hbm : 0 < b ^ m := zpow_pos hb_pos m
  ext y; constructor
  · rintro ⟨x, ⟨hx1, hxb⟩, rfl⟩
    exact ⟨le_mul_of_one_le_right hbm.le hx1,
      by rw [zpow_add_one₀ hb_pos.ne']; exact mul_lt_mul_of_pos_left hxb hbm⟩
  · rintro ⟨h1, h2⟩
    refine ⟨y / b ^ m, ⟨(one_le_div hbm).mpr h1, ?_⟩, mul_div_cancel₀ y hbm.ne'⟩
    rw [div_lt_iff₀ hbm, mul_comm, ← zpow_add_one₀ hb_pos.ne']; exact h2

private lemma hasDerivWithinAt_zpow_mul (b : ℝ) (m : ℤ) (x : ℝ) :
    HasDerivWithinAt (fun t : ℝ ↦ b ^ m * t) (b ^ m) (Ico 1 b) x := by
  simpa using ((hasDerivAt_id x).const_mul (b ^ m)).hasDerivWithinAt

private lemma setIntegral_Ico_zpow_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℝ} (hb : 1 < b) (f : ℝ → E) (m : ℤ) :
    ∫ y in Ico (b ^ m) (b ^ (m + 1)), f y = ∫ x in Ico 1 b, (b ^ m : ℝ) • f (b ^ m * x) := by
  have hbm : 0 < b ^ m := zpow_pos (by linarith) m
  rw [← image_zpow_mul_Ico hb m, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ico (fun x _ ↦ hasDerivWithinAt_zpow_mul b m x)
    (mul_right_injective₀ hbm.ne').injOn]
  exact setIntegral_congr_fun measurableSet_Ico fun x _ ↦ by rw [abs_of_pos hbm]

private lemma integrableOn_zpow_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℝ} (hb : 1 < b) {f : ℝ → E} (hf : IntegrableOn f (Ioi 0) volume) (m : ℤ) :
    IntegrableOn (fun x : ℝ ↦ (b ^ m : ℝ) • f (b ^ m * x)) (Ico 1 b) volume := by
  have hbm : 0 < b ^ m := zpow_pos (by linarith) m
  have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ico
    (fun x _ ↦ hasDerivWithinAt_zpow_mul b m x) (mul_right_injective₀ hbm.ne').injOn f).mp
    (by rw [image_zpow_mul_Ico hb m]; exact hf.mono_set fun y hy ↦ lt_of_lt_of_le hbm hy.1)
  exact h.congr (ae_of_all _ fun x ↦ by simp [abs_of_pos hbm])

private lemma setIntegral_Ioi_eq_setIntegral_tsum_zpow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {b : ℝ} (hb : 1 < b) {f : ℝ → E}
    (hf : IntegrableOn f (Ioi 0) volume) :
    ∫ y in Ioi (0 : ℝ), f y = ∫ x in Ico 1 b, ∑' m : ℤ, (b ^ m : ℝ) • f (b ^ m * x) := by
  have hsum_norm : Summable (fun m : ℤ ↦ ∫ x in Ico 1 b, ‖(b ^ m : ℝ) • f (b ^ m * x)‖) := by
    refine (hasSum_integral_iUnion (fun _ : ℤ ↦ measurableSet_Ico) (pairwise_disjoint_Ico_zpow hb)
      (by rw [iUnion_Ico_zpow hb]; exact hf.norm)).summable.congr fun m ↦ ?_
    rw [setIntegral_Ico_zpow_scale hb (fun y ↦ ‖f y‖) m]
    exact setIntegral_congr_fun measurableSet_Ico fun x _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zpow_pos (by linarith) m), smul_eq_mul]
  rw [← iUnion_Ico_zpow hb, integral_iUnion (fun _ : ℤ ↦ measurableSet_Ico)
    (pairwise_disjoint_Ico_zpow hb) (by rw [iUnion_Ico_zpow hb]; exact hf)]
  simp_rw [setIntegral_Ico_zpow_scale hb f]
  exact integral_tsum_of_summable_integral_norm (fun m ↦ integrableOn_zpow_scale hb hf m) hsum_norm

/-- The integral of `mantissaPeriodizedDensity` over $[1, b)$ equals the integral over
$(0, \infty)$. -/
theorem integral_mantissaPeriodizedDensity_Ico_eq {b : ℝ} (hb : 1 < b) {g : ℝ → ℝ}
    (hint : IntegrableOn g (Ioi 0) volume) :
    ∫ x in Ico 1 b, mantissaPeriodizedDensity b g x = ∫ y in Ioi (0 : ℝ), g y := by
  simpa [mantissaPeriodizedDensity_def, smul_eq_mul] using
    (setIntegral_Ioi_eq_setIntegral_tsum_zpow hb hint).symm

/-- The multiplicative mantissa periodization of a probability density integrates to $1$ on
$[1, b)$. -/
theorem integral_mantissaPeriodizedDensity_Ico {b : ℝ} (hb : 1 < b) {g : ℝ → ℝ}
    (hint : IntegrableOn g (Ioi 0) volume) (hunit : ∫ y in Ioi (0 : ℝ), g y = 1) :
    ∫ x in Ico 1 b, mantissaPeriodizedDensity b g x = 1 := by
  rw [integral_mantissaPeriodizedDensity_Ico_eq hb hint, hunit]

/-- Multiplicative periodization identity for base-$b$ logarithmic Fourier integrals on
$(0, \infty)$. -/
theorem integral_stdExp_logb_eq_integral_mantissaPeriodizedDensity {b : ℝ} (hb : 1 < b)
    {g : ℝ → ℝ} (hint : IntegrableOn g (Ioi 0) volume) (h : ℤ) :
    ∫ y in Ioi (0 : ℝ), (g y : ℂ) * CircleMethod.stdExp ((h : ℝ) * Real.logb b y) =
      ∫ x in Ico 1 b,
        (mantissaPeriodizedDensity b g x : ℂ) * CircleMethod.stdExp ((h : ℝ) * Real.logb b x) := by
  have hb_pos : 0 < b := by linarith
  have hF_int : IntegrableOn (fun y : ℝ ↦
      (g y : ℂ) * CircleMethod.stdExp ((h : ℝ) * Real.logb b y)) (Ioi 0) volume :=
    Integrable.mono' hint.norm
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hint.1).mul
        ((CircleMethod.continuous_stdExp.measurable.comp
          (measurable_const.mul (Real.measurable_log.div_const _))).aestronglyMeasurable))
      (ae_of_all _ fun y ↦ by simp [Complex.norm_real, CircleMethod.norm_stdExp])
  rw [setIntegral_Ioi_eq_setIntegral_tsum_zpow hb hF_int]
  refine setIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
  have hterm : ∀ m : ℤ, (b ^ m : ℝ) •
      ((g (b ^ m * x) : ℂ) * CircleMethod.stdExp ((h : ℝ) * Real.logb b (b ^ m * x))) =
      ((b ^ m * g (b ^ m * x) : ℝ) : ℂ) * CircleMethod.stdExp ((h : ℝ) * Real.logb b x) :=
      fun m ↦ by
    have hlog : Real.logb b (b ^ m * x) = (m : ℝ) + Real.logb b x := by
      rw [Real.logb_mul (zpow_ne_zero m hb_pos.ne') (by linarith [hx.1]),
        ← Real.rpow_intCast b m, Real.logb_rpow hb_pos hb.ne']
    have hexp : CircleMethod.stdExp ((h : ℝ) * Real.logb b (b ^ m * x)) =
        CircleMethod.stdExp ((h : ℝ) * Real.logb b x) := by
      rw [hlog, show (h : ℝ) * ((m : ℝ) + Real.logb b x) =
        (h : ℝ) * Real.logb b x + ((h * m : ℤ) : ℝ) by push_cast; ring,
        CircleMethod.stdExp_add_intCast]
    simp only [Complex.real_smul, hexp]; push_cast; ring
  simp_rw [hterm, tsum_mul_right, ← Complex.ofReal_tsum, mantissaPeriodizedDensity_def]

private lemma norm_integral_stdExp_logb_le_of_mantissaPeriodized_le {b c : ℝ} (hb : 1 < b)
    {g : ℝ → ℝ} (hnn : ∀ y, 0 ≤ g y) (hint : IntegrableOn g (Ioi 0) volume)
    (hunit : ∫ t in Ioi (0 : ℝ), g t = 1)
    (hbd : ∀ x ∈ Ico 1 b, mantissaPeriodizedDensity b g x ≤ c) {h : ℤ} (hh : h ≠ 0) :
    ‖∫ y in Ioi (0 : ℝ), (g y : ℂ) * CircleMethod.stdExp ((h : ℝ) * Real.logb b y)‖ ≤
      Real.sqrt (1 - 1 / (4 * (b * Real.log b * c) ^ 2)) := by
  rw [integral_stdExp_logb_eq_integral_mantissaPeriodizedDensity hb hint h]
  refine norm_integral_stdExp_logb_le_of_mantissa_density_le hb
    (integral_mantissaPeriodizedDensity_Ico hb hint hunit) ?_ hh
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  exact ⟨mantissaPeriodizedDensity_nonneg (by linarith) hnn x, hbd x hx⟩

section MantissaFourierBounds
variable {b m₀ : ℝ} (hb : 1 < b) {g : ℝ → ℝ} (hnn : ∀ y, 0 ≤ g y)
  (hint : IntegrableOn g (Ioi 0) volume) (hunit : ∫ t in Ioi (0 : ℝ), g t = 1)
  (huni : IsUnimodalAt g m₀) {h : ℤ} (hh : h ≠ 0)
include hb hnn hint hunit huni hh

/-- Fourier bound for a unimodal density on $(0, \infty)$ with mode $m_0 \le b^k$. -/
theorem norm_integral_stdExp_logb_le_of_isUnimodalAt_mode_le_zpow {d : ℝ} {k : ℤ}
    (hd : ∀ y, g y ≤ d) (hmk : m₀ ≤ b ^ k) :
    ‖∫ y in Ioi (0 : ℝ), (g y : ℂ) * CircleMethod.stdExp ((h : ℝ) * Real.logb b y)‖ ≤
      Real.sqrt (1 - 1 / (4 * (b * Real.log b * ((b / (b - 1)) * (1 + b ^ k * d))) ^ 2)) :=
  norm_integral_stdExp_logb_le_of_mantissaPeriodized_le hb hnn hint hunit
    (fun _ hx ↦ mantissaPeriodizedDensity_le_of_mode_le_zpow hb hnn hint hunit huni hx hd hmk) hh

/-- Scale-invariant Fourier bound for a unimodal density on $(0, \infty)$ with $m_0 > 0$. -/
theorem norm_integral_stdExp_logb_le_of_isUnimodalAt_mode_pos {d : ℝ} (hm₀ : 0 < m₀)
    (hd : ∀ y, g y ≤ d) :
    ‖∫ y in Ioi (0 : ℝ), (g y : ℂ) * CircleMethod.stdExp ((h : ℝ) * Real.logb b y)‖ ≤
      Real.sqrt (1 - 1 / (4 * (b * Real.log b * ((b / (b - 1)) * (1 + b * m₀ * d))) ^ 2)) :=
  norm_integral_stdExp_logb_le_of_mantissaPeriodized_le hb hnn hint hunit
    (fun _ hx ↦ mantissaPeriodizedDensity_le_of_mode_pos hb hnn hint hunit huni hx hm₀ hd) hh

/-- Fourier bound for a unimodal density on $(0, \infty)$ with $m_0 \le 0$. -/
theorem norm_integral_stdExp_logb_le_of_isUnimodalAt_mode_nonpos (hm₀ : m₀ ≤ 0) :
    ‖∫ y in Ioi (0 : ℝ), (g y : ℂ) * CircleMethod.stdExp ((h : ℝ) * Real.logb b y)‖ ≤
      Real.sqrt (1 - 1 / (4 * (b * Real.log b * (b / (b - 1))) ^ 2)) :=
  norm_integral_stdExp_logb_le_of_mantissaPeriodized_le hb hnn hint hunit
    (fun _ hx ↦ mantissaPeriodizedDensity_le_of_mode_nonpos_sharp hb hnn hint hunit huni hx hm₀) hh

end MantissaFourierBounds

/-! ### Section 5: $C^1$ pushforward absolute continuity and unit-modulus characterization -/

private lemma volume_preimage_inter_null_of_injOn {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {t I : Set ℝ} (ht_meas : MeasurableSet t) (ht_null : volume t = 0)
    (hI_meas : MeasurableSet I) (hinj : InjOn f I) (hderiv_ne : ∀ y ∈ I, deriv f y ≠ 0) :
    volume (f ⁻¹' t ∩ I) = 0 := by
  set E : Set ℝ := f ⁻¹' t ∩ I
  have hE_meas : MeasurableSet E := (ht_meas.preimage hf.continuous.measurable).inter hI_meas
  have hlint : ∫⁻ y in E, ENNReal.ofReal |deriv f y| = 0 := by
    have hch := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul hE_meas
      (fun y _ ↦ (hf.differentiable one_ne_zero y).hasDerivAt.hasDerivWithinAt)
      (hinj.mono inter_subset_right) (fun _ ↦ (1 : ℝ≥0∞))
    simp only [mul_one, setLIntegral_one] at hch
    rw [← hch]; exact measure_mono_null (fun _ ⟨_, ⟨hyt, _⟩, hy⟩ ↦ hy ▸ hyt) ht_null
  have hae' : ∀ᵐ y ∂(volume.restrict E), ENNReal.ofReal |deriv f y| = 0 :=
    (lintegral_eq_zero_iff (ENNReal.continuous_ofReal.measurable.comp
      (continuous_abs.comp (hf.continuous_deriv le_rfl)).measurable)).mp hlint
  rw [ae_iff, Measure.restrict_apply' hE_meas] at hae'
  refine measure_mono_null ?_ hae'
  intro y hy
  exact ⟨(ENNReal.ofReal_pos.mpr (abs_pos.mpr (hderiv_ne y hy.2))).ne', hy⟩

/-- Pushforward of an absolutely continuous measure on $\mathbb{R}$ under a $C^1$ map with a
countable critical set remains absolutely continuous with respect to Lebesgue measure. -/
theorem absolutelyContinuous_map_of_contDiff_countable_critical {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hcrit : {x : ℝ | deriv f x = 0}.Countable)
    {ν : Measure ℝ} (hν : ν ≪ volume) : ν.map f ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun s hs_meas hs_null ↦ ?_
  rw [Measure.map_apply hf.continuous.measurable hs_meas]
  refine hν ?_
  set S_pos : Set (ℚ × ℚ) := {p | (p.1 : ℝ) < p.2 ∧ ∀ y ∈ Ioo (p.1 : ℝ) p.2, 0 < deriv f y}
  set S_neg : Set (ℚ × ℚ) := {p | (p.1 : ℝ) < p.2 ∧ ∀ y ∈ Ioo (p.1 : ℝ) p.2, deriv f y < 0}
  have hrat_cov : ∀ {U : Set ℝ} {x : ℝ}, IsOpen U → x ∈ U →
      ∃ p : ℚ × ℚ, (p.1 : ℝ) < p.2 ∧ x ∈ Ioo (p.1 : ℝ) p.2 ∧ Ioo (p.1 : ℝ) p.2 ⊆ U := by
    intro U x hU hxU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
    obtain ⟨q₁, hq₁, hq₁x⟩ := exists_rat_btwn (sub_lt_self x hε)
    obtain ⟨q₂, hxq₂, hq₂⟩ := exists_rat_btwn (lt_add_of_pos_right x hε)
    exact ⟨(q₁, q₂), lt_trans hq₁x hxq₂, ⟨hq₁x, hxq₂⟩, fun y hy ↦
      hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])⟩
  have hcov : f ⁻¹' s ⊆ {x : ℝ | deriv f x = 0} ∪ (⋃ p ∈ S_pos, f ⁻¹' s ∩ Ioo (p.1 : ℝ) p.2) ∪
      (⋃ p ∈ S_neg, f ⁻¹' s ∩ Ioo (p.1 : ℝ) p.2) := fun x hxs ↦ by
    by_cases hx : deriv f x = 0
    · exact Or.inl (Or.inl hx)
    · have hcont := hf.continuous_deriv le_rfl
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · obtain ⟨p, hp1, hxp, hpU⟩ := hrat_cov (isOpen_lt hcont continuous_const) hlt
        exact Or.inr (mem_biUnion (x := p) ⟨hp1, fun y hy ↦ hpU hy⟩ ⟨hxs, hxp⟩)
      · obtain ⟨p, hp1, hxp, hpU⟩ := hrat_cov (isOpen_lt continuous_const hcont) hgt
        exact Or.inl (Or.inr (mem_biUnion (x := p) ⟨hp1, fun y hy ↦ hpU hy⟩ ⟨hxs, hxp⟩))
  refine measure_mono_null hcov (measure_union_null (measure_union_null (hcrit.measure_zero volume)
    ((measure_biUnion_null_iff (Set.to_countable S_pos)).mpr fun p hp ↦
      volume_preimage_inter_null_of_injOn hf hs_meas hs_null measurableSet_Ioo
        (strictMonoOn_of_deriv_pos (convex_Ioo _ _) hf.continuous.continuousOn
          fun y hy ↦ hp.2 y (by simpa [interior_Ioo] using hy)).injOn fun y hy ↦ (hp.2 y hy).ne'))
    ((measure_biUnion_null_iff (Set.to_countable S_neg)).mpr fun p hp ↦
      volume_preimage_inter_null_of_injOn hf hs_meas hs_null measurableSet_Ioo
        (strictAntiOn_of_deriv_neg (convex_Ioo _ _) hf.continuous.continuousOn
          fun y hy ↦ hp.2 y (by simpa [interior_Ioo] using hy)).injOn fun y hy ↦ (hp.2 y hy).ne))

/-- Pushforward of an absolutely continuous measure on $\mathbb{R}$ under a $C^1$ map with
finitely many critical points remains absolutely continuous with respect to Lebesgue measure. -/
theorem absolutelyContinuous_map_of_contDiff_finite_critical {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hcrit : {x : ℝ | deriv f x = 0}.Finite)
    {ν : Measure ℝ} (hν : ν ≪ volume) : ν.map f ≪ volume :=
  absolutelyContinuous_map_of_contDiff_countable_critical hf hcrit.countable hν

private lemma stdExp_re_eq_one_iff (t : ℝ) :
    (CircleMethod.stdExp t).re = 1 ↔ ∃ z : ℤ, t = z := by
  refine ⟨fun hre1 ↦ ?_, fun ⟨z, hz⟩ ↦ by rw [hz, CircleMethod.stdExp_intCast]; rfl⟩
  have hsq : (CircleMethod.stdExp t).im ^ 2 = 0 := by
    have h1 := congrArg (· ^ 2) (CircleMethod.norm_stdExp t)
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by positivity), one_pow, hre1, one_pow] at h1
    linarith
  have hexp : CircleMethod.stdExp t = 1 :=
    Complex.ext (by rw [hre1, Complex.one_re]) (by rw [sq_eq_zero_iff.mp hsq, Complex.one_im])
  rw [CircleMethod.stdExp_def, Complex.exp_eq_one_iff] at hexp
  obtain ⟨z, hz⟩ := hexp
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have heq : (t : ℂ) = (z : ℂ) := mul_left_cancel₀ h2piI (hz.trans (by ring))
  exact ⟨z, by exact_mod_cast heq⟩

/-- Characterization of $\int e(h x)\, d\mu(x) = 1$ for a probability measure $\mu$ on
$\mathbb{R}$ and a nonzero integer $h$. -/
theorem integral_stdExp_eq_one_iff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {h : ℤ} (hh : h ≠ 0) :
    ∫ x, CircleMethod.stdExp ((h : ℝ) * x) ∂μ = 1 ↔
      ∀ᵐ x ∂μ, ∃ z : ℤ, x = (z : ℝ) / h := by
  have hh_real : (h : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hh
  have hint_exp : Integrable (fun x : ℝ ↦ CircleMethod.stdExp ((h : ℝ) * x)) μ :=
    Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop)
      (ae_of_all _ fun x ↦ by simp [CircleMethod.norm_stdExp])
  constructor
  · intro heq
    have hre_able : Integrable (fun x : ℝ ↦ (CircleMethod.stdExp ((h : ℝ) * x)).re) μ :=
      Complex.reCLM.integrable_comp hint_exp
    have hsub_zero : ∫ x, (1 - (CircleMethod.stdExp ((h : ℝ) * x)).re) ∂μ = 0 := by
      rw [integral_sub (integrable_const 1) hre_able, integral_const, probReal_univ,
        smul_eq_mul, mul_one,
        show ∫ x, (CircleMethod.stdExp ((h : ℝ) * x)).re ∂μ = 1 by
          simpa [heq] using ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_exp,
        sub_self]
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun x ↦ sub_nonneg.mpr <|
        (Complex.re_le_norm _).trans_eq (CircleMethod.norm_stdExp _))
      ((integrable_const 1).sub hre_able)).mp hsub_zero
    filter_upwards [hae] with x hx
    have hre1 : (CircleMethod.stdExp ((h : ℝ) * x)).re = 1 := by
      have : 1 - (CircleMethod.stdExp ((h : ℝ) * x)).re = 0 := hx; linarith
    obtain ⟨z, hz⟩ := (stdExp_re_eq_one_iff _).mp hre1
    exact ⟨z, by field_simp [hh_real]; linarith⟩
  · intro hae
    have hcongr : (fun x : ℝ ↦ CircleMethod.stdExp ((h : ℝ) * x)) =ᵐ[μ] fun _ ↦ (1 : ℂ) :=
      hae.mono fun x ⟨z, hz⟩ ↦ by
        dsimp; rw [hz, mul_div_cancel₀ _ hh_real, CircleMethod.stdExp_intCast]
    rw [integral_congr_ae hcongr, integral_const, probReal_univ, Complex.real_smul]
    simp

/-- Characterization of unit modulus $\left|\int e(h x)\, d\mu(x)\right| = 1$ for a probability
measure $\mu$ on $\mathbb{R}$ and a nonzero integer $h$. -/
theorem norm_integral_stdExp_eq_one_iff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {h : ℤ} (hh : h ≠ 0) :
    ‖∫ x, CircleMethod.stdExp ((h : ℝ) * x) ∂μ‖ = 1 ↔
      ∃ a ∈ Ico (0 : ℝ) 1, ∀ᵐ x ∂μ, ∃ z : ℤ, x = a + (z : ℝ) / h := by
  have hh_real : (h : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hh
  constructor
  · intro hnorm
    set I : ℂ := ∫ x, CircleMethod.stdExp ((h : ℝ) * x) ∂μ
    set θ : ℝ := Complex.arg I / (2 * Real.pi)
    have hI_std : I = CircleMethod.stdExp θ := by
      rw [show I = Complex.exp ((Complex.arg I : ℂ) * Complex.I) by
          simpa [hnorm] using (Complex.norm_mul_exp_arg_mul_I I).symm, CircleMethod.stdExp_def]
      congr 1; simp only [θ]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    set a : ℝ := Int.fract (θ / (h : ℝ))
    have hha : CircleMethod.stdExp ((h : ℝ) * a) = I := by
      rw [hI_std, show θ = (h : ℝ) * a + ((h * ⌊θ / (h : ℝ)⌋ : ℤ) : ℝ) by
        have hfl := Int.fract_add_floor (θ / (h : ℝ))
        push_cast; field_simp [hh_real] at hfl ⊢; linarith, CircleMethod.stdExp_add_intCast]
    have hmeas_sub : Measurable (fun x : ℝ ↦ x - a) := measurable_id.sub_const a
    have : IsProbabilityMeasure (μ.map (fun x : ℝ ↦ x - a)) :=
      ⟨by rw [Measure.map_apply hmeas_sub MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have hmap_eq : ∫ y, CircleMethod.stdExp ((h : ℝ) * y) ∂(μ.map (fun x : ℝ ↦ x - a)) = 1 := by
      rw [integral_map hmeas_sub.aemeasurable (by fun_prop : Continuous fun y : ℝ ↦
            CircleMethod.stdExp ((h : ℝ) * y)).aestronglyMeasurable,
        show (fun x : ℝ ↦ CircleMethod.stdExp ((h : ℝ) * (x - a))) =
            fun x : ℝ ↦ CircleMethod.stdExp (-((h : ℝ) * a)) * CircleMethod.stdExp ((h : ℝ) * x) by
          ext x; rw [← CircleMethod.stdExp_add]; congr 1; ring,
        integral_const_mul, show ∫ x, CircleMethod.stdExp ((h : ℝ) * x) ∂μ = I from rfl, ← hha,
        CircleMethod.stdExp_neg, inv_mul_cancel₀ (CircleMethod.stdExp_ne_zero _)]
    refine ⟨a, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
    filter_upwards [ae_of_ae_map hmeas_sub.aemeasurable
      ((integral_stdExp_eq_one_iff hh).mp hmap_eq)] with x ⟨z, hz⟩
    exact ⟨z, by linarith⟩
  · rintro ⟨a, _, hae⟩
    have hcongr : (fun x : ℝ ↦ CircleMethod.stdExp ((h : ℝ) * x)) =ᵐ[μ]
        fun _ ↦ CircleMethod.stdExp ((h : ℝ) * a) := hae.mono fun x ⟨z, hz⟩ ↦ by
      dsimp; rw [hz, mul_add, mul_div_cancel₀ _ hh_real, CircleMethod.stdExp_add_intCast]
    rw [integral_congr_ae hcongr, integral_const, probReal_univ, Complex.real_smul,
      Complex.ofReal_one, one_mul, CircleMethod.norm_stdExp]

private lemma false_of_ae_in_countable_range {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ ≪ volume) {f : ℤ → ℝ} (hae : ∀ᵐ x ∂μ, ∃ z : ℤ, x = f z) : False := by
  have huniv : μ univ = 0 := by
    rw [← union_compl_self (range f)]
    refine measure_union_null (hμ (countable_range f |>.measure_zero volume)) ?_
    refine measure_mono_null ?_ (ae_iff.mp hae)
    intro x hx ⟨z, hz⟩; exact hx ⟨z, hz.symm⟩
  exact one_ne_zero (measure_univ.symm.trans huniv)

/-- Every probability measure $\mu \ll \mathrm{volume}$ has Fourier coefficients strictly smaller
than $1$ in modulus at every nonzero integer frequency. -/
theorem norm_integral_stdExp_lt_one_of_ac {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ ≪ volume) {h : ℤ} (hh : h ≠ 0) :
    ‖∫ x, CircleMethod.stdExp ((h : ℝ) * x) ∂μ‖ < 1 := by
  refine lt_of_le_of_ne ((norm_integral_le_integral_norm _).trans_eq
    (by simp [CircleMethod.norm_stdExp, probReal_univ])) fun heq ↦ ?_
  obtain ⟨_, _, hae⟩ := (norm_integral_stdExp_eq_one_iff hh).mp heq
  exact false_of_ae_in_countable_range hμ hae

/-- Every probability measure $\mu \ll \mathrm{volume}$ supported on $(0, \infty)$ satisfies
$\left|\int e(h \log_b x)\, d\mu(x)\right| < 1$ for every $b > 1$ and nonzero integer $h$. -/
theorem norm_integral_stdExp_logb_lt_one_of_ac {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ ≪ volume) {b : ℝ} (hb : 1 < b) (hpos : ∀ᵐ x ∂μ, 0 < x) {h : ℤ} (hh : h ≠ 0) :
    ‖∫ x, CircleMethod.stdExp ((h : ℝ) * Real.logb b x) ∂μ‖ < 1 := by
  have hlog_meas : Measurable (Real.logb b) := Real.measurable_log.div_const _
  have : IsProbabilityMeasure (μ.map (Real.logb b)) :=
    ⟨by rw [Measure.map_apply hlog_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  rw [← integral_map hlog_meas.aemeasurable
    (by fun_prop : Continuous fun y : ℝ ↦ CircleMethod.stdExp ((h : ℝ) * y)).aestronglyMeasurable]
  refine lt_of_le_of_ne ((norm_integral_le_integral_norm _).trans_eq
    (by simp [CircleMethod.norm_stdExp, probReal_univ])) fun heq ↦ ?_
  obtain ⟨a, _, hae_map⟩ := (norm_integral_stdExp_eq_one_iff hh).mp heq
  refine false_of_ae_in_countable_range hμ (f := fun z : ℤ ↦ b ^ (a + (z : ℝ) / h)) ?_
  filter_upwards [ae_of_ae_map hlog_meas.aemeasurable hae_map, hpos] with x ⟨z, hz⟩ hxpos
  exact ⟨z, by rw [← hz, Real.rpow_logb (by linarith) hb.ne' hxpos]⟩

end PaperLib.ProbabilityTheory
