module

public import PaperLib.Analysis.FractionalCalculus.WeylDifferintegral
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.FourierTransform

import PaperLib.Analysis.FractionalCalculus.PrabhakarKernel
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Angular Fourier Multipliers and Convolution Intertwining for Weyl Differintegrals

Develops the standard ($e^{-i\lambda x}$) and forward-phase ($e^{+i\lambda x}$) angular-frequency
Fourier transforms on $\mathbb{R}$, proves the classical $L^1(\mathbb{R})$ and Schwartz-space
Weyl–Riemann–Liouville Fourier multiplier identities across all complex orders $\nu \in \mathbb{C}$,
and establishes single-Schwartz-factor convolution intertwining for whole-line Weyl fractional
integrals and differintegrals.

## Main declarations

- `MeasureTheory.angularFourier`, `MeasureTheory.angularFourierPos`,
  `MeasureTheory.angularFourier_def`, `MeasureTheory.angularFourierPos_def`,
  `MeasureTheory.angularFourierPos_eq_angularFourier_neg`,
  `MeasureTheory.angularFourier_eq_fourier`, `MeasureTheory.angularFourierPos_eq_fourier`,
  `MeasureTheory.continuous_angularFourier`, `MeasureTheory.continuous_angularFourierPos`:
  angular-frequency Fourier conventions, bridges to Mathlib's unit-frequency `𝓕`, and continuity.
- `MeasureTheory.fourier_weyl_multiplier_of_integrable`,
  `MeasureTheory.angularFourier_weyl_multiplier_of_integrable`,
  `MeasureTheory.angularFourierPos_weyl_multiplier_of_integrable`,
  `MeasureTheory.angularFourier_weyl_multiplier_of_integrable_of_re_nonneg`,
  `MeasureTheory.angularFourierPos_weyl_multiplier_of_integrable_of_re_nonneg`:
  classical $L^1(\mathbb{R})$ Weyl Fourier multiplier identities across all $\nu \in \mathbb{C}$.
- `MeasureTheory.fourier_weyl_multiplier_schwartz`,
  `MeasureTheory.angularFourier_weyl_multiplier_schwartz`,
  `MeasureTheory.angularFourierPos_weyl_multiplier_schwartz`,
  `MeasureTheory.angularFourier_weyl_multiplier_schwartz_of_re_nonneg`,
  `MeasureTheory.angularFourierPos_weyl_multiplier_schwartz_of_re_nonneg`:
  Schwartz-space specializations of the Weyl Fourier multiplier theorems.
- `MeasureTheory.weylComplexIntegral_convolution_schwartz_right`,
  `MeasureTheory.weylComplexIntegral_convolution_schwartz_left`,
  `MeasureTheory.weylComplexDifferintegral_convolution_schwartz_right`,
  `MeasureTheory.weylComplexDifferintegral_convolution_schwartz_left`:
  single-Schwartz-factor convolution intertwining across all $\nu \in \mathbb{C}$.
-/

@[expose] public section

open Complex Filter FourierTransform MeasureTheory Set
open scoped ContDiff Convolution ENNReal LineDeriv SchwartzMap Topology

namespace MeasureTheory

/-! ### Private Auxiliary Lemmas -/

private lemma sub_floor_add_one_re_lt_zero (ν : ℂ) :
    (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)).re < 0 := by
  rw [Complex.sub_re, Complex.natCast_re, Nat.cast_add, Nat.cast_one]
  linarith [Nat.lt_floor_add_one ν.re]

private lemma continuous_fourier_of_integrable {f : ℝ → ℂ} (hf : Integrable f volume) :
    Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

private lemma integral_fourier_mul_eq_flip {f g : ℝ → ℂ} (hf : Integrable f volume)
    (hg : Integrable g volume) :
    ∫ x : ℝ, 𝓕 f x * g x = ∫ ξ : ℝ, f ξ * 𝓕 g ξ := by
  have hflip := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ ℝ) (μ := volume) (ν := volume)
    Real.continuous_fourierChar continuous_inner hf hg
  have hL : (innerₗ ℝ).flip = innerₗ ℝ :=
    LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ real_inner_comm x y
  rw [hL] at hflip
  simp only [ContinuousLinearMap.mul_apply'] at hflip
  exact hflip

private lemma slitPlane_add_two_pi_I_mul (ε : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    (ε : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; right
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  simp [mul_ne_zero hpi hξ]

private lemma integrable_one_add_norm_pow_mul_schwartz (k : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ (1 + ‖x‖) ^ k * ‖φ x‖) volume := by
  let S : ℝ := 2 ^ (k + 2) *
    ((Finset.Iic (k + 2, 0)).sup fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) φ
  have hdom : Integrable (fun x : ℝ ↦ S * (1 + ‖x‖) ^ (-2 : ℝ)) volume :=
    (integrable_one_add_norm (by simp : (Module.finrank ℝ ℝ : ℝ) < 2)).const_mul S
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ (1 + ‖x‖) ^ k * ‖φ x‖) volume :=
    ((by fun_prop : Continuous fun x : ℝ ↦ (1 + ‖x‖) ^ k).mul
      φ.continuous.norm).aestronglyMeasurable
  refine hdom.mono' hm (Eventually.of_forall fun x ↦ ?_)
  have hpos : 0 < 1 + ‖x‖ := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg hpos.le,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos hpos 2)]
  have hdec := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k + 2, 0))
    le_rfl le_rfl φ x
  simp only [norm_iteratedFDeriv_zero] at hdec
  calc (1 + ‖x‖) ^ k * ‖φ x‖ * (1 + ‖x‖) ^ 2
      = (1 + ‖x‖) ^ (k + 2) * ‖φ x‖ := by rw [pow_add]; ring
    _ ≤ S := hdec

private lemma schwartz_derivCLM_iterate_apply (n : ℕ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (((SchwartzMap.derivCLM ℂ ℂ)^[n] φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x =
      iteratedDeriv n (φ : ℝ → ℂ) x := by
  induction n generalizing φ with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (SchwartzMap.derivCLM ℂ ℂ φ), iteratedDeriv_succ']; rfl

/-! ### Angular Fourier Conventions -/

/-- Standard ($e^{-i\lambda x}$) angular-frequency Fourier transform on $\mathbb{R}$:
$\widehat{f}(\lambda) = \int_{-\infty}^\infty e^{-i\lambda x} f(x)\,\mathrm{d}x$. -/
noncomputable def angularFourier (f : ℝ → ℂ) (lam : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-(Complex.I * (lam : ℂ) * (x : ℂ))) * f x

/-- Forward-phase ($e^{+i\lambda x}$) angular-frequency Fourier transform on $\mathbb{R}$:
$\mathcal{F}_+[f](\lambda) = \int_{-\infty}^\infty e^{i\lambda x} f(x)\,\mathrm{d}x$. -/
noncomputable def angularFourierPos (f : ℝ → ℂ) (lam : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (Complex.I * (lam : ℂ) * (x : ℂ)) * f x

lemma angularFourier_def (f : ℝ → ℂ) (lam : ℝ) :
    angularFourier f lam = ∫ x : ℝ, Complex.exp (-(Complex.I * (lam : ℂ) * (x : ℂ))) * f x :=
  rfl

lemma angularFourierPos_def (f : ℝ → ℂ) (lam : ℝ) :
    angularFourierPos f lam = ∫ x : ℝ, Complex.exp (Complex.I * (lam : ℂ) * (x : ℂ)) * f x :=
  rfl

@[simp, grind =]
lemma angularFourier_zero (lam : ℝ) : angularFourier (fun _ ↦ (0 : ℂ)) lam = 0 := by
  simp [angularFourier_def]

lemma angularFourierPos_zero (lam : ℝ) : angularFourierPos (fun _ ↦ (0 : ℂ)) lam = 0 := by
  simp [angularFourierPos_def]

/-- `angularFourierPos` is `angularFourier` evaluated at the negated angular frequency. -/
@[simp, grind =]
theorem angularFourierPos_eq_angularFourier_neg (f : ℝ → ℂ) (lam : ℝ) :
    angularFourierPos f lam = angularFourier f (-lam) := by
  simp [angularFourier_def, angularFourierPos_def]

/-- Bridge between `angularFourier` and Mathlib's unit-frequency Fourier transform `𝓕`:
$\widehat{f}(\lambda) = (\mathcal{F} f)(\lambda / (2\pi))$. -/
theorem angularFourier_eq_fourier (f : ℝ → ℂ) (lam : ℝ) :
    angularFourier f lam = 𝓕 f (lam / (2 * Real.pi)) := by
  rw [angularFourier_def, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  simp only [smul_eq_mul]
  congr 2; push_cast; field_simp [hpi]

/-- Bridge between `angularFourierPos` and Mathlib's unit-frequency Fourier transform `𝓕`:
$\mathcal{F}_+[f](\lambda) = (\mathcal{F} f)(-\lambda / (2\pi))$. -/
theorem angularFourierPos_eq_fourier (f : ℝ → ℂ) (lam : ℝ) :
    angularFourierPos f lam = 𝓕 f (-lam / (2 * Real.pi)) := by
  rw [angularFourierPos_eq_angularFourier_neg, angularFourier_eq_fourier]

/-- Continuity of `angularFourier f` for $f \in L^1(\mathbb{R})$. -/
theorem continuous_angularFourier {f : ℝ → ℂ} (hf : Integrable f volume) :
    Continuous (angularFourier f) := by
  rw [show angularFourier f = fun lam : ℝ ↦ 𝓕 f (lam / (2 * Real.pi)) from
    funext (angularFourier_eq_fourier f)]
  exact (continuous_fourier_of_integrable hf).comp (continuous_id.div_const _)

/-- Continuity of `angularFourierPos f` for $f \in L^1(\mathbb{R})$. -/
theorem continuous_angularFourierPos {f : ℝ → ℂ} (hf : Integrable f volume) :
    Continuous (angularFourierPos f) := by
  rw [show angularFourierPos f = fun lam : ℝ ↦ angularFourier f (-lam) from
    funext (angularFourierPos_eq_angularFourier_neg f)]
  exact (continuous_angularFourier hf).comp continuous_neg

/-! ### Damped Weyl Kernel and $L^1$ Tail Estimates -/

private lemma integrable_damped_weyl_kernel {ν : ℂ} (hν : ν.re < 0) {ε : ℝ} (hε : 0 < ε) :
    Integrable ((Ioi (0 : ℝ)).indicator (fun t : ℝ ↦
      (Complex.Gamma (-ν))⁻¹ * Complex.exp (-(ε : ℂ) * (t : ℂ)) * (t : ℂ) ^ (-ν - 1))) volume := by
  rw [integrable_indicator_iff measurableSet_Ioi]
  have hbase := Complex.integrableOn_cexp_neg_mul_cpow_Ioi (μ := -ν) (s := (ε : ℂ))
    (by simp; linarith) (by simp; linarith)
  simpa [IntegrableOn, mul_assoc] using hbase.const_mul (Complex.Gamma (-ν))⁻¹

private lemma fourier_damped_weyl_kernel {ν : ℂ} (hν : ν.re < 0) {ε : ℝ} (hε : 0 < ε) (ξ : ℝ) :
    𝓕 ((Ioi (0 : ℝ)).indicator (fun t : ℝ ↦
        (Complex.Gamma (-ν))⁻¹ * Complex.exp (-(ε : ℂ) * (t : ℂ)) * (t : ℂ) ^ (-ν - 1))) ξ =
      ((ε : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ ν := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hrew : (fun t : ℝ ↦
        Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) •
          (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦
            (Complex.Gamma (-ν))⁻¹ * Complex.exp (-(ε : ℂ) * (t : ℂ)) * (t : ℂ) ^ (-ν - 1)) t) =
      (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ (Complex.Gamma (-ν))⁻¹ *
        (Complex.exp (-((ε : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) * (t : ℂ)) *
          (t : ℂ) ^ (-ν - 1))) := by
    ext t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · simp only [indicator_of_mem ht, smul_eq_mul]
      rw [show Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) *
          ((Complex.Gamma (-ν))⁻¹ * Complex.exp (-(ε : ℂ) * (t : ℂ)) * (t : ℂ) ^ (-ν - 1)) =
        (Complex.Gamma (-ν))⁻¹ * ((Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) *
          Complex.exp (-(ε : ℂ) * (t : ℂ))) * (t : ℂ) ^ (-ν - 1)) by ring, ← Complex.exp_add]
      congr 3; push_cast; ring
    · simp [ht]
  rw [hrew, integral_indicator measurableSet_Ioi, integral_const_mul,
    Complex.integral_cexp_neg_mul_cpow_Ioi (μ := -ν)
      (s := (ε : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ))
      (by simp; linarith) (by simp; linarith)]
  have hΓ : Complex.Gamma (-ν) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  simp [hΓ, inv_mul_cancel_left₀]

private lemma weyl_local_integrable {ν : ℂ} (hν : ν.re < 0) {f : ℝ → ℂ}
    (hf : Integrable f volume) :
    (∀ᵐ x : ℝ, IntegrableOn (fun t : ℝ ↦ t ^ (-ν.re - 1) * ‖f (x - t)‖) (Ioc 0 1) volume) ∧
      Integrable (fun x : ℝ ↦ ∫ t in Ioc (0 : ℝ) 1, t ^ (-ν.re - 1) * ‖f (x - t)‖) volume := by
  let K : ℝ → ℝ := (Ioc (0 : ℝ) 1).indicator (fun t : ℝ ↦ t ^ (-ν.re - 1))
  have hK_int : Integrable K volume := by
    rw [integrable_indicator_iff measurableSet_Ioc,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hconv_int : Integrable (K ⋆[ContinuousLinearMap.mul ℝ ℝ] (fun u : ℝ ↦ ‖f u‖)) volume :=
    hK_int.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hf.norm
  have hK_meas : AEStronglyMeasurable K volume := hK_int.aestronglyMeasurable
  have hae_ex : ∀ᵐ x : ℝ, Integrable (fun t : ℝ ↦ K t * ‖f (x - t)‖) volume := by
    have hprod_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.2 * ‖f (p.1 - p.2)‖)
        (volume.prod volume) :=
      (hK_meas.comp_snd).mul
        ((hf.norm.aestronglyMeasurable.comp_fst).comp_measurePreserving
          (measurePreserving_sub_prod volume volume))
    have hprod_fin : ∫⁻ p : ℝ × ℝ, ‖K p.2 * ‖f (p.1 - p.2)‖‖ₑ ∂(volume.prod volume) < ⊤ := by
      rw [lintegral_prod_symm _ hprod_meas.eNorm]
      have hinner : ∀ t : ℝ, (∫⁻ x : ℝ, ‖K t * ‖f (x - t)‖‖ₑ) =
          ‖K t‖ₑ * ∫⁻ y : ℝ, ‖f y‖ₑ := fun t ↦ by
        simp_rw [eNorm_mul, eNorm_norm]
        have hm : AEMeasurable (fun x : ℝ ↦ ‖f (x - t)‖ₑ) volume :=
          (hf.aestronglyMeasurable.comp_measurePreserving
            (measurePreserving_sub_right volume t)).eNorm
        rw [lintegral_const_mul'' _ hm, lintegral_sub_right_eq_self (fun y : ℝ ↦ ‖f y‖ₑ) t]
      simp_rw [hinner, lintegral_mul_const'' _ hK_meas.eNorm]
      exact ENNReal.mul_lt_top hK_int.2 hf.2
    exact (show Integrable (fun p : ℝ × ℝ ↦ K p.2 * ‖f (p.1 - p.2)‖) (volume.prod volume) from
      ⟨hprod_meas, hprod_fin⟩).prod_right_ae
  refine ⟨?_, ?_⟩
  · filter_upwards [hae_ex] with x hx
    rw [← integrable_indicator_iff measurableSet_Ioc]
    exact hx.congr (Eventually.of_forall fun t ↦ by
      by_cases ht : t ∈ Ioc (0 : ℝ) 1 <;> simp [K, ht])
  · refine hconv_int.congr (Eventually.of_forall fun x ↦ ?_)
    simp only [convolution_def, ContinuousLinearMap.mul_apply']
    rw [← integral_indicator measurableSet_Ioc]
    exact integral_congr_ae
      (Eventually.of_forall fun t ↦ by by_cases ht : t ∈ Ioc (0 : ℝ) 1 <;> simp [K, ht])

private lemma weyl_tail_pointwise_bound {ν : ℂ} (f : ℝ → ℂ) (x₀ x t : ℝ) (ht : 1 < t) :
    t ^ (-ν.re - 1) * ‖f (x - t)‖ ≤
      (1 + |x₀|) ^ ⌈max (0 : ℝ) (-ν.re - 1)⌉₊ * (1 + ‖x‖) ^ ⌈max (0 : ℝ) (-ν.re - 1)⌉₊ *
        (‖f (x - t)‖ +
          (Iio x₀).indicator (fun y : ℝ ↦ (x₀ - y) ^ (-ν.re - 1) * ‖f y‖) (x - t)) := by
  set k : ℕ := ⌈max (0 : ℝ) (-ν.re - 1)⌉₊
  have hk_ge : -ν.re - 1 ≤ (k : ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
  have hAB1 : 1 ≤ (1 + |x₀|) ^ k * (1 + ‖x‖) ^ k := by
    simpa using mul_le_mul (one_le_pow₀ (by linarith [abs_nonneg x₀] : 1 ≤ 1 + |x₀|))
      (one_le_pow₀ (by linarith [norm_nonneg x] : 1 ≤ 1 + ‖x‖)) zero_le_one (by positivity)
  have ht_pos : 0 < t := by linarith
  have hterm_nn : 0 ≤ (Iio x₀).indicator
      (fun y : ℝ ↦ (x₀ - y) ^ (-ν.re - 1) * ‖f y‖) (x - t) := by
    by_cases hlt : x - t < x₀
    · simp only [indicator_of_mem (show x - t ∈ Iio x₀ from hlt)]
      exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (norm_nonneg _)
    · simp [indicator_of_notMem (show x - t ∉ Iio x₀ from hlt)]
  have hfinish_of_le : t ≤ (1 + |x₀|) * (1 + ‖x‖) →
      t ^ (-ν.re - 1) * ‖f (x - t)‖ ≤ (1 + |x₀|) ^ k * (1 + ‖x‖) ^ k *
        (‖f (x - t)‖ + (Iio x₀).indicator
          (fun y : ℝ ↦ (x₀ - y) ^ (-ν.re - 1) * ‖f y‖) (x - t)) := fun ht_le ↦ by
    have hpow : t ^ (-ν.re - 1) ≤ (1 + |x₀|) ^ k * (1 + ‖x‖) ^ k :=
      (Real.rpow_le_rpow_of_exponent_le ht.le hk_ge).trans
        (by rw [Real.rpow_natCast, ← mul_pow]; exact pow_le_pow_left₀ ht_pos.le ht_le k)
    have := mul_le_mul_of_nonneg_right hpow (norm_nonneg (f (x - t))); nlinarith [hterm_nn]
  by_cases hp : -ν.re - 1 ≤ 0
  · have := mul_le_mul_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos ht.le hp)
      (norm_nonneg (f (x - t)))
    nlinarith [norm_nonneg (f (x - t)), hterm_nn]
  · have hp_pos : 0 < -ν.re - 1 := not_le.mp hp
    have h1x : 1 + |x| + |x₀| ≤ (1 + |x₀|) * (1 + ‖x‖) := by
      rw [Real.norm_eq_abs]; nlinarith [abs_nonneg x, abs_nonneg x₀]
    have hx_sub : x - x₀ ≤ |x| + |x₀| := by linarith [le_abs_self x, neg_le_abs x₀]
    by_cases hlt : x - t < x₀
    · set u : ℝ := x₀ - (x - t)
      by_cases hu1 : u ≤ 1
      · exact hfinish_of_le (by dsimp [u] at hu1; linarith)
      · have hu_pos : 0 < u := by dsimp [u]; linarith
        have hAB_ge1 : 1 ≤ (1 + |x₀|) * (1 + ‖x‖) := by nlinarith [abs_nonneg x₀, norm_nonneg x]
        have ht_le : t ≤ u * ((1 + |x₀|) * (1 + ‖x‖)) := by
          have : 1 < u := not_le.mp hu1; dsimp [u] at *; nlinarith
        have hpow : t ^ (-ν.re - 1) ≤ u ^ (-ν.re - 1) * ((1 + |x₀|) ^ k * (1 + ‖x‖) ^ k) :=
          (Real.rpow_le_rpow ht_pos.le ht_le hp_pos.le).trans <| by
            rw [Real.mul_rpow hu_pos.le (by positivity)]
            exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hAB_ge1 hk_ge)
              (Real.rpow_nonneg hu_pos.le _)).trans (by rw [Real.rpow_natCast, mul_pow])
        have hind : (Iio x₀).indicator (fun y : ℝ ↦ (x₀ - y) ^ (-ν.re - 1) * ‖f y‖) (x - t) =
            u ^ (-ν.re - 1) * ‖f (x - t)‖ := by
          simp [u, indicator_of_mem (show x - t ∈ Iio x₀ from hlt)]
        rw [hind]
        have := mul_le_mul_of_nonneg_right hpow (norm_nonneg (f (x - t)))
        nlinarith [norm_nonneg (f (x - t))]
    · exact hfinish_of_le (by linarith)

private lemma ae_weylComplexIntegrableAt_of_re_ge_neg_one {ν : ℂ} (hν_ge : -1 ≤ ν.re)
    (hν_lt : ν.re < 0) {f : ℝ → ℂ} (hf : Integrable f volume) :
    ∀ᵐ x : ℝ, WeylComplexIntegrableAt ν f x := by
  filter_upwards [(weyl_local_integrable hν_lt hf).1] with x hx_loc
  rw [weylComplexIntegrableAt_iff_of_re_lt_zero hν_lt, ← Ioc_union_Ioi_eq_Ioi zero_le_one]
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ (-ν - 1) * f (x - t))
      (volume.restrict (Ioi 0)) :=
    (Complex.measurable_ofReal.pow_const (-ν - 1)).aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
        |>.restrict)
  refine IntegrableOn.union (hx_loc.mono' (hmeas.mono_set Ioc_subset_Ioi_self) ?_)
    ((hf.norm.comp_sub_left x).integrableOn.mono'
      (hmeas.mono_set (Ioi_subset_Ioi zero_le_one)) ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1]; simp [Complex.sub_re, Complex.neg_re]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos ht.le (by linarith))

private lemma weyl_ae_integrable_and_norm_bound {ν : ℂ} (hν : ν.re < 0) {f : ℝ → ℂ} {x₀ : ℝ}
    (hf : Integrable f volume) (hw₀ : WeylComplexIntegrableAt ν f x₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x : ℝ, WeylComplexIntegrableAt ν f x ∧
      (∫ t in Ioi (0 : ℝ), t ^ (-ν.re - 1) * ‖f (x - t)‖) ≤
        (∫ t in Ioc (0 : ℝ) 1, t ^ (-ν.re - 1) * ‖f (x - t)‖) +
          M * (1 + ‖x‖) ^ ⌈max (0 : ℝ) (-ν.re - 1)⌉₊ := by
  set k : ℕ := ⌈max (0 : ℝ) (-ν.re - 1)⌉₊
  have hw₀_iio : IntegrableOn (fun y : ℝ ↦ (x₀ - y) ^ (-ν.re - 1) * ‖f y‖) (Iio x₀) volume := by
    have h : IntegrableOn (fun y : ℝ ↦ ‖((x₀ - y : ℝ) : ℂ) ^ (-ν - 1) * f y‖) (Iio x₀) volume :=
      ((weylComplexIntegrableAt_iff_integrableOn_Iio hν f x₀).mp hw₀).norm
    refine IntegrableOn.congr_fun h (fun y (hy : y < x₀) ↦ ?_) measurableSet_Iio
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hy)]
    simp [Complex.sub_re, Complex.neg_re]
  let tailFun : ℝ → ℝ := fun y ↦
    ‖f y‖ + (Iio x₀).indicator (fun z : ℝ ↦ (x₀ - z) ^ (-ν.re - 1) * ‖f z‖) y
  have htail_nn : ∀ y : ℝ, 0 ≤ tailFun y := fun y ↦ by
    dsimp [tailFun]
    by_cases hy : y ∈ Iio x₀
    · simp only [indicator_of_mem hy]
      exact add_nonneg (norm_nonneg _)
        (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hy).le _) (norm_nonneg _))
    · simp [indicator_of_notMem hy]
  have htail_int : Integrable tailFun volume :=
    hf.norm.add ((integrable_indicator_iff measurableSet_Iio).mpr hw₀_iio)
  refine ⟨(1 + |x₀|) ^ k * ∫ y : ℝ, tailFun y,
    mul_nonneg (by positivity) (integral_nonneg htail_nn), ?_⟩
  filter_upwards [(weyl_local_integrable hν hf).1] with x hx_loc
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ (-ν - 1) * f (x - t))
      (volume.restrict (Ioi 0)) :=
    (Complex.measurable_ofReal.pow_const (-ν - 1)).aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
        |>.restrict)
  have h1 : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-ν - 1) * f (x - t)) (Ioc 0 1) volume := by
    refine hx_loc.mono' (hmeas.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
    simp [Complex.sub_re, Complex.neg_re]
  have hdom_all : Integrable (fun t : ℝ ↦
      (1 + |x₀|) ^ k * (1 + ‖x‖) ^ k * tailFun (x - t)) volume :=
    (htail_int.comp_sub_left x).const_mul _
  have h2 : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-ν - 1) * f (x - t)) (Ioi 1) volume := by
    refine hdom_all.integrableOn.mono' (hmeas.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    simpa [tailFun, Complex.sub_re, Complex.neg_re] using
      weyl_tail_pointwise_bound (ν := ν) f x₀ x t ht
  have hw : WeylComplexIntegrableAt ν f x := by
    rw [weylComplexIntegrableAt_iff_of_re_lt_zero hν, ← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact h1.union h2
  refine ⟨hw, ?_⟩
  have hint_r : IntegrableOn (fun t : ℝ ↦ t ^ (-ν.re - 1) * ‖f (x - t)‖) (Ioi 0) volume := by
    refine IntegrableOn.congr_fun
      ((weylComplexIntegrableAt_iff_of_re_lt_zero hν f x).mp hw).norm
      (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
    simp [Complex.sub_re, Complex.neg_re]
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (s := Ioc (0 : ℝ) 1) (t := Ioi (1 : ℝ))
      (disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2) measurableSet_Ioi
      (hint_r.mono_set Ioc_subset_Ioi_self) (hint_r.mono_set (Ioi_subset_Ioi zero_le_one))]
  refine add_le_add le_rfl ?_
  calc ∫ t in Ioi (1 : ℝ), t ^ (-ν.re - 1) * ‖f (x - t)‖
      ≤ ∫ t in Ioi (1 : ℝ), (1 + |x₀|) ^ k * (1 + ‖x‖) ^ k * tailFun (x - t) :=
        setIntegral_mono_on (hint_r.mono_set (Ioi_subset_Ioi zero_le_one)) hdom_all.integrableOn
          measurableSet_Ioi fun t ht ↦ weyl_tail_pointwise_bound (ν := ν) f x₀ x t ht
    _ ≤ ∫ t : ℝ, (1 + |x₀|) ^ k * (1 + ‖x‖) ^ k * tailFun (x - t) :=
        setIntegral_le_integral hdom_all
          (Eventually.of_forall fun t ↦ mul_nonneg (by positivity) (htail_nn _))
    _ = (1 + |x₀|) ^ k * (∫ y : ℝ, tailFun y) * (1 + ‖x‖) ^ k := by
        rw [integral_const_mul, integral_sub_left_eq_self tailFun volume x]; ring

/-! ### Distributional Pairing and Fourier Multiplier Theorems -/

private lemma weylComplexIntegral_pairing_rhs_tendsto {ν : ℂ} {f : ℝ → ℂ}
    (hf : Integrable f volume) (ψ : 𝓢(ℝ, ℂ)) (hsupp : HasCompactSupport (ψ : ℝ → ℂ))
    (h0 : (0 : ℝ) ∉ tsupport (ψ : ℝ → ℂ)) :
    Tendsto (fun n : ℕ ↦ ∫ ξ : ℝ, ψ ξ * (((1 / ((n : ℝ) + 1) : ℝ) +
        2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ ν * 𝓕 f ξ))
      atTop (𝓝 (∫ ξ : ℝ, ψ ξ * ((2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ ν * 𝓕 f ξ))) := by
  have hcomp : IsCompact ((Icc (0 : ℝ) 1) ×ˢ tsupport (ψ : ℝ → ℂ)) := isCompact_Icc.prod hsupp
  have hcont_sym : ContinuousOn (fun p : ℝ × ℝ ↦
      ((p.1 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ)) ^ ν)
      ((Icc (0 : ℝ) 1) ×ˢ tsupport (ψ : ℝ → ℂ)) := fun p hp ↦
    ContinuousAt.continuousWithinAt <|
      ContinuousAt.comp
        (f := fun q : ℝ × ℝ ↦ (q.1 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (q.2 : ℂ))
        (continuousAt_cpow_const (b := ν) (slitPlane_add_two_pi_I_mul p.1 fun h ↦ h0 (h ▸ hp.2)))
        (by fun_prop)
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont_sym
  let C : ℝ := max M 0 * ∫ x : ℝ, ‖f x‖
  refine tendsto_integral_of_dominated_convergence (fun ξ : ℝ ↦ C * ‖ψ ξ‖)
    (fun n ↦ ψ.continuous.aestronglyMeasurable.mul
      ((Measurable.aestronglyMeasurable
        ((measurable_const.add (measurable_const.mul Complex.measurable_ofReal) :
            Measurable fun ξ : ℝ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) +
              2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)).pow_const ν)).mul
        (continuous_fourier_of_integrable hf).aestronglyMeasurable))
    (ψ.integrable.norm.const_mul C) (fun n ↦ Eventually.of_forall fun ξ ↦ ?_)
    (Eventually.of_forall fun ξ ↦ ?_)
  · by_cases hξ : ξ ∈ tsupport (ψ : ℝ → ℂ)
    · have hε_mem : (1 / ((n : ℝ) + 1)) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
      have hsym_le : ‖((1 / ((n : ℝ) + 1) : ℝ) +
          2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ ν‖ ≤ max M 0 :=
        (hM (1 / ((n : ℝ) + 1), ξ) ⟨hε_mem, hξ⟩).trans (le_max_left _ _)
      have hF_le : ‖𝓕 f ξ‖ ≤ ∫ x : ℝ, ‖f x‖ := Real.norm_fourier_le_integral_norm f ξ
      rw [norm_mul, norm_mul]
      calc ‖ψ ξ‖ * (‖((1 / ((n : ℝ) + 1) : ℝ) +
              2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ ν‖ * ‖𝓕 f ξ‖)
          ≤ ‖ψ ξ‖ * (max M 0 * ∫ x : ℝ, ‖f x‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hsym_le hF_le (norm_nonneg _) (le_max_right _ _)) (norm_nonneg _)
        _ = C * ‖ψ ξ‖ := by dsimp [C]; ring
    · simp [image_eq_zero_of_notMem_tsupport hξ]
  · by_cases hξ : ξ ∈ tsupport (ψ : ℝ → ℂ)
    · have hslit : 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) ∈ Complex.slitPlane := by
        simpa using slitPlane_add_two_pi_I_mul 0 fun h ↦ h0 (h ▸ hξ)
      have hlim : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) atTop
          (𝓝 (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ))) := by
        simpa using ((Complex.continuous_ofReal.tendsto 0).comp
          tendsto_one_div_add_atTop_nhds_zero_nat).add_const _
      exact (((continuousAt_cpow_const (b := ν) hslit).tendsto.comp hlim).mul_const
        (𝓕 f ξ)).const_mul (ψ ξ)
    · simp [image_eq_zero_of_notMem_tsupport hξ]

private lemma weylComplexIntegral_pairing_fourier_away_zero {ν : ℂ} (hν : ν.re < 0) {f : ℝ → ℂ}
    {x₀ : ℝ} (hf : Integrable f volume) (hw₀ : WeylComplexIntegrableAt ν f x₀) (ψ : 𝓢(ℝ, ℂ))
    (hsupp : HasCompactSupport (ψ : ℝ → ℂ)) (h0 : (0 : ℝ) ∉ tsupport (ψ : ℝ → ℂ)) :
    ∫ x : ℝ, (𝓕 (ψ : ℝ → ℂ)) x * weylComplexIntegral ν f x =
      ∫ ξ : ℝ, ψ ξ * ((2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ ν * 𝓕 f ξ) := by
  set k : ℕ := ⌈max (0 : ℝ) (-ν.re - 1)⌉₊
  obtain ⟨_, hloc_int⟩ := weyl_local_integrable hν hf
  obtain ⟨M_tail, hM_nn, hae_wb⟩ := weyl_ae_integrable_and_norm_bound hν hf hw₀
  let K : ℝ → ℝ → ℂ := fun ε ↦ (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦
    (Complex.Gamma (-ν))⁻¹ * Complex.exp (-(ε : ℂ) * (t : ℂ)) * (t : ℂ) ^ (-ν - 1))
  let g : ℝ → ℝ → ℂ := fun ε ↦ K ε ⋆[ContinuousLinearMap.mul ℂ ℂ] f
  have hg_repr : ∀ (n : ℕ) (x : ℝ), g (1 / ((n : ℝ) + 1)) x = (Complex.Gamma (-ν))⁻¹ *
      ∫ t in Ioi (0 : ℝ), Complex.exp (-((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * (t : ℂ)) *
        ((t : ℂ) ^ (-ν - 1) * f (x - t)) := fun n x ↦ by
    simp only [g, convolution_def, ContinuousLinearMap.mul_apply', K]
    rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by
      by_cases ht : t ∈ Ioi (0 : ℝ) <;> simp [ht, mul_assoc])
  have hg_pair : ∀ n : ℕ,
      (∫ x : ℝ, (𝓕 (ψ : ℝ → ℂ)) x * g (1 / ((n : ℝ) + 1)) x) =
        ∫ ξ : ℝ, ψ ξ * (((1 / ((n : ℝ) + 1) : ℝ) +
          2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ ν * 𝓕 f ξ) := fun n ↦ by
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hK_int : Integrable (K (1 / ((n : ℝ) + 1))) volume := integrable_damped_weyl_kernel hν hε
    rw [integral_fourier_mul_eq_flip ψ.integrable
      (hK_int.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hf)]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [g]
    rw [Real.fourier_mul_convolution_eq hK_int hf ξ, fourier_damped_weyl_kernel hν hε ξ]
  have hLHS : Tendsto (fun n : ℕ ↦ ∫ x : ℝ, (𝓕 (ψ : ℝ → ℂ)) x * g (1 / ((n : ℝ) + 1)) x)
      atTop (𝓝 (∫ x : ℝ, (𝓕 (ψ : ℝ → ℂ)) x * weylComplexIntegral ν f x)) := by
    let F_dom : ℝ → ℝ := fun x ↦ ‖(𝓕 (ψ : ℝ → ℂ)) x‖ * (‖(Complex.Gamma (-ν))⁻¹‖ *
      ((∫ t in Ioc (0 : ℝ) 1, t ^ (-ν.re - 1) * ‖f (x - t)‖) + M_tail * (1 + ‖x‖) ^ k))
    have hF_int : Integrable F_dom volume := by
      have h1 : Integrable (fun x : ℝ ↦ ‖(𝓕 (ψ : ℝ → ℂ)) x‖ *
          (‖(Complex.Gamma (-ν))⁻¹‖ *
            ∫ t in Ioc (0 : ℝ) 1, t ^ (-ν.re - 1) * ‖f (x - t)‖)) volume := by
        refine (hloc_int.const_mul (‖(Complex.Gamma (-ν))⁻¹‖ * ∫ ξ : ℝ, ‖ψ ξ‖)).mono'
          (((continuous_fourier_of_integrable ψ.integrable).norm.aestronglyMeasurable).mul
            (hloc_int.aestronglyMeasurable.const_mul _)) ?_
        filter_upwards with x
        have hnn : 0 ≤ ∫ t in Ioc (0 : ℝ) 1, t ^ (-ν.re - 1) * ‖f (x - t)‖ :=
          setIntegral_nonneg measurableSet_Ioc fun t ht ↦
            mul_nonneg (Real.rpow_nonneg ht.1.le _) (norm_nonneg _)
        rw [Real.norm_of_nonneg (by positivity)]
        calc ‖(𝓕 (ψ : ℝ → ℂ)) x‖ *
              (‖(Complex.Gamma (-ν))⁻¹‖ * ∫ t in Ioc (0 : ℝ) 1, t ^ (-ν.re - 1) * ‖f (x - t)‖)
            ≤ (∫ ξ : ℝ, ‖ψ ξ‖) *
              (‖(Complex.Gamma (-ν))⁻¹‖ * ∫ t in Ioc (0 : ℝ) 1, t ^ (-ν.re - 1) * ‖f (x - t)‖) :=
              mul_le_mul_of_nonneg_right (Real.norm_fourier_le_integral_norm (ψ : ℝ → ℂ) x)
                (by positivity)
          _ = ‖(Complex.Gamma (-ν))⁻¹‖ * (∫ ξ : ℝ, ‖ψ ξ‖) *
              ∫ t in Ioc (0 : ℝ) 1, t ^ (-ν.re - 1) * ‖f (x - t)‖ := by ring
      have h2 : Integrable (fun x : ℝ ↦ ‖(𝓕 (ψ : ℝ → ℂ)) x‖ *
          (‖(Complex.Gamma (-ν))⁻¹‖ * (M_tail * (1 + ‖x‖) ^ k))) volume := by
        refine ((integrable_one_add_norm_pow_mul_schwartz k (𝓕 ψ)).const_mul
          (‖(Complex.Gamma (-ν))⁻¹‖ * M_tail)).congr (Eventually.of_forall fun x ↦ ?_)
        dsimp only; rw [SchwartzMap.fourier_coe]; ring
      exact (h1.add h2).congr (Eventually.of_forall fun x ↦ by dsimp [F_dom]; ring)
    have hexp_meas : ∀ n : ℕ, AEStronglyMeasurable
        (fun t : ℝ ↦ Complex.exp (-((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * (t : ℂ)))
        (volume.restrict (Ioi 0)) := fun n ↦
      Continuous.aestronglyMeasurable
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    have hexp_le : ∀ (n : ℕ) {t : ℝ}, 0 < t →
        ‖Complex.exp (-((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * (t : ℂ))‖ ≤ 1 := fun n {t} ht ↦ by
      have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      rw [Complex.norm_exp,
        show (-((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * (t : ℂ)).re = -(1 / ((n : ℝ) + 1)) * t by
          rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    refine tendsto_integral_of_dominated_convergence F_dom
      (fun n ↦ (((continuous_fourier_of_integrable ψ.integrable).aestronglyMeasurable).mul
        ((integrable_damped_weyl_kernel hν (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
          |>.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hf).aestronglyMeasurable)))
      hF_int (fun n ↦ ?_) ?_
    · filter_upwards [hae_wb] with x ⟨hx_w, hx_bd⟩
      rw [hg_repr n x, norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        (norm_nonneg _)
      have hint_t := (weylComplexIntegrableAt_iff_of_re_lt_zero hν f x).mp hx_w
      refine ((norm_integral_le_integral_norm _).trans ?_).trans hx_bd
      refine setIntegral_mono_on ?_ ?_ measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      · refine hint_t.norm.mono' ((hexp_meas n).mul hint_t.aestronglyMeasurable).norm ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        rw [norm_norm, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hexp_le n ht)
      · refine IntegrableOn.congr_fun hint_t.norm (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht]; simp [Complex.sub_re, Complex.neg_re]
      · rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
        simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
        exact mul_le_of_le_one_left (mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _))
          (hexp_le n ht)
    · filter_upwards [hae_wb] with x ⟨hx_w, _⟩
      have hint_t := (weylComplexIntegrableAt_iff_of_re_lt_zero hν f x).mp hx_w
      have hinner : Tendsto (fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ),
            Complex.exp (-((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * (t : ℂ)) *
              ((t : ℂ) ^ (-ν - 1) * f (x - t)))
          atTop (𝓝 (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-ν - 1) * f (x - t))) := by
        refine tendsto_integral_of_dominated_convergence
          (fun t : ℝ ↦ ‖(t : ℂ) ^ (-ν - 1) * f (x - t)‖)
          (fun n ↦ (hexp_meas n).mul hint_t.aestronglyMeasurable) hint_t.norm (fun n ↦ ?_) ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
          rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hexp_le n ht)
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
          have h0_lim : Tendsto (fun n : ℕ ↦ -((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * (t : ℂ))
              atTop (𝓝 0) := by
            simpa using ((Complex.continuous_ofReal.tendsto 0).comp
              tendsto_one_div_add_atTop_nhds_zero_nat).neg.mul_const (t : ℂ)
          simpa using ((Complex.continuous_exp.tendsto 0).comp h0_lim).mul_const
            ((t : ℂ) ^ (-ν - 1) * f (x - t))
      simp_rw [hg_repr _ x, weylComplexIntegral_def]
      exact (hinner.const_mul _).const_mul _
  exact tendsto_nhds_unique (by simpa only [hg_pair] using hLHS)
    (weylComplexIntegral_pairing_rhs_tendsto hf ψ hsupp h0)

private lemma continuous_mul_of_notMem_tsupport_zero {α : Type*} [NormedRing α]
    {u v : ℝ → α} (hu : Continuous u) (hv : ContinuousOn v {0}ᶜ) (h0 : (0 : ℝ) ∉ tsupport u) :
    Continuous (fun ξ : ℝ ↦ u ξ * v ξ) := by
  rw [continuous_iff_continuousAt]; intro ξ
  by_cases hξ : ξ = 0
  · subst hξ
    have hev : (fun y : ℝ ↦ u y * v y) =ᶠ[𝓝 0] 0 := by
      filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds h0] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
    exact continuousAt_const.congr hev.symm
  · exact hu.continuousAt.mul (hv.continuousAt (isOpen_compl_singleton.mem_nhds hξ))

private lemma eq_zero_of_forall_compact_away_zero_schwartz_integral_eq_zero {F : ℝ → ℂ}
    (hF : ContinuousOn F {0}ᶜ)
    (hzero : ∀ ψ : 𝓢(ℝ, ℂ), HasCompactSupport (ψ : ℝ → ℂ) → (0 : ℝ) ∉ tsupport (ψ : ℝ → ℂ) →
      ∫ ξ : ℝ, ψ ξ * F ξ = 0) {ξ₀ : ℝ} (hξ₀ : ξ₀ ≠ 0) : F ξ₀ = 0 := by
  by_contra hne
  let G : ℝ → ℝ := fun ξ ↦ (star (F ξ₀) * F ξ).re
  have hG_cont : ContinuousOn G {0}ᶜ :=
    Complex.continuous_re.comp_continuousOn (continuousOn_const.mul hF)
  have hG_pos : 0 < G ξ₀ := by
    have : G ξ₀ = ‖F ξ₀‖ ^ 2 := by
      dsimp [G]; rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [this]; positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    (hG_cont.continuousAt (isOpen_compl_singleton.mem_nhds hξ₀)) (G ξ₀ / 2) (by linarith)
  set r : ℝ := min (|ξ₀| / 2) (δ / 2)
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_lt_abs : r < |ξ₀| := (min_le_left _ _).trans_lt (by linarith [abs_pos.mpr hξ₀])
  let b : ContDiffBump ξ₀ := ⟨r / 2, r, by positivity, by linarith⟩
  let ψ₀ : ℝ → ℂ := fun ξ ↦ (b ξ : ℂ) * star (F ξ₀)
  have htsupp : tsupport ψ₀ ⊆ Metric.closedBall ξ₀ r := by
    refine Subset.trans
      (tsupport_mul_subset_left (f := fun ξ : ℝ ↦ (b ξ : ℂ)) (g := fun _ ↦ star (F ξ₀))) ?_
    rw [← b.tsupport_eq]
    exact closure_mono fun ξ hξ ↦ by simpa [Function.mem_support] using hξ
  have hcs : HasCompactSupport ψ₀ :=
    (isCompact_closedBall ξ₀ r).of_isClosed_subset (isClosed_tsupport ψ₀) htsupp
  have h0_not : (0 : ℝ) ∉ tsupport ψ₀ := fun h0 ↦ by
    have hmem := htsupp h0
    rw [Metric.mem_closedBall, dist_zero_left, Real.norm_eq_abs] at hmem; linarith
  have h0_not_b : (0 : ℝ) ∉ tsupport b := fun h0 ↦ by
    rw [b.tsupport_eq, Metric.mem_closedBall, dist_zero_left, Real.norm_eq_abs] at h0; linarith
  let ψ : 𝓢(ℝ, ℂ) :=
    hcs.toSchwartzMap ((Complex.ofRealCLM.contDiff.comp b.contDiff).mul contDiff_const)
  have hre : ∫ ξ : ℝ, b ξ * G ξ = 0 := by
    have hint : Integrable (fun ξ : ℝ ↦ ψ ξ * F ξ) volume :=
      Continuous.integrable_of_hasCompactSupport
        (continuous_mul_of_notMem_tsupport_zero ψ.continuous hF h0_not) hcs.mul_right
    have hre_eq := Complex.reCLM.integral_comp_comm hint
    change (∫ ξ : ℝ, (ψ ξ * F ξ).re) = (∫ ξ : ℝ, ψ ξ * F ξ).re at hre_eq
    rw [hzero ψ hcs h0_not, Complex.zero_re] at hre_eq
    simpa [ψ, ψ₀, G, mul_assoc] using hre_eq
  have hnonneg : ∀ ξ : ℝ, 0 ≤ b ξ * G ξ := fun ξ ↦ by
    by_cases hmem : ξ ∈ Metric.closedBall ξ₀ r
    · have hdist : dist ξ ξ₀ < δ := by
        have := Metric.mem_closedBall.mp hmem; have := min_le_right (|ξ₀| / 2) (δ / 2); linarith
      have hGξ : 0 < G ξ := by have := abs_lt.mp (Real.dist_eq (G ξ) (G ξ₀) ▸ hδ hdist); linarith
      exact mul_nonneg b.nonneg hGξ.le
    · simp [image_eq_zero_of_notMem_tsupport (by rwa [b.tsupport_eq])]
  have hpos : 0 < ∫ ξ : ℝ, b ξ * G ξ := by
    have hne_bG : b ξ₀ * G ξ₀ ≠ 0 := by
      rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), one_mul]
      exact hG_pos.ne'
    exact Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (continuous_mul_of_notMem_tsupport_zero b.continuous hG_cont h0_not_b)
      b.hasCompactSupport.mul_right hnonneg hne_bG
  linarith

private lemma fourier_eq_mul_of_pairing {f g : ℝ → ℂ} {m : ℝ → ℂ} (hf : Integrable f volume)
    (hg : Integrable g volume) (hm : ContinuousOn m {0}ᶜ)
    (hpair : ∀ ψ : 𝓢(ℝ, ℂ), HasCompactSupport (ψ : ℝ → ℂ) → (0 : ℝ) ∉ tsupport (ψ : ℝ → ℂ) →
      ∫ x : ℝ, (𝓕 (ψ : ℝ → ℂ)) x * g x = ∫ ξ : ℝ, ψ ξ * (m ξ * 𝓕 f ξ))
    {ξ : ℝ} (hξ : ξ ≠ 0) : 𝓕 g ξ = m ξ * 𝓕 f ξ := by
  let F : ℝ → ℂ := fun η ↦ 𝓕 g η - m η * 𝓕 f η
  have hF_cont : ContinuousOn F {0}ᶜ :=
    (continuous_fourier_of_integrable hg).continuousOn.sub
      (hm.mul (continuous_fourier_of_integrable hf).continuousOn)
  have hF_zero : ∀ ψ : 𝓢(ℝ, ℂ), HasCompactSupport (ψ : ℝ → ℂ) → (0 : ℝ) ∉ tsupport (ψ : ℝ → ℂ) →
      ∫ η : ℝ, ψ η * F η = 0 := fun ψ hcs h0 ↦ by
    have h1 : Integrable (fun η : ℝ ↦ ψ η * 𝓕 g η) volume :=
      (ψ.continuous.mul (continuous_fourier_of_integrable hg)).integrable_of_hasCompactSupport
        hcs.mul_right
    have h2 : Integrable (fun η : ℝ ↦ ψ η * (m η * 𝓕 f η)) volume :=
      Continuous.integrable_of_hasCompactSupport
        (continuous_mul_of_notMem_tsupport_zero ψ.continuous
          (hm.mul (continuous_fourier_of_integrable hf).continuousOn) h0) hcs.mul_right
    have hsub : (fun η : ℝ ↦ ψ η * F η) = fun η : ℝ ↦ ψ η * 𝓕 g η - ψ η * (m η * 𝓕 f η) := by
      ext η; dsimp [F]; ring
    rw [hsub, integral_sub h1 h2, ← integral_fourier_mul_eq_flip ψ.integrable hg,
      hpair ψ hcs h0, sub_self]
  exact sub_eq_zero.mp
    (eq_zero_of_forall_compact_away_zero_schwartz_integral_eq_zero hF_cont hF_zero hξ)

private lemma iteratedDeriv_poly_bound_of_integrable {n : ℕ} {g : ℝ → ℂ}
    (hcd : ContDiff ℝ n g) (hint : Integrable (iteratedDeriv n g) volume) :
    ∀ j < n, ∃ C ≥ 0, ∀ x : ℝ, ‖iteratedDeriv j g x‖ ≤ C * (1 + ‖x‖) ^ (n - 1 - j) := by
  intro j hj
  set d : ℕ := n - 1 - j
  have hj_eq : j = n - 1 - d := by omega
  have hd_lt : d < n := by omega
  clear_value d
  induction d generalizing j with
  | zero =>
    have hj_pred : j + 1 = n := by omega
    refine ⟨‖iteratedDeriv j g 0‖ + ∫ t : ℝ, ‖iteratedDeriv n g t‖, by positivity, fun x ↦ ?_⟩
    have hftc : iteratedDeriv j g x - iteratedDeriv j g 0 =
        ∫ t in (0 : ℝ)..x, iteratedDeriv n g t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ by
        rw [← hj_pred, iteratedDeriv_succ]
        exact (hcd.differentiable_iteratedDeriv j (by norm_cast) t).hasDerivAt)
        hint.intervalIntegrable).symm
    have hle : ‖iteratedDeriv j g x - iteratedDeriv j g 0‖ ≤ ∫ t : ℝ, ‖iteratedDeriv n g t‖ := by
      rw [hftc]
      refine intervalIntegral.norm_integral_le_abs_integral_norm.trans ?_
      rcases le_total 0 x with hx | hx
      · rw [intervalIntegral.integral_of_le hx,
          abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _)]
        exact setIntegral_le_integral hint.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
      · rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_of_le hx,
          abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _)]
        exact setIntegral_le_integral hint.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
    have htri := norm_add_le (iteratedDeriv j g x - iteratedDeriv j g 0) (iteratedDeriv j g 0)
    simp only [sub_add_cancel, pow_zero, mul_one] at htri ⊢; linarith
  | succ d ih =>
    obtain ⟨C, hC, hbound⟩ := ih (j + 1) (by omega) (by omega) (by omega)
    refine ⟨‖iteratedDeriv j g 0‖ + C, by positivity, fun x ↦ ?_⟩
    have hftc : iteratedDeriv j g x - iteratedDeriv j g 0 =
        ∫ t in (0 : ℝ)..x, iteratedDeriv (j + 1) g t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ by
        rw [iteratedDeriv_succ]
        exact (hcd.differentiable_iteratedDeriv j (by norm_cast) t).hasDerivAt)
        ((hcd.continuous_iteratedDeriv (j + 1) (by norm_cast)).intervalIntegrable 0 x)).symm
    have hle : ‖iteratedDeriv j g x - iteratedDeriv j g 0‖ ≤ C * (1 + ‖x‖) ^ d * ‖x‖ := by
      have hle0 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x)
        (f := iteratedDeriv (j + 1) g) (C := C * (1 + ‖x‖) ^ d) fun t ht ↦ by
          have ht_le : ‖t‖ ≤ ‖x‖ := by
            simp only [Real.norm_eq_abs]
            rcases le_total 0 x with hx | hx
            · rw [Set.uIoc_of_le hx] at ht
              rw [abs_of_nonneg ht.1.le, abs_of_nonneg hx]; exact ht.2
            · rw [Set.uIoc_of_ge hx] at ht
              rw [abs_of_nonpos ht.2, abs_of_nonpos hx]; linarith [ht.1]
          exact (hbound t).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by linarith) d) hC)
      rw [hftc]; simpa [Real.norm_eq_abs, sub_zero] using hle0
    have htri := norm_add_le (iteratedDeriv j g x - iteratedDeriv j g 0) (iteratedDeriv j g 0)
    simp only [sub_add_cancel] at htri
    have h1 : (1 : ℝ) ≤ (1 + ‖x‖) ^ (d + 1) := one_le_pow₀ (by linarith [norm_nonneg x])
    have h2 : (1 + ‖x‖) ^ d * ‖x‖ ≤ (1 + ‖x‖) ^ (d + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖x‖) d]
    nlinarith [norm_nonneg (iteratedDeriv j g 0)]

private lemma ibp_schwartz_iteratedDeriv {n : ℕ} {g : ℝ → ℂ} (hcd : ContDiff ℝ n g)
    (hint : Integrable (iteratedDeriv n g) volume) (u : 𝓢(ℝ, ℂ)) :
    ∫ x : ℝ, u x * iteratedDeriv n g x =
      (-1 : ℂ) ^ n * ∫ x : ℝ, iteratedDeriv n (u : ℝ → ℂ) x * g x := by
  induction n generalizing g u with
  | zero => simp
  | succ n ih =>
    have hstep1 : ∫ x : ℝ, u x * iteratedDeriv (n + 1) g x =
        (-1 : ℂ) ^ n * ∫ x : ℝ, iteratedDeriv n (u : ℝ → ℂ) x * deriv g x := by
      simpa [iteratedDeriv_succ'] using ih hcd.deriv' (by simpa [iteratedDeriv_succ'] using hint) u
    let v : 𝓢(ℝ, ℂ) := (SchwartzMap.derivCLM ℂ ℂ)^[n] u
    have hv_eq : (v : ℝ → ℂ) = iteratedDeriv n (u : ℝ → ℂ) :=
      funext (schwartz_derivCLM_iterate_apply n u)
    have hv'_eq : deriv (v : ℝ → ℂ) = iteratedDeriv (n + 1) (u : ℝ → ℂ) := by
      rw [hv_eq, iteratedDeriv_succ]
    obtain ⟨C₀, _, hbound₀⟩ := iteratedDeriv_poly_bound_of_integrable hcd hint 0 (Nat.succ_pos n)
    have hmul_g : ∀ w : 𝓢(ℝ, ℂ), Integrable (fun x : ℝ ↦ w x * g x) volume := fun w ↦ by
      refine ((integrable_one_add_norm_pow_mul_schwartz n w).const_mul C₀).mono'
        (w.continuous.aestronglyMeasurable.mul hcd.continuous.aestronglyMeasurable) ?_
      filter_upwards with x
      rw [norm_mul]
      have h0 := hbound₀ x
      simp only [iteratedDeriv_zero, Nat.add_sub_cancel, Nat.sub_zero] at h0
      calc ‖w x‖ * ‖g x‖ ≤ ‖w x‖ * (C₀ * (1 + ‖x‖) ^ n) :=
            mul_le_mul_of_nonneg_left h0 (norm_nonneg _)
        _ = C₀ * ((1 + ‖x‖) ^ n * ‖w x‖) := by ring
    have hint_v'g : Integrable (fun x : ℝ ↦ deriv (v : ℝ → ℂ) x * g x) volume := by
      have hv' : (SchwartzMap.derivCLM ℂ ℂ v : ℝ → ℂ) = deriv (v : ℝ → ℂ) := funext fun x ↦ by simp
      simpa [hv'] using hmul_g (SchwartzMap.derivCLM ℂ ℂ v)
    have hint_vg' : Integrable (fun x : ℝ ↦ v x * deriv g x) volume := by
      by_cases hn : n = 0
      · subst hn
        have hg' : Integrable (deriv g) volume := by simpa [iteratedDeriv_one] using hint
        exact (hg'.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 v)).mono'
          (v.continuous.aestronglyMeasurable.mul hg'.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ v x) (norm_nonneg _))
      · obtain ⟨C₁, _, hbound₁⟩ := iteratedDeriv_poly_bound_of_integrable hcd hint 1 (by omega)
        refine ((integrable_one_add_norm_pow_mul_schwartz (n - 1) v).const_mul C₁).mono'
          (v.continuous.aestronglyMeasurable.mul
            ((hcd.continuous_iteratedDeriv 1 (by norm_cast; omega)).congr
              (fun x ↦ congrFun iteratedDeriv_one x)).aestronglyMeasurable) ?_
        filter_upwards with x
        rw [norm_mul]
        have h1 := hbound₁ x
        simp only [iteratedDeriv_one, Nat.add_sub_cancel] at h1
        calc ‖v x‖ * ‖deriv g x‖ ≤ ‖v x‖ * (C₁ * (1 + ‖x‖) ^ (n - 1)) :=
              mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
          _ = C₁ * ((1 + ‖x‖) ^ (n - 1) * ‖v x‖) := by ring
    have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ ↦ v.hasDerivAt x)
      (fun x _ ↦ (hcd.differentiable (by norm_cast) x).hasDerivAt)
      hint_vg' hint_v'g (hmul_g v)
    rw [hstep1, ← hv_eq, hibp, hv'_eq]; ring

private noncomputable def schwartzFreqMul : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (2 * (Real.pi : ℂ) * Complex.I) • SchwartzMap.smulLeftCLM ℂ (fun ξ : ℝ ↦ (ξ : ℂ))

private lemma schwartzFreqMul_iterate_apply (m : ℕ) (ψ : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    (schwartzFreqMul^[m] ψ) ξ = (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ m * ψ ξ := by
  induction m generalizing ψ with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have htemp : Function.HasTemperateGrowth (fun x : ℝ ↦ (x : ℂ)) :=
      Complex.ofRealCLM.hasTemperateGrowth
    change (2 * (Real.pi : ℂ) * Complex.I) *
        (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) (schwartzFreqMul^[m] ψ) ξ) = _
    rw [SchwartzMap.smulLeftCLM_apply_apply htemp, smul_eq_mul, ih]; ring

private lemma neg_one_pow_mul_iteratedDeriv_fourier (m : ℕ) (ψ : 𝓢(ℝ, ℂ)) :
    (-1 : ℂ) ^ m • ((SchwartzMap.derivCLM ℂ ℂ)^[m] (𝓕 ψ)) = 𝓕 (schwartzFreqMul^[m] ψ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_smul,
      ← ContinuousLinearMap.map_smul, ih]
    have hline : SchwartzMap.derivCLM ℂ ℂ (𝓕 (schwartzFreqMul^[m] ψ)) =
        ∂_{(1 : ℝ)} (𝓕 (schwartzFreqMul^[m] ψ)) := by
      ext x; simp [SchwartzMap.derivCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    rw [hline, SchwartzMap.lineDerivOp_fourier_eq]
    ext ξ
    have htemp1 : Function.HasTemperateGrowth (fun x : ℝ ↦ x) :=
      (ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth
    have htemp2 : Function.HasTemperateGrowth (fun y : ℝ ↦ (y : ℂ)) :=
      Complex.ofRealCLM.hasTemperateGrowth
    rw [smul_apply, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
      Real.fourier_eq, Real.fourier_eq, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [smul_apply, smul_eq_mul, schwartzFreqMul,
      SchwartzMap.smulLeftCLM_apply_apply htemp2, RCLike.inner_apply, conj_trivial, one_mul]
    rw [SchwartzMap.smulLeftCLM_apply_apply htemp1, Complex.real_smul, Circle.smul_def,
      Circle.smul_def]
    ring

/-- Unit-frequency classical $L^1(\mathbb{R})$ Weyl Fourier multiplier identity across **all**
complex orders $\nu \in \mathbb{C}$: for $f \in L^1(\mathbb{R})$ with
$D_+^\nu f \in L^1(\mathbb{R})$ (plus pointwise Weyl integrability when $\mathrm{Re}(\nu) < 0$, or
$C^{\lfloor\mathrm{Re}(\nu)\rfloor+1}$ regularity of the shifted Weyl integral when
$\mathrm{Re}(\nu) \ge 0$),
$\mathcal{F}[D_+^\nu f](\xi) = (2\pi i \xi)^\nu \mathcal{F}[f](\xi)$ for every $\xi \ne 0$. -/
theorem fourier_weyl_multiplier_of_integrable {ν : ℂ} {f : ℝ → ℂ}
    (hf : Integrable f volume) (hint : Integrable (weylComplexDifferintegral ν f) volume)
    (hw_neg : ν.re < 0 → ∃ x₀ : ℝ, WeylComplexIntegrableAt ν f x₀)
    (hcd_nonneg : 0 ≤ ν.re →
      ContDiff ℝ (⌊ν.re⌋₊ + 1) (weylComplexIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) f))
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    𝓕 (weylComplexDifferintegral ν f) ξ =
      (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ ν * 𝓕 f ξ := by
  have hm_cont : ContinuousOn
      (fun η : ℝ ↦ (2 * (Real.pi : ℂ) * Complex.I * (η : ℂ)) ^ ν) {0}ᶜ := fun η hη ↦
    ContinuousAt.comp_continuousWithinAt
      (continuousAt_cpow_const (b := ν) (by simpa using slitPlane_add_two_pi_I_mul 0 hη))
      (by fun_prop)
  refine fourier_eq_mul_of_pairing hf hint hm_cont (fun ψ hcs h0 ↦ ?_) hξ
  by_cases hν : ν.re < 0
  · obtain ⟨x₀, hw₀⟩ := hw_neg hν
    rw [show weylComplexDifferintegral ν f = weylComplexIntegral ν f from
        funext (weylComplexDifferintegral_of_re_lt_zero hν f),
      weylComplexIntegral_pairing_fourier_away_zero hν hf hw₀ ψ hcs h0]
  · have hν0 : 0 ≤ ν.re := not_lt.mp hν
    set n : ℕ := ⌊ν.re⌋₊ + 1
    have hνn_lt : (ν - (n : ℂ)).re < 0 := sub_floor_add_one_re_lt_zero ν
    have hνn_ge : -1 ≤ (ν - (n : ℂ)).re := by
      rw [Complex.sub_re, Complex.natCast_re, Nat.cast_add, Nat.cast_one]
      linarith [Nat.floor_le hν0]
    obtain ⟨x₀, hw₀⟩ := (ae_weylComplexIntegrableAt_of_re_ge_neg_one hνn_ge hνn_lt hf).exists
    let g₀ : ℝ → ℂ := weylComplexIntegral (ν - (n : ℂ)) f
    have hg_eq : weylComplexDifferintegral ν f = iteratedDeriv n g₀ :=
      funext (weylComplexDifferintegral_of_re_nonneg hν0 f)
    have hpair_ibp : ∫ x : ℝ, (𝓕 (ψ : ℝ → ℂ)) x * weylComplexDifferintegral ν f x =
        ∫ x : ℝ, (𝓕 ((schwartzFreqMul^[n] ψ : 𝓢(ℝ, ℂ)) : ℝ → ℂ)) x * g₀ x := by
      rw [hg_eq, ← SchwartzMap.fourier_coe, ibp_schwartz_iteratedDeriv (hcd_nonneg hν0)
        (hg_eq ▸ hint) (𝓕 ψ), ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      change (-1 : ℂ) ^ n * (iteratedDeriv n ((𝓕 ψ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x * g₀ x) = _
      rw [← mul_assoc, ← schwartz_derivCLM_iterate_apply n (𝓕 ψ)]
      change ((-1 : ℂ) ^ n • ((SchwartzMap.derivCLM ℂ ℂ)^[n] (𝓕 ψ))) x * g₀ x = _
      rw [neg_one_pow_mul_iteratedDeriv_fourier n ψ, SchwartzMap.fourier_coe]
    have hts : tsupport ((schwartzFreqMul^[n] ψ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ⊆ tsupport (ψ : ℝ → ℂ) :=
      closure_mono fun η hη ↦ by
        simp only [Function.mem_support, schwartzFreqMul_iterate_apply] at hη ⊢
        exact right_ne_zero_of_mul hη
    rw [hpair_ibp, weylComplexIntegral_pairing_fourier_away_zero hνn_lt hf hw₀
      (schwartzFreqMul^[n] ψ) (hcs.of_isClosed_subset (isClosed_tsupport _) hts)
      (fun h ↦ h0 (hts h))]
    refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
    dsimp only; rw [schwartzFreqMul_iterate_apply]
    by_cases hη : η = 0
    · subst hη; simp [image_eq_zero_of_notMem_tsupport h0]
    · have hz0 : 2 * (Real.pi : ℂ) * Complex.I * (η : ℂ) ≠ 0 := by
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hpi) Complex.I_ne_zero)
          (Complex.ofReal_ne_zero.mpr hη)
      have hpow : (2 * (Real.pi : ℂ) * Complex.I * (η : ℂ)) ^ n *
          (2 * (Real.pi : ℂ) * Complex.I * (η : ℂ)) ^ (ν - (n : ℂ)) =
          (2 * (Real.pi : ℂ) * Complex.I * (η : ℂ)) ^ ν := by
        rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hz0, add_sub_cancel]
      calc (2 * (Real.pi : ℂ) * Complex.I * (η : ℂ)) ^ n * ψ η *
            ((2 * (Real.pi : ℂ) * Complex.I * (η : ℂ)) ^ (ν - (n : ℂ)) * 𝓕 f η)
          = ψ η * (((2 * (Real.pi : ℂ) * Complex.I * (η : ℂ)) ^ n *
              (2 * (Real.pi : ℂ) * Complex.I * (η : ℂ)) ^ (ν - (n : ℂ))) * 𝓕 f η) := by ring
        _ = ψ η * ((2 * (Real.pi : ℂ) * Complex.I * (η : ℂ)) ^ ν * 𝓕 f η) := by rw [hpow]

/-- Standard ($e^{-i\lambda x}$) angular-frequency $L^1(\mathbb{R})$ Weyl Fourier multiplier
identity across all $\nu \in \mathbb{C}$: for $\lambda \ne 0$,
$\widehat{D_+^\nu f}(\lambda) = (i\lambda)^\nu \widehat{f}(\lambda)$. -/
theorem angularFourier_weyl_multiplier_of_integrable {ν : ℂ} {f : ℝ → ℂ}
    (hf : Integrable f volume) (hint : Integrable (weylComplexDifferintegral ν f) volume)
    (hw_neg : ν.re < 0 → ∃ x₀ : ℝ, WeylComplexIntegrableAt ν f x₀)
    (hcd_nonneg : 0 ≤ ν.re →
      ContDiff ℝ (⌊ν.re⌋₊ + 1) (weylComplexIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) f))
    {lam : ℝ} (hlam : lam ≠ 0) :
    angularFourier (weylComplexDifferintegral ν f) lam =
      (Complex.I * (lam : ℂ)) ^ ν * angularFourier f lam := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [angularFourier_eq_fourier, angularFourier_eq_fourier,
    fourier_weyl_multiplier_of_integrable hf hint hw_neg hcd_nonneg (div_ne_zero hlam hpi)]
  congr 2; push_cast
  have hpic : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast hpi
  field_simp [hpic]

/-- Forward-phase ($e^{+i\lambda x}$) angular-frequency $L^1(\mathbb{R})$ Weyl Fourier multiplier
identity across all $\nu \in \mathbb{C}$: for $\lambda \ne 0$,
$\mathcal{F}_+[D_+^\nu f](\lambda) = (-i\lambda)^\nu \mathcal{F}_+[f](\lambda)$. -/
theorem angularFourierPos_weyl_multiplier_of_integrable {ν : ℂ} {f : ℝ → ℂ}
    (hf : Integrable f volume) (hint : Integrable (weylComplexDifferintegral ν f) volume)
    (hw_neg : ν.re < 0 → ∃ x₀ : ℝ, WeylComplexIntegrableAt ν f x₀)
    (hcd_nonneg : 0 ≤ ν.re →
      ContDiff ℝ (⌊ν.re⌋₊ + 1) (weylComplexIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) f))
    {lam : ℝ} (hlam : lam ≠ 0) :
    angularFourierPos (weylComplexDifferintegral ν f) lam =
      (-Complex.I * (lam : ℂ)) ^ ν * angularFourierPos f lam := by
  rw [angularFourierPos_eq_angularFourier_neg, angularFourierPos_eq_angularFourier_neg,
    angularFourier_weyl_multiplier_of_integrable hf hint hw_neg hcd_nonneg (neg_ne_zero.mpr hlam)]
  congr 2; push_cast; ring

private lemma angularFourier_zero_eq_zero_of_pure_imag {ν : ℂ} {f g : ℝ → ℂ}
    (hre0 : ν.re = 0) (him : ν.im ≠ 0) (hcont_f : ContinuousAt f 0) (hcont_g : ContinuousAt g 0)
    (hne : ∀ l : ℝ, l ≠ 0 → g l = (Complex.I * (l : ℂ)) ^ ν * f l) :
    g 0 = 0 := by
  set b : ℝ := |ν.im|
  have hb : 0 < b := abs_pos.mpr him
  let a : ℝ → ℕ → ℝ := fun θ m ↦ Real.exp (-(2 * Real.pi * (m : ℝ) + θ) / b)
  have ha_lim : ∀ θ : ℝ, Tendsto (a θ) atTop (𝓝 0) := fun θ ↦ by
    refine Real.tendsto_exp_atBot.comp ?_
    have h1 : Tendsto (fun m : ℕ ↦ (m : ℝ) * (-(2 * Real.pi / b)) + (-θ / b)) atTop atBot :=
      (Tendsto.atTop_mul_const_of_neg (neg_lt_zero.mpr (by positivity))
        tendsto_natCast_atTop_atTop).atBot_add tendsto_const_nhds
    exact h1.congr fun m ↦ by ring
  have hcpow_i : ∀ t : ℝ, 0 < t → (Complex.I * (t : ℂ)) ^ ν =
      Complex.exp (-(ν.im * (Real.pi / 2))) * Complex.exp (Complex.I * (ν.im * Real.log t)) :=
    fun t ht ↦ by
      have hz : Complex.I * (t : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne')
      have hν_eq : ν = (ν.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre0]
      rw [Complex.cpow_def_of_ne_zero hz, Complex.log, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg ht.le, Complex.arg_mul_ofReal _ ht, Complex.arg_I,
        ← Complex.exp_add]
      conv_lhs => rw [hν_eq]
      congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have ha_pow : ∀ (θ : ℝ) (m : ℕ), (Complex.I * (a θ m : ℂ)) ^ ν =
      Complex.exp (-(ν.im * (Real.pi / 2))) *
        Complex.exp (if 0 ≤ ν.im then -((θ : ℂ) * Complex.I) else (θ : ℂ) * Complex.I) :=
    fun θ m ↦ by
      rw [hcpow_i (a θ m) (Real.exp_pos _), Real.log_exp]; congr 1
      by_cases h : 0 ≤ ν.im
      · simp only [ite_eq_left h]
        have hmul : Complex.I * (ν.im * ↑(-(2 * Real.pi * ↑m + θ) / b)) =
            ((-(m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + -((θ : ℂ) * Complex.I) := by
          push_cast; field_simp [hb.ne']
          rw [show (ν.im : ℂ) = (b : ℂ) by exact_mod_cast (abs_of_nonneg h).symm]; ring
        rw [hmul, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
      · simp only [ite_eq_right h]
        have hmul : Complex.I * (ν.im * ↑(-(2 * Real.pi * ↑m + θ) / b)) =
            ((m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + (θ : ℂ) * Complex.I := by
          push_cast; field_simp [hb.ne']
          rw [show (ν.im : ℂ) = -(b : ℂ) by
            have := abs_of_neg (not_le.mp h); exact_mod_cast (by linarith : ν.im = -b)]; ring
        rw [hmul, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  have hlim_eq : ∀ (θ : ℝ) (c : ℂ),
      Complex.exp (if 0 ≤ ν.im then -((θ : ℂ) * Complex.I) else (θ : ℂ) * Complex.I) = c →
      g 0 = Complex.exp (-(ν.im * (Real.pi / 2))) * c * f 0 := fun θ c hc ↦ by
    have h1 : Tendsto (fun m : ℕ ↦ g (a θ m)) atTop (𝓝 (g 0)) := hcont_g.tendsto.comp (ha_lim θ)
    have h2 : Tendsto (fun m : ℕ ↦ g (a θ m)) atTop
        (𝓝 (Complex.exp (-(ν.im * (Real.pi / 2))) * c * f 0)) := by
      have heq : (fun m : ℕ ↦ g (a θ m)) =
          fun m : ℕ ↦ Complex.exp (-(ν.im * (Real.pi / 2))) * c * f (a θ m) := by
        ext m; rw [hne (a θ m) (Real.exp_pos _).ne', ha_pow θ m, hc]
      rw [heq]; exact (hcont_f.tendsto.comp (ha_lim θ)).const_mul _
    exact tendsto_nhds_unique h1 h2
  have heq1 := hlim_eq 0 1 (by split_ifs <;> simp)
  have heq2 := hlim_eq Real.pi (-1) (by split_ifs <;> simp [Complex.exp_neg, Complex.exp_pi_mul_I])
  have hsum : g 0 + g 0 = 0 := by
    calc g 0 + g 0 = Complex.exp (-(ν.im * (Real.pi / 2))) * 1 * f 0 +
          Complex.exp (-(ν.im * (Real.pi / 2))) * (-1) * f 0 := congrArg₂ (· + ·) heq1 heq2
      _ = 0 := by ring
  exact (mul_eq_zero.mp (by linear_combination hsum : (2 : ℂ) * g 0 = 0)).resolve_left
    (by norm_num)

/-- Standard ($e^{-i\lambda x}$) angular-frequency $L^1(\mathbb{R})$ Weyl Fourier multiplier
identity at **all** $\lambda \in \mathbb{R}$ (including $\lambda = 0$) when
$\mathrm{Re}(\nu) \ge 0$. -/
theorem angularFourier_weyl_multiplier_of_integrable_of_re_nonneg {ν : ℂ} {f : ℝ → ℂ}
    (hν : 0 ≤ ν.re) (hf : Integrable f volume)
    (hcd : ContDiff ℝ (⌊ν.re⌋₊ + 1) (weylComplexIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) f))
    (hint : Integrable (weylComplexDifferintegral ν f) volume) (lam : ℝ) :
    angularFourier (weylComplexDifferintegral ν f) lam =
      (Complex.I * (lam : ℂ)) ^ ν * angularFourier f lam := by
  have hne : ∀ l : ℝ, l ≠ 0 → angularFourier (weylComplexDifferintegral ν f) l =
      (Complex.I * (l : ℂ)) ^ ν * angularFourier f l := fun l hl ↦
    angularFourier_weyl_multiplier_of_integrable hf hint (fun h ↦ (not_lt_of_ge hν h).elim)
      (fun _ ↦ hcd) hl
  by_cases hlam : lam ≠ 0
  · exact hne lam hlam
  · push Not at hlam; subst hlam
    simp only [Complex.ofReal_zero, mul_zero]
    have hcont_g : ContinuousAt (angularFourier (weylComplexDifferintegral ν f)) 0 :=
      (continuous_angularFourier hint).continuousAt
    have hcont_f : ContinuousAt (angularFourier f) 0 := (continuous_angularFourier hf).continuousAt
    have h1 : Tendsto (fun n : ℕ ↦ angularFourier (weylComplexDifferintegral ν f)
        (1 / ((n : ℝ) + 1))) atTop (𝓝 (angularFourier (weylComplexDifferintegral ν f) 0)) :=
      hcont_g.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
    by_cases hν0 : ν = 0
    · subst hν0
      have h2 := hcont_f.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
      have heq : (fun n : ℕ ↦ angularFourier (weylComplexDifferintegral 0 f) (1 / ((n : ℝ) + 1))) =
          fun n : ℕ ↦ angularFourier f (1 / ((n : ℝ) + 1)) := by
        ext n; simpa using hne (1 / ((n : ℝ) + 1)) (by positivity)
      rw [heq] at h1; simpa using tendsto_nhds_unique h1 h2
    · rw [Complex.zero_cpow hν0, zero_mul]
      by_cases hpos : 0 < ν.re
      · have hsym : Tendsto (fun n : ℕ ↦ (Complex.I * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) ^ ν)
            atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hnorm_eq : (fun n : ℕ ↦ ‖(Complex.I * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) ^ ν‖) =
              fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ ν.re * Real.exp (-ν.im * (Real.pi / 2)) := by
            ext n
            have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            have hz : Complex.I * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) ≠ 0 :=
              mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hε.ne')
            rw [Complex.norm_cpow_of_ne_zero hz, norm_mul, Complex.norm_I, one_mul,
              Complex.norm_real, Real.norm_of_nonneg hε.le, Complex.arg_mul_ofReal _ hε,
              Complex.arg_I, div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring
          rw [hnorm_eq]
          have hrpow : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ ν.re) atTop (𝓝 0) := by
            simpa [Function.comp_def, Real.zero_rpow hpos.ne'] using
              (Real.continuous_rpow_const hpos.le).continuousAt.tendsto.comp
                tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using hrpow.mul_const (Real.exp (-ν.im * (Real.pi / 2)))
        have h2 : Tendsto (fun n : ℕ ↦ (Complex.I * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) ^ ν *
            angularFourier f (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
          simpa using hsym.mul (hcont_f.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat)
        have heq : (fun n : ℕ ↦ angularFourier (weylComplexDifferintegral ν f)
              (1 / ((n : ℝ) + 1))) =
            fun n : ℕ ↦ (Complex.I * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) ^ ν *
              angularFourier f (1 / ((n : ℝ) + 1)) := by
          ext n; exact hne (1 / ((n : ℝ) + 1)) (by positivity)
        rw [heq] at h1; exact tendsto_nhds_unique h1 h2
      · have hre0 : ν.re = 0 := le_antisymm (not_lt.mp hpos) hν
        exact angularFourier_zero_eq_zero_of_pure_imag hre0
          (fun him0 ↦ hν0 (Complex.ext hre0 him0)) hcont_f hcont_g hne

/-- Forward-phase ($e^{+i\lambda x}$) angular-frequency $L^1(\mathbb{R})$ Weyl Fourier multiplier
identity at **all** $\lambda \in \mathbb{R}$ (including $\lambda = 0$) when
$\mathrm{Re}(\nu) \ge 0$. -/
theorem angularFourierPos_weyl_multiplier_of_integrable_of_re_nonneg {ν : ℂ} {f : ℝ → ℂ}
    (hν : 0 ≤ ν.re) (hf : Integrable f volume)
    (hcd : ContDiff ℝ (⌊ν.re⌋₊ + 1) (weylComplexIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) f))
    (hint : Integrable (weylComplexDifferintegral ν f) volume) (lam : ℝ) :
    angularFourierPos (weylComplexDifferintegral ν f) lam =
      (-Complex.I * (lam : ℂ)) ^ ν * angularFourierPos f lam := by
  rw [angularFourierPos_eq_angularFourier_neg, angularFourierPos_eq_angularFourier_neg,
    angularFourier_weyl_multiplier_of_integrable_of_re_nonneg hν hf hcd hint (-lam)]
  congr 2; push_cast; ring

/-- Unit-frequency Weyl Fourier multiplier identity on Schwartz functions
$\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ across all $\nu \in \mathbb{C}$ at
$\xi \ne 0$. -/
theorem fourier_weyl_multiplier_schwartz {ν : ℂ} {φ : 𝓢(ℝ, ℂ)}
    (hint : Integrable (weylComplexDifferintegral ν φ) volume) {ξ : ℝ} (hξ : ξ ≠ 0) :
    𝓕 (weylComplexDifferintegral ν φ) ξ =
      (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ ν * 𝓕 (φ : ℝ → ℂ) ξ :=
  fourier_weyl_multiplier_of_integrable φ.integrable hint
    (fun _ ↦ ⟨0, φ.weylComplexIntegrableAt ν 0⟩)
    (fun _ ↦ (contDiff_weylComplexIntegral_schwartz (sub_floor_add_one_re_lt_zero ν) φ).of_le
      (by simp)) hξ

/-- Standard ($e^{-i\lambda x}$) angular-frequency Weyl Fourier multiplier identity on Schwartz
functions across all $\nu \in \mathbb{C}$ at $\lambda \ne 0$. -/
theorem angularFourier_weyl_multiplier_schwartz {ν : ℂ} {φ : 𝓢(ℝ, ℂ)}
    (hint : Integrable (weylComplexDifferintegral ν φ) volume) {lam : ℝ} (hlam : lam ≠ 0) :
    angularFourier (weylComplexDifferintegral ν φ) lam =
      (Complex.I * (lam : ℂ)) ^ ν * angularFourier (φ : ℝ → ℂ) lam :=
  angularFourier_weyl_multiplier_of_integrable φ.integrable hint
    (fun _ ↦ ⟨0, φ.weylComplexIntegrableAt ν 0⟩)
    (fun _ ↦ (contDiff_weylComplexIntegral_schwartz (sub_floor_add_one_re_lt_zero ν) φ).of_le
      (by simp)) hlam

/-- Forward-phase ($e^{+i\lambda x}$) angular-frequency Weyl Fourier multiplier identity on Schwartz
functions across all $\nu \in \mathbb{C}$ at $\lambda \ne 0$. -/
theorem angularFourierPos_weyl_multiplier_schwartz {ν : ℂ} {φ : 𝓢(ℝ, ℂ)}
    (hint : Integrable (weylComplexDifferintegral ν φ) volume) {lam : ℝ} (hlam : lam ≠ 0) :
    angularFourierPos (weylComplexDifferintegral ν φ) lam =
      (-Complex.I * (lam : ℂ)) ^ ν * angularFourierPos (φ : ℝ → ℂ) lam :=
  angularFourierPos_weyl_multiplier_of_integrable φ.integrable hint
    (fun _ ↦ ⟨0, φ.weylComplexIntegrableAt ν 0⟩)
    (fun _ ↦ (contDiff_weylComplexIntegral_schwartz (sub_floor_add_one_re_lt_zero ν) φ).of_le
      (by simp)) hlam

/-- Standard ($e^{-i\lambda x}$) angular-frequency Weyl Fourier multiplier identity on Schwartz
functions at **all** $\lambda \in \mathbb{R}$ when $\mathrm{Re}(\nu) \ge 0$. -/
theorem angularFourier_weyl_multiplier_schwartz_of_re_nonneg {ν : ℂ} {φ : 𝓢(ℝ, ℂ)} (hν : 0 ≤ ν.re)
    (hint : Integrable (weylComplexDifferintegral ν φ) volume) (lam : ℝ) :
    angularFourier (weylComplexDifferintegral ν φ) lam =
      (Complex.I * (lam : ℂ)) ^ ν * angularFourier (φ : ℝ → ℂ) lam :=
  angularFourier_weyl_multiplier_of_integrable_of_re_nonneg hν φ.integrable
    ((contDiff_weylComplexIntegral_schwartz (sub_floor_add_one_re_lt_zero ν) φ).of_le (by simp))
    hint lam

/-- Forward-phase ($e^{+i\lambda x}$) angular-frequency Weyl Fourier multiplier identity on Schwartz
functions at **all** $\lambda \in \mathbb{R}$ when $\mathrm{Re}(\nu) \ge 0$. -/
theorem angularFourierPos_weyl_multiplier_schwartz_of_re_nonneg {ν : ℂ} {φ : 𝓢(ℝ, ℂ)}
    (hν : 0 ≤ ν.re) (hint : Integrable (weylComplexDifferintegral ν φ) volume) (lam : ℝ) :
    angularFourierPos (weylComplexDifferintegral ν φ) lam =
      (-Complex.I * (lam : ℂ)) ^ ν * angularFourierPos (φ : ℝ → ℂ) lam :=
  angularFourierPos_weyl_multiplier_of_integrable_of_re_nonneg hν φ.integrable
    ((contDiff_weylComplexIntegral_schwartz (sub_floor_add_one_re_lt_zero ν) φ).of_le (by simp))
    hint lam

/-! ### Single-Schwartz-Factor Convolution Intertwining -/

private lemma convolution_mul_comm (f g : ℝ → ℂ) (x : ℝ) :
    (f ⋆[ContinuousLinearMap.mul ℂ ℂ] g) x = (g ⋆[ContinuousLinearMap.mul ℂ ℂ] f) x := by
  simp only [convolution_def, ContinuousLinearMap.mul_apply']
  rw [← integral_sub_left_eq_self (fun y : ℝ ↦ f y * g (x - y)) volume x]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only; rw [sub_sub_cancel, mul_comm]

private noncomputable def schwartzSubLeft (x : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ
    (by fun_prop : Function.HasTemperateGrowth fun y : ℝ ↦ x - y)
    (AntilipschitzWith.of_le_mul_dist (K := 1) fun a b ↦ by simp [dist_eq_norm, norm_sub_rev])

private lemma schwartzSubLeft_apply (x : ℝ) (φ : 𝓢(ℝ, ℂ)) (y : ℝ) :
    schwartzSubLeft x φ y = φ (x - y) :=
  rfl

/-- Right single-Schwartz-factor convolution intertwining for `weylComplexIntegral` when
$\mathrm{Re}(\nu) < 0$: for $f \in L^1(\mathbb{R})$ with `WeylComplexIntegrableAt ν f x₀` at some
$x_0 \in \mathbb{R}$ and any $\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$,
$((D_+^\nu f) * \varphi)(x) = (f * (D_+^\nu \varphi))(x)$. -/
theorem weylComplexIntegral_convolution_schwartz_right {ν : ℂ} (hν : ν.re < 0) {f : ℝ → ℂ}
    {x₀ : ℝ} (hf : Integrable f volume) (hw₀ : WeylComplexIntegrableAt ν f x₀) (φ : 𝓢(ℝ, ℂ))
    (x : ℝ) :
    ((weylComplexIntegral ν f) ⋆[ContinuousLinearMap.mul ℂ ℂ] (φ : ℝ → ℂ)) x =
      (f ⋆[ContinuousLinearMap.mul ℂ ℂ] (weylComplexIntegral ν φ)) x := by
  set k : ℕ := ⌈max (0 : ℝ) (-ν.re - 1)⌉₊
  obtain ⟨_, hloc_int⟩ := weyl_local_integrable hν hf
  obtain ⟨M, hM_nn, hae_wb⟩ := weyl_ae_integrable_and_norm_bound hν hf hw₀
  let ρ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let G : ℝ × ℝ → ℂ := fun p ↦ (p.2 : ℂ) ^ (-ν - 1) * f (p.1 - p.2) * φ (x - p.1)
  let H : ℝ × ℝ → ℂ := fun p ↦ (p.2 : ℂ) ^ (-ν - 1) * f p.1 * φ (x - p.1 - p.2)
  have hG_meas : AEStronglyMeasurable G (volume.prod ρ) :=
    (((Complex.measurable_ofReal.comp measurable_snd).pow_const (-ν - 1)).aestronglyMeasurable.mul
      (((hf.aestronglyMeasurable.comp_fst).comp_measurePreserving
        (measurePreserving_sub_prod volume volume)).mono_measure
        (Measure.prod_mono le_rfl Measure.restrict_le_self))).mul
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ φ (x - p.1)).aestronglyMeasurable
  have hH_meas : AEStronglyMeasurable H (volume.prod ρ) :=
    (((Complex.measurable_ofReal.comp measurable_snd).pow_const (-ν - 1)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable.comp_fst).mul
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ φ (x - p.1 - p.2)).aestronglyMeasurable
  have hG_fin : ∫⁻ p : ℝ × ℝ, ‖G p‖ₑ ∂(volume.prod ρ) < ⊤ := by
    rw [lintegral_prod _ hG_meas.eNorm]
    let B : ℝ → ℝ := fun y ↦ ‖φ (x - y)‖ *
      ((∫ t in Ioc (0 : ℝ) 1, t ^ (-ν.re - 1) * ‖f (y - t)‖) + M * (1 + ‖y‖) ^ k)
    have hB_int : Integrable B volume := by
      have hB1 : Integrable (fun y : ℝ ↦ ‖φ (x - y)‖ *
          ∫ t in Ioc (0 : ℝ) 1, t ^ (-ν.re - 1) * ‖f (y - t)‖) volume := by
        refine (hloc_int.const_mul (SchwartzMap.seminorm ℝ 0 0 φ)).mono'
          ((by fun_prop : Continuous fun y : ℝ ↦ ‖φ (x - y)‖).aestronglyMeasurable.mul
            hloc_int.aestronglyMeasurable) ?_
        filter_upwards with y
        have hnn : 0 ≤ ∫ t in Ioc (0 : ℝ) 1, t ^ (-ν.re - 1) * ‖f (y - t)‖ :=
          setIntegral_nonneg measurableSet_Ioc fun t ht ↦
            mul_nonneg (Real.rpow_nonneg ht.1.le _) (norm_nonneg _)
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hnn)]
        exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ φ (x - y)) hnn
      have hB2 : Integrable (fun y : ℝ ↦ ‖φ (x - y)‖ * (M * (1 + ‖y‖) ^ k)) volume := by
        refine ((integrable_one_add_norm_pow_mul_schwartz k (schwartzSubLeft x φ)).const_mul
          M).congr (Eventually.of_forall fun y ↦ ?_)
        dsimp only; rw [schwartzSubLeft_apply]; ring
      exact (hB1.add hB2).congr (Eventually.of_forall fun y ↦ by dsimp [B]; ring)
    have hae_le : (fun y : ℝ ↦ ∫⁻ t : ℝ, ‖G (y, t)‖ₑ ∂ρ) ≤ᵐ[volume]
        fun y : ℝ ↦ ENNReal.ofReal (B y) := by
      filter_upwards [hae_wb] with y ⟨hy_w, hy_bd⟩
      have hint_t := (weylComplexIntegrableAt_iff_of_re_lt_zero hν f y).mp hy_w
      have hrew : (∫⁻ t : ℝ, ‖G (y, t)‖ₑ ∂ρ) =
          ‖φ (x - y)‖ₑ * ∫⁻ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (-ν - 1) * f (y - t)‖ₑ := by
        rw [← lintegral_const_mul'' _ hint_t.aestronglyMeasurable.eNorm]
        exact lintegral_congr fun t ↦ by dsimp only [G]; rw [eNorm_mul, mul_comm]
      rw [hrew, ← ofReal_norm, ← ofReal_integral_norm_eq_lintegral_eNorm hint_t,
        ← ENNReal.ofReal_mul (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      have heq_r : (∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (-ν - 1) * f (y - t)‖) =
          ∫ t in Ioi (0 : ℝ), t ^ (-ν.re - 1) * ‖f (y - t)‖ :=
        setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
          simp [Complex.sub_re, Complex.neg_re]
      rwa [heq_r]
    refine (lintegral_mono_ae hae_le).trans_lt ?_
    have hnn : ∀ y : ℝ, 0 ≤ B y := fun y ↦ mul_nonneg (norm_nonneg _)
      (add_nonneg (setIntegral_nonneg measurableSet_Ioc fun t ht ↦
        mul_nonneg (Real.rpow_nonneg ht.1.le _) (norm_nonneg _)) (by positivity))
    simp [← ofReal_integral_eq_lintegral_ofReal hB_int (Eventually.of_forall hnn)]
  have hG_int : Integrable G (volume.prod ρ) := ⟨hG_meas, hG_fin⟩
  have hH_int : Integrable H (volume.prod ρ) := by
    refine ⟨hH_meas, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hH_meas.eNorm]
    have hslice : ∀ t : ℝ, (∫⁻ u : ℝ, ‖H (u, t)‖ₑ) = ∫⁻ y : ℝ, ‖G (y, t)‖ₑ := fun t ↦ by
      rw [← lintegral_add_right_eq_self (fun y : ℝ ↦ ‖G (y, t)‖ₑ) t]
      exact lintegral_congr fun u ↦ by
        dsimp only [G, H]; rw [add_sub_cancel_right, sub_add_eq_sub_sub]
    simp_rw [hslice, ← lintegral_prod_symm _ hG_meas.eNorm]; exact hG_fin
  have hlhs : ((weylComplexIntegral ν f) ⋆[ContinuousLinearMap.mul ℂ ℂ] (φ : ℝ → ℂ)) x =
      (Complex.Gamma (-ν))⁻¹ * ∫ y : ℝ, ∫ t : ℝ, G (y, t) ∂ρ := by
    simp only [convolution_def, ContinuousLinearMap.mul_apply', weylComplexIntegral_def]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp only; rw [mul_assoc, ← integral_mul_const])
  have hrhs : (f ⋆[ContinuousLinearMap.mul ℂ ℂ] (weylComplexIntegral ν φ)) x =
      (Complex.Gamma (-ν))⁻¹ * ∫ u : ℝ, ∫ t : ℝ, H (u, t) ∂ρ := by
    simp only [convolution_def, ContinuousLinearMap.mul_apply', weylComplexIntegral_def]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only; rw [mul_left_comm, ← integral_const_mul]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp only [H]; ring
  rw [hlhs, hrhs, ← integral_prod G hG_int, integral_prod_symm G hG_int,
    ← integral_prod H hH_int, integral_prod_symm H hH_int]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [← integral_add_right_eq_self (fun y : ℝ ↦ G (y, t)) t]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ by
    dsimp only [G, H]; rw [add_sub_cancel_right, sub_add_eq_sub_sub])

/-- Left single-Schwartz-factor convolution intertwining for `weylComplexIntegral` when
$\mathrm{Re}(\nu) < 0$: for $f \in L^1(\mathbb{R})$ with `WeylComplexIntegrableAt ν f x₀` at some
$x_0 \in \mathbb{R}$ and any $\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$,
$((D_+^\nu \varphi) * f)(x) = (\varphi * (D_+^\nu f))(x)$. -/
theorem weylComplexIntegral_convolution_schwartz_left {ν : ℂ} (hν : ν.re < 0) {f : ℝ → ℂ}
    {x₀ : ℝ} (hf : Integrable f volume) (hw₀ : WeylComplexIntegrableAt ν f x₀) (φ : 𝓢(ℝ, ℂ))
    (x : ℝ) :
    ((weylComplexIntegral ν φ) ⋆[ContinuousLinearMap.mul ℂ ℂ] f) x =
      ((φ : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ] (weylComplexIntegral ν f)) x := by
  rw [convolution_mul_comm, convolution_mul_comm (φ : ℝ → ℂ),
    weylComplexIntegral_convolution_schwartz_right hν hf hw₀ φ x]

/-- Right single-Schwartz-factor convolution intertwining for `weylComplexDifferintegral` across
**all** complex orders $\nu \in \mathbb{C}$:
$((D_+^\nu f) * \varphi)(x) = (f * (D_+^\nu \varphi))(x)$. -/
theorem weylComplexDifferintegral_convolution_schwartz_right {ν : ℂ} {f : ℝ → ℂ}
    (hf : Integrable f volume)
    (hw_neg : ν.re < 0 → ∃ x₀ : ℝ, WeylComplexIntegrableAt ν f x₀)
    (hcd_nonneg : 0 ≤ ν.re →
      ContDiff ℝ (⌊ν.re⌋₊ + 1) (weylComplexIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) f))
    (hint_nonneg : 0 ≤ ν.re → Integrable (weylComplexDifferintegral ν f) volume)
    (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    ((weylComplexDifferintegral ν f) ⋆[ContinuousLinearMap.mul ℂ ℂ] (φ : ℝ → ℂ)) x =
      (f ⋆[ContinuousLinearMap.mul ℂ ℂ] (weylComplexDifferintegral ν φ)) x := by
  by_cases hν : ν.re < 0
  · obtain ⟨x₀, hw₀⟩ := hw_neg hν
    rw [show weylComplexDifferintegral ν f = weylComplexIntegral ν f from
        funext (weylComplexDifferintegral_of_re_lt_zero hν f),
      show weylComplexDifferintegral ν φ = weylComplexIntegral ν φ from
        funext (weylComplexDifferintegral_of_re_lt_zero hν φ)]
    exact weylComplexIntegral_convolution_schwartz_right hν hf hw₀ φ x
  · have hν0 : 0 ≤ ν.re := not_lt.mp hν
    set n : ℕ := ⌊ν.re⌋₊ + 1
    have hνn_lt : (ν - (n : ℂ)).re < 0 := sub_floor_add_one_re_lt_zero ν
    have hνn_ge : -1 ≤ (ν - (n : ℂ)).re := by
      rw [Complex.sub_re, Complex.natCast_re, Nat.cast_add, Nat.cast_one]
      linarith [Nat.floor_le hν0]
    obtain ⟨x₀, hw₀⟩ := (ae_weylComplexIntegrableAt_of_re_ge_neg_one hνn_ge hνn_lt hf).exists
    let g₀ : ℝ → ℂ := weylComplexIntegral (ν - (n : ℂ)) f
    have hg_eq : weylComplexDifferintegral ν f = iteratedDeriv n g₀ :=
      funext (weylComplexDifferintegral_of_re_nonneg hν0 f)
    let ψ : 𝓢(ℝ, ℂ) := (SchwartzMap.derivCLM ℂ ℂ)^[n] φ
    have hibp_step :
        ((weylComplexDifferintegral ν f) ⋆[ContinuousLinearMap.mul ℂ ℂ] (φ : ℝ → ℂ)) x =
          (g₀ ⋆[ContinuousLinearMap.mul ℂ ℂ] (ψ : ℝ → ℂ)) x := by
      simp only [convolution_def, ContinuousLinearMap.mul_apply']
      have hcomm : (∫ y : ℝ, weylComplexDifferintegral ν f y * φ (x - y)) =
          ∫ y : ℝ, schwartzSubLeft x φ y * iteratedDeriv n g₀ y :=
        integral_congr_ae (Eventually.of_forall fun y ↦ by
          dsimp only; rw [hg_eq, schwartzSubLeft_apply, mul_comm])
      rw [hcomm, ibp_schwartz_iteratedDeriv (hcd_nonneg hν0) (hg_eq ▸ hint_nonneg hν0)
        (schwartzSubLeft x φ), ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      change (-1 : ℂ) ^ n * (iteratedDeriv n (schwartzSubLeft x φ : ℝ → ℂ) y * g₀ y) = _
      have hiter : iteratedDeriv n (schwartzSubLeft x φ : ℝ → ℂ) y =
          (-1 : ℂ) ^ n * iteratedDeriv n (φ : ℝ → ℂ) (x - y) := by
        change iteratedDeriv n (fun z : ℝ ↦ φ (x - z)) y = _
        have h := congrFun (iteratedDeriv_comp_const_sub (n := n) (f := (φ : ℝ → ℂ)) (s := x)) y
        simpa [smul_eq_mul] using h
      have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
      rw [hiter, ← mul_assoc, ← mul_assoc, hsign, one_mul, mul_comm,
        schwartz_derivCLM_iterate_apply n φ (x - y)]
    rw [hibp_step, weylComplexIntegral_convolution_schwartz_right hνn_lt hf hw₀ ψ x]
    have hcap : weylComplexIntegral (ν - (n : ℂ)) ψ = weylComplexDifferintegral ν φ := by
      ext z
      rw [weylComplexDifferintegral_eq_caputo_schwartz ν φ z, weylComplexCaputoDeriv_def]
      congr 1; exact funext (schwartz_derivCLM_iterate_apply n φ)
    rw [hcap]

/-- Left single-Schwartz-factor convolution intertwining for `weylComplexDifferintegral` across
**all** complex orders $\nu \in \mathbb{C}$:
$((D_+^\nu \varphi) * f)(x) = (\varphi * (D_+^\nu f))(x)$. -/
theorem weylComplexDifferintegral_convolution_schwartz_left {ν : ℂ} {f : ℝ → ℂ}
    (hf : Integrable f volume)
    (hw_neg : ν.re < 0 → ∃ x₀ : ℝ, WeylComplexIntegrableAt ν f x₀)
    (hcd_nonneg : 0 ≤ ν.re →
      ContDiff ℝ (⌊ν.re⌋₊ + 1) (weylComplexIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) f))
    (hint_nonneg : 0 ≤ ν.re → Integrable (weylComplexDifferintegral ν f) volume)
    (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    ((weylComplexDifferintegral ν φ) ⋆[ContinuousLinearMap.mul ℂ ℂ] f) x =
      ((φ : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ] (weylComplexDifferintegral ν f)) x := by
  rw [convolution_mul_comm, convolution_mul_comm (φ : ℝ → ℂ),
    weylComplexDifferintegral_convolution_schwartz_right hf hw_neg hcd_nonneg hint_nonneg φ x]

end MeasureTheory
