module

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import PaperLib.Analysis.LaplaceTransform.PaleyWiener.GelfandShilovZ
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Symmetric Gaussian Fourier Integrals and Diffusion-Kernel Laplace Transforms

Unitary $L^1$ Fourier inversion, symmetric Gaussian Fourier identities, inverse-Gaussian definite
integrals on $(0, \infty)$, closed-form unilateral Laplace transforms and super-polynomial decay
for 1D reaction–diffusion single- and double-layer heat kernels, and exact Laplace transforms and
short-time asymptotic bounds for Robin and Dirichlet boundary kernels.

## Main declarations

- `PaleyWiener.unitaryFourierInv_unitaryFourier_of_integrable`,
  `LaplaceTransform.integral_cexp_neg_I_mul_sub_sq`,
  `LaplaceTransform.integral_I_mul_cexp_neg_I_mul_sub_sq`,
  `LaplaceTransform.integral_Ioi_exp_neg_sq_sub_div_sq`.
- `LaplaceTransform.heatSingleLayerKernel`, `LaplaceTransform.heatDoubleLayerKernel`,
  `LaplaceTransform.realLaplaceTransform_heatSingleLayerKernel`,
  `LaplaceTransform.realLaplaceTransform_heatDoubleLayerKernel`,
  `LaplaceTransform.isLittleO_exp_neg_sqrt_atTop`,
  `LaplaceTransform.isLittleO_heatSingleLayerKernel_nhdsGT`,
  `LaplaceTransform.isLittleO_heatDoubleLayerKernel_nhdsGT`.
- `LaplaceTransform.robinResolventKernel`,
  `LaplaceTransform.realLaplaceTransform_exp_neg_mul_robinResolventKernel`,
  `LaplaceTransform.abs_exp_neg_mul_robinResolventKernel_sub_le`,
  `LaplaceTransform.dirichletFluxKernel`,
  `LaplaceTransform.realLaplaceTransform_dirichletFluxKernel`,
  `LaplaceTransform.abs_dirichletFluxKernel_sub_le`.

## References

* Anani Kwassi, *Analytical approximations in short times of exact operational solutions to
  reaction diffusion problems on bounded intervals*, arXiv:2305.12911 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Set Topology
open scoped ENNReal FourierTransform Interval

namespace PaleyWiener

/-- Unitary Fourier inversion on $\mathbb{R}$ for continuous $L^1$ functions whose unitary Fourier
transform is integrable. -/
theorem unitaryFourierInv_unitaryFourier_of_integrable {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf_int : Integrable f) (hFf_int : Integrable (unitaryFourier f)) :
    ∀ x : ℝ, unitaryFourierInv (unitaryFourier f) x = f x := by
  intro x; let c : ℂ := ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹
  have hs_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
  have hfn : (fun η : ℝ ↦ unitaryFourier f (2 * Real.pi * η)) = fun η : ℝ ↦ c * 𝓕 f η := by
    ext η; rw [unitaryFourier_eq_fourier, mul_div_cancel_left₀ η Real.two_pi_pos.ne']
  have h𝓕_int : Integrable (𝓕 f) := ((hFf_int.comp_mul_left' Real.two_pi_pos.ne').const_mul
    c⁻¹).congr (Eventually.of_forall fun η ↦ by
      dsimp only; rw [congrFun hfn η, inv_mul_cancel_left₀ (inv_ne_zero hs_ne)])
  have hsmul : 𝓕⁻ (fun η : ℝ ↦ c * 𝓕 f η) x = c * (𝓕⁻ (𝓕 f)) x := by
    rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg,
      Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
      ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun η ↦ by dsimp [smul_eq_mul]; ring)
  rw [unitaryFourierInv_eq_fourierInv, hfn, hsmul, congrFun (hf_cont.fourierInv_fourier_eq hf_int
    h𝓕_int) x, ← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul]

end PaleyWiener

namespace LaplaceTransform

private lemma integrableOn_Ioi_of_eq {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    (hfg : ∀ x ∈ Ioi (0 : ℝ), f x = g x) : IntegrableOn g (Ioi 0) :=
  hf.congr_fun hfg measurableSet_Ioi

/-! ### Symmetric Gaussian Fourier Integrals -/

/-- Integrability of $\xi \mapsto \mathrm{e}^{-\mathrm{i}\xi z - \alpha \xi^2}$ on $\mathbb{R}$. -/
lemma integrable_cexp_neg_I_mul_sub_sq {α : ℝ} (hα : 0 < α) (z : ℝ) :
    Integrable (fun ξ : ℝ ↦ Complex.exp (-Complex.I * ξ * z - α * ξ ^ 2)) :=
  (integrable_cexp_quadratic (by simpa using hα : 0 < ((α : ℂ)).re)
    (-Complex.I * z) 0).congr (Eventually.of_forall fun ξ ↦ by ring_nf)

/-- Symmetric Gaussian Fourier integral on $\mathbb{R}$. -/
theorem integral_cexp_neg_I_mul_sub_sq {α : ℝ} (hα : 0 < α) (z : ℝ) :
    ∫ ξ : ℝ, Complex.exp (-Complex.I * ξ * z - α * ξ ^ 2) =
      ((Real.sqrt (Real.pi / α) * Real.exp (-z ^ 2 / (4 * α)) : ℝ) : ℂ) := by
  have hg := fourierIntegral_gaussian (by simpa using hα : 0 < ((α : ℂ)).re) (-(z : ℂ))
  rw [show (∫ ξ : ℝ, Complex.exp (Complex.I * (-(z : ℂ)) * ξ) * Complex.exp (-(α : ℂ) * ξ ^ 2)) =
      ∫ ξ : ℝ, Complex.exp (-Complex.I * ξ * z - α * ξ ^ 2) from integral_congr_ae
    (Eventually.of_forall fun ξ ↦ by dsimp; rw [← Complex.exp_add]; congr 1; ring)] at hg
  rw [hg, show ((Real.pi : ℂ) / (α : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / α) : ℝ) : ℂ) by
      rw [← Complex.ofReal_div, Real.sqrt_eq_rpow, Complex.ofReal_cpow (div_pos Real.pi_pos hα).le]
      push_cast; rfl,
    show Complex.exp (-(-(z : ℂ)) ^ 2 / (4 * (α : ℂ))) = ((Real.exp (-z ^ 2 / (4 * α)) : ℝ) : ℂ) by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring, Complex.ofReal_mul]

/-- Frequency-weighted symmetric Gaussian Fourier integral on $\mathbb{R}$. -/
theorem integral_I_mul_cexp_neg_I_mul_sub_sq {α : ℝ} (hα : 0 < α) (z : ℝ) :
    ∫ ξ : ℝ, Complex.I * ξ * Complex.exp (-Complex.I * ξ * z - α * ξ ^ 2) =
      (((z / (2 * α)) * Real.sqrt (Real.pi / α) * Real.exp (-z ^ 2 / (4 * α)) : ℝ) : ℂ) := by
  let u : ℝ → ℂ := fun ξ ↦ Complex.exp (-Complex.I * ξ * z)
  let v : ℝ → ℂ := fun ξ ↦ Complex.exp (-α * ξ ^ 2)
  have hexp : ∀ ξ : ℝ, Complex.exp (-Complex.I * ξ * z - α * ξ ^ 2) = u ξ * v ξ := fun ξ ↦ by
    dsimp [u, v]; rw [← Complex.exp_add]; congr 1; ring
  have hu : ∀ ξ : ℝ, HasDerivAt u (-Complex.I * z * u ξ) ξ := fun ξ ↦
    ((Complex.ofRealCLM.hasDerivAt.const_mul (-Complex.I)).mul_const (z : ℂ)).cexp.congr_deriv
      (by simp [u]; ring)
  have hv : ∀ ξ : ℝ, HasDerivAt v (-2 * α * ξ * v ξ) ξ := fun ξ ↦
    ((Complex.ofRealCLM.hasDerivAt.pow 2).const_mul (-(α : ℂ))).cexp.congr_deriv (by simp [v]; ring)
  have huv : Integrable (u * v) :=
    (integrable_cexp_neg_I_mul_sub_sq hα z).congr (Eventually.of_forall fun ξ ↦ hexp ξ)
  have huv' : Integrable (u * fun ξ ↦ -2 * α * ξ * v ξ) :=
    ((integrable_mul_cexp_neg_mul_sq (by simpa using hα : 0 < ((α : ℂ)).re)).bdd_mul (c := 1)
      (by fun_prop : Continuous u).aestronglyMeasurable (Eventually.of_forall fun ξ ↦ by
        rw [Complex.norm_exp, show (-Complex.I * (ξ : ℂ) * (z : ℂ)).re = 0 by simp,
          Real.exp_zero])).const_mul (-2 * (α : ℂ)) |>.congr
      (Eventually.of_forall fun ξ ↦ by dsimp [u, v]; ring)
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable (fun ξ _ ↦ hu ξ) (fun ξ _ ↦ hv ξ) huv'
    ((huv.const_mul (-Complex.I * z)).congr
      (Eventually.of_forall fun ξ ↦ by dsimp [u, v]; ring)) huv
  have hlhs : (∫ ξ : ℝ, Complex.I * ξ * Complex.exp (-Complex.I * ξ * z - α * ξ ^ 2)) =
      (-Complex.I / (2 * α)) * ∫ ξ : ℝ, u ξ * (-2 * α * ξ * v ξ) := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by
      dsimp only; rw [hexp ξ]; field_simp [(by exact_mod_cast hα.ne' : (α : ℂ) ≠ 0)])
  have hrhs : (-Complex.I / (2 * α)) * (-∫ ξ : ℝ, (-Complex.I * z * u ξ) * v ξ) =
      (((z / (2 * α) : ℝ) : ℂ)) * ∫ ξ : ℝ, Complex.exp (-Complex.I * ξ * z - α * ξ ^ 2) := by
    rw [← integral_neg, ← integral_const_mul (-Complex.I / (2 * (α : ℂ))),
      ← integral_const_mul (((z / (2 * α) : ℝ) : ℂ))]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_); dsimp only; rw [hexp ξ]
    push_cast; linear_combination -((z : ℂ) / (2 * (α : ℂ))) * u ξ * v ξ * Complex.I_mul_I
  rw [hlhs, hibp, hrhs, integral_cexp_neg_I_mul_sub_sq hα z]; push_cast; ring

/-! ### Inverse-Gaussian Definite Integral -/

private lemma inv_gauss_integrable_and_integral {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(u - β / u) ^ 2)) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), Real.exp (-(u - β / u) ^ 2) = Real.sqrt Real.pi / 2 := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (-(u - β / u) ^ 2)
  let f₁ : ℝ → ℝ := fun u ↦ u - β / u; let f₂ : ℝ → ℝ := fun u ↦ β / u
  have hf₁' : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt f₁ (1 + β / u ^ 2) (Ioi 0) u := fun u hu ↦
    ((hasDerivAt_id u).sub ((hasDerivAt_inv (mem_Ioi.mp hu).ne').const_mul β)).hasDerivWithinAt
      |>.congr_deriv (by field_simp [(mem_Ioi.mp hu).ne']; ring)
  have hf₁_inj : InjOn f₁ (Ioi (0 : ℝ)) := fun u hu v hv huv ↦ by
    have h1 : (u - v) * (1 + β / (u * v)) = u - β / u - (v - β / v) := by
      field_simp [(mem_Ioi.mp hu).ne', (mem_Ioi.mp hv).ne']; ring
    rw [sub_eq_zero.mpr huv, mul_eq_zero] at h1; exact sub_eq_zero.mp (h1.resolve_right
      (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hβ.le
        (mul_pos (mem_Ioi.mp hu) (mem_Ioi.mp hv)).le)).ne')
  have hf₁_img : f₁ '' Ioi (0 : ℝ) = univ := eq_univ_iff_forall.mpr fun w ↦ by
    let s : ℝ := Real.sqrt (w ^ 2 + 4 * β); have hws : 0 < w + s := by
      have := (Real.sqrt_sq_eq_abs w).symm ▸ Real.sqrt_lt_sqrt (sq_nonneg w)
        (by linarith : w ^ 2 < w ^ 2 + 4 * β); linarith [neg_le_abs w]
    refine ⟨(w + s) / 2, half_pos hws, ?_⟩; change (w + s) / 2 - β / ((w + s) / 2) = w
    field_simp [hws.ne']; linear_combination Real.sq_sqrt (by positivity : 0 ≤ w ^ 2 + 4 * β)
  have hf₁_match : ∀ u ∈ Ioi (0 : ℝ), |1 + β / u ^ 2| • Real.exp (-f₁ u ^ 2) =
      (1 + β / u ^ 2) * g u := fun u _ ↦ by rw [smul_eq_mul, abs_of_nonneg (by positivity)]
  have h1_int : IntegrableOn (fun u : ℝ ↦ (1 + β / u ^ 2) * g u) (Ioi 0) :=
    integrableOn_Ioi_of_eq ((integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hf₁' hf₁_inj (fun w ↦ Real.exp (-w ^ 2))).mp (by
      rw [hf₁_img, integrableOn_univ]; simpa using integrable_exp_neg_mul_sq one_pos)) hf₁_match
  have h1_val : ∫ u in Ioi (0 : ℝ), (1 + β / u ^ 2) * g u = Real.sqrt Real.pi := by
    have h_eq := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf₁' hf₁_inj
      (fun w : ℝ ↦ Real.exp (-w ^ 2))
    rw [hf₁_img, setIntegral_univ, show (∫ w : ℝ, Real.exp (-w ^ 2)) = Real.sqrt Real.pi by
      simpa using integral_gaussian (1 : ℝ)] at h_eq
    exact (setIntegral_congr_fun measurableSet_Ioi hf₁_match).symm.trans h_eq.symm
  have hg_int : IntegrableOn g (Ioi (0 : ℝ)) := h1_int.mono' (ContinuousOn.aestronglyMeasurable
    (fun u hu ↦ (((continuousAt_id.sub (continuousAt_const.div continuousAt_id
      (mem_Ioi.mp hu).ne')).pow 2).neg.rexp).continuousWithinAt) measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      nlinarith [div_nonneg hβ.le (sq_nonneg u), Real.exp_pos (-(u - β / u) ^ 2)])
  have hf₂' : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt f₂ (-β / u ^ 2) (Ioi 0) u := fun u hu ↦
    ((hasDerivAt_inv (mem_Ioi.mp hu).ne').const_mul β).hasDerivWithinAt.congr_deriv
      (by field_simp [(mem_Ioi.mp hu).ne'])
  have hf₂_inj : InjOn f₂ (Ioi (0 : ℝ)) := fun u hu v hv huv ↦ by
    dsimp [f₂] at huv; field_simp [(mem_Ioi.mp hu).ne', (mem_Ioi.mp hv).ne'] at huv
    exact huv.symm
  have hf₂_img : f₂ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by ext v; exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸
    div_pos hβ (mem_Ioi.mp hu), fun hv ↦ ⟨β / v, div_pos hβ (mem_Ioi.mp hv), by
    dsimp [f₂]; field_simp [(mem_Ioi.mp hv).ne']⟩⟩
  have hf₂_match : ∀ u ∈ Ioi (0 : ℝ), |-β / u ^ 2| • g (f₂ u) = (β / u ^ 2) * g u := fun u hu ↦ by
    rw [smul_eq_mul, abs_div, abs_neg, abs_of_pos hβ, abs_of_nonneg (sq_nonneg u)]
    congr 1; dsimp [g, f₂]; congr 2; field_simp [(mem_Ioi.mp hu).ne', hβ.ne']; ring
  have h2_int : IntegrableOn (fun u : ℝ ↦ (β / u ^ 2) * g u) (Ioi 0) := integrableOn_Ioi_of_eq
    ((integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hf₂' hf₂_inj g).mp
      (by rw [hf₂_img]; exact hg_int)) hf₂_match
  have h2_val : ∫ u in Ioi (0 : ℝ), (β / u ^ 2) * g u = ∫ v in Ioi (0 : ℝ), g v :=
    (setIntegral_congr_fun measurableSet_Ioi hf₂_match).symm.trans
      ((integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf₂' hf₂_inj g).symm.trans
        (by rw [hf₂_img]))
  refine ⟨hg_int, ?_⟩
  have hsum : (∫ u in Ioi (0 : ℝ), g u) + (∫ u in Ioi (0 : ℝ), (β / u ^ 2) * g u) =
      ∫ u in Ioi (0 : ℝ), (1 + β / u ^ 2) * g u := (integral_add hg_int h2_int).symm.trans
      (setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring)
  rw [h2_val, h1_val] at hsum; linarith

/-- Integrability of $u \mapsto \mathrm{e}^{-u^2 - \beta^2 / u^2}$ on $(0, \infty)$. -/
lemma integrableOn_Ioi_exp_neg_sq_sub_div_sq {β : ℝ} (hβ : 0 ≤ β) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u ^ 2 - β ^ 2 / u ^ 2)) (Ioi 0) := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · exact integrableOn_Ioi_of_eq (integrable_exp_neg_mul_sq one_pos).integrableOn fun u _ ↦ by simp
  · exact integrableOn_Ioi_of_eq ((inv_gauss_integrable_and_integral hβ_pos).1.const_mul
      (Real.exp (-2 * β))) fun u hu ↦ by
        rw [← Real.exp_add]; congr 1; field_simp [(mem_Ioi.mp hu).ne']; ring

/-- Inverse-Gaussian definite integral on $(0, \infty)$ for $\beta \ge 0$. -/
theorem integral_Ioi_exp_neg_sq_sub_div_sq {β : ℝ} (hβ : 0 ≤ β) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2 - β ^ 2 / u ^ 2) =
      Real.sqrt Real.pi / 2 * Real.exp (-2 * β) := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · rw [setIntegral_congr_fun measurableSet_Ioi (fun u _ ↦ by simp : ∀ u ∈ Ioi (0 : ℝ),
      Real.exp (-u ^ 2 - (0 : ℝ) ^ 2 / u ^ 2) = Real.exp (-1 * u ^ 2)), integral_gaussian_Ioi 1]
    simp
  · have h_eq : (∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2 - β ^ 2 / u ^ 2)) =
        Real.exp (-2 * β) * ∫ u in Ioi (0 : ℝ), Real.exp (-(u - β / u) ^ 2) := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      rw [← Real.exp_add]; congr 1; field_simp [(mem_Ioi.mp hu).ne']; ring
    rw [h_eq, (inv_gauss_integrable_and_integral hβ_pos).2]; ring

/-! ### 1D Reaction–Diffusion Boundary Kernels and Laplace Transforms -/

/-- 1D reaction–diffusion single-layer heat kernel $K_1(a, b, c; t)$. -/
noncomputable def heatSingleLayerKernel (a b c t : ℝ) : ℝ :=
  (a / (2 * Real.sqrt (Real.pi * t))) * Real.exp (-b * t - c ^ 2 / (4 * a ^ 2 * t))

lemma heatSingleLayerKernel_def (a b c t : ℝ) : heatSingleLayerKernel a b c t =
    (a / (2 * Real.sqrt (Real.pi * t))) * Real.exp (-b * t - c ^ 2 / (4 * a ^ 2 * t)) := rfl

@[simp, grind =] lemma heatSingleLayerKernel_zero_left (b c t : ℝ) :
    heatSingleLayerKernel 0 b c t = 0 := by simp [heatSingleLayerKernel_def]

@[simp, grind =] lemma heatSingleLayerKernel_zero_third (a b t : ℝ) :
    heatSingleLayerKernel a b 0 t = (a / (2 * Real.sqrt (Real.pi * t))) * Real.exp (-b * t) := by
  simp [heatSingleLayerKernel_def]

@[simp, grind =] lemma heatSingleLayerKernel_of_nonpos (a b c : ℝ) {t : ℝ} (ht : t ≤ 0) :
    heatSingleLayerKernel a b c t = 0 := by
  simp [heatSingleLayerKernel_def,
    Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le ht)]

lemma heatSingleLayerKernel_zero_right (a b c : ℝ) :
    heatSingleLayerKernel a b c 0 = 0 := heatSingleLayerKernel_of_nonpos a b c le_rfl

/-- 1D reaction–diffusion double-layer heat kernel $K_2(a, b, c; t)$. -/
noncomputable def heatDoubleLayerKernel (a b c t : ℝ) : ℝ :=
  (c / (4 * a * Real.sqrt Real.pi * t ^ (3 / 2 : ℝ))) *
    Real.exp (-b * t - c ^ 2 / (4 * a ^ 2 * t))

lemma heatDoubleLayerKernel_def (a b c t : ℝ) : heatDoubleLayerKernel a b c t =
    (c / (4 * a * Real.sqrt Real.pi * t ^ (3 / 2 : ℝ))) *
      Real.exp (-b * t - c ^ 2 / (4 * a ^ 2 * t)) := rfl

@[simp, grind =] lemma heatDoubleLayerKernel_zero_left (b c t : ℝ) :
    heatDoubleLayerKernel 0 b c t = 0 := by simp [heatDoubleLayerKernel_def]

@[simp, grind =] lemma heatDoubleLayerKernel_zero_third (a b t : ℝ) :
    heatDoubleLayerKernel a b 0 t = 0 := by simp [heatDoubleLayerKernel_def]

@[simp, grind =] lemma heatDoubleLayerKernel_of_nonpos (a b c : ℝ) {t : ℝ} (ht : t ≤ 0) :
    heatDoubleLayerKernel a b c t = 0 := by
  have hrpow : t ^ (3 / 2 : ℝ) = 0 := by
    rcases eq_or_lt_of_le ht with rfl | ht_neg
    · exact Real.zero_rpow (by norm_num)
    · rw [Real.rpow_def_of_neg ht_neg, show (3 / 2 : ℝ) * Real.pi = Real.pi / 2 + Real.pi by ring,
        Real.cos_add_pi, Real.cos_pi_div_two, neg_zero, mul_zero]
  simp [heatDoubleLayerKernel_def, hrpow]

lemma heatDoubleLayerKernel_zero_right (a b c : ℝ) :
    heatDoubleLayerKernel a b c 0 = 0 := heatDoubleLayerKernel_of_nonpos a b c le_rfl

private lemma rpow_mul_sub_spec (k q : ℝ) (hk : 0 < k) (hq : q ≠ 0) :
    let f : ℝ → ℝ := fun t ↦ k * t ^ q; let f' : ℝ → ℝ := fun t ↦ k * q * t ^ (q - 1)
    (∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt f (f' t) (Ioi 0) t) ∧
      InjOn f (Ioi (0 : ℝ)) ∧ f '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
  intro f f'
  refine ⟨fun t ht ↦ ((Real.hasDerivAt_rpow_const (p := q)
    (Or.inl (mem_Ioi.mp ht).ne')).const_mul k).hasDerivWithinAt.congr_deriv (by ring),
    fun t₁ ht₁ t₂ ht₂ h ↦ ?_, ?_⟩
  · simpa only [Real.rpow_rpow_inv (mem_Ioi.mp ht₁).le hq,
      Real.rpow_rpow_inv (mem_Ioi.mp ht₂).le hq] using
      congrArg (fun x : ℝ ↦ x ^ q⁻¹) (mul_left_cancel₀ hk.ne' h)
  · ext u; exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ mul_pos hk (Real.rpow_pos_of_pos (mem_Ioi.mp ht) q),
      fun hu ↦ ⟨(u / k) ^ q⁻¹, Real.rpow_pos_of_pos (div_pos (mem_Ioi.mp hu) hk) _, by
        dsimp [f]; rw [Real.rpow_inv_rpow (div_pos (mem_Ioi.mp hu) hk).le hq,
          mul_div_cancel₀ _ hk.ne']⟩⟩

private lemma integrableOn_and_integral_rpow_sub (F : ℝ → ℝ) (k q C β : ℝ)
    (hk : 0 < k) (hq : q ≠ 0) (hβ : 0 ≤ β)
    (hF : ∀ t ∈ Ioi (0 : ℝ), F t = C * (|k * q * t ^ (q - 1)| •
      Real.exp (-(k * t ^ q) ^ 2 - β ^ 2 / (k * t ^ q) ^ 2))) : IntegrableOn F (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), F t = C * (Real.sqrt Real.pi / 2 * Real.exp (-2 * β)) := by
  obtain ⟨hf', hf_inj, hf_img⟩ := rpow_mul_sub_spec k q hk hq
  let g : ℝ → ℝ := fun u ↦ Real.exp (-u ^ 2 - β ^ 2 / u ^ 2)
  have hi : IntegrableOn g ((fun t ↦ k * t ^ q) '' Ioi (0 : ℝ)) := by
    rw [hf_img]; exact integrableOn_Ioi_exp_neg_sq_sub_div_sq hβ
  rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hf' hf_inj] at hi
  refine ⟨integrableOn_Ioi_of_eq (hi.const_mul C) fun t ht ↦ (hF t ht).symm, ?_⟩
  have h_eq := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf' hf_inj g
  rw [hf_img, integral_Ioi_exp_neg_sq_sub_div_sq hβ] at h_eq
  rw [setIntegral_congr_fun measurableSet_Ioi hF, integral_const_mul, ← h_eq]

private lemma singleLayer_spec_and_eq {a b c p : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hbp : 0 < b + p) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * heatSingleLayerKernel a b c t) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-p * t) * heatSingleLayerKernel a b c t =
        (a / (2 * Real.sqrt (b + p))) * Real.exp (-c * Real.sqrt (b + p) / a) := by
  let r : ℝ := b + p; let β : ℝ := c * Real.sqrt r / (2 * a); have hr_sq := Real.sq_sqrt hbp.le
  obtain ⟨hint, hval⟩ := integrableOn_and_integral_rpow_sub
    (fun t : ℝ ↦ Real.exp (-p * t) * heatSingleLayerKernel a b c t) (Real.sqrt r) (1 / 2 : ℝ)
    (a / Real.sqrt (Real.pi * r)) β (Real.sqrt_pos.mpr hbp) (by norm_num) (by positivity)
    fun t ht ↦ by
      have ht_pos : 0 < t := mem_Ioi.mp ht
      rw [smul_eq_mul, abs_of_nonneg (by positivity), heatSingleLayerKernel_def,
        ← mul_assoc (Real.exp (-p * t)), mul_right_comm (Real.exp (-p * t)), ← Real.exp_add,
        show -p * t + (-b * t - c ^ 2 / (4 * a ^ 2 * t)) =
          -(Real.sqrt r * t ^ (1 / 2 : ℝ)) ^ 2 - β ^ 2 / (Real.sqrt r * t ^ (1 / 2 : ℝ)) ^ 2 by
          dsimp [β, r]; rw [← Real.sqrt_eq_rpow, mul_pow, Real.sq_sqrt ht_pos.le]
          field_simp [hbp.ne', ha.ne', ht_pos.ne']; linear_combination (16 * a ^ 2 * t ^ 2) * hr_sq,
        ← mul_assoc, show (a / Real.sqrt (Real.pi * r)) *
          (Real.sqrt r * (1 / 2 : ℝ) * t ^ ((1 / 2 : ℝ) - 1)) = a / (2 * Real.sqrt (Real.pi * t)) by
          dsimp [r]; rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg ht_pos.le,
            ← Real.sqrt_eq_rpow, Real.sqrt_mul Real.pi_pos.le (b + p),
            Real.sqrt_mul Real.pi_pos.le t]
          field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hbp).ne',
            (Real.sqrt_pos.mpr ht_pos).ne'] ]; ring
  refine ⟨hint, hval.trans ?_⟩
  rw [← mul_assoc, show (a / Real.sqrt (Real.pi * r)) * (Real.sqrt Real.pi / 2) =
      a / (2 * Real.sqrt r) by
    rw [Real.sqrt_mul Real.pi_pos.le r]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne'],
    show -2 * β = -c * Real.sqrt r / a by dsimp [β]; field_simp [ha.ne'] ]

/-- Integrability of $t \mapsto \mathrm{e}^{-p t} K_1(a, b, c; t)$ on $(0, \infty)$. -/
lemma integrableOn_exp_neg_mul_heatSingleLayerKernel {a b c p : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (hbp : 0 < b + p) : IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) *
      heatSingleLayerKernel a b c t) (Ioi 0) := (singleLayer_spec_and_eq ha hc hbp).1

/-- Unilateral real Laplace transform of the 1D reaction–diffusion single-layer heat kernel. -/
theorem realLaplaceTransform_heatSingleLayerKernel {a b c p : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (hbp : 0 < b + p) : realLaplaceTransform (heatSingleLayerKernel a b c) p =
      (a / (2 * Real.sqrt (b + p))) * Real.exp (-c * Real.sqrt (b + p) / a) :=
  (singleLayer_spec_and_eq ha hc hbp).2

private lemma doubleLayer_spec_and_eq {a b c p : ℝ} (ha : 0 < a) (hc : 0 < c) (hbp : 0 ≤ b + p) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * heatDoubleLayerKernel a b c t) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-p * t) * heatDoubleLayerKernel a b c t =
        (1 / 2 : ℝ) * Real.exp (-c * Real.sqrt (b + p) / a) := by
  let r : ℝ := b + p; let β : ℝ := c * Real.sqrt r / (2 * a); have hr_sq := Real.sq_sqrt hbp
  obtain ⟨hint, hval⟩ := integrableOn_and_integral_rpow_sub
    (fun t : ℝ ↦ Real.exp (-p * t) * heatDoubleLayerKernel a b c t) (c / (2 * a)) (-(1 / 2 : ℝ))
    (Real.sqrt Real.pi)⁻¹ β (div_pos hc (by positivity)) (by norm_num) (by positivity)
    fun t ht ↦ by
      have ht_pos : 0 < t := mem_Ioi.mp ht
      have hneg : (c / (2 * a)) * -(1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ) - 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (by norm_num)) (Real.rpow_nonneg ht_pos.le _)
      rw [smul_eq_mul, abs_of_nonpos hneg, heatDoubleLayerKernel_def,
        ← mul_assoc (Real.exp (-p * t)), mul_right_comm (Real.exp (-p * t)), ← Real.exp_add,
        show -p * t + (-b * t - c ^ 2 / (4 * a ^ 2 * t)) =
          -((c / (2 * a)) * t ^ (-(1 / 2 : ℝ))) ^ 2 -
            β ^ 2 / ((c / (2 * a)) * t ^ (-(1 / 2 : ℝ))) ^ 2 by
          dsimp [β, r]; rw [Real.rpow_neg ht_pos.le, ← Real.sqrt_eq_rpow, mul_pow, inv_pow,
            Real.sq_sqrt ht_pos.le]
          field_simp [ha.ne', hc.ne', ht_pos.ne']; linear_combination (16 * a ^ 2 * t ^ 2) * hr_sq,
        ← mul_assoc, show (Real.sqrt Real.pi)⁻¹ *
          -((c / (2 * a)) * -(1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ) - 1)) =
          c / (4 * a * Real.sqrt Real.pi * t ^ (3 / 2 : ℝ)) by
          rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg ht_pos.le]; ring ]
      ring
  refine ⟨hint, hval.trans ?_⟩
  rw [← mul_assoc, show (Real.sqrt Real.pi)⁻¹ * (Real.sqrt Real.pi / 2) = (1 / 2 : ℝ) by
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne'],
    show -2 * β = -c * Real.sqrt r / a by dsimp [β]; field_simp [ha.ne'] ]

/-- Integrability of $t \mapsto \mathrm{e}^{-p t} K_2(a, b, c; t)$ on $(0, \infty)$. -/
lemma integrableOn_exp_neg_mul_heatDoubleLayerKernel {a b c p : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hbp : 0 ≤ b + p) : IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) *
      heatDoubleLayerKernel a b c t) (Ioi 0) := (doubleLayer_spec_and_eq ha hc hbp).1

/-- Unilateral real Laplace transform of the 1D reaction–diffusion double-layer heat kernel. -/
theorem realLaplaceTransform_heatDoubleLayerKernel {a b c p : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hbp : 0 ≤ b + p) : realLaplaceTransform (heatDoubleLayerKernel a b c) p =
      (1 / 2 : ℝ) * Real.exp (-c * Real.sqrt (b + p) / a) := (doubleLayer_spec_and_eq ha hc hbp).2

/-! ### Super-Polynomial Decay of Kernels and Transforms -/

private lemma inv_sqrt_pi_mul_eq_rpow {τ : ℝ} (hτ : 0 < τ) :
    (Real.sqrt (Real.pi * τ))⁻¹ = (Real.sqrt Real.pi)⁻¹ * τ ^ (-(1 / 2 : ℝ)) := by
  rw [Real.sqrt_mul Real.pi_pos.le τ, mul_inv, Real.sqrt_eq_rpow τ, ← Real.rpow_neg hτ.le]

/-- Super-polynomial decay of $p \mapsto \exp(-c\sqrt{b + p} / a)$ as $p \to +\infty$. -/
theorem isLittleO_exp_neg_sqrt_atTop {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (n : ℕ) :
    (fun p : ℝ ↦ Real.exp (-c * Real.sqrt (b + p) / a)) =o[atTop]
      (fun p : ℝ ↦ p ^ (-(n : ℤ))) := by
  rw [isLittleO_iff_tendsto' (eventually_atTop.mpr ⟨1, fun p hp h0 ↦
    absurd h0 (zpow_ne_zero _ (by linarith))⟩)]
  let k : ℝ := c / (a * Real.sqrt 2)
  refine squeeze_zero' (eventually_ge_atTop (1 : ℝ) |>.mono fun p hp ↦
    div_nonneg (Real.exp_pos _).le (zpow_nonneg (by linarith) _)) ?_
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * (n : ℝ)) k (by positivity)).comp
      Real.tendsto_sqrt_atTop)
  filter_upwards [eventually_ge_atTop (max 1 (2 * |b|))] with p hp
  have hp1 : 1 ≤ p := (le_max_left 1 (2 * |b|)).trans hp
  have hpb : 2 * |b| ≤ p := (le_max_right 1 (2 * |b|)).trans hp; have hp_pos : 0 < p := by linarith
  have hsqrt_le : Real.sqrt p / Real.sqrt 2 ≤ Real.sqrt (b + p) :=
    (Real.sqrt_div hp_pos.le 2).symm ▸ Real.sqrt_le_sqrt (by linarith [neg_le_abs b, abs_nonneg b])
  have hexp_le : Real.exp (-c * Real.sqrt (b + p) / a) ≤ Real.exp (-k * Real.sqrt p) := by
    refine Real.exp_le_exp.mpr ?_
    have hmul : k * Real.sqrt p ≤ c * Real.sqrt (b + p) / a := by
      rw [show k * Real.sqrt p = c * (Real.sqrt p / Real.sqrt 2) / a by dsimp [k]; ring]; gcongr
    rw [show -c * Real.sqrt (b + p) / a = -(c * Real.sqrt (b + p) / a) by ring,
      show -k * Real.sqrt p = -(k * Real.sqrt p) by ring, neg_le_neg_iff]; exact hmul
  rw [div_eq_mul_inv, show (p ^ (-(n : ℤ)))⁻¹ = (Real.sqrt p) ^ (2 * (n : ℝ)) by
    rw [zpow_neg, inv_inv, zpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul hp_pos.le,
      show (1 / 2 : ℝ) * (2 * (n : ℝ)) = (n : ℝ) by ring, Real.rpow_natCast], mul_comm]
  exact mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg (Real.sqrt_nonneg p) (2 * (n : ℝ)))

private lemma isLittleO_of_abs_le_rpow_mul_exp_neg_div_nhdsGT {f : ℝ → ℝ} (κ C s : ℝ)
    (hκ : 0 < κ) (hC : 0 ≤ C) (n : ℕ)
    (hf : ∀ t ∈ Ioo (0 : ℝ) 1, |f t| ≤ C * t ^ s * Real.exp (-κ / t)) :
    f =o[𝓝[>] 0] (fun t : ℝ ↦ t ^ n) := by
  have hg : (fun t : ℝ ↦ C * t ^ s * Real.exp (-κ / t)) =o[𝓝[>] 0] (fun t : ℝ ↦ t ^ n) := by
    rw [isLittleO_iff_tendsto' (eventually_nhdsWithin_of_forall fun t ht htn ↦
      absurd htn (pow_ne_zero n (mem_Ioi.mp ht).ne'))]
    have htend1 : Tendsto (fun t : ℝ ↦ t ^ (s - n) * Real.exp (-κ / t)) (𝓝[>] 0) (𝓝 0) :=
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-(s - n)) κ hκ).comp
        tendsto_inv_nhdsGT_zero).congr' (eventually_nhdsWithin_of_forall fun t ht ↦ by
          have ht_pos : 0 < t := mem_Ioi.mp ht; dsimp only [Function.comp_apply]
          rw [Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le, neg_neg, div_eq_mul_inv, neg_mul])
    refine (by convert htend1.const_mul C; exact (mul_zero C).symm :
      Tendsto (fun t : ℝ ↦ C * (t ^ (s - n) * Real.exp (-κ / t))) (𝓝[>] 0) (𝓝 0)).congr'
      (eventually_nhdsWithin_of_forall fun t ht ↦ by
        have ht_pos : 0 < t := mem_Ioi.mp ht; rw [sub_eq_add_neg, Real.rpow_add ht_pos,
          Real.rpow_neg ht_pos.le (n : ℝ), Real.rpow_natCast]; ring)
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) hg
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin] with t ht1 ht0
  have ht_pos : 0 < t := mem_Ioi.mp ht0
  rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (mul_nonneg hC
    (Real.rpow_nonneg ht_pos.le s)) (Real.exp_pos _).le)]
  exact hf t ⟨ht_pos, mem_Iio.mp ht1⟩

private lemma exp_neg_mul_sub_div_le {b κ t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Real.exp (-b * t - κ / t) ≤ Real.exp |b| * Real.exp (-κ / t) := by
  rw [show -b * t - κ / t = -b * t + -κ / t by ring, Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (by nlinarith [neg_le_abs b, abs_nonneg b])) (Real.exp_pos _).le

/-- Super-polynomial right-hand vanishing of `heatSingleLayerKernel a b c` at $t \to 0^+$. -/
theorem isLittleO_heatSingleLayerKernel_nhdsGT {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (n : ℕ) :
    heatSingleLayerKernel a b c =o[𝓝[>] 0] (fun t : ℝ ↦ t ^ n) := by
  refine isLittleO_of_abs_le_rpow_mul_exp_neg_div_nhdsGT (c ^ 2 / (4 * a ^ 2))
    (a / (2 * Real.sqrt Real.pi) * Real.exp |b|) (-(1 / 2 : ℝ))
    (by positivity) (by positivity) n fun t ht ↦ ?_
  have ht0 : 0 < t := ht.1
  rw [heatSingleLayerKernel_def, abs_of_nonneg (by positivity), show c ^ 2 / (4 * a ^ 2 * t) =
      (c ^ 2 / (4 * a ^ 2)) / t by ring, show a / (2 * Real.sqrt (Real.pi * t)) = (a / (2 *
      Real.sqrt Real.pi)) * t ^ (-(1 / 2 : ℝ)) by
    rw [div_eq_mul_inv, mul_inv, inv_sqrt_pi_mul_eq_rpow ht0]; ring ]
  exact (mul_le_mul_of_nonneg_left (exp_neg_mul_sub_div_le ht0 ht.2) (by positivity)).trans_eq
    (by ring)

/-- Super-polynomial right-hand vanishing of `heatDoubleLayerKernel a b c` at $t \to 0^+$. -/
theorem isLittleO_heatDoubleLayerKernel_nhdsGT {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (n : ℕ) :
    heatDoubleLayerKernel a b c =o[𝓝[>] 0] (fun t : ℝ ↦ t ^ n) := by
  refine isLittleO_of_abs_le_rpow_mul_exp_neg_div_nhdsGT (c ^ 2 / (4 * a ^ 2))
    (c / (4 * a * Real.sqrt Real.pi) * Real.exp |b|) (-(3 / 2 : ℝ))
    (by positivity) (by positivity) n fun t ht ↦ ?_
  have ht0 : 0 < t := ht.1
  rw [heatDoubleLayerKernel_def, abs_of_nonneg (by positivity), show c ^ 2 / (4 * a ^ 2 * t) =
      (c ^ 2 / (4 * a ^ 2)) / t by ring, show c / (4 * a * Real.sqrt Real.pi * t ^ (3 / 2 : ℝ)) =
      (c / (4 * a * Real.sqrt Real.pi)) * t ^ (-(3 / 2 : ℝ)) by rw [Real.rpow_neg ht0.le]; ring ]
  exact (mul_le_mul_of_nonneg_left (exp_neg_mul_sub_div_le ht0 ht.2) (by positivity)).trans_eq
    (by ring)

/-! ### Robin Resolvent and Dirichlet Flux Kernels -/

private lemma div_sqrt_pi_mul_eq {t : ℝ} (ht : 0 < t) :
    t / Real.sqrt (Real.pi * t) = Real.sqrt (t / Real.pi) := by
  rw [Real.sqrt_mul Real.pi_pos.le t, Real.sqrt_div ht.le]
  calc t / (Real.sqrt Real.pi * Real.sqrt t)
      = (Real.sqrt t * Real.sqrt t) / (Real.sqrt Real.pi * Real.sqrt t) := by
        rw [Real.mul_self_sqrt ht.le]
    _ = Real.sqrt t / Real.sqrt Real.pi := by field_simp [(Real.sqrt_pos.mpr ht).ne']

private lemma abs_le_of_mem_uIoc {s x : ℝ} (hs : s ∈ Ι (0 : ℝ) x) : |s| ≤ |x| := by
  have hs' := uIoc_subset_uIcc hs; rcases le_total 0 x with hx0 | hx0
  · rw [uIcc_of_le hx0] at hs'; rw [abs_of_nonneg hs'.1, abs_of_nonneg hx0]; exact hs'.2
  · rw [uIcc_of_ge hx0] at hs'; rw [abs_of_nonpos hs'.2, abs_of_nonpos hx0]; linarith [hs'.1]

private lemma abs_exp_sub_one_le {x M : ℝ} (hx : |x| ≤ M) :
    |Real.exp x - 1| ≤ Real.exp M * |x| := by
  rw [show Real.exp x - 1 = ∫ s in (0 : ℝ)..x, Real.exp s by rw [integral_exp, Real.exp_zero],
    ← Real.norm_eq_abs]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((le_abs_self s).trans ((abs_le_of_mem_uIoc hs).trans hx)))).trans_eq
    (by rw [sub_zero])

private lemma abs_exp_sub_one_sub_le {x M : ℝ} (hx : |x| ≤ M) :
    |Real.exp x - 1 - x| ≤ Real.exp M * x ^ 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ (Real.hasDerivAt_exp s).sub (hasDerivAt_id' s))
    ((Real.continuous_exp.sub continuous_const).intervalIntegrable 0 x)
  dsimp only [Pi.sub_apply] at h; have h0 : Real.exp 0 = 1 := Real.exp_zero
  rw [show Real.exp x - 1 - x = ∫ s in (0 : ℝ)..x, (Real.exp s - 1) by linarith]
  calc ‖∫ s in (0 : ℝ)..x, (Real.exp s - 1)‖
      ≤ Real.exp M * |x| * |x - 0| := intervalIntegral.norm_integral_le_of_norm_le_const
        (fun s hs ↦ (abs_exp_sub_one_le ((abs_le_of_mem_uIoc hs).trans hx)).trans
          (mul_le_mul_of_nonneg_left (abs_le_of_mem_uIoc hs) (Real.exp_pos _).le))
    _ = Real.exp M * x ^ 2 := by rw [sub_zero, mul_assoc, ← sq, sq_abs]

private lemma abs_exp_neg_mul_sub_one_le (b : ℝ) {T₀ t : ℝ} (ht : 0 < t) (ht_le : t ≤ T₀) :
    |Real.exp (-b * t) - 1| ≤ Real.exp (|b| * T₀) * (|b| * t) := by
  have hbt : |-b * t| ≤ |b| * T₀ := by
    rw [abs_mul, abs_neg, abs_of_pos ht]; exact mul_le_mul_of_nonneg_left ht_le (abs_nonneg b)
  simpa only [abs_mul, abs_neg, abs_of_pos ht] using abs_exp_sub_one_le hbt

private lemma abs_exp_neg_mul_sub_one_sub_le (b : ℝ) {T₀ t : ℝ} (ht : 0 < t) (ht_le : t ≤ T₀) :
    |Real.exp (-b * t) - 1 + b * t| ≤ Real.exp (|b| * T₀) * (b ^ 2 * t ^ 2) := by
  have hbt : |-b * t| ≤ |b| * T₀ := by
    rw [abs_mul, abs_neg, abs_of_pos ht]; exact mul_le_mul_of_nonneg_left ht_le (abs_nonneg b)
  have h := abs_exp_sub_one_sub_le hbt
  rw [neg_mul, sub_neg_eq_add, neg_sq, mul_pow, ← neg_mul] at h; exact h

private lemma abs_erf_sub_two_div_sqrt_pi_mul_le (x : ℝ) :
    |TauCeti.Real.erf x - (2 / Real.sqrt Real.pi) * x| ≤ (2 / Real.sqrt Real.pi) * |x| ^ 3 := by
  rw [TauCeti.Real.erf_def, show (2 / Real.sqrt Real.pi) * x = (2 / Real.sqrt Real.pi) *
      ∫ _ in (0 : ℝ)..x, (1 : ℝ) by simp [intervalIntegral.integral_const], ← mul_sub,
    ← intervalIntegral.integral_sub ((by fun_prop : Continuous fun t : ℝ ↦
      Real.exp (-t ^ 2)).intervalIntegrable 0 x) (continuous_const.intervalIntegrable 0 x),
    abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hbound : ∀ t ∈ Ι (0 : ℝ) x, ‖Real.exp (-t ^ 2) - 1‖ ≤ x ^ 2 := fun t ht ↦ by
    have ht_sq : t ^ 2 ≤ x ^ 2 := sq_le_sq.mpr (abs_le_of_mem_uIoc ht)
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x; rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [Real.add_one_le_exp (-t ^ 2)],
      by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg t))]⟩
  calc ‖∫ t in (0 : ℝ)..x, (Real.exp (-t ^ 2) - 1)‖
      ≤ x ^ 2 * |x - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = |x| ^ 3 := by rw [sub_zero, ← sq_abs]; ring

/-- Robin resolvent kernel $K_{\mathrm{Rob}}(\kappa; t)$. -/
noncomputable def robinResolventKernel (κ t : ℝ) : ℝ :=
  (Real.sqrt (Real.pi * t))⁻¹ + κ * Real.exp (κ ^ 2 * t) * TauCeti.Real.erfc (-κ * Real.sqrt t)

lemma robinResolventKernel_def (κ t : ℝ) : robinResolventKernel κ t = (Real.sqrt (Real.pi * t))⁻¹ +
    κ * Real.exp (κ ^ 2 * t) * TauCeti.Real.erfc (-κ * Real.sqrt t) := rfl

@[simp, grind =] lemma robinResolventKernel_zero_left (t : ℝ) :
    robinResolventKernel 0 t = (Real.sqrt (Real.pi * t))⁻¹ := by simp [robinResolventKernel_def]

@[simp, grind =] lemma robinResolventKernel_of_nonpos (κ : ℝ) {t : ℝ} (ht : t ≤ 0) :
    robinResolventKernel κ t = κ * Real.exp (κ ^ 2 * t) := by
  simp [robinResolventKernel_def, Real.sqrt_eq_zero_of_nonpos ht,
    Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le ht)]

lemma robinResolventKernel_zero_right (κ : ℝ) :
    robinResolventKernel κ 0 = κ := by simp

private lemma inv_two_mul_sqrt_pi_mul {t : ℝ} (ht : 0 < t) :
    (2 : ℝ) / (2 * Real.sqrt (Real.pi * t)) = (Real.sqrt (Real.pi * t))⁻¹ := by
  field_simp [(Real.sqrt_pos.mpr (mul_pos Real.pi_pos ht)).ne']

private lemma robin_integrand_eq {κ b p t : ℝ} (ht : 0 < t) : let μ : ℝ := b + p - κ ^ 2
    Real.exp (-p * t) * (Real.exp (-b * t) * robinResolventKernel κ t) = Real.exp (-p * t) *
      heatSingleLayerKernel 2 b 0 t + κ * (TauCeti.Real.erfc (-κ * Real.sqrt t) *
      Real.exp (-μ * t)) := by
  intro μ; have hexp2 : Real.exp (-p * t) * (Real.exp (-b * t) * Real.exp (κ ^ 2 * t)) =
      Real.exp (-μ * t) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [μ]; ring
  rw [heatSingleLayerKernel_zero_third, robinResolventKernel_def, inv_two_mul_sqrt_pi_mul ht]
  linear_combination κ * TauCeti.Real.erfc (-κ * Real.sqrt t) * hexp2

private lemma robin_ibp_integrand_eq {κ b p t : ℝ} (ht : 0 < t) : let μ : ℝ := b + p - κ ^ 2
    ((κ / Real.sqrt (Real.pi * t)) * Real.exp (-κ ^ 2 * t)) * (-μ⁻¹ * Real.exp (-μ * t)) =
      (-κ / μ) * (Real.exp (-p * t) * heatSingleLayerKernel 2 b 0 t) := by
  intro μ; rw [heatSingleLayerKernel_zero_third, inv_two_mul_sqrt_pi_mul ht]
  have hexp : Real.exp (-κ ^ 2 * t) * Real.exp (-μ * t) =
      Real.exp (-p * t) * Real.exp (-b * t) := by
    rw [← Real.exp_add, ← Real.exp_add]; dsimp [μ]; congr 1; ring
  linear_combination (-κ / μ) * (Real.sqrt (Real.pi * t))⁻¹ * hexp

private lemma integrableOn_erfc_mul_exp {κ μ : ℝ} (hμ : 0 < μ) : IntegrableOn
    (fun t : ℝ ↦ TauCeti.Real.erfc (-κ * Real.sqrt t) * Real.exp (-μ * t)) (Ioi 0) :=
  ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hμ) 0).const_mul 2).mono'
    (((TauCeti.Real.continuous_erfc.comp (continuous_const.mul Real.continuous_sqrt)).mul
      (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-μ * t))).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.Real.erfc_pos _),
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (TauCeti.Real.erfc_lt_two _).le (Real.exp_pos _).le)

/-- Integrability of $t \mapsto \mathrm{e}^{-(b + p) t} K_{\mathrm{Rob}}(\kappa; t)$ on
$(0, \infty)$. -/
lemma integrableOn_exp_neg_mul_robinResolventKernel {κ b p : ℝ} (hκ : κ ^ 2 < b + p) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * (Real.exp (-b * t) *
      robinResolventKernel κ t)) (Ioi 0) := integrableOn_Ioi_of_eq
    ((integrableOn_exp_neg_mul_heatSingleLayerKernel zero_lt_two le_rfl (lt_of_le_of_lt
      (sq_nonneg κ) hκ)).add ((integrableOn_erfc_mul_exp (sub_pos.mpr hκ)).const_mul κ))
    fun t ht ↦ (robin_integrand_eq (t := t) (mem_Ioi.mp ht)).symm

/-- Exact unilateral Laplace transform of the damped Robin resolvent kernel. -/
theorem realLaplaceTransform_exp_neg_mul_robinResolventKernel {κ b p : ℝ} (hκ : κ ^ 2 < b + p) :
    realLaplaceTransform (fun t ↦ Real.exp (-b * t) * robinResolventKernel κ t) p =
      (Real.sqrt (b + p) - κ)⁻¹ := by
  rw [realLaplaceTransform_def]; set r : ℝ := b + p; let μ : ℝ := r - κ ^ 2
  have hr : 0 < r := lt_of_le_of_lt (sq_nonneg κ) hκ; have hμ : 0 < μ := sub_pos.mpr hκ
  have h1_int := integrableOn_exp_neg_mul_heatSingleLayerKernel zero_lt_two le_rfl hr
  have h1_val : (∫ t in Ioi (0 : ℝ), Real.exp (-p * t) * heatSingleLayerKernel 2 b 0 t) =
      (Real.sqrt r)⁻¹ := by
    have h := realLaplaceTransform_heatSingleLayerKernel (a := 2) (b := b) (c := 0) (p := p)
      zero_lt_two le_rfl hr; rw [realLaplaceTransform_def] at h
    simpa [show (2 : ℝ) / (2 * Real.sqrt r) = (Real.sqrt r)⁻¹ by
      field_simp [(Real.sqrt_pos.mpr hr).ne'], r] using h
  let u : ℝ → ℝ := fun t ↦ TauCeti.Real.erfc (-κ * Real.sqrt t)
  let u' : ℝ → ℝ := fun t ↦ (κ / Real.sqrt (Real.pi * t)) * Real.exp (-κ ^ 2 * t)
  let v : ℝ → ℝ := fun t ↦ -μ⁻¹ * Real.exp (-μ * t); let v' : ℝ → ℝ := fun t ↦ Real.exp (-μ * t)
  have hu : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt u (u' t) t := fun t ht ↦ by
    have ht_pos : 0 < t := mem_Ioi.mp ht; refine ((TauCeti.Real.hasDerivAt_erfc
      (-κ * Real.sqrt t)).comp t ((Real.hasDerivAt_sqrt ht_pos.ne').const_mul (-κ))).congr_deriv
        ?_
    dsimp [u']; rw [mul_pow, neg_sq, Real.sq_sqrt ht_pos.le, Real.sqrt_mul Real.pi_pos.le t]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr ht_pos).ne']
  have hv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt v (v' t) t := fun t _ ↦ ((hasDerivAt_id' t).const_mul
    (-μ)).exp.const_mul (-μ⁻¹) |>.congr_deriv (by dsimp [v']; field_simp [hμ.ne'])
  have huv' : IntegrableOn (u * v') (Ioi 0) := integrableOn_erfc_mul_exp hμ
  have hu'v : IntegrableOn (u' * v) (Ioi 0) := integrableOn_Ioi_of_eq (h1_int.const_mul (-κ / μ))
    fun t ht ↦ (robin_ibp_integrand_eq (t := t) (mem_Ioi.mp ht)).symm
  have hzero : Tendsto (u * v) (𝓝[>] 0) (𝓝 (-μ⁻¹)) := (by simp [u, v]; norm_num :
    (u * v) 0 = -μ⁻¹) ▸ ((TauCeti.Real.continuous_erfc.comp (continuous_const.mul
    Real.continuous_sqrt)).mul (continuous_const.mul (by fun_prop : Continuous fun t : ℝ ↦
    Real.exp (-μ * t)))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hinfty : Tendsto (u * v) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun t ↦ norm_nonneg ((u * v) t)) (Eventually.of_forall fun t ↦ ?_)
      (by simpa using (Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg
        (neg_neg_of_pos hμ)).mpr tendsto_id)).const_mul (2 / μ)))
    dsimp [u, v]; rw [abs_mul, abs_mul, abs_neg, abs_inv, abs_of_pos hμ,
      abs_of_pos (TauCeti.Real.erfc_pos _), abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_right (TauCeti.Real.erfc_lt_two _).le (by positivity)).trans_eq
      (by rw [← mul_assoc, ← div_eq_mul_inv, neg_mul])
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v hzero hinfty
  have hu'v_val : (∫ t in Ioi (0 : ℝ), u' t * v t) = (-κ / μ) * (Real.sqrt r)⁻¹ := by
    rw [← h1_val, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ robin_ibp_integrand_eq (mem_Ioi.mp ht)
  have hkuv' : IntegrableOn (fun t ↦ κ * (u t * v' t)) (Ioi 0) := huv'.const_mul κ
  have hsplit : (∫ t in Ioi (0 : ℝ), Real.exp (-p * t) *
      (Real.exp (-b * t) * robinResolventKernel κ t)) = (∫ t in Ioi (0 : ℝ),
      Real.exp (-p * t) * heatSingleLayerKernel 2 b 0 t) + κ * ∫ t in Ioi (0 : ℝ), u t * v' t := by
    rw [← integral_const_mul, ← integral_add h1_int hkuv']
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ robin_integrand_eq (mem_Ioi.mp ht)
  rw [hsplit, h1_val, hibp, hu'v_val]
  have habs : |κ| < Real.sqrt r := (Real.sqrt_sq_eq_abs κ).symm ▸ Real.sqrt_lt_sqrt (sq_nonneg κ) hκ
  have hsub_ne : Real.sqrt r - κ ≠ 0 := by linarith [le_abs_self κ]
  have hadd_ne : Real.sqrt r + κ ≠ 0 := by linarith [neg_le_abs κ]
  rw [show μ = (Real.sqrt r - κ) * (Real.sqrt r + κ) by dsimp [μ]; nlinarith [Real.sq_sqrt hr.le] ]
  field_simp [(Real.sqrt_pos.mpr hr).ne', hsub_ne, hadd_ne]; ring

/-- Short-time $O(t)$ expansion bound on $(0, T]$ for the damped Robin resolvent kernel. -/
theorem abs_exp_neg_mul_robinResolventKernel_sub_le (κ b T : ℝ) :
    ∃ C ≥ 0, ∀ t ∈ Ioc (0 : ℝ) T, |Real.exp (-b * t) * robinResolventKernel κ t -
        ((Real.sqrt (Real.pi * t))⁻¹ + κ + (2 * κ ^ 2 - b) * Real.sqrt (t / Real.pi))| ≤
        C * t := by
  let T₀ : ℝ := max T 0; let μ : ℝ := κ ^ 2 - b
  let C : ℝ := Real.exp (|b| * T₀) * b ^ 2 * Real.sqrt (T₀ / Real.pi) +
    2 * |κ| * |μ| * Real.exp (|μ| * T₀) + 2 * κ ^ 4 * Real.sqrt T₀ / Real.sqrt Real.pi
  refine ⟨C, by positivity, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := ht.1; have ht_le : t ≤ T₀ := ht.2.trans (le_max_left T 0)
  have hsqrt_pit : 0 < Real.sqrt (Real.pi * t) := Real.sqrt_pos.mpr (mul_pos Real.pi_pos ht_pos)
  have ht_div : t * (Real.sqrt (Real.pi * t))⁻¹ = Real.sqrt (t / Real.pi) :=
    (div_eq_mul_inv t _).symm.trans (div_sqrt_pi_mul_eq ht_pos)
  have hdecomp : Real.exp (-b * t) * robinResolventKernel κ t - ((Real.sqrt (Real.pi * t))⁻¹ + κ +
      (2 * κ ^ 2 - b) * Real.sqrt (t / Real.pi)) = (Real.exp (-b * t) - 1 + b * t) *
      (Real.sqrt (Real.pi * t))⁻¹ + κ * (Real.exp (μ * t) - 1) * (1 + TauCeti.Real.erf
      (κ * Real.sqrt t)) + κ * (TauCeti.Real.erf (κ * Real.sqrt t) - (2 / Real.sqrt Real.pi) *
      (κ * Real.sqrt t)) := by
    rw [robinResolventKernel_def, show TauCeti.Real.erfc (-κ * Real.sqrt t) = 1 + TauCeti.Real.erf
      (κ * Real.sqrt t) by rw [TauCeti.Real.erfc_def, show -κ * Real.sqrt t = -(κ * Real.sqrt t)
      by ring, TauCeti.Real.erf_neg, sub_neg_eq_add], ← ht_div]
    linear_combination congrArg (fun x ↦ κ * (x - 1) * (1 + TauCeti.Real.erf (κ * Real.sqrt t)))
      (by rw [← Real.exp_add]; congr 1; dsimp [μ]; ring : Real.exp (-b * t) *
      Real.exp (κ ^ 2 * t) = Real.exp (μ * t)) - (by rw [ht_div, Real.sqrt_div ht_pos.le]; ring :
      2 * κ ^ 2 * (t * (Real.sqrt (Real.pi * t))⁻¹) = 2 * κ ^ 2 * Real.sqrt t / Real.sqrt Real.pi)
  have hterm1 : |(Real.exp (-b * t) - 1 + b * t) * (Real.sqrt (Real.pi * t))⁻¹| ≤
      (Real.exp (|b| * T₀) * b ^ 2 * Real.sqrt (T₀ / Real.pi)) * t := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hsqrt_pit)]; refine (mul_le_mul_of_nonneg_right
      (abs_exp_neg_mul_sub_one_sub_le b ht_pos ht_le) (inv_nonneg.mpr hsqrt_pit.le)).trans ?_
    rw [show Real.exp (|b| * T₀) * (b ^ 2 * t ^ 2) * (Real.sqrt (Real.pi * t))⁻¹ =
      Real.exp (|b| * T₀) * b ^ 2 * Real.sqrt (t / Real.pi) * t by rw [← ht_div]; ring ]; gcongr
  have hterm2 : |κ * (Real.exp (μ * t) - 1) * (1 + TauCeti.Real.erf (κ * Real.sqrt t))| ≤
      (2 * |κ| * |μ| * Real.exp (|μ| * T₀)) * t := by
    have herf2 : |1 + TauCeti.Real.erf (κ * Real.sqrt t)| ≤ 2 := (abs_add_le 1 _).trans (by
      rw [abs_one]; linarith [(TauCeti.Real.abs_erf_lt_one (κ * Real.sqrt t)).le])
    rw [abs_mul, abs_mul]; exact (mul_le_mul (mul_le_mul_of_nonneg_left (by
      simpa [neg_neg] using abs_exp_neg_mul_sub_one_le (-μ) ht_pos ht_le) (abs_nonneg κ)) herf2
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hterm3 : |κ * (TauCeti.Real.erf (κ * Real.sqrt t) - (2 / Real.sqrt Real.pi) *
      (κ * Real.sqrt t))| ≤ (2 * κ ^ 4 * Real.sqrt T₀ / Real.sqrt Real.pi) * t := by
    rw [abs_mul]
    have hcube : |κ * Real.sqrt t| ^ 3 = |κ| ^ 3 * Real.sqrt t * t := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg t), mul_pow,
        show (Real.sqrt t) ^ 3 = Real.sqrt t * Real.sqrt t ^ 2 by ring,
        Real.sq_sqrt ht_pos.le]; ring
    have hκ4 : |κ| * |κ| ^ 3 = κ ^ 4 := by nlinarith [sq_abs κ, sq_nonneg κ, sq_nonneg (κ ^ 2)]
    refine (mul_le_mul_of_nonneg_left (hcube ▸ abs_erf_sub_two_div_sqrt_pi_mul_le
      (κ * Real.sqrt t)) (abs_nonneg κ)).trans ?_
    rw [show |κ| * ((2 / Real.sqrt Real.pi) * (|κ| ^ 3 * Real.sqrt t * t)) =
        (2 * κ ^ 4 * Real.sqrt t / Real.sqrt Real.pi) * t by
      linear_combination (2 / Real.sqrt Real.pi * Real.sqrt t * t) * hκ4 ]
    gcongr
  rw [hdecomp]
  linarith [(abs_add_le ((Real.exp (-b * t) - 1 + b * t) * (Real.sqrt (Real.pi * t))⁻¹ +
      κ * (Real.exp (μ * t) - 1) * (1 + TauCeti.Real.erf (κ * Real.sqrt t)))
      (κ * (TauCeti.Real.erf (κ * Real.sqrt t) -
        (2 / Real.sqrt Real.pi) * (κ * Real.sqrt t)))).trans
    (add_le_add (abs_add_le _ _) (le_refl _)),
    show Real.exp (|b| * T₀) * b ^ 2 * Real.sqrt (T₀ / Real.pi) * t +
      2 * |κ| * |μ| * Real.exp (|μ| * T₀) * t +
      2 * κ ^ 4 * Real.sqrt T₀ / Real.sqrt Real.pi * t = C * t by dsimp [C]; ring]

/-- Asymptotic $O(t)$ right-hand expansion at $t \to 0^+$ for the damped Robin resolvent
kernel. -/
theorem isBigO_exp_neg_mul_robinResolventKernel_sub_nhdsGT (κ b : ℝ) : (fun t : ℝ ↦
    Real.exp (-b * t) * robinResolventKernel κ t - ((Real.sqrt (Real.pi * t))⁻¹ + κ +
      (2 * κ ^ 2 - b) * Real.sqrt (t / Real.pi))) =O[𝓝[>] 0] (fun t : ℝ ↦ t) := by
  obtain ⟨C, _, hC⟩ := abs_exp_neg_mul_robinResolventKernel_sub_le κ b 1
  refine IsBigO.of_bound C ?_
  filter_upwards [nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one), self_mem_nhdsWithin] with t ht1 ht0
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (mem_Ioi.mp ht0).le]
  exact hC t ⟨mem_Ioi.mp ht0, mem_Iic.mp ht1⟩

/-- Dirichlet boundary-flux kernel $K_{\mathrm{Dir}}(b; t)$. -/
noncomputable def dirichletFluxKernel (b t : ℝ) : ℝ :=
  (Real.sqrt (Real.pi * t))⁻¹ * Real.exp (-b * t) +
    b * ∫ τ in (0 : ℝ)..t, (Real.sqrt (Real.pi * τ))⁻¹ * Real.exp (-b * τ)

lemma dirichletFluxKernel_def (b t : ℝ) : dirichletFluxKernel b t = (Real.sqrt (Real.pi * t))⁻¹ *
    Real.exp (-b * t) + b * ∫ τ in (0 : ℝ)..t, (Real.sqrt (Real.pi * τ))⁻¹ * Real.exp (-b * τ) :=
  rfl

@[simp, grind =] lemma dirichletFluxKernel_zero_left (t : ℝ) :
    dirichletFluxKernel 0 t = (Real.sqrt (Real.pi * t))⁻¹ := by simp [dirichletFluxKernel_def]

@[simp, grind =] lemma dirichletFluxKernel_of_nonpos (b : ℝ) {t : ℝ} (ht : t ≤ 0) :
    dirichletFluxKernel b t = 0 := by
  have hint_zero : (∫ τ in (0 : ℝ)..t, (Real.sqrt (Real.pi * τ))⁻¹ * Real.exp (-b * τ)) = 0 := by
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht]
    exact neg_eq_zero.mpr (setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ by
      simp [Real.sqrt_eq_zero_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (mem_Ioc.mp hτ).2)])
  rw [dirichletFluxKernel_def, hint_zero,
    Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le ht)]; ring

lemma dirichletFluxKernel_zero_right (b : ℝ) :
    dirichletFluxKernel b 0 = 0 := dirichletFluxKernel_of_nonpos b le_rfl

private lemma intervalIntegrable_inv_sqrt_mul_exp (b t : ℝ) : IntervalIntegrable
    (fun τ : ℝ ↦ (Real.sqrt (Real.pi * τ))⁻¹ * Real.exp (-b * τ)) volume 0 t := by
  refine ((intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ))
    (by norm_num)).continuousOn_mul (by fun_prop : Continuous fun τ : ℝ ↦
      (Real.sqrt Real.pi)⁻¹ * Real.exp (-b * τ)).continuousOn).congr fun τ hτ ↦ ?_
  rcases le_total 0 t with ht | ht
  · rw [uIoc_of_le ht] at hτ; rw [inv_sqrt_pi_mul_eq_rpow (mem_Ioc.mp hτ).1]; ring
  · rw [uIoc_of_ge ht] at hτ; have hτ_le : τ ≤ 0 := (mem_Ioc.mp hτ).2
    have hrpow0 : τ ^ (-(1 / 2 : ℝ)) = 0 := by
      rcases eq_or_lt_of_le hτ_le with rfl | hτ_neg
      · exact Real.zero_rpow (by norm_num)
      · rw [Real.rpow_def_of_neg hτ_neg, show -(1 / 2 : ℝ) * Real.pi = -(Real.pi / 2) by ring,
          Real.cos_neg, Real.cos_pi_div_two, mul_zero]
    rw [Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hτ_le), hrpow0]
    ring

private lemma dirichlet_primitive_lintegral_and_integral {b p : ℝ} (hp : 0 < p) (hbp : 0 < b + p) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) *
      ∫ τ in (0 : ℝ)..t, (Real.sqrt (Real.pi * τ))⁻¹ * Real.exp (-b * τ)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-p * t) *
        ∫ τ in (0 : ℝ)..t, (Real.sqrt (Real.pi * τ))⁻¹ * Real.exp (-b * τ) =
        (p * Real.sqrt (b + p))⁻¹ := by
  let g : ℝ → ℝ := fun τ ↦ (Real.sqrt (Real.pi * τ))⁻¹ * Real.exp (-b * τ)
  let I : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, g τ
  have hg_nonneg : ∀ τ : ℝ, 0 ≤ g τ := fun τ ↦ by positivity
  have hI_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ I t := fun t ht ↦
    intervalIntegral.integral_nonneg ht fun τ _ ↦ hg_nonneg τ
  have hI_mono : MonotoneOn I (Ici 0) := fun t₁ _ t₂ _ h12 ↦ by
    linarith [intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_inv_sqrt_mul_exp b t₂) (intervalIntegrable_inv_sqrt_mul_exp b t₁),
      intervalIntegral.integral_nonneg (μ := volume) h12 fun τ _ ↦ hg_nonneg τ]
  have hI_meas : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-p * t) * I t)
      (volume.restrict (Ioi (0 : ℝ))) := by
    let J : ℝ → ℝ := fun t ↦ if 0 ≤ t then I t else 0
    have hJ_mono : Monotone J := fun t₁ t₂ h12 ↦ by
      dsimp [J]; split_ifs with h1 h2 h2
      exacts [hI_mono h1 h2 h12, absurd (h1.trans h12) h2, hI_nonneg t₂ h2, le_rfl]
    exact (((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-p * t)).measurable.mul
      hJ_mono.measurable).aestronglyMeasurable.restrict).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by simp [J, (mem_Ioi.mp ht).le])
  have hg_eq : ∀ τ ∈ Ioi (0 : ℝ), Real.exp (-p * τ) * heatSingleLayerKernel 2 b 0 τ =
      Real.exp (-p * τ) * g τ := fun τ hτ ↦ by
    rw [heatSingleLayerKernel_zero_third, inv_two_mul_sqrt_pi_mul (mem_Ioi.mp hτ)]
  have hg_int := integrableOn_Ioi_of_eq
    (integrableOn_exp_neg_mul_heatSingleLayerKernel zero_lt_two le_rfl hbp) hg_eq
  have hg_val : (∫ τ in Ioi (0 : ℝ), Real.exp (-p * τ) * g τ) = (Real.sqrt (b + p))⁻¹ := by
    have h := realLaplaceTransform_heatSingleLayerKernel (a := 2) (b := b) (c := 0) (p := p)
      zero_lt_two le_rfl hbp; rw [realLaplaceTransform_def,
      setIntegral_congr_fun measurableSet_Ioi hg_eq] at h
    simpa [show (2 : ℝ) / (2 * Real.sqrt (b + p)) = (Real.sqrt (b + p))⁻¹ by
      field_simp [(Real.sqrt_pos.mpr hbp).ne'] ] using h
  let F : ℝ × ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal
    (if x.2 ≤ x.1 then Real.exp (-p * x.1) * g x.2 else 0)
  have hF_meas : Measurable F := ENNReal.continuous_ofReal.measurable.comp ((((by fun_prop :
    Continuous fun t : ℝ ↦ Real.exp (-p * t)).measurable.comp measurable_fst).mul
    (((Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).measurable.inv.mul
    (by fun_prop : Continuous fun τ : ℝ ↦ Real.exp (-b * τ)).measurable).comp measurable_snd)).ite
    (isClosed_le continuous_snd continuous_fst).measurableSet measurable_const)
  have h1 : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-p * t) * I t)) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ τ in Ioi (0 : ℝ), F (t, τ) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := mem_Ioi.mp ht; have hind_int : IntegrableOn
        ((Iic t).indicator fun τ ↦ Real.exp (-p * t) * g τ) (Ioi 0) := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
        Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le).mp
        (intervalIntegrable_inv_sqrt_mul_exp b t)).const_mul (Real.exp (-p * t))
    rw [show Real.exp (-p * t) * I t = ∫ τ in Ioi (0 : ℝ), (Iic t).indicator
        (fun τ ↦ Real.exp (-p * t) * g τ) τ by
      dsimp [I]; rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
        ← intervalIntegral.integral_of_le ht_pos.le, intervalIntegral.integral_const_mul],
      ofReal_integral_eq_lintegral_ofReal hind_int (ae_restrict_of_forall_mem measurableSet_Ioi
        fun τ _ ↦ Set.indicator_nonneg (fun τ _ ↦ mul_nonneg (Real.exp_pos _).le
          (hg_nonneg τ)) τ)]
    exact setLIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by
      dsimp [F]; by_cases hτt : τ ≤ t <;> simp [hτt]
  have h2 : (∫⁻ τ in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), F (t, τ)) =
      ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (p⁻¹ * (Real.exp (-p * τ) * g τ)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
    rw [show (∫⁻ t in Ioi (0 : ℝ), F (t, τ)) =
        ∫⁻ t in Ioi τ, ENNReal.ofReal (g τ * Real.exp (-p * t)) by
      rw [show (∫⁻ t in Ioi (0 : ℝ), F (t, τ)) = ∫⁻ t in Ioi (0 : ℝ),
          (Ici τ).indicator (fun t ↦ ENNReal.ofReal (g τ * Real.exp (-p * t))) t from
        setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
          dsimp [F]; by_cases hτt : τ ≤ t <;> simp [hτt, mul_comm],
        lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
        inter_eq_left.mpr (Ici_subset_Ioi.mpr (mem_Ioi.mp hτ))]
      exact setLIntegral_congr Ioi_ae_eq_Ici.symm, ← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hp) τ).const_mul (g τ))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦
        mul_nonneg (hg_nonneg τ) (Real.exp_pos _).le), integral_const_mul,
      integral_exp_mul_Ioi (neg_neg_of_pos hp) τ]; congr 1; field_simp [hp.ne']
  have h_lint : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-p * t) * I t)) =
      ENNReal.ofReal ((p * Real.sqrt (b + p))⁻¹) := by
    rw [h1, lintegral_lintegral_swap hF_meas.aemeasurable, h2, ← ofReal_integral_eq_lintegral_ofReal
      (hg_int.const_mul p⁻¹) (ae_restrict_of_forall_mem measurableSet_Ioi fun τ _ ↦
        mul_nonneg (inv_nonneg.mpr hp.le) (mul_nonneg (Real.exp_pos _).le (hg_nonneg τ))),
      integral_const_mul, hg_val]; congr 1; ring
  have h_ae : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ Real.exp (-p * t) * I t :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      mul_nonneg (Real.exp_pos _).le (hI_nonneg t (mem_Ioi.mp ht).le)
  have hint_res : IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * I t) (Ioi 0) :=
    ⟨hI_meas, (hasFiniteIntegral_iff_ofReal h_ae).mpr (h_lint ▸ ENNReal.ofReal_lt_top)⟩
  exact ⟨hint_res, (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    mul_nonneg (Real.exp_pos _).le (hI_nonneg t (mem_Ioi.mp ht).le)) (by positivity)).mp
    ((ofReal_integral_eq_lintegral_ofReal hint_res h_ae).trans h_lint)⟩

private lemma dirichlet_integrand_eq {b p t : ℝ} (ht : 0 < t) : Real.exp (-p * t) *
    dirichletFluxKernel b t = Real.exp (-p * t) * heatSingleLayerKernel 2 b 0 t + b *
    (Real.exp (-p * t) * ∫ τ in (0 : ℝ)..t, (Real.sqrt (Real.pi * τ))⁻¹ * Real.exp (-b * τ)) := by
  rw [heatSingleLayerKernel_zero_third, dirichletFluxKernel_def, inv_two_mul_sqrt_pi_mul ht]; ring

/-- Integrability of $t \mapsto \mathrm{e}^{-p t} K_{\mathrm{Dir}}(b; t)$ on $(0, \infty)$. -/
lemma integrableOn_exp_neg_mul_dirichletFluxKernel {b p : ℝ} (hp : 0 < p) (hbp : 0 < b + p) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * dirichletFluxKernel b t) (Ioi 0) :=
  integrableOn_Ioi_of_eq ((integrableOn_exp_neg_mul_heatSingleLayerKernel zero_lt_two le_rfl
    hbp).add ((dirichlet_primitive_lintegral_and_integral hp hbp).1.const_mul b)) fun t ht ↦
    (dirichlet_integrand_eq (t := t) (mem_Ioi.mp ht)).symm

/-- Exact unilateral Laplace transform of the Dirichlet boundary-flux kernel. -/
theorem realLaplaceTransform_dirichletFluxKernel {b p : ℝ} (hp : 0 < p) (hbp : 0 < b + p) :
    realLaplaceTransform (dirichletFluxKernel b) p = Real.sqrt (b + p) / p := by
  rw [realLaplaceTransform_def]
  have h1_int := integrableOn_exp_neg_mul_heatSingleLayerKernel zero_lt_two le_rfl hbp
  have h1_val : (∫ t in Ioi (0 : ℝ), Real.exp (-p * t) * heatSingleLayerKernel 2 b 0 t) =
      (Real.sqrt (b + p))⁻¹ := by
    have h := realLaplaceTransform_heatSingleLayerKernel (a := 2) (b := b) (c := 0) (p := p)
      zero_lt_two le_rfl hbp; rw [realLaplaceTransform_def] at h
    simpa [show (2 : ℝ) / (2 * Real.sqrt (b + p)) = (Real.sqrt (b + p))⁻¹ by
      field_simp [(Real.sqrt_pos.mpr hbp).ne'] ] using h
  obtain ⟨h2_int, h2_val⟩ := dirichlet_primitive_lintegral_and_integral hp hbp
  have hsplit : (∫ t in Ioi (0 : ℝ), Real.exp (-p * t) * dirichletFluxKernel b t) = (∫ t in
      Ioi (0 : ℝ), Real.exp (-p * t) * heatSingleLayerKernel 2 b 0 t) + b * ∫ t in Ioi 0,
      Real.exp (-p * t) * ∫ τ in (0 : ℝ)..t, (Real.sqrt (Real.pi * τ))⁻¹ *
        Real.exp (-b * τ) := by
    rw [← integral_const_mul, ← integral_add h1_int (h2_int.const_mul b)]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ dirichlet_integrand_eq (mem_Ioi.mp ht)
  rw [hsplit, h1_val, h2_val]; field_simp [hp.ne', (Real.sqrt_pos.mpr hbp).ne']
  rw [Real.sq_sqrt hbp.le]; ring

/-- Short-time $O(t^{3/2})$ expansion bound on $(0, T]$ for the Dirichlet boundary-flux kernel. -/
theorem abs_dirichletFluxKernel_sub_le (b T : ℝ) : ∃ C ≥ 0, ∀ t ∈ Ioc (0 : ℝ) T,
      |dirichletFluxKernel b t - (b * t + 1) / Real.sqrt (Real.pi * t)| ≤ C * t ^ (3 / 2 : ℝ) := by
  let T₀ : ℝ := max T 0; let C : ℝ := 2 * b ^ 2 * Real.exp (|b| * T₀) / Real.sqrt Real.pi
  refine ⟨C, by positivity, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := ht.1; have ht_le : t ≤ T₀ := ht.2.trans (le_max_left T 0)
  have hsqrt_pit : 0 < Real.sqrt (Real.pi * t) := Real.sqrt_pos.mpr (mul_pos Real.pi_pos ht_pos)
  have h_one_val : (∫ τ in (0 : ℝ)..t, (Real.sqrt (Real.pi * τ))⁻¹) =
      2 * t / Real.sqrt (Real.pi * t) := by
    rw [show (∫ τ in (0 : ℝ)..t, (Real.sqrt (Real.pi * τ))⁻¹) =
        (Real.sqrt Real.pi)⁻¹ * ∫ τ in (0 : ℝ)..t, τ ^ (-(1 / 2 : ℝ)) by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le ht_pos.le] at hτ; rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
        exacts [by simp, inv_sqrt_pi_mul_eq_rpow hτ_pos],
      integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num), sub_zero,
      show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul Real.pi_pos.le t]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr ht_pos).ne']
    linear_combination Real.sq_sqrt ht_pos.le
  have hdecomp : dirichletFluxKernel b t - (b * t + 1) / Real.sqrt (Real.pi * t) =
      (Real.exp (-b * t) - 1 + b * t) / Real.sqrt (Real.pi * t) +
      b * ∫ τ in (0 : ℝ)..t, (Real.sqrt (Real.pi * τ))⁻¹ * (Real.exp (-b * τ) - 1) := by
    rw [dirichletFluxKernel_def,
      show (∫ τ in (0 : ℝ)..t, (Real.sqrt (Real.pi * τ))⁻¹ * (Real.exp (-b * τ) - 1)) =
        (∫ τ in (0 : ℝ)..t, (Real.sqrt (Real.pi * τ))⁻¹ * Real.exp (-b * τ)) -
          2 * t / Real.sqrt (Real.pi * t) by
        rw [← h_one_val, ← intervalIntegral.integral_sub (intervalIntegrable_inv_sqrt_mul_exp b t)
          (by simpa using intervalIntegrable_inv_sqrt_mul_exp 0 t)]
        exact intervalIntegral.integral_congr fun τ _ ↦ by ring ]
    ring
  have hpow32 : t / Real.sqrt (Real.pi * t) * t = t ^ (3 / 2 : ℝ) / Real.sqrt Real.pi := by
    rw [div_sqrt_pi_mul_eq ht_pos, Real.sqrt_div ht_pos.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by
      norm_num, Real.rpow_add ht_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]; ring
  have hterm1 : |(Real.exp (-b * t) - 1 + b * t) / Real.sqrt (Real.pi * t)| ≤
      (b ^ 2 * Real.exp (|b| * T₀) / Real.sqrt Real.pi) * t ^ (3 / 2 : ℝ) := by
    rw [abs_div, abs_of_pos hsqrt_pit]; exact (div_le_div_of_nonneg_right
      (abs_exp_neg_mul_sub_one_sub_le b ht_pos ht_le) hsqrt_pit.le).trans_eq
      (by linear_combination (b ^ 2 * Real.exp (|b| * T₀)) * hpow32)
  have hterm2 : |b * ∫ τ in (0 : ℝ)..t, (Real.sqrt (Real.pi * τ))⁻¹ * (Real.exp (-b * τ) - 1)| ≤
      (b ^ 2 * Real.exp (|b| * T₀) / Real.sqrt Real.pi) * t ^ (3 / 2 : ℝ) := by
    have hbound : ∀ τ ∈ Ι (0 : ℝ) t, ‖(Real.sqrt (Real.pi * τ))⁻¹ * (Real.exp (-b * τ) - 1)‖ ≤
          |b| * Real.exp (|b| * T₀) * (t / Real.sqrt (Real.pi * t)) := fun τ hτ ↦ by
      rw [uIoc_of_le ht_pos.le] at hτ; have hτ_pos : 0 < τ := hτ.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      refine (mul_le_mul_of_nonneg_left (abs_exp_neg_mul_sub_one_le b hτ_pos
        (hτ.2.trans ht_le)) (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans ?_
      rw [show (Real.sqrt (Real.pi * τ))⁻¹ * (Real.exp (|b| * T₀) * (|b| * τ)) = |b| *
        Real.exp (|b| * T₀) * (τ / Real.sqrt (Real.pi * τ)) by ring, div_sqrt_pi_mul_eq hτ_pos,
        div_sqrt_pi_mul_eq ht_pos]; exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hτ.2 Real.pi_pos.le)) (by positivity)
    have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos ht_pos] at hint_norm; rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hint_norm (abs_nonneg b)).trans_eq (by
      linear_combination Real.exp (|b| * T₀) * (t / Real.sqrt (Real.pi * t) * t) * (sq_abs b) +
        b ^ 2 * Real.exp (|b| * T₀) * hpow32)
  rw [hdecomp]
  linarith [abs_add_le ((Real.exp (-b * t) - 1 + b * t) / Real.sqrt (Real.pi * t))
    (b * ∫ τ in (0 : ℝ)..t, (Real.sqrt (Real.pi * τ))⁻¹ * (Real.exp (-b * τ) - 1)),
    show (b ^ 2 * Real.exp (|b| * T₀) / Real.sqrt Real.pi) * t ^ (3 / 2 : ℝ) + (b ^ 2 *
      Real.exp (|b| * T₀) / Real.sqrt Real.pi) * t ^ (3 / 2 : ℝ) = C * t ^ (3 / 2 : ℝ) by
      dsimp [C]; ring]

/-- Asymptotic $O(t^{3/2})$ right-hand expansion at $t \to 0^+$ for the Dirichlet boundary-flux
kernel. -/
theorem isBigO_dirichletFluxKernel_sub_nhdsGT (b : ℝ) : (fun t : ℝ ↦ dirichletFluxKernel b t -
    (b * t + 1) / Real.sqrt (Real.pi * t)) =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ (3 / 2 : ℝ)) := by
  obtain ⟨C, _, hC⟩ := abs_dirichletFluxKernel_sub_le b 1; refine IsBigO.of_bound C ?_
  filter_upwards [nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one), self_mem_nhdsWithin] with t ht1 ht0
  have ht_pos : 0 < t := mem_Ioi.mp ht0
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
  exact hC t ⟨ht_pos, mem_Iic.mp ht1⟩

end LaplaceTransform
