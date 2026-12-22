module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.MellinTransform

import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.MellinInversion

/-!
# Multiplicative Haar Integral and Bilinear Mellin Convolution

This module develops invariance of the multiplicative Haar integral
$\int_0^\infty h(t)\,\frac{dt}{t}$ on $(0, \infty)$, bilinear multiplicative Mellin convolution and
weighted multiplicative cross-correlation for Banach-space-valued functions, the logarithmic
pullback bridge to additive convolution on $\mathbb{R}$, weighted $L^1$ Young inequalities, and the
bilinear Mellin convolution and cross-correlation theorems.

## Main declarations

* **Multiplicative Haar invariance and logarithmic pullback on `(0, ∞)`**:
  `MeasureTheory.integral_Ioi_inv_smul_comp_mul_left`,
  `MeasureTheory.integral_Ioi_inv_smul_comp_mul_right`,
  `MeasureTheory.integral_Ioi_inv_smul_comp_inv`, `MeasureTheory.integral_Ioi_inv_smul_div`,
  `MeasureTheory.integrableOn_Ioi_inv_smul_comp_mul_left_iff`,
  `MeasureTheory.integrableOn_Ioi_inv_smul_comp_mul_right_iff`,
  `MeasureTheory.integrableOn_Ioi_inv_smul_comp_inv_iff`,
  `MeasureTheory.integrableOn_Ioi_inv_smul_div_iff`,
  `MeasureTheory.integral_Ioi_inv_smul_eq_integral_exp_neg`,
  `MeasureTheory.integrableOn_Ioi_inv_smul_iff_integrable_exp_neg`.
* **Bilinear multiplicative Mellin convolution and specializations**:
  `MeasureTheory.mellinConv`, `MeasureTheory.mellinSMulConv`, `MeasureTheory.mellinMulConv`,
  `MeasureTheory.mellinCorr`, together with evaluation, zero, negation, scalar-action, congruence,
  flip (`MeasureTheory.mellinConv_flip`, `MeasureTheory.mellinMulConv_comm`), dilation
  (`MeasureTheory.mellinConv_comp_mul_left`, `MeasureTheory.mellinConv_right_comp_mul_left`),
  inversion (`MeasureTheory.mellinConv_comp_inv`), power-twist
  (`MeasureTheory.cpow_smul_mellinConv`), and cross-correlation reduction
  (`MeasureTheory.mellinCorr_eq_mellinConv`) identities.
* **Logarithmic pullback bridge to additive convolution**:
  `MeasureTheory.mellinConv_exp_neg`, `MeasureTheory.exp_neg_mul_smul_mellinConv_exp_neg`.
* **Weighted $L^1$ Young inequality and Mellin convergence**:
  `MellinConvergent.mellinConv`, `MellinConvergent.mellinSMulConv`,
  `MellinConvergent.mellinMulConv`, `MellinConvergent.mellinCorr`,
  `MeasureTheory.integral_norm_cpow_smul_mellinConv_le`,
  `MeasureTheory.norm_mellin_mellinConv_le`,
  `MeasureTheory.integral_norm_cpow_smul_mellinSMulConv_le`,
  `MeasureTheory.integral_norm_cpow_smul_mellinMulConv_le`.
* **Bilinear Mellin convolution and cross-correlation theorems and concrete witnesses**:
  `MeasureTheory.hasMellin_mellinConv`, `MeasureTheory.mellin_mellinConv`,
  `MeasureTheory.hasMellin_mellinSMulConv`, `MeasureTheory.mellin_mellinSMulConv`,
  `MeasureTheory.hasMellin_mellinMulConv`, `MeasureTheory.mellin_mellinMulConv`,
  `MeasureTheory.hasMellin_mellinCorr`, `MeasureTheory.mellin_mellinCorr`,
  `MeasureTheory.mellinMulConv_indicator_Ioc_one_eq_neg_log`,
  `MeasureTheory.hasMellin_mellinMulConv_indicator_Ioc_one`,
  `MeasureTheory.hasMellin_mellinMulConv_indicator_Ioc_one_at_one`,
  `MeasureTheory.mellin_mellinMulConv_indicator_Ioc_one_ne_zero`,
  `MeasureTheory.mellinMulConv_one_indicator_Ioc_one_two`,
  `MeasureTheory.not_mellinConvergent_mellinMulConv_one_indicator_Ioc`.

## References

* Duc Trong Dang, Van Ha Hoang, Phuc Hung Thai, *Nonparametric density estimation for stationary
  processes under multiplicative measurement errors*, arXiv:2403.13410 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open Set Filter Complex
open scoped Convolution FourierTransform

namespace MeasureTheory

/-! ### Multiplicative Haar invariance and logarithmic pullback on `(0, ∞)` -/

section HaarInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left dilation invariance of the multiplicative Haar integral $\int_0^\infty h(t)\,\frac{dt}{t}$
for `0 < a`. -/
theorem integral_Ioi_inv_smul_comp_mul_left {a : ℝ} (ha : 0 < a) (h : ℝ → E) :
    (∫ t : ℝ in Ioi 0, t⁻¹ • h (a * t)) = ∫ t : ℝ in Ioi 0, t⁻¹ • h t := by
  have hcongr : EqOn (fun t : ℝ ↦ t⁻¹ • h (a * t))
      (fun t : ℝ ↦ a • ((fun u : ℝ ↦ u⁻¹ • h u) (a * t))) (Ioi 0) := fun t _ ↦ by
    change t⁻¹ • h (a * t) = a • ((a * t)⁻¹ • h (a * t))
    rw [smul_smul, mul_inv, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_smul,
    integral_comp_mul_left_Ioi' (fun u : ℝ ↦ u⁻¹ • h u) 0 ha, mul_zero]

/-- Right dilation invariance of the multiplicative Haar integral $\int_0^\infty h(t)\,\frac{dt}{t}$
for `0 < a`. -/
theorem integral_Ioi_inv_smul_comp_mul_right {a : ℝ} (ha : 0 < a) (h : ℝ → E) :
    (∫ t : ℝ in Ioi 0, t⁻¹ • h (t * a)) = ∫ t : ℝ in Ioi 0, t⁻¹ • h t := by
  simpa only [mul_comm _ a] using integral_Ioi_inv_smul_comp_mul_left ha h

/-- Inversion invariance $t \mapsto t^{-1}$ of the multiplicative Haar integral
$\int_0^\infty h(t)\,\frac{dt}{t}$. -/
theorem integral_Ioi_inv_smul_comp_inv (h : ℝ → E) :
    (∫ t : ℝ in Ioi 0, t⁻¹ • h t⁻¹) = ∫ t : ℝ in Ioi 0, t⁻¹ • h t := by
  rw [← integral_comp_rpow_Ioi (fun u : ℝ ↦ u⁻¹ • h u) (p := -1) (by norm_num)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := ht
  change t⁻¹ • h t⁻¹ = (|-1| * t ^ ((-1 : ℝ) - 1)) • ((t ^ (-1 : ℝ))⁻¹ • h (t ^ (-1 : ℝ)))
  rw [Real.rpow_neg_one, inv_inv, abs_neg, abs_one, one_mul, smul_smul]
  congr 1
  rw [show (-1 : ℝ) - 1 = -2 by norm_num, ← Real.rpow_add_one ht0.ne',
    show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]

/-- Quotient reflection invariance $t \mapsto x / t$ of the multiplicative Haar integral on `(0, ∞)`
for `0 < x`. -/
theorem integral_Ioi_inv_smul_div {x : ℝ} (hx : 0 < x) (h : ℝ → E) :
    (∫ t : ℝ in Ioi 0, t⁻¹ • h (x / t)) = ∫ t : ℝ in Ioi 0, t⁻¹ • h t := by
  simp_rw [div_eq_mul_inv]
  rw [integral_Ioi_inv_smul_comp_inv (fun u : ℝ ↦ h (x * u)),
    integral_Ioi_inv_smul_comp_mul_left hx h]

/-- Left dilation invariance of integrability against $dt / t$ on `(0, ∞)` for `0 < a`. -/
theorem integrableOn_Ioi_inv_smul_comp_mul_left_iff {a : ℝ} (ha : 0 < a) (h : ℝ → E) :
    IntegrableOn (fun t : ℝ ↦ t⁻¹ • h (a * t)) (Ioi 0) ↔
      IntegrableOn (fun t : ℝ ↦ t⁻¹ • h t) (Ioi 0) := by
  have hcongr : EqOn (fun t : ℝ ↦ t⁻¹ • h (a * t))
      (a • fun t : ℝ ↦ (fun u : ℝ ↦ u⁻¹ • h u) (a * t)) (Ioi 0) := fun t _ ↦ by
    change t⁻¹ • h (a * t) = a • ((a * t)⁻¹ • h (a * t))
    rw [smul_smul, mul_inv, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  rw [integrableOn_congr_fun hcongr measurableSet_Ioi, IntegrableOn, integrable_smul_iff ha.ne',
    ← IntegrableOn, integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ u⁻¹ • h u) 0 ha, mul_zero]

/-- Right dilation invariance of integrability against $dt / t$ on `(0, ∞)` for `0 < a`. -/
theorem integrableOn_Ioi_inv_smul_comp_mul_right_iff {a : ℝ} (ha : 0 < a) (h : ℝ → E) :
    IntegrableOn (fun t : ℝ ↦ t⁻¹ • h (t * a)) (Ioi 0) ↔
      IntegrableOn (fun t : ℝ ↦ t⁻¹ • h t) (Ioi 0) := by
  simpa only [mul_comm _ a] using integrableOn_Ioi_inv_smul_comp_mul_left_iff ha h

/-- Inversion invariance $t \mapsto t^{-1}$ of integrability against $dt / t$ on `(0, ∞)`. -/
theorem integrableOn_Ioi_inv_smul_comp_inv_iff (h : ℝ → E) :
    IntegrableOn (fun t : ℝ ↦ t⁻¹ • h t⁻¹) (Ioi 0) ↔
      IntegrableOn (fun t : ℝ ↦ t⁻¹ • h t) (Ioi 0) := by
  rw [← integrableOn_Ioi_comp_rpow_iff' (fun u : ℝ ↦ u⁻¹ • h u) (p := -1) (by norm_num)]
  refine integrableOn_congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  have ht0 : 0 < t := ht
  change t⁻¹ • h t⁻¹ = t ^ ((-1 : ℝ) - 1) • ((t ^ (-1 : ℝ))⁻¹ • h (t ^ (-1 : ℝ)))
  rw [Real.rpow_neg_one, inv_inv, smul_smul]
  congr 1
  rw [show (-1 : ℝ) - 1 = -2 by norm_num, ← Real.rpow_add_one ht0.ne',
    show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]

/-- Quotient reflection invariance $t \mapsto x / t$ of integrability against $dt / t$ on `(0, ∞)`
for `0 < x`. -/
theorem integrableOn_Ioi_inv_smul_div_iff {x : ℝ} (hx : 0 < x) (h : ℝ → E) :
    IntegrableOn (fun t : ℝ ↦ t⁻¹ • h (x / t)) (Ioi 0) ↔
      IntegrableOn (fun t : ℝ ↦ t⁻¹ • h t) (Ioi 0) := by
  simp_rw [div_eq_mul_inv]
  rw [integrableOn_Ioi_inv_smul_comp_inv_iff (fun u : ℝ ↦ h (x * u)),
    integrableOn_Ioi_inv_smul_comp_mul_left_iff hx h]

/-- Logarithmic change of variables $t = e^{-u}$ transforming the multiplicative Haar integral on
`(0, ∞)` into the Lebesgue integral over `ℝ`. -/
theorem integral_Ioi_inv_smul_eq_integral_exp_neg (h : ℝ → E) :
    (∫ t : ℝ in Ioi 0, t⁻¹ • h t) = ∫ u : ℝ, h (Real.exp (-u)) := by
  rw [← integral_comp_exp (fun t : ℝ ↦ t⁻¹ • h t)]
  simp_rw [smul_smul, mul_inv_cancel₀ (Real.exp_ne_zero _), one_smul]
  exact (integral_neg_eq_self (fun u : ℝ ↦ h (Real.exp u)) volume).symm

/-- Logarithmic change of variables $t = e^{-u}$ identifying integrability against $dt / t$ on
`(0, ∞)` with Lebesgue integrability over `ℝ`. -/
theorem integrableOn_Ioi_inv_smul_iff_integrable_exp_neg (h : ℝ → E) :
    IntegrableOn (fun t : ℝ ↦ t⁻¹ • h t) (Ioi 0) ↔ Integrable (fun u : ℝ ↦ h (Real.exp (-u))) := by
  rw [← integrable_comp_exp (fun t : ℝ ↦ t⁻¹ • h t)]
  simp_rw [smul_smul, mul_inv_cancel₀ (Real.exp_ne_zero _), one_smul]
  exact ((Measure.measurePreserving_neg volume).integrable_comp_emb
    (Homeomorph.neg ℝ).measurableEmbedding).symm

end HaarInvariance

/-! ### Bilinear multiplicative Mellin convolution -/

section BilinearMellinConv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {F₁ F₂ F₃ : Type*}
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [NormedSpace 𝕜 F₃]

/-- Bilinear multiplicative Mellin convolution of `f : ℝ → F₁` and `g : ℝ → F₂` with respect to a
continuous bilinear map `B : F₁ →L[𝕜] F₂ →L[𝕜] F₃`, defined by
`(mellinConv B f g) x = ∫ t in (0, ∞), t⁻¹ • B (f (x / t)) (g t)`. -/
noncomputable def mellinConv (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃) (f : ℝ → F₁) (g : ℝ → F₂) (x : ℝ) : F₃ :=
  ∫ t : ℝ in Ioi 0, t⁻¹ • B (f (x / t)) (g t)

/-- Integral formula for `mellinConv`. -/
theorem mellinConv_def (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃) (f : ℝ → F₁) (g : ℝ → F₂) (x : ℝ) :
    mellinConv B f g x = ∫ t : ℝ in Ioi 0, t⁻¹ • B (f (x / t)) (g t) := by rfl

/-- Bilinear Mellin convolution vanishes when the left factor is `0`. -/
@[simp, grind =]
theorem mellinConv_zero_left (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃) (g : ℝ → F₂) (x : ℝ) :
    mellinConv B 0 g x = 0 := by simp [mellinConv]

/-- Bilinear Mellin convolution vanishes when the right factor is `0`. -/
@[simp, grind =]
theorem mellinConv_zero_right (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃) (f : ℝ → F₁) (x : ℝ) :
    mellinConv B f 0 x = 0 := by simp [mellinConv]

/-- Bilinear Mellin convolution vanishes when the pairing `B` is the zero bilinear map. -/
@[simp, grind =]
theorem mellinConv_zero_bilin (f : ℝ → F₁) (g : ℝ → F₂) (x : ℝ) :
    mellinConv (0 : F₁ →L[𝕜] F₂ →L[𝕜] F₃) f g x = 0 := by simp [mellinConv]

/-- Negating the left factor negates `mellinConv`. -/
@[simp, grind =]
theorem mellinConv_neg_left (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃) (f : ℝ → F₁) (g : ℝ → F₂) (x : ℝ) :
    mellinConv B (-f) g x = -mellinConv B f g x := by simp [mellinConv, integral_neg]

/-- Negating the right factor negates `mellinConv`. -/
@[simp, grind =]
theorem mellinConv_neg_right (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃) (f : ℝ → F₁) (g : ℝ → F₂) (x : ℝ) :
    mellinConv B f (-g) x = -mellinConv B f g x := by simp [mellinConv, integral_neg]

/-- Compatibility of `mellinConv` with scalar multiplication in the left argument. -/
theorem mellinConv_smul_left [SMulCommClass ℝ 𝕜 F₃] (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃) (c : 𝕜)
    (f : ℝ → F₁) (g : ℝ → F₂) (x : ℝ) :
    mellinConv B (c • f) g x = c • mellinConv B f g x := by
  simp only [mellinConv, Pi.smul_apply, B.map_smul₂, smul_comm _ c, integral_smul]

/-- Compatibility of `mellinConv` with scalar multiplication in the right argument. -/
theorem mellinConv_smul_right [SMulCommClass ℝ 𝕜 F₃] (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃) (c : 𝕜)
    (f : ℝ → F₁) (g : ℝ → F₂) (x : ℝ) :
    mellinConv B f (c • g) x = c • mellinConv B f g x := by
  simp only [mellinConv, Pi.smul_apply, (B _).map_smul, smul_comm _ c, integral_smul]

/-- For `0 < x`, `mellinConv B f g x` depends only on the values of `f` and `g` on `(0, ∞)`. -/
theorem mellinConv_congr_Ioi (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃) {f₁ f₂ : ℝ → F₁} {g₁ g₂ : ℝ → F₂}
    (hf : EqOn f₁ f₂ (Ioi 0)) (hg : EqOn g₁ g₂ (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    mellinConv B f₁ g₁ x = mellinConv B f₂ g₂ x := by
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  change t⁻¹ • B (f₁ (x / t)) (g₁ t) = t⁻¹ • B (f₂ (x / t)) (g₂ t)
  rw [hf (div_pos hx ht), hg ht]

/-- Commutativity of bilinear Mellin convolution up to flipping the bilinear map for `0 < x`. -/
theorem mellinConv_flip (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃) (f : ℝ → F₁) (g : ℝ → F₂)
    {x : ℝ} (hx : 0 < x) :
    mellinConv B.flip g f x = mellinConv B f g x := by
  rw [mellinConv, mellinConv,
    ← integral_Ioi_inv_smul_div hx (fun t : ℝ ↦ B.flip (g (x / t)) (f t))]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  change t⁻¹ • B.flip (g (x / (x / t))) (f (x / t)) = t⁻¹ • B (f (x / t)) (g t)
  rw [div_div_cancel₀ hx.ne', ContinuousLinearMap.flip_apply]

/-- Symmetric integral representation of `mellinConv` for `0 < x`. -/
theorem mellinConv_eq_swap (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃) (f : ℝ → F₁) (g : ℝ → F₂)
    {x : ℝ} (hx : 0 < x) :
    mellinConv B f g x = ∫ t : ℝ in Ioi 0, t⁻¹ • B (f t) (g (x / t)) := by
  rw [← mellinConv_flip B f g hx, mellinConv_def]
  rfl

/-- Dilation equivariance of `mellinConv` in the left factor: dilating `f` by `a` evaluates the
Mellin convolution at `a * x` for all `a, x : ℝ`. -/
theorem mellinConv_comp_mul_left (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃) (f : ℝ → F₁) (g : ℝ → F₂) (a x : ℝ) :
    mellinConv B (fun t ↦ f (a * t)) g x = mellinConv B f g (a * x) := by
  simp only [mellinConv, mul_div_assoc']

/-- Dilation equivariance of `mellinConv` in the right factor: for `0 < a` and every `x : ℝ`,
dilating `g` by `a` evaluates the Mellin convolution at `a * x`. -/
theorem mellinConv_right_comp_mul_left (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃) (f : ℝ → F₁) (g : ℝ → F₂)
    {a : ℝ} (ha : 0 < a) (x : ℝ) :
    mellinConv B f (fun t ↦ g (a * t)) x = mellinConv B f g (a * x) := by
  rw [mellinConv, mellinConv,
    ← integral_Ioi_inv_smul_comp_mul_left ha (fun u : ℝ ↦ B (f (a * x / u)) (g u))]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  change t⁻¹ • B (f (x / t)) (g (a * t)) = t⁻¹ • B (f (a * x / (a * t))) (g (a * t))
  rw [mul_div_mul_left x t ha.ne']

/-- Inversion equivariance of `mellinConv`: inverting both input arguments evaluates the Mellin
convolution at `x⁻¹`. -/
theorem mellinConv_comp_inv (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃) (f : ℝ → F₁) (g : ℝ → F₂) (x : ℝ) :
    mellinConv B (fun t ↦ f t⁻¹) (fun t ↦ g t⁻¹) x⁻¹ = mellinConv B f g x := by
  rw [mellinConv, mellinConv,
    ← integral_Ioi_inv_smul_comp_inv (fun u : ℝ ↦ B (f (x / u)) (g u))]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  change t⁻¹ • B (f (x⁻¹ / t)⁻¹) (g t⁻¹) = t⁻¹ • B (f (x / t⁻¹)) (g t⁻¹)
  rw [div_eq_mul_inv x⁻¹, mul_inv_rev, inv_inv, inv_inv, div_inv_eq_mul, mul_comm]

/-- Unweighted logarithmic pullback of `mellinConv`: under $x = e^{-u}$, multiplicative Mellin
convolution pulls back to additive Lebesgue convolution on `ℝ`. -/
theorem mellinConv_exp_neg (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃) (f : ℝ → F₁) (g : ℝ → F₂) (u : ℝ) :
    mellinConv B f g (Real.exp (-u)) =
      ((fun v : ℝ ↦ f (Real.exp (-v))) ⋆[B, volume] (fun v : ℝ ↦ g (Real.exp (-v)))) u := by
  rw [mellinConv, integral_Ioi_inv_smul_eq_integral_exp_neg, convolution_eq_swap]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  have hexp : Real.exp (-u) / Real.exp (-v) = Real.exp (-(u - v)) := by
    rw [← Real.exp_sub]; congr 1; ring
  dsimp only
  rw [hexp]

end BilinearMellinConv

/-! ### Complex power twists, scalar/algebra specializations, and cross-correlation -/

section ComplexMellinConv

variable {F₁ F₂ F₃ : Type*}
  [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℂ F₃]

/-- Power-twist distributivity over `mellinConv` for `0 < x`: multiplying both factors by
`t ↦ (t : ℂ) ^ a` scales the Mellin convolution at `x` by `(x : ℂ) ^ a`. -/
theorem cpow_smul_mellinConv (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) (a : ℂ) (f : ℝ → F₁) (g : ℝ → F₂)
    {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ a • mellinConv B f g x =
      mellinConv B (fun t ↦ (t : ℂ) ^ a • f t) (fun t ↦ (t : ℂ) ^ a • g t) x := by
  simp only [mellinConv, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := ht
  change (x : ℂ) ^ a • (t⁻¹ • B (f (x / t)) (g t)) =
    t⁻¹ • B (((x / t : ℝ) : ℂ) ^ a • f (x / t)) ((t : ℂ) ^ a • g t)
  rw [B.map_smul₂, (B _).map_smul, ← mul_smul,
    ← Complex.ofReal_mul_cpow (div_nonneg hx.le ht0.le), ← ofReal_mul,
    div_mul_cancel₀ x ht0.ne', smul_comm]

/-- Weighted logarithmic pullback bridge: under $x = e^{-u}$ with weight $e^{-\sigma u}$,
multiplicative Mellin convolution becomes additive convolution on `ℝ`. -/
theorem exp_neg_mul_smul_mellinConv_exp_neg (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃)
    (f : ℝ → F₁) (g : ℝ → F₂) (σ u : ℝ) :
    Real.exp (-σ * u) • mellinConv B f g (Real.exp (-u)) =
      ((fun v : ℝ ↦ Real.exp (-σ * v) • f (Real.exp (-v))) ⋆[B, volume]
        (fun v : ℝ ↦ Real.exp (-σ * v) • g (Real.exp (-v)))) u := by
  rw [mellinConv, integral_Ioi_inv_smul_eq_integral_exp_neg, ← integral_smul, convolution_eq_swap]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  have hexp1 : Real.exp (-σ * v) * Real.exp (-σ * (u - v)) = Real.exp (-σ * u) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp (-u) / Real.exp (-v) = Real.exp (-(u - v)) := by
    rw [← Real.exp_sub]; congr 1; ring
  dsimp only
  rw [(B _).map_smul_of_tower, B.map_smul_of_tower, smul_apply, smul_smul, hexp1, hexp2]

/-- Weighted bilinear multiplicative cross-correlation
`(mellinCorr B w f g) x = ∫ t in (0, ∞), t ^ (w - 1) • B (f (x * t)) (g t)`. -/
noncomputable def mellinCorr (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) (w : ℂ)
    (f : ℝ → F₁) (g : ℝ → F₂) (x : ℝ) : F₃ :=
  ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (w - 1) • B (f (x * t)) (g t)

/-- Integral formula for `mellinCorr`. -/
theorem mellinCorr_def (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) (w : ℂ)
    (f : ℝ → F₁) (g : ℝ → F₂) (x : ℝ) :
    mellinCorr B w f g x = ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (w - 1) • B (f (x * t)) (g t) := by rfl

/-- Weighted multiplicative cross-correlation vanishes when the left factor is `0`. -/
@[simp, grind =]
theorem mellinCorr_zero_left (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) (w : ℂ) (g : ℝ → F₂) (x : ℝ) :
    mellinCorr B w 0 g x = 0 := by simp [mellinCorr]

/-- Weighted multiplicative cross-correlation vanishes when the right factor is `0`. -/
@[simp, grind =]
theorem mellinCorr_zero_right (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) (w : ℂ) (f : ℝ → F₁) (x : ℝ) :
    mellinCorr B w f 0 x = 0 := by simp [mellinCorr]

/-- Negating the left factor negates `mellinCorr`. -/
@[simp, grind =]
theorem mellinCorr_neg_left (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) (w : ℂ)
    (f : ℝ → F₁) (g : ℝ → F₂) (x : ℝ) :
    mellinCorr B w (-f) g x = -mellinCorr B w f g x := by simp [mellinCorr, integral_neg]

/-- Negating the right factor negates `mellinCorr`. -/
@[simp, grind =]
theorem mellinCorr_neg_right (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) (w : ℂ)
    (f : ℝ → F₁) (g : ℝ → F₂) (x : ℝ) :
    mellinCorr B w f (-g) x = -mellinCorr B w f g x := by simp [mellinCorr, integral_neg]

/-- Compatibility of `mellinCorr` with scalar multiplication in the left argument. -/
theorem mellinCorr_smul_left (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) (w c : ℂ)
    (f : ℝ → F₁) (g : ℝ → F₂) (x : ℝ) :
    mellinCorr B w (c • f) g x = c • mellinCorr B w f g x := by
  simp only [mellinCorr, Pi.smul_apply, B.map_smul₂, smul_comm _ c, integral_smul]

/-- Compatibility of `mellinCorr` with scalar multiplication in the right argument. -/
theorem mellinCorr_smul_right (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) (w c : ℂ)
    (f : ℝ → F₁) (g : ℝ → F₂) (x : ℝ) :
    mellinCorr B w f (c • g) x = c • mellinCorr B w f g x := by
  simp only [mellinCorr, Pi.smul_apply, (B _).map_smul, smul_comm _ c, integral_smul]

/-- Reduction of weighted multiplicative cross-correlation `mellinCorr` to `mellinConv` against
the inverted power-twisted kernel `u ↦ (u : ℂ) ^ (-w) • g u⁻¹`. -/
theorem mellinCorr_eq_mellinConv (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) (w : ℂ)
    (f : ℝ → F₁) (g : ℝ → F₂) (x : ℝ) :
    mellinCorr B w f g x = mellinConv B f (fun u : ℝ ↦ (u : ℂ) ^ (-w) • g u⁻¹) x := by
  rw [mellinConv, ← integral_Ioi_inv_smul_comp_inv
    (fun u : ℝ ↦ B (f (x / u)) ((u : ℂ) ^ (-w) • g u⁻¹)), mellinCorr]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := ht
  have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht0.ne'
  change (t : ℂ) ^ (w - 1) • B (f (x * t)) (g t) =
    t⁻¹ • B (f (x / t⁻¹)) (((t⁻¹ : ℝ) : ℂ) ^ (-w) • g (t⁻¹)⁻¹)
  rw [div_inv_eq_mul, inv_inv, (B _).map_smul, ← Complex.coe_smul, smul_smul]
  congr 1
  have hinv_cpow : ((t⁻¹ : ℝ) : ℂ) ^ (-w) = (t : ℂ) ^ w := by
    have hmul := Complex.ofReal_mul_cpow ht0.le ((t⁻¹ : ℝ) : ℂ) (-w)
    rw [← ofReal_mul, mul_inv_cancel₀ ht0.ne', ofReal_one, one_cpow, cpow_neg] at hmul
    have htw_ne : (t : ℂ) ^ w ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff, not_and_or]; exact Or.inl ht_ne
    exact ((inv_mul_eq_one₀ htw_ne).mp hmul.symm).symm
  rw [hinv_cpow, ofReal_inv, ← cpow_neg_one, ← cpow_add _ _ ht_ne]
  congr 1
  ring

end ComplexMellinConv

section SMulConv

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Multiplicative Mellin convolution of a scalar kernel `f : ℝ → ℂ` with a vector-valued function
`g : ℝ → F`, defined via `ContinuousLinearMap.lsmul ℂ ℂ`. -/
noncomputable def mellinSMulConv (f : ℝ → ℂ) (g : ℝ → F) (x : ℝ) : F :=
  mellinConv (ContinuousLinearMap.lsmul ℂ ℂ) f g x

/-- Definition of `mellinSMulConv` in terms of `mellinConv`. -/
theorem mellinSMulConv_def (f : ℝ → ℂ) (g : ℝ → F) (x : ℝ) :
    mellinSMulConv f g x = mellinConv (ContinuousLinearMap.lsmul ℂ ℂ) f g x := by rfl

/-- Explicit integral formula for `mellinSMulConv`. -/
theorem mellinSMulConv_eq_integral (f : ℝ → ℂ) (g : ℝ → F) (x : ℝ) :
    mellinSMulConv f g x = ∫ t : ℝ in Ioi 0, t⁻¹ • (f (x / t) • g t) := by rfl

/-- Scalar-vector Mellin convolution vanishes when the scalar kernel is `0`. -/
@[simp, grind =]
theorem mellinSMulConv_zero_left (g : ℝ → F) (x : ℝ) : mellinSMulConv 0 g x = 0 :=
  mellinConv_zero_left _ g x

/-- Scalar-vector Mellin convolution vanishes when the vector-valued factor is `0`. -/
@[simp, grind =]
theorem mellinSMulConv_zero_right (f : ℝ → ℂ) (x : ℝ) : mellinSMulConv f (0 : ℝ → F) x = 0 :=
  mellinConv_zero_right _ f x

/-- Negating the scalar kernel negates `mellinSMulConv`. -/
@[simp, grind =]
theorem mellinSMulConv_neg_left (f : ℝ → ℂ) (g : ℝ → F) (x : ℝ) :
    mellinSMulConv (-f) g x = -mellinSMulConv f g x :=
  mellinConv_neg_left _ f g x

/-- Negating the vector-valued factor negates `mellinSMulConv`. -/
@[simp, grind =]
theorem mellinSMulConv_neg_right (f : ℝ → ℂ) (g : ℝ → F) (x : ℝ) :
    mellinSMulConv f (-g) x = -mellinSMulConv f g x :=
  mellinConv_neg_right _ f g x

/-- Compatibility of `mellinSMulConv` with complex scalar multiplication on the left. -/
theorem mellinSMulConv_smul_left (c : ℂ) (f : ℝ → ℂ) (g : ℝ → F) (x : ℝ) :
    mellinSMulConv (c • f) g x = c • mellinSMulConv f g x :=
  mellinConv_smul_left _ c f g x

/-- Compatibility of `mellinSMulConv` with complex scalar multiplication on the right. -/
theorem mellinSMulConv_smul_right (c : ℂ) (f : ℝ → ℂ) (g : ℝ → F) (x : ℝ) :
    mellinSMulConv f (c • g) x = c • mellinSMulConv f g x :=
  mellinConv_smul_right _ c f g x

end SMulConv

section MulConv

variable {R : Type*} [NormedRing R] [NormedSpace ℂ R] [IsScalarTower ℂ R R] [SMulCommClass ℂ R R]

/-- Multiplicative Mellin convolution of algebra-valued functions `f, g : ℝ → R`, defined via
`ContinuousLinearMap.mul ℂ R`. -/
noncomputable def mellinMulConv (f g : ℝ → R) (x : ℝ) : R :=
  mellinConv (ContinuousLinearMap.mul ℂ R) f g x

/-- Definition of `mellinMulConv` in terms of `mellinConv`. -/
theorem mellinMulConv_def (f g : ℝ → R) (x : ℝ) :
    mellinMulConv f g x = mellinConv (ContinuousLinearMap.mul ℂ R) f g x := by rfl

/-- Explicit integral formula for `mellinMulConv`. -/
theorem mellinMulConv_eq_integral (f g : ℝ → R) (x : ℝ) :
    mellinMulConv f g x = ∫ t : ℝ in Ioi 0, t⁻¹ • (f (x / t) * g t) := by rfl

/-- Multiplicative algebra Mellin convolution vanishes when the left factor is `0`. -/
@[simp, grind =]
theorem mellinMulConv_zero_left (g : ℝ → R) (x : ℝ) : mellinMulConv 0 g x = 0 :=
  mellinConv_zero_left _ g x

/-- Multiplicative algebra Mellin convolution vanishes when the right factor is `0`. -/
@[simp, grind =]
theorem mellinMulConv_zero_right (f : ℝ → R) (x : ℝ) : mellinMulConv f 0 x = 0 :=
  mellinConv_zero_right _ f x

/-- Negating the left factor negates `mellinMulConv`. -/
@[simp, grind =]
theorem mellinMulConv_neg_left (f g : ℝ → R) (x : ℝ) :
    mellinMulConv (-f) g x = -mellinMulConv f g x :=
  mellinConv_neg_left _ f g x

/-- Negating the right factor negates `mellinMulConv`. -/
@[simp, grind =]
theorem mellinMulConv_neg_right (f g : ℝ → R) (x : ℝ) :
    mellinMulConv f (-g) x = -mellinMulConv f g x :=
  mellinConv_neg_right _ f g x

/-- Compatibility of `mellinMulConv` with complex scalar multiplication on the left. -/
theorem mellinMulConv_smul_left (c : ℂ) (f g : ℝ → R) (x : ℝ) :
    mellinMulConv (c • f) g x = c • mellinMulConv f g x :=
  mellinConv_smul_left _ c f g x

/-- Compatibility of `mellinMulConv` with complex scalar multiplication on the right. -/
theorem mellinMulConv_smul_right (c : ℂ) (f g : ℝ → R) (x : ℝ) :
    mellinMulConv f (c • g) x = c • mellinMulConv f g x :=
  mellinConv_smul_right _ c f g x

end MulConv

section CommMulConv

variable {R : Type*} [NormedCommRing R] [NormedSpace ℂ R] [IsScalarTower ℂ R R]

/-- Commutativity of multiplicative algebra Mellin convolution on `(0, ∞)` when `R` is a
commutative normed `ℂ`-algebra. -/
theorem mellinMulConv_comm (f g : ℝ → R) {x : ℝ} (hx : 0 < x) :
    mellinMulConv f g x = mellinMulConv g f x := by
  have hflip : (ContinuousLinearMap.mul ℂ R).flip = ContinuousLinearMap.mul ℂ R := by
    ext a b; exact mul_comm b a
  rw [mellinMulConv_def, mellinMulConv_def, ← mellinConv_flip _ f g hx, hflip]

end CommMulConv

/-! ### Weighted $L^1$ Young inequality and Mellin convergence -/

section WeightedYoung

private lemma integral_Ioi_rpow_mul_norm_eq_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) (σ : ℝ) :
    (∫ t : ℝ in Ioi 0, t ^ (σ - 1) * ‖f t‖) =
      ∫ u : ℝ, ‖Real.exp (-σ * u) • f (Real.exp (-u))‖ := by
  have hcongr : EqOn (fun t : ℝ ↦ t ^ (σ - 1) * ‖f t‖)
      (fun t : ℝ ↦ t⁻¹ • (t ^ σ * ‖f t‖)) (Ioi 0) := fun t ht ↦ by
    have ht0 : 0 < t := ht
    change t ^ (σ - 1) * ‖f t‖ = t⁻¹ • (t ^ σ * ‖f t‖)
    rw [smul_eq_mul, ← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add ht0,
      show (-1 : ℝ) + σ = σ - 1 by ring]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_Ioi_inv_smul_eq_integral_exp_neg]
  congr 1 with u
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp]
  ring_nf

private lemma mellinConvergent_iff_integrable_exp_neg_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℝ → E} {s : ℂ} :
    MellinConvergent f s ↔ Integrable (fun u : ℝ ↦ Real.exp (-s.re * u) • f (Real.exp (-u))) := by
  have hpull : MellinConvergent f s ↔
      Integrable (fun u : ℝ ↦ ((Real.exp (-u) : ℝ) : ℂ) ^ s • f (Real.exp (-u))) := by
    rw [MellinConvergent, ← integrableOn_Ioi_inv_smul_iff_integrable_exp_neg
      (fun t : ℝ ↦ (t : ℂ) ^ s • f t)]
    refine integrableOn_congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have ht0 : 0 < t := ht
    have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht0.ne'
    change (t : ℂ) ^ (s - 1) • f t = t⁻¹ • ((t : ℂ) ^ s • f t)
    rw [← Complex.coe_smul, smul_smul, ofReal_inv, ← cpow_neg_one, ← cpow_add _ _ ht_ne,
      show (-1 : ℂ) + s = s - 1 by ring]
  have hexp : ∀ u : ℝ, ((Real.exp (-u) : ℝ) : ℂ) ^ s =
      Complex.exp (-(s.im * u) * I) * (Real.exp (-s.re * u) : ℂ) := fun u ↦ by
    have hpos : 0 < Real.exp (-u) := Real.exp_pos (-u)
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hpos.ne'), ← Complex.ofReal_log hpos.le,
      Real.log_exp, ofReal_exp, ← Complex.exp_add]
    congr 1; conv_lhs => rw [← re_add_im s]
    push_cast; ring
  rw [hpull]
  constructor
  · intro hf
    have hrot := hf.bdd_smul 1
      ((Continuous.cexp (by fun_prop)).aestronglyMeasurable :
        AEStronglyMeasurable (fun u : ℝ ↦ Complex.exp (↑(s.im * u) * I)) volume)
      (Eventually.of_forall fun u ↦ (Complex.norm_exp_ofReal_mul_I (s.im * u)).le)
    refine hrot.congr (Eventually.of_forall fun u ↦ ?_)
    change Complex.exp (↑(s.im * u) * I) • (((Real.exp (-u) : ℝ) : ℂ) ^ s • f (Real.exp (-u))) =
      Real.exp (-s.re * u) • f (Real.exp (-u))
    rw [hexp u, smul_smul, ← mul_assoc, ← Complex.exp_add, ← Complex.coe_smul]
    congr 2
    have hzero : (↑(s.im * u) : ℂ) * I + -(↑s.im * ↑u) * I = 0 := by push_cast; ring
    rw [hzero, Complex.exp_zero, one_mul]
  · intro hf
    have hrot := hf.bdd_smul 1
      ((Continuous.cexp (by fun_prop)).aestronglyMeasurable :
        AEStronglyMeasurable (fun u : ℝ ↦ Complex.exp (↑(-(s.im * u)) * I)) volume)
      (Eventually.of_forall fun u ↦ (Complex.norm_exp_ofReal_mul_I (-(s.im * u))).le)
    refine hrot.congr (Eventually.of_forall fun u ↦ ?_)
    change Complex.exp (↑(-(s.im * u)) * I) • (Real.exp (-s.re * u) • f (Real.exp (-u))) =
      ((Real.exp (-u) : ℝ) : ℂ) ^ s • f (Real.exp (-u))
    rw [hexp u, ← Complex.coe_smul, smul_smul]
    congr 1; push_cast; ring

private lemma mellinConvergent_cpow_neg_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : ℝ → E} {s w : ℂ} (hg : MellinConvergent g (w - s)) :
    MellinConvergent (fun u : ℝ ↦ (u : ℂ) ^ (-w) • g u⁻¹) s := by
  rw [MellinConvergent.cpow_smul]
  have hcomp := (MellinConvergent.comp_rpow (f := g) (s := s + -w) (a := -1) (by norm_num)).mpr
  refine (hcomp ?_).congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  · convert hg using 1; push_cast; ring
  · change (u : ℂ) ^ (s + -w - 1) • g (u ^ (-1 : ℝ)) = (u : ℂ) ^ (s + -w - 1) • g u⁻¹
    rw [Real.rpow_neg_one]

private lemma integral_norm_convolution_le {F₁ F₂ F₃ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    [NormedAddCommGroup F₃] [NormedSpace ℂ F₃]
    (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) {f₁ : ℝ → F₁} {g₁ : ℝ → F₂}
    (hf₁ : Integrable f₁) (hg₁ : Integrable g₁) :
    (∫ u : ℝ, ‖(f₁ ⋆[B, volume] g₁) u‖) ≤ ‖B‖ * (∫ u : ℝ, ‖f₁ u‖) * (∫ u : ℝ, ‖g₁ u‖) := by
  have hprod : Integrable (fun p : ℝ × ℝ ↦ ‖B‖ * (‖f₁ (p.1 - p.2)‖ * ‖g₁ p.2‖))
      (volume.prod volume) := Real.integrable_prod_sub B hf₁ hg₁
  have hle : (fun u : ℝ ↦ ‖(f₁ ⋆[B, volume] g₁) u‖) ≤ᵐ[volume]
      fun u : ℝ ↦ ∫ v : ℝ, ‖B‖ * (‖f₁ (u - v)‖ * ‖g₁ v‖) := by
    filter_upwards [((integrable_prod_iff hprod.aestronglyMeasurable).mp hprod).1] with u hu
    rw [convolution_eq_swap]
    refine norm_integral_le_of_norm_le hu (Eventually.of_forall fun v ↦ ?_)
    simpa only [mul_assoc] using B.le_opNorm₂ (f₁ (u - v)) (g₁ v)
  calc
    (∫ u : ℝ, ‖(f₁ ⋆[B, volume] g₁) u‖)
      ≤ ∫ u : ℝ, ∫ v : ℝ, ‖B‖ * (‖f₁ (u - v)‖ * ‖g₁ v‖) :=
      integral_mono_ae (hf₁.integrable_convolution B hg₁).norm hprod.integral_prod_left hle
    _ = ∫ v : ℝ, ∫ u : ℝ, ‖B‖ * (‖f₁ (u - v)‖ * ‖g₁ v‖) := integral_integral_swap hprod
    _ = ∫ v : ℝ, ‖B‖ * ((∫ u : ℝ, ‖f₁ u‖) * ‖g₁ v‖) := by
      congr 1 with v
      simp_rw [integral_const_mul, integral_mul_const, integral_sub_right_eq_self (‖f₁ ·‖)]
    _ = ‖B‖ * (∫ u : ℝ, ‖f₁ u‖) * (∫ v : ℝ, ‖g₁ v‖) := by
      simp_rw [integral_const_mul, mul_assoc]

variable {F₁ F₂ F₃ : Type*}
  [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℂ F₃]

/-- If `f` and `g` are Mellin-convergent at `s`, then their bilinear Mellin convolution
`mellinConv B f g` is Mellin-convergent at `s`. -/
theorem _root_.MellinConvergent.mellinConv {B : F₁ →L[ℂ] F₂ →L[ℂ] F₃}
    {f : ℝ → F₁} {g : ℝ → F₂} {s : ℂ}
    (hf : MellinConvergent f s) (hg : MellinConvergent g s) :
    MellinConvergent (MeasureTheory.mellinConv B f g) s := by
  rw [mellinConvergent_iff_integrable_exp_neg_aux] at hf hg ⊢
  simpa only [exp_neg_mul_smul_mellinConv_exp_neg] using hf.integrable_convolution B hg

/-- If `f` is Mellin-convergent at `s` and `g` is Mellin-convergent at `w - s`, then their
weighted cross-correlation `mellinCorr B w f g` is Mellin-convergent at `s`. -/
theorem _root_.MellinConvergent.mellinCorr {B : F₁ →L[ℂ] F₂ →L[ℂ] F₃}
    {f : ℝ → F₁} {g : ℝ → F₂} {s w : ℂ}
    (hf : MellinConvergent f s) (hg : MellinConvergent g (w - s)) :
    MellinConvergent (MeasureTheory.mellinCorr B w f g) s := by
  rw [funext (mellinCorr_eq_mellinConv B w f g)]
  exact hf.mellinConv (mellinConvergent_cpow_neg_inv hg)

/-- Weighted $L^1$ Young inequality for `mellinConv`: the weighted Haar $L^1$ norm of
`mellinConv B f g` along `Re(s)` is bounded by `‖B‖` times the product of the weighted Haar $L^1$
norms of `f` and `g`. -/
theorem integral_norm_cpow_smul_mellinConv_le {B : F₁ →L[ℂ] F₂ →L[ℂ] F₃}
    {f : ℝ → F₁} {g : ℝ → F₂} {s : ℂ}
    (hf : MellinConvergent f s) (hg : MellinConvergent g s) :
    (∫ x : ℝ in Ioi 0, x ^ (s.re - 1) * ‖mellinConv B f g x‖) ≤
      ‖B‖ * (∫ t : ℝ in Ioi 0, t ^ (s.re - 1) * ‖f t‖) *
        (∫ t : ℝ in Ioi 0, t ^ (s.re - 1) * ‖g t‖) := by
  rw [mellinConvergent_iff_integrable_exp_neg_aux] at hf hg
  rw [integral_Ioi_rpow_mul_norm_eq_aux (mellinConv B f g) s.re,
    integral_Ioi_rpow_mul_norm_eq_aux f s.re, integral_Ioi_rpow_mul_norm_eq_aux g s.re]
  simpa only [exp_neg_mul_smul_mellinConv_exp_neg] using integral_norm_convolution_le B hf hg

/-- Norm bound on the Mellin transform `mellin (mellinConv B f g) s` via weighted Young's
inequality. -/
theorem norm_mellin_mellinConv_le {B : F₁ →L[ℂ] F₂ →L[ℂ] F₃}
    {f : ℝ → F₁} {g : ℝ → F₂} {s : ℂ}
    (hf : MellinConvergent f s) (hg : MellinConvergent g s) :
    ‖mellin (mellinConv B f g) s‖ ≤
      ‖B‖ * (∫ t : ℝ in Ioi 0, t ^ (s.re - 1) * ‖f t‖) *
        (∫ t : ℝ in Ioi 0, t ^ (s.re - 1) * ‖g t‖) := by
  have hconv : MellinConvergent (mellinConv B f g) s := hf.mellinConv hg
  have hnorm_int : IntegrableOn (fun x : ℝ ↦ x ^ (s.re - 1) * ‖mellinConv B f g x‖) (Ioi 0) := by
    refine IntegrableOn.congr_fun hconv.norm (fun x hx ↦ ?_) measurableSet_Ioi
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re]
  refine (norm_integral_le_of_norm_le hnorm_int ?_).trans
    (integral_norm_cpow_smul_mellinConv_le hf hg)
  refine (ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ?_
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re]

end WeightedYoung

section WeightedYoungSpecializations

private lemma mellin_l1_norm_nonneg {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) (σ : ℝ) :
    0 ≤ ∫ t : ℝ in Ioi 0, t ^ (σ - 1) * ‖f t‖ :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht ↦
    mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _)

/-- Mellin convergence of scalar-vector Mellin convolution `mellinSMulConv`. -/
theorem _root_.MellinConvergent.mellinSMulConv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℝ → ℂ} {g : ℝ → F} {s : ℂ}
    (hf : MellinConvergent f s) (hg : MellinConvergent g s) :
    MellinConvergent (MeasureTheory.mellinSMulConv f g) s :=
  hf.mellinConv hg

/-- Weighted $L^1$ Young inequality for `mellinSMulConv` (with constant `1`). -/
theorem integral_norm_cpow_smul_mellinSMulConv_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {f : ℝ → ℂ} {g : ℝ → F} {s : ℂ}
    (hf : MellinConvergent f s) (hg : MellinConvergent g s) :
    (∫ x : ℝ in Ioi 0, x ^ (s.re - 1) * ‖mellinSMulConv f g x‖) ≤
      (∫ t : ℝ in Ioi 0, t ^ (s.re - 1) * ‖f t‖) *
        (∫ t : ℝ in Ioi 0, t ^ (s.re - 1) * ‖g t‖) := by
  have hop : ‖(ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] F →L[ℂ] F)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun v ↦ (norm_smul c v).le
  refine (integral_norm_cpow_smul_mellinConv_le (B := ContinuousLinearMap.lsmul ℂ ℂ) hf hg).trans ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_left
    (mul_nonneg (mellin_l1_norm_nonneg f s.re) (mellin_l1_norm_nonneg g s.re)) hop

/-- Mellin convergence of algebra Mellin convolution `mellinMulConv`. -/
theorem _root_.MellinConvergent.mellinMulConv {R : Type*} [NormedRing R] [NormedSpace ℂ R]
    [IsScalarTower ℂ R R] [SMulCommClass ℂ R R] {f g : ℝ → R} {s : ℂ}
    (hf : MellinConvergent f s) (hg : MellinConvergent g s) :
    MellinConvergent (MeasureTheory.mellinMulConv f g) s :=
  hf.mellinConv hg

/-- Weighted $L^1$ Young inequality for `mellinMulConv` in a normed `ℂ`-algebra (with constant
`1`). -/
theorem integral_norm_cpow_smul_mellinMulConv_le {R : Type*} [NormedRing R] [NormedSpace ℂ R]
    [IsScalarTower ℂ R R] [SMulCommClass ℂ R R] {f g : ℝ → R} {s : ℂ}
    (hf : MellinConvergent f s) (hg : MellinConvergent g s) :
    (∫ x : ℝ in Ioi 0, x ^ (s.re - 1) * ‖mellinMulConv f g x‖) ≤
      (∫ t : ℝ in Ioi 0, t ^ (s.re - 1) * ‖f t‖) *
        (∫ t : ℝ in Ioi 0, t ^ (s.re - 1) * ‖g t‖) := by
  have hop : ‖ContinuousLinearMap.mul ℂ R‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun b ↦ norm_mul_le a b
  refine (integral_norm_cpow_smul_mellinConv_le (B := ContinuousLinearMap.mul ℂ R) hf hg).trans ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_left
    (mul_nonneg (mellin_l1_norm_nonneg f s.re) (mellin_l1_norm_nonneg g s.re)) hop

end WeightedYoungSpecializations

/-! ### Bilinear Mellin convolution and cross-correlation theorems -/

section MellinConvTheorem

variable {F₁ F₂ F₃ : Type*}
  [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [CompleteSpace F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [CompleteSpace F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℂ F₃] [CompleteSpace F₃]

/-- Bilinear Mellin convolution theorem: if `f` and `g` are Mellin-convergent at `s` with values in
complex Banach spaces, then `mellinConv B f g` has Mellin transform `B (mellin f s) (mellin g s)`
at `s`. -/
theorem hasMellin_mellinConv {B : F₁ →L[ℂ] F₂ →L[ℂ] F₃} {f : ℝ → F₁} {g : ℝ → F₂} {s : ℂ}
    (hf : MellinConvergent f s) (hg : MellinConvergent g s) :
    HasMellin (mellinConv B f g) s (B (mellin f s) (mellin g s)) := by
  refine ⟨hf.mellinConv hg, ?_⟩
  have hf_int := mellinConvergent_iff_integrable_exp_neg_aux.mp hf
  have hg_int := mellinConvergent_iff_integrable_exp_neg_aux.mp hg
  rw [mellin_eq_fourier (mellinConv B f g), mellin_eq_fourier f, mellin_eq_fourier g]
  simpa only [exp_neg_mul_smul_mellinConv_exp_neg] using
    Real.fourier_bilin_convolution_eq B hf_int hg_int (s.im / (2 * Real.pi))

/-- Value of the Mellin transform of a bilinear Mellin convolution `mellinConv B f g`. -/
theorem mellin_mellinConv {B : F₁ →L[ℂ] F₂ →L[ℂ] F₃} {f : ℝ → F₁} {g : ℝ → F₂} {s : ℂ}
    (hf : MellinConvergent f s) (hg : MellinConvergent g s) :
    mellin (mellinConv B f g) s = B (mellin f s) (mellin g s) :=
  (hasMellin_mellinConv hf hg).2

/-- Bilinear Mellin cross-correlation theorem: if `f` is Mellin-convergent at `s` and `g` is
Mellin-convergent at `w - s`, then `mellinCorr B w f g` has Mellin transform
`B (mellin f s) (mellin g (w - s))` at `s`. -/
theorem hasMellin_mellinCorr {B : F₁ →L[ℂ] F₂ →L[ℂ] F₃} {f : ℝ → F₁} {g : ℝ → F₂} {s w : ℂ}
    (hf : MellinConvergent f s) (hg : MellinConvergent g (w - s)) :
    HasMellin (mellinCorr B w f g) s (B (mellin f s) (mellin g (w - s))) := by
  have heq : mellinCorr B w f g = mellinConv B f (fun u : ℝ ↦ (u : ℂ) ^ (-w) • g u⁻¹) :=
    funext (mellinCorr_eq_mellinConv B w f g)
  have hval : mellin (fun u : ℝ ↦ (u : ℂ) ^ (-w) • g u⁻¹) s = mellin g (w - s) := by
    rw [mellin_cpow_smul, mellin_comp_inv]; congr 1; ring
  rw [heq, ← hval]
  exact hasMellin_mellinConv hf (mellinConvergent_cpow_neg_inv hg)

/-- Value of the Mellin transform of a weighted cross-correlation `mellinCorr B w f g`. -/
theorem mellin_mellinCorr {B : F₁ →L[ℂ] F₂ →L[ℂ] F₃} {f : ℝ → F₁} {g : ℝ → F₂} {s w : ℂ}
    (hf : MellinConvergent f s) (hg : MellinConvergent g (w - s)) :
    mellin (mellinCorr B w f g) s = B (mellin f s) (mellin g (w - s)) :=
  (hasMellin_mellinCorr hf hg).2

end MellinConvTheorem

section SMulMellinConvTheorem

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Scalar-vector Mellin convolution theorem (`HasMellin` form). -/
theorem hasMellin_mellinSMulConv {f : ℝ → ℂ} {g : ℝ → F} {s : ℂ}
    (hf : MellinConvergent f s) (hg : MellinConvergent g s) :
    HasMellin (mellinSMulConv f g) s (mellin f s • mellin g s) :=
  hasMellin_mellinConv (B := ContinuousLinearMap.lsmul ℂ ℂ) hf hg

/-- Scalar-vector Mellin convolution theorem (`mellin` equality form). -/
theorem mellin_mellinSMulConv {f : ℝ → ℂ} {g : ℝ → F} {s : ℂ}
    (hf : MellinConvergent f s) (hg : MellinConvergent g s) :
    mellin (mellinSMulConv f g) s = mellin f s • mellin g s :=
  (hasMellin_mellinSMulConv hf hg).2

end SMulMellinConvTheorem

section MulMellinConvTheorem

variable {R : Type*} [NormedRing R] [NormedSpace ℂ R] [IsScalarTower ℂ R R]
  [SMulCommClass ℂ R R] [CompleteSpace R]

/-- Multiplicative algebra Mellin convolution theorem (`HasMellin` form). -/
theorem hasMellin_mellinMulConv {f g : ℝ → R} {s : ℂ}
    (hf : MellinConvergent f s) (hg : MellinConvergent g s) :
    HasMellin (mellinMulConv f g) s (mellin f s * mellin g s) :=
  hasMellin_mellinConv (B := ContinuousLinearMap.mul ℂ R) hf hg

/-- Multiplicative algebra Mellin convolution theorem (`mellin` equality form). -/
theorem mellin_mellinMulConv {f g : ℝ → R} {s : ℂ}
    (hf : MellinConvergent f s) (hg : MellinConvergent g s) :
    mellin (mellinMulConv f g) s = mellin f s * mellin g s :=
  (hasMellin_mellinMulConv hf hg).2

end MulMellinConvTheorem

/-! ### Explicit non-vacuity and sharpness witnesses on `(0, ∞)` -/

section NonVacuity

/-- Explicit evaluation of the self-Mellin-convolution of the indicator function of `(0, 1]` on
`x ∈ (0, 1]`: `(1_{(0, 1]} ⋆_M 1_{(0, 1]})(x) = -log x`. -/
theorem mellinMulConv_indicator_Ioc_one_eq_neg_log {x : ℝ} (hx : x ∈ Ioc 0 1) :
    mellinMulConv (indicator (Ioc 0 1) (1 : ℝ → ℂ)) (indicator (Ioc 0 1) (1 : ℝ → ℂ)) x =
      (-Real.log x : ℂ) := by
  have hx0 : 0 < x := hx.1
  have hx1 : x ≤ 1 := hx.2
  rw [mellinMulConv_eq_integral]
  have hsupp : (fun t : ℝ ↦ t⁻¹ • (indicator (Ioc 0 1) (1 : ℝ → ℂ) (x / t) *
      indicator (Ioc 0 1) (1 : ℝ → ℂ) t)) =
      indicator (Icc x 1) (fun t : ℝ ↦ (t⁻¹ : ℂ)) := by
    ext t
    by_cases ht : t ∈ Icc x 1
    · have ht0 : 0 < t := hx0.trans_le ht.1
      have hdiv : x / t ∈ Ioc 0 1 := ⟨div_pos hx0 ht0, (div_le_one ht0).mpr ht.1⟩
      have ht_ioc : t ∈ Ioc 0 1 := ⟨ht0, ht.2⟩
      simp [indicator_of_mem ht, indicator_of_mem hdiv, indicator_of_mem ht_ioc]
    · rw [indicator_of_notMem ht]
      by_cases ht_ioc : t ∈ Ioc 0 1
      · have hnot_ge : ¬ x ≤ t := fun hxt ↦ ht ⟨hxt, ht_ioc.2⟩
        have hgt : 1 < x / t := (one_lt_div ht_ioc.1).mpr (lt_of_not_ge hnot_ge)
        have hdiv : x / t ∉ Ioc 0 1 := fun hmem ↦ not_lt_of_ge hmem.2 hgt
        simp [indicator_of_notMem hdiv]
      · simp [indicator_of_notMem ht_ioc]
  have hsub : Icc x 1 ⊆ Ioi 0 := fun t ht ↦ hx0.trans_le ht.1
  rw [hsupp, integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    inter_eq_self_of_subset_left hsub, integral_Icc_eq_integral_Ioc]
  simp_rw [← ofReal_inv]
  rw [← intervalIntegral.integral_of_le hx1, intervalIntegral.integral_ofReal,
    integral_inv_of_pos hx0 zero_lt_one, Real.log_div one_ne_zero hx0.ne', Real.log_one, zero_sub,
    ofReal_neg]

/-- For every `s : ℂ` with `0 < s.re`, the self-Mellin-convolution of `indicator (Ioc 0 1) 1` has
Mellin transform `1 / s ^ 2`. -/
theorem hasMellin_mellinMulConv_indicator_Ioc_one {s : ℂ} (hs : 0 < s.re) :
    HasMellin
      (mellinMulConv (indicator (Ioc 0 1) (1 : ℝ → ℂ)) (indicator (Ioc 0 1) (1 : ℝ → ℂ)))
      s (1 / s ^ 2) := by
  have h1 : HasMellin (indicator (Ioc 0 1) (1 : ℝ → ℂ)) s (1 / s) := hasMellin_one_Ioc hs
  have hmul := hasMellin_mellinMulConv h1.1 h1.1
  rw [h1.2] at hmul
  convert hmul using 1
  ring

/-- Non-vacuity witness at `s = 1`: the self-Mellin-convolution of `indicator (Ioc 0 1) 1` on
`ℝ → ℂ` has Mellin transform `1` at `s = 1`. -/
theorem hasMellin_mellinMulConv_indicator_Ioc_one_at_one :
    HasMellin
      (mellinMulConv (indicator (Ioc 0 1) (1 : ℝ → ℂ)) (indicator (Ioc 0 1) (1 : ℝ → ℂ)))
      1 1 := by
  simpa using hasMellin_mellinMulConv_indicator_Ioc_one (s := 1) (by simp)

/-- Non-triviality witness at `s = 1`: `mellin (mellinMulConv f f) 1 ≠ 0` for
`f = indicator (Ioc 0 1) 1`. -/
theorem mellin_mellinMulConv_indicator_Ioc_one_ne_zero :
    mellin (mellinMulConv (indicator (Ioc 0 1) (1 : ℝ → ℂ)) (indicator (Ioc 0 1) (1 : ℝ → ℂ)))
      1 ≠ 0 := by
  rw [hasMellin_mellinMulConv_indicator_Ioc_one_at_one.2]
  exact one_ne_zero

/-- Convolving the constant function `1 : ℝ → ℂ` with `indicator (Ioc 1 2) 1` yields the nonzero
constant `Real.log 2` everywhere. -/
theorem mellinMulConv_one_indicator_Ioc_one_two (x : ℝ) :
    mellinMulConv (1 : ℝ → ℂ) (indicator (Ioc 1 2) (1 : ℝ → ℂ)) x = (Real.log 2 : ℂ) := by
  rw [mellinMulConv_eq_integral]
  have hsupp : (fun t : ℝ ↦ t⁻¹ • ((1 : ℝ → ℂ) (x / t) * indicator (Ioc 1 2) (1 : ℝ → ℂ) t)) =
      indicator (Ioc 1 2) (fun t : ℝ ↦ (t⁻¹ : ℂ)) := by
    ext t
    by_cases ht : t ∈ Ioc (1 : ℝ) 2 <;> simp [ht]
  have hsub : Ioc (1 : ℝ) 2 ⊆ Ioi 0 := fun t ht ↦ zero_lt_one.trans ht.1
  rw [hsupp, integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left hsub]
  simp_rw [← ofReal_inv]
  rw [← intervalIntegral.integral_of_le one_le_two, intervalIntegral.integral_ofReal,
    integral_inv_of_pos zero_lt_one zero_lt_two, div_one]

/-- Sharpness and negative witness for `MellinConvergent.mellinConv`: although
`indicator (Ioc 1 2) 1` has compact support in `(0, ∞)` and its Mellin convolution with `1`
converges pointwise everywhere to `Real.log 2`, the resulting convolution is not Mellin-convergent
at any `s : ℂ` when the left factor fails `MellinConvergent`. -/
theorem not_mellinConvergent_mellinMulConv_one_indicator_Ioc (s : ℂ) :
    ¬ MellinConvergent (mellinMulConv (1 : ℝ → ℂ) (indicator (Ioc 1 2) (1 : ℝ → ℂ))) s := by
  rw [funext mellinMulConv_one_indicator_Ioc_one_two, MellinConvergent]
  intro h
  have hlog : (Real.log 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.log_pos one_lt_two).ne'
  have hcpow : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1)) (Ioi 0) := by
    simpa only [IntegrableOn, smul_eq_mul, mul_div_cancel_right₀ _ hlog] using
      h.div_const (Real.log 2 : ℂ)
  exact not_integrableOn_Ioi_cpow (s - 1) hcpow

end NonVacuity

end MeasureTheory
