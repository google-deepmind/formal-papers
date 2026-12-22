/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CoulombEigenfunction.Resolvent

import Mathlib.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Fourier Transform, Bounded Resolvent Inversion, and 3D Gradient of the Yukawa Kernel

This module complements `PaperLib.Analysis.PDE.CoulombEigenfunction.Resolvent` with the
explicit Fourier transform, convolution-multiplier identity, whole-space bounded $C^2$ resolvent
inversion, and three-dimensional spatial gradient of the Yukawa resolvent kernel
$G_\lambda = (-\Delta + \lambda^2)^{-1}$.

## Main declarations

* `CoulombEigenfunction.fourier_yukawaKernel`: Mathlib-normalized Fourier transform
  $\mathcal{F} G_\lambda(\xi) = (4 \pi^2 \|\xi\|^2 + \lambda^2)^{-1}$ on any finite-dimensional
  real inner product space.
* `CoulombEigenfunction.integral_cexp_neg_inner_mul_yukawaKernel`: angular-frequency Fourier
  transform $\int_E e^{-i \langle x, \omega \rangle} G_\lambda(x)\, dx =
  (\|\omega\|^2 + \lambda^2)^{-1}$.
* `CoulombEigenfunction.fourier_yukawaConv`, `CoulombEigenfunction.fourier_yukawaConv_real`,
  `CoulombEigenfunction.integral_cexp_neg_inner_mul_yukawaConv`: Fourier-multiplier identities for
  Yukawa convolutions $G_\lambda \star g$ with $g \in L^1(E)$.
* `CoulombEigenfunction.yukawaConv_neg_laplacian_add_of_bdd`: whole-space fundamental solution
  identity $G_\lambda \star ((-\Delta + \lambda^2)\varphi) = \varphi$ for any $C^2$ function
  with bounded value and bounded first and second Fréchet derivatives (without compact support).
* `CoulombEigenfunction.hasFDerivAt_yukawaKernel_three`,
  `CoulombEigenfunction.hasGradientAt_yukawaKernel_three`,
  `CoulombEigenfunction.gradient_yukawaKernel_three`,
  `CoulombEigenfunction.norm_gradient_yukawaKernel_three`: explicit 3D gradient
  $\nabla G_\lambda^{(3)}(u) = -\frac{(1 + \lambda \|u\|) e^{-\lambda \|u\|}}{4 \pi \|u\|^3} u$
  for $u \neq 0$.
* `CoulombEigenfunction.not_differentiableAt_yukawaKernel_three_zero`: non-differentiability of
  $G_\lambda^{(3)}$ at the origin.

## References

* Zhongjian Wang, Jack Xin, Zhiwen Zhang, *A Novel Stochastic Interacting Particle-Field
  Algorithm for 3D Parabolic-Parabolic Keller-Segel Chemotaxis System*, arXiv:2309.13554 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace CoulombEigenfunction

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set TauCeti Topology
open scoped Convolution FourierTransform Gradient RealInnerProductSpace

/-! ### Helper Lemmas -/

private lemma integral_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-c * t) = c⁻¹ := by
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun s : ℝ ↦ -(c⁻¹ * Real.exp (-c * s)))
      (Real.exp (-c * t)) t := fun t _ ↦ by
    refine (((hasDerivAt_id t).const_mul (-c)).exp.const_mul c⁻¹).neg.congr_deriv ?_
    simp only [id_eq]
    field_simp [hc.ne']
  have hinf : Tendsto (fun s : ℝ ↦ -(c⁻¹ * Real.exp (-c * s))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).const_mul c⁻¹).neg
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0) hinf

private lemma measurable_exp_mul_heatKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (lam : ℝ) :
    Measurable (Function.uncurry fun (t : ℝ) (z : E) ↦
      Real.exp (-lam ^ 2 * t) * heatKernel t z) := by
  have hK : Measurable (Function.uncurry fun (t : ℝ) (z : E) ↦ heatKernel t z) := by
    simp only [heatKernel_apply]
    fun_prop
  exact (measurable_exp.comp (measurable_const.mul measurable_fst)).mul hK

private lemma integrable_prod_exp_mul_heatKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {lam : ℝ} (hlam : 0 < lam) :
    Integrable (Function.uncurry fun (t : ℝ) (z : E) ↦
      Real.exp (-lam ^ 2 * t) * heatKernel t z)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure E)) := by
  refine (integrable_prod_iff
    (measurable_exp_mul_heatKernel (E := E) lam).aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp only [Function.uncurry]
    exact (integrable_heatKernel (E := E) ht).const_mul _
  · have heq : ∀ t ∈ Ioi (0 : ℝ),
        (∫ z : E, ‖Real.exp (-lam ^ 2 * t) * heatKernel t z‖) = Real.exp (-lam ^ 2 * t) := by
      intro t ht
      simp_rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (heatKernel_pos ht _).le)]
      rw [integral_const_mul, integral_heatKernel ht, mul_one]
    exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hlam)) 0).congr_fun
      (fun t ht ↦ (heq t ht).symm) measurableSet_Ioi

/-! ### Fourier Transform and Whole-Space Resolvent Inversion -/

section Fourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Mathlib-normalized Fourier transform of the Yukawa resolvent kernel:
`𝓕 (G_λ) w = (4 π² ‖w‖² + λ²)⁻¹` for `0 < λ`. -/
theorem fourier_yukawaKernel {lam : ℝ} (hlam : 0 < lam) (w : E) :
    𝓕 (fun x : E ↦ (yukawaKernel lam x : ℂ)) w =
      ((4 * π ^ 2 * ‖w‖ ^ 2 + lam ^ 2 : ℝ)⁻¹ : ℂ) := by
  have hprod := integrable_prod_exp_mul_heatKernel (E := E) hlam
  let F : ℝ → E → ℂ := fun t x ↦
    Complex.exp (((-2 * π * ⟪x, w⟫_ℝ : ℝ) : ℂ) * Complex.I) *
      ((Real.exp (-lam ^ 2 * t) * heatKernel t x : ℝ) : ℂ)
  have hchar : Continuous (fun p : ℝ × E ↦
      Complex.exp (((-2 * π * ⟪p.2, w⟫_ℝ : ℝ) : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_snd.inner continuous_const))).mul continuous_const)
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure E)) := by
    refine hprod.norm.mono'
      (hchar.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hprod.aestronglyMeasurable))
      (.of_forall fun ⟨t, x⟩ ↦ ?_)
    simp only [F, Function.uncurry_apply_pair, norm_mul, Complex.norm_real]
    rw [Complex.norm_exp_ofReal_mul_I, one_mul]
  have hF_eval : 𝓕 (fun x : E ↦ (yukawaKernel lam x : ℂ)) w =
      ∫ x : E, ∫ t in Ioi (0 : ℝ), F t x := by
    rw [Real.fourier_eq']
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [yukawaKernel_def, smul_eq_mul, ← integral_complex_ofReal, ← integral_const_mul]
  rw [hF_eval, ← integral_integral_swap hF_int]
  have hswap : ∫ t in Ioi (0 : ℝ), ∫ x : E, F t x =
      ∫ t in Ioi (0 : ℝ), ((Real.exp (-(4 * π ^ 2 * ‖w‖ ^ 2 + lam ^ 2) * t) : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hfac : ∀ x : E, F t x = ((Real.exp (-lam ^ 2 * t) : ℝ) : ℂ) *
        (Complex.exp (((-2 * π * ⟪x, w⟫_ℝ : ℝ) : ℂ) * Complex.I) • (heatKernel t x : ℂ)) :=
      fun x ↦ by
        simp only [F, smul_eq_mul, Complex.ofReal_mul]
        ring
    simp_rw [hfac, integral_const_mul, ← Real.fourier_eq', TauCeti.fourier_heatKernel ht w,
      ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  rw [hswap, integral_complex_ofReal,
    integral_exp_neg_mul_Ioi (by positivity : 0 < 4 * π ^ 2 * ‖w‖ ^ 2 + lam ^ 2)]
  push_cast
  rfl

/-- Angular-frequency Fourier transform of the Yukawa resolvent kernel:
`∫ x, exp (-i ⟪x, ω⟫) * G_λ(x) dx = (‖ω‖² + λ²)⁻¹` for `0 < λ`. -/
theorem integral_cexp_neg_inner_mul_yukawaKernel {lam : ℝ} (hlam : 0 < lam) (ω : E) :
    ∫ x : E, Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I) * (yukawaKernel lam x : ℂ) =
      ((‖ω‖ ^ 2 + lam ^ 2 : ℝ)⁻¹ : ℂ) := by
  have h1 : (∫ x : E, Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I) * (yukawaKernel lam x : ℂ)) =
      ∫ x : E, Complex.exp (-(⟪x, ω⟫_ℝ * Complex.I)) • (yukawaKernel lam x : ℂ) :=
    integral_congr_ae (.of_forall fun _ ↦ by simp [smul_eq_mul])
  rw [h1, TauCeti.integral_exp_smul_eq_fourier, fourier_yukawaKernel hlam]
  congr 2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * π)),
    mul_pow, inv_pow]
  field_simp [pi_ne_zero]
  ring

/-- Fourier transform of a Yukawa convolution `G_λ ⋆ g` for integrable complex-vector-valued `g`:
`𝓕 (G_λ ⋆ g) w = (4 π² ‖w‖² + λ²)⁻¹ • 𝓕 g w`. -/
theorem fourier_yukawaConv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {lam : ℝ} (hlam : 0 < lam) {g : E → F}
    (hg : Integrable g) (w : E) :
    𝓕 (yukawaConv lam g) w =
      ((4 * π ^ 2 * ‖w‖ ^ 2 + lam ^ 2 : ℝ)⁻¹ : ℂ) • 𝓕 g w := by
  have hconv : yukawaConv lam g =
      (fun x : E ↦ (yukawaKernel lam x : ℂ)) ⋆[ContinuousLinearMap.lsmul ℂ ℂ] g := by
    ext x
    rw [yukawaConv_eq_sub, convolution_def]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp [ContinuousLinearMap.lsmul_apply, Complex.coe_smul]
  have hK : Integrable (fun x : E ↦ (yukawaKernel lam x : ℂ)) :=
    (integrable_yukawaKernel (E := E) hlam).ofReal
  rw [hconv, Real.fourier_smul_convolution_eq hK hg w, fourier_yukawaKernel hlam w]

/-- Fourier transform of a real Yukawa convolution `G_λ ⋆ g` for integrable `g : E → ℝ`. -/
theorem fourier_yukawaConv_real {lam : ℝ} (hlam : 0 < lam) {g : E → ℝ} (hg : Integrable g)
    (w : E) :
    𝓕 (fun x : E ↦ (yukawaConv (F := ℝ) lam g x : ℂ)) w =
      ((4 * π ^ 2 * ‖w‖ ^ 2 + lam ^ 2 : ℝ)⁻¹ : ℂ) * 𝓕 (fun x : E ↦ (g x : ℂ)) w := by
  have hcongr : (fun x : E ↦ (yukawaConv (F := ℝ) lam g x : ℂ)) =
      yukawaConv (F := ℂ) lam (fun x : E ↦ (g x : ℂ)) := by
    ext x
    rw [yukawaConv_def, yukawaConv_def, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp [smul_eq_mul]
  rw [hcongr, fourier_yukawaConv hlam hg.ofReal w, smul_eq_mul]

/-- Angular-frequency Fourier multiplier identity for a real Yukawa convolution `G_λ ⋆ g`:
`∫ e^{-i ⟪x, ω⟫} (G_λ ⋆ g)(x) dx = (‖ω‖² + λ²)⁻¹ ∫ e^{-i ⟪x, ω⟫} g(x) dx`. -/
theorem integral_cexp_neg_inner_mul_yukawaConv {lam : ℝ} (hlam : 0 < lam) {g : E → ℝ}
    (hg : Integrable g) (ω : E) :
    ∫ x : E, Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I) *
        (yukawaConv (F := ℝ) lam g x : ℂ) =
      ((‖ω‖ ^ 2 + lam ^ 2 : ℝ)⁻¹ : ℂ) *
        ∫ x : E, Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I) * (g x : ℂ) := by
  have hL : (∫ x : E, Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I) *
        (yukawaConv (F := ℝ) lam g x : ℂ)) =
      𝓕 (fun x : E ↦ (yukawaConv (F := ℝ) lam g x : ℂ)) ((2 * π)⁻¹ • ω) := by
    rw [← TauCeti.integral_exp_smul_eq_fourier]
    refine integral_congr_ae (.of_forall fun _ ↦ ?_)
    simp [smul_eq_mul]
  have hR : (∫ x : E, Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I) * (g x : ℂ)) =
      𝓕 (fun x : E ↦ (g x : ℂ)) ((2 * π)⁻¹ • ω) := by
    rw [← TauCeti.integral_exp_smul_eq_fourier]
    refine integral_congr_ae (.of_forall fun _ ↦ ?_)
    simp [smul_eq_mul]
  rw [hL, hR, fourier_yukawaConv_real hlam hg]
  congr 3
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * π)),
    mul_pow, inv_pow]
  field_simp [pi_ne_zero]
  ring

/-- **Whole-space fundamental solution identity for the Yukawa kernel without compact support**:
for any $C^2$ function $\varphi : E \to F$ with bounded values, first Fr\'echet derivative, and
second Fr\'echet derivative, and any $\lambda > 0$,
`yukawaConv lam (fun y ↦ -Δ φ y + lam ^ 2 • φ y) x = φ x`. -/
theorem yukawaConv_neg_laplacian_add_of_bdd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {lam M₀ M₁ M₂ : ℝ} (hlam : 0 < lam) {φ : E → F}
    (hφ : ContDiff ℝ 2 φ) (hφ₀ : ∀ y, ‖φ y‖ ≤ M₀)
    (hφ₁ : ∀ y, ‖fderiv ℝ φ y‖ ≤ M₁) (hφ₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ M₂)
    (x : E) :
    yukawaConv lam (fun y ↦ -Δ φ y + lam ^ 2 • φ y) x = φ x := by
  set C₂ : ℝ := (Module.finrank ℝ E : ℝ) * M₂
  have hC₂ : ∀ y, ‖Δ φ y‖ ≤ C₂ := fun y ↦
    (norm_laplacian_le φ y).trans (mul_le_mul_of_nonneg_left (hφ₂ y) (Nat.cast_nonneg _))
  set g : E → F := fun y ↦ -Δ φ y + lam ^ 2 • φ y
  have hg_cont : Continuous g :=
    hφ.continuous_laplacian.neg.add (continuous_const.smul hφ.continuous)
  have hg_bdd : ∀ᵐ y, ‖g y‖ ≤ C₂ + lam ^ 2 * M₀ := ae_of_all _ fun y ↦ by
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (sq_nonneg lam)]
    exact add_le_add (hC₂ y) (mul_le_mul_of_nonneg_left (hφ₀ y) (sq_nonneg lam))
  rw [yukawaConv_eq_integral_heatKernel_convolution hlam hg_cont.aestronglyMeasurable hg_bdd x]
  set h₀ : ℝ → F := fun t ↦ -(Real.exp (-lam ^ 2 * t) • (heatKernel t ⋆ φ) x)
  set h : ℝ → F := fun t ↦ if t = 0 then -φ x else h₀ t
  have hzero : Tendsto h₀ (𝓝[>] 0) (𝓝 (-φ x)) := by
    have ht1 : Tendsto (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t)) :=
        continuous_exp.comp (continuous_const.mul continuous_id)
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun t : ℝ ↦ (heatKernel t ⋆ φ) x) (𝓝[>] 0) (𝓝 (φ x)) :=
      (tendsto_heatKernel_convolution hφ.continuous.aestronglyMeasurable (ae_of_all _ hφ₀)
        hφ.continuous.continuousAt).comp (tendsto_id.prodMk tendsto_const_nhds)
    simpa [h₀] using (ht1.smul ht2).neg
  have hcont : ContinuousWithinAt h (Ici 0) 0 := by
    have hIci : Ici (0 : ℝ) = Ioi 0 ∪ {0} := by
      ext s; simp [le_iff_lt_or_eq, eq_comm]
    rw [ContinuousWithinAt, show h 0 = -φ x by simp [h], hIci, nhdsWithin_union,
      nhdsWithin_singleton]
    refine Tendsto.sup ?_ (tendsto_pure_left.2 fun s hs ↦ by simpa [h] using mem_of_mem_nhds hs)
    exact hzero.congr' (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ by simp [h, ht.ne'])
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt h (Real.exp (-lam ^ 2 * t) • (heatKernel t ⋆ g) x) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam ^ 2 * s))
        (-lam ^ 2 * Real.exp (-lam ^ 2 * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-lam ^ 2)).exp
    have h2 : HasDerivAt (fun s : ℝ ↦ (heatKernel s ⋆ φ) x) ((heatKernel t ⋆ Δ φ) x) t := by
      have hcau := hasDerivAt_heatCauchyPotential hφ hφ₀ hφ₁ hφ₂ ht x
      rw [heatCauchyPotential_eq_convolution (Δ φ) ht x] at hcau
      exact hcau.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦
          (heatCauchyPotential_eq_convolution φ hs x).symm)
    have hprod := (h1.smul h2).neg
    have hlin : (heatKernel t ⋆ g) x =
        -(heatKernel t ⋆ Δ φ) x + lam ^ 2 • (heatKernel t ⋆ φ) x := by
      have hI1 : Integrable (fun z : E ↦ heatKernel t z • (-Δ φ (x - z))) volume := by
        refine ((integrable_heatKernel ht).mul_const C₂).mono'
          (((contDiff_heatKernel t (k := 0)).continuous.aestronglyMeasurable).smul
            (hφ.continuous_laplacian.neg.aestronglyMeasurable.comp_quasiMeasurePreserving
              (quasiMeasurePreserving_sub_left_of_right_invariant volume x)))
          (ae_of_all _ fun z ↦ by
            rw [norm_smul, Real.norm_of_nonneg (heatKernel_pos ht z).le, norm_neg]
            exact mul_le_mul_of_nonneg_left (hC₂ _) (heatKernel_pos ht z).le)
      have hI2 : Integrable (fun z : E ↦ heatKernel t z • (lam ^ 2 • φ (x - z))) volume := by
        refine ((integrable_heatKernel ht).mul_const (lam ^ 2 * M₀)).mono'
          (((contDiff_heatKernel t (k := 0)).continuous.aestronglyMeasurable).smul
            ((continuous_const.smul hφ.continuous).aestronglyMeasurable.comp_quasiMeasurePreserving
              (quasiMeasurePreserving_sub_left_of_right_invariant volume x)))
          (ae_of_all _ fun z ↦ by
            rw [norm_smul, Real.norm_of_nonneg (heatKernel_pos ht z).le, norm_smul,
              Real.norm_of_nonneg (sq_nonneg lam)]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hφ₀ _) (sq_nonneg lam))
              (heatKernel_pos ht z).le)
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, g, smul_add]
      rw [integral_add hI1 hI2]
      simp_rw [smul_neg, integral_neg, smul_comm (heatKernel t _) (lam ^ 2), integral_smul]
    have heq_ev : h =ᶠ[𝓝 t] h₀ :=
      Filter.mem_of_superset (isOpen_Ioi.mem_nhds ht) fun s (hs : 0 < s) ↦ by simp [h, hs.ne']
    refine (hprod.congr_of_eventuallyEq heq_ev).congr_deriv ?_
    rw [hlin, smul_add, smul_neg, smul_smul, neg_add]
    congr 1
    rw [← neg_smul, neg_mul, neg_neg, mul_comm]
  have hinf : Tendsto h atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) * M₀) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      simp only [h, ht.ne', ↓reduceIte, h₀, norm_neg, norm_smul,
        Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (norm_heatKernel_convolution_le ht (ae_of_all _ hφ₀) x)
        (exp_pos _).le
    · have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (sq_pos_of_pos hlam)))
      simpa using hexp0.mul_const M₀
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) • (heatKernel t ⋆ g) x)
      (Ioi 0) volume := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hlam)) 0).mul_const
      (C₂ + lam ^ 2 * M₀)).mono' ?_ ?_
    · have hsm : ContinuousOn (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) • (heatKernel t ⋆ g) x)
          (Ioi 0) := fun t ht ↦ by
        have hd := hasDerivAt_heatKernel_convolution ht hg_bdd x
        exact ((continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.smul
          hd.continuousAt).continuousWithinAt
      exact hsm.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (norm_heatKernel_convolution_le ht hg_bdd x) (exp_pos _).le
  simpa [h] using integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hinf

end Fourier

/-! ### Explicit 3D Gradient and Pole Singularity -/

section GradientThree

/-- Explicit Fréchet derivative of the 3D Yukawa kernel away from `0`. -/
theorem hasFDerivAt_yukawaKernel_three {lam : ℝ} (hlam : 0 < lam)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    HasFDerivAt (yukawaKernel lam)
      ((-((1 + lam * ‖u‖) * Real.exp (-lam * ‖u‖) / (4 * π * ‖u‖ ^ 3))) • innerSL ℝ u) u := by
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hev : (fun y : EuclideanSpace ℝ (Fin 3) ↦
      Real.exp (-lam * ‖y‖) / (4 * π * ‖y‖)) =ᶠ[𝓝 u] yukawaKernel lam := by
    filter_upwards [eventually_ne_nhds hu] with y hy
    exact (yukawaKernel_three hlam hy).symm
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) (‖u‖⁻¹ • innerSL ℝ u) u :=
    TauCeti.hasFDerivAt_norm_of_ne hu
  have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-lam * r)) (-lam * Real.exp (-lam * ‖u‖)) ‖u‖ := by
    simpa [mul_comm] using ((hasDerivAt_id ‖u‖).const_mul (-lam)).exp
  have hden : HasDerivAt (fun r : ℝ ↦ 4 * π * r) (4 * π) ‖u‖ := by
    simpa using (hasDerivAt_id ‖u‖).const_mul (4 * π)
  have hrad : HasDerivAt (fun r : ℝ ↦ Real.exp (-lam * r) / (4 * π * r))
      (-((1 + lam * ‖u‖) * Real.exp (-lam * ‖u‖) / (4 * π * ‖u‖ ^ 2))) ‖u‖ := by
    refine (hexp.div hden (mul_pos (by positivity : (0 : ℝ) < 4 * π) hu0).ne').congr_deriv ?_
    field_simp [hu0.ne', pi_ne_zero]
    ring
  refine ((hrad.comp_hasFDerivAt u hnorm).congr_of_eventuallyEq hev.symm).congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  field_simp [hu0.ne', pi_ne_zero]

/-- Explicit gradient assertion `HasGradientAt` for the 3D Yukawa kernel away from `0`. -/
theorem hasGradientAt_yukawaKernel_three {lam : ℝ} (hlam : 0 < lam)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    HasGradientAt (yukawaKernel lam)
      (-((1 + lam * ‖u‖) * Real.exp (-lam * ‖u‖) / (4 * π * ‖u‖ ^ 3)) • u) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_yukawaKernel_three hlam hu).congr_fderiv ?_
  ext v
  simp [innerSL_apply_apply]

/-- Explicit 3D gradient of the Yukawa kernel for `0 < λ` and `u ≠ 0`:
`∇ G_λ^{(3)}(u) = -((1 + λ ‖u‖) e^{-λ ‖u‖} / (4 π ‖u‖³)) u`. -/
theorem gradient_yukawaKernel_three {lam : ℝ} (hlam : 0 < lam)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    ∇ (yukawaKernel lam) u =
      -((1 + lam * ‖u‖) * Real.exp (-lam * ‖u‖) / (4 * π * ‖u‖ ^ 3)) • u :=
  (hasGradientAt_yukawaKernel_three hlam hu).gradient

/-- Magnitude of the 3D Yukawa kernel gradient away from `0`. -/
theorem norm_gradient_yukawaKernel_three {lam : ℝ} (hlam : 0 < lam)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    ‖∇ (yukawaKernel lam) u‖ =
      (1 + lam * ‖u‖) * Real.exp (-lam * ‖u‖) / (4 * π * ‖u‖ ^ 2) := by
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hnum : 0 ≤ (1 + lam * ‖u‖) * Real.exp (-lam * ‖u‖) / (4 * π * ‖u‖ ^ 3) := by positivity
  rw [gradient_yukawaKernel_three hlam hu, norm_smul, norm_neg, Real.norm_of_nonneg hnum]
  field_simp [hu0.ne', pi_ne_zero]

/-- The 3D Yukawa kernel is not differentiable at the origin because it blows up as `u → 0`. -/
theorem not_differentiableAt_yukawaKernel_three_zero {lam : ℝ} (hlam : 0 < lam) :
    ¬DifferentiableAt ℝ (yukawaKernel lam) (0 : EuclideanSpace ℝ (Fin 3)) := by
  intro h
  have hlim : Tendsto (yukawaKernel lam) (𝓝[≠] (0 : EuclideanSpace ℝ (Fin 3)))
      (𝓝 (yukawaKernel lam (0 : EuclideanSpace ℝ (Fin 3)))) :=
    h.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hinv : Tendsto (fun u : EuclideanSpace ℝ (Fin 3) ↦ (4 * π * ‖u‖)⁻¹)
      (𝓝[≠] (0 : EuclideanSpace ℝ (Fin 3))) atTop := by
    have h4π : Tendsto (fun u : EuclideanSpace ℝ (Fin 3) ↦ 4 * π * ‖u‖)
        (𝓝[≠] (0 : EuclideanSpace ℝ (Fin 3))) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_const.mul continuous_norm).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds |>.trans_eq (by simp),
         eventually_nhdsWithin_of_forall fun u (hu : u ≠ 0) ↦
           mul_pos (by positivity) (norm_pos_iff.mpr hu)⟩
    exact tendsto_inv_nhdsGT_zero.comp h4π
  have hexp : Tendsto (fun u : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-lam * ‖u‖))
      (𝓝[≠] (0 : EuclideanSpace ℝ (Fin 3))) (𝓝 1) := by
    have hc : Continuous (fun u : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-lam * ‖u‖)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_norm)
    have hat : ContinuousAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-lam * ‖u‖)) 0 :=
      hc.continuousAt
    simpa using hat.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have htop : Tendsto (yukawaKernel lam) (𝓝[≠] (0 : EuclideanSpace ℝ (Fin 3))) atTop := by
    have hmul : Tendsto (fun u : EuclideanSpace ℝ (Fin 3) ↦
        Real.exp (-lam * ‖u‖) / (4 * π * ‖u‖))
        (𝓝[≠] (0 : EuclideanSpace ℝ (Fin 3))) atTop := by
      simp_rw [div_eq_mul_inv]
      exact Tendsto.pos_mul_atTop zero_lt_one hexp hinv
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (yukawaKernel_three hlam hu).symm
  exact not_tendsto_atTop_of_tendsto_nhds hlim htop

end GradientThree

end CoulombEigenfunction
