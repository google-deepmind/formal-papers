/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.RobinHalfLine

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Inverse Robin Fourier Transform and Half-Line Spectral Expansion

We define the inverse Robin Fourier transform on $(0, \infty)$,
$$
\mathcal{F}_\alpha^{-1} F(x)
= \int_0^\infty \frac{2}{\pi(\alpha^2 + k^2)} F(k) K_\alpha(k, x)\,dk,
$$
prove its spatial differentiation identity and Riemann--Lebesgue decay as $x \to -\infty$, and
establish the half-line inversion and spectral expansion theorems on $(-\infty, 0]$:
* for $\alpha > 0$: $u(x) = \mathcal{F}_\alpha^{-1}(\mathcal{F}_\alpha u)(x)$;
* for $\alpha < 0$: $u(x) = \mathcal{F}_\alpha^{-1}(\mathcal{F}_\alpha u)(x) +
  c_\alpha(u) e^{-\alpha x}$.

## Main declarations

* `Fourier.robinInvTransform`, `Fourier.robinInvTransform_def`: the inverse Robin transform over
  $(0, \infty)$.
* `Fourier.hasDerivAt_robinInvTransform_add_mul`: differentiation identity
  $(\mathcal{F}_\alpha^{-1} F)'(x_0) + \alpha (\mathcal{F}_\alpha^{-1} F)(x_0) =
  -\frac{2}{\pi} \int_0^\infty F(k) \sin(k x_0)\,dk$.
* `Fourier.tendsto_robinInvTransform_atBot`: Riemann--Lebesgue decay
  $\lim_{x \to -\infty} \mathcal{F}_\alpha^{-1} F(x) = 0$.
* `Fourier.robinInvTransform_robinTransform_of_pos`: pure continuous-spectrum inversion on
  $(-\infty, 0]$ for $\alpha > 0$.
* `Fourier.robinSpectralExpansion_of_neg`: full continuous-plus-bound-state spectral expansion on
  $(-\infty, 0]$ for $\alpha < 0$.

## References

* Georgia R. Weatherley, Adrianne L. Jenner, Michael C. Dallaston, *Invading and receding
  travelling waves of the Fisher-KPP equation with a mass-conserving, moving boundary*,
  arXiv:2607.02779 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set Filter Topology
open scoped Real FourierTransform

namespace Fourier

section RobinInversion

/-- The inverse Robin Fourier transform on $(0, \infty)$, defined by
$$
\mathcal{F}_\alpha^{-1} F(x)
= \int_0^\infty \frac{2}{\pi(\alpha^2 + k^2)} F(k) K_\alpha(k, x)\,dk.
$$ -/
noncomputable def robinInvTransform (α : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ k in Ioi (0 : ℝ), (2 / (π * (α ^ 2 + k ^ 2))) * F k * robinKernel α k x

/-- Unfolded definition of `robinInvTransform`. -/
theorem robinInvTransform_def (α : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    robinInvTransform α F x =
      ∫ k in Ioi (0 : ℝ), (2 / (π * (α ^ 2 + k ^ 2))) * F k * robinKernel α k x := by rfl

private lemma two_mul_I_mul_sin (θ : ℝ) :
    (2 * Complex.I) * (Real.sin θ : ℂ) =
      Complex.exp (↑θ * Complex.I) - Complex.exp (↑(-θ) * Complex.I) := by
  rw [Complex.ofReal_sin, Complex.sin, Complex.ofReal_neg]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have heq : (-(↑θ : ℂ) * Complex.I) = -(↑θ * Complex.I) := by ring
  rw [heq]
  calc (2 * Complex.I) *
        ((Complex.exp (-(↑θ * Complex.I)) - Complex.exp (↑θ * Complex.I)) * Complex.I / 2)
      = (Complex.exp (-(↑θ * Complex.I)) - Complex.exp (↑θ * Complex.I)) * Complex.I ^ 2 := by
        ring
    _ = Complex.exp (↑θ * Complex.I) - Complex.exp (-(↑θ * Complex.I)) := by rw [hI2]; ring

/-- Odd extension of a function `g : ℝ → ℝ` from `(-∞, 0]` to `ℝ`, vanishing at `0`. -/
private noncomputable def oddExtNeg (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < 0 then g x else if 0 < x then -g (-x) else 0

private theorem oddExtNeg_of_neg (g : ℝ → ℝ) {x : ℝ} (hx : x < 0) :
    oddExtNeg g x = g x := by
  simp [oddExtNeg, hx]

private theorem oddExtNeg_of_pos (g : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    oddExtNeg g x = -g (-x) := by
  simp [oddExtNeg, hx, not_lt.mpr hx.le]

private theorem integrableOn_comp_neg_Ioi_of_Iic {g : ℝ → ℝ} (hg : IntegrableOn g (Iic 0)) :
    IntegrableOn (fun x ↦ g (-x)) (Ioi 0) := by
  have hm : MeasurableEmbedding (fun x : ℝ ↦ -x) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hsub : IntegrableOn (fun x ↦ g (-x)) (Ici 0) := by
    have hg' := hg
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ), hm.integrableOn_map_iff] at hg'
    simpa only [Function.comp_def, neg_preimage, neg_Iic, neg_zero] using hg'
  exact hsub.mono_set Ioi_subset_Ici_self

private theorem integrable_oddExtNeg {g : ℝ → ℝ} (hg : IntegrableOn g (Iic 0)) :
    Integrable (oddExtNeg g) := by
  have hleft : IntegrableOn (oddExtNeg g) (Iic 0) := by
    refine hg.congr_fun_ae ?_
    have hne : ∀ᵐ x ∂volume.restrict (Iic (0 : ℝ)), x ≠ 0 :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    filter_upwards [ae_restrict_mem measurableSet_Iic, hne] with x hx hx0
    exact (oddExtNeg_of_neg g (lt_of_le_of_ne hx hx0)).symm
  have hright : IntegrableOn (oddExtNeg g) (Ioi 0) := by
    refine ((integrableOn_comp_neg_Ioi_of_Iic hg).neg.congr_fun ?_ measurableSet_Ioi)
    intro x hx
    exact (oddExtNeg_of_pos g hx).symm
  have hunion : (Iic (0 : ℝ)) ∪ Ioi 0 = univ := Iic_union_Ioi
  rw [← integrableOn_univ, ← hunion]
  exact hleft.union hright

/-- Complex Fourier transform of the odd extension `oddExtNeg g` equals `-2 * I` times the
negative-half-line sine transform. -/
private theorem fourier_oddExtNeg_eq {g : ℝ → ℝ} (hg : IntegrableOn g (Iic 0)) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (oddExtNeg g x : ℂ)) ξ =
      (-2 * Complex.I) * ∫ x in Iic (0 : ℝ), ((g x * Real.sin (2 * π * ξ * x) : ℝ) : ℂ) := by
  have hint_c : Integrable (fun x : ℝ ↦ (oddExtNeg g x : ℂ)) :=
    (integrable_oddExtNeg hg).ofReal
  have hexp_int : Integrable (fun x : ℝ ↦
      Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * (oddExtNeg g x : ℂ)) := by
    refine Integrable.mono' hint_c.norm ?_ ?_
    · have hcont : Continuous fun x : ℝ ↦ Complex.exp (↑(-2 * π * x * ξ) * Complex.I) := by
        fun_prop
      exact hcont.aestronglyMeasurable.mul hint_c.aestronglyMeasurable
    · filter_upwards with x
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp_rw [smul_eq_mul]
  rw [← integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hexp_int, compl_Iic]
  have hright : ∫ x in Ioi (0 : ℝ),
      Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * (oddExtNeg g x : ℂ) =
      ∫ y in Iic (0 : ℝ),
        -Complex.exp (↑(2 * π * y * ξ) * Complex.I) * (g y : ℂ) := by
    have hcongr : ∫ x in Ioi (0 : ℝ),
        Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * (oddExtNeg g x : ℂ) =
        ∫ x in Ioi (0 : ℝ),
          -Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * (g (-x) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      rw [oddExtNeg_of_pos g hx, Complex.ofReal_neg]
      ring
    rw [hcongr]
    have hneg := integral_comp_neg_Ioi (c := (0 : ℝ))
      (f := fun y ↦ -Complex.exp (↑(2 * π * y * ξ) * Complex.I) * (g y : ℂ))
    simp only [neg_zero] at hneg
    rw [← hneg]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    congr 2
    ring_nf
  have hleft : ∫ x in Iic (0 : ℝ),
      Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * (oddExtNeg g x : ℂ) =
      ∫ y in Iic (0 : ℝ),
        Complex.exp (↑(-2 * π * y * ξ) * Complex.I) * (g y : ℂ) := by
    rw [integral_Iic_eq_integral_Iio, integral_Iic_eq_integral_Iio]
    refine setIntegral_congr_fun measurableSet_Iio fun x hx ↦ ?_
    rw [oddExtNeg_of_neg g hx]
  rw [hleft, hright]
  have hgn : IntegrableOn (fun y : ℝ ↦ ‖(g y : ℂ)‖) (Iic 0) := by
    have h1 : Integrable (fun y : ℝ ↦ (g y : ℂ)) (volume.restrict (Iic 0)) := hg.ofReal
    exact h1.norm
  have hint_l : IntegrableOn (fun y : ℝ ↦
      Complex.exp (↑(-2 * π * y * ξ) * Complex.I) * (g y : ℂ)) (Iic 0) := by
    refine Integrable.mono' hgn ?_ ?_
    · exact ((by fun_prop : Continuous fun y : ℝ ↦
        Complex.exp (↑(-2 * π * y * ξ) * Complex.I)).aestronglyMeasurable).mul
        hg.ofReal.aestronglyMeasurable
    · filter_upwards with y
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hint_r : IntegrableOn (fun y : ℝ ↦
      -Complex.exp (↑(2 * π * y * ξ) * Complex.I) * (g y : ℂ)) (Iic 0) := by
    refine Integrable.mono' hgn ?_ ?_
    · exact ((by fun_prop : Continuous fun y : ℝ ↦
        -Complex.exp (↑(2 * π * y * ξ) * Complex.I)).aestronglyMeasurable).mul
        hg.ofReal.aestronglyMeasurable
    · filter_upwards with y
      rw [norm_mul, norm_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [← integral_add hint_l hint_r, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Iic fun y _ ↦ ?_
  have hmul := two_mul_I_mul_sin (2 * π * ξ * y)
  have harg0 : -(2 * π * ξ * y) = -2 * π * ξ * y := by ring
  rw [harg0] at hmul
  have harg1 : (↑(-2 * π * y * ξ) : ℂ) * Complex.I = ↑(-2 * π * ξ * y) * Complex.I := by
    push_cast; ring
  have harg2 : (↑(2 * π * y * ξ) : ℂ) * Complex.I = ↑(2 * π * ξ * y) * Complex.I := by
    push_cast; ring
  rw [harg1, harg2]
  calc Complex.exp (↑(-2 * π * ξ * y) * Complex.I) * (g y : ℂ) +
        -Complex.exp (↑(2 * π * ξ * y) * Complex.I) * (g y : ℂ)
      = -(Complex.exp (↑(2 * π * ξ * y) * Complex.I) -
          Complex.exp (↑(-2 * π * ξ * y) * Complex.I)) * (g y : ℂ) := by ring
    _ = -((2 * Complex.I) * (Real.sin (2 * π * ξ * y) : ℂ)) * (g y : ℂ) := by rw [hmul]
    _ = -2 * Complex.I * ↑(g y * Real.sin (2 * π * ξ * y)) := by
        rw [Complex.ofReal_mul]; ring

/-- **Sine Fourier inversion on the negative half-line** derived from Mathlib's
`MeasureTheory.Integrable.fourierInv_fourier_eq`. -/
private theorem sine_fourier_inversion_Iic {g : ℝ → ℝ}
    (hg : IntegrableOn g (Iic 0))
    (hS : IntegrableOn (fun k ↦ ∫ y in Iic (0 : ℝ), g y * Real.sin (k * y)) (Ioi 0))
    {x : ℝ} (hx : x < 0) (hcont : ContinuousAt g x) :
    (2 / π) * ∫ k in Ioi (0 : ℝ),
      (∫ y in Iic (0 : ℝ), g y * Real.sin (k * y)) * Real.sin (k * x) = g x := by
  let S : ℝ → ℝ := fun k ↦ ∫ y in Iic (0 : ℝ), g y * Real.sin (k * y)
  have hS_neg : ∀ k : ℝ, S (-k) = -S k := by
    intro k
    simp only [S, neg_mul, Real.sin_neg, mul_neg, integral_neg]
  have hF_eq : ∀ ξ : ℝ,
      𝓕 (fun y : ℝ ↦ (oddExtNeg g y : ℂ)) ξ = (-2 * Complex.I) * (S (2 * π * ξ) : ℂ) := by
    intro ξ
    have h := fourier_oddExtNeg_eq hg ξ
    have hcast : (∫ y in Iic (0 : ℝ), ((g y * Real.sin (2 * π * ξ * y) : ℝ) : ℂ)) =
        (S (2 * π * ξ) : ℂ) := integral_ofReal
    rw [h, hcast]
  have hint_g : Integrable (fun y : ℝ ↦ (oddExtNeg g y : ℂ)) :=
    (integrable_oddExtNeg hg).ofReal
  have hS_int_Iic : IntegrableOn S (Iic 0) := by
    have heq : S = fun k ↦ -(S (-k)) := funext fun k ↦ by rw [hS_neg, neg_neg]
    have hcomp : IntegrableOn (fun k ↦ S (-k)) (Iic 0) := by
      have hm : MeasurableEmbedding (fun k : ℝ ↦ -k) :=
        (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
      rw [← Measure.map_neg_eq_self (volume : Measure ℝ), hm.integrableOn_map_iff]
      simp only [Function.comp_def, neg_preimage, neg_Iic, neg_zero, neg_neg]
      exact (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hS
    rw [heq]
    exact hcomp.neg
  have hS_int : Integrable S := by
    rw [← integrableOn_univ, ← Iic_union_Ioi]
    exact hS_int_Iic.union hS
  have hF_int : Integrable (𝓕 (fun y : ℝ ↦ (oddExtNeg g y : ℂ))) := by
    have hfun : 𝓕 (fun y : ℝ ↦ (oddExtNeg g y : ℂ)) =
        fun ξ ↦ (-2 * Complex.I) * (S (2 * π * ξ) : ℂ) := funext hF_eq
    rw [hfun]
    have hS2 : Integrable (fun ξ : ℝ ↦ S (2 * π * ξ)) :=
      (integrable_comp_mul_left_iff S (by positivity : (2 * π : ℝ) ≠ 0)).mpr hS_int
    exact hS2.ofReal.const_mul (-2 * Complex.I)
  have hcont_odd : ContinuousAt (fun y : ℝ ↦ (oddExtNeg g y : ℂ)) x := by
    refine ContinuousAt.congr (Complex.continuous_ofReal.continuousAt.comp hcont) ?_
    filter_upwards [IsOpen.eventually_mem isOpen_Iio hx] with y hy
    simp only [Function.comp_apply, oddExtNeg_of_neg g hy]
  have hinv := hint_g.fourierInv_fourier_eq hF_int hcont_odd
  rw [oddExtNeg_of_neg g hx, Real.fourierInv_eq_fourier_neg] at hinv
  rw [Real.fourier_real_eq_integral_exp_smul] at hinv
  simp_rw [smul_eq_mul, hF_eq] at hinv
  have hintegrand : ∀ ξ : ℝ,
      Complex.exp (↑(-2 * π * ξ * (-x)) * Complex.I) * ((-2 * Complex.I) * (S (2 * π * ξ) : ℂ)) =
        (-2 * Complex.I) * Complex.exp (↑(2 * π * ξ * x) * Complex.I) * (S (2 * π * ξ) : ℂ) := by
    intro ξ
    have he : (↑(-2 * π * ξ * (-x)) : ℂ) * Complex.I = ↑(2 * π * ξ * x) * Complex.I := by
      push_cast; ring
    rw [he]
    ring
  simp_rw [hintegrand] at hinv
  have hsum_int : Integrable (fun ξ : ℝ ↦
      (-2 * Complex.I) * Complex.exp (↑(2 * π * ξ * x) * Complex.I) * (S (2 * π * ξ) : ℂ)) := by
    have hfun : (fun ξ : ℝ ↦
        (-2 * Complex.I) * Complex.exp (↑(2 * π * ξ * x) * Complex.I) * (S (2 * π * ξ) : ℂ)) =
        fun ξ ↦ Complex.exp (↑(2 * π * ξ * x) * Complex.I) *
          ((-2 * Complex.I) * (S (2 * π * ξ) : ℂ)) := funext fun ξ ↦ by ring
    rw [hfun]
    refine Integrable.mono' hF_int.norm ?_ ?_
    · have hc : Continuous fun ξ : ℝ ↦ Complex.exp (↑(2 * π * ξ * x) * Complex.I) := by
        fun_prop
      have hfm : AEStronglyMeasurable (fun ξ : ℝ ↦ (-2 * Complex.I) * (S (2 * π * ξ) : ℂ))
          volume := by
        have hF' := hF_int.aestronglyMeasurable
        simpa [funext hF_eq] using hF'
      exact hc.aestronglyMeasurable.mul hfm
    · filter_upwards with ξ
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hF_eq]
  have hsplit := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hsum_int
  rw [compl_Iic] at hsplit
  have hleft_eq : ∫ ξ in Iic (0 : ℝ),
      (-2 * Complex.I) * Complex.exp (↑(2 * π * ξ * x) * Complex.I) * (S (2 * π * ξ) : ℂ) =
      ∫ ξ in Ioi (0 : ℝ),
        -((-2 * Complex.I) * Complex.exp (↑(-2 * π * ξ * x) * Complex.I) *
          (S (2 * π * ξ) : ℂ)) := by
    have hneg := integral_comp_neg_Iic (c := (0 : ℝ))
      (f := fun ξ ↦ -((-2 * Complex.I) * Complex.exp (↑(-2 * π * ξ * x) * Complex.I) *
        (S (2 * π * ξ) : ℂ)))
    simp only [neg_zero] at hneg
    rw [← hneg]
    refine setIntegral_congr_fun measurableSet_Iic fun ξ _ ↦ ?_
    have harg : (↑(-2 * π * (-ξ) * x) : ℂ) * Complex.I = ↑(2 * π * ξ * x) * Complex.I := by
      push_cast; ring
    have hSarg : S (2 * π * (-ξ)) = -S (2 * π * ξ) := by
      rw [show 2 * π * (-ξ) = -(2 * π * ξ) by ring, hS_neg]
    rw [harg, hSarg, Complex.ofReal_neg]
    ring
  have hIoi_comb : (∫ ξ : ℝ,
      (-2 * Complex.I) * Complex.exp (↑(2 * π * ξ * x) * Complex.I) * (S (2 * π * ξ) : ℂ)) =
      (4 : ℂ) * ∫ ξ in Ioi (0 : ℝ), ((S (2 * π * ξ) * Real.sin (2 * π * ξ * x) : ℝ) : ℂ) := by
    rw [← hsplit, hleft_eq]
    have hint1 : IntegrableOn (fun ξ : ℝ ↦
        -((-2 * Complex.I) * Complex.exp (↑(-2 * π * ξ * x) * Complex.I) *
          (S (2 * π * ξ) : ℂ))) (Ioi 0) := by
      have hint_sub : IntegrableOn (fun ξ : ℝ ↦
          (-2 * Complex.I) * Complex.exp (↑(2 * π * ξ * x) * Complex.I) *
            (S (2 * π * ξ) : ℂ)) (Iic 0) := hsum_int.integrableOn
      have hcongr_neg : IntegrableOn (fun ξ : ℝ ↦
          -((-2 * Complex.I) * Complex.exp (↑(-2 * π * (-ξ) * x) * Complex.I) *
            (S (2 * π * (-ξ)) : ℂ))) (Iic 0) := by
        refine hint_sub.congr_fun (fun ξ _ ↦ ?_) measurableSet_Iic
        have harg : (↑(-2 * π * (-ξ) * x) : ℂ) * Complex.I = ↑(2 * π * ξ * x) * Complex.I := by
          push_cast; ring
        have hSarg : S (2 * π * (-ξ)) = -S (2 * π * ξ) := by
          rw [show 2 * π * (-ξ) = -(2 * π * ξ) by ring, hS_neg]
        rw [harg, hSarg, Complex.ofReal_neg]
        ring
      have hm : MeasurableEmbedding (fun ξ : ℝ ↦ -ξ) :=
        (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
      have hmap : IntegrableOn (fun ξ : ℝ ↦
          -((-2 * Complex.I) * Complex.exp (↑(-2 * π * ξ * x) * Complex.I) *
            (S (2 * π * ξ) : ℂ))) (Ici 0) := by
        rw [← Measure.map_neg_eq_self (volume : Measure ℝ), hm.integrableOn_map_iff] at hcongr_neg
        simpa only [Function.comp_def, neg_preimage, neg_Iic, neg_zero, neg_neg] using hcongr_neg
      exact hmap.mono_set Ioi_subset_Ici_self
    have hint2 : IntegrableOn (fun ξ : ℝ ↦
        (-2 * Complex.I) * Complex.exp (↑(2 * π * ξ * x) * Complex.I) *
          (S (2 * π * ξ) : ℂ)) (Ioi 0) := hsum_int.integrableOn
    rw [← integral_add hint1 hint2, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ ?_
    have hmul := two_mul_I_mul_sin (2 * π * ξ * x)
    have harg0 : -(2 * π * ξ * x) = -2 * π * ξ * x := by ring
    rw [harg0] at hmul
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc -((-2 * Complex.I) * Complex.exp (↑(-2 * π * ξ * x) * Complex.I) * (S (2 * π * ξ) : ℂ)) +
          (-2 * Complex.I) * Complex.exp (↑(2 * π * ξ * x) * Complex.I) * (S (2 * π * ξ) : ℂ)
        = (-2 * Complex.I) * (Complex.exp (↑(2 * π * ξ * x) * Complex.I) -
            Complex.exp (↑(-2 * π * ξ * x) * Complex.I)) * (S (2 * π * ξ) : ℂ) := by ring
      _ = (-2 * Complex.I) * ((2 * Complex.I) * (Real.sin (2 * π * ξ * x) : ℂ)) *
            (S (2 * π * ξ) : ℂ) := by rw [hmul]
      _ = (4 : ℂ) * ↑(S (2 * π * ξ) * Real.sin (2 * π * ξ * x)) := by
          rw [Complex.ofReal_mul]
          calc (-2 * Complex.I) * (2 * Complex.I * ↑(Real.sin (2 * π * ξ * x))) * ↑(S (2 * π * ξ))
              = -4 * (Complex.I ^ 2) * (↑(S (2 * π * ξ)) * ↑(Real.sin (2 * π * ξ * x))) := by
                ring
            _ = 4 * (↑(S (2 * π * ξ)) * ↑(Real.sin (2 * π * ξ * x))) := by rw [hI2]; ring
  rw [hIoi_comb] at hinv
  have hofR : ∫ ξ in Ioi (0 : ℝ), ((S (2 * π * ξ) * Real.sin (2 * π * ξ * x) : ℝ) : ℂ) =
      ((∫ ξ in Ioi (0 : ℝ), S (2 * π * ξ) * Real.sin (2 * π * ξ * x) : ℝ) : ℂ) :=
    integral_ofReal
  rw [hofR] at hinv
  have hre := congrArg Complex.re hinv
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hre
  have hscale : (4 : ℝ) * ∫ ξ in Ioi (0 : ℝ), S (2 * π * ξ) * Real.sin (2 * π * ξ * x) =
      (2 / π) * ∫ k in Ioi (0 : ℝ), S k * Real.sin (k * x) := by
    have hsub := integral_comp_mul_left_Ioi
      (fun k ↦ S k * Real.sin (k * x)) (0 : ℝ) (by positivity : (0 : ℝ) < 2 * π)
    rw [mul_zero] at hsub
    have hfun : (fun ξ : ℝ ↦ S (2 * π * ξ) * Real.sin (2 * π * ξ * x)) =
        fun ξ ↦ (fun k ↦ S k * Real.sin (k * x)) (2 * π * ξ) := rfl
    have hcomm : ∫ k in Ioi (0 : ℝ), S k * Real.sin (k * x) =
        ∫ k in Ioi (0 : ℝ), S k * Real.sin (x * k) := by
      congr 1; ext k; rw [mul_comm k x]
    rw [hfun, hsub, smul_eq_mul]
    rw [show ∫ k in Ioi (0 : ℝ), S k * Real.sin (k * x) =
        ∫ k in Ioi (0 : ℝ), S k * Real.sin (x * k) from hcomm]
    have hpi : π ≠ 0 := Real.pi_ne_zero
    rw [← mul_assoc]
    have hcoeff : (4 : ℝ) * (2 * π)⁻¹ = 2 / π := by
      field_simp [hpi]
      norm_num
    rw [hcoeff]
  rw [← hscale]
  exact hre

/-- Differentiating the inverse Robin transform with respect to `x` combined with `+ α`:
if `(|k| + |α|) |F k| / (α^2 + k^2)`, `|k| (|k| + |α|) |F k| / (α^2 + k^2)`, and `F` are
integrable on `(0, ∞)`, then `robinInvTransform α F` is differentiable at `x₀` and
$$
\frac{d}{dx}(\mathcal{F}_\alpha^{-1} F)(x_0) + \alpha (\mathcal{F}_\alpha^{-1} F)(x_0)
= -\frac{2}{\pi} \int_0^\infty F(k) \sin(k x_0)\,dk.
$$ -/
theorem hasDerivAt_robinInvTransform_add_mul {α : ℝ} {F : ℝ → ℝ}
    (hF0 : IntegrableOn (fun k ↦ (|k| + |α|) * |F k| / (α ^ 2 + k ^ 2)) (Ioi 0))
    (hF1 : IntegrableOn (fun k ↦ |k| * (|k| + |α|) * |F k| / (α ^ 2 + k ^ 2)) (Ioi 0))
    (hF2 : IntegrableOn F (Ioi 0))
    (x₀ : ℝ) :
    ∃ d : ℝ, HasDerivAt (robinInvTransform α F) d x₀ ∧
      d + α * robinInvTransform α F x₀ =
        -(2 / π) * ∫ k in Ioi (0 : ℝ), F k * Real.sin (k * x₀) := by
  let g : ℝ → ℝ → ℝ := fun x k ↦ (2 / (π * (α ^ 2 + k ^ 2))) * F k * robinKernel α k x
  let g' : ℝ → ℝ → ℝ := fun x k ↦
    (2 / (π * (α ^ 2 + k ^ 2))) * F k * (-k ^ 2 * Real.sin (k * x) - α * k * Real.cos (k * x))
  let bound : ℝ → ℝ := fun k ↦ (2 / π) * (|k| * (|k| + |α|) * |F k| / (α ^ 2 + k ^ 2))
  have hbound_int : IntegrableOn bound (Ioi 0) := hF1.const_mul (2 / π)
  have hpi : 0 < π := Real.pi_pos
  have hg_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (g x) (volume.restrict (Ioi 0)) := by
    refine Eventually.of_forall fun x ↦ ?_
    have hmF : AEStronglyMeasurable F (volume.restrict (Ioi 0)) := hF2.aestronglyMeasurable
    have hmc : AEStronglyMeasurable
        (fun k : ℝ ↦ (2 / (π * (α ^ 2 + k ^ 2))) * robinKernel α k x)
        (volume.restrict (Ioi 0)) := by
      have hc1 : Measurable fun k : ℝ ↦ 2 / (π * (α ^ 2 + k ^ 2)) := by fun_prop
      have hc2 : Continuous fun k : ℝ ↦ robinKernel α k x :=
        (continuous_robinKernel α).comp (continuous_id.prodMk continuous_const)
      exact (hc1.mul hc2.measurable).aestronglyMeasurable
    have heq : g x = fun k ↦ F k * ((2 / (π * (α ^ 2 + k ^ 2))) * robinKernel α k x) := by
      ext k; ring
    rw [heq]
    exact hmF.mul hmc
  have hg_int₀ : IntegrableOn (g x₀) (Ioi 0) := by
    refine (hF0.const_mul (2 / π)).mono' (hg_meas.self_of_nhds) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hk_pos : 0 < k := hk
    have hden : 0 < α ^ 2 + k ^ 2 := by positivity
    have hden' : 0 < π * (α ^ 2 + k ^ 2) := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hden']
    calc 2 / (π * (α ^ 2 + k ^ 2)) * |F k| * |robinKernel α k x₀|
        ≤ 2 / (π * (α ^ 2 + k ^ 2)) * |F k| * (|k| + |α|) := by
          gcongr
          exact abs_robinKernel_le α k x₀
      _ = 2 / π * ((|k| + |α|) * |F k| / (α ^ 2 + k ^ 2)) := by
          field_simp [hpi.ne', hden.ne']
  have hg'_meas : AEStronglyMeasurable (g' x₀) (volume.restrict (Ioi 0)) := by
    have hmF : AEStronglyMeasurable F (volume.restrict (Ioi 0)) := hF2.aestronglyMeasurable
    have hmc : Measurable fun k : ℝ ↦
        (2 / (π * (α ^ 2 + k ^ 2))) *
          (-k ^ 2 * Real.sin (k * x₀) - α * k * Real.cos (k * x₀)) := by
      fun_prop
    have heq : g' x₀ = fun k ↦ F k * ((2 / (π * (α ^ 2 + k ^ 2))) *
        (-k ^ 2 * Real.sin (k * x₀) - α * k * Real.cos (k * x₀))) := by
      ext k; ring
    rw [heq]
    exact hmF.mul hmc.aestronglyMeasurable
  have hg'_bound : ∀ᵐ k ∂(volume.restrict (Ioi 0)), ∀ x ∈ Metric.ball x₀ 1,
      ‖g' x k‖ ≤ bound k := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    intro x _
    have hk_pos : 0 < k := hk
    have hden : 0 < α ^ 2 + k ^ 2 := by positivity
    have hden' : 0 < π * (α ^ 2 + k ^ 2) := by positivity
    have hder := abs_deriv_robinKernel_le α k x
    rw [deriv_robinKernel] at hder
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hden']
    calc 2 / (π * (α ^ 2 + k ^ 2)) * |F k| *
          |-k ^ 2 * Real.sin (k * x) - α * k * Real.cos (k * x)|
        ≤ 2 / (π * (α ^ 2 + k ^ 2)) * |F k| * (|k| * (|k| + |α|)) := by
          gcongr
      _ = bound k := by
          simp only [bound]
          field_simp [hpi.ne', hden.ne']
  have hg_diff : ∀ᵐ k ∂(volume.restrict (Ioi 0)), ∀ x ∈ Metric.ball x₀ 1,
      HasDerivAt (fun y ↦ g y k) (g' x k) x := by
    filter_upwards with k x _
    exact (hasDerivAt_robinKernel α k x).const_mul ((2 / (π * (α ^ 2 + k ^ 2))) * F k)
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x₀ zero_lt_one) hg_meas hg_int₀ hg'_meas hg'_bound hbound_int hg_diff).2
  have hg'_int₀ : IntegrableOn (g' x₀) (Ioi 0) :=
    hbound_int.mono' hg'_meas (by
      filter_upwards [hg'_bound] with k hk
      exact hk x₀ (Metric.mem_ball_self zero_lt_one))
  refine ⟨∫ k in Ioi (0 : ℝ), g' x₀ k, hderiv, ?_⟩
  rw [robinInvTransform_def]
  change (∫ k in Ioi (0 : ℝ), g' x₀ k) + α * (∫ k in Ioi (0 : ℝ), g x₀ k) =
    -(2 / π) * ∫ k in Ioi (0 : ℝ), F k * Real.sin (k * x₀)
  rw [← integral_const_mul, ← integral_add hg'_int₀ (hg_int₀.const_mul α), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun k hk ↦ ?_
  have hk_pos : 0 < k := hk
  have hden_ne : α ^ 2 + k ^ 2 ≠ 0 := by positivity
  have hker := deriv_robinKernel_add_mul α k x₀
  rw [deriv_robinKernel] at hker
  dsimp only [g, g']
  calc (2 / (π * (α ^ 2 + k ^ 2))) * F k *
          (-k ^ 2 * Real.sin (k * x₀) - α * k * Real.cos (k * x₀)) +
        α * ((2 / (π * (α ^ 2 + k ^ 2))) * F k * robinKernel α k x₀)
      = (2 / (π * (α ^ 2 + k ^ 2))) * F k *
          ((-k ^ 2 * Real.sin (k * x₀) - α * k * Real.cos (k * x₀)) +
            α * robinKernel α k x₀) := by ring
    _ = (2 / (π * (α ^ 2 + k ^ 2))) * F k * (-(α ^ 2 + k ^ 2) * Real.sin (k * x₀)) := by
          rw [hker]
    _ = -(2 / π) * (F k * Real.sin (k * x₀)) := by
          field_simp [hpi.ne', hden_ne]

private lemma integrable_if_pos_robinCoeff {α : ℝ} {F w : ℝ → ℝ}
    (hFmeas : AEStronglyMeasurable F (volume.restrict (Ioi 0)))
    (hF0 : IntegrableOn (fun k ↦ (|k| + |α|) * |F k| / (α ^ 2 + k ^ 2)) (Ioi 0))
    (hwmeas : Measurable w) (hwbd : ∀ k > 0, |w k| ≤ |k| + |α|) :
    Integrable fun k : ℝ ↦
      if 0 < k then (2 / (π * (α ^ 2 + k ^ 2))) * F k * w k else 0 := by
  have hunion : Iic (0 : ℝ) ∪ Ioi (0 : ℝ) = univ := Iic_union_Ioi
  rw [← integrableOn_univ, ← hunion, integrableOn_union]
  refine ⟨?_, ?_⟩
  · refine (integrableOn_zero (s := Iic (0 : ℝ)) (μ := volume)).congr_fun ?_ measurableSet_Iic
    intro k hk
    simp [not_lt.mpr hk]
  · refine (hF0.const_mul (2 / π)).mono' ?_ ?_
    · have hc : Measurable fun k : ℝ ↦ (2 / (π * (α ^ 2 + k ^ 2))) * w k := by fun_prop
      have h1 : AEStronglyMeasurable
          (fun k ↦ (2 / (π * (α ^ 2 + k ^ 2))) * F k * w k) (volume.restrict (Ioi 0)) := by
        have heq : (fun k ↦ (2 / (π * (α ^ 2 + k ^ 2))) * F k * w k) =
            fun k ↦ ((2 / (π * (α ^ 2 + k ^ 2))) * w k) * F k := by ext k; ring
        rw [heq]
        exact hc.aestronglyMeasurable.mul hFmeas
      refine h1.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun k hk ↦ ?_)
      have hk_pos : 0 < k := hk
      simp [hk_pos]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      have hk_pos : 0 < k := hk
      have hpi : 0 < π := Real.pi_pos
      have hden : 0 < α ^ 2 + k ^ 2 := by positivity
      have hden' : 0 < π * (α ^ 2 + k ^ 2) := by positivity
      rw [Real.norm_eq_abs]
      simp only [hk_pos, ↓reduceIte]
      rw [abs_mul, abs_mul, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hden']
      calc 2 / (π * (α ^ 2 + k ^ 2)) * |F k| * |w k|
          ≤ 2 / (π * (α ^ 2 + k ^ 2)) * |F k| * (|k| + |α|) := by
            gcongr
            exact hwbd k hk_pos
        _ = 2 / π * ((|k| + |α|) * |F k| / (α ^ 2 + k ^ 2)) := by
            field_simp [hpi.ne', hden.ne']

private lemma tendsto_integral_real_mul_exp_atBot (g : ℝ → ℝ) :
    Tendsto (fun x : ℝ ↦ ∫ k : ℝ, (g k : ℂ) * Complex.exp (↑(k * x) * Complex.I))
      atBot (𝓝 0) := by
  have hrl := (Real.tendsto_integral_exp_smul_cocompact (fun k : ℝ ↦ (g k : ℂ))).comp
    ((tendsto_neg_atBot_atTop.atTop_div_const (by positivity : (0 : ℝ) < 2 * π)).mono_right
      atTop_le_cocompact)
  refine hrl.congr fun x ↦ ?_
  refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_comm]
  have harg : 2 * π * -(k * (-x / (2 * π))) = k * x := by
    field_simp [Real.pi_ne_zero]
  rw [harg]

/-- **Robin inverse transform vanishes at $-\infty$** via the Riemann--Lebesgue lemma whenever
$F$ is AE-measurable on $(0, \infty)$ and $(|k| + |\alpha|) |F(k)| / (\alpha^2 + k^2)$ is
integrable on $(0, \infty)$. -/
theorem tendsto_robinInvTransform_atBot {α : ℝ} {F : ℝ → ℝ}
    (hFmeas : AEStronglyMeasurable F (volume.restrict (Ioi 0)))
    (hF0 : IntegrableOn (fun k ↦ (|k| + |α|) * |F k| / (α ^ 2 + k ^ 2)) (Ioi 0)) :
    Tendsto (robinInvTransform α F) atBot (𝓝 0) := by
  let a : ℝ → ℝ := fun k ↦ if 0 < k then (2 / (π * (α ^ 2 + k ^ 2))) * F k * k else 0
  let b : ℝ → ℝ := fun k ↦ if 0 < k then (2 / (π * (α ^ 2 + k ^ 2))) * F k * α else 0
  have ha_int : Integrable a :=
    integrable_if_pos_robinCoeff hFmeas hF0 measurable_id fun k hk ↦ by
      rw [abs_of_pos hk]; exact le_add_of_nonneg_right (abs_nonneg α)
  have hb_int : Integrable b :=
    integrable_if_pos_robinCoeff hFmeas hF0 measurable_const fun k _ ↦
      le_add_of_nonneg_left (abs_nonneg k)
  have hint_cos : ∀ x : ℝ, Integrable (fun k : ℝ ↦ a k * Real.cos (k * x)) := by
    intro x
    have hm : AEStronglyMeasurable (fun k : ℝ ↦ a k * Real.cos (k * x)) volume :=
      ha_int.aestronglyMeasurable.mul
        (by fun_prop : Continuous fun k : ℝ ↦ Real.cos (k * x)).aestronglyMeasurable
    refine ha_int.norm.mono' hm ?_
    filter_upwards with k
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hint_sin : ∀ x : ℝ, Integrable (fun k : ℝ ↦ b k * Real.sin (k * x)) := by
    intro x
    have hm : AEStronglyMeasurable (fun k : ℝ ↦ b k * Real.sin (k * x)) volume :=
      hb_int.aestronglyMeasurable.mul
        (by fun_prop : Continuous fun k : ℝ ↦ Real.sin (k * x)).aestronglyMeasurable
    refine hb_int.norm.mono' hm ?_
    filter_upwards with k
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have ha_cos : Tendsto (fun x : ℝ ↦ ∫ k in Ioi (0 : ℝ), a k * Real.cos (k * x)) atBot (𝓝 0) := by
    have hre := Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_integral_real_mul_exp_atBot a)
    simp only [Complex.zero_re] at hre
    refine hre.congr fun x ↦ ?_
    rw [Function.comp_apply]
    have hint_c : Integrable (fun k : ℝ ↦ (a k : ℂ) * Complex.exp (↑(k * x) * Complex.I)) := by
      have hexp_c : Continuous fun k : ℝ ↦ Complex.exp (↑(k * x) * Complex.I) := by fun_prop
      have hm : AEStronglyMeasurable
          (fun k : ℝ ↦ (a k : ℂ) * Complex.exp (↑(k * x) * Complex.I)) volume :=
        (Complex.continuous_ofReal.comp_aestronglyMeasurable ha_int.aestronglyMeasurable).mul
          hexp_c.aestronglyMeasurable
      refine ha_int.norm.mono' hm ?_
      filter_upwards with k
      rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hre_int := Complex.reCLM.integral_comp_comm hint_c
    simp_rw [Complex.reCLM_apply] at hre_int
    have heq_re : (fun k : ℝ ↦ ((a k : ℂ) * Complex.exp (↑(k * x) * Complex.I)).re) =
        fun k : ℝ ↦ a k * Real.cos (k * x) := by
      ext k
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
      simp
    have hzero : ∫ k in Iic (0 : ℝ), a k * Real.cos (k * x) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun k hk ↦ ?_
      simp [a, not_lt.mpr hk]
    rw [← hre_int, heq_re, ← integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) (hint_cos x),
      compl_Iic, hzero, zero_add]
  have hb_sin : Tendsto (fun x : ℝ ↦ ∫ k in Ioi (0 : ℝ), b k * Real.sin (k * x)) atBot (𝓝 0) := by
    have him := Complex.continuous_im.continuousAt.tendsto.comp
      (tendsto_integral_real_mul_exp_atBot b)
    simp only [Complex.zero_im] at him
    refine him.congr fun x ↦ ?_
    rw [Function.comp_apply]
    have hint_c : Integrable (fun k : ℝ ↦ (b k : ℂ) * Complex.exp (↑(k * x) * Complex.I)) := by
      have hexp_c : Continuous fun k : ℝ ↦ Complex.exp (↑(k * x) * Complex.I) := by fun_prop
      have hm : AEStronglyMeasurable
          (fun k : ℝ ↦ (b k : ℂ) * Complex.exp (↑(k * x) * Complex.I)) volume :=
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hb_int.aestronglyMeasurable).mul
          hexp_c.aestronglyMeasurable
      refine hb_int.norm.mono' hm ?_
      filter_upwards with k
      rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]
    have him_int := Complex.imCLM.integral_comp_comm hint_c
    simp_rw [Complex.imCLM_apply] at him_int
    have heq_im : (fun k : ℝ ↦ ((b k : ℂ) * Complex.exp (↑(k * x) * Complex.I)).im) =
        fun k : ℝ ↦ b k * Real.sin (k * x) := by
      ext k
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im]
      simp
    have hzero : ∫ k in Iic (0 : ℝ), b k * Real.sin (k * x) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun k hk ↦ ?_
      simp [b, not_lt.mpr hk]
    rw [← him_int, heq_im, ← integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) (hint_sin x),
      compl_Iic, hzero, zero_add]
  have hsub := ha_cos.sub hb_sin
  rw [sub_zero] at hsub
  refine hsub.congr fun x ↦ ?_
  rw [← integral_sub (hint_cos x).integrableOn (hint_sin x).integrableOn, robinInvTransform_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun k hk ↦ ?_
  have hk_pos : 0 < k := hk
  dsimp only [a, b]
  simp only [hk_pos, ↓reduceIte]
  rw [robinKernel_def]
  ring

private lemma hasDerivAt_exp_mul_of_ode {α : ℝ} {w : ℝ → ℝ}
    (hw_deriv : ∀ y < (0 : ℝ), ∃ d, HasDerivAt w d y ∧ d + α * w y = 0)
    {y : ℝ} (hy : y < 0) :
    HasDerivAt (fun t ↦ Real.exp (α * t) * w t) 0 y := by
  obtain ⟨d, hdw, hd⟩ := hw_deriv y hy
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (α * t)) (Real.exp (α * y) * α) y := by
    have hlin : HasDerivAt (fun t : ℝ ↦ α * t) α y := by
      simpa using (hasDerivAt_id y).const_mul α
    exact (Real.hasDerivAt_exp (α * y)).comp y hlin
  convert hexp.mul hdw using 1
  calc 0 = Real.exp (α * y) * (d + α * w y) := by rw [hd, mul_zero]
    _ = Real.exp (α * y) * α * w y + Real.exp (α * y) * d := by ring

private lemma eq_zero_of_hasDerivAt_add_mul_eq_zero_Iio {α : ℝ} (hα : 0 < α)
    {w : ℝ → ℝ} (hw_deriv : ∀ x < (0 : ℝ), ∃ d, HasDerivAt w d x ∧ d + α * w x = 0)
    (hbot : Tendsto w atBot (𝓝 0)) {x : ℝ} (hx : x < 0) : w x = 0 := by
  have hprod : ∀ y < (0 : ℝ), HasDerivAt (fun t ↦ Real.exp (α * t) * w t) 0 y :=
    fun y hy ↦ hasDerivAt_exp_mul_of_ode hw_deriv hy
  have hconst : ∀ a ≤ x, Real.exp (α * a) * w a = Real.exp (α * x) * w x := by
    intro a ha
    have hcont : ContinuousOn (fun t ↦ Real.exp (α * t) * w t) (Icc a x) := by
      intro t ht
      have h1 : ContinuousAt (fun t ↦ Real.exp (α * t)) t := by fun_prop
      obtain ⟨_, hdw, _⟩ := hw_deriv t (lt_of_le_of_lt ht.2 hx)
      exact (h1.mul hdw.continuousAt).continuousWithinAt
    have hdiffOn : DifferentiableOn ℝ (fun s ↦ Real.exp (α * s) * w s) (Ioo a x) := by
      intro t ht
      exact (hprod t (lt_trans ht.2 hx)).differentiableAt.differentiableWithinAt
    rcases eq_or_lt_of_le ha with rfl | hlt
    · rfl
    · obtain ⟨t, ht, hslope⟩ := exists_deriv_eq_slope (fun s ↦ Real.exp (α * s) * w s) hlt
        hcont hdiffOn
      rw [(hprod t (lt_trans ht.2 hx)).deriv] at hslope
      have hne : x - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
      have hnum : Real.exp (α * x) * w x - Real.exp (α * a) * w a = 0 :=
        (div_eq_zero_iff.mp hslope.symm).resolve_right hne
      linarith
  have hlim : Tendsto (fun a ↦ Real.exp (α * a) * w a) atBot (𝓝 (0 * 0)) :=
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hα)).mul hbot
  rw [zero_mul] at hlim
  have hlim_const : Tendsto (fun a ↦ Real.exp (α * a) * w a) atBot (𝓝 (Real.exp (α * x) * w x)) :=
    tendsto_const_nhds.congr' (eventually_le_atBot x |>.mono fun a ha ↦ (hconst a ha).symm)
  have heq0 : Real.exp (α * x) * w x = 0 := tendsto_nhds_unique hlim_const hlim
  exact (mul_eq_zero.mp heq0).resolve_left (Real.exp_pos _).ne'

private lemma hasDerivAt_sub_robinInvTransform_eq_zero {α : ℝ} {u u' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Iic (0 : ℝ), HasDerivAt u (u' x) x)
    (hu'_cont : ContinuousOn u' (Iio 0))
    (hu : IntegrableOn u (Iic 0)) (hu' : IntegrableOn u' (Iic 0))
    (hbot : Tendsto u atBot (𝓝 0))
    (hF0 : IntegrableOn
      (fun k ↦ (|k| + |α|) * |robinTransform α u k| / (α ^ 2 + k ^ 2)) (Ioi 0))
    (hF1 : IntegrableOn
      (fun k ↦ |k| * (|k| + |α|) * |robinTransform α u k| / (α ^ 2 + k ^ 2)) (Ioi 0))
    (hF2 : IntegrableOn (robinTransform α u) (Ioi 0)) :
    (∀ y < (0 : ℝ), ∃ d,
      HasDerivAt (fun z ↦ u z - robinInvTransform α (robinTransform α u) z) d y ∧
      d + α * (u y - robinInvTransform α (robinTransform α u) y) = 0) ∧
    ContinuousAt (fun z ↦ u z - robinInvTransform α (robinTransform α u) z) 0 := by
  let v := robinInvTransform α (robinTransform α u)
  let g : ℝ → ℝ := fun y ↦ u' y + α * u y
  have hg_int : IntegrableOn g (Iic 0) := hu'.add (hu.const_mul α)
  have hS_eq : ∀ k : ℝ, robinTransform α u k = -∫ y in Iic (0 : ℝ), g y * Real.sin (k * y) :=
    fun k ↦ robinTransform_eq_neg_integral_sin hderiv hu hu' hbot k
  have hS_int : IntegrableOn (fun k ↦ ∫ y in Iic (0 : ℝ), g y * Real.sin (k * y)) (Ioi 0) := by
    have hfun : (fun k ↦ ∫ y in Iic (0 : ℝ), g y * Real.sin (k * y)) =
        fun k ↦ -robinTransform α u k := by
      ext k
      linarith [hS_eq k]
    rw [hfun]
    exact hF2.neg
  have hcont_g : ∀ y < (0 : ℝ), ContinuousAt g y := by
    intro y hy
    exact (hu'_cont.continuousAt (isOpen_Iio.mem_nhds hy)).add
      (continuousAt_const.mul (hderiv y hy.le).continuousAt)
  have hv_ode : ∀ y : ℝ, ∃ d, HasDerivAt v d y ∧ d + α * v y =
      -(2 / π) * ∫ k in Ioi (0 : ℝ), robinTransform α u k * Real.sin (k * y) :=
    fun y ↦ hasDerivAt_robinInvTransform_add_mul hF0 hF1 hF2 y
  refine ⟨fun y hy ↦ ?_, ?_⟩
  · obtain ⟨dv, hdv, hv_eq⟩ := hv_ode y
    refine ⟨u' y - dv, (hderiv y hy.le).sub hdv, ?_⟩
    have hsin : (2 / π) * ∫ k in Ioi (0 : ℝ),
        (∫ z in Iic (0 : ℝ), g z * Real.sin (k * z)) * Real.sin (k * y) = g y :=
      sine_fourier_inversion_Iic hg_int hS_int hy (hcont_g y hy)
    have hint_neg : -(2 / π) * ∫ k in Ioi (0 : ℝ), robinTransform α u k * Real.sin (k * y) =
        (2 / π) * ∫ k in Ioi (0 : ℝ),
          (∫ z in Iic (0 : ℝ), g z * Real.sin (k * z)) * Real.sin (k * y) := by
      have heq_f : (fun k ↦ robinTransform α u k * Real.sin (k * y)) =
          fun k ↦ -((∫ z in Iic (0 : ℝ), g z * Real.sin (k * z)) * Real.sin (k * y)) := by
        ext k
        rw [hS_eq k]
        ring
      rw [heq_f, integral_neg]
      ring
    rw [hint_neg, hsin] at hv_eq
    dsimp only [g] at hv_eq
    linarith
  · obtain ⟨dv0, hdv0, _⟩ := hv_ode 0
    exact (hderiv 0 le_rfl).continuousAt.sub hdv0.continuousAt

/-- **Robin inversion theorem on $(-\infty, 0]$ for $\alpha > 0$**:
for any $C^1$ function $u \in L^1(-\infty, 0]$ with $u' \in L^1(-\infty, 0]$ continuous on
$(-\infty, 0)$, $u(x) \to 0$ as $x \to -\infty$, such that
$(|k| + |\alpha|)|\mathcal{F}_\alpha u(k)| / (\alpha^2 + k^2)$,
$|k|(|k| + |\alpha|)|\mathcal{F}_\alpha u(k)| / (\alpha^2 + k^2)$, and $\mathcal{F}_\alpha u$
are integrable on $(0, \infty)$, we have
$$
\mathcal{F}_\alpha^{-1}(\mathcal{F}_\alpha u)(x) = u(x) \qquad \text{for all } x \le 0.
$$ -/
theorem robinInvTransform_robinTransform_of_pos {α : ℝ} (hα : 0 < α) {u u' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Iic (0 : ℝ), HasDerivAt u (u' x) x)
    (hu'_cont : ContinuousOn u' (Iio 0))
    (hu : IntegrableOn u (Iic 0)) (hu' : IntegrableOn u' (Iic 0))
    (hbot : Tendsto u atBot (𝓝 0))
    (hF0 : IntegrableOn
      (fun k ↦ (|k| + |α|) * |robinTransform α u k| / (α ^ 2 + k ^ 2)) (Ioi 0))
    (hF1 : IntegrableOn
      (fun k ↦ |k| * (|k| + |α|) * |robinTransform α u k| / (α ^ 2 + k ^ 2)) (Ioi 0))
    (hF2 : IntegrableOn (robinTransform α u) (Ioi 0))
    {x : ℝ} (hx : x ≤ 0) :
    robinInvTransform α (robinTransform α u) x = u x := by
  let w : ℝ → ℝ := fun y ↦ u y - robinInvTransform α (robinTransform α u) y
  obtain ⟨hw_deriv, hw_cont⟩ :=
    hasDerivAt_sub_robinInvTransform_eq_zero hderiv hu'_cont hu hu' hbot hF0 hF1 hF2
  have hv_bot : Tendsto (robinInvTransform α (robinTransform α u)) atBot (𝓝 0) :=
    tendsto_robinInvTransform_atBot (continuous_robinTransform hu).aestronglyMeasurable hF0
  have hw_bot : Tendsto w atBot (𝓝 0) := by
    simpa [w] using hbot.sub hv_bot
  have hw_lt : ∀ y < (0 : ℝ), w y = 0 :=
    fun y hy ↦ eq_zero_of_hasDerivAt_add_mul_eq_zero_Iio hα hw_deriv hw_bot hy
  rcases eq_or_lt_of_le hx with rfl | hxlt
  · have ht0 : Tendsto w (𝓝[<] 0) (𝓝 (w 0)) := hw_cont.continuousWithinAt
    have ht_zero : Tendsto w (𝓝[<] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (hw_lt y hy).symm)
    exact (sub_eq_zero.mp (tendsto_nhds_unique ht0 ht_zero)).symm
  · exact (sub_eq_zero.mp (hw_lt x hxlt)).symm

/-- **Full spectral expansion theorem on $(-\infty, 0]$ for $\alpha < 0$**:
for any $C^1$ function $u \in L^1(-\infty, 0]$ with $u' \in L^1(-\infty, 0]$ continuous on
$(-\infty, 0)$, $u(x) \to 0$ as $x \to -\infty$, such that the continuous-spectrum inversion
integrability hypotheses hold for $\mathcal{F}_\alpha u$, we have
$$
u(x) = \mathcal{F}_\alpha^{-1}(\mathcal{F}_\alpha u)(x) + c_\alpha(u)\,e^{-\alpha x}
\qquad \text{for all } x \le 0,
$$
where $c_\alpha(u) = -2\alpha \int_{-\infty}^0 e^{-\alpha y} u(y)\,dy$. -/
theorem robinSpectralExpansion_of_neg {α : ℝ} (hα : α < 0) {u u' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Iic (0 : ℝ), HasDerivAt u (u' x) x)
    (hu'_cont : ContinuousOn u' (Iio 0))
    (hu : IntegrableOn u (Iic 0)) (hu' : IntegrableOn u' (Iic 0))
    (hbot : Tendsto u atBot (𝓝 0))
    (hF0 : IntegrableOn
      (fun k ↦ (|k| + |α|) * |robinTransform α u k| / (α ^ 2 + k ^ 2)) (Ioi 0))
    (hF1 : IntegrableOn
      (fun k ↦ |k| * (|k| + |α|) * |robinTransform α u k| / (α ^ 2 + k ^ 2)) (Ioi 0))
    (hF2 : IntegrableOn (robinTransform α u) (Ioi 0))
    {x : ℝ} (hx : x ≤ 0) :
    u x = robinInvTransform α (robinTransform α u) x +
      robinBoundCoeff α u * robinBoundState α x := by
  let v := robinInvTransform α (robinTransform α u)
  let w : ℝ → ℝ := fun y ↦ u y - v y
  obtain ⟨hw_deriv, hw_cont0⟩ :=
    hasDerivAt_sub_robinInvTransform_eq_zero hderiv hu'_cont hu hu' hbot hF0 hF1 hF2
  have hw_const : ∃ C : ℝ, ∀ y ≤ (0 : ℝ), w y = C * robinBoundState α y := by
    have hprod : ∀ y < (0 : ℝ), HasDerivAt (fun t ↦ Real.exp (α * t) * w t) 0 y :=
      fun y hy ↦ hasDerivAt_exp_mul_of_ode hw_deriv hy
    refine ⟨w 0, fun y hy ↦ ?_⟩
    have hconst_y : Real.exp (α * y) * w y = w 0 := by
      rcases eq_or_lt_of_le hy with rfl | hylt
      · simp
      · have hconst_z : ∀ z ∈ Ioo y (0 : ℝ),
            Real.exp (α * z) * w z = Real.exp (α * y) * w y := by
          intro z hz
          have hcont : ContinuousOn (fun t ↦ Real.exp (α * t) * w t) (Icc y z) := by
            intro t ht
            have h1 : ContinuousAt (fun t ↦ Real.exp (α * t)) t := by fun_prop
            obtain ⟨_, hdw, _⟩ := hw_deriv t (lt_of_le_of_lt ht.2 hz.2)
            exact (h1.mul hdw.continuousAt).continuousWithinAt
          have hdiffOn : DifferentiableOn ℝ (fun s ↦ Real.exp (α * s) * w s) (Ioo y z) := by
            intro t ht
            exact (hprod t (lt_trans ht.2 hz.2)).differentiableAt.differentiableWithinAt
          obtain ⟨t, ht, hslope⟩ := exists_deriv_eq_slope (fun s ↦ Real.exp (α * s) * w s)
            hz.1 hcont hdiffOn
          rw [(hprod t (lt_trans ht.2 hz.2)).deriv] at hslope
          have hne : z - y ≠ 0 := sub_ne_zero.mpr hz.1.ne'
          have hnum : Real.exp (α * z) * w z - Real.exp (α * y) * w y = 0 :=
            (div_eq_zero_iff.mp hslope.symm).resolve_right hne
          linarith
        have ht0 : Tendsto (fun z ↦ Real.exp (α * z) * w z) (𝓝[<] 0) (𝓝 (w 0)) := by
          have h1 : ContinuousAt (fun z ↦ Real.exp (α * z)) 0 := by fun_prop
          have h2 : ContinuousAt (fun z ↦ Real.exp (α * z) * w z) 0 := h1.mul hw_cont0
          simpa [w] using h2.tendsto.mono_left nhdsWithin_le_nhds
        have ht_const : Tendsto (fun z ↦ Real.exp (α * z) * w z) (𝓝[<] 0)
            (𝓝 (Real.exp (α * y) * w y)) :=
          tendsto_const_nhds.congr' (by
            filter_upwards [Ioo_mem_nhdsLT hylt] with z hz
            exact (hconst_z z hz).symm)
        exact tendsto_nhds_unique ht_const ht0
    calc w y = Real.exp (-α * y) * (Real.exp (α * y) * w y) := by
          rw [← mul_assoc, ← Real.exp_add]
          ring_nf
          simp
      _ = Real.exp (-α * y) * w 0 := by rw [hconst_y]
      _ = w 0 * robinBoundState α y := by rw [robinBoundState_def, mul_comm]
  obtain ⟨C, hC⟩ := hw_const
  have hv_ortho : ∫ y in Iic (0 : ℝ), Real.exp (-α * y) * v y = 0 := by
    let Φ : ℝ × ℝ → ℝ := fun p ↦
      Real.exp (-α * p.1) * ((2 / (π * (α ^ 2 + p.2 ^ 2))) * robinTransform α u p.2 *
        robinKernel α p.2 p.1)
    have hphi_int :
        Integrable Φ ((volume.restrict (Iic (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have hexp_int : IntegrableOn (fun y : ℝ ↦ Real.exp (-α * y)) (Iic 0) :=
        integrableOn_exp_mul_Iic (neg_pos.mpr hα) 0
      have hker_int : IntegrableOn
          (fun k : ℝ ↦ (2 / π) * ((|k| + |α|) * |robinTransform α u k| / (α ^ 2 + k ^ 2)))
          (Ioi 0) := hF0.const_mul (2 / π)
      have hprod_int := hexp_int.integrable.mul_prod hker_int.integrable
      refine hprod_int.mono' ?_ ?_
      · have hm1 : Measurable fun p : ℝ × ℝ ↦
            Real.exp (-α * p.1) * (2 / (π * (α ^ 2 + p.2 ^ 2))) * robinKernel α p.2 p.1 :=
          (by fun_prop : Measurable fun p : ℝ × ℝ ↦
            Real.exp (-α * p.1) * (2 / (π * (α ^ 2 + p.2 ^ 2)))).mul
            ((continuous_robinKernel α).comp continuous_swap).measurable
        have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ robinTransform α u p.2)
            ((volume.restrict (Iic (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
          ((continuous_robinTransform hu).comp continuous_snd).aestronglyMeasurable
        have heq : Φ = fun p : ℝ × ℝ ↦
            (Real.exp (-α * p.1) * (2 / (π * (α ^ 2 + p.2 ^ 2))) * robinKernel α p.2 p.1) *
              robinTransform α u p.2 := by
          ext p; ring
        rw [heq]
        exact hm1.aestronglyMeasurable.mul hm2
      · rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Iic.prod measurableSet_Ioi)] with p hp
        have hk_pos : 0 < p.2 := hp.2
        have hpi : 0 < π := Real.pi_pos
        have hden : 0 < α ^ 2 + p.2 ^ 2 := by positivity
        have hden' : 0 < π * (α ^ 2 + p.2 ^ 2) := by positivity
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_div,
          abs_of_pos (Real.exp_pos _), abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos hden']
        calc Real.exp (-α * p.1) *
              (2 / (π * (α ^ 2 + p.2 ^ 2)) * |robinTransform α u p.2| * |robinKernel α p.2 p.1|)
            ≤ Real.exp (-α * p.1) *
              (2 / (π * (α ^ 2 + p.2 ^ 2)) * |robinTransform α u p.2| * (|p.2| + |α|)) := by
              gcongr
              exact abs_robinKernel_le α p.2 p.1
          _ = Real.exp (-α * p.1) *
              (2 / π * ((|p.2| + |α|) * |robinTransform α u p.2| / (α ^ 2 + p.2 ^ 2))) := by
              field_simp [hpi.ne', hden.ne']
    have hfub := integral_prod_symm Φ hphi_int
    have hlhs : (∫ y in Iic (0 : ℝ), ∫ k in Ioi (0 : ℝ), Φ (y, k)) =
        ∫ y in Iic (0 : ℝ), Real.exp (-α * y) * v y := by
      refine setIntegral_congr_fun measurableSet_Iic fun y _ ↦ ?_
      have heq_k : (fun k ↦ Φ (y, k)) = fun k ↦
          Real.exp (-α * y) * ((2 / (π * (α ^ 2 + k ^ 2))) * robinTransform α u k *
            robinKernel α k y) := rfl
      rw [heq_k, integral_const_mul]
      rfl
    have hrhs : (∫ k in Ioi (0 : ℝ), ∫ y in Iic (0 : ℝ), Φ (y, k)) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun k _ ↦ ?_
      have heq_y : (fun y ↦ Φ (y, k)) = fun y ↦
          ((2 / (π * (α ^ 2 + k ^ 2))) * robinTransform α u k) *
            (robinBoundState α y * robinKernel α k y) := by
        ext y
        simp only [Φ, robinBoundState_def]
        ring
      rw [heq_y, integral_const_mul]
      have hortho : ∫ y in Iic (0 : ℝ), robinBoundState α y * robinKernel α k y = 0 := by
        rw [← robinTransform_def, robinTransform_robinBoundState hα k]
      rw [hortho, mul_zero]
    rw [← hlhs, integral_prod Φ hphi_int] at *
    linarith [hfub, hrhs]
  have hC_eq : C = robinBoundCoeff α u := by
    have hcoeff_w : robinBoundCoeff α w = C := by
      have hcongr : ∫ y in Iic (0 : ℝ), Real.exp (-α * y) * w y =
          ∫ y in Iic (0 : ℝ), Real.exp (-α * y) * (C * Real.exp (-α * y)) := by
        refine setIntegral_congr_fun measurableSet_Iic fun y hy ↦ ?_
        rw [hC y hy, robinBoundState_def]
      rw [robinBoundCoeff_def, hcongr, ← robinBoundCoeff_def,
        robinBoundCoeff_smul_robinBoundState hα C]
    have hu_exp : IntegrableOn (fun y ↦ Real.exp (-α * y) * u y) (Iic 0) := by
      refine (hu.norm).mono'
        ((by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-α * y)).aestronglyMeasurable.mul
          hu.aestronglyMeasurable)
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
      have hexp_le : Real.exp (-α * y) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hα.le) hy
      exact mul_le_of_le_one_left (abs_nonneg _) hexp_le
    have hv_exp : IntegrableOn (fun y ↦ Real.exp (-α * y) * v y) (Iic 0) := by
      have hw_exp : IntegrableOn (fun y ↦ Real.exp (-α * y) * w y) (Iic 0) := by
        have hcongr : EqOn (fun y ↦ Real.exp (-α * y) * w y)
            (fun y ↦ C * (robinBoundState α y) ^ 2) (Iic 0) := by
          intro y hy
          dsimp only
          rw [hC y hy, robinBoundState_def, sq]
          ring
        have hsq : IntegrableOn (fun y ↦ (robinBoundState α y) ^ 2) (Iic 0) := by
          have heq : (fun y ↦ (robinBoundState α y) ^ 2) = fun y ↦ Real.exp ((-2 * α) * y) := by
            ext y
            simp only [robinBoundState_def, sq, ← Real.exp_add]
            ring_nf
          rw [heq]
          exact integrableOn_exp_mul_Iic (by linarith : 0 < -2 * α) 0
        exact IntegrableOn.congr_fun (hsq.const_mul C) hcongr.symm measurableSet_Iic
      have hdiff : (fun y ↦ Real.exp (-α * y) * v y) =
          fun y ↦ Real.exp (-α * y) * u y - Real.exp (-α * y) * w y := by
        ext y
        simp only [w]
        ring
      rw [hdiff]
      exact hu_exp.sub hw_exp
    have hsplit_int : ∫ y in Iic (0 : ℝ), Real.exp (-α * y) * w y =
        (∫ y in Iic (0 : ℝ), Real.exp (-α * y) * u y) -
          ∫ y in Iic (0 : ℝ), Real.exp (-α * y) * v y := by
      have hsub : (fun y ↦ Real.exp (-α * y) * w y) =
          fun y ↦ Real.exp (-α * y) * u y - Real.exp (-α * y) * v y := by
        ext y; simp only [w]; ring
      rw [hsub]
      exact integral_sub hu_exp hv_exp
    rw [← hcoeff_w, robinBoundCoeff_def, robinBoundCoeff_def, hsplit_int, hv_ortho, sub_zero]
  have hw_x := hC x hx
  rw [hC_eq] at hw_x
  dsimp only [w] at hw_x
  linarith

end RobinInversion

end Fourier
