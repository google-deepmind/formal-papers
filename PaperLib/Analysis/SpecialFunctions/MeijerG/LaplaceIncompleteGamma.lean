module

public import PaperLib.Analysis.SpecialFunctions.MeijerG.Reductions

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Archimedean
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.ExponentialMellin
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Integrability
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.MellinShift
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.RealFactor
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Values

/-!
# Laplace Transform of Power-Weighted Lower Incomplete Gamma via Meijer $G$

This module evaluates the Laplace transform of $x \mapsto x^{-\alpha}\gamma(\alpha, \mu x)$ in
terms of the Meijer $G$-function $G^{1,2}_{2,2}$ (Gradshteyn–Ryzhik Eq. 7.813.1), together with
integrability, the complex Mellin transform of the normalized transform, strict positivity, and the
closed-form Frullani evaluation at $\alpha = 1$.

## Main declarations

* `Real.integrableOn_rpow_exp_mul_lowerIncompleteGamma`: Lebesgue integrability of
  $x \mapsto x^{-\alpha} e^{-\lambda x} \gamma(\alpha, \mu x)$ on $(0, \infty)$ for all
  $\alpha, \lambda, \mu > 0$.
* `Real.hasMellin_integral_rpow_exp_mul_lowerIncompleteGamma`: complex Mellin transform
  $\mathcal{M}[z \mapsto \int_0^\infty y^{-\alpha} e^{-y}\gamma(\alpha, z y)\,\mathrm{d}y](u) =
  \Gamma(\alpha + u)\Gamma(1 - \alpha - u)/(-u)$ on the open vertical strip
  $-\alpha < \mathrm{Re}(u) < \min(1 - \alpha, 0)$.
* `Real.meijerG_two_two_eq_integral_lowerIncompleteGamma`: exact evaluation
  $G^{1,2}_{2,2}(z \mid \alpha, 1 ; \alpha, 0) =
  \int_0^\infty y^{-\alpha} e^{-y} \gamma(\alpha, z y)\,\mathrm{d}y$ for $\alpha, z > 0$.
* `Real.integral_rpow_exp_mul_lowerIncompleteGamma`: scaled Laplace transform identity
  $\int_0^\infty x^{-\alpha} e^{-\lambda x} \gamma(\alpha, \mu x)\,\mathrm{d}x =
  \lambda^{\alpha - 1} G^{1,2}_{2,2}(\mu / \lambda \mid \alpha, 1 ; \alpha, 0)$ for
  $\alpha, \lambda, \mu > 0$ (Gradshteyn–Ryzhik Eq. 7.813.1).
* `Real.meijerG_two_two_pos`: strict positivity $0 < G^{1,2}_{2,2}(z \mid \alpha, 1 ; \alpha, 0)$
  for $\alpha, z > 0$.
* `Real.meijerG_two_two_one_one`: closed-form Frullani evaluation
  $G^{1,2}_{2,2}(z \mid 1, 1 ; 1, 0) = \log(1 + z)$ for $z > 0$.

## References

* Long Kong, Steven Kisseleff, Symeon Chatzinotas, Björn Ottersten, Melike Erol-Kantarci, *On
  the Impacts of Phase Shifting Design and Eavesdropping Uncertainty on Secrecy Metrics of
  RIS-aided Systems*, arXiv:2202.05979 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Real

/-! ### Part 1: Elementary bound and integrability of the Laplace–incomplete-Gamma integrand -/

private lemma lowerIncompleteGamma_le_rpow_div {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    TauCeti.lowerIncompleteGamma α x ≤ x ^ α / α := by
  rw [TauCeti.lowerIncompleteGamma_eq_integral hx]
  have h1 : (∫ t in (0 : ℝ)..x, t ^ (α - 1) * Real.exp (-t)) ≤
      ∫ t in (0 : ℝ)..x, t ^ (α - 1) := by
    refine intervalIntegral.integral_mono_on hx
      (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith) 0 x)
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)) fun t ht ↦ ?_
    have hle : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)
    have hpow : 0 ≤ t ^ (α - 1) := Real.rpow_nonneg ht.1 _
    nlinarith
  have h2 : ∫ t in (0 : ℝ)..x, t ^ (α - 1) = x ^ α / α := by
    rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α - 1)), sub_add_cancel,
      Real.zero_rpow hα.ne', sub_zero]
  linarith

private lemma rpow_neg_mul_lowerIncompleteGamma_le {α μ x : ℝ} (hα : 0 < α) (hμ : 0 ≤ μ)
    (hx : 0 < x) :
    x ^ (-α) * TauCeti.lowerIncompleteGamma α (μ * x) ≤ μ ^ α / α := by
  calc x ^ (-α) * TauCeti.lowerIncompleteGamma α (μ * x)
      ≤ x ^ (-α) * ((μ * x) ^ α / α) :=
        mul_le_mul_of_nonneg_left
          (lowerIncompleteGamma_le_rpow_div hα (mul_nonneg hμ hx.le))
          (Real.rpow_nonneg hx.le _)
    _ = μ ^ α / α := by
        rw [Real.mul_rpow hμ hx.le, mul_div_assoc', ← mul_assoc, mul_comm (x ^ (-α)) (μ ^ α),
          mul_assoc, ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, mul_one]

/-- Lebesgue integrability of the power-weighted Laplace–lower-incomplete-Gamma integrand
$x \mapsto x^{-\alpha} e^{-\lambda x} \gamma(\alpha, \mu x)$ on $(0, \infty)$ for all
$\alpha, \lambda, \mu > 0$. -/
theorem integrableOn_rpow_exp_mul_lowerIncompleteGamma {α lam μ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hμ : 0 < μ) :
    IntegrableOn
      (fun x : ℝ ↦ x ^ (-α) * Real.exp (-lam * x) * TauCeti.lowerIncompleteGamma α (μ * x))
      (Ioi 0) := by
  have hdom : IntegrableOn (fun x : ℝ ↦ (μ ^ α / α) * Real.exp (-lam * x)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).const_mul (μ ^ α / α)
  have hmeas : Measurable (fun x : ℝ ↦
      x ^ (-α) * Real.exp (-lam * x) * TauCeti.lowerIncompleteGamma α (μ * x)) :=
    ((measurable_id.pow_const (-α)).mul
      (Real.measurable_exp.comp (measurable_const.mul measurable_id))).mul
      ((TauCeti.continuous_lowerIncompleteGamma α).measurable.comp
        (measurable_const.mul measurable_id))
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  have hnn : 0 ≤ x ^ (-α) * Real.exp (-lam * x) * TauCeti.lowerIncompleteGamma α (μ * x) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_nonneg _))
      (TauCeti.lowerIncompleteGamma_nonneg α (μ * x))
  rw [Real.norm_of_nonneg hnn]
  calc x ^ (-α) * Real.exp (-lam * x) * TauCeti.lowerIncompleteGamma α (μ * x)
      = (x ^ (-α) * TauCeti.lowerIncompleteGamma α (μ * x)) * Real.exp (-lam * x) := by ring
    _ ≤ (μ ^ α / α) * Real.exp (-lam * x) :=
        mul_le_mul_of_nonneg_right (rpow_neg_mul_lowerIncompleteGamma_le hα hμ.le hx)
          (Real.exp_nonneg _)

/-! ### Part 2: Complex Mellin transform via Fubini–Tonelli -/

private lemma measurable_cpow_const_ofReal (c : ℂ) : Measurable fun x : ℝ ↦ (x : ℂ) ^ c := by
  simp_rw [Complex.cpow_def]
  exact Measurable.ite (Complex.continuous_ofReal.measurable (measurableSet_singleton 0))
    (Measurable.ite (measurable_const (measurableSet_singleton 0)) measurable_const
      measurable_const)
    (Complex.continuous_exp.measurable.comp
      ((Complex.measurable_log.comp Complex.continuous_ofReal.measurable).mul measurable_const))

private lemma integral_rpow_mul_lowerIncompleteGamma_mul {α s y : ℝ}
    (hs₁ : -α < s) (hs₂ : s < 0) (hy : 0 < y) :
    ∫ z in Ioi (0 : ℝ), z ^ (s - 1) * TauCeti.lowerIncompleteGamma α (z * y) =
      y ^ (-s) * (Real.Gamma (α + s) / (-s)) := by
  have hm := hasMellin_lowerIncompleteGamma (α := α) (u := (s : ℂ)) (by simpa using hs₁)
    (by simpa using hs₂)
  have hscale := mellin_comp_mul_left (fun w : ℝ ↦ (TauCeti.lowerIncompleteGamma α w : ℂ))
    (s : ℂ) hy
  rw [hm.2, mellin] at hscale
  have hre := congrArg Complex.re hscale
  have hlhs : ∫ z in Ioi (0 : ℝ),
        (z : ℂ) ^ ((s : ℂ) - 1) • (TauCeti.lowerIncompleteGamma α (y * z) : ℂ) =
      ((∫ z in Ioi (0 : ℝ), z ^ (s - 1) * TauCeti.lowerIncompleteGamma α (z * y) : ℝ) : ℂ) := by
    trans ∫ z in Ioi (0 : ℝ), ((z ^ (s - 1) * TauCeti.lowerIncompleteGamma α (z * y) : ℝ) : ℂ)
    · refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
      rw [smul_eq_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow hz.le,
        ← Complex.ofReal_mul, mul_comm y z]
    · exact integral_ofReal
  rw [hlhs, Complex.ofReal_re, smul_eq_mul, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hy.le,
    ← Complex.ofReal_add, Complex.Gamma_ofReal, ← Complex.ofReal_div, ← Complex.ofReal_mul,
    Complex.ofReal_re] at hre
  exact hre

private lemma integrable_mellin_laplace_lowerIncompleteGamma_prod {α : ℝ} {u : ℂ}
    (hu₁ : -α < u.re) (hu₂ : u.re < min (1 - α) 0) :
    Integrable (Function.uncurry fun z y : ℝ ↦
        (z : ℂ) ^ (u - 1) *
          ((y ^ (-α) * Real.exp (-y) * TauCeti.lowerIncompleteGamma α (z * y) : ℝ) : ℂ))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hu₂_sub : u.re < 1 - α := lt_of_lt_of_le hu₂ (min_le_left _ _)
  have hu₂_neg : u.re < 0 := lt_of_lt_of_le hu₂ (min_le_right _ _)
  have hmeas : Measurable (Function.uncurry fun z y : ℝ ↦
      (z : ℂ) ^ (u - 1) *
        ((y ^ (-α) * Real.exp (-y) * TauCeti.lowerIncompleteGamma α (z * y) : ℝ) : ℂ)) :=
    ((measurable_cpow_const_ofReal (u - 1)).comp measurable_fst).mul
      (Complex.continuous_ofReal.measurable.comp
        (((measurable_snd.pow_const (-α)).mul (Real.measurable_exp.comp measurable_snd.neg)).mul
          ((TauCeti.continuous_lowerIncompleteGamma α).measurable.comp
            (measurable_fst.mul measurable_snd))))
  rw [MeasureTheory.integrable_prod_iff' hmeas.aestronglyMeasurable]
  have hslice_z : ∀ y : ℝ, 0 < y →
      IntegrableOn (fun z : ℝ ↦
        (z : ℂ) ^ (u - 1) *
          ((y ^ (-α) * Real.exp (-y) * TauCeti.lowerIncompleteGamma α (z * y) : ℝ) : ℂ))
        (Ioi 0) := fun y hy ↦ by
    have hconv : MellinConvergent (fun z : ℝ ↦ (TauCeti.lowerIncompleteGamma α (y * z) : ℂ)) u :=
      (MellinConvergent.comp_mul_left hy).mpr (hasMellin_lowerIncompleteGamma hu₁ hu₂_neg).1
    refine IntegrableOn.congr_fun (hconv.mul_const ((y ^ (-α) * Real.exp (-y) : ℝ) : ℂ))
      (fun z _ ↦ ?_) measurableSet_Ioi
    simp only [smul_eq_mul, Complex.ofReal_mul, mul_comm y z]; ring
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact hslice_z y hy
  · have hdom_y : IntegrableOn (fun y : ℝ ↦
        (Real.Gamma (α + u.re) / (-u.re)) * (y ^ ((1 - α - u.re) - 1) * Real.exp (-y)))
        (Ioi 0) :=
      (integrableOn_rpow_mul_exp_neg_Ioi_of_pos (by linarith) le_rfl).const_mul _
    refine IntegrableOn.congr_fun hdom_y (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
    have hnn_y : 0 ≤ y ^ (-α) * Real.exp (-y) :=
      mul_nonneg (Real.rpow_nonneg hy.le _) (Real.exp_nonneg _)
    have hnorm_z : (∫ z in Ioi (0 : ℝ), ‖(z : ℂ) ^ (u - 1) *
          ((y ^ (-α) * Real.exp (-y) * TauCeti.lowerIncompleteGamma α (z * y) : ℝ) : ℂ)‖) =
        (y ^ (-α) * Real.exp (-y)) *
          ∫ z in Ioi (0 : ℝ), z ^ (u.re - 1) * TauCeti.lowerIncompleteGamma α (z * y) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
      have hnn : 0 ≤ y ^ (-α) * Real.exp (-y) * TauCeti.lowerIncompleteGamma α (z * y) :=
        mul_nonneg hnn_y (TauCeti.lowerIncompleteGamma_nonneg α (z * y))
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hz, Complex.sub_re, Complex.one_re,
        Complex.norm_real, Real.norm_of_nonneg hnn]
      ring
    rw [show (fun z : ℝ ↦ ‖Function.uncurry (fun z y : ℝ ↦ (z : ℂ) ^ (u - 1) *
          ((y ^ (-α) * Real.exp (-y) * TauCeti.lowerIncompleteGamma α (z * y) : ℝ) : ℂ)) (z, y)‖) =
        (fun z : ℝ ↦ ‖(z : ℂ) ^ (u - 1) *
          ((y ^ (-α) * Real.exp (-y) * TauCeti.lowerIncompleteGamma α (z * y) : ℝ) : ℂ)‖) from rfl,
      hnorm_z, integral_rpow_mul_lowerIncompleteGamma_mul hu₁ hu₂_neg hy,
      show (1 - α - u.re) - 1 = -α + -u.re by ring, Real.rpow_add hy]
    ring

/-- Complex Mellin transform of the normalized Laplace–lower-incomplete-Gamma integral: for
$\alpha > 0$ and $-\alpha < \mathrm{Re}(u) < \min(1 - \alpha, 0)$,
$\mathcal{M}[z \mapsto \int_0^\infty y^{-\alpha} e^{-y} \gamma(\alpha, z y)\,\mathrm{d}y](u) =
\Gamma(\alpha + u)\,\Gamma(1 - \alpha - u) / (-u)$. -/
theorem hasMellin_integral_rpow_exp_mul_lowerIncompleteGamma {α : ℝ} {u : ℂ}
    (hα : 0 < α) (hu₁ : -α < u.re) (hu₂ : u.re < min (1 - α) 0) :
    HasMellin
      (fun z : ℝ ↦
        ((∫ y in Ioi (0 : ℝ),
          y ^ (-α) * Real.exp (-y) * TauCeti.lowerIncompleteGamma α (z * y) : ℝ) : ℂ))
      u (Complex.Gamma ((α : ℂ) + u) * Complex.Gamma (1 - (α : ℂ) - u) / (-u)) := by
  have hu₂_sub : u.re < 1 - α := lt_of_lt_of_le hu₂ (min_le_left _ _)
  have hu₂_neg : u.re < 0 := lt_of_lt_of_le hu₂ (min_le_right _ _)
  have hprod := integrable_mellin_laplace_lowerIncompleteGamma_prod hu₁ hu₂
  have hlhs : ∀ z ∈ Ioi (0 : ℝ),
      (∫ y in Ioi (0 : ℝ), (z : ℂ) ^ (u - 1) *
        ((y ^ (-α) * Real.exp (-y) * TauCeti.lowerIncompleteGamma α (z * y) : ℝ) : ℂ)) =
      (z : ℂ) ^ (u - 1) • ((∫ y in Ioi (0 : ℝ),
        y ^ (-α) * Real.exp (-y) * TauCeti.lowerIncompleteGamma α (z * y) : ℝ) : ℂ) :=
    fun z (hz : 0 < z) ↦ by
      have hz_int : IntegrableOn
          (fun y : ℝ ↦ y ^ (-α) * Real.exp (-y) * TauCeti.lowerIncompleteGamma α (z * y))
          (Ioi 0) :=
        IntegrableOn.congr_fun (integrableOn_rpow_exp_mul_lowerIncompleteGamma hα one_pos hz)
          (fun y _ ↦ by simp only [neg_one_mul]) measurableSet_Ioi
      rw [integral_const_mul, smul_eq_mul]
      exact congrArg ((z : ℂ) ^ (u - 1) * ·) (Complex.ofRealCLM.integral_comp_comm hz_int)
  refine ⟨?_, ?_⟩
  · refine hprod.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact hlhs z hz
  · rw [mellin, ← setIntegral_congr_fun measurableSet_Ioi hlhs,
      MeasureTheory.integral_integral_swap hprod]
    have hinner : ∀ y ∈ Ioi (0 : ℝ),
        (∫ z in Ioi (0 : ℝ), (z : ℂ) ^ (u - 1) *
          ((y ^ (-α) * Real.exp (-y) * TauCeti.lowerIncompleteGamma α (z * y) : ℝ) : ℂ)) =
        (Complex.Gamma ((α : ℂ) + u) / (-u)) *
          ((y : ℂ) ^ ((1 - (α : ℂ) - u) - 1) * Complex.exp (-y)) := fun y (hy : 0 < y) ↦ by
      have hscale := mellin_comp_mul_left (fun w : ℝ ↦ (TauCeti.lowerIncompleteGamma α w : ℂ)) u hy
      rw [(hasMellin_lowerIncompleteGamma hu₁ hu₂_neg).2, mellin, smul_eq_mul] at hscale
      have hpull : (∫ z in Ioi (0 : ℝ), (z : ℂ) ^ (u - 1) *
            ((y ^ (-α) * Real.exp (-y) * TauCeti.lowerIncompleteGamma α (z * y) : ℝ) : ℂ)) =
          (∫ z in Ioi (0 : ℝ), (z : ℂ) ^ (u - 1) • (TauCeti.lowerIncompleteGamma α (y * z) : ℂ)) *
            ((y ^ (-α) * Real.exp (-y) : ℝ) : ℂ) := by
        rw [← integral_mul_const]
        refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
        simp only [smul_eq_mul, Complex.ofReal_mul, mul_comm y z]; ring
      rw [hpull, hscale, Complex.ofReal_mul, Complex.ofReal_cpow hy.le, Complex.ofReal_neg,
        Complex.ofReal_exp, Complex.ofReal_neg]
      have hpow : (y : ℂ) ^ (-u) * (y : ℂ) ^ (-(α : ℂ)) =
          (y : ℂ) ^ ((1 - (α : ℂ) - u) - 1) := by
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy.ne')]
        congr 1; ring
      linear_combination (Complex.Gamma ((α : ℂ) + u) / (-u)) * Complex.exp (-y) * hpow
    rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul]
    have hΓ : ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ ((1 - (α : ℂ) - u) - 1) * Complex.exp (-y) =
        Complex.Gamma (1 - (α : ℂ) - u) := by
      rw [Complex.Gamma_eq_integral (by simp; linarith), Complex.GammaIntegral]
      exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
        rw [Complex.ofReal_exp, Complex.ofReal_neg, mul_comm]
    rw [hΓ]; ring

/-! ### Part 3: Meijer-$G$ evaluation, Gradshteyn–Ryzhik Eq. 7.813.1, and positivity -/

private lemma continuousAt_integral_rpow_exp_mul_lowerIncompleteGamma {α z : ℝ}
    (hα : 0 < α) (hz : 0 < z) :
    ContinuousAt (fun x : ℝ ↦
      ∫ y in Ioi (0 : ℝ), y ^ (-α) * Real.exp (-y) * TauCeti.lowerIncompleteGamma α (x * y)) z := by
  let F : ℝ → ℝ → ℝ := fun x y ↦
    y ^ (-α) * Real.exp (-y) * TauCeti.lowerIncompleteGamma α (x * y)
  let bound : ℝ → ℝ := fun y ↦ ((2 * z) ^ α / α) * Real.exp (-y)
  have hbound_int : Integrable bound (volume.restrict (Ioi (0 : ℝ))) := by
    have h := (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul ((2 * z) ^ α / α)
    exact IntegrableOn.congr_fun h (fun y _ ↦ by simp only [bound, neg_one_mul]) measurableSet_Ioi
  refine MeasureTheory.continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
  · refine Eventually.of_forall fun x ↦ ?_
    exact (((measurable_id.pow_const (-α)).mul (Real.measurable_exp.comp measurable_id.neg)).mul
      ((TauCeti.continuous_lowerIncompleteGamma α).measurable.comp
        (measurable_const.mul measurable_id))).aestronglyMeasurable
  · have hmem : Ioo (0 : ℝ) (2 * z) ∈ 𝓝 z := isOpen_Ioo.mem_nhds ⟨hz, by linarith⟩
    filter_upwards [hmem] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    have hnn : 0 ≤ F x y := mul_nonneg (mul_nonneg (Real.rpow_nonneg hy.le _) (Real.exp_nonneg _))
      (TauCeti.lowerIncompleteGamma_nonneg α (x * y))
    rw [Real.norm_of_nonneg hnn]
    have hpow_le : x ^ α ≤ (2 * z) ^ α := Real.rpow_le_rpow hx.1.le hx.2.le hα.le
    calc F x y = (y ^ (-α) * TauCeti.lowerIncompleteGamma α (x * y)) * Real.exp (-y) := by
          dsimp only [F]; ring
      _ ≤ (x ^ α / α) * Real.exp (-y) :=
          mul_le_mul_of_nonneg_right (rpow_neg_mul_lowerIncompleteGamma_le hα hx.1.le hy)
            (Real.exp_nonneg _)
      _ ≤ ((2 * z) ^ α / α) * Real.exp (-y) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow_le hα.le) (Real.exp_nonneg _)
  · refine Eventually.of_forall fun y ↦ ?_
    exact continuousAt_const.mul
      ((TauCeti.continuous_lowerIncompleteGamma α).continuousAt.comp
        (continuousAt_id.mul continuousAt_const))

private lemma meijerGKernel_two_two_eq {α : ℝ} {u : ℂ} (hu : u.re < 0) :
    Complex.meijerGKernel 1 2 (fun j : Fin 2 ↦ ((![α, 1] j : ℝ) : ℂ))
        (fun k : Fin 2 ↦ ((![α, 0] k : ℝ) : ℂ)) u =
      Complex.Gamma ((α : ℂ) + u) * Complex.Gamma (1 - (α : ℂ) - u) / (-u) := by
  have hnu : 0 < (-u).re := by simp [hu]
  have hnu_ne : -u ≠ 0 := fun h ↦ by simp [h] at hnu
  have hΓnu : Complex.Gamma (-u) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hnu
  rw [Complex.meijerGKernel_def, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Nat.zero_lt_one, Nat.lt_irrefl,
    show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide, ↓reduceIte,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, Complex.ofReal_one,
    sub_zero, sub_self, zero_sub]
  rw [show (1 : ℂ) - u = (-u) + 1 by ring, Complex.Gamma_add_one (-u) hnu_ne]
  field_simp [hnu_ne, hΓnu]

private lemma verticalIntegrable_gamma_mul_gamma_div_neg {α σ : ℝ}
    (hσ₁ : -α < σ) (hσ₂ : σ < 1 - α) (hσ₃ : σ < 0) :
    Complex.VerticalIntegrable
      (fun u : ℂ ↦ Complex.Gamma ((α : ℂ) + u) * Complex.Gamma (1 - (α : ℂ) - u) / (-u)) σ := by
  have hΓ_int : Integrable (fun t : ℝ ↦
      Complex.Gamma (((α + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) volume :=
    Complex.verticalIntegrable_Gamma fun n _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcont2 : Continuous (fun t : ℝ ↦
      Complex.Gamma (1 - (α : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I))) := by
    refine continuous_iff_continuousAt.mpr fun t ↦
      (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).continuousAt.comp (by fun_prop)
    have hr := congrArg Complex.re hm; simp at hr; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hdenom : Continuous (fun t : ℝ ↦ -((σ : ℂ) + (t : ℂ) * Complex.I)) :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦
      Complex.Gamma ((α : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I)) *
        Complex.Gamma (1 - (α : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I)) /
        (-((σ : ℂ) + (t : ℂ) * Complex.I))) volume := by
    simp_rw [div_eq_mul_inv]
    refine AEStronglyMeasurable.mul (AEStronglyMeasurable.mul ?_ hcont2.aestronglyMeasurable)
      hdenom.measurable.inv.aestronglyMeasurable
    simpa [Complex.ofReal_add, add_assoc] using hΓ_int.aestronglyMeasurable
  have hC : Integrable (fun t : ℝ ↦
      ((-σ)⁻¹ * Real.Gamma (1 - α - σ)) *
        ‖Complex.Gamma (((α + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) volume :=
    hΓ_int.norm.const_mul ((-σ)⁻¹ * Real.Gamma (1 - α - σ))
  refine hC.mono' hmeas (Eventually.of_forall fun t ↦ ?_)
  have hnorm_u : -σ ≤ ‖-((σ : ℂ) + (t : ℂ) * Complex.I)‖ :=
    calc -σ = |(-((σ : ℂ) + (t : ℂ) * Complex.I)).re| := by
          simp [abs_of_pos (neg_pos.mpr hσ₃)]
      _ ≤ ‖-((σ : ℂ) + (t : ℂ) * Complex.I)‖ := Complex.abs_re_le_norm _
  have hinv_le : ‖-((σ : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ ≤ (-σ)⁻¹ :=
    inv_anti₀ (neg_pos.mpr hσ₃) hnorm_u
  have hre2 : 0 < (1 - (α : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I)).re := by simp; linarith
  have hΓ2_le : ‖Complex.Gamma (1 - (α : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      Real.Gamma (1 - α - σ) := by
    simpa [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, sub_sub] using Complex.norm_Gamma_le_Gamma_re hre2
  rw [norm_div, norm_mul, div_eq_inv_mul,
    show (α : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I) =
      ((α + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I by push_cast; ring]
  have h1 : ‖-((σ : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ *
        (‖Complex.Gamma (((α + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
          ‖Complex.Gamma (1 - (α : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I))‖) ≤
      (-σ)⁻¹ *
        (‖Complex.Gamma (((α + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ * Real.Gamma (1 - α - σ)) :=
    mul_le_mul hinv_le (mul_le_mul_of_nonneg_left hΓ2_le (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (inv_nonneg.mpr (neg_pos.mpr hσ₃).le)
  linarith

/-- Meijer-$G$ evaluation of the normalized Laplace–lower-incomplete-Gamma integral
(Gradshteyn–Ryzhik Eq. 7.813.1): for $\alpha > 0$ and $z > 0$,
$G^{1,2}_{2,2}(z \mid \alpha, 1 ; \alpha, 0) =
\int_0^\infty y^{-\alpha} e^{-y} \gamma(\alpha, z y)\,\mathrm{d}y$. -/
theorem meijerG_two_two_eq_integral_lowerIncompleteGamma {α z : ℝ} (hα : 0 < α) (hz : 0 < z) :
    meijerG 1 2 ![α, 1] ![α, 0] z =
      ∫ y in Ioi (0 : ℝ), y ^ (-α) * Real.exp (-y) * TauCeti.lowerIncompleteGamma α (z * y) := by
  have hsep : MeijerGSeparated 1 2 ![α, 1] ![α, 0] := by
    rw [meijerGSeparated_iff]
    refine ⟨by decide, le_rfl, fun j k hj hk ↦ ?_⟩
    fin_cases k
    · fin_cases j
      · simp
      · simp [hα]
    · exact absurd hk (by decide)
  have hvalid := meijerGValidAbscissa_iff.mp (meijerGValidAbscissa_meijerGAbscissa hsep)
  set σ : ℝ := meijerGAbscissa 1 2 ![α, 1] ![α, 0]
  have hσ₁ : -α < σ := by simpa using hvalid.2.2.1 0 (by decide)
  have hσ₂a : σ < 1 - α := by simpa using hvalid.2.2.2 0 (by decide)
  have hσ₂b : σ < 0 := by simpa using hvalid.2.2.2 1 (by decide)
  have hσ₂ : σ < min (1 - α) 0 := lt_min hσ₂a hσ₂b
  have hcont := continuousAt_integral_rpow_exp_mul_lowerIncompleteGamma hα hz
  have hconv := (hasMellin_integral_rpow_exp_mul_lowerIncompleteGamma hα (u := (σ : ℂ))
    (by simpa using hσ₁) (by simpa using hσ₂)).1
  have hmellin : ∀ t : ℝ,
      mellin (fun x : ℝ ↦
        ((∫ y in Ioi (0 : ℝ),
          y ^ (-α) * Real.exp (-y) * TauCeti.lowerIncompleteGamma α (x * y) : ℝ) : ℂ))
        ((σ : ℂ) + (t : ℂ) * Complex.I) =
      Complex.meijerGKernel 1 2 (fun j : Fin 2 ↦ ((![α, 1] j : ℝ) : ℂ))
        (fun k : Fin 2 ↦ ((![α, 0] k : ℝ) : ℂ)) ((σ : ℂ) + (t : ℂ) * Complex.I) := fun t ↦ by
    have hu₁ : -α < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by simp [hσ₁]
    have hu₂ : ((σ : ℂ) + (t : ℂ) * Complex.I).re < min (1 - α) 0 := by simp [hσ₂]
    have hu_neg : ((σ : ℂ) + (t : ℂ) * Complex.I).re < 0 := by simp [hσ₂b]
    rw [(hasMellin_integral_rpow_exp_mul_lowerIncompleteGamma hα hu₁ hu₂).2,
      meijerGKernel_two_two_eq hu_neg]
  have hvert : Complex.VerticalIntegrable
      (Complex.meijerGKernel 1 2 (fun j : Fin 2 ↦ ((![α, 1] j : ℝ) : ℂ))
        (fun k : Fin 2 ↦ ((![α, 0] k : ℝ) : ℂ))) σ :=
    (verticalIntegrable_gamma_mul_gamma_div_neg hσ₁ hσ₂a hσ₂b).congr
      (Eventually.of_forall fun _ ↦ (meijerGKernel_two_two_eq (by simp [hσ₂b])).symm)
  exact meijerG_eq_of_mellin hz hsep hcont hconv hmellin hvert

/-- Scaled Laplace transform of $x \mapsto x^{-\alpha} \gamma(\alpha, \mu x)$
(Gradshteyn–Ryzhik Eq. 7.813.1): for $\alpha, \lambda, \mu > 0$,
$\int_0^\infty x^{-\alpha} e^{-\lambda x} \gamma(\alpha, \mu x)\,\mathrm{d}x =
\lambda^{\alpha - 1} G^{1,2}_{2,2}(\mu / \lambda \mid \alpha, 1 ; \alpha, 0)$. -/
theorem integral_rpow_exp_mul_lowerIncompleteGamma {α lam μ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hμ : 0 < μ) :
    ∫ x in Ioi (0 : ℝ), x ^ (-α) * Real.exp (-lam * x) * TauCeti.lowerIncompleteGamma α (μ * x) =
      lam ^ (α - 1) * meijerG 1 2 ![α, 1] ![α, 0] (μ / lam) := by
  rw [meijerG_two_two_eq_integral_lowerIncompleteGamma hα (div_pos hμ hlam)]
  have hsub := integral_comp_mul_left_Ioi
    (fun y : ℝ ↦ y ^ (-α) * Real.exp (-y) * TauCeti.lowerIncompleteGamma α ((μ / lam) * y))
    (0 : ℝ) (b := lam) hlam
  rw [mul_zero, smul_eq_mul] at hsub
  have hmul : ∫ y in Ioi (0 : ℝ),
        y ^ (-α) * Real.exp (-y) * TauCeti.lowerIncompleteGamma α ((μ / lam) * y) =
      lam * ∫ x in Ioi (0 : ℝ),
        (lam * x) ^ (-α) * Real.exp (-(lam * x)) *
          TauCeti.lowerIncompleteGamma α ((μ / lam) * (lam * x)) := by
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
  rw [hmul, ← mul_assoc, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [Real.mul_rpow hlam.le hx.le, show -(lam * x) = -lam * x by ring,
    show (μ / lam) * (lam * x) = μ * x by field_simp]
  have hpow : lam ^ (α - 1) * lam * lam ^ (-α) = 1 := by
    conv_lhs => rw [(show lam ^ (α - 1) * lam =
      lam ^ (α - 1) * lam ^ (1 : ℝ) by rw [Real.rpow_one])]
    rw [← Real.rpow_add hlam, ← Real.rpow_add hlam, show (α - 1) + 1 + -α = 0 by ring,
      Real.rpow_zero]
  linear_combination
    -(x ^ (-α) * Real.exp (-lam * x) * TauCeti.lowerIncompleteGamma α (μ * x)) * hpow

/-- Strict positivity of $G^{1,2}_{2,2}(z \mid \alpha, 1 ; \alpha, 0)$ for $\alpha, z > 0$. -/
theorem meijerG_two_two_pos {α z : ℝ} (hα : 0 < α) (hz : 0 < z) :
    0 < meijerG 1 2 ![α, 1] ![α, 0] z := by
  rw [meijerG_two_two_eq_integral_lowerIncompleteGamma hα hz]
  let f : ℝ → ℝ := fun y ↦ y ^ (-α) * Real.exp (-y) * TauCeti.lowerIncompleteGamma α (z * y)
  have hint : IntegrableOn f (Ioi 0) :=
    IntegrableOn.congr_fun (integrableOn_rpow_exp_mul_lowerIncompleteGamma hα one_pos hz)
      (fun y _ ↦ by simp only [f, neg_one_mul]) measurableSet_Ioi
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hy.le _) (Real.exp_nonneg _))
      (TauCeti.lowerIncompleteGamma_nonneg α (z * y))
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsub : Ioi (0 : ℝ) ⊆ Function.support f ∩ Ioi (0 : ℝ) := fun y (hy : 0 < y) ↦ by
    refine ⟨?_, hy⟩
    have hγ_pos : 0 < TauCeti.lowerIncompleteGamma α (z * y) := by
      have hreg := TauCeti.regularizedGamma_pos hα (mul_pos hz hy)
      rw [TauCeti.regularizedGamma_eq_div] at hreg
      exact (div_pos_iff_of_pos_right (Real.Gamma_pos_of_pos hα)).mp hreg
    exact ne_of_gt (mul_pos (mul_pos (Real.rpow_pos_of_pos hy _) (Real.exp_pos _)) hγ_pos)
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

/-! ### Part 4: Closed-form Frullani evaluation at $\alpha = 1$ -/

private lemma integrableOn_frullani_integrand {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun y : ℝ ↦ y⁻¹ * Real.exp (-y) * (1 - Real.exp (-(x * y)))) (Ioi 0) := by
  have hdom : IntegrableOn (fun y : ℝ ↦ x * Real.exp (-y)) (Ioi 0) := by
    have h := (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul x
    exact IntegrableOn.congr_fun h (fun y _ ↦ by simp only [neg_one_mul]) measurableSet_Ioi
  have hmeas : Measurable (fun y : ℝ ↦ y⁻¹ * Real.exp (-y) * (1 - Real.exp (-(x * y)))) :=
    ((measurable_id.inv.mul (Real.measurable_exp.comp measurable_id.neg)).mul
      (measurable_const.sub
        (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg)))
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
  have h1 : 0 ≤ 1 - Real.exp (-(x * y)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hx hy.le)))
  have h2 : 1 - Real.exp (-(x * y)) ≤ x * y := by
    linarith [Real.add_one_le_exp (-(x * y))]
  have hnn : 0 ≤ y⁻¹ * Real.exp (-y) * (1 - Real.exp (-(x * y))) :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr hy.le) (Real.exp_nonneg _)) h1
  rw [Real.norm_of_nonneg hnn]
  calc y⁻¹ * Real.exp (-y) * (1 - Real.exp (-(x * y)))
      ≤ y⁻¹ * Real.exp (-y) * (x * y) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (inv_nonneg.mpr hy.le) (Real.exp_nonneg _))
    _ = x * Real.exp (-y) := by field_simp [hy.ne']

private lemma hasDerivAt_frullani_integral {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    HasDerivAt
      (fun x : ℝ ↦ ∫ y in Ioi (0 : ℝ), y⁻¹ * Real.exp (-y) * (1 - Real.exp (-(x * y))))
      (1 + x₀)⁻¹ x₀ := by
  let F : ℝ → ℝ → ℝ := fun x y ↦ y⁻¹ * Real.exp (-y) * (1 - Real.exp (-(x * y)))
  let F' : ℝ → ℝ → ℝ := fun x y ↦ Real.exp (-(1 + x) * y)
  let bound : ℝ → ℝ := fun y ↦ Real.exp (-(1 / 2 : ℝ) * y)
  have hbound_int : Integrable bound (volume.restrict (Ioi (0 : ℝ))) :=
    integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0
  have hs : Ioi (-(1 / 2 : ℝ)) ∈ 𝓝 x₀ :=
    isOpen_Ioi.mem_nhds (mem_Ioi.mpr (by linarith : -(1 / 2 : ℝ) < x₀))
  have hderiv : HasDerivAt (fun x : ℝ ↦ ∫ y in Ioi (0 : ℝ), F x y)
      (∫ y in Ioi (0 : ℝ), F' x₀ y) x₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (bound := bound) hs ?_ (integrableOn_frullani_integrand hx₀) ?_ ?_ hbound_int ?_).2
    · refine Eventually.of_forall fun x ↦ ?_
      exact ((measurable_id.inv.mul (Real.measurable_exp.comp measurable_id.neg)).mul
        (measurable_const.sub
          (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg))).aestronglyMeasurable
    · exact (Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y) x (hx : -(1 / 2) < x)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (by nlinarith)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y) x _
      have h1 : HasDerivAt (fun t : ℝ ↦ -(t * y)) (-y) x :=
        ((hasDerivAt_id x).mul_const y).neg.congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-(t * y)))
          (y * Real.exp (-(x * y))) x :=
        (h1.exp.const_sub 1).congr_deriv (by ring)
      refine (h2.const_mul (y⁻¹ * Real.exp (-y))).congr_deriv ?_
      dsimp only [F']
      rw [show -(1 + x) * y = -y + -(x * y) by ring, Real.exp_add]
      field_simp [hy.ne']
  have hval : ∫ y in Ioi (0 : ℝ), F' x₀ y = (1 + x₀)⁻¹ := by
    have h := integral_exp_mul_Ioi (a := -(1 + x₀)) (by linarith) (0 : ℝ)
    rw [mul_zero, Real.exp_zero, div_neg, neg_div, neg_neg, one_div] at h
    exact h
  rwa [hval] at hderiv

/-- Closed-form Frullani evaluation at $\alpha = 1$:
$G^{1,2}_{2,2}(z \mid 1, 1 ; 1, 0) = \log(1 + z)$ for $z > 0$. -/
theorem meijerG_two_two_one_one {z : ℝ} (hz : 0 < z) :
    meijerG 1 2 ![1, 1] ![1, 0] z = Real.log (1 + z) := by
  rw [meijerG_two_two_eq_integral_lowerIncompleteGamma zero_lt_one hz]
  let G : ℝ → ℝ := fun x ↦
    (∫ y in Ioi (0 : ℝ), y⁻¹ * Real.exp (-y) * (1 - Real.exp (-(x * y)))) - Real.log (1 + x)
  have hG_deriv : ∀ x ∈ Icc (0 : ℝ) z, HasDerivAt G 0 x := fun x hx ↦ by
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 + x)⁻¹ x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id x).const_add 1
      simpa using h1.log (by linarith [hx.1] : 1 + x ≠ 0)
    have hsub := (hasDerivAt_frullani_integral hx.1).sub hlog
    rw [sub_self] at hsub
    exact hsub
  have hG_cont : ContinuousOn G (Icc (0 : ℝ) z) := fun x hx ↦
    (hG_deriv x hx).continuousAt.continuousWithinAt
  have hG_le : G 0 ≤ G z :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) z) hG_cont
      (fun x hx ↦ (hG_deriv x (interior_subset hx)).hasDerivWithinAt)
      (fun _ _ ↦ le_rfl) ⟨le_rfl, hz.le⟩ ⟨hz.le, le_rfl⟩ hz.le
  have hG_ge : G z ≤ G 0 :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) z) hG_cont
      (fun x hx ↦ (hG_deriv x (interior_subset hx)).hasDerivWithinAt)
      (fun _ _ ↦ le_rfl) ⟨le_rfl, hz.le⟩ ⟨hz.le, le_rfl⟩ hz.le
  have hG_eq : G z = G 0 := le_antisymm hG_ge hG_le
  have hG0 : G 0 = 0 := by simp [G]
  have hF_eq : ∫ y in Ioi (0 : ℝ), y⁻¹ * Real.exp (-y) * (1 - Real.exp (-(z * y))) =
      Real.log (1 + z) := by
    have hsub : G z = 0 := hG_eq.trans hG0
    dsimp only [G] at hsub
    linarith
  rw [← hF_eq]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
  rw [Real.rpow_neg_one, TauCeti.lowerIncompleteGamma_one (mul_nonneg hz.le hy.le)]

end Real

end
