module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Directional and Isotropic Heisenberg–Pauli–Weyl Uncertainty and Gaussian Saturation

On a finite-dimensional real inner product space $E$ equipped with Borel Lebesgue measure, this
module proves the directional and $d$-dimensional isotropic Heisenberg–Pauli–Weyl uncertainty
inequalities for complex-valued Schwartz functions $f \in \mathcal{S}(E, \mathbb{C})$, computes the
exact $L^2$ mass and spatial/frequency second moments of centered real-parameter Gaussians
`SchwartzMap.gaussian` $g_a(x) = e^{-a\|x\|^2}$ ($a > 0$), and establishes exact Gaussian
saturation in both directional and isotropic forms.

## Main declarations

* `SchwartzMap.directional_heisenberg_uncertainty`,
  `SchwartzMap.isotropic_heisenberg_uncertainty`: directional and $d$-dimensional isotropic
  Heisenberg–Pauli–Weyl uncertainty inequalities on $\mathcal{S}(E, \mathbb{C})$.
* `SchwartzMap.lineDerivOp_gaussian_real_apply`, `SchwartzMap.fourier_gaussian_real_apply`,
  `SchwartzMap.integral_norm_gaussian_sq`, `SchwartzMap.integral_norm_gaussian_sq_pos`,
  `SchwartzMap.integral_inner_sq_norm_gaussian_sq`,
  `SchwartzMap.integral_inner_sq_norm_gaussian_sq_pos`,
  `SchwartzMap.integral_inner_sq_norm_fourier_gaussian_sq`,
  `SchwartzMap.integral_inner_sq_norm_fourier_gaussian_sq_pos`,
  `SchwartzMap.directional_heisenberg_eq_gaussian`,
  `SchwartzMap.integral_norm_sq_mul_norm_gaussian_sq`,
  `SchwartzMap.integral_norm_sq_mul_norm_gaussian_sq_pos`,
  `SchwartzMap.integral_norm_sq_mul_norm_fourier_gaussian_sq`,
  `SchwartzMap.integral_norm_sq_mul_norm_fourier_gaussian_sq_pos`,
  `SchwartzMap.isotropic_heisenberg_eq_gaussian`: exact Gaussian derivatives, Fourier transform,
  second moments, strict positivity, and saturation of directional and isotropic uncertainty.

## References

* Won Sang Chung, Georg Junker, Luis M. Nieto, Hassan Hassanabadi, *A new time-dependent quantum
  theory based on Tsallis' distribution*, arXiv:2505.05419 (2025) (source licensed under CC BY
  4.0).
-/

public section

open MeasureTheory Complex
open scoped FourierTransform SchwartzMap RealInnerProductSpace Real LineDeriv

namespace SchwartzMap

/-! ### Directional and Isotropic Heisenberg–Pauli–Weyl Uncertainty -/

section HeisenbergDerivAux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma hasDerivAt_inner_mul_norm_sq_translate (g : 𝓢(E, ℂ)) {e : E} (he : ‖e‖ = 1)
    (x : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ⟪x + s • e, e⟫ * ‖g (x + s • e)‖ ^ 2)
      (‖g (x + t • e)‖ ^ 2 +
        2 * ⟪x + t • e, e⟫ * (star (g (x + t • e)) * ∂_{e} g (x + t • e)).re) t := by
  have hcurve : HasDerivAt (fun s : ℝ ↦ x + s • e) e t := by
    have hc := (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const e)
    rw [zero_add, one_smul] at hc
    exact hc
  have h1 : HasDerivAt (fun s : ℝ ↦ ⟪x + s • e, e⟫) 1 t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ ⟪x, e⟫ + s * 1) (0 + 1 * 1) t :=
      (hasDerivAt_const t ⟪x, e⟫).add ((hasDerivAt_id t).mul_const (1 : ℝ))
    rw [mul_one, zero_add] at hlin
    refine hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    simp [inner_add_left, inner_smul_left, he]
  have hg_fderiv :
      HasFDerivAt (g : E → ℂ) (fderiv ℝ (g : E → ℂ) (x + t • e)) (x + t • e) :=
    ((g.smooth 1).differentiable one_ne_zero (x + t • e)).hasFDerivAt
  have hg_comp : HasDerivAt (fun s : ℝ ↦ g (x + s • e)) (∂_{e} g (x + t • e)) t := by
    rw [lineDerivOp_apply_eq_fderiv]
    exact hg_fderiv.comp_hasDerivAt t hcurve
  have hre_comp : HasDerivAt (fun s : ℝ ↦ (g (x + s • e)).re) (∂_{e} g (x + t • e)).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hg_comp
  have him_comp : HasDerivAt (fun s : ℝ ↦ (g (x + s • e)).im) (∂_{e} g (x + t • e)).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hg_comp
  have hnorm_sq : HasDerivAt (fun s : ℝ ↦ ‖g (x + s • e)‖ ^ 2)
      (2 * (star (g (x + t • e)) * ∂_{e} g (x + t • e)).re) t := by
    have hsq_eq (s : ℝ) : ‖g (x + s • e)‖ ^ 2 =
        (g (x + s • e)).re * (g (x + s • e)).re +
          (g (x + s • e)).im * (g (x + s • e)).im := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hd := (hre_comp.mul hre_comp).add (him_comp.mul him_comp)
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall hsq_eq)).congr_deriv ?_
    simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  exact (h1.mul hnorm_sq).congr_deriv (by ring)

end HeisenbergDerivAux

section HeisenbergUncertainty

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Squared $L^2$ Plancherel identity in integral form for complex-valued Schwartz functions:
$\int_E \|\mathcal{F}g(\xi)\|^2\,\mathrm{d}\xi = \int_E \|g(x)\|^2\,\mathrm{d}x$. -/
private theorem integral_norm_fourier_sq_eq (g : 𝓢(E, ℂ)) :
    ∫ ξ : E, ‖𝓕 g ξ‖ ^ 2 = ∫ x : E, ‖g x‖ ^ 2 := by
  have h1 : ∫ ξ : E, ‖𝓕 g ξ‖ ^ 2 = ‖(𝓕 g).toLp 2‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [(𝓕 g).coeFn_toLp (p := 2) (by norm_num)] with ξ hξ
    rw [hξ]
  have h2 : ∫ x : E, ‖g x‖ ^ 2 = ‖g.toLp 2‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [g.coeFn_toLp (p := 2) (by norm_num)] with x hx
    rw [hx]
  rw [h1, h2, norm_fourier_toL2_eq]

/-- Plancherel identity for a directional derivative of a complex-valued Schwartz function:
$\int_E \|\partial_v g(x)\|^2\,\mathrm{d}x = 4\pi^2 \int_E \langle \xi, v \rangle^2
\|\mathcal{F}g(\xi)\|^2\,\mathrm{d}\xi$. -/
private theorem integral_norm_lineDerivOp_sq (g : 𝓢(E, ℂ)) (v : E) :
    ∫ x : E, ‖∂_{v} g x‖ ^ 2 =
      4 * Real.pi ^ 2 * ∫ ξ : E, ⟪ξ, v⟫ ^ 2 * ‖𝓕 g ξ‖ ^ 2 := by
  rw [← integral_norm_fourier_sq_eq (∂_{v} g), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [fourier_lineDerivOp_apply, smul_eq_mul, norm_mul, norm_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
  ring

/-- Shifted second-moment integrability for a Schwartz function along any vector $v \in E$. -/
private theorem integrable_inner_sub_sq_mul_norm_sq (f : 𝓢(E, ℂ)) (x₀ v : E) :
    Integrable (fun x : E ↦ ⟪x - x₀, v⟫ ^ 2 * ‖f x‖ ^ 2) volume := by
  have hnorm_int : Integrable (fun x : E ↦ ‖x - x₀‖ ^ 2 * ‖f x‖ ^ 2) volume := by
    have h0 := (f.compSubConstCLM ℝ (-x₀)).integrable_norm_pow_mul_norm_sq (μ := volume) 2
    have hcomp := h0.comp_sub_right x₀
    refine hcomp.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [compSubConstCLM_apply]
  refine (hnorm_int.const_mul (‖v‖ ^ 2)).mono'
    ((((continuous_id.sub continuous_const).inner continuous_const).pow 2).mul
      (f.continuous.norm.pow 2)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hcs : ⟪x - x₀, v⟫ ^ 2 ≤ ‖x - x₀‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (x - x₀) v) 2
  calc ⟪x - x₀, v⟫ ^ 2 * ‖f x‖ ^ 2
      ≤ (‖x - x₀‖ ^ 2 * ‖v‖ ^ 2) * ‖f x‖ ^ 2 := by gcongr
    _ = ‖v‖ ^ 2 * (‖x - x₀‖ ^ 2 * ‖f x‖ ^ 2) := by ring

private lemma exists_integrable_bound_deriv_translate (g : 𝓢(E, ℂ)) {e : E} (he : ‖e‖ = 1) :
    ∃ bound : E → ℝ, Integrable bound volume ∧
      ∀ (x : E) (t : ℝ), t ∈ Metric.ball (0 : ℝ) 1 →
        ‖‖g (x + t • e)‖ ^ 2 +
          2 * ⟪x + t • e, e⟫ * (star (g (x + t • e)) * ∂_{e} g (x + t • e)).re‖ ≤ bound x := by
  set p := Measure.integrablePower (volume : Measure E)
  set M₀ : ℝ := SchwartzMap.seminorm ℝ 0 0 g
  set M₁ : ℝ := 2 ^ p * (Finset.Iic (p, 0)).sup (fun n ↦ SchwartzMap.seminorm ℝ n.1 n.2) g
  set D₁ : ℝ := 2 ^ (1 + p) *
    (Finset.Iic (1 + p, 0)).sup (fun n ↦ SchwartzMap.seminorm ℝ n.1 n.2) (∂_{e} g)
  set C_dom : ℝ := (2 : ℝ) ^ p * (M₀ * M₁ + 2 * M₀ * (D₁ + M₁))
  have hM₀_nn : 0 ≤ M₀ := apply_nonneg _ _
  refine ⟨fun x ↦ C_dom * (1 + ‖x‖) ^ (-(p : ℝ)),
    (Measure.integrable_pow_neg_integrablePower (volume : Measure E)).const_mul C_dom,
    fun x t ht ↦ ?_⟩
  set y := x + t • e
  have ht_lt : |t| < 1 := by simpa [Real.dist_eq] using ht
  have hy_le : 1 + ‖x‖ ≤ 2 * (1 + ‖y‖) := by
    have hnorm_x : ‖x‖ ≤ ‖y‖ + |t| * ‖e‖ := by
      rw [show x = y - t • e by simp [y]]
      exact (norm_sub_le y (t • e)).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
    rw [he, mul_one] at hnorm_x
    linarith [norm_nonneg y]
  have hpow_le : (1 + ‖y‖) ^ (-(p : ℝ)) ≤ (2 : ℝ) ^ p * (1 + ‖x‖) ^ (-(p : ℝ)) := by
    have h1x : 0 < 1 + ‖x‖ := by positivity
    have h1y : 0 < 1 + ‖y‖ := by positivity
    rw [Real.rpow_neg h1y.le, Real.rpow_neg h1x.le, Real.rpow_natCast, Real.rpow_natCast,
      inv_le_iff_one_le_mul₀ (by positivity)]
    have hp_ineq : (1 + ‖x‖) ^ p ≤ 2 ^ p * (1 + ‖y‖) ^ p := by
      simpa only [mul_pow] using pow_le_pow_left₀ h1x.le hy_le p
    calc (1 : ℝ) = (1 + ‖x‖) ^ p * ((1 + ‖x‖) ^ p)⁻¹ :=
          (mul_inv_cancel₀ (pow_ne_zero p h1x.ne')).symm
      _ ≤ (2 ^ p * (1 + ‖y‖) ^ p) * ((1 + ‖x‖) ^ p)⁻¹ :=
          mul_le_mul_of_nonneg_right hp_ineq (by positivity)
      _ = 2 ^ p * ((1 + ‖x‖) ^ p)⁻¹ * (1 + ‖y‖) ^ p := by ring
  have hg0 : ‖g y‖ ≤ M₀ := g.norm_le_seminorm ℝ y
  have hg_dec : ‖g y‖ ≤ M₁ * (1 + ‖y‖) ^ (-(p : ℝ)) := by
    have hdec := g.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (p, 0)) le_rfl le_rfl y
    rw [norm_iteratedFDeriv_zero] at hdec
    calc ‖g y‖ = (1 + ‖y‖) ^ p * ‖g y‖ * (1 + ‖y‖) ^ (-(p : ℝ)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_natCast]; field_simp
      _ ≤ M₁ * (1 + ‖y‖) ^ (-(p : ℝ)) := by gcongr
  have hdg_dec : (1 + ‖y‖) * ‖∂_{e} g y‖ ≤ D₁ * (1 + ‖y‖) ^ (-(p : ℝ)) := by
    have hdec1 :=
      (∂_{e} g).one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (1 + p, 0)) le_rfl le_rfl y
    rw [norm_iteratedFDeriv_zero] at hdec1
    calc (1 + ‖y‖) * ‖∂_{e} g y‖
        = (1 + ‖y‖) ^ (1 + p) * ‖∂_{e} g y‖ * (1 + ‖y‖) ^ (-(p : ℝ)) := by
          rw [pow_add, pow_one, Real.rpow_neg (by positivity), Real.rpow_natCast]; field_simp
      _ ≤ D₁ * (1 + ‖y‖) ^ (-(p : ℝ)) := by gcongr
  have hterm1 : ‖g y‖ ^ 2 ≤ M₀ * M₁ * (1 + ‖y‖) ^ (-(p : ℝ)) :=
    (sq ‖g y‖).trans_le ((mul_le_mul hg0 hg_dec (norm_nonneg _) hM₀_nn).trans_eq (by ring))
  have hre_le : |(star (g y) * ∂_{e} g y).re| ≤ ‖g y‖ * ‖∂_{e} g y‖ :=
    (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
  have hin_le : |⟪y, e⟫| ≤ 1 + ‖y‖ := by
    have hcs := abs_real_inner_le_norm y e
    rw [he, mul_one] at hcs; linarith
  have hterm2 : |2 * ⟪y, e⟫ * (star (g y) * ∂_{e} g y).re| ≤
      2 * M₀ * D₁ * (1 + ‖y‖) ^ (-(p : ℝ)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two]
    calc 2 * |⟪y, e⟫| * |(star (g y) * ∂_{e} g y).re|
        ≤ 2 * (1 + ‖y‖) * (‖g y‖ * ‖∂_{e} g y‖) := by gcongr
      _ = 2 * ‖g y‖ * ((1 + ‖y‖) * ‖∂_{e} g y‖) := by ring
      _ ≤ 2 * M₀ * (D₁ * (1 + ‖y‖) ^ (-(p : ℝ))) := by gcongr
      _ = 2 * M₀ * D₁ * (1 + ‖y‖) ^ (-(p : ℝ)) := by ring
  have hF'_le :
      ‖‖g y‖ ^ 2 + 2 * ⟪y, e⟫ * (star (g y) * ∂_{e} g y).re‖ ≤
        (M₀ * M₁ + 2 * M₀ * (D₁ + M₁)) * (1 + ‖y‖) ^ (-(p : ℝ)) := by
    calc ‖‖g y‖ ^ 2 + 2 * ⟪y, e⟫ * (star (g y) * ∂_{e} g y).re‖
        ≤ |‖g y‖ ^ 2| + |2 * ⟪y, e⟫ * (star (g y) * ∂_{e} g y).re| := abs_add_le _ _
      _ = ‖g y‖ ^ 2 + |2 * ⟪y, e⟫ * (star (g y) * ∂_{e} g y).re| := by
          rw [abs_of_nonneg (sq_nonneg _)]
      _ ≤ M₀ * M₁ * (1 + ‖y‖) ^ (-(p : ℝ)) + 2 * M₀ * D₁ * (1 + ‖y‖) ^ (-(p : ℝ)) :=
          add_le_add hterm1 hterm2
      _ ≤ (M₀ * M₁ + 2 * M₀ * (D₁ + M₁)) * (1 + ‖y‖) ^ (-(p : ℝ)) := by
          have : 0 ≤ (1 + ‖y‖) ^ (-(p : ℝ)) := by positivity
          have : 0 ≤ M₁ := by positivity
          nlinarith
  have hC_nn : 0 ≤ M₀ * M₁ + 2 * M₀ * (D₁ + M₁) := by positivity
  exact hF'_le.trans ((mul_le_mul_of_nonneg_left hpow_le hC_nn).trans_eq
    (by simp only [C_dom]; ring))

/-- Integration by parts along a unit vector $e \in E$ for a centered Schwartz function $g \in
\mathcal{S}(E, \mathbb{C})$, obtained by differentiating the translation-invariant integral
$t \mapsto \int_E \langle x + t e, e \rangle \|g(x + t e)\|^2\,\mathrm{d}x$ at $t = 0$. -/
private theorem integral_norm_sq_eq_neg_two_mul_integral_inner_re_lineDeriv (g : 𝓢(E, ℂ))
    {e : E} (he : ‖e‖ = 1) :
    ∫ x : E, ‖g x‖ ^ 2 = -2 * ∫ x : E, ⟪x, e⟫ * (star (g x) * ∂_{e} g x).re := by
  set F : ℝ → E → ℝ := fun t x ↦ ⟪x + t • e, e⟫ * ‖g (x + t • e)‖ ^ 2
  set F' : ℝ → E → ℝ := fun t x ↦
    ‖g (x + t • e)‖ ^ 2 +
      2 * ⟪x + t • e, e⟫ * (star (g (x + t • e)) * ∂_{e} g (x + t • e)).re
  have hconst (t : ℝ) : ∫ x : E, F t x = ∫ x : E, F 0 x := by
    simp only [F, zero_smul, add_zero]
    exact integral_add_right_eq_self (fun y : E ↦ ⟪y, e⟫ * ‖g y‖ ^ 2) (t • e)
  obtain ⟨bound, hbound_int, hbound_pt⟩ := exists_integrable_bound_deriv_translate g he
  have hF0_int : Integrable (F 0) volume := by
    refine (g.integrable_norm_pow_mul_norm_sq (μ := volume) 1).mono' ?_ (.of_forall fun x ↦ ?_)
    · simp only [F, zero_smul, add_zero]
      exact ((continuous_id.inner continuous_const).mul
        (g.continuous.norm.pow 2)).aestronglyMeasurable
    · simp only [F, zero_smul, add_zero, pow_one, Real.norm_eq_abs, abs_mul]
      rw [abs_of_nonneg (sq_nonneg ‖g x‖)]
      have hcs := abs_real_inner_le_norm x e
      rw [he, mul_one] at hcs
      exact mul_le_mul_of_nonneg_right hcs (sq_nonneg _)
  have hF_meas : ∀ᶠ t in nhds (0 : ℝ), AEStronglyMeasurable (F t) volume :=
    Filter.Eventually.of_forall fun t ↦
      (((continuous_id.add continuous_const).inner continuous_const).mul
        ((g.continuous.comp (continuous_id.add continuous_const)).norm.pow
          2)).aestronglyMeasurable
  have hF'0_meas : AEStronglyMeasurable (F' 0) volume := by
    simp only [F', zero_smul, add_zero]
    exact ((g.continuous.norm.pow 2).add
      (((continuous_const.mul (continuous_id.inner continuous_const)).mul
        (Complex.continuous_re.comp ((continuous_star.comp g.continuous).mul
          (∂_{e} g).continuous))))).aestronglyMeasurable
  obtain ⟨hF'0_int, hderiv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) hF_meas hF0_int hF'0_meas
    (Filter.Eventually.of_forall hbound_pt) hbound_int
    (Filter.Eventually.of_forall fun x t _ ↦ hasDerivAt_inner_mul_norm_sq_translate g he x t)
  have hderiv_zero : HasDerivAt (fun t : ℝ ↦ ∫ x : E, F t x) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (∫ x : E, F 0 x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hconst)
  have hsum_zero : ∫ x : E, F' 0 x = 0 := hderiv_int.unique hderiv_zero
  have hint_g2 : Integrable (fun x : E ↦ ‖g x‖ ^ 2) volume := by
    simpa using g.integrable_norm_pow_mul_norm_sq (μ := volume) 0
  have heq_F'0 : F' 0 = fun x : E ↦ ‖g x‖ ^ 2 + 2 * ⟪x, e⟫ * (star (g x) * ∂_{e} g x).re := by
    ext x
    change ‖g (x + (0 : ℝ) • e)‖ ^ 2 +
        2 * ⟪x + (0 : ℝ) • e, e⟫ *
          (star (g (x + (0 : ℝ) • e)) * ∂_{e} g (x + (0 : ℝ) • e)).re =
      ‖g x‖ ^ 2 + 2 * ⟪x, e⟫ * (star (g x) * ∂_{e} g x).re
    rw [zero_smul, add_zero]
  have hint_ibp : Integrable (fun x : E ↦ 2 * ⟪x, e⟫ * (star (g x) * ∂_{e} g x).re) volume := by
    have hsub := hF'0_int.sub hint_g2
    refine hsub.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    change F' 0 x - ‖g x‖ ^ 2 = 2 * ⟪x, e⟫ * (star (g x) * ∂_{e} g x).re
    rw [congrFun heq_F'0 x, add_sub_cancel_left]
  rw [heq_F'0, integral_add hint_g2 hint_ibp] at hsum_zero
  have hpull : (∫ x : E, 2 * ⟪x, e⟫ * (star (g x) * ∂_{e} g x).re) =
      2 * ∫ x : E, ⟪x, e⟫ * (star (g x) * ∂_{e} g x).re := by
    simp_rw [mul_assoc (2 : ℝ)]
    exact integral_const_mul (2 : ℝ) _
  linarith

/-- Centered directional Heisenberg–Pauli–Weyl uncertainty inequality at $x_0 = \xi_0 = 0$. -/
private theorem directional_heisenberg_centered (g : 𝓢(E, ℂ)) {e : E} (he : ‖e‖ = 1) :
    (∫ x : E, ‖g x‖ ^ 2) ^ 2 ≤
      16 * Real.pi ^ 2 * (∫ x : E, ⟪x, e⟫ ^ 2 * ‖g x‖ ^ 2) *
        (∫ ξ : E, ⟪ξ, e⟫ ^ 2 * ‖𝓕 g ξ‖ ^ 2) := by
  have hibp := integral_norm_sq_eq_neg_two_mul_integral_inner_re_lineDeriv g he
  have htemper : (inner ℝ · e : E → ℝ).HasTemperateGrowth := by fun_prop
  set g_pos : 𝓢(E, ℂ) := smulLeftCLM ℂ (inner ℝ · e) g
  let dg : 𝓢(E, ℂ) := ∂_{e} g
  have hmem_pos : MemLp (g_pos : E → ℂ) (ENNReal.ofReal 2) volume := by
    have h2 : ENNReal.ofReal 2 = 2 := by norm_num
    rw [h2]
    exact g_pos.memLp 2 (by norm_num)
  have hmem_der : MemLp (dg : E → ℂ) (ENNReal.ofReal 2) volume := by
    have h2 : ENNReal.ofReal 2 = 2 := by norm_num
    rw [h2]
    exact dg.memLp 2 (by norm_num)
  have hint_prod : Integrable (fun x : E ↦ |⟪x, e⟫| * ‖g x‖ * ‖∂_{e} g x‖) volume := by
    have hint1 : Integrable (fun x : E ↦ ⟪x, e⟫ ^ 2 * ‖g x‖ ^ 2) volume := by
      simpa using integrable_inner_sub_sq_mul_norm_sq g 0 e
    have hint2 : Integrable (fun x : E ↦ ‖∂_{e} g x‖ ^ 2) volume := by
      have h0 := dg.integrable_norm_pow_mul_norm_sq (μ := volume) 0
      simpa only [dg, pow_zero, one_mul] using h0
    refine ((hint1.add hint2).const_mul (1 / 2 : ℝ)).mono' ?_ (.of_forall fun x ↦ ?_)
    · exact (((continuous_id.inner continuous_const).abs.mul g.continuous.norm).mul
        dg.continuous.norm).aestronglyMeasurable
    · dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (by positivity)]
      have hsq := sq_nonneg (|⟪x, e⟫| * ‖g x‖ - ‖∂_{e} g x‖)
      have habs : (|⟪x, e⟫| * ‖g x‖) ^ 2 = ⟪x, e⟫ ^ 2 * ‖g x‖ ^ 2 := by
        rw [mul_pow, sq_abs]
      nlinarith
  have hcs_int : ∫ x : E, |⟪x, e⟫| * ‖g x‖ * ‖∂_{e} g x‖ ≤
      Real.sqrt (∫ x : E, ⟪x, e⟫ ^ 2 * ‖g x‖ ^ 2) *
        Real.sqrt (∫ x : E, ‖∂_{e} g x‖ ^ 2) := by
    have hhold := integral_mul_norm_le_Lp_mul_Lq (μ := volume) Real.HolderConjugate.two_two
      hmem_pos hmem_der
    refine (le_of_eq ?_).trans (hhold.trans_eq ?_)
    · refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [dg]
      simp [g_pos, smulLeftCLM_apply_apply htemper, mul_assoc]
    · rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
      congr 1
      · congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [Real.rpow_two]
        simp [g_pos, smulLeftCLM_apply_apply htemper, mul_pow]
      · congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only [dg]
        rw [Real.rpow_two]
  have hnorm_le : ∫ x : E, ‖g x‖ ^ 2 ≤
      2 * Real.sqrt (∫ x : E, ⟪x, e⟫ ^ 2 * ‖g x‖ ^ 2) *
        Real.sqrt (∫ x : E, ‖∂_{e} g x‖ ^ 2) := by
    have habs_int :
        |∫ x : E, ⟪x, e⟫ * (star (g x) * ∂_{e} g x).re| ≤
          ∫ x : E, |⟪x, e⟫| * ‖g x‖ * ‖∂_{e} g x‖ := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le hint_prod (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hre : |(star (g x) * ∂_{e} g x).re| ≤ ‖g x‖ * ‖∂_{e} g x‖ :=
        (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
      calc |⟪x, e⟫| * |(star (g x) * ∂_{e} g x).re|
          ≤ |⟪x, e⟫| * (‖g x‖ * ‖∂_{e} g x‖) := by gcongr
        _ = |⟪x, e⟫| * ‖g x‖ * ‖∂_{e} g x‖ := (mul_assoc _ _ _).symm
    have h1 : ∫ x : E, ‖g x‖ ^ 2 ≤ 2 * |∫ x : E, ⟪x, e⟫ * (star (g x) * ∂_{e} g x).re| := by
      have hneg := neg_le_abs (∫ x : E, ⟪x, e⟫ * (star (g x) * ∂_{e} g x).re)
      linarith
    calc ∫ x : E, ‖g x‖ ^ 2
        ≤ 2 * |∫ x : E, ⟪x, e⟫ * (star (g x) * ∂_{e} g x).re| := h1
      _ ≤ 2 * ∫ x : E, |⟪x, e⟫| * ‖g x‖ * ‖∂_{e} g x‖ := by gcongr
      _ ≤ 2 * (Real.sqrt (∫ x : E, ⟪x, e⟫ ^ 2 * ‖g x‖ ^ 2) *
            Real.sqrt (∫ x : E, ‖∂_{e} g x‖ ^ 2)) := by gcongr
      _ = 2 * Real.sqrt (∫ x : E, ⟪x, e⟫ ^ 2 * ‖g x‖ ^ 2) *
            Real.sqrt (∫ x : E, ‖∂_{e} g x‖ ^ 2) := (mul_assoc _ _ _).symm
  have hsq := pow_le_pow_left₀ (integral_nonneg fun _ ↦ sq_nonneg _) hnorm_le 2
  have hpos1 : 0 ≤ ∫ x : E, ⟪x, e⟫ ^ 2 * ‖g x‖ ^ 2 :=
    integral_nonneg fun _ ↦ by positivity
  have hpos2 : 0 ≤ ∫ x : E, ‖∂_{e} g x‖ ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  calc (∫ x : E, ‖g x‖ ^ 2) ^ 2
      ≤ (2 * Real.sqrt (∫ x : E, ⟪x, e⟫ ^ 2 * ‖g x‖ ^ 2) *
          Real.sqrt (∫ x : E, ‖∂_{e} g x‖ ^ 2)) ^ 2 := hsq
    _ = 4 * (∫ x : E, ⟪x, e⟫ ^ 2 * ‖g x‖ ^ 2) * (∫ x : E, ‖∂_{e} g x‖ ^ 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hpos1, Real.sq_sqrt hpos2]
        ring
    _ = 16 * Real.pi ^ 2 * (∫ x : E, ⟪x, e⟫ ^ 2 * ‖g x‖ ^ 2) *
          (∫ ξ : E, ⟪ξ, e⟫ ^ 2 * ‖𝓕 g ξ‖ ^ 2) := by
        rw [integral_norm_lineDerivOp_sq]
        ring

/-- **Directional Heisenberg–Pauli–Weyl uncertainty inequality**: for every unit vector $e \in E$
($\|e\| = 1$), all centers $x_0, \xi_0 \in E$, and every Schwartz function $f \in \mathcal{S}(E,
\mathbb{C})$,
$\bigl(\int_E \|f(x)\|^2\,\mathrm{d}x\bigr)^2 \le 16\pi^2 \bigl(\int_E \langle x - x_0, e \rangle^2
\|f(x)\|^2\,\mathrm{d}x\bigr)\bigl(\int_E \langle \xi - \xi_0, e \rangle^2
\|\mathcal{F}f(\xi)\|^2\,\mathrm{d}\xi\bigr)$. -/
theorem directional_heisenberg_uncertainty {e : E} (he : ‖e‖ = 1) (x₀ ξ₀ : E) (f : 𝓢(E, ℂ)) :
    (∫ x : E, ‖f x‖ ^ 2) ^ 2 ≤
      16 * Real.pi ^ 2 * (∫ x : E, ⟪x - x₀, e⟫ ^ 2 * ‖f x‖ ^ 2) *
        (∫ ξ : E, ⟪ξ - ξ₀, e⟫ ^ 2 * ‖𝓕 f ξ‖ ^ 2) := by
  have hphase_temp :
      (fun y : E ↦ cexp (⟪y, -(2 * Real.pi) • ξ₀⟫ * Complex.I)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_exp_mul_I.comp (by fun_prop)
  set g : 𝓢(E, ℂ) :=
    smulLeftCLM ℂ (fun y : E ↦ cexp (⟪y, -(2 * Real.pi) • ξ₀⟫ * Complex.I))
      (f.compSubConstCLM ℝ (-x₀))
  have hg_apply (y : E) : g y = 𝐞 (-⟪y, ξ₀⟫) • f (y + x₀) := by
    rw [smulLeftCLM_apply_apply hphase_temp, compSubConstCLM_apply, sub_neg_eq_add,
      TauCeti.exp_inner_mul_I_eq_fourierChar, ← Circle.smul_def]
    congr 2
    rw [smul_smul, mul_neg, inv_mul_cancel₀ Real.two_pi_pos.ne', neg_one_smul, inner_neg_right]
  have hg_norm (y : E) : ‖g y‖ = ‖f (y + x₀)‖ := by
    rw [hg_apply, Circle.norm_smul]
  have hg_L2 : ∫ y : E, ‖g y‖ ^ 2 = ∫ x : E, ‖f x‖ ^ 2 := by
    simp_rw [hg_norm]
    exact integral_add_right_eq_self (fun x : E ↦ ‖f x‖ ^ 2) x₀
  have hg_pos : ∫ y : E, ⟪y, e⟫ ^ 2 * ‖g y‖ ^ 2 = ∫ x : E, ⟪x - x₀, e⟫ ^ 2 * ‖f x‖ ^ 2 := by
    simp_rw [hg_norm]
    have hshift := integral_add_right_eq_self (μ := volume)
      (fun x : E ↦ ⟪x - x₀, e⟫ ^ 2 * ‖f x‖ ^ 2) x₀
    simpa only [add_sub_cancel_right] using hshift
  have hg_fourier_norm (η : E) : ‖𝓕 g η‖ = ‖𝓕 f (η + ξ₀)‖ := by
    have hF : 𝓕 g η = 𝐞 ⟪x₀, η + ξ₀⟫ • 𝓕 f (η + ξ₀) := by
      rw [fourier_coe]
      have hfun : (g : E → ℂ) = fun y ↦ 𝐞 ⟪y, -ξ₀⟫ • f (y + x₀) := by
        ext y
        rw [hg_apply, inner_neg_right]
      rw [hfun, TauCeti.fourier_fourierChar_smul, sub_neg_eq_add]
      rw [Real.fourier_eq, fourier_coe, Real.fourier_eq]
      have hpull : 𝐞 ⟪x₀, η + ξ₀⟫ • (∫ v : E, 𝐞 (-⟪v, η + ξ₀⟫) • f v) =
          ∫ v : E, 𝐞 ⟪x₀, η + ξ₀⟫ • (𝐞 (-⟪v, η + ξ₀⟫) • f v) := by
        rw [Circle.smul_def, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
        dsimp only
        rw [Circle.smul_def (𝐞 ⟪x₀, η + ξ₀⟫), smul_eq_mul]
      rw [hpull]
      have hshift := integral_add_right_eq_self (μ := volume)
        (fun z : E ↦ 𝐞 ⟪x₀, η + ξ₀⟫ • (𝐞 (-⟪z, η + ξ₀⟫) • f z)) x₀
      refine (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)).trans hshift
      rw [smul_smul, ← AddChar.map_add_eq_mul]
      congr 2
      rw [inner_add_left]
      ring
    rw [hF, Circle.norm_smul]
  have hg_freq : ∫ η : E, ⟪η, e⟫ ^ 2 * ‖𝓕 g η‖ ^ 2 = ∫ ξ : E, ⟪ξ - ξ₀, e⟫ ^ 2 * ‖𝓕 f ξ‖ ^ 2 := by
    simp_rw [hg_fourier_norm]
    have hshift := integral_add_right_eq_self (μ := volume)
      (fun ξ : E ↦ ⟪ξ - ξ₀, e⟫ ^ 2 * ‖𝓕 f ξ‖ ^ 2) ξ₀
    simpa only [add_sub_cancel_right] using hshift
  have hcent := directional_heisenberg_centered g he
  rwa [hg_L2, hg_pos, hg_freq] at hcent

/-- Summing directional second moments over an orthonormal basis recovers the isotropic squared-norm
second moment. -/
private theorem sum_integral_inner_sub_sq_mul_norm_sq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (f : 𝓢(E, ℂ)) (x₀ : E) :
    (∑ i : ι, ∫ x : E, ⟪x - x₀, b i⟫ ^ 2 * ‖f x‖ ^ 2) =
      ∫ x : E, ‖x - x₀‖ ^ 2 * ‖f x‖ ^ 2 := by
  rw [← integral_finsetSum _ fun i _ ↦ integrable_inner_sub_sq_mul_norm_sq f x₀ (b i)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [← Finset.sum_mul, b.sum_sq_inner_left]

/-- **Isotropic $d$-dimensional Heisenberg–Pauli–Weyl uncertainty inequality**: for all spatial and
frequency centers $x_0, \xi_0 \in E$ and every Schwartz function $f \in \mathcal{S}(E, \mathbb{C})$,
$(\mathrm{finrank}_{\mathbb{R}} E)^2 \bigl(\int_E \|f(x)\|^2\,\mathrm{d}x\bigr)^2 \le 16\pi^2
\bigl(\int_E \|x - x_0\|^2 \|f(x)\|^2\,\mathrm{d}x\bigr)\bigl(\int_E \|\xi - \xi_0\|^2
\|\mathcal{F}f(\xi)\|^2\,\mathrm{d}\xi\bigr)$. -/
theorem isotropic_heisenberg_uncertainty (x₀ ξ₀ : E) (f : 𝓢(E, ℂ)) :
    (Module.finrank ℝ E : ℝ) ^ 2 * (∫ x : E, ‖f x‖ ^ 2) ^ 2 ≤
      16 * Real.pi ^ 2 * (∫ x : E, ‖x - x₀‖ ^ 2 * ‖f x‖ ^ 2) *
        (∫ ξ : E, ‖ξ - ξ₀‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2) := by
  let b := stdOrthonormalBasis ℝ E
  set A : Fin (Module.finrank ℝ E) → ℝ := fun i ↦ ∫ x : E, ⟪x - x₀, b i⟫ ^ 2 * ‖f x‖ ^ 2
  set B : Fin (Module.finrank ℝ E) → ℝ := fun i ↦ ∫ ξ : E, ⟪ξ - ξ₀, b i⟫ ^ 2 * ‖𝓕 f ξ‖ ^ 2
  have hA_nn (i : Fin (Module.finrank ℝ E)) : 0 ≤ A i :=
    integral_nonneg fun _ ↦ by positivity
  have hB_nn (i : Fin (Module.finrank ℝ E)) : 0 ≤ B i :=
    integral_nonneg fun _ ↦ by positivity
  have hdir_sqrt (i : Fin (Module.finrank ℝ E)) :
      ∫ x : E, ‖f x‖ ^ 2 ≤ 4 * Real.pi * (Real.sqrt (A i) * Real.sqrt (B i)) := by
    have hdir := directional_heisenberg_uncertainty (b.orthonormal.1 i) x₀ ξ₀ f
    have hrhs_eq :
        16 * Real.pi ^ 2 * A i * B i =
          (4 * Real.pi * (Real.sqrt (A i) * Real.sqrt (B i))) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (hA_nn i), Real.sq_sqrt (hB_nn i)]
      ring
    rw [hrhs_eq] at hdir
    have hsqrt := Real.sqrt_le_sqrt hdir
    rwa [Real.sqrt_sq (integral_nonneg fun _ ↦ sq_nonneg _),
      Real.sqrt_sq (by positivity)] at hsqrt
  have hsum_le :
      (Module.finrank ℝ E : ℝ) * ∫ x : E, ‖f x‖ ^ 2 ≤
        4 * Real.pi * (Real.sqrt (∑ i, A i) * Real.sqrt (∑ i, B i)) := by
    calc (Module.finrank ℝ E : ℝ) * ∫ x : E, ‖f x‖ ^ 2
        = ∑ _i : Fin (Module.finrank ℝ E), ∫ x : E, ‖f x‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin (Module.finrank ℝ E),
            4 * Real.pi * (Real.sqrt (A i) * Real.sqrt (B i)) :=
          Finset.sum_le_sum fun i _ ↦ hdir_sqrt i
      _ = 4 * Real.pi * ∑ i : Fin (Module.finrank ℝ E), Real.sqrt (A i) * Real.sqrt (B i) := by
          rw [← Finset.mul_sum]
      _ ≤ 4 * Real.pi *
            (Real.sqrt (∑ i, Real.sqrt (A i) ^ 2) *
              Real.sqrt (∑ i, Real.sqrt (B i) ^ 2)) := by
          gcongr
          exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ Real.sqrt (A i))
            (fun i ↦ Real.sqrt (B i))
      _ = 4 * Real.pi * (Real.sqrt (∑ i, A i) * Real.sqrt (∑ i, B i)) := by
          congr 2
          · congr 1; refine Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hA_nn i)
          · congr 1; refine Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hB_nn i)
  have hsq := pow_le_pow_left₀
    (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)) hsum_le 2
  have hsum_A_nn : 0 ≤ ∑ i, A i := Finset.sum_nonneg fun i _ ↦ hA_nn i
  have hsum_B_nn : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ ↦ hB_nn i
  calc (Module.finrank ℝ E : ℝ) ^ 2 * (∫ x : E, ‖f x‖ ^ 2) ^ 2
      = ((Module.finrank ℝ E : ℝ) * ∫ x : E, ‖f x‖ ^ 2) ^ 2 := (mul_pow _ _ 2).symm
    _ ≤ (4 * Real.pi * (Real.sqrt (∑ i, A i) * Real.sqrt (∑ i, B i))) ^ 2 := hsq
    _ = 16 * Real.pi ^ 2 * (∑ i, A i) * (∑ i, B i) := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hsum_A_nn, Real.sq_sqrt hsum_B_nn]
        ring
    _ = 16 * Real.pi ^ 2 * (∫ x : E, ‖x - x₀‖ ^ 2 * ‖f x‖ ^ 2) *
          (∫ ξ : E, ‖ξ - ξ₀‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2) := by
        rw [sum_integral_inner_sub_sq_mul_norm_sq b f x₀,
          sum_integral_inner_sub_sq_mul_norm_sq b (𝓕 f) ξ₀]

end HeisenbergUncertainty

/-! ### Exact Gaussian Saturation of Heisenberg–Pauli–Weyl Uncertainty -/

section GaussianSaturation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise directional derivative of the centered real-parameter Schwartz Gaussian
$g_a(x) = e^{-a\|x\|^2}$: $(\partial_e g_a)(x) = -2a \langle x, e \rangle g_a(x)$. -/
theorem lineDerivOp_gaussian_real_apply {a : ℝ} (ha : 0 < a) (e x : E) :
    ∂_{e} (gaussian (V := E) (b := (a : ℂ)) (by simpa using ha)) x =
      (-(2 * a * ⟪x, e⟫ : ℝ) : ℂ) *
        gaussian (V := E) (b := (a : ℂ)) (by simpa using ha) x := by
  set g : 𝓢(E, ℂ) := gaussian (V := E) (b := (a : ℂ)) (by simpa using ha)
  have hcurve : HasDerivAt (fun t : ℝ ↦ x + t • e) e 0 := by
    have hc := (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const e)
    rw [zero_add, one_smul] at hc
    exact hc
  have hpt0 : x + (0 : ℝ) • e = x := by rw [zero_smul, add_zero]
  have hg_fderiv : HasFDerivAt (g : E → ℂ) (fderiv ℝ (g : E → ℂ) x) (x + (0 : ℝ) • e) := by
    rw [hpt0]
    exact ((g.smooth 1).differentiable one_ne_zero x).hasFDerivAt
  have hd1 : HasDerivAt (fun t : ℝ ↦ g (x + t • e)) (∂_{e} g x) 0 := by
    rw [lineDerivOp_apply_eq_fderiv]
    exact hg_fderiv.comp_hasDerivAt (0 : ℝ) hcurve
  have hd2 : HasDerivAt (fun t : ℝ ↦ cexp (-(a : ℂ) * ((‖x + t • e‖ ^ 2 : ℝ) : ℂ)))
      ((-(2 * a * ⟪x, e⟫ : ℝ) : ℂ) * g x) 0 := by
    have hnsq : HasDerivAt (fun t : ℝ ↦ ‖x + t • e‖ ^ 2) (2 * ⟪x, e⟫) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ ‖x‖ ^ 2 + t * (2 * ⟪x, e⟫) + t ^ 2 * ‖e‖ ^ 2)
          (0 + 1 * (2 * ⟪x, e⟫) + (2 * (0 : ℝ) ^ (2 - 1) * 1) * ‖e‖ ^ 2) 0 :=
        (((hasDerivAt_const (0 : ℝ) (‖x‖ ^ 2)).add
          ((hasDerivAt_id (0 : ℝ)).mul_const (2 * ⟪x, e⟫))).add
          (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖e‖ ^ 2)))
      have hval : (0 : ℝ) + 1 * (2 * ⟪x, e⟫) + (2 * (0 : ℝ) ^ (2 - 1) * 1) * ‖e‖ ^ 2 =
          2 * ⟪x, e⟫ := by ring
      rw [hval] at hlin
      refine hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
      ring
    have hlin : HasDerivAt (fun t : ℝ ↦ -(a : ℂ) * ((‖x + t • e‖ ^ 2 : ℝ) : ℂ))
        (-(2 * a * ⟪x, e⟫ : ℝ)) 0 := by
      have hc := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hnsq).const_mul (-(a : ℂ))
      refine hc.congr_deriv ?_
      simp
      ring
    refine hlin.cexp.congr_deriv ?_
    simp [g, gaussian_apply, ← Complex.ofReal_pow, mul_comm]
  have heq : (fun t : ℝ ↦ g (x + t • e)) =
      fun t : ℝ ↦ cexp (-(a : ℂ) * ((‖x + t • e‖ ^ 2 : ℝ) : ℂ)) := by
    ext t
    simp [g, gaussian_apply, ← Complex.ofReal_pow]
  rw [heq] at hd1
  exact hd1.unique hd2

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Pointwise Fourier transform of the centered real-parameter Schwartz Gaussian $g_a(x) =
e^{-a\|x\|^2}$: $(\mathcal{F}g_a)(\xi) = (\pi / a)^{d/2}\,g_{\pi^2 / a}(\xi)$. -/
theorem fourier_gaussian_real_apply {a : ℝ} (ha : 0 < a) (ξ : E) :
    𝓕 (gaussian (V := E) (b := (a : ℂ)) (by simpa using ha)) ξ =
      ((Real.pi / a) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) *
        gaussian (V := E) (b := ((Real.pi ^ 2 / a : ℝ) : ℂ))
          (by rw [Complex.ofReal_re]; positivity) ξ := by
  have h1 : 𝓕 (gaussian (V := E) (b := (a : ℂ)) (by simpa using ha)) ξ =
      𝓕⁻ (gaussian (V := E) (b := (a : ℂ)) (by simpa using ha)) (-ξ) := by
    rw [fourierInv_apply_eq_fourier_neg, neg_neg]
  rw [h1, fourierInv_gaussian, norm_neg, gaussian_apply]
  congr 1
  · have hpos : 0 ≤ Real.pi / a := by positivity
    rw [← Complex.ofReal_div, Complex.ofReal_cpow hpos]
    congr 1
    push_cast
    rfl
  · congr 1
    push_cast
    field_simp

/-- Exact $L^2$ norm-square integral of the centered Schwartz Gaussian $g_a(x) = e^{-a\|x\|^2}$:
$\int_E \|g_a(x)\|^2\,\mathrm{d}x = (\pi / (2a))^{d/2}$. -/
theorem integral_norm_gaussian_sq {a : ℝ} (ha : 0 < a) :
    ∫ x : E, ‖gaussian (V := E) (b := (a : ℂ)) (by simpa using ha) x‖ ^ 2 =
      (Real.pi / (2 * a)) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
  have hnorm (x : E) :
      ‖gaussian (V := E) (b := (a : ℂ)) (by simpa using ha) x‖ ^ 2 =
        Real.exp (-(2 * a) * ‖x‖ ^ 2) := by
    rw [gaussian_apply, Complex.norm_exp, ← Real.exp_natCast_mul]
    congr 1
    simp [← Complex.ofReal_pow]
    ring
  simp_rw [hnorm]
  exact GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)

/-- Strict positivity of the $L^2$ norm-square of `SchwartzMap.gaussian` for every $a > 0$. -/
theorem integral_norm_gaussian_sq_pos {a : ℝ} (ha : 0 < a) :
    0 < ∫ x : E, ‖gaussian (V := E) (b := (a : ℂ)) (by simpa using ha) x‖ ^ 2 := by
  rw [integral_norm_gaussian_sq ha]
  positivity

/-- Exact directional spatial second moment of `SchwartzMap.gaussian` along a unit vector $e$:
$\int_E \langle x, e \rangle^2 \|g_a(x)\|^2\,\mathrm{d}x = \frac{1}{4a}(\pi / (2a))^{d/2}$. -/
theorem integral_inner_sq_norm_gaussian_sq {a : ℝ} (ha : 0 < a) {e : E} (he : ‖e‖ = 1) :
    ∫ x : E, ⟪x, e⟫ ^ 2 *
        ‖gaussian (V := E) (b := (a : ℂ)) (by simpa using ha) x‖ ^ 2 =
      (4 * a)⁻¹ * (Real.pi / (2 * a)) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
  set g : 𝓢(E, ℂ) := gaussian (V := E) (b := (a : ℂ)) (by simpa using ha)
  have hibp := integral_norm_sq_eq_neg_two_mul_integral_inner_re_lineDeriv g he
  have hpt (x : E) :
      ⟪x, e⟫ * (star (g x) * ∂_{e} g x).re = -2 * a * (⟪x, e⟫ ^ 2 * ‖g x‖ ^ 2) := by
    rw [lineDerivOp_gaussian_real_apply ha e x]
    have hmul : star (g x) * ((-(2 * a * ⟪x, e⟫ : ℝ) : ℂ) * g x) =
        ((-(2 * a * ⟪x, e⟫) * ‖g x‖ ^ 2 : ℝ) : ℂ) := by
      have hconj : star (g x) * g x = ((‖g x‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc star (g x) * ((-(2 * a * ⟪x, e⟫ : ℝ) : ℂ) * g x)
          = (-(2 * a * ⟪x, e⟫ : ℝ) : ℂ) * (star (g x) * g x) := by ring
        _ = (-(2 * a * ⟪x, e⟫ : ℝ) : ℂ) * ((‖g x‖ ^ 2 : ℝ) : ℂ) := by rw [hconj]
        _ = ((-(2 * a * ⟪x, e⟫) * ‖g x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hmul, Complex.ofReal_re]
    ring
  simp_rw [hpt, integral_const_mul] at hibp
  have hmass : ∫ x : E, ‖g x‖ ^ 2 = (Real.pi / (2 * a)) ^ ((Module.finrank ℝ E : ℝ) / 2) :=
    integral_norm_gaussian_sq ha
  rw [hmass] at hibp
  have ha_ne : (4 * a) ≠ 0 := by positivity
  apply mul_left_cancel₀ ha_ne
  rw [← mul_assoc, mul_inv_cancel₀ ha_ne, one_mul]
  linarith

/-- Strict positivity of the directional spatial second moment of `SchwartzMap.gaussian`. -/
theorem integral_inner_sq_norm_gaussian_sq_pos {a : ℝ} (ha : 0 < a) {e : E} (he : ‖e‖ = 1) :
    0 < ∫ x : E, ⟪x, e⟫ ^ 2 *
        ‖gaussian (V := E) (b := (a : ℂ)) (by simpa using ha) x‖ ^ 2 := by
  rw [integral_inner_sq_norm_gaussian_sq ha he]
  positivity

/-- Exact directional frequency second moment of `SchwartzMap.gaussian` along a unit vector $e$:
$\int_E \langle \xi, e \rangle^2 \|\mathcal{F}g_a(\xi)\|^2\,\mathrm{d}\xi =
\frac{a}{4\pi^2}(\pi / (2a))^{d/2}$. -/
theorem integral_inner_sq_norm_fourier_gaussian_sq {a : ℝ} (ha : 0 < a) {e : E} (he : ‖e‖ = 1) :
    ∫ ξ : E, ⟪ξ, e⟫ ^ 2 *
        ‖𝓕 (gaussian (V := E) (b := (a : ℂ)) (by simpa using ha)) ξ‖ ^ 2 =
      (a / (4 * Real.pi ^ 2)) * (Real.pi / (2 * a)) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
  set g : 𝓢(E, ℂ) := gaussian (V := E) (b := (a : ℂ)) (by simpa using ha)
  have hplanch := integral_norm_lineDerivOp_sq g e
  have hlhs : ∫ x : E, ‖∂_{e} g x‖ ^ 2 =
      4 * a ^ 2 * ∫ x : E, ⟪x, e⟫ ^ 2 * ‖g x‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [g]
    rw [lineDerivOp_gaussian_real_apply ha e x, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hlhs, integral_inner_sq_norm_gaussian_sq ha he] at hplanch
  have h4pi : 4 * Real.pi ^ 2 ≠ 0 := by positivity
  apply mul_left_cancel₀ h4pi
  rw [← hplanch]
  field_simp

/-- Strict positivity of the directional frequency second moment of `SchwartzMap.gaussian`. -/
theorem integral_inner_sq_norm_fourier_gaussian_sq_pos {a : ℝ} (ha : 0 < a) {e : E}
    (he : ‖e‖ = 1) :
    0 < ∫ ξ : E, ⟪ξ, e⟫ ^ 2 *
        ‖𝓕 (gaussian (V := E) (b := (a : ℂ)) (by simpa using ha)) ξ‖ ^ 2 := by
  rw [integral_inner_sq_norm_fourier_gaussian_sq ha he]
  positivity

/-- **Exact directional Gaussian saturation**: for every $a > 0$ and every unit vector $e \in E$
($\|e\| = 1$), the centered Gaussian $g_a(x) = e^{-a\|x\|^2}$ achieves equality in the directional
Heisenberg–Pauli–Weyl uncertainty inequality. -/
theorem directional_heisenberg_eq_gaussian {a : ℝ} (ha : 0 < a) {e : E} (he : ‖e‖ = 1) :
    (∫ x : E, ‖gaussian (V := E) (b := (a : ℂ)) (by simpa using ha) x‖ ^ 2) ^ 2 =
      16 * Real.pi ^ 2 *
        (∫ x : E, ⟪x, e⟫ ^ 2 *
          ‖gaussian (V := E) (b := (a : ℂ)) (by simpa using ha) x‖ ^ 2) *
        (∫ ξ : E, ⟪ξ, e⟫ ^ 2 *
          ‖𝓕 (gaussian (V := E) (b := (a : ℂ)) (by simpa using ha)) ξ‖ ^ 2) := by
  rw [integral_norm_gaussian_sq ha, integral_inner_sq_norm_gaussian_sq ha he,
    integral_inner_sq_norm_fourier_gaussian_sq ha he]
  field_simp
  ring

/-- Exact isotropic spatial second moment of `SchwartzMap.gaussian`:
$\int_E \|x\|^2 \|g_a(x)\|^2\,\mathrm{d}x = \frac{d}{4a}(\pi / (2a))^{d/2}$. -/
theorem integral_norm_sq_mul_norm_gaussian_sq {a : ℝ} (ha : 0 < a) :
    ∫ x : E, ‖x‖ ^ 2 * ‖gaussian (V := E) (b := (a : ℂ)) (by simpa using ha) x‖ ^ 2 =
      ((Module.finrank ℝ E : ℝ) / (4 * a)) *
        (Real.pi / (2 * a)) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
  let b := stdOrthonormalBasis ℝ E
  have hsum := sum_integral_inner_sub_sq_mul_norm_sq b
    (gaussian (V := E) (b := (a : ℂ)) (by simpa using ha)) 0
  simp only [sub_zero] at hsum
  rw [← hsum]
  have hterm (i : Fin (Module.finrank ℝ E)) :
      ∫ x : E, ⟪x, b i⟫ ^ 2 *
          ‖gaussian (V := E) (b := (a : ℂ)) (by simpa using ha) x‖ ^ 2 =
        (4 * a)⁻¹ * (Real.pi / (2 * a)) ^ ((Module.finrank ℝ E : ℝ) / 2) :=
    integral_inner_sq_norm_gaussian_sq ha (b.orthonormal.1 i)
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Strict positivity of the isotropic spatial second moment of `SchwartzMap.gaussian` on a
nontrivial inner product space. -/
theorem integral_norm_sq_mul_norm_gaussian_sq_pos [Nontrivial E] {a : ℝ} (ha : 0 < a) :
    0 < ∫ x : E, ‖x‖ ^ 2 *
        ‖gaussian (V := E) (b := (a : ℂ)) (by simpa using ha) x‖ ^ 2 := by
  have hd : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
  rw [integral_norm_sq_mul_norm_gaussian_sq ha]
  positivity

/-- Exact isotropic frequency second moment of `SchwartzMap.gaussian`:
$\int_E \|\xi\|^2 \|\mathcal{F}g_a(\xi)\|^2\,\mathrm{d}\xi = \frac{d a}{4\pi^2}(\pi / (2a))^{d/2}$.
-/
theorem integral_norm_sq_mul_norm_fourier_gaussian_sq {a : ℝ} (ha : 0 < a) :
    ∫ ξ : E, ‖ξ‖ ^ 2 *
        ‖𝓕 (gaussian (V := E) (b := (a : ℂ)) (by simpa using ha)) ξ‖ ^ 2 =
      ((Module.finrank ℝ E : ℝ) * a / (4 * Real.pi ^ 2)) *
        (Real.pi / (2 * a)) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
  let b := stdOrthonormalBasis ℝ E
  have hsum := sum_integral_inner_sub_sq_mul_norm_sq b
    (𝓕 (gaussian (V := E) (b := (a : ℂ)) (by simpa using ha))) 0
  simp only [sub_zero] at hsum
  rw [← hsum]
  have hterm (i : Fin (Module.finrank ℝ E)) :
      ∫ ξ : E, ⟪ξ, b i⟫ ^ 2 *
          ‖𝓕 (gaussian (V := E) (b := (a : ℂ)) (by simpa using ha)) ξ‖ ^ 2 =
        (a / (4 * Real.pi ^ 2)) * (Real.pi / (2 * a)) ^ ((Module.finrank ℝ E : ℝ) / 2) :=
    integral_inner_sq_norm_fourier_gaussian_sq ha (b.orthonormal.1 i)
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Strict positivity of the isotropic frequency second moment of `SchwartzMap.gaussian` on a
nontrivial inner product space. -/
theorem integral_norm_sq_mul_norm_fourier_gaussian_sq_pos [Nontrivial E] {a : ℝ} (ha : 0 < a) :
    0 < ∫ ξ : E, ‖ξ‖ ^ 2 *
        ‖𝓕 (gaussian (V := E) (b := (a : ℂ)) (by simpa using ha)) ξ‖ ^ 2 := by
  have hd : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
  rw [integral_norm_sq_mul_norm_fourier_gaussian_sq ha]
  positivity

/-- **Exact isotropic Gaussian saturation**: for every $a > 0$, the centered Gaussian $g_a(x) =
e^{-a\|x\|^2}$ achieves equality in the $d$-dimensional isotropic Heisenberg–Pauli–Weyl uncertainty
inequality. -/
theorem isotropic_heisenberg_eq_gaussian {a : ℝ} (ha : 0 < a) :
    (Module.finrank ℝ E : ℝ) ^ 2 *
        (∫ x : E, ‖gaussian (V := E) (b := (a : ℂ)) (by simpa using ha) x‖ ^ 2) ^ 2 =
      16 * Real.pi ^ 2 *
        (∫ x : E, ‖x‖ ^ 2 *
          ‖gaussian (V := E) (b := (a : ℂ)) (by simpa using ha) x‖ ^ 2) *
        (∫ ξ : E, ‖ξ‖ ^ 2 *
          ‖𝓕 (gaussian (V := E) (b := (a : ℂ)) (by simpa using ha)) ξ‖ ^ 2) := by
  rw [integral_norm_gaussian_sq ha, integral_norm_sq_mul_norm_gaussian_sq ha,
    integral_norm_sq_mul_norm_fourier_gaussian_sq ha]
  field_simp
  ring

end GaussianSaturation

end SchwartzMap
