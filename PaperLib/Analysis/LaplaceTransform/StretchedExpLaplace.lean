module

public import PaperLib.Analysis.LaplaceTransform.BromwichRieszKernel
public import PaperLib.Analysis.LaplaceTransform.CausalKernelMeasure
public import PaperLib.Analysis.SpecialFunctions.MainardiWright
public import PaperLib.Probability.JumpDirichletHeatKernel.StableSubordinator

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import PaperLib.Probability.FreeConvolution.Greenstein
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Stretched-Exponential Laplace Transforms, Bromwich Inversion, and M-Wright Scaling

Develops complex Laplace transforms, Bromwich contour inversion, Mainardi $M$-Wright scaling and
half-order Gaussian evaluation, and rational-exponential $L^1$ estimates for one-sided stable
subordinator kernels:

1. **Complex Laplace transform, Bromwich inversion, and scaling**: extends
   `ProbabilityTheory.laplace_stableSubDensity` to $\mathrm{Re}\,s \ge 0$, proves vertical-line
   integrability and Bromwich inversion for $e^{st - ls^\alpha}$, and establishes spatial-temporal
   scaling invariance.
2. **Mainardi M-Wright scaling identification and half-order evaluation**: proves
   $l \alpha t^{-(\alpha + 1)} M_\alpha(l t^{-\alpha}) = \eta_{2\alpha}(l, t)$ for $0 < \alpha < 1$
   and $l, t > 0$, and evaluates $M_{1/2}(z) = \pi^{-1/2} \exp(-z^2 / 4)$.
3. **Chernoff bound and geometric rational-exponential kernels**: proves the exponential-tilting
   $L^1(0, t)$ tail bound for `stableSubDensity` and develops
   `ProbabilityTheory.stretchedExpGeomKernel` inverting
   $e^{-l_1 s^\alpha} / (1 - \sigma e^{-l_2 s^\alpha})$ for $|\sigma| \le 1$, including continuity,
   nonnegativity, complex/real Laplace transform, Bromwich inversion, and sharp $L^1(0, t)$ bounds.

## Main declarations

* `ProbabilityTheory.integrableOn_cexp_neg_mul_stableSubDensity`,
  `ProbabilityTheory.cexp_laplace_stableSubDensity`
* `ProbabilityTheory.verticalIntegrable_exp_sub_mul_cpow`,
  `ProbabilityTheory.verticalLineIntegral_exp_sub_mul_cpow`,
  `ProbabilityTheory.stableSubDensity_scale_eq`
* `Real.rpow_mul_mWright_eq_stableSubDensity`, `Real.mWright_half`
* `ProbabilityTheory.integral_stableSubDensity_Ioc_le_exp`,
  `ProbabilityTheory.stretchedExpGeomKernel`,
  `ProbabilityTheory.stretchedExpGeomKernel_def`,
  `ProbabilityTheory.stretchedExpGeomKernel_of_nonpos`,
  `ProbabilityTheory.stretchedExpGeomKernel_nonneg`,
  `ProbabilityTheory.continuous_stretchedExpGeomKernel`,
  `ProbabilityTheory.integrableOn_cexp_neg_mul_stretchedExpGeomKernel`,
  `ProbabilityTheory.cexp_laplace_stretchedExpGeomKernel`,
  `ProbabilityTheory.integrableOn_exp_neg_mul_stretchedExpGeomKernel`,
  `ProbabilityTheory.laplace_stretchedExpGeomKernel`,
  `ProbabilityTheory.verticalIntegrable_stretchedExpGeomKernel`,
  `ProbabilityTheory.verticalLineIntegral_stretchedExpGeomKernel`,
  `ProbabilityTheory.integrableOn_stretchedExpGeomKernel_Ioc`,
  `ProbabilityTheory.integral_abs_stretchedExpGeomKernel_le`

## References

* Soura Sana, Bankim C. Mandal, *Dirichlet-Neumann Waveform Relaxation Algorithm for Time
  Fractional Diffusion Equation in Heterogeneous Media*, arXiv:2301.12909 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped FourierTransform Real RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Section 1: Complex Laplace Transform, Bromwich Inversion, and Scaling -/

private lemma ae_norm_cexp_mul_le {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) {s : ℂ} (hs : 0 ≤ s.re) :
    ∀ᵐ (t : ℝ) ∂((volume : Measure ℝ).restrict (Ioi (0 : ℝ))),
      ‖Complex.exp (-(s * (t : ℂ))) * (f t : ℂ)‖ ≤ f t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (hf t),
    show (-(s * (t : ℂ))).re = -(s.re * t) by simp]
  exact mul_le_of_le_one_left (hf t)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs (mem_Ioi.mp ht).le)))

/-- For `0 ≤ s.re`, the complex Laplace integrand `t ↦ exp (-(s * t)) * stableSubDensity α l t`
is integrable on `(0, ∞)`. -/
theorem integrableOn_cexp_neg_mul_stableSubDensity {α l : ℝ} {s : ℂ} (hs : 0 ≤ s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s * (t : ℂ))) * (stableSubDensity α l t : ℂ))
      (Ioi 0) volume := by
  have _ := continuous_stableSubDensity α l
  exact (integrableOn_stableSubDensity α l).mono'
    (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_norm_cexp_mul_le (stableSubDensity_nonneg α l) hs)

private lemma norm_exp_neg_mul_stableSubDensity_le {α l δ : ℝ} (hδ : 0 < δ) {s : ℂ}
    (hs : δ ≤ s.re) {t : ℝ} (ht : 0 < t) :
    ‖-(t : ℂ) * (Complex.exp (-(s * (t : ℂ))) * (stableSubDensity α l t : ℂ))‖ ≤
      δ⁻¹ * stableSubDensity α l t := by
  have hnn := stableSubDensity_nonneg α l t
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.le, norm_mul,
    Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hnn,
    show (-(s * (t : ℂ))).re = -(s.re * t) by simp]
  have h1 : δ * t ≤ Real.exp (δ * t) :=
    (lt_add_of_pos_right _ zero_lt_one).le.trans (Real.add_one_le_exp (δ * t))
  have h2 : Real.exp (-(s.re * t)) ≤ Real.exp (-(δ * t)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hs ht.le))
  have h3 : t * Real.exp (-(δ * t)) ≤ δ⁻¹ := by
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
    calc t = δ⁻¹ * (δ * t) := by field_simp [hδ.ne']
      _ ≤ δ⁻¹ * Real.exp (δ * t) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hδ.le)
  nlinarith [mul_le_mul_of_nonneg_left h2 ht.le]

/-- Complex Laplace transform evaluation on `{s : ℂ | 0 ≤ s.re}`:
`∫ t in Ioi 0, cexp (-(s * t)) * stableSubDensity α l t = cexp (-l * s ^ (α / 2))`. -/
theorem cexp_laplace_stableSubDensity {α l : ℝ} {s : ℂ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hl : 0 < l) (hs : 0 ≤ s.re) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-(s * (t : ℂ))) * (stableSubDensity α l t : ℂ) =
      Complex.exp (-(l : ℂ) * s ^ ((α / 2 : ℝ) : ℂ)) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let F : ℂ → ℂ := fun z ↦
    ∫ t in Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) * (stableSubDensity α l t : ℂ)
  let G : ℂ → ℂ := fun z ↦ Complex.exp (-(l : ℂ) * z ^ ((α / 2 : ℝ) : ℂ))
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hF_diff : DifferentiableOn ℂ F U := fun z₀ hz₀ ↦ by
    let δ : ℝ := z₀.re / 2; have hδ : 0 < δ := half_pos hz₀
    have hre_ball : ∀ z ∈ Metric.ball z₀ δ, δ ≤ z.re := fun z hz ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have h1 := (abs_le.mp ((Complex.abs_re_le_norm (z - z₀)).trans hz.le)).1
      rw [Complex.sub_re] at h1; dsimp only [δ] at h1 ⊢; linarith
    have _ := continuous_stableSubDensity α l
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
      (F := fun z t ↦ Complex.exp (-(z * (t : ℂ))) * (stableSubDensity α l t : ℂ))
      (F' := fun z t ↦ -(t : ℂ) *
        (Complex.exp (-(z * (t : ℂ))) * (stableSubDensity α l t : ℂ)))
      (bound := fun t ↦ δ⁻¹ * stableSubDensity α l t) (Metric.ball_mem_nhds z₀ hδ)
      (Eventually.of_forall fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop))
      (integrableOn_cexp_neg_mul_stableSubDensity hz₀.le)
      (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht z hz ↦
        norm_exp_neg_mul_stableSubDensity_le hδ (hre_ball z hz) ht)
      ((integrableOn_stableSubDensity α l).const_mul δ⁻¹)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ z _ ↦ by
        have hlin : HasDerivAt (fun w : ℂ ↦ -(w * (t : ℂ))) (-(t : ℂ)) z :=
          (((hasDerivAt_id z).mul_const (t : ℂ)).neg).congr_deriv (by simp)
        exact (hlin.cexp.mul_const _).congr_deriv
          (by ring))).2.differentiableAt.differentiableWithinAt
  have hF_ana : AnalyticOnNhd ℂ F U :=
    (Complex.analyticOnNhd_iff_differentiableOn hU_open).mpr hF_diff
  have hG_ana : AnalyticOnNhd ℂ G U :=
    (Complex.analyticOnNhd_iff_differentiableOn hU_open).mpr
      (DifferentiableOn.cexp (DifferentiableOn.const_mul (fun z hz ↦
        (differentiableAt_id.cpow_const (Or.inl hz)).differentiableWithinAt) _))
  have hreal : ∀ x ∈ Ioo (1 : ℝ) 2, F (x : ℂ) = G (x : ℂ) := fun x hx ↦ by
    have hx0 : 0 < x := by linarith [hx.1]
    have hcongr : (fun t : ℝ ↦ Complex.exp (-((x : ℂ) * (t : ℂ))) *
        (stableSubDensity α l t : ℂ)) =
        fun t : ℝ ↦ Complex.ofRealCLM (Real.exp (-(x * t)) * stableSubDensity α l t) := by
      ext t; simp [Complex.ofRealCLM_apply]
    have hint_r : IntegrableOn (fun t : ℝ ↦ Real.exp (-(x * t)) * stableSubDensity α l t)
        (Ioi 0) :=
      (integrableOn_stableSubDensity α l).mono'
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul
          (measurable_stableSubDensity α l).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
          have hnn := stableSubDensity_nonneg α l t
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn)]
          exact mul_le_of_le_one_left hnn
            (Real.exp_le_one_iff.mpr (by nlinarith [hx0, (mem_Ioi.mp ht).le])))
    dsimp only [F, G]
    rw [hcongr, Complex.ofRealCLM.integral_comp_comm hint_r, Complex.ofRealCLM_apply,
      laplace_stableSubDensity hα₀ hα₂ hl hx0.le, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_mul, ← Complex.ofReal_cpow hx0.le, neg_mul]
  have hEq_U : EqOn F G U := eqOn_of_preconnected_of_real_Ioo
    (convex_halfSpace_re_gt 0).isPreconnected hF_ana hG_ana (x₀ := 3 / 2) (δ := 1 / 2)
    (by norm_num) (show ((3 / 2 : ℝ) : ℂ) ∈ U by simp [U])
    fun x hx ↦ hreal x (by rw [mem_Ioo] at hx ⊢; constructor <;> linarith)
  rcases hs.eq_or_lt with hs0 | hs_pos
  · let seq : ℕ → ℂ := fun n ↦ s + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hseq_re : ∀ n : ℕ, 0 < (seq n).re := fun n ↦ by
      simp only [seq, Complex.add_re, Complex.ofReal_re, ← hs0, zero_add]; positivity
    have hseq_tend : Tendsto seq atTop (𝓝 s) := by
      simpa [seq] using tendsto_const_nhds.add
        ((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat)
    have hF_lim : Tendsto (fun n ↦ F (seq n)) atTop (𝓝 (F s)) :=
      tendsto_integral_filter_of_dominated_convergence (bound := stableSubDensity α l)
        (Eventually.of_forall fun n ↦
          (integrableOn_cexp_neg_mul_stableSubDensity (hseq_re n).le).aestronglyMeasurable)
        (Eventually.of_forall fun n ↦
          ae_norm_cexp_mul_le (stableSubDensity_nonneg α l) (hseq_re n).le)
        (integrableOn_stableSubDensity α l)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦
          ((Complex.continuous_exp.comp ((continuous_id.mul continuous_const).neg)).mul
            continuous_const).continuousAt.tendsto.comp hseq_tend)
    have hG_cont : ContinuousAt G s := Complex.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (Complex.continuousAt_cpow_const_of_re_pos (Or.inl hs)
        (by rw [Complex.ofReal_re]; positivity)))
    exact tendsto_nhds_unique hF_lim
      ((hG_cont.tendsto.comp hseq_tend).congr fun n ↦ (hEq_U (hseq_re n)).symm)
  · exact hEq_U hs_pos

private lemma re_cpow_ofReal_ge_of_re_pos {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {s : ℂ} (hs : 0 < s.re) :
    Real.cos (α * π / 2) * ‖s‖ ^ α ≤ (s ^ (α : ℂ)).re := by
  have harg : |s.arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs)
  rw [Complex.cpow_ofReal_re, mul_comm (‖s‖ ^ α)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg s) α)
  rw [← Real.cos_abs (s.arg * α)]
  have hmul_abs : |s.arg * α| ≤ α * π / 2 := by rw [abs_mul, abs_of_pos hα₀]; nlinarith [harg.le]
  exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by nlinarith [Real.pi_pos]⟩
    ⟨by positivity, by nlinarith [Real.pi_pos]⟩ hmul_abs

private lemma integrable_exp_neg_mul_abs_rpow {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) :
    Integrable (fun y : ℝ ↦ Real.exp (-(κ * |y| ^ α))) volume := by
  have hIoi : IntegrableOn (fun y : ℝ ↦ Real.exp (-(κ * |y| ^ α))) (Ioi 0) volume :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (p := α) (b := κ) (by norm_num) hα
      hκ).congr_fun (fun y hy ↦ by simp [abs_of_pos hy, neg_mul]) measurableSet_Ioi
  have hIio : IntegrableOn (fun y : ℝ ↦ Real.exp (-(κ * |y| ^ α))) (Iio 0) volume := by
    have hcomp := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (s := Ioi (0 : ℝ))).mpr hIoi
    exact (hcomp.congr_fun (fun y _ ↦ by simp [abs_neg]) (by
      rw [show (fun x : ℝ ↦ -x) ⁻¹' Ioi 0 = Iio 0 by ext x; simp]
      exact measurableSet_Iio)).mono_set fun y hy ↦ by simp [mem_Iio.mp hy]
  have hIci : IntegrableOn (fun y : ℝ ↦ Real.exp (-(κ * |y| ^ α))) (Ici 0) volume :=
    (hIoi.union (integrableOn_singleton (μ := volume) (x := (0 : ℝ)) (hx := by simp))).mono_set
      fun y hy ↦ by rcases (mem_Ici.mp hy).eq_or_lt with rfl | hy' <;> simp [*]
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ))]; exact hIio.union hIci

/-- Vertical-line integrability along `Re s = a > 0` for `s ↦ cexp (s * t - l * s ^ α)` when
`0 < α < 1` and `0 < l`. -/
theorem verticalIntegrable_exp_sub_mul_cpow {α l t a : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl : 0 < l) (ha : 0 < a) :
    Complex.VerticalIntegrable (fun s : ℂ ↦ Complex.exp (s * (t : ℂ) - (l : ℂ) * s ^ (α : ℂ)))
      a := by
  have hcos : 0 < Real.cos (α * π / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  refine ((integrable_exp_neg_mul_abs_rpow hα₀ (mul_pos hl hcos)).const_mul
    (Real.exp (a * t))).mono' ?_ (ae_of_all _ fun y ↦ ?_)
  · have hcpow : Continuous fun y : ℝ ↦ ((a : ℂ) + (y : ℂ) * I) ^ (α : ℂ) :=
      continuous_iff_continuousAt.mpr fun y ↦
        (Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp [ha.le]))
          (by simp [hα₀])).comp (by fun_prop)
    exact (Complex.continuous_exp.comp
      ((((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul
        continuous_const)).sub (continuous_const.mul hcpow))).aestronglyMeasurable
  · rw [Complex.norm_exp, Complex.sub_re]
    have hnorm_ge : |y| ≤ ‖(a : ℂ) + (y : ℂ) * I‖ := by
      simpa using Complex.abs_im_le_norm ((a : ℂ) + (y : ℂ) * I)
    have hpow_ge := (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg y) hnorm_ge hα₀.le) hcos.le).trans
      (re_cpow_ofReal_ge_of_re_pos hα₀ hα₁ (by simp [ha]))
    have hre1 : (((a : ℂ) + (y : ℂ) * I) * (t : ℂ)).re = a * t := by simp
    have hre2 : ((l : ℂ) * ((a : ℂ) + (y : ℂ) * I) ^ (α : ℂ)).re =
        l * (((a : ℂ) + (y : ℂ) * I) ^ (α : ℂ)).re := by simp
    rw [hre1, hre2, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le

/-- **Bromwich inversion for `exp (-l s^α)`**: for `0 < α < 1`, `0 < l`, `0 < a`, and any
`t : ℝ`,
`verticalLineIntegral a (fun s ↦ cexp (s * t - l * s ^ α)) = stableSubDensity (2 * α) l t`. -/
theorem verticalLineIntegral_exp_sub_mul_cpow {α l t a : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl : 0 < l) (ha : 0 < a) :
    verticalLineIntegral a (fun s : ℂ ↦ Complex.exp (s * (t : ℂ) - (l : ℂ) * s ^ (α : ℂ))) =
      (stableSubDensity (2 * α) l t : ℂ) := by
  let g : ℝ → ℂ := fun τ ↦ (Real.exp (-a * τ) * stableSubDensity (2 * α) l τ : ℝ)
  have _ := continuous_stableSubDensity (2 * α) l
  have hg_cont : Continuous g := by fun_prop
  have hg_int : Integrable g := by
    have hi : Integrable ((Ioi (0 : ℝ)).indicator g) := by
      rw [integrable_indicator_iff measurableSet_Ioi]
      refine (integrableOn_stableSubDensity (2 * α) l).norm.mono'
        hg_cont.aestronglyMeasurable.restrict
        (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦ by
          have hnn := stableSubDensity_nonneg (2 * α) l τ
          rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn),
            Real.norm_of_nonneg hnn]
          exact mul_le_of_le_one_left hnn
            (Real.exp_le_one_iff.mpr (by nlinarith [(mem_Ioi.mp hτ).le])))
    refine hi.congr (ae_of_all _ fun τ ↦ ?_)
    by_cases hτ : 0 < τ
    · simp [hτ]
    · simp [g, hτ, stableSubDensity_of_nonpos_right (by linarith : 0 < 2 * α)
        (by linarith : 2 * α < 2) l (not_lt.mp hτ)]
  have hfg : ∀ ξ : ℝ, 𝓕 g ξ =
      Complex.exp (-(l : ℂ) * ((a : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) ^ (α : ℂ)) := fun ξ ↦ by
    rw [Real.fourier_real_eq_integral_exp_smul]
    have h0 : (∫ τ : ℝ, Complex.exp (((-2 * π * τ * ξ : ℝ) : ℂ) * I) • g τ) =
        ∫ τ in Ioi (0 : ℝ), Complex.exp (-(((a : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) * (τ : ℂ))) *
          (stableSubDensity (2 * α) l τ : ℂ) := by
      rw [← integral_indicator measurableSet_Ioi]; refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
      by_cases hτ : 0 < τ
      · rw [indicator_of_mem hτ]; dsimp only [g]
        simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]
        rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      · rw [indicator_of_notMem hτ]
        simp [g, stableSubDensity_of_nonpos_right (by linarith : 0 < 2 * α)
          (by linarith : 2 * α < 2) l (not_lt.mp hτ)]
    rw [h0, cexp_laplace_stableSubDensity (by linarith) (by linarith) hl (by simp [ha.le]),
      show ((2 * α / 2 : ℝ) : ℂ) = (α : ℂ) by norm_num]
  have hfg_int : Integrable (𝓕 g) :=
    ((verticalIntegrable_exp_sub_mul_cpow (t := 0) hα₀ hα₁ hl ha).comp_mul_left'
      (show (2 * π : ℝ) ≠ 0 by positivity)).congr
      (ae_of_all _ fun ξ ↦ by rw [hfg]; push_cast; simp)
  have hmult : Complex.exp ((a : ℂ) * (t : ℂ)) * (𝓕⁻ (𝓕 g) t) =
      (stableSubDensity (2 * α) l t : ℂ) := by
    rw [congr_fun (hg_cont.fourierInv_fourier_eq hg_int hfg_int) t]
    dsimp only [g]
    rw [Complex.ofReal_mul, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]; simp
  rw [← hmult, Real.fourierInv_eq', ← integral_const_mul]
  have heq : (∫ ξ : ℝ, Complex.exp ((a : ℂ) * (t : ℂ)) *
      (Complex.exp (((2 * π * ⟪ξ, t⟫ : ℝ) : ℂ) * I) • 𝓕 g ξ)) =
      ∫ ξ : ℝ, Complex.exp (((a : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) * (t : ℂ) -
        (l : ℂ) * ((a : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) ^ (α : ℂ)) := by
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only; rw [smul_eq_mul, hfg ξ, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [heq, verticalLineIntegral_def]
  have hcov := Measure.integral_comp_mul_left (fun y : ℝ ↦
      Complex.exp (((a : ℂ) + (y : ℂ) * I) * (t : ℂ) -
        (l : ℂ) * ((a : ℂ) + (y : ℂ) * I) ^ (α : ℂ))) (2 * π)
  rw [abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_ofNat] at hcov
  rw [one_div, ← hcov]

/-- Spatial-temporal scaling invariance of `stableSubDensity`: for `0 < α < 2`, `0 < l`, and
`0 < t`, `stableSubDensity α l t = l ^ (-2 / α) * stableSubDensity α 1 (t / l ^ (2 / α))`. -/
theorem stableSubDensity_scale_eq {α l t : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hl : 0 < l)
    (ht : 0 < t) :
    stableSubDensity α l t = l ^ (-2 / α) * stableSubDensity α 1 (t / l ^ (2 / α)) := by
  let c : ℝ := l ^ (2 / α); have hc : 0 < c := Real.rpow_pos_of_pos hl _
  let g : ℝ → ℝ := fun τ ↦ c⁻¹ * stableSubDensity α 1 (τ / c)
  have hg_int : IntegrableOn (fun τ : ℝ ↦ Real.exp (-((0 : ℝ) * τ)) * g τ) (Ioi 0) := by
    have h1 : IntegrableOn (fun τ : ℝ ↦ c⁻¹ * stableSubDensity α 1 (τ * c⁻¹)) (Ioi 0) :=
      ((integrableOn_Ioi_comp_mul_right_iff (stableSubDensity α 1) 0 (inv_pos.mpr hc)).mpr
        (by simpa using integrableOn_stableSubDensity α 1)).const_mul c⁻¹
    exact h1.congr_fun (fun _ _ ↦ by simp [g, div_eq_mul_inv]) measurableSet_Ioi
  have hlap : ∀ u ≥ (0 : ℝ), ∫ τ in Ioi (0 : ℝ), Real.exp (-(u * τ)) * stableSubDensity α l τ =
      ∫ τ in Ioi (0 : ℝ), Real.exp (-(u * τ)) * g τ := fun u hu ↦ by
    have hg_eq : (∫ τ in Ioi (0 : ℝ), Real.exp (-(u * τ)) * g τ) =
        ∫ s in Ioi (0 : ℝ), Real.exp (-((u * c) * s)) * stableSubDensity α 1 s := by
      have hcov := MeasureTheory.integral_comp_mul_left_Ioi
        (fun τ : ℝ ↦ Real.exp (-(u * τ)) * stableSubDensity α 1 (τ / c)) 0 hc
      simp only [mul_zero, smul_eq_mul] at hcov
      calc (∫ τ in Ioi (0 : ℝ), Real.exp (-(u * τ)) * g τ)
          = c⁻¹ * ∫ τ in Ioi (0 : ℝ), Real.exp (-(u * τ)) * stableSubDensity α 1 (τ / c) := by
            rw [← integral_const_mul]
            exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by dsimp only [g]; ring
        _ = ∫ s in Ioi (0 : ℝ), Real.exp (-(u * (c * s))) * stableSubDensity α 1 (c * s / c) :=
            hcov.symm
        _ = _ := setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
            rw [mul_div_cancel_left₀ s hc.ne', mul_assoc]
    have hc_pow : c ^ (α / 2) = l := by
      dsimp only [c]; rw [← Real.rpow_mul hl.le, show 2 / α * (α / 2) = 1 by field_simp [hα₀.ne'],
        Real.rpow_one]
    rw [hg_eq, laplace_stableSubDensity hα₀ hα₂ hl hu,
      laplace_stableSubDensity hα₀ hα₂ one_pos (mul_nonneg hu hc.le),
      one_mul, Real.mul_rpow hu hc.le, hc_pow, mul_comm (u ^ (α / 2)) l]
  have heq := eq_of_laplace_eq_of_continuousOn (continuous_stableSubDensity α l).continuousOn
    (continuous_const.mul ((continuous_stableSubDensity α 1).comp
      (continuous_id.div_const c))).continuousOn
    (by simpa using integrableOn_stableSubDensity α l) hg_int hlap ht
  dsimp only [g, c] at heq; rwa [← Real.rpow_neg hl.le, show -(2 / α) = -2 / α by ring] at heq

end ProbabilityTheory

/-! ### Section 2: Mainardi M-Wright Scaling Identification and Half-Order Gaussian -/

namespace Real

/-- Exact Mainardi M-Wright identification with the one-sided stable subordinator density:
for `0 < α < 1`, `0 < l`, and `0 < t`,
`l * α * t ^ (-(α + 1)) * Real.mWright α (l * t ^ (-α)) =`
`ProbabilityTheory.stableSubDensity (2 * α) l t`. -/
theorem rpow_mul_mWright_eq_stableSubDensity {α l t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl : 0 < l) (ht : 0 < t) :
    l * α * t ^ (-(α + 1)) * Real.mWright α (l * t ^ (-α)) =
      ProbabilityTheory.stableSubDensity (2 * α) l t := by
  let z : ℝ := l * t ^ (-α)
  have hz : 0 < z := mul_pos hl (Real.rpow_pos_of_pos ht _)
  rw [Real.mWright_eq_rpow_mul_stableSubDensity hα₀ hα₁ hz,
    ProbabilityTheory.stableSubDensity_scale_eq (by linarith) (by linarith) hl ht,
    show -2 / (2 * α) = -1 / α by field_simp [hα₀.ne'],
    show (2 : ℝ) / (2 * α) = 1 / α by field_simp [hα₀.ne']]
  have hz_arg : z ^ (-1 / α) = t / l ^ (1 / α) := by
    dsimp only [z]
    rw [Real.mul_rpow hl.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le,
      show -α * (-1 / α) = 1 by field_simp [hα₀.ne'], Real.rpow_one,
      show -1 / α = -(1 / α) by ring, Real.rpow_neg hl.le, mul_comm, ← div_eq_mul_inv]
  have hz_pref : l * α * t ^ (-(α + 1)) * (α * z ^ (1 + 1 / α))⁻¹ = l ^ (-1 / α) := by
    dsimp only [z]
    have hexp : -α * (1 + 1 / α) = -(α + 1) := by field_simp [hα₀.ne']
    rw [Real.mul_rpow hl.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le, hexp,
      Real.rpow_add hl 1 (1 / α), Real.rpow_one,
      show -1 / α = -(1 / α) by ring, Real.rpow_neg hl.le]
    have hl1 : l ^ (1 / α) ≠ 0 := (Real.rpow_pos_of_pos hl _).ne'
    have ht1 : t ^ (-(α + 1)) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
    field_simp [hl.ne', hα₀.ne', hl1, ht1]
  rw [hz_arg, ← mul_assoc, hz_pref]

private lemma gamma_add_half_nat (k : ℕ) :
    Real.Gamma ((k : ℝ) + 1 / 2) =
      ((2 * k).factorial : ℝ) / ((4 : ℝ) ^ k * (k.factorial : ℝ)) * √π := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_add, Nat.mul_zero, Nat.factorial_zero, pow_zero, one_mul,
      Nat.cast_one, div_self one_ne_zero, one_mul, Real.Gamma_one_half_eq]
  | succ k ih =>
    have hk : ((k + 1 : ℕ) : ℝ) + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 := by push_cast; ring
    rw [hk, Real.Gamma_add_one (by positivity), ih]
    have hf2 : ((2 * (k + 1)).factorial : ℝ) =
        (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hf1 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [hf2, hf1, pow_succ]
    field_simp [hfac_ne, hk1_ne]
    ring

/-- Half-order Mainardi M-Wright Gaussian evaluation:
`Real.mWright (1 / 2) z = (√π)⁻¹ * Real.exp (-z ^ 2 / 4)`. -/
theorem mWright_half (z : ℝ) : mWright (1 / 2) z = (√π)⁻¹ * Real.exp (-z ^ 2 / 4) := by
  let f : ℕ → ℝ := fun j ↦ (-z) ^ j / (j.factorial : ℝ) *
    Real.Gamma ((1 / 2) * ((j : ℝ) + 1)) * Real.sin (π * (1 / 2) * ((j : ℝ) + 1))
  have hf : Summable f :=
    summable_mWright_term (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) z
  have hf_even : Summable fun k : ℕ ↦ f (2 * k) :=
    hf.comp_injective (mul_right_injective₀ two_ne_zero)
  have hf_odd : Summable fun k : ℕ ↦ f (2 * k + 1) :=
    hf.comp_injective fun _ _ h ↦ by omega
  have hodd_zero : ∀ k : ℕ, f (2 * k + 1) = 0 := fun k ↦ by
    dsimp only [f]
    have hsin : Real.sin (π * (1 / 2) * (((2 * k + 1 : ℕ) : ℝ) + 1)) = 0 := by
      rw [show π * (1 / 2) * (((2 * k + 1 : ℕ) : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) * π by
        push_cast; ring]
      exact Real.sin_nat_mul_pi (k + 1)
    rw [hsin, mul_zero]
  have heven_eq : ∀ k : ℕ, f (2 * k) = √π * ((-z ^ 2 / 4) ^ k / (k.factorial : ℝ)) := fun k ↦ by
    dsimp only [f]
    have hg : (1 / 2 : ℝ) * (((2 * k : ℕ) : ℝ) + 1) = (k : ℝ) + 1 / 2 := by push_cast; ring
    have hs : Real.sin (π * (1 / 2) * (((2 * k : ℕ) : ℝ) + 1)) = (-1 : ℝ) ^ k := by
      rw [show π * (1 / 2) * (((2 * k : ℕ) : ℝ) + 1) = (k : ℝ) * π + π / 2 by push_cast; ring,
        Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
    have hpz : (-z) ^ (2 * k) = (z ^ 2) ^ k := by rw [pow_mul, neg_sq]
    have hpz' : (-z ^ 2 / 4) ^ k = (-1 : ℝ) ^ k * (z ^ 2) ^ k / (4 : ℝ) ^ k := by
      rw [show -z ^ 2 / 4 = (-1 : ℝ) * z ^ 2 / 4 by ring, div_pow, mul_pow]
    have hf2_ne : ((2 * k).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))
    have hf1_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [hg, gamma_add_half_nat k, hs, hpz, hpz']
    field_simp [hf2_ne, hf1_ne]
  have hexp_r := congrFun Real.exp_eq_exp_ℝ (-z ^ 2 / 4)
  rw [NormedSpace.exp_eq_tsum_div] at hexp_r
  dsimp only at hexp_r
  rw [mWright_apply, show (∑' j : ℕ, f j) = (∑' k : ℕ, f (2 * k)) + ∑' k : ℕ, f (2 * k + 1) from
    (tsum_even_add_odd hf_even hf_odd).symm]
  simp_rw [hodd_zero, heven_eq, tsum_zero, add_zero, tsum_mul_left, ← hexp_r]
  have hsq : π = √π * √π := (Real.mul_self_sqrt Real.pi_pos.le).symm
  have hsp : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hinv : π⁻¹ * √π = (√π)⁻¹ :=
    mul_left_cancel₀ hsp (by
      rw [mul_inv_cancel₀ hsp, mul_left_comm, ← hsq, inv_mul_cancel₀ Real.pi_ne_zero])
  calc π⁻¹ * (√π * Real.exp (-z ^ 2 / 4))
      = (π⁻¹ * √π) * Real.exp (-z ^ 2 / 4) := by ring
    _ = (√π)⁻¹ * Real.exp (-z ^ 2 / 4) := by rw [hinv]

end Real

/-! ### Section 3: Chernoff Tail Bound and Geometric Rational-Exponential Kernels -/

namespace ProbabilityTheory

/-- Chernoff exponential-tilting bound on `(0, t]` for the one-sided α-stable subordinator density:
for `0 < α < 1`, `0 < l`, and `0 < t`,
`∫ τ in Ioc 0 t, stableSubDensity (2 * α) l τ ≤
  exp (-(1 - α) * (α / t) ^ (α / (1 - α)) * l ^ (1 / (1 - α)))`. -/
theorem integral_stableSubDensity_Ioc_le_exp {α l t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl : 0 < l) (ht : 0 < t) :
    ∫ τ in Ioc (0 : ℝ) t, stableSubDensity (2 * α) l τ ≤
      Real.exp (-(1 - α) * (α / t) ^ (α / (1 - α)) * l ^ (1 / (1 - α))) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  let u : ℝ := (α * l / t) ^ (1 / (1 - α))
  have hu : 0 < u := Real.rpow_pos_of_pos (div_pos (mul_pos hα₀ hl) ht) _
  have hint_Ioc : IntegrableOn (fun τ : ℝ ↦ Real.exp (u * (t - τ)) * stableSubDensity (2 * α) l τ)
      (Ioc 0 t) volume := by
    refine ((integrableOn_stableSubDensity (2 * α) l).mono_set Ioc_subset_Ioi_self).bdd_mul
      (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ ?_) (c := Real.exp (u * t))
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hτ.1]) hu.le)
  have hint_exp : IntegrableOn (fun τ : ℝ ↦ Real.exp (-(u * τ)) * stableSubDensity (2 * α) l τ)
      (Ioi 0) volume :=
    (integrableOn_stableSubDensity (2 * α) l).mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (measurable_stableSubDensity (2 * α) l).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦ by
        have hnn := stableSubDensity_nonneg (2 * α) l τ
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn)]
        exact mul_le_of_le_one_left hnn
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hu.le (mem_Ioi.mp hτ).le))))
  have h1 : ∫ τ in Ioc (0 : ℝ) t, stableSubDensity (2 * α) l τ ≤ Real.exp (u * t) *
      ∫ τ in Ioi (0 : ℝ), Real.exp (-(u * τ)) * stableSubDensity (2 * α) l τ :=
    calc ∫ τ in Ioc (0 : ℝ) t, stableSubDensity (2 * α) l τ
        ≤ ∫ τ in Ioc (0 : ℝ) t, Real.exp (u * (t - τ)) * stableSubDensity (2 * α) l τ :=
          setIntegral_mono_on ((integrableOn_stableSubDensity (2 * α) l).mono_set
            Ioc_subset_Ioi_self) hint_Ioc measurableSet_Ioc fun τ hτ ↦
            le_mul_of_one_le_left (stableSubDensity_nonneg _ _ _)
              (Real.one_le_exp (mul_nonneg hu.le (sub_nonneg.mpr hτ.2)))
      _ = Real.exp (u * t) * ∫ τ in Ioc (0 : ℝ) t,
            Real.exp (-(u * τ)) * stableSubDensity (2 * α) l τ := by
          rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
          rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (u * t) * ∫ τ in Ioi (0 : ℝ),
            Real.exp (-(u * τ)) * stableSubDensity (2 * α) l τ :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_exp
            (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦
              mul_nonneg (Real.exp_pos _).le (stableSubDensity_nonneg _ _ _))
            Ioc_subset_Ioi_self.eventuallySubset) (Real.exp_pos _).le
  rw [laplace_stableSubDensity (by linarith) (by linarith) hl hu.le, show 2 * α / 2 = α by ring,
    ← Real.exp_add] at h1
  refine h1.trans_eq (congrArg Real.exp ?_)
  have ht_pow : t ^ (-(1 / (1 - α))) * t = t ^ (-α / (1 - α)) := by
    nth_rw 2 [← Real.rpow_one t]; rw [← Real.rpow_add ht]; congr 1; field_simp [h1α.ne']; ring
  have hl_pow : l * l ^ (1 / (1 - α) * α) = l ^ (1 / (1 - α)) := by
    nth_rw 1 [← Real.rpow_one l, ← Real.rpow_add hl]; congr 1; field_simp [h1α.ne']; ring
  have hα_split : α ^ (1 / (1 - α)) - α ^ (α / (1 - α)) = -(1 - α) * α ^ (α / (1 - α)) := by
    rw [show α ^ (1 / (1 - α)) = α ^ (1 + α / (1 - α)) by congr 1; field_simp [h1α.ne']; ring,
      Real.rpow_add hα₀, Real.rpow_one]; ring
  have hu_t : u * t = α ^ (1 / (1 - α)) * l ^ (1 / (1 - α)) * t ^ (-α / (1 - α)) := by
    dsimp only [u]; rw [Real.div_rpow (mul_pos hα₀ hl).le ht.le, Real.mul_rpow hα₀.le hl.le,
      div_eq_mul_inv _ (t ^ _), ← Real.rpow_neg ht.le, mul_assoc, ht_pow]
  have hu_α : l * u ^ α = α ^ (α / (1 - α)) * l ^ (1 / (1 - α)) * t ^ (-α / (1 - α)) := by
    dsimp only [u]; rw [← Real.rpow_mul (div_pos (mul_pos hα₀ hl) ht).le,
      Real.div_rpow (mul_pos hα₀ hl).le ht.le, Real.mul_rpow hα₀.le hl.le, div_eq_mul_inv _ (t ^ _),
      ← Real.rpow_neg ht.le, show 1 / (1 - α) * α = α / (1 - α) by ring]
    calc l * (α ^ (α / (1 - α)) * l ^ (α / (1 - α)) * t ^ (-(α / (1 - α))))
        = α ^ (α / (1 - α)) * (l * l ^ (1 / (1 - α) * α)) * t ^ (-α / (1 - α)) := by
          rw [show 1 / (1 - α) * α = α / (1 - α) by ring, neg_div]; ring
      _ = α ^ (α / (1 - α)) * l ^ (1 / (1 - α)) * t ^ (-α / (1 - α)) := by rw [hl_pow]
  rw [hu_t, hu_α, Real.div_rpow hα₀.le ht.le, div_eq_mul_inv (α ^ _), ← Real.rpow_neg ht.le,
    neg_div]
  linear_combination (l ^ (1 / (1 - α)) * t ^ (-(α / (1 - α)))) * hα_split

/-- Inverse Laplace kernel of `s ↦ exp (-l₁ * s ^ α) / (1 - σ * exp (-l₂ * s ^ α))` for
`0 < α < 1`, `l₁, l₂ > 0`, and `|σ| ≤ 1`, defined by its series of stable subordinator densities. -/
def stretchedExpGeomKernel (α l₁ l₂ σ t : ℝ) : ℝ :=
  ∑' n : ℕ, σ ^ n * stableSubDensity (2 * α) (l₁ + n * l₂) t

/-- Unfolding formula for `stretchedExpGeomKernel`. -/
lemma stretchedExpGeomKernel_def (α l₁ l₂ σ t : ℝ) :
    stretchedExpGeomKernel α l₁ l₂ σ t =
      ∑' n : ℕ, σ ^ n * stableSubDensity (2 * α) (l₁ + n * l₂) t := rfl

/-- Vanishing on `(-∞, 0]` of `stretchedExpGeomKernel`. -/
@[simp]
theorem stretchedExpGeomKernel_of_nonpos {α l₁ l₂ σ t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (ht : t ≤ 0) :
    stretchedExpGeomKernel α l₁ l₂ σ t = 0 := by
  simp [stretchedExpGeomKernel_def, stableSubDensity_of_nonpos_right (by linarith : 0 < 2 * α)
    (by linarith : 2 * α < 2) _ ht]

/-- Nonnegativity of `stretchedExpGeomKernel` when `0 ≤ σ`. -/
theorem stretchedExpGeomKernel_nonneg {α l₁ l₂ σ t : ℝ} (hσ : 0 ≤ σ) :
    0 ≤ stretchedExpGeomKernel α l₁ l₂ σ t :=
  tsum_nonneg fun n ↦ mul_nonneg (pow_nonneg hσ n) (stableSubDensity_nonneg _ _ _)

private lemma stretchedExpGeomKernel_unif_bound {α l₁ l₂ σ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hσ : |σ| ≤ 1) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n : ℕ, ∀ t : ℝ,
      ‖σ ^ n * stableSubDensity (2 * α) (l₁ + n * l₂) t‖ ≤ u n := by
  have hcos : 0 < Real.cos (Real.pi * (2 * α / 2) / 2) := by
    rw [show Real.pi * (2 * α / 2) / 2 = α * π / 2 by ring]
    exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  let C₀ : ℝ := Real.Gamma ((2 * α) / 2)⁻¹ /
    (Real.pi * (2 * α / 2) * (Real.cos (Real.pi * (2 * α / 2) / 2)) ^ (1 / α))
  let C : ℝ := C₀ * l₂ ^ (-1 / α)
  let u : ℕ → ℝ := fun n ↦ if n = 0 then C₀ * l₁ ^ (-1 / α) else C * ((n : ℝ) ^ (1 / α))⁻¹
  refine ⟨u, (summable_nat_add_iff 1).mp ((summable_nat_add_iff 1).mpr
    ((Real.summable_nat_rpow_inv.mpr (one_lt_one_div hα₀ hα₁)).mul_left C) |>.congr
      fun _ ↦ by simp [u]), fun n t ↦ ?_⟩
  have hln : 0 < l₁ + (n : ℝ) * l₂ := by positivity
  have hsd := stableSubDensity_le (by linarith : 0 < 2 * α) (by linarith : 2 * α < 2) hln t
  rw [stableSubScale_of_pos (by linarith : 0 < 2 * α) (by linarith : 2 * α < 2) hln,
    show (2 : ℝ) / (2 * α) = 1 / α by field_simp [hα₀.ne'], Real.mul_rpow hln.le hcos.le] at hsd
  have hpow_neg : ((l₁ + (n : ℝ) * l₂) ^ (1 / α))⁻¹ = (l₁ + (n : ℝ) * l₂) ^ (-1 / α) := by
    rw [show (-1 / α : ℝ) = -(1 / α) by ring, Real.rpow_neg hln.le]
  have hsd_le : stableSubDensity (2 * α) (l₁ + n * l₂) t ≤ C₀ * (l₁ + n * l₂) ^ (-1 / α) := by
    refine hsd.trans_eq ?_; dsimp only [C₀]; rw [← hpow_neg]; field_simp
  have hnorm : ‖σ ^ n * stableSubDensity (2 * α) (l₁ + n * l₂) t‖ ≤
      stableSubDensity (2 * α) (l₁ + n * l₂) t := by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (stableSubDensity_nonneg _ _ _)]
    exact mul_le_of_le_one_left (stableSubDensity_nonneg _ _ _) (pow_le_one₀ (abs_nonneg _) hσ)
  rcases eq_or_ne n 0 with rfl | hn
  · simpa [u] using hnorm.trans hsd_le
  · have hn_pos : (0 : ℝ) < (n : ℝ) * l₂ := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hl₂
    have hpow_le := Real.rpow_le_rpow_of_nonpos hn_pos (show (n : ℝ) * l₂ ≤ l₁ + n * l₂ by linarith)
      (show -1 / α ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by norm_num) hα₀.le)
    have hpow_eq : ((n : ℝ) * l₂) ^ (-1 / α) = l₂ ^ (-1 / α) * ((n : ℝ) ^ (1 / α))⁻¹ := by
      rw [Real.mul_rpow (Nat.cast_nonneg _) hl₂.le, show -1 / α = -(1 / α) by ring,
        Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg hl₂.le, mul_comm]
    have hC₀_nn : 0 ≤ C₀ := by
      have := Real.Gamma_pos_of_pos (inv_pos.mpr (by linarith : 0 < 2 * α / 2))
      dsimp only [C₀]; positivity
    have hC_eq : C₀ * ((n : ℝ) * l₂) ^ (-1 / α) = C * ((n : ℝ) ^ (1 / α))⁻¹ := by
      rw [hpow_eq]; dsimp only [C]; ring
    simpa [u, hn] using (hnorm.trans hsd_le).trans
      ((mul_le_mul_of_nonneg_left hpow_le hC₀_nn).trans_eq hC_eq)

/-- Continuity on `ℝ` of `stretchedExpGeomKernel` for `0 < α < 1`, `l₁, l₂ > 0`, and `|σ| ≤ 1`. -/
theorem continuous_stretchedExpGeomKernel {α l₁ l₂ σ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hσ : |σ| ≤ 1) :
    Continuous (stretchedExpGeomKernel α l₁ l₂ σ) := by
  obtain ⟨u, hu_sum, hu_bd⟩ := stretchedExpGeomKernel_unif_bound hα₀ hα₁ hl₁ hl₂ hσ
  exact continuous_tsum (fun n ↦ continuous_const.mul (continuous_stableSubDensity _ _))
    hu_sum hu_bd

private lemma norm_exp_neg_mul_cpow_le {α l₂ σ a : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₂ : 0 < l₂) (hσ : |σ| ≤ 1) (ha : 0 < a) (y : ℝ) :
    let r := |σ| * Real.exp (-(l₂ * Real.cos (α * π / 2) * a ^ α))
    r < 1 ∧ ‖(σ : ℂ) * Complex.exp (-(l₂ : ℂ) * ((a : ℂ) + (y : ℂ) * I) ^ (α : ℂ))‖ ≤ r := by
  have hcos : 0 < Real.cos (α * π / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hr_lt : |σ| * Real.exp (-(l₂ * Real.cos (α * π / 2) * a ^ α)) < 1 :=
    (mul_le_of_le_one_left (Real.exp_pos _).le hσ).trans_lt (Real.exp_lt_one_iff.mpr
      (neg_neg_iff_pos.mpr (mul_pos (mul_pos hl₂ hcos) (Real.rpow_pos_of_pos ha _))))
  refine ⟨hr_lt, ?_⟩
  have hnorm_a : a ≤ ‖(a : ℂ) + (y : ℂ) * I‖ := by
    simpa [abs_of_pos ha] using Complex.abs_re_le_norm ((a : ℂ) + (y : ℂ) * I)
  have hre_ge := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le hnorm_a hα₀.le) hcos.le).trans
    (re_cpow_ofReal_ge_of_re_pos hα₀ hα₁ (by simp [ha]))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
    show (-(l₂ : ℂ) * ((a : ℂ) + (y : ℂ) * I) ^ (α : ℂ)).re =
      -(l₂ * (((a : ℂ) + (y : ℂ) * I) ^ (α : ℂ)).re) by simp]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (abs_nonneg _)

private lemma norm_exp_neg_mul_cpow_lt_one {α l₂ σ : ℝ} {s : ℂ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₂ : 0 < l₂) (hσ : |σ| ≤ 1) (hs : 0 < s.re) :
    ‖(σ : ℂ) * Complex.exp (-(l₂ : ℂ) * s ^ (α : ℂ))‖ < 1 := by
  have hs_eq : s = ((s.re : ℂ) + (s.im : ℂ) * I) := (Complex.re_add_im s).symm
  have h := norm_exp_neg_mul_cpow_le hα₀ hα₁ hl₂ hσ hs s.im
  rw [← hs_eq] at h; exact h.2.trans_lt h.1

private lemma cexp_laplace_stretchedExpGeomKernel_aux {α l₁ l₂ σ : ℝ} {s : ℂ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hσ : |σ| ≤ 1) (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s * (t : ℂ))) *
        (stretchedExpGeomKernel α l₁ l₂ σ t : ℂ)) (Ioi 0) volume ∧
      ∫ t in Ioi (0 : ℝ), Complex.exp (-(s * (t : ℂ))) *
        (stretchedExpGeomKernel α l₁ l₂ σ t : ℂ) =
        Complex.exp (-(l₁ : ℂ) * s ^ (α : ℂ)) /
          (1 - (σ : ℂ) * Complex.exp (-(l₂ : ℂ) * s ^ (α : ℂ))) := by
  let q : ℂ := (σ : ℂ) * Complex.exp (-(l₂ : ℂ) * s ^ (α : ℂ))
  have hq : ‖q‖ < 1 := norm_exp_neg_mul_cpow_lt_one hα₀ hα₁ hl₂ hσ hs
  let f : ℕ → ℝ → ℂ := fun n t ↦
    Complex.exp (-(s * (t : ℂ))) * ((σ ^ n * stableSubDensity (2 * α) (l₁ + n * l₂) t : ℝ) : ℂ)
  have hf_meas : ∀ n : ℕ, AEStronglyMeasurable (f n) (volume.restrict (Ioi 0)) := fun n ↦
    have _ := continuous_stableSubDensity (2 * α) (l₁ + n * l₂)
    Continuous.aestronglyMeasurable (by dsimp only [f]; fun_prop)
  have hf_int_term : ∀ n : ℕ, ∫⁻ t in Ioi (0 : ℝ), ‖f n t‖ₑ =
      ENNReal.ofReal (|σ| ^ n * Real.exp (-((l₁ + n * l₂) * s.re ^ α))) := fun n ↦ by
    have hln : 0 < l₁ + (n : ℝ) * l₂ := by positivity
    have hlap : ∫ t in Ioi (0 : ℝ), Real.exp (-(s.re * t)) *
        (|σ| ^ n * stableSubDensity (2 * α) (l₁ + n * l₂) t) =
        |σ| ^ n * Real.exp (-((l₁ + n * l₂) * s.re ^ α)) := by
      simp_rw [mul_left_comm (Real.exp (-(s.re * _)))]
      rw [integral_const_mul, laplace_stableSubDensity (by linarith) (by linarith) hln hs.le,
        show 2 * α / 2 = α by ring]
    have hint : IntegrableOn (fun t : ℝ ↦
        Real.exp (-(s.re * t)) * (|σ| ^ n * stableSubDensity (2 * α) (l₁ + n * l₂) t)) (Ioi 0) :=
      ((integrableOn_stableSubDensity (2 * α) (l₁ + n * l₂)).const_mul (|σ| ^ n)).mono'
        (Continuous.aestronglyMeasurable (by
          have _ := continuous_stableSubDensity (2 * α) (l₁ + n * l₂); fun_prop))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
          have hnn := mul_nonneg (pow_nonneg (abs_nonneg σ) n)
            (stableSubDensity_nonneg (2 * α) (l₁ + n * l₂) t)
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn)]
          exact mul_le_of_le_one_left hnn
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.le (mem_Ioi.mp ht).le))))
    rw [← hlap, ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (pow_nonneg (abs_nonneg _) _) (stableSubDensity_nonneg _ _ _)))]
    exact lintegral_congr_ae (ae_of_all _ fun t ↦ by
      simp [f, ← ofReal_norm, Complex.norm_exp, abs_of_nonneg (stableSubDensity_nonneg _ _ _)])
  have ha_sum : Summable fun n : ℕ ↦ |σ| ^ n * Real.exp (-((l₁ + n * l₂) * s.re ^ α)) := by
    have hr : |σ| * Real.exp (-(l₂ * s.re ^ α)) < 1 :=
      (mul_le_of_le_one_left (Real.exp_pos _).le hσ).trans_lt
        (Real.exp_lt_one_iff.mpr (neg_neg_iff_pos.mpr (mul_pos hl₂ (Real.rpow_pos_of_pos hs α))))
    refine ((summable_geometric_of_lt_one (by positivity) hr).mul_left
      (Real.exp (-(l₁ * s.re ^ α)))).congr fun n ↦ ?_
    rw [mul_pow, ← Real.exp_natCast_mul, mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hsum_lint : (∑' n : ℕ, ∫⁻ t in Ioi (0 : ℝ), ‖f n t‖ₑ) ≠ ⊤ := by
    simp_rw [hf_int_term, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) ha_sum]
    exact ENNReal.ofReal_ne_top
  have hint_full : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s * (t : ℂ))) *
      (stretchedExpGeomKernel α l₁ l₂ σ t : ℂ)) (Ioi 0) volume := by
    refine ⟨((Complex.continuous_exp.comp
      ((continuous_const (y := s)).mul Complex.continuous_ofReal).neg).mul
        (Complex.continuous_ofReal.comp
          (continuous_stretchedExpGeomKernel hα₀ hα₁ hl₁ hl₂ hσ))).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr hsum_lint)
    rw [← lintegral_tsum fun n ↦ (hf_meas n).eNorm]
    refine lintegral_mono fun t ↦ ?_
    obtain ⟨u, hu_sum, hu_bd⟩ := stretchedExpGeomKernel_unif_bound hα₀ hα₁ hl₁ hl₂ hσ
    have hs_t : Summable fun n : ℕ ↦ ‖f n t‖ :=
      (hu_sum.mul_left ‖Complex.exp (-(s * (t : ℂ)))‖).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun n ↦ by
          dsimp only [f]; rw [norm_mul, Complex.norm_real]
          exact mul_le_mul_of_nonneg_left (hu_bd n t) (norm_nonneg _)
    have hpt : Complex.exp (-(s * (t : ℂ))) * (stretchedExpGeomKernel α l₁ l₂ σ t : ℂ) =
        ∑' n : ℕ, f n t := by rw [stretchedExpGeomKernel_def, Complex.ofReal_tsum, ← tsum_mul_left]
    rw [hpt, ← ofReal_norm]; simp_rw [← ofReal_norm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs_t]
    exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hs_t)
  refine ⟨hint_full, ?_⟩
  have htsum := MeasureTheory.integral_tsum (μ := volume.restrict (Ioi 0))
    (f := f) hf_meas hsum_lint
  have heq_lhs : (fun t : ℝ ↦ Complex.exp (-(s * (t : ℂ))) *
      (stretchedExpGeomKernel α l₁ l₂ σ t : ℂ)) = fun t : ℝ ↦ ∑' n : ℕ, f n t := by
    ext t; rw [stretchedExpGeomKernel_def, Complex.ofReal_tsum, ← tsum_mul_left]
  rw [heq_lhs, htsum]
  have heq_term : ∀ n : ℕ, (∫ t in Ioi (0 : ℝ), f n t) =
      Complex.exp (-(l₁ : ℂ) * s ^ (α : ℂ)) * q ^ n := fun n ↦ by
    have hln : 0 < l₁ + (n : ℝ) * l₂ := by positivity
    have hpull : (∫ t in Ioi (0 : ℝ), f n t) = (σ : ℂ) ^ n * ∫ t in Ioi (0 : ℝ),
        Complex.exp (-(s * (t : ℂ))) * (stableSubDensity (2 * α) (l₁ + n * l₂) t : ℂ) := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [f]; push_cast; ring
    rw [hpull, cexp_laplace_stableSubDensity (by linarith) (by linarith) hln hs.le,
      show ((2 * α / 2 : ℝ) : ℂ) = (α : ℂ) by norm_num]
    dsimp only [q]; rw [mul_pow, ← exp_natCast_mul, mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  simp_rw [heq_term, tsum_mul_left, tsum_geometric_of_norm_lt_one hq, div_eq_mul_inv]; dsimp [q]

/-- Complex Laplace integrability on `(0, ∞)` of `stretchedExpGeomKernel` for `0 < s.re`. -/
theorem integrableOn_cexp_neg_mul_stretchedExpGeomKernel {α l₁ l₂ σ : ℝ} {s : ℂ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hσ : |σ| ≤ 1) (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s * (t : ℂ))) *
      (stretchedExpGeomKernel α l₁ l₂ σ t : ℂ)) (Ioi 0) volume :=
  (cexp_laplace_stretchedExpGeomKernel_aux hα₀ hα₁ hl₁ hl₂ hσ hs).1

/-- Complex Laplace transform evaluation on `{s : ℂ | 0 < s.re}` for `stretchedExpGeomKernel`. -/
theorem cexp_laplace_stretchedExpGeomKernel {α l₁ l₂ σ : ℝ} {s : ℂ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hσ : |σ| ≤ 1) (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-(s * (t : ℂ))) *
        (stretchedExpGeomKernel α l₁ l₂ σ t : ℂ) =
      Complex.exp (-(l₁ : ℂ) * s ^ (α : ℂ)) /
        (1 - (σ : ℂ) * Complex.exp (-(l₂ : ℂ) * s ^ (α : ℂ))) :=
  (cexp_laplace_stretchedExpGeomKernel_aux hα₀ hα₁ hl₁ hl₂ hσ hs).2

/-- Real Laplace integrability on `(0, ∞)` of `stretchedExpGeomKernel` for `0 < s`. -/
theorem integrableOn_exp_neg_mul_stretchedExpGeomKernel {α l₁ l₂ σ s : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hσ : |σ| ≤ 1) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(s * t)) * stretchedExpGeomKernel α l₁ l₂ σ t)
      (Ioi 0) volume := by
  have hci := integrableOn_cexp_neg_mul_stretchedExpGeomKernel hα₀ hα₁ hl₁ hl₂ hσ
    (s := (s : ℂ)) (by simpa using hs)
  exact IntegrableOn.congr_fun (Complex.reCLM.integrable_comp hci) (fun t _ ↦ by
    rw [Complex.reCLM_apply, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]) measurableSet_Ioi

/-- Real Laplace transform evaluation on `0 < s` for `stretchedExpGeomKernel`. -/
theorem laplace_stretchedExpGeomKernel {α l₁ l₂ σ s : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hσ : |σ| ≤ 1) (hs : 0 < s) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * stretchedExpGeomKernel α l₁ l₂ σ t =
      Real.exp (-l₁ * s ^ α) / (1 - σ * Real.exp (-l₂ * s ^ α)) := by
  have hci := integrableOn_cexp_neg_mul_stretchedExpGeomKernel hα₀ hα₁ hl₁ hl₂ hσ
    (s := (s : ℂ)) (by simpa using hs)
  have hc_re := congrArg Complex.re
    (cexp_laplace_stretchedExpGeomKernel hα₀ hα₁ hl₁ hl₂ hσ (s := (s : ℂ)) (by simpa using hs))
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hci] at hc_re
  have hl_eq : (∫ t in Ioi (0 : ℝ), Complex.reCLM (Complex.exp (-((s : ℂ) * (t : ℂ))) *
      (stretchedExpGeomKernel α l₁ l₂ σ t : ℂ))) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * stretchedExpGeomKernel α l₁ l₂ σ t :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [Complex.reCLM_apply, ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
        ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hl_eq] at hc_re
  rw [hc_re, ← Complex.ofReal_cpow hs.le, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    ← Complex.ofReal_exp, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div,
    Complex.ofReal_re]

/-- Vertical-line integrability along `Re s = a > 0` for
`s ↦ cexp (s * t) * (cexp (-l₁ * s ^ α) / (1 - σ * cexp (-l₂ * s ^ α)))`. -/
theorem verticalIntegrable_stretchedExpGeomKernel {α l₁ l₂ σ t a : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hσ : |σ| ≤ 1) (ha : 0 < a) :
    Complex.VerticalIntegrable (fun s : ℂ ↦ Complex.exp (s * (t : ℂ)) *
      (Complex.exp (-(l₁ : ℂ) * s ^ (α : ℂ)) /
        (1 - (σ : ℂ) * Complex.exp (-(l₂ : ℂ) * s ^ (α : ℂ))))) a := by
  let r : ℝ := |σ| * Real.exp (-(l₂ * Real.cos (α * π / 2) * a ^ α))
  have hr_pos : 0 < 1 - r := sub_pos.mpr (norm_exp_neg_mul_cpow_le hα₀ hα₁ hl₂ hσ ha 0).1
  have hcont : Continuous fun y : ℝ ↦
      Complex.exp (((a : ℂ) + (y : ℂ) * I) * (t : ℂ)) *
        (Complex.exp (-(l₁ : ℂ) * ((a : ℂ) + (y : ℂ) * I) ^ (α : ℂ)) /
          (1 - (σ : ℂ) * Complex.exp (-(l₂ : ℂ) * ((a : ℂ) + (y : ℂ) * I) ^ (α : ℂ)))) := by
    have hcpow : Continuous fun y : ℝ ↦ ((a : ℂ) + (y : ℂ) * I) ^ (α : ℂ) :=
      continuous_iff_continuousAt.mpr fun y ↦
        (Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp [ha.le])) (by simp [hα₀])).comp
          (by fun_prop)
    refine (Complex.continuous_exp.comp
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul
        continuous_const)).mul ((Complex.continuous_exp.comp (continuous_const.mul hcpow)).div
        (continuous_const.sub (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul hcpow)))) fun y hzero ↦ ?_)
    have hq_lt := norm_exp_neg_mul_cpow_lt_one hα₀ hα₁ hl₂ hσ (s := (a : ℂ) + (y : ℂ) * I)
      (by simp [ha])
    rw [sub_eq_zero] at hzero; rw [← hzero, norm_one] at hq_lt; exact lt_irrefl _ hq_lt
  refine ((verticalIntegrable_exp_sub_mul_cpow (t := t) hα₀ hα₁ hl₁ ha).norm.const_mul
    (1 - r)⁻¹).mono' hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  let s : ℂ := (a : ℂ) + (y : ℂ) * I
  let q : ℂ := (σ : ℂ) * Complex.exp (-(l₂ : ℂ) * s ^ (α : ℂ))
  have hq_le : ‖q‖ ≤ r := (norm_exp_neg_mul_cpow_le hα₀ hα₁ hl₂ hσ ha y).2
  have hden : 1 - r ≤ ‖1 - q‖ := by
    have := norm_sub_norm_le (1 : ℂ) q; rw [norm_one] at this; linarith
  have hnum : ‖Complex.exp (s * (t : ℂ)) * Complex.exp (-(l₁ : ℂ) * s ^ (α : ℂ))‖ =
      ‖Complex.exp (s * (t : ℂ) - (l₁ : ℂ) * s ^ (α : ℂ))‖ := by
    rw [← Complex.exp_add]; congr 2; ring
  dsimp only; rw [← mul_div_assoc, norm_div, hnum, div_eq_mul_inv, mul_comm _ ‖1 - q‖⁻¹]
  exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (by linarith) hr_pos).mpr hden) (norm_nonneg _)

/-- **Bromwich inversion for `stretchedExpGeomKernel`**: along `Re s = a > 0`, the vertical
line integral of `s ↦ cexp (s * t) * (cexp (-l₁ * s ^ α) / (1 - σ * cexp (-l₂ * s ^ α)))`
equals `stretchedExpGeomKernel α l₁ l₂ σ t`. -/
theorem verticalLineIntegral_stretchedExpGeomKernel {α l₁ l₂ σ t a : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hσ : |σ| ≤ 1) (ha : 0 < a) :
    verticalLineIntegral a (fun s : ℂ ↦ Complex.exp (s * (t : ℂ)) *
      (Complex.exp (-(l₁ : ℂ) * s ^ (α : ℂ)) /
        (1 - (σ : ℂ) * Complex.exp (-(l₂ : ℂ) * s ^ (α : ℂ))))) =
      (stretchedExpGeomKernel α l₁ l₂ σ t : ℂ) := by
  let r : ℝ := |σ| * Real.exp (-(l₂ * Real.cos (α * π / 2) * a ^ α))
  have hr_lt := (norm_exp_neg_mul_cpow_le hα₀ hα₁ hl₂ hσ ha 0).1
  let F : ℕ → ℂ → ℂ := fun n s ↦
    (σ : ℂ) ^ n * Complex.exp (s * (t : ℂ) - ((l₁ + n * l₂ : ℝ) : ℂ) * s ^ (α : ℂ))
  have hF_int : ∀ n : ℕ, Complex.VerticalIntegrable (F n) a := fun n ↦
    (verticalIntegrable_exp_sub_mul_cpow hα₀ hα₁ (by positivity : 0 < l₁ + n * l₂) ha).const_mul _
  have hF_sum : Summable fun n : ℕ ↦ ∫ y : ℝ, ‖F n ((a : ℂ) + (y : ℂ) * I)‖ := by
    let I₀ : ℝ := ∫ y : ℝ, ‖Complex.exp (((a : ℂ) + (y : ℂ) * I) * (t : ℂ) -
      (l₁ : ℂ) * ((a : ℂ) + (y : ℂ) * I) ^ (α : ℂ))‖
    refine ((summable_geometric_of_lt_one (by positivity) hr_lt).mul_right I₀).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [← integral_const_mul]
    refine integral_mono ((hF_int n).norm)
      ((verticalIntegrable_exp_sub_mul_cpow hα₀ hα₁ hl₁ ha).norm.const_mul (r ^ n)) fun y ↦ ?_
    let s : ℂ := (a : ℂ) + (y : ℂ) * I
    have hsp : F n s = ((σ : ℂ) * Complex.exp (-(l₂ : ℂ) * s ^ (α : ℂ))) ^ n *
        Complex.exp (s * (t : ℂ) - (l₁ : ℂ) * s ^ (α : ℂ)) := by
      dsimp only [F]; rw [mul_pow, ← exp_natCast_mul, mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hq_le : ‖(σ : ℂ) * Complex.exp (-(l₂ : ℂ) * s ^ (α : ℂ))‖ ≤ r :=
      (norm_exp_neg_mul_cpow_le hα₀ hα₁ hl₂ hσ ha y).2
    rw [hsp, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hq_le n) (norm_nonneg _)
  have hcongr : verticalLineIntegral a (fun s : ℂ ↦ Complex.exp (s * (t : ℂ)) *
      (Complex.exp (-(l₁ : ℂ) * s ^ (α : ℂ)) /
        (1 - (σ : ℂ) * Complex.exp (-(l₂ : ℂ) * s ^ (α : ℂ))))) =
      verticalLineIntegral a (fun s : ℂ ↦ ∑' n : ℕ, F n s) := by
    refine verticalLineIntegral_congr fun y ↦ ?_
    let s : ℂ := (a : ℂ) + (y : ℂ) * I
    let q : ℂ := (σ : ℂ) * Complex.exp (-(l₂ : ℂ) * s ^ (α : ℂ))
    have hq_lt := norm_exp_neg_mul_cpow_lt_one hα₀ hα₁ hl₂ hσ (s := s) (by simp [s, ha])
    have hterm : ∀ n : ℕ, F n s = Complex.exp (s * (t : ℂ) - (l₁ : ℂ) * s ^ (α : ℂ)) * q ^ n :=
      fun n ↦ by
        dsimp only [F, q]; rw [mul_pow, ← exp_natCast_mul, mul_left_comm, ← Complex.exp_add]
        congr 2; push_cast; ring
    change Complex.exp (s * (t : ℂ)) * (Complex.exp (-(l₁ : ℂ) * s ^ (α : ℂ)) / (1 - q)) =
      ∑' n : ℕ, F n s
    simp_rw [hterm]
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hq_lt, div_eq_mul_inv,
      ← mul_assoc, ← Complex.exp_add]
    congr 2; ring
  rw [hcongr, verticalLineIntegral_tsum hF_int hF_sum, stretchedExpGeomKernel_def,
    Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_; dsimp only [F]
  rw [verticalLineIntegral_const_mul, verticalLineIntegral_exp_sub_mul_cpow hα₀ hα₁
    (by positivity : 0 < l₁ + n * l₂) ha]
  push_cast; rfl

/-- Local $L^1(0, t]$ integrability of `stretchedExpGeomKernel`. -/
theorem integrableOn_stretchedExpGeomKernel_Ioc {α l₁ l₂ σ t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hσ : |σ| ≤ 1) :
    IntegrableOn (stretchedExpGeomKernel α l₁ l₂ σ) (Ioc 0 t) volume :=
  (continuous_stretchedExpGeomKernel hα₀ hα₁ hl₁ hl₂ hσ).continuousOn.integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

/-- **Geometric rational-exponential $L^1(0, t)$ estimate**: for `0 < α < 1`, `l₁, l₂ > 0`,
`|σ| ≤ 1`, and `0 < t`,
`∫ τ in Ioc 0 t, |stretchedExpGeomKernel α l₁ l₂ σ τ| ≤
  (1 + t ^ α * Gamma (2 - α) / (l₂ * Λ ^ (1 - α))) * exp (-Λ * (l₁ / t ^ α) ^ (1 / (1 - α)))`
where `Λ = (1 - α) * α ^ (α / (1 - α))`. -/
theorem integral_abs_stretchedExpGeomKernel_le {α l₁ l₂ σ t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hσ : |σ| ≤ 1) (ht : 0 < t) :
    ∫ τ in Ioc (0 : ℝ) t, |stretchedExpGeomKernel α l₁ l₂ σ τ| ≤
      (1 + t ^ α * Real.Gamma (2 - α) /
        (l₂ * ((1 - α) * α ^ (α / (1 - α))) ^ (1 - α))) *
        Real.exp (-((1 - α) * α ^ (α / (1 - α))) * (l₁ / t ^ α) ^ (1 / (1 - α))) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  let p : ℝ := 1 / (1 - α); have hp1 : 1 ≤ p := (one_le_div h1α).mpr (by linarith)
  have hp_pos : 0 < p := by positivity
  let Λ : ℝ := (1 - α) * α ^ (α / (1 - α)); have hΛ : 0 < Λ := by positivity
  let E : ℝ := Real.exp (-Λ * (l₁ / t ^ α) ^ p); let b : ℝ := Λ * (l₂ / t ^ α) ^ p
  have hb : 0 < b := by positivity
  have hexp_eq : ∀ l > (0 : ℝ), -(1 - α) * (α / t) ^ (α / (1 - α)) * l ^ (1 / (1 - α)) =
      -Λ * (l / t ^ α) ^ p := fun l _ ↦ by
    dsimp only [Λ, p]
    rw [Real.div_rpow hα₀.le ht.le, Real.div_rpow (by positivity) (Real.rpow_nonneg ht.le _),
      ← Real.rpow_mul ht.le, show α * (1 / (1 - α)) = α / (1 - α) by ring]; ring
  have hI0 : ∫ τ in Ioc (0 : ℝ) t, stableSubDensity (2 * α) l₁ τ ≤ E := by
    simpa only [E, hexp_eq l₁ hl₁] using integral_stableSubDensity_Ioc_le_exp hα₀ hα₁ hl₁ ht
  have hIn : ∀ k : ℕ, ∫ τ in Ioc (0 : ℝ) t, stableSubDensity (2 * α) (l₁ + (k + 1 : ℕ) * l₂) τ ≤
      E * Real.exp (-b * ((k + 1 : ℕ) : ℝ) ^ p) := fun k ↦ by
    have hln : 0 < l₁ + ((k + 1 : ℕ) : ℝ) * l₂ := by positivity
    have hbd := (integral_stableSubDensity_Ioc_le_exp hα₀ hα₁ hln ht).trans_eq
      (congrArg Real.exp (hexp_eq _ hln))
    have ht_nn := Real.rpow_nonneg ht.le α
    have hrpow := Real.add_rpow_le_rpow_add (a := l₁ / t ^ α)
      (b := ((k + 1 : ℕ) : ℝ) * l₂ / t ^ α) (div_nonneg hl₁.le ht_nn)
      (div_nonneg (mul_nonneg (Nat.cast_nonneg (k + 1)) hl₂.le) ht_nn) hp1
    rw [← add_div, mul_div_assoc, Real.mul_rpow (Nat.cast_nonneg _) (div_nonneg hl₂.le ht_nn)]
      at hrpow
    refine hbd.trans ?_; rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by dsimp only [b]; nlinarith)
  have hint_b : IntegrableOn (fun x : ℝ ↦ Real.exp (-b * x ^ p)) (Ioi 0) volume :=
    (integrable_exp_neg_mul_abs_rpow hp_pos hb).integrableOn.congr_fun
      (fun x hx ↦ by simp [abs_of_pos hx, neg_mul]) measurableSet_Ioi
  have hsum_range : ∀ N : ℕ, ∑ k ∈ Finset.range N, Real.exp (-b * ((k + 1 : ℕ) : ℝ) ^ p) ≤
      t ^ α * Real.Gamma (2 - α) / (l₂ * Λ ^ (1 - α)) := fun N ↦ by
    have hcont_b : Continuous fun x : ℝ ↦ Real.exp (-b * x ^ p) :=
      Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hp_pos.le))
    have hsum1 : ∑ k ∈ Finset.range N, Real.exp (-b * ((k + 1 : ℕ) : ℝ) ^ p) ≤
        ∫ x in (0 : ℝ)..(N : ℝ), Real.exp (-b * x ^ p) := by
      have hsub := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
        (a := fun k : ℕ ↦ (k : ℝ)) (f := fun x : ℝ ↦ Real.exp (-b * x ^ p)) (n := N)
        fun k _ ↦ hcont_b.intervalIntegrable (k : ℝ) ((k + 1 : ℕ) : ℝ)
      rw [Nat.cast_zero] at hsub; rw [← hsub]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hconst : Real.exp (-b * ((k + 1 : ℕ) : ℝ) ^ p) =
          ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.exp (-b * ((k + 1 : ℕ) : ℝ) ^ p) := by
        rw [intervalIntegral.integral_const,
          show ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 by push_cast; ring, smul_eq_mul, one_mul]
      rw [hconst]
      refine intervalIntegral.integral_mono_on (by push_cast; linarith) intervalIntegrable_const
        (hcont_b.intervalIntegrable _ _) fun x hx ↦ Real.exp_le_exp.mpr ?_
      have hpow := Real.rpow_le_rpow ((Nat.cast_nonneg k).trans hx.1) hx.2 hp_pos.le
      nlinarith
    have hsum2 : (∫ x in (0 : ℝ)..(N : ℝ), Real.exp (-b * x ^ p)) ≤
        ∫ x in Ioi (0 : ℝ), Real.exp (-b * x ^ p) := by
      rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
      exact setIntegral_mono_set hint_b (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        Ioc_subset_Ioi_self.eventuallySubset
    have heval : ∫ x in Ioi (0 : ℝ), Real.exp (-b * x ^ p) =
        t ^ α * Real.Gamma (2 - α) / (l₂ * Λ ^ (1 - α)) := by
      rw [integral_exp_neg_mul_rpow hp_pos hb]
      have hp1_eq : 1 / p = 1 - α := by dsimp only [p]; rw [one_div_one_div]
      have hdiv_nn := div_nonneg hl₂.le (Real.rpow_nonneg ht.le α)
      have hb_pow : b ^ (-1 / p) = Λ ^ (-(1 - α)) * (t ^ α / l₂) := by
        dsimp only [b]
        rw [show -1 / p = -(1 - α) by rw [← hp1_eq]; ring,
          Real.mul_rpow hΛ.le (Real.rpow_nonneg hdiv_nn _), ← Real.rpow_mul hdiv_nn,
          show p * -(1 - α) = -1 by dsimp only [p]; field_simp [h1α.ne'],
          Real.rpow_neg_one, inv_div]
      rw [hb_pow, show 1 / p + 1 = 2 - α by linarith, Real.rpow_neg hΛ.le]
      field_simp [hl₂.ne', (Real.rpow_pos_of_pos hΛ (1 - α)).ne']
    exact hsum1.trans (hsum2.trans_eq heval)
  have hs_exp := summable_of_sum_range_le (fun _ ↦ (Real.exp_pos _).le) hsum_range
  have htsum_tail := Real.tsum_le_of_sum_range_le (fun _ ↦ (Real.exp_pos _).le) hsum_range
  let ssd : ℕ → ℝ → ℝ := fun n τ ↦ stableSubDensity (2 * α) (l₁ + n * l₂) τ
  let I : ℕ → ℝ := fun n ↦ ∫ τ in Ioc (0 : ℝ) t, ssd n τ
  have hssd_nn : ∀ n τ, 0 ≤ ssd n τ := fun _ _ ↦ stableSubDensity_nonneg _ _ _
  have hs_I_succ : Summable fun k : ℕ ↦ I (k + 1) :=
    (hs_exp.mul_left E).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ hssd_nn _ _)
      fun k ↦ by simpa [I, ssd, Nat.cast_add, Nat.cast_one] using hIn k
  have hs_I : Summable I := (summable_nat_add_iff 1).mp hs_I_succ
  obtain ⟨u, hu_sum, hu_bd⟩ := stretchedExpGeomKernel_unif_bound hα₀ hα₁ hl₁ hl₂ hσ
  obtain ⟨u1, hu1_sum, hu1_bd⟩ :=
    stretchedExpGeomKernel_unif_bound hα₀ hα₁ hl₁ hl₂ (σ := 1) (by norm_num)
  have hle_enn : ∫⁻ τ in Ioc (0 : ℝ) t, ‖stretchedExpGeomKernel α l₁ l₂ σ τ‖ₑ ≤
      ∑' n : ℕ, ∫⁻ τ in Ioc (0 : ℝ) t, ‖ssd n τ‖ₑ := by
    rw [← lintegral_tsum fun n ↦ (continuous_stableSubDensity _ _).measurable.eNorm.aemeasurable]
    refine lintegral_mono fun τ ↦ ?_
    have hsumm := hu_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hu_bd n τ)
    have hsumm1 : Summable fun n : ℕ ↦ ssd n τ := hu1_sum.of_nonneg_of_le (fun _ ↦ hssd_nn _ _)
      fun n ↦ by simpa [ssd, Real.norm_of_nonneg (hssd_nn n τ)] using hu1_bd n τ
    have hpt_le : |stretchedExpGeomKernel α l₁ l₂ σ τ| ≤ ∑' n : ℕ, ssd n τ :=
      (norm_tsum_le_tsum_norm hsumm).trans (hsumm.tsum_le_tsum (fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hssd_nn n τ)]
        exact mul_le_of_le_one_left (hssd_nn n τ) (pow_le_one₀ (abs_nonneg _) hσ)) hsumm1)
    rw [Real.eNorm_eq_ofReal_abs]
    simp_rw [fun n ↦ Real.eNorm_eq_ofReal_abs (stableSubDensity (2 * α) (l₁ + n * l₂) τ),
      abs_of_nonneg (stableSubDensity_nonneg _ _ _),
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ stableSubDensity_nonneg _ _ _) hsumm1]
    exact ENNReal.ofReal_le_ofReal hpt_le
  have hofReal_lhs : ENNReal.ofReal (∫ τ in Ioc (0 : ℝ) t, |stretchedExpGeomKernel α l₁ l₂ σ τ|) =
      ∫⁻ τ in Ioc (0 : ℝ) t, ‖stretchedExpGeomKernel α l₁ l₂ σ τ‖ₑ := by
    rw [ofReal_integral_eq_lintegral_ofReal
      (integrableOn_stretchedExpGeomKernel_Ioc hα₀ hα₁ hl₁ hl₂ hσ).abs
      (ae_of_all _ fun _ ↦ abs_nonneg _)]
    exact lintegral_congr_ae (ae_of_all _ fun _ ↦ (Real.eNorm_eq_ofReal_abs _).symm)
  have hofReal_rhs : (∑' n : ℕ, ∫⁻ τ in Ioc (0 : ℝ) t, ‖ssd n τ‖ₑ) =
      ENNReal.ofReal (∑' n : ℕ, I n) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ hssd_nn _ _) hs_I]
    refine tsum_congr fun n ↦ ?_
    rw [ofReal_integral_eq_lintegral_ofReal ((integrableOn_stableSubDensity (2 * α)
      (l₁ + n * l₂)).mono_set Ioc_subset_Ioi_self) (ae_of_all _ fun _ ↦ hssd_nn _ _)]
    exact lintegral_congr_ae (ae_of_all _ fun τ ↦ by
      simp [ssd, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hssd_nn n τ)])
  have hsum_I : ∫ τ in Ioc (0 : ℝ) t, |stretchedExpGeomKernel α l₁ l₂ σ τ| ≤ ∑' n : ℕ, I n :=
    (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ ↦
      integral_nonneg fun _ ↦ hssd_nn _ _)).mp (hofReal_lhs ▸ hofReal_rhs ▸ hle_enn)
  calc ∫ τ in Ioc (0 : ℝ) t, |stretchedExpGeomKernel α l₁ l₂ σ τ|
      ≤ I 0 + ∑' k : ℕ, I (k + 1) := hsum_I.trans_eq hs_I.tsum_eq_zero_add
    _ ≤ E + ∑' k : ℕ, E * Real.exp (-b * ((k + 1 : ℕ) : ℝ) ^ p) :=
        add_le_add (by simpa [I, ssd] using hI0) (hs_I_succ.tsum_le_tsum
          (fun k ↦ by simpa [I, ssd, Nat.cast_add, Nat.cast_one] using hIn k)
          (hs_exp.mul_left E))
    _ = (1 + ∑' k : ℕ, Real.exp (-b * ((k + 1 : ℕ) : ℝ) ^ p)) * E := by rw [tsum_mul_left]; ring
    _ ≤ (1 + t ^ α * Real.Gamma (2 - α) / (l₂ * Λ ^ (1 - α))) * E :=
        mul_le_mul_of_nonneg_right (add_le_add le_rfl htsum_tail) (Real.exp_pos _).le

end ProbabilityTheory
