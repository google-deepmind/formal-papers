module

public import PaperLib.Analysis.ParabolicCauchyRegularity.WeightedSobolev
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Short-Range Singular Kernel Convolution Interpolation and Japanese Bracket Integrability

In Lean with standard axioms, reusable integrability and $L^1 \cap L^\infty \to L^\infty$
interpolation estimates for short-range singular convolution kernels $K$ satisfying
$\|K(z)\| \le C_K \|z\|^{-(\alpha + 1)}$ ($z \ne 0$) with $0 < \alpha$ and $\alpha + 1 < d$:

1. **Japanese bracket integrability**: for any finite-dimensional real normed space $E$ with
   additive Haar measure $\mu$ and $\dim_{\mathbb{R}} E < s$, the negative power
   $x \mapsto \langle x \rangle^{-s}$ is $\mu$-integrable.
2. **Short-range ball estimate**: for $R \ge 0$,
   $\|\int_{B(x, R)} h(y) \cdot K(x - y)\,d\mu(y)\| \le
   C_K \frac{d\,\mu(B(0, 1))}{d - \alpha - 1} M_\infty R^{d - \alpha - 1}$.
3. **Long-range exterior estimate**: for $R > 0$,
   $\|\int_{B(x, R)^c} h(y) \cdot K(x - y)\,d\mu(y)\| \le C_K R^{-(\alpha + 1)} \int |h|\,d\mu$.
4. **Whole-space integrability and $L^1 \cap L^\infty$ interpolation**: integrability of
   $y \mapsto h(y) \cdot K(x - y)$ and scale-invariant interpolation bounds in general dimension
   $d$ and dimension $d = 3$ ($0 < \alpha < 2$), including the scalar-kernel variant.
5. **General-space smooth potential kernel and $\mathbb{R}^3$ witnesses**: gradient kernel
   $K_{\mathrm{sm},\alpha}(z) = -\alpha \langle z \rangle^{-(\alpha + 2)} z$ on an arbitrary real
   normed/inner product space $E$, singular kernel $\|z\|^{-(\alpha + 1)}$ at $\alpha = 3/2$
   against the unit-ball indicator, and local non-integrability at the origin for $\alpha \ge 2$.

## Main declarations

* `KineticTransport.integrable_japaneseBracket_neg_rpow`
* `KineticTransport.integrableOn_ball_smul_kernel_sub_of_norm_le`,
  `KineticTransport.norm_setIntegral_ball_sub_le_of_norm_le`
* `KineticTransport.integrableOn_compl_ball_smul_kernel_sub_of_norm_le`,
  `KineticTransport.norm_setIntegral_compl_ball_sub_le_of_norm_le`
* `KineticTransport.integrable_smul_kernel_sub_of_norm_le`
* `KineticTransport.norm_integral_smul_kernel_sub_le`,
  `KineticTransport.norm_integral_smul_kernel_sub_three_le`,
  `KineticTransport.norm_integral_mul_kernel_sub_three_le`
* `KineticTransport.smoothPotentialGradKernel`,
  `KineticTransport.smoothPotentialGradKernel_apply`,
  `KineticTransport.smoothPotentialGradKernel_def`,
  `KineticTransport.hasGradientAt_japaneseBracket_neg_rpow`,
  `KineticTransport.measurable_smoothPotentialGradKernel`,
  `KineticTransport.norm_smoothPotentialGradKernel_le`,
  `KineticTransport.norm_integral_smoothPotentialGradKernel_three_witness`,
  `KineticTransport.norm_integral_japaneseBracket_smoothPotential_witness`,
  `KineticTransport.norm_integral_singular_kernel_three_witness`,
  `KineticTransport.not_integrableOn_ball_norm_neg_rpow_of_two_le`,
  `KineticTransport.not_integrable_singular_kernel_mul_indicator_of_two_le`

## References

* Younghun Hong, Stephen Pankavich, *The non-relativistic limit of scattering states for the
  Vlasov equation with short-range interaction potentials*, arXiv:2509.08072 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace KineticTransport

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

/-! ### 1. Japanese Bracket Negative-Power Integrability -/

section JapaneseBracketIntegrability

/-- For any finite-dimensional real normed space `E` equipped with an additive Haar measure `μ`,
the negative power $x \mapsto \langle x \rangle^{-s} = (1 + \|x\|^2)^{-s/2}$ is `μ`-integrable
whenever $\mathrm{dim}_{\mathbb{R}} E < s$. -/
theorem integrable_japaneseBracket_neg_rpow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < s) :
    Integrable (fun x : E ↦ TauCeti.PDE.japaneseBracket x ^ (-s)) μ := by
  have heq : (fun x : E ↦ TauCeti.PDE.japaneseBracket x ^ (-s)) =
      fun x : E ↦ ((1 : ℝ) + ‖x‖ ^ 2) ^ (-s / 2) := by
    ext x
    rw [TauCeti.PDE.japaneseBracket_apply, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  rw [heq]
  exact integrable_rpow_neg_one_add_norm_sq hs

end JapaneseBracketIntegrability

/-! ### 2. Ball and Exterior Set-Integral Estimates -/

section BallAndExteriorEstimates

private lemma norm_smul_kernel_sub_le_of_ne
    {E : Type*} [NormedAddCommGroup E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α C_K M_inf : ℝ} (hC : 0 ≤ C_K) {K : E → F}
    (hK_bound : ∀ z ≠ 0, ‖K z‖ ≤ C_K * ‖z‖ ^ (-(α + 1)))
    {h : E → ℝ} (hh_bound : ∀ y, |h y| ≤ M_inf) {x y : E} (hyx : y ≠ x) :
    ‖h y • K (x - y)‖ ≤ C_K * M_inf * ‖x - y‖ ^ (-(α + 1)) := by
  have hxy : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyx)
  calc ‖h y • K (x - y)‖
      = |h y| * ‖K (x - y)‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |h y| * (C_K * ‖x - y‖ ^ (-(α + 1))) :=
        mul_le_mul_of_nonneg_left (hK_bound _ hxy) (abs_nonneg _)
    _ = C_K * (|h y| * ‖x - y‖ ^ (-(α + 1))) := by ring
    _ ≤ C_K * (M_inf * ‖x - y‖ ^ (-(α + 1))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hh_bound y) (Real.rpow_nonneg (norm_nonneg _) _)) hC
    _ = C_K * M_inf * ‖x - y‖ ^ (-(α + 1)) := by ring

private lemma norm_smul_kernel_sub_le_of_notMem_ball
    {E : Type*} [NormedAddCommGroup E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α C_K R : ℝ} (hα : 0 < α) (hC : 0 ≤ C_K) (hR : 0 < R) {K : E → F}
    (hK_bound : ∀ z ≠ 0, ‖K z‖ ≤ C_K * ‖z‖ ^ (-(α + 1))) (h : E → ℝ)
    {x y : E} (hy : y ∈ (Metric.ball x R)ᶜ) :
    ‖h y • K (x - y)‖ ≤ C_K * R ^ (-(α + 1)) * |h y| := by
  have hR_le : R ≤ ‖x - y‖ := by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
  have hxy_ne : x - y ≠ 0 := norm_pos_iff.mp (hR.trans_le hR_le)
  calc ‖h y • K (x - y)‖
      = |h y| * ‖K (x - y)‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |h y| * (C_K * ‖x - y‖ ^ (-(α + 1))) :=
        mul_le_mul_of_nonneg_left (hK_bound _ hxy_ne) (abs_nonneg _)
    _ ≤ |h y| * (C_K * R ^ (-(α + 1))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hR hR_le (by linarith)) hC)
          (abs_nonneg _)
    _ = C_K * R ^ (-(α + 1)) * |h y| := by ring

private lemma integrableOn_ball_smul_kernel_sub_aux
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {α C_K M_inf : ℝ} (hα : 0 < α) (hαd : α + 1 < (Module.finrank ℝ E : ℝ)) (hC : 0 ≤ C_K)
    {K : E → F} (hK_meas : Measurable K)
    (hK_bound : ∀ z ≠ 0, ‖K z‖ ≤ C_K * ‖z‖ ^ (-(α + 1)))
    {h : E → ℝ} (hh_aesm : AEStronglyMeasurable h μ)
    (hh_bound : ∀ y, |h y| ≤ M_inf) (x : E) (R : ℝ) :
    IntegrableOn (fun y ↦ h y • K (x - y)) (Metric.ball x R) μ := by
  have h_nontriv : Nontrivial E :=
    Module.nontrivial_of_finrank_pos
      (by exact_mod_cast (by linarith : (0 : ℝ) < Module.finrank ℝ E))
  have h_rpow : IntegrableOn (fun y : E ↦ ‖x - y‖ ^ (-(α + 1))) (Metric.ball x R) μ :=
    TauCeti.integrableOn_norm_sub_rpow_ball (by linarith) x
  have h_dom : IntegrableOn (fun y : E ↦ C_K * M_inf * ‖x - y‖ ^ (-(α + 1)))
      (Metric.ball x R) μ :=
    h_rpow.const_mul (C_K * M_inf)
  have h_aesm : AEStronglyMeasurable (fun y ↦ h y • K (x - y)) (μ.restrict (Metric.ball x R)) :=
    (hh_aesm.smul
      (hK_meas.comp (measurable_const.sub measurable_id)).stronglyMeasurable.aestronglyMeasurable
      ).restrict
  have h_ae_ne : ∀ᵐ y ∂(μ.restrict (Metric.ball x R)), y ≠ x :=
    ae_restrict_of_ae (ae_iff.mpr (by simp))
  refine h_dom.mono' h_aesm (h_ae_ne.mono fun y hyx ↦ ?_)
  exact norm_smul_kernel_sub_le_of_ne hC hK_bound hh_bound hyx

private lemma norm_setIntegral_ball_sub_le_aux
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {α C_K M_inf R : ℝ} (hα : 0 < α) (hαd : α + 1 < (Module.finrank ℝ E : ℝ)) (hC : 0 ≤ C_K)
    {K : E → F} (hK_meas : Measurable K)
    (hK_bound : ∀ z ≠ 0, ‖K z‖ ≤ C_K * ‖z‖ ^ (-(α + 1)))
    {h : E → ℝ} (hh_aesm : AEStronglyMeasurable h μ)
    (hh_bound : ∀ y, |h y| ≤ M_inf) (x : E) (hR : 0 ≤ R) :
    ‖∫ y in Metric.ball x R, h y • K (x - y) ∂μ‖ ≤
      C_K * ((Module.finrank ℝ E : ℝ) * μ.real (Metric.ball 0 1) /
        ((Module.finrank ℝ E : ℝ) - α - 1)) * M_inf * R ^ ((Module.finrank ℝ E : ℝ) - α - 1) := by
  have h_nontriv : Nontrivial E :=
    Module.nontrivial_of_finrank_pos
      (by exact_mod_cast (by linarith : (0 : ℝ) < Module.finrank ℝ E))
  have h_int :=
    integrableOn_ball_smul_kernel_sub_aux hα hαd hC hK_meas hK_bound hh_aesm hh_bound x R
  have h_dom : IntegrableOn (fun y : E ↦ C_K * M_inf * ‖x - y‖ ^ (-(α + 1)))
      (Metric.ball x R) μ :=
    (TauCeti.integrableOn_norm_sub_rpow_ball (by linarith) x).const_mul (C_K * M_inf)
  have h_ae_ne : ∀ᵐ y ∂(μ.restrict (Metric.ball x R)), y ≠ x :=
    ae_restrict_of_ae (ae_iff.mpr (by simp))
  have h_ae : ∀ᵐ y ∂(μ.restrict (Metric.ball x R)),
      ‖h y • K (x - y)‖ ≤ C_K * M_inf * ‖x - y‖ ^ (-(α + 1)) :=
    h_ae_ne.mono fun y hyx ↦ norm_smul_kernel_sub_le_of_ne hC hK_bound hh_bound hyx
  calc ‖∫ y in Metric.ball x R, h y • K (x - y) ∂μ‖
      ≤ ∫ y in Metric.ball x R, ‖h y • K (x - y)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in Metric.ball x R, C_K * M_inf * ‖x - y‖ ^ (-(α + 1)) ∂μ :=
        integral_mono_ae h_int.norm h_dom h_ae
    _ = C_K * M_inf * ∫ y in Metric.ball x R, ‖x - y‖ ^ (-(α + 1)) ∂μ :=
        integral_const_mul _ _
    _ = C_K * ((Module.finrank ℝ E : ℝ) * μ.real (Metric.ball 0 1) /
          ((Module.finrank ℝ E : ℝ) - α - 1)) * M_inf *
          R ^ ((Module.finrank ℝ E : ℝ) - α - 1) := by
        rw [TauCeti.integral_norm_sub_rpow_ball (by linarith) hR x,
          show (Module.finrank ℝ E : ℝ) + -(α + 1) = (Module.finrank ℝ E : ℝ) - α - 1 by ring]
        have hne : (Module.finrank ℝ E : ℝ) - α - 1 ≠ 0 := by linarith
        field_simp [hne]

/-- Local `IntegrableOn` on `Metric.ball x R` for `y ↦ h y • K (x - y)` when `h` is measurable and
bounded and `K` satisfies a short-range singular bound `‖K z‖ ≤ C_K * ‖z‖ ^ (-(α + 1))` with
`0 < α` and `α + 1 < Module.finrank ℝ E`. -/
theorem integrableOn_ball_smul_kernel_sub_of_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {α C_K M_inf : ℝ} (hα : 0 < α) (hαd : α + 1 < (Module.finrank ℝ E : ℝ)) (hC : 0 ≤ C_K)
    {K : E → F} (hK_meas : Measurable K)
    (hK_bound : ∀ z ≠ 0, ‖K z‖ ≤ C_K * ‖z‖ ^ (-(α + 1)))
    {h : E → ℝ} (hh_meas : Measurable h)
    (hh_bound : ∀ y, |h y| ≤ M_inf) (x : E) (R : ℝ) :
    IntegrableOn (fun y ↦ h y • K (x - y)) (Metric.ball x R) μ :=
  integrableOn_ball_smul_kernel_sub_aux hα hαd hC hK_meas hK_bound
    hh_meas.stronglyMeasurable.aestronglyMeasurable hh_bound x R

/-- Short-range ball integral bound: for `0 < α`, `α + 1 < d`, `C_K ≥ 0`, `K : E → F` measurable
with `‖K z‖ ≤ C_K * ‖z‖ ^ (-(α + 1))` (`z ≠ 0`), `h : E → ℝ` measurable with `|h y| ≤ M_inf`,
and `R ≥ 0`, the integral over `Metric.ball x R` is bounded by
`C_K * (d * μ.real (Metric.ball 0 1) / (d - α - 1)) * M_inf * R ^ (d - α - 1)`. -/
theorem norm_setIntegral_ball_sub_le_of_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {α C_K M_inf : ℝ} (hα : 0 < α) (hαd : α + 1 < (Module.finrank ℝ E : ℝ)) (hC : 0 ≤ C_K)
    {K : E → F} (hK_meas : Measurable K)
    (hK_bound : ∀ z ≠ 0, ‖K z‖ ≤ C_K * ‖z‖ ^ (-(α + 1)))
    {h : E → ℝ} (hh_meas : Measurable h)
    (hh_bound : ∀ y, |h y| ≤ M_inf) (x : E) {R : ℝ} (hR : 0 ≤ R) :
    ‖∫ y in Metric.ball x R, h y • K (x - y) ∂μ‖ ≤
      C_K * ((Module.finrank ℝ E : ℝ) * μ.real (Metric.ball 0 1) /
        ((Module.finrank ℝ E : ℝ) - α - 1)) * M_inf * R ^ ((Module.finrank ℝ E : ℝ) - α - 1) :=
  norm_setIntegral_ball_sub_le_aux hα hαd hC hK_meas hK_bound
    hh_meas.stronglyMeasurable.aestronglyMeasurable hh_bound x hR

/-- Exterior `IntegrableOn` on `(Metric.ball x R)ᶜ` for `y ↦ h y • K (x - y)` when `R > 0`,
`h` is `μ`-integrable, and `K` satisfies `‖K z‖ ≤ C_K * ‖z‖ ^ (-(α + 1))` (`z ≠ 0`) with
`0 < α`. -/
theorem integrableOn_compl_ball_smul_kernel_sub_of_norm_le
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ : Measure E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {α C_K : ℝ} (hα : 0 < α) (hC : 0 ≤ C_K)
    {K : E → F} (hK_meas : Measurable K)
    (hK_bound : ∀ z ≠ 0, ‖K z‖ ≤ C_K * ‖z‖ ^ (-(α + 1)))
    {h : E → ℝ} (hh_int : Integrable h μ) (x : E) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun y ↦ h y • K (x - y)) (Metric.ball x R)ᶜ μ := by
  have h_dom : IntegrableOn (fun y : E ↦ C_K * R ^ (-(α + 1)) * |h y|) (Metric.ball x R)ᶜ μ :=
    (hh_int.norm.const_mul (C_K * R ^ (-(α + 1)))).integrableOn
  have h_aesm : AEStronglyMeasurable (fun y ↦ h y • K (x - y)) (μ.restrict (Metric.ball x R)ᶜ) :=
    (hh_int.aestronglyMeasurable.smul
      (hK_meas.comp (measurable_const.sub measurable_id)).stronglyMeasurable.aestronglyMeasurable
      ).restrict
  refine h_dom.mono' h_aesm (ae_restrict_of_forall_mem measurableSet_ball.compl fun y hy ↦ ?_)
  exact norm_smul_kernel_sub_le_of_notMem_ball hα hC hR hK_bound h hy

/-- Long-range exterior ball integral bound: for `R > 0`, `0 < α`, `C_K ≥ 0`, `K : E → F` measurable
with `‖K z‖ ≤ C_K * ‖z‖ ^ (-(α + 1))` (`z ≠ 0`), and `h : E → ℝ` integrable, the integral over
`(Metric.ball x R)ᶜ` is bounded by `C_K * R ^ (-(α + 1)) * ∫ y, |h y| ∂μ`. -/
theorem norm_setIntegral_compl_ball_sub_le_of_norm_le
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ : Measure E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {α C_K : ℝ} (hα : 0 < α) (hC : 0 ≤ C_K)
    {K : E → F} (hK_meas : Measurable K)
    (hK_bound : ∀ z ≠ 0, ‖K z‖ ≤ C_K * ‖z‖ ^ (-(α + 1)))
    {h : E → ℝ} (hh_int : Integrable h μ) (x : E) {R : ℝ} (hR : 0 < R) :
    ‖∫ y in (Metric.ball x R)ᶜ, h y • K (x - y) ∂μ‖ ≤
      C_K * R ^ (-(α + 1)) * ∫ y, |h y| ∂μ := by
  have h_int :=
    integrableOn_compl_ball_smul_kernel_sub_of_norm_le hα hC hK_meas hK_bound hh_int x hR
  have h_dom : IntegrableOn (fun y : E ↦ C_K * R ^ (-(α + 1)) * |h y|) (Metric.ball x R)ᶜ μ :=
    (hh_int.norm.const_mul (C_K * R ^ (-(α + 1)))).integrableOn
  calc ‖∫ y in (Metric.ball x R)ᶜ, h y • K (x - y) ∂μ‖
      ≤ ∫ y in (Metric.ball x R)ᶜ, ‖h y • K (x - y)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in (Metric.ball x R)ᶜ, C_K * R ^ (-(α + 1)) * |h y| ∂μ :=
        setIntegral_mono_on h_int.norm h_dom measurableSet_ball.compl fun _ hy ↦
          norm_smul_kernel_sub_le_of_notMem_ball hα hC hR hK_bound h hy
    _ = C_K * R ^ (-(α + 1)) * ∫ y in (Metric.ball x R)ᶜ, |h y| ∂μ :=
        integral_const_mul _ _
    _ ≤ C_K * R ^ (-(α + 1)) * ∫ y, |h y| ∂μ :=
        mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hh_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _))
          (by positivity)

end BallAndExteriorEstimates

/-! ### 3. Whole-Space Integrability and Convolution Interpolation -/

section ConvolutionInterpolation

/-- Whole-space `Integrable (fun y ↦ h y • K (x - y)) μ` for bounded $h \in L^1(\mu)$ and a
measurable short-range singular kernel $K$ satisfying `‖K z‖ ≤ C_K * ‖z‖ ^ (-(α + 1))` (`z ≠ 0`)
with `0 < α` and `α + 1 < Module.finrank ℝ E`. -/
theorem integrable_smul_kernel_sub_of_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {α C_K M_inf : ℝ} (hα : 0 < α) (hαd : α + 1 < (Module.finrank ℝ E : ℝ)) (hC : 0 ≤ C_K)
    {K : E → F} (hK_meas : Measurable K)
    (hK_bound : ∀ z ≠ 0, ‖K z‖ ≤ C_K * ‖z‖ ^ (-(α + 1)))
    {h : E → ℝ} (hh_int : Integrable h μ) (hh_bound : ∀ y, |h y| ≤ M_inf) (x : E) :
    Integrable (fun y ↦ h y • K (x - y)) μ := by
  have h_ball : IntegrableOn (fun y ↦ h y • K (x - y)) (Metric.ball x 1) μ :=
    integrableOn_ball_smul_kernel_sub_aux hα hαd hC hK_meas hK_bound
      hh_int.aestronglyMeasurable hh_bound x 1
  have h_compl : IntegrableOn (fun y ↦ h y • K (x - y)) (Metric.ball x 1)ᶜ μ :=
    integrableOn_compl_ball_smul_kernel_sub_of_norm_le hα hC hK_meas hK_bound hh_int x zero_lt_one
  rw [← integrableOn_univ, ← union_compl_self (Metric.ball x 1)]
  exact h_ball.union h_compl

/-- General-dimension short-range singular kernel convolution interpolation inequality in
$L^1(\mu) \cap L^\infty(\mu)$ for `0 < α` and `α + 1 < d = Module.finrank ℝ E`. -/
theorem norm_integral_smul_kernel_sub_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {α C_K M_inf : ℝ} (hα : 0 < α) (hαd : α + 1 < (Module.finrank ℝ E : ℝ)) (hC : 0 ≤ C_K)
    {K : E → F} (hK_meas : Measurable K)
    (hK_bound : ∀ z ≠ 0, ‖K z‖ ≤ C_K * ‖z‖ ^ (-(α + 1)))
    {h : E → ℝ} (hh_int : Integrable h μ) (hh_bound : ∀ y, |h y| ≤ M_inf) (x : E) :
    ‖∫ y, h y • K (x - y) ∂μ‖ ≤
      (2 * C_K * max ((Module.finrank ℝ E : ℝ) * μ.real (Metric.ball 0 1) /
        ((Module.finrank ℝ E : ℝ) - α - 1)) 1) *
        (∫ y, |h y| ∂μ) ^ (((Module.finrank ℝ E : ℝ) - α - 1) / (Module.finrank ℝ E : ℝ)) *
        M_inf ^ ((α + 1) / (Module.finrank ℝ E : ℝ)) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < d := by linarith
  set I₁ : ℝ := ∫ y, |h y| ∂μ
  have hI_nonneg : 0 ≤ I₁ := integral_nonneg fun _ ↦ abs_nonneg _
  rcases lt_or_eq_of_le hI_nonneg with hI_pos | hI_zero
  · have hM_nonneg : 0 ≤ M_inf := (abs_nonneg (h 0)).trans (hh_bound 0)
    rcases lt_or_eq_of_le hM_nonneg with hM_pos | rfl
    · set R : ℝ := (I₁ / M_inf) ^ (1 / d)
      have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hI_pos hM_pos) _
      have h_full_int :=
        integrable_smul_kernel_sub_of_norm_le hα hαd hC hK_meas hK_bound hh_int hh_bound x
      have h_split : ∫ y, h y • K (x - y) ∂μ =
          (∫ y in Metric.ball x R, h y • K (x - y) ∂μ) +
            ∫ y in (Metric.ball x R)ᶜ, h y • K (x - y) ∂μ := by
        rw [← setIntegral_univ, ← union_compl_self (Metric.ball x R)]
        exact setIntegral_union disjoint_compl_right measurableSet_ball.compl
          h_full_int.integrableOn h_full_int.integrableOn
      have h_ball := norm_setIntegral_ball_sub_le_aux hα hαd hC hK_meas hK_bound
        hh_int.aestronglyMeasurable hh_bound x hR_pos.le
      have h_compl :=
        norm_setIntegral_compl_ball_sub_le_of_norm_le hα hC hK_meas hK_bound hh_int x hR_pos
      have h_pow1 : M_inf * R ^ (d - α - 1) = I₁ ^ ((d - α - 1) / d) * M_inf ^ ((α + 1) / d) := by
        dsimp only [R]
        rw [← Real.rpow_mul (div_pos hI_pos hM_pos).le, one_div_mul_eq_div,
          Real.div_rpow hI_pos.le hM_pos.le,
          show M_inf * (I₁ ^ ((d - α - 1) / d) / M_inf ^ ((d - α - 1) / d)) =
            I₁ ^ ((d - α - 1) / d) * (M_inf / M_inf ^ ((d - α - 1) / d)) by ring]
        congr 1
        conv_lhs => lhs; rw [← Real.rpow_one M_inf]
        rw [← Real.rpow_sub hM_pos]
        congr 1
        field_simp [hd_pos.ne']
        ring
      have h_pow2 : R ^ (-(α + 1)) * I₁ = I₁ ^ ((d - α - 1) / d) * M_inf ^ ((α + 1) / d) := by
        dsimp only [R]
        rw [← Real.rpow_mul (div_pos hI_pos hM_pos).le, mul_neg, one_div_mul_eq_div,
          Real.rpow_neg (div_pos hI_pos hM_pos).le, Real.div_rpow hI_pos.le hM_pos.le, inv_div,
          show M_inf ^ ((α + 1) / d) / I₁ ^ ((α + 1) / d) * I₁ =
            (I₁ / I₁ ^ ((α + 1) / d)) * M_inf ^ ((α + 1) / d) by ring]
        congr 1
        conv_lhs => lhs; rw [← Real.rpow_one I₁]
        rw [← Real.rpow_sub hI_pos]
        congr 1
        field_simp [hd_pos.ne']
        ring
      set A₀ : ℝ := d * μ.real (Metric.ball 0 1) / (d - α - 1)
      set P : ℝ := I₁ ^ ((d - α - 1) / d) * M_inf ^ ((α + 1) / d)
      calc ‖∫ y, h y • K (x - y) ∂μ‖
          ≤ ‖∫ y in Metric.ball x R, h y • K (x - y) ∂μ‖ +
              ‖∫ y in (Metric.ball x R)ᶜ, h y • K (x - y) ∂μ‖ := by
            rw [h_split]; exact norm_add_le _ _
        _ ≤ C_K * A₀ * M_inf * R ^ (d - α - 1) + C_K * R ^ (-(α + 1)) * I₁ :=
            add_le_add h_ball h_compl
        _ = C_K * A₀ * (M_inf * R ^ (d - α - 1)) + C_K * (R ^ (-(α + 1)) * I₁) := by ring
        _ = C_K * (A₀ + 1) * P := by rw [h_pow1, h_pow2]; ring
        _ ≤ (2 * C_K * max A₀ 1) * P := by
            have hmax : A₀ + 1 ≤ 2 * max A₀ 1 := by
              linarith [le_max_left A₀ 1, le_max_right A₀ 1]
            rw [show 2 * C_K * max A₀ 1 = C_K * (2 * max A₀ 1) by ring]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax hC) (by positivity)
        _ = (2 * C_K * max A₀ 1) * I₁ ^ ((d - α - 1) / d) * M_inf ^ ((α + 1) / d) := by
            dsimp only [P]; ring
    · have h_zero : ∀ y, h y = 0 := fun y ↦ abs_nonpos_iff.mp (hh_bound y)
      have h_int_zero : ∫ y, h y • K (x - y) ∂μ = 0 := by simp [h_zero]
      have hexp_ne : (α + 1) / d ≠ 0 := div_ne_zero (by linarith) hd_pos.ne'
      rw [h_int_zero, norm_zero, Real.zero_rpow hexp_ne, mul_zero]
  · have h_ae : (fun y ↦ |h y|) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hh_int.abs).mp hI_zero.symm
    have h_int_zero : ∫ y, h y • K (x - y) ∂μ = 0 :=
      integral_eq_zero_of_ae (h_ae.mono fun y hy ↦ by simp [abs_eq_zero.mp hy])
    have hexp_ne : (d - α - 1) / d ≠ 0 := div_ne_zero (by linarith) hd_pos.ne'
    rw [h_int_zero, norm_zero, ← hI_zero, Real.zero_rpow hexp_ne, mul_zero, zero_mul]

/-- Three-dimensional short-range singular kernel convolution interpolation inequality in
$L^1(\mathbb{R}^3) \cap L^\infty(\mathbb{R}^3)$ for $0 < \alpha < 2$. -/
theorem norm_integral_smul_kernel_sub_three_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {α C_K M_inf : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hC : 0 ≤ C_K)
    {K : EuclideanSpace ℝ (Fin 3) → F} (hK_meas : Measurable K)
    (hK_bound : ∀ z ≠ 0, ‖K z‖ ≤ C_K * ‖z‖ ^ (-(α + 1)))
    {h : EuclideanSpace ℝ (Fin 3) → ℝ} (hh_int : Integrable h) (hh_bound : ∀ y, |h y| ≤ M_inf)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ‖∫ y : EuclideanSpace ℝ (Fin 3), h y • K (x - y)‖ ≤
      (2 * C_K *
        max (3 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) / (2 - α)) 1) *
        (∫ y, |h y|) ^ ((2 - α) / 3) * M_inf ^ ((α + 1) / 3) := by
  have hαd : α + 1 < (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
    linarith
  have hgen := norm_integral_smul_kernel_sub_le hα0 hαd hC hK_meas hK_bound hh_int hh_bound x
  rw [finrank_euclideanSpace_fin, Nat.cast_ofNat,
    show (3 : ℝ) - α - 1 = 2 - α by ring] at hgen
  exact hgen

/-- Scalar-kernel variant of the 3D short-range singular kernel convolution interpolation
inequality in $L^1(\mathbb{R}^3) \cap L^\infty(\mathbb{R}^3)$ for $0 < \alpha < 2$. -/
theorem norm_integral_mul_kernel_sub_three_le
    {α C_K M_inf : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hC : 0 ≤ C_K)
    {K : EuclideanSpace ℝ (Fin 3) → ℝ} (hK_meas : Measurable K)
    (hK_bound : ∀ z ≠ 0, ‖K z‖ ≤ C_K * ‖z‖ ^ (-(α + 1)))
    {h : EuclideanSpace ℝ (Fin 3) → ℝ} (hh_int : Integrable h) (hh_bound : ∀ y, |h y| ≤ M_inf)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ‖∫ y : EuclideanSpace ℝ (Fin 3), K (x - y) * h y‖ ≤
      (2 * C_K *
        max (3 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) / (2 - α)) 1) *
        (∫ y, |h y|) ^ ((2 - α) / 3) * M_inf ^ ((α + 1) / 3) := by
  simp_rw [mul_comm (K _), ← smul_eq_mul]
  exact norm_integral_smul_kernel_sub_three_le hα0 hα2 hC hK_meas hK_bound hh_int hh_bound x

end ConvolutionInterpolation

/-! ### 4. Smooth Potential Gradient Kernel and $\mathbb{R}^3$ Witnesses -/

section Witnesses

/-- Gradient kernel $K_{\mathrm{sm},\alpha}(z) = -\alpha (1 + \|z\|^2)^{-\alpha/2 - 1} z$ of the
smooth potential $w_\alpha(z) = (1 + \|z\|^2)^{-\alpha/2}$ on an arbitrary real normed space `E`. -/
def smoothPotentialGradKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (z : E) : E :=
  (-α * (1 + ‖z‖ ^ 2) ^ (-α / 2 - 1)) • z

/-- Pointwise evaluation formula for `smoothPotentialGradKernel`. -/
@[simp, grind =]
lemma smoothPotentialGradKernel_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (z : E) :
    smoothPotentialGradKernel α z = (-α * (1 + ‖z‖ ^ 2) ^ (-α / 2 - 1)) • z := rfl

/-- Functional definition of `smoothPotentialGradKernel`. -/
lemma smoothPotentialGradKernel_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) :
    smoothPotentialGradKernel (E := E) α =
      fun z : E ↦ (-α * (1 + ‖z‖ ^ 2) ^ (-α / 2 - 1)) • z := rfl

/-- Exact gradient identity confirming that `smoothPotentialGradKernel α` is the gradient of
$x \mapsto \langle x \rangle^{-\alpha} = (1 + \|x\|^2)^{-\alpha/2}$ on any real Hilbert space. -/
theorem hasGradientAt_japaneseBracket_neg_rpow
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (α : ℝ) (z : E) :
    HasGradientAt (fun x : E ↦ TauCeti.PDE.japaneseBracket x ^ (-α))
      (smoothPotentialGradKernel α z) z := by
  have heq : (fun x : E ↦ TauCeti.PDE.japaneseBracket x ^ (-α)) =
      (fun t : ℝ ↦ t ^ (-α / 2)) ∘
        (fun x : E ↦ 2 / 2 * ‖x‖ ^ 2 + 1) := by
    ext x
    simp only [Function.comp_apply, TauCeti.PDE.japaneseBracket_apply, Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul (by positivity)]
    congr 1 <;> ring
  rw [heq]
  have hF : HasDerivAt (fun t : ℝ ↦ t ^ (-α / 2))
      ((-α / 2) * (2 / 2 * ‖z‖ ^ 2 + 1) ^ (-α / 2 - 1)) (2 / 2 * ‖z‖ ^ 2 + 1) :=
    Real.hasDerivAt_rpow_const (Or.inl (by positivity))
  have hcomp := hF.comp_hasGradientAt
    (g := fun y : E ↦ 2 / 2 * ‖y‖ ^ 2 + 1)
    (TauCeti.hasGradientAt_mul_norm_sq_add 2 1 z)
  convert hcomp using 1
  rw [smoothPotentialGradKernel_apply, smul_smul,
    show (2 : ℝ) / 2 * ‖z‖ ^ 2 + 1 = 1 + ‖z‖ ^ 2 by ring]
  congr 1
  ring

/-- Borelian measurability of `smoothPotentialGradKernel α` on any Borel real normed space. -/
theorem measurable_smoothPotentialGradKernel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (α : ℝ) :
    Measurable (smoothPotentialGradKernel (E := E) α) := by
  rw [smoothPotentialGradKernel_def]
  have hcont : Continuous (fun z : E ↦ (-α * (1 + ‖z‖ ^ 2) ^ (-α / 2 - 1)) • z) :=
    (continuous_const.mul ((continuous_const.add (continuous_norm.pow 2)).rpow_const
      fun z ↦ Or.inl (by change (1 : ℝ) + ‖z‖ ^ 2 ≠ 0; positivity))).smul continuous_id
  exact hcont.measurable

/-- Short-range singular decay bound `‖smoothPotentialGradKernel α z‖ ≤ α * ‖z‖ ^ (-(α + 1))` for
`0 < α` and `z ≠ 0` on an arbitrary real normed space. -/
theorem norm_smoothPotentialGradKernel_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} (hα : 0 < α) {z : E} (hz : z ≠ 0) :
    ‖smoothPotentialGradKernel α z‖ ≤ α * ‖z‖ ^ (-(α + 1)) := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [smoothPotentialGradKernel_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))]
  have h_rpow : (1 + ‖z‖ ^ 2) ^ (-α / 2 - 1) ≤ (‖z‖ ^ 2) ^ (-α / 2 - 1) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  calc -(-α * (1 + ‖z‖ ^ 2) ^ (-α / 2 - 1)) * ‖z‖
      = α * (1 + ‖z‖ ^ 2) ^ (-α / 2 - 1) * ‖z‖ := by ring
    _ ≤ α * (‖z‖ ^ 2) ^ (-α / 2 - 1) * ‖z‖ := by gcongr
    _ = α * (‖z‖ ^ (2 : ℝ)) ^ (-α / 2 - 1) * ‖z‖ ^ (1 : ℝ) := by
        rw [Real.rpow_two, Real.rpow_one]
    _ = α * ‖z‖ ^ (-(α + 1)) := by
        rw [← Real.rpow_mul hz_pos.le, mul_assoc, ← Real.rpow_add hz_pos]
        congr 2
        ring

/-- Non-vacuity witness instantiating `norm_integral_smul_kernel_sub_three_le` on the smooth
potential gradient kernel `smoothPotentialGradKernel (3 / 2)` and the unit-ball indicator
density in $\mathbb{R}^3$. -/
theorem norm_integral_smoothPotentialGradKernel_three_witness
    (x : EuclideanSpace ℝ (Fin 3)) :
    let K := smoothPotentialGradKernel (E := EuclideanSpace ℝ (Fin 3)) (3 / 2)
    let h : EuclideanSpace ℝ (Fin 3) → ℝ :=
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator (fun _ ↦ (1 : ℝ))
    0 < ∫ y, |h y| ∧
      ‖∫ y : EuclideanSpace ℝ (Fin 3), h y • K (x - y)‖ ≤
        (2 * (3 / 2 : ℝ) *
          max (3 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) /
            (2 - (3 / 2 : ℝ))) 1) *
          (∫ y, |h y|) ^ ((2 - (3 / 2 : ℝ)) / 3) * (1 : ℝ) ^ (((3 / 2 : ℝ) + 1) / 3) := by
  intro K h
  have hh_int : Integrable h :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
  have hh_bound : ∀ y, |h y| ≤ (1 : ℝ) := fun y ↦ by
    dsimp only [h]
    by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 <;> simp [hy]
  have h_abs_eq : (fun y ↦ |h y|) = h := funext fun y ↦ by
    dsimp only [h]
    by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 <;> simp [hy]
  have h_pos : 0 < ∫ y, |h y| := by
    rw [h_abs_eq, integral_indicator measurableSet_ball, setIntegral_const,
      smul_eq_mul, mul_one, Measure.real_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  refine ⟨h_pos, norm_integral_smul_kernel_sub_three_le (by norm_num) (by norm_num)
    (by norm_num) (measurable_smoothPotentialGradKernel (3 / 2))
    (fun z hz ↦ norm_smoothPotentialGradKernel_le (by norm_num) hz) hh_int hh_bound x⟩

/-- Non-vacuity witness pairing `integrable_japaneseBracket_neg_rpow` ($s = 4 > 3$) with
`norm_integral_smul_kernel_sub_three_le` on `smoothPotentialGradKernel (3 / 2)` in
$\mathbb{R}^3$. -/
theorem norm_integral_japaneseBracket_smoothPotential_witness
    (x : EuclideanSpace ℝ (Fin 3)) :
    let K := smoothPotentialGradKernel (E := EuclideanSpace ℝ (Fin 3)) (3 / 2)
    let h : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ TauCeti.PDE.japaneseBracket y ^ (-4 : ℝ)
    0 < ∫ y, |h y| ∧
      ‖∫ y : EuclideanSpace ℝ (Fin 3), h y • K (x - y)‖ ≤
        (2 * (3 / 2 : ℝ) *
          max (3 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) /
            (2 - (3 / 2 : ℝ))) 1) *
          (∫ y, |h y|) ^ ((2 - (3 / 2 : ℝ)) / 3) * (1 : ℝ) ^ (((3 / 2 : ℝ) + 1) / 3) := by
  intro K h
  have hh_int : Integrable h :=
    integrable_japaneseBracket_neg_rpow (by rw [finrank_euclideanSpace_fin]; norm_num)
  have hh_pos : ∀ y, 0 < h y :=
    fun y ↦ Real.rpow_pos_of_pos (TauCeti.PDE.japaneseBracket_pos y) _
  have hh_bound : ∀ y, |h y| ≤ (1 : ℝ) := fun y ↦
    (abs_of_pos (hh_pos y)).trans_le
      (Real.rpow_le_one_of_one_le_of_nonpos (TauCeti.PDE.one_le_japaneseBracket y) (by norm_num))
  have h_supp : Function.support (fun y ↦ |h y|) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun y ↦ (abs_pos.mpr (hh_pos y).ne').ne'
  have h_int_pos : 0 < ∫ y, |h y| :=
    (integral_pos_iff_support_of_nonneg (fun _ ↦ abs_nonneg _) hh_int.abs).mpr
      (by rw [h_supp]; exact Measure.measure_univ_pos.mpr (NeZero.ne volume))
  refine ⟨h_int_pos, norm_integral_smul_kernel_sub_three_le (by norm_num) (by norm_num)
    (by norm_num) (measurable_smoothPotentialGradKernel (3 / 2))
    (fun z hz ↦ norm_smoothPotentialGradKernel_le (by norm_num) hz) hh_int hh_bound x⟩

/-- Non-vacuity witness instantiating `norm_integral_mul_kernel_sub_three_le` on the singular
scalar kernel $z \mapsto \|z\|^{-5/2}$ ($\alpha = 3/2$) and the unit-ball indicator in
$\mathbb{R}^3$. -/
theorem norm_integral_singular_kernel_three_witness (x : EuclideanSpace ℝ (Fin 3)) :
    let K : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ ‖z‖ ^ (-((3 / 2 : ℝ) + 1))
    let h : EuclideanSpace ℝ (Fin 3) → ℝ :=
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator (fun _ ↦ (1 : ℝ))
    ‖∫ y : EuclideanSpace ℝ (Fin 3), K (x - y) * h y‖ ≤
      (2 * 1 *
        max (3 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) /
          (2 - (3 / 2 : ℝ))) 1) *
        (∫ y, |h y|) ^ ((2 - (3 / 2 : ℝ)) / 3) * (1 : ℝ) ^ (((3 / 2 : ℝ) + 1) / 3) := by
  intro K h
  have hK_meas : Measurable K := by dsimp only [K]; fun_prop
  have hK_bound : ∀ z ≠ 0, ‖K z‖ ≤ 1 * ‖z‖ ^ (-((3 / 2 : ℝ) + 1)) := fun z _ ↦ by
    dsimp only [K]
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
  have hh_int : Integrable h :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
  have hh_bound : ∀ y, |h y| ≤ (1 : ℝ) := fun y ↦ by
    dsimp only [h]
    by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 <;> simp [hy]
  exact norm_integral_mul_kernel_sub_three_le (by norm_num) (by norm_num) zero_le_one
    hK_meas hK_bound hh_int hh_bound x

/-- Exponent sharpness at the origin in $\mathbb{R}^3$: for every $\alpha \ge 2$ and every radius
$R > 0$, the kernel $z \mapsto \|z\|^{-(\alpha + 1)}$ fails local integrability on
`Metric.ball 0 R`. -/
theorem not_integrableOn_ball_norm_neg_rpow_of_two_le {α R : ℝ} (hα : 2 ≤ α) (hR : 0 < R) :
    ¬ IntegrableOn (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ (-(α + 1)))
        (Metric.ball 0 R) volume := by
  rw [TauCeti.integrableOn_norm_rpow_ball_iff
    (E := EuclideanSpace ℝ (Fin 3)) (mu := volume) hR, finrank_euclideanSpace_fin]
  norm_num
  linarith

/-- Convolution integrability sharpness witness in $\mathbb{R}^3$: for $\alpha \ge 2$ and $R > 0$,
the unit-ball indicator $h = \mathbf{1}_{B(0, R)}$ belongs to $L^1(\mathbb{R}^3) \cap
L^\infty(\mathbb{R}^3)$, yet $y \mapsto \|0 - y\|^{-(\alpha + 1)} h(y)$ is not integrable. -/
theorem not_integrable_singular_kernel_mul_indicator_of_two_le {α R : ℝ}
    (hα : 2 ≤ α) (hR : 0 < R) :
    let h : EuclideanSpace ℝ (Fin 3) → ℝ :=
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R).indicator (fun _ ↦ (1 : ℝ))
    Integrable h ∧ (∀ y, |h y| ≤ (1 : ℝ)) ∧
      ¬ Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦
        ‖(0 : EuclideanSpace ℝ (Fin 3)) - y‖ ^ (-(α + 1)) * h y) := by
  intro h
  refine ⟨(integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_const measure_ball_lt_top.ne),
    fun y ↦ by
      dsimp only [h]
      by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R <;> simp [hy],
    fun hint ↦ ?_⟩
  apply not_integrableOn_ball_norm_neg_rpow_of_two_le hα hR
  refine hint.integrableOn.congr_fun (fun y hy ↦ ?_) measurableSet_ball
  simp [h, hy]

end Witnesses

end KineticTransport
