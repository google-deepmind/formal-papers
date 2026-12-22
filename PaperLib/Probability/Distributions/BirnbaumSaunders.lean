module

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.Distributions.MonotonePushforward
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Cdf
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# The Birnbaum–Saunders Fatigue-Life Distribution

This module develops under standard Lean axioms the two-parameter Birnbaum–Saunders (fatigue-life)
distribution `ProbabilityTheory.birnbaumSaundersMeasure α β` on `ℝ` with shape parameter `α > 0`
and scale (median) parameter `β > 0`.

On `(0, ∞)` with `α > 0` and `β > 0`, the distribution has Lebesgue density
$$f_{\alpha, \beta}(x) = \frac{1}{2\sqrt{2\pi}\,\alpha\beta}
  \left[\left(\frac{\beta}{x}\right)^{1/2} + \left(\frac{\beta}{x}\right)^{3/2}\right]
  \exp\!\left(-\frac{x / \beta + \beta / x - 2}{2\alpha^2}\right),$$
and it is totalized to `0` when `x ≤ 0` or `¬ (0 < α ∧ 0 < β)`. Its cumulative distribution
function on `(0, ∞)` is $\Phi((\sqrt{x / \beta} - \sqrt{\beta / x}) / \alpha)$, where $\Phi$ is
the standard Gaussian CDF.

## Main declarations

* `ProbabilityTheory.birnbaumSaundersPDFReal`, `ProbabilityTheory.birnbaumSaundersPDF`,
  `ProbabilityTheory.birnbaumSaundersMeasure`: real density, `ℝ≥0∞` density, and measure on `ℝ`,
  with `_def` equations, `@[simp]` evaluation and off-domain vanishing lemmas, nonnegativity,
  strict positivity on `(0, ∞)`, measurability, `NullSingletonClass`, and integral transfer.
* `ProbabilityTheory.hasDerivAt_cdf_gaussianReal_birnbaumSaunders`,
  `ProbabilityTheory.integrable_birnbaumSaundersPDFReal`,
  `ProbabilityTheory.integral_birnbaumSaundersPDFReal`,
  `ProbabilityTheory.isProbabilityMeasure_birnbaumSaundersMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_birnbaumSaundersMeasure_iff`: derivative of the
  Gaussian-transformed CDF, FTC normalization to `1`, and probability measure characterization.
* `ProbabilityTheory.cdf_birnbaumSaundersMeasure_eq`,
  `ProbabilityTheory.cdf_birnbaumSaundersMeasure_self`,
  `ProbabilityTheory.strictMonoOn_cdf_birnbaumSaundersMeasure`,
  `ProbabilityTheory.continuous_cdf_birnbaumSaundersMeasure`: closed-form CDF, median `β`,
  strict monotonicity on `[0, ∞)`, and global continuity.
* `ProbabilityTheory.birnbaumSaundersMeasure_map_const_mul`,
  `ProbabilityTheory.birnbaumSaundersMeasure_map_inv`,
  `ProbabilityTheory.cdf_map_const_mul_pow_birnbaumSaundersMeasure`,
  `ProbabilityTheory.map_const_mul_pow_birnbaumSaundersMeasure_eq_withDensity`,
  `ProbabilityTheory.hasPDF_map_const_mul_pow_birnbaumSaundersMeasure`,
  `ProbabilityTheory.pdf_map_const_mul_pow_birnbaumSaundersMeasure`: positive scaling,
  reciprocal symmetry, and positive integer power pushforwards `Y = c * X ^ k`.
* `ProbabilityTheory.birnbaumSaundersMeasure_eq_map_gaussianReal`,
  `ProbabilityTheory.integral_id_birnbaumSaundersMeasure`,
  `ProbabilityTheory.variance_id_birnbaumSaundersMeasure`: Gaussian-transformation representation
  and closed-form mean and variance.
* `ProbabilityTheory.isProbabilityMeasure_birnbaumSaundersMeasure_one_one`,
  `ProbabilityTheory.not_isProbabilityMeasure_birnbaumSaundersMeasure_zero`: concrete
  non-vacuity and parameter-sharpness witnesses.

## References

* Pouya Agheli, Hamzeh Beyranvand, Mohammad Javad Emadi, *UAV-Assisted Underwater Sensor
  Networks using RF and Optical Wireless Links*, arXiv:2104.13236 (2021) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {α β x : ℝ}

/-! ### Density and measure -/

/-- Real-valued Lebesgue density of the Birnbaum–Saunders distribution with shape `α` and scale
`β`. It vanishes unless `0 < α`, `0 < β`, and `0 < x`. -/
def birnbaumSaundersPDFReal (α β x : ℝ) : ℝ :=
  if 0 < α ∧ 0 < β ∧ 0 < x then
    (1 / (2 * √(2 * π) * α * β)) *
      ((β / x) ^ ((1 : ℝ) / 2) + (β / x) ^ ((3 : ℝ) / 2)) *
      Real.exp (-(x / β + β / x - 2) / (2 * α ^ 2))
  else 0

/-- Extended nonnegative Lebesgue density of the Birnbaum–Saunders distribution. -/
def birnbaumSaundersPDF (α β x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (birnbaumSaundersPDFReal α β x)

/-- Birnbaum–Saunders measure on `ℝ` with shape `α` and scale `β`. At nonpositive shape or
scale this equals the zero measure. -/
def birnbaumSaundersMeasure (α β : ℝ) : Measure ℝ :=
  volume.withDensity (birnbaumSaundersPDF α β)

/-- Unfolding formula for `birnbaumSaundersPDFReal`. -/
theorem birnbaumSaundersPDFReal_def (α β x : ℝ) :
    birnbaumSaundersPDFReal α β x =
      if 0 < α ∧ 0 < β ∧ 0 < x then
        (1 / (2 * √(2 * π) * α * β)) *
          ((β / x) ^ ((1 : ℝ) / 2) + (β / x) ^ ((3 : ℝ) / 2)) *
          Real.exp (-(x / β + β / x - 2) / (2 * α ^ 2))
      else 0 := rfl

/-- Unfolding formula for `birnbaumSaundersPDF`. -/
theorem birnbaumSaundersPDF_def (α β x : ℝ) :
    birnbaumSaundersPDF α β x = ENNReal.ofReal (birnbaumSaundersPDFReal α β x) := rfl

/-- Unfolding formula for `birnbaumSaundersMeasure`. -/
theorem birnbaumSaundersMeasure_def (α β : ℝ) :
    birnbaumSaundersMeasure α β = volume.withDensity (birnbaumSaundersPDF α β) := rfl

/-- Explicit evaluation of `birnbaumSaundersPDFReal` when `0 < α`, `0 < β`, and `0 < x`. -/
@[simp, grind =]
theorem birnbaumSaundersPDFReal_of_pos (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    birnbaumSaundersPDFReal α β x =
      (1 / (2 * √(2 * π) * α * β)) *
        ((β / x) ^ ((1 : ℝ) / 2) + (β / x) ^ ((3 : ℝ) / 2)) *
        Real.exp (-(x / β + β / x - 2) / (2 * α ^ 2)) :=
  ite_eq_left ⟨hα, hβ, hx⟩

/-- Off-domain vanishing of `birnbaumSaundersPDFReal` when parameters are not both positive. -/
@[simp, grind =]
theorem birnbaumSaundersPDFReal_of_not_pos (h : ¬ (0 < α ∧ 0 < β)) (x : ℝ) :
    birnbaumSaundersPDFReal α β x = 0 :=
  ite_eq_right fun hx ↦ h ⟨hx.1, hx.2.1⟩

/-- Off-domain vanishing of `birnbaumSaundersPDFReal` on `(-∞, 0]`. -/
@[simp, grind =]
theorem birnbaumSaundersPDFReal_of_nonpos (hx : x ≤ 0) (α β : ℝ) :
    birnbaumSaundersPDFReal α β x = 0 :=
  ite_eq_right fun h ↦ (not_lt.mpr hx) h.2.2

/-- Explicit evaluation of `birnbaumSaundersPDF` when `0 < α`, `0 < β`, and `0 < x`. -/
@[simp, grind =]
theorem birnbaumSaundersPDF_of_pos (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    birnbaumSaundersPDF α β x =
      ENNReal.ofReal ((1 / (2 * √(2 * π) * α * β)) *
        ((β / x) ^ ((1 : ℝ) / 2) + (β / x) ^ ((3 : ℝ) / 2)) *
        Real.exp (-(x / β + β / x - 2) / (2 * α ^ 2))) := by
  rw [birnbaumSaundersPDF_def, birnbaumSaundersPDFReal_of_pos hα hβ hx]

/-- Off-domain vanishing of `birnbaumSaundersPDF` when parameters are not both positive. -/
@[simp, grind =]
theorem birnbaumSaundersPDF_of_not_pos (h : ¬ (0 < α ∧ 0 < β)) (x : ℝ) :
    birnbaumSaundersPDF α β x = 0 := by
  rw [birnbaumSaundersPDF_def, birnbaumSaundersPDFReal_of_not_pos h x, ENNReal.ofReal_zero]

/-- Off-domain vanishing of `birnbaumSaundersPDF` on `(-∞, 0]`. -/
@[simp, grind =]
theorem birnbaumSaundersPDF_of_nonpos (hx : x ≤ 0) (α β : ℝ) :
    birnbaumSaundersPDF α β x = 0 := by
  rw [birnbaumSaundersPDF_def, birnbaumSaundersPDFReal_of_nonpos hx α β, ENNReal.ofReal_zero]

/-- `birnbaumSaundersPDFReal` is everywhere nonnegative. -/
theorem birnbaumSaundersPDFReal_nonneg (α β x : ℝ) :
    0 ≤ birnbaumSaundersPDFReal α β x := by
  rw [birnbaumSaundersPDFReal_def]
  split_ifs with h
  · obtain ⟨hα, hβ, hx⟩ := h
    positivity
  · exact le_rfl

/-- Converting `birnbaumSaundersPDF` back to `ℝ` recovers `birnbaumSaundersPDFReal`. -/
@[simp]
theorem toReal_birnbaumSaundersPDF (α β x : ℝ) :
    (birnbaumSaundersPDF α β x).toReal = birnbaumSaundersPDFReal α β x :=
  ENNReal.toReal_ofReal (birnbaumSaundersPDFReal_nonneg α β x)

/-- At positive parameters, `birnbaumSaundersPDFReal α β x` is strictly positive iff `0 < x`. -/
theorem birnbaumSaundersPDFReal_pos_iff (hα : 0 < α) (hβ : 0 < β) :
    0 < birnbaumSaundersPDFReal α β x ↔ 0 < x := by
  constructor
  · contrapose!
    intro hx
    rw [birnbaumSaundersPDFReal_of_nonpos hx α β]
  · intro hx
    rw [birnbaumSaundersPDFReal_of_pos hα hβ hx]
    positivity

/-- Off-domain vanishing of `birnbaumSaundersMeasure` when parameters are not both positive. -/
@[simp]
theorem birnbaumSaundersMeasure_of_not_pos (h : ¬ (0 < α ∧ 0 < β)) :
    birnbaumSaundersMeasure α β = 0 := by
  have hpdf : birnbaumSaundersPDF α β = 0 :=
    funext fun x ↦ birnbaumSaundersPDF_of_not_pos h x
  rw [birnbaumSaundersMeasure_def, hpdf, withDensity_zero]

/-- Joint Borel measurability of `birnbaumSaundersPDFReal`. -/
@[fun_prop]
theorem measurable_uncurry_birnbaumSaundersPDFReal :
    Measurable fun q : (ℝ × ℝ) × ℝ ↦ birnbaumSaundersPDFReal q.1.1 q.1.2 q.2 := by
  simp_rw [birnbaumSaundersPDFReal_def]
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  have hzero : Measurable fun _ : (ℝ × ℝ) × ℝ ↦ (0 : ℝ) := measurable_const
  exact (measurableSet_lt hzero measurable_fst.fst).inter
    ((measurableSet_lt hzero measurable_fst.snd).inter (measurableSet_lt hzero measurable_snd))

/-- Joint Borel measurability of `birnbaumSaundersPDF`. -/
@[fun_prop]
theorem measurable_uncurry_birnbaumSaundersPDF :
    Measurable fun q : (ℝ × ℝ) × ℝ ↦ birnbaumSaundersPDF q.1.1 q.1.2 q.2 :=
  measurable_uncurry_birnbaumSaundersPDFReal.ennreal_ofReal

/-- Borel measurability of `birnbaumSaundersPDFReal α β` in the sample variable. -/
@[fun_prop]
theorem measurable_birnbaumSaundersPDFReal (α β : ℝ) :
    Measurable (birnbaumSaundersPDFReal α β) :=
  measurable_uncurry_birnbaumSaundersPDFReal.comp (measurable_prodMk_left (x := (α, β)))

/-- Borel measurability of `birnbaumSaundersPDF α β` in the sample variable. -/
@[fun_prop]
theorem measurable_birnbaumSaundersPDF (α β : ℝ) :
    Measurable (birnbaumSaundersPDF α β) :=
  (measurable_birnbaumSaundersPDFReal α β).ennreal_ofReal

/-- Every Birnbaum–Saunders measure assigns zero mass to `(-∞, 0]`. -/
@[simp, grind =]
theorem birnbaumSaundersMeasure_Iic_zero (α β : ℝ) :
    birnbaumSaundersMeasure α β (Iic 0) = 0 := by
  rw [birnbaumSaundersMeasure_def, withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr_fun measurableSet_Iic fun x hx ↦
      birnbaumSaundersPDF_of_nonpos hx α β,
    lintegral_zero]

/-- Every Birnbaum–Saunders measure is concentrated on `(0, ∞)`. -/
theorem ae_pos_birnbaumSaundersMeasure (α β : ℝ) :
    ∀ᵐ x ∂birnbaumSaundersMeasure α β, 0 < x := by
  rw [ae_iff]
  simpa only [not_lt, ← Iic_def] using birnbaumSaundersMeasure_Iic_zero α β

/-- Every Birnbaum–Saunders measure has null singletons (is atomless). -/
instance nullSingletonClass_birnbaumSaundersMeasure (α β : ℝ) :
    NullSingletonClass (birnbaumSaundersMeasure α β) := by
  rw [birnbaumSaundersMeasure_def]
  infer_instance

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Integrability transfer.** A function is integrable against `birnbaumSaundersMeasure α β`
iff its density-weighted version is Lebesgue integrable. -/
theorem integrable_birnbaumSaundersMeasure_iff (α β : ℝ) {g : ℝ → E} :
    Integrable g (birnbaumSaundersMeasure α β) ↔
      Integrable (fun x ↦ birnbaumSaundersPDFReal α β x • g x) := by
  rw [birnbaumSaundersMeasure_def, funext (birnbaumSaundersPDF_def α β)]
  exact TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
    (measurable_birnbaumSaundersPDFReal α β).aemeasurable
    (ae_of_all _ (birnbaumSaundersPDFReal_nonneg α β))

/-- **Integral transfer.** An integral against `birnbaumSaundersMeasure α β` equals the
density-weighted Lebesgue integral. -/
theorem integral_birnbaumSaundersMeasure_eq (α β : ℝ) (g : ℝ → E) :
    ∫ x, g x ∂birnbaumSaundersMeasure α β =
      ∫ x, birnbaumSaundersPDFReal α β x • g x := by
  rw [birnbaumSaundersMeasure_def, funext (birnbaumSaundersPDF_def α β)]
  exact TauCeti.MeasureTheory.integral_withDensity_ofReal
    (measurable_birnbaumSaundersPDFReal α β).aemeasurable
    (ae_of_all _ (birnbaumSaundersPDFReal_nonneg α β)) g

end Transfer

/-- The Radon–Nikodym derivative of `birnbaumSaundersMeasure α β` against Lebesgue measure is
`birnbaumSaundersPDF α β`. -/
theorem rnDeriv_birnbaumSaundersMeasure (α β : ℝ) :
    (birnbaumSaundersMeasure α β).rnDeriv volume =ᵐ[volume] birnbaumSaundersPDF α β := by
  rw [birnbaumSaundersMeasure_def]
  exact Measure.rnDeriv_withDensity volume (measurable_birnbaumSaundersPDF α β)

/-- The identity map on `(ℝ, birnbaumSaundersMeasure α β)` admits a Lebesgue PDF. -/
theorem hasPDF_birnbaumSaundersMeasure (α β : ℝ) :
    HasPDF (id : ℝ → ℝ) (birnbaumSaundersMeasure α β) volume :=
  hasPDF_of_map_eq_withDensity aemeasurable_id (birnbaumSaundersPDF α β)
    (measurable_birnbaumSaundersPDF α β).aemeasurable
    (by rw [Measure.map_id, birnbaumSaundersMeasure_def])

/-- The Lebesgue PDF of the identity map on `(ℝ, birnbaumSaundersMeasure α β)` agrees almost
everywhere with `birnbaumSaundersPDF α β`. -/
theorem pdf_birnbaumSaundersMeasure (α β : ℝ) :
    pdf (id : ℝ → ℝ) (birnbaumSaundersMeasure α β) volume =ᵐ[volume]
      birnbaumSaundersPDF α β := by
  let _ : HasPDF (id : ℝ → ℝ) (birnbaumSaundersMeasure α β) volume :=
    hasPDF_birnbaumSaundersMeasure α β
  exact (pdf.eq_of_map_eq_withDensity' (birnbaumSaundersPDF α β)
    (measurable_birnbaumSaundersPDF α β).aemeasurable).mp
    (by rw [Measure.map_id, birnbaumSaundersMeasure_def])

/-- Any random variable with law `birnbaumSaundersMeasure α β` admits a Lebesgue PDF. -/
theorem hasPDF_of_hasLaw_birnbaumSaundersMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (birnbaumSaundersMeasure α β) P) :
    HasPDF X P volume := by
  rw [birnbaumSaundersMeasure_def] at hX
  exact hX.hasPDF (measurable_birnbaumSaundersPDF α β).aemeasurable

/-- The Lebesgue PDF of any random variable with law `birnbaumSaundersMeasure α β` agrees almost
everywhere with `birnbaumSaundersPDF α β`. -/
theorem pdf_eq_birnbaumSaundersPDF_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (birnbaumSaundersMeasure α β) P) :
    pdf X P volume =ᵐ[volume] birnbaumSaundersPDF α β := by
  rw [birnbaumSaundersMeasure_def] at hX
  exact hX.pdf_eq (measurable_birnbaumSaundersPDF α β).aemeasurable

/-- The totalized Birnbaum–Saunders family is jointly measurable in its parameters. -/
@[fun_prop]
theorem measurable_birnbaumSaundersMeasure :
    Measurable fun p : ℝ × ℝ ↦ birnbaumSaundersMeasure p.1 p.2 :=
  measurable_withDensity (μ := volume) measurable_uncurry_birnbaumSaundersPDF

/-! ### Derivative, normalization, and cumulative distribution function -/

/-- For `0 < α`, `0 < β`, and `0 < x`, the Gaussian-transformed Birnbaum–Saunders CDF has
derivative `birnbaumSaundersPDFReal α β x` at `x`. -/
theorem hasDerivAt_cdf_gaussianReal_birnbaumSaunders
    (hα : 0 < α) (hβ : 0 < β) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ cdf (gaussianReal 0 1) ((√(t / β) - √(β / t)) / α))
      (birnbaumSaundersPDFReal α β x) x := by
  have h1 : HasDerivAt (fun t ↦ t / β) (1 / β) x := (hasDerivAt_id x).div_const β
  have hs1 : HasDerivAt (fun t ↦ √(t / β)) ((1 / β) / (2 * √(x / β))) x :=
    h1.sqrt (div_pos hx hβ).ne'
  have h2 : HasDerivAt (fun t ↦ β / t) (β * -(x ^ 2)⁻¹) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hx.ne').const_mul β
  have hs2 : HasDerivAt (fun t ↦ √(β / t)) ((β * -(x ^ 2)⁻¹) / (2 * √(β / x))) x :=
    h2.sqrt (div_pos hβ hx).ne'
  have hw : HasDerivAt (fun t ↦ (√(t / β) - √(β / t)) / α)
      (((1 / β) / (2 * √(x / β)) - (β * -(x ^ 2)⁻¹) / (2 * √(β / x))) / α) x :=
    (hs1.sub hs2).div_const α
  have hcomp := (hasDerivAt_cdf_gaussianReal 0 one_ne_zero
    ((√(x / β) - √(β / x)) / α)).comp x hw
  refine hcomp.congr_deriv ?_
  set s := √(β / x)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hβ hx)
  have hs_sq : s ^ 2 = β / x := Real.sq_sqrt (div_pos hβ hx).le
  have hsqrt_inv : √(x / β) = s⁻¹ := by rw [← inv_div β x, Real.sqrt_inv]
  have hrpow1 : (β / x) ^ ((1 : ℝ) / 2) = s := (Real.sqrt_eq_rpow (β / x)).symm
  have hrpow3 : (β / x) ^ ((3 : ℝ) / 2) = (β / x) * s := by
    rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num,
      Real.rpow_add (div_pos hβ hx), Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hsqrt_prod : √(x / β) * √(β / x) = 1 := by
    rw [hsqrt_inv, inv_mul_cancel₀ hs_pos.ne']
  have hexp_eq : -(((√(x / β) - √(β / x)) / α - 0) ^ 2) / (2 * ((1 : ℝ≥0) : ℝ)) =
      -(x / β + β / x - 2) / (2 * α ^ 2) := by
    have hsub_sq : (√(x / β) - √(β / x)) ^ 2 = x / β + β / x - 2 := by
      calc (√(x / β) - √(β / x)) ^ 2
          = √(x / β) ^ 2 + √(β / x) ^ 2 - 2 * (√(x / β) * √(β / x)) := by ring
        _ = x / β + β / x - 2 := by
          rw [Real.sq_sqrt (div_pos hx hβ).le, Real.sq_sqrt (div_pos hβ hx).le, hsqrt_prod]
          ring
    rw [sub_zero, div_pow, hsub_sq, NNReal.coe_one, mul_one]
    ring
  rw [birnbaumSaundersPDFReal_of_pos hα hβ hx, gaussianPDFReal, hexp_eq,
    hrpow1, hrpow3, hsqrt_inv]
  have hpre : (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ *
      (((1 / β) / (2 * s⁻¹) - (β * -(x ^ 2)⁻¹) / (2 * s)) / α) =
      (1 / (2 * √(2 * π) * α * β)) * (s + (β / x) * s) := by
    simp only [NNReal.coe_one, mul_one]
    field_simp
    rw [hs_sq]
    field_simp
    ring
  rw [mul_right_comm _ (Real.exp _), hpre]

private def birnbaumSaundersAuxCDF (α β t : ℝ) : ℝ :=
  if 0 < t then cdf (gaussianReal 0 1) ((√(t / β) - √(β / t)) / α) else 0

private lemma hasDerivAt_birnbaumSaundersAuxCDF (hα : 0 < α) (hβ : 0 < β) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (birnbaumSaundersAuxCDF α β) (birnbaumSaundersPDFReal α β t) t := by
  refine (hasDerivAt_cdf_gaussianReal_birnbaumSaunders hα hβ ht).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with z hz
  exact ite_eq_left hz

private lemma tendsto_cdf_gaussianReal_zero_one_atBot :
    Tendsto (cdf (gaussianReal 0 1)) atBot (𝓝 0) := by
  have hdiv : Tendsto (fun z : ℝ ↦ z / √2) atBot atBot :=
    tendsto_id.atBot_div_const (Real.sqrt_pos.mpr zero_lt_two)
  have hlim : Tendsto (fun z : ℝ ↦ (1 + TauCeti.Real.erf (z / √2)) / 2) atBot
      (𝓝 ((1 + (-1 : ℝ)) / 2)) :=
    (tendsto_const_nhds.add (TauCeti.Real.tendsto_erf_atBot.comp hdiv)).div_const 2
  rw [show (1 + (-1 : ℝ)) / 2 = 0 by norm_num] at hlim
  exact hlim.congr (fun z ↦ (cdf_gaussianReal_zero_one z).symm)

private lemma tendsto_cdf_gaussianReal_zero_one_atTop :
    Tendsto (cdf (gaussianReal 0 1)) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun z : ℝ ↦ z / √2) atTop atTop :=
    tendsto_id.atTop_div_const (Real.sqrt_pos.mpr zero_lt_two)
  have hlim : Tendsto (fun z : ℝ ↦ (1 + TauCeti.Real.erf (z / √2)) / 2) atTop
      (𝓝 ((1 + (1 : ℝ)) / 2)) :=
    (tendsto_const_nhds.add (TauCeti.Real.tendsto_erf_atTop.comp hdiv)).div_const 2
  rw [show (1 + (1 : ℝ)) / 2 = 1 by norm_num] at hlim
  exact hlim.congr (fun z ↦ (cdf_gaussianReal_zero_one z).symm)

private lemma tendsto_birnbaumSaundersAuxCDF_nhdsGT_zero (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (birnbaumSaundersAuxCDF α β) (𝓝[>] 0) (𝓝 0) := by
  have hleft : Tendsto (fun t : ℝ ↦ √(t / β)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ √(t / β)) (𝓝 0) (𝓝 √(0 / β)) :=
      ((continuous_id.div_const β).sqrt).tendsto 0
    simpa using h0.mono_left nhdsWithin_le_nhds
  have hright : Tendsto (fun t : ℝ ↦ √(β / t)) (𝓝[>] 0) atTop :=
    tendsto_sqrt_atTop.comp ((tendsto_inv_nhdsGT_zero.const_mul_atTop hβ).congr
      fun t ↦ (div_eq_mul_inv β t).symm)
  have hsub : Tendsto (fun t : ℝ ↦ √(t / β) - √(β / t)) (𝓝[>] 0) atBot :=
    ((tendsto_neg_atTop_atBot.comp hright).atBot_add hleft).congr
      (fun t ↦ (sub_eq_neg_add _ _).symm)
  have harg : Tendsto (fun t : ℝ ↦ (√(t / β) - √(β / t)) / α) (𝓝[>] 0) atBot :=
    hsub.atBot_div_const hα
  refine (tendsto_cdf_gaussianReal_zero_one_atBot.comp harg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact (ite_eq_left ht).symm

private lemma continuousWithinAt_birnbaumSaundersAuxCDF_zero (hα : 0 < α) (hβ : 0 < β) :
    ContinuousWithinAt (birnbaumSaundersAuxCDF α β) (Ici 0) 0 := by
  have h0 : birnbaumSaundersAuxCDF α β 0 = 0 := by simp [birnbaumSaundersAuxCDF]
  have hIci : Ici (0 : ℝ) = insert 0 (Ioi 0) := by
    ext t
    simp [le_iff_eq_or_lt, eq_comm]
  rw [ContinuousWithinAt, h0, hIci, nhdsWithin_insert, tendsto_sup]
  exact ⟨by simpa [h0] using tendsto_pure_nhds (birnbaumSaundersAuxCDF α β) 0,
    tendsto_birnbaumSaundersAuxCDF_nhdsGT_zero hα hβ⟩

private lemma tendsto_birnbaumSaundersAuxCDF_atTop (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (birnbaumSaundersAuxCDF α β) atTop (𝓝 1) := by
  have hleft : Tendsto (fun t : ℝ ↦ √(t / β)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const hβ)
  have hright : Tendsto (fun t : ℝ ↦ √(β / t)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ √(β / t)) atTop (𝓝 √0) :=
      (Real.continuous_sqrt.tendsto 0).comp (tendsto_const_nhds.div_atTop tendsto_id)
    simpa using h0
  have hsub : Tendsto (fun t : ℝ ↦ √(t / β) - √(β / t)) atTop atTop := by
    simpa only [sub_eq_add_neg] using hleft.atTop_add hright.neg
  have harg : Tendsto (fun t : ℝ ↦ (√(t / β) - √(β / t)) / α) atTop atTop :=
    hsub.atTop_div_const hα
  refine (tendsto_cdf_gaussianReal_zero_one_atTop.comp harg).congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
  exact (ite_eq_left ht).symm

/-- The real Birnbaum–Saunders density is Lebesgue integrable for all parameters `α, β : ℝ`. -/
theorem integrable_birnbaumSaundersPDFReal (α β : ℝ) :
    Integrable (birnbaumSaundersPDFReal α β) := by
  by_cases hvalid : 0 < α ∧ 0 < β
  · rcases hvalid with ⟨hα, hβ⟩
    have hIoi : IntegrableOn (birnbaumSaundersPDFReal α β) (Ioi 0) :=
      integrableOn_Ioi_deriv_of_nonneg (continuousWithinAt_birnbaumSaundersAuxCDF_zero hα hβ)
        (fun t ht ↦ hasDerivAt_birnbaumSaundersAuxCDF hα hβ ht)
        (fun t _ ↦ birnbaumSaundersPDFReal_nonneg α β t)
        (tendsto_birnbaumSaundersAuxCDF_atTop hα hβ)
    refine (integrableOn_iff_integrable_of_support_subset fun y hy ↦ ?_).mp hIoi
    by_contra hy'
    exact hy (birnbaumSaundersPDFReal_of_nonpos (not_lt.mp hy') α β)
  · rw [funext (birnbaumSaundersPDFReal_of_not_pos hvalid)]
    exact integrable_zero ℝ ℝ volume

/-- For `0 < α`, `0 < β`, and `0 < x`, integrating `birnbaumSaundersPDFReal α β` over `(0, x]`
gives `cdf (gaussianReal 0 1) ((√(x / β) - √(β / x)) / α)`. -/
theorem integral_birnbaumSaundersPDFReal_Ioc_zero
    (hα : 0 < α) (hβ : 0 < β) {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioc 0 x, birnbaumSaundersPDFReal α β t =
      cdf (gaussianReal 0 1) ((√(x / β) - √(β / x)) / α) := by
  have hcont : ContinuousOn (birnbaumSaundersAuxCDF α β) (Icc 0 x) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht0
    · exact (continuousWithinAt_birnbaumSaundersAuxCDF_zero hα hβ).mono Icc_subset_Ici_self
    · exact (hasDerivAt_birnbaumSaundersAuxCDF hα hβ ht0).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Ioo 0 x,
      HasDerivAt (birnbaumSaundersAuxCDF α β) (birnbaumSaundersPDFReal α β t) t :=
    fun t ht ↦ hasDerivAt_birnbaumSaundersAuxCDF hα hβ ht.1
  have hint : IntervalIntegrable (birnbaumSaundersPDFReal α β) volume 0 x :=
    (integrable_birnbaumSaundersPDFReal α β).intervalIntegrable
  rw [← intervalIntegral.integral_of_le hx.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le hcont hderiv hint]
  simp [birnbaumSaundersAuxCDF, hx]

/-- For positive shape and scale, `birnbaumSaundersPDFReal α β` integrates to `1` over `ℝ`. -/
theorem integral_birnbaumSaundersPDFReal (hα : 0 < α) (hβ : 0 < β) :
    ∫ x, birnbaumSaundersPDFReal α β x = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0)
      (fun t ht ↦ birnbaumSaundersPDFReal_of_nonpos (not_lt.mp ht) α β),
    integral_Ioi_of_hasDerivAt_of_nonneg (continuousWithinAt_birnbaumSaundersAuxCDF_zero hα hβ)
      (fun t ht ↦ hasDerivAt_birnbaumSaundersAuxCDF hα hβ ht)
      (fun t _ ↦ birnbaumSaundersPDFReal_nonneg α β t)
      (tendsto_birnbaumSaundersAuxCDF_atTop hα hβ)]
  simp [birnbaumSaundersAuxCDF]

/-- For positive shape and scale, `birnbaumSaundersPDF α β` has Lebesgue integral `1`. -/
theorem lintegral_birnbaumSaundersPDF_eq_one (hα : 0 < α) (hβ : 0 < β) :
    ∫⁻ x, birnbaumSaundersPDF α β x = 1 := by
  simp_rw [birnbaumSaundersPDF_def]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_birnbaumSaundersPDFReal α β)
      (ae_of_all _ (birnbaumSaundersPDFReal_nonneg α β)),
    integral_birnbaumSaundersPDFReal hα hβ, ENNReal.ofReal_one]

/-- For positive shape and scale, `birnbaumSaundersMeasure α β` is a probability measure. -/
theorem isProbabilityMeasure_birnbaumSaundersMeasure (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure (birnbaumSaundersMeasure α β) := by
  constructor
  rw [birnbaumSaundersMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_birnbaumSaundersPDF_eq_one hα hβ]

/-- `birnbaumSaundersMeasure α β` is a probability measure iff `0 < α` and `0 < β`. -/
@[simp]
theorem isProbabilityMeasure_birnbaumSaundersMeasure_iff :
    IsProbabilityMeasure (birnbaumSaundersMeasure α β) ↔ 0 < α ∧ 0 < β := by
  refine ⟨fun hp ↦ ?_, fun h ↦ isProbabilityMeasure_birnbaumSaundersMeasure h.1 h.2⟩
  by_contra h
  rw [birnbaumSaundersMeasure_of_not_pos h] at hp
  exact not_isProbabilityMeasure_zero hp

/-- Every Birnbaum–Saunders measure is finite, including the zero measure off-domain. -/
instance instIsFiniteMeasureBirnbaumSaundersMeasure (α β : ℝ) :
    IsFiniteMeasure (birnbaumSaundersMeasure α β) := by
  rw [birnbaumSaundersMeasure_def, funext (birnbaumSaundersPDF_def α β)]
  exact isFiniteMeasure_withDensity_ofReal
    (integrable_birnbaumSaundersPDFReal α β).hasFiniteIntegral

/-- At positive parameters, the topological support of `birnbaumSaundersMeasure α β` is `[0, ∞)`. -/
theorem support_birnbaumSaundersMeasure (hα : 0 < α) (hβ : 0 < β) :
    (birnbaumSaundersMeasure α β).support = Ici 0 := by
  have hsupp : Function.support (birnbaumSaundersPDF α β) = Ioi 0 := by
    ext x
    rw [Function.mem_support, mem_Ioi]
    refine ⟨fun hx ↦ not_le.mp fun h ↦ hx (birnbaumSaundersPDF_of_nonpos h α β),
      fun hx ↦ ?_⟩
    rw [birnbaumSaundersPDF_def, ENNReal.ofReal_ne_zero_iff]
    exact (birnbaumSaundersPDFReal_pos_iff hα hβ).mpr hx
  rw [birnbaumSaundersMeasure_def,
    Measure.support_withDensity_eq_closure (measurable_birnbaumSaundersPDF α β) isOpen_Ioi hsupp,
    closure_Ioi]

private lemma measureReal_birnbaumSaundersMeasure {S : Set ℝ} (hS : MeasurableSet S) :
    (birnbaumSaundersMeasure α β).real S = ∫ y in S, birnbaumSaundersPDFReal α β y := by
  rw [birnbaumSaundersMeasure_def, funext (birnbaumSaundersPDF_def α β)]
  exact TauCeti.MeasureTheory.measureReal_withDensity_ofReal
    (ae_of_all _ (birnbaumSaundersPDFReal_nonneg α β)) hS.nullMeasurableSet
    (integrable_birnbaumSaundersPDFReal α β).aemeasurable.restrict

/-- On `(0, ∞)`, the CDF of `birnbaumSaundersMeasure α β` equals
`cdf (gaussianReal 0 1) ((√(x / β) - √(β / x)) / α)`. -/
theorem cdf_birnbaumSaundersMeasure_of_pos (hα : 0 < α) (hβ : 0 < β) {x : ℝ} (hx : 0 < x) :
    cdf (birnbaumSaundersMeasure α β) x =
      cdf (gaussianReal 0 1) ((√(x / β) - √(β / x)) / α) := by
  let _ : IsProbabilityMeasure (birnbaumSaundersMeasure α β) :=
    isProbabilityMeasure_birnbaumSaundersMeasure hα hβ
  rw [cdf_eq_real, measureReal_birnbaumSaundersMeasure measurableSet_Iic,
    (Iic_union_Ioc_eq_Iic hx.le).symm,
    setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      (integrable_birnbaumSaundersPDFReal α β).integrableOn
      (integrable_birnbaumSaundersPDFReal α β).integrableOn]
  have hzero : ∫ y in Iic (0 : ℝ), birnbaumSaundersPDFReal α β y = 0 :=
    integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Iic).mono fun y hy ↦
      birnbaumSaundersPDFReal_of_nonpos hy α β)
  rw [hzero, zero_add, integral_birnbaumSaundersPDFReal_Ioc_zero hα hβ hx]

/-- On `(-∞, 0]`, the CDF of `birnbaumSaundersMeasure α β` vanishes. -/
theorem cdf_birnbaumSaundersMeasure_of_nonpos (hα : 0 < α) (hβ : 0 < β) {x : ℝ} (hx : x ≤ 0) :
    cdf (birnbaumSaundersMeasure α β) x = 0 := by
  let _ : IsProbabilityMeasure (birnbaumSaundersMeasure α β) :=
    isProbabilityMeasure_birnbaumSaundersMeasure hα hβ
  rw [cdf_eq_real, measureReal_birnbaumSaundersMeasure measurableSet_Iic]
  exact integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Iic).mono fun y hy ↦
    birnbaumSaundersPDFReal_of_nonpos (hy.trans hx) α β)

/-- Closed-form CDF of `birnbaumSaundersMeasure α β` on all of `ℝ`. -/
@[simp]
theorem cdf_birnbaumSaundersMeasure_eq (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    cdf (birnbaumSaundersMeasure α β) x =
      if 0 < x then cdf (gaussianReal 0 1) ((√(x / β) - √(β / x)) / α) else 0 := by
  by_cases hx : 0 < x
  · rw [ite_eq_left hx, cdf_birnbaumSaundersMeasure_of_pos hα hβ hx]
  · rw [ite_eq_right hx, cdf_birnbaumSaundersMeasure_of_nonpos hα hβ (not_lt.mp hx)]

/-- The scale parameter `β` is the median of `birnbaumSaundersMeasure α β`. -/
theorem cdf_birnbaumSaundersMeasure_self (hα : 0 < α) (hβ : 0 < β) :
    cdf (birnbaumSaundersMeasure α β) β = 1 / 2 := by
  rw [cdf_birnbaumSaundersMeasure_eq hα hβ, ite_eq_left hβ, div_self hβ.ne', sub_self, zero_div,
    cdf_gaussianReal_self 0 one_ne_zero]

/-- For positive parameters, `cdf (birnbaumSaundersMeasure α β)` is strictly increasing on
`[0, ∞)`. -/
theorem strictMonoOn_cdf_birnbaumSaundersMeasure (hα : 0 < α) (hβ : 0 < β) :
    StrictMonoOn (cdf (birnbaumSaundersMeasure α β)) (Ici 0) := by
  let _ : IsProbabilityMeasure (birnbaumSaundersMeasure α β) :=
    isProbabilityMeasure_birnbaumSaundersMeasure hα hβ
  exact Measure.strictMonoOn_cdf_of_subset_support _ ordConnected_Ici
    (by rw [support_birnbaumSaundersMeasure hα hβ])

/-- For positive parameters, `cdf (birnbaumSaundersMeasure α β)` is continuous on `ℝ`. -/
theorem continuous_cdf_birnbaumSaundersMeasure (hα : 0 < α) (hβ : 0 < β) :
    Continuous (cdf (birnbaumSaundersMeasure α β)) := by
  let _ : IsProbabilityMeasure (birnbaumSaundersMeasure α β) :=
    isProbabilityMeasure_birnbaumSaundersMeasure hα hβ
  exact Measure.continuous_cdf_of_noAtoms (birnbaumSaundersMeasure α β)

/-! ### Positive scaling, reciprocal symmetry, and power pushforwards -/

private lemma const_mul_pow_inv_right {c y : ℝ} (hc : 0 < c) (hy : 0 < y)
    {k : ℕ} (hk : 0 < k) :
    0 < (y / c) ^ ((1 : ℝ) / k) ∧ c * ((y / c) ^ ((1 : ℝ) / k)) ^ k = y := by
  have hyc : 0 < y / c := div_pos hy hc
  refine ⟨Real.rpow_pos_of_pos hyc _, ?_⟩
  rw [← Real.rpow_natCast _ k, ← Real.rpow_mul hyc.le,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr hk.ne'), Real.rpow_one,
    mul_div_cancel₀ _ hc.ne']

private lemma const_mul_pow_inv_left {c x : ℝ} (hc : 0 < c) (hx : 0 < x)
    {k : ℕ} (hk : 0 < k) :
    0 < c * x ^ k ∧ ((c * x ^ k) / c) ^ ((1 : ℝ) / k) = x := by
  refine ⟨by positivity, ?_⟩
  rw [mul_div_cancel_left₀ _ hc.ne', ← Real.rpow_natCast x k, ← Real.rpow_mul hx.le,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hk.ne'), Real.rpow_one]

private lemma hasDerivAt_const_mul_pow_inv {c y : ℝ} (hc : 0 < c) (hy : 0 < y)
    {k : ℕ} (hk : 0 < k) :
    HasDerivAt (fun t ↦ (t / c) ^ ((1 : ℝ) / k)) ((y / c) ^ ((1 : ℝ) / k) / (k * y)) y := by
  have hyc : 0 < y / c := div_pos hy hc
  have h := ((hasDerivAt_id y).div_const c).rpow_const (p := (1 : ℝ) / k) (Or.inl hyc.ne')
  refine h.congr_deriv ?_
  rw [id_eq, Real.rpow_sub_one hyc.ne' ((1 : ℝ) / k)]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  field_simp

private lemma measurable_const_mul_pow_birnbaumSaundersPDF (α β c : ℝ) (k : ℕ) :
    Measurable (fun y : ℝ ↦ ENNReal.ofReal
      (if 0 < y then
        birnbaumSaundersPDFReal α β ((y / c) ^ ((1 : ℝ) / k)) *
          ((y / c) ^ ((1 : ℝ) / k) / (k * y))
      else 0)) :=
  (Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const).ennreal_ofReal

/-- **Positive integer power pushforward density.** Pushing forward `birnbaumSaundersMeasure α β`
along `x ↦ c * x ^ k` (`0 < c`, `0 < k`) yields a `withDensity` measure via
`ProbabilityTheory.map_withDensity_eq_withDensity_of_hasDerivAt_nonneg_Ioi`. -/
theorem map_const_mul_pow_birnbaumSaundersMeasure_eq_withDensity
    (α β : ℝ) {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 0 < k) :
    (birnbaumSaundersMeasure α β).map (fun x ↦ c * x ^ k) =
      volume.withDensity (fun y ↦ ENNReal.ofReal
        (if 0 < y then
          birnbaumSaundersPDFReal α β ((y / c) ^ ((1 : ℝ) / k)) *
            ((y / c) ^ ((1 : ℝ) / k) / (k * y))
        else 0)) := by
  rw [birnbaumSaundersMeasure_def, funext (birnbaumSaundersPDF_def α β)]
  exact map_withDensity_eq_withDensity_of_hasDerivAt_nonneg_Ioi
    (f := birnbaumSaundersPDFReal α β)
    (g := fun x ↦ c * x ^ k)
    (h := fun y ↦ (y / c) ^ ((1 : ℝ) / k))
    (h' := fun y ↦ (y / c) ^ ((1 : ℝ) / k) / (k * y))
    (by fun_prop)
    (fun x hx ↦ const_mul_pow_inv_left hc hx hk)
    (fun y hy ↦ const_mul_pow_inv_right hc hy hk)
    (fun y hy ↦ hasDerivAt_const_mul_pow_inv hc hy hk)
    (fun y hy ↦ by positivity)
    (fun x hx ↦ birnbaumSaundersPDFReal_of_nonpos hx.le α β)

/-- **Positive scaling.** For `0 < α`, `0 < β`, and `0 < c`, pushing forward
`birnbaumSaundersMeasure α β` along `x ↦ c * x` multiplies the scale parameter `β` by `c`. -/
@[simp]
theorem birnbaumSaundersMeasure_map_const_mul
    (hα : 0 < α) (hβ : 0 < β) {c : ℝ} (hc : 0 < c) :
    (birnbaumSaundersMeasure α β).map (fun x ↦ c * x) = birnbaumSaundersMeasure α (c * β) := by
  have hpow : (fun x : ℝ ↦ c * x) = fun x ↦ c * x ^ 1 := by ext x; simp
  rw [hpow, map_const_mul_pow_birnbaumSaundersMeasure_eq_withDensity α β hc one_pos,
    birnbaumSaundersMeasure_def]
  congr 1
  ext y
  rw [birnbaumSaundersPDF_def]
  congr 1
  by_cases hy : 0 < y
  · rw [ite_eq_left hy, birnbaumSaundersPDFReal_of_pos hα (mul_pos hc hβ) hy]
    have hyc : 0 < y / c := div_pos hy hc
    rw [birnbaumSaundersPDFReal_of_pos hα hβ (by simpa using hyc)]
    simp only [Nat.cast_one, div_one, Real.rpow_one, one_mul]
    have h1 : (c * β) / y = β / (y / c) := by field_simp
    have h2 : y / (c * β) = (y / c) / β := by field_simp
    rw [h1, h2]
    field_simp
  · rw [ite_eq_right hy, birnbaumSaundersPDFReal_of_nonpos (not_lt.mp hy) α (c * β)]

/-- **Reciprocal symmetry.** For `0 < α` and `0 < β`, pushing forward
`birnbaumSaundersMeasure α β` along `x ↦ x⁻¹` inverts the scale parameter `β`. -/
@[simp]
theorem birnbaumSaundersMeasure_map_inv (hα : 0 < α) (hβ : 0 < β) :
    (birnbaumSaundersMeasure α β).map Inv.inv = birnbaumSaundersMeasure α β⁻¹ := by
  let _ : IsProbabilityMeasure (birnbaumSaundersMeasure α β) :=
    isProbabilityMeasure_birnbaumSaundersMeasure hα hβ
  let _ : IsProbabilityMeasure (birnbaumSaundersMeasure α β⁻¹) :=
    isProbabilityMeasure_birnbaumSaundersMeasure hα (inv_pos.mpr hβ)
  let _ : IsProbabilityMeasure ((birnbaumSaundersMeasure α β).map Inv.inv) :=
    (Measure.isProbabilityMeasure_map_iff measurable_inv.aemeasurable).mpr inferInstance
  apply Measure.eq_of_cdf
  ext y
  rw [cdf_map_of_strictAntiOn_Ioi_eq (ae_pos_birnbaumSaundersMeasure α β)
      measurable_inv.aemeasurable (fun x₁ (hx₁ : 0 < x₁) _ _ hlt ↦ inv_strictAnti₀ hx₁ hlt)
      (fun t ht ↦ ⟨inv_pos.mpr ht, inv_inv t⟩) (fun x hx ↦ inv_pos.mpr hx),
    cdf_birnbaumSaundersMeasure_eq hα (inv_pos.mpr hβ)]
  by_cases hy : 0 < y
  · rw [ite_eq_left hy, ite_eq_left hy,
      cdf_birnbaumSaundersMeasure_of_pos hα hβ (inv_pos.mpr hy),
      ← cdf_gaussianReal_zero_one_neg]
    congr 1
    have h1 : y⁻¹ / β = β⁻¹ / y := by field_simp
    have h2 : β / y⁻¹ = y / β⁻¹ := by field_simp
    rw [h1, h2]
    ring
  · rw [ite_eq_right hy, ite_eq_right hy]

/-- **Positive integer power pushforward CDF.** For `0 < α`, `0 < β`, `0 < c`, and `0 < k`, the
CDF of `c * X ^ k` (`X ~ BS(α, β)`) at `y` vanishes for `y ≤ 0` and equals
`cdf (gaussianReal 0 1) ((√((y / c) ^ ((1 : ℝ) / k) / β) - √(β / (y / c) ^ ((1 : ℝ) / k))) / α)`
for `0 < y`. -/
theorem cdf_map_const_mul_pow_birnbaumSaundersMeasure
    (hα : 0 < α) (hβ : 0 < β) {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 0 < k) (y : ℝ) :
    cdf ((birnbaumSaundersMeasure α β).map (fun x ↦ c * x ^ k)) y =
      if 0 < y then
        cdf (gaussianReal 0 1)
          ((√((y / c) ^ ((1 : ℝ) / k) / β) - √(β / (y / c) ^ ((1 : ℝ) / k))) / α)
      else 0 := by
  let _ : IsProbabilityMeasure (birnbaumSaundersMeasure α β) :=
    isProbabilityMeasure_birnbaumSaundersMeasure hα hβ
  have hg_mono : StrictMonoOn (fun x : ℝ ↦ c * x ^ k) (Ioi 0) :=
    fun x₁ hx₁ x₂ hx₂ hlt ↦ mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt hx₁.le hk.ne') hc
  rw [cdf_map_of_strictMonoOn_Ioi_eq (ae_pos_birnbaumSaundersMeasure α β)
    (by fun_prop) hg_mono (fun t ht ↦ const_mul_pow_inv_right hc ht hk)
    (fun x hx ↦ by positivity)]
  by_cases hy : 0 < y
  · rw [ite_eq_left hy, ite_eq_left hy,
      cdf_birnbaumSaundersMeasure_of_pos hα hβ (const_mul_pow_inv_right hc hy hk).1]
  · rw [ite_eq_right hy, ite_eq_right hy]

/-- The pushforward of `birnbaumSaundersMeasure α β` under `x ↦ c * x ^ k` (`0 < c`, `0 < k`)
admits a Lebesgue PDF. -/
theorem hasPDF_map_const_mul_pow_birnbaumSaundersMeasure
    (α β : ℝ) {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 0 < k) :
    HasPDF (id : ℝ → ℝ) ((birnbaumSaundersMeasure α β).map (fun x ↦ c * x ^ k)) volume :=
  hasPDF_of_map_eq_withDensity aemeasurable_id _
    (measurable_const_mul_pow_birnbaumSaundersPDF α β c k).aemeasurable
    (by rw [Measure.map_id, map_const_mul_pow_birnbaumSaundersMeasure_eq_withDensity α β hc hk])

/-- Almost-everywhere Lebesgue PDF of `(birnbaumSaundersMeasure α β).map (fun x ↦ c * x ^ k)` for
`0 < c` and `0 < k`. -/
theorem pdf_map_const_mul_pow_birnbaumSaundersMeasure
    (α β : ℝ) {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 0 < k) :
    pdf (id : ℝ → ℝ) ((birnbaumSaundersMeasure α β).map (fun x ↦ c * x ^ k)) volume =ᵐ[volume]
      fun y ↦ ENNReal.ofReal
        (if 0 < y then
          birnbaumSaundersPDFReal α β ((y / c) ^ ((1 : ℝ) / k)) *
            ((y / c) ^ ((1 : ℝ) / k) / (k * y))
        else 0) := by
  let _ : HasPDF (id : ℝ → ℝ)
      ((birnbaumSaundersMeasure α β).map (fun x ↦ c * x ^ k)) volume :=
    hasPDF_map_const_mul_pow_birnbaumSaundersMeasure α β hc hk
  exact (pdf.eq_of_map_eq_withDensity' _
    (measurable_const_mul_pow_birnbaumSaundersPDF α β c k).aemeasurable).mp
    (by rw [Measure.map_id, map_const_mul_pow_birnbaumSaundersMeasure_eq_withDensity α β hc hk])

/-- Random-variable `HasPDF` for `c * X ^ k` when `X ~ BS(α, β)`, `0 < c`, and `0 < k`. -/
theorem hasPDF_const_mul_pow_of_hasLaw_birnbaumSaundersMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (birnbaumSaundersMeasure α β) P)
    {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 0 < k) :
    HasPDF (fun ω ↦ c * X ω ^ k) P volume := by
  refine hasPDF_of_map_eq_withDensity (by fun_prop) _
    (measurable_const_mul_pow_birnbaumSaundersPDF α β c k).aemeasurable ?_
  change Measure.map ((fun x : ℝ ↦ c * x ^ k) ∘ X) P = _
  rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX.aemeasurable,
    hX.map_eq, map_const_mul_pow_birnbaumSaundersMeasure_eq_withDensity α β hc hk]

/-- Almost-everywhere Lebesgue PDF of `c * X ^ k` when `X ~ BS(α, β)`, `0 < c`, and `0 < k`. -/
theorem pdf_const_mul_pow_of_hasLaw_birnbaumSaundersMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (birnbaumSaundersMeasure α β) P)
    {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 0 < k) :
    pdf (fun ω ↦ c * X ω ^ k) P volume =ᵐ[volume]
      fun y ↦ ENNReal.ofReal
        (if 0 < y then
          birnbaumSaundersPDFReal α β ((y / c) ^ ((1 : ℝ) / k)) *
            ((y / c) ^ ((1 : ℝ) / k) / (k * y))
        else 0) := by
  let _ : HasPDF (fun ω ↦ c * X ω ^ k) P volume :=
    hasPDF_const_mul_pow_of_hasLaw_birnbaumSaundersMeasure hX hc hk
  refine (pdf.eq_of_map_eq_withDensity' _
    (measurable_const_mul_pow_birnbaumSaundersPDF α β c k).aemeasurable).mp ?_
  change Measure.map ((fun x : ℝ ↦ c * x ^ k) ∘ X) P = _
  rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX.aemeasurable,
    hX.map_eq, map_const_mul_pow_birnbaumSaundersMeasure_eq_withDensity α β hc hk]

/-! ### Gaussian representation and moments -/

private lemma birnbaumSaundersTransform_pos (α : ℝ) {β : ℝ} (hβ : 0 < β) (z : ℝ) :
    0 < β * (α * z / 2 + √((α * z / 2) ^ 2 + 1)) ^ 2 := by
  set u := α * z / 2
  have hlt : |u| < √(u ^ 2 + 1) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg u) (lt_add_one _)
  exact mul_pos hβ (sq_pos_of_pos (by linarith [neg_abs_le u]))

private lemma birnbaumSaundersTransform_left_inv {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (z : ℝ) :
    (√((β * (α * z / 2 + √((α * z / 2) ^ 2 + 1)) ^ 2) / β) -
      √(β / (β * (α * z / 2 + √((α * z / 2) ^ 2 + 1)) ^ 2))) / α = z := by
  set u := α * z / 2
  have hlt : |u| < √(u ^ 2 + 1) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg u) (lt_add_one _)
  have hpos : 0 < u + √(u ^ 2 + 1) := by linarith [neg_abs_le u]
  have h1 : √((β * (u + √(u ^ 2 + 1)) ^ 2) / β) = u + √(u ^ 2 + 1) := by
    rw [mul_div_cancel_left₀ _ hβ.ne', Real.sqrt_sq hpos.le]
  have h2 : √(β / (β * (u + √(u ^ 2 + 1)) ^ 2)) = √(u ^ 2 + 1) - u := by
    rw [div_mul_cancel_left₀ hβ.ne', Real.sqrt_inv, Real.sqrt_sq hpos.le]
    have hdiff : (√(u ^ 2 + 1) - u) * (u + √(u ^ 2 + 1)) = 1 := by
      have hsq : √(u ^ 2 + 1) ^ 2 = u ^ 2 + 1 := Real.sq_sqrt (by positivity)
      linear_combination hsq
    exact inv_eq_of_mul_eq_one_left hdiff
  rw [h1, h2]
  dsimp [u]
  field_simp
  ring

private lemma birnbaumSaundersArg_strictMonoOn {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    StrictMonoOn (fun t : ℝ ↦ (√(t / β) - √(β / t)) / α) (Ioi 0) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  have hs1 : √(x₁ / β) < √(x₂ / β) :=
    Real.sqrt_lt_sqrt (div_pos hx₁ hβ).le (div_lt_div_of_pos_right hlt hβ)
  have hs2 : √(β / x₂) < √(β / x₁) :=
    Real.sqrt_lt_sqrt (div_pos hβ hx₂).le (div_lt_div_of_pos_left hβ hx₁ hlt)
  exact div_lt_div_of_pos_right (sub_lt_sub hs1 hs2) hα

/-- **Gaussian-transformation representation.** For `0 < α` and `0 < β`,
`birnbaumSaundersMeasure α β` is the pushforward of the standard Gaussian `gaussianReal 0 1`
under `z ↦ β * (α * z / 2 + √((α * z / 2) ^ 2 + 1)) ^ 2`. -/
theorem birnbaumSaundersMeasure_eq_map_gaussianReal (hα : 0 < α) (hβ : 0 < β) :
    (gaussianReal 0 1).map (fun z : ℝ ↦ β * (α * z / 2 + √((α * z / 2) ^ 2 + 1)) ^ 2) =
      birnbaumSaundersMeasure α β := by
  let _ : IsProbabilityMeasure (birnbaumSaundersMeasure α β) :=
    isProbabilityMeasure_birnbaumSaundersMeasure hα hβ
  let φ : ℝ → ℝ := fun z ↦ β * (α * z / 2 + √((α * z / 2) ^ 2 + 1)) ^ 2
  let ψ : ℝ → ℝ := fun t ↦ (√(t / β) - √(β / t)) / α
  have hφ_meas : Measurable φ := by fun_prop
  let _ : IsProbabilityMeasure ((gaussianReal 0 1).map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ_meas.aemeasurable).mpr inferInstance
  apply Measure.eq_of_cdf
  ext y
  rw [Measure.cdf_map _ _ hφ_meas.aemeasurable, cdf_birnbaumSaundersMeasure_eq hα hβ]
  by_cases hy : 0 < y
  · have hpre : φ ⁻¹' Iic y = Iic (ψ y) := by
      ext z
      simp only [mem_preimage, mem_Iic]
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · rw [← birnbaumSaundersTransform_left_inv hα hβ z]
        exact (birnbaumSaundersArg_strictMonoOn hα hβ).monotoneOn
          (birnbaumSaundersTransform_pos α hβ z) hy hz
      · by_contra hlt
        push Not at hlt
        have hψ : ψ y < ψ (φ z) := (birnbaumSaundersArg_strictMonoOn hα hβ) hy
          (birnbaumSaundersTransform_pos α hβ z) hlt
        change ψ y < (√((β * (α * z / 2 + √((α * z / 2) ^ 2 + 1)) ^ 2) / β) -
          √(β / (β * (α * z / 2 + √((α * z / 2) ^ 2 + 1)) ^ 2))) / α at hψ
        rw [birnbaumSaundersTransform_left_inv hα hβ z] at hψ
        exact hψ.not_ge hz
    rw [ite_eq_left hy, hpre, ← cdf_eq_real]
  · have hpre : φ ⁻¹' Iic y = ∅ :=
      eq_empty_of_forall_notMem fun z hz ↦
        (not_lt.mpr hz) ((not_lt.mp hy).trans_lt (birnbaumSaundersTransform_pos α hβ z))
    rw [ite_eq_right hy, hpre, measureReal_empty]

private lemma integral_odd_gaussianReal_zero_one {g : ℝ → ℝ}
    (hg_int : Integrable g (gaussianReal 0 1)) (hg_odd : ∀ z : ℝ, g (-z) = -g z) :
    ∫ z, g z ∂gaussianReal 0 1 = 0 := by
  have hneg : (∫ z, g z ∂gaussianReal 0 1) = -(∫ z, g z ∂gaussianReal 0 1) := by
    calc ∫ z, g z ∂gaussianReal 0 1
        = ∫ z, g z ∂(gaussianReal 0 1).map (fun z : ℝ ↦ -z) := by
          simpa using congrArg (∫ z, g z ∂·) (gaussianReal_map_neg (μ := 0) (v := 1)).symm
      _ = ∫ z, g (-z) ∂gaussianReal 0 1 :=
          integral_map measurable_neg.aemeasurable
            (by simpa [gaussianReal_map_neg] using hg_int.aestronglyMeasurable)
      _ = ∫ z, -g z ∂gaussianReal 0 1 :=
          integral_congr_ae (ae_of_all _ hg_odd)
      _ = -(∫ z, g z ∂gaussianReal 0 1) := integral_neg g
  linarith

private lemma sqrt_birnbaumSaunders_le (α z : ℝ) :
    √((α * z / 2) ^ 2 + 1) ≤ |α| / 2 * |z| + 1 := by
  calc √((α * z / 2) ^ 2 + 1)
      ≤ √((|α| / 2 * |z| + 1) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        have hsq : (α * z / 2) ^ 2 = (|α| / 2 * |z|) ^ 2 := by
          rw [← sq_abs (α * z / 2), abs_div, abs_mul, abs_two]
          ring
        nlinarith [abs_nonneg α, abs_nonneg z]
    _ = |α| / 2 * |z| + 1 := Real.sqrt_sq (by positivity)

private lemma integrable_odd_bs_term (α β : ℝ) :
    Integrable (fun z : ℝ ↦ (α * β * z) * √((α * z / 2) ^ 2 + 1)) (gaussianReal 0 1) := by
  have hbound : Integrable (fun z : ℝ ↦ |α * β| * (|α| / 2 * z ^ 2 + |z|))
      (gaussianReal 0 1) :=
    (((TauCeti.integrable_pow_gaussianReal 0 1 2).const_mul (|α| / 2)).add
      (integrable_abs_gaussianReal 0 1)).const_mul |α * β|
  refine hbound.mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
  calc |α * β| * |z| * √((α * z / 2) ^ 2 + 1)
      ≤ |α * β| * |z| * (|α| / 2 * |z| + 1) :=
        mul_le_mul_of_nonneg_left (sqrt_birnbaumSaunders_le α z) (by positivity)
    _ = |α * β| * (|α| / 2 * z ^ 2 + |z|) := by
        rw [← sq_abs z]
        ring

/-- **Mean of the Birnbaum–Saunders distribution.** For `0 < α` and `0 < β`,
`∫ x, x ∂birnbaumSaundersMeasure α β = β * (1 + α ^ 2 / 2)`. -/
theorem integral_id_birnbaumSaundersMeasure (hα : 0 < α) (hβ : 0 < β) :
    ∫ x, x ∂birnbaumSaundersMeasure α β = β * (1 + α ^ 2 / 2) := by
  rw [← birnbaumSaundersMeasure_eq_map_gaussianReal hα hβ,
    integral_map (by fun_prop) (by fun_prop)]
  have hdecomp : (fun z : ℝ ↦ β * (α * z / 2 + √((α * z / 2) ^ 2 + 1)) ^ 2) =
      fun z ↦ (β + β * α ^ 2 / 2 * z ^ 2) + (α * β * z) * √((α * z / 2) ^ 2 + 1) := by
    ext z
    have hsq : √((α * z / 2) ^ 2 + 1) ^ 2 = (α * z / 2) ^ 2 + 1 := Real.sq_sqrt (by positivity)
    linear_combination β * hsq
  have heven_int : Integrable (fun z : ℝ ↦ β + β * α ^ 2 / 2 * z ^ 2) (gaussianReal 0 1) :=
    (integrable_const β).add ((TauCeti.integrable_pow_gaussianReal 0 1 2).const_mul _)
  have hodd_zero : ∫ z, (α * β * z) * √((α * z / 2) ^ 2 + 1) ∂gaussianReal 0 1 = 0 :=
    integral_odd_gaussianReal_zero_one (integrable_odd_bs_term α β) fun z ↦ by
      rw [mul_neg α z, neg_div, neg_sq, mul_neg, neg_mul]
  rw [hdecomp, integral_add heven_int (integrable_odd_bs_term α β), hodd_zero, add_zero,
    integral_add (integrable_const β) ((TauCeti.integrable_pow_gaussianReal 0 1 2).const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_sq_gaussianReal 0 1]
  simp only [NNReal.coe_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  ring

/-- **Variance of the Birnbaum–Saunders distribution.** For `0 < α` and `0 < β`,
`Var[id; birnbaumSaundersMeasure α β] = (α * β) ^ 2 * (1 + 5 * α ^ 2 / 4)`. -/
theorem variance_id_birnbaumSaundersMeasure (hα : 0 < α) (hβ : 0 < β) :
    Var[id; birnbaumSaundersMeasure α β] = (α * β) ^ 2 * (1 + 5 * α ^ 2 / 4) := by
  let _ : IsProbabilityMeasure (birnbaumSaundersMeasure α β) :=
    isProbabilityMeasure_birnbaumSaundersMeasure hα hβ
  let φ : ℝ → ℝ := fun z ↦ β * (α * z / 2 + √((α * z / 2) ^ 2 + 1)) ^ 2
  let A : ℝ → ℝ := fun z ↦ β + β * α ^ 2 / 2 * z ^ 2
  let B : ℝ → ℝ := fun z ↦ (α * β * z) * √((α * z / 2) ^ 2 + 1)
  have hsq_decomp : (fun z : ℝ ↦ φ z ^ 2) =
      fun z ↦ (β ^ 2 + 2 * β ^ 2 * α ^ 2 * z ^ 2 + β ^ 2 * α ^ 4 / 2 * z ^ 4) +
        2 * A z * B z := by
    ext z
    have hsq : √((α * z / 2) ^ 2 + 1) ^ 2 = (α * z / 2) ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have hAB : φ z = A z + B z := by dsimp [φ, A, B]; linear_combination β * hsq
    rw [hAB]
    dsimp [A, B]
    linear_combination (α * β * z) ^ 2 * hsq
  have heven2 : Integrable
      (fun z : ℝ ↦ β ^ 2 + 2 * β ^ 2 * α ^ 2 * z ^ 2 + β ^ 2 * α ^ 4 / 2 * z ^ 4)
      (gaussianReal 0 1) :=
    ((integrable_const _).add ((TauCeti.integrable_pow_gaussianReal 0 1 2).const_mul _)).add
      ((TauCeti.integrable_pow_gaussianReal 0 1 4).const_mul _)
  have hodd2 : Integrable (fun z : ℝ ↦ 2 * A z * B z) (gaussianReal 0 1) := by
    have habs3 : Integrable (fun z : ℝ ↦ |z| ^ 3) (gaussianReal 0 1) :=
      (TauCeti.integrable_pow_gaussianReal 0 1 3).abs.congr
        (ae_of_all _ fun z ↦ abs_pow z 3)
    have hbound : Integrable
        (fun z : ℝ ↦ (2 * |β| * |α * β|) *
          ((|α| ^ 3 / 4) * z ^ 4 + (α ^ 2 / 2) * |z| ^ 3 + (|α| / 2) * z ^ 2 + |z|))
        (gaussianReal 0 1) :=
      (((((TauCeti.integrable_pow_gaussianReal 0 1 4).const_mul (|α| ^ 3 / 4)).add
        (habs3.const_mul (α ^ 2 / 2))).add
        ((TauCeti.integrable_pow_gaussianReal 0 1 2).const_mul (|α| / 2))).add
        (integrable_abs_gaussianReal 0 1)).const_mul (2 * |β| * |α * β|)
    refine hbound.mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
    have hA : |A z| ≤ |β| * (1 + α ^ 2 / 2 * z ^ 2) := by
      dsimp [A]
      rw [show β + β * α ^ 2 / 2 * z ^ 2 = β * (1 + α ^ 2 / 2 * z ^ 2) by ring, abs_mul,
        abs_of_pos (by positivity : 0 < 1 + α ^ 2 / 2 * z ^ 2)]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
    dsimp [B]
    rw [abs_mul, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
    calc 2 * |A z| * (|α * β| * |z| * √((α * z / 2) ^ 2 + 1))
        ≤ 2 * (|β| * (1 + α ^ 2 / 2 * z ^ 2)) *
            (|α * β| * |z| * (|α| / 2 * |z| + 1)) := by
          have := sqrt_birnbaumSaunders_le α z
          gcongr
      _ = (2 * |β| * |α * β|) *
            ((|α| ^ 3 / 4) * z ^ 4 + (α ^ 2 / 2) * |z| ^ 3 + (|α| / 2) * z ^ 2 + |z|) := by
          have hz4 : z ^ 4 = |z| ^ 4 := by rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, ← sq_abs z]; ring
          rw [← sq_abs α, ← sq_abs z, hz4]
          ring
  have hmem2 : MemLp id 2 (birnbaumSaundersMeasure α β) := by
    rw [← birnbaumSaundersMeasure_eq_map_gaussianReal hα hβ,
      memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop),
      memLp_two_iff_integrable_sq (by fun_prop)]
    change Integrable (fun z : ℝ ↦ φ z ^ 2) (gaussianReal 0 1)
    rw [hsq_decomp]
    exact heven2.add hodd2
  rw [variance_eq_sub hmem2]
  simp only [Pi.pow_apply, id_eq]
  rw [integral_id_birnbaumSaundersMeasure hα hβ]
  have hint_sq : ∫ x, x ^ 2 ∂birnbaumSaundersMeasure α β =
      β ^ 2 * (1 + 2 * α ^ 2 + 3 / 2 * α ^ 4) := by
    rw [← birnbaumSaundersMeasure_eq_map_gaussianReal hα hβ,
      integral_map (by fun_prop) (by fun_prop)]
    change ∫ z, φ z ^ 2 ∂gaussianReal 0 1 = _
    rw [hsq_decomp, integral_add heven2 hodd2]
    have hodd2_zero : ∫ z, 2 * A z * B z ∂gaussianReal 0 1 = 0 :=
      integral_odd_gaussianReal_zero_one hodd2 fun z ↦ by
        dsimp [A, B]
        rw [neg_sq, mul_neg α z, neg_div, neg_sq, mul_neg, neg_mul, mul_neg]
    have h4 : ∫ z : ℝ, z ^ 4 ∂gaussianReal 0 1 = 3 := by
      simpa using integral_sub_pow_four_gaussianReal 0 1
    rw [hodd2_zero, add_zero,
      integral_add (f := fun z : ℝ ↦ β ^ 2 + 2 * β ^ 2 * α ^ 2 * z ^ 2)
        ((integrable_const _).add ((TauCeti.integrable_pow_gaussianReal 0 1 2).const_mul _))
        ((TauCeti.integrable_pow_gaussianReal 0 1 4).const_mul _),
      integral_add (f := fun _ : ℝ ↦ β ^ 2) (integrable_const _)
        ((TauCeti.integrable_pow_gaussianReal 0 1 2).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      integral_sq_gaussianReal 0 1, h4]
    simp only [NNReal.coe_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    ring
  rw [hint_sq]
  ring

/-! ### Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness: `birnbaumSaundersMeasure 1 1` is a probability measure. -/
theorem isProbabilityMeasure_birnbaumSaundersMeasure_one_one :
    IsProbabilityMeasure (birnbaumSaundersMeasure 1 1) :=
  isProbabilityMeasure_birnbaumSaundersMeasure one_pos one_pos

/-- Sharpness witness: neither shape `α = 0` nor scale `β = 0` yields a probability measure. -/
theorem not_isProbabilityMeasure_birnbaumSaundersMeasure_zero :
    ¬ IsProbabilityMeasure (birnbaumSaundersMeasure 0 1) ∧
      ¬ IsProbabilityMeasure (birnbaumSaundersMeasure 1 0) := by
  simp

end ProbabilityTheory
