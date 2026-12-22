module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import TauCeti.Probability.Distributions.InverseGamma.Basic

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.InverseGamma.Moments

/-!
# The Generalized Inverse Gaussian Distribution and Parameter Duality

This module develops the three-parameter generalized inverse Gaussian (GIG) distribution
`ProbabilityTheory.gigMeasure q a b` on `ℝ`, normalized by Macdonald's modified Bessel function of
the second kind `Real.besselK`, together with parameter reciprocity duality, real-power moments,
sharp integrability boundaries, strict global unimodality of
`TauCeti.Probability.inverseGammaPDFReal` and `ProbabilityTheory.gigPDFReal`, and the empty-graph
diagonal power-exponential kernel.

## Main declarations

* `ProbabilityTheory.gigKernel`, `ProbabilityTheory.gigNormConst`, `ProbabilityTheory.gigPDFReal`,
  `ProbabilityTheory.gigPDF`, `ProbabilityTheory.gigMeasure`: GIG kernel, Bessel-$K$ normalizing
  constant `2 * (b / a) ^ (q / 2) * Real.besselK q √(a * b)`, densities, and law.
* `ProbabilityTheory.integrableOn_gigKernel_Ioi`, `ProbabilityTheory.integral_gigKernel_Ioi`,
  `ProbabilityTheory.isProbabilityMeasure_gigMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_gigMeasure_iff`,
  `ProbabilityTheory.hasPDF_of_hasLaw_gigMeasure`,
  `ProbabilityTheory.pdf_eq_gigPDF_of_hasLaw_gigMeasure`,
  `ProbabilityTheory.rnDeriv_gigMeasure`, `ProbabilityTheory.measurable_gigMeasure`: Basset
  normalization, probability characterization, density interface, and joint measurability.
* `ProbabilityTheory.not_integrableOn_gigKernel_Ioi_of_nonpos_left`,
  `ProbabilityTheory.not_integrableOn_gigKernel_Ioi_of_nonpos_right`,
  `ProbabilityTheory.not_integrableOn_gigKernel_Ioi_of_neg_left`,
  `ProbabilityTheory.not_integrableOn_gigKernel_Ioi_of_neg_right`,
  `ProbabilityTheory.integrableOn_gigKernel_Ioi_iff`: boundary non-integrability witnesses and
  complete `iff` characterization of `IntegrableOn (gigKernel q a b) (Ioi 0)`.
* `ProbabilityTheory.map_inv_gigMeasure`, `ProbabilityTheory.integrable_rpow_gigMeasure`,
  `ProbabilityTheory.integral_rpow_gigMeasure`, `ProbabilityTheory.integral_id_gigMeasure`,
  `ProbabilityTheory.integral_inv_gigMeasure`: reciprocity duality `X⁻¹ ~ GIG(-q, b, a)` and
  real-power moments.
* `TauCeti.Probability.isMaxOn_inverseGammaPDFReal_Ioi`,
  `TauCeti.Probability.inverseGammaPDFReal_lt_mode`,
  `TauCeti.Probability.mode_lt_integral_id_inverseGammaMeasure`,
  `ProbabilityTheory.gigMode`, `ProbabilityTheory.isMaxOn_gigPDFReal_Ioi`,
  `ProbabilityTheory.gigPDFReal_lt_mode`: strict global unimodality of inverse-gamma and GIG laws.
* `ProbabilityTheory.giwDiagPowerExpKernel`,
  `ProbabilityTheory.integrableOn_giwDiagPowerExpKernel_Ioi_iff`,
  `ProbabilityTheory.integral_giwDiagPowerExpKernel_Ioi`,
  `ProbabilityTheory.gigNormConst_one_half_two_two`,
  `ProbabilityTheory.gigMeasure_one_half_two_two_ne_neg`: diagonal power-exponential threshold and
  nontrivial concrete witnesses.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace ProbabilityTheory

/-! ### Kernel, normalizing constant, density, and measure -/

/-- Unnormalized generalized inverse Gaussian kernel on `ℝ`, vanishing outside `(0, ∞)`. -/
def gigKernel (q a b x : ℝ) : ℝ :=
  if 0 < x then x ^ (q - 1) * Real.exp (-(a * x + b / x) / 2) else 0

theorem gigKernel_def (q a b x : ℝ) :
    gigKernel q a b x = if 0 < x then x ^ (q - 1) * Real.exp (-(a * x + b / x) / 2) else 0 := rfl

@[simp]
theorem gigKernel_of_pos (q a b : ℝ) {x : ℝ} (hx : 0 < x) :
    gigKernel q a b x = x ^ (q - 1) * Real.exp (-(a * x + b / x) / 2) := ite_eq_left hx

@[simp]
theorem gigKernel_of_nonpos (q a b : ℝ) {x : ℝ} (hx : x ≤ 0) : gigKernel q a b x = 0 :=
  ite_eq_right (not_lt.mpr hx)

/-- `gigKernel q a b x` is nonnegative everywhere. -/
theorem gigKernel_nonneg (q a b x : ℝ) : 0 ≤ gigKernel q a b x := by
  rcases le_or_gt x 0 with hx | hx
  · simp [hx]
  · rw [gigKernel_of_pos q a b hx]; positivity

/-- `gigKernel q a b x` is strictly positive for `0 < x`. -/
theorem gigKernel_pos (q a b : ℝ) {x : ℝ} (hx : 0 < x) : 0 < gigKernel q a b x := by
  rw [gigKernel_of_pos q a b hx]; positivity

@[fun_prop]
theorem measurable_uncurry_gigKernel :
    Measurable fun p : (ℝ × ℝ × ℝ) × ℝ ↦ gigKernel p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  simp_rw [gigKernel_def]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) (by fun_prop)
    measurable_const

@[fun_prop]
theorem measurable_gigKernel (q a b : ℝ) : Measurable (gigKernel q a b) :=
  measurable_uncurry_gigKernel.comp (measurable_prodMk_left (x := (q, a, b)))

/-- Normalizing constant `2 * (b / a) ^ (q / 2) * K_q(√(a * b))` of the GIG distribution. -/
def gigNormConst (q a b : ℝ) : ℝ :=
  2 * (b / a) ^ (q / 2) * Real.besselK q (Real.sqrt (a * b))

theorem gigNormConst_def (q a b : ℝ) :
    gigNormConst q a b = 2 * (b / a) ^ (q / 2) * Real.besselK q (Real.sqrt (a * b)) := rfl

/-- Alternative form of `gigNormConst q a b` with `(a / b) ^ (-q / 2)` for `0 < a` and `0 < b`. -/
theorem gigNormConst_eq_div_neg {q a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    gigNormConst q a b = 2 * (a / b) ^ (-q / 2) * Real.besselK q (Real.sqrt (a * b)) := by
  rw [gigNormConst_def, show (b / a) ^ (q / 2) = (a / b) ^ (-q / 2) by
    rw [show -q / 2 = -(q / 2) by ring, Real.rpow_neg (div_pos ha hb).le,
      ← Real.inv_rpow (div_pos ha hb).le, inv_div]]

/-- Parameter reciprocity `gigNormConst (-q) b a = gigNormConst q a b` for `0 < a` and `0 < b`. -/
theorem gigNormConst_neg_swap {q a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    gigNormConst (-q) b a = gigNormConst q a b := by
  rw [gigNormConst_eq_div_neg hb ha, show - -q / 2 = q / 2 by ring, mul_comm b a,
    Real.besselK_neg_left, gigNormConst_def]

/-- Strict positivity of `gigNormConst q a b` for `0 < a` and `0 < b`. -/
theorem gigNormConst_pos (q : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < gigNormConst q a b := by
  rw [gigNormConst_def]
  exact mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos (div_pos hb ha) _))
    (Real.besselK_pos q (Real.sqrt_pos.mpr (mul_pos ha hb)))

private lemma measurable_uncurry_besselK : Measurable fun p : ℝ × ℝ ↦ Real.besselK p.1 p.2 := by
  simp_rw [Real.besselK_def]
  exact (show Continuous fun q : (ℝ × ℝ) × ℝ ↦
      Real.exp (-q.1.2 * Real.cosh q.2) * Real.cosh (q.1.1 * q.2) by fun_prop)
    |>.stronglyMeasurable.integral_prod_right.measurable

@[fun_prop]
theorem measurable_uncurry_gigNormConst :
    Measurable fun p : ℝ × ℝ × ℝ ↦ gigNormConst p.1 p.2.1 p.2.2 := by
  simp_rw [gigNormConst_def]
  exact (measurable_const.mul (by fun_prop)).mul
    (measurable_uncurry_besselK.comp (measurable_fst.prodMk (by fun_prop)))

/-- Real-valued generalized inverse Gaussian PDF, vanishing unless `0 < a`, `0 < b`, and `0 < x`. -/
def gigPDFReal (q a b x : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b ∧ 0 < x then gigKernel q a b x / gigNormConst q a b else 0

/-- `ℝ≥0∞`-valued generalized inverse Gaussian PDF. -/
def gigPDF (q a b x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (gigPDFReal q a b x)

/-- Generalized inverse Gaussian measure on `ℝ`, totalized to `0` unless `0 < a ∧ 0 < b`. -/
def gigMeasure (q a b : ℝ) : Measure ℝ := volume.withDensity (gigPDF q a b)

theorem gigPDFReal_def (q a b x : ℝ) :
    gigPDFReal q a b x =
      if 0 < a ∧ 0 < b ∧ 0 < x then gigKernel q a b x / gigNormConst q a b else 0 := rfl

theorem gigPDF_eq_ofReal (q a b x : ℝ) : gigPDF q a b x = ENNReal.ofReal (gigPDFReal q a b x) :=
  rfl

theorem gigMeasure_eq_withDensity (q a b : ℝ) :
    gigMeasure q a b = volume.withDensity (gigPDF q a b) := rfl

/-- Quotient form of `gigPDFReal q a b x` in terms of `gigKernel` for positive parameters/point. -/
theorem gigPDFReal_eq_div_of_pos (q : ℝ) {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    gigPDFReal q a b x = gigKernel q a b x / gigNormConst q a b := ite_eq_left ⟨ha, hb, hx⟩

@[simp]
theorem gigPDFReal_of_pos (q : ℝ) {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    gigPDFReal q a b x =
      x ^ (q - 1) * Real.exp (-(a * x + b / x) / 2) / gigNormConst q a b := by
  rw [gigPDFReal_eq_div_of_pos q ha hb hx, gigKernel_of_pos q a b hx]

@[simp]
theorem gigPDFReal_of_nonpos (q a b : ℝ) {x : ℝ} (hx : x ≤ 0) : gigPDFReal q a b x = 0 :=
  ite_eq_right fun h ↦ (not_lt.mpr hx) h.2.2

@[simp]
theorem gigPDFReal_of_not_pos (q : ℝ) {a b : ℝ} (h : ¬ (0 < a ∧ 0 < b)) (x : ℝ) :
    gigPDFReal q a b x = 0 := ite_eq_right fun hx ↦ h ⟨hx.1, hx.2.1⟩

/-- `gigPDFReal q a b x` is nonnegative everywhere. -/
theorem gigPDFReal_nonneg (q a b x : ℝ) : 0 ≤ gigPDFReal q a b x := by
  rw [gigPDFReal_def]
  split_ifs with h
  · exact div_nonneg (gigKernel_nonneg q a b x) (gigNormConst_pos q h.1 h.2.1).le
  · exact le_rfl

/-- `gigPDFReal q a b x` is strictly positive for positive parameters and a positive point. -/
theorem gigPDFReal_pos (q : ℝ) {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    0 < gigPDFReal q a b x := by
  rw [gigPDFReal_eq_div_of_pos q ha hb hx]
  exact div_pos (gigKernel_pos q a b hx) (gigNormConst_pos q ha hb)

@[simp]
theorem gigPDF_of_pos (q : ℝ) {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    gigPDF q a b x = ENNReal.ofReal
      (x ^ (q - 1) * Real.exp (-(a * x + b / x) / 2) / gigNormConst q a b) := by
  rw [gigPDF_eq_ofReal, gigPDFReal_of_pos q ha hb hx]

@[simp]
theorem gigPDF_of_nonpos (q a b : ℝ) {x : ℝ} (hx : x ≤ 0) : gigPDF q a b x = 0 := by
  rw [gigPDF_eq_ofReal, gigPDFReal_of_nonpos q a b hx, ENNReal.ofReal_zero]

@[simp]
theorem gigPDF_of_not_pos (q : ℝ) {a b : ℝ} (h : ¬ (0 < a ∧ 0 < b)) (x : ℝ) :
    gigPDF q a b x = 0 := by
  rw [gigPDF_eq_ofReal, gigPDFReal_of_not_pos q h x, ENNReal.ofReal_zero]

@[simp]
theorem toReal_gigPDF (q a b x : ℝ) : (gigPDF q a b x).toReal = gigPDFReal q a b x :=
  ENNReal.toReal_ofReal (gigPDFReal_nonneg q a b x)

@[fun_prop]
theorem measurable_uncurry_gigPDFReal :
    Measurable fun p : (ℝ × ℝ × ℝ) × ℝ ↦ gigPDFReal p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  simp_rw [gigPDFReal_def]
  refine Measurable.ite ?_ (measurable_uncurry_gigKernel.div
    (measurable_uncurry_gigNormConst.comp measurable_fst)) measurable_const
  have hz : Measurable fun _ : (ℝ × ℝ × ℝ) × ℝ ↦ (0 : ℝ) := measurable_const
  exact (measurableSet_lt hz measurable_fst.snd.fst).inter
    ((measurableSet_lt hz measurable_fst.snd.snd).inter (measurableSet_lt hz measurable_snd))

@[fun_prop]
theorem measurable_uncurry_gigPDF :
    Measurable fun p : (ℝ × ℝ × ℝ) × ℝ ↦ gigPDF p.1.1 p.1.2.1 p.1.2.2 p.2 :=
  measurable_uncurry_gigPDFReal.ennreal_ofReal

@[fun_prop]
theorem measurable_gigPDFReal (q a b : ℝ) : Measurable (gigPDFReal q a b) :=
  measurable_uncurry_gigPDFReal.comp (measurable_prodMk_left (x := (q, a, b)))

@[fun_prop]
theorem measurable_gigPDF (q a b : ℝ) : Measurable (gigPDF q a b) :=
  (measurable_gigPDFReal q a b).ennreal_ofReal

@[simp]
theorem gigMeasure_of_not_pos (q : ℝ) {a b : ℝ} (h : ¬ (0 < a ∧ 0 < b)) :
    gigMeasure q a b = 0 := by
  rw [gigMeasure_eq_withDensity, show gigPDF q a b = 0 from funext (gigPDF_of_not_pos q h),
    withDensity_zero]

@[simp]
theorem gigMeasure_Iic_zero (q a b : ℝ) : gigMeasure q a b (Iic 0) = 0 := by
  rw [gigMeasure_eq_withDensity, withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr_fun measurableSet_Iic fun x hx ↦ gigPDF_of_nonpos q a b hx, lintegral_zero]

/-- Samples from `gigMeasure q a b` are almost surely strictly positive for all parameters. -/
theorem ae_pos_gigMeasure (q a b : ℝ) : ∀ᵐ x ∂gigMeasure q a b, 0 < x := by
  rw [ae_iff]; simpa only [not_lt, ← Iic_def] using gigMeasure_Iic_zero q a b

/-- `gigMeasure q a b` equals its density against Lebesgue measure restricted to `(0, ∞)`. -/
theorem gigMeasure_eq_withDensity_restrict_Ioi (q a b : ℝ) :
    gigMeasure q a b = (volume.restrict (Ioi (0 : ℝ))).withDensity (gigPDF q a b) := by
  rw [← restrict_withDensity measurableSet_Ioi, ← gigMeasure_eq_withDensity,
    Measure.restrict_eq_self_of_ae_mem (ae_pos_gigMeasure q a b)]

/-! ### Integrability, Basset normalization, probability mass, and density bridges -/

private lemma mul_gigKernel_mul_sqrt_div (q : ℝ) {a b u : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) :
    Real.sqrt (b / a) * gigKernel q a b (Real.sqrt (b / a) * u) =
      (b / a) ^ (q / 2) * (u ^ (q - 1) * Real.exp (-(Real.sqrt (a * b) / 2) * (u + u⁻¹))) := by
  set c := Real.sqrt (b / a); set ω := Real.sqrt (a * b)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hb ha)
  have hac : a * c = ω := by
    rw [← Real.sqrt_sq ha.le]; dsimp only [c, ω]
    rw [← Real.sqrt_mul (sq_nonneg a)]; congr 1; field_simp
  have hbc : b / c = ω := by
    rw [div_eq_iff hc.ne']; dsimp only [c, ω]
    rw [← Real.sqrt_mul (mul_nonneg ha.le hb.le),
      show a * b * (b / a) = b ^ 2 by field_simp, Real.sqrt_sq hb.le]
  have hpow : c * c ^ (q - 1) = (b / a) ^ (q / 2) := by
    nth_rw 1 [← Real.rpow_one c]
    rw [← Real.rpow_add hc, show 1 + (q - 1) = q by ring]; dsimp only [c]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (div_pos hb ha).le, show (1 / 2 : ℝ) * q = q / 2 by ring]
  have hexp : -(a * (c * u) + b / (c * u)) / 2 = -(ω / 2) * (u + u⁻¹) := by
    rw [show a * (c * u) + b / (c * u) = (a * c) * u + (b / c) * u⁻¹ by ring, hac, hbc]; ring
  rw [gigKernel_of_pos q a b (mul_pos hc hu), Real.mul_rpow hc.le hu.le, hexp]
  linear_combination (u ^ (q - 1) * Real.exp (-(ω / 2) * (u + u⁻¹))) * hpow

/-- For `0 < a` and `0 < b`, `gigKernel q a b` is integrable on `(0, ∞)`. -/
theorem integrableOn_gigKernel_Ioi (q : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (gigKernel q a b) (Ioi 0) := by
  set c := Real.sqrt (b / a)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hb ha)
  have hω : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
  have himg : (fun u : ℝ ↦ c * u) '' Ioi 0 = Ioi 0 := by
    ext x; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ mul_pos hc hu,
      fun hx ↦ ⟨x / c, div_pos hx hc, mul_div_cancel₀ x hc.ne'⟩⟩
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun u _ ↦ ((hasDerivAt_id' u).const_mul c).hasDerivWithinAt)
    ((mul_right_injective₀ hc.ne').injOn)]
  refine IntegrableOn.congr_fun
    ((Real.integrableOn_bassetMacdonald q hω).const_mul ((b / a) ^ (q / 2)))
    (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
  rw [smul_eq_mul, mul_one, abs_of_pos hc]; exact (mul_gigKernel_mul_sqrt_div q ha hb hu).symm

/-- **Basset normalization**: for `0 < a` and `0 < b`, the GIG kernel integrates to
`gigNormConst q a b = 2 * (b / a) ^ (q / 2) * Real.besselK q √(a * b)` on `(0, ∞)`. -/
theorem integral_gigKernel_Ioi (q : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in Ioi (0 : ℝ), gigKernel q a b x = gigNormConst q a b := by
  have hc : 0 < Real.sqrt (b / a) := Real.sqrt_pos.mpr (div_pos hb ha)
  have hω : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hsub := integral_comp_mul_left_Ioi' (gigKernel q a b) 0 hc
  rw [mul_zero, smul_eq_mul, ← integral_const_mul] at hsub
  rw [← hsub, setIntegral_congr_fun measurableSet_Ioi
    (fun u hu ↦ mul_gigKernel_mul_sqrt_div q ha hb hu), integral_const_mul,
    gigNormConst_def, Real.besselK_eq_basset_integral q hω]; ring

private lemma integrable_of_eq_zero_nonpos {f g : ℝ → ℝ} (h0 : ∀ x ≤ 0, f x = 0)
    (hg : IntegrableOn g (Ioi 0)) (heq : EqOn g f (Ioi 0)) : Integrable f := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact (integrableOn_zero.congr_fun (fun x hx ↦ (h0 x hx).symm) measurableSet_Iic).union
    (hg.congr_fun heq measurableSet_Ioi)

/-- The real GIG density is Lebesgue integrable on `ℝ` for all parameters. -/
theorem integrable_gigPDFReal (q a b : ℝ) : Integrable (gigPDFReal q a b) := by
  by_cases h : 0 < a ∧ 0 < b
  · exact integrable_of_eq_zero_nonpos (fun x hx ↦ gigPDFReal_of_nonpos q a b hx)
      ((integrableOn_gigKernel_Ioi q h.1 h.2).div_const (gigNormConst q a b))
      (fun x hx ↦ (gigPDFReal_eq_div_of_pos q h.1 h.2 hx).symm)
  · rw [funext (gigPDFReal_of_not_pos q h)]; exact integrable_zero _ _ _

/-- For `0 < a` and `0 < b`, the real GIG density integrates to `1` on `ℝ`. -/
theorem integral_gigPDFReal_eq_one (q : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x, gigPDFReal q a b x = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0)
    fun x hx ↦ gigPDFReal_of_nonpos q a b (not_lt.mp hx),
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ gigPDFReal_eq_div_of_pos q ha hb hx,
    integral_div, integral_gigKernel_Ioi q ha hb, div_self (gigNormConst_pos q ha hb).ne']

@[simp]
theorem lintegral_gigPDF_eq_one (q : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ x, gigPDF q a b x = 1 := by
  simp_rw [gigPDF_eq_ofReal]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gigPDFReal q a b)
    (ae_of_all _ (gigPDFReal_nonneg q a b)), integral_gigPDFReal_eq_one q ha hb, ENNReal.ofReal_one]

/-- Every generalized inverse Gaussian measure is finite, including the invalid zero branch. -/
instance (q a b : ℝ) : IsFiniteMeasure (gigMeasure q a b) := by
  rw [gigMeasure_eq_withDensity, funext (gigPDF_eq_ofReal q a b)]
  exact isFiniteMeasure_withDensity_ofReal (integrable_gigPDFReal q a b).hasFiniteIntegral

/-- Every generalized inverse Gaussian measure has null singletons. -/
instance (q a b : ℝ) : NullSingletonClass (gigMeasure q a b) := by
  rw [gigMeasure_eq_withDensity]; infer_instance

/-- For `0 < a` and `0 < b`, `gigMeasure q a b` is a probability measure. -/
theorem isProbabilityMeasure_gigMeasure (q : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (gigMeasure q a b) :=
  ⟨by rw [gigMeasure_eq_withDensity, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_gigPDF_eq_one q ha hb]⟩

@[simp]
theorem isProbabilityMeasure_gigMeasure_iff (q a b : ℝ) :
    IsProbabilityMeasure (gigMeasure q a b) ↔ 0 < a ∧ 0 < b := by
  refine ⟨fun h ↦ ?_, fun h ↦ isProbabilityMeasure_gigMeasure q h.1 h.2⟩
  by_contra hp
  have hu := h.measure_univ
  rw [gigMeasure_of_not_pos q hp] at hu
  simp at hu

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrability against `gigMeasure q a b` reduces to `gigPDFReal`-weighted Lebesgue
integrability for all parameters. -/
theorem integrable_gigMeasure_iff (q a b : ℝ) {g : ℝ → E} :
    Integrable g (gigMeasure q a b) ↔ Integrable fun x ↦ gigPDFReal q a b x • g x := by
  rw [gigMeasure_eq_withDensity, funext (gigPDF_eq_ofReal q a b)]
  exact TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
    (measurable_gigPDFReal q a b).aemeasurable (ae_of_all _ (gigPDFReal_nonneg q a b))

/-- Integration against `gigMeasure q a b` equals `gigPDFReal`-weighted Lebesgue integration. -/
theorem integral_gigMeasure_eq (q a b : ℝ) (g : ℝ → E) :
    ∫ x, g x ∂gigMeasure q a b = ∫ x, gigPDFReal q a b x • g x := by
  rw [gigMeasure_eq_withDensity, funext (gigPDF_eq_ofReal q a b)]
  exact TauCeti.MeasureTheory.integral_withDensity_ofReal
    (measurable_gigPDFReal q a b).aemeasurable (ae_of_all _ (gigPDFReal_nonneg q a b)) g

end Transfer

section RandomVariables

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {q a b : ℝ}

/-- A random variable distributed as `gigMeasure q a b` has a Lebesgue density. -/
theorem hasPDF_of_hasLaw_gigMeasure (hX : HasLaw X (gigMeasure q a b) P) : HasPDF X P volume :=
  HasLaw.hasPDF (by rwa [gigMeasure_eq_withDensity q a b] at hX)
    (measurable_gigPDF q a b).aemeasurable

/-- The Lebesgue density of a `gigMeasure q a b`-distributed random variable is `gigPDF q a b`. -/
theorem pdf_eq_gigPDF_of_hasLaw_gigMeasure (hX : HasLaw X (gigMeasure q a b) P) :
    pdf X P volume =ᵐ[volume] gigPDF q a b :=
  HasLaw.pdf_eq (by rwa [gigMeasure_eq_withDensity q a b] at hX)
    (measurable_gigPDF q a b).aemeasurable

end RandomVariables

/-- The Radon–Nikodym derivative of `gigMeasure q a b` with respect to Lebesgue measure. -/
theorem rnDeriv_gigMeasure (q a b : ℝ) :
    (gigMeasure q a b).rnDeriv volume =ᵐ[volume] gigPDF q a b :=
  Measure.rnDeriv_withDensity volume (measurable_gigPDF q a b)

/-- The generalized inverse Gaussian family is jointly measurable in `(q, a, b)`. -/
@[fun_prop]
theorem measurable_gigMeasure : Measurable fun p : ℝ × ℝ × ℝ ↦ gigMeasure p.1 p.2.1 p.2.2 :=
  measurable_withDensity (μ := volume) measurable_uncurry_gigPDF

/-! ### Boundary sharpness and sharp integrability characterization -/

private lemma abs_inv_deriv_mul_gigKernel (q a b : ℝ) {x : ℝ} (hx : 0 < x) :
    |-(x ^ 2)⁻¹| • gigKernel q a b x⁻¹ = gigKernel (-q) b a x := by
  rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hx)),
    gigKernel_of_pos q a b (inv_pos.mpr hx), gigKernel_of_pos (-q) b a hx]
  have hpow : (x ^ 2)⁻¹ * x⁻¹ ^ (q - 1) = x ^ (-q - 1) := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_neg hx.le, Real.inv_rpow hx.le,
      ← Real.rpow_neg hx.le, ← Real.rpow_add hx]; congr 1; norm_num; ring
  rw [show -(a * x⁻¹ + b / x⁻¹) / 2 = -(b * x + a / x) / 2 by
    rw [div_inv_eq_mul, div_eq_mul_inv]; ring, ← mul_assoc, hpow]

/-- Unconditional inversion symmetry of GIG kernel integrability on `(0, ∞)`. -/
theorem integrableOn_gigKernel_Ioi_iff_neg_swap (q a b : ℝ) :
    IntegrableOn (gigKernel q a b) (Ioi 0) ↔ IntegrableOn (gigKernel (-q) b a) (Ioi 0) := by
  have himg : Inv.inv '' Ioi (0 : ℝ) = Ioi 0 := by ext x; simp [Set.image_inv_eq_inv]
  calc IntegrableOn (gigKernel q a b) (Ioi 0)
      ↔ IntegrableOn (fun x : ℝ ↦ |-(x ^ 2)⁻¹| • gigKernel q a b x⁻¹) (Ioi 0) := by
        conv_lhs => rw [← himg]
        exact integrableOn_image_iff_integrableOn_abs_deriv_smul (g := gigKernel q a b)
          measurableSet_Ioi
          (fun x (hx : 0 < x) ↦ (hasDerivAt_inv hx.ne').hasDerivWithinAt) inv_injective.injOn
    _ ↔ IntegrableOn (gigKernel (-q) b a) (Ioi 0) :=
        integrableOn_congr_fun (fun x hx ↦ abs_inv_deriv_mul_gigKernel q a b hx) measurableSet_Ioi

private lemma div_le_one_of_abs_le {b x : ℝ} (hx : 0 < x) (hb : |b| ≤ x) : b / x ≤ 1 := by
  refine le_trans (le_abs_self _) ?_
  rw [abs_div, abs_of_pos hx]; exact (div_le_one hx).mpr hb

/-- Boundary non-integrability at `a ≤ 0` and `0 ≤ q`: the right tail dominates a positive
multiple of `x⁻¹` on `(max 1 |b|, ∞)`. -/
theorem not_integrableOn_gigKernel_Ioi_of_nonpos_left {q a b : ℝ} (ha : a ≤ 0) (hq : 0 ≤ q) :
    ¬ IntegrableOn (gigKernel q a b) (Ioi 0) := by
  intro hint
  set M := max (1 : ℝ) |b|
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 |b|)
  have hlow : IntegrableOn (fun x : ℝ ↦ Real.exp (-1 / 2) * x ^ (-1 : ℝ)) (Ioi M) := by
    refine (hint.mono_set (Ioi_subset_Ioi hMpos.le)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : M < x)
    have hx1 : 1 < x := lt_of_le_of_lt (le_max_left 1 |b|) hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx1
    have hbx := div_le_one_of_abs_le hx0 (le_trans (le_max_right 1 |b|) hx.le)
    have hax : a * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha hx0.le
    rw [Real.norm_of_nonneg (by positivity), gigKernel_of_pos q a b hx0, mul_comm]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith))
      (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (Real.rpow_nonneg hx0.le _)
  have hinv : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Ioi M) :=
    IntegrableOn.congr_fun (hlow.const_mul (Real.exp (-1 / 2))⁻¹) (fun x _ ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul]) measurableSet_Ioi
  rw [integrableOn_Ioi_rpow_iff hMpos] at hinv; linarith

/-- Dual boundary non-integrability at `b ≤ 0` and `q ≤ 0`. -/
theorem not_integrableOn_gigKernel_Ioi_of_nonpos_right {q a b : ℝ} (hb : b ≤ 0) (hq : q ≤ 0) :
    ¬ IntegrableOn (gigKernel q a b) (Ioi 0) := by
  rw [integrableOn_gigKernel_Ioi_iff_neg_swap]
  exact not_integrableOn_gigKernel_Ioi_of_nonpos_left hb (by linarith)

/-- Negative `a < 0` forces exponential blowup at `+∞` and non-integrability for all `q, b`. -/
theorem not_integrableOn_gigKernel_Ioi_of_neg_left {q a b : ℝ} (ha : a < 0) :
    ¬ IntegrableOn (gigKernel q a b) (Ioi 0) := by
  intro hint
  let c : ℝ := -a / 2
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((_root_.tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 - q) c (half_pos (neg_pos.mpr ha)))
      |>.eventually (eventually_le_nhds zero_lt_one))
  set M := max (max 1 |b|) R
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left 1 |b|) (le_max_left _ R))
  have hconst : IntegrableOn (fun _ : ℝ ↦ Real.exp (-1 / 2)) (Ioi M) := by
    refine (hint.mono_set (Ioi_subset_Ioi hMpos.le)).mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : M < x)
    have hx0 : 0 < x := lt_trans hMpos hx
    have hbx := div_le_one_of_abs_le hx0
      (le_trans (le_trans (le_max_right 1 |b|) (le_max_left _ R)) hx.le)
    have hpow_exp : 1 ≤ x ^ (q - 1) * Real.exp (c * x) := by
      have h1 : x ^ (1 - q) * Real.exp (-(c * x)) ≤ 1 := by
        simpa [neg_mul] using hR x (le_trans (le_max_right _ R) hx.le)
      have hinv := (one_le_inv₀ (by positivity : 0 < x ^ (1 - q) * Real.exp (-(c * x)))).mpr h1
      rwa [mul_inv, Real.exp_neg, inv_inv, ← Real.rpow_neg hx0.le,
        show -(1 - q) = q - 1 by ring] at hinv
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, gigKernel_of_pos q a b hx0,
      show -(a * x + b / x) / 2 = c * x + (-(b / x) / 2) by dsimp only [c]; ring,
      Real.exp_add, ← mul_assoc]
    simpa only [one_mul] using mul_le_mul hpow_exp (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_pos _).le (by positivity)
  have hfin : volume (Ioi M) < ⊤ :=
    ((integrableOn_const_iff (C := Real.exp (-1 / 2))).mp hconst).resolve_left
      (by simp [Real.exp_ne_zero])
  simp at hfin

/-- Negative `b < 0` forces exponential blowup at `0⁺` and non-integrability for all `q, a`. -/
theorem not_integrableOn_gigKernel_Ioi_of_neg_right {q a b : ℝ} (hb : b < 0) :
    ¬ IntegrableOn (gigKernel q a b) (Ioi 0) := by
  rw [integrableOn_gigKernel_Ioi_iff_neg_swap]
  exact not_integrableOn_gigKernel_Ioi_of_neg_left hb

/-- Concrete non-integrability witness at the left boundary `a = 0, b = 1, q = 1`. -/
theorem not_integrableOn_gigKernel_Ioi_zero_left : ¬ IntegrableOn (gigKernel 1 0 1) (Ioi 0) :=
  not_integrableOn_gigKernel_Ioi_of_nonpos_left le_rfl zero_le_one

/-- Concrete non-integrability witness at the right boundary `a = 1, b = 0, q = 0`. -/
theorem not_integrableOn_gigKernel_Ioi_zero_right : ¬ IntegrableOn (gigKernel 0 1 0) (Ioi 0) :=
  not_integrableOn_gigKernel_Ioi_of_nonpos_right le_rfl le_rfl

private lemma integrableOn_gigKernel_Ioi_gamma_edge {q a : ℝ} (ha : 0 < a) (hq : 0 < q) :
    IntegrableOn (gigKernel q a 0) (Ioi 0) := by
  have hg : IntegrableOn (fun x : ℝ ↦ x ^ (q - 1) * Real.exp (-(a / 2 * x))) (Ioi 0) := by
    simpa only [Real.rpow_one, neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := (1 : ℝ)) (s := q - 1) (b := a / 2) (by linarith) one_pos (half_pos ha)
  exact hg.congr_fun (fun x hx ↦ by
    rw [gigKernel_of_pos q a 0 hx, zero_div, add_zero, show -(a * x) / 2 = -(a / 2 * x) by ring])
    measurableSet_Ioi

/-- **Sharp integrability classification** for `gigKernel q a b` on `(0, ∞)`, including the Gamma
(`b = 0, q > 0`) and inverse-Gamma (`a = 0, q < 0`) boundary faces. -/
theorem integrableOn_gigKernel_Ioi_iff (q a b : ℝ) :
    IntegrableOn (gigKernel q a b) (Ioi 0) ↔
      (0 < a ∧ 0 < b) ∨ (a = 0 ∧ 0 < b ∧ q < 0) ∨ (0 < a ∧ b = 0 ∧ 0 < q) := by
  constructor
  · intro hint
    have ha0 : 0 ≤ a := not_lt.mp fun ha ↦ not_integrableOn_gigKernel_Ioi_of_neg_left ha hint
    have hb0 : 0 ≤ b := not_lt.mp fun hb ↦ not_integrableOn_gigKernel_Ioi_of_neg_right hb hint
    rcases ha0.eq_or_lt with rfl | ha <;> rcases hb0.eq_or_lt with rfl | hb
    · rcases le_or_gt 0 q with hq | hq
      · exact False.elim (not_integrableOn_gigKernel_Ioi_of_nonpos_left le_rfl hq hint)
      · exact False.elim (not_integrableOn_gigKernel_Ioi_of_nonpos_right le_rfl hq.le hint)
    · exact Or.inr (Or.inl ⟨rfl, hb, not_le.mp fun hq ↦
        not_integrableOn_gigKernel_Ioi_of_nonpos_left le_rfl hq hint⟩)
    · exact Or.inr (Or.inr ⟨ha, rfl, not_le.mp fun hq ↦
        not_integrableOn_gigKernel_Ioi_of_nonpos_right le_rfl hq hint⟩)
    · exact Or.inl ⟨ha, hb⟩
  · rintro (⟨ha, hb⟩ | ⟨rfl, hb, hq⟩ | ⟨ha, rfl, hq⟩)
    · exact integrableOn_gigKernel_Ioi q ha hb
    · rw [integrableOn_gigKernel_Ioi_iff_neg_swap]
      exact integrableOn_gigKernel_Ioi_gamma_edge hb (by linarith)
    · exact integrableOn_gigKernel_Ioi_gamma_edge ha hq

/-! ### Reciprocity duality and real-power moments -/

private lemma ofReal_abs_inv_deriv_mul_gigPDF {q a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    ENNReal.ofReal |-(x ^ 2)⁻¹| * gigPDF (-q) b a x⁻¹ = gigPDF q a b x := by
  have hker : (x ^ 2)⁻¹ * gigKernel (-q) b a x⁻¹ = gigKernel q a b x := by
    simpa [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hx)), neg_neg] using
      abs_inv_deriv_mul_gigKernel (-q) b a hx
  rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hx)), gigPDF_eq_ofReal, gigPDF_eq_ofReal,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg x)),
    gigPDFReal_eq_div_of_pos (-q) hb ha (inv_pos.mpr hx),
    gigPDFReal_eq_div_of_pos q ha hb hx, mul_div_assoc', hker, gigNormConst_neg_swap ha hb]

/-- **Parameter reciprocity duality**: if `X ~ GIG(q, a, b)`, then `X⁻¹ ~ GIG(-q, b, a)`, holding
unconditionally for all parameter values including the zero-measure branch. -/
@[simp]
theorem map_inv_gigMeasure (q a b : ℝ) :
    (gigMeasure q a b).map Inv.inv = gigMeasure (-q) b a := by
  by_cases h : 0 < a ∧ 0 < b
  · obtain ⟨ha, hb⟩ := h
    have himage : Inv.inv '' Ioi (0 : ℝ) = Ioi 0 := by ext y; simp [Set.image_inv_eq_inv]
    have hweight : gigPDF q a b =ᵐ[volume.restrict (Ioi 0)]
        fun y ↦ ENNReal.ofReal |-(y ^ 2)⁻¹| * gigPDF (-q) b a y⁻¹ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact (ofReal_abs_inv_deriv_mul_gigPDF ha hb hy).symm
    rw [gigMeasure_eq_withDensity_restrict_Ioi, withDensity_congr_ae hweight,
      TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul measurableSet_Ioi
        (fun y (hy : 0 < y) ↦ (hasDerivAt_inv hy.ne').hasDerivWithinAt) inv_injective.injOn,
      himage, ← gigMeasure_eq_withDensity_restrict_Ioi]
  · have h' : ¬ (0 < b ∧ 0 < a) := fun hba ↦ h ⟨hba.2, hba.1⟩
    rw [gigMeasure_of_not_pos q h, gigMeasure_of_not_pos (-q) h', Measure.map_zero]

private lemma gigPDFReal_mul_rpow_eq {q a b s x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    gigPDFReal q a b x * x ^ s = (gigNormConst q a b)⁻¹ * gigKernel (q + s) a b x := by
  rw [gigPDFReal_eq_div_of_pos q ha hb hx, gigKernel_of_pos q a b hx,
    gigKernel_of_pos (q + s) a b hx, div_eq_mul_inv]
  rw [show x ^ (q - 1) * Real.exp (-(a * x + b / x) / 2) * (gigNormConst q a b)⁻¹ * x ^ s =
      (gigNormConst q a b)⁻¹ * ((x ^ (q - 1) * x ^ s) * Real.exp (-(a * x + b / x) / 2)) by ring,
    ← Real.rpow_add hx, show q - 1 + s = q + s - 1 by ring]

/-- Every real power `x ↦ x ^ s` (`s : ℝ`) is integrable under `gigMeasure q a b`. -/
theorem integrable_rpow_gigMeasure (q a b s : ℝ) :
    Integrable (fun x : ℝ ↦ x ^ s) (gigMeasure q a b) := by
  by_cases h : 0 < a ∧ 0 < b
  · rw [integrable_gigMeasure_iff]
    exact integrable_of_eq_zero_nonpos (fun x hx ↦ by simp [gigPDFReal_of_nonpos q a b hx])
      ((integrableOn_gigKernel_Ioi (q + s) h.1 h.2).const_mul (gigNormConst q a b)⁻¹)
      (fun x hx ↦ by simpa [smul_eq_mul] using (gigPDFReal_mul_rpow_eq h.1 h.2 hx).symm)
  · rw [gigMeasure_of_not_pos q h]; exact integrable_zero_measure

/-- **Real-power moments** of a valid GIG law: for `0 < a`, `0 < b`, and all `s : ℝ`,
`∫ x, x ^ s ∂gigMeasure q a b = (b / a) ^ (s / 2) * K_{q + s}(√(a * b)) / K_q(√(a * b))`. -/
@[simp]
theorem integral_rpow_gigMeasure (q : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℝ) :
    ∫ x, x ^ s ∂gigMeasure q a b =
      (b / a) ^ (s / 2) * Real.besselK (q + s) (Real.sqrt (a * b)) /
        Real.besselK q (Real.sqrt (a * b)) := by
  rw [integral_gigMeasure_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0)
    fun x hx ↦ by simp [gigPDFReal_of_nonpos q a b (not_lt.mp hx)],
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      simpa [smul_eq_mul] using gigPDFReal_mul_rpow_eq (q := q) (s := s) ha hb hx,
    integral_const_mul, integral_gigKernel_Ioi (q + s) ha hb, gigNormConst_def, gigNormConst_def,
    show (b / a) ^ ((q + s) / 2) = (b / a) ^ (q / 2) * (b / a) ^ (s / 2) by
      rw [show (q + s) / 2 = q / 2 + s / 2 by ring, Real.rpow_add (div_pos hb ha)]]
  field_simp [(Real.rpow_pos_of_pos (div_pos hb ha) (q / 2)).ne',
    (Real.besselK_pos q (Real.sqrt_pos.mpr (mul_pos ha hb))).ne']

/-- Mean of a valid GIG law: `√(b / a) * K_{q + 1}(√(a * b)) / K_q(√(a * b))`. -/
@[simp]
theorem integral_id_gigMeasure (q : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x, x ∂gigMeasure q a b =
      Real.sqrt (b / a) * Real.besselK (q + 1) (Real.sqrt (a * b)) /
        Real.besselK q (Real.sqrt (a * b)) := by
  have h := integral_rpow_gigMeasure q ha hb 1
  rw [← Real.sqrt_eq_rpow] at h; simpa only [Real.rpow_one] using h

/-- Mean of `X⁻¹` under a valid GIG law: `√(a / b) * K_{q - 1}(√(a * b)) / K_q(√(a * b))`. -/
@[simp]
theorem integral_inv_gigMeasure (q : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x, x⁻¹ ∂gigMeasure q a b =
      Real.sqrt (a / b) * Real.besselK (q - 1) (Real.sqrt (a * b)) /
        Real.besselK q (Real.sqrt (a * b)) := by
  have h := integral_rpow_gigMeasure q ha hb (-1)
  have hba : (b / a) ^ ((-1 : ℝ) / 2) = Real.sqrt (a / b) := by
    rw [show (-1 : ℝ) / 2 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (div_pos hb ha).le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, inv_div]
  simpa only [Real.rpow_neg_one, hba, ← sub_eq_add_neg] using h

/-! ### Unimodality, modes, empty-graph kernel, and nontrivial witnesses -/

/-- Unique global mode `((q - 1) + √((q - 1) ^ 2 + a * b)) / a` of the GIG density for
`0 < a` and `0 < b`. -/
def gigMode (q a b : ℝ) : ℝ :=
  ((q - 1) + Real.sqrt ((q - 1) ^ 2 + a * b)) / a

theorem gigMode_def (q a b : ℝ) :
    gigMode q a b = ((q - 1) + Real.sqrt ((q - 1) ^ 2 + a * b)) / a := rfl

/-- Strict positivity of `gigMode q a b` for `0 < a` and `0 < b`. -/
theorem gigMode_pos (q : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < gigMode q a b := by
  have hsq : |q - 1| < Real.sqrt ((q - 1) ^ 2 + a * b) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (mul_pos ha hb))
  exact div_pos (by linarith [neg_abs_le (q - 1)]) ha

private lemma gigMode_mul_sub_div {q a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * gigMode q a b - b / gigMode q a b = 2 * (q - 1) := by
  set s := Real.sqrt ((q - 1) ^ 2 + a * b)
  have hm_def : gigMode q a b = ((q - 1) + s) / a := rfl
  have hne : (q - 1) + s ≠ 0 := by
    have hpos : 0 < gigMode q a b * a := mul_pos (gigMode_pos q ha hb) ha
    rw [hm_def, div_mul_cancel₀ _ ha.ne'] at hpos; exact hpos.ne'
  rw [hm_def]; field_simp [ha.ne', hne]
  linear_combination Real.sq_sqrt (by positivity : 0 ≤ (q - 1) ^ 2 + a * b)

private lemma rpow_mul_exp_lt_of_log_lt {p u v x m : ℝ} (hx : 0 < x) (hm : 0 < m)
    (h : p * Real.log x - u < p * Real.log m - v) :
    x ^ p * Real.exp (-u) < m ^ p * Real.exp (-v) := by
  have hexp := Real.exp_lt_exp.mpr h
  rw [Real.exp_sub, Real.exp_sub, mul_comm p (Real.log x), mul_comm p (Real.log m),
    ← Real.rpow_def_of_pos hx, ← Real.rpow_def_of_pos hm] at hexp
  simpa only [div_eq_mul_inv, ← Real.exp_neg] using hexp

/-- Strict uniqueness of the global mode of `gigPDFReal q a b`: for `0 < a` and `0 < b`, every
`x ≠ gigMode q a b` has strictly smaller density value. -/
theorem gigPDFReal_lt_mode (q : ℝ) {a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hxne : x ≠ gigMode q a b) :
    gigPDFReal q a b x < gigPDFReal q a b (gigMode q a b) := by
  set m := gigMode q a b
  have hm : 0 < m := gigMode_pos q ha hb
  rcases le_or_gt x 0 with hx | hx
  · rw [gigPDFReal_of_nonpos q a b hx]; exact gigPDFReal_pos q ha hb hm
  · rw [gigPDFReal_eq_div_of_pos q ha hb hx, gigPDFReal_eq_div_of_pos q ha hb hm]
    refine div_lt_div_of_pos_right ?_ (gigNormConst_pos q ha hb)
    have hq : q - 1 = (a * m - b / m) / 2 := by linarith [gigMode_mul_sub_div (q := q) ha hb]
    have h1 := Real.log_lt_sub_one_of_pos (div_pos hx hm)
      (by rw [ne_eq, div_eq_one_iff_eq hm.ne']; exact hxne)
    have h2 := Real.log_lt_sub_one_of_pos (div_pos hm hx)
      (by rw [ne_eq, div_eq_one_iff_eq hx.ne']; exact hxne.symm)
    rw [Real.log_div hx.ne' hm.ne'] at h1; rw [Real.log_div hm.ne' hx.ne'] at h2
    have hlog : (q - 1) * Real.log x - (a * x + b / x) / 2 <
        (q - 1) * Real.log m - (a * m + b / m) / 2 := by
      have hdiff : ((a * m - b / m) / 2 * Real.log x - (a * x + b / x) / 2) -
          ((a * m - b / m) / 2 * Real.log m - (a * m + b / m) / 2) =
          (a * m / 2) * (Real.log x - Real.log m - (x / m - 1)) +
          (b / (2 * m)) * (Real.log m - Real.log x - (m / x - 1)) := by
        field_simp [hm.ne', hx.ne']; ring
      have hneg1 : (a * m / 2) * (Real.log x - Real.log m - (x / m - 1)) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr h1)
      have hneg2 : (b / (2 * m)) * (Real.log m - Real.log x - (m / x - 1)) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr h2)
      rw [hq]; linarith
    rw [gigKernel_of_pos q a b hx, gigKernel_of_pos q a b hm]
    simpa only [neg_div] using rpow_mul_exp_lt_of_log_lt hx hm hlog

/-- The GIG density attains its global maximum on `(0, ∞)` at `gigMode q a b`. -/
theorem isMaxOn_gigPDFReal_Ioi (q : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsMaxOn (gigPDFReal q a b) (Ioi 0) (gigMode q a b) := fun x _ ↦
  (eq_or_ne x (gigMode q a b)).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (gigPDFReal_lt_mode q ha hb h).le

/-- Empty-graph $G$-inverse-Wishart diagonal power-exponential kernel `x ^ p * exp (-r / x)` on
`(0, ∞)` (vanishing for `x ≤ 0`). -/
def giwDiagPowerExpKernel (p r x : ℝ) : ℝ :=
  if 0 < x then x ^ p * Real.exp (-r / x) else 0

theorem giwDiagPowerExpKernel_def (p r x : ℝ) :
    giwDiagPowerExpKernel p r x = if 0 < x then x ^ p * Real.exp (-r / x) else 0 := rfl

@[simp]
theorem giwDiagPowerExpKernel_of_pos (p r : ℝ) {x : ℝ} (hx : 0 < x) :
    giwDiagPowerExpKernel p r x = x ^ p * Real.exp (-r / x) := ite_eq_left hx

@[simp]
theorem giwDiagPowerExpKernel_of_nonpos (p r : ℝ) {x : ℝ} (hx : x ≤ 0) :
    giwDiagPowerExpKernel p r x = 0 := ite_eq_right (not_lt.mpr hx)

/-- `giwDiagPowerExpKernel p r x` is the `a = 0` boundary kernel `gigKernel (p + 1) 0 (2 * r) x`. -/
theorem giwDiagPowerExpKernel_eq_gigKernel (p r x : ℝ) :
    giwDiagPowerExpKernel p r x = gigKernel (p + 1) 0 (2 * r) x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [giwDiagPowerExpKernel_of_nonpos p r hx, gigKernel_of_nonpos (p + 1) 0 (2 * r) hx]
  · rw [giwDiagPowerExpKernel_of_pos p r hx, gigKernel_of_pos (p + 1) 0 (2 * r) hx,
      add_sub_cancel_right, zero_mul, zero_add]; congr 2; ring

/-- For `p < -1` and `0 < r`, `giwDiagPowerExpKernel p r` is a constant multiple of
`TauCeti.Probability.inverseGammaPDFReal (-p - 1) r`. -/
theorem giwDiagPowerExpKernel_eq_mul_inverseGammaPDFReal {p r : ℝ} (hp : p < -1) (hr : 0 < r)
    (x : ℝ) :
    giwDiagPowerExpKernel p r x =
      (Real.Gamma (-p - 1) / r ^ (-p - 1)) *
        TauCeti.Probability.inverseGammaPDFReal (-p - 1) r x := by
  have ha : 0 < -p - 1 := by linarith
  rcases le_or_gt x 0 with hx | hx
  · rw [giwDiagPowerExpKernel_of_nonpos p r hx,
      TauCeti.Probability.inverseGammaPDFReal_of_nonpos hx, mul_zero]
  · rw [giwDiagPowerExpKernel_of_pos p r hx,
      TauCeti.Probability.inverseGammaPDFReal_of_pos ha hr hx, show -(-p - 1) - 1 = p by ring]
    field_simp [(Real.rpow_pos_of_pos hr (-p - 1)).ne', (Real.Gamma_pos_of_pos ha).ne']

/-- Scaling identity for `giwDiagPowerExpKernel` under `s > 0`. -/
theorem giwDiagPowerExpKernel_mul_of_pos (p r : ℝ) {s : ℝ} (hs : 0 < s) (u : ℝ) :
    giwDiagPowerExpKernel p r (s * u) = s ^ p * giwDiagPowerExpKernel p (r / s) u := by
  rcases le_or_gt u 0 with hu | hu
  · rw [giwDiagPowerExpKernel_of_nonpos p r (mul_nonpos_of_nonneg_of_nonpos hs.le hu),
      giwDiagPowerExpKernel_of_nonpos p (r / s) hu, mul_zero]
  · rw [giwDiagPowerExpKernel_of_pos p r (mul_pos hs hu),
      giwDiagPowerExpKernel_of_pos p (r / s) hu, Real.mul_rpow hs.le hu.le,
      show -r / (s * u) = -(r / s) / u by ring]; ring

/-- Sharp integrability threshold: `giwDiagPowerExpKernel p r` is integrable on `(0, ∞)` if and
only if `p < -1 ∧ 0 < r`. -/
theorem integrableOn_giwDiagPowerExpKernel_Ioi_iff (p r : ℝ) :
    IntegrableOn (giwDiagPowerExpKernel p r) (Ioi 0) ↔ p < -1 ∧ 0 < r := by
  rw [show giwDiagPowerExpKernel p r = gigKernel (p + 1) 0 (2 * r) from
    funext (giwDiagPowerExpKernel_eq_gigKernel p r), integrableOn_gigKernel_Ioi_iff]
  constructor
  · rintro (⟨h0, _⟩ | ⟨_, h2r, hq⟩ | ⟨h0, _⟩)
    · exact absurd h0 (lt_irrefl 0)
    · exact ⟨by linarith, by linarith⟩
    · exact absurd h0 (lt_irrefl 0)
  · rintro ⟨hp, hr⟩; exact Or.inr (Or.inl ⟨rfl, by linarith, by linarith⟩)

/-- Exact integral of `giwDiagPowerExpKernel p r` on `(0, ∞)` for `p < -1` and `0 < r`. -/
theorem integral_giwDiagPowerExpKernel_Ioi {p r : ℝ} (hp : p < -1) (hr : 0 < r) :
    ∫ x in Ioi (0 : ℝ), giwDiagPowerExpKernel p r x = Real.Gamma (-p - 1) / r ^ (-p - 1) := by
  have hprob := TauCeti.Probability.isProbabilityMeasure_inverseGammaMeasure
    (by linarith : 0 < -p - 1) hr
  have hone : ∫ x, TauCeti.Probability.inverseGammaPDFReal (-p - 1) r x = 1 := by
    have hint := TauCeti.MeasureTheory.integral_withDensity_ofReal (μ := volume)
      (TauCeti.Probability.measurable_inverseGammaPDFReal (-p - 1) r).aemeasurable
      (ae_of_all _ (TauCeti.Probability.inverseGammaPDFReal_nonneg (-p - 1) r)) (fun _ ↦ (1 : ℝ))
    rw [← funext (TauCeti.Probability.inverseGammaPDF_eq_ofReal (-p - 1) r),
      ← TauCeti.Probability.inverseGammaMeasure_eq_withDensity (-p - 1) r] at hint
    simpa using hint.symm
  have hone_Ioi : ∫ x in Ioi (0 : ℝ), TauCeti.Probability.inverseGammaPDFReal (-p - 1) r x = 1 := by
    rwa [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      TauCeti.Probability.inverseGammaPDFReal_of_nonpos (not_lt.mp hx) (-p - 1) r]
  rw [setIntegral_congr_fun measurableSet_Ioi fun x _ ↦
    giwDiagPowerExpKernel_eq_mul_inverseGammaPDFReal hp hr x, integral_const_mul, hone_Ioi, mul_one]

/-- Integral scaling identity for `giwDiagPowerExpKernel` under `s > 0`. -/
theorem integral_giwDiagPowerExpKernel_mul_of_pos (p r : ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), giwDiagPowerExpKernel p r x =
      s ^ (p + 1) * ∫ u in Ioi (0 : ℝ), giwDiagPowerExpKernel p (r / s) u := by
  have hsub := integral_comp_mul_left_Ioi' (giwDiagPowerExpKernel p r) 0 hs
  have hpow : s * s ^ p = s ^ (p + 1) := by
    nth_rw 1 [← Real.rpow_one s]; rw [← Real.rpow_add hs, add_comm]
  rw [mul_zero, smul_eq_mul, ← integral_const_mul] at hsub
  rw [← hsub, setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      rw [giwDiagPowerExpKernel_mul_of_pos p r hs u, ← mul_assoc], integral_const_mul, hpow]

section Witnesses

/-- Random-variable form of GIG reciprocity: `X ~ GIG(q, a, b) → X⁻¹ ~ GIG(-q, b, a)`. -/
theorem hasLaw_inv_of_hasLaw_gigMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {q a b : ℝ} (hX : HasLaw X (gigMeasure q a b) P) :
    HasLaw (fun ω ↦ (X ω)⁻¹) (gigMeasure (-q) b a) P :=
  (HasLaw.mk measurable_inv.aemeasurable (map_inv_gigMeasure q a b)).comp hX

/-- Exact normalizing constant `gigNormConst (1 / 2) 2 2 = √π * exp (-2)`. -/
theorem gigNormConst_one_half_two_two :
    gigNormConst (1 / 2) 2 2 = Real.sqrt π * Real.exp (-2) := by
  have hsqrt : Real.sqrt (2 * 2 : ℝ) = 2 := by
    rw [show (2 * 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hK : Real.besselK (1 / 2) 2 = Real.sqrt (π / 4) * Real.exp (-2) := by
    simpa [show (2 * 2 : ℝ) = 4 by norm_num] using Real.besselK_one_half (by norm_num : (0 : ℝ) < 2)
  have hpi : Real.sqrt (π / 4) = Real.sqrt π / 2 := by
    rw [Real.sqrt_div Real.pi_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [gigNormConst_def, div_self two_ne_zero, Real.one_rpow, mul_one, hsqrt, hK, hpi]; ring

/-- Concrete non-vacuity probability witness `IsProbabilityMeasure (gigMeasure (1 / 2) 2 2)`. -/
theorem isProbabilityMeasure_gigMeasure_one_half_two_two :
    IsProbabilityMeasure (gigMeasure (1 / 2) 2 2) :=
  isProbabilityMeasure_gigMeasure (1 / 2) two_pos two_pos

/-- Concrete mean `∫ x, x ∂gigMeasure (1 / 2) 2 2 = 3 / 2`. -/
theorem integral_id_gigMeasure_one_half_two_two :
    ∫ x : ℝ, x ∂gigMeasure (1 / 2) 2 2 = 3 / 2 := by
  have hsqrt : Real.sqrt (2 * 2 : ℝ) = 2 := by
    rw [show (2 * 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [integral_id_gigMeasure (1 / 2) two_pos two_pos, div_self two_ne_zero, Real.sqrt_one, one_mul,
    hsqrt, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
    Real.besselK_three_halves (by norm_num : (0 : ℝ) < 2),
    Real.besselK_one_half (by norm_num : (0 : ℝ) < 2)]
  have hpos : Real.sqrt (π / (2 * 2)) * Real.exp (-2) ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' (Real.exp_ne_zero _)
  field_simp [hpos]; norm_num

/-- Non-symmetry under reciprocity: `gigMeasure (1 / 2) 2 2 ≠ gigMeasure (-1 / 2) 2 2`. -/
theorem gigMeasure_one_half_two_two_ne_neg :
    gigMeasure (1 / 2) 2 2 ≠ gigMeasure (-1 / 2) 2 2 := by
  intro heq
  have h1 := integral_id_gigMeasure_one_half_two_two
  have hinv : ∫ x : ℝ, x⁻¹ ∂gigMeasure (1 / 2) 2 2 = 1 := by
    have hsqrt : Real.sqrt (2 * 2 : ℝ) = 2 := by
      rw [show (2 * 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [integral_inv_gigMeasure (1 / 2) two_pos two_pos, div_self two_ne_zero, Real.sqrt_one,
      one_mul, hsqrt, show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.besselK_neg_left,
      div_self (Real.besselK_pos (1 / 2) two_pos).ne']
  have h2 : ∫ x : ℝ, x ∂gigMeasure (-1 / 2) 2 2 = 1 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, ← map_inv_gigMeasure (1 / 2) 2 2,
      integral_map measurable_inv.aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id]
    exact hinv
  rw [heq, h2] at h1; norm_num at h1

/-- Concrete negative witness on the zero-measure boundary: `gigMeasure 1 0 1 = 0`. -/
theorem gigMeasure_one_zero_one_eq_zero : gigMeasure 1 0 1 = 0 :=
  gigMeasure_of_not_pos 1 (by norm_num)

end Witnesses

end ProbabilityTheory

namespace TauCeti.Probability

/-! ### Global unimodality and mode of the inverse-gamma density -/

/-- Strict uniqueness of the mode `r / (a + 1)` of `TauCeti.Probability.inverseGammaPDFReal a r`:
for `0 < a` and `0 < r`, every `x ≠ r / (a + 1)` has strictly smaller density value. -/
theorem inverseGammaPDFReal_lt_mode {a r x : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hxne : x ≠ r / (a + 1)) :
    inverseGammaPDFReal a r x < inverseGammaPDFReal a r (r / (a + 1)) := by
  set m := r / (a + 1)
  have hm : 0 < m := div_pos hr (by linarith)
  rcases le_or_gt x 0 with hx | hx
  · rw [inverseGammaPDFReal_of_nonpos hx, inverseGammaPDFReal_of_pos ha hr hm]
    exact mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos hr a) (Real.Gamma_pos_of_pos ha))
      (Real.rpow_pos_of_pos hm _)) (Real.exp_pos _)
  · rw [inverseGammaPDFReal_of_pos ha hr hx, inverseGammaPDFReal_of_pos ha hr hm]
    have hlog := Real.log_lt_sub_one_of_pos (div_pos hm hx)
      (by rw [ne_eq, div_eq_one_iff_eq hx.ne']; exact hxne.symm)
    rw [Real.log_div hm.ne' hx.ne'] at hlog
    have hrm : r = (a + 1) * m := by dsimp only [m]; field_simp [(by linarith : a + 1 ≠ 0)]
    have hexp_lt : (-a - 1) * Real.log x - r / x < (-a - 1) * Real.log m - r / m := by
      have hdiff : ((-a - 1) * Real.log x - r / x) - ((-a - 1) * Real.log m - r / m) =
          (a + 1) * (Real.log m - Real.log x - (m / x - 1)) := by
        rw [hrm]; field_simp [hm.ne', hx.ne']; ring
      have hneg : (a + 1) * (Real.log m - Real.log x - (m / x - 1)) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hlog)
      linarith
    have hpow_exp : x ^ (-a - 1) * Real.exp (-r / x) < m ^ (-a - 1) * Real.exp (-r / m) := by
      have hexp := Real.exp_lt_exp.mpr hexp_lt
      rw [Real.exp_sub, Real.exp_sub, mul_comm (-a - 1) (Real.log x),
        mul_comm (-a - 1) (Real.log m), ← Real.rpow_def_of_pos hx,
        ← Real.rpow_def_of_pos hm] at hexp
      simpa only [div_eq_mul_inv, ← Real.exp_neg, neg_mul] using hexp
    rw [mul_assoc, mul_assoc]
    exact mul_lt_mul_of_pos_left hpow_exp
      (div_pos (Real.rpow_pos_of_pos hr a) (Real.Gamma_pos_of_pos ha))

/-- For `0 < a` and `0 < r`, `TauCeti.Probability.inverseGammaPDFReal a r` attains its global
maximum on `(0, ∞)` at `r / (a + 1)`. -/
theorem isMaxOn_inverseGammaPDFReal_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IsMaxOn (inverseGammaPDFReal a r) (Ioi 0) (r / (a + 1)) := fun x _ ↦
  (eq_or_ne x (r / (a + 1))).elim (fun h ↦ h ▸ le_rfl) fun h ↦
    (inverseGammaPDFReal_lt_mode ha hr h).le

/-- Mode-mean comparison for inverse-gamma laws: for `1 < a` and `0 < r`, the mode `r / (a + 1)`
lies strictly below `TauCeti.Probability.integral_id_inverseGammaMeasure` (`r / (a - 1)`). -/
theorem mode_lt_integral_id_inverseGammaMeasure {a r : ℝ} (ha : 1 < a) (hr : 0 < r) :
    r / (a + 1) < ∫ x : ℝ, x ∂inverseGammaMeasure a r := by
  rw [integral_id_inverseGammaMeasure hr ha]
  exact div_lt_div_of_pos_left hr (by linarith) (by linarith)

end TauCeti.Probability

end
