module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Density
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Maximum of Independent Exponential Random Variables

This module formalizes the distribution, cumulative distribution function (CDF), probability
density function (PDF), order-statistic characterization, and exact moment generating function
(MGF) of the maximum of $L \ge 1$ independent identically distributed exponential random variables
of rate $r > 0$.

For $L \ge 1$ and $r > 0$, the distribution `ProbabilityTheory.exponentialMaxMeasure L r` on
$\mathbb{R}$ has Lebesgue density
$$f_{L, r}(x) = L r e^{-r x} (1 - e^{-r x})^{L - 1} \mathbf{1}_{(0, \infty)}(x),$$
CDF $F_{L, r}(x) = (1 - e^{-r x})^L \mathbf{1}_{[0, \infty)}(x)$, and MGF
$$M_{L, r}(t) = \frac{L!}{\prod_{l = 1}^{L} (l - t / r)} \qquad (t < r).$$
All proofs rely strictly on standard Lean axioms.

## Main declarations

- `ProbabilityTheory.exponentialMaxPDFReal`, `ProbabilityTheory.exponentialMaxPDFReal_def`,
  `ProbabilityTheory.exponentialMaxPDFReal_of_pos`,
  `ProbabilityTheory.exponentialMaxPDFReal_of_nonpos`,
  `ProbabilityTheory.exponentialMaxPDFReal_nonneg`,
  `ProbabilityTheory.measurable_exponentialMaxPDFReal`.
- `ProbabilityTheory.exponentialMaxPDF`, `ProbabilityTheory.exponentialMaxPDF_def`,
  `ProbabilityTheory.exponentialMaxPDF_of_nonpos`,
  `ProbabilityTheory.exponentialMaxPDF_of_pos`,
  `ProbabilityTheory.measurable_exponentialMaxPDF`.
- `ProbabilityTheory.exponentialMaxMeasure`, `ProbabilityTheory.exponentialMaxMeasure_def`,
  `ProbabilityTheory.lintegral_exponentialMaxPDF_Iic`,
  `ProbabilityTheory.lintegral_exponentialMaxPDF_eq_one`,
  `ProbabilityTheory.isProbabilityMeasure_exponentialMaxMeasure`,
  `ProbabilityTheory.cdf_exponentialMaxMeasure`,
  `ProbabilityTheory.exponentialMaxMeasure_one`,
  `ProbabilityTheory.ae_pos_exponentialMaxMeasure`,
  `ProbabilityTheory.integral_exponentialMaxMeasure_eq_Ioi`,
  `ProbabilityTheory.integrable_exponentialMaxMeasure_iff_Ioi`,
  `ProbabilityTheory.integrable_exp_mul_exponentialMaxMeasure`.
- `ProbabilityTheory.map_sup'_pi_expMeasure`,
  `ProbabilityTheory.iIndepFun.hasLaw_sup'_expMeasure`,
  `ProbabilityTheory.iIndepFun.hasLaw_orderStatistic_last_expMeasure`.
- `ProbabilityTheory.mgf_id_exponentialMaxMeasure`,
  `ProbabilityTheory.HasLaw.mgf_exponentialMaxMeasure`,
  `ProbabilityTheory.not_integrable_exp_mul_exponentialMaxMeasure_of_le`.

## Source correspondence

- Definition `def:expmax-pdf`: `ProbabilityTheory.exponentialMaxPDFReal`,
  `ProbabilityTheory.exponentialMaxPDF`, `ProbabilityTheory.exponentialMaxMeasure`.
- Proposition `prop:expmax-cdf`: `ProbabilityTheory.lintegral_exponentialMaxPDF_Iic`,
  `ProbabilityTheory.lintegral_exponentialMaxPDF_eq_one`,
  `ProbabilityTheory.isProbabilityMeasure_exponentialMaxMeasure`,
  `ProbabilityTheory.cdf_exponentialMaxMeasure`,
  `ProbabilityTheory.exponentialMaxMeasure_one`.
- Proposition `prop:expmax-integral`: `ProbabilityTheory.ae_pos_exponentialMaxMeasure`,
  `ProbabilityTheory.integral_exponentialMaxMeasure_eq_Ioi`,
  `ProbabilityTheory.integrable_exponentialMaxMeasure_iff_Ioi`.
- Theorem `thm:expmax-law`: `ProbabilityTheory.map_sup'_pi_expMeasure`,
  `ProbabilityTheory.iIndepFun.hasLaw_sup'_expMeasure`,
  `ProbabilityTheory.iIndepFun.hasLaw_orderStatistic_last_expMeasure`.
- Theorem `thm:expmax-mgf`: `ProbabilityTheory.integrable_exp_mul_exponentialMaxMeasure`,
  `ProbabilityTheory.mgf_id_exponentialMaxMeasure`,
  `ProbabilityTheory.HasLaw.mgf_exponentialMaxMeasure`,
  `ProbabilityTheory.not_integrable_exp_mul_exponentialMaxMeasure_of_le`.

## References

* Vu-Duc Ngo, Thien Van Luong, Nguyen Cong Luong, Minh-Tuan Le, Thi Thanh Huyen Le, et al.,
  *Generalized BER of MCIK-OFDM with Imperfect CSI: Selection combining GD versus ML receivers*,
  arXiv:2207.14459 (2022) (source licensed under CC BY 4.0).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

public section

namespace ProbabilityTheory

/-! ### Density and Measure Definitions -/

/-- Real-valued probability density function of the maximum of `L` independent `Exp(r)` random
variables: `x ↦ L * r * exp (-(r * x)) * (1 - exp (-(r * x))) ^ (L - 1)` on `(0, ∞)` and `0`
elsewhere. -/
noncomputable def exponentialMaxPDFReal (L : ℕ) (r x : ℝ) : ℝ :=
  if 0 < x then
    (L : ℝ) * r * Real.exp (-(r * x)) * (1 - Real.exp (-(r * x))) ^ (L - 1)
  else 0

/-- Definitional expansion of `exponentialMaxPDFReal`. -/
theorem exponentialMaxPDFReal_def (L : ℕ) (r x : ℝ) :
    exponentialMaxPDFReal L r x =
      if 0 < x then
        (L : ℝ) * r * Real.exp (-(r * x)) * (1 - Real.exp (-(r * x))) ^ (L - 1)
      else 0 := by rfl

/-- Evaluation of `exponentialMaxPDFReal` on `(0, ∞)`. -/
@[simp]
theorem exponentialMaxPDFReal_of_pos {L : ℕ} {r x : ℝ} (hx : 0 < x) :
    exponentialMaxPDFReal L r x =
      (L : ℝ) * r * Real.exp (-(r * x)) * (1 - Real.exp (-(r * x))) ^ (L - 1) := by
  rw [exponentialMaxPDFReal_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- `exponentialMaxPDFReal` vanishes on `(-∞, 0]`. -/
@[simp]
theorem exponentialMaxPDFReal_of_nonpos {L : ℕ} {r x : ℝ} (hx : x ≤ 0) :
    exponentialMaxPDFReal L r x = 0 := by
  rw [exponentialMaxPDFReal_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)

/-- For positive rate `r`, `exponentialMaxPDFReal L r` is everywhere nonnegative. -/
theorem exponentialMaxPDFReal_nonneg {L : ℕ} {r : ℝ} (hr : 0 < r) (x : ℝ) :
    0 ≤ exponentialMaxPDFReal L r x := by
  rw [exponentialMaxPDFReal_def]
  split_ifs with hx
  · have hrx : 0 ≤ r * x := mul_nonneg hr.le hx.le
    have h1 : 0 ≤ 1 - Real.exp (-(r * x)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hrx))
    positivity
  · exact le_rfl

/-- `exponentialMaxPDFReal L r` is Borel measurable. -/
theorem measurable_exponentialMaxPDFReal (L : ℕ) (r : ℝ) :
    Measurable (exponentialMaxPDFReal L r) := by
  have hfun : exponentialMaxPDFReal L r =
      (Set.Ioi (0 : ℝ)).indicator (fun x ↦
        (L : ℝ) * r * Real.exp (-(r * x)) * (1 - Real.exp (-(r * x))) ^ (L - 1)) := by
    funext x
    simp only [exponentialMaxPDFReal_def, Set.indicator, Set.mem_Ioi]
  rw [hfun]
  refine Measurable.indicator ?_ measurableSet_Ioi
  fun_prop

/-- `ℝ≥0∞`-valued probability density function of the maximum of `L` independent `Exp(r)` random
variables. -/
noncomputable def exponentialMaxPDF (L : ℕ) (r x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (exponentialMaxPDFReal L r x)

/-- Definitional expansion of `exponentialMaxPDF`. -/
theorem exponentialMaxPDF_def (L : ℕ) (r x : ℝ) :
    exponentialMaxPDF L r x = ENNReal.ofReal (exponentialMaxPDFReal L r x) := by rfl

/-- `exponentialMaxPDF` vanishes on `(-∞, 0]`. -/
@[simp]
theorem exponentialMaxPDF_of_nonpos {L : ℕ} {r x : ℝ} (hx : x ≤ 0) :
    exponentialMaxPDF L r x = 0 := by
  rw [exponentialMaxPDF_def, exponentialMaxPDFReal_of_nonpos hx, ENNReal.ofReal_zero]

/-- Evaluation of `exponentialMaxPDF` on `(0, ∞)`. -/
@[simp]
theorem exponentialMaxPDF_of_pos {L : ℕ} {r x : ℝ} (hx : 0 < x) :
    exponentialMaxPDF L r x =
      ENNReal.ofReal
        ((L : ℝ) * r * Real.exp (-(r * x)) * (1 - Real.exp (-(r * x))) ^ (L - 1)) := by
  rw [exponentialMaxPDF_def, exponentialMaxPDFReal_of_pos hx]

/-- `exponentialMaxPDF L r` is Borel measurable. -/
theorem measurable_exponentialMaxPDF (L : ℕ) (r : ℝ) :
    Measurable (exponentialMaxPDF L r) :=
  (measurable_exponentialMaxPDFReal L r).ennreal_ofReal

/-- Probability measure on `ℝ` representing the distribution of the maximum of `L` independent
`Exp(r)` random variables, defined via its Lebesgue density `exponentialMaxPDF L r`. -/
noncomputable def exponentialMaxMeasure (L : ℕ) (r : ℝ) : Measure ℝ :=
  volume.withDensity (exponentialMaxPDF L r)

/-- Definitional expansion of `exponentialMaxMeasure`. -/
theorem exponentialMaxMeasure_def (L : ℕ) (r : ℝ) :
    exponentialMaxMeasure L r = volume.withDensity (exponentialMaxPDF L r) := by rfl

/-! ### Cumulative Distribution Function and Normalization -/

private theorem hasDerivAt_one_sub_exp_pow (L : ℕ) (r y : ℝ) :
    HasDerivAt (fun x ↦ (1 - Real.exp (-(r * x))) ^ L)
      ((L : ℝ) * r * Real.exp (-(r * y)) * (1 - Real.exp (-(r * y))) ^ (L - 1)) y := by
  have h1 : HasDerivAt (fun x ↦ -(r * x)) (-r) y := by
    have hmul : HasDerivAt (fun x ↦ (-r) * x) (-r) y := by
      simpa using (hasDerivAt_id y).const_mul (-r)
    have hfun : (fun x ↦ -(r * x)) = (fun x ↦ (-r) * x) := funext fun x ↦ by ring
    rwa [hfun]
  have h2 : HasDerivAt (fun x ↦ 1 - Real.exp (-(r * x))) (r * Real.exp (-(r * y))) y := by
    have hexp := h1.exp
    convert (hasDerivAt_const y (1 : ℝ)).sub hexp using 1
    ring
  convert h2.pow L using 1
  ring

/-- The Lebesgue integral of `exponentialMaxPDF L r` over `(-∞, x]` equals the expected CDF value
`ENNReal.ofReal (if 0 ≤ x then (1 - exp (-(r * x))) ^ L else 0)`. -/
theorem lintegral_exponentialMaxPDF_Iic {L : ℕ} (hL : 1 ≤ L) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    ∫⁻ y in Set.Iic x, exponentialMaxPDF L r y =
      ENNReal.ofReal (if 0 ≤ x then (1 - Real.exp (-(r * x))) ^ L else 0) := by
  have hL0 : L ≠ 0 := Nat.one_le_iff_ne_zero.mp hL
  rcases le_or_gt x 0 with hx | hx
  · have hzero : ∫⁻ y in Set.Iic x, exponentialMaxPDF L r y = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Iic (g := fun _ ↦ 0)]
      · simp
      · intro y hy
        exact exponentialMaxPDF_of_nonpos (le_trans hy hx)
    rw [hzero]
    split_ifs with hx0
    · have hxeq : x = 0 := le_antisymm hx hx0
      simp [hxeq, zero_pow hL0]
    · simp
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx.le h]
    have hsplit : Set.Iic x = Set.Iic (0 : ℝ) ∪ Set.Ioc (0 : ℝ) x := by
      ext y
      simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hy
        rcases le_or_gt y 0 with hy0 | hy0
        · exact Or.inl hy0
        · exact Or.inr ⟨hy0, hy⟩
      · rintro (hy | ⟨_, hy⟩)
        · exact le_trans hy hx.le
        · exact hy
    have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc (0 : ℝ) x) :=
      Set.disjoint_left.mpr fun y hy1 hy2 ↦ not_lt.mpr hy1 hy2.1
    rw [hsplit, lintegral_union measurableSet_Ioc hdisj]
    have hneg : ∫⁻ y in Set.Iic (0 : ℝ), exponentialMaxPDF L r y = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Iic (g := fun _ ↦ 0)]
      · simp
      · intro y hy
        exact exponentialMaxPDF_of_nonpos hy
    rw [hneg, zero_add]
    let g : ℝ → ℝ := fun y ↦
      (L : ℝ) * r * Real.exp (-(r * y)) * (1 - Real.exp (-(r * y))) ^ (L - 1)
    have hg_cont : Continuous g := by fun_prop
    have hg_int : IntegrableOn g (Set.Ioc (0 : ℝ) x) :=
      hg_cont.integrableOn_Ioc
    have hg_nonneg : ∀ y ∈ Set.Ioc (0 : ℝ) x, 0 ≤ g y := by
      intro y hy
      have h1 : 0 ≤ 1 - Real.exp (-(r * y)) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr.le hy.1.le)))
      dsimp only [g]
      positivity
    have hcongr : ∫⁻ y in Set.Ioc (0 : ℝ) x, exponentialMaxPDF L r y =
        ∫⁻ y in Set.Ioc (0 : ℝ) x, ENNReal.ofReal (g y) :=
      setLIntegral_congr_fun measurableSet_Ioc fun y hy ↦ exponentialMaxPDF_of_pos hy.1
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hg_int
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hg_nonneg))]
    have hint_eq : ∫ y in Set.Ioc (0 : ℝ) x, g y = ∫ y in (0 : ℝ)..x, g y := by
      rw [intervalIntegral.integral_of_le hx.le]
    rw [hint_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ hasDerivAt_one_sub_exp_pow L r y) (hg_cont.intervalIntegrable 0 x)]
    simp [zero_pow hL0]

/-- For `L ≥ 1` and `r > 0`, `exponentialMaxPDF L r` integrates to `1` over `ℝ`. -/
theorem lintegral_exponentialMaxPDF_eq_one {L : ℕ} (hL : 1 ≤ L) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x, exponentialMaxPDF L r x = 1 := by
  have huniv : (⋃ n : ℕ, Set.Iic (n : ℝ)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
    exact exists_nat_ge x
  have hmono : Monotone (fun n : ℕ ↦ Set.Iic (n : ℝ)) :=
    fun m n hmn _ hx ↦ le_trans hx (Nat.cast_le.mpr hmn)
  have htend1 : Tendsto (fun n : ℕ ↦ exponentialMaxMeasure L r (Set.Iic (n : ℝ))) atTop
      (𝓝 (exponentialMaxMeasure L r Set.univ)) := by
    rw [← huniv]
    exact tendsto_measure_iUnion_atTop hmono
  have hmeas_eq : ∀ n : ℕ, exponentialMaxMeasure L r (Set.Iic (n : ℝ)) =
      ENNReal.ofReal ((1 - Real.exp (-(r * (n : ℝ)))) ^ L) := by
    intro n
    rw [exponentialMaxMeasure_def, withDensity_apply _ measurableSet_Iic,
      lintegral_exponentialMaxPDF_Iic hL hr,
      ite_eq_left_iff.mpr fun h ↦ absurd (Nat.cast_nonneg n) h]
  have htend_exp : Tendsto (fun n : ℕ ↦ Real.exp (-(r * (n : ℝ)))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦ r * (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hr tendsto_natCast_atTop_atTop
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hmul)
  have htend_real : Tendsto (fun n : ℕ ↦ (1 - Real.exp (-(r * (n : ℝ)))) ^ L) atTop (𝓝 1) := by
    have hsub : Tendsto (fun n : ℕ ↦ 1 - Real.exp (-(r * (n : ℝ)))) atTop (𝓝 (1 - 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub htend_exp
    have hpow := hsub.pow L
    simpa only [sub_zero, one_pow] using hpow
  have htend2 : Tendsto (fun n : ℕ ↦ exponentialMaxMeasure L r (Set.Iic (n : ℝ))) atTop (𝓝 1) := by
    simp_rw [hmeas_eq]
    have hcomp : Tendsto (ENNReal.ofReal ∘ fun n : ℕ ↦ (1 - Real.exp (-(r * (n : ℝ)))) ^ L)
        atTop (𝓝 (ENNReal.ofReal 1)) :=
      (ENNReal.continuous_ofReal.tendsto 1).comp htend_real
    simpa only [Function.comp_def, ENNReal.ofReal_one] using hcomp
  have h1 : exponentialMaxMeasure L r Set.univ = 1 := tendsto_nhds_unique htend1 htend2
  simpa [exponentialMaxMeasure_def] using h1

/-- For `L ≥ 1` and `r > 0`, `exponentialMaxMeasure L r` is a probability measure. -/
theorem isProbabilityMeasure_exponentialMaxMeasure {L : ℕ} (hL : 1 ≤ L) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (exponentialMaxMeasure L r) :=
  ⟨by rw [exponentialMaxMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_exponentialMaxPDF_eq_one hL hr]⟩

/-- The cumulative distribution function of `exponentialMaxMeasure L r` equals
`(1 - exp (-(r * x))) ^ L` for `0 ≤ x` and `0` for `x < 0`. -/
theorem cdf_exponentialMaxMeasure {L : ℕ} (hL : 1 ≤ L) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    cdf (exponentialMaxMeasure L r) x =
      if 0 ≤ x then (1 - Real.exp (-(r * x))) ^ L else 0 := by
  have _ : IsProbabilityMeasure (exponentialMaxMeasure L r) :=
    isProbabilityMeasure_exponentialMaxMeasure hL hr
  rw [cdf_eq_real, Measure.real, exponentialMaxMeasure_def, withDensity_apply _ measurableSet_Iic,
    lintegral_exponentialMaxPDF_Iic hL hr, ENNReal.toReal_ofReal]
  split_ifs with hx
  · exact pow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg hr.le hx)))) L
  · exact le_rfl

/-- For `L = 1` and `r > 0`, `exponentialMaxMeasure 1 r` coincides with `expMeasure r`. -/
theorem exponentialMaxMeasure_one {r : ℝ} (hr : 0 < r) :
    exponentialMaxMeasure 1 r = expMeasure r := by
  have _ : IsProbabilityMeasure (exponentialMaxMeasure 1 r) :=
    isProbabilityMeasure_exponentialMaxMeasure le_rfl hr
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  apply Measure.eq_of_cdf
  ext x
  rw [cdf_exponentialMaxMeasure le_rfl hr x, cdf_expMeasure_eq hr x]
  simp

/-! ### Support and Integration Formulas -/

/-- Under `exponentialMaxMeasure L r`, samples are almost surely strictly positive. -/
theorem ae_pos_exponentialMaxMeasure {L : ℕ} {r : ℝ} :
    ∀ᵐ x ∂(exponentialMaxMeasure L r), 0 < x := by
  rw [ae_iff]
  have hset : {x : ℝ | ¬ 0 < x} = Set.Iic (0 : ℝ) := by
    ext x
    simp
  rw [hset, exponentialMaxMeasure_def, withDensity_apply _ measurableSet_Iic]
  rw [setLIntegral_congr_fun measurableSet_Iic (g := fun _ ↦ 0)]
  · simp
  · intro y hy
    exact exponentialMaxPDF_of_nonpos hy

/-- Integration against `exponentialMaxMeasure L r` reduces to Lebesgue integration over `(0, ∞)`
weighted by `exponentialMaxPDFReal L r`. -/
theorem integral_exponentialMaxMeasure_eq_Ioi {L : ℕ} {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) :
    ∫ x, f x ∂(exponentialMaxMeasure L r) =
      ∫ x in Set.Ioi (0 : ℝ), exponentialMaxPDFReal L r x * f x := by
  have hpdf : exponentialMaxPDF L r = fun x ↦ ENNReal.ofReal (exponentialMaxPDFReal L r x) :=
    funext (exponentialMaxPDF_def L r)
  have h1 : ∫ x, f x ∂(exponentialMaxMeasure L r) =
      ∫ x, exponentialMaxPDFReal L r x * f x := by
    rw [exponentialMaxMeasure_def, hpdf]
    simpa only [smul_eq_mul] using
      TauCeti.MeasureTheory.integral_withDensity_ofReal
        (measurable_exponentialMaxPDFReal L r).aemeasurable
        (Filter.Eventually.of_forall (exponentialMaxPDFReal_nonneg hr)) f
  rw [h1]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  have hx' : x ≤ 0 := not_lt.mp hx
  simp [exponentialMaxPDFReal_of_nonpos hx']

/-- Integrability against `exponentialMaxMeasure L r` is equivalent to `IntegrableOn` of the
density-weighted integrand over `(0, ∞)`. -/
theorem integrable_exponentialMaxMeasure_iff_Ioi {L : ℕ} {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) :
    Integrable f (exponentialMaxMeasure L r) ↔
      IntegrableOn (fun x ↦ exponentialMaxPDFReal L r x * f x) (Set.Ioi (0 : ℝ)) := by
  have hpdf : exponentialMaxPDF L r = fun x ↦ ENNReal.ofReal (exponentialMaxPDFReal L r x) :=
    funext (exponentialMaxPDF_def L r)
  have h1 : Integrable f (exponentialMaxMeasure L r) ↔
      Integrable (fun x ↦ exponentialMaxPDFReal L r x * f x) := by
    rw [exponentialMaxMeasure_def, hpdf]
    simpa only [smul_eq_mul] using
      TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff (g := f)
        (measurable_exponentialMaxPDFReal L r).aemeasurable
        (Filter.Eventually.of_forall (exponentialMaxPDFReal_nonneg hr))
  rw [h1]
  have hsupp : Function.support (fun x ↦ exponentialMaxPDFReal L r x * f x) ⊆ Set.Ioi (0 : ℝ) := by
    intro x hx
    by_contra hnx
    have hx' : x ≤ 0 := not_lt.mp hnx
    exact hx (by simp [exponentialMaxPDFReal_of_nonpos hx'])
  exact (integrableOn_iff_integrable_of_support_subset hsupp).symm

/-! ### Law of the Maximum of Independent Exponential Random Variables -/

private theorem measurable_finset_sup' {L : ℕ} [NeZero L] :
    Measurable (fun x : Fin L → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty x) := by
  have hfun : (fun x : Fin L → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty x) =
      Finset.univ.sup' (Finset.univ_nonempty (α := Fin L))
        (fun (i : Fin L) (x : Fin L → ℝ) ↦ x i) := by
    funext x
    simp
  rw [hfun]
  have hcont : Continuous
      (Finset.univ.sup' (Finset.univ_nonempty (α := Fin L))
        (fun (i : Fin L) (x : Fin L → ℝ) ↦ x i)) := by
    refine Finset.sup'_induction (Finset.univ_nonempty (α := Fin L))
      (f := fun (i : Fin L) (x : Fin L → ℝ) ↦ x i)
      (p := fun g : (Fin L → ℝ) → ℝ ↦ Continuous g) ?_ ?_
    · intro a ha b hb
      exact ha.sup hb
    · intro i _
      exact continuous_apply i
  exact hcont.measurable

/-- Pushing forward the `L`-fold product measure `(expMeasure r)^⊗L` along the coordinate maximum
yields `exponentialMaxMeasure L r`. -/
theorem map_sup'_pi_expMeasure {L : ℕ} [NeZero L] {r : ℝ} (hr : 0 < r) :
    (Measure.pi fun _ : Fin L ↦ expMeasure r).map
        (fun x ↦ Finset.univ.sup' Finset.univ_nonempty x) =
      exponentialMaxMeasure L r := by
  have hL : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have _ : IsProbabilityMeasure (exponentialMaxMeasure L r) :=
    isProbabilityMeasure_exponentialMaxMeasure hL hr
  have hmeas : Measurable (fun x : Fin L → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty x) :=
    measurable_finset_sup'
  have _ : IsProbabilityMeasure ((Measure.pi fun _ : Fin L ↦ expMeasure r).map
      (fun x ↦ Finset.univ.sup' Finset.univ_nonempty x)) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  apply Measure.eq_of_cdf
  ext x
  rw [cdf_eq_real, Measure.real, Measure.map_apply hmeas measurableSet_Iic]
  have hpre : (fun y : Fin L → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty y) ⁻¹' Set.Iic x =
      Set.univ.pi (fun _ : Fin L ↦ Set.Iic x) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Iic, Finset.sup'_le_iff, Finset.mem_univ,
      forall_const, Set.mem_pi, Set.mem_univ]
  rw [hpre, Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  have hcdf_single : (expMeasure r (Set.Iic x)).toReal = cdf (expMeasure r) x := by
    rw [cdf_eq_real, Measure.real]
  rw [hcdf_single, cdf_expMeasure_eq hr x, cdf_exponentialMaxMeasure hL hr x]
  split_ifs with hx
  · rfl
  · exact zero_pow (NeZero.ne L)

/-- The maximum of `L` independent `Exp(r)`-distributed random variables has law
`exponentialMaxMeasure L r`. -/
theorem iIndepFun.hasLaw_sup'_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℕ} [NeZero L] {r : ℝ} (hr : 0 < r) {X : Fin L → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ l, HasLaw (X l) (expMeasure r) P) :
    HasLaw (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun l ↦ X l ω))
      (exponentialMaxMeasure L r) P := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hpi : HasLaw (fun ω l ↦ X l ω) (Measure.pi fun _ : Fin L ↦ expMeasure r) P :=
    hindep.hasLaw_pi hlaw
  have hsup : HasLaw (fun x : Fin L → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty x)
      (exponentialMaxMeasure L r) (Measure.pi fun _ : Fin L ↦ expMeasure r) :=
    ⟨measurable_finset_sup'.aemeasurable, map_sup'_pi_expMeasure hr⟩
  exact hsup.fun_comp hpi

/-- The largest order statistic `TauCeti.orderStatistic (Fin.last L)` of `L + 1` independent
`Exp(r)`-distributed random variables has law `exponentialMaxMeasure (L + 1) r`. -/
theorem iIndepFun.hasLaw_orderStatistic_last_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℕ} {r : ℝ} (hr : 0 < r) {X : Fin (L + 1) → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ l, HasLaw (X l) (expMeasure r) P) :
    HasLaw (fun ω ↦ TauCeti.orderStatistic (Fin.last L) (fun l ↦ X l ω))
      (exponentialMaxMeasure (L + 1) r) P := by
  have hfun : (fun ω ↦ TauCeti.orderStatistic (Fin.last L) (fun l ↦ X l ω)) =
      (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun l ↦ X l ω)) := by
    funext ω
    exact TauCeti.orderStatistic_last (fun l ↦ X l ω)
  rw [hfun]
  exact hindep.hasLaw_sup'_expMeasure hr hlaw

/-! ### Moment Generating Function -/

private theorem integrableOn_exp_neg_mul_one_sub_exp_pow (m : ℕ) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(a * x)) * (1 - Real.exp (-(r * x))) ^ m)
      (Set.Ioi (0 : ℝ)) := by
  have hdom : IntegrableOn (fun x : ℝ ↦ Real.exp (-(a * x))) (Set.Ioi (0 : ℝ)) := by
    simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
  refine hdom.mono' ?_ ?_
  · fun_prop
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx ↦ ?_)
    have h0 : 0 ≤ 1 - Real.exp (-(r * x)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr.le (le_of_lt hx))))
    have h1 : 1 - Real.exp (-(r * x)) ≤ 1 := sub_le_self 1 (Real.exp_pos _).le
    have hpow : (1 - Real.exp (-(r * x))) ^ m ≤ 1 := pow_le_one₀ h0 h1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg h0 m))]
    exact mul_le_of_le_one_right (Real.exp_pos _).le hpow

/-- For `r > 0` and `t < r`, `x ↦ exp (t * x)` is integrable under `exponentialMaxMeasure L r`. -/
theorem integrable_exp_mul_exponentialMaxMeasure {L : ℕ} {r t : ℝ}
    (hr : 0 < r) (ht : t < r) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) (exponentialMaxMeasure L r) := by
  rw [integrable_exponentialMaxMeasure_iff_Ioi hr]
  have ha : 0 < r - t := sub_pos.mpr ht
  have hbase : IntegrableOn
      (fun x : ℝ ↦ ((L : ℝ) * r) * (Real.exp (-((r - t) * x)) *
        (1 - Real.exp (-(r * x))) ^ (L - 1))) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_neg_mul_one_sub_exp_pow (L - 1) ha hr).const_mul ((L : ℝ) * r)
  refine hbase.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  rw [exponentialMaxPDFReal_of_pos hx]
  have hexp : Real.exp (-(r * x)) * Real.exp (t * x) = Real.exp (-((r - t) * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    (L : ℝ) * r * (Real.exp (-((r - t) * x)) * (1 - Real.exp (-(r * x))) ^ (L - 1))
        = (L : ℝ) * r * (Real.exp (-(r * x)) * Real.exp (t * x)) *
            (1 - Real.exp (-(r * x))) ^ (L - 1) := by rw [← hexp]; ring
    _ = (L : ℝ) * r * Real.exp (-(r * x)) * (1 - Real.exp (-(r * x))) ^ (L - 1) *
          Real.exp (t * x) := by ring

private theorem integral_Ioi_exp_neg_mul_one_sub_exp_pow_succ (m : ℕ) (hm : 1 ≤ m)
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(a * x)) * (1 - Real.exp (-(r * x))) ^ m =
      ((m : ℝ) * r / (a + (m : ℝ) * r)) *
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(a * x)) * (1 - Real.exp (-(r * x))) ^ (m - 1) := by
  have hm0 : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm
  let F : ℝ → ℝ := fun x ↦ Real.exp (-(a * x)) * (1 - Real.exp (-(r * x))) ^ m
  let G : ℝ → ℝ := fun x ↦
    ((m : ℝ) * r) * (Real.exp (-(a * x)) * (1 - Real.exp (-(r * x))) ^ (m - 1)) -
      (a + (m : ℝ) * r) * (Real.exp (-(a * x)) * (1 - Real.exp (-(r * x))) ^ m)
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt F (G x) x := by
    intro x _
    have hEa : HasDerivAt (fun y ↦ Real.exp (-(a * y))) (-a * Real.exp (-(a * x))) x := by
      have hlin : HasDerivAt (fun y ↦ -(a * y)) (-a) x := by
        have hmul : HasDerivAt (fun y ↦ (-a) * y) (-a) x := by
          simpa using (hasDerivAt_id x).const_mul (-a)
        have hfun : (fun y ↦ -(a * y)) = (fun y ↦ (-a) * y) := funext fun y ↦ by ring
        rwa [hfun]
      convert hlin.exp using 1
      ring
    have hP := hasDerivAt_one_sub_exp_pow m r x
    have hprod := hEa.mul hP
    have hpow_eq : Real.exp (-(r * x)) * (1 - Real.exp (-(r * x))) ^ (m - 1) =
        (1 - Real.exp (-(r * x))) ^ (m - 1) - (1 - Real.exp (-(r * x))) ^ m := by
      have hstep : (1 - Real.exp (-(r * x))) ^ m =
          (1 - Real.exp (-(r * x))) * (1 - Real.exp (-(r * x))) ^ (m - 1) := by
        conv_lhs => rw [← Nat.succ_pred_eq_of_ne_zero hm0, pow_succ']
        rw [Nat.pred_eq_sub_one]
      rw [hstep]
      ring
    convert hprod using 1
    dsimp only [G]
    calc
      (m : ℝ) * r * (Real.exp (-(a * x)) * (1 - Real.exp (-(r * x))) ^ (m - 1)) -
          (a + (m : ℝ) * r) * (Real.exp (-(a * x)) * (1 - Real.exp (-(r * x))) ^ m)
          = -a * Real.exp (-(a * x)) * (1 - Real.exp (-(r * x))) ^ m +
              (m : ℝ) * r * Real.exp (-(a * x)) *
                ((1 - Real.exp (-(r * x))) ^ (m - 1) - (1 - Real.exp (-(r * x))) ^ m) := by ring
      _ = -a * Real.exp (-(a * x)) * (1 - Real.exp (-(r * x))) ^ m +
            (m : ℝ) * r * Real.exp (-(a * x)) *
              (Real.exp (-(r * x)) * (1 - Real.exp (-(r * x))) ^ (m - 1)) := by rw [← hpow_eq]
      _ = -a * Real.exp (-(a * x)) * (1 - Real.exp (-(r * x))) ^ m +
            Real.exp (-(a * x)) *
              ((m : ℝ) * r * Real.exp (-(r * x)) * (1 - Real.exp (-(r * x))) ^ (m - 1)) := by ring
  have hG_int : IntegrableOn G (Set.Ioi (0 : ℝ)) :=
    ((integrableOn_exp_neg_mul_one_sub_exp_pow (m - 1) ha hr).const_mul ((m : ℝ) * r)).sub
      ((integrableOn_exp_neg_mul_one_sub_exp_pow m ha hr).const_mul (a + (m : ℝ) * r))
  have hF_top : Tendsto F atTop (𝓝 0) := by
    have hEa_top : Tendsto (fun x : ℝ ↦ Real.exp (-(a * x))) atTop (𝓝 0) := by
      have hmul : Tendsto (fun x : ℝ ↦ a * x) atTop atTop :=
        Tendsto.const_mul_atTop ha tendsto_id
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hmul)
    have hEr_top : Tendsto (fun x : ℝ ↦ Real.exp (-(r * x))) atTop (𝓝 0) := by
      have hmul : Tendsto (fun x : ℝ ↦ r * x) atTop atTop :=
        Tendsto.const_mul_atTop hr tendsto_id
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hmul)
    have hsub : Tendsto (fun x : ℝ ↦ 1 - Real.exp (-(r * x))) atTop (𝓝 (1 - 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub hEr_top
    simpa [F] using hEa_top.mul (hsub.pow m)
  have hintG : ∫ x in Set.Ioi (0 : ℝ), G x = 0 := by
    have h0 : F 0 = 0 := by simp [F, zero_pow hm0]
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hG_int hF_top
    simpa [h0] using hftc
  have hsub : ∫ x in Set.Ioi (0 : ℝ), G x =
      ((m : ℝ) * r) *
        (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(a * x)) * (1 - Real.exp (-(r * x))) ^ (m - 1)) -
      (a + (m : ℝ) * r) *
        (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(a * x)) * (1 - Real.exp (-(r * x))) ^ m) := by
    rw [integral_sub
      ((integrableOn_exp_neg_mul_one_sub_exp_pow (m - 1) ha hr).const_mul ((m : ℝ) * r))
      ((integrableOn_exp_neg_mul_one_sub_exp_pow m ha hr).const_mul (a + (m : ℝ) * r)),
      integral_const_mul, integral_const_mul]
  have hpos : 0 < a + (m : ℝ) * r := by positivity
  have heq : (a + (m : ℝ) * r) *
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(a * x)) * (1 - Real.exp (-(r * x))) ^ m) =
      ((m : ℝ) * r) *
        (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(a * x)) * (1 - Real.exp (-(r * x))) ^ (m - 1)) := by
    linarith [hintG, hsub]
  rw [div_mul_eq_mul_div, eq_div_iff hpos.ne']
  linarith [heq]

/-- Exact moment generating function of `exponentialMaxMeasure L r` for `L ≥ 1`, `r > 0`, and
`t < r`: `mgf id (exponentialMaxMeasure L r) t = L! / ∏ l ∈ Finset.Icc 1 L, (l - t / r)`. -/
theorem mgf_id_exponentialMaxMeasure {L : ℕ} (hL : 1 ≤ L) {r t : ℝ} (hr : 0 < r) (ht : t < r) :
    mgf id (exponentialMaxMeasure L r) t =
      (Nat.factorial L : ℝ) / ∏ l ∈ Finset.Icc 1 L, ((l : ℝ) - t / r) := by
  have ha : 0 < r - t := sub_pos.mpr ht
  have hmgf_eq : ∀ n : ℕ, 1 ≤ n →
      mgf id (exponentialMaxMeasure n r) t =
        (n : ℝ) * r *
          ∫ x in Set.Ioi (0 : ℝ),
            Real.exp (-((r - t) * x)) * (1 - Real.exp (-(r * x))) ^ (n - 1) := by
    intro n _
    rw [mgf, integral_exponentialMaxMeasure_eq_Ioi hr]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [exponentialMaxPDFReal_of_pos hx, id_eq]
    have hexp : Real.exp (-(r * x)) * Real.exp (t * x) = Real.exp (-((r - t) * x)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      (n : ℝ) * r * Real.exp (-(r * x)) * (1 - Real.exp (-(r * x))) ^ (n - 1) * Real.exp (t * x)
          = (n : ℝ) * r * (Real.exp (-(r * x)) * Real.exp (t * x)) *
              (1 - Real.exp (-(r * x))) ^ (n - 1) := by ring
      _ = (n : ℝ) * r * (Real.exp (-((r - t) * x)) * (1 - Real.exp (-(r * x))) ^ (n - 1)) := by
          rw [hexp]; ring
  induction L, hL using Nat.le_induction with
  | base =>
    rw [hmgf_eq 1 le_rfl]
    simp only [Nat.cast_one, one_mul, tsub_self, pow_zero, mul_one, Nat.factorial_one,
      Finset.Icc_self, Finset.prod_singleton]
    have hint : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-((r - t) * x)) = (r - t)⁻¹ := by
      have h0 : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(r - t) * x) = -1 / -(r - t) := by
        simpa using integral_exp_mul_Ioi (a := -(r - t)) (neg_lt_zero.mpr ha) 0
      have hfun : (fun x : ℝ ↦ Real.exp (-((r - t) * x))) =
          (fun x : ℝ ↦ Real.exp (-(r - t) * x)) := funext fun x ↦ by congr 1; ring
      rw [hfun, h0]
      field_simp [ha.ne']
    rw [hint]
    have hrt : r - t ≠ 0 := ha.ne'
    have h1 : 1 - t / r ≠ 0 := by
      intro h
      have : r - t = 0 := by
        have := congrArg (fun z ↦ r * z) h
        field_simp [hr.ne'] at this
        linarith
      exact hrt this
    field_simp [hr.ne', hrt, h1]
  | succ k hk ih =>
    rw [hmgf_eq (k + 1) (Nat.le_add_left 1 k)]
    rw [show k + 1 - 1 = k from Nat.add_sub_cancel k 1]
    rw [integral_Ioi_exp_neg_mul_one_sub_exp_pow_succ k hk ha hr]
    have hrec : ((k + 1 : ℕ) : ℝ) * r *
        (((k : ℝ) * r / ((r - t) + (k : ℝ) * r)) *
          ∫ x in Set.Ioi (0 : ℝ),
            Real.exp (-((r - t) * x)) * (1 - Real.exp (-(r * x))) ^ (k - 1)) =
        (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) - t / r)) *
          mgf id (exponentialMaxMeasure k r) t := by
      rw [hmgf_eq k hk]
      set I := ∫ x in Set.Ioi (0 : ℝ),
        Real.exp (-((r - t) * x)) * (1 - Real.exp (-(r * x))) ^ (k - 1)
      have hden1 : (r - t) + (k : ℝ) * r ≠ 0 := by positivity
      have hden2 : ((k + 1 : ℕ) : ℝ) - t / r ≠ 0 := by
        have hlt : t / r < 1 := (div_lt_one hr).mpr ht
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 k
        linarith
      have hfactor : ((k + 1 : ℕ) : ℝ) * r / ((r - t) + (k : ℝ) * r) =
          ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) - t / r) := by
        rw [div_eq_div_iff hden1 hden2]
        push_cast
        field_simp [hr.ne']
        ring
      calc
        ((k + 1 : ℕ) : ℝ) * r * (((k : ℝ) * r / ((r - t) + (k : ℝ) * r)) * I)
            = (((k + 1 : ℕ) : ℝ) * r / ((r - t) + (k : ℝ) * r)) * ((k : ℝ) * r * I) := by ring
        _ = (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) - t / r)) * ((k : ℝ) * r * I) := by
            rw [hfactor]
    rw [hrec, ih]
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext l
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by
      simp
    rw [hIcc, Finset.prod_insert hnotmem, Nat.factorial_succ, Nat.cast_mul, div_mul_div_comm]

/-- Exact moment generating function of any random variable with law `exponentialMaxMeasure L r`
for `L ≥ 1`, `r > 0`, and `t < r`. -/
theorem HasLaw.mgf_exponentialMaxMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℕ} (hL : 1 ≤ L) {r t : ℝ} (hr : 0 < r) (ht : t < r) {Y : Ω → ℝ}
    (hY : HasLaw Y (exponentialMaxMeasure L r) P) :
    mgf Y P t = (Nat.factorial L : ℝ) / ∏ l ∈ Finset.Icc 1 L, ((l : ℝ) - t / r) := by
  have h1 : mgf Y P = mgf id (exponentialMaxMeasure L r) := by
    rw [← hY.map_eq, mgf_id_map hY.aemeasurable]
  rw [congrFun h1 t, mgf_id_exponentialMaxMeasure hL hr ht]

/-- Sharpness of the MGF convergence domain: for `L ≥ 1`, `r > 0`, and `r ≤ t`, `x ↦ exp (t * x)`
is not integrable under `exponentialMaxMeasure L r`. -/
theorem not_integrable_exp_mul_exponentialMaxMeasure_of_le {L : ℕ} (hL : 1 ≤ L) {r t : ℝ}
    (hr : 0 < r) (ht : r ≤ t) :
    ¬ Integrable (fun x : ℝ ↦ Real.exp (t * x)) (exponentialMaxMeasure L r) := by
  rw [integrable_exponentialMaxMeasure_iff_Ioi hr]
  intro hint
  have hsub : Set.Ioi (1 / r) ⊆ Set.Ioi (0 : ℝ) := fun x hx ↦ lt_trans (one_div_pos.mpr hr) hx
  have hint' : IntegrableOn (fun x ↦ exponentialMaxPDFReal L r x * Real.exp (t * x))
      (Set.Ioi (1 / r)) := hint.mono_set hsub
  let c : ℝ := (L : ℝ) * r * (1 - Real.exp (-1)) ^ (L - 1)
  have hc_pos : 0 < c := by
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)
    have h1 : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    positivity
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ c) (Set.Ioi (1 / r)) := by
    refine hint'.mono' (aestronglyMeasurable_const) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx ↦ ?_)
    have hx0 : 0 < x := hsub hx
    rw [exponentialMaxPDFReal_of_pos hx0, Real.norm_eq_abs, abs_of_pos hc_pos]
    have hrx1 : 1 ≤ r * x := by
      have := (div_lt_iff₀ hr).mp hx
      linarith
    have hexp_ge : 1 ≤ Real.exp (-(r * x)) * Real.exp (t * x) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    have h1_le : 1 - Real.exp (-1) ≤ 1 - Real.exp (-(r * x)) := by
      have : Real.exp (-(r * x)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have h1_pos : 0 ≤ 1 - Real.exp (-1) :=
      le_of_lt (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
    have hpow : (1 - Real.exp (-1)) ^ (L - 1) ≤ (1 - Real.exp (-(r * x))) ^ (L - 1) :=
      pow_le_pow_left₀ h1_pos h1_le (L - 1)
    have hLpos : 0 ≤ (L : ℝ) * r := by positivity
    calc
      c = ((L : ℝ) * r * (1 - Real.exp (-1)) ^ (L - 1)) * 1 := by ring
      _ ≤ ((L : ℝ) * r * (1 - Real.exp (-(r * x))) ^ (L - 1)) *
            (Real.exp (-(r * x)) * Real.exp (t * x)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow hLpos) hexp_ge zero_le_one
            (mul_nonneg hLpos (pow_nonneg (le_trans h1_pos h1_le) _))
      _ = (L : ℝ) * r * Real.exp (-(r * x)) * (1 - Real.exp (-(r * x))) ^ (L - 1) *
            Real.exp (t * x) := by ring
  rw [integrableOn_const_iff] at hconst_int
  rcases hconst_int with hc0 | hvol
  · exact hc_pos.ne' (eNorm_eq_zero.mp hc0)
  · simp [Real.volume_Ioi] at hvol

end ProbabilityTheory

end
