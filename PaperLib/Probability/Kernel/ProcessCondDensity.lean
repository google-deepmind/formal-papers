module

public import PaperLib.Probability.Kernel.ConditionalDensity
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import Mathlib.Probability.ConditionalExpectation
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Process Marginal and Conditional Densities, Cesàro Bounds, and Orthogonality

This module develops process-level Lebesgue marginal and conditional densities on $\mathbb{R}$,
Cesàro conditional density averaging and Cauchy–Schwarz–Tonelli $L^2$ kernel bounds, Markov tower
pull-out identities, and finite-set martingale-difference $L^2$ orthogonality.

## Main declarations

- `ProbabilityTheory.IsMarginalDensity`,
  `ProbabilityTheory.isMarginalDensity_iff_map_eq_withDensity`,
  `ProbabilityTheory.HasLaw.isMarginalDensity_gammaPDFReal`,
  `ProbabilityTheory.HasLaw.isMarginalDensity_gaussianPDFReal`: marginal Lebesgue densities over
  $\mathbb{R}$ and Gamma/Gaussian/bivariate bridges.
- `ProbabilityTheory.IsCondDensity`, `ProbabilityTheory.isCondDensity_const_of_indep`,
  `ProbabilityTheory.exists_isCondDensity_of_indep`,
  `ProbabilityTheory.HasBivariatePDF.isCondDensity`,
  `ProbabilityTheory.IsCondDensity.sum_condExp_sub_integral_ae_eq`: conditional Lebesgue densities
  given arbitrary sub-$\sigma$-algebras and centered finite-sum density formulas.
- `ProbabilityTheory.abs_integral_mul_sub_le_sSup`,
  `ProbabilityTheory.abs_integral_mul_sub_le_norm`,
  `ProbabilityTheory.integral_sq_integral_mul_le`,
  `ProbabilityTheory.integral_sq_integral_mul_sub_le`: uniform kernel contractions and
  Cauchy–Schwarz–Tonelli $L^2$ bounds.
- `ProbabilityTheory.condExp_mul_comp_ae_eq_condExp_condExp_mul`,
  `ProbabilityTheory.condExp_sub_mul_sq_ae_eq`,
  `ProbabilityTheory.condExp_sub_condExp_sq_ae_le`,
  `ProbabilityTheory.integral_sum_sq_eq_sum_integral_sq`: Markov tower pull-outs, conditional
  variance contractions, and finite-set martingale-difference $L^2$ orthogonality.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ZeroAtInfty

section MarginalAndConditionalDensities

variable {Ω : Type*} {m₀ : MeasurableSpace Ω}

/-- `ProbabilityTheory.IsMarginalDensity P X f` asserts that $f : \mathbb{R} \to \mathbb{R}$ is a
nonnegative Lebesgue probability density on $\mathbb{R}$ representing the law of $X$ under $P$ via
Bochner integrability equivalence and integral identities for all Borel $g$. -/
def IsMarginalDensity (P : Measure[m₀] Ω) (X : Ω → ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ y, 0 ≤ f y) ∧ Integrable f volume ∧ ∫ y, f y = 1 ∧
    (∀ g : ℝ → ℝ, Measurable g → (Integrable (g ∘ X) P ↔ Integrable (fun y ↦ g y * f y) volume)) ∧
    (∀ g : ℝ → ℝ, Measurable g → Integrable (g ∘ X) P → ∫ ω, g (X ω) ∂P = ∫ y, g y * f y)

lemma isMarginalDensity_def (P : Measure[m₀] Ω) (X : Ω → ℝ) (f : ℝ → ℝ) :
    IsMarginalDensity P X f = ((∀ y, 0 ≤ f y) ∧ Integrable f volume ∧ ∫ y, f y = 1 ∧
      (∀ g : ℝ → ℝ, Measurable g → (Integrable (g ∘ X) P ↔ Integrable (fun y ↦ g y * f y) volume)) ∧
      (∀ g : ℝ → ℝ, Measurable g → Integrable (g ∘ X) P → ∫ ω, g (X ω) ∂P = ∫ y, g y * f y)) :=
  rfl

@[simp, grind =]
lemma isMarginalDensity_iff {P : Measure[m₀] Ω} {X : Ω → ℝ} {f : ℝ → ℝ} :
    IsMarginalDensity P X f ↔ (∀ y, 0 ≤ f y) ∧ Integrable f volume ∧ ∫ y, f y = 1 ∧
      (∀ g : ℝ → ℝ, Measurable g → (Integrable (g ∘ X) P ↔ Integrable (fun y ↦ g y * f y) volume)) ∧
      (∀ g : ℝ → ℝ, Measurable g → Integrable (g ∘ X) P → ∫ ω, g (X ω) ∂P = ∫ y, g y * f y) :=
  Iff.rfl

lemma IsMarginalDensity.nonneg {P : Measure[m₀] Ω} {X : Ω → ℝ} {f : ℝ → ℝ}
    (h : IsMarginalDensity P X f) (y : ℝ) : 0 ≤ f y := h.1 y

lemma IsMarginalDensity.integrable {P : Measure[m₀] Ω} {X : Ω → ℝ} {f : ℝ → ℝ}
    (h : IsMarginalDensity P X f) : Integrable f volume := h.2.1

lemma IsMarginalDensity.integral_eq_one {P : Measure[m₀] Ω} {X : Ω → ℝ} {f : ℝ → ℝ}
    (h : IsMarginalDensity P X f) : ∫ y, f y = 1 := h.2.2.1

lemma IsMarginalDensity.integrable_comp_iff {P : Measure[m₀] Ω} {X : Ω → ℝ} {f : ℝ → ℝ}
    (h : IsMarginalDensity P X f) {g : ℝ → ℝ} (hg : Measurable g) :
    Integrable (g ∘ X) P ↔ Integrable (fun y ↦ g y * f y) volume := h.2.2.2.1 g hg

lemma IsMarginalDensity.integral_comp_eq {P : Measure[m₀] Ω} {X : Ω → ℝ} {f : ℝ → ℝ}
    (h : IsMarginalDensity P X f) {g : ℝ → ℝ} (hg : Measurable g)
    (hint : Integrable (g ∘ X) P) : ∫ ω, g (X ω) ∂P = ∫ y, g y * f y := h.2.2.2.2 g hg hint

/-- A measure admitting `ProbabilityTheory.IsMarginalDensity` is a probability measure. -/
theorem IsMarginalDensity.isProbabilityMeasure {P : Measure[m₀] Ω} {X : Ω → ℝ} {f : ℝ → ℝ}
    (h : IsMarginalDensity P X f) : IsProbabilityMeasure P := by
  have h1 : Integrable (fun _ : Ω ↦ (1 : ℝ)) P :=
    (h.integrable_comp_iff measurable_const).mpr (by simpa using h.integrable)
  have hfin : IsFiniteMeasure P :=
    ((integrable_const_iff (c := (1 : ℝ))).mp h1).resolve_left one_ne_zero
  have hmass : P.real univ = 1 := by
    simpa [h.integral_eq_one] using h.integral_comp_eq measurable_const h1
  exact ⟨by rw [← ofReal_measureReal (measure_ne_top P univ), hmass, ENNReal.ofReal_one]⟩

/-- A random variable admitting `ProbabilityTheory.IsMarginalDensity` is $P$-a.e. measurable. -/
theorem IsMarginalDensity.aemeasurable {P : Measure[m₀] Ω} {X : Ω → ℝ} {f : ℝ → ℝ}
    (h : IsMarginalDensity P X f) : AEMeasurable X P := by
  have harc : Integrable (fun y ↦ Real.arctan y * f y) volume := by
    refine (h.integrable.const_mul (Real.pi / 2)).mono'
      (Real.continuous_arctan.aestronglyMeasurable.mul h.integrable.aestronglyMeasurable) ?_
    filter_upwards with y
    have habs : |Real.arctan y| ≤ Real.pi / 2 :=
      abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan y).le, (Real.arctan_lt_pi_div_two y).le⟩
    calc ‖Real.arctan y * f y‖ = |Real.arctan y| * f y := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nonneg y)]
      _ ≤ (Real.pi / 2) * f y := mul_le_mul_of_nonneg_right habs (h.nonneg y)
  have h_ae : AEMeasurable (Real.arctan ∘ X) P :=
    ((h.integrable_comp_iff Real.continuous_arctan.measurable).mpr
      harc).aestronglyMeasurable.aemeasurable
  have htan : Measurable Real.tan := by
    have heq : Real.tan = fun x ↦ Real.sin x / Real.cos x :=
      funext fun x ↦ Real.tan_eq_sin_div_cos (x := x)
    rw [heq]; exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable
  simpa [Function.comp_def, Real.tan_arctan] using htan.comp_aemeasurable h_ae

/-- Pushforward `withDensity` representation of `ProbabilityTheory.IsMarginalDensity`. -/
theorem IsMarginalDensity.map_eq_withDensity {P : Measure[m₀] Ω} {X : Ω → ℝ} {f : ℝ → ℝ}
    (h : IsMarginalDensity P X f) :
    P.map X = volume.withDensity (fun y ↦ ENNReal.ofReal (f y)) := by
  have hP := h.isProbabilityMeasure
  have hX := h.aemeasurable
  have hfin : IsFiniteMeasure (volume.withDensity (fun y ↦ ENNReal.ofReal (f y))) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal h.integrable (.of_forall h.nonneg), h.integral_eq_one,
      ENNReal.ofReal_one]
    exact ENNReal.one_lt_top⟩
  refine Measure.ext fun s hs ↦ ?_
  have hg_int : Integrable (fun y ↦ s.indicator (fun _ ↦ (1 : ℝ)) y * f y) volume := by
    refine h.integrable.mono' ((measurable_const.indicator hs).aestronglyMeasurable.mul
      h.integrable.aestronglyMeasurable) ?_
    filter_upwards with y
    by_cases hy : y ∈ s <;> simp [hy, abs_of_nonneg (h.nonneg y), h.nonneg y]
  have hcomp_int := (h.integrable_comp_iff (measurable_const.indicator hs)).mpr hg_int
  have hreal : (P.map X).real s = (volume.withDensity (fun y ↦ ENNReal.ofReal (f y))).real s := by
    have hmap_ind : (P.map X).real s = ∫ y, s.indicator (fun _ ↦ (1 : ℝ)) y ∂(P.map X) := by
      rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
    rw [hmap_ind, integral_map hX (measurable_const.indicator hs).aestronglyMeasurable,
      TauCeti.MeasureTheory.measureReal_withDensity_ofReal (.of_forall h.nonneg)
        hs.nullMeasurableSet h.integrable.aestronglyMeasurable.aemeasurable.restrict,
      ← integral_indicator hs]
    convert h.integral_comp_eq (measurable_const.indicator hs) hcomp_int using 2
    ext y; by_cases hy : y ∈ s <;> simp [hy]
  rw [← ofReal_measureReal (measure_ne_top (P.map X) s),
    ← ofReal_measureReal (measure_ne_top _ s), hreal]

/-- Characterization of `ProbabilityTheory.IsMarginalDensity` via `IsProbabilityMeasure` and
`Measure.withDensity`. -/
theorem isMarginalDensity_iff_map_eq_withDensity {P : Measure[m₀] Ω} {X : Ω → ℝ} {f : ℝ → ℝ}
    (hf_nn : ∀ y, 0 ≤ f y) (hf_meas : AEMeasurable f volume) :
    IsMarginalDensity P X f ↔
      IsProbabilityMeasure P ∧ P.map X = volume.withDensity (fun y ↦ ENNReal.ofReal (f y)) := by
  refine ⟨fun h ↦ ⟨h.isProbabilityMeasure, h.map_eq_withDensity⟩, fun ⟨hP, hmap⟩ ↦ ?_⟩
  have hX : AEMeasurable X P := by
    by_contra hnot
    rw [Measure.map_of_not_aemeasurable_of_ne_zero hnot (NeZero.ne P)] at hmap
    have hsing := congrArg (fun μ : Measure ℝ ↦ μ {Classical.ofNonempty}) hmap
    simp only [Measure.dirac_apply' _ (MeasurableSet.singleton _),
      Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply] at hsing
    have h0 : (volume.withDensity (fun y ↦ ENNReal.ofReal (f y))) {Classical.ofNonempty} = 0 :=
      measure_singleton _
    exact one_ne_zero (hsing.trans h0)
  have hnu_prob : IsProbabilityMeasure (volume.withDensity (fun y ↦ ENNReal.ofReal (f y))) := ⟨by
    rw [← hmap, Measure.map_apply_of_aemeasurable hX MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  have hf_int : Integrable f volume :=
    TauCeti.MeasureTheory.integrable_of_eq_withDensity rfl hf_meas (.of_forall hf_nn)
  have hf_one : ∫ y, f y = 1 := by
    have hu := TauCeti.MeasureTheory.measureReal_withDensity_ofReal
      (μ := volume) (.of_forall hf_nn) MeasurableSet.univ.nullMeasurableSet hf_meas.restrict
    simpa [probReal_univ] using hu.symm
  refine ⟨hf_nn, hf_int, hf_one, fun g hg ↦ ?_, fun g hg _ ↦ ?_⟩
  · rw [← integrable_map_measure hg.aestronglyMeasurable hX, hmap,
      TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hf_meas (.of_forall hf_nn)]
    exact integrable_congr (.of_forall fun y ↦ mul_comm (f y) (g y))
  · rw [← integral_map hX hg.aestronglyMeasurable, hmap,
      TauCeti.MeasureTheory.integral_withDensity_ofReal hf_meas (.of_forall hf_nn)]
    exact integral_congr_ae (.of_forall fun y ↦ mul_comm (f y) (g y))

/-- Pushforward `ProbabilityTheory.HasLaw` from `ProbabilityTheory.IsMarginalDensity`. -/
theorem IsMarginalDensity.hasLaw {P : Measure[m₀] Ω} {X : Ω → ℝ} {f : ℝ → ℝ}
    (h : IsMarginalDensity P X f) :
    HasLaw X (volume.withDensity (fun y ↦ ENNReal.ofReal (f y))) P :=
  ⟨h.aemeasurable, h.map_eq_withDensity⟩

/-- Radon–Nikodym `MeasureTheory.HasPDF` from `ProbabilityTheory.IsMarginalDensity`. -/
theorem IsMarginalDensity.hasPDF {P : Measure[m₀] Ω} {X : Ω → ℝ} {f : ℝ → ℝ}
    (h : IsMarginalDensity P X f) : HasPDF X P volume :=
  h.hasLaw.hasPDF h.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal

/-- Radon–Nikodym `MeasureTheory.pdf` identity under `ProbabilityTheory.IsMarginalDensity`. -/
theorem IsMarginalDensity.pdf_ae_eq {P : Measure[m₀] Ω} {X : Ω → ℝ} {f : ℝ → ℝ}
    (h : IsMarginalDensity P X f) : pdf X P =ᵐ[volume] fun y ↦ ENNReal.ofReal (f y) :=
  h.hasLaw.pdf_eq h.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal

/-- A Gamma-distributed random variable with positive shape and rate has `gammaPDFReal a r`. -/
theorem HasLaw.isMarginalDensity_gammaPDFReal {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hX : HasLaw X (gammaMeasure a r) P) :
    IsMarginalDensity P X (gammaPDFReal a r) := by
  rw [isMarginalDensity_iff_map_eq_withDensity (gammaPDFReal_nonneg ha hr)
    (measurable_gammaPDFReal a r).aemeasurable]
  have hmp := hX.map_eq
  rw [gammaMeasure] at hmp
  exact ⟨inferInstance, hmp⟩

/-- A nondegenerate Gaussian random variable has marginal density `gaussianPDFReal μ v`. -/
theorem HasLaw.isMarginalDensity_gaussianPDFReal {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hX : HasLaw X (gaussianReal μ v) P) :
    IsMarginalDensity P X (gaussianPDFReal μ v) := by
  rw [isMarginalDensity_iff_map_eq_withDensity (gaussianPDFReal_nonneg μ v)
    (measurable_gaussianPDFReal μ v).aemeasurable]
  exact ⟨inferInstance, by
    simpa only [gaussianReal_of_var_ne_zero μ hv, gaussianPDF_def] using hX.map_eq⟩

/-- First marginal density of a pair satisfying `ProbabilityTheory.HasBivariatePDF`. -/
theorem HasBivariatePDF.isMarginalDensity_fst {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} {g : ℝ → ℝ → ℝ} (h : HasBivariatePDF X Y P g) :
    IsMarginalDensity P X (fun x ↦ ∫ y, g x y) := by
  rw [isMarginalDensity_iff_map_eq_withDensity
    (fun x ↦ integral_nonneg fun y ↦ h.nonneg x y)
    h.integrable_marginal_fst.aestronglyMeasurable.aemeasurable]
  exact ⟨inferInstance, h.map_fst_eq_withDensity⟩

/-- Second marginal density of a pair satisfying `ProbabilityTheory.HasBivariatePDF`. -/
theorem HasBivariatePDF.isMarginalDensity_snd {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} {g : ℝ → ℝ → ℝ} (h : HasBivariatePDF X Y P g) :
    IsMarginalDensity P Y (fun y ↦ ∫ x, g x y) :=
  h.swap.isMarginalDensity_fst

/-- `ProbabilityTheory.IsCondDensity P m X f_cond` asserts that `f_cond ω` is $P$-a.e. a
nonnegative unit-mass Lebesgue probability density representing `P[g ∘ X | m]` for every Borel
`g : ℝ → ℝ` with `g ∘ X ∈ L¹(P)`. -/
def IsCondDensity (P : Measure[m₀] Ω) (m : MeasurableSpace Ω) (X : Ω → ℝ)
    (f_cond : Ω → ℝ → ℝ) : Prop :=
  (∀ᵐ ω ∂P, ∀ y, 0 ≤ f_cond ω y) ∧ (∀ᵐ ω ∂P, Integrable (f_cond ω) volume) ∧
    (∀ᵐ ω ∂P, ∫ y, f_cond ω y = 1) ∧
    ∀ g : ℝ → ℝ, Measurable g → Integrable (g ∘ X) P →
      (∀ᵐ ω ∂P, Integrable (fun y ↦ g y * f_cond ω y) volume) ∧
        P[fun ω ↦ g (X ω) | m] =ᵐ[P] fun ω ↦ ∫ y, g y * f_cond ω y

lemma isCondDensity_def (P : Measure[m₀] Ω) (m : MeasurableSpace Ω) (X : Ω → ℝ)
    (f_cond : Ω → ℝ → ℝ) :
    IsCondDensity P m X f_cond =
      ((∀ᵐ ω ∂P, ∀ y, 0 ≤ f_cond ω y) ∧ (∀ᵐ ω ∂P, Integrable (f_cond ω) volume) ∧
        (∀ᵐ ω ∂P, ∫ y, f_cond ω y = 1) ∧
        ∀ g : ℝ → ℝ, Measurable g → Integrable (g ∘ X) P →
          (∀ᵐ ω ∂P, Integrable (fun y ↦ g y * f_cond ω y) volume) ∧
            P[fun ω ↦ g (X ω) | m] =ᵐ[P] fun ω ↦ ∫ y, g y * f_cond ω y) := rfl

@[simp, grind =]
lemma isCondDensity_iff {P : Measure[m₀] Ω} {m : MeasurableSpace Ω} {X : Ω → ℝ}
    {f_cond : Ω → ℝ → ℝ} :
    IsCondDensity P m X f_cond ↔
      (∀ᵐ ω ∂P, ∀ y, 0 ≤ f_cond ω y) ∧ (∀ᵐ ω ∂P, Integrable (f_cond ω) volume) ∧
        (∀ᵐ ω ∂P, ∫ y, f_cond ω y = 1) ∧
        ∀ g : ℝ → ℝ, Measurable g → Integrable (g ∘ X) P →
          (∀ᵐ ω ∂P, Integrable (fun y ↦ g y * f_cond ω y) volume) ∧
            P[fun ω ↦ g (X ω) | m] =ᵐ[P] fun ω ↦ ∫ y, g y * f_cond ω y := Iff.rfl

lemma IsCondDensity.ae_nonneg {P : Measure[m₀] Ω} {m : MeasurableSpace Ω} {X : Ω → ℝ}
    {f_cond : Ω → ℝ → ℝ} (h : IsCondDensity P m X f_cond) : ∀ᵐ ω ∂P, ∀ y, 0 ≤ f_cond ω y := h.1

lemma IsCondDensity.ae_integrable {P : Measure[m₀] Ω} {m : MeasurableSpace Ω} {X : Ω → ℝ}
    {f_cond : Ω → ℝ → ℝ} (h : IsCondDensity P m X f_cond) :
    ∀ᵐ ω ∂P, Integrable (f_cond ω) volume := h.2.1

lemma IsCondDensity.ae_integral_eq_one {P : Measure[m₀] Ω} {m : MeasurableSpace Ω} {X : Ω → ℝ}
    {f_cond : Ω → ℝ → ℝ} (h : IsCondDensity P m X f_cond) : ∀ᵐ ω ∂P, ∫ y, f_cond ω y = 1 := h.2.2.1

lemma IsCondDensity.ae_integrable_mul {P : Measure[m₀] Ω} {m : MeasurableSpace Ω} {X : Ω → ℝ}
    {f_cond : Ω → ℝ → ℝ} (h : IsCondDensity P m X f_cond) {g : ℝ → ℝ} (hg : Measurable g)
    (hint : Integrable (g ∘ X) P) : ∀ᵐ ω ∂P, Integrable (fun y ↦ g y * f_cond ω y) volume :=
  (h.2.2.2 g hg hint).1

lemma IsCondDensity.condExp_comp_ae_eq {P : Measure[m₀] Ω} {m : MeasurableSpace Ω} {X : Ω → ℝ}
    {f_cond : Ω → ℝ → ℝ} (h : IsCondDensity P m X f_cond) {g : ℝ → ℝ} (hg : Measurable g)
    (hint : Integrable (g ∘ X) P) :
    P[fun ω ↦ g (X ω) | m] =ᵐ[P] fun ω ↦ ∫ y, g y * f_cond ω y := (h.2.2.2 g hg hint).2

/-- Law of total expectation from `ProbabilityTheory.IsCondDensity`. -/
theorem IsCondDensity.integral_comp_eq {P : Measure[m₀] Ω} {m : MeasurableSpace Ω}
    (hm : m ≤ m₀) [SigmaFinite (P.trim hm)] {X : Ω → ℝ} {f_cond : Ω → ℝ → ℝ}
    (h : IsCondDensity P m X f_cond) {g : ℝ → ℝ} (hg : Measurable g)
    (hint : Integrable (g ∘ X) P) : ∫ ω, g (X ω) ∂P = ∫ ω, (∫ y, g y * f_cond ω y) ∂P := by
  rw [← integral_condExp hm (μ := P) (m := m) (f := fun ω ↦ g (X ω))]
  exact integral_congr_ae (h.condExp_comp_ae_eq hg hint)

/-- If $X$ is measurable and independent of $m$ with marginal density $f$, then the constant
family `fun _ ↦ f` is a conditional density of $X$ given $m$. -/
theorem isCondDensity_const_of_indep {P : Measure[m₀] Ω} {m : MeasurableSpace Ω}
    (hm : m ≤ m₀) {X : Ω → ℝ} {f : ℝ → ℝ} (hX : Measurable[m₀] X)
    (hindep : Indep (MeasurableSpace.comap X inferInstance) m P)
    (hmarg : IsMarginalDensity P X f) : IsCondDensity P m X (fun _ ↦ f) := by
  have hP := hmarg.isProbabilityMeasure
  refine ⟨.of_forall fun _ ↦ hmarg.nonneg, .of_forall fun _ ↦ hmarg.integrable,
    .of_forall fun _ ↦ hmarg.integral_eq_one,
    fun g hg hint ↦ ⟨.of_forall fun _ ↦ (hmarg.integrable_comp_iff hg).mp hint, ?_⟩⟩
  have hsm : StronglyMeasurable[MeasurableSpace.comap X inferInstance] (fun ω ↦ g (X ω)) :=
    hg.stronglyMeasurable.comp_measurable (measurable_iff_comap_le.mpr le_rfl)
  exact (condExp_indep_eq hX.comap_le hm hsm hindep).trans
    (.of_forall fun _ ↦ hmarg.integral_comp_eq hg hint)

/-- Existence of a conditional density when $X$ is independent of $m$ and admits a marginal
density. -/
theorem exists_isCondDensity_of_indep {P : Measure[m₀] Ω} {m : MeasurableSpace Ω}
    (hm : m ≤ m₀) {X : Ω → ℝ} {f : ℝ → ℝ} (hX : Measurable[m₀] X)
    (hindep : Indep (MeasurableSpace.comap X inferInstance) m P)
    (hmarg : IsMarginalDensity P X f) : ∃ f_cond : Ω → ℝ → ℝ, IsCondDensity P m X f_cond :=
  ⟨fun _ ↦ f, isCondDensity_const_of_indep hm hX hindep hmarg⟩

/-- Under `ProbabilityTheory.HasBivariatePDF U V P g` on a finite measure space,
`(ω, v) ↦ condPDF g (U ω) v` is a conditional density of `V` given `σ(U)`. -/
theorem HasBivariatePDF.isCondDensity {P : Measure[m₀] Ω} [IsFiniteMeasure P] {U V : Ω → ℝ}
    {g : ℝ → ℝ → ℝ} (h : HasBivariatePDF U V P g) :
    IsCondDensity P (MeasurableSpace.comap U inferInstance) V (fun ω v ↦ condPDF g (U ω) v) := by
  have hae_pos : ∀ᵐ ω ∂P, Integrable (g (U ω)) volume ∧ 0 < ∫ t, g (U ω) t :=
    ae_of_ae_map h.measurable_left.aemeasurable h.ae_map_integrable_and_integral_pos
  refine ⟨.of_forall fun ω v ↦ condPDF_nonneg (h.nonneg (U ω)) v, ?_, ?_, fun φ hφ hint ↦ ⟨?_, ?_⟩⟩
  · filter_upwards [hae_pos] with ω ⟨hgu, _⟩ using integrable_condPDF hgu
  · filter_upwards [hae_pos] with ω ⟨hgu, hpos⟩ using integral_condPDF_eq_one hgu hpos
  · have hprod_int : Integrable (fun p : ℝ × ℝ ↦ φ p.2) (P.map (fun ω ↦ (U ω, V ω))) :=
      (integrable_map_measure (hφ.comp measurable_snd).aestronglyMeasurable
        (h.measurable_left.prodMk h.measurable_right).aemeasurable).mpr hint
    have hwd : P.map (fun ω ↦ (U ω, V ω)) =
        volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Function.uncurry g p)) :=
      h.map_eq_withDensity
    rw [hwd, TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
      h.measurable_uncurry.aemeasurable (.of_forall fun p ↦ h.nonneg p.1 p.2)] at hprod_int
    have hprod_mul : Integrable (fun p : ℝ × ℝ ↦ g p.1 p.2 * φ p.2) (volume.prod volume) := by
      rw [Measure.volume_eq_prod] at hprod_int
      exact hprod_int.congr (.of_forall fun ⟨_, _⟩ ↦ by simp [smul_eq_mul])
    have hmap_ac : P.map U ≪ volume := by
      rw [h.map_fst_eq_withDensity]; exact withDensity_absolutelyContinuous _ _
    have hP_ae : ∀ᵐ ω ∂P, Integrable (fun v ↦ g (U ω) v * φ v) volume :=
      ae_of_ae_map h.measurable_left.aemeasurable (hmap_ac.ae_le hprod_mul.prod_right_ae)
    filter_upwards [hP_ae, hae_pos] with ω hφg ⟨hgu, hpos⟩
    have hcongr : (fun v ↦ φ v * condPDF g (U ω) v) =
        fun v ↦ (∫ t, g (U ω) t)⁻¹ * (g (U ω) v * φ v) := by
      ext v; rw [condPDF_of_integrable_of_integral_ne_zero hgu hpos.ne']; ring
    rw [hcongr]; exact hφg.const_mul _
  · exact h.condExp_comp_ae_eq_integral_condPDF hφ hint

/-- Finite-sum centered representation for conditional densities vs a common marginal density. -/
theorem IsCondDensity.sum_condExp_sub_integral_ae_eq {P : Measure[m₀] Ω}
    {ι : Type*} (s : Finset ι) {m : ι → MeasurableSpace Ω} {X : ι → Ω → ℝ}
    {f_cond : ι → Ω → ℝ → ℝ} {f : ℝ → ℝ}
    (hc : ∀ t ∈ s, IsCondDensity P (m t) (X t) (f_cond t))
    (hmarg : ∀ t ∈ s, IsMarginalDensity P (X t) f)
    {g : ℝ → ℝ} (hg : Measurable g) (hint : ∀ t ∈ s, Integrable (g ∘ X t) P) :
    ∀ᵐ ω ∂P, (∑ t ∈ s, (P[fun ω' ↦ g (X t ω') | m t] ω - ∫ ω', g (X t ω') ∂P)) =
      ∫ y, g y * (∑ t ∈ s, f_cond t ω y - (s.card : ℝ) * f y) := by
  have hae_ce : ∀ᵐ ω ∂P, ∀ t ∈ s, P[fun ω' ↦ g (X t ω') | m t] ω = ∫ y, g y * f_cond t ω y :=
    (ae_ball_iff s.countable_toSet).mpr fun t ht ↦ (hc t ht).condExp_comp_ae_eq hg (hint t ht)
  have hae_int : ∀ᵐ ω ∂P, ∀ t ∈ s, Integrable (fun y ↦ g y * f_cond t ω y) volume :=
    (ae_ball_iff s.countable_toSet).mpr fun t ht ↦ (hc t ht).ae_integrable_mul hg (hint t ht)
  filter_upwards [hae_ce, hae_int] with ω hce h_int_ω
  have hdiff_eq : ∑ t ∈ s, (P[fun ω' ↦ g (X t ω') | m t] ω - ∫ ω', g (X t ω') ∂P) =
      ∑ t ∈ s, ∫ y, (fun y ↦ g y * f_cond t ω y - g y * f y) y := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [hce t ht, (hmarg t ht).integral_comp_eq hg (hint t ht),
      ← integral_sub (h_int_ω t ht) (((hmarg t ht).integrable_comp_iff hg).mp (hint t ht))]
  rw [hdiff_eq, ← integral_finsetSum s (f := fun t y ↦ g y * f_cond t ω y - g y * f y) fun t ht ↦
    (h_int_ω t ht).sub (((hmarg t ht).integrable_comp_iff hg).mp (hint t ht))]
  congr 1; ext y
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub, Finset.mul_sum]; ring

section MarginalCondDensityWitnesses

private lemma integral_singleton_indicator_mul_eq_zero (c : ℝ) (f : ℝ → ℝ) :
    ∫ y, ({c} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) y * f y = 0 := by
  have h_ae : (fun y : ℝ ↦ ({c} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) y * f y) =ᵐ[volume] 0 := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton c)] with y hy
    simp [Set.mem_compl_iff, Set.mem_singleton_iff] at hy; simp [hy]
  rw [integral_congr_ae h_ae]; simp

/-- The identity random variable under `gammaMeasure 2 1` has `gammaPDFReal 2 1`. -/
theorem isMarginalDensity_id_gammaMeasure_two_one :
    IsMarginalDensity (gammaMeasure 2 1) id (gammaPDFReal 2 1) := by
  have : IsProbabilityMeasure (gammaMeasure 2 1) :=
    isProbabilityMeasure_gammaMeasure zero_lt_two zero_lt_one
  exact (HasLaw.id (μ := gammaMeasure 2 1)).isMarginalDensity_gammaPDFReal zero_lt_two zero_lt_one

/-- The identity random variable under `gaussianReal 0 1` has `gaussianPDFReal 0 1`. -/
theorem isMarginalDensity_id_gaussianReal_zero_one :
    IsMarginalDensity (gaussianReal 0 1) id (gaussianPDFReal 0 1) :=
  (HasLaw.id (μ := gaussianReal 0 1)).isMarginalDensity_gaussianPDFReal one_ne_zero

/-- Nontrivial positive witness for `ProbabilityTheory.IsMarginalDensity`. -/
theorem exists_nontrivial_isMarginalDensity :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (X : Ω → ℝ) (f : ℝ → ℝ), IsMarginalDensity P X f := by
  have : IsProbabilityMeasure (gammaMeasure 2 1) :=
    isProbabilityMeasure_gammaMeasure zero_lt_two zero_lt_one
  exact ⟨ℝ, inferInstance, inferInstance, gammaMeasure 2 1, this, id, gammaPDFReal 2 1,
    isMarginalDensity_id_gammaMeasure_two_one⟩

/-- No constant random variable on a probability space admits a marginal Lebesgue density. -/
theorem not_isMarginalDensity_const {P : Measure[m₀] Ω} [IsProbabilityMeasure P] (c : ℝ)
    (f : ℝ → ℝ) : ¬ IsMarginalDensity P (fun _ ↦ c) f := by
  intro h
  have hg : Measurable (({c} : Set ℝ).indicator fun _ ↦ (1 : ℝ)) :=
    measurable_const.indicator (MeasurableSet.singleton c)
  have heq := h.integral_comp_eq hg (integrable_const _)
  rw [integral_singleton_indicator_mul_eq_zero] at heq; simp at heq

/-- A Dirac measure `Measure.dirac c` does not admit a marginal Lebesgue density. -/
theorem not_isMarginalDensity_dirac (c : ℝ) (f : ℝ → ℝ) :
    ¬ IsMarginalDensity (Measure.dirac c) id f := by
  intro h
  have hg : Measurable (({c} : Set ℝ).indicator fun _ ↦ (1 : ℝ)) :=
    measurable_const.indicator (MeasurableSet.singleton c)
  have hint : Integrable (({c} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) ∘ id) (Measure.dirac c) :=
    Integrable.of_bound hg.aestronglyMeasurable 1
      (.of_forall fun x ↦ by by_cases hx : x = c <;> simp [hx])
  have heq := h.integral_comp_eq hg hint
  dsimp only [id_eq] at heq
  rw [integral_singleton_indicator_mul_eq_zero, integral_dirac' _ _ hg.stronglyMeasurable] at heq
  simp at heq

/-- Negative separation witness for `ProbabilityTheory.IsMarginalDensity`. -/
theorem exists_not_isMarginalDensity :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (X : Ω → ℝ) (f : ℝ → ℝ), ¬ IsMarginalDensity P X f :=
  ⟨ℝ, inferInstance, inferInstance, Measure.dirac 0, inferInstance, id, gaussianPDFReal 0 1,
    not_isMarginalDensity_dirac 0 (gaussianPDFReal 0 1)⟩

/-- Nontrivial positive witness for `ProbabilityTheory.IsCondDensity` via independence from `⊥`. -/
theorem exists_nontrivial_isCondDensity :
    ∃ (Ω : Type) (m₀ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure[m₀] Ω)
      (_ : IsProbabilityMeasure P) (m : MeasurableSpace Ω) (_ : m ≤ m₀) (X : Ω → ℝ)
      (f_cond : Ω → ℝ → ℝ), IsCondDensity P m X f_cond := by
  refine ⟨ℝ, inferInstance, inferInstance, gaussianReal 0 1, inferInstance, ⊥, bot_le, id,
    fun _ ↦ gaussianPDFReal 0 1,
    isCondDensity_const_of_indep bot_le measurable_id ?_
      isMarginalDensity_id_gaussianReal_zero_one⟩
  rw [Indep_iff]
  intro s t _ ht
  rcases (MeasurableSpace.measurableSet_bot_iff (s := t)).mp ht with rfl | rfl <;> simp

/-- No constant random variable admits a conditional Lebesgue density given `m ≤ m₀`. -/
theorem not_isCondDensity_const {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ m₀) (c : ℝ) (f_cond : Ω → ℝ → ℝ) :
    ¬ IsCondDensity P m (fun _ ↦ c) f_cond := by
  intro h
  have hg : Measurable (({c} : Set ℝ).indicator fun _ ↦ (1 : ℝ)) :=
    measurable_const.indicator (MeasurableSet.singleton c)
  have heq := h.integral_comp_eq hm hg (integrable_const _)
  simp_rw [integral_singleton_indicator_mul_eq_zero] at heq
  simp at heq

/-- A Dirac point mass `Measure.dirac c` does not admit a conditional Lebesgue density given any
sub-$\sigma$-algebra `m ≤ Real.measurableSpace`. -/
theorem not_isCondDensity_dirac (c : ℝ) {m : MeasurableSpace ℝ}
    (hm : m ≤ Real.measurableSpace) (f_cond : ℝ → ℝ → ℝ) :
    ¬ IsCondDensity (@Measure.dirac ℝ Real.measurableSpace c) m id f_cond := by
  intro h
  refine not_isCondDensity_const (P := @Measure.dirac ℝ Real.measurableSpace c) hm c f_cond ?_
  refine ⟨h.ae_nonneg, h.ae_integrable, h.ae_integral_eq_one, fun g hg hint ↦ ?_⟩
  have hid_eq : (fun ω : ℝ ↦ g (id ω)) =ᵐ[@Measure.dirac ℝ Real.measurableSpace c] fun _ ↦ g c :=
    (@ae_dirac_iff ℝ Real.measurableSpace c _
      (hg (@MeasurableSet.singleton ℝ Real.measurableSpace _ (g c)))).mpr rfl
  have hint' : Integrable (g ∘ id) (@Measure.dirac ℝ Real.measurableSpace c) :=
    hint.congr hid_eq.symm
  exact ⟨h.ae_integrable_mul hg hint',
    (condExp_congr_ae hid_eq.symm).trans (h.condExp_comp_ae_eq hg hint')⟩

end MarginalCondDensityWitnesses

end MarginalAndConditionalDensities

section CesaroKernelBounds

/-- Integrability of `y ↦ K y * h y` when `K ≥ 0` is integrable and `h` is a.e. measurable and
globally bounded. -/
theorem integrable_mul_of_abs_le {K h : ℝ → ℝ} (hK_nn : ∀ y, 0 ≤ K y)
    (hK_int : Integrable K volume) (hh : AEStronglyMeasurable h volume) {M : ℝ}
    (hb : ∀ y, |h y| ≤ M) : Integrable (fun y ↦ K y * h y) volume := by
  refine (hK_int.const_mul M).mono' (hK_int.aestronglyMeasurable.mul hh) ?_
  filter_upwards with y
  calc ‖K y * h y‖ = K y * |h y| := by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn y)]
    _ ≤ K y * M := mul_le_mul_of_nonneg_left (hb y) (hK_nn y)
    _ = M * K y := mul_comm _ _

/-- Kernel sup-norm contraction: for a nonnegative unit-mass kernel $K$ and a function $h$
bounded globally by $M$, $\lvert \int K(y)\,h(y)\,dy \rvert \le M$. -/
theorem abs_integral_mul_le_of_abs_le {K h : ℝ → ℝ} (hK_nn : ∀ y, 0 ≤ K y)
    (hK_int : Integrable K volume) (hK_mass : ∫ y, K y = 1) {M : ℝ}
    (hb : ∀ y, |h y| ≤ M) : |∫ y, K y * h y| ≤ M := by
  have hM : 0 ≤ M := (abs_nonneg (h 0)).trans (hb 0)
  by_cases hint : Integrable (fun y ↦ K y * h y) volume
  · calc |∫ y, K y * h y| = ‖∫ y, K y * h y‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y, ‖K y * h y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, K y * M := integral_mono hint.norm (hK_int.mul_const M) fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn y)]
        exact mul_le_mul_of_nonneg_left (hb y) (hK_nn y)
      _ = M := by rw [integral_mul_const, hK_mass, one_mul]
  · rw [integral_undef hint, abs_zero]; exact hM

/-- Half-line variant of `ProbabilityTheory.abs_integral_mul_le_of_abs_le` for kernels supported on
$[0, \infty)$. -/
theorem abs_integral_mul_le_of_nonneg_abs_le {K h : ℝ → ℝ} (hK_nn : ∀ y, 0 ≤ K y)
    (hK_neg : ∀ y < 0, K y = 0) (hK_int : Integrable K volume) (hK_mass : ∫ y, K y = 1)
    {M : ℝ} (hb : ∀ y ≥ 0, |h y| ≤ M) : |∫ y, K y * h y| ≤ M := by
  have h_eq : (fun y ↦ K y * h y) = fun y ↦ K y * (if 0 ≤ y then h y else 0) := by
    ext y; by_cases hy : 0 ≤ y <;> simp [hy, fun hlt ↦ hK_neg y (not_le.mp hlt)]
  rw [h_eq]
  refine abs_integral_mul_le_of_abs_le hK_nn hK_int hK_mass fun y ↦ ?_
  by_cases hy : 0 ≤ y
  · simpa [hy] using hb y hy
  · simp [hy, (abs_nonneg (h 0)).trans (hb 0 le_rfl)]

/-- Guarded uniform-difference contraction against a nonnegative unit-mass kernel $K$. -/
theorem abs_integral_mul_sub_le_sSup {K g₁ g₂ : ℝ → ℝ} (hK_nn : ∀ y, 0 ≤ K y)
    (hK_int : Integrable K volume) (hK_mass : ∫ y, K y = 1)
    (hb : BddAbove (Set.range fun y ↦ |g₁ y - g₂ y|)) :
    |∫ y, K y * (g₁ y - g₂ y)| ≤ sSup (Set.range fun y ↦ |g₁ y - g₂ y|) :=
  abs_integral_mul_le_of_abs_le hK_nn hK_int hK_mass fun y ↦ le_csSup hb (Set.mem_range_self y)

/-- Uniform-norm contraction on $C_0(\mathbb{R}, \mathbb{R})$ against a nonnegative unit-mass
kernel $K$. -/
theorem abs_integral_mul_sub_le_norm {K : ℝ → ℝ} (hK_nn : ∀ y, 0 ≤ K y)
    (hK_int : Integrable K volume) (hK_mass : ∫ y, K y = 1) (g₁ g₂ : C₀(ℝ, ℝ)) :
    |∫ y, K y * (g₁ y - g₂ y)| ≤ ‖g₁ - g₂‖ :=
  abs_integral_mul_le_of_abs_le hK_nn hK_int hK_mass fun y ↦ by
    simpa [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, Real.norm_eq_abs] using
      BoundedContinuousFunction.norm_coe_le_norm (g₁ - g₂).toBCF y

/-- **Kernel Cauchy–Schwarz–Tonelli $L^2$ bound** over all $\mathbb{R}$. -/
theorem integral_sq_integral_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    {K F : ℝ → ℝ} {H : Ω → ℝ → ℝ} {M C : ℝ} (hK_nn : ∀ y, 0 ≤ K y)
    (hK_int : Integrable K volume) (hK_mass : ∫ y, K y = 1)
    (hF_meas : AEStronglyMeasurable F volume) (hF_bdd : ∀ y, |F y| ≤ M)
    (hH_meas : AEStronglyMeasurable (Function.uncurry H) (P.prod volume))
    (hH_sq_int : ∀ y, Integrable (fun ω ↦ H ω y ^ 2) P)
    (hH_sq_le : ∀ y, ∫ ω, H ω y ^ 2 ∂P ≤ C) :
    ∫ ω, (∫ y, K y * F y * H ω y) ^ 2 ∂P ≤ M ^ 2 * C := by
  let g : Ω × ℝ → ℝ := fun p ↦ K p.2 * H p.1 p.2 ^ 2
  have hg_meas : AEStronglyMeasurable g (P.prod volume) :=
    hK_int.aestronglyMeasurable.comp_snd.mul ((continuous_pow 2).comp_aestronglyMeasurable hH_meas)
  have hg_int : Integrable g (P.prod volume) := by
    rw [integrable_prod_iff' hg_meas]
    refine ⟨.of_forall fun y ↦ (hH_sq_int y).const_mul (K y), ?_⟩
    refine (hK_int.mul_const C).mono' hg_meas.norm.prod_swap.integral_prod_right' ?_
    filter_upwards with y
    have hnorm : (fun ω ↦ ‖g (ω, y)‖) = fun ω ↦ K y * H ω y ^ 2 := by
      ext ω; exact Real.norm_of_nonneg (mul_nonneg (hK_nn y) (sq_nonneg _))
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hnorm,
      integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hH_sq_le y) (hK_nn y)
  let ν : Measure ℝ := volume.withDensity (fun y ↦ ENNReal.ofReal (K y))
  have hν_univ : ν univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hK_int (.of_forall hK_nn), hK_mass, ENNReal.ofReal_one]
  have hν_real : ν.real univ = 1 := by rw [measureReal_def, hν_univ, ENNReal.toReal_one]
  have hK_ae : AEMeasurable K volume := hK_int.aestronglyMeasurable.aemeasurable
  have hM : 0 ≤ M := (abs_nonneg (F 0)).trans (hF_bdd 0)
  have h_pw : ∀ᵐ ω ∂P, (∫ y, K y * F y * H ω y) ^ 2 ≤ M ^ 2 * ∫ y, K y * H ω y ^ 2 := by
    filter_upwards [hg_int.prod_right_ae, hH_meas.prodMk_left] with ω hω_int hω_meas
    have hω_int' : Integrable (fun y ↦ K y * H ω y ^ 2) volume := hω_int
    have hpt_le : ∀ y, K y * (F y * H ω y) ^ 2 ≤ M ^ 2 * (K y * H ω y ^ 2) := fun y ↦ by
      have hsq : F y ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hM]; exact hF_bdd y)
      calc K y * (F y * H ω y) ^ 2 = K y * (F y ^ 2 * H ω y ^ 2) := by rw [mul_pow]
        _ ≤ K y * (M ^ 2 * H ω y ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)) (hK_nn y)
        _ = M ^ 2 * (K y * H ω y ^ 2) := by ring
    have h_int_left : Integrable (fun y ↦ K y * (F y * H ω y) ^ 2) volume := by
      refine (hω_int'.const_mul (M ^ 2)).mono'
        (hK_int.aestronglyMeasurable.mul ((hF_meas.mul hω_meas).pow 2)) ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK_nn y) (sq_nonneg _))]
      exact hpt_le y
    have hsq_int : Integrable (fun y ↦ (F y * H ω y) ^ 2) ν := by
      rw [TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hK_ae (.of_forall hK_nn)]
      simpa only [smul_eq_mul] using h_int_left
    have hcs := TauCeti.sq_setIntegral_le_measureReal_mul_setIntegral_sq
      (fun y ↦ F y * H ω y) Set.univ (by rw [hν_univ]; exact ENNReal.one_ne_top)
      (integrableOn_univ.mpr hsq_int)
    simp only [setIntegral_univ, hν_real, one_mul] at hcs
    have h1 : ∫ y, F y * H ω y ∂ν = ∫ y, K y * F y * H ω y := by
      rw [TauCeti.MeasureTheory.integral_withDensity_ofReal hK_ae (.of_forall hK_nn)]
      simp only [smul_eq_mul, mul_assoc]
    have h2 : ∫ y, (F y * H ω y) ^ 2 ∂ν = ∫ y, K y * (F y * H ω y) ^ 2 :=
      TauCeti.MeasureTheory.integral_withDensity_ofReal hK_ae (.of_forall hK_nn) _
    rw [h1, h2] at hcs
    exact hcs.trans ((integral_mono h_int_left (hω_int'.const_mul (M ^ 2)) hpt_le).trans_eq
      (integral_const_mul _ _))
  calc ∫ ω, (∫ y, K y * F y * H ω y) ^ 2 ∂P
      ≤ ∫ ω, (M ^ 2 * ∫ y, K y * H ω y ^ 2) ∂P :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
          (hg_int.integral_prod_left.const_mul _) h_pw
    _ = M ^ 2 * ∫ y, K y * ∫ ω, H ω y ^ 2 ∂P := by
        rw [integral_const_mul, integral_integral_swap hg_int]
        exact congrArg (M ^ 2 * ·) (integral_congr_ae (.of_forall fun y ↦ integral_const_mul _ _))
    _ ≤ M ^ 2 * ∫ y, K y * C := by
        refine mul_le_mul_of_nonneg_left (integral_mono ?_ (hK_int.mul_const C) fun y ↦
          mul_le_mul_of_nonneg_left (hH_sq_le y) (hK_nn y)) (sq_nonneg M)
        exact hg_int.integral_prod_right.congr (.of_forall fun y ↦ integral_const_mul (K y) _)
    _ = M ^ 2 * C := by rw [integral_mul_const, hK_mass, one_mul]

/-- Half-line Cesàro conditional density averaging $L^2$ bound. -/
theorem integral_sq_integral_mul_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    {ι : Type*} (s : Finset ι) {K F f : ℝ → ℝ} {f_cond : ι → Ω → ℝ → ℝ} {M C : ℝ}
    (hK_nn : ∀ y, 0 ≤ K y) (hK_neg : ∀ y < 0, K y = 0) (hK_int : Integrable K volume)
    (hK_mass : ∫ y, K y = 1) (hF_meas : AEStronglyMeasurable F volume)
    (hF_bdd : ∀ y ≥ 0, |F y| ≤ M)
    (h_cond_meas : ∀ t ∈ s, AEStronglyMeasurable (Function.uncurry (f_cond t)) (P.prod volume))
    (hf_meas : AEStronglyMeasurable f volume)
    (hH_sq_int : ∀ y ≥ 0,
      Integrable (fun ω ↦ (∑ t ∈ s, f_cond t ω y - (s.card : ℝ) * f y) ^ 2) P)
    (hH_sq_le : ∀ y ≥ 0,
      ∫ ω, (∑ t ∈ s, f_cond t ω y - (s.card : ℝ) * f y) ^ 2 ∂P ≤ C) :
    ∫ ω, (∫ y, K y * F y * (∑ t ∈ s, f_cond t ω y - (s.card : ℝ) * f y)) ^ 2 ∂P ≤ M ^ 2 * C := by
  let F' : ℝ → ℝ := Set.Ici (0 : ℝ) |>.indicator F
  let H' : Ω → ℝ → ℝ := fun ω y ↦
    if 0 ≤ y then ∑ t ∈ s, f_cond t ω y - (s.card : ℝ) * f y else 0
  have hM : 0 ≤ M := (abs_nonneg (F 0)).trans (hF_bdd 0 le_rfl)
  have hC : 0 ≤ C := (integral_nonneg fun _ ↦ sq_nonneg _).trans (hH_sq_le 0 le_rfl)
  have hH_orig_meas : AEStronglyMeasurable
      (fun p : Ω × ℝ ↦ ∑ t ∈ s, f_cond t p.1 p.2 - (s.card : ℝ) * f p.2) (P.prod volume) :=
    ((Finset.aestronglyMeasurable_sum s fun t ht ↦ h_cond_meas t ht).congr
      (.of_forall fun p ↦ by simp [Finset.sum_apply, Function.uncurry])).sub
      (hf_meas.comp_snd.const_mul (s.card : ℝ))
  have hH'_meas : AEStronglyMeasurable (Function.uncurry H') (P.prod volume) := by
    refine (hH_orig_meas.indicator
      (MeasurableSet.univ.prod (measurableSet_Ici (a := (0 : ℝ))))).congr
      (.of_forall fun ⟨ω, y⟩ ↦ ?_)
    by_cases hy : (0 : ℝ) ≤ y <;> simp [H', hy]
  have h_eq : ∀ ω, (∫ y, K y * F y * (∑ t ∈ s, f_cond t ω y - (s.card : ℝ) * f y)) ^ 2 =
      (∫ y, K y * F' y * H' ω y) ^ 2 := fun ω ↦ by
    congr 2; ext y
    by_cases hy : (0 : ℝ) ≤ y
    · simp [F', H', hy]
    · simp [F', H', hy, hK_neg y (not_le.mp hy)]
  simp_rw [h_eq]
  refine integral_sq_integral_mul_le hK_nn hK_int hK_mass (hF_meas.indicator measurableSet_Ici) ?_
    hH'_meas ?_ ?_
  · intro y; by_cases hy : (0 : ℝ) ≤ y
    · simpa [F', hy] using hF_bdd y hy
    · simp [F', hy, hM]
  · intro y; by_cases hy : (0 : ℝ) ≤ y
    · simpa [H', hy] using hH_sq_int y hy
    · simp [H', hy]
  · intro y; by_cases hy : (0 : ℝ) ≤ y
    · simpa [H', hy] using hH_sq_le y hy
    · simp [H', hy, hC]

end CesaroKernelBounds

section MarkovPullOutAndOrthogonality

variable {Ω : Type*} {m₀ m m₁ m₂ : MeasurableSpace Ω}

/-- **Nested tower pull-out identity** for $m_1 \le m_2 \le m_0$ and $m_2$-measurable $W$. -/
theorem condExp_mul_ae_eq_condExp_condExp_mul (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀)
    {P : Measure[m₀] Ω} [SigmaFinite (P.trim hm₂)] {Z W : Ω → ℝ}
    (hW : AEStronglyMeasurable[m₂] W P) (hZ : Integrable Z P)
    (hZW : Integrable (fun ω ↦ Z ω * W ω) P) :
    P[fun ω ↦ Z ω * W ω | m₁] =ᵐ[P] P[fun ω ↦ P[Z | m₂] ω * W ω | m₁] :=
  (condExp_condExp_of_le hm₁₂ hm₂).symm.trans
    (condExp_congr_ae (condExp_mul_of_aestronglyMeasurable_right hW hZW hZ))

/-- **Markov tower pull-out for composed factors** $k(X)$ with $X$ $m_2$-measurable. -/
theorem condExp_mul_comp_ae_eq_condExp_condExp_mul {α : Type*} [MeasurableSpace α]
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) {P : Measure[m₀] Ω} [SigmaFinite (P.trim hm₂)]
    {Z : Ω → ℝ} {X : Ω → α} {k : α → ℝ} (hX : Measurable[m₂] X) (hk : StronglyMeasurable k)
    (hZ : Integrable Z P) (hZX : Integrable (fun ω ↦ Z ω * k (X ω)) P) :
    P[fun ω ↦ Z ω * k (X ω) | m₁] =ᵐ[P] P[fun ω ↦ P[Z | m₂] ω * k (X ω) | m₁] :=
  condExp_mul_ae_eq_condExp_condExp_mul hm₁₂ hm₂ (hk.comp_measurable hX).aestronglyMeasurable
    hZ hZX

/-- **Markov regression substitution under tower pull-out**. -/
theorem condExp_mul_comp_ae_eq_condExp_comp_mul {α : Type*} [MeasurableSpace α]
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) {P : Measure[m₀] Ω} [SigmaFinite (P.trim hm₂)]
    {Z : Ω → ℝ} {X : Ω → α} {k R : α → ℝ} (hX : Measurable[m₂] X) (hk : StronglyMeasurable k)
    (hZ : Integrable Z P) (hZX : Integrable (fun ω ↦ Z ω * k (X ω)) P)
    (hreg : P[Z | m₂] =ᵐ[P] fun ω ↦ R (X ω)) :
    P[fun ω ↦ Z ω * k (X ω) | m₁] =ᵐ[P] P[fun ω ↦ R (X ω) * k (X ω) | m₁] :=
  (condExp_mul_comp_ae_eq_condExp_condExp_mul hm₁₂ hm₂ hX hk hZ hZX).trans
    (condExp_congr_ae (hreg.mono fun _ hω ↦ by dsimp only at hω; simp [hω]))

/-- **Conditional squared-error pull-out identity**. -/
theorem condExp_sub_mul_sq_ae_eq (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) {P : Measure[m₀] Ω}
    [SigmaFinite (P.trim hm₂)] {Z U W : Ω → ℝ} (hW : AEStronglyMeasurable[m₂] W P)
    (hZU_sq : Integrable (fun ω ↦ (Z ω - U ω) ^ 2) P)
    (hZUW_sq : Integrable (fun ω ↦ (Z ω - U ω) ^ 2 * W ω ^ 2) P) :
    P[fun ω ↦ (Z ω - U ω) ^ 2 * W ω ^ 2 | m₁] =ᵐ[P]
      P[fun ω ↦ P[fun ω' ↦ (Z ω' - U ω') ^ 2 | m₂] ω * W ω ^ 2 | m₁] :=
  condExp_mul_ae_eq_condExp_condExp_mul hm₁₂ hm₂ ((continuous_pow 2).comp_aestronglyMeasurable hW)
    hZU_sq hZUW_sq

/-- Conditional variance pull-out identity for $Z \in L^2(P)$ and $m_2$-measurable $W$. -/
theorem condExp_sub_condExp_mul_sq_ae_eq_condVar (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀)
    {P : Measure[m₀] Ω} [IsFiniteMeasure P] {Z W : Ω → ℝ} (hZ : MemLp Z 2 P)
    (hW : AEStronglyMeasurable[m₂] W P)
    (hZW_sq : Integrable (fun ω ↦ (Z ω - P[Z | m₂] ω) ^ 2 * W ω ^ 2) P) :
    P[fun ω ↦ (Z ω - P[Z | m₂] ω) ^ 2 * W ω ^ 2 | m₁] =ᵐ[P]
      P[fun ω ↦ Var[Z; P | m₂] ω * W ω ^ 2 | m₁] :=
  condExp_sub_mul_sq_ae_eq hm₁₂ hm₂ hW (hZ.sub (hZ.condExp one_le_two)).integrable_sq hZW_sq

/-- Conditional second-moment decomposition pull-out. -/
theorem condExp_sub_mul_sq_ae_eq_sub (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) {P : Measure[m₀] Ω}
    [IsFiniteMeasure P] {Z U W₂ W : Ω → ℝ} (hZ : MemLp Z 2 P)
    (hreg : P[Z | m₂] =ᵐ[P] U) (hreg2 : P[fun ω ↦ Z ω ^ 2 | m₂] =ᵐ[P] W₂)
    (hW : AEStronglyMeasurable[m₂] W P)
    (hZUW_sq : Integrable (fun ω ↦ (Z ω - U ω) ^ 2 * W ω ^ 2) P) :
    P[fun ω ↦ (Z ω - U ω) ^ 2 * W ω ^ 2 | m₁] =ᵐ[P]
      P[fun ω ↦ (W₂ ω - U ω ^ 2) * W ω ^ 2 | m₁] := by
  have hZU_sq : Integrable (fun ω ↦ (Z ω - U ω) ^ 2) P :=
    (hZ.sub (hZ.condExp (m := m₂) one_le_two)).integrable_sq.congr
      (hreg.mono fun _ hω ↦ by simp [hω])
  refine (condExp_sub_mul_sq_ae_eq hm₁₂ hm₂ hW hZU_sq hZUW_sq).trans (condExp_congr_ae ?_)
  have h_ce_sq : P[fun ω' ↦ (Z ω' - U ω') ^ 2 | m₂] =ᵐ[P] Var[Z; P | m₂] :=
    condExp_congr_ae (hreg.mono fun _ hω' ↦ by simp [hω'])
  have hsq_eq : (Z ^ 2) = fun ω ↦ Z ω ^ 2 := rfl
  filter_upwards [h_ce_sq, condVar_ae_eq_condExp_sq_sub_sq_condExp hm₂ hZ, hreg, hreg2]
    with ω h1 h2 h3 h4
  dsimp at h1 h2 h3 h4
  rw [h1, h2, h3, hsq_eq, h4]

/-- **Conditional variance contraction**: $\mathbb{E}[(Z - \mathbb{E}[Z \mid m])^2 \mid m]
\le^{\text{a.e.}} \mathbb{E}[Z^2 \mid m]$. -/
theorem condExp_sub_condExp_sq_ae_le (hm : m ≤ m₀) {P : Measure[m₀] Ω} [IsFiniteMeasure P]
    {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    P[fun ω ↦ (Z ω - P[Z | m] ω) ^ 2 | m] ≤ᵐ[P] P[fun ω ↦ Z ω ^ 2 | m] :=
  condVar_ae_le_condExp_sq hm hZ

/-- Pythagoras variance identity: $\int (Z - \mathbb{E}[Z \mid m])^2\,\mathrm{d}P =
\int Z^2\,\mathrm{d}P - \int \mathbb{E}[Z \mid m]^2\,\mathrm{d}P$. -/
theorem integral_sub_condExp_sq_eq_sub (hm : m ≤ m₀) {P : Measure[m₀] Ω} [IsFiniteMeasure P]
    {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    ∫ ω, (Z ω - P[Z | m] ω) ^ 2 ∂P = ∫ ω, Z ω ^ 2 ∂P - ∫ ω, P[Z | m] ω ^ 2 ∂P := by
  have h_var_eq : ∫ ω, (Z ω - P[Z | m] ω) ^ 2 ∂P = ∫ ω, (Var[Z; P | m]) ω ∂P :=
    (integral_condExp hm).symm
  rw [h_var_eq, integral_congr_ae (condVar_ae_eq_condExp_sq_sub_sq_condExp hm hZ)]
  change ∫ ω, (P[Z ^ 2 | m] ω - P[Z | m] ω ^ 2) ∂P = _
  rw [integral_sub (integrable_condExp (μ := P) (m := m) (f := Z ^ 2))
      (hZ.condExp (m := m) one_le_two).integrable_sq,
    integral_condExp hm]
  rfl

/-- **General finite-set martingale-difference $L^2$ orthogonality**. -/
theorem integral_sum_sq_eq_sum_integral_sq {ι : Type*} [LinearOrder ι] (s : Finset ι)
    {m : ι → MeasurableSpace Ω} (hm : ∀ i ∈ s, m i ≤ m₀) {P : Measure[m₀] Ω}
    [IsFiniteMeasure P] {D : ι → Ω → ℝ}
    (hD_meas : ∀ i ∈ s, AEStronglyMeasurable[m i] (D i) P)
    (hD_sq : ∀ i ∈ s, MemLp (D i) 2 P)
    (hD_orth : ∀ i ∈ s, ∀ j ∈ s, i < j → P[D j | m i] =ᵐ[P] 0) :
    ∫ ω, (∑ i ∈ s, D i ω) ^ 2 ∂P = ∑ i ∈ s, ∫ ω, D i ω ^ 2 ∂P := by
  have hprod_int : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun ω ↦ D i ω * D j ω) P := fun i hi j hj ↦
    memLp_one_iff_integrable.1 ((hD_sq i hi).mul (hD_sq j hj))
  have hcross : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∫ ω, D i ω * D j ω ∂P = 0 := by
    have hlt : ∀ i ∈ s, ∀ j ∈ s, i < j → ∫ ω, D i ω * D j ω ∂P = 0 := fun i hi j hj hij ↦ by
      rw [← integral_condExp (hm i hi) (μ := P) (m := m i) (f := fun ω ↦ D i ω * D j ω)]
      have hce : P[fun ω ↦ D i ω * D j ω | m i] =ᵐ[P] 0 :=
        (condExp_mul_of_aestronglyMeasurable_left (hD_meas i hi) (hprod_int i hi j hj)
          ((hD_sq j hj).integrable one_le_two)).trans
          ((hD_orth i hi j hj hij).mono fun _ hω ↦ by simp [hω])
      rw [integral_congr_ae hce]; simp
    intro i hi j hj hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact hlt i hi j hj hij
    · simp_rw [mul_comm (D i _) (D j _)]; exact hlt j hj i hi hji
  have hexpand : (fun ω ↦ (∑ i ∈ s, D i ω) ^ 2) =
      fun ω ↦ ∑ i ∈ s, ∑ j ∈ s, D i ω * D j ω := by
    ext ω; rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum ..
  rw [hexpand, integral_finsetSum s fun i hi ↦
    integrable_finsetSum s fun j hj ↦ hprod_int i hi j hj]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum s fun j hj ↦ hprod_int i hi j hj,
    Finset.sum_eq_single_of_mem i hi fun j hj hne ↦ hcross i hi j hj hne.symm]
  simp_rw [← sq]

/-- Martingale-difference $L^2$ orthogonality on integer intervals `Finset.Icc a b`. -/
theorem integral_sum_sub_condExp_sq_eq_Icc (a b : ℤ) {ℱ : ℤ → MeasurableSpace Ω}
    (hℱ_mono : Monotone ℱ) (hℱ_le : ∀ t, ℱ t ≤ m₀) {P : Measure[m₀] Ω} [IsFiniteMeasure P]
    {Z : ℤ → Ω → ℝ} (hZ_meas : ∀ t ∈ Finset.Icc a b, AEStronglyMeasurable[ℱ t] (Z t) P)
    (hZ_sq : ∀ t ∈ Finset.Icc a b, MemLp (Z t) 2 P) :
    ∫ ω, (∑ t ∈ Finset.Icc a b, (Z t ω - P[Z t | ℱ (t - 1)] ω)) ^ 2 ∂P =
      ∑ t ∈ Finset.Icc a b, ∫ ω, (Z t ω - P[Z t | ℱ (t - 1)] ω) ^ 2 ∂P := by
  refine integral_sum_sq_eq_sum_integral_sq (Finset.Icc a b) (fun t _ ↦ hℱ_le t)
    (fun t ht ↦ (hZ_meas t ht).sub
      (stronglyMeasurable_condExp.mono (hℱ_mono (sub_le_self t zero_le_one))).aestronglyMeasurable)
    (fun t ht ↦ (hZ_sq t ht).sub ((hZ_sq t ht).condExp one_le_two)) ?_
  intro i _ j hj hij
  refine (condExp_condExp_of_le (hℱ_mono (Int.le_sub_one_of_lt hij)) (hℱ_le (j - 1))).symm.trans ?_
  have h1 := condExp_sub ((hZ_sq j hj).integrable one_le_two)
    (integrable_condExp : Integrable (P[Z j | ℱ (j - 1)]) P) (m := ℱ (j - 1))
  have h0 : P[fun ω ↦ Z j ω - P[Z j | ℱ (j - 1)] ω | ℱ (j - 1)] =ᵐ[P] 0 := by
    filter_upwards [h1,
      condExp_condExp_of_le (le_refl (ℱ (j - 1))) (hℱ_le (j - 1)) (f := Z j)] with ω hω1 hω2
    change P[Z j - P[Z j | ℱ (j - 1)] | ℱ (j - 1)] ω = 0
    rw [hω1, Pi.sub_apply, hω2, sub_self]
  exact (condExp_congr_ae h0).trans (by rw [condExp_zero])

/-- Martingale-difference $L^2$ orthogonality on natural-number prefixes `Finset.range n`. -/
theorem integral_sum_sub_condExp_sq_eq_range (n : ℕ) {ℱ : ℕ → MeasurableSpace Ω}
    (hℱ_mono : Monotone ℱ) (hℱ_le : ∀ t, ℱ t ≤ m₀) {P : Measure[m₀] Ω} [IsFiniteMeasure P]
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ t ∈ Finset.range n, AEStronglyMeasurable[ℱ (t + 1)] (Z (t + 1)) P)
    (hZ_sq : ∀ t ∈ Finset.range n, MemLp (Z (t + 1)) 2 P) :
    ∫ ω, (∑ t ∈ Finset.range n, (Z (t + 1) ω - P[Z (t + 1) | ℱ t] ω)) ^ 2 ∂P =
      ∑ t ∈ Finset.range n, ∫ ω, (Z (t + 1) ω - P[Z (t + 1) | ℱ t] ω) ^ 2 ∂P := by
  refine integral_sum_sq_eq_sum_integral_sq (Finset.range n) (fun t _ ↦ hℱ_le (t + 1))
    (fun t ht ↦ (hZ_meas t ht).sub
      (stronglyMeasurable_condExp.mono (hℱ_mono (Nat.le_succ t))).aestronglyMeasurable)
    (fun t ht ↦ (hZ_sq t ht).sub ((hZ_sq t ht).condExp one_le_two)) ?_
  intro i _ j hj hij
  refine (condExp_condExp_of_le (hℱ_mono hij) (hℱ_le j)).symm.trans ?_
  have h1 := condExp_sub ((hZ_sq j hj).integrable one_le_two)
    (integrable_condExp : Integrable (P[Z (j + 1) | ℱ j]) P) (m := ℱ j)
  have h0 : P[fun ω ↦ Z (j + 1) ω - P[Z (j + 1) | ℱ j] ω | ℱ j] =ᵐ[P] 0 := by
    filter_upwards [h1,
      condExp_condExp_of_le (le_refl (ℱ j)) (hℱ_le j) (f := Z (j + 1))] with ω hω1 hω2
    change P[Z (j + 1) - P[Z (j + 1) | ℱ j] | ℱ j] ω = 0
    rw [hω1, Pi.sub_apply, hω2, sub_self]
  exact (condExp_congr_ae h0).trans (by rw [condExp_zero])

end MarkovPullOutAndOrthogonality

end ProbabilityTheory
