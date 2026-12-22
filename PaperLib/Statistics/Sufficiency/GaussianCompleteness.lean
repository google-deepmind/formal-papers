module

public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.Decision.Admissibility.RaoBlackwell
import TauCeti.Probability.Moments.Determinacy

/-!
# Completeness of Full-Rank Exponential Families and Lehmann–Scheffé Uniqueness

Univariate and multivariate full-rank exponential-family completeness (via coordinate-by-coordinate
Wick rotation from real moment-generating functions to Fourier characteristic functions), the
three-parameter normal–chi-squared completeness specialization, the general complete-family
predicate and Lehmann–Scheffé UMVUE theorems, and concrete positive and negative witnesses.

## Main declarations

- `ProbabilityTheory.ae_eq_zero_of_integral_exp_mul_eq_zero`: univariate exponential-family
  completeness for any $\sigma$-finite measure on $\mathbb{R}$.
- `ProbabilityTheory.ae_eq_zero_of_integral_exp_sum_mul_eq_zero`: $k$-parameter full-rank
  exponential-family completeness for any $\sigma$-finite measure on
  $\mathrm{Fin}\,k \to \mathbb{R}$.
- `ProbabilityTheory.ae_eq_zero_of_normal_chiSq_integral_eq_zero`: three-parameter
  normal–chi-squared completeness on $\mathbb{R} \times \mathbb{R} \times \mathbb{R}$.
- `ProbabilityTheory.IsCompleteFamily`: completeness predicate for a family of measures, with
  `ProbabilityTheory.isCompleteFamily_iff`, `ProbabilityTheory.IsCompleteFamily.ae_eq_zero`, and
  `ProbabilityTheory.IsCompleteFamily.map_measurableEquiv`.
- `ProbabilityTheory.lehmann_scheffe_unique`: almost-everywhere uniqueness of unbiased estimators
  depending on a complete statistic.
- `ProbabilityTheory.lehmann_scheffe_umvue`: Lehmann–Scheffé UMVUE characterization combining
  completeness and sufficiency with Hilbert-space Rao–Blackwellization.
- `ProbabilityTheory.ae_eq_zero_of_normal_chiSq_cone_witness`: positive witness on a
  non-rectangular cone in $\mathbb{R}^3$.
- `ProbabilityTheory.not_isCompleteFamily_gaussianReal_zero`: negative witness showing the
  centered Gaussian scale family $\{N(0, \sigma^2) : \sigma > 0\}$ is not complete.
-/

@[expose] public section

open MeasureTheory Filter Complex
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Auxiliary lemmas for exponential-family Wick rotation -/

section ExponentialFamilyAux

private lemma exp_posPart_sub_negPart_eq {α : Type*} (g : α → ℝ) (x : α) :
    g x = max (g x) 0 - max (-g x) 0 := by
  rcases le_total 0 (g x) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

private lemma integrable_withDensity_ofReal_mul {α : Type*} [MeasurableSpace α]
    {ρ : Measure α} {v f : α → ℝ} (hv : Measurable v) (hv_nn : ∀ x, 0 ≤ v x)
    (hint : Integrable (fun x ↦ v x * f x) ρ) :
    Integrable f (ρ.withDensity (fun x ↦ ENNReal.ofReal (v x))) := by
  refine (integrable_withDensity_iff (ENNReal.measurable_ofReal.comp hv)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mpr ?_
  refine hint.congr (ae_of_all _ fun x ↦ ?_)
  change v x * f x = f x * (ENNReal.ofReal (v x)).toReal
  rw [ENNReal.toReal_ofReal (hv_nn x), mul_comm]

private lemma integral_withDensity_ofReal_mul_R {α : Type*} [MeasurableSpace α]
    {ρ : Measure α} {v f : α → ℝ} (hv : Measurable v) (hv_nn : ∀ x, 0 ≤ v x) :
    ∫ x, f x ∂(ρ.withDensity (fun x ↦ ENNReal.ofReal (v x))) = ∫ x, v x * f x ∂ρ := by
  rw [integral_withDensity_eq_integral_toReal_smul (f := fun x ↦ ENNReal.ofReal (v x))
    (ENNReal.measurable_ofReal.comp hv) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hv_nn x), smul_eq_mul]

private lemma integral_withDensity_ofReal_mul_C {α : Type*} [MeasurableSpace α]
    {ρ : Measure α} {v : α → ℝ} (hv : Measurable v) (hv_nn : ∀ x, 0 ≤ v x) (f : α → ℂ) :
    ∫ x, f x ∂(ρ.withDensity (fun x ↦ ENNReal.ofReal (v x))) = ∫ x, (v x : ℂ) * f x ∂ρ := by
  rw [integral_withDensity_eq_integral_toReal_smul (f := fun x ↦ ENNReal.ofReal (v x))
    (ENNReal.measurable_ofReal.comp hv) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hv_nn x), Complex.real_smul]

private lemma measurable_cexp_mul_I (ξ : ℝ) :
    Measurable (fun y : ℝ ↦ Complex.exp ((ξ : ℂ) * (y : ℂ) * I)) :=
  Complex.continuous_exp.measurable.comp
    ((measurable_const.mul Complex.continuous_ofReal.measurable).mul measurable_const)

private lemma norm_cexp_mul_I (ξ y : ℝ) :
    ‖Complex.exp ((ξ : ℂ) * (y : ℂ) * I)‖ = 1 := by
  have h : (ξ : ℂ) * (y : ℂ) * I = ((ξ * y : ℝ) : ℂ) * I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma integrable_nonneg_le_const {α : Type*} [MeasurableSpace α]
    {ρ : Measure α} [IsFiniteMeasure ρ] {C' : ℝ} {v : α → ℝ}
    (hvm : Measurable v) (hv0 : ∀ x, 0 ≤ v x) (hvl : ∀ x, v x ≤ C') :
    Integrable v ρ :=
  (integrable_const C').mono' hvm.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hv0 x)]; exact hvl x)

private lemma integrable_mul_exp_of_le {α : Type*} [MeasurableSpace α]
    {ρ : Measure α} {φ : α → ℝ} (hφ : Measurable φ) {C' s : ℝ} {v : α → ℝ}
    (hvm : Measurable v) (hv0 : ∀ x, 0 ≤ v x) (hvl : ∀ x, v x ≤ C')
    (hexp : Integrable (fun x ↦ Real.exp (s * φ x)) ρ) :
    Integrable (fun x ↦ v x * Real.exp (s * φ x)) ρ := by
  refine (hexp.const_mul C').mono'
    (hvm.mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul hφ))).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hv0 x) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right (hvl x) (Real.exp_pos _).le

private lemma integrable_cexp_mul_I_comp {α : Type*} [MeasurableSpace α]
    {ρ : Measure α} [IsFiniteMeasure ρ] {φ : α → ℝ} (hφ : Measurable φ) (ξ : ℝ) :
    Integrable (fun x ↦ Complex.exp ((ξ : ℂ) * (φ x : ℂ) * I)) ρ :=
  (integrable_const (1 : ℝ)).mono' ((measurable_cexp_mul_I ξ).comp hφ).aestronglyMeasurable
    (ae_of_all _ fun x ↦ (norm_cexp_mul_I ξ (φ x)).le)

private lemma integrable_ofReal_mul_cexp_I {α : Type*} [MeasurableSpace α]
    {ρ : Measure α} [IsFiniteMeasure ρ] {φ : α → ℝ} (hφ : Measurable φ) {C' : ℝ}
    {u : α → ℝ} (hum : Measurable u) (hub : ∀ x, |u x| ≤ C') (ξ : ℝ) :
    Integrable (fun x ↦ (u x : ℂ) * Complex.exp ((ξ : ℂ) * (φ x : ℂ) * I)) ρ := by
  refine (integrable_const C').mono'
    ((Complex.continuous_ofReal.measurable.comp hum).mul
      ((measurable_cexp_mul_I ξ).comp hφ)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cexp_mul_I ξ (φ x), mul_one]
  exact hub x

/-- Turn equality of real exponential integrals on `(-r, r)` into equality of Fourier integrals
`∫ exp (i ξ x)`. -/
private lemma integral_exp_mul_I_eq_of_integral_exp_mul_eq
    {ν₁ ν₂ : Measure ℝ} [IsFiniteMeasure ν₂]
    {r : ℝ} (hr : 0 < r)
    (hint₁ : ∀ s ∈ Set.Ioo (-r) r, Integrable (fun x : ℝ ↦ Real.exp (s * x)) ν₁)
    (heq : ∀ s ∈ Set.Ioo (-r) r,
      ∫ x : ℝ, Real.exp (s * x) ∂ν₁ = ∫ x : ℝ, Real.exp (s * x) ∂ν₂)
    (ξ : ℝ) :
    ∫ x : ℝ, Complex.exp ((ξ : ℂ) * (x : ℂ) * I) ∂ν₁ =
      ∫ x : ℝ, Complex.exp ((ξ : ℂ) * (x : ℂ) * I) ∂ν₂ := by
  have hν₁ : (0 : ℝ) ∈ interior (integrableExpSet id ν₁) :=
    mem_interior.mpr ⟨Set.Ioo (-r) r, fun s hs ↦ hint₁ s hs, isOpen_Ioo,
      Set.mem_Ioo.mpr ⟨neg_lt_zero.mpr hr, hr⟩⟩
  have hmgf : mgf id ν₁ =ᶠ[𝓝 0] mgf id ν₂ :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioo (-r) r,
      isOpen_Ioo.mem_nhds (Set.mem_Ioo.mpr ⟨neg_lt_zero.mpr hr, hr⟩), fun s hs ↦ heq s hs⟩
  have hcf := congr_fun (TauCeti.charFun_eq_of_mgf_eq hν₁ hmgf) ξ
  simpa only [charFun_apply_real] using hcf

/-- Signed 1D Wick rotation for a bounded measurable real weight `u` and finite nonnegative
measures `νpos, νneg` on a measurable space `α` with measurable coordinate `φ : α → ℝ`. -/
private lemma integral_real_weight_exp_I_eq
    {α : Type*} [MeasurableSpace α]
    {νpos νneg : Measure α} [IsFiniteMeasure νpos] [IsFiniteMeasure νneg]
    {φ : α → ℝ} (hφ : Measurable φ)
    {C' : ℝ} (hC0' : 0 ≤ C')
    {u : α → ℝ} (hu_meas : Measurable u) (hu_bdd : ∀ x, |u x| ≤ C')
    {r : ℝ} (hr : 0 < r)
    (hintpos : ∀ s ∈ Set.Ioo (-r) r, Integrable (fun x ↦ Real.exp (s * φ x)) νpos)
    (hintneg : ∀ s ∈ Set.Ioo (-r) r, Integrable (fun x ↦ Real.exp (s * φ x)) νneg)
    (hu_eq : ∀ s ∈ Set.Ioo (-r) r,
      ∫ x, u x * Real.exp (s * φ x) ∂νpos = ∫ x, u x * Real.exp (s * φ x) ∂νneg)
    (ξ : ℝ) :
    ∫ x, (u x : ℂ) * Complex.exp ((ξ : ℂ) * (φ x : ℂ) * I) ∂νpos =
      ∫ x, (u x : ℂ) * Complex.exp ((ξ : ℂ) * (φ x : ℂ) * I) ∂νneg := by
  let upos : α → ℝ := fun x ↦ max (u x) 0
  let uneg : α → ℝ := fun x ↦ max (-u x) 0
  have hupos_meas : Measurable upos := hu_meas.max measurable_const
  have huneg_meas : Measurable uneg := hu_meas.neg.max measurable_const
  have hupos_nn : ∀ x, 0 ≤ upos x := fun _ ↦ le_max_right _ _
  have huneg_nn : ∀ x, 0 ≤ uneg x := fun _ ↦ le_max_right _ _
  have hupos_le : ∀ x, upos x ≤ C' := fun x ↦ max_le ((le_abs_self _).trans (hu_bdd x)) hC0'
  have huneg_le : ∀ x, uneg x ≤ C' := fun x ↦ max_le ((neg_le_abs _).trans (hu_bdd x)) hC0'
  let μ₁ : Measure α := νpos.withDensity (fun x ↦ ENNReal.ofReal (upos x)) +
    νneg.withDensity (fun x ↦ ENNReal.ofReal (uneg x))
  let μ₂ : Measure α := νneg.withDensity (fun x ↦ ENNReal.ofReal (upos x)) +
    νpos.withDensity (fun x ↦ ENNReal.ofReal (uneg x))
  have : IsFiniteMeasure (νpos.withDensity (fun x ↦ ENNReal.ofReal (upos x))) :=
    isFiniteMeasure_withDensity_ofReal
      (integrable_nonneg_le_const hupos_meas hupos_nn hupos_le).hasFiniteIntegral
  have : IsFiniteMeasure (νneg.withDensity (fun x ↦ ENNReal.ofReal (uneg x))) :=
    isFiniteMeasure_withDensity_ofReal
      (integrable_nonneg_le_const huneg_meas huneg_nn huneg_le).hasFiniteIntegral
  have : IsFiniteMeasure (νneg.withDensity (fun x ↦ ENNReal.ofReal (upos x))) :=
    isFiniteMeasure_withDensity_ofReal
      (integrable_nonneg_le_const hupos_meas hupos_nn hupos_le).hasFiniteIntegral
  have : IsFiniteMeasure (νpos.withDensity (fun x ↦ ENNReal.ofReal (uneg x))) :=
    isFiniteMeasure_withDensity_ofReal
      (integrable_nonneg_le_const huneg_meas huneg_nn huneg_le).hasFiniteIntegral
  have : IsFiniteMeasure (μ₁.map φ) := Measure.isFiniteMeasure_map μ₁ φ
  have : IsFiniteMeasure (μ₂.map φ) := Measure.isFiniteMeasure_map μ₂ φ
  have hwd_int : ∀ (v : α → ℝ), Measurable v → (∀ x, 0 ≤ v x) → (∀ x, v x ≤ C') →
      ∀ (ρ : Measure α), ∀ s ∈ Set.Ioo (-r) r,
      Integrable (fun x ↦ Real.exp (s * φ x)) ρ →
      Integrable (fun x ↦ Real.exp (s * φ x)) (ρ.withDensity (fun x ↦ ENNReal.ofReal (v x))) :=
    fun v hvm hv0 hvl ρ s _ hexp ↦
      integrable_withDensity_ofReal_mul hvm hv0
        (integrable_mul_exp_of_le (s := s) hφ hvm hv0 hvl hexp)
  have hmap_int₁ : ∀ s ∈ Set.Ioo (-r) r,
      Integrable (fun y : ℝ ↦ Real.exp (s * y)) (μ₁.map φ) := by
    intro s hs
    have hm : Measurable (fun y : ℝ ↦ Real.exp (s * y)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
    refine (integrable_map_measure hm.aestronglyMeasurable hφ.aemeasurable).mpr ?_
    exact integrable_add_measure.mpr
      ⟨hwd_int upos hupos_meas hupos_nn hupos_le νpos s hs (hintpos s hs),
       hwd_int uneg huneg_meas huneg_nn huneg_le νneg s hs (hintneg s hs)⟩
  have hmap_eq : ∀ s ∈ Set.Ioo (-r) r,
      ∫ y : ℝ, Real.exp (s * y) ∂(μ₁.map φ) = ∫ y : ℝ, Real.exp (s * y) ∂(μ₂.map φ) := by
    intro s hs
    have hm : Measurable (fun y : ℝ ↦ Real.exp (s * y)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
    rw [integral_map hφ.aemeasurable hm.aestronglyMeasurable,
      integral_map hφ.aemeasurable hm.aestronglyMeasurable,
      integral_add_measure
        (hwd_int upos hupos_meas hupos_nn hupos_le νpos s hs (hintpos s hs))
        (hwd_int uneg huneg_meas huneg_nn huneg_le νneg s hs (hintneg s hs)),
      integral_add_measure
        (hwd_int upos hupos_meas hupos_nn hupos_le νneg s hs (hintneg s hs))
        (hwd_int uneg huneg_meas huneg_nn huneg_le νpos s hs (hintpos s hs)),
      integral_withDensity_ofReal_mul_R hupos_meas hupos_nn,
      integral_withDensity_ofReal_mul_R huneg_meas huneg_nn,
      integral_withDensity_ofReal_mul_R hupos_meas hupos_nn,
      integral_withDensity_ofReal_mul_R huneg_meas huneg_nn]
    have h1 := integrable_mul_exp_of_le (s := s) hφ hupos_meas hupos_nn hupos_le (hintpos s hs)
    have h2 := integrable_mul_exp_of_le (s := s) hφ huneg_meas huneg_nn huneg_le (hintpos s hs)
    have h3 := integrable_mul_exp_of_le (s := s) hφ hupos_meas hupos_nn hupos_le (hintneg s hs)
    have h4 := integrable_mul_exp_of_le (s := s) hφ huneg_meas huneg_nn huneg_le (hintneg s hs)
    have hu_s := hu_eq s hs
    have hsub : ∀ (ρ : Measure α),
        Integrable (fun x ↦ upos x * Real.exp (s * φ x)) ρ →
        Integrable (fun x ↦ uneg x * Real.exp (s * φ x)) ρ →
        ∫ x, u x * Real.exp (s * φ x) ∂ρ =
          ∫ x, upos x * Real.exp (s * φ x) ∂ρ - ∫ x, uneg x * Real.exp (s * φ x) ∂ρ := by
      intro ρ hp hn
      rw [← integral_sub hp hn]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [exp_posPart_sub_negPart_eq u x, sub_mul]
    linarith [hsub νpos h1 h2, hsub νneg h3 h4]
  have hfour := integral_exp_mul_I_eq_of_integral_exp_mul_eq hr hmap_int₁ hmap_eq ξ
  rw [integral_map hφ.aemeasurable (measurable_cexp_mul_I ξ).aestronglyMeasurable,
    integral_map hφ.aemeasurable (measurable_cexp_mul_I ξ).aestronglyMeasurable,
    integral_add_measure (integrable_cexp_mul_I_comp hφ ξ) (integrable_cexp_mul_I_comp hφ ξ),
    integral_add_measure (integrable_cexp_mul_I_comp hφ ξ) (integrable_cexp_mul_I_comp hφ ξ),
    integral_withDensity_ofReal_mul_C hupos_meas hupos_nn,
    integral_withDensity_ofReal_mul_C huneg_meas huneg_nn,
    integral_withDensity_ofReal_mul_C hupos_meas hupos_nn,
    integral_withDensity_ofReal_mul_C huneg_meas huneg_nn] at hfour
  have hcsplit : ∀ (ρ : Measure α), IsFiniteMeasure ρ →
      ∫ x, (u x : ℂ) * Complex.exp ((ξ : ℂ) * (φ x : ℂ) * I) ∂ρ =
        ∫ x, (upos x : ℂ) * Complex.exp ((ξ : ℂ) * (φ x : ℂ) * I) ∂ρ -
          ∫ x, (uneg x : ℂ) * Complex.exp ((ξ : ℂ) * (φ x : ℂ) * I) ∂ρ := by
    intro ρ _
    rw [← integral_sub
      (integrable_ofReal_mul_cexp_I hφ hupos_meas (fun x ↦ by
        rw [abs_of_nonneg (hupos_nn x)]; exact hupos_le x) ξ)
      (integrable_ofReal_mul_cexp_I hφ huneg_meas (fun x ↦ by
        rw [abs_of_nonneg (huneg_nn x)]; exact huneg_le x) ξ)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [exp_posPart_sub_negPart_eq u x, Complex.ofReal_sub, sub_mul]
  rw [hcsplit νpos inferInstance, hcsplit νneg inferInstance]
  exact sub_eq_sub_iff_add_eq_add.mpr hfour

/-- Signed 1D Wick rotation for a bounded measurable complex weight `w` and finite nonnegative
measures `νpos, νneg` on a measurable space `α` with measurable coordinate `φ : α → ℝ`. -/
private lemma integral_complex_weight_exp_I_eq
    {α : Type*} [MeasurableSpace α]
    {νpos νneg : Measure α} [IsFiniteMeasure νpos] [IsFiniteMeasure νneg]
    {φ : α → ℝ} (hφ : Measurable φ)
    {w : α → ℂ} (hw_meas : Measurable w) (hw_bdd : ∃ C : ℝ, ∀ x, ‖w x‖ ≤ C)
    {r : ℝ} (hr : 0 < r)
    (hintpos : ∀ s ∈ Set.Ioo (-r) r, Integrable (fun x ↦ Real.exp (s * φ x)) νpos)
    (hintneg : ∀ s ∈ Set.Ioo (-r) r, Integrable (fun x ↦ Real.exp (s * φ x)) νneg)
    (heq : ∀ s ∈ Set.Ioo (-r) r,
      ∫ x, w x * (Real.exp (s * φ x) : ℂ) ∂νpos =
        ∫ x, w x * (Real.exp (s * φ x) : ℂ) ∂νneg)
    (ξ : ℝ) :
    ∫ x, w x * Complex.exp ((ξ : ℂ) * (φ x : ℂ) * I) ∂νpos =
      ∫ x, w x * Complex.exp ((ξ : ℂ) * (φ x : ℂ) * I) ∂νneg := by
  obtain ⟨C, hC⟩ := hw_bdd
  let C' : ℝ := max C 0
  have hC0' : 0 ≤ C' := le_max_right C 0
  have hC' : ∀ x, ‖w x‖ ≤ C' := fun x ↦ (hC x).trans (le_max_left C 0)
  have hw_exp_int : ∀ (ρ : Measure α), ∀ s ∈ Set.Ioo (-r) r,
      Integrable (fun x ↦ Real.exp (s * φ x)) ρ →
      Integrable (fun x ↦ w x * (Real.exp (s * φ x) : ℂ)) ρ := by
    intro ρ s _ hexp
    refine (hexp.const_mul C').mono'
      (hw_meas.mul (Complex.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul hφ)))).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hC' x) (Real.exp_pos _).le
  have hre_eq : ∀ s ∈ Set.Ioo (-r) r,
      ∫ x, (w x).re * Real.exp (s * φ x) ∂νpos = ∫ x, (w x).re * Real.exp (s * φ x) ∂νneg := by
    intro s hs
    have h := congr_arg Complex.re (heq s hs)
    change RCLike.re (∫ x, w x * (Real.exp (s * φ x) : ℂ) ∂νpos) =
      RCLike.re (∫ x, w x * (Real.exp (s * φ x) : ℂ) ∂νneg) at h
    rw [← integral_re (hw_exp_int νpos s hs (hintpos s hs)),
      ← integral_re (hw_exp_int νneg s hs (hintneg s hs))] at h
    simpa [Complex.mul_re, ← Complex.ofReal_exp] using h
  have him_eq : ∀ s ∈ Set.Ioo (-r) r,
      ∫ x, (w x).im * Real.exp (s * φ x) ∂νpos = ∫ x, (w x).im * Real.exp (s * φ x) ∂νneg := by
    intro s hs
    have h := congr_arg Complex.im (heq s hs)
    change RCLike.im (∫ x, w x * (Real.exp (s * φ x) : ℂ) ∂νpos) =
      RCLike.im (∫ x, w x * (Real.exp (s * φ x) : ℂ) ∂νneg) at h
    rw [← integral_im (hw_exp_int νpos s hs (hintpos s hs)),
      ← integral_im (hw_exp_int νneg s hs (hintneg s hs))] at h
    simpa [Complex.mul_im, ← Complex.ofReal_exp] using h
  have hre_four := integral_real_weight_exp_I_eq hφ hC0'
    (u := fun x ↦ (w x).re) (Complex.continuous_re.measurable.comp hw_meas)
    (fun x ↦ (Complex.abs_re_le_norm (w x)).trans (hC' x)) hr hintpos hintneg hre_eq ξ
  have him_four := integral_real_weight_exp_I_eq hφ hC0'
    (u := fun x ↦ (w x).im) (Complex.continuous_im.measurable.comp hw_meas)
    (fun x ↦ (Complex.abs_im_le_norm (w x)).trans (hC' x)) hr hintpos hintneg him_eq ξ
  have hdecomp : ∀ (ρ : Measure α), IsFiniteMeasure ρ →
      ∫ x, w x * Complex.exp ((ξ : ℂ) * (φ x : ℂ) * I) ∂ρ =
        ∫ x, ((w x).re : ℂ) * Complex.exp ((ξ : ℂ) * (φ x : ℂ) * I) ∂ρ +
          I * ∫ x, ((w x).im : ℂ) * Complex.exp ((ξ : ℂ) * (φ x : ℂ) * I) ∂ρ := by
    intro ρ hρ
    have hri := integrable_ofReal_mul_cexp_I (ρ := ρ) hφ (u := fun x ↦ (w x).re)
      (Complex.continuous_re.measurable.comp hw_meas)
      (fun x ↦ (Complex.abs_re_le_norm (w x)).trans (hC' x)) ξ
    have hii := integrable_ofReal_mul_cexp_I (ρ := ρ) hφ (u := fun x ↦ (w x).im)
      (Complex.continuous_im.measurable.comp hw_meas)
      (fun x ↦ (Complex.abs_im_le_norm (w x)).trans (hC' x)) ξ
    rw [← integral_const_mul, ← integral_add hri (hii.const_mul I)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hw := (Complex.re_add_im (w x)).symm
    calc w x * Complex.exp ((ξ : ℂ) * (φ x : ℂ) * I)
        = (((w x).re : ℂ) + ((w x).im : ℂ) * I) *
            Complex.exp ((ξ : ℂ) * (φ x : ℂ) * I) := by rw [← hw]
      _ = ((w x).re : ℂ) * Complex.exp ((ξ : ℂ) * (φ x : ℂ) * I) +
            I * (((w x).im : ℂ) * Complex.exp ((ξ : ℂ) * (φ x : ℂ) * I)) := by ring
  rw [hdecomp νpos inferInstance, hdecomp νneg inferInstance, hre_four, him_four]

private lemma measurable_wick_tail {k : ℕ} (m : ℕ) (s : Fin k → ℝ) :
    Measurable (fun x : Fin k → ℝ ↦
      Real.exp (∑ j : Fin k, if m < (j : ℕ) then s j * x j else 0)) := by
  refine Real.continuous_exp.measurable.comp (Finset.measurable_sum _ fun j _ ↦ ?_)
  by_cases h : m < (j : ℕ)
  · simp only [h, ↓reduceIte]; exact measurable_const.mul (measurable_pi_apply j)
  · simp only [h, ↓reduceIte]; exact measurable_const

private lemma measurable_wick_head {k : ℕ} (m : ℕ) (ξ : Fin k → ℝ) :
    Measurable (fun x : Fin k → ℝ ↦
      Complex.exp (∑ j : Fin k, if (j : ℕ) < m then (ξ j : ℂ) * (x j : ℂ) * I else 0)) := by
  refine Complex.continuous_exp.measurable.comp (Finset.measurable_sum _ fun j _ ↦ ?_)
  by_cases h : (j : ℕ) < m
  · simp only [h, ↓reduceIte]
    exact (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply j))).mul measurable_const
  · simp only [h, ↓reduceIte]; exact measurable_const

private lemma norm_wick_head_le_one {k : ℕ} (m : ℕ) (ξ x : Fin k → ℝ) :
    ‖Complex.exp (∑ j : Fin k, if (j : ℕ) < m then (ξ j : ℂ) * (x j : ℂ) * I else 0)‖ ≤ 1 := by
  have hsum : (∑ j : Fin k, if (j : ℕ) < m then (ξ j : ℂ) * (x j : ℂ) * I else 0) =
      ((∑ j : Fin k, if (j : ℕ) < m then ξ j * x j else 0 : ℝ) : ℂ) * I := by
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp [mul_assoc]
  rw [hsum, Complex.norm_exp_ofReal_mul_I]

private lemma wick_tail_mul_exp_eq {k m : ℕ} (j₀ : Fin k) (hj₀ : (j₀ : ℕ) = m)
    (s : Fin k → ℝ) (u : ℝ) (x : Fin k → ℝ) :
    Real.exp (∑ j : Fin k, if m < (j : ℕ) then s j * x j else 0) * Real.exp (u * x j₀) =
      Real.exp (∑ j : Fin k,
        Function.update (fun j : Fin k ↦ if m < (j : ℕ) then s j else 0) j₀ u j * x j) := by
  have htail_eq :
      Real.exp (∑ j : Fin k, if m < (j : ℕ) then s j * x j else 0) =
        Real.exp (∑ j : Fin k, (if m < (j : ℕ) then s j else 0) * x j) := by
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  rw [htail_eq, ← Real.exp_add]
  congr 1
  have hnot : ¬ (m < (j₀ : ℕ)) := by rw [hj₀]; exact Nat.lt_irrefl m
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  simp only [Function.update_self, hnot, ↓reduceIte, zero_mul, zero_add]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
  simp [hne]

private lemma wick_unwrap_integral {k m : ℕ} (j₀ : Fin k) (hj₀ : (j₀ : ℕ) = m)
    (ξ s : Fin k → ℝ) (ρ : Measure (Fin k → ℝ)) :
    ∫ x,
        Complex.exp (∑ j : Fin k, if (j : ℕ) < m then (ξ j : ℂ) * (x j : ℂ) * I else 0) *
          Complex.exp ((ξ j₀ : ℂ) * (x j₀ : ℂ) * I)
        ∂(ρ.withDensity (fun x ↦ ENNReal.ofReal
          (Real.exp (∑ j : Fin k, if m < (j : ℕ) then s j * x j else 0)))) =
      ∫ x, Complex.exp (∑ j : Fin k,
        if (j : ℕ) < m + 1 then (ξ j : ℂ) * (x j : ℂ) * I
        else ((s j * x j : ℝ) : ℂ)) ∂ρ := by
  rw [integral_withDensity_ofReal_mul_C (measurable_wick_tail m s)
    (fun _ ↦ (Real.exp_pos _).le)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [Complex.ofReal_exp, Complex.ofReal_sum, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hj₀_sum :
      (∑ j : Fin k, if (j : ℕ) < m + 1 then (ξ j : ℂ) * (x j : ℂ) * I
        else ((s j * x j : ℝ) : ℂ)) =
      (ξ j₀ : ℂ) * (x j₀ : ℂ) * I +
        ∑ j ∈ Finset.univ.erase j₀,
          (if (j : ℕ) < m + 1 then (ξ j : ℂ) * (x j : ℂ) * I
           else ((s j * x j : ℝ) : ℂ)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]; simp [hj₀]
  have htail_sum :
      (∑ j : Fin k, (((if m < (j : ℕ) then s j * x j else 0 : ℝ)) : ℂ)) =
        ∑ j ∈ Finset.univ.erase j₀,
          (((if m < (j : ℕ) then s j * x j else 0 : ℝ)) : ℂ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]; simp [hj₀]
  have hw_sum :
      (∑ j : Fin k, if (j : ℕ) < m then (ξ j : ℂ) * (x j : ℂ) * I else 0) =
        ∑ j ∈ Finset.univ.erase j₀,
          (if (j : ℕ) < m then (ξ j : ℂ) * (x j : ℂ) * I else 0) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]; simp [hj₀]
  rw [hj₀_sum, htail_sum, hw_sum]
  have hcomb :
      (∑ j ∈ Finset.univ.erase j₀, (((if m < (j : ℕ) then s j * x j else 0 : ℝ)) : ℂ)) +
      ((∑ j ∈ Finset.univ.erase j₀,
        (if (j : ℕ) < m then (ξ j : ℂ) * (x j : ℂ) * I else 0)) +
        (ξ j₀ : ℂ) * (x j₀ : ℂ) * I) =
      (ξ j₀ : ℂ) * (x j₀ : ℂ) * I +
        ∑ j ∈ Finset.univ.erase j₀,
          ((((if m < (j : ℕ) then s j * x j else 0 : ℝ)) : ℂ) +
            (if (j : ℕ) < m then (ξ j : ℂ) * (x j : ℂ) * I else 0)) := by
    rw [Finset.sum_add_distrib]; ring
  rw [hcomb]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hne : (j : ℕ) ≠ m := fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext (h.trans hj₀.symm))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt' : (j : ℕ) < m + 1 := Nat.lt_succ_of_lt hlt
    have hnotgt : ¬ (m < (j : ℕ)) := Nat.not_lt.mpr hlt.le
    simp [hlt, hlt', hnotgt]
  · have hnotlt : ¬ ((j : ℕ) < m) := Nat.not_lt.mpr hgt.le
    have hnotlt' : ¬ ((j : ℕ) < m + 1) := Nat.not_lt.mpr hgt
    simp [hgt, hnotlt, hnotlt']

private lemma wick_rotate_step
    {k : ℕ} {νpos νneg : Measure (Fin k → ℝ)}
    {r : Fin k → ℝ} (hr : ∀ j, 0 < r j)
    (hintpos : ∀ s : Fin k → ℝ, (∀ j, s j ∈ Set.Ioo (-r j) (r j)) →
      Integrable (fun x : Fin k → ℝ ↦ Real.exp (∑ j, s j * x j)) νpos)
    (hintneg : ∀ s : Fin k → ℝ, (∀ j, s j ∈ Set.Ioo (-r j) (r j)) →
      Integrable (fun x : Fin k → ℝ ↦ Real.exp (∑ j, s j * x j)) νneg)
    (heq : ∀ s : Fin k → ℝ, (∀ j, s j ∈ Set.Ioo (-r j) (r j)) →
      ∫ x, Real.exp (∑ j, s j * x j) ∂νpos = ∫ x, Real.exp (∑ j, s j * x j) ∂νneg) :
    ∀ (m : ℕ), m ≤ k →
      ∀ (ξ s : Fin k → ℝ), (∀ j, s j ∈ Set.Ioo (-r j) (r j)) →
      ∫ x, Complex.exp (∑ j : Fin k,
        (if (j : ℕ) < m then (ξ j : ℂ) * (x j : ℂ) * I
         else ((s j * x j : ℝ) : ℂ))) ∂νpos =
      ∫ x, Complex.exp (∑ j : Fin k,
        (if (j : ℕ) < m then (ξ j : ℂ) * (x j : ℂ) * I
         else ((s j * x j : ℝ) : ℂ))) ∂νneg := by
  intro m
  induction m with
  | zero =>
    intro _ ξ s hs
    have hexp_eq : ∀ x : Fin k → ℝ,
        Complex.exp (∑ j : Fin k,
          (if (j : ℕ) < 0 then (ξ j : ℂ) * (x j : ℂ) * I
           else ((s j * x j : ℝ) : ℂ))) =
        ((Real.exp (∑ j : Fin k, s j * x j) : ℝ) : ℂ) := fun x ↦ by
      simp [Complex.ofReal_exp, Complex.ofReal_sum]
    simp_rw [hexp_eq, integral_complex_ofReal]
    exact congr_arg Complex.ofReal (heq s hs)
  | succ m ih =>
    intro hm ξ s hs
    let j₀ : Fin k := ⟨m, hm⟩
    let s_tail : Fin k → ℝ := fun j ↦ if m < (j : ℕ) then s j else 0
    let tail : (Fin k → ℝ) → ℝ := fun x ↦
      Real.exp (∑ j : Fin k, if m < (j : ℕ) then s j * x j else 0)
    let w : (Fin k → ℝ) → ℂ := fun x ↦
      Complex.exp (∑ j : Fin k, if (j : ℕ) < m then (ξ j : ℂ) * (x j : ℂ) * I else 0)
    have htail_pos : ∀ x, 0 < tail x := fun _ ↦ Real.exp_pos _
    have htail_meas : Measurable tail := measurable_wick_tail m s
    have hs_tail_box : ∀ j, s_tail j ∈ Set.Ioo (-r j) (r j) := fun j ↦ by
      by_cases h : m < (j : ℕ)
      · simp [s_tail, h, hs j]
      · simp [s_tail, h, Set.mem_Ioo, neg_lt_zero.mpr (hr j), hr j]
    have htail_eq : ∀ x, tail x = Real.exp (∑ j, s_tail j * x j) := fun x ↦ by
      dsimp only [tail, s_tail]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    let νpos' : Measure (Fin k → ℝ) := νpos.withDensity (fun x ↦ ENNReal.ofReal (tail x))
    let νneg' : Measure (Fin k → ℝ) := νneg.withDensity (fun x ↦ ENNReal.ofReal (tail x))
    have : IsFiniteMeasure νpos' := isFiniteMeasure_withDensity_ofReal
      ((hintpos s_tail hs_tail_box).congr (ae_of_all _ fun x ↦ (htail_eq x).symm)).hasFiniteIntegral
    have : IsFiniteMeasure νneg' := isFiniteMeasure_withDensity_ofReal
      ((hintneg s_tail hs_tail_box).congr (ae_of_all _ fun x ↦ (htail_eq x).symm)).hasFiniteIntegral
    have hsu_box : ∀ u ∈ Set.Ioo (-r j₀) (r j₀),
        ∀ j, Function.update s_tail j₀ u j ∈ Set.Ioo (-r j) (r j) := by
      intro u hu j
      by_cases hj : j = j₀
      · subst hj; simpa using hu
      · simpa [hj] using hs_tail_box j
    have hintpos' : ∀ u ∈ Set.Ioo (-r j₀) (r j₀),
        Integrable (fun x ↦ Real.exp (u * x j₀)) νpos' := fun u hu ↦
      integrable_withDensity_ofReal_mul htail_meas (fun x ↦ (htail_pos x).le)
        ((hintpos (Function.update s_tail j₀ u) (hsu_box u hu)).congr
          (ae_of_all _ fun x ↦ (wick_tail_mul_exp_eq (m := m) j₀ rfl s u x).symm))
    have hintneg' : ∀ u ∈ Set.Ioo (-r j₀) (r j₀),
        Integrable (fun x ↦ Real.exp (u * x j₀)) νneg' := fun u hu ↦
      integrable_withDensity_ofReal_mul htail_meas (fun x ↦ (htail_pos x).le)
        ((hintneg (Function.update s_tail j₀ u) (hsu_box u hu)).congr
          (ae_of_all _ fun x ↦ (wick_tail_mul_exp_eq (m := m) j₀ rfl s u x).symm))
    have hreal_eq : ∀ u ∈ Set.Ioo (-r j₀) (r j₀),
        ∫ x, w x * (Real.exp (u * x j₀) : ℂ) ∂νpos' =
          ∫ x, w x * (Real.exp (u * x j₀) : ℂ) ∂νneg' := by
      intro u hu
      have hrew : ∀ (ρ : Measure (Fin k → ℝ)),
          ∫ x, w x * (Real.exp (u * x j₀) : ℂ)
              ∂(ρ.withDensity (fun x ↦ ENNReal.ofReal (tail x))) =
            ∫ x, Complex.exp (∑ j : Fin k,
              if (j : ℕ) < m then (ξ j : ℂ) * (x j : ℂ) * I
              else (((Function.update s_tail j₀ u j) * x j : ℝ) : ℂ)) ∂ρ := by
        intro ρ
        rw [integral_withDensity_ofReal_mul_C htail_meas (fun x ↦ (htail_pos x).le)]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        have hmul : (tail x : ℂ) * (w x * (Real.exp (u * x j₀) : ℂ)) =
            w x * ((tail x * Real.exp (u * x j₀) : ℝ) : ℂ) := by push_cast; ring
        rw [hmul, wick_tail_mul_exp_eq (m := m) j₀ rfl s u x, Complex.ofReal_exp,
          Complex.ofReal_sum]
        dsimp only [w]
        rw [← Complex.exp_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hlt : (j : ℕ) < m
        · have hne : j ≠ j₀ := fun h ↦ by subst h; exact Nat.lt_irrefl m hlt
          have hnotgt : ¬ (m < (j : ℕ)) := Nat.not_lt.mpr hlt.le
          simp [hlt, hne, hnotgt]
        · simp [hlt, s_tail]
      rw [hrew νpos, hrew νneg]
      exact ih (Nat.le_of_succ_le hm) ξ (Function.update s_tail j₀ u) (hsu_box u hu)
    have hwick := integral_complex_weight_exp_I_eq (measurable_pi_apply j₀)
      (measurable_wick_head m ξ) ⟨1, norm_wick_head_le_one m ξ⟩
      (hr j₀) hintpos' hintneg' hreal_eq (ξ j₀)
    rwa [wick_unwrap_integral j₀ rfl ξ s νpos, wick_unwrap_integral j₀ rfl ξ s νneg] at hwick

/-- Coordinate-by-coordinate Wick rotation for two finite measures `νpos, νneg` on `Fin k → ℝ`
that have finite exponential moments and matching real moment-generating functions on a centered
open box `∏ j, (-r j, r j)`. -/
private lemma eq_of_integral_exp_sum_eq
    {k : ℕ} {νpos νneg : Measure (Fin k → ℝ)} [IsFiniteMeasure νpos] [IsFiniteMeasure νneg]
    {r : Fin k → ℝ} (hr : ∀ j, 0 < r j)
    (hintpos : ∀ s : Fin k → ℝ, (∀ j, s j ∈ Set.Ioo (-r j) (r j)) →
      Integrable (fun x : Fin k → ℝ ↦ Real.exp (∑ j, s j * x j)) νpos)
    (hintneg : ∀ s : Fin k → ℝ, (∀ j, s j ∈ Set.Ioo (-r j) (r j)) →
      Integrable (fun x : Fin k → ℝ ↦ Real.exp (∑ j, s j * x j)) νneg)
    (heq : ∀ s : Fin k → ℝ, (∀ j, s j ∈ Set.Ioo (-r j) (r j)) →
      ∫ x, Real.exp (∑ j, s j * x j) ∂νpos = ∫ x, Real.exp (∑ j, s j * x j) ∂νneg) :
    νpos = νneg := by
  have hstep := wick_rotate_step hr hintpos hintneg heq
  have hchar_raw : ∀ ξ : Fin k → ℝ,
      ∫ x, Complex.exp (∑ j : Fin k, (ξ j : ℂ) * (x j : ℂ) * I) ∂νpos =
        ∫ x, Complex.exp (∑ j : Fin k, (ξ j : ℂ) * (x j : ℂ) * I) ∂νneg := fun ξ ↦ by
    have h0 : ∀ j, (0 : ℝ) ∈ Set.Ioo (-r j) (r j) := fun j ↦
      Set.mem_Ioo.mpr ⟨neg_lt_zero.mpr (hr j), hr j⟩
    simpa [Fin.is_lt] using hstep k le_rfl ξ 0 h0
  let e : (Fin k → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin k) := MeasurableEquiv.toLp 2 (Fin k → ℝ)
  have : IsFiniteMeasure (νpos.map e) := Measure.isFiniteMeasure_map νpos e
  have : IsFiniteMeasure (νneg.map e) := Measure.isFiniteMeasure_map νneg e
  have hchar : charFun (νpos.map e) = charFun (νneg.map e) := by
    ext ξ
    rw [charFun_apply, charFun_apply, integral_map_equiv, integral_map_equiv]
    have hinner : ∀ x : Fin k → ℝ,
        ((⟪e x, ξ⟫ : ℝ) : ℂ) * I = ∑ j : Fin k, (ξ j : ℂ) * (x j : ℂ) * I := by
      intro x
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Complex.ofReal_sum, Finset.sum_mul, e,
        MeasurableEquiv.coe_toLp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast; ring
    simp_rw [hinner]
    exact hchar_raw (fun j ↦ ξ j)
  exact e.map_measurableEquiv_injective (Measure.ext_of_charFun hchar)

end ExponentialFamilyAux

/-! ### Full-rank exponential-family completeness -/

/-- **Multivariate $k$-parameter full-rank exponential-family completeness**: for any
$\sigma$-finite measure $\mu$ on $\mathrm{Fin}\,k \to \mathbb{R}$, any almost-everywhere strongly
measurable $f : (\mathrm{Fin}\,k \to \mathbb{R}) \to \mathbb{R}$, and any nonempty open box
$\prod_{j} (a_j, b_j) \subset \mathbb{R}^k$, if $x \mapsto f(x) \exp(\sum_j t_j x_j)$ is
$\mu$-integrable with integral zero for every $t$ in the box, then $f = 0$ $\mu$-almost
everywhere. -/
theorem ae_eq_zero_of_integral_exp_sum_mul_eq_zero
    {k : ℕ} {μ : Measure (Fin k → ℝ)} [SigmaFinite μ]
    {f : (Fin k → ℝ) → ℝ} (hf : AEStronglyMeasurable f μ)
    {a b : Fin k → ℝ} (hab : ∀ j, a j < b j)
    (hint : ∀ t : Fin k → ℝ, (∀ j, t j ∈ Set.Ioo (a j) (b j)) →
      Integrable (fun x ↦ f x * Real.exp (∑ j, t j * x j)) μ)
    (hzero : ∀ t : Fin k → ℝ, (∀ j, t j ∈ Set.Ioo (a j) (b j)) →
      ∫ x, f x * Real.exp (∑ j, t j * x j) ∂μ = 0) :
    f =ᵐ[μ] 0 := by
  let t₀ : Fin k → ℝ := fun j ↦ (a j + b j) / 2
  let r : Fin k → ℝ := fun j ↦ (b j - a j) / 2
  have hr : ∀ j, 0 < r j := fun j ↦ by dsimp [r]; linarith [hab j]
  have ht₀_mem : ∀ j, t₀ j ∈ Set.Ioo (a j) (b j) := fun j ↦ by
    dsimp [t₀]; constructor <;> linarith [hab j]
  have hshift_mem : ∀ s : Fin k → ℝ, (∀ j, s j ∈ Set.Ioo (-r j) (r j)) →
      ∀ j, (t₀ j + s j) ∈ Set.Ioo (a j) (b j) := by
    intro s hs j
    have h1 := (hs j).1
    have h2 := (hs j).2
    dsimp [t₀, r] at h1 h2 ⊢
    constructor <;> linarith
  let g : (Fin k → ℝ) → ℝ := fun x ↦ f x * Real.exp (∑ j, t₀ j * x j)
  have hg_meas : AEStronglyMeasurable g μ := by
    refine hf.mul (Real.continuous_exp.measurable.comp ?_).aestronglyMeasurable
    exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
  have hg_int : Integrable g μ := hint t₀ ht₀_mem
  let gpos : (Fin k → ℝ) → ℝ := fun x ↦ max (g x) 0
  let gneg : (Fin k → ℝ) → ℝ := fun x ↦ max (-g x) 0
  have hgpos_int : Integrable gpos μ := hg_int.pos_part
  have hgneg_int : Integrable gneg μ := hg_int.neg.pos_part
  have hgpos_nn : ∀ x, 0 ≤ gpos x := fun _ ↦ le_max_right _ _
  have hgneg_nn : ∀ x, 0 ≤ gneg x := fun _ ↦ le_max_right _ _
  have hgpos_ae : AEMeasurable (fun x ↦ ENNReal.ofReal (gpos x)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hg_meas.aemeasurable.max aemeasurable_const)
  have hgneg_ae : AEMeasurable (fun x ↦ ENNReal.ofReal (gneg x)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hg_meas.aemeasurable.neg.max aemeasurable_const)
  let νpos : Measure (Fin k → ℝ) := μ.withDensity (fun x ↦ ENNReal.ofReal (gpos x))
  let νneg : Measure (Fin k → ℝ) := μ.withDensity (fun x ↦ ENNReal.ofReal (gneg x))
  have : IsFiniteMeasure νpos := isFiniteMeasure_withDensity_ofReal hgpos_int.hasFiniteIntegral
  have : IsFiniteMeasure νneg := isFiniteMeasure_withDensity_ofReal hgneg_int.hasFiniteIntegral
  have hprod_eq : ∀ (s : Fin k → ℝ) (x : Fin k → ℝ),
      g x * Real.exp (∑ j, s j * x j) = f x * Real.exp (∑ j, (t₀ j + s j) * x j) := fun s x ↦ by
    dsimp only [g]
    rw [mul_assoc, ← Real.exp_add, ← Finset.sum_add_distrib]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hg_s_int : ∀ s : Fin k → ℝ, (∀ j, s j ∈ Set.Ioo (-r j) (r j)) →
      Integrable (fun x ↦ g x * Real.exp (∑ j, s j * x j)) μ := fun s hs ↦ by
    simpa only [hprod_eq s] using hint (fun j ↦ t₀ j + s j) (hshift_mem s hs)
  have hgpos_s_int : ∀ s : Fin k → ℝ, (∀ j, s j ∈ Set.Ioo (-r j) (r j)) →
      Integrable (fun x ↦ gpos x * Real.exp (∑ j, s j * x j)) μ := by
    intro s hs
    refine (hg_s_int s hs).pos_part.congr (ae_of_all _ fun x ↦ ?_)
    have he : 0 < Real.exp (∑ j, s j * x j) := Real.exp_pos _
    by_cases hg0 : 0 ≤ g x
    · simp [gpos, max_eq_left hg0, max_eq_left (mul_nonneg hg0 he.le)]
    · have hlt : g x < 0 := not_le.mp hg0
      simp [gpos, max_eq_right hlt.le, max_eq_right (mul_nonpos_of_nonpos_of_nonneg hlt.le he.le)]
  have hgneg_s_int : ∀ s : Fin k → ℝ, (∀ j, s j ∈ Set.Ioo (-r j) (r j)) →
      Integrable (fun x ↦ gneg x * Real.exp (∑ j, s j * x j)) μ := by
    intro s hs
    refine (hg_s_int s hs).neg.pos_part.congr (ae_of_all _ fun x ↦ ?_)
    have he : 0 < Real.exp (∑ j, s j * x j) := Real.exp_pos _
    by_cases hg0 : 0 ≤ -g x
    · change max (-(g x * Real.exp (∑ j, s j * x j))) 0 =
        max (-g x) 0 * Real.exp (∑ j, s j * x j)
      have hmul : 0 ≤ -(g x * Real.exp (∑ j, s j * x j)) := by
        rw [← neg_mul]; exact mul_nonneg hg0 he.le
      rw [max_eq_left hmul, max_eq_left hg0, neg_mul]
    · have hlt : -g x < 0 := not_le.mp hg0
      change max (-(g x * Real.exp (∑ j, s j * x j))) 0 =
        max (-g x) 0 * Real.exp (∑ j, s j * x j)
      have hmul : -(g x * Real.exp (∑ j, s j * x j)) ≤ 0 := by
        rw [← neg_mul]; exact mul_nonpos_of_nonpos_of_nonneg hlt.le he.le
      rw [max_eq_right hmul, max_eq_right hlt.le, zero_mul]
  have hintpos : ∀ s : Fin k → ℝ, (∀ j, s j ∈ Set.Ioo (-r j) (r j)) →
      Integrable (fun x ↦ Real.exp (∑ j, s j * x j)) νpos := by
    intro s hs
    refine (integrable_withDensity_iff_integrable_smul₀' hgpos_ae
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mpr ?_
    exact (hgpos_s_int s hs).congr
      (ae_of_all _ fun x ↦ by simp [ENNReal.toReal_ofReal (hgpos_nn x)])
  have hintneg : ∀ s : Fin k → ℝ, (∀ j, s j ∈ Set.Ioo (-r j) (r j)) →
      Integrable (fun x ↦ Real.exp (∑ j, s j * x j)) νneg := by
    intro s hs
    refine (integrable_withDensity_iff_integrable_smul₀' hgneg_ae
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mpr ?_
    exact (hgneg_s_int s hs).congr
      (ae_of_all _ fun x ↦ by simp [ENNReal.toReal_ofReal (hgneg_nn x)])
  have heq : ∀ s : Fin k → ℝ, (∀ j, s j ∈ Set.Ioo (-r j) (r j)) →
      ∫ x, Real.exp (∑ j, s j * x j) ∂νpos = ∫ x, Real.exp (∑ j, s j * x j) ∂νneg := by
    intro s hs
    rw [integral_withDensity_eq_integral_toReal_smul₀ hgpos_ae
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul₀ hgneg_ae
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have h1 : ∫ x, (ENNReal.ofReal (gpos x)).toReal • Real.exp (∑ j, s j * x j) ∂μ =
        ∫ x, gpos x * Real.exp (∑ j, s j * x j) ∂μ :=
      integral_congr_ae (ae_of_all _ fun x ↦ by simp [ENNReal.toReal_ofReal (hgpos_nn x)])
    have h2 : ∫ x, (ENNReal.ofReal (gneg x)).toReal • Real.exp (∑ j, s j * x j) ∂μ =
        ∫ x, gneg x * Real.exp (∑ j, s j * x j) ∂μ :=
      integral_congr_ae (ae_of_all _ fun x ↦ by simp [ENNReal.toReal_ofReal (hgneg_nn x)])
    rw [h1, h2]
    have hz : ∫ x, g x * Real.exp (∑ j, s j * x j) ∂μ = 0 := by
      simpa only [hprod_eq s] using hzero (fun j ↦ t₀ j + s j) (hshift_mem s hs)
    have hsub : ∫ x, gpos x * Real.exp (∑ j, s j * x j) ∂μ -
        ∫ x, gneg x * Real.exp (∑ j, s j * x j) ∂μ = 0 := by
      rw [← integral_sub (hgpos_s_int s hs) (hgneg_s_int s hs)]
      refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans hz
      rw [← sub_mul, ← exp_posPart_sub_negPart_eq g x]
    linarith
  have hν_eq : νpos = νneg := eq_of_integral_exp_sum_eq hr hintpos hintneg heq
  have hdens_eq : (fun x ↦ ENNReal.ofReal (gpos x)) =ᵐ[μ] (fun x ↦ ENNReal.ofReal (gneg x)) :=
    (withDensity_eq_iff_of_sigmaFinite hgpos_ae hgneg_ae).mp hν_eq
  filter_upwards [hdens_eq] with x hx
  have hgx_eq : gpos x = gneg x :=
    (ENNReal.ofReal_eq_ofReal_iff (hgpos_nn x) (hgneg_nn x)).mp hx
  have hgx0 : g x = 0 := by
    rw [exp_posPart_sub_negPart_eq g x]
    exact sub_eq_zero.mpr hgx_eq
  exact (mul_eq_zero.mp hgx0).resolve_right (Real.exp_pos _).ne'

/-- **Univariate exponential-family completeness**: for any $\sigma$-finite measure $\mu$ on
$\mathbb{R}$, any almost-everywhere strongly measurable $f : \mathbb{R} \to \mathbb{R}$, and any
nonempty open interval $(a, b)$, if $x \mapsto f(x) \exp(t x)$ is $\mu$-integrable with integral
zero for every $t \in (a, b)$, then $f = 0$ $\mu$-almost everywhere. -/
theorem ae_eq_zero_of_integral_exp_mul_eq_zero
    {μ : Measure ℝ} [SigmaFinite μ]
    {f : ℝ → ℝ} (hf : AEStronglyMeasurable f μ)
    {a b : ℝ} (hab : a < b)
    (hint : ∀ t ∈ Set.Ioo a b, Integrable (fun x ↦ f x * Real.exp (t * x)) μ)
    (hzero : ∀ t ∈ Set.Ioo a b, ∫ x, f x * Real.exp (t * x) ∂μ = 0) :
    f =ᵐ[μ] 0 := by
  let e : ℝ ≃ᵐ (Fin 1 → ℝ) := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have : SigmaFinite (μ.map e) := e.sigmaFinite_map
  have hf_map : AEStronglyMeasurable (f ∘ e.symm) (μ.map e) := by
    rw [aestronglyMeasurable_iff_aemeasurable]
    exact ((aemeasurable_map_equiv_iff e (f := f ∘ e.symm)).mpr
      (by simpa [Function.comp_def] using hf.aemeasurable))
  have hae : f ∘ e.symm =ᵐ[μ.map e] 0 := by
    refine ae_eq_zero_of_integral_exp_sum_mul_eq_zero hf_map (a := fun _ ↦ a) (b := fun _ ↦ b)
      (fun _ ↦ hab) ?_ ?_
    · intro t ht
      refine (integrable_map_equiv e _).mpr ?_
      exact (hint (t 0) (ht 0)).congr (ae_of_all _ fun x ↦ by simp [e])
    · intro t ht
      rw [integral_map_equiv]
      simpa [e] using hzero (t 0) (ht 0)
  have hpb := ae_of_ae_map e.measurable.aemeasurable hae
  filter_upwards [hpb] with x hx
  simpa [e] using hx

/-! ### Three-parameter normal–chi-squared completeness -/

/-- **Three-parameter normal–chi-squared completeness**: for any $\sigma$-finite measure $\mu$ on
$\mathbb{R} \times \mathbb{R} \times \mathbb{R}$ and any almost-everywhere strongly measurable
$h : \mathbb{R} \times \mathbb{R} \times \mathbb{R} \to \mathbb{R}$, if the natural-parameter
exponential integral
$\int h(p_1, p_2, p_3) \exp\bigl(\frac{\mu_1}{\sigma^2} p_1 + \frac{\mu_2}{\sigma^2} p_2 -
\frac{1}{2\sigma^2} p_3\bigr)\,d\mu$
is integrable and vanishes for all $\mu_1, \mu_2 \in \mathbb{R}$ and $\sigma > 0$, then
$h = 0$ $\mu$-almost everywhere. -/
theorem ae_eq_zero_of_normal_chiSq_integral_eq_zero
    {μ : Measure (ℝ × ℝ × ℝ)} [SigmaFinite μ]
    {h : ℝ × ℝ × ℝ → ℝ} (hh : AEStronglyMeasurable h μ)
    (hint : ∀ (μ₁ μ₂ σ : ℝ), 0 < σ →
      Integrable (fun p : ℝ × ℝ × ℝ ↦
        h p * Real.exp ((μ₁ / σ ^ 2) * p.1 + (μ₂ / σ ^ 2) * p.2.1 -
          (1 / (2 * σ ^ 2)) * p.2.2)) μ)
    (hzero : ∀ (μ₁ μ₂ σ : ℝ), 0 < σ →
      ∫ p : ℝ × ℝ × ℝ,
        h p * Real.exp ((μ₁ / σ ^ 2) * p.1 + (μ₂ / σ ^ 2) * p.2.1 -
          (1 / (2 * σ ^ 2)) * p.2.2) ∂μ = 0) :
    h =ᵐ[μ] 0 := by
  let e : (ℝ × ℝ × ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    { toFun := fun p i ↦ match i with
        | ⟨0, _⟩ => p.1
        | ⟨1, _⟩ => p.2.1
        | ⟨2, _⟩ => p.2.2
      invFun := fun x ↦ (x 0, x 1, x 2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun x ↦ by ext i; fin_cases i <;> rfl
      measurable_toFun := by
        refine measurable_pi_iff.mpr fun i ↦ ?_
        fin_cases i
        · exact measurable_fst
        · exact measurable_fst.comp measurable_snd
        · exact measurable_snd.comp measurable_snd
      measurable_invFun :=
        (measurable_pi_apply 0).prodMk ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2)) }
  have : SigmaFinite (μ.map e) := e.sigmaFinite_map
  have hh_map : AEStronglyMeasurable (h ∘ e.symm) (μ.map e) := by
    rw [aestronglyMeasurable_iff_aemeasurable]
    exact ((aemeasurable_map_equiv_iff e (f := h ∘ e.symm)).mpr
      (by simpa [Function.comp_def] using hh.aemeasurable))
  let a : Fin 3 → ℝ := fun i ↦ match i with
    | ⟨0, _⟩ => -1
    | ⟨1, _⟩ => -1
    | ⟨2, _⟩ => -1
  let b : Fin 3 → ℝ := fun i ↦ match i with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => -1 / 2
  have hab : ∀ j, a j < b j := fun j ↦ by fin_cases j <;> norm_num [a, b]
  have hreparam : ∀ (t : Fin 3 → ℝ), (∀ j, t j ∈ Set.Ioo (a j) (b j)) →
      ∃ (μ₁ μ₂ σ : ℝ), 0 < σ ∧
        ∀ p : ℝ × ℝ × ℝ,
          ∑ j : Fin 3, t j * e p j =
            (μ₁ / σ ^ 2) * p.1 + (μ₂ / σ ^ 2) * p.2.1 - (1 / (2 * σ ^ 2)) * p.2.2 := by
    intro t ht
    have ht2 : t 2 < -1 / 2 := (ht 2).2
    have hneg2 : 0 < -2 * t 2 := by linarith
    let σ : ℝ := 1 / Real.sqrt (-2 * t 2)
    have hσ : 0 < σ := by positivity
    have hσ2 : σ ^ 2 = 1 / (-2 * t 2) := by
      dsimp only [σ]
      rw [div_pow, one_pow, Real.sq_sqrt hneg2.le]
    have hinv : 1 / (2 * σ ^ 2) = -t 2 := by rw [hσ2]; field_simp
    refine ⟨t 0 * σ ^ 2, t 1 * σ ^ 2, σ, hσ, fun p ↦ ?_⟩
    rw [Fin.sum_univ_three]
    have h0 : (t 0 * σ ^ 2 / σ ^ 2) = t 0 := by field_simp [hσ.ne']
    have h1 : (t 1 * σ ^ 2 / σ ^ 2) = t 1 := by field_simp [hσ.ne']
    rw [h0, h1, hinv]
    simp [e]
  have hae : h ∘ e.symm =ᵐ[μ.map e] 0 := by
    refine ae_eq_zero_of_integral_exp_sum_mul_eq_zero hh_map hab ?_ ?_
    · intro t ht
      obtain ⟨μ₁, μ₂, σ, hσ, hparam⟩ := hreparam t ht
      refine (integrable_map_equiv e _).mpr ?_
      exact (hint μ₁ μ₂ σ hσ).congr (ae_of_all _ fun p ↦ by simp [hparam p])
    · intro t ht
      obtain ⟨μ₁, μ₂, σ, hσ, hparam⟩ := hreparam t ht
      rw [integral_map_equiv]
      simpa [hparam] using hzero μ₁ μ₂ σ hσ
  have hpb := ae_of_ae_map e.measurable.aemeasurable hae
  filter_upwards [hpb] with p hp
  simpa [e] using hp

/-! ### Complete families and Lehmann–Scheffé theorems -/

section LehmannScheffe

/-- A family of measures $Q : \Theta \to \mathrm{Measure}\,S$ is **complete** if every real
statistic $g : S \to \mathbb{R}$ that is $Q(\theta)$-integrable with mean zero for all
$\theta \in \Theta$ vanishes $Q(\theta)$-almost everywhere for all $\theta \in \Theta$. -/
def IsCompleteFamily {Θ S : Type*} [MeasurableSpace S] (Q : Θ → Measure S) : Prop :=
  ∀ g : S → ℝ, (∀ θ, Integrable g (Q θ)) → (∀ θ, ∫ s, g s ∂(Q θ) = 0) →
    ∀ θ, g =ᵐ[Q θ] 0

/-- Characterization of `IsCompleteFamily` in terms of unbiased zero-expectation statistics. -/
@[simp, grind =]
theorem isCompleteFamily_iff {Θ S : Type*} [MeasurableSpace S] {Q : Θ → Measure S} :
    IsCompleteFamily Q ↔
      ∀ g : S → ℝ, (∀ θ, Integrable g (Q θ)) → (∀ θ, ∫ s, g s ∂(Q θ) = 0) →
        ∀ θ, g =ᵐ[Q θ] 0 :=
  Iff.rfl

/-- Elimination rule for `IsCompleteFamily`: any $Q(\theta)$-integrable statistic with zero
expectation across $\Theta$ is $Q(\theta)$-almost everywhere zero. -/
theorem IsCompleteFamily.ae_eq_zero {Θ S : Type*} [MeasurableSpace S] {Q : Θ → Measure S}
    (hQ : IsCompleteFamily Q) {g : S → ℝ}
    (hint : ∀ θ, Integrable g (Q θ)) (hzero : ∀ θ, ∫ s, g s ∂(Q θ) = 0) (θ : Θ) :
    g =ᵐ[Q θ] 0 :=
  hQ g hint hzero θ

/-- Completeness is preserved under pushing forward by a measurable equivalence. -/
theorem IsCompleteFamily.map_measurableEquiv {Θ S T : Type*} [MeasurableSpace S]
    [MeasurableSpace T] {Q : Θ → Measure S} (hQ : IsCompleteFamily Q) (e : S ≃ᵐ T) :
    IsCompleteFamily (fun θ ↦ (Q θ).map e) := by
  intro g hint hzero θ
  have hint' : ∀ θ, Integrable (g ∘ e) (Q θ) := fun θ ↦ (integrable_map_equiv e g).mp (hint θ)
  have hzero' : ∀ θ, ∫ s, g (e s) ∂(Q θ) = 0 := fun θ ↦ by
    rw [← integral_map_equiv e g]
    exact hzero θ
  have hae := hQ (g ∘ e) hint' hzero' θ
  have hmap : ((Q θ).map e).map e.symm = Q θ := by
    rw [Measure.map_map e.symm.measurable e.measurable]
    simp only [MeasurableEquiv.symm_comp_self, Measure.map_id]
  have hae' : ∀ᵐ y ∂((Q θ).map e), g (e (e.symm y)) = 0 := by
    refine ae_of_ae_map e.symm.measurable.aemeasurable (p := fun s ↦ g (e s) = 0) ?_
    rw [hmap]
    exact hae
  filter_upwards [hae'] with y hy
  simpa only [MeasurableEquiv.apply_symm_apply, Pi.zero_apply] using hy

/-- **Lehmann–Scheffé uniqueness**: if the induced law family $\theta \mapsto P(\theta)_* T$ of a
measurable statistic $T : \Omega \to S$ is complete, then any two measurable functions
$g_1, g_2 : S \to \mathbb{R}$ with equal expectation under every $P(\theta)$ satisfy
$g_1 \circ T = g_2 \circ T$ $P(\theta)$-almost everywhere for every $\theta$. -/
theorem lehmann_scheffe_unique
    {Θ Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Θ → Measure Ω} {T : Ω → S} (hT : Measurable T)
    (hcomp : IsCompleteFamily (fun θ ↦ (P θ).map T))
    {g₁ g₂ : S → ℝ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hint₁ : ∀ θ, Integrable (g₁ ∘ T) (P θ))
    (hint₂ : ∀ θ, Integrable (g₂ ∘ T) (P θ))
    (heq : ∀ θ, ∫ ω, g₁ (T ω) ∂(P θ) = ∫ ω, g₂ (T ω) ∂(P θ)) :
    ∀ θ, g₁ ∘ T =ᵐ[P θ] g₂ ∘ T := by
  let d : S → ℝ := fun s ↦ g₁ s - g₂ s
  have hd_meas : Measurable d := hg₁.sub hg₂
  have hd_int : ∀ θ, Integrable d ((P θ).map T) := fun θ ↦
    (integrable_map_measure hd_meas.aestronglyMeasurable hT.aemeasurable).mpr
      ((hint₁ θ).sub (hint₂ θ))
  have hd_zero : ∀ θ, ∫ s, d s ∂((P θ).map T) = 0 := fun θ ↦ by
    rw [integral_map hT.aemeasurable hd_meas.aestronglyMeasurable]
    change ∫ ω, ((g₁ ∘ T) ω - (g₂ ∘ T) ω) ∂(P θ) = 0
    rw [integral_sub (hint₁ θ) (hint₂ θ)]
    exact sub_eq_zero.mpr (heq θ)
  have hae := hcomp d hd_int hd_zero
  intro θ
  have hpb := ae_of_ae_map hT.aemeasurable (hae θ)
  filter_upwards [hpb] with ω hω
  exact sub_eq_zero.mp hω

/-- **Lehmann–Scheffé UMVUE theorem**: suppose $T : \Omega \to S$ is a complete statistic for a
family of probability measures $P : \Theta \to \mathrm{Measure}\,\Omega$, $g_0 \circ T$ is a
square-integrable unbiased estimator of $\gamma : \Theta \to \mathbb{R}$, and $\delta$ is any
square-integrable unbiased estimator of $\gamma$ whose conditional expectation given
$\sigma(T)$ admits a parameter-free measurable version $g \circ T$. Then
$g_0 \circ T = \mathbb{E}_{P(\theta)}[\delta \mid \sigma(T)]$ $P(\theta)$-almost everywhere and
$g_0 \circ T$ achieves minimum mean squared error at every $\theta$, with equality if and only if
$\delta = g_0 \circ T$ $P(\theta)$-almost everywhere. -/
theorem lehmann_scheffe_umvue
    {Θ Ω S : Type*} [m₀ : MeasurableSpace Ω] [mS : MeasurableSpace S]
    {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {T : Ω → S} (hT : Measurable T)
    (hcomp : IsCompleteFamily (fun θ ↦ (P θ).map T))
    {γ : Θ → ℝ} {g₀ : S → ℝ} (hg₀ : Measurable g₀)
    (hmem₀ : ∀ θ, MemLp (g₀ ∘ T) 2 (P θ))
    (hunb₀ : ∀ θ, ∫ ω, g₀ (T ω) ∂(P θ) = γ θ)
    {δ : Ω → ℝ} (hmem : ∀ θ, MemLp δ 2 (P θ))
    (hunb : ∀ θ, ∫ ω, δ ω ∂(P θ) = γ θ)
    (hsuff : ∃ g : S → ℝ, Measurable g ∧
      ∀ θ, (P θ)[δ | MeasurableSpace.comap T mS] =ᵐ[P θ] g ∘ T) :
    (∀ θ, g₀ ∘ T =ᵐ[P θ] (P θ)[δ | MeasurableSpace.comap T mS]) ∧
    (∀ θ, ∫ ω, (g₀ (T ω) - γ θ) ^ 2 ∂(P θ) ≤ ∫ ω, (δ ω - γ θ) ^ 2 ∂(P θ)) ∧
    (∀ θ, ∫ ω, (g₀ (T ω) - γ θ) ^ 2 ∂(P θ) = ∫ ω, (δ ω - γ θ) ^ 2 ∂(P θ) ↔
      δ =ᵐ[P θ] g₀ ∘ T) := by
  obtain ⟨g, hg, hcond⟩ := hsuff
  have hm : MeasurableSpace.comap T mS ≤ m₀ := hT.comap_le
  have hg_int : ∀ θ, Integrable (g ∘ T) (P θ) := fun θ ↦
    integrable_condExp.congr (hcond θ)
  have hg₀_int : ∀ θ, Integrable (g₀ ∘ T) (P θ) := fun θ ↦
    (hmem₀ θ).integrable one_le_two
  have hg_eq : ∀ θ, ∫ ω, g₀ (T ω) ∂(P θ) = ∫ ω, g (T ω) ∂(P θ) := fun θ ↦ by
    rw [hunb₀ θ, ← hunb θ, ← integral_condExp_eq hm δ]
    exact integral_congr_ae (hcond θ)
  have hae_g : ∀ θ, g₀ ∘ T =ᵐ[P θ] g ∘ T :=
    lehmann_scheffe_unique hT hcomp hg₀ hg hg₀_int hg_int hg_eq
  have hae_cond : ∀ θ, g₀ ∘ T =ᵐ[P θ] (P θ)[δ | MeasurableSpace.comap T mS] := fun θ ↦
    (hae_g θ).trans (hcond θ).symm
  have hcongr : ∀ θ, ∫ ω, (g₀ (T ω) - γ θ) ^ 2 ∂(P θ) =
      ∫ ω, ‖(P θ)[δ | MeasurableSpace.comap T mS] ω - γ θ‖ ^ 2 ∂(P θ) := fun θ ↦ by
    refine integral_congr_ae ?_
    filter_upwards [hae_cond θ] with ω hω
    simp only [Function.comp_apply] at hω
    rw [hω, Real.norm_eq_abs, sq_abs]
  have hδ_norm : ∀ θ, ∫ ω, (δ ω - γ θ) ^ 2 ∂(P θ) = ∫ ω, ‖δ ω - γ θ‖ ^ 2 ∂(P θ) := fun θ ↦ by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [Real.norm_eq_abs, sq_abs]
  refine ⟨hae_cond, ?_, ?_⟩
  · intro θ
    rw [hcongr θ, hδ_norm θ]
    exact integral_norm_condExp_sub_sq_le hm (hmem θ) (γ θ)
  · intro θ
    rw [hcongr θ, hδ_norm θ, integral_norm_condExp_sub_sq_eq_iff hm (hmem θ) (γ θ)]
    exact ⟨fun h ↦ h.trans (hae_cond θ).symm, fun h ↦ h.trans (hae_cond θ)⟩

end LehmannScheffe

/-! ### Concrete nontrivial witnesses -/

section Witnesses

/-- Positive witness: three-parameter normal–chi-squared completeness holds on the non-rectangular
cone `{p : ℝ × ℝ × ℝ | 0 < p.2.2 ∧ p.2.1 < p.1}` with restricted Lebesgue measure. -/
theorem ae_eq_zero_of_normal_chiSq_cone_witness
    {h : ℝ × ℝ × ℝ → ℝ}
    (hh : AEStronglyMeasurable h
      (volume.restrict {p : ℝ × ℝ × ℝ | 0 < p.2.2 ∧ p.2.1 < p.1}))
    (hint : ∀ (μ₁ μ₂ σ : ℝ), 0 < σ →
      Integrable (fun p : ℝ × ℝ × ℝ ↦
        h p * Real.exp ((μ₁ / σ ^ 2) * p.1 + (μ₂ / σ ^ 2) * p.2.1 -
          (1 / (2 * σ ^ 2)) * p.2.2))
        (volume.restrict {p : ℝ × ℝ × ℝ | 0 < p.2.2 ∧ p.2.1 < p.1}))
    (hzero : ∀ (μ₁ μ₂ σ : ℝ), 0 < σ →
      ∫ p : ℝ × ℝ × ℝ,
        h p * Real.exp ((μ₁ / σ ^ 2) * p.1 + (μ₂ / σ ^ 2) * p.2.1 -
          (1 / (2 * σ ^ 2)) * p.2.2)
          ∂(volume.restrict {p : ℝ × ℝ × ℝ | 0 < p.2.2 ∧ p.2.1 < p.1}) = 0) :
    h =ᵐ[volume.restrict {p : ℝ × ℝ × ℝ | 0 < p.2.2 ∧ p.2.1 < p.1}] 0 :=
  ae_eq_zero_of_normal_chiSq_integral_eq_zero hh hint hzero

/-- Negative witness: the centered Gaussian scale family $\{N(0, \sigma^2) : \sigma > 0\}$ is not
complete, witnessed by the unbiased odd statistic $g(x) = x$. -/
theorem not_isCompleteFamily_gaussianReal_zero :
    ¬ IsCompleteFamily
      (fun σ : {σ : ℝ // 0 < σ} ↦ gaussianReal 0 ⟨σ.val ^ 2, sq_nonneg σ.val⟩) := by
  intro hcomp
  have hint : ∀ σ : {σ : ℝ // 0 < σ},
      Integrable (fun x : ℝ ↦ x) (gaussianReal 0 ⟨σ.val ^ 2, sq_nonneg σ.val⟩) := fun _ ↦
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hmean : ∀ σ : {σ : ℝ // 0 < σ},
      ∫ x : ℝ, x ∂(gaussianReal 0 ⟨σ.val ^ 2, sq_nonneg σ.val⟩) = 0 := fun _ ↦
    integral_id_gaussianReal
  let σ₁ : {σ : ℝ // 0 < σ} := ⟨1, one_pos⟩
  have hae_raw := hcomp (fun x ↦ x) hint hmean σ₁
  have hv : (⟨σ₁.val ^ 2, sq_nonneg σ₁.val⟩ : ℝ≥0) = 1 :=
    NNReal.eq (by change σ₁.val ^ 2 = ((1 : ℝ≥0) : ℝ); norm_num [σ₁])
  have hae : (fun x : ℝ ↦ x) =ᵐ[gaussianReal 0 (1 : ℝ≥0)] 0 := by
    dsimp only at hae_raw
    rwa [hv] at hae_raw
  have hvar : Var[id; gaussianReal 0 (1 : ℝ≥0)] = 1 := by
    rw [variance_id_gaussianReal]
    norm_num
  have hvar0 : Var[id; gaussianReal 0 (1 : ℝ≥0)] = 0 := by
    rw [variance_eq_integral measurable_id.aemeasurable]
    have hint0 : ∫ x : ℝ, id x ∂(gaussianReal 0 (1 : ℝ≥0)) = 0 := by
      simpa only [id_def] using integral_id_gaussianReal (μ := 0) (v := (1 : ℝ≥0))
    rw [hint0]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with x hx
    simp [hx]
  linarith

end Witnesses

end ProbabilityTheory
