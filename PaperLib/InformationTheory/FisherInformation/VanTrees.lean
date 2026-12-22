module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Univariate Van Trees (Bayesian Cramér–Rao) Inequality

This module formalizes the univariate Van Trees (Bayesian Cramér–Rao) inequality (Gill & Levit
1995, *Bernoulli* 1(1–2), 59–79) for a parametric family of densities `f : X → ℝ → ℝ` with respect
to a $\sigma$-finite dominating measure `μ` and an absolutely continuous prior density
`lp : ℝ → ℝ` vanishing at the endpoints of a closed interval `[a, b]`. In addition to the general
product and division bounds for smooth scalar targets `ψ : ℝ → ℝ` and the identity specialization,
it establishes tensorization of Bayes Fisher information across `n`-fold product samples
(`Measure.pi`) and evaluates the canonical cosine-squared prior on `[-r, r]`, together with
concrete non-vacuity and endpoint-sharpness witnesses.

## Main declarations

- `InformationTheory.priorFisherInfo`, `InformationTheory.priorFisherInfo_def`,
  `InformationTheory.priorFisherInfo_nonneg`: prior Fisher information
  $\int_a^b (\lambda'(\theta))^2 / \lambda(\theta)\,\mathrm{d}\theta$.
- `InformationTheory.bayesFisherInfo`, `InformationTheory.bayesFisherInfo_def`,
  `InformationTheory.bayesFisherInfo_nonneg`: Bayes-averaged Fisher information
  $\int_a^b \lambda(\theta) \int_{\mathcal{X}} (f'(x, \theta))^2 / f(x, \theta)\,\mathrm{d}\mu(x)\,
  \mathrm{d}\theta$.
- `InformationTheory.sq_integral_mul_deriv_le_bayesMSE_mul_fisherInfo`,
  `InformationTheory.vanTrees_inequality_of_psi`, `InformationTheory.vanTrees_inequality`:
  Cauchy–Schwarz product form, positive-denominator division form for general targets $\psi$, and
  unit-mass identity specialization $1 / (I_{\mathrm{Bayes}} + I_{\mathrm{prior}}) \le
  \mathrm{BayesMSE}$.
- `InformationTheory.prodDensity`, `InformationTheory.prodDensity_def`,
  `InformationTheory.prodDensityDeriv`, `InformationTheory.prodDensityDeriv_def`,
  `InformationTheory.hasDerivAt_prodDensity`, `InformationTheory.integral_prodDensity_eq_one`,
  `InformationTheory.integral_prodDensityDeriv_eq_zero`,
  `InformationTheory.integral_sq_prodDensityDeriv_div_eq_mul`,
  `InformationTheory.bayesFisherInfo_prodDensity_eq_mul`: $n$-sample product density, score
  expansion, and additivity $I_{\mathrm{Bayes}}^{(n)} = n\,I_{\mathrm{Bayes}}^{(1)}$.
- `InformationTheory.cosineSqPrior`, `InformationTheory.cosineSqPrior_def`,
  `InformationTheory.cosineSqPriorDeriv`, `InformationTheory.cosineSqPriorDeriv_def`,
  `InformationTheory.cosineSqPrior_nonneg`, `InformationTheory.cosineSqPrior_neg_self`,
  `InformationTheory.cosineSqPrior_self`, `InformationTheory.hasDerivAt_cosineSqPrior`,
  `InformationTheory.cosineSqPriorDeriv_eq_zero_of_eq_zero`,
  `InformationTheory.integral_cosineSqPrior_eq_one`,
  `InformationTheory.priorFisherInfo_cosineSqPrior`: raised-cosine prior on $[-r, r]$ achieving
  unit mass, endpoint vanishing, and prior Fisher information $\pi^2 / r^2$.
- `InformationTheory.one_div_pi_sq_le_bayesMSE_cosineSqPrior`,
  `InformationTheory.exists_vanTrees_counterexample_without_boundary_zero`: concrete non-vacuity
  witness on $[0, 1] \times [-1, 1]$ and sharpness witness when endpoint vanishing is dropped.

## References

* Xin Chen, Jiameng Lyu, Shilin Yuan, Yuan Zhou, *Learning When to Restart: Nonstationary
  Newsvendor from Uncensored to Censored Demand*, arXiv:2509.18709 (2025) (source licensed under
  CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace InformationTheory

section FisherInfoDefs

/-- Prior Fisher information $I(\lambda) = \int_a^b \frac{(\lambda'(\theta))^2}{\lambda(\theta)}\,
\mathrm{d}\theta$ of a prior density `lp` with derivative `lp'` on `[a, b]`. -/
noncomputable def priorFisherInfo (lp lp' : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ θ in a..b, (lp' θ) ^ 2 / lp θ

/-- Definitional unfolding of `priorFisherInfo`. -/
lemma priorFisherInfo_def (lp lp' : ℝ → ℝ) (a b : ℝ) :
    priorFisherInfo lp lp' a b = ∫ θ in a..b, (lp' θ) ^ 2 / lp θ := by rfl

/-- Nonnegativity of `priorFisherInfo` when `a ≤ b` and `lp` is nonnegative on `[a, b]`. -/
theorem priorFisherInfo_nonneg {lp lp' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hl_nn : ∀ θ ∈ Icc a b, 0 ≤ lp θ) :
    0 ≤ priorFisherInfo lp lp' a b :=
  intervalIntegral.integral_nonneg hab fun θ hθ ↦ div_nonneg (sq_nonneg _) (hl_nn θ hθ)

/-- Bayes-averaged Fisher information
$\mathbb{E}_\lambda[I(\theta)] = \int_a^b \lambda(\theta) \int_{\mathcal{X}}
\frac{(f'(x, \theta))^2}{f(x, \theta)}\,\mathrm{d}\mu(x)\,\mathrm{d}\theta$ for a family of
densities `f` with parameter derivative `f'` with respect to `μ` and prior `lp` on `[a, b]`. -/
noncomputable def bayesFisherInfo {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f f' : X → ℝ → ℝ) (lp : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ θ in a..b, lp θ * ∫ x, (f' x θ) ^ 2 / f x θ ∂μ

/-- Definitional unfolding of `bayesFisherInfo`. -/
lemma bayesFisherInfo_def {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f f' : X → ℝ → ℝ) (lp : ℝ → ℝ) (a b : ℝ) :
    bayesFisherInfo μ f f' lp a b = ∫ θ in a..b, lp θ * ∫ x, (f' x θ) ^ 2 / f x θ ∂μ := by rfl

/-- Nonnegativity of `bayesFisherInfo` when `a ≤ b` and both `lp` and `f` are nonnegative on
`[a, b]`. -/
theorem bayesFisherInfo_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f f' : X → ℝ → ℝ} {lp : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hl_nn : ∀ θ ∈ Icc a b, 0 ≤ lp θ) (hf_nn : ∀ x, ∀ θ ∈ Icc a b, 0 ≤ f x θ) :
    0 ≤ bayesFisherInfo μ f f' lp a b :=
  intervalIntegral.integral_nonneg hab fun θ hθ ↦ mul_nonneg (hl_nn θ hθ)
    (integral_nonneg fun x ↦ div_nonneg (sq_nonneg _) (hf_nn x θ hθ))

end FisherInfoDefs

section VanTrees

private lemma intervalIntegrable_of_integrable_restrict_Icc {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : Integrable g (volume.restrict (Icc a b))) : IntervalIntegrable g volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg

private lemma integrable_restrict_Icc_of_intervalIntegrable {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) : Integrable g (volume.restrict (Icc a b)) :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hg

private lemma intervalIntegral_eq_integral_restrict_Icc {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    ∫ θ in a..b, g θ = ∫ θ, g θ ∂(volume.restrict (Icc a b)) := by
  rw [intervalIntegral.integral_of_le hab, restrict_Ioc_eq_restrict_Icc]

private lemma aestronglyMeasurable_of_hasDerivAt_Icc {a b : ℝ} {g g' : ℝ → ℝ}
    (hg : ∀ θ ∈ Icc a b, HasDerivAt g (g' θ) θ) :
    AEStronglyMeasurable g' (volume.restrict (Icc a b)) :=
  (aestronglyMeasurable_deriv g _).congr <|
    (ae_restrict_mem measurableSet_Icc).mono fun θ hθ ↦ (hg θ hθ).deriv

private lemma abs_deriv_le_half_add_sq_div {u u' : ℝ} (hu : 0 ≤ u) (h0 : u = 0 → u' = 0) :
    |u'| ≤ (1 / 2) * (u' ^ 2 / u + u) := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp [h0 rfl]
  · have h1 : 0 ≤ (|u'| - u) ^ 2 / (2 * u) := div_nonneg (sq_nonneg _) (by positivity)
    have h2 : (1 / 2) * (u' ^ 2 / u + u) - |u'| = (|u'| - u) ^ 2 / (2 * u) := by
      have habs : |u'| ^ 2 = u' ^ 2 := sq_abs u'
      field_simp [hpos.ne']; linarith
    linarith

private lemma abs_mul_le_half_add_sq_div {u u' w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (h0 : u = 0 → u' = 0) :
    |u' * w| ≤ (1 / 2) * ((u' ^ 2 / u) * w + u * w) := by
  rw [abs_mul, abs_of_nonneg hw]
  calc |u'| * w ≤ ((1 / 2) * (u' ^ 2 / u + u)) * w :=
        mul_le_mul_of_nonneg_right (abs_deriv_le_half_add_sq_div hu h0) hw
    _ = (1 / 2) * ((u' ^ 2 / u) * w + u * w) := by ring

private lemma abs_two_mul_cross_le {fx fx' l l' : ℝ} (hfx_nn : 0 ≤ fx) (hl_nn : 0 ≤ l)
    (hf0 : fx = 0 → fx' = 0) (hl0 : l = 0 → l' = 0) :
    |2 * l' * fx'| ≤ (fx' ^ 2 / fx) * l + fx * (l' ^ 2 / l) := by
  by_cases hfx : fx = 0
  · simp [hfx, hf0 hfx]
  · by_cases hl : l = 0
    · simp [hl, hl0 hl]
    · have hfx_pos : 0 < fx := lt_of_le_of_ne hfx_nn (Ne.symm hfx)
      have hl_pos : 0 < l := lt_of_le_of_ne hl_nn (Ne.symm hl)
      have hdiff_nn : 0 ≤ (|fx'| * l - fx * |l'|) ^ 2 / (fx * l) :=
        div_nonneg (sq_nonneg _) (by positivity)
      have hid : (fx' ^ 2 / fx) * l + fx * (l' ^ 2 / l) - |2 * l' * fx'| =
          (|fx'| * l - fx * |l'|) ^ 2 / (fx * l) := by
        have habs3 : |2 * l' * fx'| = 2 * |l'| * |fx'| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        rw [habs3, ← sq_abs fx', ← sq_abs l']; field_simp [hfx_pos.ne', hl_pos.ne']; ring
      linarith

private lemma joint_score_sq_identity {fx fx' l l' : ℝ}
    (hf0 : fx = 0 → fx' = 0) (hl0 : l = 0 → l' = 0) :
    (fx' / fx + l' / l) ^ 2 * (fx * l) =
      ((fx' ^ 2 / fx) * l + fx * (l' ^ 2 / l)) + 2 * l' * fx' := by
  by_cases hfx : fx = 0
  · simp [hfx, hf0 hfx]
  · by_cases hl : l = 0
    · simp [hl, hl0 hl]
    · field_simp [hfx, hl]; ring

private lemma mul_joint_score_eq_deriv {fx fx' l l' : ℝ}
    (hf0 : fx = 0 → fx' = 0) (hl0 : l = 0 → l' = 0) :
    (fx' / fx + l' / l) * (fx * l) = fx' * l + fx * l' := by
  by_cases hfx : fx = 0
  · simp [hfx, hf0 hfx]
  · by_cases hl : l = 0
    · simp [hl, hl0 hl]
    · field_simp [hfx, hl]

private lemma vanTrees_ibp_slice {a b : ℝ} (hab : a ≤ b)
    {lp lp' : ℝ → ℝ} (hla : lp a = 0) (hlb : lp b = 0)
    (hl_deriv : ∀ θ ∈ Icc a b, HasDerivAt lp (lp' θ) θ)
    {fx fx' : ℝ → ℝ} (hfx_deriv : ∀ θ ∈ Icc a b, HasDerivAt fx (fx' θ) θ)
    {ψ ψ' : ℝ → ℝ} (hψ_deriv : ∀ θ ∈ Icc a b, HasDerivAt ψ (ψ' θ) θ)
    (hψ'_int : IntervalIntegrable ψ' volume a b) (tx : ℝ)
    (hv'_int : IntervalIntegrable (fun θ ↦ fx' θ * lp θ + fx θ * lp' θ) volume a b) :
    ∫ θ in a..b, (tx - ψ θ) * (fx' θ * lp θ + fx θ * lp' θ) =
      ∫ θ in a..b, ψ' θ * (fx θ * lp θ) := by
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hu : ∀ θ ∈ uIcc a b, HasDerivAt (fun t ↦ tx - ψ t) (-ψ' θ) θ := fun θ hθ ↦ by
    have h1 := (hasDerivAt_const θ tx).sub (hψ_deriv θ (huIcc ▸ hθ))
    rw [zero_sub] at h1
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hv : ∀ θ ∈ uIcc a b, HasDerivAt (fun t ↦ fx t * lp t)
      (fx' θ * lp θ + fx θ * lp' θ) θ := fun θ hθ ↦
    ((hfx_deriv θ (huIcc ▸ hθ)).mul (hl_deriv θ (huIcc ▸ hθ))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hψ'_int.neg hv'_int,
    hla, hlb, mul_zero, mul_zero, mul_zero, mul_zero, sub_zero, zero_sub,
    ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun θ _ ↦ by ring

private lemma sq_integral_mul_le_integral_sq_mul_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have hf2 : Integrable (fun x ↦ f x ^ 2) μ := hf.integrable_sq
  have hg2 : Integrable (fun x ↦ g x ^ 2) μ := hg.integrable_sq
  have hfg : Integrable (fun x ↦ f x * g x) μ := hf.integrable_mul hg
  let a := ∫ x, f x ^ 2 ∂μ
  let b := ∫ x, f x * g x ∂μ
  let c := ∫ x, g x ^ 2 ∂μ
  change b ^ 2 ≤ a * c
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * a + 2 * t * b + c := fun t ↦ by
    have h0 : 0 ≤ ∫ x, (t ^ 2 * f x ^ 2 + 2 * t * (f x * g x) + g x ^ 2) ∂μ :=
      integral_nonneg fun x ↦ by
        calc 0 ≤ (t * f x + g x) ^ 2 := sq_nonneg _
          _ = t ^ 2 * f x ^ 2 + 2 * t * (f x * g x) + g x ^ 2 := by ring
    have h12 : Integrable (fun x ↦ t ^ 2 * f x ^ 2 + 2 * t * (f x * g x)) μ :=
      (hf2.const_mul (t ^ 2)).add (hfg.const_mul (2 * t))
    rw [integral_add h12 hg2,
      integral_add (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at h0
    exact h0
  have ha_nn : 0 ≤ a := integral_nonneg fun x ↦ sq_nonneg (f x)
  rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
  · by_cases hb0 : b = 0
    · rw [hb0, ← ha0]; simp
    · have h := hquad (-(c + 1) / (2 * b))
      rw [← ha0, mul_zero, zero_add] at h
      have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb0
      have hcancel : 2 * (-(c + 1) / (2 * b)) * b = -(c + 1) := by
        rw [show 2 * (-(c + 1) / (2 * b)) * b = (-(c + 1) / (2 * b)) * (2 * b) by ring,
          div_mul_cancel₀ _ h2b]
      linarith
  · have h := mul_nonneg (hquad (-b / a)) ha_pos.le
    have ha : a ≠ 0 := ha_pos.ne'
    have hid : ((-b / a) ^ 2 * a + 2 * (-b / a) * b + c) * a = a * c - b ^ 2 := by
      rw [div_pow]
      calc ((-b) ^ 2 / a ^ 2 * a + 2 * (-b / a) * b + c) * a
          = (-b) ^ 2 / a ^ 2 * a ^ 2 + 2 * (-b / a * a) * b + c * a := by ring
        _ = (-b) ^ 2 + 2 * (-b) * b + c * a := by
            rw [div_mul_cancel₀ _ (pow_ne_zero 2 ha), div_mul_cancel₀ _ ha]
        _ = a * c - b ^ 2 := by ring
    linarith

variable {X : Type*} [MeasurableSpace X]

/-- Product-form univariate Van Trees (Bayesian Cramér–Rao) inequality for a differentiable scalar
target `ψ : ℝ → ℝ`: under endpoint vanishing `lp a = lp b = 0`, unit normalization
`∫ x, f x θ ∂μ = 1`, zero score expectation `∫ x, f' x θ ∂μ = 0`, and joint integrability on
`X × [a, b]`,
$(\int_a^b \lambda(\theta)\psi'(\theta)\,\mathrm{d}\theta)^2 \le \mathrm{BayesMSE}(T, \psi) \cdot
(I_{\mathrm{Bayes}} + I_{\mathrm{prior}})$. -/
theorem sq_integral_mul_deriv_le_bayesMSE_mul_fisherInfo
    {μ : Measure X} [SigmaFinite μ] {a b : ℝ} (hab : a < b)
    {lp lp' : ℝ → ℝ} (hl_nn : ∀ θ ∈ Icc a b, 0 ≤ lp θ)
    (hla : lp a = 0) (hlb : lp b = 0)
    (hl_deriv : ∀ θ ∈ Icc a b, HasDerivAt lp (lp' θ) θ)
    (hl_zero : ∀ θ ∈ Icc a b, lp θ = 0 → lp' θ = 0)
    {f f' : X → ℝ → ℝ} (hf_nn : ∀ x, ∀ θ ∈ Icc a b, 0 ≤ f x θ)
    (hf_zero : ∀ x, ∀ θ ∈ Icc a b, f x θ = 0 → f' x θ = 0)
    (hf_deriv : ∀ᵐ x ∂μ, ∀ θ ∈ Icc a b, HasDerivAt (f x) (f' x θ) θ)
    (hf_int_one : ∀ θ ∈ Icc a b, ∫ x, f x θ ∂μ = 1)
    (hf'_int_zero : ∀ θ ∈ Icc a b, ∫ x, f' x θ ∂μ = 0)
    (hf_meas : AEStronglyMeasurable (Function.uncurry f) (μ.prod (volume.restrict (Icc a b))))
    (hf'_meas : AEStronglyMeasurable (Function.uncurry f') (μ.prod (volume.restrict (Icc a b))))
    {ψ ψ' : ℝ → ℝ} (hψ_deriv : ∀ θ ∈ Icc a b, HasDerivAt ψ (ψ' θ) θ)
    (hψ'_int : IntervalIntegrable ψ' volume a b)
    {T : X → ℝ} (hT_meas : AEStronglyMeasurable T μ)
    (h_mse_int : Integrable (fun p : X × ℝ ↦ (T p.1 - ψ p.2) ^ 2 * (f p.1 p.2 * lp p.2))
      (μ.prod (volume.restrict (Icc a b))))
    (h_fi_f : Integrable (fun p : X × ℝ ↦ ((f' p.1 p.2) ^ 2 / f p.1 p.2) * lp p.2)
      (μ.prod (volume.restrict (Icc a b))))
    (h_fi_l : IntervalIntegrable (fun θ ↦ (lp' θ) ^ 2 / lp θ) volume a b) :
    (∫ θ in a..b, lp θ * ψ' θ) ^ 2 ≤
      (∫ θ in a..b, lp θ * ∫ x, (T x - ψ θ) ^ 2 * f x θ ∂μ) *
        (bayesFisherInfo μ f f' lp a b + priorFisherInfo lp lp' a b) := by
  let ν : Measure ℝ := volume.restrict (Icc a b)
  let ρ : Measure (X × ℝ) := μ.prod ν
  have hmem_ρ : ∀ᵐ p ∂ρ, p.2 ∈ Icc a b :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
  have hl_cont : ContinuousOn lp (Icc a b) := fun θ hθ ↦
    (hl_deriv θ hθ).continuousAt.continuousWithinAt
  have hψ_cont : ContinuousOn ψ (Icc a b) := fun θ hθ ↦
    (hψ_deriv θ hθ).continuousAt.continuousWithinAt
  have hl_meas : AEStronglyMeasurable lp ν := hl_cont.aestronglyMeasurable measurableSet_Icc
  have hψ_meas : AEStronglyMeasurable ψ ν := hψ_cont.aestronglyMeasurable measurableSet_Icc
  have hl'_meas : AEStronglyMeasurable lp' ν := aestronglyMeasurable_of_hasDerivAt_Icc hl_deriv
  have hl_int_ν : Integrable lp ν := hl_cont.integrableOn_Icc
  have hψ'_int_ν : Integrable ψ' ν :=
    integrable_restrict_Icc_of_intervalIntegrable hab.le hψ'_int
  have hfi_l_ν : Integrable (fun θ ↦ (lp' θ) ^ 2 / lp θ) ν :=
    integrable_restrict_Icc_of_intervalIntegrable hab.le h_fi_l
  have hf_slice_int : ∀ θ ∈ Icc a b, Integrable (fun x ↦ f x θ) μ := fun θ hθ ↦
    integrable_of_integral_eq_one (hf_int_one θ hθ)
  have hf_mul_int : ∀ {g : ℝ → ℝ}, Integrable g ν →
      Integrable (fun p : X × ℝ ↦ f p.1 p.2 * g p.2) ρ := fun {g} hg ↦ by
    have hmeas : AEStronglyMeasurable (fun p : X × ℝ ↦ f p.1 p.2 * g p.2) ρ :=
      hf_meas.mul hg.aestronglyMeasurable.comp_snd
    refine (integrable_prod_iff' hmeas).mpr ⟨(ae_restrict_mem measurableSet_Icc).mono fun θ hθ ↦ ?_,
      hg.norm.congr ?_⟩
    · exact (hf_slice_int θ hθ).mul_const (g θ)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
      simp_rw [norm_mul, Real.norm_of_nonneg (hf_nn _ θ hθ)]
      rw [integral_mul_const, hf_int_one θ hθ, one_mul]
  have hfl_int : Integrable (fun p : X × ℝ ↦ f p.1 p.2 * lp p.2) ρ := hf_mul_int hl_int_ν
  have h_fi_prior_joint : Integrable (fun p : X × ℝ ↦ f p.1 p.2 * ((lp' p.2) ^ 2 / lp p.2)) ρ :=
    hf_mul_int hfi_l_ν
  have hψ'_f_l_int : Integrable (fun p : X × ℝ ↦ ψ' p.2 * (f p.1 p.2 * lp p.2)) ρ := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hl_cont
    refine (hf_mul_int (hψ'_int_ν.norm.mul_const C)).mono'
      (hψ'_int_ν.aestronglyMeasurable.comp_snd.mul (hf_meas.mul hl_meas.comp_snd)) ?_
    filter_upwards [hmem_ρ] with p hp
    have hlp_le : lp p.2 ≤ C := by
      calc lp p.2 ≤ ‖lp p.2‖ := Real.le_norm_self _
        _ ≤ C := hC p.2 hp
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hf_nn p.1 p.2 hp),
      abs_of_nonneg (hl_nn p.2 hp), ← Real.norm_eq_abs (ψ' p.2)]
    calc ‖ψ' p.2‖ * (f p.1 p.2 * lp p.2)
        ≤ ‖ψ' p.2‖ * (f p.1 p.2 * C) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlp_le (hf_nn p.1 p.2 hp)) (norm_nonneg _)
      _ = f p.1 p.2 * (‖ψ' p.2‖ * C) := by ring
  have hf'l_int : Integrable (fun p : X × ℝ ↦ f' p.1 p.2 * lp p.2) ρ := by
    refine ((h_fi_f.add hfl_int).const_mul (1 / 2)).mono'
      (hf'_meas.mul hl_meas.comp_snd) ?_
    filter_upwards [hmem_ρ] with p hp
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs]
    exact abs_mul_le_half_add_sq_div (hf_nn p.1 p.2 hp) (hl_nn p.2 hp) (hf_zero p.1 p.2 hp)
  have hfl'_int : Integrable (fun p : X × ℝ ↦ f p.1 p.2 * lp' p.2) ρ := by
    refine ((h_fi_prior_joint.add hfl_int).const_mul (1 / 2)).mono'
      (hf_meas.mul hl'_meas.comp_snd) ?_
    filter_upwards [hmem_ρ] with p hp
    dsimp only [Pi.add_apply]
    have hbound := abs_mul_le_half_add_sq_div (hl_nn p.2 hp) (hf_nn p.1 p.2 hp) (hl_zero p.2 hp)
    rw [Real.norm_eq_abs]
    linarith [show |f p.1 p.2 * lp' p.2| = |lp' p.2 * f p.1 p.2| by rw [mul_comm]]
  let Z : X × ℝ → ℝ := fun p ↦ f' p.1 p.2 / f p.1 p.2 + lp' p.2 / lp p.2
  let A : X × ℝ → ℝ := fun p ↦ (T p.1 - ψ p.2) * Real.sqrt (f p.1 p.2 * lp p.2)
  let B : X × ℝ → ℝ := fun p ↦ Z p * Real.sqrt (f p.1 p.2 * lp p.2)
  have hsqrt_meas : AEStronglyMeasurable (fun p : X × ℝ ↦ Real.sqrt (f p.1 p.2 * lp p.2)) ρ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable (hf_meas.mul hl_meas.comp_snd)
  have hZ_meas : AEStronglyMeasurable Z ρ :=
    (hf'_meas.div₀ hf_meas).add (hl'_meas.comp_snd.div₀ hl_meas.comp_snd)
  have hA_meas : AEStronglyMeasurable A ρ :=
    (hT_meas.comp_fst.sub hψ_meas.comp_snd).mul hsqrt_meas
  have hB_meas : AEStronglyMeasurable B ρ := hZ_meas.mul hsqrt_meas
  have hA_sq_eq : (fun p ↦ A p ^ 2) =ᵐ[ρ]
      fun p ↦ (T p.1 - ψ p.2) ^ 2 * (f p.1 p.2 * lp p.2) := by
    filter_upwards [hmem_ρ] with p hp
    dsimp only [A]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (hf_nn p.1 p.2 hp) (hl_nn p.2 hp))]
  have h_cross_int : Integrable (fun p : X × ℝ ↦ 2 * lp' p.2 * f' p.1 p.2) ρ := by
    refine (h_fi_f.add h_fi_prior_joint).mono'
      ((hl'_meas.comp_snd.const_mul 2).mul hf'_meas) ?_
    filter_upwards [hmem_ρ] with p hp
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs]
    exact abs_two_mul_cross_le (hf_nn p.1 p.2 hp) (hl_nn p.2 hp)
      (hf_zero p.1 p.2 hp) (hl_zero p.2 hp)
  have h_fi_sum_int : Integrable (fun p : X × ℝ ↦
      ((f' p.1 p.2) ^ 2 / f p.1 p.2) * lp p.2 +
        f p.1 p.2 * ((lp' p.2) ^ 2 / lp p.2)) ρ := h_fi_f.add h_fi_prior_joint
  have hB_sq_eq : (fun p ↦ B p ^ 2) =ᵐ[ρ]
      fun p ↦ (((f' p.1 p.2) ^ 2 / f p.1 p.2) * lp p.2 +
        f p.1 p.2 * ((lp' p.2) ^ 2 / lp p.2)) + 2 * lp' p.2 * f' p.1 p.2 := by
    filter_upwards [hmem_ρ] with p hp
    dsimp only [B, Z]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (hf_nn p.1 p.2 hp) (hl_nn p.2 hp))]
    exact joint_score_sq_identity (hf_zero p.1 p.2 hp) (hl_zero p.2 hp)
  have hA_lp : MemLp A 2 ρ :=
    (memLp_two_iff_integrable_sq hA_meas).mpr (h_mse_int.congr hA_sq_eq.symm)
  have hB_sq_int : Integrable (fun p ↦ B p ^ 2) ρ :=
    (h_fi_sum_int.add h_cross_int).congr hB_sq_eq.symm
  have hB_lp : MemLp B 2 ρ := (memLp_two_iff_integrable_sq hB_meas).mpr hB_sq_int
  have hAB_eq : (fun p ↦ A p * B p) =ᵐ[ρ]
      fun p ↦ (T p.1 - ψ p.2) * (f' p.1 p.2 * lp p.2 + f p.1 p.2 * lp' p.2) := by
    filter_upwards [hmem_ρ] with p hp
    dsimp only [A, B, Z]
    calc (T p.1 - ψ p.2) * Real.sqrt (f p.1 p.2 * lp p.2) *
          ((f' p.1 p.2 / f p.1 p.2 + lp' p.2 / lp p.2) * Real.sqrt (f p.1 p.2 * lp p.2))
        = (T p.1 - ψ p.2) * ((f' p.1 p.2 / f p.1 p.2 + lp' p.2 / lp p.2) *
            Real.sqrt (f p.1 p.2 * lp p.2) ^ 2) := by ring
      _ = (T p.1 - ψ p.2) * (f' p.1 p.2 * lp p.2 + f p.1 p.2 * lp' p.2) := by
          rw [Real.sq_sqrt (mul_nonneg (hf_nn p.1 p.2 hp) (hl_nn p.2 hp)),
            mul_joint_score_eq_deriv (hf_zero p.1 p.2 hp) (hl_zero p.2 hp)]
  have hAB_int : Integrable (fun p : X × ℝ ↦
      (T p.1 - ψ p.2) * (f' p.1 p.2 * lp p.2 + f p.1 p.2 * lp' p.2)) ρ :=
    (hA_lp.integrable_mul hB_lp).congr hAB_eq
  have hLHS : ∫ p, A p * B p ∂ρ = ∫ θ in a..b, lp θ * ψ' θ := by
    rw [integral_congr_ae hAB_eq, integral_prod _ hAB_int]
    have hv'_ae : ∀ᵐ x ∂μ, IntervalIntegrable
        (fun θ ↦ f' x θ * lp θ + f x θ * lp' θ) volume a b := by
      filter_upwards [(hf'l_int.add hfl'_int).prod_right_ae] with x hx
      exact intervalIntegrable_of_integrable_restrict_Icc hab.le hx
    have hslice_eq : ∀ᵐ x ∂μ,
        ∫ θ, (T x - ψ θ) * (f' x θ * lp θ + f x θ * lp' θ) ∂ν =
          ∫ θ, ψ' θ * (f x θ * lp θ) ∂ν := by
      filter_upwards [hf_deriv, hv'_ae] with x hfx_d hv'
      rw [← intervalIntegral_eq_integral_restrict_Icc hab.le,
        ← intervalIntegral_eq_integral_restrict_Icc hab.le]
      exact vanTrees_ibp_slice hab.le hla hlb hl_deriv hfx_d hψ_deriv hψ'_int (T x) hv'
    rw [integral_congr_ae hslice_eq, ← integral_prod _ hψ'_f_l_int,
      integral_prod_symm _ hψ'_f_l_int, intervalIntegral_eq_integral_restrict_Icc hab.le]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    have hrew : (fun x ↦ ψ' θ * (f x θ * lp θ)) = fun x ↦ (lp θ * ψ' θ) * f x θ := by
      ext x; ring
    rw [hrew, integral_const_mul, hf_int_one θ hθ, mul_one]
  have hMSE_eq : ∫ p, A p ^ 2 ∂ρ =
      ∫ θ in a..b, lp θ * ∫ x, (T x - ψ θ) ^ 2 * f x θ ∂μ := by
    rw [integral_congr_ae hA_sq_eq, integral_prod_symm _ h_mse_int,
      intervalIntegral_eq_integral_restrict_Icc hab.le]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ _
    have hrew : (fun x ↦ (T x - ψ θ) ^ 2 * (f x θ * lp θ)) =
        fun x ↦ lp θ * ((T x - ψ θ) ^ 2 * f x θ) := by ext x; ring
    rw [hrew, integral_const_mul]
  have hFI_eq : ∫ p, B p ^ 2 ∂ρ =
      bayesFisherInfo μ f f' lp a b + priorFisherInfo lp lp' a b := by
    rw [integral_congr_ae hB_sq_eq, integral_add h_fi_sum_int h_cross_int,
      integral_add h_fi_f h_fi_prior_joint]
    have h1 : ∫ p, ((f' p.1 p.2) ^ 2 / f p.1 p.2) * lp p.2 ∂ρ =
        bayesFisherInfo μ f f' lp a b := by
      rw [integral_prod_symm _ h_fi_f, bayesFisherInfo_def,
        intervalIntegral_eq_integral_restrict_Icc hab.le]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with θ _
      simp_rw [mul_comm _ (lp θ), integral_const_mul]
    have h2 : ∫ p, f p.1 p.2 * ((lp' p.2) ^ 2 / lp p.2) ∂ρ =
        priorFisherInfo lp lp' a b := by
      rw [integral_prod_symm _ h_fi_prior_joint, priorFisherInfo_def,
        intervalIntegral_eq_integral_restrict_Icc hab.le]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
      rw [integral_mul_const, hf_int_one θ hθ, one_mul]
    have h3 : ∫ p, 2 * lp' p.2 * f' p.1 p.2 ∂ρ = 0 := by
      rw [integral_prod_symm _ h_cross_int]
      have hae0 : (fun θ ↦ ∫ x, 2 * lp' θ * f' x θ ∂μ) =ᵐ[ν] fun _ ↦ (0 : ℝ) := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
        rw [integral_const_mul, hf'_int_zero θ hθ, mul_zero]
      rw [integral_congr_ae hae0, integral_zero]
    rw [h1, h2, h3, add_zero]
  have hCS := sq_integral_mul_le_integral_sq_mul_integral_sq hA_lp hB_lp
  rwa [hLHS, hMSE_eq, hFI_eq] at hCS

/-- Division-form univariate Van Trees inequality for a differentiable scalar target `ψ : ℝ → ℝ`:
when `0 < bayesFisherInfo μ f f' lp a b + priorFisherInfo lp lp' a b`,
$(\int_a^b \lambda(\theta)\psi'(\theta)\,\mathrm{d}\theta)^2 / (I_{\mathrm{Bayes}} +
I_{\mathrm{prior}}) \le \mathrm{BayesMSE}(T, \psi)$. -/
theorem vanTrees_inequality_of_psi
    {μ : Measure X} [SigmaFinite μ] {a b : ℝ} (hab : a < b)
    {lp lp' : ℝ → ℝ} (hl_nn : ∀ θ ∈ Icc a b, 0 ≤ lp θ)
    (hla : lp a = 0) (hlb : lp b = 0)
    (hl_deriv : ∀ θ ∈ Icc a b, HasDerivAt lp (lp' θ) θ)
    (hl_zero : ∀ θ ∈ Icc a b, lp θ = 0 → lp' θ = 0)
    {f f' : X → ℝ → ℝ} (hf_nn : ∀ x, ∀ θ ∈ Icc a b, 0 ≤ f x θ)
    (hf_zero : ∀ x, ∀ θ ∈ Icc a b, f x θ = 0 → f' x θ = 0)
    (hf_deriv : ∀ᵐ x ∂μ, ∀ θ ∈ Icc a b, HasDerivAt (f x) (f' x θ) θ)
    (hf_int_one : ∀ θ ∈ Icc a b, ∫ x, f x θ ∂μ = 1)
    (hf'_int_zero : ∀ θ ∈ Icc a b, ∫ x, f' x θ ∂μ = 0)
    (hf_meas : AEStronglyMeasurable (Function.uncurry f) (μ.prod (volume.restrict (Icc a b))))
    (hf'_meas : AEStronglyMeasurable (Function.uncurry f') (μ.prod (volume.restrict (Icc a b))))
    {ψ ψ' : ℝ → ℝ} (hψ_deriv : ∀ θ ∈ Icc a b, HasDerivAt ψ (ψ' θ) θ)
    (hψ'_int : IntervalIntegrable ψ' volume a b)
    {T : X → ℝ} (hT_meas : AEStronglyMeasurable T μ)
    (h_mse_int : Integrable (fun p : X × ℝ ↦ (T p.1 - ψ p.2) ^ 2 * (f p.1 p.2 * lp p.2))
      (μ.prod (volume.restrict (Icc a b))))
    (h_fi_f : Integrable (fun p : X × ℝ ↦ ((f' p.1 p.2) ^ 2 / f p.1 p.2) * lp p.2)
      (μ.prod (volume.restrict (Icc a b))))
    (h_fi_l : IntervalIntegrable (fun θ ↦ (lp' θ) ^ 2 / lp θ) volume a b)
    (h_pos : 0 < bayesFisherInfo μ f f' lp a b + priorFisherInfo lp lp' a b) :
    (∫ θ in a..b, lp θ * ψ' θ) ^ 2 /
        (bayesFisherInfo μ f f' lp a b + priorFisherInfo lp lp' a b) ≤
      ∫ θ in a..b, lp θ * ∫ x, (T x - ψ θ) ^ 2 * f x θ ∂μ :=
  (div_le_iff₀ h_pos).mpr <| sq_integral_mul_deriv_le_bayesMSE_mul_fisherInfo
    hab hl_nn hla hlb hl_deriv hl_zero hf_nn hf_zero hf_deriv hf_int_one hf'_int_zero
    hf_meas hf'_meas hψ_deriv hψ'_int hT_meas h_mse_int h_fi_f h_fi_l

/-- Univariate Van Trees (Bayesian Cramér–Rao) inequality for estimating `θ` (`ψ = id`) under a
unit-mass prior `∫ θ in a..b, lp θ = 1`:
$1 / (I_{\mathrm{Bayes}} + I_{\mathrm{prior}}) \le \int_a^b \lambda(\theta) \int_{\mathcal{X}}
(T(x) - \theta)^2 f(x, \theta)\,\mathrm{d}\mu(x)\,\mathrm{d}\theta$. -/
theorem vanTrees_inequality
    {μ : Measure X} [SigmaFinite μ] {a b : ℝ} (hab : a < b)
    {lp lp' : ℝ → ℝ} (hl_nn : ∀ θ ∈ Icc a b, 0 ≤ lp θ)
    (hla : lp a = 0) (hlb : lp b = 0)
    (hl_deriv : ∀ θ ∈ Icc a b, HasDerivAt lp (lp' θ) θ)
    (hl_zero : ∀ θ ∈ Icc a b, lp θ = 0 → lp' θ = 0)
    (hl_int_one : ∫ θ in a..b, lp θ = 1)
    {f f' : X → ℝ → ℝ} (hf_nn : ∀ x, ∀ θ ∈ Icc a b, 0 ≤ f x θ)
    (hf_zero : ∀ x, ∀ θ ∈ Icc a b, f x θ = 0 → f' x θ = 0)
    (hf_deriv : ∀ᵐ x ∂μ, ∀ θ ∈ Icc a b, HasDerivAt (f x) (f' x θ) θ)
    (hf_int_one : ∀ θ ∈ Icc a b, ∫ x, f x θ ∂μ = 1)
    (hf'_int_zero : ∀ θ ∈ Icc a b, ∫ x, f' x θ ∂μ = 0)
    (hf_meas : AEStronglyMeasurable (Function.uncurry f) (μ.prod (volume.restrict (Icc a b))))
    (hf'_meas : AEStronglyMeasurable (Function.uncurry f') (μ.prod (volume.restrict (Icc a b))))
    {T : X → ℝ} (hT_meas : AEStronglyMeasurable T μ)
    (h_mse_int : Integrable (fun p : X × ℝ ↦ (T p.1 - p.2) ^ 2 * (f p.1 p.2 * lp p.2))
      (μ.prod (volume.restrict (Icc a b))))
    (h_fi_f : Integrable (fun p : X × ℝ ↦ ((f' p.1 p.2) ^ 2 / f p.1 p.2) * lp p.2)
      (μ.prod (volume.restrict (Icc a b))))
    (h_fi_l : IntervalIntegrable (fun θ ↦ (lp' θ) ^ 2 / lp θ) volume a b) :
    1 / (bayesFisherInfo μ f f' lp a b + priorFisherInfo lp lp' a b) ≤
      ∫ θ in a..b, lp θ * ∫ x, (T x - θ) ^ 2 * f x θ ∂μ := by
  have hprod := sq_integral_mul_deriv_le_bayesMSE_mul_fisherInfo
    hab hl_nn hla hlb hl_deriv hl_zero hf_nn hf_zero hf_deriv hf_int_one hf'_int_zero
    hf_meas hf'_meas (ψ := id) (ψ' := fun _ ↦ 1) (fun θ _ ↦ hasDerivAt_id θ)
    intervalIntegrable_const hT_meas h_mse_int h_fi_f h_fi_l
  simp only [id_eq, mul_one, hl_int_one, one_pow] at hprod
  have hI_nn : 0 ≤ bayesFisherInfo μ f f' lp a b + priorFisherInfo lp lp' a b :=
    add_nonneg (bayesFisherInfo_nonneg hab.le hl_nn hf_nn) (priorFisherInfo_nonneg hab.le hl_nn)
  have hI_pos : 0 < bayesFisherInfo μ f f' lp a b + priorFisherInfo lp lp' a b := by
    rcases eq_or_lt_of_le hI_nn with h0 | hpos
    · rw [← h0, mul_zero] at hprod; linarith
    · exact hpos
  exact (div_le_iff₀ hI_pos).mpr hprod

end VanTrees

section ProductSampleDefs

variable {X : Type*}

/-- Product likelihood density $\prod_{i=1}^n f(x_i, \theta)$ of an `n`-sample `x : Fin n → X`
from a parametric density `f : X → ℝ → ℝ`. -/
def prodDensity (f : X → ℝ → ℝ) (n : ℕ) (x : Fin n → X) (θ : ℝ) : ℝ :=
  ∏ i : Fin n, f (x i) θ

/-- Definitional unfolding of `prodDensity`. -/
lemma prodDensity_def (f : X → ℝ → ℝ) (n : ℕ) (x : Fin n → X) (θ : ℝ) :
    prodDensity f n x θ = ∏ i : Fin n, f (x i) θ := by rfl

/-- Parameter derivative $\sum_{i=1}^n f'(x_i, \theta) \prod_{j \neq i} f(x_j, \theta)$ of the
`n`-sample product density `prodDensity f n`. -/
def prodDensityDeriv (f f' : X → ℝ → ℝ) (n : ℕ) (x : Fin n → X) (θ : ℝ) : ℝ :=
  ∑ i : Fin n, f' (x i) θ * ∏ j ∈ Finset.univ.erase i, f (x j) θ

/-- Definitional unfolding of `prodDensityDeriv`. -/
lemma prodDensityDeriv_def (f f' : X → ℝ → ℝ) (n : ℕ) (x : Fin n → X) (θ : ℝ) :
    prodDensityDeriv f f' n x θ =
      ∑ i : Fin n, f' (x i) θ * ∏ j ∈ Finset.univ.erase i, f (x j) θ := by rfl

/-- Product-rule differentiation of `prodDensity f n x` with respect to `θ`. -/
theorem hasDerivAt_prodDensity {f f' : X → ℝ → ℝ} {n : ℕ} {x : Fin n → X} {θ : ℝ}
    (hf : ∀ i : Fin n, HasDerivAt (f (x i)) (f' (x i) θ) θ) :
    HasDerivAt (prodDensity f n x) (prodDensityDeriv f f' n x θ) θ := by
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun i : Fin n ↦ f (x i)) (f' := fun i : Fin n ↦ f' (x i) θ) (x := θ)
    (fun i _ ↦ hf i)
  have hfun : (fun t ↦ ∏ i : Fin n, f (x i) t) = prodDensity f n x := by
    ext t; exact (prodDensity_def f n x t).symm
  have hval : (∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, f (x j) θ) • f' (x i) θ) =
      prodDensityDeriv f f' n x θ := by
    rw [prodDensityDeriv_def]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul, mul_comm]
  rwa [hfun, hval] at h

private lemma prodDensity_eq_zero_imp_deriv_eq_zero {f f' : X → ℝ → ℝ} {n : ℕ}
    {x : Fin n → X} {θ : ℝ} (hf_zero : ∀ y, f y θ = 0 → f' y θ = 0)
    (h0 : prodDensity f n x θ = 0) : prodDensityDeriv f f' n x θ = 0 := by
  rw [prodDensity_def, Finset.prod_eq_zero_iff] at h0
  obtain ⟨k, _, hfk⟩ := h0
  rw [prodDensityDeriv_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hik : i = k
  · subst hik; simp [hf_zero (x i) hfk]
  · have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩
    rw [Finset.prod_eq_zero hk_mem hfk, mul_zero]

private lemma sq_prodDensityDeriv_div_expansion {f f' : X → ℝ → ℝ} {n : ℕ}
    {x : Fin n → X} {θ : ℝ} (hf_zero : ∀ y, f y θ = 0 → f' y θ = 0) :
    (prodDensityDeriv f f' n x θ) ^ 2 / prodDensity f n x θ =
      (∑ i : Fin n, ((f' (x i) θ) ^ 2 / f (x i) θ) *
        ∏ k ∈ Finset.univ.erase i, f (x k) θ) +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        f' (x i) θ * f' (x j) θ *
          ∏ k ∈ (Finset.univ.erase i).erase j, f (x k) θ := by
  by_cases hprod0 : prodDensity f n x θ = 0
  · rw [prodDensity_eq_zero_imp_deriv_eq_zero hf_zero hprod0, hprod0, zero_pow two_ne_zero,
      zero_div]
    rw [prodDensity_def, Finset.prod_eq_zero_iff] at hprod0
    obtain ⟨m, _, hfm⟩ := hprod0
    have hsum1 : (∑ i : Fin n, ((f' (x i) θ) ^ 2 / f (x i) θ) *
        ∏ k ∈ Finset.univ.erase i, f (x k) θ) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        by_cases him : i = m
        · subst him; simp [hfm]
        · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm him, Finset.mem_univ m⟩) hfm,
            mul_zero]
    have hsum2 : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        f' (x i) θ * f' (x j) θ *
          ∏ k ∈ (Finset.univ.erase i).erase j, f (x k) θ) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        by_cases him : i = m
        · subst him; rw [hf_zero (x i) hfm, zero_mul, zero_mul]
        · by_cases hjm : j = m
          · subst hjm; rw [hf_zero (x j) hfm, mul_zero, zero_mul]
          · have hm_mem : m ∈ (Finset.univ.erase i).erase j :=
              Finset.mem_erase.mpr ⟨Ne.symm hjm,
                Finset.mem_erase.mpr ⟨Ne.symm him, Finset.mem_univ m⟩⟩
            rw [Finset.prod_eq_zero hm_mem hfm, mul_zero]
    rw [hsum1, hsum2, add_zero]
  · have hfac_ne : ∀ k : Fin n, f (x k) θ ≠ 0 := fun k hk0 ↦
      hprod0 (by rw [prodDensity_def]; exact Finset.prod_eq_zero (Finset.mem_univ k) hk0)
    have hscore_sum : prodDensityDeriv f f' n x θ / prodDensity f n x θ =
        ∑ i : Fin n, f' (x i) θ / f (x i) θ := by
      rw [prodDensityDeriv_def, prodDensity_def, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ f (x j) θ) (Finset.mem_univ i)]
      have hrest : ∏ j ∈ Finset.univ.erase i, f (x j) θ ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ hfac_ne j
      field_simp [hfac_ne i, hrest]
    calc (prodDensityDeriv f f' n x θ) ^ 2 / prodDensity f n x θ
        = (prodDensityDeriv f f' n x θ / prodDensity f n x θ) ^ 2 * prodDensity f n x θ := by
            field_simp [hprod0]
      _ = (∑ i : Fin n, ∑ j : Fin n, (f' (x i) θ / f (x i) θ) * (f' (x j) θ / f (x j) θ)) *
            prodDensity f n x θ := by rw [hscore_sum, sq, Finset.sum_mul_sum]
      _ = ∑ i : Fin n, ∑ j : Fin n,
            (f' (x i) θ / f (x i) θ) * (f' (x j) θ / f (x j) θ) * prodDensity f n x θ := by
            simp_rw [Finset.sum_mul]
      _ = _ := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
            congr 1
            · rw [prodDensity_def,
                ← Finset.mul_prod_erase Finset.univ (fun k ↦ f (x k) θ) (Finset.mem_univ i)]
              field_simp [hfac_ne i]
            · refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [prodDensity_def,
                ← Finset.mul_prod_erase Finset.univ (fun k ↦ f (x k) θ) (Finset.mem_univ i),
                ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ f (x k) θ) hj]
              field_simp [hfac_ne i, hfac_ne j]

end ProductSampleDefs

section ProductSampleIntegrals

variable {X : Type*} [MeasurableSpace X]

/-- Unit normalization of `prodDensity f n · θ` under the product measure `Measure.pi (fun _ ↦ μ)`
whenever `∫ y, f y θ ∂μ = 1`. -/
theorem integral_prodDensity_eq_one {μ : Measure X} [SigmaFinite μ] {f : X → ℝ → ℝ}
    (n : ℕ) {θ : ℝ} (hf : ∫ y, f y θ ∂μ = 1) :
    ∫ x, prodDensity f n x θ ∂(Measure.pi fun _ : Fin n ↦ μ) = 1 := by
  simp_rw [prodDensity_def]
  rw [integral_fintype_prod_eq_pow (fun y ↦ f y θ), hf, one_pow]

/-- Zero expectation of `prodDensityDeriv f f' n · θ` under `Measure.pi (fun _ ↦ μ)` when each
factor `f · θ` and `f' · θ` is integrable and `∫ y, f' y θ ∂μ = 0`. -/
theorem integral_prodDensityDeriv_eq_zero {μ : Measure X} [SigmaFinite μ] {f f' : X → ℝ → ℝ}
    (n : ℕ) {θ : ℝ} (hf_int : Integrable (fun y ↦ f y θ) μ)
    (hf'_int : Integrable (fun y ↦ f' y θ) μ) (hf'_zero : ∫ y, f' y θ ∂μ = 0) :
    ∫ x, prodDensityDeriv f f' n x θ ∂(Measure.pi fun _ : Fin n ↦ μ) = 0 := by
  let g : Fin n → Fin n → X → ℝ := fun i j y ↦ if j = i then f' y θ else f y θ
  have hterm_eq : ∀ (i : Fin n) (x : Fin n → X),
      f' (x i) θ * ∏ j ∈ Finset.univ.erase i, f (x j) θ = ∏ j : Fin n, g i j (x j) := by
    intro i x
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ g i j (x j)) (Finset.mem_univ i)]
    congr 1
    · simp [g]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [g, Finset.ne_of_mem_erase hj]
  have hterm_int : ∀ i : Fin n,
      Integrable (fun x : Fin n → X ↦ f' (x i) θ * ∏ j ∈ Finset.univ.erase i, f (x j) θ)
        (Measure.pi fun _ : Fin n ↦ μ) := fun i ↦ by
    simp_rw [hterm_eq i]
    refine Integrable.fintype_prod fun j ↦ ?_
    dsimp only [g]; split_ifs <;> [exact hf'_int; exact hf_int]
  simp_rw [prodDensityDeriv_def]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp_rw [hterm_eq i, integral_fintype_prod_eq_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, hf'_zero])

/-- Additivity of parametric Fisher information across an `n`-fold product sample:
$\int_{\mathcal{X}^n} \frac{((\prod f)'(x, \theta))^2}{\prod f(x, \theta)}\,
\mathrm{d}\mu^{\otimes n} = n \int_{\mathcal{X}} \frac{(f'(y, \theta))^2}{f(y, \theta)}\,
\mathrm{d}\mu(y)$. -/
theorem integral_sq_prodDensityDeriv_div_eq_mul {μ : Measure X} [SigmaFinite μ]
    {f f' : X → ℝ → ℝ} (n : ℕ) {θ : ℝ}
    (hf_nn : ∀ y, 0 ≤ f y θ) (hf_zero : ∀ y, f y θ = 0 → f' y θ = 0)
    (hf_int_one : ∫ y, f y θ ∂μ = 1) (hf'_int_zero : ∫ y, f' y θ ∂μ = 0)
    (hf'_meas : AEStronglyMeasurable (fun y ↦ f' y θ) μ)
    (hfi_int : Integrable (fun y ↦ (f' y θ) ^ 2 / f y θ) μ) :
    ∫ x, (prodDensityDeriv f f' n x θ) ^ 2 / prodDensity f n x θ
      ∂(Measure.pi fun _ : Fin n ↦ μ) = (n : ℝ) * ∫ y, (f' y θ) ^ 2 / f y θ ∂μ := by
  let μn := Measure.pi fun _ : Fin n ↦ μ
  have hf_int : Integrable (fun y ↦ f y θ) μ := integrable_of_integral_eq_one hf_int_one
  have hf'_int : Integrable (fun y ↦ f' y θ) μ :=
    ((hfi_int.add hf_int).const_mul (1 / 2)).mono' hf'_meas <| Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs]; exact abs_deriv_le_half_add_sq_div (hf_nn y) (hf_zero y)
  let gDiag : Fin n → Fin n → X → ℝ := fun i k y ↦
    if k = i then (f' y θ) ^ 2 / f y θ else f y θ
  let gOff : Fin n → Fin n → Fin n → X → ℝ := fun i j k y ↦
    if k = i then f' y θ else if k = j then f' y θ else f y θ
  have hDiag_eq : ∀ (i : Fin n) (x : Fin n → X),
      ((f' (x i) θ) ^ 2 / f (x i) θ) * ∏ k ∈ Finset.univ.erase i, f (x k) θ =
        ∏ k : Fin n, gDiag i k (x k) := fun i x ↦ by
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ gDiag i k (x k)) (Finset.mem_univ i)]
    exact congrArg₂ _ (by simp [gDiag])
      (Finset.prod_congr rfl fun k hk ↦ by simp [gDiag, Finset.ne_of_mem_erase hk])
  have hOff_eq : ∀ (i : Fin n) {j : Fin n} (_ : j ∈ Finset.univ.erase i) (x : Fin n → X),
      f' (x i) θ * f' (x j) θ * ∏ k ∈ (Finset.univ.erase i).erase j, f (x k) θ =
        ∏ k : Fin n, gOff i j k (x k) := fun i {j} hj x ↦ by
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ gOff i j k (x k)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ gOff i j k (x k)) hj, ← mul_assoc]
    refine congrArg₂ _ (congrArg₂ _ (by simp [gOff]) (by simp [gOff, Finset.ne_of_mem_erase hj]))
      (Finset.prod_congr rfl fun k hk ↦ ?_)
    simp [gOff, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk), Finset.ne_of_mem_erase hk]
  have hDiag_int : ∀ i : Fin n, Integrable (fun x : Fin n → X ↦
      ((f' (x i) θ) ^ 2 / f (x i) θ) * ∏ k ∈ Finset.univ.erase i, f (x k) θ) μn := fun i ↦ by
    simp_rw [hDiag_eq i]
    refine Integrable.fintype_prod fun k ↦ ?_
    dsimp only [gDiag]; split_ifs <;> [exact hfi_int; exact hf_int]
  have hOff_int : ∀ (i : Fin n) {j : Fin n}, j ∈ Finset.univ.erase i →
      Integrable (fun x : Fin n → X ↦
        f' (x i) θ * f' (x j) θ * ∏ k ∈ (Finset.univ.erase i).erase j, f (x k) θ) μn :=
    fun i {j} hj ↦ by
      simp_rw [hOff_eq i hj]
      refine Integrable.fintype_prod fun k ↦ ?_
      dsimp only [gOff]; split_ifs <;> [exact hf'_int; exact hf'_int; exact hf_int]
  have hSumDiag_int : Integrable (fun x : Fin n → X ↦
      ∑ i : Fin n, ((f' (x i) θ) ^ 2 / f (x i) θ) *
        ∏ k ∈ Finset.univ.erase i, f (x k) θ) μn :=
    integrable_finsetSum Finset.univ fun i _ ↦ hDiag_int i
  have hSumOff_int : Integrable (fun x : Fin n → X ↦
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        f' (x i) θ * f' (x j) θ *
          ∏ k ∈ (Finset.univ.erase i).erase j, f (x k) θ) μn :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum (Finset.univ.erase i) fun j hj ↦ hOff_int i hj
  simp_rw [sq_prodDensityDeriv_div_expansion hf_zero]
  rw [integral_add hSumDiag_int hSumOff_int,
    integral_finsetSum Finset.univ fun i _ ↦ hDiag_int i,
    integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum (Finset.univ.erase i) fun j hj ↦ hOff_int i hj]
  have hDiag_eval : ∀ i : Fin n,
      ∫ x, ((f' (x i) θ) ^ 2 / f (x i) θ) *
        ∏ k ∈ Finset.univ.erase i, f (x k) θ ∂μn = ∫ y, (f' y θ) ^ 2 / f y θ ∂μ := by
    intro i
    simp_rw [hDiag_eq i]
    rw [integral_fintype_prod_eq_prod,
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ ∫ y, gDiag i k y ∂μ) (Finset.mem_univ i)]
    have hrest : ∏ k ∈ Finset.univ.erase i, ∫ y, gDiag i k y ∂μ = 1 :=
      Finset.prod_eq_one fun k hk ↦ by simp [gDiag, Finset.ne_of_mem_erase hk, hf_int_one]
    rw [hrest, mul_one]
    simp [gDiag]
  have hOff_eval : (∑ i : Fin n, ∫ x, ∑ j ∈ Finset.univ.erase i,
      f' (x i) θ * f' (x j) θ *
        ∏ k ∈ (Finset.univ.erase i).erase j, f (x k) θ ∂μn) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum (Finset.univ.erase i) fun j hj ↦ hOff_int i hj]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp_rw [hOff_eq i hj]
    rw [integral_fintype_prod_eq_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [gOff, hf'_int_zero]
  simp_rw [hDiag_eval]
  rw [hOff_eval, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Tensorization of Bayes Fisher information across `n` independent identically distributed
observations: `bayesFisherInfo (Measure.pi fun _ : Fin n ↦ μ) (prodDensity f n)
(prodDensityDeriv f f' n) lp a b = n * bayesFisherInfo μ f f' lp a b`. -/
theorem bayesFisherInfo_prodDensity_eq_mul {μ : Measure X} [SigmaFinite μ]
    {f f' : X → ℝ → ℝ} (n : ℕ) {lp : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_nn : ∀ y, ∀ θ ∈ Icc a b, 0 ≤ f y θ)
    (hf_zero : ∀ y, ∀ θ ∈ Icc a b, f y θ = 0 → f' y θ = 0)
    (hf_int_one : ∀ θ ∈ Icc a b, ∫ y, f y θ ∂μ = 1)
    (hf'_int_zero : ∀ θ ∈ Icc a b, ∫ y, f' y θ ∂μ = 0)
    (hf'_meas : ∀ θ ∈ Icc a b, AEStronglyMeasurable (fun y ↦ f' y θ) μ)
    (hfi_int : ∀ θ ∈ Icc a b, Integrable (fun y ↦ (f' y θ) ^ 2 / f y θ) μ) :
    bayesFisherInfo (Measure.pi fun _ : Fin n ↦ μ)
        (prodDensity f n) (prodDensityDeriv f f' n) lp a b =
      (n : ℝ) * bayesFisherInfo μ f f' lp a b := by
  rw [bayesFisherInfo_def, bayesFisherInfo_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  have hθ' : θ ∈ Icc a b := uIcc_of_le hab ▸ hθ
  rw [integral_sq_prodDensityDeriv_div_eq_mul n (hf_nn · θ hθ') (hf_zero · θ hθ')
    (hf_int_one θ hθ') (hf'_int_zero θ hθ') (hf'_meas θ hθ') (hfi_int θ hθ')]
  ring

end ProductSampleIntegrals

section CosineSqPrior

/-- Raised-cosine-squared prior density
$\lambda_r(\theta) = \frac{1}{r}\cos^2\!\left(\frac{\pi\theta}{2r}\right)$ supported on $[-r, r]$.
-/
noncomputable def cosineSqPrior (r θ : ℝ) : ℝ :=
  (1 / r) * Real.cos (Real.pi * θ / (2 * r)) ^ 2

/-- Definitional unfolding of `cosineSqPrior`. -/
lemma cosineSqPrior_def (r θ : ℝ) :
    cosineSqPrior r θ = (1 / r) * Real.cos (Real.pi * θ / (2 * r)) ^ 2 := by rfl

/-- Parameter derivative
$\lambda_r'(\theta) = -\frac{\pi}{r^2}\cos\!\left(\frac{\pi\theta}{2r}\right)
\sin\!\left(\frac{\pi\theta}{2r}\right)$ of `cosineSqPrior r`. -/
noncomputable def cosineSqPriorDeriv (r θ : ℝ) : ℝ :=
  -(Real.pi / r ^ 2) * Real.cos (Real.pi * θ / (2 * r)) * Real.sin (Real.pi * θ / (2 * r))

/-- Definitional unfolding of `cosineSqPriorDeriv`. -/
lemma cosineSqPriorDeriv_def (r θ : ℝ) :
    cosineSqPriorDeriv r θ =
      -(Real.pi / r ^ 2) * Real.cos (Real.pi * θ / (2 * r)) *
        Real.sin (Real.pi * θ / (2 * r)) := by rfl

/-- Nonnegativity of `cosineSqPrior r θ` when `0 < r`. -/
theorem cosineSqPrior_nonneg {r : ℝ} (hr : 0 < r) (θ : ℝ) : 0 ≤ cosineSqPrior r θ := by
  rw [cosineSqPrior_def]
  exact mul_nonneg (one_div_nonneg.mpr hr.le) (sq_nonneg _)

/-- Left-endpoint vanishing `cosineSqPrior r (-r) = 0` when `0 < r`. -/
@[simp] theorem cosineSqPrior_neg_self {r : ℝ} (hr : 0 < r) : cosineSqPrior r (-r) = 0 := by
  rw [cosineSqPrior_def, show Real.pi * -r / (2 * r) = -(Real.pi / 2) by field_simp [hr.ne'],
    Real.cos_neg, Real.cos_pi_div_two, zero_pow two_ne_zero, mul_zero]

/-- Right-endpoint vanishing `cosineSqPrior r r = 0` when `0 < r`. -/
@[simp] theorem cosineSqPrior_self {r : ℝ} (hr : 0 < r) : cosineSqPrior r r = 0 := by
  rw [cosineSqPrior_def, show Real.pi * r / (2 * r) = Real.pi / 2 by field_simp [hr.ne'],
    Real.cos_pi_div_two, zero_pow two_ne_zero, mul_zero]

private lemma hasDerivAt_linear_scale (c θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c * t) c θ := by
  have h := (hasDerivAt_id θ).const_mul c
  rw [mul_one] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_pi_mul_div (d θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.pi * t / d) (Real.pi / d) θ :=
  (hasDerivAt_linear_scale (Real.pi / d) θ).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by ring)

/-- Derivative of `cosineSqPrior r` at every `θ : ℝ` when `0 < r`. -/
theorem hasDerivAt_cosineSqPrior {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    HasDerivAt (cosineSqPrior r) (cosineSqPriorDeriv r θ) θ := by
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.pi * t / (2 * r)))
      (-Real.sin (Real.pi * θ / (2 * r)) * (Real.pi / (2 * r))) θ :=
    ((Real.hasDerivAt_cos (Real.pi * θ / (2 * r))).comp θ
      (hasDerivAt_pi_mul_div (2 * r) θ)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hsq : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.pi * t / (2 * r)) ^ 2)
      (2 * Real.cos (Real.pi * θ / (2 * r)) *
        (-Real.sin (Real.pi * θ / (2 * r)) * (Real.pi / (2 * r)))) θ := by
    refine (hcos.mul hcos).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by dsimp only [Pi.mul_apply]; rw [sq]) |>.congr_deriv ?_
    ring
  refine (hsq.const_mul (1 / r)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (cosineSqPrior_def r t).symm) |>.congr_deriv ?_
  rw [cosineSqPriorDeriv_def]
  field_simp [hr.ne']

/-- Zero-implication `cosineSqPrior r θ = 0 → cosineSqPriorDeriv r θ = 0` when `0 < r`. -/
theorem cosineSqPriorDeriv_eq_zero_of_eq_zero {r : ℝ} (hr : 0 < r) {θ : ℝ}
    (h0 : cosineSqPrior r θ = 0) : cosineSqPriorDeriv r θ = 0 := by
  rw [cosineSqPrior_def, mul_eq_zero] at h0
  have hcos0 : Real.cos (Real.pi * θ / (2 * r)) = 0 :=
    sq_eq_zero_iff.mp (h0.resolve_left (one_div_ne_zero hr.ne'))
  rw [cosineSqPriorDeriv_def, hcos0, mul_zero, zero_mul]

private lemma hasDerivAt_sin_pi_mul_div (r θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t / r) / (2 * Real.pi))
      ((Real.cos (Real.pi * θ / r) * (Real.pi / r)) / (2 * Real.pi)) θ :=
  ((((Real.hasDerivAt_sin (Real.pi * θ / r)).comp θ
    (hasDerivAt_pi_mul_div r θ)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).div_const (2 * Real.pi)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

/-- Unit normalization `∫ θ in (-r)..r, cosineSqPrior r θ = 1` on `[-r, r]` for `0 < r`. -/
theorem integral_cosineSqPrior_eq_one {r : ℝ} (hr : 0 < r) :
    ∫ θ in (-r)..r, cosineSqPrior r θ = 1 := by
  let F : ℝ → ℝ := fun θ ↦ (1 / (2 * r)) * θ + Real.sin (Real.pi * θ / r) / (2 * Real.pi)
  have hF_deriv : ∀ θ ∈ uIcc (-r) r, HasDerivAt F (cosineSqPrior r θ) θ := fun θ _ ↦ by
    refine (((hasDerivAt_linear_scale (1 / (2 * r)) θ).add
      (hasDerivAt_sin_pi_mul_div r θ)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    have hdouble : Real.pi * θ / r = 2 * (Real.pi * θ / (2 * r)) := by field_simp [hr.ne']
    rw [cosineSqPrior_def, hdouble, Real.cos_two_mul]
    field_simp [hr.ne', Real.pi_ne_zero]; ring
  have hcont : Continuous (cosineSqPrior r) :=
    continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_cosineSqPrior hr θ).continuousAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hcont.intervalIntegrable (-r) r)]
  dsimp only [F]
  rw [show Real.pi * r / r = Real.pi by field_simp [hr.ne'],
    show Real.pi * -r / r = -Real.pi by field_simp [hr.ne'],
    Real.sin_pi, Real.sin_neg, Real.sin_pi, neg_zero, zero_div, add_zero, add_zero]
  field_simp [hr.ne']; ring

/-- Exact prior Fisher information `priorFisherInfo (cosineSqPrior r) (cosineSqPriorDeriv r) (-r) r
= π^2 / r^2` for `0 < r`. -/
theorem priorFisherInfo_cosineSqPrior {r : ℝ} (hr : 0 < r) :
    priorFisherInfo (cosineSqPrior r) (cosineSqPriorDeriv r) (-r) r =
      Real.pi ^ 2 / r ^ 2 := by
  let g : ℝ → ℝ := fun θ ↦ (Real.pi ^ 2 / r ^ 3) * Real.sin (Real.pi * θ / (2 * r)) ^ 2
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hae_eq : ∀ θ ∈ Ioo (-r) r,
      (cosineSqPriorDeriv r θ) ^ 2 / cosineSqPrior r θ = g θ := by
    intro θ hθ
    have harg : Real.pi * θ / (2 * r) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      have h2r : 0 < 2 * r := by positivity
      exact ⟨by rw [show -(Real.pi / 2) = Real.pi * (-r) / (2 * r) by field_simp [hr.ne']]
                exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hθ.1 Real.pi_pos) h2r,
             by rw [show Real.pi / 2 = Real.pi * r / (2 * r) by field_simp [hr.ne']]
                exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hθ.2 Real.pi_pos) h2r⟩
    have hcos_ne : Real.cos (Real.pi * θ / (2 * r)) ≠ 0 := (Real.cos_pos_of_mem_Ioo harg).ne'
    dsimp only [g]; rw [cosineSqPrior_def, cosineSqPriorDeriv_def]
    set c := Real.cos (Real.pi * θ / (2 * r))
    set s := Real.sin (Real.pi * θ / (2 * r))
    field_simp [hr.ne', hcos_ne]
  rw [priorFisherInfo_def, intervalIntegral.integral_of_le (by linarith : -r ≤ r),
    ← restrict_Ioo_eq_restrict_Ioc,
    setIntegral_congr_fun measurableSet_Ioo (fun θ hθ ↦ hae_eq θ hθ),
    restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
  let G : ℝ → ℝ := fun θ ↦
    (Real.pi ^ 2 / r ^ 2) * ((1 / (2 * r)) * θ - Real.sin (Real.pi * θ / r) / (2 * Real.pi))
  have hG_deriv : ∀ θ ∈ uIcc (-r) r, HasDerivAt G (g θ) θ := fun θ _ ↦ by
    refine ((((hasDerivAt_linear_scale (1 / (2 * r)) θ).sub
      (hasDerivAt_sin_pi_mul_div r θ)).const_mul (Real.pi ^ 2 / r ^ 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    have hdouble : Real.pi * θ / r = 2 * (Real.pi * θ / (2 * r)) := by field_simp [hr.ne']
    have hsin2 : Real.cos (2 * (Real.pi * θ / (2 * r))) =
        1 - 2 * Real.sin (Real.pi * θ / (2 * r)) ^ 2 := by
      linarith [Real.cos_two_mul' (Real.pi * θ / (2 * r)),
        Real.sin_sq_add_cos_sq (Real.pi * θ / (2 * r))]
    dsimp only [g]; rw [hdouble, hsin2]; field_simp [hr.ne', Real.pi_ne_zero]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hg_cont.intervalIntegrable (-r) r)]
  dsimp only [G]
  rw [show Real.pi * r / r = Real.pi by field_simp [hr.ne'],
    show Real.pi * -r / r = -Real.pi by field_simp [hr.ne'],
    Real.sin_pi, Real.sin_neg, Real.sin_pi, neg_zero, zero_div, sub_zero, sub_zero]
  field_simp [hr.ne']; ring

end CosineSqPrior

section Witnesses

/-- Concrete non-vacuity witness instantiating `vanTrees_inequality` on `[0, 1]` with uninformative
likelihood `f(x | θ) = 1` and prior `cosineSqPrior 1` on `[-1, 1]`: for every square-integrable
estimator `T : ℝ → ℝ` on `[0, 1]`, the Bayes mean squared error is at least `1 / π^2`. -/
theorem one_div_pi_sq_le_bayesMSE_cosineSqPrior
    {T : ℝ → ℝ} (hT : MemLp T 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    1 / Real.pi ^ 2 ≤
      ∫ θ in (-1 : ℝ)..1, cosineSqPrior 1 θ *
        ∫ x, (T x - θ) ^ 2 ∂(volume.restrict (Icc (0 : ℝ) 1)) := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let ν : Measure ℝ := volume.restrict (Icc (-1 : ℝ) 1)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hμ_one : ∫ _x : ℝ, (1 : ℝ) ∂μ = 1 := by simp [μ, Measure.real]
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have hl_cont : Continuous (cosineSqPrior 1) :=
    continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_cosineSqPrior h1 θ).continuousAt
  have hdom : Integrable (fun p : ℝ × ℝ ↦
      2 * T p.1 ^ 2 * cosineSqPrior 1 p.2 + 2 * (p.2 ^ 2 * cosineSqPrior 1 p.2)) (μ.prod ν) :=
    ((hT.integrable_sq.const_mul 2).mul_prod hl_cont.integrableOn_Icc).add
      ((integrable_const (2 : ℝ)).mul_prod (((continuous_pow 2).mul hl_cont).integrableOn_Icc))
  have h_mse : Integrable (fun p : ℝ × ℝ ↦
      (T p.1 - p.2) ^ 2 * ((1 : ℝ) * cosineSqPrior 1 p.2)) (μ.prod ν) := by
    refine hdom.mono' (((hT.aestronglyMeasurable.comp_fst.sub
      measurable_snd.aestronglyMeasurable).pow 2).mul
      (aestronglyMeasurable_const.mul hl_cont.aestronglyMeasurable.comp_snd)) ?_
    filter_upwards with p
    have hnn : 0 ≤ cosineSqPrior 1 p.2 := cosineSqPrior_nonneg h1 p.2
    rw [Real.norm_eq_abs, one_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) hnn)]
    nlinarith [sq_nonneg (T p.1 + p.2), hnn]
  have h_fi_l : IntervalIntegrable
      (fun θ ↦ (cosineSqPriorDeriv 1 θ) ^ 2 / cosineSqPrior 1 θ) volume (-1) 1 := by
    refine intervalIntegral.intervalIntegrable_of_integral_ne_zero ?_
    rw [← priorFisherInfo_def, priorFisherInfo_cosineSqPrior h1, one_pow, div_one]
    exact pow_ne_zero 2 Real.pi_ne_zero
  have hvt := vanTrees_inequality (μ := μ) (a := -1) (b := 1) (by norm_num : (-1 : ℝ) < 1)
    (lp := cosineSqPrior 1) (lp' := cosineSqPriorDeriv 1)
    (fun θ _ ↦ cosineSqPrior_nonneg h1 θ) (cosineSqPrior_neg_self h1) (cosineSqPrior_self h1)
    (fun θ _ ↦ hasDerivAt_cosineSqPrior h1 θ)
    (fun θ _ ↦ cosineSqPriorDeriv_eq_zero_of_eq_zero h1) (integral_cosineSqPrior_eq_one h1)
    (f := fun _ _ ↦ 1) (f' := fun _ _ ↦ 0) (fun _ _ _ ↦ zero_le_one) (fun _ _ _ _ ↦ rfl)
    (ae_of_all μ fun _ θ _ ↦ hasDerivAt_const θ (1 : ℝ)) (fun _ _ ↦ hμ_one)
    (fun _ _ ↦ integral_zero ℝ ℝ) aestronglyMeasurable_const aestronglyMeasurable_const
    hT.aestronglyMeasurable h_mse
    (by simp only [zero_pow two_ne_zero, zero_div, zero_mul]; exact integrable_zero _ _ _) h_fi_l
  have hbfi : bayesFisherInfo μ (fun _ _ ↦ 1) (fun _ _ ↦ 0) (cosineSqPrior 1) (-1) 1 = 0 := by
    rw [bayesFisherInfo_def]; simp
  rw [hbfi, zero_add, priorFisherInfo_cosineSqPrior h1, one_pow, div_one] at hvt
  simpa only [mul_one] using hvt

/-- Endpoint-sharpness witness showing that the boundary vanishing hypothesis `lp a = lp b = 0` in
`sq_integral_mul_deriv_le_bayesMSE_mul_fisherInfo` and `vanTrees_inequality` cannot be omitted: for
the uniform prior `lp = 1` on `[0, 1]` and constant likelihood `f(x | θ) = 1` on `[0, 1]`, all
other hypotheses hold, yet `bayesFisherInfo + priorFisherInfo = 0` while `(∫_0^1 lp θ * 1 dθ)^2 =
1`, violating the product-form Van Trees inequality `1 ≤ MSE * 0`. -/
theorem exists_vanTrees_counterexample_without_boundary_zero :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (lp lp' : ℝ → ℝ) (f f' : ℝ → ℝ → ℝ)
      (T : ℝ → ℝ),
      (∀ θ ∈ Icc (0 : ℝ) 1, 0 ≤ lp θ) ∧ (∀ θ ∈ Icc (0 : ℝ) 1, HasDerivAt lp (lp' θ) θ) ∧
      (∀ θ ∈ Icc (0 : ℝ) 1, lp θ = 0 → lp' θ = 0) ∧ (∫ θ in (0 : ℝ)..1, lp θ = 1) ∧
      (∀ x, ∀ θ ∈ Icc (0 : ℝ) 1, 0 ≤ f x θ) ∧
      (∀ᵐ x ∂μ, ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivAt (f x) (f' x θ) θ) ∧
      (∀ θ ∈ Icc (0 : ℝ) 1, ∫ x, f x θ ∂μ = 1) ∧ (∀ θ ∈ Icc (0 : ℝ) 1, ∫ x, f' x θ ∂μ = 0) ∧
      bayesFisherInfo μ f f' lp 0 1 + priorFisherInfo lp lp' 0 1 = 0 ∧
      ¬ ((∫ θ in (0 : ℝ)..1, lp θ * 1) ^ 2 ≤
          (∫ θ in (0 : ℝ)..1, lp θ * ∫ x, (T x - θ) ^ 2 * f x θ ∂μ) *
            (bayesFisherInfo μ f f' lp 0 1 + priorFisherInfo lp lp' 0 1)) := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hμ_prob : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have hμ_one : ∫ _x : ℝ, (1 : ℝ) ∂μ = 1 := by simp [μ, Measure.real]
  have hbfi : bayesFisherInfo μ (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ ↦ 1) 0 1 = 0 := by
    rw [bayesFisherInfo_def]; simp
  have hpfi : priorFisherInfo (fun _ ↦ 1) (fun _ ↦ 0) 0 1 = 0 := by rw [priorFisherInfo_def]; simp
  refine ⟨μ, hμ_prob, fun _ ↦ 1, fun _ ↦ 0, fun _ _ ↦ 1, fun _ _ ↦ 0, fun _ ↦ 1 / 2,
    fun _ _ ↦ zero_le_one, fun θ _ ↦ hasDerivAt_const θ (1 : ℝ), fun _ _ _ ↦ rfl, by simp,
    fun _ _ _ ↦ zero_le_one, ae_of_all μ fun _ θ _ ↦ hasDerivAt_const θ (1 : ℝ),
    fun _ _ ↦ hμ_one, fun _ _ ↦ integral_zero ℝ ℝ, by rw [hbfi, hpfi, add_zero], ?_⟩
  rw [hbfi, hpfi, add_zero, mul_zero]; simp

end Witnesses

end InformationTheory
