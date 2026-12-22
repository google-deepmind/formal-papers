module

public import PaperLib.Probability.Distributions.GammaConvolution
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.GeneralizedGamma.Basic
public import TauCeti.Probability.Distributions.Nakagami.Basic

import PaperLib.Analysis.Convex.IntervalJensen.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.GeneralizedGamma.Moments
import TauCeti.Probability.Distributions.Nakagami.Moments

/-!
# Gamma Moment Matching, Welch--Satterthwaite Approximation, and Nakagami Product Moments

Moment identities and cumulative distribution function for shape--scale Gamma laws
(`ProbabilityTheory.gammaScaleMeasure`), two-moment Gamma matching
(`ProbabilityTheory.gammaMomentMatchShape`, `ProbabilityTheory.gammaMomentMatchScale`), the
Welch--Satterthwaite approximation for sums of independent Gamma random variables
(`ProbabilityTheory.welchSatterthwaiteShape`, `ProbabilityTheory.welchSatterthwaiteScale`), the
generalized-Gamma square pushforward and large-shape second-moment asymptotic for shape--scale Gamma
laws, and exact moments and strict variance positivity for Nakagami laws and independent Nakagami
products.

## Main declarations

* `ProbabilityTheory.integrable_pow_gammaScaleMeasure`,
  `ProbabilityTheory.memLp_id_gammaScaleMeasure`,
  `ProbabilityTheory.integral_sq_gammaScaleMeasure_eq_mul`,
  `ProbabilityTheory.variance_id_gammaScaleMeasure`,
  `ProbabilityTheory.cdf_gammaScaleMeasure_eq`: natural-power integrability, `L²` membership,
  second raw moment `b * (b + 1) * c ^ 2`, variance `b * c ^ 2`, and regularized incomplete Gamma
  CDF `P(b, x / c)` for `gammaScaleMeasure b c`.
* `ProbabilityTheory.gammaMomentMatchShape`, `ProbabilityTheory.gammaMomentMatchScale`:
  shape `μ ^ 2 / σSq` and scale `σSq / μ` matching target mean `μ` and variance `σSq`.
* `ProbabilityTheory.integral_id_gammaScaleMeasure_momentMatch`,
  `ProbabilityTheory.integral_sq_gammaScaleMeasure_momentMatch`,
  `ProbabilityTheory.variance_id_gammaScaleMeasure_momentMatch`: exact mean, second raw moment, and
  variance preservation under two-moment Gamma matching.
* `ProbabilityTheory.welchSatterthwaiteShape`, `ProbabilityTheory.welchSatterthwaiteScale`,
  `ProbabilityTheory.welchSatterthwaite_momentMatch`: Welch--Satterthwaite Gamma moment matching
  for independent sums of Gamma random variables.
* `ProbabilityTheory.hasLaw_sq_gammaScaleMeasure`,
  `ProbabilityTheory.integral_sq_gammaScaleMeasure_eq_gamma_ratio`,
  `ProbabilityTheory.tendsto_gammaScaleMeasure_secondMoment_div_sq`: generalized-Gamma square
  distribution `generalizedGammaMeasure k (1 / 2) (θ ^ 2)` and large-shape second-moment limit.
* `ProbabilityTheory.nakagamiFirstMoment`, `ProbabilityTheory.integral_id_nakagamiMeasure_eq`,
  `ProbabilityTheory.nakagamiFirstMoment_sq_lt`, `ProbabilityTheory.nakagamiFirstMoment_one`,
  `ProbabilityTheory.integral_mul_of_hasLaw_nakagamiMeasure`,
  `ProbabilityTheory.variance_mul_of_hasLaw_nakagamiMeasure`: Nakagami first moments, strict
  variance positivity, Rayleigh (`m = 1`) specialization, and independent product moments.
* `ProbabilityTheory.welchSatterthwaite_witness_shape`,
  `ProbabilityTheory.welchSatterthwaite_witness_scale`,
  `ProbabilityTheory.variance_add_self_gammaScaleMeasure_ne`: nontrivial positive and
  independence-sharpness witnesses.

## References

* Wilson de Souza Junior, Taufik Abrao, *NOMA-aided double RIS under Nakagami-m fading: Channel
  and System Modelling*, arXiv:2304.03862 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped Topology

namespace ProbabilityTheory

/-! ### Shape--Scale Gamma Moments, CDF, and Two-Moment Gamma Matching -/

/-- Every natural power is integrable under `gammaScaleMeasure b c` for positive shape and scale. -/
theorem integrable_pow_gammaScaleMeasure {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) (gammaScaleMeasure b c) := by
  rw [gammaScaleMeasure_def]
  exact TauCeti.Probability.integrable_pow_gammaMeasure hb (inv_pos.mpr hc) n

/-- The identity function belongs to `L²` under `gammaScaleMeasure b c` (`0 < b`, `0 < c`). -/
theorem memLp_id_gammaScaleMeasure {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    MemLp id 2 (gammaScaleMeasure b c) := by
  rw [gammaScaleMeasure_def]
  exact TauCeti.Probability.memLp_id_gammaMeasure hb (inv_pos.mpr hc)

/-- Exact second raw moment of `gammaScaleMeasure b c` in product form `b * (b + 1) * c ^ 2`. -/
theorem integral_sq_gammaScaleMeasure_eq_mul {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∫ x, x ^ 2 ∂gammaScaleMeasure b c = b * (b + 1) * c ^ 2 := by
  rw [gammaScaleMeasure_def, TauCeti.Probability.integral_sq_gammaMeasure hb (inv_pos.mpr hc),
    inv_pow, div_inv_eq_mul]

/-- Exact variance of `gammaScaleMeasure b c`: `b * c ^ 2`. -/
@[simp]
theorem variance_id_gammaScaleMeasure {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    variance id (gammaScaleMeasure b c) = b * c ^ 2 := by
  have : IsProbabilityMeasure (gammaScaleMeasure b c) :=
    isProbabilityMeasure_gammaScaleMeasure hb hc
  rw [variance_eq_sub (memLp_id_gammaScaleMeasure hb hc)]
  simp only [Pi.pow_apply, id_eq, integral_sq_gammaScaleMeasure_eq_mul hb hc,
    integral_id_gammaScaleMeasure hb hc]
  ring

/-- The cumulative distribution function of `gammaScaleMeasure b c` equals
`regularizedGamma b (x / c)` for all `x : ℝ` when `0 < b` and `0 < c`. -/
@[simp]
theorem cdf_gammaScaleMeasure_eq {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (x : ℝ) :
    cdf (gammaScaleMeasure b c) x = regularizedGamma b (x / c) := by
  rw [gammaScaleMeasure_def, TauCeti.Probability.cdf_gammaMeasure_eq hb (inv_pos.mpr hc),
    inv_mul_eq_div]

/-- Shape parameter `μ ^ 2 / σSq` matching target mean `μ` and variance `σSq` to a shape--scale
Gamma distribution. -/
def gammaMomentMatchShape (μ σSq : ℝ) : ℝ := μ ^ 2 / σSq

/-- Scale parameter `σSq / μ` matching target mean `μ` and variance `σSq` to a shape--scale
Gamma distribution. -/
def gammaMomentMatchScale (μ σSq : ℝ) : ℝ := σSq / μ

/-- Unfolding lemma for `gammaMomentMatchShape`. -/
theorem gammaMomentMatchShape_def (μ σSq : ℝ) :
    gammaMomentMatchShape μ σSq = μ ^ 2 / σSq := rfl

/-- Unfolding lemma for `gammaMomentMatchScale`. -/
theorem gammaMomentMatchScale_def (μ σSq : ℝ) :
    gammaMomentMatchScale μ σSq = σSq / μ := rfl

/-- Positivity of the moment-matched Gamma shape when mean and variance are positive. -/
theorem gammaMomentMatchShape_pos {μ σSq : ℝ} (hμ : 0 < μ) (hσ : 0 < σSq) :
    0 < gammaMomentMatchShape μ σSq :=
  div_pos (sq_pos_of_pos hμ) hσ

/-- Positivity of the moment-matched Gamma scale when mean and variance are positive. -/
theorem gammaMomentMatchScale_pos {μ σSq : ℝ} (hμ : 0 < μ) (hσ : 0 < σSq) :
    0 < gammaMomentMatchScale μ σSq :=
  div_pos hσ hμ

/-- The moment-matched shape--scale Gamma law has mean `μ`. -/
theorem integral_id_gammaScaleMeasure_momentMatch {μ σSq : ℝ} (hμ : 0 < μ) (hσ : 0 < σSq) :
    ∫ x, x ∂gammaScaleMeasure (gammaMomentMatchShape μ σSq) (gammaMomentMatchScale μ σSq) =
      μ := by
  rw [integral_id_gammaScaleMeasure (gammaMomentMatchShape_pos hμ hσ)
    (gammaMomentMatchScale_pos hμ hσ), gammaMomentMatchShape_def, gammaMomentMatchScale_def]
  field_simp

/-- The moment-matched shape--scale Gamma law has variance `σSq`. -/
theorem variance_id_gammaScaleMeasure_momentMatch {μ σSq : ℝ} (hμ : 0 < μ) (hσ : 0 < σSq) :
    variance id
        (gammaScaleMeasure (gammaMomentMatchShape μ σSq) (gammaMomentMatchScale μ σSq)) =
      σSq := by
  rw [variance_id_gammaScaleMeasure (gammaMomentMatchShape_pos hμ hσ)
    (gammaMomentMatchScale_pos hμ hσ), gammaMomentMatchShape_def, gammaMomentMatchScale_def]
  field_simp

/-- The moment-matched shape--scale Gamma law has second raw moment `μ ^ 2 + σSq`. -/
theorem integral_sq_gammaScaleMeasure_momentMatch {μ σSq : ℝ} (hμ : 0 < μ) (hσ : 0 < σSq) :
    ∫ x, x ^ 2 ∂gammaScaleMeasure (gammaMomentMatchShape μ σSq) (gammaMomentMatchScale μ σSq) =
      μ ^ 2 + σSq := by
  have hk := gammaMomentMatchShape_pos hμ hσ
  have hθ := gammaMomentMatchScale_pos hμ hσ
  have : IsProbabilityMeasure (gammaScaleMeasure (gammaMomentMatchShape μ σSq)
      (gammaMomentMatchScale μ σSq)) := isProbabilityMeasure_gammaScaleMeasure hk hθ
  have hvar := variance_eq_sub (memLp_id_gammaScaleMeasure hk hθ)
  simp only [Pi.pow_apply, id_eq, integral_id_gammaScaleMeasure_momentMatch hμ hσ,
    variance_id_gammaScaleMeasure_momentMatch hμ hσ] at hvar
  linarith

/-! ### Welch--Satterthwaite Approximation for Sums of Independent Gamma Variables -/

/-- Welch--Satterthwaite shape parameter for the sum of two independent Gamma laws
`gammaScaleMeasure k₁ θ₁` and `gammaScaleMeasure k₂ θ₂`. -/
def welchSatterthwaiteShape (k₁ θ₁ k₂ θ₂ : ℝ) : ℝ :=
  (k₁ * θ₁ + k₂ * θ₂) ^ 2 / (k₁ * θ₁ ^ 2 + k₂ * θ₂ ^ 2)

/-- Welch--Satterthwaite scale parameter for the sum of two independent Gamma laws
`gammaScaleMeasure k₁ θ₁` and `gammaScaleMeasure k₂ θ₂`. -/
def welchSatterthwaiteScale (k₁ θ₁ k₂ θ₂ : ℝ) : ℝ :=
  (k₁ * θ₁ + k₂ * θ₂) / welchSatterthwaiteShape k₁ θ₁ k₂ θ₂

/-- Unfolding lemma for `welchSatterthwaiteShape`. -/
theorem welchSatterthwaiteShape_def (k₁ θ₁ k₂ θ₂ : ℝ) :
    welchSatterthwaiteShape k₁ θ₁ k₂ θ₂ =
      (k₁ * θ₁ + k₂ * θ₂) ^ 2 / (k₁ * θ₁ ^ 2 + k₂ * θ₂ ^ 2) := rfl

/-- Unfolding lemma for `welchSatterthwaiteScale`. -/
theorem welchSatterthwaiteScale_def (k₁ θ₁ k₂ θ₂ : ℝ) :
    welchSatterthwaiteScale k₁ θ₁ k₂ θ₂ =
      (k₁ * θ₁ + k₂ * θ₂) / welchSatterthwaiteShape k₁ θ₁ k₂ θ₂ := rfl

/-- Identification of `welchSatterthwaiteShape` with `gammaMomentMatchShape`. -/
theorem welchSatterthwaiteShape_eq_momentMatch (k₁ θ₁ k₂ θ₂ : ℝ) :
    welchSatterthwaiteShape k₁ θ₁ k₂ θ₂ =
      gammaMomentMatchShape (k₁ * θ₁ + k₂ * θ₂) (k₁ * θ₁ ^ 2 + k₂ * θ₂ ^ 2) := rfl

/-- Identification of `welchSatterthwaiteScale` with `gammaMomentMatchScale` for positive means. -/
theorem welchSatterthwaiteScale_eq_momentMatch {k₁ θ₁ k₂ θ₂ : ℝ}
    (hmean : k₁ * θ₁ + k₂ * θ₂ ≠ 0) :
    welchSatterthwaiteScale k₁ θ₁ k₂ θ₂ =
      gammaMomentMatchScale (k₁ * θ₁ + k₂ * θ₂) (k₁ * θ₁ ^ 2 + k₂ * θ₂ ^ 2) := by
  rw [welchSatterthwaiteScale_def, welchSatterthwaiteShape_def, gammaMomentMatchScale_def]
  field_simp

/-- Positivity of `welchSatterthwaiteShape` for positive component parameters. -/
theorem welchSatterthwaiteShape_pos {k₁ θ₁ k₂ θ₂ : ℝ}
    (hk₁ : 0 < k₁) (hθ₁ : 0 < θ₁) (hk₂ : 0 < k₂) (hθ₂ : 0 < θ₂) :
    0 < welchSatterthwaiteShape k₁ θ₁ k₂ θ₂ :=
  gammaMomentMatchShape_pos (by positivity) (by positivity)

/-- Positivity of `welchSatterthwaiteScale` for positive component parameters. -/
theorem welchSatterthwaiteScale_pos {k₁ θ₁ k₂ θ₂ : ℝ}
    (hk₁ : 0 < k₁) (hθ₁ : 0 < θ₁) (hk₂ : 0 < k₂) (hθ₂ : 0 < θ₂) :
    0 < welchSatterthwaiteScale k₁ θ₁ k₂ θ₂ :=
  div_pos (by positivity) (welchSatterthwaiteShape_pos hk₁ hθ₁ hk₂ hθ₂)

/-- **Welch--Satterthwaite Moment Matching**: for independent random variables `X₁` and `X₂` with
shape--scale Gamma laws `(k₁, θ₁)` and `(k₂, θ₂)`, the Welch--Satterthwaite Gamma law matches both
the mean and the variance of `X₁ + X₂`. -/
theorem welchSatterthwaite_momentMatch {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ : Ω → ℝ} {k₁ θ₁ k₂ θ₂ : ℝ}
    (hk₁ : 0 < k₁) (hθ₁ : 0 < θ₁) (hk₂ : 0 < k₂) (hθ₂ : 0 < θ₂)
    (hX₁ : HasLaw X₁ (gammaScaleMeasure k₁ θ₁) P)
    (hX₂ : HasLaw X₂ (gammaScaleMeasure k₂ θ₂) P)
    (hindep : IndepFun X₁ X₂ P) :
    ∫ x, x ∂gammaScaleMeasure (welchSatterthwaiteShape k₁ θ₁ k₂ θ₂)
        (welchSatterthwaiteScale k₁ θ₁ k₂ θ₂) = ∫ ω, X₁ ω + X₂ ω ∂P ∧
      variance id (gammaScaleMeasure (welchSatterthwaiteShape k₁ θ₁ k₂ θ₂)
        (welchSatterthwaiteScale k₁ θ₁ k₂ θ₂)) = variance (fun ω ↦ X₁ ω + X₂ ω) P := by
  have hmeanPos : 0 < k₁ * θ₁ + k₂ * θ₂ := by positivity
  have hvarPos : 0 < k₁ * θ₁ ^ 2 + k₂ * θ₂ ^ 2 := by positivity
  rw [welchSatterthwaiteShape_eq_momentMatch, welchSatterthwaiteScale_eq_momentMatch hmeanPos.ne',
    integral_id_gammaScaleMeasure_momentMatch hmeanPos hvarPos,
    variance_id_gammaScaleMeasure_momentMatch hmeanPos hvarPos]
  have : IsProbabilityMeasure (gammaScaleMeasure k₁ θ₁) :=
    isProbabilityMeasure_gammaScaleMeasure hk₁ hθ₁
  have : IsProbabilityMeasure (gammaScaleMeasure k₂ θ₂) :=
    isProbabilityMeasure_gammaScaleMeasure hk₂ hθ₂
  have hint₁ : Integrable X₁ P :=
    hX₁.integrable ((memLp_id_gammaScaleMeasure hk₁ hθ₁).integrable one_le_two)
  have hint₂ : Integrable X₂ P :=
    hX₂.integrable ((memLp_id_gammaScaleMeasure hk₂ hθ₂).integrable one_le_two)
  have hLp₁ : MemLp X₁ 2 P := hX₁.memLp (memLp_id_gammaScaleMeasure hk₁ hθ₁)
  have hLp₂ : MemLp X₂ 2 P := hX₂.memLp (memLp_id_gammaScaleMeasure hk₂ hθ₂)
  refine ⟨?_, ?_⟩
  · rw [integral_add hint₁ hint₂, hX₁.integral_eq, hX₂.integral_eq,
      integral_id_gammaScaleMeasure hk₁ hθ₁, integral_id_gammaScaleMeasure hk₂ hθ₂]
  · rw [hindep.variance_fun_add hLp₁ hLp₂, hX₁.variance_eq, hX₂.variance_eq,
      variance_id_gammaScaleMeasure hk₁ hθ₁, variance_id_gammaScaleMeasure hk₂ hθ₂]

/-! ### Generalized-Gamma Square Law and Second-Moment Asymptotic -/

/-- Squaring a shape--scale Gamma random variable with parameters `(k, θ)` yields a
generalized-Gamma law with shape `k`, power parameter `1 / 2`, and scale `θ ^ 2`. -/
theorem hasLaw_sq_gammaScaleMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {k θ : ℝ} (hk : 0 < k) (hθ : 0 < θ)
    (hX : HasLaw X (gammaScaleMeasure k θ) P) :
    HasLaw (fun ω ↦ X ω ^ 2) (generalizedGammaMeasure k (1 / 2) (θ ^ 2)) P := by
  have hmap : (gammaScaleMeasure k θ).map (fun x : ℝ ↦ x ^ 2) =
      generalizedGammaMeasure k (1 / 2) (θ ^ 2) := by
    have hscale : gammaScaleMeasure k θ = (gammaMeasure k 1).map (fun x : ℝ ↦ θ * x) := by
      rw [gammaScaleMeasure_def]
      simpa using (TauCeti.Probability.gammaMeasure_map_const_mul (a := k) (r := 1) hθ).symm
    rw [hscale, Measure.map_map (by fun_prop) (by fun_prop),
      generalizedGammaMeasure_of_valid hk (by norm_num) (sq_pos_of_pos hθ)]
    refine Measure.map_congr ?_
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure k 1] with x _
    simp only [Function.comp_def, one_div, inv_inv, Real.rpow_two]
    ring
  rw [← hmap]
  exact (hasLaw_map (X := fun x : ℝ ↦ x ^ 2) (by fun_prop)).fun_comp hX

/-- Exact second raw moment of `gammaScaleMeasure k θ` in Gamma-function ratio form
`θ ^ 2 * Real.Gamma (k + 2) / Real.Gamma k`. -/
theorem integral_sq_gammaScaleMeasure_eq_gamma_ratio {k θ : ℝ} (hk : 0 < k) (hθ : 0 < θ) :
    ∫ x, x ^ 2 ∂gammaScaleMeasure k θ = θ ^ 2 * Real.Gamma (k + 2) / Real.Gamma k := by
  have hsq : HasLaw (fun x : ℝ ↦ x ^ 2) (generalizedGammaMeasure k (1 / 2) (θ ^ 2))
      (gammaScaleMeasure k θ) :=
    hasLaw_sq_gammaScaleMeasure hk hθ HasLaw.id
  rw [hsq.integral_eq,
    TauCeti.Probability.integral_id_generalizedGammaMeasure hk (by norm_num) (sq_pos_of_pos hθ)
      (by linarith)]
  norm_num

/-- Large-shape second-moment ratio limit: `(θ ^ 2 * Γ(k + 2) / Γ(k)) / (θ ^ 2 * k ^ 2) → 1` as
`k → ∞` for every fixed `θ > 0`. -/
theorem tendsto_gammaScaleMeasure_secondMoment_div_sq {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun k : ℝ ↦ (θ ^ 2 * Real.Gamma (k + 2) / Real.Gamma k) / (θ ^ 2 * k ^ 2))
      atTop (nhds 1) := by
  have hev : (fun k : ℝ ↦ (θ ^ 2 * Real.Gamma (k + 2) / Real.Gamma k) / (θ ^ 2 * k ^ 2)) =ᶠ[atTop]
      fun k : ℝ ↦ 1 + k⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    have hGk : Real.Gamma k ≠ 0 := (Real.Gamma_pos_of_pos hk).ne'
    have hG2 : Real.Gamma (k + 2) = (k + 1) * k * Real.Gamma k := by
      rw [show k + 2 = (k + 1) + 1 by ring, Real.Gamma_add_one (by linarith),
        Real.Gamma_add_one hk.ne']
      ring
    rw [hG2]
    field_simp [hθ.ne', hk.ne', hGk]
  rw [tendsto_congr' hev]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero

/-! ### Nakagami First Moments, Strict Variance Positivity, and Product Moments -/

/-- Closed-form first moment of `nakagamiMeasure m Ω` for `m > 0, Ω > 0`:
`Γ(m + 1/2) * √Ω / (Γ(m) * √m)`. -/
def nakagamiFirstMoment (m Ω : ℝ) : ℝ :=
  Real.Gamma (m + 1 / 2) * √Ω / (Real.Gamma m * √m)

/-- Unfolding lemma for `nakagamiFirstMoment`. -/
theorem nakagamiFirstMoment_def (m Ω : ℝ) :
    nakagamiFirstMoment m Ω = Real.Gamma (m + 1 / 2) * √Ω / (Real.Gamma m * √m) := rfl

/-- Positivity of `nakagamiFirstMoment m Ω` for `0 < m` and `0 < Ω`. -/
theorem nakagamiFirstMoment_pos {m Ω : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) :
    0 < nakagamiFirstMoment m Ω := by
  rw [nakagamiFirstMoment_def]
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.sqrt_pos.mpr hΩ))
    (mul_pos (Real.Gamma_pos_of_pos hm) (Real.sqrt_pos.mpr hm))

/-- Identification of `∫ x, x ∂nakagamiMeasure m Ω` with `nakagamiFirstMoment m Ω`. -/
theorem integral_id_nakagamiMeasure_eq {m Ω : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) :
    ∫ x, x ∂nakagamiMeasure m Ω = nakagamiFirstMoment m Ω := by
  rw [TauCeti.Probability.integral_id_nakagamiMeasure hm hΩ, nakagamiFirstMoment_def,
    Real.sqrt_div hΩ.le]
  ring

/-- At unit shape `m = 1` (Rayleigh distribution), `nakagamiFirstMoment 1 Ω = √(π * Ω / 4)`. -/
theorem nakagamiFirstMoment_one {Ω : ℝ} (hΩ : 0 < Ω) :
    nakagamiFirstMoment 1 Ω = √(Real.pi * Ω / 4) := by
  rw [nakagamiFirstMoment_def]
  have hG : Real.Gamma (1 + 1 / 2 : ℝ) = √Real.pi / 2 := by
    rw [add_comm, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  rw [hG, Real.Gamma_one, Real.sqrt_one, mul_one]
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul Real.pi_pos.le, h4]
  ring

/-- Rayleigh (`m = 1`) variance identity: `Ω - nakagamiFirstMoment 1 Ω ^ 2 = (4 - π) * Ω / 4`. -/
theorem sub_sq_nakagamiFirstMoment_one {Ω : ℝ} (hΩ : 0 < Ω) :
    Ω - nakagamiFirstMoment 1 Ω ^ 2 = (4 - Real.pi) * Ω / 4 := by
  rw [nakagamiFirstMoment_one hΩ, Real.sq_sqrt (by positivity)]
  ring

/-- Strict inequality `nakagamiFirstMoment m Ω ^ 2 < Ω` for all `0 < m` and `0 < Ω` (equivalently,
strict positivity of the Nakagami variance `0 < Ω - nakagamiFirstMoment m Ω ^ 2`). -/
theorem nakagamiFirstMoment_sq_lt {m Ω : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) :
    nakagamiFirstMoment m Ω ^ 2 < Ω := by
  let μ := nakagamiMeasure m Ω
  have : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm hΩ
  have hmem : ∀ᵐ x ∂μ, x ∈ Set.Ioi (0 : ℝ) := TauCeti.Probability.ae_pos_nakagamiMeasure m Ω
  have hint1 : Integrable (fun x : ℝ ↦ x) μ := by
    simpa [pow_one] using TauCeti.Probability.integrable_pow_nakagamiMeasure m Ω 1
  have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) μ :=
    TauCeti.Probability.integrable_pow_nakagamiMeasure m Ω 2
  have hconv : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ 2) :=
    (strictConvexOn_pow (by norm_num)).subset (fun x hx ↦ le_of_lt hx) (convex_Ioi 0)
  rcases PaperLib.StrictConvexOn.ae_eq_const_or_map_integral_lt_real hconv hmem hint1 hint2 with
    hae | hlt
  · exfalso
    have hconst : ∀ᵐ x ∂μ, x = ∫ y, y ∂μ := hae
    have h1 : μ {∫ y, y ∂μ} = 1 := by
      rw [← measure_univ (μ := μ)]
      refine measure_congr ?_
      filter_upwards [hconst] with x hx
      simp [hx]
    have h0 : μ {∫ y, y ∂μ} = 0 := by
      have : NullSingletonClass μ := by
        dsimp [μ]
        rw [TauCeti.Probability.nakagamiMeasure_eq_withDensity]
        infer_instance
      exact measure_singleton _
    rw [h1] at h0
    exact one_ne_zero h0
  · simp only [μ, integral_id_nakagamiMeasure_eq hm hΩ,
      TauCeti.Probability.integral_sq_nakagamiMeasure hm hΩ] at hlt
    exact hlt

/-- Strict positivity of `Ω - nakagamiFirstMoment m Ω ^ 2` for `0 < m` and `0 < Ω`. -/
theorem sub_sq_nakagamiFirstMoment_pos {m Ω : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) :
    0 < Ω - nakagamiFirstMoment m Ω ^ 2 :=
  sub_pos.mpr (nakagamiFirstMoment_sq_lt hm hΩ)

/-- Expectation of the product of two independent Nakagami random variables. -/
theorem integral_mul_of_hasLaw_nakagamiMeasure {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {X Y : Ω₀ → ℝ} {m₁ Ω₁ m₂ Ω₂ : ℝ}
    (hm₁ : 0 < m₁) (hΩ₁ : 0 < Ω₁) (hm₂ : 0 < m₂) (hΩ₂ : 0 < Ω₂)
    (hX : HasLaw X (nakagamiMeasure m₁ Ω₁) P) (hY : HasLaw Y (nakagamiMeasure m₂ Ω₂) P)
    (hindep : IndepFun X Y P) :
    ∫ ω, X ω * Y ω ∂P = nakagamiFirstMoment m₁ Ω₁ * nakagamiFirstMoment m₂ Ω₂ := by
  have hintX : Integrable X P := hX.integrable
    (show Integrable id (nakagamiMeasure m₁ Ω₁) from by
      change Integrable (fun x : ℝ ↦ x) (nakagamiMeasure m₁ Ω₁)
      simpa [pow_one] using TauCeti.Probability.integrable_pow_nakagamiMeasure m₁ Ω₁ 1)
  have hintY : Integrable Y P := hY.integrable
    (show Integrable id (nakagamiMeasure m₂ Ω₂) from by
      change Integrable (fun x : ℝ ↦ x) (nakagamiMeasure m₂ Ω₂)
      simpa [pow_one] using TauCeti.Probability.integrable_pow_nakagamiMeasure m₂ Ω₂ 1)
  rw [hindep.integral_fun_mul_eq_mul_integral hintX.aestronglyMeasurable hintY.aestronglyMeasurable,
    hX.integral_eq, hY.integral_eq, integral_id_nakagamiMeasure_eq hm₁ hΩ₁,
    integral_id_nakagamiMeasure_eq hm₂ hΩ₂]

/-- Variance of the product of two independent Nakagami random variables. -/
theorem variance_mul_of_hasLaw_nakagamiMeasure {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {X Y : Ω₀ → ℝ} {m₁ Ω₁ m₂ Ω₂ : ℝ}
    (hm₁ : 0 < m₁) (hΩ₁ : 0 < Ω₁) (hm₂ : 0 < m₂) (hΩ₂ : 0 < Ω₂)
    (hX : HasLaw X (nakagamiMeasure m₁ Ω₁) P) (hY : HasLaw Y (nakagamiMeasure m₂ Ω₂) P)
    (hindep : IndepFun X Y P) :
    variance (fun ω ↦ X ω * Y ω) P =
      Ω₁ * Ω₂ - nakagamiFirstMoment m₁ Ω₁ ^ 2 * nakagamiFirstMoment m₂ Ω₂ ^ 2 := by
  have : IsProbabilityMeasure (nakagamiMeasure m₁ Ω₁) :=
    TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm₁ hΩ₁
  have hLpX : MemLp X 2 P :=
    hX.memLp ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
      (TauCeti.Probability.integrable_pow_nakagamiMeasure m₁ Ω₁ 2))
  have hLpY : MemLp Y 2 P :=
    hY.memLp ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
      (TauCeti.Probability.integrable_pow_nakagamiMeasure m₂ Ω₂ 2))
  have hintX2 : Integrable (fun ω ↦ X ω ^ 2) P := hLpX.integrable_sq
  have hintY2 : Integrable (fun ω ↦ Y ω ^ 2) P := hLpY.integrable_sq
  have hindep2 : IndepFun (fun ω ↦ X ω ^ 2) (fun ω ↦ Y ω ^ 2) P :=
    hindep.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hintProd2 : Integrable (fun ω ↦ (X ω * Y ω) ^ 2) P := by
    have hmul : (fun ω ↦ (X ω * Y ω) ^ 2) = fun ω ↦ X ω ^ 2 * Y ω ^ 2 := by
      ext ω
      ring
    rw [hmul]
    exact hindep2.integrable_mul hintX2 hintY2
  have hLpXY : MemLp (fun ω ↦ X ω * Y ω) 2 P :=
    (memLp_two_iff_integrable_sq
      (hX.aemeasurable.mul hY.aemeasurable).aestronglyMeasurable).2 hintProd2
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rw [variance_eq_sub hLpXY]
  have hX2 : ∫ ω, X ω ^ 2 ∂P = Ω₁ := by
    have hc := hX.integral_comp (measurable_id.pow_const 2).aestronglyMeasurable
    dsimp only [Function.comp_def] at hc
    exact hc.trans (TauCeti.Probability.integral_sq_nakagamiMeasure hm₁ hΩ₁)
  have hY2 : ∫ ω, Y ω ^ 2 ∂P = Ω₂ := by
    have hc := hY.integral_comp (measurable_id.pow_const 2).aestronglyMeasurable
    dsimp only [Function.comp_def] at hc
    exact hc.trans (TauCeti.Probability.integral_sq_nakagamiMeasure hm₂ hΩ₂)
  have hsq : ∫ ω, (X ω * Y ω) ^ 2 ∂P = Ω₁ * Ω₂ := by
    have hmul : (fun ω ↦ (X ω * Y ω) ^ 2) = fun ω ↦ X ω ^ 2 * Y ω ^ 2 := by
      ext ω
      ring
    rw [hmul, hindep2.integral_fun_mul_eq_mul_integral
      hintX2.aestronglyMeasurable hintY2.aestronglyMeasurable, hX2, hY2]
  simp only [Pi.pow_apply, hsq,
    integral_mul_of_hasLaw_nakagamiMeasure hm₁ hΩ₁ hm₂ hΩ₂ hX hY hindep]
  ring

/-! ### Positive and Sharpness Witnesses -/

/-- Non-degenerate positive Welch--Satterthwaite evaluation witness at `(2, 3, 5, 1)`:
`welchSatterthwaiteShape 2 3 5 1 = 121 / 23`. -/
theorem welchSatterthwaite_witness_shape :
    welchSatterthwaiteShape 2 3 5 1 = 121 / 23 := by
  rw [welchSatterthwaiteShape_def]
  norm_num

/-- Non-degenerate positive Welch--Satterthwaite scale evaluation witness at `(2, 3, 5, 1)`:
`welchSatterthwaiteScale 2 3 5 1 = 23 / 11`. -/
theorem welchSatterthwaite_witness_scale :
    welchSatterthwaiteScale 2 3 5 1 = 23 / 11 := by
  rw [welchSatterthwaiteScale_def, welchSatterthwaite_witness_shape]
  norm_num

/-- Independence sharpness counterexample: for maximally dependent `X₁ = X₂` with law
`gammaScaleMeasure 2 3`, the variance of `X₁ + X₂ = 2 * X₁` is `72 ≠ 36 = 2 * Var(X₁)`. -/
theorem variance_add_self_gammaScaleMeasure_ne :
    variance (fun x : ℝ ↦ x + x) (gammaScaleMeasure 2 3) ≠
      variance id (gammaScaleMeasure 2 3) + variance id (gammaScaleMeasure 2 3) := by
  have h2x : (fun x : ℝ ↦ x + x) = fun x : ℝ ↦ 2 * x := by
    ext x
    ring
  rw [h2x, variance_const_mul]
  change (2 : ℝ) ^ 2 * variance id (gammaScaleMeasure 2 3) ≠
    variance id (gammaScaleMeasure 2 3) + variance id (gammaScaleMeasure 2 3)
  rw [variance_id_gammaScaleMeasure (by norm_num) (by norm_num)]
  norm_num

end ProbabilityTheory
