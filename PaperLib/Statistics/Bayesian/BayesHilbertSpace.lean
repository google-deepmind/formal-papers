module

public import PaperLib.Dynamics.Homogeneous.QuotientMeasure
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Bayes Hilbert Spaces

Aitchison geometry and Hilbert space structure on mutually absolutely continuous measures
(`BayesLinearSpace` $B(\mu)$ and `BayesHilbertSpace` $B^2(\mu)$, following van den Boogaart,
Egozcue, and Pawlowsky-Glahn 2010, 2014).

Given a base measure $\mu$ on a measurable space $(\Theta, \mathcal{A})$, `BayesMeasure μ` packages
$\sigma$-finite measures $\eta$ mutually absolutely continuous with $\mu$ ($\eta \ll \mu$ and
$\mu \ll \eta$). Quotienting by positive scalar proportionality (`BayesEquiv`) defines the real
vector space `BayesLinearSpace μ` equipped with density-product addition $\oplus$ and density-power
scalar multiplication $\odot$. When $\mu$ is finite, restricting to classes with square-integrable
log-Radon–Nikodym derivative yields `BayesHilbertSpace μ` ($B^2(\mu)$), which is canonically
linearly isometric (`clrEquiv`) to the mean-zero subspace `meanZeroLp ℝ μ` via the centered
log-ratio (CLR) transform.

## Main declarations

* `MeasureTheory.BayesMeasure`, `MeasureTheory.BayesMeasure.self`,
  `MeasureTheory.BayesMeasure.ofWithDensityOfReal`: mutually absolutely continuous $\sigma$-finite
  measures relative to `μ`.
* `MeasureTheory.BayesEquiv`, `MeasureTheory.BayesLinearSpace`: projective equivalence classes of
  mutually absolutely continuous measures with real vector space structure (`⊕`, `⊙`).
* `MeasureTheory.clrRaw`, `MeasureTheory.MemBayesL2`, `MeasureTheory.BayesHilbertSpace`: centered
  log-ratio transform and the Bayes Hilbert space $B^2(\mu)$ on finite measure spaces.
* `MeasureTheory.clrLp`, `MeasureTheory.ofMeanZeroLp`, `MeasureTheory.clrEquiv`,
  `MeasureTheory.completeSpace_bayesHilbertSpace`: isometric isomorphism
  $B^2(\mu) \simeq_{\mathrm{li}} L^2_0(\mu)$ and completeness of $B^2(\mu)$.
* `MeasureTheory.clrEquiv_rnDeriv_eq_exp`, `MeasureTheory.bayesHilbertSpaceWithDensityPos`:
  Radon–Nikodym density recovery $d\eta_0/d\mu = Z_\eta^{-1} \exp(\Psi_\mu(\eta))$ for
  probability representatives and positive-density constructor.
* `MeasureTheory.exists_nontrivial_bool_bayesHilbertSpace_witness`,
  `MeasureTheory.exists_gaussian_bayesHilbertSpace_witness`: nontrivial discrete Bernoulli and
  continuous Gaussian Bayes Hilbert space witnesses.

## References

* George Wynne, *Bayes Hilbert Spaces for Posterior Approximation*, arXiv:2304.09053 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace MeasureTheory

/-! ### 1. Mutually Absolutely Continuous Measures and Bayes Linear Space $B(\mu)$ -/

section BayesLinear

variable {Θ : Type*} [MeasurableSpace Θ]

/-- A $\sigma$-finite measure on `(Θ, _)` that is mutually absolutely continuous with respect to
a reference measure `μ`. -/
structure BayesMeasure (μ : Measure Θ) where
  /-- The underlying measure. -/
  toMeasure : Measure Θ
  /-- $\sigma$-finiteness of the underlying measure. -/
  sigmaFinite : SigmaFinite toMeasure
  /-- Absolute continuity `toMeasure ≪ μ`. -/
  ac_base : toMeasure ≪ μ
  /-- Reverse absolute continuity `μ ≪ toMeasure`. -/
  base_ac : μ ≪ toMeasure

attribute [instance] BayesMeasure.sigmaFinite

instance {μ : Measure Θ} : CoeOut (BayesMeasure μ) (Measure Θ) :=
  ⟨BayesMeasure.toMeasure⟩

@[ext]
theorem BayesMeasure.ext {μ : Measure Θ} {η ν : BayesMeasure μ}
    (h : η.toMeasure = ν.toMeasure) : η = ν := by
  cases η
  cases ν
  simp only at h
  subst h
  rfl

/-- The reference measure `μ` itself as an element of `BayesMeasure μ`. -/
@[expose] def BayesMeasure.self (μ : Measure Θ) [SigmaFinite μ] : BayesMeasure μ where
  toMeasure := μ
  sigmaFinite := inferInstance
  ac_base := Measure.AbsolutelyContinuous.rfl
  base_ac := Measure.AbsolutelyContinuous.rfl

/-- Construct a `BayesMeasure μ` from an a.e. strictly positive `AEMeasurable` density `w : Θ → ℝ`
via `μ.withDensity (ENNReal.ofReal ∘ w)`. -/
@[expose] def BayesMeasure.ofWithDensityOfReal {μ : Measure Θ} [SigmaFinite μ] {w : Θ → ℝ}
    (hwm : AEMeasurable w μ) (hwpos : ∀ᵐ θ ∂μ, 0 < w θ) : BayesMeasure μ where
  toMeasure := μ.withDensity (fun θ ↦ ENNReal.ofReal (w θ))
  sigmaFinite := SigmaFinite.withDensity_of_ne_top' (fun _ ↦ ENNReal.ofReal_ne_top)
  ac_base := withDensity_absolutelyContinuous _ _
  base_ac := absolutelyContinuous_withDensity_ofReal hwm hwpos

/-- Definitional underlying measure of `BayesMeasure.self μ`. -/
@[simp]
theorem BayesMeasure.self_toMeasure (μ : Measure Θ) [SigmaFinite μ] :
    (BayesMeasure.self μ).toMeasure = μ := rfl

/-- Definitional underlying measure of `BayesMeasure.ofWithDensityOfReal`. -/
@[simp]
theorem BayesMeasure.ofWithDensityOfReal_toMeasure {μ : Measure Θ} [SigmaFinite μ] {w : Θ → ℝ}
    (hwm : AEMeasurable w μ) (hwpos : ∀ᵐ θ ∂μ, 0 < w θ) :
    (BayesMeasure.ofWithDensityOfReal hwm hwpos).toMeasure =
      μ.withDensity (fun θ ↦ ENNReal.ofReal (w θ)) := rfl

/-- Two elements of `BayesMeasure μ` are Bayes-equivalent (`=_{B}`) when one is a positive real
scalar multiple of the other. -/
def BayesEquiv (μ : Measure Θ) (η ν : BayesMeasure μ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ η.toMeasure = ENNReal.ofReal c • ν.toMeasure

/-- Definitional equation for `BayesEquiv`. -/
theorem bayesEquiv_def (μ : Measure Θ) (η ν : BayesMeasure μ) :
    BayesEquiv μ η ν ↔ ∃ c : ℝ, 0 < c ∧ η.toMeasure = ENNReal.ofReal c • ν.toMeasure :=
  Iff.rfl

private lemma rnDeriv_pos_ae {μ : Measure Θ} [SigmaFinite μ] (η : BayesMeasure μ) :
    ∀ᵐ θ ∂μ, 0 < η.toMeasure.rnDeriv μ θ :=
  Measure.rnDeriv_pos' η.base_ac

private lemma rnDeriv_lt_top_ae {μ : Measure Θ} (η : BayesMeasure μ) :
    ∀ᵐ θ ∂μ, η.toMeasure.rnDeriv μ θ < ∞ :=
  Measure.rnDeriv_lt_top η.toMeasure μ

private lemma rnDeriv_toReal_pos_ae {μ : Measure Θ} [SigmaFinite μ] (η : BayesMeasure μ) :
    ∀ᵐ θ ∂μ, 0 < (η.toMeasure.rnDeriv μ θ).toReal := by
  filter_upwards [rnDeriv_pos_ae η, rnDeriv_lt_top_ae η] with θ h0 htop
  exact ENNReal.toReal_pos h0.ne' htop.ne

private def logDeriv (μ : Measure Θ) (η : BayesMeasure μ) (θ : Θ) : ℝ :=
  Real.log (η.toMeasure.rnDeriv μ θ).toReal

private lemma measurable_logDeriv (μ : Measure Θ) (η : BayesMeasure μ) :
    Measurable (logDeriv μ η) :=
  ((Measure.measurable_rnDeriv _ _).ennreal_toReal).log

private lemma exp_logDeriv_ae {μ : Measure Θ} [SigmaFinite μ] (η : BayesMeasure μ) :
    ∀ᵐ θ ∂μ, ENNReal.ofReal (Real.exp (logDeriv μ η θ)) = η.toMeasure.rnDeriv μ θ := by
  filter_upwards [rnDeriv_toReal_pos_ae η, rnDeriv_lt_top_ae η] with θ hpos htop
  rw [logDeriv, Real.exp_log hpos, ENNReal.ofReal_toReal htop.ne]

private lemma withDensity_smul_of_measurable {μ : Measure Θ} {c : ℝ≥0∞} {f : Θ → ℝ≥0∞}
    (hf : Measurable f) :
    μ.withDensity (fun θ ↦ c * f θ) = c • μ.withDensity f := by
  ext s hs
  rw [withDensity_apply _ hs, smul_apply, withDensity_apply _ hs,
    lintegral_const_mul _ hf, smul_eq_mul]

/-- Characterization of `BayesEquiv` via $\mu$-a.e. proportional Radon–Nikodym derivatives. -/
theorem bayesEquiv_iff_rnDeriv_ae {μ : Measure Θ} [SigmaFinite μ] {η ν : BayesMeasure μ} :
    BayesEquiv μ η ν ↔
      ∃ c : ℝ, 0 < c ∧
        η.toMeasure.rnDeriv μ =ᵐ[μ] fun θ ↦ ENNReal.ofReal c * ν.toMeasure.rnDeriv μ θ := by
  constructor
  · rintro ⟨c, hc, heq⟩
    refine ⟨c, hc, ?_⟩
    rw [heq]
    exact Measure.rnDeriv_smul_left_of_ne_top' ν.toMeasure μ ENNReal.ofReal_ne_top
  · rintro ⟨c, hc, hae⟩
    refine ⟨c, hc, ?_⟩
    calc η.toMeasure
        = μ.withDensity (η.toMeasure.rnDeriv μ) :=
          (Measure.withDensity_rnDeriv_eq η.toMeasure μ η.ac_base).symm
      _ = μ.withDensity (fun θ ↦ ENNReal.ofReal c * ν.toMeasure.rnDeriv μ θ) :=
          withDensity_congr_ae hae
      _ = ENNReal.ofReal c • μ.withDensity (ν.toMeasure.rnDeriv μ) :=
          withDensity_smul_of_measurable (Measure.measurable_rnDeriv _ _)
      _ = ENNReal.ofReal c • ν.toMeasure := by
          rw [Measure.withDensity_rnDeriv_eq ν.toMeasure μ ν.ac_base]

private lemma bayesEquiv_iff_logDeriv_ae {μ : Measure Θ} [SigmaFinite μ] {η ν : BayesMeasure μ} :
    BayesEquiv μ η ν ↔ ∃ d : ℝ, logDeriv μ η =ᵐ[μ] fun θ ↦ logDeriv μ ν θ + d := by
  rw [bayesEquiv_iff_rnDeriv_ae]
  constructor
  · rintro ⟨c, hc, hae⟩
    refine ⟨Real.log c, ?_⟩
    filter_upwards [hae, rnDeriv_pos_ae η, rnDeriv_lt_top_ae η,
      rnDeriv_pos_ae ν, rnDeriv_lt_top_ae ν] with θ hθ hη0 hηt hν0 hνt
    have h1 : (η.toMeasure.rnDeriv μ θ).toReal = c * (ν.toMeasure.rnDeriv μ θ).toReal := by
      rw [hθ, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]
    have hνp : 0 < (ν.toMeasure.rnDeriv μ θ).toReal := ENNReal.toReal_pos hν0.ne' hνt.ne
    rw [logDeriv, logDeriv, h1, Real.log_mul hc.ne' hνp.ne', add_comm]
  · rintro ⟨d, hae⟩
    refine ⟨Real.exp d, Real.exp_pos d, ?_⟩
    filter_upwards [hae, exp_logDeriv_ae η, exp_logDeriv_ae ν] with θ hθ hη hν
    calc η.toMeasure.rnDeriv μ θ
        = ENNReal.ofReal (Real.exp (logDeriv μ η θ)) := hη.symm
      _ = ENNReal.ofReal (Real.exp (logDeriv μ ν θ + d)) := by rw [hθ]
      _ = ENNReal.ofReal (Real.exp d * Real.exp (logDeriv μ ν θ)) := by
          rw [Real.exp_add, mul_comm]
      _ = ENNReal.ofReal (Real.exp d) * ENNReal.ofReal (Real.exp (logDeriv μ ν θ)) :=
          ENNReal.ofReal_mul (Real.exp_pos d).le
      _ = ENNReal.ofReal (Real.exp d) * ν.toMeasure.rnDeriv μ θ := by rw [hν]

/-- `BayesEquiv μ` is an equivalence relation on `BayesMeasure μ`. -/
theorem bayesEquiv_equivalence (μ : Measure Θ) : Equivalence (BayesEquiv μ) where
  refl η := ⟨1, zero_lt_one, by simp⟩
  symm := by
    rintro η ν ⟨c, hc, heq⟩
    refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
    rw [heq, smul_smul, ← ENNReal.ofReal_mul (inv_pos.mpr hc).le, inv_mul_cancel₀ hc.ne',
      ENNReal.ofReal_one, one_smul]
  trans := by
    rintro η ν ξ ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩
    refine ⟨c₁ * c₂, mul_pos hc₁ hc₂, ?_⟩
    rw [h₁, h₂, smul_smul, ← ENNReal.ofReal_mul hc₁.le]

/-- Canonical `Setoid` on `BayesMeasure μ` induced by `BayesEquiv μ`. -/
@[expose] def bayesSetoid (μ : Measure Θ) : Setoid (BayesMeasure μ) where
  r := BayesEquiv μ
  iseqv := bayesEquiv_equivalence μ

/-- The Bayes linear space $B(\mu)$ of positive-scaling equivalence classes of $\sigma$-finite
measures mutually absolutely continuous with respect to `μ`. -/
abbrev BayesLinearSpace (μ : Measure Θ) : Type _ :=
  Quotient (bayesSetoid μ)

private lemma logDeriv_of_withDensity_ofReal {μ : Measure Θ} [SigmaFinite μ] {w : Θ → ℝ}
    (hwm : AEMeasurable w μ) (hwpos : ∀ᵐ θ ∂μ, 0 < w θ) :
    logDeriv μ (BayesMeasure.ofWithDensityOfReal hwm hwpos) =ᵐ[μ] fun θ ↦ Real.log (w θ) := by
  have hrn : (BayesMeasure.ofWithDensityOfReal hwm hwpos).toMeasure.rnDeriv μ =ᵐ[μ]
      fun θ ↦ ENNReal.ofReal (w θ) :=
    Measure.rnDeriv_withDensity₀ μ hwm.ennreal_ofReal
  filter_upwards [hrn, hwpos] with θ hθ hp
  rw [logDeriv, hθ, ENNReal.toReal_ofReal hp.le]

private noncomputable def bayesMeasureAdd {μ : Measure Θ} [SigmaFinite μ]
    (η ν : BayesMeasure μ) : BayesMeasure μ :=
  BayesMeasure.ofWithDensityOfReal
    (((Measure.measurable_rnDeriv _ _).ennreal_toReal.mul
      (Measure.measurable_rnDeriv _ _).ennreal_toReal).aemeasurable)
    (by
      filter_upwards [rnDeriv_toReal_pos_ae η, rnDeriv_toReal_pos_ae ν] with θ hη hν
      exact mul_pos hη hν)

private noncomputable def bayesMeasureSMul {μ : Measure Θ} [SigmaFinite μ]
    (α : ℝ) (η : BayesMeasure μ) : BayesMeasure μ :=
  BayesMeasure.ofWithDensityOfReal
    (((Measure.measurable_rnDeriv _ _).ennreal_toReal.pow_const α).aemeasurable)
    (by
      filter_upwards [rnDeriv_toReal_pos_ae η] with θ hη
      exact Real.rpow_pos_of_pos hη α)

private lemma logDeriv_bayesMeasureSelf {μ : Measure Θ} [SigmaFinite μ] :
    logDeriv μ (BayesMeasure.self μ) =ᵐ[μ] 0 := by
  have hrn : μ.rnDeriv μ =ᵐ[μ] 1 := Measure.rnDeriv_self μ
  filter_upwards [hrn] with θ hθ
  simp [logDeriv, BayesMeasure.self, hθ]

private lemma logDeriv_bayesMeasureAdd {μ : Measure Θ} [SigmaFinite μ] (η ν : BayesMeasure μ) :
    logDeriv μ (bayesMeasureAdd η ν) =ᵐ[μ] fun θ ↦ logDeriv μ η θ + logDeriv μ ν θ := by
  have h1 := logDeriv_of_withDensity_ofReal
    (((Measure.measurable_rnDeriv _ _).ennreal_toReal.mul
      (Measure.measurable_rnDeriv _ _).ennreal_toReal).aemeasurable)
    (by filter_upwards [rnDeriv_toReal_pos_ae η, rnDeriv_toReal_pos_ae ν] with θ hη hν;
        exact mul_pos hη hν)
  filter_upwards [h1, rnDeriv_toReal_pos_ae η, rnDeriv_toReal_pos_ae ν] with θ hθ hη hν
  change logDeriv μ (bayesMeasureAdd η ν) θ = _ at hθ
  rw [hθ]
  change Real.log ((η.toMeasure.rnDeriv μ θ).toReal * (ν.toMeasure.rnDeriv μ θ).toReal) = _
  rw [Real.log_mul hη.ne' hν.ne']
  rfl

private lemma logDeriv_bayesMeasureSMul {μ : Measure Θ} [SigmaFinite μ] (α : ℝ)
    (η : BayesMeasure μ) :
    logDeriv μ (bayesMeasureSMul α η) =ᵐ[μ] fun θ ↦ α * logDeriv μ η θ := by
  have h1 := logDeriv_of_withDensity_ofReal
    (((Measure.measurable_rnDeriv _ _).ennreal_toReal.pow_const α).aemeasurable)
    (by filter_upwards [rnDeriv_toReal_pos_ae η] with θ hη; exact Real.rpow_pos_of_pos hη α)
  filter_upwards [h1, rnDeriv_toReal_pos_ae η] with θ hθ hη
  change logDeriv μ (bayesMeasureSMul α η) θ = _ at hθ
  rw [hθ]
  rw [Real.log_rpow hη]
  rfl

private lemma bayesMeasureAdd_equiv {μ : Measure Θ} [SigmaFinite μ]
    {η₁ η₂ ν₁ ν₂ : BayesMeasure μ} (hη : BayesEquiv μ η₁ η₂) (hν : BayesEquiv μ ν₁ ν₂) :
    BayesEquiv μ (bayesMeasureAdd η₁ ν₁) (bayesMeasureAdd η₂ ν₂) := by
  obtain ⟨d₁, hd₁⟩ := bayesEquiv_iff_logDeriv_ae.mp hη
  obtain ⟨d₂, hd₂⟩ := bayesEquiv_iff_logDeriv_ae.mp hν
  refine bayesEquiv_iff_logDeriv_ae.mpr ⟨d₁ + d₂, ?_⟩
  filter_upwards [logDeriv_bayesMeasureAdd η₁ ν₁, logDeriv_bayesMeasureAdd η₂ ν₂,
    hd₁, hd₂] with θ ha1 ha2 h1 h2
  rw [ha1, ha2, h1, h2]
  ring

private lemma bayesMeasureSMul_equiv {μ : Measure Θ} [SigmaFinite μ] (α : ℝ)
    {η₁ η₂ : BayesMeasure μ} (hη : BayesEquiv μ η₁ η₂) :
    BayesEquiv μ (bayesMeasureSMul α η₁) (bayesMeasureSMul α η₂) := by
  obtain ⟨d, hd⟩ := bayesEquiv_iff_logDeriv_ae.mp hη
  refine bayesEquiv_iff_logDeriv_ae.mpr ⟨α * d, ?_⟩
  filter_upwards [logDeriv_bayesMeasureSMul α η₁, logDeriv_bayesMeasureSMul α η₂,
    hd] with θ hs1 hs2 h1
  rw [hs1, hs2, h1]
  ring

private lemma bayesLinear_sound {μ : Measure Θ} {η ν : BayesMeasure μ}
    (h : BayesEquiv μ η ν) :
    (Quotient.mk (bayesSetoid μ) η : BayesLinearSpace μ) = Quotient.mk (bayesSetoid μ) ν :=
  Quotient.sound h

private lemma bayesLinear_exists_rep {μ : Measure Θ} (x : BayesLinearSpace μ) :
    ∃ η : BayesMeasure μ, (Quotient.mk (bayesSetoid μ) η : BayesLinearSpace μ) = x :=
  Quotient.exists_rep x

instance {μ : Measure Θ} [SigmaFinite μ] : Zero (BayesLinearSpace μ) :=
  ⟨Quotient.mk (bayesSetoid μ) (BayesMeasure.self μ)⟩

instance {μ : Measure Θ} [SigmaFinite μ] : Add (BayesLinearSpace μ) :=
  ⟨fun a b ↦ Quotient.liftOn₂ a b
    (fun (η ν : BayesMeasure μ) ↦ Quotient.mk (bayesSetoid μ)
      (BayesMeasure.ofWithDensityOfReal
        (w := fun θ ↦ (η.toMeasure.rnDeriv μ θ).toReal * (ν.toMeasure.rnDeriv μ θ).toReal)
        (((Measure.measurable_rnDeriv η.toMeasure μ).ennreal_toReal.mul
          (Measure.measurable_rnDeriv ν.toMeasure μ).ennreal_toReal).aemeasurable)
        (Filter.Eventually.mono
          ((Measure.rnDeriv_pos' η.base_ac).and ((Measure.rnDeriv_lt_top η.toMeasure μ).and
            ((Measure.rnDeriv_pos' ν.base_ac).and (Measure.rnDeriv_lt_top ν.toMeasure μ))))
          fun _ ⟨hη0, hηt, hν0, hνt⟩ ↦
            mul_pos (ENNReal.toReal_pos hη0.ne' hηt.ne) (ENNReal.toReal_pos hν0.ne' hνt.ne))))
    (fun _ _ _ _ hη hν ↦ by exact Quotient.sound (bayesMeasureAdd_equiv hη hν))⟩

instance {μ : Measure Θ} [SigmaFinite μ] : SMul ℝ (BayesLinearSpace μ) :=
  ⟨fun α a ↦ Quotient.liftOn a
    (fun (η : BayesMeasure μ) ↦ Quotient.mk (bayesSetoid μ)
      (BayesMeasure.ofWithDensityOfReal
        (w := fun θ ↦ (η.toMeasure.rnDeriv μ θ).toReal ^ α)
        (((Measure.measurable_rnDeriv η.toMeasure μ).ennreal_toReal.pow_const α).aemeasurable)
        (Filter.Eventually.mono
          ((Measure.rnDeriv_pos' η.base_ac).and (Measure.rnDeriv_lt_top η.toMeasure μ))
          fun _ ⟨hη0, hηt⟩ ↦
            Real.rpow_pos_of_pos (ENNReal.toReal_pos hη0.ne' hηt.ne) α)))
    (fun _ _ hη ↦ by exact Quotient.sound (bayesMeasureSMul_equiv α hη))⟩

instance {μ : Measure Θ} [SigmaFinite μ] : Neg (BayesLinearSpace μ) :=
  ⟨fun x ↦ (-1 : ℝ) • x⟩

instance {μ : Measure Θ} [SigmaFinite μ] : Sub (BayesLinearSpace μ) :=
  ⟨fun x y ↦ x + -y⟩

private lemma bayesLinear_add_mk {μ : Measure Θ} [SigmaFinite μ] (η ν : BayesMeasure μ) :
    (Quotient.mk (bayesSetoid μ) η : BayesLinearSpace μ) +
        (Quotient.mk (bayesSetoid μ) ν : BayesLinearSpace μ) =
      Quotient.mk (bayesSetoid μ) (bayesMeasureAdd η ν) := rfl

private lemma bayesLinear_smul_mk {μ : Measure Θ} [SigmaFinite μ] (α : ℝ) (η : BayesMeasure μ) :
    α • (Quotient.mk (bayesSetoid μ) η : BayesLinearSpace μ) =
      Quotient.mk (bayesSetoid μ) (bayesMeasureSMul α η) := rfl

private lemma bayesLinear_neg_mk {μ : Measure Θ} [SigmaFinite μ] (η : BayesMeasure μ) :
    -(Quotient.mk (bayesSetoid μ) η : BayesLinearSpace μ) =
      Quotient.mk (bayesSetoid μ) (bayesMeasureSMul (-1) η) := rfl

/-- Definitional characterization of zero in `BayesLinearSpace μ`. -/
theorem BayesLinearSpace.zero_def {μ : Measure Θ} [SigmaFinite μ] :
    (0 : BayesLinearSpace μ) = Quotient.mk (bayesSetoid μ) (BayesMeasure.self μ) := rfl

/-- Definitional characterization of equality of equivalence classes in `BayesLinearSpace μ`. -/
theorem BayesLinearSpace.mk_eq_mk_iff {μ : Measure Θ} {η ν : BayesMeasure μ} :
    (Quotient.mk (bayesSetoid μ) η : BayesLinearSpace μ) = Quotient.mk (bayesSetoid μ) ν ↔
      BayesEquiv μ η ν :=
  Quotient.eq

/-- Real vector-space additive commutative group structure on `BayesLinearSpace μ`
(van den Boogaart et al. 2010, Theorem 5). -/
instance {μ : Measure Θ} [SigmaFinite μ] : AddCommGroup (BayesLinearSpace μ) where
  add_assoc a b c := by
    rcases bayesLinear_exists_rep a with ⟨η, rfl⟩
    rcases bayesLinear_exists_rep b with ⟨ν, rfl⟩
    rcases bayesLinear_exists_rep c with ⟨ξ, rfl⟩
    simp only [bayesLinear_add_mk]
    refine bayesLinear_sound (bayesEquiv_iff_logDeriv_ae.mpr ⟨0, ?_⟩)
    filter_upwards [logDeriv_bayesMeasureAdd (bayesMeasureAdd η ν) ξ,
      logDeriv_bayesMeasureAdd η ν, logDeriv_bayesMeasureAdd η (bayesMeasureAdd ν ξ),
      logDeriv_bayesMeasureAdd ν ξ] with θ h1 h2 h3 h4
    linarith
  zero_add a := by
    rcases bayesLinear_exists_rep a with ⟨η, rfl⟩
    rw [BayesLinearSpace.zero_def, bayesLinear_add_mk]
    refine bayesLinear_sound (bayesEquiv_iff_logDeriv_ae.mpr ⟨0, ?_⟩)
    filter_upwards [logDeriv_bayesMeasureAdd (BayesMeasure.self μ) η,
      logDeriv_bayesMeasureSelf] with θ h1 h0
    simp only [Pi.zero_apply] at h0
    linarith
  add_zero a := by
    rcases bayesLinear_exists_rep a with ⟨η, rfl⟩
    rw [BayesLinearSpace.zero_def, bayesLinear_add_mk]
    refine bayesLinear_sound (bayesEquiv_iff_logDeriv_ae.mpr ⟨0, ?_⟩)
    filter_upwards [logDeriv_bayesMeasureAdd η (BayesMeasure.self μ),
      logDeriv_bayesMeasureSelf] with θ h1 h0
    simp only [Pi.zero_apply] at h0
    linarith
  add_comm a b := by
    rcases bayesLinear_exists_rep a with ⟨η, rfl⟩
    rcases bayesLinear_exists_rep b with ⟨ν, rfl⟩
    simp only [bayesLinear_add_mk]
    refine bayesLinear_sound (bayesEquiv_iff_logDeriv_ae.mpr ⟨0, ?_⟩)
    filter_upwards [logDeriv_bayesMeasureAdd η ν, logDeriv_bayesMeasureAdd ν η] with θ h1 h2
    linarith
  neg_add_cancel a := by
    rcases bayesLinear_exists_rep a with ⟨η, rfl⟩
    rw [bayesLinear_neg_mk, bayesLinear_add_mk, BayesLinearSpace.zero_def]
    refine bayesLinear_sound (bayesEquiv_iff_logDeriv_ae.mpr ⟨0, ?_⟩)
    filter_upwards [logDeriv_bayesMeasureAdd (bayesMeasureSMul (-1) η) η,
      logDeriv_bayesMeasureSMul (-1) η, logDeriv_bayesMeasureSelf] with θ h1 h2 h0
    simp only [Pi.zero_apply] at h0
    linarith
  nsmul := fun n x ↦ (n : ℝ) • x
  nsmul_zero a := by
    rcases bayesLinear_exists_rep a with ⟨η, rfl⟩
    change ((0 : ℕ) : ℝ) • (Quotient.mk (bayesSetoid μ) η : BayesLinearSpace μ) = _
    rw [Nat.cast_zero, bayesLinear_smul_mk, BayesLinearSpace.zero_def]
    refine bayesLinear_sound (bayesEquiv_iff_logDeriv_ae.mpr ⟨0, ?_⟩)
    filter_upwards [logDeriv_bayesMeasureSMul (0 : ℝ) η, logDeriv_bayesMeasureSelf] with θ h1 h0
    simp only [zero_mul, Pi.zero_apply] at h1 h0
    linarith
  nsmul_succ n a := by
    rcases bayesLinear_exists_rep a with ⟨η, rfl⟩
    change ((n + 1 : ℕ) : ℝ) • (Quotient.mk (bayesSetoid μ) η : BayesLinearSpace μ) =
      (n : ℝ) • (Quotient.mk (bayesSetoid μ) η : BayesLinearSpace μ) +
        (Quotient.mk (bayesSetoid μ) η : BayesLinearSpace μ)
    rw [bayesLinear_smul_mk, bayesLinear_smul_mk, bayesLinear_add_mk]
    refine bayesLinear_sound (bayesEquiv_iff_logDeriv_ae.mpr ⟨0, ?_⟩)
    filter_upwards [logDeriv_bayesMeasureSMul ((n + 1 : ℕ) : ℝ) η,
      logDeriv_bayesMeasureAdd (bayesMeasureSMul (n : ℝ) η) η,
      logDeriv_bayesMeasureSMul (n : ℝ) η] with θ h1 h2 h3
    rw [h1, h2, h3]
    push_cast
    ring
  zsmul := fun z x ↦ (z : ℝ) • x
  zsmul_zero' a := by
    rcases bayesLinear_exists_rep a with ⟨η, rfl⟩
    change ((0 : ℤ) : ℝ) • (Quotient.mk (bayesSetoid μ) η : BayesLinearSpace μ) = _
    rw [Int.cast_zero, bayesLinear_smul_mk, BayesLinearSpace.zero_def]
    refine bayesLinear_sound (bayesEquiv_iff_logDeriv_ae.mpr ⟨0, ?_⟩)
    filter_upwards [logDeriv_bayesMeasureSMul (0 : ℝ) η, logDeriv_bayesMeasureSelf] with θ h1 h0
    simp only [zero_mul, Pi.zero_apply] at h1 h0
    linarith
  zsmul_succ' n a := by
    rcases bayesLinear_exists_rep a with ⟨η, rfl⟩
    change (Int.ofNat n.succ : ℝ) • (Quotient.mk (bayesSetoid μ) η : BayesLinearSpace μ) =
      ((n : ℤ) : ℝ) • (Quotient.mk (bayesSetoid μ) η : BayesLinearSpace μ) +
        (Quotient.mk (bayesSetoid μ) η : BayesLinearSpace μ)
    rw [Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_natCast,
      bayesLinear_smul_mk, bayesLinear_smul_mk, bayesLinear_add_mk]
    refine bayesLinear_sound (bayesEquiv_iff_logDeriv_ae.mpr ⟨0, ?_⟩)
    filter_upwards [logDeriv_bayesMeasureSMul ((n.succ : ℕ) : ℝ) η,
      logDeriv_bayesMeasureAdd (bayesMeasureSMul (n : ℝ) η) η,
      logDeriv_bayesMeasureSMul (n : ℝ) η] with θ h1 h2 h3
    simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] at h1 ⊢
    linarith
  zsmul_neg' n a := by
    rcases bayesLinear_exists_rep a with ⟨η, rfl⟩
    change (Int.negSucc n : ℝ) • (Quotient.mk (bayesSetoid μ) η : BayesLinearSpace μ) =
      -(((n.succ : ℕ) : ℝ) • (Quotient.mk (bayesSetoid μ) η : BayesLinearSpace μ))
    rw [Nat.succ_eq_add_one, bayesLinear_smul_mk, bayesLinear_smul_mk, bayesLinear_neg_mk]
    refine bayesLinear_sound (bayesEquiv_iff_logDeriv_ae.mpr ⟨0, ?_⟩)
    filter_upwards [logDeriv_bayesMeasureSMul (Int.negSucc n : ℝ) η,
      logDeriv_bayesMeasureSMul (-1 : ℝ) (bayesMeasureSMul ((n + 1 : ℕ) : ℝ) η),
      logDeriv_bayesMeasureSMul ((n + 1 : ℕ) : ℝ) η] with θ h1 h2 h3
    rw [h1, h2, h3, Int.cast_negSucc]
    ring
  sub_eq_add_neg _ _ := rfl

/-- Real module structure on `BayesLinearSpace μ` (van den Boogaart et al. 2010, Theorem 5). -/
instance {μ : Measure Θ} [SigmaFinite μ] : Module ℝ (BayesLinearSpace μ) where
  one_smul a := by
    rcases bayesLinear_exists_rep a with ⟨η, rfl⟩
    rw [bayesLinear_smul_mk]
    refine bayesLinear_sound (bayesEquiv_iff_logDeriv_ae.mpr ⟨0, ?_⟩)
    filter_upwards [logDeriv_bayesMeasureSMul 1 η] with θ h1
    linarith
  mul_smul α β a := by
    rcases bayesLinear_exists_rep a with ⟨η, rfl⟩
    simp only [bayesLinear_smul_mk]
    refine bayesLinear_sound (bayesEquiv_iff_logDeriv_ae.mpr ⟨0, ?_⟩)
    filter_upwards [logDeriv_bayesMeasureSMul (α * β) η,
      logDeriv_bayesMeasureSMul α (bayesMeasureSMul β η),
      logDeriv_bayesMeasureSMul β η] with θ h1 h2 h3
    rw [h1, h2, h3]; ring
  smul_zero α := by
    rw [BayesLinearSpace.zero_def, bayesLinear_smul_mk]
    refine bayesLinear_sound (bayesEquiv_iff_logDeriv_ae.mpr ⟨0, ?_⟩)
    filter_upwards [logDeriv_bayesMeasureSMul α (BayesMeasure.self μ),
      logDeriv_bayesMeasureSelf] with θ h1 h0
    simp only [Pi.zero_apply] at h0
    rw [h1, h0, mul_zero, add_zero]
  smul_add α a b := by
    rcases bayesLinear_exists_rep a with ⟨η, rfl⟩
    rcases bayesLinear_exists_rep b with ⟨ν, rfl⟩
    simp only [bayesLinear_smul_mk, bayesLinear_add_mk]
    refine bayesLinear_sound (bayesEquiv_iff_logDeriv_ae.mpr ⟨0, ?_⟩)
    filter_upwards [logDeriv_bayesMeasureSMul α (bayesMeasureAdd η ν),
      logDeriv_bayesMeasureAdd η ν,
      logDeriv_bayesMeasureAdd (bayesMeasureSMul α η) (bayesMeasureSMul α ν),
      logDeriv_bayesMeasureSMul α η, logDeriv_bayesMeasureSMul α ν] with θ h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5]
    ring
  add_smul α β a := by
    rcases bayesLinear_exists_rep a with ⟨η, rfl⟩
    simp only [bayesLinear_smul_mk, bayesLinear_add_mk]
    refine bayesLinear_sound (bayesEquiv_iff_logDeriv_ae.mpr ⟨0, ?_⟩)
    filter_upwards [logDeriv_bayesMeasureSMul (α + β) η,
      logDeriv_bayesMeasureAdd (bayesMeasureSMul α η) (bayesMeasureSMul β η),
      logDeriv_bayesMeasureSMul α η, logDeriv_bayesMeasureSMul β η] with θ h1 h2 h3 h4
    rw [h1, h2, h3, h4]; ring
  zero_smul a := by
    rcases bayesLinear_exists_rep a with ⟨η, rfl⟩
    rw [bayesLinear_smul_mk, BayesLinearSpace.zero_def]
    refine bayesLinear_sound (bayesEquiv_iff_logDeriv_ae.mpr ⟨0, ?_⟩)
    filter_upwards [logDeriv_bayesMeasureSMul 0 η, logDeriv_bayesMeasureSelf] with θ h1 h0
    simp only [zero_mul, Pi.zero_apply] at h1 h0
    linarith

/-- Addition in `BayesLinearSpace μ` multiplies positive densities almost everywhere. -/
theorem BayesLinearSpace.add_withDensity_ofReal {μ : Measure Θ} [SigmaFinite μ] {w₁ w₂ : Θ → ℝ}
    (hw₁ : AEMeasurable w₁ μ) (hp₁ : ∀ᵐ θ ∂μ, 0 < w₁ θ)
    (hw₂ : AEMeasurable w₂ μ) (hp₂ : ∀ᵐ θ ∂μ, 0 < w₂ θ) :
    (Quotient.mk (bayesSetoid μ) (BayesMeasure.ofWithDensityOfReal hw₁ hp₁) :
        BayesLinearSpace μ) +
      (Quotient.mk (bayesSetoid μ) (BayesMeasure.ofWithDensityOfReal hw₂ hp₂) :
        BayesLinearSpace μ) =
      (Quotient.mk (bayesSetoid μ) (BayesMeasure.ofWithDensityOfReal (hw₁.mul hw₂) (by
        filter_upwards [hp₁, hp₂] with θ h1 h2; exact mul_pos h1 h2)) : BayesLinearSpace μ) := by
  rw [bayesLinear_add_mk]
  refine bayesLinear_sound (bayesEquiv_iff_logDeriv_ae.mpr ⟨0, ?_⟩)
  filter_upwards [logDeriv_bayesMeasureAdd (BayesMeasure.ofWithDensityOfReal hw₁ hp₁)
      (BayesMeasure.ofWithDensityOfReal hw₂ hp₂),
    logDeriv_of_withDensity_ofReal hw₁ hp₁, logDeriv_of_withDensity_ofReal hw₂ hp₂,
    logDeriv_of_withDensity_ofReal (hw₁.mul hw₂)
      (by filter_upwards [hp₁, hp₂] with θ h1 h2; exact mul_pos h1 h2),
    hp₁, hp₂] with θ ha h1 h2 h12 p1 p2
  rw [ha, h1, h2, h12, Pi.mul_apply, Real.log_mul p1.ne' p2.ne', add_zero]

/-- Scalar multiplication in `BayesLinearSpace μ` raises positive densities to power `α`. -/
theorem BayesLinearSpace.smul_withDensity_ofReal {μ : Measure Θ} [SigmaFinite μ] (α : ℝ)
    {w : Θ → ℝ} (hw : AEMeasurable w μ) (hp : ∀ᵐ θ ∂μ, 0 < w θ) :
    α • (Quotient.mk (bayesSetoid μ) (BayesMeasure.ofWithDensityOfReal hw hp) :
        BayesLinearSpace μ) =
      (Quotient.mk (bayesSetoid μ) (BayesMeasure.ofWithDensityOfReal (hw.pow_const α) (by
        filter_upwards [hp] with θ h; exact Real.rpow_pos_of_pos h α)) : BayesLinearSpace μ) := by
  rw [bayesLinear_smul_mk]
  refine bayesLinear_sound (bayesEquiv_iff_logDeriv_ae.mpr ⟨0, ?_⟩)
  filter_upwards [logDeriv_bayesMeasureSMul α (BayesMeasure.ofWithDensityOfReal hw hp),
    logDeriv_of_withDensity_ofReal hw hp,
    logDeriv_of_withDensity_ofReal (hw.pow_const α)
      (by filter_upwards [hp] with θ h; exact Real.rpow_pos_of_pos h α),
    hp] with θ hs h1 h2 p1
  rw [hs, h1, h2, Real.log_rpow p1, add_zero]

/-- Scaling a positive density by a positive constant preserves its `BayesLinearSpace μ` class. -/
theorem BayesLinearSpace.mk_withDensity_const_mul {μ : Measure Θ} [SigmaFinite μ] {c : ℝ}
    (hc : 0 < c) {w : Θ → ℝ} (hw : AEMeasurable w μ) (hp : ∀ᵐ θ ∂μ, 0 < w θ) :
    (Quotient.mk (bayesSetoid μ)
        (BayesMeasure.ofWithDensityOfReal (hw.const_mul c) (by
          filter_upwards [hp] with θ h; exact mul_pos hc h)) : BayesLinearSpace μ) =
      (Quotient.mk (bayesSetoid μ) (BayesMeasure.ofWithDensityOfReal hw hp) :
        BayesLinearSpace μ) := by
  refine bayesLinear_sound (bayesEquiv_iff_logDeriv_ae.mpr ⟨Real.log c, ?_⟩)
  filter_upwards [logDeriv_of_withDensity_ofReal (hw.const_mul c)
      (by filter_upwards [hp] with θ h; exact mul_pos hc h),
    logDeriv_of_withDensity_ofReal hw hp, hp] with θ h1 h2 p1
  rw [h1, h2, Real.log_mul hc.ne' p1.ne', add_comm]

end BayesLinear

/-! ### 2. Centered Log-Ratio Transform and Bayes Hilbert Space $B^2(\mu)$ -/

section BayesHilbert

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Raw centered log-ratio (CLR) transform $\Psi_\mu(\eta) = \log p_{\eta, \mu} -
\mathbb{E}_\mu[\log p_{\eta, \mu}]$ on normalized averages over `μ`. -/
@[expose] def clrRaw (μ η : Measure Θ) (θ : Θ) : ℝ :=
  Real.log (η.rnDeriv μ θ).toReal - ⨍ x, Real.log (η.rnDeriv μ x).toReal ∂μ

/-- Definitional equation for `clrRaw`. -/
theorem clrRaw_def (μ η : Measure Θ) :
    clrRaw μ η = fun θ ↦
      Real.log (η.rnDeriv μ θ).toReal - ⨍ x, Real.log (η.rnDeriv μ x).toReal ∂μ := rfl

/-- Measurability of `clrRaw μ η`. -/
theorem measurable_clrRaw (μ η : Measure Θ) : Measurable (clrRaw μ η) :=
  (((Measure.measurable_rnDeriv _ _).ennreal_toReal).log).sub_const _

private lemma memLp_logDeriv_iff_of_bayesEquiv {μ : Measure Θ} [IsFiniteMeasure μ]
    {η ν : BayesMeasure μ} (h : BayesEquiv μ η ν) :
    MemLp (logDeriv μ η) 2 μ ↔ MemLp (logDeriv μ ν) 2 μ := by
  obtain ⟨d, hd⟩ := bayesEquiv_iff_logDeriv_ae.mp h
  have hconst : MemLp (fun _ : Θ ↦ d) 2 μ := memLp_const d
  constructor
  · intro hη
    have hsub := hη.sub hconst
    exact hsub.ae_eq (by filter_upwards [hd] with θ hθ; dsimp; linarith)
  · intro hν
    exact (hν.add hconst).ae_eq hd.symm

/-- Predicate asserting that an equivalence class in `BayesLinearSpace μ` has square-integrable
log-Radon–Nikodym derivative with respect to the finite base measure `μ`. -/
def MemBayesL2 (μ : Measure Θ) [IsFiniteMeasure μ] (b : BayesLinearSpace μ) : Prop :=
  Quotient.liftOn b (fun η ↦ MemLp (logDeriv μ η) 2 μ)
    (fun _ _ h ↦ propext (memLp_logDeriv_iff_of_bayesEquiv h))

/-- Characterization of `MemBayesL2` on a representative `BayesMeasure`. -/
theorem memBayesL2_mk_iff {μ : Measure Θ} [IsFiniteMeasure μ] (η : BayesMeasure μ) :
    MemBayesL2 μ (Quotient.mk (bayesSetoid μ) η) ↔
      MemLp (fun θ ↦ Real.log (η.toMeasure.rnDeriv μ θ).toReal) 2 μ := Iff.rfl

/-- Zero belongs to `MemBayesL2 μ`. -/
theorem memBayesL2_zero (μ : Measure Θ) [IsFiniteMeasure μ] :
    MemBayesL2 μ (0 : BayesLinearSpace μ) :=
  (MemLp.zero (p := 2) (μ := μ)).ae_eq logDeriv_bayesMeasureSelf.symm

/-- `MemBayesL2 μ` is closed under addition in `BayesLinearSpace μ`. -/
theorem memBayesL2_add {μ : Measure Θ} [IsFiniteMeasure μ] {a b : BayesLinearSpace μ}
    (ha : MemBayesL2 μ a) (hb : MemBayesL2 μ b) : MemBayesL2 μ (a + b) := by
  rcases bayesLinear_exists_rep a with ⟨η, rfl⟩
  rcases bayesLinear_exists_rep b with ⟨ν, rfl⟩
  rw [memBayesL2_mk_iff] at ha hb
  rw [bayesLinear_add_mk, memBayesL2_mk_iff]
  exact (ha.add hb).ae_eq (logDeriv_bayesMeasureAdd η ν).symm

/-- `MemBayesL2 μ` is closed under scalar multiplication in `BayesLinearSpace μ`. -/
theorem memBayesL2_smul {μ : Measure Θ} [IsFiniteMeasure μ] (α : ℝ) {a : BayesLinearSpace μ}
    (ha : MemBayesL2 μ a) : MemBayesL2 μ (α • a) := by
  rcases bayesLinear_exists_rep a with ⟨η, rfl⟩
  rw [memBayesL2_mk_iff] at ha
  rw [bayesLinear_smul_mk, memBayesL2_mk_iff]
  exact (ha.const_smul α).ae_eq (logDeriv_bayesMeasureSMul α η).symm

/-- `MemBayesL2` criterion for positive-density measures `of_withDensity_ofReal`. -/
theorem memBayesL2_of_withDensity_ofReal {μ : Measure Θ} [IsFiniteMeasure μ] {w : Θ → ℝ}
    (hwm : AEMeasurable w μ) (hwpos : ∀ᵐ θ ∂μ, 0 < w θ)
    (hwl2 : MemLp (fun θ ↦ Real.log (w θ)) 2 μ) :
    MemBayesL2 μ (Quotient.mk (bayesSetoid μ) (BayesMeasure.ofWithDensityOfReal hwm hwpos)) :=
  hwl2.ae_eq (logDeriv_of_withDensity_ofReal hwm hwpos).symm

/-- The Bayes Hilbert space $B^2(\mu)$ of equivalence classes in `BayesLinearSpace μ` with
square-integrable log-Radon–Nikodym derivative relative to the finite base measure `μ`. -/
@[ext]
structure BayesHilbertSpace (μ : Measure Θ) [IsFiniteMeasure μ] where
  /-- The underlying element of the Bayes linear space $B(\mu)$. -/
  toLinear : BayesLinearSpace μ
  /-- Square-integrability of the log-Radon–Nikodym derivative. -/
  memL2 : MemBayesL2 μ toLinear

instance {μ : Measure Θ} [IsFiniteMeasure μ] : Zero (BayesHilbertSpace μ) :=
  ⟨⟨0, memBayesL2_zero μ⟩⟩

instance {μ : Measure Θ} [IsFiniteMeasure μ] : Add (BayesHilbertSpace μ) :=
  ⟨fun x y ↦ ⟨x.toLinear + y.toLinear, memBayesL2_add x.memL2 y.memL2⟩⟩

instance {μ : Measure Θ} [IsFiniteMeasure μ] : SMul ℝ (BayesHilbertSpace μ) :=
  ⟨fun α x ↦ ⟨α • x.toLinear, memBayesL2_smul α x.memL2⟩⟩

instance {μ : Measure Θ} [IsFiniteMeasure μ] : Neg (BayesHilbertSpace μ) :=
  ⟨fun x ↦ (-1 : ℝ) • x⟩

instance {μ : Measure Θ} [IsFiniteMeasure μ] : Sub (BayesHilbertSpace μ) :=
  ⟨fun x y ↦ x + -y⟩

instance {μ : Measure Θ} [IsFiniteMeasure μ] : SMul ℕ (BayesHilbertSpace μ) :=
  ⟨fun n x ↦ (n : ℝ) • x⟩

instance {μ : Measure Θ} [IsFiniteMeasure μ] : SMul ℤ (BayesHilbertSpace μ) :=
  ⟨fun n x ↦ (n : ℝ) • x⟩

/-- Underlying linear class of zero in `BayesHilbertSpace μ`. -/
@[simp]
theorem BayesHilbertSpace.toLinear_zero {μ : Measure Θ} [IsFiniteMeasure μ] :
    (0 : BayesHilbertSpace μ).toLinear = 0 := rfl

/-- Underlying linear class of addition in `BayesHilbertSpace μ`. -/
@[simp]
theorem BayesHilbertSpace.toLinear_add {μ : Measure Θ} [IsFiniteMeasure μ]
    (x y : BayesHilbertSpace μ) :
    (x + y).toLinear = x.toLinear + y.toLinear := rfl

/-- Underlying linear class of negation in `BayesHilbertSpace μ`. -/
@[simp]
theorem BayesHilbertSpace.toLinear_neg {μ : Measure Θ} [IsFiniteMeasure μ]
    (x : BayesHilbertSpace μ) :
    (-x).toLinear = -x.toLinear := rfl

/-- Underlying linear class of subtraction in `BayesHilbertSpace μ`. -/
@[simp]
theorem BayesHilbertSpace.toLinear_sub {μ : Measure Θ} [IsFiniteMeasure μ]
    (x y : BayesHilbertSpace μ) :
    (x - y).toLinear = x.toLinear - y.toLinear := rfl

/-- Underlying linear class of natural-number scaling in `BayesHilbertSpace μ`. -/
@[simp]
theorem BayesHilbertSpace.toLinear_nsmul {μ : Measure Θ} [IsFiniteMeasure μ]
    (x : BayesHilbertSpace μ) (n : ℕ) : (n • x).toLinear = n • x.toLinear := rfl

/-- Underlying linear class of integer scaling in `BayesHilbertSpace μ`. -/
@[simp]
theorem BayesHilbertSpace.toLinear_zsmul {μ : Measure Θ} [IsFiniteMeasure μ]
    (x : BayesHilbertSpace μ) (n : ℤ) : (n • x).toLinear = n • x.toLinear := rfl

/-- Underlying linear class of real scalar multiplication in `BayesHilbertSpace μ`. -/
@[simp]
theorem BayesHilbertSpace.toLinear_smul {μ : Measure Θ} [IsFiniteMeasure μ] (α : ℝ)
    (x : BayesHilbertSpace μ) : (α • x).toLinear = α • x.toLinear := rfl

instance {μ : Measure Θ} [IsFiniteMeasure μ] : AddCommGroup (BayesHilbertSpace μ) :=
  Function.Injective.addCommGroup BayesHilbertSpace.toLinear
    (fun _ _ h ↦ BayesHilbertSpace.ext h)
    BayesHilbertSpace.toLinear_zero BayesHilbertSpace.toLinear_add
    BayesHilbertSpace.toLinear_neg BayesHilbertSpace.toLinear_sub
    BayesHilbertSpace.toLinear_nsmul BayesHilbertSpace.toLinear_zsmul

instance {μ : Measure Θ} [IsFiniteMeasure μ] : Module ℝ (BayesHilbertSpace μ) :=
  Function.Injective.module ℝ
    { toFun := BayesHilbertSpace.toLinear
      map_zero' := BayesHilbertSpace.toLinear_zero
      map_add' := BayesHilbertSpace.toLinear_add }
    (fun _ _ h ↦ BayesHilbertSpace.ext h) BayesHilbertSpace.toLinear_smul

/-- Construct a `BayesHilbertSpace μ` element from a positive density `w : Θ → ℝ` whose
logarithm lies in $L^2(\mu)$. -/
@[expose] def bayesHilbertSpaceWithDensityPos {μ : Measure Θ} [IsFiniteMeasure μ] {w : Θ → ℝ}
    (hwm : AEMeasurable w μ) (hwpos : ∀ᵐ θ ∂μ, 0 < w θ)
    (hwl2 : MemLp (fun θ ↦ Real.log (w θ)) 2 μ) : BayesHilbertSpace μ :=
  ⟨Quotient.mk (bayesSetoid μ) (BayesMeasure.ofWithDensityOfReal hwm hwpos),
    memBayesL2_of_withDensity_ofReal hwm hwpos hwl2⟩

/-- Underlying linear class of `bayesHilbertSpaceWithDensityPos`. -/
@[simp]
theorem bayesHilbertSpaceWithDensityPos_toLinear {μ : Measure Θ} [IsFiniteMeasure μ] {w : Θ → ℝ}
    (hwm : AEMeasurable w μ) (hwpos : ∀ᵐ θ ∂μ, 0 < w θ)
    (hwl2 : MemLp (fun θ ↦ Real.log (w θ)) 2 μ) :
    (bayesHilbertSpaceWithDensityPos hwm hwpos hwl2).toLinear =
      Quotient.mk (bayesSetoid μ) (BayesMeasure.ofWithDensityOfReal hwm hwpos) := by rfl

private lemma average_eq_inv_univ_mul_integral {f : Θ → ℝ} (μ : Measure Θ) :
    ⨍ x, f x ∂μ = (μ.real Set.univ)⁻¹ * ∫ x, f x ∂μ := by
  rw [MeasureTheory.average, integral_smul_measure, ENNReal.toReal_inv, measureReal_def,
    smul_eq_mul]

private lemma memLp_clrRaw {μ : Measure Θ} [IsFiniteMeasure μ] {η : BayesMeasure μ}
    (hη : MemLp (logDeriv μ η) 2 μ) : MemLp (clrRaw μ η.toMeasure) 2 μ := by
  have hsub : clrRaw μ η.toMeasure = logDeriv μ η - fun _ ↦ ⨍ x, logDeriv μ η x ∂μ := rfl
  rw [hsub]
  exact hη.sub (memLp_const _)

private lemma integral_clrRaw_eq_zero {μ : Measure Θ} [IsFiniteMeasure μ] {η : BayesMeasure μ} :
    ∫ θ, clrRaw μ η.toMeasure θ ∂μ = 0 :=
  integral_sub_average μ (logDeriv μ η)

private lemma clrRaw_ae_eq_of_bayesEquiv {μ : Measure Θ} [IsFiniteMeasure μ]
    {η ν : BayesMeasure μ} (hη : MemLp (logDeriv μ η) 2 μ) (h : BayesEquiv μ η ν) :
    clrRaw μ η.toMeasure =ᵐ[μ] clrRaw μ ν.toMeasure := by
  by_cases hμ0 : μ = 0
  · subst hμ0; simp [Filter.EventuallyEq]
  · have hμ_univ : μ.real Set.univ ≠ 0 := by
      intro hz
      exact hμ0 (Measure.measure_univ_eq_zero.mp ((measureReal_eq_zero_iff).mp hz))
    obtain ⟨d, hd⟩ := bayesEquiv_iff_logDeriv_ae.mp h
    have hν : MemLp (logDeriv μ ν) 2 μ := (memLp_logDeriv_iff_of_bayesEquiv h).mp hη
    have hint_ν : Integrable (logDeriv μ ν) μ := hν.integrable one_le_two
    have havg : ⨍ x, logDeriv μ η x ∂μ = ⨍ x, logDeriv μ ν x ∂μ + d := by
      rw [average_eq_inv_univ_mul_integral, integral_congr_ae hd,
        integral_add hint_ν (integrable_const d), integral_const, smul_eq_mul,
        mul_add, ← average_eq_inv_univ_mul_integral, ← mul_assoc, inv_mul_cancel₀ hμ_univ, one_mul]
    filter_upwards [hd] with θ hθ
    change logDeriv μ η θ - ⨍ x, logDeriv μ η x ∂μ = logDeriv μ ν θ - ⨍ x, logDeriv μ ν x ∂μ
    rw [hθ, havg]
    ring

private def clrToMeanZeroRaw {μ : Measure Θ} [IsFiniteMeasure μ] (η : BayesMeasure μ)
    (hη : MemLp (logDeriv μ η) 2 μ) : meanZeroLp ℝ μ :=
  ⟨(memLp_clrRaw hη).toLp (clrRaw μ η.toMeasure), by
    rw [mem_meanZeroLp_iff, integral_congr_ae (MemLp.coeFn_toLp (memLp_clrRaw hη))]
    exact integral_clrRaw_eq_zero⟩

private lemma clrToMeanZeroRaw_congr {μ : Measure Θ} [IsFiniteMeasure μ]
    {η ν : BayesMeasure μ} (hη : MemLp (logDeriv μ η) 2 μ) (hν : MemLp (logDeriv μ ν) 2 μ)
    (h : BayesEquiv μ η ν) : clrToMeanZeroRaw η hη = clrToMeanZeroRaw ν hν := by
  ext1
  rw [Lp.ext_iff]
  exact (MemLp.coeFn_toLp (memLp_clrRaw hη)).trans
    ((clrRaw_ae_eq_of_bayesEquiv hη h).trans (MemLp.coeFn_toLp (memLp_clrRaw hν)).symm)

private def clrToMeanZeroFun {μ : Measure Θ} [IsFiniteMeasure μ]
    (η : BayesHilbertSpace μ) : meanZeroLp ℝ μ :=
  Quotient.hrecOn (motive := fun b ↦ MemBayesL2 μ b → meanZeroLp ℝ μ) η.toLinear
    (fun e he ↦ clrToMeanZeroRaw e he)
    (fun {_e₁ _e₂} h ↦ Function.hfunext (propext (memLp_logDeriv_iff_of_bayesEquiv h))
      fun h₁ h₂ _ ↦ heq_of_eq (clrToMeanZeroRaw_congr h₁ h₂ h))
    η.memL2

private lemma clrToMeanZeroFun_mk {μ : Measure Θ} [IsFiniteMeasure μ] (e : BayesMeasure μ)
    (he : MemLp (logDeriv μ e) 2 μ) :
    clrToMeanZeroFun ⟨Quotient.mk (bayesSetoid μ) e, he⟩ = clrToMeanZeroRaw e he := rfl

private lemma clrToMeanZeroFun_add {μ : Measure Θ} [IsFiniteMeasure μ]
    (x y : BayesHilbertSpace μ) :
    clrToMeanZeroFun (x + y) = clrToMeanZeroFun x + clrToMeanZeroFun y := by
  rcases x with ⟨bx, hx⟩
  rcases y with ⟨by_, hy⟩
  rcases bayesLinear_exists_rep bx with ⟨ex, rfl⟩
  rcases bayesLinear_exists_rep by_ with ⟨ey, rfl⟩
  have hx' : MemLp (logDeriv μ ex) 2 μ := hx
  have hy' : MemLp (logDeriv μ ey) 2 μ := hy
  have hadd_mem : MemLp (logDeriv μ (bayesMeasureAdd ex ey)) 2 μ := memBayesL2_add hx hy
  change clrToMeanZeroFun
      (⟨Quotient.mk (bayesSetoid μ) ex, hx'⟩ + ⟨Quotient.mk (bayesSetoid μ) ey, hy'⟩) =
    clrToMeanZeroFun ⟨Quotient.mk (bayesSetoid μ) ex, hx'⟩ +
      clrToMeanZeroFun ⟨Quotient.mk (bayesSetoid μ) ey, hy'⟩
  have hsum :
      (⟨Quotient.mk (bayesSetoid μ) ex, hx'⟩ + ⟨Quotient.mk (bayesSetoid μ) ey, hy'⟩ :
        BayesHilbertSpace μ) =
        ⟨Quotient.mk (bayesSetoid μ) (bayesMeasureAdd ex ey), hadd_mem⟩ :=
    BayesHilbertSpace.ext (bayesLinear_add_mk ex ey)
  rw [hsum, clrToMeanZeroFun_mk, clrToMeanZeroFun_mk, clrToMeanZeroFun_mk]
  ext1
  rw [Lp.ext_iff]
  have h1 := MemLp.coeFn_toLp (memLp_clrRaw hadd_mem)
  have h2 := MemLp.coeFn_toLp (memLp_clrRaw hx')
  have h3 := MemLp.coeFn_toLp (memLp_clrRaw hy')
  have hadd_lp : ((clrToMeanZeroRaw ex hx' + clrToMeanZeroRaw ey hy' : meanZeroLp ℝ μ) :
      Lp ℝ 2 μ) = (clrToMeanZeroRaw ex hx' : Lp ℝ 2 μ) + (clrToMeanZeroRaw ey hy' : Lp ℝ 2 μ) :=
    rfl
  rw [hadd_lp]
  have hadd_fn := Lp.coeFn_add (clrToMeanZeroRaw ex hx' : Lp ℝ 2 μ)
    (clrToMeanZeroRaw ey hy' : Lp ℝ 2 μ)
  have havg : ⨍ θ, logDeriv μ (bayesMeasureAdd ex ey) θ ∂μ =
      ⨍ θ, logDeriv μ ex θ ∂μ + ⨍ θ, logDeriv μ ey θ ∂μ := by
    rw [average_eq_inv_univ_mul_integral, integral_congr_ae (logDeriv_bayesMeasureAdd ex ey),
      integral_add (hx'.integrable one_le_two) (hy'.integrable one_le_two), mul_add,
      ← average_eq_inv_univ_mul_integral, ← average_eq_inv_univ_mul_integral]
  filter_upwards [h1, h2, h3, hadd_fn, logDeriv_bayesMeasureAdd ex ey] with θ ha hb hc hd heq
  rw [hd, Pi.add_apply]
  dsimp only [clrToMeanZeroRaw]
  rw [ha, hb, hc]
  change (logDeriv μ (bayesMeasureAdd ex ey) θ - ⨍ t, logDeriv μ (bayesMeasureAdd ex ey) t ∂μ) =
    (logDeriv μ ex θ - ⨍ t, logDeriv μ ex t ∂μ) + (logDeriv μ ey θ - ⨍ t, logDeriv μ ey t ∂μ)
  rw [heq, havg]
  ring

private lemma clrToMeanZeroFun_smul {μ : Measure Θ} [IsFiniteMeasure μ] (α : ℝ)
    (x : BayesHilbertSpace μ) :
    clrToMeanZeroFun (α • x) = α • clrToMeanZeroFun x := by
  rcases x with ⟨bx, hx⟩
  rcases bayesLinear_exists_rep bx with ⟨ex, rfl⟩
  have hx' : MemLp (logDeriv μ ex) 2 μ := hx
  have hsmul_mem : MemLp (logDeriv μ (bayesMeasureSMul α ex)) 2 μ := memBayesL2_smul α hx
  change clrToMeanZeroFun (α • (⟨Quotient.mk (bayesSetoid μ) ex, hx'⟩ : BayesHilbertSpace μ)) =
    α • clrToMeanZeroFun ⟨Quotient.mk (bayesSetoid μ) ex, hx'⟩
  have hsmul_eq :
      (α • (⟨Quotient.mk (bayesSetoid μ) ex, hx'⟩ : BayesHilbertSpace μ)) =
        ⟨Quotient.mk (bayesSetoid μ) (bayesMeasureSMul α ex), hsmul_mem⟩ :=
    BayesHilbertSpace.ext (bayesLinear_smul_mk α ex)
  rw [hsmul_eq, clrToMeanZeroFun_mk, clrToMeanZeroFun_mk]
  ext1
  rw [Lp.ext_iff]
  have h1 := MemLp.coeFn_toLp (memLp_clrRaw hsmul_mem)
  have h2 := MemLp.coeFn_toLp (memLp_clrRaw hx')
  have hsmul_lp : ((α • clrToMeanZeroRaw ex hx' : meanZeroLp ℝ μ) : Lp ℝ 2 μ) =
      α • (clrToMeanZeroRaw ex hx' : Lp ℝ 2 μ) := rfl
  rw [hsmul_lp]
  have hsmul_fn := Lp.coeFn_smul α (clrToMeanZeroRaw ex hx' : Lp ℝ 2 μ)
  have havg : ⨍ θ, logDeriv μ (bayesMeasureSMul α ex) θ ∂μ =
      α * ⨍ θ, logDeriv μ ex θ ∂μ := by
    rw [average_eq_inv_univ_mul_integral, integral_congr_ae (logDeriv_bayesMeasureSMul α ex),
      integral_const_mul, mul_left_comm, ← average_eq_inv_univ_mul_integral]
  filter_upwards [h1, h2, hsmul_fn, logDeriv_bayesMeasureSMul α ex] with θ ha hb hc heq
  rw [hc, Pi.smul_apply]
  dsimp only [clrToMeanZeroRaw]
  rw [ha, hb]
  change (logDeriv μ (bayesMeasureSMul α ex) θ - ⨍ t, logDeriv μ (bayesMeasureSMul α ex) t ∂μ) =
    α • (logDeriv μ ex θ - ⨍ t, logDeriv μ ex t ∂μ)
  rw [heq, havg, smul_eq_mul]
  ring

private lemma clrToMeanZeroFun_zero {μ : Measure Θ} [IsFiniteMeasure μ] :
    clrToMeanZeroFun (0 : BayesHilbertSpace μ) = 0 := by
  have h0 : (0 : BayesHilbertSpace μ) = (0 : ℝ) • (0 : BayesHilbertSpace μ) := (zero_smul ℝ _).symm
  rw [h0, clrToMeanZeroFun_smul, zero_smul]

private def ofMeanZeroFun {μ : Measure Θ} [IsFiniteMeasure μ] (f : meanZeroLp ℝ μ) :
    BayesHilbertSpace μ :=
  bayesHilbertSpaceWithDensityPos
    (Lp.aestronglyMeasurable (f : Lp ℝ 2 μ)).aemeasurable.exp
    (Filter.Eventually.of_forall fun _ ↦ Real.exp_pos _)
    ((Lp.memLp (f : Lp ℝ 2 μ)).ae_eq (by filter_upwards with θ; rw [Real.log_exp]))

private lemma ofMeanZeroFun_add {μ : Measure Θ} [IsFiniteMeasure μ] (f g : meanZeroLp ℝ μ) :
    ofMeanZeroFun (f + g) = ofMeanZeroFun f + ofMeanZeroFun g := by
  ext1
  change (Quotient.mk (bayesSetoid μ) _ : BayesLinearSpace μ) =
    (Quotient.mk (bayesSetoid μ) _ : BayesLinearSpace μ) +
      (Quotient.mk (bayesSetoid μ) _ : BayesLinearSpace μ)
  rw [BayesLinearSpace.add_withDensity_ofReal]
  refine bayesLinear_sound (bayesEquiv_iff_logDeriv_ae.mpr ⟨0, ?_⟩)
  have hfg := Lp.coeFn_add (f : Lp ℝ 2 μ) (g : Lp ℝ 2 μ)
  filter_upwards [logDeriv_of_withDensity_ofReal
      (Lp.aestronglyMeasurable ((f + g : meanZeroLp ℝ μ) : Lp ℝ 2 μ)).aemeasurable.exp
      (Filter.Eventually.of_forall fun _ ↦ Real.exp_pos _),
    logDeriv_of_withDensity_ofReal
      ((Lp.aestronglyMeasurable (f : Lp ℝ 2 μ)).aemeasurable.exp.mul
        (Lp.aestronglyMeasurable (g : Lp ℝ 2 μ)).aemeasurable.exp)
      (Filter.Eventually.of_forall fun _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _)),
    hfg] with θ h1 h2 h3
  rw [h1, h2, Real.log_exp, Pi.mul_apply,
    Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp, add_zero]
  exact h3

private lemma ofMeanZeroFun_smul {μ : Measure Θ} [IsFiniteMeasure μ] (α : ℝ)
    (f : meanZeroLp ℝ μ) : ofMeanZeroFun (α • f) = α • ofMeanZeroFun f := by
  ext1
  change (Quotient.mk (bayesSetoid μ) _ : BayesLinearSpace μ) =
    α • (Quotient.mk (bayesSetoid μ) _ : BayesLinearSpace μ)
  rw [BayesLinearSpace.smul_withDensity_ofReal]
  refine bayesLinear_sound (bayesEquiv_iff_logDeriv_ae.mpr ⟨0, ?_⟩)
  have hsf := Lp.coeFn_smul α (f : Lp ℝ 2 μ)
  filter_upwards [logDeriv_of_withDensity_ofReal
      (Lp.aestronglyMeasurable ((α • f : meanZeroLp ℝ μ) : Lp ℝ 2 μ)).aemeasurable.exp
      (Filter.Eventually.of_forall fun _ ↦ Real.exp_pos _),
    logDeriv_of_withDensity_ofReal
      ((Lp.aestronglyMeasurable (f : Lp ℝ 2 μ)).aemeasurable.exp.pow_const α)
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_pos_of_pos (Real.exp_pos _) α),
    hsf] with θ h1 h2 h3
  rw [h1, h2, Real.log_exp, Real.log_rpow (Real.exp_pos _), Real.log_exp, add_zero]
  exact h3

private lemma clrToMeanZeroFun_ofMeanZeroFun {μ : Measure Θ} [IsFiniteMeasure μ]
    (f : meanZeroLp ℝ μ) : clrToMeanZeroFun (ofMeanZeroFun f) = f := by
  have he : MemLp (logDeriv μ (BayesMeasure.ofWithDensityOfReal
      (Lp.aestronglyMeasurable (f : Lp ℝ 2 μ)).aemeasurable.exp
      (Filter.Eventually.of_forall fun _ ↦ Real.exp_pos _))) 2 μ :=
    memBayesL2_of_withDensity_ofReal _ _
      ((Lp.memLp (f : Lp ℝ 2 μ)).ae_eq (by filter_upwards with θ; rw [Real.log_exp]))
  change clrToMeanZeroFun ⟨Quotient.mk (bayesSetoid μ) _, he⟩ = f
  rw [clrToMeanZeroFun_mk]
  ext1
  rw [Lp.ext_iff]
  have hf_int : ∫ x, (f : Lp ℝ 2 μ) x ∂μ = 0 := (mem_meanZeroLp_iff ℝ μ).mp f.property
  have hlog := logDeriv_of_withDensity_ofReal
    (Lp.aestronglyMeasurable (f : Lp ℝ 2 μ)).aemeasurable.exp
    (Filter.Eventually.of_forall fun _ ↦ Real.exp_pos _)
  have havg : ⨍ x, logDeriv μ (BayesMeasure.ofWithDensityOfReal
      (Lp.aestronglyMeasurable (f : Lp ℝ 2 μ)).aemeasurable.exp
      (Filter.Eventually.of_forall fun _ ↦ Real.exp_pos _)) x ∂μ = 0 := by
    rw [average_eq_inv_univ_mul_integral, integral_congr_ae hlog]
    simp_rw [Real.log_exp]
    rw [hf_int, mul_zero]
  have hcoe := MemLp.coeFn_toLp (memLp_clrRaw he)
  filter_upwards [hcoe, hlog] with θ hc hl
  dsimp only [clrToMeanZeroRaw]
  rw [hc, clrRaw]
  have hl' :
      Real.log ((BayesMeasure.ofWithDensityOfReal
        (Lp.aestronglyMeasurable (f : Lp ℝ 2 μ)).aemeasurable.exp
        (Filter.Eventually.of_forall fun _ ↦ Real.exp_pos _)).toMeasure.rnDeriv μ θ).toReal =
        (f : Lp ℝ 2 μ) θ := by
    simpa [logDeriv] using hl
  have havg' :
      ⨍ x, Real.log ((BayesMeasure.ofWithDensityOfReal
        (Lp.aestronglyMeasurable (f : Lp ℝ 2 μ)).aemeasurable.exp
        (Filter.Eventually.of_forall fun _ ↦ Real.exp_pos _)).toMeasure.rnDeriv μ x).toReal ∂μ =
        0 := havg
  rw [hl', havg', sub_zero]

private lemma ofMeanZeroFun_clrToMeanZeroFun {μ : Measure Θ} [IsFiniteMeasure μ]
    (η : BayesHilbertSpace μ) : ofMeanZeroFun (clrToMeanZeroFun η) = η := by
  rcases η with ⟨b, hb⟩
  rcases bayesLinear_exists_rep b with ⟨e, rfl⟩
  have hb' : MemLp (logDeriv μ e) 2 μ := hb
  change ofMeanZeroFun (clrToMeanZeroFun ⟨Quotient.mk (bayesSetoid μ) e, hb'⟩) =
    ⟨Quotient.mk (bayesSetoid μ) e, hb'⟩
  rw [clrToMeanZeroFun_mk]
  ext1
  change (Quotient.mk (bayesSetoid μ) _ : BayesLinearSpace μ) =
    (Quotient.mk (bayesSetoid μ) e : BayesLinearSpace μ)
  refine bayesLinear_sound (bayesEquiv_iff_logDeriv_ae.mpr ⟨-(⨍ x, logDeriv μ e x ∂μ), ?_⟩)
  have hcoe := MemLp.coeFn_toLp (memLp_clrRaw hb')
  have hlog := logDeriv_of_withDensity_ofReal
    (Lp.aestronglyMeasurable
      ((clrToMeanZeroRaw e hb' : meanZeroLp ℝ μ) : Lp ℝ 2 μ)).aemeasurable.exp
    (Filter.Eventually.of_forall fun _ ↦ Real.exp_pos _)
  filter_upwards [hlog, hcoe] with θ h1 h2
  rw [h1, Real.log_exp]
  change ((clrToMeanZeroRaw e hb' : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ = clrRaw μ e.toMeasure θ at h2
  rw [h2]
  change logDeriv μ e θ - ⨍ x, logDeriv μ e x ∂μ = logDeriv μ e θ + -(⨍ x, logDeriv μ e x ∂μ)
  ring

private lemma clrToMeanZeroFun_injective {μ : Measure Θ} [IsFiniteMeasure μ] :
    Function.Injective (clrToMeanZeroFun (μ := μ)) := by
  intro x y h
  have := congrArg (ofMeanZeroFun (μ := μ)) h
  simpa only [ofMeanZeroFun_clrToMeanZeroFun] using this

/-- Core inner product structure on `BayesHilbertSpace μ` induced by the CLR map. -/
@[instance_reducible]
def BayesHilbertSpace.instInnerProductSpaceCore (μ : Measure Θ) [IsFiniteMeasure μ] :
    InnerProductSpace.Core ℝ (BayesHilbertSpace μ) where
  inner x y := ⟪clrToMeanZeroFun x, clrToMeanZeroFun y⟫_ℝ
  conj_inner_symm x y := by
    simp only [starRingEnd_apply, star_trivial]
    exact real_inner_comm _ _
  re_inner_nonneg x := by
    simp only [RCLike.re_to_real]
    exact real_inner_self_nonneg
  definite x hx :=
    clrToMeanZeroFun_injective ((inner_self_eq_zero.mp hx).trans clrToMeanZeroFun_zero.symm)
  add_left x y z := by
    rw [clrToMeanZeroFun_add, inner_add_left]
  smul_left x y α := by
    simp only [RCLike.conj_to_real]
    rw [clrToMeanZeroFun_smul]
    exact real_inner_smul_left (clrToMeanZeroFun x) (clrToMeanZeroFun y) α

noncomputable instance instNormedAddCommGroupBayesHilbertSpace (μ : Measure Θ)
    [IsFiniteMeasure μ] : NormedAddCommGroup (BayesHilbertSpace μ) :=
  (BayesHilbertSpace.instInnerProductSpaceCore μ).toNormedAddCommGroup

noncomputable instance instInnerProductSpaceBayesHilbertSpace (μ : Measure Θ)
    [IsFiniteMeasure μ] : InnerProductSpace ℝ (BayesHilbertSpace μ) :=
  InnerProductSpace.ofCore (BayesHilbertSpace.instInnerProductSpaceCore μ).toCore

/-- Coercion of `toLinear` as an `ℝ`-linear map `BayesHilbertSpace μ →ₗ[ℝ] BayesLinearSpace μ`. -/
def BayesHilbertSpace.toLinearMap (μ : Measure Θ) [IsFiniteMeasure μ] :
    BayesHilbertSpace μ →ₗ[ℝ] BayesLinearSpace μ where
  toFun := BayesHilbertSpace.toLinear
  map_add' := BayesHilbertSpace.toLinear_add
  map_smul' := BayesHilbertSpace.toLinear_smul

/-- The centered log-ratio (CLR) linear map from `BayesHilbertSpace μ` to `meanZeroLp ℝ μ`. -/
def clrLinearMap (μ : Measure Θ) [IsFiniteMeasure μ] :
    BayesHilbertSpace μ →ₗ[ℝ] meanZeroLp ℝ μ where
  toFun := clrToMeanZeroFun
  map_add' := clrToMeanZeroFun_add
  map_smul' := clrToMeanZeroFun_smul

/-- Inverse CLR map sending a mean-zero $L^2(\mu)$ function $f \in L^2_0(\mu)$ to the class of
$\exp(f)\,\mu$ in `BayesHilbertSpace μ`. -/
def ofMeanZeroLp (μ : Measure Θ) [IsFiniteMeasure μ] :
    meanZeroLp ℝ μ →ₗ[ℝ] BayesHilbertSpace μ where
  toFun := ofMeanZeroFun
  map_add' := ofMeanZeroFun_add
  map_smul' := ofMeanZeroFun_smul

private lemma bayesHilbertSpace_inner_eq_aux {μ : Measure Θ} [IsFiniteMeasure μ]
    (η ν : BayesHilbertSpace μ) :
    ⟪η, ν⟫_ℝ = ⟪clrLinearMap μ η, clrLinearMap μ ν⟫_ℝ := rfl

/-- Explicit formula for the inner product on `BayesHilbertSpace μ`. -/
theorem bayesHilbertSpace_inner_eq {μ : Measure Θ} [IsFiniteMeasure μ]
    (η ν : BayesHilbertSpace μ) :
    ⟪η, ν⟫_ℝ = ⟪clrLinearMap μ η, clrLinearMap μ ν⟫_ℝ :=
  bayesHilbertSpace_inner_eq_aux η ν

/-- Explicit formula for the norm on `BayesHilbertSpace μ`. -/
theorem bayesHilbertSpace_norm_eq {μ : Measure Θ} [IsFiniteMeasure μ] (η : BayesHilbertSpace μ) :
    ‖η‖ = ‖clrLinearMap μ η‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, bayesHilbertSpace_inner_eq]

/-- The CLR linear isometry `clrLp μ : BayesHilbertSpace μ →ₗᵢ[ℝ] meanZeroLp ℝ μ`. -/
def clrLp (μ : Measure Θ) [IsFiniteMeasure μ] :
    BayesHilbertSpace μ →ₗᵢ[ℝ] meanZeroLp ℝ μ where
  toLinearMap := clrLinearMap μ
  norm_map' η := (bayesHilbertSpace_norm_eq η).symm

/-- Isometric isomorphism `B²(μ) ≃ₗᵢ[ℝ] L²₀(μ)` via the centered log-ratio transform
(van den Boogaart et al. 2014, Theorem 1). -/
def clrEquiv (μ : Measure Θ) [IsFiniteMeasure μ] :
    BayesHilbertSpace μ ≃ₗᵢ[ℝ] meanZeroLp ℝ μ where
  toLinearEquiv := LinearEquiv.ofLinearMap (clrLinearMap μ) (ofMeanZeroLp μ)
    (LinearMap.ext clrToMeanZeroFun_ofMeanZeroFun)
    (LinearMap.ext ofMeanZeroFun_clrToMeanZeroFun)
  norm_map' η := (bayesHilbertSpace_norm_eq η).symm

private lemma coe_clrEquiv_aux {μ : Measure Θ} [IsFiniteMeasure μ] (η : BayesHilbertSpace μ) :
    clrEquiv μ η = clrLp μ η := rfl

/-- Coercion of `clrEquiv μ` equals `clrLp μ`. -/
@[simp]
theorem coe_clrEquiv (μ : Measure Θ) [IsFiniteMeasure μ] (η : BayesHilbertSpace μ) :
    clrEquiv μ η = clrLp μ η :=
  coe_clrEquiv_aux η

private lemma clrEquiv_symm_apply_aux {μ : Measure Θ} [IsFiniteMeasure μ] (f : meanZeroLp ℝ μ) :
    (clrEquiv μ).symm f = ofMeanZeroLp μ f := rfl

/-- Symmetry evaluation of `clrEquiv μ` equals `ofMeanZeroLp μ`. -/
@[simp]
theorem clrEquiv_symm_apply (μ : Measure Θ) [IsFiniteMeasure μ] (f : meanZeroLp ℝ μ) :
    (clrEquiv μ).symm f = ofMeanZeroLp μ f :=
  clrEquiv_symm_apply_aux f

/-- Almost-everywhere evaluation of `clrEquiv μ` on a representing `BayesMeasure μ` matches
`clrRaw μ e.toMeasure`. -/
theorem clrEquiv_apply_ae {μ : Measure Θ} [IsFiniteMeasure μ] (e : BayesMeasure μ)
    (he : MemBayesL2 μ (Quotient.mk (bayesSetoid μ) e)) :
    ((clrEquiv μ ⟨Quotient.mk (bayesSetoid μ) e, he⟩ : meanZeroLp ℝ μ) : Lp ℝ 2 μ) =ᵐ[μ]
      clrRaw μ e.toMeasure := by
  have he' : MemLp (logDeriv μ e) 2 μ := he
  change (clrToMeanZeroRaw e he' : Lp ℝ 2 μ) =ᵐ[μ] clrRaw μ e.toMeasure
  exact MemLp.coeFn_toLp (memLp_clrRaw he')

/-- Almost-everywhere evaluation of `clrEquiv μ` for a positive-density element
`bayesHilbertSpaceWithDensityPos`. -/
theorem clrEquiv_withDensity_pos_ae {μ : Measure Θ} [IsFiniteMeasure μ] {w : Θ → ℝ}
    (hwm : AEMeasurable w μ) (hwpos : ∀ᵐ θ ∂μ, 0 < w θ)
    (hwl2 : MemLp (fun θ ↦ Real.log (w θ)) 2 μ) :
    ((clrEquiv μ (bayesHilbertSpaceWithDensityPos hwm hwpos hwl2) : meanZeroLp ℝ μ) :
        Lp ℝ 2 μ) =ᵐ[μ]
      fun θ ↦ Real.log (w θ) - ⨍ x, Real.log (w x) ∂μ := by
  have hmem := memBayesL2_of_withDensity_ofReal hwm hwpos hwl2
  have hae := clrEquiv_apply_ae (BayesMeasure.ofWithDensityOfReal hwm hwpos) hmem
  have hlog := logDeriv_of_withDensity_ofReal hwm hwpos
  have havg : ⨍ x, Real.log ((BayesMeasure.ofWithDensityOfReal hwm hwpos).toMeasure.rnDeriv
      μ x).toReal ∂μ = ⨍ x, Real.log (w x) ∂μ := by
    rw [average_eq_inv_univ_mul_integral]
    have hlog' : (fun x ↦ Real.log
        ((BayesMeasure.ofWithDensityOfReal hwm hwpos).toMeasure.rnDeriv μ x).toReal) =ᵐ[μ]
        fun x ↦ Real.log (w x) := hlog
    rw [integral_congr_ae hlog', ← average_eq_inv_univ_mul_integral]
  have hsub : bayesHilbertSpaceWithDensityPos hwm hwpos hwl2 =
      ⟨Quotient.mk (bayesSetoid μ) (BayesMeasure.ofWithDensityOfReal hwm hwpos), hmem⟩ :=
    BayesHilbertSpace.ext (bayesHilbertSpaceWithDensityPos_toLinear hwm hwpos hwl2)
  rw [hsub]
  filter_upwards [hae, hlog] with θ h1 h2
  rw [h1, clrRaw, havg]
  change logDeriv μ (BayesMeasure.ofWithDensityOfReal hwm hwpos) θ -
    ⨍ x, Real.log (w x) ∂μ = _ at *
  rw [h2]

/-- Completeness of `BayesHilbertSpace μ` for every finite base measure `μ`
(van den Boogaart et al. 2014, Theorem 1). -/
instance completeSpace_bayesHilbertSpace (μ : Measure Θ) [IsFiniteMeasure μ] :
    CompleteSpace (BayesHilbertSpace μ) := by
  have hcomp : CompleteSpace (meanZeroLp ℝ μ) :=
    (isClosed_meanZeroLp (𝕜 := ℝ) (ν := μ)).completeSpace_coe
  exact (clrEquiv μ).toIsometryEquiv.completeSpace_iff.mpr hcomp

/-- Radon–Nikodym density recovery: if a probability measure `η₀` represents
`η : BayesHilbertSpace μ`, then $\exp(\Psi_\mu(\eta))$ is `μ`-integrable and
`dη₀/dμ =ᵐ[μ] (∫ x, exp (Ψ_μ(η) x) ∂μ)⁻¹ * exp (Ψ_μ(η))`. -/
theorem clrEquiv_rnDeriv_eq_exp {μ : Measure Θ} [IsFiniteMeasure μ]
    {η : BayesHilbertSpace μ} {η₀ : BayesMeasure μ} [IsProbabilityMeasure η₀.toMeasure]
    (hrep : Quotient.mk (bayesSetoid μ) η₀ = η.toLinear) :
    Integrable (fun θ ↦ Real.exp (((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ)) μ ∧
      η₀.toMeasure.rnDeriv μ =ᵐ[μ] fun θ ↦ ENNReal.ofReal
        ((∫ x, Real.exp (((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) x) ∂μ)⁻¹ *
          Real.exp (((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ)) := by
  have he : MemBayesL2 μ (Quotient.mk (bayesSetoid μ) η₀) := by rw [hrep]; exact η.memL2
  have hη_eq : η = ⟨Quotient.mk (bayesSetoid μ) η₀, he⟩ := BayesHilbertSpace.ext hrep.symm
  have hclr := clrEquiv_apply_ae η₀ he
  rw [← hη_eq] at hclr
  set c : ℝ := ⨍ x, Real.log (η₀.toMeasure.rnDeriv μ x).toReal ∂μ
  have hrn_eq : ∀ᵐ θ ∂μ, (η₀.toMeasure.rnDeriv μ θ).toReal =
      Real.exp c * Real.exp (((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ) := by
    filter_upwards [hclr, rnDeriv_toReal_pos_ae η₀] with θ hθ hpos
    rw [hθ, clrRaw, ← Real.exp_add, show c + (Real.log (η₀.toMeasure.rnDeriv μ θ).toReal - c) =
      Real.log (η₀.toMeasure.rnDeriv μ θ).toReal by ring, Real.exp_log hpos]
  have hrn_int : Integrable (fun θ ↦ (η₀.toMeasure.rnDeriv μ θ).toReal) μ :=
    integrableOn_univ.mp
      (Measure.integrableOn_toReal_rnDeriv (measure_ne_top η₀.toMeasure Set.univ))
  have hexp_int : Integrable
      (fun θ ↦ Real.exp (((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ)) μ := by
    have hmul : Integrable (fun θ ↦ (Real.exp c)⁻¹ * (η₀.toMeasure.rnDeriv μ θ).toReal) μ :=
      hrn_int.const_mul _
    refine hmul.congr ?_
    filter_upwards [hrn_eq] with θ hθ
    rw [hθ, ← mul_assoc, inv_mul_cancel₀ (Real.exp_pos c).ne', one_mul]
  have hint_val : ∫ θ, (η₀.toMeasure.rnDeriv μ θ).toReal ∂μ = 1 := by
    rw [Measure.integral_toReal_rnDeriv η₀.ac_base, probReal_univ]
  have hexp_sum : Real.exp c *
      ∫ θ, Real.exp (((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ) ∂μ = 1 := by
    rw [← integral_const_mul, ← integral_congr_ae hrn_eq, hint_val]
  have hc_eq : Real.exp c =
      (∫ θ, Real.exp (((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) θ) ∂μ)⁻¹ :=
    eq_inv_of_mul_eq_one_left hexp_sum
  refine ⟨hexp_int, ?_⟩
  filter_upwards [hrn_eq, rnDeriv_lt_top_ae η₀] with θ hθ htop
  rw [← ENNReal.ofReal_toReal htop.ne, hθ, hc_eq]

end BayesHilbert

/-! ### 3. Nontrivial Discrete and Continuous Witnesses -/

section Witnesses

/-- **Nontrivial discrete Bayes Hilbert space witness**: on `Bool` with uniform probability base
measure, tilting `true` vs `false` by `exp (1)` vs `exp (-1)` produces a non-zero element of
`BayesHilbertSpace` whose CLR is `±1` and whose Hilbert norm equals `1`. -/
theorem exists_nontrivial_bool_bayesHilbertSpace_witness :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (η : BayesHilbertSpace μ),
      η ≠ 0 ∧ ‖η‖ = 1 := by
  let μ : Measure Bool :=
    (((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true) +
    (((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false)
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
      ← ENNReal.coe_add]
    norm_num⟩
  let w : Bool → ℝ := fun b ↦ if b then Real.exp 1 else Real.exp (-1)
  have hwm : AEMeasurable w μ := (Measurable.of_discrete).aemeasurable
  have hwpos : ∀ᵐ b ∂μ, 0 < w b := Filter.Eventually.of_forall fun b ↦ by
    cases b <;> simp [w, Real.exp_pos]
  have hwl2 : MemLp (fun b ↦ Real.log (w b)) 2 μ :=
    MemLp.of_bound (Measurable.of_discrete).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun b ↦ by cases b <;> simp [w])
  let η : BayesHilbertSpace μ := bayesHilbertSpaceWithDensityPos hwm hwpos hwl2
  have hclr := clrEquiv_withDensity_pos_ae hwm hwpos hwl2
  have havg : ⨍ b, Real.log (w b) ∂μ = 0 := by
    have : IsFiniteMeasure (((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true) :=
      ⟨by simp [smul_apply]⟩
    have : IsFiniteMeasure (((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false) :=
      ⟨by simp [smul_apply]⟩
    rw [average_eq_inv_univ_mul_integral, probReal_univ, inv_one, one_mul,
      integral_add_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    · simp [w]
    all_goals exact Integrable.of_finite
  have hnorm_sq : ‖η‖ ^ 2 = 1 := by
    rw [← (clrEquiv μ).norm_map η]
    change ‖((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ)‖ ^ 2 = 1
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hint_eq : ∫ b, ⟪((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) b,
        ((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) b⟫_ℝ ∂μ =
        ∫ _b : Bool, (1 : ℝ) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hclr] with b hb
      rw [hb, havg, sub_zero, real_inner_self_eq_norm_sq]
      cases b <;> simp [w]
    rw [hint_eq, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hnorm : ‖η‖ = 1 := by
    have hnn : 0 ≤ ‖η‖ := norm_nonneg η
    nlinarith
  have hne : η ≠ 0 := by
    intro h0
    have h0' : ‖η‖ = 0 := by rw [h0, norm_zero]
    linarith
  exact ⟨μ, hμ_prob, η, hne, hnorm⟩

/-- **Continuous Gaussian Bayes Hilbert space witness**: relative to the standard Gaussian base
measure `gaussianReal 0 1` on `ℝ`, the quadratic log-density `θ ↦ -(1 / 2) * θ ^ 2` lies in
$L^2(\gamma)$, defining a non-zero element of `BayesHilbertSpace (gaussianReal 0 1)`. -/
theorem exists_gaussian_bayesHilbertSpace_witness :
    ∃ η : BayesHilbertSpace (ProbabilityTheory.gaussianReal 0 1), η ≠ 0 := by
  let μ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let w : ℝ → ℝ := fun θ ↦ Real.exp (-(1 / 2 : ℝ) * θ ^ 2)
  have hwm : AEMeasurable w μ := by fun_prop
  have hwpos : ∀ᵐ θ ∂μ, 0 < w θ := Filter.Eventually.of_forall fun _ ↦ Real.exp_pos _
  have hwl2 : MemLp (fun θ ↦ Real.log (w θ)) 2 μ := by
    have hid : MemLp (fun θ : ℝ ↦ θ) 4 μ :=
      ProbabilityTheory.memLp_id_gaussianReal 4
    have hsq : MemLp (fun θ : ℝ ↦ θ ^ 2) 2 μ := by
      have : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
        rw [show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl,
          show (4 : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) from rfl]
        norm_cast
        norm_num⟩
      have hm : MemLp (fun θ : ℝ ↦ θ * θ) 2 μ := hid.mul hid
      refine hm.ae_eq (Filter.Eventually.of_forall fun θ ↦ ?_)
      simp [sq]
    have hfin := hsq.const_mul (-(1 / 2 : ℝ))
    refine hfin.ae_eq (Filter.Eventually.of_forall fun θ ↦ ?_)
    simp [w]
  let η : BayesHilbertSpace μ := bayesHilbertSpaceWithDensityPos hwm hwpos hwl2
  have hclr := clrEquiv_withDensity_pos_ae hwm hwpos hwl2
  have hne : η ≠ 0 := by
    intro h0
    have hzero : ((clrEquiv μ η : meanZeroLp ℝ μ) : Lp ℝ 2 μ) = 0 := by
      rw [h0, map_zero]; rfl
    have hae : (fun θ : ℝ ↦ Real.log (w θ) - ⨍ x, Real.log (w x) ∂μ) =ᵐ[μ] 0 :=
      hclr.symm.trans (by rw [hzero]; exact Lp.coeFn_zero ℝ 2 μ)
    have hsupp : μ ≠ 0 := IsProbabilityMeasure.ne_zero μ
    have : NullSingletonClass μ :=
      ProbabilityTheory.nullSingletonClass_gaussianReal (one_ne_zero : (1 : ℝ≥0) ≠ 0)
    have hae' : ∀ᵐ θ ∂μ, -(1 / 2 : ℝ) * θ ^ 2 = ⨍ x, Real.log (w x) ∂μ := by
      filter_upwards [hae] with θ hθ
      simp only [Pi.zero_apply, sub_eq_zero] at hθ
      have hlogθ : Real.log (w θ) = -(1 / 2 : ℝ) * θ ^ 2 := by simp [w]
      linarith
    have hle : μ {θ : ℝ | -(1 / 2 : ℝ) * θ ^ 2 ≠ ⨍ x, Real.log (w x) ∂μ} = 0 :=
      ae_iff.mp hae'
    have hfinite : ({θ : ℝ | -(1 / 2 : ℝ) * θ ^ 2 = ⨍ x, Real.log (w x) ∂μ} : Set ℝ).Finite := by
      set c := ⨍ x, Real.log (w x) ∂μ
      have hsub :
          {θ : ℝ | -(1 / 2 : ℝ) * θ ^ 2 = c} ⊆ {Real.sqrt (-2 * c), -Real.sqrt (-2 * c)} := by
        intro θ hθ
        have hθ' : -(1 / 2 : ℝ) * θ ^ 2 = c := hθ
        have hsq : θ ^ 2 = -2 * c := by linarith
        rcases eq_or_eq_neg_of_sq_eq_sq θ (Real.sqrt (-2 * c)) (by
          rw [hsq, Real.sq_sqrt (by rw [← hsq]; exact sq_nonneg θ)]) with h | h
        · left; exact h
        · right; exact h
      exact (Set.Finite.insert _ (Set.finite_singleton _)).subset hsub
    have hμ_fin : μ {θ : ℝ | -(1 / 2 : ℝ) * θ ^ 2 = ⨍ x, Real.log (w x) ∂μ} = 0 :=
      hfinite.measure_zero μ
    have huniv : μ Set.univ = 0 := by
      refine le_antisymm ?_ bot_le
      calc μ Set.univ
          ≤ μ ({θ : ℝ | -(1 / 2 : ℝ) * θ ^ 2 = ⨍ x, Real.log (w x) ∂μ} ∪
              {θ : ℝ | -(1 / 2 : ℝ) * θ ^ 2 ≠ ⨍ x, Real.log (w x) ∂μ}) :=
            measure_mono (fun θ _ ↦ em _)
        _ ≤ μ {θ : ℝ | -(1 / 2 : ℝ) * θ ^ 2 = ⨍ x, Real.log (w x) ∂μ} +
              μ {θ : ℝ | -(1 / 2 : ℝ) * θ ^ 2 ≠ ⨍ x, Real.log (w x) ∂μ} :=
            measure_union_le _ _
        _ = 0 := by rw [hμ_fin, hle, add_zero]
    exact hsupp (Measure.measure_univ_eq_zero.mp huniv)
  exact ⟨η, hne⟩

end Witnesses

end MeasureTheory

end
