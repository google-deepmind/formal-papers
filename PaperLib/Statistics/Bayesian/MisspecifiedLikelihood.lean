module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Misspecified Tilted Measures, Kullback--Leibler Neighborhoods, and Hellinger Testing

This module formalizes pointwise likelihood and log-likelihood ratios bridged to
`MeasureTheory.llr` and `InformationTheory.klDiv`, misspecified tilted measures
`ProbabilityTheory.misspecifiedTiltedMeasure` and normalized tilted measures bridged to
`MeasureTheory.Measure.tilted`, integrability-guarded Kullback--Leibler neighborhoods
`ProbabilityTheory.misspecifiedKLBall` with non-degenerate Gaussian location witnesses on `ℝ`,
global exponential Taylor remainder bounds, $n$-fold product tilted measure density factorization,
and Hellinger transform Type-II error bounds for $n$-sample likelihood-ratio tests.

## Main declarations

* `ProbabilityTheory.likelihoodRatio`, `ProbabilityTheory.logLikelihoodRatio`: pointwise
  likelihood and log-likelihood ratios bridged to `MeasureTheory.llr` and
  `InformationTheory.klDiv`.
* `ProbabilityTheory.misspecifiedTiltedMeasure`, `ProbabilityTheory.tiltedMass`,
  `ProbabilityTheory.normalizedTiltedMeasure`: misspecified tilted measures and normalized tilting
  bridged to `MeasureTheory.Measure.tilted`.
* `ProbabilityTheory.misspecifiedKLBall`: misspecified Kullback--Leibler neighborhoods with
  positivity and $L^1$/$L^2$ integrability guards and Gaussian witnesses on `ℝ`.
* `ProbabilityTheory.expTaylorRemainder`: exponential Taylor remainder with Lagrange form and
  first- and second-order integral expansions of `ProbabilityTheory.tiltedMass`.
* `ProbabilityTheory.pi_misspecifiedTiltedMeasure_eq_withDensity`,
  `ProbabilityTheory.hellingerTransform`, `ProbabilityTheory.logRatioTest`: product tilted density
  factorization and Hellinger likelihood-ratio test bounds with geometric $u^n$ ($u < 1$) Type-II
  error decay.
-/

@[expose] public section

namespace ProbabilityTheory

section LikelihoodRatioPointwise

variable {Z : Type*}

/-- Pointwise likelihood ratio $p_\gamma(z) / p_{\gamma_0}(z)$ between real-valued model densities
$p_\gamma$ and $p_{\gamma_0}$ on a sample space $Z$ (taking value $0$ when
$p_{\gamma_0}(z) = 0$). -/
noncomputable def likelihoodRatio (p q : Z → ℝ) (z : Z) : ℝ :=
  p z / q z

/-- Unfolding equation for `ProbabilityTheory.likelihoodRatio`. -/
lemma likelihoodRatio_def (p q : Z → ℝ) :
    likelihoodRatio p q = fun z ↦ p z / q z := rfl

/-- Pointwise evaluation of `ProbabilityTheory.likelihoodRatio`. -/
@[simp, grind =]
lemma likelihoodRatio_apply (p q : Z → ℝ) (z : Z) :
    likelihoodRatio p q z = p z / q z := rfl

/-- Pointwise log-likelihood ratio $\log(p_\gamma(z) / p_{\gamma_0}(z))$ between real-valued model
densities $p_\gamma$ and $p_{\gamma_0}$ on a sample space $Z$ (taking value $0$ when
$p_\gamma(z) / p_{\gamma_0}(z) = 0$). -/
noncomputable def logLikelihoodRatio (p q : Z → ℝ) (z : Z) : ℝ :=
  Real.log (p z / q z)

/-- Unfolding equation for `ProbabilityTheory.logLikelihoodRatio`. -/
lemma logLikelihoodRatio_def (p q : Z → ℝ) :
    logLikelihoodRatio p q = fun z ↦ Real.log (p z / q z) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.logLikelihoodRatio`. -/
@[simp, grind =]
lemma logLikelihoodRatio_apply (p q : Z → ℝ) (z : Z) :
    logLikelihoodRatio p q z = Real.log (p z / q z) := rfl

/-- When $p(z) > 0$ and $q(z) > 0$, exponentiating the pointwise log-likelihood ratio recovers the
likelihood ratio. -/
theorem exp_logLikelihoodRatio {p q : Z → ℝ} {z : Z} (hp : 0 < p z) (hq : 0 < q z) :
    Real.exp (logLikelihoodRatio p q z) = likelihoodRatio p q z :=
  Real.exp_log (div_pos hp hq)

end LikelihoodRatioPointwise

section MisspecifiedTiltedMeasureAndKLBall

open MeasureTheory
open scoped ENNReal

variable {Z : Type*} [MeasurableSpace Z]

private lemma isFiniteMeasure_withDensity_of_integrable {ν : Measure Z} {p : Z → ℝ}
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_int : Integrable p ν) :
    IsFiniteMeasure (ν.withDensity (fun x ↦ ENNReal.ofReal (p x))) := by
  refine isFiniteMeasure_withDensity ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all _ hp_nonneg)]
  exact ENNReal.ofReal_ne_top

/-- For measures $P = (p\,\mathrm{d}\nu)$ and $Q = (q\,\mathrm{d}\nu)$ with measurable $\nu$-almost
everywhere positive densities $p, q$ with respect to a $\sigma$-finite measure $\nu$, the
Radon--Nikodym log-likelihood ratio $\log(\mathrm{d}P / \mathrm{d}Q)$ agrees $\nu$-almost
everywhere with $\log(p / q)$. -/
theorem llr_withDensity_ae_eq (ν : Measure Z) [SigmaFinite ν] {p q : Z → ℝ} (hp : Measurable p)
    (hq : Measurable q) (h_pos : ∀ᵐ z ∂ν, 0 < p z ∧ 0 < q z) :
    MeasureTheory.llr (ν.withDensity (fun z ↦ ENNReal.ofReal (p z)))
      (ν.withDensity (fun z ↦ ENNReal.ofReal (q z))) =ᵐ[ν] logLikelihoodRatio p q := by
  let fp : Z → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (p z)
  let fq : Z → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (q z)
  have hfp_meas : Measurable fp := hp.ennreal_ofReal
  have hfq_meas : Measurable fq := hq.ennreal_ofReal
  have : SigmaFinite (ν.withDensity fp) :=
    SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have : SigmaFinite (ν.withDensity fq) :=
    SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have h1 := Measure.rnDeriv_withDensity_right (ν.withDensity fp) ν hfq_meas.aemeasurable
    (h_pos.mono fun z hz ↦ (ENNReal.ofReal_pos.mpr hz.2).ne')
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have h2 := Measure.rnDeriv_withDensity ν hfp_meas
  filter_upwards [h1, h2, h_pos] with z hz1 hz2 ⟨hpz, hqz⟩
  dsimp [MeasureTheory.llr, logLikelihoodRatio, fp, fq] at hz1 hz2 ⊢
  rw [hz1, hz2, mul_comm, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hqz,
    ENNReal.toReal_ofReal (div_nonneg hpz.le hqz.le)]

/-- In the well-specified setting where $P_{\gamma_0} = (p_{\gamma_0}\,\mathrm{d}\nu)$ and
$P_\gamma = (p_\gamma\,\mathrm{d}\nu)$ are probability measures with positive measurable densities
with respect to a $\sigma$-finite measure $\nu$, the Kullback--Leibler divergence
$\mathrm{KL}(P_{\gamma_0} \Vert P_\gamma)$ equals
$\mathrm{ofReal}(-\int \log(p_\gamma / p_{\gamma_0}) \, \mathrm{d}P_{\gamma_0})$. -/
theorem klDiv_withDensity_eq_ofReal_neg_integral (ν : Measure Z) [SigmaFinite ν] {pγ pγ0 : Z → ℝ}
    (hpγ : Measurable pγ) (hpγ0 : Measurable pγ0) (h_pos : ∀ z, 0 < pγ z ∧ 0 < pγ0 z)
    [IsProbabilityMeasure (ν.withDensity (fun z ↦ ENNReal.ofReal (pγ0 z)))]
    [IsProbabilityMeasure (ν.withDensity (fun z ↦ ENNReal.ofReal (pγ z)))]
    (h_int : Integrable (logLikelihoodRatio pγ pγ0)
      (ν.withDensity (fun z ↦ ENNReal.ofReal (pγ0 z)))) :
    InformationTheory.klDiv (ν.withDensity (fun z ↦ ENNReal.ofReal (pγ0 z)))
      (ν.withDensity (fun z ↦ ENNReal.ofReal (pγ z))) =
      ENNReal.ofReal (-∫ z, logLikelihoodRatio pγ pγ0 z
        ∂(ν.withDensity (fun z ↦ ENNReal.ofReal (pγ0 z)))) := by
  let P0 := ν.withDensity (fun z ↦ ENNReal.ofReal (pγ0 z))
  let Pγ := ν.withDensity (fun z ↦ ENNReal.ofReal (pγ z))
  have h_ac_ν : P0 ≪ ν := withDensity_absolutelyContinuous ν _
  have h_ac : P0 ≪ Pγ := h_ac_ν.trans
    (withDensity_absolutelyContinuous' hpγ.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun z ↦ (ENNReal.ofReal_pos.mpr (h_pos z).1).ne'))
  have h_llr_ν := llr_withDensity_ae_eq ν hpγ0 hpγ
    (ae_of_all _ fun z ↦ ⟨(h_pos z).2, (h_pos z).1⟩)
  have h_llr_P0 : MeasureTheory.llr P0 Pγ =ᵐ[P0] fun z ↦ -logLikelihoodRatio pγ pγ0 z := by
    filter_upwards [h_ac_ν.ae_eq h_llr_ν] with z hz
    rw [hz]
    simp only [logLikelihoodRatio, ← Real.log_inv, inv_div]
  have h_llr_int : Integrable (MeasureTheory.llr P0 Pγ) P0 := h_int.neg.congr h_llr_P0.symm
  rw [InformationTheory.klDiv_of_ac_of_integrable h_ac h_llr_int, integral_congr_ae h_llr_P0,
    integral_neg]
  simp [P0, Pγ]

/-- Misspecified tilted measure $Q_\gamma$ with density $p_\gamma / p_{\gamma_0}$ with respect to
the true data-generating distribution $P_0$. -/
noncomputable def misspecifiedTiltedMeasure (P0 : Measure Z) (pγ pγ0 : Z → ℝ) : Measure Z :=
  P0.withDensity (fun z ↦ ENNReal.ofReal (likelihoodRatio pγ pγ0 z))

/-- Unfolding equation for `ProbabilityTheory.misspecifiedTiltedMeasure`. -/
lemma misspecifiedTiltedMeasure_def (P0 : Measure Z) (pγ pγ0 : Z → ℝ) :
    misspecifiedTiltedMeasure P0 pγ pγ0 =
      P0.withDensity (fun z ↦ ENNReal.ofReal (likelihoodRatio pγ pγ0 z)) := rfl

/-- Evaluation of `ProbabilityTheory.misspecifiedTiltedMeasure` on a measurable set. -/
@[simp, grind =]
lemma misspecifiedTiltedMeasure_apply {P0 : Measure Z} {pγ pγ0 : Z → ℝ} {s : Set Z}
    (hs : MeasurableSet s) :
    misspecifiedTiltedMeasure P0 pγ pγ0 s =
      ∫⁻ z in s, ENNReal.ofReal (likelihoodRatio pγ pγ0 z) ∂P0 :=
  withDensity_apply _ hs

/-- The misspecified tilted measure under the zero measure is zero. -/
@[simp]
lemma misspecifiedTiltedMeasure_zero (pγ pγ0 : Z → ℝ) :
    misspecifiedTiltedMeasure (0 : Measure Z) pγ pγ0 = 0 := by
  simp [misspecifiedTiltedMeasure_def]

/-- Total mass $\|Q_\gamma\| = \int (p_\gamma / p_{\gamma_0}) \, \mathrm{d}P_0$ of the misspecified
tilted measure under $P_0$. -/
noncomputable def tiltedMass (P0 : Measure Z) (pγ pγ0 : Z → ℝ) : ℝ :=
  ∫ z, likelihoodRatio pγ pγ0 z ∂P0

/-- Unfolding equation for `ProbabilityTheory.tiltedMass`. -/
lemma tiltedMass_def (P0 : Measure Z) (pγ pγ0 : Z → ℝ) :
    tiltedMass P0 pγ pγ0 = ∫ z, likelihoodRatio pγ pγ0 z ∂P0 := rfl

/-- Integral representation of `ProbabilityTheory.tiltedMass` in terms of
$p_\gamma / p_{\gamma_0}$. -/
@[grind =]
lemma tiltedMass_apply (P0 : Measure Z) (pγ pγ0 : Z → ℝ) :
    tiltedMass P0 pγ pγ0 = ∫ z, (pγ z / pγ0 z) ∂P0 := rfl

/-- The tilted mass under the zero measure is zero. -/
@[simp]
lemma tiltedMass_zero (pγ pγ0 : Z → ℝ) :
    tiltedMass (0 : Measure Z) pγ pγ0 = 0 := by
  simp [tiltedMass_def]

/-- When the likelihood ratio $p_\gamma / p_{\gamma_0}$ is $P_0$-almost everywhere nonnegative and
$P_0$-integrable, the real total mass $Q_\gamma(Z)$ of the misspecified tilted measure equals
`ProbabilityTheory.tiltedMass`. -/
theorem misspecifiedTiltedMeasure_real_univ (P0 : Measure Z) {pγ pγ0 : Z → ℝ}
    (h_nonneg : ∀ᵐ z ∂P0, 0 ≤ likelihoodRatio pγ pγ0 z)
    (h_int : Integrable (likelihoodRatio pγ pγ0) P0) :
    (misspecifiedTiltedMeasure P0 pγ pγ0).real Set.univ = tiltedMass P0 pγ pγ0 := by
  rw [measureReal_def, misspecifiedTiltedMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal h_int h_nonneg,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae h_nonneg), tiltedMass_def]

/-- Normalized tilted measure $\tilde{Q}_\gamma = \|Q_\gamma\|^{-1} Q_\gamma$ on $Z$. -/
noncomputable def normalizedTiltedMeasure (P0 : Measure Z) (pγ pγ0 : Z → ℝ) : Measure Z :=
  ENNReal.ofReal (tiltedMass P0 pγ pγ0)⁻¹ • misspecifiedTiltedMeasure P0 pγ pγ0

/-- Unfolding equation for `ProbabilityTheory.normalizedTiltedMeasure`. -/
lemma normalizedTiltedMeasure_def (P0 : Measure Z) (pγ pγ0 : Z → ℝ) :
    normalizedTiltedMeasure P0 pγ pγ0 =
      ENNReal.ofReal (tiltedMass P0 pγ pγ0)⁻¹ • misspecifiedTiltedMeasure P0 pγ pγ0 := rfl

/-- Evaluation of `ProbabilityTheory.normalizedTiltedMeasure` on a measurable set. -/
@[simp, grind =]
lemma normalizedTiltedMeasure_apply {P0 : Measure Z} {pγ pγ0 : Z → ℝ} {s : Set Z}
    (hs : MeasurableSet s) :
    normalizedTiltedMeasure P0 pγ pγ0 s =
      ENNReal.ofReal (tiltedMass P0 pγ pγ0)⁻¹ *
        ∫⁻ z in s, ENNReal.ofReal (likelihoodRatio pγ pγ0 z) ∂P0 := by
  rw [normalizedTiltedMeasure_def, smul_apply, smul_eq_mul,
    misspecifiedTiltedMeasure_apply hs]

/-- The normalized tilted measure under the zero measure is zero. -/
@[simp]
lemma normalizedTiltedMeasure_zero (pγ pγ0 : Z → ℝ) :
    normalizedTiltedMeasure (0 : Measure Z) pγ pγ0 = 0 := by
  simp [normalizedTiltedMeasure_def]

/-- When $p_\gamma$ and $p_{\gamma_0}$ are $P_0$-almost everywhere positive, the normalized tilted
measure coincides with the exponentially tilted measure of $P_0$ along the log-likelihood ratio
$\log(p_\gamma / p_{\gamma_0})$. -/
theorem normalizedTiltedMeasure_eq_tilted (P0 : Measure Z) {pγ pγ0 : Z → ℝ}
    (h_pos : ∀ᵐ z ∂P0, 0 < pγ z ∧ 0 < pγ0 z) :
    normalizedTiltedMeasure P0 pγ pγ0 = P0.tilted (logLikelihoodRatio pγ pγ0) := by
  have h_exp : (fun z ↦ Real.exp (logLikelihoodRatio pγ pγ0 z)) =ᵐ[P0] likelihoodRatio pγ pγ0 :=
    h_pos.mono fun z hz ↦ exp_logLikelihoodRatio hz.1 hz.2
  have h_mass : ∫ z, Real.exp (logLikelihoodRatio pγ pγ0 z) ∂P0 = tiltedMass P0 pγ pγ0 :=
    integral_congr_ae h_exp
  rw [normalizedTiltedMeasure_def, misspecifiedTiltedMeasure_def,
    ← withDensity_smul' (ENNReal.ofReal (tiltedMass P0 pγ pγ0)⁻¹) _ ENNReal.ofReal_ne_top,
    Measure.tilted, h_mass]
  refine withDensity_congr_ae (h_pos.mono fun z hz ↦ ?_)
  have hr_nonneg : 0 ≤ likelihoodRatio pγ pγ0 z := div_nonneg hz.1.le hz.2.le
  rw [Pi.smul_apply, smul_eq_mul]
  dsimp only
  rw [exp_logLikelihoodRatio hz.1 hz.2, div_eq_inv_mul]
  rcases le_or_gt 0 (tiltedMass P0 pγ pγ0) with hm | hm
  · exact (ENNReal.ofReal_mul (inv_nonneg.mpr hm)).symm
  · have h1 : tiltedMass P0 pγ pγ0 ≤ 0 := hm.le
    have h2 : likelihoodRatio pγ pγ0 z / tiltedMass P0 pγ pγ0 ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos hr_nonneg h1
    rw [div_eq_inv_mul] at h2
    rw [ENNReal.ofReal_of_nonpos h2, ENNReal.ofReal_of_nonpos (inv_nonpos.mpr h1), zero_mul]

/-- When $P_0$ is nonzero, $p_\gamma$ and $p_{\gamma_0}$ are $P_0$-almost everywhere positive, and
the likelihood ratio $p_\gamma / p_{\gamma_0}$ is $P_0$-integrable, the normalized tilted measure
$\tilde{Q}_\gamma$ is a probability measure. -/
theorem isProbabilityMeasure_normalizedTiltedMeasure (P0 : Measure Z) [NeZero P0]
    {pγ pγ0 : Z → ℝ} (h_pos : ∀ᵐ z ∂P0, 0 < pγ z ∧ 0 < pγ0 z)
    (h_int : Integrable (likelihoodRatio pγ pγ0) P0) :
    IsProbabilityMeasure (normalizedTiltedMeasure P0 pγ pγ0) := by
  rw [normalizedTiltedMeasure_eq_tilted P0 h_pos]
  exact isProbabilityMeasure_tilted
    (h_int.congr (h_pos.mono fun _ hz ↦ (exp_logLikelihoodRatio hz.1 hz.2).symm))

/-- Misspecified Kullback--Leibler neighborhood $B(\varepsilon, \gamma_0, P_0)$ around a reference
parameter $\gamma_0$: parameters $\gamma$ whose densities with $\gamma_0$ are $P_0$-almost
everywhere positive and whose log-likelihood ratio $\ell_\gamma = \log(p_\gamma / p_{\gamma_0})$
satisfies $L^1(P_0)$ and $L^2(P_0)$ integrability together with
$-\int \ell_\gamma \, \mathrm{d}P_0 \le \varepsilon^2$ and
$\int \ell_\gamma^2 \, \mathrm{d}P_0 \le \varepsilon^2$. -/
def misspecifiedKLBall {Γ : Type*} (P0 : Measure Z) (p : Γ → Z → ℝ) (γ0 : Γ) (ε : ℝ) : Set Γ :=
  {γ : Γ | (∀ᵐ z ∂P0, 0 < p γ z ∧ 0 < p γ0 z) ∧
    Integrable (logLikelihoodRatio (p γ) (p γ0)) P0 ∧
    Integrable (fun z ↦ (logLikelihoodRatio (p γ) (p γ0) z) ^ 2) P0 ∧
    -∫ z, logLikelihoodRatio (p γ) (p γ0) z ∂P0 ≤ ε ^ 2 ∧
    ∫ z, (logLikelihoodRatio (p γ) (p γ0) z) ^ 2 ∂P0 ≤ ε ^ 2}

/-- Unfolding equation for `ProbabilityTheory.misspecifiedKLBall`. -/
lemma misspecifiedKLBall_def {Γ : Type*} (P0 : Measure Z) (p : Γ → Z → ℝ) (γ0 : Γ) (ε : ℝ) :
    misspecifiedKLBall P0 p γ0 ε =
      {γ : Γ | (∀ᵐ z ∂P0, 0 < p γ z ∧ 0 < p γ0 z) ∧
        Integrable (logLikelihoodRatio (p γ) (p γ0)) P0 ∧
        Integrable (fun z ↦ (logLikelihoodRatio (p γ) (p γ0) z) ^ 2) P0 ∧
        -∫ z, logLikelihoodRatio (p γ) (p γ0) z ∂P0 ≤ ε ^ 2 ∧
        ∫ z, (logLikelihoodRatio (p γ) (p γ0) z) ^ 2 ∂P0 ≤ ε ^ 2} := rfl

/-- Membership characterization for `ProbabilityTheory.misspecifiedKLBall`. -/
@[simp, grind =]
lemma mem_misspecifiedKLBall_iff {Γ : Type*} {P0 : Measure Z} {p : Γ → Z → ℝ} {γ0 γ : Γ} {ε : ℝ} :
    γ ∈ misspecifiedKLBall P0 p γ0 ε ↔
      (∀ᵐ z ∂P0, 0 < p γ z ∧ 0 < p γ0 z) ∧
      Integrable (logLikelihoodRatio (p γ) (p γ0)) P0 ∧
      Integrable (fun z ↦ (logLikelihoodRatio (p γ) (p γ0) z) ^ 2) P0 ∧
      -∫ z, logLikelihoodRatio (p γ) (p γ0) z ∂P0 ≤ ε ^ 2 ∧
      ∫ z, (logLikelihoodRatio (p γ) (p γ0) z) ^ 2 ∂P0 ≤ ε ^ 2 := Iff.rfl

/-- Whenever $p_{\gamma_0}$ is $P_0$-almost everywhere positive, the reference parameter $\gamma_0$
belongs to $B(\varepsilon, \gamma_0, P_0)$ for every real $\varepsilon$. -/
theorem mem_misspecifiedKLBall_self {Γ : Type*} (P0 : Measure Z) (p : Γ → Z → ℝ) (γ0 : Γ) (ε : ℝ)
    (h_pos : ∀ᵐ z ∂P0, 0 < p γ0 z) :
    γ0 ∈ misspecifiedKLBall P0 p γ0 ε := by
  have h_zero : logLikelihoodRatio (p γ0) (p γ0) =ᵐ[P0] 0 := by
    filter_upwards [h_pos] with z hz
    simp [logLikelihoodRatio, div_self hz.ne']
  have h_sq_zero : (fun z ↦ (logLikelihoodRatio (p γ0) (p γ0) z) ^ 2) =ᵐ[P0] 0 := by
    filter_upwards [h_zero] with z hz
    rw [hz]
    simp
  refine ⟨h_pos.mono fun z hz ↦ ⟨hz, hz⟩, (integrable_zero _ _ _).congr h_zero.symm,
    (integrable_zero _ _ _).congr h_sq_zero.symm, ?_, ?_⟩
  · rw [integral_congr_ae h_zero]
    simpa using sq_nonneg ε
  · rw [integral_congr_ae h_sq_zero]
    simpa using sq_nonneg ε

end MisspecifiedTiltedMeasureAndKLBall

section GaussianKLBallWitnesses

open MeasureTheory
open scoped NNReal

private lemma logLikelihoodRatio_gaussianPDFReal_one (γ z : ℝ) :
    logLikelihoodRatio (gaussianPDFReal γ 1) (gaussianPDFReal 0 1) z = γ * z - γ ^ 2 / 2 := by
  have h1 : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have hpγ := gaussianPDFReal_pos γ 1 z h1
  have hp0 := gaussianPDFReal_pos 0 1 z h1
  rw [logLikelihoodRatio, Real.log_div hpγ.ne' hp0.ne']
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  have hc : 0 < (√(2 * Real.pi))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  rw [Real.log_mul hc.ne' (Real.exp_ne_zero _), Real.log_mul hc.ne' (Real.exp_ne_zero _),
    Real.log_exp, Real.log_exp]
  ring

private lemma memLp_two_ident_gaussianReal_zero_one :
    MemLp (fun z : ℝ ↦ z) 2 (gaussianReal 0 1) :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 2).ae_eq (ae_of_all _ fun _ ↦ rfl)

private lemma integral_sq_gaussianReal_zero_one :
    ∫ z : ℝ, z ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h_var := variance_eq_sub memLp_two_ident_gaussianReal_zero_one
  rw [variance_fun_id_gaussianReal, integral_id_gaussianReal] at h_var
  norm_num at h_var
  linarith

/-- Positive non-vacuity witness on $\mathbb{R}$ for `ProbabilityTheory.misspecifiedKLBall`: in the
unit-variance Gaussian location family $p_\gamma = \mathcal{N}(\gamma, 1)$ under
$P_0 = \mathcal{N}(0, 1)$ around $\gamma_0 = 0$, the non-degenerate parameter $\gamma = 1 / 2 \ne 0$
belongs to the Kullback--Leibler neighborhood of radius $\varepsilon = 1$. -/
theorem half_mem_misspecifiedKLBall_gaussianReal :
    (1 / 2 : ℝ) ∈ misspecifiedKLBall (gaussianReal 0 1) (fun γ ↦ gaussianPDFReal γ 1) 0 1 := by
  let μ := gaussianReal 0 1
  have h_id_int : Integrable (fun z : ℝ ↦ z) μ :=
    memLp_two_ident_gaussianReal_zero_one.integrable one_le_two
  have h_sq_int : Integrable (fun z : ℝ ↦ z ^ 2) μ :=
    memLp_two_ident_gaussianReal_zero_one.integrable_sq
  have h_llr : logLikelihoodRatio (gaussianPDFReal (1 / 2) 1) (gaussianPDFReal 0 1) =
      fun z ↦ (1 / 2 : ℝ) * z - (1 / 2 : ℝ) ^ 2 / 2 :=
    funext (logLikelihoodRatio_gaussianPDFReal_one (1 / 2))
  have h_sq_eq : (fun z : ℝ ↦ ((1 / 2 : ℝ) * z - (1 / 2 : ℝ) ^ 2 / 2) ^ 2) =
      fun z ↦ (1 / 4 : ℝ) * z ^ 2 - (1 / 8 : ℝ) * z + 1 / 64 := by
    ext z
    ring
  rw [mem_misspecifiedKLBall_iff]
  simp only [h_llr, h_sq_eq]
  refine ⟨ae_of_all _ fun z ↦ ⟨gaussianPDFReal_pos _ 1 z one_ne_zero,
      gaussianPDFReal_pos _ 1 z one_ne_zero⟩,
    (h_id_int.const_mul _).sub (integrable_const _),
    ((h_sq_int.const_mul _).sub (h_id_int.const_mul _)).add (integrable_const _), ?_, ?_⟩
  · rw [integral_sub (h_id_int.const_mul _) (integrable_const _), integral_const_mul,
      integral_id_gaussianReal]
    simp [μ]
    norm_num
  · have ha : Integrable (fun z : ℝ ↦ (1 / 4 : ℝ) * z ^ 2) μ := h_sq_int.const_mul _
    have hb : Integrable (fun z : ℝ ↦ (1 / 8 : ℝ) * z) μ := h_id_int.const_mul _
    have hab : Integrable (fun z : ℝ ↦ (1 / 4 : ℝ) * z ^ 2 - (1 / 8 : ℝ) * z) μ := ha.sub hb
    rw [integral_add hab (integrable_const _), integral_sub ha hb, integral_const_mul,
      integral_const_mul, integral_sq_gaussianReal_zero_one, integral_id_gaussianReal]
    simp [μ]
    norm_num

/-- Non-tautology witness on $\mathbb{R}$ for `ProbabilityTheory.misspecifiedKLBall`: in the
unit-variance Gaussian location family $p_\gamma = \mathcal{N}(\gamma, 1)$ under
$P_0 = \mathcal{N}(0, 1)$ around $\gamma_0 = 0$, the parameter $\gamma = 2$ does not belong to the
Kullback--Leibler neighborhood of radius $\varepsilon = 1$. -/
theorem two_notMem_misspecifiedKLBall_gaussianReal :
    (2 : ℝ) ∉ misspecifiedKLBall (gaussianReal 0 1) (fun γ ↦ gaussianPDFReal γ 1) 0 1 := by
  intro h
  let μ := gaussianReal 0 1
  have h_id_int : Integrable (fun z : ℝ ↦ z) μ :=
    memLp_two_ident_gaussianReal_zero_one.integrable one_le_two
  have h_kl := h.2.2.2.1
  have h_llr : logLikelihoodRatio (gaussianPDFReal 2 1) (gaussianPDFReal 0 1) =
      fun z ↦ 2 * z - 2 ^ 2 / 2 := funext (logLikelihoodRatio_gaussianPDFReal_one 2)
  rw [h_llr, integral_sub (h_id_int.const_mul _) (integrable_const _), integral_const_mul,
    integral_id_gaussianReal] at h_kl
  simp [μ] at h_kl
  linarith

end GaussianKLBallWitnesses

section ExpTaylorRemainder

open Finset

private lemma exists_ratio_hasDerivAt_uIoo_zero (f f' g g' : ℝ → ℝ) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t) {x : ℝ} (hx : x ≠ 0) :
    ∃ c ∈ Set.uIoo 0 x, g' c * f x = f' c * g x := by
  have hfc : ∀ s, ContinuousOn f s := fun _ t _ ↦ (hf t).continuousAt.continuousWithinAt
  have hgc : ∀ s, ContinuousOn g s := fun _ t _ ↦ (hg t).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · obtain ⟨c, hc, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hlt (hfc _)
      (fun t _ ↦ hf t) g g' (hgc _) (fun t _ ↦ hg t)
    rw [hf0, hg0, zero_sub, zero_sub] at heq
    exact ⟨c, by rwa [Set.uIoo_of_ge hlt.le], by linear_combination heq⟩
  · obtain ⟨c, hc, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hgt (hfc _)
      (fun t _ ↦ hf t) g g' (hgc _) (fun t _ ↦ hg t)
    rw [hf0, hg0, sub_zero, sub_zero] at heq
    exact ⟨c, by rwa [Set.uIoo_of_le hgt.le], by linear_combination -heq⟩

private lemma hasDerivAt_pow_div_factorial (m : ℕ) (t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y ^ (m + 1) / ((m + 1).factorial : ℝ))
      (t ^ m / (m.factorial : ℝ)) t := by
  convert (hasDerivAt_pow (m + 1) t).div_const ((m + 1).factorial : ℝ) using 1
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private lemma uIoo_zero_subset {c x : ℝ} (hc : c ∈ Set.uIoo 0 x) :
    Set.uIoo 0 c ⊆ Set.uIoo 0 x := by
  intro y hy
  simp only [Set.uIoo, Set.mem_Ioo] at hc hy ⊢
  exact ⟨lt_of_le_of_lt (le_min (min_le_left 0 x) hc.1.le) hy.1,
    lt_of_lt_of_le hy.2 (max_le (le_max_left 0 x) hc.2.le)⟩

private lemma ne_zero_of_mem_uIoo_zero {c x : ℝ} (hc : c ∈ Set.uIoo 0 x) : c ≠ 0 := by
  simp only [Set.uIoo, Set.mem_Ioo] at hc
  rintro rfl
  rcases le_total 0 x with hle | hge
  · rw [min_eq_left hle] at hc
    exact hc.1.false
  · rw [max_eq_left hge] at hc
    exact hc.2.false

/-- The $m$-th order Taylor remainder $R_m(x) = e^x - \sum_{j=0}^m \frac{x^j}{j!}$ of the real
exponential function at $0$. -/
noncomputable def expTaylorRemainder (m : ℕ) (x : ℝ) : ℝ :=
  Real.exp x - ∑ j ∈ range (m + 1), x ^ j / (j.factorial : ℝ)

/-- Unfolding equation for `ProbabilityTheory.expTaylorRemainder`. -/
@[grind =]
lemma expTaylorRemainder_def (m : ℕ) (x : ℝ) :
    expTaylorRemainder m x = Real.exp x - ∑ j ∈ range (m + 1), x ^ j / (j.factorial : ℝ) :=
  rfl

/-- The $m$-th order exponential Taylor remainder vanishes at $x = 0$. -/
@[simp, grind =]
lemma expTaylorRemainder_zero_right (m : ℕ) : expTaylorRemainder m 0 = 0 := by
  simp only [expTaylorRemainder_def]
  rw [sum_range_succ']
  simp

/-- The $0$-th order exponential Taylor remainder equals $e^x - 1$. -/
@[simp]
lemma expTaylorRemainder_zero_left (x : ℝ) : expTaylorRemainder 0 x = Real.exp x - 1 := by
  simp [expTaylorRemainder_def]

/-- Successor recurrence for `ProbabilityTheory.expTaylorRemainder`:
$R_{m+1}(x) = R_m(x) - \frac{x^{m+1}}{(m+1)!}$. -/
lemma expTaylorRemainder_succ (m : ℕ) (x : ℝ) :
    expTaylorRemainder (m + 1) x =
      expTaylorRemainder m x - x ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  simp only [expTaylorRemainder_def]
  rw [sum_range_succ, sub_sub]

private lemma hasDerivAt_expTaylorRemainder_zero (t : ℝ) :
    HasDerivAt (expTaylorRemainder 0) (Real.exp t) t := by
  rw [funext expTaylorRemainder_zero_left]
  exact (Real.hasDerivAt_exp t).sub_const 1

private lemma hasDerivAt_expTaylorRemainder_succ (m : ℕ) (t : ℝ) :
    HasDerivAt (expTaylorRemainder (m + 1)) (expTaylorRemainder m t) t := by
  induction m generalizing t with
  | zero =>
    rw [funext (expTaylorRemainder_succ 0), expTaylorRemainder_zero_left]
    convert (hasDerivAt_expTaylorRemainder_zero t).sub (hasDerivAt_pow_div_factorial 0 t) using 1
    simp
  | succ k ih =>
    rw [funext (expTaylorRemainder_succ (k + 1)), expTaylorRemainder_succ]
    exact (ih t).sub (hasDerivAt_pow_div_factorial (k + 1) t)

private lemma exists_expTaylorRemainder_eq_uIoo (m : ℕ) {x : ℝ} (hx : x ≠ 0) :
    ∃ ψ ∈ Set.uIoo 0 x,
      expTaylorRemainder m x = x ^ (m + 1) / ((m + 1).factorial : ℝ) * Real.exp ψ := by
  induction m generalizing x with
  | zero =>
    obtain ⟨ψ, hψ, heq⟩ := exists_ratio_hasDerivAt_uIoo_zero (expTaylorRemainder 0) Real.exp
      (fun y ↦ y) (fun _ ↦ 1) (expTaylorRemainder_zero_right 0) rfl
      hasDerivAt_expTaylorRemainder_zero hasDerivAt_id hx
    refine ⟨ψ, hψ, ?_⟩
    rw [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    linear_combination heq
  | succ m ih =>
    obtain ⟨c, hc, heq⟩ := exists_ratio_hasDerivAt_uIoo_zero (expTaylorRemainder (m + 1))
      (expTaylorRemainder m) (fun y ↦ y ^ (m + 2) / ((m + 2).factorial : ℝ))
      (fun y ↦ y ^ (m + 1) / ((m + 1).factorial : ℝ)) (expTaylorRemainder_zero_right (m + 1))
      (by simp) (hasDerivAt_expTaylorRemainder_succ m) (hasDerivAt_pow_div_factorial (m + 1)) hx
    have hc0 : c ≠ 0 := ne_zero_of_mem_uIoo_zero hc
    obtain ⟨ψ, hψ, hψeq⟩ := ih hc0
    have hcden : c ^ (m + 1) / ((m + 1).factorial : ℝ) ≠ 0 :=
      div_ne_zero (pow_ne_zero (m + 1) hc0) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1)))
    rw [hψeq] at heq
    exact ⟨ψ, uIoo_zero_subset hc hψ, mul_left_cancel₀ hcden (by linear_combination heq)⟩

/-- Lagrange remainder identity for the real exponential function: for every $m \in \mathbb{N}$ and
$x \in \mathbb{R}$, there exists $\psi$ between $0$ and $x$ such that
$e^x - \sum_{j=0}^m \frac{x^j}{j!} = \frac{x^{m+1}}{(m+1)!} e^\psi$. -/
theorem exists_expTaylorRemainder_eq_uIcc (m : ℕ) (x : ℝ) :
    ∃ ψ ∈ Set.uIcc 0 x,
      expTaylorRemainder m x = x ^ (m + 1) / ((m + 1).factorial : ℝ) * Real.exp ψ := by
  by_cases hx : x = 0
  · subst hx
    exact ⟨0, Set.left_mem_uIcc, by simp⟩
  · obtain ⟨ψ, hψ, heq⟩ := exists_expTaylorRemainder_eq_uIoo m hx
    exact ⟨ψ, Set.Ioo_subset_Icc_self hψ, heq⟩

private lemma abs_le_of_mem_uIcc_zero {ψ x : ℝ} (h : ψ ∈ Set.uIcc 0 x) : |ψ| ≤ |x| := by
  rcases le_total 0 x with hx | hx
  · rw [Set.uIcc_of_le hx] at h
    rw [abs_of_nonneg h.1, abs_of_nonneg hx]
    exact h.2
  · rw [Set.uIcc_of_ge hx] at h
    rw [abs_of_nonpos h.2, abs_of_nonpos hx]
    exact neg_le_neg h.1

/-- Global second-order Taylor remainder bound for the exponential function: for all
$u \in \mathbb{R}$, $|e^u - 1 - u| \le \frac{1}{2} u^2 e^{|u|}$. -/
theorem abs_exp_sub_one_sub_le (u : ℝ) :
    |Real.exp u - 1 - u| ≤ (1 / 2) * u ^ 2 * Real.exp |u| := by
  obtain ⟨ψ, hψ_mem, hψ_eq⟩ := exists_expTaylorRemainder_eq_uIcc 1 u
  rw [expTaylorRemainder_succ, expTaylorRemainder_zero_left] at hψ_eq
  norm_num [Nat.factorial] at hψ_eq
  have h_eq : Real.exp u - 1 - u = (1 / 2) * u ^ 2 * Real.exp ψ := by linarith
  rw [h_eq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_of_nonneg (sq_nonneg u), abs_of_pos (Real.exp_pos ψ)]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ((le_abs_self ψ).trans (abs_le_of_mem_uIcc_zero hψ_mem))) (by positivity)

/-- Global third-order Taylor remainder bound for the exponential function: for all
$u \in \mathbb{R}$, $|e^u - 1 - u - \frac{1}{2} u^2| \le \frac{1}{6} |u|^3 e^{|u|}$. -/
theorem abs_exp_sub_one_sub_linear_sub_sq_le (u : ℝ) :
    |Real.exp u - 1 - u - (1 / 2) * u ^ 2| ≤ (1 / 6) * |u| ^ 3 * Real.exp |u| := by
  obtain ⟨ψ, hψ_mem, hψ_eq⟩ := exists_expTaylorRemainder_eq_uIcc 2 u
  rw [expTaylorRemainder_succ, expTaylorRemainder_succ, expTaylorRemainder_zero_left] at hψ_eq
  norm_num [Nat.factorial] at hψ_eq
  have h_eq : Real.exp u - 1 - u - (1 / 2) * u ^ 2 = (1 / 6) * u ^ 3 * Real.exp ψ := by linarith
  rw [h_eq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6), abs_pow,
    abs_of_pos (Real.exp_pos ψ)]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ((le_abs_self ψ).trans (abs_le_of_mem_uIcc_zero hψ_mem))) (by positivity)

end ExpTaylorRemainder

section LogRatioTestPointwise

variable {Z : Type*}

/-- The $n$-sample likelihood-ratio test $\phi_n(z) = \mathbf{1}\{\sum_{i=1}^n L(z_i) < 0\}$. -/
noncomputable def logRatioTest {n : ℕ} (lr : Z → ℝ) (z : Fin n → Z) : ℝ :=
  if ∑ i : Fin n, lr (z i) < 0 then 1 else 0

/-- Unfolding equation for `ProbabilityTheory.logRatioTest`. -/
lemma logRatioTest_def {n : ℕ} (lr : Z → ℝ) :
    logRatioTest (n := n) lr = fun z ↦ if ∑ i : Fin n, lr (z i) < 0 then 1 else 0 := rfl

/-- Pointwise evaluation of `ProbabilityTheory.logRatioTest`. -/
@[simp, grind =]
lemma logRatioTest_apply {n : ℕ} (lr : Z → ℝ) (z : Fin n → Z) :
    logRatioTest lr z = if ∑ i : Fin n, lr (z i) < 0 then 1 else 0 := rfl

private lemma one_sub_logRatioTest_le_exp_mul_sum {n : ℕ} (lr : Z → ℝ) (z : Fin n → Z) {s : ℝ}
    (hs : 0 ≤ s) :
    1 - logRatioTest lr z ≤ Real.exp (s * ∑ i : Fin n, lr (z i)) := by
  rw [logRatioTest_apply]
  split_ifs with hlt
  · simp [(Real.exp_pos _).le]
  · rw [sub_zero]
    exact Real.one_le_exp (mul_nonneg hs (not_lt.mp hlt))

private lemma one_sub_logRatioTest_le_prod_rpow {n : ℕ} {pγ0 pγ1 : Z → ℝ}
    (h_pos : ∀ z, 0 < pγ0 z ∧ 0 < pγ1 z) (z : Fin n → Z) {s : ℝ} (hs : 0 ≤ s) :
    1 - logRatioTest (logLikelihoodRatio pγ0 pγ1) z ≤
      ∏ i : Fin n, (pγ0 (z i) / pγ1 (z i)) ^ s := by
  refine (one_sub_logRatioTest_le_exp_mul_sum (logLikelihoodRatio pγ0 pγ1) z hs).trans_eq ?_
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Real.rpow_def_of_pos (div_pos (h_pos (z i)).1 (h_pos (z i)).2), logLikelihoodRatio_apply,
    mul_comm]

end LogRatioTestPointwise

section TiltedMeasureHellingerBounds

open MeasureTheory Set

variable {Z : Type*} [MeasurableSpace Z]

/-- First-order integral expansion bound for the likelihood ratio:
$|\int (p_\gamma / p_{\gamma_0} - 1 - \log(p_\gamma / p_{\gamma_0})) \, \mathrm{d}P_0| \le
\frac{1}{2} \int (\log(p_\gamma / p_{\gamma_0}))^2 e^{|\log(p_\gamma / p_{\gamma_0})|} \,
\mathrm{d}P_0$. -/
theorem abs_integral_likelihoodRatio_sub_one_sub_log_le (P0 : Measure Z) {pγ pγ0 : Z → ℝ}
    (h_pos : ∀ z, 0 < pγ z ∧ 0 < pγ0 z)
    (h_int_lhs : Integrable (fun z ↦ likelihoodRatio pγ pγ0 z - 1 - logLikelihoodRatio pγ pγ0 z) P0)
    (h_int_rhs : Integrable
      (fun z ↦ (logLikelihoodRatio pγ pγ0 z) ^ 2 * Real.exp |logLikelihoodRatio pγ pγ0 z|) P0) :
    |∫ z, (likelihoodRatio pγ pγ0 z - 1 - logLikelihoodRatio pγ pγ0 z) ∂P0| ≤
      (1 / 2) * ∫ z, (logLikelihoodRatio pγ pγ0 z) ^ 2 *
        Real.exp |logLikelihoodRatio pγ pγ0 z| ∂P0 := by
  refine abs_integral_le_integral_abs.trans
    ((integral_mono h_int_lhs.abs (h_int_rhs.const_mul (1 / 2)) fun z ↦ ?_).trans_eq
      (integral_const_mul (1 / 2) _))
  dsimp only
  rw [← exp_logLikelihoodRatio (h_pos z).1 (h_pos z).2, ← mul_assoc]
  exact abs_exp_sub_one_sub_le (logLikelihoodRatio pγ pγ0 z)

/-- Second-order quadratic expansion bound for the tilted measure total mass $\|Q_\gamma\|$:
$|\|Q_\gamma\| - (1 + \int \ell_\gamma \, \mathrm{d}P_0 + \frac{1}{2}\int \ell_\gamma^2 \,
\mathrm{d}P_0)| \le \frac{1}{6}\int |\ell_\gamma|^3 e^{|\ell_\gamma|} \, \mathrm{d}P_0$. -/
theorem abs_tiltedMass_sub_quadratic_expansion_le (P0 : Measure Z) [IsProbabilityMeasure P0]
    {pγ pγ0 : Z → ℝ} (h_pos : ∀ z, 0 < pγ z ∧ 0 < pγ0 z)
    (h_int_lr : Integrable (likelihoodRatio pγ pγ0) P0)
    (h_int_log : Integrable (logLikelihoodRatio pγ pγ0) P0)
    (h_int_sq : Integrable (fun z ↦ (logLikelihoodRatio pγ pγ0 z) ^ 2) P0)
    (h_int_rhs : Integrable
      (fun z ↦ |logLikelihoodRatio pγ pγ0 z| ^ 3 * Real.exp |logLikelihoodRatio pγ pγ0 z|) P0) :
    |tiltedMass P0 pγ pγ0 -
        (1 + (∫ z, logLikelihoodRatio pγ pγ0 z ∂P0) +
          (1 / 2) * ∫ z, (logLikelihoodRatio pγ pγ0 z) ^ 2 ∂P0)| ≤
      (1 / 6) * ∫ z, |logLikelihoodRatio pγ pγ0 z| ^ 3 *
        Real.exp |logLikelihoodRatio pγ pγ0 z| ∂P0 := by
  have h1 : Integrable (fun z ↦ likelihoodRatio pγ pγ0 z - 1) P0 :=
    h_int_lr.sub (integrable_const 1)
  have h2 : Integrable (fun z ↦ likelihoodRatio pγ pγ0 z - 1 - logLikelihoodRatio pγ pγ0 z) P0 :=
    h1.sub h_int_log
  have h3 : Integrable (fun z ↦ (1 / 2) * (logLikelihoodRatio pγ pγ0 z) ^ 2) P0 :=
    h_int_sq.const_mul (1 / 2)
  have h_int_rem : Integrable (fun z ↦ likelihoodRatio pγ pγ0 z - 1 - logLikelihoodRatio pγ pγ0 z -
      (1 / 2) * (logLikelihoodRatio pγ pγ0 z) ^ 2) P0 := h2.sub h3
  have h_eq : tiltedMass P0 pγ pγ0 -
      (1 + (∫ z, logLikelihoodRatio pγ pγ0 z ∂P0) +
        (1 / 2) * ∫ z, (logLikelihoodRatio pγ pγ0 z) ^ 2 ∂P0) =
      ∫ z, (likelihoodRatio pγ pγ0 z - 1 - logLikelihoodRatio pγ pγ0 z -
        (1 / 2) * (logLikelihoodRatio pγ pγ0 z) ^ 2) ∂P0 := by
    rw [integral_sub h2 h3, integral_sub h1 h_int_log, integral_sub h_int_lr (integrable_const 1),
      tiltedMass_def, integral_const 1, probReal_univ, smul_eq_mul, mul_one,
      integral_const_mul (1 / 2)]
    ring
  rw [h_eq]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono h_int_rem.abs (h_int_rhs.const_mul (1 / 6)) fun z ↦ ?_).trans_eq
      (integral_const_mul (1 / 6) _))
  dsimp only
  rw [← exp_logLikelihoodRatio (h_pos z).1 (h_pos z).2, ← mul_assoc]
  exact abs_exp_sub_one_sub_linear_sub_sq_le (logLikelihoodRatio pγ pγ0 z)

/-- Exponential power bound for $\|Q_\gamma\|^n$: if $0 \le \|Q_\gamma\| \le 1 - c_2
\|\gamma - \gamma_0\|^2$, then $\|Q_\gamma\|^n \le \exp(-c_2 n \|\gamma - \gamma_0\|^2)$. -/
theorem tiltedMass_pow_le_exp_of_quadratic_le {F : Type*} [SeminormedAddCommGroup F]
    (P0 : Measure Z) (pγ pγ0 : Z → ℝ) {γ γ0 : F} {c₂ : ℝ} (n : ℕ)
    (h_nonneg : 0 ≤ tiltedMass P0 pγ pγ0)
    (h_quad : tiltedMass P0 pγ pγ0 ≤ 1 - c₂ * ‖γ - γ0‖ ^ 2) :
    (tiltedMass P0 pγ pγ0) ^ n ≤ Real.exp (-c₂ * (n : ℝ) * ‖γ - γ0‖ ^ 2) := by
  have h_one : tiltedMass P0 pγ pγ0 ≤ Real.exp (-c₂ * ‖γ - γ0‖ ^ 2) := by
    linarith [Real.add_one_le_exp (-c₂ * ‖γ - γ0‖ ^ 2)]
  refine (pow_le_pow_left₀ h_nonneg h_one n).trans_eq ?_
  rw [← Real.exp_natCast_mul]
  congr 1
  ring

/-- Product density factorization of the $n$-fold product misspecified tilted measure: when $P_0$
is $\sigma$-finite and $p_\gamma / p_{\gamma_0}$ is nonnegative everywhere and $P_0$-integrable,
$Q_\gamma^{\otimes n}$ has density $\prod_{i=1}^n (p_\gamma(z_i) / p_{\gamma_0}(z_i))$ with respect
to $P_0^{\otimes n}$. -/
theorem pi_misspecifiedTiltedMeasure_eq_withDensity (P0 : Measure Z) [SigmaFinite P0]
    {pγ pγ0 : Z → ℝ} (n : ℕ) (h_nn : ∀ z₀, 0 ≤ likelihoodRatio pγ pγ0 z₀)
    (h_int : Integrable (likelihoodRatio pγ pγ0) P0) :
    Measure.pi (fun _ : Fin n ↦ misspecifiedTiltedMeasure P0 pγ pγ0) =
      (Measure.pi (fun _ : Fin n ↦ P0)).withDensity
        (fun z : Fin n → Z ↦ ENNReal.ofReal (∏ i : Fin n, likelihoodRatio pγ pγ0 (z i))) := by
  have : IsFiniteMeasure (misspecifiedTiltedMeasure P0 pγ pγ0) :=
    isFiniteMeasure_withDensity_of_integrable h_nn h_int
  refine Measure.pi_eq fun s hs ↦ ?_
  have hs_pi : MeasurableSet (univ.pi s) := MeasurableSet.univ_pi hs
  have h_ind : ∀ i, Integrable ((s i).indicator (likelihoodRatio pγ pγ0)) P0 :=
    fun i ↦ h_int.indicator (hs i)
  have h_p_int : Integrable (fun z : Fin n → Z ↦
      ∏ i, (s i).indicator (likelihoodRatio pγ pγ0) (z i)) (Measure.pi (fun _ : Fin n ↦ P0)) :=
    Integrable.fintype_prod h_ind
  have h_ind_eq : (univ.pi s).indicator
      (fun z : Fin n → Z ↦ ENNReal.ofReal (∏ i : Fin n, likelihoodRatio pγ pγ0 (z i))) =
      fun z ↦ ENNReal.ofReal (∏ i, (s i).indicator (likelihoodRatio pγ pγ0) (z i)) := by
    ext z
    by_cases hz : z ∈ univ.pi s
    · simp only [indicator_of_mem hz]
      exact congrArg ENNReal.ofReal
        (Finset.prod_congr rfl fun i _ ↦ (indicator_of_mem (hz i trivial) _).symm)
    · simp only [indicator_of_notMem hz, mem_univ_pi, not_forall] at hz ⊢
      obtain ⟨i, hi⟩ := hz
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _), ENNReal.ofReal_zero]
  rw [withDensity_apply _ hs_pi, ← lintegral_indicator hs_pi, h_ind_eq,
    ← ofReal_integral_eq_lintegral_ofReal h_p_int
      (ae_of_all _ fun _ ↦ Finset.prod_nonneg fun _ _ ↦ indicator_nonneg (fun _ _ ↦ h_nn _) _),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg
      (fun _ _ ↦ integral_nonneg fun _ ↦ indicator_nonneg (fun _ _ ↦ h_nn _) _)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ofReal_integral_eq_lintegral_ofReal (h_ind i)
      (ae_of_all _ fun _ ↦ indicator_nonneg (fun _ _ ↦ h_nn _) _),
    misspecifiedTiltedMeasure_apply (hs i), ← lintegral_indicator (hs i)]
  refine lintegral_congr fun z₀ ↦ ?_
  by_cases hz₀ : z₀ ∈ s i <;> simp [hz₀]

/-- The Hellinger transform $\rho(\gamma_1, \gamma, s) = \int (p_{\gamma_0} / p_{\gamma_1})^s
(p_\gamma / p_{\gamma_0}) \, \mathrm{d}P_0$. -/
noncomputable def hellingerTransform (P0 : Measure Z) (pγ0 pγ1 pγ : Z → ℝ) (s : ℝ) : ℝ :=
  ∫ z, (pγ0 z / pγ1 z) ^ s * (pγ z / pγ0 z) ∂P0

/-- Unfolding equation for `ProbabilityTheory.hellingerTransform`. -/
lemma hellingerTransform_def (P0 : Measure Z) (pγ0 pγ1 pγ : Z → ℝ) (s : ℝ) :
    hellingerTransform P0 pγ0 pγ1 pγ s = ∫ z, (pγ0 z / pγ1 z) ^ s * (pγ z / pγ0 z) ∂P0 := rfl

private lemma hellingerTransform_self_eq_integral_exp (P0 : Measure Z) {pγ0 pγ1 : Z → ℝ}
    (h_pos : ∀ z, 0 < pγ0 z ∧ 0 < pγ1 z) (s : ℝ) :
    hellingerTransform P0 pγ0 pγ1 pγ1 (1 - s) =
      ∫ z, Real.exp (-s * logLikelihoodRatio pγ0 pγ1 z) ∂P0 := by
  rw [hellingerTransform_def]
  refine integral_congr_ae (ae_of_all P0 fun z ↦ ?_)
  dsimp only
  have h_ratio_pos : 0 < pγ0 z / pγ1 z := div_pos (h_pos z).1 (h_pos z).2
  have h_inv : pγ1 z / pγ0 z = (pγ0 z / pγ1 z) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, inv_div]
  have h_exp_eq : 1 - s + -1 = -s := by ring
  rw [h_inv, ← Real.rpow_add h_ratio_pos, h_exp_eq,
    Real.rpow_def_of_pos h_ratio_pos, logLikelihoodRatio_apply, mul_comm]

/-- Second-order upper bound for $\rho(\gamma_1, \gamma_1, 1 - s)$ for $s \in [0, 1]$:
$\rho(\gamma_1, \gamma_1, 1 - s) \le 1 - s \int L_1 \, \mathrm{d}P_0 + \frac{s^2}{2} \int L_1^2
e^{|L_1|} \, \mathrm{d}P_0$, where $L_1 = \log(p_{\gamma_0} / p_{\gamma_1})$. -/
theorem hellingerTransform_self_le_one_add (P0 : Measure Z) [IsProbabilityMeasure P0]
    {pγ0 pγ1 : Z → ℝ} (h_pos : ∀ z, 0 < pγ0 z ∧ 0 < pγ1 z) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (h_int_exp : Integrable (fun z ↦ Real.exp (-s * logLikelihoodRatio pγ0 pγ1 z)) P0)
    (h_int_log : Integrable (logLikelihoodRatio pγ0 pγ1) P0)
    (h_int_rem : Integrable
      (fun z ↦ (logLikelihoodRatio pγ0 pγ1 z) ^ 2 * Real.exp |logLikelihoodRatio pγ0 pγ1 z|) P0) :
    hellingerTransform P0 pγ0 pγ1 pγ1 (1 - s) ≤
      1 - s * (∫ z, logLikelihoodRatio pγ0 pγ1 z ∂P0) +
        (1 / 2) * s ^ 2 * ∫ z, (logLikelihoodRatio pγ0 pγ1 z) ^ 2 *
          Real.exp |logLikelihoodRatio pγ0 pγ1 z| ∂P0 := by
  rw [hellingerTransform_self_eq_integral_exp P0 h_pos s]
  have h_pt : ∀ z, Real.exp (-s * logLikelihoodRatio pγ0 pγ1 z) ≤
      1 - s * logLikelihoodRatio pγ0 pγ1 z + (1 / 2) * s ^ 2 *
        ((logLikelihoodRatio pγ0 pγ1 z) ^ 2 * Real.exp |logLikelihoodRatio pγ0 pγ1 z|) := by
    intro z
    let u := logLikelihoodRatio pγ0 pγ1 z
    have h_abs_le : |-s * u| ≤ |u| := by
      rw [abs_mul, abs_neg, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (abs_nonneg u) hs.2
    have h_rhs_le : (1 / 2) * (-s * u) ^ 2 * Real.exp |-s * u| ≤
        (1 / 2) * s ^ 2 * (u ^ 2 * Real.exp |u|) := by
      calc (1 / 2) * (-s * u) ^ 2 * Real.exp |-s * u|
          = ((1 / 2) * s ^ 2 * u ^ 2) * Real.exp |-s * u| := by ring
        _ ≤ ((1 / 2) * s ^ 2 * u ^ 2) * Real.exp |u| :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_abs_le) (by positivity)
        _ = (1 / 2) * s ^ 2 * (u ^ 2 * Real.exp |u|) := by ring
    linarith [(le_abs_self _).trans (abs_exp_sub_one_sub_le (-s * u))]
  have h1 : Integrable (fun z ↦ 1 - s * logLikelihoodRatio pγ0 pγ1 z) P0 :=
    (integrable_const 1).sub (h_int_log.const_mul s)
  have h2 : Integrable (fun z ↦ (1 / 2) * s ^ 2 *
      ((logLikelihoodRatio pγ0 pγ1 z) ^ 2 * Real.exp |logLikelihoodRatio pγ0 pγ1 z|)) P0 :=
    h_int_rem.const_mul ((1 / 2) * s ^ 2)
  have h12 : Integrable (fun z ↦ 1 - s * logLikelihoodRatio pγ0 pγ1 z + (1 / 2) * s ^ 2 *
      ((logLikelihoodRatio pγ0 pγ1 z) ^ 2 * Real.exp |logLikelihoodRatio pγ0 pγ1 z|)) P0 :=
    h1.add h2
  refine (integral_mono h_int_exp h12 h_pt).trans_eq ?_
  rw [integral_add h1 h2, integral_sub (integrable_const 1) (h_int_log.const_mul s),
    integral_const 1, probReal_univ, smul_eq_mul, mul_one, integral_const_mul s,
    integral_const_mul ((1 / 2) * s ^ 2)]

/-- Existence of $s \in (0, 1)$ with $\rho(\gamma_1, \gamma_1, s) < 1$ when
$\int \log(p_{\gamma_0} / p_{\gamma_1}) \, \mathrm{d}P_0 > 0$. -/
theorem exists_hellingerTransform_lt_one (P0 : Measure Z) [IsProbabilityMeasure P0]
    {pγ0 pγ1 : Z → ℝ} (h_pos : ∀ z, 0 < pγ0 z ∧ 0 < pγ1 z)
    (h_int_exp : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun z ↦ Real.exp (-s * logLikelihoodRatio pγ0 pγ1 z)) P0)
    (h_int_log : Integrable (logLikelihoodRatio pγ0 pγ1) P0)
    (h_int_rem : Integrable
      (fun z ↦ (logLikelihoodRatio pγ0 pγ1 z) ^ 2 * Real.exp |logLikelihoodRatio pγ0 pγ1 z|) P0)
    (h_kl_pos : 0 < ∫ z, logLikelihoodRatio pγ0 pγ1 z ∂P0) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, hellingerTransform P0 pγ0 pγ1 pγ1 s < 1 := by
  let K := ∫ z, logLikelihoodRatio pγ0 pγ1 z ∂P0
  let M := ∫ z, (logLikelihoodRatio pγ0 pγ1 z) ^ 2 * Real.exp |logLikelihoodRatio pγ0 pγ1 z| ∂P0
  have hM_nn : 0 ≤ M := integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  let t := min (1 / 2) (K / (M + 1))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos h_kl_pos (by linarith))
  have ht_lt : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_pos.le, ht_lt.le⟩
  refine ⟨1 - t, ⟨by linarith, by linarith⟩, ?_⟩
  have h_bound := hellingerTransform_self_le_one_add P0 h_pos ht_Icc (h_int_exp t ht_Icc)
    h_int_log h_int_rem
  have h_mul_le : t * (M + 1) ≤ K := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  have h_half : t ≤ 1 / 2 := min_le_left _ _
  have h_quad : (1 / 2) * t ^ 2 * M < t * K := by nlinarith
  linarith

/-- Change-of-measure integrability of $(p_{\gamma_0} / p_{\gamma_1})^s$ under the misspecified
tilted measure $Q_\gamma$ from $P_0$-integrability of $(p_{\gamma_0} / p_{\gamma_1})^s
(p_\gamma / p_{\gamma_0})$. -/
theorem integrable_rpow_div_misspecifiedTiltedMeasure (P0 : Measure Z) {pγ0 pγ1 pγ : Z → ℝ}
    {s : ℝ} (h_lr_meas : Measurable (likelihoodRatio pγ pγ0))
    (h_lr_nonneg : ∀ z, 0 ≤ likelihoodRatio pγ pγ0 z)
    (h_rho_int : Integrable (fun z ↦ (pγ0 z / pγ1 z) ^ s * (pγ z / pγ0 z)) P0) :
    Integrable (fun z : Z ↦ (pγ0 z / pγ1 z) ^ s) (misspecifiedTiltedMeasure P0 pγ pγ0) := by
  rw [misspecifiedTiltedMeasure_def, integrable_withDensity_iff_integrable_smul'
    h_lr_meas.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine h_rho_int.congr (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (h_lr_nonneg z), smul_eq_mul, likelihoodRatio_apply, mul_comm]

/-- Product factorization of fractional likelihood ratios under the $n$-fold product misspecified
tilted measure $Q_\gamma^{\otimes n}$: whenever $p_{\gamma_0}, p_{\gamma_1} > 0$,
$p_\gamma / p_{\gamma_0} \ge 0$ is measurable and $P_0$-integrable, and
$(p_{\gamma_0} / p_{\gamma_1})^s (p_\gamma / p_{\gamma_0})$ is $P_0$-integrable,
$\int_{\mathcal{Z}^n} \prod_{i=1}^n (p_{\gamma_0}(z_i) / p_{\gamma_1}(z_i))^s \,
\mathrm{d}Q_\gamma^{\otimes n}(z) = \rho(\gamma_1, \gamma, s)^n$. -/
theorem integral_prod_rpow_tilted_pi_eq_pow (P0 : Measure Z) {pγ0 pγ1 pγ : Z → ℝ} (n : ℕ) (s : ℝ)
    (h_pos : ∀ z, 0 < pγ0 z ∧ 0 < pγ1 z) (h_lr_meas : Measurable (likelihoodRatio pγ pγ0))
    (h_lr_nonneg : ∀ z, 0 ≤ likelihoodRatio pγ pγ0 z)
    (h_lr_int : Integrable (likelihoodRatio pγ pγ0) P0)
    (h_rho_int : Integrable (fun z ↦ (pγ0 z / pγ1 z) ^ s * (pγ z / pγ0 z)) P0) :
    (∫ z : Fin n → Z, (∏ i : Fin n, (pγ0 (z i) / pγ1 (z i)) ^ s)
        ∂Measure.pi (fun _ : Fin n ↦ misspecifiedTiltedMeasure P0 pγ pγ0)) =
      (hellingerTransform P0 pγ0 pγ1 pγ s) ^ n := by
  have : IsFiniteMeasure (misspecifiedTiltedMeasure P0 pγ pγ0) :=
    isFiniteMeasure_withDensity_of_integrable h_lr_nonneg h_lr_int
  have h_nn : ∀ z, 0 ≤ (pγ0 z / pγ1 z) ^ s :=
    fun z ↦ (Real.rpow_pos_of_pos (div_pos (h_pos z).1 (h_pos z).2) s).le
  have h_div_nn : ∀ z, 0 ≤ pγ z / pγ0 z :=
    fun z ↦ by simpa [likelihoodRatio_apply] using h_lr_nonneg z
  have h_fac := integrable_rpow_div_misspecifiedTiltedMeasure P0 h_lr_meas h_lr_nonneg h_rho_int
  rw [integral_fintype_prod_eq_pow (f := fun z ↦ (pγ0 z / pγ1 z) ^ s), Fintype.card_fin]
  congr 1
  rw [hellingerTransform_def, ← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg h_nn)
      (integral_nonneg fun z ↦ mul_nonneg (h_nn z) (h_div_nn z)),
    ofReal_integral_eq_lintegral_ofReal h_fac (ae_of_all _ h_nn),
    ofReal_integral_eq_lintegral_ofReal h_rho_int
      (ae_of_all _ fun z ↦ mul_nonneg (h_nn z) (h_div_nn z)),
    misspecifiedTiltedMeasure_def,
    lintegral_withDensity_eq_lintegral_mul₀' h_lr_meas.ennreal_ofReal.aemeasurable
      h_fac.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
  refine lintegral_congr fun z ↦ ?_
  rw [Pi.mul_apply, likelihoodRatio_apply, ← ENNReal.ofReal_mul (h_div_nn z), mul_comm]

/-- Hellinger-transform Type-II error bound for the $n$-sample likelihood-ratio test $\phi_n$ under
the product tilted measure $Q_\gamma^{\otimes n}$:
$\int_{\mathcal{Z}^n} (1 - \phi_n(z)) \, \mathrm{d}Q_\gamma^{\otimes n}(z) \le
\rho(\gamma_1, \gamma, s)^n$. -/
theorem integral_one_sub_logRatioTest_tilted_pi_le_pow (P0 : Measure Z) {pγ0 pγ1 pγ : Z → ℝ}
    (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (h_pos : ∀ z, 0 < pγ0 z ∧ 0 < pγ1 z)
    (h_lr_meas : Measurable (likelihoodRatio pγ pγ0))
    (h_lr_nonneg : ∀ z, 0 ≤ likelihoodRatio pγ pγ0 z)
    (h_lr_int : Integrable (likelihoodRatio pγ pγ0) P0)
    (h_llr_meas : Measurable (logLikelihoodRatio pγ0 pγ1))
    (h_rho_int : Integrable (fun z ↦ (pγ0 z / pγ1 z) ^ s * (pγ z / pγ0 z)) P0) :
    (∫ z : Fin n → Z, (1 - logRatioTest (logLikelihoodRatio pγ0 pγ1) z)
        ∂Measure.pi (fun _ : Fin n ↦ misspecifiedTiltedMeasure P0 pγ pγ0)) ≤
      (hellingerTransform P0 pγ0 pγ1 pγ s) ^ n := by
  let Qγ := misspecifiedTiltedMeasure P0 pγ pγ0
  have : IsFiniteMeasure Qγ := isFiniteMeasure_withDensity_of_integrable h_lr_nonneg h_lr_int
  let Qn := Measure.pi (fun _ : Fin n ↦ Qγ)
  have h_compl_meas : Measurable (fun z : Fin n → Z ↦
      1 - logRatioTest (logLikelihoodRatio pγ0 pγ1) z) := by
    refine measurable_const.sub (Measurable.ite (measurableSet_lt ?_ measurable_const)
      measurable_const measurable_const)
    exact Finset.measurable_sum Finset.univ fun i _ ↦ h_llr_meas.comp (measurable_pi_apply i)
  have h_compl_int : Integrable (fun z : Fin n → Z ↦
      1 - logRatioTest (logLikelihoodRatio pγ0 pγ1) z) Qn := by
    refine Integrable.of_bound h_compl_meas.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, logRatioTest_apply]
    split_ifs <;> norm_num
  have h_prod_int : Integrable (fun z : Fin n → Z ↦ ∏ i : Fin n, (pγ0 (z i) / pγ1 (z i)) ^ s) Qn :=
    Integrable.fintype_prod fun _ ↦
      integrable_rpow_div_misspecifiedTiltedMeasure P0 h_lr_meas h_lr_nonneg h_rho_int
  exact (integral_mono h_compl_int h_prod_int fun z ↦
    one_sub_logRatioTest_le_prod_rpow h_pos z hs).trans_eq
      (integral_prod_rpow_tilted_pi_eq_pow P0 n s h_pos h_lr_meas h_lr_nonneg h_lr_int h_rho_int)

/-- Exponential Type-II error bound under $Q_{\gamma_1}^{\otimes n}$ when
$\int \log(p_{\gamma_0} / p_{\gamma_1}) \, \mathrm{d}P_0 > 0$: there exists $u < 1$ such that
$\int_{\mathcal{Z}^n} (1 - \phi_n(z)) \, \mathrm{d}Q_{\gamma_1}^{\otimes n}(z) \le u^n$ for all
$n \in \mathbb{N}$. -/
theorem exists_integral_one_sub_logRatioTest_tilted_pi_le_pow_lt_one (P0 : Measure Z)
    [IsProbabilityMeasure P0] {pγ0 pγ1 : Z → ℝ} (h_pos : ∀ z, 0 < pγ0 z ∧ 0 < pγ1 z)
    (h_lr_meas : Measurable (likelihoodRatio pγ1 pγ0))
    (h_lr_int : Integrable (likelihoodRatio pγ1 pγ0) P0)
    (h_llr_meas : Measurable (logLikelihoodRatio pγ0 pγ1))
    (h_int_exp : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun z ↦ Real.exp (-s * logLikelihoodRatio pγ0 pγ1 z)) P0)
    (h_int_log : Integrable (logLikelihoodRatio pγ0 pγ1) P0)
    (h_int_rem : Integrable
      (fun z ↦ (logLikelihoodRatio pγ0 pγ1 z) ^ 2 * Real.exp |logLikelihoodRatio pγ0 pγ1 z|) P0)
    (h_kl_pos : 0 < ∫ z, logLikelihoodRatio pγ0 pγ1 z ∂P0) :
    ∃ u < (1 : ℝ), ∀ n : ℕ,
      (∫ z : Fin n → Z, (1 - logRatioTest (logLikelihoodRatio pγ0 pγ1) z)
          ∂Measure.pi (fun _ : Fin n ↦ misspecifiedTiltedMeasure P0 pγ1 pγ0)) ≤ u ^ n := by
  obtain ⟨s, hs, h_lt⟩ := exists_hellingerTransform_lt_one P0 h_pos h_int_exp h_int_log h_int_rem
    h_kl_pos
  have h_lr_nonneg : ∀ z, 0 ≤ likelihoodRatio pγ1 pγ0 z :=
    fun z ↦ div_nonneg (h_pos z).2.le (h_pos z).1.le
  have h_rho_int : Integrable (fun z ↦ (pγ0 z / pγ1 z) ^ s * (pγ1 z / pγ0 z)) P0 := by
    have h1ms : 1 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    refine (h_int_exp (1 - s) h1ms).congr (ae_of_all _ fun z ↦ ?_)
    dsimp only
    have h_ratio_pos : 0 < pγ0 z / pγ1 z := div_pos (h_pos z).1 (h_pos z).2
    have h_inv : pγ1 z / pγ0 z = (pγ0 z / pγ1 z) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, inv_div]
    have h_exp_eq : s + -1 = -(1 - s) := by ring
    rw [h_inv, ← Real.rpow_add h_ratio_pos, h_exp_eq,
      Real.rpow_def_of_pos h_ratio_pos, logLikelihoodRatio_apply, mul_comm]
  exact ⟨hellingerTransform P0 pγ0 pγ1 pγ1 s, h_lt, fun n ↦
    integral_one_sub_logRatioTest_tilted_pi_le_pow P0 n hs.1.le h_pos h_lr_meas h_lr_nonneg
      h_lr_int h_llr_meas h_rho_int⟩

end TiltedMeasureHellingerBounds

end ProbabilityTheory
