module

public import PaperLib.Probability.Decision.RiskMeasure
public import TauCeti.Data.Fin.Tuple.OrderStatistic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Quantile.Map

/-!
# Spectral Risk Measures, Kusuoka Representations, and Discrete Variational Duality

This module develops continuous and discrete spectral risk measures (SRMs), classical parametric
risk spectra ($\mathrm{CVaR}$, Wang power distortion, Gini, and mean-$\mathrm{CVaR}$), averaged
spectral risk functionals, the discrete Rockafellar–Uryasev variational formula and linear
programming epigraph characterization of discrete $\mathrm{CVaR}$, the Wang–Xu summation-by-parts
$\mathrm{CVaR}$ decomposition and Acerbi's coherence theorem for discrete order-statistic SRMs,
and piecewise-constant step risk spectra linked to finite Kusuoka representations via the
lower-triangular Kusuoka transition matrix.

## Main declarations

* `ProbabilityTheory.IsRiskSpectrum`, `ProbabilityTheory.spectralRiskMeasure`,
  `ProbabilityTheory.avgSpectralRiskMeasure`: risk spectra on $[0, 1)$, spectral risk measures,
  and mixture-averaged spectral risk functionals.
* `ProbabilityTheory.cvarSpectrum`, `ProbabilityTheory.wangSpectrum`,
  `ProbabilityTheory.giniSpectrum`, `ProbabilityTheory.meanCVaRSpectrum`: classical parametric
  risk spectra with normalization, monotonicity, and Lipschitz regularity
  (`ProbabilityTheory.abs_wangSpectrum_sub_le`, `ProbabilityTheory.abs_giniSpectrum_sub_le`).
* `ProbabilityTheory.discreteOrderSRM`, `ProbabilityTheory.discreteCVaR`,
  `ProbabilityTheory.discreteRUObj`, `ProbabilityTheory.cvarWeight`: discrete order-statistic
  SRMs, discrete $\mathrm{CVaR}$, Rockafellar–Uryasev objective, and $\mathrm{CVaR}$ mixture
  weights.
* `ProbabilityTheory.discreteCVaR_le_discreteRUObj`,
  `ProbabilityTheory.discreteRUObj_orderStatistic_eq_discreteCVaR`,
  `ProbabilityTheory.isLeast_range_discreteRUObj`,
  `ProbabilityTheory.discreteCVaR_eq_sInf_epigraph`,
  `ProbabilityTheory.isCoherentRiskMeasure_discreteCVaR`: discrete Rockafellar–Uryasev theorem,
  LP epigraph duality, and coherence of discrete $\mathrm{CVaR}$.
* `ProbabilityTheory.discreteOrderSRM_eq_sum_cvarWeight_mul_discreteCVaR`,
  `ProbabilityTheory.isCoherentRiskMeasure_discreteOrderSRM`: Wang–Xu $\mathrm{CVaR}$
  decomposition and Acerbi's coherence theorem for discrete order-statistic SRMs, with a sharpness
  counterexample on `Fin 2`.
* `ProbabilityTheory.stepSpectrum`, `ProbabilityTheory.kusuokaTransitionMatrix`,
  `ProbabilityTheory.kusuokaWeight`: piecewise-constant step risk spectra, Kusuoka transition
  matrix, and exact finite Kusuoka representation of step spectra.

## References

* Tobias Fissler, Hajo Holzmann, *Measurability of functionals and of ideal point forecasts*,
  arXiv:2203.08635 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators

namespace ProbabilityTheory

/-! ### Continuous risk spectra and spectral risk measures -/

section ContinuousSpectra

/-- A **risk spectrum** is a nonnegative, nondecreasing real function on `[0, 1)` whose Lebesgue
integral over `(0, 1)` equals `1`. Using `[0, 1)` accommodates unbounded $L^1$ spectra such as
Wang's power distortion $\sigma_s(t) = s (1 - t)^{s - 1}$ for $s \in (0, 1)$ that diverge as
$t \to 1^-$. -/
def IsRiskSpectrum (σ : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ σ t) ∧ MonotoneOn σ (Set.Ico (0 : ℝ) 1) ∧
    ∫ t in Set.Ioo (0 : ℝ) 1, σ t = 1

/-- Definitional equality for `ProbabilityTheory.IsRiskSpectrum`. -/
lemma isRiskSpectrum_def (σ : ℝ → ℝ) :
    IsRiskSpectrum σ = ((∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ σ t) ∧ MonotoneOn σ (Set.Ico (0 : ℝ) 1) ∧
      ∫ t in Set.Ioo (0 : ℝ) 1, σ t = 1) := by rfl

/-- Equivalence characterization of `ProbabilityTheory.IsRiskSpectrum`. -/
@[simp, grind =] lemma isRiskSpectrum_iff {σ : ℝ → ℝ} :
    IsRiskSpectrum σ ↔ (∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ σ t) ∧ MonotoneOn σ (Set.Ico (0 : ℝ) 1) ∧
      ∫ t in Set.Ioo (0 : ℝ) 1, σ t = 1 := by rfl

/-- Nonnegativity of a risk spectrum on `[0, 1)`. -/
lemma IsRiskSpectrum.nonneg {σ : ℝ → ℝ} (hσ : IsRiskSpectrum σ) :
    ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ σ t := hσ.1

/-- Nonnegativity of a risk spectrum on `(0, 1)`. -/
lemma IsRiskSpectrum.nonneg_of_mem_Ioo {σ : ℝ → ℝ} (hσ : IsRiskSpectrum σ)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ σ t := hσ.1 t ⟨ht.1.le, ht.2⟩

/-- Monotonicity of a risk spectrum on `[0, 1)`. -/
lemma IsRiskSpectrum.monotoneOn {σ : ℝ → ℝ} (hσ : IsRiskSpectrum σ) :
    MonotoneOn σ (Set.Ico (0 : ℝ) 1) := hσ.2.1

/-- Unit normalization of a risk spectrum on `(0, 1)`. -/
lemma IsRiskSpectrum.setIntegral_eq_one {σ : ℝ → ℝ} (hσ : IsRiskSpectrum σ) :
    ∫ t in Set.Ioo (0 : ℝ) 1, σ t = 1 := hσ.2.2

/-- Every risk spectrum is Lebesgue integrable on `(0, 1)`. -/
theorem IsRiskSpectrum.integrableOn {σ : ℝ → ℝ} (hσ : IsRiskSpectrum σ) :
    IntegrableOn σ (Set.Ioo (0 : ℝ) 1) :=
  integrable_of_integral_eq_one hσ.setIntegral_eq_one

/-- Risk spectra are closed under convex combinations `(1 - lam) * σ₁ + lam * σ₂`. -/
theorem IsRiskSpectrum.convex_comb {σ₁ σ₂ : ℝ → ℝ} (h₁ : IsRiskSpectrum σ₁)
    (h₂ : IsRiskSpectrum σ₂) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsRiskSpectrum (fun t ↦ (1 - lam) * σ₁ t + lam * σ₂ t) := by
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
  refine ⟨fun t ht ↦ add_nonneg (mul_nonneg h1lam (h₁.nonneg t ht))
      (mul_nonneg hlam.1 (h₂.nonneg t ht)),
    fun t₁ ht₁ t₂ ht₂ hle ↦ add_le_add
      (mul_le_mul_of_nonneg_left (h₁.monotoneOn ht₁ ht₂ hle) h1lam)
      (mul_le_mul_of_nonneg_left (h₂.monotoneOn ht₁ ht₂ hle) hlam.1), ?_⟩
  rw [integral_add (h₁.integrableOn.const_mul (1 - lam)) (h₂.integrableOn.const_mul lam),
    integral_const_mul, integral_const_mul, h₁.setIntegral_eq_one, h₂.setIntegral_eq_one]
  ring

/-- The constant function `1` is a risk spectrum (corresponding to expectation). -/
theorem isRiskSpectrum_const_one : IsRiskSpectrum (fun _ ↦ (1 : ℝ)) :=
  ⟨fun _ _ ↦ zero_le_one, monotoneOn_const, by simp [Measure.real, Real.volume_Ioo]⟩

/-- Positive witness for `ProbabilityTheory.IsRiskSpectrum`. -/
theorem exists_isRiskSpectrum : ∃ σ : ℝ → ℝ, IsRiskSpectrum σ :=
  ⟨fun _ ↦ 1, isRiskSpectrum_const_one⟩

/-- Negative witness for `ProbabilityTheory.IsRiskSpectrum`: the zero function is not normalized. -/
theorem exists_not_isRiskSpectrum : ∃ σ : ℝ → ℝ, ¬ IsRiskSpectrum σ :=
  ⟨fun _ ↦ 0, fun h ↦ by have h1 := h.setIntegral_eq_one; simp at h1⟩

/-- The **spectral risk measure** associated with spectrum `σ : ℝ → ℝ` evaluated on a Borel
measure `μ` on `ℝ`: `∫ t in Set.Ioo 0 1, σ t * μ.quantile t`. -/
noncomputable def spectralRiskMeasure (σ : ℝ → ℝ) (μ : Measure ℝ) : ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) 1, σ t * μ.quantile t

/-- Definitional equality for `ProbabilityTheory.spectralRiskMeasure`. -/
lemma spectralRiskMeasure_def (σ : ℝ → ℝ) :
    spectralRiskMeasure σ = fun μ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, σ t * μ.quantile t := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.spectralRiskMeasure`. -/
@[simp, grind =] lemma spectralRiskMeasure_apply (σ : ℝ → ℝ) (μ : Measure ℝ) :
    spectralRiskMeasure σ μ = ∫ t in Set.Ioo (0 : ℝ) 1, σ t * μ.quantile t := by rfl

/-- The constant-one spectrum reproduces the expectation `∫ x, x ∂μ` of a probability law `μ`. -/
theorem spectralRiskMeasure_const_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    spectralRiskMeasure (fun _ ↦ 1) μ = ∫ x, x ∂μ := by
  simp only [spectralRiskMeasure_apply, one_mul, Measure.setIntegral_quantile_eq_integral]

/-- **Quantile monotonicity of spectral risk measures**: if `σ ≥ 0` on `(0, 1)` and
`μ.quantile ≤ ν.quantile` on `(0, 1)`, then `spectralRiskMeasure σ μ ≤ spectralRiskMeasure σ ν`. -/
theorem spectralRiskMeasure_mono_of_quantile_le {σ : ℝ → ℝ} {μ ν : Measure ℝ}
    (hσ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ σ t)
    (hμ : IntegrableOn (fun t ↦ σ t * μ.quantile t) (Set.Ioo (0 : ℝ) 1))
    (hν : IntegrableOn (fun t ↦ σ t * ν.quantile t) (Set.Ioo (0 : ℝ) 1))
    (hle : ∀ t ∈ Set.Ioo (0 : ℝ) 1, μ.quantile t ≤ ν.quantile t) :
    spectralRiskMeasure σ μ ≤ spectralRiskMeasure σ ν :=
  setIntegral_mono_on hμ hν measurableSet_Ioo fun t ht ↦
    mul_le_mul_of_nonneg_left (hle t ht) (hσ t ht)

/-- **First-order stochastic dominance monotonicity**: if `cdf ν ≤ cdf μ` everywhere and `σ ≥ 0`
on `(0, 1)`, then `spectralRiskMeasure σ μ ≤ spectralRiskMeasure σ ν`. -/
theorem spectralRiskMeasure_mono_of_cdf_le {σ : ℝ → ℝ} {μ ν : Measure ℝ}
    (hσ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ σ t)
    (hμ : IntegrableOn (fun t ↦ σ t * μ.quantile t) (Set.Ioo (0 : ℝ) 1))
    (hν : IntegrableOn (fun t ↦ σ t * ν.quantile t) (Set.Ioo (0 : ℝ) 1))
    (hcdf : ∀ x : ℝ, cdf ν x ≤ cdf μ x) :
    spectralRiskMeasure σ μ ≤ spectralRiskMeasure σ ν :=
  spectralRiskMeasure_mono_of_quantile_le hσ hμ hν fun t ht ↦
    (Measure.cdf_le_iff_quantile_le μ ν).mp hcdf t ht.1 ht.2

/-- **Cash-translation equivariance of spectral risk measures**: translating a probability law `μ`
by `c` shifts `spectralRiskMeasure σ μ` by `c` whenever `∫_{Ioo 0 1} σ = 1` and `σ * μ.quantile`
is integrable on `(0, 1)`. -/
theorem spectralRiskMeasure_map_add_const {σ : ℝ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hσ : ∫ t in Set.Ioo (0 : ℝ) 1, σ t = 1)
    (h_int : IntegrableOn (fun t ↦ σ t * μ.quantile t) (Set.Ioo (0 : ℝ) 1)) (c : ℝ) :
    spectralRiskMeasure σ (μ.map (· + c)) = spectralRiskMeasure σ μ + c := by
  have hq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      σ t * (μ.map (· + c)).quantile t = σ t * μ.quantile t + c * σ t := fun t ht ↦ by
    rw [Measure.quantile_map_of_monotone (fun _ _ h ↦ add_le_add_left h c)
      (continuous_id.add continuous_const) ht.1 ht.2]; ring
  rw [spectralRiskMeasure_apply, spectralRiskMeasure_apply,
    setIntegral_congr_fun measurableSet_Ioo hq,
    integral_add h_int ((integrable_of_integral_eq_one hσ).const_mul c),
    integral_const_mul, hσ, mul_one]

/-- **Positive homogeneity of spectral risk measures**: scaling a probability law `μ` by `c ≥ 0`
scales `spectralRiskMeasure σ μ` by `c`. -/
theorem spectralRiskMeasure_map_const_mul (σ : ℝ → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {c : ℝ} (hc : 0 ≤ c) :
    spectralRiskMeasure σ (μ.map (c * ·)) = c * spectralRiskMeasure σ μ := by
  have hq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      σ t * (μ.map (c * ·)).quantile t = c * (σ t * μ.quantile t) := fun t ht ↦ by
    rw [Measure.quantile_map_const_mul hc ht.1 ht.2]; ring
  rw [spectralRiskMeasure_apply, spectralRiskMeasure_apply,
    setIntegral_congr_fun measurableSet_Ioo hq, integral_const_mul]

/-- A normalized spectrum assigns a deterministic loss `Measure.dirac a` risk equal to `a`. -/
theorem spectralRiskMeasure_dirac {σ : ℝ → ℝ} (hσ : ∫ t in Set.Ioo (0 : ℝ) 1, σ t = 1) (a : ℝ) :
    spectralRiskMeasure σ (Measure.dirac a) = a := by
  have hq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (Measure.dirac a).quantile t = a := fun t ht ↦
    le_antisymm ((Measure.quantile_le_iff _ ht.1 ht.2).mpr (by
      rw [cdf_eq_real, Measure.dirac_real_apply_of_mem (mem_Iic.mpr le_rfl)]; exact ht.2.le))
      (le_of_not_gt fun hlt ↦ by
        have hcdf := Measure.le_cdf_quantile (Measure.dirac a) ht.2
        have h0 : (Measure.dirac a).real (Iic ((Measure.dirac a).quantile t)) = 0 := by
          simp [Measure.real, hlt.not_ge]
        rw [cdf_eq_real, h0] at hcdf
        exact ht.1.not_ge hcdf)
  rw [spectralRiskMeasure_apply, setIntegral_congr_fun measurableSet_Ioo
    fun t ht ↦ by rw [hq t ht, mul_comm], integral_const_mul, hσ, mul_one]

/-- Additivity of `spectralRiskMeasure` in the risk spectrum `σ`. -/
theorem spectralRiskMeasure_add_spectrum {σ₁ σ₂ : ℝ → ℝ} {μ : Measure ℝ}
    (h₁ : IntegrableOn (fun t ↦ σ₁ t * μ.quantile t) (Set.Ioo (0 : ℝ) 1))
    (h₂ : IntegrableOn (fun t ↦ σ₂ t * μ.quantile t) (Set.Ioo (0 : ℝ) 1)) :
    spectralRiskMeasure (fun t ↦ σ₁ t + σ₂ t) μ =
      spectralRiskMeasure σ₁ μ + spectralRiskMeasure σ₂ μ := by
  simp only [spectralRiskMeasure_apply, add_mul]; exact integral_add h₁ h₂

/-- Scalar homogeneity of `spectralRiskMeasure` in the risk spectrum `σ`. -/
theorem spectralRiskMeasure_const_mul_spectrum (c : ℝ) (σ : ℝ → ℝ) (μ : Measure ℝ) :
    spectralRiskMeasure (fun t ↦ c * σ t) μ = c * spectralRiskMeasure σ μ := by
  simp only [spectralRiskMeasure_apply, mul_assoc]; exact integral_const_mul c _

/-- **Averaged spectral risk measure**: integral of `s ↦ spectralRiskMeasure (σ s) μ` against a
mixing measure `Q` on a parameter space `S`. -/
noncomputable def avgSpectralRiskMeasure {S : Type*} [MeasurableSpace S]
    (σ : S → ℝ → ℝ) (Q : Measure S) (μ : Measure ℝ) : ℝ :=
  ∫ s, spectralRiskMeasure (σ s) μ ∂Q

/-- Definitional equality for `ProbabilityTheory.avgSpectralRiskMeasure`. -/
lemma avgSpectralRiskMeasure_def {S : Type*} [MeasurableSpace S]
    (σ : S → ℝ → ℝ) (Q : Measure S) :
    avgSpectralRiskMeasure σ Q = fun μ ↦ ∫ s, spectralRiskMeasure (σ s) μ ∂Q := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.avgSpectralRiskMeasure`. -/
@[simp, grind =] lemma avgSpectralRiskMeasure_apply {S : Type*} [MeasurableSpace S]
    (σ : S → ℝ → ℝ) (Q : Measure S) (μ : Measure ℝ) :
    avgSpectralRiskMeasure σ Q μ = ∫ s, spectralRiskMeasure (σ s) μ ∂Q := by rfl

/-- Averaging against a Dirac mixing measure recovers the single spectral risk measure. -/
theorem avgSpectralRiskMeasure_dirac {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (σ : S → ℝ → ℝ) (s₀ : S) (μ : Measure ℝ) :
    avgSpectralRiskMeasure σ (Measure.dirac s₀) μ = spectralRiskMeasure (σ s₀) μ := by
  rw [avgSpectralRiskMeasure_apply, integral_dirac]

/-- Quantile monotonicity of `ProbabilityTheory.avgSpectralRiskMeasure`. -/
theorem avgSpectralRiskMeasure_mono_of_quantile_le {S : Type*} [MeasurableSpace S]
    {σ : S → ℝ → ℝ} {Q : Measure S} {μ ν : Measure ℝ}
    (hσ : ∀ᵐ s ∂Q, ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ σ s t)
    (hμ_inner : ∀ᵐ s ∂Q, IntegrableOn (fun t ↦ σ s t * μ.quantile t) (Set.Ioo (0 : ℝ) 1))
    (hν_inner : ∀ᵐ s ∂Q, IntegrableOn (fun t ↦ σ s t * ν.quantile t) (Set.Ioo (0 : ℝ) 1))
    (hμ_outer : Integrable (fun s ↦ spectralRiskMeasure (σ s) μ) Q)
    (hν_outer : Integrable (fun s ↦ spectralRiskMeasure (σ s) ν) Q)
    (hle : ∀ t ∈ Set.Ioo (0 : ℝ) 1, μ.quantile t ≤ ν.quantile t) :
    avgSpectralRiskMeasure σ Q μ ≤ avgSpectralRiskMeasure σ Q ν :=
  integral_mono_ae hμ_outer hν_outer <| by
    filter_upwards [hσ, hμ_inner, hν_inner] with s hs hμs hνs
    exact spectralRiskMeasure_mono_of_quantile_le hs hμs hνs hle

/-- Cash-translation equivariance of `ProbabilityTheory.avgSpectralRiskMeasure` under a
probability mixing measure `Q`. -/
theorem avgSpectralRiskMeasure_map_add_const {S : Type*} [MeasurableSpace S]
    {σ : S → ℝ → ℝ} {Q : Measure S} [IsProbabilityMeasure Q]
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hσ : ∀ᵐ s ∂Q, ∫ t in Set.Ioo (0 : ℝ) 1, σ s t = 1)
    (h_inner : ∀ᵐ s ∂Q, IntegrableOn (fun t ↦ σ s t * μ.quantile t) (Set.Ioo (0 : ℝ) 1))
    (h_outer : Integrable (fun s ↦ spectralRiskMeasure (σ s) μ) Q) (c : ℝ) :
    avgSpectralRiskMeasure σ Q (μ.map (· + c)) = avgSpectralRiskMeasure σ Q μ + c := by
  have hae : (fun s ↦ spectralRiskMeasure (σ s) (μ.map (· + c))) =ᵐ[Q]
      fun s ↦ spectralRiskMeasure (σ s) μ + c := by
    filter_upwards [hσ, h_inner] with s hs hint
    exact spectralRiskMeasure_map_add_const hs hint c
  rw [avgSpectralRiskMeasure_apply, avgSpectralRiskMeasure_apply, integral_congr_ae hae,
    integral_add h_outer (integrable_const c), integral_const, probReal_univ, one_smul]

/-- Positive homogeneity of `ProbabilityTheory.avgSpectralRiskMeasure` in the loss law `μ`. -/
theorem avgSpectralRiskMeasure_map_const_mul {S : Type*} [MeasurableSpace S]
    (σ : S → ℝ → ℝ) (Q : Measure S) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {c : ℝ} (hc : 0 ≤ c) :
    avgSpectralRiskMeasure σ Q (μ.map (c * ·)) = c * avgSpectralRiskMeasure σ Q μ := by
  simp only [avgSpectralRiskMeasure_apply, spectralRiskMeasure_map_const_mul _ μ hc]
  exact integral_const_mul c _

/-- Additivity of `ProbabilityTheory.avgSpectralRiskMeasure` in the mixing measure `Q`. -/
theorem avgSpectralRiskMeasure_add_measure {S : Type*} [MeasurableSpace S]
    {σ : S → ℝ → ℝ} {Q₁ Q₂ : Measure S} {μ : Measure ℝ}
    (h₁ : Integrable (fun s ↦ spectralRiskMeasure (σ s) μ) Q₁)
    (h₂ : Integrable (fun s ↦ spectralRiskMeasure (σ s) μ) Q₂) :
    avgSpectralRiskMeasure σ (Q₁ + Q₂) μ =
      avgSpectralRiskMeasure σ Q₁ μ + avgSpectralRiskMeasure σ Q₂ μ :=
  integral_add_measure h₁ h₂

/-- Scaling of `ProbabilityTheory.avgSpectralRiskMeasure` in the mixing measure `Q`. -/
theorem avgSpectralRiskMeasure_smul_measure {S : Type*} [MeasurableSpace S]
    (σ : S → ℝ → ℝ) (Q : Measure S) (μ : Measure ℝ) (c : ENNReal) :
    avgSpectralRiskMeasure σ (c • Q) μ = c.toReal * avgSpectralRiskMeasure σ Q μ := by
  simp only [avgSpectralRiskMeasure_apply, integral_smul_measure, smul_eq_mul]

end ContinuousSpectra

/-! ### Classical parametric risk spectra -/

section ParametricSpectra

/-- **$\mathrm{CVaR}$ (Expected Shortfall) risk spectrum** at confidence level `α`: equals
`(1 - α)⁻¹` on `[α, 1]` and `0` elsewhere. -/
noncomputable def cvarSpectrum (α t : ℝ) : ℝ :=
  if α ≤ t ∧ t ≤ 1 then (1 - α)⁻¹ else 0

/-- Definitional equality for `ProbabilityTheory.cvarSpectrum`. -/
lemma cvarSpectrum_def (α : ℝ) :
    cvarSpectrum α = fun t ↦ if α ≤ t ∧ t ≤ 1 then (1 - α)⁻¹ else 0 := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.cvarSpectrum`. -/
@[simp, grind =] lemma cvarSpectrum_apply (α t : ℝ) :
    cvarSpectrum α t = if α ≤ t ∧ t ≤ 1 then (1 - α)⁻¹ else 0 := by rfl

private lemma integrableOn_cvarSpectrum_mul {α : ℝ} (hα : α < 1) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioo (0 : ℝ) 1)) :
    IntegrableOn (fun t ↦ cvarSpectrum α t * f t) (Set.Ioo (0 : ℝ) 1) := by
  have h1α : 0 ≤ (1 - α)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hα).le
  refine (hf.norm.const_mul (1 - α)⁻¹).mono'
    ((Measurable.ite (measurableSet_Ici.inter measurableSet_Iic) measurable_const
      measurable_const).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t _ ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs, cvarSpectrum_apply]
  split_ifs
  · rw [abs_of_nonneg h1α]
  · simp only [abs_zero, zero_mul]; exact mul_nonneg h1α (norm_nonneg _)

private lemma setIntegral_cvarSpectrum_mul {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (f : ℝ → ℝ) :
    ∫ t in Set.Ioo (0 : ℝ) 1, cvarSpectrum α t * f t =
      (1 - α)⁻¹ * ∫ t in Set.Ioo α 1, f t := by
  have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ α := by rw [ae_iff]; simp
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      cvarSpectrum α t * f t = (Set.Ioo α 1).indicator (fun u ↦ (1 - α)⁻¹ * f u) t := by
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Ioo] with t htne ht
    by_cases hlt : α < t
    · have hmem : t ∈ Set.Ioo α 1 := ⟨hlt, ht.2⟩
      simp [cvarSpectrum_apply, hlt.le, ht.2.le, Set.indicator_of_mem hmem]
    · have hgt : ¬ α ≤ t := fun hle ↦ hlt (lt_of_le_of_ne hle htne.symm)
      simp [cvarSpectrum_apply, hgt, Set.indicator_of_notMem (fun h : t ∈ Set.Ioo α 1 ↦ hlt h.1)]
  rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo hα.1 le_rfl), integral_const_mul]

/-- The $\mathrm{CVaR}$ spectrum at `α ∈ [0, 1)` is a valid risk spectrum. -/
theorem isRiskSpectrum_cvarSpectrum {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    IsRiskSpectrum (cvarSpectrum α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  refine ⟨fun t _ ↦ by rw [cvarSpectrum_apply]; split_ifs; exacts [inv_nonneg.mpr h1α.le, le_rfl],
    fun t₁ ht₁ t₂ ht₂ hle ↦ ?_, ?_⟩
  · simp only [cvarSpectrum_apply, ht₁.2.le, ht₂.2.le, and_true]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (h1.trans hle) h2
    · exact inv_nonneg.mpr h1α.le
    · exact le_rfl
  · have h := setIntegral_cvarSpectrum_mul hα (fun _ ↦ 1)
    simp only [mul_one, setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal h1α.le, smul_eq_mul, inv_mul_cancel₀ h1α.ne'] at h
    exact h

/-- Evaluating `spectralRiskMeasure` at `cvarSpectrum α` (`α ∈ [0, 1)`) equals
`expectedShortfall μ α`. -/
theorem spectralRiskMeasure_cvarSpectrum_eq_expectedShortfall {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) (μ : Measure ℝ) :
    spectralRiskMeasure (cvarSpectrum α) μ = expectedShortfall μ α := by
  rw [spectralRiskMeasure_apply, expectedShortfall_apply, setIntegral_cvarSpectrum_mul hα]

/-- **Wang (power-distortion) risk spectrum** with parameter `s`: `σ_s(t) = s * (1 - t) ^ (s - 1)`.
For `s ∈ (0, 1]`, this is the derivative of the concave distortion `u ↦ 1 - (1 - u) ^ s`. -/
noncomputable def wangSpectrum (s t : ℝ) : ℝ := s * (1 - t) ^ (s - 1)

/-- Definitional equality for `ProbabilityTheory.wangSpectrum`. -/
lemma wangSpectrum_def (s : ℝ) : wangSpectrum s = fun t ↦ s * (1 - t) ^ (s - 1) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.wangSpectrum`. -/
@[simp, grind =] lemma wangSpectrum_apply (s t : ℝ) :
    wangSpectrum s t = s * (1 - t) ^ (s - 1) := by rfl

/-- Normalization of `wangSpectrum s` on `(0, 1)` for every `s > 0`. -/
theorem setIntegral_wangSpectrum_Ioo {s : ℝ} (hs : 0 < s) :
    ∫ t in Set.Ioo (0 : ℝ) 1, wangSpectrum s t = 1 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp only [wangSpectrum_apply, intervalIntegral.integral_const_mul]
  have hcomp : ∫ t in (0 : ℝ)..1, (1 - t) ^ (s - 1) = ∫ u in (0 : ℝ)..1, u ^ (s - 1) := by
    simpa using intervalIntegral.integral_comp_sub_left (f := fun u : ℝ ↦ u ^ (s - 1)) (1 : ℝ)
      (a := (0 : ℝ)) (b := 1)
  rw [hcomp, integral_rpow (Or.inl (by linarith : (-1 : ℝ) < s - 1)), sub_add_cancel,
    Real.one_rpow, Real.zero_rpow hs.ne', sub_zero]
  field_simp [hs.ne']

/-- For `s ∈ (0, 1]`, `wangSpectrum s` is a valid risk spectrum on `[0, 1)`. -/
theorem isRiskSpectrum_wangSpectrum {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1) :
    IsRiskSpectrum (wangSpectrum s) :=
  ⟨fun _ ht ↦ mul_nonneg hs.1.le (Real.rpow_nonneg (sub_pos.mpr ht.2).le _),
    fun _ _ _ ht₂ hle ↦ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ht₂.2) (sub_le_sub_left hle 1)
        (sub_nonpos.mpr hs.2)) hs.1.le,
    setIntegral_wangSpectrum_Ioo hs.1⟩

/-- **Exact mean-value Lipschitz bound for `wangSpectrum`** in the distortion parameter `s`:
for `t ∈ [0, 1)` and `s₁, s₂ ∈ (0, 1]`,
`|wangSpectrum s₁ t - wangSpectrum s₂ t| ≤ (1 - t)⁻¹ * |s₁ - s₂|`. -/
theorem abs_wangSpectrum_sub_le {t s₁ s₂ : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (hs₁ : s₁ ∈ Set.Ioc (0 : ℝ) 1) (hs₂ : s₂ ∈ Set.Ioc (0 : ℝ) 1) :
    |wangSpectrum s₁ t - wangSpectrum s₂ t| ≤ (1 - t)⁻¹ * |s₁ - s₂| := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  set c : ℝ := -Real.log (1 - t)
  set a : ℝ := (1 - t)⁻¹
  have hc : 0 ≤ c := neg_nonneg.mpr (Real.log_nonpos h1t.le (sub_le_self 1 ht.1))
  have ha : 0 < a := inv_pos.mpr h1t
  set f : ℝ → ℝ := fun s ↦ s * a * Real.exp (-c * s)
  have hf_eq : ∀ s : ℝ, wangSpectrum s t = f s := fun s ↦ by
    simp only [wangSpectrum_apply, f, Real.rpow_def_of_pos h1t, a, c]
    have hexp : Real.exp (Real.log (1 - t) * (s - 1)) =
        (1 - t)⁻¹ * Real.exp (-(-Real.log (1 - t)) * s) := by
      rw [neg_neg, mul_sub, mul_one, Real.exp_sub, Real.exp_log h1t, div_eq_inv_mul]
    rw [hexp]; ring
  have hderiv : ∀ s : ℝ, HasDerivAt f (a * Real.exp (-c * s) * (1 - c * s)) s := fun s ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ u * a) a s := by simpa using (hasDerivAt_id s).mul_const a
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-c * u)) (Real.exp (-c * s) * (-c)) s := by
      simpa using ((hasDerivAt_id s).const_mul (-c)).exp
    convert h1.mul h2 using 1; ring
  have hbound : ∀ s ∈ Set.Ici (0 : ℝ), ‖deriv f s‖ ≤ a := fun s hs ↦ by
    rw [(hderiv s).deriv, Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_pos ha, neg_mul]
    set u := c * s
    have hu : 0 ≤ u := mul_nonneg hc hs
    have habs : |Real.exp (-u) * (1 - u)| ≤ 1 := by
      rw [abs_le]
      constructor
      · have h1 : u - 1 ≤ Real.exp (u - 2) := by linarith [Real.add_one_le_exp (u - 2)]
        have h2 : (u - 1) * Real.exp (-u) ≤ Real.exp (-2) :=
          (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq
            (by rw [← Real.exp_add]; congr 1; ring)
        linarith [Real.exp_le_one_iff.mpr (by norm_num : (-2 : ℝ) ≤ 0)]
      · by_cases hle : u ≤ 1
        · exact (mul_le_mul (Real.exp_le_one_iff.mpr (by linarith)) (by linarith : 1 - u ≤ 1)
            (by linarith) zero_le_one).trans_eq (one_mul 1)
        · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)).trans
            zero_le_one
    exact (mul_le_mul_of_nonneg_left habs ha.le).trans_eq (mul_one a)
  rw [hf_eq s₁, hf_eq s₂]
  simpa [Real.norm_eq_abs] using (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun s _ ↦ (hderiv s).differentiableAt) hbound hs₂.1.le hs₁.1.le

/-- **Gini (linear) risk spectrum** with parameter `s ∈ [0, 1]`: `σ_s(t) = (1 - s) + 2 * s * t`. -/
def giniSpectrum (s t : ℝ) : ℝ := (1 - s) + 2 * s * t

/-- Definitional equality for `ProbabilityTheory.giniSpectrum`. -/
lemma giniSpectrum_def (s : ℝ) : giniSpectrum s = fun t ↦ (1 - s) + 2 * s * t := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.giniSpectrum`. -/
@[simp, grind =] lemma giniSpectrum_apply (s t : ℝ) :
    giniSpectrum s t = (1 - s) + 2 * s * t := by rfl

/-- Normalization of `giniSpectrum s` on `(0, 1)` for every real `s`. -/
theorem setIntegral_giniSpectrum_Ioo (s : ℝ) :
    ∫ t in Set.Ioo (0 : ℝ) 1, giniSpectrum s t = 1 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp only [giniSpectrum_apply]
  have hint : IntervalIntegrable (fun x : ℝ ↦ 2 * s * x) volume 0 1 :=
    (continuous_id.const_mul (2 * s)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add intervalIntegrable_const hint,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  norm_num; ring

/-- For `s ∈ [0, 1]`, `giniSpectrum s` is a valid risk spectrum. -/
theorem isRiskSpectrum_giniSpectrum {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    IsRiskSpectrum (giniSpectrum s) :=
  ⟨fun _ ht ↦ add_nonneg (sub_nonneg.mpr hs.2) (mul_nonneg (mul_nonneg zero_le_two hs.1) ht.1),
    fun _ _ _ _ hle ↦ add_le_add_right
      (mul_le_mul_of_nonneg_left hle (mul_nonneg zero_le_two hs.1)) _,
    setIntegral_giniSpectrum_Ioo s⟩

/-- **Lipschitz bound for `giniSpectrum`** in `s`: for `t ∈ [0, 1]` and all `s₁, s₂ : ℝ`,
`|giniSpectrum s₁ t - giniSpectrum s₂ t| ≤ |s₁ - s₂|`. -/
theorem abs_giniSpectrum_sub_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (s₁ s₂ : ℝ) :
    |giniSpectrum s₁ t - giniSpectrum s₂ t| ≤ |s₁ - s₂| := by
  have hsub : giniSpectrum s₁ t - giniSpectrum s₂ t = (s₁ - s₂) * (2 * t - 1) := by
    simp only [giniSpectrum_apply]; ring
  rw [hsub, abs_mul]
  exact (mul_le_mul_of_nonneg_left
    (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩) (abs_nonneg _)).trans_eq (mul_one _)

/-- **Mean-$\mathrm{CVaR}$ risk spectrum** mixing expectation (`1 - lam`) and
$\mathrm{CVaR}_\alpha$ (`lam`). -/
noncomputable def meanCVaRSpectrum (α lam t : ℝ) : ℝ :=
  (1 - lam) + lam * cvarSpectrum α t

/-- Definitional equality for `ProbabilityTheory.meanCVaRSpectrum`. -/
lemma meanCVaRSpectrum_def (α lam : ℝ) :
    meanCVaRSpectrum α lam = fun t ↦ (1 - lam) + lam * cvarSpectrum α t := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.meanCVaRSpectrum`. -/
@[simp, grind =] lemma meanCVaRSpectrum_apply (α lam t : ℝ) :
    meanCVaRSpectrum α lam t = (1 - lam) + lam * cvarSpectrum α t := by rfl

/-- For `α ∈ [0, 1)` and `lam ∈ [0, 1]`, `meanCVaRSpectrum α lam` is a valid risk spectrum. -/
theorem isRiskSpectrum_meanCVaRSpectrum {α lam : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) : IsRiskSpectrum (meanCVaRSpectrum α lam) := by
  have heq : meanCVaRSpectrum α lam = fun t ↦ (1 - lam) * (1 : ℝ) + lam * cvarSpectrum α t := by
    ext t; simp [meanCVaRSpectrum_apply]
  rw [heq]
  exact isRiskSpectrum_const_one.convex_comb (isRiskSpectrum_cvarSpectrum hα) hlam

/-- The spectral risk measure of `meanCVaRSpectrum α lam` is the affine combination
`(1 - lam) * ∫ x, x ∂μ + lam * expectedShortfall μ α`. -/
theorem spectralRiskMeasure_meanCVaRSpectrum {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (lam : ℝ)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ) :
    spectralRiskMeasure (meanCVaRSpectrum α lam) μ =
      (1 - lam) * (∫ x, x ∂μ) + lam * expectedShortfall μ α := by
  have hq : IntegrableOn μ.quantile (Set.Ioo (0 : ℝ) 1) :=
    (Measure.integrableOn_quantile_iff μ).mpr hμ
  have h1 : IntegrableOn (fun t ↦ (1 - lam) * (1 : ℝ) * μ.quantile t) (Set.Ioo (0 : ℝ) 1) :=
    IntegrableOn.congr_fun (hq.const_mul (1 - lam)) (fun _ _ ↦ by ring) measurableSet_Ioo
  have h2 : IntegrableOn (fun t ↦ lam * cvarSpectrum α t * μ.quantile t) (Set.Ioo (0 : ℝ) 1) :=
    IntegrableOn.congr_fun ((integrableOn_cvarSpectrum_mul hα.2 hq).const_mul lam)
      (fun _ _ ↦ by ring) measurableSet_Ioo
  have heq : meanCVaRSpectrum α lam =
      fun t ↦ (1 - lam) * (1 : ℝ) + lam * cvarSpectrum α t := by
    ext t; simp [meanCVaRSpectrum_apply]
  rw [heq, spectralRiskMeasure_add_spectrum h1 h2, spectralRiskMeasure_const_mul_spectrum,
    spectralRiskMeasure_const_mul_spectrum, spectralRiskMeasure_const_one,
    spectralRiskMeasure_cvarSpectrum_eq_expectedShortfall hα]

end ParametricSpectra

/-! ### Discrete order-statistic SRMs, discrete Rockafellar–Uryasev, and Acerbi's theorem -/

section DiscreteSRM

variable {K : ℕ}

/-- **Discrete order-statistic spectral risk measure** on `Fin K → ℝ`:
`∑ k : Fin K, a k * TauCeti.orderStatistic k x`. -/
noncomputable def discreteOrderSRM (a : Fin K → ℝ) (x : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, a k * TauCeti.orderStatistic k x

/-- Definitional equality for `ProbabilityTheory.discreteOrderSRM`. -/
lemma discreteOrderSRM_def (a : Fin K → ℝ) :
    discreteOrderSRM a = fun x ↦ ∑ k : Fin K, a k * TauCeti.orderStatistic k x := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.discreteOrderSRM`. -/
@[simp, grind =] lemma discreteOrderSRM_apply (a : Fin K → ℝ) (x : Fin K → ℝ) :
    discreteOrderSRM a x = ∑ k : Fin K, a k * TauCeti.orderStatistic k x := by rfl

/-- **Discrete $\mathrm{CVaR}$** at rank `k : Fin K`: the tail average of the `K - k` largest
order statistics of `x : Fin K → ℝ`. -/
noncomputable def discreteCVaR (k : Fin K) (x : Fin K → ℝ) : ℝ :=
  ((K : ℝ) - (k.val : ℝ))⁻¹ * ∑ j : Fin K, if k ≤ j then TauCeti.orderStatistic j x else 0

/-- Definitional equality for `ProbabilityTheory.discreteCVaR`. -/
lemma discreteCVaR_def (k : Fin K) :
    discreteCVaR k = fun x ↦
      ((K : ℝ) - (k.val : ℝ))⁻¹ * ∑ j : Fin K, if k ≤ j then TauCeti.orderStatistic j x else 0 := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.discreteCVaR`. -/
@[simp, grind =] lemma discreteCVaR_apply (k : Fin K) (x : Fin K → ℝ) :
    discreteCVaR k x =
      ((K : ℝ) - (k.val : ℝ))⁻¹ * ∑ j : Fin K, if k ≤ j then TauCeti.orderStatistic j x else 0 := by
  rfl

/-- **Discrete Rockafellar–Uryasev excess-loss objective** at rank `k : Fin K` and threshold `η`. -/
noncomputable def discreteRUObj (k : Fin K) (x : Fin K → ℝ) (η : ℝ) : ℝ :=
  η + ((K : ℝ) - (k.val : ℝ))⁻¹ * ∑ j : Fin K, max (x j - η) 0

/-- Definitional equality for `ProbabilityTheory.discreteRUObj`. -/
lemma discreteRUObj_def (k : Fin K) (x : Fin K → ℝ) :
    discreteRUObj k x = fun η ↦ η + ((K : ℝ) - (k.val : ℝ))⁻¹ * ∑ j : Fin K, max (x j - η) 0 := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.discreteRUObj`. -/
@[simp, grind =] lemma discreteRUObj_apply (k : Fin K) (x : Fin K → ℝ) (η : ℝ) :
    discreteRUObj k x η = η + ((K : ℝ) - (k.val : ℝ))⁻¹ * ∑ j : Fin K, max (x j - η) 0 := by rfl

/-- **Summation-by-parts $\mathrm{CVaR}$ weight** converting order-statistic weights `a : Fin K → ℝ`
into weights on `discreteCVaR k`. -/
def cvarWeight (a : Fin K → ℝ) (k : Fin K) : ℝ :=
  ((K : ℝ) - (k.val : ℝ)) * (a k - if h : 0 < k.val then a ⟨k.val - 1, by omega⟩ else 0)

/-- Definitional equality for `ProbabilityTheory.cvarWeight`. -/
lemma cvarWeight_def (a : Fin K → ℝ) :
    cvarWeight a = fun k ↦
      ((K : ℝ) - (k.val : ℝ)) * (a k - if h : 0 < k.val then a ⟨k.val - 1, by omega⟩ else 0) :=
          by rfl

/-- Pointwise evaluation of `ProbabilityTheory.cvarWeight`. -/
@[simp, grind =] lemma cvarWeight_apply (a : Fin K → ℝ) (k : Fin K) :
    cvarWeight a k =
      ((K : ℝ) - (k.val : ℝ)) * (a k - if h : 0 < k.val then a ⟨k.val - 1, by omega⟩ else 0) :=
          by rfl

private lemma sub_fin_val_pos (k : Fin K) : 0 < (K : ℝ) - (k.val : ℝ) :=
  sub_pos.mpr (Nat.cast_lt.mpr k.isLt)

private lemma sum_ite_le_one (k : Fin K) :
    (∑ j : Fin K, if k ≤ j then (1 : ℝ) else 0) = (K : ℝ) - (k.val : ℝ) := by
  rw [Finset.sum_boole]
  have hcard : (Finset.univ.filter fun j : Fin K ↦ k ≤ j).card = K - k.val := by
    rw [← Nat.card_Ico k.val K]
    refine Finset.card_bij (fun j _ ↦ j.val)
      (fun j hj ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
  rw [hcard, Nat.cast_sub k.isLt.le]

private lemma sum_comp_orderStatistic (x : Fin K → ℝ) (f : ℝ → ℝ) :
    ∑ j : Fin K, f (x j) = ∑ j : Fin K, f (TauCeti.orderStatistic j x) := by
  simp only [TauCeti.orderStatistic_def]
  exact (Equiv.sum_comp (Tuple.sort x) (fun j ↦ f (x j))).symm

private lemma orderStatistic_monotone_index (x : Fin K → ℝ) :
    Monotone (fun j : Fin K ↦ TauCeti.orderStatistic j x) := fun _ _ hij ↦ by
  simp only [TauCeti.orderStatistic_def]; exact Tuple.monotone_sort x hij

private lemma orderStatistic_monotone_tuple (k : Fin K) :
    Monotone (fun x : Fin K → ℝ ↦ TauCeti.orderStatistic k x) := fun x y hxy ↦ by
  rw [TauCeti.orderStatistic_le_iff]
  refine ((TauCeti.orderStatistic_le_iff k y _).mp le_rfl).trans_le
    (Finset.card_le_card fun i hi ↦ ?_)
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨Finset.mem_univ _, (hxy i).trans hi.2⟩

private lemma sum_tail_sub_const (k : Fin K) (x : Fin K → ℝ) (η : ℝ) :
    (∑ j : Fin K, if k ≤ j then TauCeti.orderStatistic j x - η else 0) =
      (∑ j : Fin K, if k ≤ j then TauCeti.orderStatistic j x else 0) -
        ((K : ℝ) - (k.val : ℝ)) * η := by
  have h1 : (∑ j : Fin K, if k ≤ j then TauCeti.orderStatistic j x - η else 0) =
      (∑ j : Fin K, if k ≤ j then TauCeti.orderStatistic j x else 0) -
        ∑ j : Fin K, if k ≤ j then η else 0 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  have h2 : (∑ j : Fin K, if k ≤ j then η else 0) = ((K : ℝ) - (k.val : ℝ)) * η := by
    rw [← sum_ite_le_one k, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [h1, h2]

/-- **Discrete Rockafellar–Uryasev lower bound**: `discreteCVaR k x ≤ discreteRUObj k x η` for
every threshold `η : ℝ`. -/
theorem discreteCVaR_le_discreteRUObj (k : Fin K) (x : Fin K → ℝ) (η : ℝ) :
    discreteCVaR k x ≤ discreteRUObj k x η := by
  have hpos := sub_fin_val_pos k
  have hsum : (∑ j : Fin K, if k ≤ j then TauCeti.orderStatistic j x - η else 0) ≤
      ∑ j : Fin K, max (x j - η) 0 := by
    rw [sum_comp_orderStatistic x (fun v ↦ max (v - η) 0)]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  rw [sum_tail_sub_const] at hsum
  rw [discreteCVaR_apply, discreteRUObj_apply]
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
  rw [mul_sub, inv_mul_cancel_left₀ hpos.ne'] at hmul
  linarith

/-- **Discrete Rockafellar–Uryasev attainment**: `discreteRUObj k x` attains `discreteCVaR k x` at
the `k`-th order statistic `TauCeti.orderStatistic k x`. -/
theorem discreteRUObj_orderStatistic_eq_discreteCVaR (k : Fin K) (x : Fin K → ℝ) :
    discreteRUObj k x (TauCeti.orderStatistic k x) = discreteCVaR k x := by
  have hpos := sub_fin_val_pos k
  set η := TauCeti.orderStatistic k x
  have hsum : ∑ j : Fin K, max (x j - η) 0 =
      ∑ j : Fin K, if k ≤ j then TauCeti.orderStatistic j x - η else 0 := by
    rw [sum_comp_orderStatistic x (fun v ↦ max (v - η) 0)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hkj
    · exact max_eq_left (sub_nonneg.mpr (orderStatistic_monotone_index x hkj))
    · exact max_eq_right (sub_nonpos.mpr (orderStatistic_monotone_index x (le_of_not_ge hkj)))
  rw [discreteRUObj_apply, discreteCVaR_apply, hsum, sum_tail_sub_const, mul_sub,
    inv_mul_cancel_left₀ hpos.ne', add_sub_cancel]

/-- **Discrete Rockafellar–Uryasev variational theorem**: `discreteCVaR k x` is the least element
of `Set.range (discreteRUObj k x)`. -/
theorem isLeast_range_discreteRUObj (k : Fin K) (x : Fin K → ℝ) :
    IsLeast (Set.range (discreteRUObj k x)) (discreteCVaR k x) :=
  ⟨⟨TauCeti.orderStatistic k x, discreteRUObj_orderStatistic_eq_discreteCVaR k x⟩,
    by rintro _ ⟨η, rfl⟩; exact discreteCVaR_le_discreteRUObj k x η⟩

/-- `TauCeti.orderStatistic k x` is a global minimizer of `discreteRUObj k x`. -/
theorem isMinOn_discreteRUObj_orderStatistic (k : Fin K) (x : Fin K → ℝ) :
    IsMinOn (discreteRUObj k x) Set.univ (TauCeti.orderStatistic k x) := fun η _ ↦
  (discreteRUObj_orderStatistic_eq_discreteCVaR k x).trans_le
    (discreteCVaR_le_discreteRUObj k x η)

/-- **LP epigraph attainment for `discreteCVaR`**: `discreteCVaR k x` is the least value of the
linear program `η + (K - k)⁻¹ * ∑ j, u j` subject to `0 ≤ u j` and `x j - η ≤ u j`. -/
theorem isLeast_epigraph_discreteCVaR (k : Fin K) (x : Fin K → ℝ) :
    IsLeast {v : ℝ | ∃ (η : ℝ) (u : Fin K → ℝ),
      (∀ j, 0 ≤ u j) ∧ (∀ j, x j - η ≤ u j) ∧
        v = η + ((K : ℝ) - (k.val : ℝ))⁻¹ * ∑ j : Fin K, u j} (discreteCVaR k x) := by
  refine ⟨⟨TauCeti.orderStatistic k x, fun j ↦ max (x j - TauCeti.orderStatistic k x) 0,
      fun _ ↦ le_max_right _ _, fun _ ↦ le_max_left _ _,
      (discreteRUObj_orderStatistic_eq_discreteCVaR k x).symm⟩, ?_⟩
  rintro _ ⟨η, u, hu0, hux, rfl⟩
  exact (discreteCVaR_le_discreteRUObj k x η).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ max_le (hux j) (hu0 j))
      (inv_nonneg.mpr (sub_fin_val_pos k).le)) η)

/-- **LP epigraph characterization of `discreteCVaR`**: `discreteCVaR k x` equals the infimum of
the Rockafellar–Uryasev linear-programming epigraph objective. -/
theorem discreteCVaR_eq_sInf_epigraph (k : Fin K) (x : Fin K → ℝ) :
    discreteCVaR k x =
      sInf {v : ℝ | ∃ (η : ℝ) (u : Fin K → ℝ),
        (∀ j, 0 ≤ u j) ∧ (∀ j, x j - η ≤ u j) ∧
          v = η + ((K : ℝ) - (k.val : ℝ))⁻¹ * ∑ j : Fin K, u j} :=
  (isLeast_epigraph_discreteCVaR k x).csInf_eq.symm

/-- `discreteCVaR k` is permutation-invariant (law-invariant on uniform empirical samples). -/
theorem discreteCVaR_comp_perm (k : Fin K) (x : Fin K → ℝ) (σ : Equiv.Perm (Fin K)) :
    discreteCVaR k (x ∘ σ) = discreteCVaR k x := by
  simp [discreteCVaR_apply]

/-- **Coherence of `discreteCVaR`**: for every `k : Fin K`, `discreteCVaR k` is a coherent risk
measure on `Fin K → ℝ` relative to the unit vector `1`. -/
theorem isCoherentRiskMeasure_discreteCVaR (k : Fin K) :
    IsCoherentRiskMeasure (1 : Fin K → ℝ) (discreteCVaR k) := by
  have hpos := sub_fin_val_pos k
  rw [isCoherentRiskMeasure_iff, isMonetaryRiskMeasure_iff]
  refine ⟨⟨fun x y hxy ↦ ?_, fun x c ↦ ?_⟩, fun c hc x ↦ ?_, fun x y ↦ ?_⟩
  · rw [discreteCVaR_apply, discreteCVaR_apply]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (inv_nonneg.mpr hpos.le)
    split_ifs
    · exact orderStatistic_monotone_tuple j hxy
    · exact le_rfl
  · have hshift : ∀ j : Fin K,
        TauCeti.orderStatistic j (x + c • (1 : Fin K → ℝ)) = TauCeti.orderStatistic j x + c :=
      fun j ↦ (by ext i; simp : x + c • (1 : Fin K → ℝ) = (fun v ↦ v + c) ∘ x) ▸
        TauCeti.orderStatistic_comp_of_monotone (· + c) (fun _ _ h ↦ add_le_add_left h c) j x
    have hsum : (∑ j : Fin K, if k ≤ j then TauCeti.orderStatistic j x + c else 0) =
        (∑ j : Fin K, if k ≤ j then TauCeti.orderStatistic j x else 0) +
          ((K : ℝ) - (k.val : ℝ)) * c := by
      simpa only [sub_neg_eq_add, mul_neg] using sum_tail_sub_const k x (-c)
    rw [discreteCVaR_apply, discreteCVaR_apply]
    simp_rw [hshift]
    rw [hsum, mul_add, inv_mul_cancel_left₀ hpos.ne']
  · have hscale : ∀ j : Fin K,
        TauCeti.orderStatistic j (c • x) = c * TauCeti.orderStatistic j x := fun j ↦
      (by ext i; simp : c • x = (fun v ↦ c * v) ∘ x) ▸
        TauCeti.orderStatistic_comp_of_monotone (c * ·)
          (fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc) j x
    rw [discreteCVaR_apply, discreteCVaR_apply]
    simp_rw [hscale, ← mul_ite_zero, ← Finset.mul_sum]
    ring
  · set ηx := TauCeti.orderStatistic k x
    set ηy := TauCeti.orderStatistic k y
    have hsum : ∑ j : Fin K, max ((x + y) j - (ηx + ηy)) 0 ≤
        (∑ j : Fin K, max (x j - ηx) 0) + ∑ j : Fin K, max (y j - ηy) 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ max_le ((by simp only [Pi.add_apply]; ring :
        (x + y) j - (ηx + ηy) = (x j - ηx) + (y j - ηy)).trans_le
        (add_le_add (le_max_left _ _) (le_max_left _ _)))
        (add_nonneg (le_max_right _ _) (le_max_right _ _))
    calc discreteCVaR k (x + y)
        ≤ discreteRUObj k (x + y) (ηx + ηy) := discreteCVaR_le_discreteRUObj k (x + y) (ηx + ηy)
      _ ≤ discreteRUObj k x ηx + discreteRUObj k y ηy := by
          rw [discreteRUObj_apply, discreteRUObj_apply, discreteRUObj_apply]
          linarith [mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)]
      _ = discreteCVaR k x + discreteCVaR k y := by
          rw [discreteRUObj_orderStatistic_eq_discreteCVaR,
            discreteRUObj_orderStatistic_eq_discreteCVaR]

/-- `discreteCVaR k` is a convex risk measure on `Fin K → ℝ` relative to `1`. -/
theorem isConvexRiskMeasure_discreteCVaR (k : Fin K) :
    IsConvexRiskMeasure (1 : Fin K → ℝ) (discreteCVaR k) :=
  (isCoherentRiskMeasure_discreteCVaR k).isConvexRiskMeasure

private lemma sum_fin_diff_le (a : Fin K → ℝ) (j : Fin K) :
    (∑ k : Fin K, if k ≤ j then
      (a k - if h : 0 < k.val then a ⟨k.val - 1, by omega⟩ else 0) else 0) = a j := by
  obtain ⟨m, hm⟩ := j
  induction m with
  | zero =>
    rw [Finset.sum_eq_single ⟨0, hm⟩]
    · simp
    · intro k _ hkne
      exact ite_eq_right fun hle ↦ absurd (Fin.ext (Nat.eq_zero_of_le_zero hle)) hkne
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ m ih =>
    have hsplit : ∀ k : Fin K,
        (if k ≤ (⟨m + 1, hm⟩ : Fin K) then
          (a k - if h : 0 < k.val then a ⟨k.val - 1, by omega⟩ else 0) else 0) =
        (if k ≤ (⟨m, by omega⟩ : Fin K) then
          (a k - if h : 0 < k.val then a ⟨k.val - 1, by omega⟩ else 0) else 0) +
        (if k = ⟨m + 1, hm⟩ then
          (a k - if h : 0 < k.val then a ⟨k.val - 1, by omega⟩ else 0) else 0) := fun k ↦ by
      by_cases hkeq : k = ⟨m + 1, hm⟩
      · subst hkeq; simp [Fin.le_def]
      · have hiff : k ≤ (⟨m + 1, hm⟩ : Fin K) ↔ k ≤ (⟨m, by omega⟩ : Fin K) := by
          simp only [Fin.le_def]; have hne : k.val ≠ m + 1 := fun h ↦ hkeq (Fin.ext h); omega
        simp [hkeq, hiff]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ih (by omega), Finset.sum_ite_eq']; simp

private lemma sum_cvarWeight_mul_tail_avg (a y : Fin K → ℝ) :
    (∑ k : Fin K, cvarWeight a k *
      (((K : ℝ) - (k.val : ℝ))⁻¹ * ∑ j : Fin K, if k ≤ j then y j else 0)) =
      ∑ j : Fin K, a j * y j := by
  have hcancel : ∀ k : Fin K, cvarWeight a k *
      (((K : ℝ) - (k.val : ℝ))⁻¹ * ∑ j : Fin K, if k ≤ j then y j else 0) =
      ∑ j : Fin K, if k ≤ j then
        (a k - if h : 0 < k.val then a ⟨k.val - 1, by omega⟩ else 0) * y j else 0 := fun k ↦ by
    have hne : (K : ℝ) - (k.val : ℝ) ≠ 0 := (sub_fin_val_pos k).ne'
    have hmul : cvarWeight a k * ((K : ℝ) - (k.val : ℝ))⁻¹ =
        a k - if h : 0 < k.val then a ⟨k.val - 1, by omega⟩ else 0 := by
      rw [cvarWeight_apply, mul_comm ((K : ℝ) -
          (k.val : ℝ)), mul_assoc, mul_inv_cancel₀ hne, mul_one]
    rw [← mul_assoc, hmul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  simp_rw [hcancel]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← sum_fin_diff_le a j, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring

/-- For nonnegative nondecreasing weights `a : Fin K → ℝ`, all $\mathrm{CVaR}$ weights
`cvarWeight a k` are nonnegative. -/
theorem cvarWeight_nonneg {a : Fin K → ℝ} (ha_nonneg : ∀ k, 0 ≤ a k) (ha_mono : Monotone a)
    (k : Fin K) : 0 ≤ cvarWeight a k := by
  rw [cvarWeight_apply]
  refine mul_nonneg (sub_fin_val_pos k).le (sub_nonneg.mpr ?_)
  split_ifs with hk
  · exact ha_mono (by simp [Fin.le_def])
  · exact ha_nonneg k

/-- The $\mathrm{CVaR}$ weights `cvarWeight a` have the same total sum as `a`. -/
theorem sum_cvarWeight_eq_sum (a : Fin K → ℝ) :
    ∑ k : Fin K, cvarWeight a k = ∑ k : Fin K, a k := by
  have h := sum_cvarWeight_mul_tail_avg a (fun _ ↦ 1)
  simp_rw [sum_ite_le_one, mul_one] at h
  have h1 : ∀ k : Fin K, cvarWeight a k * (((K : ℝ) - (k.val : ℝ))⁻¹ * ((K : ℝ) - (k.val : ℝ))) =
      cvarWeight a k := fun k ↦ by rw [inv_mul_cancel₀ (sub_fin_val_pos k).ne', mul_one]
  simpa only [h1] using h

/-- **Wang–Xu summation-by-parts decomposition**: every discrete order-statistic SRM expands
identically as `∑ k, cvarWeight a k * discreteCVaR k x`. -/
theorem discreteOrderSRM_eq_sum_cvarWeight_mul_discreteCVaR (a x : Fin K → ℝ) :
    discreteOrderSRM a x = ∑ k : Fin K, cvarWeight a k * discreteCVaR k x := by
  rw [discreteOrderSRM_apply]
  simp only [discreteCVaR_apply]
  exact (sum_cvarWeight_mul_tail_avg a (fun j ↦ TauCeti.orderStatistic j x)).symm

/-- `discreteOrderSRM a` is permutation-invariant (law-invariant on uniform empirical samples). -/
theorem discreteOrderSRM_comp_perm (a x : Fin K → ℝ) (σ : Equiv.Perm (Fin K)) :
    discreteOrderSRM a (x ∘ σ) = discreteOrderSRM a x := by
  simp [discreteOrderSRM_apply]

/-- **Acerbi's Theorem 4.1 (Discrete Coherence)**: if `a : Fin K → ℝ` is nonnegative,
nondecreasing, and sums to `1`, then `discreteOrderSRM a` is a coherent risk measure on
`Fin K → ℝ` relative to `1`. -/
theorem isCoherentRiskMeasure_discreteOrderSRM {a : Fin K → ℝ}
    (ha_nonneg : ∀ k, 0 ≤ a k) (ha_mono : Monotone a) (ha_sum : ∑ k : Fin K, a k = 1) :
    IsCoherentRiskMeasure (1 : Fin K → ℝ) (discreteOrderSRM a) := by
  have hw_nonneg : ∀ k, 0 ≤ cvarWeight a k := cvarWeight_nonneg ha_nonneg ha_mono
  have hw_sum : ∑ k : Fin K, cvarWeight a k = 1 := (sum_cvarWeight_eq_sum a).trans ha_sum
  have hcoh := isCoherentRiskMeasure_discreteCVaR (K := K)
  rw [isCoherentRiskMeasure_iff, isMonetaryRiskMeasure_iff]
  refine ⟨⟨fun x y hxy ↦ ?_, fun x c ↦ ?_⟩, fun c hc x ↦ ?_, fun x y ↦ ?_⟩
  · simp_rw [discreteOrderSRM_eq_sum_cvarWeight_mul_discreteCVaR]
    exact Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left ((hcoh k).monotone hxy) (hw_nonneg k)
  · simp_rw [discreteOrderSRM_eq_sum_cvarWeight_mul_discreteCVaR, (hcoh _).map_add_smul,
      mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum, one_mul]
  · simp_rw [discreteOrderSRM_eq_sum_cvarWeight_mul_discreteCVaR,
      (hcoh _).map_smul_of_nonneg hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  · simp_rw [discreteOrderSRM_eq_sum_cvarWeight_mul_discreteCVaR, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ ↦ by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left ((hcoh k).map_add_le x y) (hw_nonneg k)

/-- Under Acerbi's hypotheses, `discreteOrderSRM a` is also a convex risk measure relative
to `1`. -/
theorem isConvexRiskMeasure_discreteOrderSRM {a : Fin K → ℝ}
    (ha_nonneg : ∀ k, 0 ≤ a k) (ha_mono : Monotone a) (ha_sum : ∑ k : Fin K, a k = 1) :
    IsConvexRiskMeasure (1 : Fin K → ℝ) (discreteOrderSRM a) :=
  (isCoherentRiskMeasure_discreteOrderSRM ha_nonneg ha_mono ha_sum).isConvexRiskMeasure

/-- **Sharpness of monotonicity in Acerbi's theorem**: for the non-monotone probability weights
`a = ![1, 0]` on `Fin 2`, `discreteOrderSRM a` fails subadditivity on `x = ![1, 0]` and
`y = ![0, 1]`. -/
theorem discreteOrderSRM_fin2_add_gt :
    let a : Fin 2 → ℝ := ![1, 0]
    let x : Fin 2 → ℝ := ![1, 0]
    let y : Fin 2 → ℝ := ![0, 1]
    discreteOrderSRM a x + discreteOrderSRM a y < discreteOrderSRM a (x + y) := by
  intro a x y
  have hval : ∀ z : Fin 2 → ℝ, discreteOrderSRM a z = min (z 0) (z 1) := fun z ↦ by
    rw [discreteOrderSRM_apply, Fin.sum_univ_two]
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero,
      TauCeti.orderStatistic_zero]
    refine le_antisymm (le_min (Finset.inf'_le _ (Finset.mem_univ 0))
      (Finset.inf'_le _ (Finset.mem_univ 1))) (Finset.le_inf' _ _ fun i _ ↦ ?_)
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  rw [hval x, hval y, hval (x + y)]
  simp [x, y]

/-- For the non-monotone probability weights `![1, 0]` on `Fin 2`, `discreteOrderSRM ![1, 0]` is
not a coherent risk measure. -/
theorem not_isCoherentRiskMeasure_discreteOrderSRM_fin2 :
    ¬ IsCoherentRiskMeasure (1 : Fin 2 → ℝ) (discreteOrderSRM (![1, 0] : Fin 2 → ℝ)) :=
  fun hcoh ↦ discreteOrderSRM_fin2_add_gt.not_ge (hcoh.map_add_le ![1, 0] ![0, 1])

end DiscreteSRM

/-! ### Step-like risk spectra and Kusuoka transition matrix -/

section StepAndKusuoka

/-- **Piecewise-constant step risk spectrum** on `[0, 1]` with `M + 2` breakpoints
`t : Fin (M + 2) → ℝ` and `M + 1` level values `σ : Fin (M + 1) → ℝ`: equals `σ i` on
`[t i.castSucc, t i.succ)`, equals `σ (Fin.last M)` at `u = 1`, and equals `0` outside `[0, 1]`
whenever `t` is strictly increasing with `t 0 = 0` and `t (Fin.last (M + 1)) = 1`. -/
noncomputable def stepSpectrum {M : ℕ} (t : Fin (M + 2) → ℝ) (σ : Fin (M + 1) → ℝ) (u : ℝ) : ℝ :=
  if u = 1 then σ (Fin.last M)
  else ∑ i : Fin (M + 1), Set.indicator (Set.Ico (t i.castSucc) (t i.succ)) (fun _ ↦ σ i) u

/-- Definitional equality for `ProbabilityTheory.stepSpectrum`. -/
lemma stepSpectrum_def {M : ℕ} (t : Fin (M + 2) → ℝ) (σ : Fin (M + 1) → ℝ) :
    stepSpectrum t σ = fun u ↦ if u = 1 then σ (Fin.last M)
      else ∑ i : Fin (M + 1),
        Set.indicator (Set.Ico (t i.castSucc) (t i.succ)) (fun _ ↦ σ i) u := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.stepSpectrum`. -/
@[simp, grind =] lemma stepSpectrum_apply {M : ℕ} (t : Fin (M + 2) → ℝ)
    (σ : Fin (M + 1) → ℝ) (u : ℝ) :
    stepSpectrum t σ u = if u = 1 then σ (Fin.last M)
      else ∑ i : Fin (M + 1),
        Set.indicator (Set.Ico (t i.castSucc) (t i.succ)) (fun _ ↦ σ i) u := by rfl

/-- **Kusuoka transition matrix** `T_{i, j}` for confidence levels `α : Fin N → ℝ`: equals
`(1 - α j)⁻¹` when `j ≤ i` and `0` when `i < j`. -/
noncomputable def kusuokaTransitionMatrix {N : ℕ} (α : Fin N → ℝ) (i j : Fin N) : ℝ :=
  if j ≤ i then (1 - α j)⁻¹ else 0

/-- Definitional equality for `ProbabilityTheory.kusuokaTransitionMatrix`. -/
lemma kusuokaTransitionMatrix_def {N : ℕ} (α : Fin N → ℝ) :
    kusuokaTransitionMatrix α = fun i j ↦ if j ≤ i then (1 - α j)⁻¹ else 0 := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.kusuokaTransitionMatrix`. -/
@[simp, grind =] lemma kusuokaTransitionMatrix_apply {N : ℕ} (α : Fin N → ℝ) (i j : Fin N) :
    kusuokaTransitionMatrix α i j = if j ≤ i then (1 - α j)⁻¹ else 0 := by rfl

/-- **Inverse Kusuoka weights** recovering the finite $\mathrm{CVaR}$ mixture weights on levels
`t j.castSucc` from step-spectrum values `σ : Fin (M + 1) → ℝ`. -/
def kusuokaWeight {M : ℕ} (t : Fin (M + 2) → ℝ) (σ : Fin (M + 1) → ℝ) (j : Fin (M + 1)) : ℝ :=
  (1 - t j.castSucc) * (σ j - if h : 0 < j.val then σ ⟨j.val - 1, by omega⟩ else 0)

/-- Definitional equality for `ProbabilityTheory.kusuokaWeight`. -/
lemma kusuokaWeight_def {M : ℕ} (t : Fin (M + 2) → ℝ) (σ : Fin (M + 1) → ℝ) :
    kusuokaWeight t σ = fun j ↦
      (1 - t j.castSucc) * (σ j - if h : 0 < j.val then σ ⟨j.val - 1, by omega⟩ else 0) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.kusuokaWeight`. -/
@[simp, grind =] lemma kusuokaWeight_apply {M : ℕ} (t : Fin (M + 2) → ℝ)
    (σ : Fin (M + 1) → ℝ) (j : Fin (M + 1)) :
    kusuokaWeight t σ j =
      (1 - t j.castSucc) * (σ j - if h : 0 < j.val then σ ⟨j.val - 1, by omega⟩ else 0) := by rfl

private lemma step_interval_disjoint {M : ℕ} {t : Fin (M + 2) → ℝ} (ht : StrictMono t)
    {i j : Fin (M + 1)} (hij : i ≠ j) :
    Disjoint (Set.Ico (t i.castSucc) (t i.succ)) (Set.Ico (t j.castSucc) (t j.succ)) := by
  rw [Set.disjoint_left]
  intro u hui huj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : i.succ ≤ j.castSucc := by
      simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega
    exact hui.2.not_ge ((ht.monotone hle).trans huj.1)
  · have hle : j.succ ≤ i.castSucc := by
      simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega
    exact huj.2.not_ge ((ht.monotone hle).trans hui.1)

private lemma exists_mem_step_interval {M : ℕ} {t : Fin (M + 2) → ℝ}
    {u : ℝ} (hu : u ∈ Set.Ico (t 0) (t (Fin.last (M + 1)))) :
    ∃ i : Fin (M + 1), u ∈ Set.Ico (t i.castSucc) (t i.succ) := by
  classical
  let s := Finset.univ.filter fun i : Fin (M + 1) ↦ t i.castSucc ≤ u
  have hs : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.1⟩⟩
  let i := s.max' hs
  refine ⟨i, (Finset.mem_filter.mp (s.max'_mem hs)).2, ?_⟩
  by_cases hlast : i = Fin.last M
  · rw [hlast, Fin.succ_last]; exact hu.2
  · have hlt : i.val + 1 < M + 1 := by have hne : i.val ≠ M := fun h ↦ hlast (Fin.ext h); omega
    let i' : Fin (M + 1) := ⟨i.val + 1, hlt⟩
    have hi'_not : i' ∉ s := fun hmem ↦ by
      have hle : i' ≤ i := s.le_max' i' hmem
      simp only [Fin.le_def, i'] at hle; omega
    have hgt : u < t i'.castSucc := by simpa [s] using hi'_not
    rwa [show i'.castSucc = i.succ from Fin.ext rfl] at hgt

private lemma inter_Ioo_Ico_ae_eq {M : ℕ} {t : Fin (M + 2) → ℝ} (ht : StrictMono t)
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (M + 1)) = 1) (i : Fin (M + 1)) :
    (Set.Ioo (0 : ℝ) 1 ∩ Set.Ico (t i.castSucc) (t i.succ) : Set ℝ) =ᵐ[volume]
      Set.Ioo (t i.castSucc) (t i.succ) := by
  have hsub : Set.Ioo (t i.castSucc) (t i.succ) ⊆ Set.Ioo (0 : ℝ) 1 :=
    Set.Ioo_subset_Ioo (ht0 ▸ ht.monotone (Fin.zero_le i.castSucc))
      (ht1 ▸ ht.monotone (Fin.le_last i.succ))
  have h1 : (Set.Ioo (0 : ℝ) 1 ∩ Set.Ico (t i.castSucc) (t i.succ) : Set ℝ) =ᵐ[volume]
      (Set.Ioo (0 : ℝ) 1 ∩ Set.Ioo (t i.castSucc) (t i.succ) : Set ℝ) :=
    EventuallyEqSet.inter Filter.EventuallyEqSet.rfl
      (MeasureTheory.Ioo_ae_eq_Ico (a := t i.castSucc) (b := t i.succ)).symm
  rwa [Set.inter_eq_right.mpr hsub] at h1

/-- On each subinterval `[t i.castSucc, t i.succ)`, `stepSpectrum t σ` equals `σ i`. -/
theorem stepSpectrum_eq_of_mem_Ico {M : ℕ} {t : Fin (M + 2) → ℝ} (ht : StrictMono t)
    (ht1 : t (Fin.last (M + 1)) = 1) (σ : Fin (M + 1) → ℝ)
    {i : Fin (M + 1)} {u : ℝ} (hu : u ∈ Set.Ico (t i.castSucc) (t i.succ)) :
    stepSpectrum t σ u = σ i := by
  have hu_lt1 : u < 1 := hu.2.trans_le (ht1 ▸ ht.monotone (Fin.le_last i.succ))
  rw [stepSpectrum_apply, ite_eq_right (fun h ↦ absurd h hu_lt1.ne), Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hu _
  · intro j _ hji
    exact Set.indicator_of_notMem (Set.disjoint_right.mp (step_interval_disjoint ht hji) hu) _
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Exact integral formula for `stepSpectrum t σ` over `(0, 1)`. -/
theorem setIntegral_stepSpectrum_Ioo {M : ℕ} {t : Fin (M + 2) → ℝ} (ht : StrictMono t)
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (M + 1)) = 1) (σ : Fin (M + 1) → ℝ) :
    ∫ u in Set.Ioo (0 : ℝ) 1, stepSpectrum t σ u =
      ∑ i : Fin (M + 1), σ i * (t i.succ - t i.castSucc) := by
  have hcongr : ∀ u ∈ Set.Ioo (0 : ℝ) 1, stepSpectrum t σ u =
      ∑ i : Fin (M + 1), Set.indicator (Set.Ico (t i.castSucc) (t i.succ)) (fun _ ↦ σ i) u :=
    fun u hu ↦ by rw [stepSpectrum_apply, ite_eq_right (fun h ↦ absurd h hu.2.ne)]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [setIntegral_indicator measurableSet_Ico,
      setIntegral_congr_set (inter_Ioo_Ico_ae_eq ht ht0 ht1 i), setIntegral_const, Measure.real,
      Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.mpr (ht (Fin.castSucc_lt_succ (i := i)))).le,
      smul_eq_mul, mul_comm]
  · exact fun i _ ↦ (integrableOn_const (hs := by simp)).indicator measurableSet_Ico

/-- For strictly increasing breakpoints from `0` to `1` and nonnegative, nondecreasing,
area-normalized heights `σ`, `stepSpectrum t σ` is a valid risk spectrum. -/
theorem isRiskSpectrum_stepSpectrum {M : ℕ} {t : Fin (M + 2) → ℝ} (ht : StrictMono t)
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (M + 1)) = 1) {σ : Fin (M + 1) → ℝ}
    (hσ_nonneg : ∀ i, 0 ≤ σ i) (hσ_mono : Monotone σ)
    (hσ_sum : ∑ i : Fin (M + 1), σ i * (t i.succ - t i.castSucc) = 1) :
    IsRiskSpectrum (stepSpectrum t σ) := by
  refine ⟨fun u hu ↦ ?_, fun u₁ hu₁ u₂ hu₂ hle ↦ ?_,
    (setIntegral_stepSpectrum_Ioo ht ht0 ht1 σ).trans hσ_sum⟩
  · obtain ⟨i, hi⟩ := exists_mem_step_interval (t := t) (ht0.symm ▸ ht1.symm ▸ hu)
    rw [stepSpectrum_eq_of_mem_Ico ht ht1 σ hi]; exact hσ_nonneg i
  · obtain ⟨i₁, hi₁⟩ := exists_mem_step_interval (t := t) (ht0.symm ▸ ht1.symm ▸ hu₁)
    obtain ⟨i₂, hi₂⟩ := exists_mem_step_interval (t := t) (ht0.symm ▸ ht1.symm ▸ hu₂)
    rw [stepSpectrum_eq_of_mem_Ico ht ht1 σ hi₁, stepSpectrum_eq_of_mem_Ico ht ht1 σ hi₂]
    refine hσ_mono (le_of_not_gt fun hgt ↦ ?_)
    have hidx : i₂.succ ≤ i₁.castSucc := by
      simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega
    exact hi₂.2.not_ge ((ht.monotone hidx).trans (hi₁.1.trans hle))

/-- Exact decomposition of `spectralRiskMeasure (stepSpectrum t σ) μ` into subinterval quantile
integrals. -/
theorem spectralRiskMeasure_stepSpectrum_eq_sum {M : ℕ} {t : Fin (M + 2) → ℝ} (ht : StrictMono t)
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (M + 1)) = 1) (σ : Fin (M + 1) → ℝ)
    {μ : Measure ℝ} (hμ : IntegrableOn μ.quantile (Set.Ioo (0 : ℝ) 1)) :
    spectralRiskMeasure (stepSpectrum t σ) μ =
      ∑ i : Fin (M + 1), σ i * ∫ u in Set.Ioo (t i.castSucc) (t i.succ), μ.quantile u := by
  have hcongr : ∀ u ∈ Set.Ioo (0 : ℝ) 1, stepSpectrum t σ u * μ.quantile u =
      ∑ i : Fin (M + 1),
        Set.indicator (Set.Ico (t i.castSucc) (t i.succ)) (fun v ↦ σ i * μ.quantile v) u :=
    fun u hu ↦ by
      rw [stepSpectrum_apply, ite_eq_right (fun h ↦ absurd h hu.2.ne), Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hmem : u ∈ Set.Ico (t i.castSucc) (t i.succ)
      · simp [Set.indicator_of_mem hmem]
      · simp [Set.indicator_of_notMem hmem]
  rw [spectralRiskMeasure_apply, setIntegral_congr_fun measurableSet_Ioo hcongr,
    integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [setIntegral_indicator measurableSet_Ico,
      setIntegral_congr_set (inter_Ioo_Ico_ae_eq ht ht0 ht1 i), integral_const_mul]
  · exact fun i _ ↦ (hμ.const_mul (σ i)).indicator measurableSet_Ico

/-- Nonnegativity of the entries of `kusuokaTransitionMatrix α` when `α j < 1` for all `j`. -/
theorem kusuokaTransitionMatrix_nonneg {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, α j < 1)
    (i j : Fin N) : 0 ≤ kusuokaTransitionMatrix α i j := by
  rw [kusuokaTransitionMatrix_apply]
  split_ifs
  · exact inv_nonneg.mpr (sub_pos.mpr (hα j)).le
  · exact le_rfl

/-- Applying `kusuokaTransitionMatrix α` to nonnegative weights `m` yields nonnegative entries. -/
theorem kusuokaTransitionMatrix_mulVec_nonneg {N : ℕ} {α m : Fin N → ℝ}
    (hα : ∀ j, α j < 1) (hm : ∀ j, 0 ≤ m j) (i : Fin N) :
    0 ≤ ∑ j : Fin N, kusuokaTransitionMatrix α i j * m j :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (kusuokaTransitionMatrix_nonneg hα i j) (hm j)

/-- Applying `kusuokaTransitionMatrix α` to nonnegative weights `m` yields a nondecreasing
sequence of step heights. -/
theorem kusuokaTransitionMatrix_mulVec_monotone {N : ℕ} {α m : Fin N → ℝ}
    (hα : ∀ j, α j < 1) (hm : ∀ j, 0 ≤ m j) :
    Monotone (fun i : Fin N ↦ ∑ j : Fin N, kusuokaTransitionMatrix α i j * m j) := fun _ _ hle ↦
  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (by
    simp only [kusuokaTransitionMatrix_apply]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (h1.trans hle) h2
    · exact inv_nonneg.mpr (sub_pos.mpr (hα j)).le
    · exact le_rfl) (hm j)

private lemma sum_tail_sub_breakpoints : ∀ {M : ℕ} (t : Fin (M + 2) → ℝ) (j : Fin (M + 1)),
    (∑ i : Fin (M + 1), if j ≤ i then t i.succ - t i.castSucc else 0) =
      t (Fin.last (M + 1)) - t j.castSucc
  | 0, t, j => by
    fin_cases j
    simp [Fin.last]
  | M + 1, t, j => by
    rw [Fin.sum_univ_succ]
    refine Fin.cases ?_ ?_ j
    · simp only [Fin.zero_le, ↓reduceIte, Fin.succ_zero_eq_one, Fin.castSucc_zero]
      have ih := sum_tail_sub_breakpoints (M := M) (t ∘ Fin.succ) 0
      simp only [Fin.zero_le, ↓reduceIte, Function.comp_apply, Fin.succ_last,
        Fin.castSucc_zero, Fin.succ_zero_eq_one] at ih
      have hcast : ∀ i : Fin (M + 1), (i.succ : Fin (M + 2)).castSucc = i.castSucc.succ :=
        fun _ ↦ Fin.ext rfl
      simp_rw [hcast]
      linarith
    · intro j'
      have h0 : ¬ j'.succ ≤ 0 := Fin.not_le.mpr (Fin.succ_pos j')
      simp only [h0, ↓reduceIte, zero_add, Fin.succ_le_succ_iff]
      have ih := sum_tail_sub_breakpoints (M := M) (t ∘ Fin.succ) j'
      simp only [Function.comp_apply, Fin.succ_last] at ih
      have hcast : ∀ i : Fin (M + 1), (i.succ : Fin (M + 2)).castSucc = i.castSucc.succ :=
        fun _ ↦ Fin.ext rfl
      simp_rw [hcast]
      exact ih

/-- **Normalization conservation of the Kusuoka transition matrix**: integrating the step spectrum
with heights `T m` over `[0, 1]` yields `∑ j, m j`. -/
theorem sum_kusuokaTransitionMatrix_mul_sub_eq_sum {M : ℕ} {t : Fin (M + 2) → ℝ}
    (ht1 : t (Fin.last (M + 1)) = 1) (ht_lt : ∀ j : Fin (M + 1), t j.castSucc < 1)
    (m : Fin (M + 1) → ℝ) :
    ∑ i : Fin (M + 1),
      (∑ j : Fin (M + 1), kusuokaTransitionMatrix (fun k ↦ t k.castSucc) i j * m j) *
        (t i.succ - t i.castSucc) = ∑ j : Fin (M + 1), m j := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : ∀ i : Fin (M + 1),
      kusuokaTransitionMatrix (fun k ↦ t k.castSucc) i j * m j * (t i.succ - t i.castSucc) =
      ((1 - t j.castSucc)⁻¹ * m j) * (if j ≤ i then t i.succ - t i.castSucc else 0) := fun i ↦ by
    rw [kusuokaTransitionMatrix_apply]; split_ifs <;> ring
  simp_rw [hterm, ← Finset.mul_sum, sum_tail_sub_breakpoints, ht1]
  have hpos : 1 - t j.castSucc ≠ 0 := (sub_pos.mpr (ht_lt j)).ne'
  field_simp [hpos]

/-- **Pointwise Kusuoka step-spectrum identity**: the step spectrum with heights `T m` equals
everywhere on `ℝ` the finite $\mathrm{CVaR}$-spectrum combination
`∑ j, m j * cvarSpectrum (t j)`. -/
theorem stepSpectrum_kusuokaTransitionMatrix_eq_sum_cvarSpectrum {M : ℕ} {t : Fin (M + 2) → ℝ}
    (ht : StrictMono t) (ht0 : t 0 = 0) (ht1 : t (Fin.last (M + 1)) = 1)
    (m : Fin (M + 1) → ℝ) (u : ℝ) :
    stepSpectrum t
      (fun i ↦ ∑ j : Fin (M + 1), kusuokaTransitionMatrix (fun k ↦ t k.castSucc) i j * m j) u =
      ∑ j : Fin (M + 1), m j * cvarSpectrum (t j.castSucc) u := by
  by_cases hu1 : u = 1
  · subst hu1
    rw [stepSpectrum_apply]
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_le : t j.castSucc ≤ 1 := ht1 ▸ ht.monotone (Fin.le_last j.castSucc)
    simp [kusuokaTransitionMatrix_apply, cvarSpectrum_apply, Fin.le_last, hj_le, mul_comm]
  · by_cases hu_mem : u ∈ Set.Ico (0 : ℝ) 1
    · obtain ⟨i, hi⟩ := exists_mem_step_interval (t := t) (ht0.symm ▸ ht1.symm ▸ hu_mem)
      rw [stepSpectrum_eq_of_mem_Ico ht ht1 _ hi]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hiff : j ≤ i ↔ t j.castSucc ≤ u :=
        ⟨fun hji ↦ (ht.monotone (Fin.castSucc_le_castSucc_iff.mpr hji)).trans hi.1,
         fun htu ↦ le_of_not_gt fun hij ↦ by
          have hidx : i.succ ≤ j.castSucc := by
            simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega
          exact hi.2.not_ge ((ht.monotone hidx).trans htu)⟩
      simp only [kusuokaTransitionMatrix_apply, cvarSpectrum_apply, hu_mem.2.le, and_true, hiff]
      split_ifs <;> ring
    · rw [stepSpectrum_apply, ite_eq_right (fun h ↦ absurd h hu1)]
      have hlhs : (∑ i : Fin (M + 1), Set.indicator (Set.Ico (t i.castSucc) (t i.succ))
          (fun _ ↦ ∑ j : Fin (M + 1),
            kusuokaTransitionMatrix (fun k ↦ t k.castSucc) i j * m j) u) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem
          (fun (hmem : u ∈ Set.Ico (t i.castSucc) (t i.succ)) ↦ hu_mem
            ⟨(ht0 ▸ ht.monotone (Fin.zero_le i.castSucc)).trans hmem.1,
              hmem.2.trans_le (ht1 ▸ ht.monotone (Fin.le_last i.succ))⟩) _
      have hrhs : ∑ j : Fin (M + 1), m j * cvarSpectrum (t j.castSucc) u = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hnot : ¬ (t j.castSucc ≤ u ∧ u ≤ 1) := fun ⟨h1, h2⟩ ↦
            hu_mem ⟨(ht0 ▸ ht.monotone (Fin.zero_le j.castSucc)).trans h1, lt_of_le_of_ne h2 hu1⟩
          simp [cvarSpectrum_apply, hnot]
      rw [hlhs, hrhs]

/-- Applying the Kusuoka transition matrix to probability weights `m` produces a valid risk
spectrum. -/
theorem isRiskSpectrum_stepSpectrum_kusuokaTransitionMatrix {M : ℕ} {t : Fin (M + 2) → ℝ}
    (ht : StrictMono t) (ht0 : t 0 = 0) (ht1 : t (Fin.last (M + 1)) = 1)
    {m : Fin (M + 1) → ℝ} (hm_nonneg : ∀ j, 0 ≤ m j) (hm_sum : ∑ j : Fin (M + 1), m j = 1) :
    IsRiskSpectrum (stepSpectrum t
      (fun i ↦ ∑ j : Fin (M + 1), kusuokaTransitionMatrix (fun k ↦ t k.castSucc) i j * m j)) := by
  have ht_lt : ∀ j : Fin (M + 1), t j.castSucc < 1 :=
    fun j ↦ ht1 ▸ ht (Fin.castSucc_lt_last j)
  exact isRiskSpectrum_stepSpectrum ht ht0 ht1
    (kusuokaTransitionMatrix_mulVec_nonneg ht_lt hm_nonneg)
    (kusuokaTransitionMatrix_mulVec_monotone ht_lt hm_nonneg)
    ((sum_kusuokaTransitionMatrix_mul_sub_eq_sum ht1 ht_lt m).trans hm_sum)

/-- **Finite Kusuoka evaluation formula**: the spectral risk measure of the step spectrum with
heights `T m` equals `∑ j, m j * expectedShortfall μ (t j.castSucc)`. -/
theorem spectralRiskMeasure_stepSpectrum_kusuokaTransitionMatrix {M : ℕ} {t : Fin (M + 2) → ℝ}
    (ht : StrictMono t) (ht0 : t 0 = 0) (ht1 : t (Fin.last (M + 1)) = 1)
    (m : Fin (M + 1) → ℝ) {μ : Measure ℝ}
    (hμ : IntegrableOn μ.quantile (Set.Ioo (0 : ℝ) 1)) :
    spectralRiskMeasure (stepSpectrum t
      (fun i ↦ ∑ j : Fin (M + 1), kusuokaTransitionMatrix (fun k ↦ t k.castSucc) i j * m j)) μ =
      ∑ j : Fin (M + 1), m j * expectedShortfall μ (t j.castSucc) := by
  have hcongr : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      stepSpectrum t (fun i ↦ ∑ j : Fin (M + 1),
        kusuokaTransitionMatrix (fun k ↦ t k.castSucc) i j * m j) u * μ.quantile u =
      ∑ j : Fin (M + 1), m j * (cvarSpectrum (t j.castSucc) u * μ.quantile u) := fun u _ ↦ by
    rw [stepSpectrum_kusuokaTransitionMatrix_eq_sum_cvarSpectrum ht ht0 ht1 m u, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [spectralRiskMeasure_apply, setIntegral_congr_fun measurableSet_Ioo hcongr,
    integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_mem : t j.castSucc ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨ht0 ▸ ht.monotone (Fin.zero_le j.castSucc), ht1 ▸ ht (Fin.castSucc_lt_last j)⟩
    rw [integral_const_mul, ← spectralRiskMeasure_apply,
      spectralRiskMeasure_cvarSpectrum_eq_expectedShortfall hj_mem]
  · exact fun j _ ↦
      (integrableOn_cvarSpectrum_mul (ht1 ▸ ht (Fin.castSucc_lt_last j)) hμ).const_mul (m j)

/-- Nonnegativity of `kusuokaWeight t σ` for nonnegative nondecreasing `σ` and breakpoints
`t j.castSucc < 1`. -/
theorem kusuokaWeight_nonneg {M : ℕ} {t : Fin (M + 2) → ℝ}
    (ht_lt : ∀ j : Fin (M + 1), t j.castSucc < 1) {σ : Fin (M + 1) → ℝ}
    (hσ_nonneg : ∀ i, 0 ≤ σ i) (hσ_mono : Monotone σ) (j : Fin (M + 1)) :
    0 ≤ kusuokaWeight t σ j := by
  rw [kusuokaWeight_apply]
  refine mul_nonneg (sub_pos.mpr (ht_lt j)).le (sub_nonneg.mpr ?_)
  split_ifs with hj
  · exact hσ_mono (by simp [Fin.le_def])
  · exact hσ_nonneg j

/-- **Right inverse of the Kusuoka transition matrix**: multiplying `kusuokaTransitionMatrix` by
`kusuokaWeight t σ` recovers `σ` exactly. -/
theorem kusuokaTransitionMatrix_mulVec_kusuokaWeight {M : ℕ} {t : Fin (M + 2) → ℝ}
    (ht_lt : ∀ j : Fin (M + 1), t j.castSucc < 1) (σ : Fin (M + 1) → ℝ) (i : Fin (M + 1)) :
    ∑ j : Fin (M + 1),
      kusuokaTransitionMatrix (fun k ↦ t k.castSucc) i j * kusuokaWeight t σ j = σ i := by
  have hterm : ∀ j : Fin (M + 1),
      kusuokaTransitionMatrix (fun k ↦ t k.castSucc) i j * kusuokaWeight t σ j =
      if j ≤ i then (σ j - if h : 0 < j.val then σ ⟨j.val - 1, by omega⟩ else 0) else 0 :=
          fun j ↦ by
    rw [kusuokaTransitionMatrix_apply, kusuokaWeight_apply]
    by_cases hji : j ≤ i
    · simp only [hji, ↓reduceIte]
      rw [← mul_assoc, inv_mul_cancel₀ (sub_pos.mpr (ht_lt j)).ne', one_mul]
    · simp only [hji, ↓reduceIte, zero_mul]
  simp_rw [hterm]
  exact sum_fin_diff_le σ i

/-- Total sum of `kusuokaWeight t σ` equals the step-spectrum area
`∑ i, σ i * (t i.succ - t i.castSucc)`. -/
theorem sum_kusuokaWeight_eq_sum {M : ℕ} {t : Fin (M + 2) → ℝ}
    (ht1 : t (Fin.last (M + 1)) = 1) (ht_lt : ∀ j : Fin (M + 1), t j.castSucc < 1)
    (σ : Fin (M + 1) → ℝ) :
    ∑ j : Fin (M + 1), kusuokaWeight t σ j =
      ∑ i : Fin (M + 1), σ i * (t i.succ - t i.castSucc) := by
  rw [← sum_kusuokaTransitionMatrix_mul_sub_eq_sum ht1 ht_lt (kusuokaWeight t σ)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [kusuokaTransitionMatrix_mulVec_kusuokaWeight ht_lt σ i]

/-- **Exact finite Kusuoka representation of every step risk spectrum**: for any step spectrum
`stepSpectrum t σ` with strictly increasing breakpoints from `0` to `1`,
`spectralRiskMeasure (stepSpectrum t σ) μ` equals the weighted $\mathrm{CVaR}$ sum with weights
`kusuokaWeight t σ`. -/
theorem spectralRiskMeasure_stepSpectrum_eq_sum_expectedShortfall {M : ℕ} {t : Fin (M + 2) → ℝ}
    (ht : StrictMono t) (ht0 : t 0 = 0) (ht1 : t (Fin.last (M + 1)) = 1)
    (σ : Fin (M + 1) → ℝ) {μ : Measure ℝ}
    (hμ : IntegrableOn μ.quantile (Set.Ioo (0 : ℝ) 1)) :
    spectralRiskMeasure (stepSpectrum t σ) μ =
      ∑ j : Fin (M + 1), kusuokaWeight t σ j * expectedShortfall μ (t j.castSucc) := by
  have ht_lt : ∀ j : Fin (M + 1), t j.castSucc < 1 :=
    fun j ↦ ht1 ▸ ht (Fin.castSucc_lt_last j)
  have hfun : σ = fun i ↦ ∑ j : Fin (M + 1),
      kusuokaTransitionMatrix (fun k ↦ t k.castSucc) i j * kusuokaWeight t σ j :=
    funext fun i ↦ (kusuokaTransitionMatrix_mulVec_kusuokaWeight ht_lt σ i).symm
  conv_lhs => rw [hfun]
  exact spectralRiskMeasure_stepSpectrum_kusuokaTransitionMatrix ht ht0 ht1
    (kusuokaWeight t σ) hμ

end StepAndKusuoka

end ProbabilityTheory
