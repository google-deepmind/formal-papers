module

public import TauCeti.Probability.Distributions.NoncentralT.Cdf

/-!
# Noncentral Student-$t$ Stochastic Monotonicity and Reflection Symmetry

Stochastic-monotonicity, atomlessness, and reflection-symmetry properties of the central and
noncentral Student's $t$ distributions (`TauCeti.Probability.studentTMeasure`,
`TauCeti.Probability.noncentralTMeasure`).

## Main declarations

- `TauCeti.Probability.nullSingletonClass_studentTMeasure`,
  `TauCeti.Probability.cdf_noncentralTMeasure_neg`, `TauCeti.Probability.cdf_studentTMeasure_neg`,
  `TauCeti.Probability.quantile_noncentralTMeasure_one_sub`,
  `TauCeti.Probability.quantile_studentTMeasure_one_sub`: atomlessness and reflection identities
  for central and noncentral Student's $t$ cumulative distribution functions and interior
  quantiles.
- `TauCeti.Probability.strictAnti_cdf_noncentralTMeasure`,
  `TauCeti.Probability.antitone_cdf_noncentralTMeasure`,
  `TauCeti.Probability.strictMono_measureReal_Ioi_noncentralTMeasure`,
  `TauCeti.Probability.strictMono_measureReal_Ici_noncentralTMeasure`,
  `TauCeti.Probability.strictMono_quantile_noncentralTMeasure_right`,
  `TauCeti.Probability.monotone_quantile_noncentralTMeasure_right`: strict first-order stochastic
  dominance of `noncentralTMeasure ν δ` in the noncentrality parameter `δ` for `0 < ν`.

## References

* Aaron McDaid, Zoltán Kutalik, Valentin Rousson, *A five-decision testing procedure to infer on
  unidimensional parameter*, arXiv:1710.06676 (2017) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

section StudentTSymmetryAndMonotonicity

/-- Student's $t$ law has no atoms at any parameter (including its nonpositive zero-measure
branch). -/
theorem nullSingletonClass_studentTMeasure (ν : ℝ) : NullSingletonClass (studentTMeasure ν) :=
  ⟨fun x ↦ studentTMeasure_absolutelyContinuous ν (measure_singleton x)⟩

/-- Reflection identity for the noncentral Student's $t$ cumulative distribution function: for
`0 < ν`, evaluating at `-x` complements the cumulative distribution function at `x` with negated
noncentrality `-δ`. -/
theorem cdf_noncentralTMeasure_neg {ν : ℝ} (hν : 0 < ν) (δ x : ℝ) :
    cdf (noncentralTMeasure ν δ) (-x) = 1 - cdf (noncentralTMeasure ν (-δ)) x := by
  let _ := isProbabilityMeasure_noncentralTMeasure hν (-δ)
  have hneg : (noncentralTMeasure ν (-δ)).neg = noncentralTMeasure ν δ := by
    rw [Measure.neg_def]
    simp
  have h := Measure.cdf_neg_of_measure_singleton_eq_zero
    (μ := noncentralTMeasure ν (-δ)) (x := -x) (by simp)
  simpa [hneg] using h

/-- Reflection symmetry of the central Student's $t$ cumulative distribution function for
`0 < ν`. -/
theorem cdf_studentTMeasure_neg {ν : ℝ} (hν : 0 < ν) (x : ℝ) :
    cdf (studentTMeasure ν) (-x) = 1 - cdf (studentTMeasure ν) x := by
  simpa [noncentralTMeasure_zero_noncentrality] using cdf_noncentralTMeasure_neg hν 0 x

/-- Reflection identity for interior quantiles (`u ∈ Ioo 0 1`) of the noncentral Student's $t$
distribution (`0 < ν`). -/
theorem quantile_noncentralTMeasure_one_sub {ν u : ℝ} (hν : 0 < ν) (δ : ℝ) (hu : u ∈ Ioo 0 1) :
    (noncentralTMeasure ν δ).quantile (1 - u) = -(noncentralTMeasure ν (-δ)).quantile u := by
  let _ := isProbabilityMeasure_noncentralTMeasure hν δ
  let _ := isProbabilityMeasure_noncentralTMeasure hν (-δ)
  have hu' : 1 - u ∈ Ioo 0 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  refine (quantile_noncentralTMeasure_eq_iff hν δ hu').mpr ?_
  rw [← cdf_noncentralTMeasure_eq hν δ, cdf_noncentralTMeasure_neg hν δ,
    Measure.cdf_quantile _ (continuous_cdf_noncentralTMeasure hν (-δ)) hu.1 hu.2]

/-- Antisymmetry of interior quantiles (`u ∈ Ioo 0 1`) of the central Student's $t$ distribution
around `u = 1 / 2` (`0 < ν`). -/
theorem quantile_studentTMeasure_one_sub {ν u : ℝ} (hν : 0 < ν) (hu : u ∈ Ioo 0 1) :
    (studentTMeasure ν).quantile (1 - u) = -(studentTMeasure ν).quantile u := by
  simpa [noncentralTMeasure_zero_noncentrality] using quantile_noncentralTMeasure_one_sub hν 0 hu

/-- **Strict stochastic antitonicity of the noncentral Student's $t$ CDF**: for fixed degrees of
freedom `0 < ν` and threshold `x : ℝ`, `δ ↦ cdf (noncentralTMeasure ν δ) x` is strictly
decreasing. -/
theorem strictAnti_cdf_noncentralTMeasure {ν : ℝ} (hν : 0 < ν) (x : ℝ) :
    StrictAnti fun δ ↦ cdf (noncentralTMeasure ν δ) x := by
  intro δ₁ δ₂ hδ
  dsimp only
  rw [cdf_noncentralTMeasure_eq hν δ₂ x, cdf_noncentralTMeasure_eq hν δ₁ x]
  let _ := isProbabilityMeasure_chiSquaredMeasure hν.le
  have hmeas₁ : Measurable fun v : ℝ ↦ cdf (gaussianReal 0 1) (x * √(v / ν) - δ₂) :=
    (monotone_cdf (gaussianReal 0 1)).measurable.comp (by fun_prop)
  have hmeas₂ : Measurable fun v : ℝ ↦ cdf (gaussianReal 0 1) (x * √(v / ν) - δ₁) :=
    (monotone_cdf (gaussianReal 0 1)).measurable.comp (by fun_prop)
  have hint₁ : Integrable (fun v : ℝ ↦ cdf (gaussianReal 0 1) (x * √(v / ν) - δ₂))
      (chiSquaredMeasure ν) :=
    Integrable.of_bound hmeas₁.aestronglyMeasurable 1
      (ae_of_all _ fun v ↦ by rw [Real.norm_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _)
  have hint₂ : Integrable (fun v : ℝ ↦ cdf (gaussianReal 0 1) (x * √(v / ν) - δ₁))
      (chiSquaredMeasure ν) :=
    Integrable.of_bound hmeas₂.aestronglyMeasurable 1
      (ae_of_all _ fun v ↦ by rw [Real.norm_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _)
  have hd_nn : 0 ≤ᵐ[chiSquaredMeasure ν] fun v ↦
      cdf (gaussianReal 0 1) (x * √(v / ν) - δ₁) - cdf (gaussianReal 0 1) (x * √(v / ν) - δ₂) :=
    ae_of_all _ fun v ↦ sub_nonneg.mpr (monotone_cdf (gaussianReal 0 1) (by linarith))
  have hd_pos : 0 < ∫ v,
      (cdf (gaussianReal 0 1) (x * √(v / ν) - δ₁) - cdf (gaussianReal 0 1) (x * √(v / ν) - δ₂))
      ∂chiSquaredMeasure ν := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hd_nn) (fun hzero ↦ ?_)
    have hd_ae0 := (integral_eq_zero_iff_of_nonneg_ae hd_nn (hint₂.sub hint₁)).mp hzero.symm
    obtain ⟨v, hdv, hv⟩ := (hd_ae0.and (ae_pos_chiSquaredMeasure hν)).exists
    have hlt : cdf (gaussianReal 0 1) (x * √(v / ν) - δ₂) <
        cdf (gaussianReal 0 1) (x * √(v / ν) - δ₁) :=
      strictMono_cdf_gaussianReal 0 one_ne_zero (by linarith)
    dsimp only [Pi.zero_apply] at hdv
    linarith
  rwa [integral_sub hint₂ hint₁, sub_pos] at hd_pos

/-- Weak antitonicity of the noncentral Student's $t$ cumulative distribution function in `δ` for
`0 < ν`. -/
theorem antitone_cdf_noncentralTMeasure {ν : ℝ} (hν : 0 < ν) (x : ℝ) :
    Antitone fun δ ↦ cdf (noncentralTMeasure ν δ) x :=
  (strictAnti_cdf_noncentralTMeasure hν x).antitone

/-- **Strict monotonicity of upper-tail probabilities** `(noncentralTMeasure ν δ).real (Ioi x)` in
the noncentrality parameter `δ` for `0 < ν`. -/
theorem strictMono_measureReal_Ioi_noncentralTMeasure {ν : ℝ} (hν : 0 < ν) (x : ℝ) :
    StrictMono fun δ ↦ (noncentralTMeasure ν δ).real (Ioi x) := by
  intro δ₁ δ₂ hδ
  dsimp only
  let _ := isProbabilityMeasure_noncentralTMeasure hν δ₁
  let _ := isProbabilityMeasure_noncentralTMeasure hν δ₂
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf, Measure.measureReal_Ioi_eq_one_sub_cdf]
  linarith [strictAnti_cdf_noncentralTMeasure hν x hδ]

/-- **Strict monotonicity of closed upper-tail probabilities**
`(noncentralTMeasure ν δ).real (Ici x)` in `δ` for `0 < ν`. -/
theorem strictMono_measureReal_Ici_noncentralTMeasure {ν : ℝ} (hν : 0 < ν) (x : ℝ) :
    StrictMono fun δ ↦ (noncentralTMeasure ν δ).real (Ici x) := by
  intro δ₁ δ₂ hδ
  dsimp only
  let _ := isProbabilityMeasure_noncentralTMeasure hν δ₁
  let _ := isProbabilityMeasure_noncentralTMeasure hν δ₂
  rw [← measureReal_congr (Ioi_ae_eq_Ici (a := x)), ← measureReal_congr (Ioi_ae_eq_Ici (a := x))]
  exact strictMono_measureReal_Ioi_noncentralTMeasure hν x hδ

/-- **Strict monotonicity of interior quantiles** `δ ↦ (noncentralTMeasure ν δ).quantile u` in the
noncentrality parameter `δ` for `0 < ν` and `u ∈ Ioo 0 1`. -/
theorem strictMono_quantile_noncentralTMeasure_right {ν u : ℝ} (hν : 0 < ν) (hu : u ∈ Ioo 0 1) :
    StrictMono fun δ ↦ (noncentralTMeasure ν δ).quantile u := by
  intro δ₁ δ₂ hδ
  dsimp only
  let _ := isProbabilityMeasure_noncentralTMeasure hν δ₁
  let _ := isProbabilityMeasure_noncentralTMeasure hν δ₂
  have hc₁ : cdf (noncentralTMeasure ν δ₁) ((noncentralTMeasure ν δ₁).quantile u) = u :=
    Measure.cdf_quantile _ (continuous_cdf_noncentralTMeasure hν δ₁) hu.1 hu.2
  have hc₂ : cdf (noncentralTMeasure ν δ₂) ((noncentralTMeasure ν δ₂).quantile u) = u :=
    Measure.cdf_quantile _ (continuous_cdf_noncentralTMeasure hν δ₂) hu.1 hu.2
  have hanti := strictAnti_cdf_noncentralTMeasure hν ((noncentralTMeasure ν δ₁).quantile u) hδ
  dsimp only at hanti
  have hlt : cdf (noncentralTMeasure ν δ₂) ((noncentralTMeasure ν δ₁).quantile u) <
      cdf (noncentralTMeasure ν δ₂) ((noncentralTMeasure ν δ₂).quantile u) := by
    calc cdf (noncentralTMeasure ν δ₂) ((noncentralTMeasure ν δ₁).quantile u)
        < cdf (noncentralTMeasure ν δ₁) ((noncentralTMeasure ν δ₁).quantile u) := hanti
      _ = u := hc₁
      _ = cdf (noncentralTMeasure ν δ₂) ((noncentralTMeasure ν δ₂).quantile u) := hc₂.symm
  exact (strictMono_cdf_noncentralTMeasure hν δ₂).lt_iff_lt.mp hlt

/-- Weak monotonicity of interior quantiles in `δ` for `0 < ν` and `u ∈ Ioo 0 1`. -/
theorem monotone_quantile_noncentralTMeasure_right {ν u : ℝ} (hν : 0 < ν) (hu : u ∈ Ioo 0 1) :
    Monotone fun δ ↦ (noncentralTMeasure ν δ).quantile u :=
  (strictMono_quantile_noncentralTMeasure_right hν hu).monotone

end StudentTSymmetryAndMonotonicity

end TauCeti.Probability
