module

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Gaussian Differential Privacy Mechanisms

This module establishes the classical $(\varepsilon, \delta)$-differential privacy calibration and
indistinguishability theorems for scalar and Euclidean vector Gaussian mechanisms:

1. **Gaussian tail calibration (`InformationTheory.gaussianQ_calibrated_le`)**: for
   $\varepsilon \in (0, 1]$ and $\delta \in (0, 1)$, setting
   $c = \sqrt{2 \ln(1.25 / \delta)}$ yields $Q(c - \varepsilon / (2c)) \le \delta$.
2. **Right product stability (`InformationTheory.IsApproxIndistinguishable.prod_right_prob`)**:
   if $P \approx_{\varepsilon, \delta} Q$ and $\nu$ is a probability measure, then
   $P \otimes \nu \approx_{\varepsilon, \delta} Q \otimes \nu$.
3. **Scalar and isotropic multivariate Gaussian indistinguishability**:
   `InformationTheory.isApproxIndistinguishable_gaussianReal_calibrated` and
   `InformationTheory.isApproxIndistinguishable_isotropicMultivariateGaussian` prove that
   perturbing scalar queries of sensitivity $\Delta$ or Euclidean queries of $\ell_2$-sensitivity
   $\Delta$ with independent Gaussian noise of standard deviation
   $\sigma \ge \Delta \sqrt{2 \ln(1.25 / \delta)} / \varepsilon$ ($\varepsilon \in (0, 1]$,
   $\delta \in (0, 1)$) yields $(\varepsilon, \delta)$-indistinguishability.
4. **Scalar and vector Gaussian differential privacy and sharpness witnesses**:
   `InformationTheory.isDifferentiallyPrivate_gaussianScalar_calibrated`,
   `InformationTheory.isDifferentiallyPrivate_gaussianVector`, positive Boolean witnesses, a
   large-$\varepsilon$ sharpness witness at $\varepsilon = 5$ demonstrating that the
   $\varepsilon \le 1$ restriction in the classical calibration bound cannot be omitted, and a
   zero-variance failure witness at $\sigma = 0$.

## Main declarations

- `InformationTheory.gaussianQ_calibrated_le`: tail calibration $Q(c - \varepsilon / (2c)) \le
  \delta$ for $c = \sqrt{2 \ln(1.25 / \delta)}$, $\varepsilon \in (0, 1]$, $\delta \in (0, 1)$.
- `InformationTheory.IsApproxIndistinguishable.prod_right_prob`: right product preservation with
  an arbitrary probability measure.
- `InformationTheory.isApproxIndistinguishable_gaussianReal_calibrated`: $(\varepsilon,
  \delta)$-approximate indistinguishability for equal-variance univariate Gaussian distributions.
- `InformationTheory.isApproxIndistinguishable_isotropicMultivariateGaussian`:
  $(\varepsilon, \delta)$-approximate indistinguishability for isotropic multivariate Gaussian
  distributions on `EuclideanSpace ℝ ι`.
- `InformationTheory.isDifferentiallyPrivate_gaussianScalar_calibrated`,
  `InformationTheory.isDifferentiallyPrivate_gaussianVector`: $(\varepsilon, \delta)$-differential
  privacy of scalar and $\ell_2$-sensitivity Euclidean Gaussian mechanisms.
- `InformationTheory.isDifferentiallyPrivate_bool_gaussianScalar_calibrated`,
  `InformationTheory.isDifferentiallyPrivate_bool_gaussianVector`,
  `InformationTheory.not_isApproxIndistinguishable_gaussianReal_of_large_eps`,
  `InformationTheory.not_isApproxIndistinguishable_gaussianReal_zero_var`: positive witnesses,
  large-$\varepsilon$ sharpness witness, and zero-variance sharpness witness.

## References

* Andrea P. Hernandez, Michael Ibrahim, Nagi Gebraeel, *Private and Distributionally Robust
  Federated Multiclass Classification*, arXiv:2610.13631 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace InformationTheory

/-! ### Gaussian tail calibration and right product stability -/

section TailCalibration

private lemma sqrt_two_log_calibration_bounds {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    0 < Real.sqrt (2 * Real.log (1.25 / δ)) ∧
    Real.sqrt (2 * Real.log (1.25 / δ)) ^ 2 = 2 * Real.log (1.25 / δ) ∧
    2 / 5 < Real.sqrt (2 * Real.log (1.25 / δ)) ^ 2 ∧
    3 / 5 < Real.sqrt (2 * Real.log (1.25 / δ)) := by
  set c : ℝ := Real.sqrt (2 * Real.log (1.25 / δ))
  have hdiv_pos : 0 < 1.25 / δ := by positivity
  have hlog_lb : 1 - (1.25 / δ)⁻¹ ≤ Real.log (1.25 / δ) :=
    Real.one_sub_inv_le_log_of_pos hdiv_pos
  have hinv_lt : (1.25 / δ)⁻¹ < 4 / 5 := by
    rw [inv_div, div_lt_iff₀ (by norm_num)]
    linarith
  have hlog_gt : 1 / 5 < Real.log (1.25 / δ) := by linarith
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hc_sq : c ^ 2 = 2 * Real.log (1.25 / δ) := Real.sq_sqrt (by linarith)
  have hc_sq_gt : 2 / 5 < c ^ 2 := by linarith
  have hc_gt : 3 / 5 < c := by
    nlinarith [sq_nonneg (c - 3 / 5)]
  exact ⟨hc_pos, hc_sq, hc_sq_gt, hc_gt⟩

/-- **Gaussian tail calibration inequality**: for $\varepsilon \in (0, 1]$ and $\delta \in (0, 1)$,
setting $c = \sqrt{2 \ln(1.25 / \delta)}$ guarantees $Q(c - \varepsilon / (2c)) \le \delta$. -/
theorem gaussianQ_calibrated_le {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hδ1 : δ < 1) :
    gaussianQ
        (Real.sqrt (2 * Real.log (1.25 / δ)) -
          ε / (2 * Real.sqrt (2 * Real.log (1.25 / δ)))) ≤
      δ := by
  set c : ℝ := Real.sqrt (2 * Real.log (1.25 / δ))
  obtain ⟨hc_pos, hc_sq, hc_sq_gt, hc_gt⟩ := sqrt_two_log_calibration_bounds hδ hδ1
  change 0 < c at hc_pos
  change c ^ 2 = 2 * Real.log (1.25 / δ) at hc_sq
  change 2 / 5 < c ^ 2 at hc_sq_gt
  change 3 / 5 < c at hc_gt
  have hdiv_pos : 0 < 1.25 / δ := by positivity
  have hexp_c : Real.exp (-c ^ 2 / 2) = 4 / 5 * δ := by
    rw [show -c ^ 2 / 2 = -Real.log (1.25 / δ) by linarith, Real.exp_neg,
      Real.exp_log hdiv_pos, inv_div]
    ring
  rcases le_or_gt 0 (c - ε / (2 * c)) with hx | hx
  · have hchern := gaussianQ_le_half_mul_exp_neg_sq_div_two hx
    have hexp_le : Real.exp (-(c - ε / (2 * c)) ^ 2 / 2) ≤
        Real.exp (-c ^ 2 / 2 + 1 / 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq_nonneg : 0 ≤ ε ^ 2 / (8 * c ^ 2) := by positivity
      have hid : -(c - ε / (2 * c)) ^ 2 / 2 = -c ^ 2 / 2 + ε / 2 - ε ^ 2 / (8 * c ^ 2) := by
        rw [sub_sq, div_pow, mul_pow]
        field_simp
        ring
      linarith
    have hexp_half : Real.exp (1 / 2 : ℝ) < 5 / 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < (5 / 2 : ℝ) ^ 2 := by
        rw [← Real.exp_natCast_mul, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num]
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    rw [Real.exp_add, hexp_c] at hexp_le
    have hmul : (1 / 2 : ℝ) * (4 / 5 * δ * Real.exp (1 / 2 : ℝ)) ≤ δ := by
      nlinarith
    linarith
  · set y : ℝ := -(c - ε / (2 * c))
    have hy_pos : 0 < y := neg_pos.mpr hx
    have hq_eq : gaussianQ (c - ε / (2 * c)) =
        1 / 2 + (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..y, Real.exp (-u ^ 2 / 2) := by
      rw [show c - ε / (2 * c) = -y by ring, gaussianQ_neg,
        gaussianQ_eq_half_sub_intervalIntegral y]
      ring
    have hint_le : ∫ u in (0 : ℝ)..y, Real.exp (-u ^ 2 / 2) ≤ y := by
      have hmono := intervalIntegral.integral_mono_on (μ := volume) hy_pos.le
        ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)).intervalIntegrable 0 y)
        ((continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).intervalIntegrable 0 y)
        fun u _ ↦ Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hmono
      exact hmono
    have hy_lt : y < 1 / 6 := by
      have hy_le : y ≤ 1 / (2 * c) - c := by
        dsimp only [y]
        have hdiv : ε / (2 * c) ≤ 1 / (2 * c) :=
          div_le_div_of_nonneg_right hε1 (by positivity)
        linarith
      have hlt_sub : 1 / (2 * c) - c < 1 / 6 := by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
        nlinarith [show c ^ 2 = c * c from sq c]
      exact hy_le.trans_lt hlt_sub
    have hsp_inv : (Real.sqrt (2 * Real.pi))⁻¹ < 1 / 2 := by
      have hsp_gt : (2 : ℝ) < Real.sqrt (2 * Real.pi) := by
        rw [Real.lt_sqrt zero_le_two]
        linarith [Real.pi_gt_three]
      have hsp_pos : 0 < Real.sqrt (2 * Real.pi) := by positivity
      have hmul : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * Real.pi) = 1 :=
        inv_mul_cancel₀ hsp_pos.ne'
      nlinarith
    have hq_lt : gaussianQ (c - ε / (2 * c)) < 7 / 12 := by
      rw [hq_eq]
      have hsp_nonneg : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
      nlinarith
    have hc_sq_lt : c ^ 2 < 1 / 2 := by
      have hmul : c * (c - ε / (2 * c)) < 0 := mul_neg_of_pos_of_neg hc_pos hx
      have hid : c * (c - ε / (2 * c)) = c ^ 2 - ε / 2 := by
        field_simp
      linarith
    have hpow4 : (5 / (4 * δ)) ^ 4 < 4 := by
      have hlog_lt : ((4 : ℕ) : ℝ) * Real.log (1.25 / δ) < 1 := by
        rw [show ((4 : ℕ) : ℝ) * Real.log (1.25 / δ) =
          2 * (2 * Real.log (1.25 / δ)) by ring, ← hc_sq]
        linarith
      have hexp_lt : Real.exp (((4 : ℕ) : ℝ) * Real.log (1.25 / δ)) < Real.exp 1 :=
        Real.exp_lt_exp.mpr hlog_lt
      rw [Real.exp_natCast_mul, Real.exp_log hdiv_pos,
        show (1.25 / δ : ℝ) = 5 / (4 * δ) by ring] at hexp_lt
      linarith [Real.exp_one_lt_d9]
    have hδ_gt : 7 / 8 < δ := by
      have hsq2 : (5 / (4 * δ)) ^ 2 < 2 := by
        nlinarith [sq_nonneg ((5 / (4 * δ)) ^ 2)]
      have hmul : (5 / (4 * δ)) ^ 2 * (16 * δ ^ 2) = 25 := by
        field_simp
        ring
      have h25 : 25 < 32 * δ ^ 2 := by nlinarith
      nlinarith [sq_nonneg (δ - 7 / 8)]
    linarith

/-- Right product stability: if $\mu_1 \approx_{\varepsilon, \delta} \mu_2$ and $\nu$ is a
probability measure, then $\mu_1 \otimes \nu \approx_{\varepsilon, \delta} \mu_2 \otimes \nu$. -/
theorem IsApproxIndistinguishable.prod_right_prob {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {ε δ : ℝ} {μ₁ μ₂ : Measure X}
    (h : IsApproxIndistinguishable ε δ μ₁ μ₂) (ν : Measure Y) [IsProbabilityMeasure ν] :
    IsApproxIndistinguishable ε δ (μ₁.prod ν) (μ₂.prod ν) := by
  have _ : IsFiniteMeasure μ₁ := h.isFiniteMeasure_left
  have _ : IsFiniteMeasure μ₂ := h.isFiniteMeasure_right
  have hδ : 0 ≤ δ := by
    have h0 := (h.approxIndistinguishableReal MeasurableSet.empty).1
    simpa using h0
  have hone : ∀ {P Q : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure Q],
      IsApproxIndistinguishable ε δ P Q →
      ∀ {E : Set (X × Y)}, MeasurableSet E →
        (P.prod ν).real E ≤ Real.exp ε * (Q.prod ν).real E + δ := by
    intro P Q _ _ hPQ E hE
    have hsec : ∀ y : Y,
        P ((fun x ↦ (x, y)) ⁻¹' E) ≤
          ENNReal.ofReal (Real.exp ε) * Q ((fun x ↦ (x, y)) ⁻¹' E) + ENNReal.ofReal δ := by
      intro y
      have hEy : MeasurableSet ((fun x ↦ (x, y)) ⁻¹' E) :=
        (measurable_id.prodMk measurable_const) hE
      have hReal := (hPQ.approxIndistinguishableReal hEy).1
      have hof := ENNReal.ofReal_le_ofReal hReal
      rw [ofReal_measureReal,
        ENNReal.ofReal_add (mul_nonneg (Real.exp_nonneg ε) measureReal_nonneg) hδ,
        ENNReal.ofReal_mul (Real.exp_nonneg ε), ofReal_measureReal] at hof
      exact hof
    have hmeas_prod : (P.prod ν) E ≤
        ENNReal.ofReal (Real.exp ε) * (Q.prod ν) E + ENNReal.ofReal δ := by
      rw [Measure.prod_apply_symm hE, Measure.prod_apply_symm hE]
      calc
        ∫⁻ y, P ((fun x ↦ (x, y)) ⁻¹' E) ∂ν
            ≤ ∫⁻ y, ENNReal.ofReal (Real.exp ε) * Q ((fun x ↦ (x, y)) ⁻¹' E) +
                ENNReal.ofReal δ ∂ν := lintegral_mono hsec
        _ = ∫⁻ y, ENNReal.ofReal (Real.exp ε) * Q ((fun x ↦ (x, y)) ⁻¹' E) ∂ν +
              ∫⁻ _, ENNReal.ofReal δ ∂ν := lintegral_add_right _ measurable_const
        _ = ENNReal.ofReal (Real.exp ε) * (∫⁻ y, Q ((fun x ↦ (x, y)) ⁻¹' E) ∂ν) +
              ENNReal.ofReal δ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const,
              measure_univ, mul_one]
    have hfin : ENNReal.ofReal (Real.exp ε) * (Q.prod ν) E + ENNReal.ofReal δ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ E),
        ENNReal.ofReal_ne_top⟩
    have hreal := ENNReal.toReal_mono hfin hmeas_prod
    simpa [measureReal_def, ENNReal.toReal_add, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_nonneg ε), ENNReal.toReal_ofReal hδ,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ E)] using hreal
  rw [isApproxIndistinguishable_iff_forall]
  intro E hE
  exact (approxIndistinguishableReal_iff _ _ _ _).mpr ⟨hone h hE, hone h.symm hE⟩

end TailCalibration

/-! ### Scalar and isotropic multivariate Gaussian indistinguishability -/

section GaussianIndistinguishability

private lemma gaussianReal_unit_measureReal_le {d ε δ : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hdc : d ≤ ε / Real.sqrt (2 * Real.log (1.25 / δ)))
    {E : Set ℝ} (hE : MeasurableSet E) :
    (gaussianReal d 1).real E ≤ Real.exp ε * (gaussianReal 0 1).real E + δ := by
  set c : ℝ := Real.sqrt (2 * Real.log (1.25 / δ))
  obtain ⟨hc_pos, _, _, _⟩ := sqrt_two_log_calibration_bounds hδ hδ1
  change 0 < c at hc_pos
  change d ≤ ε / c at hdc
  set t : ℝ := ε / d + d / 2
  set E₁ : Set ℝ := E ∩ Set.Iic t
  set E₂ : Set ℝ := E ∩ Set.Ioi t
  have hE₁ : MeasurableSet E₁ := hE.inter measurableSet_Iic
  have hE₂ : MeasurableSet E₂ := hE.inter measurableSet_Ioi
  have hdisj : Disjoint E₁ E₂ :=
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ not_lt_of_ge hx₁.2 hx₂.2
  have hunion : E₁ ∪ E₂ = E := by
    ext x
    simp only [E₁, E₂, Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi]
    rcases le_or_gt x t with hx | hx <;> tauto
  have hpt : ∀ x ∈ E₁, gaussianPDFReal d 1 x ≤ Real.exp ε * gaussianPDFReal 0 1 x := by
    intro x hx
    have hxt : x ≤ ε / d + d / 2 := hx.2
    have hdx : d * x ≤ ε + d ^ 2 / 2 := by
      have hmul : d * x ≤ d * (ε / d + d / 2) := mul_le_mul_of_nonneg_left hxt hd.le
      have hid : d * (ε / d + d / 2) = ε + d ^ 2 / 2 := by
        field_simp
      linarith
    have hexp : -(x - d) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) ≤
        ε + -(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) := by
      simp only [NNReal.coe_one, mul_one, sub_zero]
      linarith
    rw [gaussianPDFReal_def, gaussianPDFReal_def]
    calc
      (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ *
          Real.exp (-(x - d) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))
          ≤ (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ *
              Real.exp (ε + -(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
      _ = Real.exp ε * ((Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ *
            Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))) := by
            rw [Real.exp_add]
            ring
  have hmeas₁ : gaussianReal d 1 E₁ ≤ ENNReal.ofReal (Real.exp ε) * gaussianReal 0 1 E := by
    have hle_E₁ : gaussianReal d 1 E₁ ≤ ENNReal.ofReal (Real.exp ε) * gaussianReal 0 1 E₁ := by
      rw [gaussianReal_of_var_ne_zero d one_ne_zero, gaussianReal_of_var_ne_zero 0 one_ne_zero,
        withDensity_apply _ hE₁, withDensity_apply _ hE₁,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono_ae ((measurable_gaussianPDF 0 1).const_mul _).aemeasurable ?_
      filter_upwards with x hx
      rw [gaussianPDF_def, gaussianPDF_def, ← ENNReal.ofReal_mul (Real.exp_nonneg ε)]
      exact ENNReal.ofReal_le_ofReal (hpt x hx)
    exact hle_E₁.trans
      (mul_le_mul_of_nonneg_left (measure_mono Set.inter_subset_left) (by positivity))
  have hreal₁ : (gaussianReal d 1).real E₁ ≤ Real.exp ε * (gaussianReal 0 1).real E := by
    have hfin : ENNReal.ofReal (Real.exp ε) * gaussianReal 0 1 E ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ E)
    have hto := ENNReal.toReal_mono hfin hmeas₁
    simpa [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg ε)]
      using hto
  have hreal₂ : (gaussianReal d 1).real E₂ ≤ δ := by
    have hle_tail : (gaussianReal d 1).real E₂ ≤ (gaussianReal d 1).real (Set.Ioi t) :=
      measureReal_mono Set.inter_subset_right
    have htail_eq : (gaussianReal d 1).real (Set.Ioi t) = gaussianQ (t - d) := by
      rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf d one_ne_zero t,
        show (d - t) / Real.sqrt ((1 : ℝ≥0) : ℝ) = -(t - d) by simp [neg_sub],
        ← gaussianQ_eq_cdf_neg]
    have harg_le : c - ε / (2 * c) ≤ t - d := by
      have hmul : d * c ≤ ε := (le_div_iff₀ hc_pos).mp hdc
      have hc_le : c ≤ ε / d := (le_div_iff₀ hd).mpr (by rwa [mul_comm])
      have hdc_le : d / 2 ≤ ε / (2 * c) := by
        rw [div_le_div_iff₀ two_pos (by positivity)]
        linarith
      dsimp only [t]
      linarith
    exact hle_tail.trans (htail_eq ▸ (antitone_gaussianQ harg_le).trans
      (gaussianQ_calibrated_le hε hε1 hδ hδ1))
  calc
    (gaussianReal d 1).real E
        = (gaussianReal d 1).real (E₁ ∪ E₂) := by rw [hunion]
    _ = (gaussianReal d 1).real E₁ + (gaussianReal d 1).real E₂ :=
        measureReal_union hdisj hE₂
    _ ≤ Real.exp ε * (gaussianReal 0 1).real E + δ := add_le_add hreal₁ hreal₂

private lemma isApproxIndistinguishable_gaussianReal_unit {d ε δ : ℝ} (hd : 0 < d)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hdc : d ≤ ε / Real.sqrt (2 * Real.log (1.25 / δ))) :
    IsApproxIndistinguishable ε δ (gaussianReal d 1) (gaussianReal 0 1) := by
  let T : ℝ → ℝ := fun x ↦ d + (-1) * x
  have hTm : Measurable T := by fun_prop
  have hmapP : (gaussianReal d 1).map T = gaussianReal 0 1 := by
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    congr 1
    · ring
    · ext; simp
  have hmapQ : (gaussianReal 0 1).map T = gaussianReal d 1 := by
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    congr 1
    · ring
    · ext; simp
  rw [isApproxIndistinguishable_iff_forall]
  intro E hE
  refine (approxIndistinguishableReal_iff _ _ _ _).mpr
    ⟨gaussianReal_unit_measureReal_le hd hε hε1 hδ hδ1 hdc hE, ?_⟩
  have hE' : MeasurableSet (T ⁻¹' E) := hTm hE
  have hstep := gaussianReal_unit_measureReal_le hd hε hε1 hδ hδ1 hdc hE'
  rwa [← map_measureReal_apply hTm hE, ← map_measureReal_apply hTm hE, hmapP, hmapQ] at hstep

/-- **Scalar Gaussian mechanism indistinguishability**: for $\varepsilon \in (0, 1]$,
$\delta \in (0, 1)$, $|m_1 - m_2| \le \Delta$, and
$\sigma \ge \Delta \sqrt{2 \ln(1.25 / \delta)} / \varepsilon$, the scalar Gaussian laws
$\mathcal{N}(m_1, \sigma^2)$ and $\mathcal{N}(m_2, \sigma^2)$ are
$(\varepsilon, \delta)$-indistinguishable. -/
theorem isApproxIndistinguishable_gaussianReal_calibrated (m₁ m₂ Δ ε δ σ : ℝ)
    (hm : |m₁ - m₂| ≤ Δ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hσ : Δ * Real.sqrt (2 * Real.log (1.25 / δ)) / ε ≤ σ) :
    IsApproxIndistinguishable ε δ
      (gaussianReal m₁ ⟨σ ^ 2, sq_nonneg σ⟩)
      (gaussianReal m₂ ⟨σ ^ 2, sq_nonneg σ⟩) := by
  rcases eq_or_ne m₁ m₂ with rfl | hne
  · have _ := ProbabilityTheory.instIsProbabilityMeasureGaussianReal m₁ ⟨σ ^ 2, sq_nonneg σ⟩
    exact (isApproxIndistinguishable_iff _ _ _ _).mpr
      ⟨measure_ne_top _ Set.univ, measure_ne_top _ Set.univ,
        fun _ _ ↦ approxIndistinguishableReal_refl hε.le hδ.le measureReal_nonneg⟩
  set c : ℝ := Real.sqrt (2 * Real.log (1.25 / δ))
  obtain ⟨hc_pos, _, _, _⟩ := sqrt_two_log_calibration_bounds hδ hδ1
  change 0 < c at hc_pos
  have habs_pos : 0 < |m₁ - m₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hΔ_pos : 0 < Δ := habs_pos.trans_le hm
  have hσ_pos : 0 < σ := (div_pos (mul_pos hΔ_pos hc_pos) hε).trans_le hσ
  have hwlog : ∀ a b : ℝ, b < a → a - b ≤ Δ →
      IsApproxIndistinguishable ε δ
        (gaussianReal a ⟨σ ^ 2, sq_nonneg σ⟩)
        (gaussianReal b ⟨σ ^ 2, sq_nonneg σ⟩) := by
    intro a b hba hab
    set d : ℝ := (a - b) / σ
    have hd_pos : 0 < d := div_pos (sub_pos.mpr hba) hσ_pos
    have hdc : d ≤ ε / c := by
      have h1 : Δ * c ≤ σ * ε := (div_le_iff₀ hε).mp hσ
      have h2 : (a - b) * c ≤ σ * ε :=
        (mul_le_mul_of_nonneg_right hab hc_pos.le).trans h1
      dsimp only [d]
      rw [div_le_div_iff₀ hσ_pos hc_pos]
      linarith
    have hunit := isApproxIndistinguishable_gaussianReal_unit hd_pos hε hε1 hδ hδ1 hdc
    let g : ℝ → ℝ := fun y ↦ b + σ * y
    have hgm : Measurable g := by fun_prop
    have hmap1 : (gaussianReal d 1).map g = gaussianReal a ⟨σ ^ 2, sq_nonneg σ⟩ := by
      rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
      congr 1
      · dsimp only [d]
        field_simp
        ring
      · ext
        simp
        rfl
    have hmap2 : (gaussianReal 0 1).map g = gaussianReal b ⟨σ ^ 2, sq_nonneg σ⟩ := by
      rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
      congr 1
      · ring
      · ext
        simp
        rfl
    simpa only [hmap1, hmap2] using hunit.map hgm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [isApproxIndistinguishable_comm]
    exact hwlog m₂ m₁ hlt (by rwa [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hm)
  · exact hwlog m₁ m₂ hgt (by rwa [abs_of_pos (sub_pos.mpr hgt)] at hm)

/-- **Isotropic multivariate Gaussian mechanism indistinguishability**: for finite `ι`,
$\varepsilon \in (0, 1]$, $\delta \in (0, 1)$, $\|m_1 - m_2\| \le \Delta$, and
$\sigma \ge \Delta \sqrt{2 \ln(1.25 / \delta)} / \varepsilon$, the isotropic multivariate
Gaussian laws $\mathcal{N}(m_1, \sigma^2 I)$ and $\mathcal{N}(m_2, \sigma^2 I)$ on
`EuclideanSpace ℝ ι` are $(\varepsilon, \delta)$-indistinguishable. -/
theorem isApproxIndistinguishable_isotropicMultivariateGaussian {ι : Type*} [Fintype ι]
    [DecidableEq ι] (m₁ m₂ : EuclideanSpace ℝ ι) (Δ ε δ σ : ℝ)
    (hm : ‖m₁ - m₂‖ ≤ Δ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hσ : Δ * Real.sqrt (2 * Real.log (1.25 / δ)) / ε ≤ σ) :
    IsApproxIndistinguishable ε δ
      (multivariateGaussian m₁ ((σ ^ 2) • (1 : Matrix ι ι ℝ)))
      (multivariateGaussian m₂ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) := by
  classical
  rcases eq_or_ne m₁ m₂ with rfl | hne
  · exact isApproxIndistinguishable_refl _ hε.le hδ.le
  set c : ℝ := Real.sqrt (2 * Real.log (1.25 / δ))
  obtain ⟨hc_pos, _, _, _⟩ := sqrt_two_log_calibration_bounds hδ hδ1
  change 0 < c at hc_pos
  set r : ℝ := ‖m₁ - m₂‖
  have hr_pos : 0 < r := norm_sub_pos_iff.mpr hne
  have hΔ_pos : 0 < Δ := hr_pos.trans_le hm
  have hσ_pos : 0 < σ := (div_pos (mul_pos hΔ_pos hc_pos) hε).trans_le hσ
  set v : EuclideanSpace ℝ ι := r⁻¹ • (m₁ - m₂)
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
  have hv_orth : Orthonormal ℝ ((↑) : ({v} : Set (EuclideanSpace ℝ ι)) → EuclideanSpace ℝ ι) := by
    rw [orthonormal_iff_ite]
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    obtain rfl := Set.mem_singleton_iff.mp hx
    obtain rfl := Set.mem_singleton_iff.mp hy
    simp [hv_norm]
  obtain ⟨u, b, hvu, hb⟩ := hv_orth.exists_orthonormalBasis_extension
  let i₀ : u := ⟨v, hvu (Set.mem_singleton v)⟩
  have hbi₀ : b i₀ = v := congrFun hb i₀
  let κ : Type _ := {j : u // j ≠ i₀}
  let e : Option κ ≃ u :=
    { toFun := Option.elim' i₀ Subtype.val
      invFun := fun j ↦ if h : j = i₀ then none else some ⟨j, h⟩
      left_inv := fun k ↦ by
        rcases k with _ | ⟨j, hj⟩
        · simp
        · simp [hj]
      right_inv := fun j ↦ by
        by_cases hj : j = i₀ <;> simp [hj] }
  let b' : OrthonormalBasis (Option κ) ℝ (EuclideanSpace ℝ ι) := b.reindex e.symm
  have hb'_none : b' none = v := by
    simp [b', e, hbi₀]
  let U : Matrix ι (Option κ) ℝ := fun j k ↦ b' k j
  have hU_apply : ∀ y : EuclideanSpace ℝ (Option κ),
      U.toEuclideanLin y = b'.repr.symm y := by
    intro y
    ext j
    rw [Matrix.ofLp_toLpLin, ← b'.sum_repr_symm y]
    simp [U, Matrix.mulVec, dotProduct, mul_comm]
  have hUT_apply : ∀ x : EuclideanSpace ℝ ι,
      U.transpose.toEuclideanLin x = b'.repr x := by
    intro x
    ext k
    rw [Matrix.ofLp_toLpLin, b'.repr_apply_apply, PiLp.inner_apply]
    dsimp only [U, Matrix.transpose]
    simp [Matrix.mulVec, dotProduct, mul_comm]
  have hUUT : U * U.transpose = 1 := by
    apply Matrix.toEuclideanLin.injective
    ext x j
    have hcomp : (U * U.transpose).toEuclideanLin x =
        U.toEuclideanLin (U.transpose.toEuclideanLin x) := by
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul]
    rw [hcomp, hUT_apply, hU_apply]
    simp
  let u₁ : EuclideanSpace ℝ (Option κ) :=
    WithLp.toLp 2 (Option.elim' (r / σ) (fun _ : κ ↦ (0 : ℝ)))
  let u₂ : EuclideanSpace ℝ (Option κ) := 0
  have hu₁_mean : (σ • U).toEuclideanLin u₁ + m₂ = m₁ := by
    have hb'_repr : b'.repr (m₁ - m₂) = σ • u₁ := by
      ext k
      rcases k with _ | j
      · simp only [PiLp.smul_apply, smul_eq_mul, u₁, Option.elim'_none,
          OrthonormalBasis.repr_apply_apply, hb'_none]
        have hvm : ⟪v, m₁ - m₂⟫ = r := by
          dsimp only [v]
          rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
          change r⁻¹ * r ^ 2 = r
          field_simp [hr_pos.ne']
        rw [hvm]
        field_simp [hσ_pos.ne']
      · have hne_j : e (some j) ≠ i₀ := j.property
        have horth : ⟪b (e (some j)), b i₀⟫ = 0 := b.orthonormal.2 hne_j
        have hvm_zero : ⟪b' (some j), m₁ - m₂⟫ = 0 := by
          have hm_eq : m₁ - m₂ = r • v := by
            dsimp only [v]
            rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
          rw [hm_eq, real_inner_smul_right]
          have hb_eq : b' (some j) = b (e (some j)) := by simp [b']
          rw [hb_eq, ← hbi₀, horth, mul_zero]
        rw [OrthonormalBasis.repr_apply_apply, hvm_zero]
        simp [u₁]
    have hU_u₁ : U.toEuclideanLin (σ • u₁) = m₁ - m₂ := by
      rw [hU_apply, ← hb'_repr]
      simp
    calc
      (σ • U).toEuclideanLin u₁ + m₂
          = U.toEuclideanLin (σ • u₁) + m₂ := by
              rw [map_smul, LinearMap.smul_apply, ← map_smul]
      _ = (m₁ - m₂) + m₂ := by rw [hU_u₁]
      _ = m₁ := sub_add_cancel m₁ m₂
  have hcov : (σ • U) * (1 : Matrix (Option κ) (Option κ) ℝ) * (σ • U).transpose =
      (σ ^ 2) • (1 : Matrix ι ι ℝ) := by
    rw [Matrix.mul_one, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← sq, hUUT]
  have hlaw₁ :
      (multivariateGaussian u₁ (1 : Matrix (Option κ) (Option κ) ℝ)).map
          (fun z ↦ (σ • U).toEuclideanLin z + m₂) =
        multivariateGaussian m₁ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) := by
    rw [TauCeti.Probability.map_affine_multivariateGaussian u₁ Matrix.PosSemidef.one
      (σ • U) m₂, hu₁_mean, hcov]
  have hlaw₂ :
      (multivariateGaussian u₂ (1 : Matrix (Option κ) (Option κ) ℝ)).map
          (fun z ↦ (σ • U).toEuclideanLin z + m₂) =
        multivariateGaussian m₂ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) := by
    rw [TauCeti.Probability.map_affine_multivariateGaussian u₂ Matrix.PosSemidef.one
      (σ • U) m₂, hcov]
    simp [u₂]
  let ν : Measure (κ → ℝ) := Measure.pi fun _ : κ ↦ gaussianReal 0 1
  let e_opt := (MeasurableEquiv.piOptionEquivProd (fun _ : Option κ ↦ ℝ)).symm
  have hpi_factor : ∀ (m₀ : ℝ) (u : Option κ → ℝ),
      u none = m₀ → (∀ j : κ, u (some j) = 0) →
      ((gaussianReal m₀ 1).prod ν).map (e_opt ∘ Prod.swap) =
        Measure.pi fun k : Option κ ↦ gaussianReal (u k) 1 := by
    intro m₀ u hnone hsome
    let μ' : Option κ → Measure ℝ := fun k ↦ gaussianReal (u k) 1
    have hpi_eq : (Measure.pi fun j : κ ↦ μ' (some j)) = ν := by
      congr 1
      ext j
      simp [μ', hsome j]
    have hswap : ((gaussianReal m₀ 1).prod ν).map Prod.swap = ν.prod (gaussianReal m₀ 1) :=
      Measure.prod_swap
    rw [← Measure.map_map e_opt.measurable measurable_swap, hswap]
    have hmap_opt := Measure.pi_map_piOptionEquivProd μ'
    have hnone_eq : μ' none = gaussianReal m₀ 1 := by simp [μ', hnone]
    rw [hpi_eq, hnone_eq] at hmap_opt
    exact hmap_opt
  have hpi₁ :
      ((gaussianReal (r / σ) 1).prod ν).map (e_opt ∘ Prod.swap) =
        Measure.pi fun k : Option κ ↦ gaussianReal (u₁ k) 1 :=
    hpi_factor (r / σ) u₁ rfl (fun _ ↦ rfl)
  have hpi₂ :
      ((gaussianReal 0 1).prod ν).map (e_opt ∘ Prod.swap) =
        Measure.pi fun k : Option κ ↦ gaussianReal (u₂ k) 1 :=
    hpi_factor 0 u₂ rfl (fun _ ↦ rfl)
  have hgauss_1d : IsApproxIndistinguishable ε δ (gaussianReal (r / σ) 1) (gaussianReal 0 1) := by
    have hr_le : |r / σ - 0| ≤ Δ / σ := by
      rw [sub_zero, abs_of_pos (div_pos hr_pos hσ_pos)]
      exact div_le_div_of_nonneg_right hm hσ_pos.le
    have h1_le : (Δ / σ) * c / ε ≤ 1 := by
      have h1 : Δ * c ≤ σ * ε := (div_le_iff₀ hε).mp hσ
      rw [div_le_one hε, div_mul_eq_mul_div, div_le_iff₀ hσ_pos]
      linarith
    have h1_nn : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by
      ext
      norm_num
    have hgauss := isApproxIndistinguishable_gaussianReal_calibrated (r / σ) 0 (Δ / σ) ε δ 1
      hr_le hε hε1 hδ hδ1 h1_le
    rwa [h1_nn] at hgauss
  have hprod : IsApproxIndistinguishable ε δ
      ((gaussianReal (r / σ) 1).prod ν) ((gaussianReal 0 1).prod ν) :=
    hgauss_1d.prod_right_prob ν
  have hpi_ind : IsApproxIndistinguishable ε δ
      (Measure.pi fun k : Option κ ↦ gaussianReal (u₁ k) 1)
      (Measure.pi fun k : Option κ ↦ gaussianReal (u₂ k) 1) := by
    rw [← hpi₁, ← hpi₂]
    exact hprod.map (e_opt.measurable.comp measurable_swap)
  have hmv_u : IsApproxIndistinguishable ε δ
      (multivariateGaussian u₁ (1 : Matrix (Option κ) (Option κ) ℝ))
      (multivariateGaussian u₂ (1 : Matrix (Option κ) (Option κ) ℝ)) := by
    rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi u₁,
      TauCeti.Probability.multivariateGaussian_one_eq_map_pi u₂]
    exact hpi_ind.map (WithLp.measurable_toLp 2 (Option κ → ℝ))
  have haff_meas : Measurable (fun z : EuclideanSpace ℝ (Option κ) ↦
      (σ • U).toEuclideanLin z + m₂) := by
    fun_prop
  rw [← hlaw₁, ← hlaw₂]
  exact hmv_u.map haff_meas

end GaussianIndistinguishability

/-! ### Differential privacy of scalar and vector Gaussian mechanisms and sharpness witnesses -/

section GaussianMechanismsAndWitnesses

/-- **Scalar Gaussian mechanism**: if $q : (\mathrm{Fin}\,n \to Z) \to \mathbb{R}$ has global
sensitivity at most $\Delta$, $\varepsilon \in (0, 1]$, $\delta \in (0, 1)$, and
$\sigma \ge \Delta \sqrt{2 \ln(1.25 / \delta)} / \varepsilon$, then
$x \mapsto \mathcal{N}(q(x), \sigma^2)$ is $(\varepsilon, \delta)$-differentially private. -/
theorem isDifferentiallyPrivate_gaussianScalar_calibrated {Z : Type*} {n : ℕ}
    {q : (Fin n → Z) → ℝ} {Δ ε δ σ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hσ : Δ * Real.sqrt (2 * Real.log (1.25 / δ)) / ε ≤ σ)
    (hq : ∀ x x' : Fin n → Z, AdjacentDatasets x x' → |q x - q x'| ≤ Δ) :
    IsDifferentiallyPrivate
      (fun x ↦ gaussianReal (q x) ⟨σ ^ 2, sq_nonneg σ⟩) ε δ := by
  rw [isDifferentiallyPrivate_iff]
  intro x x' hAdj
  exact isApproxIndistinguishable_gaussianReal_calibrated (q x) (q x') Δ ε δ σ
    (hq x x' hAdj) hε hε1 hδ hδ1 hσ

/-- **Euclidean vector Gaussian mechanism**: if
$q : (\mathrm{Fin}\,n \to Z) \to \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$ has
$\ell_2$-sensitivity at most $\Delta$, $\varepsilon \in (0, 1]$, $\delta \in (0, 1)$, and
$\sigma \ge \Delta \sqrt{2 \ln(1.25 / \delta)} / \varepsilon$, then
$x \mapsto \mathcal{N}(q(x), \sigma^2 I)$ is $(\varepsilon, \delta)$-differentially private. -/
theorem isDifferentiallyPrivate_gaussianVector {Z ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} {q : (Fin n → Z) → EuclideanSpace ℝ ι} {Δ ε δ σ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hσ : Δ * Real.sqrt (2 * Real.log (1.25 / δ)) / ε ≤ σ)
    (hq : ∀ x x' : Fin n → Z, AdjacentDatasets x x' → ‖q x - q x'‖ ≤ Δ) :
    IsDifferentiallyPrivate
      (fun x ↦ multivariateGaussian (q x) ((σ ^ 2) • (1 : Matrix ι ι ℝ))) ε δ := by
  rw [isDifferentiallyPrivate_iff]
  intro x x' hAdj
  exact isApproxIndistinguishable_isotropicMultivariateGaussian (q x) (q x') Δ ε δ σ
    (hq x x' hAdj) hε hε1 hδ hδ1 hσ

/-- Positive witness: on `Fin 2 → Bool`, the first-coordinate indicator query perturbed by
calibrated Gaussian noise is $(\varepsilon, \delta)$-differentially private for
$\varepsilon \in (0, 1]$ and $\delta \in (0, 1)$. -/
theorem isDifferentiallyPrivate_bool_gaussianScalar_calibrated {ε δ : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1) :
    let σ : ℝ := Real.sqrt (2 * Real.log (1.25 / δ)) / ε
    IsDifferentiallyPrivate
      (fun x : Fin 2 → Bool ↦
        gaussianReal (if x 0 then (1 : ℝ) else 0) ⟨σ ^ 2, sq_nonneg σ⟩) ε δ := by
  intro σ
  refine isDifferentiallyPrivate_gaussianScalar_calibrated (Δ := 1) hε hε1 hδ hδ1 (by simp [σ])
    fun x x' _ ↦ ?_
  cases x 0 <;> cases x' 0 <;> norm_num

/-- Positive vector witness: on `Fin 2 → Bool`, the indicator embedding into
`EuclideanSpace ℝ (Fin 2)` has $\ell_2$-sensitivity $1$, so adding isotropic Gaussian noise of
standard deviation $\sqrt{2 \ln(1.25 / \delta)} / \varepsilon$ is
$(\varepsilon, \delta)$-differentially private. -/
theorem isDifferentiallyPrivate_bool_gaussianVector {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    let σ : ℝ := Real.sqrt (2 * Real.log (1.25 / δ)) / ε
    IsDifferentiallyPrivate
      (fun x : Fin 2 → Bool ↦
        multivariateGaussian
          (WithLp.toLp 2 (fun j : Fin 2 ↦ if x j then (1 : ℝ) else 0))
          ((σ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) ε δ := by
  intro σ
  refine isDifferentiallyPrivate_gaussianVector (Δ := 1) hε hε1 hδ hδ1 (by simp [σ])
    fun x x' hAdj ↦ ?_
  rw [adjacentDatasets_iff] at hAdj
  rcases hAdj with ⟨i₀, hEq⟩
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_one, Finset.sum_eq_single i₀]
  · simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    cases x i₀ <;> cases x' i₀ <;> norm_num
  · intro j _ hj
    simp [hEq j hj]
  · simp

/-- Sharpness witness for $\varepsilon \le 1$: at $\varepsilon = 5$, $\delta = 1 / 2$, and
$\sigma = \sqrt{2 \ln(1.25 / \delta)} / \varepsilon$, the scalar Gaussian laws
$\mathcal{N}(1, \sigma^2)$ and $\mathcal{N}(0, \sigma^2)$ fail $(5, 1 / 2)$-indistinguishability
on the Neyman–Pearson test set $[\varepsilon \sigma^2 + 1 / 2, \infty)$. -/
theorem not_isApproxIndistinguishable_gaussianReal_of_large_eps :
    let σ : ℝ := Real.sqrt (2 * Real.log (1.25 / (1 / 2))) / 5
    ¬ IsApproxIndistinguishable 5 (1 / 2)
      (gaussianReal 1 ⟨σ ^ 2, sq_nonneg σ⟩)
      (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) := by
  intro σ hInd
  set c : ℝ := Real.sqrt (2 * Real.log (1.25 / (1 / 2)))
  have h52_pos : (0 : ℝ) < 5 / 2 := by norm_num
  have hdiv_eq : (1.25 / (1 / 2) : ℝ) = 5 / 2 := by norm_num
  have hc_pos : 0 < c := by
    dsimp only [c]
    rw [hdiv_eq]
    exact Real.sqrt_pos.mpr (mul_pos two_pos (Real.log_pos (by norm_num)))
  have hc_sq : c ^ 2 = 2 * Real.log (5 / 2) := by
    dsimp only [c]
    rw [hdiv_eq]
    exact Real.sq_sqrt (mul_nonneg zero_le_two (Real.log_nonneg (by norm_num)))
  have hσ_eq : σ = c / 5 := rfl
  have hσ_pos : 0 < σ := div_pos hc_pos (by norm_num)
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_ne : v ≠ 0 := by
    intro h
    have h0 : σ ^ 2 = 0 := congrArg NNReal.toReal h
    exact hσ_pos.ne' (sq_eq_zero_iff.mp h0)
  have hv_sqrt : Real.sqrt (v : ℝ) = σ := Real.sqrt_sq hσ_pos.le
  set t : ℝ := 5 * σ ^ 2 + 1 / 2
  have hIci_eq : ∀ m : ℝ,
      (gaussianReal m v).real (Set.Ici t) = (gaussianReal m v).real (Set.Ioi t) := by
    intro m
    have hnull : gaussianReal m v {t} = 0 := by
      rw [gaussianReal_of_var_ne_zero m hv_ne, withDensity_apply _ (measurableSet_singleton t)]
      exact setLIntegral_measure_zero {t} (gaussianPDF m v) Real.volume_singleton
    have hsplit : Set.Ici t = Set.Ioi t ∪ {t} := by
      ext x
      simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff]
      exact le_iff_lt_or_eq.trans (or_congr_right eq_comm)
    have hmeas_eq : gaussianReal m v (Set.Ici t) = gaussianReal m v (Set.Ioi t) := by
      rw [hsplit, measure_union (Set.disjoint_singleton_right.mpr (by simp))
        (measurableSet_singleton t), hnull, add_zero]
    simp only [measureReal_def, hmeas_eq]
  have hlog_ub : Real.log (5 / 2) ≤ 25 / 27 := by
    have he1 : (27 : ℝ) / 10 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have harg_pos : 0 < (5 : ℝ) / (2 * Real.exp 1) := by positivity
    have hle := Real.log_le_sub_one_of_pos harg_pos
    rw [Real.log_div (by norm_num) (by positivity),
      Real.log_mul two_ne_zero (Real.exp_pos 1).ne', Real.log_exp] at hle
    have hdiv_le : (5 : ℝ) / (2 * Real.exp 1) ≤ 25 / 27 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    rw [Real.log_div (by norm_num) (by norm_num)]
    linarith
  have hc_sq_ub : c ^ 2 ≤ 50 / 27 := by linarith
  have hc_ub : c < 11 / 8 := by
    have hsq : c ^ 2 < (11 / 8 : ℝ) ^ 2 := by linarith
    nlinarith [sq_nonneg (11 / 8 - c)]
  have hP_lb : 115 / 176 < (gaussianReal 1 v).real (Set.Ici t) := by
    set z : ℝ := (1 - t) / σ
    rw [hIci_eq 1, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 1 hv_ne t,
      show (1 - t) / Real.sqrt (v : ℝ) = -(-z) by dsimp only [z]; rw [hv_sqrt]; ring,
      ← gaussianQ_eq_cdf_neg]
    have hz_eq : z = 5 / (2 * c) - c := by
      dsimp only [z, t]
      rw [hσ_eq]
      field_simp
      ring
    have hz_gt : 39 / 88 < z := by
      rw [hz_eq]
      have hinv : 20 / 11 < 5 / (2 * c) := by
        rw [lt_div_iff₀ (by positivity)]
        linarith
      linarith
    have hq_eq : gaussianQ (-z) =
        1 / 2 + (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..z, Real.exp (-u ^ 2 / 2) := by
      rw [gaussianQ_neg, gaussianQ_eq_half_sub_intervalIntegral z]
      ring
    have hcont : Continuous fun u : ℝ ↦ Real.exp (-u ^ 2 / 2) := by fun_prop
    have hint1 : (351 : ℝ) / 880 ≤ ∫ u in (0 : ℝ)..(39 / 88 : ℝ), Real.exp (-u ^ 2 / 2) := by
      have hmono := intervalIntegral.integral_mono_on (μ := volume)
        (by norm_num : (0 : ℝ) ≤ 39 / 88)
        ((continuous_const : Continuous fun _ : ℝ ↦ (9 / 10 : ℝ)).intervalIntegrable 0 (39 / 88))
        (hcont.intervalIntegrable 0 (39 / 88))
        fun u hu ↦ by
          have hu_sq : u ^ 2 ≤ (39 / 88 : ℝ) ^ 2 := by nlinarith [hu.1, hu.2]
          linarith [Real.add_one_le_exp (-u ^ 2 / 2)]
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
      linarith
    have hint2 : ∫ u in (0 : ℝ)..(39 / 88 : ℝ), Real.exp (-u ^ 2 / 2) ≤
        ∫ u in (0 : ℝ)..z, Real.exp (-u ^ 2 / 2) := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcont.intervalIntegrable 0 (39 / 88))
        (hcont.intervalIntegrable (39 / 88) z)
      have hnn : 0 ≤ ∫ u in (39 / 88 : ℝ)..z, Real.exp (-u ^ 2 / 2) :=
        intervalIntegral.integral_nonneg hz_gt.le fun u _ ↦ (Real.exp_pos _).le
      linarith
    have hsp_lb : (5 : ℝ) / 13 < (Real.sqrt (2 * Real.pi))⁻¹ := by
      have hsp_ub : Real.sqrt (2 * Real.pi) < 13 / 5 := by
        rw [Real.sqrt_lt' (by norm_num)]
        linarith [Real.pi_lt_d2]
      have hsp_pos : 0 < Real.sqrt (2 * Real.pi) := by positivity
      have hmul : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * Real.pi) = 1 :=
        inv_mul_cancel₀ hsp_pos.ne'
      nlinarith
    have hint_ge : (351 : ℝ) / 880 ≤ ∫ u in (0 : ℝ)..z, Real.exp (-u ^ 2 / 2) :=
      hint1.trans hint2
    rw [hq_eq]
    nlinarith
  have hQ_ub : Real.exp 5 * (gaussianReal 0 v).real (Set.Ici t) < 16679 / 110592 := by
    set x : ℝ := t / σ
    rw [hIci_eq 0, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 hv_ne t,
      show (0 - t) / Real.sqrt (v : ℝ) = -x by dsimp only [x]; rw [hv_sqrt]; ring,
      ← gaussianQ_eq_cdf_neg]
    have hx_eq : x = c + 5 / (2 * c) := by
      dsimp only [x, t]
      rw [hσ_eq]
      field_simp
    have hx_pos : 0 < x := by rw [hx_eq]; positivity
    have hmit := gaussianQ_le_mitrinovic hx_pos.le
    have hx_gt : 3 < x := by
      have hsq : 9 < x ^ 2 := by
        rw [hx_eq]
        have hid : (c + 5 / (2 * c)) ^ 2 = (c - 5 / (2 * c)) ^ 2 + 10 := by
          rw [add_sq, sub_sq, div_pow, mul_pow]
          field_simp
          ring
        linarith [sq_nonneg (c - 5 / (2 * c))]
      nlinarith
    have hden_gt : 6 < x + Real.sqrt (x ^ 2 + 8 / Real.pi) := by
      have hrad : 3 < Real.sqrt (x ^ 2 + 8 / Real.pi) := by
        rw [Real.lt_sqrt (by norm_num)]
        have hpi : 0 < 8 / Real.pi := by positivity
        nlinarith
      linarith
    have hsp_inv : (Real.sqrt (2 * Real.pi))⁻¹ < 1 / 2 := by
      have hsp_gt : 2 < Real.sqrt (2 * Real.pi) := by
        rw [Real.lt_sqrt zero_le_two]
        linarith [Real.pi_gt_three]
      have hsp_pos : 0 < Real.sqrt (2 * Real.pi) := by positivity
      have hmul : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * Real.pi) = 1 :=
        inv_mul_cancel₀ hsp_pos.ne'
      nlinarith
    have hmit_lt : 2 * gaussianPDFReal 0 1 x / (x + Real.sqrt (x ^ 2 + 8 / Real.pi)) <
        (1 / 6) * Real.exp (-x ^ 2 / 2) := by
      have hpdf_lt : 2 * gaussianPDFReal 0 1 x < Real.exp (-x ^ 2 / 2) := by
        rw [TauCeti.Probability.gaussianPDFReal_zero_one,
          show -(x ^ 2 / 2) = -x ^ 2 / 2 by ring]
        have hexp_pos : 0 < Real.exp (-x ^ 2 / 2) := Real.exp_pos _
        nlinarith
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.exp_pos (-x ^ 2 / 2)]
    have hexp_c : Real.exp (-c ^ 2 / 2) = 2 / 5 := by
      rw [show -c ^ 2 / 2 = -Real.log (5 / 2) by linarith, Real.exp_neg,
        Real.exp_log h52_pos, inv_div]
    have hexp_bound : Real.exp (5 - x ^ 2 / 2) ≤ 16679 / 18432 := by
      have hexp_id : 5 - x ^ 2 / 2 = (-c ^ 2 / 2) + (5 / 2 - 25 / (8 * c ^ 2)) := by
        rw [hx_eq]
        field_simp
        ring
      have harg_le : 5 / 2 - 25 / (8 * c ^ 2) ≤ 13 / 16 := by
        have hinv : 27 / 16 ≤ 25 / (8 * c ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        linarith
      have hexp_taylor : Real.exp (13 / 16 : ℝ) ≤ 83395 / 36864 := by
        have hb := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 13 / 16)
          (by norm_num : (13 / 16 : ℝ) ≤ 1) (by norm_num : 0 < (3 : ℕ))
        norm_num [Finset.sum_range_succ, Nat.factorial] at hb
        linarith
      rw [hexp_id, Real.exp_add, hexp_c]
      have hmono : (2 / 5 : ℝ) * Real.exp (5 / 2 - 25 / (8 * c ^ 2)) ≤
          (2 / 5 : ℝ) * (83395 / 36864) :=
        mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr harg_le).trans hexp_taylor) (by norm_num)
      linarith
    have hq_lt : gaussianQ x < (1 / 6) * Real.exp (-x ^ 2 / 2) :=
      hmit.trans_lt hmit_lt
    calc
      Real.exp 5 * gaussianQ x
          < Real.exp 5 * ((1 / 6) * Real.exp (-x ^ 2 / 2)) :=
            mul_lt_mul_of_pos_left hq_lt (Real.exp_pos 5)
      _ = (1 / 6) * Real.exp (5 - x ^ 2 / 2) := by
            rw [show (5 - x ^ 2 / 2 : ℝ) = 5 + -x ^ 2 / 2 by ring, Real.exp_add]
            ring
      _ ≤ (1 / 6) * (16679 / 18432) := by linarith
      _ = 16679 / 110592 := by norm_num
  have hineq := (hInd.approxIndistinguishableReal (measurableSet_Ici (a := t))).1
  linarith

/-- Sharpness witness for positive variance: at $\sigma = 0$, the degenerate Gaussian laws
$\mathcal{N}(1, 0) = \delta_1$ and $\mathcal{N}(0, 0) = \delta_0$ are not
$(1, 1 / 2)$-indistinguishable. -/
theorem not_isApproxIndistinguishable_gaussianReal_zero_var :
    ¬ IsApproxIndistinguishable 1 (1 / 2)
      (gaussianReal 1 0)
      (gaussianReal 0 0) := by
  intro hInd
  have hineq := (hInd.approxIndistinguishableReal (measurableSet_Ici (a := (1 : ℝ)))).1
  rw [gaussianReal_zero_var, gaussianReal_zero_var] at hineq
  have h1 : (Measure.dirac (1 : ℝ)).real (Set.Ici (1 : ℝ)) = 1 := by
    simp [measureReal_def]
  have h0 : (Measure.dirac (0 : ℝ)).real (Set.Ici (1 : ℝ)) = 0 := by
    simp [measureReal_def]
  rw [h1, h0, mul_zero, zero_add] at hineq
  norm_num at hineq

end GaussianMechanismsAndWitnesses

end InformationTheory
