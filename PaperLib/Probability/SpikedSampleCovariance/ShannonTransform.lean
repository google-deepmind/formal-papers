module

public import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPastur

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.Semicircle.InverseMoment

/-!
# Shannon Transform of the Marchenko–Pastur Distribution

For `γ ≥ 0` and `η > 0`, the real *Shannon transform* (logarithmic potential) of the
Marchenko–Pastur law `ProbabilityTheory.marchenkoPasturMeasure γ` is
`V_γ(η) = ∫ x, Real.log (1 + η * x) ∂(marchenkoPasturMeasure γ)`.
By differentiating with respect to `η > 0`, reducing the resolvent moment
`∫ x / (1 + η * x) ∂(marchenkoPasturMeasure γ)` to the inverse moment of the shifted semicircle
law (`TauCeti.Probability.integral_inv_semicircleReal`), and applying the Fundamental Theorem of
Calculus on `(0, η]`, we obtain the closed-form Tulino–Verdú evaluation for `γ = β⁻¹` (`β > 0`):
`V_{β⁻¹}(η) = β * log (1 + η / β - F(η / β, β) / 4) + log (1 + η - F(η / β, β) / 4) -`
`(β / (4 * η)) * F(η / β, β)`,
where `F(x, z) = (√(x * (1 + √z)² + 1) - √(x * (1 - √z)² + 1))²`.

## Main declarations

- `ProbabilityTheory.tulinoVerduAux`: the auxiliary function
  `F(x, z) = (√(x * (1 + √z)² + 1) - √(x * (1 - √z)² + 1))²`.
- `ProbabilityTheory.marchenkoPasturShannonTransform`: the logarithmic potential
  `∫ x, Real.log (1 + η * x) ∂(marchenkoPasturMeasure γ)`.
- `ProbabilityTheory.integrable_log_one_add_mul_marchenkoPasturMeasure`: integrability of
  `x ↦ Real.log (1 + η * x)` for `0 ≤ γ` and `0 ≤ η`.
- `ProbabilityTheory.integral_div_one_add_mul_marchenkoPasturMeasure`: exact Stieltjes-type moment
  `∫ x, x / (1 + η * x) ∂(marchenkoPasturMeasure γ)` for `0 < γ` and `0 < η`.
- `ProbabilityTheory.marchenkoPasturShannonTransform_inv_eq`: closed-form Tulino–Verdú Shannon
  transform for `γ = β⁻¹` (`0 < β`, `0 < η`).

## References

* Anand Jerry George, Rodrigo Veiga, Nicolas Macris, *Analysis of Diffusion Models for Manifold
  Data*, arXiv:2502.04339 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped NNReal

namespace ProbabilityTheory

/-- Auxiliary radical kernel `F(x, z) = (√(x * (1 + √z)² + 1) - √(x * (1 - √z)² + 1))²`
appearing in the Tulino–Verdú Shannon transform of the Marchenko–Pastur distribution. -/
@[expose] def tulinoVerduAux (x z : ℝ) : ℝ :=
  (Real.sqrt (x * (1 + Real.sqrt z) ^ 2 + 1) - Real.sqrt (x * (1 - Real.sqrt z) ^ 2 + 1)) ^ 2

/-- Unfolding lemma for `tulinoVerduAux`. -/
theorem tulinoVerduAux_def (x z : ℝ) :
    tulinoVerduAux x z =
      (Real.sqrt (x * (1 + Real.sqrt z) ^ 2 + 1) -
        Real.sqrt (x * (1 - Real.sqrt z) ^ 2 + 1)) ^ 2 := rfl

/-- The real Shannon transform `∫ x, Real.log (1 + η * x) ∂(marchenkoPasturMeasure γ)` of the
Marchenko–Pastur distribution with aspect ratio `γ`. -/
@[expose] def marchenkoPasturShannonTransform (γ η : ℝ) : ℝ :=
  ∫ x, Real.log (1 + η * x) ∂(marchenkoPasturMeasure γ)

/-- Unfolding lemma for `marchenkoPasturShannonTransform`. -/
theorem marchenkoPasturShannonTransform_def (γ η : ℝ) :
    marchenkoPasturShannonTransform γ η =
      ∫ x, Real.log (1 + η * x) ∂(marchenkoPasturMeasure γ) := rfl

/-- At `η = 0`, the Marchenko–Pastur Shannon transform vanishes identically. -/
@[simp]
theorem marchenkoPasturShannonTransform_zero (γ : ℝ) :
    marchenkoPasturShannonTransform γ 0 = 0 := by
  simp [marchenkoPasturShannonTransform_def]

section IntegrabilityAndDerivative

/-- For `0 ≤ γ` and `0 ≤ η`, `x ↦ Real.log (1 + η * x)` is integrable against
`marchenkoPasturMeasure γ`. -/
theorem integrable_log_one_add_mul_marchenkoPasturMeasure {γ η : ℝ} (hγ : 0 ≤ γ) (hη : 0 ≤ η) :
    Integrable (fun x ↦ Real.log (1 + η * x)) (marchenkoPasturMeasure γ) := by
  have := isProbabilityMeasure_marchenkoPasturMeasure hγ
  have hcont : ContinuousOn (fun x ↦ Real.log (1 + η * x))
      (Icc 0 (marchenkoPasturUpperEdge γ)) := by
    refine ContinuousOn.log (by fun_prop) fun x hx ↦ ?_
    have : 0 ≤ η * x := mul_nonneg hη hx.1
    linarith
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) C ?_
  filter_upwards [ae_mem_Icc_marchenkoPasturMeasure γ] with x hx
  exact hC x hx

/-- For `0 < γ` and `0 < η`, the resolvent-weighted expectation against `marchenkoPasturMeasure γ`
evaluates in closed radical form:
`∫ x, x / (1 + η * x) ∂(marchenkoPasturMeasure γ) =`
`2 / (1 + η * (1 + γ) + √((1 + η * (1 + γ))² - 4 * η² * γ))`. -/
theorem integral_div_one_add_mul_marchenkoPasturMeasure {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) :
    ∫ x, x / (1 + η * x) ∂(marchenkoPasturMeasure γ) =
      2 / (1 + η * (1 + γ) + Real.sqrt ((1 + η * (1 + γ)) ^ 2 - 4 * η ^ 2 * γ)) := by
  let y : ℝ≥0 := ⟨γ, hγ.le⟩
  have hy : 0 < y := hγ
  rw [marchenkoPasturMeasure_eq_marchenkoPastur hγ.le]
  have hsmul := TauCeti.Probability.integral_smul_marchenkoPastur y
    fun x : ℝ ↦ η⁻¹ * (x + η⁻¹)⁻¹
  have hcongr : (fun x : ℝ ↦ x / (1 + η * x)) = fun x : ℝ ↦ x • (η⁻¹ * (x + η⁻¹)⁻¹) := by
    ext x
    simp only [smul_eq_mul]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · by_cases h1 : 1 + η * x = 0
      · have h2 : x + η⁻¹ = 0 := by
          apply mul_left_cancel₀ hη.ne'
          calc
            η * (x + η⁻¹) = 1 + η * x := by
              rw [mul_add, mul_inv_cancel₀ hη.ne', add_comm]
            _ = 0 := h1
            _ = η * 0 := by ring
        simp [h1, h2]
      · have h2 : x + η⁻¹ ≠ 0 := by
          intro h0
          apply h1
          calc
            1 + η * x = η * (x + η⁻¹) := by
              rw [mul_add, mul_inv_cancel₀ hη.ne', add_comm]
            _ = 0 := by rw [h0, mul_zero]
        field_simp [h1, h2]
        ring
  rw [hcongr, hsmul, integral_const_mul]
  have hmap : (TauCeti.Probability.semicircleReal (1 + y) y).map
      (fun x : ℝ ↦ η⁻¹ + 1 * x) =
      TauCeti.Probability.semicircleReal (1 + (y : ℝ) + η⁻¹) y := by
    rw [TauCeti.Probability.map_affine_semicircleReal]
    congr 1
    · ring
    · simp
  have h2 : 2 * Real.sqrt y ≤ 1 + (y : ℝ) + η⁻¹ := by
    have hsq : 0 ≤ (1 - Real.sqrt y) ^ 2 := sq_nonneg _
    have hinv : 0 < η⁻¹ := inv_pos.mpr hη
    have hsqy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hγ.le
    nlinarith
  have hinv_int : ∫ x, (x + η⁻¹)⁻¹ ∂(TauCeti.Probability.semicircleReal (1 + y) y) =
      ∫ x, x⁻¹ ∂(TauCeti.Probability.semicircleReal (1 + (y : ℝ) + η⁻¹) y) := by
    rw [← hmap, integral_map (by fun_prop) measurable_inv.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    ring
  rw [hinv_int, TauCeti.Probability.integral_inv_semicircleReal hy h2]
  have hrad_pos : 0 < (1 + (y : ℝ) + η⁻¹) ^ 2 - 4 * y := by
    have : 0 ≤ (1 - (y : ℝ)) ^ 2 := sq_nonneg _
    have : 0 < η⁻¹ := inv_pos.mpr hη
    have : 0 < 2 * (1 + (y : ℝ)) * η⁻¹ + η⁻¹ ^ 2 := by positivity
    nlinarith
  have hrad_eq : η ^ 2 * ((1 + (y : ℝ) + η⁻¹) ^ 2 - 4 * y) =
      (1 + η * (1 + γ)) ^ 2 - 4 * η ^ 2 * γ := by
    change η ^ 2 * ((1 + γ + η⁻¹) ^ 2 - 4 * γ) = _
    field_simp [hη.ne']
    ring
  have hsqrt_eq : η * Real.sqrt ((1 + (y : ℝ) + η⁻¹) ^ 2 - 4 * y) =
      Real.sqrt ((1 + η * (1 + γ)) ^ 2 - 4 * η ^ 2 * γ) := by
    calc
      η * Real.sqrt ((1 + (y : ℝ) + η⁻¹) ^ 2 - 4 * y)
        = Real.sqrt (η ^ 2) * Real.sqrt ((1 + (y : ℝ) + η⁻¹) ^ 2 - 4 * y) := by
          rw [Real.sqrt_sq hη.le]
      _ = Real.sqrt (η ^ 2 * ((1 + (y : ℝ) + η⁻¹) ^ 2 - 4 * y)) := by
          rw [← Real.sqrt_mul (sq_nonneg η)]
      _ = Real.sqrt ((1 + η * (1 + γ)) ^ 2 - 4 * η ^ 2 * γ) := by
          rw [hrad_eq]
  have hsum_pos :
      0 < 1 + η * (1 + γ) + Real.sqrt ((1 + η * (1 + γ)) ^ 2 - 4 * η ^ 2 * γ) := by
    have : 0 ≤ Real.sqrt ((1 + η * (1 + γ)) ^ 2 - 4 * η ^ 2 * γ) := Real.sqrt_nonneg _
    positivity
  have hdiff_prod :
      (1 + η * (1 + γ) + Real.sqrt ((1 + η * (1 + γ)) ^ 2 - 4 * η ^ 2 * γ)) *
        (1 + η * (1 + γ) - Real.sqrt ((1 + η * (1 + γ)) ^ 2 - 4 * η ^ 2 * γ)) =
      4 * η ^ 2 * γ := by
    have hsq : Real.sqrt ((1 + η * (1 + γ)) ^ 2 - 4 * η ^ 2 * γ) ^ 2 =
        (1 + η * (1 + γ)) ^ 2 - 4 * η ^ 2 * γ := by
      rw [Real.sq_sqrt]
      rw [← hrad_eq]
      exact mul_nonneg (sq_nonneg η) hrad_pos.le
    calc
      (1 + η * (1 + γ) + Real.sqrt ((1 + η * (1 + γ)) ^ 2 - 4 * η ^ 2 * γ)) *
          (1 + η * (1 + γ) - Real.sqrt ((1 + η * (1 + γ)) ^ 2 - 4 * η ^ 2 * γ))
        = (1 + η * (1 + γ)) ^ 2 -
            Real.sqrt ((1 + η * (1 + γ)) ^ 2 - 4 * η ^ 2 * γ) ^ 2 := by ring
      _ = 4 * η ^ 2 * γ := by rw [hsq]; ring
  apply mul_left_cancel₀ hsum_pos.ne'
  calc
    (1 + η * (1 + γ) + Real.sqrt ((1 + η * (1 + γ)) ^ 2 - 4 * η ^ 2 * γ)) *
        (η⁻¹ * ((1 + (y : ℝ) + η⁻¹ - Real.sqrt ((1 + (y : ℝ) + η⁻¹) ^ 2 - 4 * y)) /
          (2 * (y : ℝ))))
      = (1 + η * (1 + γ) + Real.sqrt ((1 + η * (1 + γ)) ^ 2 - 4 * η ^ 2 * γ)) *
          (1 + η * (1 + γ) - Real.sqrt ((1 + η * (1 + γ)) ^ 2 - 4 * η ^ 2 * γ)) /
          (2 * η ^ 2 * γ) := by
          change (1 + η * (1 + γ) + Real.sqrt _) *
              (η⁻¹ * ((1 + γ + η⁻¹ - Real.sqrt _) / (2 * γ))) = _
          rw [← hsqrt_eq]
          field_simp [hη.ne', hγ.ne']
          ring
    _ = (4 * η ^ 2 * γ) / (2 * η ^ 2 * γ) := by rw [hdiff_prod]
    _ = 2 := by field_simp [hη.ne', hγ.ne']; ring
    _ = (1 + η * (1 + γ) + Real.sqrt ((1 + η * (1 + γ)) ^ 2 - 4 * η ^ 2 * γ)) *
          (2 / (1 + η * (1 + γ) + Real.sqrt ((1 + η * (1 + γ)) ^ 2 - 4 * η ^ 2 * γ))) := by
          field_simp [hsum_pos.ne']

private lemma hasDerivAt_marchenkoPasturShannonTransform {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) :
    HasDerivAt (marchenkoPasturShannonTransform γ)
      (∫ x, x / (1 + η * x) ∂(marchenkoPasturMeasure γ)) η := by
  have := isProbabilityMeasure_marchenkoPasturMeasure hγ.le
  let ε : ℝ := η / 2
  have hε : 0 < ε := half_pos hη
  have hF_meas : ∀ u, AEStronglyMeasurable (fun x ↦ Real.log (1 + u * x))
      (marchenkoPasturMeasure γ) := fun _ ↦
    Measurable.aestronglyMeasurable (by fun_prop)
  have hF_int : Integrable (fun x ↦ Real.log (1 + η * x)) (marchenkoPasturMeasure γ) :=
    integrable_log_one_add_mul_marchenkoPasturMeasure hγ.le hη.le
  have hF'_meas : AEStronglyMeasurable (fun x ↦ x / (1 + η * x)) (marchenkoPasturMeasure γ) :=
    Measurable.aestronglyMeasurable (by fun_prop)
  have h_bound : ∀ᵐ x ∂(marchenkoPasturMeasure γ), ∀ u ∈ Metric.ball η ε,
      ‖x / (1 + u * x)‖ ≤ marchenkoPasturUpperEdge γ := by
    filter_upwards [ae_mem_Icc_marchenkoPasturMeasure γ] with x hx u hu
    rw [Metric.mem_ball, Real.dist_eq] at hu
    have hu_pos : 0 < u := by have := abs_lt.mp hu; dsimp [ε] at this; linarith
    have hden : 1 ≤ 1 + u * x := by nlinarith [hx.1]
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hx.1, abs_of_pos (by linarith)]
    exact (div_le_self hx.1 hden).trans hx.2
  have h_diff : ∀ᵐ x ∂(marchenkoPasturMeasure γ), ∀ u ∈ Metric.ball η ε,
      HasDerivAt (fun v ↦ Real.log (1 + v * x)) (x / (1 + u * x)) u := by
    filter_upwards [ae_mem_Icc_marchenkoPasturMeasure γ] with x hx u hu
    rw [Metric.mem_ball, Real.dist_eq] at hu
    have hu_pos : 0 < u := by have := abs_lt.mp hu; dsimp [ε] at this; linarith
    have hpos : 0 < 1 + u * x := by nlinarith [hx.1]
    have hlin : HasDerivAt (fun v ↦ 1 + v * x) x u := by
      simpa using ((hasDerivAt_id u).mul_const x).const_add 1
    simpa [div_eq_mul_inv, mul_comm] using hlin.log hpos.ne'
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds η hε)
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound
    (integrable_const _) h_diff).2

private lemma tendsto_marchenkoPasturShannonTransform_right {γ : ℝ} (hγ : 0 ≤ γ) :
    Tendsto (marchenkoPasturShannonTransform γ) (𝓝[>] 0) (𝓝 0) := by
  have := isProbabilityMeasure_marchenkoPasturMeasure hγ
  have h0 : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂(marchenkoPasturMeasure γ) := by simp
  have hnhds : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  change Tendsto (fun u ↦ ∫ x, Real.log (1 + u * x) ∂(marchenkoPasturMeasure γ)) (𝓝[>] 0) (𝓝 0)
  conv_rhs => rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ marchenkoPasturUpperEdge γ)
    (Eventually.of_forall fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop))
    ?_ (integrable_const _) ?_
  · filter_upwards [hnhds] with u hu
    filter_upwards [ae_mem_Icc_marchenkoPasturMeasure γ] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by nlinarith [hu.1, hx.1]))]
    exact (Real.log_le_sub_one_of_pos (by nlinarith [hu.1, hx.1])).trans (by
      have : u * x ≤ 1 * marchenkoPasturUpperEdge γ := by
        nlinarith [hu.1, hu.2, hx.1, hx.2, marchenkoPasturUpperEdge_pos γ]
      linarith)
  · filter_upwards [ae_mem_Icc_marchenkoPasturMeasure γ] with x hx
    have hcont : ContinuousWithinAt (fun u : ℝ ↦ Real.log (1 + u * x)) (Ioi 0) 0 := by
      refine ContinuousWithinAt.log (by fun_prop) ?_
      simp
    simpa using hcont.tendsto

private def tulinoVerduShannonRHS (β η : ℝ) : ℝ :=
  β * Real.log (1 + η / β - tulinoVerduAux (η / β) β / 4) +
    Real.log (1 + η - tulinoVerduAux (η / β) β / 4) -
    (β / (4 * η)) * tulinoVerduAux (η / β) β

private lemma tulinoVerduAux_eq_two_sub {x β : ℝ} (hx : 0 < x) (hβ : 0 < β) :
    tulinoVerduAux x β =
      2 * (1 + x * (1 + β) - Real.sqrt ((1 + x * (1 + β)) ^ 2 - 4 * x ^ 2 * β)) := by
  have hp_nonneg : 0 ≤ x * (1 + Real.sqrt β) ^ 2 + 1 := by positivity
  have hq_nonneg : 0 ≤ x * (1 - Real.sqrt β) ^ 2 + 1 := by positivity
  have hsqβ : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ.le
  have hprod_eq :
      (x * (1 + Real.sqrt β) ^ 2 + 1) * (x * (1 - Real.sqrt β) ^ 2 + 1) =
        (1 + x * (1 + β)) ^ 2 - 4 * x ^ 2 * β := by
    calc
      (x * (1 + Real.sqrt β) ^ 2 + 1) * (x * (1 - Real.sqrt β) ^ 2 + 1)
        = x ^ 2 * ((1 + Real.sqrt β) * (1 - Real.sqrt β)) ^ 2 +
            x * ((1 + Real.sqrt β) ^ 2 + (1 - Real.sqrt β) ^ 2) + 1 := by ring
      _ = x ^ 2 * (1 - Real.sqrt β ^ 2) ^ 2 +
            x * (2 + 2 * Real.sqrt β ^ 2) + 1 := by ring
      _ = x ^ 2 * (1 - β) ^ 2 + x * (2 + 2 * β) + 1 := by rw [hsqβ]
      _ = (1 + x * (1 + β)) ^ 2 - 4 * x ^ 2 * β := by ring
  have hsum_eq :
      (x * (1 + Real.sqrt β) ^ 2 + 1) + (x * (1 - Real.sqrt β) ^ 2 + 1) =
        2 * (1 + x * (1 + β)) := by
    calc
      (x * (1 + Real.sqrt β) ^ 2 + 1) + (x * (1 - Real.sqrt β) ^ 2 + 1)
        = x * (2 + 2 * Real.sqrt β ^ 2) + 2 := by ring
      _ = x * (2 + 2 * β) + 2 := by rw [hsqβ]
      _ = 2 * (1 + x * (1 + β)) := by ring
  rw [tulinoVerduAux_def, sub_sq, Real.sq_sqrt hp_nonneg, Real.sq_sqrt hq_nonneg,
    mul_assoc 2, ← Real.sqrt_mul hp_nonneg, hprod_eq]
  linarith [hsum_eq]

private lemma tulinoVerdu_rad_pos {x β : ℝ} (hx : 0 < x) (hβ : 0 < β) :
    0 < (1 + x * (1 + β)) ^ 2 - 4 * x ^ 2 * β := by
  have h1 : 0 ≤ x ^ 2 * (1 - β) ^ 2 := by positivity
  have h2 : 0 < 2 * x * (1 + β) := by positivity
  have h3 : (1 + x * (1 + β)) ^ 2 - 4 * x ^ 2 * β =
      1 + 2 * x * (1 + β) + x ^ 2 * (1 - β) ^ 2 := by ring
  linarith

private lemma tulinoVerdu_arg1_pos {x β : ℝ} (hx : 0 < x) (hβ : 0 < β) :
    0 < 1 + x - tulinoVerduAux x β / 4 := by
  rw [tulinoVerduAux_eq_two_sub hx hβ]
  set R := Real.sqrt ((1 + x * (1 + β)) ^ 2 - 4 * x ^ 2 * β)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = (1 + x * (1 + β)) ^ 2 - 4 * x ^ 2 * β :=
    Real.sq_sqrt (tulinoVerdu_rad_pos hx hβ).le
  have hdiff : (1 + x * (1 + β)) ^ 2 - 4 * x ^ 2 * β - (x * (β - 1) - 1) ^ 2 = 4 * x * β := by
    ring
  have hgt : (x * (β - 1) - 1) ^ 2 < R ^ 2 := by
    rw [hR_sq]
    have : 0 < 4 * x * β := by positivity
    linarith
  have habs : |x * (β - 1) - 1| < R := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR_nonneg]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hgt
  have hle : x * (β - 1) - 1 < R := (le_abs_self _).trans_lt habs
  linarith

private lemma tulinoVerdu_arg2_pos {x β : ℝ} (hx : 0 < x) (hβ : 0 < β) :
    0 < 1 + x * β - tulinoVerduAux x β / 4 := by
  rw [tulinoVerduAux_eq_two_sub hx hβ]
  set R := Real.sqrt ((1 + x * (1 + β)) ^ 2 - 4 * x ^ 2 * β)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = (1 + x * (1 + β)) ^ 2 - 4 * x ^ 2 * β :=
    Real.sq_sqrt (tulinoVerdu_rad_pos hx hβ).le
  have hdiff : (1 + x * (1 + β)) ^ 2 - 4 * x ^ 2 * β - (x * (1 - β) - 1) ^ 2 =
      4 * x := by ring
  have hgt : (x * (1 - β) - 1) ^ 2 < R ^ 2 := by
    rw [hR_sq]
    have : 0 < 4 * x := by positivity
    linarith
  have habs : |x * (1 - β) - 1| < R := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR_nonneg]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hgt
  have hle : x * (1 - β) - 1 < R := (le_abs_self _).trans_lt habs
  linarith

private lemma tendsto_tulinoVerduShannonRHS_right {β : ℝ} (hβ : 0 < β) :
    Tendsto (tulinoVerduShannonRHS β) (𝓝[>] 0) (𝓝 0) := by
  have haux_cont : Continuous (fun η : ℝ ↦ tulinoVerduAux (η / β) β) := by
    unfold tulinoVerduAux; fun_prop
  have haux_zero : tulinoVerduAux 0 β = 0 := by simp [tulinoVerduAux]
  have h1 : Tendsto (fun η : ℝ ↦ β * Real.log (1 + η / β - tulinoVerduAux (η / β) β / 4))
      (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun η : ℝ ↦ β * Real.log (1 + η / β - tulinoVerduAux (η / β) β / 4))
        0 := by
      refine ContinuousAt.mul continuousAt_const (ContinuousAt.log ?_ ?_)
      · exact (continuous_const.add (continuous_id.div_const β) |>.sub
          (haux_cont.div_const 4)).continuousAt
      · simp [haux_zero]
    have ht : Tendsto (fun η : ℝ ↦ β * Real.log (1 + η / β - tulinoVerduAux (η / β) β / 4))
        (𝓝[>] 0) (𝓝 (β * Real.log (1 + 0 / β - tulinoVerduAux (0 / β) β / 4))) :=
      (hc.continuousWithinAt (s := Ioi 0)).tendsto
    simpa [haux_zero] using ht
  have h2 : Tendsto (fun η : ℝ ↦ Real.log (1 + η - tulinoVerduAux (η / β) β / 4))
      (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun η : ℝ ↦ Real.log (1 + η - tulinoVerduAux (η / β) β / 4)) 0 := by
      refine ContinuousAt.log ?_ ?_
      · exact ((continuous_const.add continuous_id).sub (haux_cont.div_const 4)).continuousAt
      · simp [haux_zero]
    have ht : Tendsto (fun η : ℝ ↦ Real.log (1 + η - tulinoVerduAux (η / β) β / 4))
        (𝓝[>] 0) (𝓝 (Real.log (1 + 0 - tulinoVerduAux (0 / β) β / 4))) :=
      (hc.continuousWithinAt (s := Ioi 0)).tendsto
    simpa [haux_zero] using ht
  have h3 : Tendsto (fun η : ℝ ↦ (β / (4 * η)) * tulinoVerduAux (η / β) β) (𝓝[>] 0) (𝓝 0) := by
    have heq : (fun η : ℝ ↦ (β / (4 * η)) * tulinoVerduAux (η / β) β) =ᶠ[𝓝[>] 0]
        fun η : ℝ ↦ (1 / 2 : ℝ) * (1 + β + (1 - Real.sqrt ((1 + (η / β) * (1 + β)) ^ 2 -
          4 * (η / β) ^ 2 * β)) / (η / β)) := by
      filter_upwards [self_mem_nhdsWithin] with η hη
      rw [mem_Ioi] at hη
      have hx : 0 < η / β := div_pos hη hβ
      rw [tulinoVerduAux_eq_two_sub hx hβ]
      field_simp [hη.ne', hβ.ne']
      ring
    rw [tendsto_congr' heq]
    have hlim : Tendsto (fun η : ℝ ↦ (1 - Real.sqrt ((1 + (η / β) * (1 + β)) ^ 2 -
        4 * (η / β) ^ 2 * β)) / (η / β)) (𝓝[>] 0) (𝓝 (-(1 + β))) := by
      have heq2 : (fun η : ℝ ↦ (1 - Real.sqrt ((1 + (η / β) * (1 + β)) ^ 2 -
          4 * (η / β) ^ 2 * β)) / (η / β)) =ᶠ[𝓝[>] 0]
          fun η : ℝ ↦ (-2 * (1 + β) - (η / β) * (1 - β) ^ 2) /
            (1 + Real.sqrt ((1 + (η / β) * (1 + β)) ^ 2 - 4 * (η / β) ^ 2 * β)) := by
        filter_upwards [self_mem_nhdsWithin] with η hη
        rw [mem_Ioi] at hη
        have hx : 0 < η / β := div_pos hη hβ
        set x := η / β
        set R := Real.sqrt ((1 + x * (1 + β)) ^ 2 - 4 * x ^ 2 * β)
        have hR_pos : 0 < R := Real.sqrt_pos.mpr (tulinoVerdu_rad_pos hx hβ)
        have hR_sq : R ^ 2 = (1 + x * (1 + β)) ^ 2 - 4 * x ^ 2 * β :=
          Real.sq_sqrt (tulinoVerdu_rad_pos hx hβ).le
        have hden_pos : 0 < 1 + R := by linarith
        apply mul_left_cancel₀ (mul_ne_zero hx.ne' hden_pos.ne')
        calc
          (x * (1 + R)) * ((1 - R) / x)
            = 1 - R ^ 2 := by field_simp [hx.ne']; ring
          _ = x * (-2 * (1 + β) - x * (1 - β) ^ 2) := by rw [hR_sq]; ring
          _ = (x * (1 + R)) * ((-2 * (1 + β) - x * (1 - β) ^ 2) / (1 + R)) := by
            field_simp [hden_pos.ne']
      rw [tendsto_congr' heq2]
      have hc : ContinuousAt (fun η : ℝ ↦ (-2 * (1 + β) - (η / β) * (1 - β) ^ 2) /
          (1 + Real.sqrt ((1 + (η / β) * (1 + β)) ^ 2 - 4 * (η / β) ^ 2 * β))) 0 := by
        refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
        norm_num
      have ht := (hc.continuousWithinAt (s := Ioi 0)).tendsto
      convert ht using 2
      norm_num; ring
    have hmul :
        Tendsto (fun η : ℝ ↦ (1 / 2 : ℝ) * ((1 + β) +
          (1 - Real.sqrt ((1 + (η / β) * (1 + β)) ^ 2 - 4 * (η / β) ^ 2 * β)) / (η / β)))
          (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * ((1 + β) + -(1 + β)))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add hlim)
    convert hmul using 2
    ring
  change Tendsto (fun η : ℝ ↦
    β * Real.log (1 + η / β - tulinoVerduAux (η / β) β / 4) +
      Real.log (1 + η - tulinoVerduAux (η / β) β / 4) -
      (β / (4 * η)) * tulinoVerduAux (η / β) β) (𝓝[>] 0) (𝓝 0)
  simpa using (h1.add h2).sub h3

private lemma tulinoVerdu_deriv_alg {x β R : ℝ} (hx : x ≠ 0) (hβ : β ≠ 0) (hR : R ≠ 0)
    (hS : 1 + x * (1 + β) + R ≠ 0)
    (hA1 : (1 + x * (1 - β) + R) / 2 ≠ 0)
    (hA2 : (1 + x * (β - 1) + R) / 2 ≠ 0)
    (hR2 : R ^ 2 = (1 + x * (1 + β)) ^ 2 - 4 * x ^ 2 * β) :
    2 / (1 + x * (1 + β) + R) =
      β * (((1 - β + (2 * (1 + x * (1 + β)) * (1 + β) - 8 * x * β) / (2 * R)) / 2) * β⁻¹ /
          ((1 + x * (1 - β) + R) / 2)) +
        ((β - 1 + (2 * (1 + x * (1 + β)) * (1 + β) - 8 * x * β) / (2 * R)) / 2) * β⁻¹ /
          ((1 + x * (β - 1) + R) / 2) -
        ((-(2 * (1 + x * (1 + β)) * (1 + β) - 8 * x * β) / (2 * R)) * (2 * x) -
          (1 - R) * 2) / (2 * x) ^ 2 * β⁻¹ := by
  set A1 := (1 + x * (1 - β) + R) / 2
  set A2 := (1 + x * (β - 1) + R) / 2
  set D' := 2 * (1 + x * (1 + β)) * (1 + β) - 8 * x * β
  have h12 :
      β * (((1 - β + D' / (2 * R)) / 2) * β⁻¹ / A1) +
        ((β - 1 + D' / (2 * R)) / 2) * β⁻¹ / A2 =
      (β * ((1 - β + D' / (2 * R)) / 2) * A2 +
        ((β - 1 + D' / (2 * R)) / 2) * A1) * β⁻¹ / (A1 * A2) := by
    field_simp [hA1, hA2, hβ]
  have hA1A2 : A1 * A2 = (1 + x * (1 + β) + R) / 2 := by
    dsimp [A1, A2]
    calc
      ((1 + x * (1 - β) + R) / 2) * ((1 + x * (β - 1) + R) / 2)
        = ((1 + R) ^ 2 - x ^ 2 * (1 - β) ^ 2) / 4 := by ring
      _ = (1 + 2 * R + R ^ 2 - x ^ 2 * (1 - β) ^ 2) / 4 := by ring
      _ = (1 + 2 * R + ((1 + x * (1 + β)) ^ 2 - 4 * x ^ 2 * β) -
            x ^ 2 * (1 - β) ^ 2) / 4 := by rw [hR2]
      _ = (1 + x * (1 + β) + R) / 2 := by ring
  rw [h12, hA1A2]
  dsimp [A1, A2, D']
  field_simp [hS, hR, hx, hβ]
  linear_combination (2 * x * (1 + β) + 2 * x ^ 2 * (1 - β) ^ 2 + 2 * R) * hR2

private lemma hasDerivAt_tulinoVerduShannonRHS {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) :
    HasDerivAt (tulinoVerduShannonRHS β)
      (∫ y, y / (1 + η * y) ∂(marchenkoPasturMeasure β⁻¹)) η := by
  have hx0 : 0 < η / β := div_pos hη hβ
  have heq : tulinoVerduShannonRHS β =ᶠ[𝓝 η] fun u ↦
      β * Real.log ((1 + (u / β) * (1 - β) +
          Real.sqrt ((1 + (u / β) * (1 + β)) ^ 2 - 4 * (u / β) ^ 2 * β)) / 2) +
        Real.log ((1 + (u / β) * (β - 1) +
          Real.sqrt ((1 + (u / β) * (1 + β)) ^ 2 - 4 * (u / β) ^ 2 * β)) / 2) -
        ((1 - Real.sqrt ((1 + (u / β) * (1 + β)) ^ 2 - 4 * (u / β) ^ 2 * β)) / (2 * (u / β)) +
          (1 + β) / 2) := by
    filter_upwards [Ioi_mem_nhds hη] with u hu
    have hux : 0 < u / β := div_pos hu hβ
    unfold tulinoVerduShannonRHS
    rw [tulinoVerduAux_eq_two_sub hux hβ]
    congr 1
    · congr 1
      · congr 1; ring
      · congr 1; field_simp [hβ.ne']; ring
    · field_simp [hu.ne', hβ.ne']
      ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  set x := η / β
  set D := (1 + x * (1 + β)) ^ 2 - 4 * x ^ 2 * β
  have hD_pos : 0 < D := tulinoVerdu_rad_pos hx0 hβ
  set R := Real.sqrt D
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hD_pos
  have hR_sq : R ^ 2 = D := Real.sq_sqrt hD_pos.le
  set D' := 2 * (1 + x * (1 + β)) * (1 + β) - 8 * x * β
  have hlin (a b : ℝ) : HasDerivAt (fun u : ℝ ↦ a + (u / β) * b) (b * β⁻¹) η := by
    have h0 : HasDerivAt (fun u : ℝ ↦ a + u * (b * β⁻¹)) (b * β⁻¹) η := by
      simpa using ((hasDerivAt_id η).mul_const (b * β⁻¹)).const_add a
    refine h0.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
    ring
  have hD_deriv : HasDerivAt (fun u : ℝ ↦ (1 + (u / β) * (1 + β)) ^ 2 - 4 * (u / β) ^ 2 * β)
      (D' * β⁻¹) η := by
    have h1 := hlin 1 (1 + β)
    have h2 : HasDerivAt (fun u : ℝ ↦ 4 * (u / β) ^ 2 * β) ((8 * x * β) * β⁻¹) η := by
      have h0 : HasDerivAt (fun u : ℝ ↦ (4 * β⁻¹) * u ^ 2) ((4 * β⁻¹) * (2 * η)) η := by
        simpa using ((hasDerivAt_id η).pow 2).const_mul (4 * β⁻¹)
      refine (h0.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
      · field_simp [hβ.ne']
      · dsimp [x]; field_simp [hβ.ne']; ring
    convert (h1.pow 2).sub h2 using 1
    dsimp [D']; ring
  have hR_deriv : HasDerivAt (fun u : ℝ ↦ Real.sqrt ((1 + (u / β) * (1 + β)) ^ 2 -
      4 * (u / β) ^ 2 * β)) ((D' / (2 * R)) * β⁻¹) η := by
    have hrpow := hD_deriv.rpow_const (p := (1 : ℝ) / 2) (Or.inl hD_pos.ne')
    simp_rw [← Real.sqrt_eq_rpow] at hrpow
    have hneg : (1 : ℝ) / 2 - 1 = -(1 / 2) := by norm_num
    rw [hneg, Real.rpow_neg hD_pos.le, ← Real.sqrt_eq_rpow] at hrpow
    convert hrpow using 1
    dsimp [R, D, x]; field_simp [hβ.ne']
  set A1 := (1 + x * (1 - β) + R) / 2
  set A2 := (1 + x * (β - 1) + R) / 2
  have hA1_pos : 0 < A1 := by
    have h := tulinoVerdu_arg1_pos hx0 hβ
    rw [tulinoVerduAux_eq_two_sub hx0 hβ] at h
    dsimp [A1, R, D, x]; linarith
  have hA2_pos : 0 < A2 := by
    have h := tulinoVerdu_arg2_pos hx0 hβ
    rw [tulinoVerduAux_eq_two_sub hx0 hβ] at h
    dsimp [A2, R, D, x]; linarith
  have hA1_deriv : HasDerivAt (fun u : ℝ ↦ (1 + (u / β) * (1 - β) +
      Real.sqrt ((1 + (u / β) * (1 + β)) ^ 2 - 4 * (u / β) ^ 2 * β)) / 2)
      (((1 - β + D' / (2 * R)) / 2) * β⁻¹) η := by
    convert ((hlin 1 (1 - β)).add hR_deriv).div_const 2 using 1
    ring
  have hA2_deriv : HasDerivAt (fun u : ℝ ↦ (1 + (u / β) * (β - 1) +
      Real.sqrt ((1 + (u / β) * (1 + β)) ^ 2 - 4 * (u / β) ^ 2 * β)) / 2)
      (((β - 1 + D' / (2 * R)) / 2) * β⁻¹) η := by
    convert ((hlin 1 (β - 1)).add hR_deriv).div_const 2 using 1
    ring
  have hT1 := (hA1_deriv.log hA1_pos.ne').const_mul β
  have hT2 := hA2_deriv.log hA2_pos.ne'
  have hT3 : HasDerivAt (fun u : ℝ ↦ ((1 - Real.sqrt ((1 + (u / β) * (1 + β)) ^ 2 -
      4 * (u / β) ^ 2 * β)) / (2 * (u / β)) + (1 + β) / 2))
      (((-D' / (2 * R)) * (2 * x) - (1 - R) * 2) / (2 * x) ^ 2 * β⁻¹) η := by
    have hnum : HasDerivAt (fun u : ℝ ↦ 1 - Real.sqrt ((1 + (u / β) * (1 + β)) ^ 2 -
        4 * (u / β) ^ 2 * β)) ((-D' / (2 * R)) * β⁻¹) η := by
      convert (hasDerivAt_const η (1 : ℝ)).sub hR_deriv using 1
      ring
    have hden : HasDerivAt (fun u : ℝ ↦ 2 * (u / β)) (2 * β⁻¹) η := by
      refine (hlin 0 2).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
      ring
    convert (hnum.div hden (mul_ne_zero two_ne_zero hx0.ne')).add_const ((1 + β) / 2) using 1
    dsimp [R, D, x]; ring
  have hcomb := (hT1.add hT2).sub hT3
  rw [integral_div_one_add_mul_marchenkoPasturMeasure (inv_pos.mpr hβ) hη]
  have hrad_inv : (1 + η * (1 + β⁻¹)) ^ 2 - 4 * η ^ 2 * β⁻¹ = D := by
    dsimp [D, x]; field_simp [hβ.ne']; ring
  have hsqrt_inv : Real.sqrt ((1 + η * (1 + β⁻¹)) ^ 2 - 4 * η ^ 2 * β⁻¹) = R := by
    rw [hrad_inv]
  rw [hsqrt_inv]
  convert hcomb using 1
  have hsum_rel : 1 + η * (1 + β⁻¹) + R = 1 + x * (1 + β) + R := by
    dsimp [x]; field_simp [hβ.ne']; ring
  rw [hsum_rel]
  have hden1 : 1 + x * (1 + β) + R ≠ 0 := by positivity
  exact tulinoVerdu_deriv_alg hx0.ne' hβ.ne' hR_pos.ne' hden1 hA1_pos.ne' hA2_pos.ne' hR_sq

/-- **Tulino–Verdú Shannon Transform of the Marchenko–Pastur Distribution**:
for every `0 < β` and `0 < η`, `∫ x, Real.log (1 + η * x) ∂(marchenkoPasturMeasure β⁻¹)` equals
`β * log (1 + η / β - F(η / β, β) / 4) + log (1 + η - F(η / β, β) / 4) -`
`(β / (4 * η)) * F(η / β, β)`, where `F(x, z) = tulinoVerduAux x z`. -/
theorem marchenkoPasturShannonTransform_inv_eq {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) :
    marchenkoPasturShannonTransform β⁻¹ η =
      β * Real.log (1 + η / β - tulinoVerduAux (η / β) β / 4) +
        Real.log (1 + η - tulinoVerduAux (η / β) β / 4) -
        (β / (4 * η)) * tulinoVerduAux (η / β) β := by
  change marchenkoPasturShannonTransform β⁻¹ η = tulinoVerduShannonRHS β η
  let diff := fun u : ℝ ↦ marchenkoPasturShannonTransform β⁻¹ u - tulinoVerduShannonRHS β u
  have hdiff_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt diff 0 u := fun u hu ↦ by
    rw [mem_Ioi] at hu
    exact ((hasDerivAt_marchenkoPasturShannonTransform (inv_pos.mpr hβ) hu).sub
      (hasDerivAt_tulinoVerduShannonRHS hβ hu)).congr_deriv (sub_self _)
  have hconst : ∀ u ∈ Ioi (0 : ℝ), diff u = diff η := by
    intro u hu
    rw [mem_Ioi] at hu
    rcases lt_trichotomy u η with hlt | rfl | hgt
    · have hcont : ContinuousOn diff (Icc u η) := fun v hv ↦
        (hdiff_deriv v (mem_Ioi.mpr (lt_of_lt_of_le hu hv.1))).continuousAt.continuousWithinAt
      have hderiv : ∀ v ∈ Ioo u η, HasDerivAt diff 0 v := fun v hv ↦
        hdiff_deriv v (mem_Ioi.mpr (lt_trans hu hv.1))
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope diff (fun _ ↦ (0 : ℝ)) hlt hcont hderiv
      have hsub : diff η - diff u = 0 := by
        have hne : η - u ≠ 0 := sub_ne_zero.mpr hlt.ne'
        exact (div_eq_zero_iff.mp hc.symm).resolve_right hne
      exact (sub_eq_zero.mp hsub).symm
    · rfl
    · have hcont : ContinuousOn diff (Icc η u) := fun v hv ↦
        (hdiff_deriv v (mem_Ioi.mpr (lt_of_lt_of_le hη hv.1))).continuousAt.continuousWithinAt
      have hderiv : ∀ v ∈ Ioo η u, HasDerivAt diff 0 v := fun v hv ↦
        hdiff_deriv v (mem_Ioi.mpr (lt_trans hη hv.1))
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope diff (fun _ ↦ (0 : ℝ)) hgt hcont hderiv
      have hsub : diff u - diff η = 0 := by
        have hne : u - η ≠ 0 := sub_ne_zero.mpr hgt.ne'
        exact (div_eq_zero_iff.mp hc.symm).resolve_right hne
      exact sub_eq_zero.mp hsub
  have htend : Tendsto diff (𝓝[>] 0) (𝓝 0) := by
    simpa [diff] using
      (tendsto_marchenkoPasturShannonTransform_right (inv_nonneg.mpr hβ.le)).sub
        (tendsto_tulinoVerduShannonRHS_right hβ)
  have htend_const : Tendsto diff (𝓝[>] 0) (𝓝 (diff η)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (hconst u hu).symm)
  have hzero : diff η = 0 := tendsto_nhds_unique htend_const htend
  exact sub_eq_zero.mp hzero

end IntegrabilityAndDerivative

end ProbabilityTheory
