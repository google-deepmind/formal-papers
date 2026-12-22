module

public import PaperLib.Probability.ExtremeValue.StationaryGaussian
public import PaperLib.Probability.Gaussian.DyadicChaining
public import PaperLib.Probability.GaussianTail.MillsRatio

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Pickands–Piterbarg Bivariate-Block Double-Sum Bounds

Uniform upper bounds on the joint exceedance probabilities of a centered unit-variance stationary
Gaussian process over pairs of short intervals of length `S * u ^ (-(2 / α))` (the Pickands
double-sum estimates for far separated blocks and near non-adjacent blocks), together with the
summability and vanishing-limit estimates for the near-block geometric-tail series and concrete
instantiations on the stationary Ornstein–Uhlenbeck process under standard Lean axioms.

## References

* Nikita Karagodin, Mikhail Lifshits, *On the distribution of the last exit time over a slowly
  growing linear boundary for a Gaussian process*, arXiv:2012.03222 (2020) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal ENNReal

namespace ProbabilityTheory

section CovarianceAndTailHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}

/-- Squared covariance increment bound for a centered stationary Gaussian process:
`(ρ h₁ - ρ h₂) ^ 2 ≤ 2 * ρ 0 * (ρ 0 - ρ (h₁ - h₂))`. -/
theorem IsCenteredStationaryGaussianProcess.sq_cov_sub_le
    (hY : IsCenteredStationaryGaussianProcess Y P ρ) (h₁ h₂ : ℝ) :
    (ρ h₁ - ρ h₂) ^ 2 ≤ 2 * ρ 0 * (ρ 0 - ρ (h₁ - h₂)) := by
  have hρ0_nn : 0 ≤ ρ 0 := hY.cov_zero_nonneg
  rcases eq_or_lt_of_le hρ0_nn with hzero | hpos
  · have h1 : ρ h₁ = 0 := abs_nonpos_iff.mp ((hY.abs_cov_le_cov_zero h₁).trans_eq hzero.symm)
    have h2 : ρ h₂ = 0 := abs_nonpos_iff.mp ((hY.abs_cov_le_cov_zero h₂).trans_eq hzero.symm)
    simp [h1, h2, ← hzero]
  · set c : ℝ := -(ρ h₁ - ρ h₂) / ρ 0
    have hm1 := hY.memLp_eval h₁ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    have hm2 := hY.memLp_eval h₂ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    have hm0 := hY.memLp_eval 0 (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    have hdiff : MemLp (fun ω ↦ Y h₁ ω - Y h₂ ω) 2 P := hm1.sub hm2
    have h0_le : 0 ≤ ∫ ω, ((Y h₁ ω - Y h₂ ω) + c * Y 0 ω) ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hi1 : Integrable (fun ω ↦ (Y h₁ ω - Y h₂ ω) ^ 2) P := hdiff.integrable_sq
    have hi2 : Integrable (fun ω ↦ 2 * c * ((Y h₁ ω - Y h₂ ω) * Y 0 ω)) P :=
      (hdiff.integrable_mul hm0).const_mul _
    have hi12 : Integrable (fun ω ↦ (Y h₁ ω - Y h₂ ω) ^ 2 +
        2 * c * ((Y h₁ ω - Y h₂ ω) * Y 0 ω)) P := hi1.add hi2
    have hi3 : Integrable (fun ω ↦ c ^ 2 * Y 0 ω ^ 2) P := hm0.integrable_sq.const_mul _
    have hexp :
        ∫ ω, ((Y h₁ ω - Y h₂ ω) + c * Y 0 ω) ^ 2 ∂P =
          (∫ ω, (Y h₁ ω - Y h₂ ω) ^ 2 ∂P) +
            2 * c * (∫ ω, (Y h₁ ω - Y h₂ ω) * Y 0 ω ∂P) +
            c ^ 2 * (∫ ω, Y 0 ω ^ 2 ∂P) := by
      rw [show (fun ω ↦ ((Y h₁ ω - Y h₂ ω) + c * Y 0 ω) ^ 2) =
          fun ω ↦ ((Y h₁ ω - Y h₂ ω) ^ 2 +
            2 * c * ((Y h₁ ω - Y h₂ ω) * Y 0 ω)) + c ^ 2 * Y 0 ω ^ 2 by ext _; ring,
        integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul, integral_const_mul]
    have hcross : ∫ ω, (Y h₁ ω - Y h₂ ω) * Y 0 ω ∂P = ρ h₁ - ρ h₂ := by
      have ha : Integrable (fun ω ↦ Y h₁ ω * Y 0 ω) P := hm1.integrable_mul hm0
      have hb : Integrable (fun ω ↦ Y h₂ ω * Y 0 ω) P := hm2.integrable_mul hm0
      rw [show (fun ω ↦ (Y h₁ ω - Y h₂ ω) * Y 0 ω) =
          fun ω ↦ Y h₁ ω * Y 0 ω - Y h₂ ω * Y 0 ω by ext _; ring,
        integral_sub ha hb, hY.integral_mul_eval, hY.integral_mul_eval, sub_zero, sub_zero]
    rw [hexp, hY.integral_sub_sq h₂ h₁, hcross, hY.integral_sq_eval] at h0_le
    have hmul : 0 ≤ ρ 0 * (2 * (ρ 0 - ρ (h₁ - h₂)) + 2 * c * (ρ h₁ - ρ h₂) + c ^ 2 * ρ 0) :=
      mul_nonneg hpos.le h0_le
    have halg :
        ρ 0 * (2 * (ρ 0 - ρ (h₁ - h₂)) + 2 * c * (ρ h₁ - ρ h₂) + c ^ 2 * ρ 0) =
          2 * ρ 0 * (ρ 0 - ρ (h₁ - h₂)) - (ρ h₁ - ρ h₂) ^ 2 := by
      simp only [c]; field_simp [hpos.ne']; ring
    linarith

/-- Uniform Mills-ratio comparison for the standard Gaussian upper tail: for all `1 ≤ u ≤ v`,
`gaussianQ v ≤ 2 * exp (-(v ^ 2 - u ^ 2) / 2) * gaussianQ u`. -/
theorem gaussianQ_le_two_mul_exp_mul_gaussianQ {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    gaussianQ v ≤ 2 * Real.exp (-(v ^ 2 - u ^ 2) / 2) * gaussianQ u := by
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
  have hpdf_v_pos : 0 < gaussianPDFReal 0 1 v := gaussianPDFReal_pos 0 1 v one_ne_zero
  have hpdf_u_pos : 0 < gaussianPDFReal 0 1 u := gaussianPDFReal_pos 0 1 u one_ne_zero
  have hQv_le : gaussianQ v ≤ u⁻¹ * gaussianPDFReal 0 1 v := by
    rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal]
    exact mul_le_mul_of_nonneg_right
      ((millsRatio_lt_inv hv_pos).le.trans (inv_anti₀ hu_pos huv)) hpdf_v_pos.le
  have hpdf_ratio :
      gaussianPDFReal 0 1 v = Real.exp (-(v ^ 2 - u ^ 2) / 2) * gaussianPDFReal 0 1 u := by
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    rw [← mul_left_comm, ← Real.exp_add]
    congr 2; ring
  have hQu_ge : u⁻¹ * gaussianPDFReal 0 1 u ≤ 2 * gaussianQ u := by
    rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal]
    have hmills : (2 * u)⁻¹ ≤ millsRatio u := by
      have h1 : (2 * u)⁻¹ ≤ u / (u ^ 2 + 1) := by
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact h1.trans (div_add_one_lt_millsRatio u).le
    have h2 : u⁻¹ ≤ 2 * millsRatio u := by
      have := mul_le_mul_of_nonneg_left hmills (by norm_num : (0 : ℝ) ≤ 2)
      have hcancel : 2 * (2 * u)⁻¹ = u⁻¹ := by field_simp [hu_pos.ne']
      linarith
    calc u⁻¹ * gaussianPDFReal 0 1 u
        ≤ (2 * millsRatio u) * gaussianPDFReal 0 1 u :=
          mul_le_mul_of_nonneg_right h2 hpdf_u_pos.le
      _ = 2 * (millsRatio u * gaussianPDFReal 0 1 u) := by ring
  calc gaussianQ v
      ≤ u⁻¹ * gaussianPDFReal 0 1 v := hQv_le
    _ = Real.exp (-(v ^ 2 - u ^ 2) / 2) * (u⁻¹ * gaussianPDFReal 0 1 u) := by
          rw [hpdf_ratio]; ring
    _ ≤ Real.exp (-(v ^ 2 - u ^ 2) / 2) * (2 * gaussianQ u) :=
          mul_le_mul_of_nonneg_left hQu_ge (Real.exp_nonneg _)
    _ = 2 * Real.exp (-(v ^ 2 - u ^ 2) / 2) * gaussianQ u := by ring

end CovarianceAndTailHelpers

section PrivateHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}

private lemma measureReal_mono_ae_of_isProb [IsProbabilityMeasure P] {s t : Set Ω}
    (h : ∀ᵐ ω ∂P, ω ∈ s → ω ∈ t) : P.real s ≤ P.real t :=
  ENNReal.toReal_mono (measure_ne_top P t) (measure_mono_ae h)

private lemma abs_add_rpow_le {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (x y : ℝ) :
    |x + y| ^ α ≤ 4 * (|x| ^ α + |y| ^ α) := by
  have h2α : (2 : ℝ) ^ α ≤ 4 := by
    calc (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hα2
      _ = 4 := by norm_num
  have hmax : (max |x| |y|) ^ α ≤ |x| ^ α + |y| ^ α := by
    rcases le_total |x| |y| with h | h
    · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg x) α]
    · rw [max_eq_left h]; linarith [Real.rpow_nonneg (abs_nonneg y) α]
  have hsum : |x + y| ≤ 2 * max |x| |y| := by
    calc |x + y| ≤ |x| + |y| := abs_add_le x y
      _ ≤ max |x| |y| + max |x| |y| := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max |x| |y| := by ring
  calc |x + y| ^ α
      ≤ (2 * max |x| |y|) ^ α := Real.rpow_le_rpow (abs_nonneg _) hsum hα0.le
    _ = (2 : ℝ) ^ α * (max |x| |y|) ^ α :=
          Real.mul_rpow two_pos.le (le_trans (abs_nonneg x) (le_max_left _ _))
    _ ≤ 4 * (|x| ^ α + |y| ^ α) :=
          mul_le_mul h2α hmax (Real.rpow_nonneg (le_trans (abs_nonneg x) (le_max_left _ _)) α)
            (by norm_num)

private lemma isGaussianProcess_add_pair (hY : IsGaussianProcess Y P) :
    IsGaussianProcess (fun (p : ℝ × ℝ) ω ↦ Y p.1 ω + Y p.2 ω) P := by
  classical
  refine hY.of_isGaussianProcess fun p ↦ ?_
  exact ⟨{p.1, p.2},
    ContinuousLinearMap.proj ⟨p.1, Finset.mem_insert_self p.1 {p.2}⟩ +
      ContinuousLinearMap.proj ⟨p.2, Finset.mem_insert_of_mem (Finset.mem_singleton_self p.2)⟩,
    fun _ ↦ by simp⟩

private lemma continuous_cov_of_local_ub (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    (hρ0 : ρ 0 = 1) {α δ₁ : ℝ} (hα0 : 0 < α) (hδ₁ : 0 < δ₁)
    (hloc_ub : ∀ t : ℝ, |t| ≤ δ₁ → 1 - ρ t ≤ 2 * |t| ^ α) :
    Continuous ρ := by
  refine hY.continuous_cov_of_continuousAt_zero ?_
  rw [ContinuousAt, hρ0]
  have hlim : Tendsto (fun t : ℝ ↦ (1 : ℝ) - 2 * |t| ^ α) (𝓝 0) (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ ↦ |t| ^ α) (𝓝 0) (𝓝 0) := by
      simpa [abs_zero, Real.zero_rpow hα0.ne'] using
        (continuous_abs.rpow_const fun _ ↦ Or.inr hα0.le).continuousAt.tendsto (x := (0 : ℝ))
    simpa using tendsto_const_nhds.sub (h1.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ₁] with t ht
    rw [Metric.mem_ball, dist_zero_right] at ht
    linarith [hloc_ub t ht.le]
  · exact Eventually.of_forall fun t ↦ by
      have := hY.abs_cov_le_cov_zero t
      rw [hρ0] at this
      exact (le_abs_self _).trans this

private lemma exists_local_bounds_of_isLittleO {α : ℝ}
    (hloc : (fun t : ℝ ↦ ρ t - (1 - |t| ^ α)) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α)) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ t : ℝ, |t| ≤ δ →
      (1 / 2 : ℝ) * |t| ^ α ≤ 1 - ρ t ∧ 1 - ρ t ≤ 2 * |t| ^ α := by
  have hev := hloc.bound (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hbound⟩ := hev
  refine ⟨min (ε / 2) 1, lt_min (half_pos hε) zero_lt_one, min_le_right _ _, fun t ht ↦ ?_⟩
  have hlt : dist t 0 < ε := by
    rw [dist_zero_right]
    exact lt_of_le_of_lt (ht.trans (min_le_left _ _)) (half_lt_self hε)
  have hb := hbound hlt
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) α)] at hb
  rw [abs_le] at hb
  have hnn : 0 ≤ |t| ^ α := Real.rpow_nonneg (abs_nonneg t) α
  exact ⟨by linarith, by linarith⟩

private lemma gaussian_centered_upper_tail_le {Z : Ω → ℝ} (hZ : HasGaussianLaw Z P)
    (hmean : ∫ ω, Z ω ∂P = 0) {v r : ℝ} (hr : 0 < r) (hvar : ∫ ω, Z ω ^ 2 ∂P ≤ v) :
    P.real {ω | r ≤ Z ω} ≤ (1 / 2) * Real.exp (-r ^ 2 / (2 * v)) := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hVar_nn : 0 ≤ Var[Z; P] := variance_nonneg Z P
  have hVar_eq : Var[Z; P] = ∫ ω, Z ω ^ 2 ∂P := by
    rw [variance_eq_sub hZ.memLp_two, hmean]; simp
  have hVar_le : Var[Z; P] ≤ v := hVar_eq.le.trans hvar
  have hmeas : P {ω | r ≤ Z ω} = (gaussianReal 0 Var[Z; P].toNNReal) (Ici r) := by
    rw [← hmean, ← hZ.map_eq_gaussianReal,
      Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Ici]; rfl
  rw [Measure.real, hmeas]
  rcases eq_or_lt_of_le hVar_nn with hzero | hpos
  · rw [show Var[Z; P].toNNReal = 0 by rw [← hzero]; simp, gaussianReal_zero_var,
      Measure.dirac_apply' _ measurableSet_Ici,
      Set.indicator_of_notMem (by simp [hr.not_ge] : (0 : ℝ) ∉ Ici r), ENNReal.toReal_zero]
    positivity
  · set v₀ : ℝ≥0 := Var[Z; P].toNNReal
    have hv₀_ne : v₀ ≠ 0 := fun h ↦ by linarith [Real.toNNReal_eq_zero.mp h]
    have hIci : gaussianReal 0 v₀ (Ici r) = gaussianReal 0 v₀ (Ioi r) := by
      have : NullSingletonClass (gaussianReal 0 v₀) := nullSingletonClass_gaussianReal hv₀_ne
      refine le_antisymm ?_ (measure_mono Ioi_subset_Ici_self)
      rw [show Ici r = Ioi r ∪ {r} by ext x; simp [le_iff_eq_or_lt]]
      exact (measure_union_le _ _).trans (by simp [measure_singleton r])
    rw [hIci, show (gaussianReal 0 v₀ (Ioi r)).toReal = gaussianQ (r / Real.sqrt (v₀ : ℝ)) by
        change (gaussianReal 0 v₀).real (Ioi r) = _
        rw [TauCeti.Probability.measureReal_Ioi_gaussianReal 0 hv₀_ne r,
          gaussianQ_eq_erfc_div_two]
        congr 2; rw [sub_zero, div_div, ← Real.sqrt_mul (NNReal.coe_nonneg v₀), mul_comm]]
    refine (gaussianQ_le_half_mul_exp_neg_sq_div_two
      (div_nonneg hr.le (Real.sqrt_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    rw [div_pow, Real.sq_sqrt (NNReal.coe_nonneg v₀), Real.coe_toNNReal _ hVar_nn,
      show -(r ^ 2 / Var[Z; P]) / 2 = -(r ^ 2 / (2 * Var[Z; P])) by ring, neg_div]
    linarith [div_le_div_of_nonneg_left (sq_nonneg r) (by positivity)
      (by linarith : 2 * Var[Z; P] ≤ 2 * v)]

private lemma exp_neg_nine_eighths_le_gaussianQ_sqrt_two {u : ℝ} (hu : 72 ≤ u) :
    Real.exp (-(9 / 8 : ℝ) * u ^ 2) ≤ gaussianQ (Real.sqrt 2 * u) := by
  have hu_pos : 0 < u := by linarith
  have hQ_gt :
      (Real.sqrt 2 * u / ((Real.sqrt 2 * u) ^ 2 + 1)) *
        gaussianPDFReal 0 1 (Real.sqrt 2 * u) < gaussianQ (Real.sqrt 2 * u) := by
    rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal]
    exact mul_lt_mul_of_pos_right (div_add_one_lt_millsRatio _)
      (gaussianPDFReal_pos 0 1 _ one_ne_zero)
  have hsq : (Real.sqrt 2 * u) ^ 2 = 2 * u ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hpdf :
      gaussianPDFReal 0 1 (Real.sqrt 2 * u) =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2) := by
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, hsq]
    congr 2; ring
  have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hsqrt_pi : Real.sqrt (2 * Real.pi) ≤ 3 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
  have hfrac1 : 1 / (3 * u) ≤ Real.sqrt 2 * u / (2 * u ^ 2 + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hfrac2 : (1 / 3 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [one_div]; exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt_pi
  have hlower : (9 * u)⁻¹ * Real.exp (-u ^ 2) ≤ gaussianQ (Real.sqrt 2 * u) := by
    have hprod : (9 * u)⁻¹ ≤
        (Real.sqrt 2 * u / (2 * u ^ 2 + 1)) * (Real.sqrt (2 * Real.pi))⁻¹ := by
      calc (9 * u)⁻¹ = (1 / (3 * u)) * (1 / 3) := by ring
        _ ≤ (Real.sqrt 2 * u / (2 * u ^ 2 + 1)) * (Real.sqrt (2 * Real.pi))⁻¹ :=
              mul_le_mul hfrac1 hfrac2 (by positivity) (by positivity)
    calc (9 * u)⁻¹ * Real.exp (-u ^ 2)
        ≤ (Real.sqrt 2 * u / (2 * u ^ 2 + 1)) * (Real.sqrt (2 * Real.pi))⁻¹ *
            Real.exp (-u ^ 2) := mul_le_mul_of_nonneg_right hprod (Real.exp_nonneg _)
      _ = (Real.sqrt 2 * u / ((Real.sqrt 2 * u) ^ 2 + 1)) *
            gaussianPDFReal 0 1 (Real.sqrt 2 * u) := by rw [hsq, hpdf, mul_assoc]
      _ ≤ gaussianQ (Real.sqrt 2 * u) := hQ_gt.le
  have hexp_dom : 9 * u ≤ Real.exp ((1 / 8 : ℝ) * u ^ 2) := by
    have h1 := Real.add_one_le_exp ((1 / 8 : ℝ) * u ^ 2)
    nlinarith
  have hexp_le : Real.exp (-(9 / 8 : ℝ) * u ^ 2) ≤ (9 * u)⁻¹ * Real.exp (-u ^ 2) := by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    calc Real.exp (-(9 / 8 : ℝ) * u ^ 2) * (9 * u)
        ≤ Real.exp (-(9 / 8 : ℝ) * u ^ 2) * Real.exp ((1 / 8 : ℝ) * u ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_dom (Real.exp_nonneg _)
      _ = Real.exp (-u ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  exact hexp_le.trans hlower

private lemma exists_mem_Icc_ge_sSup_of_continuous {f : ℝ → ℝ} (hf : Continuous f)
    {a b u : ℝ} (hab : a ≤ b) (hu : u ≤ sSup (f '' Icc a b)) :
    ∃ s ∈ Icc a b, u ≤ f s := by
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hf.continuousOn
  have hsup : sSup (f '' Icc a b) ≤ f s := by
    refine csSup_le ((nonempty_Icc.mpr hab).image f) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hmax hx
  exact ⟨s, hs, hu.trans hsup⟩

private lemma Icc_subset_iUnion_grid (c : ℝ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) :
    Icc c (c + L) ⊆
      ⋃ i : Fin N, Icc (c + (i : ℝ) * (L / N)) (c + ((i : ℝ) + 1) * (L / N)) := by
  intro x ⟨hcx, hxcL⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rcases eq_or_lt_of_le hxcL with rfl | hlt
  · refine mem_iUnion.mpr ⟨⟨N - 1, Nat.sub_lt hN zero_lt_one⟩, ?_, ?_⟩
    · have h1 : ((N - 1 : ℕ) : ℝ) * (L / N) ≤ L := by
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
        have : ((N : ℝ) - 1) / (N : ℝ) ≤ 1 := by rw [div_le_one hN_pos]; linarith
        nlinarith [show ((N : ℝ) - 1) * (L / N) = (((N : ℝ) - 1) / N) * L by ring]
      linarith
    · rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      have : ((N : ℝ) - 1 + 1) * (L / N) = L := by field_simp [hN_pos.ne']; ring
      linarith
  · set q : ℝ := (x - c) * (N : ℝ) / L
    have hq_nn : 0 ≤ q := by positivity
    have hq_lt : q < (N : ℝ) := by
      simp only [q]
      rw [div_lt_iff₀ hL]
      nlinarith
    set k : ℕ := Nat.floor q
    have hk_lt : k < N := by
      exact_mod_cast (Nat.floor_le hq_nn).trans_lt hq_lt
    refine mem_iUnion.mpr ⟨⟨k, hk_lt⟩, ?_, ?_⟩
    · have h1 : (k : ℝ) ≤ (x - c) * (N : ℝ) / L := Nat.floor_le hq_nn
      have h2 : (k : ℝ) * L ≤ (x - c) * (N : ℝ) := (le_div_iff₀ hL).mp h1
      have h3 : (k : ℝ) * (L / N) ≤ x - c := by
        rw [show (k : ℝ) * (L / N) = ((k : ℝ) * L) / N by ring, div_le_iff₀ hN_pos]
        exact h2
      linarith
    · have h1 : (x - c) * (N : ℝ) / L < (k : ℝ) + 1 := Nat.lt_floor_add_one q
      have h2 : (x - c) * (N : ℝ) ≤ ((k : ℝ) + 1) * L := ((div_lt_iff₀ hL).mp h1).le
      have h3 : x - c ≤ ((k : ℝ) + 1) * (L / N) := by
        rw [show ((k : ℝ) + 1) * (L / N) = (((k : ℝ) + 1) * L) / N by ring, le_div_iff₀ hN_pos]
        exact h2
      linarith

private lemma normalized_diff_integral_sq_le {Z₁ Z₂ : Ω → ℝ} {d₁ d₂ D : ℝ}
    (hZ₁ : MemLp Z₁ 2 P) (hZ₂ : MemLp Z₂ 2 P)
    (hd₁ : Real.sqrt (1 / 2) ≤ d₁) (hd₂ : Real.sqrt (1 / 2) ≤ d₂)
    (hD : 0 ≤ D)
    (hdiff : ∫ ω, (Z₁ ω - Z₂ ω) ^ 2 ∂P ≤ 8 * D)
    (hsq2 : ∫ ω, Z₂ ω ^ 2 ∂P ≤ 4)
    (hd_diff : (d₂ ^ 2 - d₁ ^ 2) ^ 2 ≤ 64 * D) :
    ∫ ω, (d₁⁻¹ * Z₁ ω - d₂⁻¹ * Z₂ ω) ^ 2 ∂P ≤ 2000 * D := by
  have hd₁_pos : 0 < d₁ := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hd₁
  have hd₂_pos : 0 < d₂ := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hd₂
  have hZ_diff : MemLp (fun ω ↦ Z₁ ω - Z₂ ω) 2 P := hZ₁.sub hZ₂
  have hW_diff : MemLp (fun ω ↦ d₁⁻¹ * Z₁ ω - d₂⁻¹ * Z₂ ω) 2 P :=
    (hZ₁.const_mul d₁⁻¹).sub (hZ₂.const_mul d₂⁻¹)
  have hpt : ∀ ω, (d₁⁻¹ * Z₁ ω - d₂⁻¹ * Z₂ ω) ^ 2 ≤
      2 * (d₁⁻¹ ^ 2 * (Z₁ ω - Z₂ ω) ^ 2) + 2 * ((d₁⁻¹ - d₂⁻¹) ^ 2 * Z₂ ω ^ 2) := fun ω ↦ by
    have hdecomp : d₁⁻¹ * Z₁ ω - d₂⁻¹ * Z₂ ω =
        d₁⁻¹ * (Z₁ ω - Z₂ ω) + (d₁⁻¹ - d₂⁻¹) * Z₂ ω := by ring
    rw [hdecomp]
    nlinarith [sq_nonneg (d₁⁻¹ * (Z₁ ω - Z₂ ω) - (d₁⁻¹ - d₂⁻¹) * Z₂ ω)]
  have hint1 : Integrable (fun ω ↦ 2 * (d₁⁻¹ ^ 2 * (Z₁ ω - Z₂ ω) ^ 2)) P :=
    (hZ_diff.integrable_sq.const_mul _).const_mul _
  have hint2 : Integrable (fun ω ↦ 2 * ((d₁⁻¹ - d₂⁻¹) ^ 2 * Z₂ ω ^ 2)) P :=
    (hZ₂.integrable_sq.const_mul _).const_mul _
  have hint12 : Integrable (fun ω ↦ 2 * (d₁⁻¹ ^ 2 * (Z₁ ω - Z₂ ω) ^ 2) +
      2 * ((d₁⁻¹ - d₂⁻¹) ^ 2 * Z₂ ω ^ 2)) P := hint1.add hint2
  have hd₁_sq_lb : (1 / 2 : ℝ) ≤ d₁ ^ 2 := by
    calc (1 / 2 : ℝ) = Real.sqrt (1 / 2) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      _ ≤ d₁ ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (1 / 2 : ℝ)]) hd₁
  have hinv_le : d₁⁻¹ ^ 2 ≤ 2 := by
    rw [inv_pow, inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have hterm1 : 2 * (d₁⁻¹ ^ 2 * ∫ ω, (Z₁ ω - Z₂ ω) ^ 2 ∂P) ≤ 32 * D := by
    have hnn : 0 ≤ ∫ ω, (Z₁ ω - Z₂ ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    calc 2 * (d₁⁻¹ ^ 2 * ∫ ω, (Z₁ ω - Z₂ ω) ^ 2 ∂P)
        ≤ 2 * (2 * (8 * D)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hinv_le hdiff hnn (by norm_num)) (by norm_num)
      _ = 32 * D := by ring
  have hdiff_inv : d₁⁻¹ - d₂⁻¹ = (d₂ ^ 2 - d₁ ^ 2) / (d₁ * d₂ * (d₁ + d₂)) := by
    have hsum_ne : d₁ + d₂ ≠ 0 := by linarith
    field_simp [hd₁_pos.ne', hd₂_pos.ne', hsum_ne]; ring
  have hden_lb : (1 / 2 : ℝ) ≤ (d₁ * d₂ * (d₁ + d₂)) ^ 2 := by
    have h3 : (1 / 2 : ℝ) ≤ d₁ * d₂ := by
      calc (1 / 2 : ℝ) = Real.sqrt (1 / 2) * Real.sqrt (1 / 2) :=
            (Real.mul_self_sqrt (by norm_num)).symm
        _ ≤ d₁ * d₂ := mul_le_mul hd₁ hd₂ (Real.sqrt_nonneg _) hd₁_pos.le
    have h4 : (2 : ℝ) ≤ (d₁ + d₂) ^ 2 := by
      have : 2 * Real.sqrt (1 / 2) ≤ d₁ + d₂ := by linarith
      calc (2 : ℝ) = (2 * Real.sqrt (1 / 2)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        _ ≤ (d₁ + d₂) ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (1 / 2 : ℝ)]) this
    rw [mul_pow]
    nlinarith [sq_nonneg (d₁ * d₂)]
  have hinv_diff_sq : (d₁⁻¹ - d₂⁻¹) ^ 2 ≤ 128 * D := by
    rw [hdiff_inv, div_pow]
    calc (d₂ ^ 2 - d₁ ^ 2) ^ 2 / (d₁ * d₂ * (d₁ + d₂)) ^ 2
        ≤ (64 * D) / (1 / 2) := div_le_div₀ (by positivity) hd_diff (by norm_num) hden_lb
      _ = 128 * D := by ring
  have hterm2 : 2 * ((d₁⁻¹ - d₂⁻¹) ^ 2 * ∫ ω, Z₂ ω ^ 2 ∂P) ≤ 1024 * D := by
    have hnn : 0 ≤ ∫ ω, Z₂ ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    calc 2 * ((d₁⁻¹ - d₂⁻¹) ^ 2 * ∫ ω, Z₂ ω ^ 2 ∂P)
        ≤ 2 * ((128 * D) * 4) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hinv_diff_sq hsq2 hnn (by positivity)) (by norm_num)
      _ = 1024 * D := by ring
  calc ∫ ω, (d₁⁻¹ * Z₁ ω - d₂⁻¹ * Z₂ ω) ^ 2 ∂P
      ≤ ∫ ω, (2 * (d₁⁻¹ ^ 2 * (Z₁ ω - Z₂ ω) ^ 2) + 2 * ((d₁⁻¹ - d₂⁻¹) ^ 2 * Z₂ ω ^ 2)) ∂P :=
        integral_mono hW_diff.integrable_sq hint12 hpt
    _ = 2 * (d₁⁻¹ ^ 2 * ∫ ω, (Z₁ ω - Z₂ ω) ^ 2 ∂P) +
        2 * ((d₁⁻¹ - d₂⁻¹) ^ 2 * ∫ ω, Z₂ ω ^ 2 ∂P) := by
        rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul,
          integral_const_mul, integral_const_mul]
    _ ≤ 2000 * D := by linarith

private lemma exp_neg_near_term_le {α S : ℝ} {k : ℕ} (hS : 0 < S)
    (hk : 4 ≤ α * (k : ℝ)) (m : ℕ) :
    Real.exp (-(1 / 8 : ℝ) * (((m : ℝ) + 1) * S) ^ α) ≤
      ((Nat.factorial k : ℝ) * (8 : ℝ) ^ k / S ^ (α * (k : ℝ))) * (((m : ℝ) + 1) ^ 2)⁻¹ := by
  set x : ℝ := (1 / 8 : ℝ) * (((m : ℝ) + 1) * S) ^ α
  have hx_pos : 0 < x := by positivity
  have hfact_le : x ^ k / (Nat.factorial k : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hx_pos.le k
  have hexp_le : Real.exp (-x) ≤ (Nat.factorial k : ℝ) / x ^ k := by
    rw [Real.exp_neg, le_div_iff₀ (pow_pos hx_pos k), inv_mul_eq_div,
      div_le_iff₀ (Real.exp_pos x)]
    have h1 := mul_le_mul_of_nonneg_right hfact_le
      (by positivity : (0 : ℝ) ≤ (Nat.factorial k : ℝ))
    have hne : (Nat.factorial k : ℝ) ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ hne] at h1
    linarith
  have hx_pow :
      x ^ k = ((8 : ℝ) ^ k)⁻¹ * (((m : ℝ) + 1) ^ (α * (k : ℝ)) * S ^ (α * (k : ℝ))) := by
    simp only [x, mul_pow, one_div, inv_pow,
      Real.mul_rpow (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1) hS.le,
      ← Real.rpow_natCast (_ ^ α) k, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1),
      ← Real.rpow_mul hS.le]
  have hm_ge : ((m : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1) ^ (α * (k : ℝ)) := by
    calc ((m : ℝ) + 1) ^ 2 = ((m : ℝ) + 1) ^ (2 : ℝ) := (Real.rpow_two _).symm
      _ ≤ ((m : ℝ) + 1) ^ (α * (k : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hx_lb : ((8 : ℝ) ^ k)⁻¹ * (((m : ℝ) + 1) ^ 2 * S ^ (α * (k : ℝ))) ≤ x ^ k := by
    rw [hx_pow]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hm_ge (Real.rpow_nonneg hS.le _)) (by positivity)
  calc Real.exp (-(1 / 8 : ℝ) * (((m : ℝ) + 1) * S) ^ α)
      = Real.exp (-x) := by simp only [x]; ring_nf
    _ ≤ (Nat.factorial k : ℝ) / x ^ k := hexp_le
    _ ≤ (Nat.factorial k : ℝ) /
          (((8 : ℝ) ^ k)⁻¹ * (((m : ℝ) + 1) ^ 2 * S ^ (α * (k : ℝ)))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hx_lb
    _ = ((Nat.factorial k : ℝ) * (8 : ℝ) ^ k / S ^ (α * (k : ℝ))) * (((m : ℝ) + 1) ^ 2)⁻¹ := by
          field_simp [show S ^ (α * (k : ℝ)) ≠ 0 by positivity,
            show ((m : ℝ) + 1) ^ 2 ≠ 0 by positivity,
            show (8 : ℝ) ^ k ≠ 0 by positivity]

end PrivateHelpers

section MainBounds

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}

private lemma pickands_pair_box_case_nondeg
    {α a₁ b₁ a₂ b₂ r_bound u : ℝ}
    (hY : IsCenteredStationaryGaussianProcess Y P ρ) (hρ_cont : Continuous ρ)
    (hα0 : 0 < α) (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (hr0 : 0 ≤ r_bound) (hu1 : 1 ≤ u)
    (hZ_mean : ∀ p : ℝ × ℝ, ∫ ω, (Y p.1 ω + Y p.2 ω) ∂P = 0)
    (hZ_sq : ∀ p : ℝ × ℝ, ∫ ω, (Y p.1 ω + Y p.2 ω) ^ 2 ∂P = 2 + 2 * ρ (p.2 - p.1))
    (hZ_sq_le4 : ∀ p : ℝ × ℝ, ∫ ω, (Y p.1 ω + Y p.2 ω) ^ 2 ∂P ≤ 4)
    (hZ_var : ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ∀ q ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂,
      ∫ ω, ((Y p.1 ω + Y p.2 ω) - (Y q.1 ω + Y q.2 ω)) ^ 2 ∂P ≤
        8 * (|p.1 - q.1| ^ α + |p.2 - q.2| ^ α))
    (hρ_diff_sq : ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ∀ q ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂,
      (ρ (p.2 - p.1) - ρ (q.2 - q.1)) ^ 2 ≤ 16 * (|p.1 - q.1| ^ α + |p.2 - q.2| ^ α))
    (hvar_lb : ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, (1 / 2 : ℝ) ≤ 2 + 2 * ρ (p.2 - p.1))
    (hsmall_box : 2000 * ((b₁ - a₁) ^ α + (b₂ - a₂) ^ α) ≤ (1 / 2) * (u ^ 2)⁻¹)
    (hρ_le : ∀ s ∈ Icc a₁ b₁, ∀ t ∈ Icc a₂ b₂, ρ (t - s) ≤ r_bound) :
    P.real {ω | u ≤ sSup ((Y · ω) '' Icc a₁ b₁) ∧
                u ≤ sSup ((Y · ω) '' Icc a₂ b₂)} ≤
      gaussianRectSupConst α 1 * gaussianQ (u * Real.sqrt (2 / (1 + r_bound))) := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  set R : Set (ℝ × ℝ) := Icc a₁ b₁ ×ˢ Icc a₂ b₂
  set Z : ℝ × ℝ → Ω → ℝ := fun p ω ↦ Y p.1 ω + Y p.2 ω
  have hZ_gp : IsGaussianProcess Z P := isGaussianProcess_add_pair hY.isGaussianProcess
  have hZ_cont : ∀ᵐ ω ∂P, ContinuousOn (fun p ↦ Z p ω) R :=
    hY.ae_continuous.mono fun ω hω ↦
      ((hω.comp continuous_fst).add (hω.comp continuous_snd)).continuousOn
  set d : ℝ × ℝ → ℝ := fun p ↦ Real.sqrt (2 + 2 * ρ (p.2 - p.1))
  set W : ℝ × ℝ → Ω → ℝ := fun p ω ↦ (d p)⁻¹ * Z p ω
  have hd_sq : ∀ p ∈ R, d p ^ 2 = 2 + 2 * ρ (p.2 - p.1) := fun p hp ↦
    Real.sq_sqrt (by linarith [hvar_lb p hp])
  have hd_pos : ∀ p ∈ R, 0 < d p := fun p hp ↦
    Real.sqrt_pos.mpr (by linarith [hvar_lb p hp])
  have hd_lb : ∀ p ∈ R, Real.sqrt (1 / 2) ≤ d p := fun p hp ↦
    Real.sqrt_le_sqrt (hvar_lb p hp)
  have hW_gp : IsGaussianProcess W P := hZ_gp.smul (fun p ↦ (d p)⁻¹)
  have hW_mean : ∀ p ∈ R, ∫ ω, W p ω ∂P = 0 := fun p _ ↦ by
    simp only [W, Z, integral_const_mul, hZ_mean p, mul_zero]
  have hW_cont : ∀ᵐ ω ∂P, ContinuousOn (fun p ↦ W p ω) R := by
    have hd_cont : Continuous d :=
      (continuous_const.add (continuous_const.mul
        (hρ_cont.comp (continuous_snd.sub continuous_fst)))).sqrt
    have hd_inv_cont : ContinuousOn (fun p ↦ (d p)⁻¹) R :=
      hd_cont.continuousOn.inv₀ fun p hp ↦ (hd_pos p hp).ne'
    exact hZ_cont.mono fun ω hω ↦ hd_inv_cont.mul hω
  have hW_unit : ∀ p ∈ R, ∫ ω, W p ω ^ 2 ∂P = 1 := fun p hp ↦ by
    simp only [W, Z, mul_pow, integral_const_mul, hZ_sq p, ← hd_sq p hp]
    have hne : d p ≠ 0 := (hd_pos p hp).ne'
    field_simp [hne]
  have hW_var : ∀ p ∈ R, ∀ q ∈ R,
      ∫ ω, (W p ω - W q ω) ^ 2 ∂P ≤ 2000 * (|p.1 - q.1| ^ α + |p.2 - q.2| ^ α) := by
    intro p hp q hq
    have hnum_ub : (d q ^ 2 - d p ^ 2) ^ 2 ≤ 64 * (|p.1 - q.1| ^ α + |p.2 - q.2| ^ α) := by
      rw [hd_sq q hq, hd_sq p hp,
        show (2 + 2 * ρ (q.2 - q.1)) - (2 + 2 * ρ (p.2 - p.1)) =
          -2 * (ρ (p.2 - p.1) - ρ (q.2 - q.1)) by ring, mul_pow]
      linarith [hρ_diff_sq p hp q hq]
    exact normalized_diff_integral_sq_le
      (hZ_gp.hasGaussianLaw_eval p).memLp_two (hZ_gp.hasGaussianLaw_eval q).memLp_two
      (hd_lb p hp) (hd_lb q hq)
      (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
      (hZ_var p hp q hq) (hZ_sq_le4 q) hnum_ub
  set σ_max : ℝ := 1 / (Real.sqrt 2 * u)
  have hσ_nn : 0 ≤ σ_max := by positivity
  have hσ_le : σ_max ≤ 1 := by
    simp only [σ_max]
    rw [div_le_one (by positivity)]
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    nlinarith
  have hsmall : 2000 * ((b₁ - a₁) ^ α + (b₂ - a₂) ^ α) ≤ σ_max ^ 2 := by
    have hσ_sq : σ_max ^ 2 = (1 / 2) * (u ^ 2)⁻¹ := by
      simp only [σ_max, div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rwa [hσ_sq]
  set u' : ℝ := u * Real.sqrt (2 / (1 + r_bound))
  have hu'_pos : 0 < u' := mul_pos hu_pos (Real.sqrt_pos.mpr (by positivity))
  have hu'_le : u' ≤ Real.sqrt 2 * u := by
    have h1 : 2 / (1 + r_bound) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h2 : Real.sqrt (2 / (1 + r_bound)) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt h1
    nlinarith
  have hu'σ : u' * σ_max ≤ 1 := by
    calc u' * σ_max ≤ (Real.sqrt 2 * u) * (1 / (Real.sqrt 2 * u)) :=
          mul_le_mul_of_nonneg_right hu'_le hσ_nn
      _ = 1 := mul_one_div_cancel (by positivity)
  have hW_tail := gaussian_rect_sup_tail_le_mul_gaussianQ hW_gp hab₁ hab₂
    (by norm_num : (0 : ℝ) < 2000) hα0 hW_mean hW_cont hW_unit hW_var
    hσ_nn hσ_le hsmall hu'_pos hu'σ
  have hsub :
      ∀ᵐ ω ∂P, ω ∈ {ω | u ≤ sSup ((Y · ω) '' Icc a₁ b₁) ∧
          u ≤ sSup ((Y · ω) '' Icc a₂ b₂)} →
        ω ∈ {ω | u' ≤ sSup ((fun p ↦ W p ω) '' R)} := by
    filter_upwards [hY.ae_continuous, hW_cont] with ω hω hωW ⟨h1, h2⟩
    obtain ⟨s, hs, hYs⟩ := exists_mem_Icc_ge_sSup_of_continuous hω hab₁.le h1
    obtain ⟨t, ht, hYt⟩ := exists_mem_Icc_ge_sSup_of_continuous hω hab₂.le h2
    have hst : (s, t) ∈ R := ⟨hs, ht⟩
    have hd_st_le : d (s, t) ≤ Real.sqrt (2 * (1 + r_bound)) :=
      Real.sqrt_le_sqrt (by linarith [hρ_le s hs t ht])
    have hW_ge : u' ≤ W (s, t) ω := by
      have h2u : 2 * u ≤ Z (s, t) ω := by simp only [Z]; linarith
      have hratio : 2 / Real.sqrt (2 * (1 + r_bound)) = Real.sqrt (2 / (1 + r_bound)) := by
        have hpos1 : 0 < 2 * (1 + r_bound) := by positivity
        have hsq1 : (2 / Real.sqrt (2 * (1 + r_bound))) ^ 2 = 2 / (1 + r_bound) := by
          rw [div_pow, Real.sq_sqrt hpos1.le]; field_simp [show 1 + r_bound ≠ 0 by linarith]
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 / Real.sqrt (2 * (1 + r_bound))), hsq1]
      have hinv_ge : (Real.sqrt (2 * (1 + r_bound)))⁻¹ ≤ (d (s, t))⁻¹ :=
        inv_anti₀ (hd_pos (s, t) hst) hd_st_le
      have hmul : (Real.sqrt (2 * (1 + r_bound)))⁻¹ * (2 * u) ≤ (d (s, t))⁻¹ * Z (s, t) ω :=
        mul_le_mul hinv_ge h2u (by positivity) (inv_nonneg.mpr (hd_pos (s, t) hst).le)
      calc u' = u * (2 / Real.sqrt (2 * (1 + r_bound))) := by rw [hratio]
        _ = (Real.sqrt (2 * (1 + r_bound)))⁻¹ * (2 * u) := by ring
        _ ≤ W (s, t) ω := hmul
    have hbdd : BddAbove ((fun p ↦ W p ω) '' R) :=
      ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hωW).bddAbove
    exact hW_ge.trans (le_csSup hbdd ⟨(s, t), hst, rfl⟩)
  exact (measureReal_mono_ae_of_isProb hsub).trans hW_tail

private lemma pickands_pair_box_case_deg
    {α a₁ b₁ a₂ b₂ r_bound u : ℝ}
    (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    (hα0 : 0 < α) (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (hr0 : 0 ≤ r_bound) (hu72 : 72 ≤ u)
    (hu_cα : 1 / Real.sqrt (dyadicChainingRate α) ≤ u)
    (hZ_mean : ∀ p : ℝ × ℝ, ∫ ω, (Y p.1 ω + Y p.2 ω) ∂P = 0)
    (hZ_p0_var : ∫ ω, (Y a₁ ω + Y a₂ ω) ^ 2 ∂P ≤ 1)
    (hZ_var : ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ∀ q ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂,
      ∫ ω, ((Y p.1 ω + Y p.2 ω) - (Y q.1 ω + Y q.2 ω)) ^ 2 ∂P ≤
        8 * (|p.1 - q.1| ^ α + |p.2 - q.2| ^ α))
    (hden_le : 8 * ((b₁ - a₁) ^ α + (b₂ - a₂) ^ α) ≤ (1 / 500 : ℝ) * (u ^ 2)⁻¹) :
    P.real {ω | u ≤ sSup ((Y · ω) '' Icc a₁ b₁) ∧
                u ≤ sSup ((Y · ω) '' Icc a₂ b₂)} ≤
      (1 + max 8 (Real.exp (8 / α))) * gaussianQ (u * Real.sqrt (2 / (1 + r_bound))) := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hu_pos : 0 < u := by linarith
  set R : Set (ℝ × ℝ) := Icc a₁ b₁ ×ˢ Icc a₂ b₂
  set Z : ℝ × ℝ → Ω → ℝ := fun p ω ↦ Y p.1 ω + Y p.2 ω
  set p₀ : ℝ × ℝ := (a₁, a₂)
  have hZ_gp : IsGaussianProcess Z P := isGaussianProcess_add_pair hY.isGaussianProcess
  have hZ_cont : ∀ᵐ ω ∂P, ContinuousOn (fun p ↦ Z p ω) R :=
    hY.ae_continuous.mono fun ω hω ↦
      ((hω.comp continuous_fst).add (hω.comp continuous_snd)).continuousOn
  have hterm1 : P.real {ω | (3 / 2 : ℝ) * u ≤ Z p₀ ω} ≤
      (1 / 2) * Real.exp (-(9 / 8 : ℝ) * u ^ 2) := by
    have h := gaussian_centered_upper_tail_le (hZ_gp.hasGaussianLaw_eval p₀) (hZ_mean p₀)
      (by positivity : 0 < (3 / 2 : ℝ) * u) hZ_p0_var
    exact h.trans_eq (by congr 2; ring)
  have hterm2 :
      P.real {ω | (1 / 2 : ℝ) * u ≤ sSup ((fun p ↦ |Z p ω - Z p₀ ω|) '' R)} ≤
        max 8 (Real.exp (8 / α)) * Real.exp (-(9 / 8 : ℝ) * u ^ 2) := by
    have hch := gaussian_sup_sub_corner_tail_2d hZ_gp hab₁ hab₂ (by norm_num : (0 : ℝ) < 8) hα0
      (fun p _ ↦ hZ_mean p) hZ_cont hZ_var (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * u)
    refine hch.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    set c_α : ℝ := dyadicChainingRate α
    have hcα_pos : 0 < c_α := dyadicChainingRate_pos hα0
    have hden_pos : 0 < 8 * ((b₁ - a₁) ^ α + (b₂ - a₂) ^ α) :=
      mul_pos (by norm_num) (add_pos (Real.rpow_pos_of_pos (sub_pos.mpr hab₁) α)
        (Real.rpow_pos_of_pos (sub_pos.mpr hab₂) α))
    have hcαu : 1 ≤ c_α * u ^ 2 := by
      have h1 : 1 ≤ u * Real.sqrt c_α := (div_le_iff₀ (Real.sqrt_pos.mpr hcα_pos)).mp hu_cα
      have h2 : (1 : ℝ) ^ 2 ≤ (u * Real.sqrt c_α) ^ 2 := sq_le_sq' (by linarith) h1
      rw [one_pow, mul_pow, Real.sq_sqrt hcα_pos.le, mul_comm] at h2
      exact h2
    have hdiv_ge : 500 * c_α * u ^ 2 ≤ c_α / (8 * ((b₁ - a₁) ^ α + (b₂ - a₂) ^ α)) := by
      calc 500 * c_α * u ^ 2 = c_α / ((1 / 500 : ℝ) * (u ^ 2)⁻¹) := by field_simp [hu_pos.ne']
        _ ≤ c_α / (8 * ((b₁ - a₁) ^ α + (b₂ - a₂) ^ α)) :=
            div_le_div_of_nonneg_left hcα_pos.le hden_pos hden_le
    have hexp_ge : (9 / 8 : ℝ) * u ^ 2 ≤
        (c_α / (8 * ((b₁ - a₁) ^ α + (b₂ - a₂) ^ α))) * ((1 / 2 : ℝ) * u) ^ 2 := by
      calc (9 / 8 : ℝ) * u ^ 2
          ≤ 125 * (c_α * u ^ 2) * u ^ 2 := by nlinarith
        _ = (500 * c_α * u ^ 2) * ((1 / 2 : ℝ) * u) ^ 2 := by ring
        _ ≤ (c_α / (8 * ((b₁ - a₁) ^ α + (b₂ - a₂) ^ α))) * ((1 / 2 : ℝ) * u) ^ 2 :=
              mul_le_mul_of_nonneg_right hdiv_ge (sq_nonneg _)
    linarith
  have hsub :
      ∀ᵐ ω ∂P, ω ∈ {ω | u ≤ sSup ((Y · ω) '' Icc a₁ b₁) ∧
          u ≤ sSup ((Y · ω) '' Icc a₂ b₂)} →
        ω ∈ {ω | (3 / 2 : ℝ) * u ≤ Z p₀ ω} ∪
          {ω | (1 / 2 : ℝ) * u ≤ sSup ((fun p ↦ |Z p ω - Z p₀ ω|) '' R)} := by
    filter_upwards [hY.ae_continuous, hZ_cont] with ω hω hωZ ⟨h1, h2⟩
    obtain ⟨s, hs, hYs⟩ := exists_mem_Icc_ge_sSup_of_continuous hω hab₁.le h1
    obtain ⟨t, ht, hYt⟩ := exists_mem_Icc_ge_sSup_of_continuous hω hab₂.le h2
    have h2u : 2 * u ≤ Z (s, t) ω := by simp only [Z]; linarith
    by_cases hz : (3 / 2 : ℝ) * u ≤ Z p₀ ω
    · exact Or.inl hz
    · refine Or.inr ?_
      have hdiff : (1 / 2 : ℝ) * u ≤ |Z (s, t) ω - Z p₀ ω| := by
        have : (1 / 2 : ℝ) * u ≤ Z (s, t) ω - Z p₀ ω := by linarith
        exact this.trans (le_abs_self _)
      have hcont_abs : ContinuousOn (fun p ↦ |Z p ω - Z p₀ ω|) R :=
        (hωZ.sub continuousOn_const).abs
      have hbdd : BddAbove ((fun p ↦ |Z p ω - Z p₀ ω|) '' R) :=
        ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hcont_abs).bddAbove
      exact hdiff.trans (le_csSup hbdd ⟨(s, t), ⟨hs, ht⟩, rfl⟩)
  have hmeas_le :
      P.real {ω | u ≤ sSup ((Y · ω) '' Icc a₁ b₁) ∧ u ≤ sSup ((Y · ω) '' Icc a₂ b₂)} ≤
        P.real {ω | (3 / 2 : ℝ) * u ≤ Z p₀ ω} +
          P.real {ω | (1 / 2 : ℝ) * u ≤ sSup ((fun p ↦ |Z p ω - Z p₀ ω|) '' R)} :=
    (measureReal_mono_ae_of_isProb hsub).trans (measureReal_union_le _ _)
  have hu'_le : u * Real.sqrt (2 / (1 + r_bound)) ≤ Real.sqrt 2 * u := by
    have h1 : 2 / (1 + r_bound) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h2 : Real.sqrt (2 / (1 + r_bound)) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt h1
    nlinarith
  have hexp_Q : Real.exp (-(9 / 8 : ℝ) * u ^ 2) ≤ gaussianQ (u * Real.sqrt (2 / (1 + r_bound))) :=
    (exp_neg_nine_eighths_le_gaussianQ_sqrt_two hu72).trans (antitone_gaussianQ hu'_le)
  calc P.real {ω | u ≤ sSup ((Y · ω) '' Icc a₁ b₁) ∧ u ≤ sSup ((Y · ω) '' Icc a₂ b₂)}
      ≤ (1 / 2) * Real.exp (-(9 / 8 : ℝ) * u ^ 2) +
          max 8 (Real.exp (8 / α)) * Real.exp (-(9 / 8 : ℝ) * u ^ 2) := by linarith
    _ ≤ (1 + max 8 (Real.exp (8 / α))) * Real.exp (-(9 / 8 : ℝ) * u ^ 2) := by
          linarith [Real.exp_nonneg (-(9 / 8 : ℝ) * u ^ 2)]
    _ ≤ (1 + max 8 (Real.exp (8 / α))) * gaussianQ (u * Real.sqrt (2 / (1 + r_bound))) :=
          mul_le_mul_of_nonneg_left hexp_Q (by positivity)

/-- **Core Pickands sub-rectangle normalized-sum bound**: for a centered unit-variance stationary
Gaussian process `Y` with local Hölder covariance upper bound `1 - ρ t ≤ 2 * |t| ^ α` on
`[-δ₁, δ₁]` (`0 < α ≤ 2`), there exist an explicit step size `h > 0`, constant `K > 0`, and
threshold `u₀ ≥ 1` (independent of the intervals and correlation ceiling) such that whenever two
intervals `[a₁, b₁]` and `[a₂, b₂]` of length at most `h * u ^ (-(2 / α))` satisfy
`ρ (t - s) ≤ r_bound < 1` (`0 ≤ r_bound`) on `[a₁, b₁] × [a₂, b₂]`, the joint exceedance
probability is bounded by `K * gaussianQ (u * sqrt (2 / (1 + r_bound)))`. -/
theorem pickands_pair_box_bound
    {α δ₁ : ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ) (hρ0 : ρ 0 = 1)
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hδ₁ : 0 < δ₁)
    (hloc_ub : ∀ t : ℝ, |t| ≤ δ₁ → 1 - ρ t ≤ 2 * |t| ^ α) :
    ∃ h > 0, ∃ K > 0, ∃ u₀ ≥ (1 : ℝ), ∀ (a₁ b₁ a₂ b₂ r_bound u : ℝ),
      a₁ < b₁ → a₂ < b₂ → 0 ≤ r_bound → r_bound < 1 → u₀ ≤ u →
      b₁ - a₁ ≤ h * u ^ (-(2 / α)) → b₂ - a₂ ≤ h * u ^ (-(2 / α)) →
      (∀ s ∈ Icc a₁ b₁, ∀ t ∈ Icc a₂ b₂, ρ (t - s) ≤ r_bound) →
      P.real {ω | u ≤ sSup ((Y · ω) '' Icc a₁ b₁) ∧
                  u ≤ sSup ((Y · ω) '' Icc a₂ b₂)} ≤
        K * gaussianQ (u * Real.sqrt (2 / (1 + r_bound))) := by
  have hρ_cont : Continuous ρ := continuous_cov_of_local_ub hY hρ0 hα0 hδ₁ hloc_ub
  set h : ℝ := min (1 / 2) ((1 / 8000 : ℝ) ^ (1 / α))
  have hh_pos : 0 < h := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hh_half : h ≤ 1 / 2 := min_le_left _ _
  have hh_pow : h ^ α ≤ 1 / 8000 := by
    calc h ^ α ≤ ((1 / 8000 : ℝ) ^ (1 / α)) ^ α :=
          Real.rpow_le_rpow hh_pos.le (min_le_right _ _) hα0.le
      _ = (1 / 8000 : ℝ) ^ ((1 / α) * α) := (Real.rpow_mul (by positivity) _ _).symm
      _ = 1 / 8000 := by rw [one_div_mul_cancel hα0.ne', Real.rpow_one]
  set K : ℝ := max (gaussianRectSupConst α 1) (1 + max 8 (Real.exp (8 / α)))
  have hK_pos : 0 < K :=
    lt_of_lt_of_le (gaussianRectSupConst_pos hα0 zero_le_one) (le_max_left _ _)
  set u₀ : ℝ := max 72 (max (δ₁ ^ (-(α / 2))) (1 / Real.sqrt (dyadicChainingRate α)))
  refine ⟨h, hh_pos, K, hK_pos, u₀, (by norm_num : (1 : ℝ) ≤ 72).trans (le_max_left _ _), ?_⟩
  intro a₁ b₁ a₂ b₂ r_bound u hab₁ hab₂ hr0 _hr1 hu hb₁ hb₂ hρ_le
  have hu72 : 72 ≤ u := (le_max_left _ _).trans hu
  have hu1 : 1 ≤ u := by linarith
  have hu_pos : 0 < u := by linarith
  have hu_δ : δ₁ ^ (-(α / 2)) ≤ u :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have hu_cα : 1 / Real.sqrt (dyadicChainingRate α) ≤ u :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hu)
  have hu_rpow_δ : u ^ (-(2 / α)) ≤ δ₁ := by
    have h1 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hδ₁ _) hu_δ
      (show -(2 / α) ≤ 0 by linarith [div_pos two_pos hα0])
    rwa [← Real.rpow_mul hδ₁.le,
      show -(α / 2) * -(2 / α) = 1 by field_simp [hα0.ne'], Real.rpow_one] at h1
  have hu_rpow_pow : (u ^ (-(2 / α))) ^ α = (u ^ 2)⁻¹ := by
    rw [← Real.rpow_mul hu_pos.le, show -(2 / α) * α = (-2 : ℝ) by field_simp [hα0.ne'],
      Real.rpow_neg hu_pos.le, Real.rpow_two]
  have h2hu_le_δ₁ : 2 * h * u ^ (-(2 / α)) ≤ δ₁ := by
    calc 2 * h * u ^ (-(2 / α)) ≤ 1 * u ^ (-(2 / α)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hu_pos.le _)
      _ = u ^ (-(2 / α)) := one_mul _
      _ ≤ δ₁ := hu_rpow_δ
  set R : Set (ℝ × ℝ) := Icc a₁ b₁ ×ˢ Icc a₂ b₂
  have hZ_gp := isGaussianProcess_add_pair hY.isGaussianProcess
  have hZ_mean : ∀ p : ℝ × ℝ, ∫ ω, (Y p.1 ω + Y p.2 ω) ∂P = 0 := fun p ↦ by
    rw [integral_add (hY.integrable_eval p.1) (hY.integrable_eval p.2),
      hY.integral_eval, hY.integral_eval, add_zero]
  have hZ_sq : ∀ p : ℝ × ℝ, ∫ ω, (Y p.1 ω + Y p.2 ω) ^ 2 ∂P = 2 + 2 * ρ (p.2 - p.1) := fun p ↦ by
    have hm1 := hY.memLp_eval p.1 (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    have hm2 := hY.memLp_eval p.2 (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    have hi1 : Integrable (fun ω ↦ Y p.1 ω ^ 2) P := hm1.integrable_sq
    have hi2 : Integrable (fun ω ↦ 2 * (Y p.1 ω * Y p.2 ω)) P :=
      (hm1.integrable_mul hm2).const_mul 2
    have hi12 : Integrable (fun ω ↦ Y p.1 ω ^ 2 + 2 * (Y p.1 ω * Y p.2 ω)) P := hi1.add hi2
    have hi3 : Integrable (fun ω ↦ Y p.2 ω ^ 2) P := hm2.integrable_sq
    rw [show (fun ω ↦ (Y p.1 ω + Y p.2 ω) ^ 2) =
        fun ω ↦ (Y p.1 ω ^ 2 + 2 * (Y p.1 ω * Y p.2 ω)) + Y p.2 ω ^ 2 by ext _; ring,
      integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul,
      hY.integral_sq_eval, hY.integral_sq_eval, hY.integral_mul_eval, hρ0,
      show p.1 - p.2 = -(p.2 - p.1) by ring, hY.cov_even]
    ring
  have hZ_sq_le4 : ∀ p : ℝ × ℝ, ∫ ω, (Y p.1 ω + Y p.2 ω) ^ 2 ∂P ≤ 4 := fun p ↦ by
    rw [hZ_sq p]
    have := hY.abs_cov_le_cov_zero (p.2 - p.1)
    rw [hρ0] at this
    linarith [(le_abs_self _).trans this]
  have hZ_var : ∀ p ∈ R, ∀ q ∈ R,
      ∫ ω, ((Y p.1 ω + Y p.2 ω) - (Y q.1 ω + Y q.2 ω)) ^ 2 ∂P ≤
        8 * (|p.1 - q.1| ^ α + |p.2 - q.2| ^ α) := by
    intro p hp q hq
    have hpq1 : |p.1 - q.1| ≤ δ₁ := by
      have : |p.1 - q.1| ≤ b₁ - a₁ := by
        rw [abs_le]; constructor <;> linarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2]
      linarith [this, hb₁, h2hu_le_δ₁, show 0 ≤ h * u ^ (-(2 / α)) by positivity]
    have hpq2 : |p.2 - q.2| ≤ δ₁ := by
      have : |p.2 - q.2| ≤ b₂ - a₂ := by
        rw [abs_le]; constructor <;> linarith [hp.2.1, hp.2.2, hq.2.1, hq.2.2]
      linarith [this, hb₂, h2hu_le_δ₁, show 0 ≤ h * u ^ (-(2 / α)) by positivity]
    have hm1 : MemLp (fun ω ↦ Y p.1 ω - Y q.1 ω) 2 P :=
      (hY.memLp_eval p.1 (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).sub
        (hY.memLp_eval q.1 (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
    have hm2 : MemLp (fun ω ↦ Y p.2 ω - Y q.2 ω) 2 P :=
      (hY.memLp_eval p.2 (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).sub
        (hY.memLp_eval q.2 (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
    have hpt : ∀ ω, ((Y p.1 ω + Y p.2 ω) - (Y q.1 ω + Y q.2 ω)) ^ 2 ≤
        2 * (Y p.1 ω - Y q.1 ω) ^ 2 + 2 * (Y p.2 ω - Y q.2 ω) ^ 2 := fun ω ↦ by
      nlinarith [sq_nonneg ((Y p.1 ω - Y q.1 ω) - (Y p.2 ω - Y q.2 ω))]
    have hint_lhs : Integrable (fun ω ↦ ((Y p.1 ω + Y p.2 ω) - (Y q.1 ω + Y q.2 ω)) ^ 2) P :=
      ((hZ_gp.hasGaussianLaw_eval p).memLp_two.sub
        (hZ_gp.hasGaussianLaw_eval q).memLp_two).integrable_sq
    have hint1 : Integrable (fun ω ↦ 2 * (Y p.1 ω - Y q.1 ω) ^ 2) P :=
      hm1.integrable_sq.const_mul 2
    have hint2 : Integrable (fun ω ↦ 2 * (Y p.2 ω - Y q.2 ω) ^ 2) P :=
      hm2.integrable_sq.const_mul 2
    have hint_rhs : Integrable
        (fun ω ↦ 2 * (Y p.1 ω - Y q.1 ω) ^ 2 + 2 * (Y p.2 ω - Y q.2 ω) ^ 2) P :=
      hint1.add hint2
    calc ∫ ω, ((Y p.1 ω + Y p.2 ω) - (Y q.1 ω + Y q.2 ω)) ^ 2 ∂P
        ≤ ∫ ω, (2 * (Y p.1 ω - Y q.1 ω) ^ 2 + 2 * (Y p.2 ω - Y q.2 ω) ^ 2) ∂P :=
          integral_mono hint_lhs hint_rhs hpt
      _ = 2 * (∫ ω, (Y p.1 ω - Y q.1 ω) ^ 2 ∂P) + 2 * (∫ ω, (Y p.2 ω - Y q.2 ω) ^ 2 ∂P) := by
          rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul]
      _ = 4 * (1 - ρ (p.1 - q.1)) + 4 * (1 - ρ (p.2 - q.2)) := by
          rw [hY.integral_sub_sq q.1 p.1, hY.integral_sub_sq q.2 p.2, hρ0]; ring
      _ ≤ 8 * (|p.1 - q.1| ^ α + |p.2 - q.2| ^ α) := by
          linarith [hloc_ub (p.1 - q.1) hpq1, hloc_ub (p.2 - q.2) hpq2]
  have hbox_rpow : (b₁ - a₁) ^ α + (b₂ - a₂) ^ α ≤ (1 / 4000 : ℝ) * (u ^ 2)⁻¹ := by
    have h1 : (b₁ - a₁) ^ α ≤ h ^ α * (u ^ 2)⁻¹ := by
      calc (b₁ - a₁) ^ α ≤ (h * u ^ (-(2 / α))) ^ α :=
            Real.rpow_le_rpow (sub_nonneg.mpr hab₁.le) hb₁ hα0.le
        _ = h ^ α * (u ^ (-(2 / α))) ^ α := Real.mul_rpow hh_pos.le (Real.rpow_nonneg hu_pos.le _)
        _ = h ^ α * (u ^ 2)⁻¹ := by rw [hu_rpow_pow]
    have h2 : (b₂ - a₂) ^ α ≤ h ^ α * (u ^ 2)⁻¹ := by
      calc (b₂ - a₂) ^ α ≤ (h * u ^ (-(2 / α))) ^ α :=
            Real.rpow_le_rpow (sub_nonneg.mpr hab₂.le) hb₂ hα0.le
        _ = h ^ α * (u ^ (-(2 / α))) ^ α := Real.mul_rpow hh_pos.le (Real.rpow_nonneg hu_pos.le _)
        _ = h ^ α * (u ^ 2)⁻¹ := by rw [hu_rpow_pow]
    have h3 : 2 * h ^ α * (u ^ 2)⁻¹ ≤ (1 / 4000 : ℝ) * (u ^ 2)⁻¹ := by
      have : 2 * h ^ α ≤ 1 / 4000 := by linarith
      exact mul_le_mul_of_nonneg_right this (by positivity)
    linarith
  by_cases hcase : -1 / 2 ≤ ρ (a₂ - a₁)
  · have hρ_diff_sq : ∀ p ∈ R, ∀ q ∈ R,
        (ρ (p.2 - p.1) - ρ (q.2 - q.1)) ^ 2 ≤ 16 * (|p.1 - q.1| ^ α + |p.2 - q.2| ^ α) := by
      intro p hp q hq
      have h1 : |p.1 - q.1| ≤ h * u ^ (-(2 / α)) := by
        have : |p.1 - q.1| ≤ b₁ - a₁ := by
          rw [abs_le]; constructor <;> linarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2]
        exact this.trans hb₁
      have h2 : |p.2 - q.2| ≤ h * u ^ (-(2 / α)) := by
        have : |p.2 - q.2| ≤ b₂ - a₂ := by
          rw [abs_le]; constructor <;> linarith [hp.2.1, hp.2.2, hq.2.1, hq.2.2]
        exact this.trans hb₂
      have hdiff_eq : (p.2 - p.1) - (q.2 - q.1) = (p.2 - q.2) + -(p.1 - q.1) := by ring
      have hdiff_le : |(p.2 - p.1) - (q.2 - q.1)| ≤ δ₁ := by
        calc |(p.2 - p.1) - (q.2 - q.1)|
            = |(p.2 - q.2) + -(p.1 - q.1)| := by rw [hdiff_eq]
          _ ≤ |p.2 - q.2| + |-(p.1 - q.1)| := abs_add_le _ _
          _ = |p.2 - q.2| + |p.1 - q.1| := by rw [abs_neg]
          _ ≤ 2 * h * u ^ (-(2 / α)) := by linarith
          _ ≤ δ₁ := h2hu_le_δ₁
      have hsq := hY.sq_cov_sub_le (p.2 - p.1) (q.2 - q.1)
      rw [hρ0, mul_one] at hsq
      have hub := hloc_ub _ hdiff_le
      have hrpow := abs_add_rpow_le hα0 hα2 (p.2 - q.2) (-(p.1 - q.1))
      rw [← hdiff_eq, abs_neg] at hrpow
      linarith
    have hvar_lb : ∀ p ∈ R, (1 / 2 : ℝ) ≤ 2 + 2 * ρ (p.2 - p.1) := by
      intro p hp
      have hp0 : (a₁, a₂) ∈ R := ⟨left_mem_Icc.mpr hab₁.le, left_mem_Icc.mpr hab₂.le⟩
      have hsq := hρ_diff_sq p hp (a₁, a₂) hp0
      have h1 : |p.1 - a₁| ^ α ≤ (b₁ - a₁) ^ α := by
        rw [abs_of_nonneg (sub_nonneg.mpr hp.1.1)]
        exact Real.rpow_le_rpow (sub_nonneg.mpr hp.1.1) (by linarith [hp.1.2]) hα0.le
      have h2 : |p.2 - a₂| ^ α ≤ (b₂ - a₂) ^ α := by
        rw [abs_of_nonneg (sub_nonneg.mpr hp.2.1)]
        exact Real.rpow_le_rpow (sub_nonneg.mpr hp.2.1) (by linarith [hp.2.2]) hα0.le
      have hu2_inv : (u ^ 2)⁻¹ ≤ 1 := by rw [inv_le_one₀ (by positivity)]; nlinarith
      have hsmall : (ρ (p.2 - p.1) - ρ (a₂ - a₁)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        calc (ρ (p.2 - p.1) - ρ (a₂ - a₁)) ^ 2
            ≤ 16 * ((b₁ - a₁) ^ α + (b₂ - a₂) ^ α) := by linarith
          _ ≤ 16 * ((1 / 4000 : ℝ) * (u ^ 2)⁻¹) := by linarith
          _ ≤ 16 * ((1 / 4000 : ℝ) * 1) := by linarith
          _ ≤ (1 / 4 : ℝ) ^ 2 := by norm_num
      have habs : |ρ (p.2 - p.1) - ρ (a₂ - a₁)| ≤ 1 / 4 := by
        nlinarith [sq_abs (ρ (p.2 - p.1) - ρ (a₂ - a₁)), abs_nonneg (ρ (p.2 - p.1) - ρ (a₂ - a₁))]
      linarith [(abs_le.mp habs).1]
    exact (pickands_pair_box_case_nondeg hY hρ_cont hα0 hab₁ hab₂ hr0 hu1 hZ_mean hZ_sq hZ_sq_le4
      hZ_var hρ_diff_sq hvar_lb (by linarith) hρ_le).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (gaussianQ_nonneg _))
  · push Not at hcase
    exact (pickands_pair_box_case_deg hY hα0 hab₁ hab₂ hr0 hu72 hu_cα hZ_mean
      (by rw [hZ_sq (a₁, a₂)]; linarith) hZ_var (by linarith)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (gaussianQ_nonneg _))

/-- **Pickands far-pair double-sum bound**: for a centered unit-variance stationary Gaussian
process `Y` with local covariance expansion `ρ t = 1 - |t| ^ α + o(|t| ^ α)` (`0 < α ≤ 2`),
there exist uniform constants `C > 0` and `u₀ ≥ 1` (independent of `S`, `a`, and `r_bound`)
bounding the joint exceedance probability on `[0, S u ^ (-2/α)]` and `[a, a + S u ^ (-2/α)]`
whenever `ρ (t - s) ≤ r_bound < 1` (`0 ≤ r_bound`) across the two blocks. -/
theorem pickands_double_sum_far_bound
    {α : ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ) (hρ0 : ρ 0 = 1)
    (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hloc : (fun t : ℝ ↦ ρ t - (1 - |t| ^ α)) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α)) :
    ∃ C > 0, ∃ u₀ ≥ (1 : ℝ), ∀ (S a r_bound u : ℝ),
      0 < S → 0 ≤ r_bound → r_bound < 1 → u₀ ≤ u →
      (∀ s ∈ Set.Icc 0 (S * u ^ (-(2 / α))),
       ∀ t ∈ Set.Icc a (a + S * u ^ (-(2 / α))), ρ (t - s) ≤ r_bound) →
      P.real {ω | u ≤ sSup ((Y · ω) '' Set.Icc 0 (S * u ^ (-(2 / α)))) ∧
                  u ≤ sSup ((Y · ω) '' Set.Icc a (a + S * u ^ (-(2 / α))))} ≤
        C * (S + 1) ^ 2 * gaussianQ (u * Real.sqrt (2 / (1 + r_bound))) := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  obtain ⟨δ₁, hδ₁, -, hloc_bounds⟩ := exists_local_bounds_of_isLittleO hloc
  obtain ⟨h, hh_pos, K, hK_pos, u₀, hu₀, hbox⟩ :=
    pickands_pair_box_bound hY hρ0 hα0 hα2 hδ₁ (fun t ht ↦ (hloc_bounds t ht).2)
  set C : ℝ := K * (max 1 (1 / h)) ^ 2
  have hC_pos : 0 < C :=
    mul_pos hK_pos (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
  refine ⟨C, hC_pos, u₀, hu₀, ?_⟩
  intro S a r_bound u hS hr0 hr1 hu hρ_le
  have hu_pos : 0 < u := lt_of_lt_of_le (by linarith) hu
  set Δ : ℝ := S * u ^ (-(2 / α))
  have hΔ_pos : 0 < Δ := mul_pos hS (Real.rpow_pos_of_pos hu_pos _)
  set N : ℕ := Nat.ceil (S / h)
  have hN_pos : 0 < N := Nat.ceil_pos.mpr (div_pos hS hh_pos)
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hstep_le : Δ / (N : ℝ) ≤ h * u ^ (-(2 / α)) := by
    have hS_le : S ≤ h * (N : ℝ) := by
      have := Nat.le_ceil (S / h)
      exact ((div_le_iff₀ hh_pos).mp this).trans_eq (mul_comm _ _)
    calc Δ / (N : ℝ) = (S / (N : ℝ)) * u ^ (-(2 / α)) := by simp only [Δ]; ring
      _ ≤ h * u ^ (-(2 / α)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hu_pos.le _)
            exact (div_le_iff₀ hN_real_pos).mpr hS_le
  have hN_le : (N : ℝ) ≤ max 1 (1 / h) * (S + 1) := by
    have hceil : (N : ℝ) < S / h + 1 := Nat.ceil_lt_add_one (div_nonneg hS.le hh_pos.le)
    have h1 : S / h ≤ max 1 (1 / h) * S := by
      rw [div_eq_mul_inv, mul_comm, ← one_div]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hS.le
    have h2 : (1 : ℝ) ≤ max 1 (1 / h) * 1 := by simp
    linarith
  set I : Fin N → Set ℝ := fun i ↦ Icc ((i : ℝ) * (Δ / N)) (((i : ℝ) + 1) * (Δ / N))
  set J : Fin N → Set ℝ := fun j ↦ Icc (a + (j : ℝ) * (Δ / N)) (a + ((j : ℝ) + 1) * (Δ / N))
  have hI_sub : ∀ i : Fin N, I i ⊆ Icc 0 Δ := fun i x ⟨h1, h2⟩ ↦ by
    have hi_le : ((i : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    refine ⟨le_trans (by positivity) h1, h2.trans ?_⟩
    calc ((i : ℝ) + 1) * (Δ / N) ≤ (N : ℝ) * (Δ / N) :=
          mul_le_mul_of_nonneg_right hi_le (by positivity)
      _ = Δ := mul_div_cancel₀ Δ hN_real_pos.ne'
  have hJ_sub : ∀ j : Fin N, J j ⊆ Icc a (a + Δ) := fun j x ⟨h1, h2⟩ ↦ by
    have hj_le : ((j : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    refine ⟨by linarith [show (0 : ℝ) ≤ (j : ℝ) * (Δ / N) by positivity], h2.trans ?_⟩
    have : ((j : ℝ) + 1) * (Δ / N) ≤ Δ := by
      calc ((j : ℝ) + 1) * (Δ / N) ≤ (N : ℝ) * (Δ / N) :=
            mul_le_mul_of_nonneg_right hj_le (by positivity)
        _ = Δ := mul_div_cancel₀ Δ hN_real_pos.ne'
    linarith
  have hcover_I : Icc 0 Δ ⊆ ⋃ i : Fin N, I i := by
    have h := Icc_subset_iUnion_grid 0 hΔ_pos hN_pos
    simp only [zero_add] at h
    exact h
  have hcover_J : Icc a (a + Δ) ⊆ ⋃ j : Fin N, J j :=
    Icc_subset_iUnion_grid a hΔ_pos hN_pos
  set E : Fin N × Fin N → Set Ω := fun p ↦
    {ω | u ≤ sSup ((Y · ω) '' I p.1) ∧ u ≤ sSup ((Y · ω) '' J p.2)}
  have hsub :
      ∀ᵐ ω ∂P, ω ∈ {ω | u ≤ sSup ((Y · ω) '' Icc 0 Δ) ∧
          u ≤ sSup ((Y · ω) '' Icc a (a + Δ))} →
        ω ∈ ⋃ p : Fin N × Fin N, E p := by
    filter_upwards [hY.ae_continuous] with ω hω ⟨h1, h2⟩
    obtain ⟨s, hs, hYs⟩ := exists_mem_Icc_ge_sSup_of_continuous hω hΔ_pos.le h1
    obtain ⟨t, ht, hYt⟩ := exists_mem_Icc_ge_sSup_of_continuous hω (by linarith) h2
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover_I hs)
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover_J ht)
    refine mem_iUnion.mpr ⟨(i, j), ?_, ?_⟩
    · have hbdd : BddAbove ((Y · ω) '' I i) :=
        (isCompact_Icc.image_of_continuousOn hω.continuousOn).bddAbove
      exact hYs.trans (le_csSup hbdd ⟨s, hi, rfl⟩)
    · have hbdd : BddAbove ((Y · ω) '' J j) :=
        (isCompact_Icc.image_of_continuousOn hω.continuousOn).bddAbove
      exact hYt.trans (le_csSup hbdd ⟨t, hj, rfl⟩)
  have hunion :
      P.real {ω | u ≤ sSup ((Y · ω) '' Icc 0 Δ) ∧ u ≤ sSup ((Y · ω) '' Icc a (a + Δ))} ≤
        ∑ p : Fin N × Fin N, P.real (E p) :=
    (measureReal_mono_ae_of_isProb hsub).trans (measureReal_iUnion_fintype_le E)
  have hterm : ∀ p : Fin N × Fin N,
      P.real (E p) ≤ K * gaussianQ (u * Real.sqrt (2 / (1 + r_bound))) := fun ⟨i, j⟩ ↦ by
    have hlen : 0 < Δ / (N : ℝ) := div_pos hΔ_pos hN_real_pos
    exact hbox ((i : ℝ) * (Δ / N)) (((i : ℝ) + 1) * (Δ / N))
      (a + (j : ℝ) * (Δ / N)) (a + ((j : ℝ) + 1) * (Δ / N)) r_bound u
      (by linarith) (by linarith) hr0 hr1 hu
      (by linarith) (by linarith)
      (fun s hs t ht ↦ hρ_le s (hI_sub i hs) t (hJ_sub j ht))
  calc P.real {ω | u ≤ sSup ((Y · ω) '' Icc 0 Δ) ∧ u ≤ sSup ((Y · ω) '' Icc a (a + Δ))}
      ≤ ∑ p : Fin N × Fin N, P.real (E p) := hunion
    _ ≤ ∑ _p : Fin N × Fin N, K * gaussianQ (u * Real.sqrt (2 / (1 + r_bound))) :=
          Finset.sum_le_sum fun p _ ↦ hterm p
    _ = ((N : ℝ) ^ 2) * (K * gaussianQ (u * Real.sqrt (2 / (1 + r_bound)))) := by
          simp [sq]
    _ ≤ ((max 1 (1 / h) * (S + 1)) ^ 2) *
          (K * gaussianQ (u * Real.sqrt (2 / (1 + r_bound)))) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hK_pos.le (gaussianQ_nonneg _))
          exact pow_le_pow_left₀ (by positivity) hN_le 2
    _ = C * (S + 1) ^ 2 * gaussianQ (u * Real.sqrt (2 / (1 + r_bound))) := by
          simp only [C]; ring

/-- **Pickands near non-adjacent pair double-sum bound**: for a centered unit-variance stationary
Gaussian process `Y` with local covariance expansion `ρ t = 1 - |t| ^ α + o(|t| ^ α)`
(`0 < α ≤ 2`), there exist `δ₀ > 0`, `C > 0`, and `u₀ ≥ 1` such that for every `S > 0`,
`u ≥ u₀`, and `k ≥ 2` with `(k + 1) * S * u ^ (-(2 / α)) ≤ δ₀`, the joint exceedance
probability on `[0, S u ^ (-2/α)]` and `[k S u ^ (-2/α), (k + 1) S u ^ (-2/α)]` is bounded by
`C * (S + 1) ^ 2 * exp (-(1 / 8) * ((k - 1) * S) ^ α) * gaussianQ u`. -/
theorem pickands_double_sum_near_bound
    {α : ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ) (hρ0 : ρ 0 = 1)
    (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hloc : (fun t : ℝ ↦ ρ t - (1 - |t| ^ α)) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α)) :
    ∃ δ₀ > 0, ∃ C > 0, ∃ u₀ ≥ (1 : ℝ), ∀ (S u : ℝ) (k : ℕ),
      0 < S → u₀ ≤ u → 2 ≤ k → ((k : ℝ) + 1) * S * u ^ (-(2 / α)) ≤ δ₀ →
      P.real {ω | u ≤ sSup ((Y · ω) '' Set.Icc 0 (S * u ^ (-(2 / α)))) ∧
                  u ≤ sSup ((Y · ω) '' Set.Icc ((k : ℝ) * S * u ^ (-(2 / α)))
                    (((k : ℝ) + 1) * S * u ^ (-(2 / α))))} ≤
        C * (S + 1) ^ 2 * Real.exp (-(1 / 8 : ℝ) * (((k : ℝ) - 1) * S) ^ α) * gaussianQ u := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le1, hloc_bounds⟩ := exists_local_bounds_of_isLittleO hloc
  obtain ⟨C₁, hC₁_pos, u₀, hu₀, hfar⟩ := pickands_double_sum_far_bound hY hρ0 hα0 hα2 hloc
  refine ⟨δ₀, hδ₀_pos, 2 * C₁, by positivity, u₀, hu₀, ?_⟩
  intro S u k hS hu hk hsmall
  have hu1 : 1 ≤ u := hu₀.trans hu
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  set Δ : ℝ := S * u ^ (-(2 / α))
  have hΔ_pos : 0 < Δ := mul_pos hS (Real.rpow_pos_of_pos hu_pos _)
  set A : ℝ := (((k : ℝ) - 1) * S) ^ α
  have hA_pos : 0 < A := Real.rpow_pos_of_pos (mul_pos hk1_pos hS) α
  have hA_div_eq : (((k : ℝ) - 1) * Δ) ^ α = A / u ^ 2 := by
    rw [show ((k : ℝ) - 1) * Δ = (((k : ℝ) - 1) * S) * u ^ (-(2 / α)) by simp only [Δ]; ring,
      Real.mul_rpow (mul_pos hk1_pos hS).le (Real.rpow_nonneg hu_pos.le _),
      ← Real.rpow_mul hu_pos.le, show -(2 / α) * α = (-2 : ℝ) by field_simp [hα0.ne'],
      Real.rpow_neg hu_pos.le, Real.rpow_two, div_eq_mul_inv]
  have hA_le_u2 : A ≤ u ^ 2 := by
    have h1 : ((k : ℝ) - 1) * Δ ≤ 1 := by
      have : ((k : ℝ) - 1) * Δ ≤ ((k : ℝ) + 1) * Δ := by nlinarith
      exact this.trans (by simpa [Δ, mul_assoc] using hsmall.trans hδ₀_le1)
    have h2 : (((k : ℝ) - 1) * Δ) ^ α ≤ 1 := by
      calc (((k : ℝ) - 1) * Δ) ^ α ≤ (1 : ℝ) ^ α :=
            Real.rpow_le_rpow (by positivity) h1 hα0.le
        _ = 1 := Real.one_rpow α
    rw [hA_div_eq, div_le_one (by positivity)] at h2
    exact h2
  set r_bound : ℝ := max 0 (1 - (1 / 2 : ℝ) * (A / u ^ 2))
  have hr0 : 0 ≤ r_bound := le_max_left _ _
  have hr1 : r_bound < 1 :=
    max_lt zero_lt_one (by linarith [div_pos hA_pos (sq_pos_of_pos hu_pos)])
  have hρ_le : ∀ s ∈ Icc 0 Δ, ∀ t ∈ Icc ((k : ℝ) * Δ) ((k : ℝ) * Δ + Δ),
      ρ (t - s) ≤ r_bound := by
    intro s hs t ht
    have hts_lo : ((k : ℝ) - 1) * Δ ≤ t - s := by linarith [hs.2, ht.1]
    have hts_hi : t - s ≤ δ₀ := by
      have : ((k : ℝ) + 1) * Δ ≤ δ₀ := by simpa [Δ, mul_assoc] using hsmall
      linarith [hs.1, ht.2]
    have hts_pos : 0 < t - s := lt_of_lt_of_le (mul_pos hk1_pos hΔ_pos) hts_lo
    have hlb := (hloc_bounds (t - s) (by rw [abs_of_pos hts_pos]; exact hts_hi)).1
    rw [abs_of_pos hts_pos] at hlb
    have hrpow_le : A / u ^ 2 ≤ (t - s) ^ α := by
      rw [← hA_div_eq]
      exact Real.rpow_le_rpow (by positivity) hts_lo hα0.le
    exact (by linarith : ρ (t - s) ≤ 1 - (1 / 2 : ℝ) * (A / u ^ 2)).trans (le_max_right _ _)
  have hfar_app := hfar S ((k : ℝ) * Δ) r_bound u hS hr0 hr1 hu hρ_le
  have hinterval_eq : (k : ℝ) * Δ + Δ = ((k : ℝ) + 1) * S * u ^ (-(2 / α)) := by
    simp only [Δ]; ring
  rw [hinterval_eq] at hfar_app
  set v : ℝ := u * Real.sqrt (2 / (1 + r_bound))
  have huv : u ≤ v := by
    have h1 : (1 : ℝ) ≤ 2 / (1 + r_bound) := by rw [le_div_iff₀ (by linarith)]; linarith
    have h2 : (1 : ℝ) ≤ Real.sqrt (2 / (1 + r_bound)) := Real.one_le_sqrt.mpr h1
    nlinarith
  have hv_sq : v ^ 2 = u ^ 2 * (2 / (1 + r_bound)) := by
    simp only [v, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / (1 + r_bound))]
  have hexp_gap : (1 / 8 : ℝ) * A ≤ (v ^ 2 - u ^ 2) / 2 := by
    have hgap_eq : (v ^ 2 - u ^ 2) / 2 = u ^ 2 * (1 - r_bound) / (2 * (1 + r_bound)) := by
      rw [hv_sq]; field_simp [show (1 + r_bound) ≠ 0 by linarith]; ring
    rw [hgap_eq]
    by_cases hpos_r : 0 ≤ 1 - (1 / 2 : ℝ) * (A / u ^ 2)
    · have hr_eq : r_bound = 1 - (1 / 2 : ℝ) * (A / u ^ 2) := max_eq_right hpos_r
      have h1r_le2 : 1 + r_bound ≤ 2 := by linarith
      have hnum : u ^ 2 * (1 - r_bound) = (1 / 2 : ℝ) * A := by
        rw [hr_eq]; field_simp [hu_pos.ne']; ring
      rw [hnum]
      calc (1 / 8 : ℝ) * A = ((1 / 2 : ℝ) * A) / (2 * 2) := by ring
        _ ≤ ((1 / 2 : ℝ) * A) / (2 * (1 + r_bound)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    · push Not at hpos_r
      have hr_eq : r_bound = 0 := max_eq_left hpos_r.le
      rw [hr_eq]; ring_nf; linarith
  have hQ_le : gaussianQ v ≤ 2 * Real.exp (-(1 / 8 : ℝ) * A) * gaussianQ u := by
    refine (gaussianQ_le_two_mul_exp_mul_gaussianQ hu1 huv).trans ?_
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
      (gaussianQ_nonneg u)
  calc P.real {ω | u ≤ sSup ((Y · ω) '' Set.Icc 0 (S * u ^ (-(2 / α)))) ∧
            u ≤ sSup ((Y · ω) '' Set.Icc ((k : ℝ) * S * u ^ (-(2 / α)))
              (((k : ℝ) + 1) * S * u ^ (-(2 / α))))}
      ≤ C₁ * (S + 1) ^ 2 * gaussianQ v := by
          simpa only [Δ, mul_assoc] using hfar_app
    _ ≤ C₁ * (S + 1) ^ 2 * (2 * Real.exp (-(1 / 8 : ℝ) * A) * gaussianQ u) :=
          mul_le_mul_of_nonneg_left hQ_le (by positivity)
    _ = 2 * C₁ * (S + 1) ^ 2 * Real.exp (-(1 / 8 : ℝ) * (((k : ℝ) - 1) * S) ^ α) *
          gaussianQ u := by
          simp only [A]; ring

end MainBounds

section NearDoubleSumSeries

/-- Summability of the Pickands near-pair stretched-exponential tail series for every `α > 0`
and `S > 0`. -/
theorem summable_exp_near_double_bound {α S : ℝ} (hα : 0 < α) (hS : 0 < S) :
    Summable (fun m : ℕ ↦ Real.exp (-(1 / 8 : ℝ) * (((m : ℝ) + 1) * S) ^ α)) := by
  set k : ℕ := Nat.ceil (4 / α)
  have hk_ge : 4 ≤ α * (k : ℝ) :=
    ((div_le_iff₀ hα).mp (Nat.le_ceil (4 / α))).trans_eq (mul_comm _ _)
  have hinv_sq : Summable (fun m : ℕ ↦ (((m : ℝ) + 1) ^ 2)⁻¹) := by
    have h := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective
      Nat.succ_injective
    simpa [Function.comp_def, Nat.cast_succ] using h
  exact Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _)
    (fun m ↦ exp_neg_near_term_le hS hk_ge m)
    (hinv_sq.mul_left (((Nat.factorial k : ℝ) * (8 : ℝ) ^ k) / S ^ (α * (k : ℝ))))

/-- Vanishing of the Pickands near-pair double-sum factor as the block length `S → ∞`:
`((S + 1) ^ 2 / S) * ∑' m : ℕ, exp (-(1 / 8) * ((m + 1) * S) ^ α) → 0` for every `α > 0`. -/
theorem tendsto_sum_near_double_bound {α : ℝ} (hα : 0 < α) :
    Tendsto
      (fun S : ℝ ↦
        ((S + 1) ^ 2 / S) * ∑' m : ℕ, Real.exp (-(1 / 8 : ℝ) * (((m : ℝ) + 1) * S) ^ α))
      atTop (𝓝 0) := by
  set k : ℕ := Nat.ceil (4 / α)
  have hk_ge : 4 ≤ α * (k : ℝ) :=
    ((div_le_iff₀ hα).mp (Nat.le_ceil (4 / α))).trans_eq (mul_comm _ _)
  have hinv_sq : Summable (fun m : ℕ ↦ (((m : ℝ) + 1) ^ 2)⁻¹) := by
    have h := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective
      Nat.succ_injective
    simpa [Function.comp_def, Nat.cast_succ] using h
  set C : ℝ := 4 * ((Nat.factorial k : ℝ) * (8 : ℝ) ^ k) * ∑' m : ℕ, (((m : ℝ) + 1) ^ 2)⁻¹
  have hupper : Tendsto (fun S : ℝ ↦ C / S ^ 3) atTop (𝓝 0) := by
    have hpow : Tendsto (fun S : ℝ ↦ S ^ 3) atTop atTop := tendsto_pow_atTop (by norm_num)
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hpow).const_mul C
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with S hS
    exact mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ Real.exp_nonneg _)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with S hS
    have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS
    have hS_pow : S ^ 4 ≤ S ^ (α * (k : ℝ)) := by
      calc S ^ 4 = S ^ (4 : ℝ) := (Real.rpow_natCast S 4).symm
        _ ≤ S ^ (α * (k : ℝ)) := Real.rpow_le_rpow_of_exponent_le hS hk_ge
    have hterm : ∀ m : ℕ,
        Real.exp (-(1 / 8 : ℝ) * (((m : ℝ) + 1) * S) ^ α) ≤
          ((Nat.factorial k : ℝ) * (8 : ℝ) ^ k / S ^ 4) * (((m : ℝ) + 1) ^ 2)⁻¹ := fun m ↦
      (exp_neg_near_term_le hS_pos hk_ge m).trans
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hS_pow) (by positivity))
    have hsum_le :
        ∑' m : ℕ, Real.exp (-(1 / 8 : ℝ) * (((m : ℝ) + 1) * S) ^ α) ≤
          ((Nat.factorial k : ℝ) * (8 : ℝ) ^ k / S ^ 4) * ∑' m : ℕ, (((m : ℝ) + 1) ^ 2)⁻¹ := by
      rw [← tsum_mul_left]
      exact (summable_exp_near_double_bound hα hS_pos).tsum_le_tsum hterm (hinv_sq.mul_left _)
    have hpre : (S + 1) ^ 2 / S ≤ 4 * S := by
      rw [div_le_iff₀ hS_pos]; nlinarith
    calc ((S + 1) ^ 2 / S) * ∑' m : ℕ, Real.exp (-(1 / 8 : ℝ) * (((m : ℝ) + 1) * S) ^ α)
        ≤ (4 * S) * (((Nat.factorial k : ℝ) * (8 : ℝ) ^ k / S ^ 4) *
            ∑' m : ℕ, (((m : ℝ) + 1) ^ 2)⁻¹) :=
          mul_le_mul hpre hsum_le (tsum_nonneg fun _ ↦ Real.exp_nonneg _) (by positivity)
      _ = C / S ^ 3 := by simp only [C]; field_simp [hS_pos.ne']

end NearDoubleSumSeries

section OrnsteinUhlenbeckWitness

/-- Concrete witness instantiating both `pickands_double_sum_far_bound` and
`pickands_double_sum_near_bound` on the stationary Ornstein–Uhlenbeck process (`α = 1`,
`ρ(t) = exp (-|t|)`). -/
theorem exists_ornsteinUhlenbeck_pickands_double_sum_bounds :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (U : ℝ → Ω → ℝ),
      IsCenteredStationaryGaussianProcess U P (fun t ↦ Real.exp (-|t|)) ∧
      (∃ C > 0, ∃ u₀ ≥ (1 : ℝ), ∀ (S a r_bound u : ℝ),
        0 < S → 0 ≤ r_bound → r_bound < 1 → u₀ ≤ u →
        (∀ s ∈ Set.Icc 0 (S * u ^ (-(2 / (1 : ℝ)))),
         ∀ t ∈ Set.Icc a (a + S * u ^ (-(2 / (1 : ℝ)))), Real.exp (-|t - s|) ≤ r_bound) →
        P.real {ω | u ≤ sSup ((U · ω) '' Set.Icc 0 (S * u ^ (-(2 / (1 : ℝ))))) ∧
                    u ≤ sSup ((U · ω) '' Set.Icc a (a + S * u ^ (-(2 / (1 : ℝ)))))} ≤
          C * (S + 1) ^ 2 * gaussianQ (u * Real.sqrt (2 / (1 + r_bound)))) ∧
      (∃ δ₀ > 0, ∃ C > 0, ∃ u₀ ≥ (1 : ℝ), ∀ (S u : ℝ) (k : ℕ),
        0 < S → u₀ ≤ u → 2 ≤ k → ((k : ℝ) + 1) * S * u ^ (-(2 / (1 : ℝ))) ≤ δ₀ →
        P.real {ω | u ≤ sSup ((U · ω) '' Set.Icc 0 (S * u ^ (-(2 / (1 : ℝ))))) ∧
                    u ≤ sSup ((U · ω) '' Set.Icc ((k : ℝ) * S * u ^ (-(2 / (1 : ℝ))))
                      (((k : ℝ) + 1) * S * u ^ (-(2 / (1 : ℝ)))))} ≤
          C * (S + 1) ^ 2 * Real.exp (-(1 / 8 : ℝ) * (((k : ℝ) - 1) * S) ^ (1 : ℝ)) *
            gaussianQ u) := by
  obtain ⟨Ω, mΩ, P, hP, U, hU, -⟩ := exists_stationaryOrnsteinUhlenbeck
  have hρ0 : (fun t : ℝ ↦ Real.exp (-|t|)) 0 = 1 := by simp
  have hloc :
      (fun t : ℝ ↦ Real.exp (-|t|) - (1 - |t| ^ (1 : ℝ))) =o[𝓝 0]
        (fun t : ℝ ↦ |t| ^ (1 : ℝ)) := by
    simpa only [Real.rpow_one] using ornsteinUhlenbeck_local_cov
  exact ⟨Ω, mΩ, P, hP, U, hU,
    pickands_double_sum_far_bound hU hρ0 zero_lt_one (by norm_num) hloc,
    pickands_double_sum_near_bound hU hρ0 zero_lt_one (by norm_num) hloc⟩

end OrnsteinUhlenbeckWitness

end ProbabilityTheory
