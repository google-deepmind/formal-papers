module

public import PaperLib.Combinatorics.Analytic.SingularityTransfer

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Analytic.IntervalIntegral

/-!
# Uniform Algebraic Singularity Coefficient Extraction

Analytic engine behind uniform algebraic singularity transfer for bivariate generating functions
with a moving simple zero:
1. Star-shaped holomorphic logarithm (`Complex.holomorphicLogOnBall`) and simple-zero factorization
   (`Complex.simpleZeroQuotient`) on `Metric.ball 0 R`.
2. Uniform `O(1 / n)` Cauchy-product coefficient extraction
   (`Combinatorics.Analytic.exists_norm_cauchyProd_multichoose_sub_le`,
   `Combinatorics.Analytic.exists_norm_add_cauchyProd_multichoose_sub_le`,
   `Combinatorics.Analytic.exists_norm_taylorCoeff_add_cpow_sub_le`).
3. Simple-zero holomorphic log multiplier (`Combinatorics.Analytic.simpleZeroLogFactor`), joint
   analyticity, uniform ratio extraction
   (`Combinatorics.Analytic.uniform_algebraic_singularity_ratio`,
   `Combinatorics.Analytic.uniform_algebraic_singularity_ratio_of_analytic`), and concrete witness
   (`Combinatorics.Analytic.exists_uniform_algebraic_singularity_ratio_witness`).

## Main declarations

- `Complex.holomorphicLogOnBall`, `Complex.exp_holomorphicLogOnBall`,
  `Complex.continuousOn_holomorphicLogOnBall`, `Complex.differentiableOn_holomorphicLogOnBall`,
  `Complex.analyticOnNhd_holomorphicLogOnBall`: radial holomorphic logarithm on `Metric.ball 0 R`.
- `Complex.simpleZeroQuotient`, `Complex.one_sub_div_mul_simpleZeroQuotient`,
  `Complex.differentiableOn_simpleZeroQuotient`, `Complex.simpleZeroQuotient_ne_zero`,
  `Complex.simpleZeroQuotient_eq_neg_mul_integral`,
  `Complex.analyticOnNhd_cexp_neg_mul_holomorphicLogOnBall`,
  `Complex.exp_holomorphicLogOnBall_simpleZeroQuotient_self`,
  `Complex.cexp_neg_mul_holomorphicLogOnBall_self`: removable-singularity quotient and holomorphic
  branch evaluation at a simple zero `ρ ≠ 0`.
- `Combinatorics.Analytic.exists_norm_cauchyProd_multichoose_sub_le`,
  `Combinatorics.Analytic.exists_norm_add_cauchyProd_multichoose_sub_le`,
  `Combinatorics.Analytic.exists_norm_taylorCoeff_add_cpow_sub_le`: uniform `O(1 / n)` coefficient
  extraction for perturbed algebraic singularities.
- `Combinatorics.Analytic.simpleZeroLogFactor`,
  `Combinatorics.Analytic.analyticOnNhd_simpleZeroQuotient_prod`,
  `Combinatorics.Analytic.analyticOnNhd_holomorphicLogOnBall_prod`,
  `Combinatorics.Analytic.analyticOnNhd_simpleZeroLogFactor_prod`,
  `Combinatorics.Analytic.analyticOnNhd_eval_simpleZero_log_factor`,
  `Combinatorics.Analytic.uniform_algebraic_singularity_ratio`,
  `Combinatorics.Analytic.uniform_algebraic_singularity_ratio_of_analytic`,
  `Combinatorics.Analytic.exists_uniform_algebraic_singularity_ratio_witness`:
  bivariate analyticity, uniform ratio extraction, and active witness.

## References

* Bernhard Gittenberger, Zbigniew Gołębiewski, *On the number of lambda terms with prescribed
  size of their De Bruijn representation*, arXiv:1509.06139 (2015) (source licensed under CC BY
  4.0).
-/

public section

open Filter Asymptotics
open scoped Nat Topology Asymptotics ENNReal

/-! ### Star-shaped holomorphic logarithm and simple-zero factorization -/

namespace Complex

/-- Explicit radial holomorphic logarithm on a disk centered at `0` taking value `L₀` at `0`. -/
@[expose]
noncomputable def holomorphicLogOnBall (Q : ℂ → ℂ) (L₀ z : ℂ) : ℂ :=
  L₀ + ∫ t in (0 : ℝ)..1, z * deriv Q ((t : ℂ) * z) / Q ((t : ℂ) * z)

/-- Unfolding formula for `Complex.holomorphicLogOnBall`. -/
theorem holomorphicLogOnBall_def (Q : ℂ → ℂ) (L₀ z : ℂ) :
    holomorphicLogOnBall Q L₀ z =
      L₀ + ∫ t in (0 : ℝ)..1, z * deriv Q ((t : ℂ) * z) / Q ((t : ℂ) * z) := rfl

@[simp, grind =]
theorem holomorphicLogOnBall_zero (Q : ℂ → ℂ) (L₀ : ℂ) :
    holomorphicLogOnBall Q L₀ 0 = L₀ := by simp [holomorphicLogOnBall]

private theorem norm_ofReal_mul_lt_of_mem_ball {z : ℂ} {R : ℝ} (hz : z ∈ Metric.ball 0 R)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (t : ℂ) * z ∈ Metric.ball 0 R := by
  rw [Metric.mem_ball, dist_zero_right] at hz ⊢
  calc ‖(t : ℂ) * z‖ = t * ‖z‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
    _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg z)
    _ < R := by simpa using hz

/-- Exponential inversion of `Complex.holomorphicLogOnBall` on `Metric.ball 0 R`. -/
theorem exp_holomorphicLogOnBall {Q : ℂ → ℂ} {L₀ : ℂ} {R : ℝ}
    (hQ_diff : DifferentiableOn ℂ Q (Metric.ball 0 R))
    (hQ_ne : ∀ z ∈ Metric.ball 0 R, Q z ≠ 0) (hL₀ : Complex.exp L₀ = Q 0)
    {z : ℂ} (hz : z ∈ Metric.ball 0 R) :
    Complex.exp (holomorphicLogOnBall Q L₀ z) = Q z := by
  by_cases hz0 : z = 0
  · subst hz0; simpa using hL₀
  have hR : 0 < R := (norm_nonneg z).trans_lt (by simpa using hz)
  have hdQ_cont := (hQ_diff.analyticOnNhd Metric.isOpen_ball).deriv.continuousOn
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hz_norm : ‖z‖ < R := by simpa using hz
  obtain ⟨δ, hδ0, hδR⟩ : ∃ δ : ℝ, 0 < δ ∧ (1 + δ) * ‖z‖ < R :=
    ⟨(R - ‖z‖) / (2 * ‖z‖), by positivity, by
      nlinarith [div_mul_cancel₀ (R - ‖z‖) (by positivity : (2 * ‖z‖) ≠ 0)]⟩
  let I : Set ℝ := Set.Ioo (-δ) (1 + δ)
  have hI_mem : ∀ t ∈ I, (t : ℂ) * z ∈ Metric.ball 0 R := fun t ht ↦ by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_lt_mul_of_pos_right (abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩) hnorm_pos).trans hδR
  let integrand : ℝ → ℂ := fun t ↦ z * deriv Q ((t : ℂ) * z) / Q ((t : ℂ) * z)
  have hint_cont : ContinuousOn integrand I :=
    ((continuousOn_const.mul (hdQ_cont.comp
      (Complex.continuous_ofReal.mul continuous_const).continuousOn hI_mem)).div
      (hQ_diff.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
        hI_mem)) fun t ht ↦ hQ_ne _ (hI_mem t ht)
  let γ : ℝ → ℂ := fun t ↦ L₀ + ∫ s in (0 : ℝ)..t, integrand s
  let psi : ℝ → ℂ := fun t ↦ Complex.exp (-γ t) * Q ((t : ℂ) * z)
  have hpsi_deriv : ∀ t ∈ I, HasDerivAt psi 0 t := fun t ht ↦ by
    have hsub : Set.uIcc 0 t ⊆ I := fun s hs ↦ by
      rcases Set.mem_uIcc.mp hs with h | h <;>
        exact ⟨by linarith [h.1, hδ0, ht.1], by linarith [h.2, hδ0, ht.2]⟩
    have hγ : HasDerivAt γ (integrand t) t := by
      simpa [γ] using (intervalIntegral.integral_hasDerivAt_right
        ((hint_cont.mono hsub).intervalIntegrable)
        (hint_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht)
        (hint_cont.continuousAt (isOpen_Ioo.mem_nhds ht))).const_add L₀
    have hQz : HasDerivAt (fun s : ℝ ↦ Q ((s : ℂ) * z)) (deriv Q ((t : ℂ) * z) * z) t :=
      (hQ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hI_mem t ht))).hasDerivAt.comp t
        (by simpa using (Complex.ofRealCLM.hasDerivAt).mul_const z)
    have hzero : Complex.exp (-γ t) * -integrand t * Q ((t : ℂ) * z) +
        Complex.exp (-γ t) * (deriv Q ((t : ℂ) * z) * z) = 0 := by
      simp only [integrand, mul_neg, neg_mul, neg_add_eq_zero]
      rw [mul_assoc (Complex.exp (-γ t)), div_mul_cancel₀ _ (hQ_ne _ (hI_mem t ht))]; ring
    exact hzero ▸ (hγ.neg.cexp.mul hQz)
  have hpsi_const : psi 1 - psi 0 = 0 := by
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hpsi_deriv t (by
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact ⟨by linarith [ht.1, hδ0], by linarith [ht.2, hδ0]⟩)) intervalIntegrable_const).symm
  have hpsi0 : psi 0 = 1 := by
    simp [psi, γ, Complex.exp_neg, hL₀, hQ_ne 0 (Metric.mem_ball_self hR)]
  have hpsi1 : Complex.exp (-holomorphicLogOnBall Q L₀ z) * Q z = 1 := by
    simpa [psi, γ, holomorphicLogOnBall] using (sub_eq_zero.mp hpsi_const).trans hpsi0
  rw [Complex.exp_neg] at hpsi1; exact (inv_mul_eq_one₀ (Complex.exp_ne_zero _)).mp hpsi1

/-- Continuity of `Complex.holomorphicLogOnBall Q L₀` on `Metric.ball 0 R`. -/
theorem continuousOn_holomorphicLogOnBall {Q : ℂ → ℂ} {L₀ : ℂ} {R : ℝ}
    (hQ_diff : DifferentiableOn ℂ Q (Metric.ball 0 R))
    (hQ_ne : ∀ z ∈ Metric.ball 0 R, Q z ≠ 0) :
    ContinuousOn (holomorphicLogOnBall Q L₀) (Metric.ball 0 R) := by
  have hdQ_cont := (hQ_diff.analyticOnNhd Metric.isOpen_ball).deriv.continuousOn
  rw [continuousOn_iff_continuous_domRestrict]
  let proj := Set.projIcc (0 : ℝ) 1 zero_le_one
  let F : Metric.ball (0 : ℂ) R → ℝ → ℂ := fun z t ↦
    (z : ℂ) * deriv Q (((proj t : ℝ) : ℂ) * (z : ℂ)) / Q (((proj t : ℝ) : ℂ) * (z : ℂ))
  have hF_mem : ∀ p : Metric.ball (0 : ℂ) R × ℝ,
      (((proj p.2 : ℝ) : ℂ) * (p.1 : ℂ)) ∈ Metric.ball 0 R := fun p ↦
    norm_ofReal_mul_lt_of_mem_ball p.1.property (proj p.2).property.1 (proj p.2).property.2
  have hF_cont : Continuous F.uncurry := by
    have hmap : Continuous (fun p : Metric.ball (0 : ℂ) R × ℝ ↦
        (((proj p.2 : ℝ) : ℂ) * (p.1 : ℂ))) :=
      (Complex.continuous_ofReal.comp (continuous_subtypeVal.comp
        (continuous_projIcc.comp continuous_snd))).mul (continuous_subtypeVal.comp continuous_fst)
    exact ((continuous_subtypeVal.comp continuous_fst).mul
      (hdQ_cont.comp_continuous hmap hF_mem)).div
      (hQ_diff.continuousOn.comp_continuous hmap hF_mem) fun p ↦ hQ_ne _ (hF_mem p)
  have hint_cont : Continuous (fun z : Metric.ball (0 : ℂ) R ↦
      L₀ + ∫ t in (0 : ℝ)..1, F z t) :=
    continuous_const.add
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_cont 0 1)
  refine hint_cont.congr fun z ↦ ?_
  dsimp only [Set.domRestrict_apply, holomorphicLogOnBall]; congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht; simp [F, proj, Set.projIcc_of_mem zero_le_one ht]

/-- Complex differentiability of `Complex.holomorphicLogOnBall Q L₀` on `Metric.ball 0 R`. -/
theorem differentiableOn_holomorphicLogOnBall {Q : ℂ → ℂ} {L₀ : ℂ} {R : ℝ}
    (hQ_diff : DifferentiableOn ℂ Q (Metric.ball 0 R))
    (hQ_ne : ∀ z ∈ Metric.ball 0 R, Q z ≠ 0) (hL₀ : Complex.exp L₀ = Q 0) :
    DifferentiableOn ℂ (holomorphicLogOnBall Q L₀) (Metric.ball 0 R) := by
  have hL_cont := continuousOn_holomorphicLogOnBall (L₀ := L₀) hQ_diff hQ_ne
  intro z₀ hz₀; set L := holomorphicLogOnBall Q L₀
  have hstrip : ∀ᶠ z in 𝓝 z₀, |(L z - L z₀).im| < Real.pi :=
    ((continuous_abs.comp Complex.continuous_im).continuousAt.comp
      ((hL_cont.continuousAt (Metric.isOpen_ball.mem_nhds hz₀)).sub continuousAt_const))
      (Iio_mem_nhds (by simpa [L] using Real.pi_pos))
  have hev_eq : L =ᶠ[𝓝 z₀] fun z ↦ L z₀ + Complex.log (Q z / Q z₀) := by
    filter_upwards [hstrip, Metric.isOpen_ball.mem_nhds hz₀] with z hz_im hzB
    have h_abs := abs_lt.mp hz_im
    have hexp_sub : Complex.exp (L z - L z₀) = Q z / Q z₀ := by
      rw [Complex.exp_sub, exp_holomorphicLogOnBall hQ_diff hQ_ne hL₀ hzB,
        exp_holomorphicLogOnBall hQ_diff hQ_ne hL₀ hz₀]
    rw [← hexp_sub, Complex.log_exp h_abs.1 h_abs.2.le]; ring
  have hdiv_slit : Q z₀ / Q z₀ ∈ Complex.slitPlane := by
    rw [div_self (hQ_ne z₀ hz₀)]; exact Complex.one_mem_slitPlane
  exact ((((hQ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz₀)).div_const (Q z₀)).clog
    hdiv_slit).const_add (L z₀) |>.congr_of_eventuallyEq hev_eq).differentiableWithinAt

/-- Analyticity of `Complex.holomorphicLogOnBall Q L₀` on `Metric.ball 0 R`. -/
theorem analyticOnNhd_holomorphicLogOnBall {Q : ℂ → ℂ} {L₀ : ℂ} {R : ℝ}
    (hQ_diff : DifferentiableOn ℂ Q (Metric.ball 0 R))
    (hQ_ne : ∀ z ∈ Metric.ball 0 R, Q z ≠ 0) (hL₀ : Complex.exp L₀ = Q 0) :
    AnalyticOnNhd ℂ (holomorphicLogOnBall Q L₀) (Metric.ball 0 R) :=
  (differentiableOn_holomorphicLogOnBall hQ_diff hQ_ne hL₀).analyticOnNhd Metric.isOpen_ball

/-- Removable-singularity quotient factoring out a simple zero of `C` at `ρ ≠ 0`. -/
@[expose]
noncomputable def simpleZeroQuotient (C : ℂ → ℂ) (ρ z : ℂ) : ℂ :=
  if z = ρ then -ρ * deriv C ρ else C z / (1 - z / ρ)

/-- Unfolding formula for `Complex.simpleZeroQuotient`. -/
theorem simpleZeroQuotient_def (C : ℂ → ℂ) (ρ z : ℂ) :
    simpleZeroQuotient C ρ z = if z = ρ then -ρ * deriv C ρ else C z / (1 - z / ρ) := rfl

@[simp, grind =]
theorem simpleZeroQuotient_self (C : ℂ → ℂ) (ρ : ℂ) :
    simpleZeroQuotient C ρ ρ = -ρ * deriv C ρ := by simp [simpleZeroQuotient]

@[grind =]
theorem simpleZeroQuotient_of_ne {C : ℂ → ℂ} {ρ z : ℂ} (hz : z ≠ ρ) :
    simpleZeroQuotient C ρ z = C z / (1 - z / ρ) := by simp [simpleZeroQuotient, hz]

@[simp, grind =]
theorem simpleZeroQuotient_zero {C : ℂ → ℂ} {ρ : ℂ} (hρ : ρ ≠ 0) :
    simpleZeroQuotient C ρ 0 = C 0 := by
  rw [simpleZeroQuotient_of_ne hρ.symm, zero_div, sub_zero, div_one]

/-- Exact factorization `C z = (1 - z / ρ) * simpleZeroQuotient C ρ z`. -/
theorem one_sub_div_mul_simpleZeroQuotient {C : ℂ → ℂ} {ρ z : ℂ} (hρ : ρ ≠ 0) (hCρ : C ρ = 0) :
    (1 - z / ρ) * simpleZeroQuotient C ρ z = C z := by
  by_cases hz : z = ρ
  · subst hz; simp [div_self hρ, hCρ]
  · rw [simpleZeroQuotient_of_ne hz]
    exact mul_div_cancel₀ _ fun h0 ↦ hz ((div_eq_one_iff_eq hρ).mp (sub_eq_zero.mp h0).symm)

private theorem simpleZeroQuotient_eq_neg_mul_dslope {C : ℂ → ℂ} {ρ : ℂ}
    (hρ : ρ ≠ 0) (hCρ : C ρ = 0) (z : ℂ) : simpleZeroQuotient C ρ z = -ρ * dslope C ρ z := by
  by_cases hz : z = ρ
  · subst hz; simp
  · rw [simpleZeroQuotient_of_ne hz, dslope_of_ne _ hz, slope_def_field, hCρ, sub_zero]
    have hsub : z - ρ ≠ 0 := sub_ne_zero.mpr hz
    have hsub' : 1 - z / ρ ≠ 0 := fun h0 ↦ hz ((div_eq_one_iff_eq hρ).mp (sub_eq_zero.mp h0).symm)
    field_simp; ring

/-- Holomorphy of `Complex.simpleZeroQuotient C ρ` on `Metric.ball 0 R`. -/
theorem differentiableOn_simpleZeroQuotient {C : ℂ → ℂ} {R : ℝ} {ρ : ℂ}
    (hC : DifferentiableOn ℂ C (Metric.ball 0 R)) (hρ_ball : ρ ∈ Metric.ball 0 R)
    (hρ : ρ ≠ 0) (hCρ : C ρ = 0) :
    DifferentiableOn ℂ (simpleZeroQuotient C ρ) (Metric.ball 0 R) :=
  (((differentiableOn_dslope (Metric.isOpen_ball.mem_nhds hρ_ball)).mpr hC).const_mul (-ρ)).congr
    fun z _ ↦ simpleZeroQuotient_eq_neg_mul_dslope hρ hCρ z

/-- Nonvanishing of `Complex.simpleZeroQuotient C ρ` on `Metric.ball 0 R`. -/
theorem simpleZeroQuotient_ne_zero {C : ℂ → ℂ} {R : ℝ} {ρ : ℂ} (hρ : ρ ≠ 0)
    (hCρ' : deriv C ρ ≠ 0) (huniq : ∀ z ∈ Metric.ball 0 R, C z = 0 → z = ρ)
    {z : ℂ} (hz : z ∈ Metric.ball 0 R) : simpleZeroQuotient C ρ z ≠ 0 := by
  by_cases hzp : z = ρ
  · subst hzp; simp [hρ, hCρ']
  · rw [simpleZeroQuotient_of_ne hzp]
    exact div_ne_zero (fun h0 ↦ hzp (huniq z hz h0))
      fun h0 ↦ hzp ((div_eq_one_iff_eq hρ).mp (sub_eq_zero.mp h0).symm)

/-- Integral representation of `Complex.simpleZeroQuotient C ρ` on `Metric.ball 0 R`. -/
theorem simpleZeroQuotient_eq_neg_mul_integral {C : ℂ → ℂ} {R : ℝ} {ρ : ℂ}
    (hC : DifferentiableOn ℂ C (Metric.ball 0 R)) (hρ_ball : ρ ∈ Metric.ball 0 R)
    (hρ : ρ ≠ 0) (hCρ : C ρ = 0) {z : ℂ} (hz : z ∈ Metric.ball 0 R) :
    simpleZeroQuotient C ρ z = -ρ * ∫ t in (0 : ℝ)..1, deriv C (ρ + (t : ℂ) * (z - ρ)) := by
  by_cases hzp : z = ρ
  · subst hzp; simp
  have hdC_cont := (hC.analyticOnNhd Metric.isOpen_ball).deriv.continuousOn
  have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ρ + (t : ℂ) * (z - ρ) ∈ Metric.ball 0 R := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    simpa [Complex.real_smul] using (convex_ball (0 : ℂ) R).add_smul_sub_mem hρ_ball hz ht
  have hFTC : ∫ t in (0 : ℝ)..1, deriv C (ρ + (t : ℂ) * (z - ρ)) * (z - ρ) = C z - C ρ := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ C (ρ + (t : ℂ) * (z - ρ)))
      (f' := fun t : ℝ ↦ deriv C (ρ + (t : ℂ) * (z - ρ)) * (z - ρ))
      (fun t ht ↦ (hC.differentiableAt (Metric.isOpen_ball.mem_nhds
        (hseg t ht))).hasDerivAt.comp t
        (by simpa using ((Complex.ofRealCLM.hasDerivAt).mul_const (z - ρ)).const_add ρ))
      (((hdC_cont.comp (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const)).continuousOn hseg).mul
        (continuousOn_const (c := z - ρ))).intervalIntegrable)
  rw [intervalIntegral.integral_mul_const, hCρ, sub_zero] at hFTC
  rw [simpleZeroQuotient_of_ne hzp]
  have hsub : z - ρ ≠ 0 := sub_ne_zero.mpr hzp
  have hsub' : 1 - z / ρ ≠ 0 := fun h0 ↦ hzp ((div_eq_one_iff_eq hρ).mp (sub_eq_zero.mp h0).symm)
  rw [(eq_div_iff hsub).mpr hFTC]; field_simp; ring

/-- Holomorphy of `z ↦ Complex.exp (-κ * holomorphicLogOnBall (simpleZeroQuotient C ρ) L₀ z)`. -/
theorem analyticOnNhd_cexp_neg_mul_holomorphicLogOnBall {C : ℂ → ℂ} {R : ℝ} {ρ L₀ : ℂ}
    (hC : DifferentiableOn ℂ C (Metric.ball 0 R)) (hρ_ball : ρ ∈ Metric.ball 0 R)
    (hρ : ρ ≠ 0) (hCρ : C ρ = 0) (hCρ' : deriv C ρ ≠ 0)
    (huniq : ∀ z ∈ Metric.ball 0 R, C z = 0 → z = ρ) (hL₀ : Complex.exp L₀ = C 0) (κ : ℂ) :
    AnalyticOnNhd ℂ
      (fun z ↦ Complex.exp (-κ * holomorphicLogOnBall (simpleZeroQuotient C ρ) L₀ z))
      (Metric.ball 0 R) := fun z hz ↦
  (analyticAt_const.neg.mul (analyticOnNhd_holomorphicLogOnBall
    (differentiableOn_simpleZeroQuotient hC hρ_ball hρ hCρ)
    (fun w hw ↦ simpleZeroQuotient_ne_zero hρ hCρ' huniq hw)
    (by simpa [simpleZeroQuotient_zero hρ] using hL₀) z hz)).cexp

/-- Value of the simple-zero log branch at `ρ`: `Complex.exp (L ρ) = -ρ * deriv C ρ`. -/
theorem exp_holomorphicLogOnBall_simpleZeroQuotient_self {C : ℂ → ℂ} {R : ℝ} {ρ L₀ : ℂ}
    (hC : DifferentiableOn ℂ C (Metric.ball 0 R)) (hρ_ball : ρ ∈ Metric.ball 0 R)
    (hρ : ρ ≠ 0) (hCρ : C ρ = 0) (hCρ' : deriv C ρ ≠ 0)
    (huniq : ∀ z ∈ Metric.ball 0 R, C z = 0 → z = ρ) (hL₀ : Complex.exp L₀ = C 0) :
    Complex.exp (holomorphicLogOnBall (simpleZeroQuotient C ρ) L₀ ρ) = -ρ * deriv C ρ := by
  simpa [simpleZeroQuotient_self] using exp_holomorphicLogOnBall
    (differentiableOn_simpleZeroQuotient hC hρ_ball hρ hCρ)
    (fun z hz ↦ simpleZeroQuotient_ne_zero hρ hCρ' huniq hz)
    (by simpa [simpleZeroQuotient_zero hρ] using hL₀) hρ_ball

/-- Branch evaluation of `Complex.exp (-κ * L ρ)` against `(-ρ * deriv C ρ) ^ (-κ)`. -/
theorem cexp_neg_mul_holomorphicLogOnBall_self {C : ℂ → ℂ} {R : ℝ} {ρ L₀ : ℂ}
    (hC : DifferentiableOn ℂ C (Metric.ball 0 R)) (hρ_ball : ρ ∈ Metric.ball 0 R)
    (hρ : ρ ≠ 0) (hCρ : C ρ = 0) (hCρ' : deriv C ρ ≠ 0)
    (huniq : ∀ z ∈ Metric.ball 0 R, C z = 0 → z = ρ) (hL₀ : Complex.exp L₀ = C 0) (κ : ℂ) :
    ∃ k : ℤ,
      Complex.exp (-κ * holomorphicLogOnBall (simpleZeroQuotient C ρ) L₀ ρ) =
        (-ρ * deriv C ρ) ^ (-κ) * Complex.exp (-κ * (2 * Real.pi * Complex.I * k)) := by
  have hexp := exp_holomorphicLogOnBall_simpleZeroQuotient_self hC hρ_ball hρ hCρ hCρ' huniq hL₀
  have hne : -ρ * deriv C ρ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hρ) hCρ'
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hexp.trans (Complex.exp_log hne).symm)
  refine ⟨k, ?_⟩
  rw [hk, mul_add, Complex.exp_add, Complex.cpow_def_of_ne_zero hne,
    mul_comm (-κ) (Complex.log (-ρ * deriv C ρ))]
  congr 2; ring

end Complex

/-! ### Uniform Cauchy-product singularity extraction -/

namespace Combinatorics.Analytic

private theorem multichoose_ne_zero {κ : ℂ} (hκ : ∀ k : ℕ, κ ≠ -(k : ℂ)) (n : ℕ) :
    Ring.multichoose κ n ≠ 0 := by
  rw [Ring.multichoose_eq_prod_range_div_factorial]
  exact div_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ hj ↦ hκ j (eq_neg_of_add_eq_zero_left hj))
    (Nat.cast_ne_zero.mpr n.factorial_ne_zero)

private theorem multichoose_sub_div_multichoose {κ : ℂ} (hκ : ∀ k : ℕ, κ ≠ -(k : ℂ)) (m n : ℕ) :
    Ring.multichoose κ (n - m) / Ring.multichoose κ n =
      ∏ k ∈ Finset.Ico (n - m) n, ((k : ℂ) + 1) / (κ + (k : ℂ)) := by
  rw [Ring.multichoose_eq_prod_range_div_factorial, Ring.multichoose_eq_prod_range_div_factorial]
  have hfac : ∀ k : ℕ, (k ! : ℂ) = ∏ j ∈ Finset.range k, ((j : ℂ) + 1) := fun k ↦ by
    rw [← Finset.prod_range_add_one_eq_factorial]; push_cast; rfl
  have h1 : (∏ j ∈ Finset.range (n - m), (κ + (j : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ hj ↦ hκ j (eq_neg_of_add_eq_zero_left hj)
  have h2 : (∏ j ∈ Finset.Ico (n - m) n, (κ + (j : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ hj ↦ hκ j (eq_neg_of_add_eq_zero_left hj)
  have h3 : (∏ j ∈ Finset.range (n - m), ((j : ℂ) + 1)) ≠ 0 := by
    rw [← hfac (n - m)]; exact Nat.cast_ne_zero.mpr (n - m).factorial_ne_zero
  rw [hfac n, hfac (n - m),
    ← Finset.prod_range_mul_prod_Ico (fun j ↦ κ + (j : ℂ)) (Nat.sub_le n m),
    ← Finset.prod_range_mul_prod_Ico (fun j ↦ (j : ℂ) + 1) (Nat.sub_le n m),
    Finset.prod_div_distrib]; field_simp

private theorem norm_prod_one_add_sub_one_le {ι : Type*} (s : Finset ι) (z : ι → ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hz : ∀ i ∈ s, ‖z i‖ ≤ δ) :
    ‖(∏ i ∈ s, (1 + z i)) - 1‖ ≤ (1 + δ) ^ s.card - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hza := hz a (Finset.mem_insert_self a s)
    have h1za : ‖1 + z a‖ ≤ 1 + δ := (norm_add_le 1 _).trans (by simp only [norm_one]; linarith)
    calc ‖(1 + z a) * (∏ i ∈ s, (1 + z i)) - 1‖
        = ‖(1 + z a) * ((∏ i ∈ s, (1 + z i)) - 1) + z a‖ := by congr 1; ring
      _ ≤ ‖1 + z a‖ * ‖(∏ i ∈ s, (1 + z i)) - 1‖ + ‖z a‖ :=
          (norm_add_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ (1 + δ) * ((1 + δ) ^ s.card - 1) + δ :=
          add_le_add (mul_le_mul h1za (ih fun i hi ↦ hz i (Finset.mem_insert_of_mem hi))
            (norm_nonneg _) (by linarith)) hza
      _ = (1 + δ) ^ (s.card + 1) - 1 := by rw [pow_succ']; ring

private theorem one_add_pow_sub_one_le {δ : ℝ} (hδ : 0 ≤ δ) (m : ℕ) :
    (1 + δ) ^ m - 1 ≤ (m : ℝ) * δ * (1 + δ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc (1 + δ) ^ (m + 1) - 1 = (1 + δ) * ((1 + δ) ^ m - 1) + δ := by rw [pow_succ']; ring
      _ ≤ (1 + δ) * ((m : ℝ) * δ * (1 + δ) ^ m) + δ * (1 + δ) ^ (m + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left ih (by linarith))
            (le_mul_of_one_le_right hδ (one_le_pow₀ (by linarith)))
      _ = ((m + 1 : ℕ) : ℝ) * δ * (1 + δ) ^ (m + 1) := by rw [pow_succ']; push_cast; ring

private theorem prod_Ico_succ_div_telescope (a n : ℕ) (ha : 1 ≤ a) (han : a ≤ n) :
    ∏ k ∈ Finset.Ico a n, (((k : ℝ) + 1) / (k : ℝ)) = (n : ℝ) / (a : ℝ) := by
  induction n, han using Nat.le_induction with
  | base => simp [div_self (Nat.cast_ne_zero.mpr (by omega) : (a : ℝ) ≠ 0)]
  | succ n hle ih =>
    rw [Finset.prod_Ico_succ_top hle, ih]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp

private theorem exists_norm_multichoose_sub_div_multichoose_le
    {κ : ℂ} (hκ : ∀ k : ℕ, κ ≠ -(k : ℂ)) :
    ∃ (B_κ : ℝ) (K K₀ : ℕ), 1 ≤ B_κ ∧ 1 ≤ K₀ ∧
      (∀ {n m : ℕ}, 1 ≤ n →
        ‖Ring.multichoose κ (n - m) / Ring.multichoose κ n‖ ≤ B_κ * (n : ℝ) ^ K) ∧
      (∀ {n m : ℕ}, 2 * K₀ ≤ n → m ≤ n / 2 →
        ‖Ring.multichoose κ (n - m) / Ring.multichoose κ n - 1‖ ≤
          (4 * ‖1 - κ‖ * Real.exp (4 * ‖1 - κ‖)) * (m : ℝ) / (n : ℝ)) := by
  let K₀ : ℕ := Nat.ceil (2 * ‖κ‖) + 1; let K : ℕ := Nat.ceil (2 * ‖1 - κ‖) + 1
  let factor : ℕ → ℝ := fun k ↦ ‖((k : ℂ) + 1) / (κ + (k : ℂ))‖
  let B_κ : ℝ := ∏ k ∈ Finset.range K₀, max 1 (factor k)
  have hK₀_pos : 1 ≤ K₀ := Nat.le_add_left 1 _
  have hB_ge : 1 ≤ B_κ := Finset.one_le_prod₀ fun _ _ ↦ le_max_left 1 _
  have hκ_lower : ∀ k : ℕ, K₀ ≤ k → (k : ℝ) / 2 ≤ ‖κ + (k : ℂ)‖ := fun k hk ↦ by
    have hk_ge : 2 * ‖κ‖ ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _ |>.trans hk))
    have htri : (k : ℝ) - ‖κ‖ ≤ ‖κ + (k : ℂ)‖ := by
      simpa [sub_neg_eq_add, Complex.norm_natCast, add_comm] using norm_sub_norm_le (k : ℂ) (-κ)
    linarith
  have hdecomp : ∀ k : ℕ, ((k : ℂ) + 1) / (κ + (k : ℂ)) = 1 + (1 - κ) / (κ + (k : ℂ)) := fun k ↦ by
    by_cases hk : κ + (k : ℂ) = 0
    · exfalso; exact hκ k (eq_neg_of_add_eq_zero_left hk)
    · field_simp; ring
  refine ⟨B_κ, K, K₀, hB_ge, hK₀_pos, fun {n m} hn ↦ ?_, fun {n m} hn hmn ↦ ?_⟩
  · rw [multichoose_sub_div_multichoose hκ m n, norm_prod]
    have hsplit : Finset.Ico (n - m) n = ((Finset.Ico (n - m) n).filter (· < K₀)) ∪
        ((Finset.Ico (n - m) n).filter (K₀ ≤ ·)) := by
      rw [← Finset.filter_or]; ext k; simp [lt_or_ge]
    rw [hsplit, Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ (not_le_of_gt h1) h2)]
    refine mul_le_mul ((Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦
      le_max_right 1 _).trans (Finset.prod_le_prod_of_subset_of_one_le₀
        (fun _ hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
        (fun _ _ ↦ le_trans zero_le_one (le_max_left 1 _)) fun _ _ _ ↦ le_max_left 1 _)) ?_
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by linarith)
    rw [show (Finset.Ico (n - m) n).filter (K₀ ≤ ·) = Finset.Ico (max K₀ (n - m)) n by
      ext k; simp only [Finset.mem_filter, Finset.mem_Ico]; omega]
    rcases le_or_gt n (max K₀ (n - m)) with hle | hlt
    · rw [Finset.Ico_eq_empty_of_le hle, Finset.prod_empty]
      exact one_le_pow₀ (by exact_mod_cast hn)
    · have hge_1 : 1 ≤ max K₀ (n - m) := hK₀_pos.trans (le_max_left _ _)
      have hterm : ∀ k ∈ Finset.Ico (max K₀ (n - m)) n,
          factor k ≤ (((k : ℝ) + 1) / (k : ℝ)) ^ K := fun k hk ↦ by
        have hk_ge : K₀ ≤ k := (le_max_left _ _).trans (Finset.mem_Ico.mp hk).1
        have hk_pos : (0 : ℝ) < k := by exact_mod_cast hK₀_pos.trans hk_ge
        have hK_ge : 2 * ‖1 - κ‖ ≤ K := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
        have hbound1 : factor k ≤ 1 + (K : ℝ) * (1 / (k : ℝ)) := by
          simp only [factor]; rw [hdecomp]
          calc _ ≤ 1 + ‖1 - κ‖ / ‖κ + (k : ℂ)‖ := (norm_add_le _ _).trans (by simp)
            _ ≤ 1 + ‖1 - κ‖ / ((k : ℝ) / 2) := by gcongr; exact hκ_lower k hk_ge
            _ ≤ 1 + (K : ℝ) * (1 / (k : ℝ)) := by
                rw [show ‖1 - κ‖ / ((k : ℝ) / 2) = (2 * ‖1 - κ‖) * (1 / (k : ℝ)) by ring]; gcongr
        exact hbound1.trans ((by field_simp : 1 + 1 / (k : ℝ) = ((k : ℝ) + 1) / (k : ℝ)) ▸
          one_add_mul_le_pow (by linarith [show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity]) K)
      calc _ ≤ ∏ k ∈ Finset.Ico (max K₀ (n - m)) n, (((k : ℝ) + 1) / (k : ℝ)) ^ K :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hterm
        _ = ((n : ℝ) / ((max K₀ (n - m) : ℕ) : ℝ)) ^ K := by
            rw [Finset.prod_pow, prod_Ico_succ_div_telescope _ _ hge_1 hlt.le]
        _ ≤ (n : ℝ) ^ K := by gcongr; exact div_le_self (by positivity) (by exact_mod_cast hge_1)
  · have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [multichoose_sub_div_multichoose hκ m n]; simp_rw [hdecomp]
    let δ : ℝ := 4 * ‖1 - κ‖ / (n : ℝ); have hδ : 0 ≤ δ := by positivity
    have hz : ∀ k ∈ Finset.Ico (n - m) n, ‖(1 - κ) / (κ + (k : ℂ))‖ ≤ δ := fun k hk ↦ by
      have hk_ge : n - m ≤ k := (Finset.mem_Ico.mp hk).1
      have hkn : (n : ℝ) / 4 ≤ (k : ℝ) / 2 := by
        have : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * k)
        linarith
      calc _ = ‖1 - κ‖ / ‖κ + (k : ℂ)‖ := norm_div _ _
        _ ≤ ‖1 - κ‖ / ((n : ℝ) / 4) := by gcongr; exact hkn.trans (hκ_lower k (by omega))
        _ = δ := by simp only [δ]; ring
    have hprod_le := norm_prod_one_add_sub_one_le (Finset.Ico (n - m) n)
      (fun k ↦ (1 - κ) / (κ + (k : ℂ))) hδ hz
    rw [show (Finset.Ico (n - m) n).card = m by rw [Nat.card_Ico]; omega] at hprod_le
    have hexp_bound : (1 + δ) ^ m ≤ Real.exp (4 * ‖1 - κ‖) :=
      ((pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp δ]) m).trans_eq
        (Real.exp_natCast_mul m δ).symm).trans <| Real.exp_le_exp.mpr <| by
        have hm_le : (m : ℝ) / (n : ℝ) ≤ 1 :=
          (div_le_one hn_pos).mpr (by exact_mod_cast hmn.trans (Nat.div_le_self n 2))
        calc (m : ℝ) * δ = 4 * ‖1 - κ‖ * ((m : ℝ) / (n : ℝ)) := by simp only [δ]; ring
          _ ≤ 4 * ‖1 - κ‖ * 1 := by gcongr
          _ = 4 * ‖1 - κ‖ := mul_one _
    calc _ ≤ (1 + δ) ^ m - 1 := hprod_le
      _ ≤ (m : ℝ) * δ * (1 + δ) ^ m := one_add_pow_sub_one_le hδ m
      _ ≤ (m : ℝ) * δ * Real.exp (4 * ‖1 - κ‖) := by gcongr
      _ = 4 * ‖1 - κ‖ * Real.exp (4 * ‖1 - κ‖) * (m : ℝ) / (n : ℝ) := by simp only [δ]; ring

private theorem tendsto_pow_mul_pow_div_two_atTop_nhds_zero (K : ℕ) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ K * q ^ (n / 2)) atTop (𝓝 0) := by
  have hb : 0 < -Real.log q / 2 := by linarith [Real.log_neg hq0 hq1]
  have hexp := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (K : ℝ) (-Real.log q / 2) hb).comp
    tendsto_natCast_atTop_atTop
  have hle : ∀ᶠ n : ℕ in atTop, 0 ≤ (n : ℝ) ^ K * q ^ (n / 2) ∧ (n : ℝ) ^ K * q ^ (n / 2) ≤
      q⁻¹ * ((n : ℝ) ^ (K : ℝ) * Real.exp (-(-Real.log q / 2) * (n : ℝ))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine ⟨by positivity, ?_⟩; rw [Real.rpow_natCast]
    have hhalf : (n : ℝ) / 2 - 1 ≤ ((n / 2 : ℕ) : ℝ) := by
      have : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
      linarith
    have hq_le : q ^ (n / 2) ≤ q⁻¹ * Real.exp (-(-Real.log q / 2) * (n : ℝ)) := by
      rw [show q ^ (n / 2) = Real.exp (((n / 2 : ℕ) : ℝ) * Real.log q) by
          rw [Real.exp_natCast_mul, Real.exp_log hq0],
        show q⁻¹ * Real.exp (-(-Real.log q / 2) * (n : ℝ)) =
            Real.exp (((n : ℝ) / 2 - 1) * Real.log q) by
          rw [show q⁻¹ = Real.exp (-Real.log q) by rw [Real.exp_neg, Real.exp_log hq0],
            ← Real.exp_add]; congr 1; ring]
      exact Real.exp_le_exp.mpr (by nlinarith [Real.log_neg hq0 hq1])
    calc _ ≤ (n : ℝ) ^ K * (q⁻¹ * Real.exp (-(-Real.log q / 2) * (n : ℝ))) := by gcongr
      _ = q⁻¹ * ((n : ℝ) ^ K * Real.exp (-(-Real.log q / 2) * (n : ℝ))) := by ring
  exact squeeze_zero' (hle.mono fun _ h ↦ h.1) (hle.mono fun _ h ↦ h.2)
    (by simpa using (tendsto_const_nhds (x := q⁻¹)).mul hexp)

private theorem tsum_nat_add_pow_eq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    ∑' m : ℕ, q ^ (m + k) = q ^ k / (1 - q) := by
  rw [show (fun m : ℕ ↦ q ^ (m + k)) = fun m ↦ q ^ k * q ^ m by ext m; rw [pow_add, mul_comm],
    tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]

/-- **Uniform Cauchy-product singularity extraction.** For any `M ≥ 0`, `q ∈ (0, 1)`, and complex
exponent `κ ∉ -ℕ`, there exist `C_err > 0` and `N₀ : ℕ` depending only on `(M, q, κ)` such that
for every `R₁`, every coefficient sequence `g : ℕ → ℂ` with `‖g m‖ ≤ M * R₁⁻¹ ^ m`, every
singularity `ρ ≠ 0` with `‖ρ‖ ≤ q * R₁`, and every `n ≥ N₀`, the normalized Cauchy product against
`Ring.multichoose κ (n - m) * ρ⁻¹ ^ (n - m)` approximates `∑' m, g m * ρ ^ m` within `C_err / n`. -/
theorem exists_norm_cauchyProd_multichoose_sub_le
    {M q : ℝ} (hM : 0 ≤ M) (hq0 : 0 < q) (hq1 : q < 1)
    {κ : ℂ} (hκ : ∀ k : ℕ, κ ≠ -(k : ℂ)) :
    ∃ C_err > 0, ∃ N₀ : ℕ, ∀ {R₁ : ℝ} {g : ℕ → ℂ},
      (∀ m : ℕ, ‖g m‖ ≤ M * R₁⁻¹ ^ m) →
      ∀ {ρ : ℂ}, 0 < ‖ρ‖ → ‖ρ‖ ≤ q * R₁ → ∀ n ≥ N₀,
        ‖(∑ m ∈ Finset.range (n + 1), g m * Ring.multichoose κ (n - m) * ρ⁻¹ ^ (n - m)) /
            (Ring.multichoose κ n * ρ⁻¹ ^ n) -
          ∑' m : ℕ, g m * ρ ^ m‖ ≤ C_err / (n : ℝ) := by
  obtain ⟨B_κ, K, K₀, _, _, hpoly, hdiff⟩ := exists_norm_multichoose_sub_div_multichoose_le hκ
  have hsum_q := summable_geometric_of_lt_one hq0.le hq1
  have hsum_mq : Summable (fun m : ℕ ↦ (m : ℝ) * q ^ m) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (by simpa [abs_of_pos hq0] using hq1)).summable
  let S_mq : ℝ := ∑' m : ℕ, (m : ℝ) * q ^ m
  let c_κ : ℝ := 4 * ‖1 - κ‖ * Real.exp (4 * ‖1 - κ‖)
  have h1mq : 0 < 1 - q := sub_pos.mpr hq1
  let C_err : ℝ := M * c_κ * S_mq + M * B_κ / (1 - q) + 2 * M / (1 - q) + 1
  have hS_mq_nn : 0 ≤ S_mq := tsum_nonneg fun m ↦ by positivity
  have hcκ_nn : 0 ≤ c_κ := by positivity
  have hC_pos : 0 < C_err := by
    have : 0 ≤ M * c_κ * S_mq + M * B_κ / (1 - q) + 2 * M / (1 - q) := by positivity
    linarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((tendsto_pow_mul_pow_div_two_atTop_nhds_zero (K + 1) hq0 hq1).eventually_le_const zero_lt_one)
  refine ⟨C_err, hC_pos, max (2 * K₀) (max N₁ 1), fun {R₁ g} hg {ρ} hρ_pos hρ_le n hn ↦ ?_⟩
  have hn_K₀ : 2 * K₀ ≤ n := (le_max_left _ _).trans hn
  have hn_N₁ : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn_one : 1 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_one
  have hR₁_pos : 0 < R₁ := by nlinarith
  have hρ_ne : ρ ≠ 0 := norm_pos_iff.mp hρ_pos
  have hg_norm : ∀ m : ℕ, ‖g m * ρ ^ m‖ ≤ M * q ^ m := fun m ↦ by
    calc _ = ‖g m‖ * ‖ρ‖ ^ m := by rw [norm_mul, norm_pow]
      _ ≤ (M * R₁⁻¹ ^ m) * (q * R₁) ^ m := by gcongr; exact hg m
      _ = M * q ^ m := by
          rw [mul_pow, mul_assoc, mul_left_comm (R₁⁻¹ ^ m), ← mul_pow,
            inv_mul_cancel₀ hR₁_pos.ne', one_pow, mul_one]
  have hsum_gρ := Summable.of_norm_bounded (hsum_q.mul_left M) hg_norm
  let term : ℕ → ℂ := fun m ↦ g m * ρ ^ m * (Ring.multichoose κ (n - m) / Ring.multichoose κ n - 1)
  have hdiff_eq :
      (∑ m ∈ Finset.range (n + 1), g m * Ring.multichoose κ (n - m) * ρ⁻¹ ^ (n - m)) /
          (Ring.multichoose κ n * ρ⁻¹ ^ n) - ∑' m : ℕ, g m * ρ ^ m =
        (∑ m ∈ Finset.range (n + 1), term m) - ∑' m : ℕ, g (m + (n + 1)) * ρ ^ (m + (n + 1)) := by
    have hdiv_eq :
        (∑ m ∈ Finset.range (n + 1), g m * Ring.multichoose κ (n - m) * ρ⁻¹ ^ (n - m)) /
          (Ring.multichoose κ n * ρ⁻¹ ^ n) =
        ∑ m ∈ Finset.range (n + 1),
          g m * ρ ^ m * (Ring.multichoose κ (n - m) / Ring.multichoose κ n) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hpow : ρ⁻¹ ^ (n - m) / ρ⁻¹ ^ n = ρ ^ m := by
        rw [show ρ⁻¹ ^ n = ρ⁻¹ ^ (n - m) * ρ⁻¹ ^ m by rw [← pow_add, Nat.sub_add_cancel hmn],
          div_mul_cancel_left₀ (pow_ne_zero _ (inv_ne_zero hρ_ne)), inv_pow, inv_inv]
      calc _ = g m * (Ring.multichoose κ (n - m) / Ring.multichoose κ n) *
              (ρ⁻¹ ^ (n - m) / ρ⁻¹ ^ n) := by ring
        _ = _ := by rw [hpow]; ring
    rw [hdiv_eq, (hsum_gρ.sum_add_tsum_nat_add (n + 1)).symm, ← sub_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ by dsimp [term]; ring
  have hnq_le : (n : ℝ) ^ (K + 1) * q ^ (n / 2) ≤ 1 := hN₁ n hn_N₁
  have hn_q : q ^ (n / 2) ≤ 1 / (n : ℝ) := (le_div_iff₀ hn_pos).mpr <| by
    have : (n : ℝ) ≤ (n : ℝ) ^ (K + 1) := le_self_pow₀ (by exact_mod_cast hn_one) (by omega)
    nlinarith [pow_nonneg hq0.le (n / 2)]
  have hn_K_q : (n : ℝ) ^ K * q ^ (n / 2) ≤ 1 / (n : ℝ) := (le_div_iff₀ hn_pos).mpr <| by
    simpa [pow_succ, mul_assoc, mul_comm (n : ℝ)] using hnq_le
  have hmain1 : ‖∑ m ∈ Finset.range (n / 2 + 1), term m‖ ≤ M * c_κ * S_mq / (n : ℝ) := by
    calc _ ≤ ∑ m ∈ Finset.range (n / 2 + 1), ‖term m‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.range (n / 2 + 1), (M * q ^ m) * (c_κ * (m : ℝ) / (n : ℝ)) :=
          Finset.sum_le_sum fun m hm ↦ (norm_mul _ _).trans_le (mul_le_mul (hg_norm m)
            (hdiff hn_K₀ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
            (norm_nonneg _) (by positivity))
      _ = (M * c_κ / (n : ℝ)) * ∑ m ∈ Finset.range (n / 2 + 1), (m : ℝ) * q ^ m := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (M * c_κ / (n : ℝ)) * S_mq := by
          gcongr; exact hsum_mq.sum_le_tsum _ fun _ _ ↦ by positivity
      _ = M * c_κ * S_mq / (n : ℝ) := by ring
  have hmain2 : ‖∑ m ∈ Finset.Ico (n / 2 + 1) (n + 1), term m‖ ≤
      (M * B_κ / (1 - q) + M / (1 - q)) / (n : ℝ) := by
    have hq_tail : ∑ m ∈ Finset.Ico (n / 2 + 1) (n + 1), q ^ m ≤ q ^ (n / 2) / (1 - q) := by
      have hcongr : ∑ m ∈ Finset.Ico (n / 2 + 1) (n + 1), q ^ m =
          ∑ j ∈ Finset.range (n - n / 2), q ^ (j + (n / 2 + 1)) := by
        rw [Finset.sum_Ico_eq_sum_range]
        exact Finset.sum_congr (by congr 1; omega) fun _ _ ↦ by congr 1; omega
      calc _ ≤ ∑' m : ℕ, q ^ (m + (n / 2 + 1)) :=
            hcongr ▸ ((summable_nat_add_iff (n / 2 + 1)).mpr hsum_q).sum_le_tsum _
              fun _ _ ↦ by positivity
        _ = q ^ (n / 2 + 1) / (1 - q) := tsum_nat_add_pow_eq hq0.le hq1 _
        _ ≤ q ^ (n / 2) / (1 - q) :=
            div_le_div_of_nonneg_right (pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_succ _)) h1mq.le
    calc _ ≤ ∑ m ∈ Finset.Ico (n / 2 + 1) (n + 1), ‖term m‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.Ico (n / 2 + 1) (n + 1), (M * q ^ m) * (B_κ * (n : ℝ) ^ K + 1) :=
          Finset.sum_le_sum fun m _ ↦ (norm_mul _ _).trans_le (mul_le_mul (hg_norm m)
            ((norm_sub_le _ _).trans (by
              have := hpoly hn_one (m := m); simp only [norm_one]; linarith))
            (norm_nonneg _) (by positivity))
      _ = M * (B_κ * (n : ℝ) ^ K + 1) * ∑ m ∈ Finset.Ico (n / 2 + 1) (n + 1), q ^ m := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ M * (B_κ * (n : ℝ) ^ K + 1) * (q ^ (n / 2) / (1 - q)) :=
          mul_le_mul_of_nonneg_left hq_tail (by positivity)
      _ = M * B_κ / (1 - q) * ((n : ℝ) ^ K * q ^ (n / 2)) + M / (1 - q) * q ^ (n / 2) := by ring
      _ ≤ M * B_κ / (1 - q) * (1 / (n : ℝ)) + M / (1 - q) * (1 / (n : ℝ)) := by gcongr
      _ = (M * B_κ / (1 - q) + M / (1 - q)) / (n : ℝ) := by ring
  have htail : ‖∑' m : ℕ, g (m + (n + 1)) * ρ ^ (m + (n + 1))‖ ≤ (M / (1 - q)) / (n : ℝ) := by
    have hsum_tail := (summable_nat_add_iff (n + 1)).mpr hsum_gρ
    calc _ ≤ ∑' m : ℕ, ‖g (m + (n + 1)) * ρ ^ (m + (n + 1))‖ :=
            norm_tsum_le_tsum_norm hsum_tail.norm
      _ ≤ ∑' m : ℕ, M * q ^ (m + (n + 1)) := hsum_tail.norm.tsum_le_tsum (fun m ↦ hg_norm _)
            ((summable_nat_add_iff (n + 1)).mpr (hsum_q.mul_left M))
      _ = M * (q ^ (n + 1) / (1 - q)) := by rw [tsum_mul_left, tsum_nat_add_pow_eq hq0.le hq1]
      _ ≤ M * (q ^ (n / 2) / (1 - q)) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (pow_le_pow_of_le_one hq0.le hq1.le (by omega)) h1mq.le) hM
      _ ≤ M * ((1 / (n : ℝ)) / (1 - q)) := by gcongr
      _ = (M / (1 - q)) / (n : ℝ) := by ring
  have hsplit : Finset.range (n + 1) =
      Finset.range (n / 2 + 1) ∪ Finset.Ico (n / 2 + 1) (n + 1) := by
    ext m; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (n / 2 + 1)) (Finset.Ico (n / 2 + 1) (n + 1)) :=
    Finset.disjoint_left.mpr fun _ hm1 hm2 ↦
      (Nat.not_le_of_gt (Finset.mem_range.mp hm1)) (Finset.mem_Ico.mp hm2).1
  rw [hdiff_eq]
  calc _ ≤ ‖∑ m ∈ Finset.range (n + 1), term m‖ +
          ‖∑' m : ℕ, g (m + (n + 1)) * ρ ^ (m + (n + 1))‖ := norm_sub_le _ _
    _ ≤ ‖∑ m ∈ Finset.range (n / 2 + 1), term m‖ +
          ‖∑ m ∈ Finset.Ico (n / 2 + 1) (n + 1), term m‖ +
          ‖∑' m : ℕ, g (m + (n + 1)) * ρ ^ (m + (n + 1))‖ := by
        rw [hsplit, Finset.sum_union hdisj]; gcongr; exact norm_add_le _ _
    _ ≤ M * c_κ * S_mq / (n : ℝ) + (M * B_κ / (1 - q) + M / (1 - q)) / (n : ℝ) +
          (M / (1 - q)) / (n : ℝ) := add_le_add (add_le_add hmain1 hmain2) htail
    _ ≤ C_err / (n : ℝ) := by
        rw [← add_div, ← add_div]
        exact div_le_div_of_nonneg_right (by simp only [C_err]; ring_nf; linarith) hn_pos.le

/-- **Uniform perturbed Cauchy-product singularity extraction.** Extends
`exists_norm_cauchyProd_multichoose_sub_le` by an additive analytic perturbation sequence `a_A`
satisfying `‖a_A n‖ ≤ M_A * R₁⁻¹ ^ n`, preserving the uniform `O(1 / n)` error bound. -/
theorem exists_norm_add_cauchyProd_multichoose_sub_le
    {M_A M_G q : ℝ} (hMA : 0 ≤ M_A) (hMG : 0 ≤ M_G) (hq0 : 0 < q) (hq1 : q < 1)
    {κ : ℂ} (hκ : ∀ k : ℕ, κ ≠ -(k : ℂ)) :
    ∃ C_err > 0, ∃ N₀ : ℕ, ∀ {R₁ : ℝ} {a_A g : ℕ → ℂ},
      (∀ n : ℕ, ‖a_A n‖ ≤ M_A * R₁⁻¹ ^ n) →
      (∀ m : ℕ, ‖g m‖ ≤ M_G * R₁⁻¹ ^ m) →
      ∀ {ρ : ℂ}, 0 < ‖ρ‖ → ‖ρ‖ ≤ q * R₁ → ∀ n ≥ N₀,
        ‖(a_A n + ∑ m ∈ Finset.range (n + 1), g m * Ring.multichoose κ (n - m) * ρ⁻¹ ^ (n - m)) /
            (Ring.multichoose κ n * ρ⁻¹ ^ n) -
          ∑' m : ℕ, g m * ρ ^ m‖ ≤ C_err / (n : ℝ) := by
  obtain ⟨C₁, hC₁, N₁, hprod⟩ := exists_norm_cauchyProd_multichoose_sub_le hMG hq0 hq1 hκ
  obtain ⟨B_κ, K, _, hB_ge, _, hpoly, _⟩ := exists_norm_multichoose_sub_div_multichoose_le hκ
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((tendsto_pow_mul_pow_div_two_atTop_nhds_zero (2 * (K + 1)) hq0 hq1).eventually_le_const
      zero_lt_one)
  refine ⟨C₁ + M_A * B_κ, by positivity, max N₁ (max N₂ 1),
    fun {R₁ a_A g} ha hg {ρ} hρ_pos hρ_le n hn ↦ ?_⟩
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn_one : 1 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_one
  have hR₁_pos : 0 < R₁ := by nlinarith
  have hinv_mc : ‖Ring.multichoose κ n‖⁻¹ ≤ B_κ * (n : ℝ) ^ K := by
    have := hpoly hn_one (m := n)
    simpa [Nat.sub_self, Ring.multichoose_zero_right, one_div] using this
  have hR₁_inv : R₁⁻¹ ≤ q * ‖ρ‖⁻¹ := (one_div R₁ ▸ div_le_iff₀ hR₁_pos).mpr <| by
    calc 1 = ‖ρ‖ * ‖ρ‖⁻¹ := (mul_inv_cancel₀ hρ_pos.ne').symm
      _ ≤ (q * R₁) * ‖ρ‖⁻¹ := by gcongr
      _ = q * ‖ρ‖⁻¹ * R₁ := by ring
  have hqn' : (n : ℝ) ^ K * q ^ n ≤ 1 / (n : ℝ) := (le_div_iff₀ hn_pos).mpr <| by
    calc _ = (n : ℝ) ^ (K + 1) * q ^ n := by rw [pow_succ]; ring
      _ ≤ (n : ℝ) ^ (2 * (K + 1)) * q ^ (n / 2) := mul_le_mul
          (pow_le_pow_right₀ (by exact_mod_cast hn_one) (by omega))
          (pow_le_pow_of_le_one hq0.le hq1.le (Nat.div_le_self n 2)) (by positivity) (by positivity)
      _ ≤ 1 := hN₂ n hn₂
  have hA_term : ‖a_A n / (Ring.multichoose κ n * ρ⁻¹ ^ n)‖ ≤ M_A * B_κ / (n : ℝ) := by
    have hpow : R₁⁻¹ ^ n ≤ q ^ n * ‖ρ‖⁻¹ ^ n :=
      (pow_le_pow_left₀ (by positivity) hR₁_inv n).trans_eq (mul_pow _ _ _)
    calc _ = ‖a_A n‖ * ‖Ring.multichoose κ n‖⁻¹ / (‖ρ‖⁻¹ ^ n) := by
          rw [norm_div, norm_mul, norm_pow, norm_inv, div_eq_mul_inv, mul_inv, ← mul_assoc,
            div_eq_mul_inv]
      _ ≤ (M_A * (q ^ n * ‖ρ‖⁻¹ ^ n)) * (B_κ * (n : ℝ) ^ K) / (‖ρ‖⁻¹ ^ n) := by
          gcongr; exact (ha n).trans (mul_le_mul_of_nonneg_left hpow hMA)
      _ = M_A * B_κ * ((n : ℝ) ^ K * q ^ n) := by
          have hne : (‖ρ‖⁻¹ ^ n : ℝ) ≠ 0 := pow_ne_zero n (inv_ne_zero hρ_pos.ne')
          field_simp
      _ ≤ M_A * B_κ * (1 / (n : ℝ)) := by gcongr
      _ = M_A * B_κ / (n : ℝ) := by ring
  rw [add_div, add_sub_assoc]
  calc _ ≤ ‖a_A n / (Ring.multichoose κ n * ρ⁻¹ ^ n)‖ +
          ‖(∑ m ∈ Finset.range (n + 1), g m * Ring.multichoose κ (n - m) * ρ⁻¹ ^ (n - m)) /
            (Ring.multichoose κ n * ρ⁻¹ ^ n) - ∑' m : ℕ, g m * ρ ^ m‖ := norm_add_le _ _
    _ ≤ M_A * B_κ / (n : ℝ) + C₁ / (n : ℝ) := add_le_add hA_term (hprod hg hρ_pos hρ_le n hn₁)
    _ = (C₁ + M_A * B_κ) / (n : ℝ) := by ring

private theorem taylorCoeff_add_mul_cpow {A G : ℂ → ℂ} {R₁ : ℝ} {ρ κ : ℂ}
    (hR₁ : 0 < R₁) (hρ : ρ ≠ 0) (hA : DifferentiableOn ℂ A (Metric.ball 0 R₁))
    (hG : DifferentiableOn ℂ G (Metric.ball 0 R₁)) (n : ℕ) :
    iteratedDeriv n (fun z ↦ A z + G z * (1 - z / ρ) ^ (-κ)) 0 / (n ! : ℂ) =
      iteratedDeriv n A 0 / (n ! : ℂ) +
        ∑ m ∈ Finset.range (n + 1),
          (iteratedDeriv m G 0 / (m ! : ℂ)) * Ring.multichoose κ (n - m) * ρ⁻¹ ^ (n - m) := by
  let H : ℂ → ℂ := fun z ↦ (1 - z / ρ) ^ (-κ)
  have hH_ser : HasFPowerSeriesOnBall H
      (.ofScalars ℂ fun k ↦ Ring.multichoose κ k * ρ⁻¹ ^ k) 0 ‖ρ‖ₑ := by
    let u : ℂ →L[ℂ] ℂ := ρ⁻¹ • ContinuousLinearMap.id ℂ ℂ
    have h0 := ((by simpa [u] using
      Complex.hasFPowerSeriesOnBall_one_div_one_sub_cpow_multichoose κ :
      HasFPowerSeriesOnBall (fun z ↦ 1 / (1 - z) ^ κ)
        (.ofScalars ℂ fun n ↦ Ring.multichoose κ n) (u 0) 1)).compContinuousLinearMap
      (u := u) (x := (0 : ℂ))
    have hrad : (1 : ℝ≥0∞) / ‖u‖ₑ = ‖ρ‖ₑ := by
      have hu_enorm : ‖u‖ₑ = ‖ρ‖ₑ⁻¹ := by
        rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← ENNReal.coe_inv (nnNorm_ne_zero_iff.mpr hρ)]
        congr 1; apply NNReal.coe_injective; simp [u, norm_smul]
      rw [hu_enorm, one_div, inv_inv]
    have hser : (FormalMultilinearSeries.ofScalars ℂ fun n ↦
          Ring.multichoose κ n).compContinuousLinearMap u =
        FormalMultilinearSeries.ofScalars ℂ fun k ↦ Ring.multichoose κ k * ρ⁻¹ ^ k := by
      ext k; simp [u, FormalMultilinearSeries.ofScalars,
        FormalMultilinearSeries.compContinuousLinearMap, mul_comm]
    rw [hrad, hser] at h0
    exact h0.congr fun z _ ↦ by simp [H, u, Complex.cpow_neg, div_eq_mul_inv, mul_comm]
  have hA_an : AnalyticAt ℂ A 0 :=
    hA.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR₁))
  have hG_an : AnalyticAt ℂ G 0 :=
    hG.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR₁))
  have hH_coeff : ∀ k : ℕ, iteratedDeriv k H 0 = (k ! : ℂ) * (Ring.multichoose κ k * ρ⁻¹ ^ k) :=
    fun k ↦ by
      rw [iteratedDeriv_eq_iteratedFDeriv]
      simpa [FormalMultilinearSeries.ofScalars_apply_eq, nsmul_eq_mul] using
        (hH_ser.factorial_smul 1 k).symm
  rw [show (fun z ↦ A z + G z * H z) = A + G * H from rfl,
    iteratedDeriv_add hA_an.contDiffAt (hG_an.mul hH_ser.analyticAt).contDiffAt, add_div]
  congr 1; rw [iteratedDeriv_mul hG_an.contDiffAt hH_ser.analyticAt.contDiffAt, Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [hH_coeff (n - m)]
  have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hnm_ne : ((n - m)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - m).factorial_ne_zero
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hchoose : (n.choose m : ℂ) * (m ! : ℂ) * ((n - m)! : ℂ) = (n ! : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmn
  field_simp; linear_combination (iteratedDeriv m G 0 * Ring.multichoose κ (n - m)) * hchoose

/-- **Uniform holomorphic algebraic singularity extraction.** For any `M_A, M_G ≥ 0`, `q ∈ (0, 1)`,
and `κ ∉ -ℕ`, there exist `C_err > 0` and `N₀ : ℕ` such that for all functions `A, G` holomorphic
and uniformly bounded by `M_A, M_G` on `Metric.ball 0 R₁`, every `ρ ≠ 0` with `‖ρ‖ ≤ q * R₁`, and
every `n ≥ N₀`, the normalized `n`-th Taylor coefficient of `z ↦ A z + G z * (1 - z / ρ) ^ (-κ)`
approximates `G ρ` within `C_err / n`. -/
theorem exists_norm_taylorCoeff_add_cpow_sub_le
    {M_A M_G q : ℝ} (hMA : 0 ≤ M_A) (hMG : 0 ≤ M_G) (hq0 : 0 < q) (hq1 : q < 1)
    {κ : ℂ} (hκ : ∀ k : ℕ, κ ≠ -(k : ℂ)) :
    ∃ C_err > 0, ∃ N₀ : ℕ, ∀ {R₁ : ℝ} {A G : ℂ → ℂ},
      DifferentiableOn ℂ A (Metric.ball 0 R₁) →
      DifferentiableOn ℂ G (Metric.ball 0 R₁) →
      (∀ z ∈ Metric.ball 0 R₁, ‖A z‖ ≤ M_A) →
      (∀ z ∈ Metric.ball 0 R₁, ‖G z‖ ≤ M_G) →
      ∀ {ρ : ℂ}, 0 < ‖ρ‖ → ‖ρ‖ ≤ q * R₁ → ∀ n ≥ N₀,
        ‖(iteratedDeriv n (fun z ↦ A z + G z * (1 - z / ρ) ^ (-κ)) 0 / (n ! : ℂ)) /
            (Ring.multichoose κ n * ρ⁻¹ ^ n) - G ρ‖ ≤ C_err / (n : ℝ) := by
  let q' : ℝ := 2 * q / (q + 1)
  obtain ⟨C_err, hC_pos, N₀, hmain⟩ := exists_norm_add_cauchyProd_multichoose_sub_le hMA hMG
    (by positivity : 0 < q') (by rw [div_lt_one (by linarith)]; linarith : q' < 1) hκ
  refine ⟨C_err, hC_pos, N₀, fun {R₁ A G} hA_diff hG_diff hA_bdd hG_bdd {ρ} hρ_pos hρ_le n hn ↦ ?_⟩
  have hR₁_pos : 0 < R₁ := by nlinarith
  let R' : ℝ := (q + 1) / 2 * R₁
  have hR'_pos : 0 < R' := by positivity
  have hR'_lt : R' < R₁ := by dsimp [R']; nlinarith
  have hsub : Metric.closedBall (0 : ℂ) R' ⊆ Metric.ball 0 R₁ :=
    Metric.closedBall_subset_ball hR'_lt
  have hρ_le' : ‖ρ‖ ≤ q' * R' :=
    (show q' * R' = q * R₁ by dsimp [q', R']; field_simp) ▸ hρ_le
  have hcauchy : ∀ {F : ℂ → ℂ} {M : ℝ}, DifferentiableOn ℂ F (Metric.ball 0 R₁) →
      (∀ z ∈ Metric.ball 0 R₁, ‖F z‖ ≤ M) →
      ∀ k : ℕ, ‖iteratedDeriv k F 0 / (k ! : ℂ)‖ ≤ M * R'⁻¹ ^ k := fun {F M} hF hFM k ↦ by
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR'_pos
      ⟨hF.mono (Metric.ball_subset_ball hR'_lt.le),
        hF.continuousOn.mono (Metric.closure_ball_subset_closedBall.trans hsub)⟩
      fun z hz ↦ hFM z (hsub (Metric.sphere_subset_closedBall hz))
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ (Nat.cast_pos.mpr k.factorial_pos)]
    calc _ ≤ (k ! : ℝ) * M / R' ^ k := hc
      _ = M * R'⁻¹ ^ k * (k ! : ℝ) := by rw [inv_pow]; ring
  have hG_ρ : ∑' m : ℕ, (iteratedDeriv m G 0 / (m ! : ℂ)) * ρ ^ m = G ρ := by
    have hρ_ball : ρ ∈ Metric.ball (0 : ℂ) R₁ := by
      rw [Metric.mem_ball, dist_zero_right]; exact hρ_le.trans_lt (by nlinarith)
    simpa [div_eq_mul_inv, mul_comm] using Complex.taylorSeries_eq_on_ball' hρ_ball hG_diff
  rw [taylorCoeff_add_mul_cpow hR₁_pos (norm_pos_iff.mp hρ_pos) hA_diff hG_diff, ← hG_ρ]
  exact hmain (hcauchy hA_diff hA_bdd) (hcauchy hG_diff hG_bdd) hρ_pos hρ_le' n hn

/-! ### Uniform ratio extraction for analytic perturbation -/

private theorem deriv_fst_eq_fderiv {F : ℂ → ℂ → ℂ} {w x : ℂ}
    (hF : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ F p.1 p.2) (w, x)) :
    deriv (fun z ↦ F z x) w = fderiv ℂ (fun p : ℂ × ℂ ↦ F p.1 p.2) (w, x) (1, 0) := by
  have h := (hF.differentiableAt.hasFDerivAt.comp w
    ((hasFDerivAt_id w).prodMk (hasFDerivAt_const x w))).hasDerivAt
  simpa [Function.comp_def] using h.deriv

/-- Joint analyticity of `(z, x) ↦ Complex.simpleZeroQuotient (fun w ↦ C w x) (ρ x) z` on
`Metric.ball 0 r ×ˢ Metric.ball 1 ε`. -/
theorem analyticOnNhd_simpleZeroQuotient_prod {C : ℂ → ℂ → ℂ} {ρ : ℂ → ℂ} {r ε : ℝ}
    (hC_an : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ C p.1 p.2) (Metric.ball 0 r ×ˢ Metric.ball 1 ε))
    (hρ_an : AnalyticOnNhd ℂ ρ (Metric.ball 1 ε))
    (hρ_mem : ∀ x ∈ Metric.ball (1 : ℂ) ε, ρ x ∈ Metric.ball 0 r ∧ ρ x ≠ 0 ∧ C (ρ x) x = 0) :
    AnalyticOnNhd ℂ
      (fun p : ℂ × ℂ ↦ Complex.simpleZeroQuotient (fun z ↦ C z p.2) (ρ p.2) p.1)
      (Metric.ball 0 r ×ˢ Metric.ball 1 ε) := by
  rintro ⟨z₀, x₀⟩ ⟨hz₀, hx₀⟩
  have hU_open : IsOpen (Metric.ball (0 : ℂ) r ×ˢ Metric.ball (1 : ℂ) ε) :=
    Metric.isOpen_ball.prod Metric.isOpen_ball
  by_cases hzx : z₀ = ρ x₀
  · let g : ℂ × ℂ → ℂ := fun q ↦
      fderiv ℂ (fun p : ℂ × ℂ ↦ C p.1 p.2) (ρ q.2 + q.1, q.2) (1, 0)
    have hg_an : AnalyticAt ℂ g (0, x₀) := by
      have hfderiv : AnalyticAt ℂ (fderiv ℂ (fun p : ℂ × ℂ ↦ C p.1 p.2)) (ρ x₀ + 0, x₀) := by
        simpa [add_zero] using hC_an.fderiv (ρ x₀, x₀) ⟨(hρ_mem x₀ hx₀).1, hx₀⟩
      have hpair : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ (ρ q.2 + q.1, q.2)) (0, x₀) :=
        (((hρ_an x₀ hx₀).comp (analyticAt_snd (p := ((0 : ℂ), x₀)))).add
          analyticAt_fst).prod analyticAt_snd
      exact ((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ℂ))).analyticAt _).comp
        (hfderiv.comp_of_eq hpair (by simp))
    let L : ℝ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := fun t ↦
      ((t : ℂ) • ContinuousLinearMap.id ℂ ℂ).prodMap (ContinuousLinearMap.id ℂ ℂ)
    have hL_cont : Continuous L := (ContinuousLinearMap.prodMapL ℂ ℂ ℂ ℂ ℂ).continuous.comp
      ((Complex.continuous_ofReal.smul
        (continuous_const (y := ContinuousLinearMap.id ℂ ℂ))).prodMk continuous_const)
    have hL_norm : ∀ᵐ t, t ∈ Set.uIoc (0 : ℝ) 1 → ‖L t‖ ≤ 1 :=
      Filter.Eventually.of_forall fun t ht ↦ by
        rw [Set.uIoc_of_le zero_le_one] at ht
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ ?_
        have h1 : ‖(t : ℂ) * q.1‖ ≤ ‖q‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1.le]
          exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (norm_fst_le q)
        simpa [L, Prod.norm_def] using max_le h1 (norm_snd_le q)
    have hint_an : AnalyticAt ℂ
        (fun q : ℂ × ℂ ↦ ∫ t in (0 : ℝ)..1, g ((0, x₀) + L t (q - (0, x₀)))) (0, x₀) :=
      hg_an.intervalIntegral_comp hL_cont.aestronglyMeasurable hL_norm
    have hcomp_an : AnalyticAt ℂ
        (fun p : ℂ × ℂ ↦ -ρ p.2 *
          ∫ t in (0 : ℝ)..1, g ((0, x₀) + L t ((p.1 - ρ p.2, p.2) - (0, x₀)))) (z₀, x₀) :=
      ((hρ_an x₀ hx₀).comp analyticAt_snd).neg.mul (hint_an.comp_of_eq
        ((analyticAt_fst.sub ((hρ_an x₀ hx₀).comp analyticAt_snd)).prod analyticAt_snd)
        (by simp [hzx]))
    refine hcomp_an.congr ?_
    filter_upwards [hU_open.mem_nhds ⟨hz₀, hx₀⟩] with p ⟨hzp, hxp⟩
    have hCp_diff : DifferentiableOn ℂ (fun z ↦ C z p.2) (Metric.ball 0 r) := fun z hz ↦
      ((hC_an (z, p.2) ⟨hz, hxp⟩).comp₂ analyticAt_id
        analyticAt_const).differentiableAt.differentiableWithinAt
    rw [Complex.simpleZeroQuotient_eq_neg_mul_integral hCp_diff (hρ_mem p.2 hxp).1
      (hρ_mem p.2 hxp).2.1 (hρ_mem p.2 hxp).2.2 hzp]
    congr 1; refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hmem : ρ p.2 + (t : ℂ) * (p.1 - ρ p.2) ∈ Metric.ball 0 r := by
      simpa [Complex.real_smul] using
        (convex_ball (0 : ℂ) r).add_smul_sub_mem (hρ_mem p.2 hxp).1 hzp ht
    rw [show (0, x₀) + L t ((p.1 - ρ p.2, p.2) - (0, x₀)) =
      ((t : ℂ) * (p.1 - ρ p.2), p.2) by ext <;> simp [L]]
    exact (deriv_fst_eq_fderiv (hC_an (ρ p.2 + (t : ℂ) * (p.1 - ρ p.2), p.2) ⟨hmem, hxp⟩)).symm
  · have hρ0 : ρ x₀ ≠ 0 := (hρ_mem x₀ hx₀).2.1
    have hden0 : 1 - z₀ / ρ x₀ ≠ 0 :=
      fun h0 ↦ hzx ((div_eq_one_iff_eq hρ0).mp (sub_eq_zero.mp h0).symm)
    have hdiv_an : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ C p.1 p.2 / (1 - p.1 / ρ p.2)) (z₀, x₀) :=
      (hC_an (z₀, x₀) ⟨hz₀, hx₀⟩).div
        (analyticAt_const.sub (analyticAt_fst.div ((hρ_an x₀ hx₀).comp analyticAt_snd) hρ0)) hden0
    refine hdiv_an.congr ?_
    have hne : ∀ᶠ p : ℂ × ℂ in 𝓝 (z₀, x₀), p.1 - ρ p.2 ≠ 0 :=
      (continuousAt_fst.sub ((hρ_an x₀ hx₀).continuousAt.comp continuousAt_snd)).eventually_ne
        (sub_ne_zero.mpr hzx)
    filter_upwards [hne] with p hp
    exact (Complex.simpleZeroQuotient_of_ne (C := fun z ↦ C z p.2) (sub_ne_zero.mp hp)).symm

/-- Joint analyticity of `(z, x) ↦ Complex.holomorphicLogOnBall (fun w ↦ Q w x) (L₀ x) z` on
`Metric.ball 0 r ×ˢ Metric.ball 1 ε`. -/
theorem analyticOnNhd_holomorphicLogOnBall_prod {Q : ℂ → ℂ → ℂ} {L₀ : ℂ → ℂ} {r ε : ℝ}
    (hQ_an : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ Q p.1 p.2) (Metric.ball 0 r ×ˢ Metric.ball 1 ε))
    (hQ_ne : ∀ x ∈ Metric.ball (1 : ℂ) ε, ∀ z ∈ Metric.ball 0 r, Q z x ≠ 0)
    (hL₀_an : AnalyticOnNhd ℂ L₀ (Metric.ball 1 ε))
    (hL₀ : ∀ x ∈ Metric.ball (1 : ℂ) ε, Complex.exp (L₀ x) = Q 0 x) :
    AnalyticOnNhd ℂ
      (fun p : ℂ × ℂ ↦ Complex.holomorphicLogOnBall (fun z ↦ Q z p.2) (L₀ p.2) p.1)
      (Metric.ball 0 r ×ˢ Metric.ball 1 ε) := by
  let U : Set (ℂ × ℂ) := Metric.ball 0 r ×ˢ Metric.ball 1 ε
  have hU_open : IsOpen U := Metric.isOpen_ball.prod Metric.isOpen_ball
  let L : ℂ × ℂ → ℂ := fun p ↦ Complex.holomorphicLogOnBall (fun z ↦ Q z p.2) (L₀ p.2) p.1
  have hQ_diff : ∀ x ∈ Metric.ball (1 : ℂ) ε,
      DifferentiableOn ℂ (fun z ↦ Q z x) (Metric.ball 0 r) := fun x hx z hz ↦
    ((hQ_an (z, x) ⟨hz, hx⟩).comp₂ analyticAt_id
      analyticAt_const).differentiableAt.differentiableWithinAt
  have hL_cont : ContinuousOn L U := by
    have hdQ_cont : ContinuousOn (fun p : ℂ × ℂ ↦
        fderiv ℂ (fun q : ℂ × ℂ ↦ Q q.1 q.2) p (1, 0)) U := fun p hp ↦
      ((hQ_an.fderiv p hp).continuousAt.clm_apply continuousAt_const).continuousWithinAt
    rw [continuousOn_iff_continuous_domRestrict]
    let proj := Set.projIcc (0 : ℝ) 1 zero_le_one
    let F : U → ℝ → ℂ := fun p t ↦
      p.val.1 * fderiv ℂ (fun q : ℂ × ℂ ↦ Q q.1 q.2) (((proj t : ℝ) : ℂ) * p.val.1, p.val.2)
          (1, 0) /
        Q (((proj t : ℝ) : ℂ) * p.val.1) p.val.2
    have hF_mem : ∀ p : U × ℝ, (((proj p.2 : ℝ) : ℂ) * p.1.val.1, p.1.val.2) ∈ U := fun p ↦
      ⟨Complex.norm_ofReal_mul_lt_of_mem_ball p.1.property.1 (proj p.2).property.1
          (proj p.2).property.2, p.1.property.2⟩
    have hF_cont : Continuous F.uncurry := by
      have hmap : Continuous (fun p : U × ℝ ↦ (((proj p.2 : ℝ) : ℂ) * p.1.val.1, p.1.val.2)) :=
        ((Complex.continuous_ofReal.comp (continuous_subtypeVal.comp
          (continuous_projIcc.comp continuous_snd))).mul
          (continuous_fst.comp (continuous_subtypeVal.comp continuous_fst))).prodMk
          (continuous_snd.comp (continuous_subtypeVal.comp continuous_fst))
      exact ((continuous_fst.comp (continuous_subtypeVal.comp continuous_fst)).mul
        (hdQ_cont.comp_continuous hmap hF_mem)).div
        (hQ_an.continuousOn.comp_continuous hmap hF_mem) fun p ↦
          hQ_ne _ (hF_mem p).2 _ (hF_mem p).1
    have hint_cont : Continuous (fun p : U ↦ L₀ p.val.2 + ∫ t in (0 : ℝ)..1, F p t) :=
      ((hL₀_an.continuousOn.comp_continuous (continuous_snd.comp continuous_subtypeVal)
        fun p ↦ p.property.2)).add
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_cont 0 1)
    refine hint_cont.congr fun p ↦ ?_
    dsimp only [Set.domRestrict_apply, L, Complex.holomorphicLogOnBall]; congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have ht_mem : ((t : ℂ) * p.val.1, p.val.2) ∈ U :=
      ⟨Complex.norm_ofReal_mul_lt_of_mem_ball p.property.1 ht.1 ht.2, p.property.2⟩
    simp only [F, proj, Set.projIcc_of_mem zero_le_one ht]
    rw [deriv_fst_eq_fderiv (hQ_an _ ht_mem)]
  rintro ⟨z₀, x₀⟩ ⟨hz₀, hx₀⟩
  have hstrip : ∀ᶠ p in 𝓝 (z₀, x₀), |(L p - L (z₀, x₀)).im| < Real.pi :=
    ((continuous_abs.comp Complex.continuous_im).continuousAt.comp
      ((hL_cont.continuousAt (hU_open.mem_nhds ⟨hz₀, hx₀⟩)).sub continuousAt_const))
      (Iio_mem_nhds (by simpa [L] using Real.pi_pos))
  have hev_eq : L =ᶠ[𝓝 (z₀, x₀)] fun p ↦ L (z₀, x₀) + Complex.log (Q p.1 p.2 / Q z₀ x₀) := by
    filter_upwards [hstrip, hU_open.mem_nhds ⟨hz₀, hx₀⟩] with p hp_im ⟨hzp, hxp⟩
    have h_abs := abs_lt.mp hp_im
    have hexp_sub : Complex.exp (L p - L (z₀, x₀)) = Q p.1 p.2 / Q z₀ x₀ := by
      rw [Complex.exp_sub, Complex.exp_holomorphicLogOnBall (hQ_diff p.2 hxp) (hQ_ne p.2 hxp)
        (hL₀ p.2 hxp) hzp, Complex.exp_holomorphicLogOnBall (hQ_diff x₀ hx₀) (hQ_ne x₀ hx₀)
        (hL₀ x₀ hx₀) hz₀]
    rw [← hexp_sub, Complex.log_exp h_abs.1 h_abs.2.le]; ring
  have hdiv_slit : Q z₀ x₀ / Q z₀ x₀ ∈ Complex.slitPlane := by
    rw [div_self (hQ_ne x₀ hx₀ z₀ hz₀)]; exact Complex.one_mem_slitPlane
  exact ((analyticAt_const.add (((hQ_an (z₀, x₀) ⟨hz₀, hx₀⟩).div analyticAt_const
    (hQ_ne x₀ hx₀ z₀ hz₀)).clog hdiv_slit)).congr hev_eq.symm)

/-- Simple-zero holomorphic log multiplier `B(z, x) * exp (-κ * L(z, x))`, where `L(·, x)` is the
radial holomorphic logarithm of the simple-zero quotient `C(z, x) / (1 - z / ρ(x))` normalized by
`L(0, x) = L₀(x)`. -/
@[expose]
noncomputable def simpleZeroLogFactor (B C : ℂ → ℂ → ℂ) (ρ L₀ : ℂ → ℂ) (κ : ℂ) : ℂ → ℂ → ℂ :=
  fun z x ↦ B z x * Complex.exp (-κ * Complex.holomorphicLogOnBall
    (Complex.simpleZeroQuotient (fun w ↦ C w x) (ρ x)) (L₀ x) z)

/-- Unfolding formula for `Combinatorics.Analytic.simpleZeroLogFactor`. -/
theorem simpleZeroLogFactor_def (B C : ℂ → ℂ → ℂ) (ρ L₀ : ℂ → ℂ) (κ : ℂ) :
    simpleZeroLogFactor B C ρ L₀ κ =
      fun z x ↦ B z x * Complex.exp (-κ * Complex.holomorphicLogOnBall
        (Complex.simpleZeroQuotient (fun w ↦ C w x) (ρ x)) (L₀ x) z) := rfl

@[simp, grind =]
theorem simpleZeroLogFactor_apply (B C : ℂ → ℂ → ℂ) (ρ L₀ : ℂ → ℂ) (κ z x : ℂ) :
    simpleZeroLogFactor B C ρ L₀ κ z x =
      B z x * Complex.exp (-κ * Complex.holomorphicLogOnBall
        (Complex.simpleZeroQuotient (fun w ↦ C w x) (ρ x)) (L₀ x) z) := rfl

theorem simpleZeroLogFactor_zero (B C : ℂ → ℂ → ℂ) (ρ L₀ : ℂ → ℂ) (κ x : ℂ) :
    simpleZeroLogFactor B C ρ L₀ κ 0 x = B 0 x * Complex.exp (-κ * L₀ x) := by simp

/-- Joint analyticity of `(z, x) ↦ simpleZeroLogFactor B C ρ L₀ κ z x` on
`Metric.ball 0 r ×ˢ Metric.ball 1 ε`. -/
theorem analyticOnNhd_simpleZeroLogFactor_prod {B C : ℂ → ℂ → ℂ} {ρ L₀ : ℂ → ℂ} {r ε : ℝ}
    (hB_an : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ B p.1 p.2) (Metric.ball 0 r ×ˢ Metric.ball 1 ε))
    (hC_an : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ C p.1 p.2) (Metric.ball 0 r ×ˢ Metric.ball 1 ε))
    (hρ_an : AnalyticOnNhd ℂ ρ (Metric.ball 1 ε))
    (hL₀_an : AnalyticOnNhd ℂ L₀ (Metric.ball 1 ε))
    (hC_root : ∀ x ∈ Metric.ball (1 : ℂ) ε,
      ρ x ∈ Metric.ball 0 r ∧ ρ x ≠ 0 ∧ C (ρ x) x = 0 ∧
        deriv (fun z ↦ C z x) (ρ x) ≠ 0 ∧ ∀ z ∈ Metric.ball 0 r, C z x = 0 → z = ρ x)
    (hL₀ : ∀ x ∈ Metric.ball (1 : ℂ) ε, Complex.exp (L₀ x) = C 0 x) (κ : ℂ) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ simpleZeroLogFactor B C ρ L₀ κ p.1 p.2)
      (Metric.ball 0 r ×ˢ Metric.ball 1 ε) := by
  have hQ_an := analyticOnNhd_simpleZeroQuotient_prod hC_an hρ_an
    fun x hx ↦ ⟨(hC_root x hx).1, (hC_root x hx).2.1, (hC_root x hx).2.2.1⟩
  have hL_an := analyticOnNhd_holomorphicLogOnBall_prod hQ_an
    (fun x hx z hz ↦ Complex.simpleZeroQuotient_ne_zero (hC_root x hx).2.1
      (hC_root x hx).2.2.2.1 (hC_root x hx).2.2.2.2 hz)
    hL₀_an fun x hx ↦ by simpa [Complex.simpleZeroQuotient_zero (hC_root x hx).2.1] using hL₀ x hx
  intro p hp
  exact (hB_an p hp).mul ((analyticAt_const.neg.mul (hL_an p hp)).cexp)

/-- Analyticity of the simple-zero log multiplier evaluated along `x ↦ (ρ x, x)`. -/
theorem analyticOnNhd_eval_simpleZero_log_factor {B C : ℂ → ℂ → ℂ} {ρ L₀ : ℂ → ℂ} {r ε : ℝ}
    (hB_an : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ B p.1 p.2) (Metric.ball 0 r ×ˢ Metric.ball 1 ε))
    (hC_an : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ C p.1 p.2) (Metric.ball 0 r ×ˢ Metric.ball 1 ε))
    (hρ_an : AnalyticOnNhd ℂ ρ (Metric.ball 1 ε))
    (hL₀_an : AnalyticOnNhd ℂ L₀ (Metric.ball 1 ε))
    (hC_root : ∀ x ∈ Metric.ball (1 : ℂ) ε,
      ρ x ∈ Metric.ball 0 r ∧ ρ x ≠ 0 ∧ C (ρ x) x = 0 ∧
        deriv (fun z ↦ C z x) (ρ x) ≠ 0 ∧ ∀ z ∈ Metric.ball 0 r, C z x = 0 → z = ρ x)
    (hL₀ : ∀ x ∈ Metric.ball (1 : ℂ) ε, Complex.exp (L₀ x) = C 0 x) (κ : ℂ) :
    AnalyticOnNhd ℂ (fun x ↦ simpleZeroLogFactor B C ρ L₀ κ (ρ x) x) (Metric.ball 1 ε) := by
  have hG_an := analyticOnNhd_simpleZeroLogFactor_prod hB_an hC_an hρ_an hL₀_an hC_root hL₀ κ
  intro x hx
  exact (hG_an _ ⟨(hC_root x hx).1, hx⟩).comp₂ (hρ_an x hx) analyticAt_id

/-- **Uniform ratio extraction for perturbed algebraic singularities.** Given families `A, B, C`
holomorphic in `z ∈ Metric.ball 0 r` for `x ∈ Metric.closedBall 1 δ₁`, a moving unique simple zero
`ρ x` of `C(·, x)` with `0 < ‖ρ 1‖ < r₁ < r`, a non-nonpositive-integer exponent `κ ∉ -ℕ`, and
uniform bounds on `A` and `G := simpleZeroLogFactor B C ρ L₀ κ` on `Metric.ball 0 r₁`, the ratio
of `n`-th Taylor coefficients of `z ↦ A z x + G z x * (1 - z / ρ x) ^ (-κ)` at `x` versus `1`
matches `(G (ρ x) x / G (ρ 1) 1) * (ρ 1 / ρ x) ^ n` uniformly to relative order `O(1 / n)` on a
neighborhood `Metric.closedBall 1 δ` of `1`. -/
theorem uniform_algebraic_singularity_ratio
    {A B C : ℂ → ℂ → ℂ} {ρ L₀ : ℂ → ℂ} {κ : ℂ} {r ε r₁ δ₁ M_A M_G : ℝ}
    (hr₁ : ‖ρ 1‖ < r₁) (hr₁_lt : r₁ < r) (hδ₁ : 0 < δ₁) (hδ₁_lt : δ₁ < ε)
    (hρ_an : AnalyticOnNhd ℂ ρ (Metric.ball 1 ε)) (hρ1_pos : 0 < ‖ρ 1‖)
    (hκ : ∀ k : ℕ, κ ≠ -(k : ℂ))
    (hA_diff : ∀ x ∈ Metric.closedBall (1 : ℂ) δ₁,
      DifferentiableOn ℂ (fun z ↦ A z x) (Metric.ball 0 r))
    (hA_bdd : ∀ x ∈ Metric.closedBall (1 : ℂ) δ₁, ∀ z ∈ Metric.ball 0 r₁, ‖A z x‖ ≤ M_A)
    (hB_diff : ∀ x ∈ Metric.closedBall (1 : ℂ) δ₁,
      DifferentiableOn ℂ (fun z ↦ B z x) (Metric.ball 0 r))
    (hC_diff : ∀ x ∈ Metric.closedBall (1 : ℂ) δ₁,
      DifferentiableOn ℂ (fun z ↦ C z x) (Metric.ball 0 r))
    (hC_root : ∀ x ∈ Metric.closedBall (1 : ℂ) δ₁,
      ρ x ∈ Metric.ball 0 r ∧ ρ x ≠ 0 ∧ C (ρ x) x = 0 ∧
        deriv (fun z ↦ C z x) (ρ x) ≠ 0 ∧ ∀ z ∈ Metric.ball 0 r, C z x = 0 → z = ρ x)
    (hL₀ : ∀ x ∈ Metric.closedBall (1 : ℂ) δ₁, Complex.exp (L₀ x) = C 0 x)
    (hG_bdd : ∀ x ∈ Metric.closedBall (1 : ℂ) δ₁, ∀ z ∈ Metric.ball 0 r₁,
      ‖simpleZeroLogFactor B C ρ L₀ κ z x‖ ≤ M_G)
    (hG_an : AnalyticOnNhd ℂ (fun x ↦ simpleZeroLogFactor B C ρ L₀ κ (ρ x) x) (Metric.ball 1 δ₁))
    (hB1 : B (ρ 1) 1 ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₁ ∧ ∃ C_unif > 0,
      AnalyticOnNhd ℂ
        (fun x ↦ simpleZeroLogFactor B C ρ L₀ κ (ρ x) x /
          simpleZeroLogFactor B C ρ L₀ κ (ρ 1) 1) (Metric.ball 1 δ) ∧
      simpleZeroLogFactor B C ρ L₀ κ (ρ 1) 1 ≠ 0 ∧
      ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (1 : ℂ) δ,
        ‖(iteratedDeriv n (fun z ↦
            A z x + simpleZeroLogFactor B C ρ L₀ κ z x * (1 - z / ρ x) ^ (-κ)) 0 / (n ! : ℂ)) /
          (iteratedDeriv n (fun z ↦
            A z 1 + simpleZeroLogFactor B C ρ L₀ κ z 1 * (1 - z / ρ 1) ^ (-κ)) 0 / (n ! : ℂ)) /
          ((simpleZeroLogFactor B C ρ L₀ κ (ρ x) x /
            simpleZeroLogFactor B C ρ L₀ κ (ρ 1) 1) * (ρ 1 / ρ x) ^ n) - 1‖ ≤
          C_unif / (n : ℝ) := by
  set G := simpleZeroLogFactor B C ρ L₀ κ
  have h1_cball : (1 : ℂ) ∈ Metric.closedBall (1 : ℂ) δ₁ := Metric.mem_closedBall_self hδ₁.le
  have hr₁_pos : 0 < r₁ := hρ1_pos.trans hr₁
  have hMA : 0 ≤ M_A := (norm_nonneg _).trans (hA_bdd 1 h1_cball 0 (Metric.mem_ball_self hr₁_pos))
  have hMG : 0 ≤ M_G := (norm_nonneg _).trans (hG_bdd 1 h1_cball 0 (Metric.mem_ball_self hr₁_pos))
  have hG1_ne : G (ρ 1) 1 ≠ 0 := by
    rw [show G (ρ 1) 1 = _ from simpleZeroLogFactor_apply ..]
    exact mul_ne_zero hB1 (Complex.exp_ne_zero _)
  have hG1_pos : 0 < ‖G (ρ 1) 1‖ := norm_pos_iff.mpr hG1_ne
  let q : ℝ := (‖ρ 1‖ + r₁) / (2 * r₁)
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by rw [div_lt_one (by positivity)]; linarith
  obtain ⟨δ_ρ, hδ_ρ, hρ_near⟩ := Metric.continuousAt_iff.mp
    (hρ_an 1 (Metric.mem_ball_self (hδ₁.trans hδ₁_lt))).continuousAt
    (min (‖ρ 1‖ / 2) ((r₁ - ‖ρ 1‖) / 2)) (lt_min (by positivity) (by linarith))
  obtain ⟨δ_G, hδ_G, hG_near⟩ := Metric.continuousAt_iff.mp
    (hG_an 1 (Metric.mem_ball_self hδ₁)).continuousAt (‖G (ρ 1) 1‖ / 2) (by positivity)
  let δ : ℝ := min δ₁ (min (δ_ρ / 2) (δ_G / 2))
  have hδ_pos : 0 < δ := lt_min hδ₁ (lt_min (by positivity) (by positivity))
  have hδ_le : δ ≤ δ₁ := min_le_left _ _
  obtain ⟨C_err, hC_err, N₀, hcoeff⟩ :=
    exists_norm_taylorCoeff_add_cpow_sub_le hMA hMG hq0 hq1 hκ
  let C_unif : ℝ := 10 * C_err / ‖G (ρ 1) 1‖
  refine ⟨δ, hδ_pos, hδ_le, C_unif, by positivity,
    fun x hx ↦ (hG_an x (Metric.ball_subset_ball hδ_le hx)).div analyticAt_const hG1_ne,
    hG1_ne, ?_⟩
  obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt (show 0 < ‖G (ρ 1) 1‖ / (2 * C_err) by positivity)
  rw [eventually_atTop]
  refine ⟨max N₀ (N₁ + 1), fun n hn x hx ↦ ?_⟩
  have hx₁ : x ∈ Metric.closedBall (1 : ℂ) δ₁ := Metric.closedBall_subset_closedBall hδ_le hx
  have hdist_x : dist x 1 ≤ δ := Metric.mem_closedBall.mp hx
  have hρx_diff : ‖ρ x - ρ 1‖ < min (‖ρ 1‖ / 2) ((r₁ - ‖ρ 1‖) / 2) :=
    Complex.dist_eq (ρ x) (ρ 1) ▸ hρ_near (hdist_x.trans_lt (lt_of_le_of_lt (min_le_right _ _)
      (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_ρ))))
  have hGx_diff : ‖G (ρ x) x - G (ρ 1) 1‖ < ‖G (ρ 1) 1‖ / 2 :=
    Complex.dist_eq (G (ρ x) x) (G (ρ 1) 1) ▸ hG_near (hdist_x.trans_lt
      (lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_G))))
  have hρx_pos : 0 < ‖ρ x‖ := by
    have := norm_sub_norm_le (ρ 1) (ρ x); rw [norm_sub_rev] at this
    linarith [min_le_left (‖ρ 1‖ / 2) ((r₁ - ‖ρ 1‖) / 2)]
  have hqr : q * r₁ = (‖ρ 1‖ + r₁) / 2 := by dsimp [q]; field_simp
  have hρx_le : ‖ρ x‖ ≤ q * r₁ := by
    have htri : ‖ρ x‖ ≤ ‖ρ 1‖ + ‖ρ x - ρ 1‖ := by simpa using norm_add_le (ρ 1) (ρ x - ρ 1)
    linarith [min_le_right (‖ρ 1‖ / 2) ((r₁ - ‖ρ 1‖) / 2)]
  have hGx_low : ‖G (ρ 1) 1‖ / 2 ≤ ‖G (ρ x) x‖ := by
    have := norm_sub_norm_le (G (ρ 1) 1) (G (ρ x) x); rw [norm_sub_rev] at this; linarith
  have hGx_high : ‖G (ρ x) x‖ ≤ 3 / 2 * ‖G (ρ 1) 1‖ := by
    have htri : ‖G (ρ x) x‖ ≤ ‖G (ρ 1) 1‖ + ‖G (ρ x) x - G (ρ 1) 1‖ := by
      simpa using norm_add_le (G (ρ 1) 1) (G (ρ x) x - G (ρ 1) 1)
    linarith
  have hsub : Metric.ball (0 : ℂ) r₁ ⊆ Metric.ball (0 : ℂ) r := Metric.ball_subset_ball hr₁_lt.le
  have hG_diff : ∀ y ∈ Metric.closedBall (1 : ℂ) δ₁,
      DifferentiableOn ℂ (fun z ↦ G z y) (Metric.ball 0 r₁) := fun y hy ↦
    (hB_diff y hy |>.mono hsub).mul
      ((Complex.analyticOnNhd_cexp_neg_mul_holomorphicLogOnBall (hC_diff y hy) (hC_root y hy).1
        (hC_root y hy).2.1 (hC_root y hy).2.2.1 (hC_root y hy).2.2.2.1 (hC_root y hy).2.2.2.2
        (hL₀ y hy) κ).differentiableOn.mono hsub)
  have hx_err := hcoeff ((hA_diff x hx₁).mono hsub) (hG_diff x hx₁)
    (fun z hz ↦ hA_bdd x hx₁ z hz) (fun z hz ↦ hG_bdd x hx₁ z hz) hρx_pos hρx_le n
    ((le_max_left _ _).trans hn)
  have h1_err := hcoeff ((hA_diff 1 h1_cball).mono hsub) (hG_diff 1 h1_cball)
    (fun z hz ↦ hA_bdd 1 h1_cball z hz) (fun z hz ↦ hG_bdd 1 h1_cball z hz) hρ1_pos
    (by linarith) n ((le_max_left _ _).trans hn)
  have hN₁' : N₁ + 1 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have herr_half : C_err / (n : ℝ) ≤ ‖G (ρ 1) 1‖ / 2 := by
    have hn_ge : ((N₁ : ℝ) + 1) ≤ n := by exact_mod_cast hN₁'
    have h1div : (1 : ℝ) / (n : ℝ) < ‖G (ρ 1) 1‖ / (2 * C_err) :=
      (one_div_le_one_div_of_le (by positivity) hn_ge).trans_lt (by simpa using hN₁)
    rw [div_lt_div_iff₀ hn_pos (by positivity)] at h1div
    rw [div_le_div_iff₀ hn_pos zero_lt_two]; linarith
  set u := (iteratedDeriv n (fun z ↦ A z x + G z x * (1 - z / ρ x) ^ (-κ)) 0 / (n ! : ℂ)) /
    (Ring.multichoose κ n * (ρ x)⁻¹ ^ n)
  set u₁ := (iteratedDeriv n (fun z ↦ A z 1 + G z 1 * (1 - z / ρ 1) ^ (-κ)) 0 / (n ! : ℂ)) /
    (Ring.multichoose κ n * (ρ 1)⁻¹ ^ n)
  have hu₁_low : ‖G (ρ 1) 1‖ / 2 ≤ ‖u₁‖ := by
    have := norm_sub_norm_le (G (ρ 1) 1) u₁; rw [norm_sub_rev] at this; linarith
  have hu₁_ne : u₁ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hGx_ne : G (ρ x) x ≠ 0 := norm_pos_iff.mp (by linarith)
  have halg : (iteratedDeriv n (fun z ↦ A z x + G z x * (1 - z / ρ x) ^ (-κ)) 0 / (n ! : ℂ)) /
      (iteratedDeriv n (fun z ↦ A z 1 + G z 1 * (1 - z / ρ 1) ^ (-κ)) 0 / (n ! : ℂ)) /
      ((G (ρ x) x / G (ρ 1) 1) * (ρ 1 / ρ x) ^ n) - 1 =
      ((u - G (ρ x) x) * G (ρ 1) 1 + G (ρ x) x * (G (ρ 1) 1 - u₁)) / (u₁ * G (ρ x) x) := by
    have hmc_ne : Ring.multichoose κ n ≠ 0 := multichoose_ne_zero hκ n
    have hρx_ne : ρ x ≠ 0 := norm_pos_iff.mp hρx_pos
    have hρ1_ne : ρ 1 ≠ 0 := norm_pos_iff.mp hρ1_pos
    have hf_eq : iteratedDeriv n (fun z ↦ A z x + G z x * (1 - z / ρ x) ^ (-κ)) 0 / (n ! : ℂ) =
        u * (Ring.multichoose κ n * (ρ x)⁻¹ ^ n) :=
      (div_mul_cancel₀ _ (mul_ne_zero hmc_ne (pow_ne_zero _ (inv_ne_zero hρx_ne)))).symm
    have hf1_eq : iteratedDeriv n (fun z ↦ A z 1 + G z 1 * (1 - z / ρ 1) ^ (-κ)) 0 / (n ! : ℂ) =
        u₁ * (Ring.multichoose κ n * (ρ 1)⁻¹ ^ n) :=
      (div_mul_cancel₀ _ (mul_ne_zero hmc_ne (pow_ne_zero _ (inv_ne_zero hρ1_ne)))).symm
    rw [hf_eq, hf1_eq, div_pow, inv_pow, inv_pow]; field_simp; ring
  rw [halg, norm_div]
  have hnum : ‖(u - G (ρ x) x) * G (ρ 1) 1 + G (ρ x) x * (G (ρ 1) 1 - u₁)‖ ≤
      5 / 2 * ‖G (ρ 1) 1‖ * (C_err / (n : ℝ)) := by
    calc _ ≤ ‖u - G (ρ x) x‖ * ‖G (ρ 1) 1‖ + ‖G (ρ x) x‖ * ‖G (ρ 1) 1 - u₁‖ :=
          (norm_add_le _ _).trans (by simp only [norm_mul, le_rfl])
      _ = ‖u - G (ρ x) x‖ * ‖G (ρ 1) 1‖ + ‖G (ρ x) x‖ * ‖u₁ - G (ρ 1) 1‖ := by
          rw [norm_sub_rev (G (ρ 1) 1) u₁]
      _ ≤ (C_err / (n : ℝ)) * ‖G (ρ 1) 1‖ + (3 / 2 * ‖G (ρ 1) 1‖) * (C_err / (n : ℝ)) := by gcongr
      _ = 5 / 2 * ‖G (ρ 1) 1‖ * (C_err / (n : ℝ)) := by ring
  have hden : ‖G (ρ 1) 1‖ ^ 2 / 4 ≤ ‖u₁ * G (ρ x) x‖ := by
    rw [norm_mul u₁ (G (ρ x) x)]
    nlinarith [mul_le_mul hu₁_low hGx_low (by positivity) (by positivity)]
  calc _ ≤ (5 / 2 * ‖G (ρ 1) 1‖ * (C_err / (n : ℝ))) / (‖G (ρ 1) 1‖ ^ 2 / 4) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = C_unif / (n : ℝ) := by dsimp [C_unif]; field_simp; ring

/-- Jointly analytic version of `uniform_algebraic_singularity_ratio`: derives all uniform bounds
and analyticity of `simpleZeroLogFactor` from joint analyticity of `A, B, C` on
`Metric.ball 0 r ×ˢ Metric.ball 1 ε` and analyticity of `ρ, L₀` on `Metric.ball 1 ε`. -/
theorem uniform_algebraic_singularity_ratio_of_analytic
    {A B C : ℂ → ℂ → ℂ} {ρ L₀ : ℂ → ℂ} {κ : ℂ} {r ε : ℝ}
    (hε : 0 < ε) (hρ1_pos : 0 < ‖ρ 1‖) (hρ1_lt : ‖ρ 1‖ < r) (hκ : ∀ k : ℕ, κ ≠ -(k : ℂ))
    (hA_an : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ A p.1 p.2) (Metric.ball 0 r ×ˢ Metric.ball 1 ε))
    (hB_an : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ B p.1 p.2) (Metric.ball 0 r ×ˢ Metric.ball 1 ε))
    (hC_an : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ C p.1 p.2) (Metric.ball 0 r ×ˢ Metric.ball 1 ε))
    (hρ_an : AnalyticOnNhd ℂ ρ (Metric.ball 1 ε))
    (hL₀_an : AnalyticOnNhd ℂ L₀ (Metric.ball 1 ε))
    (hC_root : ∀ x ∈ Metric.ball (1 : ℂ) ε,
      C (ρ x) x = 0 ∧ deriv (fun z ↦ C z x) (ρ x) ≠ 0 ∧ ∀ z ∈ Metric.ball 0 r, C z x = 0 → z = ρ x)
    (hL₀ : ∀ x ∈ Metric.ball (1 : ℂ) ε, Complex.exp (L₀ x) = C 0 x)
    (hB1 : B (ρ 1) 1 ≠ 0) :
    ∃ δ > 0, δ < ε ∧ ∃ C_unif > 0,
      AnalyticOnNhd ℂ
        (fun x ↦ simpleZeroLogFactor B C ρ L₀ κ (ρ x) x /
          simpleZeroLogFactor B C ρ L₀ κ (ρ 1) 1) (Metric.ball 1 δ) ∧
      simpleZeroLogFactor B C ρ L₀ κ (ρ 1) 1 ≠ 0 ∧
      ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (1 : ℂ) δ,
        ‖(iteratedDeriv n (fun z ↦
            A z x + simpleZeroLogFactor B C ρ L₀ κ z x * (1 - z / ρ x) ^ (-κ)) 0 / (n ! : ℂ)) /
          (iteratedDeriv n (fun z ↦
            A z 1 + simpleZeroLogFactor B C ρ L₀ κ z 1 * (1 - z / ρ 1) ^ (-κ)) 0 / (n ! : ℂ)) /
          ((simpleZeroLogFactor B C ρ L₀ κ (ρ x) x /
            simpleZeroLogFactor B C ρ L₀ κ (ρ 1) 1) * (ρ 1 / ρ x) ^ n) - 1‖ ≤
          C_unif / (n : ℝ) := by
  let r₁ : ℝ := (‖ρ 1‖ + r) / 2
  have hr₁ : ‖ρ 1‖ < r₁ := by dsimp [r₁]; linarith
  have hr₁_lt : r₁ < r := by dsimp [r₁]; linarith
  obtain ⟨δ₀, hδ₀, hρ_near⟩ := Metric.continuousAt_iff.mp
    (hρ_an 1 (Metric.mem_ball_self hε)).continuousAt
    (min (‖ρ 1‖ / 2) ((r - ‖ρ 1‖) / 2)) (lt_min (by positivity) (by linarith))
  let δ₂ : ℝ := min ε δ₀; have hδ₂ : 0 < δ₂ := lt_min hε hδ₀
  let δ₁ : ℝ := δ₂ / 2; have hδ₁ : 0 < δ₁ := by positivity
  have hδ₁_lt : δ₁ < ε := (half_lt_self hδ₂).trans_le (min_le_left _ _)
  have hρ_sub : ∀ x ∈ Metric.ball (1 : ℂ) δ₂, ρ x ∈ Metric.ball 0 r ∧ ρ x ≠ 0 := fun x hx ↦ by
    have hdiff : ‖ρ x - ρ 1‖ < min (‖ρ 1‖ / 2) ((r - ‖ρ 1‖) / 2) :=
      Complex.dist_eq (ρ x) (ρ 1) ▸ hρ_near (lt_of_lt_of_le (Metric.mem_ball.mp hx)
        (min_le_right ε δ₀))
    refine ⟨?_, norm_pos_iff.mp ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      have htri : ‖ρ x‖ ≤ ‖ρ 1‖ + ‖ρ x - ρ 1‖ := by simpa using norm_add_le (ρ 1) (ρ x - ρ 1)
      linarith [min_le_right (‖ρ 1‖ / 2) ((r - ‖ρ 1‖) / 2)]
    · have := norm_sub_norm_le (ρ 1) (ρ x); rw [norm_sub_rev] at this
      linarith [min_le_left (‖ρ 1‖ / 2) ((r - ‖ρ 1‖) / 2)]
  have hball_sub : Metric.ball (1 : ℂ) δ₂ ⊆ Metric.ball 1 ε :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hcball_sub : Metric.closedBall (1 : ℂ) δ₁ ⊆ Metric.ball 1 δ₂ :=
    Metric.closedBall_subset_ball (half_lt_self hδ₂)
  have hG_prod_an := analyticOnNhd_simpleZeroLogFactor_prod
    (hB_an.mono (Set.prod_mono_right hball_sub)) (hC_an.mono (Set.prod_mono_right hball_sub))
    (hρ_an.mono hball_sub) (hL₀_an.mono hball_sub)
    (fun x hx ↦ ⟨(hρ_sub x hx).1, (hρ_sub x hx).2, hC_root x (hball_sub hx)⟩)
    (fun x hx ↦ hL₀ x (hball_sub hx)) κ
  let K : Set (ℂ × ℂ) := Metric.closedBall 0 r₁ ×ˢ Metric.closedBall 1 δ₁
  have hK_cpct : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hK_sub : K ⊆ Metric.ball 0 r ×ˢ Metric.ball 1 δ₂ :=
    Set.prod_mono (Metric.closedBall_subset_ball hr₁_lt) hcball_sub
  obtain ⟨M_A, hM_A⟩ := (hK_cpct.image_of_continuousOn
    ((hA_an.continuousOn.mono (Set.prod_mono (Metric.ball_subset_ball le_rfl) hball_sub)).mono
      hK_sub |>.norm)).bddAbove
  obtain ⟨M_G, hM_G⟩ := (hK_cpct.image_of_continuousOn
    ((hG_prod_an.continuousOn.mono hK_sub).norm)).bddAbove
  have hG_eval_an := analyticOnNhd_eval_simpleZero_log_factor
    (hB_an.mono (Set.prod_mono_right hball_sub)) (hC_an.mono (Set.prod_mono_right hball_sub))
    (hρ_an.mono hball_sub) (hL₀_an.mono hball_sub)
    (fun x hx ↦ ⟨(hρ_sub x hx).1, (hρ_sub x hx).2, hC_root x (hball_sub hx)⟩)
    (fun x hx ↦ hL₀ x (hball_sub hx)) κ
  have hdiff_fst : ∀ {F : ℂ → ℂ → ℂ},
      AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ F p.1 p.2) (Metric.ball 0 r ×ˢ Metric.ball 1 ε) →
      ∀ x ∈ Metric.closedBall (1 : ℂ) δ₁, DifferentiableOn ℂ (fun z ↦ F z x) (Metric.ball 0 r) :=
    fun hF x hx z hz ↦ ((hF (z, x) ⟨hz, hball_sub (hcball_sub hx)⟩).comp₂
      analyticAt_id analyticAt_const).differentiableAt.differentiableWithinAt
  obtain ⟨δ, hδ_pos, hδ_le, C_unif, hC_unif, hres⟩ := uniform_algebraic_singularity_ratio
    (M_A := M_A) (M_G := M_G) hr₁ hr₁_lt hδ₁ hδ₁_lt hρ_an hρ1_pos hκ
    (hdiff_fst hA_an) (fun x hx z hz ↦ hM_A ⟨(z, x), ⟨Metric.ball_subset_closedBall hz, hx⟩, rfl⟩)
    (hdiff_fst hB_an) (hdiff_fst hC_an)
    (fun x hx ↦ ⟨(hρ_sub x (hcball_sub hx)).1, (hρ_sub x (hcball_sub hx)).2,
      hC_root x (hball_sub (hcball_sub hx))⟩)
    (fun x hx ↦ hL₀ x (hball_sub (hcball_sub hx)))
    (fun x hx z hz ↦ hM_G ⟨(z, x), ⟨Metric.ball_subset_closedBall hz, hx⟩, rfl⟩)
    (hG_eval_an.mono (Metric.ball_subset_ball (half_le_self hδ₂.le))) hB1
  exact ⟨δ, hδ_pos, hδ_le.trans_lt hδ₁_lt, C_unif, hC_unif, hres⟩

/-- Concrete non-vacuity witness for `uniform_algebraic_singularity_ratio_of_analytic`:
`A(z, x) = 0`, `B(z, x) = 1`, `C(z, x) = 1 - x * z`, `κ = 1`, `ρ(x) = x⁻¹`. -/
theorem exists_uniform_algebraic_singularity_ratio_witness :
    ∃ (A B C : ℂ → ℂ → ℂ) (ρ L₀ : ℂ → ℂ) (κ : ℂ) (r ε : ℝ),
      0 < r ∧ 0 < ε ∧ 0 < ‖ρ 1‖ ∧ ‖ρ 1‖ < r ∧ (∀ k : ℕ, κ ≠ -(k : ℂ)) ∧
      ∃ δ > 0, δ < ε ∧ ∃ C_unif > 0,
        AnalyticOnNhd ℂ
          (fun x ↦ simpleZeroLogFactor B C ρ L₀ κ (ρ x) x /
            simpleZeroLogFactor B C ρ L₀ κ (ρ 1) 1) (Metric.ball 1 δ) ∧
        simpleZeroLogFactor B C ρ L₀ κ (ρ 1) 1 ≠ 0 ∧
        ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (1 : ℂ) δ,
          ‖(iteratedDeriv n (fun z ↦
              A z x + simpleZeroLogFactor B C ρ L₀ κ z x * (1 - z / ρ x) ^ (-κ)) 0 / (n ! : ℂ)) /
            (iteratedDeriv n (fun z ↦
              A z 1 + simpleZeroLogFactor B C ρ L₀ κ z 1 * (1 - z / ρ 1) ^ (-κ)) 0 / (n ! : ℂ)) /
            ((simpleZeroLogFactor B C ρ L₀ κ (ρ x) x /
              simpleZeroLogFactor B C ρ L₀ κ (ρ 1) 1) * (ρ 1 / ρ x) ^ n) - 1‖ ≤
            C_unif / (n : ℝ) := by
  let A : ℂ → ℂ → ℂ := fun _ _ ↦ 0
  let B : ℂ → ℂ → ℂ := fun _ _ ↦ 1
  let C : ℂ → ℂ → ℂ := fun z x ↦ 1 - x * z
  let ρ : ℂ → ℂ := fun x ↦ x⁻¹
  let L₀ : ℂ → ℂ := fun _ ↦ 0
  have hne : ∀ x ∈ Metric.ball (1 : ℂ) (1 / 2 : ℝ), x ≠ 0 := fun x hx ↦ by
    rw [Metric.mem_ball, dist_comm, Complex.dist_eq] at hx
    exact norm_pos_iff.mp (by linarith [norm_sub_norm_le (1 : ℂ) x, norm_one (α := ℂ)])
  have hκ : ∀ k : ℕ, (1 : ℂ) ≠ -(k : ℂ) := fun k h ↦ by
    have := congr_arg Complex.re h
    norm_num at this; linarith [show (0 : ℝ) ≤ k by positivity]
  have hC_root : ∀ x ∈ Metric.ball (1 : ℂ) (1 / 2 : ℝ),
      C (ρ x) x = 0 ∧ deriv (fun z ↦ C z x) (ρ x) ≠ 0 ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 2, C z x = 0 → z = ρ x := fun x hx ↦ by
    have hx0 := hne x hx
    refine ⟨by simp [C, ρ, mul_inv_cancel₀ hx0], ?_, fun z _ hz ↦ ?_⟩
    · have hd : HasDerivAt (fun z ↦ 1 - x * z) (-x) (ρ x) := by
        simpa using ((hasDerivAt_id (ρ x)).const_mul x).const_sub 1
      rw [hd.deriv]; exact neg_ne_zero.mpr hx0
    · exact eq_inv_of_mul_eq_one_right (sub_eq_zero.mp hz).symm
  obtain ⟨δ, hδ, hδ_lt, C_unif, hC_unif, hres⟩ := uniform_algebraic_singularity_ratio_of_analytic
    (A := A) (B := B) (C := C) (ρ := ρ) (L₀ := L₀) (κ := 1) (r := 2) (ε := 1 / 2)
    (by norm_num) (by simp [ρ]) (by simp [ρ]) hκ
    (fun _ _ ↦ analyticAt_const) (fun _ _ ↦ analyticAt_const)
    (fun _ _ ↦ analyticAt_const.sub (analyticAt_snd.mul analyticAt_fst))
    (fun x hx ↦ analyticAt_id.inv (hne x hx)) (fun _ _ ↦ analyticAt_const)
    hC_root (fun _ _ ↦ by simp [C, L₀]) (by simp [B])
  exact ⟨A, B, C, ρ, L₀, 1, 2, 1 / 2, by norm_num, by norm_num, by simp [ρ], by simp [ρ], hκ,
    δ, hδ, hδ_lt, C_unif, hC_unif, hres⟩

end Combinatorics.Analytic
