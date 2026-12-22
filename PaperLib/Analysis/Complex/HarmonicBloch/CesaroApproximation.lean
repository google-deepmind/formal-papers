module

public import PaperLib.Analysis.Complex.HarmonicBloch.RadialDilation

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.HolomorphicFunctions.Bounded

/-!
# Cesàro Radial Approximation and Logarithmic Boundary Tail Bounds on $\mathcal{HB}(\alpha)$

Establishes uniform interior Wirtinger derivative convergence rates for the radial dilation
operators `Complex.HarmonicBlochSpace.radialDilationCLM`, constructs the compact Cesàro radial
averages $L_n = \frac{1}{n + 1}\sum_{k = 0}^n K_{r_k}$ on `Complex.HarmonicBlochSpace α` and
`Complex.HarmonicBlochSpace.LittleHarmonicBlochSpace α`, proves the five-part uniform and
operator-norm approximation theorem (`limsup ‖id - L_n‖ ≤ 1`), and establishes the logarithmic
boundary tail bound in the critical case $\alpha = 1$.

## Main declarations

* `Complex.HarmonicBlochSpace.norm_wirtinger_sub_radialDilationCLM_le`:
  uniform `C * (1 - r) * ‖f‖` bound on the Wirtinger derivatives of `(id - K_r) f` on compact
  discs `Metric.closedBall (0 : ℂ) t` (`0 ≤ t < 1`).
* `Complex.HarmonicBlochSpace.cesaroRadialDilationCLM`,
  `Complex.HarmonicBlochSpace.cesaroLittleRadialDilationCLM`,
  `Complex.HarmonicBlochSpace.norm_cesaroRadialDilationCLM_le_one`,
  `Complex.HarmonicBlochSpace.isCompactOperator_cesaroRadialDilationCLM`,
  `Complex.HarmonicBlochSpace.norm_cesaroLittleRadialDilationCLM_le_one`,
  `Complex.HarmonicBlochSpace.isCompactOperator_cesaroLittleRadialDilationCLM`:
  contractive compact Cesàro radial average operators on $\mathcal{HB}(\alpha)$ and
  $\mathcal{HB}_0(\alpha)$.
* `Complex.HarmonicBlochSpace.exists_cesaroRadialDilation_approx`:
  existence of a dyadic sequence `r_k → 1` whose compact Cesàro averages satisfy uniform interior
  derivative and value convergence, global uniform convergence for `α < 1`, and
  `limsup ‖id - L_n‖ ≤ 1` on both $\mathcal{HB}(\alpha)$ and $\mathcal{HB}_0(\alpha)$.
* `Complex.HarmonicBlochSpace.norm_id_sub_cesaroRadialDilationCLM_div_neg_log_le_one`,
  `Complex.HarmonicBlochSpace.tendsto_norm_id_sub_cesaro_div_neg_log_le_one`:
  logarithmic boundary tail bound for $\alpha = 1$.

## References

* Y. Estaremi, S. Esmaeili, A. Ebadian, *Essential norm of composition operators Harmonic Bloch
  spaces*, arXiv:2202.04326 (2022) (source licensed under CC0 1.0).
-/

public section

namespace Complex

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped ComplexConjugate Real

namespace HarmonicBlochSpace

section PrivateHelpers

private lemma one_sub_norm_sq_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]

private lemma eventuallyEq_on_ball {f g : ℂ → ℂ} (heq : EqOn f g (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : f =ᶠ[𝓝 z] g :=
  Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, heq⟩

private lemma radial_mul_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : (r : ℂ) * z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0]
  calc r * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hr1 (norm_nonneg z)
    _ = ‖z‖ := one_mul _
    _ < 1 := mem_ball_zero_iff.mp hz

private lemma planarWirtingerDeriv_fun_sub {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) :
    planarWirtingerDeriv (fun w ↦ f₁ w - f₂ w) z =
      planarWirtingerDeriv f₁ z - planarWirtingerDeriv f₂ z := by
  rw [show (fun w ↦ f₁ w - f₂ w) = (fun w ↦ f₁ w + (-f₂) w) from
    funext fun w ↦ sub_eq_add_neg _ _, planarWirtingerDeriv_add h₁ h₂.neg]
  have hneg : planarWirtingerDeriv (-f₂) z = -planarWirtingerDeriv f₂ z := by
    change planarWirtingerDeriv (fun w ↦ -f₂ w) z = -planarWirtingerDeriv f₂ z
    simpa using planarWirtingerDeriv_const_mul_apply (-1 : ℂ) f₂ z
  rw [hneg]; ring

private lemma planarWirtingerDerivBar_fun_sub {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) :
    planarWirtingerDerivBar (fun w ↦ f₁ w - f₂ w) z =
      planarWirtingerDerivBar f₁ z - planarWirtingerDerivBar f₂ z := by
  rw [show (fun w ↦ f₁ w - f₂ w) = (fun w ↦ f₁ w + (-f₂) w) from
    funext fun w ↦ sub_eq_add_neg _ _, planarWirtingerDerivBar_add h₁ h₂.neg]
  have hneg : planarWirtingerDerivBar (-f₂) z = -planarWirtingerDerivBar f₂ z := by
    change planarWirtingerDerivBar (fun w ↦ -f₂ w) z = -planarWirtingerDerivBar f₂ z
    simpa using planarWirtingerDerivBar_const_mul_apply (-1 : ℂ) f₂ z
  rw [hneg]; ring

private lemma harmonicBlochWeight_sub_le (α : ℝ) {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) :
    harmonicBlochWeight α (fun w ↦ f₁ w - f₂ w) z ≤
      harmonicBlochWeight α f₁ z + harmonicBlochWeight α f₂ z := by
  rw [harmonicBlochWeight_apply, harmonicBlochWeight_apply, harmonicBlochWeight_apply,
    planarWirtingerDeriv_fun_sub h₁ h₂, planarWirtingerDerivBar_fun_sub h₁ h₂]
  have h1 := norm_sub_le (planarWirtingerDeriv f₁ z) (planarWirtingerDeriv f₂ z)
  have h2 := norm_sub_le (planarWirtingerDerivBar f₁ z) (planarWirtingerDerivBar f₂ z)
  nlinarith [Real.rpow_nonneg (one_sub_norm_sq_pos hz).le α]

private lemma harmonicBlochWeight_const_mul (α : ℝ) (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    harmonicBlochWeight α (fun w ↦ c * f w) z = ‖c‖ * harmonicBlochWeight α f z := by
  rw [harmonicBlochWeight_apply, harmonicBlochWeight_apply, planarWirtingerDeriv_const_mul_apply,
    planarWirtingerDerivBar_const_mul_apply, norm_mul, norm_mul]
  ring

private lemma continuousOn_radial_wirtinger {α : ℝ} (f : HarmonicBlochSpace α) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ContinuousOn (fun t : ℝ ↦ ‖z‖ *
      (‖planarWirtingerDeriv f ((t : ℂ) * z)‖ + ‖planarWirtingerDerivBar f ((t : ℂ) * z)‖))
      (Icc 0 1) := by
  have hline : ContinuousOn (fun t : ℝ ↦ (t : ℂ) * z) (Icc 0 1) :=
    (Complex.continuous_ofReal.mul continuous_const).continuousOn
  have hpath : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * z ∈ ball (0 : ℂ) 1 := fun t ht ↦
    radial_mul_mem_ball ht.1 ht.2 hz
  exact continuousOn_const.mul ((f.analyticOnNhd_planarWirtingerDeriv.continuousOn.comp
      hline hpath).norm.add
    ((f.analyticOnNhd_conj_planarWirtingerDerivBar.continuousOn.comp hline hpath).norm.congr
      fun t _ ↦ (Complex.norm_conj _).symm))

end PrivateHelpers

/-! ### 1. Interior Derivative Estimates and Cesàro Radial Averages -/

section CesaroApproximation

open TauCeti TauCeti.BoundedHolomorphicFunctions

private lemma norm_wirtinger_sub_rad_of_ball_subset {α : ℝ} (f : HarmonicBlochSpace α)
    {U : Opens ℂ} (hU : (U : Set ℂ) ⊆ ball (0 : ℂ) 1) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ w ∈ (U : Set ℂ),
      ‖planarWirtingerDeriv f w‖ + ‖planarWirtingerDerivBar f w‖ ≤ M)
    {z : ℂ} (hzU : z ∈ U) {ρ r : ℝ} (hball : ball z ρ ⊆ (U : Set ℂ))
    (hr1 : r < 1) (hdist : (1 - r) * ‖z‖ < ρ) :
    ‖planarWirtingerDeriv f z - planarWirtingerDeriv f ((r : ℂ) * z)‖ ≤
        2 * M / ρ * ((1 - r) * ‖z‖) ∧
      ‖planarWirtingerDerivBar f z - planarWirtingerDerivBar f ((r : ℂ) * z)‖ ≤
        2 * M / ρ * ((1 - r) * ‖z‖) := by
  have hrzU : (r : ℂ) * z ∈ (U : Set ℂ) := hball (by
    rw [mem_ball, dist_eq_norm,
      show (r : ℂ) * z - z = -(((1 - r : ℝ) : ℂ) * z) by push_cast; ring,
      norm_neg, norm_mul, Complex.norm_of_nonneg (by linarith)]
    exact hdist)
  let D : boundedHolomorphicFunctions ℂ U :=
    BoundedHolomorphicFunctions.of U (planarWirtingerDeriv f)
      (f.analyticOnNhd_planarWirtingerDeriv.differentiableOn.mono hU) M
      (fun w hw ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hbd w hw))
  let B : boundedHolomorphicFunctions ℂ U :=
    BoundedHolomorphicFunctions.of U (fun w ↦ conj (planarWirtingerDerivBar f w))
      (f.analyticOnNhd_conj_planarWirtingerDerivBar.differentiableOn.mono hU) M fun w hw ↦ by
      rw [Complex.norm_conj]
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hbd w hw)
  have hD_norm : ‖D‖ ≤ M := by
    rw [← Submodule.norm_coe D]
    refine (BoundedContinuousFunction.norm_le hM).mpr fun w ↦ ?_
    rw [BoundedHolomorphicFunctions.of_apply]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hbd w.val w.property)
  have hB_norm : ‖B‖ ≤ M := by
    rw [← Submodule.norm_coe B]
    refine (BoundedContinuousFunction.norm_le hM).mpr fun w ↦ ?_
    rw [BoundedHolomorphicFunctions.of_apply, Complex.norm_conj]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hbd w.val w.property)
  have hdist_rz : dist (⟨(r : ℂ) * z, hrzU⟩ : U) ⟨z, hzU⟩ = (1 - r) * ‖z‖ := by
    rw [Subtype.dist_eq, dist_eq_norm,
      show (r : ℂ) * z - z = -(((1 - r : ℝ) : ℂ) * z) by push_cast; ring,
      norm_neg, norm_mul, Complex.norm_of_nonneg (by linarith)]
  have hdist_lt : dist (⟨(r : ℂ) * z, hrzU⟩ : U) ⟨z, hzU⟩ < ρ := hdist_rz ▸ hdist
  have hρ_pos : 0 < ρ := (mul_nonneg (by linarith) (norm_nonneg z)).trans_lt hdist
  refine ⟨?_, ?_⟩
  · rw [norm_sub_rev, ← dist_eq_norm]
    have hD_est := BoundedHolomorphicFunctions.dist_apply_le_of_ball_subset D
      (x := ⟨z, hzU⟩) (z := ⟨(r : ℂ) * z, hrzU⟩) hball hdist_lt
    rw [BoundedHolomorphicFunctions.of_apply, BoundedHolomorphicFunctions.of_apply,
      hdist_rz] at hD_est
    exact hD_est.trans (by gcongr)
  · rw [norm_sub_rev, ← Complex.norm_conj, map_sub, ← dist_eq_norm]
    have hB_est := BoundedHolomorphicFunctions.dist_apply_le_of_ball_subset B
      (x := ⟨z, hzU⟩) (z := ⟨(r : ℂ) * z, hrzU⟩) hball hdist_lt
    rw [BoundedHolomorphicFunctions.of_apply, BoundedHolomorphicFunctions.of_apply,
      hdist_rz] at hB_est
    exact hB_est.trans (by gcongr)

private lemma wirtinger_sub_rad_split {α : ℝ} (hα : 0 ≤ α) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : HarmonicBlochSpace α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    planarWirtingerDeriv (⇑(f - radialDilationCLM hα hr0 hr1 f)) z =
        ((1 - r : ℝ) : ℂ) * planarWirtingerDeriv f z +
          (r : ℂ) * (planarWirtingerDeriv f z - planarWirtingerDeriv f ((r : ℂ) * z)) ∧
      planarWirtingerDerivBar (⇑(f - radialDilationCLM hα hr0 hr1 f)) z =
        ((1 - r : ℝ) : ℂ) * planarWirtingerDerivBar f z +
          (r : ℂ) * (planarWirtingerDerivBar f z - planarWirtingerDerivBar f ((r : ℂ) * z)) := by
  have hcoe : (⇑(f - radialDilationCLM hα hr0 hr1 f) : ℂ → ℂ) =
      fun w ↦ f w - radialDilationCLM hα hr0 hr1 f w := funext fun w ↦ sub_apply _ _ w
  have h1 := planarWirtingerDeriv_fun_sub (f.differentiableAt_real hz)
    ((radialDilationCLM hα hr0 hr1 f).differentiableAt_real hz)
  have h2 := planarWirtingerDerivBar_fun_sub (f.differentiableAt_real hz)
    ((radialDilationCLM hα hr0 hr1 f).differentiableAt_real hz)
  rw [hcoe, h1, h2, planarWirtingerDeriv_radialDilationCLM_of_mem hα hr0 hr1 f hz,
    planarWirtingerDerivBar_radialDilationCLM_of_mem hα hr0 hr1 f hz]
  constructor <;> · push_cast; ring

/-- Uniform interior Wirtinger derivative convergence rate for
`f - radialDilationCLM hα hr0 hr1 f` on compact discs `Metric.closedBall (0 : ℂ) t`
(`0 ≤ t < 1`). -/
theorem norm_wirtinger_sub_radialDilationCLM_le {α : ℝ} (hα : 0 ≤ α) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1), ∀ f : HarmonicBlochSpace α,
      ∀ z ∈ closedBall (0 : ℂ) t,
        ‖planarWirtingerDeriv (f - radialDilationCLM hα hr0 hr1 f) z‖ +
          ‖planarWirtingerDerivBar (f - radialDilationCLM hα hr0 hr1 f) z‖ ≤
            C * (1 - r) * ‖f‖ := by
  let R₀ : ℝ := (1 + t) / 2
  let δ : ℝ := (1 - t) / 2
  have htR₀ : t < R₀ := by dsimp [R₀]; linarith
  have hR₀1 : R₀ < 1 := by dsimp [R₀]; linarith
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have h1R₀_pos : 0 < 1 - R₀ ^ 2 := by nlinarith [ht0.trans htR₀.le]
  let M₀ : ℝ := (1 - R₀ ^ 2) ^ (-α)
  have hM₀_nn : 0 ≤ M₀ := Real.rpow_nonneg h1R₀_pos.le _
  let C : ℝ := (1 + 4 / δ) * M₀
  refine ⟨C, by positivity, fun {r} hr0 hr1 f z hz ↦ ?_⟩
  have hzt : ‖z‖ ≤ t := mem_closedBall_zero_iff.mp hz
  have hz_ball : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball ht1 hz
  let U : Opens ℂ := ⟨ball (0 : ℂ) R₀, isOpen_ball⟩
  have hU_sub : (U : Set ℂ) ⊆ ball (0 : ℂ) 1 := ball_subset_ball hR₀1.le
  have hz_U : z ∈ U := mem_ball_zero_iff.mpr (hzt.trans_lt htR₀)
  have hrz_U : (r : ℂ) * z ∈ U := by
    change (r : ℂ) * z ∈ ball (0 : ℂ) R₀
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0]
    exact (mul_le_of_le_one_left (norm_nonneg z) hr1.le).trans_lt (hzt.trans_lt htR₀)
  have hwt_bound : ∀ w ∈ (U : Set ℂ),
      ‖planarWirtingerDeriv f w‖ + ‖planarWirtingerDerivBar f w‖ ≤ M₀ * ‖f‖ := fun w hw ↦ by
    have hw_ball := hU_sub hw
    have hw_pos : 0 < 1 - ‖w‖ ^ 2 := one_sub_norm_sq_pos hw_ball
    have hsem : f.seminorm ≤ ‖f‖ := by
      rw [norm_eq_norm_zero_add_seminorm]; linarith [norm_nonneg (f 0)]
    have hle1 : ‖planarWirtingerDeriv f w‖ + ‖planarWirtingerDerivBar f w‖ ≤
        (1 - ‖w‖ ^ 2) ^ (-α) * f.seminorm := by
      rw [Real.rpow_neg hw_pos.le, inv_mul_eq_div,
        le_div_iff₀' (Real.rpow_pos_of_pos hw_pos α)]
      exact f.harmonicBlochWeight_le_seminorm hw_ball
    have hwR₀ : ‖w‖ < R₀ := mem_ball_zero_iff.mp hw
    have hpow : (1 - ‖w‖ ^ 2) ^ (-α) ≤ M₀ :=
      Real.rpow_le_rpow_of_nonpos h1R₀_pos (by nlinarith [norm_nonneg w]) (by linarith)
    exact hle1.trans (mul_le_mul hpow hsem f.seminorm_nonneg hM₀_nn)
  obtain ⟨hd_sp, hb_sp⟩ := wirtinger_sub_rad_split hα hr0 hr1 f hz_ball
  by_cases hcase : (1 - r) * t < δ
  · have hball_sub : ball z δ ⊆ (U : Set ℂ) := fun w hw ↦ by
      rw [mem_ball, dist_eq_norm] at hw
      change w ∈ ball (0 : ℂ) R₀
      rw [mem_ball_zero_iff]
      calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ < δ + t := add_lt_add_of_lt_of_le hw hzt
        _ = R₀ := by dsimp [δ, R₀]; ring
    have hdist_lt : (1 - r) * ‖z‖ < δ :=
      (mul_le_mul_of_nonneg_left hzt (by linarith)).trans_lt hcase
    obtain ⟨hD_diff, hB_diff⟩ := norm_wirtinger_sub_rad_of_ball_subset f hU_sub
      (mul_nonneg hM₀_nn (norm_nonneg f)) hwt_bound hz_U hball_sub hr1 hdist_lt
    have hdist_le : (1 - r) * ‖z‖ ≤ 1 - r :=
      mul_le_of_le_one_right (by linarith) (hzt.trans ht1.le)
    have hD_le : ‖planarWirtingerDeriv f z - planarWirtingerDeriv f ((r : ℂ) * z)‖ ≤
        2 * (M₀ * ‖f‖ / δ * (1 - r)) :=
      hD_diff.trans ((mul_le_mul_of_nonneg_left hdist_le (by positivity)).trans_eq (by ring))
    have hB_le : ‖planarWirtingerDerivBar f z - planarWirtingerDerivBar f ((r : ℂ) * z)‖ ≤
        2 * (M₀ * ‖f‖ / δ * (1 - r)) :=
      hB_diff.trans ((mul_le_mul_of_nonneg_left hdist_le (by positivity)).trans_eq (by ring))
    have hn_d : ‖planarWirtingerDeriv (f - radialDilationCLM hα hr0 hr1 f) z‖ ≤
        (1 - r) * ‖planarWirtingerDeriv f z‖ + 2 * (M₀ * ‖f‖ / δ * (1 - r)) := by
      change ‖planarWirtingerDeriv (⇑(f - radialDilationCLM hα hr0 hr1 f)) z‖ ≤ _
      rw [hd_sp]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg (by linarith), Complex.norm_of_nonneg hr0]
      exact add_le_add le_rfl ((mul_le_of_le_one_left (norm_nonneg _) hr1.le).trans hD_le)
    have hn_b : ‖planarWirtingerDerivBar (f - radialDilationCLM hα hr0 hr1 f) z‖ ≤
        (1 - r) * ‖planarWirtingerDerivBar f z‖ + 2 * (M₀ * ‖f‖ / δ * (1 - r)) := by
      change ‖planarWirtingerDerivBar (⇑(f - radialDilationCLM hα hr0 hr1 f)) z‖ ≤ _
      rw [hb_sp]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg (by linarith), Complex.norm_of_nonneg hr0]
      exact add_le_add le_rfl ((mul_le_of_le_one_left (norm_nonneg _) hr1.le).trans hB_le)
    have hwt_z := mul_le_mul_of_nonneg_left (hwt_bound z hz_U) (show 0 ≤ 1 - r by linarith)
    calc ‖planarWirtingerDeriv (f - radialDilationCLM hα hr0 hr1 f) z‖ +
          ‖planarWirtingerDerivBar (f - radialDilationCLM hα hr0 hr1 f) z‖
        ≤ (1 - r) * (M₀ * ‖f‖) + 4 * (M₀ * ‖f‖ / δ * (1 - r)) := by linarith
      _ = C * (1 - r) * ‖f‖ := by dsimp [C]; ring
  · have hδ_le : δ ≤ 1 - r :=
      (not_lt.mp hcase).trans (mul_le_of_le_one_right (by linarith) ht1.le)
    have h1_le : 1 ≤ (1 - r) / δ := (one_le_div hδ_pos).mpr hδ_le
    have hcoe : (⇑(f - radialDilationCLM hα hr0 hr1 f) : ℂ → ℂ) =
        fun w ↦ f w - radialDilationCLM hα hr0 hr1 f w := funext fun w ↦ sub_apply _ _ w
    have htri : ‖planarWirtingerDeriv (f - radialDilationCLM hα hr0 hr1 f) z‖ +
          ‖planarWirtingerDerivBar (f - radialDilationCLM hα hr0 hr1 f) z‖ ≤
        (‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖) +
          r * (‖planarWirtingerDeriv f ((r : ℂ) * z)‖ +
            ‖planarWirtingerDerivBar f ((r : ℂ) * z)‖) := by
      change ‖planarWirtingerDeriv (⇑(f - radialDilationCLM hα hr0 hr1 f)) z‖ +
        ‖planarWirtingerDerivBar (⇑(f - radialDilationCLM hα hr0 hr1 f)) z‖ ≤ _
      rw [hcoe, planarWirtingerDeriv_fun_sub (f.differentiableAt_real hz_ball)
          ((radialDilationCLM hα hr0 hr1 f).differentiableAt_real hz_ball),
        planarWirtingerDerivBar_fun_sub (f.differentiableAt_real hz_ball)
          ((radialDilationCLM hα hr0 hr1 f).differentiableAt_real hz_ball),
        planarWirtingerDeriv_radialDilationCLM_of_mem hα hr0 hr1 f hz_ball,
        planarWirtingerDerivBar_radialDilationCLM_of_mem hα hr0 hr1 f hz_ball]
      have h1 := norm_sub_le (planarWirtingerDeriv f z)
        ((r : ℂ) * planarWirtingerDeriv f ((r : ℂ) * z))
      have h2 := norm_sub_le (planarWirtingerDerivBar f z)
        ((r : ℂ) * planarWirtingerDerivBar f ((r : ℂ) * z))
      rw [norm_mul, Complex.norm_of_nonneg hr0] at h1 h2
      linarith
    have h2M : (‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖) +
          r * (‖planarWirtingerDeriv f ((r : ℂ) * z)‖ +
            ‖planarWirtingerDerivBar f ((r : ℂ) * z)‖) ≤ 2 * (M₀ * ‖f‖) := by
      have h1 := hwt_bound z hz_U
      have h2 := (mul_le_of_le_one_left (by positivity) hr1.le).trans
        (hwt_bound ((r : ℂ) * z) hrz_U)
      linarith
    have h24 : 2 / δ ≤ 1 + 4 / δ := by
      have hdiv : 2 / δ ≤ 4 / δ := div_le_div_of_nonneg_right (by norm_num) hδ_pos.le
      linarith
    calc ‖planarWirtingerDeriv (f - radialDilationCLM hα hr0 hr1 f) z‖ +
          ‖planarWirtingerDerivBar (f - radialDilationCLM hα hr0 hr1 f) z‖
        ≤ 2 * (M₀ * ‖f‖) := htri.trans h2M
      _ ≤ ((1 - r) / δ) * (2 * (M₀ * ‖f‖)) :=
          le_mul_of_one_le_left (show 0 ≤ 2 * (M₀ * ‖f‖) by positivity) h1_le
      _ = (2 / δ) * M₀ * (1 - r) * ‖f‖ := by ring
      _ ≤ C * (1 - r) * ‖f‖ := by
          dsimp [C]
          have h1mr : 0 ≤ 1 - r := by linarith
          gcongr

/-- Cesàro radial average operator
$L_n f = \frac{1}{n + 1} \sum_{k = 0}^n K_{r_k} f$ on `HarmonicBlochSpace α`. -/
noncomputable def cesaroRadialDilationCLM {α : ℝ} (hα : 0 ≤ α) (r : ℕ → ℝ)
    (hr : ∀ k, r k ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α :=
  ((n + 1 : ℂ)⁻¹) •
    ∑ k ∈ Finset.range (n + 1), radialDilationCLM hα (hr k).1 (hr k).2

/-- Definitional unfolding of `HarmonicBlochSpace.cesaroRadialDilationCLM`. -/
lemma cesaroRadialDilationCLM_def {α : ℝ} (hα : 0 ≤ α) (r : ℕ → ℝ)
    (hr : ∀ k, r k ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    cesaroRadialDilationCLM (α := α) hα r hr n =
      ((n + 1 : ℂ)⁻¹) •
        ∑ k ∈ Finset.range (n + 1), radialDilationCLM hα (hr k).1 (hr k).2 := by
  rfl

/-- Pointwise evaluation of `HarmonicBlochSpace.cesaroRadialDilationCLM` inside
`Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
lemma cesaroRadialDilationCLM_apply_of_mem {α : ℝ} (hα : 0 ≤ α) (r : ℕ → ℝ)
    (hr : ∀ k, r k ∈ Ico (0 : ℝ) 1) (n : ℕ) (f : HarmonicBlochSpace α) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    cesaroRadialDilationCLM hα r hr n f z =
      (n + 1 : ℂ)⁻¹ * ∑ k ∈ Finset.range (n + 1), f ((r k : ℂ) * z) := by
  rw [cesaroRadialDilationCLM_def, _root_.smul_apply, sum_apply]
  change evalCLM hz (((n + 1 : ℂ)⁻¹) •
    ∑ k ∈ Finset.range (n + 1), radialDilationCLM hα (hr k).1 (hr k).2 f) = _
  rw [map_smul, map_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [evalCLM_apply, radialDilationCLM_apply_of_mem hα (hr k).1 (hr k).2 f hz]

/-- Cesàro radial averages fix the value at `0`. -/
lemma cesaroRadialDilationCLM_apply_zero {α : ℝ} (hα : 0 ≤ α) (r : ℕ → ℝ)
    (hr : ∀ k, r k ∈ Ico (0 : ℝ) 1) (n : ℕ) (f : HarmonicBlochSpace α) :
    cesaroRadialDilationCLM hα r hr n f 0 = f 0 := by
  rw [cesaroRadialDilationCLM_apply_of_mem hα r hr n f (mem_ball_self one_pos)]
  simp only [mul_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  have hne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [hne]

/-- Operator-norm contraction bound `‖cesaroRadialDilationCLM hα r hr n‖ ≤ 1`. -/
theorem norm_cesaroRadialDilationCLM_le_one {α : ℝ} (hα : 0 ≤ α) (r : ℕ → ℝ)
    (hr : ∀ k, r k ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    ‖cesaroRadialDilationCLM (α := α) hα r hr n‖ ≤ 1 := by
  rw [cesaroRadialDilationCLM_def, norm_smul, norm_inv,
    show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
  have hsum :
      ‖∑ k ∈ Finset.range (n + 1), radialDilationCLM (α := α) hα (hr k).1 (hr k).2‖ ≤
        (n + 1 : ℝ) := by
    calc ‖∑ k ∈ Finset.range (n + 1), radialDilationCLM (α := α) hα (hr k).1 (hr k).2‖
        ≤ ∑ k ∈ Finset.range (n + 1), ‖radialDilationCLM (α := α) hα (hr k).1 (hr k).2‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range (n + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ norm_radialDilationCLM_le_one hα (hr k).1 (hr k).2
      _ = (n + 1 : ℝ) := by simp
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
  calc ((↑(n + 1) : ℝ)⁻¹) *
        ‖∑ k ∈ Finset.range (n + 1), radialDilationCLM (α := α) hα (hr k).1 (hr k).2‖
      ≤ ((n + 1 : ℝ)⁻¹) * (n + 1 : ℝ) := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
    _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- For `α > 0`, every Cesàro radial average `cesaroRadialDilationCLM hα.le r hr n` is a compact
operator on `HarmonicBlochSpace α`. -/
theorem isCompactOperator_cesaroRadialDilationCLM {α : ℝ} (hα : 0 < α) (r : ℕ → ℝ)
    (hr : ∀ k, r k ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    IsCompactOperator (cesaroRadialDilationCLM hα.le r hr n) := by
  rw [cesaroRadialDilationCLM_def]
  change ((n + 1 : ℂ)⁻¹) • ∑ k ∈ Finset.range (n + 1),
      radialDilationCLM hα.le (hr k).1 (hr k).2 ∈
    compactOperator (RingHom.id ℂ) (HarmonicBlochSpace α) (HarmonicBlochSpace α)
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦
    isCompactOperator_radialDilationCLM hα (hr k).1 (hr k).2)

/-- Cesàro radial average operator $L_{0, n}$ restricted to `LittleHarmonicBlochSpace α` for
`α > 0`. -/
noncomputable def cesaroLittleRadialDilationCLM {α : ℝ} (hα : 0 < α) (r : ℕ → ℝ)
    (hr : ∀ k, r k ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    LittleHarmonicBlochSpace α →L[ℂ] LittleHarmonicBlochSpace α :=
  ((n + 1 : ℂ)⁻¹) •
    ∑ k ∈ Finset.range (n + 1), littleRadialDilationCLM hα (hr k).1 (hr k).2

/-- Definitional unfolding of `HarmonicBlochSpace.cesaroLittleRadialDilationCLM`. -/
lemma cesaroLittleRadialDilationCLM_def {α : ℝ} (hα : 0 < α) (r : ℕ → ℝ)
    (hr : ∀ k, r k ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    cesaroLittleRadialDilationCLM (α := α) hα r hr n =
      ((n + 1 : ℂ)⁻¹) •
        ∑ k ∈ Finset.range (n + 1), littleRadialDilationCLM hα (hr k).1 (hr k).2 := by
  rfl

/-- Subtype coercion evaluation of `HarmonicBlochSpace.cesaroLittleRadialDilationCLM`. -/
@[simp, grind =]
lemma coe_cesaroLittleRadialDilationCLM_apply {α : ℝ} (hα : 0 < α) (r : ℕ → ℝ)
    (hr : ∀ k, r k ∈ Ico (0 : ℝ) 1) (n : ℕ) (f : LittleHarmonicBlochSpace α) :
    ((cesaroLittleRadialDilationCLM hα r hr n f : LittleHarmonicBlochSpace α) :
        HarmonicBlochSpace α) =
      cesaroRadialDilationCLM hα.le r hr n (f : HarmonicBlochSpace α) := by
  rw [cesaroLittleRadialDilationCLM_def, cesaroRadialDilationCLM_def,
    _root_.smul_apply, _root_.smul_apply, sum_apply, sum_apply,
    Submodule.coe_smul, Submodule.coe_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ coe_littleRadialDilationCLM_apply hα (hr k).1 (hr k).2 f

/-- Operator-norm contraction bound `‖cesaroLittleRadialDilationCLM hα r hr n‖ ≤ 1`. -/
theorem norm_cesaroLittleRadialDilationCLM_le_one {α : ℝ} (hα : 0 < α) (r : ℕ → ℝ)
    (hr : ∀ k, r k ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    ‖cesaroLittleRadialDilationCLM (α := α) hα r hr n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul, ← Submodule.norm_coe (cesaroLittleRadialDilationCLM hα r hr n f),
    coe_cesaroLittleRadialDilationCLM_apply, ← Submodule.norm_coe f]
  simpa only [one_mul] using (cesaroRadialDilationCLM hα.le r hr n).le_of_opNorm_le
    (norm_cesaroRadialDilationCLM_le_one hα.le r hr n) f.val

/-- For `α > 0`, every Cesàro radial average `cesaroLittleRadialDilationCLM hα r hr n` is a
compact operator on `LittleHarmonicBlochSpace α`. -/
theorem isCompactOperator_cesaroLittleRadialDilationCLM {α : ℝ} (hα : 0 < α) (r : ℕ → ℝ)
    (hr : ∀ k, r k ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    IsCompactOperator (cesaroLittleRadialDilationCLM hα r hr n) := by
  rw [cesaroLittleRadialDilationCLM_def]
  change ((n + 1 : ℂ)⁻¹) • ∑ k ∈ Finset.range (n + 1),
      littleRadialDilationCLM hα (hr k).1 (hr k).2 ∈
    compactOperator (RingHom.id ℂ) (LittleHarmonicBlochSpace α) (LittleHarmonicBlochSpace α)
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦
    isCompactOperator_littleRadialDilationCLM hα (hr k).1 (hr k).2)

private lemma sub_cesaro_apply_of_mem {α : ℝ} (hα : 0 ≤ α) (r : ℕ → ℝ)
    (hr : ∀ k, r k ∈ Ico (0 : ℝ) 1) (n : ℕ) (f : HarmonicBlochSpace α) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (f - cesaroRadialDilationCLM hα r hr n f) z =
      (n + 1 : ℂ)⁻¹ * ∑ k ∈ Finset.range (n + 1), (f z - f ((r k : ℂ) * z)) := by
  have hne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [sub_apply, cesaroRadialDilationCLM_apply_of_mem hα r hr n f hz,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, mul_sub, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

private lemma sub_cesaro_eq_avg {α : ℝ} (hα : 0 ≤ α) (r : ℕ → ℝ)
    (hr : ∀ k, r k ∈ Ico (0 : ℝ) 1) (n : ℕ) (f : HarmonicBlochSpace α) :
    f - cesaroRadialDilationCLM hα r hr n f =
      ((n + 1 : ℂ)⁻¹) • ∑ k ∈ Finset.range (n + 1),
        (f - radialDilationCLM hα (hr k).1 (hr k).2 f) := by
  ext z
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · rw [sub_cesaro_apply_of_mem hα r hr n f hz, smul_apply]
    congr 1
    change _ = evalCLM hz (∑ k ∈ Finset.range (n + 1), _)
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [evalCLM_apply, sub_apply, radialDilationCLM_apply_of_mem hα (hr k).1 (hr k).2 f hz]
  · simp [hz]

private lemma harmonicBlochWeight_id_sub_rad_good_large {α : ℝ} (hα : 0 < α) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) {η ε : ℝ} (hη_eps : (2 * η) ^ α ≤ ε)
    (f : HarmonicBlochSpace α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hu : 1 - ‖z‖ ≤ η * (1 - r)) :
    harmonicBlochWeight α (⇑(f - radialDilationCLM hα.le hr0 hr1 f)) z ≤
      (1 + ε) * f.seminorm := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_le : 1 - ‖z‖ ^ 2 ≤ 2 * (1 - ‖z‖) := by nlinarith [norm_nonneg z]
  have h1r_ge : 1 - r ≤ 1 - r ^ 2 := by nlinarith
  have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hratio : (1 - ‖z‖ ^ 2) / (1 - r ^ 2) ≤ 2 * η := by
    have h1 : (1 - ‖z‖ ^ 2) / (1 - r ^ 2) ≤ (2 * (1 - ‖z‖)) / (1 - r) :=
      div_le_div₀ (by nlinarith [one_sub_norm_sq_pos hz]) h1z_le (by linarith) h1r_ge
    exact h1.trans ((div_le_iff₀ (by linarith)).mpr (by linarith))
  have hpow : (1 - ‖z‖ ^ 2) ^ α / (1 - r ^ 2) ^ α ≤ ε := by
    rw [← Real.div_rpow (one_sub_norm_sq_pos hz).le h1r_pos.le]
    exact (Real.rpow_le_rpow (div_nonneg (one_sub_norm_sq_pos hz).le h1r_pos.le) hratio
      hα.le).trans hη_eps
  have hcoe : (⇑(f - radialDilationCLM hα.le hr0 hr1 f) : ℂ → ℂ) =
      fun w ↦ f w - radialDilationCLM hα.le hr0 hr1 f w := funext fun w ↦ sub_apply _ _ w
  have htri : harmonicBlochWeight α (⇑(f - radialDilationCLM hα.le hr0 hr1 f)) z ≤
      harmonicBlochWeight α f z +
        harmonicBlochWeight α (radialDilationCLM hα.le hr0 hr1 f) z := by
    rw [hcoe]
    exact harmonicBlochWeight_sub_le α hz (f.differentiableAt_real hz)
      ((radialDilationCLM hα.le hr0 hr1 f).differentiableAt_real hz)
  have hKr := harmonicBlochWeight_radialDilationCLM_le hα.le hr0 hr1 f hz
  have hKr2 : r * ((1 - ‖z‖ ^ 2) ^ α / (1 - r ^ 2) ^ α) * f.seminorm ≤ ε * f.seminorm := by
    have h1 : r * ((1 - ‖z‖ ^ 2) ^ α / (1 - r ^ 2) ^ α) ≤ ε :=
      (mul_le_of_le_one_left (div_nonneg (Real.rpow_nonneg (one_sub_norm_sq_pos hz).le α)
        (Real.rpow_nonneg h1r_pos.le α)) hr1.le).trans hpow
    exact mul_le_mul_of_nonneg_right h1 f.seminorm_nonneg
  linarith [f.harmonicBlochWeight_le_seminorm hz]

private lemma harmonicBlochWeight_id_sub_rad_good_small {α : ℝ} (hα : 0 < α) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) {η ε : ℝ} (hη_pos : 0 < η) (hη_half : η < 1 / 2)
    (hη_eps : (1 + 2 * 4 ^ (α + 1)) * η ≤ ε) (f : HarmonicBlochSpace α) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hd : 1 - r ≤ η * (1 - ‖z‖)) :
    harmonicBlochWeight α (⇑(f - radialDilationCLM hα.le hr0 hr1 f)) z ≤
      (1 + ε) * f.seminorm := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let u : ℝ := 1 - ‖z‖
  have hu_pos : 0 < u := sub_pos.mpr hz1
  let ρ : ℝ := u / 2
  have hρ_pos : 0 < ρ := half_pos hu_pos
  let U : Opens ℂ := ⟨ball z ρ, isOpen_ball⟩
  have hU_sub : (U : Set ℂ) ⊆ ball (0 : ℂ) 1 := fun w hw ↦ by
    have hw' : ‖w - z‖ < ρ := by simpa [mem_ball, dist_eq_norm] using (show w ∈ ball z ρ from hw)
    rw [mem_ball_zero_iff]
    calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ < ρ + ‖z‖ := add_lt_add_of_lt_of_le hw' le_rfl
      _ = (1 + ‖z‖) / 2 := by dsimp [ρ, u]; ring
      _ < 1 := by linarith
  let M : ℝ := 4 ^ α * (1 - ‖z‖ ^ 2) ^ (-α) * f.seminorm
  have hM_nn : 0 ≤ M := mul_nonneg (mul_nonneg (by positivity)
    (Real.rpow_nonneg (one_sub_norm_sq_pos hz).le _)) f.seminorm_nonneg
  have hwt_ball : ∀ w ∈ (U : Set ℂ),
      ‖planarWirtingerDeriv f w‖ + ‖planarWirtingerDerivBar f w‖ ≤ M := fun w hw ↦ by
    have hw' : ‖w - z‖ < ρ := by simpa [mem_ball, dist_eq_norm] using (show w ∈ ball z ρ from hw)
    have hw_lt : ‖w‖ < (1 + ‖z‖) / 2 := by
      calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ < ρ + ‖z‖ := add_lt_add_of_lt_of_le hw' le_rfl
        _ = (1 + ‖z‖) / 2 := by dsimp [ρ, u]; ring
    have h1w_ge : (1 - ‖z‖ ^ 2) / 4 ≤ 1 - ‖w‖ ^ 2 := by
      have hsq : ‖w‖ ^ 2 ≤ ((1 + ‖z‖) / 2) ^ 2 := by nlinarith [norm_nonneg w, norm_nonneg z]
      have hid : 1 - ((1 + ‖z‖) / 2) ^ 2 = (1 - ‖z‖) * (3 + ‖z‖) / 4 := by ring
      have hcmp : (1 - ‖z‖) * (1 + ‖z‖) / 4 ≤ (1 - ‖z‖) * (3 + ‖z‖) / 4 := by nlinarith [hu_pos]
      nlinarith
    have hz4_pos : 0 < (1 - ‖z‖ ^ 2) / 4 := by nlinarith [one_sub_norm_sq_pos hz]
    have hw_ball := hU_sub hw
    have hw_pos : 0 < 1 - ‖w‖ ^ 2 := one_sub_norm_sq_pos hw_ball
    have hsum : ‖planarWirtingerDeriv f w‖ + ‖planarWirtingerDerivBar f w‖ ≤
        (1 - ‖w‖ ^ 2) ^ (-α) * f.seminorm := by
      rw [Real.rpow_neg hw_pos.le, inv_mul_eq_div,
        le_div_iff₀' (Real.rpow_pos_of_pos hw_pos α)]
      exact f.harmonicBlochWeight_le_seminorm hw_ball
    have hpow : (1 - ‖w‖ ^ 2) ^ (-α) ≤ 4 ^ α * (1 - ‖z‖ ^ 2) ^ (-α) :=
      (Real.rpow_le_rpow_of_nonpos hz4_pos h1w_ge (by linarith)).trans_eq (by
        rw [Real.div_rpow (one_sub_norm_sq_pos hz).le (by norm_num),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), div_inv_eq_mul, mul_comm])
    exact hsum.trans (mul_le_mul_of_nonneg_right hpow f.seminorm_nonneg)
  have hdist_lt : (1 - r) * ‖z‖ < ρ := by
    calc (1 - r) * ‖z‖ ≤ (1 - r) * 1 := mul_le_mul_of_nonneg_left hz1.le (by linarith)
      _ = 1 - r := mul_one _
      _ ≤ η * u := hd
      _ < (1 / 2 : ℝ) * u := mul_lt_mul_of_pos_right hη_half hu_pos
      _ = ρ := by dsimp [ρ]; ring
  obtain ⟨hD_diff, hB_diff⟩ := norm_wirtinger_sub_rad_of_ball_subset f hU_sub hM_nn hwt_ball
    (mem_ball_self hρ_pos) Subset.rfl hr1 hdist_lt
  have hdist_le : (1 - r) * ‖z‖ ≤ η * u :=
    (mul_le_of_le_one_right (by linarith) hz1.le).trans hd
  have h4M : 2 * M / ρ * ((1 - r) * ‖z‖) ≤ 4 * η * M := by
    have h2M_η : 2 * M / ρ * (η * u) = 4 * η * M := by
      dsimp [ρ]; field_simp [hu_pos.ne']; ring
    exact (mul_le_mul_of_nonneg_left hdist_le (by positivity)).trans_eq h2M_η
  obtain ⟨hd_sp, hb_sp⟩ := wirtinger_sub_rad_split hα.le hr0 hr1 f hz
  have hn_d : ‖planarWirtingerDeriv (⇑(f - radialDilationCLM hα.le hr0 hr1 f)) z‖ ≤
      (1 - r) * ‖planarWirtingerDeriv f z‖ + 4 * η * M := by
    rw [hd_sp]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (by linarith), Complex.norm_of_nonneg hr0]
    exact add_le_add le_rfl ((mul_le_of_le_one_left (norm_nonneg _) hr1.le).trans
      (hD_diff.trans h4M))
  have hn_b : ‖planarWirtingerDerivBar (⇑(f - radialDilationCLM hα.le hr0 hr1 f)) z‖ ≤
      (1 - r) * ‖planarWirtingerDerivBar f z‖ + 4 * η * M := by
    rw [hb_sp]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (by linarith), Complex.norm_of_nonneg hr0]
    exact add_le_add le_rfl ((mul_le_of_le_one_left (norm_nonneg _) hr1.le).trans
      (hB_diff.trans h4M))
  have hcancel : (1 - ‖z‖ ^ 2) ^ α * M = 4 ^ α * f.seminorm := by
    have hpos : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
    calc (1 - ‖z‖ ^ 2) ^ α * (4 ^ α * (1 - ‖z‖ ^ 2) ^ (-α) * f.seminorm)
        = 4 ^ α * ((1 - ‖z‖ ^ 2) ^ α * (1 - ‖z‖ ^ 2) ^ (-α)) * f.seminorm := by ring
      _ = 4 ^ α * 1 * f.seminorm := by
          rw [← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero]
      _ = 4 ^ α * f.seminorm := by ring
  have h4pow : (4 : ℝ) * 4 ^ α = 4 ^ (α + 1) := by
    rw [show (4 : ℝ) * 4 ^ α = (4 : ℝ) ^ (1 : ℝ) * 4 ^ α by rw [Real.rpow_one],
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 4), add_comm]
  have hwt_pos : 0 ≤ (1 - ‖z‖ ^ 2) ^ α := Real.rpow_nonneg (one_sub_norm_sq_pos hz).le α
  rw [harmonicBlochWeight_apply]
  calc (1 - ‖z‖ ^ 2) ^ α *
        (‖planarWirtingerDeriv (⇑(f - radialDilationCLM hα.le hr0 hr1 f)) z‖ +
          ‖planarWirtingerDerivBar (⇑(f - radialDilationCLM hα.le hr0 hr1 f)) z‖)
      ≤ (1 - ‖z‖ ^ 2) ^ α * ((1 - r) * (‖planarWirtingerDeriv f z‖ +
          ‖planarWirtingerDerivBar f z‖) + 2 * (4 * η * M)) :=
        mul_le_mul_of_nonneg_left (by linarith) hwt_pos
    _ = (1 - r) * harmonicBlochWeight α f z + 2 * (4 * η * ((1 - ‖z‖ ^ 2) ^ α * M)) := by
        rw [harmonicBlochWeight_apply]; ring
    _ ≤ (η * u) * f.seminorm + 2 * (4 * η * (4 ^ α * f.seminorm)) := by
        rw [hcancel]
        exact add_le_add (mul_le_mul hd (f.harmonicBlochWeight_le_seminorm hz)
          (harmonicBlochWeight_nonneg α f hz) (by positivity)) le_rfl
    _ ≤ ((1 + 2 * 4 ^ (α + 1)) * η) * f.seminorm := by
        have hhu : (η * u) * f.seminorm ≤ η * f.seminorm :=
          mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right hη_pos.le (by dsimp [u]; linarith [norm_nonneg z]))
            f.seminorm_nonneg
        have heq2 : 2 * (4 * η * (4 ^ α * f.seminorm)) =
            2 * 4 ^ (α + 1) * η * f.seminorm := by
          rw [← h4pow]; ring
        linarith
    _ ≤ ε * f.seminorm := mul_le_mul_of_nonneg_right hη_eps f.seminorm_nonneg
    _ ≤ (1 + ε) * f.seminorm := by linarith [f.seminorm_nonneg]

private lemma card_dyadic_band_le {η u : ℝ} (hη : 0 < η) (hu : 0 < u) (n : ℕ) :
    ((Finset.range (n + 1)).filter fun k ↦
      η * ((2 : ℝ)⁻¹ ^ (k + 1)) < u ∧ η * u < (2 : ℝ)⁻¹ ^ (k + 1)).card ≤
      Nat.ceil (1 / η ^ 2) + 1 := by
  let S := (Finset.range (n + 1)).filter fun k ↦
    η * ((2 : ℝ)⁻¹ ^ (k + 1)) < u ∧ η * u < (2 : ℝ)⁻¹ ^ (k + 1)
  change S.card ≤ _
  by_cases hS : S.Nonempty
  · let a := S.min' hS
    let b := S.max' hS
    have ha : a ∈ S := Finset.min'_mem S hS
    have hb : b ∈ S := Finset.max'_mem S hS
    have hab : a ≤ b := Finset.min'_le S b hb
    have hcard : S.card ≤ b - a + 1 :=
      (Finset.card_le_card (t := Finset.Icc a b) fun k hk ↦
        Finset.mem_Icc.mpr ⟨Finset.min'_le S k hk, Finset.le_max' S k hk⟩).trans_eq
        (by rw [Nat.card_Icc]; omega)
    have ha_cond : η * ((2 : ℝ)⁻¹ ^ (a + 1)) < u := (Finset.mem_filter.mp ha).2.1
    have hb_cond : η * u < (2 : ℝ)⁻¹ ^ (b + 1) := (Finset.mem_filter.mp hb).2.2
    have hpow_lt : η ^ 2 * (2 : ℝ) ^ (b - a) < 1 := by
      have hmul : η * ((2 : ℝ)⁻¹ ^ (a + 1)) * (η * u) < u * ((2 : ℝ)⁻¹ ^ (b + 1)) :=
        (mul_lt_mul_of_pos_right ha_cond (mul_pos hη hu)).trans
          (mul_lt_mul_of_pos_left hb_cond hu)
      have hpow_eq : (2 : ℝ) ^ (b - a) = ((2 : ℝ)⁻¹ ^ (a + 1)) * (2 : ℝ) ^ (b + 1) := by
        have hba : b + 1 = (a + 1) + (b - a) := by omega
        have hinv : (2 : ℝ)⁻¹ ^ (a + 1) * (2 : ℝ) ^ (a + 1) = 1 := by
          rw [inv_pow, inv_mul_cancel₀ (by positivity)]
        rw [hba, pow_add (2 : ℝ) (a + 1) (b - a), ← mul_assoc, hinv, one_mul]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (b + 1) := by positivity
      have h1 : η ^ 2 * (2 : ℝ) ^ (b - a) * u < 1 * u := by
        calc η ^ 2 * (2 : ℝ) ^ (b - a) * u
            = (η * ((2 : ℝ)⁻¹ ^ (a + 1)) * (η * u)) * (2 : ℝ) ^ (b + 1) := by
              rw [hpow_eq]; ring
          _ < (u * ((2 : ℝ)⁻¹ ^ (b + 1))) * (2 : ℝ) ^ (b + 1) :=
              mul_lt_mul_of_pos_right hmul h2pos
          _ = 1 * u := by rw [inv_pow]; field_simp
      exact lt_of_mul_lt_mul_right h1 hu.le
    have hba_lt : (b - a : ℝ) < 1 / η ^ 2 :=
      (by exact_mod_cast Nat.lt_two_pow_self : (b - a : ℝ) < (2 : ℝ) ^ (b - a)).trans
        ((lt_div_iff₀' (sq_pos_of_pos hη)).mpr hpow_lt)
    have hba_ceil : b - a < Nat.ceil (1 / η ^ 2) := by
      exact_mod_cast hba_lt.trans_le (Nat.le_ceil (1 / η ^ 2))
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    exact Nat.zero_le _

/-- Existence of a sequence `r : ℕ → (0, 1)` converging to `1` whose Cesàro radial averages
`L_n` satisfy uniform interior Wirtinger derivative convergence, uniform interior convergence,
global uniform convergence for `α < 1`, and `limsup ‖id - L_n‖ ≤ 1` on both
`HarmonicBlochSpace α` and `LittleHarmonicBlochSpace α`. -/
theorem exists_cesaroRadialDilation_approx {α : ℝ} (hα : 0 < α) :
    ∃ r : ℕ → ℝ, ∃ hr : ∀ k, r k ∈ Ioo (0 : ℝ) 1,
      Tendsto r atTop (𝓝 1) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
        ∀ f : HarmonicBlochSpace α, ‖f‖ ≤ 1 → ∀ z ∈ closedBall (0 : ℂ) t,
          ‖planarWirtingerDeriv (f -
              cesaroRadialDilationCLM hα.le r (fun k ↦ ⟨(hr k).1.le, (hr k).2⟩) n f) z‖ +
            ‖planarWirtingerDerivBar (f -
              cesaroRadialDilationCLM hα.le r (fun k ↦ ⟨(hr k).1.le, (hr k).2⟩) n f) z‖ < ε) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
        ∀ f : HarmonicBlochSpace α, ‖f‖ ≤ 1 → ∀ z ∈ closedBall (0 : ℂ) t,
          ‖(f - cesaroRadialDilationCLM hα.le r
            (fun k ↦ ⟨(hr k).1.le, (hr k).2⟩) n f) z‖ < ε) ∧
      (α < 1 → ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
        ∀ f : HarmonicBlochSpace α, ‖f‖ ≤ 1 → ∀ z ∈ ball (0 : ℂ) 1,
          ‖(f - cesaroRadialDilationCLM hα.le r
            (fun k ↦ ⟨(hr k).1.le, (hr k).2⟩) n f) z‖ < ε) ∧
      Filter.limsup (fun n : ℕ ↦ ‖ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) -
        cesaroRadialDilationCLM hα.le r (fun k ↦ ⟨(hr k).1.le, (hr k).2⟩) n‖) atTop ≤ 1 ∧
      Filter.limsup (fun n : ℕ ↦ ‖ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace α) -
        cesaroLittleRadialDilationCLM hα r (fun k ↦ ⟨(hr k).1.le, (hr k).2⟩) n‖) atTop ≤ 1 := by
  let r : ℕ → ℝ := fun k ↦ 1 - (2 : ℝ)⁻¹ ^ (k + 1)
  have hr : ∀ k, r k ∈ Ioo (0 : ℝ) 1 := fun k ↦ by
    have hpos : 0 < (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
    have hle : (2 : ℝ)⁻¹ ^ (k + 1) ≤ (2 : ℝ)⁻¹ := by
      simpa using pow_le_pow_of_le_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ ≤ 1)
        (Nat.le_add_left 1 k)
    dsimp [r]; exact ⟨by linarith, by linarith⟩
  let hr' : ∀ k, r k ∈ Ico (0 : ℝ) 1 := fun k ↦ ⟨(hr k).1.le, (hr k).2⟩
  let L : ℕ → HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α :=
    fun n ↦ cesaroRadialDilationCLM hα.le r hr' n
  let L₀ : ℕ → LittleHarmonicBlochSpace α →L[ℂ] LittleHarmonicBlochSpace α :=
    fun n ↦ cesaroLittleRadialDilationCLM hα r hr' n
  have hlim_r : Tendsto r atTop (𝓝 1) := by
    have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    simpa [r] using tendsto_const_nhds.sub hpow
  have hpart1 : ∀ t ∈ Ico (0 : ℝ) 1, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∀ f : HarmonicBlochSpace α, ‖f‖ ≤ 1 → ∀ z ∈ closedBall (0 : ℂ) t,
        ‖planarWirtingerDeriv (f - L n f) z‖ + ‖planarWirtingerDerivBar (f - L n f) z‖ < ε := by
    intro t ht ε hε
    obtain ⟨C, hC_nn, hC⟩ := norm_wirtinger_sub_radialDilationCLM_le hα.le ht.1 ht.2
    obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
    refine ⟨N, fun n hn f hf z hz ↦ ?_⟩
    have hz_ball : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball ht.2 hz
    let g : ℕ → HarmonicBlochSpace α :=
      fun k ↦ f - radialDilationCLM hα.le (hr' k).1 (hr' k).2 f
    have hdiff : f - L n f = ((n + 1 : ℂ)⁻¹) • ∑ k ∈ Finset.range (n + 1), g k :=
      sub_cesaro_eq_avg hα.le r hr' n f
    have hsmul_fn : (⇑(((n + 1 : ℂ)⁻¹) • ∑ k ∈ Finset.range (n + 1), g k) : ℂ → ℂ) =
        fun w ↦ (n + 1 : ℂ)⁻¹ * (∑ k ∈ Finset.range (n + 1), g k) w :=
      funext fun w ↦ smul_apply _ _ w
    have hsum_d : planarWirtingerDeriv (⇑(f - L n f)) z = (n + 1 : ℂ)⁻¹ *
        ∑ k ∈ Finset.range (n + 1), planarWirtingerDeriv (⇑(g k)) z := by
      rw [hdiff, hsmul_fn, planarWirtingerDeriv_const_mul_apply]
      congr 1
      change wirtingerDerivEvalCLM hz_ball (∑ k ∈ Finset.range (n + 1), g k) = _
      rw [map_sum]; rfl
    have hsum_b : planarWirtingerDerivBar (⇑(f - L n f)) z = (n + 1 : ℂ)⁻¹ *
        ∑ k ∈ Finset.range (n + 1), planarWirtingerDerivBar (⇑(g k)) z := by
      rw [hdiff, hsmul_fn, planarWirtingerDerivBar_const_mul_apply]
      congr 1
      change conjWirtingerDerivEvalCLM hz_ball (∑ k ∈ Finset.range (n + 1), g k) = _
      rw [map_sum]; rfl
    change ‖planarWirtingerDeriv (⇑(f - L n f)) z‖ +
      ‖planarWirtingerDerivBar (⇑(f - L n f)) z‖ < ε
    rw [hsum_d, hsum_b, norm_mul, norm_mul, norm_inv,
      show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    have hgeom : ∑ k ∈ Finset.range (n + 1), (1 - r k) ≤ 1 := by
      have hrew : ∑ k ∈ Finset.range (n + 1), (1 - r k) =
          (2 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), (2 : ℝ)⁻¹ ^ k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [r]; ring
      rw [hrew, geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
      have hsimp : (2 : ℝ)⁻¹ * (((2 : ℝ)⁻¹ ^ (n + 1) - 1) / ((2 : ℝ)⁻¹ - 1)) =
          1 - (2 : ℝ)⁻¹ ^ (n + 1) := by ring
      rw [hsimp]
      linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (n + 1) by positivity]
    have hsum_le : ∑ k ∈ Finset.range (n + 1),
        (‖planarWirtingerDeriv (⇑(g k)) z‖ + ‖planarWirtingerDerivBar (⇑(g k)) z‖) ≤ C := by
      calc ∑ k ∈ Finset.range (n + 1), _
          ≤ ∑ k ∈ Finset.range (n + 1), C * (1 - r k) * ‖f‖ :=
            Finset.sum_le_sum fun k _ ↦ hC (hr' k).1 (hr' k).2 f z hz
        _ ≤ ∑ k ∈ Finset.range (n + 1), C * (1 - r k) := Finset.sum_le_sum fun k _ ↦ by
            have h1rk : 0 ≤ 1 - r k := by linarith [(hr' k).2]
            exact mul_le_of_le_one_right (mul_nonneg hC_nn h1rk) hf
        _ = C * ∑ k ∈ Finset.range (n + 1), (1 - r k) := (Finset.mul_sum _ _ _).symm
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left hgeom hC_nn
        _ = C := mul_one C
    have hn_pos : (0 : ℝ) < n + 1 := by positivity
    have htri : (↑(n + 1) : ℝ)⁻¹ *
          ‖∑ k ∈ Finset.range (n + 1), planarWirtingerDeriv (⇑(g k)) z‖ +
          (↑(n + 1) : ℝ)⁻¹ *
          ‖∑ k ∈ Finset.range (n + 1), planarWirtingerDerivBar (⇑(g k)) z‖ ≤
        (n + 1 : ℝ)⁻¹ * C := by
      have hadd := add_le_add
        (norm_sum_le (Finset.range (n + 1)) fun k ↦ planarWirtingerDeriv (⇑(g k)) z)
        (norm_sum_le (Finset.range (n + 1)) fun k ↦ planarWirtingerDerivBar (⇑(g k)) z)
      rw [← Finset.sum_add_distrib] at hadd
      simpa only [Nat.cast_add, Nat.cast_one, ← mul_add] using
        mul_le_mul_of_nonneg_left (hadd.trans hsum_le) (inv_nonneg.mpr hn_pos.le)
    refine htri.trans_lt ?_
    rw [inv_mul_eq_div, div_lt_iff₀ hn_pos]
    have hCN : C < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    have hN_le : (N : ℝ) * ε < (n + 1 : ℝ) * ε :=
      mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_of_le hn) hε
    linarith
  have hpart2 : ∀ t ∈ Ico (0 : ℝ) 1, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∀ f : HarmonicBlochSpace α, ‖f‖ ≤ 1 → ∀ z ∈ closedBall (0 : ℂ) t,
        ‖(f - L n f) z‖ < ε := by
    intro t ht ε hε
    obtain ⟨N, hN⟩ := hpart1 t ht (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn f hf z hz ↦ ?_⟩
    have hz_ball : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball ht.2 hz
    have h0 : (f - L n f) 0 = 0 := by
      rw [sub_apply, cesaroRadialDilationCLM_apply_zero, sub_self]
    have hftc := norm_sub_rad_le_integral_of_contDiffOn
      ((f - L n f).contDiffOn.of_le one_le_two) le_rfl zero_le_one le_rfl hz_ball
    rw [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, h0, sub_zero] at hftc
    have hint : IntervalIntegrable (fun s : ℝ ↦ ‖z‖ *
        (‖planarWirtingerDeriv (f - L n f) ((s : ℂ) * z)‖ +
          ‖planarWirtingerDerivBar (f - L n f) ((s : ℂ) * z)‖)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_radial_wirtinger (f - L n f) hz_ball
    have hmono : ∫ s in (0 : ℝ)..1, ‖z‖ *
        (‖planarWirtingerDeriv (f - L n f) ((s : ℂ) * z)‖ +
          ‖planarWirtingerDerivBar (f - L n f) ((s : ℂ) * z)‖) ≤
        ∫ _ in (0 : ℝ)..1, ε / 2 := by
      refine intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const
        fun s hs ↦ ?_
      have hsz : (s : ℂ) * z ∈ closedBall (0 : ℂ) t := by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (norm_nonneg z) hs.2).trans (mem_closedBall_zero_iff.mp hz)
      have hz_le1 : ‖z‖ ≤ 1 := (mem_closedBall_zero_iff.mp hz).trans ht.2.le
      calc ‖z‖ * _ ≤ 1 * (ε / 2) :=
          mul_le_mul hz_le1 (hN n hn f hf ((s : ℂ) * z) hsz).le (by positivity) zero_le_one
        _ = ε / 2 := one_mul _
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hmono
    exact (hftc.trans hmono).trans_lt (half_lt_self hε)
  have hpart3 : α < 1 → ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∀ f : HarmonicBlochSpace α, ‖f‖ ≤ 1 → ∀ z ∈ ball (0 : ℂ) 1,
        ‖(f - L n f) z‖ < ε := by
    intro hα1 ε hε
    let q : ℝ := (2 : ℝ)⁻¹ ^ (1 - α)
    have hq_pos : 0 < q := by positivity
    have hq_lt1 : q < 1 := Real.rpow_lt_one (by positivity) (by norm_num) (sub_pos.mpr hα1)
    let C : ℝ := q / ((1 - α) * (1 - q))
    obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
    refine ⟨N, fun n hn f hf z hz ↦ ?_⟩
    have hsem_le1 : f.seminorm ≤ 1 := by
      rw [norm_eq_norm_zero_add_seminorm] at hf; linarith [norm_nonneg (f 0)]
    rw [show L n f = cesaroRadialDilationCLM hα.le r hr' n f from rfl,
      sub_cesaro_apply_of_mem hα.le r hr' n f hz, norm_mul, norm_inv,
      show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    have hsum_le : ‖∑ k ∈ Finset.range (n + 1), (f z - f ((r k : ℂ) * z))‖ ≤ C := by
      calc ‖∑ k ∈ Finset.range (n + 1), (f z - f ((r k : ℂ) * z))‖
          ≤ ∑ k ∈ Finset.range (n + 1), ‖f z - f ((r k : ℂ) * z)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (n + 1), ((1 - r k) ^ (1 - α) / (1 - α)) * f.seminorm :=
            Finset.sum_le_sum fun k _ ↦
              f.norm_sub_rad_le_of_lt_one hα hα1 (hr' k).1 (hr' k).2 hz
        _ ≤ ∑ k ∈ Finset.range (n + 1), q ^ (k + 1) / (1 - α) :=
            Finset.sum_le_sum fun k _ ↦ by
              have hpow_eq : (1 - r k) ^ (1 - α) = q ^ (k + 1) := by
                dsimp [r, q]
                rw [show 1 - (1 - (2 : ℝ)⁻¹ ^ (k + 1)) = (2 : ℝ)⁻¹ ^ (k + 1) by ring,
                  ← Real.rpow_natCast ((2 : ℝ)⁻¹) (k + 1), ← Real.rpow_mul (by norm_num),
                  mul_comm ((k + 1 : ℕ) : ℝ) (1 - α), Real.rpow_mul (by norm_num),
                  Real.rpow_natCast]
              rw [hpow_eq]
              exact mul_le_of_le_one_right (div_nonneg (by positivity) (by linarith)) hsem_le1
        _ = (q / (1 - α)) * ∑ k ∈ Finset.range (n + 1), q ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [pow_succ']; ring
        _ ≤ (q / (1 - α)) * (1 / (1 - q)) := by
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hq_pos.le (by linarith))
            rw [geom_sum_eq hq_lt1.ne,
              show (q ^ (n + 1) - 1) / (q - 1) = (1 - q ^ (n + 1)) / (1 - q) by
                rw [← neg_div_neg_eq]; ring_nf]
            exact div_le_div_of_nonneg_right
              (by linarith [pow_nonneg hq_pos.le (n + 1)]) (sub_pos.mpr hq_lt1).le
        _ = C := by dsimp [C]; rw [div_mul_div_comm, mul_one]
    have hn_pos : (0 : ℝ) < n + 1 := by positivity
    calc ((↑(n + 1) : ℝ)⁻¹) * ‖∑ k ∈ Finset.range (n + 1), (f z - f ((r k : ℂ) * z))‖
        ≤ (n + 1 : ℝ)⁻¹ * C := by
          simpa only [Nat.cast_add, Nat.cast_one] using
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
      _ < ε := by
          rw [inv_mul_eq_div, div_lt_iff₀ hn_pos]
          have hCN : C < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
          have hN_le : (N : ℝ) * ε < (n + 1 : ℝ) * ε :=
            mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_of_le hn) hε
          linarith
  have hpart4 : Filter.limsup (fun n : ℕ ↦
      ‖ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) - L n‖) atTop ≤ 1 := by
    have hcob : Filter.IsCoboundedUnder (· ≤ ·) atTop
        (fun n : ℕ ↦ ‖ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) - L n‖) :=
      Filter.isCoboundedUnder_le_of_le atTop fun n ↦ norm_nonneg _
    have hbd : Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun n : ℕ ↦ ‖ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) - L n‖) :=
      ⟨2, Filter.eventually_atTop.mpr ⟨0, fun n _ ↦
        (norm_sub_le (ContinuousLinearMap.id ℂ _) (L n)).trans
          (by linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := HarmonicBlochSpace α),
            norm_cesaroRadialDilationCLM_le_one hα.le r hr' n])⟩⟩
    rw [Filter.limsup_le_iff' hcob hbd]
    intro y hy
    let ε : ℝ := (y - 1) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hy)
    let η : ℝ := min (1 / 4 : ℝ) (min ((ε ^ (1 / α)) / 2) (ε / (1 + 2 * 4 ^ (α + 1))))
    have hη_pos : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hη_half : η < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
    have hη_pow : (2 * η) ^ α ≤ ε := by
      have h1 : 2 * η ≤ ε ^ (1 / α) := by
        have hle : η ≤ (ε ^ (1 / α)) / 2 := (min_le_right _ _).trans (min_le_left _ _)
        linarith
      calc (2 * η) ^ α ≤ (ε ^ (1 / α)) ^ α := Real.rpow_le_rpow (by positivity) h1 hα.le
        _ = ε := by rw [← Real.rpow_mul hε.le, one_div_mul_cancel hα.ne', Real.rpow_one]
    have hη_small : (1 + 2 * 4 ^ (α + 1)) * η ≤ ε :=
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
        (by positivity)).trans_eq (mul_div_cancel₀ ε (by positivity))
    let M : ℕ := Nat.ceil (1 / η ^ 2) + 1
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 * (M : ℝ)) / ε)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [hy]) fun f ↦ ?_
    have hf0 : (f - L n f) 0 = 0 := by
      rw [sub_apply, cesaroRadialDilationCLM_apply_zero, sub_self]
    have hsem_le : (f - L n f).seminorm ≤ y * f.seminorm := by
      refine (seminorm_le_iff _).mpr fun z hz ↦ ?_
      let g : ℕ → HarmonicBlochSpace α :=
        fun k ↦ f - radialDilationCLM hα.le (hr' k).1 (hr' k).2 f
      rw [show L n f = cesaroRadialDilationCLM hα.le r hr' n f from rfl,
        sub_cesaro_eq_avg hα.le r hr' n f]
      have hcongr_sum : (⇑(((n + 1 : ℂ)⁻¹) • ∑ k ∈ Finset.range (n + 1), g k) : ℂ → ℂ) =
          fun w ↦ (n + 1 : ℂ)⁻¹ * (∑ k ∈ Finset.range (n + 1), g k w) := by
        ext w; rw [smul_apply]; congr 1
        by_cases hw : w ∈ ball (0 : ℂ) 1
        · change evalCLM hw (∑ k ∈ Finset.range (n + 1), g k) = _; rw [map_sum]; rfl
        · simp [hw]
      have hwt_avg : harmonicBlochWeight α
            (⇑(((n + 1 : ℂ)⁻¹) • ∑ k ∈ Finset.range (n + 1), g k)) z ≤
          (n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), harmonicBlochWeight α (⇑(g k)) z := by
        rw [hcongr_sum, harmonicBlochWeight_const_mul, norm_inv,
          show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
        have htri_sum : harmonicBlochWeight α
              (fun w ↦ ∑ k ∈ Finset.range (n + 1), g k w) z ≤
            ∑ k ∈ Finset.range (n + 1), harmonicBlochWeight α (⇑(g k)) z := by
          have heq : (fun w ↦ ∑ k ∈ Finset.range (n + 1), g k w) =ᶠ[𝓝 z]
              ⇑(∑ k ∈ Finset.range (n + 1), g k) :=
            eventuallyEq_on_ball (fun _ hw ↦ by
              change _ = evalCLM hw (∑ k ∈ Finset.range (n + 1), g k); rw [map_sum]; rfl) hz
          have hd_sum : planarWirtingerDeriv (fun w ↦ ∑ k ∈ Finset.range (n + 1), g k w) z =
              ∑ k ∈ Finset.range (n + 1), planarWirtingerDeriv (⇑(g k)) z := by
            rw [heq.planarWirtingerDeriv]
            change wirtingerDerivEvalCLM hz (∑ k ∈ Finset.range (n + 1), g k) = _
            rw [map_sum]; rfl
          have hb_sum : planarWirtingerDerivBar (fun w ↦ ∑ k ∈ Finset.range (n + 1), g k w) z =
              ∑ k ∈ Finset.range (n + 1), planarWirtingerDerivBar (⇑(g k)) z := by
            rw [heq.planarWirtingerDerivBar]
            change conjWirtingerDerivEvalCLM hz (∑ k ∈ Finset.range (n + 1), g k) = _
            rw [map_sum]; rfl
          rw [harmonicBlochWeight_apply, hd_sum, hb_sum]
          have hadd := add_le_add
            (norm_sum_le (Finset.range (n + 1)) fun k ↦ planarWirtingerDeriv (⇑(g k)) z)
            (norm_sum_le (Finset.range (n + 1)) fun k ↦ planarWirtingerDerivBar (⇑(g k)) z)
          rw [← Finset.sum_add_distrib] at hadd
          calc (1 - ‖z‖ ^ 2) ^ α * _
              ≤ (1 - ‖z‖ ^ 2) ^ α * ∑ k ∈ Finset.range (n + 1), _ :=
                mul_le_mul_of_nonneg_left hadd
                  (Real.rpow_nonneg (one_sub_norm_sq_pos hz).le α)
            _ = ∑ k ∈ Finset.range (n + 1), _ := by rw [Finset.mul_sum]; rfl
        simpa only [Nat.cast_add, Nat.cast_one] using
          mul_le_mul_of_nonneg_left htri_sum (by positivity)
      let u : ℝ := 1 - ‖z‖
      have hu_pos : 0 < u := sub_pos.mpr (mem_ball_zero_iff.mp hz)
      let S := (Finset.range (n + 1)).filter fun k ↦
        η * ((2 : ℝ)⁻¹ ^ (k + 1)) < u ∧ η * u < (2 : ℝ)⁻¹ ^ (k + 1)
      have hS_card : S.card ≤ M := card_dyadic_band_le hη_pos hu_pos n
      have hgood : ∀ k ∈ Finset.range (n + 1) \ S,
          harmonicBlochWeight α (⇑(g k)) z ≤ (1 + ε) * f.seminorm := fun k hk ↦ by
        rw [Finset.mem_sdiff, Finset.mem_filter] at hk
        have hnot : ¬ (η * ((2 : ℝ)⁻¹ ^ (k + 1)) < u ∧ η * u < (2 : ℝ)⁻¹ ^ (k + 1)) :=
          fun h ↦ hk.2 ⟨hk.1, h⟩
        have h1mr : 1 - r k = (2 : ℝ)⁻¹ ^ (k + 1) := by dsimp [r]; ring
        rcases not_and_or.mp hnot with hA | hB
        · exact harmonicBlochWeight_id_sub_rad_good_large hα (hr' k).1 (hr' k).2 hη_pow f hz
            (by rw [h1mr]; exact not_lt.mp hA)
        · exact harmonicBlochWeight_id_sub_rad_good_small hα (hr' k).1 (hr' k).2 hη_pos
            hη_half hη_small f hz (by rw [h1mr]; exact not_lt.mp hB)
      have hbad : ∀ k, harmonicBlochWeight α (⇑(g k)) z ≤ 2 * f.seminorm := fun k ↦ by
        have hcoe : (⇑(g k) : ℂ → ℂ) =
            fun w ↦ f w - radialDilationCLM hα.le (hr' k).1 (hr' k).2 f w :=
          funext fun w ↦ sub_apply _ _ w
        have htri : harmonicBlochWeight α (⇑(g k)) z ≤
            harmonicBlochWeight α f z +
              harmonicBlochWeight α (radialDilationCLM hα.le (hr' k).1 (hr' k).2 f) z := by
          rw [hcoe]
          exact harmonicBlochWeight_sub_le α hz (f.differentiableAt_real hz)
            ((radialDilationCLM hα.le (hr' k).1 (hr' k).2 f).differentiableAt_real hz)
        have h2 : harmonicBlochWeight α (radialDilationCLM hα.le (hr' k).1 (hr' k).2 f) z ≤
            f.seminorm :=
          ((radialDilationCLM hα.le (hr' k).1 (hr' k).2 f).harmonicBlochWeight_le_seminorm
              hz).trans
            ((seminorm_radialDilationCLM_le hα.le (hr' k).1 (hr' k).2 f).trans
              (mul_le_of_le_one_left f.seminorm_nonneg (hr' k).2.le))
        linarith [f.harmonicBlochWeight_le_seminorm hz]
      have hsum_bd : ∑ k ∈ Finset.range (n + 1), harmonicBlochWeight α (⇑(g k)) z ≤
          ((n + 1 : ℝ) * (1 + ε) + 2 * (M : ℝ)) * f.seminorm := by
        have hS_sub : S ⊆ Finset.range (n + 1) := Finset.filter_subset _ _
        rw [← Finset.sum_sdiff hS_sub]
        have h1 : ∑ k ∈ Finset.range (n + 1) \ S, harmonicBlochWeight α (⇑(g k)) z ≤
            (n + 1 : ℝ) * ((1 + ε) * f.seminorm) := by
          calc ∑ k ∈ Finset.range (n + 1) \ S, harmonicBlochWeight α (⇑(g k)) z
              ≤ ∑ _k ∈ Finset.range (n + 1) \ S, (1 + ε) * f.seminorm :=
                Finset.sum_le_sum fun k hk ↦ hgood k hk
            _ = ((Finset.range (n + 1) \ S).card : ℝ) * ((1 + ε) * f.seminorm) := by simp
            _ ≤ (n + 1 : ℝ) * ((1 + ε) * f.seminorm) := by
                refine mul_le_mul_of_nonneg_right ?_
                  (mul_nonneg (by positivity) f.seminorm_nonneg)
                exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans (by simp)
        have h2 : ∑ k ∈ S, harmonicBlochWeight α (⇑(g k)) z ≤ (M : ℝ) * (2 * f.seminorm) := by
          calc ∑ k ∈ S, harmonicBlochWeight α (⇑(g k)) z
              ≤ ∑ _k ∈ S, 2 * f.seminorm := Finset.sum_le_sum fun k _ ↦ hbad k
            _ = (S.card : ℝ) * (2 * f.seminorm) := by simp
            _ ≤ (M : ℝ) * (2 * f.seminorm) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hS_card)
                  (mul_nonneg zero_le_two f.seminorm_nonneg)
        linarith
      have hn_pos : (0 : ℝ) < n + 1 := by positivity
      have hfinal_c : (n + 1 : ℝ)⁻¹ * ((n + 1 : ℝ) * (1 + ε) + 2 * (M : ℝ)) ≤ y := by
        have hM_le : 2 * (M : ℝ) ≤ (n + 1 : ℝ) * ε := by
          have hN_lt : 2 * (M : ℝ) < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
          have hN_le : (N : ℝ) * ε < (n + 1 : ℝ) * ε :=
            mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_of_le hn) hε
          linarith
        calc (n + 1 : ℝ)⁻¹ * ((n + 1 : ℝ) * (1 + ε) + 2 * (M : ℝ))
            ≤ (n + 1 : ℝ)⁻¹ * ((n + 1 : ℝ) * (1 + ε) + (n + 1 : ℝ) * ε) :=
              mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hn_pos.le)
          _ = 1 + 2 * ε := by field_simp [hn_pos.ne']; ring
          _ = y := by dsimp [ε]; ring
      calc harmonicBlochWeight α _ z
          ≤ (n + 1 : ℝ)⁻¹ * (((n + 1 : ℝ) * (1 + ε) + 2 * (M : ℝ)) * f.seminorm) :=
            hwt_avg.trans (mul_le_mul_of_nonneg_left hsum_bd (inv_nonneg.mpr hn_pos.le))
        _ = ((n + 1 : ℝ)⁻¹ * ((n + 1 : ℝ) * (1 + ε) + 2 * (M : ℝ))) * f.seminorm := by ring
        _ ≤ y * f.seminorm := mul_le_mul_of_nonneg_right hfinal_c f.seminorm_nonneg
    have hsem_norm : f.seminorm ≤ ‖f‖ := by
      rw [norm_eq_norm_zero_add_seminorm]; linarith [norm_nonneg (f 0)]
    rw [_root_.sub_apply, ContinuousLinearMap.id_apply,
      norm_eq_norm_zero_add_seminorm, hf0, norm_zero, zero_add]
    exact hsem_le.trans (mul_le_mul_of_nonneg_left hsem_norm (by linarith [hy]))
  have hpart5 : Filter.limsup (fun n : ℕ ↦
      ‖ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace α) - L₀ n‖) atTop ≤ 1 := by
    have hle : ∀ n : ℕ,
        ‖ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace α) - L₀ n‖ ≤
          ‖ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) - L n‖ := fun n ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
      have hcoe : ((ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace α) - L₀ n) f :
            HarmonicBlochSpace α) =
          (ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) - L n) f.val := by
        rw [_root_.sub_apply, ContinuousLinearMap.id_apply,
          AddSubgroupClass.coe_sub, coe_cesaroLittleRadialDilationCLM_apply]
        rfl
      rw [← Submodule.norm_coe
          ((ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace α) - L₀ n) f),
        hcoe, ← Submodule.norm_coe f]
      exact (ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) - L n).le_opNorm f.val
    have hcob : Filter.IsCoboundedUnder (· ≤ ·) atTop
        (fun n : ℕ ↦ ‖ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace α) - L₀ n‖) :=
      Filter.isCoboundedUnder_le_of_le atTop fun n ↦
        norm_nonneg (ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace α) - L₀ n)
    have hbd : Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun n : ℕ ↦ ‖ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) - L n‖) :=
      ⟨2, Filter.eventually_atTop.mpr ⟨0, fun n _ ↦
        (norm_sub_le (ContinuousLinearMap.id ℂ _) (L n)).trans
          (by linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := HarmonicBlochSpace α),
            norm_cesaroRadialDilationCLM_le_one hα.le r hr' n])⟩⟩
    exact (Filter.limsup_le_limsup (Filter.Eventually.of_forall hle) hcob hbd).trans hpart4
  exact ⟨r, hr, hlim_r, hpart1, hpart2, hpart3, hpart4, hpart5⟩

end CesaroApproximation

/-! ### 2. Logarithmic Boundary Tail Bound for $\alpha = 1$ -/

section LogTailBound

private lemma half_log_ratio_le_neg_log_one_sub_sq {x : ℝ} (hx0 : 9 / 10 ≤ x) (hx1 : x < 1) :
    (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)) ≤ -Real.log (1 - x ^ 2) := by
  have h1mx : 0 < 1 - x := sub_pos.mpr hx1
  have h1px : 0 < 1 + x := by linarith
  have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith
  have hpoly : (1 - x) * (1 + x) ^ 3 ≤ 1 := by
    have hle1 : 1 - x ≤ 1 / 10 := by linarith
    have hle2 : (1 + x) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ h1px.le (by linarith) 3
    calc (1 - x) * (1 + x) ^ 3 ≤ (1 / 10) * 2 ^ 3 :=
          mul_le_mul hle1 hle2 (by positivity) (by positivity)
      _ ≤ 1 := by norm_num
  have hrat : (1 + x) / (1 - x) ≤ ((1 - x ^ 2) ^ 2)⁻¹ := by
    rw [inv_eq_one_div, div_le_div_iff₀ h1mx (sq_pos_of_pos h1mx2), one_mul]
    calc (1 + x) * (1 - x ^ 2) ^ 2 = (1 - x) * ((1 - x) * (1 + x) ^ 3) := by ring
      _ ≤ (1 - x) * 1 := mul_le_mul_of_nonneg_left hpoly h1mx.le
      _ = 1 - x := mul_one _
  have hlog := Real.log_le_log (div_pos h1px h1mx) hrat
  rw [Real.log_inv, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma norm_sub_rad_le_half_log {f : HarmonicBlochSpace 1} (hf : ‖f‖ ≤ 1)
    {r₀ : ℝ} (hr0 : 0 ≤ r₀) (hr1 : r₀ < 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z - f ((r₀ : ℂ) * z)‖ ≤ (1 / 2 : ℝ) * Real.log ((1 + ‖z‖) / (1 - ‖z‖)) := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hzr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hsem : f.seminorm ≤ 1 := by
    rw [norm_eq_norm_zero_add_seminorm] at hf; linarith [norm_nonneg (f 0)]
  have hftc := norm_sub_rad_le_integral_of_contDiffOn (f.contDiffOn.of_le one_le_two)
    hr0 hr1.le le_rfl hz
  rw [Complex.ofReal_one, one_mul] at hftc
  have hcont_w := continuousOn_radial_wirtinger f hz
  have hcont_rhs : ContinuousOn (fun t : ℝ ↦ ‖z‖ * (1 - (t * ‖z‖) ^ 2)⁻¹) (Icc 0 1) := by
    refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ ?_)
    have htz : t * ‖z‖ < 1 := by nlinarith [ht.1, ht.2, hzr_pos]
    nlinarith [mul_nonneg ht.1 hzr_pos.le]
  have hmono1 : ∫ t in r₀..1, ‖z‖ *
      (‖planarWirtingerDeriv f ((t : ℂ) * z)‖ + ‖planarWirtingerDerivBar f ((t : ℂ) * z)‖) ≤
      ∫ t in r₀..1, ‖z‖ * (1 - (t * ‖z‖) ^ 2)⁻¹ := by
    refine intervalIntegral.integral_mono_on hr1.le
      ((hcont_w.mono (by rw [uIcc_of_le hr1.le]; exact fun _ ht ↦ ⟨hr0.trans ht.1, ht.2⟩)
        ).intervalIntegrable)
      ((hcont_rhs.mono (by rw [uIcc_of_le hr1.le]; exact fun _ ht ↦ ⟨hr0.trans ht.1, ht.2⟩)
        ).intervalIntegrable) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := hr0.trans ht.1
    have hwt := f.harmonicBlochWeight_le_seminorm (radial_mul_mem_ball ht0 ht.2 hz)
    rw [harmonicBlochWeight_apply, Real.rpow_one, norm_mul, Complex.norm_of_nonneg ht0] at hwt
    have hpos : 0 < 1 - (t * ‖z‖) ^ 2 := by
      have htz : t * ‖z‖ < 1 := by nlinarith [ht.2, hzr_pos]
      nlinarith [mul_nonneg ht0 hzr_pos.le]
    have hle : ‖planarWirtingerDeriv f ((t : ℂ) * z)‖ +
        ‖planarWirtingerDerivBar f ((t : ℂ) * z)‖ ≤ (1 - (t * ‖z‖) ^ 2)⁻¹ := by
      rw [← one_div, le_div_iff₀' hpos]
      exact hwt.trans hsem
    exact mul_le_mul_of_nonneg_left hle hzr_pos.le
  have hmono2 : ∫ t in r₀..1, ‖z‖ * (1 - (t * ‖z‖) ^ 2)⁻¹ ≤
      ∫ t in (0 : ℝ)..1, ‖z‖ * (1 - (t * ‖z‖) ^ 2)⁻¹ := by
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ ‖z‖ * (1 - (t * ‖z‖) ^ 2)⁻¹) volume 0 r₀ :=
      (hcont_rhs.mono (by rw [uIcc_of_le hr0]; exact fun _ ht ↦ ⟨ht.1, ht.2.trans hr1.le⟩)
        ).intervalIntegrable
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ ‖z‖ * (1 - (t * ‖z‖) ^ 2)⁻¹) volume r₀ 1 :=
      (hcont_rhs.mono (by rw [uIcc_of_le hr1.le]; exact fun _ ht ↦ ⟨hr0.trans ht.1, ht.2⟩)
        ).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..r₀, ‖z‖ * (1 - (t * ‖z‖) ^ 2)⁻¹ := by
      refine intervalIntegral.integral_nonneg hr0 fun t ht ↦ ?_
      have htz : t * ‖z‖ < 1 := by nlinarith [ht.1, ht.2.trans_lt hr1, hzr_pos]
      have hpos : 0 < 1 - (t * ‖z‖) ^ 2 := by nlinarith [mul_nonneg ht.1 hzr_pos.le]
      exact mul_nonneg hzr_pos.le (inv_nonneg.mpr hpos.le)
    linarith
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log ((1 + x * ‖z‖) / (1 - x * ‖z‖)))
        (‖z‖ * (1 - (t * ‖z‖) ^ 2)⁻¹) t := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    have h1p : 1 + t * ‖z‖ ≠ 0 := by nlinarith [ht.1, hzr_pos]
    have h1m : 1 - t * ‖z‖ ≠ 0 := by nlinarith [ht.2, hz1]
    have hlin1 : HasDerivAt (fun x : ℝ ↦ 1 + x * ‖z‖) ‖z‖ t := by
      simpa using ((hasDerivAt_id t).mul_const ‖z‖).const_add 1
    have hlin2 : HasDerivAt (fun x : ℝ ↦ 1 - x * ‖z‖) (-‖z‖) t := by
      simpa using ((hasDerivAt_id t).mul_const ‖z‖).const_sub 1
    have hrat : HasDerivAt (fun x : ℝ ↦ (1 + x * ‖z‖) / (1 - x * ‖z‖))
        ((‖z‖ * (1 - t * ‖z‖) - (1 + t * ‖z‖) * (-‖z‖)) / (1 - t * ‖z‖) ^ 2) t :=
      hlin1.div hlin2 h1m
    convert (hrat.log (div_ne_zero h1p h1m)).const_mul (1 / 2 : ℝ) using 1
    have h1m2 : 1 - (t * ‖z‖) ^ 2 ≠ 0 := by
      rw [show 1 - (t * ‖z‖) ^ 2 = (1 - t * ‖z‖) * (1 + t * ‖z‖) by ring]
      exact mul_ne_zero h1m h1p
    field_simp [h1p, h1m, h1m2]
    ring
  have heval : ∫ t in (0 : ℝ)..1, ‖z‖ * (1 - (t * ‖z‖) ^ 2)⁻¹ =
      (1 / 2 : ℝ) * Real.log ((1 + ‖z‖) / (1 - ‖z‖)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hcont_rhs.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable)]
    simp
  exact (hftc.trans (hmono1.trans hmono2)).trans_eq heval

/-- Explicit logarithmic boundary tail bound for `α = 1`: for every sequence `r : ℕ → [0, 1)`,
every `n : ℕ`, every `f : HarmonicBlochSpace 1` with `‖f‖ ≤ 1`, and every
`z ∈ Metric.ball 0 1` with `9 / 10 ≤ ‖z‖`,
`‖(f - cesaroRadialDilationCLM zero_le_one r hr n f) z‖ / (-Real.log (1 - ‖z‖ ^ 2)) ≤ 1`. -/
theorem norm_id_sub_cesaroRadialDilationCLM_div_neg_log_le_one
    (r : ℕ → ℝ) (hr : ∀ k, r k ∈ Ico (0 : ℝ) 1) (n : ℕ)
    {f : HarmonicBlochSpace 1} (hf : ‖f‖ ≤ 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hzs : (9 / 10 : ℝ) ≤ ‖z‖) :
    ‖(f - cesaroRadialDilationCLM zero_le_one r hr n f) z‖ /
      (-Real.log (1 - ‖z‖ ^ 2)) ≤ 1 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z2_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
  have h1z2_lt1 : 1 - ‖z‖ ^ 2 < 1 := by
    have hzpos : 0 < ‖z‖ := by linarith
    nlinarith
  have hlog_pos : 0 < -Real.log (1 - ‖z‖ ^ 2) := neg_pos.mpr (Real.log_neg h1z2_pos h1z2_lt1)
  have hnum_le : ‖(f - cesaroRadialDilationCLM zero_le_one r hr n f) z‖ ≤
      -Real.log (1 - ‖z‖ ^ 2) := by
    rw [sub_cesaro_apply_of_mem zero_le_one r hr n f hz, norm_mul, norm_inv,
      show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    have hsum_le : ‖∑ k ∈ Finset.range (n + 1), (f z - f ((r k : ℂ) * z))‖ ≤
        (n + 1 : ℝ) * (-Real.log (1 - ‖z‖ ^ 2)) := by
      calc ‖∑ k ∈ Finset.range (n + 1), (f z - f ((r k : ℂ) * z))‖
          ≤ ∑ k ∈ Finset.range (n + 1), ‖f z - f ((r k : ℂ) * z)‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range (n + 1), (-Real.log (1 - ‖z‖ ^ 2)) :=
            Finset.sum_le_sum fun k _ ↦
              (norm_sub_rad_le_half_log hf (hr k).1 (hr k).2 hz).trans
                (half_log_ratio_le_neg_log_one_sub_sq hzs hz1)
        _ = (n + 1 : ℝ) * (-Real.log (1 - ‖z‖ ^ 2)) := by simp
    have hn_pos : (0 : ℝ) < n + 1 := by positivity
    calc ((↑(n + 1) : ℝ)⁻¹) * ‖∑ k ∈ Finset.range (n + 1), (f z - f ((r k : ℂ) * z))‖
        ≤ (n + 1 : ℝ)⁻¹ * ((n + 1 : ℝ) * (-Real.log (1 - ‖z‖ ^ 2))) := by
          simpa only [Nat.cast_add, Nat.cast_one] using
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
      _ = -Real.log (1 - ‖z‖ ^ 2) := by field_simp [hn_pos.ne']
  exact (div_le_one hlog_pos).mpr hnum_le

/-- Uniform `limsup` logarithmic boundary tail bound for `α = 1`: there exists `s₀ ∈ (0, 1)` such
that for every `s ∈ [s₀, 1)`, the supremum over `‖f‖ ≤ 1` and `s < ‖z‖ < 1` of
`‖(f - L_n f)(z)‖ / (-log(1 - ‖z‖ ^ 2))` has `limsup ≤ 1`. -/
theorem tendsto_norm_id_sub_cesaro_div_neg_log_le_one
    (r : ℕ → ℝ) (hr : ∀ k, r k ∈ Ico (0 : ℝ) 1) :
    ∃ s₀ ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ico s₀ 1,
      Filter.limsup (fun n : ℕ ↦
        sSup ((fun p : {f : HarmonicBlochSpace 1 // ‖f‖ ≤ 1} ×
            {z : ℂ // z ∈ ball (0 : ℂ) 1 ∧ s < ‖z‖} ↦
          ‖(p.1.val - cesaroRadialDilationCLM zero_le_one r hr n p.1.val) p.2.val‖ /
            (-Real.log (1 - ‖p.2.val‖ ^ 2))) '' Set.univ)) atTop ≤ 1 := by
  refine ⟨9 / 10, ⟨by norm_num, by norm_num⟩, fun s hs ↦ ?_⟩
  let g : ℕ → {f : HarmonicBlochSpace 1 // ‖f‖ ≤ 1} ×
      {z : ℂ // z ∈ ball (0 : ℂ) 1 ∧ s < ‖z‖} → ℝ := fun n p ↦
    ‖(p.1.val - cesaroRadialDilationCLM zero_le_one r hr n p.1.val) p.2.val‖ /
      (-Real.log (1 - ‖p.2.val‖ ^ 2))
  let z₀ : {z : ℂ // z ∈ ball (0 : ℂ) 1 ∧ s < ‖z‖} :=
    ⟨((s + 1) / 2 : ℂ), by
      have hs0 : 0 ≤ (s + 1) / 2 := by linarith [hs.1]
      have hnorm : ‖((s + 1) / 2 : ℂ)‖ = (s + 1) / 2 := by
        rw [show ((s + 1) / 2 : ℂ) = (((s + 1) / 2 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_of_nonneg hs0]
      rw [mem_ball_zero_iff, hnorm]
      exact ⟨by linarith [hs.2], by linarith [hs.2]⟩⟩
  have hne : ∀ n : ℕ, (g n '' Set.univ).Nonempty := fun n ↦
    ⟨g n (⟨0, by simp⟩, z₀), ⟨(⟨0, by simp⟩, z₀), Set.mem_univ _, rfl⟩⟩
  have hmem_le : ∀ n : ℕ, ∀ y ∈ g n '' Set.univ, y ≤ 1 := by
    rintro n _ ⟨p, -, rfl⟩
    exact norm_id_sub_cesaroRadialDilationCLM_div_neg_log_le_one r hr n p.1.property p.2.property.1
      (hs.1.trans p.2.property.2.le)
  have hle1 : ∀ n : ℕ, sSup (g n '' Set.univ) ≤ 1 := fun n ↦ csSup_le (hne n) (hmem_le n)
  have hnn : ∀ n : ℕ, 0 ≤ sSup (g n '' Set.univ) := fun n ↦
    le_csSup ⟨1, hmem_le n⟩ ⟨(⟨0, by simp⟩, z₀), Set.mem_univ _, by simp [g]⟩
  exact Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le atTop hnn)
    (Filter.Eventually.of_forall hle1)

end LogTailBound

end HarmonicBlochSpace

end Complex
