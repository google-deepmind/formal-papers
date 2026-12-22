module

public import PaperLib.Analysis.CylinderFunction.Hankel

import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Complex Right-Half-Plane Asymptotics for Cylinder Functions

This module establishes complex right-half-plane (`0 < z.re`) large-argument asymptotics for the
Hankel functions `Complex.hankelH2`, `Complex.hankelH1`, and the Bessel function of the first kind
`Complex.besselJ` across general complex orders `ν : ℂ`:

* **Large-`|z|` right-half-plane asymptotics**: for every `ν : ℂ`, uniform
  `O(e^{± Im z} |z|^{-3/2})` and `O(e^{|Im z|} |z|^{-3/2})` remainder bounds for
  `Complex.hankelH2 ν z`, `Complex.hankelH1 ν z`, and `Complex.besselJ ν z` on
  `{z : ℂ | 0 < z.re ∧ 1 ≤ ‖z‖}`, proved via Olver's horizontal-ray Volterra Neumann series,
  Wronskian identification on `(R, ∞)` for `ν ∈ (0, 1 / 2)`, analytic continuation in `z` and `ν`,
  and Schwarz reflection.

## Main declarations

* `Complex.exists_norm_hankelH2_sub_lead_le`: large-`|z|` right-half-plane asymptotic bound for
  `Complex.hankelH2`.
* `Complex.exists_norm_hankelH1_sub_lead_le`: large-`|z|` right-half-plane asymptotic bound for
  `Complex.hankelH1`.
* `Complex.exists_norm_besselJ_sub_cos_le`: large-`|z|` right-half-plane cosine asymptotic bound
  for `Complex.besselJ`.

## References

* Peter Schlosser, *Time evolution of superoscillations for the Schr\"odinger equation in
  $\mathbb{R}\setminus\{0\}$*, arXiv:2203.10055 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Metric MeasureTheory
open scoped Nat Topology Real

namespace Complex

/-! ### Olver's horizontal-ray domain and Volterra step operator -/

private def olverDomain (R : ℝ) : Set ℂ :=
  {w : ℂ | -R / 4 < w.re ∧ (R / 4 < w.re ∨ R / 4 < |w.im|)}

private lemma isOpen_olverDomain (R : ℝ) : IsOpen (olverDomain R) :=
  (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_const continuous_re).union
      (isOpen_lt continuous_const (continuous_abs.comp continuous_im)))

private lemma add_ofReal_mem_olverDomain {R s : ℝ} {w : ℂ}
    (hw : w ∈ olverDomain R) (hs : 0 ≤ s) : w + (s : ℂ) ∈ olverDomain R := by
  refine ⟨by simp only [add_re, ofReal_re]; linarith [hw.1], ?_⟩
  rcases hw.2 with hre | him
  · exact Or.inl (by simp only [add_re, ofReal_re]; linarith)
  · exact Or.inr (by simpa only [add_im, ofReal_im, add_zero] using him)

private lemma norm_gt_quarter_of_mem_olverDomain {R : ℝ} {w : ℂ} (hw : w ∈ olverDomain R) :
    R / 4 < ‖w‖ := by
  rcases hw.2 with hre | him
  · exact hre.trans_le ((le_abs_self w.re).trans (abs_re_le_norm w))
  · exact him.trans_le (abs_im_le_norm w)

private lemma norm_add_ofReal_ge_quarter {R s : ℝ} {w : ℂ}
    (hw : w ∈ olverDomain R) (hs : 0 ≤ s) : (‖w‖ + s) / 4 ≤ ‖w + (s : ℂ)‖ := by
  have h1 : w.re + s ≤ ‖w + (s : ℂ)‖ := by
    calc w.re + s = (w + (s : ℂ)).re := by simp
      _ ≤ |(w + (s : ℂ)).re| := le_abs_self _
      _ ≤ ‖w + (s : ℂ)‖ := abs_re_le_norm _
  have h2 : |w.im| ≤ ‖w + (s : ℂ)‖ := by
    simpa using abs_im_le_norm (w + (s : ℂ))
  have hsum : ‖w‖ ≤ |w.re| + |w.im| := norm_le_abs_re_add_abs_im w
  by_cases hre0 : 0 ≤ w.re
  · rw [abs_of_nonneg hre0] at hsum
    linarith [abs_nonneg w.im]
  · push Not at hre0
    rw [abs_of_neg hre0] at hsum
    have him : R / 4 < |w.im| := hw.2.resolve_left (fun ha ↦ by linarith [hw.1])
    linarith [hw.1]

private lemma closedBall_subset_olverDomain {R : ℝ} {z : ℂ}
    (hre : 0 < z.re) (hnorm : R < ‖z‖) : closedBall z (R / 4) ⊆ olverDomain R := by
  intro w hw
  rw [mem_closedBall, dist_eq_norm] at hw
  have hre_diff : |w.re - z.re| ≤ R / 4 := (abs_re_le_norm (w - z)).trans hw
  have him_diff : |w.im - z.im| ≤ R / 4 := (abs_im_le_norm (w - z)).trans hw
  have hsum : R < z.re + |z.im| := by
    have h := norm_le_abs_re_add_abs_im z
    rw [abs_of_pos hre] at h
    linarith
  refine ⟨by linarith [(abs_le.mp hre_diff).1], ?_⟩
  by_cases hzre : R / 2 < z.re
  · exact Or.inl (by linarith [(abs_le.mp hre_diff).1])
  · have hzim : R / 2 < |z.im| := by linarith
    have hwim : |z.im| - |w.im - z.im| ≤ |w.im| := by
      have h := abs_sub_abs_le_abs_sub z.im w.im
      rw [abs_sub_comm] at h
      linarith
    exact Or.inr (by linarith)

private lemma mem_olverDomain_of_re_pos_of_lt_norm {R : ℝ} (hR : 0 ≤ R) {z : ℂ}
    (hre : 0 < z.re) (hnorm : R < ‖z‖) : z ∈ olverDomain R :=
  closedBall_subset_olverDomain hre hnorm (mem_closedBall_self (by positivity))

private lemma hasDerivAt_neg_inv_add (c s : ℝ) (hc : 0 < c + s) :
    HasDerivAt (fun t : ℝ ↦ -(c + t)⁻¹) (((c + s) ^ 2)⁻¹) s := by
  have h := ((hasDerivAt_id' s).const_add c).inv hc.ne'
  refine h.neg.congr_deriv ?_
  ring

private lemma tendsto_neg_inv_add_atTop (c : ℝ) :
    Tendsto (fun t : ℝ ↦ -(c + t)⁻¹) atTop (𝓝 (0 : ℝ)) := by
  simpa using ((tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop c tendsto_id)).neg)

private lemma integrableOn_inv_add_sq_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun s : ℝ ↦ ((c + s) ^ 2)⁻¹) (Ioi 0) := by
  refine integrableOn_Ioi_deriv_of_nonneg'
    (fun s (hs : 0 ≤ s) ↦ hasDerivAt_neg_inv_add c s (by linarith))
    (fun s _ ↦ by positivity) (tendsto_neg_inv_add_atTop c)

private lemma integral_inv_add_sq_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ s in Ioi (0 : ℝ), ((c + s) ^ 2)⁻¹ = c⁻¹ := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun s (hs : 0 ≤ s) ↦ hasDerivAt_neg_inv_add c s (by linarith))
    (fun s _ ↦ by positivity) (tendsto_neg_inv_add_atTop c)
  simpa using h

private lemma norm_one_sub_exp_neg_two_mul_I_le (s : ℝ) :
    ‖(1 : ℂ) - exp (-2 * I * (s : ℂ))‖ ≤ 2 := by
  calc ‖(1 : ℂ) - exp (-2 * I * (s : ℂ))‖
      ≤ ‖(1 : ℂ)‖ + ‖exp (-2 * I * (s : ℂ))‖ := norm_sub_le _ _
    _ = 1 + Real.exp ((-2 * I * (s : ℂ)).re) := by rw [norm_one, Complex.norm_exp]
    _ = 2 := by simp; norm_num

private def olverKernel (s : ℝ) : ℂ :=
  1 - exp (-2 * I * (s : ℂ))

private lemma continuous_olverKernel : Continuous olverKernel := by
  unfold olverKernel; fun_prop

private lemma norm_olverKernel_le (s : ℝ) : ‖olverKernel s‖ ≤ 2 :=
  norm_one_sub_exp_neg_two_mul_I_le s

private def olverStep (μ : ℂ) (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  (μ / (2 * I)) * ∫ s in Ioi (0 : ℝ), olverKernel s * f (w + (s : ℂ)) / (w + (s : ℂ)) ^ 2

private lemma mul_div_div_four_sq (x a : ℝ) :
    2 * x / (a / 4) ^ 2 = 32 * x * (a ^ 2)⁻¹ := by
  rw [div_pow, div_div_eq_mul_div, div_eq_mul_inv]; ring

private lemma norm_olverKernel_mul_div_sq_le {R M s : ℝ} (hR : 0 < R) {w : ℂ}
    (hw : w ∈ olverDomain R) (hs : 0 ≤ s) {y : ℂ} (hy : ‖y‖ ≤ M) :
    ‖olverKernel s * y / (w + (s : ℂ)) ^ 2‖ ≤ 32 * M * ((‖w‖ + s) ^ 2)⁻¹ := by
  have hw_pos : 0 < ‖w‖ := (div_pos hR (by norm_num)).trans (norm_gt_quarter_of_mem_olverDomain hw)
  have hM0 : 0 ≤ M := (norm_nonneg y).trans hy
  have hge : (‖w‖ + s) / 4 ≤ ‖w + (s : ℂ)‖ := norm_add_ofReal_ge_quarter hw hs
  have hpos : 0 < (‖w‖ + s) / 4 := by positivity
  rw [norm_div, norm_mul, norm_pow]
  calc ‖olverKernel s‖ * ‖y‖ / ‖w + (s : ℂ)‖ ^ 2
      ≤ 2 * M / ((‖w‖ + s) / 4) ^ 2 := by gcongr; exact norm_olverKernel_le s
    _ = 32 * M * ((‖w‖ + s) ^ 2)⁻¹ := mul_div_div_four_sq M (‖w‖ + s)

private lemma integrableOn_olverStep_integrand {R M : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf_cont : ContinuousOn f (olverDomain R))
    (hf_bd : ∀ u ∈ olverDomain R, ‖f u‖ ≤ M) {w : ℂ} (hw : w ∈ olverDomain R) :
    IntegrableOn (fun s : ℝ ↦ olverKernel s * f (w + (s : ℂ)) / (w + (s : ℂ)) ^ 2) (Ioi 0) := by
  have hw_pos : 0 < ‖w‖ := (div_pos hR (by norm_num)).trans (norm_gt_quarter_of_mem_olverDomain hw)
  have hcont : ContinuousOn
      (fun s : ℝ ↦ olverKernel s * f (w + (s : ℂ)) / (w + (s : ℂ)) ^ 2) (Ioi 0) := by
    have hadd : MapsTo (fun s : ℝ ↦ w + (s : ℂ)) (Ioi 0) (olverDomain R) :=
      fun s hs ↦ add_ofReal_mem_olverDomain hw (le_of_lt hs)
    refine (continuous_olverKernel.continuousOn.mul
      (hf_cont.comp (continuous_const.add continuous_ofReal).continuousOn hadd)).div
      (((continuous_const.add continuous_ofReal).pow 2).continuousOn) fun s hs ↦ ?_
    have hpos : 0 < (‖w‖ + s) / 4 := by linarith [mem_Ioi.mp hs]
    exact pow_ne_zero 2 (norm_pos_iff.mp (hpos.trans_le
      (norm_add_ofReal_ge_quarter hw (le_of_lt hs))))
  refine ((integrableOn_inv_add_sq_Ioi hw_pos).const_mul (32 * M)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact norm_olverKernel_mul_div_sq_le hR hw (le_of_lt hs)
    (hf_bd _ (add_ofReal_mem_olverDomain hw (le_of_lt hs)))

private lemma norm_olverStep_le {R M : ℝ} (hR : 0 < R) (μ : ℂ) {f : ℂ → ℂ}
    (hf_bd : ∀ u ∈ olverDomain R, ‖f u‖ ≤ M) {w : ℂ} (hw : w ∈ olverDomain R) :
    ‖olverStep μ f w‖ ≤ 16 * ‖μ‖ * M / ‖w‖ := by
  have hw_pos : 0 < ‖w‖ := (div_pos hR (by norm_num)).trans (norm_gt_quarter_of_mem_olverDomain hw)
  rw [olverStep, norm_mul, norm_div, norm_mul, Complex.norm_ofNat, norm_I, mul_one]
  have hint : IntegrableOn (fun s : ℝ ↦ 32 * M * ((‖w‖ + s) ^ 2)⁻¹) (Ioi 0) :=
    (integrableOn_inv_add_sq_Ioi hw_pos).const_mul (32 * M)
  have hle : ‖∫ s in Ioi (0 : ℝ), olverKernel s * f (w + (s : ℂ)) / (w + (s : ℂ)) ^ 2‖ ≤
      ∫ s in Ioi (0 : ℝ), 32 * M * ((‖w‖ + s) ^ 2)⁻¹ := by
    refine norm_integral_le_of_norm_le hint ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact norm_olverKernel_mul_div_sq_le hR hw (le_of_lt hs)
      (hf_bd _ (add_ofReal_mem_olverDomain hw (le_of_lt hs)))
  calc ‖μ‖ / 2 * ‖∫ s in Ioi (0 : ℝ), olverKernel s * f (w + (s : ℂ)) / (w + (s : ℂ)) ^ 2‖
      ≤ ‖μ‖ / 2 * ∫ s in Ioi (0 : ℝ), 32 * M * ((‖w‖ + s) ^ 2)⁻¹ := by gcongr
    _ = ‖μ‖ / 2 * (32 * M * ‖w‖⁻¹) := by
        rw [integral_const_mul, integral_inv_add_sq_Ioi hw_pos]
    _ = 16 * ‖μ‖ * M / ‖w‖ := by ring

private lemma differentiableOn_olverStep {R M : ℝ} (hR : 0 < R) (μ : ℂ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (olverDomain R))
    (hf_bd : ∀ u ∈ olverDomain R, ‖f u‖ ≤ M) :
    DifferentiableOn ℂ (olverStep μ f) (olverDomain R) := by
  intro z₀ hz₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_olverDomain R) z₀ hz₀
  set r : ℝ := ε / 3
  have hr : 0 < r := by positivity
  have hM0 : 0 ≤ M := (norm_nonneg (f z₀)).trans (hf_bd z₀ hz₀)
  have hball_shift : ∀ w ∈ ball z₀ r, ∀ s : ℝ, 0 ≤ s →
      closedBall (w + (s : ℂ)) r ⊆ olverDomain R := by
    intro w hw s hs ζ hζ
    have hζ_sub : ζ - (s : ℂ) ∈ ball z₀ ε := by
      rw [mem_ball, dist_eq_norm] at hw ⊢
      rw [mem_closedBall, dist_eq_norm] at hζ
      calc ‖ζ - (s : ℂ) - z₀‖
          = ‖(ζ - (w + (s : ℂ))) + (w - z₀)‖ := by ring_nf
        _ ≤ ‖ζ - (w + (s : ℂ))‖ + ‖w - z₀‖ := norm_add_le _ _
        _ < r + r := add_lt_add_of_le_of_lt hζ hw
        _ < ε := by dsimp [r]; linarith
    simpa using add_ofReal_mem_olverDomain (hball hζ_sub) hs
  have hderiv_bd : ∀ w ∈ ball z₀ r, ∀ s : ℝ, 0 ≤ s → ‖deriv f (w + (s : ℂ))‖ ≤ M / r := by
    intro w hw s hs
    have hsub := hball_shift w hw s hs
    have hd : DiffContOnCl ℂ f (ball (w + (s : ℂ)) r) :=
      (hf.mono (by rw [closure_ball (w + (s : ℂ)) hr.ne']; exact hsub)).diffContOnCl
    exact norm_deriv_le_of_forall_mem_sphere_norm_le hr hd fun ζ hζ ↦
      hf_bd ζ (hsub (sphere_subset_closedBall hζ))
  let F : ℂ → ℝ → ℂ := fun w s ↦ olverKernel s * f (w + (s : ℂ)) / (w + (s : ℂ)) ^ 2
  let F' : ℂ → ℝ → ℂ := fun w s ↦
    olverKernel s * (deriv f (w + (s : ℂ)) / (w + (s : ℂ)) ^ 2 -
      2 * f (w + (s : ℂ)) / (w + (s : ℂ)) ^ 3)
  let K : ℝ := 32 * (M / r + 32 * M / R)
  let bound : ℝ → ℝ := fun s ↦ K * ((R / 4 + s) ^ 2)⁻¹
  have hF_meas : ∀ᶠ w in 𝓝 z₀, AEStronglyMeasurable (F w) (volume.restrict (Ioi 0)) := by
    filter_upwards [ball_mem_nhds z₀ hr] with w hw
    have hw_dom : w ∈ olverDomain R := hball (ball_subset_ball (by dsimp [r]; linarith) hw)
    exact (integrableOn_olverStep_integrand hR hf.continuousOn hf_bd hw_dom).aestronglyMeasurable
  have hF_int : Integrable (F z₀) (volume.restrict (Ioi 0)) :=
    integrableOn_olverStep_integrand hR hf.continuousOn hf_bd hz₀
  have h_diff : ∀ᵐ s ∂(volume.restrict (Ioi 0)), ∀ w ∈ ball z₀ r,
      HasDerivAt (F · s) (F' w s) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs w hw
    have hs0 : 0 ≤ s := le_of_lt hs
    have hw_dom : w + (s : ℂ) ∈ olverDomain R :=
      hball_shift w hw s hs0 (mem_closedBall_self hr.le)
    have hne : w + (s : ℂ) ≠ 0 := norm_pos_iff.mp
      ((div_pos hR (by norm_num)).trans (norm_gt_quarter_of_mem_olverDomain hw_dom))
    have hdf : HasDerivAt (fun u : ℂ ↦ f (u + (s : ℂ))) (deriv f (w + (s : ℂ))) w := by
      have h1 : DifferentiableAt ℂ f (w + (s : ℂ)) :=
        hf.differentiableAt ((isOpen_olverDomain R).mem_nhds hw_dom)
      simpa only [Function.comp_def, mul_one] using
        h1.hasDerivAt.comp w ((hasDerivAt_id' w).add_const (s : ℂ))
    have hsq : HasDerivAt (fun u : ℂ ↦ (u + (s : ℂ)) ^ 2) (2 * (w + (s : ℂ))) w :=
      (((hasDerivAt_id' w).add_const (s : ℂ)).pow 2).congr_deriv (by ring)
    refine ((hdf.const_mul (olverKernel s)).div hsq (pow_ne_zero 2 hne)).congr_deriv ?_
    dsimp only [F']; field_simp [hne]
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ioi 0)) := by
    have hcont : ContinuousOn (F' z₀) (Ioi 0) := by
      have hadd : MapsTo (fun s : ℝ ↦ z₀ + (s : ℂ)) (Ioi 0) (olverDomain R) :=
        fun s hs ↦ add_ofReal_mem_olverDomain hz₀ (le_of_lt hs)
      have hdf_cont : ContinuousOn (deriv f) (olverDomain R) :=
        (hf.analyticOnNhd (isOpen_olverDomain R)).deriv.continuousOn
      have hne : ∀ s ∈ Ioi (0 : ℝ), z₀ + (s : ℂ) ≠ 0 := fun s hs ↦
        norm_pos_iff.mp ((div_pos hR (by norm_num)).trans
          (norm_gt_quarter_of_mem_olverDomain (hadd hs)))
      refine continuous_olverKernel.continuousOn.mul (ContinuousOn.sub ?_ ?_)
      · exact (hdf_cont.comp (continuous_const.add continuous_ofReal).continuousOn hadd).div
          (((continuous_const.add continuous_ofReal).pow 2).continuousOn)
          (fun s hs ↦ pow_ne_zero 2 (hne s hs))
      · exact (continuousOn_const.mul
          (hf.continuousOn.comp (continuous_const.add continuous_ofReal).continuousOn hadd)).div
          (((continuous_const.add continuous_ofReal).pow 3).continuousOn)
          (fun s hs ↦ pow_ne_zero 3 (hne s hs))
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have h_bound : ∀ᵐ s ∂(volume.restrict (Ioi 0)), ∀ w ∈ ball z₀ r, ‖F' w s‖ ≤ bound s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs w hw
    have hs0 : 0 ≤ s := le_of_lt hs
    have hw_dom : w ∈ olverDomain R :=
      hball (ball_subset_ball (by dsimp [r]; linarith) hw)
    have hws_dom : w + (s : ℂ) ∈ olverDomain R := add_ofReal_mem_olverDomain hw_dom hs0
    have hnorm_w : R / 4 < ‖w‖ := norm_gt_quarter_of_mem_olverDomain hw_dom
    have hnorm_ws : (R / 4 + s) / 4 < ‖w + (s : ℂ)‖ := by
      linarith [norm_add_ofReal_ge_quarter hw_dom hs0]
    have hnorm_ws_gt : R / 16 < ‖w + (s : ℂ)‖ := by linarith [hs0, hR, hnorm_ws]
    have hpos_ws : 0 < ‖w + (s : ℂ)‖ := (div_pos hR (by norm_num)).trans hnorm_ws_gt
    have hpos_R4 : 0 < (R / 4 + s) / 4 := by positivity
    have hinv_ws : ‖w + (s : ℂ)‖⁻¹ ≤ 16 / R := by
      rw [inv_le_comm₀ hpos_ws (by positivity),
        show (16 / R : ℝ)⁻¹ = R / 16 by field_simp [hR.ne']]
      exact hnorm_ws_gt.le
    dsimp only [F', bound, K]
    rw [norm_mul]
    have hsub_le : ‖deriv f (w + (s : ℂ)) / (w + (s : ℂ)) ^ 2 -
        2 * f (w + (s : ℂ)) / (w + (s : ℂ)) ^ 3‖ ≤
        (M / r + 32 * M / R) / ‖w + (s : ℂ)‖ ^ 2 := by
      calc ‖deriv f (w + (s : ℂ)) / (w + (s : ℂ)) ^ 2 -
              2 * f (w + (s : ℂ)) / (w + (s : ℂ)) ^ 3‖
          ≤ ‖deriv f (w + (s : ℂ)) / (w + (s : ℂ)) ^ 2‖ +
              ‖2 * f (w + (s : ℂ)) / (w + (s : ℂ)) ^ 3‖ := norm_sub_le _ _
        _ = (‖deriv f (w + (s : ℂ))‖ + 2 * ‖f (w + (s : ℂ))‖ * ‖w + (s : ℂ)‖⁻¹) /
              ‖w + (s : ℂ)‖ ^ 2 := by
            rw [norm_div, norm_div, norm_mul, Complex.norm_ofNat, norm_pow, norm_pow]
            field_simp [hpos_ws.ne']
        _ ≤ (M / r + 2 * M * (16 / R)) / ‖w + (s : ℂ)‖ ^ 2 := by
            gcongr
            · exact hderiv_bd w hw s hs0
            · exact hf_bd _ hws_dom
        _ = (M / r + 32 * M / R) / ‖w + (s : ℂ)‖ ^ 2 := by ring
    calc ‖olverKernel s‖ * ‖deriv f (w + (s : ℂ)) / (w + (s : ℂ)) ^ 2 -
            2 * f (w + (s : ℂ)) / (w + (s : ℂ)) ^ 3‖
        ≤ 2 * ((M / r + 32 * M / R) / ‖w + (s : ℂ)‖ ^ 2) :=
          mul_le_mul (norm_olverKernel_le s) hsub_le (norm_nonneg _) zero_le_two
      _ = 2 * (M / r + 32 * M / R) / ‖w + (s : ℂ)‖ ^ 2 := by ring
      _ ≤ 2 * (M / r + 32 * M / R) / ((R / 4 + s) / 4) ^ 2 := by
          have hsq_le := pow_le_pow_left₀ hpos_R4.le hnorm_ws.le 2; gcongr
      _ = 32 * (M / r + 32 * M / R) * ((R / 4 + s) ^ 2)⁻¹ :=
          mul_div_div_four_sq (M / r + 32 * M / R) (R / 4 + s)
  have hbound_int : Integrable bound (volume.restrict (Ioi 0)) :=
    (integrableOn_inv_add_sq_Ioi (div_pos hR (by norm_num))).const_mul K
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds z₀ hr) hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  exact (hd_int.const_mul (μ / (2 * I))).differentiableAt.differentiableWithinAt

private lemma differentiableOn_olverStep_order {R M₀ Cg : ℝ} (hR : 0 < R)
    {g : ℂ → ℂ → ℂ}
    (hg_order : ∀ u ∈ olverDomain R, DifferentiableOn ℂ (fun ν ↦ g ν u) (ball 0 M₀))
    (hg_cont : ∀ ν ∈ ball (0 : ℂ) M₀, ContinuousOn (g ν) (olverDomain R))
    (hg_bd : ∀ ν ∈ ball (0 : ℂ) M₀, ∀ u ∈ olverDomain R, ‖g ν u‖ ≤ Cg)
    {w : ℂ} (hw : w ∈ olverDomain R) :
    DifferentiableOn ℂ (fun ν ↦ olverStep (ν ^ 2 - 1 / 4) (g ν) w) (ball 0 M₀) := by
  classical
  intro ν₀ hν₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_ball ν₀ hν₀
  set r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have hw_pos : 0 < ‖w‖ := (div_pos hR (by norm_num)).trans (norm_gt_quarter_of_mem_olverDomain hw)
  have hCg0 : 0 ≤ Cg := (norm_nonneg (g ν₀ w)).trans (hg_bd ν₀ hν₀ w hw)
  have hderiv_bd : ∀ ν ∈ ball ν₀ (r / 2), ∀ s : ℝ, 0 ≤ s →
      ‖deriv (fun κ ↦ g κ (w + (s : ℂ))) ν‖ ≤ Cg / (r / 2) := by
    intro ν hν s hs
    have hsub : closedBall ν (r / 2) ⊆ ball 0 M₀ := fun ζ hζ ↦ hball <| by
      rw [mem_ball] at hν ⊢; rw [mem_closedBall] at hζ
      exact (dist_triangle _ _ _).trans_lt
        ((add_lt_add_of_le_of_lt hζ hν).trans (by dsimp [r]; linarith))
    have hd : DiffContOnCl ℂ (fun κ ↦ g κ (w + (s : ℂ))) (ball ν (r / 2)) :=
      ((hg_order _ (add_ofReal_mem_olverDomain hw hs)).mono
        (by rw [closure_ball ν (half_pos hr).ne']; exact hsub)).diffContOnCl
    exact norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr) hd fun ζ hζ ↦
      hg_bd ζ (hsub (sphere_subset_closedBall hζ)) _ (add_ofReal_mem_olverDomain hw hs)
  let F : ℂ → ℝ → ℂ := fun ν s ↦ olverKernel s * g ν (w + (s : ℂ)) / (w + (s : ℂ)) ^ 2
  let F' : ℂ → ℝ → ℂ := fun ν s ↦
    olverKernel s * deriv (fun κ ↦ g κ (w + (s : ℂ))) ν / (w + (s : ℂ)) ^ 2
  let K : ℝ := 32 * (Cg / (r / 2))
  let bound : ℝ → ℝ := fun s ↦ K * ((‖w‖ + s) ^ 2)⁻¹
  have hF_meas : ∀ᶠ ν in 𝓝 ν₀, AEStronglyMeasurable (F ν) (volume.restrict (Ioi 0)) := by
    filter_upwards [ball_mem_nhds ν₀ (half_pos hr)] with ν hν
    have hνM : ν ∈ ball (0 : ℂ) M₀ :=
      hball (ball_subset_ball (by dsimp [r]; linarith) hν)
    exact (integrableOn_olverStep_integrand hR (hg_cont ν hνM)
      (hg_bd ν hνM) hw).aestronglyMeasurable
  have hF_int : Integrable (F ν₀) (volume.restrict (Ioi 0)) :=
    integrableOn_olverStep_integrand hR (hg_cont ν₀ hν₀) (hg_bd ν₀ hν₀) hw
  have h_diff : ∀ᵐ s ∂(volume.restrict (Ioi 0)), ∀ ν ∈ ball ν₀ (r / 2),
      HasDerivAt (F · s) (F' ν s) ν := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs ν hν
    have hs0 : 0 ≤ s := le_of_lt hs
    have hνM : ν ∈ ball (0 : ℂ) M₀ :=
      hball (ball_subset_ball (by dsimp [r]; linarith) hν)
    have hd : DifferentiableAt ℂ (fun κ ↦ g κ (w + (s : ℂ))) ν :=
      (hg_order _ (add_ofReal_mem_olverDomain hw hs0)).differentiableAt (isOpen_ball.mem_nhds hνM)
    exact ((hd.hasDerivAt.const_mul (olverKernel s)).div_const ((w + (s : ℂ)) ^ 2))
  have hF'_meas : AEStronglyMeasurable (F' ν₀) (volume.restrict (Ioi 0)) := by
    let δseq : ℕ → ℂ := fun n ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ * (r / 4) : ℝ) : ℂ)
    have hδ_lim : Tendsto δseq atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * (r / 4)) atTop (𝓝 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (r / 4)
      exact ((continuous_ofReal.tendsto 0).comp ht).congr fun _ ↦ rfl
    have hlim : ∀ᶠ n : ℕ in atTop, ν₀ + δseq n ∈ ball ν₀ (r / 2) := by
      have hc : Tendsto (fun n : ℕ ↦ ν₀ + δseq n) atTop (𝓝 ν₀) := by
        simpa using tendsto_const_nhds.add hδ_lim
      exact hc (ball_mem_nhds ν₀ (half_pos hr))
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun n : ℕ ↦ fun s : ℝ ↦
        if ν₀ + δseq n ∈ ball ν₀ (r / 2) then
          (δseq n)⁻¹ * (F (ν₀ + δseq n) s - F ν₀ s)
        else 0) (fun n ↦ ?_) ?_
    · by_cases hn : ν₀ + δseq n ∈ ball ν₀ (r / 2)
      · simp only [hn, ↓reduceIte]
        have hνn : ν₀ + δseq n ∈ ball (0 : ℂ) M₀ :=
          hball (ball_subset_ball (by dsimp [r]; linarith) hn)
        have h1 := (integrableOn_olverStep_integrand hR (hg_cont _ hνn)
          (hg_bd _ hνn) hw).aestronglyMeasurable
        exact (h1.sub hF_int.aestronglyMeasurable).const_mul _
      · simp only [hn, ↓reduceIte]; exact aestronglyMeasurable_const
    · filter_upwards [h_diff] with s hs_diff
      have hd0 : HasDerivAt (F · s) (F' ν₀ s) ν₀ := hs_diff ν₀ (mem_ball_self (half_pos hr))
      have ht0 : Tendsto δseq atTop (𝓝[≠] (0 : ℂ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hδ_lim, Eventually.of_forall fun n ↦ ?_⟩
        rw [mem_compl_singleton_iff]
        exact ofReal_ne_zero.mpr (mul_ne_zero
          (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))) (by positivity))
      exact (hd0.tendsto_slope_zero.comp ht0).congr'
        (hlim.mono fun n hn ↦ by simp [Function.comp_apply, smul_eq_mul, hn])
  have h_bound : ∀ᵐ s ∂(volume.restrict (Ioi 0)), ∀ ν ∈ ball ν₀ (r / 2), ‖F' ν s‖ ≤ bound s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs ν hν
    exact norm_olverKernel_mul_div_sq_le hR hw (le_of_lt hs) (hderiv_bd ν hν s (le_of_lt hs))
  have hbound_int : Integrable bound (volume.restrict (Ioi 0)) :=
    (integrableOn_inv_add_sq_Ioi hw_pos).const_mul K
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds ν₀ (half_pos hr)) hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  have hcoef : DifferentiableAt ℂ (fun ν : ℂ ↦ (ν ^ 2 - 1 / 4) / (2 * I)) ν₀ := by fun_prop
  exact (hcoef.mul hd_int.differentiableAt).differentiableWithinAt

/-! ### Neumann series `olverAmp`, Volterra fixed-point identity, and real-line ODE -/

private def olverTerm (ν : ℂ) : ℕ → ℂ → ℂ
  | 0 => fun _ ↦ 1
  | k + 1 => olverStep (ν ^ 2 - 1 / 4) (olverTerm ν k)

private def olverAmp (ν z : ℂ) : ℂ :=
  ∑' k : ℕ, olverTerm ν k z

private lemma norm_sq_sub_quarter_le {M₀ : ℝ} {ν : ℂ} (hν : ν ∈ ball (0 : ℂ) M₀) :
    ‖ν ^ 2 - 1 / 4‖ ≤ M₀ ^ 2 + 1 / 4 := by
  rw [mem_ball_zero_iff] at hν
  calc ‖ν ^ 2 - 1 / 4‖ ≤ ‖ν ^ 2‖ + ‖(1 / 4 : ℂ)‖ := norm_sub_le _ _
    _ = ‖ν‖ ^ 2 + 1 / 4 := by rw [norm_pow]; norm_num
    _ ≤ M₀ ^ 2 + 1 / 4 := by gcongr

private lemma norm_olverTerm_succ_le_and_diff {B R : ℝ} (hB : 0 ≤ B) (hRB : 128 * B + 4 ≤ R)
    {ν : ℂ} (hν : ‖ν ^ 2 - 1 / 4‖ ≤ B) :
    ∀ k : ℕ, DifferentiableOn ℂ (olverTerm ν k) (olverDomain R) ∧
      (∀ w ∈ olverDomain R, ‖olverTerm ν k w‖ ≤ (1 / 2 : ℝ) ^ k) ∧
      (∀ w ∈ olverDomain R, ‖olverTerm ν (k + 1) w‖ ≤ (1 / 2 : ℝ) ^ k * (16 * B) / ‖w‖) := by
  have hR : 0 < R := by linarith
  intro k
  induction k with
  | zero =>
    have hd0 : DifferentiableOn ℂ (olverTerm ν 0) (olverDomain R) := differentiableOn_const 1
    have hbd0 : ∀ w ∈ olverDomain R, ‖olverTerm ν 0 w‖ ≤ (1 / 2 : ℝ) ^ 0 := by
      intro w _; simp [olverTerm]
    refine ⟨hd0, hbd0, fun w hw ↦ ?_⟩
    have hw_pos : 0 < ‖w‖ :=
      (div_pos hR (by norm_num)).trans (norm_gt_quarter_of_mem_olverDomain hw)
    calc ‖olverTerm ν 1 w‖
        ≤ 16 * ‖ν ^ 2 - 1 / 4‖ * (1 / 2 : ℝ) ^ 0 / ‖w‖ := norm_olverStep_le hR _ hbd0 hw
      _ ≤ 16 * B * 1 / ‖w‖ := by rw [pow_zero]; gcongr
      _ = (1 / 2 : ℝ) ^ 0 * (16 * B) / ‖w‖ := by ring
  | succ k ih =>
    obtain ⟨hdk, hbdk, hbd_succ⟩ := ih
    have hd_succ : DifferentiableOn ℂ (olverTerm ν (k + 1)) (olverDomain R) :=
      differentiableOn_olverStep hR _ hdk hbdk
    have hbd_succ_pow :
        ∀ w ∈ olverDomain R, ‖olverTerm ν (k + 1) w‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      intro w hw
      have hwR : R / 4 < ‖w‖ := norm_gt_quarter_of_mem_olverDomain hw
      have hw_pos : 0 < ‖w‖ := by linarith
      calc ‖olverTerm ν (k + 1) w‖
          ≤ (1 / 2 : ℝ) ^ k * (16 * B) / ‖w‖ := hbd_succ w hw
        _ ≤ (1 / 2 : ℝ) ^ k * (1 / 2) := by
            rw [div_le_iff₀ hw_pos]
            have hp : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
            nlinarith
        _ = (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]
    refine ⟨hd_succ, hbd_succ_pow, fun w hw ↦ ?_⟩
    have hw_pos : 0 < ‖w‖ :=
      (div_pos hR (by norm_num)).trans (norm_gt_quarter_of_mem_olverDomain hw)
    calc ‖olverTerm ν (k + 2) w‖
        ≤ 16 * ‖ν ^ 2 - 1 / 4‖ * (1 / 2 : ℝ) ^ (k + 1) / ‖w‖ :=
          norm_olverStep_le hR _ hbd_succ_pow hw
      _ ≤ 16 * B * (1 / 2 : ℝ) ^ (k + 1) / ‖w‖ := by gcongr
      _ = (1 / 2 : ℝ) ^ (k + 1) * (16 * B) / ‖w‖ := by ring

private lemma differentiableOn_olverTerm_order {M₀ R : ℝ}
    (hRB : 128 * (M₀ ^ 2 + 1 / 4) + 4 ≤ R) (k : ℕ) :
    ∀ u ∈ olverDomain R, DifferentiableOn ℂ (fun ν ↦ olverTerm ν k u) (ball 0 M₀) := by
  have hR : 0 < R := by linarith [sq_nonneg M₀]
  induction k with
  | zero => intro _ _; exact differentiableOn_const 1
  | succ k ih =>
    intro u hu
    exact differentiableOn_olverStep_order (Cg := (1 / 2 : ℝ) ^ k) hR ih
      (fun _ hν ↦ (norm_olverTerm_succ_le_and_diff (by positivity) hRB
        (norm_sq_sub_quarter_le hν) k).1.continuousOn)
      (fun _ hν w hw ↦ (norm_olverTerm_succ_le_and_diff (by positivity) hRB
        (norm_sq_sub_quarter_le hν) k).2.1 w hw) hu

private lemma differentiableOn_olverAmp {B R : ℝ} (hB : 0 ≤ B) (hRB : 128 * B + 4 ≤ R)
    {ν : ℂ} (hν : ‖ν ^ 2 - 1 / 4‖ ≤ B) :
    DifferentiableOn ℂ (olverAmp ν) (olverDomain R) :=
  differentiableOn_tsum_of_summable_norm summable_geometric_two
    (fun k ↦ (norm_olverTerm_succ_le_and_diff hB hRB hν k).1) (isOpen_olverDomain R)
    (fun k w hw ↦ (norm_olverTerm_succ_le_and_diff hB hRB hν k).2.1 w hw)

private lemma differentiableOn_olverAmp_order {M₀ R : ℝ}
    (hRB : 128 * (M₀ ^ 2 + 1 / 4) + 4 ≤ R) {w : ℂ} (hw : w ∈ olverDomain R) :
    DifferentiableOn ℂ (fun ν ↦ olverAmp ν w) (ball 0 M₀) :=
  differentiableOn_tsum_of_summable_norm summable_geometric_two
    (fun k ↦ differentiableOn_olverTerm_order hRB k w hw) isOpen_ball fun k _ hν ↦
    (norm_olverTerm_succ_le_and_diff (by positivity) hRB (norm_sq_sub_quarter_le hν) k).2.1 w hw

private lemma norm_olverAmp_le_two {B R : ℝ} (hB : 0 ≤ B) (hRB : 128 * B + 4 ≤ R)
    {ν : ℂ} (hν : ‖ν ^ 2 - 1 / 4‖ ≤ B) {w : ℂ} (hw : w ∈ olverDomain R) :
    ‖olverAmp ν w‖ ≤ 2 := by
  have hbd : ∀ k : ℕ, ‖olverTerm ν k w‖ ≤ (1 / 2 : ℝ) ^ k :=
    fun k ↦ (norm_olverTerm_succ_le_and_diff hB hRB hν k).2.1 w hw
  have hsn : Summable (fun k : ℕ ↦ ‖olverTerm ν k w‖) :=
    summable_geometric_two.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd
  exact (norm_tsum_le_tsum_norm hsn).trans
    ((Summable.tsum_le_tsum hbd hsn summable_geometric_two).trans tsum_geometric_two.le)

private lemma norm_olverAmp_sub_one_le {B R : ℝ} (hB : 0 ≤ B) (hRB : 128 * B + 4 ≤ R)
    {ν : ℂ} (hν : ‖ν ^ 2 - 1 / 4‖ ≤ B) {w : ℂ} (hw : w ∈ olverDomain R) :
    ‖olverAmp ν w - 1‖ ≤ 32 * B / ‖w‖ := by
  have hsum : Summable (fun k : ℕ ↦ olverTerm ν k w) :=
    Summable.of_norm (summable_geometric_two.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun k ↦ (norm_olverTerm_succ_le_and_diff hB hRB hν k).2.1 w hw)
  have hsub : olverAmp ν w - 1 = ∑' k : ℕ, olverTerm ν (k + 1) w := by
    rw [olverAmp, ← hsum.sum_add_tsum_nat_add 1]; simp [olverTerm]
  rw [hsub]
  have hbd : ∀ k : ℕ, ‖olverTerm ν (k + 1) w‖ ≤ (16 * B / ‖w‖) * (1 / 2 : ℝ) ^ k := fun k ↦
    ((norm_olverTerm_succ_le_and_diff hB hRB hν k).2.2 w hw).trans_eq (by ring)
  have hmaj : Summable (fun k : ℕ ↦ (16 * B / ‖w‖) * (1 / 2 : ℝ) ^ k) :=
    summable_geometric_two.mul_left _
  calc ‖∑' k : ℕ, olverTerm ν (k + 1) w‖
      ≤ ∑' k : ℕ, ‖olverTerm ν (k + 1) w‖ :=
        norm_tsum_le_tsum_norm (hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd)
    _ ≤ ∑' k : ℕ, (16 * B / ‖w‖) * (1 / 2 : ℝ) ^ k :=
        Summable.tsum_le_tsum hbd (hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd) hmaj
    _ = 32 * B / ‖w‖ := by rw [tsum_mul_left, tsum_geometric_two]; ring

private lemma olverAmp_eq_one_add_olverStep {B R : ℝ} (hB : 0 ≤ B) (hRB : 128 * B + 4 ≤ R)
    {ν : ℂ} (hν : ‖ν ^ 2 - 1 / 4‖ ≤ B) {w : ℂ} (hw : w ∈ olverDomain R) :
    olverAmp ν w = 1 + olverStep (ν ^ 2 - 1 / 4) (olverAmp ν) w := by
  have hR : 0 < R := by linarith
  have hw_pos : 0 < ‖w‖ := (div_pos hR (by norm_num)).trans (norm_gt_quarter_of_mem_olverDomain hw)
  have hsum_w : Summable (fun k : ℕ ↦ olverTerm ν k w) :=
    Summable.of_norm (summable_geometric_two.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun k ↦ (norm_olverTerm_succ_le_and_diff hB hRB hν k).2.1 w hw)
  let G : ℕ → ℝ → ℂ := fun k s ↦
    olverKernel s * olverTerm ν k (w + (s : ℂ)) / (w + (s : ℂ)) ^ 2
  have hG_int : ∀ k : ℕ, Integrable (G k) (volume.restrict (Ioi 0)) := fun k ↦
    integrableOn_olverStep_integrand hR
      (norm_olverTerm_succ_le_and_diff hB hRB hν k).1.continuousOn
      (norm_olverTerm_succ_le_and_diff hB hRB hν k).2.1 hw
  have hG_norm_le : ∀ k : ℕ, ∫ s in Ioi (0 : ℝ), ‖G k s‖ ≤
      (32 * ‖w‖⁻¹) * (1 / 2 : ℝ) ^ k := fun k ↦ by
    have hint : IntegrableOn (fun s : ℝ ↦ 32 * (1 / 2 : ℝ) ^ k * ((‖w‖ + s) ^ 2)⁻¹) (Ioi 0) :=
      (integrableOn_inv_add_sq_Ioi hw_pos).const_mul _
    calc ∫ s in Ioi (0 : ℝ), ‖G k s‖
        ≤ ∫ s in Ioi (0 : ℝ), 32 * (1 / 2 : ℝ) ^ k * ((‖w‖ + s) ^ 2)⁻¹ :=
          setIntegral_mono_on (hG_int k).norm hint measurableSet_Ioi fun s hs ↦
            norm_olverKernel_mul_div_sq_le hR hw (le_of_lt hs)
              ((norm_olverTerm_succ_le_and_diff hB hRB hν k).2.1 _
                (add_ofReal_mem_olverDomain hw (le_of_lt hs)))
      _ = (32 * ‖w‖⁻¹) * (1 / 2 : ℝ) ^ k := by
          rw [integral_const_mul, integral_inv_add_sq_Ioi hw_pos]; ring
  have hG_sum : Summable (fun k : ℕ ↦ ∫ s in Ioi (0 : ℝ), ‖G k s‖) :=
    (summable_geometric_two.mul_left (32 * ‖w‖⁻¹)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hG_norm_le
  have hswap := integral_tsum_of_summable_integral_norm hG_int hG_sum
  have hpt : ∀ s : ℝ, olverKernel s * olverAmp ν (w + (s : ℂ)) / (w + (s : ℂ)) ^ 2 =
      ∑' k : ℕ, G k s := fun s ↦ by
    dsimp only [olverAmp, G]; simp_rw [div_eq_mul_inv, mul_assoc]
    rw [← tsum_mul_right, ← tsum_mul_left]
  calc olverAmp ν w
      = olverTerm ν 0 w + ∑' k : ℕ, olverTerm ν (k + 1) w := by
          rw [olverAmp, ← hsum_w.sum_add_tsum_nat_add 1]; simp
    _ = 1 + ((ν ^ 2 - 1 / 4) / (2 * I)) * ∑' k : ℕ, ∫ s in Ioi (0 : ℝ), G k s := by
          change 1 + ∑' k : ℕ, ((ν ^ 2 - 1 / 4) / (2 * I)) * ∫ s in Ioi (0 : ℝ), G k s = _
          rw [tsum_mul_left]
    _ = 1 + olverStep (ν ^ 2 - 1 / 4) (olverAmp ν) w := by
          rw [hswap, olverStep]; congr 2
          exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ (hpt s).symm

private lemma setIntegral_add_left_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℝ) (f : ℝ → E) :
    ∫ s in Ioi (0 : ℝ), f (x + s) = ∫ t in Ioi x, f t := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self ((Ioi x).indicator f) x]
  congr 1; ext s
  by_cases hs : 0 < s
  · have hxs : x < x + s := by linarith
    simp [Set.indicator, hs, hxs]
  · have hxs : ¬ (x < x + s) := by linarith
    simp [Set.indicator, hs, hxs]

private lemma integrableOn_inv_sq_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Ioi a) := by
  refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha).congr_fun
    (fun t ht ↦ ?_) measurableSet_Ioi
  have ht0 : 0 ≤ t := le_of_lt (ha.trans ht)
  dsimp only; rw [show (-2 : ℝ) = -(2 : ℝ) by ring, Real.rpow_neg ht0, Real.rpow_two]

private lemma integral_inv_sq_Ioi {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi x, (t ^ 2)⁻¹ = x⁻¹ := by
  rw [← setIntegral_add_left_Ioi x (fun t : ℝ ↦ (t ^ 2)⁻¹), integral_inv_add_sq_Ioi hx]

private def olverAmpRealDeriv1 (ν : ℂ) (x : ℝ) : ℂ :=
  -(ν ^ 2 - 1 / 4) * exp (2 * I * (x : ℂ)) *
    ∫ t in Ioi x, exp (-2 * I * (t : ℂ)) * olverAmp ν (t : ℂ) / (t : ℂ) ^ 2

private lemma hasDerivAt_olverAmp_real_and_deriv1 {B R : ℝ} (hB : 0 ≤ B)
    (hRB : 128 * B + 4 ≤ R) {ν : ℂ} (hν : ‖ν ^ 2 - 1 / 4‖ ≤ B) {x : ℝ} (hx : R / 2 < x) :
    HasDerivAt (fun y : ℝ ↦ olverAmp ν (y : ℂ)) (olverAmpRealDeriv1 ν x) x ∧
      HasDerivAt (olverAmpRealDeriv1 ν)
        (2 * I * olverAmpRealDeriv1 ν x +
          (ν ^ 2 - 1 / 4) * olverAmp ν (x : ℂ) / (x : ℂ) ^ 2) x ∧
      ‖olverAmpRealDeriv1 ν x‖ ≤ 2 * B / x := by
  have hR : 0 < R := by linarith
  have hR4 : 0 < R / 3 := by positivity
  have hx_pos : 0 < x := (half_pos hR).trans hx
  let g1 : ℝ → ℂ := fun t ↦ olverAmp ν (t : ℂ) / (t : ℂ) ^ 2
  let g2 : ℝ → ℂ := fun t ↦ exp (-2 * I * (t : ℂ)) * olverAmp ν (t : ℂ) / (t : ℂ) ^ 2
  have hdom3 : ∀ t ∈ Ioi (R / 3), (t : ℂ) ∈ olverDomain R := fun t ht ↦
    ⟨by simp only [ofReal_re]; linarith [mem_Ioi.mp ht],
      Or.inl (by simp only [ofReal_re]; linarith [mem_Ioi.mp ht])⟩
  have hg1_cont : ContinuousOn g1 (Ioi (R / 3)) :=
    ((differentiableOn_olverAmp hB hRB hν).continuousOn.comp
      continuous_ofReal.continuousOn hdom3).div (continuous_ofReal.pow 2).continuousOn
      fun t ht ↦ pow_ne_zero 2 (ofReal_ne_zero.mpr (hR4.trans ht).ne')
  have hg2_cont : ContinuousOn g2 (Ioi (R / 3)) := by
    have hexp : Continuous (fun t : ℝ ↦ exp (-2 * I * (t : ℂ))) := by fun_prop
    exact (hexp.continuousOn.mul hg1_cont).congr fun _ _ ↦ by dsimp [g1, g2]; ring
  have hg1_int : IntegrableOn g1 (Ioi (R / 3)) := by
    refine ((integrableOn_inv_sq_Ioi hR4).const_mul 2).mono'
      (hg1_cont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := hR4.trans ht
    dsimp only [g1]
    rw [norm_div, norm_pow, norm_real, Real.norm_of_nonneg ht_pos.le, div_eq_mul_inv]
    gcongr; exact norm_olverAmp_le_two hB hRB hν (hdom3 t ht)
  have hg2_int : IntegrableOn g2 (Ioi (R / 3)) := by
    refine ((integrableOn_inv_sq_Ioi hR4).const_mul 2).mono'
      (hg2_cont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := hR4.trans ht
    dsimp only [g2]
    rw [norm_div, norm_mul, Complex.norm_exp, show (-2 * I * (t : ℂ)).re = 0 by simp,
      Real.exp_zero, one_mul, norm_pow, norm_real, Real.norm_of_nonneg ht_pos.le, div_eq_mul_inv]
    gcongr; exact norm_olverAmp_le_two hB hRB hν (hdom3 t ht)
  have hx3 : R / 3 < x := by linarith
  have heq_on : ∀ y : ℝ, R / 3 < y → olverAmp ν (y : ℂ) =
      1 + ((ν ^ 2 - 1 / 4) / (2 * I)) *
        ((∫ t in Ioi y, g1 t) - exp (2 * I * (y : ℂ)) * ∫ t in Ioi y, g2 t) := by
    intro y hy
    rw [olverAmp_eq_one_add_olverStep hB hRB hν (hdom3 y hy), olverStep]
    congr 2
    rw [show ∫ s in Ioi (0 : ℝ),
          olverKernel s * olverAmp ν ((y : ℂ) + (s : ℂ)) / ((y : ℂ) + (s : ℂ)) ^ 2 =
        ∫ t in Ioi y, olverKernel (t - y) * g1 t from by
      rw [← setIntegral_add_left_Ioi y (fun t : ℝ ↦ olverKernel (t - y) * g1 t)]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      dsimp only [g1]; rw [add_sub_cancel_left, ofReal_add]; ring]
    have hsplit : EqOn (fun t : ℝ ↦ olverKernel (t - y) * g1 t)
        (fun t : ℝ ↦ g1 t - exp (2 * I * (y : ℂ)) * g2 t) (Ioi y) := fun t _ ↦ by
      dsimp only [olverKernel, g1, g2]
      rw [show exp (-2 * I * ((t - y : ℝ) : ℂ)) =
          exp (2 * I * (y : ℂ)) * exp (-2 * I * (t : ℂ)) by
        rw [← exp_add, ofReal_sub]; congr 1; ring]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hsplit,
      integral_sub (hg1_int.mono_set (Ioi_subset_Ioi hy.le))
        ((hg2_int.mono_set (Ioi_subset_Ioi hy.le)).const_mul _), integral_const_mul]
  have hd_int1 : HasDerivAt (fun y : ℝ ↦ ∫ t in Ioi y, g1 t) (-g1 x) x :=
    hg1_int.hasDerivAt_integral_Ioi (hg1_cont.continuousAt (isOpen_Ioi.mem_nhds hx3)) hx3
  have hd_int2 : HasDerivAt (fun y : ℝ ↦ ∫ t in Ioi y, g2 t) (-g2 x) x :=
    hg2_int.hasDerivAt_integral_Ioi (hg2_cont.continuousAt (isOpen_Ioi.mem_nhds hx3)) hx3
  have hd_exp : HasDerivAt (fun y : ℝ ↦ exp (2 * I * (y : ℂ)))
      (2 * I * exp (2 * I * (x : ℂ))) x := by
    simpa [mul_comm (exp _)] using ((hasDerivAt_id' (x : ℂ) |>.const_mul (2 * I)).cexp).comp_ofReal
  have hexp_cancel : exp (2 * I * (x : ℂ)) * exp (-2 * I * (x : ℂ)) = 1 := by
    rw [← exp_add]; simp
  have hd_amp : HasDerivAt (fun y : ℝ ↦ olverAmp ν (y : ℂ)) (olverAmpRealDeriv1 ν x) x := by
    have hd_rhs := ((hd_int1.sub (hd_exp.mul hd_int2)).const_mul
      ((ν ^ 2 - 1 / 4) / (2 * I))).const_add (1 : ℂ)
    have hev : (fun y : ℝ ↦ olverAmp ν (y : ℂ)) =ᶠ[𝓝 x]
        fun y : ℝ ↦ 1 + ((ν ^ 2 - 1 / 4) / (2 * I)) *
          ((∫ t in Ioi y, g1 t) - exp (2 * I * (y : ℂ)) * ∫ t in Ioi y, g2 t) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx3] with y hy using heq_on y hy
    refine (hd_rhs.congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [olverAmpRealDeriv1, g1, g2]
    have hcancel : exp (2 * I * (x : ℂ)) *
        (-(exp (-2 * I * (x : ℂ)) * olverAmp ν (x : ℂ) / (x : ℂ) ^ 2)) =
        -(olverAmp ν (x : ℂ) / (x : ℂ) ^ 2) := by
      linear_combination -(olverAmp ν (x : ℂ) / (x : ℂ) ^ 2) * hexp_cancel
    rw [hcancel]; field_simp [I_ne_zero]; ring
  have hd_d1 : HasDerivAt (olverAmpRealDeriv1 ν)
      (2 * I * olverAmpRealDeriv1 ν x +
        (ν ^ 2 - 1 / 4) * olverAmp ν (x : ℂ) / (x : ℂ) ^ 2) x := by
    refine ((hd_exp.const_mul (-(ν ^ 2 - 1 / 4))).mul hd_int2).congr_deriv ?_
    dsimp only [olverAmpRealDeriv1, g2]
    linear_combination (ν ^ 2 - 1 / 4) * (olverAmp ν (x : ℂ) / (x : ℂ) ^ 2) * hexp_cancel
  have hbd_d1 : ‖olverAmpRealDeriv1 ν x‖ ≤ 2 * B / x := by
    dsimp only [olverAmpRealDeriv1]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_exp, show (2 * I * (x : ℂ)).re = 0 by simp,
      Real.exp_zero, mul_one]
    have hint : IntegrableOn (fun t : ℝ ↦ 2 * (t ^ 2)⁻¹) (Ioi x) :=
      (integrableOn_inv_sq_Ioi hx_pos).const_mul 2
    have hint_le : ‖∫ t in Ioi x, g2 t‖ ≤ 2 * x⁻¹ := by
      refine (norm_integral_le_of_norm_le hint ?_).trans_eq
        (by rw [integral_const_mul, integral_inv_sq_Ioi hx_pos])
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := hx_pos.trans ht
      dsimp only [g2]
      rw [norm_div, norm_mul, Complex.norm_exp, show (-2 * I * (t : ℂ)).re = 0 by simp,
        Real.exp_zero, one_mul, norm_pow, norm_real, Real.norm_of_nonneg ht_pos.le, div_eq_mul_inv]
      gcongr; exact norm_olverAmp_le_two hB hRB hν (hdom3 t (hx3.trans ht))
    exact (mul_le_mul hν hint_le (norm_nonneg _) hB).trans_eq (by ring)
  exact ⟨hd_amp, hd_d1, hbd_d1⟩

private lemma exists_wronskian_eq_const_on_Ioi {a : ℝ} {q f f' g g' : ℝ → ℂ}
    (hf : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioi a, HasDerivAt f' (q x * f x) x)
    (hg : ∀ x ∈ Ioi a, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Ioi a, HasDerivAt g' (q x * g x) x) :
    ∃ C : ℂ, ∀ x ∈ Ioi a, f x * g' x - f' x * g x = C := by
  have hd0 : ∀ x ∈ Ioi a, HasDerivAt (fun y ↦ f y * g' y - f' y * g y) 0 x := fun x hx ↦
    (((hf x hx).mul (hg' x hx)).sub ((hf' x hx).mul (hg x hx))).congr_deriv (by ring)
  exact isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun x hx ↦ (hd0 x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hd0 x hx).deriv)

private lemma hasDerivAt_cpow_half_mul_hankelH2 (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    let h := fun w : ℂ ↦ w ^ (1 / 2 : ℂ) * hankelH2 ν w
    let h' := fun w : ℂ ↦
      (1 / 2 : ℂ) * w ^ (-(1 / 2 : ℂ)) * hankelH2 ν w + w ^ (1 / 2 : ℂ) * deriv (hankelH2 ν) w
    HasDerivAt h (h' z) z ∧ HasDerivAt h' (((ν ^ 2 - 1 / 4) / z ^ 2 - 1) * h z) z := by
  intro h h'
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hd_p1 : HasDerivAt (fun w : ℂ ↦ w ^ (1 / 2 : ℂ))
      ((1 / 2 : ℂ) * z ^ (-(1 / 2 : ℂ))) z :=
    ((hasDerivAt_id' z).cpow_const hz (c := (1 / 2 : ℂ))).congr_deriv
      (by rw [show (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) by ring]; ring)
  have hd_p2 : HasDerivAt (fun w : ℂ ↦ w ^ (-(1 / 2 : ℂ)))
      (-(1 / 2 : ℂ) * z ^ (-(3 / 2 : ℂ))) z :=
    ((hasDerivAt_id' z).cpow_const hz (c := -(1 / 2 : ℂ))).congr_deriv
      (by rw [show -(1 / 2 : ℂ) - 1 = -(3 / 2 : ℂ) by ring]; ring)
  have hd_f : HasDerivAt (hankelH2 ν) (deriv (hankelH2 ν) z) z :=
    (analyticOnNhd_hankelH2 ν z hz).differentiableAt.hasDerivAt
  have hd_df : HasDerivAt (deriv (hankelH2 ν)) (deriv (deriv (hankelH2 ν)) z) z :=
    ((analyticOnNhd_hankelH2 ν).deriv z hz).differentiableAt.hasDerivAt
  refine ⟨hd_p1.mul hd_f, ?_⟩
  have hd2 := ((hd_p2.const_mul (1 / 2 : ℂ)).mul hd_f).add (hd_p1.mul hd_df)
  refine (hd2.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by dsimp [h'])).congr_deriv ?_
  have hode := sq_mul_deriv_deriv_hankelH2_add ν hz
  have hcp1 : z ^ (-(1 / 2 : ℂ)) = z ^ (-(3 / 2 : ℂ)) * z := by
    rw [show z ^ (-(3 / 2 : ℂ)) * z = z ^ (-(3 / 2 : ℂ)) * z ^ (1 : ℂ) by rw [cpow_one],
      ← cpow_add _ _ hz0, show -(3 / 2 : ℂ) + 1 = -(1 / 2 : ℂ) by ring]
  have hcp2 : z ^ (1 / 2 : ℂ) = z ^ (-(3 / 2 : ℂ)) * z ^ 2 := by
    rw [show z ^ 2 = z ^ (2 : ℂ) by norm_num, ← cpow_add _ _ hz0,
      show -(3 / 2 : ℂ) + 2 = (1 / 2 : ℂ) by ring]
  dsimp only [h, Pi.add_apply, Pi.mul_apply]
  have hrhs : ((ν ^ 2 - 1 / 4) / z ^ 2 - 1) * (z ^ (1 / 2 : ℂ) * hankelH2 ν z) =
      z ^ (-(3 / 2 : ℂ)) * (ν ^ 2 - 1 / 4 - z ^ 2) * hankelH2 ν z := by
    rw [hcp2]; field_simp [hz0]
  rw [hrhs, hcp1, hcp2]
  linear_combination z ^ (-(3 / 2 : ℂ)) * hode

private lemma eq_zero_of_tendsto_exp_comb {a b : ℂ}
    (hlim : Tendsto (fun x : ℝ ↦ a * exp (-I * (x : ℂ)) + b * exp (I * (x : ℂ))) atTop (𝓝 0)) :
    a = 0 ∧ b = 0 := by
  have ht1 : Tendsto (fun n : ℕ ↦ 2 * Real.pi * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  have ht2 : Tendsto (fun n : ℕ ↦ 2 * Real.pi * (n : ℝ) + Real.pi / 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop (Real.pi / 2) ht1
  have hl1 : Tendsto (fun _ : ℕ ↦ a + b) atTop (𝓝 0) :=
    (hlim.comp ht1).congr fun n ↦ by
      dsimp only [Function.comp_apply]
      have hp : exp (I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ)) = 1 := by
        rw [show I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi * I) by
          push_cast; ring]
        exact exp_nat_mul_two_pi_mul_I n
      have hm : exp (-I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ)) = 1 := by
        rw [show -I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) =
          -(I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ)) by ring, exp_neg, hp, inv_one]
      rw [hm, hp]; ring
  have hl2 : Tendsto (fun _ : ℕ ↦ -I * a + I * b) atTop (𝓝 0) :=
    (hlim.comp ht2).congr fun n ↦ by
      dsimp only [Function.comp_apply]
      have hp : exp (I * ((2 * Real.pi * (n : ℝ) + Real.pi / 2 : ℝ) : ℂ)) = I := by
        rw [ofReal_add, mul_add, exp_add,
          show I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi * I) by
            push_cast; ring,
          exp_nat_mul_two_pi_mul_I, one_mul,
          show I * ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi / 2 : ℂ) * I by push_cast; ring,
          exp_pi_div_two_mul_I]
      have hm : exp (-I * ((2 * Real.pi * (n : ℝ) + Real.pi / 2 : ℝ) : ℂ)) = -I := by
        rw [show -I * ((2 * Real.pi * (n : ℝ) + Real.pi / 2 : ℝ) : ℂ) =
          -(I * ((2 * Real.pi * (n : ℝ) + Real.pi / 2 : ℝ) : ℂ)) by ring, exp_neg, hp, inv_I]
      rw [hm, hp]; ring
  have hab1 : a + b = 0 := tendsto_nhds_unique tendsto_const_nhds hl1
  have hab2 : -I * a + I * b = 0 := tendsto_nhds_unique tendsto_const_nhds hl2
  exact ⟨(mul_eq_zero.mp (by linear_combination I * hab1 - hab2 : 2 * I * a = 0)).resolve_left
      (mul_ne_zero two_ne_zero I_ne_zero),
    (mul_eq_zero.mp (by linear_combination I * hab1 + hab2 : 2 * I * b = 0)).resolve_left
      (mul_ne_zero two_ne_zero I_ne_zero)⟩

private lemma hankelH2_ofReal_eq_olverAmp {B R ν : ℝ} (hB : 0 ≤ B)
    (hRB : 128 * B + 4 ≤ R) (hν0 : 0 < ν) (hν1 : ν < 1 / 2)
    (hνB : ‖(ν : ℂ) ^ 2 - 1 / 4‖ ≤ B) {x : ℝ} (hx : R / 2 < x) :
    ((x : ℂ) ^ (1 / 2 : ℂ)) * hankelH2 (ν : ℂ) (x : ℂ) =
      (Real.sqrt (2 / Real.pi) : ℂ) *
        exp (I * ((Real.pi : ℂ) * (ν : ℂ) / 2 + (Real.pi : ℂ) / 4)) *
        exp (-I * (x : ℂ)) * olverAmp (ν : ℂ) (x : ℂ) := by
  have hR : 0 < R := by linarith
  let μC : ℂ := (ν : ℂ) ^ 2 - 1 / 4
  let q : ℝ → ℂ := fun y ↦ μC / (y : ℂ) ^ 2 - 1
  let vm : ℝ → ℂ := fun y ↦ exp (-I * (y : ℂ)) * olverAmp (ν : ℂ) (y : ℂ)
  let vm' : ℝ → ℂ := fun y ↦
    exp (-I * (y : ℂ)) * (olverAmpRealDeriv1 (ν : ℂ) y - I * olverAmp (ν : ℂ) (y : ℂ))
  let vp : ℝ → ℂ := fun y ↦ starRingEnd ℂ (vm y)
  let vp' : ℝ → ℂ := fun y ↦ starRingEnd ℂ (vm' y)
  have hvm_ode : ∀ y ∈ Ioi (R / 2),
      HasDerivAt vm (vm' y) y ∧ HasDerivAt vm' (q y * vm y) y := by
    intro y hy
    obtain ⟨hd1, hd2, -⟩ := hasDerivAt_olverAmp_real_and_deriv1 hB hRB hνB hy
    have hd_em : HasDerivAt (fun t : ℝ ↦ exp (-I * (t : ℂ))) (-I * exp (-I * (y : ℂ))) y := by
      simpa [mul_comm (exp _)] using ((hasDerivAt_id' (y : ℂ) |>.const_mul (-I)).cexp).comp_ofReal
    refine ⟨(hd_em.mul hd1).congr_deriv (by dsimp [vm']; ring), ?_⟩
    have hd_sub := hd2.sub (hd1.const_mul I)
    refine (hd_em.mul hd_sub).congr_deriv ?_
    have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr ((half_pos hR).trans hy).ne'
    dsimp only [vm, q, μC, Pi.sub_apply]
    field_simp [hy0]
    linear_combination olverAmp (ν : ℂ) (y : ℂ) * (y : ℂ) ^ 2 * 4 * I_sq
  have hvp_ode : ∀ y ∈ Ioi (R / 2),
      HasDerivAt vp (vp' y) y ∧ HasDerivAt vp' (q y * vp y) y := by
    intro y hy
    obtain ⟨hm1, hm2⟩ := hvm_ode y hy
    have hc1 := (RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y hm1
    have hc2 := (RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y hm2
    have hq_conj : starRingEnd ℂ (q y) = q y := by simp [q, μC, map_ofNat]
    refine ⟨hc1, hc2.congr_deriv ?_⟩
    change starRingEnd ℂ (q y * vm y) = q y * vp y
    rw [map_mul, hq_conj]
  let hh : ℝ → ℂ := fun y ↦ (y : ℂ) ^ (1 / 2 : ℂ) * hankelH2 (ν : ℂ) (y : ℂ)
  let hh' : ℝ → ℂ := fun y ↦
    (1 / 2 : ℂ) * (y : ℂ) ^ (-(1 / 2 : ℂ)) * hankelH2 (ν : ℂ) (y : ℂ) +
      (y : ℂ) ^ (1 / 2 : ℂ) * deriv (hankelH2 (ν : ℂ)) (y : ℂ)
  have hhh_ode : ∀ y ∈ Ioi (R / 2),
      HasDerivAt hh (hh' y) y ∧ HasDerivAt hh' (q y * hh y) y := fun y hy ↦ by
    obtain ⟨hd1, hd2⟩ := hasDerivAt_cpow_half_mul_hankelH2 (ν : ℂ)
      (ofReal_mem_slitPlane.mpr ((half_pos hR).trans hy))
    exact ⟨(hd1.comp_ofReal).congr_deriv (by dsimp [hh']),
      (hd2.comp_ofReal).congr_deriv (by dsimp [hh, q, μC])⟩
  obtain ⟨CW, hCW⟩ := exists_wronskian_eq_const_on_Ioi
    (fun y hy ↦ (hvm_ode y hy).1) (fun y hy ↦ (hvm_ode y hy).2)
    (fun y hy ↦ (hvp_ode y hy).1) (fun y hy ↦ (hvp_ode y hy).2)
  obtain ⟨W1, hW1⟩ := exists_wronskian_eq_const_on_Ioi
    (fun y hy ↦ (hhh_ode y hy).1) (fun y hy ↦ (hhh_ode y hy).2)
    (fun y hy ↦ (hvp_ode y hy).1) (fun y hy ↦ (hvp_ode y hy).2)
  obtain ⟨W2, hW2⟩ := exists_wronskian_eq_const_on_Ioi
    (fun y hy ↦ (hvm_ode y hy).1) (fun y hy ↦ (hvm_ode y hy).2)
    (fun y hy ↦ (hhh_ode y hy).1) (fun y hy ↦ (hhh_ode y hy).2)
  have hamp_lim : Tendsto (fun y : ℝ ↦ olverAmp (ν : ℂ) (y : ℂ)) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' (a := fun y : ℝ ↦ 32 * B * y⁻¹) ?_
      (by simpa using tendsto_inv_atTop_zero.const_mul (32 * B))
    filter_upwards [eventually_gt_atTop (R / 2)] with y hy
    have hy_pos : 0 < y := (half_pos hR).trans hy
    have hy_dom : (y : ℂ) ∈ olverDomain R :=
      ⟨by simp only [ofReal_re]; linarith, Or.inl (by simp only [ofReal_re]; linarith)⟩
    simpa [norm_real, Real.norm_of_nonneg hy_pos.le, div_eq_mul_inv] using
      norm_olverAmp_sub_one_le hB hRB hνB hy_dom
  have hd1_lim : Tendsto (olverAmpRealDeriv1 (ν : ℂ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun y : ℝ ↦ 2 * B * y⁻¹) ?_
      (by simpa using tendsto_inv_atTop_zero.const_mul (2 * B))
    filter_upwards [eventually_gt_atTop (R / 2)] with y hy
    simpa [div_eq_mul_inv] using (hasDerivAt_olverAmp_real_and_deriv1 hB hRB hνB hy).2.2
  have hCW_eq : CW = 2 * I := by
    have hlimW : Tendsto (fun y : ℝ ↦ vm y * vp' y - vm' y * vp y) atTop (𝓝 (2 * I)) := by
      have h_alg : ∀ y : ℝ, vm y * vp' y - vm' y * vp y =
          olverAmp (ν : ℂ) (y : ℂ) *
            (starRingEnd ℂ (olverAmpRealDeriv1 (ν : ℂ) y) +
              I * starRingEnd ℂ (olverAmp (ν : ℂ) (y : ℂ))) -
          (olverAmpRealDeriv1 (ν : ℂ) y - I * olverAmp (ν : ℂ) (y : ℂ)) *
            starRingEnd ℂ (olverAmp (ν : ℂ) (y : ℂ)) := fun y ↦ by
        dsimp only [vm, vm', vp, vp']
        rw [map_mul, map_sub, map_mul, map_mul, ← exp_conj,
          show starRingEnd ℂ (-I * (y : ℂ)) = I * (y : ℂ) by simp, conj_I]
        have hexp1 : exp (-I * (y : ℂ)) * exp (I * (y : ℂ)) = 1 := by rw [← exp_add]; simp
        linear_combination (olverAmp (ν : ℂ) (y : ℂ) *
            (starRingEnd ℂ (olverAmpRealDeriv1 (ν : ℂ) y) +
              I * starRingEnd ℂ (olverAmp (ν : ℂ) (y : ℂ))) -
          (olverAmpRealDeriv1 (ν : ℂ) y - I * olverAmp (ν : ℂ) (y : ℂ)) *
            starRingEnd ℂ (olverAmp (ν : ℂ) (y : ℂ))) * hexp1
      have hc_amp := (continuous_conj.tendsto 1).comp hamp_lim
      have hc_d1 := (continuous_conj.tendsto 0).comp hd1_lim
      have ht := (hamp_lim.mul (hc_d1.add (hc_amp.const_mul I))).sub
        ((hd1_lim.sub (hamp_lim.const_mul I)).mul hc_amp)
      rw [show (1 : ℂ) * (starRingEnd ℂ 0 + I * starRingEnd ℂ 1) -
          (0 - I * 1) * starRingEnd ℂ 1 = 2 * I by simp; ring] at ht
      exact ht.congr fun y ↦ (h_alg y).symm
    exact tendsto_nhds_unique
      (tendsto_const_nhds.congr' ((eventually_gt_atTop (R / 2)).mono fun y hy ↦ (hCW y hy).symm))
      hlimW
  let cMinus : ℂ := W1 / (2 * I)
  let cPlus : ℂ := W2 / (2 * I)
  have hh_decomp : ∀ y ∈ Ioi (R / 2), hh y = cMinus * vm y + cPlus * vp y := fun y hy ↦ by
    have h1 := hCW y hy; rw [hCW_eq] at h1
    dsimp only [cMinus, cPlus]; field_simp [I_ne_zero]
    linear_combination -hh y * h1 + vm y * (hW1 y hy) + vp y * (hW2 y hy)
  let γ : ℂ := (Real.sqrt (2 / Real.pi) : ℂ) *
    exp (I * ((Real.pi : ℂ) * (ν : ℂ) / 2 + (Real.pi : ℂ) / 4))
  have hh_asymp : Tendsto (fun y : ℝ ↦ hh y - γ * exp (-I * (y : ℂ))) atTop (𝓝 0) := by
    have hJ_lead : ∀ κ : ℝ, -1 / 2 < κ →
        Tendsto (fun y : ℝ ↦ (y : ℂ) ^ (1 / 2 : ℂ) * besselJ (κ : ℂ) (y : ℂ) -
          (Real.sqrt (2 / Real.pi) : ℂ) * cos (Real.hankelPhase κ y : ℂ)) atTop (𝓝 0) := by
      intro κ hκ
      obtain ⟨CK, _, hCK⟩ := exists_hankelAmplitude_sub_sum_le hκ 1
      refine squeeze_zero_norm' (a := fun y : ℝ ↦ Real.sqrt (2 / Real.pi) * CK * y⁻¹) ?_
        (by simpa using tendsto_inv_atTop_zero.const_mul (Real.sqrt (2 / Real.pi) * CK))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
      have hy0 : 0 < y := by linarith
      have hcp : (y : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt y : ℂ) := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
          ← ofReal_cpow hy0.le, Real.sqrt_eq_rpow]
      have hsq : Real.sqrt y * Real.sqrt (2 / (Real.pi * y)) = Real.sqrt (2 / Real.pi) := by
        rw [← Real.sqrt_mul hy0.le, show y * (2 / (Real.pi * y)) = 2 / Real.pi by
          field_simp [hy0.ne', Real.pi_ne_zero]]
      have hexp_re : (exp (I * (Real.hankelPhase κ y : ℂ)) * 1).re =
          Real.cos (Real.hankelPhase κ y) := by
        rw [mul_one, show I * (Real.hankelPhase κ y : ℂ) =
          (Real.hankelPhase κ y : ℂ) * I by ring, exp_mul_I]
        simp [cos_ofReal_re, sin_ofReal_im]
      rw [(Real.ofReal_besselJ_of_pos κ hy0).symm, hcp,
        Real.besselJ_eq_sqrt_mul_re_hankelAmplitude hκ hy0, (ofReal_cos _).symm,
        ← ofReal_mul, ← mul_assoc, hsq, ← ofReal_mul, ← ofReal_sub, ← mul_sub,
        norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← hexp_re,
        ← sub_re, ← mul_sub]
      have hbd1 := hCK y hy
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul,
        Real.hankelCoeff_zero, ofReal_one, mul_one, Nat.cast_one, Real.rpow_neg_one] at hbd1
      have hre_le : |(exp (I * (Real.hankelPhase κ y : ℂ)) *
          (hankelAmplitude κ y - 1)).re| ≤ CK * y⁻¹ :=
        (abs_re_le_norm _).trans <| by
          rw [norm_mul, Complex.norm_exp,
            show (I * (Real.hankelPhase κ y : ℂ)).re = 0 by simp, Real.exp_zero, one_mul]
          exact hbd1
      exact (mul_le_mul_of_nonneg_left hre_le (Real.sqrt_nonneg _)).trans_eq (by ring)
    have hsin_ne : sin ((Real.pi : ℂ) * (ν : ℂ)) ≠ 0 := by
      rw [← ofReal_mul, ← ofReal_sin]
      exact ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi
        (mul_pos Real.pi_pos hν0) (by nlinarith [Real.pi_pos])).ne'
    have hcomb := (((hJ_lead ν (by linarith)).const_mul
      (exp (I * (Real.pi : ℂ) * (ν : ℂ)))).sub (hJ_lead (-ν) (by linarith))).div_const
      (I * sin ((Real.pi : ℂ) * (ν : ℂ)))
    rw [mul_zero, sub_zero, zero_div] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
    dsimp only [hh, γ]
    rw [hankelH2_eq_of_sin_ne_zero hy0 hsin_ne, ofReal_neg]
    have htrig : ((Real.sqrt (2 / Real.pi) : ℂ) *
          (exp (I * (Real.pi : ℂ) * (ν : ℂ)) * cos (Real.hankelPhase ν y : ℂ) -
            cos (Real.hankelPhase (-ν) y : ℂ))) / (I * sin ((Real.pi : ℂ) * (ν : ℂ))) =
        (Real.sqrt (2 / Real.pi) : ℂ) *
          exp (I * ((Real.pi : ℂ) * (ν : ℂ) / 2 + (Real.pi : ℂ) / 4)) *
          exp (-I * (y : ℂ)) := by
      rw [div_eq_iff (mul_ne_zero I_ne_zero hsin_ne), Complex.cos, Complex.cos, Complex.sin,
        Real.hankelPhase_def, Real.hankelPhase_def]
      push_cast
      have he1 : exp (I * (Real.pi : ℂ) * (ν : ℂ)) *
          exp (((y : ℂ) - (ν : ℂ) * (Real.pi : ℂ) / 2 - (Real.pi : ℂ) / 4) * I) =
          exp (((y : ℂ) + (ν : ℂ) * (Real.pi : ℂ) / 2 - (Real.pi : ℂ) / 4) * I) := by
        rw [← exp_add]; congr 1; ring
      have he2 : exp (I * (Real.pi : ℂ) * (ν : ℂ)) *
          exp (-((y : ℂ) - (ν : ℂ) * (Real.pi : ℂ) / 2 - (Real.pi : ℂ) / 4) * I) =
          exp (I * ((Real.pi : ℂ) * (ν : ℂ) / 2 + (Real.pi : ℂ) / 4)) *
            exp (-I * (y : ℂ)) * exp ((Real.pi : ℂ) * (ν : ℂ) * I) := by
        rw [← exp_add, ← exp_add, ← exp_add]; congr 1; ring
      have he3 : exp (-((y : ℂ) - -(ν : ℂ) * (Real.pi : ℂ) / 2 - (Real.pi : ℂ) / 4) * I) =
          exp (I * ((Real.pi : ℂ) * (ν : ℂ) / 2 + (Real.pi : ℂ) / 4)) *
            exp (-I * (y : ℂ)) * exp (-((Real.pi : ℂ) * (ν : ℂ)) * I) := by
        rw [← exp_add, ← exp_add]; congr 1; ring
      have he4 : exp (((y : ℂ) - -(ν : ℂ) * (Real.pi : ℂ) / 2 - (Real.pi : ℂ) / 4) * I) =
          exp (((y : ℂ) + (ν : ℂ) * (Real.pi : ℂ) / 2 - (Real.pi : ℂ) / 4) * I) := by
        congr 1; ring
      linear_combination (Real.sqrt (2 / Real.pi) : ℂ) / 2 * (he1 - he4 + he2 - he3) -
        (Real.sqrt (2 / Real.pi) : ℂ) *
          exp (I * ((Real.pi : ℂ) * (ν : ℂ) / 2 + (Real.pi : ℂ) / 4)) * exp (-I * (y : ℂ)) *
          (exp (-((Real.pi : ℂ) * (ν : ℂ)) * I) - exp ((Real.pi : ℂ) * (ν : ℂ) * I)) / 2 * I_sq
    rw [← htrig]; field_simp [mul_ne_zero I_ne_zero hsin_ne]; ring
  have hexp_comb_lim :
      Tendsto (fun y : ℝ ↦ (cMinus - γ) * exp (-I * (y : ℂ)) + cPlus * exp (I * (y : ℂ)))
        atTop (𝓝 0) := by
    have hr1 : Tendsto (fun y : ℝ ↦ cMinus * exp (-I * (y : ℂ)) * (olverAmp (ν : ℂ) (y : ℂ) - 1))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun y ↦ ?_)
        (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hamp_lim).const_mul ‖cMinus‖)
      rw [norm_mul, norm_mul, Complex.norm_exp, show (-I * (y : ℂ)).re = 0 by simp,
        Real.exp_zero, mul_one]
    have hr2 : Tendsto (fun y : ℝ ↦
        cPlus * exp (I * (y : ℂ)) * (starRingEnd ℂ (olverAmp (ν : ℂ) (y : ℂ)) - 1))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun y ↦ ?_)
        (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hamp_lim).const_mul ‖cPlus‖)
      rw [norm_mul, norm_mul, Complex.norm_exp, show (I * (y : ℂ)).re = 0 by simp,
        Real.exp_zero, mul_one, ← map_one (starRingEnd ℂ), ← map_sub, norm_conj, map_one]
    have hdiff := (hh_asymp.sub hr1).sub hr2
    rw [sub_zero, sub_zero] at hdiff
    refine hdiff.congr' ((eventually_gt_atTop (R / 2)).mono fun y hy ↦ ?_)
    rw [hh_decomp y hy]; dsimp only [vm, vp]
    rw [map_mul, ← exp_conj, show starRingEnd ℂ (-I * (y : ℂ)) = I * (y : ℂ) by simp]; ring
  obtain ⟨hc1, hc2⟩ := eq_zero_of_tendsto_exp_comb hexp_comb_lim
  simpa [hh, vm, γ, sub_eq_zero.mp hc1, hc2, mul_assoc] using hh_decomp x hx

/-! ### Complex continuation, Schwarz reflection, and large-`|z|` right-half-plane asymptotics -/

private lemma two_div_pi_mul_mem_slitPlane {z : ℂ} (hre : 0 ≤ z.re) (hz0 : z ≠ 0) :
    2 / ((Real.pi : ℂ) * z) ∈ slitPlane := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnsq : 0 < normSq z := normSq_pos.mpr hz0
  have heq : 2 / ((Real.pi : ℂ) * z) = ((2 / Real.pi : ℝ) : ℂ) * z⁻¹ := by
    push_cast; ring
  rw [heq, mem_slitPlane_iff]
  rcases hre.eq_or_lt with h0 | hpos
  · right
    have him0 : z.im ≠ 0 := fun him ↦ hz0 (Complex.ext h0.symm him)
    rw [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, inv_im]
    exact mul_ne_zero (by positivity) (div_ne_zero (neg_ne_zero.mpr him0) hnsq.ne')
  · left
    rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, inv_re]
    positivity

private lemma two_div_pi_mul_cpow_half_eq {z : ℂ} (hre : 0 < z.re) :
    (2 / ((Real.pi : ℂ) * z)) ^ (1 / 2 : ℂ) =
      (Real.sqrt (2 / Real.pi) : ℂ) * z ^ (-(1 / 2 : ℂ)) := by
  have hz_slit : z ∈ slitPlane := Or.inl hre
  have harg : z.arg ≠ Real.pi := slitPlane_arg_ne_pi hz_slit
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz_slit
  have hzinv_re : 0 < z⁻¹.re := by
    rw [inv_re]; exact div_pos hre (normSq_pos.mpr hz0)
  have h2pi_re : 0 < ((2 / Real.pi : ℝ) : ℂ).re := by simp [Real.pi_pos]
  have heq : 2 / ((Real.pi : ℂ) * z) = ((2 / Real.pi : ℝ) : ℂ) * z⁻¹ := by push_cast; ring
  have hlog : log (((2 / Real.pi : ℝ) : ℂ) * z⁻¹) = log ((2 / Real.pi : ℝ) : ℂ) + log z⁻¹ := by
    rw [log_mul (ofReal_ne_zero.mpr (by positivity)) (inv_ne_zero hz0)]
    have h1 : (((2 / Real.pi : ℝ) : ℂ)).arg = 0 := arg_ofReal_of_nonneg (by positivity)
    have h2 : z⁻¹.arg ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨neg_pi_div_two_lt_arg_iff.mpr (Or.inl hzinv_re),
        arg_lt_pi_div_two_iff.mpr (Or.inl hzinv_re)⟩
    rw [h1, zero_add]
    exact ⟨by linarith [h2.1, Real.pi_pos], by linarith [h2.2, Real.pi_pos]⟩
  have hmul : (((2 / Real.pi : ℝ) : ℂ) * z⁻¹) ^ (1 / 2 : ℂ) =
      ((2 / Real.pi : ℝ) : ℂ) ^ (1 / 2 : ℂ) * z⁻¹ ^ (1 / 2 : ℂ) := by
    rw [cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr (by positivity)) (inv_ne_zero hz0)),
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr (by positivity)),
      cpow_def_of_ne_zero (inv_ne_zero hz0), hlog, add_mul, exp_add]
  rw [heq, hmul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, inv_cpow _ _ harg, ← cpow_neg]

private lemma norm_two_div_pi_mul_cpow_half {z : ℂ} (hre : 0 < z.re) :
    ‖(2 / ((Real.pi : ℂ) * z)) ^ (1 / 2 : ℂ)‖ =
      Real.sqrt (2 / Real.pi) * ‖z‖ ^ (-(1 / 2 : ℝ)) := by
  rw [two_div_pi_mul_cpow_half_eq hre, norm_mul, norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),
    show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring, norm_cpow_real]

private lemma isOpen_re_pos_and_norm_gt (R : ℝ) :
    IsOpen {z : ℂ | 0 < z.re ∧ R < ‖z‖} :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const continuous_norm)

private lemma isPreconnected_re_pos_and_norm_gt {R : ℝ} (hR : 0 < R) :
    IsPreconnected {z : ℂ | 0 < z.re ∧ R < ‖z‖} := by
  let Φ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * exp ((p.2 : ℂ) * I)
  let S : Set (ℝ × ℝ) := Ioi R ×ˢ Ioo (-(Real.pi / 2)) (Real.pi / 2)
  have hΦ_cont : Continuous Φ := by unfold Φ; fun_prop
  have himg : Φ '' S = {z : ℂ | 0 < z.re ∧ R < ‖z‖} := by
    ext z; constructor
    · rintro ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
      have hr0 : 0 < r := hR.trans hr
      dsimp only [Φ]
      refine ⟨?_, ?_⟩
      · rw [exp_mul_I, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, add_re, cos_ofReal_re,
          mul_I_re, sin_ofReal_im, neg_zero, add_zero]
        exact mul_pos hr0 (Real.cos_pos_of_mem_Ioo hθ)
      · rw [norm_mul, norm_real, Real.norm_of_nonneg hr0.le, Complex.norm_exp,
          mul_I_re, ofReal_im, neg_zero, Real.exp_zero, mul_one]
        exact hr
    · rintro ⟨hre, hnorm⟩
      exact ⟨(‖z‖, z.arg), ⟨hnorm, neg_pi_div_two_lt_arg_iff.mpr (Or.inl hre),
        arg_lt_pi_div_two_iff.mpr (Or.inl hre)⟩, by simp [Φ]⟩
  rw [← himg]
  exact (isPreconnected_Ioi.prod isPreconnected_Ioo).image Φ hΦ_cont.continuousOn

private def hankelH2Lead (ν z : ℂ) : ℂ :=
  ((2 / ((Real.pi : ℂ) * z)) ^ (1 / 2 : ℂ)) *
    exp (-I * (z - (Real.pi : ℂ) * ν / 2 - (Real.pi : ℂ) / 4))

private lemma norm_hankelH2Lead (ν : ℂ) {z : ℂ} (hre : 0 < z.re) :
    ‖hankelH2Lead ν z‖ =
      Real.sqrt (2 / Real.pi) * Real.exp (-(Real.pi / 2) * ν.im) *
        Real.exp z.im * ‖z‖ ^ (-(1 / 2 : ℝ)) := by
  dsimp only [hankelH2Lead]
  rw [norm_mul, norm_two_div_pi_mul_cpow_half hre, Complex.norm_exp,
    show (-I * (z - (Real.pi : ℂ) * ν / 2 - (Real.pi : ℂ) / 4)).re =
      z.im + -(Real.pi / 2) * ν.im by
      simp [mul_re, sub_re, sub_im, mul_im, div_ofNat_re, div_ofNat_im]; ring,
    Real.exp_add]
  ring

private lemma tendsto_inv_add_five_atTop :
    Tendsto (fun n : ℕ ↦ ((n + 5 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
  ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 4)).congr
    fun m ↦ by dsimp only [Function.comp_apply]; rw [one_div]; congr 1; push_cast; ring

private lemma hankelH2_eq_lead_mul_olverAmp {ν₀ : ℂ} {M₀ B R : ℝ}
    (hν₀ : ν₀ ∈ ball (0 : ℂ) M₀) (hM₀ : 1 ≤ M₀) (hB : M₀ ^ 2 + 1 / 4 = B)
    (hRB : 128 * B + 4 ≤ R) {z : ℂ} (hre : 0 < z.re) (hnorm : R < ‖z‖) :
    hankelH2 ν₀ z = hankelH2Lead ν₀ z * olverAmp ν₀ z := by
  have hB0 : 0 ≤ B := by rw [← hB]; positivity
  have hR0 : 0 < R := by linarith
  let Ω : Set ℂ := {w : ℂ | 0 < w.re ∧ R < ‖w‖}
  have hΩ_dom : Ω ⊆ olverDomain R := fun _ hw ↦
    mem_olverDomain_of_re_pos_of_lt_norm hR0.le hw.1 hw.2
  have hstep_real : ∀ κ : ℝ, 0 < κ → κ < 1 / 2 → ∀ w ∈ Ω,
      hankelH2 (κ : ℂ) w = hankelH2Lead (κ : ℂ) w * olverAmp (κ : ℂ) w := by
    intro κ hκ0 hκ1
    have hκB : ‖(κ : ℂ) ^ 2 - 1 / 4‖ ≤ B := by
      rw [← hB]; refine norm_sq_sub_quarter_le ?_
      rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_of_pos hκ0]; linarith
    have han_lhs : AnalyticOnNhd ℂ (hankelH2 (κ : ℂ)) Ω :=
      (analyticOnNhd_hankelH2 (κ : ℂ)).mono fun _ hw ↦ Or.inl hw.1
    have han_rhs : AnalyticOnNhd ℂ (fun w ↦ hankelH2Lead (κ : ℂ) w * olverAmp (κ : ℂ) w) Ω := by
      refine DifferentiableOn.analyticOnNhd (DifferentiableOn.mul ?_
        ((differentiableOn_olverAmp hB0 hRB hκB).mono hΩ_dom)) (isOpen_re_pos_and_norm_gt R)
      refine DifferentiableOn.mul (fun w hw ↦ ?_) (by fun_prop)
      have hw0 : w ≠ 0 := slitPlane_ne_zero (Or.inl hw.1)
      exact ((differentiableAt_const (2 : ℂ) |>.div
        ((differentiableAt_const (Real.pi : ℂ)).mul differentiableAt_id)
        (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) hw0)).cpow_const
        (two_div_pi_mul_mem_slitPlane hw.1.le hw0)).differentiableWithinAt
    have hz₁ : ((R + 1 : ℝ) : ℂ) ∈ Ω := by
      refine ⟨by simp; linarith, ?_⟩
      rw [norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ R + 1)]; linarith
    refine han_lhs.eqOn_of_preconnected_of_frequently_eq han_rhs
      (isPreconnected_re_pos_and_norm_gt hR0) hz₁ ?_
    rw [Filter.frequently_iff_seq_forall]
    refine ⟨fun n : ℕ ↦ ((R + 1 + ((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ), ?_, fun n ↦ ?_⟩
    · rw [tendsto_nhdsWithin_iff]
      refine ⟨(continuous_ofReal.tendsto (R + 1)).comp ?_, Eventually.of_forall fun n heq ↦ ?_⟩
      · have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun n ↦ by push_cast; ring
        simpa using tendsto_const_nhds.add h1
      · have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
        linarith [ofReal_inj.mp (mem_singleton_iff.mp heq)]
    · set x : ℝ := R + 1 + ((n + 1 : ℕ) : ℝ)⁻¹
      have hxR : R / 2 < x := by
        have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
        dsimp [x]; linarith
      have hx0 : 0 < x := (half_pos hR0).trans hxR
      have hmul := congrArg (fun u : ℂ ↦ (x : ℂ) ^ (-(1 / 2 : ℂ)) * u)
        (hankelH2_ofReal_eq_olverAmp hB0 hRB hκ0 hκ1 hκB hxR)
      rw [← mul_assoc, ← cpow_add _ _ (ofReal_ne_zero.mpr hx0.ne'),
        show -(1 / 2 : ℂ) + 1 / 2 = 0 by ring, cpow_zero, one_mul] at hmul
      change hankelH2 (κ : ℂ) (x : ℂ) = hankelH2Lead (κ : ℂ) (x : ℂ) * olverAmp (κ : ℂ) (x : ℂ)
      rw [hmul, hankelH2Lead, two_div_pi_mul_cpow_half_eq (by rwa [ofReal_re])]
      have hexp_eq : exp (I * ((Real.pi : ℂ) * (κ : ℂ) / 2 + (Real.pi : ℂ) / 4)) *
          exp (-I * (x : ℂ)) =
          exp (-I * ((x : ℂ) - (Real.pi : ℂ) * (κ : ℂ) / 2 - (Real.pi : ℂ) / 4)) := by
        rw [← exp_add]; congr 1; ring
      linear_combination (Real.sqrt (2 / Real.pi) : ℂ) * (x : ℂ) ^ (-(1 / 2 : ℂ)) *
        olverAmp (κ : ℂ) (x : ℂ) * hexp_eq
  have hz_mem : z ∈ Ω := ⟨hre, hnorm⟩
  have han_ord_lhs : AnalyticOnNhd ℂ (fun ν ↦ hankelH2 ν z) (ball 0 M₀) :=
    (analyticOnNhd_hankelH2_order (slitPlane_ne_zero (Or.inl hre))).mono (subset_univ _)
  have han_ord_rhs : AnalyticOnNhd ℂ (fun ν ↦ hankelH2Lead ν z * olverAmp ν z) (ball 0 M₀) := by
    refine DifferentiableOn.analyticOnNhd ?_ isOpen_ball
    have hRB' : 128 * (M₀ ^ 2 + 1 / 4) + 4 ≤ R := by rwa [hB]
    exact DifferentiableOn.mul (by unfold hankelH2Lead; fun_prop)
      (differentiableOn_olverAmp_order hRB' (hΩ_dom hz_mem))
  have h14_mem : ((1 / 4 : ℝ) : ℂ) ∈ ball (0 : ℂ) M₀ := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs]; norm_num; linarith
  refine han_ord_lhs.eqOn_of_preconnected_of_frequently_eq han_ord_rhs
    (convex_ball (0 : ℂ) M₀).isPreconnected h14_mem ?_ hν₀
  rw [Filter.frequently_iff_seq_forall]
  refine ⟨fun n : ℕ ↦ ((1 / 4 + ((n + 5 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ), ?_, fun n ↦ ?_⟩
  · rw [tendsto_nhdsWithin_iff]
    refine ⟨(continuous_ofReal.tendsto (1 / 4)).comp
      (by simpa using tendsto_const_nhds.add tendsto_inv_add_five_atTop),
      Eventually.of_forall fun n heq ↦ ?_⟩
    have hpos : (0 : ℝ) < ((n + 5 : ℕ) : ℝ)⁻¹ := by positivity
    linarith [ofReal_inj.mp (mem_singleton_iff.mp heq)]
  · have hpos : (0 : ℝ) < ((n + 5 : ℕ) : ℝ)⁻¹ := by positivity
    have hlt : ((n + 5 : ℕ) : ℝ)⁻¹ < 1 / 4 := by
      rw [inv_lt_comm₀ (by positivity) (by norm_num)]; norm_num
      exact_mod_cast (by omega : 4 < n + 5)
    exact hstep_real _ (by linarith) (by linarith) z hz_mem

/-- **Large-`|z|` right-half-plane asymptotic remainder bound for `Complex.hankelH2`**: for every
complex order `ν : ℂ`, there exists `C ≥ 0` such that for all `z : ℂ` with `0 < z.re` and
`1 ≤ ‖z‖`,
`‖H_ν^{(2)}(z) - (2 / (π z))^{1/2} exp(-i (z - π ν / 2 - π / 4))‖ ≤ C e^{Im z} ‖z‖^{-3/2}`. -/
theorem exists_norm_hankelH2_sub_lead_le (ν : ℂ) :
    ∃ C ≥ (0 : ℝ), ∀ z : ℂ, 0 < z.re → 1 ≤ ‖z‖ →
      ‖hankelH2 ν z -
        ((2 / ((Real.pi : ℂ) * z)) ^ (1 / 2 : ℂ)) *
          exp (-I * (z - (Real.pi : ℂ) * ν / 2 - (Real.pi : ℂ) / 4))‖ ≤
        C * Real.exp z.im * ‖z‖ ^ (-(3 / 2 : ℝ)) := by
  set M₀ : ℝ := ‖ν‖ + 1
  have hM₀ : 1 ≤ M₀ := by dsimp [M₀]; linarith [norm_nonneg ν]
  set B : ℝ := M₀ ^ 2 + 1 / 4
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  set R : ℝ := 128 * B + 4
  have hν_ball : ν ∈ ball (0 : ℂ) M₀ := by rw [mem_ball_zero_iff]; dsimp [M₀]; linarith
  have hνB : ‖ν ^ 2 - 1 / 4‖ ≤ B := norm_sq_sub_quarter_le hν_ball
  let K : Set ℂ := closedBall 0 R ∩ ({w : ℂ | 0 ≤ w.re} ∩ {w : ℂ | 1 ≤ ‖w‖})
  have hK_comp : IsCompact K :=
    (isCompact_closedBall 0 R).inter_right
      ((isClosed_le continuous_const continuous_re).inter
        (isClosed_le continuous_const continuous_norm))
  have hK_slit : K ⊆ slitPlane := by
    rintro w ⟨_, hw_re, hw1⟩
    have hw_re' : 0 ≤ w.re := hw_re
    have hw1' : 1 ≤ ‖w‖ := hw1
    have hw0 : w ≠ 0 := norm_pos_iff.mp (by linarith)
    exact hw_re'.eq_or_lt.elim (fun h0 ↦ Or.inr fun him ↦ hw0 (Complex.ext h0.symm him)) Or.inl
  let errFun : ℂ → ℝ := fun w ↦
    ‖hankelH2 ν w - hankelH2Lead ν w‖ * Real.exp (-w.im) * ‖w‖ ^ (3 / 2 : ℝ)
  have herr_cont : ContinuousOn errFun K := by
    have hlead : ContinuousOn (hankelH2Lead ν) K := by
      unfold hankelH2Lead
      refine ContinuousOn.mul ?_ (by fun_prop)
      refine ContinuousOn.cpow ?_ continuousOn_const fun w hw ↦
        two_div_pi_mul_mem_slitPlane hw.2.1 (slitPlane_ne_zero (hK_slit hw))
      exact continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun w hw ↦
        mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (slitPlane_ne_zero (hK_slit hw))
    exact ((((differentiableOn_hankelH2 ν).continuousOn.mono hK_slit).sub hlead).norm.mul
      (Real.continuous_exp.comp continuous_im.neg).continuousOn).mul
      (continuous_norm.continuousOn.rpow_const fun _ _ ↦ Or.inr (by norm_num))
  obtain ⟨C_mid, hC_mid⟩ := hK_comp.exists_bound_of_continuousOn herr_cont
  let C_large : ℝ :=
    Real.sqrt (2 / Real.pi) * Real.exp (-(Real.pi / 2) * ν.im) * (32 * B)
  let C : ℝ := max (max C_mid 0) C_large
  refine ⟨C, (le_max_right C_mid 0).trans (le_max_left _ _), fun z hre hz1 ↦ ?_⟩
  change ‖hankelH2 ν z - hankelH2Lead ν z‖ ≤ C * Real.exp z.im * ‖z‖ ^ (-(3 / 2 : ℝ))
  have hz_pos : 0 < ‖z‖ := by linarith
  by_cases hnorm : R < ‖z‖
  · have heq := hankelH2_eq_lead_mul_olverAmp hν_ball hM₀ rfl le_rfl hre hnorm
    have hdom : z ∈ olverDomain R :=
      mem_olverDomain_of_re_pos_of_lt_norm (by dsimp [R]; linarith) hre hnorm
    have hrpow_comb : ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖z‖⁻¹ = ‖z‖ ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one ‖z‖, ← Real.rpow_add hz_pos]; congr 1; ring
    rw [show hankelH2 ν z - hankelH2Lead ν z = hankelH2Lead ν z * (olverAmp ν z - 1) by
      rw [heq]; ring, norm_mul, norm_hankelH2Lead ν hre]
    calc Real.sqrt (2 / Real.pi) * Real.exp (-(Real.pi / 2) * ν.im) *
            Real.exp z.im * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖olverAmp ν z - 1‖
        ≤ Real.sqrt (2 / Real.pi) * Real.exp (-(Real.pi / 2) * ν.im) *
            Real.exp z.im * ‖z‖ ^ (-(1 / 2 : ℝ)) * (32 * B / ‖z‖) := by
          gcongr; exact norm_olverAmp_sub_one_le hB0 le_rfl hνB hdom
      _ = C_large * Real.exp z.im * ‖z‖ ^ (-(3 / 2 : ℝ)) := by
          rw [← hrpow_comb]; dsimp only [C_large]; ring
      _ ≤ C * Real.exp z.im * ‖z‖ ^ (-(3 / 2 : ℝ)) := by gcongr; exact le_max_right _ _
  · push Not at hnorm
    have hbd := (Real.le_norm_self (errFun z)).trans
      (hC_mid z ⟨mem_closedBall_zero_iff.mpr hnorm, hre.le, hz1⟩)
    have hexp_cancel : Real.exp (-z.im) * Real.exp z.im = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hrpow_cancel : ‖z‖ ^ (3 / 2 : ℝ) * ‖z‖ ^ (-(3 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hz_pos, add_neg_cancel, Real.rpow_zero]
    calc ‖hankelH2 ν z - hankelH2Lead ν z‖
        = errFun z * Real.exp z.im * ‖z‖ ^ (-(3 / 2 : ℝ)) := by
          dsimp only [errFun]
          linear_combination ‖hankelH2 ν z - hankelH2Lead ν z‖ *
            (-hexp_cancel - Real.exp (-z.im) * Real.exp z.im * hrpow_cancel)
      _ ≤ C * Real.exp z.im * ‖z‖ ^ (-(3 / 2 : ℝ)) := by
          gcongr; exact hbd.trans ((le_max_left C_mid 0).trans (le_max_left _ _))

private lemma besselJ_conj_of_re_pos (ν : ℂ) {z : ℂ} (hre : 0 < z.re) :
    besselJ (starRingEnd ℂ ν) (starRingEnd ℂ z) = starRingEnd ℂ (besselJ ν z) := by
  have hs : HasSum (fun j : ℕ ↦ starRingEnd ℂ
      ((-1 : ℂ) ^ j * (z / 2) ^ (2 * (j : ℂ) + ν) / (j.factorial * Gamma (j + ν + 1))))
      (starRingEnd ℂ (besselJ ν z)) :=
    (hasSum_besselJ ν z).map (starRingEnd ℂ).toAddMonoidHom continuous_conj
  refine (hasSum_besselJ (starRingEnd ℂ ν) (starRingEnd ℂ z)).unique (hs.congr_fun fun j ↦ ?_)
  have hz2_arg : (z / 2).arg ≠ Real.pi :=
    slitPlane_arg_ne_pi (Or.inl (by simp only [div_ofNat_re]; positivity))
  have hconj_pow : (starRingEnd ℂ z / 2) ^ (2 * (j : ℂ) + starRingEnd ℂ ν) =
      starRingEnd ℂ ((z / 2) ^ (2 * (j : ℂ) + ν)) := by
    rw [show starRingEnd ℂ z / 2 = starRingEnd ℂ (z / 2) by simp [map_ofNat],
      conj_cpow (z / 2) (2 * (j : ℂ) + starRingEnd ℂ ν) hz2_arg]
    congr 2; simp [map_ofNat]
  rw [map_div₀, map_mul, map_pow, map_neg, map_one, map_mul, map_natCast, ← Gamma_conj,
    ← hconj_pow]
  simp

private lemma hankelH1_eq_conj_hankelH2_of_re_pos (ν : ℂ) {z : ℂ} (hre : 0 < z.re) :
    hankelH1 ν z = starRingEnd ℂ (hankelH2 (starRingEnd ℂ ν) (starRingEnd ℂ z)) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero (Or.inl hre)
  have hcz0 : starRingEnd ℂ z ≠ 0 := map_ne_zero (starRingEnd ℂ) |>.mpr hz0
  have h_nonint : ∀ κ : ℂ, sin ((Real.pi : ℂ) * κ) ≠ 0 →
      hankelH1 κ z = starRingEnd ℂ (hankelH2 (starRingEnd ℂ κ) (starRingEnd ℂ z)) := by
    intro κ hsin
    have hsin_conj : sin ((Real.pi : ℂ) * starRingEnd ℂ κ) ≠ 0 := by
      rw [show sin ((Real.pi : ℂ) * starRingEnd ℂ κ) =
        starRingEnd ℂ (sin ((Real.pi : ℂ) * κ)) by rw [← sin_conj]; simp]
      exact (map_ne_zero (starRingEnd ℂ)).mpr hsin
    rw [hankelH1_eq_of_sin_ne_zero hz0 hsin, hankelH2_eq_of_sin_ne_zero hcz0 hsin_conj,
      besselJ_conj_of_re_pos κ hre, show -(starRingEnd ℂ κ) = starRingEnd ℂ (-κ) by simp,
      besselJ_conj_of_re_pos (-κ) hre, map_div₀, map_sub, map_mul, map_mul, conj_I,
      ← sin_conj, ← exp_conj]
    simp only [map_mul, conj_ofReal, conj_I, starRingEnd_self_apply]
    field_simp [hsin, I_ne_zero]; ring
  let seq : ℕ → ℂ := fun n ↦ ν + ((n + 5 : ℕ) : ℂ)⁻¹
  have hseq_lim : Tendsto seq atTop (𝓝 ν) := by
    simpa [seq] using tendsto_const_nhds.add
      ((continuous_ofReal.tendsto 0).comp tendsto_inv_add_five_atTop)
  have hev_sin : ∀ᶠ n : ℕ in atTop, sin ((Real.pi : ℂ) * seq n) ≠ 0 := by
    by_contra h
    rw [not_eventually] at h
    obtain ⟨n, hn⟩ := h.exists
    obtain ⟨m, hm, hnm⟩ := (h.and_eventually (eventually_gt_atTop n)).exists
    rw [not_ne_iff] at hn hm
    obtain ⟨kn, hkn⟩ := (sin_pi_mul_eq_zero_iff _).mp hn
    obtain ⟨km, hkm⟩ := (sin_pi_mul_eq_zero_iff _).mp hm
    have hre_eq : ((km - kn : ℤ) : ℝ) = ((m + 5 : ℕ) : ℝ)⁻¹ - ((n + 5 : ℕ) : ℝ)⁻¹ := by
      refine ofReal_inj.mp ?_
      have h1 : ((km - kn : ℤ) : ℂ) = ((m + 5 : ℕ) : ℂ)⁻¹ - ((n + 5 : ℕ) : ℂ)⁻¹ := by
        rw [Int.cast_sub]; dsimp only [seq] at hkm hkn; linear_combination -(hkm - hkn)
      simpa only [ofReal_sub, ofReal_intCast, ofReal_inv, ofReal_natCast] using h1
    have hlt0 : ((km - kn : ℤ) : ℝ) < 0 := by
      rw [hre_eq, sub_lt_zero]
      exact inv_strictAnti₀ (by positivity) (by exact_mod_cast Nat.add_lt_add_right hnm 5)
    have hgt1 : (-1 : ℝ) < ((km - kn : ℤ) : ℝ) := by
      rw [hre_eq]
      have h1 : (0 : ℝ) < ((m + 5 : ℕ) : ℝ)⁻¹ := by positivity
      have h2 : ((n + 5 : ℕ) : ℝ)⁻¹ < 1 :=
        inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n + 5))
      linarith
    have hk0 : km - kn < 0 := by exact_mod_cast hlt0
    have hk1 : -1 < km - kn := by exact_mod_cast hgt1
    omega
  have hlhs_cont : Continuous (fun κ : ℂ ↦ hankelH1 κ z) :=
    (differentiable_hankelH1_order hz0).continuous
  have hrhs_cont :
      Continuous (fun κ : ℂ ↦ starRingEnd ℂ (hankelH2 (starRingEnd ℂ κ) (starRingEnd ℂ z))) :=
    continuous_conj.comp ((differentiable_hankelH2_order hcz0).continuous.comp continuous_conj)
  exact tendsto_nhds_unique (hlhs_cont.continuousAt.tendsto.comp hseq_lim)
    ((hrhs_cont.continuousAt.tendsto.comp hseq_lim).congr'
      (hev_sin.mono fun n hn ↦ (h_nonint (seq n) hn).symm))

/-- **Large-`|z|` right-half-plane asymptotic remainder bound for `Complex.hankelH1`**: for every
complex order `ν : ℂ`, there exists `C ≥ 0` such that for all `z : ℂ` with `0 < z.re` and
`1 ≤ ‖z‖`,
`‖H_ν^{(1)}(z) - (2 / (π z))^{1/2} exp(i (z - π ν / 2 - π / 4))‖ ≤ C e^{-Im z} ‖z‖^{-3/2}`. -/
theorem exists_norm_hankelH1_sub_lead_le (ν : ℂ) :
    ∃ C ≥ (0 : ℝ), ∀ z : ℂ, 0 < z.re → 1 ≤ ‖z‖ →
      ‖hankelH1 ν z -
        ((2 / ((Real.pi : ℂ) * z)) ^ (1 / 2 : ℂ)) *
          exp (I * (z - (Real.pi : ℂ) * ν / 2 - (Real.pi : ℂ) / 4))‖ ≤
        C * Real.exp (-z.im) * ‖z‖ ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C, hC0, hbd⟩ := exists_norm_hankelH2_sub_lead_le (starRingEnd ℂ ν)
  refine ⟨C, hC0, fun z hre hz1 ↦ ?_⟩
  have h1 := hbd (starRingEnd ℂ z) (by simpa using hre) (by simpa using hz1)
  rw [conj_im, norm_conj] at h1
  have hlead_conj : starRingEnd ℂ (((2 / ((Real.pi : ℂ) * starRingEnd ℂ z)) ^ (1 / 2 : ℂ)) *
      exp (-I * (starRingEnd ℂ z - (Real.pi : ℂ) * starRingEnd ℂ ν / 2 - (Real.pi : ℂ) / 4))) =
      ((2 / ((Real.pi : ℂ) * z)) ^ (1 / 2 : ℂ)) *
        exp (I * (z - (Real.pi : ℂ) * ν / 2 - (Real.pi : ℂ) / 4)) := by
    have harg : (2 / ((Real.pi : ℂ) * z)).arg ≠ Real.pi :=
      slitPlane_arg_ne_pi (two_div_pi_mul_mem_slitPlane hre.le (slitPlane_ne_zero (Or.inl hre)))
    rw [map_mul, ← exp_conj]
    congr 1
    · rw [show 2 / ((Real.pi : ℂ) * starRingEnd ℂ z) =
          starRingEnd ℂ (2 / ((Real.pi : ℂ) * z)) by simp [map_ofNat],
        conj_cpow _ _ harg, show starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 by simp [map_ofNat],
        starRingEnd_self_apply]
    · congr 1; simp [map_ofNat]
  rw [hankelH1_eq_conj_hankelH2_of_re_pos ν hre, ← hlead_conj, ← map_sub, norm_conj]
  exact h1

/-- **Large-`|z|` right-half-plane cosine asymptotic remainder bound for `Complex.besselJ`**: for
every complex order `ν : ℂ`, there exists `C ≥ 0` such that for all `z : ℂ` with `0 < z.re` and
`1 ≤ ‖z‖`,
`‖J_ν(z) - (2 / (π z))^{1/2} cos(z - π ν / 2 - π / 4)‖ ≤ C e^{|Im z|} ‖z‖^{-3/2}`. -/
theorem exists_norm_besselJ_sub_cos_le (ν : ℂ) :
    ∃ C ≥ (0 : ℝ), ∀ z : ℂ, 0 < z.re → 1 ≤ ‖z‖ →
      ‖besselJ ν z -
        ((2 / ((Real.pi : ℂ) * z)) ^ (1 / 2 : ℂ)) *
          cos (z - (Real.pi : ℂ) * ν / 2 - (Real.pi : ℂ) / 4)‖ ≤
        C * Real.exp |z.im| * ‖z‖ ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C1, hC1, hbd1⟩ := exists_norm_hankelH1_sub_lead_le ν
  obtain ⟨C2, hC2, hbd2⟩ := exists_norm_hankelH2_sub_lead_le ν
  refine ⟨(C1 + C2) / 2, by positivity, fun z hre hz1 ↦ ?_⟩
  have hz0 : z ≠ 0 := slitPlane_ne_zero (Or.inl hre)
  set ω : ℂ := z - (Real.pi : ℂ) * ν / 2 - (Real.pi : ℂ) / 4
  set s : ℂ := (2 / ((Real.pi : ℂ) * z)) ^ (1 / 2 : ℂ)
  rw [show besselJ ν z - s * cos ω =
      ((hankelH1 ν z - s * exp (I * ω)) + (hankelH2 ν z - s * exp (-I * ω))) / 2 by
    rw [← hankelH1_add_hankelH2_div_two ν hz0, Complex.cos,
      show ω * I = I * ω by ring, show -ω * I = -I * ω by ring]; ring,
    norm_div, Complex.norm_ofNat]
  have he1 : Real.exp (-z.im) ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (neg_le_abs z.im)
  have he2 : Real.exp z.im ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (le_abs_self z.im)
  calc ‖(hankelH1 ν z - s * exp (I * ω)) + (hankelH2 ν z - s * exp (-I * ω))‖ / 2
      ≤ (‖hankelH1 ν z - s * exp (I * ω)‖ + ‖hankelH2 ν z - s * exp (-I * ω)‖) / 2 := by
        gcongr; exact norm_add_le _ _
    _ ≤ (C1 * Real.exp (-z.im) * ‖z‖ ^ (-(3 / 2 : ℝ)) +
          C2 * Real.exp z.im * ‖z‖ ^ (-(3 / 2 : ℝ))) / 2 := by
        gcongr <;> [exact hbd1 z hre hz1; exact hbd2 z hre hz1]
    _ ≤ (C1 * Real.exp |z.im| * ‖z‖ ^ (-(3 / 2 : ℝ)) +
          C2 * Real.exp |z.im| * ‖z‖ ^ (-(3 / 2 : ℝ))) / 2 := by gcongr
    _ = (C1 + C2) / 2 * Real.exp |z.im| * ‖z‖ ^ (-(3 / 2 : ℝ)) := by ring

end Complex
