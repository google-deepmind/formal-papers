/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.ComplexPolylog

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Bose--Einstein Integral Representation of the Polylogarithm

This module develops the Bose--Einstein integral representation of the complex-weight polylogarithm
on the slit plane `ℂ \ [1, ∞)` for `0 < α.re`:

`Complex.boseEinsteinIntegral α z = (Complex.Gamma α)⁻¹ * ∫ t in Ioi 0, t ^ (α - 1) * z / (e^t - z)`

together with its reciprocal-exponential form for `z ≠ 0`, Lebesgue integrability on `(0, ∞)`,
complex differentiation and holomorphy on `(Complex.ofReal '' Set.Ici 1)ᶜ`, coincidence with
`Complex.polylog α z` on the open unit disc `‖z‖ < 1`, Riemann zeta boundary identity
`Complex.polylog α 1 = riemannZeta α` (and `boseEinsteinIntegral α 1 = riemannZeta α`) for
`1 < α.re`, real-axis compatibility, negative-axis sign and divergence to `-∞` as `x → -∞`,
weight-one closed form `-Real.log (1 - x)`, and non-integrability at `α = 1, x = 1`.

## Main declarations

* `Complex.boseEinsteinIntegral`, `Complex.boseEinsteinIntegral_def`,
  `Complex.boseEinsteinIntegral_zero`, `Complex.boseEinsteinIntegral_eq_div_exp_div`:
  Bose--Einstein integral, unfolding, vanishing at `0`, and reciprocal-exponential form.
* `Complex.integrableOn_boseEinsteinKernel`, `Complex.integrableOn_boseEinsteinDerivKernel`,
  `Complex.hasDerivAt_boseEinsteinIntegral`, `Complex.differentiableOn_boseEinsteinIntegral`,
  `Complex.analyticOnNhd_boseEinsteinIntegral`: integrability, parametric differentiation, and
  analyticity on `(Complex.ofReal '' Set.Ici (1 : ℝ))ᶜ`.
* `Complex.polylog_eq_boseEinsteinIntegral`, `Complex.polylog_eq_boseEinsteinIntegral_div`,
  `Complex.polylog_one_eq_riemannZeta_of_re`, `Complex.polylog_one_eq_riemannZeta`,
  `Complex.integrableOn_boseEinsteinKernel_one`,
  `Complex.boseEinsteinIntegral_one_eq_riemannZeta`: coincidence with `Complex.polylog` on
  `‖z‖ < 1` and `riemannZeta` boundary identities for `1 < α.re`.
* `Real.boseEinsteinIntegral`, `Real.boseEinsteinIntegral_def`, `Real.boseEinsteinIntegral_zero`,
  `Real.integrableOn_boseEinsteinKernel`, `Complex.boseEinsteinIntegral_ofReal`,
  `Real.boseEinsteinIntegral_of_neg`, `Real.boseEinsteinIntegral_neg_of_neg`,
  `Real.tendsto_boseEinsteinIntegral_atBot`, `Real.boseEinsteinIntegral_one_eq_neg_log`,
  `Real.boseEinsteinIntegral_one_half`, `Complex.boseEinsteinIntegral_one_half`,
  `Real.boseEinsteinIntegral_one_neg_one`, `Real.not_integrableOn_boseEinsteinKernel_one_one`:
  real Bose--Einstein integral, real-complex bridge, negative-axis behavior, closed form at
  weight `1`, concrete benchmarks, and endpoint non-integrability.

## References

* Marta Pérez-Casany, Ariel Duarte-López, Jordi Valero, *Exploring the Zipf Distribution Through
  the Lens of Mixtures*, arXiv:2511.11530 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Complex

/-! ### Definition and Equivalent Forms -/

/-- The Bose--Einstein integral representation of the polylogarithm:
`Li_α^{BE}(z) = (Complex.Gamma α)⁻¹ * ∫ t in Ioi 0, t ^ (α - 1) * z / (exp t - z)`,
convergent for `0 < α.re` and `z ∉ Complex.ofReal '' Set.Ici 1`, and totalized outside. -/
noncomputable def boseEinsteinIntegral (α z : ℂ) : ℂ :=
  (Complex.Gamma α)⁻¹ *
    ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (α - 1) * z / (Complex.exp (t : ℂ) - z)

/-- Definitional unfolding of `Complex.boseEinsteinIntegral`. -/
theorem boseEinsteinIntegral_def (α z : ℂ) :
    boseEinsteinIntegral α z =
      (Complex.Gamma α)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (α - 1) * z / (Complex.exp (t : ℂ) - z) :=
  rfl

/-- Every complex Bose--Einstein integral vanishes at `z = 0`. -/
@[simp, grind =]
theorem boseEinsteinIntegral_zero (α : ℂ) : boseEinsteinIntegral α 0 = 0 := by
  simp [boseEinsteinIntegral_def]

/-! ### Slit-Plane Geometry and Uniform Domination Helpers -/

private lemma isOpen_compl_ofReal_image_Ici_one :
    IsOpen (Complex.ofReal '' Set.Ici (1 : ℝ))ᶜ := by
  have heq : Complex.ofReal '' Set.Ici (1 : ℝ) =
      (Complex.re ⁻¹' Set.Ici (1 : ℝ)) ∩ (Complex.im ⁻¹' {(0 : ℝ)}) := by
    ext w
    simp only [mem_image, mem_Ici, mem_inter_iff, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨hr, Complex.ofReal_im r⟩
    · rintro ⟨hre, him⟩
      exact ⟨w.re, hre, Complex.ext rfl him.symm⟩
  rw [heq]
  exact ((isClosed_Ici.preimage Complex.continuous_re).inter
    (isClosed_singleton.preimage Complex.continuous_im)).isOpen_compl

private lemma notMem_ofReal_image_Ici_one_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    z ∉ Complex.ofReal '' Set.Ici (1 : ℝ) := by
  rintro ⟨r, hr, rfl⟩
  rw [Set.mem_Ici] at hr
  rw [Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hr)] at hz
  linarith

private lemma exists_ball_exp_sub_lower_bound {z₀ : ℂ}
    (hz₀ : z₀ ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) :
    ∃ δ > 0, ∃ c > 0, ∀ w ∈ Metric.ball z₀ δ, ∀ t : ℝ, 0 ≤ t →
      δ ≤ ‖Complex.exp (t : ℂ) - w‖ ∧ c * Real.exp t ≤ ‖Complex.exp (t : ℂ) - w‖ := by
  let δ : ℝ := if z₀.im ≠ 0 then |z₀.im| / 2 else (1 - z₀.re) / 2
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with him
    · exact half_pos (abs_pos.mpr him)
    · have him0 : z₀.im = 0 := not_not.mp him
      have hlt : z₀.re < 1 := by
        by_contra hge
        exact hz₀ ⟨z₀.re, not_lt.mp hge, Complex.ext rfl him0.symm⟩
      linarith
  let M : ℝ := ‖z₀‖ + δ
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg z₀) hδ_pos
  let c : ℝ := min (1 / 2) (δ / (2 * M))
  have hc_pos : 0 < c := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
  refine ⟨δ, hδ_pos, c, hc_pos, fun w hw t ht ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have hδ_le : δ ≤ ‖Complex.exp (t : ℂ) - w‖ := by
    by_cases him : z₀.im ≠ 0
    · have him_diff : |w.im - z₀.im| < δ := by
        simpa [Complex.sub_im] using (Complex.abs_im_le_norm (w - z₀)).trans_lt hw
      have hw_im : δ ≤ |w.im| := by
        have htri := abs_sub_abs_le_abs_sub z₀.im w.im
        rw [abs_sub_comm] at htri
        have hδ_eq : δ = |z₀.im| / 2 := by dsimp only [δ]; simp [him]
        linarith
      have him_eq : |(Complex.exp (t : ℂ) - w).im| = |w.im| := by
        simp [Complex.sub_im, ← Complex.ofReal_exp]
      exact hw_im.trans (him_eq ▸ Complex.abs_im_le_norm _)
    · have hre_diff : |w.re - z₀.re| < δ := by
        simpa [Complex.sub_re] using (Complex.abs_re_le_norm (w - z₀)).trans_lt hw
      have hw_re : w.re ≤ 1 - δ := by
        have h1 : w.re - z₀.re < δ := (abs_lt.mp hre_diff).2
        have hδ_eq : δ = (1 - z₀.re) / 2 := by dsimp only [δ]; simp [him]
        linarith
      have hexp1 : (1 : ℝ) ≤ Real.exp t := Real.one_le_exp ht
      have hre_ge : δ ≤ (Complex.exp (t : ℂ) - w).re := by
        rw [Complex.sub_re, ← Complex.ofReal_exp, Complex.ofReal_re]
        linarith
      exact hre_ge.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
  refine ⟨hδ_le, ?_⟩
  have hw_norm : ‖w‖ ≤ M := by
    have htri := norm_add_le z₀ (w - z₀)
    have heq : z₀ + (w - z₀) = w := by ring
    rw [heq] at htri
    exact htri.trans (by dsimp only [M]; linarith)
  by_cases hexp : 2 * M ≤ Real.exp t
  · have hc1 : c ≤ 1 / 2 := min_le_left _ _
    have hexp_sub : Real.exp t - ‖w‖ ≤ ‖Complex.exp (t : ℂ) - w‖ := by
      have htri := norm_sub_norm_le (Complex.exp (t : ℂ)) w
      rw [Complex.norm_exp, Complex.ofReal_re] at htri
      exact htri
    calc c * Real.exp t ≤ (1 / 2) * Real.exp t := by gcongr
      _ ≤ Real.exp t - M := by linarith
      _ ≤ Real.exp t - ‖w‖ := by linarith
      _ ≤ ‖Complex.exp (t : ℂ) - w‖ := hexp_sub
  · push Not at hexp
    have hc2 : c ≤ δ / (2 * M) := min_le_right _ _
    calc c * Real.exp t ≤ (δ / (2 * M)) * (2 * M) :=
          mul_le_mul hc2 hexp.le (Real.exp_pos t).le (by positivity)
      _ = δ := by field_simp [hM_pos.ne']
      _ ≤ ‖Complex.exp (t : ℂ) - w‖ := hδ_le

private lemma exp_sub_ne_zero_of_notMem {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    Complex.exp (t : ℂ) - z ≠ 0 := by
  intro h
  have hz_eq : z = Complex.exp (t : ℂ) := (sub_eq_zero.mp h).symm
  exact hz ⟨Real.exp t, Real.one_le_exp ht, by rw [hz_eq, Complex.ofReal_exp]⟩

private lemma boseEinsteinKernel_continuousOn {α w : ℂ}
    (hw : ∀ t : ℝ, 0 < t → Complex.exp (t : ℂ) - w ≠ 0) :
    ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (α - 1) * w / (Complex.exp (t : ℂ) - w))
      (Set.Ioi (0 : ℝ)) := by
  intro t ht
  have ht0 : (t : ℝ) ≠ 0 := ne_of_gt ht
  have hcp : ContinuousAt (fun x : ℝ ↦ (x : ℂ) ^ (α - 1)) t :=
    Complex.continuousAt_ofReal_cpow_const t (α - 1) (Or.inr ht0)
  have hnum : ContinuousAt (fun x : ℝ ↦ (x : ℂ) ^ (α - 1) * w) t := hcp.mul continuousAt_const
  have hden : ContinuousAt (fun x : ℝ ↦ Complex.exp (x : ℂ) - w) t := by fun_prop
  exact (hnum.div hden (hw t ht)).continuousWithinAt

private lemma boseEinsteinDerivKernel_continuousOn {α w : ℂ}
    (hw : ∀ t : ℝ, 0 < t → Complex.exp (t : ℂ) - w ≠ 0) :
    ContinuousOn
      (fun t : ℝ ↦ (t : ℂ) ^ (α - 1) * Complex.exp (t : ℂ) / (Complex.exp (t : ℂ) - w) ^ 2)
      (Set.Ioi (0 : ℝ)) := by
  intro t ht
  have ht0 : (t : ℝ) ≠ 0 := ne_of_gt ht
  have hcp : ContinuousAt (fun x : ℝ ↦ (x : ℂ) ^ (α - 1)) t :=
    Complex.continuousAt_ofReal_cpow_const t (α - 1) (Or.inr ht0)
  have hnum : ContinuousAt (fun x : ℝ ↦ (x : ℂ) ^ (α - 1) * Complex.exp (x : ℂ)) t :=
    hcp.mul (by fun_prop)
  have hden : ContinuousAt (fun x : ℝ ↦ (Complex.exp (x : ℂ) - w) ^ 2) t := by fun_prop
  exact (hnum.div hden (pow_ne_zero 2 (hw t ht))).continuousWithinAt

/-! ### Integrability, Equivalent Forms, and Analyticity -/

/-- For `0 < α.re` and `z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)`, the Bose--Einstein kernel
`t ↦ t ^ (α - 1) * z / (Complex.exp t - z)` is Lebesgue integrable on `(0, ∞)`. -/
theorem integrableOn_boseEinsteinKernel {α z : ℂ} (hα : 0 < α.re)
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (α - 1) * z / (Complex.exp (t : ℂ) - z))
      (Set.Ioi (0 : ℝ)) := by
  obtain ⟨δ, hδ, c, hc, hbound⟩ := exists_ball_exp_sub_lower_bound hz
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ (t : ℂ) ^ (α - 1) * z / (Complex.exp (t : ℂ) - z))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (boseEinsteinKernel_continuousOn fun t ht ↦
      exp_sub_ne_zero_of_notMem hz ht.le).aestronglyMeasurable measurableSet_Ioi
  have hdom : IntegrableOn (fun t : ℝ ↦ (‖z‖ / c) * (t ^ (α.re - 1) * Real.exp (-(1 * t))))
      (Set.Ioi (0 : ℝ)) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hα zero_lt_one).const_mul (‖z‖ / c)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Set.mem_Ioi] at ht
  have hlow := (hbound z (Metric.mem_ball_self hδ) t ht.le).2
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
    Complex.one_re]
  calc t ^ (α.re - 1) * ‖z‖ / ‖Complex.exp (t : ℂ) - z‖
      ≤ t ^ (α.re - 1) * ‖z‖ / (c * Real.exp t) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hc hexp_pos) hlow
    _ = (‖z‖ / c) * (t ^ (α.re - 1) * Real.exp (-(1 * t))) := by
        rw [one_mul, Real.exp_neg]; ring

/-- For `0 < α.re`, `z ≠ 0`, and `z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)`, the Bose--Einstein
integral admits the reciprocal-exponential form
`(Complex.Gamma α)⁻¹ * ∫ t in Ioi 0, t ^ (α - 1) / (exp t / z - 1)`. -/
theorem boseEinsteinIntegral_eq_div_exp_div {α z : ℂ} (hα : 0 < α.re) (hz0 : z ≠ 0)
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) :
    boseEinsteinIntegral α z =
      (Complex.Gamma α)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (α - 1) / (Complex.exp (t : ℂ) / z - 1) := by
  have h1 : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (α - 1) * z / (Complex.exp (t : ℂ) - z))
      (Set.Ioi (0 : ℝ)) := integrableOn_boseEinsteinKernel hα hz
  have hker : ∀ t ∈ Set.Ioi (0 : ℝ),
      (t : ℂ) ^ (α - 1) * z / (Complex.exp (t : ℂ) - z) =
        (t : ℂ) ^ (α - 1) / (Complex.exp (t : ℂ) / z - 1) := by
    intro t ht
    have hne : Complex.exp (t : ℂ) - z ≠ 0 := exp_sub_ne_zero_of_notMem hz (Set.mem_Ioi.mp ht).le
    have hdiv : Complex.exp (t : ℂ) / z - 1 ≠ 0 := by
      intro h
      apply hne
      have h1 : Complex.exp (t : ℂ) / z = 1 := sub_eq_zero.mp h
      have h2 : Complex.exp (t : ℂ) = z := by simpa [div_eq_iff hz0] using h1
      exact sub_eq_zero.mpr h2
    field_simp [hz0, hne, hdiv]
  have h2 : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (α - 1) / (Complex.exp (t : ℂ) / z - 1))
      (Set.Ioi (0 : ℝ)) :=
    h1.congr_fun hker measurableSet_Ioi
  rw [← sub_eq_zero, boseEinsteinIntegral_def, ← mul_sub, ← integral_sub h1 h2]
  have hzero : ∫ t in Set.Ioi (0 : ℝ),
      ((t : ℂ) ^ (α - 1) * z / (Complex.exp (t : ℂ) - z) -
        (t : ℂ) ^ (α - 1) / (Complex.exp (t : ℂ) / z - 1)) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ sub_eq_zero.mpr (hker t ht))]
    simp
  rw [hzero, mul_zero]

private lemma hasDerivAt_boseEinsteinIntegral_aux {α z₀ : ℂ} (hα : 0 < α.re)
    (hz₀ : z₀ ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) :
    IntegrableOn
      (fun t : ℝ ↦
        (t : ℂ) ^ (α - 1) * Complex.exp (t : ℂ) / (Complex.exp (t : ℂ) - z₀) ^ 2)
      (Set.Ioi (0 : ℝ)) ∧
      HasDerivAt (boseEinsteinIntegral α)
        ((Complex.Gamma α)⁻¹ *
          ∫ t in Set.Ioi (0 : ℝ),
            (t : ℂ) ^ (α - 1) * Complex.exp (t : ℂ) / (Complex.exp (t : ℂ) - z₀) ^ 2) z₀ := by
  obtain ⟨δ, hδ, c, hc, hbound⟩ := exists_ball_exp_sub_lower_bound hz₀
  let F : ℂ → ℝ → ℂ := fun w t ↦ (t : ℂ) ^ (α - 1) * w / (Complex.exp (t : ℂ) - w)
  let F' : ℂ → ℝ → ℂ := fun w t ↦
    (t : ℂ) ^ (α - 1) * Complex.exp (t : ℂ) / (Complex.exp (t : ℂ) - w) ^ 2
  have hball : Metric.ball z₀ δ ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hδ
  have hne_ball : ∀ w ∈ Metric.ball z₀ δ, ∀ t : ℝ, 0 ≤ t → Complex.exp (t : ℂ) - w ≠ 0 := by
    intro w hw t ht hzero
    have h1 := (hbound w hw t ht).1
    rw [hzero, norm_zero] at h1
    linarith
  have hF_meas : ∀ᶠ w in 𝓝 z₀, AEStronglyMeasurable (F w) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    filter_upwards [hball] with w hw
    exact (boseEinsteinKernel_continuousOn fun t ht ↦ hne_ball w hw t ht.le).aestronglyMeasurable
      measurableSet_Ioi
  have hF_int : Integrable (F z₀) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    integrableOn_boseEinsteinKernel hα hz₀
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (boseEinsteinDerivKernel_continuousOn fun t ht ↦
      exp_sub_ne_zero_of_notMem hz₀ ht.le).aestronglyMeasurable measurableSet_Ioi
  have hdom_int : Integrable (fun t : ℝ ↦ (c ^ 2)⁻¹ * (t ^ (α.re - 1) * Real.exp (-(1 * t))))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hα zero_lt_one).const_mul (c ^ 2)⁻¹
  have h_le : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ w ∈ Metric.ball z₀ δ,
      ‖F' w t‖ ≤ (c ^ 2)⁻¹ * (t ^ (α.re - 1) * Real.exp (-(1 * t))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
    rw [Set.mem_Ioi] at ht
    have hlow := (hbound w hw t ht.le).2
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    have hsq : (c * Real.exp t) ^ 2 ≤ ‖Complex.exp (t : ℂ) - w‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlow 2
    dsimp only [F']
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
      Complex.one_re, Complex.norm_exp, Complex.ofReal_re, norm_pow]
    calc t ^ (α.re - 1) * Real.exp t / ‖Complex.exp (t : ℂ) - w‖ ^ 2
        ≤ t ^ (α.re - 1) * Real.exp t / (c * Real.exp t) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
      _ = (c ^ 2)⁻¹ * (t ^ (α.re - 1) * Real.exp (-(1 * t))) := by
          rw [one_mul, Real.exp_neg, mul_pow, pow_two (Real.exp t)]
          field_simp [hc.ne', hexp_pos.ne']
  have hderiv : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ w ∈ Metric.ball z₀ δ,
      HasDerivAt (fun u : ℂ ↦ F u t) (F' w t) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
    have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
    have hne : Complex.exp (t : ℂ) - w ≠ 0 := hne_ball w hw t ht0
    have hden : HasDerivAt (fun u : ℂ ↦ Complex.exp (t : ℂ) - u) (-1) w :=
      (hasDerivAt_id w).const_sub (Complex.exp (t : ℂ))
    have hq : HasDerivAt (fun u : ℂ ↦ u / (Complex.exp (t : ℂ) - u))
        ((1 * (Complex.exp (t : ℂ) - w) - w * (-1)) / (Complex.exp (t : ℂ) - w) ^ 2) w :=
      (hasDerivAt_id w).div hden hne
    have hmul : HasDerivAt (fun u : ℂ ↦ (t : ℂ) ^ (α - 1) * (u / (Complex.exp (t : ℂ) - u)))
        ((t : ℂ) ^ (α - 1) *
          ((1 * (Complex.exp (t : ℂ) - w) - w * (-1)) / (Complex.exp (t : ℂ) - w) ^ 2)) w :=
      hq.const_mul ((t : ℂ) ^ (α - 1))
    convert hmul using 1
    · funext u
      dsimp only [F]
      ring
    · dsimp only [F']
      ring
  obtain ⟨hF'_int, hI⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hF_meas hF_int
    hF'_meas h_le hdom_int hderiv
  refine ⟨hF'_int, ?_⟩
  have hfun : boseEinsteinIntegral α =
      fun w ↦ (Complex.Gamma α)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), F w t :=
    funext (boseEinsteinIntegral_def α)
  rw [hfun]
  exact hI.const_mul (Complex.Gamma α)⁻¹

/-- For `0 < α.re` and `z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)`, the differentiated Bose--Einstein
kernel `t ↦ t ^ (α - 1) * Complex.exp t / (Complex.exp t - z) ^ 2` is Lebesgue integrable on
`(0, ∞)`. -/
theorem integrableOn_boseEinsteinDerivKernel {α z : ℂ} (hα : 0 < α.re)
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) :
    IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (α - 1) * Complex.exp (t : ℂ) / (Complex.exp (t : ℂ) - z) ^ 2)
      (Set.Ioi (0 : ℝ)) :=
  (hasDerivAt_boseEinsteinIntegral_aux hα hz).1

/-- Complex derivative of `Complex.boseEinsteinIntegral α` on `(Complex.ofReal '' Set.Ici 1)ᶜ`
when `0 < α.re`. -/
theorem hasDerivAt_boseEinsteinIntegral {α z : ℂ} (hα : 0 < α.re)
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) :
    HasDerivAt (boseEinsteinIntegral α)
      ((Complex.Gamma α)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ),
          (t : ℂ) ^ (α - 1) * Complex.exp (t : ℂ) / (Complex.exp (t : ℂ) - z) ^ 2) z :=
  (hasDerivAt_boseEinsteinIntegral_aux hα hz).2

/-- For `0 < α.re`, `Complex.boseEinsteinIntegral α` is complex differentiable on the slit plane
`(Complex.ofReal '' Set.Ici (1 : ℝ))ᶜ`. -/
theorem differentiableOn_boseEinsteinIntegral {α : ℂ} (hα : 0 < α.re) :
    DifferentiableOn ℂ (boseEinsteinIntegral α) (Complex.ofReal '' Set.Ici (1 : ℝ))ᶜ :=
  fun _ hz ↦ (hasDerivAt_boseEinsteinIntegral hα hz).differentiableAt.differentiableWithinAt

/-- For `0 < α.re`, `Complex.boseEinsteinIntegral α` is complex analytic on the slit plane
`(Complex.ofReal '' Set.Ici (1 : ℝ))ᶜ`. -/
theorem analyticOnNhd_boseEinsteinIntegral {α : ℂ} (hα : 0 < α.re) :
    AnalyticOnNhd ℂ (boseEinsteinIntegral α) (Complex.ofReal '' Set.Ici (1 : ℝ))ᶜ :=
  (differentiableOn_boseEinsteinIntegral hα).analyticOnNhd isOpen_compl_ofReal_image_Ici_one

/-! ### Coincidence with `Complex.polylog` and `riemannZeta` Boundary Identity -/

private lemma inv_nat_add_one_cpow_eq {n : ℕ} (α : ℂ) :
    (1 / ((n + 1 : ℝ) : ℂ)) ^ α = ((n + 1 : ℂ) ^ α)⁻¹ := by
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hn_ne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  have hinv_pos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hinv_ne : (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hinv_pos.ne'
  have hlog : (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [one_div, ← Complex.ofReal_inv, Complex.cpow_def_of_ne_zero hinv_ne,
    Complex.cpow_def_of_ne_zero hn_ne, ← Complex.ofReal_log hinv_pos.le, Real.log_inv,
    hlog, ← Complex.ofReal_log hn_pos.le, Complex.ofReal_neg, neg_mul, Complex.exp_neg]

private lemma integral_boseEinstein_series_term {α : ℂ} (hα : 0 < α.re) (z : ℂ) (n : ℕ) :
    IntegrableOn
        (fun t : ℝ ↦
          z ^ (n + 1) * ((t : ℂ) ^ (α - 1) * Complex.exp (-(((n + 1 : ℝ) : ℂ) * (t : ℂ)))))
        (Set.Ioi (0 : ℝ)) ∧
      ∫ t in Set.Ioi (0 : ℝ),
        ‖z ^ (n + 1) * ((t : ℂ) ^ (α - 1) * Complex.exp (-(((n + 1 : ℝ) : ℂ) * (t : ℂ))))‖ =
          Real.Gamma α.re * ‖z ^ (n + 1) / ((n + 1 : ℂ) ^ α)‖ ∧
      ∫ t in Set.Ioi (0 : ℝ),
        z ^ (n + 1) * ((t : ℂ) ^ (α - 1) * Complex.exp (-(((n + 1 : ℝ) : ℂ) * (t : ℂ)))) =
          Complex.Gamma α * (z ^ (n + 1) / ((n + 1 : ℂ) ^ α)) := by
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦
        z ^ (n + 1) * ((t : ℂ) ^ (α - 1) * Complex.exp (-(((n + 1 : ℝ) : ℂ) * (t : ℂ)))))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    have hcp : ContinuousAt (fun x : ℝ ↦ (x : ℂ) ^ (α - 1)) t :=
      Complex.continuousAt_ofReal_cpow_const t (α - 1) (Or.inr (ne_of_gt ht))
    exact (continuousAt_const.mul (hcp.mul (by fun_prop))).continuousWithinAt
  have hnorm_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖z ^ (n + 1) * ((t : ℂ) ^ (α - 1) * Complex.exp (-(((n + 1 : ℝ) : ℂ) * (t : ℂ))))‖ =
        ‖z‖ ^ (n + 1) * (t ^ (α.re - 1) * Real.exp (-((n + 1 : ℝ) * t))) := by
    intro t ht
    rw [Set.mem_Ioi] at ht
    rw [norm_mul, norm_pow, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht,
      Complex.sub_re, Complex.one_re, Complex.norm_exp,
      show (-(((n + 1 : ℝ) : ℂ) * (t : ℂ))).re = -((n + 1 : ℝ) * t) by simp]
  have hbase_int : IntegrableOn
      (fun t : ℝ ↦ ‖z‖ ^ (n + 1) * (t ^ (α.re - 1) * Real.exp (-((n + 1 : ℝ) * t))))
      (Set.Ioi (0 : ℝ)) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hα hn_pos).const_mul (‖z‖ ^ (n + 1))
  have hint : IntegrableOn
      (fun t : ℝ ↦
        z ^ (n + 1) * ((t : ℂ) ^ (α - 1) * Complex.exp (-(((n + 1 : ℝ) : ℂ) * (t : ℂ)))))
      (Set.Ioi (0 : ℝ)) := by
    refine hbase_int.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [hnorm_eq t ht]
  refine ⟨hint, ?_, ?_⟩
  · rw [setIntegral_congr_fun measurableSet_Ioi hnorm_eq, integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi hα hn_pos, one_div, Real.inv_rpow hn_pos.le,
      norm_div, norm_pow, show ((n + 1 : ℂ)) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
    ring
  · rw [integral_const_mul, Complex.integral_cpow_mul_exp_neg_mul_Ioi hα hn_pos,
      inv_nat_add_one_cpow_eq α, div_eq_mul_inv]
    ring

private lemma integral_boseEinsteinKernel_eq_integral_tsum {α z : ℂ} (hz : ‖z‖ ≤ 1)
    (hz_ne : ∀ t : ℝ, 0 < t → Complex.exp (t : ℂ) - z ≠ 0) :
    ∫ t in Set.Ioi (0 : ℝ),
        ∑' n : ℕ,
          z ^ (n + 1) * ((t : ℂ) ^ (α - 1) * Complex.exp (-(((n + 1 : ℝ) : ℂ) * (t : ℂ)))) =
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (α - 1) * z / (Complex.exp (t : ℂ) - z) := by
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [Set.mem_Ioi] at ht
  let w : ℂ := z * Complex.exp (-(t : ℂ))
  have hw_norm : ‖w‖ < 1 := by
    rw [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
    have hexp_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
    calc ‖z‖ * Real.exp (-t) ≤ 1 * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le
      _ < 1 := by linarith
  have hgeom := (hasSum_geometric_of_norm_lt_one hw_norm).mul_left ((t : ℂ) ^ (α - 1) * w)
  have hterm : ∀ n : ℕ, ((t : ℂ) ^ (α - 1) * w) * w ^ n =
      z ^ (n + 1) * ((t : ℂ) ^ (α - 1) * Complex.exp (-(((n + 1 : ℝ) : ℂ) * (t : ℂ)))) := by
    intro n
    dsimp only [w]
    rw [mul_pow, ← exp_natCast_mul]
    have hexp_mul : ((n : ℂ) * -(t : ℂ) + -(t : ℂ)) = -(((n + 1 : ℝ) : ℂ) * (t : ℂ)) := by
      push_cast; ring
    calc (t : ℂ) ^ (α - 1) * (z * Complex.exp (-(t : ℂ))) *
          (z ^ n * Complex.exp ((n : ℂ) * -(t : ℂ)))
        = z ^ (n + 1) * ((t : ℂ) ^ (α - 1) *
            (Complex.exp ((n : ℂ) * -(t : ℂ)) * Complex.exp (-(t : ℂ)))) := by
            rw [pow_succ']; ring
      _ = z ^ (n + 1) *
            ((t : ℂ) ^ (α - 1) * Complex.exp (-(((n + 1 : ℝ) : ℂ) * (t : ℂ)))) := by
            rw [← Complex.exp_add, hexp_mul]
  have hval : (t : ℂ) ^ (α - 1) * w * (1 - w)⁻¹ =
      (t : ℂ) ^ (α - 1) * z / (Complex.exp (t : ℂ) - z) := by
    have hexp_ne : Complex.exp (t : ℂ) ≠ 0 := Complex.exp_ne_zero _
    have hsub_ne : Complex.exp (t : ℂ) - z ≠ 0 := hz_ne t ht
    have h1w_ne : 1 - w ≠ 0 := by
      intro h
      have hw1 : w = 1 := (sub_eq_zero.mp h).symm
      rw [hw1, norm_one] at hw_norm
      exact lt_irrefl _ hw_norm
    dsimp only [w]
    rw [Complex.exp_neg]
    field_simp [hexp_ne, hsub_ne, h1w_ne]
  rw [hval] at hgeom
  exact (hgeom.congr_fun fun n ↦ (hterm n).symm).tsum_eq

/-- On the open unit disc `‖z‖ < 1`, when `0 < α.re`, the complex-weight polylogarithm agrees
with the Bose--Einstein integral `Complex.boseEinsteinIntegral α z`. -/
theorem polylog_eq_boseEinsteinIntegral {α z : ℂ} (hα : 0 < α.re) (hz : ‖z‖ < 1) :
    polylog α z = boseEinsteinIntegral α z := by
  let F : ℕ → ℝ → ℂ := fun n t ↦
    z ^ (n + 1) * ((t : ℂ) ^ (α - 1) * Complex.exp (-(((n + 1 : ℝ) : ℂ) * (t : ℂ))))
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    fun n ↦ (integral_boseEinstein_series_term hα z n).1
  have hF_norm_sum : Summable fun n : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖ := by
    have heq : (fun n : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖) =
        fun n : ℕ ↦ Real.Gamma α.re * ‖z ^ (n + 1) / ((n + 1 : ℂ) ^ α)‖ :=
      funext fun n ↦ (integral_boseEinstein_series_term hα z n).2.1
    rw [heq]
    exact (summable_norm_polylog_term α hz).mul_left (Real.Gamma α.re)
  have hsum_int := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_norm_sum
  have h_tsum := integral_boseEinsteinKernel_eq_integral_tsum (α := α) hz.le
    fun t ht ↦ exp_sub_ne_zero_of_notMem (notMem_ofReal_image_Ici_one_of_norm_lt_one hz) ht.le
  rw [h_tsum] at hsum_int
  have hΓ_ne : Complex.Gamma α ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hα
  have hsum_scaled := hsum_int.mul_left (Complex.Gamma α)⁻¹
  have hterm_scaled : ∀ n : ℕ,
      (Complex.Gamma α)⁻¹ * (∫ t in Set.Ioi (0 : ℝ), F n t) =
        z ^ (n + 1) / ((n + 1 : ℂ) ^ α) := by
    intro n
    rw [(integral_boseEinstein_series_term hα z n).2.2, inv_mul_cancel_left₀ hΓ_ne]
  have hsum_final := hsum_scaled.congr_fun fun n ↦ (hterm_scaled n).symm
  rw [← boseEinsteinIntegral_def] at hsum_final
  exact (hasSum_polylog α hz).unique hsum_final

/-- On the punctured open unit disc `0 < ‖z‖ < 1`, when `0 < α.re`, the complex-weight
polylogarithm equals `(Complex.Gamma α)⁻¹ * ∫ t in Ioi 0, t ^ (α - 1) / (exp t / z - 1)`. -/
theorem polylog_eq_boseEinsteinIntegral_div {α z : ℂ} (hα : 0 < α.re) (hz : ‖z‖ < 1)
    (hz0 : z ≠ 0) :
    polylog α z =
      (Complex.Gamma α)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (α - 1) / (Complex.exp (t : ℂ) / z - 1) := by
  rw [polylog_eq_boseEinsteinIntegral hα hz,
    boseEinsteinIntegral_eq_div_exp_div hα hz0 (notMem_ofReal_image_Ici_one_of_norm_lt_one hz)]

/-- For `1 < α.re`, `Complex.polylog α 1` equals the Riemann zeta function `riemannZeta α`. -/
theorem polylog_one_eq_riemannZeta_of_re {α : ℂ} (hα : 1 < α.re) :
    polylog α 1 = riemannZeta α := by
  rw [polylog_def, zeta_eq_tsum_one_div_nat_add_one_cpow hα]
  simp

/-- For real `α > 1`, `Complex.polylog (α : ℂ) 1 = riemannZeta (α : ℂ)`. -/
theorem polylog_one_eq_riemannZeta {α : ℝ} (hα : 1 < α) :
    polylog (α : ℂ) 1 = riemannZeta (α : ℂ) :=
  polylog_one_eq_riemannZeta_of_re (by simpa using hα)

private lemma exp_sub_one_ne_zero_of_pos {t : ℝ} (ht : 0 < t) :
    Complex.exp (t : ℂ) - 1 ≠ 0 := by
  intro h
  have h1 : Real.exp t = 1 :=
    sub_eq_zero.mp (by simpa [← Complex.ofReal_exp] using congrArg Complex.re h)
  exact (Real.one_lt_exp_iff.mpr ht).ne' h1

/-- For `1 < α.re`, the boundary Bose--Einstein kernel `t ↦ t ^ (α - 1) * 1 / (exp t - 1)` is
Lebesgue integrable on `(0, ∞)`. -/
theorem integrableOn_boseEinsteinKernel_one {α : ℂ} (hα : 1 < α.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (α - 1) * 1 / (Complex.exp (t : ℂ) - 1))
      (Set.Ioi (0 : ℝ)) := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ (t : ℂ) ^ (α - 1) * 1 / (Complex.exp (t : ℂ) - 1))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (boseEinsteinKernel_continuousOn fun _ ht ↦ exp_sub_one_ne_zero_of_pos ht).aestronglyMeasurable
      measurableSet_Ioi
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hpow : IntegrableOn (fun t : ℝ ↦ t ^ (α.re - 2)) (Set.Ioc (0 : ℝ) 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α.re - 2)).1
    refine hpow.mono' (hmeas.mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    have hexp_ge : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
    rw [norm_div, mul_one, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re,
      Complex.one_re, show Complex.exp (t : ℂ) - 1 = ((Real.exp t - 1 : ℝ) : ℂ) by
        rw [Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_one],
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    calc t ^ (α.re - 1) / (Real.exp t - 1)
        ≤ t ^ (α.re - 1) / t := div_le_div_of_nonneg_left (by positivity) ht0 hexp_ge
      _ = t ^ (α.re - 2) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one t, ← Real.rpow_add ht0]
          congr 1; ring
  · have hc_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have hdom : IntegrableOn
        (fun t : ℝ ↦ (1 - Real.exp (-1))⁻¹ * (t ^ (α.re - 1) * Real.exp (-(1 * t))))
        (Set.Ioi (1 : ℝ)) :=
      ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < α.re) zero_lt_one).mono_set
        (Set.Ioi_subset_Ioi zero_le_one)).const_mul (1 - Real.exp (-1))⁻¹
    refine hdom.mono'
      (hmeas.mono_measure (Measure.restrict_mono (Set.Ioi_subset_Ioi zero_le_one) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hexp_neg : Real.exp (-t) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have hmul : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hexp_low : (1 - Real.exp (-1)) * Real.exp t ≤ Real.exp t - 1 := by
      nlinarith [Real.exp_pos t]
    rw [norm_div, mul_one, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re,
      Complex.one_re, show Complex.exp (t : ℂ) - 1 = ((Real.exp t - 1 : ℝ) : ℂ) by
        rw [Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_one],
      Complex.norm_real, Real.norm_of_nonneg (by nlinarith [Real.exp_pos t])]
    calc t ^ (α.re - 1) / (Real.exp t - 1)
        ≤ t ^ (α.re - 1) / ((1 - Real.exp (-1)) * Real.exp t) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hc_pos (Real.exp_pos t)) hexp_low
      _ = (1 - Real.exp (-1))⁻¹ * (t ^ (α.re - 1) * Real.exp (-(1 * t))) := by
          rw [one_mul, Real.exp_neg t, div_eq_mul_inv, mul_inv]
          ring

/-- For `1 < α.re`, the Bose--Einstein integral at `z = 1` converges and evaluates to
`riemannZeta α`. -/
theorem boseEinsteinIntegral_one_eq_riemannZeta {α : ℂ} (hα : 1 < α.re) :
    boseEinsteinIntegral α 1 = riemannZeta α := by
  have hα_pos : 0 < α.re := zero_lt_one.trans hα
  let F : ℕ → ℝ → ℂ := fun n t ↦
    (1 : ℂ) ^ (n + 1) * ((t : ℂ) ^ (α - 1) * Complex.exp (-(((n + 1 : ℝ) : ℂ) * (t : ℂ))))
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    fun n ↦ (integral_boseEinstein_series_term hα_pos 1 n).1
  have hF_norm_sum : Summable fun n : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖ := by
    have heq : (fun n : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖) =
        fun n : ℕ ↦ Real.Gamma α.re * (1 / (n + 1 : ℝ) ^ α.re) := by
      funext n
      rw [(integral_boseEinstein_series_term hα_pos 1 n).2.1, norm_div, norm_pow, norm_one,
        one_pow, show ((n + 1 : ℂ)) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    rw [heq]
    have hb : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ α.re := by
      simpa [one_div] using Real.summable_nat_rpow_inv.2 hα
    have hs : Summable fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ) ^ α.re := by
      simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hb
    exact hs.mul_left (Real.Gamma α.re)
  have hsum_int := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_norm_sum
  have h_tsum := integral_boseEinsteinKernel_eq_integral_tsum (α := α) (z := 1) (by simp)
    fun _ ht ↦ exp_sub_one_ne_zero_of_pos ht
  rw [h_tsum] at hsum_int
  have hΓ_ne : Complex.Gamma α ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hα_pos
  have hsum_scaled := hsum_int.mul_left (Complex.Gamma α)⁻¹
  have hterm_scaled : ∀ n : ℕ,
      (Complex.Gamma α)⁻¹ * (∫ t in Set.Ioi (0 : ℝ), F n t) = 1 / ((n + 1 : ℂ) ^ α) := by
    intro n
    rw [(integral_boseEinstein_series_term hα_pos 1 n).2.2, inv_mul_cancel_left₀ hΓ_ne, one_pow]
  have hsum_final := hsum_scaled.congr_fun fun n ↦ (hterm_scaled n).symm
  rw [← boseEinsteinIntegral_def] at hsum_final
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hα]
  exact hsum_final.tsum_eq.symm

end Complex

namespace Real

/-! ### Real Bose--Einstein Integral, Negative-Axis Behavior, and Closed Forms -/

/-- The real Bose--Einstein integral representation of the polylogarithm:
`Real.boseEinsteinIntegral α x = (Real.Gamma α)⁻¹ * ∫ t in Ioi 0, t ^ (α - 1) * x / (exp t - x)`,
convergent for `0 < α` and `x < 1`, and totalized outside. -/
noncomputable def boseEinsteinIntegral (α x : ℝ) : ℝ :=
  (Real.Gamma α)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), t ^ (α - 1) * x / (Real.exp t - x)

/-- Definitional unfolding of `Real.boseEinsteinIntegral`. -/
theorem boseEinsteinIntegral_def (α x : ℝ) :
    boseEinsteinIntegral α x =
      (Real.Gamma α)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), t ^ (α - 1) * x / (Real.exp t - x) :=
  rfl

/-- Every real Bose--Einstein integral vanishes at `x = 0`. -/
@[simp, grind =]
theorem boseEinsteinIntegral_zero (α : ℝ) : boseEinsteinIntegral α 0 = 0 := by
  simp [boseEinsteinIntegral_def]

private lemma ofReal_boseEinsteinKernel {α x t : ℝ} (ht : 0 < t) :
    ((t ^ (α - 1) * x / (Real.exp t - x) : ℝ) : ℂ) =
      (t : ℂ) ^ ((α : ℂ) - 1) * (x : ℂ) / (Complex.exp (t : ℂ) - (x : ℂ)) := by
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_exp,
    Complex.ofReal_cpow ht.le]
  push_cast
  rfl

private lemma ofReal_notMem_Ici_one_of_lt {x : ℝ} (hx : x < 1) :
    (x : ℂ) ∉ Complex.ofReal '' Set.Ici (1 : ℝ) := by
  rintro ⟨r, hr, h⟩
  rw [Set.mem_Ici] at hr
  have hrx : r = x := Complex.ofReal_injective h
  linarith

/-- For `0 < α` and `x < 1`, the real Bose--Einstein kernel `t ↦ t ^ (α - 1) * x / (exp t - x)`
is Lebesgue integrable on `(0, ∞)`. -/
theorem integrableOn_boseEinsteinKernel {α x : ℝ} (hα : 0 < α) (hx : x < 1) :
    IntegrableOn (fun t : ℝ ↦ t ^ (α - 1) * x / (Real.exp t - x)) (Set.Ioi (0 : ℝ)) := by
  have hc := Complex.integrableOn_boseEinsteinKernel (α := (α : ℂ)) (z := (x : ℂ))
    (by simpa using hα) (ofReal_notMem_Ici_one_of_lt hx)
  have hre : IntegrableOn
      (fun t : ℝ ↦ ((t : ℂ) ^ ((α : ℂ) - 1) * (x : ℂ) / (Complex.exp (t : ℂ) - (x : ℂ))).re)
      (Set.Ioi (0 : ℝ)) :=
    Complex.reCLM.integrable_comp hc
  refine hre.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [← ofReal_boseEinsteinKernel (Set.mem_Ioi.mp ht), Complex.ofReal_re]

end Real

namespace Complex

/-- For `0 < α` and `x < 1`, `Complex.boseEinsteinIntegral` at real parameters equals the cast of
`Real.boseEinsteinIntegral α x`. -/
theorem boseEinsteinIntegral_ofReal {α x : ℝ} (hα : 0 < α) (hx : x < 1) :
    boseEinsteinIntegral (α : ℂ) (x : ℂ) = (Real.boseEinsteinIntegral α x : ℂ) := by
  rw [boseEinsteinIntegral_def, Real.boseEinsteinIntegral_def, Complex.Gamma_ofReal,
    Complex.ofReal_mul, Complex.ofReal_inv]
  congr 1
  have hcomm := Complex.ofRealCLM.integral_comp_comm (Real.integrableOn_boseEinsteinKernel hα hx)
  simp only [Complex.ofRealCLM_apply] at hcomm
  rw [← hcomm]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  exact (Real.ofReal_boseEinsteinKernel (Set.mem_Ioi.mp ht)).symm

end Complex

namespace Real

private lemma boseEinsteinKernel_neg_eq {α x t : ℝ} (hx : x < 0) :
    t ^ (α - 1) * x / (Real.exp t - x) = -(t ^ (α - 1) / (Real.exp t / (-x) + 1)) := by
  have hnx : 0 < -x := neg_pos.mpr hx
  have hden1 : 0 < Real.exp t - x := by linarith [Real.exp_pos t]
  have hden2 : 0 < Real.exp t / (-x) + 1 := by positivity
  rw [← neg_div, div_eq_div_iff hden1.ne' hden2.ne']
  have hmul : Real.exp t / (-x) * (-x) = Real.exp t := div_mul_cancel₀ _ hnx.ne'
  calc t ^ (α - 1) * x * (Real.exp t / (-x) + 1)
      = -(t ^ (α - 1) * (Real.exp t / (-x) * (-x)) + t ^ (α - 1) * (-x)) := by ring
    _ = -(t ^ (α - 1)) * (Real.exp t - x) := by rw [hmul]; ring

private lemma integrableOn_boseEinsteinKernel_neg {α x : ℝ} (hα : 0 < α) (hx : x < 0) :
    IntegrableOn (fun t : ℝ ↦ t ^ (α - 1) / (Real.exp t / (-x) + 1)) (Set.Ioi (0 : ℝ)) := by
  have hint := (integrableOn_boseEinsteinKernel hα (by linarith : x < 1)).neg
  refine hint.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only [Pi.neg_apply]
  rw [boseEinsteinKernel_neg_eq hx, neg_neg]

/-- For `0 < α` and `x < 0`, `Real.boseEinsteinIntegral α x` equals
`-((Real.Gamma α)⁻¹ * ∫ t in Ioi 0, t ^ (α - 1) / (exp t / (-x) + 1))`. -/
theorem boseEinsteinIntegral_of_neg {α x : ℝ} (hα : 0 < α) (hx : x < 0) :
    boseEinsteinIntegral α x =
      -((Real.Gamma α)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), t ^ (α - 1) / (Real.exp t / (-x) + 1)) := by
  have h1 := integrableOn_boseEinsteinKernel hα (by linarith : x < 1)
  have h2 := integrableOn_boseEinsteinKernel_neg hα hx
  rw [← add_eq_zero_iff_eq_neg, boseEinsteinIntegral_def, ← mul_add, ← integral_add h1 h2]
  have hzero : ∫ t in Set.Ioi (0 : ℝ),
      (t ^ (α - 1) * x / (Real.exp t - x) + t ^ (α - 1) / (Real.exp t / (-x) + 1)) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [boseEinsteinKernel_neg_eq hx, neg_add_cancel]]
    simp
  rw [hzero, mul_zero]

/-- For `0 < α` and `x < 0`, `Real.boseEinsteinIntegral α x < 0`. -/
theorem boseEinsteinIntegral_neg_of_neg {α x : ℝ} (hα : 0 < α) (hx : x < 0) :
    boseEinsteinIntegral α x < 0 := by
  rw [boseEinsteinIntegral_of_neg hα hx, neg_lt_zero]
  refine mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos hα)) ?_
  have hint := integrableOn_boseEinsteinKernel_neg hα hx
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t : ℝ ↦ t ^ (α - 1) / (Real.exp t / (-x) + 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hnx : 0 < -x := neg_pos.mpr hx
    exact div_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp ht).le _) (by positivity)
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint]
  have hsupp : Function.support (fun t : ℝ ↦ t ^ (α - 1) / (Real.exp t / (-x) + 1)) ∩
      Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    rw [Set.inter_eq_right]
    intro t ht
    rw [Set.mem_Ioi] at ht
    rw [Function.mem_support]
    have hnx : 0 < -x := neg_pos.mpr hx
    exact (div_pos (Real.rpow_pos_of_pos ht _) (by positivity)).ne'
  rw [hsupp, Real.volume_Ioi]
  simp

/-- For every `α > 0`, `Real.boseEinsteinIntegral α x → -∞` as `x → -∞`. -/
theorem tendsto_boseEinsteinIntegral_atBot {α : ℝ} (hα : 0 < α) :
    Tendsto (boseEinsteinIntegral α) atBot atBot := by
  rw [Filter.tendsto_atBot]
  intro B
  have hΓ_pos : 0 < (Real.Gamma α)⁻¹ := inv_pos.mpr (Real.Gamma_pos_of_pos hα)
  have hlim : Tendsto (fun R : ℝ ↦ (Real.Gamma α)⁻¹ * ((R ^ α - 1) / (2 * α))) atTop atTop := by
    have hpow := tendsto_rpow_atTop hα
    have hsub := hpow.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
    have hdiv := hsub.atTop_mul_const (by positivity : 0 < (2 * α)⁻¹)
    have hmul := hdiv.const_mul_atTop hΓ_pos
    refine hmul.congr fun R ↦ ?_
    simp only [sub_eq_add_neg, div_eq_mul_inv]
  obtain ⟨R, hR1, hRB⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    (hlim.eventually_ge_atTop (-B))).exists
  filter_upwards [eventually_le_atBot (-Real.exp R)] with x hx
  have hx_neg : x < 0 := by linarith [Real.exp_pos R]
  have hnx_ge : Real.exp R ≤ -x := by linarith
  have hint := integrableOn_boseEinsteinKernel_neg hα hx_neg
  have hlow_int : (R ^ α - 1) / (2 * α) ≤
      ∫ t in Set.Ioi (0 : ℝ), t ^ (α - 1) / (Real.exp t / (-x) + 1) := by
    have hIoc_sub : Set.Ioc (1 : ℝ) R ⊆ Set.Ioi (0 : ℝ) :=
      fun t ht ↦ zero_lt_one.trans ht.1
    have hmono_set : ∫ t in Set.Ioc (1 : ℝ) R, t ^ (α - 1) / (Real.exp t / (-x) + 1) ≤
        ∫ t in Set.Ioi (0 : ℝ), t ^ (α - 1) / (Real.exp t / (-x) + 1) := by
      refine setIntegral_mono_set hint ?_ (Eventually.of_forall hIoc_sub)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hnx : 0 < -x := neg_pos.mpr hx_neg
      exact div_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp ht).le _) (by positivity)
    have hrpow_int : IntegrableOn (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ (α - 1)) (Set.Ioc (1 : ℝ) R) := by
      have hi : IntervalIntegrable (fun t : ℝ ↦ t ^ (α - 1)) volume 1 R :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      exact hi.1.const_mul (1 / 2 : ℝ)
    have hrpow_val : ∫ t in Set.Ioc (1 : ℝ) R, (1 / 2 : ℝ) * t ^ (α - 1) =
        (R ^ α - 1) / (2 * α) := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hR1.le, integral_rpow]
      · rw [sub_add_cancel, Real.one_rpow]
        field_simp [hα.ne']
      · exact Or.inr ⟨by linarith, Set.notMem_uIcc_of_lt zero_lt_one (zero_lt_one.trans hR1)⟩
    have hmono_fun : ∫ t in Set.Ioc (1 : ℝ) R, (1 / 2 : ℝ) * t ^ (α - 1) ≤
        ∫ t in Set.Ioc (1 : ℝ) R, t ^ (α - 1) / (Real.exp t / (-x) + 1) := by
      refine setIntegral_mono_on hrpow_int (hint.mono_set hIoc_sub) measurableSet_Ioc fun t ht ↦ ?_
      have ht0 : 0 < t := zero_lt_one.trans ht.1
      have hden_le : Real.exp t / (-x) + 1 ≤ 2 := by
        have h1 : Real.exp t ≤ -x := (Real.exp_le_exp.mpr ht.2).trans hnx_ge
        have h2 : Real.exp t / (-x) ≤ 1 := (div_le_one (neg_pos.mpr hx_neg)).mpr h1
        linarith
      have hden_pos : 0 < Real.exp t / (-x) + 1 := by
        have hnx : 0 < -x := neg_pos.mpr hx_neg
        positivity
      rw [one_div, inv_mul_eq_div, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ hden_pos hden_le) (Real.rpow_nonneg ht0.le _)
    linarith [hmono_set, hmono_fun, hrpow_val]
  rw [boseEinsteinIntegral_of_neg hα hx_neg]
  have hmul_le : (Real.Gamma α)⁻¹ * ((R ^ α - 1) / (2 * α)) ≤
      (Real.Gamma α)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), t ^ (α - 1) / (Real.exp t / (-x) + 1) :=
    mul_le_mul_of_nonneg_left hlow_int hΓ_pos.le
  linarith

/-- Weight-one closed form on `(-∞, 1)`: `Real.boseEinsteinIntegral 1 x = -Real.log (1 - x)`. -/
theorem boseEinsteinIntegral_one_eq_neg_log {x : ℝ} (hx : x < 1) :
    boseEinsteinIntegral 1 x = -Real.log (1 - x) := by
  have hint := integrableOn_boseEinsteinKernel zero_lt_one hx
  have hint1 : IntegrableOn (fun t : ℝ ↦ x / (Real.exp t - x)) (Set.Ioi (0 : ℝ)) := by
    refine hint.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp
  let F : ℝ → ℝ := fun t ↦ Real.log (1 - x * Real.exp (-t))
  have hpos : ∀ t : ℝ, 0 ≤ t → 0 < 1 - x * Real.exp (-t) := by
    intro t ht
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rcases le_or_gt x 0 with hx0 | hx0
    · nlinarith
    · nlinarith
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (x / (Real.exp t - x)) t := by
    intro t ht
    have ht0 : 0 ≤ t := Set.mem_Ici.mp ht
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t :=
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).congr_deriv (by ring)
    have hinner : HasDerivAt (fun u : ℝ ↦ 1 - x * Real.exp (-u)) (x * Real.exp (-t)) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hexp.const_mul x) using 1
      ring
    refine (hinner.log (hpos t ht0).ne').congr_deriv ?_
    have hexp_ne : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    have hden1 : 1 - x * Real.exp (-t) ≠ 0 := (hpos t ht0).ne'
    have hden2 : Real.exp t - x ≠ 0 := by
      linarith [Real.one_le_exp ht0]
    rw [Real.exp_neg]
    field_simp [hexp_ne, hden1, hden2]
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 - x * Real.exp (-t)) atTop (𝓝 (1 - x * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul Real.tendsto_exp_neg_atTop_nhds_zero)
    rw [mul_zero, sub_zero] at h1
    have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rw [Real.log_one] at hcomp
    exact hcomp
  have hFTC := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint1 hlim
  rw [boseEinsteinIntegral_def, Real.Gamma_one, inv_one, one_mul]
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), t ^ ((1 : ℝ) - 1) * x / (Real.exp t - x) =
      ∫ t in Set.Ioi (0 : ℝ), x / (Real.exp t - x) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp
  rw [hcongr, hFTC]
  simp [F]

/-- Concrete positive witness at `α = 1`, `x = 1 / 2`:
`Real.boseEinsteinIntegral 1 (1 / 2) = Real.log 2`. -/
theorem boseEinsteinIntegral_one_half : boseEinsteinIntegral 1 (1 / 2) = Real.log 2 := by
  rw [boseEinsteinIntegral_one_eq_neg_log (by norm_num)]
  norm_num
  rw [one_div, Real.log_inv, neg_neg]

/-- Concrete negative witness at `α = 1`, `x = -1`:
`Real.boseEinsteinIntegral 1 (-1) = -Real.log 2`. -/
theorem boseEinsteinIntegral_one_neg_one : boseEinsteinIntegral 1 (-1) = -Real.log 2 := by
  rw [boseEinsteinIntegral_one_eq_neg_log (by norm_num)]
  norm_num

/-- Sharpness counterexample at the cut endpoint `α = 1`, `x = 1`: the Bose--Einstein kernel
`t ↦ t ^ (1 - 1) * 1 / (Real.exp t - 1)` is not Lebesgue integrable on `(0, ∞)`. -/
theorem not_integrableOn_boseEinsteinKernel_one_one :
    ¬ IntegrableOn (fun t : ℝ ↦ t ^ ((1 : ℝ) - 1) * 1 / (Real.exp t - 1)) (Set.Ioi (0 : ℝ)) := by
  intro h
  have hIoo : IntegrableOn (fun t : ℝ ↦ t ^ ((1 : ℝ) - 1) * 1 / (Real.exp t - 1))
      (Set.Ioo (0 : ℝ) 1) :=
    h.mono_set Set.Ioo_subset_Ioi_self
  have hinv_Ioo : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Ioo (0 : ℝ) 1) := by
    refine (hIoo.const_mul 2).mono' measurable_inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have hexp_pos : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht0)
    have hexp_le : Real.exp t - 1 ≤ 2 * t := by
      have hb := Real.abs_exp_sub_one_le (x := t) (by rw [abs_of_pos ht0]; exact ht1.le)
      rw [abs_of_pos hexp_pos, abs_of_pos ht0] at hb
      exact hb
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0)]
    have hsimp : t ^ ((1 : ℝ) - 1) * 1 / (Real.exp t - 1) = (Real.exp t - 1)⁻¹ := by
      simp [one_div]
    rw [hsimp]
    calc t⁻¹ = 2 * (2 * t)⁻¹ := by field_simp [ht0.ne']
      _ ≤ 2 * (Real.exp t - 1)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hexp_pos hexp_le) zero_le_two
  have hint_iv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hinv_Ioo
  rw [intervalIntegrable_inv_iff] at hint_iv
  rcases hint_iv with h01 | h0mem
  · norm_num at h01
  · exact h0mem Set.left_mem_uIcc

end Real

namespace Complex

/-- Concrete complex evaluation witness at `α = 1`, `z = 1 / 2`:
`Complex.boseEinsteinIntegral 1 (1 / 2) = (Real.log 2 : ℂ)`. -/
theorem boseEinsteinIntegral_one_half :
    boseEinsteinIntegral 1 (1 / 2) = (Real.log 2 : ℂ) := by
  simpa using (boseEinsteinIntegral_ofReal zero_lt_one (by norm_num : (1 / 2 : ℝ) < 1)).trans
    (congrArg Complex.ofReal Real.boseEinsteinIntegral_one_half)

end Complex
