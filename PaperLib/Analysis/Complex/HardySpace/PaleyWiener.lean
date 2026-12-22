module

public import PaperLib.Analysis.Complex.HardySpace.HalfPlane
public import Mathlib.Analysis.Fourier.LpSpace

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Probability.Moments.VanishingMoments

/-!
# Paley–Wiener Laplace Isometry and Real-Symmetric Subspace for `H²(ℂ_+)`

Unilateral Laplace transform on `L²(0, ∞)`, forward and converse Paley–Wiener theorems
identifying `H²(ℂ_+)` isometrically with `L²(0, ∞)`, real-symmetric Hardy functions `H`,
positive/negative part decomposition, and the sharp Hilbert/Carleman `L²` bound.

## Main declarations

- Forward Paley–Wiener: `Complex.halfPlaneLaplace`, `Complex.integrableOn_mul_exp_neg_of_memLp`,
  `Complex.norm_halfPlaneLaplace_le`, `Complex.differentiableOn_halfPlaneLaplace`,
  `Complex.integral_norm_halfPlaneLaplace_sq_vertical`, `Complex.halfPlaneLaplaceExt`,
  `Complex.isInHalfPlaneHardy_halfPlaneLaplaceExt`,
  `Complex.halfPlaneHardyNormSq_halfPlaneLaplaceExt`,
  `Complex.integral_halfPlaneLaplaceExt_mul_star_boundary`.
- Converse Paley–Wiener: `Complex.ae_eq_zero_Ioi_of_forall_halfPlaneLaplace_eq_zero`,
  `Complex.paleyWiener_converse`, `Complex.IsInHalfPlaneHardy.antitoneOn_integral_norm_sq`,
  `Complex.IsInHalfPlaneHardy.integral_norm_sq_vertical_le`.
- Real-symmetric subspace & `L²` bound: `Complex.IsRealHalfPlaneHardy`,
  `Complex.IsRealHalfPlaneHardy.star_boundary_ae`,
  `Complex.IsRealHalfPlaneHardy.halfPlaneHardyNormSq_eq_integral_Ioi`,
  `Complex.isRealHalfPlaneHardy_halfPlaneLaplaceExt_ofReal`,
  `Complex.IsRealHalfPlaneHardy.exists_real_laplace`,
  `Complex.halfPlaneLaplaceExt_posPart_negPart_norm_bounds`,
  `Complex.integral_Ioi_norm_halfPlaneLaplace_sq_le`,
  `Complex.IsInHalfPlaneHardy.integral_Ioo_norm_sq_le`.
- Witnesses: `Complex.halfPlaneLaplace_exp_neg`, `Complex.halfPlaneHardyNormSq_exp_neg`,
  `Complex.isRealHalfPlaneHardy_inv_add_one`,
  `Complex.not_isRealHalfPlaneHardy_I_mul_inv_add_one`,
  `Complex.not_isRealHalfPlaneHardy_const_one`.

## References

* Henry J. Brown, Yury Grabovsky, *On feasibility of extrapolation of completely monotone
  functions*, arXiv:2401.15178 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal FourierTransform InnerProductSpace

namespace Complex

section Helpers
private lemma inner_Lp_eq_integral {μ : Measure ℝ} (F G : Lp ℂ 2 μ) :
    ⟪F, G⟫_ℂ = ∫ t : ℝ, star (F t) * G t ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [RCLike.inner_apply, mul_comm])
private lemma inner_toLp_eq_integral {μ : Measure ℝ} {f g : ℝ → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ t : ℝ, star (f t) * g t ∂μ := by
  rw [inner_Lp_eq_integral]; refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t hft hgt; rw [hft, hgt]
private lemma integral_norm_sq_Lp {μ : Measure ℝ} (G : Lp ℂ 2 μ) :
    ∫ t : ℝ, ‖G t‖ ^ 2 ∂μ = ‖G‖ ^ 2 := by
  have h := inner_Lp_eq_integral G G
  rw [inner_self_eq_norm_sq_to_K, show (fun t : ℝ ↦ star (G t) * G t) =
      fun t : ℝ ↦ ((‖G t‖ ^ 2 : ℝ) : ℂ) by ext t; simp [Complex.conj_mul'],
    integral_complex_ofReal] at h
  simpa [← Complex.ofReal_pow] using congrArg Complex.re h.symm
private lemma integral_norm_sq_eq_norm_toLp_sq {μ : Measure ℝ} {f : ℝ → ℂ}
    (hf : MemLp f 2 μ) : ∫ t : ℝ, ‖f t‖ ^ 2 ∂μ = ‖hf.toLp f‖ ^ 2 := by
  rw [← integral_norm_sq_Lp (hf.toLp f)]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun _ h ↦ by dsimp only; rw [h])
private lemma integral_mul_le_sqrt_mul_sqrt_gen {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) (hg2 : Integrable (fun x ↦ g x ^ 2) μ) :
    ∫ x, f x * g x ∂μ ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hfm := (memLp_two_iff_integrable_sq_norm hf).mpr (by simpa [sq_abs] using hf2)
  have hgm := (memLp_two_iff_integrable_sq_norm hg).mpr (by simpa [sq_abs] using hg2)
  have hinner : ∫ x, f x * g x ∂μ = ⟪hfm.toLp f, hgm.toLp g⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hfm.coeFn_toLp, hgm.coeFn_toLp] with x hx hy
    simp [hx, hy, RCLike.inner_apply, mul_comm]
  have hns : ∀ {u : ℝ → ℝ} (hu : MemLp u 2 μ),
      ‖hu.toLp u‖ ^ 2 = ∫ x, u x ^ 2 ∂μ := fun hu ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (hu.coeFn_toLp.mono fun x hx ↦ by dsimp only; simp [hx, sq])
  refine (le_of_eq_of_le hinner (real_inner_le_norm (hfm.toLp f) (hgm.toLp g))).trans_eq ?_
  rw [← Real.sqrt_sq (norm_nonneg (hfm.toLp f)), ← Real.sqrt_sq (norm_nonneg (hgm.toLp g)),
    hns hfm, hns hgm]
private lemma integral_norm_mul_le_rpow {μ : Measure ℝ} {f g : ℝ → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : ∫ t, ‖f t * g t‖ ∂μ ≤
      (∫ t, ‖f t‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (∫ t, ‖g t‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  simpa only [norm_mul, Real.sqrt_eq_rpow] using
    integral_mul_le_sqrt_mul_sqrt_gen hf.norm.aestronglyMeasurable hg.norm.aestronglyMeasurable
      ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
      ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg)
private lemma quasiMeasurePreserving_div {c : ℝ} (hc : c ≠ 0) :
    QuasiMeasurePreserving (fun y : ℝ ↦ y / c) volume volume :=
  ⟨(continuous_id.div_const c).measurable.aemeasurable, by
    rw [show (fun y : ℝ ↦ y / c) = fun y : ℝ ↦ c⁻¹ • y by
      ext y; simp [div_eq_mul_inv, mul_comm], Measure.map_addHaar_smul volume (inv_ne_zero hc)]
    exact Measure.AbsolutelyContinuous.rfl.smul_left _⟩
private lemma integrable_sq_of_memLp_Ioi {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    IntegrableOn (fun t : ℝ ↦ ‖σ t‖ ^ 2) (Ioi (0 : ℝ)) :=
  (memLp_two_iff_integrable_sq_norm hσ.aestronglyMeasurable).mp hσ
private lemma memLp_indicator_Ioi {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    MemLp (Set.indicator (Ioi (0 : ℝ)) σ) 2 volume :=
  (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr hσ
private lemma norm_add_sq_le {u v : ℂ} :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have := norm_add_le u v; nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_nonneg (u + v)]
private lemma norm_sub_sq_le {u v : ℂ} :
    ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  simpa [sub_eq_add_neg, norm_neg] using norm_add_sq_le (u := u) (v := -v)
end Helpers

/-! ### Unilateral Laplace transform on `L²(0, ∞)` -/

section HalfPlaneLaplace

/-- The unilateral Laplace transform `(ℒσ)(z) = ∫₀^∞ σ(t) e^{-zt} dt`. -/
def halfPlaneLaplace (σ : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), σ t * exp (-z * (t : ℂ))
theorem halfPlaneLaplace_def (σ : ℝ → ℂ) (z : ℂ) :
    halfPlaneLaplace σ z = ∫ t in Ioi (0 : ℝ), σ t * exp (-z * (t : ℂ)) := rfl
@[simp] theorem halfPlaneLaplace_zero (z : ℂ) : halfPlaneLaplace (0 : ℝ → ℂ) z = 0 := by
  simp [halfPlaneLaplace_def]
@[simp] theorem halfPlaneLaplace_smul (c : ℂ) (σ : ℝ → ℂ) (z : ℂ) :
    halfPlaneLaplace (c • σ) z = c * halfPlaneLaplace σ z := by
  simp only [halfPlaneLaplace_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← integral_const_mul]
@[simp] theorem halfPlaneLaplace_neg (σ : ℝ → ℂ) (z : ℂ) :
    halfPlaneLaplace (-σ) z = -halfPlaneLaplace σ z := by
  simp only [halfPlaneLaplace_def, Pi.neg_apply, neg_mul, integral_neg]
theorem halfPlaneLaplace_congr_ae {σ μ : ℝ → ℂ} (h : σ =ᵐ[volume.restrict (Ioi 0)] μ) :
    halfPlaneLaplace σ = halfPlaneLaplace μ := by
  ext z; exact integral_congr_ae (h.mono fun _ ht ↦ by dsimp only; rw [ht])

private lemma norm_exp_neg_sq (z : ℂ) :
    (fun t : ℝ ↦ ‖exp (-z * (t : ℂ))‖ ^ 2) =
      fun t : ℝ ↦ Real.exp ((-2 * z.re) * t) := by
  ext t; rw [norm_exp, ← Real.exp_natCast_mul]
  simp only [neg_mul, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, neg_re, Nat.cast_ofNat]
  ring_nf
private lemma memLp_exp_neg_Ioi {z : ℂ} (hz : z ∈ openRightHalfPlane) :
    MemLp (fun t : ℝ ↦ exp (-z * (t : ℂ))) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  have hz0 : 0 < z.re := mem_openRightHalfPlane_iff.mp hz
  rw [memLp_two_iff_integrable_sq_norm (Continuous.aestronglyMeasurable (by fun_prop)),
    norm_exp_neg_sq]
  exact integrableOn_exp_mul_Ioi (by linarith) 0
private lemma integral_exp_neg_sq_Ioi {z : ℂ} (hz : z ∈ openRightHalfPlane) :
    ∫ t in Ioi (0 : ℝ), ‖exp (-z * (t : ℂ))‖ ^ 2 = (2 * z.re)⁻¹ := by
  have hz0 : 0 < z.re := mem_openRightHalfPlane_iff.mp hz
  rw [norm_exp_neg_sq, integral_exp_mul_Ioi (by linarith) 0]
  simp only [mul_zero, Real.exp_zero]; field_simp [hz0.ne']

/-- For `σ ∈ L²(0, ∞)` and `z ∈ openRightHalfPlane`, `t ↦ σ(t) e^{-zt}` is integrable on
`(0, ∞)`. -/
theorem integrableOn_mul_exp_neg_of_memLp {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) {z : ℂ} (hz : z ∈ openRightHalfPlane) :
    IntegrableOn (fun t : ℝ ↦ σ t * exp (-z * (t : ℂ))) (Ioi (0 : ℝ)) :=
  hσ.integrable_mul (memLp_exp_neg_Ioi hz)
@[simp] theorem halfPlaneLaplace_add {σ μ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ))))
    (hμ : MemLp μ 2 (volume.restrict (Ioi (0 : ℝ)))) {z : ℂ} (hz : z ∈ openRightHalfPlane) :
    halfPlaneLaplace (σ + μ) z = halfPlaneLaplace σ z + halfPlaneLaplace μ z := by
  simp only [halfPlaneLaplace_def, Pi.add_apply, add_mul]
  exact integral_add (integrableOn_mul_exp_neg_of_memLp hσ hz)
    (integrableOn_mul_exp_neg_of_memLp hμ hz)
@[simp] theorem halfPlaneLaplace_sub {σ μ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ))))
    (hμ : MemLp μ 2 (volume.restrict (Ioi (0 : ℝ)))) {z : ℂ} (hz : z ∈ openRightHalfPlane) :
    halfPlaneLaplace (σ - μ) z = halfPlaneLaplace σ z - halfPlaneLaplace μ z := by
  simp only [halfPlaneLaplace_def, Pi.sub_apply, sub_mul]
  exact integral_sub (integrableOn_mul_exp_neg_of_memLp hσ hz)
    (integrableOn_mul_exp_neg_of_memLp hμ hz)

/-- Cauchy–Schwarz pointwise bound for the unilateral Laplace transform on `L²(0, ∞)`. -/
theorem norm_halfPlaneLaplace_le {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) {z : ℂ} (hz : z ∈ openRightHalfPlane) :
    ‖halfPlaneLaplace σ z‖ ≤
      (2 * z.re) ^ (-(1 / 2 : ℝ)) * (∫ t in Ioi (0 : ℝ), ‖σ t‖ ^ 2) ^ (1 / 2 : ℝ) := by
  have hz0 : 0 < z.re := mem_openRightHalfPlane_iff.mp hz
  have hcs := integral_norm_mul_le_rpow hσ (memLp_exp_neg_Ioi hz)
  rw [integral_exp_neg_sq_Ioi hz, Real.inv_rpow (by positivity),
    ← Real.rpow_neg (by positivity), mul_comm] at hcs
  exact (norm_integral_le_integral_norm _).trans hcs

/-- Holomorphicity of `halfPlaneLaplace σ` on `openRightHalfPlane` for `σ ∈ L²(0, ∞)`. -/
theorem differentiableOn_halfPlaneLaplace {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    DifferentiableOn ℂ (halfPlaneLaplace σ) openRightHalfPlane := by
  intro z₀ hz₀; have hz0 : 0 < z₀.re := mem_openRightHalfPlane_iff.mp hz₀
  let w : ℝ → ℂ := fun t ↦ (t : ℂ) * exp (-((z₀.re / 2 : ℝ) : ℂ) * (t : ℂ))
  have hw_norm : ∀ {t : ℝ}, 0 < t →
      ‖w t‖ = t * Real.exp (-(z₀.re / 2) * t) := fun ht ↦ by
    simp [w, Real.norm_of_nonneg ht.le, norm_exp]
  have hw_mem : MemLp w 2 (volume.restrict (Ioi (0 : ℝ))) := by
    rw [memLp_two_iff_integrable_sq_norm (Continuous.aestronglyMeasurable (by fun_prop))]
    refine ((integrableOn_exp_mul_Ioi (a := -(z₀.re / 2)) (by linarith) 0).const_mul
      ((4 / z₀.re) ^ 2)).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have ht_le : t ≤ (4 / z₀.re) * Real.exp ((z₀.re / 4) * t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hz0]; linarith [Real.add_one_le_exp ((z₀.re / 4) * t)]
    have ht2 : t ^ 2 ≤ (4 / z₀.re) ^ 2 * Real.exp ((z₀.re / 2) * t) :=
      (pow_le_pow_left₀ ht.le ht_le 2).trans_eq
        (by rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; ring)
    rw [Real.norm_of_nonneg (sq_nonneg _), hw_norm ht, mul_pow, ← Real.exp_natCast_mul]
    exact (mul_le_mul_of_nonneg_right ht2 (Real.exp_pos _).le).trans_eq
      (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := fun z t ↦ σ t * exp (-z * (t : ℂ)))
    (F' := fun z t ↦ -(t : ℂ) * σ t * exp (-z * (t : ℂ)))
    (bound := fun t ↦ ‖σ t‖ * ‖w t‖) (ball_mem_nhds z₀ (half_pos hz0))
    (Eventually.of_forall fun _ ↦
      hσ.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)))
    (integrableOn_mul_exp_neg_of_memLp hσ hz₀)
    (((Continuous.aestronglyMeasurable (by fun_prop)).mul hσ.aestronglyMeasurable).mul
      (Continuous.aestronglyMeasurable (by fun_prop))) ?_
    (by simpa [norm_mul] using (hσ.integrable_mul hw_mem).norm) ?_
  · exact hderiv.2.differentiableAt.differentiableWithinAt
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht0 : 0 < t) z hz ↦ ?_
    have hre : z₀.re / 2 < z.re := by
      have h := (Complex.abs_re_le_norm (z - z₀)).trans_lt (by simpa [Complex.dist_eq] using hz)
      simp only [sub_re] at h; linarith [(abs_lt.mp h).1]
    rw [show ‖-(t : ℂ) * σ t * exp (-z * (t : ℂ))‖ =
        t * ‖σ t‖ * Real.exp (-z.re * t) by
      simp [Real.norm_of_nonneg ht0.le, norm_exp], hw_norm ht0]
    have hexp := Real.exp_le_exp.mpr (by nlinarith : -z.re * t ≤ -(z₀.re / 2) * t)
    nlinarith [mul_nonneg ht0.le (norm_nonneg (σ t))]
  · refine ae_of_all _ fun t z _ ↦ ?_
    have hd : HasDerivAt (fun z ↦ exp (-z * (t : ℂ)))
        (-(t : ℂ) * exp (-z * (t : ℂ))) z := by
      simpa [mul_comm] using ((hasDerivAt_id z).neg.mul_const (t : ℂ)).cexp
    simpa [mul_assoc, mul_left_comm] using hd.const_mul (σ t)

private def dampedSlice (σ : ℝ → ℂ) (x : ℝ) : ℝ → ℂ :=
  Set.indicator (Ioi (0 : ℝ)) (fun u ↦ (Real.exp (-x * u) : ℂ) * σ u)
private lemma integrable_dampedSlice {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) {x : ℝ} (hx : 0 < x) :
    Integrable (dampedSlice σ x) volume := by
  rw [dampedSlice, integrable_indicator_iff measurableSet_Ioi]
  exact (integrableOn_mul_exp_neg_of_memLp hσ (z := (x : ℂ)) (by simpa using hx)).congr_fun
    (fun t _ ↦ by simp [Complex.ofReal_exp, mul_comm (σ t)]) measurableSet_Ioi
private lemma memLp_dampedSlice {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) {x : ℝ} (hx : 0 ≤ x) :
    MemLp (dampedSlice σ x) 2 volume := by
  rw [dampedSlice, memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet]
  refine hσ.mono ((Continuous.aestronglyMeasurable (by fun_prop)).mul hσ.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp ht]))
private lemma fourier_dampedSlice_eq (σ : ℝ → ℂ) (x y : ℝ) :
    𝓕 (dampedSlice σ x) (y / (2 * Real.pi)) =
      halfPlaneLaplace σ ((x : ℂ) + I * (y : ℂ)) := by
  rw [Real.fourier_real_eq_integral_exp_smul, halfPlaneLaplace_def]
  simp only [smul_eq_mul]; rw [← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem ht]; simp only [dampedSlice, indicator_of_mem ht]
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    have hexp : exp (-2 * (Real.pi : ℂ) * (t : ℂ) * ((y / (2 * Real.pi) : ℝ) : ℂ) * I) *
        (Real.exp (-x * t) : ℂ) = exp (-((x : ℂ) + I * (y : ℂ)) * (t : ℂ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; field_simp [hpi]; ring
    rw [← hexp]; push_cast; ring
  · simp [dampedSlice, ht]

/-- Exact vertical-line Plancherel identity for `halfPlaneLaplace` for `x > 0`. -/
theorem integral_norm_halfPlaneLaplace_sq_vertical {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) {x : ℝ} (hx : 0 < x) :
    (2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖halfPlaneLaplace σ ((x : ℂ) + I * (y : ℂ))‖ ^ 2 =
      ∫ t in Ioi (0 : ℝ), ‖σ t‖ ^ 2 * Real.exp (-2 * x * t) := by
  have hint := integrable_dampedSlice hσ hx; have hmem := memLp_dampedSlice hσ hx.le
  have hsq : ∫ ξ : ℝ, ‖𝓕 (dampedSlice σ x) ξ‖ ^ 2 =
      ∫ t : ℝ, ‖dampedSlice σ x t‖ ^ 2 := by
    rw [integral_norm_sq_eq_norm_toLp_sq (hint.memLp_fourier_two hmem),
      integral_norm_sq_eq_norm_toLp_sq hmem, Lp.norm_toLp, Lp.norm_toLp,
      hint.eLpNorm_fourier_two_eq hmem]
  have hscale : ∫ y : ℝ, ‖halfPlaneLaplace σ ((x : ℂ) + I * (y : ℂ))‖ ^ 2 =
      (2 * Real.pi) * ∫ ξ : ℝ, ‖𝓕 (dampedSlice σ x) ξ‖ ^ 2 := by
    rw [show (fun y : ℝ ↦ ‖halfPlaneLaplace σ ((x : ℂ) + I * (y : ℂ))‖ ^ 2) =
        fun y : ℝ ↦ ‖𝓕 (dampedSlice σ x) (y / (2 * Real.pi))‖ ^ 2 from
      funext fun y ↦ by rw [fourier_dampedSlice_eq],
      Measure.integral_comp_div (fun ξ : ℝ ↦ ‖𝓕 (dampedSlice σ x) ξ‖ ^ 2)
        (2 * Real.pi), smul_eq_mul, abs_of_pos Real.two_pi_pos]
  have hrhs : ∫ t : ℝ, ‖dampedSlice σ x t‖ ^ 2 =
      ∫ t in Ioi (0 : ℝ), ‖σ t‖ ^ 2 * Real.exp (-2 * x * t) := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_); dsimp only
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · simp only [dampedSlice, indicator_of_mem ht, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_natCast_mul, mul_comm]
      congr 2; ring
    · simp [dampedSlice, ht]
  rw [hscale, ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul, hsq, hrhs]

private lemma integrableOn_sq_mul_exp_neg {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ ‖σ t‖ ^ 2 * Real.exp (-2 * x * t)) (Ioi (0 : ℝ)) := by
  refine (integrable_sq_of_memLp_Ioi hσ).mono'
    ((integrable_sq_of_memLp_Ioi hσ).aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by fun_prop))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  exact mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))

/-- Monotonicity of the vertical `L²` norm of `halfPlaneLaplace σ` in `x > 0`. -/
theorem antitoneOn_integral_norm_halfPlaneLaplace_sq {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) : AntitoneOn
      (fun x : ℝ ↦ ∫ y : ℝ, ‖halfPlaneLaplace σ ((x : ℂ) + I * (y : ℂ))‖ ^ 2)
      (Ioi (0 : ℝ)) := by
  intro x₁ hx₁ x₂ hx₂ hle
  have hmono := setIntegral_mono_on (integrableOn_sq_mul_exp_neg hσ hx₂)
    (integrableOn_sq_mul_exp_neg hσ hx₁) measurableSet_Ioi fun t (ht : 0 < t) ↦
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (sq_nonneg _)
  rw [← integral_norm_halfPlaneLaplace_sq_vertical hσ hx₁,
    ← integral_norm_halfPlaneLaplace_sq_vertical hσ hx₂] at hmono
  exact le_of_mul_le_mul_left hmono (inv_pos.mpr Real.two_pi_pos)

/-- Uniform bound for vertical `L²` norms of `halfPlaneLaplace σ` for `x > 0`. -/
theorem integral_norm_halfPlaneLaplace_sq_le {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) {x : ℝ} (hx : 0 < x) :
    (2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖halfPlaneLaplace σ ((x : ℂ) + I * (y : ℂ))‖ ^ 2 ≤
      ∫ t in Ioi (0 : ℝ), ‖σ t‖ ^ 2 := by
  rw [integral_norm_halfPlaneLaplace_sq_vertical hσ hx]
  exact setIntegral_mono_on (integrableOn_sq_mul_exp_neg hσ hx)
    (integrable_sq_of_memLp_Ioi hσ) measurableSet_Ioi fun t (ht : 0 < t) ↦
    mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))

/-- Convergence of the vertical `L²` norm of `halfPlaneLaplace σ` as `x → 0⁺`. -/
theorem tendsto_integral_norm_halfPlaneLaplace_sq {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    Tendsto (fun x : ℝ ↦ (2 * Real.pi)⁻¹ *
        ∫ y : ℝ, ‖halfPlaneLaplace σ ((x : ℂ) + I * (y : ℂ))‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in Ioi (0 : ℝ), ‖σ t‖ ^ 2)) := by
  refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun x hx ↦
      (integral_norm_halfPlaneLaplace_sq_vertical hσ hx).symm)
    (tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
      (bound := fun t : ℝ ↦ ‖σ t‖ ^ 2) ?_ ?_ (integrable_sq_of_memLp_Ioi hσ) ?_)
  · exact eventually_nhdsWithin_of_forall fun _ _ ↦
      (integrable_sq_of_memLp_Ioi hσ).aestronglyMeasurable.mul
        (Continuous.aestronglyMeasurable (by fun_prop))
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have hc : Continuous (fun x : ℝ ↦ Real.exp (-2 * x * t)) := by fun_prop
    simpa using tendsto_const_nhds.mul ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)

/-- The `L²` boundary trace of `halfPlaneLaplace σ` on the imaginary axis `ω ↦ iω`. -/
def halfPlaneLaplaceBoundary (σ : ℝ → ℂ) (y : ℝ) : ℂ :=
  let _ := Classical.propDecidable
  if hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ))) then
    have hσ₀ := (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr hσ
    (𝓕 (hσ₀.toLp (Set.indicator (Ioi (0 : ℝ)) σ)) : Lp ℂ 2 volume) (y / (2 * Real.pi))
  else 0

/-- Extension of `halfPlaneLaplace σ` to `ℂ`, agreeing with `halfPlaneLaplace σ` on
`openRightHalfPlane` and with its `L²` Fourier boundary trace on `imagAxisSet`. -/
def halfPlaneLaplaceExt (σ : ℝ → ℂ) (z : ℂ) : ℂ :=
  let _ := Classical.propDecidable
  if z ∈ openRightHalfPlane then halfPlaneLaplace σ z
  else if z ∈ imagAxisSet then halfPlaneLaplaceBoundary σ z.im else 0
theorem halfPlaneLaplaceExt_def (σ : ℝ → ℂ) (z : ℂ) :
    halfPlaneLaplaceExt σ z =
      let _ := Classical.propDecidable
      if z ∈ openRightHalfPlane then halfPlaneLaplace σ z
      else if z ∈ imagAxisSet then halfPlaneLaplaceBoundary σ z.im else 0 := rfl
@[simp] theorem halfPlaneLaplaceExt_of_mem_openRightHalfPlane (σ : ℝ → ℂ) {z : ℂ}
    (hz : z ∈ openRightHalfPlane) : halfPlaneLaplaceExt σ z = halfPlaneLaplace σ z := by
  classical simp [halfPlaneLaplaceExt_def, hz]
@[simp] theorem halfPlaneLaplaceExt_imagAxisParam (σ : ℝ → ℂ) (y : ℝ) :
    halfPlaneLaplaceExt σ (I * (y : ℂ)) = halfPlaneLaplaceBoundary σ y := by
  classical
  have h1 : I * (y : ℂ) ∉ openRightHalfPlane := by simp [mem_openRightHalfPlane_iff]
  have h2 : I * (y : ℂ) ∈ imagAxisSet := by simp [mem_imagAxisSet_iff]
  simp [halfPlaneLaplaceExt_def, h1, h2]

private abbrev fourierIndLp {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) : Lp ℂ 2 (volume : Measure ℝ) :=
  𝓕 ((memLp_indicator_Ioi hσ).toLp (Set.indicator (Ioi (0 : ℝ)) σ))
private lemma halfPlaneLaplaceBoundary_eq_of_memLp {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) (y : ℝ) :
    halfPlaneLaplaceBoundary σ y = fourierIndLp hσ (y / (2 * Real.pi)) := by
  rw [halfPlaneLaplaceBoundary]; exact dite_eq_left_of_eq_true (eq_true hσ)
private lemma tendsto_boundary_halfPlaneLaplaceExt {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    Tendsto (fun η : ℝ ↦ ∫ ω : ℝ, ‖halfPlaneLaplaceExt σ (↑η + I * (ω : ℂ)) -
        halfPlaneLaplaceExt σ (I * (ω : ℂ))‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hσ₀ := memLp_indicator_Ioi hσ; let G := fourierIndLp hσ
  have hev : (fun η : ℝ ↦ ∫ ω : ℝ, ‖halfPlaneLaplaceExt σ (↑η + I * (ω : ℂ)) -
        halfPlaneLaplaceExt σ (I * (ω : ℂ))‖ ^ 2) =ᶠ[𝓝[>] (0 : ℝ)] fun η : ℝ ↦
      (2 * Real.pi) * ∫ t in Ioi (0 : ℝ), ‖σ t‖ ^ 2 * (1 - Real.exp (-η * t)) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    have hmem_η := memLp_dampedSlice hσ hη.le
    let Dη := hmem_η.toLp (dampedSlice σ η)
    let S₀ := hσ₀.toLp (Set.indicator (Ioi (0 : ℝ)) σ)
    have hdiff_int :
        ∫ ξ : ℝ, ‖𝓕 (dampedSlice σ η) ξ - G ξ‖ ^ 2 = ‖Dη - S₀‖ ^ 2 := by
      have hdiff_ae : ∀ᵐ ξ : ℝ, ‖𝓕 (dampedSlice σ η) ξ - G ξ‖ ^ 2 =
          ‖((𝓕 Dη - G : Lp ℂ 2 volume)) ξ‖ ^ 2 := by
        filter_upwards [(integrable_dampedSlice hσ hη).coeFn_fourier_toLp hmem_η,
          Lp.coeFn_sub (𝓕 Dη) G] with ξ h1 h2; rw [← h1, h2, Pi.sub_apply]
      rw [integral_congr_ae hdiff_ae, integral_norm_sq_Lp _,
        show 𝓕 Dη - G = 𝓕 (Dη - S₀) from
          ((Lp.fourierTransformₗᵢ ℝ ℂ).map_sub _ _).symm, Lp.norm_fourier_eq]
    have hrhs : ‖Dη - S₀‖ ^ 2 =
        ∫ t in Ioi (0 : ℝ), ‖σ t‖ ^ 2 * (1 - Real.exp (-η * t)) ^ 2 := by
      have hsub_ae : ⇑(Dη - S₀) =ᵐ[volume]
          fun t : ℝ ↦ dampedSlice σ η t - Set.indicator (Ioi (0 : ℝ)) σ t := by
        filter_upwards [Lp.coeFn_sub Dη S₀, hmem_η.coeFn_toLp, hσ₀.coeFn_toLp]
          with t h1 h2 h3; rw [h1, Pi.sub_apply, h2, h3]
      rw [← integral_norm_sq_Lp _,
        integral_congr_ae (hsub_ae.mono fun t ht ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) ht),
        show (fun t : ℝ ↦ ‖dampedSlice σ η t - Set.indicator (Ioi (0 : ℝ)) σ t‖ ^ 2) =
          (Ioi (0 : ℝ)).indicator
            (fun t : ℝ ↦ ‖σ t‖ ^ 2 * (1 - Real.exp (-η * t)) ^ 2) by
          ext t; by_cases ht : t ∈ Ioi (0 : ℝ)
          · have hsub : (Real.exp (-η * t) : ℂ) * σ t - σ t =
                (-((1 - Real.exp (-η * t) : ℝ) : ℂ)) * σ t := by push_cast; ring
            have h01 : 0 ≤ 1 - Real.exp (-η * t) :=
              sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp ht]))
            simp only [dampedSlice, indicator_of_mem ht]
            rw [hsub, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg h01,
              mul_pow, mul_comm]
          · simp [dampedSlice, ht], integral_indicator measurableSet_Ioi]
    rw [show (fun ω : ℝ ↦ ‖halfPlaneLaplaceExt σ (↑η + I * (ω : ℂ)) -
          halfPlaneLaplaceExt σ (I * (ω : ℂ))‖ ^ 2) = fun ω : ℝ ↦
        ‖𝓕 (dampedSlice σ η) (ω / (2 * Real.pi)) - G (ω / (2 * Real.pi))‖ ^ 2 by
      ext ω; rw [halfPlaneLaplaceExt_of_mem_openRightHalfPlane σ (by simp [hη]),
        halfPlaneLaplaceExt_imagAxisParam, halfPlaneLaplaceBoundary_eq_of_memLp hσ,
        fourier_dampedSlice_eq], Measure.integral_comp_div
      (fun ξ : ℝ ↦ ‖𝓕 (dampedSlice σ η) ξ - G ξ‖ ^ 2) (2 * Real.pi),
      smul_eq_mul, abs_of_pos Real.two_pi_pos, hdiff_int, hrhs]
  refine Tendsto.congr' hev.symm ?_
  have hdom : Tendsto
      (fun η : ℝ ↦ ∫ t in Ioi (0 : ℝ), ‖σ t‖ ^ 2 * (1 - Real.exp (-η * t)) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    conv_rhs => rw [show (0 : ℝ) = ∫ _ in Ioi (0 : ℝ), (0 : ℝ) by simp]
    refine tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
      (bound := fun t : ℝ ↦ ‖σ t‖ ^ 2) (eventually_nhdsWithin_of_forall fun _ _ ↦
        (integrable_sq_of_memLp_Ioi hσ).aestronglyMeasurable.mul
          (Continuous.aestronglyMeasurable (by fun_prop))) ?_
      (integrable_sq_of_memLp_Ioi hσ) ?_
    · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have h01 : 0 ≤ 1 - Real.exp (-η * t) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
      have hle1 : 1 - Real.exp (-η * t) ≤ 1 := by linarith [Real.exp_pos (-η * t)]
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      have hc : Continuous (fun η : ℝ ↦ Real.exp (-η * t)) := by fun_prop
      have h1 : Tendsto (fun η : ℝ ↦ Real.exp (-η * t)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using (tendsto_const_nhds (x := ‖σ t‖ ^ 2)).mul
        (((tendsto_const_nhds (x := (1 : ℝ))).sub h1).pow 2)
  simpa using hdom.const_mul (2 * Real.pi)

/-- The extended Laplace transform `halfPlaneLaplaceExt σ` of `σ ∈ L²(0, ∞)` belongs to
`H²(ℂ_+; ℂ)`. -/
theorem isInHalfPlaneHardy_halfPlaneLaplaceExt {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    IsInHalfPlaneHardy (halfPlaneLaplaceExt σ) := by
  rw [isInHalfPlaneHardy_def]; let G := fourierIndLp hσ
  have hbdry_eq : ∀ y : ℝ, halfPlaneLaplaceExt σ (I * (y : ℂ)) = G (y / (2 * Real.pi)) :=
    fun y ↦ by rw [halfPlaneLaplaceExt_imagAxisParam, halfPlaneLaplaceBoundary_eq_of_memLp hσ]
  refine ⟨(differentiableOn_halfPlaneLaplace hσ).congr fun z hz ↦
      halfPlaneLaplaceExt_of_mem_openRightHalfPlane σ hz, ?_, ⟨?_, ?_⟩,
    tendsto_boundary_halfPlaneLaplaceExt hσ⟩
  · refine ⟨2 * Real.pi * ∫ t in Ioi (0 : ℝ), ‖σ t‖ ^ 2, fun η hη ↦ ?_⟩
    have hfm_η := (integrable_dampedSlice hσ hη).memLp_fourier_two (memLp_dampedSlice hσ hη.le)
    have hsq_η := (memLp_two_iff_integrable_sq_norm hfm_η.aestronglyMeasurable).mp hfm_η
    refine ⟨by
      rw [show (fun ω : ℝ ↦ ‖halfPlaneLaplaceExt σ (↑η + I * (ω : ℂ))‖ ^ 2) =
          fun ω : ℝ ↦ ‖𝓕 (dampedSlice σ η) (ω / (2 * Real.pi))‖ ^ 2 by
        ext ω; rw [halfPlaneLaplaceExt_of_mem_openRightHalfPlane σ (by simp [hη]),
          fourier_dampedSlice_eq]]
      exact hsq_η.comp_div Real.two_pi_pos.ne', ?_⟩
    rw [show (fun ω : ℝ ↦ ‖halfPlaneLaplaceExt σ (↑η + I * (ω : ℂ))‖ ^ 2) =
        fun ω : ℝ ↦ ‖halfPlaneLaplace σ (↑η + I * (ω : ℂ))‖ ^ 2 from
      funext fun ω ↦ by rw [halfPlaneLaplaceExt_of_mem_openRightHalfPlane σ (by simp [hη])]]
    calc ∫ ω : ℝ, ‖halfPlaneLaplace σ (↑η + I * (ω : ℂ))‖ ^ 2
        = (2 * Real.pi) * ((2 * Real.pi)⁻¹ *
            ∫ ω : ℝ, ‖halfPlaneLaplace σ (↑η + I * (ω : ℂ))‖ ^ 2) := by
          rw [← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
      _ ≤ 2 * Real.pi * ∫ t in Ioi (0 : ℝ), ‖σ t‖ ^ 2 := mul_le_mul_of_nonneg_left
          (integral_norm_halfPlaneLaplace_sq_le hσ hη) Real.two_pi_pos.le
  · simp_rw [hbdry_eq]; exact (Lp.aestronglyMeasurable G).comp_quasiMeasurePreserving
      (quasiMeasurePreserving_div Real.two_pi_pos.ne')
  · simp_rw [hbdry_eq]; exact ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable G)).mp
      (Lp.memLp G)).comp_div Real.two_pi_pos.ne'

/-- Exact Plancherel isometry for `halfPlaneLaplaceExt σ`. -/
theorem halfPlaneHardyNormSq_halfPlaneLaplaceExt {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    halfPlaneHardyNormSq (halfPlaneLaplaceExt σ) = ∫ t in Ioi (0 : ℝ), ‖σ t‖ ^ 2 := by
  let G := fourierIndLp hσ
  rw [halfPlaneHardyNormSq_eq_integral,
    show (fun ω : ℝ ↦ ‖halfPlaneLaplaceExt σ (I * (ω : ℂ))‖ ^ 2) =
      fun ω : ℝ ↦ ‖G (ω / (2 * Real.pi))‖ ^ 2 from funext fun ω ↦ by
        rw [halfPlaneLaplaceExt_imagAxisParam, halfPlaneLaplaceBoundary_eq_of_memLp hσ],
    Measure.integral_comp_div (fun ξ : ℝ ↦ ‖G ξ‖ ^ 2) (2 * Real.pi), smul_eq_mul,
    abs_of_pos Real.two_pi_pos, ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul,
    integral_norm_sq_Lp G]
  dsimp only [G, fourierIndLp]
  rw [Lp.norm_fourier_eq, ← integral_norm_sq_eq_norm_toLp_sq (memLp_indicator_Ioi hσ)]
  conv_lhs =>
    rw [show (fun t : ℝ ↦ ‖Set.indicator (Ioi (0 : ℝ)) σ t‖ ^ 2) =
        Set.indicator (Ioi (0 : ℝ)) (fun t : ℝ ↦ ‖σ t‖ ^ 2) from funext fun t ↦ by
          by_cases ht : t ∈ Ioi (0 : ℝ) <;> simp [ht], integral_indicator measurableSet_Ioi]

/-- Polarization inner product identity for `halfPlaneLaplaceExt`. -/
theorem integral_halfPlaneLaplaceExt_mul_star_boundary {σ μ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ))))
    (hμ : MemLp μ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    (2 * Real.pi)⁻¹ * ∫ y : ℝ, halfPlaneLaplaceExt σ (I * (y : ℂ)) *
        star (halfPlaneLaplaceExt μ (I * (y : ℂ))) =
      ∫ t in Ioi (0 : ℝ), σ t * star (μ t) := by
  let Gσ := fourierIndLp hσ; let Gμ := fourierIndLp hμ
  rw [show (fun y : ℝ ↦ halfPlaneLaplaceExt σ (I * (y : ℂ)) *
        star (halfPlaneLaplaceExt μ (I * (y : ℂ)))) = fun y : ℝ ↦
      Gσ (y / (2 * Real.pi)) * star (Gμ (y / (2 * Real.pi))) from funext fun y ↦ by
        rw [halfPlaneLaplaceExt_imagAxisParam, halfPlaneLaplaceExt_imagAxisParam,
          halfPlaneLaplaceBoundary_eq_of_memLp hσ, halfPlaneLaplaceBoundary_eq_of_memLp hμ],
    Measure.integral_comp_div (fun ξ : ℝ ↦ Gσ ξ * star (Gμ ξ)) (2 * Real.pi),
    Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, abs_of_pos Real.two_pi_pos,
    show ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((2 * Real.pi : ℝ) : ℂ) = 1 from
      inv_mul_cancel₀ (by exact_mod_cast Real.two_pi_pos.ne'), one_mul,
    show ∫ ξ : ℝ, Gσ ξ * star (Gμ ξ) = ⟪Gμ, Gσ⟫_ℂ by
      rw [inner_Lp_eq_integral Gμ Gσ]; exact integral_congr_ae (ae_of_all _ fun ξ ↦ by ring)]
  dsimp only [Gσ, Gμ, fourierIndLp]
  rw [Lp.inner_fourier_eq, inner_toLp_eq_integral (memLp_indicator_Ioi hμ)
      (memLp_indicator_Ioi hσ),
    show (fun t : ℝ ↦ star (Set.indicator (Ioi (0 : ℝ)) μ t) *
        Set.indicator (Ioi (0 : ℝ)) σ t) =
      Set.indicator (Ioi (0 : ℝ)) (fun t : ℝ ↦ σ t * star (μ t)) from funext fun t ↦ by
        by_cases ht : t ∈ Ioi (0 : ℝ) <;> simp [ht, mul_comm],
    integral_indicator measurableSet_Ioi]
end HalfPlaneLaplace
/-! ### Converse Paley–Wiener Theorem for `H²(ℂ_+)` -/
section ConversePaleyWiener
/-- `L²` Lerch uniqueness on `(0, ∞)`: if `σ ∈ L²(0, ∞)` and `(ℒσ)(w) = 0` for all real
`w > 0`, then `σ = 0` a.e. on `(0, ∞)`. -/
theorem ae_eq_zero_Ioi_of_forall_halfPlaneLaplace_eq_zero {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ))))
    (hlap : ∀ w : ℝ, 0 < w → halfPlaneLaplace σ (w : ℂ) = 0) :
    σ =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by
  let h : ℝ → ℂ := hσ.aestronglyMeasurable.mk σ
  have h_ae : σ =ᵐ[volume.restrict (Ioi (0 : ℝ))] h := hσ.aestronglyMeasurable.ae_eq_mk
  have hh_mem : MemLp h 2 (volume.restrict (Ioi (0 : ℝ))) := hσ.ae_eq h_ae
  let g : ℝ → ℂ := fun u ↦ h (-Real.log u)
  have hf' : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-t)) (Ioi (0 : ℝ)) t :=
    fun t _ ↦ by simpa using ((hasDerivAt_id t).neg.exp).hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi (0 : ℝ)) := fun _ _ _ _ ht ↦ by
    simpa using Real.exp_injective ht
  have himg : (fun t : ℝ ↦ Real.exp (-t)) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext u; refine ⟨fun ⟨t, ht, hu⟩ ↦ hu ▸ ⟨Real.exp_pos _,
      Real.exp_lt_one_iff.mpr (by linarith [mem_Ioi.mp ht])⟩, fun ⟨hu0, hu1⟩ ↦
      ⟨-Real.log u, neg_pos.mpr (Real.log_neg hu0 hu1), by simp [Real.exp_log hu0]⟩⟩
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (hσ.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp
      Real.measurable_log.neg).aestronglyMeasurable
  have hg_mem : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [memLp_two_iff_integrable_sq_norm hg_meas]; refine ⟨hg_meas.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _), ← himg,
      lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hf' hinj]
    refine (lintegral_mono_ae ?_).trans_lt (by
      have he := (integrable_sq_of_memLp_Ioi hh_mem).hasFiniteIntegral
      rwa [← hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)])
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    simp only [g, neg_neg, Real.log_exp, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (by positivity)
      (ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by linarith)))
  have hmom :
      ∀ n : ℕ, ∫ u in Ioo (0 : ℝ) 1, (algebraMap ℝ ℂ u) ^ n * g u = 0 := fun n ↦ by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf' hinj]
    have heq : ∫ t in Ioi (0 : ℝ), |-Real.exp (-t)| •
          ((algebraMap ℝ ℂ (Real.exp (-t))) ^ n * g (Real.exp (-t))) =
        ∫ t in Ioi (0 : ℝ), σ t * exp (-(((n + 1 : ℝ) : ℂ) * (t : ℂ))) := by
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp h_ae] with t ht htm
      simp only [g, abs_neg, abs_of_pos (Real.exp_pos _), Real.log_exp, neg_neg,
        Complex.coe_algebraMap, Complex.real_smul, Complex.ofReal_exp, ofReal_neg]
      rw [← ht htm, ← exp_natCast_mul]
      calc cexp (-(t : ℂ)) * (cexp ((n : ℂ) * -(t : ℂ)) * σ t)
          = σ t * (cexp (-(t : ℂ)) * cexp ((n : ℂ) * -(t : ℂ))) := by ring
        _ = σ t * cexp (-(((n + 1 : ℝ) : ℂ) * (t : ℂ))) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
    have h0 := hlap (n + 1 : ℝ) (by positivity)
    rw [halfPlaneLaplace_def] at h0; rw [heq, ← h0]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by congr 2; push_cast; ring
  have hg0 := TauCeti.ae_eq_zero_of_forall_moment_eq_zero_of_exists_integrable_exp
    ⟨1, one_pos, (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self⟩ hg_mem hmom
  have hint_pos : ∫ t in Ioi (0 : ℝ), Real.exp (-t) * ‖h t‖ = 0 := by
    have h0 : ∫ u in Ioo (0 : ℝ) 1, ‖g u‖ = 0 :=
      integral_eq_zero_of_ae (hg0.mono fun u hu ↦ by simp [hu])
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf' hinj] at h0
    rwa [show ∫ t in Ioi (0 : ℝ), |-Real.exp (-t)| • ‖g (Real.exp (-t))‖ =
        ∫ t in Ioi (0 : ℝ), Real.exp (-t) * ‖h t‖ from
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        simp [g, abs_of_pos (Real.exp_pos _), smul_eq_mul]] at h0
  have hint_f : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * ‖h t‖) (Ioi (0 : ℝ)) :=
    (integrableOn_mul_exp_neg_of_memLp hh_mem (z := (1 : ℂ)) (by simp)).norm.congr
      (ae_of_all _ fun t ↦ by simp [Complex.norm_exp, mul_comm])
  exact h_ae.trans (((setIntegral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun t ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hint_f).mp
      hint_pos).mono fun t ht ↦ by simpa [Pi.zero_apply, (Real.exp_pos (-t)).ne'] using ht)
/-- Uniqueness of the `L²(0, ∞)` representing function for `halfPlaneLaplace` on
`openRightHalfPlane`. -/
theorem ae_eq_Ioi_of_halfPlaneLaplace_eq {σ₁ σ₂ : ℝ → ℂ}
    (hσ₁ : MemLp σ₁ 2 (volume.restrict (Ioi (0 : ℝ))))
    (hσ₂ : MemLp σ₂ 2 (volume.restrict (Ioi (0 : ℝ))))
    (heq : ∀ z ∈ openRightHalfPlane, halfPlaneLaplace σ₁ z = halfPlaneLaplace σ₂ z) :
    σ₁ =ᵐ[volume.restrict (Ioi (0 : ℝ))] σ₂ :=
  (ae_eq_zero_Ioi_of_forall_halfPlaneLaplace_eq_zero (hσ₁.sub hσ₂) fun w hw ↦ by
    rw [halfPlaneLaplace_sub hσ₁ hσ₂ (by simpa using hw), heq _ (by simpa using hw),
      sub_self]).mono fun _ ht ↦ sub_eq_zero.mp ht
private lemma isInHalfPlaneHardy_inv_add_pos_mul {F : ℂ → ℂ} (hF : IsInHalfPlaneHardy F)
    {w : ℝ} (hw : 0 < w) : IsInHalfPlaneHardy (fun s : ℂ ↦ (s + (w : ℂ))⁻¹ * F s) := by
  have hne : ∀ s ∈ closedRightHalfPlane, s + (w : ℂ) ≠ 0 := fun s hs h0 ↦ by
    have hre := congrArg Complex.re h0; simp only [add_re, ofReal_re, zero_re] at hre
    linarith [mem_closedRightHalfPlane_iff.mp hs]
  have hinv_le : ∀ s ∈ closedRightHalfPlane,
      ‖(s + (w : ℂ))⁻¹‖ ≤ w⁻¹ := fun s hs ↦ by
    rw [norm_inv]; exact inv_anti₀ hw ((show w ≤ (s + (w : ℂ)).re by
      simp only [add_re, ofReal_re]; linarith [mem_closedRightHalfPlane_iff.mp hs]).trans
      (Complex.re_le_norm _))
  have hmem_i : ∀ y : ℝ, I * (y : ℂ) ∈ closedRightHalfPlane := fun _ ↦ by
    simp [mem_closedRightHalfPlane_iff]
  have hmem_v : ∀ {η : ℝ}, 0 ≤ η → ∀ y : ℝ,
      ↑η + I * (y : ℂ) ∈ closedRightHalfPlane := fun hη _ ↦ by
    simp [mem_closedRightHalfPlane_iff, hη]
  obtain ⟨M, hM⟩ := hF.exists_uniform_bound
  have hK0 : Continuous (fun y : ℝ ↦ (I * (y : ℂ) + (w : ℂ))⁻¹) :=
    ((continuous_const.mul continuous_ofReal).add continuous_const).inv₀
      fun y ↦ hne _ (hmem_i y)
  have hKη : ∀ {η : ℝ}, 0 ≤ η →
      Continuous (fun y : ℝ ↦ (↑η + I * (y : ℂ) + (w : ℂ))⁻¹) :=
    fun hη ↦ ((continuous_const.add (continuous_const.mul continuous_ofReal)).add
      continuous_const).inv₀ fun y ↦ hne _ (hmem_v hη y)
  rw [isInHalfPlaneHardy_def]
  refine ⟨((differentiableOn_id.add (differentiableOn_const (w : ℂ))).inv fun s hs ↦
      hne s (openRightHalfPlane_subset_closedRightHalfPlane hs)).mul hF.differentiableOn,
    ⟨(w⁻¹) ^ 2 * M, fun η hη ↦ ?_⟩,
    ⟨hK0.aestronglyMeasurable.mul hF.aestronglyMeasurable_boundary, ?_⟩, ?_⟩
  · have hdom := (hM η hη).1.const_mul ((w⁻¹) ^ 2)
    have hpt : ∀ y : ℝ,
        ‖(↑η + I * (y : ℂ) + (w : ℂ))⁻¹ * F (↑η + I * (y : ℂ))‖ ^ 2 ≤
          (w⁻¹) ^ 2 * ‖F (↑η + I * (y : ℂ))‖ ^ 2 := fun y ↦ by
      rw [norm_mul, mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
        (hinv_le _ (hmem_v hη.le y)) 2) (sq_nonneg _)
    have hint_η := hdom.mono' (((hKη hη.le).aestronglyMeasurable.mul
      (hF.continuous_vertical hη).aestronglyMeasurable).norm.pow 2) (ae_of_all _ fun y ↦ by
        change ‖‖(↑η + I * (y : ℂ) + (w : ℂ))⁻¹ *
          F (↑η + I * (y : ℂ))‖ ^ 2‖ ≤ _
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt y)
    exact ⟨hint_η, (integral_mono hint_η hdom hpt).trans ((integral_const_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left (hM η hη).2 (sq_nonneg _)))⟩
  · exact (hF.integrable_sq_boundary.const_mul ((w⁻¹) ^ 2)).mono'
      ((hK0.aestronglyMeasurable.mul hF.aestronglyMeasurable_boundary).norm.pow 2)
      (ae_of_all _ fun y ↦ by
        change ‖‖(I * (y : ℂ) + (w : ℂ))⁻¹ * F (I * (y : ℂ))‖ ^ 2‖ ≤ _
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
          (hinv_le _ (hmem_i y)) 2) (sq_nonneg _))
  · refine squeeze_zero_norm' (a := fun η : ℝ ↦
      (2 * (w⁻¹) ^ 2 * ∫ y : ℝ, ‖F (↑η + I * (y : ℂ)) - F (I * (y : ℂ))‖ ^ 2) +
        2 * (η * (w⁻¹) ^ 2) ^ 2 * ∫ y : ℝ, ‖F (I * (y : ℂ))‖ ^ 2) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      have hdom1 := (hF.integrable_sq_sub_boundary hη).const_mul (2 * (w⁻¹) ^ 2)
      have hdom2 := hF.integrable_sq_boundary.const_mul (2 * (η * (w⁻¹) ^ 2) ^ 2)
      have hpt : ∀ y : ℝ,
          ‖(↑η + I * (y : ℂ) + (w : ℂ))⁻¹ * F (↑η + I * (y : ℂ)) -
              (I * (y : ℂ) + (w : ℂ))⁻¹ * F (I * (y : ℂ))‖ ^ 2 ≤
            2 * (w⁻¹) ^ 2 * ‖F (↑η + I * (y : ℂ)) - F (I * (y : ℂ))‖ ^ 2 +
              2 * (η * (w⁻¹) ^ 2) ^ 2 * ‖F (I * (y : ℂ))‖ ^ 2 := fun y ↦ by
        have hKdiff :
            ‖(↑η + I * (y : ℂ) + (w : ℂ))⁻¹ - (I * (y : ℂ) + (w : ℂ))⁻¹‖ ≤
              η * (w⁻¹) ^ 2 := by
          rw [show (↑η + I * (y : ℂ) + (w : ℂ))⁻¹ - (I * (y : ℂ) + (w : ℂ))⁻¹ =
              -(↑η : ℂ) * (↑η + I * (y : ℂ) + (w : ℂ))⁻¹ *
                (I * (y : ℂ) + (w : ℂ))⁻¹ by
                field_simp [hne _ (hmem_v hη.le y), hne _ (hmem_i y)]; ring,
            norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hη.le, sq,
            ← mul_assoc]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hinv_le _ (hmem_v hη.le y)) hη.le)
            (hinv_le _ (hmem_i y)) (norm_nonneg _) (by positivity)
        rw [show (↑η + I * (y : ℂ) + (w : ℂ))⁻¹ * F (↑η + I * (y : ℂ)) -
            (I * (y : ℂ) + (w : ℂ))⁻¹ * F (I * (y : ℂ)) =
            (↑η + I * (y : ℂ) + (w : ℂ))⁻¹ *
                (F (↑η + I * (y : ℂ)) - F (I * (y : ℂ))) +
              ((↑η + I * (y : ℂ) + (w : ℂ))⁻¹ - (I * (y : ℂ) + (w : ℂ))⁻¹) *
                F (I * (y : ℂ)) by ring]
        refine norm_add_sq_le.trans (add_le_add ?_ ?_)
        · rw [norm_mul, mul_pow, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hinv_le _ (hmem_v hη.le y)) 2) zero_le_two)
            (sq_nonneg _)
        · rw [norm_mul, mul_pow, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hKdiff 2) zero_le_two) (sq_nonneg _)
      have hint_sub := (hdom1.add hdom2).mono' ((((hKη hη.le).aestronglyMeasurable.mul
        (hF.continuous_vertical hη).aestronglyMeasurable).sub
        (hK0.aestronglyMeasurable.mul hF.aestronglyMeasurable_boundary)).norm.pow 2)
        (ae_of_all _ fun y ↦ by
          change ‖‖(↑η + I * (y : ℂ) + (w : ℂ))⁻¹ * F (↑η + I * (y : ℂ)) -
            (I * (y : ℂ) + (w : ℂ))⁻¹ * F (I * (y : ℂ))‖ ^ 2‖ ≤ _
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt y)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact (integral_mono hint_sub (hdom1.add hdom2) hpt).trans_eq
        (by dsimp only [Pi.add_apply]; rw [integral_add hdom1 hdom2, integral_const_mul,
          integral_const_mul])
    · have ht1 := hF.tendsto_boundary.const_mul (2 * (w⁻¹) ^ 2)
      have hid := (continuous_id.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      have ht2 := (((hid.mul_const ((w⁻¹) ^ 2)).pow 2).const_mul 2).mul_const
        (∫ y : ℝ, ‖F (I * (y : ℂ))‖ ^ 2)
      have h0 : 2 * (w⁻¹) ^ 2 * 0 + 2 * (id (0 : ℝ) * (w⁻¹) ^ 2) ^ 2 *
          ∫ y : ℝ, ‖F (I * (y : ℂ))‖ ^ 2 = 0 := by dsimp; ring
      have hadd := ht1.add ht2; rwa [h0] at hadd
private lemma integral_add_pos_mul_boundary_eq_zero {F : ℂ → ℂ} (hF : IsInHalfPlaneHardy F)
    {w : ℝ} (hw : 0 < w) :
    ∫ y : ℝ, ((w : ℂ) + I * (y : ℂ))⁻¹ * F (I * (y : ℂ)) = 0 := by
  have hw_mem : (w : ℂ) ∈ openRightHalfPlane := by simpa [mem_openRightHalfPlane_iff] using hw
  let G : ℂ → ℂ := fun s ↦ (s + (w : ℂ))⁻¹ * F s
  have hG : IsInHalfPlaneHardy G := isInHalfPlaneHardy_inv_add_pos_mul hF hw
  have h1 := integral_inv_sub_smul_imagAxisMeasure hF hw_mem
  have h2 := integral_inv_sub_smul_imagAxisMeasure hG hw_mem
  have hint1 := integrable_imagAxisMeasure_iff.mp
    (integrable_inv_sub_smul_imagAxisMeasure hF hw_mem)
  have hint2 := integrable_imagAxisMeasure_iff.mp
    (integrable_inv_sub_smul_imagAxisMeasure hG hw_mem)
  rw [integral_imagAxisMeasure_eq, Complex.real_smul] at h1 h2
  simp_rw [smul_eq_mul] at h1 h2 hint1 hint2
  have hw_ne : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have h2w_ne : (2 * (w : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hw_ne
  have hpf : ∀ y : ℝ, ((w : ℂ) - I * (y : ℂ))⁻¹ * G (I * (y : ℂ)) =
      (2 * (w : ℂ))⁻¹ * (((w : ℂ) - I * (y : ℂ))⁻¹ * F (I * (y : ℂ))) +
        (2 * (w : ℂ))⁻¹ *
          (((w : ℂ) + I * (y : ℂ))⁻¹ * F (I * (y : ℂ))) := fun y ↦ by
    have hm : (w : ℂ) - I * (y : ℂ) ≠ 0 := fun h0 ↦
      hw.ne' (by simpa [sub_eq_zero] using congrArg Complex.re h0)
    have hp : I * (y : ℂ) + (w : ℂ) ≠ 0 := fun h0 ↦ by
      have h := congrArg Complex.re h0; simp at h; linarith
    have hp' : (w : ℂ) + I * (y : ℂ) ≠ 0 := by rwa [add_comm] at hp
    dsimp only [G]; field_simp [hm, hp, hp', hw_ne]; ring
  have hint_plus :
      Integrable (fun y : ℝ ↦ ((w : ℂ) + I * (y : ℂ))⁻¹ * F (I * (y : ℂ))) volume := by
    rw [show (fun y : ℝ ↦ ((w : ℂ) + I * (y : ℂ))⁻¹ * F (I * (y : ℂ))) =
      fun y : ℝ ↦ (2 * (w : ℂ)) * (((w : ℂ) - I * (y : ℂ))⁻¹ * G (I * (y : ℂ)) -
        (2 * (w : ℂ))⁻¹ * (((w : ℂ) - I * (y : ℂ))⁻¹ * F (I * (y : ℂ)))) by
      ext y; rw [hpf y]; field_simp [hw_ne]; ring]
    exact (hint2.sub (hint1.const_mul ((2 * (w : ℂ))⁻¹))).const_mul (2 * (w : ℂ))
  simp_rw [hpf] at h2
  rw [integral_add (hint1.const_mul _) (hint_plus.const_mul _), integral_const_mul,
    integral_const_mul, show G (w : ℂ) = (2 * (w : ℂ))⁻¹ * F (w : ℂ) by
      dsimp [G]; rw [← two_mul], ← h1] at h2
  have hpi_ne : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (inv_pos.mpr Real.two_pi_pos).ne'
  have hlin : (2 * (w : ℂ))⁻¹ * ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
      ∫ y : ℝ, ((w : ℂ) + I * (y : ℂ))⁻¹ * F (I * (y : ℂ))) = 0 := by
    linear_combination h2
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left (inv_ne_zero h2w_ne))).resolve_left
    hpi_ne
private lemma fourier_exp_neg_Ioi {z : ℂ} (hz : z ∈ openRightHalfPlane) (ξ : ℝ) :
    𝓕 (Set.indicator (Ioi (0 : ℝ)) (fun t : ℝ ↦ exp (-z * (t : ℂ)))) ξ =
      (z + 2 * (Real.pi : ℂ) * I * (ξ : ℂ))⁻¹ := by
  rw [Real.fourier_real_eq_integral_exp_smul,
    show (∫ t : ℝ, exp (↑(-2 * Real.pi * t * ξ) * I) •
        Set.indicator (Ioi (0 : ℝ)) (fun t : ℝ ↦ exp (-z * (t : ℂ))) t) =
      ∫ t in Ioi (0 : ℝ), exp (-(z + 2 * (Real.pi : ℂ) * I * (ξ : ℂ)) * (t : ℂ)) by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_); dsimp only
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht, indicator_of_mem ht, smul_eq_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    · simp [ht],
    integral_exp_mul_complex_Ioi (a := -(z + 2 * (Real.pi : ℂ) * I * (ξ : ℂ)))
      (by simp [mem_openRightHalfPlane_iff.mp hz]) 0]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, neg_div, div_neg, neg_neg, one_div]
private lemma fourier_exp_pos_Iio {w : ℝ} (hw : 0 < w) (ξ : ℝ) :
    𝓕 (Set.indicator (Iio (0 : ℝ)) (fun t : ℝ ↦ exp ((w : ℂ) * (t : ℂ)))) ξ =
      ((w : ℂ) - 2 * (Real.pi : ℂ) * I * (ξ : ℂ))⁻¹ := by
  rw [Real.fourier_real_eq_integral_exp_smul,
    show (∫ t : ℝ, exp (↑(-2 * Real.pi * t * ξ) * I) •
        Set.indicator (Iio (0 : ℝ)) (fun t : ℝ ↦ exp ((w : ℂ) * (t : ℂ))) t) =
      ∫ t in Iio (0 : ℝ),
        exp (((w : ℂ) - 2 * (Real.pi : ℂ) * I * (ξ : ℂ)) * (t : ℂ)) by
    rw [← integral_indicator measurableSet_Iio]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_); dsimp only
    by_cases ht : t ∈ Iio (0 : ℝ)
    · rw [indicator_of_mem ht, indicator_of_mem ht, smul_eq_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    · simp [ht], ← integral_Iic_eq_integral_Iio,
    integral_exp_mul_complex_Iic (a := (w : ℂ) - 2 * (Real.pi : ℂ) * I * (ξ : ℂ))
      (by simp [hw]) 0]
  simp [one_div]
private lemma fourierInv_boundary_ae_zero_Iio {F : ℂ → ℂ} (hF : IsInHalfPlaneHardy F)
    {g : ℝ → ℂ} (hg_eq : g = fun ξ ↦ F (I * ((2 * Real.pi * ξ : ℝ) : ℂ)))
    (hg_mem : MemLp g 2 volume) :
    ((𝓕⁻ (hg_mem.toLp g) : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume.restrict (Iio 0)]
      (0 : ℝ → ℂ) := by
  let G : Lp ℂ 2 volume := hg_mem.toLp g; let FInv : Lp ℂ 2 volume := 𝓕⁻ G
  have hFInv : 𝓕 FInv = G := FourierInvPair.fourier_fourierInv_eq G
  have hlap0 : ∀ w : ℝ, 0 < w → ∫ t in Ioi (0 : ℝ),
      (FInv (-t) : ℂ) * exp (-(w : ℂ) * (t : ℂ)) = 0 := fun w hw ↦ by
    let ew : ℝ → ℂ :=
      Set.indicator (Iio (0 : ℝ)) (fun t : ℝ ↦ exp ((w : ℂ) * (t : ℂ)))
    have hew_int : Integrable ew volume := by
      rw [integrable_indicator_iff measurableSet_Iio, ← integrableOn_Iic_iff_integrableOn_Iio]
      exact integrableOn_exp_mul_complex_Iic (by simp [hw]) 0
    have hew_mem : MemLp ew 2 volume := by
      rw [memLp_indicator_iff_restrict measurableSet_Iio.nullMeasurableSet,
        memLp_two_iff_integrable_sq_norm (Continuous.aestronglyMeasurable (by fun_prop)),
        show (fun t : ℝ ↦ ‖exp ((w : ℂ) * (t : ℂ))‖ ^ 2) =
            fun t : ℝ ↦ Real.exp ((2 * w) * t) by
          ext t; rw [norm_exp, ← Real.exp_natCast_mul]
          simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, Nat.cast_ofNat]; ring_nf]
      change IntegrableOn (fun t : ℝ ↦ Real.exp ((2 * w) * t)) (Iio (0 : ℝ))
      rw [← integrableOn_Iic_iff_integrableOn_Iio]
      exact integrableOn_exp_mul_Iic (by linarith) 0
    have hinner : ⟪hew_mem.toLp ew, FInv⟫_ℂ = 0 := by
      rw [← Lp.inner_fourier_eq, hFInv, inner_Lp_eq_integral]
      have hae : (fun ξ : ℝ ↦
            star ((𝓕 (hew_mem.toLp ew) : Lp ℂ 2 volume) ξ) * G ξ) =ᵐ[volume]
          fun ξ : ℝ ↦ ((w : ℂ) + I * ((2 * Real.pi * ξ : ℝ) : ℂ))⁻¹ * g ξ := by
        filter_upwards [hew_int.coeFn_fourier_toLp hew_mem, hg_mem.coeFn_toLp] with ξ h1 h2
        rw [h1, h2, fourier_exp_pos_Iio hw ξ]
        simp only [Complex.star_def, map_inv₀, map_sub, map_mul, map_ofNat, Complex.conj_ofReal,
          Complex.conj_I]; congr 2; push_cast; ring
      rw [integral_congr_ae hae, show ∫ ξ : ℝ,
            ((w : ℂ) + I * ((2 * Real.pi * ξ : ℝ) : ℂ))⁻¹ * g ξ =
          (2 * Real.pi)⁻¹ •
            ∫ y : ℝ, ((w : ℂ) + I * (y : ℂ))⁻¹ * F (I * (y : ℂ)) by
        simpa [hg_eq, abs_of_pos Real.two_pi_pos] using Measure.integral_comp_mul_left
          (fun y : ℝ ↦ ((w : ℂ) + I * (y : ℂ))⁻¹ * F (I * (y : ℂ))) (2 * Real.pi),
        integral_add_pos_mul_boundary_eq_zero hF hw, smul_zero]
    have hinner_val : ⟪hew_mem.toLp ew, FInv⟫_ℂ =
        ∫ t in Iio (0 : ℝ), (FInv t : ℂ) * exp ((w : ℂ) * (t : ℂ)) := by
      rw [inner_Lp_eq_integral (hew_mem.toLp ew) FInv]
      refine (integral_congr_ae ?_).trans (integral_indicator measurableSet_Iio)
      filter_upwards [hew_mem.coeFn_toLp] with t ht; rw [ht]
      by_cases htm : t ∈ Iio (0 : ℝ) <;> simp [ew, htm, mul_comm, ← Complex.exp_conj]
    have hcomp :=
      integral_comp_neg_Ioi 0 (fun t : ℝ ↦ (FInv t : ℂ) * exp ((w : ℂ) * (t : ℂ)))
    rw [neg_zero, integral_Iic_eq_integral_Iio] at hcomp
    rw [hinner_val, ← hcomp] at hinner; simpa [mul_neg, neg_mul] using hinner
  have hmp : ∀ {s t : Set ℝ}, MeasurableSet t → s = Neg.neg ⁻¹' t →
      MeasurePreserving Neg.neg (volume.restrict s) (volume.restrict t) := fun ht hs ↦
    ⟨measurable_neg, by
      rw [hs, ← Measure.restrict_map measurable_neg ht, Measure.map_neg_eq_self]⟩
  exact ((hmp measurableSet_Ioi (by ext t; simp)).quasiMeasurePreserving.ae_eq_comp
    (ae_eq_zero_Ioi_of_forall_halfPlaneLaplace_eq_zero (((Lp.memLp FInv).restrict (Iio 0)
      ).comp_measurePreserving (hmp measurableSet_Iio (by ext t; simp))) hlap0)).mono
      fun t ht ↦ by simpa using ht
/-- **Converse Paley–Wiener Theorem for `H²(ℂ_+)`**: every `F ∈ H²(ℂ_+; ℂ)` is the
unilateral Laplace transform of a unique (a.e. on `(0, ∞)`) `σ ∈ L²(0, ∞)`, with exact
Plancherel isometry `halfPlaneHardyNormSq F = ∫₀^∞ ‖σ(t)‖² dt` and boundary trace. -/
theorem paleyWiener_converse {F : ℂ → ℂ} (hF : IsInHalfPlaneHardy F) :
    ∃ σ : ℝ → ℂ, MemLp σ 2 (volume.restrict (Ioi (0 : ℝ))) ∧
      (∀ z ∈ openRightHalfPlane, F z = halfPlaneLaplace σ z) ∧
      halfPlaneHardyNormSq F = ∫ t in Ioi (0 : ℝ), ‖σ t‖ ^ 2 ∧
      (∀ᵐ y : ℝ, F (I * (y : ℂ)) = halfPlaneLaplaceExt σ (I * (y : ℂ))) ∧
      (∀ μ : ℝ → ℂ, MemLp μ 2 (volume.restrict (Ioi (0 : ℝ))) →
        (∀ z ∈ openRightHalfPlane, F z = halfPlaneLaplace μ z) →
        μ =ᵐ[volume.restrict (Ioi (0 : ℝ))] σ) := by
  let g : ℝ → ℂ := fun ξ ↦ F (I * ((2 * Real.pi * ξ : ℝ) : ℂ))
  have hg_meas : AEStronglyMeasurable g volume :=
    (hF.aestronglyMeasurable_boundary.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_div (inv_ne_zero Real.two_pi_pos.ne'))).congr
      (ae_of_all _ fun ξ ↦ by dsimp [g]; congr 2; push_cast; field_simp [Real.pi_pos.ne'])
  have hg_mem : MemLp g 2 volume := (memLp_two_iff_integrable_sq_norm hg_meas).mpr
    (hF.integrable_sq_boundary.comp_mul_left' Real.two_pi_pos.ne')
  let G : Lp ℂ 2 volume := hg_mem.toLp g; let FInv : Lp ℂ 2 volume := 𝓕⁻ G
  have hFInv : 𝓕 FInv = G := FourierInvPair.fourier_fourierInv_eq G
  have hFInv_vanish := fourierInv_boundary_ae_zero_Iio hF rfl hg_mem
  let σ : ℝ → ℂ := Set.indicator (Ioi (0 : ℝ)) (FInv : ℝ → ℂ)
  have hσ_full : MemLp σ 2 volume := memLp_indicator_Ioi ((Lp.memLp FInv).restrict (Ioi 0))
  have hσ_mem : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ))) := hσ_full.restrict (Ioi 0)
  have hFInv_eq_σ : (FInv : ℝ → ℂ) =ᵐ[volume] σ := by
    have hnot : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ))ᶜ, (FInv : ℝ → ℂ) t = 0 := by
      have hc : (Ioi (0 : ℝ))ᶜ = Iio (0 : ℝ) ∪ {(0 : ℝ)} := by ext t; simp
      rw [hc, ae_restrict_union_iff]; refine ⟨hFInv_vanish, ?_⟩
      rw [ae_iff, Measure.restrict_apply' (measurableSet_singleton (0 : ℝ))]
      exact measure_mono_null Set.inter_subset_right
        (measure_singleton (μ := (volume : Measure ℝ)) (0 : ℝ))
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi.compl).mp hnot] with t ht2
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · simp [σ, ht]
    · simp [σ, ht, ht2 ht]
  have htoLp_eq : hσ_full.toLp σ = FInv := by
    ext1; exact hσ_full.coeFn_toLp.trans hFInv_eq_σ.symm
  have hrep : ∀ z ∈ openRightHalfPlane, F z = halfPlaneLaplace σ z := fun z hz ↦ by
    let kz : ℝ → ℂ := Set.indicator (Ioi (0 : ℝ)) (fun t ↦ exp (-star z * (t : ℂ)))
    have hkz_int : Integrable kz volume := (integrable_indicator_iff measurableSet_Ioi).mpr
      (integrableOn_exp_mul_complex_Ioi (by simp [mem_openRightHalfPlane_iff.mp hz]) 0)
    have hkz_mem : MemLp kz 2 volume :=
      memLp_indicator_Ioi (memLp_exp_neg_Ioi (by simpa [mem_openRightHalfPlane_iff] using hz))
    have h1 : halfPlaneLaplace σ z = ⟪hkz_mem.toLp kz, FInv⟫_ℂ := by
      rw [← htoLp_eq, inner_toLp_eq_integral hkz_mem hσ_full, halfPlaneLaplace_def,
        show (fun t : ℝ ↦ star (kz t) * σ t) =
          Set.indicator (Ioi (0 : ℝ)) (fun t : ℝ ↦ σ t * exp (-z * (t : ℂ))) from
          funext fun t ↦ by by_cases ht : t ∈ Ioi (0 : ℝ) <;> simp [kz, ht, mul_comm,
            ← Complex.exp_conj], integral_indicator measurableSet_Ioi]
    have h2 : ⟪hkz_mem.toLp kz, FInv⟫_ℂ = F z := by
      rw [← Lp.inner_fourier_eq, hFInv, ← integral_inv_sub_smul_imagAxisMeasure hF hz,
        integral_imagAxisMeasure_eq, Complex.real_smul, inner_Lp_eq_integral]
      simp_rw [smul_eq_mul]
      have hae : (fun ξ : ℝ ↦
            star ((𝓕 (hkz_mem.toLp kz) : Lp ℂ 2 volume) ξ) * G ξ) =ᵐ[volume]
          fun ξ : ℝ ↦ (z - I * ((2 * Real.pi * ξ : ℝ) : ℂ))⁻¹ * g ξ := by
        filter_upwards [hkz_int.coeFn_fourier_toLp hkz_mem, hg_mem.coeFn_toLp] with ξ h1 h2
        rw [h1, h2, fourier_exp_neg_Ioi (by simpa [mem_openRightHalfPlane_iff] using hz) ξ]
        simp only [Complex.star_def, map_inv₀, map_add, map_mul, map_ofNat, Complex.conj_ofReal,
          Complex.conj_I, Complex.conj_conj]; push_cast; ring
      rw [integral_congr_ae hae, show ∫ ξ : ℝ,
            (z - I * ((2 * Real.pi * ξ : ℝ) : ℂ))⁻¹ * g ξ =
          (2 * Real.pi)⁻¹ • ∫ y : ℝ, (z - I * (y : ℂ))⁻¹ * F (I * (y : ℂ)) by
        simpa [g, abs_of_pos Real.two_pi_pos] using Measure.integral_comp_mul_left
          (fun y : ℝ ↦ (z - I * (y : ℂ))⁻¹ * F (I * (y : ℂ))) (2 * Real.pi),
        Complex.real_smul]
    rw [h1, h2]
  have hnorm : halfPlaneHardyNormSq F = ∫ t in Ioi (0 : ℝ), ‖σ t‖ ^ 2 := by
    rw [halfPlaneHardyNormSq_eq_integral, ← show ∫ ξ : ℝ, ‖g ξ‖ ^ 2 =
        (2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖F (I * (y : ℂ))‖ ^ 2 by
      simpa [g, smul_eq_mul, abs_of_pos Real.two_pi_pos] using
        Measure.integral_comp_mul_left (fun y : ℝ ↦ ‖F (I * (y : ℂ))‖ ^ 2) (2 * Real.pi),
      integral_norm_sq_eq_norm_toLp_sq hg_mem]
    change ‖G‖ ^ 2 = _
    rw [← hFInv, Lp.norm_fourier_eq, ← htoLp_eq, ← integral_norm_sq_eq_norm_toLp_sq hσ_full]
    conv_lhs =>
      rw [show (fun t : ℝ ↦ ‖σ t‖ ^ 2) =
          Set.indicator (Ioi (0 : ℝ)) (fun t : ℝ ↦ ‖σ t‖ ^ 2) from
          funext fun t ↦ by by_cases ht : t ∈ Ioi (0 : ℝ) <;> simp [σ, ht],
        integral_indicator measurableSet_Ioi]
  have hbdry : ∀ᵐ y : ℝ, F (I * (y : ℂ)) = halfPlaneLaplaceExt σ (I * (y : ℂ)) := by
    filter_upwards [(quasiMeasurePreserving_div Real.two_pi_pos.ne').ae_eq_comp
      hg_mem.coeFn_toLp.symm] with y hy
    have hF_eq : fourierIndLp hσ_mem = G := by
      rw [← hFInv, ← htoLp_eq]; dsimp only [fourierIndLp]; congr 1; ext1
      filter_upwards [(memLp_indicator_Ioi hσ_mem).coeFn_toLp, hσ_full.coeFn_toLp] with t h1 h2
      rw [h1, h2]; by_cases ht : t ∈ Ioi (0 : ℝ) <;> simp [σ, ht]
    rw [halfPlaneLaplaceExt_imagAxisParam, halfPlaneLaplaceBoundary_eq_of_memLp hσ_mem, hF_eq,
      ← show g (y / (2 * Real.pi)) = F (I * (y : ℂ)) by
        simp only [g]; congr 2; field_simp [Real.two_pi_pos.ne']]
    exact hy
  exact ⟨σ, hσ_mem, hrep, hnorm, hbdry, fun μ hμ hμ_eq ↦ ae_eq_Ioi_of_halfPlaneLaplace_eq
    hμ hσ_mem fun z hz ↦ (hμ_eq z hz).symm.trans (hrep z hz)⟩
/-- Vertical `L²` norms of any `F ∈ H²(ℂ_+; ℂ)` are antitone in the abscissa `x > 0`. -/
theorem IsInHalfPlaneHardy.antitoneOn_integral_norm_sq {F : ℂ → ℂ}
    (hF : IsInHalfPlaneHardy F) : AntitoneOn
      (fun x : ℝ ↦ ∫ y : ℝ, ‖F ((x : ℂ) + I * (y : ℂ))‖ ^ 2) (Ioi (0 : ℝ)) := by
  obtain ⟨σ, hσ, hrep, _, _, _⟩ := paleyWiener_converse hF
  intro x₁ hx₁ x₂ hx₂ hle; dsimp only
  rw [show (fun y : ℝ ↦ ‖F ((x₁ : ℂ) + I * (y : ℂ))‖ ^ 2) = fun y : ℝ ↦
        ‖halfPlaneLaplace σ ((x₁ : ℂ) + I * (y : ℂ))‖ ^ 2 from funext fun y ↦ by
        rw [hrep _ (by simpa [mem_openRightHalfPlane_iff] using hx₁)],
    show (fun y : ℝ ↦ ‖F ((x₂ : ℂ) + I * (y : ℂ))‖ ^ 2) = fun y : ℝ ↦
        ‖halfPlaneLaplace σ ((x₂ : ℂ) + I * (y : ℂ))‖ ^ 2 from funext fun y ↦ by
        rw [hrep _ (by simpa [mem_openRightHalfPlane_iff] using hx₂)]]
  exact antitoneOn_integral_norm_halfPlaneLaplace_sq hσ hx₁ hx₂ hle
/-- Vertical `L²` norms of `F ∈ H²(ℂ_+; ℂ)` at `x > 0` are bounded by the boundary norm. -/
theorem IsInHalfPlaneHardy.integral_norm_sq_vertical_le {F : ℂ → ℂ}
    (hF : IsInHalfPlaneHardy F) {x : ℝ} (hx : 0 < x) :
    ∫ y : ℝ, ‖F ((x : ℂ) + I * (y : ℂ))‖ ^ 2 ≤
      ∫ y : ℝ, ‖F (I * (y : ℂ))‖ ^ 2 := by
  obtain ⟨σ, hσ, hrep, hnorm, _, _⟩ := paleyWiener_converse hF
  rw [show (fun y : ℝ ↦ ‖F ((x : ℂ) + I * (y : ℂ))‖ ^ 2) = fun y : ℝ ↦
      ‖halfPlaneLaplace σ ((x : ℂ) + I * (y : ℂ))‖ ^ 2 from funext fun y ↦ by
      rw [hrep _ (by simpa [mem_openRightHalfPlane_iff] using hx)]]
  have hle := integral_norm_halfPlaneLaplace_sq_le hσ hx
  rw [← hnorm, halfPlaneHardyNormSq_eq_integral] at hle
  exact le_of_mul_le_mul_left hle (inv_pos.mpr Real.two_pi_pos)

end ConversePaleyWiener

/-! ### Real-symmetric Hardy subspace -/

section RealHalfPlaneHardy

/-- The real-symmetric Hardy subspace
`H = {F ∈ H²(ℂ_+) : ∀ z ∈ ℂ_+, conj (F z) = F (conj z)}`. -/
def IsRealHalfPlaneHardy (F : ℂ → ℂ) : Prop :=
  IsInHalfPlaneHardy F ∧ ∀ z ∈ openRightHalfPlane, star (F z) = F (star z)
theorem isRealHalfPlaneHardy_def (F : ℂ → ℂ) : IsRealHalfPlaneHardy F ↔
    IsInHalfPlaneHardy F ∧ ∀ z ∈ openRightHalfPlane, star (F z) = F (star z) := Iff.rfl
theorem IsRealHalfPlaneHardy.isInHalfPlaneHardy {F : ℂ → ℂ} (hF : IsRealHalfPlaneHardy F) :
    IsInHalfPlaneHardy F := hF.1
theorem IsRealHalfPlaneHardy.star_apply {F : ℂ → ℂ} (hF : IsRealHalfPlaneHardy F) {z : ℂ}
    (hz : z ∈ openRightHalfPlane) : star (F z) = F (star z) := hF.2 z hz
theorem isRealHalfPlaneHardy_zero : IsRealHalfPlaneHardy (fun _ : ℂ ↦ (0 : ℂ)) :=
  ⟨isInHalfPlaneHardy_zero, fun _ _ ↦ by simp⟩
theorem IsRealHalfPlaneHardy.add {F G : ℂ → ℂ} (hF : IsRealHalfPlaneHardy F)
    (hG : IsRealHalfPlaneHardy G) : IsRealHalfPlaneHardy (fun s ↦ F s + G s) :=
  ⟨hF.1.add hG.1, fun z hz ↦ by simp [hF.2 z hz, hG.2 z hz]⟩
theorem IsRealHalfPlaneHardy.smul_real (r : ℝ) {F : ℂ → ℂ} (hF : IsRealHalfPlaneHardy F) :
    IsRealHalfPlaneHardy (fun s ↦ (r : ℂ) * F s) :=
  ⟨hF.1.smul (r : ℂ), fun z hz ↦ by simp [hF.2 z hz]⟩
theorem IsRealHalfPlaneHardy.neg {F : ℂ → ℂ} (hF : IsRealHalfPlaneHardy F) :
    IsRealHalfPlaneHardy (fun s ↦ -F s) :=
  ⟨hF.1.neg, fun z hz ↦ by simp [hF.2 z hz]⟩
theorem IsRealHalfPlaneHardy.sub {F G : ℂ → ℂ} (hF : IsRealHalfPlaneHardy F)
    (hG : IsRealHalfPlaneHardy G) : IsRealHalfPlaneHardy (fun s ↦ F s - G s) :=
  ⟨hF.1.sub hG.1, fun z hz ↦ by simp [hF.2 z hz, hG.2 z hz]⟩
theorem IsRealHalfPlaneHardy.congr {F G : ℂ → ℂ} (hF : IsRealHalfPlaneHardy F)
    (hFG : EqOn F G closedRightHalfPlane) : IsRealHalfPlaneHardy G :=
  ⟨hF.1.congr hFG, fun z hz ↦ by
    have hz1 : F z = G z := hFG (openRightHalfPlane_subset_closedRightHalfPlane hz)
    have hz2 : F (star z) = G (star z) := hFG (openRightHalfPlane_subset_closedRightHalfPlane
      (by simpa [mem_openRightHalfPlane_iff] using hz))
    rw [← hz2, ← hz1, hF.2 z hz]⟩

/-- Boundary symmetry of `IsRealHalfPlaneHardy`: `star (F (iy)) = F (-iy)` a.e. in `y ∈ ℝ`. -/
theorem IsRealHalfPlaneHardy.star_boundary_ae {F : ℂ → ℂ} (hF : IsRealHalfPlaneHardy F) :
    ∀ᵐ y : ℝ, star (F (I * (y : ℂ))) = F (I * (-y : ℂ)) := by
  let d : ℝ → ℂ := fun y ↦ star (F (I * (y : ℂ))) - F (I * (-y : ℂ))
  have hd_meas : AEStronglyMeasurable d volume :=
    (Complex.conjCLE.continuous.comp_aestronglyMeasurable hF.1.aestronglyMeasurable_boundary).sub
      ((hF.1.aestronglyMeasurable_boundary.comp_measurePreserving
        (Measure.measurePreserving_neg volume)).congr (ae_of_all _ fun y ↦ by simp [ofReal_neg]))
  have hd_sq : Integrable (fun y : ℝ ↦ ‖d y‖ ^ 2) volume :=
    ((((by simpa [norm_star] using hF.1.integrable_sq_boundary :
        Integrable (fun y : ℝ ↦ ‖star (F (I * (y : ℂ)))‖ ^ 2) volume).const_mul 2).add
      ((by simpa [ofReal_neg] using hF.1.integrable_sq_boundary.comp_neg :
        Integrable (fun y : ℝ ↦ ‖F (I * (-y : ℂ))‖ ^ 2) volume).const_mul 2)).mono'
      (hd_meas.norm.pow 2)
      (ae_of_all _ fun _ ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact norm_sub_sq_le))
  have hle : ∀ η : ℝ, 0 < η → ∫ y : ℝ, ‖d y‖ ^ 2 ≤
      4 * ∫ y : ℝ, ‖F (↑η + I * (y : ℂ)) - F (I * (y : ℂ))‖ ^ 2 := fun η hη ↦ by
    have h1 := hF.1.integrable_sq_sub_boundary hη
    have h2 : Integrable
        (fun y : ℝ ↦ ‖F (↑η + I * (-y : ℂ)) - F (I * (-y : ℂ))‖ ^ 2) volume := by
      simpa [ofReal_neg] using h1.comp_neg
    have hpt_le : ∀ y : ℝ, ‖d y‖ ^ 2 ≤
        2 * ‖F (↑η + I * (y : ℂ)) - F (I * (y : ℂ))‖ ^ 2 +
          2 * ‖F (↑η + I * (-y : ℂ)) - F (I * (-y : ℂ))‖ ^ 2 := fun y ↦ by
      have hs := hF.2 (↑η + I * (y : ℂ)) (by simp [mem_openRightHalfPlane_iff, hη])
      rw [show star (↑η + I * (y : ℂ)) = ↑η + I * (-y : ℂ) by
        apply Complex.ext <;> simp] at hs
      rw [show d y = (star (F (I * (y : ℂ))) - star (F (↑η + I * (y : ℂ)))) +
          (F (↑η + I * (-y : ℂ)) - F (I * (-y : ℂ))) by simp only [d, hs]; ring]
      refine norm_add_sq_le.trans (le_of_eq ?_); rw [← star_sub, norm_star, norm_sub_rev]
    refine (integral_mono hd_sq ((h1.const_mul 2).add (h2.const_mul 2)) hpt_le).trans_eq ?_
    dsimp only [Pi.add_apply]
    rw [integral_add (h1.const_mul 2) (h2.const_mul 2), integral_const_mul, integral_const_mul,
      show ∫ y : ℝ, ‖F (↑η + I * (-y : ℂ)) - F (I * (-y : ℂ))‖ ^ 2 =
          ∫ y : ℝ, ‖F (↑η + I * (y : ℂ)) - F (I * (y : ℂ))‖ ^ 2 by
        simpa [ofReal_neg] using integral_neg_eq_self (μ := volume)
          (fun y : ℝ ↦ ‖F (↑η + I * (y : ℂ)) - F (I * (y : ℂ))‖ ^ 2)]
    ring
  have hd_eq0 := le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa using hF.1.tendsto_boundary.const_mul 4)
      (eventually_nhdsWithin_of_forall fun η hη ↦ hle η hη))
    (integral_nonneg fun _ ↦ sq_nonneg _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hd_sq).mp hd_eq0]
    with y hy
  simp only [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero, d, sub_eq_zero] at hy; exact hy

/-- Half-line Hardy norm formula for real-symmetric Hardy functions. -/
theorem IsRealHalfPlaneHardy.halfPlaneHardyNormSq_eq_integral_Ioi {F : ℂ → ℂ}
    (hF : IsRealHalfPlaneHardy F) : halfPlaneHardyNormSq F =
      Real.pi⁻¹ * ∫ y in Ioi (0 : ℝ), ‖F (I * (y : ℂ))‖ ^ 2 := by
  rw [halfPlaneHardyNormSq_eq_integral]
  have hneg : ∫ y in Iio (0 : ℝ), ‖F (I * (y : ℂ))‖ ^ 2 =
      ∫ y in Ioi (0 : ℝ), ‖F (I * (y : ℂ))‖ ^ 2 := by
    have h1 := integral_comp_neg_Ioi 0 (fun y : ℝ ↦ ‖F (I * (y : ℂ))‖ ^ 2)
    rw [neg_zero, integral_Iic_eq_integral_Iio] at h1; rw [← h1]
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [hF.star_boundary_ae] with y hy _; rw [ofReal_neg, ← hy, norm_star]
  rw [← integral_add_compl measurableSet_Iio hF.1.integrable_sq_boundary,
    show (Iio (0 : ℝ))ᶜ = Ici (0 : ℝ) by ext y; simp, integral_Ici_eq_integral_Ioi, hneg,
    ← two_mul]
  field_simp [Real.pi_pos.ne']

/-- Forward real-symmetric Hardy membership for `σ : ℝ → ℝ` in `L²(0, ∞)`. -/
theorem isRealHalfPlaneHardy_halfPlaneLaplaceExt_ofReal {σ : ℝ → ℝ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    IsRealHalfPlaneHardy (halfPlaneLaplaceExt (fun t : ℝ ↦ (σ t : ℂ))) := by
  refine ⟨isInHalfPlaneHardy_halfPlaneLaplaceExt hσ.ofReal, fun z hz ↦ ?_⟩
  have hzs : star z ∈ openRightHalfPlane := by simpa [mem_openRightHalfPlane_iff] using hz
  rw [halfPlaneLaplaceExt_of_mem_openRightHalfPlane _ hz,
    halfPlaneLaplaceExt_of_mem_openRightHalfPlane _ hzs, halfPlaneLaplace_def, halfPlaneLaplace_def]
  simp_rw [Complex.star_def]; rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  change star ((σ t : ℂ) * exp (-z * (t : ℂ))) = (σ t : ℂ) * exp (-star z * (t : ℂ))
  simp [← Complex.exp_conj]

/-- **Representation Lemma (`lem:Hrep`)**: every `F ∈ IsRealHalfPlaneHardy` is the unilateral
Laplace transform of a unique (a.e. on `(0, ∞)`) real-valued `σ ∈ L²(0, ∞)`. -/
theorem IsRealHalfPlaneHardy.exists_real_laplace {F : ℂ → ℂ} (hF : IsRealHalfPlaneHardy F) :
    ∃ σ : ℝ → ℝ, MemLp σ 2 (volume.restrict (Ioi (0 : ℝ))) ∧
      (∀ z ∈ openRightHalfPlane, F z = halfPlaneLaplace (fun t : ℝ ↦ (σ t : ℂ)) z) ∧
      halfPlaneHardyNormSq F = ∫ t in Ioi (0 : ℝ), (σ t) ^ 2 ∧
      (∀ μ : ℝ → ℝ, MemLp μ 2 (volume.restrict (Ioi (0 : ℝ))) →
        (∀ z ∈ openRightHalfPlane, F z = halfPlaneLaplace (fun t : ℝ ↦ (μ t : ℂ)) z) →
        μ =ᵐ[volume.restrict (Ioi (0 : ℝ))] σ) := by
  obtain ⟨σ₀, hσ₀, hrep₀, hnorm₀, _, huniq₀⟩ := paleyWiener_converse hF.1
  have him_zero : ∀ w : ℝ, 0 < w →
      halfPlaneLaplace (fun t : ℝ ↦ ((σ₀ t).im : ℂ)) (w : ℂ) = 0 := fun w hw ↦ by
    have hFw : (F (w : ℂ)).im = 0 :=
      Complex.conj_eq_iff_im.mp (by simpa using hF.2 (w : ℂ) (by simpa using hw))
    have hint := integrableOn_mul_exp_neg_of_memLp hσ₀ (z := (w : ℂ)) (by simpa using hw)
    rw [show halfPlaneLaplace (fun t : ℝ ↦ ((σ₀ t).im : ℂ)) (w : ℂ) =
        (((∫ t in Ioi (0 : ℝ), (σ₀ t * exp (-(w : ℂ) * (t : ℂ))).im : ℝ) : ℂ)) by
      rw [halfPlaneLaplace_def, ← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [show exp (-(w : ℂ) * (t : ℂ)) = (Real.exp (-w * t) : ℂ) by
          rw [Complex.ofReal_exp]; congr 1; push_cast; ring,
        Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add,
        Complex.ofReal_mul],
      show (∫ t in Ioi (0 : ℝ), (σ₀ t * exp (-(w : ℂ) * (t : ℂ))).im) =
        (∫ t in Ioi (0 : ℝ), σ₀ t * exp (-(w : ℂ) * (t : ℂ))).im from integral_im hint,
      ← halfPlaneLaplace_def, ← hrep₀ (w : ℂ) (by simpa using hw), hFw, Complex.ofReal_zero]
  have him_ae := ae_eq_zero_Ioi_of_forall_halfPlaneLaplace_eq_zero hσ₀.im.ofReal him_zero
  let σ : ℝ → ℝ := fun t ↦ (σ₀ t).re
  have hσ_eq : (fun t : ℝ ↦ (σ t : ℂ)) =ᵐ[volume.restrict (Ioi (0 : ℝ))] σ₀ :=
    him_ae.mono fun t ht ↦ Complex.ext (by simp [σ]) (congrArg Complex.re ht).symm
  refine ⟨σ, hσ₀.re,
    fun z hz ↦ (hrep₀ z hz).trans (congrFun (halfPlaneLaplace_congr_ae hσ_eq.symm) z),
    by rw [hnorm₀]; exact integral_congr_ae (hσ_eq.symm.mono fun t ht ↦ by
      dsimp only; rw [ht, Complex.norm_real, Real.norm_eq_abs, sq_abs]),
    fun μ hμ hμ_eq ↦ ?_⟩
  filter_upwards [huniq₀ (fun t : ℝ ↦ (μ t : ℂ)) hμ.ofReal hμ_eq, hσ_eq] with t h1 h2
  exact Complex.ofReal_injective (h1.trans h2.symm)

/-- Real-symmetric inner product identity on `L²(0, ∞)`. -/
theorem integral_halfPlaneLaplaceExt_mul_star_ofReal {σ μ : ℝ → ℝ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ))))
    (hμ : MemLp μ 2 (volume.restrict (Ioi (0 : ℝ)))) : (2 * Real.pi)⁻¹ *
      ∫ y : ℝ, halfPlaneLaplaceExt (fun t : ℝ ↦ (σ t : ℂ)) (I * (y : ℂ)) *
        star (halfPlaneLaplaceExt (fun t : ℝ ↦ (μ t : ℂ)) (I * (y : ℂ))) =
      ((∫ t in Ioi (0 : ℝ), σ t * μ t : ℝ) : ℂ) := by
  simpa [← integral_complex_ofReal] using
    integral_halfPlaneLaplaceExt_mul_star_boundary hσ.ofReal hμ.ofReal

/-- Positive/negative part split and `L²` norm comparison for real-symmetric Hardy functions. -/
theorem halfPlaneLaplaceExt_posPart_negPart_norm_bounds {σ : ℝ → ℝ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    MemLp (fun t : ℝ ↦ max 0 (σ t)) 2 (volume.restrict (Ioi (0 : ℝ))) ∧
      MemLp (fun t : ℝ ↦ max 0 (-σ t)) 2 (volume.restrict (Ioi (0 : ℝ))) ∧
      (∫ t in Ioi (0 : ℝ), (max 0 (σ t)) ^ 2) + (∫ t in Ioi (0 : ℝ), (max 0 (-σ t)) ^ 2) =
        ∫ t in Ioi (0 : ℝ), (σ t) ^ 2 ∧
      Real.sqrt (halfPlaneHardyNormSq (halfPlaneLaplaceExt (fun t : ℝ ↦ (σ t : ℂ)))) ≤
        Real.sqrt (halfPlaneHardyNormSq
            (halfPlaneLaplaceExt fun t ↦ ((max 0 (σ t) : ℝ) : ℂ))) +
          Real.sqrt (halfPlaneHardyNormSq
            (halfPlaneLaplaceExt fun t ↦ ((max 0 (-σ t) : ℝ) : ℂ))) ∧
      Real.sqrt (halfPlaneHardyNormSq
            (halfPlaneLaplaceExt fun t ↦ ((max 0 (σ t) : ℝ) : ℂ))) +
          Real.sqrt (halfPlaneHardyNormSq
            (halfPlaneLaplaceExt fun t ↦ ((max 0 (-σ t) : ℝ) : ℂ))) ≤
        Real.sqrt 2 * Real.sqrt
          (halfPlaneHardyNormSq (halfPlaneLaplaceExt (fun t : ℝ ↦ (σ t : ℂ)))) := by
  let σp : ℝ → ℝ := fun t ↦ max 0 (σ t); let σn : ℝ → ℝ := fun t ↦ max 0 (-σ t)
  have hpos_mem : MemLp σp 2 (volume.restrict (Ioi (0 : ℝ))) := hσ.mono
    ((continuous_const.max continuous_id).comp_aestronglyMeasurable hσ.aestronglyMeasurable)
    (ae_of_all _ fun t ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le (abs_nonneg _) (le_abs_self _))
  have hneg_mem : MemLp σn 2 (volume.restrict (Ioi (0 : ℝ))) := hσ.mono
    ((continuous_const.max continuous_id).comp_aestronglyMeasurable hσ.aestronglyMeasurable.neg)
    (ae_of_all _ fun t ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le (abs_nonneg _) (neg_le_abs _))
  have hsq_sum : (∫ t in Ioi (0 : ℝ), (σp t) ^ 2) + (∫ t in Ioi (0 : ℝ), (σn t) ^ 2) =
      ∫ t in Ioi (0 : ℝ), (σ t) ^ 2 := by
    rw [← integral_add hpos_mem.integrable_sq hneg_mem.integrable_sq]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rcases le_total 0 (σ t) with h | h
    · simp [σp, σn, max_eq_right h, max_eq_left (neg_nonpos.mpr h)]
    · simp [σp, σn, max_eq_left h, max_eq_right (neg_nonneg.mpr h)]
  have hnorm_eq : ∀ {f : ℝ → ℝ}, MemLp f 2 (volume.restrict (Ioi (0 : ℝ))) →
      halfPlaneHardyNormSq (halfPlaneLaplaceExt (fun t : ℝ ↦ (f t : ℂ))) =
        ∫ t in Ioi (0 : ℝ), (f t) ^ 2 := fun hf ↦ by
    simpa [Complex.norm_real] using halfPlaneHardyNormSq_halfPlaneLaplaceExt hf.ofReal
  have hsum_norm : halfPlaneHardyNormSq (halfPlaneLaplaceExt (fun t : ℝ ↦ (σp t : ℂ))) +
      halfPlaneHardyNormSq (halfPlaneLaplaceExt (fun t : ℝ ↦ (σn t : ℂ))) =
      halfPlaneHardyNormSq (halfPlaneLaplaceExt (fun t : ℝ ↦ (σ t : ℂ))) := by
    rw [hnorm_eq hpos_mem, hnorm_eq hneg_mem, hnorm_eq hσ, hsq_sum]
  set a := Real.sqrt (halfPlaneHardyNormSq (halfPlaneLaplaceExt (fun t : ℝ ↦ (σp t : ℂ))))
  set b := Real.sqrt (halfPlaneHardyNormSq (halfPlaneLaplaceExt (fun t : ℝ ↦ (σn t : ℂ))))
  have ha2 : a ^ 2 = _ := Real.sq_sqrt (halfPlaneHardyNormSq_nonneg _)
  have hb2 : b ^ 2 = _ := Real.sq_sqrt (halfPlaneHardyNormSq_nonneg _)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _; have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  refine ⟨hpos_mem, hneg_mem, hsq_sum, Real.sqrt_le_iff.mpr
    ⟨by positivity, by rw [← hsum_norm, ← ha2, ← hb2]; nlinarith⟩, ?_⟩
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [← hsum_norm, ← ha2, ← hb2]; nlinarith [sq_nonneg (a - b)]

end RealHalfPlaneHardy

/-! ### Sharp Hilbert/Carleman `L²` bound (`lem:HL2`) -/

section HilbertCarlemanBound

private lemma integral_rpow_neg_half_mul_exp_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-c * t)) (Ioi (0 : ℝ)) ∧
      ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-c * t) =
        Real.sqrt (Real.pi / c) := by
  have hf' : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ u ^ 2) (2 * u) (Ioi (0 : ℝ)) u := fun u _ ↦
    ((hasDerivAt_pow 2 u).congr_deriv (by ring)).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ ↦ u ^ 2) (Ioi (0 : ℝ)) := fun u₁ hu₁ u₂ hu₂ h ↦ by
    have hsq : u₁ ^ 2 = u₂ ^ 2 := h; nlinarith [mem_Ioi.mp hu₁, mem_Ioi.mp hu₂]
  have himg : (fun u : ℝ ↦ u ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t; refine ⟨fun ⟨u, hu, ht⟩ ↦ ht ▸ sq_pos_of_pos hu,
      fun ht ↦ ⟨Real.sqrt t, Real.sqrt_pos.mpr ht, Real.sq_sqrt ht.le⟩⟩
  have hpow : ∀ {u : ℝ}, 0 < u → (u ^ 2) ^ (-(1 / 2 : ℝ)) = u⁻¹ := fun {u} hu ↦ by
    rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hu.le]; norm_num
    exact Real.rpow_neg_one u
  have hgauss : IntegrableOn (fun u : ℝ ↦ 2 * Real.exp (-c * u ^ 2)) (Ioi (0 : ℝ)) :=
    (((integrable_cexp_neg_mul_sq (b := (c : ℂ)) (by simpa using hc)).norm.const_mul
      2).integrableOn).congr_fun
      (fun u _ ↦ by simp [Complex.norm_exp, ← Complex.ofReal_pow]) measurableSet_Ioi
  refine ⟨by
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hf' hinj]
    exact hgauss.congr_fun (fun u (hu : 0 < u) ↦ by
      rw [smul_eq_mul, abs_of_pos (by linarith), hpow hu]; field_simp) measurableSet_Ioi, ?_⟩
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf' hinj,
    show ∫ u in Ioi (0 : ℝ), |2 * u| • ((u ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (-c * u ^ 2)) =
      2 * ∫ u in Ioi (0 : ℝ), Real.exp (-c * u ^ 2) by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ by
        rw [smul_eq_mul, abs_of_pos (by linarith), hpow hu]; field_simp [hu.ne'],
    integral_gaussian_Ioi c]
  ring
private lemma rpow_half_mul_exp_neg_le {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    t ^ (1 / 2 : ℝ) * Real.exp (-x * t) ≤ 1 + x⁻¹ := by
  have ht12 : t ^ (1 / 2 : ℝ) ≤ 1 + t := by
    rcases le_or_gt t 1 with h1 | h1
    · exact (Real.rpow_le_one ht.le h1 (by positivity)).trans (by linarith)
    · linarith [Real.rpow_one t ▸ Real.rpow_le_rpow_of_exponent_le h1.le
        (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  have hexp_le : t * Real.exp (-x * t) ≤ x⁻¹ := by
    rw [show -x * t = -(x * t) by ring, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
    calc t = x⁻¹ * (x * t) := by rw [← mul_assoc, inv_mul_cancel₀ hx.ne', one_mul]
      _ ≤ x⁻¹ * Real.exp (x * t) := mul_le_mul_of_nonneg_left
          (by linarith [Real.add_one_le_exp (x * t)]) (by positivity)
  calc t ^ (1 / 2 : ℝ) * Real.exp (-x * t)
      ≤ (1 + t) * Real.exp (-x * t) := mul_le_mul_of_nonneg_right ht12 (Real.exp_pos _).le
    _ = Real.exp (-x * t) + t * Real.exp (-x * t) := by ring
    _ ≤ 1 + x⁻¹ := add_le_add (Real.exp_le_one_iff.mpr (by nlinarith)) hexp_le
private lemma norm_halfPlaneLaplace_sq_le_weighted {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) {x : ℝ} (hx : 0 < x)
    (hint_t : IntegrableOn (fun t : ℝ ↦ ‖σ t‖ ^ 2 * t ^ (1 / 2 : ℝ) * Real.exp (-x * t))
      (Ioi (0 : ℝ))) :
    ‖halfPlaneLaplace σ (x : ℂ)‖ ^ 2 ≤ Real.sqrt Real.pi * (x ^ (-(1 / 2 : ℝ)) *
      ∫ t in Ioi (0 : ℝ), ‖σ t‖ ^ 2 * t ^ (1 / 2 : ℝ) * Real.exp (-x * t)) := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let f : ℝ → ℝ := fun t ↦ ‖σ t‖ * t ^ (1 / 4 : ℝ) * Real.exp (-(x * t) / 2)
  let g : ℝ → ℝ := fun t ↦ t ^ (-(1 / 4 : ℝ)) * Real.exp (-(x * t) / 2)
  have hf_sq : EqOn (fun t ↦ f t ^ 2)
      (fun t ↦ ‖σ t‖ ^ 2 * t ^ (1 / 2 : ℝ) * Real.exp (-x * t))
      (Ioi (0 : ℝ)) := fun t (ht : 0 < t) ↦ by
    have hr1 : (t ^ (1 / 4 : ℝ)) ^ 2 = t ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul ht.le]; norm_num
    have he : Real.exp (-(x * t) / 2) ^ 2 = Real.exp (-x * t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    dsimp only [f]; rw [mul_pow, mul_pow, hr1, he]
  have hg_sq : EqOn (fun t ↦ g t ^ 2) (fun t ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-x * t))
      (Ioi (0 : ℝ)) := fun t (ht : 0 < t) ↦ by
    have hr2 : (t ^ (-(1 / 4 : ℝ))) ^ 2 = t ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul ht.le]; norm_num
    have he : Real.exp (-(x * t) / 2) ^ 2 = Real.exp (-x * t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    dsimp only [g]; rw [mul_pow, hr2, he]
  have hf_meas : AEStronglyMeasurable f μ₀ :=
    (hσ.norm.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))).mul
      (Continuous.aestronglyMeasurable (by fun_prop))
  have hg_meas : AEStronglyMeasurable g μ₀ :=
    ((continuousOn_id.rpow_const fun _ ht ↦ Or.inl (mem_Ioi.mp ht).ne').mul
      (Continuous.continuousOn (by fun_prop))).aestronglyMeasurable measurableSet_Ioi
  have hcs := integral_mul_le_sqrt_mul_sqrt_gen hf_meas hg_meas
    (hint_t.congr_fun hf_sq.symm measurableSet_Ioi)
    ((integral_rpow_neg_half_mul_exp_Ioi hx).1.congr_fun hg_sq.symm measurableSet_Ioi)
  have hfg_eq : ∫ t in Ioi (0 : ℝ), f t * g t =
      ∫ t in Ioi (0 : ℝ), ‖σ t‖ * Real.exp (-x * t) :=
    setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      have hrp : t ^ (1 / 4 : ℝ) * t ^ (-(1 / 4 : ℝ)) = 1 := by rw [← Real.rpow_add ht]; simp
      have hexp : Real.exp (-(x * t) / 2) * Real.exp (-(x * t) / 2) = Real.exp (-x * t) := by
        rw [← Real.exp_add]; congr 1; ring
      calc f t * g t = ‖σ t‖ * (t ^ (1 / 4 : ℝ) * t ^ (-(1 / 4 : ℝ))) *
            (Real.exp (-(x * t) / 2) * Real.exp (-(x * t) / 2)) := by dsimp only [f, g]; ring
        _ = ‖σ t‖ * Real.exp (-x * t) := by rw [hrp, mul_one, hexp]
  have hnorm_le : ‖halfPlaneLaplace σ (x : ℂ)‖ ≤ ∫ t in Ioi (0 : ℝ), f t * g t := by
    rw [hfg_eq, halfPlaneLaplace_def]
    exact (norm_integral_le_integral_norm _).trans_eq
      (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp [Complex.norm_exp])
  have hfg0 : 0 ≤ ∫ t in Ioi (0 : ℝ), f t * g t :=
    integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg ht.le _))
        (Real.exp_pos _).le) (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le))
  refine ((pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans
    ((pow_le_pow_left₀ hfg0 hcs 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]))).trans_eq ?_
  rw [setIntegral_congr_fun measurableSet_Ioi hf_sq, setIntegral_congr_fun measurableSet_Ioi hg_sq,
    (integral_rpow_neg_half_mul_exp_Ioi hx).2, Real.sqrt_div Real.pi_pos.le,
    show Real.sqrt Real.pi / Real.sqrt x = Real.sqrt Real.pi * x ^ (-(1 / 2 : ℝ)) by
      rw [Real.sqrt_eq_rpow x, div_eq_mul_inv, Real.rpow_neg hx.le]]
  ring
private lemma integrableOn_norm_halfPlaneLaplace_sq_Ioi_and_le {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    IntegrableOn (fun x : ℝ ↦ ‖halfPlaneLaplace σ (x : ℂ)‖ ^ 2) (Ioi (0 : ℝ)) ∧
      ∫ x in Ioi (0 : ℝ), ‖halfPlaneLaplace σ (x : ℂ)‖ ^ 2 ≤
        Real.pi * ∫ t in Ioi (0 : ℝ), ‖σ t‖ ^ 2 := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have haes :
      AEStronglyMeasurable (fun x : ℝ ↦ ‖halfPlaneLaplace σ (x : ℂ)‖ ^ 2) μ₀ :=
    (((differentiableOn_halfPlaneLaplace hσ).continuousOn.comp continuous_ofReal.continuousOn
      fun x hx ↦ by simpa [mem_openRightHalfPlane_iff] using hx).norm.pow 2).aestronglyMeasurable
      measurableSet_Ioi
  have hint_t : ∀ {x : ℝ}, 0 < x → IntegrableOn (fun t : ℝ ↦
      ‖σ t‖ ^ 2 * t ^ (1 / 2 : ℝ) * Real.exp (-x * t)) (Ioi (0 : ℝ)) :=
    fun {x} hx ↦ ((integrable_sq_of_memLp_Ioi hσ).const_mul (1 + x⁻¹)).mono'
      (((integrable_sq_of_memLp_Ioi hσ).aestronglyMeasurable.mul
        (Continuous.aestronglyMeasurable (by fun_prop))).mul
        (Continuous.aestronglyMeasurable (by fun_prop)))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
          (Real.rpow_nonneg ht.le _)) (Real.exp_pos _).le), mul_assoc, mul_comm (1 + x⁻¹)]
        exact mul_le_mul_of_nonneg_left (rpow_half_mul_exp_neg_le hx ht) (sq_nonneg _))
  let σm : ℝ → ℂ := hσ.aestronglyMeasurable.mk σ
  have hσ_ae : σ =ᵐ[μ₀] σm := hσ.aestronglyMeasurable.ae_eq_mk
  let Φ : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (p.1 ^ (-(1 / 2 : ℝ)) *
    (‖σm p.2‖ ^ 2 * p.2 ^ (1 / 2 : ℝ) * Real.exp (-p.1 * p.2)))
  have hΦ_meas : Measurable Φ :=
    ENNReal.continuous_ofReal.measurable.comp ((measurable_fst.pow_const _).mul
      ((((hσ.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp
        measurable_snd).norm.pow_const 2).mul (measurable_snd.pow_const _)).mul
        (measurable_fst.neg.mul measurable_snd).exp))
  have hlint :
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (‖halfPlaneLaplace σ (x : ℂ)‖ ^ 2) ≤
        ENNReal.ofReal Real.pi * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖σ t‖ ^ 2) := by
    have hle1 :
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (‖halfPlaneLaplace σ (x : ℂ)‖ ^ 2) ≤
          ENNReal.ofReal (Real.sqrt Real.pi) *
            ∫⁻ x in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), Φ (x, t) := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun x (hx : 0 < x) ↦ ?_)
      refine (ENNReal.ofReal_le_ofReal (norm_halfPlaneLaplace_sq_le_weighted hσ hx
        (hint_t hx))).trans_eq ?_
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _),
        ofReal_integral_eq_lintegral_ofReal (hint_t hx)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
            mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht.le _)) (Real.exp_pos _).le),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1; refine lintegral_congr_ae ?_
      filter_upwards [hσ_ae, ae_restrict_mem measurableSet_Ioi] with t ht _
      simp only [Φ, ht]; rw [ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _)]
    have hinner : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x in Ioi (0 : ℝ), Φ (x, t) =
        ENNReal.ofReal (Real.sqrt Real.pi) *
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖σ t‖ ^ 2) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr_ae ?_
      filter_upwards [hσ_ae, ae_restrict_mem measurableSet_Ioi] with t ht (ht0 : 0 < t)
      rw [show ∫⁻ x in Ioi (0 : ℝ), Φ (x, t) =
          ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (‖σ t‖ ^ 2 * t ^ (1 / 2 : ℝ)) *
            ENNReal.ofReal (x ^ (-(1 / 2 : ℝ)) * Real.exp (-t * x)) from
        setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
          simp only [Φ, ← ht]
          rw [← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht0.le _)),
            show -t * x = -x * t by ring]
          congr 1; ring,
        lintegral_const_mul _ (by fun_prop),
        ← ofReal_integral_eq_lintegral_ofReal (integral_rpow_neg_half_mul_exp_Ioi ht0).1
          (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
            mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le),
        (integral_rpow_neg_half_mul_exp_Ioi ht0).2,
        ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht0.le _)),
        show ‖σ t‖ ^ 2 * t ^ (1 / 2 : ℝ) * Real.sqrt (Real.pi / t) =
          Real.sqrt Real.pi * ‖σ t‖ ^ 2 by
          rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_eq_rpow t]
          field_simp [(Real.rpow_pos_of_pos ht0 (1 / 2 : ℝ)).ne'],
        ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine hle1.trans ?_
    rw [lintegral_lintegral_swap hΦ_meas.aemeasurable, hinner, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt Real.pi_pos.le]
  have hfin_σ : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖σ t‖ ^ 2) < ⊤ := by
    have he := (integrable_sq_of_memLp_Ioi hσ).hasFiniteIntegral
    rwa [← hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)]
  refine ⟨⟨haes, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact hlint.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_σ)
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) haes,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
        (integrable_sq_of_memLp_Ioi hσ).aestronglyMeasurable,
      ← ENNReal.toReal_ofReal Real.pi_pos.le, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_σ.ne) hlint

/-- Integrability of `x ↦ ‖(ℒσ)(x)‖²` on `(0, ∞)` for `σ ∈ L²(0, ∞)`. -/
theorem integrableOn_norm_halfPlaneLaplace_sq_Ioi {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    IntegrableOn (fun x : ℝ ↦ ‖halfPlaneLaplace σ (x : ℂ)‖ ^ 2) (Ioi (0 : ℝ)) :=
  (integrableOn_norm_halfPlaneLaplace_sq_Ioi_and_le hσ).1
/-- **Carleman / Hilbert `L²` inequality** for the unilateral Laplace transform on `(0, ∞)`. -/
theorem integral_Ioi_norm_halfPlaneLaplace_sq_le {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ∫ x in Ioi (0 : ℝ), ‖halfPlaneLaplace σ (x : ℂ)‖ ^ 2 ≤
      Real.pi * ∫ t in Ioi (0 : ℝ), ‖σ t‖ ^ 2 :=
  (integrableOn_norm_halfPlaneLaplace_sq_Ioi_and_le hσ).2
/-- Integrability of `x ↦ ‖(ℒσ)(x)‖²` on `(0, 1)` for `σ ∈ L²(0, ∞)`. -/
theorem integrableOn_norm_halfPlaneLaplace_sq_Ioo {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    IntegrableOn (fun x : ℝ ↦ ‖halfPlaneLaplace σ (x : ℂ)‖ ^ 2) (Ioo (0 : ℝ) 1) :=
  (integrableOn_norm_halfPlaneLaplace_sq_Ioi hσ).mono_set Ioo_subset_Ioi_self
/-- **Carleman / Hilbert `L²` bound on `(0, ∞)`** for `F ∈ H²(ℂ_+; ℂ)`. -/
theorem IsInHalfPlaneHardy.integrableOn_Ioi_norm_sq {F : ℂ → ℂ} (hF : IsInHalfPlaneHardy F) :
    IntegrableOn (fun x : ℝ ↦ ‖F (x : ℂ)‖ ^ 2) (Ioi (0 : ℝ)) := by
  obtain ⟨σ, hσ, hrep, _, _, _⟩ := paleyWiener_converse hF
  exact (integrableOn_norm_halfPlaneLaplace_sq_Ioi hσ).congr_fun
    (fun x (hx : 0 < x) ↦ by rw [hrep (x : ℂ) (by simpa [mem_openRightHalfPlane_iff] using hx)])
    measurableSet_Ioi
theorem IsInHalfPlaneHardy.integral_Ioi_norm_sq_le {F : ℂ → ℂ} (hF : IsInHalfPlaneHardy F) :
    ∫ x in Ioi (0 : ℝ), ‖F (x : ℂ)‖ ^ 2 ≤ Real.pi * halfPlaneHardyNormSq F := by
  obtain ⟨σ, hσ, hrep, hnorm, _, _⟩ := paleyWiener_converse hF
  rw [setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
    rw [hrep (x : ℂ) (by simpa [mem_openRightHalfPlane_iff] using hx)], hnorm]
  exact integral_Ioi_norm_halfPlaneLaplace_sq_le hσ
theorem IsInHalfPlaneHardy.integrableOn_Ioo_norm_sq {F : ℂ → ℂ} (hF : IsInHalfPlaneHardy F) :
    IntegrableOn (fun x : ℝ ↦ ‖F (x : ℂ)‖ ^ 2) (Ioo (0 : ℝ) 1) :=
  hF.integrableOn_Ioi_norm_sq.mono_set Ioo_subset_Ioi_self
/-- **Hilbert/Carleman `L²` bound (`lem:HL2`)**: for `F ∈ H²(ℂ_+; ℂ)`,
`∫₀¹ ‖F(x)‖² dx ≤ π ‖F‖²_{H²}`. -/
theorem IsInHalfPlaneHardy.integral_Ioo_norm_sq_le {F : ℂ → ℂ} (hF : IsInHalfPlaneHardy F) :
    ∫ x in Ioo (0 : ℝ) 1, ‖F (x : ℂ)‖ ^ 2 ≤ Real.pi * halfPlaneHardyNormSq F :=
  (setIntegral_mono_set hF.integrableOn_Ioi_norm_sq (ae_of_all _ fun _ ↦ sq_nonneg _)
    Ioo_subset_Ioi_self.eventuallySubset).trans hF.integral_Ioi_norm_sq_le

end HilbertCarlemanBound
/-! ### Non-vacuity and sharpness witnesses -/
section Witnesses
/-- Laplace transform of `t ↦ e^{-t}` on `openRightHalfPlane` equals `(z + 1)⁻¹`. -/
theorem halfPlaneLaplace_exp_neg {z : ℂ} (hz : z ∈ openRightHalfPlane) :
    halfPlaneLaplace (fun t : ℝ ↦ exp (-(t : ℂ))) z = (z + 1)⁻¹ := by
  rw [halfPlaneLaplace_def, show (fun t : ℝ ↦ exp (-(t : ℂ)) * exp (-z * (t : ℂ))) =
      fun t : ℝ ↦ exp (-(z + 1) * (t : ℂ)) by ext t; rw [← Complex.exp_add]; congr 1; ring]
  have hz0 : 0 < z.re := mem_openRightHalfPlane_iff.mp hz
  have hne : z + 1 ≠ 0 := fun h0 ↦ by
    have h := congrArg Complex.re h0; simp only [add_re, one_re, zero_re] at h; linarith
  rw [integral_exp_mul_complex_Ioi (a := -(z + 1))
    (by simp only [neg_re, add_re, one_re]; linarith) 0]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero]; field_simp [hne]
/-- The Hardy norm squared of the Laplace transform of `t ↦ e^{-t}` equals `1 / 2`. -/
theorem halfPlaneHardyNormSq_exp_neg :
    halfPlaneHardyNormSq (halfPlaneLaplaceExt (fun t : ℝ ↦ (Real.exp (-t) : ℂ))) = 1 / 2 := by
  have hsq : (fun t : ℝ ↦ ‖(Real.exp (-t) : ℂ)‖ ^ 2) = fun t : ℝ ↦ Real.exp (-2 * t) := by
    ext t
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_natCast_mul]; simp
  have hmem : MemLp (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) 2 (volume.restrict (Ioi (0 : ℝ))) := by
    rw [memLp_two_iff_integrable_sq_norm (Continuous.aestronglyMeasurable (by fun_prop)), hsq]
    exact integrableOn_exp_mul_Ioi (by norm_num) 0
  rw [halfPlaneHardyNormSq_halfPlaneLaplaceExt hmem, hsq, integral_exp_mul_Ioi (by norm_num) 0]
  norm_num
/-- Positive real-symmetric Hardy witness: `s ↦ (s + 1)⁻¹` is in `IsRealHalfPlaneHardy`. -/
theorem isRealHalfPlaneHardy_inv_add_one : IsRealHalfPlaneHardy (fun s : ℂ ↦ (s + 1)⁻¹) :=
  ⟨isInHalfPlaneHardy_inv_add_one, fun z _ ↦ by simp⟩
/-- `s ↦ I * (s + 1)⁻¹` belongs to `H²(ℂ_+; ℂ)`. -/
theorem isInHalfPlaneHardy_I_mul_inv_add_one :
    IsInHalfPlaneHardy (fun s : ℂ ↦ I * (s + 1)⁻¹) := isInHalfPlaneHardy_inv_add_one.smul I
/-- Negative real-symmetry witness: `s ↦ I * (s + 1)⁻¹` is NOT in `IsRealHalfPlaneHardy`. -/
theorem not_isRealHalfPlaneHardy_I_mul_inv_add_one :
    ¬ IsRealHalfPlaneHardy (fun s : ℂ ↦ I * (s + 1)⁻¹) := fun h ↦ by
  have h1 := h.star_apply (z := (1 : ℂ)) (by simp [mem_openRightHalfPlane_iff])
  norm_num [Complex.ext_iff] at h1
/-- Non-membership witness: the constant function `1` is not in `IsRealHalfPlaneHardy`. -/
theorem not_isRealHalfPlaneHardy_const_one : ¬ IsRealHalfPlaneHardy (fun _ : ℂ ↦ (1 : ℂ)) :=
  fun h ↦ not_isInHalfPlaneHardy_const_one h.isInHalfPlaneHardy
end Witnesses
end Complex
