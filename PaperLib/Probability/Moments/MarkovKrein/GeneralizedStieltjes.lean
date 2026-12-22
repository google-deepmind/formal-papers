/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.ResolventTransform

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.UniformSpace.Ascoli
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.HolomorphicFunctions.NormalFamilies
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion
import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence

/-!
# Generalized Stieltjes Transform and Logarithmic Potential on the Upper Half-Plane

Complex-analytic toolkit on `{z : ℂ | 0 < z.im}` for the Markov--Krein correspondence, the
Geronimo--Hill Stieltjes continuity theorem, and weak closure of finite-log-moment laws.

## Main definitions

* `PaperLib.MeasureTheory.genStieltjesTransform`: generalized Stieltjes transform of order `c` of a
  measure on `ℝ`.
* `PaperLib.MeasureTheory.logPotential`: complex logarithmic potential of a measure on `ℝ`.

## Main results

* `PaperLib.MeasureTheory.hasDerivAt_genStieltjesTransform`,
  `PaperLib.MeasureTheory.deriv_genStieltjesTransform`,
  `PaperLib.MeasureTheory.differentiableOn_genStieltjesTransform`,
  `PaperLib.MeasureTheory.analyticOnNhd_genStieltjesTransform`: holomorphy and derivatives of
  `genStieltjesTransform` on `{z : ℂ | 0 < z.im}`.
* `PaperLib.MeasureTheory.ProbabilityMeasure.tendstoLocallyUniformlyOn_genStieltjesTransform` and
  `PaperLib.MeasureTheory.ProbabilityMeasure.tendstoLocallyUniformlyOn_deriv_genStieltjesTransform`
  give locally uniform convergence under weak convergence of probability measures.
* `PaperLib.MeasureTheory.tendsto_cpow_mul_genStieltjesTransform`,
  `PaperLib.MeasureTheory.genStieltjesTransform_ne_zero_of_tendstoLocallyUniformlyOn`:
  imaginary-axis asymptotics and Hurwitz non-vanishing on the upper half-plane.
* `PaperLib.MeasureTheory.hasDerivAt_logPotential`,
  `PaperLib.MeasureTheory.genStieltjesTransform_eq_exp_neg_mul_logPotential`: derivative and
  exponential recovery from the logarithmic derivative.
* `PaperLib.MeasureTheory.ProbabilityMeasure.existsUnique_tendsto_of_tendsto_resolventTransform`:
  the Geronimo--Hill Stieltjes continuity theorem.
* `PaperLib.MeasureTheory.integrable_log_one_add_sq_of_genStieltjesTransform`,
  `PaperLib.MeasureTheory.integral_log_one_add_sq_eq_of_genStieltjesTransform`,
  `PaperLib.MeasureTheory.integral_log_one_add_sq_le_of_genStieltjesTransform`,
  `PaperLib.MeasureTheory.integrable_log_one_add_abs_of_genStieltjesTransform`:
  quadratic and absolute logarithmic-moment integrability and exact integral formula.

## Implementation notes

tex` for the companion
mathematical exposition and two-anchor blueprint correspondence. All results in this module use
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* M. G. Krein and A. A. Nudelman, *The Markov Moment Problem and Extremal Problems*, American
  Mathematical Society, 1977. DOI: `10.1090/mmono/050`.
* N. I. Akhiezer, *The Classical Moment Problem and Some Related Questions in Analysis*, Society
  for Industrial and Applied Mathematics, 2020. DOI: `10.1137/1.9781611976397`.
* D. M. Cifarelli and E. Regazzini, "Distribution Functions of Means of a Dirichlet Process",
  *The Annals of Statistics*, 1990. DOI: `10.1214/aos/1176347509`.
* J. S. Geronimo and T. P. Hill, "Necessary and sufficient condition that the limit of Stieltjes
  transforms is a Stieltjes transform", *Journal of Approximation Theory*, 2003.
  DOI: `10.1016/s0021-9045(02)00042-4`.
* A. Lijoi and E. Regazzini, "Means of a Dirichlet process and multiple hypergeometric functions",
  *The Annals of Probability*, 2004. DOI: `10.1214/009117904000000270`.
-/

public section

noncomputable section

open _root_.MeasureTheory Complex Filter Set Metric
open scoped Topology ENNReal

namespace PaperLib.MeasureTheory

private lemma isOpen_upperHalfPlane : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

private lemma convex_upperHalfPlane : Convex ℝ {z : ℂ | 0 < z.im} :=
  (convex_Ioi (0 : ℝ)).linear_preimage Complex.imCLM.toLinearMap

private lemma sub_ofReal_mem_slitPlane {z : ℂ} (hz : 0 < z.im) (x : ℝ) :
    z - (x : ℂ) ∈ Complex.slitPlane := Or.inr (by simpa using hz.ne')

private lemma sub_ofReal_ne_zero {z : ℂ} (hz : 0 < z.im) (x : ℝ) : z - (x : ℂ) ≠ 0 :=
  Complex.slitPlane_ne_zero (sub_ofReal_mem_slitPlane hz x)

private lemma im_le_norm_sub_ofReal {z : ℂ} (hz : 0 < z.im) (x : ℝ) :
    z.im ≤ ‖z - (x : ℂ)‖ := by simpa [abs_of_pos hz] using Complex.abs_im_le_norm (z - (x : ℂ))

private lemma ball_im_gt_half {z w : ℂ} (hw : w ∈ Metric.ball z (z.im / 2)) :
    z.im / 2 < w.im := by
  have hdist : ‖w - z‖ < z.im / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have him : |w.im - z.im| ≤ ‖w - z‖ := by simpa using Complex.abs_im_le_norm (w - z)
  linarith [(abs_lt.mp (him.trans_lt hdist)).1]

private lemma continuous_one_add_div_mul_I (y : ℝ) :
    Continuous (fun t : ℝ ↦ (1 : ℂ) + ((t / y : ℝ) : ℂ) * I) :=
  continuous_const.add ((Complex.continuous_ofReal.comp
    (continuous_id.div_const y)).mul continuous_const)

private lemma tendsto_one_add_div_mul_I (x : ℝ) :
    Tendsto (fun y : ℝ ↦ (1 : ℂ) + ((x / y : ℝ) : ℂ) * I) atTop (𝓝 1) := by
  simpa using tendsto_const_nhds.add (((Complex.continuous_ofReal.tendsto 0).comp
    (tendsto_const_nhds.div_atTop tendsto_id)).mul tendsto_const_nhds)

/-- Pointwise kernel norm bound `‖(z - x) ^ (-c)‖ ≤ z.im ^ (-c)` on `{z : ℂ | 0 < z.im}`. -/
theorem norm_cpow_neg_sub_le {c : ℝ} (hc : 0 ≤ c) {z : ℂ} (hz : 0 < z.im) (x : ℝ) :
    ‖(z - (x : ℂ)) ^ (-(c : ℂ))‖ ≤ z.im ^ (-c) := by
  rw [show (-(c : ℂ)) = ((-c : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real]
  exact Real.rpow_le_rpow_of_nonpos hz (im_le_norm_sub_ofReal hz x) (neg_nonpos.mpr hc)

private lemma continuous_cpow_neg_sub (c : ℝ) {z : ℂ} (hz : 0 < z.im) :
    Continuous (fun x : ℝ ↦ (z - (x : ℂ)) ^ (-(c : ℂ))) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (continuousAt_cpow_const (sub_ofReal_mem_slitPlane hz x)).tendsto.comp
      ((continuous_const.sub Complex.continuous_ofReal).continuousAt (x := x))

private lemma log_mul_I_sub_ofReal {y : ℝ} (hy : 0 < y) (x : ℝ) :
    Complex.log ((y : ℂ) * I - (x : ℂ)) =
      Complex.log ((y : ℂ) * I) + Complex.log (1 + ((x / y : ℝ) : ℂ) * I) := by
  set a : ℂ := (y : ℂ) * I; set u : ℂ := 1 + ((x / y : ℝ) : ℂ) * I
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have ha : a ≠ 0 := mul_ne_zero hyc Complex.I_ne_zero
  have hu_re : 0 < u.re := by simp [u]
  have hu : u ≠ 0 := fun h ↦ hu_re.ne' (by simp [h])
  have hau : a * u = (y : ℂ) * I - (x : ℂ) := by
    simp only [a, u, Complex.ofReal_div]
    calc (y : ℂ) * I * (1 + (x : ℂ) / (y : ℂ) * I)
        = (y : ℂ) * I + ((y : ℂ) * ((x : ℂ) / (y : ℂ))) * (I * I) := by ring
      _ = (y : ℂ) * I - (x : ℂ) := by rw [mul_div_cancel₀ _ hyc, Complex.I_mul_I]; ring
  have harg_a : a.arg = Real.pi / 2 := by
    rw [show a = y • I by simp [a, Complex.real_smul], Complex.real_smul,
      Complex.arg_ofReal_mul hy I, Complex.arg_I]
  have harg_u : |u.arg| < Real.pi / 2 := by
    refine lt_of_le_of_ne (Complex.abs_arg_le_pi_div_two_iff.mpr hu_re.le) fun heq ↦ ?_
    have hcos : Real.cos u.arg = 0 := by
      rcases (abs_eq (by positivity : (0 : ℝ) ≤ Real.pi / 2)).mp heq with h | h <;>
        simp [h, Real.cos_pi_div_two]
    exact hu_re.ne' (by rw [← Complex.norm_mul_cos_arg u, hcos, mul_zero])
  rw [← hau, Complex.log_mul ha hu ⟨by linarith [(abs_lt.mp harg_u).1, Real.pi_pos],
    by linarith [(abs_lt.mp harg_u).2, Real.pi_pos]⟩]

private lemma cpow_mul_I_mul_cpow_neg_sub {c y : ℝ} (hy : 0 < y) (x : ℝ) :
    ((y : ℂ) * I) ^ (c : ℂ) * ((y : ℂ) * I - (x : ℂ)) ^ (-(c : ℂ)) =
      (1 + ((x / y : ℝ) : ℂ) * I) ^ (-(c : ℂ)) := by
  have ha : (y : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne') Complex.I_ne_zero
  have hw : (y : ℂ) * I - (x : ℂ) ≠ 0 := sub_ofReal_ne_zero (by simpa using hy) x
  have hu : (1 : ℂ) + ((x / y : ℝ) : ℂ) * I ≠ 0 := fun h ↦ by
    simpa using congrArg Complex.re h
  rw [Complex.cpow_def_of_ne_zero ha, Complex.cpow_def_of_ne_zero hw,
    Complex.cpow_def_of_ne_zero hu, ← Complex.exp_add, log_mul_I_sub_ofReal hy x]
  congr 1; ring

private lemma norm_log_le_abs_log_norm_add_pi (w : ℂ) :
    ‖Complex.log w‖ ≤ |Real.log ‖w‖| + Real.pi := by
  rw [show w.log = (Real.log ‖w‖ : ℂ) + (w.arg : ℂ) * I from
    Complex.ext (by simp [Complex.log_re]) (by simp [Complex.log_im])]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs]
  gcongr; exact Complex.abs_arg_le_pi w

/-! ### Generalized Stieltjes Transform of Order `c` -/

/-- Generalized Stieltjes transform of order `c` of a measure `τ` on `ℝ`. -/
@[expose] def genStieltjesTransform (c : ℝ) (τ : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, (z - (x : ℂ)) ^ (-(c : ℂ)) ∂τ

theorem genStieltjesTransform_def (c : ℝ) (τ : Measure ℝ) (z : ℂ) :
    genStieltjesTransform c τ z = ∫ x : ℝ, (z - (x : ℂ)) ^ (-(c : ℂ)) ∂τ := rfl

@[simp, grind =]
theorem genStieltjesTransform_zero_measure (c : ℝ) (z : ℂ) :
    genStieltjesTransform c (0 : Measure ℝ) z = 0 := by simp [genStieltjesTransform_def]

@[simp, grind =]
theorem genStieltjesTransform_dirac (c x : ℝ) (z : ℂ) :
    genStieltjesTransform c (Measure.dirac x) z = (z - (x : ℂ)) ^ (-(c : ℂ)) := by
  simp [genStieltjesTransform_def]

/-- At order `c = 1`, `genStieltjesTransform` equals `-resolventTransform τ z`. -/
theorem genStieltjesTransform_one_eq_neg_resolventTransform (τ : Measure ℝ) (z : ℂ) :
    genStieltjesTransform 1 τ z = -resolventTransform τ z := by
  rw [genStieltjesTransform_def, resolventTransform_apply, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [Complex.ofReal_one, Complex.cpow_neg_one, resolvent, Ring.inverse_eq_inv',
    Complex.coe_algebraMap, ← inv_neg, neg_sub]

/-- For `0 ≤ c` and finite `τ`, `x ↦ (z - x) ^ (-c)` is integrable when `0 < z.im`. -/
theorem integrable_cpow_neg_sub {c : ℝ} (hc : 0 ≤ c) {τ : Measure ℝ} [IsFiniteMeasure τ]
    {z : ℂ} (hz : 0 < z.im) : Integrable (fun x : ℝ ↦ (z - (x : ℂ)) ^ (-(c : ℂ))) τ :=
  (integrable_const (z.im ^ (-c))).mono' (continuous_cpow_neg_sub c hz).aestronglyMeasurable
    (ae_of_all _ fun x ↦ norm_cpow_neg_sub_le hc hz x)

/-- Uniform upper-half-plane norm bound for `genStieltjesTransform` when `0 ≤ c`. -/
theorem norm_genStieltjesTransform_le {c : ℝ} (hc : 0 ≤ c) {τ : Measure ℝ} [IsFiniteMeasure τ]
    {z : ℂ} (hz : 0 < z.im) : ‖genStieltjesTransform c τ z‖ ≤ τ.real Set.univ * z.im ^ (-c) := by
  rw [genStieltjesTransform_def, mul_comm]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun x ↦ norm_cpow_neg_sub_le hc hz x)

/-- Differentiation under the integral sign on `{z : ℂ | 0 < z.im}`. -/
theorem hasDerivAt_genStieltjesTransform {c : ℝ} (hc : 0 ≤ c) {τ : Measure ℝ} [IsFiniteMeasure τ]
    {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (genStieltjesTransform c τ)
      (-(c : ℂ) * genStieltjesTransform (c + 1) τ z) z := by
  let s : Set ℂ := Metric.ball z (z.im / 2)
  have hs : s ∈ 𝓝 z := Metric.ball_mem_nhds z (half_pos hz)
  let F : ℂ → ℝ → ℂ := fun w x ↦ (w - (x : ℂ)) ^ (-(c : ℂ))
  let F' : ℂ → ℝ → ℂ :=
    fun w x ↦ -(c : ℂ) * (w - (x : ℂ)) ^ (-((c + 1 : ℝ) : ℂ))
  have hmeas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w) τ := by
    filter_upwards [hs] with _ hw
    exact (continuous_cpow_neg_sub c
      (lt_trans (half_pos hz) (ball_im_gt_half hw))).aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable (F' z) τ :=
    (continuous_const.mul (continuous_cpow_neg_sub (c + 1) hz)).aestronglyMeasurable
  have hc1 : 0 ≤ c + 1 := by linarith
  have hbound : ∀ᵐ x ∂τ, ∀ w ∈ s, ‖F' w x‖ ≤ c * (z.im / 2) ^ (-(c + 1)) :=
    ae_of_all _ fun x w hw ↦ by
      have hwim : z.im / 2 < w.im := ball_im_gt_half hw
      dsimp only [F']; rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left
        ((norm_cpow_neg_sub_le hc1 (lt_trans (half_pos hz) hwim) x).trans
          (Real.rpow_le_rpow_of_nonpos (half_pos hz) hwim.le (neg_nonpos.mpr hc1))) hc
  have hdiff : ∀ᵐ x ∂τ, ∀ w ∈ s, HasDerivAt (fun u : ℂ ↦ F u x) (F' w x) w :=
    ae_of_all _ fun x w hw ↦ by
      have h1 := ((hasDerivAt_id' w).sub_const (x : ℂ)).cpow_const (c := -(c : ℂ))
        (sub_ofReal_mem_slitPlane (lt_trans (half_pos hz) (ball_im_gt_half hw)) x)
      have heq : -(c : ℂ) * (w - (x : ℂ)) ^ (-(c : ℂ) - 1) * 1 = F' w x := by
        dsimp only [F']
        rw [show -(c : ℂ) - 1 = -((c + 1 : ℝ) : ℂ) by push_cast; ring, mul_one]
      rwa [heq] at h1
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hmeas
    (integrable_cpow_neg_sub hc hz) hmeas' hbound (integrable_const _) hdiff).2
  rwa [show ∫ a : ℝ, F' z a ∂τ = -(c : ℂ) * genStieltjesTransform (c + 1) τ z by
    dsimp only [F']; rw [integral_const_mul, genStieltjesTransform_def]] at hmain

/-- Exact derivative formula for `genStieltjesTransform` on `{z : ℂ | 0 < z.im}`. -/
theorem deriv_genStieltjesTransform {c : ℝ} (hc : 0 ≤ c) {τ : Measure ℝ} [IsFiniteMeasure τ]
    {z : ℂ} (hz : 0 < z.im) :
    deriv (genStieltjesTransform c τ) z = -(c : ℂ) * genStieltjesTransform (c + 1) τ z :=
  (hasDerivAt_genStieltjesTransform hc hz).deriv

/-- Holomorphy of `genStieltjesTransform` on `{z : ℂ | 0 < z.im}`. -/
theorem differentiableOn_genStieltjesTransform {c : ℝ} (hc : 0 ≤ c) {τ : Measure ℝ}
    [IsFiniteMeasure τ] : DifferentiableOn ℂ (genStieltjesTransform c τ) {z : ℂ | 0 < z.im} :=
  fun _ hz ↦ (hasDerivAt_genStieltjesTransform hc hz).differentiableAt.differentiableWithinAt

/-- Complex analyticity of `genStieltjesTransform` on `{z : ℂ | 0 < z.im}`. -/
theorem analyticOnNhd_genStieltjesTransform {c : ℝ} (hc : 0 ≤ c) {τ : Measure ℝ}
    [IsFiniteMeasure τ] : AnalyticOnNhd ℂ (genStieltjesTransform c τ) {z : ℂ | 0 < z.im} :=
  (differentiableOn_genStieltjesTransform hc).analyticOnNhd isOpen_upperHalfPlane

/-! ### Weak Convergence and Locally Uniform Convergence -/

namespace ProbabilityMeasure

/-- Pointwise convergence of `genStieltjesTransform` under weak convergence. -/
theorem tendsto_genStieltjesTransform_of_tendsto {ι : Type*} {l : Filter ι}
    {ηs : ι → ProbabilityMeasure ℝ} {η : ProbabilityMeasure ℝ} (h : Tendsto ηs l (𝓝 η))
    {c : ℝ} (hc : 0 ≤ c) {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun i ↦ genStieltjesTransform c (ηs i : Measure ℝ) z) l
      (𝓝 (genStieltjesTransform c (η : Measure ℝ) z)) := by
  rw [_root_.MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ] at h
  simpa only [genStieltjesTransform_def, BoundedContinuousFunction.coe_ofNormedAddCommGroup] using
    h (BoundedContinuousFunction.ofNormedAddCommGroup _ (continuous_cpow_neg_sub c hz)
      (z.im ^ (-c)) (norm_cpow_neg_sub_le hc hz))

/-- Locally uniform convergence of `genStieltjesTransform` on `{z : ℂ | 0 < z.im}` under weak
convergence of probability measures. -/
theorem tendstoLocallyUniformlyOn_genStieltjesTransform {ι : Type*} {l : Filter ι}
    {ηs : ι → ProbabilityMeasure ℝ} {η : ProbabilityMeasure ℝ} (h : Tendsto ηs l (𝓝 η))
    {c : ℝ} (hc : 0 ≤ c) :
    TendstoLocallyUniformlyOn (fun i z ↦ genStieltjesTransform c (ηs i : Measure ℝ) z)
      (genStieltjesTransform c (η : Measure ℝ)) l {z : ℂ | 0 < z.im} := by
  have hlocbdd : TauCeti.IsLocallyBoundedOn
      (fun i z ↦ genStieltjesTransform c (ηs i : Measure ℝ) z) {z : ℂ | 0 < z.im} := by
    refine TauCeti.isLocallyBoundedOn_def.mpr fun K hKU hK ↦ ?_
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, fun _ _ hx ↦ False.elim hx⟩
    · obtain ⟨z₀, hz₀K, hz₀min⟩ :=
        hK.exists_isMinOn hKne Complex.continuous_im.continuousOn
      refine ⟨z₀.im ^ (-c), fun i z hzK ↦ ?_⟩
      have hbound := norm_genStieltjesTransform_le (τ := (ηs i : Measure ℝ)) hc (hKU hzK)
      rw [probReal_univ, one_mul] at hbound
      exact hbound.trans
        (Real.rpow_le_rpow_of_nonpos (hKU hz₀K) (hz₀min hzK) (neg_nonpos.mpr hc))
  have hequi := hlocbdd.equicontinuousOn isOpen_upperHalfPlane fun _ ↦
    differentiableOn_genStieltjesTransform hc
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_upperHalfPlane]
  intro K hKU hK; have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hequiK : Equicontinuous
      (fun i (z : K) ↦ genStieltjesTransform c (ηs i : Measure ℝ) z) :=
    (equicontinuous_restrict_iff _).mpr (hequi.mono hKU)
  have hunif := (hequiK.tendsto_uniformFun_iff_pi l _).mpr
    (tendsto_pi_nhds.mpr fun z ↦ tendsto_genStieltjesTransform_of_tendsto h hc (hKU z.property))
  rw [UniformFun.tendsto_iff_tendstoUniformly] at hunif
  rwa [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]

/-- Locally uniform convergence of `deriv (genStieltjesTransform c (ηs i))` on
`{z : ℂ | 0 < z.im}` under weak convergence of probability measures. -/
theorem tendstoLocallyUniformlyOn_deriv_genStieltjesTransform {ι : Type*} {l : Filter ι}
    {ηs : ι → ProbabilityMeasure ℝ} {η : ProbabilityMeasure ℝ} (h : Tendsto ηs l (𝓝 η))
    {c : ℝ} (hc : 0 ≤ c) :
    TendstoLocallyUniformlyOn (fun i z ↦ deriv (genStieltjesTransform c (ηs i : Measure ℝ)) z)
      (deriv (genStieltjesTransform c (η : Measure ℝ))) l {z : ℂ | 0 < z.im} := by
  have h1 := tendstoLocallyUniformlyOn_genStieltjesTransform h (c := c + 1) (by linarith)
  have hconst : TendstoLocallyUniformlyOn (fun (_ : ι) (_ : ℂ) ↦ -(c : ℂ))
      (fun _ ↦ -(c : ℂ)) l {z : ℂ | 0 < z.im} :=
    (tendsto_const_nhds.tendstoUniformlyOn_const _).tendstoLocallyUniformlyOn
  have hmul := hconst.mul₀ h1 continuousOn_const
    (differentiableOn_genStieltjesTransform (by linarith)).continuousOn
  exact (hmul.congr_right fun _ hz ↦ (deriv_genStieltjesTransform hc hz).symm).congr
    fun _ _ hz ↦ (deriv_genStieltjesTransform hc hz).symm

end ProbabilityMeasure

/-! ### Imaginary-Axis Asymptotics and Hurwitz Non-Vanishing -/

/-- Imaginary-axis asymptotic `(i y) ^ c * genStieltjesTransform c τ (i y) → τ(ℝ)`. -/
theorem tendsto_cpow_mul_genStieltjesTransform_of_isFiniteMeasure {c : ℝ} (hc : 0 ≤ c)
    {τ : Measure ℝ} [IsFiniteMeasure τ] :
    Tendsto
      (fun y : ℝ ↦ ((y : ℂ) * I) ^ (c : ℂ) * genStieltjesTransform c τ ((y : ℂ) * I))
      atTop (𝓝 (τ.real Set.univ : ℂ)) := by
  have hlim : Tendsto
      (fun y : ℝ ↦ ∫ x : ℝ, (1 + ((x / y : ℝ) : ℂ) * I) ^ (-(c : ℂ)) ∂τ)
      atTop (𝓝 (∫ _ : ℝ, (1 : ℂ) ∂τ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
      (integrable_const 1) ?_
    · exact (eventually_gt_atTop (0 : ℝ)).mono fun y _ ↦
        (continuous_iff_continuousAt.mpr fun x ↦
          (continuousAt_cpow_const (Or.inl (by simp))).tendsto.comp
            ((continuous_one_add_div_mul_I y).continuousAt (x := x))).aestronglyMeasurable
    · refine (eventually_gt_atTop (0 : ℝ)).mono fun y _ ↦ ae_of_all _ fun x ↦ ?_
      have hre : (1 : ℝ) ≤ ‖(1 : ℂ) + ((x / y : ℝ) : ℂ) * I‖ := by
        simpa using Complex.abs_re_le_norm ((1 : ℂ) + ((x / y : ℝ) : ℂ) * I)
      rw [show (-(c : ℂ)) = ((-c : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real]
      exact (Real.rpow_le_rpow_of_nonpos zero_lt_one hre (neg_nonpos.mpr hc)).trans_eq
        (Real.one_rpow (-c))
    · refine ae_of_all _ fun x ↦ ?_
      have hcomp := (continuousAt_cpow_const (b := -(c : ℂ)) (Or.inl zero_lt_one)).tendsto.comp
        (tendsto_one_add_div_mul_I x)
      rwa [Complex.one_cpow] at hcomp
  have hval : ∫ _ : ℝ, (1 : ℂ) ∂τ = (τ.real Set.univ : ℂ) := by simp [Complex.real_smul]
  rw [hval] at hlim; refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  rw [genStieltjesTransform_def, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x ↦ (cpow_mul_I_mul_cpow_neg_sub hy x).symm)

/-- Imaginary-axis asymptotic `(i y) ^ c * genStieltjesTransform c τ (i y) → 1`. -/
theorem tendsto_cpow_mul_genStieltjesTransform {c : ℝ} (hc : 0 ≤ c) {τ : Measure ℝ}
    [IsProbabilityMeasure τ] :
    Tendsto
      (fun y : ℝ ↦ ((y : ℂ) * I) ^ (c : ℂ) * genStieltjesTransform c τ ((y : ℂ) * I))
      atTop (𝓝 1) := by
  simpa using tendsto_cpow_mul_genStieltjesTransform_of_isFiniteMeasure (τ := τ) hc

/-- Derivative asymptotic `(i y) ^ (c + 1) * deriv (genStieltjesTransform c τ) (i y) → -c`. -/
theorem tendsto_cpow_mul_deriv_genStieltjesTransform {c : ℝ} (hc : 0 ≤ c) {τ : Measure ℝ}
    [IsProbabilityMeasure τ] :
    Tendsto (fun y : ℝ ↦ ((y : ℂ) * I) ^ ((c + 1 : ℝ) : ℂ) *
      deriv (genStieltjesTransform c τ) ((y : ℂ) * I)) atTop (𝓝 (-(c : ℂ))) := by
  have h1 := (tendsto_cpow_mul_genStieltjesTransform (τ := τ) (c := c + 1)
    (by linarith)).const_mul (-(c : ℂ))
  rw [mul_one] at h1; refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  rw [deriv_genStieltjesTransform hc (by simpa using hy)]; ring

/-- Norm asymptotic `y ^ c * ‖genStieltjesTransform c τ (i y)‖ → 1` as `y → +∞`. -/
theorem tendsto_rpow_mul_norm_genStieltjesTransform {c : ℝ} (hc : 0 ≤ c) {τ : Measure ℝ}
    [IsProbabilityMeasure τ] :
    Tendsto (fun y : ℝ ↦ y ^ c * ‖genStieltjesTransform c τ ((y : ℂ) * I)‖)
      atTop (𝓝 1) := by
  have hnorm := (tendsto_cpow_mul_genStieltjesTransform (τ := τ) hc).norm
  rw [norm_one] at hnorm; refine hnorm.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  rw [norm_mul, Complex.norm_cpow_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_of_nonneg hy.le]

/-- `genStieltjesTransform c τ` is not identically zero on `{z : ℂ | 0 < z.im}`. -/
theorem exists_genStieltjesTransform_ne_zero {c : ℝ} (hc : 0 ≤ c) {τ : Measure ℝ}
    [IsProbabilityMeasure τ] : ∃ z : ℂ, 0 < z.im ∧ genStieltjesTransform c τ z ≠ 0 := by
  have hev := (tendsto_cpow_mul_genStieltjesTransform (τ := τ) hc).eventually
    (isOpen_ne.mem_nhds one_ne_zero)
  obtain ⟨y, hy0, hyne⟩ := ((eventually_gt_atTop (0 : ℝ)).and hev).exists
  exact ⟨(y : ℂ) * I, by simpa using hy0, right_ne_zero_of_mul hyne⟩

/-- Hurwitz non-vanishing for locally uniform limits equal to `genStieltjesTransform c η`. -/
theorem genStieltjesTransform_ne_zero_of_tendstoLocallyUniformlyOn {ι : Type*} {l : Filter ι}
    {F : ι → ℂ → ℂ} {c : ℝ} (hc : 0 ≤ c) {η : Measure ℝ} [IsProbabilityMeasure η]
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) {z : ℂ | 0 < z.im})
    (hconv : TendstoLocallyUniformlyOn F (genStieltjesTransform c η) l {z : ℂ | 0 < z.im})
    (hne : ∃ᶠ i in l, ∀ z : ℂ, 0 < z.im → F i z ≠ 0) :
    ∀ z : ℂ, 0 < z.im → genStieltjesTransform c η z ≠ 0 := by
  rcases TauCeti.hurwitz isOpen_upperHalfPlane convex_upperHalfPlane.isPreconnected
      hF hconv hne with h | hzero
  · exact h
  · obtain ⟨z, hz, hne0⟩ := exists_genStieltjesTransform_ne_zero (τ := η) hc
    exact False.elim (hne0 (hzero z hz))

/-! ### Logarithmic Potential and Logarithmic-Derivative Recovery -/

/-- Complex logarithmic potential `logPotential μ z = ∫ x : ℝ, Complex.log (z - x) ∂μ`. -/
@[expose] def logPotential (μ : Measure ℝ) (z : ℂ) : ℂ := ∫ x : ℝ, Complex.log (z - (x : ℂ)) ∂μ

theorem logPotential_def (μ : Measure ℝ) (z : ℂ) :
    logPotential μ z = ∫ x : ℝ, Complex.log (z - (x : ℂ)) ∂μ := rfl

@[simp, grind =]
theorem logPotential_zero_measure (z : ℂ) : logPotential (0 : Measure ℝ) z = 0 := by
  simp [logPotential_def]

@[simp, grind =]
theorem logPotential_dirac (x : ℝ) (z : ℂ) :
    logPotential (Measure.dirac x) z = Complex.log (z - (x : ℂ)) := by simp [logPotential_def]

/-- Integrability of `x ↦ Complex.log (z - x)` when `0 < z.im` under finite log moment. -/
theorem integrable_log_sub {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hlog : Integrable (fun x : ℝ ↦ Real.log (1 + |x|)) μ) {z : ℂ} (hz : 0 < z.im) :
    Integrable (fun x : ℝ ↦ Complex.log (z - (x : ℂ))) μ := by
  have hcont : Continuous (fun x : ℝ ↦ Complex.log (z - (x : ℂ))) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (continuousAt_clog (sub_ofReal_mem_slitPlane hz x)).tendsto.comp
        ((continuous_const.sub Complex.continuous_ofReal).continuousAt (x := x))
  refine ((integrable_const (|Real.log z.im| + Real.log (1 + ‖z‖) + Real.pi)).add hlog).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  have hlower : Real.log z.im ≤ Real.log ‖z - (x : ℂ)‖ :=
    Real.log_le_log hz (im_le_norm_sub_ofReal hz x)
  have hnorm_le : ‖z - (x : ℂ)‖ ≤ (1 + ‖z‖) * (1 + |x|) := by
    calc ‖z - (x : ℂ)‖ ≤ ‖z‖ + ‖(x : ℂ)‖ := norm_sub_le z (x : ℂ)
      _ = ‖z‖ + |x| := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (1 + ‖z‖) * (1 + |x|) := by nlinarith [norm_nonneg z, abs_nonneg x]
  have hupper : Real.log ‖z - (x : ℂ)‖ ≤ Real.log (1 + ‖z‖) + Real.log (1 + |x|) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (lt_of_lt_of_le hz (im_le_norm_sub_ofReal hz x)) hnorm_le
  have hlog_z : 0 ≤ Real.log (1 + ‖z‖) := Real.log_nonneg (by linarith [norm_nonneg z])
  have hlog_x : 0 ≤ Real.log (1 + |x|) := Real.log_nonneg (by linarith [abs_nonneg x])
  have habs : |Real.log ‖z - (x : ℂ)‖| ≤
      |Real.log z.im| + Real.log (1 + ‖z‖) + Real.log (1 + |x|) :=
    abs_le.mpr ⟨by linarith [neg_abs_le (Real.log z.im)],
      by linarith [abs_nonneg (Real.log z.im)]⟩
  exact (norm_log_le_abs_log_norm_add_pi (z - (x : ℂ))).trans (by linarith)

/-- Differentiation under the integral sign for `logPotential` on `{z : ℂ | 0 < z.im}`. -/
theorem hasDerivAt_logPotential {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hlog : Integrable (fun x : ℝ ↦ Real.log (1 + |x|)) μ) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (logPotential μ) (-resolventTransform μ z) z := by
  let s : Set ℂ := Metric.ball z (z.im / 2)
  have hs : s ∈ 𝓝 z := Metric.ball_mem_nhds z (half_pos hz)
  let F : ℂ → ℝ → ℂ := fun w x ↦ Complex.log (w - (x : ℂ))
  let F' : ℂ → ℝ → ℂ := fun w x ↦ (w - (x : ℂ))⁻¹
  have hmeas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w) μ := by
    filter_upwards [hs] with _ hw
    exact (integrable_log_sub hlog
      (lt_trans (half_pos hz) (ball_im_gt_half hw))).aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable (F' z) μ :=
    ((continuous_const.sub Complex.continuous_ofReal).inv₀
      (sub_ofReal_ne_zero hz)).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂μ, ∀ w ∈ s, ‖F' w x‖ ≤ (z.im / 2)⁻¹ :=
    ae_of_all _ fun x w hw ↦ by
      have hwim : z.im / 2 < w.im := ball_im_gt_half hw
      dsimp only [F']; rw [norm_inv]
      exact inv_anti₀ (half_pos hz)
        (hwim.le.trans (im_le_norm_sub_ofReal (lt_trans (half_pos hz) hwim) x))
  have hdiff : ∀ᵐ x ∂μ, ∀ w ∈ s, HasDerivAt (fun u : ℂ ↦ F u x) (F' w x) w :=
    ae_of_all _ fun x w hw ↦ by
      simpa only [div_eq_inv_mul, mul_one, F, F'] using
        ((hasDerivAt_id' w).sub_const (x : ℂ)).clog
          (sub_ofReal_mem_slitPlane (lt_trans (half_pos hz) (ball_im_gt_half hw)) x)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hmeas
    (integrable_log_sub hlog hz) hmeas' hbound (integrable_const _) hdiff).2
  have hval : ∫ a : ℝ, F' z a ∂μ = -resolventTransform μ z := by
    rw [resolventTransform_apply, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [F']
    rw [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, ← inv_neg, neg_sub]
  rwa [hval] at hmain

/-- Derivative formula for `logPotential` on `{z : ℂ | 0 < z.im}`. -/
theorem deriv_logPotential {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hlog : Integrable (fun x : ℝ ↦ Real.log (1 + |x|)) μ) {z : ℂ} (hz : 0 < z.im) :
    deriv (logPotential μ) z = -resolventTransform μ z :=
  (hasDerivAt_logPotential hlog hz).deriv

/-- Holomorphy of `logPotential` on `{z : ℂ | 0 < z.im}`. -/
theorem differentiableOn_logPotential {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hlog : Integrable (fun x : ℝ ↦ Real.log (1 + |x|)) μ) :
    DifferentiableOn ℂ (logPotential μ) {z : ℂ | 0 < z.im} :=
  fun _ hz ↦ (hasDerivAt_logPotential hlog hz).differentiableAt.differentiableWithinAt

/-- Complex analyticity of `logPotential` on `{z : ℂ | 0 < z.im}`. -/
theorem analyticOnNhd_logPotential {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hlog : Integrable (fun x : ℝ ↦ Real.log (1 + |x|)) μ) :
    AnalyticOnNhd ℂ (logPotential μ) {z : ℂ | 0 < z.im} :=
  (differentiableOn_logPotential hlog).analyticOnNhd isOpen_upperHalfPlane

/-- Derivative of `w ↦ Complex.exp (-c * logPotential μ w)` on `{z : ℂ | 0 < z.im}`. -/
theorem hasDerivAt_exp_neg_mul_logPotential (c : ℝ) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hlog : Integrable (fun x : ℝ ↦ Real.log (1 + |x|)) μ) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (fun w ↦ Complex.exp (-(c : ℂ) * logPotential μ w))
      ((c : ℂ) * resolventTransform μ z * Complex.exp (-(c : ℂ) * logPotential μ z)) z := by
  convert ((hasDerivAt_logPotential hlog hz).const_mul (-(c : ℂ))).cexp using 1; ring

/-- Imaginary-axis asymptotic `(i y) ^ c * exp (-c * logPotential μ (i y)) → 1`. -/
theorem tendsto_cpow_mul_exp_neg_mul_logPotential (c : ℝ) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hlog : Integrable (fun x : ℝ ↦ Real.log (1 + |x|)) μ) :
    Tendsto (fun y : ℝ ↦ ((y : ℂ) * I) ^ (c : ℂ) *
      Complex.exp (-(c : ℂ) * logPotential μ ((y : ℂ) * I))) atTop (𝓝 1) := by
  have hdiff_lim : Tendsto
      (fun y : ℝ ↦ ∫ x : ℝ, Complex.log (1 + ((x / y : ℝ) : ℂ) * I) ∂μ)
      atTop (𝓝 (∫ _ : ℝ, (0 : ℂ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ ↦ Real.log (1 + |x|) + Real.pi) ?_ ?_ (hlog.add (integrable_const Real.pi)) ?_
    · exact (eventually_ge_atTop (1 : ℝ)).mono fun y _ ↦
        (continuous_iff_continuousAt.mpr fun x ↦
          (continuousAt_clog (Or.inl (by simp))).tendsto.comp
            ((continuous_one_add_div_mul_I y).continuousAt (x := x))).aestronglyMeasurable
    · refine (eventually_ge_atTop (1 : ℝ)).mono fun y hy ↦ ae_of_all _ fun x ↦ ?_
      set u : ℂ := 1 + ((x / y : ℝ) : ℂ) * I
      have hu_ge : (1 : ℝ) ≤ ‖u‖ := by simpa [u] using Complex.abs_re_le_norm u
      have hu_le : ‖u‖ ≤ 1 + |x| := by
        calc ‖u‖ ≤ ‖(1 : ℂ)‖ + ‖((x / y : ℝ) : ℂ) * I‖ := norm_add_le _ _
          _ = 1 + |x| / y := by
              rw [norm_one, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
                abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hy)]
          _ ≤ 1 + |x| := by gcongr; exact div_le_self (abs_nonneg x) hy
      have hlog_le : Real.log ‖u‖ ≤ Real.log (1 + |x|) :=
        Real.log_le_log (lt_of_lt_of_le zero_lt_one hu_ge) hu_le
      calc ‖Complex.log u‖ ≤ |Real.log ‖u‖| + Real.pi := norm_log_le_abs_log_norm_add_pi u
        _ = Real.log ‖u‖ + Real.pi := by rw [abs_of_nonneg (Real.log_nonneg hu_ge)]
        _ ≤ Real.log (1 + |x|) + Real.pi := by linarith
    · refine ae_of_all _ fun x ↦ ?_
      have hcomp := (continuousAt_clog (Or.inl zero_lt_one)).tendsto.comp
        (tendsto_one_add_div_mul_I x)
      rwa [Complex.log_one] at hcomp
  rw [integral_zero] at hdiff_lim
  have hmul_lim : Tendsto
      (fun y : ℝ ↦ -(c : ℂ) * ∫ x : ℝ, Complex.log (1 + ((x / y : ℝ) : ℂ) * I) ∂μ)
      atTop (𝓝 0) := by simpa using hdiff_lim.const_mul (-(c : ℂ))
  have hexp := (Complex.continuous_exp.tendsto 0).comp hmul_lim
  rw [Complex.exp_zero] at hexp; refine hexp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hyI : (y : ℂ) * I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne') Complex.I_ne_zero
  have hint_log : Integrable (fun x : ℝ ↦ Complex.log ((y : ℂ) * I - (x : ℂ))) μ :=
    integrable_log_sub hlog (by simpa using hy)
  have hsub : ∫ x : ℝ, Complex.log (1 + ((x / y : ℝ) : ℂ) * I) ∂μ =
      logPotential μ ((y : ℂ) * I) - Complex.log ((y : ℂ) * I) := by
    have hpt : (fun x : ℝ ↦ Complex.log (1 + ((x / y : ℝ) : ℂ) * I)) =
        fun x : ℝ ↦ Complex.log ((y : ℂ) * I - (x : ℂ)) - Complex.log ((y : ℂ) * I) := by
      ext x; rw [log_mul_I_sub_ofReal hy x, add_sub_cancel_left]
    rw [hpt, integral_sub hint_log (integrable_const _), logPotential_def, integral_const,
      probReal_univ, one_smul]
  dsimp only [Function.comp_def]
  rw [hsub, Complex.cpow_def_of_ne_zero hyI, ← Complex.exp_add]; congr 1; ring

/-- Logarithmic-derivative recovery of `genStieltjesTransform c η = exp (-c * logPotential μ)` on
`{z : ℂ | 0 < z.im}`. -/
theorem genStieltjesTransform_eq_exp_neg_mul_logPotential {c : ℝ} (hc : 0 ≤ c)
    {μ η : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (hlog : Integrable (fun x : ℝ ↦ Real.log (1 + |x|)) μ)
    (hne : ∀ z : ℂ, 0 < z.im → genStieltjesTransform c η z ≠ 0)
    (hlogderiv : ∀ z : ℂ, 0 < z.im →
      deriv (genStieltjesTransform c η) z / genStieltjesTransform c η z =
        (c : ℂ) * resolventTransform μ z) :
    ∀ z : ℂ, 0 < z.im →
      genStieltjesTransform c η z = Complex.exp (-(c : ℂ) * logPotential μ z) := by
  let Q : ℂ → ℂ :=
    fun z ↦ genStieltjesTransform c η z * Complex.exp ((c : ℂ) * logPotential μ z)
  have hQ_deriv : ∀ z : ℂ, 0 < z.im → HasDerivAt Q 0 z := fun z hz ↦ by
    have hG := ((differentiableOn_genStieltjesTransform (τ := η) hc z hz).differentiableAt
      (isOpen_upperHalfPlane.mem_nhds hz)).hasDerivAt
    have hE : HasDerivAt (fun w ↦ Complex.exp ((c : ℂ) * logPotential μ w))
        (-(c : ℂ) * resolventTransform μ z * Complex.exp ((c : ℂ) * logPotential μ z)) z := by
      convert ((hasDerivAt_logPotential hlog hz).const_mul (c : ℂ)).cexp using 1; ring
    convert hG.mul hE using 1; rw [(div_eq_iff (hne z hz)).mp (hlogderiv z hz)]; ring
  have hQ_const : ∀ z : ℂ, 0 < z.im → ∀ w : ℂ, 0 < w.im → Q z = Q w :=
    fun z hz w hw ↦ isOpen_upperHalfPlane.is_const_of_deriv_eq_zero
      convex_upperHalfPlane.isPreconnected
      (fun u hu ↦ (hQ_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hQ_deriv u hu).deriv) hz hw
  have hQ_lim : Tendsto (fun y : ℝ ↦ Q ((y : ℂ) * I)) atTop (𝓝 1) := by
    have hdiv := (tendsto_cpow_mul_genStieltjesTransform (τ := η) hc).div
      (tendsto_cpow_mul_exp_neg_mul_logPotential c hlog) one_ne_zero
    rw [div_one] at hdiv; refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hpow : ((y : ℂ) * I) ^ (c : ℂ) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne') Complex.I_ne_zero)]
      exact Complex.exp_ne_zero _
    dsimp only [Q, Pi.div_def]
    rw [mul_div_mul_left _ _ hpow, div_eq_mul_inv, ← Complex.exp_neg]; congr 2; ring
  intro z hz
  have hQz : Q z = 1 := tendsto_nhds_unique tendsto_const_nhds <|
    hQ_lim.congr' <| (eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦
      (hQ_const z hz ((y : ℂ) * I) (by simpa using hy)).symm
  calc genStieltjesTransform c η z
      = Q z * Complex.exp (-(c : ℂ) * logPotential μ z) := by
        dsimp only [Q]; rw [mul_assoc, ← Complex.exp_add, show (c : ℂ) * logPotential μ z +
          -(c : ℂ) * logPotential μ z = 0 by ring, Complex.exp_zero, mul_one]
    _ = Complex.exp (-(c : ℂ) * logPotential μ z) := by rw [hQz, one_mul]

/-! ### Geronimo--Hill Stieltjes Continuity Theorem -/

namespace ProbabilityMeasure

open _root_.MeasureTheory.ProbabilityMeasure in
/-- **Geronimo--Hill Stieltjes continuity theorem** on `{z : ℂ | 0 < z.im}`. -/
theorem existsUnique_tendsto_of_tendsto_resolventTransform
    {ρs : ℕ → ProbabilityMeasure ℝ} {m : ℂ → ℂ}
    (hm_conv : ∀ z : ℂ, 0 < z.im →
      Tendsto (fun n ↦ resolventTransform (ρs n : Measure ℝ) z) atTop (𝓝 (m z)))
    (hm_asymp : Tendsto (fun y : ℝ ↦ (y : ℂ) * I * m ((y : ℂ) * I)) atTop (𝓝 (-1))) :
    ∃! ρ : ProbabilityMeasure ℝ, Tendsto ρs atTop (𝓝 ρ) ∧
      ∀ z : ℂ, 0 < z.im → m z = resolventTransform (ρ : Measure ℝ) z := by
  have htight : IsTightMeasureSet (Set.range fun n ↦ (ρs n : Measure ℝ)) :=
    isTightMeasureSet_range_of_tendsto_resolventTransform hm_asymp fun y hy ↦
      hm_conv ((y : ℂ) * I) (by simpa using hy)
  have hset_eq : {x : Measure ℝ | ∃ n, (ρs n : Measure ℝ) = x} =
      Set.range (fun n ↦ (ρs n : Measure ℝ)) := rfl
  have hset_pm : {x : Measure ℝ | ∃ μ ∈ {x | ∃ n, ρs n = x}, (μ : Measure ℝ) = x} =
      Set.range (fun n ↦ (ρs n : Measure ℝ)) := by ext; simp [Set.mem_range]
  have hcompact : IsCompact (closure {ρs n | n}) :=
    isCompact_closure_of_isTightMeasureSet (by rwa [hset_pm])
  obtain ⟨ρ, -, hρ_ultra⟩ := hcompact.ultrafilter_le_nhds ((Ultrafilter.of atTop).map ρs)
    (.trans (by simp) (Filter.monotone_principal subset_closure))
  have hm_eq : ∀ z : ℂ, 0 < z.im → m z = resolventTransform (ρ : Measure ℝ) z :=
    fun z hz ↦ tendsto_nhds_unique ((hm_conv z hz).mono_left (Ultrafilter.of_le atTop))
      (tendsto_resolventTransform_of_tendsto hρ_ultra hz.ne')
  have hρ_tendsto : Tendsto ρs atTop (𝓝 ρ) :=
    tendsto_of_isTightMeasureSet_of_tendsto_resolventTransform (by rwa [hset_eq])
      fun z hz ↦ by simpa [← hm_eq z hz] using hm_conv z hz
  exact ⟨ρ, ⟨hρ_tendsto, hm_eq⟩, fun _ ⟨h, _⟩ ↦ tendsto_nhds_unique h hρ_tendsto⟩

end ProbabilityMeasure

/-! ### Imaginary-Axis Logarithmic-Modulus Integration Bound -/

private lemma hasDerivAt_log_norm_comp_mul_I {G : ℂ → ℂ} {G' : ℂ} {r : ℝ}
    (hG : HasDerivAt G G' ((r : ℂ) * I)) (hne : G ((r : ℂ) * I) ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.log ‖G ((t : ℂ) * I)‖)
      ((I * G' / G ((r : ℂ) * I)).re) r := by
  have hline : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * I) I r := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const I
  have hf : HasDerivAt (fun t : ℝ ↦ G ((t : ℂ) * I)) (I * G') r := by
    simpa only [Function.comp_def, smul_eq_mul] using hG.scomp r hline
  have hre : HasDerivAt (fun t : ℝ ↦ (G ((t : ℂ) * I)).re) (I * G').re r :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hf
  have him : HasDerivAt (fun t : ℝ ↦ (G ((t : ℂ) * I)).im) (I * G').im r :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt r hf
  have hsq : HasDerivAt (fun t : ℝ ↦ (G ((t : ℂ) * I)).re ^ 2 + (G ((t : ℂ) * I)).im ^ 2)
      (2 * (G ((r : ℂ) * I)).re * (I * G').re + 2 * (G ((r : ℂ) * I)).im * (I * G').im) r := by
    convert (hre.pow 2).add (him.pow 2) using 1; ring
  have hnsq_ne : (G ((r : ℂ) * I)).re ^ 2 + (G ((r : ℂ) * I)).im ^ 2 ≠ 0 := by
    simpa [Complex.normSq_apply, sq] using (Complex.normSq_pos.mpr hne).ne'
  have hlog := (hsq.log hnsq_ne).const_mul (1 / 2 : ℝ)
  have hfun : (fun t : ℝ ↦ (1 / 2 : ℝ) *
      Real.log ((G ((t : ℂ) * I)).re ^ 2 + (G ((t : ℂ) * I)).im ^ 2)) =
      fun t : ℝ ↦ Real.log ‖G ((t : ℂ) * I)‖ := by
    ext t; have hnorm : ‖G ((t : ℂ) * I)‖ =
        Real.sqrt ((G ((t : ℂ) * I)).re ^ 2 + (G ((t : ℂ) * I)).im ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply, sq, sq]
    rw [hnorm, Real.log_sqrt (by positivity)]; ring
  rw [hfun] at hlog; convert hlog using 1
  rw [Complex.div_re, Complex.normSq_apply, sq, sq]; field_simp [hnsq_ne]

private lemma log_rpow_norm_genStieltjesTransform_sub_eq {c : ℝ} (hc : 0 < c)
    {η ρ : Measure ℝ} [IsProbabilityMeasure η] [IsProbabilityMeasure ρ]
    (hne : ∀ z : ℂ, 0 < z.im → genStieltjesTransform c η z ≠ 0)
    (hlogderiv : ∀ z : ℂ, 0 < z.im →
      deriv (genStieltjesTransform c η) z / genStieltjesTransform c η z =
        (c : ℂ) * resolventTransform ρ z) {R : ℝ} (hR : 1 ≤ R) :
    Real.log (R ^ c * ‖genStieltjesTransform c η ((R : ℂ) * I)‖) -
        Real.log ‖genStieltjesTransform c η I‖ =
      (c / 2) * ∫ x : ℝ, Real.log ((1 + x ^ 2) / (1 + x ^ 2 / R ^ 2)) ∂ρ := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hderiv : ∀ r ∈ Set.uIcc (1 : ℝ) R,
      HasDerivAt (fun t : ℝ ↦ Real.log ‖genStieltjesTransform c η ((t : ℂ) * I)‖)
        (-c * (resolventTransform ρ ((r : ℂ) * I)).im) r := by
    intro r hr; rw [Set.uIcc_of_le hR] at hr
    have hrim : 0 < ((r : ℂ) * I).im := by simpa using lt_of_lt_of_le zero_lt_one hr.1
    have hG := ((differentiableOn_genStieltjesTransform (τ := η) hc.le _ hrim).differentiableAt
      (isOpen_upperHalfPlane.mem_nhds hrim)).hasDerivAt
    convert hasDerivAt_log_norm_comp_mul_I hG (hne _ hrim) using 1
    rw [mul_div_assoc, hlogderiv _ hrim]; simp
  have hcont_im : ContinuousOn (fun r : ℝ ↦ -c * (resolventTransform ρ ((r : ℂ) * I)).im)
      (Set.uIcc (1 : ℝ) R) := by
    rw [Set.uIcc_of_le hR]; refine ContinuousOn.mul continuousOn_const fun r hr ↦ ?_
    have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr.1
    have hnotmem : (r : ℂ) * I ∉ algebraMap ℝ ℂ '' ρ.support := fun hmem ↦ by
      rcases hmem with ⟨x, -, hx⟩
      exact hrpos.ne' (by simpa using (congrArg Complex.im hx).symm)
    have hres := (hasDerivAt_resolventTransform ((r : ℂ) * I) hnotmem).continuousAt
    have hcomp_at : ContinuousAt (fun t : ℝ ↦ (resolventTransform ρ ((t : ℂ) * I)).im) r :=
      Complex.continuous_im.continuousAt.tendsto.comp (hres.tendsto.comp
        ((Complex.continuous_ofReal.mul continuous_const).continuousAt (x := r)))
    exact hcomp_at.continuousWithinAt
  have hftc : ∫ r in (1 : ℝ)..R, (-c * (resolventTransform ρ ((r : ℂ) * I)).im) =
      Real.log ‖genStieltjesTransform c η ((R : ℂ) * I)‖ -
        Real.log ‖genStieltjesTransform c η I‖ := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_im.intervalIntegrable
  have hswap : ∫ r in (1 : ℝ)..R, (resolventTransform ρ ((r : ℂ) * I)).im =
      ∫ x : ℝ, (∫ r in (1 : ℝ)..R, r / (x ^ 2 + r ^ 2)) ∂ρ := by
    simp_rw [show ∀ r : ℝ, (resolventTransform ρ ((r : ℂ) * I)).im =
      ∫ x : ℝ, r / (x ^ 2 + r ^ 2) ∂ρ from fun r ↦ by simp [im_resolventTransform]]
    rw [intervalIntegral_integral_swap]
    have : IsFiniteMeasure (volume.restrict (Set.uIoc (1 : ℝ) R)) := isFiniteMeasure_restrict.2
      (ne_top_of_le_ne_top isCompact_uIcc.measure_lt_top.ne (measure_mono Set.uIoc_subset_uIcc))
    refine Integrable.of_bound (measurable_fst.div
      ((measurable_snd.pow_const 2).add (measurable_fst.pow_const 2))).aestronglyMeasurable 1 ?_
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_le (by fun_prop) (by fun_prop))]
    refine ae_restrict_of_forall_mem measurableSet_uIoc fun r hr ↦ ae_of_all _ fun x ↦ ?_
    rw [Set.uIoc_of_le hR] at hr; have hr0 : 0 < r := lt_trans zero_lt_one hr.1
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc r / (x ^ 2 + r ^ 2) ≤ r / r ^ 2 :=
          div_le_div_of_nonneg_left hr0.le (by positivity) (by nlinarith)
      _ = r⁻¹ := by field_simp
      _ ≤ 1 := inv_le_one_of_one_le₀ hr.1.le
  have hinner : ∀ x : ℝ, ∫ r in (1 : ℝ)..R, r / (x ^ 2 + r ^ 2) =
      (1 / 2 : ℝ) * (Real.log (x ^ 2 + R ^ 2) - Real.log (x ^ 2 + 1)) := fun x ↦ by
    have hderiv_r : ∀ r ∈ Set.uIcc (1 : ℝ) R,
        HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log (x ^ 2 + t ^ 2))
          (r / (x ^ 2 + r ^ 2)) r := fun r hr ↦ by
      rw [Set.uIcc_of_le hR] at hr; have hpos : 0 < x ^ 2 + r ^ 2 := by nlinarith [hr.1]
      have h1 : HasDerivAt (fun t : ℝ ↦ x ^ 2 + t ^ 2) (2 * r) r := by
        simpa using (hasDerivAt_pow 2 r).const_add (x ^ 2)
      have h2 := (h1.log hpos.ne').const_mul (1 / 2 : ℝ)
      rwa [show (1 / 2 : ℝ) * (2 * r / (x ^ 2 + r ^ 2)) = r / (x ^ 2 + r ^ 2) by ring] at h2
    have hcont_r : ContinuousOn (fun r : ℝ ↦ r / (x ^ 2 + r ^ 2)) (Set.uIcc (1 : ℝ) R) := by
      rw [Set.uIcc_of_le hR]; exact continuousOn_id.div (by fun_prop) fun r hr ↦ by nlinarith [hr.1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_r hcont_r.intervalIntegrable]
    norm_num; ring
  have hlog_lhs : Real.log (R ^ c * ‖genStieltjesTransform c η ((R : ℂ) * I)‖) -
      Real.log ‖genStieltjesTransform c η I‖ = c * Real.log R +
        (Real.log ‖genStieltjesTransform c η ((R : ℂ) * I)‖ -
          Real.log ‖genStieltjesTransform c η I‖) := by
    rw [Real.log_mul (Real.rpow_pos_of_pos hRpos c).ne'
      (norm_ne_zero_iff.mpr (hne ((R : ℂ) * I) (by simpa using hRpos))), Real.log_rpow hRpos]; ring
  have hmeas_inner : Measurable
      (fun x : ℝ ↦ (1 / 2 : ℝ) * (Real.log (x ^ 2 + R ^ 2) - Real.log (x ^ 2 + 1))) :=
    measurable_const.mul
      ((Real.measurable_log.comp ((measurable_id.pow_const 2).add measurable_const)).sub
        (Real.measurable_log.comp ((measurable_id.pow_const 2).add measurable_const)))
  have hint_inner : Integrable
      (fun x : ℝ ↦ (1 / 2 : ℝ) * (Real.log (x ^ 2 + R ^ 2) - Real.log (x ^ 2 + 1))) ρ := by
    refine (integrable_const ((1 / 2 : ℝ) * Real.log (R ^ 2))).mono'
      hmeas_inner.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have h1 : 0 < x ^ 2 + 1 := by positivity
    have hR2 : 1 ≤ R ^ 2 := by nlinarith
    have hdiff_nonneg : 0 ≤ Real.log (x ^ 2 + R ^ 2) - Real.log (x ^ 2 + 1) :=
      sub_nonneg.mpr (Real.log_le_log h1 (by nlinarith))
    have hdiff_le : Real.log (x ^ 2 + R ^ 2) - Real.log (x ^ 2 + 1) ≤ Real.log (R ^ 2) := by
      rw [sub_le_iff_le_add, ← Real.log_mul (by positivity) h1.ne']
      exact Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith
  rw [hlog_lhs, ← hftc, intervalIntegral.integral_const_mul, hswap]; simp_rw [hinner]
  rw [show c * Real.log R = ∫ _ : ℝ, c * Real.log R ∂ρ by simp, ← integral_const_mul,
    ← integral_add (integrable_const _) (hint_inner.const_mul (-c)), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; have hposR : 0 < x ^ 2 + R ^ 2 := by positivity
  rw [show (1 + x ^ 2) / (1 + x ^ 2 / R ^ 2) = R ^ 2 * (x ^ 2 + 1) / (x ^ 2 + R ^ 2) by
      field_simp [hRpos.ne']; ring,
    Real.log_div (by positivity) hposR.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_pow]; push_cast; ring

private lemma integrable_and_integral_log_one_add_sq_of_genStieltjesTransform {c : ℝ} (hc : 0 < c)
    {η ρ : Measure ℝ} [IsProbabilityMeasure η] [IsProbabilityMeasure ρ]
    (hne : ∀ z : ℂ, 0 < z.im → genStieltjesTransform c η z ≠ 0)
    (hlogderiv : ∀ z : ℂ, 0 < z.im →
      deriv (genStieltjesTransform c η) z / genStieltjesTransform c η z =
        (c : ℂ) * resolventTransform ρ z) :
    Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ρ ∧
      ∫ x : ℝ, Real.log (1 + x ^ 2) ∂ρ =
        -(2 / c) * Real.log ‖genStieltjesTransform c η I‖ := by
  let Rseq : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let f : ℕ → ℝ → ℝ := fun n x ↦ Real.log ((1 + x ^ 2) / (1 + x ^ 2 / Rseq n ^ 2))
  have hRseq_ge : ∀ n, 1 ≤ Rseq n := fun n ↦ by
    dsimp [Rseq]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hf_nonneg : ∀ n x, 0 ≤ f n x := fun n x ↦ by
    refine Real.log_nonneg ?_; have hn : 1 ≤ Rseq n ^ 2 := by nlinarith [hRseq_ge n]
    rw [one_le_div (by positivity)]; gcongr; exact div_le_self (sq_nonneg x) hn
  have hf_mono : ∀ x, Monotone (fun n ↦ ENNReal.ofReal (f n x)) := fun x m n hmn ↦ by
    refine ENNReal.ofReal_le_ofReal (Real.log_le_log (by positivity) ?_)
    have hmn' : Rseq m ≤ Rseq n := by dsimp [Rseq]; exact_mod_cast Nat.add_le_add_right hmn 1
    have hsq : Rseq m ^ 2 ≤ Rseq n ^ 2 := by nlinarith [le_trans zero_le_one (hRseq_ge m)]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_; gcongr
  have hf_tendsto : ∀ x, Tendsto (fun n ↦ ENNReal.ofReal (f n x)) atTop
      (𝓝 (ENNReal.ofReal (Real.log (1 + x ^ 2)))) := fun x ↦ by
    have hsq_tendsto : Tendsto (fun n : ℕ ↦ Rseq n ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hden : Tendsto (fun n : ℕ ↦ 1 + x ^ 2 / Rseq n ^ 2) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hsq_tendsto)
    have hfrac : Tendsto (fun n : ℕ ↦ (1 + x ^ 2) / (1 + x ^ 2 / Rseq n ^ 2)) atTop
        (𝓝 (1 + x ^ 2)) := by
      simpa only [div_one, Pi.div_def] using
        (tendsto_const_nhds (x := 1 + x ^ 2)).div hden one_ne_zero
    exact ENNReal.tendsto_ofReal ((Real.continuousAt_log (by positivity)).tendsto.comp hfrac)
  have hf_meas_real : ∀ n, Measurable (f n) := fun n ↦
    Real.measurable_log.comp ((measurable_const.add (measurable_id.pow_const 2)).div
      (measurable_const.add ((measurable_id.pow_const 2).div measurable_const)))
  have hf_int : ∀ n, Integrable (f n) ρ := fun n ↦ by
    refine (integrable_const (Real.log (Rseq n ^ 2))).mono'
      (hf_meas_real n).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg n x)]
    refine Real.log_le_log (by positivity) ?_; rw [div_le_iff₀ (by positivity)]
    have hRpos : 0 < Rseq n := lt_of_lt_of_le zero_lt_one (hRseq_ge n)
    rw [show Rseq n ^ 2 * (1 + x ^ 2 / Rseq n ^ 2) = Rseq n ^ 2 + x ^ 2 by field_simp [hRpos.ne']]
    nlinarith [hRseq_ge n]
  have hlint_eq : ∀ n : ℕ, ∫⁻ x, ENNReal.ofReal (f n x) ∂ρ = ENNReal.ofReal ((2 / c) *
      (Real.log (Rseq n ^ c * ‖genStieltjesTransform c η ((Rseq n : ℂ) * I)‖) -
        Real.log ‖genStieltjesTransform c η I‖)) := fun n ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hf_int n) (ae_of_all _ (hf_nonneg n))]
    congr 1; rw [log_rpow_norm_genStieltjesTransform_sub_eq hc hne hlogderiv (hRseq_ge n)]
    dsimp only [f]; field_simp [hc.ne']
  have hrhs_tendsto : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((2 / c) *
      (Real.log (Rseq n ^ c * ‖genStieltjesTransform c η ((Rseq n : ℂ) * I)‖) -
        Real.log ‖genStieltjesTransform c η I‖)))
      atTop (𝓝 (ENNReal.ofReal (-(2 / c) * Real.log ‖genStieltjesTransform c η I‖))) := by
    have hnorm : Tendsto
        (fun n : ℕ ↦ Rseq n ^ c * ‖genStieltjesTransform c η ((Rseq n : ℂ) * I)‖)
        atTop (𝓝 1) := by
      simpa only [Function.comp_def] using
        (tendsto_rpow_mul_norm_genStieltjesTransform (τ := η) hc.le).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlog1 : Tendsto (fun n : ℕ ↦
        Real.log (Rseq n ^ c * ‖genStieltjesTransform c η ((Rseq n : ℂ) * I)‖))
        atTop (𝓝 0) := by
      have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp hnorm
      rwa [Real.log_one] at hcomp
    have h1 := (hlog1.sub_const (Real.log ‖genStieltjesTransform c η I‖)).const_mul (2 / c)
    exact ENNReal.tendsto_ofReal (by simpa [zero_sub, mul_neg, neg_mul] using h1)
  have hf_meas : ∀ n, Measurable (fun x ↦ ENNReal.ofReal (f n x)) :=
    fun n ↦ ENNReal.continuous_ofReal.measurable.comp (hf_meas_real n)
  have hmct := lintegral_tendsto_of_tendsto_of_monotone (μ := ρ)
    (fun n ↦ (hf_meas n).aemeasurable) (ae_of_all _ hf_mono) (ae_of_all _ hf_tendsto)
  have hlint : ∫⁻ x, ENNReal.ofReal (Real.log (1 + x ^ 2)) ∂ρ =
      ENNReal.ofReal (-(2 / c) * Real.log ‖genStieltjesTransform c η I‖) := by
    simp_rw [hlint_eq] at hmct; exact tendsto_nhds_unique hmct hrhs_tendsto
  have hlog_nonneg : ∀ x : ℝ, 0 ≤ Real.log (1 + x ^ 2) :=
    fun _ ↦ Real.log_nonneg (by nlinarith)
  have hint : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ρ := by
    refine ⟨(Real.measurable_log.comp
      (measurable_const.add (measurable_id.pow_const 2))).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show (fun x : ℝ ↦ ‖Real.log (1 + x ^ 2)‖ₑ) =
      fun x : ℝ ↦ ENNReal.ofReal (Real.log (1 + x ^ 2)) from
        funext fun x ↦ Real.eNorm_eq_ofReal (hlog_nonneg x), hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hG_le : ‖genStieltjesTransform c η I‖ ≤ 1 := by
    simpa using norm_genStieltjesTransform_le (τ := η) hc.le (z := I) (by simp)
  have hrhs_nonneg : 0 ≤ -(2 / c) * Real.log ‖genStieltjesTransform c η I‖ := by
    nlinarith [Real.log_nonpos (norm_nonneg _) hG_le, div_pos (two_pos : (0 : ℝ) < 2) hc]
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hlog_nonneg)
  rw [hlint] at hofReal
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hlog_nonneg) hrhs_nonneg).mp hofReal

/-- Integrability of `x ↦ Real.log (1 + x ^ 2)` under the logarithmic-derivative hypothesis. -/
theorem integrable_log_one_add_sq_of_genStieltjesTransform {c : ℝ} (hc : 0 < c)
    {η ρ : Measure ℝ} [IsProbabilityMeasure η] [IsProbabilityMeasure ρ]
    (hne : ∀ z : ℂ, 0 < z.im → genStieltjesTransform c η z ≠ 0)
    (hlogderiv : ∀ z : ℂ, 0 < z.im →
      deriv (genStieltjesTransform c η) z / genStieltjesTransform c η z =
        (c : ℂ) * resolventTransform ρ z) :
    Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ρ :=
  (integrable_and_integral_log_one_add_sq_of_genStieltjesTransform hc hne hlogderiv).1

/-- Exact value of `∫ x, Real.log (1 + x ^ 2) ∂ρ` from the logarithmic derivative. -/
theorem integral_log_one_add_sq_eq_of_genStieltjesTransform {c : ℝ} (hc : 0 < c)
    {η ρ : Measure ℝ} [IsProbabilityMeasure η] [IsProbabilityMeasure ρ]
    (hne : ∀ z : ℂ, 0 < z.im → genStieltjesTransform c η z ≠ 0)
    (hlogderiv : ∀ z : ℂ, 0 < z.im →
      deriv (genStieltjesTransform c η) z / genStieltjesTransform c η z =
        (c : ℂ) * resolventTransform ρ z) :
    ∫ x : ℝ, Real.log (1 + x ^ 2) ∂ρ =
      -(2 / c) * Real.log ‖genStieltjesTransform c η I‖ :=
  (integrable_and_integral_log_one_add_sq_of_genStieltjesTransform hc hne hlogderiv).2

/-- Upper bound on `∫ x, Real.log (1 + x ^ 2) ∂ρ` from the logarithmic derivative. -/
theorem integral_log_one_add_sq_le_of_genStieltjesTransform {c : ℝ} (hc : 0 < c)
    {η ρ : Measure ℝ} [IsProbabilityMeasure η] [IsProbabilityMeasure ρ]
    (hne : ∀ z : ℂ, 0 < z.im → genStieltjesTransform c η z ≠ 0)
    (hlogderiv : ∀ z : ℂ, 0 < z.im →
      deriv (genStieltjesTransform c η) z / genStieltjesTransform c η z =
        (c : ℂ) * resolventTransform ρ z) :
    ∫ x : ℝ, Real.log (1 + x ^ 2) ∂ρ ≤
      -(2 / c) * Real.log ‖genStieltjesTransform c η I‖ :=
  (integral_log_one_add_sq_eq_of_genStieltjesTransform hc hne hlogderiv).le

/-- Finite logarithmic moment `Integrable (fun x : ℝ ↦ Real.log (1 + |x|)) ρ`. -/
theorem integrable_log_one_add_abs_of_genStieltjesTransform {c : ℝ} (hc : 0 < c)
    {η ρ : Measure ℝ} [IsProbabilityMeasure η] [IsProbabilityMeasure ρ]
    (hne : ∀ z : ℂ, 0 < z.im → genStieltjesTransform c η z ≠ 0)
    (hlogderiv : ∀ z : ℂ, 0 < z.im →
      deriv (genStieltjesTransform c η) z / genStieltjesTransform c η z =
        (c : ℂ) * resolventTransform ρ z) :
    Integrable (fun x : ℝ ↦ Real.log (1 + |x|)) ρ := by
  have hsq := integrable_log_one_add_sq_of_genStieltjesTransform hc hne hlogderiv
  have hmeas : Measurable (fun x : ℝ ↦ Real.log (1 + |x|)) :=
    Real.measurable_log.comp (measurable_const.add continuous_abs.measurable)
  refine ((integrable_const (Real.log 2)).add hsq).mono' hmeas.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith [abs_nonneg x])),
    ← Real.log_mul two_ne_zero (by positivity)]
  exact Real.log_le_log (by positivity) (by nlinarith [sq_abs x, sq_nonneg (|x| - 1)])

/-! ### Non-Vacuity and Sharpness Witnesses -/

-- Positive witness: `Measure.dirac 0` satisfies the logarithmic-derivative identity at `c = 1`.
example :
    ∃ (μ η : Measure ℝ), IsProbabilityMeasure μ ∧ IsProbabilityMeasure η ∧
      (∀ z : ℂ, 0 < z.im → genStieltjesTransform 1 η z ≠ 0) ∧
      (∀ z : ℂ, 0 < z.im →
        deriv (genStieltjesTransform 1 η) z / genStieltjesTransform 1 η z =
          (1 : ℂ) * resolventTransform μ z) ∧
      (∀ z : ℂ, 0 < z.im →
        genStieltjesTransform 1 η z = Complex.exp (-(1 : ℂ) * logPotential μ z)) := by
  refine ⟨Measure.dirac 0, Measure.dirac 0, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · intro z hz
    rw [genStieltjesTransform_dirac, Complex.ofReal_zero, sub_zero, Complex.ofReal_one,
      Complex.cpow_neg_one]
    exact inv_ne_zero fun h ↦ hz.ne' (by simp [h])
  · intro z hz; have hz0 : z ≠ 0 := fun h ↦ hz.ne' (by simp [h])
    rw [deriv_genStieltjesTransform zero_le_one hz, genStieltjesTransform_dirac,
      genStieltjesTransform_dirac, resolventTransform_dirac, resolvent, Ring.inverse_eq_inv',
      Complex.coe_algebraMap, Complex.ofReal_zero, sub_zero, zero_sub, Complex.ofReal_one,
      show (1 + 1 : ℝ) = (2 : ℕ) by norm_num, Complex.ofReal_natCast, Complex.cpow_neg,
      Complex.cpow_natCast, Complex.cpow_neg_one]; field_simp [hz0]
  · intro z hz; have hz0 : z ≠ 0 := fun h ↦ hz.ne' (by simp [h])
    rw [genStieltjesTransform_dirac, logPotential_dirac, Complex.ofReal_zero, sub_zero,
      Complex.ofReal_one, Complex.cpow_neg_one, neg_one_mul, Complex.exp_neg, Complex.exp_log hz0]

-- Negative witness: `Measure.dirac 0` and `Measure.dirac 1` violate the identity at `z = I`.
example :
    ∃ (μ η : Measure ℝ), IsProbabilityMeasure μ ∧ IsProbabilityMeasure η ∧
      genStieltjesTransform 1 η I ≠ Complex.exp (-(1 : ℂ) * logPotential μ I) := by
  refine ⟨Measure.dirac 0, Measure.dirac 1, inferInstance, inferInstance, fun h ↦ ?_⟩
  rw [genStieltjesTransform_dirac, logPotential_dirac, Complex.ofReal_zero, sub_zero,
    Complex.ofReal_one, Complex.cpow_neg_one, neg_one_mul, Complex.exp_neg,
    Complex.exp_log Complex.I_ne_zero] at h
  have hre := congrArg Complex.re (inv_injective h); simp at hre

end PaperLib.MeasureTheory
