/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.Bergman
public import PaperLib.Analysis.CoronaCauchyBeltrami.WirtingerCalculus
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.InnerProductSpace.Harmonic.Ball
import TauCeti.Analysis.InnerProductSpace.Harmonic.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Convergence
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Subharmonic Mean-Value Bounds and Level-Set Estimates for Planar Harmonic Functions

Establishes reusable Wirtinger conjugation identities, holomorphic pullback of harmonicity,
Kuran's $L^p$ ($0 < p < \infty$) subharmonic mean-value inequalities and interior Wirtinger /
Fréchet derivative submean bounds on Euclidean discs in `ℂ`, the zero-measure zero-set theorem
for non-zero planar harmonic functions on connected open domains, and Luecking's uniform
superlevel-set lower bound for harmonic functions in $L^2(\mathbb{D}, \mathrm{d}A)$ under
standard Lean axioms.

## Main declarations

* `Complex.planarWirtingerDerivBar_eq_star_planarWirtingerDeriv_star`,
  `Complex.planarWirtingerDeriv_star`, `Complex.planarWirtingerDerivBar_star`,
  `Complex.norm_fderiv_apply_le_planarWirtingerDeriv`,
  `Complex.norm_fderiv_le_planarWirtingerDeriv`,
  `Complex.norm_planarWirtingerDeriv_le_norm_fderiv`,
  `Complex.norm_planarWirtingerDerivBar_le_norm_fderiv`:
  conjugation symmetry and operator-norm estimates for planar Wirtinger derivatives.
* `Complex.harmonicOnNhd_star_iff`, `Complex.harmonicOnNhd_star`,
  `Complex.differentiableOn_harmonicOnNhd`, `Complex.differentiableOn_re_harmonicOnNhd`,
  `Complex.differentiableOn_im_harmonicOnNhd`, `Complex.harmonicOnNhd_comp_holomorphic`:
  preservation of `InnerProductSpace.HarmonicOnNhd` under complex conjugation, holomorphic
  real/imaginary parts, and precomposition with holomorphic maps into planar domains.
* `Complex.norm_rpow_le_ball_average_of_harmonicOnNhd`,
  `Complex.norm_rpow_le_ball_diskAreaMeasure_of_harmonicOnNhd`,
  `Complex.exists_harmonic_submean_const`,
  `Complex.exists_harmonic_submean_diskAreaMeasure_const`,
  `Complex.exists_fderiv_submean_const`,
  `Complex.exists_fderiv_submean_diskAreaMeasure_const`,
  `Complex.exists_planarWirtingerDeriv_submean_const`,
  `Complex.exists_planarWirtingerDeriv_submean_diskAreaMeasure_const`,
  `Complex.exists_planarWirtingerDerivBar_submean_const`,
  `Complex.exists_planarWirtingerDerivBar_submean_diskAreaMeasure_const`:
  sharp $p \ge 1$ ball submean bounds, Kuran's $0 < p < \infty$ submean theorem, and interior
  Fréchet and Wirtinger derivative $L^p$ submean bounds.
* `Complex.volume_zeroSet_eq_zero_of_harmonicOnNhd`,
  `Complex.exists_harmonic_superlevel_diskAreaMeasure_gt`:
  zero Lebesgue measure of the zero locus of a non-zero harmonic function on a connected open
  planar domain, and Luecking's uniform disk superlevel-set measure lower bound.
* `Complex.norm_rpow_eq_ball_average_const`,
  `Complex.not_harmonicOnNhd_one_sub_norm_sq`,
  `Complex.exists_contDiff_gt_ball_diskAreaMeasure`,
  `Complex.exists_harmonicOnNhd_superlevel_diskAreaMeasure_le`:
  positive constant-function equality check and sharpness witnesses showing the necessity of
  harmonicity and of the origin $L^2$ nondegeneracy hypothesis.

## References

* Zipeng Wang, Xianfeng Zhao, *Toeplitz operators on the weighted harmonic Bergman spaces*,
  arXiv:1603.06085 (2016) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ComplexConjugate Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal Real

namespace Complex

/-! ### 1. Planar Wirtinger Conjugation and Holomorphic Pullback of Harmonicity -/

section WirtingerAndHarmonicComposition

private lemma fderiv_star_apply (f : ℂ → ℂ) (z v : ℂ) :
    fderiv ℝ (fun w ↦ star (f w)) z v = star (fderiv ℝ f z v) := by
  change fderiv ℝ (⇑conjCLE ∘ f) z v = conjCLE (fderiv ℝ f z v)
  rw [conjCLE.comp_fderiv]
  rfl

/-- Conjugation identity expressing $\bar\partial f(z)$ as $\overline{\partial(\overline{f})(z)}$,
valid unconditionally at both differentiable and non-differentiable points. -/
theorem planarWirtingerDerivBar_eq_star_planarWirtingerDeriv_star (f : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDerivBar f z = star (planarWirtingerDeriv (fun w ↦ star (f w)) z) := by
  rw [planarWirtingerDerivBar_eq_fderiv, planarWirtingerDeriv_eq_fderiv,
    fderiv_star_apply, fderiv_star_apply]
  simp only [Complex.star_def, map_mul, map_inv₀, map_ofNat, map_sub, conj_conj, conj_I,
    neg_mul, sub_neg_eq_add]

/-- Holomorphic Wirtinger derivative of the pointwise complex conjugate `w ↦ star (f w)`. -/
theorem planarWirtingerDeriv_star (f : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDeriv (fun w ↦ star (f w)) z = star (planarWirtingerDerivBar f z) := by
  rw [planarWirtingerDerivBar_eq_star_planarWirtingerDeriv_star, star_star]

/-- Antiholomorphic Wirtinger derivative of the pointwise complex conjugate `w ↦ star (f w)`. -/
theorem planarWirtingerDerivBar_star (f : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDerivBar (fun w ↦ star (f w)) z = star (planarWirtingerDeriv f z) := by
  have h := planarWirtingerDerivBar_eq_star_planarWirtingerDeriv_star (fun w ↦ star (f w)) z
  simpa [star_star] using h

/-- Pointwise directional Fréchet bound in terms of the two planar Wirtinger derivatives, valid
without differentiability assumptions since all three derivatives vanish off differentiable
points. -/
theorem norm_fderiv_apply_le_planarWirtingerDeriv (f : ℂ → ℂ) (z w : ℂ) :
    ‖fderiv ℝ f z w‖ ≤ (‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖) * ‖w‖ := by
  rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar]
  calc
    ‖planarWirtingerDeriv f z * w + planarWirtingerDerivBar f z * conj w‖
      ≤ ‖planarWirtingerDeriv f z * w‖ + ‖planarWirtingerDerivBar f z * conj w‖ := norm_add_le _ _
    _ = (‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖) * ‖w‖ := by
      rw [norm_mul, norm_mul, norm_conj, add_mul]

/-- Operator-norm bound `‖Df(z)‖ ≤ |∂f(z)| + |∂̄f(z)|` for any map `f : ℂ → ℂ`. -/
theorem norm_fderiv_le_planarWirtingerDeriv (f : ℂ → ℂ) (z : ℂ) :
    ‖fderiv ℝ f z‖ ≤ ‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖ :=
  (fderiv ℝ f z).opNorm_le_bound (by positivity) (norm_fderiv_apply_le_planarWirtingerDeriv f z)

/-- The holomorphic planar Wirtinger derivative has modulus at most `‖fderiv ℝ f z‖`. -/
theorem norm_planarWirtingerDeriv_le_norm_fderiv (f : ℂ → ℂ) (z : ℂ) :
    ‖planarWirtingerDeriv f z‖ ≤ ‖fderiv ℝ f z‖ := by
  simpa [planarWirtingerDeriv_apply] using TauCeti.norm_wirtingerDeriv_apply_le f z (1 : ℂ)

/-- The antiholomorphic planar Wirtinger derivative has modulus at most `‖fderiv ℝ f z‖`. -/
theorem norm_planarWirtingerDerivBar_le_norm_fderiv (f : ℂ → ℂ) (z : ℂ) :
    ‖planarWirtingerDerivBar f z‖ ≤ ‖fderiv ℝ f z‖ := by
  simpa [planarWirtingerDerivBar_apply] using TauCeti.norm_conjWirtingerDeriv_apply_le f z (1 : ℂ)

/-- Pointwise complex conjugation preserves `HarmonicOnNhd` as an equivalence. -/
theorem harmonicOnNhd_star_iff {f : ℂ → ℂ} {s : Set ℂ} :
    HarmonicOnNhd (fun z ↦ star (f z)) s ↔ HarmonicOnNhd f s :=
  harmonicOnNhd_comp_CLE_iff conjCLE

/-- Pointwise complex conjugation preserves `HarmonicOnNhd`. -/
theorem harmonicOnNhd_star {f : ℂ → ℂ} {s : Set ℂ} (hf : HarmonicOnNhd f s) :
    HarmonicOnNhd (fun z ↦ star (f z)) s :=
  harmonicOnNhd_star_iff.mpr hf

/-- Any `ℂ`-differentiable map on an open planar domain `U` into a complete complex normed space
is `HarmonicOnNhd` on `U`. -/
theorem differentiableOn_harmonicOnNhd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {F : ℂ → E} {U : Set ℂ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) :
    HarmonicOnNhd F U :=
  fun _ hz ↦ (hF.analyticAt (hU.mem_nhds hz)).harmonicAt

/-- The real part of a holomorphic function on an open planar set `U` is `HarmonicOnNhd` on `U`. -/
theorem differentiableOn_re_harmonicOnNhd {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) : HarmonicOnNhd (fun z ↦ (F z).re) U :=
  fun _ hz ↦ (hF.analyticAt (hU.mem_nhds hz)).harmonicAt_re

/-- The imaginary part of a holomorphic function on an open planar set `U` is `HarmonicOnNhd`
on `U`. -/
theorem differentiableOn_im_harmonicOnNhd {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) : HarmonicOnNhd (fun z ↦ (F z).im) U :=
  fun _ hz ↦ (hF.analyticAt (hU.mem_nhds hz)).harmonicAt_im

private lemma harmonicAt_real_comp_differentiableOn {u : ℂ → ℝ} {φ : ℂ → ℂ} {U : Set ℂ} {z₀ : ℂ}
    (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hφ : DifferentiableOn ℂ φ U) (hu : HarmonicAt u (φ z₀)) :
    HarmonicAt (u ∘ φ) z₀ := by
  obtain ⟨R, hR, huR⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt u) (φ z₀) hu
  obtain ⟨F, hFa, hFre⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq huR
  have hφa : AnalyticAt ℂ φ z₀ := hφ.analyticAt (hU.mem_nhds hz₀)
  have hev : (fun z ↦ (F (φ z)).re) =ᶠ[𝓝 z₀] (u ∘ φ) :=
    eventually_of_mem (hφa.continuousAt.preimage_mem_nhds (ball_mem_nhds (φ z₀) hR))
      fun _ hw ↦ hFre hw
  exact (harmonicAt_congr_nhds hev).mp (((hFa (φ z₀) (mem_ball_self hR)).comp hφa).harmonicAt_re)

/-- Precomposition of a harmonic map into any finite-dimensional real normed space with a
holomorphic map `φ : ℂ → ℂ` on an open set `U` preserves `HarmonicOnNhd`. -/
theorem harmonicOnNhd_comp_holomorphic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : ℂ → E} {φ : ℂ → ℂ} {U V : Set ℂ} (hU : IsOpen U)
    (hf : HarmonicOnNhd f V) (hφ : DifferentiableOn ℂ φ U) (hmaps : MapsTo φ U V) :
    HarmonicOnNhd (f ∘ φ) U := by
  let b := Module.finBasis ℝ E
  intro z₀ hz₀
  have hsum : ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))),
      HarmonicAt (fun z ↦ (b.coord i (f (φ z))) • b i) z₀ := by
    intro i _
    let li : E →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
    let ri : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (b i)
    have hli : HarmonicAt (li ∘ f) (φ z₀) := (hf (φ z₀) (hmaps hz₀)).comp_CLM li
    have hcomp : HarmonicAt ((li ∘ f) ∘ φ) z₀ :=
      harmonicAt_real_comp_differentiableOn hU hz₀ hφ hli
    exact hcomp.comp_CLM ri
  refine (harmonicAt_congr_nhds ?_).mp (HarmonicAt.sum hsum)
  exact Filter.Eventually.of_forall fun z ↦ b.sum_repr (f (φ z))

end WirtingerAndHarmonicComposition

/-! ### 2. Kuran's Subharmonic Mean-Value Inequality and Wirtinger Derivative Submean Bounds -/

section KuranSubmeanAndGradientBounds

private lemma volume_real_ball_complex {a : ℂ} {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball a r) = Real.pi * r ^ 2 := by
  rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]

private lemma diskAreaMeasure_real_ball_of_subset {a : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hsub : ball a r ⊆ ball (0 : ℂ) 1) :
    diskAreaMeasure.real (ball a r) = r ^ 2 := by
  rw [Measure.real, diskAreaMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply isOpen_ball.measurableSet, inter_eq_left.mpr hsub,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le),
    ← Measure.real, volume_real_ball_complex hr, inv_mul_cancel_left₀ Real.pi_pos.ne']

private lemma integrableOn_ball_diskAreaMeasure_iff {E : Type*} [NormedAddCommGroup E]
    {g : ℂ → E} {a : ℂ} {r : ℝ} (hsub : ball a r ⊆ ball (0 : ℂ) 1) :
    IntegrableOn g (ball a r) diskAreaMeasure ↔ IntegrableOn g (ball a r) volume := by
  have h0 : ENNReal.ofReal Real.pi⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne'
  rw [IntegrableOn, diskAreaMeasure_def, Measure.restrict_smul,
    Measure.restrict_restrict isOpen_ball.measurableSet, inter_eq_left.mpr hsub,
    integrable_smul_measure h0 ENNReal.ofReal_ne_top, ← IntegrableOn]

private lemma inv_diskAreaMeasure_real_mul_setIntegral_ball_eq {g : ℂ → ℝ} {a : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : ball a r ⊆ ball (0 : ℂ) 1) :
    (diskAreaMeasure.real (ball a r))⁻¹ * (∫ z in ball a r, g z ∂diskAreaMeasure) =
      (volume.real (ball a r))⁻¹ * ∫ z in ball a r, g z := by
  rw [diskAreaMeasure_real_ball_of_subset hr.le hsub,
    setIntegral_diskAreaMeasure_eq isOpen_ball.measurableSet, inter_eq_left.mpr hsub,
    volume_real_ball_complex hr.le, smul_eq_mul, mul_inv_rev]
  ring

private lemma norm_rpow_le_ball_zero_average_of_harmonicOnNhd {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : ℂ → E} {r p : ℝ}
    (hp : 1 ≤ p) (hr : 0 < r) (hf : HarmonicOnNhd f (ball (0 : ℂ) r))
    (hint : IntegrableOn (fun z ↦ ‖f z‖ ^ p) (ball (0 : ℂ) r) volume) :
    ‖f 0‖ ^ p ≤ (volume.real (ball (0 : ℂ) r))⁻¹ * ∫ z in ball (0 : ℂ) r, ‖f z‖ ^ p := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have h_le : ∀ R ∈ Ioo (0 : ℝ) r,
      ‖f 0‖ ^ p ≤ (Real.pi * R ^ 2)⁻¹ * ∫ z in ball (0 : ℂ) r, ‖f z‖ ^ p := by
    intro R ⟨hR0, hRr⟩
    have hsub : closedBall (0 : ℂ) R ⊆ ball (0 : ℂ) r := closedBall_subset_ball hRr
    let μR : Measure ℂ := (volume (ball (0 : ℂ) R))⁻¹ • volume.restrict (ball (0 : ℂ) R)
    have hμR_prob : IsProbabilityMeasure μR := ⟨by
      change ((volume (ball (0 : ℂ) R))⁻¹ • volume.restrict (ball (0 : ℂ) R)) univ = 1
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
      exact ENNReal.inv_mul_cancel (measure_ball_pos (volume : Measure ℂ) (0 : ℂ) hR0).ne'
        measure_ball_lt_top.ne⟩
    have hinv_ne : (volume (ball (0 : ℂ) R))⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (measure_ball_pos (volume : Measure ℂ) (0 : ℂ) hR0).ne'
    have hf_cont := hf.continuousOn.mono hsub
    have hf_ball_int : IntegrableOn f (ball (0 : ℂ) R) volume :=
      (hf_cont.integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    have hf_int : Integrable (fun w ↦ ‖f w‖) μR :=
      ((hf_cont.norm.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
        ball_subset_closedBall).smul_measure hinv_ne
    have hfp_int : Integrable (fun w ↦ ‖f w‖ ^ p) μR :=
      (((hf_cont.norm.rpow_const fun _ _ ↦ Or.inr hp_pos.le).integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall).smul_measure hinv_ne
    have hball_mvp : ∫ w in ball (0 : ℂ) R, f w = (Real.pi * R ^ 2) • f 0 := by
      rw [setIntegral_ball_eq_integral_circleAverage hf_ball_int]
      have havg : ∀ ρ ∈ Ioo (0 : ℝ) R,
          (2 * Real.pi * ρ) • Real.circleAverage f 0 ρ = (2 * Real.pi * ρ) • f 0 :=
        fun ρ hρ ↦ by
          have hρ_harm : HarmonicOnNhd f (closedBall (0 : ℂ) |ρ|) := by
            rw [abs_of_pos hρ.1]
            exact hf.mono (closedBall_subset_ball (hρ.2.trans hRr))
          rw [hρ_harm.circleAverage_eq]
      rw [setIntegral_congr_fun measurableSet_Ioo havg,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hR0.le, intervalIntegral.integral_smul_const,
        intervalIntegral.integral_const_mul, integral_id]
      congr 1
      ring
    have hmvp : f 0 = ∫ w, f w ∂μR := by
      rw [integral_smul_measure, ENNReal.toReal_inv, ← Measure.real,
        volume_real_ball_complex hR0.le, hball_mvp, smul_smul,
        inv_mul_cancel₀ (mul_pos Real.pi_pos (sq_pos_of_pos hR0)).ne', one_smul]
    have hjensen : (∫ w, ‖f w‖ ∂μR) ^ p ≤ ∫ w, ‖f w‖ ^ p ∂μR :=
      (convexOn_rpow hp).map_integral_le
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp_pos.le) isClosed_Ici
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hf_int hfp_int
    calc
      ‖f 0‖ ^ p ≤ (∫ w, ‖f w‖ ∂μR) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) (hmvp ▸ norm_integral_le_integral_norm _) hp_pos.le
      _ ≤ ∫ w, ‖f w‖ ^ p ∂μR := hjensen
      _ = (Real.pi * R ^ 2)⁻¹ * ∫ w in ball (0 : ℂ) R, ‖f w‖ ^ p := by
        rw [integral_smul_measure, ENNReal.toReal_inv, ← Measure.real,
          volume_real_ball_complex hR0.le, smul_eq_mul]
      _ ≤ (Real.pi * R ^ 2)⁻¹ * ∫ w in ball (0 : ℂ) r, ‖f w‖ ^ p := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact setIntegral_mono_set hint
          (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (Filter.Eventually.of_forall (ball_subset_ball hRr.le))
  have htend : Tendsto (fun R : ℝ ↦ (Real.pi * R ^ 2)⁻¹ * ∫ z in ball (0 : ℂ) r, ‖f z‖ ^ p)
      (𝓝[<] r) (𝓝 ((Real.pi * r ^ 2)⁻¹ * ∫ z in ball (0 : ℂ) r, ‖f z‖ ^ p)) := by
    have hcont : ContinuousAt (fun R : ℝ ↦ (Real.pi * R ^ 2)⁻¹) r :=
      (continuousAt_const.mul (continuousAt_id.pow 2)).inv₀
        (mul_pos Real.pi_pos (sq_pos_of_pos hr)).ne'
    exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).mul_const _
  rw [volume_real_ball_complex hr.le]
  exact ge_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsLT hr) h_le)

/-- **Sharp $L^p$ ($p \ge 1$) subharmonic mean-value inequality on Euclidean discs**: for any
harmonic map `f : ℂ → E` into a complete real normed space on `Metric.ball a r` (`r > 0`) with
`‖f ·‖ ^ p` Lebesgue integrable on `Metric.ball a r`, `‖f a‖ ^ p` is at most the solid-ball
average of `‖f ·‖ ^ p` with constant `1`. -/
theorem norm_rpow_le_ball_average_of_harmonicOnNhd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℂ → E} {a : ℂ} {r p : ℝ} (hp : 1 ≤ p) (hr : 0 < r)
    (hf : HarmonicOnNhd f (ball a r))
    (hint : IntegrableOn (fun z ↦ ‖f z‖ ^ p) (ball a r) volume) :
    ‖f a‖ ^ p ≤ (volume.real (ball a r))⁻¹ * ∫ z in ball a r, ‖f z‖ ^ p := by
  let g : ℂ → E := fun w ↦ f (w + a)
  have hg_harm : HarmonicOnNhd g (ball (0 : ℂ) r) :=
    (TauCeti.harmonicOnNhd_comp_add_right_ball_zero_iff a r).mpr hf
  have hmp : MeasurePreserving (fun w : ℂ ↦ w + a) volume volume :=
    measurePreserving_add_right volume a
  have himg : (fun w : ℂ ↦ w + a) '' ball (0 : ℂ) r = ball a r := by
    ext z
    simp [mem_ball, dist_eq_norm]
  have hemb : MeasurableEmbedding (fun w : ℂ ↦ w + a) :=
    (Homeomorph.addRight a).measurableEmbedding
  have hg_int : IntegrableOn (fun w ↦ ‖g w‖ ^ p) (ball (0 : ℂ) r) volume := by
    have hcomp := (hmp.integrable_comp_emb hemb).mpr
      (hint.integrable_indicator isOpen_ball.measurableSet)
    refine hcomp.integrableOn.congr_fun (fun w hw ↦ ?_) isOpen_ball.measurableSet
    have hwa : w + a ∈ ball a r := himg ▸ mem_image_of_mem _ hw
    simp [Function.comp_apply, indicator_of_mem hwa, g]
  have hzero := norm_rpow_le_ball_zero_average_of_harmonicOnNhd hp hr hg_harm hg_int
  have hint_eq : (∫ w in ball (0 : ℂ) r, ‖g w‖ ^ p) = ∫ z in ball a r, ‖f z‖ ^ p := by
    rw [← himg, hmp.setIntegral_image_emb hemb]
  simpa [g, zero_add, volume_real_ball_complex hr.le, hint_eq] using hzero

/-- Specialization of `Complex.norm_rpow_le_ball_average_of_harmonicOnNhd` to sub-discs of the
open unit disc equipped with `Complex.diskAreaMeasure`. -/
theorem norm_rpow_le_ball_diskAreaMeasure_of_harmonicOnNhd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℂ → E} {a : ℂ} {r p : ℝ} (hp : 1 ≤ p) (hr : 0 < r)
    (hsub : ball a r ⊆ ball (0 : ℂ) 1) (hf : HarmonicOnNhd f (ball a r))
    (hint : IntegrableOn (fun z ↦ ‖f z‖ ^ p) (ball a r) diskAreaMeasure) :
    ‖f a‖ ^ p ≤
      (diskAreaMeasure.real (ball a r))⁻¹ * ∫ z in ball a r, ‖f z‖ ^ p ∂diskAreaMeasure := by
  rw [inv_diskAreaMeasure_real_mul_setIntegral_ball_eq hr hsub]
  exact norm_rpow_le_ball_average_of_harmonicOnNhd hp hr hf
    ((integrableOn_ball_diskAreaMeasure_iff hsub).mp hint)

private lemma kuran_sub_one_closedBall_step {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℂ → E} {a : ℂ} {R p ρ ρ' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hρ0 : 0 ≤ ρ) (hρlt : ρ < ρ') (hρ'R : ρ' ≤ R)
    (hf : HarmonicOnNhd f (ball a R)) (hf_cont : ContinuousOn f (closedBall a R)) :
    sSup ((fun z ↦ ‖f z‖) '' closedBall a ρ) ≤
      (4 / (Real.pi * (ρ' - ρ) ^ 2)) * (∫ w in ball a R, ‖f w‖ ^ p) *
        (sSup ((fun z ↦ ‖f z‖) '' closedBall a ρ')) ^ (1 - p) := by
  set N' : ℝ := sSup ((fun z ↦ ‖f z‖) '' closedBall a ρ')
  set J : ℝ := ∫ w in ball a R, ‖f w‖ ^ p
  have hρ'0 : 0 ≤ ρ' := hρ0.trans hρlt.le
  have hbdd' : BddAbove ((fun z ↦ ‖f z‖) '' closedBall a ρ') :=
    ((isCompact_closedBall a ρ').image_of_continuousOn
      (hf_cont.norm.mono (closedBall_subset_closedBall hρ'R))).bddAbove
  have hN'_nonneg : 0 ≤ N' :=
    (norm_nonneg (f a)).trans (le_csSup hbdd' ⟨a, mem_closedBall_self hρ'0, rfl⟩)
  have hJ_nonneg : 0 ≤ J :=
    setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hR_int : IntegrableOn (fun w ↦ ‖f w‖ ^ p) (ball a R) volume :=
    (((hf_cont.norm.rpow_const fun _ _ ↦ Or.inr hp0.le).integrableOn_compact
      (isCompact_closedBall a R)).mono_set ball_subset_closedBall)
  refine csSup_le ⟨‖f a‖, a, mem_closedBall_self hρ0, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  let δ : ℝ := (ρ' - ρ) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hball_ρ' : ball z δ ⊆ ball a ρ' := by
    intro w hw
    rw [mem_ball] at hw ⊢
    have hza : dist z a ≤ ρ := mem_closedBall.mp hz
    calc
      dist w a ≤ dist w z + dist z a := dist_triangle w z a
      _ < δ + ρ := add_lt_add_of_lt_of_le hw hza
      _ < ρ' := by dsimp [δ]; linarith
  have hball_R : ball z δ ⊆ ball a R := hball_ρ'.trans (ball_subset_ball hρ'R)
  have hf_δ : HarmonicOnNhd f (ball z δ) := hf.mono hball_R
  have hint_δ : IntegrableOn (fun w ↦ ‖f w‖ ^ (1 : ℝ)) (ball z δ) volume := by
    have hsub_cl : ball z δ ⊆ closedBall a R := hball_R.trans ball_subset_closedBall
    simpa using (hf_cont.norm.integrableOn_compact (isCompact_closedBall a R)).mono_set hsub_cl
  have h1 := norm_rpow_le_ball_average_of_harmonicOnNhd le_rfl hδ hf_δ hint_δ
  rw [Real.rpow_one, volume_real_ball_complex hδ.le] at h1
  have h1' : ‖f z‖ ≤ (4 / (Real.pi * (ρ' - ρ) ^ 2)) * ∫ w in ball z δ, ‖f w‖ := by
    have hvol : (Real.pi * δ ^ 2)⁻¹ = 4 / (Real.pi * (ρ' - ρ) ^ 2) := by
      dsimp [δ]; field_simp; ring
    simpa [Real.rpow_one, hvol] using h1
  have hint_norm_δ : IntegrableOn (fun w ↦ ‖f w‖) (ball z δ) volume :=
    (hf_cont.norm.integrableOn_compact (isCompact_closedBall a R)).mono_set
      (hball_R.trans ball_subset_closedBall)
  have hint_p_δ : IntegrableOn (fun w ↦ ‖f w‖ ^ p) (ball z δ) volume := hR_int.mono_set hball_R
  have hpt : ∀ w ∈ ball z δ, ‖f w‖ ≤ N' ^ (1 - p) * ‖f w‖ ^ p := by
    intro w hw
    have hw_cl : w ∈ closedBall a ρ' := ball_subset_closedBall (hball_ρ' hw)
    have hfw_le : ‖f w‖ ≤ N' := le_csSup hbdd' ⟨w, hw_cl, rfl⟩
    have h1p_ne : (1 - p) + p ≠ 0 := by simp
    have hsplit : ‖f w‖ = ‖f w‖ ^ (1 - p) * ‖f w‖ ^ p := by
      rw [← Real.rpow_add' (norm_nonneg _) h1p_ne, sub_add_cancel, Real.rpow_one]
    calc
      ‖f w‖ = ‖f w‖ ^ (1 - p) * ‖f w‖ ^ p := hsplit
      _ ≤ N' ^ (1 - p) * ‖f w‖ ^ p :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg (f w)) hfw_le (sub_nonneg.mpr hp1.le))
          (Real.rpow_nonneg (norm_nonneg (f w)) p)
  have hint_le : (∫ w in ball z δ, ‖f w‖) ≤ N' ^ (1 - p) * J := by
    calc
      (∫ w in ball z δ, ‖f w‖)
        ≤ ∫ w in ball z δ, N' ^ (1 - p) * ‖f w‖ ^ p :=
          setIntegral_mono_on hint_norm_δ (hint_p_δ.const_mul _) isOpen_ball.measurableSet hpt
      _ = N' ^ (1 - p) * ∫ w in ball z δ, ‖f w‖ ^ p := integral_const_mul _ _
      _ ≤ N' ^ (1 - p) * J :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hR_int
              (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              (Filter.Eventually.of_forall hball_R))
            (Real.rpow_nonneg hN'_nonneg _)
  have hcoef : 0 ≤ 4 / (Real.pi * (ρ' - ρ) ^ 2) := by
    have hsub_pos : 0 < ρ' - ρ := sub_pos.mpr hρlt
    positivity
  calc
    ‖f z‖ ≤ (4 / (Real.pi * (ρ' - ρ) ^ 2)) * ∫ w in ball z δ, ‖f w‖ := h1'
    _ ≤ (4 / (Real.pi * (ρ' - ρ) ^ 2)) * (N' ^ (1 - p) * J) :=
        mul_le_mul_of_nonneg_left hint_le hcoef
    _ = (4 / (Real.pi * (ρ' - ρ) ^ 2)) * J * N' ^ (1 - p) := by ring

private lemma kuran_sub_one_const {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : ℂ → E) (a : ℂ) (r : ℝ), 0 < r → HarmonicOnNhd f (ball a r) →
      IntegrableOn (fun z ↦ ‖f z‖ ^ p) (ball a r) volume →
      ‖f a‖ ^ p ≤ C * (volume.real (ball a r))⁻¹ * ∫ z in ball a r, ‖f z‖ ^ p := by
  let B : ℝ := (16 / 9 : ℝ) ^ (1 / p)
  have hB_pos : 0 < B := by positivity
  have hB_gt_one : 1 < B := Real.one_lt_rpow (by norm_num) (one_div_pos.mpr hp0)
  let q : ℝ := (2 * B)⁻¹
  have hq_pos : 0 < q := by positivity
  have hq_lt_one : q < 1 := by
    rw [inv_lt_one_iff₀]
    exact Or.inr (by linarith)
  let η : ℝ := q / (1 - p)
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hη_pos : 0 < η := div_pos hq_pos h1p_pos
  let c₀ : ℝ := p * η ^ (-(1 - p) / p) * (64 : ℝ) ^ (1 / p)
  have hc₀_pos : 0 < c₀ := by positivity
  refine ⟨(2 * c₀) ^ p, by positivity, ?_⟩
  intro E _ _ _ f a r hr hf hint
  have h_closed : ∀ R ∈ Ioo (0 : ℝ) r,
      ‖f a‖ ^ p ≤ (2 * c₀) ^ p * (Real.pi * R ^ 2)⁻¹ * ∫ z in ball a r, ‖f z‖ ^ p := by
    intro R ⟨hR0, hRr⟩
    have hf_cont : ContinuousOn f (closedBall a R) :=
      hf.continuousOn.mono (closedBall_subset_ball hRr)
    have hf_R : HarmonicOnNhd f (ball a R) := hf.mono (ball_subset_ball hRr.le)
    let J : ℝ := ∫ w in ball a R, ‖f w‖ ^ p
    have hJ_nonneg : 0 ≤ J :=
      setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    let ρ : ℕ → ℝ := fun k ↦ R * (1 - (3 / 4 : ℝ) ^ k)
    let N : ℕ → ℝ := fun k ↦ sSup ((fun z ↦ ‖f z‖) '' closedBall a (ρ k))
    have hρ_nonneg : ∀ k, 0 ≤ ρ k := fun k ↦ by
      refine mul_nonneg hR0.le (sub_nonneg.mpr ?_)
      exact pow_le_one₀ (by norm_num) (by norm_num)
    have hρ_le_R : ∀ k, ρ k ≤ R := fun k ↦ by
      dsimp [ρ]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) k, hR0]
    have hρ_diff : ∀ k, ρ (k + 1) - ρ k = (R / 4) * (3 / 4 : ℝ) ^ k := fun k ↦ by
      dsimp [ρ]; ring
    have hρ_lt : ∀ k, ρ k < ρ (k + 1) := fun k ↦ by
      have hpos : 0 < ρ (k + 1) - ρ k := by rw [hρ_diff]; positivity
      linarith
    have hbdd_R : BddAbove ((fun z ↦ ‖f z‖) '' closedBall a R) :=
      ((isCompact_closedBall a R).image_of_continuousOn hf_cont.norm).bddAbove
    set M_R : ℝ := sSup ((fun z ↦ ‖f z‖) '' closedBall a R)
    have hM_R_nonneg : 0 ≤ M_R :=
      (norm_nonneg (f a)).trans (le_csSup hbdd_R ⟨a, mem_closedBall_self hR0.le, rfl⟩)
    have hN_nonneg : ∀ k, 0 ≤ N k := fun k ↦ by
      have hbdd_k : BddAbove ((fun z ↦ ‖f z‖) '' closedBall a (ρ k)) :=
        hbdd_R.mono (image_mono (closedBall_subset_closedBall (hρ_le_R k)))
      exact (norm_nonneg (f a)).trans (le_csSup hbdd_k ⟨a, mem_closedBall_self (hρ_nonneg k), rfl⟩)
    have hN_le_MR : ∀ k, N k ≤ M_R := fun k ↦
      csSup_le_csSup hbdd_R ⟨‖f a‖, a, mem_closedBall_self (hρ_nonneg k), rfl⟩
        (image_mono (closedBall_subset_closedBall (hρ_le_R k)))
    let D : ℝ := (J / (Real.pi * R ^ 2)) ^ (1 / p)
    have hD_nonneg : 0 ≤ D := Real.rpow_nonneg (by positivity) _
    have hstep : ∀ k, N k ≤ c₀ * D * B ^ k + q * N (k + 1) := by
      intro k
      have hk_raw := kuran_sub_one_closedBall_step hp0 hp1 (hρ_nonneg k) (hρ_lt k)
        (hρ_le_R (k + 1)) hf_R hf_cont
      change N k ≤ (4 / (Real.pi * (ρ (k + 1) - ρ k) ^ 2)) * J * N (k + 1) ^ (1 - p) at hk_raw
      set A : ℝ := (4 / (Real.pi * (ρ (k + 1) - ρ k) ^ 2)) * J
      have hA_eq : A = 64 * (J / (Real.pi * R ^ 2)) * (16 / 9 : ℝ) ^ k := by
        dsimp [A]
        rw [hρ_diff, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
        have h916 : ((3 / 4 : ℝ) ^ 2) ^ k = ((16 / 9 : ℝ) ^ k)⁻¹ := by
          rw [show (3 / 4 : ℝ) ^ 2 = (16 / 9 : ℝ)⁻¹ by norm_num, inv_pow]
        rw [h916]
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hRne : R ≠ 0 := hR0.ne'
        have h169 : (16 / 9 : ℝ) ^ k ≠ 0 := by positivity
        field_simp
        ring
      have hA_nonneg : 0 ≤ A := by rw [hA_eq]; positivity
      let x : ℝ := A ^ (1 / p) * η ^ (-(1 - p) / p)
      let y : ℝ := η * N (k + 1)
      have hx_nonneg : 0 ≤ x := by positivity
      have hy_nonneg : 0 ≤ y := mul_nonneg hη_pos.le (hN_nonneg (k + 1))
      have hyoung := Real.geom_mean_le_arith_mean2_weighted hp0.le h1p_pos.le
        hx_nonneg hy_nonneg (add_sub_cancel p 1)
      have hxp_yp : x ^ p * y ^ (1 - p) = A * N (k + 1) ^ (1 - p) := by
        dsimp [x, y]
        rw [Real.mul_rpow (Real.rpow_nonneg hA_nonneg _) (Real.rpow_nonneg hη_pos.le _),
          ← Real.rpow_mul hA_nonneg, one_div_mul_cancel hp0.ne', Real.rpow_one,
          ← Real.rpow_mul hη_pos.le, div_mul_cancel₀ _ hp0.ne',
          Real.mul_rpow hη_pos.le (hN_nonneg (k + 1)), mul_assoc,
          ← mul_assoc (η ^ (-(1 - p))), ← Real.rpow_add hη_pos, neg_add_cancel,
          Real.rpow_zero, one_mul]
      have hAp : A ^ (1 / p) = (64 : ℝ) ^ (1 / p) * D * B ^ k := by
        rw [hA_eq, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by norm_num) (by positivity)]
        congr 1
        dsimp [B]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          mul_comm (k : ℝ) (1 / p), Real.rpow_mul (by norm_num), Real.rpow_natCast]
      have h1p_η : (1 - p) * η = q := mul_div_cancel₀ q h1p_pos.ne'
      calc
        N k ≤ A * N (k + 1) ^ (1 - p) := hk_raw
        _ = x ^ p * y ^ (1 - p) := hxp_yp.symm
        _ ≤ p * x + (1 - p) * y := hyoung
        _ = c₀ * D * B ^ k + q * N (k + 1) := by
            dsimp [x, y, c₀]
            rw [hAp, ← mul_assoc (1 - p), h1p_η]
            ring
    have htele : ∀ m : ℕ, N 0 - q ^ m * N m ≤ 2 * c₀ * D := by
      intro m
      have hsum_eq : N 0 - q ^ m * N m =
          ∑ k ∈ Finset.range m, (q ^ k * N k - q ^ (k + 1) * N (k + 1)) := by
        have h := Finset.sum_range_sub' (fun k ↦ q ^ k * N k) m
        simpa using h.symm
      rw [hsum_eq]
      have hterm : ∀ k ∈ Finset.range m,
          q ^ k * N k - q ^ (k + 1) * N (k + 1) ≤ c₀ * D * (1 / 2 : ℝ) ^ k := by
        intro k _
        have hmul := mul_le_mul_of_nonneg_left (hstep k) (pow_nonneg hq_pos.le k)
        have hqB : q * B = 1 / 2 := by
          dsimp [q]
          field_simp [hB_pos.ne']
        calc
          q ^ k * N k - q ^ (k + 1) * N (k + 1)
            ≤ q ^ k * (c₀ * D * B ^ k + q * N (k + 1)) - q ^ (k + 1) * N (k + 1) :=
              sub_le_sub_right hmul _
          _ = c₀ * D * (q * B) ^ k := by rw [pow_succ, mul_pow]; ring
          _ = c₀ * D * (1 / 2 : ℝ) ^ k := by rw [hqB]
      calc
        ∑ k ∈ Finset.range m, (q ^ k * N k - q ^ (k + 1) * N (k + 1))
          ≤ ∑ k ∈ Finset.range m, c₀ * D * (1 / 2 : ℝ) ^ k := Finset.sum_le_sum hterm
        _ = c₀ * D * ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k := by rw [← Finset.mul_sum]
        _ ≤ c₀ * D * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hgeom := sum_geometric_two_le m
            simpa [one_div] using hgeom
        _ = 2 * c₀ * D := by ring
    have hN0_le : N 0 ≤ 2 * c₀ * D := by
      have h_all : ∀ m : ℕ, N 0 ≤ 2 * c₀ * D + q ^ m * M_R := fun m ↦ by
        have hm := htele m
        have hqm : q ^ m * N m ≤ q ^ m * M_R :=
          mul_le_mul_of_nonneg_left (hN_le_MR m) (pow_nonneg hq_pos.le m)
        linarith
      have htend_q : Tendsto (fun m : ℕ ↦ 2 * c₀ * D + q ^ m * M_R) atTop
          (𝓝 (2 * c₀ * D + 0 * M_R)) :=
        tendsto_const_nhds.add
          ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt_one).mul_const M_R)
      simpa using ge_of_tendsto htend_q (Filter.Eventually.of_forall h_all)
    have hfa_le : ‖f a‖ ≤ 2 * c₀ * D := by
      have h0 : ρ 0 = 0 := by simp [ρ]
      have hfa_N0 : ‖f a‖ ≤ N 0 := by
        dsimp [N]
        rw [h0, closedBall_zero, image_singleton, csSup_singleton]
      exact hfa_N0.trans hN0_le
    calc
      ‖f a‖ ^ p ≤ (2 * c₀ * D) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) hfa_le hp0.le
      _ = (2 * c₀) ^ p * (J / (Real.pi * R ^ 2)) := by
          rw [Real.mul_rpow (by positivity) hD_nonneg]
          congr 1
          dsimp [D]
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
      _ = (2 * c₀) ^ p * (Real.pi * R ^ 2)⁻¹ * J := by ring
      _ ≤ (2 * c₀) ^ p * (Real.pi * R ^ 2)⁻¹ * ∫ z in ball a r, ‖f z‖ ^ p := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact setIntegral_mono_set hint
            (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            (Filter.Eventually.of_forall (ball_subset_ball hRr.le))
  have htend_R :
      Tendsto (fun R : ℝ ↦ (2 * c₀) ^ p * (Real.pi * R ^ 2)⁻¹ * ∫ z in ball a r, ‖f z‖ ^ p)
        (𝓝[<] r)
        (𝓝 ((2 * c₀) ^ p * (Real.pi * r ^ 2)⁻¹ * ∫ z in ball a r, ‖f z‖ ^ p)) := by
    have hcont : ContinuousAt (fun R : ℝ ↦ (Real.pi * R ^ 2)⁻¹) r :=
      (continuousAt_const.mul (continuousAt_id.pow 2)).inv₀
        (mul_pos Real.pi_pos (sq_pos_of_pos hr)).ne'
    exact ((tendsto_const_nhds.mul (hcont.tendsto.mono_left nhdsWithin_le_nhds)).mul_const _)
  rw [volume_real_ball_complex hr.le]
  exact ge_of_tendsto htend_R (Filter.eventually_of_mem (Ioo_mem_nhdsLT hr) h_closed)

/-- **Kuran's $L^p$ ($0 < p < \infty$) subharmonic mean-value theorem on Euclidean discs**:
for every $0 < p < \infty$, there exists a constant $C = C(p) > 0$ depending only on $p$ such
that for every harmonic function `f : ℂ → ℂ` on `Metric.ball a r` (`r > 0`) with `‖f ·‖ ^ p`
Lebesgue integrable on `Metric.ball a r`, `‖f a‖ ^ p` is bounded by `C` times the solid-ball
average of `‖f ·‖ ^ p`. -/
theorem exists_harmonic_submean_const (p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℂ → ℂ) (a : ℂ) (r : ℝ), 0 < r →
      HarmonicOnNhd f (ball a r) →
      IntegrableOn (fun z ↦ ‖f z‖ ^ p) (ball a r) volume →
      ‖f a‖ ^ p ≤ C * (volume.real (ball a r))⁻¹ * ∫ z in ball a r, ‖f z‖ ^ p := by
  by_cases hp1 : 1 ≤ p
  · refine ⟨1, zero_lt_one, fun f a r hr hf hint ↦ ?_⟩
    simpa [one_mul] using norm_rpow_le_ball_average_of_harmonicOnNhd hp1 hr hf hint
  · obtain ⟨C, hC, hbound⟩ := kuran_sub_one_const hp (lt_of_not_ge hp1)
    exact ⟨C, hC, fun f a r hr hf hint ↦ hbound f a r hr hf hint⟩

/-- Specialization of Kuran's $L^p$ ($0 < p < \infty$) submean theorem to sub-discs of the open
unit disc equipped with `Complex.diskAreaMeasure`. -/
theorem exists_harmonic_submean_diskAreaMeasure_const (p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℂ → ℂ) (a : ℂ) (r : ℝ), 0 < r →
      ball a r ⊆ ball (0 : ℂ) 1 →
      HarmonicOnNhd f (ball a r) →
      IntegrableOn (fun z ↦ ‖f z‖ ^ p) (ball a r) diskAreaMeasure →
      ‖f a‖ ^ p ≤
        C * (diskAreaMeasure.real (ball a r))⁻¹ *
          ∫ z in ball a r, ‖f z‖ ^ p ∂diskAreaMeasure := by
  obtain ⟨C, hC, hbound⟩ := exists_harmonic_submean_const p hp
  refine ⟨C, hC, fun f a r hr hsub hf hint ↦ ?_⟩
  rw [mul_assoc, inv_diskAreaMeasure_real_mul_setIntegral_ball_eq hr hsub, ← mul_assoc]
  exact hbound f a r hr hf ((integrableOn_ball_diskAreaMeasure_iff hsub).mp hint)

/-- **Interior Fréchet-derivative $L^p$ ($0 < p < \infty$) submean bound**: for every $0 < p$,
there exists $C = C(p) > 0$ such that for any harmonic `f : ℂ → ℂ` on `Metric.ball a r` (`r > 0`)
with `‖f ·‖ ^ p` integrable on `Metric.ball a r`,
`‖fderiv ℝ f a‖ ^ p ≤ C * r ^ (-p) * (volume.real (ball a r))⁻¹ * ∫_{ball a r} ‖f z‖ ^ p`. -/
theorem exists_fderiv_submean_const (p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℂ → ℂ) (a : ℂ) (r : ℝ), 0 < r →
      HarmonicOnNhd f (ball a r) →
      IntegrableOn (fun z ↦ ‖f z‖ ^ p) (ball a r) volume →
      ‖fderiv ℝ f a‖ ^ p ≤
        C * r ^ (-p) * (volume.real (ball a r))⁻¹ * ∫ z in ball a r, ‖f z‖ ^ p := by
  obtain ⟨Cp, hCp, hKuran⟩ := exists_harmonic_submean_const p hp
  refine ⟨4 * (32 : ℝ) ^ p * Cp, by positivity, ?_⟩
  intro f a r hr hf hint
  set J : ℝ := ∫ z in ball a r, ‖f z‖ ^ p
  have hJ_nonneg : 0 ≤ J :=
    setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  set A : ℝ := 4 * Cp * (volume.real (ball a r))⁻¹ * J
  have hvol_pos : 0 < volume.real (ball a r) := by
    rw [volume_real_ball_complex hr.le]; positivity
  have hA_nonneg : 0 ≤ A := by dsimp [A]; positivity
  set M : ℝ := A ^ (1 / p)
  have hM_bound : ∀ y ∈ ball a (2 * (r / 4)), ‖f y‖ ≤ M := by
    intro y hy
    have hy' : y ∈ ball a (r / 2) := by
      simpa [show (2 : ℝ) * (r / 4) = r / 2 by ring] using hy
    have hsub_y : ball y (r / 2) ⊆ ball a r := by
      intro z hz
      rw [mem_ball] at hy' hz ⊢
      calc
        dist z a ≤ dist z y + dist y a := dist_triangle z y a
        _ < r / 2 + r / 2 := add_lt_add hz hy'
        _ = r := add_halves r
    have hr2 : 0 < r / 2 := half_pos hr
    have hky := hKuran f y (r / 2) hr2 (hf.mono hsub_y) (hint.mono_set hsub_y)
    have hvol_half : (volume.real (ball y (r / 2)))⁻¹ = 4 * (volume.real (ball a r))⁻¹ := by
      rw [volume_real_ball_complex hr2.le, volume_real_ball_complex hr.le]
      field_simp [Real.pi_pos.ne', hr.ne']
      ring
    have hfy_p : ‖f y‖ ^ p ≤ A := by
      calc
        ‖f y‖ ^ p
          ≤ Cp * (volume.real (ball y (r / 2)))⁻¹ * ∫ z in ball y (r / 2), ‖f z‖ ^ p := hky
        _ = 4 * Cp * (volume.real (ball a r))⁻¹ * ∫ z in ball y (r / 2), ‖f z‖ ^ p := by
            rw [hvol_half]; ring
        _ ≤ A := by
            dsimp [A]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact setIntegral_mono_set hint
              (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              (Filter.Eventually.of_forall hsub_y)
    calc
      ‖f y‖ = (‖f y‖ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
      _ ≤ M := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hfy_p
          (one_div_nonneg.mpr hp.le)
  have hf_half : HarmonicOnNhd f (ball a (2 * (r / 4))) := by
    refine hf.mono (ball_subset_ball ?_)
    linarith
  have hcauchy := hf_half.norm_fderiv_le_of_norm_le hM_bound (by positivity : 0 < r / 4)
  have hfin : (2 : ℝ) ^ Module.finrank ℝ ℂ * (Module.finrank ℝ ℂ : ℝ) / (r / 4) * M =
      32 * r⁻¹ * M := by
    rw [Complex.finrank_real_complex]
    field_simp [hr.ne']
    ring
  rw [hfin] at hcauchy
  have hM_nonneg : 0 ≤ M := Real.rpow_nonneg hA_nonneg _
  calc
    ‖fderiv ℝ f a‖ ^ p ≤ (32 * r⁻¹ * M) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) hcauchy hp.le
    _ = (32 : ℝ) ^ p * (r⁻¹) ^ p * M ^ p := by
      rw [Real.mul_rpow (by positivity) hM_nonneg,
        Real.mul_rpow (by norm_num) (inv_nonneg.mpr hr.le)]
    _ = (4 * (32 : ℝ) ^ p * Cp) * r ^ (-p) * (volume.real (ball a r))⁻¹ * J := by
      have hMp : M ^ p = A := by
        dsimp [M]
        rw [← Real.rpow_mul hA_nonneg, one_div_mul_cancel hp.ne', Real.rpow_one]
      have hrinv : (r⁻¹) ^ p = r ^ (-p) := by
        rw [Real.inv_rpow hr.le, Real.rpow_neg hr.le]
      rw [hMp, hrinv]
      dsimp [A]
      ring

/-- Specialization of `Complex.exists_fderiv_submean_const` to sub-discs of the open unit disc
equipped with `Complex.diskAreaMeasure`. -/
theorem exists_fderiv_submean_diskAreaMeasure_const (p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℂ → ℂ) (a : ℂ) (r : ℝ), 0 < r →
      ball a r ⊆ ball (0 : ℂ) 1 →
      HarmonicOnNhd f (ball a r) →
      IntegrableOn (fun z ↦ ‖f z‖ ^ p) (ball a r) diskAreaMeasure →
      ‖fderiv ℝ f a‖ ^ p ≤
        C * r ^ (-p) * (diskAreaMeasure.real (ball a r))⁻¹ *
          ∫ z in ball a r, ‖f z‖ ^ p ∂diskAreaMeasure := by
  obtain ⟨C, hC, hbound⟩ := exists_fderiv_submean_const p hp
  refine ⟨C, hC, fun f a r hr hsub hf hint ↦ ?_⟩
  rw [mul_assoc (C * r ^ (-p)), inv_diskAreaMeasure_real_mul_setIntegral_ball_eq hr hsub,
    ← mul_assoc]
  exact hbound f a r hr hf ((integrableOn_ball_diskAreaMeasure_iff hsub).mp hint)

/-- **Holomorphic Wirtinger derivative $L^p$ ($0 < p < \infty$) submean bound**: for every
$0 < p$, there exists $C = C(p) > 0$ such that for any harmonic `f : ℂ → ℂ` on `Metric.ball a r`
(`r > 0`) with `‖f ·‖ ^ p` integrable on `Metric.ball a r`,
`‖planarWirtingerDeriv f a‖ ^ p ≤ C * r ^ (-p) * (volume.real (ball a r))⁻¹ * ∫_{ball a r} ‖f‖^p`.
-/
theorem exists_planarWirtingerDeriv_submean_const (p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℂ → ℂ) (a : ℂ) (r : ℝ), 0 < r →
      HarmonicOnNhd f (ball a r) →
      IntegrableOn (fun z ↦ ‖f z‖ ^ p) (ball a r) volume →
      ‖planarWirtingerDeriv f a‖ ^ p ≤
        C * r ^ (-p) * (volume.real (ball a r))⁻¹ * ∫ z in ball a r, ‖f z‖ ^ p := by
  obtain ⟨C, hC, hbound⟩ := exists_fderiv_submean_const p hp
  refine ⟨C, hC, fun f a r hr hf hint ↦ ?_⟩
  exact (Real.rpow_le_rpow (norm_nonneg _)
    (norm_planarWirtingerDeriv_le_norm_fderiv f a) hp.le).trans (hbound f a r hr hf hint)

/-- Specialization of `Complex.exists_planarWirtingerDeriv_submean_const` to sub-discs of the
open unit disc equipped with `Complex.diskAreaMeasure`. -/
theorem exists_planarWirtingerDeriv_submean_diskAreaMeasure_const (p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℂ → ℂ) (a : ℂ) (r : ℝ), 0 < r →
      ball a r ⊆ ball (0 : ℂ) 1 →
      HarmonicOnNhd f (ball a r) →
      IntegrableOn (fun z ↦ ‖f z‖ ^ p) (ball a r) diskAreaMeasure →
      ‖planarWirtingerDeriv f a‖ ^ p ≤
        C * r ^ (-p) * (diskAreaMeasure.real (ball a r))⁻¹ *
          ∫ z in ball a r, ‖f z‖ ^ p ∂diskAreaMeasure := by
  obtain ⟨C, hC, hbound⟩ := exists_fderiv_submean_diskAreaMeasure_const p hp
  refine ⟨C, hC, fun f a r hr hsub hf hint ↦ ?_⟩
  exact (Real.rpow_le_rpow (norm_nonneg _)
    (norm_planarWirtingerDeriv_le_norm_fderiv f a) hp.le).trans (hbound f a r hr hsub hf hint)

/-- **Antiholomorphic Wirtinger derivative $L^p$ ($0 < p < \infty$) submean bound** on Euclidean
discs. -/
theorem exists_planarWirtingerDerivBar_submean_const (p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℂ → ℂ) (a : ℂ) (r : ℝ), 0 < r →
      HarmonicOnNhd f (ball a r) →
      IntegrableOn (fun z ↦ ‖f z‖ ^ p) (ball a r) volume →
      ‖planarWirtingerDerivBar f a‖ ^ p ≤
        C * r ^ (-p) * (volume.real (ball a r))⁻¹ * ∫ z in ball a r, ‖f z‖ ^ p := by
  obtain ⟨C, hC, hbound⟩ := exists_fderiv_submean_const p hp
  refine ⟨C, hC, fun f a r hr hf hint ↦ ?_⟩
  exact (Real.rpow_le_rpow (norm_nonneg _)
    (norm_planarWirtingerDerivBar_le_norm_fderiv f a) hp.le).trans (hbound f a r hr hf hint)

/-- Specialization of `Complex.exists_planarWirtingerDerivBar_submean_const` to sub-discs of the
open unit disc equipped with `Complex.diskAreaMeasure`. -/
theorem exists_planarWirtingerDerivBar_submean_diskAreaMeasure_const (p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℂ → ℂ) (a : ℂ) (r : ℝ), 0 < r →
      ball a r ⊆ ball (0 : ℂ) 1 →
      HarmonicOnNhd f (ball a r) →
      IntegrableOn (fun z ↦ ‖f z‖ ^ p) (ball a r) diskAreaMeasure →
      ‖planarWirtingerDerivBar f a‖ ^ p ≤
        C * r ^ (-p) * (diskAreaMeasure.real (ball a r))⁻¹ *
          ∫ z in ball a r, ‖f z‖ ^ p ∂diskAreaMeasure := by
  obtain ⟨C, hC, hbound⟩ := exists_fderiv_submean_diskAreaMeasure_const p hp
  refine ⟨C, hC, fun f a r hr hsub hf hint ↦ ?_⟩
  exact (Real.rpow_le_rpow (norm_nonneg _)
    (norm_planarWirtingerDerivBar_le_norm_fderiv f a) hp.le).trans (hbound f a r hr hsub hf hint)

end KuranSubmeanAndGradientBounds

/-! ### 3. Zero-Set Sparsity and Luecking's Harmonic Level-Set Lower Bound -/

section HarmonicZeroSetAndLueckingLevelSet

private lemma measurableSet_zeroSet_of_continuousOn {α β : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [TopologicalSpace β] [T1Space β] [Zero β]
    {s : Set α} {g : α → β} (hs : MeasurableSet s) (hg : ContinuousOn g s) :
    MeasurableSet {x ∈ s | g x = 0} := by
  have hcl : IsClosed ((s.domRestrict g) ⁻¹' {(0 : β)}) :=
    isClosed_singleton.preimage hg.domRestrict
  have himg : Subtype.val '' ((s.domRestrict g) ⁻¹' {(0 : β)}) = {x ∈ s | g x = 0} := by
    ext x
    exact ⟨fun ⟨⟨y, hy⟩, hy0, hxy⟩ ↦ hxy ▸ ⟨hy, hy0⟩, fun ⟨hx, hx0⟩ ↦ ⟨⟨x, hx⟩, hx0, rfl⟩⟩
  rw [← himg]
  exact (MeasurableEmbedding.subtypeVal hs).measurableSet_image.mpr hcl.measurableSet

private lemma analyticOnNhd_real_of_harmonicOnNhd {f : ℂ → ℂ} {U : Set ℂ}
    (hf : HarmonicOnNhd f U) : AnalyticOnNhd ℝ f U := by
  let lI : ℝ →L[ℝ] ℂ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) I
  intro z hz
  have hre := _root_.HarmonicAt.analyticAt ((hf z hz).comp_CLM reCLM)
  have him := _root_.HarmonicAt.analyticAt ((hf z hz).comp_CLM imCLM)
  refine (((ofRealCLM.analyticAt _).comp hre).add ((lI.analyticAt _).comp him)).congr ?_
  exact Filter.Eventually.of_forall fun w ↦ by simp [lI, Complex.real_smul, Complex.re_add_im]

private lemma volume_zeroSet_Ioo_eq_zero_of_analyticOnNhd {g : ℝ → ℂ} {a b x₀ : ℝ}
    (hg : AnalyticOnNhd ℝ g (Ioo a b)) (hx₀ : x₀ ∈ Ioo a b) (hgx₀ : g x₀ ≠ 0) :
    volume {t ∈ Ioo a b | g t = 0} = 0 := by
  set s : Set ℝ := {t ∈ Ioo a b | g t = 0}
  refine MeasureTheory.measure_null_of_locally_null s fun t ht ↦ ?_
  have hnot_freq : ¬ ∃ᶠ y in 𝓝[≠] t, g y = 0 := fun hfreq ↦
    hgx₀ (hg.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Ioo ht.1 hfreq hx₀)
  rw [Filter.not_frequently] at hnot_freq
  have hev : ∀ᶠ y in 𝓝 t, y ≠ t → g y ≠ 0 := by
    simpa [eventually_nhdsWithin_iff, mem_compl_iff, mem_singleton_iff] using hnot_freq
  refine ⟨s ∩ {y : ℝ | y ≠ t → g y ≠ 0},
    Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hev), ?_⟩
  refine measure_mono_null (t := {t}) (fun y ⟨⟨_, hgy⟩, hne⟩ ↦ ?_) Real.volume_singleton
  rw [mem_singleton_iff]
  by_contra hyt
  exact hne hyt hgy

private lemma volume_zeroSet_rect_eq_zero_of_analyticOnNhd {f : ℂ → ℂ} {a b c d : ℝ} {z₀ : ℂ}
    (hf : AnalyticOnNhd ℝ f (Complex.measurableEquivRealProd ⁻¹' (Ioo a b ×ˢ Ioo c d)))
    (hz₀ : z₀ ∈ Complex.measurableEquivRealProd ⁻¹' (Ioo a b ×ˢ Ioo c d)) (hfz₀ : f z₀ ≠ 0) :
    volume {z ∈ Complex.measurableEquivRealProd ⁻¹' (Ioo a b ×ˢ Ioo c d) | f z = 0} = 0 := by
  let e := Complex.measurableEquivRealProd
  let l1 : ℝ →L[ℝ] ℂ := ofRealCLM
  let l2 : ℝ →L[ℝ] ℂ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) I
  have he_symm_eq : ∀ x y : ℝ, e.symm (x, y) = l1 x + l2 y := fun x y ↦ by
    apply Complex.ext <;> simp [e, l1, l2, Complex.measurableEquivRealProd_symm_apply]
  have he_symm_cont : Continuous e.symm :=
    ((l1.continuous.comp continuous_fst).add (l2.continuous.comp continuous_snd)).congr
      fun p ↦ (he_symm_eq p.1 p.2).symm
  set Rset : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo c d
  set Z : Set (ℝ × ℝ) := {p ∈ Rset | f (e.symm p) = 0}
  have hZ_meas : MeasurableSet Z :=
    measurableSet_zeroSet_of_continuousOn (measurableSet_Ioo.prod measurableSet_Ioo)
      (hf.continuousOn.comp he_symm_cont.continuousOn fun p hp ↦ by simpa [e, Rset] using hp)
  have hpre_eq : {z ∈ e ⁻¹' Rset | f z = 0} = e ⁻¹' Z := by ext z; simp [Z, e]
  rw [hpre_eq, Complex.volume_preserving_equiv_real_prod.measure_preimage hZ_meas.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply hZ_meas]
  let p₀ : ℝ × ℝ := e z₀
  have hp₀ : p₀ ∈ Rset := hz₀
  have hfp₀ : f (e.symm p₀) ≠ 0 := by simpa [p₀, e] using hfz₀
  have hhoriz_ana : AnalyticOnNhd ℝ (fun x : ℝ ↦ f (e.symm (x, p₀.2))) (Ioo a b) := by
    intro x hx
    have hmap : AnalyticAt ℝ (fun t : ℝ ↦ e.symm (t, p₀.2)) x :=
      ((l1.analyticAt x).add analyticAt_const).congr
        (Filter.Eventually.of_forall fun t ↦ (he_symm_eq t p₀.2).symm)
    have hmem : e.symm (x, p₀.2) ∈ e ⁻¹' Rset := by
      simpa [e, Rset] using Set.mk_mem_prod hx hp₀.2
    exact AnalyticAt.comp (g := f) (f := fun t : ℝ ↦ e.symm (t, p₀.2))
      (hf (e.symm (x, p₀.2)) hmem) hmap
  set Bx : Set ℝ := {x ∈ Ioo a b | f (e.symm (x, p₀.2)) = 0}
  have hBx_zero : volume Bx = 0 :=
    volume_zeroSet_Ioo_eq_zero_of_analyticOnNhd hhoriz_ana hp₀.1 hfp₀
  have hslice_zero : ∀ x : ℝ, x ∉ Bx → volume (Prod.mk x ⁻¹' Z) = 0 := by
    intro x hx_not
    by_cases hx_mem : x ∈ Ioo a b
    · have hfx_ne : f (e.symm (x, p₀.2)) ≠ 0 := fun h0 ↦ hx_not ⟨hx_mem, h0⟩
      have hvert_ana : AnalyticOnNhd ℝ (fun y : ℝ ↦ f (e.symm (x, y))) (Ioo c d) := by
        intro y hy
        have hmap : AnalyticAt ℝ (fun t : ℝ ↦ e.symm (x, t)) y :=
          (analyticAt_const.add (l2.analyticAt y)).congr
            (Filter.Eventually.of_forall fun t ↦ (he_symm_eq x t).symm)
        have hmem : e.symm (x, y) ∈ e ⁻¹' Rset := by
          simpa [e, Rset] using Set.mk_mem_prod hx_mem hy
        exact AnalyticAt.comp (g := f) (f := fun t : ℝ ↦ e.symm (x, t))
          (hf (e.symm (x, y)) hmem) hmap
      have hslice_eq : Prod.mk x ⁻¹' Z = {y ∈ Ioo c d | f (e.symm (x, y)) = 0} := by
        ext y
        exact ⟨fun ⟨⟨_, hy⟩, h0⟩ ↦ ⟨hy, h0⟩, fun ⟨hy, h0⟩ ↦ ⟨⟨hx_mem, hy⟩, h0⟩⟩
      rw [hslice_eq]
      exact volume_zeroSet_Ioo_eq_zero_of_analyticOnNhd hvert_ana hp₀.2 hfx_ne
    · have hslice_empty : Prod.mk x ⁻¹' Z = ∅ := by
        ext y
        exact ⟨fun ⟨⟨hx', _⟩, _⟩ ↦ hx_mem hx', False.elim⟩
      rw [hslice_empty, measure_empty]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hZ_meas)).mpr ?_
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun x hx_ne ↦ ?_) hBx_zero
  by_contra hx_not
  exact hx_ne (hslice_zero x hx_not)

/-- **Zero Lebesgue measure of planar harmonic zero sets**: if `f : ℂ → ℂ` is harmonic on a
preconnected open planar set `U` and non-zero at some point `z₀ ∈ U`, then `{z ∈ U | f z = 0}`
has two-dimensional Lebesgue measure zero. -/
theorem volume_zeroSet_eq_zero_of_harmonicOnNhd {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hUconn : IsPreconnected U) (hf : HarmonicOnNhd f U) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (hfz₀ : f z₀ ≠ 0) : volume {z ∈ U | f z = 0} = 0 := by
  have hfa : AnalyticOnNhd ℝ f U := analyticOnNhd_real_of_harmonicOnNhd hf
  let e := Complex.measurableEquivRealProd
  have he_cont : Continuous e :=
    (Complex.continuous_re.prodMk Complex.continuous_im).congr
      fun z ↦ (Complex.measurableEquivRealProd_apply z).symm
  set S : Set ℂ := {z ∈ U | f z = 0}
  refine MeasureTheory.measure_null_of_locally_null S fun w hw ↦ ?_
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU w hw.1
  let δ : ℝ := r / 2
  let Q : Set ℂ := e ⁻¹' (Ioo (w.re - δ) (w.re + δ) ×ˢ Ioo (w.im - δ) (w.im + δ))
  have hQ_open : IsOpen Q := (isOpen_Ioo.prod isOpen_Ioo).preimage he_cont
  have hw_Q : w ∈ Q := by
    have hδ : 0 < δ := half_pos hr
    simp only [Q, mem_preimage, e, Complex.measurableEquivRealProd_apply, mem_prod, mem_Ioo]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hQ_sub : Q ⊆ U := by
    refine Subset.trans (fun z hz ↦ ?_) hball
    simp only [Q, mem_preimage, e, Complex.measurableEquivRealProd_apply, mem_prod, mem_Ioo] at hz
    rw [mem_ball, dist_eq_norm]
    have hre : |z.re - w.re| < δ := abs_sub_lt_iff.mpr ⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩
    have him : |z.im - w.im| < δ := abs_sub_lt_iff.mpr ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩
    calc
      ‖z - w‖ ≤ |(z - w).re| + |(z - w).im| := Complex.norm_le_abs_re_add_abs_im (z - w)
      _ = |z.re - w.re| + |z.im - w.im| := by simp
      _ < δ + δ := add_lt_add hre him
      _ = r := add_halves r
  have hex_ne : ∃ z₁ ∈ Q, f z₁ ≠ 0 := by
    by_contra h_all0
    push Not at h_all0
    have hfev : f =ᶠ[𝓝 w] 0 :=
      Filter.eventually_of_mem (hQ_open.mem_nhds hw_Q) fun z hz ↦ h_all0 z hz
    exact hfz₀ (hfa.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUconn hw.1 hfev hz₀)
  obtain ⟨z₁, hz₁_Q, hfz₁⟩ := hex_ne
  refine ⟨S ∩ Q, Filter.inter_mem self_mem_nhdsWithin
    (nhdsWithin_le_nhds (hQ_open.mem_nhds hw_Q)), ?_⟩
  have hSQ : S ∩ Q = {z ∈ Q | f z = 0} := by
    ext z
    exact ⟨fun ⟨⟨_, hfz⟩, hzQ⟩ ↦ ⟨hzQ, hfz⟩, fun ⟨hzQ, hfz⟩ ↦ ⟨⟨hQ_sub hzQ, hfz⟩, hzQ⟩⟩
  rw [hSQ]
  exact volume_zeroSet_rect_eq_zero_of_analyticOnNhd (hfa.mono hQ_sub) hz₁_Q hfz₁

/-- **Luecking's uniform superlevel-set lower bound on $L^2(\mathbb{D}, \mathrm{d}A)$**:
for every `0 < ε` and `0 < δ' < 1`, there exists `θ ∈ Set.Ioo (0 : ℝ) (1 / 2)` such that
every harmonic function `f : ℂ → ℂ` on `Metric.ball (0 : ℂ) 1` with `‖f ·‖ ^ 2` integrable
against `Complex.diskAreaMeasure` and `ε ^ 2 * ∫ ‖f z‖ ^ 2 ∂diskAreaMeasure < ‖f 0‖ ^ 2`
satisfies `1 - δ' / 2 < diskAreaMeasure.real {z ∈ ball (0 : ℂ) 1 | θ * ‖f 0‖ < ‖f z‖}`. -/
theorem exists_harmonic_superlevel_diskAreaMeasure_gt {ε δ' : ℝ} (hε0 : 0 < ε)
    (hδ0 : 0 < δ') (hδ1 : δ' < 1) :
    ∃ θ ∈ Ioo (0 : ℝ) (1 / 2), ∀ f : ℂ → ℂ,
      HarmonicOnNhd f (ball (0 : ℂ) 1) →
      Integrable (fun z ↦ ‖f z‖ ^ 2) diskAreaMeasure →
      ε ^ 2 * (∫ z, ‖f z‖ ^ 2 ∂diskAreaMeasure) < ‖f 0‖ ^ 2 →
      1 - δ' / 2 < diskAreaMeasure.real {z ∈ ball (0 : ℂ) 1 | θ * ‖f 0‖ < ‖f z‖} := by
  classical
  by_contra h_not
  push Not at h_not
  let θ : ℕ → ℝ := fun n ↦ (1 : ℝ) / (n + 3 : ℝ)
  have hθ_mem : ∀ n : ℕ, θ n ∈ Ioo (0 : ℝ) (1 / 2) := fun n ↦
    ⟨by dsimp [θ]; positivity,
      by dsimp [θ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith⟩
  choose f hf_harm hf_int hf_ratio hf_le using fun n ↦ h_not (θ n) (hθ_mem n)
  have hf0_ne : ∀ n, f n 0 ≠ 0 := fun n h0 ↦ by
    have hnonneg : 0 ≤ ε ^ 2 * ∫ z, ‖f n z‖ ^ 2 ∂diskAreaMeasure :=
      mul_nonneg (sq_nonneg ε) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hlt := hf_ratio n
    rw [h0, norm_zero, sq] at hlt
    linarith
  let g : ℕ → ℂ → ℂ := fun n z ↦ (f n 0)⁻¹ * f n z
  have hg_harm : ∀ n, HarmonicOnNhd (g n) (ball (0 : ℂ) 1) := fun n ↦
    (hf_harm n).comp_CLM (ContinuousLinearMap.mul ℝ ℂ (f n 0)⁻¹)
  have hg0 : ∀ n, g n 0 = 1 := fun n ↦ inv_mul_cancel₀ (hf0_ne n)
  have hg_int : ∀ n, Integrable (fun z ↦ ‖g n z‖ ^ 2) diskAreaMeasure := fun n ↦ by
    have hcongr : (fun z ↦ ‖g n z‖ ^ 2) = fun z ↦ ‖f n 0‖⁻¹ ^ 2 * ‖f n z‖ ^ 2 := by
      ext z; simp [g, mul_pow]
    exact hcongr ▸ (hf_int n).const_mul _
  have hg_l2 : ∀ n, (∫ z, ‖g n z‖ ^ 2 ∂diskAreaMeasure) ≤ ε⁻¹ ^ 2 := fun n ↦ by
    have hcongr : (fun z ↦ ‖g n z‖ ^ 2) = fun z ↦ ‖f n 0‖⁻¹ ^ 2 * ‖f n z‖ ^ 2 := by
      ext z; simp [g, mul_pow]
    rw [hcongr, integral_const_mul]
    have hfn0 : ‖f n 0‖ ≠ 0 := norm_ne_zero_iff.mpr (hf0_ne n)
    have hpos0 : 0 < ‖f n 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hf0_ne n))
    have hepos : 0 < ε ^ 2 := sq_pos_of_pos hε0
    refine le_of_mul_le_mul_left ?_ (mul_pos hepos hpos0)
    have hlt := (hf_ratio n).le
    have h1 : ε ^ 2 * ‖f n 0‖ ^ 2 * (‖f n 0‖⁻¹ ^ 2 * ∫ z, ‖f n z‖ ^ 2 ∂diskAreaMeasure) =
        ε ^ 2 * ∫ z, ‖f n z‖ ^ 2 ∂diskAreaMeasure := by
      field_simp [hfn0]
    have h2 : ε ^ 2 * ‖f n 0‖ ^ 2 * ε⁻¹ ^ 2 = ‖f n 0‖ ^ 2 := by
      field_simp [hε0.ne']
    linarith
  have hg_sub_ge : ∀ n,
      δ' / 2 ≤ diskAreaMeasure.real {z ∈ ball (0 : ℂ) 1 | ‖g n z‖ ≤ θ n} := by
    intro n
    set A_gt : Set ℂ := {z ∈ ball (0 : ℂ) 1 | θ n < ‖g n z‖}
    set A_le : Set ℂ := {z ∈ ball (0 : ℂ) 1 | ‖g n z‖ ≤ θ n}
    have hA_eq : A_gt = {z ∈ ball (0 : ℂ) 1 | θ n * ‖f n 0‖ < ‖f n z‖} := by
      ext z
      have hp0 : 0 < ‖f n 0‖ := norm_pos_iff.mpr (hf0_ne n)
      refine ⟨fun ⟨hz, hgt⟩ ↦ ⟨hz, ?_⟩, fun ⟨hz, hgt⟩ ↦ ⟨hz, ?_⟩⟩
      · have hm : θ n * ‖f n 0‖ < ‖f n 0‖⁻¹ * ‖f n z‖ * ‖f n 0‖ := by
          simpa [g] using mul_lt_mul_of_pos_right hgt hp0
        rwa [mul_right_comm, inv_mul_cancel₀ hp0.ne', one_mul] at hm
      · change θ n < ‖(f n 0)⁻¹ * f n z‖
        rw [norm_mul, norm_inv, lt_inv_mul_iff₀ hp0, mul_comm]
        exact hgt
    have hA_le_sdiff : A_le = ball (0 : ℂ) 1 \ A_gt := by
      ext z
      exact ⟨fun ⟨hz, hle⟩ ↦ ⟨hz, fun ⟨_, hgt⟩ ↦ not_lt_of_ge hle hgt⟩,
        fun ⟨hz, hnot⟩ ↦ ⟨hz, le_of_not_gt fun hgt ↦ hnot ⟨hz, hgt⟩⟩⟩
    have hA_sub : A_gt ⊆ ball (0 : ℂ) 1 := fun _ hz ↦ hz.1
    have hA_gt_meas : MeasurableSet A_gt :=
      ((hg_harm n).continuousOn.norm.isOpen_inter_preimage isOpen_ball isOpen_Ioi).measurableSet
    have hball1 : diskAreaMeasure.real (ball (0 : ℂ) 1) = 1 :=
      (diskAreaMeasure_real_ball_of_subset zero_le_one Subset.rfl).trans (by norm_num)
    have hgt_le : diskAreaMeasure.real A_gt ≤ 1 - δ' / 2 := hA_eq ▸ hf_le n
    rw [hA_le_sdiff, measureReal_sdiff hA_sub hA_gt_meas (measure_ne_top _ _), hball1]
    linarith
  obtain ⟨Cd, hCd_pos, hfderiv_sub⟩ := exists_fderiv_submean_diskAreaMeasure_const 2 two_pos
  let G : ℕ → C(ball (0 : ℂ) 1, ℂ) :=
    fun n ↦ ⟨(ball (0 : ℂ) 1).domRestrict (g n), (hg_harm n).continuousOn.domRestrict⟩
  have h_local_bounds : ∀ x₀ : ball (0 : ℂ) 1,
      let d : ℝ := 1 - ‖(x₀ : ℂ)‖
      (∀ n, ‖G n x₀‖ ≤ 4 / (d * ε)) ∧
      (∀ n, ∀ w ∈ ball (x₀ : ℂ) (d / 4),
        ‖g n w - g n x₀‖ ≤ (Real.sqrt Cd * 16 / (d ^ 2 * ε)) * ‖w - (x₀ : ℂ)‖) := by
    intro x₀
    set d : ℝ := 1 - ‖(x₀ : ℂ)‖
    have hd_pos : 0 < d := sub_pos.mpr (mem_ball_zero_iff.mp x₀.property)
    have hd4_pos : 0 < d / 4 := by positivity
    have hsub_w : ∀ w ∈ ball (x₀ : ℂ) (d / 4), ball w (d / 4) ⊆ ball (0 : ℂ) 1 := by
      intro w hw z hz
      rw [mem_ball, dist_eq_norm] at hw hz
      rw [mem_ball_zero_iff]
      have h1 := norm_add_le ((z - w) + (w - (x₀ : ℂ))) (x₀ : ℂ)
      have h2 := norm_add_le (z - w) (w - (x₀ : ℂ))
      have heq : z = (z - w) + (w - (x₀ : ℂ)) + (x₀ : ℂ) := by ring
      have hxd : ‖(x₀ : ℂ)‖ = 1 - d := by dsimp [d]; ring
      rw [heq]
      linarith
    have hpt_bound : ∀ n, ‖G n x₀‖ ≤ 4 / (d * ε) := by
      intro n
      have hsub0 := hsub_w (x₀ : ℂ) (mem_ball_self hd4_pos)
      have hint2 : IntegrableOn (fun z ↦ ‖g n z‖ ^ (2 : ℝ)) (ball (x₀ : ℂ) (d / 4))
          diskAreaMeasure := by simpa using (hg_int n).integrableOn
      have hsubm := norm_rpow_le_ball_diskAreaMeasure_of_harmonicOnNhd (by norm_num : (1 : ℝ) ≤ 2)
        hd4_pos hsub0 ((hg_harm n).mono hsub0) hint2
      rw [Real.rpow_two, diskAreaMeasure_real_ball_of_subset hd4_pos.le hsub0] at hsubm
      have hint_le : (∫ z in ball (x₀ : ℂ) (d / 4), ‖g n z‖ ^ (2 : ℝ) ∂diskAreaMeasure) ≤
          ε⁻¹ ^ 2 := by
        have hmono := setIntegral_le_integral (s := ball (x₀ : ℂ) (d / 4)) (hg_int n)
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        simpa using hmono.trans (hg_l2 n)
      have hsq : ‖g n x₀‖ ^ 2 ≤ (4 / (d * ε)) ^ 2 := by
        calc
          ‖g n x₀‖ ^ 2 ≤ ((d / 4) ^ 2)⁻¹ * ε⁻¹ ^ 2 :=
            hsubm.trans (mul_le_mul_of_nonneg_left hint_le (by positivity))
          _ = (4 / (d * ε)) ^ 2 := by field_simp [hd_pos.ne', hε0.ne']
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at habs
    refine ⟨hpt_bound, fun n w hw ↦ ?_⟩
    let L : ℝ := Real.sqrt Cd * 16 / (d ^ 2 * ε)
    have hfderiv_w : ∀ y ∈ ball (x₀ : ℂ) (d / 4), ‖fderiv ℝ (g n) y‖ ≤ L := by
      intro y hy
      have hsub_y := hsub_w y hy
      have hint2 : IntegrableOn (fun z ↦ ‖g n z‖ ^ (2 : ℝ)) (ball y (d / 4))
          diskAreaMeasure := by simpa using (hg_int n).integrableOn
      have hfd := hfderiv_sub (g n) y (d / 4) hd4_pos hsub_y ((hg_harm n).mono hsub_y) hint2
      rw [Real.rpow_two, diskAreaMeasure_real_ball_of_subset hd4_pos.le hsub_y] at hfd
      have hint_le : (∫ z in ball y (d / 4), ‖g n z‖ ^ (2 : ℝ) ∂diskAreaMeasure) ≤
          ε⁻¹ ^ 2 := by
        have hmono := setIntegral_le_integral (s := ball y (d / 4)) (hg_int n)
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        simpa using hmono.trans (hg_l2 n)
      have hrm2 : (d / 4) ^ (-2 : ℝ) = ((d / 4) ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hd4_pos.le,
          Real.rpow_natCast]
      have hsq : ‖fderiv ℝ (g n) y‖ ^ 2 ≤ L ^ 2 := by
        calc
          ‖fderiv ℝ (g n) y‖ ^ 2
            ≤ Cd * (d / 4) ^ (-2 : ℝ) * ((d / 4) ^ 2)⁻¹ * ε⁻¹ ^ 2 :=
              hfd.trans (mul_le_mul_of_nonneg_left hint_le (by positivity))
          _ = L ^ 2 := by
              rw [hrm2]
              dsimp [L]
              have hsqrt : Real.sqrt Cd ^ 2 = Cd := Real.sq_sqrt hCd_pos.le
              field_simp [hd_pos.ne', hε0.ne']
              rw [hsqrt]
              ring
      have hL_nonneg : 0 ≤ L := by dsimp [L]; positivity
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hL_nonneg] at habs
    have hdiff_ball : ∀ y ∈ ball (x₀ : ℂ) (d / 4), DifferentiableAt ℝ (g n) y := fun y hy ↦
      (hg_harm n y (hsub_w y hy (mem_ball_self hd4_pos))).1.differentiableAt (by norm_num)
    exact (convex_ball (x₀ : ℂ) (d / 4)).norm_image_sub_le_of_norm_fderiv_le hdiff_ball hfderiv_w
      (mem_ball_self hd4_pos) hw
  have hequi : Equicontinuous (fun n ↦ ⇑(G n)) := by
    intro x₀
    rw [Metric.equicontinuousAt_iff_right]
    intro η hη
    set d : ℝ := 1 - ‖(x₀ : ℂ)‖
    have hd_pos : 0 < d := sub_pos.mpr (mem_ball_zero_iff.mp x₀.property)
    let L : ℝ := Real.sqrt Cd * 16 / (d ^ 2 * ε)
    have hL_nonneg : 0 ≤ L := by dsimp [L]; positivity
    let r : ℝ := min (d / 4) (η / (L + 1))
    have hr_pos : 0 < r := lt_min (by positivity) (div_pos hη (by positivity))
    have hnhds : Subtype.val ⁻¹' ball (x₀ : ℂ) r ∈ 𝓝 x₀ :=
      continuous_subtypeVal.continuousAt.preimage_mem_nhds (ball_mem_nhds (x₀ : ℂ) hr_pos)
    refine Filter.eventually_of_mem hnhds fun x hx n ↦ ?_
    have hlip := (h_local_bounds x₀).2 n (x : ℂ) (ball_subset_ball (min_le_left _ _) hx)
    have hdist_lt : ‖(x : ℂ) - (x₀ : ℂ)‖ < η / (L + 1) := by
      have hx' : (x : ℂ) ∈ ball (x₀ : ℂ) (η / (L + 1)) := ball_subset_ball (min_le_right _ _) hx
      rwa [mem_ball, dist_eq_norm] at hx'
    rw [dist_comm, dist_eq_norm]
    calc
      ‖g n x - g n x₀‖ ≤ L * ‖(x : ℂ) - (x₀ : ℂ)‖ := hlip
      _ ≤ (L + 1) * ‖(x : ℂ) - (x₀ : ℂ)‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (L + 1) * (η / (L + 1)) := mul_lt_mul_of_pos_left hdist_lt (by positivity)
      _ = η := mul_div_cancel₀ η (by positivity)
  have hpt_compact : ∀ x : ball (0 : ℂ) 1, ∃ Q : Set ℂ, IsCompact Q ∧ ∀ n, G n x ∈ Q := fun x ↦
    ⟨closedBall (0 : ℂ) (4 / ((1 - ‖(x : ℂ)‖) * ε)), isCompact_closedBall _ _,
      fun n ↦ by simpa [mem_closedBall_zero_iff] using (h_local_bounds x).1 n⟩
  have hcomp_cl : IsCompact (closure (range G)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi hpt_compact
  have : LocallyCompactSpace (ball (0 : ℂ) 1) := isOpen_ball.locallyCompactSpace
  obtain ⟨g_lim, -, φ, hφ_mono, hφ_lim⟩ :=
    hcomp_cl.tendsto_subseq fun n ↦ subset_closure (mem_range_self n)
  let g_inf : ℂ → ℂ := fun z ↦ if hz : z ∈ ball (0 : ℂ) 1 then g_lim ⟨z, hz⟩ else 0
  have hg_inf_on : ∀ x : ball (0 : ℂ) 1, g_inf x = g_lim x := fun x ↦ by
    dsimp [g_inf]
    split_ifs with hz
    · rfl
    · exact absurd x.property hz
  have h_loc_unif : TendstoLocallyUniformlyOn (g ∘ φ) g_inf atTop (ball (0 : ℂ) 1) := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    have heq_lim : (g_inf ∘ Subtype.val : ball (0 : ℂ) 1 → ℂ) = ⇑g_lim := funext hg_inf_on
    rw [heq_lim]
    exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hφ_lim
  have hg_inf_harm : HarmonicOnNhd g_inf (ball (0 : ℂ) 1) := by
    have hre_harm : HarmonicOnNhd (reCLM ∘ g_inf) (ball (0 : ℂ) 1) :=
      TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn isOpen_ball
        (Filter.Eventually.of_forall fun k ↦ (hg_harm (φ k)).comp_CLM reCLM)
        (reCLM.uniformContinuous.comp_tendstoLocallyUniformlyOn h_loc_unif)
    have him_harm : HarmonicOnNhd (imCLM ∘ g_inf) (ball (0 : ℂ) 1) :=
      TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn isOpen_ball
        (Filter.Eventually.of_forall fun k ↦ (hg_harm (φ k)).comp_CLM imCLM)
        (imCLM.uniformContinuous.comp_tendstoLocallyUniformlyOn h_loc_unif)
    let lI : ℝ →L[ℝ] ℂ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) I
    have hsum := (hre_harm.comp_CLM ofRealCLM).add (him_harm.comp_CLM lI)
    have heq : (ofRealCLM ∘ (reCLM ∘ g_inf)) + (lI ∘ (imCLM ∘ g_inf)) = g_inf := by
      ext z; simp [lI, Complex.real_smul, Complex.re_add_im]
    rwa [heq] at hsum
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hg_inf_zero : g_inf 0 = 1 := by
    have hpt := h_loc_unif.tendsto_at h0_mem
    have hconst : (fun k : ℕ ↦ (g ∘ φ) k 0) = fun _ ↦ (1 : ℂ) := funext fun k ↦ hg0 (φ k)
    rw [hconst] at hpt
    exact tendsto_nhds_unique hpt tendsto_const_nhds
  have hzero_vol : volume {z ∈ ball (0 : ℂ) 1 | g_inf z = 0} = 0 :=
    volume_zeroSet_eq_zero_of_harmonicOnNhd isOpen_ball (convex_ball 0 1).isPreconnected
      hg_inf_harm h0_mem (by rw [hg_inf_zero]; exact one_ne_zero)
  have hzero_disk : diskAreaMeasure {z ∈ ball (0 : ℂ) 1 | g_inf z = 0} = 0 := by
    have hsub_z : {z ∈ ball (0 : ℂ) 1 | g_inf z = 0} ⊆ ball (0 : ℂ) 1 := fun _ hz ↦ hz.1
    rw [diskAreaMeasure_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply' isOpen_ball.measurableSet,
      inter_eq_left.mpr hsub_z, hzero_vol, mul_zero]
  let ρ : ℝ := Real.sqrt (1 - δ' / 4)
  have h1_sub_pos : 0 < 1 - δ' / 4 := by linarith
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr h1_sub_pos
  have hρ_sq : ρ ^ 2 = 1 - δ' / 4 := Real.sq_sqrt h1_sub_pos.le
  have hρ_lt1 : ρ < 1 := by nlinarith
  set K : Set ℂ := closedBall (0 : ℂ) ρ
  have hK_sub : K ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hρ_lt1
  have hcompl_le : diskAreaMeasure.real (ball (0 : ℂ) 1 \ K) ≤ δ' / 4 := by
    have hball_ρ_sub : ball (0 : ℂ) ρ ⊆ ball (0 : ℂ) 1 := ball_subset_ball hρ_lt1.le
    calc
      diskAreaMeasure.real (ball (0 : ℂ) 1 \ K)
        ≤ diskAreaMeasure.real (ball (0 : ℂ) 1 \ ball (0 : ℂ) ρ) :=
          measureReal_mono fun _ ⟨hz1, hnot⟩ ↦ ⟨hz1, fun h ↦ hnot (ball_subset_closedBall h)⟩
      _ = diskAreaMeasure.real (ball (0 : ℂ) 1) - diskAreaMeasure.real (ball (0 : ℂ) ρ) :=
          measureReal_sdiff hball_ρ_sub isOpen_ball.measurableSet
      _ = 1 - ρ ^ 2 := by
          rw [diskAreaMeasure_real_ball_of_subset zero_le_one Subset.rfl,
            diskAreaMeasure_real_ball_of_subset hρ_pos.le hball_ρ_sub, one_pow]
      _ = δ' / 4 := by rw [hρ_sq]; ring
  let E : ℕ → Set ℂ := fun m ↦ {z ∈ K | ‖g_inf z‖ ≤ 1 / (m + 1 : ℝ)}
  have hE_closed : ∀ m, IsClosed (E m) := fun m ↦ by
    have hcont_K : ContinuousOn (fun z ↦ ‖g_inf z‖) K :=
      (hg_inf_harm.continuousOn.mono hK_sub).norm
    have hcl_sub : IsClosed ((K.domRestrict (fun z ↦ ‖g_inf z‖)) ⁻¹' Iic (1 / (m + 1 : ℝ))) :=
      isClosed_Iic.preimage hcont_K.domRestrict
    have himg : Subtype.val '' ((K.domRestrict (fun z ↦ ‖g_inf z‖)) ⁻¹' Iic (1 / (m + 1 : ℝ))) =
        E m := by
      ext z
      exact ⟨fun ⟨⟨y, hy⟩, hle, hyz⟩ ↦ hyz ▸ ⟨hy, hle⟩, fun ⟨hz, hle⟩ ↦ ⟨⟨z, hz⟩, hle, rfl⟩⟩
    rw [← himg]
    exact isClosed_closedBall.isClosedEmbedding_subtypeVal.isClosedMap _ hcl_sub
  have hE_anti : Antitone E := fun m₁ m₂ hm z hz ↦
    ⟨hz.1, hz.2.trans (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hm 1))⟩
  have hE_inter : (⋂ m : ℕ, E m) = {z ∈ K | g_inf z = 0} := by
    ext z
    simp only [mem_iInter, E, mem_ofPred_eq]
    refine ⟨fun hall ↦ ⟨(hall 0).1, ?_⟩,
      fun ⟨hzK, hz0⟩ m ↦ ⟨hzK, by rw [hz0, norm_zero]; positivity⟩⟩
    by_contra hne
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hne)
    linarith [(hall m).2]
  have hE_inter_zero : diskAreaMeasure (⋂ m : ℕ, E m) = 0 := by
    have hsub_E : {z ∈ K | g_inf z = 0} ⊆ {z ∈ ball (0 : ℂ) 1 | g_inf z = 0} :=
      fun _ ⟨hzK, hz0⟩ ↦ ⟨hK_sub hzK, hz0⟩
    exact hE_inter ▸ measure_mono_null hsub_E hzero_disk
  have htend_E : Tendsto (diskAreaMeasure ∘ E) atTop (𝓝 0) := by
    rw [← hE_inter_zero]
    exact MeasureTheory.tendsto_measure_iInter_atTop
      (fun m ↦ (hE_closed m).measurableSet.nullMeasurableSet) hE_anti ⟨0, measure_ne_top _ _⟩
  have htend_E_real : Tendsto (fun m ↦ diskAreaMeasure.real (E m)) atTop (𝓝 0) := by
    change Tendsto (ENNReal.toReal ∘ (diskAreaMeasure ∘ E)) atTop (𝓝 (ENNReal.toReal 0))
    exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_E
  obtain ⟨m, hm_all⟩ := Metric.tendsto_atTop.mp htend_E_real (δ' / 8) (by positivity)
  have hm_lt : diskAreaMeasure.real (E m) < δ' / 8 := by
    have h := hm_all m le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h
  let η : ℝ := (2 * (m + 1 : ℝ))⁻¹
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hunif_K : TendstoUniformlyOn (g ∘ φ) g_inf atTop K :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp h_loc_unif K hK_sub
      (isCompact_closedBall 0 ρ)
  have hev_unif : ∀ᶠ k in atTop, ∀ z ∈ K, dist (g_inf z) (g (φ k) z) < η :=
    (Metric.tendstoUniformlyOn_iff.mp hunif_K) η hη_pos
  have htend_θ : Tendsto (fun k : ℕ ↦ θ (φ k)) atTop (𝓝 0) := by
    have hθ0 : Tendsto θ atTop (𝓝 0) := by
      have hshift : (fun n : ℕ ↦ (1 : ℝ) / ((n + 2 : ℕ) + 1 : ℝ)) = θ := by
        ext n; dsimp [θ]; push_cast; ring
      exact hshift ▸ (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 2)
    exact hθ0.comp hφ_mono.tendsto_atTop
  obtain ⟨k, hk_unif, hk_θ⟩ := (hev_unif.and (htend_θ.eventually (ge_mem_nhds hη_pos))).exists
  have hsub_cover :
      {z ∈ ball (0 : ℂ) 1 | ‖g (φ k) z‖ ≤ θ (φ k)} ⊆ E m ∪ (ball (0 : ℂ) 1 \ K) := by
    intro z ⟨hz1, hgk⟩
    by_cases hzK : z ∈ K
    · refine Or.inl ⟨hzK, ?_⟩
      have hd := hk_unif z hzK
      rw [dist_eq_norm] at hd
      calc
        ‖g_inf z‖ = ‖(g_inf z - g (φ k) z) + g (φ k) z‖ := by ring_nf
        _ ≤ ‖g_inf z - g (φ k) z‖ + ‖g (φ k) z‖ := norm_add_le _ _
        _ ≤ η + η := add_le_add hd.le (hgk.trans hk_θ)
        _ = 1 / (m + 1 : ℝ) := by dsimp [η]; field_simp; ring
    · exact Or.inr ⟨hz1, hzK⟩
  have hmeas_union :
      diskAreaMeasure.real {z ∈ ball (0 : ℂ) 1 | ‖g (φ k) z‖ ≤ θ (φ k)} ≤
        diskAreaMeasure.real (E m) + diskAreaMeasure.real (ball (0 : ℂ) 1 \ K) :=
    (measureReal_mono hsub_cover).trans (measureReal_union_le _ _)
  have hge := hg_sub_ge (φ k)
  linarith

end HarmonicZeroSetAndLueckingLevelSet

/-! ### 4. Equality and Sharpness Benchmarks -/

section SharpnessBenchmarks

/-- Constant functions achieve exact equality in the $p > 0$ Euclidean ball average, showing
that the constant `1` in `Complex.norm_rpow_le_ball_average_of_harmonicOnNhd` is sharp. -/
theorem norm_rpow_eq_ball_average_const (c a : ℂ) {r p : ℝ} (hr : 0 < r) :
    ‖c‖ ^ p = (volume.real (ball a r))⁻¹ * ∫ _z in ball a r, ‖c‖ ^ p := by
  rw [setIntegral_const, smul_eq_mul,
    inv_mul_cancel_left₀ (by rw [volume_real_ball_complex hr.le]; positivity)]

private lemma integrable_and_integral_one_sub_norm_sq :
    Integrable (fun z : ℂ ↦ ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ)‖) diskAreaMeasure ∧
      (∫ z : ℂ, ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ)‖ ∂diskAreaMeasure) = 1 / 2 := by
  let b : ℂ → ℂ := fun z ↦ ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)
  have hb_cont : Continuous b := by fun_prop
  have hb_int : Integrable (fun z ↦ ‖b z‖) diskAreaMeasure := by
    rw [integrable_diskAreaMeasure_iff]
    exact (hb_cont.norm.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℂ) 1)).mono_set ball_subset_closedBall
  refine ⟨hb_int, ?_⟩
  rw [integral_diskAreaMeasure_eq_integral_circleAverage_real hb_int]
  have havg : ∀ r ∈ Ioo (0 : ℝ) 1,
      2 * r * Real.circleAverage (fun z ↦ ‖b z‖) 0 r = 2 * r - 2 * r ^ 3 := by
    intro r ⟨hr0, hr1⟩
    have hcongr : EqOn (fun z ↦ ‖b z‖) (fun _ : ℂ ↦ 1 - r ^ 2) (sphere (0 : ℂ) |r|) := by
      intro z hz
      dsimp only [b]
      rw [mem_sphere_zero_iff_norm, abs_of_pos hr0] at hz
      rw [Complex.norm_real, Real.norm_eq_abs, hz, abs_of_nonneg (by nlinarith : 0 ≤ 1 - r ^ 2)]
    rw [Real.circleAverage_congr_sphere hcongr, Real.circleAverage_const]
    ring
  have hint1 : IntervalIntegrable (fun r : ℝ ↦ 2 * r) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hint3 : IntervalIntegrable (fun r : ℝ ↦ 2 * r ^ 3) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [setIntegral_congr_fun measurableSet_Ioo havg,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub hint1 hint3, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  norm_num

/-- There exists a smooth function `b : ℂ → ℂ` (`b z = 1 - ‖z‖ ^ 2`) with `‖b ·‖` integrable
against `Complex.diskAreaMeasure` that strictly violates the $p = 1$ unit-disc submean bound. -/
theorem exists_contDiff_gt_ball_diskAreaMeasure :
    ∃ b : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) b ∧ Integrable (fun z ↦ ‖b z‖) diskAreaMeasure ∧
      (∫ z, ‖b z‖ ∂diskAreaMeasure) < ‖b 0‖ := by
  let b : ℂ → ℂ := fun z ↦ ((1 - (z.re ^ 2 + z.im ^ 2) : ℝ) : ℂ)
  have hb_eq : b = fun z : ℂ ↦ ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    ext z
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    dsimp [b]
    congr 1
    ring
  have hb_smooth : ContDiff ℝ (⊤ : ℕ∞) b := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ ofRealCLM (1 - (reCLM z ^ 2 + imCLM z ^ 2)))
    fun_prop
  obtain ⟨hb_int, hb_val⟩ := integrable_and_integral_one_sub_norm_sq
  refine ⟨b, hb_smooth, hb_eq ▸ hb_int, ?_⟩
  have hb0 : ‖b 0‖ = 1 := by simp [b]
  rw [hb0, hb_eq, hb_val]
  norm_num

/-- The smooth radial bump `z ↦ ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)` is not harmonic on the open unit disc. -/
theorem not_harmonicOnNhd_one_sub_norm_sq :
    ¬ HarmonicOnNhd (fun z : ℂ ↦ ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) (ball (0 : ℂ) 1) := by
  intro hharm
  obtain ⟨hb_int, hb_val⟩ := integrable_and_integral_one_sub_norm_sq
  have hb_int1 : IntegrableOn (fun z : ℂ ↦ ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ)‖ ^ (1 : ℝ))
      (ball (0 : ℂ) 1) diskAreaMeasure := by simpa using hb_int.integrableOn
  have hle := norm_rpow_le_ball_diskAreaMeasure_of_harmonicOnNhd le_rfl zero_lt_one Subset.rfl
    hharm hb_int1
  rw [diskAreaMeasure_real_ball_of_subset zero_le_one Subset.rfl, one_pow, inv_one, one_mul,
    setIntegral_diskAreaMeasure_eq isOpen_ball.measurableSet, inter_self,
    ← integral_diskAreaMeasure_eq] at hle
  simp only [Real.rpow_one] at hle
  rw [hb_val] at hle
  norm_num at hle

/-- Without the uniform origin-to-$L^2$ ratio hypothesis, Luecking's superlevel-set lower bound
fails: for every `θ ∈ Set.Ioo (0 : ℝ) (1 / 2)`, there exists a harmonic function `h` in
$L^2(\mathbb{D}, \mathrm{d}A)$ with `h 0 = 1` whose `θ`-superlevel set has normalized area at
most `15 / 16`. -/
theorem exists_harmonicOnNhd_superlevel_diskAreaMeasure_le {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ h : ℂ → ℂ, HarmonicOnNhd h (ball (0 : ℂ) 1) ∧
      Integrable (fun z ↦ ‖h z‖ ^ 2) diskAreaMeasure ∧ h 0 = 1 ∧
      diskAreaMeasure.real {z ∈ ball (0 : ℂ) 1 | θ * ‖h 0‖ < ‖h z‖} ≤ 15 / 16 := by
  let c : ℝ := -4 * Real.log θ
  have hc_pos : 0 < c := by
    have hlog : Real.log θ < 0 := Real.log_neg hθ.1 (by linarith [hθ.2])
    dsimp [c]; linarith
  let h : ℂ → ℂ := fun z ↦ Complex.exp ((c : ℂ) * z)
  have hh_diff : Differentiable ℂ h := fun _ ↦ (differentiableAt_id.const_mul (c : ℂ)).cexp
  have hh_harm : HarmonicOnNhd h (ball (0 : ℂ) 1) :=
    differentiableOn_harmonicOnNhd isOpen_ball hh_diff.differentiableOn
  have hh_int : Integrable (fun z ↦ ‖h z‖ ^ 2) diskAreaMeasure := by
    rw [integrable_diskAreaMeasure_iff]
    exact ((hh_diff.continuous.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℂ) 1)).mono_set ball_subset_closedBall
  have hh0 : h 0 = 1 := by simp [h]
  refine ⟨h, hh_harm, hh_int, hh0, ?_⟩
  let Bsmall : Set ℂ := ball (-((1 / 2 : ℝ) : ℂ)) (1 / 4)
  have hB_sub : Bsmall ⊆ ball (0 : ℂ) 1 := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_ball_zero_iff]
    have hnorm_half : ‖(-((1 / 2 : ℝ) : ℂ))‖ = 1 / 2 := by simp
    calc
      ‖z‖ = ‖(z - (-((1 / 2 : ℝ) : ℂ))) + (-((1 / 2 : ℝ) : ℂ))‖ := by ring_nf
      _ ≤ ‖z - (-((1 / 2 : ℝ) : ℂ))‖ + ‖(-((1 / 2 : ℝ) : ℂ))‖ := norm_add_le _ _
      _ < 1 / 4 + 1 / 2 := by linarith
      _ < 1 := by norm_num
  have hsup_disj : {z ∈ ball (0 : ℂ) 1 | θ * ‖h 0‖ < ‖h z‖} ⊆ ball (0 : ℂ) 1 \ Bsmall := by
    intro z ⟨hz1, hz_gt⟩
    refine ⟨hz1, fun hzB ↦ ?_⟩
    rw [mem_ball, dist_eq_norm] at hzB
    have hre_sub : (z - (-((1 / 2 : ℝ) : ℂ))).re < 1 / 4 :=
      (Complex.re_le_norm _).trans_lt hzB
    have hre : z.re < -1 / 4 := by
      simp only [sub_neg_eq_add, add_re, ofReal_re] at hre_sub
      linarith
    have hmul : c * z.re ≤ Real.log θ := by
      have h1 : c * z.re ≤ c * (-1 / 4) := mul_le_mul_of_nonneg_left hre.le hc_pos.le
      have h2 : c * (-1 / 4) = Real.log θ := by dsimp [c]; ring
      linarith
    have hle_θ : ‖h z‖ ≤ θ := by
      have hnorm_h : ‖h z‖ = Real.exp (c * z.re) := by
        simp [h, Complex.norm_exp, mul_re, ofReal_re, ofReal_im]
      rw [hnorm_h]
      exact (Real.exp_le_exp.mpr hmul).trans_eq (Real.exp_log hθ.1)
    rw [hh0, norm_one, mul_one] at hz_gt
    linarith
  have hmeas_diff : diskAreaMeasure.real (ball (0 : ℂ) 1 \ Bsmall) = 15 / 16 := by
    rw [measureReal_sdiff hB_sub isOpen_ball.measurableSet,
      diskAreaMeasure_real_ball_of_subset zero_le_one Subset.rfl,
      diskAreaMeasure_real_ball_of_subset (by norm_num) hB_sub]
    norm_num
  exact (measureReal_mono hsup_disj).trans_eq hmeas_diff

end SharpnessBenchmarks

end Complex
