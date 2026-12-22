/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.BMOAFefferman
public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.Complex.DiskSpace.Dirichlet

import PaperLib.Analysis.CoronaCauchyBeltrami.PolarGreen
import PaperLib.Analysis.CoronaCauchyBeltrami.WolffGreen
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Complex.Conformal.Area

/-!
# Littlewood–Paley Formula and Dirichlet/BMOA Embeddings into Hardy Spaces

Establishes two core analytic results on `Complex.DiskHardySpace p` ($1 \le p < \infty$):

1. **Littlewood–Paley (Hardy–Stein) formula**: for any function `f : ℂ → ℂ` holomorphic on
   `Metric.ball (0 : ℂ) 1` and $1 \le p < \infty$, proves the quantitative radial identity on
   every concentric disc `Metric.ball (0 : ℂ) r` ($0 \le r < 1$) and the global equivalence
   `SatisfiesHardyBound p f ↔ Integrable (fun z ↦ ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 *
   Real.log (1 / ‖z‖)) diskAreaMeasure`, together with the norm formula
   `norm_rpow_eq_littlewoodPaley`.
2. **Continuous inclusions $D^2(\mathbb{D}) \hookrightarrow \mathrm{BMOA}(\mathbb{D})
   \hookrightarrow H^p(\mathbb{D})$**: proves Möbius invariance of the Dirichlet energy to embed
   `DiskDirichletSpace 2 →L[ℂ] DiskBMOASpace`, and uses the BMOA Carleson embedding with
   Littlewood–Paley induction $2k \to 2k + 2$ to construct `DiskBMOASpace.toDiskHardySpace p` and
   `DiskDirichletSpace.toHardySpace p` for all $1 \le p < \infty$.

## Main declarations

* `Complex.DiskHardySpace.integrableOn_littlewoodPaley_ball`,
  `Complex.DiskHardySpace.radialMean_eq_littlewoodPaley`,
  `Complex.DiskHardySpace.satisfiesHardyBound_iff_integrable_littlewoodPaley`,
  `Complex.DiskHardySpace.integrable_littlewoodPaley`,
  `Complex.DiskHardySpace.norm_rpow_eq_littlewoodPaley`:
  local and global Littlewood–Paley / Hardy–Stein identities and membership criterion.
* `Complex.DiskDirichletSpace.satisfiesBMOABound`, `Complex.DiskDirichletSpace.toBMOA`,
  `Complex.DiskDirichletSpace.norm_toBMOA_le`:
  continuous inclusion $D^2(\mathbb{D}) \hookrightarrow \mathrm{BMOA}(\mathbb{D})$.
* `Complex.bmoaEvenHardyConst`, `Complex.bmoaToHardyConst`,
  `Complex.DiskBMOASpace.satisfiesHardyBound`, `Complex.DiskBMOASpace.toDiskHardySpace`,
  `Complex.DiskBMOASpace.norm_toDiskHardySpace_le`, `Complex.DiskDirichletSpace.toHardySpace`,
  `Complex.DiskDirichletSpace.norm_toHardySpace_le`:
  continuous inclusions $\mathrm{BMOA}(\mathbb{D}) \hookrightarrow H^p(\mathbb{D})$ and
  $D^2(\mathbb{D}) \hookrightarrow H^p(\mathbb{D})$ for all $1 \le p < \infty$.

## References

* Maria Kourou, Eleftherios K. Theodosiadis, Konstantinos Zarvalis, *Eigenvalues for
  Infinitesimal Generators of Semigroups of Composition Operators*, arXiv:2508.00666 (2025)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Laplacian Real

namespace Complex

private lemma mul_circleChar_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    PolydiscHardyCore.norm_circleChar, mul_one]; exact hr1

private lemma circleAverage_eq_integral_circleChar {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℂ → E) (r : ℝ) :
    Real.circleAverage g 0 r =
      ∫ θ : AddCircle (1 : ℝ), g ((r : ℂ) * PolydiscHardyCore.circleChar θ)
        ∂PolydiscHardyCore.unitCircleMeasure := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  rw [PolydiscHardyCore.unitCircleMeasure_def,
    ← AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)]
  exact integral_congr_ae (Eventually.of_forall fun θ ↦ by
    dsimp only; rw [PolydiscHardyCore.circleChar_def, AddCircle.fourier_apply, one_zsmul, add_zero])

/-! ### 1. Polar Green Bridge and Littlewood–Paley / Hardy–Stein Formula -/

section LittlewoodPaley

private lemma radialMean_eq_integral_circPt (p : ℝ) (f : ℂ → ℂ) (r : ℝ) :
    DiskHardySpace.radialMean p f r = ∫ t in (0 : ℝ)..1, ‖f ((r : ℂ) * circPt t)‖ ^ p := by
  rw [DiskHardySpace.radialMean_eq_intervalIntegral]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun θ : ℝ ↦ ‖f ((r : ℂ) * Complex.exp (I * (θ : ℂ)))‖ ^ p)
    (a := (0 : ℝ)) (b := 1) Real.two_pi_pos.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
  rw [← hcomp]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    rw [circPt_def, mul_comm I ((2 * π * t : ℝ) : ℂ)]

private lemma real_circleAverage_eq_integral_diskAreaMeasure {v : ℂ → ℝ} {R : ℝ} (hR : 1 < R)
    (hv : ContDiffOn ℝ 2 v (ball (0 : ℂ) R)) :
    Real.circleAverage v 0 1 - v 0 =
      (1 / 2 : ℝ) * ∫ z in ball (0 : ℂ) 1, Δ v z * Real.log (1 / ‖z‖) ∂diskAreaMeasure := by
  have hgreen := integral_laplacian_mul_log_inv_eq hR hv
  rw [setIntegral_diskAreaMeasure_eq isOpen_ball.measurableSet, inter_self, smul_eq_mul]
  have hcongr : (∫ z in ball (0 : ℂ) 1, Δ v z * Real.log (1 / ‖z‖)) =
      (2 * π) * (Real.circleAverage v 0 1 - v 0) := by
    simpa only [smul_eq_mul, mul_comm (Real.log _)] using hgreen
  rw [hcongr]; field_simp [Real.pi_pos.ne']

private lemma setIntegral_ball_dilate_eq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (G : ℂ → ℝ) :
    (∫ w in ball (0 : ℂ) r, G w ∂diskAreaMeasure) =
      r ^ 2 * ∫ z in ball (0 : ℂ) 1, G ((r : ℂ) * z) ∂diskAreaMeasure := by
  let φ : ℂ → ℂ := fun z ↦ (r : ℂ) * z
  have hφ_diff : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ φ z := fun z _ ↦
    (differentiableAt_const (r : ℂ)).mul differentiableAt_id
  have hφ_inj : InjOn φ (ball (0 : ℂ) 1) := fun _ _ _ _ h ↦
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr0.ne') h
  have himg : φ '' ball (0 : ℂ) 1 = ball (0 : ℂ) r := by
    ext w; refine ⟨?_, fun hw ↦ ⟨(r⁻¹ : ℂ) * w, ?_, ?_⟩⟩
    · rintro ⟨z, hz, rfl⟩
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hr0).trans_eq (mul_one r)
    · rw [mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hw) (inv_pos.mpr hr0)).trans_eq
        (inv_mul_cancel₀ hr0.ne')
    · dsimp [φ]
      rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hr0.ne',
        Complex.ofReal_one, one_mul]
  have heq := TauCeti.integral_image_eq_integral_norm_deriv_sq_smul
    hφ_diff isOpen_ball.measurableSet hφ_inj G
  rw [himg] at heq
  have hderiv_norm : ∀ z : ℂ, ‖deriv φ z‖ ^ 2 = r ^ 2 := fun z ↦ by
    have hd : deriv φ z = (r : ℂ) := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id' z).const_mul (r : ℂ)).deriv
    rw [hd, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  rw [setIntegral_diskAreaMeasure_eq isOpen_ball.measurableSet,
    setIntegral_diskAreaMeasure_eq isOpen_ball.measurableSet,
    inter_eq_left.mpr (ball_subset_ball hr1.le), inter_self, smul_eq_mul, smul_eq_mul, heq,
    setIntegral_congr_fun isOpen_ball.measurableSet fun z _ ↦ by rw [hderiv_norm z, smul_eq_mul],
    integral_const_mul]; ring

private def epsApprox (f : ℂ → ℂ) (ε : ℝ) : ℂ → ℂ :=
  fun z ↦ (((‖f z‖ ^ 2 + ε) ^ (1 / 2 : ℝ) : ℝ) : ℂ)

private lemma norm_epsApprox_rpow (f : ℂ → ℂ) {ε : ℝ} (hε : 0 ≤ ε) (p : ℝ) (z : ℂ) :
    ‖epsApprox f ε z‖ ^ p = (‖f z‖ ^ 2 + ε) ^ (p / 2) := by
  have hnn : 0 ≤ ‖f z‖ ^ 2 + ε := by positivity
  simp only [epsApprox, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hnn _),
    ← Real.rpow_mul hnn, one_div_mul_eq_div]

private lemma rpow_sq_add_zero {x : ℝ} (hx : 0 ≤ x) (q : ℝ) : (x ^ 2 + 0) ^ (q / 2) = x ^ q := by
  rw [add_zero, ← Real.rpow_natCast, ← Real.rpow_mul hx]; congr 1; ring

private lemma log_div_norm_nonneg {r : ℝ} {w : ℂ} (hw : w ∈ ball (0 : ℂ) r) :
    0 ≤ Real.log (r / ‖w‖) := by
  rcases eq_or_lt_of_le (norm_nonneg w) with h0 | hwpos
  · simp [← h0]
  · exact Real.log_nonneg ((one_le_div hwpos).mpr (mem_ball_zero_iff.mp hw).le)

private lemma log_div_norm_le {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂) (w : ℂ) :
    Real.log (r₁ / ‖w‖) ≤ Real.log (r₂ / ‖w‖) := by
  rcases eq_or_lt_of_le (norm_nonneg w) with h0 | hwpos
  · simp [← h0]
  · exact Real.log_le_log (div_pos hr₁ hwpos) (div_le_div_of_nonneg_right h12 hwpos.le)

private lemma littlewoodPaley_nonneg {f : ℂ → ℂ} {p : ℝ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 ≤ ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (1 / ‖z‖) :=
  mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))
    (by simpa using log_div_norm_nonneg hz)

private lemma tendsto_log_div_norm {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 1)) (w : ℂ) :
    Tendsto (fun n ↦ Real.log (r n / ‖w‖)) atTop (𝓝 (Real.log (1 / ‖w‖))) := by
  rcases eq_or_lt_of_le (norm_nonneg w) with h0 | hwpos
  · simp [← h0]
  · exact (Real.continuousAt_log (div_pos one_pos hwpos).ne').tendsto.comp (hr.div_const ‖w‖)

private lemma measurable_log_div_norm (r : ℝ) : Measurable (fun w : ℂ ↦ Real.log (r / ‖w‖)) := by
  fun_prop

private lemma aestronglyMeasurable_littlewoodPaley {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (p r : ℝ) (hr1 : r ≤ 1) :
    AEStronglyMeasurable
      (fun w ↦ ‖f w‖ ^ (p - 2) * ‖deriv f w‖ ^ 2 * Real.log (r / ‖w‖))
      (diskAreaMeasure.restrict (ball (0 : ℂ) r)) := by
  have hf_m : AEMeasurable f (diskAreaMeasure.restrict (ball (0 : ℂ) r)) :=
    (hf.continuousOn.mono (ball_subset_ball hr1)).aemeasurable isOpen_ball.measurableSet
  have hdf_m : AEMeasurable (deriv f) (diskAreaMeasure.restrict (ball (0 : ℂ) r)) :=
    ((hf.analyticOnNhd isOpen_ball).deriv.continuousOn.mono
      (ball_subset_ball hr1)).aemeasurable isOpen_ball.measurableSet
  exact (((hf_m.norm.pow_const (p - 2)).mul (hdf_m.norm.pow_const 2)).mul
    (measurable_log_div_norm r).aemeasurable).aestronglyMeasurable

private lemma continuous_epsApprox_circPt {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {p r ε : ℝ} (hp : 0 ≤ p)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hε : 0 ≤ ε) :
    Continuous (fun t : ℝ ↦ ‖epsApprox f ε ((r : ℂ) * circPt t)‖ ^ p) := by
  have h1 : Continuous (fun t : ℝ ↦ ‖f ((r : ℂ) * circPt t)‖ ^ 2 + ε) :=
    ((hf.continuousOn.comp_continuous (continuous_const.mul continuous_circPt) fun t ↦ by
      change (r : ℂ) * circPt t ∈ ball (0 : ℂ) 1
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
        norm_circPt, mul_one]; exact hr1).norm.pow 2).add continuous_const
  exact (h1.rpow_const fun _ ↦ Or.inr (div_nonneg hp zero_le_two)).congr fun t ↦
    (norm_epsApprox_rpow f hε p _).symm

private lemma radial_eps_identity {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {p : ℝ} {r ε : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hε : 0 < ε) :
    DiskHardySpace.radialMean p (epsApprox f ε) r - (‖f 0‖ ^ 2 + ε) ^ (p / 2) =
      ∫ w in ball (0 : ℂ) r,
        p * (‖f w‖ ^ 2 + ε) ^ (p / 2 - 2) * ((p / 2) * ‖f w‖ ^ 2 + ε) *
          ‖deriv f w‖ ^ 2 * Real.log (r / ‖w‖) ∂diskAreaMeasure := by
  let q : ℂ → ℂ := fun z ↦ f ((r : ℂ) * z)
  have hR : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1
  have hq : DifferentiableOn ℂ q (ball (0 : ℂ) r⁻¹) := differentiableOn_dilate_inv hf hr0
  let v : ℂ → ℝ := fun z ↦ (‖q z‖ ^ 2 + ε) ^ (p / 2)
  have hv_eq : v = fun z ↦ (‖q z‖ ^ 2 + (Real.sqrt ε) ^ 2) ^ (p / 2) := by
    funext z; rw [Real.sq_sqrt hε.le]
  have hv_cd : ContDiffOn ℝ 2 v (ball (0 : ℂ) r⁻¹) :=
    hv_eq ▸ contDiffOn_norm_sq_add_rpow isOpen_ball hq (Real.sqrt_pos.mpr hε).ne' (p / 2)
  have hgreen := real_circleAverage_eq_integral_diskAreaMeasure hR hv_cd
  have havg_eq : Real.circleAverage v 0 1 = DiskHardySpace.radialMean p (epsApprox f ε) r := by
    rw [circleAverage_eq_integral_circleChar, DiskHardySpace.radialMean_def]
    exact integral_congr_ae (Eventually.of_forall fun θ ↦ by
      dsimp only [v, q]; rw [Complex.ofReal_one, one_mul, norm_epsApprox_rpow f hε.le p])
  rw [havg_eq, show v 0 = (‖f 0‖ ^ 2 + ε) ^ (p / 2) by simp [v, q]] at hgreen
  let G : ℂ → ℝ := fun w ↦
    p * (‖f w‖ ^ 2 + ε) ^ (p / 2 - 2) * ((p / 2) * ‖f w‖ ^ 2 + ε) *
      ‖deriv f w‖ ^ 2 * Real.log (r / ‖w‖)
  have hlap_eq : ∀ z ∈ ball (0 : ℂ) 1,
      (1 / 2 : ℝ) * (Δ v z * Real.log (1 / ‖z‖)) = r ^ 2 * G ((r : ℂ) * z) := fun z hz ↦ by
    have hlap := congrFun (congrArg Δ hv_eq) z
    rw [laplacian_norm_sq_add_rpow isOpen_ball hq (Real.sqrt_pos.mpr hε).ne' (p / 2)
      (ball_subset_ball hR.le hz), Real.sq_sqrt hε.le] at hlap
    have hmem : (r : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hr0).trans (by linarith : r * 1 < 1)
    have hder : ‖deriv q z‖ ^ 2 = r ^ 2 * ‖deriv f ((r : ℂ) * z)‖ ^ 2 := by
      rw [deriv_dilate_apply hf hmem, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        mul_pow]
    have hlog : Real.log (1 / ‖z‖) = Real.log (r / ‖(r : ℂ) * z‖) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hzpos
      · simp [← h0]
      · congr 1; field_simp [hr0.ne', hzpos.ne']
    dsimp only [G]; rw [hlap, hder, hlog]; ring
  rw [hgreen, ← integral_const_mul, setIntegral_congr_fun isOpen_ball.measurableSet hlap_eq,
    integral_const_mul, ← setIntegral_ball_dilate_eq hr0 hr1 G]

private lemma ae_ne_zero_of_exists_ne_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hne : ∃ z₀ ∈ ball (0 : ℂ) 1, f z₀ ≠ 0) :
    ∀ᵐ z ∂diskAreaMeasure, f z ≠ 0 := by
  rcases hne with ⟨z₀, hz₀, hfz₀⟩
  have han : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) := hf.analyticOnNhd isOpen_ball
  let Z : Set ℂ := {z ∈ ball (0 : ℂ) 1 | f z = 0}
  have hdisc : IsDiscrete Z := isDiscrete_iff_nhdsNE.mpr fun z hz ↦ by
    rcases (han z hz.1).eventually_eq_zero_or_eventually_ne_zero with hev | hev
    · exact False.elim (hfz₀ (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_ball hz.1 hev hz₀))
    · rw [← disjoint_iff, disjoint_principal_right]; exact hev.mono fun w hw hwZ ↦ hw hwZ.2
  have hmeas0 : diskAreaMeasure Z = 0 := by
    rw [diskAreaMeasure_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply' isOpen_ball.measurableSet,
      measure_mono_null inter_subset_left
        (((HereditarilyLindelofSpace.isLindelof Z).countable_of_isDiscrete hdisc).measure_zero _),
      mul_zero]
  filter_upwards [ae_mem_ball_diskAreaMeasure, compl_mem_ae_iff.mpr hmeas0] with z hzB hzZ hfz
  exact hzZ ⟨hzB, hfz⟩

private lemma integrableOn_log_div_norm_ball {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IntegrableOn (fun w : ℂ ↦ Real.log (r / ‖w‖)) (ball (0 : ℂ) r) diskAreaMeasure := by
  let φ : ℂ → ℂ := fun w ↦ ((r⁻¹ : ℝ) : ℂ) * w
  have hφ_diff : ∀ w ∈ ball (0 : ℂ) r, DifferentiableAt ℂ φ w := fun _ _ ↦
    (differentiableAt_const _).mul differentiableAt_id
  have hφ_inj : InjOn φ (ball (0 : ℂ) r) := fun _ _ _ _ h ↦
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (inv_pos.mpr hr0).ne') h
  have himg : φ '' ball (0 : ℂ) r = ball (0 : ℂ) 1 := by
    ext z; refine ⟨?_, fun hz ↦ ⟨(r : ℂ) * z, ?_, ?_⟩⟩
    · rintro ⟨w, hw, rfl⟩
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hr0).le]
      exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hw) (inv_pos.mpr hr0)).trans_eq
        (inv_mul_cancel₀ hr0.ne')
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hr0).trans_eq (mul_one r)
    · dsimp [φ]; rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hr0.ne',
        Complex.ofReal_one, one_mul]
  have hvol : IntegrableOn (fun z : ℂ ↦ Real.log (1 / ‖z‖)) (φ '' ball (0 : ℂ) r) volume :=
    himg ▸ integrableOn_log_inv_norm_ball
  rw [TauCeti.integrableOn_image_iff_integrableOn_norm_deriv_sq_smul
    hφ_diff isOpen_ball.measurableSet hφ_inj] at hvol
  have hcongr : IntegrableOn (fun w : ℂ ↦ Real.log (r / ‖w‖)) (ball (0 : ℂ) r) volume := by
    refine Integrable.congr (hvol.const_mul (r ^ 2))
      (ae_restrict_of_forall_mem isOpen_ball.measurableSet fun w _ ↦ ?_)
    have hd : deriv φ w = ((r⁻¹ : ℝ) : ℂ) := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id' w).const_mul ((r⁻¹ : ℝ) : ℂ)).deriv
    dsimp only; rw [hd, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hr0).le,
      smul_eq_mul, inv_pow, ← mul_assoc, mul_inv_cancel₀ (sq_pos_of_pos hr0).ne', one_mul]
    rcases eq_or_lt_of_le (norm_nonneg w) with h0 | hwpos
    · simp [φ, ← h0]
    · congr 1; dsimp [φ]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hr0).le]
      field_simp [hr0.ne', hwpos.ne']
  rw [IntegrableOn, diskAreaMeasure_def, Measure.restrict_smul,
    Measure.restrict_restrict isOpen_ball.measurableSet,
    inter_eq_left.mpr (ball_subset_ball hr1.le)]
  exact hcongr.smul_measure ENNReal.ofReal_ne_top

private lemma integrableOn_log_div_norm_mul_of_continuousOn {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {h : ℂ → ℝ} (hh : ContinuousOn h (closedBall (0 : ℂ) r)) :
    IntegrableOn (fun w ↦ h w * Real.log (r / ‖w‖)) (ball (0 : ℂ) r) diskAreaMeasure := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hh
  refine ((integrableOn_log_div_norm_ball hr0 hr1).const_mul (max M 0)).mono'
    (((hh.mono ball_subset_closedBall).aestronglyMeasurable isOpen_ball.measurableSet).mul
      (measurable_log_div_norm r).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with w hw
  have hlog := log_div_norm_nonneg hw
  rw [norm_mul, Real.norm_of_nonneg hlog]
  exact mul_le_mul_of_nonneg_right ((hM w (ball_subset_closedBall hw)).trans (le_max_left M 0)) hlog

private lemma eps_integrand_le_of_lt_two {x d p ε L : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    (hε : 0 < ε) (hx : 0 < x) (hL : 0 ≤ L) :
    p * (x ^ 2 + ε) ^ (p / 2 - 2) * ((p / 2) * x ^ 2 + ε) * d ^ 2 * L ≤
      p * x ^ (p - 2) * d ^ 2 * L := by
  have hbase : 0 < x ^ 2 + ε := by positivity
  have hpow_split : (x ^ 2 + ε) ^ (p / 2 - 2) * (x ^ 2 + ε) = (x ^ 2 + ε) ^ ((p - 2) / 2) := by
    rw [← Real.rpow_add_one hbase.ne']; congr 1; ring
  have hpow_le : (x ^ 2 + ε) ^ ((p - 2) / 2) ≤ x ^ (p - 2) := by
    rw [← rpow_sq_add_zero hx.le (p - 2)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by linarith : x ^ 2 + 0 ≤ x ^ 2 + ε) (by linarith)
  calc p * (x ^ 2 + ε) ^ (p / 2 - 2) * ((p / 2) * x ^ 2 + ε) * d ^ 2 * L
      ≤ p * (x ^ 2 + ε) ^ (p / 2 - 2) * (x ^ 2 + ε) * d ^ 2 * L := by
          gcongr; nlinarith [sq_nonneg x]
    _ = p * (x ^ 2 + ε) ^ ((p - 2) / 2) * d ^ 2 * L := by rw [← hpow_split]; ring
    _ ≤ p * x ^ (p - 2) * d ^ 2 * L := by gcongr

private lemma deriv_eq_zero_of_forall_ball {f : ℂ → ℂ} (hzero : ∀ w ∈ ball (0 : ℂ) 1, f w = 0)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : deriv f w = 0 := by
  have hev : f =ᶠ[𝓝 w] (fun _ ↦ (0 : ℂ)) :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) fun z hz ↦ hzero z hz
  rw [hev.deriv_eq, deriv_const]

private lemma integrableOn_littlewoodPaley_aux {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {p : ℝ} (hp : 1 ≤ p)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IntegrableOn
      (fun w ↦ ‖f w‖ ^ (p - 2) * ‖deriv f w‖ ^ 2 * Real.log (r / ‖w‖))
      (ball (0 : ℂ) r) diskAreaMeasure := by
  by_cases hzero : ∀ w ∈ ball (0 : ℂ) 1, f w = 0
  · refine Integrable.congr (integrableOn_zero (μ := diskAreaMeasure) (s := ball (0 : ℂ) r))
      (ae_restrict_of_forall_mem isOpen_ball.measurableSet fun w hw ↦ ?_)
    simp [deriv_eq_zero_of_forall_ball hzero (ball_subset_ball hr1.le hw)]
  · push Not at hzero
    have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
    rcases le_or_gt 2 p with hp2 | hp2
    · exact integrableOn_log_div_norm_mul_of_continuousOn hr0 hr1
        (((hf.continuousOn.mono (closedBall_subset_ball hr1)).norm.rpow_const
          (fun _ _ ↦ Or.inr (sub_nonneg.mpr hp2))).mul
          (((hf.analyticOnNhd isOpen_ball).deriv.continuousOn.mono
            (closedBall_subset_ball hr1)).norm.pow 2))
    · have hmeas := aestronglyMeasurable_littlewoodPaley hf p r hr1.le
      have hae_ne : ∀ᵐ w ∂(diskAreaMeasure.restrict (ball (0 : ℂ) r)), f w ≠ 0 :=
        ae_restrict_of_ae (ae_ne_zero_of_exists_ne_zero hf hzero)
      let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
      have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
      have hε_le1 : ∀ n, ε n ≤ 1 := fun n ↦ div_le_one_of_le₀ (by linarith) (by positivity)
      have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      let g : ℕ → ℂ → ℝ≥0∞ := fun n w ↦
        ENNReal.ofReal ((‖f w‖ ^ 2 + ε n) ^ ((p - 2) / 2) * ‖deriv f w‖ ^ 2 * Real.log (r / ‖w‖))
      have hg_meas : ∀ n, AEMeasurable (g n) (diskAreaMeasure.restrict (ball (0 : ℂ) r)) :=
        fun n ↦ by
          have hf_m := (hf.continuousOn.mono (ball_subset_ball hr1.le)).aemeasurable
            (μ := diskAreaMeasure) isOpen_ball.measurableSet
          have hdf_m := ((hf.analyticOnNhd isOpen_ball).deriv.continuousOn.mono
            (ball_subset_ball hr1.le)).aemeasurable (μ := diskAreaMeasure) isOpen_ball.measurableSet
          exact ENNReal.measurable_ofReal.comp_aemeasurable
            (((((hf_m.norm.pow_const 2).add_const (ε n)).pow_const ((p - 2) / 2)).mul
              (hdf_m.norm.pow_const 2)).mul (measurable_log_div_norm r).aemeasurable)
      have hg_mono : ∀ᵐ w ∂(diskAreaMeasure.restrict (ball (0 : ℂ) r)),
          Monotone (fun n ↦ g n w) := by
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with w hw m n hmn
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (log_div_norm_nonneg hw))
        have hε_mn : ε n ≤ ε m := one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hmn 1)
        exact Real.rpow_le_rpow_of_nonpos (add_pos_of_nonneg_of_pos (sq_nonneg _) (hε_pos n))
          (by linarith : ‖f w‖ ^ 2 + ε n ≤ ‖f w‖ ^ 2 + ε m) (by linarith)
      have hg_lim : ∀ᵐ w ∂(diskAreaMeasure.restrict (ball (0 : ℂ) r)),
          Tendsto (fun n ↦ g n w) atTop
            (𝓝 (ENNReal.ofReal (‖f w‖ ^ (p - 2) * ‖deriv f w‖ ^ 2 * Real.log (r / ‖w‖)))) := by
        filter_upwards [hae_ne] with w hfw
        have hfw_pos : 0 < ‖f w‖ := norm_pos_iff.mpr hfw
        have hpow_lim : Tendsto (fun n ↦ (‖f w‖ ^ 2 + ε n) ^ ((p - 2) / 2)) atTop
            (𝓝 (‖f w‖ ^ (p - 2))) := by
          rw [← rpow_sq_add_zero hfw_pos.le (p - 2)]
          exact ((Real.continuousAt_rpow_const (‖f w‖ ^ 2 + 0) ((p - 2) / 2)
            (Or.inl (by positivity))).tendsto).comp (tendsto_const_nhds.add hε_lim)
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((hpow_lim.mul_const _).mul_const _)
      let M₁ : ℝ := DiskHardySpace.radialMean p (epsApprox f 1) r
      have hlint_bd : ∀ n,
          (∫⁻ w in ball (0 : ℂ) r, g n w ∂diskAreaMeasure) ≤ ENNReal.ofReal ((2 / p) * M₁) :=
        fun n ↦ by
          have hid := radial_eps_identity (p := p) hf hr0 hr1 (hε_pos n)
          have hf_cl : ContinuousOn (fun w ↦ ‖f w‖ ^ 2) (closedBall (0 : ℂ) r) :=
            (hf.continuousOn.mono (closedBall_subset_ball hr1)).norm.pow 2
          have hdf_cl : ContinuousOn (fun w ↦ ‖deriv f w‖ ^ 2) (closedBall (0 : ℂ) r) :=
            ((hf.analyticOnNhd isOpen_ball).deriv.continuousOn.mono
              (closedBall_subset_ball hr1)).norm.pow 2
          have hcont_rhs : ContinuousOn
              (fun w ↦ p * (‖f w‖ ^ 2 + ε n) ^ (p / 2 - 2) * ((p / 2) * ‖f w‖ ^ 2 + ε n) *
                ‖deriv f w‖ ^ 2) (closedBall (0 : ℂ) r) :=
            (((continuousOn_const.mul ((hf_cl.add continuousOn_const).rpow_const
              fun _ _ ↦ Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) (hε_pos n)).ne')).mul
              ((hf_cl.const_mul (p / 2)).add continuousOn_const)).mul hdf_cl)
          have hcont_lhs : ContinuousOn
              (fun w ↦ (‖f w‖ ^ 2 + ε n) ^ ((p - 2) / 2) * ‖deriv f w‖ ^ 2)
              (closedBall (0 : ℂ) r) :=
            ((hf_cl.add continuousOn_const).rpow_const
              fun _ _ ↦ Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) (hε_pos n)).ne').mul hdf_cl
          have hint_rhs := integrableOn_log_div_norm_mul_of_continuousOn hr0 hr1 hcont_rhs
          have hint_lhs := integrableOn_log_div_norm_mul_of_continuousOn hr0 hr1 hcont_lhs
          have hmono_int : (∫ w in ball (0 : ℂ) r,
                (‖f w‖ ^ 2 + ε n) ^ ((p - 2) / 2) * ‖deriv f w‖ ^ 2 * Real.log (r / ‖w‖)
                ∂diskAreaMeasure) ≤
              (2 / p) * ∫ w in ball (0 : ℂ) r,
                p * (‖f w‖ ^ 2 + ε n) ^ (p / 2 - 2) * ((p / 2) * ‖f w‖ ^ 2 + ε n) *
                  ‖deriv f w‖ ^ 2 * Real.log (r / ‖w‖) ∂diskAreaMeasure := by
            rw [← integral_const_mul]
            refine setIntegral_mono_on hint_lhs (hint_rhs.const_mul (2 / p))
              isOpen_ball.measurableSet fun w hw ↦ ?_
            have hbase : 0 < ‖f w‖ ^ 2 + ε n := add_pos_of_nonneg_of_pos (sq_nonneg _) (hε_pos n)
            have hpow_split : (‖f w‖ ^ 2 + ε n) ^ ((p - 2) / 2) =
                (‖f w‖ ^ 2 + ε n) ^ (p / 2 - 2) * (‖f w‖ ^ 2 + ε n) := by
              rw [← Real.rpow_add_one hbase.ne']; congr 1; ring
            have hineq : (‖f w‖ ^ 2 + ε n) ≤ 2 * ((p / 2) * ‖f w‖ ^ 2 + ε n) := by
              nlinarith [sq_nonneg ‖f w‖, hε_pos n]
            have hlog := log_div_norm_nonneg hw
            calc (‖f w‖ ^ 2 + ε n) ^ ((p - 2) / 2) * ‖deriv f w‖ ^ 2 * Real.log (r / ‖w‖)
                = (‖f w‖ ^ 2 + ε n) ^ (p / 2 - 2) * (‖f w‖ ^ 2 + ε n) *
                    ‖deriv f w‖ ^ 2 * Real.log (r / ‖w‖) := by rw [hpow_split]
              _ ≤ (‖f w‖ ^ 2 + ε n) ^ (p / 2 - 2) * (2 * ((p / 2) * ‖f w‖ ^ 2 + ε n)) *
                    ‖deriv f w‖ ^ 2 * Real.log (r / ‖w‖) := by gcongr
              _ = (2 / p) * (p * (‖f w‖ ^ 2 + ε n) ^ (p / 2 - 2) *
                    ((p / 2) * ‖f w‖ ^ 2 + ε n) * ‖deriv f w‖ ^ 2 * Real.log (r / ‖w‖)) := by
                  field_simp [hp0.ne']
          have hmean_le : DiskHardySpace.radialMean p (epsApprox f (ε n)) r ≤ M₁ := by
            dsimp only [M₁]; rw [radialMean_eq_integral_circPt, radialMean_eq_integral_circPt]
            have hc1 := continuous_epsApprox_circPt hf hp0.le hr0.le hr1 (hε_pos n).le
            have hc2 := continuous_epsApprox_circPt hf hp0.le hr0.le hr1 zero_le_one
            refine intervalIntegral.integral_mono_on zero_le_one
              (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1) fun t _ ↦ ?_
            rw [norm_epsApprox_rpow f (hε_pos n).le p, norm_epsApprox_rpow f zero_le_one p]
            exact Real.rpow_le_rpow (by positivity) (by linarith [hε_le1 n]) (by positivity)
          have h0_nn : 0 ≤ (‖f 0‖ ^ 2 + ε n) ^ (p / 2) :=
            Real.rpow_nonneg (add_nonneg (sq_nonneg _) (hε_pos n).le) _
          have hint_le : (∫ w in ball (0 : ℂ) r,
                (‖f w‖ ^ 2 + ε n) ^ ((p - 2) / 2) * ‖deriv f w‖ ^ 2 * Real.log (r / ‖w‖)
                ∂diskAreaMeasure) ≤ (2 / p) * M₁ := by
            rw [← hid] at hmono_int
            exact hmono_int.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          have hlint_eq := ofReal_integral_eq_lintegral_ofReal hint_lhs
            (ae_restrict_of_forall_mem isOpen_ball.measurableSet fun w hw ↦
              mul_nonneg (mul_nonneg (Real.rpow_nonneg
                (add_nonneg (sq_nonneg _) (hε_pos n).le) _) (sq_nonneg _))
                (log_div_norm_nonneg hw))
          dsimp only [g]; rw [← hlint_eq]; exact ENNReal.ofReal_le_ofReal hint_le
      have hlint_lt : (∫⁻ w in ball (0 : ℂ) r,
          ENNReal.ofReal (‖f w‖ ^ (p - 2) * ‖deriv f w‖ ^ 2 * Real.log (r / ‖w‖))
          ∂diskAreaMeasure) < ∞ :=
        (le_of_tendsto (lintegral_tendsto_of_tendsto_of_monotone hg_meas hg_mono hg_lim)
          (Eventually.of_forall hlint_bd)).trans_lt ENNReal.ofReal_lt_top
      refine ⟨hmeas, (lintegral_congr_ae (ae_restrict_of_forall_mem isOpen_ball.measurableSet
        fun w hw ↦ Real.eNorm_of_nonneg (mul_nonneg (mul_nonneg
          (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))
          (log_div_norm_nonneg hw)))).trans_lt hlint_lt⟩

namespace DiskHardySpace

/-- Local integrability of the Littlewood–Paley integrand on `ball (0 : ℂ) r` for `r ∈ [0, 1)`. -/
theorem integrableOn_littlewoodPaley_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {p : ℝ} (hp : 1 ≤ p)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IntegrableOn
      (fun w ↦ ‖f w‖ ^ (p - 2) * ‖deriv f w‖ ^ 2 * Real.log (r / ‖w‖))
      (ball (0 : ℂ) r) diskAreaMeasure := by
  rcases eq_or_lt_of_le hr0 with rfl | hr0'
  · simp
  · exact integrableOn_littlewoodPaley_aux hf hp hr0' hr1

private lemma radialMean_epsApprox_tendsto {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {p r : ℝ} (hp0 : 0 < p) (hr0 : 0 ≤ r)
    (hr1 : r < 1) {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_le1 : ∀ n, ε n ≤ 1)
    (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n ↦ radialMean p (epsApprox f (ε n)) r - (‖f 0‖ ^ 2 + ε n) ^ (p / 2))
      atTop (𝓝 (radialMean p f r - ‖f 0‖ ^ p)) := by
  have hm_lim : Tendsto (fun n ↦ radialMean p (epsApprox f (ε n)) r) atTop
      (𝓝 (radialMean p f r)) := by
    simp_rw [radialMean_eq_integral_circPt]
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
      (hf.continuousOn.mono (closedBall_subset_ball hr1))
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (max M 0 ^ 2 + 1) ^ (p / 2))
      (Eventually.of_forall fun n ↦
        (continuous_epsApprox_circPt hf hp0.le hr0 hr1 (hε_pos n).le).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun t _ ↦ by
        rw [norm_epsApprox_rpow f (hε_pos n).le p,
          Real.norm_of_nonneg (Real.rpow_nonneg (add_nonneg (sq_nonneg _) (hε_pos n).le) _)]
        have hmem : (r : ℂ) * circPt t ∈ closedBall (0 : ℂ) r := by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
            norm_circPt, mul_one]
        exact Real.rpow_le_rpow (add_nonneg (sq_nonneg _) (hε_pos n).le)
          (add_le_add
            (pow_le_pow_left₀ (norm_nonneg _) ((hM _ hmem).trans (le_max_left M 0)) 2)
            (hε_le1 n)) (by positivity))
      intervalIntegrable_const
      (Eventually.of_forall fun t _ ↦ by
        simp_rw [fun n ↦ norm_epsApprox_rpow f (hε_pos n).le p]
        rw [← rpow_sq_add_zero (norm_nonneg (f ((r : ℂ) * circPt t))) p]
        exact ((Real.continuous_rpow_const (by positivity : 0 ≤ p / 2)).tendsto _).comp
          (tendsto_const_nhds.add hε_lim))
  have h0_lim : Tendsto (fun n ↦ (‖f 0‖ ^ 2 + ε n) ^ (p / 2)) atTop (𝓝 (‖f 0‖ ^ p)) := by
    rw [← rpow_sq_add_zero (norm_nonneg (f 0)) p]
    exact ((Real.continuous_rpow_const (by positivity : 0 ≤ p / 2)).tendsto _).comp
      (tendsto_const_nhds.add hε_lim)
  exact hm_lim.sub h0_lim

/-- **Quantitative radial Littlewood–Paley (Hardy–Stein) identity**:
for `f : ℂ → ℂ` holomorphic on `Metric.ball (0 : ℂ) 1`, `1 ≤ p`, and `r ∈ Set.Ico (0 : ℝ) 1`,
`radialMean p f r` equals `‖f 0‖ ^ p + (p ^ 2 / 2)` times the logarithmic area integral over
`Metric.ball (0 : ℂ) r`. -/
theorem radialMean_eq_littlewoodPaley {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {p : ℝ} (hp : 1 ≤ p)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    radialMean p f r = ‖f 0‖ ^ p + (p ^ 2 / 2) *
      ∫ w in ball (0 : ℂ) r,
        ‖f w‖ ^ (p - 2) * ‖deriv f w‖ ^ 2 * Real.log (r / ‖w‖) ∂diskAreaMeasure := by
  rcases eq_or_lt_of_le hr0 with rfl | hr0'
  · simp [radialMean_eq_integral_circPt]
  · by_cases hzero : ∀ w ∈ ball (0 : ℂ) 1, f w = 0
    · have hf0 : f 0 = 0 := hzero 0 (mem_ball_self zero_lt_one)
      have hlhs : radialMean p f r = 0 := by
        rw [radialMean_eq_integral_circPt]
        have hcongr : ∫ t in (0 : ℝ)..1, ‖f ((r : ℂ) * circPt t)‖ ^ p =
            ∫ _ in (0 : ℝ)..1, (0 : ℝ) := intervalIntegral.integral_congr fun t _ ↦ by
          have hm : (r : ℂ) * circPt t ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
              norm_circPt, mul_one]; exact hr1
          rw [hzero _ hm, norm_zero, Real.zero_rpow (by linarith)]
        rw [hcongr, intervalIntegral.integral_zero]
      have hrhs : ∫ w in ball (0 : ℂ) r,
          ‖f w‖ ^ (p - 2) * ‖deriv f w‖ ^ 2 * Real.log (r / ‖w‖) ∂diskAreaMeasure = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦ by
          simp [deriv_eq_zero_of_forall_ball hzero (ball_subset_ball hr1.le hw)]
      rw [hlhs, hf0, hrhs, norm_zero, Real.zero_rpow (by linarith)]; ring
    · push Not at hzero
      have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
      have hae_ne : ∀ᵐ w ∂(diskAreaMeasure.restrict (ball (0 : ℂ) r)), f w ≠ 0 :=
        ae_restrict_of_ae (ae_ne_zero_of_exists_ne_zero hf hzero)
      let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
      have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
      have hε_le1 : ∀ n, ε n ≤ 1 := fun n ↦ div_le_one_of_le₀ (by linarith) (by positivity)
      have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hlhs_lim := radialMean_epsApprox_tendsto hf hp0 hr0 hr1 hε_pos hε_le1 hε_lim
      have hint_lp := integrableOn_littlewoodPaley_aux hf hp hr0' hr1
      let F : ℕ → ℂ → ℝ := fun n w ↦
        p * (‖f w‖ ^ 2 + ε n) ^ (p / 2 - 2) * ((p / 2) * ‖f w‖ ^ 2 + ε n) *
          ‖deriv f w‖ ^ 2 * Real.log (r / ‖w‖)
      have hF_meas : ∀ n, AEStronglyMeasurable (F n)
          (diskAreaMeasure.restrict (ball (0 : ℂ) r)) := fun n ↦ by
        have hf_m := (hf.continuousOn.mono (ball_subset_ball hr1.le)).aemeasurable
          (μ := diskAreaMeasure) isOpen_ball.measurableSet
        have hdf_m := ((hf.analyticOnNhd isOpen_ball).deriv.continuousOn.mono
          (ball_subset_ball hr1.le)).aemeasurable (μ := diskAreaMeasure) isOpen_ball.measurableSet
        exact (((((hf_m.norm.pow_const 2).add_const (ε n)).pow_const (p / 2 - 2) |>.const_mul p).mul
          (((hf_m.norm.pow_const 2).const_mul (p / 2)).add_const (ε n)) |>.mul
          (hdf_m.norm.pow_const 2)).mul
          (measurable_log_div_norm r).aemeasurable).aestronglyMeasurable
      have hF_lim : ∀ᵐ w ∂(diskAreaMeasure.restrict (ball (0 : ℂ) r)),
          Tendsto (fun n ↦ F n w) atTop
            (𝓝 ((p ^ 2 / 2) * (‖f w‖ ^ (p - 2) * ‖deriv f w‖ ^ 2 * Real.log (r / ‖w‖)))) := by
        filter_upwards [hae_ne] with w hfw
        have hfw_pos : 0 < ‖f w‖ := norm_pos_iff.mpr hfw
        have hpow_lim : Tendsto (fun n ↦ (‖f w‖ ^ 2 + ε n) ^ (p / 2 - 2)) atTop
            (𝓝 (‖f w‖ ^ (p - 4))) := by
          have heq : (‖f w‖ ^ 2 + 0) ^ (p / 2 - 2) = ‖f w‖ ^ (p - 4) := by
            rw [← rpow_sq_add_zero hfw_pos.le (p - 4)]; congr 1; ring
          rw [← heq]
          exact ((Real.continuousAt_rpow_const (‖f w‖ ^ 2 + 0) (p / 2 - 2)
            (Or.inl (by positivity))).tendsto).comp (tendsto_const_nhds.add hε_lim)
        have hlin_lim : Tendsto (fun n ↦ (p / 2) * ‖f w‖ ^ 2 + ε n) atTop
            (𝓝 ((p / 2) * ‖f w‖ ^ 2)) := by simpa using tendsto_const_nhds.add hε_lim
        have hlim := Tendsto.mul_const (Real.log (r / ‖w‖))
          (Tendsto.mul_const (‖deriv f w‖ ^ 2) ((hpow_lim.const_mul p).mul hlin_lim))
        have hpow_eq : ‖f w‖ ^ (p - 4) * ‖f w‖ ^ 2 = ‖f w‖ ^ (p - 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hfw_pos]; congr 1; ring
        have hval : p * ‖f w‖ ^ (p - 4) * ((p / 2) * ‖f w‖ ^ 2) * ‖deriv f w‖ ^ 2 *
            Real.log (r / ‖w‖) =
            (p ^ 2 / 2) * (‖f w‖ ^ (p - 2) * ‖deriv f w‖ ^ 2 * Real.log (r / ‖w‖)) := by
          rw [show p * ‖f w‖ ^ (p - 4) * ((p / 2) * ‖f w‖ ^ 2) =
            (p ^ 2 / 2) * (‖f w‖ ^ (p - 4) * ‖f w‖ ^ 2) by ring, hpow_eq]; ring
        rwa [← hval]
      have hrhs_lim : Tendsto
          (fun n ↦ ∫ w in ball (0 : ℂ) r, F n w ∂diskAreaMeasure) atTop
          (𝓝 ((p ^ 2 / 2) * ∫ w in ball (0 : ℂ) r,
            ‖f w‖ ^ (p - 2) * ‖deriv f w‖ ^ 2 * Real.log (r / ‖w‖) ∂diskAreaMeasure)) := by
        rw [← integral_const_mul]
        rcases le_or_gt 2 p with hp2 | hp2
        · obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
            (hf.continuousOn.mono (closedBall_subset_ball hr1))
          have hbound_int := integrableOn_log_div_norm_mul_of_continuousOn hr0' hr1
            (continuousOn_const.mul (((hf.analyticOnNhd isOpen_ball).deriv.continuousOn.mono
              (closedBall_subset_ball hr1)).norm.pow 2) : ContinuousOn
              (fun w ↦ ((p ^ 2 / 2) * (max M 0 ^ 2 + 1) ^ ((p - 2) / 2)) * ‖deriv f w‖ ^ 2)
              (closedBall (0 : ℂ) r))
          refine tendsto_integral_of_dominated_convergence _ hF_meas hbound_int
            (fun n ↦ ?_) hF_lim
          filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with w hw
          have hlog := log_div_norm_nonneg hw
          have hnn : 0 ≤ F n w := mul_nonneg (mul_nonneg (mul_nonneg
            (mul_nonneg hp0.le (Real.rpow_nonneg (by positivity) _))
            (by positivity)) (sq_nonneg _)) hlog
          rw [Real.norm_of_nonneg hnn]; dsimp only [F]
          have hlin : (p / 2) * ‖f w‖ ^ 2 + ε n ≤ (p / 2) * (‖f w‖ ^ 2 + ε n) := by
            nlinarith [hε_pos n]
          have hbase : 0 < ‖f w‖ ^ 2 + ε n := by positivity
          have hpow_split : (‖f w‖ ^ 2 + ε n) ^ (p / 2 - 2) * (‖f w‖ ^ 2 + ε n) =
              (‖f w‖ ^ 2 + ε n) ^ ((p - 2) / 2) := by
            rw [← Real.rpow_add_one hbase.ne']; congr 1; ring
          have hpow_le : (‖f w‖ ^ 2 + ε n) ^ ((p - 2) / 2) ≤
              (max M 0 ^ 2 + 1) ^ ((p - 2) / 2) :=
            Real.rpow_le_rpow (by positivity)
              (add_le_add (pow_le_pow_left₀ (norm_nonneg _)
                ((hM w (ball_subset_closedBall hw)).trans (le_max_left M 0)) 2) (hε_le1 n))
              (by linarith)
          calc p * (‖f w‖ ^ 2 + ε n) ^ (p / 2 - 2) * ((p / 2) * ‖f w‖ ^ 2 + ε n) *
                ‖deriv f w‖ ^ 2 * Real.log (r / ‖w‖)
              ≤ p * (‖f w‖ ^ 2 + ε n) ^ (p / 2 - 2) * ((p / 2) * (‖f w‖ ^ 2 + ε n)) *
                  ‖deriv f w‖ ^ 2 * Real.log (r / ‖w‖) := by gcongr
            _ = (p ^ 2 / 2) * (‖f w‖ ^ 2 + ε n) ^ ((p - 2) / 2) *
                  ‖deriv f w‖ ^ 2 * Real.log (r / ‖w‖) := by rw [← hpow_split]; ring
            _ ≤ ((p ^ 2 / 2) * (max M 0 ^ 2 + 1) ^ ((p - 2) / 2)) *
                  ‖deriv f w‖ ^ 2 * Real.log (r / ‖w‖) := by gcongr
        · refine tendsto_integral_of_dominated_convergence
            (fun w ↦ p * (‖f w‖ ^ (p - 2) * ‖deriv f w‖ ^ 2 * Real.log (r / ‖w‖)))
            hF_meas (hint_lp.const_mul p) (fun n ↦ ?_) hF_lim
          filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hae_ne] with w hw hfw
          have hlog := log_div_norm_nonneg hw
          have hnn : 0 ≤ F n w := mul_nonneg (mul_nonneg (mul_nonneg
            (mul_nonneg hp0.le (Real.rpow_nonneg (by positivity) _))
            (by positivity)) (sq_nonneg _)) hlog
          rw [Real.norm_of_nonneg hnn]
          exact (eps_integrand_le_of_lt_two hp0 hp2 (hε_pos n) (norm_pos_iff.mpr hfw) hlog).trans_eq
            (by ring)
      have heq_sub := tendsto_nhds_unique
        (hlhs_lim.congr fun n ↦ radial_eps_identity hf hr0' hr1 (hε_pos n)) hrhs_lim
      linarith

end DiskHardySpace

private lemma integrable_littlewoodPaley_of_satisfiesHardyBound {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {p : ℝ} (hp : 1 ≤ p)
    (hbound : DiskHardySpace.SatisfiesHardyBound p f) :
    Integrable (fun z ↦ ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (1 / ‖z‖))
      diskAreaMeasure := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rcases (DiskHardySpace.satisfiesHardyBound_iff p f).mp hbound with ⟨M, hM⟩
  let F : ℂ → ℝ := fun z ↦ ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (1 / ‖z‖)
  have hF_meas : AEStronglyMeasurable F diskAreaMeasure := by
    rw [← Measure.restrict_eq_self_of_ae_mem ae_mem_ball_diskAreaMeasure]
    exact aestronglyMeasurable_littlewoodPaley hf p 1 le_rfl
  let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hr_pos : ∀ n, 0 < r n := fun n ↦ by
    have : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    dsimp [r]; linarith
  have hr_lt1 : ∀ n, r n < 1 := fun n ↦ by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    dsimp [r]; linarith
  have hr_mono : Monotone r := fun m n hmn ↦
    sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 2)) 1
  have hr_lim : Tendsto r atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
      refine ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
      dsimp only [Function.comp_apply]; push_cast; ring
    simpa [r] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  let g : ℕ → ℂ → ℝ≥0∞ := fun n z ↦
    (ball (0 : ℂ) (r n)).indicator
      (fun w ↦ ENNReal.ofReal (‖f w‖ ^ (p - 2) * ‖deriv f w‖ ^ 2 * Real.log (r n / ‖w‖))) z
  have hg_meas : ∀ n, AEMeasurable (g n) diskAreaMeasure := fun n ↦ by
    refine AEMeasurable.indicator ?_ isOpen_ball.measurableSet
    have hf_m : AEMeasurable f diskAreaMeasure := by
      rw [← Measure.restrict_eq_self_of_ae_mem ae_mem_ball_diskAreaMeasure]
      exact hf.continuousOn.aemeasurable isOpen_ball.measurableSet
    have hdf_m : AEMeasurable (deriv f) diskAreaMeasure := by
      rw [← Measure.restrict_eq_self_of_ae_mem ae_mem_ball_diskAreaMeasure]
      exact (hf.analyticOnNhd isOpen_ball).deriv.continuousOn.aemeasurable isOpen_ball.measurableSet
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      (((hf_m.norm.pow_const (p - 2)).mul (hdf_m.norm.pow_const 2)).mul
        (measurable_log_div_norm (r n)).aemeasurable)
  have hg_mono : ∀ᵐ z ∂diskAreaMeasure, Monotone (fun n ↦ g n z) := by
    filter_upwards [ae_mem_ball_diskAreaMeasure] with z _ m n hmn
    dsimp only [g]
    by_cases hzm : z ∈ ball (0 : ℂ) (r m)
    · rw [indicator_of_mem hzm, indicator_of_mem (ball_subset_ball (hr_mono hmn) hzm)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (log_div_norm_le (hr_pos m) (hr_mono hmn) z)
        (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)))
    · rw [indicator_of_notMem hzm]; exact bot_le
  have hg_lim : ∀ᵐ z ∂diskAreaMeasure,
      Tendsto (fun n ↦ g n z) atTop (𝓝 (ENNReal.ofReal (F z))) := by
    filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
    obtain ⟨N, hN⟩ :=
      (hr_lim.eventually (Ioi_mem_nhds (mem_ball_zero_iff.mp hz))).exists_forall_of_atTop
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_log_div_norm hr_lim z).const_mul _)).congr'
      (eventually_atTop.mpr ⟨N, fun n hn ↦
        (indicator_of_mem (mem_ball_zero_iff.mpr (hN n hn)) _).symm⟩)
  have hlint_bd : ∀ n, (∫⁻ z, g n z ∂diskAreaMeasure) ≤
      ENNReal.ofReal ((2 / p ^ 2) * (M - ‖f 0‖ ^ p)) := fun n ↦ by
    rw [lintegral_indicator isOpen_ball.measurableSet]
    have hint_n := DiskHardySpace.integrableOn_littlewoodPaley_ball hf hp (hr_pos n).le (hr_lt1 n)
    have hMn := (DiskHardySpace.radialMean_eq_littlewoodPaley hf hp (hr_pos n).le (hr_lt1 n)).symm
      ▸ hM (r n) ⟨(hr_pos n).le, hr_lt1 n⟩
    let I_n : ℝ := ∫ w in ball (0 : ℂ) (r n),
      ‖f w‖ ^ (p - 2) * ‖deriv f w‖ ^ 2 * Real.log (r n / ‖w‖) ∂diskAreaMeasure
    have hle_M : I_n ≤ (2 / p ^ 2) * (M - ‖f 0‖ ^ p) :=
      (show I_n = (2 / p ^ 2) * ((p ^ 2 / 2) * I_n) by field_simp [hp0.ne']).trans_le
        (mul_le_mul_of_nonneg_left (by change ‖f 0‖ ^ p + (p ^ 2 / 2) * I_n ≤ M at hMn; linarith)
          (by positivity))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n
      (ae_restrict_of_forall_mem isOpen_ball.measurableSet fun w hw ↦
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))
          (log_div_norm_nonneg hw))]
    exact ENNReal.ofReal_le_ofReal hle_M
  refine ⟨hF_meas, (lintegral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦
    Real.eNorm_of_nonneg (littlewoodPaley_nonneg hz))).trans_lt
    ((le_of_tendsto (lintegral_tendsto_of_tendsto_of_monotone hg_meas hg_mono hg_lim)
      (Eventually.of_forall hlint_bd)).trans_lt ENNReal.ofReal_lt_top)⟩

namespace DiskHardySpace

/-- **Littlewood–Paley (Hardy–Stein) formula**: for `f : ℂ → ℂ` holomorphic on
`Metric.ball (0 : ℂ) 1` and `1 ≤ p`, `SatisfiesHardyBound p f` holds if and only if
`z ↦ ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (1 / ‖z‖)` is integrable against
`Complex.diskAreaMeasure`. -/
theorem satisfiesHardyBound_iff_integrable_littlewoodPaley {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {p : ℝ} (hp : 1 ≤ p) :
    SatisfiesHardyBound p f ↔
      Integrable (fun z ↦ ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (1 / ‖z‖))
        diskAreaMeasure := by
  refine ⟨integrable_littlewoodPaley_of_satisfiesHardyBound hf hp, fun hF_int ↦ ?_⟩
  rw [satisfiesHardyBound_iff]
  refine ⟨‖f 0‖ ^ p + (p ^ 2 / 2) *
      ∫ z, ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (1 / ‖z‖) ∂diskAreaMeasure,
    fun r hr ↦ ?_⟩
  rw [radialMean_eq_littlewoodPaley hf hp hr.1 hr.2]
  gcongr
  rcases eq_or_lt_of_le hr.1 with rfl | hr0'
  · rw [ball_zero, Measure.restrict_empty, integral_zero_measure]
    exact integral_nonneg_of_ae (ae_mem_ball_diskAreaMeasure.mono fun _ ↦ littlewoodPaley_nonneg)
  · have hint_r := integrableOn_littlewoodPaley_ball hf hp hr.1 hr.2
    rw [← integral_indicator isOpen_ball.measurableSet]
    refine integral_mono_ae (hint_r.integrable_indicator isOpen_ball.measurableSet) hF_int ?_
    filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
    by_cases hzr : z ∈ ball (0 : ℂ) r
    · rw [indicator_of_mem hzr]
      exact mul_le_mul_of_nonneg_left (log_div_norm_le hr0' hr.2.le z)
        (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))
    · rw [indicator_of_notMem hzr]; exact littlewoodPaley_nonneg hz

/-- Every `f : DiskHardySpace p` (`1 ≤ p`) has integrable Littlewood–Paley integrand against
`Complex.diskAreaMeasure`. -/
theorem integrable_littlewoodPaley {p : ℝ} [Fact (1 ≤ p)] (f : DiskHardySpace p) :
    Integrable (fun z ↦ ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (1 / ‖z‖))
      diskAreaMeasure :=
  (satisfiesHardyBound_iff_integrable_littlewoodPaley f.differentiableOn Fact.out).mp
    ((satisfiesHardyBound_iff p f).mpr ⟨‖f‖ ^ p, fun _ hr ↦ radialMean_le_norm_rpow f hr⟩)

/-- **Global Littlewood–Paley norm identity** in `DiskHardySpace p` (`1 ≤ p`):
`‖f‖ ^ p` equals `‖f 0‖ ^ p + (p ^ 2 / 2)` times the logarithmic area integral over
`Complex.diskAreaMeasure`. -/
theorem norm_rpow_eq_littlewoodPaley {p : ℝ} [Fact (1 ≤ p)] (f : DiskHardySpace p) :
    ‖f‖ ^ p = ‖f 0‖ ^ p + (p ^ 2 / 2) *
      ∫ z, ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (1 / ‖z‖) ∂diskAreaMeasure := by
  have hp : (1 : ℝ) ≤ p := Fact.out
  let F : ℂ → ℝ := fun z ↦ ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (1 / ‖z‖)
  have hF_int := integrable_littlewoodPaley f
  have hlim_int : Tendsto (fun r : ℝ ↦
      ∫ w in ball (0 : ℂ) r,
        ‖f w‖ ^ (p - 2) * ‖deriv f w‖ ^ 2 * Real.log (r / ‖w‖) ∂diskAreaMeasure)
      (𝓝[<] (1 : ℝ)) (𝓝 (∫ z, F z ∂diskAreaMeasure)) := by
    have hcongr : (fun r : ℝ ↦ ∫ w in ball (0 : ℂ) r,
        ‖f w‖ ^ (p - 2) * ‖deriv f w‖ ^ 2 * Real.log (r / ‖w‖) ∂diskAreaMeasure) =ᶠ[𝓝[<] (1 : ℝ)]
        fun r : ℝ ↦ ∫ z, (ball (0 : ℂ) r).indicator
          (fun w ↦ ‖f w‖ ^ (p - 2) * ‖deriv f w‖ ^ 2 * Real.log (r / ‖w‖)) z
          ∂diskAreaMeasure := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r _
      rw [integral_indicator isOpen_ball.measurableSet]
    refine (tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖F z‖)
      ?_ ?_ hF_int.norm ?_).congr' hcongr.symm
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      exact ((integrableOn_littlewoodPaley_ball f.differentiableOn hp hr0.le
        hr1).integrable_indicator isOpen_ball.measurableSet).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
      by_cases hzr : z ∈ ball (0 : ℂ) r
      · rw [indicator_of_mem hzr]
        have hnn : 0 ≤ ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (r / ‖z‖) :=
          mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))
            (log_div_norm_nonneg hzr)
        rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (littlewoodPaley_nonneg hz)]
        exact mul_le_mul_of_nonneg_left (log_div_norm_le hr0 hr1.le z)
          (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))
      · rw [indicator_of_notMem hzr, norm_zero]; exact norm_nonneg _
    · filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
      refine Tendsto.congr' (by
        filter_upwards [Ioo_mem_nhdsLT (mem_ball_zero_iff.mp hz)] with r ⟨hr0, _⟩
        exact (indicator_of_mem (mem_ball_zero_iff.mpr hr0) _).symm) ?_
      rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hzpos
      · simp [F, ← h0]
      · exact ((Real.continuousAt_log (div_pos one_pos hzpos).ne').tendsto.comp
          ((continuous_id.tendsto 1).mono_left nhdsWithin_le_nhds |>.div_const ‖z‖)).const_mul _
  refine tendsto_nhds_unique (tendsto_radialMean f)
    ((tendsto_const_nhds.add (hlim_int.const_mul _)).congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  exact (radialMean_eq_littlewoodPaley f.differentiableOn hp hr0.le hr1).symm

end DiskHardySpace

end LittlewoodPaley

/-! ### 2. Continuous Inclusions $D^2 \hookrightarrow \mathrm{BMOA} \hookrightarrow H^p$ -/

section DirichletBMOAEmbeddings

private lemma hardyTwoNorm_le_norm_bergman_deriv {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) (hh0 : h 0 = 0)
    (hm : MemLp (deriv h) (ENNReal.ofReal 2) diskAreaMeasure) :
    BddAbove (range fun r : Set.Ico (0 : ℝ) 1 ↦ radialL2MeanSq h r.val) ∧
      hardyTwoNorm h ≤
        ‖DiskBergmanSpace.mkOfDifferentiableOn 2 (deriv h) (hh.deriv isOpen_ball) hm‖ := by
  let g : DiskBergmanSpace 2 :=
    DiskBergmanSpace.mkOfDifferentiableOn 2 (deriv h) (hh.deriv isOpen_ball) hm
  let b : ℕ → ℂ := fun n ↦ iteratedDeriv n h 0 / (n.factorial : ℂ)
  have hb0 : b 0 = 0 := by simp [b, hh0]
  have hcoeff : ∀ n : ℕ, DiskBergmanSpace.taylorCoeffCLM 2 n g = (n + 1 : ℂ) * b (n + 1) :=
    fun n ↦ by
      have hev : (g : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] deriv h :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
          fun z hz ↦ DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz
      rw [DiskBergmanSpace.taylorCoeffCLM_apply, hev.iteratedDeriv_eq n, ← iteratedDeriv_succ']
      dsimp only [b]; rw [Nat.factorial_succ]; push_cast
      have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      field_simp [hfac, hn1]
  have hsum_N : ∀ N : ℕ, ∑ n ∈ Finset.range N, ‖b (n + 1)‖ ^ 2 ≤ ‖g‖ ^ 2 := fun N ↦ by
    have h1 : ∑ n ∈ Finset.range N, ‖b (n + 1)‖ ^ 2 ≤
        ∑ n ∈ Finset.range N, ‖DiskBergmanSpace.taylorCoeffCLM 2 n g‖ ^ 2 / (n + 1 : ℝ) :=
      Finset.sum_le_sum fun n _ ↦ by
        rw [hcoeff n, norm_mul, mul_pow, show ‖((n + 1 : ℂ))‖ = (n + 1 : ℝ) from by
          rw [show ((n + 1 : ℂ)) = (((n + 1 : ℝ) : ℂ)) by push_cast; rfl,
            Complex.norm_of_nonneg (by positivity)], le_div_iff₀ (by positivity)]
        have hn_ge : (1 : ℝ) ≤ n + 1 := by linarith
        nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : (n + 1 : ℝ) ≤ (n + 1) * (n + 1))
          (sq_nonneg ‖b (n + 1)‖)]
    have h2 : ∑ n ∈ Finset.range N, ‖DiskBergmanSpace.taylorCoeffCLM 2 n g‖ ^ 2 / (n + 1 : ℝ) =
        ∫ r in Ioo (0 : ℝ) 1, ∑ n ∈ Finset.range N,
          ‖DiskBergmanSpace.taylorCoeffCLM 2 n g‖ ^ 2 * (2 * r ^ (2 * n + 1)) := by
      rw [integral_finsetSum (Finset.range N) fun n _ ↦
        (by fun_prop : Continuous fun r : ℝ ↦
          ‖DiskBergmanSpace.taylorCoeffCLM 2 n g‖ ^ 2 *
            (2 * r ^ (2 * n + 1))).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_pow, one_pow, zero_pow (by positivity), sub_zero]
      push_cast; field_simp; ring
    have h3 : (∫ r in Ioo (0 : ℝ) 1, ∑ n ∈ Finset.range N,
          ‖DiskBergmanSpace.taylorCoeffCLM 2 n g‖ ^ 2 * (2 * r ^ (2 * n + 1))) ≤ ‖g‖ ^ 2 := by
      rw [show ‖g‖ ^ 2 = ∫ r in Ioo (0 : ℝ) 1, 2 * r * Real.circleAverage (fun z ↦ ‖g z‖ ^ 2) 0 r by
        simpa [Real.rpow_two] using (DiskBergmanSpace.norm_rpow_eq_integral g).trans
          (integral_diskAreaMeasure_eq_integral_circleAverage_real g.integrable_norm_rpow)]
      refine setIntegral_mono_on
        ((by fun_prop : Continuous fun r : ℝ ↦ ∑ n ∈ Finset.range N,
          ‖DiskBergmanSpace.taylorCoeffCLM 2 n g‖ ^ 2 *
            (2 * r ^ (2 * n + 1))).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (integrableOn_radial_circleAverage (by simpa [Real.rpow_two] using g.integrable_norm_rpow))
        measurableSet_Ioo fun r ⟨hr0, hr1⟩ ↦ ?_
      have havg_eq : Real.circleAverage (fun z ↦ ‖g z‖ ^ 2) 0 r = radialL2MeanSq g r := by
        rw [circleAverage_eq_integral_circleChar, radialL2MeanSq_def,
          PolydiscHardyCore.unitCircleMeasure_def]; rfl
      rw [havg_eq, radialL2MeanSq_eq_tsum_taylor g.differentiableOn hr0.le hr1]
      let R : ℝ := (r + 1) / 2
      have hR_pos : 0 < R := by dsimp [R]; linarith
      have hR_lt : R < 1 := by dsimp [R]; linarith
      obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn
        (g.continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hR_lt)))
      have hdiff_R : DiffContOnCl ℂ (g : ℂ → ℂ) (ball (0 : ℂ) R) :=
        ⟨g.differentiableOn.mono (ball_subset_ball hR_lt.le),
          g.continuousOn.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hR_lt))⟩
      have hsum_g : Summable
          (fun n : ℕ ↦ ‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖ ^ 2 * r ^ (2 * n)) := by
        refine ((summable_geometric_of_lt_one (sq_nonneg (r / R)) (by
          rw [sq_lt_one_iff₀ (div_nonneg hr0.le hR_pos.le)]
          exact (div_lt_one hR_pos).mpr (by dsimp [R]; linarith))).mul_left
            (max M 0 ^ 2)).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
        have hcau := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR_pos hdiff_R
          fun w hw ↦ (hM w hw).trans (le_max_left M 0)
        have hbd : ‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖ ≤ max M 0 / R ^ n := by
          rw [norm_div, Complex.norm_natCast, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))]
          exact hcau.trans_eq (by rw [div_mul_eq_mul_div, mul_comm])
        calc ‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖ ^ 2 * r ^ (2 * n)
            ≤ (max M 0 / R ^ n) ^ 2 * r ^ (2 * n) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hbd 2)
                (pow_nonneg hr0.le _)
          _ = max M 0 ^ 2 * ((r / R) ^ 2) ^ n := by dsimp [R]; ring
      have htsum_ge : ∑ n ∈ Finset.range N,
            ‖DiskBergmanSpace.taylorCoeffCLM 2 n g‖ ^ 2 * r ^ (2 * n) ≤
          ∑' n : ℕ, ‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖ ^ 2 * r ^ (2 * n) := by
        have hcongr : ∑ n ∈ Finset.range N,
              ‖DiskBergmanSpace.taylorCoeffCLM 2 n g‖ ^ 2 * r ^ (2 * n) =
            ∑ n ∈ Finset.range N,
              ‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖ ^ 2 * r ^ (2 * n) :=
          Finset.sum_congr rfl fun n _ ↦ by
            rw [DiskBergmanSpace.taylorCoeffCLM_apply, div_eq_inv_mul]
        rw [hcongr]
        exact hsum_g.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
      rw [show (∑ n ∈ Finset.range N,
            ‖DiskBergmanSpace.taylorCoeffCLM 2 n g‖ ^ 2 * (2 * r ^ (2 * n + 1))) =
          (2 * r) * ∑ n ∈ Finset.range N,
            ‖DiskBergmanSpace.taylorCoeffCLM 2 n g‖ ^ 2 * r ^ (2 * n) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring]
      exact mul_le_mul_of_nonneg_left htsum_ge (by linarith)
    exact h1.trans (h2.trans_le h3)
  have hsum_all : ∀ M : ℕ, ∑ n ∈ Finset.range M, ‖b n‖ ^ 2 ≤ ‖g‖ ^ 2 := fun M ↦ by
    have hle : ∑ n ∈ Finset.range M, ‖b n‖ ^ 2 ≤ ∑ n ∈ Finset.range (M + 1), ‖b n‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ M))
        fun _ _ _ ↦ sq_nonneg _
    rw [Finset.sum_range_succ' (fun n ↦ ‖b n‖ ^ 2) M, hb0, norm_zero, zero_pow two_ne_zero,
      add_zero] at hle
    exact hle.trans (hsum_N M)
  have hsum_b : Summable (fun n : ℕ ↦ ‖b n‖ ^ 2) :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) fun u ↦
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_range_sup_succ u)
        fun _ _ _ ↦ sq_nonneg _).trans (hsum_all _)
  refine ⟨(bddAbove_radialL2MeanSq_iff_summable_taylor hh).mpr hsum_b, ?_⟩
  rw [hardyTwoNorm_eq_sqrt_tsum_taylor hh hsum_b]
  calc (∑' n : ℕ, ‖b n‖ ^ 2) ^ (1 / 2 : ℝ)
      ≤ (‖g‖ ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (tsum_nonneg fun _ ↦ sq_nonneg _)
          (hsum_b.tsum_le_of_sum_le fun u ↦
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_range_sup_succ u)
              fun _ _ _ ↦ sq_nonneg _).trans (hsum_all _)) (by positivity)
    _ = ‖g‖ := by rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg g)]; norm_num

private lemma mobius_pullback_hardyTwoNorm_le (f : DiskDirichletSpace 2)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    BddAbove (range fun r : Set.Ico (0 : ℝ) 1 ↦
      radialL2MeanSq (fun z ↦ f (mobiusInvolution a z) - f a) r.val) ∧
      hardyTwoNorm (fun z ↦ f (mobiusInvolution a z) - f a) ≤ ‖f.derivBergman‖ := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  let φ : ℂ → ℂ := mobiusInvolution a
  have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) := differentiableOn_mobiusInvolution ha1
  have hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := mapsTo_mobiusInvolution_ball ha
  have hφ_bij : BijOn φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    ⟨hφ_maps, fun z₁ hz₁ z₂ hz₂ h ↦ by
      have := congrArg φ h; dsimp only [φ] at this
      rwa [mobiusInvolution_involutive ha1 (mem_ball_zero_iff.mp hz₁).le,
        mobiusInvolution_involutive ha1 (mem_ball_zero_iff.mp hz₂).le] at this,
      fun w hw ↦ ⟨φ w, hφ_maps hw, mobiusInvolution_involutive ha1 (mem_ball_zero_iff.mp hw).le⟩⟩
  let h : ℂ → ℂ := fun z ↦ f (φ z) - f a
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) :=
    (f.differentiableOn.comp hφ_diff hφ_maps).sub (differentiableOn_const _)
  have hderiv_eq : ∀ z ∈ ball (0 : ℂ) 1,
      deriv h z = f.derivBergman (φ z) * deriv φ z := fun z hz ↦ by
    have hf_at : HasDerivAt f (f.derivBergman (φ z)) (φ z) :=
      f.deriv_eq_derivBergman (hφ_maps hz) ▸
        (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hφ_maps hz))).hasDerivAt
    exact ((hf_at.comp z (hφ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).sub_const
      (f a)).deriv
  have hint_sq : Integrable (fun z ↦ ‖deriv h z‖ ^ 2) diskAreaMeasure :=
    (integrable_norm_rpow_mul_norm_deriv_sq_of_injOn (p := 2) hφ_diff hφ_maps hφ_bij.injOn
      f.derivBergman.integrable_norm_rpow).congr (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ by
        dsimp only; rw [hderiv_eq z hz, norm_mul, mul_pow, Real.rpow_two])
  have hm : MemLp (deriv h) (ENNReal.ofReal 2) diskAreaMeasure := by
    have hmeas := aestronglyMeasurable_diskAreaMeasure_of_continuousOn
      ((hh_diff.analyticOnNhd isOpen_ball).deriv.continuousOn)
    rw [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num, ← memLp_norm_iff hmeas]
    exact (memLp_two_iff_integrable_sq hmeas.norm).mpr (by simpa using hint_sq)
  obtain ⟨hbdd, hle⟩ := hardyTwoNorm_le_norm_bergman_deriv hh_diff (by simp [h, φ]) hm
  refine ⟨hbdd, hle.trans ?_⟩
  let g : DiskBergmanSpace 2 :=
    DiskBergmanSpace.mkOfDifferentiableOn 2 (deriv h) (hh_diff.deriv isOpen_ball) hm
  have hpow : ‖g‖ ^ (2 : ℝ) ≤ ‖f.derivBergman‖ ^ (2 : ℝ) := by
    have h1 : ∫ z, ‖g z‖ ^ (2 : ℝ) ∂diskAreaMeasure =
        ∫ z, ‖f.derivBergman (φ z)‖ ^ (2 : ℝ) * ‖deriv φ z‖ ^ 2 ∂diskAreaMeasure :=
      integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ by
        dsimp only [g]
        rw [DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz, hderiv_eq z hz,
          norm_mul, ← Real.rpow_two, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
          Real.rpow_two ‖deriv φ z‖])
    rw [DiskBergmanSpace.norm_rpow_eq_integral g,
      DiskBergmanSpace.norm_rpow_eq_integral f.derivBergman, h1,
      integral_norm_rpow_mul_norm_deriv_sq_eq_of_bijOn hφ_diff hφ_bij]
  exact (Real.rpow_le_rpow_iff (norm_nonneg g) (norm_nonneg f.derivBergman) (by norm_num)).mp hpow

namespace DiskDirichletSpace

/-- Every element of `DiskDirichletSpace 2` satisfies `SatisfiesBMOABound`. -/
theorem satisfiesBMOABound (f : DiskDirichletSpace 2) : SatisfiesBMOABound f := by
  rw [satisfiesBMOABound_iff]
  refine ⟨f.differentiableOn, fun a ha ↦ (mobius_pullback_hardyTwoNorm_le f ha).1,
    ‖f.derivBergman‖, ?_⟩
  rintro _ ⟨⟨a, ha⟩, rfl⟩; exact (mobius_pullback_hardyTwoNorm_le f ha).2

/-- Continuous inclusion `DiskDirichletSpace 2 →L[ℂ] DiskBMOASpace`
($D^2(\mathbb{D}) \hookrightarrow \mathrm{BMOA}(\mathbb{D})$). -/
noncomputable def toBMOA : DiskDirichletSpace 2 →L[ℂ] DiskBMOASpace :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ DiskBMOASpace.mkOfDifferentiableOn f (satisfiesBMOABound f)
      map_add' := fun f g ↦ DiskBMOASpace.ext_ball fun z hz ↦ by simp [hz]
      map_smul' := fun c f ↦ DiskBMOASpace.ext_ball fun z hz ↦ by simp [hz] }
    (Real.sqrt 2)
    (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      let F : DiskBMOASpace := DiskBMOASpace.mkOfDifferentiableOn f (satisfiesBMOABound f)
      have h0 : ‖F 0‖ = ‖f 0‖ := by
        dsimp only [F]
        rw [DiskBMOASpace.mkOfDifferentiableOn_apply_of_mem _ (mem_ball_self zero_lt_one)]
      have hs : F.bmoaSeminorm ≤ ‖f.derivBergman‖ := DiskBMOASpace.bmoaSeminorm_le fun a ha ↦ by
        have hcongr : EqOn (fun z ↦ F (mobiusInvolution a z) - F a)
            (fun z ↦ f (mobiusInvolution a z) - f a) (ball (0 : ℂ) 1) := fun z hz ↦ by
          dsimp only [F]
          have hmz := mapsTo_mobiusInvolution_ball ha hz
          rw [DiskBMOASpace.mkOfDifferentiableOn_apply_of_mem _ hmz,
            DiskBMOASpace.mkOfDifferentiableOn_apply_of_mem _ ha]
        rw [hardyTwoNorm_congr_ball hcongr]
        exact (mobius_pullback_hardyTwoNorm_le f ha).2
      have hsq : (‖f 0‖ + ‖f.derivBergman‖) ^ (2 : ℝ) ≤ (Real.sqrt 2 * ‖f‖) ^ (2 : ℝ) := by
        have hfn' : ‖f‖ ^ 2 = ‖f 0‖ ^ 2 + ‖f.derivBergman‖ ^ 2 := by simpa using norm_rpow_eq f
        norm_cast; rw [mul_pow, Real.sq_sqrt zero_le_two, hfn']
        nlinarith [sq_nonneg (‖f 0‖ - ‖f.derivBergman‖)]
      have hle := (Real.rpow_le_rpow_iff (by positivity) (by positivity)
        (by norm_num : (0 : ℝ) < 2)).mp hsq
      rw [DiskBMOASpace.norm_eq_norm_zero_add_bmoaSeminorm, h0]; linarith)

/-- Definitional expansion of `DiskDirichletSpace.toBMOA`. -/
theorem toBMOA_def (f : DiskDirichletSpace 2) :
    toBMOA f = DiskBMOASpace.mkOfDifferentiableOn f (satisfiesBMOABound f) := by rfl

@[simp, grind =]
theorem toBMOA_apply_of_mem (f : DiskDirichletSpace 2) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    toBMOA f z = f z := by
  rw [toBMOA_def]; exact DiskBMOASpace.mkOfDifferentiableOn_apply_of_mem _ hz

/-- Outside `ball 0 1`, `toBMOA f` vanishes. -/
@[grind =]
theorem toBMOA_apply_of_notMem (f : DiskDirichletSpace 2) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    toBMOA f z = 0 := by
  rw [toBMOA_def]; exact DiskBMOASpace.mkOfDifferentiableOn_apply_of_notMem _ hz

/-- Operator-norm bound `‖toBMOA f‖ ≤ √2 * ‖f‖`. -/
theorem norm_toBMOA_le (f : DiskDirichletSpace 2) : ‖toBMOA f‖ ≤ Real.sqrt 2 * ‖f‖ :=
  (toBMOA.le_opNorm f).trans (mul_le_mul_of_nonneg_right
    (LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg 2) _) (norm_nonneg f))

end DiskDirichletSpace

/-- Recursive constant bounding the even-exponent Hardy norm of a `DiskBMOASpace` function. -/
def bmoaEvenHardyConst : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
      (1 + ((2 * ((k : ℝ) + 2)) ^ 2 / (2 * π)) * bmoaCarlesonConst *
        (bmoaEvenHardyConst k) ^ (2 * (k + 1))) ^ (1 / (2 * ((k : ℝ) + 2)))

private lemma bmoaEvenHardyConst_nonneg (k : ℕ) : 0 ≤ bmoaEvenHardyConst k := by
  induction k with
  | zero => simp [bmoaEvenHardyConst]
  | succ k _ =>
    rw [bmoaEvenHardyConst]
    have hbc : 0 ≤ bmoaCarlesonConst := bmoaCarlesonConst_pos.le
    exact Real.rpow_nonneg (by positivity) _

private lemma radialMean_even_le_of_bmoa (k : ℕ) (f : DiskBMOASpace)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    DiskHardySpace.radialMean (2 * (k + 1) : ℕ) f r ≤
      (bmoaEvenHardyConst k * ‖f‖) ^ (2 * (k + 1)) := by
  induction k generalizing r with
  | zero =>
    simp only [Nat.zero_add, mul_one, bmoaEvenHardyConst, one_mul]
    rw [show DiskHardySpace.radialMean ((2 : ℕ) : ℝ) f r = radialL2MeanSq f r by
      rw [DiskHardySpace.radialMean_def, radialL2MeanSq_def,
        PolydiscHardyCore.unitCircleMeasure_def]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
        dsimp only; rw [Real.rpow_natCast]; rfl)]
    exact (hardyTwoNorm_sq f ▸ le_ciSup f.bddAbove_radial ⟨r, ⟨hr0, hr1⟩⟩).trans
      (pow_le_pow_left₀ (hardyTwoNorm_nonneg f) f.hardyTwoNorm_le_norm 2)
  | succ k ih =>
    let ρ : ℝ := (r + 1) / 2
    have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
    have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
    let s : ℝ := r / ρ
    have hs0 : 0 ≤ s := div_nonneg hr0 hρ0.le
    have hs1 : s < 1 := (div_lt_one hρ0).mpr (by dsimp [ρ]; linarith)
    let fρ : ℂ → ℂ := fun z ↦ f ((ρ : ℂ) * z)
    have hR : 1 < ρ⁻¹ := (one_lt_inv₀ hρ0).mpr hρ1
    have hfρ_R : DifferentiableOn ℂ fρ (ball (0 : ℂ) ρ⁻¹) :=
      differentiableOn_dilate_inv f.differentiableOn hρ0
    have hfρ_1 : DifferentiableOn ℂ fρ (ball (0 : ℂ) 1) := hfρ_R.mono (ball_subset_ball hR.le)
    have hp_ge : (1 : ℝ) ≤ (2 * (k + 1 + 1) : ℕ) := by
      exact_mod_cast (by omega : 1 ≤ 2 * (k + 1 + 1))
    rw [show DiskHardySpace.radialMean (2 * (k + 1 + 1) : ℕ) f r =
          DiskHardySpace.radialMean (2 * (k + 1 + 1) : ℕ) fρ s by
        rw [radialMean_eq_integral_circPt, radialMean_eq_integral_circPt]
        exact intervalIntegral.integral_congr fun t _ ↦ by
          dsimp [fρ, s]; rw [← mul_assoc]; congr 2; push_cast; field_simp [hρ0.ne'],
      DiskHardySpace.radialMean_eq_littlewoodPaley hfρ_1 hp_ge hs0 hs1]
    let q : ℂ → ℂ := fun z ↦ fρ z ^ (2 * (k + 1))
    have hq_diff : DifferentiableOn ℂ q (ball (0 : ℂ) ρ⁻¹) := hfρ_R.pow (2 * (k + 1))
    have hcont_q : ContinuousOn (fun z ↦ ‖deriv fρ z‖ ^ 2 * ‖q z‖) (closedBall (0 : ℂ) 1) :=
      (((hfρ_R.analyticOnNhd isOpen_ball).deriv.continuousOn.mono
        (closedBall_subset_ball hR)).norm.pow 2).mul
        ((hq_diff.continuousOn.mono (closedBall_subset_ball hR)).norm)
    have hint_vol : IntegrableOn
        (fun z ↦ ‖deriv fρ z‖ ^ 2 * ‖q z‖ * Real.log (1 / ‖z‖)) (ball (0 : ℂ) 1) volume := by
      simpa [smul_eq_mul, mul_comm] using integrableOn_log_inv_norm_smul_of_continuousOn hcont_q
    have hint_area : IntegrableOn
        (fun z ↦ ‖deriv fρ z‖ ^ 2 * ‖q z‖ * Real.log (1 / ‖z‖))
        (ball (0 : ℂ) 1) diskAreaMeasure := by
      rw [IntegrableOn, diskAreaMeasure_def, Measure.restrict_smul,
        Measure.restrict_restrict isOpen_ball.measurableSet, inter_self]
      exact hint_vol.smul_measure ENNReal.ofReal_ne_top
    have hint_le_area : (∫ w in ball (0 : ℂ) s,
          ‖fρ w‖ ^ (((2 * (k + 1 + 1) : ℕ) : ℝ) - 2) *
            ‖deriv fρ w‖ ^ 2 * Real.log (s / ‖w‖) ∂diskAreaMeasure) ≤
        ∫ z in ball (0 : ℂ) 1,
          ‖deriv fρ z‖ ^ 2 * ‖q z‖ * Real.log (1 / ‖z‖) ∂diskAreaMeasure := by
      rcases eq_or_lt_of_le hs0 with hs0_eq | hs0'
      · rw [← hs0_eq, ball_zero, Measure.restrict_empty, integral_zero_measure]
        exact setIntegral_nonneg isOpen_ball.measurableSet fun z hz ↦
          mul_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _))
            (by simpa using log_div_norm_nonneg hz)
      · rw [← integral_indicator isOpen_ball.measurableSet,
          ← integral_indicator isOpen_ball.measurableSet]
        refine integral_mono_ae ((DiskHardySpace.integrableOn_littlewoodPaley_ball hfρ_1 hp_ge hs0
          hs1).integrable_indicator isOpen_ball.measurableSet)
          (hint_area.integrable_indicator isOpen_ball.measurableSet) ?_
        filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
        have hpow_q : ‖fρ z‖ ^ (((2 * (k + 1 + 1) : ℕ) : ℝ) - 2) = ‖q z‖ := by
          rw [show (((2 * (k + 1 + 1) : ℕ) : ℝ) - 2) = ((2 * (k + 1) : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_natCast, norm_pow]
        by_cases hzs : z ∈ ball (0 : ℂ) s
        · rw [indicator_of_mem hzs, indicator_of_mem hz, hpow_q, mul_comm ‖q z‖]
          exact mul_le_mul_of_nonneg_left (log_div_norm_le hs0' hs1.le z)
            (mul_nonneg (sq_nonneg _) (norm_nonneg _))
        · rw [indicator_of_notMem hzs, indicator_of_mem hz]
          exact mul_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _))
            (by simpa using log_div_norm_nonneg hz)
    have hcar := bmoa_carleson_embedding f hρ0 hρ1 hR hq_diff
    have havg_q : Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 =
        DiskHardySpace.radialMean (2 * (k + 1) : ℕ) f ρ := by
      rw [circleAverage_eq_integral_circleChar, DiskHardySpace.radialMean_def]
      exact integral_congr_ae (Eventually.of_forall fun θ ↦ by
        dsimp [q, fρ]; rw [norm_pow, Real.rpow_natCast]; simp only [one_mul])
    rw [havg_q] at hcar
    have hint_bound : (∫ w in ball (0 : ℂ) s,
          ‖fρ w‖ ^ (((2 * (k + 1 + 1) : ℕ) : ℝ) - 2) *
            ‖deriv fρ w‖ ^ 2 * Real.log (s / ‖w‖) ∂diskAreaMeasure) ≤
        π⁻¹ * (bmoaCarlesonConst * ‖f‖ ^ 2 * (bmoaEvenHardyConst k * ‖f‖) ^ (2 * (k + 1))) := by
      refine hint_le_area.trans ?_
      rw [setIntegral_diskAreaMeasure_eq isOpen_ball.measurableSet, inter_self, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hcar.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ f.bmoaSeminorm_nonneg f.bmoaSeminorm_le_norm 2)
          bmoaCarlesonConst_pos.le)
        (ih hρ0.le hρ1) (DiskHardySpace.radialMean_nonneg _ _ _)
        (mul_nonneg bmoaCarlesonConst_pos.le (sq_nonneg _)))) (inv_nonneg.mpr Real.pi_pos.le)
    have h0_le : ‖fρ 0‖ ^ (((2 * (k + 1 + 1) : ℕ) : ℝ)) ≤ ‖f‖ ^ (2 * (k + 1 + 1)) := by
      rw [Real.rpow_natCast]
      exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [fρ] using f.norm_zero_apply_le) _
    have hmul_le := mul_le_mul_of_nonneg_left hint_bound
      (by positivity : (0 : ℝ) ≤ (((2 * (k + 1 + 1) : ℕ) : ℝ) ^ 2 / 2))
    have hbc : 0 ≤ bmoaCarlesonConst := bmoaCarlesonConst_pos.le
    have hbh : 0 ≤ bmoaEvenHardyConst k := bmoaEvenHardyConst_nonneg k
    have hpos_c : 0 ≤ 1 + ((2 * ((k : ℝ) + 2)) ^ 2 / (2 * π)) * bmoaCarlesonConst *
        (bmoaEvenHardyConst k) ^ (2 * (k + 1)) := by positivity
    have h2k : (2 * ((k : ℝ) + 2)) ≠ 0 := by positivity
    have hpow_c : (bmoaEvenHardyConst (k + 1)) ^ (2 * (k + 1 + 1)) =
        1 + ((2 * ((k : ℝ) + 2)) ^ 2 / (2 * π)) * bmoaCarlesonConst *
          (bmoaEvenHardyConst k) ^ (2 * (k + 1)) := by
      rw [bmoaEvenHardyConst, ← Real.rpow_natCast _ (2 * (k + 1 + 1)), ← Real.rpow_mul hpos_c,
        show (1 / (2 * ((k : ℝ) + 2))) * ((2 * (k + 1 + 1) : ℕ) : ℝ) = 1 by
          push_cast; field_simp [h2k]; ring, Real.rpow_one]
    have hexp_eq : ‖f‖ ^ (2 * (k + 1 + 1)) +
        (((2 * (k + 1 + 1) : ℕ) : ℝ) ^ 2 / 2) *
          (π⁻¹ * (bmoaCarlesonConst * ‖f‖ ^ 2 * (bmoaEvenHardyConst k * ‖f‖) ^ (2 * (k + 1)))) =
        (bmoaEvenHardyConst (k + 1) * ‖f‖) ^ (2 * (k + 1 + 1)) := by
      rw [mul_pow (bmoaEvenHardyConst (k + 1)) ‖f‖, hpow_c, mul_pow (bmoaEvenHardyConst k) ‖f‖]
      calc ‖f‖ ^ (2 * (k + 1 + 1)) +
            (((2 * (k + 1 + 1) : ℕ) : ℝ) ^ 2 / 2) *
              (π⁻¹ * (bmoaCarlesonConst * ‖f‖ ^ 2 *
                (bmoaEvenHardyConst k ^ (2 * (k + 1)) * ‖f‖ ^ (2 * (k + 1)))))
          = ‖f‖ ^ (2 * (k + 1 + 1)) +
              (((2 * (k + 1 + 1) : ℕ) : ℝ) ^ 2 / (2 * π)) * bmoaCarlesonConst *
                bmoaEvenHardyConst k ^ (2 * (k + 1)) *
                (‖f‖ ^ 2 * ‖f‖ ^ (2 * (k + 1))) := by ring
        _ = ‖f‖ ^ (2 * (k + 1 + 1)) +
              (((2 * (k + 1 + 1) : ℕ) : ℝ) ^ 2 / (2 * π)) * bmoaCarlesonConst *
                bmoaEvenHardyConst k ^ (2 * (k + 1)) * ‖f‖ ^ (2 * (k + 1 + 1)) := by
            rw [← pow_add, show 2 + 2 * (k + 1) = 2 * (k + 1 + 1) by ring]
        _ = (1 + ((2 * ((k : ℝ) + 2)) ^ 2 / (2 * π)) * bmoaCarlesonConst *
              (bmoaEvenHardyConst k) ^ (2 * (k + 1))) * ‖f‖ ^ (2 * (k + 1 + 1)) := by
            push_cast; ring
    linarith

/-- Explicit positive constant bounding the operator norm of `DiskBMOASpace.toHardySpace p`. -/
def bmoaToHardyConst (p : ℝ) : ℝ := bmoaEvenHardyConst (Nat.ceil p)

private lemma bmoaToHardyConst_nonneg (p : ℝ) : 0 ≤ bmoaToHardyConst p := by
  rw [bmoaToHardyConst]; exact bmoaEvenHardyConst_nonneg (Nat.ceil p)

private lemma radialMean_le_of_bmoa {p : ℝ} (hp : 1 ≤ p) (f : DiskBMOASpace)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    DiskHardySpace.radialMean p f r ≤ (bmoaToHardyConst p * ‖f‖) ^ p := by
  let k : ℕ := Nat.ceil p
  let q : ℝ := (2 * (k + 1) : ℕ)
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpq : p ≤ q := (Nat.le_ceil p).trans (by dsimp [q]; push_cast; linarith)
  have hq0 : 0 < q := lt_of_lt_of_le hp0 hpq
  let _ : Fact (1 ≤ q / p) := ⟨(one_le_div hp0).mpr hpq⟩
  let g : AddCircle (1 : ℝ) → ℂ := fun θ ↦
    (((‖f ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p : ℝ) : ℂ))
  have hg_cont : Continuous g := Complex.continuous_ofReal.comp
    (((f.differentiableOn.continuousOn.comp_continuous
      (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
      (mul_circleChar_mem_ball hr0 hr1)).norm).rpow_const fun _ ↦ Or.inr hp0.le)
  have hg1 : Integrable (fun θ ↦ ‖g θ‖) PolydiscHardyCore.unitCircleMeasure :=
    hg_cont.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgq : Integrable (fun θ ↦ ‖g θ‖ ^ (q / p)) PolydiscHardyCore.unitCircleMeasure :=
    (hg_cont.norm.rpow_const
      fun _ ↦ Or.inr (div_nonneg hq0.le hp0.le)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hjensen := DiskBergmanSpace.rpow_integral_norm_le_integral_norm_rpow (p := q / p) hg1 hgq
  rw [show (∫ θ, ‖g θ‖ ∂PolydiscHardyCore.unitCircleMeasure) = DiskHardySpace.radialMean p f r from
        integral_congr_ae (Eventually.of_forall fun θ ↦ by
          dsimp [g]
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]),
    show (∫ θ, ‖g θ‖ ^ (q / p) ∂PolydiscHardyCore.unitCircleMeasure) =
        DiskHardySpace.radialMean q f r from
      integral_congr_ae (Eventually.of_forall fun θ ↦ by
        dsimp [g]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp0.ne'])] at hjensen
  have heven : DiskHardySpace.radialMean q f r ≤ (bmoaToHardyConst p * ‖f‖) ^ (2 * (k + 1)) := by
    rw [bmoaToHardyConst]; exact radialMean_even_le_of_bmoa k f hr0 hr1
  have hpow_pq := Real.rpow_le_rpow (Real.rpow_nonneg (DiskHardySpace.radialMean_nonneg p f r) _)
    (hjensen.trans heven) (div_nonneg hp0.le hq0.le)
  have hnn_c : 0 ≤ bmoaToHardyConst p * ‖f‖ :=
    mul_nonneg (bmoaToHardyConst_nonneg p) (norm_nonneg f)
  rwa [← Real.rpow_mul (DiskHardySpace.radialMean_nonneg p f r),
    show (q / p) * (p / q) = (1 : ℝ) by field_simp [hp0.ne', hq0.ne'], Real.rpow_one,
    ← Real.rpow_natCast, ← Real.rpow_mul hnn_c,
    show ((2 * (k + 1) : ℕ) : ℝ) * (p / q) = p by dsimp [q]; field_simp [hq0.ne']] at hpow_pq

namespace DiskBMOASpace

/-- Every `f : DiskBMOASpace` satisfies `DiskHardySpace.SatisfiesHardyBound p f` for all `1 ≤ p`. -/
theorem satisfiesHardyBound (p : ℝ) [Fact (1 ≤ p)] (f : DiskBMOASpace) :
    DiskHardySpace.SatisfiesHardyBound p f :=
  (DiskHardySpace.satisfiesHardyBound_iff p f).mpr
    ⟨(bmoaToHardyConst p * ‖f‖) ^ p, fun _ hr ↦ radialMean_le_of_bmoa Fact.out f hr.1 hr.2⟩

/-- Continuous inclusion `DiskBMOASpace →L[ℂ] DiskHardySpace p`
($\mathrm{BMOA}(\mathbb{D}) \hookrightarrow H^p(\mathbb{D})$) for all $1 \le p < \infty$. -/
def toDiskHardySpace (p : ℝ) [Fact (1 ≤ p)] : DiskBMOASpace →L[ℂ] DiskHardySpace p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        DiskHardySpace.mkOfDifferentiableOn f f.differentiableOn (satisfiesHardyBound p f)
      map_add' := fun f g ↦ DiskHardySpace.ext fun z hz ↦ by simp [hz]
      map_smul' := fun c f ↦ DiskHardySpace.ext fun z hz ↦ by simp [hz] }
    (bmoaToHardyConst p)
    (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine DiskHardySpace.norm_le_of_forall_radialMean_le _
        (mul_nonneg (bmoaToHardyConst_nonneg p) (norm_nonneg f)) fun r hr ↦ ?_
      rw [show DiskHardySpace.radialMean p
          (DiskHardySpace.mkOfDifferentiableOn f f.differentiableOn (satisfiesHardyBound p f)) r =
          DiskHardySpace.radialMean p f r from
        integral_congr_ae (Eventually.of_forall fun θ ↦ by
          dsimp only
          rw [DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _
            (mul_circleChar_mem_ball hr.1 hr.2 θ)])]
      exact radialMean_le_of_bmoa Fact.out f hr.1 hr.2)

/-- Definitional expansion of `DiskBMOASpace.toDiskHardySpace`. -/
theorem toDiskHardySpace_def (p : ℝ) [Fact (1 ≤ p)] (f : DiskBMOASpace) :
    toDiskHardySpace p f =
      DiskHardySpace.mkOfDifferentiableOn f f.differentiableOn (satisfiesHardyBound p f) := by rfl

@[simp, grind =]
theorem toDiskHardySpace_apply_of_mem (p : ℝ) [Fact (1 ≤ p)] (f : DiskBMOASpace)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : toDiskHardySpace p f z = f z := by
  rw [toDiskHardySpace_def]; exact DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz

/-- Outside `ball 0 1`, `toDiskHardySpace p f` vanishes. -/
@[grind =]
theorem toDiskHardySpace_apply_of_notMem (p : ℝ) [Fact (1 ≤ p)] (f : DiskBMOASpace)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) : toDiskHardySpace p f z = 0 := by
  rw [toDiskHardySpace_def]; exact DiskHardySpace.mkOfDifferentiableOn_apply_of_notMem _ _ hz

/-- Operator-norm bound for `DiskBMOASpace.toDiskHardySpace p`. -/
theorem norm_toDiskHardySpace_le (p : ℝ) [Fact (1 ≤ p)] (f : DiskBMOASpace) :
    ‖toDiskHardySpace p f‖ ≤ bmoaToHardyConst p * ‖f‖ :=
  ((toDiskHardySpace p).le_opNorm f).trans (mul_le_mul_of_nonneg_right
    (LinearMap.mkContinuous_norm_le _ (bmoaToHardyConst_nonneg p) _) (norm_nonneg f))

end DiskBMOASpace

namespace DiskDirichletSpace

/-- Continuous inclusion `DiskDirichletSpace 2 →L[ℂ] DiskHardySpace p`
($D^2(\mathbb{D}) \hookrightarrow H^p(\mathbb{D})$) for all $1 \le p < \infty$. -/
def toHardySpace (p : ℝ) [Fact (1 ≤ p)] : DiskDirichletSpace 2 →L[ℂ] DiskHardySpace p :=
  (DiskBMOASpace.toDiskHardySpace p).comp toBMOA

/-- Definitional expansion of `DiskDirichletSpace.toHardySpace`. -/
theorem toHardySpace_def (p : ℝ) [Fact (1 ≤ p)] (f : DiskDirichletSpace 2) :
    toHardySpace p f = DiskBMOASpace.toDiskHardySpace p (toBMOA f) := by rfl

@[simp, grind =]
theorem toHardySpace_apply_of_mem (p : ℝ) [Fact (1 ≤ p)] (f : DiskDirichletSpace 2)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : toHardySpace p f z = f z := by
  rw [toHardySpace_def, DiskBMOASpace.toDiskHardySpace_apply_of_mem _ _ hz,
    toBMOA_apply_of_mem _ hz]

/-- Outside `ball 0 1`, `toHardySpace p f` vanishes. -/
@[grind =]
theorem toHardySpace_apply_of_notMem (p : ℝ) [Fact (1 ≤ p)] (f : DiskDirichletSpace 2)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) : toHardySpace p f z = 0 := by
  rw [toHardySpace_def, DiskBMOASpace.toDiskHardySpace_apply_of_notMem _ _ hz]

/-- Operator-norm bound `‖toHardySpace p f‖ ≤ bmoaToHardyConst p * √2 * ‖f‖`. -/
theorem norm_toHardySpace_le (p : ℝ) [Fact (1 ≤ p)] (f : DiskDirichletSpace 2) :
    ‖toHardySpace p f‖ ≤ bmoaToHardyConst p * Real.sqrt 2 * ‖f‖ :=
  ((DiskBMOASpace.norm_toDiskHardySpace_le p (toBMOA f)).trans
    (mul_le_mul_of_nonneg_left (norm_toBMOA_le f) (bmoaToHardyConst_nonneg p))).trans_eq (by ring)

end DiskDirichletSpace

end DirichletBMOAEmbeddings

end Complex
