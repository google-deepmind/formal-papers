/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Integral.StrongLogConcave.Basic
public import PaperLib.Probability.LogSobolev.BakryEmery
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Probability.Concentration.Poincare.LogSobolev

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.Basic
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.FDeriv
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

/-!
# Brascamp--Lieb Variance and Covariance Inequalities for Log-Concave Measures

Poincaré, Brascamp--Lieb variance, and generalized Brascamp--Lieb covariance inequalities for
log-concave probability measures (`MeasureTheory.logConcaveMeasure V`) on a finite-dimensional
real inner product space $E$, proved under standard Lean axioms.

## Main declarations

* `MeasureTheory.logConcaveMeasure_eq_tilted_neg`,
  `MeasureTheory.StrongConvexOn.logSobolevInequality_logConcaveMeasure`,
  `MeasureTheory.StrongConvexOn.poincareInequality_logConcaveMeasure`
* `MeasureTheory.abs_covariance_le_sqrt_variance_mul_sqrt_variance`,
  `MeasureTheory.Measure.PoincareInequality.variance_le_of_contDiff_one`,
  `MeasureTheory.Measure.PoincareInequality.abs_covariance_le_of_contDiff_one`,
  `MeasureTheory.StrongConvexOn.variance_le_logConcaveMeasure`,
  `MeasureTheory.StrongConvexOn.abs_covariance_le_logConcaveMeasure`,
  `MeasureTheory.StrongConvexOn.variance_le_of_lipschitzWith`,
  `MeasureTheory.StrongConvexOn.abs_covariance_le_of_lipschitzWith`
* `MeasureTheory.hessianLin`, `MeasureTheory.hessianEquiv`, `MeasureTheory.hessianInvQuad`,
  `MeasureTheory.hessianInvQuad_eq_inner_symm`,
  `MeasureTheory.variance_le_integral_invHessian_of_hasCompactSupport`,
  `MeasureTheory.variance_le_integral_invHessian_of_strictConvex`,
  `MeasureTheory.variance_le_integral_invHessian_of_fderiv2_ge`,
  `MeasureTheory.abs_covariance_le_invHessian_of_strictConvex`,
  `MeasureTheory.abs_covariance_le_invHessian_of_fderiv2_ge`
* `MeasureTheory.gaussian_brascampLieb_eq`, `MeasureTheory.exists_laplace_not_poincareInequality`

## References

* H. J. Brascamp and E. H. Lieb, J. Funct. Anal. 22 (1976), 366--389.
* S. G. Bobkov and M. Ledoux, Geom. Funct. Anal. 10 (2000), 1028--1052.
* E. A. Carlen, D. Cordero-Erausquin, and E. H. Lieb, J. Funct. Anal. 265 (2013), 1983--1995.
* Sahani Pathiraja, Wilhelm Stannat, *Analysis of the feedback particle filter with diffusion
  map based approximation of the gain*, arXiv:2109.02761 (2021) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff Convolution ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

section TiltedBridge

/-- Unconditional identification of `logConcaveMeasure V` with `volume.tilted (fun x ↦ -V x)`. -/
theorem logConcaveMeasure_eq_tilted_neg {E : Type*} [MeasureSpace E] (V : E → ℝ) :
    logConcaveMeasure V = (volume : Measure E).tilted (fun x ↦ -V x) := by
  rw [logConcaveMeasure_def, Measure.tilted]; congr 1 with x
  rw [logConcaveDensity_apply, logConcavePartition_def, div_eq_inv_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Bakry--Émery log-Sobolev inequality for `logConcaveMeasure V`**. -/
theorem StrongConvexOn.logSobolevInequality_logConcaveMeasure {κ : ℝ} {V : E → ℝ} (hκ : 0 < κ)
    (hV : StrongConvexOn Set.univ κ V) : (logConcaveMeasure V).LogSobolevInequality (1 / κ) :=
  logConcaveMeasure_eq_tilted_neg V ▸ Measure.logSobolevInequality_tilted_of_strongConvexOn hV hκ

/-- **Bakry--Émery Poincaré inequality for `logConcaveMeasure V`**. -/
theorem StrongConvexOn.poincareInequality_logConcaveMeasure {κ : ℝ} {V : E → ℝ} (hκ : 0 < κ)
    (hV : StrongConvexOn Set.univ κ V) : (logConcaveMeasure V).PoincareInequality (1 / κ) :=
  logConcaveMeasure_eq_tilted_neg V ▸ Measure.poincareInequality_tilted_of_strongConvexOn hV hκ

end TiltedBridge

section CovariancePoincare

/-- **Cauchy--Schwarz inequality for covariance**:
`|cov[g, h; μ]| ≤ √(Var[g; μ]) * √(Var[h; μ])` for square-integrable `g, h`. -/
theorem abs_covariance_le_sqrt_variance_mul_sqrt_variance {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {g h : Ω → ℝ} (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    |ProbabilityTheory.covariance g h μ| ≤
      Real.sqrt (ProbabilityTheory.variance g μ) * Real.sqrt (ProbabilityTheory.variance h μ) := by
  let X : Ω → ℝ := fun x ↦ g x - ∫ y, g y ∂μ; let Y : Ω → ℝ := fun x ↦ h x - ∫ y, h y ∂μ
  have hX : MemLp X 2 μ := hg.sub (memLp_const _); have hY : MemLp Y 2 μ := hh.sub (memLp_const _)
  set a : ℝ := ∫ x, X x ^ 2 ∂μ; set b : ℝ := ∫ x, X x * Y x ∂μ; set c : ℝ := ∫ x, Y x ^ 2 ∂μ
  have ha : 0 ≤ a := integral_nonneg fun x ↦ sq_nonneg (X x)
  have hquad (t : ℝ) : 0 ≤ a * t ^ 2 + 2 * b * t + c := by
    have hnn : 0 ≤ ∫ x, (t * X x + Y x) ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
    have h1 : Integrable (fun x ↦ t ^ 2 * X x ^ 2) μ := hX.integrable_sq.const_mul (t ^ 2)
    have h2 : Integrable (fun x ↦ 2 * t * (X x * Y x)) μ := (hX.integrable_mul hY).const_mul (2 * t)
    have h12 : Integrable (fun x ↦ t ^ 2 * X x ^ 2 + 2 * t * (X x * Y x)) μ := h1.add h2
    rw [show (fun x ↦ (t * X x + Y x) ^ 2) = fun x ↦ (t ^ 2 * X x ^ 2 + 2 * t * (X x * Y x)) +
        Y x ^ 2 by ext x; ring, integral_add h12 hY.integrable_sq, integral_add h1 h2,
      integral_const_mul, integral_const_mul] at hnn
    dsimp only [a, b, c]; linarith
  have hsq : b ^ 2 ≤ a * c := by
    rcases eq_or_lt_of_le ha with ha0 | ha_pos
    · rw [← ha0] at hquad ⊢
      have hb0 : b = 0 := by
        by_contra hb_ne; have h1 := hquad (-(c + 1) / (2 * b))
        rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hb_ne)] at h1; linarith
      simp [hb0]
    · have h1 := hquad (-b / a)
      rw [show a * (-b / a) ^ 2 + 2 * b * (-b / a) + c = c - b ^ 2 / a by
        field_simp [ha_pos.ne']; ring] at h1
      exact ((div_le_iff₀ ha_pos).mp (by linarith)).trans_eq (mul_comm c a)
  rw [ProbabilityTheory.variance_eq_integral hg.aemeasurable,
    ProbabilityTheory.variance_eq_integral hh.aemeasurable, ← Real.sqrt_mul ha,
    ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

private lemma abs_covariance_le_of_variance_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {g h : Ω → ℝ} {a b : ℝ} (hg : MemLp g 2 μ) (hh : MemLp h 2 μ)
    (hvg : ProbabilityTheory.variance g μ ≤ a) (hvh : ProbabilityTheory.variance h μ ≤ b) :
    |ProbabilityTheory.covariance g h μ| ≤ Real.sqrt a * Real.sqrt b :=
  (abs_covariance_le_sqrt_variance_mul_sqrt_variance hg hh).trans
    (mul_le_mul (Real.sqrt_le_sqrt hvg) (Real.sqrt_le_sqrt hvh)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private lemma exists_smooth_cutoff (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ (χ : E → ℝ) (D₀ : ℝ), ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ 0 ≤ D₀ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x ∈ Metric.ball (0 : E) 1, χ x = 1) ∧
      (∀ x, ‖fderiv ℝ χ x‖ ≤ D₀) := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : E) 2).exists_bound_of_continuousOn
    ((b.contDiff (n := 1)).continuous_fderiv one_ne_zero).continuousOn
  refine ⟨b, max D 0, b.contDiff, b.hasCompactSupport, le_max_right _ _,
    fun x ↦ ⟨b.nonneg' x, b.le_one⟩,
    fun x hx ↦ b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), fun x ↦ ?_⟩
  rcases le_or_gt ‖x‖ 2 with hx | hx
  · exact (hD x (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hx))).trans
      (le_max_left _ _)
  · have hev : (b : E → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds
        (show x ∈ (Metric.closedBall (0 : E) 2)ᶜ by simpa [dist_zero_right] using hx))
        fun y hy ↦ b.zero_of_le_dist (by
          simpa [dist_zero_right] using (show 2 < ‖y‖ by simpa [dist_zero_right] using hy).le)
    rw [hev.fderiv_eq]; simp

private lemma eventually_cutoff_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ : E → ℝ} (hχball : ∀ x ∈ Metric.ball (0 : E) 1, χ x = 1) (x : E) :
    ∀ᶠ n : ℕ in atTop, χ (((n : ℝ) + 1)⁻¹ • x) = 1 ∧ fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • x) = 0 := by
  have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • x) atTop (𝓝 (0 : E)) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const x
  filter_upwards [ht.eventually (Metric.ball_mem_nhds (0 : E) one_pos)] with n hn
  have hev : χ =ᶠ[𝓝 (((n : ℝ) + 1)⁻¹ • x)] fun _ ↦ (1 : ℝ) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hn) hχball
  exact ⟨hχball _ hn, by rw [hev.fderiv_eq]; simp⟩

private lemma fderiv_cutoff_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ g : E → ℝ} (hχc : ContDiff ℝ ∞ χ) (hg : ContDiff ℝ 1 g) (n : ℕ) (x : E) :
    fderiv ℝ (fun y ↦ χ (((n : ℝ) + 1)⁻¹ • y) * g y) x =
      g x • (((n : ℝ) + 1)⁻¹ • fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • x)) +
        χ (((n : ℝ) + 1)⁻¹ • x) • fderiv ℝ g x := by
  have h1 : HasFDerivAt (fun z : E ↦ χ (((n : ℝ) + 1)⁻¹ • z))
      (((n : ℝ) + 1)⁻¹ • fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • x)) x :=
    ((hχc.differentiable (by simp) _).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul ((n : ℝ) + 1)⁻¹)).congr_fderiv (by ext v; simp)
  change fderiv ℝ ((fun z ↦ χ (((n : ℝ) + 1)⁻¹ • z)) * g) x = _
  rw [(h1.mul (hg.differentiable one_ne_zero x).hasFDerivAt).fderiv, add_comm]

private lemma tendsto_variance_of_bound {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {u : ℕ → E → ℝ} {g B : E → ℝ} (hBL : MemLp B 2 μ)
    (hgL : MemLp g 2 μ) (hu_m : ∀ n, AEStronglyMeasurable (u n) μ)
    (hu_bdd : ∀ n x, ‖u n x‖ ≤ B x) (hu_tend : ∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ ProbabilityTheory.variance (u n) μ) atTop
      (𝓝 (ProbabilityTheory.variance g μ)) := by
  have hmean := tendsto_integral_of_dominated_convergence B hu_m (hBL.integrable one_le_two)
    (fun n ↦ .of_forall (hu_bdd n)) (.of_forall hu_tend)
  have hsq : Tendsto (fun n ↦ ∫ x, u n x ^ 2 ∂μ) atTop (𝓝 (∫ x, g x ^ 2 ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ B x ^ 2) (fun n ↦ (hu_m n).pow 2)
      hBL.integrable_sq (fun n ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg (u n x))
          (by simpa [Real.norm_eq_abs] using hu_bdd n x) 2) (.of_forall fun x ↦ (hu_tend x).pow 2)
  have huL (n : ℕ) : MemLp (u n) 2 μ :=
    hBL.mono' (hu_m n) (.of_forall fun x ↦ hu_bdd n x)
  simp_rw [ProbabilityTheory.variance_eq_sub (huL _), ProbabilityTheory.variance_eq_sub hgL,
    Pi.pow_apply]
  exact hsq.sub (hmean.pow 2)

private lemma tendsto_variance_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {χ g : E → ℝ} (hχc : ContDiff ℝ ∞ χ) (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχball : ∀ x ∈ Metric.ball (0 : E) 1, χ x = 1) (hg : Continuous g) (hgL : MemLp g 2 μ) :
    Tendsto (fun n : ℕ ↦ ProbabilityTheory.variance (fun x ↦ χ (((n : ℝ) + 1)⁻¹ • x) * g x) μ)
      atTop (𝓝 (ProbabilityTheory.variance g μ)) :=
  tendsto_variance_of_bound hgL.norm hgL
    (fun _ ↦ ((hχc.continuous.comp (continuous_const.smul continuous_id)).mul hg)
      |>.aestronglyMeasurable)
    (fun _ x ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ01 _).1]
      exact (mul_le_mul_of_nonneg_right (hχ01 _).2 (abs_nonneg _)).trans_eq (one_mul _))
    (fun x ↦ tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_cutoff_eq_one hχball x] with n hn; simp [hn.1])

private lemma poincare_variance_le_of_contDiff_one_hasCompactSupport {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {C : ℝ}
    (hP : μ.PoincareInequality C) {u : E → ℝ} (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u) :
    ProbabilityTheory.variance u μ ≤ C * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by
  let ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking (c := (0 : E)) one_pos
  let u_n : ℕ → E → ℝ := fun n ↦ (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
  have hρ_tend := ContDiffBump.tendsto_rOut_shrinking (c := (0 : E)) one_pos
  obtain ⟨M, hM⟩ := huc.exists_bound_of_continuous hu.continuous
  obtain ⟨L, hL⟩ := (huc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hu.continuous_fderiv one_ne_zero)
  have hu_smooth (n : ℕ) : ContDiff ℝ ∞ (u_n n) :=
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (ρ n).contDiff_normed hu.continuous.locallyIntegrable
  have hu_bdd (n : ℕ) (x : E) : ‖u_n n x‖ ≤ M := (ρ n).norm_normed_convolution_le (.of_forall hM) x
  have hdu_eq (n : ℕ) (x : E) : fderiv ℝ (u_n n) x =
      ((ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ u) x := by
    ext v; rw [huc.fderiv_convolution_right_apply (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ n).continuous_normed.locallyIntegrable hu x v]
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
    have hf_int : Integrable (fun t : E ↦ (ρ n).normed volume t • fderiv ℝ u (x - t)) volume :=
      (((ρ n).continuous_normed.smul ((hu.continuous_fderiv one_ne_zero).comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        (ρ n).hasCompactSupport_normed.smul_right)
    exact (ContinuousLinearMap.integral_apply hf_int v).symm
  have hdu_bdd (n : ℕ) (x : E) : ‖fderiv ℝ (u_n n) x‖ ≤ L := by
    rw [hdu_eq n x]; exact (ρ n).norm_normed_convolution_le (.of_forall hL) x
  have hu_memLp (n : ℕ) : MemLp (u_n n) 2 μ :=
    MemLp.of_bound (hu_smooth n).continuous.aestronglyMeasurable M (.of_forall (hu_bdd n))
  have hvar := tendsto_variance_of_bound (memLp_const (μ := μ) M)
    (MemLp.of_bound hu.continuous.aestronglyMeasurable M (.of_forall hM))
    (fun n ↦ (hu_smooth n).continuous.aestronglyMeasurable) hu_bdd fun x ↦
      (ContDiffBump.tendstoUniformly_normed_convolution (μ := volume) hρ_tend
        (huc.uniformContinuous_of_continuous hu.continuous)).tendsto_at x
  have hdu_tend (x : E) : Tendsto (fun n ↦ fderiv ℝ (u_n n) x) atTop (𝓝 (fderiv ℝ u x)) := by
    simp_rw [hdu_eq]; exact (ContDiffBump.tendstoUniformly_normed_convolution (μ := volume) hρ_tend
      ((huc.fderiv (𝕜 := ℝ)).uniformContinuous_of_continuous
        (hu.continuous_fderiv one_ne_zero))).tendsto_at x
  have hen : Tendsto (fun n ↦ ∫ x, ‖fderiv ℝ (u_n n) x‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ L ^ 2)
      (fun n ↦ (((hu_smooth n).continuous_fderiv (by simp)).norm.pow 2).aestronglyMeasurable)
      (integrable_const (L ^ 2)) (fun n ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hdu_bdd n x) 2)
      (.of_forall fun x ↦ ((hdu_tend x).norm).pow 2)
  exact le_of_tendsto_of_tendsto' hvar (hen.const_mul C) fun n ↦
    hP.apply (u_n n) (hu_smooth n) (hu_memLp n) <|
      MemLp.of_bound ((hu_smooth n).continuous_fderiv (by simp)).norm.aestronglyMeasurable L
        (.of_forall fun x ↦ by simpa only [norm_norm] using hdu_bdd n x)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Poincaré variance inequality for `C¹` functions**: if `μ` satisfies `PoincareInequality μ C`,
then `Var[g; μ] ≤ C * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ` for every `C¹` square-integrable `g` with
`L²` gradient. -/
theorem Measure.PoincareInequality.variance_le_of_contDiff_one {μ : Measure E}
    [IsProbabilityMeasure μ] {C : ℝ} (hP : μ.PoincareInequality C) {g : E → ℝ}
    (hg : ContDiff ℝ 1 g) (hgL : MemLp g 2 μ)
    (hdg : MemLp (fun x ↦ ‖fderiv ℝ g x‖) 2 μ) :
    ProbabilityTheory.variance g μ ≤ C * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ := by
  obtain ⟨χ, D₀, hχc, hχcs, _, hχ01, hχball, hD'⟩ := exists_smooth_cutoff E
  let u : ℕ → E → ℝ := fun n x ↦ χ (((n : ℝ) + 1)⁻¹ • x) * g x
  have hu_c1 (n : ℕ) : ContDiff ℝ 1 (u n) :=
    ((hχc.of_le (by simp)).comp (contDiff_const.smul contDiff_id)).mul hg
  have hen : Tendsto (fun n ↦ ∫ x, ‖fderiv ℝ (u n) x‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ 2 * D₀ ^ 2 * g x ^ 2 + 2 * ‖fderiv ℝ g x‖ ^ 2)
      (fun n ↦ (((hu_c1 n).continuous_fderiv one_ne_zero).norm.pow 2).aestronglyMeasurable)
      ((hgL.integrable_sq.const_mul (2 * D₀ ^ 2)).add (hdg.integrable_sq.const_mul 2))
      (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), fderiv_cutoff_mul hχc hg n x]
      have hinv : |((n : ℝ) + 1)⁻¹| ≤ 1 := by
        rw [abs_of_pos (by positivity), inv_le_one₀ (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have ha : ‖g x • (((n : ℝ) + 1)⁻¹ • fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • x))‖ ≤ D₀ * |g x| := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        have h1 : |((n : ℝ) + 1)⁻¹| * ‖fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • x)‖ ≤ 1 * D₀ :=
          mul_le_mul hinv (hD' _) (norm_nonneg _) zero_le_one
        nlinarith [abs_nonneg (g x)]
      have hb : ‖χ (((n : ℝ) + 1)⁻¹ • x) • fderiv ℝ g x‖ ≤ ‖fderiv ℝ g x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ01 _).1]
        exact (mul_le_mul_of_nonneg_right (hχ01 _).2 (norm_nonneg _)).trans_eq (one_mul _)
      have hsum := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add ha hb)) 2
      have hsq : (D₀ * |g x|) ^ 2 = D₀ ^ 2 * g x ^ 2 := by rw [mul_pow, sq_abs]
      nlinarith [sq_nonneg (D₀ * |g x| - ‖fderiv ℝ g x‖)]
    · refine Tendsto.pow (tendsto_const_nhds.congr' ?_) 2
      filter_upwards [eventually_cutoff_eq_one hχball x] with n hn
      dsimp only [u]; rw [fderiv_cutoff_mul hχc hg n x, hn.1, hn.2]; simp
  exact le_of_tendsto_of_tendsto' (tendsto_variance_cutoff hχc hχ01 hχball hg.continuous hgL)
    (hen.const_mul C) fun n ↦ poincare_variance_le_of_contDiff_one_hasCompactSupport hP
      (hu_c1 n) ((hχcs.comp_smul (by positivity : ((n : ℝ) + 1)⁻¹ ≠ 0)).mul_right)

/-- **Poincaré variance inequality for `C¹` functions with bounded derivative**. -/
theorem Measure.PoincareInequality.variance_le_of_contDiff_one_bdd {μ : Measure E}
    [IsProbabilityMeasure μ] {C : ℝ} (hP : μ.PoincareInequality C) {g : E → ℝ} (hg : ContDiff ℝ 1 g)
    (hbdd : ∃ L : ℝ, ∀ x : E, ‖fderiv ℝ g x‖ ≤ L) (hgL : MemLp g 2 μ) :
    ProbabilityTheory.variance g μ ≤ C * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ := by
  obtain ⟨L, hL⟩ := hbdd
  exact hP.variance_le_of_contDiff_one hg hgL <|
    MemLp.of_bound (hg.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable L
      (.of_forall fun x ↦ by simpa only [norm_norm] using hL x)

/-- **Poincaré covariance inequality for `C¹` functions**. -/
theorem Measure.PoincareInequality.abs_covariance_le_of_contDiff_one {μ : Measure E}
    [IsProbabilityMeasure μ] {C : ℝ} (hP : μ.PoincareInequality C) (hC : 0 ≤ C) {g h : E → ℝ}
    (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h) (hgL : MemLp g 2 μ) (hhL : MemLp h 2 μ)
    (hdg : MemLp (fun x ↦ ‖fderiv ℝ g x‖) 2 μ) (hdh : MemLp (fun x ↦ ‖fderiv ℝ h x‖) 2 μ) :
    |ProbabilityTheory.covariance g h μ| ≤
      C * Real.sqrt (∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖fderiv ℝ h x‖ ^ 2 ∂μ) := by
  have h1 := abs_covariance_le_of_variance_le hgL hhL (hP.variance_le_of_contDiff_one hg hgL hdg)
    (hP.variance_le_of_contDiff_one hh hhL hdh)
  rw [Real.sqrt_mul hC, Real.sqrt_mul hC] at h1
  exact h1.trans_eq (by rw [mul_mul_mul_comm, Real.mul_self_sqrt hC, mul_assoc])

/-- **Centered-integral Poincaré covariance inequality for `C¹` functions**. -/
theorem Measure.PoincareInequality.abs_integral_mul_sub_le_of_contDiff_one {μ : Measure E}
    [IsProbabilityMeasure μ] {C : ℝ} (hP : μ.PoincareInequality C) (hC : 0 ≤ C) {g h : E → ℝ}
    (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h) (hgL : MemLp g 2 μ) (hhL : MemLp h 2 μ)
    (hdg : MemLp (fun x ↦ ‖fderiv ℝ g x‖) 2 μ) (hdh : MemLp (fun x ↦ ‖fderiv ℝ h x‖) 2 μ) :
    |∫ x, (g x - ∫ y, g y ∂μ) * (h x - ∫ y, h y ∂μ) ∂μ| ≤
      C * Real.sqrt (∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖fderiv ℝ h x‖ ^ 2 ∂μ) :=
  hP.abs_covariance_le_of_contDiff_one hC hg hh hgL hhL hdg hdh

/-- **Poincaré covariance inequality for globally Lipschitz functions**. -/
theorem Measure.PoincareInequality.abs_covariance_le_of_lipschitzWith {μ : Measure E}
    [IsProbabilityMeasure μ] {C : ℝ} (hP : μ.PoincareInequality C) (hC : 0 ≤ C)
    {K₁ K₂ : ℝ≥0} {g h : E → ℝ} (hg : LipschitzWith K₁ g) (hh : LipschitzWith K₂ h)
    (hgL : MemLp g 2 μ) (hhL : MemLp h 2 μ) :
    |ProbabilityTheory.covariance g h μ| ≤ C * (K₁ : ℝ) * (K₂ : ℝ) := by
  have h1 := abs_covariance_le_of_variance_le hgL hhL (hP.variance_le_of_lipschitzWith hC hg hgL)
    (hP.variance_le_of_lipschitzWith hC hh hhL)
  rw [Real.sqrt_mul hC, Real.sqrt_mul hC, Real.sqrt_sq K₁.coe_nonneg,
    Real.sqrt_sq K₂.coe_nonneg] at h1
  exact h1.trans_eq (by rw [mul_mul_mul_comm, Real.mul_self_sqrt hC, mul_assoc])

private lemma memLp_two_of_lipschitzWith_strongConvex {κ : ℝ} {V : E → ℝ} (hκ : 0 < κ)
    (hV : StrongConvexOn Set.univ κ V) {K : ℝ≥0} {g : E → ℝ} (hg : LipschitzWith K g) :
    MemLp g 2 (logConcaveMeasure V) := by
  have _ := hV.isProbabilityMeasure_logConcaveMeasure hκ
  refine (((hV.memLp_id_two_logConcaveMeasure hκ).norm.const_mul (K : ℝ)).add
    (memLp_const |g 0|)).mono' hg.continuous.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  have h1 := hg.dist_le_mul x 0; rw [Real.dist_eq, dist_zero_right] at h1
  rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply, id_eq]
  linarith [abs_sub_abs_le_abs_sub (g x) (g 0)]

/-- **Uniformly convex Brascamp--Lieb variance inequality** for `C¹` functions. -/
theorem StrongConvexOn.variance_le_logConcaveMeasure {κ : ℝ} {V : E → ℝ} (hκ : 0 < κ)
    (hV : StrongConvexOn Set.univ κ V) {g : E → ℝ} (hg : ContDiff ℝ 1 g)
    (hgL : MemLp g 2 (logConcaveMeasure V))
    (hdg : MemLp (fun x ↦ ‖fderiv ℝ g x‖) 2 (logConcaveMeasure V)) :
    ProbabilityTheory.variance g (logConcaveMeasure V) ≤
      (1 / κ) * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂logConcaveMeasure V := by
  have _ := hV.isProbabilityMeasure_logConcaveMeasure hκ
  exact (StrongConvexOn.poincareInequality_logConcaveMeasure hκ hV).variance_le_of_contDiff_one
    hg hgL hdg

/-- **Uniformly convex generalized Brascamp--Lieb covariance inequality** (Brascamp--Lieb 1976;
Carlen--Cordero-Erausquin--Lieb 2013). -/
theorem StrongConvexOn.abs_covariance_le_logConcaveMeasure {κ : ℝ} {V : E → ℝ} (hκ : 0 < κ)
    (hV : StrongConvexOn Set.univ κ V) {g h : E → ℝ} (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h)
    (hgL : MemLp g 2 (logConcaveMeasure V)) (hhL : MemLp h 2 (logConcaveMeasure V))
    (hdg : MemLp (fun x ↦ ‖fderiv ℝ g x‖) 2 (logConcaveMeasure V))
    (hdh : MemLp (fun x ↦ ‖fderiv ℝ h x‖) 2 (logConcaveMeasure V)) :
    |ProbabilityTheory.covariance g h (logConcaveMeasure V)| ≤
      (1 / κ) * Real.sqrt (∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂logConcaveMeasure V) *
        Real.sqrt (∫ x, ‖fderiv ℝ h x‖ ^ 2 ∂logConcaveMeasure V) := by
  have _ := hV.isProbabilityMeasure_logConcaveMeasure hκ
  exact (StrongConvexOn.poincareInequality_logConcaveMeasure hκ hV)
    |>.abs_covariance_le_of_contDiff_one (by positivity) hg hh hgL hhL hdg hdh

/-- **Centered-integral uniformly convex Brascamp--Lieb covariance inequality**. -/
theorem StrongConvexOn.abs_integral_mul_sub_le_logConcaveMeasure {κ : ℝ} {V : E → ℝ} (hκ : 0 < κ)
    (hV : StrongConvexOn Set.univ κ V) {g h : E → ℝ} (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h)
    (hgL : MemLp g 2 (logConcaveMeasure V)) (hhL : MemLp h 2 (logConcaveMeasure V))
    (hdg : MemLp (fun x ↦ ‖fderiv ℝ g x‖) 2 (logConcaveMeasure V))
    (hdh : MemLp (fun x ↦ ‖fderiv ℝ h x‖) 2 (logConcaveMeasure V)) :
    |∫ x, (g x - ∫ y, g y ∂logConcaveMeasure V) *
        (h x - ∫ y, h y ∂logConcaveMeasure V) ∂logConcaveMeasure V| ≤
      (1 / κ) * Real.sqrt (∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂logConcaveMeasure V) *
        Real.sqrt (∫ x, ‖fderiv ℝ h x‖ ^ 2 ∂logConcaveMeasure V) :=
  StrongConvexOn.abs_covariance_le_logConcaveMeasure hκ hV hg hh hgL hhL hdg hdh

/-- **Lipschitz variance bound for strongly log-concave measures**. -/
theorem StrongConvexOn.variance_le_of_lipschitzWith {κ : ℝ} {V : E → ℝ} (hκ : 0 < κ)
    (hV : StrongConvexOn Set.univ κ V) {K : ℝ≥0} {g : E → ℝ} (hg : LipschitzWith K g) :
    ProbabilityTheory.variance g (logConcaveMeasure V) ≤ (1 / κ) * (K : ℝ) ^ 2 := by
  have _ := hV.isProbabilityMeasure_logConcaveMeasure hκ
  exact (StrongConvexOn.poincareInequality_logConcaveMeasure hκ hV).variance_le_of_lipschitzWith
    (by positivity) hg (memLp_two_of_lipschitzWith_strongConvex hκ hV hg)

/-- **Lipschitz covariance bound for strongly log-concave measures**. -/
theorem StrongConvexOn.abs_covariance_le_of_lipschitzWith {κ : ℝ} {V : E → ℝ} (hκ : 0 < κ)
    (hV : StrongConvexOn Set.univ κ V) {K₁ K₂ : ℝ≥0} {g h : E → ℝ}
    (hg : LipschitzWith K₁ g) (hh : LipschitzWith K₂ h) :
    |ProbabilityTheory.covariance g h (logConcaveMeasure V)| ≤ (1 / κ) * (K₁ : ℝ) * (K₂ : ℝ) := by
  have _ := hV.isProbabilityMeasure_logConcaveMeasure hκ
  exact (StrongConvexOn.poincareInequality_logConcaveMeasure hκ hV)
    |>.abs_covariance_le_of_lipschitzWith (by positivity) hg hh
      (memLp_two_of_lipschitzWith_strongConvex hκ hV hg)
      (memLp_two_of_lipschitzWith_strongConvex hκ hV hh)

end CovariancePoincare

section HessianInverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Hessian linear operator `H_x : E →ₗ[ℝ] E` of `V : E → ℝ` at `x`. -/
def hessianLin (V : E → ℝ) (x : E) : E →ₗ[ℝ] E :=
  ((InnerProductSpace.toDual ℝ E).symm.toLinearEquiv.toLinearMap).comp
    (fderiv ℝ (fderiv ℝ V) x).toLinearMap

/-- Defining formula for `MeasureTheory.hessianLin`. -/
theorem hessianLin_def (V : E → ℝ) (x : E) :
    hessianLin V x = ((InnerProductSpace.toDual ℝ E).symm.toLinearEquiv.toLinearMap).comp
      (fderiv ℝ (fderiv ℝ V) x).toLinearMap := (rfl)

/-- Pointwise evaluation of `MeasureTheory.hessianLin`. -/
@[simp, grind =] theorem hessianLin_apply (V : E → ℝ) (x v : E) :
    hessianLin V x v = (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ V) x v) := (rfl)

/-- The inner product `⟪hessianLin V x v, w⟫` equals `fderiv ℝ (fderiv ℝ V) x v w`. -/
theorem hessianLin_inner_left (V : E → ℝ) (x v w : E) :
    ⟪hessianLin V x v, w⟫ = fderiv ℝ (fderiv ℝ V) x v w := by
  rw [hessianLin_apply, InnerProductSpace.toDual_symm_apply]

/-- For a `C²` potential `V : E → ℝ`, the Hessian linear operator `hessianLin V x` is symmetric. -/
theorem hessianLin_isSymmetric {V : E → ℝ} (hV : ContDiff ℝ 2 V) (x : E) :
    (hessianLin V x).IsSymmetric := fun v w ↦ by
  rw [hessianLin_inner_left, real_inner_comm, hessianLin_inner_left]
  exact second_derivative_symmetric (fun y ↦ (hV.differentiable (by norm_num) y).hasFDerivAt)
    ((hV.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt v w

/-- The Hessian linear equivalence `E ≃ₗ[ℝ] E` where the Hessian is strictly positive definite. -/
def hessianEquiv (V : E → ℝ) (x : E)
    (hpos : ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ V) x v v) : E ≃ₗ[ℝ] E :=
  LinearEquiv.ofInjectiveEndo (hessianLin V x) <| injective_iff_map_eq_zero _ |>.mpr fun v hv ↦ by
    by_contra hne; have hlt := hpos v hne
    rw [← hessianLin_inner_left, hv, inner_zero_left] at hlt; exact lt_irrefl 0 hlt

/-- Forward action of `MeasureTheory.hessianEquiv`. -/
@[simp, grind =] theorem hessianEquiv_apply (V : E → ℝ) (x : E)
    (hpos : ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ V) x v v) (v : E) :
    hessianEquiv V x hpos v = hessianLin V x v := (rfl)

omit [FiniteDimensional ℝ E] in
/-- Variational inverse Hessian quadratic form
`hessianInvQuad V x u = sSup {2 * ⟪u, v⟫ - D²V(x)(v, v) | v : E}`. -/
def hessianInvQuad (V : E → ℝ) (x u : E) : ℝ :=
  sSup (Set.range fun v : E ↦ 2 * ⟪u, v⟫ - fderiv ℝ (fderiv ℝ V) x v v)

omit [FiniteDimensional ℝ E] in
/-- Defining supremum formula for `MeasureTheory.hessianInvQuad`. -/
theorem hessianInvQuad_def (V : E → ℝ) (x u : E) :
    hessianInvQuad V x u =
      sSup (Set.range fun v : E ↦ 2 * ⟪u, v⟫ - fderiv ℝ (fderiv ℝ V) x v v) := (rfl)

private lemma two_mul_inner_sub_eq_inner_symm {V : E → ℝ} (hV : ContDiff ℝ 2 V) (x : E)
    (hpos : ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ V) x v v) (u v : E) :
    2 * ⟪u, v⟫ - fderiv ℝ (fderiv ℝ V) x v v =
      ⟪u, (hessianEquiv V x hpos).symm u⟫ -
        fderiv ℝ (fderiv ℝ V) x (v - (hessianEquiv V x hpos).symm u)
          (v - (hessianEquiv V x hpos).symm u) := by
  let H := hessianLin V x; let w := (hessianEquiv V x hpos).symm u
  have hsymm := hessianLin_isSymmetric hV x
  have hHw : H w = u := (hessianEquiv V x hpos).apply_symm_apply u
  rw [← hessianLin_inner_left, ← hessianLin_inner_left]
  change 2 * ⟪u, v⟫ - ⟪H v, v⟫ = ⟪u, w⟫ - ⟪H (v - w), v - w⟫
  have h1 : ⟪H (v - w), v - w⟫ = ⟪H v, v⟫ - 2 * ⟪H w, v⟫ + ⟪H w, w⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsymm v w,
      real_inner_comm v (H w)]; ring
  rw [h1, hHw]; ring

/-- **Legendre duality identity**: `hessianInvQuad V x u = ⟪u, (hessianEquiv V x hpos).symm u⟫`. -/
theorem hessianInvQuad_eq_inner_symm {V : E → ℝ} (hV : ContDiff ℝ 2 V) (x : E)
    (hpos : ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ V) x v v) (u : E) :
    hessianInvQuad V x u = ⟪u, (hessianEquiv V x hpos).symm u⟫ := by
  have hle : ∀ r ∈ Set.range (fun v : E ↦ 2 * ⟪u, v⟫ - fderiv ℝ (fderiv ℝ V) x v v),
      r ≤ ⟪u, (hessianEquiv V x hpos).symm u⟫ := by
    rintro r ⟨v, rfl⟩; dsimp only; rw [two_mul_inner_sub_eq_inner_symm hV x hpos u v]
    have : 0 ≤ fderiv ℝ (fderiv ℝ V) x (v - (hessianEquiv V x hpos).symm u)
        (v - (hessianEquiv V x hpos).symm u) := by
      by_cases h0 : v - (hessianEquiv V x hpos).symm u = 0 <;> [simp [h0]; exact (hpos _ h0).le]
    linarith
  rw [hessianInvQuad_def]
  exact le_antisymm (csSup_le (Set.range_nonempty _) hle) (le_csSup ⟨_, hle⟩
    ⟨(hessianEquiv V x hpos).symm u, by simp [two_mul_inner_sub_eq_inner_symm hV x hpos u]⟩)

/-- Variational lower bound `2 * ⟪u, v⟫ - D²V(x)(v, v) ≤ hessianInvQuad V x u`. -/
theorem two_mul_inner_sub_le_hessianInvQuad {V : E → ℝ} (hV : ContDiff ℝ 2 V) (x : E)
    (hpos : ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ V) x v v) (u v : E) :
    2 * ⟪u, v⟫ - fderiv ℝ (fderiv ℝ V) x v v ≤ hessianInvQuad V x u := by
  rw [hessianInvQuad_eq_inner_symm hV x hpos u, two_mul_inner_sub_eq_inner_symm hV x hpos u v]
  have : 0 ≤ fderiv ℝ (fderiv ℝ V) x (v - (hessianEquiv V x hpos).symm u)
      (v - (hessianEquiv V x hpos).symm u) := by
    by_cases h0 : v - (hessianEquiv V x hpos).symm u = 0 <;> [simp [h0]; exact (hpos _ h0).le]
  linarith

/-- Nonnegativity of `hessianInvQuad V x u`. -/
theorem hessianInvQuad_nonneg {V : E → ℝ} (hV : ContDiff ℝ 2 V) (x : E)
    (hpos : ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ V) x v v) (u : E) :
    0 ≤ hessianInvQuad V x u := by
  simpa using two_mul_inner_sub_le_hessianInvQuad hV x hpos u 0

omit [FiniteDimensional ℝ E] in
/-- Upper bound `hessianInvQuad V x u ≤ κ⁻¹ * ‖u‖ ^ 2` when `κ * ‖v‖ ^ 2 ≤ D²V(x)(v, v)`. -/
theorem hessianInvQuad_le_inv_mul_norm_sq {V : E → ℝ} {κ : ℝ} (hκ : 0 < κ) (x : E)
    (hhess : ∀ v : E, κ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v) (u : E) :
    hessianInvQuad V x u ≤ κ⁻¹ * ‖u‖ ^ 2 := by
  rw [hessianInvQuad_def]; refine csSup_le (Set.range_nonempty _) ?_; rintro r ⟨v, rfl⟩
  have := real_inner_le_norm u v; have := hhess v
  have : 0 ≤ κ * (‖v‖ - κ⁻¹ * ‖u‖) ^ 2 := by positivity
  have : κ * (‖v‖ - κ⁻¹ * ‖u‖) ^ 2 = κ * ‖v‖ ^ 2 - 2 * ‖u‖ * ‖v‖ + κ⁻¹ * ‖u‖ ^ 2 := by
    field_simp [hκ.ne']; ring
  linarith

/-- Quadratic scaling `hessianInvQuad V x (a • u) = a ^ 2 * hessianInvQuad V x u`. -/
theorem hessianInvQuad_smul {V : E → ℝ} (hV : ContDiff ℝ 2 V) (x : E)
    (hpos : ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ V) x v v) (a : ℝ) (u : E) :
    hessianInvQuad V x (a • u) = a ^ 2 * hessianInvQuad V x u := by
  rw [hessianInvQuad_eq_inner_symm hV x hpos, hessianInvQuad_eq_inner_symm hV x hpos,
    map_smul, inner_smul_left, inner_smul_right, conj_trivial]; ring

/-- Quadratic triangle inequality `hessianInvQuad V x (u + w) ≤ 2 Q(u) + 2 Q(w)`. -/
theorem hessianInvQuad_add_le {V : E → ℝ} (hV : ContDiff ℝ 2 V) (x : E)
    (hpos : ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ V) x v v) (u w : E) :
    hessianInvQuad V x (u + w) ≤ 2 * hessianInvQuad V x u + 2 * hessianInvQuad V x w := by
  have := hessianInvQuad_nonneg hV x hpos (u - w)
  have : hessianInvQuad V x (u + w) + hessianInvQuad V x (u - w) =
      2 * hessianInvQuad V x u + 2 * hessianInvQuad V x w := by
    simp only [hessianInvQuad_eq_inner_symm hV x hpos, map_add, map_sub, inner_add_left,
      inner_add_right, inner_sub_left, inner_sub_right]; ring
  linarith

/-- Continuity of `x ↦ hessianInvQuad V x (w x)` for `C²` strictly convex `V` and continuous `w`. -/
theorem continuous_hessianInvQuad_comp {V : E → ℝ} (hV : ContDiff ℝ 2 V)
    (hpos : ∀ x v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ V) x v v)
    {w : E → E} (hw : Continuous w) :
    Continuous (fun x : E ↦ hessianInvQuad V x (w x)) := by
  let A : E → (E →L[ℝ] E) := fun x ↦
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ V) x)
  have hA_cont : Continuous A :=
    ((ContinuousLinearMap.compL ℝ E (StrongDual ℝ E) E)
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap).continuous.comp
      ((hV.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero)
  let uA (x : E) : (E →L[ℝ] E)ˣ := ⟨A x,
    (hessianEquiv V x (hpos x)).symm.toLinearMap.toContinuousLinearMap,
    by ext v; exact (hessianEquiv V x (hpos x)).apply_symm_apply v,
    by ext v; exact (hessianEquiv V x (hpos x)).symm_apply_apply v⟩
  have hinv_cont : Continuous (fun x : E ↦ Ring.inverse (A x)) :=
    continuous_iff_continuousAt.mpr fun x ↦ ContinuousAt.comp (g := Ring.inverse) (f := A)
      (by simpa only [show (uA x : E →L[ℝ] E) = A x from rfl] using
        NormedRing.inverse_continuousAt (uA x)) hA_cont.continuousAt
  rw [show (fun x : E ↦ hessianInvQuad V x (w x)) = fun x ↦ ⟪w x, (Ring.inverse (A x)) (w x)⟫ from
    funext fun x ↦ by
      rw [hessianInvQuad_eq_inner_symm hV x (hpos x), show A x = (uA x : E →L[ℝ] E) from rfl,
        Ring.inverse_unit]; rfl]
  exact hw.inner (hinv_cont.clm_apply hw)

end HessianInverse

section BrascampLiebHelpers

private lemma hasDerivAt_line_fderiv2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : E → ℝ} (hW : ContDiff ℝ 2 W) (x u : E) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ W (x + r • u)) (fderiv ℝ W (x + s • u) u) s ∧
      HasDerivAt (fun r : ℝ ↦ fderiv ℝ W (x + r • u) u)
        (fderiv ℝ (fderiv ℝ W) (x + s • u) u u) s := by
  have hγ : HasDerivAt (fun r : ℝ ↦ x + r • u) u s :=
    (((hasDerivAt_id' s).smul_const u).const_add x).congr_deriv (one_smul ℝ u)
  exact ⟨(hW.differentiable (by norm_num) (x + s • u)).hasFDerivAt.comp_hasDerivAt s hγ,
    (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp_hasDerivAt s
      (((hW.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
        (x + s • u)).hasFDerivAt.comp_hasDerivAt s hγ)⟩

private lemma midpoint_excess_lower_of_fderiv2_ge_seg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {W : E → ℝ} (hW : ContDiff ℝ 2 W) {z h : E} {c : ℝ}
    (hc : ∀ s ∈ Set.Icc (-1 : ℝ) 1, c ≤ fderiv ℝ (fderiv ℝ W) (z + s • h) h h) :
    c / 2 ≤ (W (z + h) + W (z - h)) / 2 - W z := by
  let φ : ℝ → ℝ := fun s ↦ W (z + s • h) - (c / 2) * s ^ 2
  let φ' : ℝ → ℝ := fun s ↦ fderiv ℝ W (z + s • h) h - c * s
  have hφ (s : ℝ) : HasDerivAt φ (φ' s) s :=
    (hasDerivAt_line_fderiv2 hW z h s).1.sub
      (((hasDerivAt_pow 2 s).const_mul (c / 2)).congr_deriv (by simp; ring))
  have hφ' (s : ℝ) : HasDerivAt φ' (fderiv ℝ (fderiv ℝ W) (z + s • h) h h - c) s :=
    (hasDerivAt_line_fderiv2 hW z h s).2.sub (by simpa using (hasDerivAt_id s).const_mul c)
  have hconv := convexOn_of_hasDerivWithinAt2_nonneg (f := φ) (f' := φ')
    (f'' := fun s ↦ fderiv ℝ (fderiv ℝ W) (z + s • h) h h - c) (convex_Icc (-1) 1)
    (fun s _ ↦ (hφ s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hφ s).hasDerivWithinAt) (fun s _ ↦ (hφ' s).hasDerivWithinAt)
    fun s hs ↦ sub_nonneg.mpr (hc s (interior_subset hs))
  have hmid := hconv.2 (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 0 by norm_num] at hmid
  simp only [φ, smul_eq_mul, zero_smul, add_zero, zero_pow two_ne_zero, mul_zero, sub_zero,
    one_smul, neg_smul, ← sub_eq_add_neg, one_pow, mul_one, neg_sq] at hmid
  linarith

private lemma midpoint_excess_lower_exterior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V : E → ℝ} (hV : ContDiff ℝ 2 V)
    (hnn : ∀ x v : E, 0 ≤ fderiv ℝ (fderiv ℝ V) x v v) {R m : ℝ}
    (hm : ∀ p ∈ Metric.closedBall (0 : E) (R + 2), ∀ u : E, ‖u‖ = 1 →
      m ≤ fderiv ℝ (fderiv ℝ V) p u u)
    {x z : E} (hx : ‖x‖ ≤ R) (hz : R + 1 < ‖z‖) :
    m / 4 ≤ (V x + V (2 • z - x)) / 2 - V z := by
  let r : ℝ := ‖z - x‖
  have hr_gt : 1 < r := by
    have : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by simpa [sub_add_cancel] using norm_add_le (z - x) x
    change 1 < ‖z - x‖; linarith
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt
  let u : E := r⁻¹ • (z - x)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
  let φ : ℝ → ℝ := fun s ↦ V (x + s • u); let φ' : ℝ → ℝ := fun s ↦ fderiv ℝ V (x + s • u) u
  have hφ_d (s : ℝ) : HasDerivAt φ (φ' s) s := (hasDerivAt_line_fderiv2 hV x u s).1
  have hφ'_d (s : ℝ) : HasDerivAt φ' (fderiv ℝ (fderiv ℝ V) (x + s • u) u u) s :=
    (hasDerivAt_line_fderiv2 hV x u s).2
  have hφ'_mono : Monotone φ' := monotone_of_deriv_nonneg (fun s ↦ (hφ'_d s).differentiableAt)
    fun s ↦ by rw [(hφ'_d s).deriv]; exact hnn (x + s • u) u
  have hmvt {a b : ℝ} (hab : a < b) : ∃ c ∈ Set.Ioo a b, φ' c = (φ b - φ a) / (b - a) :=
    exists_hasDerivAt_eq_slope φ φ' hab
      (fun s _ ↦ (hφ_d s).continuousAt.continuousWithinAt) (fun s _ ↦ hφ_d s)
  obtain ⟨c₁, hc₁, hce₁⟩ := hmvt (by linarith : r < 2 * r)
  have hright : φ' r * r ≤ φ (2 * r) - φ r := by
    have h := hφ'_mono hc₁.1.le
    rwa [hce₁, show 2 * r - r = r by ring, le_div_iff₀ hr_pos] at h
  obtain ⟨c₂, hc₂, hce₂⟩ := hmvt hr_gt
  have hmid_seg : φ r - φ 1 ≤ φ' r * (r - 1) := by
    have h := hφ'_mono hc₂.2.le; rwa [hce₂, div_le_iff₀ (by linarith : 0 < r - 1)] at h
  let ψ : ℝ → ℝ := fun s ↦ φ s - (m / 2) * (1 - s) ^ 2
  let ψ' : ℝ → ℝ := fun s ↦ φ' s + m * (1 - s)
  have hψ (s : ℝ) : HasDerivAt ψ (ψ' s) s :=
    ((hφ_d s).sub ((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).pow 2).const_mul
      (m / 2))).congr_deriv (by simp; ring)
  have hψ' (s : ℝ) : HasDerivAt ψ' (fderiv ℝ (fderiv ℝ V) (x + s • u) u u - m) s :=
    ((hφ'_d s).add (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).const_mul m))
      |>.congr_deriv (by ring)
  have hψ'_mono : MonotoneOn ψ' (Set.Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun s _ ↦ (hψ' s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hψ' s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
      rw [(hψ' s).deriv]; have hs' := interior_subset hs
      refine sub_nonneg.mpr (hm (x + s • u) ?_ u hu_norm)
      rw [Metric.mem_closedBall, dist_zero_right]
      have : ‖x + s • u‖ ≤ ‖x‖ + s := by
        simpa [norm_smul, Real.norm_of_nonneg hs'.1, hu_norm] using norm_add_le x (s • u)
      linarith [hs'.2]
  obtain ⟨c₃, hc₃, hce₃⟩ := exists_hasDerivAt_eq_slope ψ ψ' zero_lt_one
    (fun s _ ↦ (hψ s).continuousAt.continuousWithinAt) (fun s _ ↦ hψ s)
  have hunit_seg := hψ'_mono ⟨hc₃.1.le, hc₃.2.le⟩ ⟨zero_le_one, le_refl 1⟩ hc₃.2.le
  simp only [hce₃, ψ, ψ', sub_self, zero_pow two_ne_zero, mul_zero, sub_zero, mul_one, one_pow,
    div_one, add_zero] at hunit_seg
  have h1r := hφ'_mono hr_gt.le
  have hγr : x + r • u = z := by
    simp only [u, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, add_sub_cancel]
  have hγ2r : x + (2 * r) • u = 2 • z - x := by
    simp only [u, smul_smul, mul_assoc, mul_inv_cancel₀ hr_pos.ne', mul_one]; module
  simpa only [φ, zero_smul, add_zero, hγr, hγ2r] using (by linarith :
    m / 4 ≤ (φ 0 + φ (2 * r)) / 2 - φ r)

private lemma sq_le_exp_add_exp_neg_sub_two (x : ℝ) :
    x ^ 2 ≤ Real.exp x + Real.exp (-x) - 2 := by
  have hid (s : ℝ) :
      (Real.exp (s / 2) - Real.exp (-(s / 2))) ^ 2 = Real.exp s + Real.exp (-s) - 2 := by
    rw [sub_sq, sq, sq, mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
      add_halves, add_neg_cancel, Real.exp_zero, show -(s / 2) + -(s / 2) = -s by ring]; ring
  let g : ℝ → ℝ := fun s ↦ Real.exp s - Real.exp (-s) - 2 * s
  have hg (s : ℝ) : HasDerivAt g (Real.exp s + Real.exp (-s) - 2) s :=
    (((Real.hasDerivAt_exp s).sub (by simpa using (hasDerivAt_neg s).exp)).sub
      (by simpa using (hasDerivAt_id s).const_mul 2)).congr_deriv (by ring)
  have hg_mono : Monotone g := monotone_of_deriv_nonneg (fun s ↦ (hg s).differentiableAt)
    fun s ↦ by rw [(hg s).deriv, ← hid s]; exact sq_nonneg _
  have habs : |x| ≤ Real.exp (|x| / 2) - Real.exp (-(|x| / 2)) := by
    have h0 := hg_mono (by positivity : (0 : ℝ) ≤ |x| / 2)
    simp only [g, Real.exp_zero, neg_zero, sub_self, mul_zero] at h0; linarith
  have hsq := pow_le_pow_left₀ (abs_nonneg x) habs 2; rw [sq_abs, hid |x|] at hsq
  rcases le_total 0 x with hx | hx
  · rwa [abs_of_nonneg hx] at hsq
  · rw [abs_of_nonpos hx, neg_neg, add_comm] at hsq; exact hsq

/-- Pointwise quadratic-rescaling limit for the Bobkov--Ledoux variational envelope `S t z`. -/
private lemma tendsto_sup_div_sq_invHessian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V g : E → ℝ} (hV : ContDiff ℝ 2 V)
    (hpos : ∀ x v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ V) x v v)
    (hg : ContDiff ℝ 1 g) {R L m₂ t₀ : ℝ} (hL_nn : 0 ≤ L) (hm₂_pos : 0 < m₂) (ht₀_pos : 0 < t₀)
    (ht₀_L : t₀ * L < m₂ / 2)
    (hΔg_lip : ∀ z h : E, |(g (z + h) - g (z - h)) / 2| ≤ L * ‖h‖)
    (hΦ_small : ∀ z h : E, ‖z‖ ≤ R + 1 → ‖h‖ ≤ 1 →
      (m₂ / 2) * ‖h‖ ^ 2 ≤ (V (z + h) + V (z - h)) / 2 - V z)
    (hΦ_large : ∀ z h : E, ‖z‖ ≤ R + 1 → 1 < ‖h‖ →
      (m₂ / 2) * ‖h‖ ≤ (V (z + h) + V (z - h)) / 2 - V z)
    (hS_bdd : ∀ t : ℝ, 0 ≤ t → ∀ z : E, BddAbove (Set.range fun h : E ↦
      t * ((g (z + h) - g (z - h)) / 2) - ((V (z + h) + V (z - h)) / 2 - V z)))
    {z : E} (hz : ‖z‖ ≤ R + 1) :
    Tendsto (fun t : ℝ ↦ sSup (Set.range fun h : E ↦
      t * ((g (z + h) - g (z - h)) / 2) - ((V (z + h) + V (z - h)) / 2 - V z)) / t ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 2 : ℝ) * hessianInvQuad V z (gradient g z))) := by
  let Δg : E → E → ℝ := fun z h ↦ (g (z + h) - g (z - h)) / 2
  let Φ : E → E → ℝ := fun z h ↦ (V (z + h) + V (z - h)) / 2 - V z
  let S : ℝ → E → ℝ := fun t z ↦ sSup (Set.range fun h : E ↦ t * Δg z h - Φ z h)
  rw [Metric.tendsto_nhds]; intro ε hε
  let K_r : ℝ := 2 * L / m₂; have hKr_nn : 0 ≤ K_r := by dsimp [K_r]; positivity
  let w₀ : E := (hessianEquiv V z (hpos z)).symm (gradient g z)
  have hQ_eq := hessianInvQuad_eq_inner_symm hV z (hpos z) (gradient g z)
  have hHw₀ : hessianLin V z w₀ = gradient g z := (hessianEquiv V z (hpos z)).apply_symm_apply _
  let M_rad : ℝ := max K_r ‖w₀‖ + 1
  have hMrad_pos : 0 < M_rad := by dsimp [M_rad]; positivity
  have hM1 : 1 ≤ M_rad := by dsimp [M_rad]; linarith [le_max_of_le_left (c := ‖w₀‖) hKr_nn]
  let η : ℝ := ε / (2 * M_rad ^ 2); have hη_pos : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp
    (hg.continuous_fderiv one_ne_zero).continuousAt η hη_pos
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp
    ((hV.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).continuousAt η hη_pos
  let δ : ℝ := min 1 (min δ₁ δ₂); have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  let t₁ : ℝ := min t₀ (δ / M_rad); have ht₁_pos : 0 < t₁ := by dsimp [t₁]; positivity
  have hΔg_err {h : E} (hh : ‖h‖ < δ) : |Δg z h - ⟪gradient g z, h⟫| ≤ η * ‖h‖ := by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun y ↦ g y - fderiv ℝ g z y)
      (fun y _ ↦ ((hg.differentiable one_ne_zero y).hasFDerivAt.sub
        (fderiv ℝ g z).hasFDerivAt).hasFDerivWithinAt)
      (fun y hy ↦ by
        have hy' : ‖y - z‖ ≤ ‖h‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
        simpa [dist_eq_norm] using (hδ₁ (by
          rw [dist_eq_norm]
          exact (hy'.trans_lt hh).trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le)
      (convex_closedBall z ‖h‖)
      (by rw [Metric.mem_closedBall, dist_eq_norm, show z - h - z = -h by abel, norm_neg])
      (by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left])
    have hgrad : fderiv ℝ g z h = ⟪gradient g z, h⟫ := by
      rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply]
    rw [show (g (z + h) - fderiv ℝ g z (z + h)) - (g (z - h) - fderiv ℝ g z (z - h)) =
        (g (z + h) - g (z - h)) - 2 * ⟪gradient g z, h⟫ by
          simp only [map_add, map_sub, hgrad]; ring,
      show (z + h) - (z - h) = (2 : ℝ) • h by module, norm_smul,
      Real.norm_of_nonneg zero_le_two, Real.norm_eq_abs] at hmvt
    rw [show Δg z h - ⟪gradient g z, h⟫ = ((g (z + h) - g (z - h)) - 2 * ⟪gradient g z, h⟫) / 2
      by dsimp [Δg]; ring, abs_div, abs_two]; linarith
  have hΦ_err {h : E} (hh : ‖h‖ < δ) :
      |Φ z h - (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ V) z h h| ≤ (η / 2) * ‖h‖ ^ 2 := by
    have hseg (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
        |fderiv ℝ (fderiv ℝ V) (z + s • h) h h - fderiv ℝ (fderiv ℝ V) z h h| ≤ η * ‖h‖ ^ 2 := by
      have hclm : ‖fderiv ℝ (fderiv ℝ V) (z + s • h) - fderiv ℝ (fderiv ℝ V) z‖ ≤ η := by
        simpa [dist_eq_norm] using (hδ₂ (by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
          exact ((mul_le_mul_of_nonneg_right (abs_le.mpr hs) (norm_nonneg _)).trans_eq
            (one_mul _)).trans_lt (hh.trans_le ((min_le_right _ _).trans (min_le_right _ _))))).le
      rw [show fderiv ℝ (fderiv ℝ V) (z + s • h) h h - fderiv ℝ (fderiv ℝ V) z h h =
          ((fderiv ℝ (fderiv ℝ V) (z + s • h) - fderiv ℝ (fderiv ℝ V) z) h) h by simp,
        ← Real.norm_eq_abs]
      have := (ContinuousLinearMap.le_opNorm _ h).trans (mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.le_opNorm _ h).trans (mul_le_mul_of_nonneg_right hclm
          (norm_nonneg h))) (norm_nonneg h))
      linarith [show η * ‖h‖ * ‖h‖ = η * ‖h‖ ^ 2 by ring]
    have hlb := midpoint_excess_lower_of_fderiv2_ge_seg hV (z := z) (h := h)
      (c := fderiv ℝ (fderiv ℝ V) z h h - η * ‖h‖ ^ 2) fun s hs ↦ by
        linarith [(abs_le.mp (hseg s hs)).1]
    have hub := midpoint_excess_lower_of_fderiv2_ge_seg hV.neg (z := z) (h := h)
      (c := -(fderiv ℝ (fderiv ℝ V) z h h + η * ‖h‖ ^ 2)) fun s hs ↦ by
        have h1 : fderiv ℝ (fun y ↦ -V y) = fun y ↦ -fderiv ℝ V y := funext fun _ ↦ fderiv_fun_neg
        rw [show fderiv ℝ (fderiv ℝ (fun y ↦ -V y)) (z + s • h) h h =
          -fderiv ℝ (fderiv ℝ V) (z + s • h) h h by rw [h1, fderiv_fun_neg]; simp]
        linarith [(abs_le.mp (hseg s hs)).2]
    rw [abs_le]; dsimp only [Φ]; constructor <;> linarith
  have herr_bound {a : ℝ} (ha0 : 0 ≤ a) (haM : a < M_rad) : η * a + (η / 2) * a ^ 2 < ε := by
    have : a ≤ M_rad ^ 2 := by nlinarith
    have : a ^ 2 < M_rad ^ 2 := sq_lt_sq' (by linarith) haM
    have : η * M_rad ^ 2 + (η / 2) * M_rad ^ 2 = (3 / 4 : ℝ) * ε := by
      dsimp [η]; field_simp [hMrad_pos.ne']; ring
    nlinarith
  filter_upwards [Ioo_mem_nhdsGT ht₁_pos] with t ht
  have ht0 : 0 < t := ht.1; have ht_t0 : t < t₀ := ht.2.trans_le (min_le_left _ _)
  have ht_δ : t * M_rad < δ := (lt_div_iff₀ hMrad_pos).mp (ht.2.trans_le (min_le_right _ _))
  rw [Real.dist_eq, abs_lt]; constructor
  · have htw_lt : ‖t • w₀‖ < δ := by
      rw [norm_smul, Real.norm_of_nonneg ht0.le]
      exact (mul_le_mul_of_nonneg_left
        ((le_max_right K_r ‖w₀‖).trans (by dsimp [M_rad]; linarith)) ht0.le).trans_lt ht_δ
    have h1 := (abs_le.mp (hΔg_err htw_lt)).1; have h2 := (abs_le.mp (hΦ_err htw_lt)).2
    have hle_S := le_csSup (hS_bdd t ht0.le z) ⟨t • w₀, rfl⟩
    have hquad : fderiv ℝ (fderiv ℝ V) z (t • w₀) (t • w₀) = t ^ 2 * ⟪gradient g z, w₀⟫ := by
      simp only [map_smul, smul_apply, smul_eq_mul, ← hessianLin_inner_left, hHw₀]; ring
    have hnorm_tw : ‖t • w₀‖ = t * ‖w₀‖ := by rw [norm_smul, Real.norm_of_nonneg ht0.le]
    rw [inner_smul_right, hnorm_tw] at h1; rw [hquad, hnorm_tw] at h2
    have : (1 / 2 : ℝ) * hessianInvQuad V z (gradient g z) -
        (η * ‖w₀‖ + (η / 2) * ‖w₀‖ ^ 2) ≤ S t z / t ^ 2 := by
      rw [hQ_eq, le_div_iff₀ (sq_pos_of_pos ht0)]; dsimp only [S, Δg, Φ] at hle_S h1 h2 ⊢; nlinarith
    linarith [herr_bound (norm_nonneg w₀) (by dsimp [M_rad]; linarith [le_max_right K_r ‖w₀‖])]
  · have hS_ub : S t z / t ^ 2 ≤ (1 / 2 : ℝ) * hessianInvQuad V z (gradient g z) +
        (η * K_r + (η / 2) * K_r ^ 2) := by
      rw [div_le_iff₀ (sq_pos_of_pos ht0)]
      refine csSup_le (Set.range_nonempty _) ?_; rintro r ⟨h, rfl⟩; dsimp only
      by_cases hneg : t * Δg z h - Φ z h ≤ 0
      · have := hessianInvQuad_nonneg hV z (hpos z) (gradient g z)
        exact hneg.trans (by positivity)
      · push Not at hneg
        have hΔ : t * Δg z h ≤ t * (L * ‖h‖) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hΔg_lip z h)) ht0.le
        have hh_le1 : ‖h‖ ≤ 1 := by
          by_contra hh1; push Not at hh1
          have hΦl : (m₂ / 2) * ‖h‖ ≤ Φ z h := hΦ_large z h hz hh1
          have := mul_le_mul_of_nonneg_right ht_t0.le hL_nn
          nlinarith [norm_nonneg h]
        have hh_Kr : ‖h‖ ≤ K_r * t := by
          have hΦs : (m₂ / 2) * ‖h‖ ^ 2 ≤ Φ z h := hΦ_small z h hz hh_le1
          by_cases hh0 : ‖h‖ = 0
          · rw [hh0]; positivity
          · have h2 := le_of_mul_le_mul_right
              (by nlinarith : (m₂ / 2) * ‖h‖ * ‖h‖ ≤ t * L * ‖h‖)
              (lt_of_le_of_ne (norm_nonneg h) (Ne.symm hh0))
            dsimp [K_r]; rw [div_mul_eq_mul_div, le_div_iff₀ hm₂_pos]; linarith
        have hh_lt : ‖h‖ < δ := (hh_Kr.trans_eq (mul_comm _ _)).trans_lt
          ((mul_le_mul_of_nonneg_left
            ((le_max_left K_r ‖w₀‖).trans (by dsimp [M_rad]; linarith)) ht0.le).trans_lt ht_δ)
        have h1 := (abs_le.mp (hΔg_err hh_lt)).2; have h2 := (abs_le.mp (hΦ_err hh_lt)).1
        have hvar := two_mul_inner_sub_le_hessianInvQuad hV z (hpos z) (gradient g z) (t⁻¹ • h)
        have hvar_scaled : t * ⟪gradient g z, h⟫ - (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ V) z h h ≤
            (1 / 2 : ℝ) * hessianInvQuad V z (gradient g z) * t ^ 2 := by
          simp only [inner_smul_right, map_smul, smul_apply, smul_eq_mul] at hvar
          have := mul_le_mul_of_nonneg_right hvar (by positivity : 0 ≤ (1 / 2 : ℝ) * t ^ 2)
          have : (2 * (t⁻¹ * ⟪gradient g z, h⟫) -
              t⁻¹ * (t⁻¹ * fderiv ℝ (fderiv ℝ V) z h h)) * ((1 / 2 : ℝ) * t ^ 2) =
              t * ⟪gradient g z, h⟫ - (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ V) z h h := by
            field_simp [ht0.ne']
          linarith
        have he1 : t * (Δg z h - ⟪gradient g z, h⟫) ≤ η * K_r * t ^ 2 := by
          have := mul_le_mul_of_nonneg_left
            (h1.trans (mul_le_mul_of_nonneg_left hh_Kr hη_pos.le)) ht0.le; linarith
        have he2 : (η / 2) * ‖h‖ ^ 2 ≤ (η / 2) * K_r ^ 2 * t ^ 2 := by
          have hsq : ‖h‖ ^ 2 ≤ K_r ^ 2 * t ^ 2 := by
            have := pow_le_pow_left₀ (norm_nonneg h) hh_Kr 2; nlinarith
          have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ η / 2); linarith
        linarith
    linarith [herr_bound hKr_nn (by dsimp [M_rad]; linarith [le_max_left K_r ‖w₀‖])]

private lemma prekopa_leindler_exp_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V g₀ S_t : E → ℝ} (hVc : Continuous V)
    (hV_int : Integrable (fun x : E ↦ Real.exp (-V x)) volume) (hg₀_cont : Continuous g₀)
    {M₀ t : ℝ} (ht0 : 0 < t) (hg0_bdd : ∀ x, |g₀ x| ≤ 2 * M₀) (hS_meas : Measurable S_t)
    (hS_le : ∀ z, S_t z ≤ t * M₀)
    (hpt_exp : ∀ z h : E, t * ((g₀ (z + h) - g₀ (z - h)) / 2) -
      ((V (z + h) + V (z - h)) / 2 - V z) ≤ S_t z) :
    (∫ x, Real.exp (t * g₀ x) ∂logConcaveMeasure V) *
        (∫ y, Real.exp (-(t * g₀ y)) ∂logConcaveMeasure V) ≤
      (∫ z, Real.exp (S_t z) ∂logConcaveMeasure V) ^ 2 := by
  let μ := logConcaveMeasure V; let Z : ℝ := logConcavePartition V
  have hZ_eq : Z = ∫ x, Real.exp (-V x) ∂volume := logConcavePartition_def V
  have hZ_pos : 0 < Z := hZ_eq.symm ▸ integral_pos_of_integrable_nonneg_ne_zero
    (Real.continuous_exp.comp hVc.neg) hV_int (fun _ ↦ (Real.exp_pos _).le)
    (x := 0) (Real.exp_pos _).ne'
  have hPL := (Measure.hasPrekopaLeindler_def (volume : Measure E) (1 / 2 : ℝ)).mp
    (TauCeti.hasPrekopaLeindler_volume E (by norm_num) (by norm_num))
    (f := fun x ↦ ENNReal.ofReal (Real.exp (t * g₀ x) * Real.exp (-V x)))
    (g := fun y ↦ ENNReal.ofReal (Real.exp (-(t * g₀ y)) * Real.exp (-V y)))
    (h := fun z ↦ ENNReal.ofReal (Real.exp (S_t z) * Real.exp (-V z)))
    (((Real.continuous_exp.comp (continuous_const.mul hg₀_cont)).mul
      (Real.continuous_exp.comp hVc.neg)).measurable.ennreal_ofReal)
    (((Real.continuous_exp.comp (continuous_const.mul hg₀_cont).neg).mul
      (Real.continuous_exp.comp hVc.neg)).measurable.ennreal_ofReal)
    ((hS_meas.exp.mul (Real.continuous_exp.comp hVc.neg).measurable).ennreal_ofReal)
    (fun x y ↦ by
      let z : E := (1 / 2 : ℝ) • (x + y); let h : E := (1 / 2 : ℝ) • (x - y)
      rw [show (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y = z by dsimp [z]; module]
      have hS_ge := hpt_exp z h
      have hexp_eq : (t * g₀ x - V x) * (1 - (1 / 2 : ℝ)) + (-(t * g₀ y) - V y) * (1 / 2 : ℝ) =
          t * ((g₀ (z + h) - g₀ (z - h)) / 2) - ((V (z + h) + V (z - h)) / 2 - V z) - V z := by
        rw [show x = z + h by dsimp [z, h]; module, show y = z - h by dsimp [z, h]; module]; ring
      simp only [← Real.exp_add, ← sub_eq_add_neg]
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num),
        ← Real.exp_mul, ← Real.exp_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith)))
  have h_tilt (w : E → ℝ) (hw_m : Measurable w) {B : ℝ} (hw_bdd : ∀ z, w z ≤ B) :
      ∫⁻ z, ENNReal.ofReal (Real.exp (w z) * Real.exp (-V z)) ∂volume =
        ENNReal.ofReal (Z * ∫ z, Real.exp (w z) ∂μ) := by
    have hw_int : Integrable (fun z ↦ Real.exp (w z) * Real.exp (-V z)) volume :=
      (hV_int.const_mul (Real.exp B)).mono'
        (hw_m.exp.mul (Real.continuous_exp.comp hVc.neg).measurable).aestronglyMeasurable
        (.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hw_bdd z)) (Real.exp_pos _).le)
    rw [← ofReal_integral_eq_lintegral_ofReal hw_int
      (.of_forall fun _ ↦ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le)]
    congr 1
    rw [show μ = (volume : Measure E).tilted (fun x ↦ -V x) from logConcaveMeasure_eq_tilted_neg V,
      integral_tilted]
    simp only [smul_eq_mul, ← hZ_eq]
    rw [show (fun z ↦ (Real.exp (-V z) / Z) * Real.exp (w z)) =
        fun z ↦ Z⁻¹ * (Real.exp (w z) * Real.exp (-V z)) from funext fun _ ↦ by ring,
      integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hZ_pos.ne', one_mul]
  rw [h_tilt (fun x ↦ t * g₀ x) (continuous_const.mul hg₀_cont).measurable (B := t * (2 * M₀))
        (fun x ↦ mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hg0_bdd x)) ht0.le),
      h_tilt (fun y ↦ -(t * g₀ y)) (continuous_const.mul hg₀_cont).neg.measurable
        (B := t * (2 * M₀)) (fun y ↦ by nlinarith [(neg_le_abs _).trans (hg0_bdd y)]),
      h_tilt S_t hS_meas (B := t * M₀) hS_le] at hPL
  have hnn (f : E → ℝ) : 0 ≤ Z * ∫ x, Real.exp (f x) ∂μ :=
    mul_nonneg hZ_pos.le (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
  rw [ENNReal.ofReal_rpow_of_nonneg (hnn _) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (hnn _) (by norm_num),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (hnn _) _)] at hPL
  have hreal := (ENNReal.ofReal_le_ofReal_iff (hnn _)).mp hPL
  rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num] at hreal
  have hsq_real := pow_le_pow_left₀
    (mul_nonneg (Real.rpow_nonneg (hnn _) _) (Real.rpow_nonneg (hnn _) _)) hreal 2
  rw [mul_pow, ← Real.rpow_mul_natCast (hnn _), ← Real.rpow_mul_natCast (hnn _),
    show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one, Real.rpow_one, mul_pow] at hsq_real
  have hZ2 : Z ^ 2 * ((∫ x, Real.exp (t * g₀ x) ∂μ) * ∫ y, Real.exp (-(t * g₀ y)) ∂μ) ≤
      Z ^ 2 * (∫ z, Real.exp (S_t z) ∂μ) ^ 2 := by
    nlinarith [hsq_real]
  exact le_of_mul_le_mul_left hZ2 (sq_pos_of_pos hZ_pos)

end BrascampLiebHelpers

section BrascampLiebHessian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Full Hessian-weighted Brascamp--Lieb variance inequality for compactly supported `C¹`
functions** (Brascamp--Lieb 1976 Thm. 4.1; Bobkov--Ledoux 2000 Prop. 2.1). -/
theorem variance_le_integral_invHessian_of_hasCompactSupport {V : E → ℝ}
    (hV : ContDiff ℝ 2 V)
    (hpos : ∀ x v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ V) x v v)
    (hV_int : Integrable (fun x : E ↦ Real.exp (-V x)) volume)
    {g : E → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    ProbabilityTheory.variance g (logConcaveMeasure V) ≤
      ∫ x, hessianInvQuad V x (gradient g x) ∂logConcaveMeasure V := by
  let μ : Measure E := logConcaveMeasure V
  have hprob : IsProbabilityMeasure μ := by
    rw [show μ = (volume : Measure E).tilted (fun x ↦ -V x) from logConcaveMeasure_eq_tilted_neg V]
    exact isProbabilityMeasure_tilted hV_int
  have hnn (x v : E) : 0 ≤ fderiv ℝ (fderiv ℝ V) x v v := by
    by_cases hv : v = 0 <;> [simp [hv]; exact (hpos x v hv).le]
  cases subsingleton_or_nontrivial E with
  | inl hsub =>
    rw [show g = fun _ ↦ g 0 from funext fun x ↦ congrArg g (Subsingleton.elim x 0),
      ← ProbabilityTheory.covariance_self aestronglyMeasurable_const.aemeasurable,
      ProbabilityTheory.covariance_const_left]
    exact integral_nonneg fun x ↦ hessianInvQuad_nonneg hV x (hpos x) _
  | inr hnt =>
    have hV_conv : ConvexOn ℝ Set.univ V := strongConvexOn_zero.mp
      (Measure.strongConvexOn_univ_of_fderiv2_ge hV fun x v ↦ by simpa using hnn x v)
    obtain ⟨R₀, hR₀⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : E)
    let R : ℝ := max R₀ 0; have hR_nn : 0 ≤ R := le_max_right _ _
    have hzero_out (x : E) (hx : R < ‖x‖) : g x = 0 := by
      by_contra hne
      have hmem := hR₀ (subset_tsupport g hne)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem; linarith [le_max_left R₀ 0]
    obtain ⟨M₀, hM₀⟩ := hgc.exists_bound_of_continuous hg.continuous
    have hM₀_nn : 0 ≤ M₀ := (norm_nonneg (g 0)).trans (hM₀ 0)
    obtain ⟨L, hL⟩ :=
      (hgc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (hg.continuous_fderiv one_ne_zero)
    have hL_nn : 0 ≤ L := (norm_nonneg (fderiv ℝ g 0)).trans (hL 0)
    obtain ⟨u₁, hu₁⟩ := (NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1)).mpr zero_le_one
    have hH_cont : Continuous (fun p : E × E ↦ fderiv ℝ (fderiv ℝ V) p.1 p.2 p.2) :=
      ((((hV.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).comp
        continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
    obtain ⟨⟨p₀, u₀⟩, hp₀u₀, hmin⟩ :=
      ((isCompact_closedBall (0 : E) (R + 2)).prod (isCompact_sphere (0 : E) 1)).exists_isMinOn
        ⟨(0, u₁), Metric.mem_closedBall_self (by positivity), hu₁⟩ hH_cont.continuousOn
    let m₂ : ℝ := fderiv ℝ (fderiv ℝ V) p₀ u₀ u₀
    have hm₂_pos : 0 < m₂ := hpos p₀ u₀ fun h0 ↦ by
      have hu₀ : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp₀u₀.2
      simp [h0] at hu₀
    have hm₂_unit (p : E) (hp : p ∈ Metric.closedBall (0 : E) (R + 2)) (u : E) (hu : ‖u‖ = 1) :
        m₂ ≤ fderiv ℝ (fderiv ℝ V) p u u :=
      hmin (show (p, u) ∈ _ from ⟨hp, by simpa [Metric.mem_sphere, dist_zero_right] using hu⟩)
    have hm₂_quad (p : E) (hp : p ∈ Metric.closedBall (0 : E) (R + 2)) (v : E) :
        m₂ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) p v v := by
      by_cases hv : v = 0
      · simp [hv]
      · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_cancel₀ hvn.ne']
        have h1 := mul_le_mul_of_nonneg_left (hm₂_unit p hp (‖v‖⁻¹ • v) hu) (sq_nonneg ‖v‖)
        simp only [map_smul, smul_apply, smul_eq_mul] at h1
        have h2 : ‖v‖ ^ 2 * (‖v‖⁻¹ * (‖v‖⁻¹ * fderiv ℝ (fderiv ℝ V) p v v)) =
            fderiv ℝ (fderiv ℝ V) p v v := by field_simp [hvn.ne']
        linarith
    let Δg : E → E → ℝ := fun z h ↦ (g (z + h) - g (z - h)) / 2
    let Φ : E → E → ℝ := fun z h ↦ (V (z + h) + V (z - h)) / 2 - V z
    have hΦ_nn (z h : E) : 0 ≤ Φ z h := by
      have hc := hV_conv.2 (mem_univ (z + h)) (mem_univ (z - h))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rw [show (1 / 2 : ℝ) • (z + h) + (1 / 2 : ℝ) • (z - h) = z by module] at hc
      simp only [Φ, smul_eq_mul] at hc ⊢; linarith
    have hΔg_bdd (z h : E) : |Δg z h| ≤ M₀ := by
      have h1 : |g (z + h)| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ (z + h)
      have h2 : |g (z - h)| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ (z - h)
      dsimp only [Δg]; rw [abs_div, abs_two]; linarith [abs_sub (g (z + h)) (g (z - h))]
    have hΔg_lip (z h : E) : |Δg z h| ≤ L * ‖h‖ := by
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ ↦ hg.differentiable one_ne_zero x) (fun x _ ↦ hL x) convex_univ
        (mem_univ (z - h)) (mem_univ (z + h))
      rw [show (z + h) - (z - h) = (2 : ℝ) • h by module, norm_smul,
        Real.norm_of_nonneg zero_le_two, Real.norm_eq_abs] at hmvt
      dsimp only [Δg]; rw [abs_div, abs_two]; linarith
    have hΦ_ball_small (z h : E) (hz : ‖z‖ ≤ R + 1) (hh : ‖h‖ ≤ 1) :
        (m₂ / 2) * ‖h‖ ^ 2 ≤ Φ z h := by
      have h1 := midpoint_excess_lower_of_fderiv2_ge_seg hV (z := z) (h := h) (c := m₂ * ‖h‖ ^ 2)
        fun s hs ↦ hm₂_quad (z + s • h) (by
          rw [Metric.mem_closedBall, dist_zero_right]
          have htri : ‖z + s • h‖ ≤ ‖z‖ + |s| * ‖h‖ := by
            simpa [norm_smul, Real.norm_eq_abs] using norm_add_le z (s • h)
          have hsh : |s| * ‖h‖ ≤ 1 := by
            simpa using mul_le_mul (abs_le.mpr hs) hh (norm_nonneg _) zero_le_one
          linarith) h
      dsimp only [Φ]; linarith
    have hΦ_ball_large (z h : E) (hz : ‖z‖ ≤ R + 1) (hh : 1 < ‖h‖) : (m₂ / 2) * ‖h‖ ≤ Φ z h := by
      have hpos_h : 0 < ‖h‖ := zero_lt_one.trans hh
      have hu : ‖‖h‖⁻¹ • h‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos_h.le), inv_mul_cancel₀ hpos_h.ne']
      have hconv_pm (v : E) : V (z + ‖h‖⁻¹ • v) ≤ ‖h‖⁻¹ * V (z + v) + (1 - ‖h‖⁻¹) * V z := by
        have hc := hV_conv.2 (mem_univ (z + v)) (mem_univ z) (inv_nonneg.mpr hpos_h.le)
          (sub_nonneg.mpr (inv_le_one_of_one_le₀ hh.le)) (by ring)
        rwa [show ‖h‖⁻¹ • (z + v) + (1 - ‖h‖⁻¹) • z = z + ‖h‖⁻¹ • v by module,
          smul_eq_mul, smul_eq_mul] at hc
      have h1 := hconv_pm h; have h2 := hconv_pm (-h)
      rw [smul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at h2
      have h3 := hΦ_ball_small z (‖h‖⁻¹ • h) hz hu.le; simp only [hu, one_pow, mul_one, Φ] at h3
      have hmul := mul_le_mul_of_nonneg_left
        (show m₂ / 2 ≤ ‖h‖⁻¹ * Φ z h by dsimp only [Φ]; linarith) hpos_h.le
      rw [← mul_assoc, mul_inv_cancel₀ hpos_h.ne', one_mul] at hmul; linarith
    let S : ℝ → E → ℝ := fun t z ↦ sSup (Set.range fun h : E ↦ t * Δg z h - Φ z h)
    have hS_pt_le (t : ℝ) (ht : 0 ≤ t) (z h : E) : t * Δg z h - Φ z h ≤ t * M₀ := by
      have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hΔg_bdd z h)) ht
      linarith [hΦ_nn z h]
    have hS_bdd (t : ℝ) (ht : 0 ≤ t) (z : E) :
        BddAbove (Set.range fun h : E ↦ t * Δg z h - Φ z h) :=
      ⟨t * M₀, by rintro r ⟨h, rfl⟩; exact hS_pt_le t ht z h⟩
    have hS_nn (t : ℝ) (ht : 0 ≤ t) (z : E) : 0 ≤ S t z :=
      le_csSup (hS_bdd t ht z) ⟨0, by simp [Δg, Φ]⟩
    have hS_le (t : ℝ) (ht : 0 ≤ t) (z : E) : S t z ≤ t * M₀ :=
      csSup_le (Set.range_nonempty _) (by rintro r ⟨h, rfl⟩; exact hS_pt_le t ht z h)
    have hS_meas (t : ℝ) (ht : 0 ≤ t) : Measurable (S t) := by
      refine (lowerSemicontinuous_iff_isOpen_preimage.mpr fun r ↦ ?_).measurable
      have : S t ⁻¹' Set.Ioi r = ⋃ h : E, {y : E | r < t * Δg y h - Φ y h} := by
        ext y; simp [S, lt_csSup_iff (hS_bdd t ht y) (Set.range_nonempty _)]
      rw [this]; refine isOpen_iUnion fun h ↦ isOpen_lt continuous_const ?_
      exact (continuous_const.mul (((hg.continuous.comp (continuous_id.add continuous_const)).sub
        (hg.continuous.comp (continuous_id.sub continuous_const))).div_const 2)).sub
        ((((hV.continuous.comp (continuous_id.add continuous_const)).add
          (hV.continuous.comp (continuous_id.sub continuous_const))).div_const 2).sub
          hV.continuous)
    let t₀ : ℝ := min 1 (min (m₂ / (4 * (M₀ + 1))) (m₂ / (2 * (L + 1))))
    have ht₀_pos : 0 < t₀ := by dsimp [t₀]; positivity
    have hdiv_lt (b c : ℝ) (hb : 0 ≤ b) (hc : 0 < c) (ht : t₀ ≤ m₂ / (c * (b + 1))) :
        t₀ * b < m₂ / c := by
      have h := (mul_le_mul_of_nonneg_right ht hb).trans_lt
        (mul_lt_mul_of_pos_left (by linarith : b < b + 1) (by positivity))
      rwa [show m₂ / (c * (b + 1)) * (b + 1) = m₂ / c by
        field_simp [(by positivity : b + 1 ≠ 0)]] at h
    have ht₀_M := hdiv_lt M₀ 4 hM₀_nn (by norm_num) ((min_le_right _ _).trans (min_le_left _ _))
    have ht₀_L := hdiv_lt L 2 hL_nn (by norm_num) ((min_le_right _ _).trans (min_le_right _ _))
    have hS_ext {t : ℝ} (ht0 : 0 < t) (ht : t < t₀) {z : E} (hz : R + 1 < ‖z‖) : S t z = 0 := by
      refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) (hS_nn t ht0.le z)
      rintro r ⟨h, rfl⟩
      have hclose (hΦlb : m₂ / 4 ≤ Φ z h) : t * Δg z h - Φ z h ≤ 0 := by
        have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hΔg_bdd z h)) ht0.le
        have := mul_le_mul_of_nonneg_right ht.le hM₀_nn; linarith
      by_cases hzh : ‖z + h‖ ≤ R
      · have hΦlb := midpoint_excess_lower_exterior hV hnn hm₂_unit hzh hz
        rw [show 2 • z - (z + h) = z - h by module] at hΦlb; exact hclose hΦlb
      · by_cases hzm : ‖z - h‖ ≤ R
        · have hΦlb := midpoint_excess_lower_exterior hV hnn hm₂_unit hzm hz
          rw [show 2 • z - (z - h) = z + h by module, add_comm (V (z - h))] at hΦlb
          exact hclose hΦlb
        · push Not at hzh hzm
          simp only [Δg, hzero_out (z + h) hzh, hzero_out (z - h) hzm, sub_self, zero_div,
            mul_zero, zero_sub]
          exact neg_nonpos.mpr (hΦ_nn z h)
    let C₁ : ℝ := L ^ 2 / (2 * m₂); have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
    have hS_quad_bound {t : ℝ} (ht0 : 0 < t) (ht : t < t₀) (z : E) : S t z ≤ C₁ * t ^ 2 := by
      rcases le_or_gt ‖z‖ (R + 1) with hz | hz
      · refine csSup_le (Set.range_nonempty _) ?_; rintro r ⟨h, rfl⟩
        have hΔ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hΔg_lip z h)) ht0.le
        rcases le_or_gt ‖h‖ 1 with hh | hh
        · have hΦlb := hΦ_ball_small z h hz hh
          have hsq : 0 ≤ (m₂ / 2) * (‖h‖ - t * L / m₂) ^ 2 := by positivity
          have : (m₂ / 2) * (‖h‖ - t * L / m₂) ^ 2 =
              (m₂ / 2) * ‖h‖ ^ 2 - t * (L * ‖h‖) + C₁ * t ^ 2 := by
            dsimp [C₁]; field_simp [hm₂_pos.ne']; ring
          linarith
        · have := hΦ_ball_large z h hz hh; have := mul_le_mul_of_nonneg_right ht.le hL_nn
          have : 0 ≤ C₁ * t ^ 2 := by positivity
          nlinarith [norm_nonneg h]
      · rw [hS_ext ht0 ht hz]; positivity
    have hS_tend (z : E) :
        Tendsto (fun t : ℝ ↦ S t z / t ^ 2) (𝓝[>] (0 : ℝ))
          (𝓝 ((1 / 2 : ℝ) * hessianInvQuad V z (gradient g z))) := by
      rcases lt_or_ge (R + 1) ‖z‖ with hz | hz
      · have hgrad0 : gradient g z = 0 := by
          have hev : g =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
            Filter.eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds
              (show z ∈ (Metric.closedBall (0 : E) R)ᶜ by
                simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right]; linarith))
              fun y hy ↦ hzero_out y (by
                simpa only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using hy)
          rw [gradient, hev.fderiv_eq]; simp
        rw [hgrad0, hessianInvQuad_eq_inner_symm hV z (hpos z), map_zero, inner_zero_left, mul_zero]
        exact tendsto_const_nhds.congr' <| by
          filter_upwards [Ioo_mem_nhdsGT ht₀_pos] with t ht; rw [hS_ext ht.1 ht.2 hz, zero_div]
      · exact tendsto_sup_div_sq_invHessian hV hpos hg hL_nn hm₂_pos ht₀_pos ht₀_L
          hΔg_lip hΦ_ball_small hΦ_ball_large hS_bdd hz
    let g₀ : E → ℝ := fun x ↦ g x - ∫ y, g y ∂μ
    have hg₀_cont : Continuous g₀ := hg.continuous.sub continuous_const
    have hg_int : Integrable g μ :=
      Integrable.of_bound hg.continuous.aestronglyMeasurable M₀ (.of_forall hM₀)
    have hmean_g0 : ∫ x, g₀ x ∂μ = 0 := by rw [integral_sub hg_int (integrable_const _)]; simp
    have hg0_bdd (x : E) : |g₀ x| ≤ 2 * M₀ := by
      have h1 : |g x| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ x
      have h2 : |∫ y, g y ∂μ| ≤ M₀ := (norm_integral_le_integral_norm g).trans
        ((integral_mono hg_int.norm (integrable_const M₀) hM₀).trans_eq (by simp))
      dsimp only [g₀]; linarith [abs_sub (g x) (∫ y, g y ∂μ)]
    let t_seq : ℕ → ℝ := fun n ↦ t₀ / ((n : ℝ) + 2)
    have ht_seq_pos (n : ℕ) : 0 < t_seq n := by dsimp [t_seq]; positivity
    have ht_seq_lt (n : ℕ) : t_seq n < t₀ := by
      dsimp [t_seq]; rw [div_lt_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have ht_seq_tend : Tendsto t_seq atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        simpa [t_seq, div_eq_mul_inv] using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))).const_mul t₀,
        .of_forall ht_seq_pos⟩
    let A : ℕ → ℝ := fun n ↦ ∫ x, Real.exp (t_seq n * g₀ x) ∂μ
    let B : ℕ → ℝ := fun n ↦ ∫ x, Real.exp (-(t_seq n * g₀ x)) ∂μ
    let C_seq : ℕ → ℝ := fun n ↦ ∫ z, Real.exp (S (t_seq n) z) ∂μ
    have hvar_le_AB (n : ℕ) :
        ProbabilityTheory.variance g μ ≤ (A n * B n - 1) / t_seq n ^ 2 := by
      have hg0L : MemLp g₀ 2 μ := MemLp.of_bound hg₀_cont.aestronglyMeasurable (2 * M₀)
        (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hg0_bdd x)
      have hAB (c : ℝ) (hc : |c| ≤ 1) :
          Integrable (fun x ↦ Real.exp (c * g₀ x)) μ ∧ 1 ≤ ∫ x, Real.exp (c * g₀ x) ∂μ := by
        have hint : Integrable (fun x ↦ Real.exp (c * g₀ x)) μ := Integrable.of_bound
          (Real.continuous_exp.comp (continuous_const.mul hg₀_cont)).aestronglyMeasurable
          (Real.exp (2 * M₀)) (.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_exp.mpr ((le_abs_self _).trans <| by
              rw [abs_mul]; exact (mul_le_mul hc (hg0_bdd x) (abs_nonneg _) zero_le_one).trans_eq
                (one_mul _)))
        have h1 : Integrable (fun x ↦ c * g₀ x) μ := (hg0L.integrable one_le_two).const_mul c
        have hlin : Integrable (fun x ↦ c * g₀ x + 1) μ := h1.add (integrable_const 1)
        have hle := integral_mono hlin hint fun x ↦ Real.add_one_le_exp (c * g₀ x)
        rw [integral_add h1 (integrable_const 1), integral_const_mul, hmean_g0, mul_zero,
          zero_add, integral_const, probReal_univ, one_smul] at hle
        exact ⟨hint, hle⟩
      have htn1 : |t_seq n| ≤ 1 := by
        rw [abs_of_pos (ht_seq_pos n)]; exact (ht_seq_lt n).le.trans (min_le_left _ _)
      obtain ⟨hintA, hA1⟩ := hAB (t_seq n) htn1
      obtain ⟨hintB, hB1⟩ := hAB (-t_seq n) (by rwa [abs_neg])
      simp only [neg_mul] at hintB hB1
      have hintAB : Integrable (fun x ↦ Real.exp (t_seq n * g₀ x) +
          Real.exp (-(t_seq n * g₀ x))) μ := hintA.add hintB
      have hintAB2 : Integrable (fun x ↦ Real.exp (t_seq n * g₀ x) +
          Real.exp (-(t_seq n * g₀ x)) - 2) μ := hintAB.sub (integrable_const 2)
      have hsum := integral_mono (hg0L.const_mul (t_seq n)).integrable_sq hintAB2
        fun x ↦ sq_le_exp_add_exp_neg_sub_two (t_seq n * g₀ x)
      rw [integral_sub hintAB (integrable_const 2), integral_add hintA hintB, integral_const,
        probReal_univ, one_smul, show ∫ x, (t_seq n * g₀ x) ^ 2 ∂μ =
          t_seq n ^ 2 * ProbabilityTheory.variance g μ by
            rw [ProbabilityTheory.variance_eq_integral hg.continuous.aemeasurable,
              ← integral_const_mul]; congr 1; ext x; dsimp [g₀]; ring] at hsum
      rw [le_div_iff₀ (sq_pos_of_pos (ht_seq_pos n))]
      have hprod : 0 ≤ (A n - 1) * (B n - 1) := mul_nonneg (sub_nonneg.mpr hA1) (sub_nonneg.mpr hB1)
      dsimp only [A, B] at hprod ⊢; linarith
    have hS_t0 (n : ℕ) (z : E) : S (t_seq n) z ≤ C₁ * t₀ ^ 2 :=
      (hS_quad_bound (ht_seq_pos n) (ht_seq_lt n) z).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ht_seq_pos n).le (ht_seq_lt n).le 2) hC₁_nn)
    have h1e (n : ℕ) (z : E) :
        Real.exp (S (t_seq n) z) - 1 ≤ S (t_seq n) z * Real.exp (S (t_seq n) z) := by
      have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-S (t_seq n) z))
        (Real.exp_pos (S (t_seq n) z)).le
      rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h; linarith
    have hSz_zero (z : E) : Tendsto (fun n ↦ S (t_seq n) z) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ hS_nn (t_seq n) (ht_seq_pos n).le z)
        (fun n ↦ hS_quad_bound (ht_seq_pos n) (ht_seq_lt n) z)
        (by simpa using ((ht_seq_tend.mono_right nhdsWithin_le_nhds).pow 2).const_mul C₁)
    have hC_sub : Tendsto (fun n ↦ (C_seq n - 1) / t_seq n ^ 2) atTop
        (𝓝 (∫ z, (1 / 2 : ℝ) * hessianInvQuad V z (gradient g z) ∂μ)) := by
      have heq (n : ℕ) : (C_seq n - 1) / t_seq n ^ 2 =
          ∫ z, (Real.exp (S (t_seq n) z) - 1) / t_seq n ^ 2 ∂μ := by
        have hint : Integrable (fun z ↦ Real.exp (S (t_seq n) z)) μ := Integrable.of_bound
          (hS_meas (t_seq n) (ht_seq_pos n).le).exp.aestronglyMeasurable
          (Real.exp (C₁ * t₀ ^ 2)) (.of_forall fun z ↦ by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_exp.mpr (hS_t0 n z))
        rw [integral_div, integral_sub hint (integrable_const 1), integral_const]; simp [C_seq]
      simp_rw [heq]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ C₁ * Real.exp (C₁ * t₀ ^ 2))
        (fun n ↦ (((hS_meas (t_seq n) (ht_seq_pos n).le).exp.sub measurable_const).div_const _)
          |>.aestronglyMeasurable)
        (integrable_const _) (fun n ↦ .of_forall fun z ↦ ?_) (.of_forall fun z ↦ ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sub_nonneg.mpr
          (Real.one_le_exp (hS_nn (t_seq n) (ht_seq_pos n).le z))) (sq_nonneg _)),
          div_le_iff₀ (sq_pos_of_pos (ht_seq_pos n))]
        exact (h1e n z).trans ((mul_le_mul (hS_quad_bound (ht_seq_pos n) (ht_seq_lt n) z)
          (Real.exp_le_exp.mpr (hS_t0 n z)) (Real.exp_pos _).le (by positivity)).trans_eq (by ring))
      · have h1 := (hS_tend z).comp ht_seq_tend
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1
          (by simpa [Function.comp_def] using
            h1.mul (Real.continuous_exp.continuousAt.tendsto.comp (hSz_zero z)))
          (fun n ↦ div_le_div_of_nonneg_right (by linarith [Real.add_one_le_exp (S (t_seq n) z)])
            (sq_nonneg _))
          (fun n ↦ by
            rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (h1e n z) (sq_nonneg _))
    have hC_tend : Tendsto C_seq atTop (𝓝 1) := by
      have h0 : Tendsto (fun n ↦ t_seq n ^ 2 * ((C_seq n - 1) / t_seq n ^ 2)) atTop (𝓝 0) := by
        simpa using ((ht_seq_tend.mono_right nhdsWithin_le_nhds).pow 2).mul hC_sub
      have hsub : Tendsto (fun n ↦ C_seq n - 1) atTop (𝓝 0) :=
        h0.congr fun n ↦ by field_simp [(ht_seq_pos n).ne']
      simpa using hsub.add_const 1
    have hRHS : Tendsto (fun n ↦ (C_seq n ^ 2 - 1) / t_seq n ^ 2) atTop
        (𝓝 (∫ z, hessianInvQuad V z (gradient g z) ∂μ)) := by
      simp_rw [show ∀ n, (C_seq n ^ 2 - 1) / t_seq n ^ 2 =
        (C_seq n + 1) * ((C_seq n - 1) / t_seq n ^ 2) from fun n ↦ by ring]
      have hprod := (hC_tend.add_const 1).mul hC_sub
      rwa [show (1 + 1 : ℝ) * ∫ z, (1 / 2 : ℝ) * hessianInvQuad V z (gradient g z) ∂μ =
          ∫ z, hessianInvQuad V z (gradient g z) ∂μ by rw [integral_const_mul]; ring] at hprod
    exact ge_of_tendsto hRHS (.of_forall fun n ↦ (hvar_le_AB n).trans
      (div_le_div_of_nonneg_right (sub_le_sub_right
        (prekopa_leindler_exp_bound hV.continuous hV_int hg₀_cont (ht_seq_pos n) hg0_bdd
          (hS_meas (t_seq n) (ht_seq_pos n).le) (hS_le (t_seq n) (ht_seq_pos n).le) fun z h ↦ by
            rw [show (g₀ (z + h) - g₀ (z - h)) / 2 = Δg z h by simp only [g₀, Δg]; ring]
            exact le_csSup (hS_bdd (t_seq n) (ht_seq_pos n).le z) ⟨h, rfl⟩) 1)
        (sq_nonneg _)))

/-- **Full Hessian-weighted Brascamp--Lieb variance inequality for general `C¹` functions**
(Brascamp--Lieb 1976 Thm. 4.1; Bobkov--Ledoux 2000 Prop. 2.1). -/
theorem variance_le_integral_invHessian_of_strictConvex {V : E → ℝ}
    (hV : ContDiff ℝ 2 V)
    (hpos : ∀ x v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ V) x v v)
    (hV_int : Integrable (fun x : E ↦ Real.exp (-V x)) volume)
    {g : E → ℝ} (hg : ContDiff ℝ 1 g)
    (hgL : MemLp g 2 (logConcaveMeasure V))
    (hQ : Integrable (fun x ↦ hessianInvQuad V x (gradient g x)) (logConcaveMeasure V))
    (hdom : ∃ B : E → ℝ, Integrable (fun x ↦ g x ^ 2 * B x) (logConcaveMeasure V) ∧
      ∀ x w : E, hessianInvQuad V x w ≤ B x * ‖w‖ ^ 2) :
    ProbabilityTheory.variance g (logConcaveMeasure V) ≤
      ∫ x, hessianInvQuad V x (gradient g x) ∂logConcaveMeasure V := by
  let μ : Measure E := logConcaveMeasure V
  have _ : IsProbabilityMeasure μ := by
    rw [show μ = (volume : Measure E).tilted (fun x ↦ -V x) from logConcaveMeasure_eq_tilted_neg V]
    exact isProbabilityMeasure_tilted hV_int
  cases subsingleton_or_nontrivial E with
  | inl _ =>
    exact variance_le_integral_invHessian_of_hasCompactSupport hV hpos hV_int hg
      (HasCompactSupport.of_compactSpace g)
  | inr _ =>
    obtain ⟨B, hB_int, hB⟩ := hdom
    have hB_nn (x : E) : 0 ≤ B x := by
      obtain ⟨w, hw⟩ := exists_ne (0 : E)
      exact nonneg_of_mul_nonneg_left ((hessianInvQuad_nonneg hV x (hpos x) w).trans (hB x w))
        (sq_pos_of_pos (norm_pos_iff.mpr hw))
    obtain ⟨χ, D₀, hχc, hχcs, _, hχ01, hχball, hD'⟩ := exists_smooth_cutoff E
    let u : ℕ → E → ℝ := fun n x ↦ χ (((n : ℝ) + 1)⁻¹ • x) * g x
    have hu_c1 (n : ℕ) : ContDiff ℝ 1 (u n) :=
      ((hχc.of_le (by simp)).comp (contDiff_const.smul contDiff_id)).mul hg
    have hgrad_u (n : ℕ) (x : E) : gradient (u n) x =
        (g x * ((n : ℝ) + 1)⁻¹) • gradient χ (((n : ℝ) + 1)⁻¹ • x) +
          χ (((n : ℝ) + 1)⁻¹ • x) • gradient g x := by
      simp only [gradient, u, fderiv_cutoff_mul hχc hg n x, map_add, map_smul, smul_smul]
    have hen : Tendsto (fun n ↦ ∫ x, hessianInvQuad V x (gradient (u n) x) ∂μ) atTop
        (𝓝 (∫ x, hessianInvQuad V x (gradient g x) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ 2 * D₀ ^ 2 * (g x ^ 2 * B x) + 2 * hessianInvQuad V x (gradient g x))
        (fun n ↦ (continuous_hessianInvQuad_comp hV hpos
          ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
            ((hu_c1 n).continuous_fderiv one_ne_zero))).aestronglyMeasurable)
        ((hB_int.const_mul (2 * D₀ ^ 2)).add (hQ.const_mul 2))
        (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (hessianInvQuad_nonneg hV x (hpos x) _), hgrad_u n x]
        have htri := hessianInvQuad_add_le hV x (hpos x)
          ((g x * ((n : ℝ) + 1)⁻¹) • gradient χ (((n : ℝ) + 1)⁻¹ • x))
          (χ (((n : ℝ) + 1)⁻¹ • x) • gradient g x)
        rw [hessianInvQuad_smul hV x (hpos x), hessianInvQuad_smul hV x (hpos x)] at htri
        have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 := by
          rw [inv_le_one₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
        have hinv2 : (((n : ℝ) + 1)⁻¹) ^ 2 ≤ 1 := by
          nlinarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
        have hnorm_gχ : ‖gradient χ (((n : ℝ) + 1)⁻¹ • x)‖ ≤ D₀ := by
          rw [← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ E), toDual_gradient]
          exact hD' _
        have h1 := (hB x _).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_gχ 2) (hB_nn x))
        have h2 : (g x * ((n : ℝ) + 1)⁻¹) ^ 2 ≤ g x ^ 2 := by
          rw [mul_pow]; nlinarith [sq_nonneg (g x)]
        have hterm1 := (mul_le_mul h2 h1 (hessianInvQuad_nonneg hV x (hpos x) _)
          (sq_nonneg _)).trans_eq (by ring : g x ^ 2 * (B x * D₀ ^ 2) = D₀ ^ 2 * (g x ^ 2 * B x))
        have hχsq : χ (((n : ℝ) + 1)⁻¹ • x) ^ 2 ≤ 1 := by
          have := hχ01 (((n : ℝ) + 1)⁻¹ • x); nlinarith
        nlinarith [hessianInvQuad_nonneg hV x (hpos x) (gradient g x)]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_cutoff_eq_one hχball x] with n hn
        have hg0 : gradient χ (((n : ℝ) + 1)⁻¹ • x) = 0 := by
          apply (InnerProductSpace.toDual ℝ E).injective; rw [toDual_gradient, hn.2, map_zero]
        rw [hgrad_u n x, hn.1, hg0, smul_zero, zero_add, one_smul]
    exact le_of_tendsto_of_tendsto' (tendsto_variance_cutoff hχc hχ01 hχball hg.continuous hgL)
      hen fun n ↦ variance_le_integral_invHessian_of_hasCompactSupport hV hpos hV_int
        (hu_c1 n) ((hχcs.comp_smul (by positivity : ((n : ℝ) + 1)⁻¹ ≠ 0)).mul_right)

/-- **Full Hessian-weighted Brascamp--Lieb variance inequality for `C²` uniformly convex
potentials**. -/
theorem variance_le_integral_invHessian_of_fderiv2_ge {κ : ℝ} {V : E → ℝ} (hV : ContDiff ℝ 2 V)
    (hκ : 0 < κ) (hhess : ∀ x v : E, κ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v)
    {g : E → ℝ} (hg : ContDiff ℝ 1 g) (hgL : MemLp g 2 (logConcaveMeasure V))
    (hQ : Integrable (fun x ↦ hessianInvQuad V x (gradient g x)) (logConcaveMeasure V)) :
    ProbabilityTheory.variance g (logConcaveMeasure V) ≤
      ∫ x, hessianInvQuad V x (gradient g x) ∂logConcaveMeasure V := by
  have hsc : StrongConvexOn Set.univ κ V := Measure.strongConvexOn_univ_of_fderiv2_ge hV hhess
  exact variance_le_integral_invHessian_of_strictConvex hV
    (fun x v hv ↦ lt_of_lt_of_le (mul_pos hκ (sq_pos_of_pos (norm_pos_iff.mpr hv))) (hhess x v))
    (hsc.integrable_exp_neg hκ) hg hgL hQ ⟨fun _ ↦ κ⁻¹, hgL.integrable_sq.mul_const κ⁻¹,
      fun x w ↦ hessianInvQuad_le_inv_mul_norm_sq hκ x (hhess x) w⟩

/-- **Hessian-weighted Brascamp--Lieb covariance inequality for compactly supported `C¹`
functions** (Carlen--Cordero-Erausquin--Lieb 2013 Thm. 1.1, $p = q = 2$). -/
theorem abs_covariance_le_invHessian_of_hasCompactSupport {V : E → ℝ} (hV : ContDiff ℝ 2 V)
    (hpos : ∀ x v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ V) x v v)
    (hV_int : Integrable (fun x : E ↦ Real.exp (-V x)) volume) {g h : E → ℝ}
    (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h) (hgc : HasCompactSupport g)
    (hhc : HasCompactSupport h) :
    |ProbabilityTheory.covariance g h (logConcaveMeasure V)| ≤
      Real.sqrt (∫ x, hessianInvQuad V x (gradient g x) ∂logConcaveMeasure V) *
        Real.sqrt (∫ x, hessianInvQuad V x (gradient h x) ∂logConcaveMeasure V) := by
  have _ : IsProbabilityMeasure (logConcaveMeasure V) := by
    rw [logConcaveMeasure_eq_tilted_neg]; exact isProbabilityMeasure_tilted hV_int
  obtain ⟨Mg, hMg⟩ := hgc.exists_bound_of_continuous hg.continuous
  obtain ⟨Mh, hMh⟩ := hhc.exists_bound_of_continuous hh.continuous
  exact abs_covariance_le_of_variance_le
    (MemLp.of_bound hg.continuous.aestronglyMeasurable Mg (.of_forall hMg))
    (MemLp.of_bound hh.continuous.aestronglyMeasurable Mh (.of_forall hMh))
    (variance_le_integral_invHessian_of_hasCompactSupport hV hpos hV_int hg hgc)
    (variance_le_integral_invHessian_of_hasCompactSupport hV hpos hV_int hh hhc)

/-- **Hessian-weighted Brascamp--Lieb covariance inequality for general `C¹` functions**. -/
theorem abs_covariance_le_invHessian_of_strictConvex {V : E → ℝ} (hV : ContDiff ℝ 2 V)
    (hpos : ∀ x v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ V) x v v)
    (hV_int : Integrable (fun x : E ↦ Real.exp (-V x)) volume) {g h : E → ℝ}
    (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h) (hgL : MemLp g 2 (logConcaveMeasure V))
    (hhL : MemLp h 2 (logConcaveMeasure V))
    (hQg : Integrable (fun x ↦ hessianInvQuad V x (gradient g x)) (logConcaveMeasure V))
    (hQh : Integrable (fun x ↦ hessianInvQuad V x (gradient h x)) (logConcaveMeasure V))
    (hdomg : ∃ B : E → ℝ, Integrable (fun x ↦ g x ^ 2 * B x) (logConcaveMeasure V) ∧
      ∀ x w : E, hessianInvQuad V x w ≤ B x * ‖w‖ ^ 2)
    (hdomh : ∃ B : E → ℝ, Integrable (fun x ↦ h x ^ 2 * B x) (logConcaveMeasure V) ∧
      ∀ x w : E, hessianInvQuad V x w ≤ B x * ‖w‖ ^ 2) :
    |ProbabilityTheory.covariance g h (logConcaveMeasure V)| ≤
      Real.sqrt (∫ x, hessianInvQuad V x (gradient g x) ∂logConcaveMeasure V) *
        Real.sqrt (∫ x, hessianInvQuad V x (gradient h x) ∂logConcaveMeasure V) := by
  have _ : IsProbabilityMeasure (logConcaveMeasure V) := by
    rw [logConcaveMeasure_eq_tilted_neg]; exact isProbabilityMeasure_tilted hV_int
  exact abs_covariance_le_of_variance_le hgL hhL
    (variance_le_integral_invHessian_of_strictConvex hV hpos hV_int hg hgL hQg hdomg)
    (variance_le_integral_invHessian_of_strictConvex hV hpos hV_int hh hhL hQh hdomh)

/-- **Hessian-weighted Brascamp--Lieb covariance inequality for `C²` uniformly convex
potentials**. -/
theorem abs_covariance_le_invHessian_of_fderiv2_ge {κ : ℝ} {V : E → ℝ} (hV : ContDiff ℝ 2 V)
    (hκ : 0 < κ) (hhess : ∀ x v : E, κ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v)
    {g h : E → ℝ} (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h)
    (hgL : MemLp g 2 (logConcaveMeasure V)) (hhL : MemLp h 2 (logConcaveMeasure V))
    (hQg : Integrable (fun x ↦ hessianInvQuad V x (gradient g x)) (logConcaveMeasure V))
    (hQh : Integrable (fun x ↦ hessianInvQuad V x (gradient h x)) (logConcaveMeasure V)) :
    |ProbabilityTheory.covariance g h (logConcaveMeasure V)| ≤
      Real.sqrt (∫ x, hessianInvQuad V x (gradient g x) ∂logConcaveMeasure V) *
        Real.sqrt (∫ x, hessianInvQuad V x (gradient h x) ∂logConcaveMeasure V) := by
  have _ := (Measure.strongConvexOn_univ_of_fderiv2_ge hV hhess)
    |>.isProbabilityMeasure_logConcaveMeasure hκ
  exact abs_covariance_le_of_variance_le hgL hhL
    (variance_le_integral_invHessian_of_fderiv2_ge hV hκ hhess hg hgL hQg)
    (variance_le_integral_invHessian_of_fderiv2_ge hV hκ hhess hh hhL hQh)

end BrascampLiebHessian

section Witnesses

/-- **Gaussian equality witness**: for `V(x) = (κ / 2) * x ^ 2` on `ℝ` (`0 < κ`) and `g = h = id`,
both the Hessian-weighted and uniformly convex Brascamp--Lieb covariance and variance inequalities
hold with exact equality `1 / κ`. -/
theorem gaussian_brascampLieb_eq {κ : ℝ} (hκ : 0 < κ) :
    let V : ℝ → ℝ := fun x ↦ (κ / 2) * x ^ 2
    StrongConvexOn Set.univ κ V ∧ (∀ x v : ℝ, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ V) x v v) ∧
      ProbabilityTheory.covariance (id : ℝ → ℝ) (id : ℝ → ℝ) (logConcaveMeasure V) = 1 / κ ∧
      (∫ x, hessianInvQuad V x (gradient (id : ℝ → ℝ) x) ∂logConcaveMeasure V) = 1 / κ ∧
      (1 / κ) * Real.sqrt (∫ x, ‖fderiv ℝ (id : ℝ → ℝ) x‖ ^ 2 ∂logConcaveMeasure V) *
        Real.sqrt (∫ x, ‖fderiv ℝ (id : ℝ → ℝ) x‖ ^ 2 ∂logConcaveMeasure V) = 1 / κ := by
  intro V
  have hV_sc : StrongConvexOn Set.univ κ V := by
    rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq, show (fun x : ℝ ↦ V x - κ / 2 * ‖x‖ ^ 2) =
      fun _ ↦ 0 by ext x; simp [V, Real.norm_eq_abs, sq_abs]]
    exact convexOn_const 0 convex_univ
  have hfd1 : fderiv ℝ V = fun x : ℝ ↦ (κ * x) • ContinuousLinearMap.id ℝ ℝ := funext fun x ↦ by
    ext; rw [((hasDerivAt_pow 2 x).const_mul (κ / 2)).hasFDerivAt.fderiv]; simp [smul_eq_mul]; ring
  have hfd2 (x v w : ℝ) : fderiv ℝ (fderiv ℝ V) x v w = κ * v * w := by
    have h1 : HasDerivAt (fun z : ℝ ↦ κ * z) κ x := by simpa using (hasDerivAt_id x).const_mul κ
    rw [hfd1, (h1.smul_const (ContinuousLinearMap.id ℝ ℝ)).hasFDerivAt.fderiv]
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul]; ring
  have hpos (x v : ℝ) (hv : v ≠ 0) : 0 < fderiv ℝ (fderiv ℝ V) x v v := by
    rw [hfd2]; nlinarith [sq_pos_of_ne_zero hv]
  have hprob := hV_sc.isProbabilityMeasure_logConcaveMeasure hκ
  have hcov : ProbabilityTheory.covariance (id : ℝ → ℝ) (id : ℝ → ℝ) (logConcaveMeasure V) =
      1 / κ := by
    let v : ℝ≥0 := ⟨1 / κ, by positivity⟩
    have hv0 : v ≠ 0 := by rw [ne_eq, ← NNReal.coe_eq_zero]; exact (one_div_pos.mpr hκ).ne'
    have hZ : ∫ x : ℝ, Real.exp (-V x) ∂volume = Real.sqrt (2 * Real.pi * (v : ℝ)) := by
      rw [show (fun x : ℝ ↦ Real.exp (-V x)) = fun x ↦ Real.exp (-(κ / 2) * x ^ 2) from
        funext fun x ↦ by simp [V, neg_mul], integral_gaussian]; congr 1
      change Real.pi / (κ / 2) = 2 * Real.pi * (1 / κ); field_simp [hκ.ne']
    have hmeas : logConcaveMeasure V = gaussianReal 0 v := by
      rw [logConcaveMeasure_eq_withDensity_of_integral_eq hZ, gaussianReal_of_var_ne_zero 0 hv0]
      congr 1; ext x; rw [gaussianPDF_def, gaussianPDFReal_def]; congr 1; simp only [sub_zero, V]
      congr 2; change -((κ / 2) * x ^ 2) = -x ^ 2 / (2 * (1 / κ)); field_simp [hκ.ne']
    rw [hmeas, ProbabilityTheory.covariance_self measurable_id.aemeasurable,
      ProbabilityTheory.variance_id_gaussianReal]; rfl
  have hgrad_id (x : ℝ) : gradient (id : ℝ → ℝ) x = 1 := (InnerProductSpace.toDual ℝ ℝ).injective
    (by ext; rw [toDual_gradient, fderiv_id, InnerProductSpace.toDual_apply_apply]; simp)
  have hQ_eq (x : ℝ) : hessianInvQuad V x (gradient (id : ℝ → ℝ) x) = 1 / κ := by
    rw [hgrad_id x, hessianInvQuad_def]
    have hle : ∀ r ∈ Set.range (fun v : ℝ ↦ 2 * ⟪(1 : ℝ), v⟫ - fderiv ℝ (fderiv ℝ V) x v v),
        r ≤ 1 / κ := by
      rintro r ⟨v, rfl⟩; dsimp only; rw [hfd2, RCLike.inner_apply, conj_trivial, mul_one]
      have : 0 ≤ κ * (v - 1 / κ) ^ 2 := by positivity
      linarith [show κ * (v - 1 / κ) ^ 2 = κ * v * v - 2 * v + 1 / κ by field_simp [hκ.ne']; ring]
    exact le_antisymm (csSup_le (Set.range_nonempty _) hle) (le_csSup ⟨1 / κ, hle⟩ ⟨1 / κ, by
      dsimp only; rw [hfd2, RCLike.inner_apply, conj_trivial, mul_one]; field_simp [hκ.ne']; ring⟩)
  exact ⟨hV_sc, hpos, hcov, by simp [hQ_eq], by simp [fderiv_id]⟩

/-- **Sharpness counterexample (`κ = 0` fails uniform Poincaré / Brascamp--Lieb)**: for every
candidate constant `C : ℝ`, there exists `ε > 0` such that the convex Laplace potential
`V(x) = ε * |x|` (`StrongConvexOn Set.univ 0 V`) defines a probability measure
`logConcaveMeasure V` violating `PoincareInequality C`. -/
theorem exists_laplace_not_poincareInequality (C : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ StrongConvexOn Set.univ 0 (fun x : ℝ ↦ ε * |x|) ∧
      IsProbabilityMeasure (logConcaveMeasure (fun x : ℝ ↦ ε * |x|)) ∧
      ¬ (logConcaveMeasure (fun x : ℝ ↦ ε * |x|)).PoincareInequality C := by
  let ε : ℝ := (max C 0 + 1)⁻¹; have hε : 0 < ε := by positivity
  let μ := logConcaveMeasure (fun x : ℝ ↦ ε * |x|)
  have hV := TauCeti.integrable_exp_neg_mul_abs hε
  have hμ_eq := logConcaveMeasure_eq_tilted_neg (fun x : ℝ ↦ ε * |x|)
  have _ : IsProbabilityMeasure μ := (show μ = _ from hμ_eq) ▸ isProbabilityMeasure_tilted hV
  refine ⟨ε, hε, strongConvexOn_zero.mpr ((convexOn_univ_norm (E := ℝ)).smul hε.le),
    inferInstance, fun hP ↦ ?_⟩
  let f : ℝ → ℝ := fun x ↦ x ^ 2 * Real.exp (-(ε * |x|))
  have hsq : Integrable f volume :=
    (TauCeti.integrable_one_add_abs_rpow_mul_exp_neg_mul_abs 2 hε).mono'
      (by fun_prop : Continuous f).aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_two]
      exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg x, sq_abs x]) (Real.exp_pos _).le)
  have hid_mem : MemLp (id : ℝ → ℝ) 2 μ := (memLp_two_iff_integrable_sq
    measurable_id.aestronglyMeasurable).mpr <| by
    rw [show μ = _ from hμ_eq, integrable_tilted_iff hV]
    exact hsq.congr (.of_forall fun x ↦ by simp [f, mul_comm])
  have hmean0 : ∫ x : ℝ, x ∂μ = 0 := by
    have hodd : ∫ x : ℝ, (-x) ∂μ = ∫ x : ℝ, x ∂μ := by
      simpa [μ, hμ_eq, integral_tilted, abs_neg] using Measure.integral_comp_mul_left
        (fun x : ℝ ↦ (Real.exp (-(ε * |x|)) / ∫ y, Real.exp (-(ε * |y|)) ∂volume) • x) (-1)
    rw [integral_neg] at hodd; linarith
  have hvar_ge : (max C 0 + 1) ^ 2 ≤ ProbabilityTheory.variance (id : ℝ → ℝ) μ := by
    rw [ProbabilityTheory.variance_eq_integral measurable_id.aemeasurable,
      show ∫ y, (id : ℝ → ℝ) y ∂μ = 0 from hmean0]
    simp only [id_eq, sub_zero, μ, hμ_eq, integral_tilted, smul_eq_mul,
      TauCeti.integral_exp_neg_mul_abs hε, show (fun x : ℝ ↦ Real.exp (-(ε * |x|)) / (2 / ε) *
        x ^ 2) = fun x ↦ (2 / ε)⁻¹ * f x from funext fun _ ↦ by dsimp [f]; ring, integral_const_mul]
    exact (by dsimp [ε]; field_simp [hε.ne', (by positivity : 0 < max C 0 + 1).ne'] :
      (max C 0 + 1) ^ 2 = (2 / ε)⁻¹ * (2 / ε ^ 3)).trans_le (mul_le_mul_of_nonneg_left
      ((by simpa [Nat.factorial] using (setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
        dsimp [f]; rw [abs_of_pos hx]).trans (TauCeti.integral_pow_mul_exp_neg_mul_Ioi 2 hε) :
        ∫ x in Ioi (0 : ℝ), f x ∂volume = 2 / ε ^ 3) ▸
      setIntegral_le_integral hsq (.of_forall fun _ ↦ by dsimp [f]; positivity)) (by positivity))
  have hle : ProbabilityTheory.variance (id : ℝ → ℝ) μ ≤ C := by
    simpa [fderiv_id] using hP.apply (id : ℝ → ℝ) contDiff_id hid_mem
      (by simp only [fderiv_id, ContinuousLinearMap.norm_id]; exact memLp_const 1)
  nlinarith [le_max_left C 0, le_max_right C 0]

end Witnesses
end MeasureTheory
