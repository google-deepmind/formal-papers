module

public import PaperLib.Statistics.Asymptotic.HajekConvolution.Basic
public import PaperLib.Statistics.Asymptotic.HajekConvolution.Convolution
public import PaperLib.Statistics.Asymptotic.HajekConvolution.Efficiency
public import PaperLib.Statistics.Asymptotic.LocalAsymptoticNormality
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Topology.Semicontinuity.Defs

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.GaussianCorrelation.Anderson
import PaperLib.Statistics.Asymptotic.Contiguity.LeCamThird
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.ComplexMGF
import TauCeti.Topology.Instances.Matrix

/-!
# Bowl-Shaped Loss Functions, Ball Regularity, and Gaussian Convolution Trace Bounds

This module defines bowl-shaped loss functions (`ProbabilityTheory.IsBowlShaped`) with
their structural, truncation, norm-power, and Gaussian-shift Anderson inequalities, establishes
that local regularity on an open ball around `0` extends to global local regularity in sequential
LAN experiments (`ProbabilityTheory.isLocallyRegularEstimator_of_ball`), and proves second-moment
trace bounds for Gaussian convolutions (`ProbabilityTheory.lintegral_sq_norm_conv_ge_trace`,
`ProbabilityTheory.integral_sq_norm_conv_ge_trace`).

## Main declarations

* `ProbabilityTheory.IsBowlShaped`, `ProbabilityTheory.isBowlShaped_def`,
  `ProbabilityTheory.isBowlShaped_iff`: bowl-shaped loss functions and their structural,
  truncation, norm-power, and Gaussian shift API (`IsBowlShaped.le_lintegral_add_of_isGaussian`,
  `IsBowlShaped.le_integral_sub_of_multivariateGaussian`).
* `ProbabilityTheory.isLocallyRegularEstimator_of_ball`,
  `ProbabilityTheory.isLocallyRegularEstimator_of_ball_of_hasFDerivAt`: ball regularity implies
  full local regularity in a LAN experiment with positive definite Fisher information.
* `ProbabilityTheory.lintegral_sq_norm_conv_ge_trace`,
  `ProbabilityTheory.integral_sq_norm_conv_ge_trace`: Gaussian convolution second-moment trace
  lower bounds.

## References

* Frederic J. N. Jorgensen, Steven G. Johnson, *Fundamental Bounds and Efficient Estimation for
  Dead-Time-Constrained Event Detection, with Application to Single-Photon Lidar*,
  arXiv:2605.23210 (2026) (source licensed under CC BY 4.0).
-/

public section

open BoundedContinuousFunction Complex Filter Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Bowl-Shaped Loss Functions and Anderson Corollaries -/

section BowlShaped

/-- A real-valued loss function `W : E → ℝ` on a real topological vector space is **bowl-shaped**
if it is everywhere nonnegative and every nonnegative sublevel set `{u | W u ≤ a}` (`0 ≤ a`) is
closed, convex, and origin-symmetric. -/
def IsBowlShaped {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (W : E → ℝ) : Prop :=
  (∀ u, 0 ≤ W u) ∧
    ∀ a : ℝ, 0 ≤ a →
      IsClosed {u | W u ≤ a} ∧ Convex ℝ {u | W u ≤ a} ∧ ∀ u, W u ≤ a → W (-u) ≤ a

/-- Unfolding lemma for `IsBowlShaped`. -/
theorem isBowlShaped_def {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (W : E → ℝ) :
    IsBowlShaped W =
      ((∀ u, 0 ≤ W u) ∧
        ∀ a : ℝ, 0 ≤ a →
          IsClosed {u | W u ≤ a} ∧ Convex ℝ {u | W u ≤ a} ∧ ∀ u, W u ≤ a → W (-u) ≤ a) := by
  rfl

/-- Characterization of `IsBowlShaped`. -/
@[simp, grind =]
theorem isBowlShaped_iff {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (W : E → ℝ) :
    IsBowlShaped W ↔
      (∀ u, 0 ≤ W u) ∧
        ∀ a : ℝ, 0 ≤ a →
          IsClosed {u | W u ≤ a} ∧ Convex ℝ {u | W u ≤ a} ∧ ∀ u, W u ≤ a → W (-u) ≤ a :=
  Iff.rfl

namespace IsBowlShaped

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] {W : E → ℝ}

/-- A bowl-shaped loss function is everywhere nonnegative. -/
theorem nonneg (hW : IsBowlShaped W) (u : E) : 0 ≤ W u := hW.1 u

/-- Every sublevel set `{u | W u ≤ a}` of a bowl-shaped loss function is closed. -/
theorem isClosed_sublevel (hW : IsBowlShaped W) (a : ℝ) : IsClosed {u | W u ≤ a} := by
  rcases le_or_gt 0 a with ha | ha
  · exact (hW.2 a ha).1
  · rw [show {u | W u ≤ a} = ∅ from eq_empty_of_forall_notMem fun u hu ↦
      not_lt_of_ge (hW.nonneg u) (lt_of_le_of_lt hu ha)]
    exact isClosed_empty

/-- Every sublevel set `{u | W u ≤ a}` of a bowl-shaped loss function is convex. -/
theorem convex_sublevel (hW : IsBowlShaped W) (a : ℝ) : Convex ℝ {u | W u ≤ a} := by
  rcases le_or_gt 0 a with ha | ha
  · exact (hW.2 a ha).2.1
  · rw [show {u | W u ≤ a} = ∅ from eq_empty_of_forall_notMem fun u hu ↦
      not_lt_of_ge (hW.nonneg u) (lt_of_le_of_lt hu ha)]
    exact convex_empty

/-- Every sublevel set of a bowl-shaped loss function is origin-symmetric. -/
theorem symm_sublevel (hW : IsBowlShaped W) (a : ℝ) {u : E} (hu : W u ≤ a) : W (-u) ≤ a :=
  (hW.2 a ((hW.nonneg u).trans hu)).2.2 u hu

/-- A bowl-shaped loss function is even: `W (-u) = W u`. -/
theorem even (hW : IsBowlShaped W) (u : E) : W (-u) = W u :=
  le_antisymm (hW.symm_sublevel (W u) le_rfl)
    (by simpa using hW.symm_sublevel (W (-u)) le_rfl)

/-- A bowl-shaped loss function attains its global minimum at `0`. -/
theorem le_of_zero (hW : IsBowlShaped W) (u : E) : W 0 ≤ W u := by
  have hmid := hW.convex_sublevel (W u) (show W u ≤ W u from le_rfl)
    (show W (-u) ≤ W u from (hW.even u).le)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simpa [smul_neg] using hmid

/-- Every bowl-shaped loss function is quasiconvex on `Set.univ`. -/
theorem quasiconvexOn (hW : IsBowlShaped W) : QuasiconvexOn ℝ Set.univ W := fun b ↦ by
  simpa only [mem_univ, true_and] using hW.convex_sublevel b

/-- Every bowl-shaped loss function is lower semicontinuous. -/
theorem lowerSemicontinuous (hW : IsBowlShaped W) : LowerSemicontinuous W :=
  lowerSemicontinuous_iff_isClosed_preimage.mpr hW.isClosed_sublevel

/-- Every bowl-shaped loss function is Borel measurable whenever open sets are measurable. -/
theorem measurable [MeasurableSpace E] [OpensMeasurableSpace E] (hW : IsBowlShaped W) :
    Measurable W :=
  hW.lowerSemicontinuous.measurable

/-- Truncating a bowl-shaped loss function from above by any `b ≥ 0` preserves `IsBowlShaped`. -/
theorem min_isBowlShaped (hW : IsBowlShaped W) {b : ℝ} (hb : 0 ≤ b) :
    IsBowlShaped (fun u ↦ min b (W u)) := by
  refine ⟨fun u ↦ le_min hb (hW.nonneg u), fun a ha ↦ ?_⟩
  by_cases hab : b ≤ a
  · rw [show {u | min b (W u) ≤ a} = Set.univ from
      eq_univ_iff_forall.mpr fun u ↦ (min_le_left b (W u)).trans hab]
    exact ⟨isClosed_univ, convex_univ, fun u _ ↦ (min_le_left b (W (-u))).trans hab⟩
  · have hlt : a < b := not_le.mp hab
    have heq : {u | min b (W u) ≤ a} = {u | W u ≤ a} := by
      ext u; simp only [mem_ofPred_eq, min_le_iff]
      exact ⟨fun h ↦ h.resolve_left (not_le.mpr hlt), fun h ↦ Or.inr h⟩
    rw [heq]
    exact ⟨hW.isClosed_sublevel a, hW.convex_sublevel a, fun u hu ↦
      min_le_of_right_le (hW.symm_sublevel a ((min_le_iff.mp hu).resolve_left (not_le.mpr hlt)))⟩

end IsBowlShaped

/-- The squared norm `u ↦ ‖u‖ ^ 2` on a real seminormed space is bowl-shaped. -/
theorem isBowlShaped_sq_norm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    IsBowlShaped (fun u : E ↦ ‖u‖ ^ 2) := by
  refine ⟨fun u ↦ sq_nonneg _, fun a ha ↦ ?_⟩
  rw [show {u : E | ‖u‖ ^ 2 ≤ a} = Metric.closedBall (0 : E) (√a) from by
    ext u; simp only [mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun h ↦ Real.le_sqrt_of_sq_le h,
      fun h ↦ by simpa [Real.sq_sqrt ha] using pow_le_pow_left₀ (norm_nonneg u) h 2⟩]
  exact ⟨Metric.isClosed_closedBall, convex_closedBall 0 _,
    fun u hu ↦ by simpa [norm_neg] using hu⟩

/-- Any positive power of the norm `u ↦ ‖u‖ ^ q` (`0 < q`) on a real seminormed space is
bowl-shaped. -/
theorem isBowlShaped_norm_rpow {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℝ} (hq : 0 < q) :
    IsBowlShaped (fun u : E ↦ ‖u‖ ^ q) := by
  refine ⟨fun u ↦ Real.rpow_nonneg (norm_nonneg u) q, fun a ha ↦ ?_⟩
  rw [show {u : E | ‖u‖ ^ q ≤ a} = Metric.closedBall (0 : E) (a ^ q⁻¹) from by
    ext u; simp only [mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun h ↦ by
        simpa [Real.rpow_rpow_inv (norm_nonneg u) hq.ne'] using
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg u) q) h (inv_nonneg.mpr hq.le),
      fun h ↦ by
        simpa [Real.rpow_inv_rpow ha hq.ne'] using
          Real.rpow_le_rpow (norm_nonneg u) h hq.le⟩]
  exact ⟨Metric.isClosed_closedBall, convex_closedBall 0 _,
    fun u hu ↦ by simpa [norm_neg] using hu⟩

/-- **Anderson's inequality for bowl-shaped loss functions (`ℝ≥0∞` form)**: if `μ` is a centered
Gaussian measure on a finite-dimensional real inner product space `E` and `W : E → ℝ` is
bowl-shaped, then `∫⁻ x, ENNReal.ofReal (W x) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (W (x + y)) ∂μ` for
every shift `y ∈ E`. -/
theorem IsBowlShaped.le_lintegral_add_of_isGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsGaussian μ] (hμ : ∫ x, x ∂μ = 0)
    {W : E → ℝ} (hW : IsBowlShaped W) (y : E) :
    ∫⁻ x, ENNReal.ofReal (W x) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (W (x + y)) ∂μ :=
  IsGaussian.le_lintegral_add_of_quasiconvex μ hμ hW.measurable.ennreal_ofReal
    (fun x ↦ by rw [hW.even x])
    (hW.quasiconvexOn.monotone_comp (g := ENNReal.ofReal) fun _ _ ↦ ENNReal.ofReal_le_ofReal) y

/-- **Bounded multivariate Gaussian Anderson shift inequality**: for a bowl-shaped loss `W`,
`0 ≤ b`, mean `m`, positive semidefinite covariance `S`, and any shift `x`,
`∫ h, min b (W h) ∂(multivariateGaussian 0 S) ≤
  ∫ h, min b (W (x - h)) ∂(multivariateGaussian m S)`. -/
theorem IsBowlShaped.le_integral_sub_of_multivariateGaussian {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {W : EuclideanSpace ℝ ι → ℝ} (hW : IsBowlShaped W) {b : ℝ} (hb : 0 ≤ b)
    (m x : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    ∫ h, min b (W h) ∂(multivariateGaussian 0 S) ≤
      ∫ h, min b (W (x - h)) ∂(multivariateGaussian m S) := by
  let Wb : EuclideanSpace ℝ ι → ℝ := fun u ↦ min b (W u)
  have hWb : IsBowlShaped Wb := hW.min_isBowlShaped hb
  have hWb_bdd (u : EuclideanSpace ℝ ι) : ‖Wb u‖ ≤ b := by
    rw [Real.norm_of_nonneg (hWb.nonneg u)]; exact min_le_left b (W u)
  have hand_enn := hWb.le_lintegral_add_of_isGaussian (multivariateGaussian 0 S)
    integral_id_multivariateGaussian (x - m)
  have hint0 : Integrable Wb (multivariateGaussian 0 S) :=
    Integrable.of_bound hWb.measurable.aestronglyMeasurable b (ae_of_all _ hWb_bdd)
  have hint_shift : Integrable (fun u ↦ Wb (u + (x - m))) (multivariateGaussian 0 S) :=
    Integrable.of_bound (hWb.measurable.comp (measurable_id.add_const _)).aestronglyMeasurable
      b (ae_of_all _ fun u ↦ hWb_bdd _)
  have hand_real : ∫ u, Wb u ∂(multivariateGaussian 0 S) ≤
      ∫ u, Wb (u + (x - m)) ∂(multivariateGaussian 0 S) := by
    refine (ENNReal.ofReal_le_ofReal_iff
      (integral_nonneg fun u ↦ hWb.nonneg (u + (x - m)))).mp ?_
    rw [ofReal_integral_eq_lintegral_ofReal hint0 (ae_of_all _ hWb.nonneg),
      ofReal_integral_eq_lintegral_ofReal hint_shift (ae_of_all _ fun u ↦ hWb.nonneg _)]
    exact hand_enn
  have hmap : (multivariateGaussian m S).map (fun h ↦ m - h) = multivariateGaussian 0 S := by
    have h1 := TauCeti.Probability.map_add_smul_multivariateGaussian m hS m (-1)
    have hmean : m + (-1 : ℝ) • m = 0 := by simp
    have hcov : (-1 : ℝ) ^ 2 • S = S := by simp
    rw [hmean, hcov] at h1
    simpa only [neg_one_smul, ← sub_eq_add_neg] using h1
  refine hand_real.trans_eq ?_
  rw [← hmap, integral_map (f := fun u ↦ Wb (u + (x - m))) (by fun_prop)
    (hWb.measurable.comp (measurable_id.add_const _)).aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun h ↦ by dsimp only [Wb]; congr 1; abel_nf)

end BowlShaped

/-! ### 2. Ball Regularity Implies Global Local Regularity -/

section BallRegularity

private lemma inner_toEuclideanLin_transpose {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix κ ι ℝ) (x : EuclideanSpace ℝ κ)
    (y : EuclideanSpace ℝ ι) :
    ⟪x, A.toEuclideanLin y⟫ = ⟪A.transpose.toEuclideanLin x, y⟫ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

private lemma toEuclideanLin_mul_apply {ι κ τ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (A : Matrix τ κ ℝ) (B : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma integrable_and_integral_exp_lin_of_hasLaw {I₀ E' : Type*} [Fintype I₀]
    [DecidableEq I₀] [MeasurableSpace E'] (μ : Measure E')
    {Z : E' → EuclideanSpace ℝ I₀} {I_mat : Matrix I₀ I₀ ℝ} (hI : I_mat.PosSemidef)
    (hZ : HasLaw Z (multivariateGaussian 0 I_mat) μ) (h : EuclideanSpace ℝ I₀) :
    Integrable (fun x ↦ Real.exp (⟪h, Z x⟫ - ⟪h, I_mat.toEuclideanLin h⟫ / 2)) μ ∧
      ∫ x, Real.exp (⟪h, Z x⟫ - ⟪h, I_mat.toEuclideanLin h⟫ / 2) ∂μ = 1 := by
  let σ_sq : ℝ≥0 := ⟨⟪h, I_mat.toEuclideanLin h⟫, by
    rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.inner_toEuclideanCLM]
    exact hI.dotProduct_mulVec_nonneg h.ofLp⟩
  have hv : (⟨h.ofLp ⬝ᵥ I_mat.mulVec h.ofLp, hI.dotProduct_mulVec_nonneg h.ofLp⟩ : ℝ≥0) =
      σ_sq := by
    ext; exact (Matrix.inner_toEuclideanCLM I_mat h h).symm.trans
      (congrArg (⟪h, ·⟫) (Matrix.toEuclideanCLM_apply I_mat h))
  have hproj' : HasLaw (fun x ↦ ⟪Z x, h⟫) (gaussianReal 0 σ_sq) μ := by
    simpa [inner_zero_left, hv] using hasLaw_inner_right_multivariateGaussian hI hZ h
  have hfun : (fun x ↦ ⟪Z x, h⟫ + -(σ_sq : ℝ) / 2) =
      fun x ↦ ⟪h, Z x⟫ - ⟪h, I_mat.toEuclideanLin h⟫ / 2 := by
    ext x; rw [show (σ_sq : ℝ) = ⟪h, I_mat.toEuclideanLin h⟫ from rfl, real_inner_comm]; ring
  have hlin_law : HasLaw (fun x ↦ ⟪h, Z x⟫ - ⟪h, I_mat.toEuclideanLin h⟫ / 2)
      (gaussianReal (-(σ_sq : ℝ) / 2) σ_sq) μ := by
    simpa [hfun] using gaussianReal_add_const hproj' (-(σ_sq : ℝ) / 2)
  refine ⟨by simpa [one_mul] using
      hlin_law.integrable_fun_comp (integrable_exp_mul_gaussianReal (μ := -(σ_sq : ℝ) / 2) 1), ?_⟩
  rw [← Function.comp_def,
    hlin_law.integral_comp Real.continuous_exp.measurable.aestronglyMeasurable]
  exact integral_exp_gaussianReal_neg_half_var σ_sq

private lemma integrable_exp_mul_inner_snd
    {I₀ K₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    (μ_joint : Measure (EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀))
    {I_mat : Matrix I₀ I₀ ℝ} (hI : I_mat.PosSemidef)
    (hΔ : μ_joint.map Prod.snd = multivariateGaussian 0 I_mat)
    (v : EuclideanSpace ℝ I₀) (r : ℝ) :
    Integrable (fun p : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ ↦ Real.exp (r * ⟪v, p.2⟫))
      μ_joint := by
  have hlaw := hasLaw_inner_right_multivariateGaussian (P' := μ_joint) (Z := Prod.snd) hI
    ⟨measurable_snd.aemeasurable, hΔ⟩ v
  rw [show (fun p : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ ↦ Real.exp (r * ⟪v, p.2⟫)) =
      (fun x : ℝ ↦ Real.exp (r * x)) ∘ (fun p ↦ ⟪p.2, v⟫) from
    funext fun p ↦ by simp [real_inner_comm]]
  exact hlaw.integrable_fun_comp (integrable_exp_mul_gaussianReal r)

private lemma integrableExpSet_withDensity_eq_univ
    {I₀ K₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    (μ_joint : Measure (EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀))
    {I_mat : Matrix I₀ I₀ ℝ} (hI : I_mat.PosSemidef)
    (hΔ : μ_joint.map Prod.snd = multivariateGaussian 0 I_mat)
    {g : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ → ℝ} (hg_meas : Measurable g)
    (hg0 : ∀ x, 0 ≤ g x) (hg_bdd : ∀ x, g x ≤ 3) (v : EuclideanSpace ℝ I₀) :
    integrableExpSet (fun p : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ ↦ ⟪v, p.2⟫)
      (μ_joint.withDensity (fun p ↦ ENNReal.ofReal (g p))) = Set.univ := by
  ext r; simp only [integrableExpSet, mem_ofPred_eq, mem_univ, iff_true]
  rw [show (fun p ↦ ENNReal.ofReal (g p)) = fun p ↦ ((g p).toNNReal : ℝ≥0∞) from rfl,
    integrable_withDensity_iff_integrable_smul₀ (by fun_prop)]
  refine ((integrable_exp_mul_inner_snd μ_joint hI hΔ v r).const_mul 3).mono' (by fun_prop)
    (ae_of_all _ fun p ↦ ?_)
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (hg0 p), smul_eq_mul, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (hg0 p), abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (hg_bdd p) (Real.exp_pos _).le

private lemma cexp_weighted_analytic_continuation_nhds
    {I₀ K₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    (μ_joint : Measure (EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀))
    {I_mat : Matrix I₀ I₀ ℝ} (hI : I_mat.PosSemidef)
    (hΔ : μ_joint.map Prod.snd = multivariateGaussian 0 I_mat)
    {θ : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ → ℝ} (hθ_meas : Measurable θ)
    (v : EuclideanSpace ℝ I₀) {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g Set.univ)
    {η : ℝ} (hη : 0 < η)
    (hreal : ∀ r : ℝ, |r| < η →
      ∫ p, cexp ((θ p : ℂ) * I) * (Real.exp (r * ⟪v, p.2⟫) : ℂ) ∂μ_joint = g r)
    (z : ℂ) :
    ∫ p, cexp ((θ p : ℂ) * I) * cexp (z * (⟪v, p.2⟫ : ℂ)) ∂μ_joint = g z := by
  let X : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ → ℝ := fun p ↦ ⟪v, p.2⟫
  let w₁ : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ → ℝ := fun p ↦ Real.cos (θ p) + 2
  let w₂ : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ → ℝ := fun p ↦ Real.sin (θ p) + 2
  have hw₁0 (p) : 0 ≤ w₁ p := by dsimp [w₁]; linarith [Real.neg_one_le_cos (θ p)]
  have hw₁3 (p) : w₁ p ≤ 3 := by dsimp [w₁]; linarith [Real.cos_le_one (θ p)]
  have hw₂0 (p) : 0 ≤ w₂ p := by dsimp [w₂]; linarith [Real.neg_one_le_sin (θ p)]
  have hw₂3 (p) : w₂ p ≤ 3 := by dsimp [w₂]; linarith [Real.sin_le_one (θ p)]
  let μ₁ := μ_joint.withDensity (fun p ↦ ENNReal.ofReal (w₁ p))
  let μ₂ := μ_joint.withDensity (fun p ↦ ENNReal.ofReal (w₂ p))
  have h_ana (μ_w : Measure (EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀))
      (heq : integrableExpSet X μ_w = Set.univ) : AnalyticOnNhd ℂ (complexMGF X μ_w) Set.univ :=
    (show {w : ℂ | w.re ∈ interior (integrableExpSet X μ_w)} = Set.univ by simp [heq]) ▸
      analyticOnNhd_complexMGF
  have h1 := h_ana μ₁
    (integrableExpSet_withDensity_eq_univ μ_joint hI hΔ (by fun_prop) hw₁0 hw₁3 v)
  have h2 := h_ana μ₂
    (integrableExpSet_withDensity_eq_univ μ_joint hI hΔ (by fun_prop) hw₂0 hw₂3 v)
  have h0 := h_ana μ_joint (by
    simpa using integrableExpSet_withDensity_eq_univ μ_joint hI hΔ
      measurable_const (fun _ ↦ zero_le_one) (fun _ ↦ by norm_num) v)
  have h_decomp : (fun w ↦ ∫ p, cexp ((θ p : ℂ) * I) * cexp (w * (X p : ℂ)) ∂μ_joint) =
      fun w ↦ (complexMGF X μ₁ w - 2 * complexMGF X μ_joint w) +
        I * (complexMGF X μ₂ w - 2 * complexMGF X μ_joint w) := by
    ext w
    have hμ_w (u : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ → ℝ) (hu_m : Measurable u)
        (hu0 : ∀ p, 0 ≤ u p) :
        complexMGF X (μ_joint.withDensity (fun p ↦ ENNReal.ofReal (u p))) w =
          ∫ p, (u p : ℂ) * cexp (w * (X p : ℂ)) ∂μ_joint := by
      dsimp only [complexMGF]
      rw [show (fun p ↦ ENNReal.ofReal (u p)) = fun p ↦ ((u p).toNNReal : ℝ≥0∞) from rfl,
        integral_withDensity_eq_integral_smul₀ (by fun_prop)]
      exact integral_congr_ae (ae_of_all _ fun p ↦ by
        simp [NNReal.smul_def, Real.coe_toNNReal _ (hu0 p), real_smul])
    rw [hμ_w w₁ (by fun_prop) hw₁0, hμ_w w₂ (by fun_prop) hw₂0]; dsimp only [complexMGF]
    let f0 := fun p ↦ cexp (w * (X p : ℂ))
    let f1 := fun p ↦ (w₁ p : ℂ) * f0 p
    let f2 := fun p ↦ (w₂ p : ℂ) * f0 p
    have hint0 : Integrable f0 μ_joint := (integrable_exp_mul_inner_snd μ_joint hI hΔ v w.re).mono'
      (by fun_prop) (ae_of_all _ fun p ↦ by rw [Complex.norm_exp]; simp [X])
    have hint1 : Integrable f1 μ_joint := hint0.bdd_mul (by fun_prop)
      (ae_of_all _ fun p ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (hw₁0 p)]; exact hw₁3 p)
    have hint2 : Integrable f2 μ_joint := hint0.bdd_mul (by fun_prop)
      (ae_of_all _ fun p ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (hw₂0 p)]; exact hw₂3 p)
    have hsplit : (fun p ↦ cexp ((θ p : ℂ) * I) * f0 p) =
        fun p ↦ (f1 p - (2 : ℂ) * f0 p) + I * (f2 p - (2 : ℂ) * f0 p) := by
      ext p; dsimp only [f1, f2, f0, w₁, w₂]; push_cast; rw [exp_mul_I]; ring
    change ∫ p, cexp ((θ p : ℂ) * I) * f0 p ∂μ_joint =
      (∫ p, f1 p ∂μ_joint - 2 * ∫ p, f0 p ∂μ_joint) +
        I * (∫ p, f2 p ∂μ_joint - 2 * ∫ p, f0 p ∂μ_joint)
    rw [hsplit, integral_add (f := fun p ↦ f1 p - (2 : ℂ) * f0 p)
        (g := fun p ↦ I * (f2 p - (2 : ℂ) * f0 p))
        (hint1.sub (hint0.const_mul 2)) ((hint2.sub (hint0.const_mul 2)).const_mul I),
      integral_const_mul I (fun p ↦ f2 p - (2 : ℂ) * f0 p),
      integral_sub (f := f1) (g := fun p ↦ (2 : ℂ) * f0 p) hint1 (hint0.const_mul 2),
      integral_sub (f := f2) (g := fun p ↦ (2 : ℂ) * f0 p) hint2 (hint0.const_mul 2),
      integral_const_mul (2 : ℂ) f0]
  have hF_ana : AnalyticOnNhd ℂ
      (fun w ↦ ∫ p, cexp ((θ p : ℂ) * I) * cexp (w * (X p : ℂ)) ∂μ_joint) Set.univ := by
    rw [h_decomp]; exact (h1.sub (analyticOnNhd_const.mul h0)).add
      (analyticOnNhd_const.mul (h2.sub (analyticOnNhd_const.mul h0)))
  refine hF_ana.eqOn_of_preconnected_of_frequently_eq hg isPreconnected_univ
    (z₀ := (0 : ℂ)) (mem_univ _) ?_ (mem_univ z)
  have hfreq_real : ∃ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), (x : ℂ) ∈ {w : ℂ |
      ∫ p, cexp ((θ p : ℂ) * I) * cexp (w * (X p : ℂ)) ∂μ_joint = g w} := by
    refine Filter.Eventually.frequently (eventually_nhdsWithin_of_eventually_nhds ?_)
    refine Metric.eventually_nhds_iff.mpr ⟨η, hη, fun {r} hr ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hr; simp only [mem_ofPred_eq, X]; rw [← hreal r hr]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by simp [Complex.ofReal_exp])
  exact (Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
    fun x hx ↦ by simpa using hx).frequently hfreq_real

private lemma tilted_subseq_tendstoInDistribution
    {I₀ K₀ : Type*} [Fintype I₀] [DecidableEq I₀] [Finite K₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → EuclideanSpace ℝ I₀ → Measure (Ω n)} [∀ n θ, IsProbabilityMeasure (P n θ)]
    {θ₀ : EuclideanSpace ℝ I₀} {r : ℕ → ℝ} {Δ : (n : ℕ) → Ω n → EuclideanSpace ℝ I₀}
    {Λ : (n : ℕ) → EuclideanSpace ℝ I₀ → Ω n → ℝ} {I₀_mat : Matrix I₀ I₀ ℝ}
    {ψ : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ K₀} {J : Matrix K₀ I₀ ℝ}
    {T : (n : ℕ) → Ω n → EuclideanSpace ℝ K₀}
    (hLAN : HasLAN atTop P θ₀ r Δ Λ I₀_mat) (h : EuclideanSpace ℝ I₀)
    (hψ_dir : Tendsto (fun n ↦ r n • (ψ (θ₀ + (r n)⁻¹ • h) - ψ θ₀)) atTop
      (𝓝 (J.toEuclideanLin h)))
    (hW_meas_loc : ∀ n, AEMeasurable (fun ω ↦ r n • (T n ω - ψ θ₀)) (P n (θ₀ + (r n)⁻¹ • h)))
    {μ_joint : Measure (EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀)}
    [IsProbabilityMeasure μ_joint]
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hJoint : TendstoInDistribution
      (fun k ω ↦ (r (φ k) • (T (φ k) ω - ψ θ₀), Δ (φ k) ω)) atTop
      (id : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ → EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀)
      (fun k ↦ P (φ k) θ₀) μ_joint)
    (hΔ_marg : μ_joint.map Prod.snd = multivariateGaussian 0 I₀_mat) :
    let Q_h := μ_joint.withDensity (fun p ↦ ENNReal.ofReal
      (Real.exp (⟪h, p.2⟫ - ⟪h, I₀_mat.toEuclideanLin h⟫ / 2)))
    ∃ hQ : IsProbabilityMeasure Q_h, (let _ := hQ
      TendstoInDistribution (fun k ω ↦ r (φ k) • (T (φ k) ω - ψ (θ₀ + (r (φ k))⁻¹ • h))) atTop
        (fun p ↦ p.1 - J.toEuclideanLin h) (fun k ↦ P (φ k) (θ₀ + (r (φ k))⁻¹ • h)) Q_h) := by
  classical
  let _ := Fintype.ofFinite K₀
  let W_seq : (n : ℕ) → Ω n → EuclideanSpace ℝ K₀ := fun n ω ↦ r n • (T n ω - ψ θ₀)
  have hW_meas_base (k : ℕ) : AEMeasurable (W_seq (φ k)) (P (φ k) θ₀) :=
    measurable_fst.comp_aemeasurable (hJoint.forall_aemeasurable k)
  let lin_h : EuclideanSpace ℝ I₀ → ℝ := fun z ↦ ⟪h, z⟫ - ⟪h, I₀_mat.toEuclideanLin h⟫ / 2
  have htriple : TendstoInDistribution (fun k ω ↦ (W_seq (φ k) ω, Λ (φ k) h ω)) atTop
      (fun p : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ ↦ (p.1, lin_h p.2))
      (fun k ↦ P (φ k) θ₀) μ_joint := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge
      (hJoint.continuous_comp
        (continuous_fst.prodMk ((continuous_const.inner continuous_snd).sub continuous_const)))
      (fun k ↦ (hW_meas_base k).prodMk (hLAN.aemeasurable_llr h (φ k))) fun ε hε ↦ ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((hLAN.tendsto_remainder h hε).comp hφ.tendsto_atTop)
      (fun _ ↦ measureReal_nonneg) fun k ↦ measureReal_mono fun ω hω ↦ ?_
    rw [mem_ofPred_eq] at hω ⊢
    change ε ≤ dist (W_seq (φ k) ω, Λ (φ k) h ω) (W_seq (φ k) ω, lin_h (Δ (φ k) ω)) at hω
    have hdist : dist (W_seq (φ k) ω, Λ (φ k) h ω) (W_seq (φ k) ω, lin_h (Δ (φ k) ω)) =
        |Λ (φ k) h ω - (⟪h, Δ (φ k) ω⟫ - (1 / 2) * ⟪h, I₀_mat.toEuclideanLin h⟫)| := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
      dsimp [lin_h]; congr 1; ring
    rwa [hdist] at hω
  obtain ⟨hexp_int, hexp_eq1⟩ := integrable_and_integral_exp_lin_of_hasLaw μ_joint
    hLAN.posSemidef ⟨measurable_snd.aemeasurable, hΔ_marg⟩ h
  let Q_h := μ_joint.withDensity (fun p ↦ ENNReal.ofReal (Real.exp (lin_h p.2)))
  have hQ_prob : IsProbabilityMeasure Q_h := isProbabilityMeasure_withDensity_of_integral_eq_one
    (ae_of_all _ fun _ ↦ Real.exp_nonneg _) hexp_int hexp_eq1
  let _ := hQ_prob; refine ⟨hQ_prob, ?_⟩
  have hac_sub := hφ.tendsto_atTop.eventually (hLAN.eventually_ac h)
  have hrn_sub := hφ.tendsto_atTop.eventually (hLAN.eventually_rnDeriv h)
  let Λ_mod : (k : ℕ) → Ω (φ k) → ℝ := fun k ↦
    if (P (φ k) (θ₀ + (r (φ k))⁻¹ • h) ≪ P (φ k) θ₀) ∧
        ((fun ω ↦ ((P (φ k) (θ₀ + (r (φ k))⁻¹ • h)).rnDeriv (P (φ k) θ₀) ω).toReal)
          =ᵐ[P (φ k) θ₀] fun ω ↦ Real.exp (Λ (φ k) h ω))
    then Λ (φ k) h else fun _ ↦ 0
  have hJoint_exp : TendstoInDistribution (fun k ω ↦ (W_seq (φ k) ω, Real.exp (Λ_mod k ω))) atTop
      (fun p : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ ↦ (p.1, Real.exp (lin_h p.2)))
      (fun k ↦ P (φ k) θ₀) μ_joint := by
    have hraw := htriple.continuous_comp
      (continuous_fst.prodMk (Real.continuous_exp.comp continuous_snd))
    refine ⟨fun k ↦ ?_, hraw.aemeasurable_limit, hraw.tendsto.congr' ?_⟩
    · dsimp only [Λ_mod]; split_ifs
      exacts [hraw.forall_aemeasurable k, (hW_meas_base k).prodMk aemeasurable_const]
    · filter_upwards [hac_sub, hrn_sub] with k h1 h2
      exact Subtype.ext (congrArg (Measure.map · (P (φ k) θ₀))
        (funext fun ω ↦ by dsimp only [Function.comp_def, Λ_mod]; simp [h1, h2]))
  have hW_Qh : TendstoInDistribution (fun k ω ↦ W_seq (φ k) ω) atTop Prod.fst
      (fun k ↦ P (φ k) (θ₀ + (r (φ k))⁻¹ • h)) Q_h := by
    refine tendstoInDistribution_withDensity_of_approx_density hJoint_exp
      (fun k ↦ hW_meas_loc (φ k)) (fun _ _ ↦ Real.exp_nonneg _) (fun k ↦ by
        dsimp only [Λ_mod]; split_ifs with hk
        · exact Measure.integrable_toReal_rnDeriv.congr hk.2
        · simp only [Real.exp_zero]; exact integrable_const 1)
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _) hexp_int hexp_eq1
      (b := fun _ ↦ 0) tendsto_const_nhds ?_
    filter_upwards [hac_sub, hrn_sub] with k h1 h2 A hA
    have hint : ∫ ω in A, Real.exp (Λ (φ k) h ω) ∂(P (φ k) θ₀) =
        (P (φ k) (θ₀ + (r (φ k))⁻¹ • h)).real A := by
      rw [← Measure.setIntegral_toReal_rnDeriv h1 A]
      exact setIntegral_congr_ae hA (by filter_upwards [h2] with ω hω _ using hω.symm)
    simp [Λ_mod, h1, h2, hint]
  have hW_shift : TendstoInDistribution (fun k ω ↦ W_seq (φ k) ω - J.toEuclideanLin h) atTop
      (fun p : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ ↦ p.1 - J.toEuclideanLin h)
      (fun k ↦ P (φ k) (θ₀ + (r (φ k))⁻¹ • h)) Q_h :=
    hW_Qh.continuous_comp (g := fun y : EuclideanSpace ℝ K₀ ↦ y - J.toEuclideanLin h)
      (continuous_id.sub continuous_const)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hW_shift (fun k ↦ ?_) fun ε hε ↦ ?_
  · rw [show (fun ω ↦ r (φ k) • (T (φ k) ω - ψ (θ₀ + (r (φ k))⁻¹ • h))) =
        fun ω ↦ W_seq (φ k) ω - r (φ k) • (ψ (θ₀ + (r (φ k))⁻¹ • h) - ψ θ₀) from
      funext fun ω ↦ by dsimp only [W_seq]; rw [← smul_sub]; abel_nf]
    exact (hW_meas_loc (φ k)).sub_const _
  · refine tendsto_const_nhds.congr'
      ((Metric.tendsto_nhds.mp (hψ_dir.comp hφ.tendsto_atTop) (ε / 2) (half_pos hε)).mono
        fun k hk ↦ ?_)
    have hempty : {ω : Ω (φ k) | ε ≤ dist (r (φ k) • (T (φ k) ω - ψ (θ₀ + (r (φ k))⁻¹ • h)))
        (W_seq (φ k) ω - J.toEuclideanLin h)} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω ↦ ?_
      rw [mem_ofPred_eq, dist_eq_norm, norm_sub_rev,
        show (W_seq (φ k) ω - J.toEuclideanLin h) -
          r (φ k) • (T (φ k) ω - ψ (θ₀ + (r (φ k))⁻¹ • h)) =
          r (φ k) • (ψ (θ₀ + (r (φ k))⁻¹ • h) - ψ θ₀) - J.toEuclideanLin h from by
        dsimp [W_seq]; rw [smul_sub, smul_sub, smul_sub]; abel] at hω
      linarith [show ‖r (φ k) • (ψ (θ₀ + (r (φ k))⁻¹ • h) - ψ θ₀) - J.toEuclideanLin h‖ < ε / 2
        from by simpa [dist_eq_norm] using hk]
    dsimp only [Function.comp_def]; rw [hempty, measureReal_empty]

private lemma tendsto_directional_of_hasFDerivAt {ι E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ι} {r : ι → ℝ} {ψ : E → F} {θ₀ : E} {L : E →L[ℝ] F}
    (hr : Tendsto r l atTop) (hψ : HasFDerivAt ψ L θ₀) (h : E) :
    Tendsto (fun i ↦ r i • (ψ (θ₀ + (r i)⁻¹ • h) - ψ θ₀)) l (𝓝 (L h)) := by
  by_cases hh : h = 0
  · subst hh; simpa using tendsto_const_nhds
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (hψ.isLittleO.bound (by positivity : 0 < ε / (2 * ‖h‖)))
  filter_upwards [hr.eventually (eventually_gt_atTop (max 1 (‖h‖ / δ)))] with i hri
  have hri_pos : 0 < r i := zero_lt_one.trans_le ((le_max_left 1 _).trans hri.le)
  have hstep_lt : ‖(r i)⁻¹ • h‖ < δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hri_pos.le),
      inv_mul_lt_iff₀ hri_pos]
    exact (div_lt_iff₀ hδ_pos).mp ((le_max_right 1 _).trans_lt hri)
  have hf := hδ (by simpa [dist_eq_norm] using hstep_lt : dist (θ₀ + (r i)⁻¹ • h) θ₀ < δ)
  simp only [add_sub_cancel_left, map_smul] at hf
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _),
    show r i • (ψ (θ₀ + (r i)⁻¹ • h) - ψ θ₀) - L h =
      r i • (ψ (θ₀ + (r i)⁻¹ • h) - ψ θ₀ - (r i)⁻¹ • L h) from by
    rw [smul_sub (r i) (_ - _) _, smul_inv_smul₀ hri_pos.ne'], norm_smul,
    Real.norm_of_nonneg hri_pos.le]
  calc r i * ‖ψ (θ₀ + (r i)⁻¹ • h) - ψ θ₀ - (r i)⁻¹ • L h‖
    _ ≤ r i * (ε / (2 * ‖h‖) * ‖(r i)⁻¹ • h‖) := mul_le_mul_of_nonneg_left hf hri_pos.le
    _ = ε / 2 := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hri_pos.le)]; field_simp
    _ < ε := half_lt_self hε

/-- **Ball regularity implies global local regularity** (directional-derivative form): in a
sequential LAN experiment with strictly positive definite Fisher information `I₀_mat`, if `ψ`
has directional derivative `J` at `θ₀`, `T n` is a.e.-measurable under all local alternatives, and
`r n • (T n - ψ (θ₀ + (r n)⁻¹ • h))` converges in distribution to `M` for all `h` in an open ball
`‖h‖ < δ` (`0 < δ`), then `T` is locally regular for `ψ` at `θ₀` with limit law `M` along every
direction `h`. -/
theorem isLocallyRegularEstimator_of_ball
    {I₀ K₀ : Type*} [Fintype I₀] [DecidableEq I₀] [Fintype K₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → EuclideanSpace ℝ I₀ → Measure (Ω n)} [∀ n θ, IsProbabilityMeasure (P n θ)]
    {θ₀ : EuclideanSpace ℝ I₀} {r : ℕ → ℝ} {Δ : (n : ℕ) → Ω n → EuclideanSpace ℝ I₀}
    {Λ : (n : ℕ) → EuclideanSpace ℝ I₀ → Ω n → ℝ} {I₀_mat : Matrix I₀ I₀ ℝ}
    {ψ : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ K₀} {J : Matrix K₀ I₀ ℝ}
    {T : (n : ℕ) → Ω n → EuclideanSpace ℝ K₀} {M : Measure (EuclideanSpace ℝ K₀)}
    [IsProbabilityMeasure M]
    (hLAN : HasLAN atTop P θ₀ r Δ Λ I₀_mat) (hI₀ : I₀_mat.PosDef)
    (hψ_dir : ∀ h : EuclideanSpace ℝ I₀,
      Tendsto (fun n ↦ r n • (ψ (θ₀ + (r n)⁻¹ • h) - ψ θ₀)) atTop (𝓝 (J.toEuclideanLin h)))
    (hT_meas : ∀ h : EuclideanSpace ℝ I₀, ∀ n, AEMeasurable (T n) (P n (θ₀ + (r n)⁻¹ • h)))
    {δ : ℝ} (hδ : 0 < δ)
    (hReg_ball : ∀ h : EuclideanSpace ℝ I₀, ‖h‖ < δ →
      TendstoInDistribution (fun n ω ↦ r n • (T n ω - ψ (θ₀ + (r n)⁻¹ • h))) atTop
        (id : EuclideanSpace ℝ K₀ → EuclideanSpace ℝ K₀) (fun n ↦ P n (θ₀ + (r n)⁻¹ • h)) M) :
    IsLocallyRegularEstimator atTop P θ₀ r ψ T M := by
  classical
  let W_seq : (n : ℕ) → Ω n → EuclideanSpace ℝ K₀ := fun n ω ↦ r n • (T n ω - ψ θ₀)
  have hW_meas_loc (h : EuclideanSpace ℝ I₀) (n : ℕ) :
      AEMeasurable (W_seq n) (P n (θ₀ + (r n)⁻¹ • h)) :=
    ((hT_meas h n).sub_const _).const_smul (r n)
  have hW_base : TendstoInDistribution W_seq atTop
      (id : EuclideanSpace ℝ K₀ → EuclideanSpace ℝ K₀) (fun n ↦ P n θ₀) M := by
    simpa [W_seq] using hReg_ball 0 (by simpa using hδ)
  have hTight : IsTightMeasureSet
      (Set.range fun n ↦ (P n θ₀).map (fun ω ↦ (W_seq n ω, Δ n ω))) :=
    isTightMeasureSet_range_prodMk_of_tendstoInDistribution hW_base hLAN.tendstoInDistribution_id
  have hWΔ_prob (n : ℕ) : IsProbabilityMeasure ((P n θ₀).map (fun ω ↦ (W_seq n ω, Δ n ω))) :=
    (Measure.isProbabilityMeasure_map_iff
      ((hW_base.forall_aemeasurable n).prodMk (hLAN.aemeasurable_score_base n))).mpr inferInstance
  let μs : ℕ → ProbabilityMeasure (EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀) := fun n ↦
    ⟨(P n θ₀).map (fun ω ↦ (W_seq n ω, Δ n ω)), hWΔ_prob n⟩
  let _ : FirstCountableTopology
      (ProbabilityMeasure (EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀)) := inferInstance
  have hcomp : IsCompact (closure (Set.range μs)) := by
    refine isCompact_closure_of_isTightMeasureSet (hTight.subset ?_)
    rintro _ ⟨a, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  intro h
  refine ⟨fun n ↦ ((hT_meas h n).sub_const _).const_smul (r n), aemeasurable_id, ?_⟩
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ψ₀, _, hns_mono⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨μ_sub, -, θ₀_sub, hθ₀_mono, hlim_sub⟩ :=
    hcomp.isSeqCompact fun k ↦ subset_closure (mem_range_self ((ns ∘ ψ₀) k))
  let φ : ℕ → ℕ := ns ∘ ψ₀ ∘ θ₀_sub
  have hφ : StrictMono φ := hns_mono.comp hθ₀_mono
  let μ_raw : Measure (EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀) := μ_sub
  have hJoint_sub : TendstoInDistribution (fun k ω ↦ (W_seq (φ k) ω, Δ (φ k) ω)) atTop
      (id : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ → EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀)
      (fun k ↦ P (φ k) θ₀) μ_raw := by
    refine ⟨fun k ↦ (hW_base.forall_aemeasurable (φ k)).prodMk
        (hLAN.aemeasurable_score_base (φ k)), aemeasurable_id, ?_⟩
    rwa [show (μ_raw.map id).toProbabilityMeasure = μ_sub from
      ProbabilityMeasure.toMeasure_injective Measure.map_id]
  have hΔ_sub : μ_raw.map Prod.snd = multivariateGaussian 0 I₀_mat := by
    simpa [Measure.map_id] using tendstoInDistribution_unique (fun k ω ↦ Δ (φ k) ω)
      (hJoint_sub.continuous_comp continuous_snd)
      (hLAN.tendstoInDistribution_id.comp_tendsto hφ.tendsto_atTop)
  obtain ⟨hQ, hW_Qh⟩ := tilted_subseq_tendstoInDistribution hLAN h (hψ_dir h)
    (hW_meas_loc h) hφ hJoint_sub hΔ_sub
  let _ := hQ
  let Q_h := μ_raw.withDensity (fun p ↦ ENNReal.ofReal
    (Real.exp (⟪h, p.2⟫ - ⟪h, I₀_mat.toEuclideanLin h⟫ / 2)))
  have hQ_eq : Q_h.map (fun p ↦ p.1 - J.toEuclideanLin h) = M := by
    have _ : IsProbabilityMeasure (Q_h.map (fun p ↦ p.1 - J.toEuclideanLin h)) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    apply Measure.ext_of_charFun; ext t
    let g : ℂ → ℂ := fun z ↦ charFun M t *
      cexp (((⟪h, I₀_mat.toEuclideanLin h⟫ : ℂ) / 2) * z ^ 2 +
        ((⟪J.toEuclideanLin h, t⟫ : ℂ) * I) * z)
    have hg_ana : AnalyticOnNhd ℂ g Set.univ := analyticOnNhd_const.mul (AnalyticOnNhd.cexp
      ((analyticOnNhd_const.mul (analyticOnNhd_id.pow 2)).add
        (analyticOnNhd_const.mul analyticOnNhd_id)))
    let η : ℝ := δ / (‖h‖ + 1)
    have hη : 0 < η := by positivity
    have hreal (r₀ : ℝ) (hr₀ : |r₀| < η) :
        ∫ p, cexp ((⟪p.1, t⟫ : ℂ) * I) * (Real.exp (r₀ * ⟪h, p.2⟫) : ℂ) ∂μ_raw = g r₀ := by
      let h' := r₀ • h
      have hh'_norm : ‖h'‖ < δ := by
        dsimp only [h']; rw [norm_smul, Real.norm_eq_abs]
        calc |r₀| * ‖h‖ ≤ |r₀| * (‖h‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg r₀)
          _ < η * (‖h‖ + 1) := mul_lt_mul_of_pos_right hr₀ (by positivity)
          _ = δ := by dsimp [η]; field_simp
      obtain ⟨hQ', hW_Qh'⟩ := tilted_subseq_tendstoInDistribution hLAN h' (hψ_dir h')
        (hW_meas_loc h') hφ hJoint_sub hΔ_sub
      let _ := hQ'
      have htilt' := tendstoInDistribution_unique _ hW_Qh'
        ((hReg_ball h' hh'_norm).comp_tendsto hφ.tendsto_atTop)
      rw [Measure.map_id] at htilt'
      have hM := congrArg (fun ν ↦ charFun ν t) htilt'
      rw [charFun_apply, integral_map (by fun_prop) (by fun_prop),
        show (fun p : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ ↦ ENNReal.ofReal
            (Real.exp (⟪h', p.2⟫ - ⟪h', I₀_mat.toEuclideanLin h'⟫ / 2))) =
          fun p ↦ ((Real.exp (⟪h', p.2⟫ - ⟪h', I₀_mat.toEuclideanLin h'⟫ / 2)).toNNReal : ℝ≥0∞)
          from rfl, integral_withDensity_eq_integral_smul₀ (by fun_prop)] at hM
      have hM' : charFun M t = cexp (-((⟪J.toEuclideanLin h', t⟫ : ℂ) * I) -
          (⟪h', I₀_mat.toEuclideanLin h'⟫ : ℂ) / 2) *
          ∫ p, cexp ((⟪p.1, t⟫ : ℂ) * I) * (Real.exp (r₀ * ⟪h, p.2⟫) : ℂ) ∂μ_raw := by
        rw [← hM, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
        dsimp only
        rw [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_nonneg _), real_smul,
          Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
          ← Complex.exp_add]
        congr 1; rw [show ⟪h', p.2⟫ = r₀ * ⟪h, p.2⟫ from by dsimp [h']; rw [real_inner_smul_left],
          inner_sub_left p.1 (J.toEuclideanLin h') t]; push_cast; ring
      have hexp0 : cexp (-((⟪J.toEuclideanLin h', t⟫ : ℂ) * I) -
          (⟪h', I₀_mat.toEuclideanLin h'⟫ : ℂ) / 2) *
          cexp ((⟪h, I₀_mat.toEuclideanLin h⟫ : ℂ) / 2 * (r₀ : ℂ) ^ 2 +
            (⟪J.toEuclideanLin h, t⟫ : ℂ) * I * (r₀ : ℂ)) = 1 := by
        rw [← Complex.exp_add, show ⟪h', I₀_mat.toEuclideanLin h'⟫ =
            r₀ ^ 2 * ⟪h, I₀_mat.toEuclideanLin h⟫ from by
          dsimp only [h']; rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring,
          show ⟪J.toEuclideanLin h', t⟫ = r₀ * ⟪J.toEuclideanLin h, t⟫ from by
          dsimp only [h']; rw [map_smul, real_inner_smul_left]]
        push_cast; rw [show (-((r₀ : ℂ) * (⟪J.toEuclideanLin h, t⟫ : ℂ) * I) -
          (r₀ : ℂ) ^ 2 * (⟪h, I₀_mat.toEuclideanLin h⟫ : ℂ) / 2) +
          ((⟪h, I₀_mat.toEuclideanLin h⟫ : ℂ) / 2 * (r₀ : ℂ) ^ 2 +
          (⟪J.toEuclideanLin h, t⟫ : ℂ) * I * (r₀ : ℂ)) = 0 by ring, Complex.exp_zero]
      dsimp only [g]; rw [hM']
      set J_int := ∫ p, cexp ((⟪p.1, t⟫ : ℂ) * I) * (Real.exp (r₀ * ⟪h, p.2⟫) : ℂ) ∂μ_raw
      calc J_int = 1 * J_int := (one_mul _).symm
        _ = _ := by rw [← hexp0]; ring
    have h_at_1 := cexp_weighted_analytic_continuation_nhds μ_raw hI₀.posSemidef hΔ_sub
      (by fun_prop) h hg_ana hη hreal 1
    rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    dsimp only [Q_h]
    rw [show (fun p : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ ↦ ENNReal.ofReal
        (Real.exp (⟪h, p.2⟫ - ⟪h, I₀_mat.toEuclideanLin h⟫ / 2))) =
      fun p ↦ ((Real.exp (⟪h, p.2⟫ - ⟪h, I₀_mat.toEuclideanLin h⟫ / 2)).toNNReal : ℝ≥0∞)
      from rfl, integral_withDensity_eq_integral_smul₀ (by fun_prop)]
    have hsplit : ∫ p, (Real.exp (⟪h, p.2⟫ - ⟪h, I₀_mat.toEuclideanLin h⟫ / 2)).toNNReal •
          cexp ((⟪p.1 - J.toEuclideanLin h, t⟫ : ℂ) * I) ∂μ_raw =
        cexp (-((⟪J.toEuclideanLin h, t⟫ : ℂ) * I) - (⟪h, I₀_mat.toEuclideanLin h⟫ : ℂ) / 2) *
          ∫ p, cexp ((⟪p.1, t⟫ : ℂ) * I) * cexp (1 * (⟪h, p.2⟫ : ℂ)) ∂μ_raw := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      dsimp only
      rw [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_nonneg _), real_smul,
        Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; rw [inner_sub_left p.1 (J.toEuclideanLin h) t]; push_cast; ring
    rw [hsplit, h_at_1]; dsimp only [g]
    rw [mul_left_comm, ← Complex.exp_add, show (-((⟪J.toEuclideanLin h, t⟫ : ℂ) * I) -
      (⟪h, I₀_mat.toEuclideanLin h⟫ : ℂ) / 2) + ((⟪h, I₀_mat.toEuclideanLin h⟫ : ℂ) / 2 * 1 ^ 2 +
      (⟪J.toEuclideanLin h, t⟫ : ℂ) * I * 1) = 0 by ring, Complex.exp_zero, mul_one]
  have hpm : (Q_h.map (fun p ↦ p.1 - J.toEuclideanLin h)).toProbabilityMeasure =
      (M.map id).toProbabilityMeasure :=
    (Measure.toProbabilityMeasure_inj _ _).mpr (hQ_eq.trans Measure.map_id.symm)
  exact ⟨ψ₀ ∘ θ₀_sub, hpm ▸ hW_Qh.tendsto⟩

/-- Fréchet-derivative corollary of `ProbabilityTheory.isLocallyRegularEstimator_of_ball`. -/
theorem isLocallyRegularEstimator_of_ball_of_hasFDerivAt
    {I₀ K₀ : Type*} [Fintype I₀] [DecidableEq I₀] [Fintype K₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → EuclideanSpace ℝ I₀ → Measure (Ω n)} [∀ n θ, IsProbabilityMeasure (P n θ)]
    {θ₀ : EuclideanSpace ℝ I₀} {r : ℕ → ℝ} {Δ : (n : ℕ) → Ω n → EuclideanSpace ℝ I₀}
    {Λ : (n : ℕ) → EuclideanSpace ℝ I₀ → Ω n → ℝ} {I₀_mat : Matrix I₀ I₀ ℝ}
    {ψ : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ K₀} {J : Matrix K₀ I₀ ℝ}
    {T : (n : ℕ) → Ω n → EuclideanSpace ℝ K₀} {M : Measure (EuclideanSpace ℝ K₀)}
    [IsProbabilityMeasure M]
    (hLAN : HasLAN atTop P θ₀ r Δ Λ I₀_mat) (hI₀ : I₀_mat.PosDef)
    (hψ : HasFDerivAt ψ (LinearMap.toContinuousLinearMap J.toEuclideanLin) θ₀)
    (hT_meas : ∀ h : EuclideanSpace ℝ I₀, ∀ n, AEMeasurable (T n) (P n (θ₀ + (r n)⁻¹ • h)))
    {δ : ℝ} (hδ : 0 < δ)
    (hReg_ball : ∀ h : EuclideanSpace ℝ I₀, ‖h‖ < δ →
      TendstoInDistribution (fun n ω ↦ r n • (T n ω - ψ (θ₀ + (r n)⁻¹ • h))) atTop
        (id : EuclideanSpace ℝ K₀ → EuclideanSpace ℝ K₀) (fun n ↦ P n (θ₀ + (r n)⁻¹ • h)) M) :
    IsLocallyRegularEstimator atTop P θ₀ r ψ T M :=
  isLocallyRegularEstimator_of_ball hLAN hI₀
    (tendsto_directional_of_hasFDerivAt hLAN.tendsto_rate hψ) hT_meas hδ hReg_ball

end BallRegularity

/-! ### 3. Gaussian Convolution Trace Lower Bound -/

section SecondMomentTrace

/-- **Convolution trace lower bound (`ℝ≥0∞` form)**: if
`M = (multivariateGaussian 0 S).conv ν` for a positive semidefinite matrix `S` and probability
measure `ν`, then `ENNReal.ofReal (Matrix.trace S) ≤ ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂M`. -/
theorem lintegral_sq_norm_conv_ge_trace {K₀ : Type*} [Fintype K₀] [DecidableEq K₀]
    {S : Matrix K₀ K₀ ℝ} (hS : S.PosSemidef)
    {M ν : Measure (EuclideanSpace ℝ K₀)} [IsProbabilityMeasure M] [IsProbabilityMeasure ν]
    (hconv : M = (multivariateGaussian 0 S).conv ν) :
    ENNReal.ofReal (Matrix.trace S) ≤ ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂M := by
  by_cases htop : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂M = ⊤
  · rw [htop]; exact le_top
  have hint : Integrable (fun x : EuclideanSpace ℝ K₀ ↦ ‖x‖ ^ 2) M := by
    refine ⟨by fun_prop, ?_⟩
    rw [HasFiniteIntegral, show (fun x : EuclideanSpace ℝ K₀ ↦ ‖‖x‖ ^ 2‖ₑ) =
      fun x ↦ ENNReal.ofReal (‖x‖ ^ 2) from funext fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]]
    exact lt_top_iff_ne_top.mpr htop
  have hM_lp : MemLp id 2 M := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr hint
  obtain ⟨hν_lp, hcov, -⟩ := memLp_two_and_covMatrix_of_hajek_convolution hS hconv hM_lp
  have hν_psd : (TauCeti.covMatrix ν).PosSemidef := TauCeti.posSemidef_covMatrix ν hν_lp
  have htr_nonneg : 0 ≤ Matrix.trace (TauCeti.covMatrix ν) :=
    Finset.sum_nonneg fun i _ ↦ hν_psd.diag_nonneg
  have hnorm_eq := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    M hM_lp 0
  simp only [sub_zero] at hnorm_eq
  have htrace_le : Matrix.trace S ≤ ∫ x, ‖x‖ ^ 2 ∂M := by
    rw [hnorm_eq, hcov, Matrix.trace_add]
    linarith [sq_nonneg ‖∫ x, x ∂M‖]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal htrace_le

/-- **Convolution trace lower bound (`ℝ` form)**: if `M = (multivariateGaussian 0 S).conv ν` has
finite second moment (`MemLp id 2 M`), then `Matrix.trace S ≤ ∫ x, ‖x‖ ^ 2 ∂M`. -/
theorem integral_sq_norm_conv_ge_trace {K₀ : Type*} [Fintype K₀] [DecidableEq K₀]
    {S : Matrix K₀ K₀ ℝ} (hS : S.PosSemidef)
    {M ν : Measure (EuclideanSpace ℝ K₀)} [IsProbabilityMeasure M] [IsProbabilityMeasure ν]
    (hconv : M = (multivariateGaussian 0 S).conv ν) (hM_lp : MemLp id 2 M) :
    Matrix.trace S ≤ ∫ x, ‖x‖ ^ 2 ∂M := by
  have hint : Integrable (fun x : EuclideanSpace ℝ K₀ ↦ ‖x‖ ^ 2) M :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hM_lp
  have hle := lintegral_sq_norm_conv_ge_trace hS hconv
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).mp hle

end SecondMomentTrace

end ProbabilityTheory
