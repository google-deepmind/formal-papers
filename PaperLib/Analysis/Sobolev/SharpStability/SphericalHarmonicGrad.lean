module

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation

/-!
# Tangential Gradient and Sphere Green's Identity for Spherical Harmonics

This module develops the tangential spherical gradient `MvPolynomial.sphereGrad` of homogeneous
polynomials on the unit sphere `sphere (0 : EuclideanSpace ℝ σ) 1`, establishes parametric
continuity and radial differentiation of spherical integrals, and proves the sphere Green's
identity, tangential gradient orthogonality, and Dirichlet eigenvalue identity on `S^{|σ|-1}` for
spherical harmonics.

## Main declarations

* `MvPolynomial.sphereGrad`, `MvPolynomial.sphereGrad_def`, `MvPolynomial.inner_sphereGrad_self`,
  `MvPolynomial.continuous_sphereGrad`:
  tangential spherical gradient `∇_S P(u) = ∇P(u) - d P(u) u`, tangency, and continuity.
* `MvPolynomial.continuous_integral_toSphere_of_continuous`,
  `MvPolynomial.hasDerivAt_sphere_integral`:
  parametric continuity and radial derivative of integrals over `volume.toSphere`.
* `MvPolynomial.integral_inner_sphereGrad_toSphere_tangent`:
  sphere Green's identity pairing the tangential gradient of a `C¹` function `v(r₀ ·)` with
  `sphereGrad d P` for a harmonic homogeneous polynomial `P ∈ harmonicSubmodule σ ℝ d`.
* `MvPolynomial.integral_inner_sphereGrad_toSphere_eq_zero_of_ne`,
  `MvPolynomial.integral_inner_sphereGrad_toSphere`:
  `L²(volume.toSphere)` orthogonality and Dirichlet eigenvalue identity
  `∫_S ⟪∇_S P, ∇_S Q⟫ dμ_S = d (d + |σ| - 2) ∫_S P Q dμ_S`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal RealInnerProductSpace

private lemma norm_smul_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 ≤ r) (u : sphere (0 : E) 1) : ‖r • u.val‖ = r := by
  rw [norm_smul, Real.norm_of_nonneg hr, norm_eq_of_mem_sphere u, mul_one]

private lemma integrable_toSphere {σ : Type*} [Fintype σ] {F : Type*} [NormedAddCommGroup F]
    {f : sphere (0 : EuclideanSpace ℝ σ) 1 → F} (hf : Continuous f) :
    Integrable f (volume : Measure (EuclideanSpace ℝ σ)).toSphere :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma continuous_gradient_of_contDiff {σ : Type*} [Fintype σ]
    {v : EuclideanSpace ℝ σ → ℝ} (hv : ContDiff ℝ 1 v) : Continuous (gradient v) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ σ)).symm.continuous.comp
    (hv.continuous_fderiv one_ne_zero)

namespace MvPolynomial

section SphereGradient

variable {σ : Type*} [Fintype σ]

/-- Tangential gradient `∇_S P(u) = ∇P(u) - (d * P(u)) • u` of a degree-`d` polynomial
restricted to the unit sphere `sphere (0 : EuclideanSpace ℝ σ) 1`. -/
def sphereGrad (d : ℕ) (P : MvPolynomial σ ℝ) (u : sphere (0 : EuclideanSpace ℝ σ) 1) :
    EuclideanSpace ℝ σ :=
  gradient (fun y : EuclideanSpace ℝ σ ↦ eval y P) u.val - ((d : ℝ) * sphereEval P u) • u.val

/-- Unfolding lemma for `MvPolynomial.sphereGrad`. -/
theorem sphereGrad_def (d : ℕ) (P : MvPolynomial σ ℝ) (u : sphere (0 : EuclideanSpace ℝ σ) 1) :
    sphereGrad d P u =
      gradient (fun y : EuclideanSpace ℝ σ ↦ eval y P) u.val -
          ((d : ℝ) * sphereEval P u) • u.val := rfl

private lemma contDiff_eval_euclidean (P : MvPolynomial σ ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun x : EuclideanSpace ℝ σ ↦ eval x P) :=
  (AnalyticOnNhd.eval_continuousLinearMap
    (EuclideanSpace.equiv σ ℝ).toContinuousLinearMap P).contDiff

private lemma gradient_eval_apply (P : MvPolynomial σ ℝ) (x : EuclideanSpace ℝ σ) (i : σ) :
    gradient (fun y : EuclideanSpace ℝ σ ↦ eval y P) x i = eval x (pderiv i P) := by
  classical
  have h1 : gradient (fun y : EuclideanSpace ℝ σ ↦ eval y P) x i =
      ⟪gradient (fun y : EuclideanSpace ℝ σ ↦ eval y P) x, EuclideanSpace.single i 1⟫ := by
    rw [EuclideanSpace.inner_single_right]; simp
  rw [h1, inner_gradient_left, fderiv_eval_euclidean_single]

private lemma inner_gradient_eval_self {P : MvPolynomial σ ℝ} {d : ℕ} (hP : P.IsHomogeneous d)
    (x : EuclideanSpace ℝ σ) :
    ⟪gradient (fun y : EuclideanSpace ℝ σ ↦ eval y P) x, x⟫ = (d : ℝ) * eval x P := by
  rw [PiLp.inner_apply]
  have hsum : ∑ i : σ, x i * eval x (pderiv i P) = eval x (∑ i : σ, X i * pderiv i P) := by
    simp [map_sum, map_mul, eval_X]
  have hrew : ∑ i : σ, ⟪gradient (fun y : EuclideanSpace ℝ σ ↦ eval y P) x i, x i⟫ =
      ∑ i : σ, x i * eval x (pderiv i P) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.inner_apply, conj_trivial, gradient_eval_apply]
  rw [hrew, hsum, hP.sum_X_mul_pderiv, map_nsmul, nsmul_eq_mul]

private lemma gradient_eval_smul {P : MvPolynomial σ ℝ} {d : ℕ} (hP : P.IsHomogeneous d)
    (r : ℝ) (x : EuclideanSpace ℝ σ) :
    gradient (fun y : EuclideanSpace ℝ σ ↦ eval y P) (r • x) =
      r ^ (d - 1) • gradient (fun y : EuclideanSpace ℝ σ ↦ eval y P) x := by
  ext i; rw [PiLp.smul_apply, smul_eq_mul, gradient_eval_apply, gradient_eval_apply]
  have hcoord : (r • x : EuclideanSpace ℝ σ).ofLp = r • x.ofLp := rfl
  rw [hcoord, hP.pderiv.eval_smul]

omit [Fintype σ] in
private lemma eq_C_of_isHomogeneous_zero {P : MvPolynomial σ ℝ} (hP : P.IsHomogeneous 0) :
    P = C (P.coeff 0) := by
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hP; exact hP

/-- For a homogeneous polynomial `P` of degree `d`, `sphereGrad d P u` is tangent to the unit
sphere (`⟪sphereGrad d P u, u⟫ = 0`). -/
theorem inner_sphereGrad_self {P : MvPolynomial σ ℝ} {d : ℕ} (hP : P.IsHomogeneous d)
    (u : sphere (0 : EuclideanSpace ℝ σ) 1) : ⟪sphereGrad d P u, u.val⟫ = 0 := by
  rw [sphereGrad_def, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere u, one_pow, mul_one, inner_gradient_eval_self hP u.val, sphereEval_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, sub_self]

/-- Continuity of the tangential spherical gradient `sphereGrad d P` on the unit sphere. -/
theorem continuous_sphereGrad (d : ℕ) (P : MvPolynomial σ ℝ) : Continuous (sphereGrad d P) :=
  ((continuous_gradient_of_contDiff (contDiff_eval_euclidean (k := 1) P)).comp
    continuous_subtypeVal).sub
    ((continuous_const.mul (sphereEval P).continuous).smul continuous_subtypeVal)

private lemma hasDerivAt_max_zero_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ max 0 t ^ 2) (2 * max 0 x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_left hx.le, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq <|
      Filter.eventually_of_mem (Iio_mem_nhds hx) fun t ht ↦ by simp [max_eq_left ht.le]
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    simp only [zero_add, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, smul_zero, Real.norm_eq_abs, abs_pow]
    have hmax : |max 0 h| ≤ |h| := by
      rcases le_total h 0 with h0 | h0
      · simp [max_eq_left h0]
      · simp [max_eq_right h0]
    calc |max 0 h| ^ 2 ≤ |h| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hmax 2
      _ = |h| * |h| := sq |h|
      _ ≤ c * |h| := mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
  · rw [max_eq_right hx.le]
    exact (by simpa using hasDerivAt_pow 2 x : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x)
      |>.congr_of_eventuallyEq <|
        Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht ↦ by simp [max_eq_right ht.le]

private def quarticBump (a b t : ℝ) : ℝ := max 0 (t - a) ^ 2 * max 0 (b - t) ^ 2

private def quarticBumpDeriv (a b t : ℝ) : ℝ :=
  2 * max 0 (t - a) * max 0 (b - t) ^ 2 - max 0 (t - a) ^ 2 * (2 * max 0 (b - t))

private lemma hasDerivAt_quarticBump (a b t : ℝ) :
    HasDerivAt (quarticBump a b) (quarticBumpDeriv a b t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ max 0 (s - a) ^ 2) (2 * max 0 (t - a)) t := by
    have hc := HasDerivAt.scomp (𝕜 := ℝ) t (hasDerivAt_max_zero_sq (t - a))
      ((hasDerivAt_id t).sub_const a)
    rw [smul_eq_mul, one_mul] at hc; exact hc
  have h2 : HasDerivAt (fun s : ℝ ↦ max 0 (b - s) ^ 2) (-(2 * max 0 (b - t))) t := by
    have hc := HasDerivAt.scomp (𝕜 := ℝ) t (hasDerivAt_max_zero_sq (b - t))
      ((hasDerivAt_const t b).sub (hasDerivAt_id t))
    refine hc.congr_deriv ?_; rw [smul_eq_mul]; ring
  exact (h1.fun_mul h2).congr_deriv (by dsimp [quarticBumpDeriv]; ring)

private lemma quarticBump_eq_zero_of_notMem {a b t : ℝ} (ht : t ∉ Ioo a b) :
    quarticBump a b t = 0 ∧ quarticBumpDeriv a b t = 0 := by
  rcases le_or_gt t a with hta | hat
  · simp [quarticBump, quarticBumpDeriv, max_eq_left (sub_nonpos.mpr hta)]
  · simp [quarticBump, quarticBumpDeriv,
      max_eq_left (sub_nonpos.mpr (not_lt.mp fun htb ↦ ht ⟨hat, htb⟩))]

/-- Continuity of a parameter-dependent spherical integral `r ↦ ∫_S F r u dμ_S` for jointly
continuous `F`. -/
theorem continuous_integral_toSphere_of_continuous
    {F : ℝ → sphere (0 : EuclideanSpace ℝ σ) 1 → ℝ} (hF : Continuous (Function.uncurry F)) :
    Continuous (fun r : ℝ ↦ ∫ u : sphere (0 : EuclideanSpace ℝ σ) 1, F r u
      ∂(volume : Measure (EuclideanSpace ℝ σ)).toSphere) := by
  refine continuous_iff_continuousAt.mpr fun r ↦ ?_
  obtain ⟨M, hM⟩ := ((isCompact_closedBall r 1).prod isCompact_univ).exists_bound_of_continuousOn
    hF.continuousOn
  exact continuousAt_of_dominated (bound := fun _ ↦ M)
    (Eventually.of_forall fun s ↦
      (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds r zero_lt_one) fun s hs ↦
      ae_of_all _ fun u ↦ hM (s, u) ⟨Metric.ball_subset_closedBall hs, mem_univ u⟩)
    (integrable_const _)
    (ae_of_all _ fun u ↦ (hF.comp (continuous_id.prodMk continuous_const)).continuousAt)

/-- Radial derivative of the spherical projection `s ↦ ∫_S v(s • u) * ψ u dμ_S` for a `C¹`
function `v` and continuous test function `ψ` on the unit sphere. -/
theorem hasDerivAt_sphere_integral {v : EuclideanSpace ℝ σ → ℝ}
    (hv : ContDiff ℝ 1 v) (ψ : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) (r : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ ∫ u : sphere (0 : EuclideanSpace ℝ σ) 1,
        v (s • u.val) * ψ u ∂(volume : Measure (EuclideanSpace ℝ σ)).toSphere)
      (∫ u : sphere (0 : EuclideanSpace ℝ σ) 1,
        ⟪gradient v (r • u.val), u.val⟫ * ψ u ∂(volume : Measure
            (EuclideanSpace ℝ σ)).toSphere) r := by
  have hgrad_cont : Continuous (gradient v) := continuous_gradient_of_contDiff hv
  have hv_cont : Continuous v := hv.continuous
  obtain ⟨M, hM⟩ := ((isCompact_closedBall r 1).prod isCompact_univ).exists_bound_of_continuousOn
    (by fun_prop : Continuous fun p : ℝ × sphere (0 : EuclideanSpace ℝ σ) 1 ↦
      ⟪gradient v (p.1 • p.2.val), p.2.val⟫ * ψ p.2).continuousOn
  have hdiff (u : sphere (0 : EuclideanSpace ℝ σ) 1) (s : ℝ) :
      HasDerivAt (fun t : ℝ ↦ v (t • u.val) * ψ u) (⟪gradient v (s • u.val), u.val⟫ * ψ u) s := by
    have hcomp := ((hv.differentiable one_ne_zero (s • u.val)).hasFDerivAt).comp_hasDerivAt s
      (by simpa using (hasDerivAt_id s).smul_const u.val)
    rw [← inner_gradient_left] at hcomp; exact hcomp.mul_const (ψ u)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s (u : sphere (0 : EuclideanSpace ℝ σ) 1) ↦ v (s • u.val) * ψ u)
    (F' := fun s (u : sphere (0 : EuclideanSpace ℝ σ) 1) ↦ ⟪gradient v (s • u.val), u.val⟫ * ψ u)
    (s := Metric.ball r 1) (Metric.ball_mem_nhds r zero_lt_one)
    (Eventually.of_forall fun s ↦ (by fun_prop : Continuous fun u : sphere _ 1 ↦
      v (s • u.val) * ψ u).aestronglyMeasurable)
    (integrable_toSphere (by fun_prop))
    (by fun_prop : Continuous fun u : sphere _ 1 ↦
      ⟪gradient v (r • u.val), u.val⟫ * ψ u).aestronglyMeasurable
    (bound := fun _ ↦ M)
    (ae_of_all _ fun u s hs ↦ hM (s, u) ⟨Metric.ball_subset_closedBall hs, mem_univ u⟩)
    (integrable_const _) (ae_of_all _ fun u s _ ↦ hdiff u s)).2

private lemma eq_zero_of_integral_quarticBump_sq_eq_zero {γ : ℝ} {h : ℝ → ℝ} (hh : Continuous h)
    (htest : ∀ a b : ℝ, 0 < a → a < b →
      ∫ r in a..b, r ^ γ * quarticBump (a ^ 2) (b ^ 2) (r ^ 2) * h r = 0)
    {r₀ : ℝ} (hr₀ : 0 < r₀) : h r₀ = 0 := by
  have hnot_pos (g : ℝ → ℝ) (hg : Continuous g)
      (hgtest : ∀ a b : ℝ, 0 < a → a < b →
        ∫ r in a..b, r ^ γ * quarticBump (a ^ 2) (b ^ 2) (r ^ 2) * g r = 0)
      (hpos : 0 < g r₀) : False := by
    obtain ⟨δ, hδ, hδ_lt⟩ :=
      Metric.continuousAt_iff.mp (hg.continuousAt (x := r₀)) (g r₀ / 2) (half_pos hpos)
    set ε := min (r₀ / 2) (δ / 2)
    have hε : 0 < ε := lt_min (half_pos hr₀) (half_pos hδ)
    have ha : 0 < r₀ - ε := by linarith [min_le_left (r₀ / 2) (δ / 2)]
    have hab : r₀ - ε < r₀ + ε := by linarith
    have hpos_int : 0 < ∫ r in (r₀ - ε)..(r₀ + ε),
        r ^ γ * quarticBump ((r₀ - ε) ^ 2) ((r₀ + ε) ^ 2) (r ^ 2) * g r := by
      refine intervalIntegral.integral_pos hab ?_ ?_ ⟨r₀, ⟨by linarith, by linarith⟩, ?_⟩
      · have hηc : Continuous (fun r : ℝ ↦ quarticBump ((r₀ - ε) ^ 2) ((r₀ + ε) ^ 2) (r ^ 2)) := by
          unfold quarticBump; fun_prop
        exact ((continuousOn_id.rpow_const fun r (hr : r ∈ Icc _ _) ↦
          Or.inl (ha.trans_le hr.1).ne').mul hηc.continuousOn).mul hg.continuousOn
      · intro r hr
        have hgr : 0 < g r := by
          have hdist : dist r r₀ < δ := by
            rw [Real.dist_eq, abs_lt]
            have hle : ε ≤ δ / 2 := min_le_right (r₀ / 2) (δ / 2)
            constructor <;> linarith [hr.1, hr.2]
          have hclose := hδ_lt hdist
          rw [Real.dist_eq, abs_lt] at hclose
          linarith
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (ha.trans hr.1).le _)
          (by dsimp [quarticBump]; positivity)) hgr.le
      · have h1 : 0 < max 0 (r₀ ^ 2 - (r₀ - ε) ^ 2) := lt_max_of_lt_right (by nlinarith)
        have h2 : 0 < max 0 ((r₀ + ε) ^ 2 - r₀ ^ 2) := lt_max_of_lt_right (by nlinarith)
        have h3 : 0 < quarticBump ((r₀ - ε) ^ 2) ((r₀ + ε) ^ 2) (r₀ ^ 2) := by
          dsimp [quarticBump]; positivity
        exact mul_pos (mul_pos (Real.rpow_pos_of_pos hr₀ _) h3) hpos
    linarith [hgtest (r₀ - ε) (r₀ + ε) ha hab]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine hnot_pos (fun r ↦ -h r) hh.neg (fun a b ha hab ↦ ?_) (neg_pos.mpr hneg)
    have : (fun r ↦ r ^ γ * quarticBump (a ^ 2) (b ^ 2) (r ^ 2) * -h r) =
        fun r ↦ -(r ^ γ * quarticBump (a ^ 2) (b ^ 2) (r ^ 2) * h r) := funext fun r ↦ by ring
    rw [this, intervalIntegral.integral_neg, htest a b ha hab, neg_zero]
  · exact hnot_pos h hh htest hpos

private lemma integral_inner_gradient_quarticBump_harmonic
    {v : EuclideanSpace ℝ σ → ℝ} (hv : ContDiff ℝ 1 v)
    {P : MvPolynomial σ ℝ} (hΔP : laplacian P = 0) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    let F : EuclideanSpace ℝ σ → ℝ := fun x ↦ quarticBump (a ^ 2) (b ^ 2) (‖x‖ ^ 2) * v x
    Integrable (fun x : EuclideanSpace ℝ σ ↦
        ⟪gradient F x, gradient (fun y : EuclideanSpace ℝ σ ↦ eval y P) x⟫) volume ∧
      (∀ x : EuclideanSpace ℝ σ,
        gradient F x = (2 * quarticBumpDeriv (a ^ 2) (b ^ 2) (‖x‖ ^ 2) * v x) • x +
          quarticBump (a ^ 2) (b ^ 2) (‖x‖ ^ 2) • gradient v x) ∧
      ∫ x : EuclideanSpace ℝ σ,
        ⟪gradient F x, gradient (fun y : EuclideanSpace ℝ σ ↦ eval y P) x⟫ = 0 := by
  classical
  intro F
  set η := quarticBump (a ^ 2) (b ^ 2); set η' := quarticBumpDeriv (a ^ 2) (b ^ 2)
  have hv_cont : Continuous v := hv.continuous
  have hgrad_cont : Continuous (gradient v) := continuous_gradient_of_contDiff hv
  have hη_cont : Continuous η := by unfold η quarticBump; fun_prop
  have hη'_cont : Continuous η' := by unfold η' quarticBumpDeriv; fun_prop
  have hF_fderiv (x : EuclideanSpace ℝ σ) : HasFDerivAt F
      (v x • ((2 * η' (‖x‖ ^ 2)) • innerSL ℝ x) + η (‖x‖ ^ 2) • fderiv ℝ v x) x := by
    have hη_fd : HasFDerivAt (fun y : EuclideanSpace ℝ σ ↦ η (‖y‖ ^ 2))
        ((2 * η' (‖x‖ ^ 2)) • innerSL ℝ x) x := by
      have hc := (hasDerivAt_quarticBump (a ^ 2) (b ^ 2) (‖x‖ ^ 2)).comp_hasFDerivAt x
        (hasStrictFDerivAt_norm_sq x).hasFDerivAt
      refine hc.congr_fderiv ?_; ext w; simp [η', smul_eq_mul]; ring
    exact (hη_fd.fun_mul (hv.differentiable one_ne_zero x).hasFDerivAt).congr_fderiv
      (by ext w; simp; ring)
  have hF_grad (x : EuclideanSpace ℝ σ) :
      gradient F x = (2 * η' (‖x‖ ^ 2) * v x) • x + η (‖x‖ ^ 2) • gradient v x := by
    apply ext_inner_right ℝ; intro w; rw [inner_gradient_left, (hF_fderiv x).fderiv]
    simp only [add_apply, smul_apply, innerSL_apply_apply, inner_add_left, real_inner_smul_left,
      inner_gradient_left, smul_eq_mul]; ring
  have hF_cont : Continuous F := (hη_cont.comp (continuous_norm.pow 2)).mul hv_cont
  have hF_grad_cont : Continuous (gradient F) := by
    rw [show gradient F = fun x ↦ (2 * η' (‖x‖ ^ 2) * v x) • x + η (‖x‖ ^ 2) • gradient v x from
      funext hF_grad]; fun_prop
  have hvan (x : EuclideanSpace ℝ σ) (hxb : b < ‖x‖) : F x = 0 ∧ gradient F x = 0 := by
    have ⟨h1, h2⟩ := quarticBump_eq_zero_of_notMem (a := a ^ 2) (b := b ^ 2)
      fun h ↦ not_lt.mpr (by have := ha.trans hab; nlinarith : b ^ 2 ≤ ‖x‖ ^ 2) h.2
    exact ⟨by simp [F, h1], by simp [hF_grad, η, η', h1, h2]⟩
  have hsupp_ball {g : EuclideanSpace ℝ σ → ℝ} (hg : ∀ x, b < ‖x‖ → g x = 0) :
      HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 b) fun x hx ↦ by
      rw [mem_closedBall_zero_iff]; by_contra hxb; exact hx (hg x (lt_of_not_ge hxb))
  have hPgc := continuous_gradient_of_contDiff (contDiff_eval_euclidean (k := 1) P)
  refine ⟨Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (hsupp_ball fun x hxb ↦ by simp [(hvan x hxb).2]), hF_grad, ?_⟩
  have hF'_int (i : σ) (R : MvPolynomial σ ℝ) :
      Integrable (fun x : EuclideanSpace ℝ σ ↦
        fderiv ℝ F x (EuclideanSpace.single i 1) * eval x R) volume := by
    have hfn : (fun x : EuclideanSpace ℝ σ ↦ fderiv ℝ F x (EuclideanSpace.single i 1) * eval x R) =
        fun x ↦ ⟪gradient F x, EuclideanSpace.single i 1⟫ * eval x R :=
      funext fun x ↦ by rw [inner_gradient_left]
    have hRc := (contDiff_eval_euclidean (k := 1) R).continuous
    rw [hfn]; exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (hsupp_ball fun x hxb ↦ by simp [(hvan x hxb).2])
  have hF_eval_int (R : MvPolynomial σ ℝ) :
      Integrable (fun x : EuclideanSpace ℝ σ ↦ F x * eval x R) volume := by
    have hRc := (contDiff_eval_euclidean (k := 1) R).continuous
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (hsupp_ball fun x hxb ↦ by simp [(hvan x hxb).1])
  have hcoord (i : σ) :
      ∫ x : EuclideanSpace ℝ σ, fderiv ℝ F x (EuclideanSpace.single i 1) * eval x (pderiv i P) =
        -∫ x : EuclideanSpace ℝ σ, F x * eval x (pderiv i (pderiv i P)) := by
    have hg_fd (x : EuclideanSpace ℝ σ) :
        fderiv ℝ (fun y : EuclideanSpace ℝ σ ↦ eval y (pderiv i P)) x (EuclideanSpace.single i 1) =
          eval x (pderiv i (pderiv i P)) := fderiv_eval_euclidean_single (pderiv i P) x i
    have hres := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := F) (g := fun y : EuclideanSpace ℝ σ ↦ eval y (pderiv i P))
      (v := EuclideanSpace.single i 1) (hF'_int i _)
      (by simpa [hg_fd] using hF_eval_int (pderiv i (pderiv i P))) (hF_eval_int (pderiv i P))
      (fun x _ ↦ (hF_fderiv x).differentiableAt)
      (fun x _ ↦ (contDiff_eval_euclidean (k := 1) _).differentiable one_ne_zero x)
    simp only [hg_fd] at hres; linarith
  have hsum_eq : (fun x : EuclideanSpace ℝ σ ↦
      ⟪gradient F x, gradient (fun y : EuclideanSpace ℝ σ ↦ eval y P) x⟫) =
      fun x ↦ ∑ i : σ, fderiv ℝ F x (EuclideanSpace.single i 1) * eval x (pderiv i P) := by
    funext x; rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, gradient_eval_apply,
      ← inner_gradient_left (f := F) (x := x) (y := EuclideanSpace.single i 1),
      EuclideanSpace.inner_single_right]; simp [mul_comm]
  rw [hsum_eq, integral_finsetSum _ fun i _ ↦ hF'_int i _]; simp_rw [hcoord, Finset.sum_neg_distrib]
  rw [← integral_finsetSum (f := fun i (x : EuclideanSpace ℝ σ) ↦
    F x * eval x (pderiv i (pderiv i P))) _ fun i _ ↦ hF_eval_int _]
  have hlap : (fun x : EuclideanSpace ℝ σ ↦ ∑ i : σ, F x * eval x (pderiv i (pderiv i P))) =
      fun _ ↦ (0 : ℝ) := funext fun x ↦ by
    rw [← Finset.mul_sum, ← map_sum, ← laplacian_apply, hΔP, map_zero, mul_zero]
  rw [hlap, integral_zero, neg_zero]

/-- **Sphere Green's identity for spherical harmonics**: for any `C¹` function
`v : EuclideanSpace ℝ σ → ℝ`, any harmonic homogeneous polynomial `P ∈ harmonicSubmodule σ ℝ d`,
and any radius `r₀ > 0`, the `L²(volume.toSphere)` pairing of the tangential gradient of `v(r₀ ·)`
with `sphereGrad d P` equals `d (d + |σ| - 2) ∫_S v(r₀ u) P(u) dμ_S`. -/
theorem integral_inner_sphereGrad_toSphere_tangent [Nonempty σ]
    {v : EuclideanSpace ℝ σ → ℝ} (hv : ContDiff ℝ 1 v)
    {P : MvPolynomial σ ℝ} {d : ℕ} (hP : P ∈ harmonicSubmodule σ ℝ d) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∫ u : sphere (0 : EuclideanSpace ℝ σ) 1,
        ⟪r₀ • (gradient v (r₀ • u.val) - ⟪gradient v (r₀ • u.val), u.val⟫ • u.val),
          sphereGrad d P u⟫ ∂(volume : Measure (EuclideanSpace ℝ σ)).toSphere =
      (d : ℝ) * ((d : ℝ) + (Fintype.card σ : ℝ) - 2) *
        ∫ u : sphere (0 : EuclideanSpace ℝ σ) 1,
          v (r₀ • u.val) * sphereEval P u ∂(volume : Measure (EuclideanSpace ℝ σ)).toSphere := by
  classical
  obtain ⟨hPd, hΔP⟩ := mem_harmonicSubmodule_iff.mp hP
  rcases eq_or_ne d 0 with rfl | hd0
  · have hg (u : sphere (0 : EuclideanSpace ℝ σ) 1) : sphereGrad 0 P u = 0 := by
      have h0 : gradient (fun y : EuclideanSpace ℝ σ ↦ eval y P) u.val = 0 := by
        ext i; rw [gradient_eval_apply, PiLp.zero_apply, eq_C_of_isHomogeneous_zero hPd, pderiv_C,
          map_zero]
      rw [sphereGrad_def, h0, Nat.cast_zero, zero_mul, zero_smul, sub_zero]
    simp [hg]
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
  set μ := (volume : Measure (EuclideanSpace ℝ σ)).toSphere
  have hv_cont : Continuous v := hv.continuous
  have hgrad_cont : Continuous (gradient v) := continuous_gradient_of_contDiff hv
  have hsg_cont : Continuous (sphereGrad d P) := continuous_sphereGrad d P
  set f : ℝ → ℝ :=
      fun r ↦ ∫ u : sphere (0 : EuclideanSpace ℝ σ) 1, v (r • u.val) * sphereEval P u ∂μ
  set f' : ℝ → ℝ := fun r ↦
    ∫ u : sphere (0 : EuclideanSpace ℝ σ) 1, ⟪gradient v (r • u.val), u.val⟫ * sphereEval P u ∂μ
  set T : ℝ → ℝ := fun r ↦ ∫ u : sphere (0 : EuclideanSpace ℝ σ) 1,
    ⟪r • (gradient v (r • u.val) - ⟪gradient v (r • u.val), u.val⟫ • u.val), sphereGrad d P u⟫ ∂μ
  set h : ℝ → ℝ := fun r ↦ T r - (d : ℝ) * ((d : ℝ) + (Fintype.card σ : ℝ) - 2) * f r
  have hf_deriv (r : ℝ) : HasDerivAt f (f' r) r := hasDerivAt_sphere_integral hv (sphereEval P) r
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun r ↦ (hf_deriv r).continuousAt
  have hf'_cont : Continuous f' := continuous_integral_toSphere_of_continuous (by fun_prop)
  have hT_cont : Continuous T := continuous_integral_toSphere_of_continuous (by fun_prop)
  suffices hh0 : h r₀ = 0 from sub_eq_zero.mp hh0
  refine eq_zero_of_integral_quarticBump_sq_eq_zero (γ := (Fintype.card σ : ℝ) + (d : ℝ) - 3)
    (by unfold h; fun_prop) (fun a b ha hab ↦ ?_) hr₀
  set ψ : ℝ → ℝ := fun r ↦ quarticBump (a ^ 2) (b ^ 2) (r ^ 2)
  set ψ' : ℝ → ℝ := fun r ↦ 2 * r * quarticBumpDeriv (a ^ 2) (b ^ 2) (r ^ 2)
  have hψ_deriv (r : ℝ) : HasDerivAt ψ (ψ' r) r := by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
    refine (HasDerivAt.comp r (hasDerivAt_quarticBump (a ^ 2) (b ^ 2) (r ^ 2)) hsq).congr_deriv ?_
    dsimp only [ψ']; ring
  have hψ_cont : Continuous ψ := by unfold ψ quarticBump; fun_prop
  have hψ'_cont : Continuous ψ' := by unfold ψ' quarticBumpDeriv; fun_prop
  obtain ⟨hint_grad, hF_grad, hibp_zero⟩ :=
    integral_inner_gradient_quarticBump_harmonic hv hΔP ha hab
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint_grad] at hibp_zero
  have hpolar (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      r ^ (Module.finrank ℝ (EuclideanSpace ℝ σ) - 1) •
        (∫ u : sphere (0 : EuclideanSpace ℝ σ) 1,
          ⟪gradient (fun x ↦ quarticBump (a ^ 2) (b ^ 2) (‖x‖ ^ 2) * v x) (r • u.val),
            gradient (fun y : EuclideanSpace ℝ σ ↦ eval y P) (r • u.val)⟫ ∂μ) =
        (d : ℝ) * r ^ ((Fintype.card σ : ℝ) + (d : ℝ) - 2) * (ψ' r * f r + ψ r * f' r) +
          r ^ ((Fintype.card σ : ℝ) + (d : ℝ) - 3) * ψ r * T r := by
    have hr0 : 0 < r := hr
    have hpt (u : sphere (0 : EuclideanSpace ℝ σ) 1) :
        ⟪gradient (fun x ↦ quarticBump (a ^ 2) (b ^ 2) (‖x‖ ^ 2) * v x) (r • u.val),
          gradient (fun y : EuclideanSpace ℝ σ ↦ eval y P) (r • u.val)⟫ =
          (d : ℝ) * r ^ (d - 1) * (ψ' r * (v (r • u.val) * sphereEval P u) +
            ψ r * (⟪gradient v (r • u.val), u.val⟫ * sphereEval P u)) +
          r ^ (d - 1) * r⁻¹ * ψ r *
            ⟪r • (gradient v (r • u.val) - ⟪gradient v (r • u.val), u.val⟫ • u.val),
              sphereGrad d P u⟫ := by
      have hP_split : gradient (fun y : EuclideanSpace ℝ σ ↦ eval y P) u.val =
          ((d : ℝ) * sphereEval P u) • u.val + sphereGrad d P u := by rw [sphereGrad_def]; abel
      have htan_orth : ⟪u.val, sphereGrad d P u⟫ = 0 := by
        rw [real_inner_comm, inner_sphereGrad_self hPd u]
      simp only [hF_grad, norm_smul_sphere hr0.le u, gradient_eval_smul hPd r u.val, hP_split,
        inner_add_left, inner_add_right, inner_sub_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow,
        mul_one, htan_orth, mul_zero, add_zero, sub_zero]
      dsimp only [ψ, ψ']; field_simp [hr0.ne']; ring
    simp_rw [hpt]
    rw [integral_add (integrable_toSphere (by fun_prop)) (integrable_toSphere (by fun_prop)),
      integral_const_mul,
      integral_add (integrable_toSphere (by fun_prop)) (integrable_toSphere (by fun_prop)),
      integral_const_mul, integral_const_mul, integral_const_mul, smul_eq_mul,
      finrank_euclideanSpace]
    have hpow1 : r ^ (Fintype.card σ - 1) * r ^ (d - 1) =
        r ^ ((Fintype.card σ : ℝ) + (d : ℝ) - 2) := by
      rw [← pow_add, ← Real.rpow_natCast]; congr 1
      rw [Nat.cast_add, Nat.cast_sub Fintype.card_pos, Nat.cast_sub hd1, Nat.cast_one]; ring
    have hpow2 : r ^ (Fintype.card σ - 1) * (r ^ (d - 1) * r⁻¹) =
        r ^ ((Fintype.card σ : ℝ) + (d : ℝ) - 3) := by
      rw [← mul_assoc, hpow1, ← Real.rpow_neg_one r, ← Real.rpow_add hr0]; congr 1; ring
    calc r ^ (Fintype.card σ - 1) *
          ((d : ℝ) * r ^ (d - 1) * (ψ' r * f r + ψ r * f' r) + r ^ (d - 1) * r⁻¹ * ψ r * T r)
        = (d : ℝ) * (r ^ (Fintype.card σ - 1) * r ^ (d - 1)) * (ψ' r * f r + ψ r * f' r) +
            (r ^ (Fintype.card σ - 1) * (r ^ (d - 1) * r⁻¹)) * ψ r * T r := by ring
      _ = _ := by rw [hpow1, hpow2]
  rw [setIntegral_congr_fun measurableSet_Ioi hpolar] at hibp_zero
  have hIoi_eq :
      ∫ r in Ioi (0 : ℝ), ((d : ℝ) * r ^ ((Fintype.card σ : ℝ) + (d : ℝ) - 2) *
          (ψ' r * f r + ψ r * f' r) + r ^ ((Fintype.card σ : ℝ) + (d : ℝ) - 3) * ψ r * T r) =
        ∫ r in a..b, ((d : ℝ) * r ^ ((Fintype.card σ : ℝ) + (d : ℝ) - 2) *
          (ψ' r * f r + ψ r * f' r) + r ^ ((Fintype.card σ : ℝ) + (d : ℝ) - 3) * ψ r * T r) := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    by_cases hmem : r ∈ Ioo a b
    · rw [indicator_of_mem hmem, indicator_of_mem (ha.trans hmem.1)]
    · rw [indicator_of_notMem hmem]
      by_cases hr : r ∈ Ioi (0 : ℝ)
      · have ⟨h1, h2⟩ := quarticBump_eq_zero_of_notMem (a := a ^ 2) (b := b ^ 2) (t := r ^ 2)
          fun ⟨h1, h2⟩ ↦ hmem ⟨by nlinarith [mem_Ioi.mp hr], by nlinarith [mem_Ioi.mp hr]⟩
        rw [indicator_of_mem hr]; simp [ψ, ψ', h1, h2]
      · rw [indicator_of_notMem hr]
  rw [hIoi_eq] at hibp_zero
  set G : ℝ → ℝ := fun r ↦ (d : ℝ) * r ^ ((Fintype.card σ : ℝ) + (d : ℝ) - 2) * ψ r * f r
  have hrpow (γ : ℝ) : ContinuousOn (fun r : ℝ ↦ r ^ γ) (Icc a b) :=
    continuousOn_id.rpow_const fun r hr ↦ Or.inl (ha.trans_le hr.1).ne'
  have hG_cont : ContinuousOn (fun r : ℝ ↦
      (d : ℝ) * r ^ ((Fintype.card σ : ℝ) + (d : ℝ) - 2) * (ψ' r * f r + ψ r * f' r) +
        (d : ℝ) * ((Fintype.card σ : ℝ) + (d : ℝ) - 2) *
          r ^ ((Fintype.card σ : ℝ) + (d : ℝ) - 3) * ψ r * f r) (Icc a b) :=
    ((continuousOn_const.mul (hrpow _)).mul ((hψ'_cont.continuousOn.mul hf_cont.continuousOn).add
      (hψ_cont.continuousOn.mul hf'_cont.continuousOn))).add
      (((continuousOn_const.mul (hrpow _)).mul hψ_cont.continuousOn).mul hf_cont.continuousOn)
  have hmain_cont : ContinuousOn (fun r : ℝ ↦
      (d : ℝ) * r ^ ((Fintype.card σ : ℝ) + (d : ℝ) - 2) * (ψ' r * f r + ψ r * f' r) +
        r ^ ((Fintype.card σ : ℝ) + (d : ℝ) - 3) * ψ r * T r) (Icc a b) :=
    ((continuousOn_const.mul (hrpow _)).mul ((hψ'_cont.continuousOn.mul hf_cont.continuousOn).add
      (hψ_cont.continuousOn.mul hf'_cont.continuousOn))).add
      (((hrpow _).mul hψ_cont.continuousOn).mul hT_cont.continuousOn)
  have hftc : (∫ r in a..b, ((d : ℝ) * r ^ ((Fintype.card σ : ℝ) + (d : ℝ) - 2) *
      (ψ' r * f r + ψ r * f' r) + (d : ℝ) * ((Fintype.card σ : ℝ) + (d : ℝ) - 2) *
        r ^ ((Fintype.card σ : ℝ) + (d : ℝ) - 3) * ψ r * f r)) = 0 := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := G) (fun r hr ↦ by
      rw [uIcc_of_le hab.le] at hr
      refine ((((Real.hasDerivAt_rpow_const (p := (Fintype.card σ : ℝ) + (d : ℝ) - 2)
        (Or.inl (ha.trans_le hr.1).ne')).const_mul (d : ℝ)).fun_mul (hψ_deriv r)).fun_mul
        (hf_deriv r)).congr_deriv ?_
      rw [show (Fintype.card σ : ℝ) + (d : ℝ) - 2 - 1 = (Fintype.card σ : ℝ) + (d : ℝ) - 3 by ring]
      ring) (hG_cont.intervalIntegrable_of_Icc hab.le)
    have hGa : G a = 0 := by
      simp [G, ψ,
        (quarticBump_eq_zero_of_notMem (a := a ^ 2) (b := b ^ 2) (t := a ^ 2) (by simp)).1]
    have hGb : G b = 0 := by
      simp [G, ψ,
        (quarticBump_eq_zero_of_notMem (a := a ^ 2) (b := b ^ 2) (t := b ^ 2) (by simp)).1]
    rw [h1, hGa, hGb, sub_zero]
  have hdiff : (∫ r in a..b, r ^ ((Fintype.card σ : ℝ) + (d : ℝ) - 3) * ψ r * h r) =
      (∫ r in a..b, ((d : ℝ) * r ^ ((Fintype.card σ : ℝ) + (d : ℝ) - 2) *
          (ψ' r * f r + ψ r * f' r) + r ^ ((Fintype.card σ : ℝ) + (d : ℝ) - 3) * ψ r * T r)) -
      (∫ r in a..b, ((d : ℝ) * r ^ ((Fintype.card σ : ℝ) + (d : ℝ) - 2) *
          (ψ' r * f r + ψ r * f' r) + (d : ℝ) * ((Fintype.card σ : ℝ) + (d : ℝ) - 2) *
            r ^ ((Fintype.card σ : ℝ) + (d : ℝ) - 3) * ψ r * f r)) := by
    rw [← intervalIntegral.integral_sub (hmain_cont.intervalIntegrable_of_Icc hab.le)
      (hG_cont.intervalIntegrable_of_Icc hab.le)]
    exact intervalIntegral.integral_congr fun r _ ↦ by dsimp only [h]; ring
  rw [show (fun r ↦ r ^ ((Fintype.card σ : ℝ) + (d : ℝ) - 3) * quarticBump (a ^ 2) (b ^ 2) (r ^ 2) *
      h r) = fun r ↦ r ^ ((Fintype.card σ : ℝ) + (d : ℝ) - 3) * ψ r * h r from rfl,
    hdiff, hibp_zero, hftc, sub_zero]

private lemma integral_inner_sphereGrad_toSphere_general {P Q : MvPolynomial σ ℝ} {a b : ℕ}
    (hP : P ∈ harmonicSubmodule σ ℝ a) (hQ : Q ∈ harmonicSubmodule σ ℝ b) :
    ∫ u : sphere (0 : EuclideanSpace ℝ σ) 1,
        ⟪sphereGrad a P u, sphereGrad b Q u⟫ ∂(volume : Measure (EuclideanSpace ℝ σ)).toSphere =
      (a : ℝ) * ((a : ℝ) + (Fintype.card σ : ℝ) - 2) *
        ∫ u : sphere (0 : EuclideanSpace ℝ σ) 1,
          sphereEval P u * sphereEval Q u ∂(volume : Measure (EuclideanSpace ℝ σ)).toSphere := by
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · have : Subsingleton (EuclideanSpace ℝ σ) := inferInstance
    have : IsEmpty (sphere (0 : EuclideanSpace ℝ σ) 1) := ⟨fun u ↦ by
      simpa [Subsingleton.elim u.val 0] using norm_eq_of_mem_sphere u⟩
    simp [integral_of_isEmpty]
  · have hQb : Q.IsHomogeneous b := (mem_harmonicSubmodule_iff.mp hQ).1
    have htan := integral_inner_sphereGrad_toSphere_tangent (contDiff_eval_euclidean (k := 1) Q)
      hP zero_lt_one
    have hse (u : sphere (0 : EuclideanSpace ℝ σ) 1) : sphereEval Q u = eval u.val Q := by
      rw [sphereEval_apply]; rfl
    have hpt (u : sphere (0 : EuclideanSpace ℝ σ) 1) : ⟪sphereGrad a P u, sphereGrad b Q u⟫ =
        ⟪(1 : ℝ) • (gradient (fun y : EuclideanSpace ℝ σ ↦ eval y Q) ((1 : ℝ) • u.val) -
          ⟪gradient (fun y : EuclideanSpace ℝ σ ↦ eval y Q) ((1 : ℝ) • u.val), u.val⟫ • u.val),
          sphereGrad a P u⟫ := by
      rw [one_smul, one_smul, inner_gradient_eval_self hQb u.val, ← hse u,
        ← sphereGrad_def, real_inner_comm]
    simp_rw [hpt, htan, one_smul]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun u ↦ by dsimp only; rw [← hse u, mul_comm])

/-- **Spherical harmonic tangential gradient orthogonality**: for distinct degrees `a ≠ b`,
`sphereGrad a P` and `sphereGrad b Q` are orthogonal in `L²(volume.toSphere, E)`. -/
theorem integral_inner_sphereGrad_toSphere_eq_zero_of_ne {P Q : MvPolynomial σ ℝ} {a b : ℕ}
    (hP : P ∈ harmonicSubmodule σ ℝ a) (hQ : Q ∈ harmonicSubmodule σ ℝ b) (hab : a ≠ b) :
    ∫ u : sphere (0 : EuclideanSpace ℝ σ) 1,
        ⟪sphereGrad a P u, sphereGrad b Q u⟫ ∂(volume : Measure (EuclideanSpace ℝ σ)).toSphere =
      0 := by
  rw [integral_inner_sphereGrad_toSphere_general hP hQ,
    integral_sphereEval_mul_toSphere_eq_zero_of_ne hP hQ hab, mul_zero]

/-- **Spherical harmonic Dirichlet eigenvalue identity on `S^{n-1}`**: for `P, Q ∈ H_d`,
`∫_S ⟪∇_S P, ∇_S Q⟫ dμ_S = d (d + |σ| - 2) ∫_S P Q dμ_S`. -/
theorem integral_inner_sphereGrad_toSphere {P Q : MvPolynomial σ ℝ} {d : ℕ}
    (hP : P ∈ harmonicSubmodule σ ℝ d) (hQ : Q ∈ harmonicSubmodule σ ℝ d) :
    ∫ u : sphere (0 : EuclideanSpace ℝ σ) 1,
        ⟪sphereGrad d P u, sphereGrad d Q u⟫ ∂(volume : Measure (EuclideanSpace ℝ σ)).toSphere =
      (d : ℝ) * ((d : ℝ) + (Fintype.card σ : ℝ) - 2) *
        ∫ u : sphere (0 : EuclideanSpace ℝ σ) 1,
          sphereEval P u * sphereEval Q u ∂(volume : Measure (EuclideanSpace ℝ σ)).toSphere :=
  integral_inner_sphereGrad_toSphere_general hP hQ

end SphereGradient

end MvPolynomial
