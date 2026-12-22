/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BoundaryGeometry
public import PaperLib.Geometry.Riemannian.ClosedBallMetric
public import PaperLib.Geometry.Riemannian.WarpedIntervalSphere
public import TauCeti.Geometry.Manifold.Instances.ClosedBall.Basic
public import TauCeti.Geometry.Manifold.Instances.ClosedBall.Inclusion
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Instances.ClosedBall.Outward
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

/-!
# Smooth Warped-Product Riemannian Metrics on the Closed Ball

This module under standard Lean axioms models smooth radially warped Riemannian balls
`(M^{n+1}, g) = ([0, R] × S^n, dr² + ρ(r)² g_{S^n})` canonically on the compact manifold with
boundary `Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` (modeled on `𝓡∂ (n + 1)`),
via `TauCeti.WithMetric`.

## Main declarations

* `TauCeti.Manifold.IsSmoothWarpedBallProfile`: smoothness predicate `ρ(r) = r * φ(r²)` with
  `φ(0) = 1`, `φ > 0` on `[0, R²]`, flat and cubic profile witnesses, a non-smooth-origin
  counterexample (`ρ(r) = r²`), and concavity/boundary ODE comparison bounds.
* `TauCeti.Manifold.warpedClosedBallMetric`, `TauCeti.Manifold.WarpedClosedBall`: smooth metric
  across the pole `x = 0`, topological/nontriviality instances, `warpedClosedBallVal`,
  `warpedClosedBallOrigin`, `warpedClosedBallRadius`, `warpedClosedBallRadialUnit`, boundary and
  outward-normal characterizations, and the global `RiemannianIsometry`
  `warpedClosedBallFlatIsometry` with `FlatClosedBall n` when `R = 1` and `ρ(r) = r` on `[0, 1]`.
* `TauCeti.Manifold.warpedBallPolarMap`,
  `TauCeti.Manifold.isLocalRiemannianIsometry_warpedBallPolarMap`:
  polar local Riemannian isometry from `WarpedIntervalSphere` on `[a, R] × S^n` (`0 < a < R`).

## References

* Xiaohan Cai, *Uniqueness results for positive harmonic functions on manifolds with nonnegative
  Ricci curvature and strictly convex boundary*, arXiv:2511.09994 (2025) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal

namespace TauCeti.Manifold

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### Section 1: Smooth Warped-Ball Radial Profiles -/

/-- A smooth warped-ball radial profile `(R, ρ)` consists of a positive radius `R > 0` and a smooth
odd warping factor `ρ(r) = r * φ(r²)` where `φ : ℝ → ℝ` is smooth, `φ(0) = 1`, and `φ > 0` on
`[0, R²]`. This characterizes smooth metrics `dr² + ρ(r)² g_{S^n}` across the origin `r = 0`. -/
def IsSmoothWarpedBallProfile (R : ℝ) (ρ : ℝ → ℝ) : Prop :=
  0 < R ∧ ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ φ 0 = 1 ∧
    (∀ t ∈ Icc 0 (R ^ 2), 0 < φ t) ∧ ∀ r, ρ r = r * φ (r ^ 2)

/-- Unfolding characterization of `IsSmoothWarpedBallProfile R ρ`. -/
@[simp]
theorem isSmoothWarpedBallProfile_iff {R : ℝ} {ρ : ℝ → ℝ} :
    IsSmoothWarpedBallProfile R ρ ↔
      0 < R ∧ ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ φ 0 = 1 ∧
        (∀ t ∈ Icc 0 (R ^ 2), 0 < φ t) ∧ ∀ r, ρ r = r * φ (r ^ 2) :=
  Iff.rfl

namespace IsSmoothWarpedBallProfile

variable {R : ℝ} {ρ : ℝ → ℝ}

/-- Chosen smooth even-variable factor `φ` such that `ρ(r) = r * φ(r²)`. -/
def phi (hρ : IsSmoothWarpedBallProfile R ρ) : ℝ → ℝ := hρ.2.choose

/-- A smooth warped-ball profile has strictly positive outer radius `0 < R`. -/
theorem radius_pos (hρ : IsSmoothWarpedBallProfile R ρ) : 0 < R := hρ.1

/-- The even-variable radial factor `hρ.phi` is `C^∞` on `ℝ`. -/
theorem contDiff_phi (hρ : IsSmoothWarpedBallProfile R ρ) : ContDiff ℝ ∞ hρ.phi :=
  hρ.2.choose_spec.1

/-- Normalization `hρ.phi 0 = 1`, corresponding to `ρ'(0) = 1`. -/
@[simp]
theorem phi_zero (hρ : IsSmoothWarpedBallProfile R ρ) : hρ.phi 0 = 1 := hρ.2.choose_spec.2.1

/-- Positivity of `hρ.phi` on `[0, R²]`, corresponding to `ρ(r) > 0` for `r ∈ (0, R]`. -/
theorem phi_pos (hρ : IsSmoothWarpedBallProfile R ρ) {t : ℝ} (ht : t ∈ Icc 0 (R ^ 2)) :
    0 < hρ.phi t := hρ.2.choose_spec.2.2.1 t ht

/-- Odd factorization `ρ(r) = r * hρ.phi (r²)` for all `r : ℝ`. -/
theorem eq_mul_phi (hρ : IsSmoothWarpedBallProfile R ρ) (r : ℝ) : ρ r = r * hρ.phi (r ^ 2) :=
  hρ.2.choose_spec.2.2.2 r

/-- Any smooth warped-ball profile `ρ` is `C^∞` on `ℝ`. -/
theorem contDiff (hρ : IsSmoothWarpedBallProfile R ρ) : ContDiff ℝ ∞ ρ := by
  rw [show ρ = fun r ↦ r * hρ.phi (r ^ 2) from funext hρ.eq_mul_phi]
  exact contDiff_id.mul (hρ.contDiff_phi.comp (contDiff_id.pow 2))

/-- `ρ` is `C^∞` on `[0, R]`. -/
theorem contDiffOn (hρ : IsSmoothWarpedBallProfile R ρ) : ContDiffOn ℝ ∞ ρ (Icc 0 R) :=
  hρ.contDiff.contDiffOn

/-- Vanishing at the pole: `ρ 0 = 0`. -/
theorem rho_zero (hρ : IsSmoothWarpedBallProfile R ρ) : ρ 0 = 0 := by
  rw [hρ.eq_mul_phi 0, zero_mul]

/-- Even-variable expression `ρ'(r) = φ(r²) + 2 r² φ'(r²)` for the first derivative of `ρ`. -/
theorem deriv_eq (hρ : IsSmoothWarpedBallProfile R ρ) (r : ℝ) :
    deriv ρ r = hρ.phi (r ^ 2) + 2 * r ^ 2 * deriv hρ.phi (r ^ 2) := by
  have hd_phi : HasDerivAt hρ.phi (deriv hρ.phi (r ^ 2)) (r ^ 2) :=
    ((hρ.contDiff_phi.differentiable (by simp)) (r ^ 2)).hasDerivAt
  have hd_comp : HasDerivAt (fun x : ℝ ↦ hρ.phi (x ^ 2)) (deriv hρ.phi (r ^ 2) * (2 * r)) r :=
    hd_phi.comp (h := fun x : ℝ ↦ x ^ 2) r (by simpa using hasDerivAt_pow 2 r)
  have hd : HasDerivAt (fun x : ℝ ↦ x * hρ.phi (x ^ 2))
      (1 * hρ.phi (r ^ 2) + r * (deriv hρ.phi (r ^ 2) * (2 * r))) r :=
    (hasDerivAt_id r).mul hd_comp
  rw [show deriv ρ r = deriv (fun x ↦ x * hρ.phi (x ^ 2)) r from
    congrArg (deriv · r) (funext hρ.eq_mul_phi), hd.deriv]
  ring

/-- Unit slope at the pole: `deriv ρ 0 = 1`. -/
theorem deriv_rho_zero (hρ : IsSmoothWarpedBallProfile R ρ) : deriv ρ 0 = 1 := by
  rw [hρ.deriv_eq 0]; simp

/-- Odd symmetry `ρ(-r) = -ρ(r)`. -/
theorem neg_eq (hρ : IsSmoothWarpedBallProfile R ρ) (r : ℝ) : ρ (-r) = -ρ r := by
  rw [hρ.eq_mul_phi (-r), hρ.eq_mul_phi r, neg_sq]; ring

/-- Vanishing of all even-order derivatives `ρ^{(2k)}(0) = 0` at the origin. -/
theorem iteratedDeriv_two_mul_zero (hρ : IsSmoothWarpedBallProfile R ρ) (k : ℕ) :
    iteratedDeriv (2 * k) ρ 0 = 0 := by
  have h1 : (fun x : ℝ ↦ ρ (-x)) = fun x ↦ -ρ x := funext hρ.neg_eq
  have hL : iteratedDeriv (2 * k) (fun x : ℝ ↦ ρ (-x)) 0 = iteratedDeriv (2 * k) ρ 0 := by
    rw [iteratedDeriv_comp_neg (2 * k) ρ 0]; simp [pow_mul]
  rw [h1, iteratedDeriv_fun_neg] at hL
  linarith

/-- Strict positivity `0 < ρ(r)` for `r ∈ (0, R]`. -/
theorem rho_pos_of_pos (hρ : IsSmoothWarpedBallProfile R ρ) {r : ℝ} (hr : r ∈ Ioc 0 R) :
    0 < ρ r := by
  rw [hρ.eq_mul_phi]
  exact mul_pos hr.1 (hρ.phi_pos ⟨sq_nonneg r, by nlinarith [hr.1, hr.2]⟩)

/-- Nonnegativity `0 ≤ ρ(r)` for `r ∈ [0, R]`. -/
theorem rho_nonneg_of_nonneg (hρ : IsSmoothWarpedBallProfile R ρ) {r : ℝ} (hr : r ∈ Icc 0 R) :
    0 ≤ ρ r := by
  rcases hr.1.eq_or_lt with rfl | hr0
  · simp [hρ.rho_zero]
  · exact (hρ.rho_pos_of_pos ⟨hr0, hr.2⟩).le

end IsSmoothWarpedBallProfile

/-- The flat ball profile `ρ(r) = r` is a smooth warped-ball profile for every radius `R > 0`. -/
theorem isSmoothWarpedBallProfile_id {R : ℝ} (hR : 0 < R) : IsSmoothWarpedBallProfile R id :=
  ⟨hR, fun _ ↦ 1, contDiff_const, rfl, fun _ _ ↦ one_pos, fun r ↦ (mul_one r).symm⟩

/-- The cubic warped-ball profile `ρ(r) = r - c * r ^ 3` is a smooth warped-ball profile whenever
`R > 0`, `c ≥ 0`, and `c * R ^ 2 < 1`. -/
theorem isSmoothWarpedBallProfile_cubic {R c : ℝ} (hR : 0 < R) (hc : 0 ≤ c) (hcR : c * R ^ 2 < 1) :
    IsSmoothWarpedBallProfile R (fun r ↦ r - c * r ^ 3) := by
  refine ⟨hR, fun t ↦ 1 - c * t, contDiff_const.sub (contDiff_const.mul contDiff_id),
    by simp, fun t ht ↦ ?_, fun r ↦ by ring⟩
  linarith [mul_le_mul_of_nonneg_left ht.2 hc]

/-- Negative witness: `ρ(r) = r²` fails `IsSmoothWarpedBallProfile R (fun r ↦ r ^ 2)` for every
`R`, because `deriv (r ↦ r ^ 2) 0 = 0 ≠ 1` produces a conical singularity at the origin. -/
theorem not_isSmoothWarpedBallProfile_sq (R : ℝ) :
    ¬ IsSmoothWarpedBallProfile R (fun r ↦ r ^ 2) := by
  intro h
  have hd1 := h.deriv_rho_zero
  have hd0 : deriv (fun r : ℝ ↦ r ^ 2) 0 = 0 := by
    simp
  linarith

/-- Smooth auxiliary function `ψ(s) = ∫ t in 0..1, -2 φ(t s) φ'(t s)` satisfying
`φ(s)² + s * ψ(s) = 1` for every `s : ℝ`. -/
def warpedProfileAuxPsi (φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, -(2 * φ (t * s) * deriv φ (t * s))

/-- Smoothness of `warpedProfileAuxPsi φ` when `φ` is `C^∞`. -/
theorem contDiff_warpedProfileAuxPsi {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (warpedProfileAuxPsi φ) :=
  ((contDiff_const.mul (hφ.comp (contDiff_snd.mul contDiff_fst))).mul
    ((contDiff_infty_iff_deriv.mp hφ).2.comp
      (contDiff_snd.mul contDiff_fst))).neg.parametric_intervalIntegral

/-- Fundamental identity `φ(s)² + s * warpedProfileAuxPsi φ s = 1` when `φ 0 = 1`. -/
theorem sq_add_mul_warpedProfileAuxPsi_eq_one {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφ0 : φ 0 = 1) (s : ℝ) :
    φ s ^ 2 + s * warpedProfileAuxPsi φ s = 1 := by
  have hderiv : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ φ (u * s) ^ 2) (2 * φ (t * s) * deriv φ (t * s) * s) t := by
    intro t _
    have h2 : HasDerivAt (fun u : ℝ ↦ φ (u * s)) (deriv φ (t * s) * s) t :=
      ((hφ.differentiable (by simp)) (t * s)).hasDerivAt.comp t
        (by simpa using (hasDerivAt_id t).mul_const s)
    convert h2.pow 2 using 1; ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ 2 * φ (t * s) * deriv φ (t * s) * s)
      MeasureTheory.volume 0 1 :=
    (((continuous_const.mul (hφ.continuous.comp (continuous_id.mul continuous_const))).mul
      (hderiv.continuous.comp (continuous_id.mul continuous_const))).mul
        continuous_const).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  simp only [one_mul, zero_mul, hφ0, one_pow] at hftc
  have hmul : s * warpedProfileAuxPsi φ s =
      -(∫ t in (0 : ℝ)..1, 2 * φ (t * s) * deriv φ (t * s) * s) := by
    rw [warpedProfileAuxPsi, intervalIntegral.integral_neg, mul_neg,
      ← intervalIntegral.integral_const_mul]
    exact congrArg Neg.neg (intervalIntegral.integral_congr fun t _ ↦ by ring)
  linarith

/-! ### Section 2: Step 0 ODE Properties and Cubic Witness Verification -/

namespace IsSmoothWarpedBallProfile

variable {R : ℝ} {ρ : ℝ → ℝ}

/-- Under radial concavity `ρ'' ≤ 0` on `(0, R]`, `deriv ρ` is antitone on `[0, R]`. -/
theorem antitoneOn_deriv (hρ : IsSmoothWarpedBallProfile R ρ)
    (hconc : ∀ r ∈ Ioc 0 R, deriv (deriv ρ) r ≤ 0) : AntitoneOn (deriv ρ) (Icc 0 R) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 R)
  · exact (contDiff_infty_iff_deriv.mp hρ.contDiff).2.continuous.continuousOn
  · exact ((contDiff_infty_iff_deriv.mp hρ.contDiff).2.differentiable (by simp)).differentiableOn
  · intro x hx; rw [interior_Icc] at hx; exact hconc x ⟨hx.1, hx.2.le⟩

/-- Under `ρ'' ≤ 0` on `(0, R]`, `deriv ρ r ≤ 1` for all `r ∈ [0, R]`. -/
theorem deriv_le_one (hρ : IsSmoothWarpedBallProfile R ρ)
    (hconc : ∀ r ∈ Ioc 0 R, deriv (deriv ρ) r ≤ 0) {r : ℝ} (hr : r ∈ Icc 0 R) :
    deriv ρ r ≤ 1 := by
  simpa [hρ.deriv_rho_zero] using hρ.antitoneOn_deriv hconc ⟨le_rfl, hρ.radius_pos.le⟩ hr hr.1

/-- Under `ρ'' ≤ 0` on `(0, R]`, `deriv ρ R ≤ deriv ρ r` for all `r ∈ [0, R]`. -/
theorem deriv_boundary_le_deriv (hρ : IsSmoothWarpedBallProfile R ρ)
    (hconc : ∀ r ∈ Ioc 0 R, deriv (deriv ρ) r ≤ 0) {r : ℝ} (hr : r ∈ Icc 0 R) :
    deriv ρ R ≤ deriv ρ r :=
  hρ.antitoneOn_deriv hconc hr ⟨hρ.radius_pos.le, le_rfl⟩ hr.2

/-- Under `ρ'' ≤ 0` and `1 ≤ ρ'(R) / ρ(R)`, `0 < deriv ρ r` for all `r ∈ [0, R]`. -/
theorem deriv_pos_of_boundary_le (hρ : IsSmoothWarpedBallProfile R ρ)
    (hconc : ∀ r ∈ Ioc 0 R, deriv (deriv ρ) r ≤ 0) (hbdry : 1 ≤ deriv ρ R / ρ R)
    {r : ℝ} (hr : r ∈ Icc 0 R) : 0 < deriv ρ r := by
  have hρR : 0 < ρ R := hρ.rho_pos_of_pos ⟨hρ.radius_pos, le_rfl⟩
  exact lt_of_lt_of_le (lt_of_lt_of_le hρR ((one_le_div hρR).mp hbdry))
    (hρ.deriv_boundary_le_deriv hconc hr)

/-- Concavity comparison `ρ'(r) / ρ(r) ≤ 1 / r` on `(0, R]`. -/
theorem deriv_div_rho_le_inv (hρ : IsSmoothWarpedBallProfile R ρ)
    (hconc : ∀ r ∈ Ioc 0 R, deriv (deriv ρ) r ≤ 0) {r : ℝ} (hr : r ∈ Ioc 0 R) :
    deriv ρ r / ρ r ≤ 1 / r := by
  let f : ℝ → ℝ := fun t ↦ t * deriv ρ t - ρ t
  have hf_anti : AntitoneOn f (Icc 0 r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 r)
    · exact ((continuous_id.mul (contDiff_infty_iff_deriv.mp hρ.contDiff).2.continuous).sub
        hρ.contDiff.continuous).continuousOn
    · exact ((differentiable_id.mul
        ((contDiff_infty_iff_deriv.mp hρ.contDiff).2.differentiable (by simp))).sub
        (hρ.contDiff.differentiable (by simp))).differentiableOn
    · intro t ht; rw [interior_Icc] at ht
      have hd : HasDerivAt f (1 * deriv ρ t + t * deriv (deriv ρ) t - deriv ρ t) t :=
        ((hasDerivAt_id t).mul (((contDiff_infty_iff_deriv.mp hρ.contDiff).2.differentiable
          (by simp)) t).hasDerivAt).sub ((hρ.contDiff.differentiable (by simp)) t).hasDerivAt
      rw [show deriv f t = t * deriv (deriv ρ) t by rw [hd.deriv]; ring]
      exact mul_nonpos_of_nonneg_of_nonpos ht.1.le (hconc t ⟨ht.1, ht.2.le.trans hr.2⟩)
  have hle : f r ≤ f 0 := hf_anti ⟨le_rfl, hr.1.le⟩ ⟨hr.1.le, le_rfl⟩ hr.1.le
  simp only [f, zero_mul, hρ.rho_zero, sub_self] at hle
  rw [div_le_div_iff₀ (hρ.rho_pos_of_pos hr) hr.1]; linarith

/-- Outer-radius bound `R ≤ 1` when `ρ'' ≤ 0` and `1 ≤ ρ'(R) / ρ(R)`. -/
theorem radius_le_one (hρ : IsSmoothWarpedBallProfile R ρ)
    (hconc : ∀ r ∈ Ioc 0 R, deriv (deriv ρ) r ≤ 0) (hbdry : 1 ≤ deriv ρ R / ρ R) : R ≤ 1 :=
  (one_le_div hρ.radius_pos).mp
    (hbdry.trans (hρ.deriv_div_rho_le_inv hconc ⟨hρ.radius_pos, le_rfl⟩))

/-- Riccati lower bound `1 / (1 + r - R) ≤ ρ'(r) / ρ(r)` on `(0, R]` under `ρ'' ≤ 0` and
`1 ≤ ρ'(R) / ρ(R)`. -/
theorem deriv_div_rho_ge_inv_sub (hρ : IsSmoothWarpedBallProfile R ρ)
    (hconc : ∀ r ∈ Ioc 0 R, deriv (deriv ρ) r ≤ 0) (hbdry : 1 ≤ deriv ρ R / ρ R)
    {r : ℝ} (hr : r ∈ Ioc 0 R) :
    1 / (1 + r - R) ≤ deriv ρ r / ρ r := by
  have hden : 0 < 1 + r - R := by linarith [hr.1, hρ.radius_le_one hconc hbdry]
  have hd_cd : ContDiff ℝ ∞ (deriv ρ) := (contDiff_infty_iff_deriv.mp hρ.contDiff).2
  let F : ℝ → ℝ := fun t ↦ ρ t - deriv ρ t * (1 + t - R)
  have hF_cd : ContDiff ℝ ∞ F :=
    hρ.contDiff.sub (hd_cd.mul ((contDiff_const.add contDiff_id).sub contDiff_const))
  have hF_mono : MonotoneOn F (Icc r R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc r R) hF_cd.continuous.continuousOn
      (hF_cd.differentiable (by simp)).differentiableOn fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hdF : HasDerivAt F
        (deriv ρ t - (deriv (deriv ρ) t * (1 + t - R) + deriv ρ t * (0 + 1 - 0))) t :=
      ((hρ.contDiff.differentiable (by simp)) t).hasDerivAt.sub
        (((hd_cd.differentiable (by simp)) t).hasDerivAt.mul
          (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).sub (hasDerivAt_const t R)))
    rw [hdF.deriv]
    nlinarith [hconc t ⟨lt_of_lt_of_le hr.1 ht.1.le, ht.2.le⟩, ht.1]
  have hFR : F R ≤ 0 := by
    dsimp [F]; linarith [(one_le_div (hρ.rho_pos_of_pos ⟨hρ.radius_pos, le_rfl⟩)).mp hbdry]
  have hFr : F r ≤ 0 := (hF_mono ⟨le_rfl, hr.2⟩ ⟨hr.2, le_rfl⟩ hr.2).trans hFR
  rw [div_le_div_iff₀ hden (hρ.rho_pos_of_pos hr)]; dsimp [F] at hFr; linarith

/-- Monotonicity bound `ρ(r) ≤ ρ(R)` on `[0, R]` under `ρ'' ≤ 0` and `0 ≤ ρ'(R)`. -/
theorem rho_le_rho_boundary (hρ : IsSmoothWarpedBallProfile R ρ)
    (hconc : ∀ r ∈ Ioc 0 R, deriv (deriv ρ) r ≤ 0) (hbdry : 0 ≤ deriv ρ R)
    {r : ℝ} (hr : r ∈ Icc 0 R) : ρ r ≤ ρ R := by
  have hmono : MonotoneOn ρ (Icc 0 R) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 R) hρ.contDiff.continuous.continuousOn
      (hρ.contDiff.differentiable (by simp)).differentiableOn fun t ht ↦ by
        rw [interior_Icc] at ht
        exact hbdry.trans (hρ.deriv_boundary_le_deriv hconc ⟨ht.1.le, ht.2.le⟩)
  exact hmono hr ⟨hρ.radius_pos.le, le_rfl⟩ hr.2

/-- Rigidity of the ODE profile: if `ρ'' ≤ 0` on `(0, R]` and `deriv ρ R = 1`, then `ρ(r) = r`
and `deriv ρ r = 1` for every `r ∈ [0, R]`. -/
theorem rho_eq_id_of_deriv_boundary_eq_one (hρ : IsSmoothWarpedBallProfile R ρ)
    (hconc : ∀ r ∈ Ioc 0 R, deriv (deriv ρ) r ≤ 0) (h1 : deriv ρ R = 1)
    {r : ℝ} (hr : r ∈ Icc 0 R) : deriv ρ r = 1 ∧ ρ r = r := by
  have hderiv : ∀ t ∈ Icc 0 R, deriv ρ t = 1 := fun t ht ↦ by
    linarith [hρ.deriv_boundary_le_deriv hconc ht, hρ.deriv_le_one hconc ht]
  refine ⟨hderiv r hr, ?_⟩
  have hftc : ∫ t in (0 : ℝ)..r, deriv ρ t = ρ r - ρ 0 :=
    intervalIntegral.integral_deriv_eq_sub
      (fun t _ ↦ (hρ.contDiff.differentiable (by simp)) t)
      ((contDiff_infty_iff_deriv.mp hρ.contDiff).2.continuous.intervalIntegrable 0 r)
  have hcongr : ∫ t in (0 : ℝ)..r, deriv ρ t = ∫ _ in (0 : ℝ)..r, (1 : ℝ) :=
    intervalIntegral.integral_congr fun t ht ↦ hderiv t (by
      rw [uIcc_of_le hr.1] at ht; exact ⟨ht.1, ht.2.trans hr.2⟩)
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, hρ.rho_zero,
    sub_zero] at hftc
  exact hftc.symm

end IsSmoothWarpedBallProfile

section CubicWitness

private lemma cubic_deriv_eq (c r : ℝ) :
    deriv (fun x : ℝ ↦ x - c * x ^ 3) r = 1 - 3 * c * r ^ 2 := by
  have h : HasDerivAt (fun x : ℝ ↦ x - c * x ^ 3) (1 - c * ((3 : ℕ) * r ^ (3 - 1))) r :=
    (hasDerivAt_id r).sub ((hasDerivAt_pow 3 r).const_mul c)
  rw [h.deriv]; norm_num; ring

/-- For the cubic profile `ρ(r) = r - c * r ^ 3` with `R > 0`, `c ≥ 0`, `1 ≤ n`, and
`c * R ^ 2 < 1 / (3 * n)`, both radial and spherical O'Neill Ricci eigenvalues are nonnegative on
`(0, R]`. -/
theorem cubicWarpedBallProfile_ricci_cond {R c : ℝ} {n : ℕ} (hR : 0 < R) (hc : 0 ≤ c)
    (hn : 1 ≤ n) (hc_ric : c * R ^ 2 < 1 / (3 * (n : ℝ))) :
    let ρ : ℝ → ℝ := fun r ↦ r - c * r ^ 3
    (∀ r ∈ Ioc 0 R, deriv (deriv ρ) r ≤ 0) ∧
    (∀ r ∈ Ioc 0 R,
      0 ≤ -(n : ℝ) * (deriv (deriv ρ) r / ρ r) ∧
      (1 ≤ n → 0 ≤ ((n : ℝ) - 1) * (1 - deriv ρ r ^ 2) / ρ r ^ 2 -
        deriv (deriv ρ) r / ρ r)) := by
  intro ρ
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcR1 : c * R ^ 2 < 1 / 3 :=
    lt_of_lt_of_le hc_ric (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
  have hd2 : ∀ r : ℝ, deriv (deriv ρ) r = -6 * c * r := fun r ↦ by
    rw [show deriv ρ = fun x ↦ 1 - 3 * c * x ^ 2 from funext (cubic_deriv_eq c)]
    have h : HasDerivAt (fun x ↦ 1 - 3 * c * x ^ 2) (0 - 3 * c * ((2 : ℕ) * r ^ (2 - 1))) r :=
      (hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_pow 2 r).const_mul (3 * c))
    rw [h.deriv]; norm_num; ring
  have hconc : ∀ r ∈ Ioc 0 R, deriv (deriv ρ) r ≤ 0 := fun r hr ↦ by rw [hd2 r]; nlinarith [hr.1]
  refine ⟨hconc, fun r hr ↦ ?_⟩
  have hcr : c * r ^ 2 ≤ c * R ^ 2 :=
    mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [hr.1]) hr.2) hc
  have hρ_pos : 0 < ρ r := by
    rw [show ρ r = r * (1 - c * r ^ 2) by dsimp [ρ]; ring]
    exact mul_pos hr.1 (by linarith)
  refine ⟨?_, fun _ ↦ ?_⟩
  · rw [neg_mul, neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n)
      (div_nonpos_of_nonpos_of_nonneg (hconc r hr) hρ_pos.le)
  · have h1_sub : 0 ≤ 1 - deriv ρ r ^ 2 := by
      rw [cubic_deriv_eq c r,
        show 1 - (1 - 3 * c * r ^ 2) ^ 2 = 3 * c * r ^ 2 * (2 - 3 * c * r ^ 2) by ring]
      exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg r)) (by linarith)
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast Nat.sub_le_sub_right hn 1
    linarith [div_nonneg (mul_nonneg hn1 h1_sub) (sq_nonneg (ρ r)),
      neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (hconc r hr) hρ_pos.le)]

/-- For the cubic profile `ρ(r) = r - c * r ^ 3` with `R > 0`, `1 ≤ n`,
`c * R ^ 2 * (3 - R) ≤ 1 - R`, and `c * R ^ 2 < 1 / (3 * n)`, the boundary principal-curvature
bound `1 ≤ ρ'(R) / ρ(R)` and the dimensional threshold `(n - 1) / n < ρ'(R)` both hold. -/
theorem cubicWarpedBallProfile_boundary_cond {R c : ℝ} {n : ℕ} (hR : 0 < R)
    (hn : 1 ≤ n) (hbdry : c * R ^ 2 * (3 - R) ≤ 1 - R)
    (hc_ric : c * R ^ 2 < 1 / (3 * (n : ℝ))) :
    let ρ : ℝ → ℝ := fun r ↦ r - c * r ^ 3
    1 ≤ deriv ρ R / ρ R ∧ ((n : ℝ) - 1) / n < deriv ρ R := by
  intro ρ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcR1 : c * R ^ 2 < 1 / 3 :=
    lt_of_lt_of_le hc_ric (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
  have hρR : 0 < ρ R := by
    rw [show ρ R = R * (1 - c * R ^ 2) by dsimp [ρ]; ring]
    exact mul_pos hR (by linarith)
  refine ⟨(one_le_div hρR).mpr ?_, ?_⟩
  · dsimp [ρ]; rw [cubic_deriv_eq]; linarith
  · rw [cubic_deriv_eq]
    have hlt : 3 * (c * R ^ 2) < 1 / (n : ℝ) := by
      have h3 : 3 * (1 / (3 * (n : ℝ))) = 1 / (n : ℝ) := by field_simp [hn_pos.ne']
      linarith [mul_lt_mul_of_pos_left hc_ric (by norm_num : (0 : ℝ) < 3)]
    have hdiv : ((n : ℝ) - 1) / n = 1 - 1 / (n : ℝ) := by field_simp [hn_pos.ne']
    linarith

end CubicWitness

/-! ### Section 3: Smooth Warped-Ball Metric `WarpedClosedBall n hρ` and Flat Ball Isometries -/

section WarpedMetricAndCarrier

local notation "ESp " n:arg => EuclideanSpace ℝ (Fin (n + 1))

private def warpedAmbientBilin (n : ℕ) (R : ℝ) (φ : ℝ → ℝ) (y : ESp n) :
    TangentSpace 𝓘(ℝ, ESp n) y →L[ℝ] TangentSpace 𝓘(ℝ, ESp n) y →L[ℝ] ℝ :=
  let τ : TangentSpace 𝓘(ℝ, ESp n) y →L[ℝ] ESp n :=
    (NormedSpace.fromTangentSpace y).toContinuousLinearMap
  let l : TangentSpace 𝓘(ℝ, ESp n) y →L[ℝ] ℝ := (innerSL ℝ y).comp τ
  (R ^ 2 * φ (R ^ 2 * ‖y‖ ^ 2) ^ 2) • (riemannianMetricVectorSpace (ESp n)).inner y +
    (R ^ 4 * warpedProfileAuxPsi φ (R ^ 2 * ‖y‖ ^ 2)) • (l.smulRight l)

private lemma warpedAmbientBilin_apply (n : ℕ) (R : ℝ) (φ : ℝ → ℝ) (y : ESp n)
    (v w : TangentSpace 𝓘(ℝ, ESp n) y) :
    warpedAmbientBilin n R φ y v w =
      R ^ 2 * (φ (R ^ 2 * ‖y‖ ^ 2) ^ 2 *
          inner ℝ (NormedSpace.fromTangentSpace y v) (NormedSpace.fromTangentSpace y w) +
        R ^ 2 * warpedProfileAuxPsi φ (R ^ 2 * ‖y‖ ^ 2) *
          inner ℝ y (NormedSpace.fromTangentSpace y v) *
          inner ℝ y (NormedSpace.fromTangentSpace y w)) := by
  simp only [warpedAmbientBilin, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul,
    ContinuousLinearEquiv.coe_coe]
  change R ^ 2 * φ (R ^ 2 * ‖y‖ ^ 2) ^ 2 *
      inner ℝ (NormedSpace.fromTangentSpace y v) (NormedSpace.fromTangentSpace y w) + _ = _
  ring

private lemma contMDiffAt_warpedAmbientBilin (n : ℕ) (R : ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (y₀ : ESp n) :
    ContMDiffAt 𝓘(ℝ, ESp n)
      (𝓘(ℝ, ESp n).prod 𝓘(ℝ, ESp n →L[ℝ] ESp n →L[ℝ] ℝ)) ∞
      (fun y : ESp n ↦ TotalSpace.mk' (ESp n →L[ℝ] ESp n →L[ℝ] ℝ)
        (E := fun y : ESp n ↦
          TangentSpace 𝓘(ℝ, ESp n) y →L[ℝ] TangentSpace 𝓘(ℝ, ESp n) y →L[ℝ] ℝ)
        y (warpedAmbientBilin n R φ y)) y₀ := by
  rw [contMDiffAt_section_iff y₀]
  have hs : ContDiff ℝ ∞ (fun y : ESp n ↦ R ^ 2 * ‖y‖ ^ 2) :=
    contDiff_const.mul (contDiff_norm_sq ℝ)
  have hc1 : ContDiff ℝ ∞ (fun y : ESp n ↦ R ^ 2 * φ (R ^ 2 * ‖y‖ ^ 2) ^ 2) :=
    contDiff_const.mul ((hφ.comp hs).pow 2)
  have hc2 : ContDiff ℝ ∞ (fun y : ESp n ↦ R ^ 4 * warpedProfileAuxPsi φ (R ^ 2 * ‖y‖ ^ 2)) :=
    contDiff_const.mul ((contDiff_warpedProfileAuxPsi hφ).comp hs)
  let innerBL : ESp n →L[ℝ] ESp n →L[ℝ] ℝ :=
    { toFun := fun v ↦ innerSL ℝ v
      map_add' := fun u v ↦ by ext w; simp
      map_smul' := fun c u ↦ by ext w; simp
      cont := (innerSL ℝ).continuous }
  have hbil : IsBoundedBilinearMap ℝ
      (fun p : (ESp n →L[ℝ] ℝ) × (ESp n →L[ℝ] ℝ) ↦ p.1.smulRight p.2) :=
    { add_left := fun _ _ _ ↦ by ext v; simp [add_smul]
      smul_left := fun _ _ _ ↦ by ext v; simp [smul_smul]
      add_right := fun _ _ _ ↦ by ext v; simp [smul_add]
      smul_right := fun a c l ↦ by
        ext v; simp [ContinuousLinearMap.smulRight_apply, smul_comm (c v) a]
      bound := ⟨1, zero_lt_one, fun c l ↦ by
        rw [one_mul, ContinuousLinearMap.opNorm_le_iff (mul_nonneg (norm_nonneg c) (norm_nonneg l))]
        intro v; rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
        calc |c v| * ‖l‖ ≤ (‖c‖ * ‖v‖) * ‖l‖ :=
            mul_le_mul_of_nonneg_right (c.le_opNorm v) (norm_nonneg l)
          _ = ‖c‖ * ‖l‖ * ‖v‖ := by ring⟩ }
  have hsmul : ContDiff ℝ ∞ (fun y : ESp n ↦ (innerSL ℝ y).smulRight (innerSL ℝ y)) :=
    hbil.contDiff.comp ((innerSL ℝ (E := ESp n)).contDiff.prodMk
      (innerSL ℝ (E := ESp n)).contDiff)
  have hcd : ContDiff ℝ ∞ (fun y : ESp n ↦
      (R ^ 2 * φ (R ^ 2 * ‖y‖ ^ 2) ^ 2) • innerBL +
        (R ^ 4 * warpedProfileAuxPsi φ (R ^ 2 * ‖y‖ ^ 2)) •
          ((innerSL ℝ y).smulRight (innerSL ℝ y))) :=
    (hc1.smul contDiff_const).add (hc2.smul hsmul)
  refine hcd.contDiffAt.contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards with y
  ext v w
  rw [Bundle.trivializationAt_bilinearForm_apply (by simp : y ∈ (chartAt (ESp n) y₀).source)]
  have htc : ∀ u : ESp n, tangentCoordChange 𝓘(ℝ, ESp n) y₀ y y u = u := fun _ ↦ by simp
  simp only [htc]
  change warpedAmbientBilin n R φ y
      ((NormedSpace.fromTangentSpace y).symm v) ((NormedSpace.fromTangentSpace y).symm w) = _
  rw [warpedAmbientBilin_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    innerSL_apply_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, innerBL]
  ring

private def warpedClosedBallBilinSection (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) :
    BilinearSection (𝓡∂ (n + 1)) (ESp n)
      (fun x : closedBall (0 : ESp n) 1 ↦ TangentSpace (𝓡∂ (n + 1)) x) ℝ ∞ where
  toFun x :=
    (ContinuousLinearMap.precomp ℝ (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ESp n) Subtype.val x)).comp
      ((warpedAmbientBilin n R hρ.phi (x : ESp n)).comp
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ESp n) Subtype.val x))
  contMDiff_toFun x₀ :=
    contMDiffAt_bilinearForm_pullback
      (contMDiffAt_warpedAmbientBilin n R hρ.contDiff_phi (x₀ : ESp n))
      ((contMDiff_subtypeVal_closedBall x₀).of_le le_top)

private lemma warpedClosedBallBilinSection_mem (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) :
    warpedClosedBallBilinSection n hρ ∈
      positiveDefiniteBilinearSections (𝓡∂ (n + 1)) ∞ (ESp n)
        (fun x : closedBall (0 : ESp n) 1 ↦ TangentSpace (𝓡∂ (n + 1)) x) := by
  rw [mem_positiveDefiniteBilinearSections]
  refine ⟨(mem_symmetricBilinearSections _).2 fun x v w ↦ ?_, fun x v hv ↦ ?_⟩
  · change warpedAmbientBilin n R hρ.phi (x : ESp n)
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ESp n) Subtype.val x v)
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ESp n) Subtype.val x w) =
      warpedAmbientBilin n R hρ.phi (x : ESp n)
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ESp n) Subtype.val x w)
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ESp n) Subtype.val x v)
    simp only [warpedAmbientBilin_apply, real_inner_comm]; ring
  · let u : ESp n := mvfderiv (𝓡∂ (n + 1)) (Subtype.val : closedBall (0 : ESp n) 1 → ESp n) x v
    have hu : u ≠ 0 :=
      (map_ne_zero_iff _ (injective_mfderiv_subtypeVal_closedBall (n := n + 1) x)).2 hv
    have hs : R ^ 2 * ‖(x : ESp n)‖ ^ 2 ∈ Icc 0 (R ^ 2) :=
      ⟨by positivity, mul_le_of_le_one_right (sq_nonneg R)
        (by nlinarith [norm_nonneg (x : ESp n), mem_closedBall_zero_iff.mp x.property])⟩
    have hphi : 0 < hρ.phi (R ^ 2 * ‖(x : ESp n)‖ ^ 2) := hρ.phi_pos hs
    have hR : 0 < R ^ 2 := sq_pos_of_pos hρ.radius_pos
    change 0 < warpedAmbientBilin n R hρ.phi (x : ESp n)
      (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ESp n) Subtype.val x v)
      (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ESp n) Subtype.val x v)
    rw [warpedAmbientBilin_apply]
    change 0 < R ^ 2 * (hρ.phi (R ^ 2 * ‖(x : ESp n)‖ ^ 2) ^ 2 * inner ℝ u u +
      R ^ 2 * warpedProfileAuxPsi hρ.phi (R ^ 2 * ‖(x : ESp n)‖ ^ 2) *
        inner ℝ (x : ESp n) u * inner ℝ (x : ESp n) u)
    rcases eq_or_ne (x : ESp n) 0 with hx0 | hx0
    · simp only [hx0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, hρ.phi_zero, one_pow, one_mul, inner_zero_left, add_zero]
      exact mul_pos hR (real_inner_self_pos.mpr hu)
    · have hnx0 : ‖(x : ESp n)‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
      let uPerp : ESp n := u - (inner ℝ (x : ESp n) u / ‖(x : ESp n)‖ ^ 2) • (x : ESp n)
      have hnorm : inner ℝ u u =
          inner ℝ (x : ESp n) u ^ 2 / ‖(x : ESp n)‖ ^ 2 + inner ℝ uPerp uPerp := by
        dsimp only [uPerp]
        rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
          real_inner_comm u (x : ESp n), real_inner_self_eq_norm_sq (x := (x : ESp n))]
        field_simp [hnx0]; ring
      have hpsi := sq_add_mul_warpedProfileAuxPsi_eq_one hρ.contDiff_phi hρ.phi_zero
        (R ^ 2 * ‖(x : ESp n)‖ ^ 2)
      have hval : hρ.phi (R ^ 2 * ‖(x : ESp n)‖ ^ 2) ^ 2 * inner ℝ u u +
            R ^ 2 * warpedProfileAuxPsi hρ.phi (R ^ 2 * ‖(x : ESp n)‖ ^ 2) *
              inner ℝ (x : ESp n) u * inner ℝ (x : ESp n) u =
          hρ.phi (R ^ 2 * ‖(x : ESp n)‖ ^ 2) ^ 2 * inner ℝ uPerp uPerp +
            inner ℝ (x : ESp n) u ^ 2 / ‖(x : ESp n)‖ ^ 2 := by
        rw [hnorm]; field_simp [hnx0]
        linear_combination inner ℝ (x : ESp n) u ^ 2 * hpsi
      rw [hval]; refine mul_pos hR ?_
      have hc : 0 < min (hρ.phi (R ^ 2 * ‖(x : ESp n)‖ ^ 2) ^ 2) 1 :=
        lt_min (sq_pos_of_pos hphi) one_pos
      have h1 := mul_le_mul_of_nonneg_right
        (min_le_left (hρ.phi (R ^ 2 * ‖(x : ESp n)‖ ^ 2) ^ 2) 1)
        (real_inner_self_nonneg (x := uPerp))
      have h2 := mul_le_mul_of_nonneg_right
        (min_le_right (hρ.phi (R ^ 2 * ‖(x : ESp n)‖ ^ 2) ^ 2) 1)
        (div_nonneg (sq_nonneg (inner ℝ (x : ESp n) u)) (sq_nonneg ‖(x : ESp n)‖))
      have hge : min (hρ.phi (R ^ 2 * ‖(x : ESp n)‖ ^ 2) ^ 2) 1 * inner ℝ u u ≤
          hρ.phi (R ^ 2 * ‖(x : ESp n)‖ ^ 2) ^ 2 * inner ℝ uPerp uPerp +
            inner ℝ (x : ESp n) u ^ 2 / ‖(x : ESp n)‖ ^ 2 := by
        rw [hnorm, mul_add]; linarith [h1, h2]
      linarith [mul_pos hc (real_inner_self_pos.mpr hu)]

/-- The smooth radially warped Riemannian metric `dr² + ρ(r)² g_{S^n}` on the compact
`(n + 1)`-dimensional closed unit ball `Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1`,
smooth across the origin `x = 0` via the even decomposition `ρ(r) = r * φ(r²)`. -/
def warpedClosedBallMetric (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ} (hρ : IsSmoothWarpedBallProfile R ρ) :
    ContMDiffRiemannianMetric (𝓡∂ (n + 1)) ∞ (ESp n)
      (fun x : closedBall (0 : ESp n) 1 ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  ContMDiffRiemannianMetric.ofPositiveDefiniteSection
    (warpedClosedBallBilinSection n hρ) (warpedClosedBallBilinSection_mem n hρ)

/-- Evaluation of `warpedClosedBallMetric n hρ` on tangent vectors via `mvfderiv Subtype.val`. -/
@[simp]
theorem warpedClosedBallMetric_inner (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (x : closedBall (0 : ESp n) 1)
    (v w : TangentSpace (𝓡∂ (n + 1)) x) :
    (warpedClosedBallMetric n hρ).inner x v w =
      R ^ 2 * (hρ.phi (R ^ 2 * ‖(x : ESp n)‖ ^ 2) ^ 2 *
          inner ℝ
            (mvfderiv (𝓡∂ (n + 1)) (Subtype.val : closedBall (0 : ESp n) 1 → ESp n) x v)
            (mvfderiv (𝓡∂ (n + 1)) (Subtype.val : closedBall (0 : ESp n) 1 → ESp n) x w) +
        R ^ 2 * warpedProfileAuxPsi hρ.phi (R ^ 2 * ‖(x : ESp n)‖ ^ 2) *
          inner ℝ (x : ESp n)
            (mvfderiv (𝓡∂ (n + 1)) (Subtype.val : closedBall (0 : ESp n) 1 → ESp n) x v) *
          inner ℝ (x : ESp n)
            (mvfderiv (𝓡∂ (n + 1)) (Subtype.val : closedBall (0 : ESp n) 1 → ESp n) x w)) := by
  rw [warpedClosedBallMetric, ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner]
  exact warpedAmbientBilin_apply n R hρ.phi (x : ESp n) _ _

/-- The compact smooth `(n + 1)`-dimensional closed ball endowed with the warped-product
Riemannian metric `dr² + ρ(r)² g_{S^n}`. -/
abbrev WarpedClosedBall (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ} (hρ : IsSmoothWarpedBallProfile R ρ) :=
  TauCeti.WithMetric (warpedClosedBallMetric n hρ)

/-- `WarpedClosedBall n hρ` is a Hausdorff (`T2Space`) topological space. -/
instance instT2SpaceWarpedClosedBall (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) : T2Space (WarpedClosedBall n hρ) :=
  (WithMetric.homeomorph (warpedClosedBallMetric n hρ)).isEmbedding.t2Space

/-- `WarpedClosedBall n hρ` is connected. -/
instance instConnectedSpaceWarpedClosedBall (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) : ConnectedSpace (WarpedClosedBall n hρ) := by
  have : ConnectedSpace (closedBall (0 : ESp n) 1) :=
    isConnected_iff_connectedSpace.mp
      ⟨⟨0, by simp⟩, (convex_closedBall (0 : ESp n) 1).isPreconnected⟩
  exact (WithMetric.homeomorph (warpedClosedBallMetric n hρ)).symm.surjective.connectedSpace
    (WithMetric.homeomorph (warpedClosedBallMetric n hρ)).symm.continuous

/-- `WarpedClosedBall n hρ` is second-countable. -/
instance instSecondCountableTopologyWarpedClosedBall (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) :
    SecondCountableTopology (WarpedClosedBall n hρ) :=
  (WithMetric.homeomorph (warpedClosedBallMetric n hρ)).isInducing.secondCountableTopology

/-- `WarpedClosedBall n hρ` is nonempty, witnessed by the origin `0`. -/
instance instNonemptyWarpedClosedBall (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) : Nonempty (WarpedClosedBall n hρ) :=
  ⟨WithMetric.toWithMetric (warpedClosedBallMetric n hρ) ⟨0, by simp⟩⟩

/-- Canonical ambient Euclidean inclusion
`WarpedClosedBall n hρ → EuclideanSpace ℝ (Fin (n + 1))`. -/
def warpedClosedBallVal (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ} (hρ : IsSmoothWarpedBallProfile R ρ) :
    WarpedClosedBall n hρ → ESp n :=
  fun x ↦ x.ofWithMetric.val

/-- Definitional unfolding of `warpedClosedBallVal n hρ x` as `x.ofWithMetric.1`. -/
theorem warpedClosedBallVal_def (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (x : WarpedClosedBall n hρ) :
    warpedClosedBallVal n hρ x = x.ofWithMetric.val := by rw [warpedClosedBallVal]

/-- `warpedClosedBallVal` evaluates on `WithMetric.toWithMetric` as `Subtype.val`. -/
@[simp]
theorem warpedClosedBallVal_toWithMetric (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (x : closedBall (0 : ESp n) 1) :
    warpedClosedBallVal n hρ (WithMetric.toWithMetric (warpedClosedBallMetric n hρ) x) = x.val := by
  rw [warpedClosedBallVal_def, WithMetric.ofWithMetric_toWithMetric]

/-- `warpedClosedBallVal n hρ` is injective. -/
theorem warpedClosedBallVal_injective (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) : Function.Injective (warpedClosedBallVal n hρ) :=
  Subtype.val_injective.comp WithMetric.ofWithMetric_injective

/-- Injectivity characterization of `warpedClosedBallVal n hρ`. -/
@[simp]
theorem warpedClosedBallVal_inj {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    {hρ : IsSmoothWarpedBallProfile R ρ} {x y : WarpedClosedBall n hρ} :
    warpedClosedBallVal n hρ x = warpedClosedBallVal n hρ y ↔ x = y :=
  (warpedClosedBallVal_injective n hρ).eq_iff

/-- The pole (origin) `0` of `WarpedClosedBall n hρ`. -/
def warpedClosedBallOrigin (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ} (hρ : IsSmoothWarpedBallProfile R ρ) :
    WarpedClosedBall n hρ :=
  WithMetric.toWithMetric (warpedClosedBallMetric n hρ) ⟨0, Metric.mem_closedBall_self zero_le_one⟩

/-- Definitional unfolding of `warpedClosedBallOrigin n hρ`. -/
theorem warpedClosedBallOrigin_def (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) :
    warpedClosedBallOrigin n hρ =
      WithMetric.toWithMetric (warpedClosedBallMetric n hρ)
        ⟨0, Metric.mem_closedBall_self zero_le_one⟩ := by
  rw [warpedClosedBallOrigin]

/-- The ambient Euclidean coordinate of `warpedClosedBallOrigin n hρ` is `0`. -/
@[simp]
theorem warpedClosedBallVal_origin (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) :
    warpedClosedBallVal n hρ (warpedClosedBallOrigin n hρ) = 0 := by
  rw [warpedClosedBallOrigin_def, warpedClosedBallVal_toWithMetric]

/-- Characterization of `warpedClosedBallOrigin n hρ` by vanishing ambient coordinate. -/
@[simp]
theorem warpedClosedBallVal_eq_zero_iff {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    {hρ : IsSmoothWarpedBallProfile R ρ} {x : WarpedClosedBall n hρ} :
    warpedClosedBallVal n hρ x = 0 ↔ x = warpedClosedBallOrigin n hρ := by
  rw [← warpedClosedBallVal_origin n hρ, warpedClosedBallVal_inj]

/-- `WarpedClosedBall n hρ` is nontrivial, witnessed by the origin and the first basis vector. -/
instance instNontrivialWarpedClosedBall (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) : Nontrivial (WarpedClosedBall n hρ) := by
  let e₀ : ESp n := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨⟨warpedClosedBallOrigin n hρ,
    WithMetric.toWithMetric (warpedClosedBallMetric n hρ) ⟨e₀, mem_closedBall_zero_iff.mpr he₀.le⟩,
    fun h ↦ ?_⟩⟩
  have hv := congrArg (fun p ↦ ‖warpedClosedBallVal n hρ p‖) h
  rw [warpedClosedBallVal_origin, norm_zero, warpedClosedBallVal_toWithMetric, he₀] at hv
  exact zero_ne_one hv

/-- Every point of `WarpedClosedBall n hρ` has ambient Euclidean norm at most `1`. -/
theorem norm_warpedClosedBallVal_le {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (x : WarpedClosedBall n hρ) :
    ‖warpedClosedBallVal n hρ x‖ ≤ 1 :=
  mem_closedBall_zero_iff.mp x.ofWithMetric.property

/-- A point of `WarpedClosedBall n hρ` belongs to the manifold boundary if and only if its ambient
Euclidean norm equals `1`. -/
@[simp]
theorem mem_boundary_warpedClosedBall_iff {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (x : WarpedClosedBall n hρ) :
    x ∈ (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) ↔ ‖warpedClosedBallVal n hρ x‖ = 1 := by
  let _ : Fact (Module.finrank ℝ (ESp n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hb : x ∈ (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) ↔
      (𝓡∂ (n + 1)).IsBoundaryPoint x.ofWithMetric := by
    simp only [ModelWithCorners.boundary, Set.mem_ofPred_eq, ModelWithCorners.isBoundaryPoint_iff,
      WithMetric.extChartAt_apply]
  rw [hb, isBoundaryPoint_closedBall_iff, warpedClosedBallVal_def]

/-- A point of `WarpedClosedBall n hρ` belongs to the manifold interior if and only if its ambient
Euclidean norm is strictly less than `1`. -/
@[simp]
theorem mem_interior_warpedClosedBall_iff {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (x : WarpedClosedBall n hρ) :
    x ∈ (𝓡∂ (n + 1)).interior (WarpedClosedBall n hρ) ↔ ‖warpedClosedBallVal n hρ x‖ < 1 := by
  have hi : x ∈ (𝓡∂ (n + 1)).interior (WarpedClosedBall n hρ) ↔
      x ∉ (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) := by
    simp only [ModelWithCorners.interior, ModelWithCorners.boundary, Set.mem_ofPred_eq,
      ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  rw [hi, mem_boundary_warpedClosedBall_iff]
  exact ⟨fun hne ↦ lt_of_le_of_ne (norm_warpedClosedBallVal_le hρ x) hne, ne_of_lt⟩

/-- The manifold boundary of `WarpedClosedBall n hρ` is nonempty. -/
theorem boundary_warpedClosedBall_nonempty (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) :
    ((𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ)).Nonempty := by
  let e₀ : ESp n := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨WithMetric.toWithMetric (warpedClosedBallMetric n hρ)
    ⟨e₀, mem_closedBall_zero_iff.mpr he₀.le⟩, ?_⟩
  rw [mem_boundary_warpedClosedBall_iff, warpedClosedBallVal_toWithMetric]; exact he₀

/-- The manifold interior of `WarpedClosedBall n hρ` is nonempty, witnessed by the origin. -/
theorem interior_warpedClosedBall_nonempty (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) :
    ((𝓡∂ (n + 1)).interior (WarpedClosedBall n hρ)).Nonempty := by
  refine ⟨warpedClosedBallOrigin n hρ, ?_⟩
  rw [mem_interior_warpedClosedBall_iff, warpedClosedBallVal_origin, norm_zero]
  exact zero_lt_one

/-- Geodesic radial coordinate `r(x) = R * ‖warpedClosedBallVal n hρ x‖ ∈ [0, R]` from the pole on
`WarpedClosedBall n hρ`. -/
def warpedClosedBallRadius (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ} (hρ : IsSmoothWarpedBallProfile R ρ)
    (x : WarpedClosedBall n hρ) : ℝ :=
  R * ‖warpedClosedBallVal n hρ x‖

/-- Definitional unfolding of `warpedClosedBallRadius n hρ x`. -/
theorem warpedClosedBallRadius_def (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (x : WarpedClosedBall n hρ) :
    warpedClosedBallRadius n hρ x = R * ‖warpedClosedBallVal n hρ x‖ := by
  rw [warpedClosedBallRadius]

/-- Evaluation of `warpedClosedBallRadius` on `WithMetric.toWithMetric`. -/
@[simp]
theorem warpedClosedBallRadius_toWithMetric (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (x : closedBall (0 : ESp n) 1) :
    warpedClosedBallRadius n hρ (WithMetric.toWithMetric (warpedClosedBallMetric n hρ) x) =
      R * ‖(x : ESp n)‖ := by
  rw [warpedClosedBallRadius_def, warpedClosedBallVal_toWithMetric]

/-- At the pole `warpedClosedBallOrigin n hρ`, the radial coordinate vanishes. -/
@[simp]
theorem warpedClosedBallRadius_origin (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) :
    warpedClosedBallRadius n hρ (warpedClosedBallOrigin n hρ) = 0 := by
  rw [warpedClosedBallRadius_def, warpedClosedBallVal_origin, norm_zero, mul_zero]

/-- Nonnegativity `0 ≤ r(x)` of `warpedClosedBallRadius`. -/
theorem warpedClosedBallRadius_nonneg {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (x : WarpedClosedBall n hρ) :
    0 ≤ warpedClosedBallRadius n hρ x :=
  mul_nonneg hρ.radius_pos.le (norm_nonneg _)

/-- Upper bound `r(x) ≤ R` of `warpedClosedBallRadius`. -/
theorem warpedClosedBallRadius_le {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (x : WarpedClosedBall n hρ) :
    warpedClosedBallRadius n hρ x ≤ R :=
  mul_le_of_le_one_right hρ.radius_pos.le (norm_warpedClosedBallVal_le hρ x)

/-- Membership `r(x) ∈ [0, R]` of `warpedClosedBallRadius`. -/
theorem warpedClosedBallRadius_mem_Icc {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (x : WarpedClosedBall n hρ) :
    warpedClosedBallRadius n hρ x ∈ Icc 0 R :=
  ⟨warpedClosedBallRadius_nonneg hρ x, warpedClosedBallRadius_le hρ x⟩

/-- The radial coordinate vanishes if and only if `x = warpedClosedBallOrigin n hρ`. -/
@[simp]
theorem warpedClosedBallRadius_eq_zero_iff {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    {hρ : IsSmoothWarpedBallProfile R ρ} {x : WarpedClosedBall n hρ} :
    warpedClosedBallRadius n hρ x = 0 ↔ x = warpedClosedBallOrigin n hρ := by
  rw [warpedClosedBallRadius_def, mul_eq_zero, or_iff_right hρ.radius_pos.ne', norm_eq_zero,
    warpedClosedBallVal_eq_zero_iff]

/-- Away from the origin, `0 < warpedClosedBallRadius n hρ x`. -/
theorem warpedClosedBallRadius_pos_of_ne_zero {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    {hρ : IsSmoothWarpedBallProfile R ρ} {x : WarpedClosedBall n hρ}
    (hx0 : warpedClosedBallVal n hρ x ≠ 0) :
    0 < warpedClosedBallRadius n hρ x :=
  mul_pos hρ.radius_pos (norm_pos_iff.mpr hx0)

/-- Boundary characterization in terms of `warpedClosedBallRadius`: `r(x) = R ↔ x ∈ ∂M`. -/
theorem warpedClosedBallRadius_eq_iff_mem_boundary {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (x : WarpedClosedBall n hρ) :
    warpedClosedBallRadius n hρ x = R ↔ x ∈ (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) := by
  rw [warpedClosedBallRadius_def, mem_boundary_warpedClosedBall_iff]
  exact ⟨fun h ↦ mul_left_cancel₀ hρ.radius_pos.ne' (by simpa only [mul_one] using h),
    fun h ↦ by rw [h, mul_one]⟩

/-- Interior characterization in terms of `warpedClosedBallRadius`: `r(x) < R ↔ x ∈ int M`. -/
theorem warpedClosedBallRadius_lt_iff_mem_interior {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (x : WarpedClosedBall n hρ) :
    warpedClosedBallRadius n hρ x < R ↔ x ∈ (𝓡∂ (n + 1)).interior (WarpedClosedBall n hρ) := by
  rw [warpedClosedBallRadius_def, mem_interior_warpedClosedBall_iff]
  exact ⟨fun h ↦ lt_of_mul_lt_mul_left (by simpa only [mul_one] using h) hρ.radius_pos.le,
    fun h ↦ by simpa only [mul_one] using mul_lt_mul_of_pos_left h hρ.radius_pos⟩

/-- `warpedClosedBallVal n hρ` is `C^k`-smooth for every smoothness order `k : ℕ∞ω`. -/
theorem contMDiff_warpedClosedBallVal (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) {k : ℕ∞ω} :
    ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ESp n) k (warpedClosedBallVal n hρ) := by
  let _ : Fact (Module.finrank ℝ (ESp n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact contMDiff_subtypeVal_closedBall.comp WithMetric.contMDiff_ofWithMetric

/-- `mfderiv` of `warpedClosedBallVal n hρ` is invertible at every point of `WarpedClosedBall`. -/
theorem isInvertible_mfderiv_warpedClosedBallVal (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (x : WarpedClosedBall n hρ) :
    (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ESp n) (warpedClosedBallVal n hρ) x).IsInvertible := by
  let _ : Fact (Module.finrank ℝ (ESp n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  change (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ESp n) (Subtype.val ∘ WithMetric.ofWithMetric) x).IsInvertible
  rw [WithMetric.mfderiv_comp_ofWithMetric Subtype.val x]
  let e := subtypeValClosedBallTangentEquiv (n := n + 1) x.ofWithMetric
  let τ := NormedSpace.fromTangentSpace (𝕜 := ℝ) (x.ofWithMetric : ESp n)
  have hsub : (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ESp n) Subtype.val x.ofWithMetric).IsInvertible := by
    refine ⟨e.trans τ.symm, ?_⟩
    ext v
    have he := ContinuousLinearMap.ext_iff.mp
      (subtypeValClosedBallTangentEquiv_toContinuousLinearMap (n := n + 1) x.ofWithMetric) v
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearMap.comp_apply] at he ⊢
    rw [he]; exact τ.symm_apply_apply _
  exact hsub.comp
    (by rw [WithMetric.mfderiv_ofWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩)

/-- `mvfderiv` of `warpedClosedBallVal n hρ` is injective at every point of `WarpedClosedBall`. -/
theorem injective_mvfderiv_warpedClosedBallVal (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (x : WarpedClosedBall n hρ) :
    Function.Injective (mvfderiv (𝓡∂ (n + 1)) (warpedClosedBallVal n hρ) x) := by
  obtain ⟨e, he⟩ := isInvertible_mfderiv_warpedClosedBallVal n hρ x
  intro v w hvw
  have hm : mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ESp n) (warpedClosedBallVal n hρ) x v =
      mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ESp n) (warpedClosedBallVal n hρ) x w :=
    (NormedSpace.fromTangentSpace (warpedClosedBallVal n hρ x)).injective hvw
  exact e.injective ((congrArg (· v) he).trans (hm.trans (congrArg (· w) he).symm))

/-- Explicit inner-product formula on `WarpedClosedBall n hρ` in terms of `warpedClosedBallVal`. -/
theorem inner_warpedClosedBall_eq {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (x : WarpedClosedBall n hρ)
    (v w : TangentSpace (𝓡∂ (n + 1)) x) :
    inner ℝ v w =
      R ^ 2 * (hρ.phi (R ^ 2 * ‖warpedClosedBallVal n hρ x‖ ^ 2) ^ 2 *
          inner ℝ
            (mvfderiv (𝓡∂ (n + 1)) (warpedClosedBallVal n hρ) x v)
            (mvfderiv (𝓡∂ (n + 1)) (warpedClosedBallVal n hρ) x w) +
        R ^ 2 * warpedProfileAuxPsi hρ.phi (R ^ 2 * ‖warpedClosedBallVal n hρ x‖ ^ 2) *
          inner ℝ (warpedClosedBallVal n hρ x)
            (mvfderiv (𝓡∂ (n + 1)) (warpedClosedBallVal n hρ) x v) *
          inner ℝ (warpedClosedBallVal n hρ x)
            (mvfderiv (𝓡∂ (n + 1)) (warpedClosedBallVal n hρ) x w)) := by
  rw [WithMetric.inner_def, warpedClosedBallMetric_inner,
    WithMetric.mfderiv_ofWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply]
  have hcomp : ∀ u : TangentSpace (𝓡∂ (n + 1)) x,
      mvfderiv (𝓡∂ (n + 1)) (warpedClosedBallVal n hρ) x u =
        mvfderiv (𝓡∂ (n + 1)) (Subtype.val : closedBall (0 : ESp n) 1 → ESp n)
          x.ofWithMetric u := fun u ↦ by
    change mvfderiv (𝓡∂ (n + 1)) (Subtype.val ∘ WithMetric.ofWithMetric) x u = _
    rw [WithMetric.mvfderiv_comp_ofWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply]
  rw [hcomp v, hcomp w, warpedClosedBallVal_def]

/-- Outward radial tangent vector `∂_r` on `WarpedClosedBall n hρ`, characterized away from the
origin by `mvfderiv (warpedClosedBallVal n hρ) x ∂_r = (R⁻¹ * ‖x‖⁻¹) • x` (and `0` at `x = 0`). -/
def warpedClosedBallRadialUnit (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ} (hρ : IsSmoothWarpedBallProfile R ρ)
    (x : WarpedClosedBall n hρ) : TangentSpace (𝓡∂ (n + 1)) x :=
  let _ : Fact (Module.finrank ℝ (ESp n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  (subtypeValClosedBallTangentEquiv (n := n + 1) x.ofWithMetric).symm
    ((R⁻¹ * ‖warpedClosedBallVal n hρ x‖⁻¹) • warpedClosedBallVal n hρ x)

/-- Definitional unfolding of `warpedClosedBallRadialUnit n hρ x`. -/
theorem warpedClosedBallRadialUnit_def (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (x : WarpedClosedBall n hρ) :
    warpedClosedBallRadialUnit n hρ x =
      (let _ : Fact (Module.finrank ℝ (ESp n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
       (subtypeValClosedBallTangentEquiv (n := n + 1) x.ofWithMetric).symm
        ((R⁻¹ * ‖warpedClosedBallVal n hρ x‖⁻¹) • warpedClosedBallVal n hρ x)) := by
  rw [warpedClosedBallRadialUnit]

/-- Ambient differential of `warpedClosedBallVal` applied to `warpedClosedBallRadialUnit`. -/
theorem mvfderiv_warpedClosedBallVal_warpedClosedBallRadialUnit (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (x : WarpedClosedBall n hρ) :
    mvfderiv (𝓡∂ (n + 1)) (warpedClosedBallVal n hρ) x (warpedClosedBallRadialUnit n hρ x) =
      (R⁻¹ * ‖warpedClosedBallVal n hρ x‖⁻¹) • warpedClosedBallVal n hρ x := by
  let _ : Fact (Module.finrank ℝ (ESp n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  change mvfderiv (𝓡∂ (n + 1)) (Subtype.val ∘ WithMetric.ofWithMetric) x
      (warpedClosedBallRadialUnit n hρ x) = _
  rw [WithMetric.mvfderiv_comp_ofWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply]
  let v₀ : TangentSpace (𝓡∂ (n + 1)) x.ofWithMetric := warpedClosedBallRadialUnit n hρ x
  have he := ContinuousLinearMap.ext_iff.mp
    (subtypeValClosedBallTangentEquiv_toContinuousLinearMap (n := n + 1) x.ofWithMetric) v₀
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_apply] at he
  exact he.symm.trans
    ((subtypeValClosedBallTangentEquiv (n := n + 1) x.ofWithMetric).apply_symm_apply _)

/-- At the origin `warpedClosedBallOrigin n hρ`, the totalized radial vector equals `0`. -/
@[simp]
theorem warpedClosedBallRadialUnit_origin (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) :
    warpedClosedBallRadialUnit n hρ (warpedClosedBallOrigin n hρ) = 0 := by
  apply injective_mvfderiv_warpedClosedBallVal n hρ
  rw [mvfderiv_warpedClosedBallVal_warpedClosedBallRadialUnit, warpedClosedBallVal_origin,
    smul_zero, map_zero]

/-- At any nonzero point `x` (`warpedClosedBallVal n hρ x ≠ 0`), `warpedClosedBallRadialUnit` has
unit Riemannian norm `‖∂_r‖ = 1`. -/
@[simp]
theorem norm_warpedClosedBallRadialUnit {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) {x : WarpedClosedBall n hρ}
    (hx0 : warpedClosedBallVal n hρ x ≠ 0) :
    ‖warpedClosedBallRadialUnit n hρ x‖ = 1 := by
  have hxnorm : ‖warpedClosedBallVal n hρ x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
  have hsq : ‖warpedClosedBallRadialUnit n hρ x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_warpedClosedBall_eq,
      mvfderiv_warpedClosedBallVal_warpedClosedBallRadialUnit]
    have h1 : inner ℝ
        ((R⁻¹ * ‖warpedClosedBallVal n hρ x‖⁻¹) • warpedClosedBallVal n hρ x)
        ((R⁻¹ * ‖warpedClosedBallVal n hρ x‖⁻¹) • warpedClosedBallVal n hρ x) = R⁻¹ ^ 2 := by
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hxnorm, hρ.radius_pos.ne']
    have h2 : inner ℝ (warpedClosedBallVal n hρ x)
        ((R⁻¹ * ‖warpedClosedBallVal n hρ x‖⁻¹) • warpedClosedBallVal n hρ x) =
        R⁻¹ * ‖warpedClosedBallVal n hρ x‖ := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hxnorm, hρ.radius_pos.ne']
    rw [h1, h2]
    have hpsi := sq_add_mul_warpedProfileAuxPsi_eq_one hρ.contDiff_phi hρ.phi_zero
      (R ^ 2 * ‖warpedClosedBallVal n hρ x‖ ^ 2)
    field_simp [hρ.radius_pos.ne']; linear_combination hpsi
  nlinarith [norm_nonneg (warpedClosedBallRadialUnit n hρ x)]

/-- Characterization of `unitOutwardNormal` on `WarpedClosedBall n hρ`: its image under
`mvfderiv (warpedClosedBallVal n hρ)` is `R⁻¹ • warpedClosedBallVal n hρ x`. -/
theorem mvfderiv_warpedClosedBallVal_unitOutwardNormal {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) {x : WarpedClosedBall n hρ}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ)) :
    mvfderiv (𝓡∂ (n + 1)) (warpedClosedBallVal n hρ) x (unitOutwardNormal hx) =
      R⁻¹ • warpedClosedBallVal n hρ x := by
  let _ : Fact (Module.finrank ℝ (ESp n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hx_norm : ‖warpedClosedBallVal n hρ x‖ = 1 :=
    (mem_boundary_warpedClosedBall_iff hρ x).mp hx
  have hx_ne : warpedClosedBallVal n hρ x ≠ 0 :=
    fun h0 ↦ zero_ne_one (by rw [← hx_norm, h0, norm_zero])
  let ν : TangentSpace (𝓡∂ (n + 1)) x :=
    R⁻¹ • (subtypeValClosedBallTangentEquiv (n := n + 1) x.ofWithMetric).symm
      (x.ofWithMetric : ESp n)
  have hν_rad : ν = warpedClosedBallRadialUnit n hρ x := by
    dsimp only [ν]
    rw [warpedClosedBallRadialUnit_def, hx_norm, inv_one, mul_one, map_smul,
      warpedClosedBallVal_def]
  have hν_val : mvfderiv (𝓡∂ (n + 1)) (warpedClosedBallVal n hρ) x ν =
      R⁻¹ • warpedClosedBallVal n hρ x := by
    rw [hν_rad, mvfderiv_warpedClosedBallVal_warpedClosedBallRadialUnit, hx_norm, inv_one, mul_one]
  have hν_unit : ‖ν‖ = 1 := by rw [hν_rad]; exact norm_warpedClosedBallRadialUnit hρ hx_ne
  have hν_out : TauCeti.IsOutwardPointing x ν := by
    have hx' : x.ofWithMetric ∈ (𝓡∂ (n + 1)).boundary (closedBall (0 : ESp n) 1) := by
      simpa only [ModelWithCorners.boundary, Set.mem_ofPred_eq,
        ModelWithCorners.isBoundaryPoint_iff, WithMetric.extChartAt_apply] using hx
    have hsmul := (TauCeti.isOutwardPointing_closedBall_radial (n := n) x.ofWithMetric hx').smul_pos
      (inv_pos.mpr hρ.radius_pos)
    have hcomp_eq : (extChartAt (𝓡∂ (n + 1)) x : WarpedClosedBall n hρ → ESp n) =
        (extChartAt (𝓡∂ (n + 1)) x.ofWithMetric : closedBall (0 : ESp n) 1 → ESp n) ∘
          WithMetric.ofWithMetric := funext (WithMetric.extChartAt_apply x)
    have hmd1 : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, ESp n)
        (extChartAt (𝓡∂ (n + 1)) x.ofWithMetric : closedBall (0 : ESp n) 1 → ESp n)
        x.ofWithMetric :=
      ((contMDiffOn_extChartAt (I := 𝓡∂ (n + 1)) (n := 1) (x := x.ofWithMetric)).contMDiffAt
        ((chartAt (EuclideanHalfSpace (n + 1)) x.ofWithMetric).open_source.mem_nhds
          (mem_chart_source _ _))).mdifferentiableAt one_ne_zero
    have hmd2 : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1))
        (WithMetric.ofWithMetric (g := warpedClosedBallMetric n hρ)) x :=
      (WithMetric.contMDiff_ofWithMetric (k := 1)).mdifferentiable one_ne_zero x
    rw [isOutwardPointing_iff, and_iff_right hx, hcomp_eq, mfderiv_comp x hmd1 hmd2,
      ContinuousLinearMap.comp_apply, WithMetric.mfderiv_ofWithMetric_apply]
    exact (isOutwardPointing_iff.mp hsmul).2
  have hν_orth : ∀ v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (⟨x, hx⟩ : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ)),
      inner ℝ ν (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) → WarpedClosedBall n hρ)
        ⟨x, hx⟩ v) = 0 := by
    intro v
    let bx : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) := ⟨x, hx⟩
    let w := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
      (Subtype.val : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) → WarpedClosedBall n hρ) bx v
    have : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        ((𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ)) :=
      TauCeti.isManifold_boundary (n := n) (k := ∞) (WarpedClosedBall n hρ)
    have hconst : (fun z : ESp n ↦ ‖z‖ ^ 2) ∘ warpedClosedBallVal n hρ ∘ Subtype.val =
        fun (_ : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ)) ↦ (1 : ℝ) := by
      funext y; simp only [Function.comp_apply,
          (mem_boundary_warpedClosedBall_iff hρ y.val).mp y.property,
        one_pow]
    have hinc_md : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) → WarpedClosedBall n hρ) bx :=
      ((TauCeti.isSmoothEmbedding_subtypeVal_boundary (n := n) (k := ∞)
        (WarpedClosedBall n hρ)).contMDiff.mdifferentiable (by simp)) bx
    have hval_md : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, ESp n) (warpedClosedBallVal n hρ) x :=
      (contMDiff_warpedClosedBallVal n hρ (k := 1)).mdifferentiable one_ne_zero x
    have hsq : HasFDerivAt (fun z : ESp n ↦ ‖z‖ ^ 2)
        ((2 : ℝ) • (innerSL ℝ (warpedClosedBallVal n hρ x))) (warpedClosedBallVal n hρ x) := by
      simpa [fderiv_norm_sq_apply, two_smul] using
        ((contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero
          (warpedClosedBallVal n hρ x)).hasFDerivAt
    have hc := TauCeti.mvfderiv_comp_apply_of_differentiableAt
      (g := warpedClosedBallVal n hρ ∘ Subtype.val) (φ := fun z : ESp n ↦ ‖z‖ ^ 2)
      hsq.differentiableAt (hval_md.comp bx hinc_md) v
    rw [hconst, mvfderiv_const, zero_apply] at hc
    dsimp only [Function.comp_apply] at hc
    rw [hsq.fderiv, smul_apply, innerSL_apply_apply, smul_eq_mul,
      mvfderiv_comp_apply bx hval_md hinc_md] at hc
    have horth_E : inner ℝ (warpedClosedBallVal n hρ x)
        (mvfderiv (𝓡∂ (n + 1)) (warpedClosedBallVal n hρ) x w) = 0 := by linarith
    rw [inner_warpedClosedBall_eq, hν_val, real_inner_smul_left, horth_E]; ring
  rw [← eq_unitOutwardNormal_of_isUnitOutwardNormal hx
    ((isUnitOutwardNormal_iff hx ν).mpr ⟨hν_unit, hν_out, hν_orth⟩), hν_val]

/-- On the manifold boundary `∂(WarpedClosedBall n hρ)`, `warpedClosedBallRadialUnit` coincides
with `unitOutwardNormal`. -/
theorem warpedClosedBallRadialUnit_eq_unitOutwardNormal {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) {x : WarpedClosedBall n hρ}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ)) :
    warpedClosedBallRadialUnit n hρ x = unitOutwardNormal hx := by
  apply injective_mvfderiv_warpedClosedBallVal n hρ x
  rw [mvfderiv_warpedClosedBallVal_warpedClosedBallRadialUnit,
    mvfderiv_warpedClosedBallVal_unitOutwardNormal hρ hx,
    (mem_boundary_warpedClosedBall_iff hρ x).mp hx, inv_one, mul_one]

/-- When `ρ(r) = r` on `[0, R]`, the warped metric reduces to `R²` times the Euclidean metric. -/
theorem warpedClosedBallMetric_inner_of_eq_id {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (hid : ∀ r ∈ Icc 0 R, ρ r = r)
    (x : closedBall (0 : ESp n) 1) (v w : TangentSpace (𝓡∂ (n + 1)) x) :
    (warpedClosedBallMetric n hρ).inner x v w =
      R ^ 2 * inner ℝ
        (mvfderiv (𝓡∂ (n + 1)) (Subtype.val : closedBall (0 : ESp n) 1 → ESp n) x v)
        (mvfderiv (𝓡∂ (n + 1)) (Subtype.val : closedBall (0 : ESp n) 1 → ESp n) x w) := by
  rw [warpedClosedBallMetric_inner]
  rcases eq_or_ne (x : ESp n) 0 with hx0 | hx0
  · simp only [hx0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      hρ.phi_zero, one_pow, one_mul, inner_zero_left, add_zero]
  · have hr_pos : 0 < R * ‖(x : ESp n)‖ := mul_pos hρ.radius_pos (norm_pos_iff.mpr hx0)
    have hr_le : R * ‖(x : ESp n)‖ ≤ R :=
      mul_le_of_le_one_right hρ.radius_pos.le (mem_closedBall_zero_iff.mp x.property)
    have hr_eq := hid (R * ‖(x : ESp n)‖) ⟨hr_pos.le, hr_le⟩
    rw [hρ.eq_mul_phi] at hr_eq
    have hphi1 : hρ.phi ((R * ‖(x : ESp n)‖) ^ 2) = 1 :=
      mul_left_cancel₀ hr_pos.ne' (by simpa [mul_one] using hr_eq)
    have hpsi := sq_add_mul_warpedProfileAuxPsi_eq_one hρ.contDiff_phi hρ.phi_zero
      ((R * ‖(x : ESp n)‖) ^ 2)
    rw [hphi1, one_pow] at hpsi
    have hpsi0 : warpedProfileAuxPsi hρ.phi ((R * ‖(x : ESp n)‖) ^ 2) = 0 :=
      (mul_eq_zero.mp (by linarith)).resolve_left (sq_pos_of_pos hr_pos).ne'
    rw [show R ^ 2 * ‖(x : ESp n)‖ ^ 2 = (R * ‖(x : ESp n)‖) ^ 2 by ring, hphi1, hpsi0]
    ring

/-- When `R = 1` and `ρ(r) = r` on `[0, 1]`, `warpedClosedBallMetric n hρ` equals
`flatClosedBallMetric n`. -/
theorem warpedClosedBallMetric_eq_flatClosedBallMetric {n : ℕ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile 1 ρ) (hid : ∀ r ∈ Icc 0 1, ρ r = r) :
    warpedClosedBallMetric n hρ = flatClosedBallMetric n := by
  ext x v w
  rw [warpedClosedBallMetric_inner_of_eq_id hρ hid, one_pow, one_mul, flatClosedBallMetric_inner]
  rfl

/-- Canonical global `RiemannianIsometry` between `WarpedClosedBall n hρ` and `FlatClosedBall n`
when `R = 1` and `ρ(r) = r` on `[0, 1]`. -/
def warpedClosedBallFlatIsometry (n : ℕ) {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile 1 ρ) (hid : ∀ r ∈ Icc 0 1, ρ r = r) :
    RiemannianIsometry (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (WarpedClosedBall n hρ) (FlatClosedBall n) where
  toDiffeomorph :=
    WithMetric.diffeomorphWithMetric (warpedClosedBallMetric n hρ) (flatClosedBallMetric n) ∞
  inner_mfderiv' x v w := by
    let d := WithMetric.diffeomorphWithMetric
      (warpedClosedBallMetric n hρ) (flatClosedBallMetric n) ∞
    have hd_md : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) d x :=
      (d.contMDiff.mdifferentiable (by simp)) x
    have hf_md : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, ESp n) (flatClosedBallVal n) (d x) :=
      ((contMDiff_flatClosedBallVal n (k := 1)).mdifferentiable one_ne_zero) (d x)
    have hcomp_eq : flatClosedBallVal n ∘ d = warpedClosedBallVal n hρ :=
      funext fun y ↦ by
        simp only [d, Function.comp_apply, WithMetric.diffeomorphWithMetric_apply,
          flatClosedBallVal_toWithMetric, warpedClosedBallVal_def]
    have hmv (u : TangentSpace (𝓡∂ (n + 1)) x) :
        mvfderiv (𝓡∂ (n + 1)) (flatClosedBallVal n) (d x)
            (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) d x u) =
          mvfderiv (𝓡∂ (n + 1)) (Subtype.val : closedBall (0 : ESp n) 1 → ESp n)
            x.ofWithMetric u := by
      rw [← mvfderiv_comp_apply x hf_md hd_md, hcomp_eq]
      change mvfderiv (𝓡∂ (n + 1)) (Subtype.val ∘ WithMetric.ofWithMetric) x u = _
      rw [WithMetric.mvfderiv_comp_ofWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply]
    rw [← (isLocalRiemannianIsometry_flatClosedBallVal n).inner_mfderiv (d x)]
    change inner ℝ
        (mvfderiv (𝓡∂ (n + 1)) (flatClosedBallVal n) (d x)
          (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) d x v))
        (mvfderiv (𝓡∂ (n + 1)) (flatClosedBallVal n) (d x)
          (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) d x w)) =
      inner ℝ v w
    rw [hmv v, hmv w, WithMetric.inner_def, warpedClosedBallMetric_inner_of_eq_id hρ hid,
      one_pow, one_mul, WithMetric.mfderiv_ofWithMetric_apply,
      WithMetric.mfderiv_ofWithMetric_apply]

/-- Pointwise evaluation of `warpedClosedBallFlatIsometry`. -/
@[simp]
theorem warpedClosedBallFlatIsometry_apply {n : ℕ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile 1 ρ) (hid : ∀ r ∈ Icc 0 1, ρ r = r)
    (x : WarpedClosedBall n hρ) :
    warpedClosedBallFlatIsometry n hρ hid x =
      WithMetric.toWithMetric (flatClosedBallMetric n) x.ofWithMetric := by
  rw [warpedClosedBallFlatIsometry]
  exact WithMetric.diffeomorphWithMetric_apply _ _ x

/-- Pointwise evaluation of `(warpedClosedBallFlatIsometry n hρ hid).symm`. -/
@[simp]
theorem warpedClosedBallFlatIsometry_symm_apply {n : ℕ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile 1 ρ) (hid : ∀ r ∈ Icc 0 1, ρ r = r)
    (x : FlatClosedBall n) :
    (warpedClosedBallFlatIsometry n hρ hid).symm x =
      WithMetric.toWithMetric (warpedClosedBallMetric n hρ) x.ofWithMetric := by
  apply EquivLike.injective (warpedClosedBallFlatIsometry n hρ hid)
  rw [RiemannianIsometry.apply_symm_apply, warpedClosedBallFlatIsometry_apply,
    WithMetric.ofWithMetric_toWithMetric, WithMetric.toWithMetric_ofWithMetric]

/-- `warpedClosedBallFlatIsometry` preserves the ambient Euclidean coordinate. -/
theorem flatClosedBallVal_warpedClosedBallFlatIsometry {n : ℕ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile 1 ρ) (hid : ∀ r ∈ Icc 0 1, ρ r = r)
    (x : WarpedClosedBall n hρ) :
    flatClosedBallVal n (warpedClosedBallFlatIsometry n hρ hid x) =
      warpedClosedBallVal n hρ x := by
  rw [warpedClosedBallFlatIsometry_apply, flatClosedBallVal_toWithMetric, warpedClosedBallVal_def]

/-- When `R = 1` and `ρ(r) = r` on `[0, 1]`, `warpedClosedBallVal n hρ` is a local Riemannian
isometry into `ℝ^{n+1}`. -/
theorem isLocalRiemannianIsometry_warpedClosedBallVal_of_eq_id {n : ℕ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile 1 ρ) (hid : ∀ r ∈ Icc 0 1, ρ r = r) :
    IsLocalRiemannianIsometry (𝓡∂ (n + 1)) 𝓘(ℝ, ESp n) (warpedClosedBallVal n hρ) := by
  have heq : warpedClosedBallVal n hρ =
      flatClosedBallVal n ∘ warpedClosedBallFlatIsometry n hρ hid :=
    funext fun x ↦ (flatClosedBallVal_warpedClosedBallFlatIsometry hρ hid x).symm
  rw [heq]
  exact (isLocalRiemannianIsometry_flatClosedBallVal n).comp
    (warpedClosedBallFlatIsometry n hρ hid).isLocalRiemannianIsometry

end WarpedMetricAndCarrier

/-! ### Section 4: Polar Local Isometry from `[a, R] ×_ρ S^n` (`0 < a < R`) -/

section PolarLocalIsometry

local notation "ESp " n:arg => EuclideanSpace ℝ (Fin (n + 1))

/-- Positivity of `ρ` on `[a, R]` for `0 < a` under a smooth warped-ball profile. -/
theorem IsSmoothWarpedBallProfile.rho_pos_on_Icc {a R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (ha : 0 < a) :
    ∀ t ∈ Icc a R, 0 < ρ t :=
  fun _ ht ↦ hρ.rho_pos_of_pos ⟨lt_of_lt_of_le ha (Set.mem_Icc.mp ht).1, (Set.mem_Icc.mp ht).2⟩

/-- Canonical polar-coordinate map `[a, R] ×_ρ S^n → WarpedClosedBall n hρ`, sending
`(r, θ) ↦ (r / R) • θ`. -/
def warpedBallPolarMap (a : ℝ) (ha : 0 < a) (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) [Fact (a < R)]
    (p : WithMetric (warpedIntervalSphereMetric a R n ρ hρ.contDiff (hρ.rho_pos_on_Icc ha))) :
    WarpedClosedBall n hρ :=
  WithMetric.toWithMetric (warpedClosedBallMetric n hρ)
    ⟨(flatIccCoord a R p.ofWithMetric.1 / R) • (p.ofWithMetric.2 : ESp n), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        norm_eq_of_mem_sphere p.ofWithMetric.2, mul_one]
      have ht := Set.mem_Icc.mp p.ofWithMetric.1.ofWithMetric.property
      rw [flatIccCoord_def, abs_of_nonneg (div_nonneg (ha.le.trans ht.1) hρ.radius_pos.le)]
      exact (div_le_one hρ.radius_pos).mpr ht.2⟩

/-- Ambient Euclidean coordinate of `warpedBallPolarMap a ha n hρ p`. -/
@[simp]
theorem warpedClosedBallVal_warpedBallPolarMap {a : ℝ} {ha : 0 < a} {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    {hρ : IsSmoothWarpedBallProfile R ρ} [Fact (a < R)]
    (p : WithMetric (warpedIntervalSphereMetric a R n ρ hρ.contDiff (hρ.rho_pos_on_Icc ha))) :
    warpedClosedBallVal n hρ (warpedBallPolarMap a ha n hρ p) =
      (flatIccCoord a R p.ofWithMetric.1 / R) • (p.ofWithMetric.2 : ESp n) := by
  rw [warpedClosedBallVal_def, warpedBallPolarMap, WithMetric.ofWithMetric_toWithMetric]

/-- Geodesic radius of `warpedBallPolarMap a ha n hρ p` equals `flatIccCoord a R p.ofWithMetric.1`.
-/
@[simp]
theorem warpedClosedBallRadius_warpedBallPolarMap {a : ℝ} {ha : 0 < a} {n : ℕ} {R : ℝ}
    {ρ : ℝ → ℝ} {hρ : IsSmoothWarpedBallProfile R ρ} [Fact (a < R)]
    (p : WithMetric (warpedIntervalSphereMetric a R n ρ hρ.contDiff (hρ.rho_pos_on_Icc ha))) :
    warpedClosedBallRadius n hρ (warpedBallPolarMap a ha n hρ p) =
      flatIccCoord a R p.ofWithMetric.1 := by
  have ht := Set.mem_Icc.mp p.ofWithMetric.1.ofWithMetric.property
  rw [warpedClosedBallRadius_def, warpedClosedBallVal_warpedBallPolarMap, norm_smul,
    Real.norm_eq_abs, norm_eq_of_mem_sphere p.ofWithMetric.2, mul_one, flatIccCoord_def,
    abs_of_nonneg (div_nonneg (ha.le.trans ht.1) hρ.radius_pos.le)]
  exact mul_div_cancel₀ _ hρ.radius_pos.ne'

/-- `warpedBallPolarMap` is `C^∞`-smooth as a map of manifolds with corners/boundary. -/
theorem contMDiff_warpedBallPolarMap (a : ℝ) (ha : 0 < a) (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) [Fact (a < R)] :
    ContMDiff ((𝓡∂ 1).prod (𝓡 n)) (𝓡∂ (n + 1)) ∞ (warpedBallPolarMap a ha n hρ) := by
  refine WithMetric.contMDiff_toWithMetric.comp (contMDiff_iff_comp_subtypeVal_closedBall.mpr ?_)
  have hr : ContMDiff ((𝓡∂ 1).prod (𝓡 n)) 𝓘(ℝ) ∞
      (fun p : WithMetric (warpedIntervalSphereMetric a R n ρ hρ.contDiff (hρ.rho_pos_on_Icc ha)) ↦
        flatIccCoord a R p.ofWithMetric.1 / R) :=
    (contMDiff_flatIccCoord.comp (contMDiff_fst.comp WithMetric.contMDiff_ofWithMetric)).div_const R
  have hθ : ContMDiff ((𝓡∂ 1).prod (𝓡 n)) 𝓘(ℝ, ESp n) ∞
      (fun p : WithMetric (warpedIntervalSphereMetric a R n ρ hρ.contDiff (hρ.rho_pos_on_Icc ha)) ↦
        (p.ofWithMetric.2 : ESp n)) :=
    contMDiff_coe_sphere.comp (contMDiff_snd.comp WithMetric.contMDiff_ofWithMetric)
  exact hr.smul hθ

private lemma mvfderiv_polarRaw {a R : ℝ} [Fact (a < R)] (n : ℕ)
    (q : WithMetric (flatIccMetric a R) × Metric.sphere (0 : ESp n) 1)
    (w : TangentSpace ((𝓡∂ 1).prod (𝓡 n)) q) :
    mvfderiv ((𝓡∂ 1).prod (𝓡 n))
        (fun z : WithMetric (flatIccMetric a R) × Metric.sphere (0 : ESp n) 1 ↦
          (flatIccCoord a R z.1 / R) • (z.2 : ESp n)) q w =
      (NormedSpace.fromTangentSpace (flatIccCoord a R q.1)
          (mfderiv (𝓡∂ 1) 𝓘(ℝ) (flatIccCoord a R) q.1 w.1) / R) • (q.2 : ESp n) +
        (flatIccCoord a R q.1 / R) •
          mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : ESp n) 1 → ESp n) q.2 w.2 := by
  have hfc_at := (contMDiff_flatIccCoord (a := a) (b := R) (k := 1)).mdifferentiable
    one_ne_zero q.1
  have hr_at : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ)
      (fun t : WithMetric (flatIccMetric a R) ↦ flatIccCoord a R t * R⁻¹) q.1 :=
    hfc_at.mul mdifferentiableAt_const
  have hθ_at : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ESp n)
      ((↑) : Metric.sphere (0 : ESp n) 1 → ESp n) q.2 :=
    (contMDiff_coe_sphere (m := 1) q.2).mdifferentiableAt one_ne_zero
  have h_eq : (fun z : WithMetric (flatIccMetric a R) × Metric.sphere (0 : ESp n) 1 ↦
        (flatIccCoord a R z.1 / R) • (z.2 : ESp n)) =
      fun z ↦ (((fun t ↦ flatIccCoord a R t * R⁻¹) ∘ Prod.fst) z) •
        ((((↑) : Metric.sphere (0 : ESp n) 1 → ESp n) ∘ Prod.snd) z) := by
    ext z; simp [div_eq_mul_inv]
  have hsmul := DFunLike.congr_fun
    (mvfderiv_fun_smul (hr_at.comp q mdifferentiableAt_fst)
      (hθ_at.comp q mdifferentiableAt_snd)) w
  rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, TauCeti.mvfderiv_comp_snd_apply,
    TauCeti.mvfderiv_comp_fst_apply] at hsmul
  let u₁ : TangentSpace (𝓡∂ 1) q.1 := w.1
  have hdr : mvfderiv (𝓡∂ 1) (fun t ↦ flatIccCoord a R t * R⁻¹) q.1 u₁ =
      NormedSpace.fromTangentSpace (flatIccCoord a R q.1)
        (mfderiv (𝓡∂ 1) 𝓘(ℝ) (flatIccCoord a R) q.1 u₁) / R := by
    have hm := DFunLike.congr_fun (mvfderiv_fun_mul hfc_at (mdifferentiableAt_const (c := R⁻¹))) u₁
    rw [mvfderiv_const, smul_zero, zero_add, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hm
    exact hm.trans (by rw [inv_mul_eq_div]; rfl)
  refine (DFunLike.congr_fun (congrArg (fun f ↦ mvfderiv ((𝓡∂ 1).prod (𝓡 n)) f q) h_eq) w).trans
    (hsmul.trans ?_)
  change _ + mvfderiv (𝓡∂ 1) (fun t ↦ flatIccCoord a R t * R⁻¹) q.1 u₁ • (q.2 : ESp n) = _
  rw [hdr]; dsimp only [Function.comp_apply]; rw [← div_eq_mul_inv]; exact add_comm _ _

/-- Ambient differential formula for `warpedBallPolarMap`: decomposes `mfderiv` into radial and
spherical components via `warpedTangentEquiv`. -/
theorem mvfderiv_warpedClosedBallVal_warpedBallPolarMap (a : ℝ) (ha : 0 < a) (n : ℕ) {R : ℝ}
    {ρ : ℝ → ℝ} (hρ : IsSmoothWarpedBallProfile R ρ) [Fact (a < R)]
    (p : WithMetric (warpedIntervalSphereMetric a R n ρ hρ.contDiff (hρ.rho_pos_on_Icc ha)))
    (V : TangentSpace ((𝓡∂ 1).prod (𝓡 n)) p) :
    mvfderiv (𝓡∂ (n + 1)) (warpedClosedBallVal n hρ) (warpedBallPolarMap a ha n hρ p)
        (mfderiv ((𝓡∂ 1).prod (𝓡 n)) (𝓡∂ (n + 1)) (warpedBallPolarMap a ha n hρ) p V) =
      (NormedSpace.fromTangentSpace (flatIccCoord a R p.ofWithMetric.1)
          (mfderiv (𝓡∂ 1) 𝓘(ℝ) (flatIccCoord a R) p.ofWithMetric.1
            (warpedTangentEquiv p V).1) / R) • (p.ofWithMetric.2 : ESp n) +
        (flatIccCoord a R p.ofWithMetric.1 / R) •
          mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : ESp n) 1 → ESp n)
            p.ofWithMetric.2 (warpedTangentEquiv p V).2 := by
  let F₀ : WithMetric (flatIccMetric a R) × Metric.sphere (0 : ESp n) 1 → ESp n :=
    fun z ↦ (flatIccCoord a R z.1 / R) • (z.2 : ESp n)
  have hval_at := (contMDiff_warpedClosedBallVal n hρ (k := ∞)).mdifferentiable (by simp)
    (warpedBallPolarMap a ha n hρ p)
  have hpol_at := (contMDiff_warpedBallPolarMap a ha n hρ).mdifferentiable (by simp) p
  have hcomp_eq : warpedClosedBallVal n hρ ∘ warpedBallPolarMap a ha n hρ =
      F₀ ∘ WithMetric.ofWithMetric :=
    funext fun z ↦ warpedClosedBallVal_warpedBallPolarMap z
  let w := mfderiv ((𝓡∂ 1).prod (𝓡 n)) ((𝓡∂ 1).prod (𝓡 n)) WithMetric.ofWithMetric p V
  have hw : warpedTangentEquiv p V = w :=
    (warpedTangentEquiv_apply p V).trans (tangentSpaceProdEquiv_apply p.ofWithMetric w)
  refine (mvfderiv_comp_apply p hval_at hpol_at V).symm.trans
    ((hcomp_eq ▸ WithMetric.mvfderiv_comp_ofWithMetric_apply F₀ p V).trans
      ((mvfderiv_polarRaw n p.ofWithMetric w).trans ?_))
  rw [← hw]

private lemma fromTangentSpace_mfderiv_flatIccCoord_mul {a b : ℝ} [Fact (a < b)]
    (x : WithMetric (flatIccMetric a b)) (u v : TangentSpace (𝓡∂ 1) x) :
    NormedSpace.fromTangentSpace (flatIccCoord a b x)
        (mfderiv (𝓡∂ 1) 𝓘(ℝ) (flatIccCoord a b) x u) *
      NormedSpace.fromTangentSpace (flatIccCoord a b x)
        (mfderiv (𝓡∂ 1) 𝓘(ℝ) (flatIccCoord a b) x v) = inner ℝ u v := by
  have hiso := (isLocalRiemannianIsometry_flatIccCoord (a := a) (b := b)).inner_mfderiv x u v
  rwa [inner_tangentSpace_vectorSpace, RCLike.inner_apply, conj_trivial, mul_comm] at hiso

private lemma inner_warpedClosedBall_eq_of {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) {x : WarpedClosedBall n hρ}
    {v w : TangentSpace (𝓡∂ (n + 1)) x} {x₀ v₀ w₀ : ESp n} {s : ℝ}
    (hx : warpedClosedBallVal n hρ x = x₀) (hs : R ^ 2 * ‖x₀‖ ^ 2 = s)
    (hv : mvfderiv (𝓡∂ (n + 1)) (warpedClosedBallVal n hρ) x v = v₀)
    (hw : mvfderiv (𝓡∂ (n + 1)) (warpedClosedBallVal n hρ) x w = w₀) :
    inner ℝ v w = R ^ 2 * (hρ.phi s ^ 2 * inner ℝ v₀ w₀ +
      R ^ 2 * warpedProfileAuxPsi hρ.phi s * inner ℝ x₀ v₀ * inner ℝ x₀ w₀) := by
  rw [inner_warpedClosedBall_eq hρ x v w, hx, hs, hv, hw]

private lemma warped_polar_full_alg {n : ℕ} {θ dθV dθW : ESp n}
    {r R φ ψ ρ_r drV drW drVW dθVW : ℝ} (hR : R ≠ 0) (hθ : ‖θ‖ = 1)
    (hθ_dθV : inner ℝ θ dθV = 0) (hθ_dθW : inner ℝ θ dθW = 0)
    (h_sph : inner ℝ dθV dθW = dθVW) (hdr : drV * drW = drVW)
    (hpsi : φ ^ 2 + r ^ 2 * ψ = 1) (hρ : r * φ = ρ_r) :
    R ^ 2 * (φ ^ 2 * inner ℝ ((drV / R) • θ + (r / R) • dθV) ((drW / R) • θ + (r / R) • dθW) +
      R ^ 2 * ψ * inner ℝ ((r / R) • θ) ((drV / R) • θ + (r / R) • dθV) *
        inner ℝ ((r / R) • θ) ((drW / R) • θ + (r / R) • dθW)) =
      drVW + ρ_r ^ 2 * dθVW := by
  have hθ1 : inner ℝ θ θ = 1 := by rw [real_inner_self_eq_norm_sq, hθ, one_pow]
  have hdθV_θ : inner ℝ dθV θ = 0 := by rw [real_inner_comm, hθ_dθV]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hθ1, hθ_dθV, hθ_dθW, hdθV_θ, h_sph, ← hρ]
  field_simp [hR]; linear_combination drV * drW * hpsi + hdr

private lemma warped_polar_norm_sq {n : ℕ} {θ : ESp n} {r R : ℝ} (hR : R ≠ 0) (hθ : ‖θ‖ = 1) :
    R ^ 2 * ‖(r / R) • θ‖ ^ 2 = r ^ 2 := by
  rw [norm_smul, hθ, mul_one, Real.norm_eq_abs, sq_abs]; field_simp [hR]

private lemma inner_mfderiv_warpedBallPolarMap (a : ℝ) (ha : 0 < a) (n : ℕ)
    {R : ℝ} {ρ : ℝ → ℝ} (hρ : IsSmoothWarpedBallProfile R ρ) [Fact (a < R)]
    (p : WithMetric (warpedIntervalSphereMetric a R n ρ hρ.contDiff (hρ.rho_pos_on_Icc ha)))
    (V W : TangentSpace ((𝓡∂ 1).prod (𝓡 n)) p) :
    inner ℝ
        (mfderiv ((𝓡∂ 1).prod (𝓡 n)) (𝓡∂ (n + 1)) (warpedBallPolarMap a ha n hρ) p V)
        (mfderiv ((𝓡∂ 1).prod (𝓡 n)) (𝓡∂ (n + 1)) (warpedBallPolarMap a ha n hρ) p W) =
      inner ℝ V W :=
  (inner_warpedClosedBall_eq_of hρ
    (warpedClosedBallVal_warpedBallPolarMap p)
    (warped_polar_norm_sq hρ.radius_pos.ne' (norm_eq_of_mem_sphere p.ofWithMetric.2))
    (mvfderiv_warpedClosedBallVal_warpedBallPolarMap a ha n hρ p V)
    (mvfderiv_warpedClosedBallVal_warpedBallPolarMap a ha n hρ p W)).trans
    ((warped_polar_full_alg hρ.radius_pos.ne'
      (norm_eq_of_mem_sphere p.ofWithMetric.2)
      (inner_coe_mvfderiv_subtypeVal_sphere p.ofWithMetric.2 _)
      (inner_coe_mvfderiv_subtypeVal_sphere p.ofWithMetric.2 _)
      (inner_tangentSpace_sphere p.ofWithMetric.2 _ _).symm
      (fromTangentSpace_mfderiv_flatIccCoord_mul p.ofWithMetric.1 _ _)
      (sq_add_mul_warpedProfileAuxPsi_eq_one hρ.contDiff_phi hρ.phi_zero _)
      (hρ.eq_mul_phi _).symm).trans (inner_warpedIntervalSphere_eq p V W).symm)

/-- For every `0 < a < R`, the polar coordinate map `warpedBallPolarMap a ha n hρ` from the warped
annulus `[a, R] ×_ρ S^n` into `WarpedClosedBall n hρ` is a local Riemannian isometry. -/
theorem isLocalRiemannianIsometry_warpedBallPolarMap (a : ℝ) (ha : 0 < a) (n : ℕ)
    {R : ℝ} {ρ : ℝ → ℝ} (hρ : IsSmoothWarpedBallProfile R ρ) [Fact (a < R)] :
    IsLocalRiemannianIsometry ((𝓡∂ 1).prod (𝓡 n)) (𝓡∂ (n + 1))
      (warpedBallPolarMap a ha n hρ) where
  contMDiff := contMDiff_warpedBallPolarMap a ha n hρ
  inner_mfderiv p V W := inner_mfderiv_warpedBallPolarMap a ha n hρ p V W
  isInvertible_mfderiv p := by
    have hinj : Function.Injective
        (mfderiv ((𝓡∂ 1).prod (𝓡 n)) (𝓡∂ (n + 1)) (warpedBallPolarMap a ha n hρ) p) := by
      intro V W hVW
      have hsq : ‖V - W‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, ← inner_mfderiv_warpedBallPolarMap a ha n hρ p,
          map_sub, hVW, sub_self, inner_zero_left]
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    have hfin : Module.finrank ℝ (TangentSpace ((𝓡∂ 1).prod (𝓡 n)) p) =
        Module.finrank ℝ (TangentSpace (𝓡∂ (n + 1)) (warpedBallPolarMap a ha n hρ p)) := by
      change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin n)) =
        Module.finrank ℝ (ESp n)
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
        finrank_euclideanSpace_fin]; ring
    let e := LinearEquiv.ofBijective
      (mfderiv ((𝓡∂ 1).prod (𝓡 n)) (𝓡∂ (n + 1)) (warpedBallPolarMap a ha n hρ) p).toLinearMap
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
    refine ⟨{ toLinearEquiv := e
              continuous_toFun := e.toLinearMap.continuous_of_finiteDimensional
              continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }, ?_⟩
    ext v; rfl

end PolarLocalIsometry

end TauCeti.Manifold

end
