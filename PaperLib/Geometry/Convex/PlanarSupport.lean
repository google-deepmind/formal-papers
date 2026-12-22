module

public import PaperLib.Geometry.Convex.Polar
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Planar Support Functions, Boundary Reconstruction, and 2D Polar Differential Duality

This module develops the differential geometry of planar convex bodies in
`EuclideanSpace ℝ (Fin 2)` from $C^2$ strictly positive $2\pi$-periodic support functions,
building on `PaperLib.Geometry.Convex.SupportFunction` and `PaperLib.Geometry.Convex.Polar`:

- **Planar unit frame**: the unit radial and tangent vectors `ConvexBody.planarUnitVec` and
  `ConvexBody.planarTangentVec`, with exact coordinate, norm, inner-product, periodicity, and
  derivative APIs.
- **Boundary curve and convex body reconstruction**: given a $2\pi$-periodic $C^2$ function
  $u \colon \mathbb{R} \to \mathbb{R}$ satisfying $u > 0$ and $u'' + u > 0$
  (`ConvexBody.IsPlanarSupportFun`), the support curve
  $x(\theta) = u(\theta) e(\theta) + u'(\theta) e'(\theta)$ (`ConvexBody.planarSupportCurve`)
  satisfies the global supporting-halfspace inequality
  $\langle x(\theta), e(\eta) \rangle \le u(\eta)$ and traces the boundary of the reconstructed
  origin-interior convex body `ConvexBody.planarSupportBody u hu`, whose inner support function on
  the unit circle recovers $u$ identically (`ConvexBody.innerSupportFun_planarSupportBody`).
- **Polar support function and exact 2D polar differential duality**: the polar support function
  `ConvexBody.polarSupportFun u hu` (the inner support function of the polar body
  $(K_u)^\circ$ evaluated on the unit circle) satisfies the half-circle supremum formula
  $u^\circ(\eta) = \sup_{\theta \in [\eta - \pi/2, \eta + \pi/2]} \cos(\theta - \eta) / u(\theta)$
  via `ConvexBody.gauge_eq_innerSupportFun_polarBody`. Under the strictly increasing
  orientation-preserving Gauss/polar angle bijection
  $\Phi_u(\theta) = \theta + \arctan(u'(\theta) / u(\theta))$ (`ConvexBody.polarAngleMap`), we
  establish the exact value, first-derivative, $C^2$ closure (`IsPlanarSupportFun`), and
  curvature-product identity
  $(u''(\theta) + u(\theta))((u^\circ)''(\Phi_u(\theta)) + u^\circ(\Phi_u(\theta))) =
  (u(\theta)^3 u^\circ(\Phi_u(\theta))^3)^{-1}$.
- **Non-vacuity witnesses**: positive constant (unit circle) and non-constant (shifted circle)
  witnesses together with a degenerate-circle negative witness.

## Main declarations

- `ConvexBody.planarUnitVec`, `ConvexBody.planarTangentVec`: planar unit radial and tangent frame.
- `ConvexBody.planarSupportCurve`, `ConvexBody.IsPlanarSupportFun`,
  `ConvexBody.planarSupportBody`: planar support curve, $C^2$ support-function predicate, and
  reconstructed origin-interior convex body.
- `ConvexBody.inner_planarSupportCurve_le`, `ConvexBody.zero_mem_interior_planarSupportBody`,
  `ConvexBody.planarSupportCurve_mem_planarSupportBody`,
  `ConvexBody.innerSupportFun_planarSupportBody`: supporting-halfspace inequality and exact
  support-function recovery.
- `ConvexBody.polarSupportFun`, `ConvexBody.polarSupportFun_eq_sSup`, `ConvexBody.polarAngleMap`,
  `ConvexBody.hasDerivAt_polarAngleMap`, `ConvexBody.strictMono_polarAngleMap`,
  `ConvexBody.bijective_polarAngleMap`, `ConvexBody.polarSupportFun_polarAngleMap`,
  `ConvexBody.hasDerivAt_polarSupportFun_polarAngleMap`, `ConvexBody.deriv_polarSupportFun_div`,
  `ConvexBody.isPlanarSupportFun_polarSupportFun`, `ConvexBody.polarSupportFun_second_deriv_mul`:
  exact 2D polar differential duality.
- `ConvexBody.isPlanarSupportFun_const_one`, `ConvexBody.polarSupportFun_const_one`,
  `ConvexBody.isPlanarSupportFun_shiftedCircle`,
  `ConvexBody.not_isPlanarSupportFun_degenerateCircle`: non-vacuity and sharpness witnesses.

## References

* Kwok-Kun Kwong, *A unified approach to higher order discrete and smooth isoperimetric
  inequalities*, arXiv:2111.13352 (2021) (source licensed under CC BY 4.0).
-/

public section

open Set Real
open scoped Pointwise RealInnerProductSpace Topology

namespace ConvexBody

/-! ### Planar unit frame -/

/-- The planar unit radial vector $e(\theta) = (\cos \theta, \sin \theta) \in \mathbb{R}^2$. -/
noncomputable def planarUnitVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos θ, Real.sin θ]

/-- Definitional unfolding of `ConvexBody.planarUnitVec`. -/
theorem planarUnitVec_def (θ : ℝ) :
    planarUnitVec θ = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos θ, Real.sin θ] := (rfl)

/-- The planar unit tangent vector $e'(\theta) = (-\sin \theta, \cos \theta) \in \mathbb{R}^2$. -/
noncomputable def planarTangentVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-Real.sin θ, Real.cos θ]

/-- Definitional unfolding of `ConvexBody.planarTangentVec`. -/
theorem planarTangentVec_def (θ : ℝ) :
    planarTangentVec θ = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-Real.sin θ, Real.cos θ] := (rfl)

/-- First coordinate of `planarUnitVec θ`. -/
@[simp, grind =]
theorem planarUnitVec_zero_coord (θ : ℝ) : planarUnitVec θ 0 = Real.cos θ := by
  rw [planarUnitVec_def]; rfl

/-- Second coordinate of `planarUnitVec θ`. -/
@[simp, grind =]
theorem planarUnitVec_one_coord (θ : ℝ) : planarUnitVec θ 1 = Real.sin θ := by
  rw [planarUnitVec_def]; rfl

/-- First coordinate of `planarTangentVec θ`. -/
@[simp, grind =]
theorem planarTangentVec_zero_coord (θ : ℝ) : planarTangentVec θ 0 = -Real.sin θ := by
  rw [planarTangentVec_def]; rfl

/-- Second coordinate of `planarTangentVec θ`. -/
@[simp, grind =]
theorem planarTangentVec_one_coord (θ : ℝ) : planarTangentVec θ 1 = Real.cos θ := by
  rw [planarTangentVec_def]; rfl

private lemma inner_euclideanFinTwo (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_euclideanFinTwo (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euclideanFinTwo]; ring

/-- The radial vector `planarUnitVec θ` has Euclidean norm `1`. -/
@[simp, grind =]
theorem norm_planarUnitVec (θ : ℝ) : ‖planarUnitVec θ‖ = 1 := by
  have hsq : ‖planarUnitVec θ‖ ^ 2 = 1 := by
    rw [norm_sq_euclideanFinTwo, planarUnitVec_zero_coord, planarUnitVec_one_coord,
      Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (planarUnitVec θ)]

/-- The tangent vector `planarTangentVec θ` has Euclidean norm `1`. -/
@[simp, grind =]
theorem norm_planarTangentVec (θ : ℝ) : ‖planarTangentVec θ‖ = 1 := by
  have hsq : ‖planarTangentVec θ‖ ^ 2 = 1 := by
    rw [norm_sq_euclideanFinTwo, planarTangentVec_zero_coord, planarTangentVec_one_coord, neg_sq,
      Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (planarTangentVec θ)]

/-- The radial and tangent vectors at the same angle are orthogonal. -/
@[simp, grind =]
theorem inner_planarUnitVec_planarTangentVec (θ : ℝ) :
    inner ℝ (planarUnitVec θ) (planarTangentVec θ) = 0 := by
  rw [inner_euclideanFinTwo]
  simp only [planarUnitVec_zero_coord, planarUnitVec_one_coord, planarTangentVec_zero_coord,
    planarTangentVec_one_coord]
  ring

/-- Inner product of two radial unit vectors:
$\langle e(\theta), e(\eta) \rangle = \cos(\theta - \eta)$. -/
@[simp, grind =]
theorem inner_planarUnitVec_planarUnitVec (θ η : ℝ) :
    inner ℝ (planarUnitVec θ) (planarUnitVec η) = Real.cos (θ - η) := by
  rw [inner_euclideanFinTwo, Real.cos_sub]
  simp only [planarUnitVec_zero_coord, planarUnitVec_one_coord]

/-- Inner product of a tangent vector with a radial vector:
$\langle e'(\theta), e(\eta) \rangle = \sin(\eta - \theta)$. -/
@[simp, grind =]
theorem inner_planarTangentVec_planarUnitVec (θ η : ℝ) :
    inner ℝ (planarTangentVec θ) (planarUnitVec η) = Real.sin (η - θ) := by
  rw [inner_euclideanFinTwo, Real.sin_sub]
  simp only [planarTangentVec_zero_coord, planarTangentVec_one_coord, planarUnitVec_zero_coord,
    planarUnitVec_one_coord]
  ring

/-- Inner product of two tangent unit vectors:
$\langle e'(\theta), e'(\eta) \rangle = \cos(\theta - \eta)$. -/
@[simp, grind =]
theorem inner_planarTangentVec_planarTangentVec (θ η : ℝ) :
    inner ℝ (planarTangentVec θ) (planarTangentVec η) = Real.cos (θ - η) := by
  rw [inner_euclideanFinTwo, Real.cos_sub]
  simp only [planarTangentVec_zero_coord, planarTangentVec_one_coord]
  ring

/-- The planar radial frame is $2\pi$-periodic. -/
theorem planarUnitVec_periodic : Function.Periodic planarUnitVec (2 * Real.pi) := fun θ ↦ by
  ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The planar tangent frame is $2\pi$-periodic. -/
theorem planarTangentVec_periodic : Function.Periodic planarTangentVec (2 * Real.pi) := fun θ ↦ by
  ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Evaluation of `planarUnitVec (θ + 2 * π)`. -/
@[simp, grind =]
theorem planarUnitVec_add_two_pi (θ : ℝ) :
    planarUnitVec (θ + 2 * Real.pi) = planarUnitVec θ :=
  planarUnitVec_periodic θ

/-- Evaluation of `planarTangentVec (θ + 2 * π)`. -/
@[simp, grind =]
theorem planarTangentVec_add_two_pi (θ : ℝ) :
    planarTangentVec (θ + 2 * Real.pi) = planarTangentVec θ :=
  planarTangentVec_periodic θ

/-- The derivative of `planarUnitVec` at $\theta$ is `planarTangentVec θ`. -/
theorem hasDerivAt_planarUnitVec (θ : ℝ) :
    HasDerivAt planarUnitVec (planarTangentVec θ) θ := by
  have hpi : HasDerivAt (fun t : ℝ ↦ (![Real.cos t, Real.sin t] : Fin 2 → ℝ))
      (![-Real.sin θ, Real.cos θ] : Fin 2 → ℝ) θ := hasDerivAt_pi.mpr fun i ↦ by
    fin_cases i
    · simpa using Real.hasDerivAt_cos θ
    · simpa using Real.hasDerivAt_sin θ
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    θ hpi

/-- The derivative of `planarTangentVec` at $\theta$ is `-planarUnitVec θ`. -/
theorem hasDerivAt_planarTangentVec (θ : ℝ) :
    HasDerivAt planarTangentVec (-planarUnitVec θ) θ := by
  have hpi : HasDerivAt (fun t : ℝ ↦ (![-Real.sin t, Real.cos t] : Fin 2 → ℝ))
      (![-Real.cos θ, -Real.sin θ] : Fin 2 → ℝ) θ := hasDerivAt_pi.mpr fun i ↦ by
    fin_cases i
    · exact (Real.hasDerivAt_sin θ).neg
    · simpa using Real.hasDerivAt_cos θ
  have h := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    θ hpi
  have hval : (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
      (![-Real.cos θ, -Real.sin θ] : Fin 2 → ℝ) = -planarUnitVec θ := by
    ext i; fin_cases i <;> simp
  rwa [hval] at h

private lemma exists_planarUnitVec_of_norm_eq_one {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) :
    ∃ θ : ℝ, planarUnitVec θ = v := by
  have hsq : v 0 ^ 2 + v 1 ^ 2 = 1 := by rw [← norm_sq_euclideanFinTwo, hv, one_pow]
  set z : ℂ := ⟨v 0, v 1⟩
  have hznorm : ‖z‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; change √(v 0 ^ 2 + v 1 ^ 2) = 1; rw [hsq, Real.sqrt_one]
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hznorm; norm_num at hznorm
  refine ⟨z.arg, ?_⟩
  ext i; fin_cases i
  · change planarUnitVec z.arg 0 = v 0
    rw [planarUnitVec_zero_coord, Complex.cos_arg hz_ne, hznorm, div_one]
  · change planarUnitVec z.arg 1 = v 1
    rw [planarUnitVec_one_coord, Complex.sin_arg, hznorm, div_one]

/-! ### Boundary curve and convex body reconstruction -/

/-- The support-function boundary curve
$x_u(\theta) = u(\theta) e(\theta) + u'(\theta) e'(\theta)$ in $\mathbb{R}^2$. -/
noncomputable def planarSupportCurve (u : ℝ → ℝ) (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  u θ • planarUnitVec θ + deriv u θ • planarTangentVec θ

/-- Definitional unfolding of `ConvexBody.planarSupportCurve`. -/
theorem planarSupportCurve_def (u : ℝ → ℝ) (θ : ℝ) :
    planarSupportCurve u θ = u θ • planarUnitVec θ + deriv u θ • planarTangentVec θ := (rfl)

/-- Squared Euclidean norm of the support curve:
$\|x_u(\theta)\|^2 = u(\theta)^2 + u'(\theta)^2$. -/
theorem norm_sq_planarSupportCurve (u : ℝ → ℝ) (θ : ℝ) :
    ‖planarSupportCurve u θ‖ ^ 2 = u θ ^ 2 + deriv u θ ^ 2 := by
  rw [planarSupportCurve_def, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    norm_planarUnitVec, norm_planarTangentVec, inner_planarUnitVec_planarTangentVec,
    inner_planarTangentVec_planarUnitVec, sub_self, Real.sin_zero]
  ring

/-- Projection of the support curve onto the radial direction recovers $u(\theta)$:
$\langle x_u(\theta), e(\theta) \rangle = u(\theta)$. -/
@[simp, grind =]
theorem inner_planarSupportCurve_planarUnitVec (u : ℝ → ℝ) (θ : ℝ) :
    inner ℝ (planarSupportCurve u θ) (planarUnitVec θ) = u θ := by
  rw [planarSupportCurve_def, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_planarUnitVec_planarUnitVec, inner_planarTangentVec_planarUnitVec, sub_self,
    Real.cos_zero, Real.sin_zero]
  ring

/-- Derivative of the planar support curve for a $C^2$ function $u$:
$x_u'(\theta) = (u''(\theta) + u(\theta)) e'(\theta)$. -/
theorem hasDerivAt_planarSupportCurve {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (θ : ℝ) :
    HasDerivAt (planarSupportCurve u)
      ((deriv (deriv u) θ + u θ) • planarTangentVec θ) θ := by
  have hu1 : HasDerivAt u (deriv u θ) θ :=
    (hu.differentiable (by norm_num) θ).hasDerivAt
  have hu2 : HasDerivAt (deriv u) (deriv (deriv u) θ) θ :=
    (hu.differentiable_deriv_two θ).hasDerivAt
  have h1 := hu1.smul (hasDerivAt_planarUnitVec θ)
  have h2 := hu2.smul (hasDerivAt_planarTangentVec θ)
  have hsum := h1.add h2
  have hval : u θ • planarTangentVec θ + deriv u θ • planarUnitVec θ +
      (deriv u θ • -planarUnitVec θ + deriv (deriv u) θ • planarTangentVec θ) =
      (deriv (deriv u) θ + u θ) • planarTangentVec θ := by
    rw [smul_neg, add_smul]
    abel
  rw [hval] at hsum
  exact hsum

/-- A $2\pi$-periodic $C^2$ function $u \colon \mathbb{R} \to \mathbb{R}$ is a strictly positive
planar support function if $u(\theta) > 0$ and $u''(\theta) + u(\theta) > 0$ for every
$\theta \in \mathbb{R}$. -/
def IsPlanarSupportFun (u : ℝ → ℝ) : Prop :=
  (∀ θ, 0 < u θ) ∧ Function.Periodic u (2 * Real.pi) ∧ ContDiff ℝ 2 u ∧
    ∀ θ, 0 < deriv (deriv u) θ + u θ

/-- Definitional unfolding of `ConvexBody.IsPlanarSupportFun`. -/
theorem isPlanarSupportFun_def (u : ℝ → ℝ) :
    IsPlanarSupportFun u = ((∀ θ, 0 < u θ) ∧ Function.Periodic u (2 * Real.pi) ∧
      ContDiff ℝ 2 u ∧ ∀ θ, 0 < deriv (deriv u) θ + u θ) := (rfl)

private lemma periodic_deriv {f : ℝ → ℝ} {T : ℝ} (hf : Function.Periodic f T) :
    Function.Periodic (deriv f) T := by
  intro x
  have hfun : (fun t ↦ f (t + T)) = f := funext hf
  have hshift : deriv (fun t ↦ f (t + T)) x = deriv f (x + T) := by
    simpa using deriv_comp_add_const f T x
  rw [← hshift, hfun]

private lemma periodic_planarSupportCurve {u : ℝ → ℝ} (hu : Function.Periodic u (2 * Real.pi)) :
    Function.Periodic (planarSupportCurve u) (2 * Real.pi) := by
  intro θ
  rw [planarSupportCurve_def, planarSupportCurve_def, hu θ, periodic_deriv hu θ,
    planarUnitVec_add_two_pi, planarTangentVec_add_two_pi]

private lemma exists_shift_two_pi (a θ : ℝ) :
    ∃ k : ℤ, θ - k * (2 * Real.pi) ∈ Icc a (a + 2 * Real.pi) := by
  refine ⟨⌊(θ - a) / (2 * Real.pi)⌋, ?_, ?_⟩
  · have hle := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le ((θ - a) / (2 * Real.pi)))
    linarith
  · have hlt := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one ((θ - a) / (2 * Real.pi)))
    linarith

private lemma periodic_shift_eq {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi))
    (k : ℤ) (θ : ℝ) : f θ = f (θ - k * (2 * Real.pi)) := by
  rw [show θ = (θ - k * (2 * Real.pi)) + k * (2 * Real.pi) by ring]
  simpa [mul_comm] using hf.int_mul k (θ - k * (2 * Real.pi))

/-- Supporting-halfspace inequality: for every $C^2$ strictly positive planar support function $u$
and all $\theta, \eta \in \mathbb{R}$, $\langle x_u(\theta), e(\eta) \rangle \le u(\eta)$. -/
theorem inner_planarSupportCurve_le {u : ℝ → ℝ} (hu : IsPlanarSupportFun u) (θ η : ℝ) :
    inner ℝ (planarSupportCurve u θ) (planarUnitVec η) ≤ u η := by
  rcases hu with ⟨_, hper, hc2, hcurv⟩
  set h : ℝ → ℝ := fun s ↦ inner ℝ (planarSupportCurve u s) (planarUnitVec η)
  have hh_deriv : ∀ s, HasDerivAt h ((deriv (deriv u) s + u s) * Real.sin (η - s)) s := by
    intro s
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (planarUnitVec η)
    have hd := L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_planarSupportCurve hc2 s)
    have hL : ∀ v : EuclideanSpace ℝ (Fin 2), L v = inner ℝ v (planarUnitVec η) := fun v ↦ by
      simp [L, InnerProductSpace.toDual_apply_apply, real_inner_comm]
    simpa [h, Function.comp_def, hL, real_inner_smul_left,
      inner_planarTangentVec_planarUnitVec] using hd
  have hh_cont : Continuous h := continuous_iff_continuousAt.mpr fun s ↦ (hh_deriv s).continuousAt
  have hh_mono : MonotoneOn h (Icc (η - Real.pi) η) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hh_cont.continuousOn
      (fun s _ ↦ (hh_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [(hh_deriv s).deriv]
    exact mul_nonneg (hcurv s).le (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hs.2])
      (by linarith [hs.1]))
  have hh_anti : AntitoneOn h (Icc η (η + Real.pi)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hh_cont.continuousOn
      (fun s _ ↦ (hh_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [(hh_deriv s).deriv]
    have hsin : Real.sin (η - s) ≤ 0 := by
      rw [show η - s = -(s - η) by ring, Real.sin_neg]
      linarith [Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ s - η by linarith [hs.1])
        (show s - η ≤ Real.pi by linarith [hs.2])]
    exact mul_nonpos_of_nonneg_of_nonpos (hcurv s).le hsin
  have hh_per : Function.Periodic h (2 * Real.pi) := fun s ↦ by
    simp only [h, periodic_planarSupportCurve hper s]
  obtain ⟨k, hs_lo, hs_hi⟩ := exists_shift_two_pi (η - Real.pi) θ
  set s : ℝ := θ - k * (2 * Real.pi)
  have hη : h η = u η := inner_planarSupportCurve_planarUnitVec u η
  rw [show inner ℝ (planarSupportCurve u θ) (planarUnitVec η) = h θ from rfl,
    periodic_shift_eq hh_per k θ, ← hη]
  rcases le_total s η with hs_le | hs_ge
  · exact hh_mono ⟨hs_lo, hs_le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hs_le
  · exact hh_anti ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hs_ge, by linarith⟩ hs_ge

private lemma planarSupportBody_props {u : ℝ → ℝ} (hu : IsPlanarSupportFun u) :
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ θ, inner ℝ x (planarUnitVec θ) ≤ u θ}
    Convex ℝ S ∧ IsCompact S ∧ S.Nonempty ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior S := by
  intro S
  rcases hu with ⟨hpos, hper, hc2, _⟩
  have hS_conv : Convex ℝ S := fun x hx y hy a b ha hb hab θ ↦ by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    calc a * inner ℝ x (planarUnitVec θ) + b * inner ℝ y (planarUnitVec θ)
        ≤ a * u θ + b * u θ := add_le_add (mul_le_mul_of_nonneg_left (hx θ) ha)
          (mul_le_mul_of_nonneg_left (hy θ) hb)
      _ = (a + b) * u θ := by ring
      _ = u θ := by rw [hab, one_mul]
  have hS_cl : IsClosed S := by
    have heq : S =
        ⋂ θ : ℝ, {x : EuclideanSpace ℝ (Fin 2) | inner ℝ x (planarUnitVec θ) ≤ u θ} := by
      ext x; simp [S]
    rw [heq]
    exact isClosed_iInter fun θ ↦
      isClosed_le (continuous_id.inner continuous_const) continuous_const
  have hIcc_ne : (Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, le_rfl, Real.two_pi_pos.le⟩
  obtain ⟨θ_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hc2.continuous.continuousOn
  obtain ⟨θ_min, _, hmin⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hc2.continuous.continuousOn
  have hbound_above : ∀ θ, u θ ≤ u θ_max := fun θ ↦ by
    obtain ⟨k, hs⟩ := exists_shift_two_pi 0 θ
    rw [zero_add] at hs
    exact (periodic_shift_eq hper k θ).symm ▸ hmax hs
  have hbound_below : ∀ θ, u θ_min ≤ u θ := fun θ ↦ by
    obtain ⟨k, hs⟩ := exists_shift_two_pi 0 θ
    rw [zero_add] at hs
    exact (periodic_shift_eq hper k θ).symm ▸ hmin hs
  have hS_sub : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (u θ_max) := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    by_cases hx0 : x = 0
    · simp [hx0, (hpos θ_max).le]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hvn : ‖‖x‖⁻¹ • x‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le), inv_mul_cancel₀ hxn.ne']
      obtain ⟨θ, hθ⟩ := exists_planarUnitVec_of_norm_eq_one hvn
      have hxv := hx θ
      rw [hθ, real_inner_smul_right, real_inner_self_eq_norm_sq,
        show ‖x‖⁻¹ * ‖x‖ ^ 2 = ‖x‖ by field_simp [hxn.ne']] at hxv
      exact hxv.trans (hbound_above θ)
  have hball_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (u θ_min) ⊆ S := by
    intro x hx θ
    rw [mem_closedBall_zero_iff] at hx
    calc inner ℝ x (planarUnitVec θ) ≤ ‖x‖ * ‖planarUnitVec θ‖ := real_inner_le_norm _ _
      _ = ‖x‖ := by rw [norm_planarUnitVec, mul_one]
      _ ≤ u θ_min := hx
      _ ≤ u θ := hbound_below θ
  have h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior S :=
    interior_mono hball_sub
      (mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 (hpos θ_min)))
  exact ⟨hS_conv, (isCompact_closedBall 0 (u θ_max)).of_isClosed_subset hS_cl hS_sub,
    ⟨0, interior_subset h0_int⟩, h0_int⟩

/-- The planar convex body reconstructed from a $C^2$ strictly positive support function $u$:
$K_u = \{ x \in \mathbb{R}^2 \mid \forall \theta \in \mathbb{R},\;
\langle x, e(\theta) \rangle \le u(\theta) \}$. -/
noncomputable def planarSupportBody (u : ℝ → ℝ) (hu : IsPlanarSupportFun u) :
    ConvexBody (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x | ∀ θ, inner ℝ x (planarUnitVec θ) ≤ u θ}
  convex' := (planarSupportBody_props hu).1
  isCompact' := (planarSupportBody_props hu).2.1
  nonempty' := (planarSupportBody_props hu).2.2.1

/-- Underlying carrier of `planarSupportBody u hu`. -/
@[simp, grind =]
theorem coe_planarSupportBody (u : ℝ → ℝ) (hu : IsPlanarSupportFun u) :
    (planarSupportBody u hu : Set (EuclideanSpace ℝ (Fin 2))) =
      {x | ∀ θ, inner ℝ x (planarUnitVec θ) ≤ u θ} := (rfl)

/-- Membership criterion for `planarSupportBody u hu`. -/
@[simp, grind =]
theorem mem_planarSupportBody {u : ℝ → ℝ} {hu : IsPlanarSupportFun u}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarSupportBody u hu ↔ ∀ θ, inner ℝ x (planarUnitVec θ) ≤ u θ := Iff.rfl

/-- The origin belongs to the interior of `planarSupportBody u hu`. -/
theorem zero_mem_interior_planarSupportBody (u : ℝ → ℝ) (hu : IsPlanarSupportFun u) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
      interior (planarSupportBody u hu : Set (EuclideanSpace ℝ (Fin 2))) :=
  (planarSupportBody_props hu).2.2.2

/-- Every boundary curve point `planarSupportCurve u θ` lies in `planarSupportBody u hu`. -/
theorem planarSupportCurve_mem_planarSupportBody {u : ℝ → ℝ} (hu : IsPlanarSupportFun u) (θ : ℝ) :
    planarSupportCurve u θ ∈ (planarSupportBody u hu : Set (EuclideanSpace ℝ (Fin 2))) :=
  fun η ↦ inner_planarSupportCurve_le hu θ η

/-- The inner support function of `planarSupportBody u hu` at `planarUnitVec θ` recovers `u θ`. -/
@[simp, grind =]
theorem innerSupportFun_planarSupportBody (u : ℝ → ℝ) (hu : IsPlanarSupportFun u) (θ : ℝ) :
    (planarSupportBody u hu).innerSupportFun (planarUnitVec θ) = u θ :=
  le_antisymm ((planarSupportBody u hu).innerSupportFun_le_iff.mpr fun _ hx ↦ hx θ)
    (by
      calc u θ = inner ℝ (planarSupportCurve u θ) (planarUnitVec θ) :=
            (inner_planarSupportCurve_planarUnitVec u θ).symm
        _ ≤ (planarSupportBody u hu).innerSupportFun (planarUnitVec θ) :=
            (planarSupportBody u hu).inner_le_innerSupportFun (planarUnitVec θ)
              (planarSupportCurve_mem_planarSupportBody hu θ))

/-! ### Polar support function and exact 2D polar differential duality -/

/-- The polar support function $u^\circ(\eta) = H_{(K_u)^\circ}(e(\eta))$ associated to a $C^2$
strictly positive planar support function $u$. -/
noncomputable def polarSupportFun (u : ℝ → ℝ) (hu : IsPlanarSupportFun u) (η : ℝ) : ℝ :=
  ((planarSupportBody u hu).polarBody
    (zero_mem_interior_planarSupportBody u hu)).innerSupportFun (planarUnitVec η)

/-- Definitional unfolding of `ConvexBody.polarSupportFun`. -/
theorem polarSupportFun_def (u : ℝ → ℝ) (hu : IsPlanarSupportFun u) (η : ℝ) :
    polarSupportFun u hu η =
      ((planarSupportBody u hu).polarBody
        (zero_mem_interior_planarSupportBody u hu)).innerSupportFun (planarUnitVec η) := (rfl)

/-- Half-circle supremum formula for the polar support function:
$u^\circ(\eta) = \sup_{\theta \in [\eta - \pi/2, \eta + \pi/2]} \cos(\theta - \eta) / u(\theta)$. -/
theorem polarSupportFun_eq_sSup (u : ℝ → ℝ) (hu : IsPlanarSupportFun u) (η : ℝ) :
    polarSupportFun u hu η =
      sSup ((fun θ ↦ Real.cos (θ - η) / u θ) '' Icc (η - Real.pi / 2) (η + Real.pi / 2)) := by
  rw [polarSupportFun_def, ← gauge_eq_innerSupportFun_polarBody]
  set K := planarSupportBody u hu
  have h0K : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))) :=
    zero_mem_interior_planarSupportBody u hu
  set S : Set ℝ := (fun θ ↦ Real.cos (θ - η) / u θ) '' Icc (η - Real.pi / 2) (η + Real.pi / 2)
  have hη_mem : η ∈ Icc (η - Real.pi / 2) (η + Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcont_q : Continuous (fun θ ↦ Real.cos (θ - η) / u θ) :=
    (Real.continuous_cos.comp (continuous_id.sub continuous_const)).div hu.2.2.1.continuous
      fun θ ↦ (hu.1 θ).ne'
  have hS_ne : S.Nonempty := ⟨_, η, hη_mem, rfl⟩
  have hS_bdd : BddAbove S := (isCompact_Icc.image hcont_q).bddAbove
  have hS_nonneg : 0 ≤ sSup S :=
    (show 0 ≤ Real.cos (η - η) / u η by
      rw [sub_self, Real.cos_zero]; exact div_nonneg zero_le_one (hu.1 η).le).trans
      (le_csSup hS_bdd ⟨η, hη_mem, rfl⟩)
  have hgauge_nonneg : 0 ≤ gauge (K : Set (EuclideanSpace ℝ (Fin 2))) (planarUnitVec η) :=
    gauge_nonneg _
  have hiff : ∀ t : ℝ, 0 < t →
      (gauge (K : Set (EuclideanSpace ℝ (Fin 2))) (planarUnitVec η) ≤ t ↔ sSup S ≤ t) := by
    intro t ht
    rw [ConvexBody.gauge_le_iff_mem_smul h0K ht, mem_smul_set_iff_inv_smul_mem₀ ht.ne',
      coe_planarSupportBody]
    change (∀ θ, inner ℝ (t⁻¹ • planarUnitVec η) (planarUnitVec θ) ≤ u θ) ↔ sSup S ≤ t
    have hstep : ∀ θ, inner ℝ (t⁻¹ • planarUnitVec η) (planarUnitVec θ) ≤ u θ ↔
        Real.cos (θ - η) / u θ ≤ t := fun θ ↦ by
      have hcomm : Real.cos (η - θ) = Real.cos (θ - η) := by
        rw [show η - θ = -(θ - η) by ring, Real.cos_neg]
      rw [real_inner_smul_left, inner_planarUnitVec_planarUnitVec, hcomm,
        inv_mul_le_iff₀ ht, div_le_iff₀ (hu.1 θ), mul_comm t (u θ)]
    simp_rw [hstep]
    refine ⟨fun hall ↦ csSup_le hS_ne ?_, fun hsup θ ↦ ?_⟩
    · rintro _ ⟨θ, -, rfl⟩; exact hall θ
    · by_cases hcos : Real.cos (θ - η) ≤ 0
      · exact (div_nonpos_of_nonpos_of_nonneg hcos (hu.1 θ).le).trans ht.le
      · push Not at hcos
        obtain ⟨k, hs_lo, hs_hi⟩ := exists_shift_two_pi (η - Real.pi) θ
        set s : ℝ := θ - k * (2 * Real.pi)
        have hcos_eq : Real.cos (θ - η) = Real.cos (s - η) :=
          periodic_shift_eq (f := fun t ↦ Real.cos (t - η)) (fun t ↦ by
            dsimp only; rw [show t + 2 * Real.pi - η = (t - η) + 2 * Real.pi by ring,
              Real.cos_add_two_pi]) k θ
        have hu_eq : u θ = u s := periodic_shift_eq hu.2.1 k θ
        have hs_pos : 0 < Real.cos (s - η) := hcos_eq ▸ hcos
        have hs_mem : s ∈ Icc (η - Real.pi / 2) (η + Real.pi / 2) := ⟨by
          by_contra hlt; push Not at hlt
          have : Real.cos (s - η) ≤ 0 := by
            rw [show s - η = -(η - s) by ring, Real.cos_neg]
            exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
          linarith, by
          by_contra hgt; push Not at hgt
          have : Real.cos (s - η) ≤ 0 :=
            Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
          linarith⟩
        rw [hcos_eq, hu_eq]
        exact (le_csSup hS_bdd ⟨s, hs_mem, rfl⟩).trans hsup
  exact le_antisymm
    (le_of_forall_pos_le_add fun ε hε ↦ (hiff (sSup S + ε) (by linarith)).mpr (by linarith))
    (le_of_forall_pos_le_add fun ε hε ↦
      (hiff (gauge (K : Set (EuclideanSpace ℝ (Fin 2))) (planarUnitVec η) + ε)
        (by linarith)).mp (by linarith))

/-- The Gauss/polar angle map $\Phi_u(\theta) = \theta + \arctan(u'(\theta) / u(\theta))$. -/
noncomputable def polarAngleMap (u : ℝ → ℝ) (θ : ℝ) : ℝ :=
  θ + Real.arctan (deriv u θ / u θ)

/-- Definitional unfolding of `ConvexBody.polarAngleMap`. -/
theorem polarAngleMap_def (u : ℝ → ℝ) (θ : ℝ) :
    polarAngleMap u θ = θ + Real.arctan (deriv u θ / u θ) := (rfl)

/-- Derivative of the polar angle map:
$\Phi_u'(\theta) = \frac{u(\theta)(u''(\theta) + u(\theta))}{u'(\theta)^2 + u(\theta)^2}$. -/
theorem hasDerivAt_polarAngleMap {u : ℝ → ℝ} (hu : IsPlanarSupportFun u) (θ : ℝ) :
    HasDerivAt (polarAngleMap u)
      (u θ * (deriv (deriv u) θ + u θ) / (deriv u θ ^ 2 + u θ ^ 2)) θ := by
  have hu_pos : 0 < u θ := hu.1 θ
  have hu_ne : u θ ≠ 0 := hu_pos.ne'
  have hu1 : HasDerivAt u (deriv u θ) θ :=
    (hu.2.2.1.differentiable (by norm_num) θ).hasDerivAt
  have hu2 : HasDerivAt (deriv u) (deriv (deriv u) θ) θ :=
    (hu.2.2.1.differentiable_deriv_two θ).hasDerivAt
  have hsum : HasDerivAt (polarAngleMap u)
      (1 + 1 / (1 + (deriv u θ / u θ) ^ 2) *
        ((deriv (deriv u) θ * u θ - deriv u θ * deriv u θ) / u θ ^ 2)) θ :=
    (hasDerivAt_id θ).add (hu2.div hu1 hu_ne).arctan
  have hval : 1 + 1 / (1 + (deriv u θ / u θ) ^ 2) *
        ((deriv (deriv u) θ * u θ - deriv u θ * deriv u θ) / u θ ^ 2) =
      u θ * (deriv (deriv u) θ + u θ) / (deriv u θ ^ 2 + u θ ^ 2) := by
    have hden_ne : deriv u θ ^ 2 + u θ ^ 2 ≠ 0 := by positivity
    have h1_ne : 1 + (deriv u θ / u θ) ^ 2 ≠ 0 := by positivity
    field_simp [hu_ne, hden_ne, h1_ne]; ring
  rwa [hval] at hsum

/-- The derivative of `polarAngleMap u` is strictly positive everywhere. -/
theorem polarAngleMap_deriv_pos {u : ℝ → ℝ} (hu : IsPlanarSupportFun u) (θ : ℝ) :
    0 < u θ * (deriv (deriv u) θ + u θ) / (deriv u θ ^ 2 + u θ ^ 2) := by
  have h1 : 0 < u θ := hu.1 θ
  exact div_pos (mul_pos h1 (hu.2.2.2 θ)) (by positivity)

/-- Quasi-periodicity of the polar angle map: $\Phi_u(\theta + 2\pi) = \Phi_u(\theta) + 2\pi$. -/
@[simp, grind =]
theorem polarAngleMap_add_two_pi {u : ℝ → ℝ} (hu : IsPlanarSupportFun u) (θ : ℝ) :
    polarAngleMap u (θ + 2 * Real.pi) = polarAngleMap u θ + 2 * Real.pi := by
  rw [polarAngleMap_def, polarAngleMap_def, hu.2.1 θ, periodic_deriv hu.2.1 θ]; ring

/-- The polar angle map `polarAngleMap u` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_polarAngleMap {u : ℝ → ℝ} (hu : IsPlanarSupportFun u) :
    StrictMono (polarAngleMap u) :=
  strictMono_of_deriv_pos fun θ ↦ by
    rw [(hasDerivAt_polarAngleMap hu θ).deriv]; exact polarAngleMap_deriv_pos hu θ

/-- The polar angle map `polarAngleMap u` is a bijection $\mathbb{R} \to \mathbb{R}$. -/
theorem bijective_polarAngleMap {u : ℝ → ℝ} (hu : IsPlanarSupportFun u) :
    Function.Bijective (polarAngleMap u) := by
  refine ⟨(strictMono_polarAngleMap hu).injective, fun η ↦ ?_⟩
  have hcont : Continuous (polarAngleMap u) :=
    continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_polarAngleMap hu θ).continuousAt
  have hlo : ∀ θ, θ - Real.pi / 2 < polarAngleMap u θ := fun θ ↦ by
    rw [polarAngleMap_def]; linarith [(Real.arctan_mem_Ioo (deriv u θ / u θ)).1]
  have hhi : ∀ θ, polarAngleMap u θ < θ + Real.pi / 2 := fun θ ↦ by
    rw [polarAngleMap_def]; linarith [(Real.arctan_mem_Ioo (deriv u θ / u θ)).2]
  have h1 : polarAngleMap u (η - Real.pi) ≤ η := by linarith [hhi (η - Real.pi), Real.pi_pos]
  have h2 : η ≤ polarAngleMap u (η + Real.pi) := by linarith [hlo (η + Real.pi), Real.pi_pos]
  obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc
    (show η - Real.pi ≤ η + Real.pi by linarith [Real.pi_pos]) hcont.continuousOn ⟨h1, h2⟩
  exact ⟨θ, hθ⟩

private lemma planarUnitVec_polarAngleMap {u : ℝ → ℝ} (hu : IsPlanarSupportFun u) (θ : ℝ) :
    planarUnitVec (polarAngleMap u θ) =
      (Real.sqrt (deriv u θ ^ 2 + u θ ^ 2))⁻¹ • planarSupportCurve u θ := by
  have hu_pos : 0 < u θ := hu.1 θ
  have hden_pos : 0 < deriv u θ ^ 2 + u θ ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (deriv u θ ^ 2 + u θ ^ 2) := Real.sqrt_pos.mpr hden_pos
  have hsqrt_q : Real.sqrt (1 + (deriv u θ / u θ) ^ 2) =
      Real.sqrt (deriv u θ ^ 2 + u θ ^ 2) / u θ := by
    rw [show 1 + (deriv u θ / u θ) ^ 2 = (deriv u θ ^ 2 + u θ ^ 2) / u θ ^ 2 by
      field_simp [hu_pos.ne']; ring, Real.sqrt_div hden_pos.le, Real.sqrt_sq hu_pos.le]
  have hcos_at : Real.cos (Real.arctan (deriv u θ / u θ)) =
      u θ / Real.sqrt (deriv u θ ^ 2 + u θ ^ 2) := by
    rw [Real.cos_arctan, hsqrt_q, one_div_div]
  have hsin_at : Real.sin (Real.arctan (deriv u θ / u θ)) =
      deriv u θ / Real.sqrt (deriv u θ ^ 2 + u θ ^ 2) := by
    rw [Real.sin_arctan, hsqrt_q, div_div_div_cancel_right₀ hu_pos.ne']
  ext i; fin_cases i
  · change planarUnitVec (polarAngleMap u θ) 0 =
      (Real.sqrt (deriv u θ ^ 2 + u θ ^ 2))⁻¹ * planarSupportCurve u θ 0
    rw [planarUnitVec_zero_coord, polarAngleMap_def, Real.cos_add, hcos_at, hsin_at,
      planarSupportCurve_def]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarUnitVec_zero_coord,
      planarTangentVec_zero_coord]
    field_simp [hsqrt_pos.ne']; ring
  · change planarUnitVec (polarAngleMap u θ) 1 =
      (Real.sqrt (deriv u θ ^ 2 + u θ ^ 2))⁻¹ * planarSupportCurve u θ 1
    rw [planarUnitVec_one_coord, polarAngleMap_def, Real.sin_add, hcos_at, hsin_at,
      planarSupportCurve_def]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarUnitVec_one_coord,
      planarTangentVec_one_coord]
    field_simp [hsqrt_pos.ne']

/-- Value of the polar support function at $\Phi_u(\theta)$:
$u^\circ(\Phi_u(\theta)) = (u'(\theta)^2 + u(\theta)^2)^{-1/2}$. -/
theorem polarSupportFun_polarAngleMap (u : ℝ → ℝ) (hu : IsPlanarSupportFun u) (θ : ℝ) :
    polarSupportFun u hu (polarAngleMap u θ) = (Real.sqrt (deriv u θ ^ 2 + u θ ^ 2))⁻¹ := by
  set r : ℝ := Real.sqrt (deriv u θ ^ 2 + u θ ^ 2)
  have hu_pos : 0 < u θ := hu.1 θ
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  rw [polarSupportFun_def, ← gauge_eq_innerSupportFun_polarBody, planarUnitVec_polarAngleMap hu θ]
  set K := planarSupportBody u hu
  have h0K : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))) :=
    zero_mem_interior_planarSupportBody u hu
  refine le_antisymm ?_ (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · rw [ConvexBody.gauge_le_iff_mem_smul h0K (inv_pos.mpr hr_pos)]
    exact Set.smul_mem_smul_set (planarSupportCurve_mem_planarSupportBody hu θ)
  · set t := gauge (K : Set (EuclideanSpace ℝ (Fin 2))) (r⁻¹ • planarSupportCurve u θ) + ε
    have ht_pos : 0 < t := by
      have := gauge_nonneg (s := (K : Set (EuclideanSpace ℝ (Fin 2))))
        (r⁻¹ • planarSupportCurve u θ)
      linarith
    have hmem_t : r⁻¹ • planarSupportCurve u θ ∈ t • (K : Set (EuclideanSpace ℝ (Fin 2))) :=
      (ConvexBody.gauge_le_iff_mem_smul h0K ht_pos).mp (by linarith)
    rw [mem_smul_set_iff_inv_smul_mem₀ ht_pos.ne', coe_planarSupportBody] at hmem_t
    have hproj := hmem_t θ
    rw [real_inner_smul_left, real_inner_smul_left, inner_planarSupportCurve_planarUnitVec] at hproj
    have h2 : t⁻¹ * r⁻¹ ≤ 1 := by nlinarith
    have := mul_le_mul_of_nonneg_left h2 ht_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul, mul_one] at this

/-- Real-power form of `polarSupportFun_polarAngleMap`:
$u^\circ(\Phi_u(\theta)) = (u'(\theta)^2 + u(\theta)^2)^{-1/2}$. -/
theorem polarSupportFun_polarAngleMap_rpow (u : ℝ → ℝ) (hu : IsPlanarSupportFun u) (θ : ℝ) :
    polarSupportFun u hu (polarAngleMap u θ) =
      (deriv u θ ^ 2 + u θ ^ 2) ^ (-(1 / 2 : ℝ)) := by
  rw [polarSupportFun_polarAngleMap, Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]

private noncomputable def polarAngleOrderIso {u : ℝ → ℝ} (hu : IsPlanarSupportFun u) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (polarAngleMap u) (strictMono_polarAngleMap hu)
    (bijective_polarAngleMap hu).2

private lemma polarAngleOrderIso_symm_polarAngleMap {u : ℝ → ℝ} (hu : IsPlanarSupportFun u)
    (θ : ℝ) : (polarAngleOrderIso hu).symm (polarAngleMap u θ) = θ :=
  (polarAngleOrderIso hu).symm_apply_apply θ

private lemma polarAngleMap_polarAngleOrderIso_symm {u : ℝ → ℝ} (hu : IsPlanarSupportFun u)
    (η : ℝ) : polarAngleMap u ((polarAngleOrderIso hu).symm η) = η :=
  (polarAngleOrderIso hu).apply_symm_apply η

private lemma hasDerivAt_polarAngleMap_symm {u : ℝ → ℝ} (hu : IsPlanarSupportFun u) (θ : ℝ) :
    HasDerivAt (polarAngleOrderIso hu).symm
      ((deriv u θ ^ 2 + u θ ^ 2) / (u θ * (deriv (deriv u) θ + u θ)))
      (polarAngleMap u θ) := by
  have hderiv : HasDerivAt (polarAngleMap u)
      (u θ * (deriv (deriv u) θ + u θ) / (deriv u θ ^ 2 + u θ ^ 2))
      ((polarAngleOrderIso hu).symm (polarAngleMap u θ)) := by
    rw [polarAngleOrderIso_symm_polarAngleMap hu θ]; exact hasDerivAt_polarAngleMap hu θ
  have hcont : Continuous (polarAngleOrderIso hu).symm :=
    (polarAngleOrderIso hu).symm.toHomeomorph.continuous
  have hinv := hderiv.of_local_left_inverse hcont.continuousAt
    (polarAngleMap_deriv_pos hu θ).ne'
    (Filter.Eventually.of_forall fun y ↦ polarAngleMap_polarAngleOrderIso_symm hu y)
  convert hinv using 1; rw [inv_div]

private lemma hasDerivAt_sqrt_normSq {u : ℝ → ℝ} (hu : IsPlanarSupportFun u) (θ : ℝ) :
    HasDerivAt (fun t ↦ Real.sqrt (deriv u t ^ 2 + u t ^ 2))
      (2 * deriv u θ * (deriv (deriv u) θ + u θ) /
        (2 * Real.sqrt (deriv u θ ^ 2 + u θ ^ 2))) θ := by
  have hu1 : HasDerivAt u (deriv u θ) θ := (hu.2.2.1.differentiable (by norm_num) θ).hasDerivAt
  have hu2 : HasDerivAt (deriv u) (deriv (deriv u) θ) θ :=
    (hu.2.2.1.differentiable_deriv_two θ).hasDerivAt
  have hq : HasDerivAt (fun t ↦ deriv u t ^ 2 + u t ^ 2)
      (2 * deriv u θ * (deriv (deriv u) θ + u θ)) θ := by
    convert (hu2.pow 2).add (hu1.pow 2) using 1; ring
  exact hq.sqrt (by have := hu.1 θ; positivity : 0 < deriv u θ ^ 2 + u θ ^ 2).ne'

private lemma hasDerivAt_comp_polarAngleOrderIso_symm {u : ℝ → ℝ} (hu : IsPlanarSupportFun u)
    {g : ℝ → ℝ} {g' : ℝ} {θ : ℝ} (hg : HasDerivAt g g' θ) :
    HasDerivAt (g ∘ (polarAngleOrderIso hu).symm)
      (g' * ((deriv u θ ^ 2 + u θ ^ 2) / (u θ * (deriv (deriv u) θ + u θ))))
      (polarAngleMap u θ) := by
  have hg' : HasDerivAt g g' ((polarAngleOrderIso hu).symm (polarAngleMap u θ)) := by
    rwa [polarAngleOrderIso_symm_polarAngleMap hu θ]
  exact hg'.comp (polarAngleMap u θ) (hasDerivAt_polarAngleMap_symm hu θ)

/-- Exact derivative of the polar support function at $\Phi_u(\theta)$:
$(u^\circ)'(\Phi_u(\theta)) = \frac{-u'(\theta)}{u(\theta)\sqrt{u'(\theta)^2 + u(\theta)^2}}$. -/
theorem hasDerivAt_polarSupportFun_polarAngleMap (u : ℝ → ℝ) (hu : IsPlanarSupportFun u) (θ : ℝ) :
    HasDerivAt (polarSupportFun u hu)
      (-deriv u θ / (u θ * Real.sqrt (deriv u θ ^ 2 + u θ ^ 2)))
      (polarAngleMap u θ) := by
  have hu_pos : 0 < u θ := hu.1 θ
  have hcurv_pos : 0 < deriv (deriv u) θ + u θ := hu.2.2.2 θ
  have hden_pos : 0 < deriv u θ ^ 2 + u θ ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (deriv u θ ^ 2 + u θ ^ 2) := Real.sqrt_pos.mpr hden_pos
  have hcomp_eq : polarSupportFun u hu =
      (fun t ↦ (Real.sqrt (deriv u t ^ 2 + u t ^ 2))⁻¹) ∘ (polarAngleOrderIso hu).symm := by
    ext η; conv_lhs => rw [(polarAngleMap_polarAngleOrderIso_symm hu η).symm]
    exact polarSupportFun_polarAngleMap u hu ((polarAngleOrderIso hu).symm η)
  have hchain := hasDerivAt_comp_polarAngleOrderIso_symm hu
    ((hasDerivAt_sqrt_normSq hu θ).inv hsqrt_pos.ne')
  rw [hcomp_eq]
  convert hchain using 1
  rw [Real.sq_sqrt hden_pos.le]
  field_simp [hu_pos.ne', hcurv_pos.ne', hden_pos.ne', hsqrt_pos.ne']

/-- Log-derivative polarity identity:
$\frac{(u^\circ)'(\Phi_u(\theta))}{u^\circ(\Phi_u(\theta))} = -\frac{u'(\theta)}{u(\theta)}$. -/
theorem deriv_polarSupportFun_div (u : ℝ → ℝ) (hu : IsPlanarSupportFun u) (θ : ℝ) :
    deriv (polarSupportFun u hu) (polarAngleMap u θ) /
        polarSupportFun u hu (polarAngleMap u θ) =
      -deriv u θ / u θ := by
  have hu_pos : 0 < u θ := hu.1 θ
  have hsqrt_pos : 0 < Real.sqrt (deriv u θ ^ 2 + u θ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [(hasDerivAt_polarSupportFun_polarAngleMap u hu θ).deriv,
    polarSupportFun_polarAngleMap u hu θ]
  field_simp [hu_pos.ne', hsqrt_pos.ne']

private lemma hasDerivAt_deriv_polarSupportFun_polarAngleMap (u : ℝ → ℝ)
    (hu : IsPlanarSupportFun u) (θ : ℝ) :
    HasDerivAt (deriv (polarSupportFun u hu))
      (((u θ) ^ 3 * (polarSupportFun u hu (polarAngleMap u θ)) ^ 3)⁻¹ /
          (deriv (deriv u) θ + u θ) -
        polarSupportFun u hu (polarAngleMap u θ))
      (polarAngleMap u θ) := by
  have hu_pos : 0 < u θ := hu.1 θ
  have hcurv_pos : 0 < deriv (deriv u) θ + u θ := hu.2.2.2 θ
  have hden_pos : 0 < deriv u θ ^ 2 + u θ ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (deriv u θ ^ 2 + u θ ^ 2) := Real.sqrt_pos.mpr hden_pos
  have hcomp_eq : deriv (polarSupportFun u hu) =
      (fun t ↦ -deriv u t / (u t * Real.sqrt (deriv u t ^ 2 + u t ^ 2))) ∘
        (polarAngleOrderIso hu).symm := by
    ext η; conv_lhs => rw [(polarAngleMap_polarAngleOrderIso_symm hu η).symm]
    exact (hasDerivAt_polarSupportFun_polarAngleMap u hu ((polarAngleOrderIso hu).symm η)).deriv
  have hu1 : HasDerivAt u (deriv u θ) θ := (hu.2.2.1.differentiable (by norm_num) θ).hasDerivAt
  have hu2 : HasDerivAt (deriv u) (deriv (deriv u) θ) θ :=
    (hu.2.2.1.differentiable_deriv_two θ).hasDerivAt
  have hchain := hasDerivAt_comp_polarAngleOrderIso_symm hu
    (hu2.neg.div (hu1.mul (hasDerivAt_sqrt_normSq hu θ)) (mul_ne_zero hu_pos.ne' hsqrt_pos.ne'))
  rw [hcomp_eq]
  convert hchain using 1
  rw [polarSupportFun_polarAngleMap u hu θ]
  simp only [Pi.mul_apply, Pi.neg_apply]
  set r : ℝ := Real.sqrt (deriv u θ ^ 2 + u θ ^ 2)
  have hr_sq : r ^ 2 = deriv u θ ^ 2 + u θ ^ 2 := Real.sq_sqrt hden_pos.le
  field_simp [hu_pos.ne', hcurv_pos.ne', hden_pos.ne', hsqrt_pos.ne']
  have hpoly : r ^ 4 = (deriv u θ ^ 2 + u θ ^ 2) ^ 2 := by
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = (deriv u θ ^ 2 + u θ ^ 2) ^ 2 := by rw [hr_sq]
  rw [hpoly, hr_sq]; ring

/-- Exact 2D polar curvature-product identity:
$(u''(\theta) + u(\theta))((u^\circ)''(\Phi_u(\theta)) + u^\circ(\Phi_u(\theta))) =
(u(\theta)^3 (u^\circ(\Phi_u(\theta)))^3)^{-1}$. -/
theorem polarSupportFun_second_deriv_mul (u : ℝ → ℝ) (hu : IsPlanarSupportFun u) (θ : ℝ) :
    (deriv (deriv u) θ + u θ) *
        (deriv (deriv (polarSupportFun u hu)) (polarAngleMap u θ) +
          polarSupportFun u hu (polarAngleMap u θ)) =
      ((u θ) ^ 3 * (polarSupportFun u hu (polarAngleMap u θ)) ^ 3)⁻¹ := by
  rw [(hasDerivAt_deriv_polarSupportFun_polarAngleMap u hu θ).deriv]
  field_simp [(hu.2.2.2 θ).ne']; ring

/-- The polar support function $u^\circ$ of a $C^2$ strictly positive planar support function $u$
is again a $C^2$ strictly positive planar support function (`IsPlanarSupportFun`). -/
theorem isPlanarSupportFun_polarSupportFun (u : ℝ → ℝ) (hu : IsPlanarSupportFun u) :
    IsPlanarSupportFun (polarSupportFun u hu) := by
  have hpos : ∀ η, 0 < polarSupportFun u hu η := fun η ↦ by
    rw [← polarAngleMap_polarAngleOrderIso_symm hu η, polarSupportFun_polarAngleMap]
    exact inv_pos.mpr (Real.sqrt_pos.mpr
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (hu.1 ((polarAngleOrderIso hu).symm η)) 2)))
  have hper : Function.Periodic (polarSupportFun u hu) (2 * Real.pi) := fun η ↦ by
    rw [polarSupportFun_def, polarSupportFun_def, planarUnitVec_add_two_pi]
  have hdiff1 : Differentiable ℝ (polarSupportFun u hu) := fun η ↦ by
    rw [← polarAngleMap_polarAngleOrderIso_symm hu η]
    exact (hasDerivAt_polarSupportFun_polarAngleMap u hu
      ((polarAngleOrderIso hu).symm η)).differentiableAt
  have hdiff2 : Differentiable ℝ (deriv (polarSupportFun u hu)) := fun η ↦ by
    rw [← polarAngleMap_polarAngleOrderIso_symm hu η]
    exact (hasDerivAt_deriv_polarSupportFun_polarAngleMap u hu
      ((polarAngleOrderIso hu).symm η)).differentiableAt
  have hcont_d2 : Continuous (deriv (deriv (polarSupportFun u hu))) := by
    have heq : deriv (deriv (polarSupportFun u hu)) =
        (fun t ↦ ((u t) ^ 3 * (polarSupportFun u hu (polarAngleMap u t)) ^ 3)⁻¹ /
            (deriv (deriv u) t + u t) - polarSupportFun u hu (polarAngleMap u t)) ∘
          (polarAngleOrderIso hu).symm := by
      ext η; conv_lhs => rw [(polarAngleMap_polarAngleOrderIso_symm hu η).symm]
      exact (hasDerivAt_deriv_polarSupportFun_polarAngleMap u hu
        ((polarAngleOrderIso hu).symm η)).deriv
    rw [heq]
    have hc_u : Continuous u := hu.2.2.1.continuous
    have hc_du : Continuous (deriv u) := hu.2.2.1.continuous_deriv (by norm_num)
    have hc_d2u : Continuous (deriv (deriv u)) :=
      ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) u from hu.2.2.1)).2.2).continuous_deriv
        (by norm_num)
    have hc_ps : Continuous (fun t ↦ polarSupportFun u hu (polarAngleMap u t)) := by
      rw [show (fun t ↦ polarSupportFun u hu (polarAngleMap u t)) =
          fun t ↦ (Real.sqrt (deriv u t ^ 2 + u t ^ 2))⁻¹ from
        funext fun t ↦ polarSupportFun_polarAngleMap u hu t]
      exact (Real.continuous_sqrt.comp ((hc_du.pow 2).add (hc_u.pow 2))).inv₀ fun t ↦
        (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (hu.1 t) 2))).ne'
    have hc_num : Continuous (fun t ↦
        ((u t) ^ 3 * (polarSupportFun u hu (polarAngleMap u t)) ^ 3)⁻¹) :=
      ((hc_u.pow 3).mul (hc_ps.pow 3)).inv₀ fun t ↦
        mul_ne_zero (pow_ne_zero 3 (hu.1 t).ne') (pow_ne_zero 3 (hpos (polarAngleMap u t)).ne')
    exact ((hc_num.div (hc_d2u.add hc_u) fun t ↦ (hu.2.2.2 t).ne').sub hc_ps).comp
      (polarAngleOrderIso hu).symm.toHomeomorph.continuous
  have hc2 : ContDiff ℝ 2 (polarSupportFun u hu) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨hdiff1, by simp, contDiff_one_iff_deriv.mpr ⟨hdiff2, hcont_d2⟩⟩
  have hcurv : ∀ η, 0 < deriv (deriv (polarSupportFun u hu)) η + polarSupportFun u hu η := by
    intro η
    rw [← polarAngleMap_polarAngleOrderIso_symm hu η]
    set θ := (polarAngleOrderIso hu).symm η
    have hmul := polarSupportFun_second_deriv_mul u hu θ
    have h1 : 0 < deriv (deriv u) θ + u θ := hu.2.2.2 θ
    have h2 : 0 < ((u θ) ^ 3 * (polarSupportFun u hu (polarAngleMap u θ)) ^ 3)⁻¹ :=
      inv_pos.mpr (mul_pos (pow_pos (hu.1 θ) 3) (pow_pos (hpos (polarAngleMap u θ)) 3))
    nlinarith
  exact ⟨hpos, hper, hc2, hcurv⟩

/-! ### Non-vacuity and sharpness witnesses -/

/-- Positive witness: the constant function $u \equiv 1$ (unit disk) is a $C^2$ strictly positive
planar support function. -/
theorem isPlanarSupportFun_const_one : IsPlanarSupportFun (fun _ ↦ (1 : ℝ)) :=
  ⟨fun _ ↦ zero_lt_one, fun _ ↦ rfl, contDiff_const, fun _ ↦ by simp⟩

/-- The polar support function of the unit disk ($u \equiv 1$) is identically `1`. -/
@[simp, grind =]
theorem polarSupportFun_const_one (η : ℝ) :
    polarSupportFun (fun _ ↦ (1 : ℝ)) isPlanarSupportFun_const_one η = 1 := by
  have hφ : polarAngleMap (fun _ ↦ (1 : ℝ)) η = η := by simp [polarAngleMap_def]
  rw [← hφ, polarSupportFun_polarAngleMap]; simp

/-- Nontrivial non-constant positive witness: the shifted circle support function
$u(\theta) = 1 + \frac{1}{2} \cos \theta$ satisfies `IsPlanarSupportFun`. -/
theorem isPlanarSupportFun_shiftedCircle :
    IsPlanarSupportFun (fun θ ↦ 1 + (1 / 2 : ℝ) * Real.cos θ) := by
  have hderiv1 : deriv (fun θ ↦ 1 + (1 / 2 : ℝ) * Real.cos θ) =
      fun θ ↦ -(1 / 2 : ℝ) * Real.sin θ := funext fun θ ↦ (by
    convert (hasDerivAt_const θ (1 : ℝ)).add ((Real.hasDerivAt_cos θ).const_mul (1 / 2 : ℝ))
      using 1; ring :
    HasDerivAt (fun t ↦ 1 + (1 / 2 : ℝ) * Real.cos t) (-(1 / 2 : ℝ) * Real.sin θ) θ).deriv
  have hderiv2 : deriv (deriv (fun θ ↦ 1 + (1 / 2 : ℝ) * Real.cos θ)) =
      fun θ ↦ -(1 / 2 : ℝ) * Real.cos θ := by
    rw [hderiv1]
    exact funext fun θ ↦ ((Real.hasDerivAt_sin θ).const_mul (-(1 / 2 : ℝ))).deriv
  refine ⟨fun θ ↦ by linarith [Real.neg_one_le_cos θ], fun θ ↦ by simp [Real.cos_add_two_pi],
    contDiff_const.add (contDiff_const.mul Real.contDiff_cos), fun θ ↦ ?_⟩
  rw [hderiv2]; ring_nf; norm_num

/-- Negative witness: the degenerate shifted circle $u(\theta) = 1 + \cos \theta$ vanishes at
$\theta = \pi$ and therefore fails `IsPlanarSupportFun`. -/
theorem not_isPlanarSupportFun_degenerateCircle :
    ¬ IsPlanarSupportFun (fun θ ↦ 1 + Real.cos θ) := by
  intro hu
  have hpi : 0 < 1 + Real.cos Real.pi := hu.1 Real.pi
  rw [Real.cos_pi] at hpi; linarith

end ConvexBody
