module

public import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Analytic.Order
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import TauCeti.Analysis.Complex.Conformal.Biholomorph
public import TauCeti.Analysis.Contour.Winding.Number.Basic

import Mathlib.Analysis.Convex.Contractible
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Contour.LogDerivFTC
import TauCeti.Analysis.Contour.Winding.Integer
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
import TauCeti.Analysis.Contour.Winding.Number.Concat
import TauCeti.Analysis.Contour.Winding.Number.Scale
import TauCeti.Analysis.Contour.Winding.Number.Translate
import TauCeti.Analysis.Meromorphic.Divisor

/-!
# Boundary Winding-Number Univalence and Slit-Plane Angular Variation

This module develops boundary winding-number criteria for univalence of holomorphic maps on
`Metric.closedBall (0 : ℂ) 1` together with a slit-plane angular-variation API for piecewise-`C¹`
plane curves.

Given $f : \mathbb{C} \to \mathbb{C}$, `Complex.unitCircleWindingNumber f w` is the winding number
of $t \mapsto f(e^{it})$ on $[-\pi, \pi]$ about $w$, and `Complex.pathAngleVar γ a b` records the
angular variation $2\pi \cdot \mathrm{Re}\, n_0(\gamma)$ along $\gamma$. Whenever $u \cdot \gamma$
stays in `Complex.slitPlane` for $u \neq 0$, `Complex.pathAngleVar` evaluates to
$\arg(u \gamma(b)) - \arg(u \gamma(a))$.

For non-constant $f$ analytic on `Metric.closedBall (0 : ℂ) 1`, if
$\mathrm{Re}\, n_w(f(\partial \mathbb{D})) \le 1$ off $f(\partial \mathbb{D})$, then $f$ is
univalent on `Metric.ball (0 : ℂ) 1` and maps it conformally and biholomorphically onto the open,
connected, simply connected domain `Complex.windingInterior f`, with closure
$f(\overline{\mathbb{D}})$ and frontier $f(\partial \mathbb{D})$.

## Main declarations

* `Complex.unitCircleWindingNumber`, `Complex.unitCircleWindingNumber_eq_integral`,
  `Complex.re_unitCircleWindingNumber_eq_integral`, `Complex.exists_int_unitCircleWindingNumber`,
  `Complex.unitCircleWindingNumber_conj`, `Complex.re_unitCircleWindingNumber_conj`: boundary
  winding number, integral formulas, integrality, and conjugation symmetry.
* `Complex.pathAngleVar`, `Complex.re_unitCircleWindingNumber_eq_pathAngleVar_div`,
  `Complex.pathAngleVar_eq_integral`, `Complex.pathAngleVar_add`,
  `Complex.pathAngleVar_add_of_mem_Icc`, `Complex.pathAngleVar_conj_neg`,
  `Complex.pathAngleVar_eq_arg_sub_arg_of_slitPlane`, `Complex.pathAngleVar_le_of_slitPlane`,
  `Complex.abs_pathAngleVar_lt_two_pi_of_slitPlane`,
  `Complex.abs_pathAngleVar_le_pi_of_re_mul_nonneg`, `Complex.abs_pathAngleVar_lt_pi_of_re_mul_pos`,
  `Complex.pathAngleVar_lt_pi_of_re_pos`, `Complex.pathAngleVar_le_pi_of_re_nonneg`,
  `Complex.pathAngleVar_le_pi_of_im_nonneg`, `Complex.pathAngleVar_lt_pi_of_im_pos`,
  `Complex.pathAngleVar_eq_arg_sub_arg_of_re_nonneg_or_im_pos`,
  `Complex.pathAngleVar_lt_three_halves_pi_of_re_nonneg_or_im_pos`: angular variation, slit-plane
  FTC, and half-plane bounds.
* `Complex.windingInterior`, `Complex.unitCircleWindingNumber_eq_finsum_analyticOrderNatAt`,
  `Complex.unitCircleWindingNumber_eq_sum_analyticOrderNatAt`,
  `Complex.re_unitCircleWindingNumber_nonneg`,
  `Complex.mem_image_ball_iff_unitCircleWindingNumber_ne_zero`,
  `Complex.interior_image_sphere_eq_empty`, `Complex.disjoint_image_ball_image_sphere`,
  `Complex.injOn_ball_of_re_unitCircleWindingNumber_le_one`,
  `Complex.isSchlicht_of_re_unitCircleWindingNumber_le_one`,
  `Complex.image_ball_eq_windingInterior`, `Complex.bijOn_ball_windingInterior`,
  `Complex.isOpen_windingInterior`, `Complex.isConnected_windingInterior`,
  `Complex.isSimplyConnected_windingInterior`,
  `Complex.closure_windingInterior_eq_image_closedBall`,
  `Complex.frontier_windingInterior_eq_image_sphere`, `Complex.homeomorphBallWindingInterior`,
  `Complex.conformalAt_of_re_unitCircleWindingNumber_le_one`,
  `Complex.differentiableOn_invFunOn_windingInterior`,
  `Complex.conformalAt_invFunOn_windingInterior`: argument-principle univalence and interior domain
  theory.

## References

* Rahim Kargar, Hesam Mahzoon, *Notes on the starlike log--harmonic mappings of order alpha*,
  arXiv:1711.00896 (2017) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set
open scoped Interval Real Topology

namespace Complex

/-! ### Private auxiliary lemmas -/

private lemma exp_mul_I_eq_circleMap (t : ℝ) : Complex.exp ((t : ℂ) * I) = circleMap 0 1 t := by
  simp [circleMap]

private lemma exp_mul_I_mem_sphere (t : ℝ) :
    Complex.exp ((t : ℂ) * I) ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [exp_mul_I_eq_circleMap]; exact circleMap_mem_sphere 0 zero_le_one t

private lemma exp_neg_pi_mul_I_eq_exp_pi_mul_I :
    Complex.exp (((-Real.pi : ℝ) : ℂ) * I) = Complex.exp ((Real.pi : ℂ) * I) := by
  rw [ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

private lemma avoid_exp_mul_I_of_notMem_image_sphere {f : ℂ → ℂ} {w : ℂ}
    (hw : w ∉ f '' Metric.sphere (0 : ℂ) 1) (t : ℝ) : f (Complex.exp ((t : ℂ) * I)) ≠ w :=
  fun h ↦ hw ⟨Complex.exp ((t : ℂ) * I), exp_mul_I_mem_sphere t, h⟩

private lemma re_inv_two_pi_I_mul (z : ℂ) :
    ((2 * (Real.pi : ℂ) * I)⁻¹ * z).re = z.im / (2 * Real.pi) := by
  have h : (2 * (Real.pi : ℂ) * I)⁻¹ = -I / (2 * (Real.pi : ℂ)) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi, I_ne_zero]; simp [I_sq]
  rw [h, div_mul_eq_mul_div, ← ofReal_ofNat, ← ofReal_mul, div_ofReal_re]; simp

private lemma im_integral_eq_integral_im {g : ℝ → ℂ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) : (∫ t in a..b, g t).im = ∫ t in a..b, (g t).im :=
  (Complex.imCLM.intervalIntegral_comp_comm hg).symm

private lemma contDiffAt_exp_mul_I (t : ℝ) :
    ContDiffAt ℝ 1 (fun s : ℝ ↦ Complex.exp ((s : ℂ) * I)) t :=
  ((Complex.contDiff_exp (n := 1) : ContDiff ℂ 1 Complex.exp).restrict_scalars ℝ).contDiffAt.comp t
    (Complex.ofRealCLM.contDiff.mul contDiff_const).contDiffAt

private lemma exp_add_two_pi_mul_I (t : ℝ) :
    Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * I) = Complex.exp ((t : ℂ) * I) := by
  rw [show (((t + 2 * Real.pi : ℝ) : ℂ) * I) = (t : ℂ) * I + 2 * Real.pi * I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma deriv_comp_exp_add_two_pi (f : ℂ → ℂ) (t : ℝ) :
    deriv (fun s : ℝ ↦ f (Complex.exp ((s : ℂ) * I))) (t + 2 * Real.pi) =
      deriv (fun s : ℝ ↦ f (Complex.exp ((s : ℂ) * I))) t := by
  have hcomp : (fun s : ℝ ↦ f (Complex.exp (((s + 2 * Real.pi : ℝ) : ℂ) * I))) =
      (fun s : ℝ ↦ f (Complex.exp ((s : ℂ) * I))) :=
    funext fun s ↦ congrArg f (exp_add_two_pi_mul_I s)
  simpa only [Function.comp_def, hcomp] using
    (deriv_comp_add_const (fun s : ℝ ↦ f (Complex.exp ((s : ℂ) * I))) (2 * Real.pi) t).symm

private lemma ball_subset_unitBall {z : ℂ} {r : ℝ} (hr : r ≤ 1 - ‖z‖) :
    Metric.ball z r ⊆ Metric.ball (0 : ℂ) 1 := fun w hw ↦ by
  rw [Metric.mem_ball, dist_eq_norm] at hw; rw [mem_ball_zero_iff]
  linarith [norm_add_le (w - z) z, show ‖(w - z) + z‖ = ‖w‖ by simp]

/-! ### Section 1: Unit-circle winding number -/

/-- The winding number of `t ↦ f (Complex.exp (t * I))` on `[-π, π]` about `w`. -/
noncomputable def unitCircleWindingNumber (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  TauCeti.Contour.windingNumber (fun t : ℝ ↦ f (Complex.exp ((t : ℂ) * I))) (-Real.pi) Real.pi w

/-- Definitional formula for `Complex.unitCircleWindingNumber`. -/
theorem unitCircleWindingNumber_def (f : ℂ → ℂ) (w : ℂ) :
    unitCircleWindingNumber f w =
      TauCeti.Contour.windingNumber
        (fun t : ℝ ↦ f (Complex.exp ((t : ℂ) * I))) (-Real.pi) Real.pi w := by rfl

/-- The unit-circle winding number of a constant map vanishes. -/
@[simp]
theorem unitCircleWindingNumber_const (c w : ℂ) : unitCircleWindingNumber (fun _ ↦ c) w = 0 :=
  TauCeti.Contour.windingNumber_const c (-Real.pi) Real.pi w

section UnitCircle

variable {f : ℂ → ℂ} {w : ℂ}

/-- If `f` is analytic on `Metric.sphere (0 : ℂ) 1`, then `t ↦ f (Complex.exp (t * I))` is
piecewise `C¹` on every interval `[[a, b]]`. -/
theorem isPiecewiseC1On_comp_exp_mul_I (hf : AnalyticOnNhd ℂ f (Metric.sphere (0 : ℂ) 1))
    (a b : ℝ) : TauCeti.IsPiecewiseC1On (fun t : ℝ ↦ f (Complex.exp ((t : ℂ) * I))) a b :=
  TauCeti.IsPiecewiseC1On.of_contDiffOn fun t _ ↦
    ((((hf _ (exp_mul_I_mem_sphere t)).contDiffAt.of_le le_top).restrict_scalars ℝ).comp t
      (contDiffAt_exp_mul_I t)).contDiffWithinAt

/-- Off `f '' Metric.sphere (0 : ℂ) 1`, `unitCircleWindingNumber f w` equals the ordinary index
integral over `[-π, π]`. -/
theorem unitCircleWindingNumber_eq_integral
    (hγ : TauCeti.IsPiecewiseC1On (fun t : ℝ ↦ f (Complex.exp ((t : ℂ) * I))) (-Real.pi) Real.pi)
    (hw : w ∉ f '' Metric.sphere (0 : ℂ) 1) :
    unitCircleWindingNumber f w =
      (2 * (Real.pi : ℂ) * I)⁻¹ *
        ∫ t in (-Real.pi)..Real.pi,
          (f (Complex.exp ((t : ℂ) * I)) - w)⁻¹ *
            deriv (fun s : ℝ ↦ f (Complex.exp ((s : ℂ) * I))) t :=
  TauCeti.Contour.windingNumber_eq_integral_of_avoidance hγ.continuousOn
    (fun t _ ↦ avoid_exp_mul_I_of_notMem_image_sphere hw t)
    (TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hγ.continuousOn
      (fun t _ ↦ avoid_exp_mul_I_of_notMem_image_sphere hw t) hγ.intervalIntegrable_deriv)

/-- Real-part integral formula for `Complex.unitCircleWindingNumber` off the boundary curve. -/
theorem re_unitCircleWindingNumber_eq_integral
    (hγ : TauCeti.IsPiecewiseC1On (fun t : ℝ ↦ f (Complex.exp ((t : ℂ) * I))) (-Real.pi) Real.pi)
    (hw : w ∉ f '' Metric.sphere (0 : ℂ) 1) :
    (unitCircleWindingNumber f w).re =
      (∫ t in (-Real.pi)..Real.pi,
        (deriv (fun s : ℝ ↦ f (Complex.exp ((s : ℂ) * I))) t /
          (f (Complex.exp ((t : ℂ) * I)) - w)).im) / (2 * Real.pi) := by
  have hint := TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hγ.continuousOn
    (fun t _ ↦ avoid_exp_mul_I_of_notMem_image_sphere hw t) hγ.intervalIntegrable_deriv
  rw [unitCircleWindingNumber_eq_integral hγ hw, re_inv_two_pi_I_mul,
    im_integral_eq_integral_im hint]
  congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by rw [inv_mul_eq_div]

/-- Off `f '' Metric.sphere (0 : ℂ) 1`, `unitCircleWindingNumber f w` is an integer. -/
theorem exists_int_unitCircleWindingNumber
    (hγ : TauCeti.IsPiecewiseC1On (fun t : ℝ ↦ f (Complex.exp ((t : ℂ) * I))) (-Real.pi) Real.pi)
    (hw : w ∉ f '' Metric.sphere (0 : ℂ) 1) :
    ∃ n : ℤ, unitCircleWindingNumber f w = n := by
  obtain ⟨P, hP, hdiff⟩ := hγ.exists_countable_differentiableAt
  exact TauCeti.Contour.exists_int_windingNumber_of_closed
    (congrArg f exp_neg_pi_mul_I_eq_exp_pi_mul_I) hP hγ.continuousOn hdiff
    (fun t _ ↦ avoid_exp_mul_I_of_notMem_image_sphere hw t)

private lemma unitCircleWindingNumber_eq_windingNumber_zero_two_pi
    (hf : AnalyticOnNhd ℂ f (Metric.sphere (0 : ℂ) 1)) (hw : w ∉ f '' Metric.sphere (0 : ℂ) 1) :
    unitCircleWindingNumber f w =
      TauCeti.Contour.windingNumber (fun t : ℝ ↦ f (circleMap 0 1 t)) 0 (2 * Real.pi) w := by
  have hγ₂ := isPiecewiseC1On_comp_exp_mul_I hf 0 (2 * Real.pi)
  have havoid := avoid_exp_mul_I_of_notMem_image_sphere hw
  rw [unitCircleWindingNumber_eq_integral (isPiecewiseC1On_comp_exp_mul_I hf (-Real.pi) Real.pi) hw,
    show (fun t : ℝ ↦ f (circleMap 0 1 t)) = fun t : ℝ ↦ f (Complex.exp ((t : ℂ) * I)) from
      funext fun t ↦ congrArg f (exp_mul_I_eq_circleMap t).symm,
    TauCeti.Contour.windingNumber_eq_integral_of_avoidance hγ₂.continuousOn (fun t _ ↦ havoid t)
      (TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hγ₂.continuousOn (fun t _ ↦ havoid t)
        hγ₂.intervalIntegrable_deriv)]
  congr 1
  have hper : Function.Periodic (fun t : ℝ ↦ (f (Complex.exp ((t : ℂ) * I)) - w)⁻¹ *
      deriv (fun s : ℝ ↦ f (Complex.exp ((s : ℂ) * I))) t) (2 * Real.pi) := fun t ↦ by
    dsimp only; rw [exp_add_two_pi_mul_I t, deriv_comp_exp_add_two_pi f t]
  simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
    hper.intervalIntegral_add_eq (-Real.pi) 0

/-- The unit-circle winding number of `id` about any point of `Metric.ball (0 : ℂ) 1` is `1`. -/
theorem unitCircleWindingNumber_id_of_mem_ball (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    unitCircleWindingNumber id w = 1 := by
  have hw_off : w ∉ id '' Metric.sphere (0 : ℂ) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using (mem_ball_zero_iff.mp hw).ne
  rw [unitCircleWindingNumber_eq_windingNumber_zero_two_pi (f := id) analyticOnNhd_id hw_off]
  exact TauCeti.Contour.windingNumber_circleMap_eq_one_of_dist_lt (Metric.mem_ball.mp hw)

/-- The unit-circle winding number of `id` about any exterior point `1 < ‖w‖` is `0`. -/
theorem unitCircleWindingNumber_id_of_one_lt_norm (hw : 1 < ‖w‖) :
    unitCircleWindingNumber id w = 0 := by
  have hw_off : w ∉ id '' Metric.sphere (0 : ℂ) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hw.ne'
  rw [unitCircleWindingNumber_eq_windingNumber_zero_two_pi (f := id) analyticOnNhd_id hw_off]
  exact TauCeti.Contour.windingNumber_circleMap_eq_zero_of_lt_dist zero_le_one
    (by simpa [dist_zero_right] using hw)

end UnitCircle

/-! ### Section 2: Angular variation along piecewise-`C¹` curves -/

/-- Signed angular variation `2π · Re (windingNumber γ a b 0)` of a curve `γ` on `[a, b]`. -/
noncomputable def pathAngleVar (γ : ℝ → ℂ) (a b : ℝ) : ℝ :=
  2 * Real.pi * (TauCeti.Contour.windingNumber γ a b 0).re

/-- Definitional formula for `Complex.pathAngleVar`. -/
theorem pathAngleVar_def (γ : ℝ → ℂ) (a b : ℝ) :
    pathAngleVar γ a b = 2 * Real.pi * (TauCeti.Contour.windingNumber γ a b 0).re := by rfl

/-- The angular variation over a degenerate interval `[a, a]` is `0`. -/
@[simp, grind =]
theorem pathAngleVar_same (γ : ℝ → ℂ) (a : ℝ) : pathAngleVar γ a a = 0 := by
  rw [pathAngleVar_def, TauCeti.Contour.windingNumber_same, Complex.zero_re, mul_zero]

/-- The angular variation of a constant curve is `0`. -/
@[simp]
theorem pathAngleVar_const (c : ℂ) (a b : ℝ) : pathAngleVar (fun _ ↦ c) a b = 0 := by
  rw [pathAngleVar_def, TauCeti.Contour.windingNumber_const, Complex.zero_re, mul_zero]

/-- Multiplying a curve by a nonzero complex scalar preserves its angular variation. -/
theorem pathAngleVar_const_mul {γ : ℝ → ℂ} {a b : ℝ} {u : ℂ} (hu : u ≠ 0) :
    pathAngleVar (fun t ↦ u * γ t) a b = pathAngleVar γ a b := by
  have h := TauCeti.Contour.windingNumber_const_mul (γ := γ) (a := a) (b := b) (z₀ := 0) hu
  rw [mul_zero] at h; rw [pathAngleVar_def, pathAngleVar_def, h]

/-- Expresses `(unitCircleWindingNumber f w).re` via `pathAngleVar` divided by `2π`. -/
theorem re_unitCircleWindingNumber_eq_pathAngleVar_div (f : ℂ → ℂ) (w : ℂ) :
    (unitCircleWindingNumber f w).re =
      pathAngleVar (fun t : ℝ ↦ f (Complex.exp ((t : ℂ) * I)) - w) (-Real.pi) Real.pi /
        (2 * Real.pi) := by
  have h := TauCeti.Contour.windingNumber_translate
    (γ := fun t : ℝ ↦ f (Complex.exp ((t : ℂ) * I))) (a := -Real.pi) (b := Real.pi) (z₀ := w) (-w)
  simp only [← sub_eq_add_neg, sub_self] at h
  rw [pathAngleVar_def, h, ← unitCircleWindingNumber_def, mul_div_cancel_left₀ _ (by positivity)]

section PathAngleVar

variable {γ : ℝ → ℂ} {a b : ℝ}

/-- Integral formula for `Complex.pathAngleVar` along a zero-avoiding piecewise-`C¹` curve. -/
theorem pathAngleVar_eq_integral (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (h_avoid : ∀ t ∈ Set.uIcc a b, γ t ≠ 0) :
    pathAngleVar γ a b = ∫ t in a..b, (deriv γ t / γ t).im := by
  have hint : IntervalIntegrable (fun t ↦ (γ t - 0)⁻¹ * deriv γ t) volume a b :=
    TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hγ.continuousOn h_avoid
      hγ.intervalIntegrable_deriv
  rw [pathAngleVar_def,
    TauCeti.Contour.windingNumber_eq_integral_of_avoidance hγ.continuousOn h_avoid hint,
    re_inv_two_pi_I_mul, mul_div_cancel₀ _ (by positivity), im_integral_eq_integral_im hint]
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [sub_zero, inv_mul_eq_div]

/-- Additivity of `Complex.pathAngleVar` across adjacent intervals. -/
theorem pathAngleVar_add {c : ℝ} (hγ₁ : TauCeti.IsPiecewiseC1On γ a c)
    (hγ₂ : TauCeti.IsPiecewiseC1On γ c b) (h₁ : ∀ t ∈ Set.uIcc a c, γ t ≠ 0)
    (h₂ : ∀ t ∈ Set.uIcc c b, γ t ≠ 0) :
    pathAngleVar γ a c + pathAngleVar γ c b = pathAngleVar γ a b := by
  have hpv₁ := TauCeti.Contour.cauchyPVExistsAt_of_avoidance (f := fun z : ℂ ↦ (z - 0)⁻¹)
    hγ₁.continuousOn h₁ (TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hγ₁.continuousOn h₁
      hγ₁.intervalIntegrable_deriv)
  have hpv₂ := TauCeti.Contour.cauchyPVExistsAt_of_avoidance (f := fun z : ℂ ↦ (z - 0)⁻¹)
    hγ₂.continuousOn h₂ (TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hγ₂.continuousOn h₂
      hγ₂.intervalIntegrable_deriv)
  rw [pathAngleVar_def, pathAngleVar_def, pathAngleVar_def,
    TauCeti.Contour.windingNumber_concat hpv₁ hpv₂, Complex.add_re]; ring

/-- Additivity of `Complex.pathAngleVar` at an interior split point `c ∈ Set.Icc a b`. -/
theorem pathAngleVar_add_of_mem_Icc {c : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (hc : c ∈ Set.Icc a b) (h_avoid : ∀ t ∈ Set.Icc a b, γ t ≠ 0) :
    pathAngleVar γ a c + pathAngleVar γ c b = pathAngleVar γ a b := by
  have hab : a ≤ b := hc.1.trans hc.2
  have hsub₁ : Set.uIcc a c ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le hc.1, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc_right hc.2
  have hsub₂ : Set.uIcc c b ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le hc.2, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc_left hc.1
  exact pathAngleVar_add (hγ.mono hsub₁) (hγ.mono hsub₂)
    (fun t ht ↦ h_avoid t (by have := hsub₁ ht; rwa [Set.uIcc_of_le hab] at this))
    (fun t ht ↦ h_avoid t (by have := hsub₂ ht; rwa [Set.uIcc_of_le hab] at this))

private lemma isPiecewiseC1On_conj_neg (hγ : TauCeti.IsPiecewiseC1On γ a b) :
    TauCeti.IsPiecewiseC1On (fun t : ℝ ↦ starRingEnd ℂ (γ (-t))) (-b) (-a) := by
  have hrev : TauCeti.IsPiecewiseC1On (fun t : ℝ ↦ γ (-t)) (-b) (-a) := by
    simpa only [zero_sub] using (hγ.comp_const_sub (0 : ℝ)).symm
  exact ((Complex.conjCLE.contDiff.of_le le_top).contDiffOn).comp_isPiecewiseC1On
    hrev (fun _ _ ↦ Set.mem_univ _)

private lemma deriv_conj_neg {t : ℝ} (hd : DifferentiableAt ℝ γ (-t)) :
    deriv (fun s : ℝ ↦ starRingEnd ℂ (γ (-s))) t = -starRingEnd ℂ (deriv γ (-t)) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ γ (-s)) (-deriv γ (-t)) t := by
    simpa only [Function.comp_def, neg_smul, one_smul] using
      hd.hasDerivAt.scomp t (hasDerivAt_neg t)
  simpa [Function.comp_def] using (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t h1).deriv

/-- Conjugation-reflection symmetry of `Complex.pathAngleVar`. -/
theorem pathAngleVar_conj_neg (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (h_avoid : ∀ t ∈ Set.uIcc a b, γ t ≠ 0) :
    pathAngleVar (fun t : ℝ ↦ starRingEnd ℂ (γ (-t))) (-b) (-a) = pathAngleVar γ a b := by
  have h_avoid' : ∀ t ∈ Set.uIcc (-b) (-a), starRingEnd ℂ (γ (-t)) ≠ 0 := fun t ht ↦ by
    have hnt : -t ∈ Set.uIcc a b := by
      rw [Set.mem_uIcc] at ht ⊢
      rcases ht with ⟨_, _⟩ | ⟨_, _⟩ <;> [left; right] <;> constructor <;> linarith
    exact (map_ne_zero (starRingEnd ℂ)).mpr (h_avoid (-t) hnt)
  rw [pathAngleVar_eq_integral (isPiecewiseC1On_conj_neg hγ) h_avoid',
    pathAngleVar_eq_integral hγ h_avoid]
  obtain ⟨P, hP, hdiff⟩ := hγ.exists_countable_differentiableAt
  have hcompl : ∀ᵐ t ∂volume, t ∉ ((- ·) '' P ∪ {-b, -a}) := by
    rw [ae_iff]; simp only [not_not]
    exact ((hP.image _).union (Set.to_countable _)).measure_zero volume
  have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (-b) (-a) →
      (deriv (fun s : ℝ ↦ starRingEnd ℂ (γ (-s))) t / starRingEnd ℂ (γ (-t))).im =
        (deriv γ (-t) / γ (-t)).im := by
    filter_upwards [hcompl] with t ht hmem
    have h1 := Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hmem)
    have hna : -t ≠ a := fun h ↦ ht (Or.inr (Or.inr (show t = -a by linarith)))
    have hnb : -t ≠ b := fun h ↦ ht (Or.inr (Or.inl (show t = -b by linarith)))
    have hioo : -t ∈ Set.Ioo (min a b) (max a b) := by
      rcases h1 with ⟨_, _⟩ | ⟨_, _⟩
      · exact ⟨lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_ne (by linarith) hna.symm),
          lt_of_lt_of_le (lt_of_le_of_ne (by linarith) hnb) (le_max_right _ _)⟩
      · exact ⟨lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_ne (by linarith) hnb.symm),
          lt_of_lt_of_le (lt_of_le_of_ne (by linarith) hna) (le_max_left _ _)⟩
    rw [deriv_conj_neg (hdiff (-t) ⟨hioo, fun h ↦ ht (Or.inl ⟨-t, h, neg_neg t⟩)⟩),
      neg_div, ← map_div₀ (starRingEnd ℂ), Complex.neg_im, Complex.conj_im, neg_neg]
  rw [intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_comp_neg (f := fun u ↦ (deriv γ u / γ u).im)]
  simp only [neg_neg]

/-- **Slit-plane FTC for `Complex.pathAngleVar`:** if `γ` is piecewise `C¹` on `[[a, b]]` and
`u * γ t ∈ Complex.slitPlane` throughout `[[a, b]]` for `u ≠ 0`, then
`pathAngleVar γ a b = Complex.arg (u * γ b) - Complex.arg (u * γ a)`. -/
theorem pathAngleVar_eq_arg_sub_arg_of_slitPlane (hγ : TauCeti.IsPiecewiseC1On γ a b)
    {u : ℂ} (hu : u ≠ 0) (hslit : ∀ t ∈ Set.uIcc a b, u * γ t ∈ Complex.slitPlane) :
    pathAngleVar γ a b = Complex.arg (u * γ b) - Complex.arg (u * γ a) := by
  have hη : TauCeti.IsPiecewiseC1On (fun t ↦ u * γ t) a b :=
    ((contDiff_const.mul contDiff_id).contDiffOn).comp_isPiecewiseC1On hγ (fun _ _ ↦ Set.mem_univ _)
  have h_avoid : ∀ t ∈ Set.uIcc a b, u * γ t ≠ 0 :=
    fun t ht ↦ Complex.slitPlane_ne_zero (hslit t ht)
  obtain ⟨P, hP, hdiff⟩ := hη.exists_countable_differentiableAt
  have hint : IntervalIntegrable (fun t ↦ deriv (fun s ↦ u * γ s) t / (u * γ t)) volume a b := by
    simpa only [sub_zero, inv_mul_eq_div] using
      TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hη.continuousOn h_avoid
        hη.intervalIntegrable_deriv
  have hftc := TauCeti.Contour.integral_deriv_div_eq_log_sub_log (f := fun t ↦ u * γ t)
    (f' := deriv (fun s ↦ u * γ s)) hP hη.continuousOn
    (fun t ht ↦ (hdiff t ht).hasDerivAt) hslit hint
  rw [← pathAngleVar_const_mul hu, pathAngleVar_eq_integral hη h_avoid,
    ← im_integral_eq_integral_im hint, hftc, Complex.sub_im, Complex.log_im, Complex.log_im]

/-- Endpoint upper bound on `Complex.pathAngleVar` when `u * γ` stays in `Complex.slitPlane`. -/
theorem pathAngleVar_le_of_slitPlane {α β : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b)
    {u : ℂ} (hu : u ≠ 0) (hslit : ∀ t ∈ Set.uIcc a b, u * γ t ∈ Complex.slitPlane)
    (ha : α ≤ Complex.arg (u * γ a)) (hb : Complex.arg (u * γ b) ≤ β) :
    pathAngleVar γ a b ≤ β - α := by
  rw [pathAngleVar_eq_arg_sub_arg_of_slitPlane hγ hu hslit]; linarith

private lemma arg_lt_pi_of_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    Complex.arg z < Real.pi := by
  refine lt_of_le_of_ne (Complex.arg_le_pi z) fun h ↦ ?_
  obtain ⟨hre, him⟩ := Complex.arg_eq_pi_iff.mp h
  rcases Complex.mem_slitPlane_iff.mp hz with hpos | himne
  · linarith
  · exact himne him

/-- Any piecewise-`C¹` curve with `u * γ` in `Complex.slitPlane` (`u ≠ 0`) satisfies
`|pathAngleVar γ a b| < 2π`. -/
theorem abs_pathAngleVar_lt_two_pi_of_slitPlane (hγ : TauCeti.IsPiecewiseC1On γ a b)
    {u : ℂ} (hu : u ≠ 0) (hslit : ∀ t ∈ Set.uIcc a b, u * γ t ∈ Complex.slitPlane) :
    |pathAngleVar γ a b| < 2 * Real.pi := by
  rw [pathAngleVar_eq_arg_sub_arg_of_slitPlane hγ hu hslit, abs_lt]
  constructor <;> linarith [Complex.neg_pi_lt_arg (u * γ a), Complex.neg_pi_lt_arg (u * γ b),
    arg_lt_pi_of_mem_slitPlane (hslit a Set.left_mem_uIcc),
    arg_lt_pi_of_mem_slitPlane (hslit b Set.right_mem_uIcc)]

private lemma mem_slitPlane_of_ne_zero_of_re_nonneg {z : ℂ} (hz : z ≠ 0) (hre : 0 ≤ z.re) :
    z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr
    (hre.eq_or_lt.elim (fun h0 ↦ Or.inr fun hi ↦ hz (Complex.ext h0.symm hi)) Or.inl)

private lemma mem_slitPlane_of_re_nonneg_or_im_pos {z : ℂ}
    (h : z ≠ 0 ∧ (0 ≤ z.re ∨ 0 < z.im)) : z ∈ Complex.slitPlane :=
  h.2.elim (mem_slitPlane_of_ne_zero_of_re_nonneg h.1)
    (fun hi ↦ Complex.mem_slitPlane_iff.mpr (Or.inr hi.ne'))

private lemma abs_arg_lt_pi_div_two_of_re_pos {z : ℂ} (hre : 0 < z.re) :
    |Complex.arg z| < Real.pi / 2 := by
  refine lt_of_le_of_ne (Complex.abs_arg_le_pi_div_two_iff.mpr hre.le) fun h ↦ ?_
  have hne : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  have hcos := Complex.cos_arg hne
  rcases eq_or_eq_neg_of_abs_eq h with h1 | h1 <;> rw [h1] at hcos <;>
    simp only [Real.cos_neg, Real.cos_pi_div_two] at hcos <;>
    linarith [div_pos hre (norm_pos_iff.mpr hne)]

/-- If `u ≠ 0` and `u * γ` avoids `0` and stays in `{z | 0 ≤ z.re}`, then
`|pathAngleVar γ a b| ≤ π`. -/
theorem abs_pathAngleVar_le_pi_of_re_mul_nonneg (hγ : TauCeti.IsPiecewiseC1On γ a b)
    {u : ℂ} (hu : u ≠ 0) (hre : ∀ t ∈ Set.uIcc a b, γ t ≠ 0 ∧ 0 ≤ (u * γ t).re) :
    |pathAngleVar γ a b| ≤ Real.pi := by
  have hslit : ∀ t ∈ Set.uIcc a b, u * γ t ∈ Complex.slitPlane := fun t ht ↦
    mem_slitPlane_of_ne_zero_of_re_nonneg (mul_ne_zero hu (hre t ht).1) (hre t ht).2
  rw [pathAngleVar_eq_arg_sub_arg_of_slitPlane hγ hu hslit, abs_le]
  have ha := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr (hre a Set.left_mem_uIcc).2)
  have hb := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr (hre b Set.right_mem_uIcc).2)
  constructor <;> linarith

/-- If `u ≠ 0` and `u * γ` stays in `{z | 0 < z.re}`, then `|pathAngleVar γ a b| < π`. -/
theorem abs_pathAngleVar_lt_pi_of_re_mul_pos (hγ : TauCeti.IsPiecewiseC1On γ a b)
    {u : ℂ} (hu : u ≠ 0) (hre : ∀ t ∈ Set.uIcc a b, 0 < (u * γ t).re) :
    |pathAngleVar γ a b| < Real.pi := by
  rw [pathAngleVar_eq_arg_sub_arg_of_slitPlane hγ hu
    (fun t ht ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (hre t ht))), abs_lt]
  have ha := abs_lt.mp (abs_arg_lt_pi_div_two_of_re_pos (hre a Set.left_mem_uIcc))
  have hb := abs_lt.mp (abs_arg_lt_pi_div_two_of_re_pos (hre b Set.right_mem_uIcc))
  constructor <;> linarith

/-- A piecewise-`C¹` curve in `{z | 0 < z.re}` satisfies `pathAngleVar γ a b < π`. -/
theorem pathAngleVar_lt_pi_of_re_pos (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (hre : ∀ t ∈ Set.uIcc a b, 0 < (γ t).re) : pathAngleVar γ a b < Real.pi :=
  (abs_lt.mp (abs_pathAngleVar_lt_pi_of_re_mul_pos hγ one_ne_zero
    (fun t ht ↦ by simpa using hre t ht))).2

/-- A zero-avoiding piecewise-`C¹` curve in `{z | 0 ≤ z.re}` satisfies `pathAngleVar γ a b ≤ π`. -/
theorem pathAngleVar_le_pi_of_re_nonneg (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (hre : ∀ t ∈ Set.uIcc a b, γ t ≠ 0 ∧ 0 ≤ (γ t).re) : pathAngleVar γ a b ≤ Real.pi :=
  (abs_le.mp (abs_pathAngleVar_le_pi_of_re_mul_nonneg hγ one_ne_zero
    (fun t ht ↦ by simpa using hre t ht))).2

/-- A zero-avoiding piecewise-`C¹` curve in `{z | 0 ≤ z.im}` satisfies `pathAngleVar γ a b ≤ π`. -/
theorem pathAngleVar_le_pi_of_im_nonneg (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (him : ∀ t ∈ Set.uIcc a b, γ t ≠ 0 ∧ 0 ≤ (γ t).im) : pathAngleVar γ a b ≤ Real.pi :=
  (abs_le.mp (abs_pathAngleVar_le_pi_of_re_mul_nonneg hγ (neg_ne_zero.mpr I_ne_zero)
    (fun t ht ↦ ⟨(him t ht).1, by simpa using (him t ht).2⟩))).2

/-- A piecewise-`C¹` curve in `{z | 0 < z.im}` satisfies `pathAngleVar γ a b < π`. -/
theorem pathAngleVar_lt_pi_of_im_pos (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (him : ∀ t ∈ Set.uIcc a b, 0 < (γ t).im) : pathAngleVar γ a b < Real.pi :=
  (abs_lt.mp (abs_pathAngleVar_lt_pi_of_re_mul_pos hγ (neg_ne_zero.mpr I_ne_zero)
    (fun t ht ↦ by simpa using him t ht))).2

/-- Exact slit-plane evaluation in `{z | 0 ≤ z.re ∨ 0 < z.im}`. -/
theorem pathAngleVar_eq_arg_sub_arg_of_re_nonneg_or_im_pos (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (h : ∀ t ∈ Set.uIcc a b, γ t ≠ 0 ∧ (0 ≤ (γ t).re ∨ 0 < (γ t).im)) :
    pathAngleVar γ a b = Complex.arg (γ b) - Complex.arg (γ a) := by
  simpa using pathAngleVar_eq_arg_sub_arg_of_slitPlane hγ one_ne_zero
    (fun t ht ↦ by rw [one_mul]; exact mem_slitPlane_of_re_nonneg_or_im_pos (h t ht))

/-- A zero-avoiding piecewise-`C¹` curve in `{z | 0 ≤ z.re ∨ 0 < z.im}` satisfies
`pathAngleVar γ a b < 3π / 2`. -/
theorem pathAngleVar_lt_three_halves_pi_of_re_nonneg_or_im_pos (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (h : ∀ t ∈ Set.uIcc a b, γ t ≠ 0 ∧ (0 ≤ (γ t).re ∨ 0 < (γ t).im)) :
    pathAngleVar γ a b < 3 * Real.pi / 2 := by
  rw [pathAngleVar_eq_arg_sub_arg_of_re_nonneg_or_im_pos hγ h]
  have ha_ge : -(Real.pi / 2) ≤ Complex.arg (γ a) := (h a Set.left_mem_uIcc).2.elim
    (fun hr ↦ (abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hr)).1)
    (fun hi ↦ by linarith [Complex.arg_nonneg_iff.mpr hi.le, Real.pi_pos])
  linarith [arg_lt_pi_of_mem_slitPlane
    (mem_slitPlane_of_re_nonneg_or_im_pos (h b Set.right_mem_uIcc))]

end PathAngleVar

/-- Conjugation symmetry of `Complex.unitCircleWindingNumber`. -/
theorem unitCircleWindingNumber_conj {f : ℂ → ℂ} {w : ℂ}
    (hγ : TauCeti.IsPiecewiseC1On (fun t : ℝ ↦ f (Complex.exp ((t : ℂ) * I))) (-Real.pi) Real.pi)
    (hconj : ∀ z ∈ Metric.sphere (0 : ℂ) 1, f (starRingEnd ℂ z) = starRingEnd ℂ (f z))
    (hw : w ∉ f '' Metric.sphere (0 : ℂ) 1) :
    unitCircleWindingNumber f (starRingEnd ℂ w) = unitCircleWindingNumber f w := by
  have hcw : starRingEnd ℂ w ∉ f '' Metric.sphere (0 : ℂ) 1 := fun ⟨z, hz, hfz⟩ ↦
    hw ⟨starRingEnd ℂ z, by simpa [Metric.mem_sphere, dist_zero_right] using hz,
      by rw [hconj z hz, hfz, Complex.conj_conj]⟩
  obtain ⟨n₁, hn₁⟩ := exists_int_unitCircleWindingNumber hγ hcw
  obtain ⟨n₂, hn₂⟩ := exists_int_unitCircleWindingNumber hγ hw
  have hre : (unitCircleWindingNumber f (starRingEnd ℂ w)).re =
      (unitCircleWindingNumber f w).re := by
    rw [re_unitCircleWindingNumber_eq_pathAngleVar_div,
      re_unitCircleWindingNumber_eq_pathAngleVar_div]
    congr 1
    have hcurve : (fun t : ℝ ↦ f (Complex.exp ((t : ℂ) * I)) - starRingEnd ℂ w) =
        fun t : ℝ ↦ starRingEnd ℂ (f (Complex.exp (((-t : ℝ) : ℂ) * I)) - w) := funext fun t ↦ by
      rw [show Complex.exp ((t : ℂ) * I) = starRingEnd ℂ (Complex.exp (((-t : ℝ) : ℂ) * I)) by
        rw [← Complex.exp_conj]; congr 1; simp, hconj _ (exp_mul_I_mem_sphere (-t)), map_sub]
    rw [hcurve]
    simpa only [neg_neg] using pathAngleVar_conj_neg
      (hγ.sub (TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiffOn_const (c := w))))
      (fun t _ ↦ sub_ne_zero.mpr (avoid_exp_mul_I_of_notMem_image_sphere hw t))
  rw [hn₁, hn₂] at hre ⊢; simp only [Complex.intCast_re] at hre; exact_mod_cast hre

/-- Real-part form of conjugation symmetry for `Complex.unitCircleWindingNumber`. -/
theorem re_unitCircleWindingNumber_conj {f : ℂ → ℂ} {w : ℂ}
    (hγ : TauCeti.IsPiecewiseC1On (fun t : ℝ ↦ f (Complex.exp ((t : ℂ) * I))) (-Real.pi) Real.pi)
    (hconj : ∀ z ∈ Metric.sphere (0 : ℂ) 1, f (starRingEnd ℂ z) = starRingEnd ℂ (f z))
    (hw : w ∉ f '' Metric.sphere (0 : ℂ) 1) :
    (unitCircleWindingNumber f (starRingEnd ℂ w)).re = (unitCircleWindingNumber f w).re :=
  congrArg Complex.re (unitCircleWindingNumber_conj hγ hconj hw)

/-! ### Section 3: Argument-principle univalence and the winding interior -/

/-- The winding interior of `f`: all points off `f '' Metric.sphere (0 : ℂ) 1` with boundary
winding number `1`. -/
def windingInterior (f : ℂ → ℂ) : Set ℂ :=
  {w : ℂ | w ∉ f '' Metric.sphere (0 : ℂ) 1 ∧ unitCircleWindingNumber f w = 1}

/-- Definitional formula for `Complex.windingInterior`. -/
theorem windingInterior_def (f : ℂ → ℂ) :
    windingInterior f =
      {w : ℂ | w ∉ f '' Metric.sphere (0 : ℂ) 1 ∧ unitCircleWindingNumber f w = 1} := by rfl

/-- Membership characterization for `Complex.windingInterior`. -/
@[simp, grind =]
theorem mem_windingInterior_iff {f : ℂ → ℂ} {w : ℂ} :
    w ∈ windingInterior f ↔ w ∉ f '' Metric.sphere (0 : ℂ) 1 ∧ unitCircleWindingNumber f w = 1 := by
  rfl

/-- The winding interior of `id` is `Metric.ball (0 : ℂ) 1`. -/
theorem windingInterior_id : windingInterior id = Metric.ball (0 : ℂ) 1 := by
  ext w; rw [mem_windingInterior_iff, mem_ball_zero_iff]
  refine ⟨fun ⟨hw_off, hw1⟩ ↦ ?_, fun hw ↦
    ⟨by simpa [Metric.mem_sphere, dist_zero_right] using hw.ne,
      unitCircleWindingNumber_id_of_mem_ball (mem_ball_zero_iff.mpr hw)⟩⟩
  simp only [Set.image_id, Metric.mem_sphere, dist_zero_right] at hw_off
  rcases lt_trichotomy ‖w‖ 1 with hlt | heq | hgt
  · exact hlt
  · exact absurd heq hw_off
  · exact absurd (unitCircleWindingNumber_id_of_one_lt_norm hgt ▸ hw1) zero_ne_one

/-- Positive non-vacuity witness for `Complex.windingInterior`. -/
theorem exists_mem_windingInterior : ∃ (f : ℂ → ℂ) (w : ℂ), w ∈ windingInterior f :=
  ⟨id, 0, by rw [windingInterior_id]; exact Metric.mem_ball_self one_pos⟩

/-- Negative non-tautology witness for `Complex.windingInterior`. -/
theorem exists_notMem_windingInterior : ∃ (f : ℂ → ℂ) (w : ℂ), w ∉ windingInterior f :=
  ⟨id, 2, by rw [windingInterior_id, mem_ball_zero_iff]; norm_num⟩

/-- **Argument principle on the closed unit disc (finsum form):** off `f '' Metric.sphere 0 1`,
`unitCircleWindingNumber f w` equals the multiplicity-weighted count of preimages in
`Metric.ball (0 : ℂ) 1`. -/
theorem unitCircleWindingNumber_eq_finsum_analyticOrderNatAt {f : ℂ → ℂ} {w : ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hw : w ∉ f '' Metric.sphere (0 : ℂ) 1) :
    unitCircleWindingNumber f w =
      ((∑ᶠ z ∈ Metric.ball (0 : ℂ) 1, analyticOrderNatAt (fun u ↦ f u - w) z : ℕ) : ℂ) := by
  classical
  let g : ℂ → ℂ := fun u ↦ f u - w
  have hg : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) 1) := hf.sub analyticOnNhd_const
  have hg_sph : ∀ z ∈ Metric.sphere (0 : ℂ) 1, g z ≠ 0 :=
    fun z hz h0 ↦ hw ⟨z, hz, sub_eq_zero.mp h0⟩
  have htr : unitCircleWindingNumber f w =
      TauCeti.Contour.windingNumber (g ∘ circleMap 0 1) 0 (2 * Real.pi) 0 := by
    rw [unitCircleWindingNumber_eq_windingNumber_zero_two_pi
      (hf.mono Metric.sphere_subset_closedBall) hw]
    simpa only [g, Function.comp_def, ← sub_eq_add_neg, sub_self] using
      (TauCeti.Contour.windingNumber_translate (γ := fun t : ℝ ↦ f (circleMap 0 1 t))
        (a := 0) (b := 2 * Real.pi) (z₀ := w) (-w)).symm
  have hbridge :=
    (((contDiff_circleMap (0 : ℂ) 1).of_le le_top).contDiffOn.absolutelyContinuousOnInterval
      (a := 0) (b := 2 * π)).windingNumber_comp_eq_integral_logDeriv
    (fun t _ ↦ hg _ (Metric.sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one t)))
    (fun t _ ↦ hg_sph _ (circleMap_mem_sphere 0 zero_le_one t))
  have hdiv := TauCeti.Contour.argumentPrinciple_divisor (c := (0 : ℂ)) (R := 1) zero_le_one
    hg.meromorphicOn fun z hz ↦ by
      rw [(hg z (Metric.sphere_subset_closedBall hz)).meromorphicOrderAt_eq,
        (hg z (Metric.sphere_subset_closedBall hz)).analyticOrderAt_eq_zero.mpr (hg_sph z hz)]; rfl
  rw [htr, hbridge]
  change (2 * (Real.pi : ℂ) * I)⁻¹ * circleIntegral (logDeriv g) 0 1 = _
  rw [hdiv, inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero]
  have hgb : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1) := hg.mono Metric.ball_subset_closedBall
  have hnat : ∀ z : ℂ, ((MeromorphicOn.divisor g (Metric.ball (0 : ℂ) 1) z : ℤ) : ℂ) =
      ((if z ∈ Metric.ball (0 : ℂ) 1 then analyticOrderNatAt g z else 0 : ℕ) : ℂ) := fun z ↦ by
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · simp [hz, MeromorphicOn.divisor_eq_analyticOrderNatAt hgb.meromorphicOn (hgb z hz) hz]
    · simp [hz, (MeromorphicOn.divisor g (Metric.ball 0 1)).apply_eq_zero_of_notMem hz]
  simp_rw [hnat]
  have hsupp_nat : Function.HasFiniteSupport
      (fun z : ℂ ↦ if z ∈ Metric.ball (0 : ℂ) 1 then analyticOrderNatAt g z else 0) :=
    hg.meromorphicOn.divisor_ball_support_finite.subset fun z hz ↦ by
      simp only [Function.mem_support, ne_eq] at hz ⊢
      by_cases hzb : z ∈ Metric.ball (0 : ℂ) 1
      · simpa [hzb, MeromorphicOn.divisor_eq_analyticOrderNatAt hgb.meromorphicOn (hgb z hzb) hzb]
          using hz
      · simp [hzb] at hz
  have hif : (∑ᶠ z ∈ Metric.ball (0 : ℂ) 1, analyticOrderNatAt g z) =
      ∑ᶠ z : ℂ, (if z ∈ Metric.ball (0 : ℂ) 1 then analyticOrderNatAt g z else 0) := by
    simp only [finsum_eq_if]
  rw [hif]; exact (map_finsum (Nat.castRingHom ℂ) hsupp_nat).symm

/-- **Argument principle on the closed unit disc (finite-sum form):** for any finite set `S`
inside `Metric.ball (0 : ℂ) 1` containing all solutions of `f z = w` in `Metric.ball (0 : ℂ) 1`,
`unitCircleWindingNumber f w = ∑ z ∈ S, (analyticOrderNatAt (fun u ↦ f u - w) z : ℂ)`. -/
theorem unitCircleWindingNumber_eq_sum_analyticOrderNatAt {f : ℂ → ℂ} {w : ℂ} {S : Finset ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hw : w ∉ f '' Metric.sphere (0 : ℂ) 1) (hS : ∀ z ∈ S, z ∈ Metric.ball (0 : ℂ) 1)
    (hzeros : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = w → z ∈ S) :
    unitCircleWindingNumber f w = ∑ z ∈ S, (analyticOrderNatAt (fun u ↦ f u - w) z : ℂ) := by
  rw [unitCircleWindingNumber_eq_finsum_analyticOrderNatAt hf hw]
  have hsub : Metric.ball (0 : ℂ) 1 ∩
      Function.support (fun z ↦ analyticOrderNatAt (fun u ↦ f u - w) z) ⊆ (S : Set ℂ) :=
    fun z ⟨hzb, hzs⟩ ↦ hzeros z hzb (sub_eq_zero.mp
      (apply_eq_zero_of_analyticOrderNatAt_ne_zero (f := fun u ↦ f u - w)
        (Function.mem_support.mp hzs)))
  rw [finsum_mem_eq_sum_of_subset _ hsub hS, Nat.cast_sum]

/-- For `f` analytic on `Metric.closedBall (0 : ℂ) 1`, `(unitCircleWindingNumber f w).re ≥ 0`
off `f '' Metric.sphere (0 : ℂ) 1`. -/
theorem re_unitCircleWindingNumber_nonneg {f : ℂ → ℂ} {w : ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hw : w ∉ f '' Metric.sphere (0 : ℂ) 1) : 0 ≤ (unitCircleWindingNumber f w).re := by
  rw [unitCircleWindingNumber_eq_finsum_analyticOrderNatAt hf hw, Complex.natCast_re]
  exact Nat.cast_nonneg _

/-- Off `f '' Metric.sphere (0 : ℂ) 1`, `w ∈ f '' Metric.ball (0 : ℂ) 1` iff
`unitCircleWindingNumber f w ≠ 0`. -/
theorem mem_image_ball_iff_unitCircleWindingNumber_ne_zero {f : ℂ → ℂ} {w : ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hw : w ∉ f '' Metric.sphere (0 : ℂ) 1) :
    w ∈ f '' Metric.ball (0 : ℂ) 1 ↔ unitCircleWindingNumber f w ≠ 0 := by
  rw [unitCircleWindingNumber_eq_finsum_analyticOrderNatAt hf hw, Nat.cast_ne_zero]
  have hg : AnalyticOnNhd ℂ (fun u ↦ f u - w) (Metric.closedBall (0 : ℂ) 1) :=
    hf.sub analyticOnNhd_const
  have h1 : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
  rw [ne_eq, hg.finsum_analyticOrderNatAt_ball_eq_zero_iff
    ⟨1, Metric.sphere_subset_closedBall h1, sub_ne_zero.mpr fun h ↦ hw ⟨1, h1, h⟩⟩]
  push Not; simp only [Set.mem_image, sub_eq_zero]

/-- If `f : ℂ → ℂ` is real-differentiable on `Metric.sphere (0 : ℂ) 1`, then
`f '' Metric.sphere (0 : ℂ) 1` has Lebesgue measure zero and hence empty interior. -/
theorem interior_image_sphere_eq_empty {f : ℂ → ℂ}
    (hf : DifferentiableOn ℝ f (Metric.sphere (0 : ℂ) 1)) :
    interior (f '' Metric.sphere (0 : ℂ) 1) = ∅ := by
  have hzero : volume (f '' Metric.sphere (0 : ℂ) 1) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hf
      (Measure.addHaar_sphere volume (0 : ℂ) 1)
  by_contra hne
  obtain ⟨w, hw⟩ := Set.ne_empty_iff_nonempty.mp hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior w hw
  exact (Metric.measure_ball_pos volume w hr).not_ge
    ((measure_mono (hball.trans interior_subset)).trans hzero.le)

/-- An injective holomorphic map on `Metric.ball (0 : ℂ) 1` extending continuously to
`Metric.closedBall (0 : ℂ) 1` maps the open disc and the unit circle to disjoint sets. -/
theorem disjoint_image_ball_image_sphere {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hc : ContinuousOn f (Metric.closedBall (0 : ℂ) 1))
    (hinj : Set.InjOn f (Metric.ball (0 : ℂ) 1)) :
    Disjoint (f '' Metric.ball (0 : ℂ) 1) (f '' Metric.sphere (0 : ℂ) 1) := by
  rw [Set.disjoint_left]; rintro w ⟨z₀, hz₀, rfl⟩ ⟨ζ, hζ, hfz⟩
  have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  have hζ_eq : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
  let r : ℝ := min (1 - ‖z₀‖) (dist z₀ ζ / 2)
  have hr : 0 < r := lt_min (sub_pos.mpr hz₀_lt) (half_pos (dist_pos.mpr fun h ↦ by
    rw [h, hζ_eq] at hz₀_lt; exact lt_irrefl 1 hz₀_lt))
  have hball_sub := ball_subset_unitBall (z := z₀) (r := r) (min_le_left _ _)
  have hV_open := TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball
    (hd.mono hball_sub) (hinj.mono hball_sub)
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhdsWithin_iff.mp (Filter.inter_mem self_mem_nhdsWithin
    ((hc ζ (Metric.sphere_subset_closedBall hζ))
      (hV_open.mem_nhds (hfz ▸ ⟨z₀, Metric.mem_ball_self hr, rfl⟩))))
  let t : ℝ := min (ρ / 2) (min (r / 2) (1 / 2))
  have ht_pos : 0 < t := lt_min (half_pos hρ) (lt_min (half_pos hr) (by norm_num))
  have ht_lt_one : t < 1 := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  let z' : ℂ := ((1 - t : ℝ) : ℂ) * ζ
  have hz'_ball : z' ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; simp only [z', norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr ht_lt_one), hζ_eq, mul_one]; linarith
  have hdist_z' : dist z' ζ = t := by
    rw [dist_eq_norm, show z' - ζ = ((-(t : ℝ) : ℝ) : ℂ) * ζ by dsimp [z']; push_cast; ring]
    simp [abs_of_pos ht_pos, hζ_eq]
  obtain ⟨z'', hz'', hfz''⟩ := (hρ_sub ⟨by
    rw [Metric.mem_ball, hdist_z']; exact (min_le_left _ _).trans_lt (half_lt_self hρ),
    Metric.ball_subset_closedBall hz'_ball⟩).2
  rw [hinj (hball_sub hz'') hz'_ball hfz''] at hz''
  have h2 : dist z' ζ < r := hdist_z'.symm ▸ (min_le_right _ _).trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self hr))
  linarith [dist_triangle z₀ z' ζ, min_le_right (1 - ‖z₀‖) (dist z₀ ζ / 2),
    show dist z₀ z' < r by rw [dist_comm]; exact hz'']

section WindingUnivalence

variable {f : ℂ → ℂ}

/-- **Boundary winding-number univalence criterion:** if `f` is analytic on
`Metric.closedBall (0 : ℂ) 1`, non-constant on `Metric.ball (0 : ℂ) 1`, and satisfies
`(unitCircleWindingNumber f w).re ≤ 1` off `f '' Metric.sphere (0 : ℂ) 1`, then `f` is injective
on `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_ball_of_re_unitCircleWindingNumber_le_one
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hnc : ¬ Set.EqOn f (fun _ ↦ f 0) (Metric.ball (0 : ℂ) 1))
    (hle : ∀ w ∉ f '' Metric.sphere (0 : ℂ) 1, (unitCircleWindingNumber f w).re ≤ 1) :
    Set.InjOn f (Metric.ball (0 : ℂ) 1) := by
  intro z₁ hz₁ z₂ hz₂ hfz; by_contra hne
  have hfb : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1) := hf.mono Metric.ball_subset_closedBall
  have hnhds_map : ∀ z ∈ Metric.ball (0 : ℂ) 1, 𝓝 (f z) ≤ Filter.map f (𝓝 z) := fun z hz ↦
    (hfb z hz).eventually_constant_or_nhds_le_map_nhds.resolve_left fun hconst ↦ hnc fun u hu ↦ by
      have heq := hfb.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_ball (0 : ℂ) 1).isPreconnected hz hconst
      rw [heq hu, heq (Metric.mem_ball_self one_pos)]
  let r : ℝ := min (min (1 - ‖z₁‖) (1 - ‖z₂‖)) (dist z₁ z₂ / 2)
  have hr : 0 < r := lt_min
    (lt_min (sub_pos.mpr (mem_ball_zero_iff.mp hz₁)) (sub_pos.mpr (mem_ball_zero_iff.mp hz₂)))
    (half_pos (dist_pos.mpr hne))
  have hU₁ := ball_subset_unitBall (z := z₁) (r := r) ((min_le_left _ _).trans (min_le_left _ _))
  have hU₂ := ball_subset_unitBall (z := z₂) (r := r) ((min_le_left _ _).trans (min_le_right _ _))
  have hdisj : Disjoint (Metric.ball z₁ r) (Metric.ball z₂ r) :=
    Set.disjoint_left.mpr fun z h1 h2 ↦ by
      rw [Metric.mem_ball, dist_comm] at h1; rw [Metric.mem_ball] at h2
      linarith [dist_triangle z₁ z z₂, min_le_right (min (1 - ‖z₁‖) (1 - ‖z₂‖)) (dist z₁ z₂ / 2)]
  have hV_nhds : (f '' Metric.ball z₁ r) ∩ (f '' Metric.ball z₂ r) ∈ 𝓝 (f z₁) := Filter.inter_mem
    (hnhds_map z₁ hz₁ (Filter.image_mem_map (Metric.ball_mem_nhds z₁ hr)))
    (hfz ▸ hnhds_map z₂ hz₂ (Filter.image_mem_map (Metric.ball_mem_nhds z₂ hr)))
  have hV_not_sub : ¬ (f '' Metric.ball z₁ r) ∩ (f '' Metric.ball z₂ r) ⊆
      f '' Metric.sphere (0 : ℂ) 1 := fun hsub ↦ by
    have hmem := mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hV_nhds hsub)
    rwa [interior_image_sphere_eq_empty
      ((hf.mono Metric.sphere_subset_closedBall).differentiableOn.restrictScalars ℝ)] at hmem
  obtain ⟨w, ⟨⟨ζ₁, hζ₁, hfw₁⟩, ⟨ζ₂, hζ₂, hfw₂⟩⟩, hw_off⟩ := Set.not_subset.mp hV_not_sub
  have hζ_ne : ζ₁ ≠ ζ₂ := fun h ↦ Set.disjoint_left.mp hdisj hζ₁ (h ▸ hζ₂)
  let g : ℂ → ℂ := fun u ↦ f u - w
  have hg : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) 1) := hf.sub analyticOnNhd_const
  have h1 : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
  have hg1 : g 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hw_off ⟨1, h1, h⟩
  obtain ⟨S, hS_iff, hS_sum⟩ :=
    hg.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum (Metric.sphere_subset_closedBall h1) hg1
  have hord_pos : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, g ζ = 0 → 1 ≤ analyticOrderNatAt g ζ :=
    fun ζ hζ hgζ ↦ Nat.pos_of_ne_zero (by
      have htop : analyticOrderAt g ζ ≠ ⊤ :=
        hg.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall (0 : ℂ) 1).isPreconnected
          (Metric.sphere_subset_closedBall h1) (Metric.ball_subset_closedBall hζ)
          (by simp [(hg 1 (Metric.sphere_subset_closedBall h1)).analyticOrderAt_eq_zero.mpr hg1])
      simp [analyticOrderNatAt, ENat.toNat_eq_zero, htop,
        (hg ζ (Metric.ball_subset_closedBall hζ)).analyticOrderAt_eq_zero, hgζ])
  have hpair_sub : ({ζ₁, ζ₂} : Finset ℂ) ⊆ S := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx <;> rw [hx]
    · exact (hS_iff ζ₁).mpr ⟨hU₁ hζ₁, sub_eq_zero.mpr hfw₁⟩
    · exact (hS_iff ζ₂).mpr ⟨hU₂ hζ₂, sub_eq_zero.mpr hfw₂⟩
  have hsum_ge_two : 2 ≤ ∑ z ∈ S, analyticOrderNatAt g z := calc
    2 ≤ analyticOrderNatAt g ζ₁ + analyticOrderNatAt g ζ₂ := Nat.add_le_add
        (hord_pos ζ₁ (hU₁ hζ₁) (sub_eq_zero.mpr hfw₁))
        (hord_pos ζ₂ (hU₂ hζ₂) (sub_eq_zero.mpr hfw₂))
    _ = ∑ z ∈ ({ζ₁, ζ₂} : Finset ℂ), analyticOrderNatAt g z := (Finset.sum_pair hζ_ne).symm
    _ ≤ ∑ z ∈ S, analyticOrderNatAt g z :=
      Finset.sum_le_sum_of_subset_of_nonneg hpair_sub fun _ _ _ ↦ Nat.zero_le _
  have hw_re := hle w hw_off
  rw [unitCircleWindingNumber_eq_finsum_analyticOrderNatAt hf hw_off, Complex.natCast_re,
    hS_sum] at hw_re
  linarith [show (2 : ℝ) ≤ (∑ z ∈ S, analyticOrderNatAt g z : ℕ) by exact_mod_cast hsum_ge_two]

/-- Normalized schlicht criterion from the boundary winding-number bound. -/
theorem isSchlicht_of_re_unitCircleWindingNumber_le_one
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1)) (h0 : f 0 = 0) (hd0 : deriv f 0 = 1)
    (hle : ∀ w ∉ f '' Metric.sphere (0 : ℂ) 1, (unitCircleWindingNumber f w).re ≤ 1) :
    IsSchlicht f := by
  have hnc : ¬ Set.EqOn f (fun _ ↦ f 0) (Metric.ball (0 : ℂ) 1) := fun heq ↦ by
    have hder := (heq.eventuallyEq_of_mem
      (isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).deriv_eq (x := 0)
    rw [hd0, deriv_const] at hder; exact one_ne_zero hder
  exact isSchlicht_iff.mpr ⟨(hf.mono Metric.ball_subset_closedBall).differentiableOn,
    injOn_ball_of_re_unitCircleWindingNumber_le_one hf hnc hle, h0, hd0⟩

section InteriorDomain

variable (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
  (hnc : ¬ Set.EqOn f (fun _ ↦ f 0) (Metric.ball (0 : ℂ) 1))
  (hle : ∀ w ∉ f '' Metric.sphere (0 : ℂ) 1, (unitCircleWindingNumber f w).re ≤ 1)
include hf hnc hle

/-- Under the boundary winding-number hypotheses, `f '' Metric.ball 0 1 = windingInterior f`. -/
theorem image_ball_eq_windingInterior : f '' Metric.ball (0 : ℂ) 1 = windingInterior f := by
  have hdisj := disjoint_image_ball_image_sphere
    (hf.mono Metric.ball_subset_closedBall).differentiableOn hf.continuousOn
    (injOn_ball_of_re_unitCircleWindingNumber_le_one hf hnc hle)
  ext w; rw [mem_windingInterior_iff]
  constructor
  · intro hw_img
    have hw_off : w ∉ f '' Metric.sphere (0 : ℂ) 1 := Set.disjoint_left.mp hdisj hw_img
    refine ⟨hw_off, ?_⟩
    have hne0 := (mem_image_ball_iff_unitCircleWindingNumber_ne_zero hf hw_off).mp hw_img
    have hre := hle w hw_off
    rw [unitCircleWindingNumber_eq_finsum_analyticOrderNatAt hf hw_off] at hne0 hre ⊢
    rw [Nat.cast_ne_zero] at hne0; rw [Complex.natCast_re] at hre
    have hle1 : (∑ᶠ z ∈ Metric.ball (0 : ℂ) 1, analyticOrderNatAt (fun u ↦ f u - w) z) ≤ 1 := by
      exact_mod_cast hre
    rw [show (∑ᶠ z ∈ Metric.ball (0 : ℂ) 1, analyticOrderNatAt (fun u ↦ f u - w) z) = 1 by omega,
      Nat.cast_one]
  · rintro ⟨hw_off, hw1⟩
    exact (mem_image_ball_iff_unitCircleWindingNumber_ne_zero hf hw_off).mpr (hw1 ▸ one_ne_zero)

/-- `f` maps `Metric.ball (0 : ℂ) 1` bijectively onto `Complex.windingInterior f`. -/
theorem bijOn_ball_windingInterior : Set.BijOn f (Metric.ball (0 : ℂ) 1) (windingInterior f) :=
  image_ball_eq_windingInterior hf hnc hle ▸
    (injOn_ball_of_re_unitCircleWindingNumber_le_one hf hnc hle).bijOn_image

/-- `Complex.windingInterior f` is open. -/
theorem isOpen_windingInterior : IsOpen (windingInterior f) :=
  image_ball_eq_windingInterior hf hnc hle ▸
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball
      (hf.mono Metric.ball_subset_closedBall).differentiableOn
      (injOn_ball_of_re_unitCircleWindingNumber_le_one hf hnc hle)

/-- `Complex.windingInterior f` is connected. -/
theorem isConnected_windingInterior : IsConnected (windingInterior f) :=
  image_ball_eq_windingInterior hf hnc hle ▸
    ((convex_ball (0 : ℂ) 1).isConnected (Metric.nonempty_ball.mpr one_pos)).image f
      (hf.mono Metric.ball_subset_closedBall).continuousOn

/-- `Complex.windingInterior f` is simply connected. -/
theorem isSimplyConnected_windingInterior : IsSimplyConnected (windingInterior f) := by
  have : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace (Metric.nonempty_ball.mpr one_pos)
  exact image_ball_eq_windingInterior hf hnc hle ▸
    TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn isOpen_ball
      (SimplyConnectedSpace.ofContractible _)
      (hf.mono Metric.ball_subset_closedBall).differentiableOn
      (injOn_ball_of_re_unitCircleWindingNumber_le_one hf hnc hle)

/-- `closure (windingInterior f) = f '' Metric.closedBall (0 : ℂ) 1`. -/
theorem closure_windingInterior_eq_image_closedBall :
    closure (windingInterior f) = f '' Metric.closedBall (0 : ℂ) 1 := by
  rw [← image_ball_eq_windingInterior hf hnc hle]
  exact Set.Subset.antisymm (closure_minimal (Set.image_mono Metric.ball_subset_closedBall)
      ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hf.continuousOn).isClosed)
    (by rw [← closure_ball (0 : ℂ) one_ne_zero]
        exact (hf.continuousOn.mono (by rw [closure_ball (0 : ℂ) one_ne_zero])).image_closure)

/-- `frontier (windingInterior f) = f '' Metric.sphere (0 : ℂ) 1`. -/
theorem frontier_windingInterior_eq_image_sphere :
    frontier (windingInterior f) = f '' Metric.sphere (0 : ℂ) 1 := by
  have hdisj := disjoint_image_ball_image_sphere
    (hf.mono Metric.ball_subset_closedBall).differentiableOn hf.continuousOn
    (injOn_ball_of_re_unitCircleWindingNumber_le_one hf hnc hle)
  rw [frontier, (isOpen_windingInterior hf hnc hle).interior_eq,
    closure_windingInterior_eq_image_closedBall hf hnc hle,
    ← image_ball_eq_windingInterior hf hnc hle, ← Metric.ball_union_sphere, Set.image_union,
    Set.union_sdiff_cancel_left (Set.disjoint_iff.mp hdisj)]

/-- Homeomorphism between `Metric.ball (0 : ℂ) 1` and `Complex.windingInterior f`. -/
noncomputable def homeomorphBallWindingInterior : Metric.ball (0 : ℂ) 1 ≃ₜ windingInterior f :=
  DifferentiableOn.toHomeomorphOfBijOn (hf.mono Metric.ball_subset_closedBall).differentiableOn
    isOpen_ball (bijOn_ball_windingInterior hf hnc hle)

/-- Definitional formula for `Complex.homeomorphBallWindingInterior`. -/
theorem homeomorphBallWindingInterior_def :
    homeomorphBallWindingInterior hf hnc hle =
      DifferentiableOn.toHomeomorphOfBijOn (hf.mono Metric.ball_subset_closedBall).differentiableOn
        isOpen_ball (bijOn_ball_windingInterior hf hnc hle) := by rfl

/-- Evaluation of `Complex.homeomorphBallWindingInterior` in `ℂ`. -/
@[simp, grind =]
theorem homeomorphBallWindingInterior_apply (z : Metric.ball (0 : ℂ) 1) :
    ((homeomorphBallWindingInterior hf hnc hle z : windingInterior f) : ℂ) = f z :=
  DifferentiableOn.toHomeomorphOfBijOn_apply
    (hf.mono Metric.ball_subset_closedBall).differentiableOn isOpen_ball
    (bijOn_ball_windingInterior hf hnc hle) z

/-- Evaluation of the inverse of `Complex.homeomorphBallWindingInterior` in `ℂ`. -/
@[simp, grind =]
theorem homeomorphBallWindingInterior_symm_apply (w : windingInterior f) :
    (((homeomorphBallWindingInterior hf hnc hle).symm w : Metric.ball (0 : ℂ) 1) : ℂ) =
      Function.invFunOn f (Metric.ball (0 : ℂ) 1) w :=
  DifferentiableOn.toHomeomorphOfBijOn_symm_apply
    (hf.mono Metric.ball_subset_closedBall).differentiableOn isOpen_ball
    (bijOn_ball_windingInterior hf hnc hle) w

/-- `f` is conformal at every point of `Metric.ball (0 : ℂ) 1`. -/
theorem conformalAt_of_re_unitCircleWindingNumber_le_one {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ConformalAt f z :=
  DifferentiableOn.conformalAt_of_isOpen_of_injOn
    (hf.mono Metric.ball_subset_closedBall).differentiableOn isOpen_ball
    (injOn_ball_of_re_unitCircleWindingNumber_le_one hf hnc hle) hz

/-- `Function.invFunOn f (Metric.ball (0 : ℂ) 1)` is holomorphic on `Complex.windingInterior f`. -/
theorem differentiableOn_invFunOn_windingInterior :
    DifferentiableOn ℂ (Function.invFunOn f (Metric.ball (0 : ℂ) 1)) (windingInterior f) :=
  image_ball_eq_windingInterior hf hnc hle ▸ DifferentiableOn.invFunOn
    (hf.mono Metric.ball_subset_closedBall).differentiableOn isOpen_ball
    (injOn_ball_of_re_unitCircleWindingNumber_le_one hf hnc hle)

/-- `Function.invFunOn f (Metric.ball (0 : ℂ) 1)` is conformal on `Complex.windingInterior f`. -/
theorem conformalAt_invFunOn_windingInterior {w : ℂ} (hw : w ∈ windingInterior f) :
    ConformalAt (Function.invFunOn f (Metric.ball (0 : ℂ) 1)) w := by
  have h := DifferentiableOn.conformalAt_toOpenPartialHomeomorph_symm
    (hf.mono Metric.ball_subset_closedBall).differentiableOn isOpen_ball
    (injOn_ball_of_re_unitCircleWindingNumber_le_one hf hnc hle)
    (image_ball_eq_windingInterior hf hnc hle ▸ hw)
  rwa [DifferentiableOn.toOpenPartialHomeomorph_coe_symm] at h

end InteriorDomain

end WindingUnivalence

end Complex
