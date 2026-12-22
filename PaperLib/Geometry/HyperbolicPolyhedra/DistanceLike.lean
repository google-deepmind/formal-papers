module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Hyperbolic Distance-Like Functions and Link-Triangle Angle Calculus

Real-analytic infrastructure for hyperbolic distance-like profiles
$\rho(x) = \mathrm{arsinh}(b \cosh(x - a))$, concave piecewise distance-like functions,
lower-boundary profiles $\sigma(x) = \mathrm{artanh}(b \cosh(x - a))$, and Euclidean link-triangle
angle calculus.

## Main declarations

* `TauCeti.Hyperboloid.distanceLike`, `TauCeti.Hyperboloid.IsDistanceLike`: distance-like profiles,
  smoothness, derivative, $1$-Lipschitz bound, asymptotics at $\pm\infty$, non-periodicity,
  crossing uniqueness, derivative comparison, and shared-asymptotic comparison.
* `TauCeti.Hyperboloid.PiecewiseDistanceLike`, `TauCeti.Hyperboloid.PiecewiseDistanceLike.eval`,
  `TauCeti.Hyperboloid.PiecewiseDistanceLike.pieceClosedInterval`: concave piecewise distance-like
  functions, piece domination off intervals, and comparison/rigidity under shared asymptotics.
* `TauCeti.Hyperboloid.lowerDistanceLikeDomain`, `TauCeti.Hyperboloid.lowerDistanceLike`:
  lower-boundary profiles $\sigma(x) = \mathrm{artanh}(b \cosh(x - a))$, derivative, crossing
  uniqueness, and derivative ordering.
* `TauCeti.Hyperboloid.linkTriangleCos`, `TauCeti.Hyperboloid.linkTriangleAngle`: Euclidean triangle
  cosine and angle, angle-sum identity, cotangent partial derivatives, smoothness, and uniform
  small-angle upper bound.
* `TauCeti.Hyperboloid.exists_isDistanceLike`, `TauCeti.Hyperboloid.exists_not_isDistanceLike`,
  `TauCeti.Hyperboloid.examplePiecewiseDistanceLike`,
  `TauCeti.Hyperboloid.linkTriangleAngle_equilateral`: non-vacuity and non-tautology witnesses.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace TauCeti.Hyperboloid

private lemma cosh_cross_sub (a₁ a₂ x y : ℝ) :
    Real.cosh (y - a₁) * Real.cosh (x - a₂) - Real.cosh (x - a₁) * Real.cosh (y - a₂) =
      Real.sinh (y - x) * Real.sinh (a₂ - a₁) := by
  have h1 := Real.cosh_add (y - x) (x - a₁); have h2 := Real.cosh_add (y - x) (x - a₂)
  have h3 := Real.sinh_sub (x - a₁) (x - a₂)
  rw [sub_add_sub_cancel] at h1 h2; rw [show (x - a₁) - (x - a₂) = a₂ - a₁ by ring] at h3
  rw [h1, h2, h3]; ring

private lemma eq_of_mul_cosh_eq {a₁ b₁ a₂ b₂ x y : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hne : (a₁, b₁) ≠ (a₂, b₂)) (hx : b₁ * Real.cosh (x - a₁) = b₂ * Real.cosh (x - a₂))
    (hy : b₁ * Real.cosh (y - a₁) = b₂ * Real.cosh (y - a₂)) : x = y := by
  by_cases ha : a₁ = a₂
  · subst ha; exact False.elim (hne (Prod.ext rfl (mul_right_cancel₀ (Real.cosh_pos _).ne' hx)))
  · have hprod : b₁ * b₂ * (Real.cosh (y - a₁) * Real.cosh (x - a₂) -
        Real.cosh (x - a₁) * Real.cosh (y - a₂)) = 0 := by
      linear_combination b₂ * Real.cosh (x - a₂) * hy - b₂ * Real.cosh (y - a₂) * hx
    rw [cosh_cross_sub] at hprod
    have hsinh := (mul_eq_zero.mp hprod).resolve_left (mul_pos hb₁ hb₂).ne'
    exact (sub_eq_zero.mp (Real.sinh_eq_zero.mp ((mul_eq_zero.mp hsinh).resolve_right
      fun h0 ↦ ha (sub_eq_zero.mp (Real.sinh_eq_zero.mp h0)).symm))).symm

private lemma mul_cosh_sub_of_eq {a₁ b₁ a₂ b₂ x₀ x : ℝ}
    (heq : b₁ * Real.cosh (x₀ - a₁) = b₂ * Real.cosh (x₀ - a₂)) :
    Real.cosh (x₀ - a₂) * (b₁ * Real.cosh (x - a₁) - b₂ * Real.cosh (x - a₂)) =
      b₁ * Real.sinh (x - x₀) * Real.sinh (a₂ - a₁) := by
  linear_combination b₁ * cosh_cross_sub a₁ a₂ x₀ x + Real.cosh (x - a₂) * heq

private lemma two_mul_cosh_sub_mul_cosh (a₁ b₁ a₂ b₂ x : ℝ) :
    2 * (b₁ * Real.cosh (x - a₁) - b₂ * Real.cosh (x - a₂)) =
      (b₁ * Real.exp (-a₁) - b₂ * Real.exp (-a₂)) * Real.exp x +
        (b₁ * Real.exp a₁ - b₂ * Real.exp a₂) * Real.exp (-x) := by
  have e1 := fun a : ℝ ↦ show Real.exp (x - a) = Real.exp (-a) * Real.exp x by
    rw [sub_eq_add_neg, Real.exp_add, mul_comm]
  have e2 := fun a : ℝ ↦ show Real.exp (-(x - a)) = Real.exp a * Real.exp (-x) by
    rw [neg_sub, sub_eq_add_neg, Real.exp_add]
  rw [Real.cosh_eq, Real.cosh_eq, e1, e2, e1, e2]; ring

/-! ### Hyperbolic distance-like functions -/

section DistanceLike

/-- The hyperbolic distance-like profile `x ↦ arsinh (b * cosh (x - a))`. -/
noncomputable def distanceLike (a b x : ℝ) : ℝ := Real.arsinh (b * Real.cosh (x - a))

theorem distanceLike_def (a b x : ℝ) :
    distanceLike a b x = Real.arsinh (b * Real.cosh (x - a)) := rfl

@[simp, grind =] theorem sinh_distanceLike (a b x : ℝ) :
    Real.sinh (distanceLike a b x) = b * Real.cosh (x - a) := Real.sinh_arsinh _

@[simp, grind =] theorem distanceLike_zero_right (a x : ℝ) : distanceLike a 0 x = 0 := by
  simp [distanceLike_def]

/-- A distance-like function with positive amplitude `b > 0` is strictly positive everywhere. -/
theorem distanceLike_pos {a b : ℝ} (hb : 0 < b) (x : ℝ) : 0 < distanceLike a b x :=
  Real.arsinh_pos_iff.mpr (mul_pos hb (Real.cosh_pos _))

/-- Reflecting the argument around `L / 2` reflects the center parameter `a` around `L / 2`. -/
theorem distanceLike_reflect (a b L x : ℝ) :
    distanceLike a b (L - x) = distanceLike (L - a) b x := by
  simp only [distanceLike_def, show L - x - a = -(x - (L - a)) by ring, Real.cosh_neg]

theorem distanceLike_eq_iff {a₁ b₁ a₂ b₂ x : ℝ} : distanceLike a₁ b₁ x = distanceLike a₂ b₂ x ↔
    b₁ * Real.cosh (x - a₁) = b₂ * Real.cosh (x - a₂) := Real.arsinh_inj

theorem distanceLike_lt_iff {a₁ b₁ a₂ b₂ x : ℝ} : distanceLike a₁ b₁ x < distanceLike a₂ b₂ x ↔
    b₁ * Real.cosh (x - a₁) < b₂ * Real.cosh (x - a₂) := Real.arsinh_lt_arsinh

theorem distanceLike_le_iff {a₁ b₁ a₂ b₂ x : ℝ} : distanceLike a₁ b₁ x ≤ distanceLike a₂ b₂ x ↔
    b₁ * Real.cosh (x - a₁) ≤ b₂ * Real.cosh (x - a₂) := Real.arsinh_le_arsinh

/-- Predicate characterizing functions of the form `x ↦ arsinh (b * cosh (x - a))` with `0 < b`. -/
def IsDistanceLike (ρ : ℝ → ℝ) : Prop := ∃ a b, 0 < b ∧ ρ = distanceLike a b

@[simp, grind =] theorem isDistanceLike_iff {ρ : ℝ → ℝ} :
    IsDistanceLike ρ ↔ ∃ a b, 0 < b ∧ ρ = distanceLike a b := Iff.rfl

/-- Every `distanceLike a b` with `0 < b` satisfies `IsDistanceLike`. -/
theorem isDistanceLike_distanceLike (a : ℝ) {b : ℝ} (hb : 0 < b) :
    IsDistanceLike (distanceLike a b) := ⟨a, b, hb, rfl⟩

/-- Every distance-like function is `C^n` (in particular smooth and real-analytic) on `ℝ`. -/
@[fun_prop] theorem contDiff_distanceLike {n : WithTop ℕ∞} (a b : ℝ) :
    ContDiff ℝ n (distanceLike a b) := Real.contDiff_arsinh.comp
  (contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_id.sub contDiff_const)))

/-- Every distance-like function is continuous on `ℝ`. -/
@[continuity, fun_prop] theorem continuous_distanceLike (a b : ℝ) : Continuous (distanceLike a b) :=
  (contDiff_distanceLike (n := 0) a b).continuous

/-- Exact first derivative of `distanceLike a b` at any `x : ℝ`. -/
theorem hasDerivAt_distanceLike (a b x : ℝ) : HasDerivAt (distanceLike a b)
    (b * Real.sinh (x - a) / √((b * Real.cosh (x - a)) ^ 2 + 1)) x := by
  unfold distanceLike
  simpa [smul_eq_mul, add_comm (1 : ℝ), div_eq_inv_mul] using
    (((hasDerivAt_id x).sub_const a).cosh.const_mul b).arsinh

/-- Derivative formula for `distanceLike a b`. -/
theorem deriv_distanceLike (a b x : ℝ) :
    deriv (distanceLike a b) x = b * Real.sinh (x - a) / √((b * Real.cosh (x - a)) ^ 2 + 1) :=
  (hasDerivAt_distanceLike a b x).deriv

/-- The slope of any distance-like function is strictly bounded in absolute value by `1`. -/
theorem abs_deriv_distanceLike_lt_one (a b x : ℝ) : |deriv (distanceLike a b) x| < 1 := by
  have hden : 0 < √((b * Real.cosh (x - a)) ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [deriv_distanceLike, abs_div, abs_of_pos hden, div_lt_one hden]
  refine (sq_lt_sq₀ (abs_nonneg _) hden.le).mp ?_
  rw [sq_abs, Real.sq_sqrt (by positivity)]
  nlinarith [Real.cosh_sq_sub_sinh_sq (x - a), sq_nonneg b]

/-- Every distance-like function is `1`-Lipschitz: `|ρ(x) - ρ(y)| ≤ |x - y|`. -/
theorem abs_distanceLike_sub_le (a b x y : ℝ) :
    |distanceLike a b x - distanceLike a b y| ≤ |x - y| := by
  have hle (u v : ℝ) (huv : u ≤ v) : |distanceLike a b v - distanceLike a b u| ≤ v - u :=
    (eq_or_lt_of_le huv).elim (fun h ↦ by simp [h]) fun hlt ↦ by
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (distanceLike a b)
        (deriv (distanceLike a b)) hlt (continuous_distanceLike a b).continuousOn
        fun z _ ↦ (deriv_distanceLike a b z).symm ▸ hasDerivAt_distanceLike a b z
      have hd := hc ▸ abs_deriv_distanceLike_lt_one a b c
      rw [abs_div, abs_of_pos (sub_pos.mpr hlt), div_lt_one (sub_pos.mpr hlt)] at hd; exact hd.le
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy), abs_sub_comm]; exact hle x y hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]; exact hle y x hyx

/-- Lower bound from the `1`-Lipschitz property: `ρ(y) - |x - y| ≤ ρ(x)`. -/
theorem distanceLike_ge_sub_abs (a b x y : ℝ) :
    distanceLike a b y - |x - y| ≤ distanceLike a b x := by
  linarith [(abs_sub_le_iff.mp (abs_distanceLike_sub_le a b x y)).2]

/-- Asymptotic behavior at `+∞`: `2 * exp (-x) * sinh (distanceLike a b x) → b * exp (-a)`. -/
theorem tendsto_two_mul_exp_neg_mul_sinh_distanceLike_atTop (a b : ℝ) :
    Tendsto (fun x ↦ 2 * Real.exp (-x) * Real.sinh (distanceLike a b x))
      atTop (𝓝 (b * Real.exp (-a))) := by
  have heq : (fun x ↦ 2 * Real.exp (-x) * Real.sinh (distanceLike a b x)) =
      fun x ↦ b * (Real.exp (-a) + Real.exp (a - 2 * x)) := funext fun x ↦ by
    have h1 : Real.exp (-x) * Real.exp (x - a) = Real.exp (-a) := by rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp (-x) * Real.exp (-(x - a)) = Real.exp (a - 2 * x) := by
      rw [← Real.exp_add]; ring_nf
    rw [sinh_distanceLike, Real.cosh_eq]; linear_combination b * h1 + b * h2
  have hlin : Tendsto (fun x : ℝ ↦ a - 2 * x) atTop atBot := by
    simpa [sub_eq_add_neg, neg_mul] using (tendsto_const_nhds (x := a)).add_atBot
      (Tendsto.const_mul_atTop_of_neg (show (-2 : ℝ) < 0 by norm_num) tendsto_id)
  rw [heq]; simpa using (tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp hlin)).const_mul b

/-- Asymptotic behavior at `-∞`: `2 * exp x * sinh (distanceLike a b x) → b * exp a`. -/
theorem tendsto_two_mul_exp_mul_sinh_distanceLike_atBot (a b : ℝ) :
    Tendsto (fun x ↦ 2 * Real.exp x * Real.sinh (distanceLike a b x))
      atBot (𝓝 (b * Real.exp a)) := by
  have h := (tendsto_two_mul_exp_neg_mul_sinh_distanceLike_atTop (-a) b).comp
    tendsto_neg_atBot_atTop
  have heq : ((fun x ↦ 2 * Real.exp (-x) * Real.sinh (distanceLike (-a) b x)) ∘ Neg.neg) =
      fun x ↦ 2 * Real.exp x * Real.sinh (distanceLike a b x) := funext fun x ↦ by
    simp only [Function.comp_apply, neg_neg, sinh_distanceLike,
      show -x - -a = -(x - a) by ring, Real.cosh_neg]
  rw [heq] at h; simpa [neg_neg] using h

/-- Two distinct distance-like functions with positive amplitudes agree at most once on `ℝ`. -/
theorem eq_of_distanceLike_eq {a₁ b₁ a₂ b₂ x y : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hne : (a₁, b₁) ≠ (a₂, b₂)) (hx : distanceLike a₁ b₁ x = distanceLike a₂ b₂ x)
    (hy : distanceLike a₁ b₁ y = distanceLike a₂ b₂ y) : x = y :=
  eq_of_mul_cosh_eq hb₁ hb₂ hne (distanceLike_eq_iff.mp hx) (distanceLike_eq_iff.mp hy)

/-- The coincidence locus of two distinct distance-like functions is a subsingleton. -/
theorem subsingleton_setOf_distanceLike_eq {a₁ b₁ a₂ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hne : (a₁, b₁) ≠ (a₂, b₂)) : {x | distanceLike a₁ b₁ x = distanceLike a₂ b₂ x}.Subsingleton :=
  fun _ hx _ hy ↦ eq_of_distanceLike_eq hb₁ hb₂ hne hx hy

/-- If two distance-like functions agree at `x₀` and `a₁ < a₂`, then `ρ₁ < ρ₂` on `(-∞, x₀)`. -/
theorem distanceLike_lt_of_eq_of_a_lt_of_lt {a₁ b₁ a₂ b₂ x₀ x : ℝ} (hb₁ : 0 < b₁)
    (heq : distanceLike a₁ b₁ x₀ = distanceLike a₂ b₂ x₀) (ha : a₁ < a₂) (hx : x < x₀) :
    distanceLike a₁ b₁ x < distanceLike a₂ b₂ x := by
  rw [distanceLike_lt_iff]
  have hneg := mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg hb₁ (Real.sinh_neg_iff.mpr (sub_neg.mpr hx)))
    (Real.sinh_pos_iff.mpr (sub_pos.mpr ha))
  nlinarith [Real.cosh_pos (x₀ - a₂), mul_cosh_sub_of_eq (x := x) (distanceLike_eq_iff.mp heq)]

/-- If two distance-like functions agree at `x₀` and `a₁ < a₂`, then `ρ₂ < ρ₁` on `(x₀, +∞)`. -/
theorem distanceLike_lt_of_eq_of_a_lt_of_gt {a₁ b₁ a₂ b₂ x₀ x : ℝ} (hb₁ : 0 < b₁)
    (heq : distanceLike a₁ b₁ x₀ = distanceLike a₂ b₂ x₀) (ha : a₁ < a₂) (hx : x₀ < x) :
    distanceLike a₂ b₂ x < distanceLike a₁ b₁ x := by
  rw [distanceLike_lt_iff]
  have hpos := mul_pos (mul_pos hb₁ (Real.sinh_pos_iff.mpr (sub_pos.mpr hx)))
    (Real.sinh_pos_iff.mpr (sub_pos.mpr ha))
  nlinarith [Real.cosh_pos (x₀ - a₂), mul_cosh_sub_of_eq (x := x) (distanceLike_eq_iff.mp heq)]

private lemma a_ne_of_distanceLike_eq {a₁ b₁ a₂ b₂ x₀ : ℝ} (hne : (a₁, b₁) ≠ (a₂, b₂))
    (heq : distanceLike a₁ b₁ x₀ = distanceLike a₂ b₂ x₀) : a₁ ≠ a₂ := fun h ↦
  hne (Prod.ext h (mul_right_cancel₀ (Real.cosh_pos _).ne' (h ▸ distanceLike_eq_iff.mp heq)))

/-- Sign constancy to the left of a crossing point `x₀` of two distinct distance-like functions. -/
theorem distanceLike_const_sign_Iio {a₁ b₁ a₂ b₂ x₀ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hne : (a₁, b₁) ≠ (a₂, b₂)) (heq : distanceLike a₁ b₁ x₀ = distanceLike a₂ b₂ x₀) :
    (∀ x ∈ Iio x₀, distanceLike a₁ b₁ x < distanceLike a₂ b₂ x) ∨
      (∀ x ∈ Iio x₀, distanceLike a₂ b₂ x < distanceLike a₁ b₁ x) :=
  (lt_or_gt_of_ne (a_ne_of_distanceLike_eq hne heq)).imp
    (fun hlt _ hx ↦ distanceLike_lt_of_eq_of_a_lt_of_lt hb₁ heq hlt hx)
    (fun hgt _ hx ↦ distanceLike_lt_of_eq_of_a_lt_of_lt hb₂ heq.symm hgt hx)

/-- Sign constancy to the right of a crossing point `x₀` of two distinct distance-like functions. -/
theorem distanceLike_const_sign_Ioi {a₁ b₁ a₂ b₂ x₀ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hne : (a₁, b₁) ≠ (a₂, b₂)) (heq : distanceLike a₁ b₁ x₀ = distanceLike a₂ b₂ x₀) :
    (∀ x ∈ Ioi x₀, distanceLike a₁ b₁ x < distanceLike a₂ b₂ x) ∨
      (∀ x ∈ Ioi x₀, distanceLike a₂ b₂ x < distanceLike a₁ b₁ x) :=
  (lt_or_gt_of_ne (a_ne_of_distanceLike_eq hne heq)).symm.imp
    (fun hgt _ hx ↦ distanceLike_lt_of_eq_of_a_lt_of_gt hb₂ heq.symm hgt hx)
    (fun hlt _ hx ↦ distanceLike_lt_of_eq_of_a_lt_of_gt hb₁ heq hlt hx)

/-- At a crossing point `x₀`, comparing derivatives is equivalent to comparing `tanh (x₀ - aᵢ)`. -/
theorem deriv_distanceLike_lt_iff_tanh_lt {a₁ b₁ a₂ b₂ x₀ : ℝ} (hb₁ : 0 < b₁)
    (heq : distanceLike a₁ b₁ x₀ = distanceLike a₂ b₂ x₀) :
    deriv (distanceLike a₂ b₂) x₀ < deriv (distanceLike a₁ b₁) x₀ ↔
      Real.tanh (x₀ - a₂) < Real.tanh (x₀ - a₁) := by
  have hmc : b₁ * Real.cosh (x₀ - a₁) = b₂ * Real.cosh (x₀ - a₂) := distanceLike_eq_iff.mp heq
  set c := b₁ * Real.cosh (x₀ - a₁)
  have hpos : 0 < c / √(c ^ 2 + 1) :=
    div_pos (mul_pos hb₁ (Real.cosh_pos _)) (Real.sqrt_pos.mpr (by positivity))
  have hd1 : deriv (distanceLike a₁ b₁) x₀ = c / √(c ^ 2 + 1) * Real.tanh (x₀ - a₁) := by
    rw [deriv_distanceLike, Real.tanh_eq_sinh_div_cosh]; dsimp only [c]
    field_simp [(Real.cosh_pos _).ne']
  have hd2 : deriv (distanceLike a₂ b₂) x₀ = c / √(c ^ 2 + 1) * Real.tanh (x₀ - a₂) := by
    rw [deriv_distanceLike, ← hmc, Real.tanh_eq_sinh_div_cosh, hmc]
    field_simp [(Real.cosh_pos _).ne']
  rw [hd1, hd2, mul_lt_mul_iff_right₀ hpos]

/-- At a crossing point `x₀`, larger derivative implies smaller center parameter `a`. -/
theorem a_lt_of_distanceLike_eq_of_deriv_lt {a₁ b₁ a₂ b₂ x₀ : ℝ} (hb₁ : 0 < b₁)
    (heq : distanceLike a₁ b₁ x₀ = distanceLike a₂ b₂ x₀)
    (hderiv : deriv (distanceLike a₂ b₂) x₀ < deriv (distanceLike a₁ b₁) x₀) : a₁ < a₂ := by
  linarith [Real.tanh_lt_tanh_iff.mp ((deriv_distanceLike_lt_iff_tanh_lt hb₁ heq).mp hderiv)]

/-- Under `b₁ * exp a₁ = b₂ * exp a₂`, `ρ₂ x < ρ₁ x` is equivalent to `a₁ < a₂`. -/
theorem distanceLike_lt_iff_a_lt_of_mul_exp_eq {a₁ b₁ a₂ b₂ : ℝ} (hb₁ : 0 < b₁)
    (heq : b₁ * Real.exp a₁ = b₂ * Real.exp a₂) (x : ℝ) :
    distanceLike a₂ b₂ x < distanceLike a₁ b₁ x ↔ a₁ < a₂ := by
  rw [distanceLike_lt_iff]
  have h2 := two_mul_cosh_sub_mul_cosh a₁ b₁ a₂ b₂ x
  have hdiff : b₁ * Real.exp (-a₁) - b₂ * Real.exp (-a₂) =
      (b₁ * Real.exp a₁) * (Real.exp (-2 * a₁) - Real.exp (-2 * a₂)) := by
    have h1 : b₁ * Real.exp (-a₁) = (b₁ * Real.exp a₁) * Real.exp (-2 * a₁) := by
      rw [mul_assoc, ← Real.exp_add]; ring_nf
    have h2' : b₂ * Real.exp (-a₂) = (b₁ * Real.exp a₁) * Real.exp (-2 * a₂) := by
      rw [heq, mul_assoc, ← Real.exp_add]; ring_nf
    linarith
  rw [sub_eq_zero.mpr heq, zero_mul, add_zero, hdiff] at h2
  have hpos := mul_pos (mul_pos hb₁ (Real.exp_pos a₁)) (Real.exp_pos x)
  refine ⟨fun hlt ↦ ?_, fun ha ↦ ?_⟩
  · linarith [Real.exp_lt_exp.mp (show Real.exp (-2 * a₂) < Real.exp (-2 * a₁) by nlinarith)]
  · nlinarith [sub_pos.mpr (Real.exp_lt_exp.mpr (show -2 * a₂ < -2 * a₁ by linarith))]

/-- Distinct distance-like functions sharing `b₁ * exp a₁ = b₂ * exp a₂` are strictly ordered. -/
theorem forall_distanceLike_lt_or_gt_of_mul_exp_eq {a₁ b₁ a₂ b₂ : ℝ} (hb₁ : 0 < b₁)
    (hne : (a₁, b₁) ≠ (a₂, b₂)) (heq : b₁ * Real.exp a₁ = b₂ * Real.exp a₂) :
    (∀ x, distanceLike a₁ b₁ x < distanceLike a₂ b₂ x) ∨
      (∀ x, distanceLike a₂ b₂ x < distanceLike a₁ b₁ x) := by
  have hb₂ := pos_of_mul_pos_left (heq ▸ mul_pos hb₁ (Real.exp_pos a₁)) (Real.exp_pos a₂).le
  have ha : a₁ ≠ a₂ := fun h ↦
    hne (Prod.ext h (mul_right_cancel₀ (Real.exp_pos a₂).ne' (h ▸ heq)))
  exact (lt_or_gt_of_ne ha).symm.imp
    (fun hgt x ↦ (distanceLike_lt_iff_a_lt_of_mul_exp_eq hb₂ heq.symm x).mpr hgt)
    (fun hlt x ↦ (distanceLike_lt_iff_a_lt_of_mul_exp_eq hb₁ heq x).mpr hlt)

private lemma distanceLike_neg (a b x : ℝ) : distanceLike (-a) b (-x) = distanceLike a b x := by
  simp only [distanceLike_def, show -x - -a = -(x - a) by ring, Real.cosh_neg]

/-- Under `b₁ * exp (-a₁) = b₂ * exp (-a₂)`, `ρ₂ x < ρ₁ x` is equivalent to `a₂ < a₁`. -/
theorem distanceLike_lt_iff_a_lt_of_mul_exp_neg_eq {a₁ b₁ a₂ b₂ : ℝ} (hb₁ : 0 < b₁)
    (heq : b₁ * Real.exp (-a₁) = b₂ * Real.exp (-a₂)) (x : ℝ) :
    distanceLike a₂ b₂ x < distanceLike a₁ b₁ x ↔ a₂ < a₁ := by
  simpa [distanceLike_neg] using distanceLike_lt_iff_a_lt_of_mul_exp_eq hb₁ heq (-x)

/-- Distinct distance-like functions sharing `b₁ * exp (-a₁) = b₂ * exp (-a₂)` have constant
strict ordering. -/
theorem forall_distanceLike_lt_or_gt_of_mul_exp_neg_eq {a₁ b₁ a₂ b₂ : ℝ} (hb₁ : 0 < b₁)
    (hne : (a₁, b₁) ≠ (a₂, b₂)) (heq : b₁ * Real.exp (-a₁) = b₂ * Real.exp (-a₂)) :
    (∀ x, distanceLike a₁ b₁ x < distanceLike a₂ b₂ x) ∨
      (∀ x, distanceLike a₂ b₂ x < distanceLike a₁ b₁ x) := by
  have hne' : (-a₁, b₁) ≠ (-a₂, b₂) := fun hp ↦ by
    injection hp with h1 h2; exact hne (Prod.ext (neg_inj.mp h1) h2)
  exact (forall_distanceLike_lt_or_gt_of_mul_exp_eq hb₁ hne' heq).imp
    (fun h x ↦ by simpa [distanceLike_neg] using h (-x))
    (fun h x ↦ by simpa [distanceLike_neg] using h (-x))

/-- At a crossing point `x₀`, `b₂ * exp (-a₂) < b₁ * exp (-a₁)` is equivalent to `a₁ < a₂`. -/
theorem mul_exp_neg_lt_iff_a_lt_of_distanceLike_eq {a₁ b₁ a₂ b₂ x₀ : ℝ} (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (heq : distanceLike a₁ b₁ x₀ = distanceLike a₂ b₂ x₀) :
    b₂ * Real.exp (-a₂) < b₁ * Real.exp (-a₁) ↔ a₁ < a₂ := by
  have hfactor (a b : ℝ) : 2 * (b * Real.cosh (x₀ - a)) =
      (b * Real.exp (-a)) * (1 + Real.exp (2 * (a - x₀))) * Real.exp x₀ := by
    rw [Real.cosh_eq, show Real.exp (x₀ - a) = Real.exp (-a) * Real.exp x₀ by
        rw [sub_eq_add_neg, Real.exp_add, mul_comm],
      show Real.exp (-(x₀ - a)) = Real.exp (-a) * Real.exp (2 * (a - x₀)) * Real.exp x₀ by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf]; ring
  have hcancel : (b₁ * Real.exp (-a₁)) * (1 + Real.exp (2 * (a₁ - x₀))) =
      (b₂ * Real.exp (-a₂)) * (1 + Real.exp (2 * (a₂ - x₀))) :=
    mul_right_cancel₀ (Real.exp_pos x₀).ne' <| by
      rw [← hfactor, ← hfactor, distanceLike_eq_iff.mp heq]
  have hp1 := mul_pos hb₁ (Real.exp_pos (-a₁)); have hp2 := mul_pos hb₂ (Real.exp_pos (-a₂))
  have hd1 : 0 < 1 + Real.exp (2 * (a₁ - x₀)) := by positivity
  have hd2 : 0 < 1 + Real.exp (2 * (a₂ - x₀)) := by positivity
  refine ⟨fun hlt ↦ ?_, fun ha ↦ ?_⟩
  · linarith [Real.exp_lt_exp.mp (show Real.exp (2 * (a₁ - x₀)) < Real.exp (2 * (a₂ - x₀)) by
      nlinarith)]
  · nlinarith [Real.exp_lt_exp.mpr (show 2 * (a₁ - x₀) < 2 * (a₂ - x₀) by linarith)]

/-- At a crossing point `x₀`, if `b₂ * exp (-a₂) < b₁ * exp (-a₁)` then `a₁ < a₂`. -/
theorem a_lt_of_distanceLike_eq_of_exp_neg_lt {a₁ b₁ a₂ b₂ x₀ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (heq : distanceLike a₁ b₁ x₀ = distanceLike a₂ b₂ x₀)
    (hexp : b₂ * Real.exp (-a₂) < b₁ * Real.exp (-a₁)) : a₁ < a₂ :=
  (mul_exp_neg_lt_iff_a_lt_of_distanceLike_eq hb₁ hb₂ heq).mp hexp

/-- At a crossing point `x₀`, `ρ₁'(x₀) ≤ ρ₂'(x₀)` iff `b₁ * exp (-a₁) ≤ b₂ * exp (-a₂)`. -/
theorem deriv_distanceLike_le_iff_exp_neg_le_of_eq {a₁ b₁ a₂ b₂ x₀ : ℝ} (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (heq : distanceLike a₁ b₁ x₀ = distanceLike a₂ b₂ x₀) :
    deriv (distanceLike a₁ b₁) x₀ ≤ deriv (distanceLike a₂ b₂) x₀ ↔
      b₁ * Real.exp (-a₁) ≤ b₂ * Real.exp (-a₂) := by
  rw [← not_lt, deriv_distanceLike_lt_iff_tanh_lt hb₁ heq, Real.tanh_lt_tanh_iff,
    ← not_lt, mul_exp_neg_lt_iff_a_lt_of_distanceLike_eq hb₁ hb₂ heq]
  constructor <;> intro h hlt <;> exact h (by linarith)

/-- No distance-like function with positive amplitude is periodic with a positive period. -/
theorem not_periodic_distanceLike {a b T : ℝ} (hb : 0 < b) (hT : 0 < T) :
    ¬ Function.Periodic (distanceLike a b) T := fun hper ↦ by
  have hmc : b * Real.cosh (a + T - a) = b * Real.cosh (a - a) := by
    simpa [sinh_distanceLike] using congrArg Real.sinh (hper a)
  rw [add_sub_cancel_left, sub_self, Real.cosh_zero] at hmc
  nlinarith [mul_left_cancel₀ hb.ne' hmc, Real.cosh_sq_sub_sinh_sq T,
    Real.cosh_pos T, Real.sinh_pos_iff.mpr hT]

end DistanceLike

/-! ### Concave piecewise distance-like functions -/

/-- A concave piecewise distance-like function on `ℝ` with `k` strictly increasing kink points
separating `k + 1` distance-like pieces, continuous with strictly decreasing slope at each kink. -/
@[ext] structure PiecewiseDistanceLike (k : ℕ) where
  /-- Strictly increasing kink points `x_0 < ⋯ < x_{k-1}`. -/
  kinks : Fin k → ℝ
  /-- Strict monotonicity of the kink points. -/
  strictMono_kinks : StrictMono kinks
  /-- Center parameters `a_0, …, a_k` of the `k + 1` distance-like pieces. -/
  a : Fin (k + 1) → ℝ
  /-- Amplitude parameters `b_0, …, b_k` of the `k + 1` distance-like pieces. -/
  b : Fin (k + 1) → ℝ
  /-- Positivity of every amplitude parameter `b_i`. -/
  b_pos : ∀ i, 0 < b i
  /-- Continuity at each kink: adjacent pieces agree at `kinks i`. -/
  continuous_at_kink : ∀ i : Fin k, distanceLike (a i.castSucc) (b i.castSucc) (kinks i) =
    distanceLike (a i.succ) (b i.succ) (kinks i)
  /-- Strict concavity at each kink: right derivative strictly less than left derivative. -/
  strictConcave_at_kink : ∀ i : Fin k, deriv (distanceLike (a i.succ) (b i.succ)) (kinks i) <
    deriv (distanceLike (a i.castSucc) (b i.castSucc)) (kinks i)

namespace PiecewiseDistanceLike

variable {k : ℕ}

/-- The closed domain interval of the `i`-th piece of `f`. -/
def pieceClosedInterval (f : PiecewiseDistanceLike k) (i : Fin (k + 1)) : Set ℝ :=
  {x : ℝ | (∀ h : 0 < i.val, f.kinks ⟨i.val - 1, by omega⟩ ≤ x) ∧
    (∀ h : i.val < k, x ≤ f.kinks ⟨i.val, h⟩)}

theorem pieceClosedInterval_def (f : PiecewiseDistanceLike k) (i : Fin (k + 1)) :
    f.pieceClosedInterval i = {x : ℝ | (∀ h : 0 < i.val, f.kinks ⟨i.val - 1, by omega⟩ ≤ x) ∧
      (∀ h : i.val < k, x ≤ f.kinks ⟨i.val, h⟩)} := rfl

@[simp, grind =] theorem mem_pieceClosedInterval_iff (f : PiecewiseDistanceLike k)
    (i : Fin (k + 1)) (x : ℝ) : x ∈ f.pieceClosedInterval i ↔
      (∀ h : 0 < i.val, f.kinks ⟨i.val - 1, by omega⟩ ≤ x) ∧
        (∀ h : i.val < k, x ≤ f.kinks ⟨i.val, h⟩) :=
  Iff.rfl

@[simp, grind =] theorem pieceClosedInterval_zero_k (f : PiecewiseDistanceLike 0) :
    f.pieceClosedInterval 0 = univ := by ext; simp

@[simp, grind =] theorem pieceClosedInterval_zero (f : PiecewiseDistanceLike (k + 1)) :
    f.pieceClosedInterval 0 = Iic (f.kinks 0) := by ext; simp

@[simp, grind =] theorem pieceClosedInterval_last (f : PiecewiseDistanceLike (k + 1)) :
    f.pieceClosedInterval (Fin.last (k + 1)) = Ici (f.kinks (Fin.last k)) := by ext; simp [Fin.last]

/-- Evaluation of a piecewise distance-like function as the pointwise minimum of its pieces. -/
noncomputable def eval (f : PiecewiseDistanceLike k) (x : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ distanceLike (f.a i) (f.b i) x)

theorem eval_def (f : PiecewiseDistanceLike k) (x : ℝ) :
    f.eval x = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ distanceLike (f.a i) (f.b i) x) := rfl

/-- Every piecewise distance-like function is strictly positive everywhere on `ℝ`. -/
theorem eval_pos (f : PiecewiseDistanceLike k) (x : ℝ) : 0 < f.eval x :=
  (Finset.lt_inf'_iff _).mpr fun i _ ↦ distanceLike_pos (f.b_pos i) x

/-- The evaluation of a piecewise distance-like function is continuous on `ℝ`. -/
@[continuity, fun_prop] theorem continuous_eval (f : PiecewiseDistanceLike k) :
    Continuous f.eval := by
  have h (s : Finset (Fin (k + 1))) (hs : s.Nonempty) :
      Continuous (fun x ↦ s.inf' hs (fun i ↦ distanceLike (f.a i) (f.b i) x)) :=
    Finset.Nonempty.cons_induction (fun i ↦ by simpa using continuous_distanceLike (f.a i) (f.b i))
      (fun i _ _ hne ih ↦ by
        simp only [Finset.inf'_cons hne]; exact (continuous_distanceLike (f.a i) (f.b i)).min ih) hs
  exact h Finset.univ Finset.univ_nonempty

/-- Center parameters `f.a` of a concave piecewise distance-like function strictly increase. -/
theorem strictMono_a (f : PiecewiseDistanceLike k) : StrictMono f.a :=
  Fin.strictMono_iff_lt_succ.mpr fun i ↦ a_lt_of_distanceLike_eq_of_deriv_lt
    (f.b_pos i.castSucc) (f.continuous_at_kink i) (f.strictConcave_at_kink i)

/-- Every real number lies in `f.pieceClosedInterval i` for at least one piece index `i`. -/
theorem exists_mem_pieceClosedInterval (f : PiecewiseDistanceLike k) (x : ℝ) :
    ∃ i : Fin (k + 1), x ∈ f.pieceClosedInterval i := by
  classical
  by_cases h : ∃ m : Fin k, x ≤ f.kinks m
  · let S : Finset (Fin k) := Finset.univ.filter (fun m ↦ x ≤ f.kinks m)
    have hS : S.Nonempty := let ⟨m, hm⟩ := h; ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
    let m₀ := S.min' hS
    refine ⟨m₀.castSucc, fun hpos ↦ ?_, fun _ ↦ (Finset.mem_filter.mp (S.min'_mem hS)).2⟩
    have hm₀_pos : 0 < m₀.val := by simpa [Fin.val_castSucc] using hpos
    by_contra hnot; push Not at hnot
    exact not_le_of_gt (show (⟨m₀.val - 1, by omega⟩ : Fin k) < m₀ by simp [Fin.lt_def]; omega)
      (S.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [Fin.val_castSucc] using hnot.le⟩))
  · push Not at h; exact ⟨Fin.last k, fun _ ↦ (h _).le, fun hlt ↦ by simp at hlt⟩

private lemma piece_le_of_mem_interval (f : PiecewiseDistanceLike k) {i j : Fin (k + 1)} {x : ℝ}
    (hx : x ∈ f.pieceClosedInterval j) :
    distanceLike (f.a j) (f.b j) x ≤ distanceLike (f.a i) (f.b i) x := by
  have hup (m : Fin k) (hm : x ≤ f.kinks m) :
      distanceLike (f.a m.castSucc) (f.b m.castSucc) x ≤ distanceLike (f.a m.succ) (f.b m.succ) x :=
    (eq_or_lt_of_le hm).elim (fun h ↦ h ▸ (f.continuous_at_kink m).le) fun hlt ↦
      (distanceLike_lt_of_eq_of_a_lt_of_lt (f.b_pos m.castSucc)
        (f.continuous_at_kink m) (f.strictMono_a m.castSucc_lt_succ) hlt).le
  have hdn (m : Fin k) (hm : f.kinks m ≤ x) :
      distanceLike (f.a m.succ) (f.b m.succ) x ≤ distanceLike (f.a m.castSucc) (f.b m.castSucc) x :=
    (eq_or_lt_of_le hm).elim (fun h ↦ h ▸ (f.continuous_at_kink m).symm.le) fun hlt ↦
      (distanceLike_lt_of_eq_of_a_lt_of_gt (f.b_pos m.castSucc)
        (f.continuous_at_kink m) (f.strictMono_a m.castSucc_lt_succ) hlt).le
  rcases le_or_gt j.val i.val with hji | hij
  · have hstep (n : ℕ) (hn : j.val ≤ n) : ∀ (h2 : n ≤ k), distanceLike (f.a j) (f.b j) x ≤
        distanceLike (f.a ⟨n, by omega⟩) (f.b ⟨n, by omega⟩) x := by
      induction n, hn using Nat.le_induction with
      | base => exact fun _ ↦ le_rfl
      | succ n hjn ih => exact fun _ ↦ (ih (by omega)).trans (hup ⟨n, by omega⟩
          ((hx.2 (by omega)).trans (f.strictMono_kinks.monotone (by simp [Fin.le_def, hjn]))))
    exact hstep i.val hji (by omega)
  · have hstep (n : ℕ) (hn : i.val ≤ n) : ∀ (h2 : n ≤ j.val), distanceLike (f.a ⟨n, by omega⟩)
        (f.b ⟨n, by omega⟩) x ≤ distanceLike (f.a i) (f.b i) x := by
      induction n, hn using Nat.le_induction with
      | base => exact fun _ ↦ le_rfl
      | succ n hin ih => exact fun _ ↦ (hdn ⟨n, by omega⟩ ((f.strictMono_kinks.monotone
          (by simp only [Fin.le_def]; omega)).trans (hx.1 (by omega)))).trans (ih (by omega))
    exact hstep j.val hij.le le_rfl

/-- `f.eval x` is bounded above by every piece `distanceLike (f.a i) (f.b i) x`. -/
theorem eval_le_piece (f : PiecewiseDistanceLike k) (i : Fin (k + 1)) (x : ℝ) :
    f.eval x ≤ distanceLike (f.a i) (f.b i) x := Finset.inf'_le _ (Finset.mem_univ i)

/-- On `f.pieceClosedInterval i`, `f.eval` agrees with the `i`-th piece. -/
theorem eval_eq_of_mem_pieceClosedInterval (f : PiecewiseDistanceLike k) {i : Fin (k + 1)} {x : ℝ}
    (hx : x ∈ f.pieceClosedInterval i) : f.eval x = distanceLike (f.a i) (f.b i) x :=
  le_antisymm (f.eval_le_piece i x) (Finset.le_inf' _ _ fun _ _ ↦ f.piece_le_of_mem_interval hx)

@[simp, grind =] theorem eval_zero_k (f : PiecewiseDistanceLike 0) (x : ℝ) :
    f.eval x = distanceLike (f.a 0) (f.b 0) x :=
  f.eval_eq_of_mem_pieceClosedInterval ⟨fun h ↦ by omega, fun h ↦ by omega⟩

@[simp, grind =] theorem eval_kinks (f : PiecewiseDistanceLike k) (i : Fin k) :
    f.eval (f.kinks i) = distanceLike (f.a i.castSucc) (f.b i.castSucc) (f.kinks i) :=
  f.eval_eq_of_mem_pieceClosedInterval
    ⟨fun _ ↦ f.strictMono_kinks.monotone (by simp only [Fin.le_def, Fin.val_castSucc]; omega),
     fun _ ↦ le_rfl⟩

/-- To the left of the first kink, `f.eval` agrees with the `0`-th piece. -/
theorem eval_eq_zero_of_le (f : PiecewiseDistanceLike k) (hk : 0 < k) {x : ℝ}
    (hx : x ≤ f.kinks ⟨0, hk⟩) : f.eval x = distanceLike (f.a 0) (f.b 0) x :=
  f.eval_eq_of_mem_pieceClosedInterval ⟨fun h ↦ by simp at h, fun _ ↦ hx⟩

/-- To the right of the last kink, `f.eval` agrees with the last piece. -/
theorem eval_eq_last_of_ge (f : PiecewiseDistanceLike k) (hk : 0 < k) {x : ℝ}
    (hx : f.kinks ⟨k - 1, by omega⟩ ≤ x) :
    f.eval x = distanceLike (f.a (Fin.last k)) (f.b (Fin.last k)) x :=
  f.eval_eq_of_mem_pieceClosedInterval ⟨fun _ ↦ hx, fun h ↦ by simp at h⟩

/-- Off `f.pieceClosedInterval i`, `f.eval` is strictly smaller than the `i`-th piece. -/
theorem eval_lt_piece_of_notMem (f : PiecewiseDistanceLike k) {i : Fin (k + 1)} {x : ℝ}
    (hx : x ∉ f.pieceClosedInterval i) : f.eval x < distanceLike (f.a i) (f.b i) x := by
  rcases not_and_or.mp ((mem_pieceClosedInterval_iff f i x).not.mp hx) with hleft | hright
  · push Not at hleft; rcases hleft with ⟨hpos, hlt⟩
    let m : Fin k := ⟨i.val - 1, by omega⟩
    exact (f.eval_le_piece m.castSucc x).trans_lt ((Fin.ext (by simp [m]; omega) : m.succ = i) ▸
      distanceLike_lt_of_eq_of_a_lt_of_lt (f.b_pos m.castSucc) (f.continuous_at_kink m)
        (f.strictMono_a m.castSucc_lt_succ) hlt)
  · push Not at hright; rcases hright with ⟨hik, hgt⟩
    let m : Fin k := ⟨i.val, hik⟩
    exact (f.eval_le_piece m.succ x).trans_lt ((Fin.ext (by simp [m]) : m.castSucc = i) ▸
      distanceLike_lt_of_eq_of_a_lt_of_gt (f.b_pos m.castSucc) (f.continuous_at_kink m)
        (f.strictMono_a m.castSucc_lt_succ) hgt)

/-- Global strict upper bound on `f.eval` from a global strict upper bound on a single piece. -/
theorem eval_lt_of_piece_lt (f : PiecewiseDistanceLike k) {i : Fin (k + 1)} {a₀ b₀ : ℝ}
    (h : ∀ x, distanceLike (f.a i) (f.b i) x < distanceLike a₀ b₀ x) (x : ℝ) :
    f.eval x < distanceLike a₀ b₀ x := (f.eval_le_piece i x).trans_lt (h x)

/-- Every piecewise distance-like function is `1`-Lipschitz: `f.eval y - |x - y| ≤ f.eval x`. -/
theorem eval_ge_sub_abs (f : PiecewiseDistanceLike k) (x y : ℝ) :
    f.eval y - |x - y| ≤ f.eval x := Finset.le_inf' _ _ fun i _ ↦
  (sub_le_sub_right (f.eval_le_piece i y) _).trans (distanceLike_ge_sub_abs _ _ x y)

private lemma exists_le_eval_eq_zero : ∀ {k} (f : PiecewiseDistanceLike k) (s : ℝ),
    ∃ u ≤ s, f.eval u = distanceLike (f.a 0) (f.b 0) u
  | 0, f, s => ⟨s, le_rfl, f.eval_zero_k s⟩
  | _ + 1, f, s => ⟨min s (f.kinks 0), min_le_left _ _, f.eval_eq_zero_of_le (Nat.succ_pos _)
      (min_le_right _ _)⟩

private lemma exists_ge_eval_eq_last : ∀ {k} (f : PiecewiseDistanceLike k) (s : ℝ),
    ∃ u ≥ s, f.eval u = distanceLike (f.a (Fin.last k)) (f.b (Fin.last k)) u
  | 0, f, s => ⟨s, le_rfl, f.eval_zero_k s⟩
  | k + 1, f, s => ⟨max s (f.kinks (Fin.last k)), le_max_left _ _,
      f.eval_eq_last_of_ge (Nat.succ_pos k) (le_max_right _ _)⟩

/-- If `distanceLike a₀ b₀` shares both exponential asymptotics with `f`, then
`distanceLike a₀ b₀ x ≤ f.eval x` everywhere on `ℝ`. -/
theorem distanceLike_le_eval_of_shared_ends (f : PiecewiseDistanceLike k) {a₀ b₀ : ℝ}
    (hb₀ : 0 < b₀) (hbot : b₀ * Real.exp a₀ = f.b 0 * Real.exp (f.a 0))
    (htop : b₀ * Real.exp (-a₀) = f.b (Fin.last k) * Real.exp (-f.a (Fin.last k)))
    (x : ℝ) : distanceLike a₀ b₀ x ≤ f.eval x := by
  have hmono : f.a 0 ≤ f.a (Fin.last k) := f.strictMono_a.monotone (Fin.zero_le _)
  by_contra hlt; push Not at hlt
  obtain ⟨i, hi⟩ := f.exists_mem_pieceClosedInterval x
  rw [f.eval_eq_of_mem_pieceClosedInterval hi, distanceLike_lt_iff] at hlt
  set p := f.b i * Real.exp (-f.a i) - b₀ * Real.exp (-a₀)
  set q := f.b i * Real.exp (f.a i) - b₀ * Real.exp a₀
  have hx_neg : p * Real.exp x + q * Real.exp (-x) < 0 := by
    linarith [two_mul_cosh_sub_mul_cosh (f.a i) (f.b i) a₀ b₀ x]
  rcases lt_or_ge q 0 with hq | hq
  · obtain ⟨u, hux, hu0⟩ := f.exists_le_eval_eq_zero x
    have hui : distanceLike (f.a i) (f.b i) u < distanceLike a₀ b₀ u := by
      rw [distanceLike_lt_iff]
      have hid := two_mul_cosh_sub_mul_cosh (f.a i) (f.b i) a₀ b₀ u
      have he1 := Real.exp_le_exp.mpr hux
      have he2 : Real.exp (-x) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
      rcases le_or_gt p 0 with hp | hp <;> nlinarith [Real.exp_pos u, Real.exp_pos (-u)]
    have ha0 : a₀ < f.a 0 := (distanceLike_lt_iff_a_lt_of_mul_exp_eq hb₀ hbot u).mp
      (hu0 ▸ (f.eval_le_piece i u).trans_lt hui)
    obtain ⟨v, _, hvlast⟩ := f.exists_ge_eval_eq_last 0
    exact not_lt_of_gt (ha0.trans_le hmono) ((distanceLike_lt_iff_a_lt_of_mul_exp_neg_eq hb₀ htop
      v).mp (hvlast ▸ f.eval_lt_of_piece_lt
        (fun t ↦ (distanceLike_lt_iff_a_lt_of_mul_exp_eq hb₀ hbot t).mpr ha0) v))
  · have hp : p < 0 := by nlinarith [Real.exp_pos x, Real.exp_pos (-x)]
    obtain ⟨u, hxu, hulast⟩ := f.exists_ge_eval_eq_last x
    have hui : distanceLike (f.a i) (f.b i) u < distanceLike a₀ b₀ u := by
      rw [distanceLike_lt_iff]
      nlinarith [two_mul_cosh_sub_mul_cosh (f.a i) (f.b i) a₀ b₀ u, Real.exp_le_exp.mpr hxu,
        show Real.exp (-u) ≤ Real.exp (-x) from Real.exp_le_exp.mpr (by linarith)]
    have halast : f.a (Fin.last k) < a₀ :=
      (distanceLike_lt_iff_a_lt_of_mul_exp_neg_eq hb₀ htop u).mp
        (hulast ▸ (f.eval_le_piece i u).trans_lt hui)
    obtain ⟨v, _, hv0⟩ := f.exists_le_eval_eq_zero 0
    exact not_lt_of_gt (hmono.trans_lt halast) ((distanceLike_lt_iff_a_lt_of_mul_exp_eq hb₀ hbot
      v).mp (hv0 ▸ f.eval_lt_of_piece_lt
        (fun t ↦ (distanceLike_lt_iff_a_lt_of_mul_exp_neg_eq hb₀ htop t).mpr halast) v))

/-- Rigidity under shared exponential asymptotics: if `f.eval x₀ ≤ distanceLike a₀ b₀ x₀` at any
point `x₀`, then `f` has no kinks (`k = 0`) and coincides globally with `distanceLike a₀ b₀`. -/
theorem eq_zero_and_eval_eq_of_shared_ends_of_eval_le (f : PiecewiseDistanceLike k) {a₀ b₀ : ℝ}
    (hb₀ : 0 < b₀) (hbot : b₀ * Real.exp a₀ = f.b 0 * Real.exp (f.a 0))
    (htop : b₀ * Real.exp (-a₀) = f.b (Fin.last k) * Real.exp (-f.a (Fin.last k)))
    {x₀ : ℝ} (hle : f.eval x₀ ≤ distanceLike a₀ b₀ x₀) : k = 0 ∧ f.eval = distanceLike a₀ b₀ := by
  have hall := f.distanceLike_le_eval_of_shared_ends hb₀ hbot htop
  obtain ⟨i, hi⟩ := f.exists_mem_pieceClosedInterval x₀
  have heq₀ := (f.eval_eq_of_mem_pieceClosedInterval hi).symm.trans (le_antisymm hle (hall x₀))
  have hparams : f.a i = a₀ ∧ f.b i = b₀ := by
    by_contra hne
    have ha_ne : f.a i ≠ a₀ := fun ha ↦ hne ⟨ha,
      mul_right_cancel₀ (Real.cosh_pos _).ne' (ha ▸ distanceLike_eq_iff.mp heq₀)⟩
    rcases lt_or_gt_of_ne ha_ne with hlt | hgt
    · linarith [(f.eval_le_piece i (x₀ - 1)).trans_lt
        (distanceLike_lt_of_eq_of_a_lt_of_lt (f.b_pos i) heq₀ hlt (by linarith)), hall (x₀ - 1)]
    · linarith [(f.eval_le_piece i (x₀ + 1)).trans_lt
        (distanceLike_lt_of_eq_of_a_lt_of_gt hb₀ heq₀.symm hgt (by linarith)), hall (x₀ + 1)]
  have hk0 : k = 0 := by
    by_contra hkne
    obtain ⟨y, hy⟩ : ∃ y, y ∉ f.pieceClosedInterval i := by
      by_cases hik : i.val < k
      · exact ⟨f.kinks ⟨i.val, hik⟩ + 1, fun hm ↦ by linarith [hm.2 hik]⟩
      · exact ⟨f.kinks ⟨i.val - 1, by omega⟩ - 1, fun hm ↦ by linarith [hm.1 (by omega)]⟩
    linarith [hparams.1 ▸ hparams.2 ▸ f.eval_lt_piece_of_notMem hy, hall y]
  refine ⟨hk0, ?_⟩; subst hk0
  have hi0 : i = 0 := Fin.ext (by omega)
  subst hi0; ext x; rw [f.eval_zero_k, hparams.1, hparams.2]

/-- Rigidity under shared exponential asymptotics: if `f.eval ≤ distanceLike a₀ b₀` at every kink,
then `f` has no kinks (`k = 0`) and coincides globally with `distanceLike a₀ b₀`. -/
theorem eq_zero_and_eval_eq_of_shared_ends_of_kinks_le {k : ℕ} (f : PiecewiseDistanceLike k)
    {a₀ b₀ : ℝ} (hb₀ : 0 < b₀) (hbot : b₀ * Real.exp a₀ = f.b 0 * Real.exp (f.a 0))
    (htop : b₀ * Real.exp (-a₀) = f.b (Fin.last k) * Real.exp (-f.a (Fin.last k)))
    (hkinks : ∀ i : Fin k, f.eval (f.kinks i) ≤ distanceLike a₀ b₀ (f.kinks i)) :
    k = 0 ∧ f.eval = distanceLike a₀ b₀ := match k, f, hbot, htop, hkinks with
  | 0, f, hbot, htop, _ => ⟨rfl, funext fun x ↦ by
      rw [f.eval_zero_k, distanceLike_eq_iff]
      have hid := two_mul_cosh_sub_mul_cosh (f.a 0) (f.b 0) a₀ b₀ x
      have ht : f.b 0 * Real.exp (-f.a 0) = b₀ * Real.exp (-a₀) := htop.symm
      rw [sub_eq_zero.mpr ht, sub_eq_zero.mpr hbot.symm] at hid; linarith⟩
  | _ + 1, f, hbot, htop, hkinks =>
      f.eq_zero_and_eval_eq_of_shared_ends_of_eval_le hb₀ hbot htop (hkinks 0)

end PiecewiseDistanceLike

/-! ### Lower-boundary distance-like functions -/

section LowerDistanceLike

/-- Open domain `{x | b * cosh (x - a) < 1}` of `lowerDistanceLike a b`. -/
def lowerDistanceLikeDomain (a b : ℝ) : Set ℝ := {x : ℝ | b * Real.cosh (x - a) < 1}

theorem lowerDistanceLikeDomain_def (a b : ℝ) :
    lowerDistanceLikeDomain a b = {x : ℝ | b * Real.cosh (x - a) < 1} := rfl

@[simp, grind =] theorem mem_lowerDistanceLikeDomain_iff (a b x : ℝ) :
    x ∈ lowerDistanceLikeDomain a b ↔ b * Real.cosh (x - a) < 1 := Iff.rfl

@[grind =] theorem self_mem_lowerDistanceLikeDomain_iff {a b : ℝ} :
    a ∈ lowerDistanceLikeDomain a b ↔ b < 1 := by simp

/-- `lowerDistanceLikeDomain a b` is open in `ℝ`. -/
theorem isOpen_lowerDistanceLikeDomain (a b : ℝ) : IsOpen (lowerDistanceLikeDomain a b) :=
  isOpen_lt (continuous_const.mul (Real.continuous_cosh.comp (continuous_id.sub continuous_const)))
    continuous_const

/-- The lower-boundary distance-like profile `x ↦ artanh (b * cosh (x - a))`. -/
noncomputable def lowerDistanceLike (a b x : ℝ) : ℝ := Real.artanh (b * Real.cosh (x - a))

theorem lowerDistanceLike_def (a b x : ℝ) :
    lowerDistanceLike a b x = Real.artanh (b * Real.cosh (x - a)) := rfl

/-- On `lowerDistanceLikeDomain a b` with `0 < b`, `tanh` inverts `lowerDistanceLike a b x`. -/
theorem tanh_lowerDistanceLike {a b x : ℝ} (hb : 0 < b) (hx : x ∈ lowerDistanceLikeDomain a b) :
    Real.tanh (lowerDistanceLike a b x) = b * Real.cosh (x - a) :=
  Real.tanh_artanh ⟨by linarith [mul_pos hb (Real.cosh_pos (x - a))], hx⟩

/-- On `lowerDistanceLikeDomain a b` with `0 < b`, `lowerDistanceLike a b x` is positive. -/
theorem lowerDistanceLike_pos {a b x : ℝ} (hb : 0 < b) (hx : x ∈ lowerDistanceLikeDomain a b) :
    0 < lowerDistanceLike a b x := Real.artanh_pos ⟨mul_pos hb (Real.cosh_pos _), hx⟩

/-- Exact first derivative of `lowerDistanceLike a b` on `lowerDistanceLikeDomain a b`. -/
theorem hasDerivAt_lowerDistanceLike {a b x : ℝ} (hb : 0 < b)
    (hx : x ∈ lowerDistanceLikeDomain a b) : HasDerivAt (lowerDistanceLike a b)
      (b * Real.sinh (x - a) / (1 - (b * Real.cosh (x - a)) ^ 2)) x := by
  unfold lowerDistanceLike
  simpa [div_eq_inv_mul] using (((hasDerivAt_id x).sub_const a).cosh.const_mul b).artanh
    ⟨by dsimp; linarith [mul_pos hb (Real.cosh_pos (x - a))], hx⟩

/-- Derivative formula for `lowerDistanceLike a b` on `lowerDistanceLikeDomain a b`. -/
theorem deriv_lowerDistanceLike {a b x : ℝ} (hb : 0 < b) (hx : x ∈ lowerDistanceLikeDomain a b) :
    deriv (lowerDistanceLike a b) x = b * Real.sinh (x - a) / (1 - (b * Real.cosh (x - a)) ^ 2) :=
  (hasDerivAt_lowerDistanceLike hb hx).deriv

/-- Distinct lower-boundary distance-like functions cross at most once on their common domain. -/
theorem eq_of_lowerDistanceLike_eq {a₁ b₁ a₂ b₂ x y : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hne : (a₁, b₁) ≠ (a₂, b₂)) (hx₁ : x ∈ lowerDistanceLikeDomain a₁ b₁)
    (hx₂ : x ∈ lowerDistanceLikeDomain a₂ b₂) (hy₁ : y ∈ lowerDistanceLikeDomain a₁ b₁)
    (hy₂ : y ∈ lowerDistanceLikeDomain a₂ b₂)
    (hx : lowerDistanceLike a₁ b₁ x = lowerDistanceLike a₂ b₂ x)
    (hy : lowerDistanceLike a₁ b₁ y = lowerDistanceLike a₂ b₂ y) : x = y :=
  eq_of_mul_cosh_eq hb₁ hb₂ hne
    (by rw [← tanh_lowerDistanceLike hb₁ hx₁, ← tanh_lowerDistanceLike hb₂ hx₂, hx])
    (by rw [← tanh_lowerDistanceLike hb₁ hy₁, ← tanh_lowerDistanceLike hb₂ hy₂, hy])

/-- At a crossing point `x₀` in their common domain, larger derivative implies smaller `a`. -/
theorem a_lt_of_lowerDistanceLike_eq_of_deriv_lt {a₁ b₁ a₂ b₂ x₀ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hx₁ : x₀ ∈ lowerDistanceLikeDomain a₁ b₁) (hx₂ : x₀ ∈ lowerDistanceLikeDomain a₂ b₂)
    (heq : lowerDistanceLike a₁ b₁ x₀ = lowerDistanceLike a₂ b₂ x₀)
    (hderiv : deriv (lowerDistanceLike a₂ b₂) x₀ < deriv (lowerDistanceLike a₁ b₁) x₀) :
    a₁ < a₂ := by
  have hmc : b₁ * Real.cosh (x₀ - a₁) = b₂ * Real.cosh (x₀ - a₂) := by
    rw [← tanh_lowerDistanceLike hb₁ hx₁, ← tanh_lowerDistanceLike hb₂ hx₂, heq]
  set c := b₁ * Real.cosh (x₀ - a₁)
  have hc_pos := mul_pos hb₁ (Real.cosh_pos (x₀ - a₁)); have hc_lt : c < 1 := hx₁
  have hd1 : deriv (lowerDistanceLike a₁ b₁) x₀ = c / (1 - c ^ 2) * Real.tanh (x₀ - a₁) := by
    rw [deriv_lowerDistanceLike hb₁ hx₁, Real.tanh_eq_sinh_div_cosh]; dsimp only [c]
    field_simp [(Real.cosh_pos _).ne']
  have hd2 : deriv (lowerDistanceLike a₂ b₂) x₀ = c / (1 - c ^ 2) * Real.tanh (x₀ - a₂) := by
    rw [deriv_lowerDistanceLike hb₂ hx₂, ← hmc, Real.tanh_eq_sinh_div_cosh, hmc]
    field_simp [(Real.cosh_pos _).ne']
  rw [hd1, hd2, mul_lt_mul_iff_right₀ (div_pos hc_pos (by nlinarith)), Real.tanh_lt_tanh_iff]
    at hderiv
  linarith

end LowerDistanceLike

/-! ### Euclidean link-triangle cosine and angle calculus -/

section LinkTriangle

/-- Law-of-cosines angle cosine `(a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b)` opposite side `c`. -/
noncomputable def linkTriangleCos (a b c : ℝ) : ℝ := (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b)

theorem linkTriangleCos_def (a b c : ℝ) :
    linkTriangleCos a b c = (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b) := rfl

/-- Symmetry of `linkTriangleCos` in the two adjacent sides `a` and `b`. -/
theorem linkTriangleCos_comm (a b c : ℝ) : linkTriangleCos a b c = linkTriangleCos b a c := by
  simp only [linkTriangleCos_def]; ring

/-- Euclidean triangle angle `arccos (linkTriangleCos a b c)` opposite side `c`. -/
noncomputable def linkTriangleAngle (a b c : ℝ) : ℝ := Real.arccos (linkTriangleCos a b c)

theorem linkTriangleAngle_def (a b c : ℝ) :
    linkTriangleAngle a b c = Real.arccos (linkTriangleCos a b c) := rfl

/-- Symmetry of `linkTriangleAngle` in the two adjacent sides `a` and `b`. -/
theorem linkTriangleAngle_comm (a b c : ℝ) : linkTriangleAngle a b c = linkTriangleAngle b a c := by
  simp only [linkTriangleAngle_def, linkTriangleCos_comm]

private abbrev heron (a b c : ℝ) : ℝ := (a + b + c) * (b + c - a) * (a + c - b) * (a + b - c)

private lemma heron_pos {a b c : ℝ} (hab : a < b + c) (hbc : b < a + c) (hca : c < a + b) :
    0 < heron a b c :=
  mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)

private lemma one_sub_linkTriangleCos_sq (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    1 - linkTriangleCos a b c ^ 2 = heron a b c / (2 * a * b) ^ 2 := by
  rw [linkTriangleCos_def]; field_simp [ha, hb]; ring

/-- Under strict triangle inequalities, `|linkTriangleCos a b c| < 1`. -/
theorem abs_linkTriangleCos_lt_one {a b c : ℝ} (hab : a < b + c) (hbc : b < a + c)
    (hca : c < a + b) : |linkTriangleCos a b c| < 1 := by
  have hpos : 0 < 1 - linkTriangleCos a b c ^ 2 := by
    rw [one_sub_linkTriangleCos_sq a b c (by linarith) (by linarith)]
    exact div_pos (heron_pos hab hbc hca) (sq_pos_of_pos (mul_pos (mul_pos two_pos (by linarith))
      (by linarith)))
  exact (sq_lt_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa [sq_abs] using sub_pos.mp hpos)

/-- Under strict triangle inequalities, `cos (linkTriangleAngle a b c) = linkTriangleCos a b c`. -/
theorem cos_linkTriangleAngle {a b c : ℝ} (hab : a < b + c) (hbc : b < a + c) (hca : c < a + b) :
    Real.cos (linkTriangleAngle a b c) = linkTriangleCos a b c :=
  let h := abs_lt.mp (abs_linkTriangleCos_lt_one hab hbc hca); Real.cos_arccos h.1.le h.2.le

/-- Heron sine formula for `linkTriangleAngle a b c`. -/
theorem sin_linkTriangleAngle_eq {a b c : ℝ} (hab : a < b + c) (hbc : b < a + c)
    (hca : c < a + b) : Real.sin (linkTriangleAngle a b c) =
      √((a + b + c) * (b + c - a) * (a + c - b) * (a + b - c)) / (2 * a * b) := by
  rw [linkTriangleAngle_def, Real.sin_arccos,
    one_sub_linkTriangleCos_sq a b c (by linarith) (by linarith),
    Real.sqrt_div (heron_pos hab hbc hca).le,
    Real.sqrt_sq (mul_pos (mul_pos two_pos (by linarith)) (by linarith)).le]

/-- Under strict triangle inequalities, `linkTriangleAngle a b c` is strictly positive. -/
theorem linkTriangleAngle_pos {a b c : ℝ} (hab : a < b + c) (hbc : b < a + c) (hca : c < a + b) :
    0 < linkTriangleAngle a b c :=
  Real.arccos_pos.mpr (abs_lt.mp (abs_linkTriangleCos_lt_one hab hbc hca)).2

/-- Under strict triangle inequalities, `linkTriangleAngle a b c` is strictly less than `π`. -/
theorem linkTriangleAngle_lt_pi {a b c : ℝ} (hab : a < b + c) (hbc : b < a + c) (hca : c < a + b) :
    linkTriangleAngle a b c < Real.pi :=
  Real.arccos_lt_pi.mpr (abs_lt.mp (abs_linkTriangleCos_lt_one hab hbc hca)).1

/-- Angles of a Euclidean triangle satisfying the strict triangle inequalities sum to `π`. -/
theorem linkTriangleAngle_sum_eq_pi {a b c : ℝ} (hab : a < b + c) (hbc : b < a + c)
    (hca : c < a + b) :
    linkTriangleAngle a b c + linkTriangleAngle b c a + linkTriangleAngle c a b = Real.pi := by
  have hpos : 0 < a ∧ 0 < b ∧ 0 < c := ⟨by linarith, by linarith, by linarith⟩
  have hperm : b < c + a ∧ c < b + a ∧ a < c + b := ⟨by linarith, by linarith, by linarith⟩
  set α := linkTriangleAngle b c a; set β := linkTriangleAngle c a b
  set γ := linkTriangleAngle a b c; have hΔ := heron_pos hab hbc hca
  have hcosα := cos_linkTriangleAngle hperm.1 hperm.2.1 hab
  have hcosβ := cos_linkTriangleAngle hca hperm.2.2 hperm.1
  have hcosγ := cos_linkTriangleAngle hab hbc hca
  have hsinγ := sin_linkTriangleAngle_eq hab hbc hca
  have hsinα : Real.sin α = √(heron a b c) / (2 * b * c) := by
    simpa [α, show heron b c a = heron a b c by ring] using
      sin_linkTriangleAngle_eq hperm.1 hperm.2.1 hab
  have hsinβ : Real.sin β = √(heron a b c) / (2 * c * a) := by
    simpa [β, show heron c a b = heron a b c by ring] using
      sin_linkTriangleAngle_eq hca hperm.2.2 hperm.1
  have hsin_sum : Real.sin (β + γ) = Real.sin α := by
    rw [Real.sin_add, hsinβ, hcosγ, hcosβ, hsinγ, hsinα, linkTriangleCos_def, linkTriangleCos_def]
    field_simp [hpos.1.ne', hpos.2.1.ne', hpos.2.2.ne']; ring
  have hcos_sum : Real.cos (β + γ) = Real.cos (Real.pi - α) := by
    rw [Real.cos_add, Real.cos_pi_sub, hcosβ, hcosγ, hsinβ, hsinγ, hcosα,
      linkTriangleCos_def, linkTriangleCos_def, linkTriangleCos_def]
    field_simp [hpos.1.ne', hpos.2.1.ne', hpos.2.2.ne']; rw [Real.sq_sqrt hΔ.le]; ring
  have hsum_lt_pi : β + γ < Real.pi := by
    by_contra hge; push Not at hge
    have hn := Real.sin_nonneg_of_nonneg_of_le_pi (x := β + γ - Real.pi) (by linarith)
      (by linarith [linkTriangleAngle_lt_pi hca hperm.2.2 hperm.1,
        linkTriangleAngle_lt_pi hab hbc hca])
    rw [Real.sin_sub_pi, hsin_sum, hsinα] at hn
    linarith [div_pos (Real.sqrt_pos.mpr hΔ) (show 0 < 2 * b * c by nlinarith [hpos.2.1, hpos.2.2])]
  linarith [Real.injOn_cos
    ⟨by linarith [linkTriangleAngle_pos hca hperm.2.2 hperm.1, linkTriangleAngle_pos hab hbc hca],
      hsum_lt_pi.le⟩
    ⟨by linarith [linkTriangleAngle_lt_pi hperm.1 hperm.2.1 hab],
      by linarith [linkTriangleAngle_pos hperm.1 hperm.2.1 hab]⟩ hcos_sum]

/-- Exact partial derivative `∂ω / ∂a = -cot φ_a / a` with `φ_a = linkTriangleAngle a c b`. -/
theorem hasDerivAt_linkTriangleAngle_left {a b c : ℝ} (hab : a < b + c) (hbc : b < a + c)
    (hca : c < a + b) :
    HasDerivAt (fun x ↦ linkTriangleAngle x b c) (-Real.cot (linkTriangleAngle a c b) / a) a := by
  have hpos : 0 < a ∧ 0 < b ∧ 0 < c := ⟨by linarith, by linarith, by linarith⟩
  have hnum : HasDerivAt (fun x ↦ x ^ 2 + b ^ 2 - c ^ 2) (2 * a) a := by
    simpa using ((hasDerivAt_pow 2 a).add_const (b ^ 2)).sub_const (c ^ 2)
  have hden : HasDerivAt (fun x ↦ 2 * x * b) (2 * b) a := by
    simpa using (((hasDerivAt_id a).const_mul (2 : ℝ)).mul_const b)
  have hlt := abs_lt.mp (abs_linkTriangleCos_lt_one hab hbc hca)
  have hcomp := (Real.hasDerivAt_arccos hlt.1.ne' hlt.2.ne).comp a
    (hnum.div hden (by nlinarith [hpos.1, hpos.2.1]))
  have hval : -(1 / √(1 - linkTriangleCos a b c ^ 2)) *
      ((2 * a * (2 * a * b) - (a ^ 2 + b ^ 2 - c ^ 2) * (2 * b)) / (2 * a * b) ^ 2) =
      -Real.cot (linkTriangleAngle a c b) / a := by
    have hΔ := heron_pos hab hbc hca
    have hsqrt : √(1 - linkTriangleCos a b c ^ 2) = √(heron a b c) / (2 * a * b) := by
      rw [one_sub_linkTriangleCos_sq a b c hpos.1.ne' hpos.2.1.ne', Real.sqrt_div hΔ.le,
        Real.sqrt_sq (by nlinarith [hpos.1, hpos.2.1])]
    have hsin_ac : Real.sin (linkTriangleAngle a c b) = √(heron a b c) / (2 * a * c) := by
      simpa [show heron a c b = heron a b c by ring] using
        sin_linkTriangleAngle_eq (a := a) (b := c) (c := b)
          (by linarith) (by linarith) (by linarith)
    rw [Real.cot_eq_cos_div_sin, cos_linkTriangleAngle (by linarith) (by linarith) (by linarith),
      hsin_ac, hsqrt, linkTriangleCos_def]
    field_simp [hpos.1.ne', hpos.2.1.ne', hpos.2.2.ne', (Real.sqrt_pos.mpr hΔ).ne']; ring
  exact hval ▸ hcomp

/-- Exact partial derivative `∂ω / ∂b = -cot φ_b / b` with `φ_b = linkTriangleAngle b c a`. -/
theorem hasDerivAt_linkTriangleAngle_right {a b c : ℝ} (hab : a < b + c) (hbc : b < a + c)
    (hca : c < a + b) :
    HasDerivAt (fun y ↦ linkTriangleAngle a y c) (-Real.cot (linkTriangleAngle b c a) / b) b := by
  simpa only [linkTriangleAngle_comm a _ c] using
    hasDerivAt_linkTriangleAngle_left hbc hab (by linarith)

/-- Smoothness of `(a, b, c) ↦ linkTriangleAngle a b c` on the strict triangle-inequality domain. -/
theorem contDiffAt_linkTriangleAngle {n : WithTop ℕ∞} {a b c : ℝ} (hab : a < b + c)
    (hbc : b < a + c) (hca : c < a + b) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ ↦ linkTriangleAngle p.1 p.2.1 p.2.2) (a, b, c) := by
  have hlt := abs_lt.mp (abs_linkTriangleCos_lt_one hab hbc hca)
  have h1 : ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ ↦ p.1) (a, b, c) := contDiffAt_fst
  have h2 : ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ ↦ p.2.1) (a, b, c) :=
    contDiffAt_fst.comp (a, b, c) contDiffAt_snd
  have h3 : ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ ↦ p.2.2) (a, b, c) :=
    contDiffAt_snd.comp (a, b, c) contDiffAt_snd
  have hpos : 0 < 2 * a * b := mul_pos (mul_pos two_pos (by linarith)) (by linarith)
  exact (Real.contDiffAt_arccos hlt.1.ne' hlt.2.ne).comp (a, b, c)
    ((((h1.pow 2).add (h2.pow 2)).sub (h3.pow 2)).div ((contDiffAt_const.mul h1).mul h2) hpos.ne')

/-- Uniform small-angle upper bound: if `c ≤ L`, taking `a, b` sufficiently large forces
`linkTriangleAngle a b c < ε`. -/
theorem exists_linkTriangleAngle_lt_of_le_const {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    ∃ M > 0, ∀ a b c : ℝ, M ≤ a → M ≤ b → 0 < c → c ≤ L → a < b + c → b < a + c →
      linkTriangleAngle a b c < ε := by
  set δ := min ε (Real.pi / 2)
  have hδ_pos : 0 < δ := lt_min hε Real.pi_div_two_pos
  have hδ_le_pi : δ ≤ Real.pi := (min_le_right _ _).trans (by linarith [Real.pi_pos])
  have hgap : 0 < 1 - Real.cos δ := sub_pos.mpr <| by
    simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hδ_pos.le, hδ_le_pi⟩ hδ_pos
  refine ⟨L + L ^ 2 / (1 - Real.cos δ) + 1, by positivity, fun a b c ha hb hc hcL hab hbc ↦ ?_⟩
  have hq : 0 ≤ L ^ 2 / (1 - Real.cos δ) := by positivity
  have hpos : 0 < a ∧ 0 < b := ⟨by linarith, by linarith⟩
  have hM_sq : L ^ 2 / (1 - Real.cos δ) < 2 * a * b := by nlinarith [hpos.1, hpos.2]
  have hcos_gt : Real.cos δ < linkTriangleCos a b c := by
    have h1 : 1 - linkTriangleCos a b c = (c ^ 2 - (a - b) ^ 2) / (2 * a * b) := by
      rw [linkTriangleCos_def]; field_simp [hpos.1.ne', hpos.2.ne']; ring
    have h2 := div_le_div_of_nonneg_right (c := 2 * a * b)
      (show c ^ 2 - (a - b) ^ 2 ≤ L ^ 2 by nlinarith [sq_nonneg (a - b)]) (by nlinarith)
    have h3 : L ^ 2 / (2 * a * b) < 1 - Real.cos δ := by
      rw [div_lt_iff₀ (by nlinarith)]; nlinarith [(div_lt_iff₀ hgap).mp hM_sq]
    linarith
  have harc := Real.arccos_lt_arccos (Real.neg_one_le_cos δ) hcos_gt
    (abs_lt.mp (abs_linkTriangleCos_lt_one hab hbc (by linarith))).2.le
  rw [Real.arccos_cos hδ_pos.le hδ_le_pi] at harc; exact harc.trans_le (min_le_left _ _)

end LinkTriangle

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Non-vacuity witness for `IsDistanceLike`. -/
theorem exists_isDistanceLike : ∃ ρ : ℝ → ℝ, IsDistanceLike ρ :=
  ⟨distanceLike 0 1, isDistanceLike_distanceLike 0 zero_lt_one⟩

/-- Non-tautology witness for `IsDistanceLike`: the constant function `1` is not distance-like. -/
theorem exists_not_isDistanceLike : ∃ ρ : ℝ → ℝ, ¬ IsDistanceLike ρ :=
  ⟨fun _ ↦ 1, fun ⟨_, _, hb, h⟩ ↦ not_periodic_distanceLike hb zero_lt_one fun _ ↦ by rw [← h]⟩

/-- Concrete `k = 2` concave piecewise distance-like function with nontrivial kinks `(-1, 1)` on
`Fin 2`, centers `(-2, 0, 2)` on `Fin 3`, and unit amplitudes `(1, 1, 1)`. -/
noncomputable def examplePiecewiseDistanceLike : PiecewiseDistanceLike 2 where
  kinks i := 2 * (i.val : ℝ) - 1
  strictMono_kinks := fun _ _ h ↦ by linarith [show (_ : ℝ) < _ from Nat.cast_lt.mpr h]
  a i := 2 * (i.val : ℝ) - 2
  b _ := 1
  b_pos _ := zero_lt_one
  continuous_at_kink i := by
    simp only [distanceLike_def, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one,
      one_mul, show 2 * (i.val : ℝ) - 1 - (2 * (i.val : ℝ) - 2) = 1 by ring,
      show 2 * (i.val : ℝ) - 1 - (2 * ((i.val : ℝ) + 1) - 2) = -1 by ring, Real.cosh_neg]
  strictConcave_at_kink i := by
    simp only [deriv_distanceLike, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one,
      one_mul, show 2 * (i.val : ℝ) - 1 - (2 * (i.val : ℝ) - 2) = 1 by ring,
      show 2 * (i.val : ℝ) - 1 - (2 * ((i.val : ℝ) + 1) - 2) = -1 by ring, Real.cosh_neg]
    apply div_lt_div_of_pos_right _ (Real.sqrt_pos.mpr (by positivity))
    rw [Real.sinh_neg]; linarith [Real.sinh_pos_iff.mpr (zero_lt_one : (0 : ℝ) < 1)]

/-- Non-vacuity witness for `PiecewiseDistanceLike 2`: `examplePiecewiseDistanceLike` strictly
dominates the shared-asymptotics single distance-like function `distanceLike 0 (exp (-2))`. -/
theorem examplePiecewiseDistanceLike_gt (x : ℝ) :
    distanceLike 0 (Real.exp (-2)) x < examplePiecewiseDistanceLike.eval x := by
  have hbot : Real.exp (-2) * Real.exp 0 = examplePiecewiseDistanceLike.b 0 *
      Real.exp (examplePiecewiseDistanceLike.a 0) := by simp [examplePiecewiseDistanceLike]
  have htop : Real.exp (-2) * Real.exp (-0) = examplePiecewiseDistanceLike.b (Fin.last 2) *
      Real.exp (-examplePiecewiseDistanceLike.a (Fin.last 2)) := by
    simp [examplePiecewiseDistanceLike, Fin.last]; norm_num
  refine lt_of_le_of_ne (examplePiecewiseDistanceLike.distanceLike_le_eval_of_shared_ends
    (Real.exp_pos _) hbot htop x) fun heq ↦ ?_
  have h0 := (examplePiecewiseDistanceLike.eq_zero_and_eval_eq_of_shared_ends_of_eval_le
    (Real.exp_pos _) hbot htop heq.symm.le).1; omega

/-- Non-vacuity witness for `linkTriangleAngle`: an equilateral unit triangle has angle `π / 3`. -/
theorem linkTriangleAngle_equilateral : linkTriangleAngle 1 1 1 = Real.pi / 3 := by
  rw [linkTriangleAngle_def, linkTriangleCos_def,
    show (1 ^ 2 + 1 ^ 2 - 1 ^ 2) / (2 * 1 * 1) = Real.cos (Real.pi / 3) by
      rw [Real.cos_pi_div_three]; norm_num,
    Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

end Witnesses

end TauCeti.Hyperboloid
