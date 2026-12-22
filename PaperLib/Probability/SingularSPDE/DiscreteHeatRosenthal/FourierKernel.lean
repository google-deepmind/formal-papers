module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Continuous-Time Lattice Heat Kernel on `ℤ`, Fourier Calculus, and Exponential Tail Moments

Formalizes the nearest-neighbor discrete Laplacian on `ℤ`, the continuous-time simple symmetric
random walk (SSRW) lattice heat kernel `discreteHeatKernel` via its real Fourier integral and
Poisson jump expansion, exact forward and backward lattice heat ODEs on `ℝ` and `[0, ∞)`,
spatial mass conservation, strict positivity, the Chapman–Kolmogorov semigroup identity, and
exponential spatial moment bounds.

## Main declarations

* Nearest-neighbor discrete Laplacian: `ProbabilityTheory.DiscreteHeat.discreteLaplacian`,
  `ProbabilityTheory.DiscreteHeat.abs_discreteLaplacian_le`,
  `ProbabilityTheory.DiscreteHeat.tsum_mul_discreteLaplacian_eq`.
* Real Fourier & lattice heat kernel: `ProbabilityTheory.DiscreteHeat.discreteHeatFourier`,
  `ProbabilityTheory.DiscreteHeat.discreteHeatKernel`,
  `ProbabilityTheory.DiscreteHeat.discreteHeatKernel_zero_time`,
  `ProbabilityTheory.DiscreteHeat.discreteLaplacian_discreteHeatKernel`.
* Lattice heat ODE: `ProbabilityTheory.DiscreteHeat.hasDerivAt_discreteHeatFourier`,
  `ProbabilityTheory.DiscreteHeat.hasDerivAt_discreteHeatKernel`,
  `ProbabilityTheory.DiscreteHeat.hasDerivWithinAt_discreteHeatKernel_Ici`,
  `ProbabilityTheory.DiscreteHeat.not_continuousAt_discreteHeatKernel_zero_zero`,
  `ProbabilityTheory.DiscreteHeat.hasDerivWithinAt_discreteHeatKernel_sub`,
  `ProbabilityTheory.DiscreteHeat.discreteHeatKernel_eq_add_integral_discreteLaplacian`.
* SSRW, Poisson series, semigroup, & exponential moments: `ProbabilityTheory.DiscreteHeat.ssrwProb`,
  `ProbabilityTheory.DiscreteHeat.ssrwProb_eq_fourier`,
  `ProbabilityTheory.DiscreteHeat.discreteHeatKernel_eq_poisson_tsum`,
  `ProbabilityTheory.DiscreteHeat.discreteHeatKernel_pos`,
  `ProbabilityTheory.DiscreteHeat.tsum_discreteHeatKernel`,
  `ProbabilityTheory.DiscreteHeat.tsum_discreteHeatKernel_conv`,
  `ProbabilityTheory.DiscreteHeat.tsum_discreteHeatKernel_mul_exp`,
  `ProbabilityTheory.DiscreteHeat.tsum_discreteHeatKernel_mul_exp_abs_le`,
  `ProbabilityTheory.DiscreteHeat.tsum_abs_discreteLaplacian_discreteHeatKernel_mul_exp_abs_le`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory.DiscreteHeat

/-! ### 1. Nearest-Neighbor Discrete Laplacian on `ℤ` -/

/-- Nearest-neighbor discrete Laplacian $(\Delta_{\mathrm{disc}} u)(x) = u(x + 1) + u(x - 1) -
2 u(x)$ on $\mathbb{Z}$. -/
def discreteLaplacian (u : ℤ → ℝ) (x : ℤ) : ℝ := u (x + 1) + u (x - 1) - 2 * u x

lemma discreteLaplacian_def (u : ℤ → ℝ) (x : ℤ) :
    discreteLaplacian u x = u (x + 1) + u (x - 1) - 2 * u x := rfl

@[simp, grind =] lemma discreteLaplacian_zero (x : ℤ) : discreteLaplacian 0 x = 0 := by
  simp [discreteLaplacian_def]

@[simp] lemma discreteLaplacian_const (c : ℝ) (x : ℤ) : discreteLaplacian (fun _ ↦ c) x = 0 := by
  rw [discreteLaplacian_def]; ring

@[simp, grind =] lemma discreteLaplacian_add (u v : ℤ → ℝ) (x : ℤ) :
    discreteLaplacian (u + v) x = discreteLaplacian u x + discreteLaplacian v x := by
  simp only [discreteLaplacian_def, Pi.add_apply]; ring

@[simp, grind =] lemma discreteLaplacian_sub (u v : ℤ → ℝ) (x : ℤ) :
    discreteLaplacian (u - v) x = discreteLaplacian u x - discreteLaplacian v x := by
  simp only [discreteLaplacian_def, Pi.sub_apply]; ring

@[simp, grind =] lemma discreteLaplacian_neg (u : ℤ → ℝ) (x : ℤ) :
    discreteLaplacian (-u) x = -discreteLaplacian u x := by
  simp only [discreteLaplacian_def, Pi.neg_apply]; ring

@[simp, grind =] lemma discreteLaplacian_smul (c : ℝ) (u : ℤ → ℝ) (x : ℤ) :
    discreteLaplacian (c • u) x = c * discreteLaplacian u x := by
  simp only [discreteLaplacian_def, Pi.smul_apply, smul_eq_mul]; ring

@[simp] lemma discreteLaplacian_mul_const (u : ℤ → ℝ) (c : ℝ) (x : ℤ) :
    discreteLaplacian (fun y ↦ u y * c) x = discreteLaplacian u x * c := by
  simp only [discreteLaplacian_def]; ring

/-- Translation invariance of `discreteLaplacian` under right lattice shifts. -/
lemma discreteLaplacian_comp_add_right (u : ℤ → ℝ) (y x : ℤ) :
    discreteLaplacian (fun z ↦ u (z + y)) x = discreteLaplacian u (x + y) := by
  simp only [discreteLaplacian_def]
  rw [show x + 1 + y = x + y + 1 by omega, show x - 1 + y = x + y - 1 by omega]

/-- Reflection symmetry of `discreteLaplacian` under spatial negation $z \mapsto -z$. -/
lemma discreteLaplacian_comp_neg (u : ℤ → ℝ) (x : ℤ) :
    discreteLaplacian (fun z ↦ u (-z)) x = discreteLaplacian u (-x) := by
  simp only [discreteLaplacian_def]
  rw [show -(x + 1) = -x - 1 by omega, show -(x - 1) = -x + 1 by omega]; ring

/-- Evaluation of `discreteLaplacian` on a point spike $c \mathbf{1}_{x = 0}$ at $x = 0$. -/
lemma discreteLaplacian_indicator_zero (c : ℝ) :
    discreteLaplacian (fun x : ℤ ↦ if x = 0 then c else 0) 0 = -2 * c := by
  simp [discreteLaplacian_def]

/-- Pointwise triangle inequality bound for `discreteLaplacian`. -/
lemma abs_discreteLaplacian_le (u : ℤ → ℝ) (x : ℤ) :
    |discreteLaplacian u x| ≤ |u (x + 1)| + |u (x - 1)| + 2 * |u x| := by
  rw [discreteLaplacian_def]; refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith [abs_add_le (u (x + 1)) (u (x - 1))]

/-- Discrete summation by parts (self-adjointness of `discreteLaplacian` on $\ell^2(\mathbb{Z})$
pairings): under absolute cross-summability of nearest-neighbor shifts, both pairings are summable
and $\sum_{x \in \mathbb{Z}} u(x)\,(\Delta_{\mathrm{disc}} v)(x) =
\sum_{x \in \mathbb{Z}} (\Delta_{\mathrm{disc}} u)(x)\,v(x)$. -/
theorem tsum_mul_discreteLaplacian_eq {u v : ℤ → ℝ}
    (h0 : Summable fun x : ℤ ↦ |u x| * |v x|) (hp : Summable fun x : ℤ ↦ |u (x + 1)| * |v x|)
    (hm : Summable fun x : ℤ ↦ |u (x - 1)| * |v x|) :
    Summable (fun x : ℤ ↦ u x * discreteLaplacian v x) ∧
      Summable (fun x : ℤ ↦ discreteLaplacian u x * v x) ∧
      (∑' x : ℤ, u x * discreteLaplacian v x) = ∑' x : ℤ, discreteLaplacian u x * v x := by
  have h0_raw : Summable fun x : ℤ ↦ u x * v x :=
    Summable.of_norm (by simpa [Real.norm_eq_abs, abs_mul] using h0)
  have hp_raw : Summable fun x : ℤ ↦ u (x + 1) * v x :=
    Summable.of_norm (by simpa [Real.norm_eq_abs, abs_mul] using hp)
  have hm_raw : Summable fun x : ℤ ↦ u (x - 1) * v x :=
    Summable.of_norm (by simpa [Real.norm_eq_abs, abs_mul] using hm)
  have hvp_raw : Summable fun x : ℤ ↦ u x * v (x + 1) := ((Equiv.addRight (1 : ℤ)).summable_iff
    (f := fun z : ℤ ↦ u (z - 1) * v z) |>.mpr hm_raw).congr fun x ↦ by simp
  have hvm_raw : Summable fun x : ℤ ↦ u x * v (x - 1) := ((Equiv.subRight (1 : ℤ)).summable_iff
    (f := fun z : ℤ ↦ u (z + 1) * v z) |>.mpr hp_raw).congr fun x ↦ by simp
  have hcongr_l : (fun x : ℤ ↦ u x * discreteLaplacian v x) =
      fun x : ℤ ↦ (u x * v (x + 1) + u x * v (x - 1)) - 2 * (u x * v x) := by
    ext x; simp only [discreteLaplacian_def]; ring
  have hcongr_r : (fun x : ℤ ↦ discreteLaplacian u x * v x) =
      fun x : ℤ ↦ (u (x + 1) * v x + u (x - 1) * v x) - 2 * (u x * v x) := by
    ext x; simp only [discreteLaplacian_def]; ring
  refine ⟨hcongr_l ▸ (hvp_raw.add hvm_raw).sub (h0_raw.mul_left 2),
    hcongr_r ▸ (hp_raw.add hm_raw).sub (h0_raw.mul_left 2), ?_⟩
  have hshift1 : (∑' x : ℤ, u x * v (x + 1)) = ∑' z : ℤ, u (z - 1) * v z := by
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (fun z : ℤ ↦ u (z - 1) * v z)]
    exact tsum_congr fun x ↦ by simp
  have hshift2 : (∑' x : ℤ, u x * v (x - 1)) = ∑' z : ℤ, u (z + 1) * v z := by
    rw [← (Equiv.subRight (1 : ℤ)).tsum_eq (fun z : ℤ ↦ u (z + 1) * v z)]
    exact tsum_congr fun x ↦ by simp
  rw [hcongr_l, hcongr_r, (hvp_raw.add hvm_raw).tsum_sub (h0_raw.mul_left 2),
    hvp_raw.tsum_add hvm_raw, (hp_raw.add hm_raw).tsum_sub (h0_raw.mul_left 2),
    hp_raw.tsum_add hm_raw, tsum_mul_left, hshift1, hshift2]; ring

/-! ### 2. Real Fourier Heat Kernel & Truncated Lattice Heat Kernel -/

private lemma integral_cos_mul_int_pi (x : ℤ) :
    (∫ θ in -Real.pi..Real.pi, Real.cos (θ * (x : ℝ))) =
      if x = 0 then 2 * Real.pi else 0 := by
  by_cases hx : x = 0
  · subst hx
    simp only [Int.cast_zero, mul_zero, Real.cos_zero, ↓reduceIte,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
  · rw [ite_eq_right hx]
    have hx' : (x : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hx
    have hd : ∀ θ : ℝ, HasDerivAt (fun t : ℝ ↦ Real.sin (t * (x : ℝ)) / (x : ℝ))
        (Real.cos (θ * (x : ℝ))) θ := fun θ ↦ by
      have h2 := ((Real.hasDerivAt_sin (θ * (x : ℝ))).scomp θ
        ((hasDerivAt_id θ).mul_const (x : ℝ))).div_const (x : ℝ)
      exact h2.congr_deriv (by simp [smul_eq_mul]; field_simp [hx'])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hd θ)
      ((by fun_prop : Continuous fun θ : ℝ ↦ Real.cos (θ * (x : ℝ))).intervalIntegrable
        (-Real.pi) Real.pi)
    have hsin1 : Real.sin (Real.pi * (x : ℝ)) = 0 := by rw [mul_comm]; exact Real.sin_int_mul_pi x
    have hsin2 : Real.sin (-Real.pi * (x : ℝ)) = 0 := by
      rw [show -Real.pi * (x : ℝ) = ((-x : ℤ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_int_mul_pi (-x)
    rw [hftc, hsin1, hsin2, zero_div, sub_self]

/-- Smooth-in-$\tau$ real Fourier integral
$(2\pi)^{-1} \int_{-\pi}^{\pi} \exp(-\alpha \tau (1 - \cos\theta))\,\cos(\theta x)\,
\mathrm{d}\theta$ for all $\alpha, \tau \in \mathbb{R}$ and $x \in \mathbb{Z}$. -/
noncomputable def discreteHeatFourier (α τ : ℝ) (x : ℤ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi,
    Real.exp (-α * τ * (1 - Real.cos θ)) * Real.cos (θ * (x : ℝ))

lemma discreteHeatFourier_def (α τ : ℝ) (x : ℤ) :
    discreteHeatFourier α τ x = (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi,
      Real.exp (-α * τ * (1 - Real.cos θ)) * Real.cos (θ * (x : ℝ)) := rfl

/-- Canonical continuous-time SSRW lattice heat kernel on $\mathbb{Z}$: defined for
$\alpha > 0, \tau \ge 0$ by the real Fourier integral `discreteHeatFourier α τ x` (which equals
$\mathbf{1}_{x = 0}$ at $\tau = 0$) and extended by $0$ for $\tau < 0$ or $\alpha \le 0$. -/
noncomputable def discreteHeatKernel (α τ : ℝ) (x : ℤ) : ℝ :=
  if 0 < α ∧ 0 ≤ τ then discreteHeatFourier α τ x else 0

lemma discreteHeatKernel_def (α τ : ℝ) (x : ℤ) :
    discreteHeatKernel α τ x = if 0 < α ∧ 0 ≤ τ then discreteHeatFourier α τ x else 0 := rfl

/-- Explicit real Fourier integral representation of `discreteHeatKernel` for $\alpha > 0,
\tau \ge 0$. -/
theorem discreteHeatKernel_of_pos_of_nonneg {α τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) (x : ℤ) :
    discreteHeatKernel α τ x = (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi,
      Real.exp (-α * τ * (1 - Real.cos θ)) * Real.cos (θ * (x : ℝ)) := by
  simp [discreteHeatKernel_def, discreteHeatFourier_def, hα, hτ]

/-- Agreement of `discreteHeatKernel` with `discreteHeatFourier` for $\alpha > 0, \tau \ge 0$. -/
theorem discreteHeatKernel_eq_discreteHeatFourier {α τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) (x : ℤ) :
    discreteHeatKernel α τ x = discreteHeatFourier α τ x := by simp [discreteHeatKernel_def, hα, hτ]

@[simp, grind =] lemma discreteHeatKernel_of_nonpos_left {α : ℝ} (hα : α ≤ 0) (τ : ℝ) (x : ℤ) :
    discreteHeatKernel α τ x = 0 := by simp [discreteHeatKernel_def, not_lt.mpr hα]

@[simp, grind =] lemma discreteHeatKernel_of_neg_right (α : ℝ) {τ : ℝ} (hτ : τ < 0) (x : ℤ) :
    discreteHeatKernel α τ x = 0 := by simp [discreteHeatKernel_def, not_le.mpr hτ]

@[simp] lemma discreteHeatFourier_zero_time (α : ℝ) (x : ℤ) :
    discreteHeatFourier α 0 x = if x = 0 then 1 else 0 := by
  rw [discreteHeatFourier_def]
  simp only [mul_zero, zero_mul, Real.exp_zero, one_mul, integral_cos_mul_int_pi]
  split_ifs
  · exact inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  · simp

@[simp, grind =] lemma discreteHeatKernel_zero_time {α : ℝ} (hα : 0 < α) (x : ℤ) :
    discreteHeatKernel α 0 x = if x = 0 then 1 else 0 := by
  rw [discreteHeatKernel_eq_discreteHeatFourier hα le_rfl, discreteHeatFourier_zero_time]

@[simp] lemma discreteHeatFourier_neg_space (α τ : ℝ) (x : ℤ) :
    discreteHeatFourier α τ (-x) = discreteHeatFourier α τ x := by
  simp only [discreteHeatFourier_def, Int.cast_neg, mul_neg, Real.cos_neg]

@[simp] lemma discreteHeatKernel_neg_space (α τ : ℝ) (x : ℤ) :
    discreteHeatKernel α τ (-x) = discreteHeatKernel α τ x := by
  simp only [discreteHeatKernel_def, discreteHeatFourier_neg_space]

private lemma cos_int_shift_add (θ : ℝ) (x : ℤ) :
    Real.cos (θ * ((x + 1 : ℤ) : ℝ)) + Real.cos (θ * ((x - 1 : ℤ) : ℝ)) =
      2 * Real.cos (θ * (x : ℝ)) * Real.cos θ := by
  rw [show θ * ((x + 1 : ℤ) : ℝ) = θ * (x : ℝ) + θ by push_cast; ring,
    show θ * ((x - 1 : ℤ) : ℝ) = θ * (x : ℝ) - θ by push_cast; ring]
  linarith [Real.cos_add (θ * (x : ℝ)) θ, Real.cos_sub (θ * (x : ℝ)) θ]

/-- Fourier symbol representation of $\frac{\alpha}{2}\Delta_{\mathrm{disc}}$ acting on
`discreteHeatFourier`. -/
theorem discreteLaplacian_discreteHeatFourier (α τ : ℝ) (x : ℤ) :
    (α / 2) * discreteLaplacian (discreteHeatFourier α τ) x = (2 * Real.pi)⁻¹ *
      ∫ θ in -Real.pi..Real.pi, (-α * (1 - Real.cos θ)) *
        Real.exp (-α * τ * (1 - Real.cos θ)) * Real.cos (θ * (x : ℝ)) := by
  let g : ℝ → ℝ := fun θ ↦ Real.exp (-α * τ * (1 - Real.cos θ))
  have hg_cont : Continuous g := by fun_prop
  have hint (y : ℤ) : IntervalIntegrable (fun θ ↦ g θ * Real.cos (θ * (y : ℝ)))
      volume (-Real.pi) Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [discreteLaplacian_def, discreteHeatFourier_def, discreteHeatFourier_def,
    discreteHeatFourier_def]
  have hlin {I₁ I₂ I₀ : ℝ} : (α / 2) * ((2 * Real.pi)⁻¹ * I₁ + (2 * Real.pi)⁻¹ * I₂ -
      2 * ((2 * Real.pi)⁻¹ * I₀)) = (2 * Real.pi)⁻¹ * ((α / 2) * ((I₁ + I₂) - (2 : ℝ) * I₀)) :=
    by ring
  rw [hlin, ← intervalIntegral.integral_add (hint (x + 1)) (hint (x - 1)),
    ← intervalIntegral.integral_const_mul (2 : ℝ),
    ← intervalIntegral.integral_sub ((hint (x + 1)).add (hint (x - 1))) ((hint x).const_mul 2),
    ← intervalIntegral.integral_const_mul (α / 2)]
  congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  dsimp only [g]
  linear_combination (α / 2) * Real.exp (-α * τ * (1 - Real.cos θ)) * cos_int_shift_add θ x

/-- Fourier symbol representation of $\frac{\alpha}{2}\Delta_{\mathrm{disc}}$ acting on
`discreteHeatKernel` for $\alpha > 0$ and $\tau \ge 0$. -/
theorem discreteLaplacian_discreteHeatKernel {α τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) (x : ℤ) :
    (α / 2) * discreteLaplacian (discreteHeatKernel α τ) x = (2 * Real.pi)⁻¹ *
      ∫ θ in -Real.pi..Real.pi, (-α * (1 - Real.cos θ)) *
        Real.exp (-α * τ * (1 - Real.cos θ)) * Real.cos (θ * (x : ℝ)) := by
  rw [show discreteHeatKernel α τ = discreteHeatFourier α τ from
    funext (discreteHeatKernel_eq_discreteHeatFourier hα hτ)]
  exact discreteLaplacian_discreteHeatFourier α τ x

/-! ### 3. Exact Forward and Backward Lattice Heat ODE -/

/-- Exact forward lattice heat ODE on all of $\mathbb{R}$ for the real Fourier kernel:
$\partial_\tau (\mathrm{discreteHeatFourier}\,\alpha\,\tau\,x) =
\frac{\alpha}{2}\Delta_{\mathrm{disc}}(\mathrm{discreteHeatFourier}\,\alpha\,\tau)(x)$. -/
theorem hasDerivAt_discreteHeatFourier (α τ : ℝ) (x : ℤ) :
    HasDerivAt (fun s ↦ discreteHeatFourier α s x)
      ((α / 2) * discreteLaplacian (discreteHeatFourier α τ) x) τ := by
  let F : ℝ → ℝ → ℝ := fun s θ ↦ Real.exp (-α * s * (1 - Real.cos θ)) * Real.cos (θ * (x : ℝ))
  let F' : ℝ → ℝ → ℝ := fun s θ ↦
    (-α * (1 - Real.cos θ)) * Real.exp (-α * s * (1 - Real.cos θ)) * Real.cos (θ * (x : ℝ))
  let B : ℝ := 2 * |α| * Real.exp (2 * |α| * (|τ| + 1))
  have hs : Metric.ball τ 1 ∈ 𝓝 τ := Metric.ball_mem_nhds τ zero_lt_one
  have hF_meas : ∀ᶠ s in 𝓝 τ,
      AEStronglyMeasurable (F s) (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) :=
    Eventually.of_forall fun s ↦ (by fun_prop : Continuous (F s)).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F τ) volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous (F τ)).intervalIntegrable _ _
  have hF'_meas : AEStronglyMeasurable (F' τ) (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) :=
    (by fun_prop : Continuous (F' τ)).aestronglyMeasurable
  have h_bound : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (-Real.pi) Real.pi →
      ∀ s ∈ Metric.ball τ 1, ‖F' s θ‖ ≤ B := .of_forall fun θ _ s hs_ball ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at hs_ball
    have hs_abs : |s| ≤ |τ| + 1 := by linarith [abs_sub_abs_le_abs_sub s τ]
    have h1cos_abs : |1 - Real.cos θ| ≤ 2 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one θ))]; linarith [Real.neg_one_le_cos θ]
    have hexp_arg : -α * s * (1 - Real.cos θ) ≤ 2 * |α| * (|τ| + 1) := by
      have hle1 : -α * s * (1 - Real.cos θ) ≤ |α| * |s| * |1 - Real.cos θ| := by
        simpa [abs_mul, abs_neg] using le_abs_self (-α * s * (1 - Real.cos θ))
      have hle2 : |α| * |s| * |1 - Real.cos θ| ≤ |α| * (|τ| + 1) * 2 := by gcongr
      linarith
    rw [Real.norm_eq_abs]; dsimp only [F', B]
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    have hexp_le := Real.exp_le_exp.mpr hexp_arg
    have hcos_le := Real.abs_cos_le_one (θ * (x : ℝ))
    calc |α| * |1 - Real.cos θ| * Real.exp (-α * s * (1 - Real.cos θ)) * |Real.cos (θ * (x : ℝ))|
      _ ≤ |α| * 2 * Real.exp (2 * |α| * (|τ| + 1)) * 1 := by gcongr
      _ = 2 * |α| * Real.exp (2 * |α| * (|τ| + 1)) := by ring
  have h_diff : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (-Real.pi) Real.pi →
      ∀ s ∈ Metric.ball τ 1, HasDerivAt (fun r ↦ F r θ) (F' s θ) s := .of_forall fun θ _ s _ ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ -α * r * (1 - Real.cos θ)) (-α * (1 - Real.cos θ)) s := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        ((hasDerivAt_id s).const_mul (-α)).mul_const (1 - Real.cos θ)
    exact (((Real.hasDerivAt_exp _).scomp s hlin).mul_const
      (Real.cos (θ * (x : ℝ)))).congr_deriv (by dsimp only [F']; rw [smul_eq_mul])
  have hmain := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2.const_mul (2 * Real.pi)⁻¹
  rw [discreteLaplacian_discreteHeatFourier]
  exact hmain.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

private lemma differentiable_discreteHeatFourier (α : ℝ) (x : ℤ) :
    Differentiable ℝ (fun τ ↦ discreteHeatFourier α τ x) :=
  fun τ ↦ (hasDerivAt_discreteHeatFourier α τ x).differentiableAt

/-- Continuity of $\tau \mapsto \mathrm{discreteHeatFourier}\,\alpha\,\tau\,x$ on $\mathbb{R}$. -/
theorem continuous_discreteHeatFourier (α : ℝ) (x : ℤ) :
    Continuous (fun τ ↦ discreteHeatFourier α τ x) :=
  (differentiable_discreteHeatFourier α x).continuous

/-- Continuity of $\tau \mapsto \Delta_{\mathrm{disc}}(\mathrm{discreteHeatFourier}\,\alpha\,\tau)
(x)$ on $\mathbb{R}$. -/
theorem continuous_discreteLaplacian_discreteHeatFourier (α : ℝ) (x : ℤ) :
    Continuous (fun τ ↦ discreteLaplacian (discreteHeatFourier α τ) x) := by
  simp only [discreteLaplacian_def]
  exact ((continuous_discreteHeatFourier α (x + 1)).add
    (continuous_discreteHeatFourier α (x - 1))).sub
    (continuous_const.mul (continuous_discreteHeatFourier α x))

/-- Continuity of $\tau \mapsto \mathrm{discreteHeatKernel}\,\alpha\,\tau\,x$ on $[0, \infty)$. -/
theorem continuousOn_discreteHeatKernel_Ici (α : ℝ) (x : ℤ) :
    ContinuousOn (fun τ ↦ discreteHeatKernel α τ x) (Ici 0) := by
  by_cases hα : 0 < α
  · exact (continuous_discreteHeatFourier α x).continuousOn.congr fun τ hτ ↦
      discreteHeatKernel_eq_discreteHeatFourier hα hτ x
  · exact (continuousOn_const (c := (0 : ℝ))).congr fun τ _ ↦
      discreteHeatKernel_of_nonpos_left (not_lt.mp hα) τ x

/-- Exact forward lattice heat ODE on $(0, \infty)$ for `discreteHeatKernel` ($\alpha > 0,
\tau > 0$). -/
theorem hasDerivAt_discreteHeatKernel {α τ : ℝ} (hα : 0 < α) (hτ : 0 < τ) (x : ℤ) :
    HasDerivAt (fun s ↦ discreteHeatKernel α s x)
      ((α / 2) * discreteLaplacian (discreteHeatKernel α τ) x) τ := by
  have hev : (fun s ↦ discreteHeatKernel α s x) =ᶠ[𝓝 τ] fun s ↦ discreteHeatFourier α s x := by
    filter_upwards [Ioi_mem_nhds hτ] with s hs
    exact discreteHeatKernel_eq_discreteHeatFourier hα hs.le x
  rw [show discreteHeatKernel α τ = discreteHeatFourier α τ from
    funext (discreteHeatKernel_eq_discreteHeatFourier hα hτ.le)]
  exact (hasDerivAt_discreteHeatFourier α τ x).congr_of_eventuallyEq hev

/-- Exact right-hand lattice heat ODE on $[0, \infty)$ for `discreteHeatKernel` ($\alpha > 0,
\tau \ge 0$), including the initial boundary $\tau = 0$. -/
theorem hasDerivWithinAt_discreteHeatKernel_Ici {α τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) (x : ℤ) :
    HasDerivWithinAt (fun s ↦ discreteHeatKernel α s x)
      ((α / 2) * discreteLaplacian (discreteHeatKernel α τ) x) (Ici 0) τ := by
  rw [show discreteHeatKernel α τ = discreteHeatFourier α τ from
    funext (discreteHeatKernel_eq_discreteHeatFourier hα hτ)]
  exact ((hasDerivAt_discreteHeatFourier α τ x).hasDerivWithinAt).congr
    (fun s hs ↦ discreteHeatKernel_eq_discreteHeatFourier hα hs x)
    (discreteHeatKernel_eq_discreteHeatFourier hα hτ x)

/-- Sharpness witness for restricting two-sided differentiation at $\tau = 0$: for $\alpha > 0$,
`s ↦ discreteHeatKernel α s 0` jumps from $0$ on $(-\infty, 0)$ to $1$ at $s = 0$, hence is not
continuous (and a fortiori not two-sided differentiable) at $s = 0$. -/
theorem not_continuousAt_discreteHeatKernel_zero_zero {α : ℝ} (hα : 0 < α) :
    ¬ ContinuousAt (fun s ↦ discreteHeatKernel α s 0) 0 := by
  intro hcont
  have hlim1 : Tendsto (fun n : ℕ ↦ (-(1 / ((n : ℝ) + 1)) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have hlim2 := hcont.tendsto.comp hlim1
  have hev : (fun n : ℕ ↦ discreteHeatKernel α (-(1 / ((n : ℝ) + 1))) 0) = fun _ ↦ 0 := by
    ext n; apply discreteHeatKernel_of_neg_right
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  rw [Function.comp_def, hev, discreteHeatKernel_zero_time hα 0, ite_eq_left rfl] at hlim2
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hlim2)

/-- Backward time-reversed derivative of $s \mapsto \mathrm{discreteHeatKernel}\,\alpha\,(\tau - s)
\,x$ on $[a, \tau]$ for $\alpha > 0$ and $u \in [a, \tau]$. -/
theorem hasDerivWithinAt_discreteHeatKernel_sub {α : ℝ} (hα : 0 < α) {a τ u : ℝ}
    (hu : u ∈ Icc a τ) (x : ℤ) :
    HasDerivWithinAt (fun s ↦ discreteHeatKernel α (τ - s) x)
      (-((α / 2) * discreteLaplacian (discreteHeatKernel α (τ - u)) x)) (Icc a τ) u := by
  have hsub : HasDerivWithinAt (fun s : ℝ ↦ τ - s) (-1) (Icc a τ) u := by
    have h1 := ((hasDerivAt_const u τ).sub (hasDerivAt_id u)).hasDerivWithinAt (s := Icc a τ)
    exact (h1.congr (fun _ _ ↦ rfl) rfl).congr_deriv (by ring)
  exact ((hasDerivWithinAt_discreteHeatKernel_Ici hα (sub_nonneg.mpr hu.2) x).scomp u hsub
    fun s hs ↦ sub_nonneg.mpr hs.2).congr_deriv (by simp [smul_eq_mul])

/-- Integral form of the lattice heat equation on $[0, \tau]$ for $\alpha > 0$ and $\tau \ge 0$. -/
theorem discreteHeatKernel_eq_add_integral_discreteLaplacian {α τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ)
    (x : ℤ) : discreteHeatKernel α τ x = discreteHeatKernel α 0 x +
      ∫ u in (0 : ℝ)..τ, (α / 2) * discreteLaplacian (discreteHeatKernel α u) x := by
  have hcongr_int : ∫ u in (0 : ℝ)..τ, (α / 2) * discreteLaplacian (discreteHeatKernel α u) x =
      ∫ u in (0 : ℝ)..τ, (α / 2) * discreteLaplacian (discreteHeatFourier α u) x :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le hτ] at hu
      rw [show discreteHeatKernel α u = discreteHeatFourier α u from
        funext (discreteHeatKernel_eq_discreteHeatFourier hα hu.1)]
  rw [hcongr_int, discreteHeatKernel_eq_discreteHeatFourier hα hτ,
    discreteHeatKernel_eq_discreteHeatFourier hα le_rfl]
  have hcont : Continuous fun u ↦ (α / 2) * discreteLaplacian (discreteHeatFourier α u) x :=
    continuous_const.mul (continuous_discreteLaplacian_discreteHeatFourier α x)
  linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_discreteHeatFourier α u x) (hcont.intervalIntegrable 0 τ)]

/-- Backward spatial shift symmetry $\Delta_{\mathrm{disc}}(y \mapsto p_\tau(x - y))(y) =
(\Delta_{\mathrm{disc}} p_\tau)(x - y)$. -/
theorem discreteLaplacian_discreteHeatKernel_sub_right (α τ : ℝ) (x y : ℤ) :
    discreteLaplacian (fun z ↦ discreteHeatKernel α τ (x - z)) y =
      discreteLaplacian (discreteHeatKernel α τ) (x - y) := by
  simp only [discreteLaplacian_def]
  rw [show x - (y + 1) = (x - y) - 1 by omega, show x - (y - 1) = (x - y) + 1 by omega]; ring

/-- Forward spatial shift symmetry $\Delta_{\mathrm{disc}}(z \mapsto p_\tau(z - y))(x) =
(\Delta_{\mathrm{disc}} p_\tau)(x - y)$. -/
theorem discreteLaplacian_discreteHeatKernel_sub_left (α τ : ℝ) (x y : ℤ) :
    discreteLaplacian (fun z ↦ discreteHeatKernel α τ (z - y)) x =
      discreteLaplacian (discreteHeatKernel α τ) (x - y) := by
  simpa [sub_eq_add_neg] using discreteLaplacian_comp_add_right (discreteHeatKernel α τ) (-y) x

/-! ### 4. SSRW Jump Probabilities, Poisson Expansion, Semigroup, and Exponential Moments -/

/-- $n$-step simple symmetric random walk (SSRW) transition probability on $\mathbb{Z}$ starting at
$0$: $P_0(x) = \mathbf{1}_{x = 0}$ and $P_{n+1}(x) = \frac{1}{2}(P_n(x - 1) + P_n(x + 1))$. -/
noncomputable def ssrwProb : ℕ → ℤ → ℝ
  | 0, x => if x = 0 then 1 else 0
  | n + 1, x => (ssrwProb n (x - 1) + ssrwProb n (x + 1)) / 2

@[simp, grind =] lemma ssrwProb_zero (x : ℤ) : ssrwProb 0 x = if x = 0 then 1 else 0 := rfl

@[simp, grind =] lemma ssrwProb_succ (n : ℕ) (x : ℤ) :
    ssrwProb (n + 1) x = (ssrwProb n (x - 1) + ssrwProb n (x + 1)) / 2 := rfl

@[simp] lemma ssrwProb_neg (n : ℕ) (x : ℤ) : ssrwProb n (-x) = ssrwProb n x := by
  induction n generalizing x with
  | zero => simp [neg_eq_zero]
  | succ n ih =>
    simp only [ssrwProb_succ]
    rw [show -x - 1 = -(x + 1) by omega, show -x + 1 = -(x - 1) by omega, ih, ih]; ring

/-- Nonnegativity $P_n(x) \ge 0$ of `ssrwProb`. -/
theorem ssrwProb_nonneg (n : ℕ) (x : ℤ) : 0 ≤ ssrwProb n x := by
  induction n generalizing x with
  | zero => simp only [ssrwProb_zero]; split_ifs <;> norm_num
  | succ n ih => rw [ssrwProb_succ]; linarith [ih (x - 1), ih (x + 1)]

/-- Finite light-cone support: `ssrwProb n x = 0` whenever `n < x.natAbs`. -/
theorem ssrwProb_eq_zero_of_natAbs_gt {n : ℕ} {x : ℤ} (hx : n < x.natAbs) :
    ssrwProb n x = 0 := by
  induction n generalizing x with
  | zero => rw [ssrwProb_zero, ite_eq_right]; rintro rfl; simp at hx
  | succ n ih => rw [ssrwProb_succ, ih (by omega), ih (by omega), add_zero, zero_div]

private lemma ssrwProb_pos_of_le_of_even :
    ∀ (n : ℕ) (x : ℤ), x.natAbs ≤ n → Even (n + x.natAbs) → 0 < ssrwProb n x
  | 0, x, hle, _ => by
    have hx0 : x = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hle); subst hx0; simp
  | n + 1, x, hle, hev => by
    rw [ssrwProb_succ]
    rcases lt_trichotomy x 0 with hneg | rfl | hpos
    · obtain ⟨k, hk⟩ := hev
      linarith [ssrwProb_pos_of_le_of_even n (x + 1) (by omega) ⟨k - 1, by omega⟩,
        ssrwProb_nonneg n (x - 1)]
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp at hev
      · obtain ⟨k, hk⟩ := hev
        have h1 : 0 < ssrwProb n 1 := ssrwProb_pos_of_le_of_even n 1 (by omega) <| by
          have h0' : (0 : ℤ).natAbs = 0 := rfl; have h1' : (1 : ℤ).natAbs = 1 := rfl
          exact ⟨k, by omega⟩
        linarith [show 0 < ssrwProb n (-1) by simpa using h1]
    · obtain ⟨k, hk⟩ := hev
      linarith [ssrwProb_pos_of_le_of_even n (x - 1) (by omega) ⟨k - 1, by omega⟩,
        ssrwProb_nonneg n (x + 1)]

private lemma summable_of_ssrwProb_left (n : ℕ) (g : ℤ → ℝ) :
    Summable fun x : ℤ ↦ ssrwProb n x * g x := by
  refine summable_of_ne_finset_zero (s := Finset.Icc (-(n : ℤ)) (n : ℤ)) fun x hx ↦ ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hx
  rw [ssrwProb_eq_zero_of_natAbs_gt (by omega), zero_mul]

/-- Summability of `ssrwProb n` on $\mathbb{Z}$. -/
theorem summable_ssrwProb (n : ℕ) : Summable (ssrwProb n) := by
  simpa using summable_of_ssrwProb_left n (fun _ ↦ 1)

/-- Fourier integral representation
$P_n(x) = (2\pi)^{-1} \int_{-\pi}^{\pi} (\cos\theta)^n \cos(\theta x)\,\mathrm{d}\theta$. -/
theorem ssrwProb_eq_fourier (n : ℕ) (x : ℤ) :
    ssrwProb n x = (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi,
      (Real.cos θ) ^ n * Real.cos (θ * (x : ℝ)) := by
  induction n generalizing x with
  | zero =>
    rw [ssrwProb_zero]; simp only [pow_zero, one_mul, integral_cos_mul_int_pi]
    split_ifs
    · exact (inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)).symm
    · simp
  | succ n ih =>
    rw [ssrwProb_succ, ih (x - 1), ih (x + 1)]
    have hint (y : ℤ) : IntervalIntegrable
        (fun θ ↦ (Real.cos θ) ^ n * Real.cos (θ * (y : ℝ))) volume (-Real.pi) Real.pi :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hlin {I₁ I₂ : ℝ} : ((2 * Real.pi)⁻¹ * I₁ + (2 * Real.pi)⁻¹ * I₂) / 2 =
        (2 * Real.pi)⁻¹ * ((2 : ℝ)⁻¹ * (I₁ + I₂)) := by ring
    rw [hlin, ← intervalIntegral.integral_add (hint (x - 1)) (hint (x + 1)),
      ← intervalIntegral.integral_const_mul (2 : ℝ)⁻¹]
    congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [pow_succ]; linear_combination (2 : ℝ)⁻¹ * (Real.cos θ) ^ n * cos_int_shift_add θ x

private lemma ssrwProb_shift_exp_aux (n : ℕ) (σ : ℝ) (k : ℤ) :
    Summable (fun x : ℤ ↦ ssrwProb n (x + k) * Real.exp (σ * (x : ℝ))) ∧
      (∑' x : ℤ, ssrwProb n (x + k) * Real.exp (σ * (x : ℝ))) =
        Real.exp (-σ * (k : ℝ)) * ∑' y : ℤ, ssrwProb n y * Real.exp (σ * (y : ℝ)) := by
  have hsum : Summable fun x : ℤ ↦ ssrwProb n (x + k) * Real.exp (σ * (x : ℝ)) :=
    ((Equiv.addRight k).summable_iff
      (f := fun y : ℤ ↦ ssrwProb n y * Real.exp (σ * ((y - k : ℤ) : ℝ))) |>.mpr
      (summable_of_ssrwProb_left n _)).congr fun x ↦ by simp
  refine ⟨hsum, ?_⟩
  rw [← (Equiv.subRight k).tsum_eq (fun x : ℤ ↦ ssrwProb n (x + k) * Real.exp (σ * (x : ℝ))),
    ← tsum_mul_left]
  refine tsum_congr fun y ↦ ?_
  change ssrwProb n (y - k + k) * Real.exp (σ * ((y - k : ℤ) : ℝ)) = _
  rw [sub_add_cancel, show σ * ((y - k : ℤ) : ℝ) = -σ * (k : ℝ) + σ * (y : ℝ) by push_cast; ring,
    Real.exp_add]; ring

/-- Exponential moment-generating function
$\sum_{x \in \mathbb{Z}} P_n(x)\,e^{\sigma x} = (\cosh \sigma)^n$ of `ssrwProb`. -/
theorem tsum_ssrwProb_mul_exp (n : ℕ) (σ : ℝ) :
    (∑' x : ℤ, ssrwProb n x * Real.exp (σ * (x : ℝ))) = (Real.cosh σ) ^ n := by
  induction n with
  | zero => simp [ssrwProb_zero]
  | succ n ih =>
    obtain ⟨hm, hshift_m⟩ := ssrwProb_shift_exp_aux n σ (-1)
    obtain ⟨hp, hshift_p⟩ := ssrwProb_shift_exp_aux n σ 1
    simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_neg] at hshift_m hshift_p
    have hm' : Summable fun x : ℤ ↦ ssrwProb n (x - 1) * Real.exp (σ * (x : ℝ)) := by
      simpa [sub_eq_add_neg] using hm
    have hshift_m' : (∑' x : ℤ, ssrwProb n (x - 1) * Real.exp (σ * (x : ℝ))) =
        Real.exp σ * ∑' y : ℤ, ssrwProb n y * Real.exp (σ * (y : ℝ)) := by
      simpa [sub_eq_add_neg] using hshift_m
    have hcongr : (fun x : ℤ ↦ ssrwProb (n + 1) x * Real.exp (σ * (x : ℝ))) =
        fun x : ℤ ↦ (2 : ℝ)⁻¹ * (ssrwProb n (x - 1) * Real.exp (σ * (x : ℝ)) +
          ssrwProb n (x + 1) * Real.exp (σ * (x : ℝ))) := by ext x; rw [ssrwProb_succ]; ring
    rw [hcongr, tsum_mul_left, hm'.tsum_add hp, hshift_m', hshift_p, ih, Real.cosh_eq, pow_succ]
    ring

/-- Unit total spatial mass $\sum_{x \in \mathbb{Z}} P_n(x) = 1$ of the $n$-step SSRW. -/
@[simp] theorem tsum_ssrwProb (n : ℕ) : (∑' x : ℤ, ssrwProb n x) = 1 := by
  simpa using tsum_ssrwProb_mul_exp n 0

/-- Discrete Chapman–Kolmogorov convolution
$\sum_{y \in \mathbb{Z}} P_m(x - y)\,P_n(y) = P_{m + n}(x)$ for `ssrwProb`. -/
theorem tsum_ssrwProb_conv (m n : ℕ) (x : ℤ) :
    (∑' y : ℤ, ssrwProb m (x - y) * ssrwProb n y) = ssrwProb (m + n) x := by
  induction m generalizing x with
  | zero =>
    have hcongr : (fun y : ℤ ↦ ssrwProb 0 (x - y) * ssrwProb n y) =
        fun y : ℤ ↦ if y = x then ssrwProb n y else 0 := by
      ext y; simp only [ssrwProb_zero]
      by_cases hy : y = x
      · subst hy; simp
      · simp [hy, sub_ne_zero.mpr (Ne.symm hy)]
    rw [hcongr, tsum_ite_eq, Nat.zero_add]
  | succ m ih =>
    have hm1 : Summable fun y : ℤ ↦ ssrwProb m (x - 1 - y) * ssrwProb n y := by
      simpa [mul_comm] using summable_of_ssrwProb_left n (fun y ↦ ssrwProb m (x - 1 - y))
    have hp1 : Summable fun y : ℤ ↦ ssrwProb m (x + 1 - y) * ssrwProb n y := by
      simpa [mul_comm] using summable_of_ssrwProb_left n (fun y ↦ ssrwProb m (x + 1 - y))
    have hcongr : (fun y : ℤ ↦ ssrwProb (m + 1) (x - y) * ssrwProb n y) =
        fun y : ℤ ↦ (2 : ℝ)⁻¹ * (ssrwProb m (x - 1 - y) * ssrwProb n y +
          ssrwProb m (x + 1 - y) * ssrwProb n y) := by
      ext y; rw [ssrwProb_succ, show x - y - 1 = x - 1 - y by omega,
        show x - y + 1 = x + 1 - y by omega]; ring
    rw [hcongr, tsum_mul_left, hm1.tsum_add hp1, ih (x - 1), ih (x + 1),
      show m + 1 + n = (m + n) + 1 by omega, ssrwProb_succ]; ring

private lemma tsum_pow_div_factorial_eq_exp (c : ℝ) :
    (∑' n : ℕ, c ^ n / (n.factorial : ℝ)) = Real.exp c := by
  rw [Real.exp_eq_exp_ℝ]; exact (NormedSpace.expSeries_div_hasSum_exp c).tsum_eq

/-- Poisson jump series expansion $\mathrm{discreteHeatFourier}\,\alpha\,\tau\,x =
e^{-\alpha \tau} \sum_{n = 0}^\infty \frac{(\alpha \tau)^n}{n!}\,P_n(x)$. -/
theorem discreteHeatFourier_eq_poisson_tsum (α τ : ℝ) (x : ℤ) :
    discreteHeatFourier α τ x =
      Real.exp (-α * τ) * ∑' n : ℕ, ((α * τ) ^ n / (n.factorial : ℝ)) * ssrwProb n x := by
  let μ : Measure ℝ := volume.restrict (Ioc (-Real.pi) Real.pi)
  have hfin_μ : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let F : ℕ → ℝ → ℝ := fun n θ ↦
    ((α * τ) ^ n / (n.factorial : ℝ)) * ((Real.cos θ) ^ n * Real.cos (θ * (x : ℝ)))
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hF_int (n : ℕ) : Integrable (F n) μ :=
    ((by fun_prop : Continuous (F n)).intervalIntegrable (μ := volume) (-Real.pi) Real.pi).1
  have hF_bound (n : ℕ) : (∫ θ, ‖F n θ‖ ∂μ) ≤
      (2 * Real.pi) * (|α * τ| ^ n / (n.factorial : ℝ)) := by
    have hpt (θ : ℝ) : ‖F n θ‖ ≤ |α * τ| ^ n / (n.factorial : ℝ) := by
      rw [Real.norm_eq_abs]; dsimp only [F]
      have hmul : |(Real.cos θ) ^ n * Real.cos (θ * (x : ℝ))| ≤ 1 := by
        rw [abs_mul, abs_pow]
        nlinarith [pow_le_one₀ (n := n) (abs_nonneg _) (Real.abs_cos_le_one θ),
          pow_nonneg (abs_nonneg (Real.cos θ)) n, abs_nonneg (Real.cos (θ * (x : ℝ))),
          Real.abs_cos_le_one (θ * (x : ℝ))]
      rw [abs_mul, abs_div, abs_pow, Nat.abs_cast]
      exact mul_le_of_le_one_right (by positivity) hmul
    calc (∫ θ, ‖F n θ‖ ∂μ)
      _ ≤ ∫ _, (|α * τ| ^ n / (n.factorial : ℝ)) ∂μ :=
        integral_mono (hF_int n).norm (@integrable_const _ _ _ _ _ hfin_μ _) hpt
      _ = (2 * Real.pi) * (|α * τ| ^ n / (n.factorial : ℝ)) := by
        rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), smul_eq_mul]; ring
  have hF_sum : Summable fun n : ℕ ↦ ∫ θ, ‖F n θ‖ ∂μ :=
    Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_bound
      ((Real.summable_pow_div_factorial |α * τ|).mul_left (2 * Real.pi))
  have hpointwise (θ : ℝ) : (∑' n : ℕ, F n θ) =
      Real.exp (α * τ * Real.cos θ) * Real.cos (θ * (x : ℝ)) := by
    rw [← tsum_pow_div_factorial_eq_exp (α * τ * Real.cos θ), ← tsum_mul_right]
    exact tsum_congr fun n ↦ by dsimp only [F]; rw [mul_pow]; ring
  have hint_tsum := (MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
  rw [discreteHeatFourier_def]
  have hrewrite : (∫ θ in -Real.pi..Real.pi,
        Real.exp (-α * τ * (1 - Real.cos θ)) * Real.cos (θ * (x : ℝ))) =
      Real.exp (-α * τ) * ∫ θ, (∑' n : ℕ, F n θ) ∂μ := by
    rw [intervalIntegral.integral_of_le hpi_le]; simp_rw [hpointwise]; rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun θ ↦ by
      dsimp only; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring)
  rw [hrewrite, hint_tsum, ← mul_assoc, mul_comm (2 * Real.pi)⁻¹ (Real.exp (-α * τ)), mul_assoc,
    ← tsum_mul_left]
  congr 1; refine tsum_congr fun n ↦ ?_
  have hterm : (∫ θ, F n θ ∂μ) = ((α * τ) ^ n / (n.factorial : ℝ)) *
      ∫ θ in -Real.pi..Real.pi, (Real.cos θ) ^ n * Real.cos (θ * (x : ℝ)) := by
    rw [intervalIntegral.integral_of_le hpi_le]; exact integral_const_mul _ _
  rw [hterm, ssrwProb_eq_fourier]; ring

/-- Poisson jump series representation of `discreteHeatKernel` for $\alpha > 0$ and $\tau \ge 0$. -/
theorem discreteHeatKernel_eq_poisson_tsum {α τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) (x : ℤ) :
    discreteHeatKernel α τ x =
      Real.exp (-α * τ) * ∑' n : ℕ, ((α * τ) ^ n / (n.factorial : ℝ)) * ssrwProb n x := by
  rw [discreteHeatKernel_eq_discreteHeatFourier hα hτ, discreteHeatFourier_eq_poisson_tsum]

private lemma ssrwProb_le_one (n : ℕ) (x : ℤ) : ssrwProb n x ≤ 1 := by
  rw [← tsum_ssrwProb n]; exact (summable_ssrwProb n).le_tsum x fun y _ ↦ ssrwProb_nonneg n y

private lemma summable_poisson_ssrwProb (c : ℝ) (x : ℤ) :
    Summable fun n : ℕ ↦ (c ^ n / (n.factorial : ℝ)) * ssrwProb n x := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |c|) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast,
    abs_of_nonneg (ssrwProb_nonneg n x)]
  exact mul_le_of_le_one_right (by positivity) (ssrwProb_le_one n x)

/-- Pointwise nonnegativity $p_\tau(x) \ge 0$ of `discreteHeatKernel`. -/
theorem discreteHeatKernel_nonneg (α τ : ℝ) (x : ℤ) : 0 ≤ discreteHeatKernel α τ x := by
  by_cases h : 0 < α ∧ 0 ≤ τ
  · rw [discreteHeatKernel_eq_poisson_tsum h.1 h.2]
    exact mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun n ↦ mul_nonneg
      (div_nonneg (pow_nonneg (mul_nonneg h.1.le h.2) n) (Nat.cast_nonneg _)) (ssrwProb_nonneg n x))
  · simp [discreteHeatKernel_def, h]

/-- Strict positivity $p_\tau(x) > 0$ of `discreteHeatKernel` on $\mathbb{Z}$ for $\alpha > 0,
\tau > 0$. -/
theorem discreteHeatKernel_pos {α τ : ℝ} (hα : 0 < α) (hτ : 0 < τ) (x : ℤ) :
    0 < discreteHeatKernel α τ x := by
  rw [discreteHeatKernel_eq_poisson_tsum hα hτ.le]
  refine mul_pos (Real.exp_pos _) <| (summable_poisson_ssrwProb (α * τ) x).tsum_pos
    (fun n ↦ mul_nonneg (div_nonneg (pow_nonneg (mul_pos hα hτ).le n) (Nat.cast_nonneg _))
      (ssrwProb_nonneg n x)) x.natAbs ?_
  exact mul_pos (div_pos (pow_pos (mul_pos hα hτ) _) (Nat.cast_pos.mpr (Nat.factorial_pos _)))
    (ssrwProb_pos_of_le_of_even x.natAbs x le_rfl ⟨x.natAbs, by omega⟩)

private lemma hasSum_discreteHeatKernel_mul_exp_aux {α τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) (σ : ℝ) :
    Summable (fun x : ℤ ↦ discreteHeatKernel α τ x * Real.exp (σ * (x : ℝ))) ∧
      (∑' x : ℤ, discreteHeatKernel α τ x * Real.exp (σ * (x : ℝ))) =
        Real.exp (α * (Real.cosh σ - 1) * τ) := by
  let G : ℕ → ℤ → ℝ := fun n x ↦ Real.exp (-α * τ) *
    (((α * τ) ^ n / (n.factorial : ℝ)) * (ssrwProb n x * Real.exp (σ * (x : ℝ))))
  have hG_nn : ∀ p : ℕ × ℤ, 0 ≤ Function.uncurry G p := fun ⟨n, x⟩ ↦
    mul_nonneg (Real.exp_pos _).le <| mul_nonneg
      (div_nonneg (pow_nonneg (mul_nonneg hα.le hτ) n) (Nat.cast_nonneg _))
      (mul_nonneg (ssrwProb_nonneg n x) (Real.exp_pos _).le)
  have hrow (n : ℕ) : Summable (G n) :=
    ((summable_of_ssrwProb_left n (fun x ↦ Real.exp (σ * (x : ℝ)))).mul_left
      ((α * τ) ^ n / (n.factorial : ℝ))).mul_left (Real.exp (-α * τ))
  have hrow_tsum (n : ℕ) : (∑' x : ℤ, G n x) =
      Real.exp (-α * τ) * (((α * τ * Real.cosh σ) ^ n) / (n.factorial : ℝ)) := by
    dsimp only [G]; rw [tsum_mul_left, tsum_mul_left, tsum_ssrwProb_mul_exp, mul_pow]; ring
  have hrow_sum : Summable fun n : ℕ ↦ ∑' x : ℤ, G n x := by
    simp_rw [hrow_tsum]
    exact (Real.summable_pow_div_factorial (α * τ * Real.cosh σ)).mul_left _
  have hG_uncurry : Summable (Function.uncurry G) :=
    (summable_prod_of_nonneg hG_nn).mpr ⟨hrow, hrow_sum⟩
  have hcol_eq (x : ℤ) : discreteHeatKernel α τ x * Real.exp (σ * (x : ℝ)) = ∑' n : ℕ, G n x := by
    dsimp only [G]
    rw [tsum_mul_left, discreteHeatKernel_eq_poisson_tsum hα hτ x, mul_assoc, ← tsum_mul_right]
    exact congrArg (Real.exp (-α * τ) * ·) (tsum_congr fun n ↦ by ring)
  refine ⟨(((Equiv.prodComm ℤ ℕ).summable_iff.mpr hG_uncurry).prod).congr fun x ↦ (hcol_eq x).symm,
    ?_⟩
  simp_rw [hcol_eq]; rw [hG_uncurry.tsum_comm]; simp_rw [hrow_tsum]
  rw [tsum_mul_left, tsum_pow_div_factorial_eq_exp, ← Real.exp_add]; congr 1; ring

/-- Summability of $x \mapsto \mathrm{discreteHeatKernel}\,\alpha\,\tau\,x\,e^{\sigma x}$ on
$\mathbb{Z}$. -/
theorem summable_discreteHeatKernel_mul_exp (α τ σ : ℝ) :
    Summable fun x : ℤ ↦ discreteHeatKernel α τ x * Real.exp (σ * (x : ℝ)) := by
  by_cases h : 0 < α ∧ 0 ≤ τ
  · exact (hasSum_discreteHeatKernel_mul_exp_aux h.1 h.2 σ).1
  · exact summable_zero.congr fun x ↦ by simp [discreteHeatKernel_def, h]

/-- Exact exponential moment-generating function $\sum_{x \in \mathbb{Z}} p_\tau(x)\,e^{\sigma x} =
\exp\bigl(\alpha (\cosh\sigma - 1)\tau\bigr)$ ($\alpha > 0, \tau \ge 0$). -/
theorem tsum_discreteHeatKernel_mul_exp {α τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) (σ : ℝ) :
    (∑' x : ℤ, discreteHeatKernel α τ x * Real.exp (σ * (x : ℝ))) =
      Real.exp (α * (Real.cosh σ - 1) * τ) :=
  (hasSum_discreteHeatKernel_mul_exp_aux hα hτ σ).2

/-- Spatial summability of `discreteHeatKernel α τ` on $\mathbb{Z}$. -/
theorem summable_discreteHeatKernel (α τ : ℝ) : Summable (discreteHeatKernel α τ) := by
  simpa using summable_discreteHeatKernel_mul_exp α τ 0

/-- Spatial mass conservation $\sum_{x \in \mathbb{Z}} p_\tau(x) = 1$ ($\alpha > 0, \tau \ge 0$). -/
@[simp] theorem tsum_discreteHeatKernel {α τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) :
    (∑' x : ℤ, discreteHeatKernel α τ x) = 1 := by
  simpa using tsum_discreteHeatKernel_mul_exp hα hτ 0

/-- Uniform upper bound $p_\tau(x) \le 1$ on $\mathbb{Z}$. -/
theorem discreteHeatKernel_le_one (α τ : ℝ) (x : ℤ) : discreteHeatKernel α τ x ≤ 1 := by
  by_cases h : 0 < α ∧ 0 ≤ τ
  · rw [← tsum_discreteHeatKernel h.1 h.2]
    exact (summable_discreteHeatKernel α τ).le_tsum x fun y _ ↦ discreteHeatKernel_nonneg α τ y
  · simp [discreteHeatKernel_def, h]

/-- Summability of $y \mapsto p_{\tau_1}(x - y)\,p_{\tau_2}(y)$ on $\mathbb{Z}$. -/
theorem summable_discreteHeatKernel_mul (α τ₁ τ₂ : ℝ) (x : ℤ) :
    Summable fun y : ℤ ↦ discreteHeatKernel α τ₁ (x - y) * discreteHeatKernel α τ₂ y :=
  Summable.of_nonneg_of_le
    (fun y ↦ mul_nonneg (discreteHeatKernel_nonneg α τ₁ (x - y))
      (discreteHeatKernel_nonneg α τ₂ y))
    (fun y ↦ mul_le_of_le_one_left (discreteHeatKernel_nonneg α τ₂ y)
      (discreteHeatKernel_le_one α τ₁ (x - y))) (summable_discreteHeatKernel α τ₂)

/-- Chapman–Kolmogorov semigroup identity $\sum_{y \in \mathbb{Z}} p_{\tau_1}(x - y)\,p_{\tau_2}(y)
= p_{\tau_1 + \tau_2}(x)$ ($\alpha > 0, \tau_1, \tau_2 \ge 0$). -/
theorem tsum_discreteHeatKernel_conv {α τ₁ τ₂ : ℝ} (hα : 0 < α) (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    (x : ℤ) :
    (∑' y : ℤ, discreteHeatKernel α τ₁ (x - y) * discreteHeatKernel α τ₂ y) =
      discreteHeatKernel α (τ₁ + τ₂) x := by
  let a : ℕ → ℝ := fun m ↦ (α * τ₁) ^ m / (m.factorial : ℝ)
  let b : ℕ → ℝ := fun n ↦ (α * τ₂) ^ n / (n.factorial : ℝ)
  have ha_nn (m : ℕ) : 0 ≤ a m :=
    div_nonneg (pow_nonneg (mul_nonneg hα.le hτ₁) m) (Nat.cast_nonneg _)
  have hb_nn (n : ℕ) : 0 ≤ b n :=
    div_nonneg (pow_nonneg (mul_nonneg hα.le hτ₂) n) (Nat.cast_nonneg _)
  let H : (ℕ × ℕ) → ℤ → ℝ := fun mn y ↦
    (a mn.1 * b mn.2) * (ssrwProb mn.1 (x - y) * ssrwProb mn.2 y)
  have hH_nn : ∀ p : (ℕ × ℕ) × ℤ, 0 ≤ Function.uncurry H p := fun ⟨⟨m, n⟩, y⟩ ↦
    mul_nonneg (mul_nonneg (ha_nn m) (hb_nn n))
      (mul_nonneg (ssrwProb_nonneg m (x - y)) (ssrwProb_nonneg n y))
  have hH_row : ∀ mn : ℕ × ℕ, Summable (H mn) := fun ⟨m, n⟩ ↦
    (Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (ssrwProb_nonneg m (x - y)) (ssrwProb_nonneg n y))
      (fun y ↦ mul_le_of_le_one_left (ssrwProb_nonneg n y) (ssrwProb_le_one m (x - y)))
      (summable_ssrwProb n)).mul_left (a m * b n)
  have hH_row_tsum : ∀ mn : ℕ × ℕ, (∑' y : ℤ, H mn y) =
      (a mn.1 * b mn.2) * ssrwProb (mn.1 + mn.2) x := fun ⟨m, n⟩ ↦ by
    dsimp only [H]; rw [tsum_mul_left, tsum_ssrwProb_conv]
  let fpair : ℕ × ℕ → ℝ := fun mn ↦ (a mn.1 * b mn.2) * ssrwProb (mn.1 + mn.2) x
  have hfpair_sum : Summable fpair := Summable.of_nonneg_of_le
    (fun mn ↦ mul_nonneg (mul_nonneg (ha_nn mn.1) (hb_nn mn.2)) (ssrwProb_nonneg _ _))
    (fun mn ↦ mul_le_of_le_one_right (mul_nonneg (ha_nn mn.1) (hb_nn mn.2)) (ssrwProb_le_one _ _))
    (summable_mul_of_summable_norm (Real.summable_pow_div_factorial (α * τ₁)).norm
      (Real.summable_pow_div_factorial (α * τ₂)).norm)
  have hH_row_sum : Summable fun mn : ℕ × ℕ ↦ ∑' y : ℤ, H mn y := by
    simp_rw [hH_row_tsum]; exact hfpair_sum
  have hH_uncurry : Summable (Function.uncurry H) :=
    (summable_prod_of_nonneg hH_nn).mpr ⟨hH_row, hH_row_sum⟩
  have hpointwise_y (y : ℤ) :
      discreteHeatKernel α τ₁ (x - y) * discreteHeatKernel α τ₂ y =
        Real.exp (-α * (τ₁ + τ₂)) * ∑' mn : ℕ × ℕ, H mn y := by
    rw [discreteHeatKernel_eq_poisson_tsum hα hτ₁ (x - y),
      discreteHeatKernel_eq_poisson_tsum hα hτ₂ y]
    have hmul_eq : (Real.exp (-α * τ₁) * ∑' m : ℕ, a m * ssrwProb m (x - y)) *
        (Real.exp (-α * τ₂) * ∑' n : ℕ, b n * ssrwProb n y) =
        Real.exp (-α * (τ₁ + τ₂)) *
          ((∑' m : ℕ, a m * ssrwProb m (x - y)) * ∑' n : ℕ, b n * ssrwProb n y) := by
      rw [show -α * (τ₁ + τ₂) = -α * τ₁ + -α * τ₂ by ring, Real.exp_add]; ring
    rw [hmul_eq]; congr 1
    rw [tsum_mul_tsum_of_summable_norm (summable_poisson_ssrwProb (α * τ₁) (x - y)).norm
      (summable_poisson_ssrwProb (α * τ₂) y).norm]
    exact tsum_congr fun ⟨m, n⟩ ↦ by dsimp only [H]; ring
  simp_rw [hpointwise_y]; rw [tsum_mul_left, hH_uncurry.tsum_comm]; simp_rw [hH_row_tsum]
  rw [discreteHeatKernel_eq_poisson_tsum hα (add_nonneg hτ₁ hτ₂) x]; congr 1
  let hanti_equiv := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have hsum_anti : Summable fun c : (k : ℕ) × Finset.antidiagonal k ↦ fpair (hanti_equiv c) :=
    hanti_equiv.summable_iff.mpr hfpair_sum
  change (∑' mn : ℕ × ℕ, fpair mn) = _
  rw [← hanti_equiv.tsum_eq fpair, hsum_anti.tsum_sigma]
  refine tsum_congr fun k ↦ ?_
  rw [tsum_fintype]
  have hsum_sub : (∑ ij : Finset.HasAntidiagonal.antidiagonal k, fpair (hanti_equiv ⟨k, ij⟩)) =
      (∑ ij ∈ Finset.antidiagonal k, a ij.1 * b ij.2) * ssrwProb k x := by
    change (∑ ij : Finset.antidiagonal k, fpair ij.val) = _
    rw [← Finset.sum_coe_sort (Finset.antidiagonal k) (fun ij ↦ a ij.1 * b ij.2), Finset.sum_mul]
    refine Finset.sum_congr rfl fun ⟨⟨m, n⟩, hmn⟩ _ ↦ ?_
    change (a m * b n) * ssrwProb (m + n) x = (a m * b n) * ssrwProb k x
    rw [Finset.mem_antidiagonal.mp hmn]
  rw [hsum_sub]; congr 1
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun m n ↦ a m * b n) k]
  have hbinom := add_pow (α * τ₁) (α * τ₂) k
  rw [show α * τ₁ + α * τ₂ = α * (τ₁ + τ₂) by ring] at hbinom
  rw [hbinom, Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_range_succ_iff] at hm; dsimp only [a, b]
  have hch : (k.choose m : ℝ) * (m.factorial : ℝ) * ((k - m).factorial : ℝ) =
      (k.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hkm_ne : ((k - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hm_ne, hkm_ne, hk_ne]; rw [← hch]; ring

private lemma mul_exp_abs_le_add_exp (c β : ℝ) (hc : 0 ≤ c) (x : ℤ) :
    c * Real.exp (β * |(x : ℝ)|) ≤
      c * Real.exp (β * (x : ℝ)) + c * Real.exp ((-β) * (x : ℝ)) := by
  rcases le_or_gt 0 (x : ℝ) with hx | hx
  · rw [abs_of_nonneg hx]; linarith [mul_nonneg hc (Real.exp_pos ((-β) * (x : ℝ))).le]
  · rw [abs_of_neg hx, show β * -(x : ℝ) = (-β) * (x : ℝ) by ring]
    linarith [mul_nonneg hc (Real.exp_pos (β * (x : ℝ))).le]

/-- Summability of $x \mapsto \mathrm{discreteHeatKernel}\,\alpha\,\tau\,x\,e^{\beta |x|}$ on
$\mathbb{Z}$. -/
theorem summable_discreteHeatKernel_mul_exp_abs (α τ β : ℝ) :
    Summable fun x : ℤ ↦ discreteHeatKernel α τ x * Real.exp (β * |(x : ℝ)|) :=
  Summable.of_nonneg_of_le
    (fun x ↦ mul_nonneg (discreteHeatKernel_nonneg α τ x) (Real.exp_pos _).le)
    (fun x ↦ mul_exp_abs_le_add_exp _ β (discreteHeatKernel_nonneg α τ x) x)
    ((summable_discreteHeatKernel_mul_exp α τ β).add
      (summable_discreteHeatKernel_mul_exp α τ (-β)))

/-- Exponential spatial tail moment bound $\sum_{x \in \mathbb{Z}} p_\tau(x)\,e^{\beta |x|} \le
2 \exp\bigl(\alpha (\cosh\beta - 1)\tau\bigr)$ ($\alpha > 0, \tau \ge 0, \beta \in \mathbb{R}$). -/
theorem tsum_discreteHeatKernel_mul_exp_abs_le {α τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) (β : ℝ) :
    (∑' x : ℤ, discreteHeatKernel α τ x * Real.exp (β * |(x : ℝ)|)) ≤
      2 * Real.exp (α * (Real.cosh β - 1) * τ) := by
  have h1 := summable_discreteHeatKernel_mul_exp α τ β
  have h2 := summable_discreteHeatKernel_mul_exp α τ (-β)
  have hle (x : ℤ) : discreteHeatKernel α τ x * Real.exp (β * |(x : ℝ)|) ≤
      discreteHeatKernel α τ x * Real.exp (β * (x : ℝ)) +
        discreteHeatKernel α τ x * Real.exp ((-β) * (x : ℝ)) :=
    mul_exp_abs_le_add_exp _ β (discreteHeatKernel_nonneg α τ x) x
  calc (∑' x : ℤ, discreteHeatKernel α τ x * Real.exp (β * |(x : ℝ)|))
    _ ≤ ∑' x : ℤ, (discreteHeatKernel α τ x * Real.exp (β * (x : ℝ)) +
          discreteHeatKernel α τ x * Real.exp ((-β) * (x : ℝ))) :=
      (summable_discreteHeatKernel_mul_exp_abs α τ β).tsum_le_tsum hle (h1.add h2)
    _ = (∑' x : ℤ, discreteHeatKernel α τ x * Real.exp (β * (x : ℝ))) +
          ∑' x : ℤ, discreteHeatKernel α τ x * Real.exp ((-β) * (x : ℝ)) := h1.tsum_add h2
    _ = 2 * Real.exp (α * (Real.cosh β - 1) * τ) := by
      rw [tsum_discreteHeatKernel_mul_exp hα hτ β, tsum_discreteHeatKernel_mul_exp hα hτ (-β),
        Real.cosh_neg]; ring

/-- Unrestricted-diffusivity exponential spatial moment bound ($\alpha, \beta \in \mathbb{R},
\tau \ge 0$). -/
theorem tsum_discreteHeatKernel_mul_exp_abs_le' (α β : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    (∑' x : ℤ, discreteHeatKernel α τ x * Real.exp (β * |(x : ℝ)|)) ≤
      2 * Real.exp (max α 0 * (Real.cosh β - 1) * τ) := by
  by_cases hα : 0 < α
  · rw [max_eq_left hα.le]; exact tsum_discreteHeatKernel_mul_exp_abs_le hα hτ β
  · simp only [discreteHeatKernel_of_nonpos_left (not_lt.mp hα), zero_mul, tsum_zero]; positivity

private lemma summable_shifted_discreteHeatKernel_mul_exp_abs (α τ β : ℝ) (k : ℤ) :
    Summable fun x : ℤ ↦ discreteHeatKernel α τ (x + k) * Real.exp (β * |(x : ℝ)|) := by
  have hshift := (Equiv.addRight k).summable_iff.mpr <|
    (summable_discreteHeatKernel_mul_exp_abs α τ β).mul_left (Real.exp (|β| * |(k : ℝ)|))
  refine Summable.of_nonneg_of_le
    (fun x ↦ mul_nonneg (discreteHeatKernel_nonneg α τ (x + k)) (Real.exp_pos _).le)
    (fun x ↦ ?_) hshift
  change discreteHeatKernel α τ (x + k) * Real.exp (β * |(x : ℝ)|) ≤ Real.exp (|β| * |(k : ℝ)|) *
    (discreteHeatKernel α τ (x + k) * Real.exp (β * |((x + k : ℤ) : ℝ)|))
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (discreteHeatKernel_nonneg α τ (x + k))
  let diff : ℝ := |(x : ℝ)| - |((x + k : ℤ) : ℝ)|
  have hdiff_abs : |diff| ≤ |(k : ℝ)| := abs_le.mpr
    ⟨by dsimp only [diff]; rw [Int.cast_add]; linarith [abs_add_le (x : ℝ) (k : ℝ)],
     by dsimp only [diff]; rw [show (x : ℝ) = ((x + k : ℤ) : ℝ) - (k : ℝ) by push_cast; ring]
        linarith [abs_sub ((x + k : ℤ) : ℝ) (k : ℝ)]⟩
  have hmul : β * diff ≤ |β| * |(k : ℝ)| := (le_abs_self (β * diff)).trans <| by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdiff_abs (abs_nonneg β)
  dsimp only [diff] at hmul; linarith

private lemma tsum_shifted_discreteHeatKernel_mul_exp_abs_le (α τ : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (k : ℤ) (hk : |(k : ℝ)| ≤ 1) :
    (∑' x : ℤ, discreteHeatKernel α τ (x + k) * Real.exp (β * |(x : ℝ)|)) ≤
      Real.exp β * ∑' z : ℤ, discreteHeatKernel α τ z * Real.exp (β * |(z : ℝ)|) := by
  have hk_sum := summable_shifted_discreteHeatKernel_mul_exp_abs α τ β k
  have h0 := summable_discreteHeatKernel_mul_exp_abs α τ β
  rw [← (Equiv.subRight k).tsum_eq
    (fun x : ℤ ↦ discreteHeatKernel α τ (x + k) * Real.exp (β * |(x : ℝ)|)), ← tsum_mul_left]
  refine ((Equiv.subRight k).summable_iff.mpr hk_sum).tsum_le_tsum (fun z ↦ ?_)
    (h0.mul_left (Real.exp β))
  change discreteHeatKernel α τ ((z - k) + k) * Real.exp (β * |((z - k : ℤ) : ℝ)|) ≤
    Real.exp β * (discreteHeatKernel α τ z * Real.exp (β * |(z : ℝ)|))
  rw [sub_add_cancel, mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (discreteHeatKernel_nonneg α τ z)
  have htri : |((z - k : ℤ) : ℝ)| ≤ |(z : ℝ)| + 1 := by
    rw [Int.cast_sub]; linarith [abs_sub (z : ℝ) (k : ℝ)]
  nlinarith

private lemma abs_discreteLaplacian_discreteHeatKernel_mul_exp_le (α τ β : ℝ) (x : ℤ) :
    |discreteLaplacian (discreteHeatKernel α τ) x| * Real.exp (β * |(x : ℝ)|) ≤
      discreteHeatKernel α τ (x + 1) * Real.exp (β * |(x : ℝ)|) +
        discreteHeatKernel α τ (x - 1) * Real.exp (β * |(x : ℝ)|) +
        2 * (discreteHeatKernel α τ x * Real.exp (β * |(x : ℝ)|)) := by
  have hlap := abs_discreteLaplacian_le (discreteHeatKernel α τ) x
  rw [abs_of_nonneg (discreteHeatKernel_nonneg α τ (x + 1)),
    abs_of_nonneg (discreteHeatKernel_nonneg α τ (x - 1)),
    abs_of_nonneg (discreteHeatKernel_nonneg α τ x)] at hlap
  linarith [mul_le_mul_of_nonneg_right hlap (Real.exp_pos (β * |(x : ℝ)|)).le]

/-- Spatial summability of $x \mapsto |\Delta_{\mathrm{disc}} p_\tau(x)|\,e^{\beta |x|}$ on
$\mathbb{Z}$. -/
theorem summable_abs_discreteLaplacian_discreteHeatKernel_mul_exp_abs (α τ β : ℝ) :
    Summable fun x : ℤ ↦
      |discreteLaplacian (discreteHeatKernel α τ) x| * Real.exp (β * |(x : ℝ)|) := by
  have hp1 := summable_shifted_discreteHeatKernel_mul_exp_abs α τ β 1
  have hm1 : Summable fun x : ℤ ↦ discreteHeatKernel α τ (x - 1) * Real.exp (β * |(x : ℝ)|) := by
    simpa [sub_eq_add_neg] using summable_shifted_discreteHeatKernel_mul_exp_abs α τ β (-1)
  exact Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    (abs_discreteLaplacian_discreteHeatKernel_mul_exp_le α τ β)
    ((hp1.add hm1).add ((summable_discreteHeatKernel_mul_exp_abs α τ β).mul_left 2))

/-- Exponential spatial tail bound $\sum_{x \in \mathbb{Z}} |(\Delta_{\mathrm{disc}} p_\tau)(x)|\,
e^{\beta |x|} \le 4 (e^\beta + 1) \exp\bigl(\alpha (\cosh\beta - 1)\tau\bigr)$ ($\alpha > 0,
\beta \ge 0, \tau \ge 0$). -/
theorem tsum_abs_discreteLaplacian_discreteHeatKernel_mul_exp_abs_le {α β τ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hτ : 0 ≤ τ) :
    (∑' x : ℤ, |discreteLaplacian (discreteHeatKernel α τ) x| * Real.exp (β * |(x : ℝ)|)) ≤
      4 * (Real.exp β + 1) * Real.exp (α * (Real.cosh β - 1) * τ) := by
  have hp1 := summable_shifted_discreteHeatKernel_mul_exp_abs α τ β 1
  have hm1 : Summable fun x : ℤ ↦ discreteHeatKernel α τ (x - 1) * Real.exp (β * |(x : ℝ)|) := by
    simpa [sub_eq_add_neg] using summable_shifted_discreteHeatKernel_mul_exp_abs α τ β (-1)
  have h0 := summable_discreteHeatKernel_mul_exp_abs α τ β
  have hshift_p1 := tsum_shifted_discreteHeatKernel_mul_exp_abs_le α τ hβ 1 (by norm_num)
  have hshift_m1 : (∑' x : ℤ, discreteHeatKernel α τ (x - 1) * Real.exp (β * |(x : ℝ)|)) ≤
      Real.exp β * ∑' z : ℤ, discreteHeatKernel α τ z * Real.exp (β * |(z : ℝ)|) := by
    simpa [sub_eq_add_neg] using
      tsum_shifted_discreteHeatKernel_mul_exp_abs_le α τ hβ (-1) (by norm_num)
  calc (∑' x : ℤ, |discreteLaplacian (discreteHeatKernel α τ) x| * Real.exp (β * |(x : ℝ)|))
    _ ≤ ∑' x : ℤ, (discreteHeatKernel α τ (x + 1) * Real.exp (β * |(x : ℝ)|) +
          discreteHeatKernel α τ (x - 1) * Real.exp (β * |(x : ℝ)|) +
          2 * (discreteHeatKernel α τ x * Real.exp (β * |(x : ℝ)|))) :=
      (summable_abs_discreteLaplacian_discreteHeatKernel_mul_exp_abs α τ β).tsum_le_tsum
        (abs_discreteLaplacian_discreteHeatKernel_mul_exp_le α τ β)
        ((hp1.add hm1).add (h0.mul_left 2))
    _ = (∑' x : ℤ, discreteHeatKernel α τ (x + 1) * Real.exp (β * |(x : ℝ)|)) +
          (∑' x : ℤ, discreteHeatKernel α τ (x - 1) * Real.exp (β * |(x : ℝ)|)) +
          2 * ∑' x : ℤ, discreteHeatKernel α τ x * Real.exp (β * |(x : ℝ)|) := by
      rw [(hp1.add hm1).tsum_add (h0.mul_left 2), hp1.tsum_add hm1, tsum_mul_left]
    _ ≤ (2 * Real.exp β + 2) * ∑' z : ℤ, discreteHeatKernel α τ z * Real.exp (β * |(z : ℝ)|) := by
      linarith
    _ ≤ (2 * Real.exp β + 2) * (2 * Real.exp (α * (Real.cosh β - 1) * τ)) :=
      mul_le_mul_of_nonneg_left (tsum_discreteHeatKernel_mul_exp_abs_le hα hτ β) (by positivity)
    _ = 4 * (Real.exp β + 1) * Real.exp (α * (Real.cosh β - 1) * τ) := by ring

/-- Concrete non-vacuity witness on $\mathbb{Z}$ at $\alpha = 1, \tau = 1, \beta = 1$: strict
positivity on $\mathbb{Z}$, unit total mass, two-step semigroup convolution, and exponential tail
bound. -/
theorem discreteHeatKernel_unit_witness :
    (∀ x : ℤ, 0 < discreteHeatKernel 1 1 x) ∧
      (∑' x : ℤ, discreteHeatKernel 1 1 x) = 1 ∧
      (∑' y : ℤ, discreteHeatKernel 1 1 (1 - y) * discreteHeatKernel 1 1 y) =
        discreteHeatKernel 1 2 1 ∧
      (∑' x : ℤ, discreteHeatKernel 1 1 x * Real.exp |(x : ℝ)|) ≤
        2 * Real.exp (Real.cosh 1 - 1) :=
  ⟨discreteHeatKernel_pos zero_lt_one zero_lt_one, tsum_discreteHeatKernel zero_lt_one zero_le_one,
   by simpa [(by norm_num : (1 : ℝ) + 1 = 2)] using tsum_discreteHeatKernel_conv (α := 1)
        (τ₁ := 1) (τ₂ := 1) zero_lt_one zero_le_one zero_le_one 1,
   by simpa using tsum_discreteHeatKernel_mul_exp_abs_le (α := 1) (τ := 1)
        zero_lt_one zero_le_one 1⟩

end ProbabilityTheory.DiscreteHeat
