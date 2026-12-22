module

public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Tactic.Module

/-!
# Explicit Fourth-Order Runge–Kutta Discretization

This module formalizes the classical explicit fourth-order Runge–Kutta (RK4) numerical integration
scheme for ordinary differential equations on real modules and seminormed spaces:
1. **Stage evaluations, increment, step operator, and trajectory rollout**: the four stage
   evaluations (`rk4Stage1`, `rk4Stage2`, `rk4Stage3`, `rk4Stage4`), weighted increment
   (`rk4Increment`), one-step transition map (`rk4Step`), and discrete trajectory rollout
   (`rk4Trajectory`) for a general vector field $f : \mathbb{R} \to E \to E$, with autonomous
   systems recovered via the time-independent specialization $(t, z) \mapsto F(z)$.
2. **Zero-step consistency, equilibrium preservation, constant-velocity exactness, and Simpson
   quadrature reduction**: zero-step identities (`rk4Stage2_zero`, `rk4Stage3_zero`,
   `rk4Stage4_zero`, `rk4Increment_zero`, `rk4Step_zero`), autonomous time-invariance
   (`rk4Increment_autonomous_eq`, `rk4Step_autonomous_eq`), equilibrium stationarity
   (`rk4Increment_eq_zero_of_equilibrium`, `rk4Step_eq_self_of_equilibrium`,
   `rk4Trajectory_eq_self_of_equilibrium`), constant-velocity exactness (`rk4Increment_const`,
   `rk4Step_const`, `rk4Trajectory_const`), reduction to Simpson's $1/3$ quadrature rule for
   state-independent vector fields (`rk4Step_stateIndependent`), and exact integration of cubic
   polynomials (`rk4Step_cubic_eq_antideriv_sub`, `rk4Step_cubic_smul_eq`).
3. **Stability polynomial, affine operator Taylor expansion, and Lipschitz stability**: the
   fourth-order Runge–Kutta stability polynomial $R_4(z) = 1 + z + z^2/2 + z^3/6 + z^4/24$
   (`rk4StabilityPoly`), exact fourth-order operator Taylor expansions on affine-linear vector
   fields (`rk4Increment_of_affine`, `rk4Step_of_affine`, `rk4Step_of_linear`,
   `rk4Step_linearMap_autonomous`), Dahlquist linear test identities (`rk4Step_smul_autonomous`,
   `rk4Step_mul_autonomous`, `rk4Trajectory_smul_autonomous`), and sharp one-step and multi-step
   Lipschitz stability bounds on seminormed spaces (`norm_rk4Stage1_sub_le`,
   `norm_rk4Stage2_sub_le`, `norm_rk4Stage3_sub_le`, `norm_rk4Stage4_sub_le`,
   `norm_rk4Increment_sub_le`, `norm_rk4Step_sub_le`, `norm_rk4Trajectory_sub_le`).

## Main declarations

- `rk4Stage1`, `rk4Stage2`, `rk4Stage3`, `rk4Stage4`, `rk4Increment`, `rk4Step`, `rk4Trajectory`:
  explicit fourth-order Runge–Kutta stages, increment, one-step transition operator, and trajectory
  rollout.
- `rk4Increment_zero`, `rk4Step_zero`, `rk4Step_autonomous_eq`, `rk4Step_eq_self_of_equilibrium`,
  `rk4Trajectory_const`, `rk4Step_stateIndependent`, `rk4Step_cubic_eq_antideriv_sub`,
  `rk4Step_cubic_smul_eq`: consistency, equilibrium preservation, Simpson quadrature reduction, and
  cubic exactness.
- `rk4StabilityPoly`, `rk4Increment_of_affine`, `rk4Step_of_affine`, `rk4Step_of_linear`,
  `rk4Step_smul_autonomous`, `rk4Trajectory_smul_autonomous`, `rk4Step_linearMap_autonomous`:
  fourth-order stability polynomial, affine-linear operator Taylor expansion, and Dahlquist test
  identities.
- `norm_rk4Increment_sub_le`, `norm_rk4Step_sub_le`, `norm_rk4Trajectory_sub_le`: sharp one-step
  and multi-step Lipschitz stability bounds on real seminormed spaces.

## References

* Beatrice Ghitti, Eleuterio F. Toro, Lucas O. Müller, *Nonlinear lumped-parameter models for
  blood flow simulations in networks of vessels*, arXiv:2201.01617 (2022) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

section RungeKuttaFourAlgebraic

variable {E : Type*}

/-- First stage derivative $k_1 = f(x, y)$ of the explicit fourth-order Runge–Kutta method. -/
def rk4Stage1 (f : ℝ → E → E) (x : ℝ) (y : E) : E :=
  f x y

/-- Function-level unfolding of `rk4Stage1`. -/
lemma rk4Stage1_def (f : ℝ → E → E) :
    rk4Stage1 f = fun x y ↦ f x y := rfl

/-- Pointwise unfolding of `rk4Stage1`. -/
@[simp, grind =]
lemma rk4Stage1_apply (f : ℝ → E → E) (x : ℝ) (y : E) :
    rk4Stage1 f x y = f x y := rfl

variable [AddCommGroup E] [Module ℝ E]

/-- Second stage derivative $k_2 = f(x + \frac{h}{2}, y + \frac{h}{2} k_1)$ of the explicit
fourth-order Runge–Kutta method. -/
noncomputable def rk4Stage2 (f : ℝ → E → E) (h x : ℝ) (y : E) : E :=
  f (x + h / 2) (y + (h / 2) • rk4Stage1 f x y)

/-- Function-level unfolding of `rk4Stage2`. -/
lemma rk4Stage2_def (f : ℝ → E → E) (h : ℝ) :
    rk4Stage2 f h = fun x y ↦ f (x + h / 2) (y + (h / 2) • rk4Stage1 f x y) := rfl

/-- Pointwise unfolding of `rk4Stage2`. -/
@[simp, grind =]
lemma rk4Stage2_apply (f : ℝ → E → E) (h x : ℝ) (y : E) :
    rk4Stage2 f h x y = f (x + h / 2) (y + (h / 2) • rk4Stage1 f x y) := rfl

/-- Third stage derivative $k_3 = f(x + \frac{h}{2}, y + \frac{h}{2} k_2)$ of the explicit
fourth-order Runge–Kutta method. -/
noncomputable def rk4Stage3 (f : ℝ → E → E) (h x : ℝ) (y : E) : E :=
  f (x + h / 2) (y + (h / 2) • rk4Stage2 f h x y)

/-- Function-level unfolding of `rk4Stage3`. -/
lemma rk4Stage3_def (f : ℝ → E → E) (h : ℝ) :
    rk4Stage3 f h = fun x y ↦ f (x + h / 2) (y + (h / 2) • rk4Stage2 f h x y) := rfl

/-- Pointwise unfolding of `rk4Stage3`. -/
@[simp, grind =]
lemma rk4Stage3_apply (f : ℝ → E → E) (h x : ℝ) (y : E) :
    rk4Stage3 f h x y = f (x + h / 2) (y + (h / 2) • rk4Stage2 f h x y) := rfl

/-- Fourth stage derivative $k_4 = f(x + h, y + h k_3)$ of the explicit fourth-order
Runge–Kutta method. -/
noncomputable def rk4Stage4 (f : ℝ → E → E) (h x : ℝ) (y : E) : E :=
  f (x + h) (y + h • rk4Stage3 f h x y)

/-- Function-level unfolding of `rk4Stage4`. -/
lemma rk4Stage4_def (f : ℝ → E → E) (h : ℝ) :
    rk4Stage4 f h = fun x y ↦ f (x + h) (y + h • rk4Stage3 f h x y) := rfl

/-- Pointwise unfolding of `rk4Stage4`. -/
@[simp, grind =]
lemma rk4Stage4_apply (f : ℝ → E → E) (h x : ℝ) (y : E) :
    rk4Stage4 f h x y = f (x + h) (y + h • rk4Stage3 f h x y) := rfl

/-- The weighted Runge–Kutta increment $\frac{1}{6}(k_1 + 2 k_2 + 2 k_3 + k_4)$ for step size
$h$. -/
noncomputable def rk4Increment (f : ℝ → E → E) (h x : ℝ) (y : E) : E :=
  (1 / 6 : ℝ) •
    (rk4Stage1 f x y + (2 : ℝ) • rk4Stage2 f h x y +
      (2 : ℝ) • rk4Stage3 f h x y + rk4Stage4 f h x y)

/-- Function-level unfolding of `rk4Increment`. -/
lemma rk4Increment_def (f : ℝ → E → E) (h : ℝ) :
    rk4Increment f h = fun x y ↦
      (1 / 6 : ℝ) •
        (rk4Stage1 f x y + (2 : ℝ) • rk4Stage2 f h x y +
          (2 : ℝ) • rk4Stage3 f h x y + rk4Stage4 f h x y) := rfl

/-- Pointwise unfolding of `rk4Increment`. -/
@[simp, grind =]
lemma rk4Increment_apply (f : ℝ → E → E) (h x : ℝ) (y : E) :
    rk4Increment f h x y =
      (1 / 6 : ℝ) •
        (rk4Stage1 f x y + (2 : ℝ) • rk4Stage2 f h x y +
          (2 : ℝ) • rk4Stage3 f h x y + rk4Stage4 f h x y) := rfl

/-- One step of the explicit fourth-order Runge–Kutta (RK4) method with step size $h$:
$y_{k+1} = y_k + \frac{h}{6}(k_1 + 2 k_2 + 2 k_3 + k_4)$. -/
noncomputable def rk4Step (f : ℝ → E → E) (h x : ℝ) (y : E) : E :=
  y + h • rk4Increment f h x y

/-- Function-level unfolding of `rk4Step`. -/
lemma rk4Step_def (f : ℝ → E → E) (h : ℝ) :
    rk4Step f h = fun x y ↦ y + h • rk4Increment f h x y := rfl

/-- Pointwise unfolding of `rk4Step`. -/
@[simp, grind =]
lemma rk4Step_apply (f : ℝ → E → E) (h x : ℝ) (y : E) :
    rk4Step f h x y = y + h • rk4Increment f h x y := rfl

/-- Explicit expansion of `rk4Step` in terms of the four stage derivatives with weight $h / 6$. -/
@[grind =]
lemma rk4Step_eq_add_div_six_smul (f : ℝ → E → E) (h x : ℝ) (y : E) :
    rk4Step f h x y =
      y + (h / 6 : ℝ) •
        (rk4Stage1 f x y + (2 : ℝ) • rk4Stage2 f h x y +
          (2 : ℝ) • rk4Stage3 f h x y + rk4Stage4 f h x y) := by
  rw [rk4Step_apply, rk4Increment_apply]
  module

/-- Discrete trajectory generated recursively by `rk4Step` from initial data $(x_0, y_0)$ with step
size $h$. -/
noncomputable def rk4Trajectory (f : ℝ → E → E) (h x0 : ℝ) (y0 : E) : ℕ → E
  | 0 => y0
  | k + 1 => rk4Step f h (x0 + (k : ℝ) * h) (rk4Trajectory f h x0 y0 k)

/-- At step index $0$, `rk4Trajectory` evaluates to the initial state $y_0$. -/
@[simp, grind =]
lemma rk4Trajectory_zero (f : ℝ → E → E) (h x0 : ℝ) (y0 : E) :
    rk4Trajectory f h x0 y0 0 = y0 :=
  rfl

/-- Recursive step equation for `rk4Trajectory` at step index $k + 1$. -/
@[simp, grind =]
lemma rk4Trajectory_succ (f : ℝ → E → E) (h x0 : ℝ) (y0 : E) (k : ℕ) :
    rk4Trajectory f h x0 y0 (k + 1) =
      rk4Step f h (x0 + (k : ℝ) * h) (rk4Trajectory f h x0 y0 k) :=
  rfl

/-- At step size $h = 0$, the second RK4 stage equals $f(x, y)$. -/
@[grind =]
lemma rk4Stage2_zero (f : ℝ → E → E) (x : ℝ) (y : E) :
    rk4Stage2 f 0 x y = f x y := by
  simp [rk4Stage2_apply]

/-- At step size $h = 0$, the third RK4 stage equals $f(x, y)$. -/
@[grind =]
lemma rk4Stage3_zero (f : ℝ → E → E) (x : ℝ) (y : E) :
    rk4Stage3 f 0 x y = f x y := by
  simp [rk4Stage3_apply]

/-- At step size $h = 0$, the fourth RK4 stage equals $f(x, y)$. -/
@[grind =]
lemma rk4Stage4_zero (f : ℝ → E → E) (x : ℝ) (y : E) :
    rk4Stage4 f 0 x y = f x y := by
  simp [rk4Stage4_apply]

/-- At step size $h = 0$, the weighted RK4 increment equals $f(x, y)$. -/
@[grind =]
theorem rk4Increment_zero (f : ℝ → E → E) (x : ℝ) (y : E) :
    rk4Increment f 0 x y = f x y := by
  rw [rk4Increment_apply, rk4Stage1_apply, rk4Stage2_zero, rk4Stage3_zero, rk4Stage4_zero]
  module

/-- At step size $h = 0$, `rk4Step` leaves the state $y$ unchanged. -/
@[grind =]
theorem rk4Step_zero (f : ℝ → E → E) (x : ℝ) (y : E) :
    rk4Step f 0 x y = y := by
  simp [rk4Step_apply]

/-- For an autonomous vector field $(t, z) \mapsto F(z)$, `rk4Increment` is independent of the time
argument $x$. -/
theorem rk4Increment_autonomous_eq (F : E → E) (h x₁ x₂ : ℝ) (y : E) :
    rk4Increment (fun _ ↦ F) h x₁ y = rk4Increment (fun _ ↦ F) h x₂ y :=
  rfl

/-- For an autonomous vector field $(t, z) \mapsto F(z)$, `rk4Step` is independent of the time
argument $x$. -/
theorem rk4Step_autonomous_eq (F : E → E) (h x₁ x₂ : ℝ) (y : E) :
    rk4Step (fun _ ↦ F) h x₁ y = rk4Step (fun _ ↦ F) h x₂ y :=
  rfl

/-- If $y$ is an equilibrium of $f$ ($f(t, y) = 0$ for all $t \in \mathbb{R}$), then
`rk4Increment` at $y$ vanishes. -/
theorem rk4Increment_eq_zero_of_equilibrium {f : ℝ → E → E} {y : E}
    (hy : ∀ t, f t y = 0) (h x : ℝ) :
    rk4Increment f h x y = 0 := by
  simp [hy]

/-- If $y$ is an equilibrium of $f$ ($f(t, y) = 0$ for all $t \in \mathbb{R}$), then `rk4Step`
leaves $y$ fixed for any step size $h$. -/
theorem rk4Step_eq_self_of_equilibrium {f : ℝ → E → E} {y : E}
    (hy : ∀ t, f t y = 0) (h x : ℝ) :
    rk4Step f h x y = y := by
  rw [rk4Step_apply, rk4Increment_eq_zero_of_equilibrium hy, smul_zero, add_zero]

/-- If $y_0$ is an equilibrium of $f$ ($f(t, y_0) = 0$ for all $t \in \mathbb{R}$), then the
discrete trajectory `rk4Trajectory` remains identically equal to $y_0$. -/
theorem rk4Trajectory_eq_self_of_equilibrium {f : ℝ → E → E} {y0 : E}
    (hy0 : ∀ t, f t y0 = 0) (h x0 : ℝ) (k : ℕ) :
    rk4Trajectory f h x0 y0 k = y0 := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [rk4Trajectory_succ, ih, rk4Step_eq_self_of_equilibrium hy0]

/-- For a constant vector field $f(t, z) = v_0$, `rk4Increment` equals $v_0$. -/
theorem rk4Increment_const (v₀ : E) (h x : ℝ) (y : E) :
    rk4Increment (fun _ _ ↦ v₀) h x y = v₀ := by
  rw [rk4Increment_apply, rk4Stage4_apply, rk4Stage3_apply, rk4Stage2_apply, rk4Stage1_apply]
  module

/-- For a constant vector field $f(t, z) = v_0$, one step of `rk4Step` equals $y + h \cdot v_0$. -/
theorem rk4Step_const (v₀ : E) (h x : ℝ) (y : E) :
    rk4Step (fun _ _ ↦ v₀) h x y = y + h • v₀ := by
  rw [rk4Step_apply, rk4Increment_const]

/-- For a constant vector field $f(t, z) = v_0$, the discrete trajectory `rk4Trajectory` after $k$
steps equals $y_0 + (k h) \cdot v_0$. -/
theorem rk4Trajectory_const (v₀ : E) (h x0 : ℝ) (y0 : E) (k : ℕ) :
    rk4Trajectory (fun _ _ ↦ v₀) h x0 y0 k = y0 + ((k : ℝ) * h) • v₀ := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [rk4Trajectory_succ, ih, rk4Step_const]
    push_cast
    module

/-- When $f(s, z) = g(s)$ is state-independent, `rk4Step` reduces to Simpson's $1/3$ quadrature
rule $y + \frac{h}{6}(g(x) + 4 \cdot g(x + \frac{h}{2}) + g(x + h))$. -/
theorem rk4Step_stateIndependent (g : ℝ → E) (h x : ℝ) (y : E) :
    rk4Step (fun s _ ↦ g s) h x y =
      y + (h / 6 : ℝ) • (g x + (4 : ℝ) • g (x + h / 2) + g (x + h)) := by
  rw [rk4Step_apply, rk4Increment_apply, rk4Stage4_apply, rk4Stage3_apply, rk4Stage2_apply,
    rk4Stage1_apply]
  module

/-- Exactness of `rk4Step` on scalar cubic polynomials: for any cubic polynomial
$g(t) = a_0 + a_1 t + a_2 t^2 + a_3 t^3$, one step reproduces the exact antiderivative increment
$P(x + h) - P(x)$ where
$P(t) = a_0 t + \frac{1}{2} a_1 t^2 + \frac{1}{3} a_2 t^3 + \frac{1}{4} a_3 t^4$. -/
theorem rk4Step_cubic_eq_antideriv_sub (a₀ a₁ a₂ a₃ h x y : ℝ) :
    rk4Step (fun t _ ↦ a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3) h x y =
      y + ((a₀ * (x + h) + a₁ * (x + h) ^ 2 / 2 + a₂ * (x + h) ^ 3 / 3 + a₃ * (x + h) ^ 4 / 4) -
        (a₀ * x + a₁ * x ^ 2 / 2 + a₂ * x ^ 3 / 3 + a₃ * x ^ 4 / 4)) := by
  rw [rk4Step_stateIndependent]
  simp only [smul_eq_mul]
  ring

/-- Exactness of `rk4Step` on vector-valued cubic polynomials: for any vector-valued cubic
polynomial $g(t) = a_0 + t \cdot a_1 + t^2 \cdot a_2 + t^3 \cdot a_3$ in an $\mathbb{R}$-module $E$,
one step equals the exact integral increment. -/
theorem rk4Step_cubic_smul_eq (a₀ a₁ a₂ a₃ : E) (h x : ℝ) (y : E) :
    rk4Step (fun t _ ↦ a₀ + t • a₁ + (t ^ 2) • a₂ + (t ^ 3) • a₃) h x y =
      y + h • a₀ + (((x + h) ^ 2 - x ^ 2) / 2) • a₁ +
        (((x + h) ^ 3 - x ^ 3) / 3) • a₂ + (((x + h) ^ 4 - x ^ 4) / 4) • a₃ := by
  rw [rk4Step_stateIndependent]
  module

/-- The classical fourth-order Runge–Kutta stability polynomial
$R_4(z) = 1 + z + \frac{z^2}{2} + \frac{z^3}{6} + \frac{z^4}{24}$ for Dahlquist's linear test
equation $y' = \lambda y$. -/
noncomputable def rk4StabilityPoly (z : ℝ) : ℝ :=
  1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24

/-- Function-level unfolding of `rk4StabilityPoly`. -/
lemma rk4StabilityPoly_def :
    rk4StabilityPoly = fun z ↦ 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 := rfl

/-- Pointwise unfolding of `rk4StabilityPoly`. -/
@[simp, grind =]
lemma rk4StabilityPoly_apply (z : ℝ) :
    rk4StabilityPoly z = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 := rfl

/-- At $z = 0$, `rk4StabilityPoly` evaluates to $1$. -/
@[grind =]
lemma rk4StabilityPoly_zero : rk4StabilityPoly 0 = 1 := by
  norm_num [rk4StabilityPoly_apply]

/-- For $z \ge 0$, `rk4StabilityPoly` is non-negative. -/
lemma rk4StabilityPoly_nonneg_of_nonneg {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ rk4StabilityPoly z := by
  rw [rk4StabilityPoly_apply]
  positivity

/-- For $z \ge 0$, $1 \le R_4(z)$ for `rk4StabilityPoly`. -/
lemma one_le_rk4StabilityPoly_of_nonneg {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ rk4StabilityPoly z := by
  rw [rk4StabilityPoly_apply]
  have h1 : 0 ≤ z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 := by positivity
  linarith

/-- Second RK4 stage on an affine-linear vector field $f(t, z) = A(z) + c$ for an
$\mathbb{R}$-linear endomorphism $A$. -/
theorem rk4Stage2_of_affine {f : ℝ → E → E} (A : Module.End ℝ E) (c : E)
    (h x : ℝ) (y : E) (hf : ∀ t z, f t z = A z + c) :
    rk4Stage2 f h x y = (A y + c) + (h / 2) • A (A y + c) := by
  rw [rk4Stage2_apply, rk4Stage1_apply, hf x y, hf, map_add, map_smul]
  module

/-- Third RK4 stage on an affine-linear vector field $f(t, z) = A(z) + c$ for an
$\mathbb{R}$-linear endomorphism $A$. -/
theorem rk4Stage3_of_affine {f : ℝ → E → E} (A : Module.End ℝ E) (c : E)
    (h x : ℝ) (y : E) (hf : ∀ t z, f t z = A z + c) :
    rk4Stage3 f h x y =
      (A y + c) + (h / 2) • A (A y + c) + (h ^ 2 / 4) • (A ^ 2) (A y + c) := by
  rw [rk4Stage3_apply, rk4Stage2_of_affine A c h x y hf, hf, map_add, map_smul, map_add,
    map_smul, pow_two A, mul_apply_eq_comp]
  module

/-- Fourth RK4 stage on an affine-linear vector field $f(t, z) = A(z) + c$ for an
$\mathbb{R}$-linear endomorphism $A$. -/
theorem rk4Stage4_of_affine {f : ℝ → E → E} (A : Module.End ℝ E) (c : E)
    (h x : ℝ) (y : E) (hf : ∀ t z, f t z = A z + c) :
    rk4Stage4 f h x y =
      (A y + c) + h • A (A y + c) + (h ^ 2 / 2) • (A ^ 2) (A y + c) +
        (h ^ 3 / 4) • (A ^ 3) (A y + c) := by
  rw [rk4Stage4_apply, rk4Stage3_of_affine A c h x y hf, hf, map_add, map_smul, map_add,
    map_add, map_smul, map_smul, pow_succ' A 2, mul_apply_eq_comp, pow_two A,
    mul_apply_eq_comp]
  module

/-- Exact third-order operator Taylor expansion of `rk4Increment` on an affine-linear vector field
$f(t, z) = A(z) + c$ on an $\mathbb{R}$-module $E$. -/
theorem rk4Increment_of_affine {f : ℝ → E → E} (A : Module.End ℝ E) (c : E)
    (h x : ℝ) (y : E) (hf : ∀ t z, f t z = A z + c) :
    rk4Increment f h x y =
      (A y + c) + (h / 2) • A (A y + c) + (h ^ 2 / 6) • (A ^ 2) (A y + c) +
        (h ^ 3 / 24) • (A ^ 3) (A y + c) := by
  rw [rk4Increment_apply, rk4Stage1_apply, hf x y, rk4Stage2_of_affine A c h x y hf,
    rk4Stage3_of_affine A c h x y hf, rk4Stage4_of_affine A c h x y hf]
  module

/-- Exact fourth-order operator Taylor expansion of `rk4Step` on an affine-linear vector field
$f(t, z) = A(z) + c$ on an $\mathbb{R}$-module $E$. -/
theorem rk4Step_of_affine {f : ℝ → E → E} (A : Module.End ℝ E) (c : E)
    (h x : ℝ) (y : E) (hf : ∀ t z, f t z = A z + c) :
    rk4Step f h x y =
      y + h • (A y + c) + (h ^ 2 / 2) • A (A y + c) + (h ^ 3 / 6) • (A ^ 2) (A y + c) +
        (h ^ 4 / 24) • (A ^ 3) (A y + c) := by
  rw [rk4Step_apply, rk4Increment_of_affine A c h x y hf]
  module

/-- Exact fourth-order operator Taylor expansion of `rk4Step` on a homogeneous linear vector field
$f(t, z) = A(z)$ on an $\mathbb{R}$-module $E$. -/
theorem rk4Step_of_linear {f : ℝ → E → E} (A : Module.End ℝ E)
    (h x : ℝ) (y : E) (hf : ∀ t z, f t z = A z) :
    rk4Step f h x y =
      y + h • A y + (h ^ 2 / 2) • (A ^ 2) y + (h ^ 3 / 6) • (A ^ 3) y +
        (h ^ 4 / 24) • (A ^ 4) y := by
  have hf0 : ∀ t z, f t z = A z + 0 := fun t z ↦ by rw [hf t z, add_zero]
  rw [rk4Step_of_affine A 0 h x y hf0]
  simp only [add_zero, pow_apply_eq_iterate, Function.iterate_succ_apply',
    Function.iterate_zero_apply]

/-- Dahlquist linear test equation for RK4 (module scalar action): for the linear autonomous vector
field $f(t, z) = a \cdot z$ on an $\mathbb{R}$-module $E$, one step of `rk4Step` scales $y$ by
`rk4StabilityPoly` evaluated at $h a$. -/
theorem rk4Step_smul_autonomous (a h x : ℝ) (y : E) :
    rk4Step (fun _ z ↦ a • z) h x y = rk4StabilityPoly (h * a) • y := by
  rw [rk4Step_apply, rk4Increment_apply, rk4Stage4_apply, rk4Stage3_apply, rk4Stage2_apply,
    rk4Stage1_apply, rk4StabilityPoly_apply]
  module

/-- Dahlquist linear test equation for RK4 (scalar form): for $f(t, z) = a z$ on $\mathbb{R}$,
`rk4Step` equals $R_4(h a) y$. -/
theorem rk4Step_mul_autonomous (a h x y : ℝ) :
    rk4Step (fun _ z ↦ a * z) h x y = rk4StabilityPoly (h * a) * y := by
  simpa [smul_eq_mul] using rk4Step_smul_autonomous a h x y

/-- Multi-step Dahlquist trajectory identity: after $k$ steps of step size $h$ on the linear test
equation $y' = a y$, `rk4Trajectory` equals $R_4(h a)^k \cdot y_0$. -/
theorem rk4Trajectory_smul_autonomous (a h x0 : ℝ) (y0 : E) (k : ℕ) :
    rk4Trajectory (fun _ z ↦ a • z) h x0 y0 k = (rk4StabilityPoly (h * a)) ^ k • y0 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [rk4Trajectory_succ, ih, rk4Step_smul_autonomous, smul_smul, pow_succ']

/-- Fourth-order operator Taylor expansion of `rk4Step`: for a linear operator
$L : E \to_{\mathbb{R}} E$, one step on the linear autonomous ODE $y' = L y$ equals the
fourth-order truncated exponential series
$y + h L y + \frac{h^2}{2} L^2 y + \frac{h^3}{6} L^3 y + \frac{h^4}{24} L^4 y$. -/
theorem rk4Step_linearMap_autonomous (L : E →ₗ[ℝ] E) (h x : ℝ) (y : E) :
    rk4Step (fun _ z ↦ L z) h x y =
      y + h • L y + (h ^ 2 / 2 : ℝ) • L (L y) +
        (h ^ 3 / 6 : ℝ) • L (L (L y)) + (h ^ 4 / 24 : ℝ) • L (L (L (L y))) := by
  rw [rk4Step_of_linear L h x y (fun _ _ ↦ rfl)]
  simp only [pow_apply_eq_iterate, Function.iterate_succ_apply', Function.iterate_zero_apply]

end RungeKuttaFourAlgebraic

section RungeKuttaFourNormed

variable {E : Type*} [SeminormedAddCommGroup E]

/-- First-stage Lipschitz perturbation bound for RK4: if $f(t, \cdot)$ is $L$-Lipschitz in the
state variable, then $\|k_1(y_1) - k_1(y_2)\| \le L \|y_1 - y_2\|$. -/
theorem norm_rk4Stage1_sub_le {f : ℝ → E → E} {L : ℝ}
    (hf : ∀ t z₁ z₂, ‖f t z₁ - f t z₂‖ ≤ L * ‖z₁ - z₂‖) (x : ℝ) (y₁ y₂ : E) :
    ‖rk4Stage1 f x y₁ - rk4Stage1 f x y₂‖ ≤ L * ‖y₁ - y₂‖ :=
  hf x y₁ y₂

variable [NormedSpace ℝ E]

/-- Seminorm triangle bound for a vector plus a scalar multiple:
$\|u + \alpha \cdot v\| \le \|u\| + |\alpha| \, \|v\|$. -/
lemma norm_add_smul_le (α : ℝ) (u v : E) :
    ‖u + α • v‖ ≤ ‖u‖ + |α| * ‖v‖ := by
  calc ‖u + α • v‖
      ≤ ‖u‖ + ‖α • v‖ := norm_add_le _ _
    _ = ‖u‖ + |α| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]

/-- Seminorm triangle bound for affine step perturbations
$(y_1 + \alpha \cdot v_1) - (y_2 + \alpha \cdot v_2)$. -/
lemma norm_add_smul_sub_le (α : ℝ) (y₁ y₂ v₁ v₂ : E) :
    ‖(y₁ + α • v₁) - (y₂ + α • v₂)‖ ≤ ‖y₁ - y₂‖ + |α| * ‖v₁ - v₂‖ := by
  have heq : (y₁ + α • v₁) - (y₂ + α • v₂) = (y₁ - y₂) + α • (v₁ - v₂) := by module
  rw [heq]
  exact norm_add_smul_le α (y₁ - y₂) (v₁ - v₂)

/-- Stage perturbation amplification bound for an $L$-Lipschitz map $g : E \to E$ evaluated along
perturbed stage states $y_1 + \alpha \cdot v_1$ and $y_2 + \alpha \cdot v_2$. -/
lemma norm_apply_add_smul_sub_le {g : E → E} {L C : ℝ} (α : ℝ)
    {y₁ y₂ v₁ v₂ : E}
    (hg : ∀ z₁ z₂ : E, ‖g z₁ - g z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hv : ‖v₁ - v₂‖ ≤ C * ‖y₁ - y₂‖) :
    ‖g (y₁ + α • v₁) - g (y₂ + α • v₂)‖ ≤ L * (1 + |α| * C) * ‖y₁ - y₂‖ := by
  by_cases hxy : ‖y₁ - y₂‖ = 0
  · have hv0 : ‖v₁ - v₂‖ ≤ 0 := by simpa only [hxy, mul_zero] using hv
    have harg : ‖(y₁ + α • v₁) - (y₂ + α • v₂)‖ ≤ 0 := by
      calc ‖(y₁ + α • v₁) - (y₂ + α • v₂)‖
          ≤ ‖y₁ - y₂‖ + |α| * ‖v₁ - v₂‖ := norm_add_smul_sub_le α y₁ y₂ v₁ v₂
        _ ≤ 0 + |α| * 0 := by
            rw [hxy]
            gcongr
        _ = 0 := by ring
    have harg0 : ‖(y₁ + α • v₁) - (y₂ + α • v₂)‖ = 0 := le_antisymm harg (norm_nonneg _)
    calc ‖g (y₁ + α • v₁) - g (y₂ + α • v₂)‖
        ≤ L * ‖(y₁ + α • v₁) - (y₂ + α • v₂)‖ := hg _ _
      _ = L * (1 + |α| * C) * ‖y₁ - y₂‖ := by rw [harg0, hxy, mul_zero, mul_zero]
  · have hpos : 0 < ‖y₁ - y₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy)
    have hL : 0 ≤ L := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hg y₁ y₂)) hpos
    calc ‖g (y₁ + α • v₁) - g (y₂ + α • v₂)‖
        ≤ L * ‖(y₁ + α • v₁) - (y₂ + α • v₂)‖ := hg _ _
      _ ≤ L * (‖y₁ - y₂‖ + |α| * ‖v₁ - v₂‖) := by
          gcongr
          exact norm_add_smul_sub_le α y₁ y₂ v₁ v₂
      _ ≤ L * (‖y₁ - y₂‖ + |α| * (C * ‖y₁ - y₂‖)) := by gcongr
      _ = L * (1 + |α| * C) * ‖y₁ - y₂‖ := by ring

/-- Second-stage Lipschitz perturbation bound for RK4: if $f(t, \cdot)$ is $L$-Lipschitz on a real
seminormed space, then $\|k_2(y_1) - k_2(y_2)\| \le L (1 + \frac{1}{2}|h| L) \|y_1 - y_2\|$. -/
theorem norm_rk4Stage2_sub_le {f : ℝ → E → E} {L : ℝ}
    (hf : ∀ t z₁ z₂, ‖f t z₁ - f t z₂‖ ≤ L * ‖z₁ - z₂‖) (h x : ℝ) (y₁ y₂ : E) :
    ‖rk4Stage2 f h x y₁ - rk4Stage2 f h x y₂‖ ≤
      L * (1 + |h| * L / 2) * ‖y₁ - y₂‖ := by
  have h2 := norm_apply_add_smul_sub_le (h / 2) (hf (x + h / 2))
    (norm_rk4Stage1_sub_le hf x y₁ y₂)
  rw [abs_div, abs_two] at h2
  rw [rk4Stage2_apply, rk4Stage2_apply]
  refine h2.trans (le_of_eq ?_)
  ring

/-- Third-stage Lipschitz perturbation bound for RK4: if $f(t, \cdot)$ is $L$-Lipschitz on a real
seminormed space, then
$\|k_3(y_1) - k_3(y_2)\| \le L (1 + \frac{1}{2}|h| L + \frac{1}{4}(|h| L)^2) \|y_1 - y_2\|$. -/
theorem norm_rk4Stage3_sub_le {f : ℝ → E → E} {L : ℝ}
    (hf : ∀ t z₁ z₂, ‖f t z₁ - f t z₂‖ ≤ L * ‖z₁ - z₂‖) (h x : ℝ) (y₁ y₂ : E) :
    ‖rk4Stage3 f h x y₁ - rk4Stage3 f h x y₂‖ ≤
      L * (1 + |h| * L / 2 + (|h| * L) ^ 2 / 4) * ‖y₁ - y₂‖ := by
  have h3 := norm_apply_add_smul_sub_le (h / 2) (hf (x + h / 2))
    (norm_rk4Stage2_sub_le hf h x y₁ y₂)
  rw [abs_div, abs_two] at h3
  rw [rk4Stage3_apply, rk4Stage3_apply]
  refine h3.trans (le_of_eq ?_)
  ring

/-- Fourth-stage Lipschitz perturbation bound for RK4: if $f(t, \cdot)$ is $L$-Lipschitz on a real
seminormed space, then
$\|k_4(y_1) - k_4(y_2)\| \le
  L (1 + |h| L + \frac{1}{2}(|h| L)^2 + \frac{1}{4}(|h| L)^3) \|y_1 - y_2\|$. -/
theorem norm_rk4Stage4_sub_le {f : ℝ → E → E} {L : ℝ}
    (hf : ∀ t z₁ z₂, ‖f t z₁ - f t z₂‖ ≤ L * ‖z₁ - z₂‖) (h x : ℝ) (y₁ y₂ : E) :
    ‖rk4Stage4 f h x y₁ - rk4Stage4 f h x y₂‖ ≤
      L * (1 + |h| * L + (|h| * L) ^ 2 / 2 + (|h| * L) ^ 3 / 4) * ‖y₁ - y₂‖ := by
  have h4 := norm_apply_add_smul_sub_le h (hf (x + h))
    (norm_rk4Stage3_sub_le hf h x y₁ y₂)
  rw [rk4Stage4_apply, rk4Stage4_apply]
  refine h4.trans (le_of_eq ?_)
  ring

/-- Sharp Lipschitz perturbation bound for `rk4Increment` on a real seminormed space: if
$f(t, \cdot)$ is $L$-Lipschitz, then
$\|\Delta_{\mathrm{RK4}}(f, h, x, y_1) - \Delta_{\mathrm{RK4}}(f, h, x, y_2)\|
  \le L \bigl(1 + \frac{|h| L}{2} + \frac{(|h| L)^2}{6} + \frac{(|h| L)^3}{24}\bigr)
    \|y_1 - y_2\|$. -/
theorem norm_rk4Increment_sub_le {f : ℝ → E → E} {L : ℝ}
    (hf : ∀ t z₁ z₂, ‖f t z₁ - f t z₂‖ ≤ L * ‖z₁ - z₂‖) (h x : ℝ) (y₁ y₂ : E) :
    ‖rk4Increment f h x y₁ - rk4Increment f h x y₂‖ ≤
      L * (1 + |h| * L / 2 + (|h| * L) ^ 2 / 6 + (|h| * L) ^ 3 / 24) * ‖y₁ - y₂‖ := by
  have hk1 := norm_rk4Stage1_sub_le hf x y₁ y₂
  have hk2 := norm_rk4Stage2_sub_le hf h x y₁ y₂
  have hk3 := norm_rk4Stage3_sub_le hf h x y₁ y₂
  have hk4 := norm_rk4Stage4_sub_le hf h x y₁ y₂
  have h_decomp : rk4Increment f h x y₁ - rk4Increment f h x y₂ =
      (1 / 6 : ℝ) • ((rk4Stage1 f x y₁ - rk4Stage1 f x y₂) +
        (2 : ℝ) • (rk4Stage2 f h x y₁ - rk4Stage2 f h x y₂) +
        (2 : ℝ) • (rk4Stage3 f h x y₁ - rk4Stage3 f h x y₂) +
        (rk4Stage4 f h x y₁ - rk4Stage4 f h x y₂)) := by
    rw [rk4Increment_apply, rk4Increment_apply]
    module
  rw [h_decomp, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have ht1 := norm_add_le
    ((rk4Stage1 f x y₁ - rk4Stage1 f x y₂) +
      (2 : ℝ) • (rk4Stage2 f h x y₁ - rk4Stage2 f h x y₂) +
      (2 : ℝ) • (rk4Stage3 f h x y₁ - rk4Stage3 f h x y₂))
    (rk4Stage4 f h x y₁ - rk4Stage4 f h x y₂)
  have ht2 := norm_add_smul_le 2
    ((rk4Stage1 f x y₁ - rk4Stage1 f x y₂) +
      (2 : ℝ) • (rk4Stage2 f h x y₁ - rk4Stage2 f h x y₂))
    (rk4Stage3 f h x y₁ - rk4Stage3 f h x y₂)
  have ht3 := norm_add_smul_le 2
    (rk4Stage1 f x y₁ - rk4Stage1 f x y₂)
    (rk4Stage2 f h x y₁ - rk4Stage2 f h x y₂)
  rw [abs_two] at ht2 ht3
  linarith only [hk1, hk2, hk3, hk4, ht1, ht2, ht3]

/-- One-step Lipschitz stability of `rk4Step` governed by `rk4StabilityPoly`: if $f(t, \cdot)$ is
$L$-Lipschitz on a real seminormed space, then `rk4Step` amplifies state perturbations by at most
$R_4(|h| L)$. -/
theorem norm_rk4Step_sub_le {f : ℝ → E → E} {L : ℝ}
    (hf : ∀ t z₁ z₂, ‖f t z₁ - f t z₂‖ ≤ L * ‖z₁ - z₂‖) (h x : ℝ) (y₁ y₂ : E) :
    ‖rk4Step f h x y₁ - rk4Step f h x y₂‖ ≤
      rk4StabilityPoly (|h| * L) * ‖y₁ - y₂‖ := by
  rw [rk4Step_apply, rk4Step_apply, rk4StabilityPoly_apply]
  calc ‖(y₁ + h • rk4Increment f h x y₁) - (y₂ + h • rk4Increment f h x y₂)‖
      ≤ ‖y₁ - y₂‖ + |h| * ‖rk4Increment f h x y₁ - rk4Increment f h x y₂‖ :=
        norm_add_smul_sub_le h y₁ y₂ _ _
    _ ≤ ‖y₁ - y₂‖ +
          |h| * (L * (1 + |h| * L / 2 + (|h| * L) ^ 2 / 6 + (|h| * L) ^ 3 / 24) * ‖y₁ - y₂‖) := by
        gcongr
        exact norm_rk4Increment_sub_le hf h x y₁ y₂
    _ = (1 + |h| * L + (|h| * L) ^ 2 / 2 + (|h| * L) ^ 3 / 6 + (|h| * L) ^ 4 / 24) *
          ‖y₁ - y₂‖ := by
        ring

/-- Multi-step Lipschitz stability of `rk4Trajectory`: if $f(t, \cdot)$ is uniformly $L$-Lipschitz
on a real seminormed space, then after $k$ steps of step size $h$, initial perturbations are
amplified by at most $R_4(|h| L)^k$. -/
theorem norm_rk4Trajectory_sub_le {f : ℝ → E → E} {L : ℝ}
    (hf : ∀ t z₁ z₂, ‖f t z₁ - f t z₂‖ ≤ L * ‖z₁ - z₂‖) (h x0 : ℝ) (y₁ y₂ : E) (k : ℕ) :
    ‖rk4Trajectory f h x0 y₁ k - rk4Trajectory f h x0 y₂ k‖ ≤
      (rk4StabilityPoly (|h| * L)) ^ k * ‖y₁ - y₂‖ := by
  by_cases hxy : ‖y₁ - y₂‖ = 0
  · have hzero : ∀ n : ℕ, ‖rk4Trajectory f h x0 y₁ n - rk4Trajectory f h x0 y₂ n‖ = 0 := by
      intro n
      induction n with
      | zero => exact hxy
      | succ n ih =>
        refine le_antisymm ?_ (norm_nonneg _)
        calc ‖rk4Trajectory f h x0 y₁ (n + 1) - rk4Trajectory f h x0 y₂ (n + 1)‖
            ≤ rk4StabilityPoly (|h| * L) *
                ‖rk4Trajectory f h x0 y₁ n - rk4Trajectory f h x0 y₂ n‖ :=
              norm_rk4Step_sub_le hf h (x0 + (n : ℝ) * h) _ _
          _ = 0 := by rw [ih, mul_zero]
    rw [hzero k, hxy, mul_zero]
  · have hpos : 0 < ‖y₁ - y₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy)
    have hL : 0 ≤ L := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hf x0 y₁ y₂)) hpos
    have hR : 0 ≤ rk4StabilityPoly (|h| * L) :=
      rk4StabilityPoly_nonneg_of_nonneg (mul_nonneg (abs_nonneg h) hL)
    induction k with
    | zero => simp
    | succ n ih =>
      calc ‖rk4Trajectory f h x0 y₁ (n + 1) - rk4Trajectory f h x0 y₂ (n + 1)‖
          ≤ rk4StabilityPoly (|h| * L) *
              ‖rk4Trajectory f h x0 y₁ n - rk4Trajectory f h x0 y₂ n‖ :=
            norm_rk4Step_sub_le hf h (x0 + (n : ℝ) * h) _ _
        _ ≤ rk4StabilityPoly (|h| * L) * ((rk4StabilityPoly (|h| * L)) ^ n * ‖y₁ - y₂‖) :=
            mul_le_mul_of_nonneg_left ih hR
        _ = (rk4StabilityPoly (|h| * L)) ^ (n + 1) * ‖y₁ - y₂‖ := by
            rw [pow_succ', mul_assoc]

end RungeKuttaFourNormed
