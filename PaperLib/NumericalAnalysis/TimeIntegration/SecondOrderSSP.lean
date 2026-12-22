module

public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-Stage Strong Stability Preserving Runge-Kutta Time Integration

Formalizes the two-stage second-order strong stability preserving Runge-Kutta (SSP-RK2 / Heun)
time integrator on real vector spaces, establishing its Shu-Osher convex combination structure,
autonomous equivalence with `heunStep`, convex invariant-set preservation under forward-Euler
step-size conditions, and exact integration of time-affine right-hand sides (with the exact
quadratic truncation residual of forward Euler).

## Main declarations

- `NumericalAnalysis.TimeIntegration.forwardEulerStep`: single forward Euler step
  $y^n + \Delta t \, f(t^n, y^n)$, factoring onto `_root_.forwardEulerStep`.
- `NumericalAnalysis.TimeIntegration.sspRK2Step`: two-stage second-order SSP-RK2 step
  $y^{(1)} = y^n + \Delta t \, f(t^n, y^n)$,
  $y^{n+1} = \frac{1}{2} y^n + \frac{1}{2} y^{(1)} +
  \frac{1}{2} \Delta t \, f(t^n + \Delta t, y^{(1)})$.
- `NumericalAnalysis.TimeIntegration.sspRK2Step_eq_convex_comb`: Shu-Osher convex combination
  decomposition into two forward Euler steps.
- `NumericalAnalysis.TimeIntegration.sspRK2Step_const_eq_heunStep`: autonomous agreement with
  `heunStep`.
- `NumericalAnalysis.TimeIntegration.sspRK2Step_invariant_convex`: preservation of convex
  invariant sets under the forward-Euler CFL condition.
- `NumericalAnalysis.TimeIntegration.sspRK2Step_affine_rhs`: exact integration of time-affine
  right-hand sides $f(t, y) = a + (t - t^n) \cdot b$.
- `NumericalAnalysis.TimeIntegration.forwardEulerStep_affine_rhs_residual`: exact quadratic
  residual of forward Euler on time-affine right-hand sides.

## References

* Joshua Vedral, Nathaniel Morgan, Dmitri Kuzmin, Jacob Moore, *A structure-preserving
  Lagrangian discontinuous Galerkin method using flux and slope limiting*, arXiv:2510.25395
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace NumericalAnalysis.TimeIntegration

section SSPRK2

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Single forward Euler step $y^n + \Delta t \, f(t^n, y^n)$. -/
@[expose] def forwardEulerStep (t dt : ℝ) (f : ℝ → E → E) (y : E) : E :=
  _root_.forwardEulerStep (f t) dt y

/-- Definitional unfolding of `forwardEulerStep`. -/
theorem forwardEulerStep_def (t dt : ℝ) (f : ℝ → E → E) (y : E) :
    forwardEulerStep t dt f y = y + dt • f t y :=
  rfl

/-- Two-stage second-order strong stability preserving Runge-Kutta (SSP-RK2) step:
$y^{(1)} = y^n + \Delta t \, f(t^n, y^n)$,
$y^{n+1} = \frac{1}{2} y^n + \frac{1}{2} y^{(1)} +
\frac{1}{2} \Delta t \, f(t^n + \Delta t, y^{(1)})$. -/
@[expose] def sspRK2Step (t dt : ℝ) (f : ℝ → E → E) (y : E) : E :=
  let y1 := forwardEulerStep t dt f y
  (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • _root_.forwardEulerStep (f (t + dt)) dt y1

/-- Definitional unfolding of `sspRK2Step`. -/
theorem sspRK2Step_def (t dt : ℝ) (f : ℝ → E → E) (y : E) :
    sspRK2Step t dt f y =
      let y1 := forwardEulerStep t dt f y
      (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y1 + ((1 / 2 : ℝ) * dt) • f (t + dt) y1 := by
  simp only [sspRK2Step, _root_.forwardEulerStep_apply, smul_add, ← mul_smul, ← add_assoc]

/-- Shu-Osher convex combination decomposition of `sspRK2Step` as the midpoint of `y` and a
forward Euler step from the first stage `y1 = forwardEulerStep t dt f y`. -/
theorem sspRK2Step_eq_convex_comb (t dt : ℝ) (f : ℝ → E → E) (y : E) :
    sspRK2Step t dt f y =
      (1 / 2 : ℝ) • y +
        (1 / 2 : ℝ) • forwardEulerStep (t + dt) dt f (forwardEulerStep t dt f y) :=
  rfl

/-- For autonomous right-hand sides `fun _ z ↦ v z`, `sspRK2Step` coincides with `heunStep`. -/
theorem sspRK2Step_const_eq_heunStep (t dt : ℝ) (v : E → E) (y : E) :
    sspRK2Step t dt (fun _ z ↦ v z) y = heunStep v dt y := by
  rw [sspRK2Step_def, forwardEulerStep_def, heunStep_apply]
  dsimp only
  rw [smul_add, smul_smul, show (dt / 2 : ℝ) = (1 / 2 : ℝ) * dt by ring, smul_add]
  have hy : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y = y := by
    rw [← add_smul]
    norm_num
  calc
    (1 / 2 : ℝ) • y + ((1 / 2 : ℝ) • y + ((1 / 2 : ℝ) * dt) • v y) +
        ((1 / 2 : ℝ) * dt) • v (y + dt • v y)
        = ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y) +
            (((1 / 2 : ℝ) * dt) • v y + ((1 / 2 : ℝ) * dt) • v (y + dt • v y)) := by
          simp only [add_assoc]
    _ = y + (((1 / 2 : ℝ) * dt) • v y + ((1 / 2 : ℝ) * dt) • v (y + dt • v y)) := by rw [hy]

/-- Convex invariant-set preservation for `sspRK2Step`: if `C` is convex and forward Euler maps
`C` into `C` at both stages `t` and `t + dt`, then `sspRK2Step` preserves `C`. -/
theorem sspRK2Step_invariant_convex {C : Set E} (hC : Convex ℝ C) {t dt : ℝ} {f : ℝ → E → E}
    {y : E} (hy : y ∈ C)
    (hStage2 : forwardEulerStep (t + dt) dt f (forwardEulerStep t dt f y) ∈ C) :
    sspRK2Step t dt f y ∈ C := by
  rw [sspRK2Step_eq_convex_comb]
  have h1 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  exact hC hy hStage2 h1 h1 hsum

/-- Exact integration of time-affine right-hand sides $f(s, y) = a + (s - t) \cdot b$ over
$[t, t + \Delta t]$, matching the exact integral
$\Delta t \cdot a + \frac{1}{2} \Delta t^2 \cdot b$. -/
theorem sspRK2Step_affine_rhs (t dt : ℝ) (a b y : E) :
    sspRK2Step t dt (fun s _ ↦ a + (s - t) • b) y =
      y + dt • a + ((1 / 2 : ℝ) * dt ^ 2) • b := by
  rw [sspRK2Step_def, forwardEulerStep_def]
  dsimp only
  simp only [sub_self, zero_smul, add_zero, add_sub_cancel_left, smul_add]
  have hy : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y = y := by
    rw [← add_smul]
    norm_num
  have ha : (1 / 2 : ℝ) • (dt • a) + ((1 / 2 : ℝ) * dt) • a = dt • a := by
    rw [← mul_smul, ← add_smul]
    ring_nf
  have hb : ((1 / 2 : ℝ) * dt) • (dt • b) = ((1 / 2 : ℝ) * dt ^ 2) • b := by
    rw [← mul_smul]
    ring_nf
  calc
    (1 / 2 : ℝ) • y + ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • (dt • a)) +
        (((1 / 2 : ℝ) * dt) • a + ((1 / 2 : ℝ) * dt) • (dt • b))
        = ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y) +
            ((1 / 2 : ℝ) • (dt • a) + ((1 / 2 : ℝ) * dt) • a) +
            ((1 / 2 : ℝ) * dt) • (dt • b) := by
          simp only [add_assoc]
    _ = y + dt • a + ((1 / 2 : ℝ) * dt ^ 2) • b := by
          rw [hy, ha, hb]

/-- Exact truncation residual between `sspRK2Step` (exact on time-affine ODEs) and
`forwardEulerStep` on $f(s, y) = a + (s - t) \cdot b$. -/
theorem forwardEulerStep_affine_rhs_residual (t dt : ℝ) (a b y : E) :
    sspRK2Step t dt (fun s _ ↦ a + (s - t) • b) y -
      forwardEulerStep t dt (fun s _ ↦ a + (s - t) • b) y =
      ((1 / 2 : ℝ) * dt ^ 2) • b := by
  rw [sspRK2Step_affine_rhs, forwardEulerStep_def]
  simp only [sub_self, zero_smul, add_zero, add_sub_cancel_left]

end SSPRK2

end NumericalAnalysis.TimeIntegration
