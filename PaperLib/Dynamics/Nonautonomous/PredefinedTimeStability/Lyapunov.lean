module

public import PaperLib.Dynamics.Nonautonomous.PredefinedTimeStability.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Predefined-Time Lyapunov Functions and Stabilization

Predefined-time nonlinear feedback laws, bounded exponential Lyapunov functions, exact
differential cancellation identities, scalar predefined-time reaching and forward invariance, and
global predefined-time stabilization theorems under vanishing and non-vanishing perturbations:

1. **Predefined-time feedback and Lyapunov functions**:
   - `PaperLib.Dynamics.phiP`: continuous feedback
     $\Phi_p(x) = \frac{\exp(|x|^p)}{p} |x|^{1-p} \mathrm{sign}(x)$
     ($0 < p < 1$).
   - `PaperLib.Dynamics.phiOne`: discontinuous sliding-mode feedback
     $\Phi_1(x) = \exp(|x|)\,\mathrm{sign}(x)$.
   - `PaperLib.Dynamics.lyapV`: bounded Lyapunov function $V_p(x) = 1 - \exp(-|x|^p)$
     ($0 < p \le 1$).
   - `PaperLib.Dynamics.lyapDerivCoeff`: spatial derivative factor
     $p \exp(-|x|^p) |x|^{p-1} \mathrm{sign}(x)$ of $V_p$.
2. **Continuity, radial bounds, and differential cancellation identities**:
   - Continuity of $V_p$ on $\mathbb{R}$ (`PaperLib.Dynamics.continuous_lyapV`), continuity of
     $\Phi_p$ on $\mathbb{R}$ for $0 < p < 1$ (`PaperLib.Dynamics.continuous_phiP`), and
     continuity of $\Phi_1$ on $\mathbb{R} \setminus \{0\}$
     (`PaperLib.Dynamics.continuousOn_phiOne`) with one-sided limits $\pm 1$ at $0$.
   - Radial bounds $0 \le V_p(x) < 1$ (`PaperLib.Dynamics.lyapV_nonneg`,
     `PaperLib.Dynamics.lyapV_lt_one`), zero characterization
     (`PaperLib.Dynamics.lyapV_eq_zero_iff`, `PaperLib.Dynamics.lyapV_pos_of_ne_zero`), strict
     radial monotonicity (`PaperLib.Dynamics.lyapV_lt_lyapV_of_abs_lt`,
     `PaperLib.Dynamics.abs_le_abs_of_lyapV_le`), and limits $\lim_{|x| \to \infty} V_p(x) = 1$.
   - Differentiability of $V_p$ on $\mathbb{R} \setminus \{0\}$
     (`PaperLib.Dynamics.hasDerivAt_lyapV`, `PaperLib.Dynamics.hasDerivAt_lyapV_one`) and exact
     cancellation identities $V_p'(x)\Phi_p(x) = 1$ (`PaperLib.Dynamics.lyapDerivCoeff_mul_phiP`)
     and $V_1'(x)\Phi_1(x) = 1$ (`PaperLib.Dynamics.lyapDerivCoeff_one_mul_phiOne`).
3. **Scalar predefined-time reaching, forward invariance, and Lyapunov monotonicity**:
   - `PaperLib.Dynamics.predefinedTime_reaching_of_lyapDeriv_le`: any continuous trajectory on
     $[t_0, \infty)$ satisfying $V_p'(x(t))\dot{x}(t) \le -1/T_c$ whenever $t > t_0$ and
     $x(t) \neq 0$ leaves $\{0\}$ forward invariant, decreases monotonically in both $V_p(x(t))$
     and $|x(t)|$, and satisfies $x(t) = 0$ for all $t \ge t_0 + T_c V_p(x(t_0))$ and hence
     all $t \ge t_0 + T_c$.
   - `PaperLib.Dynamics.isGloballyFixedTimeStableOn_of_lyapDeriv_le`,
     `PaperLib.Dynamics.isLocallyFixedTimeStable_of_lyapDeriv_le`, and
     `PaperLib.Dynamics.isLocallyFiniteTimeStable_of_lyapDeriv_le`: global fixed-time, local
     fixed-time, and local finite-time stability on $\mathbb{R}$ relative to $\{0\}$.
4. **Predefined-time stabilization under vanishing and non-vanishing perturbations**:
   - Pointwise Lyapunov derivative inequalities, global fixed-time stability theorems on
     $\mathbb{R}$, and trajectory-wise stabilization theorems for vanishing perturbations
     ($|\Delta(t, x)| \le \beta |x|$ with $k \ge \frac{p}{\mathrm{e}}\beta$), non-vanishing
     perturbations with $0 < p < 1$ ($|\Delta(t, x)| \le \delta \le k$ with additive sliding-mode
     term $-k\,\mathrm{sign}(x)$), and single-term sliding-mode feedback with $p = 1$, together with
     linear-damping and factored-gain controller variants.
5. **Non-vacuity and exact hitting-time sharpness witnesses**:
   - Concrete perturbed closed-loop systems witnessing global fixed-time stability for all three
     controller families, plus an explicit trajectory for $p = 1$ reaching $0$ at the exact
     theoretical hitting time $t_0 + T_c V_1(x_0) < t_0 + T_c$.

## Main definitions

- `PaperLib.Dynamics.phiP`, `PaperLib.Dynamics.phiOne`, `PaperLib.Dynamics.lyapV`,
  `PaperLib.Dynamics.lyapDerivCoeff`, `PaperLib.Dynamics.exactReachingTrajectoryOne`.

## Main results

- `PaperLib.Dynamics.phiP_def`, `PaperLib.Dynamics.phiOne_def`, `PaperLib.Dynamics.lyapV_def`,
  `PaperLib.Dynamics.lyapDerivCoeff_def`, `PaperLib.Dynamics.phiP_zero`,
  `PaperLib.Dynamics.phiOne_zero`, `PaperLib.Dynamics.lyapV_zero`,
  `PaperLib.Dynamics.lyapDerivCoeff_zero`, `PaperLib.Dynamics.phiP_neg`,
  `PaperLib.Dynamics.phiOne_neg`, `PaperLib.Dynamics.lyapV_neg`,
  `PaperLib.Dynamics.lyapDerivCoeff_neg`, `PaperLib.Dynamics.phiP_of_pos`,
  `PaperLib.Dynamics.phiP_of_neg`, `PaperLib.Dynamics.phiOne_of_pos`,
  `PaperLib.Dynamics.phiOne_of_neg`, `PaperLib.Dynamics.lyapDerivCoeff_one`,
  `PaperLib.Dynamics.lyapV_one`, `PaperLib.Dynamics.abs_phiOne_of_ne_zero`,
  `PaperLib.Dynamics.one_le_abs_phiOne_of_ne_zero`.
- `PaperLib.Dynamics.continuous_lyapV`, `PaperLib.Dynamics.continuous_phiP`,
  `PaperLib.Dynamics.continuousOn_phiOne`, `PaperLib.Dynamics.tendsto_phiOne_nhdsGT_zero`,
  `PaperLib.Dynamics.tendsto_phiOne_nhdsLT_zero`, `PaperLib.Dynamics.lyapV_nonneg`,
  `PaperLib.Dynamics.lyapV_lt_one`, `PaperLib.Dynamics.lyapV_eq_zero_iff`,
  `PaperLib.Dynamics.lyapV_pos_of_ne_zero`, `PaperLib.Dynamics.lyapV_lt_lyapV_of_abs_lt`,
  `PaperLib.Dynamics.abs_le_abs_of_lyapV_le`, `PaperLib.Dynamics.tendsto_lyapV_atTop`,
  `PaperLib.Dynamics.tendsto_lyapV_atBot`, `PaperLib.Dynamics.hasDerivAt_lyapV`,
  `PaperLib.Dynamics.hasDerivAt_lyapV_one`, `PaperLib.Dynamics.lyapDerivCoeff_mul_phiP`,
  `PaperLib.Dynamics.lyapDerivCoeff_one_mul_phiOne`.
- `PaperLib.Dynamics.predefinedTime_reaching_of_lyapDeriv_le`,
  `PaperLib.Dynamics.predefinedTime_reaching_of_lyapDeriv_one_le`,
  `PaperLib.Dynamics.isGloballyFixedTimeStableOn_of_lyapDeriv_le`,
  `PaperLib.Dynamics.isLocallyFixedTimeStable_of_lyapDeriv_le`,
  `PaperLib.Dynamics.isLocallyFiniteTimeStable_of_lyapDeriv_le`.
- `PaperLib.Dynamics.lyapDerivCoeff_mul_vanishing_le`,
  `PaperLib.Dynamics.lyapDerivCoeff_mul_nonvanishing_le`,
  `PaperLib.Dynamics.lyapDerivCoeff_one_mul_nonvanishing_le`,
  `PaperLib.Dynamics.lyapDerivCoeff_mul_linearDamping_le`,
  `PaperLib.Dynamics.lyapDerivCoeff_mul_factoredNonvanishing_le`,
  `PaperLib.Dynamics.continuous_vanishingClosedLoop`,
  `PaperLib.Dynamics.isGloballyFixedTimeStableOn_vanishing`,
  `PaperLib.Dynamics.isGloballyFixedTimeStableOn_nonvanishing`,
  `PaperLib.Dynamics.isGloballyFixedTimeStableOn_nonvanishing_one`,
  `PaperLib.Dynamics.isGloballyFixedTimeStableOn_linearDamping`,
  `PaperLib.Dynamics.isGloballyFixedTimeStableOn_factoredNonvanishing`,
  `PaperLib.Dynamics.predefinedTime_stabilization_vanishing_trajectory`,
  `PaperLib.Dynamics.predefinedTime_stabilization_vanishing_classical`,
  `PaperLib.Dynamics.predefinedTime_stabilization_nonvanishing_trajectory`,
  `PaperLib.Dynamics.predefinedTime_stabilization_nonvanishing_one_trajectory`.
- `PaperLib.Dynamics.exactReachingTrajectoryOne_def`,
  `PaperLib.Dynamics.exactReachingTrajectoryOne_isSlidingSolution`,
  `PaperLib.Dynamics.exactReachingTrajectoryOne_reaching`.

## References

- A. F. Filippov, *Differential Equations with Discontinuous Righthand Sides*, Mathematics and Its
  Applications, Springer Netherlands, 1988, DOI `10.1007/978-94-015-7793-9`.
- L. Perko, *Differential Equations and Dynamical Systems*, 3rd ed., Texts in Applied Mathematics
  **7**, Springer, New York, 2001, DOI `10.1007/978-1-4613-0003-8`.
- S. P. Bhat and D. S. Bernstein, *Finite-Time Stability of Continuous Autonomous Systems*,
  SIAM J. Control Optim. **38** (2000), no. 3, 751–766, DOI `10.1137/S0363012997321358`.
- J. D. Sánchez-Torres, D. Gómez-Gutiérrez, E. López, and A. G. Loukianov, *A class of
  predefined-time stable dynamical systems*, IMA J. Math. Control Inform. **35** (2017),
  Suppl. 1, i1–i29, DOI `10.1093/imamci/dnx004`.
- E. Jimenez-Rodriguez, A. J. Munoz-Vazquez, J. D. Sanchez-Torres, M. Defoort, and
  A. G. Loukianov, *A Lyapunov-Like Characterization of Predefined-Time Stability*, IEEE Trans.
  Automat. Control **65** (2020), no. 11, 4922–4927, DOI `10.1109/TAC.2020.2967555`.
* Alireza Mohammadi, Hafiz Malik, Masoud Abbaszadeh, *Generation of Wheel Lockup Attacks on
  Nonlinear Dynamics of Vehicle Traction*, arXiv:2112.09229 (2021) (source licensed under CC BY
  4.0).
-/

public section

namespace PaperLib.Dynamics

open Filter Set
open scoped Topology

/-! ### 1. Predefined-Time Feedback and Lyapunov Functions -/

section Definitions

/-- Predefined-time continuous nonlinear feedback function
`(Real.exp (|x| ^ p) / p) * |x| ^ (1 - p) * Real.sign x` for parameter `0 < p < 1`. -/
@[expose] noncomputable def phiP (p x : ℝ) : ℝ :=
  (Real.exp (|x| ^ p) / p) * |x| ^ (1 - p) * Real.sign x

/-- Predefined-time discontinuous sliding-mode feedback function `Real.exp |x| * Real.sign x`
corresponding to parameter `p = 1`. -/
@[expose] noncomputable def phiOne (x : ℝ) : ℝ :=
  Real.exp |x| * Real.sign x

/-- Bounded predefined-time Lyapunov function `1 - Real.exp (-|x| ^ p)` on `ℝ`. -/
@[expose] noncomputable def lyapV (p x : ℝ) : ℝ :=
  1 - Real.exp (-|x| ^ p)

/-- Spatial derivative coefficient `p * Real.exp (-|x| ^ p) * |x| ^ (p - 1) * Real.sign x`
of `PaperLib.Dynamics.lyapV p` at `x ≠ 0`. -/
@[expose] noncomputable def lyapDerivCoeff (p x : ℝ) : ℝ :=
  p * Real.exp (-|x| ^ p) * |x| ^ (p - 1) * Real.sign x

/-- Definitional unfolding of `PaperLib.Dynamics.phiP`. -/
theorem phiP_def (p x : ℝ) :
    phiP p x = (Real.exp (|x| ^ p) / p) * |x| ^ (1 - p) * Real.sign x :=
  rfl

/-- Definitional unfolding of `PaperLib.Dynamics.phiOne`. -/
theorem phiOne_def (x : ℝ) :
    phiOne x = Real.exp |x| * Real.sign x :=
  rfl

/-- Definitional unfolding of `PaperLib.Dynamics.lyapV`. -/
theorem lyapV_def (p x : ℝ) :
    lyapV p x = 1 - Real.exp (-|x| ^ p) :=
  rfl

/-- Definitional unfolding of `PaperLib.Dynamics.lyapDerivCoeff`. -/
theorem lyapDerivCoeff_def (p x : ℝ) :
    lyapDerivCoeff p x = p * Real.exp (-|x| ^ p) * |x| ^ (p - 1) * Real.sign x :=
  rfl

/-- At the origin `x = 0`, `PaperLib.Dynamics.phiP p 0 = 0`. -/
@[simp]
theorem phiP_zero (p : ℝ) : phiP p 0 = 0 := by
  rw [phiP_def, Real.sign_zero, mul_zero]

/-- At the origin `x = 0`, `PaperLib.Dynamics.phiOne 0 = 0`. -/
@[simp]
theorem phiOne_zero : phiOne 0 = 0 := by
  rw [phiOne_def, Real.sign_zero, mul_zero]

/-- At the origin `x = 0`, `PaperLib.Dynamics.lyapV p 0 = 0` for any nonzero exponent `p ≠ 0`. -/
@[simp]
theorem lyapV_zero {p : ℝ} (hp : p ≠ 0) : lyapV p 0 = 0 := by
  rw [lyapV_def, abs_zero, Real.zero_rpow hp, neg_zero, Real.exp_zero, sub_self]

/-- At the origin `x = 0`, `PaperLib.Dynamics.lyapDerivCoeff p 0 = 0`. -/
@[simp]
theorem lyapDerivCoeff_zero (p : ℝ) : lyapDerivCoeff p 0 = 0 := by
  rw [lyapDerivCoeff_def, Real.sign_zero, mul_zero]

/-- Odd symmetry of `PaperLib.Dynamics.phiP p`: `phiP p (-x) = -phiP p x`. -/
@[simp]
theorem phiP_neg (p x : ℝ) : phiP p (-x) = -phiP p x := by
  rw [phiP_def, phiP_def, abs_neg, Real.sign_neg, mul_neg]

/-- Odd symmetry of `PaperLib.Dynamics.phiOne`: `phiOne (-x) = -phiOne x`. -/
@[simp]
theorem phiOne_neg (x : ℝ) : phiOne (-x) = -phiOne x := by
  rw [phiOne_def, phiOne_def, abs_neg, Real.sign_neg, mul_neg]

/-- Even radial symmetry of `PaperLib.Dynamics.lyapV p`: `lyapV p (-x) = lyapV p x`. -/
@[simp]
theorem lyapV_neg (p x : ℝ) : lyapV p (-x) = lyapV p x := by
  rw [lyapV_def, lyapV_def, abs_neg]

/-- Odd symmetry of `PaperLib.Dynamics.lyapDerivCoeff p`:
`lyapDerivCoeff p (-x) = -lyapDerivCoeff p x`. -/
@[simp]
theorem lyapDerivCoeff_neg (p x : ℝ) : lyapDerivCoeff p (-x) = -lyapDerivCoeff p x := by
  rw [lyapDerivCoeff_def, lyapDerivCoeff_def, abs_neg, Real.sign_neg, mul_neg]

/-- Evaluation of `PaperLib.Dynamics.phiP p x` on the positive ray `0 < x`. -/
@[simp]
theorem phiP_of_pos (p : ℝ) {x : ℝ} (hx : 0 < x) :
    phiP p x = (Real.exp (x ^ p) / p) * x ^ (1 - p) := by
  rw [phiP_def, abs_of_pos hx, Real.sign_of_pos hx, mul_one]

/-- Evaluation of `PaperLib.Dynamics.phiP p x` on the negative ray `x < 0`. -/
@[simp]
theorem phiP_of_neg (p : ℝ) {x : ℝ} (hx : x < 0) :
    phiP p x = -((Real.exp ((-x) ^ p) / p) * (-x) ^ (1 - p)) := by
  rw [phiP_def, abs_of_neg hx, Real.sign_of_neg hx, mul_neg_one]

/-- Evaluation of `PaperLib.Dynamics.phiOne x` on the positive ray `0 < x`. -/
@[simp]
theorem phiOne_of_pos {x : ℝ} (hx : 0 < x) : phiOne x = Real.exp x := by
  rw [phiOne_def, abs_of_pos hx, Real.sign_of_pos hx, mul_one]

/-- Evaluation of `PaperLib.Dynamics.phiOne x` on the negative ray `x < 0`. -/
@[simp]
theorem phiOne_of_neg {x : ℝ} (hx : x < 0) : phiOne x = -Real.exp (-x) := by
  rw [phiOne_def, abs_of_neg hx, Real.sign_of_neg hx, mul_neg_one]

/-- Simplification of `PaperLib.Dynamics.lyapDerivCoeff 1 x` for `p = 1`:
`lyapDerivCoeff 1 x = Real.exp (-|x|) * Real.sign x`. -/
@[simp]
theorem lyapDerivCoeff_one (x : ℝ) :
    lyapDerivCoeff 1 x = Real.exp (-|x|) * Real.sign x := by
  rw [lyapDerivCoeff_def, Real.rpow_one, one_mul, sub_self, Real.rpow_zero, mul_one]

/-- Simplification of `PaperLib.Dynamics.lyapV 1 x` for `p = 1`:
`lyapV 1 x = 1 - Real.exp (-|x|)`. -/
@[simp]
theorem lyapV_one (x : ℝ) : lyapV 1 x = 1 - Real.exp (-|x|) := by
  rw [lyapV_def, Real.rpow_one]

/-- For every `x ≠ 0`, `|phiOne x| = Real.exp |x|`. -/
theorem abs_phiOne_of_ne_zero {x : ℝ} (hx : x ≠ 0) : |phiOne x| = Real.exp |x| := by
  rw [phiOne_def, abs_mul, abs_of_pos (Real.exp_pos |x|)]
  rcases Real.sign_apply_eq_of_ne_zero x hx with h | h <;> simp [h]

/-- For every `x ≠ 0`, `1 ≤ |phiOne x|`. -/
theorem one_le_abs_phiOne_of_ne_zero {x : ℝ} (hx : x ≠ 0) : 1 ≤ |phiOne x| := by
  rw [abs_phiOne_of_ne_zero hx, Real.one_le_exp_iff]
  exact abs_nonneg x

end Definitions

/-! ### 2. Continuity, Radial Bounds, and Differential Identities -/

section Properties

private lemma sign_sq_of_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.sign x ^ 2 = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero x hx with h | h <;> simp [h]

private lemma abs_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> simp [h]

private lemma sign_mul_le_abs (x y : ℝ) : Real.sign x * y ≤ |y| := by
  calc
    Real.sign x * y ≤ |Real.sign x * y| := le_abs_self _
    _ = |Real.sign x| * |y| := abs_mul _ _
    _ ≤ 1 * |y| := mul_le_mul_of_nonneg_right (abs_sign_le_one x) (abs_nonneg y)
    _ = |y| := one_mul _

private lemma continuousAt_sign {x : ℝ} (hx : x ≠ 0) : ContinuousAt Real.sign x := by
  rcases hx.lt_or_gt with hx_neg | hx_pos
  · refine (continuousAt_const (y := (-1 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds hx_neg] with y hy
    exact (Real.sign_of_neg hy).symm
  · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [Ioi_mem_nhds hx_pos] with y hy
    exact (Real.sign_of_pos hy).symm

/-- For every `p > 0`, the predefined-time Lyapunov function `PaperLib.Dynamics.lyapV p` is
continuous on `ℝ`. -/
theorem continuous_lyapV {p : ℝ} (hp : 0 < p) : Continuous (lyapV p) := by
  have hpow : Continuous (fun x : ℝ ↦ |x| ^ p) :=
    continuous_abs.rpow_const fun _ ↦ Or.inr hp.le
  have hexp : Continuous (fun x : ℝ ↦ Real.exp (-|x| ^ p)) :=
    Real.continuous_exp.comp hpow.neg
  have hfun : lyapV p = fun x : ℝ ↦ 1 - Real.exp (-|x| ^ p) := funext (lyapV_def p)
  rw [hfun]
  exact continuous_const.sub hexp

/-- For every `0 < p < 1`, the predefined-time feedback function `PaperLib.Dynamics.phiP p` is
continuous on `ℝ`. -/
theorem continuous_phiP {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) : Continuous (phiP p) := by
  let g : ℝ → ℝ := fun x ↦ (Real.exp (|x| ^ p) / p) * |x| ^ (1 - p)
  have hpow₁ : Continuous (fun x : ℝ ↦ |x| ^ p) :=
    continuous_abs.rpow_const fun _ ↦ Or.inr hp₀.le
  have hpow₂ : Continuous (fun x : ℝ ↦ |x| ^ (1 - p)) :=
    continuous_abs.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hp₁).le
  have hg_cont : Continuous g := ((Real.continuous_exp.comp hpow₁).div_const p).mul hpow₂
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [ContinuousAt, phiP_zero, tendsto_zero_iff_abs_tendsto_zero]
    have hg0 : g 0 = 0 := by
      dsimp [g]
      rw [abs_zero, Real.zero_rpow (sub_pos.mpr hp₁).ne', mul_zero]
    have hg_tendsto : Tendsto g (𝓝 0) (𝓝 0) := by
      have hca : ContinuousAt g 0 := hg_cont.continuousAt
      rwa [ContinuousAt, hg0] at hca
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun y ↦ ?_) hg_tendsto
    change |phiP p y| ≤ g y
    rw [phiP_def, abs_mul, abs_mul]
    have h1 : 0 ≤ Real.exp (|y| ^ p) / p := div_nonneg (Real.exp_pos _).le hp₀.le
    have h2 : 0 ≤ |y| ^ (1 - p) := Real.rpow_nonneg (abs_nonneg y) (1 - p)
    rw [abs_of_nonneg h1, abs_of_nonneg h2]
    exact mul_le_of_le_one_right (mul_nonneg h1 h2) (abs_sign_le_one y)
  · have hfun : phiP p = fun y ↦ g y * Real.sign y := funext fun y ↦ phiP_def p y
    rw [hfun]
    exact hg_cont.continuousAt.mul (continuousAt_sign hx)

/-- The sliding-mode feedback function `PaperLib.Dynamics.phiOne` is continuous on `{0}ᶜ`. -/
theorem continuousOn_phiOne : ContinuousOn phiOne {0}ᶜ := by
  intro x hx
  have hcont : ContinuousAt phiOne x := by
    have hfun : phiOne = fun y ↦ Real.exp |y| * Real.sign y := funext phiOne_def
    rw [hfun]
    exact (Real.continuous_exp.comp continuous_abs).continuousAt.mul (continuousAt_sign hx)
  exact hcont.continuousWithinAt

/-- Right-hand limit of `PaperLib.Dynamics.phiOne` at the origin: `phiOne x → 1` as `x → 0⁺`. -/
theorem tendsto_phiOne_nhdsGT_zero : Tendsto phiOne (𝓝[>] 0) (𝓝 1) := by
  have hev : phiOne =ᶠ[𝓝[>] 0] Real.exp :=
    eventually_mem_nhdsWithin.mono fun _ hy ↦ phiOne_of_pos hy
  have hexp : Tendsto Real.exp (𝓝[>] 0) (𝓝 1) := by
    have hca : ContinuousWithinAt Real.exp (Ioi 0) 0 :=
      Real.continuous_exp.continuousAt.continuousWithinAt
    rwa [ContinuousWithinAt, Real.exp_zero] at hca
  exact hexp.congr' hev.symm

/-- Left-hand limit of `PaperLib.Dynamics.phiOne` at the origin: `phiOne x → -1` as `x → 0⁻`. -/
theorem tendsto_phiOne_nhdsLT_zero : Tendsto phiOne (𝓝[<] 0) (𝓝 (-1)) := by
  have hev : phiOne =ᶠ[𝓝[<] 0] fun x ↦ -Real.exp (-x) :=
    eventually_mem_nhdsWithin.mono fun _ hy ↦ phiOne_of_neg hy
  have hexp : Tendsto (fun x : ℝ ↦ -Real.exp (-x)) (𝓝[<] 0) (𝓝 (-1)) := by
    have hca : ContinuousWithinAt (fun x : ℝ ↦ -Real.exp (-x)) (Iio 0) 0 :=
      (Real.continuous_exp.comp continuous_neg).neg.continuousAt.continuousWithinAt
    simpa only [ContinuousWithinAt, neg_zero, Real.exp_zero] using hca
  exact hexp.congr' hev.symm

/-- Nonnegativity of `PaperLib.Dynamics.lyapV p`: `0 ≤ lyapV p x` for all `p, x : ℝ`. -/
theorem lyapV_nonneg (p x : ℝ) : 0 ≤ lyapV p x := by
  rw [lyapV_def, sub_nonneg, Real.exp_le_one_iff, neg_nonpos]
  exact Real.rpow_nonneg (abs_nonneg x) p

/-- Strict upper bound `PaperLib.Dynamics.lyapV p x < 1` for all `p > 0` and `x : ℝ`. -/
theorem lyapV_lt_one {p : ℝ} (hp : 0 < p) (x : ℝ) : lyapV p x < 1 := by
  rcases eq_or_ne x 0 with rfl | _
  · rw [lyapV_zero hp.ne']
    exact zero_lt_one
  · have hexp : 0 < Real.exp (-|x| ^ p) := Real.exp_pos (-|x| ^ p)
    rw [lyapV_def]
    linarith

/-- Positive definiteness characterization: for `p > 0`,
`PaperLib.Dynamics.lyapV p x = 0 ↔ x = 0`. -/
theorem lyapV_eq_zero_iff {p : ℝ} (hp : 0 < p) (x : ℝ) : lyapV p x = 0 ↔ x = 0 := by
  rw [lyapV_def, sub_eq_zero, eq_comm, Real.exp_eq_one_iff, neg_eq_zero,
    Real.rpow_eq_zero (abs_nonneg x) hp.ne', abs_eq_zero]

/-- Strict positivity away from the origin: for `p > 0` and `x ≠ 0`,
`0 < PaperLib.Dynamics.lyapV p x`. -/
theorem lyapV_pos_of_ne_zero {p : ℝ} (hp : 0 < p) {x : ℝ} (hx : x ≠ 0) : 0 < lyapV p x :=
  lt_of_le_of_ne (lyapV_nonneg p x) fun h ↦ hx ((lyapV_eq_zero_iff hp x).1 h.symm)

/-- Strict radial monotonicity: for `p > 0`, `|x₁| < |x₂|` implies
`PaperLib.Dynamics.lyapV p x₁ < PaperLib.Dynamics.lyapV p x₂`. -/
theorem lyapV_lt_lyapV_of_abs_lt {p : ℝ} (hp : 0 < p) {x₁ x₂ : ℝ} (h : |x₁| < |x₂|) :
    lyapV p x₁ < lyapV p x₂ := by
  have hpow : |x₁| ^ p < |x₂| ^ p := Real.rpow_lt_rpow (abs_nonneg x₁) h hp
  have hexp : Real.exp (-|x₂| ^ p) < Real.exp (-|x₁| ^ p) :=
    Real.exp_lt_exp.mpr (neg_lt_neg hpow)
  rw [lyapV_def, lyapV_def]
  linarith

/-- Monotone radial inverse: for `p > 0`,
`PaperLib.Dynamics.lyapV p x₁ ≤ PaperLib.Dynamics.lyapV p x₂` implies `|x₁| ≤ |x₂|`. -/
theorem abs_le_abs_of_lyapV_le {p : ℝ} (hp : 0 < p) {x₁ x₂ : ℝ}
    (h : lyapV p x₁ ≤ lyapV p x₂) : |x₁| ≤ |x₂| :=
  le_of_not_gt fun hgt ↦ h.not_gt (lyapV_lt_lyapV_of_abs_lt hp hgt)

/-- Asymptotic saturation at `+∞`: for `p > 0`, `PaperLib.Dynamics.lyapV p x → 1` as `x → +∞`. -/
theorem tendsto_lyapV_atTop {p : ℝ} (hp : 0 < p) : Tendsto (lyapV p) atTop (𝓝 1) := by
  have habs : Tendsto (fun x : ℝ ↦ |x| ^ p) atTop atTop :=
    (tendsto_rpow_atTop hp).comp tendsto_abs_atTop_atTop
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-|x| ^ p)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp habs
  have hfun : lyapV p = fun x : ℝ ↦ 1 - Real.exp (-|x| ^ p) := funext (lyapV_def p)
  rw [hfun]
  simpa only [sub_zero] using tendsto_const_nhds.sub hexp

/-- Asymptotic saturation at `-∞`: for `p > 0`, `PaperLib.Dynamics.lyapV p x → 1` as `x → -∞`. -/
theorem tendsto_lyapV_atBot {p : ℝ} (hp : 0 < p) : Tendsto (lyapV p) atBot (𝓝 1) := by
  have hneg : Tendsto (fun x : ℝ ↦ lyapV p (-x)) atBot (𝓝 1) :=
    (tendsto_lyapV_atTop hp).comp tendsto_neg_atBot_atTop
  simpa only [lyapV_neg] using hneg

private lemma hasDerivAt_rpow_of_pos {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ y ^ p) (p * x ^ (p - 1)) x := by
  let g : ℝ → ℝ := fun y ↦ y ^ p
  let f : ℝ → ℝ := fun z ↦ z ^ p⁻¹
  let a : ℝ := x ^ p
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hx p
  have hf_deriv : HasDerivAt f (p⁻¹ * a ^ (p⁻¹ - 1)) a :=
    (Real.hasStrictDerivAt_rpow_const_of_ne ha_pos.ne' p⁻¹).hasDerivAt
  have hf_ne : p⁻¹ * a ^ (p⁻¹ - 1) ≠ 0 :=
    mul_ne_zero (inv_ne_zero hp.ne') (Real.rpow_pos_of_pos ha_pos _).ne'
  have hg_tendsto : Tendsto g (𝓝[≠] x) (𝓝[≠] a) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(continuousAt_id.rpow_const (Or.inl hx.ne')).continuousWithinAt, ?_⟩
    have hmem : Ioi (0 : ℝ) ∩ {x}ᶜ ∈ 𝓝[≠] x :=
      Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hx)) self_mem_nhdsWithin
    refine Filter.mem_of_superset hmem fun y hy heq ↦ ?_
    exact hy.2 ((Real.strictMonoOn_rpow_Ici_of_exponent_pos hp).injOn hy.1.le hx.le heq)
  have hslope_tendsto :
      Tendsto (fun y ↦ (slope f a (g y))⁻¹) (𝓝[≠] x) (𝓝 (p⁻¹ * a ^ (p⁻¹ - 1))⁻¹) :=
    (hf_deriv.tendsto_slope.comp hg_tendsto).inv₀ hf_ne
  have hev : (fun y ↦ (slope f a (g y))⁻¹) =ᶠ[𝓝[≠] x] slope g x := by
    have hmem : Ioi (0 : ℝ) ∩ {x}ᶜ ∈ 𝓝[≠] x :=
      Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hx)) self_mem_nhdsWithin
    filter_upwards [hmem] with y hy
    rw [slope_def_field, slope_def_field]
    have hfy : f (g y) = y := Real.rpow_rpow_inv hy.1.le hp.ne'
    have hfa : f a = x := Real.rpow_rpow_inv hx.le hp.ne'
    rw [hfy, hfa, inv_div, div_eq_mul_inv, mul_comm]
  have hval : (p⁻¹ * a ^ (p⁻¹ - 1))⁻¹ = p * x ^ (p - 1) := by
    have hpow : a ^ (p⁻¹ - 1) = x ^ (1 - p) := by
      dsimp [a]
      rw [← Real.rpow_mul hx.le, mul_sub, mul_inv_cancel₀ hp.ne', mul_one]
    rw [hpow, mul_inv, inv_inv, ← Real.rpow_neg hx.le, neg_sub, mul_comm]
  rw [hasDerivAt_iff_tendsto_slope, ← hval]
  exact hslope_tendsto.congr' hev

private lemma hasDerivAt_abs_rpow {p x : ℝ} (hp : 0 < p) (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ |y| ^ p) (p * |x| ^ (p - 1) * Real.sign x) x := by
  rcases hx.lt_or_gt with hx_neg | hx_pos
  · have hpos : 0 < -x := neg_pos.mpr hx_neg
    have hcomp : HasDerivAt (fun y : ℝ ↦ (-y) ^ p) (p * (-x) ^ (p - 1) * (-1)) x := by
      simpa only [Function.comp_def] using
        (hasDerivAt_rpow_of_pos hp hpos).comp x (hasDerivAt_neg x)
    have hev : (fun y : ℝ ↦ (-y) ^ p) =ᶠ[𝓝 x] fun y : ℝ ↦ |y| ^ p := by
      filter_upwards [Iio_mem_nhds hx_neg] with y hy
      rw [abs_of_neg hy]
    have hd : HasDerivAt (fun y : ℝ ↦ |y| ^ p) (p * (-x) ^ (p - 1) * (-1)) x :=
      hcomp.congr_of_eventuallyEq hev.symm
    have hval : p * (-x) ^ (p - 1) * (-1) = p * |x| ^ (p - 1) * Real.sign x := by
      rw [abs_of_neg hx_neg, Real.sign_of_neg hx_neg]
    rwa [hval] at hd
  · have hbase : HasDerivAt (fun y : ℝ ↦ y ^ p) (p * x ^ (p - 1)) x :=
      hasDerivAt_rpow_of_pos hp hx_pos
    have hev : (fun y : ℝ ↦ y ^ p) =ᶠ[𝓝 x] fun y : ℝ ↦ |y| ^ p := by
      filter_upwards [Ioi_mem_nhds hx_pos] with y hy
      rw [abs_of_pos hy]
    have hd : HasDerivAt (fun y : ℝ ↦ |y| ^ p) (p * x ^ (p - 1)) x :=
      hbase.congr_of_eventuallyEq hev.symm
    have hval : p * x ^ (p - 1) = p * |x| ^ (p - 1) * Real.sign x := by
      rw [abs_of_pos hx_pos, Real.sign_of_pos hx_pos, mul_one]
    rwa [hval] at hd

/-- For `p > 0` and `x ≠ 0`, `PaperLib.Dynamics.lyapV p` is differentiable at `x` with derivative
`PaperLib.Dynamics.lyapDerivCoeff p x`. -/
theorem hasDerivAt_lyapV {p : ℝ} (hp : 0 < p) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (lyapV p) (lyapDerivCoeff p x) x := by
  have hd := (hasDerivAt_abs_rpow hp hx).neg.exp.const_sub 1
  have hfun : (fun y : ℝ ↦ 1 - Real.exp ((-fun z ↦ |z| ^ p) y)) = lyapV p :=
    funext fun y ↦ (lyapV_def p y).symm
  rw [hfun] at hd
  refine hd.congr_deriv ?_
  change -(Real.exp (-|x| ^ p) * -(p * |x| ^ (p - 1) * Real.sign x)) = lyapDerivCoeff p x
  rw [lyapDerivCoeff_def]
  ring

/-- Specialization of `PaperLib.Dynamics.hasDerivAt_lyapV` to `p = 1`: for `x ≠ 0`,
`HasDerivAt (lyapV 1) (Real.exp (-|x|) * Real.sign x) x`. -/
theorem hasDerivAt_lyapV_one {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (lyapV 1) (Real.exp (-|x|) * Real.sign x) x :=
  lyapDerivCoeff_one x ▸ hasDerivAt_lyapV zero_lt_one hx

/-- Exact differential cancellation identity for `0 < p` and `x ≠ 0`:
`PaperLib.Dynamics.lyapDerivCoeff p x * PaperLib.Dynamics.phiP p x = 1`. -/
theorem lyapDerivCoeff_mul_phiP {p : ℝ} (hp : 0 < p) {x : ℝ} (hx : x ≠ 0) :
    lyapDerivCoeff p x * phiP p x = 1 := by
  have habs : 0 < |x| := abs_pos.mpr hx
  rw [lyapDerivCoeff_def, phiP_def]
  calc
    (p * Real.exp (-|x| ^ p) * |x| ^ (p - 1) * Real.sign x) *
        ((Real.exp (|x| ^ p) / p) * |x| ^ (1 - p) * Real.sign x)
      = (p / p) * (Real.exp (-|x| ^ p) * Real.exp (|x| ^ p)) *
          (|x| ^ (p - 1) * |x| ^ (1 - p)) * (Real.sign x ^ 2) := by ring
    _ = 1 * 1 * 1 * 1 := by
      rw [div_self hp.ne', ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        ← Real.rpow_add habs, sub_add_sub_cancel', sub_self, Real.rpow_zero,
        sign_sq_of_ne_zero hx]
    _ = 1 := by ring

/-- Exact differential cancellation identity for `p = 1` and `x ≠ 0`:
`PaperLib.Dynamics.lyapDerivCoeff 1 x * PaperLib.Dynamics.phiOne x = 1`. -/
theorem lyapDerivCoeff_one_mul_phiOne {x : ℝ} (hx : x ≠ 0) :
    lyapDerivCoeff 1 x * phiOne x = 1 := by
  rw [lyapDerivCoeff_one, phiOne_def]
  calc
    (Real.exp (-|x|) * Real.sign x) * (Real.exp |x| * Real.sign x)
      = (Real.exp (-|x|) * Real.exp |x|) * (Real.sign x ^ 2) := by ring
    _ = 1 * 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, sign_sq_of_ne_zero hx]
    _ = 1 := one_mul 1

end Properties

/-! ### 3. Scalar Predefined-Time Reaching, Forward Invariance, and Lyapunov Monotonicity -/

section Reaching

private lemma lyapV_sub_le_of_ne_zero_Ioo
    {p Tc t₀ a b : ℝ} (hp : 0 < p) (ht₀a : t₀ ≤ a) (hab : a ≤ b) {x : ℝ → ℝ}
    (hcont : ContinuousOn x (Set.Ici t₀))
    (hderiv : ∀ t > t₀, x t ≠ 0 →
      ∃ dx, HasDerivAt x dx t ∧ lyapDerivCoeff p (x t) * dx ≤ -1 / Tc)
    (hne : ∀ u ∈ Set.Ioo a b, x u ≠ 0) :
    lyapV p (x b) - lyapV p (x a) ≤ -(b - a) / Tc := by
  classical
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp
  let v : ℝ → ℝ := fun t ↦ lyapV p (x t)
  have hv_cont : ContinuousOn v (Set.Icc a b) :=
    (continuous_lyapV hp).comp_continuousOn (hcont.mono fun _ hs ↦ ht₀a.trans hs.1)
  have hv_spec : ∀ t : ℝ, ∃ dv : ℝ, t ∈ Set.Ioo a b → HasDerivAt v dv t ∧ dv ≤ -1 / Tc := by
    intro t
    by_cases ht : t ∈ Set.Ioo a b
    · obtain ⟨dx, hdx, hle⟩ := hderiv t (ht₀a.trans_lt ht.1) (hne t ht)
      exact ⟨lyapDerivCoeff p (x t) * dx,
        fun _ ↦ ⟨(hasDerivAt_lyapV hp (hne t ht)).comp t hdx, hle⟩⟩
    · exact ⟨0, fun h ↦ absurd h ht⟩
  choose dv hdv using hv_spec
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope v dv hab_lt hv_cont fun t ht ↦ (hdv t ht).1
  have hba : 0 < b - a := sub_pos.mpr hab_lt
  have hmul : dv ξ * (b - a) ≤ (-1 / Tc) * (b - a) :=
    mul_le_mul_of_nonneg_right (hdv ξ hξ).2 hba.le
  have hdiv : dv ξ * (b - a) = v b - v a := by
    rw [hslope, div_mul_cancel₀ _ hba.ne']
  have hrhs : (-1 / Tc) * (b - a) = -(b - a) / Tc := by ring
  linarith

/-- Scalar predefined-time reaching, forward invariance of `{0}`, and Lyapunov monotonicity:
if `x : ℝ → ℝ` is continuous on `[t₀, ∞)` and satisfies `lyapDerivCoeff p (x t) * dx ≤ -1 / Tc`
whenever `t > t₀` and `x t ≠ 0` (`p > 0`, `Tc > 0`), then:
1. `{0}` is forward invariant (`x t₁ = 0 → ∀ t ≥ t₁, x t = 0` for `t₁ ≥ t₀`);
2. both `t ↦ lyapV p (x t)` and `t ↦ |x t|` are nonincreasing on `[t₀, ∞)`;
3. `x t = 0` for all `t ≥ t₀ + Tc * lyapV p (x t₀)`;
4. uniformly over all initial values, `x t = 0` for all `t ≥ t₀ + Tc`. -/
theorem predefinedTime_reaching_of_lyapDeriv_le
    {p Tc t₀ : ℝ} (hp : 0 < p) (hTc : 0 < Tc) {x : ℝ → ℝ}
    (hcont : ContinuousOn x (Set.Ici t₀))
    (hderiv : ∀ t > t₀, x t ≠ 0 →
      ∃ dx, HasDerivAt x dx t ∧ lyapDerivCoeff p (x t) * dx ≤ -1 / Tc) :
    (∀ t₁ ≥ t₀, x t₁ = 0 → ∀ t ≥ t₁, x t = 0) ∧
    (∀ t₁ t₂, t₀ ≤ t₁ → t₁ ≤ t₂ →
      lyapV p (x t₂) ≤ lyapV p (x t₁) ∧ |x t₂| ≤ |x t₁|) ∧
    (∀ t ≥ t₀ + Tc * lyapV p (x t₀), x t = 0) ∧
    (∀ t ≥ t₀ + Tc, x t = 0) := by
  have hinv : ∀ t₁ ≥ t₀, x t₁ = 0 → ∀ t ≥ t₁, x t = 0 := by
    intro t₁ ht₁ hxt₁ t₂ ht₁₂
    by_contra hxt₂
    set S : Set ℝ := Set.Icc t₁ t₂ ∩ x ⁻¹' {0}
    have hS_ne : S.Nonempty := ⟨t₁, ⟨le_rfl, ht₁₂⟩, hxt₁⟩
    have hS_bdd : BddAbove S := ⟨t₂, fun _ hu ↦ hu.1.2⟩
    have hcont_Icc : ContinuousOn x (Set.Icc t₁ t₂) :=
      hcont.mono fun _ hu ↦ ht₁.trans hu.1
    have hS_closed : IsClosed S :=
      hcont_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    set s : ℝ := sSup S
    have hs_mem : s ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have hxs : x s = 0 := hs_mem.2
    have hs_lt : s < t₂ := lt_of_le_of_ne hs_mem.1.2 fun h ↦ hxt₂ (h ▸ hxs)
    have hne_Ioo : ∀ u ∈ Set.Ioo s t₂, x u ≠ 0 := by
      intro u hu hxu
      have huS : u ∈ S := ⟨⟨hs_mem.1.1.trans hu.1.le, hu.2.le⟩, hxu⟩
      exact hu.1.not_ge (le_csSup hS_bdd huS)
    have hinc := lyapV_sub_le_of_ne_zero_Ioo hp (ht₁.trans hs_mem.1.1) hs_lt.le
      hcont hderiv hne_Ioo
    have hvs : lyapV p (x s) = 0 := by rw [hxs, lyapV_zero hp.ne']
    have hneg_pos : -(t₂ - s) / Tc < 0 :=
      div_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr hs_lt)) hTc
    have hv_nonneg : 0 ≤ lyapV p (x t₂) := lyapV_nonneg p (x t₂)
    linarith
  have hmono : ∀ t₁ t₂, t₀ ≤ t₁ → t₁ ≤ t₂ →
      lyapV p (x t₂) ≤ lyapV p (x t₁) ∧ |x t₂| ≤ |x t₁| := by
    intro t₁ t₂ ht₁ ht₁₂
    have hv_le : lyapV p (x t₂) ≤ lyapV p (x t₁) := by
      by_cases hzero : ∃ u ∈ Set.Ioo t₁ t₂, x u = 0
      · obtain ⟨u, hu, hxu⟩ := hzero
        have hxt₂ : x t₂ = 0 := hinv u (ht₁.trans hu.1.le) hxu t₂ hu.2.le
        rw [hxt₂, lyapV_zero hp.ne']
        exact lyapV_nonneg p (x t₁)
      · push Not at hzero
        have hinc := lyapV_sub_le_of_ne_zero_Ioo hp ht₁ ht₁₂ hcont hderiv hzero
        have hnonpos : -(t₂ - t₁) / Tc ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr ht₁₂)) hTc.le
        linarith
    exact ⟨hv_le, abs_le_abs_of_lyapV_le hp hv_le⟩
  have hreach_sharp : ∀ t ≥ t₀ + Tc * lyapV p (x t₀), x t = 0 := by
    set tStar : ℝ := t₀ + Tc * lyapV p (x t₀)
    have htStar_ge : t₀ ≤ tStar := by
      have hprod : 0 ≤ Tc * lyapV p (x t₀) := mul_nonneg hTc.le (lyapV_nonneg p (x t₀))
      linarith
    have hxtStar : x tStar = 0 := by
      by_contra hne_tStar
      have hne_Ioo : ∀ u ∈ Set.Ioo t₀ tStar, x u ≠ 0 :=
        fun u hu hxu ↦ hne_tStar (hinv u hu.1.le hxu tStar hu.2.le)
      have hinc := lyapV_sub_le_of_ne_zero_Ioo hp le_rfl htStar_ge hcont hderiv hne_Ioo
      have hsub : -(tStar - t₀) / Tc = -lyapV p (x t₀) := by
        dsimp [tStar]
        field_simp [hTc.ne']
        ring
      have hv_pos : 0 < lyapV p (x tStar) := lyapV_pos_of_ne_zero hp hne_tStar
      linarith
    exact hinv tStar htStar_ge hxtStar
  have hreach_unif : ∀ t ≥ t₀ + Tc, x t = 0 := by
    intro t ht
    have hv_lt : lyapV p (x t₀) < 1 := lyapV_lt_one hp (x t₀)
    have hmul_lt : Tc * lyapV p (x t₀) < Tc := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left hv_lt hTc
    exact hreach_sharp t (by linarith)
  exact ⟨hinv, hmono, hreach_sharp, hreach_unif⟩

/-- Specialization of `PaperLib.Dynamics.predefinedTime_reaching_of_lyapDeriv_le` to `p = 1`. -/
theorem predefinedTime_reaching_of_lyapDeriv_one_le
    {Tc t₀ : ℝ} (hTc : 0 < Tc) {x : ℝ → ℝ}
    (hcont : ContinuousOn x (Set.Ici t₀))
    (hderiv : ∀ t > t₀, x t ≠ 0 →
      ∃ dx, HasDerivAt x dx t ∧ (Real.exp (-|x t|) * Real.sign (x t)) * dx ≤ -1 / Tc) :
    (∀ t₁ ≥ t₀, x t₁ = 0 → ∀ t ≥ t₁, x t = 0) ∧
    (∀ t₁ t₂, t₀ ≤ t₁ → t₁ ≤ t₂ →
      lyapV 1 (x t₂) ≤ lyapV 1 (x t₁) ∧ |x t₂| ≤ |x t₁|) ∧
    (∀ t ≥ t₀ + Tc * lyapV 1 (x t₀), x t = 0) ∧
    (∀ t ≥ t₀ + Tc, x t = 0) := by
  refine predefinedTime_reaching_of_lyapDeriv_le zero_lt_one hTc hcont fun t ht hnt ↦ ?_
  simpa only [lyapDerivCoeff_one] using hderiv t ht hnt

/-- Global fixed-time stability on `Set.univ` relative to `{0}` with settling time `Tc` from
the Lyapunov differential inequality `lyapDerivCoeff p x * f t x ≤ -1 / Tc` (`x ≠ 0`). -/
theorem isGloballyFixedTimeStableOn_of_lyapDeriv_le
    {f : ℝ → ℝ → ℝ} {p Tc t₀ : ℝ} (hp : 0 < p) (hTc : 0 < Tc)
    (hderiv : ∀ t > t₀, ∀ x ≠ 0, lyapDerivCoeff p x * f t x ≤ -1 / Tc) :
    IsGloballyFixedTimeStableOn f Set.univ {0} t₀ Tc := by
  have htraj : ∀ y : ℝ → ℝ, IsSlidingSolution f {0} t₀ y →
      (∀ t ≥ t₀, |y t| ≤ |y t₀|) ∧ (∀ t ≥ t₀ + Tc, y t = 0) := by
    intro y hy
    have hreach := predefinedTime_reaching_of_lyapDeriv_le hp hTc hy.continuousOn
      fun t ht hnt ↦ ⟨f t (y t), hy.hasDerivAt ht hnt, hderiv t ht (y t) hnt⟩
    exact ⟨fun t ht ↦ (hreach.2.1 t₀ t le_rfl ht).2, hreach.2.2.2⟩
  have hLyap : IsLocallyLyapunovStable f {0} t₀ := by
    refine ⟨⟨0, rfl⟩, fun ε hε ↦ ?_⟩
    refine ⟨ε, hε, fun y hy hy0 t ht ↦ ?_⟩
    rw [Metric.infDist_singleton, Real.dist_eq, sub_zero] at hy0 ⊢
    exact ((htraj y hy).1 t ht).trans_lt hy0
  refine ⟨hTc, ⟨0, rfl⟩, hLyap, fun y hy _ ↦ ?_⟩
  refine ⟨t₀ + Tc, ⟨by linarith, le_rfl⟩, fun t ht ↦ ?_⟩
  exact (htraj y hy).2 t ht

/-- Local fixed-time stability relative to `{0}` with settling time `Tc` from the Lyapunov
differential inequality `lyapDerivCoeff p x * f t x ≤ -1 / Tc` (`x ≠ 0`). -/
theorem isLocallyFixedTimeStable_of_lyapDeriv_le
    {f : ℝ → ℝ → ℝ} {p Tc t₀ : ℝ} (hp : 0 < p) (hTc : 0 < Tc)
    (hderiv : ∀ t > t₀, ∀ x ≠ 0, lyapDerivCoeff p x * f t x ≤ -1 / Tc) :
    IsLocallyFixedTimeStable f {0} t₀ Tc :=
  (isGloballyFixedTimeStableOn_of_lyapDeriv_le hp hTc hderiv).isLocallyFixedTimeStable_univ

/-- Local finite-time stability relative to `{0}` from the Lyapunov differential inequality
`lyapDerivCoeff p x * f t x ≤ -1 / Tc` (`x ≠ 0`). -/
theorem isLocallyFiniteTimeStable_of_lyapDeriv_le
    {f : ℝ → ℝ → ℝ} {p Tc t₀ : ℝ} (hp : 0 < p) (hTc : 0 < Tc)
    (hderiv : ∀ t > t₀, ∀ x ≠ 0, lyapDerivCoeff p x * f t x ≤ -1 / Tc) :
    IsLocallyFiniteTimeStable f {0} t₀ :=
  isLocallyFiniteTimeStable_of_isLocallyFixedTimeStable
    (isLocallyFixedTimeStable_of_lyapDeriv_le hp hTc hderiv)

end Reaching

/-! ### 4. Predefined-Time Stabilization Under Vanishing and Non-Vanishing Perturbations -/

section Stabilization

private lemma mul_exp_neg_le (u : ℝ) : u * Real.exp (-u) ≤ 1 / Real.exp 1 := by
  have hu : u ≤ Real.exp u / Real.exp 1 := by
    have h := Real.add_one_le_exp (u - 1)
    rw [sub_add_cancel, Real.exp_sub] at h
    exact h
  calc
    u * Real.exp (-u) ≤ (Real.exp u / Real.exp 1) * Real.exp (-u) :=
      mul_le_mul_of_nonneg_right hu (Real.exp_pos (-u)).le
    _ = (Real.exp u * Real.exp (-u)) / Real.exp 1 := by ring
    _ = 1 / Real.exp 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- Pointwise Lyapunov derivative inequality under a linear vanishing perturbation:
if `p > 0`, `β ≥ 0`, `|d| ≤ β * |x|`, `(p / Real.exp 1) * β ≤ k`, and `x ≠ 0`, then
`lyapDerivCoeff p x * (-(1 / Tc + k) * phiP p x + d) ≤ -1 / Tc`. -/
theorem lyapDerivCoeff_mul_vanishing_le
    {p Tc β k x d : ℝ} (hp : 0 < p) (hβ : 0 ≤ β)
    (hd : |d| ≤ β * |x|) (hk : (p / Real.exp 1) * β ≤ k) (hx : x ≠ 0) :
    lyapDerivCoeff p x * (-(1 / Tc + k) * phiP p x + d) ≤ -1 / Tc := by
  have habs : 0 < |x| := abs_pos.mpr hx
  have hcancel : lyapDerivCoeff p x * phiP p x = 1 := lyapDerivCoeff_mul_phiP hp hx
  have hcoeff_nonneg : 0 ≤ p * Real.exp (-|x| ^ p) * |x| ^ (p - 1) := by positivity
  have hsd : Real.sign x * d ≤ β * |x| := (sign_mul_le_abs x d).trans hd
  have hpow : |x| ^ (p - 1) * |x| = |x| ^ p := by
    calc
      |x| ^ (p - 1) * |x| = |x| ^ (p - 1) * |x| ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = |x| ^ ((p - 1) + 1) := (Real.rpow_add habs (p - 1) 1).symm
      _ = |x| ^ p := by rw [sub_add_cancel]
  have hpert : lyapDerivCoeff p x * d ≤ k := by
    calc
      lyapDerivCoeff p x * d
        = (p * Real.exp (-|x| ^ p) * |x| ^ (p - 1)) * (Real.sign x * d) := by
            rw [lyapDerivCoeff_def]
            ring
      _ ≤ (p * Real.exp (-|x| ^ p) * |x| ^ (p - 1)) * (β * |x|) :=
            mul_le_mul_of_nonneg_left hsd hcoeff_nonneg
      _ = (p * β) * (|x| ^ p * Real.exp (-|x| ^ p)) := by
            calc
              (p * Real.exp (-|x| ^ p) * |x| ^ (p - 1)) * (β * |x|)
                = (p * β) * ((|x| ^ (p - 1) * |x|) * Real.exp (-|x| ^ p)) := by ring
              _ = (p * β) * (|x| ^ p * Real.exp (-|x| ^ p)) := by rw [hpow]
      _ ≤ (p * β) * (1 / Real.exp 1) :=
            mul_le_mul_of_nonneg_left (mul_exp_neg_le (|x| ^ p)) (mul_nonneg hp.le hβ)
      _ = (p / Real.exp 1) * β := by ring
      _ ≤ k := hk
  calc
    lyapDerivCoeff p x * (-(1 / Tc + k) * phiP p x + d)
      = -(1 / Tc + k) * (lyapDerivCoeff p x * phiP p x) + lyapDerivCoeff p x * d := by ring
    _ = -1 / Tc - k + lyapDerivCoeff p x * d := by
          rw [hcancel]
          ring
    _ ≤ -1 / Tc - k + k := add_le_add_right hpert _
    _ = -1 / Tc := by ring

/-- Pointwise Lyapunov derivative inequality under a uniformly bounded non-vanishing perturbation
with `p > 0`: if `|d| ≤ δ`, `δ ≤ k`, and `x ≠ 0`, then
`lyapDerivCoeff p x * (-(1 / Tc) * phiP p x - k * Real.sign x + d) ≤ -1 / Tc`. -/
theorem lyapDerivCoeff_mul_nonvanishing_le
    {p Tc δ k x d : ℝ} (hp : 0 < p)
    (hd : |d| ≤ δ) (hk : δ ≤ k) (hx : x ≠ 0) :
    lyapDerivCoeff p x * (-(1 / Tc) * phiP p x - k * Real.sign x + d) ≤ -1 / Tc := by
  have hcancel : lyapDerivCoeff p x * phiP p x = 1 := lyapDerivCoeff_mul_phiP hp hx
  have hcoeff_nonneg : 0 ≤ p * Real.exp (-|x| ^ p) * |x| ^ (p - 1) := by positivity
  have hbracket : -k + Real.sign x * d ≤ 0 := by
    have hsd : Real.sign x * d ≤ k := (sign_mul_le_abs x d).trans (hd.trans hk)
    linarith
  have hpert : (p * Real.exp (-|x| ^ p) * |x| ^ (p - 1)) * (-k + Real.sign x * d) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hcoeff_nonneg hbracket
  calc
    lyapDerivCoeff p x * (-(1 / Tc) * phiP p x - k * Real.sign x + d)
      = -(1 / Tc) * (lyapDerivCoeff p x * phiP p x) +
          (p * Real.exp (-|x| ^ p) * |x| ^ (p - 1)) *
            (-k * Real.sign x ^ 2 + Real.sign x * d) := by
          rw [lyapDerivCoeff_def]
          ring
    _ = -1 / Tc + (p * Real.exp (-|x| ^ p) * |x| ^ (p - 1)) * (-k + Real.sign x * d) := by
          rw [hcancel, sign_sq_of_ne_zero hx]
          ring
    _ ≤ -1 / Tc + 0 := add_le_add_right hpert _
    _ = -1 / Tc := add_zero _

/-- Pointwise Lyapunov derivative inequality under a uniformly bounded non-vanishing perturbation
with `p = 1`: if `|d| ≤ δ`, `δ ≤ k`, and `x ≠ 0`, then
`lyapDerivCoeff 1 x * (-(1 / Tc + k) * phiOne x + d) ≤ -1 / Tc`. -/
theorem lyapDerivCoeff_one_mul_nonvanishing_le
    {Tc δ k x d : ℝ} (hd : |d| ≤ δ) (hk : δ ≤ k) (hx : x ≠ 0) :
    lyapDerivCoeff 1 x * (-(1 / Tc + k) * phiOne x + d) ≤ -1 / Tc := by
  have hcancel : lyapDerivCoeff 1 x * phiOne x = 1 := lyapDerivCoeff_one_mul_phiOne hx
  have hexp_le : Real.exp (-|x|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x))
  have hpert : lyapDerivCoeff 1 x * d ≤ k := by
    calc
      lyapDerivCoeff 1 x * d
        = Real.exp (-|x|) * (Real.sign x * d) := by
            rw [lyapDerivCoeff_one]
            ring
      _ ≤ Real.exp (-|x|) * |d| :=
            mul_le_mul_of_nonneg_left (sign_mul_le_abs x d) (Real.exp_pos _).le
      _ ≤ 1 * |d| := mul_le_mul_of_nonneg_right hexp_le (abs_nonneg d)
      _ = |d| := one_mul _
      _ ≤ k := hd.trans hk
  calc
    lyapDerivCoeff 1 x * (-(1 / Tc + k) * phiOne x + d)
      = -(1 / Tc + k) * (lyapDerivCoeff 1 x * phiOne x) + lyapDerivCoeff 1 x * d := by ring
    _ = -1 / Tc - k + lyapDerivCoeff 1 x * d := by
          rw [hcancel]
          ring
    _ ≤ -1 / Tc - k + k := add_le_add_right hpert _
    _ = -1 / Tc := by ring

/-- Pointwise Lyapunov derivative inequality for the linear-damping vanishing controller variant
`-(1 / Tc) * phiP p x - k * x + d`: if `p > 0`, `|d| ≤ β * |x|`, `β ≤ k`, and `x ≠ 0`, then
`lyapDerivCoeff p x * (-(1 / Tc) * phiP p x - k * x + d) ≤ -1 / Tc`. -/
theorem lyapDerivCoeff_mul_linearDamping_le
    {p Tc β k x d : ℝ} (hp : 0 < p)
    (hd : |d| ≤ β * |x|) (hk : β ≤ k) (hx : x ≠ 0) :
    lyapDerivCoeff p x * (-(1 / Tc) * phiP p x - k * x + d) ≤ -1 / Tc := by
  have hcancel : lyapDerivCoeff p x * phiP p x = 1 := lyapDerivCoeff_mul_phiP hp hx
  have hcoeff_nonneg : 0 ≤ p * Real.exp (-|x| ^ p) * |x| ^ (p - 1) := by positivity
  have hsign_x : Real.sign x * x = |x| := by
    rcases hx.lt_or_gt with h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]
      ring
    · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]
  have hbracket : -k * (Real.sign x * x) + Real.sign x * d ≤ 0 := by
    rw [hsign_x]
    have hsd : Real.sign x * d ≤ β * |x| := (sign_mul_le_abs x d).trans hd
    have hkx : β * |x| ≤ k * |x| := mul_le_mul_of_nonneg_right hk (abs_nonneg x)
    linarith
  have hpert :
      (p * Real.exp (-|x| ^ p) * |x| ^ (p - 1)) * (-k * (Real.sign x * x) + Real.sign x * d) ≤
        0 :=
    mul_nonpos_of_nonneg_of_nonpos hcoeff_nonneg hbracket
  calc
    lyapDerivCoeff p x * (-(1 / Tc) * phiP p x - k * x + d)
      = -(1 / Tc) * (lyapDerivCoeff p x * phiP p x) +
          (p * Real.exp (-|x| ^ p) * |x| ^ (p - 1)) *
            (-k * (Real.sign x * x) + Real.sign x * d) := by
          rw [lyapDerivCoeff_def]
          ring
    _ = -1 / Tc +
          (p * Real.exp (-|x| ^ p) * |x| ^ (p - 1)) *
            (-k * (Real.sign x * x) + Real.sign x * d) := by
          rw [hcancel]
          ring
    _ ≤ -1 / Tc + 0 := add_le_add_right hpert _
    _ = -1 / Tc := add_zero _

/-- Pointwise Lyapunov derivative inequality for the factored non-vanishing controller variant
`-(1 / Tc) * (phiP p x + k * Real.sign x) + d`: if `p > 0`, `Tc > 0`, `|d| ≤ δ`, `δ * Tc ≤ k`,
and `x ≠ 0`, then
`lyapDerivCoeff p x * (-(1 / Tc) * (phiP p x + k * Real.sign x) + d) ≤ -1 / Tc`. -/
theorem lyapDerivCoeff_mul_factoredNonvanishing_le
    {p Tc δ k x d : ℝ} (hp : 0 < p) (hTc : 0 < Tc)
    (hd : |d| ≤ δ) (hk : δ * Tc ≤ k) (hx : x ≠ 0) :
    lyapDerivCoeff p x * (-(1 / Tc) * (phiP p x + k * Real.sign x) + d) ≤ -1 / Tc := by
  have hk_div : δ ≤ k / Tc := (le_div_iff₀ hTc).mpr hk
  have hrewrite : -(1 / Tc) * (phiP p x + k * Real.sign x) + d =
      -(1 / Tc) * phiP p x - (k / Tc) * Real.sign x + d := by ring
  rw [hrewrite]
  exact lyapDerivCoeff_mul_nonvanishing_le hp hd hk_div hx

/-- Continuity of the closed-loop vector field `fun (t, x) ↦ -(1 / Tc + k) * phiP p x + Δ t x`
on `ℝ × ℝ` when `0 < p < 1` and `Δ` is continuous. -/
theorem continuous_vanishingClosedLoop
    {p Tc k : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {Δ : ℝ → ℝ → ℝ}
    (hΔ : Continuous (fun q : ℝ × ℝ ↦ Δ q.1 q.2)) :
    Continuous (fun q : ℝ × ℝ ↦ -(1 / Tc + k) * phiP p q.2 + Δ q.1 q.2) :=
  (continuous_const.mul ((continuous_phiP hp₀ hp₁).comp continuous_snd)).add hΔ

/-- Global fixed-time stability on `ℝ` with settling time `Tc` under a vanishing perturbation
`|Δ t x| ≤ β * |x|` (`p > 0`, `Tc > 0`, `β ≥ 0`, `(p / Real.exp 1) * β ≤ k`). -/
theorem isGloballyFixedTimeStableOn_vanishing
    {p Tc β k t₀ : ℝ} (hp : 0 < p) (hTc : 0 < Tc) (hβ : 0 ≤ β)
    (hk : (p / Real.exp 1) * β ≤ k) {Δ : ℝ → ℝ → ℝ}
    (hΔ : ∀ t > t₀, ∀ x ≠ 0, |Δ t x| ≤ β * |x|) :
    IsGloballyFixedTimeStableOn
      (fun t x ↦ -(1 / Tc + k) * phiP p x + Δ t x) Set.univ {0} t₀ Tc :=
  isGloballyFixedTimeStableOn_of_lyapDeriv_le hp hTc fun t ht x hx ↦
    lyapDerivCoeff_mul_vanishing_le hp hβ (hΔ t ht x hx) hk hx

/-- Global fixed-time stability on `ℝ` with settling time `Tc` under a uniformly bounded
non-vanishing perturbation `|Δ t x| ≤ δ ≤ k` (`p > 0`, `Tc > 0`). -/
theorem isGloballyFixedTimeStableOn_nonvanishing
    {p Tc δ k t₀ : ℝ} (hp : 0 < p) (hTc : 0 < Tc)
    (hk : δ ≤ k) {Δ : ℝ → ℝ → ℝ}
    (hΔ : ∀ t > t₀, ∀ x ≠ 0, |Δ t x| ≤ δ) :
    IsGloballyFixedTimeStableOn
      (fun t x ↦ -(1 / Tc) * phiP p x - k * Real.sign x + Δ t x) Set.univ {0} t₀ Tc :=
  isGloballyFixedTimeStableOn_of_lyapDeriv_le hp hTc fun t ht x hx ↦
    lyapDerivCoeff_mul_nonvanishing_le hp (hΔ t ht x hx) hk hx

/-- Global fixed-time stability on `ℝ` with settling time `Tc` for the single-term sliding-mode
controller `-(1 / Tc + k) * phiOne x + Δ t x` under `|Δ t x| ≤ δ ≤ k` (`Tc > 0`). -/
theorem isGloballyFixedTimeStableOn_nonvanishing_one
    {Tc δ k t₀ : ℝ} (hTc : 0 < Tc)
    (hk : δ ≤ k) {Δ : ℝ → ℝ → ℝ}
    (hΔ : ∀ t > t₀, ∀ x ≠ 0, |Δ t x| ≤ δ) :
    IsGloballyFixedTimeStableOn
      (fun t x ↦ -(1 / Tc + k) * phiOne x + Δ t x) Set.univ {0} t₀ Tc :=
  isGloballyFixedTimeStableOn_of_lyapDeriv_le zero_lt_one hTc fun t ht x hx ↦ by
    simpa only [lyapDerivCoeff_one] using
      lyapDerivCoeff_one_mul_nonvanishing_le (hΔ t ht x hx) hk hx

/-- Global fixed-time stability on `ℝ` with settling time `Tc` for the linear-damping vanishing
controller variant `-(1 / Tc) * phiP p x - k * x + Δ t x` (`p > 0`, `Tc > 0`, `β ≤ k`). -/
theorem isGloballyFixedTimeStableOn_linearDamping
    {p Tc β k t₀ : ℝ} (hp : 0 < p) (hTc : 0 < Tc)
    (hk : β ≤ k) {Δ : ℝ → ℝ → ℝ}
    (hΔ : ∀ t > t₀, ∀ x ≠ 0, |Δ t x| ≤ β * |x|) :
    IsGloballyFixedTimeStableOn
      (fun t x ↦ -(1 / Tc) * phiP p x - k * x + Δ t x) Set.univ {0} t₀ Tc :=
  isGloballyFixedTimeStableOn_of_lyapDeriv_le hp hTc fun t ht x hx ↦
    lyapDerivCoeff_mul_linearDamping_le hp (hΔ t ht x hx) hk hx

/-- Global fixed-time stability on `ℝ` with settling time `Tc` for the factored non-vanishing
controller variant `-(1 / Tc) * (phiP p x + k * Real.sign x) + Δ t x`
(`p > 0`, `Tc > 0`, `δ * Tc ≤ k`). -/
theorem isGloballyFixedTimeStableOn_factoredNonvanishing
    {p Tc δ k t₀ : ℝ} (hp : 0 < p) (hTc : 0 < Tc)
    (hk : δ * Tc ≤ k) {Δ : ℝ → ℝ → ℝ}
    (hΔ : ∀ t > t₀, ∀ x ≠ 0, |Δ t x| ≤ δ) :
    IsGloballyFixedTimeStableOn
      (fun t x ↦ -(1 / Tc) * (phiP p x + k * Real.sign x) + Δ t x) Set.univ {0} t₀ Tc :=
  isGloballyFixedTimeStableOn_of_lyapDeriv_le hp hTc fun t ht x hx ↦
    lyapDerivCoeff_mul_factoredNonvanishing_le hp hTc (hΔ t ht x hx) hk hx

/-- Trajectory-wise predefined-time stabilization under a vanishing perturbation: along any
continuous trajectory `x` on `[t₀, ∞)` satisfying `x'(t) = -(1 / Tc + k) * phiP p (x t) + d t`
and `|d t| ≤ β * |x t|` for `t > t₀` with `x t ≠ 0` (`p > 0`, `Tc > 0`, `β ≥ 0`,
`(p / Real.exp 1) * β ≤ k`), one has `|x t| ≤ |x t₀|` for all `t ≥ t₀`, `x t = 0` for all
`t ≥ t₀ + Tc * lyapV p (x t₀)`, and `x t = 0` for all `t ≥ t₀ + Tc`. -/
theorem predefinedTime_stabilization_vanishing_trajectory
    {p Tc β k t₀ : ℝ} (hp : 0 < p) (hTc : 0 < Tc) (hβ : 0 ≤ β)
    (hk : (p / Real.exp 1) * β ≤ k) {x d : ℝ → ℝ}
    (hcont : ContinuousOn x (Set.Ici t₀))
    (hderiv : ∀ t > t₀, x t ≠ 0 → HasDerivAt x (-(1 / Tc + k) * phiP p (x t) + d t) t)
    (hd : ∀ t > t₀, x t ≠ 0 → |d t| ≤ β * |x t|) :
    (∀ t ≥ t₀, |x t| ≤ |x t₀|) ∧
    (∀ t ≥ t₀ + Tc * lyapV p (x t₀), x t = 0) ∧
    (∀ t ≥ t₀ + Tc, x t = 0) := by
  have hreach := predefinedTime_reaching_of_lyapDeriv_le hp hTc hcont fun t ht hxt ↦
    ⟨-(1 / Tc + k) * phiP p (x t) + d t, hderiv t ht hxt,
      lyapDerivCoeff_mul_vanishing_le hp hβ (hd t ht hxt) hk hxt⟩
  exact ⟨fun t ht ↦ (hreach.2.1 t₀ t le_rfl ht).2, hreach.2.2.1, hreach.2.2.2⟩

/-- Classical-solution predefined-time stabilization under a vanishing perturbation: every
classical solution `x` on `[t₀, ∞)` of `x'(t) = -(1 / Tc + k) * phiP p (x t) + Δ t (x t)`
with `|Δ t (x t)| ≤ β * |x t|` satisfies `|x t| ≤ |x t₀|` for all `t ≥ t₀` and `x t = 0` for all
`t ≥ t₀ + Tc`. -/
theorem predefinedTime_stabilization_vanishing_classical
    {p Tc β k t₀ : ℝ} (hp : 0 < p) (hTc : 0 < Tc) (hβ : 0 ≤ β)
    (hk : (p / Real.exp 1) * β ≤ k) {Δ : ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    (hx : IsClassicalSolution (fun t u ↦ -(1 / Tc + k) * phiP p u + Δ t u) t₀ x)
    (hΔ : ∀ t > t₀, x t ≠ 0 → |Δ t (x t)| ≤ β * |x t|) :
    (∀ t ≥ t₀, |x t| ≤ |x t₀|) ∧
    (∀ t ≥ t₀ + Tc * lyapV p (x t₀), x t = 0) ∧
    (∀ t ≥ t₀ + Tc, x t = 0) :=
  predefinedTime_stabilization_vanishing_trajectory hp hTc hβ hk
    hx.continuousOn (fun _ ht _ ↦ hx.hasDerivAt ht) hΔ

/-- Trajectory-wise predefined-time stabilization under a uniformly bounded non-vanishing
perturbation (`p > 0`): along any continuous trajectory `x` on `[t₀, ∞)` satisfying
`x'(t) = -(1 / Tc) * phiP p (x t) - k * Real.sign (x t) + d t` and `|d t| ≤ δ ≤ k` for `t > t₀`
with `x t ≠ 0` (`Tc > 0`), one has `|x t| ≤ |x t₀|` for all `t ≥ t₀`, `x t = 0` for all
`t ≥ t₀ + Tc * lyapV p (x t₀)`, and `x t = 0` for all `t ≥ t₀ + Tc`. -/
theorem predefinedTime_stabilization_nonvanishing_trajectory
    {p Tc δ k t₀ : ℝ} (hp : 0 < p) (hTc : 0 < Tc)
    (hk : δ ≤ k) {x d : ℝ → ℝ}
    (hcont : ContinuousOn x (Set.Ici t₀))
    (hderiv : ∀ t > t₀, x t ≠ 0 →
      HasDerivAt x (-(1 / Tc) * phiP p (x t) - k * Real.sign (x t) + d t) t)
    (hd : ∀ t > t₀, x t ≠ 0 → |d t| ≤ δ) :
    (∀ t ≥ t₀, |x t| ≤ |x t₀|) ∧
    (∀ t ≥ t₀ + Tc * lyapV p (x t₀), x t = 0) ∧
    (∀ t ≥ t₀ + Tc, x t = 0) := by
  have hreach := predefinedTime_reaching_of_lyapDeriv_le hp hTc hcont fun t ht hxt ↦
    ⟨-(1 / Tc) * phiP p (x t) - k * Real.sign (x t) + d t, hderiv t ht hxt,
      lyapDerivCoeff_mul_nonvanishing_le hp (hd t ht hxt) hk hxt⟩
  exact ⟨fun t ht ↦ (hreach.2.1 t₀ t le_rfl ht).2, hreach.2.2.1, hreach.2.2.2⟩

/-- Trajectory-wise predefined-time stabilization under a uniformly bounded non-vanishing
perturbation for `p = 1`: along any continuous trajectory `x` on `[t₀, ∞)` satisfying
`x'(t) = -(1 / Tc + k) * phiOne (x t) + d t` and `|d t| ≤ δ ≤ k` for `t > t₀` with `x t ≠ 0`
(`Tc > 0`), one has `|x t| ≤ |x t₀|` for all `t ≥ t₀`, `x t = 0` for all
`t ≥ t₀ + Tc * lyapV 1 (x t₀)`, and `x t = 0` for all `t ≥ t₀ + Tc`. -/
theorem predefinedTime_stabilization_nonvanishing_one_trajectory
    {Tc δ k t₀ : ℝ} (hTc : 0 < Tc)
    (hk : δ ≤ k) {x d : ℝ → ℝ}
    (hcont : ContinuousOn x (Set.Ici t₀))
    (hderiv : ∀ t > t₀, x t ≠ 0 → HasDerivAt x (-(1 / Tc + k) * phiOne (x t) + d t) t)
    (hd : ∀ t > t₀, x t ≠ 0 → |d t| ≤ δ) :
    (∀ t ≥ t₀, |x t| ≤ |x t₀|) ∧
    (∀ t ≥ t₀ + Tc * lyapV 1 (x t₀), x t = 0) ∧
    (∀ t ≥ t₀ + Tc, x t = 0) := by
  have hreach := predefinedTime_reaching_of_lyapDeriv_one_le hTc hcont fun t ht hxt ↦
    ⟨-(1 / Tc + k) * phiOne (x t) + d t, hderiv t ht hxt, by
      simpa only [lyapDerivCoeff_one] using
        lyapDerivCoeff_one_mul_nonvanishing_le (Tc := Tc) (hd t ht hxt) hk hxt⟩
  exact ⟨fun t ht ↦ (hreach.2.1 t₀ t le_rfl ht).2, hreach.2.2.1, hreach.2.2.2⟩

end Stabilization

/-! ### 5. Non-Vacuity and Exact Reaching-Time Sharpness Witnesses -/

section Witnesses

private lemma abs_inv_one_add_sq_le_one (t : ℝ) : |1 / (1 + t ^ 2)| ≤ 1 := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  rw [abs_of_pos (div_pos zero_lt_one hpos)]
  exact div_le_one_of_le₀ (by linarith [sq_nonneg t]) hpos.le

-- Non-vacuity witness for vanishing-perturbation predefined-time stabilization with
-- `p = 1 / 2`, `β = 1`, `k = 1`, and `Δ t x = x / (1 + t ^ 2)`.
example {Tc t₀ : ℝ} (hTc : 0 < Tc) :
    IsGloballyFixedTimeStableOn
      (fun t x ↦ -(1 / Tc + 1) * phiP (1 / 2) x + x / (1 + t ^ 2)) Set.univ {0} t₀ Tc := by
  have hk : ((1 / 2 : ℝ) / Real.exp 1) * 1 ≤ 1 := by
    have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    rw [mul_one, div_le_one (Real.exp_pos 1)]
    linarith
  refine isGloballyFixedTimeStableOn_vanishing (by norm_num) hTc zero_le_one hk fun t _ x _ ↦ ?_
  rw [div_eq_mul_one_div, abs_mul, mul_comm]
  simpa using mul_le_mul_of_nonneg_right (abs_inv_one_add_sq_le_one t) (abs_nonneg x)

-- Non-vacuity witness for non-vanishing-perturbation predefined-time stabilization with
-- `p = 1 / 2`, `δ = 1`, `k = 1`, and `Δ t x = 1 / (1 + (t + x) ^ 2)`.
example {Tc t₀ : ℝ} (hTc : 0 < Tc) :
    IsGloballyFixedTimeStableOn
      (fun t x ↦ -(1 / Tc) * phiP (1 / 2) x - 1 * Real.sign x + 1 / (1 + (t + x) ^ 2))
      Set.univ {0} t₀ Tc :=
  isGloballyFixedTimeStableOn_nonvanishing (by norm_num) hTc le_rfl
    fun t _ x _ ↦ abs_inv_one_add_sq_le_one (t + x)

-- Non-vacuity witness for single-term `p = 1` sliding-mode predefined-time stabilization with
-- `δ = 1`, `k = 1`, and `Δ t x = 1 / (1 + (t + x) ^ 2)`.
example {Tc t₀ : ℝ} (hTc : 0 < Tc) :
    IsGloballyFixedTimeStableOn
      (fun t x ↦ -(1 / Tc + 1) * phiOne x + 1 / (1 + (t + x) ^ 2))
      Set.univ {0} t₀ Tc :=
  isGloballyFixedTimeStableOn_nonvanishing_one hTc le_rfl
    fun t _ x _ ↦ abs_inv_one_add_sq_le_one (t + x)

/-- Explicit closed-form trajectory `-Real.log (min 1 (Real.exp (-x₀) + (t - t₀) / Tc))` for the
nominal `p = 1` predefined-time system `x'(t) = -(1 / Tc) * phiOne (x t)` starting at `x₀ > 0`
at `t₀`, reaching `0` at the exact hitting time `t₀ + Tc * lyapV 1 x₀`. -/
@[expose] noncomputable def exactReachingTrajectoryOne (Tc t₀ x₀ t : ℝ) : ℝ :=
  -Real.log (min 1 (Real.exp (-x₀) + (t - t₀) / Tc))

/-- Definitional unfolding of `PaperLib.Dynamics.exactReachingTrajectoryOne`. -/
theorem exactReachingTrajectoryOne_def (Tc t₀ x₀ t : ℝ) :
    exactReachingTrajectoryOne Tc t₀ x₀ t =
      -Real.log (min 1 (Real.exp (-x₀) + (t - t₀) / Tc)) :=
  rfl

private lemma exactReaching_arg_pos {Tc : ℝ} (hTc : 0 < Tc) (t₀ x₀ : ℝ) {t : ℝ} (ht : t₀ ≤ t) :
    0 < min 1 (Real.exp (-x₀) + (t - t₀) / Tc) := by
  refine lt_min zero_lt_one ?_
  have hdiv : 0 ≤ (t - t₀) / Tc := div_nonneg (sub_nonneg.mpr ht) hTc.le
  linarith [Real.exp_pos (-x₀)]

private lemma exactReaching_arg_eq_one_iff {Tc : ℝ} (hTc : 0 < Tc) (t₀ : ℝ) {x₀ : ℝ}
    (hx₀ : 0 < x₀) (t : ℝ) :
    1 ≤ Real.exp (-x₀) + (t - t₀) / Tc ↔ t₀ + Tc * lyapV 1 x₀ ≤ t := by
  rw [lyapV_one, abs_of_pos hx₀]
  constructor <;> intro h
  · have h1 : 1 - Real.exp (-x₀) ≤ (t - t₀) / Tc := by linarith
    have h2 : Tc * (1 - Real.exp (-x₀)) ≤ t - t₀ := (le_div_iff₀' hTc).mp h1
    linarith
  · have h1 : Tc * (1 - Real.exp (-x₀)) ≤ t - t₀ := by linarith
    have h2 : 1 - Real.exp (-x₀) ≤ (t - t₀) / Tc := (le_div_iff₀' hTc).mpr h1
    linarith

/-- For `Tc > 0` and `x₀ > 0`, `PaperLib.Dynamics.exactReachingTrajectoryOne Tc t₀ x₀` is a
sliding-mode solution to `x'(t) = -(1 / Tc) * phiOne (x t)` from initial time `t₀`. -/
theorem exactReachingTrajectoryOne_isSlidingSolution
    {Tc : ℝ} (hTc : 0 < Tc) (t₀ : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    IsSlidingSolution (fun (_ : ℝ) (x : ℝ) ↦ -(1 / Tc) * phiOne x) {0} t₀
      (exactReachingTrajectoryOne Tc t₀ x₀) := by
  let tStar : ℝ := t₀ + Tc * lyapV 1 x₀
  let u : ℝ → ℝ := fun t ↦ Real.exp (-x₀) + (t - t₀) / Tc
  have hcont_Ici : ContinuousOn (exactReachingTrajectoryOne Tc t₀ x₀) (Set.Ici t₀) := by
    have hfun : exactReachingTrajectoryOne Tc t₀ x₀ =
        fun t ↦ -Real.log (min 1 (u t)) :=
      funext fun t ↦ exactReachingTrajectoryOne_def Tc t₀ x₀ t
    have hcont_min : Continuous (fun t ↦ min 1 (u t)) :=
      continuous_const.min
        (continuous_const.add ((continuous_id.sub continuous_const).div_const Tc))
    rw [hfun]
    refine ContinuousOn.neg (ContinuousOn.log hcont_min.continuousOn fun t ht ↦ ?_)
    exact (exactReaching_arg_pos hTc t₀ x₀ ht).ne'
  rw [isSlidingSolution_iff]
  refine ⟨hcont_Ici, fun t ht hnt ↦ ?_⟩
  have hne : exactReachingTrajectoryOne Tc t₀ x₀ t ≠ 0 := fun h ↦ hnt h
  have hlt : t < tStar := by
    by_contra! hge
    have hle1 : 1 ≤ u t := (exactReaching_arg_eq_one_iff hTc t₀ hx₀ t).mpr hge
    have hzero : exactReachingTrajectoryOne Tc t₀ x₀ t = 0 := by
      rw [exactReachingTrajectoryOne_def, min_eq_left hle1, Real.log_one, neg_zero]
    exact hne hzero
  have hut_pos : 0 < u t := by
    have hdiv : 0 ≤ (t - t₀) / Tc := div_nonneg (sub_nonneg.mpr ht.le) hTc.le
    dsimp [u]
    linarith [Real.exp_pos (-x₀)]
  have hut_lt : u t < 1 := by
    by_contra! hle1
    have hge : tStar ≤ t := (exactReaching_arg_eq_one_iff hTc t₀ hx₀ t).mp hle1
    linarith
  have hxt_pos : 0 < exactReachingTrajectoryOne Tc t₀ x₀ t := by
    rw [exactReachingTrajectoryOne_def, min_eq_right hut_lt.le, neg_pos]
    exact Real.log_neg hut_pos hut_lt
  have hev : exactReachingTrajectoryOne Tc t₀ x₀ =ᶠ[𝓝 t] fun s ↦ -Real.log (u s) := by
    filter_upwards [eventually_lt_nhds hlt] with s hs
    have hus_lt : u s < 1 := by
      by_contra! hle1
      have hge : tStar ≤ s := (exactReaching_arg_eq_one_iff hTc t₀ hx₀ s).mp hle1
      linarith [mem_Iio.mp hs]
    rw [exactReachingTrajectoryOne_def, min_eq_right hus_lt.le]
  have hu_deriv : HasDerivAt u (1 / Tc) t := by
    have hsub : HasDerivAt (fun s : ℝ ↦ (s - t₀) / Tc) (1 / Tc) t := by
      simpa only [one_div] using ((hasDerivAt_id' t).sub_const t₀).div_const Tc
    simpa only [u, zero_add] using hsub.const_add (Real.exp (-x₀))
  have hlog_deriv : HasDerivAt (fun s ↦ -Real.log (u s)) (-((1 / Tc) / u t)) t :=
    (hu_deriv.log hut_pos.ne').neg
  have hrhs_eq :
      -((1 / Tc) / u t) = -(1 / Tc) * phiOne (exactReachingTrajectoryOne Tc t₀ x₀ t) := by
    rw [phiOne_of_pos hxt_pos, exactReachingTrajectoryOne_def, min_eq_right hut_lt.le,
      Real.exp_neg, Real.exp_log hut_pos]
    ring
  rw [hrhs_eq] at hlog_deriv
  exact hlog_deriv.congr_of_eventuallyEq hev

/-- Exact hitting-time sharpness for `PaperLib.Dynamics.exactReachingTrajectoryOne`: starting at
`x₀ > 0` at `t₀`, the trajectory starts at `x₀`, stays strictly positive on
`[t₀, t₀ + Tc * lyapV 1 x₀)`, and vanishes identically for all `t ≥ t₀ + Tc * lyapV 1 x₀`. -/
theorem exactReachingTrajectoryOne_reaching
    {Tc : ℝ} (hTc : 0 < Tc) (t₀ : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    exactReachingTrajectoryOne Tc t₀ x₀ t₀ = x₀ ∧
    (∀ t ∈ Set.Ico t₀ (t₀ + Tc * lyapV 1 x₀),
      0 < exactReachingTrajectoryOne Tc t₀ x₀ t) ∧
    (∀ t ≥ t₀ + Tc * lyapV 1 x₀, exactReachingTrajectoryOne Tc t₀ x₀ t = 0) := by
  have h0 : exactReachingTrajectoryOne Tc t₀ x₀ t₀ = x₀ := by
    have hexp_lt : Real.exp (-x₀) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx₀)
    rw [exactReachingTrajectoryOne_def, sub_self, zero_div, add_zero, min_eq_right hexp_lt.le,
      Real.log_exp, neg_neg]
  have hpos : ∀ t ∈ Set.Ico t₀ (t₀ + Tc * lyapV 1 x₀),
      0 < exactReachingTrajectoryOne Tc t₀ x₀ t := by
    intro t ht
    have hu_pos : 0 < Real.exp (-x₀) + (t - t₀) / Tc := by
      have hdiv : 0 ≤ (t - t₀) / Tc := div_nonneg (sub_nonneg.mpr ht.1) hTc.le
      linarith [Real.exp_pos (-x₀)]
    have hu_lt : Real.exp (-x₀) + (t - t₀) / Tc < 1 := by
      by_contra! hle1
      have hge := (exactReaching_arg_eq_one_iff hTc t₀ hx₀ t).mp hle1
      linarith [ht.2]
    rw [exactReachingTrajectoryOne_def, min_eq_right hu_lt.le, neg_pos]
    exact Real.log_neg hu_pos hu_lt
  have hzero : ∀ t ≥ t₀ + Tc * lyapV 1 x₀, exactReachingTrajectoryOne Tc t₀ x₀ t = 0 := by
    intro t ht
    have hle1 : 1 ≤ Real.exp (-x₀) + (t - t₀) / Tc :=
      (exactReaching_arg_eq_one_iff hTc t₀ hx₀ t).mpr ht
    rw [exactReachingTrajectoryOne_def, min_eq_left hle1, Real.log_one, neg_zero]
  exact ⟨h0, hpos, hzero⟩

end Witnesses

end PaperLib.Dynamics

end
