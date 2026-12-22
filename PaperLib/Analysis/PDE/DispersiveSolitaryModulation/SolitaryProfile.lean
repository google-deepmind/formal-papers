module

public import PaperLib.Analysis.PDE.DispersiveSolitaryModulation.VirialIdentity

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Integral.Cosh
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Focusing Nonlinear Schrödinger Solitary Waves, Galilean Symmetries, and Stability Slope

Explicit solitary-wave profiles, Galilean–gauge covariance, Pohozaev–Vakhitov–Kolokolov invariants
and variational stability slope, and linearized Schrödinger operators $L_\pm$ (zero modes, secular
Jordan modes, Weinstein slope pairing, and ground-state eigenmode) for the focusing cubic NLS
equation $i\,\partial_t u + \partial_x^2 u + 2\,|u|^2 u = 0$.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.PDE.nlsStandingProfile`: explicit focusing cubic NLS standing solitary-wave profile
  $Q_\omega(x) = \sqrt{\omega}\,(\cosh(\sqrt{\omega}\,x))^{-1}$ for $\omega > 0$ (`0` for
  $\omega \le 0$).
- `PaperLib.PDE.nlsGalileanBoost`: four-parameter Galilean–gauge transformation on space-time fields
  `ℝ → ℝ → ℂ`.
- `PaperLib.PDE.nlsTravelingSoliton`: exact traveling cubic NLS solitary wave
  $\Psi_{\omega, v, x_0, \gamma_0}$.
- `PaperLib.PDE.nlsLinPlusOp`, `PaperLib.PDE.nlsLinMinusOp`: linearized even and odd Schrödinger
  operators $L_{+, \omega}$ and $L_{-, \omega}$ around $Q_\omega$.
- `PaperLib.PDE.nlsFreqMode`, `PaperLib.PDE.nlsGalileanMode`: secular frequency and Galilean
  generalized zero modes $\eta_\omega = \partial_\omega Q_\omega$ and
  $\zeta_\omega = \frac{1}{2} x Q_\omega$.
- `PaperLib.PDE.nlsGroundEigenmode`: ground-state eigenmode
  $\chi_\omega(x) = \mathrm{sech}^2(\sqrt{\omega}\,x)$ of $L_{+, \omega}$.

## Main results

- `PaperLib.PDE.contDiff_nlsStandingProfile`, `PaperLib.PDE.deriv_sq_nlsStandingProfile`,
  `PaperLib.PDE.stationary_ode_nlsStandingProfile`: $C^\infty$ regularity, pointwise Pohozaev first
  integral, and stationary cubic NLS ODE for $Q_\omega$.
- `PaperLib.PDE.isNLSSolution_nlsGalileanBoost`, `PaperLib.PDE.contDiff_nlsTravelingSoliton`,
  `PaperLib.PDE.isNLSSolution_nlsTravelingSoliton`, `PaperLib.PDE.nlsTravelingSoliton_nonconstant`:
  Galilean–gauge covariance and exact smooth non-constant traveling solitary-wave solutions.
- `PaperLib.PDE.integral_nlsStandingProfile_sq`,
  `PaperLib.PDE.integral_nlsStandingProfile_pow_four`,
  `PaperLib.PDE.integral_deriv_nlsStandingProfile_sq`, `PaperLib.PDE.nlsEnergy_nlsStandingProfile`,
  `PaperLib.PDE.nlsEnergy_nlsStandingProfile_neg`: exact $L^2$ charge, quartic potential, kinetic
  integral, and negative cubic NLS Hamiltonian energy.
- `PaperLib.PDE.hasDerivAt_charge_nlsStandingProfile`,
  `PaperLib.PDE.hasDerivAt_nlsEnergy_nlsStandingProfile`: Vakhitov–Kolokolov charge slope
  $\partial_\omega \int Q_\omega^2 > 0$ and Hamiltonian variational slope identity.
- `PaperLib.PDE.nlsLinMinusOp_nlsStandingProfile`,
  `PaperLib.PDE.nlsLinPlusOp_deriv_nlsStandingProfile`: gauge and translation zero modes of $L_-$
  and $L_+$.
- `PaperLib.PDE.hasDerivAt_nlsStandingProfile_freq`, `PaperLib.PDE.nlsLinPlusOp_nlsFreqMode`,
  `PaperLib.PDE.nlsLinMinusOp_nlsGalileanMode`: frequency derivative and secular Jordan relations.
- `PaperLib.PDE.weinstein_slope_nlsFreqMode`, `PaperLib.PDE.nlsLinPlusOp_nlsStandingProfile`,
  `PaperLib.PDE.integral_nlsLinPlusOp_nlsStandingProfile`,
  `PaperLib.PDE.nlsLinPlusOp_nlsGroundEigenmode`: Weinstein slope pairing, negative quadratic-form
  direction along $Q_\omega$, and exact ground-state eigenvalue $-3\omega$.

## References

* T. Cazenave, *Semilinear Schrödinger Equations* (2003), American Mathematical Society,
  doi:10.1090/cln/010.
* C. Sulem and P.-L. Sulem, *The Nonlinear Schrödinger Equation: Self-Focusing and Wave Collapse*
  (2004), Springer, doi:10.1007/b98958.
* G. Fibich, *The Nonlinear Schrödinger Equation* (2015), Springer, doi:10.1007/978-3-319-12748-4.
* M. I. Weinstein, *Modulational stability of ground states of nonlinear Schrödinger equations*
  (1985), SIAM Journal on Mathematical Analysis 16(3), 472–491, doi:10.1137/0516034.
* M. I. Weinstein, *Lyapunov stability of ground states of nonlinear dispersive evolution equations*
  (1986), Communications on Pure and Applied Mathematics 39(1), 51–67, doi:10.1002/cpa.3160390103.
* M. Grillakis, J. Shatah, and W. Strauss, *Stability theory of solitary waves in the presence of
  symmetry, I* (1987), Journal of Functional Analysis 74(1), 160–197,
  doi:10.1016/0022-1236(87)90044-9.
* N. G. Vakhitov and A. A. Kolokolov, *Stationary solutions of the wave equation in a medium with
  nonlinearity saturation* (1973), Radiophysics and Quantum Electronics 16(7), 783–789,
  doi:10.1007/bf01031343.
* T. Cazenave and P. L. Lions, *Orbital stability of standing waves for some nonlinear Schrödinger
  equations* (1982), Communications in Mathematical Physics 85(4), 549–561,
  doi:10.1007/bf01403504.
* Supriya Chatterjee, Pranab Sarkar, Benoy Talukdar, *Travelling-wave solutions and solitons of
  KdV, mKdV and NLS equations*, arXiv:2508.18994 (2025) (source licensed under CC BY 4.0).

## Tags

nonlinear Schrödinger equation, solitary waves, Galilean covariance, Vakhitov–Kolokolov, Weinstein
-/

public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace PaperLib.PDE

open TauCeti (hasDerivAt_comp_prodMk integrable_one_div_cosh_sq integral_one_div_cosh_sq
  integrable_exp_neg_mul_abs)

/-! ### Standing solitary-wave profile, Galilean–gauge action, and traveling soliton -/

/-- Standing profile $Q_\omega(x) = \sqrt{\omega}\,(\cosh(\sqrt{\omega}\,x))^{-1}$ for $\omega > 0$
($0$ for $\omega \le 0$). -/
def nlsStandingProfile (ω x : ℝ) : ℝ :=
  if 0 < ω then Real.sqrt ω * (Real.cosh (Real.sqrt ω * x))⁻¹ else 0

/-- Definitional unfolding of `PaperLib.PDE.nlsStandingProfile`. -/
lemma nlsStandingProfile_def (ω x : ℝ) :
    nlsStandingProfile ω x = if 0 < ω then Real.sqrt ω * (Real.cosh (Real.sqrt ω * x))⁻¹ else 0 :=
  by rfl

/-- Evaluation of `nlsStandingProfile` for $\omega > 0$. -/
lemma nlsStandingProfile_of_pos {ω : ℝ} (hω : 0 < ω) (x : ℝ) :
    nlsStandingProfile ω x = Real.sqrt ω * (Real.cosh (Real.sqrt ω * x))⁻¹ := by
  simp [nlsStandingProfile_def, hω]

/-- Vanishing of `nlsStandingProfile` for $\omega \le 0$. -/
@[simp, grind =] lemma nlsStandingProfile_of_nonpos {ω : ℝ} (hω : ω ≤ 0) (x : ℝ) :
    nlsStandingProfile ω x = 0 := by simp [nlsStandingProfile_def, not_lt.mpr hω]

/-- Vanishing of `PaperLib.PDE.nlsStandingProfile` at zero frequency `ω = 0`. -/
lemma nlsStandingProfile_zero_freq (x : ℝ) : nlsStandingProfile 0 x = 0 := by simp

/-- Peak amplitude `nlsStandingProfile ω 0 = Real.sqrt ω` for `0 < ω`. -/
@[simp] lemma nlsStandingProfile_zero_arg {ω : ℝ} (hω : 0 < ω) :
    nlsStandingProfile ω 0 = Real.sqrt ω := by simp [nlsStandingProfile_of_pos hω]

/-- Spatial evenness `nlsStandingProfile ω (-x) = nlsStandingProfile ω x`. -/
@[simp] lemma nlsStandingProfile_even (ω x : ℝ) :
    nlsStandingProfile ω (-x) = nlsStandingProfile ω x := by
  by_cases hω : 0 < ω
  · simp [nlsStandingProfile_of_pos hω, Real.cosh_neg]
  · simp [nlsStandingProfile_of_nonpos (not_lt.mp hω)]

/-- Pointwise nonnegativity `0 ≤ nlsStandingProfile ω x` for all `ω, x : ℝ`. -/
lemma nlsStandingProfile_nonneg (ω x : ℝ) : 0 ≤ nlsStandingProfile ω x := by
  by_cases hω : 0 < ω
  · rw [nlsStandingProfile_of_pos hω]
    exact mul_nonneg (Real.sqrt_nonneg ω) (inv_nonneg.mpr (Real.cosh_pos _).le)
  · simp [nlsStandingProfile_of_nonpos (not_lt.mp hω)]

/-- For $\omega > 0$, $Q_\omega(x) > 0$ at every $x \in \mathbb{R}$. -/
theorem nlsStandingProfile_pos {ω : ℝ} (hω : 0 < ω) (x : ℝ) : 0 < nlsStandingProfile ω x := by
  rw [nlsStandingProfile_of_pos hω]
  exact mul_pos (Real.sqrt_pos.mpr hω) (inv_pos.mpr (Real.cosh_pos _))

/-- Galilean–gauge transform $(\mathcal{G}_{v, \gamma_0} u)(t, x)
= \exp(i (v x - v^2 t + \gamma_0))\,u(t, x - 2 v t)$ on space-time fields. -/
def nlsGalileanBoost (v γ₀ : ℝ) (u : ℝ → ℝ → ℂ) (t x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((v * x - v ^ 2 * t + γ₀ : ℝ) : ℂ)) * u t (x - 2 * v * t)

/-- Definitional unfolding of `PaperLib.PDE.nlsGalileanBoost`. -/
lemma nlsGalileanBoost_def (v γ₀ : ℝ) (u : ℝ → ℝ → ℂ) : nlsGalileanBoost v γ₀ u =
    fun t x ↦ Complex.exp (Complex.I * ((v * x - v ^ 2 * t + γ₀ : ℝ) : ℂ)) * u t (x - 2 * v * t) :=
  by rfl

/-- Pointwise evaluation of `PaperLib.PDE.nlsGalileanBoost`. -/
@[grind =] lemma nlsGalileanBoost_apply (v γ₀ : ℝ) (u : ℝ → ℝ → ℂ) (t x : ℝ) :
    nlsGalileanBoost v γ₀ u t x =
      Complex.exp (Complex.I * ((v * x - v ^ 2 * t + γ₀ : ℝ) : ℂ)) * u t (x - 2 * v * t) := by rfl

/-- Pointwise modulus invariance of `PaperLib.PDE.nlsGalileanBoost`. -/
@[grind =] lemma norm_nlsGalileanBoost (v γ₀ : ℝ) (u : ℝ → ℝ → ℂ) (t x : ℝ) :
    ‖nlsGalileanBoost v γ₀ u t x‖ = ‖u t (x - 2 * v * t)‖ := by
  rw [nlsGalileanBoost_apply, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The trivial Galilean–gauge transform `(v, γ₀) = (0, 0)` acts as the identity. -/
@[simp] lemma nlsGalileanBoost_zero_zero (u : ℝ → ℝ → ℂ) : nlsGalileanBoost 0 0 u = u := by
  ext t x; simp [nlsGalileanBoost_apply]

/-- The Galilean–gauge transform maps the zero field to `0`. -/
@[simp] lemma nlsGalileanBoost_zero_field (v γ₀ : ℝ) : nlsGalileanBoost v γ₀ 0 = 0 := by
  ext t x; simp [nlsGalileanBoost_apply]

/-- Galilean–gauge group law $\mathcal{G}_{v_1, \gamma_1}(\mathcal{G}_{v_2, \gamma_2} u)
= \mathcal{G}_{v_1 + v_2, \gamma_1 + \gamma_2} u$. -/
theorem nlsGalileanBoost_comp (v₁ γ₁ v₂ γ₂ : ℝ) (u : ℝ → ℝ → ℂ) :
    nlsGalileanBoost v₁ γ₁ (nlsGalileanBoost v₂ γ₂ u) =
      nlsGalileanBoost (v₁ + v₂) (γ₁ + γ₂) u := by
  ext t x; simp only [nlsGalileanBoost_apply, ← mul_assoc, ← Complex.exp_add]
  congr 1; · (congr 1; push_cast; ring)
  · (congr 1; ring)

/-- Traveling cubic NLS solitary wave $\Psi_{\omega, v, x_0, \gamma_0}(t, x)
= Q_\omega(x - x_0 - 2 v t)\,\exp(i (v x + (\omega - v^2) t + \gamma_0))$. -/
def nlsTravelingSoliton (ω v x₀ γ₀ t x : ℝ) : ℂ :=
  (nlsStandingProfile ω (x - x₀ - 2 * v * t) : ℂ) *
    Complex.exp (Complex.I * ((v * x + (ω - v ^ 2) * t + γ₀ : ℝ) : ℂ))

/-- Definitional unfolding of `PaperLib.PDE.nlsTravelingSoliton`. -/
lemma nlsTravelingSoliton_def (ω v x₀ γ₀ : ℝ) : nlsTravelingSoliton ω v x₀ γ₀ = fun t x ↦
    (nlsStandingProfile ω (x - x₀ - 2 * v * t) : ℂ) *
      Complex.exp (Complex.I * ((v * x + (ω - v ^ 2) * t + γ₀ : ℝ) : ℂ)) := by rfl

/-- Pointwise evaluation of `PaperLib.PDE.nlsTravelingSoliton`. -/
@[grind =] lemma nlsTravelingSoliton_apply (ω v x₀ γ₀ t x : ℝ) :
    nlsTravelingSoliton ω v x₀ γ₀ t x =
      (nlsStandingProfile ω (x - x₀ - 2 * v * t) : ℂ) *
        Complex.exp (Complex.I * ((v * x + (ω - v ^ 2) * t + γ₀ : ℝ) : ℂ)) := by rfl

/-- Pointwise modulus of `PaperLib.PDE.nlsTravelingSoliton` equals the shifted standing
profile. -/
@[grind =] lemma norm_nlsTravelingSoliton (ω v x₀ γ₀ t x : ℝ) :
    ‖nlsTravelingSoliton ω v x₀ γ₀ t x‖ = nlsStandingProfile ω (x - x₀ - 2 * v * t) := by
  rw [nlsTravelingSoliton_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (nlsStandingProfile_nonneg _ _), mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Vanishing of `PaperLib.PDE.nlsTravelingSoliton` for nonpositive frequency `ω ≤ 0`. -/
@[simp] lemma nlsTravelingSoliton_of_nonpos {ω : ℝ} (hω : ω ≤ 0) (v x₀ γ₀ : ℝ) :
    nlsTravelingSoliton ω v x₀ γ₀ = 0 := by
  ext t x; simp [nlsTravelingSoliton_apply, nlsStandingProfile_of_nonpos hω]

/-- `nlsTravelingSoliton` is the Galilean–gauge boost of the standing solitary wave
$(t, x) \mapsto Q_\omega(x - x_0)\,\exp(i \omega t)$. -/
theorem nlsTravelingSoliton_eq_nlsGalileanBoost (ω v x₀ γ₀ : ℝ) :
    nlsTravelingSoliton ω v x₀ γ₀ =
      nlsGalileanBoost v γ₀ (fun t x ↦
        (nlsStandingProfile ω (x - x₀) : ℂ) * Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))) := by
  ext t x
  simp only [nlsTravelingSoliton_apply, nlsGalileanBoost_apply]
  rw [show x - 2 * v * t - x₀ = x - x₀ - 2 * v * t by ring]
  set q : ℂ := (nlsStandingProfile ω (x - x₀ - 2 * v * t) : ℂ)
  rw [show Complex.exp (Complex.I * ((v * x - v ^ 2 * t + γ₀ : ℝ) : ℂ)) *
        (q * Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))) =
      q * (Complex.exp (Complex.I * ((v * x - v ^ 2 * t + γ₀ : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))) by ring, ← Complex.exp_add]
  congr 2; push_cast; ring

/-! ### Stationary ODE, Galilean covariance, and exact traveling solitary-wave solutions -/

/-- For $\omega > 0$, the standing profile $Q_\omega$ is $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_nlsStandingProfile {ω : ℝ} (hω : 0 < ω) :
    ContDiff ℝ ⊤ (nlsStandingProfile ω) := by
  rw [funext (nlsStandingProfile_of_pos hω)]
  exact contDiff_const.mul ((Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).inv
    fun _ ↦ (Real.cosh_pos _).ne')

/-- Derivative $Q_\omega'(x) = -\omega \tanh(\sqrt{\omega}\,x)\,(\cosh(\sqrt{\omega}\,x))^{-1}$ for
$\omega > 0$. -/
theorem hasDerivAt_nlsStandingProfile {ω : ℝ} (hω : 0 < ω) (x : ℝ) :
    HasDerivAt (nlsStandingProfile ω)
      (-ω * Real.tanh (Real.sqrt ω * x) * (Real.cosh (Real.sqrt ω * x))⁻¹) x := by
  rw [funext (nlsStandingProfile_of_pos hω)]
  set κ := Real.sqrt ω
  have hd := (Real.hasDerivAt_inv_cosh (κ * x)).comp x (hasDerivAt_const_mul κ)
  exact (hd.const_mul κ).congr_deriv
    (by linear_combination -Real.tanh (κ * x) * (Real.cosh (κ * x))⁻¹ * Real.mul_self_sqrt hω.le)

/-- Explicit formula for `deriv (nlsStandingProfile ω) x` when `0 < ω`. -/
lemma deriv_nlsStandingProfile {ω : ℝ} (hω : 0 < ω) (x : ℝ) :
    deriv (nlsStandingProfile ω) x =
      -ω * Real.tanh (Real.sqrt ω * x) * (Real.cosh (Real.sqrt ω * x))⁻¹ :=
  (hasDerivAt_nlsStandingProfile hω x).deriv

/-- **Pointwise Pohozaev first-integral identity**:
$(Q_\omega'(x))^2 = \omega Q_\omega(x)^2 - Q_\omega(x)^4$ for $\omega > 0$. -/
theorem deriv_sq_nlsStandingProfile {ω : ℝ} (hω : 0 < ω) (x : ℝ) :
    deriv (nlsStandingProfile ω) x ^ 2 =
      ω * nlsStandingProfile ω x ^ 2 - nlsStandingProfile ω x ^ 4 := by
  rw [deriv_nlsStandingProfile hω x, nlsStandingProfile_of_pos hω x]
  set κ := Real.sqrt ω
  have ht2 : Real.tanh (κ * x) ^ 2 = 1 - (Real.cosh (κ * x))⁻¹ ^ 2 := by
    have hsq := Real.one_sub_tanh_sq (κ * x)
    rw [one_div, ← inv_pow] at hsq
    linarith
  calc (-ω * Real.tanh (κ * x) * (Real.cosh (κ * x))⁻¹) ^ 2
      = ω ^ 2 * (1 - (Real.cosh (κ * x))⁻¹ ^ 2) * (Real.cosh (κ * x))⁻¹ ^ 2 := by rw [← ht2]; ring
    _ = ω * (κ ^ 2 * (Real.cosh (κ * x))⁻¹ ^ 2) - (κ ^ 2) ^ 2 * (Real.cosh (κ * x))⁻¹ ^ 4 := by
          rw [Real.sq_sqrt hω.le]; ring
    _ = ω * (κ * (Real.cosh (κ * x))⁻¹) ^ 2 - (κ * (Real.cosh (κ * x))⁻¹) ^ 4 := by ring

/-- Second derivative $Q_\omega''(x) = \omega Q_\omega(x) - 2 Q_\omega(x)^3$ for $\omega > 0$. -/
theorem hasDerivAt_deriv_nlsStandingProfile {ω : ℝ} (hω : 0 < ω) (x : ℝ) :
    HasDerivAt (deriv (nlsStandingProfile ω))
      (ω * nlsStandingProfile ω x - 2 * nlsStandingProfile ω x ^ 3) x := by
  rw [funext (deriv_nlsStandingProfile hω)]
  set κ := Real.sqrt ω
  have ht : HasDerivAt (fun y ↦ Real.tanh (κ * y)) ((1 / Real.cosh (κ * x) ^ 2) * κ) x :=
    (Real.hasDerivAt_tanh (κ * x)).comp x (hasDerivAt_const_mul κ)
  have hs : HasDerivAt (fun y ↦ (Real.cosh (κ * y))⁻¹)
      ((-Real.tanh (κ * x) * (Real.cosh (κ * x))⁻¹) * κ) x :=
    (Real.hasDerivAt_inv_cosh (κ * x)).comp x (hasDerivAt_const_mul κ)
  refine ((ht.const_mul (-ω)).mul hs).congr_deriv ?_
  rw [nlsStandingProfile_of_pos hω]
  have hsq := Real.one_sub_tanh_sq (κ * x)
  rw [one_div, ← inv_pow] at hsq ⊢
  change (-ω * ((Real.cosh (κ * x))⁻¹ ^ 2 * κ)) * (Real.cosh (κ * x))⁻¹ +
      (-ω * Real.tanh (κ * x)) * ((-Real.tanh (κ * x) * (Real.cosh (κ * x))⁻¹) * κ) =
    ω * (κ * (Real.cosh (κ * x))⁻¹) - 2 * (κ * (Real.cosh (κ * x))⁻¹) ^ 3
  linear_combination -ω * κ * (Real.cosh (κ * x))⁻¹ * hsq +
    2 * κ * (Real.cosh (κ * x))⁻¹ ^ 3 * Real.sq_sqrt hω.le

/-- Second spatial derivative formula for `nlsStandingProfile` when $\omega > 0$. -/
lemma iteratedDeriv_two_nlsStandingProfile {ω : ℝ} (hω : 0 < ω) (x : ℝ) :
    iteratedDeriv 2 (nlsStandingProfile ω) x =
      ω * nlsStandingProfile ω x - 2 * nlsStandingProfile ω x ^ 3 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hasDerivAt_deriv_nlsStandingProfile hω x).deriv

/-- **Stationary cubic NLS solitary-wave ODE**:
$-Q_\omega''(x) + \omega Q_\omega(x) - 2 Q_\omega(x)^3 = 0$ for $\omega > 0$. -/
theorem stationary_ode_nlsStandingProfile {ω : ℝ} (hω : 0 < ω) (x : ℝ) :
    -iteratedDeriv 2 (nlsStandingProfile ω) x + ω * nlsStandingProfile ω x -
      2 * nlsStandingProfile ω x ^ 3 = 0 := by
  rw [iteratedDeriv_two_nlsStandingProfile hω x]; ring

private lemma hasDerivAt_cexp_I_phase {θ : ℝ → ℝ} {θ' x : ℝ} (hθ : HasDerivAt θ θ' x) :
    HasDerivAt (fun z ↦ Complex.exp (Complex.I * (θ z : ℂ)))
      (Complex.I * (θ' : ℂ) * Complex.exp (Complex.I * (θ x : ℂ))) x :=
  ((Complex.hasDerivAt_exp _).comp x (hθ.ofReal_comp.const_mul Complex.I)).congr_deriv (by ring)

/-- **Galilean–gauge covariance**: for any $\mu$, $g$, and jointly differentiable classical NLS
solution $u$, `nlsGalileanBoost v γ₀ u` also solves `IsNLSSolution μ g`. -/
theorem isNLSSolution_nlsGalileanBoost {μ : ℝ} {g : ℝ → ℝ} {u : ℝ → ℝ → ℂ}
    (hdiff : Differentiable ℝ (Function.uncurry u))
    (hsol : IsNLSSolution μ g u) (v γ₀ : ℝ) :
    IsNLSSolution μ g (nlsGalileanBoost v γ₀ u) := by
  obtain ⟨_, hsmooth2, hpde⟩ := isNLSSolution_iff.mp hsol
  have hu_diag : ∀ t x, HasDerivAt (fun s ↦ u s (x - 2 * v * s))
      (deriv (fun s ↦ u s (x - 2 * v * t)) t - 2 * (v : ℂ) * deriv (u t) (x - 2 * v * t)) t := by
    intro t x
    set y := x - 2 * v * t
    have hγ : HasDerivAt (fun s : ℝ ↦ x - 2 * v * s) (-2 * v) t :=
      ((hasDerivAt_const t x).sub (hasDerivAt_const_mul (2 * v))).congr_deriv (by ring)
    have hcurve := hasDerivAt_comp_prodMk (F := Function.uncurry u) (hdiff (t, y)) hγ
    have ht_eq : timeFDeriv (Function.uncurry u) t y = deriv (fun s ↦ u s y) t :=
      (hasDerivAt_parameterCurve (hdiff (t, y))).deriv.symm
    have hx_eq : spatialFDeriv (𝕜 := ℝ) (Function.uncurry u) y t (-2 * v) =
        -(2 * (v : ℂ) * deriv (u t) y) := by
      have hsl := ((hsmooth2 t).differentiable (by norm_num) y).hasDerivAt
      have hf := fderiv_timeSlice (hdiff (t, y))
      change fderiv ℝ (u t) y = spatialFDeriv (Function.uncurry u) y t at hf
      rw [← hf, hsl.hasFDerivAt.fderiv]; simp [Complex.real_smul]
    exact hcurve.congr_deriv (by rw [ht_eq, hx_eq]; ring)
  have hdt : ∀ t x, HasDerivAt (fun s ↦ nlsGalileanBoost v γ₀ u s x)
      (Complex.exp (Complex.I * ((v * x - v ^ 2 * t + γ₀ : ℝ) : ℂ)) *
        (-(Complex.I * (v : ℂ) ^ 2 * u t (x - 2 * v * t)) -
          2 * (v : ℂ) * deriv (u t) (x - 2 * v * t) +
          deriv (fun s ↦ u s (x - 2 * v * t)) t)) t := fun t x ↦ by
    have hθ : HasDerivAt (fun s : ℝ ↦ v * x - v ^ 2 * s + γ₀) (-(v ^ 2)) t :=
      (((hasDerivAt_const t (v * x)).sub (hasDerivAt_const_mul (v ^ 2))).add_const
        γ₀).congr_deriv (by ring)
    exact ((hasDerivAt_cexp_I_phase hθ).mul (hu_diag t x)).congr_deriv (by push_cast; ring)
  have hsmooth_boost : ∀ t, ContDiff ℝ 2 (nlsGalileanBoost v γ₀ u t) := fun t ↦ by
    have hlin : ContDiff ℝ 2 (fun x : ℝ ↦ v * x - v ^ 2 * t + γ₀) :=
      ((contDiff_const.mul contDiff_id).sub contDiff_const).add contDiff_const
    exact (Complex.contDiff_exp.comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hlin))).mul
      ((hsmooth2 t).comp (contDiff_id.sub contDiff_const))
  have hexp_x : ∀ t x, HasDerivAt
      (fun z : ℝ ↦ Complex.exp (Complex.I * ((v * z - v ^ 2 * t + γ₀ : ℝ) : ℂ)))
      (Complex.I * (v : ℂ) * Complex.exp (Complex.I * ((v * x - v ^ 2 * t + γ₀ : ℝ) : ℂ))) x :=
    fun t x ↦ hasDerivAt_cexp_I_phase
      (((hasDerivAt_const_mul v).sub_const (v ^ 2 * t)).add_const γ₀)
  have hu1 : ∀ t x, HasDerivAt (fun z : ℝ ↦ u t (z - 2 * v * t)) (deriv (u t) (x - 2 * v * t)) x :=
    fun t x ↦ (((hsmooth2 t).differentiable (by norm_num)
      (x - 2 * v * t)).hasDerivAt).comp_sub_const x (2 * v * t)
  have hdx1 : ∀ t x, HasDerivAt (nlsGalileanBoost v γ₀ u t)
      (Complex.exp (Complex.I * ((v * x - v ^ 2 * t + γ₀ : ℝ) : ℂ)) *
        (Complex.I * (v : ℂ) * u t (x - 2 * v * t) + deriv (u t) (x - 2 * v * t))) x :=
    fun t x ↦ ((hexp_x t x).mul (hu1 t x)).congr_deriv (by ring)
  have hdx2 : ∀ t x, iteratedDeriv 2 (nlsGalileanBoost v γ₀ u t) x =
      Complex.exp (Complex.I * ((v * x - v ^ 2 * t + γ₀ : ℝ) : ℂ)) *
        (-((v : ℂ) ^ 2) * u t (x - 2 * v * t) +
          2 * Complex.I * (v : ℂ) * deriv (u t) (x - 2 * v * t) +
          iteratedDeriv 2 (u t) (x - 2 * v * t)) := fun t x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (nlsGalileanBoost v γ₀ u t) = _ from funext fun z ↦ (hdx1 t z).deriv]
    have hu2_raw : HasDerivAt (deriv (u t)) (iteratedDeriv 2 (u t) (x - 2 * v * t))
        (x - 2 * v * t) := by
      rw [iteratedDeriv_succ, ← iteratedDeriv_one]
      exact ((hsmooth2 t).differentiable_iteratedDeriv 1 (by norm_num) (x - 2 * v * t)).hasDerivAt
    have hcomb : HasDerivAt
        (fun z ↦ Complex.I * (v : ℂ) * u t (z - 2 * v * t) + deriv (u t) (z - 2 * v * t))
        (Complex.I * (v : ℂ) * deriv (u t) (x - 2 * v * t) +
          iteratedDeriv 2 (u t) (x - 2 * v * t)) x :=
      ((hu1 t x).const_mul (Complex.I * (v : ℂ))).add (hu2_raw.comp_sub_const x (2 * v * t))
    refine (((hexp_x t x).mul hcomb).congr_deriv ?_).deriv
    linear_combination Complex.exp (Complex.I * ((v * x - v ^ 2 * t + γ₀ : ℝ) : ℂ)) *
      (v : ℂ) ^ 2 * u t (x - 2 * v * t) * Complex.I_mul_I
  refine isNLSSolution_iff.mpr ⟨fun t x ↦ (hdt t x).differentiableAt, hsmooth_boost, fun t x ↦ ?_⟩
  rw [(hdt t x).deriv, hdx2 t x, norm_nlsGalileanBoost, nlsGalileanBoost_apply]
  linear_combination Complex.exp (Complex.I * ((v * x - v ^ 2 * t + γ₀ : ℝ) : ℂ)) *
      hpde t (x - 2 * v * t) +
    Complex.exp (Complex.I * ((v * x - v ^ 2 * t + γ₀ : ℝ) : ℂ)) *
      (-(v : ℂ) ^ 2 * u t (x - 2 * v * t)) * Complex.I_mul_I

/-- For every $\omega, v, x_0, \gamma_0 \in \mathbb{R}$, the traveling solitary wave
$\Psi_{\omega, v, x_0, \gamma_0}$ is jointly $C^\infty$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_nlsTravelingSoliton (ω v x₀ γ₀ : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (nlsTravelingSoliton ω v x₀ γ₀)) := by
  have hprof : ContDiff ℝ ⊤ (nlsStandingProfile ω) := by
    by_cases hω : 0 < ω
    · exact contDiff_nlsStandingProfile hω
    · rw [funext (nlsStandingProfile_of_nonpos (not_lt.mp hω))]; exact contDiff_const
  have harg : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.2 - x₀ - 2 * v * p.1) :=
    (contDiff_snd.sub contDiff_const).sub (contDiff_const.mul contDiff_fst)
  have hphase : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ v * p.2 + (ω - v ^ 2) * p.1 + γ₀) :=
    ((contDiff_const.mul contDiff_snd).add (contDiff_const.mul contDiff_fst)).add contDiff_const
  exact (Complex.ofRealCLM.contDiff.comp (hprof.comp harg)).mul
    (Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hphase)))

/-- **Exact traveling solitary-wave solution**: for every $\omega, v, x_0, \gamma_0 \in \mathbb{R}$,
`nlsTravelingSoliton ω v x₀ γ₀` solves `IsNLSSolution 2 id`. -/
theorem isNLSSolution_nlsTravelingSoliton (ω v x₀ γ₀ : ℝ) :
    IsNLSSolution 2 id (nlsTravelingSoliton ω v x₀ γ₀) := by
  by_cases hω : 0 < ω
  · rw [nlsTravelingSoliton_eq_nlsGalileanBoost]
    let u₀ : ℝ → ℝ → ℂ := fun t x ↦
      (nlsStandingProfile ω (x - x₀) : ℂ) * Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))
    have hu₀_smooth : ContDiff ℝ ⊤ (Function.uncurry u₀) := by
      have h1 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ nlsStandingProfile ω (p.2 - x₀)) :=
        (contDiff_nlsStandingProfile hω).comp (contDiff_snd.sub contDiff_const)
      have h2 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ ω * p.1) := contDiff_const.mul contDiff_fst
      exact (Complex.ofRealCLM.contDiff.comp h1).mul
        (Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h2)))
    refine isNLSSolution_nlsGalileanBoost (hu₀_smooth.differentiable (by simp)) ?_ v γ₀
    have hdt : ∀ t x, HasDerivAt (fun s ↦ u₀ s x)
        (Complex.I * (ω : ℂ) * (nlsStandingProfile ω (x - x₀) : ℂ) *
          Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))) t := fun t x ↦
      ((hasDerivAt_cexp_I_phase (hasDerivAt_const_mul ω)).const_mul
        (nlsStandingProfile ω (x - x₀) : ℂ)).congr_deriv (by ring)
    have hdx1 : ∀ t x, HasDerivAt (u₀ t)
        (((deriv (nlsStandingProfile ω) (x - x₀) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))) x := fun t x ↦
      ((((hasDerivAt_nlsStandingProfile hω (x - x₀)).differentiableAt.hasDerivAt).comp_sub_const
        x x₀).ofReal_comp).mul_const _
    have hdx2 : ∀ t x, iteratedDeriv 2 (u₀ t) x =
        ((iteratedDeriv 2 (nlsStandingProfile ω) (x - x₀) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) := fun t x ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        show deriv (u₀ t) = _ from funext fun z ↦ (hdx1 t z).deriv,
        iteratedDeriv_two_nlsStandingProfile hω (x - x₀)]
      exact ((((hasDerivAt_deriv_nlsStandingProfile hω (x - x₀)).comp_sub_const
        x x₀).ofReal_comp).mul_const _).deriv
    refine isNLSSolution_iff.mpr ⟨fun t x ↦ (hdt t x).differentiableAt,
      fun t ↦ (hu₀_smooth.of_le le_top).comp ((contDiff_const (c := t)).prodMk contDiff_id),
      fun t x ↦ ?_⟩
    have hnorm : ‖u₀ t x‖ = nlsStandingProfile ω (x - x₀) := by
      simp only [u₀, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (nlsStandingProfile_nonneg _ _), mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [(hdt t x).deriv, hdx2 t x, hnorm]
    dsimp only [u₀, id]
    have hc2 : ((2 * nlsStandingProfile ω (x - x₀) ^ 2 : ℝ) : ℂ) =
        2 * (nlsStandingProfile ω (x - x₀) : ℂ) ^ 2 := by push_cast; rfl
    rw [hc2]
    have hode := congrArg Complex.ofReal (stationary_ode_nlsStandingProfile hω (x - x₀))
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_zero] at hode
    linear_combination -Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * hode +
      (ω : ℂ) * (nlsStandingProfile ω (x - x₀) : ℂ) *
        Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * Complex.I_mul_I
  · rw [nlsTravelingSoliton_of_nonpos (not_lt.mp hω)]
    exact isNLSSolution_zero 2 id

/-- **Spatial and temporal non-constancy of the focusing cubic NLS traveling soliton** for
$\omega > 0$. -/
theorem nlsTravelingSoliton_nonconstant {ω : ℝ} (hω : 0 < ω) (v x₀ γ₀ : ℝ) :
    IsNLSSolution 2 id (nlsTravelingSoliton ω v x₀ γ₀) ∧
      (∀ t : ℝ, ∃ x₁ x₂ : ℝ,
        nlsTravelingSoliton ω v x₀ γ₀ t x₁ ≠ nlsTravelingSoliton ω v x₀ γ₀ t x₂) ∧
      ∃ x t₁ t₂ : ℝ, nlsTravelingSoliton ω v x₀ γ₀ t₁ x ≠ nlsTravelingSoliton ω v x₀ γ₀ t₂ x := by
  have hκ : 0 < Real.sqrt ω := Real.sqrt_pos.mpr hω
  have hcosh1 : (Real.cosh 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_cosh.mpr one_ne_zero)
  refine ⟨isNLSSolution_nlsTravelingSoliton ω v x₀ γ₀, fun t ↦ ?_, ?_⟩
  · refine ⟨x₀ + 2 * v * t, x₀ + 2 * v * t + (Real.sqrt ω)⁻¹, fun heq ↦ ?_⟩
    have hn := congrArg norm heq
    rw [norm_nlsTravelingSoliton, norm_nlsTravelingSoliton,
      show x₀ + 2 * v * t - x₀ - 2 * v * t = 0 by ring,
      show x₀ + 2 * v * t + (Real.sqrt ω)⁻¹ - x₀ - 2 * v * t = (Real.sqrt ω)⁻¹ by ring,
      nlsStandingProfile_zero_arg hω, nlsStandingProfile_of_pos hω, mul_inv_cancel₀ hκ.ne'] at hn
    nlinarith
  · by_cases hv : v = 0
    · subst hv
      refine ⟨x₀, 0, Real.pi / ω, fun heq ↦ ?_⟩
      simp only [nlsTravelingSoliton_apply, mul_zero, zero_mul, zero_add, sub_self,
        nlsStandingProfile_zero_arg hω] at heq
      have hmul : (ω - 0 ^ 2) * (Real.pi / ω) = Real.pi := by
        simpa using mul_div_cancel₀ Real.pi hω.ne'
      rw [hmul, Complex.ofReal_add] at heq
      have hcan := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hκ.ne') heq
      have hdiff : Complex.exp (Complex.I * (γ₀ : ℂ)) *
          (1 - Complex.exp (Complex.I * (Real.pi : ℂ))) = 0 := by
        rw [mul_sub, mul_one, ← Complex.exp_add, ← mul_add, add_comm (γ₀ : ℂ)]
        exact sub_eq_zero.mpr hcan
      rw [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I] at hdiff
      exact (by norm_num : (1 - (-1 : ℂ)) ≠ 0)
        ((mul_eq_zero.mp hdiff).resolve_left (Complex.exp_ne_zero _))
    · refine ⟨x₀, 0, 1 / (2 * v * Real.sqrt ω), fun heq ↦ ?_⟩
      have hn := congrArg norm heq
      rw [norm_nlsTravelingSoliton, norm_nlsTravelingSoliton,
        show x₀ - x₀ - 2 * v * 0 = 0 by ring, nlsStandingProfile_zero_arg hω,
        nlsStandingProfile_of_pos hω,
        show Real.sqrt ω * (x₀ - x₀ - 2 * v * (1 / (2 * v * Real.sqrt ω))) = -1 by
          have hκne : Real.sqrt ω ≠ 0 := hκ.ne'; field_simp [hv, hκne]; ring,
        Real.cosh_neg] at hn
      nlinarith

/-! ### Exact charge, quartic potential, kinetic integral, energy, and Vakhitov–Kolokolov slope -/

private lemma rpow_three_halves_eq {ω : ℝ} (hω : 0 ≤ ω) :
    ω ^ (3 / 2 : ℝ) = ω * Real.sqrt ω := by
  rw [Real.sqrt_eq_rpow]
  rcases eq_or_lt_of_le hω with rfl | hω_pos
  · rw [Real.zero_rpow (by norm_num), zero_mul]
  · nth_rw 2 [← Real.rpow_one ω]
    rw [← Real.rpow_add hω_pos]; congr 1; ring

private lemma nlsStandingProfile_sq_eq {ω : ℝ} (hω : 0 < ω) :
    (fun x : ℝ ↦ nlsStandingProfile ω x ^ 2) =
      fun x ↦ ω * (1 / Real.cosh (Real.sqrt ω * x) ^ 2) := by
  ext x; rw [nlsStandingProfile_of_pos hω, mul_pow, Real.sq_sqrt hω.le, one_div, inv_pow]

/-- Square-integrability of $Q_\omega$ for $\omega > 0$. -/
theorem integrable_nlsStandingProfile_sq {ω : ℝ} (hω : 0 < ω) :
    Integrable (fun x : ℝ ↦ nlsStandingProfile ω x ^ 2) := by
  rw [nlsStandingProfile_sq_eq hω]
  exact (integrable_one_div_cosh_sq.comp_mul_left' (Real.sqrt_pos.mpr hω).ne').const_mul ω

/-- **Exact $L^2$ charge of the cubic NLS standing wave**:
$\int_{\mathbb{R}} Q_\omega(x)^2\,dx = 2 \sqrt{\omega}$ for $\omega > 0$. -/
theorem integral_nlsStandingProfile_sq {ω : ℝ} (hω : 0 < ω) :
    (∫ x : ℝ, nlsStandingProfile ω x ^ 2) = 2 * Real.sqrt ω := by
  have hκ : 0 < Real.sqrt ω := Real.sqrt_pos.mpr hω
  rw [nlsStandingProfile_sq_eq hω, integral_const_mul,
    Measure.integral_comp_mul_left (fun z : ℝ ↦ 1 / Real.cosh z ^ 2) (Real.sqrt ω),
    abs_of_pos (inv_pos.mpr hκ), smul_eq_mul, integral_one_div_cosh_sq,
    show ω * ((Real.sqrt ω)⁻¹ * 2) = 2 * (Real.sqrt ω ^ 2 * (Real.sqrt ω)⁻¹) by
      rw [Real.sq_sqrt hω.le]; ring]
  have hκne : Real.sqrt ω ≠ 0 := hκ.ne'
  field_simp [hκne]

/-- Quartic integrability $Q_\omega^4 \in L^1(\mathbb{R})$ for $\omega > 0$. -/
theorem integrable_nlsStandingProfile_pow_four {ω : ℝ} (hω : 0 < ω) :
    Integrable (fun x : ℝ ↦ nlsStandingProfile ω x ^ 4) := by
  refine ((integrable_nlsStandingProfile_sq hω).const_mul ω).mono'
    ((contDiff_nlsStandingProfile hω).continuous.pow 4).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  have hq_sq_le : nlsStandingProfile ω x ^ 2 ≤ ω := by
    rw [nlsStandingProfile_of_pos hω, mul_pow, Real.sq_sqrt hω.le]
    have hinv : (Real.cosh (Real.sqrt ω * x))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.one_le_cosh _)
    have hsq : (Real.cosh (Real.sqrt ω * x))⁻¹ ^ 2 ≤ 1 := by
      nlinarith [inv_nonneg.mpr (Real.cosh_pos (Real.sqrt ω * x)).le]
    nlinarith
  rw [Real.norm_of_nonneg (by positivity)]
  calc nlsStandingProfile ω x ^ 4
      = nlsStandingProfile ω x ^ 2 * nlsStandingProfile ω x ^ 2 := by ring
    _ ≤ ω * nlsStandingProfile ω x ^ 2 := mul_le_mul_of_nonneg_right hq_sq_le (sq_nonneg _)

/-- **Exact quartic potential integral of the cubic NLS standing wave**:
$\int_{\mathbb{R}} Q_\omega(x)^4\,dx = \frac{4}{3}\,\omega^{3/2}$ for $\omega > 0$. -/
theorem integral_nlsStandingProfile_pow_four {ω : ℝ} (hω : 0 < ω) :
    (∫ x : ℝ, nlsStandingProfile ω x ^ 4) = (4 / 3) * ω ^ (3 / 2 : ℝ) := by
  set κ := Real.sqrt ω
  have hκ : 0 < κ := Real.sqrt_pos.mpr hω
  let P : ℝ → ℝ := fun u ↦ u - u ^ 3 / 3
  have hP : Continuous P := continuous_id.sub ((continuous_pow 3).div_const 3)
  let F : ℝ → ℝ := fun x ↦ (ω * κ) * P (Real.tanh (κ * x))
  have hderiv : ∀ x : ℝ, HasDerivAt F (nlsStandingProfile ω x ^ 4) x := fun x ↦ by
    have ht : HasDerivAt (fun y ↦ Real.tanh (κ * y)) ((1 / Real.cosh (κ * x) ^ 2) * κ) x :=
      (Real.hasDerivAt_tanh (κ * x)).comp x (hasDerivAt_const_mul κ)
    refine ((ht.sub ((ht.pow 3).div_const 3)).const_mul (ω * κ)).congr_deriv ?_
    rw [nlsStandingProfile_of_pos hω]
    have hsq := Real.one_sub_tanh_sq (κ * x)
    rw [one_div, ← inv_pow] at hsq ⊢
    simp only [Nat.cast_ofNat]
    change ω * κ * ((Real.cosh (κ * x))⁻¹ ^ 2 * κ -
        3 * Real.tanh (κ * x) ^ 2 * ((Real.cosh (κ * x))⁻¹ ^ 2 * κ) / 3) =
      (κ * (Real.cosh (κ * x))⁻¹) ^ 4
    rw [show ω = κ ^ 2 from (Real.sq_sqrt hω.le).symm]
    linear_combination κ ^ 4 * (Real.cosh (κ * x))⁻¹ ^ 2 * hsq
  have hbot : Tendsto F atBot (𝓝 (-(2 / 3) * (ω * κ))) := by
    have h := ((hP.tendsto (-1)).comp
      (Real.tendsto_tanh_atBot.comp (tendsto_id.const_mul_atBot hκ))).const_mul (ω * κ)
    rw [show (ω * κ) * P (-1) = -(2 / 3) * (ω * κ) by dsimp only [P]; ring] at h
    exact h
  have htop : Tendsto F atTop (𝓝 ((2 / 3) * (ω * κ))) := by
    have h := ((hP.tendsto 1).comp
      (Real.tendsto_tanh_atTop.comp (tendsto_id.const_mul_atTop hκ))).const_mul (ω * κ)
    rw [show (ω * κ) * P 1 = (2 / 3) * (ω * κ) by dsimp only [P]; ring] at h
    exact h
  rw [integral_of_hasDerivAt_of_tendsto hderiv
      (integrable_nlsStandingProfile_pow_four hω) hbot htop,
    rpow_three_halves_eq hω.le]
  ring

/-- Integrability of $(Q_\omega')^2$ on $\mathbb{R}$ for $\omega > 0$. -/
theorem integrable_deriv_nlsStandingProfile_sq {ω : ℝ} (hω : 0 < ω) :
    Integrable (fun x : ℝ ↦ deriv (nlsStandingProfile ω) x ^ 2) := by
  rw [funext (deriv_sq_nlsStandingProfile hω)]
  exact ((integrable_nlsStandingProfile_sq hω).const_mul ω).sub
    (integrable_nlsStandingProfile_pow_four hω)

/-- **Exact kinetic integral of the cubic NLS standing wave**:
$\int_{\mathbb{R}} (Q_\omega'(x))^2\,dx = \frac{2}{3}\,\omega^{3/2}$ for $\omega > 0$. -/
theorem integral_deriv_nlsStandingProfile_sq {ω : ℝ} (hω : 0 < ω) :
    (∫ x : ℝ, deriv (nlsStandingProfile ω) x ^ 2) = (2 / 3) * ω ^ (3 / 2 : ℝ) := by
  rw [funext (deriv_sq_nlsStandingProfile hω),
    integral_sub ((integrable_nlsStandingProfile_sq hω).const_mul ω)
      (integrable_nlsStandingProfile_pow_four hω),
    integral_const_mul, integral_nlsStandingProfile_sq hω,
    integral_nlsStandingProfile_pow_four hω, rpow_three_halves_eq hω.le]
  ring

/-- **Exact focusing cubic NLS Hamiltonian energy** of $Q_\omega$: both `nlsEnergy` ($\mu = 2$,
$G(s) = s^2 / 2$) and the real integral equal $-\frac{1}{3}\,\omega^{3/2}$ for $\omega > 0$. -/
theorem nlsEnergy_nlsStandingProfile {ω : ℝ} (hω : 0 < ω) :
    nlsEnergy 2 (fun s ↦ s ^ 2 / 2) (fun x ↦ (nlsStandingProfile ω x : ℂ)) =
        -(1 / 3) * ω ^ (3 / 2 : ℝ) ∧
      (1 / 2) * (∫ x : ℝ, deriv (nlsStandingProfile ω) x ^ 2) -
          (1 / 2) * (∫ x : ℝ, nlsStandingProfile ω x ^ 4) =
        -(1 / 3) * ω ^ (3 / 2 : ℝ) := by
  have hreal : (1 / 2) * (∫ x : ℝ, deriv (nlsStandingProfile ω) x ^ 2) -
      (1 / 2) * (∫ x : ℝ, nlsStandingProfile ω x ^ 4) = -(1 / 3) * ω ^ (3 / 2 : ℝ) := by
    rw [integral_deriv_nlsStandingProfile_sq hω, integral_nlsStandingProfile_pow_four hω]; ring
  refine ⟨?_, hreal⟩
  rw [nlsEnergy_def]
  have hd : ∀ x : ℝ, ‖deriv (fun y : ℝ ↦ (nlsStandingProfile ω y : ℂ)) x‖ ^ 2 =
      deriv (nlsStandingProfile ω) x ^ 2 := fun x ↦ by
    have hc_deriv := (hasDerivAt_nlsStandingProfile hω x).differentiableAt.hasDerivAt.ofReal_comp
    rw [hc_deriv.deriv, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hp : (∫ x : ℝ, (‖(nlsStandingProfile ω x : ℂ)‖ ^ 2) ^ 2 / 2) =
      (1 / 2) * ∫ x : ℝ, nlsStandingProfile ω x ^ 4 := by
    have hpt : ∀ x : ℝ, (‖(nlsStandingProfile ω x : ℂ)‖ ^ 2) ^ 2 / 2 =
        (1 / 2) * nlsStandingProfile ω x ^ 4 := fun x ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    simp_rw [hpt]; exact integral_const_mul _ _
  simp_rw [hd]; rw [hp]; linarith

/-- Strict negativity $\mathcal{E}_{\mathrm{NLS}}(Q_\omega) < 0$ for every $\omega > 0$. -/
theorem nlsEnergy_nlsStandingProfile_neg {ω : ℝ} (hω : 0 < ω) :
    nlsEnergy 2 (fun s ↦ s ^ 2 / 2) (fun x ↦ (nlsStandingProfile ω x : ℂ)) < 0 := by
  rw [(nlsEnergy_nlsStandingProfile hω).1]
  linarith [Real.rpow_pos_of_pos hω (3 / 2 : ℝ)]

/-- **Vakhitov–Kolokolov stability slope**: $\omega \mapsto \int Q_\omega^2$ has derivative
$\omega^{-1/2} > 0$ at every $\omega > 0$. -/
theorem hasDerivAt_charge_nlsStandingProfile {ω : ℝ} (hω : 0 < ω) :
    HasDerivAt (fun w ↦ ∫ x : ℝ, nlsStandingProfile w x ^ 2) ((Real.sqrt ω)⁻¹) ω ∧
      0 < (Real.sqrt ω)⁻¹ := by
  have hev : (fun w ↦ ∫ x : ℝ, nlsStandingProfile w x ^ 2) =ᶠ[𝓝 ω] fun w ↦ 2 * Real.sqrt w := by
    filter_upwards [lt_mem_nhds hω] with w hw using integral_nlsStandingProfile_sq hw
  have hd : HasDerivAt (fun w ↦ 2 * Real.sqrt w) ((Real.sqrt ω)⁻¹) ω :=
    ((Real.hasDerivAt_sqrt hω.ne').const_mul 2).congr_deriv
      (by have hne : Real.sqrt ω ≠ 0 := (Real.sqrt_pos.mpr hω).ne'; field_simp [hne])
  exact ⟨hd.congr_of_eventuallyEq hev, inv_pos.mpr (Real.sqrt_pos.mpr hω)⟩

/-- **Hamiltonian variational slope**: $\frac{d}{d\omega} \mathcal{E}_{\mathrm{NLS}}(Q_\omega)
= -\frac{1}{2}\sqrt{\omega} = -\frac{\omega}{2}\,\omega^{-1/2}$ for $\omega > 0$. -/
theorem hasDerivAt_nlsEnergy_nlsStandingProfile {ω : ℝ} (hω : 0 < ω) :
    HasDerivAt
      (fun w ↦ nlsEnergy 2 (fun s ↦ s ^ 2 / 2) (fun x ↦ (nlsStandingProfile w x : ℂ)))
      (-(1 / 2) * Real.sqrt ω) ω ∧
      -(1 / 2) * Real.sqrt ω = -(ω / 2) * (Real.sqrt ω)⁻¹ := by
  have hev : (fun w ↦
      nlsEnergy 2 (fun s ↦ s ^ 2 / 2) (fun x ↦ (nlsStandingProfile w x : ℂ))) =ᶠ[𝓝 ω]
      fun w ↦ -(1 / 3) * w ^ (3 / 2 : ℝ) := by
    filter_upwards [lt_mem_nhds hω] with w hw using (nlsEnergy_nlsStandingProfile hw).1
  have hrpow : HasDerivAt (fun w : ℝ ↦ w ^ (3 / 2 : ℝ)) ((3 / 2 : ℝ) * ω ^ (1 / 2 : ℝ)) ω := by
    simpa [show (3 / 2 : ℝ) - 1 = 1 / 2 by ring] using
      Real.hasDerivAt_rpow_const (p := 3 / 2) (Or.inl hω.ne')
  have hd : HasDerivAt (fun w : ℝ ↦ -(1 / 3) * w ^ (3 / 2 : ℝ)) (-(1 / 2) * Real.sqrt ω) ω :=
    (hrpow.const_mul (-(1 / 3))).congr_deriv (by rw [Real.sqrt_eq_rpow]; ring)
  refine ⟨hd.congr_of_eventuallyEq hev, ?_⟩
  set κ := Real.sqrt ω
  have hω_eq : ω = κ ^ 2 := (Real.sq_sqrt hω.le).symm
  have hκne : κ ≠ 0 := (Real.sqrt_pos.mpr hω).ne'
  rw [hω_eq]; field_simp [hκne]

/-! ### Linearized Schrödinger operators $L_\pm$, Jordan secular relations, and negative mode -/

/-- Even-sector linearized Schrödinger operator
$(L_{+, \omega} f)(x) = -f''(x) + \omega f(x) - 6 Q_\omega(x)^2 f(x)$. -/
def nlsLinPlusOp (ω : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -iteratedDeriv 2 f x + ω * f x - 6 * nlsStandingProfile ω x ^ 2 * f x

/-- Pointwise evaluation of `PaperLib.PDE.nlsLinPlusOp`. -/
@[grind =] lemma nlsLinPlusOp_apply (ω : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    nlsLinPlusOp ω f x = -iteratedDeriv 2 f x + ω * f x - 6 * nlsStandingProfile ω x ^ 2 * f x :=
  by rfl

/-- The even linearized operator `PaperLib.PDE.nlsLinPlusOp` annihilates the zero function. -/
lemma nlsLinPlusOp_zero (ω x : ℝ) : nlsLinPlusOp ω 0 x = 0 := by
  rw [nlsLinPlusOp_apply, iteratedDeriv_succ']; simp

/-- Odd-sector linearized Schrödinger operator
$(L_{-, \omega} f)(x) = -f''(x) + \omega f(x) - 2 Q_\omega(x)^2 f(x)$. -/
def nlsLinMinusOp (ω : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -iteratedDeriv 2 f x + ω * f x - 2 * nlsStandingProfile ω x ^ 2 * f x

/-- Pointwise evaluation of `PaperLib.PDE.nlsLinMinusOp`. -/
@[grind =] lemma nlsLinMinusOp_apply (ω : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    nlsLinMinusOp ω f x = -iteratedDeriv 2 f x + ω * f x - 2 * nlsStandingProfile ω x ^ 2 * f x :=
  by rfl

/-- The odd linearized operator `PaperLib.PDE.nlsLinMinusOp` annihilates the zero function. -/
lemma nlsLinMinusOp_zero (ω x : ℝ) : nlsLinMinusOp ω 0 x = 0 := by
  rw [nlsLinMinusOp_apply, iteratedDeriv_succ']; simp

/-- Secular frequency mode $\eta_\omega(x) = \frac{1}{2 \omega} Q_\omega(x)
+ \frac{x}{2 \omega} Q_\omega'(x)$. -/
def nlsFreqMode (ω x : ℝ) : ℝ :=
  (1 / (2 * ω)) * nlsStandingProfile ω x + (x / (2 * ω)) * deriv (nlsStandingProfile ω) x

/-- Pointwise evaluation of `PaperLib.PDE.nlsFreqMode`. -/
@[grind =] lemma nlsFreqMode_apply (ω x : ℝ) : nlsFreqMode ω x =
    (1 / (2 * ω)) * nlsStandingProfile ω x + (x / (2 * ω)) * deriv (nlsStandingProfile ω) x := by
  rfl

/-- Secular Galilean boost mode $\zeta_\omega(x) = \frac{1}{2} x Q_\omega(x)$. -/
def nlsGalileanMode (ω x : ℝ) : ℝ := (1 / 2) * x * nlsStandingProfile ω x

/-- Pointwise evaluation of `PaperLib.PDE.nlsGalileanMode`. -/
@[grind =] lemma nlsGalileanMode_apply (ω x : ℝ) :
    nlsGalileanMode ω x = (1 / 2) * x * nlsStandingProfile ω x := by rfl

/-- Exact ground-state eigenfunction $\chi_\omega(x) = \mathrm{sech}^2(\sqrt{\omega}\,x)$ of
$L_{+, \omega}$. -/
def nlsGroundEigenmode (ω x : ℝ) : ℝ := (Real.cosh (Real.sqrt ω * x))⁻¹ ^ 2

/-- Pointwise evaluation of `PaperLib.PDE.nlsGroundEigenmode`. -/
@[grind =] lemma nlsGroundEigenmode_apply (ω x : ℝ) :
    nlsGroundEigenmode ω x = (Real.cosh (Real.sqrt ω * x))⁻¹ ^ 2 := by rfl

/-- Strict positivity `0 < nlsGroundEigenmode ω x` everywhere on `ℝ`. -/
lemma nlsGroundEigenmode_pos (ω x : ℝ) : 0 < nlsGroundEigenmode ω x := by
  rw [nlsGroundEigenmode_apply]; positivity

/-- Frequency derivative $\partial_\omega Q_\omega(x) = \eta_\omega(x)$ for $\omega > 0$. -/
theorem hasDerivAt_nlsStandingProfile_freq {ω : ℝ} (hω : 0 < ω) (x : ℝ) :
    HasDerivAt (fun w ↦ nlsStandingProfile w x) (nlsFreqMode ω x) ω := by
  have hev : (fun w ↦ nlsStandingProfile w x) =ᶠ[𝓝 ω]
      fun w ↦ Real.sqrt w * (Real.cosh (Real.sqrt w * x))⁻¹ := by
    filter_upwards [lt_mem_nhds hω] with w hw using nlsStandingProfile_of_pos hw x
  have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt ω)) ω := Real.hasDerivAt_sqrt hω.ne'
  have hsech : HasDerivAt (fun w ↦ (Real.cosh (Real.sqrt w * x))⁻¹)
      (((1 / (2 * Real.sqrt ω)) * x) *
        (-Real.tanh (Real.sqrt ω * x) * (Real.cosh (Real.sqrt ω * x))⁻¹)) ω := by
    simpa only [Function.comp_def, smul_eq_mul] using
      (Real.hasDerivAt_inv_cosh (Real.sqrt ω * x)).scomp ω (hsq.mul_const x)
  refine ((hsq.mul hsech).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [nlsFreqMode_apply, nlsStandingProfile_of_pos hω, deriv_nlsStandingProfile hω x]
  set κ := Real.sqrt ω
  have hω_eq : ω = κ ^ 2 := (Real.sq_sqrt hω.le).symm
  have hκ_ne : κ ≠ 0 := (Real.sqrt_pos.mpr hω).ne'
  rw [hω_eq]; field_simp [hκ_ne]

private lemma hasDerivAt_iteratedDeriv_two_nlsStandingProfile {ω : ℝ} (hω : 0 < ω) (x : ℝ) :
    HasDerivAt (iteratedDeriv 2 (nlsStandingProfile ω))
      (ω * deriv (nlsStandingProfile ω) x -
        6 * nlsStandingProfile ω x ^ 2 * deriv (nlsStandingProfile ω) x) x := by
  rw [funext (iteratedDeriv_two_nlsStandingProfile hω)]
  have hd0 := hasDerivAt_nlsStandingProfile hω x
  exact (((hd0.const_mul ω).sub ((hd0.pow 3).const_mul 2))).congr_deriv
    (by rw [deriv_nlsStandingProfile hω x]; simp only [Nat.cast_ofNat]; ring)

private lemma iteratedDeriv_three_nlsStandingProfile {ω : ℝ} (hω : 0 < ω) (x : ℝ) :
    iteratedDeriv 3 (nlsStandingProfile ω) x = ω * deriv (nlsStandingProfile ω) x -
      6 * nlsStandingProfile ω x ^ 2 * deriv (nlsStandingProfile ω) x := by
  rw [iteratedDeriv_succ]; exact (hasDerivAt_iteratedDeriv_two_nlsStandingProfile hω x).deriv

/-- **Gauge zero mode**: $(L_{-, \omega} Q_\omega)(x) = 0$ for $\omega > 0$. -/
theorem nlsLinMinusOp_nlsStandingProfile {ω : ℝ} (hω : 0 < ω) (x : ℝ) :
    nlsLinMinusOp ω (nlsStandingProfile ω) x = 0 := by
  rw [nlsLinMinusOp_apply]; linear_combination stationary_ode_nlsStandingProfile hω x

/-- **Translation zero mode**: $(L_{+, \omega} Q_\omega')(x) = 0$ for $\omega > 0$. -/
theorem nlsLinPlusOp_deriv_nlsStandingProfile {ω : ℝ} (hω : 0 < ω) (x : ℝ) :
    nlsLinPlusOp ω (deriv (nlsStandingProfile ω)) x = 0 := by
  rw [nlsLinPlusOp_apply, ← iteratedDeriv_succ' (n := 2),
    iteratedDeriv_three_nlsStandingProfile hω x]; ring

private lemma iteratedDeriv_two_const_mul_id_mul {b : ℝ} {g g' g'' : ℝ → ℝ}
    (hg1 : ∀ y, HasDerivAt g (g' y) y) (hg2 : ∀ y, HasDerivAt g' (g'' y) y) (x : ℝ) :
    iteratedDeriv 2 (fun y ↦ b * y * g y) x = 2 * b * g' x + b * x * g'' x := by
  have hd1 : ∀ y, HasDerivAt (fun z ↦ b * z * g z) (b * g y + b * y * g' y) y := fun y ↦
    (hasDerivAt_const_mul b).mul (hg1 y)
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun y ↦ b * y * g y) = _ from funext fun y ↦ (hd1 y).deriv]
  exact ((((hg1 x).const_mul b).add ((hasDerivAt_const_mul b).mul (hg2 x))).congr_deriv
    (by ring)).deriv

/-- **Frequency secular Jordan mode**: $(L_{+, \omega} \eta_\omega)(x) = -Q_\omega(x)$ for
$\omega > 0$. -/
theorem nlsLinPlusOp_nlsFreqMode {ω : ℝ} (hω : 0 < ω) (x : ℝ) :
    nlsLinPlusOp ω (nlsFreqMode ω) x = -nlsStandingProfile ω x := by
  have hQ0 : ∀ y, HasDerivAt (nlsStandingProfile ω) (deriv (nlsStandingProfile ω) y) y :=
    fun y ↦ (hasDerivAt_nlsStandingProfile hω y).congr_deriv (deriv_nlsStandingProfile hω y).symm
  have hQ1 : ∀ y, HasDerivAt (deriv (nlsStandingProfile ω))
      (iteratedDeriv 2 (nlsStandingProfile ω) y) y :=
    fun y ↦ (hasDerivAt_deriv_nlsStandingProfile hω y).congr_deriv
      (iteratedDeriv_two_nlsStandingProfile hω y).symm
  have hQ2 : ∀ y, HasDerivAt (iteratedDeriv 2 (nlsStandingProfile ω))
      (iteratedDeriv 3 (nlsStandingProfile ω) y) y :=
    fun y ↦ (hasDerivAt_iteratedDeriv_two_nlsStandingProfile hω y).congr_deriv
      (iteratedDeriv_three_nlsStandingProfile hω y).symm
  have hd1 : ∀ y, HasDerivAt (nlsFreqMode ω)
      ((1 / ω) * deriv (nlsStandingProfile ω) y +
        (1 / (2 * ω)) * y * iteratedDeriv 2 (nlsStandingProfile ω) y) y := fun y ↦ by
    rw [funext (nlsFreqMode_apply ω)]
    have hy : HasDerivAt (fun z : ℝ ↦ z / (2 * ω)) (1 / (2 * ω)) y :=
      (hasDerivAt_id y : HasDerivAt (fun z : ℝ ↦ z) 1 y).div_const (2 * ω)
    exact (((hQ0 y).const_mul (1 / (2 * ω))).add (hy.mul (hQ1 y))).congr_deriv (by ring)
  have hd2_eta : iteratedDeriv 2 (nlsFreqMode ω) x =
      (3 / (2 * ω)) * iteratedDeriv 2 (nlsStandingProfile ω) x +
        (1 / (2 * ω)) * x * iteratedDeriv 3 (nlsStandingProfile ω) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (nlsFreqMode ω) = _ from funext fun y ↦ (hd1 y).deriv]
    exact ((((hQ1 x).const_mul (1 / ω)).add ((hasDerivAt_const_mul (1 / (2 * ω))).mul
      (hQ2 x))).congr_deriv (by ring)).deriv
  rw [nlsLinPlusOp_apply, hd2_eta, nlsFreqMode_apply, iteratedDeriv_two_nlsStandingProfile hω x,
    iteratedDeriv_three_nlsStandingProfile hω x]
  have hω_ne : ω ≠ 0 := hω.ne'
  field_simp [hω_ne]; ring

/-- **Galilean secular Jordan mode**: $(L_{-, \omega} \zeta_\omega)(x) = -Q_\omega'(x)$ for
$\omega > 0$. -/
theorem nlsLinMinusOp_nlsGalileanMode {ω : ℝ} (hω : 0 < ω) (x : ℝ) :
    nlsLinMinusOp ω (nlsGalileanMode ω) x = -deriv (nlsStandingProfile ω) x := by
  have hd2_zeta : iteratedDeriv 2 (nlsGalileanMode ω) x =
      2 * (1 / 2) * deriv (nlsStandingProfile ω) x +
        (1 / 2) * x * iteratedDeriv 2 (nlsStandingProfile ω) x := by
    rw [funext (nlsGalileanMode_apply ω)]
    exact iteratedDeriv_two_const_mul_id_mul
      (fun y ↦ (hasDerivAt_nlsStandingProfile hω y).congr_deriv
        (deriv_nlsStandingProfile hω y).symm)
      (fun y ↦ (hasDerivAt_deriv_nlsStandingProfile hω y).congr_deriv
        (iteratedDeriv_two_nlsStandingProfile hω y).symm) x
  rw [nlsLinMinusOp_apply, hd2_zeta, nlsGalileanMode_apply,
    iteratedDeriv_two_nlsStandingProfile hω x]
  ring

private lemma tendsto_id_mul_inv_cosh_sq_atTop :
    Tendsto (fun y : ℝ ↦ y * (Real.cosh y)⁻¹ ^ 2) atTop (𝓝 0) := by
  refine squeeze_zero' (eventually_ge_atTop 0 |>.mono fun y hy ↦ by positivity)
    (eventually_ge_atTop 0 |>.mono fun y _ ↦ ?_)
    (by simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_cosh_atTop).const_mul 2)
  have hle : y ≤ 2 * Real.cosh y := by
    rw [Real.cosh_eq]; linarith [Real.add_one_le_exp y, Real.exp_pos (-y)]
  calc y * (Real.cosh y)⁻¹ ^ 2
      ≤ (2 * Real.cosh y) * (Real.cosh y)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    _ = 2 * (Real.cosh y)⁻¹ := by
        have hc : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'; field_simp [hc]

private lemma integrable_and_integral_id_mul_tanh_inv_cosh_sq :
    Integrable (fun y : ℝ ↦ y * Real.tanh y * (Real.cosh y)⁻¹ ^ 2) ∧
      (∫ y : ℝ, y * Real.tanh y * (Real.cosh y)⁻¹ ^ 2) = 1 := by
  have hint : Integrable (fun y : ℝ ↦ y * Real.tanh y * (Real.cosh y)⁻¹ ^ 2) := by
    refine ((integrable_exp_neg_mul_abs one_pos).const_mul 4).mono'
      (((continuous_id.mul Real.continuous_tanh).mul
        ((Real.continuous_cosh.inv₀ fun y ↦ (Real.cosh_pos y).ne').pow 2)).aestronglyMeasurable)
      (.of_forall fun y ↦ ?_)
    have hc : Real.exp |y| / 2 ≤ Real.cosh y := by
      rw [← Real.cosh_abs, Real.cosh_eq]; linarith [Real.exp_pos (-|y|)]
    have hinv_sq : (Real.cosh y)⁻¹ ^ 2 ≤ 4 * Real.exp (-(2 * |y|)) := by
      have hdiv : 1 / Real.cosh y ^ 2 ≤ 1 / (Real.exp |y| / 2) ^ 2 := by gcongr
      rw [one_div, ← inv_pow] at hdiv
      refine hdiv.trans_eq ?_
      rw [show -(2 * |y|) = -(|y| + |y|) by ring, Real.exp_neg, Real.exp_add]
      field_simp; ring
    have htanh : |Real.tanh y| ≤ 1 :=
      abs_le.mpr ⟨(Real.neg_one_lt_tanh y).le, (Real.tanh_lt_one y).le⟩
    have hy_le : |y| ≤ Real.exp |y| := by linarith [Real.add_one_le_exp |y|]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (Real.cosh y)⁻¹)]
    calc |y| * |Real.tanh y| * (Real.cosh y)⁻¹ ^ 2
        ≤ Real.exp |y| * 1 * (4 * Real.exp (-(2 * |y|))) :=
          mul_le_mul (mul_le_mul hy_le htanh (abs_nonneg _) (Real.exp_pos _).le) hinv_sq
            (sq_nonneg _) (by positivity)
      _ = 4 * Real.exp (-(1 * |y|)) := by
          rw [mul_one, show Real.exp |y| * (4 * Real.exp (-(2 * |y|))) =
            4 * (Real.exp |y| * Real.exp (-(2 * |y|))) by ring, ← Real.exp_add]
          congr 2; ring
  let F : ℝ → ℝ := fun z ↦ (1 / 2) * (Real.tanh z - z * (Real.cosh z)⁻¹ ^ 2)
  have hderiv : ∀ y : ℝ, HasDerivAt F (y * Real.tanh y * (Real.cosh y)⁻¹ ^ 2) y := fun y ↦ by
    have hs2 : HasDerivAt (fun z ↦ (Real.cosh z)⁻¹ ^ 2)
        (-2 * Real.tanh y * (Real.cosh y)⁻¹ ^ 2) y :=
      ((Real.hasDerivAt_inv_cosh y).pow 2).congr_deriv (by ring)
    have hid : HasDerivAt (fun z : ℝ ↦ z) 1 y := hasDerivAt_id y
    exact (((Real.hasDerivAt_tanh y).sub (hid.mul hs2)).const_mul (1 / 2)).congr_deriv
      (by rw [one_div (Real.cosh y ^ 2), ← inv_pow]; ring)
  have htop : Tendsto F atTop (𝓝 (1 / 2)) :=
    (show (1 / 2 : ℝ) * (1 - 0) = 1 / 2 by ring) ▸
      ((Real.tendsto_tanh_atTop.sub tendsto_id_mul_inv_cosh_sq_atTop).const_mul (1 / 2))
  have hbot_aux : Tendsto (fun y : ℝ ↦ y * (Real.cosh y)⁻¹ ^ 2) atBot (𝓝 0) := by
    have h : Tendsto (fun y : ℝ ↦ -((-y) * (Real.cosh (-y))⁻¹ ^ 2)) atBot (𝓝 0) := by
      simpa using (tendsto_id_mul_inv_cosh_sq_atTop.comp tendsto_neg_atBot_atTop).neg
    exact h.congr fun y ↦ by simp [Real.cosh_neg]
  have hbot : Tendsto F atBot (𝓝 (-(1 / 2))) :=
    (show (1 / 2 : ℝ) * (-1 - 0) = -(1 / 2) by ring) ▸
      ((Real.tendsto_tanh_atBot.sub hbot_aux).const_mul (1 / 2))
  exact ⟨hint, by rw [integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop]; ring⟩

private lemma integrable_and_integral_id_mul_nlsStandingProfile_deriv {ω : ℝ} (hω : 0 < ω) :
    Integrable (fun x : ℝ ↦ x * nlsStandingProfile ω x * deriv (nlsStandingProfile ω) x) ∧
      (∫ x : ℝ, x * nlsStandingProfile ω x * deriv (nlsStandingProfile ω) x) = -Real.sqrt ω := by
  set κ := Real.sqrt ω
  have hκ : 0 < κ := Real.sqrt_pos.mpr hω
  have heq : (fun x : ℝ ↦ x * nlsStandingProfile ω x * deriv (nlsStandingProfile ω) x) =
      fun x ↦ -ω * ((κ * x) * Real.tanh (κ * x) * (Real.cosh (κ * x))⁻¹ ^ 2) := by
    ext x; rw [nlsStandingProfile_of_pos hω, deriv_nlsStandingProfile hω]; ring
  rw [heq]
  refine ⟨(integrable_and_integral_id_mul_tanh_inv_cosh_sq.1.comp_mul_left' hκ.ne').const_mul
    (-ω), ?_⟩
  rw [integral_const_mul,
    Measure.integral_comp_mul_left (fun y : ℝ ↦ y * Real.tanh y * (Real.cosh y)⁻¹ ^ 2) κ,
    abs_of_pos (inv_pos.mpr hκ), smul_eq_mul, integrable_and_integral_id_mul_tanh_inv_cosh_sq.2,
    show -ω * (κ⁻¹ * 1) = -(κ ^ 2 * κ⁻¹) by rw [Real.sq_sqrt hω.le]; ring]
  have hκne : κ ≠ 0 := hκ.ne'
  field_simp [hκne]

private lemma nlsStandingProfile_mul_nlsFreqMode_eq (ω : ℝ) :
    (fun x : ℝ ↦ nlsStandingProfile ω x * nlsFreqMode ω x) =
      fun x ↦ (1 / (2 * ω)) * nlsStandingProfile ω x ^ 2 +
        (1 / (2 * ω)) * (x * nlsStandingProfile ω x * deriv (nlsStandingProfile ω) x) := by
  ext x; rw [nlsFreqMode_apply]; ring

/-- Integrability of $Q_\omega\,\eta_\omega$ on $\mathbb{R}$ for $\omega > 0$. -/
theorem integrable_nlsStandingProfile_mul_nlsFreqMode {ω : ℝ} (hω : 0 < ω) :
    Integrable (fun x : ℝ ↦ nlsStandingProfile ω x * nlsFreqMode ω x) := by
  rw [nlsStandingProfile_mul_nlsFreqMode_eq ω]
  exact ((integrable_nlsStandingProfile_sq hω).const_mul _).add
    ((integrable_and_integral_id_mul_nlsStandingProfile_deriv hω).1.const_mul _)

/-- Integrability of $(L_{+, \omega} \eta_\omega)\,\eta_\omega$ on $\mathbb{R}$ for $\omega > 0$. -/
theorem integrable_nlsLinPlusOp_nlsFreqMode_mul {ω : ℝ} (hω : 0 < ω) :
    Integrable (fun x : ℝ ↦ nlsLinPlusOp ω (nlsFreqMode ω) x * nlsFreqMode ω x) := by
  rw [show (fun x : ℝ ↦ nlsLinPlusOp ω (nlsFreqMode ω) x * nlsFreqMode ω x) =
      fun x ↦ -(nlsStandingProfile ω x * nlsFreqMode ω x) by
    ext x; rw [nlsLinPlusOp_nlsFreqMode hω x]; ring]
  exact (integrable_nlsStandingProfile_mul_nlsFreqMode hω).neg

/-- **Exact Weinstein inner-product slope**: for $\omega > 0$,
$-\int (L_{+, \omega} \eta_\omega)\,\eta_\omega
= \int Q_\omega\,\eta_\omega = \frac{1}{2\sqrt{\omega}} > 0$. -/
theorem weinstein_slope_nlsFreqMode {ω : ℝ} (hω : 0 < ω) :
    -(∫ x : ℝ, nlsLinPlusOp ω (nlsFreqMode ω) x * nlsFreqMode ω x) =
        (∫ x : ℝ, nlsStandingProfile ω x * nlsFreqMode ω x) ∧
      (∫ x : ℝ, nlsStandingProfile ω x * nlsFreqMode ω x) = 1 / (2 * Real.sqrt ω) ∧
      0 < (∫ x : ℝ, nlsStandingProfile ω x * nlsFreqMode ω x) := by
  have h1 : -(∫ x : ℝ, nlsLinPlusOp ω (nlsFreqMode ω) x * nlsFreqMode ω x) =
      ∫ x : ℝ, nlsStandingProfile ω x * nlsFreqMode ω x := by
    simp_rw [nlsLinPlusOp_nlsFreqMode hω, neg_mul, integral_neg, neg_neg]
  have h2 : (∫ x : ℝ, nlsStandingProfile ω x * nlsFreqMode ω x) = 1 / (2 * Real.sqrt ω) := by
    rw [nlsStandingProfile_mul_nlsFreqMode_eq ω,
      integral_add ((integrable_nlsStandingProfile_sq hω).const_mul _)
        ((integrable_and_integral_id_mul_nlsStandingProfile_deriv hω).1.const_mul _),
      integral_const_mul, integral_const_mul, integral_nlsStandingProfile_sq hω,
      (integrable_and_integral_id_mul_nlsStandingProfile_deriv hω).2]
    set κ := Real.sqrt ω
    have hω_eq : ω = κ ^ 2 := (Real.sq_sqrt hω.le).symm
    have hκne : κ ≠ 0 := (Real.sqrt_pos.mpr hω).ne'
    rw [hω_eq]; field_simp [hκne]; ring
  exact ⟨h1, h2, h2 ▸ div_pos zero_lt_one (mul_pos zero_lt_two (Real.sqrt_pos.mpr hω))⟩

/-- Action of $L_{+, \omega}$ on the standing profile:
$(L_{+, \omega} Q_\omega)(x) = -4 Q_\omega(x)^3$ for $\omega > 0$. -/
theorem nlsLinPlusOp_nlsStandingProfile {ω : ℝ} (hω : 0 < ω) (x : ℝ) :
    nlsLinPlusOp ω (nlsStandingProfile ω) x = -4 * nlsStandingProfile ω x ^ 3 := by
  rw [show nlsLinPlusOp ω (nlsStandingProfile ω) x =
      nlsLinMinusOp ω (nlsStandingProfile ω) x - 4 * nlsStandingProfile ω x ^ 3 by
    rw [nlsLinPlusOp_apply, nlsLinMinusOp_apply]; ring,
    nlsLinMinusOp_nlsStandingProfile hω x, zero_sub, neg_mul]

private lemma nlsLinPlusOp_nlsStandingProfile_mul_eq {ω : ℝ} (hω : 0 < ω) :
    (fun x : ℝ ↦ nlsLinPlusOp ω (nlsStandingProfile ω) x * nlsStandingProfile ω x) =
      fun x ↦ -4 * nlsStandingProfile ω x ^ 4 := by
  ext x; rw [nlsLinPlusOp_nlsStandingProfile hω x]; ring

/-- Integrability of $(L_{+, \omega} Q_\omega)\,Q_\omega$ on $\mathbb{R}$ for $\omega > 0$. -/
theorem integrable_nlsLinPlusOp_nlsStandingProfile_mul {ω : ℝ} (hω : 0 < ω) :
    Integrable (fun x : ℝ ↦ nlsLinPlusOp ω (nlsStandingProfile ω) x * nlsStandingProfile ω x) := by
  rw [nlsLinPlusOp_nlsStandingProfile_mul_eq hω]
  exact (integrable_nlsStandingProfile_pow_four hω).const_mul (-4)

/-- **Negative quadratic-form direction**: $\int (L_{+, \omega} Q_\omega)\,Q_\omega
= -\frac{16}{3}\,\omega^{3/2} < 0$ for $\omega > 0$. -/
theorem integral_nlsLinPlusOp_nlsStandingProfile {ω : ℝ} (hω : 0 < ω) :
    (∫ x : ℝ, nlsLinPlusOp ω (nlsStandingProfile ω) x * nlsStandingProfile ω x) =
      -(16 / 3) * ω ^ (3 / 2 : ℝ) ∧
      (∫ x : ℝ, nlsLinPlusOp ω (nlsStandingProfile ω) x * nlsStandingProfile ω x) < 0 := by
  have hval : (∫ x : ℝ, nlsLinPlusOp ω (nlsStandingProfile ω) x * nlsStandingProfile ω x) =
      -(16 / 3) * ω ^ (3 / 2 : ℝ) := by
    rw [nlsLinPlusOp_nlsStandingProfile_mul_eq hω, integral_const_mul,
      integral_nlsStandingProfile_pow_four hω]; ring
  exact ⟨hval, hval ▸ by linarith [Real.rpow_pos_of_pos hω (3 / 2 : ℝ)]⟩

/-- **Exact ground-state eigenfunction identity**: for $\omega > 0$,
$(L_{+, \omega} \chi_\omega)(x) = -3 \omega\,\chi_\omega(x)$ everywhere on $\mathbb{R}$. -/
theorem nlsLinPlusOp_nlsGroundEigenmode {ω : ℝ} (hω : 0 < ω) (x : ℝ) :
    nlsLinPlusOp ω (nlsGroundEigenmode ω) x = -3 * ω * nlsGroundEigenmode ω x := by
  set κ := Real.sqrt ω
  have h1 : ∀ y, HasDerivAt (nlsGroundEigenmode ω)
      (-2 * κ * Real.tanh (κ * y) * (Real.cosh (κ * y))⁻¹ ^ 2) y := fun y ↦ by
    rw [funext (nlsGroundEigenmode_apply ω)]
    have hs : HasDerivAt (fun z ↦ (Real.cosh (κ * z))⁻¹)
        ((-Real.tanh (κ * y) * (Real.cosh (κ * y))⁻¹) * κ) y :=
      (Real.hasDerivAt_inv_cosh (κ * y)).comp y (hasDerivAt_const_mul κ)
    exact (hs.pow 2).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
  have h2 : HasDerivAt (deriv (nlsGroundEigenmode ω))
      (4 * ω * nlsGroundEigenmode ω x - 6 * nlsStandingProfile ω x ^ 2 * nlsGroundEigenmode ω x)
      x := by
    rw [show deriv (nlsGroundEigenmode ω) = _ from funext fun y ↦ (h1 y).deriv]
    have ht : HasDerivAt (fun z ↦ Real.tanh (κ * z)) ((1 / Real.cosh (κ * x) ^ 2) * κ) x :=
      (Real.hasDerivAt_tanh (κ * x)).comp x (hasDerivAt_const_mul κ)
    have hs2 : HasDerivAt (fun z ↦ (Real.cosh (κ * z))⁻¹ ^ 2)
        (-2 * κ * Real.tanh (κ * x) * (Real.cosh (κ * x))⁻¹ ^ 2) x := h1 x
    refine ((ht.const_mul (-2 * κ)).mul hs2).congr_deriv ?_
    rw [nlsGroundEigenmode_apply, nlsStandingProfile_of_pos hω]
    have hsq := Real.one_sub_tanh_sq (κ * x)
    rw [one_div, ← inv_pow] at hsq ⊢
    change (-2 * κ * ((Real.cosh (κ * x))⁻¹ ^ 2 * κ)) * (Real.cosh (κ * x))⁻¹ ^ 2 +
        (-2 * κ * Real.tanh (κ * x)) * (-2 * κ * Real.tanh (κ * x) * (Real.cosh (κ * x))⁻¹ ^ 2) =
      4 * ω * (Real.cosh (κ * x))⁻¹ ^ 2 -
        6 * (κ * (Real.cosh (κ * x))⁻¹) ^ 2 * (Real.cosh (κ * x))⁻¹ ^ 2
    linear_combination -4 * κ ^ 2 * (Real.cosh (κ * x))⁻¹ ^ 2 * hsq +
      4 * (Real.cosh (κ * x))⁻¹ ^ 2 * Real.sq_sqrt hω.le
  rw [nlsLinPlusOp_apply, iteratedDeriv_succ, iteratedDeriv_one, h2.deriv]
  ring

end PaperLib.PDE

end
