module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# BDF2, Adams–Bashforth (AB2), and Exponential Integrating-Factor (IF-AB2) Integrators

This module develops multistep time-discretization operators for stiff periodic pseudodifferential
and moving-interface equations:
- Second-order backward differentiation formula (BDF2) discrete derivative and modified Helmholtz
  reformulation with parameter $c(\tau) = \sqrt{3/(2\tau)}$.
- Second-order Adams–Bashforth (AB2) explicit step and midpoint extrapolation with quadratic
  polynomial exactness and truncation error identity.
- Trapezoidal exponential integrating-factor Adams–Bashforth (IF-AB2) propagators
  $e_k^{(p)}(\lambda, \tau, L^n, L^{n+1})$ and
  $e_k^{(p)}(\lambda, \tau, L^{n-1}, L^n, L^{n+1})$ with multiplicative semigroup factorization,
  zero-mode reduction, and step-size-unrestricted modal non-amplification
  for the homogeneous (zero residual) update.

These are scalar propagator and algebraic update results, not an A-stability result for the
full IF-AB2 recurrence with an explicit residual. For example, at the zero Fourier mode with
$p > 0$, the integrating factors are $1$. Applying the remaining ordinary AB2 method to
$y' = -y$ with step size $2$ gives $y_{n+1} = -2y_n + y_{n-1}$. Its characteristic polynomial
has a root $-1-\sqrt{2}$ of modulus greater than $1$. This illustrates the distinction
between homogeneous linear damping and stability of the full residual-dependent scheme.

## Main declarations

- `bdf2Derivative`, `bdf2HelmholtzRhs`, `bdf2HelmholtzParam`, `ab2Step`,
  `ab2HalfStepExtrapolation`, `expIntFactorStep`, `expIntFactorTwoStep`, `ifAb2Step`: BDF2, AB2,
  and trapezoidal IF-AB2 time-stepping operators.
- `bdf2_eq_iff_helmholtz`, `bdf2Derivative_quadratic_exact`, `ab2Step_quadratic_exact`,
  `ab2HalfStepExtrapolation_quadratic_error`, `expIntFactorTwoStep_eq_mul`,
  `ifAb2Step_eq_factored`, `expIntFactorStep_zero_mode`, `ifAb2Step_zero_mode`,
  `expIntFactorStep_pos`, `expIntFactorStep_le_one`, `expIntFactorStep_lt_one`,
  `norm_ifAb2Step_homogeneous_le`: modified Helmholtz reformulation, quadratic exactness,
  semigroup factorization, and non-amplification for the homogeneous IF-AB2 step.

## References

* Xianyi Zeng, *An Explicit Fourth-Order Hybrid-Variable Method for Euler Equations with A
  Residual-Consistent Viscosity*, arXiv:2308.10357 (2023) (preprint licensed under CC BY 4.0);
  *Numerical Methods for Partial Differential Equations* 40 (2024), e23146,
  DOI: 10.1002/num.23146. Section 4.1 uses backward differences for the entropy residual;
  the time advancement in Section 2 uses explicit RK4, not IF-AB2.
* Min-Jhe Lu, Chun Liu, and Shuwang Li, *Nonlinear simulation of an elastic tumor-host
  interface*, *Computational and Mathematical Biophysics* 7 (2019), 25–47,
  DOI: 10.1515/cmb-2019-0003 (CC BY 4.0). Equations (57), (63)–(66) give the arclength
  scaling, IF-AB2 update and trapezoidal factors at order $p=3$ and coefficient $\lambda=1$,
  with positive lengths. The general-order, scalar-coefficient formulation and its
  algebraic bounds here are local extensions. The paper's residual-dependent evolution
  is subject to a time-step restriction; the homogeneous bound does not remove it.
-/

@[expose] public section

section MultistepTimeIntegrators

/-- The second-order backward differentiation formula (BDF2) discrete time derivative
$\mathcal{D}_{\mathrm{BDF2}}(\tau; u^{n-1}, u^n, u^{n+1}) = \frac{3 u^{n+1} - 4 u^n +
u^{n-1}}{2\tau}$. -/
noncomputable def bdf2Derivative (τ uPrev uCurr uNext : ℝ) : ℝ :=
  (3 * uNext - 4 * uCurr + uPrev) / (2 * τ)

/-- Function-level unfolding of `bdf2Derivative`. -/
lemma bdf2Derivative_def (τ : ℝ) :
    bdf2Derivative τ = fun uPrev uCurr uNext ↦ (3 * uNext - 4 * uCurr + uPrev) / (2 * τ) := rfl

/-- Pointwise unfolding of `bdf2Derivative`. -/
@[simp, grind =]
lemma bdf2Derivative_apply (τ uPrev uCurr uNext : ℝ) :
    bdf2Derivative τ uPrev uCurr uNext = (3 * uNext - 4 * uCurr + uPrev) / (2 * τ) := rfl

/-- The known-level right-hand side $\mathcal{R}_{\mathrm{BDF2}}(\tau; u^{n-1}, u^n) =
\frac{u^{n-1} - 4 u^n}{2\tau}$ in the modified Helmholtz reformulation of a BDF2 step. -/
noncomputable def bdf2HelmholtzRhs (τ uPrev uCurr : ℝ) : ℝ := (uPrev - 4 * uCurr) / (2 * τ)

/-- Function-level unfolding of `bdf2HelmholtzRhs`. -/
lemma bdf2HelmholtzRhs_def (τ : ℝ) :
    bdf2HelmholtzRhs τ = fun uPrev uCurr ↦ (uPrev - 4 * uCurr) / (2 * τ) := rfl

/-- Pointwise unfolding of `bdf2HelmholtzRhs`. -/
@[simp, grind =]
lemma bdf2HelmholtzRhs_apply (τ uPrev uCurr : ℝ) :
    bdf2HelmholtzRhs τ uPrev uCurr = (uPrev - 4 * uCurr) / (2 * τ) := rfl

/-- The modified Helmholtz parameter $c(\tau) = \sqrt{\frac{3}{2\tau}}$ associated with a BDF2
time step $\tau > 0$. -/
noncomputable def bdf2HelmholtzParam (τ : ℝ) : ℝ := Real.sqrt (3 / (2 * τ))

/-- Function-level unfolding of `bdf2HelmholtzParam`. -/
lemma bdf2HelmholtzParam_def :
    bdf2HelmholtzParam = fun τ ↦ Real.sqrt (3 / (2 * τ)) := rfl

/-- Pointwise unfolding of `bdf2HelmholtzParam`. -/
@[grind =]
lemma bdf2HelmholtzParam_apply (τ : ℝ) :
    bdf2HelmholtzParam τ = Real.sqrt (3 / (2 * τ)) := rfl

/-- For any positive time step $\tau > 0$, $c(\tau)^2 = \frac{3}{2\tau}$. -/
@[simp, grind =] lemma bdf2HelmholtzParam_sq {τ : ℝ} (hτ : 0 < τ) :
    bdf2HelmholtzParam τ ^ 2 = 3 / (2 * τ) := by
  rw [bdf2HelmholtzParam_apply]; exact Real.sq_sqrt (by positivity)

/-- Equivalence between the BDF2 time-discretized evolution equation
$\mathcal{D}_{\mathrm{BDF2}}(\tau; u^{n-1}, u^n, u^{n+1}) = A(u^{n+1})$ and the modified
Helmholtz equation $A(u^{n+1}) - c(\tau)^2 u^{n+1} =
\mathcal{R}_{\mathrm{BDF2}}(\tau; u^{n-1}, u^n)$. -/
theorem bdf2_eq_iff_helmholtz {τ : ℝ} (hτ : 0 < τ) (A : ℝ → ℝ) (uPrev uCurr uNext : ℝ) :
    bdf2Derivative τ uPrev uCurr uNext = A uNext ↔
      A uNext - bdf2HelmholtzParam τ ^ 2 * uNext = bdf2HelmholtzRhs τ uPrev uCurr := by
  rw [bdf2HelmholtzParam_sq hτ, bdf2Derivative_apply, bdf2HelmholtzRhs_apply]
  constructor
  · intro h
    calc
      A uNext - 3 / (2 * τ) * uNext
          = (3 * uNext - 4 * uCurr + uPrev) / (2 * τ) - 3 / (2 * τ) * uNext := by rw [← h]
      _ = (uPrev - 4 * uCurr) / (2 * τ) := by ring
  · intro h
    calc
      (3 * uNext - 4 * uCurr + uPrev) / (2 * τ)
          = (uPrev - 4 * uCurr) / (2 * τ) + 3 / (2 * τ) * uNext := by ring
      _ = (A uNext - 3 / (2 * τ) * uNext) + 3 / (2 * τ) * uNext := by rw [← h]
      _ = A uNext := by ring

/-- The second-order Adams–Bashforth (AB2) explicit time-stepping operator
$\Phi_{\mathrm{AB2}}(\tau; y^n, f^{n-1}, f^n) = y^n + \frac{\tau}{2}(3 f^n - f^{n-1})$. -/
noncomputable def ab2Step (τ yCurr fPrev fCurr : ℝ) : ℝ :=
  yCurr + (τ / 2) * (3 * fCurr - fPrev)

/-- Function-level unfolding of `ab2Step`. -/
lemma ab2Step_def (τ : ℝ) :
    ab2Step τ = fun yCurr fPrev fCurr ↦ yCurr + (τ / 2) * (3 * fCurr - fPrev) := rfl

/-- Pointwise unfolding of `ab2Step`. -/
@[simp, grind =]
lemma ab2Step_apply (τ yCurr fPrev fCurr : ℝ) :
    ab2Step τ yCurr fPrev fCurr = yCurr + (τ / 2) * (3 * fCurr - fPrev) := rfl

/-- The second-order linear midpoint extrapolation operator $\mathcal{E}_{1/2}(u^{n-1}, u^n) =
\frac{3}{2}u^n - \frac{1}{2}u^{n-1}$ approximating $u(t_n + \tau/2)$. -/
noncomputable def ab2HalfStepExtrapolation (uPrev uCurr : ℝ) : ℝ :=
  (3 / 2) * uCurr - (1 / 2) * uPrev

/-- Function-level unfolding of `ab2HalfStepExtrapolation`. -/
lemma ab2HalfStepExtrapolation_def :
    ab2HalfStepExtrapolation = fun uPrev uCurr ↦ (3 / 2) * uCurr - (1 / 2) * uPrev := rfl

/-- Pointwise unfolding of `ab2HalfStepExtrapolation`. -/
@[simp, grind =]
lemma ab2HalfStepExtrapolation_apply (uPrev uCurr : ℝ) :
    ab2HalfStepExtrapolation uPrev uCurr = (3 / 2) * uCurr - (1 / 2) * uPrev := rfl

/-- Second-order polynomial exactness of the BDF2 discrete derivative: for any quadratic
polynomial $P(t) = a_0 + a_1 t + a_2 t^2$ and $\tau \neq 0$, $\mathcal{D}_{\mathrm{BDF2}}(\tau;
P(t-\tau), P(t), P(t+\tau)) = P'(t+\tau) = a_1 + 2 a_2 (t+\tau)$. -/
theorem bdf2Derivative_quadratic_exact (a₀ a₁ a₂ t : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    bdf2Derivative τ (a₀ + a₁ * (t - τ) + a₂ * (t - τ) ^ 2)
      (a₀ + a₁ * t + a₂ * t ^ 2) (a₀ + a₁ * (t + τ) + a₂ * (t + τ) ^ 2) =
      a₁ + 2 * a₂ * (t + τ) := by
  rw [bdf2Derivative_apply]
  have h2τ : (2 : ℝ) * τ ≠ 0 := mul_ne_zero two_ne_zero hτ
  field_simp
  ring

/-- Second-order polynomial exactness of the AB2 step: for any quadratic polynomial $P(t) = a_0
+ a_1 t + a_2 t^2$ with derivative $P'(t) = a_1 + 2 a_2 t$, $\Phi_{\mathrm{AB2}}(\tau; P(t),
P'(t-\tau), P'(t)) = P(t+\tau)$. -/
theorem ab2Step_quadratic_exact (a₀ a₁ a₂ t τ : ℝ) :
    ab2Step τ (a₀ + a₁ * t + a₂ * t ^ 2) (a₁ + 2 * a₂ * (t - τ)) (a₁ + 2 * a₂ * t) =
      a₀ + a₁ * (t + τ) + a₂ * (t + τ) ^ 2 := by rw [ab2Step_apply]; ring

/-- Exactness of half-step extrapolation $\mathcal{E}_{1/2}(u^{n-1}, u^n)$ on affine functions
$A(t) = a_0 + a_1 t$. -/
theorem ab2HalfStepExtrapolation_affine_exact (a₀ a₁ t τ : ℝ) :
    ab2HalfStepExtrapolation (a₀ + a₁ * (t - τ)) (a₀ + a₁ * t) =
      a₀ + a₁ * (t + τ / 2) := by rw [ab2HalfStepExtrapolation_apply]; ring

/-- Second-order truncation error of half-step extrapolation $\mathcal{E}_{1/2}$ on a quadratic
polynomial $P(t) = a_0 + a_1 t + a_2 t^2$: $\mathcal{E}_{1/2}(P(t-\tau), P(t)) - P(t + \tau/2) =
-\frac{3}{4}a_2\tau^2$. -/
theorem ab2HalfStepExtrapolation_quadratic_error (a₀ a₁ a₂ t τ : ℝ) :
    ab2HalfStepExtrapolation (a₀ + a₁ * (t - τ) + a₂ * (t - τ) ^ 2)
      (a₀ + a₁ * t + a₂ * t ^ 2) -
      (a₀ + a₁ * (t + τ / 2) + a₂ * (t + τ / 2) ^ 2) =
      -(3 / 4) * a₂ * τ ^ 2 := by rw [ab2HalfStepExtrapolation_apply]; ring

/-- Single-step trapezoidal exponential integrating factor $e_k^{(p)}(\lambda, \tau, L^n,
L^{n+1}) = \exp\bigl(-\frac{\lambda\tau}{2}(2\pi|k|)^p[(L^n)^{-p} + (L^{n+1})^{-p}]\bigr)$ for a
diffusive operator of order $p \in \mathbb{N}$ on Fourier mode $k \in \mathbb{Z}$. -/
noncomputable def expIntFactorStep (p : ℕ) (lam τ lCurr lNext : ℝ) (k : ℤ) : ℝ :=
  Real.exp (-(lam * τ / 2) * (2 * Real.pi * |(k : ℝ)|) ^ p *
    (1 / lCurr ^ p + 1 / lNext ^ p))

/-- Function-level unfolding of `expIntFactorStep`. -/
lemma expIntFactorStep_def (p : ℕ) (lam τ lCurr lNext : ℝ) :
    expIntFactorStep p lam τ lCurr lNext = fun k : ℤ ↦
      Real.exp (-(lam * τ / 2) * (2 * Real.pi * |(k : ℝ)|) ^ p *
        (1 / lCurr ^ p + 1 / lNext ^ p)) := rfl

/-- Pointwise unfolding of `expIntFactorStep`. -/
@[grind =]
lemma expIntFactorStep_apply (p : ℕ) (lam τ lCurr lNext : ℝ) (k : ℤ) :
    expIntFactorStep p lam τ lCurr lNext k =
      Real.exp (-(lam * τ / 2) * (2 * Real.pi * |(k : ℝ)|) ^ p *
        (1 / lCurr ^ p + 1 / lNext ^ p)) := rfl

/-- Two-step composite trapezoidal exponential integrating factor $e_k^{(p)}(\lambda, \tau,
L^{n-1}, L^n, L^{n+1}) = \exp\bigl(-\lambda\tau(2\pi|k|)^p[\frac{1}{2}(L^{n-1})^{-p} +
(L^n)^{-p} + \frac{1}{2}(L^{n+1})^{-p}]\bigr)$ across $[t_{n-1}, t_{n+1}]$. -/
noncomputable def expIntFactorTwoStep (p : ℕ) (lam τ lPrev lCurr lNext : ℝ) (k : ℤ) : ℝ :=
  Real.exp (-lam * τ * (2 * Real.pi * |(k : ℝ)|) ^ p *
    (1 / (2 * lPrev ^ p) + 1 / lCurr ^ p + 1 / (2 * lNext ^ p)))

/-- Function-level unfolding of `expIntFactorTwoStep`. -/
lemma expIntFactorTwoStep_def (p : ℕ) (lam τ lPrev lCurr lNext : ℝ) :
    expIntFactorTwoStep p lam τ lPrev lCurr lNext = fun k : ℤ ↦
      Real.exp (-lam * τ * (2 * Real.pi * |(k : ℝ)|) ^ p *
        (1 / (2 * lPrev ^ p) + 1 / lCurr ^ p + 1 / (2 * lNext ^ p))) := rfl

/-- Pointwise unfolding of `expIntFactorTwoStep`. -/
@[grind =]
lemma expIntFactorTwoStep_apply (p : ℕ) (lam τ lPrev lCurr lNext : ℝ) (k : ℤ) :
    expIntFactorTwoStep p lam τ lPrev lCurr lNext k =
      Real.exp (-lam * τ * (2 * Real.pi * |(k : ℝ)|) ^ p *
        (1 / (2 * lPrev ^ p) + 1 / lCurr ^ p + 1 / (2 * lNext ^ p))) := rfl

/-- The exponential integrating-factor Adams–Bashforth (IF-AB2) Fourier mode update
$\Phi_{\mathrm{IF\text{-}AB2}}^{(p)}$ advancing $\hat{\theta}^n(k) \in \mathbb{C}$ to
$\hat{\theta}^{n+1}(k) \in \mathbb{C}$ with nonlinear residuals $\hat{\mathscr{N}}^{n-1}(k),
\hat{\mathscr{N}}^n(k) \in \mathbb{C}$. -/
noncomputable def ifAb2Step (p : ℕ) (lam τ lPrev lCurr lNext : ℝ) (k : ℤ)
    (thetaCurr nPrev nCurr : ℂ) : ℂ :=
  (expIntFactorStep p lam τ lCurr lNext k : ℂ) * thetaCurr +
    ((τ / 2 : ℝ) : ℂ) *
      (3 * (expIntFactorStep p lam τ lCurr lNext k : ℂ) * nCurr -
        (expIntFactorTwoStep p lam τ lPrev lCurr lNext k : ℂ) * nPrev)

/-- Function-level unfolding of `ifAb2Step`. -/
lemma ifAb2Step_def (p : ℕ) (lam τ lPrev lCurr lNext : ℝ) (k : ℤ) :
    ifAb2Step p lam τ lPrev lCurr lNext k = fun thetaCurr nPrev nCurr ↦
      (expIntFactorStep p lam τ lCurr lNext k : ℂ) * thetaCurr +
        ((τ / 2 : ℝ) : ℂ) *
          (3 * (expIntFactorStep p lam τ lCurr lNext k : ℂ) * nCurr -
            (expIntFactorTwoStep p lam τ lPrev lCurr lNext k : ℂ) * nPrev) := rfl

/-- Pointwise unfolding of `ifAb2Step`. -/
@[grind =]
lemma ifAb2Step_apply (p : ℕ) (lam τ lPrev lCurr lNext : ℝ) (k : ℤ)
    (thetaCurr nPrev nCurr : ℂ) :
    ifAb2Step p lam τ lPrev lCurr lNext k thetaCurr nPrev nCurr =
      (expIntFactorStep p lam τ lCurr lNext k : ℂ) * thetaCurr +
        ((τ / 2 : ℝ) : ℂ) *
          (3 * (expIntFactorStep p lam τ lCurr lNext k : ℂ) * nCurr -
            (expIntFactorTwoStep p lam τ lPrev lCurr lNext k : ℂ) * nPrev) := rfl

/-- Multiplicative semigroup factorization of the two-step trapezoidal exponential integrating
factor into consecutive single-step propagators: $e_k^{(p)}(\lambda, \tau, L^{n-1}, L^n,
L^{n+1}) = e_k^{(p)}(\lambda, \tau, L^{n-1}, L^n) \cdot e_k^{(p)}(\lambda, \tau, L^n, L^{n+1})$. -/
theorem expIntFactorTwoStep_eq_mul (p : ℕ) (lam τ lPrev lCurr lNext : ℝ) (k : ℤ) :
    expIntFactorTwoStep p lam τ lPrev lCurr lNext k =
      expIntFactorStep p lam τ lPrev lCurr k * expIntFactorStep p lam τ lCurr lNext k := by
  rw [expIntFactorTwoStep_apply, expIntFactorStep_apply, expIntFactorStep_apply, ← Real.exp_add]
  congr 1
  have h1 : (2 * lPrev ^ p)⁻¹ = 2⁻¹ * (lPrev ^ p)⁻¹ := by rw [mul_inv]
  have h2 : (2 * lNext ^ p)⁻¹ = 2⁻¹ * (lNext ^ p)⁻¹ := by rw [mul_inv]
  simp only [one_div, h1, h2]
  ring

/-- Factored single-propagator form of the IF-AB2 step: $\Phi_{\mathrm{IF\text{-}AB2}}^{(p)} =
e_k^{(p)}(L^n, L^{n+1}) \bigl(\hat{\theta}^n + \frac{\tau}{2}(3\hat{\mathscr{N}}^n -
e_k^{(p)}(L^{n-1}, L^n)\hat{\mathscr{N}}^{n-1})\bigr)$. -/
theorem ifAb2Step_eq_factored (p : ℕ) (lam τ lPrev lCurr lNext : ℝ) (k : ℤ)
    (thetaCurr nPrev nCurr : ℂ) :
    ifAb2Step p lam τ lPrev lCurr lNext k thetaCurr nPrev nCurr =
      (expIntFactorStep p lam τ lCurr lNext k : ℂ) *
        (thetaCurr + ((τ / 2 : ℝ) : ℂ) *
          (3 * nCurr - (expIntFactorStep p lam τ lPrev lCurr k : ℂ) * nPrev)) := by
  rw [ifAb2Step_apply, expIntFactorTwoStep_eq_mul]
  push_cast
  ring

/-- On the zero Fourier mode $k = 0$ with $p \neq 0$, the single-step exponential integrating
factor equals $1$. -/
@[simp, grind =] lemma expIntFactorStep_zero_mode {p : ℕ} (hp : p ≠ 0) (lam τ lCurr lNext : ℝ) :
    expIntFactorStep p lam τ lCurr lNext 0 = 1 := by
  rw [expIntFactorStep_apply]
  simp [zero_pow hp]

/-- On the zero Fourier mode $k = 0$ with $p \neq 0$, the two-step exponential integrating
factor equals $1$. -/
@[simp, grind =] lemma expIntFactorTwoStep_zero_mode {p : ℕ} (hp : p ≠ 0)
    (lam τ lPrev lCurr lNext : ℝ) :
    expIntFactorTwoStep p lam τ lPrev lCurr lNext 0 = 1 := by
  rw [expIntFactorTwoStep_eq_mul, expIntFactorStep_zero_mode hp, expIntFactorStep_zero_mode hp,
    mul_one]

/-- On the zero Fourier mode $k = 0$ with $p \neq 0$, the IF-AB2 update reduces identically to
the standard explicit AB2 update $\hat{\theta}^n + \frac{\tau}{2}(3\hat{\mathscr{N}}^n -
\hat{\mathscr{N}}^{n-1})$. -/
@[simp, grind =] theorem ifAb2Step_zero_mode {p : ℕ} (hp : p ≠ 0) (lam τ lPrev lCurr lNext : ℝ)
    (thetaCurr nPrev nCurr : ℂ) :
    ifAb2Step p lam τ lPrev lCurr lNext 0 thetaCurr nPrev nCurr =
      thetaCurr + ((τ / 2 : ℝ) : ℂ) * (3 * nCurr - nPrev) := by
  rw [ifAb2Step_eq_factored, expIntFactorStep_zero_mode hp, expIntFactorStep_zero_mode hp]
  simp

/-- Positivity of the single-step exponential integrating factor for all parameters. -/
theorem expIntFactorStep_pos (p : ℕ) (lam τ lCurr lNext : ℝ) (k : ℤ) :
    0 < expIntFactorStep p lam τ lCurr lNext k := Real.exp_pos _

/-- Positivity of the two-step exponential integrating factor for all parameters. -/
theorem expIntFactorTwoStep_pos (p : ℕ) (lam τ lPrev lCurr lNext : ℝ) (k : ℤ) :
    0 < expIntFactorTwoStep p lam τ lPrev lCurr lNext k := Real.exp_pos _

/-- Non-amplification of the single-step exponential integrating factor, without an upper bound
on the step size: for $\lambda \ge 0$, $\tau \ge 0$, and $L^n, L^{n+1} > 0$,
$e_k^{(p)}(\lambda, \tau,
L^n, L^{n+1}) \le 1$ on every Fourier mode $k \in \mathbb{Z}$. -/
theorem expIntFactorStep_le_one (p : ℕ) {lam τ lCurr lNext : ℝ}
    (hlam : 0 ≤ lam) (hτ : 0 ≤ τ) (hCurr : 0 < lCurr) (hNext : 0 < lNext) (k : ℤ) :
    expIntFactorStep p lam τ lCurr lNext k ≤ 1 := by
  rw [expIntFactorStep_apply, Real.exp_le_one_iff]
  have hnonneg : 0 ≤ (lam * τ / 2) * (2 * Real.pi * |(k : ℝ)|) ^ p *
      (1 / lCurr ^ p + 1 / lNext ^ p) := by positivity
  linarith

/-- Non-amplification of the two-step exponential integrating factor, without an upper bound
on the step size: for $\lambda
\ge 0$, $\tau \ge 0$, and $L^{n-1}, L^n, L^{n+1} > 0$, $e_k^{(p)}(\lambda, \tau, L^{n-1}, L^n,
L^{n+1}) \le 1$ on every mode $k \in \mathbb{Z}$. -/
theorem expIntFactorTwoStep_le_one (p : ℕ) {lam τ lPrev lCurr lNext : ℝ}
    (hlam : 0 ≤ lam) (hτ : 0 ≤ τ) (hPrev : 0 < lPrev) (hCurr : 0 < lCurr) (hNext : 0 < lNext)
    (k : ℤ) :
    expIntFactorTwoStep p lam τ lPrev lCurr lNext k ≤ 1 := by
  rw [expIntFactorTwoStep_eq_mul]
  calc
    expIntFactorStep p lam τ lPrev lCurr k * expIntFactorStep p lam τ lCurr lNext k
        ≤ 1 * expIntFactorStep p lam τ lCurr lNext k :=
          mul_le_mul_of_nonneg_right (expIntFactorStep_le_one p hlam hτ hPrev hCurr k)
            (le_of_lt (expIntFactorStep_pos p lam τ lCurr lNext k))
    _ = expIntFactorStep p lam τ lCurr lNext k := one_mul _
    _ ≤ 1 := expIntFactorStep_le_one p hlam hτ hCurr hNext k

/-- Strict attenuation of the single-step exponential integrating factor on every non-zero
Fourier mode $k \neq 0$ whenever $\lambda > 0$, $\tau > 0$, and $L^n, L^{n+1} > 0$. -/
theorem expIntFactorStep_lt_one (p : ℕ) {lam τ lCurr lNext : ℝ} {k : ℤ}
    (hlam : 0 < lam) (hτ : 0 < τ) (hCurr : 0 < lCurr) (hNext : 0 < lNext) (hk : k ≠ 0) :
    expIntFactorStep p lam τ lCurr lNext k < 1 := by
  rw [expIntFactorStep_apply, Real.exp_lt_one_iff]
  have hkAbs : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  have hpiK : 0 < 2 * Real.pi * |(k : ℝ)| := by positivity
  have hpos : 0 < (lam * τ / 2) * (2 * Real.pi * |(k : ℝ)|) ^ p *
      (1 / lCurr ^ p + 1 / lNext ^ p) := by positivity
  linarith

/-- Homogeneous linear non-amplification of the IF-AB2 update (not a bound on residual-dependent
full-scheme stability): when the nonlinear residuals vanish
($\hat{\mathscr{N}}^{n-1} = \hat{\mathscr{N}}^n = 0$) and $\lambda, \tau \ge 0$, $L^n, L^{n+1} >
0$, the Fourier mode amplitude is non-increasing: $\|\Phi_{\mathrm{IF\text{-}AB2}}^{(p)}(\dots;
\hat{\theta}^n, 0, 0)\| \le \|\hat{\theta}^n\|$. -/
theorem norm_ifAb2Step_homogeneous_le (p : ℕ) {lam τ lPrev lCurr lNext : ℝ}
    (hlam : 0 ≤ lam) (hτ : 0 ≤ τ) (hCurr : 0 < lCurr) (hNext : 0 < lNext)
    (k : ℤ) (thetaCurr : ℂ) :
    ‖ifAb2Step p lam τ lPrev lCurr lNext k thetaCurr 0 0‖ ≤ ‖thetaCurr‖ := by
  have hstep : ifAb2Step p lam τ lPrev lCurr lNext k thetaCurr 0 0 =
      (expIntFactorStep p lam τ lCurr lNext k : ℂ) * thetaCurr := by
    rw [ifAb2Step_apply]
    ring
  rw [hstep, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (le_of_lt (expIntFactorStep_pos p lam τ lCurr lNext k))]
  exact mul_le_of_le_one_left (norm_nonneg thetaCurr)
    (expIntFactorStep_le_one p hlam hτ hCurr hNext k)

end MultistepTimeIntegrators
