module

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

import PaperLib.Analysis.Calculus.IteratedDifferentiable
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Nikiforov--Uvarov Method and Laguerre Rodrigues Identities

This module formalizes the polynomial and analytic framework of the Nikiforov--Uvarov method for
second-order hypergeometric-type differential equations, together with the analytic Rodrigues
differentiation identities for generalized Laguerre polynomials.

## Main declarations

* `Polynomial.nikiforovUvarovTau`, `Polynomial.nikiforovUvarovSigmaBar`,
  `Polynomial.nikiforovUvarov_sigmaBar_eq_iff`, `Polynomial.nikiforovUvarov_polynomial_gauge`,
  `Polynomial.nikiforovUvarov_eigenvalue_of_ode`: algebraic Nikiforov--Uvarov gauge
  transformation on `R[X]`, divisibility equivalence for $\bar{\sigma} = \lambda \sigma$, and
  degree-`n` eigenvalue formula $\lambda_n = -n \tau'(0) - \frac{n(n-1)}{2}\sigma''(0)$.
* `NikiforovUvarov.hasDerivAt_gauge`, `NikiforovUvarov.hasDerivAt_hypergeometric_reduction`:
  pointwise analytic Nikiforov--Uvarov gauge identity via `HasDerivAt` over any
  nontrivially normed field `𝕜`.
* `NikiforovUvarov.hasDerivAt_rodrigues_ode`: general analytic Rodrigues theorem showing that for
  quadratic `σ`, linear `τ`, and a weight `ρ` solving `(σ * ρ)' = τ * ρ`, the `n`-th Rodrigues
  function `ρ⁻¹ * iteratedDeriv n (fun t ↦ σ t ^ n * ρ t)` solves the hypergeometric-type
  differential equation with eigenvalue `λ_n`.
* `Polynomial.hasDerivAt_genLaguerre_eval`,
  `Polynomial.iteratedDeriv_cpow_mul_exp_neg_eq_genLaguerre`,
  `Polynomial.iteratedDeriv_affine_cpow_mul_exp_eq_genLaguerre`: pointwise derivative and
  complex analytic Rodrigues formulas for `Polynomial.genLaguerre ℂ μ n` on `Complex.slitPlane`.

## References

* Rahul Ghosh, *Non-hermitian Dirac Hamiltonian in the presence of local Fermi velocity*,
  arXiv:2203.00939 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset Filter
open scoped Nat Topology

namespace Polynomial

section AlgebraicNU

variable {R : Type*} [CommRing R]

/-- The transformed polynomial coefficient $\tau = \tilde{\tau} + 2\pi$ in the
Nikiforov--Uvarov reduction. -/
@[expose] noncomputable def nikiforovUvarovTau (tildeTau pi : R[X]) : R[X] :=
  tildeTau + 2 * pi

/-- Definitional expansion of `Polynomial.nikiforovUvarovTau`. -/
theorem nikiforovUvarovTau_def (tildeTau pi : R[X]) :
    nikiforovUvarovTau tildeTau pi = tildeTau + 2 * pi :=
  rfl

/-- The Nikiforov--Uvarov polynomial coefficient
$\bar{\sigma} = \tilde{\sigma} + \pi^2 + \pi(\tilde{\tau} - \sigma') + \pi'\sigma$. -/
@[expose] noncomputable def nikiforovUvarovSigmaBar (sigma tildeTau tildeSigma pi : R[X]) : R[X] :=
  tildeSigma + pi ^ 2 + pi * (tildeTau - sigma.derivative) + pi.derivative * sigma

/-- Definitional expansion of `Polynomial.nikiforovUvarovSigmaBar`. -/
theorem nikiforovUvarovSigmaBar_def (sigma tildeTau tildeSigma pi : R[X]) :
    nikiforovUvarovSigmaBar sigma tildeTau tildeSigma pi =
      tildeSigma + pi ^ 2 + pi * (tildeTau - sigma.derivative) + pi.derivative * sigma :=
  rfl

/-- Equivalence between divisibility $\bar{\sigma} = \lambda \sigma$ and the quadratic equation
for $\pi$ with $k = \lambda - \pi'$. -/
theorem nikiforovUvarov_sigmaBar_eq_iff (sigma tildeTau tildeSigma pi lam : R[X]) :
    nikiforovUvarovSigmaBar sigma tildeTau tildeSigma pi = lam * sigma ↔
      pi ^ 2 - (sigma.derivative - tildeTau) * pi + tildeSigma -
        (lam - pi.derivative) * sigma = 0 := by
  rw [nikiforovUvarovSigmaBar_def]
  constructor <;> intro h
  · linear_combination h
  · linear_combination h

/-- Algebraic Nikiforov--Uvarov gauge identity in `R[X]`: if $\sigma \theta' = \pi \theta$ and
$\Sigma = \theta y$, then $\sigma^2 \Sigma'' + \sigma \tilde{\tau} \Sigma' + \tilde{\sigma} \Sigma$
equals $\theta \bigl(\sigma (\sigma y'' + \tau y') + \bar{\sigma} y\bigr)$. -/
theorem nikiforovUvarov_polynomial_gauge (sigma tildeTau tildeSigma pi theta y : R[X])
    (htheta : sigma * theta.derivative = pi * theta) :
    sigma ^ 2 * (theta * y).derivative.derivative +
        sigma * tildeTau * (theta * y).derivative + tildeSigma * (theta * y) =
      theta * (sigma * (sigma * y.derivative.derivative +
          nikiforovUvarovTau tildeTau pi * y.derivative) +
        nikiforovUvarovSigmaBar sigma tildeTau tildeSigma pi * y) := by
  have h1 : sigma.derivative * theta.derivative + sigma * theta.derivative.derivative =
      pi.derivative * theta + pi * theta.derivative := by
    have hd := congrArg Polynomial.derivative htheta
    simpa [derivative_mul, add_comm, mul_comm] using hd
  have h2 : sigma ^ 2 * theta.derivative.derivative =
      (pi.derivative * sigma + pi ^ 2 - pi * sigma.derivative) * theta := by
    calc
      sigma ^ 2 * theta.derivative.derivative
          = sigma * (sigma * theta.derivative.derivative) := by ring
      _ = sigma * (pi.derivative * theta + pi * theta.derivative -
            sigma.derivative * theta.derivative) := by linear_combination sigma * h1
      _ = sigma * pi.derivative * theta + (pi - sigma.derivative) * (sigma * theta.derivative) := by
            ring
      _ = sigma * pi.derivative * theta + (pi - sigma.derivative) * (pi * theta) := by
            rw [htheta]
      _ = (pi.derivative * sigma + pi ^ 2 - pi * sigma.derivative) * theta := by ring
  rw [nikiforovUvarovTau_def, nikiforovUvarovSigmaBar_def]
  simp only [derivative_mul, derivative_add]
  linear_combination (y * h2) + (tildeTau * y + 2 * sigma * y.derivative) * htheta

end AlgebraicNU

section Eigenvalue

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private lemma coeff_add_degree_of_natDegree_le {p q : K[X]} {n m : ℕ}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [coeff_mul, Finset.sum_eq_single (m, n)]
  · intro ab hab hne
    rw [Finset.mem_antidiagonal] at hab
    have hcases : m < ab.1 ∨ n < ab.2 := by
      rcases lt_trichotomy ab.1 m with h1 | h1 | h1
      · right; omega
      · exact False.elim (hne (Prod.ext h1 (by omega)))
      · left; exact h1
    rcases hcases with h1 | h2
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1), zero_mul]
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2), mul_zero]
  · intro hmem
    exact False.elim (hmem (Finset.mem_antidiagonal.mpr rfl))

private lemma coeff_natDegree_mul_derivative_of_natDegree_le {tau y : K[X]}
    (htau : tau.natDegree ≤ 1) :
    (tau * y.derivative).coeff y.natDegree = (y.natDegree : K) * tau.coeff 1 * y.leadingCoeff := by
  cases hdeg : y.natDegree with
  | zero =>
    have hc : y = C (y.coeff 0) := eq_C_of_natDegree_eq_zero hdeg
    rw [hc, derivative_C, mul_zero, coeff_zero]
    simp
  | succ m =>
    have hy' : y.derivative.natDegree ≤ m := by
      have := natDegree_derivative_le y
      omega
    have hcoeff := coeff_add_degree_of_natDegree_le htau hy'
    rw [show 1 + m = m + 1 by omega] at hcoeff
    rw [hcoeff, coeff_derivative, ← hdeg, ← leadingCoeff]
    push_cast [hdeg]
    ring

private lemma coeff_natDegree_mul_derivative_two_of_natDegree_le {sigma y : K[X]}
    (hsigma : sigma.natDegree ≤ 2) :
    (sigma * y.derivative.derivative).coeff y.natDegree =
      (y.natDegree : K) * ((y.natDegree : K) - 1) * sigma.coeff 2 * y.leadingCoeff := by
  cases hdeg : y.natDegree with
  | zero =>
    have hc : y = C (y.coeff 0) := eq_C_of_natDegree_eq_zero hdeg
    rw [hc, derivative_C, derivative_zero, mul_zero, coeff_zero]
    simp
  | succ m =>
    cases m with
    | zero =>
      have hy'0 : y.derivative.natDegree = 0 := by
        have := natDegree_derivative_le y
        omega
      have hc : y.derivative = C (y.derivative.coeff 0) := eq_C_of_natDegree_eq_zero hy'0
      rw [hc, derivative_C, mul_zero, coeff_zero]
      simp
    | succ k =>
      have hy'' : y.derivative.derivative.natDegree ≤ k := by
        have h1 : y.derivative.natDegree ≤ k + 1 := by
          have := natDegree_derivative_le y
          omega
        have h2 := natDegree_derivative_le y.derivative
        omega
      have hcoeff := coeff_add_degree_of_natDegree_le hsigma hy''
      rw [show 2 + k = k + 1 + 1 by omega] at hcoeff
      rw [hcoeff, coeff_derivative, coeff_derivative, ← hdeg, ← leadingCoeff]
      push_cast [hdeg]
      ring

/-- Nikiforov--Uvarov polynomial eigenvalue formula: if $\deg \sigma \le 2$, $\deg \tau \le 1$,
$y \neq 0$ has degree $n$, and $\sigma y'' + \tau y' + \lambda y = 0$ in `K[X]`, then
$\lambda = -n \tau_1 - n(n - 1) \sigma_2 = -n \tau'(0) - \frac{n(n-1)}{2}\sigma''(0)$. -/
theorem nikiforovUvarov_eigenvalue_of_ode {sigma tau y : K[X]} {lam : K}
    (hsigma : sigma.natDegree ≤ 2) (htau : tau.natDegree ≤ 1) (hy : y ≠ 0)
    (hode : sigma * y.derivative.derivative + tau * y.derivative + C lam * y = 0) :
    lam = -(y.natDegree : K) * tau.coeff 1 -
      (y.natDegree : K) * ((y.natDegree : K) - 1) * sigma.coeff 2 := by
  have hc := congrArg (fun p : K[X] ↦ p.coeff y.natDegree) hode
  simp only [coeff_add, coeff_C_mul, coeff_zero] at hc
  rw [coeff_natDegree_mul_derivative_two_of_natDegree_le hsigma,
    coeff_natDegree_mul_derivative_of_natDegree_le htau, ← leadingCoeff] at hc
  have hlc : y.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hy
  have hzero :
      ((y.natDegree : K) * ((y.natDegree : K) - 1) * sigma.coeff 2 +
        (y.natDegree : K) * tau.coeff 1 + lam) * y.leadingCoeff = 0 := by
    linear_combination hc
  rcases mul_eq_zero.mp hzero with hsum | hlc0
  · linear_combination hsum
  · exact absurd hlc0 hlc

end Eigenvalue

section LaguerreRodrigues

/-- Pointwise derivative of the evaluation of a generalized Laguerre polynomial:
`w ↦ (genLaguerre 𝕜 μ (n + 1)).eval w` has derivative `-(genLaguerre 𝕜 (μ + 1) n).eval w`. -/
theorem hasDerivAt_genLaguerre_eval {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (μ : 𝕜) (n : ℕ) (w : 𝕜) :
    HasDerivAt (fun z ↦ (genLaguerre 𝕜 μ (n + 1)).eval z)
      (-(genLaguerre 𝕜 (μ + 1) n).eval w) w := by
  have hd := (genLaguerre 𝕜 μ (n + 1)).hasDerivAt w
  rwa [derivative_genLaguerre_succ, eval_neg] at hd

/-- **Complex analytic Rodrigues formula for generalized Laguerre polynomials**:
for every $s \in \mathbb{C} \setminus (-\infty, 0]$, $\mu \in \mathbb{C}$, and $n \in \mathbb{N}$,
$\frac{\mathrm{d}^n}{\mathrm{d}s^n}(s^{n+\mu} e^{-s}) = n!\, s^\mu e^{-s} L_n^{(\mu)}(s)$. -/
theorem iteratedDeriv_cpow_mul_exp_neg_eq_genLaguerre (μ : ℂ) (n : ℕ) {s : ℂ}
    (hs : s ∈ Complex.slitPlane) :
    iteratedDeriv n (fun w : ℂ ↦ w ^ ((n : ℂ) + μ) * Complex.exp (-w)) s =
      (n ! : ℂ) * s ^ μ * Complex.exp (-s) * (genLaguerre ℂ μ n).eval s := by
  induction n generalizing μ s with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hnhds : Complex.slitPlane ∈ 𝓝 s := Complex.isOpen_slitPlane.mem_nhds hs
    have h_eq :
        (fun w : ℂ ↦
            iteratedDeriv k (fun t : ℂ ↦ t ^ (((k + 1 : ℕ) : ℂ) + μ) * Complex.exp (-t)) w) =ᶠ[𝓝 s]
          (fun w : ℂ ↦
            (k ! : ℂ) * w ^ (μ + 1) * Complex.exp (-w) *
              (genLaguerre ℂ (μ + 1) k).eval w) := by
      filter_upwards [hnhds] with w hw
      have h_fun : (fun t : ℂ ↦ t ^ (((k + 1 : ℕ) : ℂ) + μ) * Complex.exp (-t)) =
          (fun t : ℂ ↦ t ^ ((k : ℂ) + (μ + 1)) * Complex.exp (-t)) := by
        ext t
        rw [show ((k + 1 : ℕ) : ℂ) + μ = (k : ℂ) + (μ + 1) by push_cast; ring]
      rw [h_fun]
      exact ih (μ + 1) hw
    have hpow : HasDerivAt (fun w : ℂ ↦ w ^ (μ + 1)) ((μ + 1) * s ^ μ) s := by
      simpa [add_sub_cancel_right] using (hasDerivAt_id s).cpow_const (c := μ + 1) hs
    have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w)) (-Complex.exp (-s)) s := by
      simpa using (hasDerivAt_id s).neg.cexp
    have hlag : HasDerivAt (fun w : ℂ ↦ (genLaguerre ℂ (μ + 1) k).eval w)
        ((genLaguerre ℂ (μ + 1) k).derivative.eval s) s :=
      (genLaguerre ℂ (μ + 1) k).hasDerivAt s
    have hprod1 : HasDerivAt (fun w : ℂ ↦ (k ! : ℂ) * w ^ (μ + 1) * Complex.exp (-w))
        ((k ! : ℂ) *
          (((μ + 1) * s ^ μ) * Complex.exp (-s) - s ^ (μ + 1) * Complex.exp (-s))) s := by
      convert ((hpow.const_mul (k ! : ℂ)).fun_mul hexp) using 1
      ring
    have hprod2 : HasDerivAt
        (fun w : ℂ ↦ (k ! : ℂ) * w ^ (μ + 1) * Complex.exp (-w) *
          (genLaguerre ℂ (μ + 1) k).eval w)
        (((k ! : ℂ) * (((μ + 1) * s ^ μ) * Complex.exp (-s) -
            s ^ (μ + 1) * Complex.exp (-s))) * (genLaguerre ℂ (μ + 1) k).eval s +
          ((k ! : ℂ) * s ^ (μ + 1) * Complex.exp (-s)) *
            (genLaguerre ℂ (μ + 1) k).derivative.eval s) s :=
      hprod1.fun_mul hlag
    rw [(hprod2.congr_of_eventuallyEq h_eq).deriv]
    have hs_ne : s ≠ 0 := Complex.slitPlane_ne_zero hs
    have hspow : s ^ (μ + 1) = s ^ μ * s := Complex.cpow_add _ _ hs_ne |>.trans (by simp)
    have hlad := congrArg (eval s) (X_mul_derivative_genLaguerre_add_mul ℂ μ k)
    simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X] at hlad
    rw [hspow, Nat.factorial_succ]
    push_cast
    calc
      (k ! : ℂ) * ((μ + 1) * s ^ μ * Complex.exp (-s) - s ^ μ * s * Complex.exp (-s)) *
            (genLaguerre ℂ (μ + 1) k).eval s +
          (k ! : ℂ) * (s ^ μ * s) * Complex.exp (-s) *
            (genLaguerre ℂ (μ + 1) k).derivative.eval s
          = (k ! : ℂ) * s ^ μ * Complex.exp (-s) *
              (s * (genLaguerre ℂ (μ + 1) k).derivative.eval s +
                (μ + 1 - s) * (genLaguerre ℂ (μ + 1) k).eval s) := by ring
      _ = (k ! : ℂ) * s ^ μ * Complex.exp (-s) *
            (((k : ℂ) + 1) * (genLaguerre ℂ μ (k + 1)).eval s) := by rw [hlad]
      _ = ((k : ℂ) + 1) * (k ! : ℂ) * s ^ μ * Complex.exp (-s) *
            (genLaguerre ℂ μ (k + 1)).eval s := by ring

/-- **Affine-pullback Laguerre Rodrigues identity**: for $a, \gamma, \mu \in \mathbb{C}$ with
$\gamma \neq 0$ and any $z \in \mathbb{C}$ with
$1 + \gamma z \in \mathbb{C} \setminus (-\infty, 0]$,
$\frac{\mathrm{d}^n}{\mathrm{d}z^n}\bigl((1 + \gamma z)^{n+\mu} e^{-2az}\bigr) =
\gamma^n n!\, (1 + \gamma z)^\mu e^{-2az}
L_n^{(\mu)}\!\left(\frac{2a}{\gamma}(1 + \gamma z)\right)$. -/
theorem iteratedDeriv_affine_cpow_mul_exp_eq_genLaguerre (a γ μ : ℂ) (hγ : γ ≠ 0) (n : ℕ)
    {z : ℂ} (hz : 1 + γ * z ∈ Complex.slitPlane) :
    iteratedDeriv n (fun w : ℂ ↦ (1 + γ * w) ^ ((n : ℂ) + μ) * Complex.exp (-(2 * a * w))) z =
      γ ^ n * (n ! : ℂ) * (1 + γ * z) ^ μ * Complex.exp (-(2 * a * z)) *
        (genLaguerre ℂ μ n).eval (2 * a / γ * (1 + γ * z)) := by
  induction n generalizing μ z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hcont : Continuous (fun w : ℂ ↦ 1 + γ * w) := by fun_prop
    have hopen : IsOpen {w : ℂ | 1 + γ * w ∈ Complex.slitPlane} :=
      Complex.isOpen_slitPlane.preimage hcont
    have hnhds : {w : ℂ | 1 + γ * w ∈ Complex.slitPlane} ∈ 𝓝 z := hopen.mem_nhds hz
    have h_eq :
        (fun w : ℂ ↦
            iteratedDeriv k
              (fun t : ℂ ↦
                (1 + γ * t) ^ (((k + 1 : ℕ) : ℂ) + μ) * Complex.exp (-(2 * a * t))) w) =ᶠ[𝓝 z]
          (fun w : ℂ ↦
            γ ^ k * (k ! : ℂ) * (1 + γ * w) ^ (μ + 1) * Complex.exp (-(2 * a * w)) *
              (genLaguerre ℂ (μ + 1) k).eval (2 * a / γ * (1 + γ * w))) := by
      filter_upwards [hnhds] with w hw
      have h_fun :
          (fun t : ℂ ↦ (1 + γ * t) ^ (((k + 1 : ℕ) : ℂ) + μ) * Complex.exp (-(2 * a * t))) =
            (fun t : ℂ ↦ (1 + γ * t) ^ ((k : ℂ) + (μ + 1)) * Complex.exp (-(2 * a * t))) := by
        ext t
        rw [show ((k + 1 : ℕ) : ℂ) + μ = (k : ℂ) + (μ + 1) by push_cast; ring]
      rw [h_fun]
      exact ih (μ + 1) hw
    have hlin : HasDerivAt (fun w : ℂ ↦ 1 + γ * w) γ z := by
      simpa using (hasDerivAt_const z (1 : ℂ)).fun_add ((hasDerivAt_id z).const_mul γ)
    have hpow : HasDerivAt (fun w : ℂ ↦ (1 + γ * w) ^ (μ + 1))
        ((μ + 1) * (1 + γ * z) ^ μ * γ) z := by
      simpa [add_sub_cancel_right] using hlin.cpow_const (c := μ + 1) hz
    have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (-(2 * a * w)))
        (-(2 * a) * Complex.exp (-(2 * a * z))) z := by
      have hexp_arg : HasDerivAt (fun w : ℂ ↦ -(2 * a) * w) (-(2 * a)) z := by
        simpa using (hasDerivAt_id z).const_mul (-(2 * a))
      have hcexp := hexp_arg.cexp
      simpa [neg_mul, mul_comm] using hcexp
    have hs_arg : HasDerivAt (fun w : ℂ ↦ 2 * a / γ * (1 + γ * w)) (2 * a) z := by
      convert hlin.const_mul (2 * a / γ) using 1
      field_simp
    have hlag : HasDerivAt
        (fun w : ℂ ↦ (genLaguerre ℂ (μ + 1) k).eval (2 * a / γ * (1 + γ * w)))
        ((genLaguerre ℂ (μ + 1) k).derivative.eval (2 * a / γ * (1 + γ * z)) * (2 * a)) z := by
      simpa only [Function.comp_def] using
        ((genLaguerre ℂ (μ + 1) k).hasDerivAt (2 * a / γ * (1 + γ * z))).comp z hs_arg
    have hprod1 : HasDerivAt
        (fun w : ℂ ↦ γ ^ k * (k ! : ℂ) * (1 + γ * w) ^ (μ + 1) * Complex.exp (-(2 * a * w)))
        (γ ^ k * (k ! : ℂ) * (((μ + 1) * (1 + γ * z) ^ μ * γ) * Complex.exp (-(2 * a * z)) +
          (1 + γ * z) ^ (μ + 1) * (-(2 * a) * Complex.exp (-(2 * a * z))))) z := by
      convert ((hpow.const_mul (γ ^ k * (k ! : ℂ))).fun_mul hexp) using 1
      ring
    have hprod2 := hprod1.fun_mul hlag
    rw [(hprod2.congr_of_eventuallyEq h_eq).deriv]
    have hv_ne : 1 + γ * z ≠ 0 := Complex.slitPlane_ne_zero hz
    have hvpow : (1 + γ * z) ^ (μ + 1) = (1 + γ * z) ^ μ * (1 + γ * z) :=
      Complex.cpow_add _ _ hv_ne |>.trans (by simp)
    let s : ℂ := 2 * a / γ * (1 + γ * z)
    have hgs : γ * s = 2 * a * (1 + γ * z) := by dsimp [s]; field_simp
    have hlad := congrArg (eval s) (X_mul_derivative_genLaguerre_add_mul ℂ μ k)
    simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X] at hlad
    rw [hvpow, pow_succ, Nat.factorial_succ]
    push_cast
    calc
      (γ ^ k * (k ! : ℂ) * ((μ + 1) * (1 + γ * z) ^ μ * γ * Complex.exp (-(2 * a * z)) +
            (1 + γ * z) ^ μ * (1 + γ * z) * (-(2 * a) * Complex.exp (-(2 * a * z))))) *
            (genLaguerre ℂ (μ + 1) k).eval s +
          γ ^ k * (k ! : ℂ) * ((1 + γ * z) ^ μ * (1 + γ * z)) * Complex.exp (-(2 * a * z)) *
            ((genLaguerre ℂ (μ + 1) k).derivative.eval s * (2 * a))
          = γ ^ k * (k ! : ℂ) * (1 + γ * z) ^ μ * Complex.exp (-(2 * a * z)) *
              (((μ + 1) * γ - 2 * a * (1 + γ * z)) * (genLaguerre ℂ (μ + 1) k).eval s +
                (2 * a * (1 + γ * z)) * (genLaguerre ℂ (μ + 1) k).derivative.eval s) := by ring
      _ = γ ^ k * γ * (k ! : ℂ) * (1 + γ * z) ^ μ * Complex.exp (-(2 * a * z)) *
            (s * (genLaguerre ℂ (μ + 1) k).derivative.eval s +
              (μ + 1 - s) * (genLaguerre ℂ (μ + 1) k).eval s) := by
            rw [← hgs]; ring
      _ = γ ^ k * γ * (k ! : ℂ) * (1 + γ * z) ^ μ * Complex.exp (-(2 * a * z)) *
            (((k : ℂ) + 1) * (genLaguerre ℂ μ (k + 1)).eval s) := by rw [hlad]
      _ = γ ^ k * γ * (((k : ℂ) + 1) * (k ! : ℂ)) * (1 + γ * z) ^ μ * Complex.exp (-(2 * a * z)) *
            (genLaguerre ℂ μ (k + 1)).eval s := by ring

end LaguerreRodrigues

end Polynomial

namespace NikiforovUvarov

section AnalyticNU

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Pointwise analytic Nikiforov--Uvarov gauge identity via `HasDerivAt`: under $\Sigma = \theta y$
with $\sigma \theta' = \pi \theta$ and
$\sigma \theta'' + \sigma' \theta' = \pi' \theta + \pi \theta'$,
the differential operator $\sigma^2 \Sigma'' + \sigma \tilde{\tau} \Sigma' + \tilde{\sigma} \Sigma$
factors as $\theta \bigl(\sigma (\sigma y'' + (\tilde{\tau} + 2\pi) y') + \bar{\sigma} y\bigr)$. -/
theorem hasDerivAt_gauge {σ tauTilde sigmaTilde piFun θ θ' y y' : 𝕜 → 𝕜}
    {z σ' pi' θ'' y'' : 𝕜}
    (hθ : HasDerivAt θ (θ' z) z) (hθ' : HasDerivAt θ' θ'' z)
    (hy : HasDerivAt y (y' z) z) (hy' : HasDerivAt y' y'' z)
    (hlog : σ z * θ' z = piFun z * θ z)
    (hlog' : σ z * θ'' + σ' * θ' z = pi' * θ z + piFun z * θ' z) :
    HasDerivAt (fun t ↦ θ t * y t) (θ' z * y z + θ z * y' z) z ∧
      HasDerivAt (fun t ↦ θ' t * y t + θ t * y' t)
        (θ'' * y z + 2 * θ' z * y' z + θ z * y'') z ∧
      σ z ^ 2 * (θ'' * y z + 2 * θ' z * y' z + θ z * y'') +
          σ z * tauTilde z * (θ' z * y z + θ z * y' z) + sigmaTilde z * (θ z * y z) =
        θ z * (σ z * (σ z * y'' + (tauTilde z + 2 * piFun z) * y' z) +
          (sigmaTilde z + piFun z ^ 2 + piFun z * (tauTilde z - σ') + pi' * σ z) * y z) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using hθ.fun_mul hy
  · convert (hθ'.fun_mul hy).fun_add (hθ.fun_mul hy') using 1; ring
  · have hθ'' : σ z ^ 2 * θ'' = (pi' * σ z + piFun z ^ 2 - piFun z * σ') * θ z := by
      calc
        σ z ^ 2 * θ'' = σ z * (σ z * θ'') := by ring
        _ = σ z * (pi' * θ z + piFun z * θ' z - σ' * θ' z) := by linear_combination σ z * hlog'
        _ = pi' * σ z * θ z + (piFun z - σ') * (σ z * θ' z) := by ring
        _ = pi' * σ z * θ z + (piFun z - σ') * (piFun z * θ z) := by rw [hlog]
        _ = (pi' * σ z + piFun z ^ 2 - piFun z * σ') * θ z := by ring
    linear_combination (y z * hθ'') + (tauTilde z * y z + 2 * σ z * y' z) * hlog

/-- Reduction of the Nikiforov--Uvarov hypergeometric-type equation: if $\bar{\sigma}(z) = \lambda
\sigma(z)$ and $y$ satisfies $\sigma(z) y'' + (\tilde{\tau}(z) + 2\pi(z)) y' + \lambda y(z) = 0$,
then $\Sigma = \theta y$ satisfies $\sigma(z)^2 \Sigma'' + \sigma(z)\tilde{\tau}(z)\Sigma' +
\tilde{\sigma}(z)\Sigma = 0$. -/
theorem hasDerivAt_hypergeometric_reduction {σ tauTilde sigmaTilde piFun θ θ' y y' : 𝕜 → 𝕜}
    {z σ' pi' θ'' y'' lam : 𝕜}
    (hθ : HasDerivAt θ (θ' z) z) (hθ' : HasDerivAt θ' θ'' z)
    (hy : HasDerivAt y (y' z) z) (hy' : HasDerivAt y' y'' z)
    (hlog : σ z * θ' z = piFun z * θ z)
    (hlog' : σ z * θ'' + σ' * θ' z = pi' * θ z + piFun z * θ' z)
    (hdiv : sigmaTilde z + piFun z ^ 2 + piFun z * (tauTilde z - σ') + pi' * σ z = lam * σ z)
    (hode : σ z * y'' + (tauTilde z + 2 * piFun z) * y' z + lam * y z = 0) :
    σ z ^ 2 * (θ'' * y z + 2 * θ' z * y' z + θ z * y'') +
      σ z * tauTilde z * (θ' z * y z + θ z * y' z) + sigmaTilde z * (θ z * y z) = 0 := by
  have hg := (hasDerivAt_gauge (σ := σ) (tauTilde := tauTilde) (sigmaTilde := sigmaTilde)
    hθ hθ' hy hy' hlog hlog').2.2
  rw [hg, hdiv]
  calc
    θ z * (σ z * (σ z * y'' + (tauTilde z + 2 * piFun z) * y' z) + lam * σ z * y z)
        = θ z * σ z * (σ z * y'' + (tauTilde z + 2 * piFun z) * y' z + lam * y z) := by ring
    _ = 0 := by rw [hode, mul_zero]

end AnalyticNU

section RodriguesODE

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
private lemma hasDerivAt_quadratic (c₂ c₁ c₀ z : 𝕜) :
    HasDerivAt (fun t ↦ c₂ * t ^ 2 + c₁ * t + c₀) (2 * c₂ * z + c₁) z := by
  have h1 : HasDerivAt (fun t ↦ c₂ * t ^ 2) (2 * c₂ * z) z := by
    convert (hasDerivAt_pow 2 z).const_mul c₂ using 1
    simp; ring
  have h2 : HasDerivAt (fun t ↦ c₁ * t) c₁ z := by
    simpa using (hasDerivAt_id z).const_mul c₁
  convert (h1.fun_add h2).fun_add (hasDerivAt_const z c₀) using 1
  simp

omit [CharZero 𝕜] in
private lemma hasDerivAt_quadratic_deriv (c₂ c₁ z : 𝕜) :
    HasDerivAt (fun t ↦ 2 * c₂ * t + c₁) (2 * c₂) z := by
  have h1 : HasDerivAt (fun t ↦ 2 * c₂ * t) (2 * c₂) z := by
    simpa using (hasDerivAt_id z).const_mul (2 * c₂)
  convert h1.fun_add (hasDerivAt_const z c₁) using 1
  simp

omit [CharZero 𝕜] in
private lemma hasDerivAt_linear (d₁ d₀ z : 𝕜) :
    HasDerivAt (fun t ↦ d₁ * t + d₀) d₁ z := by
  have h1 : HasDerivAt (fun t ↦ d₁ * t) d₁ z := by
    simpa using (hasDerivAt_id z).const_mul d₁
  convert h1.fun_add (hasDerivAt_const z d₀) using 1
  simp

omit [CharZero 𝕜] in
private lemma contDiffOn_iteratedDeriv_of_isOpen {n m : ℕ} {f : 𝕜 → 𝕜} {U : Set 𝕜}
    (hU : IsOpen U) (hf : ContDiffOn 𝕜 ((n + m : ℕ) : WithTop ℕ∞) f U) :
    ContDiffOn 𝕜 (m : WithTop ℕ∞) (iteratedDeriv n f) U := by
  induction n generalizing f with
  | zero => simpa using hf
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have hf' : ContDiffOn 𝕜 ((k + m : ℕ) : WithTop ℕ∞) (deriv f) U := by
      refine hf.deriv_of_isOpen hU ?_
      exact_mod_cast (by omega : k + m + 1 ≤ k + 1 + m)
    exact ih hf'

private lemma rodrigues_weight_iterated_ode {c₂ c₁ c₀ d₁ d₀ : 𝕜} {ρ : 𝕜 → 𝕜} {U : Set 𝕜}
    (hU : IsOpen U) (n : ℕ) (hρ : ContDiffOn 𝕜 ((n + 2 : ℕ) : WithTop ℕ∞) ρ U)
    (hpearson : ∀ z ∈ U,
      (c₂ * z ^ 2 + c₁ * z + c₀) * deriv ρ z =
        ((d₁ * z + d₀) - (2 * c₂ * z + c₁)) * ρ z) :
    ∀ m : ℕ, m ≤ n + 1 → ∀ z ∈ U,
      let σ := fun t ↦ c₂ * t ^ 2 + c₁ * t + c₀
      let τ := fun t ↦ d₁ * t + d₀
      let w := fun t ↦ σ t ^ n * ρ t
      σ z * iteratedDeriv (m + 1) w z =
        (τ z + ((n : 𝕜) - 1 - (m : 𝕜)) * (2 * c₂ * z + c₁)) * iteratedDeriv m w z +
          (m : 𝕜) * (d₁ + ((n : 𝕜) - 1 - ((m : 𝕜) - 1) / 2) * (2 * c₂)) *
            (if m = 0 then 0 else iteratedDeriv (m - 1) w z) := by
  let σ : 𝕜 → 𝕜 := fun t ↦ c₂ * t ^ 2 + c₁ * t + c₀
  let τ : 𝕜 → 𝕜 := fun t ↦ d₁ * t + d₀
  let w : 𝕜 → 𝕜 := fun t ↦ σ t ^ n * ρ t
  have hw_smooth : ContDiffOn 𝕜 ((n + 2 : ℕ) : WithTop ℕ∞) w U := by
    refine ContDiffOn.mul ?_ hρ
    exact (ContDiff.contDiffOn (by fun_prop)).pow n
  have hbase : ∀ z ∈ U,
      σ z * deriv w z = (τ z + ((n : 𝕜) - 1) * (2 * c₂ * z + c₁)) * w z := by
    intro z hz
    have hσd : HasDerivAt σ (2 * c₂ * z + c₁) z := hasDerivAt_quadratic c₂ c₁ c₀ z
    have hρd : DifferentiableAt 𝕜 ρ z :=
      (hρ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have hwd : HasDerivAt w
        ((n : 𝕜) * σ z ^ (n - 1) * (2 * c₂ * z + c₁) * ρ z + σ z ^ n * deriv ρ z) z := by
      convert (hσd.pow n).fun_mul hρd.hasDerivAt using 1
    rw [hwd.deriv]
    cases n with
    | zero =>
      have hp := hpearson z hz
      simp only [Nat.cast_zero, pow_zero, zero_mul, zero_add, one_mul, zero_sub] at hp ⊢
      linear_combination hp
    | succ k =>
      have hpow' : σ z * σ z ^ k = σ z ^ (k + 1) := by rw [pow_succ']
      have hp := hpearson z hz
      dsimp only [w]
      calc
        σ z * (((k + 1 : ℕ) : 𝕜) * σ z ^ k * (2 * c₂ * z + c₁) * ρ z +
            σ z ^ (k + 1) * deriv ρ z)
            = ((k + 1 : ℕ) : 𝕜) * (σ z * σ z ^ k) * (2 * c₂ * z + c₁) * ρ z +
                σ z ^ (k + 1) * (σ z * deriv ρ z) := by ring
        _ = ((k + 1 : ℕ) : 𝕜) * σ z ^ (k + 1) * (2 * c₂ * z + c₁) * ρ z +
              σ z ^ (k + 1) * ((τ z - (2 * c₂ * z + c₁)) * ρ z) := by rw [hpow', hp]
        _ = (τ z + (((k + 1 : ℕ) : 𝕜) - 1) * (2 * c₂ * z + c₁)) *
              (σ z ^ (k + 1) * ρ z) := by ring
  intro m
  induction m with
  | zero =>
    intro _ z hz
    simpa [iteratedDeriv_zero, iteratedDeriv_one] using hbase z hz
  | succ k ih =>
    intro hk z hz
    have hk_le : k ≤ n + 1 := Nat.le_of_succ_le hk
    have hnhds : U ∈ 𝓝 z := hU.mem_nhds hz
    have h_eq :
        (fun t ↦ σ t * iteratedDeriv (k + 1) w t) =ᶠ[𝓝 z]
          (fun t ↦ (τ t + ((n : 𝕜) - 1 - (k : 𝕜)) * (2 * c₂ * t + c₁)) * iteratedDeriv k w t +
            (k : 𝕜) * (d₁ + ((n : 𝕜) - 1 - ((k : 𝕜) - 1) / 2) * (2 * c₂)) *
              (if k = 0 then 0 else iteratedDeriv (k - 1) w t)) := by
      filter_upwards [hnhds] with t ht
      exact ih hk_le t ht
    have hw_id : IteratedDifferentiableAt 𝕜 (n + 2) w z :=
      (hw_smooth.contDiffAt hnhds).iteratedDifferentiableAt
    have hwk1 : DifferentiableAt 𝕜 (iteratedDeriv (k + 1) w) z :=
      hw_id.differentiableAt_iteratedDeriv (by omega)
    have hwk : DifferentiableAt 𝕜 (iteratedDeriv k w) z :=
      hw_id.differentiableAt_iteratedDeriv (by omega)
    have hlhs : HasDerivAt (fun t ↦ σ t * iteratedDeriv (k + 1) w t)
        ((2 * c₂ * z + c₁) * iteratedDeriv (k + 1) w z +
          σ z * iteratedDeriv (k + 2) w z) z := by
      have hd := (hasDerivAt_quadratic c₂ c₁ c₀ z).fun_mul hwk1.hasDerivAt
      simpa [iteratedDeriv_succ, σ] using hd
    let c_const : 𝕜 := (k : 𝕜) * (d₁ + ((n : 𝕜) - 1 - ((k : 𝕜) - 1) / 2) * (2 * c₂))
    have hcoeff_d : HasDerivAt (fun t ↦ τ t + ((n : 𝕜) - 1 - (k : 𝕜)) * (2 * c₂ * t + c₁))
        (d₁ + ((n : 𝕜) - 1 - (k : 𝕜)) * (2 * c₂)) z := by
      convert (hasDerivAt_linear d₁ d₀ z).fun_add
        ((hasDerivAt_quadratic_deriv c₂ c₁ z).const_mul ((n : 𝕜) - 1 - (k : 𝕜))) using 1
    have hrhs : HasDerivAt (fun t ↦
          (τ t + ((n : 𝕜) - 1 - (k : 𝕜)) * (2 * c₂ * t + c₁)) * iteratedDeriv k w t +
            c_const * (if k = 0 then 0 else iteratedDeriv (k - 1) w t))
        ((d₁ + ((n : 𝕜) - 1 - (k : 𝕜)) * (2 * c₂)) * iteratedDeriv k w z +
          (τ z + ((n : 𝕜) - 1 - (k : 𝕜)) * (2 * c₂ * z + c₁)) * iteratedDeriv (k + 1) w z +
          c_const * (if k = 0 then 0 else iteratedDeriv k w z)) z := by
      have hterm1 := hcoeff_d.fun_mul hwk.hasDerivAt
      rw [← iteratedDeriv_succ] at hterm1
      have hterm2 : HasDerivAt (fun t ↦ c_const * (if k = 0 then 0 else iteratedDeriv (k - 1) w t))
          (c_const * (if k = 0 then 0 else iteratedDeriv k w z)) z := by
        by_cases hk0 : k = 0
        · subst hk0; simpa using hasDerivAt_const z (0 : 𝕜)
        · simp only [hk0, ↓reduceIte]
          have hd' : HasDerivAt (iteratedDeriv (k - 1) w) (iteratedDeriv k w z) z := by
            have hda := (hw_id.differentiableAt_iteratedDeriv (k := k - 1) (by omega)).hasDerivAt
            rwa [← iteratedDeriv_succ, show k - 1 + 1 = k by omega] at hda
          exact hd'.const_mul c_const
      exact hterm1.fun_add hterm2
    have hderiv_eq := ((hlhs.congr_of_eventuallyEq h_eq.symm).deriv).symm.trans hrhs.deriv
    have hclean :
        σ z * iteratedDeriv (k + 1 + 1) w z =
          (τ z + ((n : 𝕜) - 1 - ((k + 1 : ℕ) : 𝕜)) * (2 * c₂ * z + c₁)) *
              iteratedDeriv (k + 1) w z +
            ((k + 1 : ℕ) : 𝕜) *
              (d₁ + ((n : 𝕜) - 1 - (((k + 1 : ℕ) : 𝕜) - 1) / 2) * (2 * c₂)) *
              iteratedDeriv k w z := by
      by_cases hk0 : k = 0
      · subst hk0
        simp only [Nat.cast_zero, ↓reduceIte, zero_mul, add_zero, c_const] at hderiv_eq
        push_cast
        linear_combination hderiv_eq
      · simp only [hk0, ↓reduceIte, c_const] at hderiv_eq
        push_cast at hderiv_eq ⊢
        linear_combination hderiv_eq
    simpa [Nat.succ_eq_add_one] using hclean

/-- **Analytic Rodrigues theorem** for Nikiforov--Uvarov hypergeometric-type differential equations:
if $\sigma(z) = c_2 z^2 + c_1 z + c_0$, $\tau(z) = d_1 z + d_0$, and $\rho$ is $C^{n+2}$ on an
open set $U \subseteq \mathbb{k}$ satisfying Pearson's equation $(\sigma \rho)' = \tau \rho$ on $U$,
then at every $z \in U$ with $\rho(z) \neq 0$, the Rodrigues function
$y_n(z) = \rho(z)^{-1} \frac{\mathrm{d}^n}{\mathrm{d}z^n}[\sigma(z)^n \rho(z)]$ solves
$\sigma(z) y_n''(z) + \tau(z) y_n'(z) + \lambda_n y_n(z) = 0$ with
$\lambda_n = -n d_1 - n(n - 1) c_2$. -/
theorem hasDerivAt_rodrigues_ode {c₂ c₁ c₀ d₁ d₀ : 𝕜} {ρ : 𝕜 → 𝕜} {U : Set 𝕜}
    (hU : IsOpen U) (n : ℕ) (hρ : ContDiffOn 𝕜 ((n + 2 : ℕ) : WithTop ℕ∞) ρ U)
    (hpearson : ∀ z ∈ U,
      (c₂ * z ^ 2 + c₁ * z + c₀) * deriv ρ z =
        ((d₁ * z + d₀) - (2 * c₂ * z + c₁)) * ρ z)
    {z : 𝕜} (hz : z ∈ U) (hρz : ρ z ≠ 0) :
    let σ := fun t ↦ c₂ * t ^ 2 + c₁ * t + c₀
    let τ := fun t ↦ d₁ * t + d₀
    let y := fun t ↦ (ρ t)⁻¹ * iteratedDeriv n (fun s ↦ σ s ^ n * ρ s) t
    let lam := -(n : 𝕜) * d₁ - (n : 𝕜) * ((n : 𝕜) - 1) * c₂
    σ z * iteratedDeriv 2 y z + τ z * deriv y z + lam * y z = 0 := by
  intro σ τ y lam
  let w : 𝕜 → 𝕜 := fun s ↦ σ s ^ n * ρ s
  let u : 𝕜 → 𝕜 := iteratedDeriv n w
  have hw_smooth : ContDiffOn 𝕜 ((n + 2 : ℕ) : WithTop ℕ∞) w U :=
    (ContDiff.contDiffOn (by fun_prop)).pow n |>.mul hρ
  have hnhds : U ∈ 𝓝 z := hU.mem_nhds hz
  have hu_smooth_on : ContDiffOn 𝕜 ((2 : ℕ) : WithTop ℕ∞) u U :=
    contDiffOn_iteratedDeriv_of_isOpen hU hw_smooth
  have hu_smooth : ContDiffAt 𝕜 ((2 : ℕ) : WithTop ℕ∞) u z := hu_smooth_on.contDiffAt hnhds
  have hρ_smooth : ContDiffAt 𝕜 ((2 : ℕ) : WithTop ℕ∞) ρ z :=
    (hρ.contDiffAt hnhds).of_le (by exact_mod_cast (by omega : 2 ≤ n + 2))
  have hy_smooth : ContDiffAt 𝕜 ((2 : ℕ) : WithTop ℕ∞) y z :=
    (hρ_smooth.inv hρz).mul hu_smooth
  have hρ_id : IteratedDifferentiableAt 𝕜 2 ρ z := hρ_smooth.iteratedDifferentiableAt
  have hy_id : IteratedDifferentiableAt 𝕜 2 y z := hy_smooth.iteratedDifferentiableAt
  have hρ0 : DifferentiableAt 𝕜 ρ z := hρ_id.differentiableAt (by omega)
  have hρ1 : DifferentiableAt 𝕜 (deriv ρ) z := by
    rw [← iteratedDeriv_one]
    exact hρ_id.differentiableAt_iteratedDeriv (k := 1) (by omega)
  have hy0 : DifferentiableAt 𝕜 y z := hy_id.differentiableAt (by omega)
  have hy1 : DifferentiableAt 𝕜 (deriv y) z := by
    rw [← iteratedDeriv_one]
    exact hy_id.differentiableAt_iteratedDeriv (k := 1) (by omega)
  have hρ_ne : ∀ᶠ t in 𝓝 z, ρ t ≠ 0 :=
    hρ_smooth.continuousAt.eventually_ne hρz
  have hy_eq : u =ᶠ[𝓝 z] (fun t ↦ ρ t * y t) := by
    filter_upwards [hρ_ne] with t ht
    simp only [y, u, w, σ]
    field_simp
  have hu' : deriv u z = deriv ρ z * y z + ρ z * deriv y z :=
    ((hρ0.hasDerivAt.fun_mul hy0.hasDerivAt).congr_of_eventuallyEq hy_eq).deriv
  have h_eq' : deriv u =ᶠ[𝓝 z] (fun t ↦ deriv ρ t * y t + ρ t * deriv y t) := by
    have hρ_ev : ∀ᶠ t in 𝓝 z, DifferentiableAt 𝕜 ρ t :=
      (hρ_id.eventually).mono fun _ h ↦ h.differentiableAt le_rfl
    have hy_ev : ∀ᶠ t in 𝓝 z, DifferentiableAt 𝕜 y t :=
      (hy_id.eventually).mono fun _ h ↦ h.differentiableAt le_rfl
    have hu_ev : ∀ᶠ t in 𝓝 z, u =ᶠ[𝓝 t] (fun s ↦ ρ s * y s) :=
      eventually_eventually_nhds.mpr hy_eq
    filter_upwards [hρ_ev, hy_ev, hu_ev] with t hρt hyt hts
    exact ((hρt.hasDerivAt.fun_mul hyt.hasDerivAt).congr_of_eventuallyEq hts).deriv
  have hu'' : iteratedDeriv 2 u z =
      iteratedDeriv 2 ρ z * y z + 2 * deriv ρ z * deriv y z + ρ z * iteratedDeriv 2 y z := by
    have hd_prod : HasDerivAt (fun t ↦ deriv ρ t * y t + ρ t * deriv y t)
        (iteratedDeriv 2 ρ z * y z + 2 * deriv ρ z * deriv y z + ρ z * iteratedDeriv 2 y z) z := by
      have h1 := hρ1.hasDerivAt.fun_mul hy0.hasDerivAt
      have h2 := hρ0.hasDerivAt.fun_mul hy1.hasDerivAt
      convert h1.fun_add h2 using 1
      simp only [iteratedDeriv_succ, iteratedDeriv_zero]
      ring
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hd_prod.congr_of_eventuallyEq h_eq').deriv
  have hpearson_nhds :
      (fun t ↦ (c₂ * t ^ 2 + c₁ * t + c₀) * deriv ρ t) =ᶠ[𝓝 z]
        (fun t ↦ ((d₁ * t + d₀) - (2 * c₂ * t + c₁)) * ρ t) := by
    filter_upwards [hnhds] with t ht
    exact hpearson t ht
  have hpearson' :
      (2 * c₂ * z + c₁) * deriv ρ z + σ z * iteratedDeriv 2 ρ z =
        (d₁ - 2 * c₂) * ρ z + (τ z - (2 * c₂ * z + c₁)) * deriv ρ z := by
    have hl := (hasDerivAt_quadratic c₂ c₁ c₀ z).fun_mul hρ1.hasDerivAt
    have hr := ((hasDerivAt_linear d₁ d₀ z).fun_sub (hasDerivAt_quadratic_deriv c₂ c₁ z)).fun_mul
      hρ0.hasDerivAt
    have heq := (hl.congr_of_eventuallyEq hpearson_nhds.symm).deriv.symm.trans hr.deriv
    simpa [iteratedDeriv_succ, iteratedDeriv_one, σ, τ] using heq
  have hrod := rodrigues_weight_iterated_ode hU n hρ hpearson (n + 1) le_rfl z hz
  have hu_rod :
      σ z * iteratedDeriv 2 u z =
        (τ z - 2 * (2 * c₂ * z + c₁)) * deriv u z +
          ((n : 𝕜) + 1) * (d₁ + ((n : 𝕜) - 2) * c₂) * u z := by
    have hn0 : n + 1 ≠ 0 := Nat.succ_ne_zero n
    simp only [hn0, ↓reduceIte, Nat.add_sub_cancel] at hrod
    have h1 : iteratedDeriv (n + 1 + 1) w z = iteratedDeriv 2 u z := by
      simp only [u, iteratedDeriv_succ, iteratedDeriv_zero]
    have h2 : iteratedDeriv (n + 1) w z = deriv u z := by
      simp only [u, iteratedDeriv_succ]
    rw [h1, h2] at hrod
    have hcoeff1 : τ z + ((n : 𝕜) - 1 - ((n + 1 : ℕ) : 𝕜)) * (2 * c₂ * z + c₁) =
        τ z - 2 * (2 * c₂ * z + c₁) := by push_cast; ring
    have hcoeff2 : ((n + 1 : ℕ) : 𝕜) *
        (d₁ + ((n : 𝕜) - 1 - (((n + 1 : ℕ) : 𝕜) - 1) / 2) * (2 * c₂)) =
        ((n : 𝕜) + 1) * (d₁ + ((n : 𝕜) - 2) * c₂) := by push_cast; ring
    rw [hcoeff1, hcoeff2] at hrod
    exact hrod
  have hu_self : u z = ρ z * y z := by
    simp only [y, u, w, σ]
    field_simp
  have hmain : ρ z * (σ z * iteratedDeriv 2 y z + τ z * deriv y z + lam * y z) = 0 := by
    have hp0 := hpearson z hz
    dsimp only [lam, σ, τ] at hu_rod hu'' hu' hu_self hpearson' hp0 ⊢
    linear_combination hu_rod - σ z * hu'' + (τ z - 2 * (2 * c₂ * z + c₁)) * hu' +
      ((n : 𝕜) + 1) * (d₁ + ((n : 𝕜) - 2) * c₂) * hu_self - y z * hpearson' -
      2 * deriv y z * hp0
  rcases mul_eq_zero.mp hmain with hρ0_eq | hode
  · exact absurd hρ0_eq hρz
  · exact hode

end RodriguesODE

end NikiforovUvarov
