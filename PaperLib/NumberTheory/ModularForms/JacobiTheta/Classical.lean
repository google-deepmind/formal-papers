module

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.CosineTheta
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.TrigTheta

import Mathlib.Analysis.Complex.UpperHalfPlane.Exp

/-!
# Classical Whittaker–Watson Jacobi Theta Functions $\theta_1, \theta_2, \theta_4$

This module develops the classical $\pi$-periodic / $\pi$-antiperiodic Jacobi theta functions
$\theta_1(z, \tau)$, $\theta_2(z, \tau)$, and $\theta_4(z, \tau)$ (with nome
$q = e^{i\pi\tau}$ for $\tau \in \mathbb{H}$) bridging directly to `jacobiTheta₁`,
`Real.jacobiTheta₂Cos`, `UpperHalfPlane.jacobiOddTheta`, and Mathlib's `jacobiTheta₂`, establishing:

1. **Definitions, bridges, and trigonometric / exponential series**:
   - `UpperHalfPlane.thetaOne`: $\theta_1(z, \tau) = -\vartheta(\tau, z / \pi)$ bridged to
     `jacobiTheta₁ z τ` (`UpperHalfPlane.thetaOne_eq_jacobiTheta₁`), together with its integer
     exponential series and sine series
     $2\sum_{n=0}^\infty (-1)^n q^{(n+1/2)^2} \sin((2n+1)z)$.
   - `UpperHalfPlane.thetaTwo`: $\theta_2(z, \tau) = \theta_1(z + \pi / 2, \tau)$ together with
     its integer exponential series and cosine series
     $2\sum_{n=0}^\infty q^{(n+1/2)^2} \cos((2n+1)z)$.
   - `UpperHalfPlane.thetaFour`: $\theta_4(z, \tau) = \theta(z / \pi + 1 / 2, \tau)$ bridged on the
     real and imaginary axes to `Real.jacobiTheta₂Cos`
     (`UpperHalfPlane.thetaFour_imagAxis_eq_jacobiTheta₂Cos`), together with its integer
     exponential series and cosine series $1 + 2\sum_{n=1}^\infty (-1)^n q^{n^2} \cos(2nz)$.
2. **Holomorphicity, symmetries, quasi-periodicity, and zero loci**:
   - Entirety in $z$, parity, nonvanishing of $\theta_1'(0, \tau)$, reflection
     $\theta_1(\pi - z, \tau) = \theta_1(z, \tau)$, conjugation formulas on the imaginary axis
     $\mathrm{Re}\,\tau = 0$, $\pi$-(anti)periodicity, $\pi\tau$-quasi-periodicity, and exact zero
     lattices.
   - The half-period shift relation
     $\theta_1(z, \tau) = -i e^{iz + \pi i \tau / 4} \theta_4(z + \pi\tau/2, \tau)$.
3. **Jacobi's imaginary transformation and real-axis positivity**:
   - General $S$-transformation (`UpperHalfPlane.thetaOne_S_transform`) and specialization on the
     imaginary axis (`UpperHalfPlane.thetaOne_imag_transform`): for $\lambda > 0$ and
     $z \in \mathbb{C}$,
     $\lambda^{-1/2} e^{z^2 / (\pi \lambda)} \theta_1(\lambda^{-1} z, i/\lambda)
       = -i \theta_1(iz, i\lambda)$.
   - Proportionality of $\theta_1(z, \tau)$ to `TauCeti.qTheta`, nonvanishing of
     $\theta_1(iy - \pi/2, \tau)$ and $\theta_1(u + iv, it)$ ($u \in (0, \pi)$), and real
     positivity of $\theta_4(y, it)$ for all $t > 0$ and $y \in \mathbb{R}$ via
     `Real.jacobiTheta₂Cos_pos`.

## Main declarations

- `UpperHalfPlane.thetaOne`, `UpperHalfPlane.thetaOne_eq_jacobiTheta₁`,
  `UpperHalfPlane.thetaTwo`, `UpperHalfPlane.thetaFour`,
  `UpperHalfPlane.thetaFour_imagAxis_eq_jacobiTheta₂Cos`, `UpperHalfPlane.imagAxis`
- `UpperHalfPlane.thetaOne_eq_two_mul_tsum_sin`, `UpperHalfPlane.thetaTwo_eq_two_mul_tsum_cos`,
  `UpperHalfPlane.thetaFour_eq_one_add_two_mul_tsum_cos`,
  `UpperHalfPlane.deriv_thetaOne_zero_ne_zero`
- `UpperHalfPlane.thetaOne_eq_thetaFour_shift`, `UpperHalfPlane.thetaOne_S_transform`,
  `UpperHalfPlane.thetaOne_imag_transform`, `UpperHalfPlane.thetaOne_eq_const_mul_exp_qTheta`,
  `UpperHalfPlane.thetaOne_imag_sub_pi_div_two_ne_zero`,
  `UpperHalfPlane.thetaOne_imagAxis_ne_zero_of_mem_Ioo`, `UpperHalfPlane.thetaFour_real_pos`

## References

* Nataliya A. Balabanova, *A Hamiltonian approach for point vortices on non-orientable surfaces
  II: the Klein bottle*, arXiv:2202.06175 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Real Topology
open scoped ComplexConjugate Real UpperHalfPlane

namespace UpperHalfPlane

/-! ### 1. Classical Jacobi Theta Functions $\theta_1, \theta_2, \theta_4$ -/

/-- The classical odd Jacobi theta function $\theta_1(z, \tau) = -\vartheta(\tau, z / \pi)$ on
the upper half-plane $\tau \in \mathbb{H}$, with nome $q = e^{i\pi\tau}$. -/
@[expose] def thetaOne (τ : ℍ) (z : ℂ) : ℂ :=
  -τ.jacobiOddTheta (z / π)

/-- Definitional unfolding of `UpperHalfPlane.thetaOne`. -/
theorem thetaOne_def (τ : ℍ) (z : ℂ) :
    τ.thetaOne z = -τ.jacobiOddTheta (z / π) :=
  rfl

/-- Exact bridge from `UpperHalfPlane.thetaOne` to `jacobiTheta₁`:
$\theta_1(z, \tau) = \theta_1(z \mid \tau)$. -/
theorem thetaOne_eq_jacobiTheta₁ (τ : ℍ) (z : ℂ) :
    τ.thetaOne z = jacobiTheta₁ z (τ : ℂ) := by
  rw [thetaOne_def, jacobiTheta₁_eq_neg_jacobiOddTheta τ.im_pos z]

/-- The classical Jacobi theta function $\theta_2(z, \tau) = \theta_1(z + \pi/2, \tau)$. -/
@[expose] def thetaTwo (τ : ℍ) (z : ℂ) : ℂ :=
  τ.thetaOne (z + π / 2)

/-- Definitional unfolding of `UpperHalfPlane.thetaTwo`. -/
theorem thetaTwo_def (τ : ℍ) (z : ℂ) :
    τ.thetaTwo z = τ.thetaOne (z + π / 2) :=
  rfl

/-- The classical Jacobi theta function
$\theta_4(z, \tau) = \sum_{n \in \mathbb{Z}} (-1)^n e^{\pi i n^2 \tau + 2 n i z}$. -/
@[expose] def thetaFour (τ : ℍ) (z : ℂ) : ℂ :=
  jacobiTheta₂ (z / π + 1 / 2) τ

/-- Definitional unfolding of `UpperHalfPlane.thetaFour`. -/
theorem thetaFour_def (τ : ℍ) (z : ℂ) :
    τ.thetaFour z = jacobiTheta₂ (z / π + 1 / 2) τ :=
  rfl

/-- Entirety of $z \mapsto \theta_1(z, \tau)$ on $\mathbb{C}$. -/
@[fun_prop]
theorem differentiable_thetaOne (τ : ℍ) : Differentiable ℂ (τ.thetaOne) := by
  rw [show τ.thetaOne = fun z ↦ jacobiTheta₁ z (τ : ℂ) from funext (thetaOne_eq_jacobiTheta₁ τ)]
  exact differentiable_jacobiTheta₁_fst τ.im_pos

/-- Nonvanishing of the derivative at the origin: $\theta_1'(0, \tau) \neq 0$. -/
theorem deriv_thetaOne_zero_ne_zero (τ : ℍ) : deriv τ.thetaOne 0 ≠ 0 := by
  rw [show τ.thetaOne = fun z ↦ jacobiTheta₁ z (τ : ℂ) from funext (thetaOne_eq_jacobiTheta₁ τ)]
  exact deriv_jacobiTheta₁_zero_ne_zero τ.im_pos

/-- Entirety of $z \mapsto \theta_2(z, \tau)$ on $\mathbb{C}$. -/
@[fun_prop]
theorem differentiable_thetaTwo (τ : ℍ) : Differentiable ℂ (τ.thetaTwo) := by
  rw [show τ.thetaTwo = fun z ↦ τ.thetaOne (z + π / 2) from funext (thetaTwo_def τ)]
  exact (differentiable_thetaOne τ).comp (differentiable_id.add_const _)

/-- Entirety of $z \mapsto \theta_4(z, \tau)$ on $\mathbb{C}$. -/
@[fun_prop]
theorem differentiable_thetaFour (τ : ℍ) : Differentiable ℂ (τ.thetaFour) := fun z ↦ by
  rw [show τ.thetaFour = fun w ↦ jacobiTheta₂ (w / (π : ℂ) + 1 / 2) τ from
    funext (thetaFour_def τ)]
  exact (differentiableAt_jacobiTheta₂_fst (z / (π : ℂ) + 1 / 2) τ.im_pos).comp z
    ((differentiableAt_id.div_const (π : ℂ)).add (differentiableAt_const (1 / 2 : ℂ)))

/-- Oddness $\theta_1(-z, \tau) = -\theta_1(z, \tau)$. -/
@[simp, grind =]
theorem thetaOne_neg (τ : ℍ) (z : ℂ) : τ.thetaOne (-z) = -τ.thetaOne z := by
  rw [thetaOne_eq_jacobiTheta₁, thetaOne_eq_jacobiTheta₁, jacobiTheta₁_neg]

/-- Vanishing at zero: $\theta_1(0, \tau) = 0$. -/
@[simp, grind =]
theorem thetaOne_zero (τ : ℍ) : τ.thetaOne 0 = 0 := by
  rw [thetaOne_eq_jacobiTheta₁, jacobiTheta₁_zero]

/-- Evenness $\theta_2(-z, \tau) = \theta_2(z, \tau)$. -/
@[simp, grind =]
theorem thetaTwo_neg (τ : ℍ) (z : ℂ) : τ.thetaTwo (-z) = τ.thetaTwo z := by
  rw [thetaTwo_def, thetaTwo_def, show -z + (π : ℂ) / 2 = -(z + (π : ℂ) / 2) + (π : ℂ) by ring]
  have hpi : (-(z + (π : ℂ) / 2) + (π : ℂ)) / (π : ℂ) = -((z + (π : ℂ) / 2) / (π : ℂ)) + 1 := by
    have hpi0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi0]
  rw [thetaOne_def, thetaOne_def, hpi, jacobiOddTheta_add_one, jacobiOddTheta_neg]
  ring

/-- Evenness $\theta_4(-z, \tau) = \theta_4(z, \tau)$. -/
@[simp, grind =]
theorem thetaFour_neg (τ : ℍ) (z : ℂ) : τ.thetaFour (-z) = τ.thetaFour z := by
  rw [thetaFour_def, thetaFour_def]
  have harg : -z / (π : ℂ) + 1 / 2 = -(z / (π : ℂ) + 1 / 2) + 1 := by ring
  rw [harg, jacobiTheta₂_add_left, jacobiTheta₂_neg_left]

/-- Derivative parity: $\theta_1'(-z, \tau) = \theta_1'(z, \tau)$. -/
theorem deriv_thetaOne_neg (τ : ℍ) (z : ℂ) :
    deriv τ.thetaOne (-z) = deriv τ.thetaOne z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ τ.thetaOne (-w)) (-deriv τ.thetaOne (-z)) z := by
    simpa only [Function.comp_def, mul_neg, mul_one] using
      (differentiable_thetaOne τ (-z)).hasDerivAt.comp z (hasDerivAt_neg z)
  have h2 : HasDerivAt (fun w : ℂ ↦ τ.thetaOne (-w)) (-deriv τ.thetaOne z) z :=
    (differentiable_thetaOne τ z).hasDerivAt.neg.congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ thetaOne_neg τ w)
  exact neg_inj.mp (h1.unique h2)

/-- Derivative parity: $\theta_2'(-z, \tau) = -\theta_2'(z, \tau)$. -/
theorem deriv_thetaTwo_neg (τ : ℍ) (z : ℂ) :
    deriv τ.thetaTwo (-z) = -deriv τ.thetaTwo z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ τ.thetaTwo (-w)) (-deriv τ.thetaTwo (-z)) z := by
    simpa only [Function.comp_def, mul_neg, mul_one] using
      (differentiable_thetaTwo τ (-z)).hasDerivAt.comp z (hasDerivAt_neg z)
  have h2 : HasDerivAt (fun w : ℂ ↦ τ.thetaTwo (-w)) (deriv τ.thetaTwo z) z :=
    (differentiable_thetaTwo τ z).hasDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ thetaTwo_neg τ w)
  have heq := h1.unique h2
  linear_combination -heq

/-- $\pi$-antiperiodicity of $\theta_1$: $\theta_1(z + \pi, \tau) = -\theta_1(z, \tau)$. -/
@[simp]
theorem thetaOne_add_pi (τ : ℍ) (z : ℂ) :
    τ.thetaOne (z + (π : ℂ)) = -τ.thetaOne z := by
  rw [thetaOne_eq_jacobiTheta₁, thetaOne_eq_jacobiTheta₁, jacobiTheta₁_add_pi τ.im_pos]

/-- $\pi$-antiperiodicity of $\theta_2$: $\theta_2(z + \pi, \tau) = -\theta_2(z, \tau)$. -/
@[simp]
theorem thetaTwo_add_pi (τ : ℍ) (z : ℂ) :
    τ.thetaTwo (z + (π : ℂ)) = -τ.thetaTwo z := by
  rw [thetaTwo_def, thetaTwo_def, add_right_comm, thetaOne_add_pi]

/-- $\pi$-periodicity of $\theta_4$: $\theta_4(z + \pi, \tau) = \theta_4(z, \tau)$. -/
@[simp]
theorem thetaFour_add_pi (τ : ℍ) (z : ℂ) :
    τ.thetaFour (z + (π : ℂ)) = τ.thetaFour z := by
  have hpi0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [thetaFour_def, thetaFour_def, show (z + (π : ℂ)) / (π : ℂ) + 1 / 2 =
    z / (π : ℂ) + 1 / 2 + 1 by field_simp [hpi0]; ring, jacobiTheta₂_add_left]

/-- $\pi$-antiperiodicity of $\theta_1'$: $\theta_1'(z + \pi, \tau) = -\theta_1'(z, \tau)$. -/
theorem deriv_thetaOne_add_pi (τ : ℍ) (z : ℂ) :
    deriv τ.thetaOne (z + (π : ℂ)) = -deriv τ.thetaOne z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ τ.thetaOne (w + (π : ℂ)))
      (deriv τ.thetaOne (z + (π : ℂ))) z := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      (differentiable_thetaOne τ (z + (π : ℂ))).hasDerivAt.comp z
        ((hasDerivAt_id z).add_const (π : ℂ))
  have h2 : HasDerivAt (fun w : ℂ ↦ τ.thetaOne (w + (π : ℂ))) (-deriv τ.thetaOne z) z :=
    (differentiable_thetaOne τ z).hasDerivAt.neg.congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ thetaOne_add_pi τ w)
  exact h1.unique h2

/-- $\pi$-antiperiodicity of $\theta_1''$: $\theta_1''(z + \pi, \tau) = -\theta_1''(z, \tau)$. -/
theorem deriv_deriv_thetaOne_add_pi (τ : ℍ) (z : ℂ) :
    deriv (deriv τ.thetaOne) (z + (π : ℂ)) = -deriv (deriv τ.thetaOne) z := by
  have hdiff : Differentiable ℂ (deriv τ.thetaOne) := fun w ↦
    ((differentiable_thetaOne τ).analyticAt w).deriv.differentiableAt
  have h1 : HasDerivAt (fun w : ℂ ↦ deriv τ.thetaOne (w + (π : ℂ)))
      (deriv (deriv τ.thetaOne) (z + (π : ℂ))) z := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      (hdiff (z + (π : ℂ))).hasDerivAt.comp z ((hasDerivAt_id z).add_const (π : ℂ))
  have h2 : HasDerivAt (fun w : ℂ ↦ deriv τ.thetaOne (w + (π : ℂ)))
      (-deriv (deriv τ.thetaOne) z) z :=
    (hdiff z).hasDerivAt.neg.congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ deriv_thetaOne_add_pi τ w)
  exact h1.unique h2

/-- Quasi-periodicity of $\theta_1$ under shift by $\pi\tau$:
$\theta_1(z + \pi\tau, \tau) = -e^{-2iz - \pi i \tau} \theta_1(z, \tau)$. -/
theorem thetaOne_add_pi_mul_tau (τ : ℍ) (z : ℂ) :
    τ.thetaOne (z + (π : ℂ) * (τ : ℂ)) =
      -cexp (-2 * Complex.I * z - (π : ℂ) * Complex.I * (τ : ℂ)) * τ.thetaOne z := by
  rw [thetaOne_eq_jacobiTheta₁, thetaOne_eq_jacobiTheta₁, jacobiTheta₁_add_pi_mul_tau τ.im_pos]
  have harg : -(π : ℂ) * Complex.I * (τ : ℂ) - 2 * Complex.I * z =
      -2 * Complex.I * z - (π : ℂ) * Complex.I * (τ : ℂ) := by ring
  rw [harg]

/-- Periodicity of $\theta_1' / \theta_1$ under shift by $\pi$. -/
theorem logDeriv_thetaOne_add_pi (τ : ℍ) (z : ℂ) :
    logDeriv τ.thetaOne (z + (π : ℂ)) = logDeriv τ.thetaOne z := by
  simp [logDeriv_apply, deriv_thetaOne_add_pi]

/-- Quasi-periodicity of $\theta_1' / \theta_1$ under shift by $\pi\tau$:
$\frac{\theta_1'(z + \pi\tau, \tau)}{\theta_1(z + \pi\tau, \tau)}
  = -2i + \frac{\theta_1'(z, \tau)}{\theta_1(z, \tau)}$ away from the zeros of $\theta_1$. -/
theorem logDeriv_thetaOne_add_pi_mul_tau (τ : ℍ) {z : ℂ} (hz : τ.thetaOne z ≠ 0) :
    logDeriv τ.thetaOne (z + (π : ℂ) * (τ : ℂ)) =
      -2 * Complex.I + logDeriv τ.thetaOne z := by
  set E : ℂ → ℂ := fun w ↦ -cexp (-2 * Complex.I * w - (π : ℂ) * Complex.I * (τ : ℂ))
  have hE : HasDerivAt E (-2 * Complex.I * E z) z := by
    have hlin : HasDerivAt (fun w : ℂ ↦ -2 * Complex.I * w - (π : ℂ) * Complex.I * (τ : ℂ))
        (-2 * Complex.I) z := by
      simpa using ((hasDerivAt_id z).const_mul (-2 * Complex.I)).sub_const
        ((π : ℂ) * Complex.I * (τ : ℂ))
    convert hlin.cexp.neg using 1
    simp only [E]
    ring
  have hprod : HasDerivAt (fun w ↦ E w * τ.thetaOne w)
      (-2 * Complex.I * E z * τ.thetaOne z + E z * deriv τ.thetaOne z) z :=
    hE.mul (differentiable_thetaOne τ z).hasDerivAt
  have hcomp : HasDerivAt (fun w : ℂ ↦ τ.thetaOne (w + (π : ℂ) * (τ : ℂ)))
      (deriv τ.thetaOne (z + (π : ℂ) * (τ : ℂ))) z := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      (differentiable_thetaOne τ (z + (π : ℂ) * (τ : ℂ))).hasDerivAt.comp z
        ((hasDerivAt_id z).add_const ((π : ℂ) * (τ : ℂ)))
  have hderiv : deriv τ.thetaOne (z + (π : ℂ) * (τ : ℂ)) =
      E z * (-2 * Complex.I * τ.thetaOne z + deriv τ.thetaOne z) := by
    have heq := hcomp.unique (hprod.congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ thetaOne_add_pi_mul_tau τ w))
    linear_combination heq
  have hEne : E z ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
  rw [logDeriv_apply, logDeriv_apply, hderiv, thetaOne_add_pi_mul_tau,
    show -cexp (-2 * Complex.I * z - (π : ℂ) * Complex.I * (τ : ℂ)) = E z from rfl]
  field_simp [hEne, hz]

/-- Exact zero locus of $\theta_1(z, \tau)$: $\theta_1(z, \tau) = 0 \iff z / \pi \in
\mathbb{Z}\tau + \mathbb{Z}$. -/
theorem thetaOne_eq_zero_iff (τ : ℍ) (z : ℂ) :
    τ.thetaOne z = 0 ↔ z / (π : ℂ) ∈ τ.periodPair.lattice := by
  rw [thetaOne_eq_jacobiTheta₁, jacobiTheta₁_eq_zero_iff τ.im_pos]

/-- Reflection symmetry $\theta_1(\pi - z, \tau) = \theta_1(z, \tau)$. -/
@[simp]
theorem thetaOne_pi_sub (τ : ℍ) (z : ℂ) :
    τ.thetaOne ((π : ℂ) - z) = τ.thetaOne z := by
  rw [show (π : ℂ) - z = -z + (π : ℂ) by ring, thetaOne_add_pi, thetaOne_neg, neg_neg]

/-- Oddness of logarithmic derivative:
$\frac{\theta_1'(-z, \tau)}{\theta_1(-z, \tau)} = -\frac{\theta_1'(z, \tau)}{\theta_1(z, \tau)}$. -/
theorem logDeriv_thetaOne_neg (τ : ℍ) (z : ℂ) :
    logDeriv τ.thetaOne (-z) = -logDeriv τ.thetaOne z := by
  rw [logDeriv_apply, logDeriv_apply, deriv_thetaOne_neg, thetaOne_neg, div_neg]

/-- Reflection law for logarithmic derivative:
$\frac{\theta_1'(\pi - z, \tau)}{\theta_1(\pi - z, \tau)} =
-\frac{\theta_1'(z, \tau)}{\theta_1(z, \tau)}$. -/
theorem logDeriv_thetaOne_pi_sub (τ : ℍ) (z : ℂ) :
    logDeriv τ.thetaOne ((π : ℂ) - z) = -logDeriv τ.thetaOne z := by
  rw [show (π : ℂ) - z = -z + (π : ℂ) by ring, logDeriv_thetaOne_add_pi, logDeriv_thetaOne_neg]

/-- Exact zero locus of $\theta_2(z, \tau)$: $\theta_2(z, \tau) = 0 \iff (z + \pi/2) / \pi \in
\mathbb{Z}\tau + \mathbb{Z}$. -/
theorem thetaTwo_eq_zero_iff (τ : ℍ) (z : ℂ) :
    τ.thetaTwo z = 0 ↔ (z + (π : ℂ) / 2) / (π : ℂ) ∈ τ.periodPair.lattice :=
  thetaOne_eq_zero_iff τ (z + (π : ℂ) / 2)

/-- Exact zero locus of $\theta_4(z, \tau)$: $\theta_4(z, \tau) = 0 \iff z / \pi + 1 + \tau/2 \in
\mathbb{Z}\tau + \mathbb{Z}$. -/
theorem thetaFour_eq_zero_iff (τ : ℍ) (z : ℂ) :
    τ.thetaFour z = 0 ↔ z / (π : ℂ) + 1 + (τ : ℂ) / 2 ∈ τ.periodPair.lattice := by
  rw [thetaFour_def, jacobiTheta₂_eq_zero_iff τ.im_pos]
  have heq : z / (π : ℂ) + 1 / 2 + (1 + (τ : ℂ)) / 2 = z / (π : ℂ) + 1 + (τ : ℂ) / 2 := by ring
  change z / (π : ℂ) + 1 / 2 + (1 + (τ : ℂ)) / 2 ∈
      (UpperHalfPlane.periodPair ⟨(τ : ℂ), τ.im_pos⟩).lattice ↔ _
  rw [heq]

/-- Half-period shift identity connecting $\theta_1$ and $\theta_4$:
$\theta_1(z, \tau) = -i e^{iz + \pi i \tau / 4} \theta_4(z + \pi\tau/2, \tau)$. -/
theorem thetaOne_eq_thetaFour_shift (τ : ℍ) (z : ℂ) :
    τ.thetaOne z =
      -Complex.I * cexp (Complex.I * z + (π : ℂ) * Complex.I * (τ : ℂ) / 4) *
        τ.thetaFour (z + (π : ℂ) * (τ : ℂ) / 2) := by
  have hpi0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [thetaOne_def, jacobiOddTheta_def, thetaFour_def]
  have harg1 : (z + (π : ℂ) * (τ : ℂ) / 2) / (π : ℂ) + 1 / 2 =
      z / (π : ℂ) + (1 + (τ : ℂ)) / 2 := by
    field_simp [hpi0]; ring
  have hexp :
      cexp ((π : ℂ) * Complex.I * (τ : ℂ) / 4 + (π : ℂ) * Complex.I * (z / (π : ℂ) + 1 / 2)) =
      Complex.I * cexp (Complex.I * z + (π : ℂ) * Complex.I * (τ : ℂ) / 4) := by
    have hpow :
        (π : ℂ) * Complex.I * (τ : ℂ) / 4 + (π : ℂ) * Complex.I * (z / (π : ℂ) + 1 / 2) =
        (π : ℂ) / 2 * Complex.I + (Complex.I * z + (π : ℂ) * Complex.I * (τ : ℂ) / 4) := by
      field_simp [hpi0]; ring
    rw [hpow, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  rw [harg1, hexp]
  ring

/-! ### 2. Series Expansions and Purely Imaginary Modular Parameter Conjugation -/

/-- Integer exponential series for $\theta_1(z, \tau)$:
$\theta_1(z, \tau)
  = \sum_{n \in \mathbb{Z}} (-i) (-1)^n e^{\pi i (n + 1/2)^2 \tau + (2n + 1) i z}$. -/
theorem hasSum_thetaOne_int (τ : ℍ) (z : ℂ) :
    HasSum (fun n : ℤ ↦
        -Complex.I * (-1 : ℂ) ^ n *
          cexp ((π : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) +
            (2 * (n : ℂ) + 1) * Complex.I * z))
      (τ.thetaOne z) := by
  have hpi0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [thetaOne_def]
  refine (hasSum_jacobiOddTheta τ (z / (π : ℂ))).neg.congr_fun fun n ↦ ?_
  have hexp : (π : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) +
      2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) * (z / (π : ℂ) + 1 / 2) =
      ((n : ℂ) * ((π : ℂ) * Complex.I) + (π : ℂ) / 2 * Complex.I) +
        ((π : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) +
          (2 * (n : ℂ) + 1) * Complex.I * z) := by
    field_simp [hpi0]; ring
  have hsign : cexp ((n : ℂ) * ((π : ℂ) * Complex.I) + (π : ℂ) / 2 * Complex.I) =
      Complex.I * (-1 : ℂ) ^ n := by
    rw [Complex.exp_add, Complex.exp_intCast_mul, Complex.exp_pi_mul_I,
        Complex.exp_pi_div_two_mul_I]
    ring
  rw [hexp, Complex.exp_add ((n : ℂ) * ((π : ℂ) * Complex.I) + (π : ℂ) / 2 * Complex.I), hsign,
    Complex.exp_add]
  ring

/-- Series formula
$\theta_1(z, \tau) = 2 \sum_{n=0}^\infty (-1)^n e^{\pi i (n + 1/2)^2 \tau} \sin((2n + 1)z)$. -/
theorem thetaOne_eq_two_mul_tsum_sin (τ : ℍ) (z : ℂ) :
    τ.thetaOne z = 2 * ∑' n : ℕ, (-1 : ℂ) ^ n *
      cexp ((π : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) *
        Complex.sin ((2 * (n : ℂ) + 1) * z) := by
  rw [thetaOne_eq_jacobiTheta₁, jacobiTheta₁_eq_two_mul_tsum_sq τ.im_pos]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have hexp : 2 * (π : ℂ) * Complex.I * (2 * (n : ℂ) + 1) ^ 2 * (τ : ℂ) / 8 =
      (π : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) := by ring
  rw [hexp]

/-- Trigonometric sine series for $\theta_1(z, \tau)$:
$\theta_1(z, \tau) = 2 \sum_{n = 0}^\infty (-1)^n e^{\pi i (n + 1/2)^2 \tau} \sin((2n + 1)z)$. -/
theorem hasSum_thetaOne_nat_sin (τ : ℍ) (z : ℂ) :
    HasSum (fun n : ℕ ↦
        2 * ((-1 : ℂ) ^ n * cexp ((π : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) *
          Complex.sin ((2 * (n : ℂ) + 1) * z)))
      (τ.thetaOne z) := by
  have hs0 := (summable_jacobiTheta₁_term τ.im_pos z).mul_left
    (2 * cexp (2 * (π : ℂ) * Complex.I * (τ : ℂ) / 8))
  have hsum : Summable fun n : ℕ ↦
      2 * ((-1 : ℂ) ^ n * cexp ((π : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) *
        Complex.sin ((2 * (n : ℂ) + 1) * z)) := by
    refine hs0.congr fun n ↦ ?_
    have heven : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
    have hmul : ((n * (n + 1) / 2 : ℕ) : ℂ) = (n : ℂ) * ((n : ℂ) + 1) / 2 := by
      have hdiv : (2 : ℂ) * ((n * (n + 1) / 2 : ℕ) : ℂ) = (n : ℂ) * ((n : ℂ) + 1) := by
        exact_mod_cast Nat.mul_div_cancel' heven
      linear_combination hdiv / 2
    have hexp : cexp (2 * (π : ℂ) * Complex.I * (τ : ℂ) / 8) *
        cexp (2 * (π : ℂ) * Complex.I * (τ : ℂ)) ^ (n * (n + 1) / 2) =
        cexp ((π : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) := by
      rw [← Complex.exp_natCast_mul, ← Complex.exp_add, hmul]
      congr 1; ring
    calc 2 * cexp (2 * (π : ℂ) * Complex.I * (τ : ℂ) / 8) *
          ((-1 : ℂ) ^ n * cexp (2 * (π : ℂ) * Complex.I * (τ : ℂ)) ^ (n * (n + 1) / 2) *
            Complex.sin ((2 * (n : ℂ) + 1) * z))
        = 2 * ((-1 : ℂ) ^ n * (cexp (2 * (π : ℂ) * Complex.I * (τ : ℂ) / 8) *
            cexp (2 * (π : ℂ) * Complex.I * (τ : ℂ)) ^ (n * (n + 1) / 2)) *
            Complex.sin ((2 * (n : ℂ) + 1) * z)) := by ring
      _ = 2 * ((-1 : ℂ) ^ n * cexp ((π : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) *
            Complex.sin ((2 * (n : ℂ) + 1) * z)) := by rw [hexp]
  have hval : (∑' n : ℕ, 2 * ((-1 : ℂ) ^ n *
      cexp ((π : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) *
        Complex.sin ((2 * (n : ℂ) + 1) * z))) = τ.thetaOne z := by
    rw [tsum_mul_left, ← thetaOne_eq_two_mul_tsum_sin]
  exact hval ▸ hsum.hasSum

/-- Integer exponential series for $\theta_2(z, \tau)$:
$\theta_2(z, \tau) = \sum_{n \in \mathbb{Z}} e^{\pi i (n + 1/2)^2 \tau + (2n + 1) i z}$. -/
theorem hasSum_thetaTwo_int (τ : ℍ) (z : ℂ) :
    HasSum (fun n : ℤ ↦
        cexp ((π : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) +
          (2 * (n : ℂ) + 1) * Complex.I * z))
      (τ.thetaTwo z) := by
  rw [thetaTwo_def]
  refine (hasSum_thetaOne_int τ (z + (π : ℂ) / 2)).congr_fun fun n ↦ ?_
  have hexp : (π : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) +
      (2 * (n : ℂ) + 1) * Complex.I * (z + (π : ℂ) / 2) =
      ((n : ℂ) * ((π : ℂ) * Complex.I) + (π : ℂ) / 2 * Complex.I) +
        ((π : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) +
          (2 * (n : ℂ) + 1) * Complex.I * z) := by ring
  have hsign : cexp ((n : ℂ) * ((π : ℂ) * Complex.I) + (π : ℂ) / 2 * Complex.I) =
      Complex.I * (-1 : ℂ) ^ n := by
    rw [Complex.exp_add, Complex.exp_intCast_mul, Complex.exp_pi_mul_I,
        Complex.exp_pi_div_two_mul_I]
    ring
  rw [hexp, Complex.exp_add ((n : ℂ) * ((π : ℂ) * Complex.I) + (π : ℂ) / 2 * Complex.I), hsign,
    Complex.exp_add]
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (-1 : ℂ) ^ (k + k : ℤ) = 1 := by
      rw [show (k + k : ℤ) = 2 * k by ring, zpow_mul,
        show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
    rw [h1]
    ring_nf; simp [Complex.I_sq]
  · have h1 : (-1 : ℂ) ^ (2 * k + 1 : ℤ) = -1 := by
      rw [zpow_add₀ (by norm_num), zpow_mul,
        show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, zpow_one, one_mul]
    rw [h1]
    ring_nf; simp [Complex.I_sq]

/-- Trigonometric cosine series for $\theta_2(z, \tau)$:
$\theta_2(z, \tau) = 2 \sum_{n = 0}^\infty e^{\pi i (n + 1/2)^2 \tau} \cos((2n + 1)z)$. -/
theorem hasSum_thetaTwo_nat_cos (τ : ℍ) (z : ℂ) :
    HasSum (fun n : ℕ ↦
        2 * (cexp ((π : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) *
          Complex.cos ((2 * (n : ℂ) + 1) * z)))
      (τ.thetaTwo z) := by
  have hs := hasSum_thetaTwo_int τ z
  refine hs.nat_add_neg_add_one.congr_fun fun n ↦ ?_
  symm
  have hcos : Complex.cos ((2 * (n : ℂ) + 1) * z) =
      (cexp ((2 * (n : ℂ) + 1) * Complex.I * z) +
        cexp (-((2 * (n : ℂ) + 1) * Complex.I * z))) / 2 := by
    rw [Complex.cos,
      show ((2 * (n : ℂ) + 1) * z) * Complex.I = (2 * (n : ℂ) + 1) * Complex.I * z by ring,
      show -((2 * (n : ℂ) + 1) * z) * Complex.I = -((2 * (n : ℂ) + 1) * Complex.I * z) by ring]
  have hcast : ((-(↑n + 1 : ℤ) : ℤ) : ℂ) = -(n : ℂ) - 1 := by push_cast; ring
  have h2 : (-(n : ℂ) - 1 + 1 / 2) ^ 2 = ((n : ℂ) + 1 / 2) ^ 2 := by ring
  have h3 : 2 * (-(n : ℂ) - 1) + 1 = -(2 * (n : ℂ) + 1) := by ring
  rw [hcos, hcast, h2, h3, Int.cast_natCast, Complex.exp_add, Complex.exp_add,
    show -(2 * (n : ℂ) + 1) * Complex.I * z = -((2 * (n : ℂ) + 1) * Complex.I * z) by ring]
  ring

/-- Series formula
$\theta_2(z, \tau) = 2 \sum_{n=0}^\infty e^{\pi i (n + 1/2)^2 \tau} \cos((2n + 1)z)$. -/
theorem thetaTwo_eq_two_mul_tsum_cos (τ : ℍ) (z : ℂ) :
    τ.thetaTwo z = 2 * ∑' n : ℕ,
      cexp ((π : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) *
        Complex.cos ((2 * (n : ℂ) + 1) * z) := by
  rw [← (hasSum_thetaTwo_nat_cos τ z).tsum_eq, tsum_mul_left]

/-- Integer exponential series for $\theta_4(z, \tau)$:
$\theta_4(z, \tau) = \sum_{n \in \mathbb{Z}} (-1)^n e^{\pi i n^2 \tau + 2 n i z}$. -/
theorem hasSum_thetaFour_int (τ : ℍ) (z : ℂ) :
    HasSum (fun n : ℤ ↦
        (-1 : ℂ) ^ n *
          cexp ((π : ℂ) * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ) + 2 * (n : ℂ) * Complex.I * z))
      (τ.thetaFour z) := by
  have hpi0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [thetaFour_def]
  refine (hasSum_jacobiTheta₂_term (z / (π : ℂ) + 1 / 2) τ.im_pos).congr_fun fun n ↦ ?_
  rw [jacobiTheta₂_term]
  have hexp : 2 * (π : ℂ) * Complex.I * (n : ℂ) * (z / (π : ℂ) + 1 / 2) +
      (π : ℂ) * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ) =
      (n : ℂ) * ((π : ℂ) * Complex.I) +
        ((π : ℂ) * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ) + 2 * (n : ℂ) * Complex.I * z) := by
    field_simp [hpi0]; ring
  rw [hexp, Complex.exp_add ((n : ℂ) * ((π : ℂ) * Complex.I)), Complex.exp_intCast_mul,
    Complex.exp_pi_mul_I, Complex.exp_add]

/-- Trigonometric cosine series for $\theta_4(z, \tau)$:
$\theta_4(z, \tau) = 1 + 2 \sum_{n = 1}^\infty (-1)^n e^{\pi i n^2 \tau} \cos(2 n z)$. -/
theorem thetaFour_eq_one_add_two_mul_tsum_cos (τ : ℍ) (z : ℂ) :
    τ.thetaFour z = 1 + 2 * ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) *
      cexp ((π : ℂ) * Complex.I * ((n : ℂ) + 1) ^ 2 * (τ : ℂ)) *
        Complex.cos (2 * ((n : ℂ) + 1) * z) := by
  have hs := hasSum_thetaFour_int τ z
  have h1 := hs.nat_add_neg
  have hterm : ∀ n : ℕ,
      ((-1 : ℂ) ^ (↑(n + 1) : ℤ) *
          cexp ((π : ℂ) * Complex.I * (↑(↑(n + 1) : ℤ) : ℂ) ^ 2 * (τ : ℂ) +
            2 * (↑(↑(n + 1) : ℤ) : ℂ) * Complex.I * z) +
        (-1 : ℂ) ^ (-(↑(n + 1) : ℤ)) *
          cexp ((π : ℂ) * Complex.I * (↑(-(↑(n + 1) : ℤ)) : ℂ) ^ 2 * (τ : ℂ) +
            2 * (↑(-(↑(n + 1) : ℤ)) : ℂ) * Complex.I * z)) =
      2 * ((-1 : ℂ) ^ (n + 1) * cexp ((π : ℂ) * Complex.I * ((n : ℂ) + 1) ^ 2 * (τ : ℂ)) *
        Complex.cos (2 * ((n : ℂ) + 1) * z)) := by
    intro n
    have hneg : (-1 : ℂ) ^ (-(↑(n + 1) : ℤ)) = (-1 : ℂ) ^ (n + 1) := by
      rw [zpow_neg, zpow_natCast]
      rcases neg_one_pow_eq_or ℂ (n + 1) with h | h <;> rw [h] <;> norm_num
    have hcos : Complex.cos (2 * ((n : ℂ) + 1) * z) =
        (cexp (2 * ((n : ℂ) + 1) * Complex.I * z) +
          cexp (-(2 * ((n : ℂ) + 1) * Complex.I * z))) / 2 := by
      rw [Complex.cos,
        show 2 * ((n : ℂ) + 1) * z * Complex.I = 2 * ((n : ℂ) + 1) * Complex.I * z by ring,
        show -(2 * ((n : ℂ) + 1) * z) * Complex.I = -(2 * ((n : ℂ) + 1) * Complex.I * z) by ring]
    have hsq : (↑(-(↑(n + 1) : ℤ)) : ℂ) ^ 2 = ((n : ℂ) + 1) ^ 2 := by push_cast; ring
    have hpow2 : (↑(↑(n + 1) : ℤ) : ℂ) ^ 2 = ((n : ℂ) + 1) ^ 2 := by push_cast; ring
    have he1 : 2 * (↑(↑(n + 1) : ℤ) : ℂ) * Complex.I * z =
        2 * ((n : ℂ) + 1) * Complex.I * z := by push_cast; ring
    have he2 : 2 * (↑(-(↑(n + 1) : ℤ)) : ℂ) * Complex.I * z =
        -(2 * ((n : ℂ) + 1) * Complex.I * z) := by push_cast; ring
    rw [hneg, zpow_natCast, hsq, hpow2, he1, he2, hcos, Complex.exp_add, Complex.exp_add]
    ring
  have hsplit := h1.summable.tsum_eq_zero_add
  rw [h1.tsum_eq] at hsplit
  simp only [Nat.cast_zero, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_mul, add_zero, zpow_zero, Complex.exp_zero, mul_one, neg_zero] at hsplit
  rw [tsum_congr hterm, tsum_mul_left] at hsplit
  linear_combination hsplit

/-- Conjugation symmetry when $\tau = i t$ ($t > 0$, i.e. $q = e^{-\pi t} \in \mathbb{R}$):
$\overline{\theta_1(z, it)} = \theta_1(\bar{z}, it)$. -/
theorem thetaOne_conj_of_re_eq_zero {τ : ℍ} (hτ : (τ : ℂ).re = 0) (z : ℂ) :
    star (τ.thetaOne z) = τ.thetaOne (star z) := by
  have hτ_conj : -starRingEnd ℂ (τ : ℂ) = (τ : ℂ) := by
    rw [Complex.ext_iff]
    refine ⟨?_, by simp⟩
    simp only [Complex.neg_re, Complex.conj_re]
    linarith [hτ]
  have hsum := (hasSum_thetaOne_nat_sin τ z).map (starRingEnd ℂ) (by fun_prop)
  have heq : τ.thetaOne (star z) =
      2 * ∑' n : ℕ, (-1 : ℂ) ^ n * cexp ((π : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) *
        Complex.sin ((2 * (n : ℂ) + 1) * star z) := thetaOne_eq_two_mul_tsum_sin τ (star z)
  rw [heq, Complex.star_def, ← tsum_mul_left, ← (hsum.congr_fun fun n ↦ ?_).tsum_eq]
  simp only [Function.comp_apply, map_mul, map_ofNat, map_pow, map_neg, map_one,
    ← Complex.exp_conj, map_add, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  have h1 : (π : ℂ) * -Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * starRingEnd ℂ (τ : ℂ) =
      (π : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) := by
    calc (π : ℂ) * -Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * starRingEnd ℂ (τ : ℂ)
        = (π : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (-starRingEnd ℂ (τ : ℂ)) := by ring
      _ = (π : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) := by rw [hτ_conj]
  rw [h1, ← Complex.sin_conj, map_mul, map_add, map_mul, map_ofNat, map_natCast, map_one]

/-- Conjugation symmetry $\overline{\theta_2(z, it)} = \theta_2(\bar{z}, it)$ for
$\mathrm{Re}\,\tau = 0$. -/
theorem thetaTwo_conj_of_re_eq_zero {τ : ℍ} (hτ : (τ : ℂ).re = 0) (z : ℂ) :
    star (τ.thetaTwo z) = τ.thetaTwo (star z) := by
  rw [thetaTwo_def, thetaTwo_def, thetaOne_conj_of_re_eq_zero hτ]
  simp

/-- Conjugation symmetry $\overline{\theta_4(z, it)} = \theta_4(\bar{z}, it)$ for
$\mathrm{Re}\,\tau = 0$. -/
theorem thetaFour_conj_of_re_eq_zero {τ : ℍ} (hτ : (τ : ℂ).re = 0) (z : ℂ) :
    star (τ.thetaFour z) = τ.thetaFour (star z) := by
  have hτ_conj : -star (τ : ℂ) = (τ : ℂ) := by
    rw [Complex.ext_iff]
    refine ⟨?_, by simp⟩
    simp only [Complex.neg_re, Complex.star_def, Complex.conj_re]
    linarith [hτ]
  rw [thetaFour_def, thetaFour_def, Complex.star_def, jacobiTheta₂_conj]
  simp_rw [← Complex.star_def, hτ_conj]
  have harg : star (z / (π : ℂ) + 1 / 2) = star z / (π : ℂ) + 1 / 2 := by
    simp
  rw [harg]

/-! ### 3. Purely Imaginary Axis, Jacobi's Imaginary Transformation, and Positivity -/

/-- The purely imaginary upper half-plane point $i t \in \mathbb{H}$ for $t > 0$. -/
@[expose] def imagAxis (t : ℝ) (ht : 0 < t) : ℍ :=
  ⟨Complex.I * t, by simpa using ht⟩

/-- Definitional unfolding of `UpperHalfPlane.imagAxis`. -/
theorem imagAxis_def (t : ℝ) (ht : 0 < t) :
    (imagAxis t ht : ℂ) = Complex.I * t :=
  rfl

/-- Coercion of `UpperHalfPlane.imagAxis t ht` to `ℂ`. -/
@[simp, grind =]
theorem coe_imagAxis (t : ℝ) (ht : 0 < t) : (imagAxis t ht : ℂ) = Complex.I * t :=
  rfl

/-- Every `UpperHalfPlane.imagAxis t ht` has zero real part. -/
theorem re_imagAxis (t : ℝ) (ht : 0 < t) : ((imagAxis t ht : ℂ)).re = 0 := by
  simp

/-- General $S$-modular transformation of $\theta_1$: when $\tau' = -1/\tau$ in $\mathbb{H}$,
$\theta_1(z, \tau) = i (-i\tau)^{-1/2} e^{-i z^2 / (\pi\tau)} \theta_1(z / \tau, \tau')$. -/
theorem thetaOne_S_transform {τ τ' : ℍ} (hτ' : (τ' : ℂ) = -1 / (τ : ℂ)) (z : ℂ) :
    τ.thetaOne z =
      Complex.I / (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
        cexp (-Complex.I * z ^ 2 / ((π : ℂ) * (τ : ℂ))) * τ'.thetaOne (z / (τ : ℂ)) := by
  have hpi0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  rw [thetaOne_def, jacobiOddTheta_def, thetaOne_def, jacobiOddTheta_def]
  set w : ℂ := z / (π : ℂ) + (1 + (τ : ℂ)) / 2
  set u' : ℂ := (z / (τ : ℂ)) / (π : ℂ) + (1 + (τ' : ℂ)) / 2
  have hwτ : w / (τ : ℂ) + (τ' : ℂ) = u' := by
    simp only [w, u', hτ']
    field_simp [hpi0, hτ0]
    ring
  have hfunc := jacobiTheta₂_functional_equation w (τ : ℂ)
  rw [← hτ', show w / (τ : ℂ) = u' - (τ' : ℂ) from eq_sub_of_add_eq hwτ] at hfunc
  have hshift := jacobiTheta₂_add_left' (u' - (τ' : ℂ)) (τ' : ℂ)
  rw [sub_add_cancel] at hshift
  have hshift' : jacobiTheta₂ (u' - (τ' : ℂ)) (τ' : ℂ) =
      cexp ((π : ℂ) * Complex.I * ((τ' : ℂ) + 2 * (u' - (τ' : ℂ)))) *
        jacobiTheta₂ u' (τ' : ℂ) := by
    rw [hshift, ← mul_assoc, ← Complex.exp_add]
    have h0 : (π : ℂ) * Complex.I * ((τ' : ℂ) + 2 * (u' - (τ' : ℂ))) +
        -(π : ℂ) * Complex.I * ((τ' : ℂ) + 2 * (u' - (τ' : ℂ))) = 0 := by ring
    rw [h0, Complex.exp_zero, one_mul]
  change -(cexp ((π : ℂ) * Complex.I * (τ : ℂ) / 4 +
      (π : ℂ) * Complex.I * (z / (π : ℂ) + 1 / 2)) * jacobiTheta₂ w (τ : ℂ)) = _
  rw [hfunc, hshift']
  have hexp_lhs :
      cexp ((π : ℂ) * Complex.I * (τ : ℂ) / 4 + (π : ℂ) * Complex.I * (z / (π : ℂ) + 1 / 2)) *
        cexp (-(π : ℂ) * Complex.I * w ^ 2 / (τ : ℂ)) *
        cexp ((π : ℂ) * Complex.I * ((τ' : ℂ) + 2 * (u' - (τ' : ℂ)))) =
      Complex.I * cexp (-Complex.I * z ^ 2 / ((π : ℂ) * (τ : ℂ))) *
        cexp ((π : ℂ) * Complex.I * (τ' : ℂ) / 4 +
          (π : ℂ) * Complex.I * ((z / (τ : ℂ)) / (π : ℂ) + 1 / 2)) := by
    have hI :
        Complex.I * cexp (-Complex.I * z ^ 2 / ((π : ℂ) * (τ : ℂ))) *
          cexp ((π : ℂ) * Complex.I * (τ' : ℂ) / 4 +
            (π : ℂ) * Complex.I * ((z / (τ : ℂ)) / (π : ℂ) + 1 / 2)) =
        cexp ((π : ℂ) / 2 * Complex.I) * cexp (-Complex.I * z ^ 2 / ((π : ℂ) * (τ : ℂ))) *
          cexp ((π : ℂ) * Complex.I * (τ' : ℂ) / 4 +
            (π : ℂ) * Complex.I * ((z / (τ : ℂ)) / (π : ℂ) + 1 / 2)) := by
      rw [Complex.exp_pi_div_two_mul_I]
    rw [hI, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [w, u', hτ']
    field_simp [hpi0, hτ0]
    ring
  calc -(cexp ((π : ℂ) * Complex.I * (τ : ℂ) / 4 +
            (π : ℂ) * Complex.I * (z / (π : ℂ) + 1 / 2)) *
          (1 / (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
            cexp (-(π : ℂ) * Complex.I * w ^ 2 / (τ : ℂ)) *
            (cexp ((π : ℂ) * Complex.I * ((τ' : ℂ) + 2 * (u' - (τ' : ℂ)))) *
              jacobiTheta₂ u' (τ' : ℂ))))
      = -(1 / (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) *
          (cexp ((π : ℂ) * Complex.I * (τ : ℂ) / 4 +
              (π : ℂ) * Complex.I * (z / (π : ℂ) + 1 / 2)) *
            cexp (-(π : ℂ) * Complex.I * w ^ 2 / (τ : ℂ)) *
            cexp ((π : ℂ) * Complex.I * ((τ' : ℂ) + 2 * (u' - (τ' : ℂ))))) *
          jacobiTheta₂ u' (τ' : ℂ) := by
          ring
    _ = -(1 / (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) *
          (Complex.I * cexp (-Complex.I * z ^ 2 / ((π : ℂ) * (τ : ℂ))) *
            cexp ((π : ℂ) * Complex.I * (τ' : ℂ) / 4 +
              (π : ℂ) * Complex.I * ((z / (τ : ℂ)) / (π : ℂ) + 1 / 2))) *
          jacobiTheta₂ u' (τ' : ℂ) := by
          rw [hexp_lhs]
    _ = Complex.I / (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
          cexp (-Complex.I * z ^ 2 / ((π : ℂ) * (τ : ℂ))) *
          -(cexp ((π : ℂ) * Complex.I * (τ' : ℂ) / 4 +
              (π : ℂ) * Complex.I * ((z / (τ : ℂ)) / (π : ℂ) + 1 / 2)) *
            jacobiTheta₂ u' (τ' : ℂ)) := by
          ring

/-- **Jacobi's imaginary transformation** for $\theta_1$: for $\lambda > 0$ and $z \in \mathbb{C}$,
$\lambda^{-1/2} e^{z^2 / (\pi \lambda)} \theta_1(\lambda^{-1} z, i/\lambda)
  = -i \theta_1(iz, i\lambda)$. -/
theorem thetaOne_imag_transform {lam : ℝ} (hlam : 0 < lam) (z : ℂ) :
    (Real.sqrt lam : ℂ)⁻¹ * cexp (z ^ 2 / ((π : ℂ) * (lam : ℂ))) *
        (imagAxis lam⁻¹ (inv_pos.mpr hlam)).thetaOne ((lam : ℂ)⁻¹ * z) =
      -Complex.I * (imagAxis lam hlam).thetaOne (Complex.I * z) := by
  have hτ' : ((imagAxis lam⁻¹ (inv_pos.mpr hlam) : ℍ) : ℂ) = -1 / (imagAxis lam hlam : ℂ) := by
    simp only [coe_imagAxis, Complex.ofReal_inv]
    have hlam0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    field_simp [Complex.I_ne_zero, hlam0]
    simp [Complex.I_sq]
  have hS := thetaOne_S_transform hτ' (Complex.I * z)
  have hlam0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hrt : (-Complex.I * (imagAxis lam hlam : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt lam : ℂ) := by
    rw [coe_imagAxis, show -Complex.I * (Complex.I * (lam : ℂ)) = (lam : ℂ) by
      ring_nf; simp [Complex.I_sq]]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hlam.le,
      Real.sqrt_eq_rpow]
  have hexp : -Complex.I * (Complex.I * z) ^ 2 / ((π : ℂ) * (imagAxis lam hlam : ℂ)) =
      z ^ 2 / ((π : ℂ) * (lam : ℂ)) := by
    rw [coe_imagAxis]
    have hpi0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi0, Complex.I_ne_zero, hlam0]
    ring_nf; simp [Complex.I_sq]
  have harg : (Complex.I * z) / (imagAxis lam hlam : ℂ) = (lam : ℂ)⁻¹ * z := by
    rw [coe_imagAxis]
    field_simp [Complex.I_ne_zero, hlam0]
  rw [hrt, hexp, harg] at hS
  rw [hS]
  ring_nf
  simp [Complex.I_sq]

/-- Proportionality of $\theta_1(z, \tau)$ to `TauCeti.qTheta`: there exists $c \neq 0$ (depending
only on $\tau$) such that $\theta_1(z, \tau) = c e^{-iz} \theta_q(e^{2iz})$ for all
$z \in \mathbb{C}$, where $q = e^{2\pi i \tau}$. -/
theorem thetaOne_eq_const_mul_exp_qTheta (τ : ℍ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ,
      τ.thetaOne z = c * cexp (-Complex.I * z) *
        TauCeti.qTheta (cexp (2 * (π : ℂ) * Complex.I * (τ : ℂ))) (cexp (2 * Complex.I * z)) := by
  obtain ⟨c₀, hc₀, hprop⟩ := exists_jacobiTheta₂_eq_mul_qTheta τ.im_pos
  have hpi0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set q : ℂ := cexp (2 * (π : ℂ) * Complex.I * (τ : ℂ))
  have hq : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  set C : ℂ := cexp ((π : ℂ) * Complex.I * (τ : ℂ) / 4 + (π : ℂ) * Complex.I / 2) * c₀
  refine ⟨C, mul_ne_zero (Complex.exp_ne_zero _) hc₀, fun z ↦ ?_⟩
  have harg : z / (π : ℂ) + (1 + (τ : ℂ)) / 2 =
      (z / (π : ℂ) + 1 + (τ : ℂ)) - (1 + (τ : ℂ)) / 2 := by ring
  have hpw := hprop (z / (π : ℂ) + 1 + (τ : ℂ))
  have hexpw : cexp (2 * (π : ℂ) * Complex.I * (z / (π : ℂ) + 1 + (τ : ℂ))) =
      q * cexp (2 * Complex.I * z) := by
    have heq : 2 * (π : ℂ) * Complex.I * (z / (π : ℂ) + 1 + (τ : ℂ)) =
        2 * (π : ℂ) * Complex.I + (2 * (π : ℂ) * Complex.I * (τ : ℂ) + 2 * Complex.I * z) := by
      field_simp [hpi0]; ring
    rw [heq, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul, Complex.exp_add]
  have hqshift := TauCeti.qTheta_mul_left hq hq0 (Complex.exp_ne_zero (2 * Complex.I * z))
  rw [thetaOne_def, jacobiOddTheta_def, harg, hpw]
  change -(cexp ((π : ℂ) * Complex.I * (τ : ℂ) / 4 +
        (π : ℂ) * Complex.I * (z / (π : ℂ) + 1 / 2)) *
      (c₀ * TauCeti.qTheta q (cexp (2 * (π : ℂ) * Complex.I * (z / (π : ℂ) + 1 + (τ : ℂ)))))) = _
  rw [hexpw, hqshift]
  have hcexp : cexp ((π : ℂ) * Complex.I * (τ : ℂ) / 4 +
        (π : ℂ) * Complex.I * (z / (π : ℂ) + 1 / 2)) =
      cexp ((π : ℂ) * Complex.I * (τ : ℂ) / 4 + (π : ℂ) * Complex.I / 2) *
        cexp (Complex.I * z) := by
    have heq : (π : ℂ) * Complex.I * (τ : ℂ) / 4 +
          (π : ℂ) * Complex.I * (z / (π : ℂ) + 1 / 2) =
        ((π : ℂ) * Complex.I * (τ : ℂ) / 4 + (π : ℂ) * Complex.I / 2) + Complex.I * z := by
      field_simp [hpi0]; ring
    rw [heq, Complex.exp_add]
  have hinv_exp : cexp (Complex.I * z) * -(cexp (2 * Complex.I * z))⁻¹ =
      -cexp (-Complex.I * z) := by
    rw [mul_neg, ← Complex.exp_neg, ← Complex.exp_add,
      show Complex.I * z + -(2 * Complex.I * z) = -Complex.I * z by ring]
  calc -(cexp ((π : ℂ) * Complex.I * (τ : ℂ) / 4 +
            (π : ℂ) * Complex.I * (z / (π : ℂ) + 1 / 2)) *
          (c₀ * (-(cexp (2 * Complex.I * z))⁻¹ * TauCeti.qTheta q (cexp (2 * Complex.I * z)))))
      = -((cexp ((π : ℂ) * Complex.I * (τ : ℂ) / 4 + (π : ℂ) * Complex.I / 2) * c₀) *
          (cexp (Complex.I * z) * -(cexp (2 * Complex.I * z))⁻¹) *
          TauCeti.qTheta q (cexp (2 * Complex.I * z))) := by
          rw [hcexp]; ring
    _ = C * cexp (-Complex.I * z) * TauCeti.qTheta q (cexp (2 * Complex.I * z)) := by
          rw [hinv_exp]; ring

/-- Nonvanishing of $\theta_1(i y - \pi/2, \tau)$ for all $y \in \mathbb{R}$ when
$\mathrm{Re}\,\tau = 0$. -/
theorem thetaOne_imag_sub_pi_div_two_ne_zero {τ : ℍ} (hτ : (τ : ℂ).re = 0) (y : ℝ) :
    τ.thetaOne (Complex.I * (y : ℂ) - (π : ℂ) / 2) ≠ 0 := by
  intro h0
  rw [thetaOne_eq_zero_iff] at h0
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp h0
  simp only [periodPair_ω₁, periodPair_ω₂, mul_one] at hmn
  have hre := congrArg Complex.re hmn
  have hpi0 : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have h1 : ((Complex.I * (y : ℂ) - (π : ℂ) / 2) / (π : ℂ)).re = -1 / 2 := by
    have hpiC : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi0
    have hdiv : (Complex.I * (y : ℂ) - (π : ℂ) / 2) / (π : ℂ) =
        ((-1 / 2 : ℝ) : ℂ) + ((y / Real.pi : ℝ) : ℂ) * Complex.I := by
      push_cast; field_simp [hpiC]; ring
    rw [hdiv]
    simp
  have h2 : ((m : ℂ) * (τ : ℂ) + (n : ℂ)).re = (n : ℝ) := by
    rw [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      zero_mul, sub_zero, hτ, mul_zero, zero_add]
  rw [h1, h2] at hre
  have hcontra : (n : ℤ) * 2 = -1 := by
    exact_mod_cast (by linarith : (n : ℝ) * 2 = -1)
  omega

/-- Nonvanishing on open vertical strips: $\theta_1(u + i v, it) \neq 0$ for all $t > 0$,
$u \in (0, \pi)$, and $v \in \mathbb{R}$. -/
theorem thetaOne_imagAxis_ne_zero_of_mem_Ioo {t : ℝ} (ht : 0 < t) {u v : ℝ}
    (hu0 : 0 < u) (hu_lt : u < π) :
    (imagAxis t ht).thetaOne ((u : ℂ) + Complex.I * (v : ℂ)) ≠ 0 := by
  intro h0
  rw [thetaOne_eq_zero_iff] at h0
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp h0
  simp only [periodPair_ω₁, periodPair_ω₂, mul_one] at hmn
  have hre := congrArg Complex.re hmn
  have hpi0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 : (((u : ℂ) + Complex.I * (v : ℂ)) / (π : ℂ)).re = u / Real.pi := by
    have hdiv : ((u : ℂ) + Complex.I * (v : ℂ)) / (π : ℂ) = ((u / Real.pi : ℝ) : ℂ) +
        ((v / Real.pi : ℝ) : ℂ) * Complex.I := by
      push_cast; field_simp [hpi0]
    rw [hdiv]; simp
  have h2 : ((m : ℂ) * (imagAxis t ht : ℂ) + (n : ℂ)).re = (n : ℝ) := by
    rw [coe_imagAxis, Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, zero_mul, sub_zero]
    simp
  rw [h1, h2] at hre
  have hlt1 : (0 : ℝ) < (n : ℝ) := by rw [hre]; exact div_pos hu0 Real.pi_pos
  have hlt2 : (n : ℝ) < 1 := by rw [hre]; exact (div_lt_one Real.pi_pos).mpr hu_lt
  have hn1 : (0 : ℤ) < n := by exact_mod_cast hlt1
  have hn2 : n < 1 := by exact_mod_cast hlt2
  omega

/-- Bridge from `UpperHalfPlane.thetaFour` on `UpperHalfPlane.imagAxis` to `Real.jacobiTheta₂Cos`:
$\theta_4(y, i t) = \vartheta_4^{\cos}(t, y/\pi + 1/2)$. -/
theorem thetaFour_imagAxis_eq_jacobiTheta₂Cos {t : ℝ} (ht : 0 < t) (y : ℝ) :
    (imagAxis t ht).thetaFour (y : ℂ) = (Real.jacobiTheta₂Cos t (y / π + 1 / 2) : ℂ) := by
  rw [thetaFour_def, coe_imagAxis, Real.ofReal_jacobiTheta₂Cos ht]
  push_cast
  rfl

/-- Real-valuedness and strict positivity of $\theta_4(y, it)$ for all $t > 0$ and $y \in
\mathbb{R}$. -/
theorem thetaFour_real_pos {t : ℝ} (ht : 0 < t) (y : ℝ) :
    0 < ((imagAxis t ht).thetaFour (y : ℂ)).re ∧ ((imagAxis t ht).thetaFour (y : ℂ)).im = 0 := by
  rw [thetaFour_imagAxis_eq_jacobiTheta₂Cos ht y, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨Real.jacobiTheta₂Cos_pos ht (y / π + 1 / 2), rfl⟩

end UpperHalfPlane

end
