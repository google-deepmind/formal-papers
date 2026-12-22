module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.NumberTheory.ModularForms.WeierstrassZeta
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import TauCeti.Analysis.SpecialFunctions.QPochhammer

import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# Mumford Theta Functions with Characteristics, Modular Transformations, and Eta Quotients

This module develops Mumford's classical Jacobi theta functions with characteristics
$\theta_{a, b}(\tau, z)$ on the Poincaré upper half-plane $\mathbb{H}$, together with the four
half-integer characteristic specializations $\theta_{00}, \theta_{01}, \theta_{10}, \theta_{11}$,
their half-period and lattice transformation laws, modular transformations under the generators
$S, T \in \mathrm{SL}_2(\mathbb{Z})$, general and specialized two-variable Jacobi triple product
expansions, Dedekind-eta quotient formulas for the theta constants at $z = 0$, and Jacobi's
derivative formula $\theta_{11}'(\tau, 0) = -2\pi\,\eta(\tau)^3$.

## Main declarations

- `PaperLib.UpperHalfPlane.scalePos`: positive real rescaling $\tau \mapsto c\tau$ on
  $\mathbb{H}$, with `PaperLib.UpperHalfPlane.coe_scalePos`,
  `PaperLib.UpperHalfPlane.scalePos_one`, and `PaperLib.UpperHalfPlane.scalePos_scalePos`.
- `PaperLib.UpperHalfPlane.jacobiThetaChar`: general theta function with characteristics
  $\theta_{a, b}(\tau, z) = \sum_{n \in \mathbb{Z}}
  \exp(\pi i (n + a)^2 \tau + 2\pi i (n + a)(z + b))$,
  with `PaperLib.UpperHalfPlane.hasSum_jacobiThetaChar`,
  `PaperLib.UpperHalfPlane.differentiable_jacobiThetaChar`,
  characteristic shift and parity identities
  (`PaperLib.UpperHalfPlane.jacobiThetaChar_add_one_left`,
  `PaperLib.UpperHalfPlane.jacobiThetaChar_add_one_right`,
  `PaperLib.UpperHalfPlane.jacobiThetaChar_neg_params`),
  elliptic shift laws (`PaperLib.UpperHalfPlane.jacobiThetaChar_add_one`,
  `PaperLib.UpperHalfPlane.jacobiThetaChar_add_tau`), zero locus
  (`PaperLib.UpperHalfPlane.jacobiThetaChar_eq_zero_iff`),
  modular $S$-transformation (`PaperLib.UpperHalfPlane.jacobiThetaChar_S`), and general Jacobi
  triple product (`PaperLib.UpperHalfPlane.jacobiThetaChar_eq_qPochhammerInf`).
- `PaperLib.UpperHalfPlane.theta00`, `PaperLib.UpperHalfPlane.theta01`,
  `PaperLib.UpperHalfPlane.theta10`, `PaperLib.UpperHalfPlane.theta11`: Mumford's four classical
  theta functions, their bridges to Mathlib's `jacobiTheta₂` and `UpperHalfPlane.jacobiOddTheta`,
  half-period shifts by $1/2$ and $\tau/2$, full lattice shifts, $S$- and $T$-transformations, and
  two-variable Jacobi triple products (`PaperLib.UpperHalfPlane.theta00_eq_tprod`,
  `PaperLib.UpperHalfPlane.theta01_eq_tprod`, `PaperLib.UpperHalfPlane.theta10_eq_tprod`,
  `PaperLib.UpperHalfPlane.theta11_eq_tprod`, `PaperLib.UpperHalfPlane.theta11_eq_tprod_alt`,
  `PaperLib.UpperHalfPlane.theta11_eq_exp_mul_eta_mul_qTheta`).
- `PaperLib.UpperHalfPlane.theta00_zero_eq_eta`, `PaperLib.UpperHalfPlane.theta01_zero_eq_eta`,
  `PaperLib.UpperHalfPlane.theta10_zero_eq_eta`, `PaperLib.UpperHalfPlane.theta00_zero_ne_zero`,
  `PaperLib.UpperHalfPlane.theta01_zero_ne_zero`,
  `PaperLib.UpperHalfPlane.theta10_zero_ne_zero`: Dedekind-eta quotient evaluations and
  nonvanishing of the three even theta constants at $z = 0$.
- `PaperLib.UpperHalfPlane.deriv_theta11_zero_eq`,
  `PaperLib.UpperHalfPlane.hasDerivAt_theta11_zero`,
  `PaperLib.UpperHalfPlane.deriv_theta11_zero_ne_zero`: Jacobi's derivative formula
  $\theta_{11}'(\tau, 0) = -2\pi\,\eta(\tau)^3$ and its nonvanishing.
- `PaperLib.UpperHalfPlane.theta00_I_zero_ne_zero`,
  `PaperLib.UpperHalfPlane.theta11_I_add_half_ne_zero`: concrete nonvanishing witnesses at
  $\tau = i$.

## References

* Minoru Wakimoto, *A note on Appell's functions related to the denominators of affine Lie
  superalgebras $\widehat{sl}(2|1)$ and $\widehat{osp}(3|2)$*, arXiv:2305.08618 (2023) (source
  licensed under CC0 1.0).
-/

public section

noncomputable section

open Complex Filter Topology
open scoped MatrixGroups ModularForm Real UpperHalfPlane

namespace PaperLib.UpperHalfPlane

open _root_.UpperHalfPlane hiding I

/-! ### Positive Real Rescaling on `ℍ` -/

/-- Rescale a point $\tau \in \mathbb{H}$ by a positive real scalar $c > 0$. -/
def scalePos (c : ℝ) (hc : 0 < c) (τ : ℍ) : ℍ :=
  ⟨(c : ℂ) * (τ : ℂ), by simpa [Complex.im_ofReal_mul] using mul_pos hc τ.im_pos⟩

/-- Defining formula for `PaperLib.UpperHalfPlane.scalePos`. -/
theorem scalePos_def (c : ℝ) (hc : 0 < c) (τ : ℍ) :
    scalePos c hc τ = ⟨(c : ℂ) * (τ : ℂ), by
      simpa [Complex.im_ofReal_mul] using mul_pos hc τ.im_pos⟩ := by
  rfl

/-- Coercion of `scalePos c hc τ` to `ℂ` is `(c : ℂ) * (τ : ℂ)`. -/
@[simp, grind =]
theorem coe_scalePos (c : ℝ) (hc : 0 < c) (τ : ℍ) :
    ((scalePos c hc τ : ℍ) : ℂ) = (c : ℂ) * (τ : ℂ) := by
  rfl

/-- Rescaling by `1` acts as the identity on `ℍ`. -/
@[simp, grind =]
theorem scalePos_one {hc : 0 < (1 : ℝ)} (τ : ℍ) : scalePos 1 hc τ = τ := by
  ext; simp

/-- Rescaling by positive reals is associative with respect to multiplication. -/
@[simp, grind =]
theorem scalePos_scalePos (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (τ : ℍ) :
    scalePos c₁ hc₁ (scalePos c₂ hc₂ τ) = scalePos (c₁ * c₂) (mul_pos hc₁ hc₂) τ := by
  ext; simp [mul_assoc]

/-! ### Jacobi Theta Function with Characteristics -/

/-- Mumford's Jacobi theta function with complex characteristics $(a, b) \in \mathbb{C}^2$,
$\theta_{a, b}(\tau, z) = \exp(\pi i a^2 \tau + 2\pi i a (z + b))\,\theta_2(z + a\tau + b, \tau)$.
-/
def jacobiThetaChar (a b : ℂ) (τ : ℍ) (z : ℂ) : ℂ :=
  cexp (π * Complex.I * a ^ 2 * (τ : ℂ) + 2 * π * Complex.I * a * (z + b)) *
    jacobiTheta₂ (z + a * (τ : ℂ) + b) τ

/-- Defining formula for `PaperLib.UpperHalfPlane.jacobiThetaChar`. -/
theorem jacobiThetaChar_def (a b : ℂ) (τ : ℍ) (z : ℂ) :
    jacobiThetaChar a b τ z =
      cexp (π * Complex.I * a ^ 2 * (τ : ℂ) + 2 * π * Complex.I * a * (z + b)) *
        jacobiTheta₂ (z + a * (τ : ℂ) + b) τ := by
  rfl

/-- Series expansion of $\theta_{a, b}(\tau, z)$ over $n \in \mathbb{Z}$. -/
theorem hasSum_jacobiThetaChar (a b : ℂ) (τ : ℍ) (z : ℂ) :
    HasSum (fun n : ℤ ↦ cexp (π * Complex.I * ((n : ℂ) + a) ^ 2 * (τ : ℂ) +
        2 * π * Complex.I * ((n : ℂ) + a) * (z + b)))
      (jacobiThetaChar a b τ z) := by
  rw [jacobiThetaChar_def]
  refine ((hasSum_jacobiTheta₂_term (z + a * (τ : ℂ) + b) τ.im_pos).mul_left
    (cexp (π * Complex.I * a ^ 2 * (τ : ℂ) + 2 * π * Complex.I * a * (z + b)))).congr_fun
    fun n ↦ ?_
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1; ring

/-- Summability of the defining series of $\theta_{a, b}(\tau, z)$. -/
theorem summable_jacobiThetaChar (a b : ℂ) (τ : ℍ) (z : ℂ) :
    Summable (fun n : ℤ ↦ cexp (π * Complex.I * ((n : ℂ) + a) ^ 2 * (τ : ℂ) +
      2 * π * Complex.I * ((n : ℂ) + a) * (z + b))) :=
  (hasSum_jacobiThetaChar a b τ z).summable

private lemma hasDerivAt_jacobiThetaChar_aux (a b : ℂ) (τ : ℍ) (z : ℂ) :
    HasDerivAt (jacobiThetaChar a b τ)
      (cexp (π * Complex.I * a ^ 2 * (τ : ℂ) + 2 * π * Complex.I * a * (z + b)) *
        (2 * π * Complex.I * a * jacobiTheta₂ (z + a * (τ : ℂ) + b) τ +
          jacobiTheta₂' (z + a * (τ : ℂ) + b) τ)) z := by
  have hlin : HasDerivAt
      (fun w : ℂ ↦ π * Complex.I * a ^ 2 * (τ : ℂ) + 2 * π * Complex.I * a * (w + b))
      (2 * π * Complex.I * a) z := by
    simpa using (((hasDerivAt_id z).add_const b).const_mul (2 * π * Complex.I * a)).const_add
      (π * Complex.I * a ^ 2 * (τ : ℂ))
  have hexp := hlin.cexp
  have hθ : HasDerivAt (fun w : ℂ ↦ jacobiTheta₂ (w + a * (τ : ℂ) + b) τ)
      (jacobiTheta₂' (z + a * (τ : ℂ) + b) τ) z := by
    have hlin : HasDerivAt (fun w : ℂ ↦ w + a * (τ : ℂ) + b) 1 z := by
      simpa using ((hasDerivAt_id z).add_const (a * (τ : ℂ))).add_const b
    simpa only [Function.comp_def, mul_one] using
      (hasDerivAt_jacobiTheta₂_fst (z + a * (τ : ℂ) + b) τ.im_pos).comp z hlin
  convert hexp.mul hθ using 1
  · ext w; exact jacobiThetaChar_def a b τ w
  · ring

/-- For fixed $a, b \in \mathbb{C}$ and $\tau \in \mathbb{H}$,
$z \mapsto \theta_{a, b}(\tau, z)$ is entire on $\mathbb{C}$. -/
theorem differentiable_jacobiThetaChar (a b : ℂ) (τ : ℍ) :
    Differentiable ℂ (jacobiThetaChar a b τ) :=
  fun z ↦ (hasDerivAt_jacobiThetaChar_aux a b τ z).differentiableAt

/-- Integer shift in the first characteristic parameter:
$\theta_{a + k, b}(\tau, z) = \theta_{a, b}(\tau, z)$ for $k \in \mathbb{Z}$. -/
theorem jacobiThetaChar_add_int_left (a b : ℂ) (k : ℤ) (τ : ℍ) (z : ℂ) :
    jacobiThetaChar (a + k) b τ z = jacobiThetaChar a b τ z := by
  refine (hasSum_jacobiThetaChar (a + k) b τ z).unique ?_
  rw [← (Equiv.subRight k).hasSum_iff]
  refine (hasSum_jacobiThetaChar a b τ z).congr_fun fun n ↦ ?_
  simp only [Function.comp_def, Equiv.subRight_apply]
  congr 2 <;> (push_cast; ring)

/-- Unit shift in the first characteristic parameter:
$\theta_{a + 1, b}(\tau, z) = \theta_{a, b}(\tau, z)$. -/
theorem jacobiThetaChar_add_one_left (a b : ℂ) (τ : ℍ) (z : ℂ) :
    jacobiThetaChar (a + 1) b τ z = jacobiThetaChar a b τ z := by
  simpa using jacobiThetaChar_add_int_left a b 1 τ z

/-- Integer shift in the second characteristic parameter:
$\theta_{a, b + k}(\tau, z) = e^{2\pi i a k}\,\theta_{a, b}(\tau, z)$ for $k \in \mathbb{Z}$. -/
theorem jacobiThetaChar_add_int_right (a b : ℂ) (k : ℤ) (τ : ℍ) (z : ℂ) :
    jacobiThetaChar a (b + k) τ z = cexp (2 * π * Complex.I * a * k) * jacobiThetaChar a b τ z := by
  refine (hasSum_jacobiThetaChar a (b + k) τ z).unique
    (((hasSum_jacobiThetaChar a b τ z).mul_left _).congr_fun fun n ↦ ?_)
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨n * k, by push_cast; ring⟩

/-- Unit shift in the second characteristic parameter:
$\theta_{a, b + 1}(\tau, z) = e^{2\pi i a}\,\theta_{a, b}(\tau, z)$. -/
theorem jacobiThetaChar_add_one_right (a b : ℂ) (τ : ℍ) (z : ℂ) :
    jacobiThetaChar a (b + 1) τ z = cexp (2 * π * Complex.I * a) * jacobiThetaChar a b τ z := by
  simpa using jacobiThetaChar_add_int_right a b 1 τ z

/-- Simultaneous sign reversal of characteristics and argument preserves $\theta_{a, b}(\tau, z)$:
$\theta_{-a, -b}(\tau, -z) = \theta_{a, b}(\tau, z)$. -/
theorem jacobiThetaChar_neg_params (a b : ℂ) (τ : ℍ) (z : ℂ) :
    jacobiThetaChar (-a) (-b) τ (-z) = jacobiThetaChar a b τ z := by
  rw [jacobiThetaChar_def, jacobiThetaChar_def,
    show -z + -a * (τ : ℂ) + -b = -(z + a * (τ : ℂ) + b) by ring, jacobiTheta₂_neg_left]
  congr 2; ring

/-- Quasi-periodicity of $\theta_{a, b}(\tau, z)$ under $z \mapsto z + 1$:
$\theta_{a, b}(\tau, z + 1) = e^{2\pi i a}\,\theta_{a, b}(\tau, z)$. -/
theorem jacobiThetaChar_add_one (a b : ℂ) (τ : ℍ) (z : ℂ) :
    jacobiThetaChar a b τ (z + 1) = cexp (2 * π * Complex.I * a) * jacobiThetaChar a b τ z := by
  rw [jacobiThetaChar_def, jacobiThetaChar_def,
    show z + 1 + a * (τ : ℂ) + b = z + a * (τ : ℂ) + b + 1 by ring, jacobiTheta₂_add_left,
    ← mul_assoc, ← Complex.exp_add]
  congr 2; ring

/-- Quasi-periodicity of $\theta_{a, b}(\tau, z)$ under $z \mapsto z + \tau$:
$\theta_{a, b}(\tau, z + \tau) = e^{-\pi i \tau - 2\pi i (z + b)}\,\theta_{a, b}(\tau, z)$. -/
theorem jacobiThetaChar_add_tau (a b : ℂ) (τ : ℍ) (z : ℂ) :
    jacobiThetaChar a b τ (z + τ) =
      cexp (-π * Complex.I * (τ : ℂ) - 2 * π * Complex.I * (z + b)) *
        jacobiThetaChar a b τ z := by
  rw [jacobiThetaChar_def, jacobiThetaChar_def,
    show z + (τ : ℂ) + a * (τ : ℂ) + b = z + a * (τ : ℂ) + b + (τ : ℂ) by ring,
    jacobiTheta₂_add_left', ← mul_assoc, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add]
  congr 2; ring

/-- Full lattice transformation law of $\theta_{a, b}(\tau, z)$ under $z \mapsto z + m\tau + n$. -/
theorem jacobiThetaChar_add_int_mul_tau_add_int (a b : ℂ) (τ : ℍ) (z : ℂ) (m n : ℤ) :
    jacobiThetaChar a b τ (z + m * (τ : ℂ) + n) =
      cexp (2 * π * Complex.I * (a * n - b * m) - π * Complex.I * (m : ℂ) ^ 2 * (τ : ℂ) -
        2 * π * Complex.I * m * z) * jacobiThetaChar a b τ z := by
  refine (hasSum_jacobiThetaChar a b τ (z + m * (τ : ℂ) + n)).unique ?_
  rw [← (Equiv.subRight m).hasSum_iff]
  refine ((hasSum_jacobiThetaChar a b τ z).mul_left _).congr_fun fun k ↦ ?_
  simp only [Function.comp_def, Equiv.subRight_apply]
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨(k - m) * n, by push_cast; ring⟩

/-- Exact zero locus of $\theta_{a, b}(\tau, z)$:
$\theta_{a, b}(\tau, z) = 0 \iff z + a\tau + b + (1 + \tau)/2 \in \mathbb{Z}\tau + \mathbb{Z}$. -/
@[simp]
theorem jacobiThetaChar_eq_zero_iff (a b : ℂ) (τ : ℍ) (z : ℂ) :
    jacobiThetaChar a b τ z = 0 ↔
      z + a * (τ : ℂ) + b + (1 + (τ : ℂ)) / 2 ∈ τ.periodPair.lattice := by
  rw [jacobiThetaChar_def, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _),
    jacobiTheta₂_eq_zero_iff τ.im_pos]

/-- Modular $S$-transformation of $\theta_{a, b}(\tau, z)$ under $S \cdot \tau = -1/\tau$. -/
theorem jacobiThetaChar_S (a b : ℂ) (τ : ℍ) (z : ℂ) :
    jacobiThetaChar a b (ModularGroup.S • τ) (z / (τ : ℂ)) =
      (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
        cexp (π * Complex.I * z ^ 2 / (τ : ℂ) + 2 * π * Complex.I * a * b) *
        jacobiThetaChar b (-a) τ z := by
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hS : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
    rw [modular_S_smul, coe_mk, neg_div, one_div, inv_neg]
  have hcpow : (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
    exact Or.inl (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hτ)
  have hw' : jacobiTheta₂ ((z + b * (τ : ℂ) - a) / (τ : ℂ)) (-1 / (τ : ℂ)) =
      (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
        cexp (π * Complex.I * (z + b * (τ : ℂ) - a) ^ 2 / (τ : ℂ)) *
        jacobiTheta₂ (z + b * (τ : ℂ) - a) τ := by
    symm
    rw [jacobiTheta₂_functional_equation (z + b * (τ : ℂ) - a) (τ : ℂ)]
    field_simp [hcpow]
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have hargL : z / (τ : ℂ) + a * (-1 / (τ : ℂ)) + b = (z + b * (τ : ℂ) - a) / (τ : ℂ) := by
    field_simp [hτ]; ring
  have hargR : z + b * (τ : ℂ) + (-a) = z + b * (τ : ℂ) - a := by ring
  rw [jacobiThetaChar_def, jacobiThetaChar_def, hS, hargL, hargR, hw']
  have hexp_eq : cexp (π * Complex.I * a ^ 2 * (-1 / (τ : ℂ)) +
        2 * π * Complex.I * a * (z / (τ : ℂ) + b)) *
      cexp (π * Complex.I * (z + b * (τ : ℂ) - a) ^ 2 / (τ : ℂ)) =
      cexp (π * Complex.I * z ^ 2 / (τ : ℂ) + 2 * π * Complex.I * a * b) *
        cexp (π * Complex.I * b ^ 2 * (τ : ℂ) + 2 * π * Complex.I * b * (z + -a)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; field_simp [hτ]; ring
  linear_combination (jacobiTheta₂ (z + b * (τ : ℂ) - a) τ * (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) *
    hexp_eq

private lemma jacobiThetaChar_add_half (a b : ℂ) (τ : ℍ) (z : ℂ) :
    jacobiThetaChar a b τ (z + 1 / 2) = jacobiThetaChar a (b + 1 / 2) τ z := by
  rw [jacobiThetaChar_def, jacobiThetaChar_def]; congr 2 <;> ring

private lemma jacobiThetaChar_add_half_tau (a b : ℂ) (τ : ℍ) (z : ℂ) :
    jacobiThetaChar a b τ (z + (τ : ℂ) / 2) =
      cexp (-π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * (z + b)) *
        jacobiThetaChar (a + 1 / 2) b τ z := by
  rw [jacobiThetaChar_def, jacobiThetaChar_def, ← mul_assoc, ← Complex.exp_add]
  congr 2 <;> ring

/-! ### Mumford's Four Classical Theta Functions -/

/-- Mumford's even theta function $\theta_{00}(\tau, z) = \theta_{0, 0}(\tau, z)$. -/
def theta00 (τ : ℍ) (z : ℂ) : ℂ := jacobiThetaChar 0 0 τ z

/-- Defining formula for `PaperLib.UpperHalfPlane.theta00`. -/
theorem theta00_def (τ : ℍ) (z : ℂ) : theta00 τ z = jacobiThetaChar 0 0 τ z := by rfl

/-- Mumford's even theta function $\theta_{01}(\tau, z) = \theta_{0, 1/2}(\tau, z)$. -/
def theta01 (τ : ℍ) (z : ℂ) : ℂ := jacobiThetaChar 0 (1 / 2) τ z

/-- Defining formula for `PaperLib.UpperHalfPlane.theta01`. -/
theorem theta01_def (τ : ℍ) (z : ℂ) : theta01 τ z = jacobiThetaChar 0 (1 / 2) τ z := by rfl

/-- Mumford's even theta function $\theta_{10}(\tau, z) = \theta_{1/2, 0}(\tau, z)$. -/
def theta10 (τ : ℍ) (z : ℂ) : ℂ := jacobiThetaChar (1 / 2) 0 τ z

/-- Defining formula for `PaperLib.UpperHalfPlane.theta10`. -/
theorem theta10_def (τ : ℍ) (z : ℂ) : theta10 τ z = jacobiThetaChar (1 / 2) 0 τ z := by rfl

/-- Mumford's odd theta function $\theta_{11}(\tau, z) = \theta_{1/2, 1/2}(\tau, z)$. -/
def theta11 (τ : ℍ) (z : ℂ) : ℂ := jacobiThetaChar (1 / 2) (1 / 2) τ z

/-- Defining formula for `PaperLib.UpperHalfPlane.theta11`. -/
theorem theta11_def (τ : ℍ) (z : ℂ) : theta11 τ z = jacobiThetaChar (1 / 2) (1 / 2) τ z := by rfl

/-- Bridge between $\theta_{00}$ and Mathlib's `jacobiTheta₂`:
$\theta_{00}(\tau, z) = \theta_2(z, \tau)$. -/
theorem theta00_eq_jacobiTheta₂ (τ : ℍ) (z : ℂ) : theta00 τ z = jacobiTheta₂ z τ := by
  simp [theta00_def, jacobiThetaChar_def]

/-- Bridge between $\theta_{01}$ and Mathlib's `jacobiTheta₂`. -/
theorem theta01_eq_jacobiTheta₂ (τ : ℍ) (z : ℂ) : theta01 τ z = jacobiTheta₂ (z + 1 / 2) τ := by
  simp [theta01_def, jacobiThetaChar_def]

/-- Bridge between $\theta_{11}$ and `UpperHalfPlane.jacobiOddTheta`. -/
theorem theta11_eq_jacobiOddTheta (τ : ℍ) (z : ℂ) : theta11 τ z = τ.jacobiOddTheta z := by
  rw [theta11_def, jacobiThetaChar_def, jacobiOddTheta_def]
  congr 2 <;> ring

/-- Series expansion of $\theta_{00}(\tau, z)$ over $n \in \mathbb{Z}$. -/
theorem hasSum_theta00 (τ : ℍ) (z : ℂ) :
    HasSum (fun n : ℤ ↦ cexp (π * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ) +
      2 * π * Complex.I * (n : ℂ) * z)) (theta00 τ z) := by
  simpa [theta00_def] using hasSum_jacobiThetaChar 0 0 τ z

/-- Series expansion of $\theta_{01}(\tau, z)$ over $n \in \mathbb{Z}$. -/
theorem hasSum_theta01 (τ : ℍ) (z : ℂ) :
    HasSum (fun n : ℤ ↦ cexp (π * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ) +
      2 * π * Complex.I * (n : ℂ) * (z + 1 / 2))) (theta01 τ z) := by
  simpa [theta01_def] using hasSum_jacobiThetaChar 0 (1 / 2) τ z

/-- Series expansion of $\theta_{10}(\tau, z)$ over $n \in \mathbb{Z}$. -/
theorem hasSum_theta10 (τ : ℍ) (z : ℂ) :
    HasSum (fun n : ℤ ↦ cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) +
      2 * π * Complex.I * ((n : ℂ) + 1 / 2) * z)) (theta10 τ z) := by
  simpa [theta10_def] using hasSum_jacobiThetaChar (1 / 2) 0 τ z

/-- Series expansion of $\theta_{11}(\tau, z)$ over $n \in \mathbb{Z}$. -/
theorem hasSum_theta11 (τ : ℍ) (z : ℂ) :
    HasSum (fun n : ℤ ↦ cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) +
      2 * π * Complex.I * ((n : ℂ) + 1 / 2) * (z + 1 / 2))) (theta11 τ z) := by
  simpa [theta11_def] using hasSum_jacobiThetaChar (1 / 2) (1 / 2) τ z

/-- For fixed $\tau \in \mathbb{H}$, $z \mapsto \theta_{00}(\tau, z)$ is entire on $\mathbb{C}$. -/
theorem differentiable_theta00 (τ : ℍ) : Differentiable ℂ (theta00 τ) := by
  simpa only [funext (theta00_def τ)] using differentiable_jacobiThetaChar 0 0 τ

/-- For fixed $\tau \in \mathbb{H}$, $z \mapsto \theta_{01}(\tau, z)$ is entire on $\mathbb{C}$. -/
theorem differentiable_theta01 (τ : ℍ) : Differentiable ℂ (theta01 τ) := by
  simpa only [funext (theta01_def τ)] using differentiable_jacobiThetaChar 0 (1 / 2) τ

/-- For fixed $\tau \in \mathbb{H}$, $z \mapsto \theta_{10}(\tau, z)$ is entire on $\mathbb{C}$. -/
theorem differentiable_theta10 (τ : ℍ) : Differentiable ℂ (theta10 τ) := by
  simpa only [funext (theta10_def τ)] using differentiable_jacobiThetaChar (1 / 2) 0 τ

/-- For fixed $\tau \in \mathbb{H}$, $z \mapsto \theta_{11}(\tau, z)$ is entire on $\mathbb{C}$. -/
theorem differentiable_theta11 (τ : ℍ) : Differentiable ℂ (theta11 τ) := by
  simpa only [funext (theta11_def τ)] using differentiable_jacobiThetaChar (1 / 2) (1 / 2) τ

/-- $\theta_{00}$ is even in $z$: $\theta_{00}(\tau, -z) = \theta_{00}(\tau, z)$. -/
@[simp]
theorem theta00_neg (τ : ℍ) (z : ℂ) : theta00 τ (-z) = theta00 τ z := by
  simpa [theta00_def] using jacobiThetaChar_neg_params 0 0 τ z

/-- $\theta_{01}$ is even in $z$: $\theta_{01}(\tau, -z) = \theta_{01}(\tau, z)$. -/
@[simp]
theorem theta01_neg (τ : ℍ) (z : ℂ) : theta01 τ (-z) = theta01 τ z := by
  have h := jacobiThetaChar_add_one_right 0 (-(1 / 2)) τ z
  have hneg := jacobiThetaChar_neg_params 0 (1 / 2) τ (-z)
  simp only [neg_zero, neg_neg, mul_zero, Complex.exp_zero, one_mul,
    show -(1 / 2 : ℂ) + 1 = 1 / 2 by ring] at h hneg
  rw [theta01_def, theta01_def, ← hneg, ← h]

/-- $\theta_{10}$ is even in $z$: $\theta_{10}(\tau, -z) = \theta_{10}(\tau, z)$. -/
@[simp]
theorem theta10_neg (τ : ℍ) (z : ℂ) : theta10 τ (-z) = theta10 τ z := by
  have h := jacobiThetaChar_add_one_left (-(1 / 2)) 0 τ z
  have hneg := jacobiThetaChar_neg_params (1 / 2) 0 τ (-z)
  simp only [neg_zero, neg_neg, show -(1 / 2 : ℂ) + 1 = 1 / 2 by ring] at h hneg
  rw [theta10_def, theta10_def, ← hneg, ← h]

/-- $\theta_{11}$ is odd in $z$: $\theta_{11}(\tau, -z) = -\theta_{11}(\tau, z)$. -/
@[simp]
theorem theta11_neg (τ : ℍ) (z : ℂ) : theta11 τ (-z) = -theta11 τ z := by
  rw [theta11_eq_jacobiOddTheta, theta11_eq_jacobiOddTheta, jacobiOddTheta_neg]

/-- At $z = 0$, $\theta_{11}$ vanishes: $\theta_{11}(\tau, 0) = 0$. -/
@[simp]
theorem theta11_zero (τ : ℍ) : theta11 τ 0 = 0 := by
  rw [theta11_eq_jacobiOddTheta, jacobiOddTheta_zero]

/-- Zero locus of $\theta_{00}$:
$\theta_{00}(\tau, z) = 0 \iff z + (1 + \tau)/2 \in \mathbb{Z}\tau + \mathbb{Z}$. -/
@[simp]
theorem theta00_eq_zero_iff (τ : ℍ) (z : ℂ) :
    theta00 τ z = 0 ↔ z + (1 + (τ : ℂ)) / 2 ∈ τ.periodPair.lattice := by
  simp [theta00_def]

/-- Zero locus of $\theta_{01}$:
$\theta_{01}(\tau, z) = 0 \iff z + \tau/2 \in \mathbb{Z}\tau + \mathbb{Z}$. -/
@[simp]
theorem theta01_eq_zero_iff (τ : ℍ) (z : ℂ) :
    theta01 τ z = 0 ↔ z + (τ : ℂ) / 2 ∈ τ.periodPair.lattice := by
  rw [theta01_def, jacobiThetaChar_eq_zero_iff,
    show z + 0 * (τ : ℂ) + 1 / 2 + (1 + (τ : ℂ)) / 2 = z + (τ : ℂ) / 2 + 1 by ring]
  exact τ.periodPair.lattice.add_mem_iff_left τ.one_mem_lattice_periodPair

/-- Zero locus of $\theta_{10}$:
$\theta_{10}(\tau, z) = 0 \iff z + 1/2 \in \mathbb{Z}\tau + \mathbb{Z}$. -/
@[simp]
theorem theta10_eq_zero_iff (τ : ℍ) (z : ℂ) :
    theta10 τ z = 0 ↔ z + 1 / 2 ∈ τ.periodPair.lattice := by
  rw [theta10_def, jacobiThetaChar_eq_zero_iff,
    show z + 1 / 2 * (τ : ℂ) + 0 + (1 + (τ : ℂ)) / 2 = z + 1 / 2 + (τ : ℂ) by ring]
  exact τ.periodPair.lattice.add_mem_iff_left τ.coe_mem_lattice_periodPair

/-- Zero locus of $\theta_{11}$:
$\theta_{11}(\tau, z) = 0 \iff z \in \mathbb{Z}\tau + \mathbb{Z}$. -/
@[simp]
theorem theta11_eq_zero_iff (τ : ℍ) (z : ℂ) :
    theta11 τ z = 0 ↔ z ∈ τ.periodPair.lattice := by
  rw [theta11_eq_jacobiOddTheta, jacobiOddTheta_eq_zero_iff]

/-! ### Half-Period Shifts -/

/-- Half-period shift $\theta_{00}(\tau, z + 1/2) = \theta_{01}(\tau, z)$. -/
theorem theta00_add_half (τ : ℍ) (z : ℂ) : theta00 τ (z + 1 / 2) = theta01 τ z := by
  rw [theta00_def, theta01_def, jacobiThetaChar_add_half, zero_add]

/-- Half-period shift $\theta_{01}(\tau, z + 1/2) = \theta_{00}(\tau, z)$. -/
theorem theta01_add_half (τ : ℍ) (z : ℂ) : theta01 τ (z + 1 / 2) = theta00 τ z := by
  have h := jacobiThetaChar_add_one_right 0 0 τ z
  simp only [mul_zero, Complex.exp_zero, one_mul, zero_add] at h
  rw [theta01_def, theta00_def, jacobiThetaChar_add_half,
    show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, h]

/-- Half-period shift $\theta_{10}(\tau, z + 1/2) = \theta_{11}(\tau, z)$. -/
theorem theta10_add_half (τ : ℍ) (z : ℂ) : theta10 τ (z + 1 / 2) = theta11 τ z := by
  rw [theta10_def, theta11_def, jacobiThetaChar_add_half, zero_add]

/-- Half-period shift $\theta_{11}(\tau, z + 1/2) = -\theta_{10}(\tau, z)$. -/
theorem theta11_add_half (τ : ℍ) (z : ℂ) : theta11 τ (z + 1 / 2) = -theta10 τ z := by
  have h := jacobiThetaChar_add_one_right (1 / 2) 0 τ z
  have hexp : cexp (2 * π * Complex.I * (1 / 2 : ℂ)) = -1 := by
    rw [show (2 : ℂ) * π * Complex.I * (1 / 2) = π * Complex.I by ring, Complex.exp_pi_mul_I]
  rw [zero_add, hexp, neg_one_mul] at h
  rw [theta11_def, theta10_def, jacobiThetaChar_add_half,
    show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, h]

private lemma exp_half_tau_add_half (τ : ℍ) (z : ℂ) :
    cexp (-π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * (z + 1 / 2)) =
      -Complex.I * cexp (-π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * z) := by
  rw [show -π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * (z + 1 / 2) =
      -π / 2 * Complex.I + (-π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * z) by ring,
    Complex.exp_add, Complex.exp_neg_pi_div_two_mul_I]

/-- Half-period shift $\theta_{00}(\tau, z + \tau/2)$. -/
theorem theta00_add_half_tau (τ : ℍ) (z : ℂ) :
    theta00 τ (z + (τ : ℂ) / 2) =
      cexp (-π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * z) * theta10 τ z := by
  simp [theta00_def, theta10_def, jacobiThetaChar_add_half_tau]

/-- Half-period shift $\theta_{01}(\tau, z + \tau/2)$. -/
theorem theta01_add_half_tau (τ : ℍ) (z : ℂ) :
    theta01 τ (z + (τ : ℂ) / 2) =
      -Complex.I * cexp (-π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * z) * theta11 τ z := by
  rw [theta01_def, theta11_def, jacobiThetaChar_add_half_tau, zero_add, exp_half_tau_add_half]

/-- Half-period shift $\theta_{10}(\tau, z + \tau/2)$. -/
theorem theta10_add_half_tau (τ : ℍ) (z : ℂ) :
    theta10 τ (z + (τ : ℂ) / 2) =
      cexp (-π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * z) * theta00 τ z := by
  rw [theta10_def, theta00_def, jacobiThetaChar_add_half_tau, add_zero,
    show (1 / 2 : ℂ) + 1 / 2 = 0 + 1 by norm_num, jacobiThetaChar_add_one_left]

/-- Half-period shift $\theta_{11}(\tau, z + \tau/2)$. -/
theorem theta11_add_half_tau (τ : ℍ) (z : ℂ) :
    theta11 τ (z + (τ : ℂ) / 2) =
      -Complex.I * cexp (-π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * z) * theta01 τ z := by
  rw [theta11_def, theta01_def, jacobiThetaChar_add_half_tau,
    show (1 / 2 : ℂ) + 1 / 2 = 0 + 1 by norm_num, jacobiThetaChar_add_one_left,
    exp_half_tau_add_half]

/-! ### Period and Full Lattice Shifts -/

/-- Translation by $1$ fixes $\theta_{00}$: $\theta_{00}(\tau, z + 1) = \theta_{00}(\tau, z)$. -/
@[simp]
theorem theta00_add_one (τ : ℍ) (z : ℂ) : theta00 τ (z + 1) = theta00 τ z := by
  simp [theta00_def, jacobiThetaChar_add_one]

/-- Translation by $1$ fixes $\theta_{01}$: $\theta_{01}(\tau, z + 1) = \theta_{01}(\tau, z)$. -/
@[simp]
theorem theta01_add_one (τ : ℍ) (z : ℂ) : theta01 τ (z + 1) = theta01 τ z := by
  simp [theta01_def, jacobiThetaChar_add_one]

/-- Translation by $1$ negates $\theta_{10}$: $\theta_{10}(\tau, z + 1) = -\theta_{10}(\tau, z)$. -/
@[simp]
theorem theta10_add_one (τ : ℍ) (z : ℂ) : theta10 τ (z + 1) = -theta10 τ z := by
  rw [theta10_def, theta10_def, jacobiThetaChar_add_one,
    show 2 * π * Complex.I * (1 / 2 : ℂ) = π * Complex.I by ring, Complex.exp_pi_mul_I,
    neg_one_mul]

/-- Translation by $1$ negates $\theta_{11}$: $\theta_{11}(\tau, z + 1) = -\theta_{11}(\tau, z)$. -/
@[simp]
theorem theta11_add_one (τ : ℍ) (z : ℂ) : theta11 τ (z + 1) = -theta11 τ z := by
  rw [theta11_eq_jacobiOddTheta, theta11_eq_jacobiOddTheta, jacobiOddTheta_add_one]

/-- Quasi-periodicity of $\theta_{00}$ under $z \mapsto z + \tau$. -/
theorem theta00_add_tau (τ : ℍ) (z : ℂ) :
    theta00 τ (z + τ) =
      cexp (-π * Complex.I * (τ : ℂ) - 2 * π * Complex.I * z) * theta00 τ z := by
  simpa [theta00_def] using jacobiThetaChar_add_tau 0 0 τ z

/-- Quasi-periodicity of $\theta_{01}$ under $z \mapsto z + \tau$. -/
theorem theta01_add_tau (τ : ℍ) (z : ℂ) :
    theta01 τ (z + τ) =
      -cexp (-π * Complex.I * (τ : ℂ) - 2 * π * Complex.I * z) * theta01 τ z := by
  rw [theta01_def, theta01_def, jacobiThetaChar_add_tau,
    show -π * Complex.I * (τ : ℂ) - 2 * π * Complex.I * (z + 1 / 2) =
      -(π * Complex.I) + (-π * Complex.I * (τ : ℂ) - 2 * π * Complex.I * z) by ring,
    Complex.exp_add, Complex.exp_neg_pi_mul_I, neg_one_mul]

/-- Quasi-periodicity of $\theta_{10}$ under $z \mapsto z + \tau$. -/
theorem theta10_add_tau (τ : ℍ) (z : ℂ) :
    theta10 τ (z + τ) =
      cexp (-π * Complex.I * (τ : ℂ) - 2 * π * Complex.I * z) * theta10 τ z := by
  simpa [theta10_def] using jacobiThetaChar_add_tau (1 / 2) 0 τ z

/-- Quasi-periodicity of $\theta_{11}$ under $z \mapsto z + \tau$. -/
theorem theta11_add_tau (τ : ℍ) (z : ℂ) :
    theta11 τ (z + τ) =
      -cexp (-π * Complex.I * (τ : ℂ) - 2 * π * Complex.I * z) * theta11 τ z := by
  rw [theta11_eq_jacobiOddTheta, theta11_eq_jacobiOddTheta, jacobiOddTheta_add_tau]

/-- Full elliptic transformation law of $\theta_{00}$ under $z \mapsto z + m\tau + n$. -/
theorem theta00_add_int_mul_tau_add_int (τ : ℍ) (z : ℂ) (m n : ℤ) :
    theta00 τ (z + m * (τ : ℂ) + n) =
      cexp (-π * Complex.I * (m : ℂ) ^ 2 * (τ : ℂ) - 2 * π * Complex.I * m * z) *
        theta00 τ z := by
  simpa [theta00_def] using jacobiThetaChar_add_int_mul_tau_add_int 0 0 τ z m n

/-- Full elliptic transformation law of $\theta_{01}$ under $z \mapsto z + m\tau + n$. -/
theorem theta01_add_int_mul_tau_add_int (τ : ℍ) (z : ℂ) (m n : ℤ) :
    theta01 τ (z + m * (τ : ℂ) + n) =
      (-1 : ℂ) ^ m *
        cexp (-π * Complex.I * (m : ℂ) ^ 2 * (τ : ℂ) - 2 * π * Complex.I * m * z) *
        theta01 τ z := by
  rw [theta01_def, theta01_def, jacobiThetaChar_add_int_mul_tau_add_int,
    ← Complex.exp_neg_pi_mul_I, ← exp_intCast_mul, ← Complex.exp_add]
  congr 2; ring

/-- Full elliptic transformation law of $\theta_{10}$ under $z \mapsto z + m\tau + n$. -/
theorem theta10_add_int_mul_tau_add_int (τ : ℍ) (z : ℂ) (m n : ℤ) :
    theta10 τ (z + m * (τ : ℂ) + n) =
      (-1 : ℂ) ^ n *
        cexp (-π * Complex.I * (m : ℂ) ^ 2 * (τ : ℂ) - 2 * π * Complex.I * m * z) *
        theta10 τ z := by
  rw [theta10_def, theta10_def, jacobiThetaChar_add_int_mul_tau_add_int,
    ← Complex.exp_pi_mul_I, ← exp_intCast_mul, ← Complex.exp_add]
  congr 2; ring

/-- Full elliptic transformation law of $\theta_{11}$ under $z \mapsto z + m\tau + n$. -/
theorem theta11_add_int_mul_tau_add_int (τ : ℍ) (z : ℂ) (m n : ℤ) :
    theta11 τ (z + m * (τ : ℂ) + n) =
      (-1 : ℂ) ^ (m + n) *
        cexp (-π * Complex.I * (m : ℂ) ^ 2 * (τ : ℂ) - 2 * π * Complex.I * m * z) *
        theta11 τ z := by
  rw [theta11_eq_jacobiOddTheta, theta11_eq_jacobiOddTheta]
  exact jacobiOddTheta_add_int_mul_tau_add_int τ z m n

/-! ### Modular `S`- and `T`-Transformations -/

/-- Modular $S$-transformation of $\theta_{00}$. -/
theorem theta00_S (τ : ℍ) (z : ℂ) :
    theta00 (ModularGroup.S • τ) (z / (τ : ℂ)) =
      (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * cexp (π * Complex.I * z ^ 2 / (τ : ℂ)) *
        theta00 τ z := by
  simpa [theta00_def] using jacobiThetaChar_S 0 0 τ z

/-- Modular $S$-transformation of $\theta_{01}$. -/
theorem theta01_S (τ : ℍ) (z : ℂ) :
    theta01 (ModularGroup.S • τ) (z / (τ : ℂ)) =
      (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * cexp (π * Complex.I * z ^ 2 / (τ : ℂ)) *
        theta10 τ z := by
  simpa [theta01_def, theta10_def] using jacobiThetaChar_S 0 (1 / 2) τ z

/-- Modular $S$-transformation of $\theta_{10}$. -/
theorem theta10_S (τ : ℍ) (z : ℂ) :
    theta10 (ModularGroup.S • τ) (z / (τ : ℂ)) =
      (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * cexp (π * Complex.I * z ^ 2 / (τ : ℂ)) *
        theta01 τ z := by
  have h := jacobiThetaChar_S (1 / 2) 0 τ z
  simp only [mul_zero, add_zero] at h
  have hshift := jacobiThetaChar_add_one_right 0 (-(1 / 2)) τ z
  simp only [mul_zero, Complex.exp_zero, one_mul,
    show -(1 / 2 : ℂ) + 1 = 1 / 2 by ring] at hshift
  rw [theta10_def, theta01_def, h, hshift]

/-- Modular $S$-transformation of $\theta_{11}$. -/
theorem theta11_S (τ : ℍ) (z : ℂ) :
    theta11 (ModularGroup.S • τ) (z / (τ : ℂ)) =
      -Complex.I * (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * cexp (π * Complex.I * z ^ 2 / (τ : ℂ)) *
        theta11 τ z := by
  have h := jacobiThetaChar_S (1 / 2) (1 / 2) τ z
  have hshift := jacobiThetaChar_add_one_right (1 / 2) (-(1 / 2)) τ z
  have hexp1 : cexp (2 * π * Complex.I * (1 / 2 : ℂ)) = -1 := by
    rw [show (2 : ℂ) * π * Complex.I * (1 / 2) = π * Complex.I by ring, Complex.exp_pi_mul_I]
  rw [show -(1 / 2 : ℂ) + 1 = 1 / 2 by ring, hexp1, neg_one_mul] at hshift
  have hshift' : jacobiThetaChar (1 / 2) (-(1 / 2)) τ z = -theta11 τ z := by
    rw [theta11_def, ← neg_inj, neg_neg, ← hshift]
  have hexp2 : cexp (π * Complex.I * z ^ 2 / (τ : ℂ) + 2 * π * Complex.I * (1 / 2) * (1 / 2)) =
      Complex.I * cexp (π * Complex.I * z ^ 2 / (τ : ℂ)) := by
    rw [show π * Complex.I * z ^ 2 / (τ : ℂ) + 2 * π * Complex.I * (1 / 2) * (1 / 2) =
        π / 2 * Complex.I + π * Complex.I * z ^ 2 / (τ : ℂ) by ring,
      Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  rw [theta11_def, h, hshift', hexp2]; ring

private lemma coe_T_smul_eq (τ : ℍ) : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
  rw [modular_T_smul, coe_vadd, add_comm, Complex.ofReal_one]

private lemma int_sq_sub_int_even (n : ℤ) : ∃ m : ℤ, n ^ 2 - n = 2 * m := by
  obtain ⟨m, hm⟩ := Int.even_mul_pred_self n
  exact ⟨m, by linear_combination hm⟩

/-- Modular $T$-transformation: $\theta_{00}(\tau + 1, z) = \theta_{01}(\tau, z)$. -/
theorem theta00_T (τ : ℍ) (z : ℂ) : theta00 (ModularGroup.T • τ) z = theta01 τ z := by
  refine (hasSum_theta00 (ModularGroup.T • τ) z).unique
    ((hasSum_theta01 τ z).congr_fun fun n ↦ ?_)
  rw [coe_T_smul_eq, Complex.exp_eq_exp_iff_exists_int]
  obtain ⟨m, hm⟩ := int_sq_sub_int_even n
  refine ⟨m, ?_⟩
  have hm' : ((n : ℂ) ^ 2 - (n : ℂ)) = 2 * (m : ℂ) := by exact_mod_cast hm
  linear_combination (π * Complex.I) * hm'

/-- Modular $T$-transformation: $\theta_{01}(\tau + 1, z) = \theta_{00}(\tau, z)$. -/
theorem theta01_T (τ : ℍ) (z : ℂ) : theta01 (ModularGroup.T • τ) z = theta00 τ z := by
  refine (hasSum_theta01 (ModularGroup.T • τ) z).unique
    ((hasSum_theta00 τ z).congr_fun fun n ↦ ?_)
  rw [coe_T_smul_eq, Complex.exp_eq_exp_iff_exists_int]
  obtain ⟨m, hm⟩ := int_sq_sub_int_even (-n)
  refine ⟨m, ?_⟩
  have hm' : ((n : ℂ) ^ 2 + (n : ℂ)) = 2 * (m : ℂ) := by
    have hsq : (-n) ^ 2 - (-n) = n ^ 2 + n := by ring
    exact_mod_cast hsq.symm.trans hm
  linear_combination (π * Complex.I) * hm'

private lemma exp_pi_I_add_half_sq_add_one (n : ℤ) (τ z w : ℂ) :
    cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ + 1) +
        2 * π * Complex.I * ((n : ℂ) + 1 / 2) * (z + w)) =
      cexp (π * Complex.I / 4) *
        cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
          2 * π * Complex.I * ((n : ℂ) + 1 / 2) * (z + w)) := by
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  obtain ⟨m, hm⟩ := int_sq_sub_int_even (-n)
  refine ⟨m, ?_⟩
  have hm' : ((n : ℂ) ^ 2 + (n : ℂ)) = 2 * (m : ℂ) := by
    have hsq : (-n) ^ 2 - (-n) = n ^ 2 + n := by ring
    exact_mod_cast hsq.symm.trans hm
  linear_combination (π * Complex.I) * hm'

/-- Modular $T$-transformation:
$\theta_{10}(\tau + 1, z) = e^{\pi i / 4}\,\theta_{10}(\tau, z)$. -/
theorem theta10_T (τ : ℍ) (z : ℂ) :
    theta10 (ModularGroup.T • τ) z = cexp (π * Complex.I / 4) * theta10 τ z := by
  refine (hasSum_theta10 (ModularGroup.T • τ) z).unique
    (((hasSum_theta10 τ z).mul_left _).congr_fun fun n ↦ ?_)
  rw [coe_T_smul_eq]
  simpa using exp_pi_I_add_half_sq_add_one n (τ : ℂ) z 0

/-- Modular $T$-transformation:
$\theta_{11}(\tau + 1, z) = e^{\pi i / 4}\,\theta_{11}(\tau, z)$. -/
theorem theta11_T (τ : ℍ) (z : ℂ) :
    theta11 (ModularGroup.T • τ) z = cexp (π * Complex.I / 4) * theta11 τ z := by
  refine (hasSum_theta11 (ModularGroup.T • τ) z).unique
    (((hasSum_theta11 τ z).mul_left _).congr_fun fun n ↦ ?_)
  rw [coe_T_smul_eq]
  exact exp_pi_I_add_half_sq_add_one n (τ : ℂ) z (1 / 2)

/-! ### Product Formulas, Eta-Quotient Theta Constants, and Jacobi's Derivative Formula -/

private lemma exp_pi_I_natAbs_sq (τ : ℍ) (n : ℤ) :
    cexp (π * Complex.I * (τ : ℂ)) ^ n.natAbs ^ 2 =
      cexp (π * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ)) := by
  rw [← exp_natCast_mul]
  have hsq : ((n.natAbs ^ 2 : ℕ) : ℂ) = (n : ℂ) ^ 2 := by
    rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq]; push_cast; ring
  rw [hsq]; congr 1; ring

private lemma neg_exp_pi_I_natAbs_sq (τ : ℍ) (n : ℤ) :
    (-cexp (π * Complex.I * (τ : ℂ))) ^ n.natAbs ^ 2 =
      cexp (π * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ) +
        2 * π * Complex.I * (n : ℂ) * (0 + 1 / 2)) := by
  obtain ⟨m, hm⟩ := int_sq_sub_int_even n
  have hparity : (-1 : ℂ) ^ n.natAbs ^ 2 = (-1 : ℂ) ^ n := by
    rw [← zpow_natCast, Nat.cast_pow, Int.natAbs_sq, show n ^ 2 = 2 * m + n by linarith,
      zpow_add₀ (by norm_num), zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow, one_mul]
  have hneg : (-1 : ℂ) ^ n = cexp (2 * π * Complex.I * (n : ℂ) * (0 + 1 / 2)) := by
    rw [← Complex.exp_pi_mul_I, ← exp_intCast_mul]; congr 1; ring
  rw [neg_eq_neg_one_mul, mul_pow, hparity, hneg, exp_pi_I_natAbs_sq, ← Complex.exp_add]
  congr 1; ring

private lemma qPochhammerInf_s_eq_tprod (τ : ℍ) :
    TauCeti.qPochhammerInf (cexp (π * Complex.I * (τ : ℂ))) (cexp (2 * π * Complex.I * (τ : ℂ))) =
      ∏' n : ℕ, (1 - cexp (π * Complex.I * (τ : ℂ)) ^ (2 * n + 1)) := by
  rw [QSeries.qPochhammerInf_eq_tprod _ (norm_exp_two_pi_I_lt_one τ)]
  refine tprod_congr fun n ↦ ?_
  rw [Complex.exp_two_pi_mul_I_mul_eq_exp_pi_mul_I_mul_sq]; ring

private lemma qPochhammerInf_neg_s_eq_tprod (τ : ℍ) :
    TauCeti.qPochhammerInf (-cexp (π * Complex.I * (τ : ℂ)))
        (cexp (2 * π * Complex.I * (τ : ℂ))) =
      ∏' n : ℕ, (1 + cexp (π * Complex.I * (τ : ℂ)) ^ (2 * n + 1)) := by
  rw [QSeries.qPochhammerInf_eq_tprod _ (norm_exp_two_pi_I_lt_one τ)]
  refine tprod_congr fun n ↦ ?_
  rw [Complex.exp_two_pi_mul_I_mul_eq_exp_pi_mul_I_mul_sq]; ring

/-- Infinite-product formula for $\theta_{00}(\tau, 0)$. -/
theorem theta00_zero_eq_tprod (τ : ℍ) :
    theta00 τ 0 =
      (∏' n : ℕ, (1 + cexp (π * Complex.I * (τ : ℂ)) ^ (2 * n + 1))) ^ 2 *
        ∏' n : ℕ, (1 - cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) := by
  have hs : ‖cexp (π * Complex.I * (τ : ℂ))‖ < 1 :=
    TauCeti.Periodic.norm_exp_pi_mul_I_mul_lt_one_iff.mpr τ.im_pos
  have hsum := (hasSum_theta00 τ 0).tsum_eq
  simp_rw [mul_zero, add_zero, ← exp_pi_I_natAbs_sq] at hsum
  rw [← hsum, QSeries.tsum_pow_natAbs_sq_eq_qPochhammerInf hs,
    ← Complex.exp_two_pi_mul_I_mul_eq_exp_pi_mul_I_mul_sq, qPochhammerInf_neg_s_eq_tprod,
    QSeries.qPochhammerInf_self_eq_tprod (norm_exp_two_pi_I_lt_one τ)]

/-- Infinite-product formula for $\theta_{01}(\tau, 0)$. -/
theorem theta01_zero_eq_tprod (τ : ℍ) :
    theta01 τ 0 =
      (∏' n : ℕ, (1 - cexp (π * Complex.I * (τ : ℂ)) ^ (2 * n + 1))) ^ 2 *
        ∏' n : ℕ, (1 - cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) := by
  have hs : ‖-cexp (π * Complex.I * (τ : ℂ))‖ < 1 := by
    rw [norm_neg]; exact TauCeti.Periodic.norm_exp_pi_mul_I_mul_lt_one_iff.mpr τ.im_pos
  have hsum := (hasSum_theta01 τ 0).tsum_eq
  simp_rw [← neg_exp_pi_I_natAbs_sq] at hsum
  rw [← hsum, QSeries.tsum_pow_natAbs_sq_eq_qPochhammerInf hs, neg_neg, neg_sq,
    ← Complex.exp_two_pi_mul_I_mul_eq_exp_pi_mul_I_mul_sq,
    qPochhammerInf_s_eq_tprod, QSeries.qPochhammerInf_self_eq_tprod (norm_exp_two_pi_I_lt_one τ)]

private lemma exp_tri_eq_q_pow (τ : ℍ) (n : ℕ) :
    cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) =
      cexp (π * Complex.I * (τ : ℂ) / 4) *
        cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n * (n + 1) / 2) := by
  have htri : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
  rw [← exp_natCast_mul, ← Complex.exp_add]
  congr 1
  have htri' : ((n * (n + 1) / 2 : ℕ) : ℂ) * 2 = (n : ℂ) * ((n : ℂ) + 1) := by
    exact_mod_cast (mul_comm (n * (n + 1) / 2) 2).trans htri
  linear_combination -(π * Complex.I * (τ : ℂ)) * htri'

/-- Infinite-product formula for $\theta_{10}(\tau, 0)$. -/
theorem theta10_zero_eq_tprod (τ : ℍ) :
    theta10 τ 0 =
      2 * cexp (π * Complex.I * (τ : ℂ) / 4) *
        (∏' n : ℕ, (1 + cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1))) *
        ∏' n : ℕ, (1 - cexp (2 * π * Complex.I * (2 * (τ : ℂ))) ^ (n + 1)) := by
  have hq : ‖cexp (2 * π * Complex.I * (τ : ℂ))‖ < 1 := norm_exp_two_pi_I_lt_one τ
  have hq2 : ‖cexp (2 * π * Complex.I * (τ : ℂ)) ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq two_ne_zero
  have hsum := ((hasSum_theta10 τ 0).nat_add_neg_add_one.congr_fun
    (g := fun n : ℕ ↦ (2 * cexp (π * Complex.I * (τ : ℂ) / 4)) *
      cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n * (n + 1) / 2)) fun n ↦ by
      simp only [mul_zero, add_zero, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one]
      rw [show (-((n : ℂ) + 1) + 1 / 2) ^ 2 = ((n : ℂ) + 1 / 2) ^ 2 by ring, exp_tri_eq_q_pow]
      ring).tsum_eq
  rw [tsum_mul_left, QSeries.tsum_pow_tri_eq_qPochhammerInf hq] at hsum
  have hq2_exp : cexp (2 * π * Complex.I * (2 * (τ : ℂ))) =
      cexp (2 * π * Complex.I * (τ : ℂ)) ^ 2 := by
    rw [← exp_natCast_mul]; congr 1; push_cast; ring
  rw [← hsum, QSeries.qPochhammerInf_eq_tprod _ hq, QSeries.qPochhammerInf_self_eq_tprod hq2,
    hq2_exp]
  simp only [neg_mul, sub_neg_eq_add, ← pow_succ']; ring

/-- Dedekind-eta quotient formula for $\theta_{01}(\tau, 0)$:
$\theta_{01}(\tau, 0) = \eta(\tau/2)^2 / \eta(\tau)$. -/
theorem theta01_zero_eq_eta (τ : ℍ) :
    theta01 τ 0 = η ((τ : ℂ) / 2) ^ 2 / η (τ : ℂ) := by
  have hη : η (τ : ℂ) ≠ 0 := ModularForm.eta_ne_zero τ.im_pos
  have h1 : η ((τ : ℂ) / 2) ^ 2 / η (τ : ℂ) =
      cexp (-(π * Complex.I * (τ : ℂ) / 24)) ^ 2 * η (τ : ℂ) *
        (∏' n : ℕ, (1 - cexp (π * Complex.I * (τ : ℂ)) ^ (2 * n + 1))) ^ 2 := by
    rw [TauCeti.ModularForm.eta_div_two τ.im_pos, mul_pow, mul_pow]
    field_simp [hη]
  have hexp : cexp (-(π * Complex.I * (τ : ℂ) / 24)) ^ 2 *
      cexp (2 * π * Complex.I * (τ : ℂ) / 24) = 1 := by
    rw [← exp_natCast_mul, ← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
  rw [theta01_zero_eq_tprod, h1, TauCeti.ModularForm.eta_eq_exp_mul_tprod (τ : ℂ)]
  linear_combination -((∏' n : ℕ, (1 - cexp (π * Complex.I * (τ : ℂ)) ^ (2 * n + 1))) ^ 2 *
    ∏' n : ℕ, (1 - cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1))) * hexp

/-- Dedekind-eta quotient formula for $\theta_{10}(\tau, 0)$:
$\theta_{10}(\tau, 0) = 2\,\eta(2\tau)^2 / \eta(\tau)$. -/
theorem theta10_zero_eq_eta (τ : ℍ) :
    theta10 τ 0 = 2 * η (2 * (τ : ℂ)) ^ 2 / η (τ : ℂ) := by
  have hη : η (τ : ℂ) ≠ 0 := ModularForm.eta_ne_zero τ.im_pos
  have hexp : cexp (π * Complex.I * (τ : ℂ) / 4) =
      cexp (π * Complex.I * (τ : ℂ) / 12) * cexp (2 * π * Complex.I * (2 * (τ : ℂ)) / 24) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h2 := TauCeti.ModularForm.eta_two_mul τ.im_pos
  have h2p := TauCeti.ModularForm.eta_eq_exp_mul_tprod (2 * (τ : ℂ))
  have hrhs : η (2 * (τ : ℂ)) ^ 2 =
      (cexp (π * Complex.I * (τ : ℂ) / 12) * η (τ : ℂ) *
        ∏' n : ℕ, (1 + cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1))) *
      (cexp (2 * π * Complex.I * (2 * (τ : ℂ)) / 24) *
        ∏' n : ℕ, (1 - cexp (2 * π * Complex.I * (2 * (τ : ℂ))) ^ (n + 1))) := by
    rw [sq, ← h2, ← h2p]
  rw [theta10_zero_eq_tprod, hexp, hrhs]
  field_simp [hη]

/-- Dedekind-eta quotient formula for $\theta_{00}(\tau, 0)$:
$\theta_{00}(\tau, 0) = \eta(\tau)^5 / (\eta(\tau/2)^2\,\eta(2\tau)^2)$. -/
theorem theta00_zero_eq_eta (τ : ℍ) :
    theta00 τ 0 = η (τ : ℂ) ^ 5 / (η ((τ : ℂ) / 2) ^ 2 * η (2 * (τ : ℂ)) ^ 2) := by
  have hs : ‖cexp (π * Complex.I * (τ : ℂ))‖ < 1 :=
    TauCeti.Periodic.norm_exp_pi_mul_I_mul_lt_one_iff.mpr τ.im_pos
  have hq : ‖cexp (2 * π * Complex.I * (τ : ℂ))‖ < 1 := norm_exp_two_pi_I_lt_one τ
  have hη_half : η ((τ : ℂ) / 2) ≠ 0 := ModularForm.eta_ne_zero (by simpa using τ.im_pos)
  have hη_two : η (2 * (τ : ℂ)) ≠ 0 := ModularForm.eta_ne_zero (by simpa using τ.im_pos)
  have hsplit : (∏' n : ℕ, (1 + cexp (π * Complex.I * (τ : ℂ)) ^ (n + 1))) =
      (∏' n : ℕ, (1 + cexp (π * Complex.I * (τ : ℂ)) ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 + cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1))) := by
    have hq_odd := QSeries.qPochhammerInf_neg_odd_eq_div hs
    have hneg_sq : TauCeti.qPochhammerInf (-cexp (π * Complex.I * (τ : ℂ)) ^ 2)
        (cexp (π * Complex.I * (τ : ℂ)) ^ 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one
        (by rwa [← Complex.exp_two_pi_mul_I_mul_eq_exp_pi_mul_I_mul_sq])
        (by rw [norm_neg, ← Complex.exp_two_pi_mul_I_mul_eq_exp_pi_mul_I_mul_sq]; exact hq)
    rw [eq_div_iff hneg_sq, ← Complex.exp_two_pi_mul_I_mul_eq_exp_pi_mul_I_mul_sq] at hq_odd
    rw [qPochhammerInf_neg_s_eq_tprod, QSeries.qPochhammerInf_eq_tprod _ hq,
      QSeries.qPochhammerInf_eq_tprod _ hs] at hq_odd
    simpa only [neg_mul, sub_neg_eq_add, ← pow_succ'] using hq_odd.symm
  have hrel : (∏' n : ℕ, (1 + cexp (π * Complex.I * (τ : ℂ)) ^ (2 * n + 1))) *
      (η (2 * (τ : ℂ)) * η ((τ : ℂ) / 2)) =
      cexp (π * Complex.I * (τ : ℂ) / 24) * η (τ : ℂ) ^ 2 := by
    have hexp : cexp (π * Complex.I * (τ : ℂ) / 12) * cexp (-(π * Complex.I * (τ : ℂ) / 24)) =
        cexp (π * Complex.I * (τ : ℂ) / 24) := by
      rw [← Complex.exp_add]; congr 1; ring
    have heuler := TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow_odd hs
    rw [hsplit] at heuler
    rw [TauCeti.ModularForm.eta_two_mul τ.im_pos, TauCeti.ModularForm.eta_div_two τ.im_pos]
    calc (∏' n : ℕ, (1 + cexp (π * Complex.I * (τ : ℂ)) ^ (2 * n + 1))) *
          (cexp (π * Complex.I * (τ : ℂ) / 12) * η (τ : ℂ) *
            (∏' n : ℕ, (1 + cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1))) *
            (cexp (-(π * Complex.I * (τ : ℂ) / 24)) * η (τ : ℂ) *
              ∏' n : ℕ, (1 - cexp (π * Complex.I * (τ : ℂ)) ^ (2 * n + 1))))
        = (cexp (π * Complex.I * (τ : ℂ) / 12) * cexp (-(π * Complex.I * (τ : ℂ) / 24))) *
            η (τ : ℂ) ^ 2 *
            (((∏' n : ℕ, (1 + cexp (π * Complex.I * (τ : ℂ)) ^ (2 * n + 1))) *
                ∏' n : ℕ, (1 + cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1))) *
              ∏' n : ℕ, (1 - cexp (π * Complex.I * (τ : ℂ)) ^ (2 * n + 1))) := by ring
      _ = cexp (π * Complex.I * (τ : ℂ) / 24) * η (τ : ℂ) ^ 2 := by rw [hexp, heuler, mul_one]
  have hodd := eq_div_of_mul_eq (mul_ne_zero hη_two hη_half) hrel
  have htprod : ∏' n : ℕ, (1 - cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) =
      cexp (-(2 * π * Complex.I * (τ : ℂ) / 24)) * η (τ : ℂ) := by
    rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, ← mul_assoc, ← Complex.exp_add,
      neg_add_cancel, Complex.exp_zero, one_mul]
  have hexp0 : cexp (π * Complex.I * (τ : ℂ) / 24) ^ 2 *
      cexp (-(π * Complex.I * (τ : ℂ) * 2 / 24)) = 1 := by
    rw [← exp_natCast_mul, ← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
  rw [theta00_zero_eq_tprod, hodd, htprod]
  field_simp [hη_half, hη_two]
  rw [mul_right_comm _ (η (τ : ℂ) ^ 5), hexp0, one_mul]

/-- Nonvanishing of $\theta_{00}(\tau, 0)$ for every $\tau \in \mathbb{H}$. -/
theorem theta00_zero_ne_zero (τ : ℍ) : theta00 τ 0 ≠ 0 := by
  rw [theta00_eq_jacobiTheta₂]; exact jacobiTheta₂_zero_ne_zero τ.im_pos

/-- Nonvanishing of $\theta_{01}(\tau, 0)$ for every $\tau \in \mathbb{H}$. -/
theorem theta01_zero_ne_zero (τ : ℍ) : theta01 τ 0 ≠ 0 := by
  rw [theta01_zero_eq_eta]
  exact div_ne_zero (pow_ne_zero 2 (ModularForm.eta_ne_zero (by simpa using τ.im_pos)))
    (ModularForm.eta_ne_zero τ.im_pos)

/-- Nonvanishing of $\theta_{10}(\tau, 0)$ for every $\tau \in \mathbb{H}$. -/
theorem theta10_zero_ne_zero (τ : ℍ) : theta10 τ 0 ≠ 0 := by
  rw [theta10_zero_eq_eta]
  exact div_ne_zero (mul_ne_zero two_ne_zero
    (pow_ne_zero 2 (ModularForm.eta_ne_zero (by simpa using τ.im_pos))))
    (ModularForm.eta_ne_zero τ.im_pos)

private lemma exp_pi_I_add_half_sq_mul_exp_add_half (τ : ℍ) (n : ℤ) :
    cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) +
        2 * π * Complex.I * ((n : ℂ) + 1 / 2) * (1 / 2)) =
      Complex.I * (-1 : ℂ) ^ n * cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) := by
  rw [Complex.exp_add, show 2 * π * Complex.I * ((n : ℂ) + 1 / 2) * (1 / 2) =
      π / 2 * Complex.I + (n : ℂ) * (π * Complex.I) by ring,
    Complex.exp_add, Complex.exp_pi_div_two_mul_I, exp_intCast_mul, Complex.exp_pi_mul_I]
  ring

/-- **Jacobi's derivative formula**: for every $\tau \in \mathbb{H}$,
$\theta_{11}'(\tau, 0) = -2\pi\,\eta(\tau)^3$. -/
theorem deriv_theta11_zero_eq (τ : ℍ) :
    deriv (theta11 τ) 0 = -2 * π * η (τ : ℂ) ^ 3 := by
  have hd : HasDerivAt (theta11 τ)
      (cexp (π * Complex.I * (1 / 2) ^ 2 * (τ : ℂ) + 2 * π * Complex.I * (1 / 2) * (0 + 1 / 2)) *
        (2 * π * Complex.I * (1 / 2) * jacobiTheta₂ (0 + 1 / 2 * (τ : ℂ) + 1 / 2) τ +
          jacobiTheta₂' (0 + 1 / 2 * (τ : ℂ) + 1 / 2) τ)) 0 := by
    simpa only [funext (theta11_def τ)] using hasDerivAt_jacobiThetaChar_aux (1 / 2) (1 / 2) τ 0
  have hθ0 : jacobiTheta₂ ((0 : ℂ) + 1 / 2 * (τ : ℂ) + 1 / 2) τ = 0 := by
    rw [show (0 : ℂ) + 1 / 2 * (τ : ℂ) + 1 / 2 = -(-(1 + (τ : ℂ)) / 2) by ring,
      jacobiTheta₂_neg_left]
    exact jacobiTheta₂_neg_one_add_div_two_eq_zero τ.im_pos
  have hderiv_eq : deriv (theta11 τ) 0 =
      cexp (π * Complex.I * (1 / 2) ^ 2 * (τ : ℂ) + 2 * π * Complex.I * (1 / 2) * (0 + 1 / 2)) *
        jacobiTheta₂' (0 + 1 / 2 * (τ : ℂ) + 1 / 2) τ := by
    rw [hd.deriv]; simp only [zero_add] at hθ0 ⊢; rw [hθ0, mul_zero, zero_add]
  have hsum_deriv : HasSum (fun n : ℤ ↦
      2 * π * Complex.I * (n : ℂ) *
        cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) +
          2 * π * Complex.I * ((n : ℂ) + 1 / 2) * (1 / 2)))
      (deriv (theta11 τ) 0) := by
    rw [hderiv_eq]
    refine ((hasSum_jacobiTheta₂'_term (0 + 1 / 2 * (τ : ℂ) + 1 / 2) τ.im_pos).mul_left _).congr_fun
      fun n ↦ ?_
    rw [jacobiTheta₂'_term, jacobiTheta₂_term, mul_left_comm (cexp _), ← Complex.exp_add]
    congr 2; ring
  have hsum_zero : HasSum (fun n : ℤ ↦
      π * Complex.I *
        cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) +
          2 * π * Complex.I * ((n : ℂ) + 1 / 2) * (1 / 2))) 0 := by
    simpa [theta11_zero] using (hasSum_theta11 τ 0).mul_left (π * Complex.I)
  have hsum_full : HasSum (fun n : ℤ ↦
      2 * π * Complex.I * ((n : ℂ) + 1 / 2) *
        cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) +
          2 * π * Complex.I * ((n : ℂ) + 1 / 2) * (1 / 2)))
      (deriv (theta11 τ) 0) := by
    simpa only [add_zero] using (hsum_deriv.add hsum_zero).congr_fun fun n ↦ by ring
  have hsum_nat := (hsum_full.nat_add_neg_add_one.congr_fun
    (g := fun n : ℕ ↦ (-2 * π * cexp (π * Complex.I * (τ : ℂ) / 4)) *
      ((-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) *
        cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n * (n + 1) / 2))) fun n ↦ by
      have hpow_neg : (-1 : ℂ) ^ (-((n : ℤ) + 1)) = -(-1 : ℂ) ^ n := by
        rw [show -((n : ℤ) + 1) = -(n + 1 : ℕ) by omega, zpow_neg, zpow_natCast, pow_succ,
          mul_inv, ← inv_pow, inv_neg, inv_one]
        ring
      rw [exp_pi_I_add_half_sq_mul_exp_add_half, exp_pi_I_add_half_sq_mul_exp_add_half, hpow_neg]
      push_cast
      rw [show (-((n : ℂ) + 1) + 1 / 2) ^ 2 = ((n : ℂ) + 1 / 2) ^ 2 by ring, exp_tri_eq_q_pow,
        zpow_natCast]
      ring_nf; rw [Complex.I_sq]; ring).tsum_eq
  have hq : ‖cexp (2 * π * Complex.I * (τ : ℂ))‖ < 1 := norm_exp_two_pi_I_lt_one τ
  rw [tsum_mul_left, QSeries.tsum_neg_one_pow_mul_odd_pow_tri_eq_qPochhammerInf_cube hq,
    QSeries.qPochhammerInf_self_eq_tprod hq] at hsum_nat
  have heta_cube : η (τ : ℂ) ^ 3 =
      cexp (π * Complex.I * (τ : ℂ) / 4) *
        (∏' n : ℕ, (1 - cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1))) ^ 3 := by
    rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, mul_pow, ← exp_natCast_mul]
    congr 2; push_cast; ring
  rw [← hsum_nat, heta_cube]; ring

/-- Derivative of $z \mapsto \theta_{11}(\tau, z)$ at $z = 0$:
$\theta_{11}'(\tau, 0) = -2\pi\,\eta(\tau)^3$. -/
theorem hasDerivAt_theta11_zero (τ : ℍ) :
    HasDerivAt (theta11 τ) (-2 * π * η (τ : ℂ) ^ 3) 0 := by
  rw [← deriv_theta11_zero_eq τ]
  exact (differentiable_theta11 τ 0).hasDerivAt

/-- Nonvanishing of $\theta_{11}'(\tau, 0)$ for every $\tau \in \mathbb{H}$. -/
theorem deriv_theta11_zero_ne_zero (τ : ℍ) : deriv (theta11 τ) 0 ≠ 0 := by
  rw [deriv_theta11_zero_eq]
  exact mul_ne_zero (by simp [Real.pi_ne_zero]) (pow_ne_zero 3 (ModularForm.eta_ne_zero τ.im_pos))

/-! ### Two-Variable Jacobi Triple Product Formulas -/

/-- **General Jacobi triple product** for $\theta_{a, b}(\tau, z)$ with arbitrary complex
characteristics $(a, b) \in \mathbb{C}^2$ in terms of `TauCeti.qPochhammerInf`. -/
theorem jacobiThetaChar_eq_qPochhammerInf (a b : ℂ) (τ : ℍ) (z : ℂ) :
    let q := cexp (2 * π * Complex.I * (τ : ℂ))
    let w := cexp (2 * π * Complex.I * (z + b) + 2 * π * Complex.I * (τ : ℂ) * (a + 1 / 2))
    jacobiThetaChar a b τ z =
      cexp (π * Complex.I * a ^ 2 * (τ : ℂ) + 2 * π * Complex.I * a * (z + b)) *
        (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-w) q *
          TauCeti.qPochhammerInf (-q / w) q) := by
  intro q w
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one τ
  have hw : w ≠ 0 := Complex.exp_ne_zero _
  rw [← (hasSum_jacobiThetaChar a b τ z).tsum_eq,
    ← QCalculus.tsum_jacobi_triple_product_pos hq hw, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hdvd : (2 : ℤ) ∣ k * (k - 1) := by
    rcases Int.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨r * (r + r - 1), by ring⟩
    · exact ⟨(2 * r + 1) * r, by ring⟩
  have hdiv2 : ((k * (k - 1) / 2 : ℤ) : ℂ) = (k : ℂ) * ((k : ℂ) - 1) / 2 := by
    have hmulC : (2 : ℂ) * ((k * (k - 1) / 2 : ℤ) : ℂ) = (k : ℂ) * ((k : ℂ) - 1) := by
      exact_mod_cast Int.mul_ediv_cancel' hdvd
    linear_combination hmulC / 2
  rw [show q ^ (k * (k - 1) / 2) =
      cexp (((k * (k - 1) / 2 : ℤ) : ℂ) * (2 * π * Complex.I * (τ : ℂ))) from
        (exp_intCast_mul _ _).symm,
    hdiv2, show w ^ k = cexp ((k : ℂ) *
      (2 * π * Complex.I * (z + b) + 2 * π * Complex.I * (τ : ℂ) * (a + 1 / 2))) from
        (exp_intCast_mul _ _).symm,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1; ring

/-- **Two-variable Jacobi triple product formula for $\theta_{00}(\tau, z)$**. -/
theorem theta00_eq_tprod (τ : ℍ) (z : ℂ) :
    theta00 τ z =
      ∏' n : ℕ,
        (1 - cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) *
          (1 + cexp (π * Complex.I * (τ : ℂ)) ^ (2 * n + 1) * cexp (2 * π * Complex.I * z)) *
          (1 + cexp (π * Complex.I * (τ : ℂ)) ^ (2 * n + 1) *
            (cexp (2 * π * Complex.I * z))⁻¹) := by
  set q := cexp (2 * π * Complex.I * (τ : ℂ))
  set s := cexp (π * Complex.I * (τ : ℂ))
  set u := cexp (2 * π * Complex.I * z)
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one τ
  have hqs : q = s ^ 2 := Complex.exp_two_pi_mul_I_mul_eq_exp_pi_mul_I_mul_sq (τ : ℂ)
  have h := jacobiThetaChar_eq_qPochhammerInf 0 0 τ z
  have hw : cexp (2 * π * Complex.I * (z + 0) + 2 * π * Complex.I * (τ : ℂ) * (0 + 1 / 2)) =
      s * u := by
    rw [← Complex.exp_add]; congr 1; ring
  have hqw : -q / (s * u) = -(s * u⁻¹) := by
    rw [hqs, sq]; field_simp [Complex.exp_ne_zero]
  rw [theta00_def, h, hw, hqw]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero,
    Complex.exp_zero, one_mul]
  rw [QSeries.qPochhammerInf_eq_tprod _ hq, QSeries.qPochhammerInf_eq_tprod _ hq,
    QSeries.qPochhammerInf_eq_tprod _ hq]
  have hm1 := TauCeti.multipliable_one_sub_mul_pow hq q
  have hm2 := TauCeti.multipliable_one_sub_mul_pow hq (-(s * u))
  have hm3 := TauCeti.multipliable_one_sub_mul_pow hq (-(s * u⁻¹))
  rw [← hm1.tprod_mul hm2, ← (hm1.mul hm2).tprod_mul hm3]
  refine tprod_congr fun n ↦ ?_
  rw [show 1 - q * q ^ n = 1 - q ^ (n + 1) by rw [pow_succ'],
    show 1 - -(s * u) * q ^ n = 1 + s ^ (2 * n + 1) * u by rw [hqs]; ring,
    show 1 - -(s * u⁻¹) * q ^ n = 1 + s ^ (2 * n + 1) * u⁻¹ by rw [hqs]; ring]

/-- **Two-variable Jacobi triple product formula for $\theta_{01}(\tau, z)$**. -/
theorem theta01_eq_tprod (τ : ℍ) (z : ℂ) :
    theta01 τ z =
      ∏' n : ℕ,
        (1 - cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) *
          (1 - cexp (π * Complex.I * (τ : ℂ)) ^ (2 * n + 1) * cexp (2 * π * Complex.I * z)) *
          (1 - cexp (π * Complex.I * (τ : ℂ)) ^ (2 * n + 1) *
            (cexp (2 * π * Complex.I * z))⁻¹) := by
  have hexp : cexp (2 * π * Complex.I * (z + 1 / 2)) = -cexp (2 * π * Complex.I * z) := by
    rw [show 2 * π * Complex.I * (z + 1 / 2) = 2 * π * Complex.I * z + π * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  rw [← theta00_add_half, theta00_eq_tprod]
  refine tprod_congr fun n ↦ ?_
  rw [hexp, inv_neg]; ring

/-- **Jacobi triple product formula for $\theta_{11}(\tau, z)$** in terms of Dedekind's $\eta$
and `TauCeti.qTheta`. -/
theorem theta11_eq_exp_mul_eta_mul_qTheta (τ : ℍ) (z : ℂ) :
    theta11 τ z =
      -Complex.I * cexp (π * Complex.I * (τ : ℂ) / 6 - π * Complex.I * z) * η (τ : ℂ) *
        TauCeti.qTheta (cexp (2 * π * Complex.I * (τ : ℂ))) (cexp (2 * π * Complex.I * z)) := by
  set q := cexp (2 * π * Complex.I * (τ : ℂ))
  set u := cexp (2 * π * Complex.I * z)
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one τ
  have hshift : theta11 τ z = jacobiThetaChar (-(1 / 2 : ℂ)) (1 / 2) τ z := by
    rw [theta11_def, ← jacobiThetaChar_add_one_left (-(1 / 2 : ℂ)) (1 / 2) τ z]
    congr 1; ring
  have hw : cexp (2 * π * Complex.I * (z + 1 / 2) +
      2 * π * Complex.I * (τ : ℂ) * (-(1 / 2 : ℂ) + 1 / 2)) = -u := by
    rw [show 2 * π * Complex.I * (z + 1 / 2) +
        2 * π * Complex.I * (τ : ℂ) * (-(1 / 2 : ℂ) + 1 / 2) =
        2 * π * Complex.I * z + π * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hneg_w : -(-u) = u := neg_neg u
  have hqw : -q / (-u) = q * u⁻¹ := by rw [neg_div_neg_eq, div_eq_mul_inv]
  have hpre : cexp (π * Complex.I * (-(1 / 2 : ℂ)) ^ 2 * (τ : ℂ) +
      2 * π * Complex.I * (-(1 / 2 : ℂ)) * (z + 1 / 2)) =
      -Complex.I * cexp (π * Complex.I * (τ : ℂ) / 6 - π * Complex.I * z) *
        cexp (2 * π * Complex.I * (τ : ℂ) / 24) := by
    have hI : cexp (-(π / 2 * Complex.I)) = -Complex.I := by
      rw [Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
    rw [← hI, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have hq1 : TauCeti.qPochhammerInf u q =
      (1 - u) * ∏' n : ℕ, (1 - q ^ (n + 1) * u) := by
    rw [TauCeti.qPochhammerInf_def]
  have hq2 : TauCeti.qPochhammerInf (q * u⁻¹) q = ∏' n : ℕ, (1 - q ^ (n + 1) * u⁻¹) := by
    rw [QSeries.qPochhammerInf_eq_tprod _ hq]
    refine tprod_congr fun n ↦ ?_; rw [pow_succ']; ring
  rw [hshift, jacobiThetaChar_eq_qPochhammerInf (-(1 / 2 : ℂ)) (1 / 2) τ z]
  rw [hw, hneg_w, hqw, hpre, QSeries.qPochhammerInf_self_eq_tprod hq, hq1, hq2,
    TauCeti.ModularForm.eta_eq_exp_mul_tprod, TauCeti.qTheta_eq_mul_tprod_mul_tprod hq u]
  ring

/-- **Two-variable Jacobi triple product formula for $\theta_{11}(\tau, z)$** as a single
infinite product. -/
theorem theta11_eq_tprod (τ : ℍ) (z : ℂ) :
    theta11 τ z =
      -Complex.I * cexp (π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * z) *
        (1 - cexp (2 * π * Complex.I * z)) *
        ∏' n : ℕ,
          (1 - cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) *
            (1 - cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1) * cexp (2 * π * Complex.I * z)) *
            (1 - cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1) *
              (cexp (2 * π * Complex.I * z))⁻¹) := by
  set q := cexp (2 * π * Complex.I * (τ : ℂ))
  set u := cexp (2 * π * Complex.I * z)
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one τ
  have hm1 : Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq 1
  have hm2 : Multipliable fun n : ℕ ↦ (1 - q ^ (n + 1) * u) * (1 - q ^ (n + 1) * u⁻¹) :=
    TauCeti.multipliable_qTheta hq u
  have hexp : cexp (π * Complex.I * (τ : ℂ) / 6 - π * Complex.I * z) *
      cexp (2 * π * Complex.I * (τ : ℂ) / 24) =
      cexp (π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * z) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [theta11_eq_exp_mul_eta_mul_qTheta, TauCeti.ModularForm.eta_eq_exp_mul_tprod,
    TauCeti.qTheta_def]
  calc
    -Complex.I * cexp (π * Complex.I * (τ : ℂ) / 6 - π * Complex.I * z) *
        (cexp (2 * π * Complex.I * (τ : ℂ) / 24) * ∏' n : ℕ, (1 - q ^ (n + 1))) *
        ((1 - u) * ∏' n : ℕ, (1 - q ^ (n + 1) * u) * (1 - q ^ (n + 1) * u⁻¹))
      = -Complex.I * (cexp (π * Complex.I * (τ : ℂ) / 6 - π * Complex.I * z) *
          cexp (2 * π * Complex.I * (τ : ℂ) / 24)) * (1 - u) *
          ((∏' n : ℕ, (1 - q ^ (n + 1))) *
            ∏' n : ℕ, (1 - q ^ (n + 1) * u) * (1 - q ^ (n + 1) * u⁻¹)) := by ring
    _ = -Complex.I * cexp (π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * z) * (1 - u) *
          ∏' n : ℕ, (1 - q ^ (n + 1)) * (1 - q ^ (n + 1) * u) * (1 - q ^ (n + 1) * u⁻¹) := by
        rw [hexp, ← hm1.tprod_mul hm2]
        congr 1; exact tprod_congr fun n ↦ by ring

/-- **Two-variable Jacobi triple product formula for $\theta_{10}(\tau, z)$** as a single
infinite product. -/
theorem theta10_eq_tprod (τ : ℍ) (z : ℂ) :
    theta10 τ z =
      cexp (π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * z) *
        (1 + cexp (2 * π * Complex.I * z)) *
        ∏' n : ℕ,
          (1 - cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) *
            (1 + cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1) * cexp (2 * π * Complex.I * z)) *
            (1 + cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1) *
              (cexp (2 * π * Complex.I * z))⁻¹) := by
  have hstep : theta10 τ z = -theta11 τ (z + 1 / 2) := by rw [theta11_add_half, neg_neg]
  have hexp1 : cexp (π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * (z + 1 / 2)) =
      -Complex.I * cexp (π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * z) := by
    have hI : cexp (-(π / 2 * Complex.I)) = -Complex.I := by
      rw [Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
    rw [← hI, ← Complex.exp_add]; congr 1; ring
  have hexp2 : cexp (2 * π * Complex.I * (z + 1 / 2)) = -cexp (2 * π * Complex.I * z) := by
    rw [show 2 * π * Complex.I * (z + 1 / 2) = 2 * π * Complex.I * z + π * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  rw [hstep, theta11_eq_tprod, hexp1, hexp2]
  have hprod :
      (∏' n : ℕ, (1 - cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) *
        (1 - cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1) * -cexp (2 * π * Complex.I * z)) *
        (1 - cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1) * (-cexp (2 * π * Complex.I * z))⁻¹)) =
      ∏' n : ℕ, (1 - cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) *
        (1 + cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1) * cexp (2 * π * Complex.I * z)) *
        (1 + cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1) * (cexp (2 * π * Complex.I * z))⁻¹) :=
    tprod_congr fun n ↦ by rw [inv_neg]; ring
  rw [hprod]; ring_nf; rw [Complex.I_sq]; ring

/-- **Trigonometric Jacobi triple product formula for $\theta_{11}(\tau, z)$**. -/
theorem theta11_eq_tprod_alt (τ : ℍ) (z : ℂ) :
    theta11 τ z =
      -2 * Complex.sin (π * z) * cexp (π * Complex.I * (τ : ℂ) / 4) *
        ∏' n : ℕ,
          (1 - cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)) *
            (1 - 2 * cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1) * Complex.cos (2 * π * z) +
              cexp (2 * π * Complex.I * (τ : ℂ)) ^ (2 * (n + 1))) := by
  have hpre : -Complex.I * cexp (π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * z) *
      (1 - cexp (2 * π * Complex.I * z)) =
      -2 * Complex.sin (π * z) * cexp (π * Complex.I * (τ : ℂ) / 4) := by
    rw [Complex.sin, sub_eq_add_neg (π * Complex.I * (τ : ℂ) / 4), Complex.exp_add]
    have h1 : cexp (-(π * Complex.I * z)) * cexp (2 * π * Complex.I * z) =
        cexp (π * Complex.I * z) := by
      rw [← Complex.exp_add]; congr 1; ring
    have h2 : cexp (-(π * Complex.I * z)) = cexp (-(π * z) * Complex.I) := by congr 1; ring
    have h3 : cexp (π * Complex.I * z) = cexp (π * z * Complex.I) := by congr 1; ring
    calc
      -Complex.I * (cexp (π * Complex.I * (τ : ℂ) / 4) * cexp (-(π * Complex.I * z))) *
          (1 - cexp (2 * π * Complex.I * z))
        = -Complex.I * cexp (π * Complex.I * (τ : ℂ) / 4) *
            (cexp (-(π * Complex.I * z)) -
              cexp (-(π * Complex.I * z)) * cexp (2 * π * Complex.I * z)) := by ring
      _ = -Complex.I * cexp (π * Complex.I * (τ : ℂ) / 4) *
            (cexp (-(π * z) * Complex.I) - cexp (π * z * Complex.I)) := by rw [h1, h2, h3]
      _ = -2 * ((cexp (-(π * z) * Complex.I) - cexp (π * z * Complex.I)) * Complex.I / 2) *
            cexp (π * Complex.I * (τ : ℂ) / 4) := by ring
  rw [theta11_eq_tprod, hpre]
  congr 1
  refine tprod_congr fun n ↦ ?_
  have hcos : cexp (2 * π * Complex.I * z) + (cexp (2 * π * Complex.I * z))⁻¹ =
      2 * Complex.cos (2 * π * z) := by
    rw [Complex.cos, ← Complex.exp_neg]
    have h1 : cexp (2 * π * Complex.I * z) = cexp (2 * π * z * Complex.I) := by congr 1; ring
    have h2 : cexp (-(2 * π * Complex.I * z)) = cexp (-(2 * π * z * Complex.I)) := by
      congr 1; ring
    rw [h1, h2]; ring
  have hqmul : cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1) *
      cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1) =
      cexp (2 * π * Complex.I * (τ : ℂ)) ^ (2 * (n + 1)) := by
    rw [← pow_add, ← two_mul]
  have hinv : cexp (2 * π * Complex.I * z) * (cexp (2 * π * Complex.I * z))⁻¹ = 1 :=
    mul_inv_cancel₀ (Complex.exp_ne_zero _)
  set qn := cexp (2 * π * Complex.I * (τ : ℂ)) ^ (n + 1)
  set w := cexp (2 * π * Complex.I * z)
  have hfac : (1 - qn * w) * (1 - qn * w⁻¹) =
      1 - 2 * qn * Complex.cos (2 * π * z) +
        cexp (2 * π * Complex.I * (τ : ℂ)) ^ (2 * (n + 1)) := by
    calc
      (1 - qn * w) * (1 - qn * w⁻¹)
        = 1 - qn * (w + w⁻¹) + (qn * qn) * (w * w⁻¹) := by ring
      _ = 1 - qn * (2 * Complex.cos (2 * π * z)) +
            cexp (2 * π * Complex.I * (τ : ℂ)) ^ (2 * (n + 1)) * 1 := by
          rw [hcos, hqmul, hinv]
      _ = 1 - 2 * qn * Complex.cos (2 * π * z) +
            cexp (2 * π * Complex.I * (τ : ℂ)) ^ (2 * (n + 1)) := by ring
  rw [mul_assoc, hfac]

/-! ### Concrete Non-Vacuity Witnesses at $\tau = i$ -/

/-- Concrete nonvanishing witness at $\tau = i$: $\theta_{00}(i, 0) \neq 0$. -/
theorem theta00_I_zero_ne_zero : theta00 _root_.UpperHalfPlane.I 0 ≠ 0 :=
  theta00_zero_ne_zero _root_.UpperHalfPlane.I

/-- Concrete nonvanishing witness at $\tau = i$: $\theta_{11}(i, 1/2) \neq 0$. -/
theorem theta11_I_add_half_ne_zero : theta11 _root_.UpperHalfPlane.I (1 / 2) ≠ 0 := by
  have h := theta11_add_half _root_.UpperHalfPlane.I 0
  rw [zero_add] at h
  exact h ▸ neg_ne_zero.mpr (theta10_zero_ne_zero _root_.UpperHalfPlane.I)

end PaperLib.UpperHalfPlane

end
