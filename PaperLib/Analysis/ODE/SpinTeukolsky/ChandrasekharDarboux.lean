module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Darboux Intertwining, Chandrasekhar Transformations, and Starobinsky Constants

This module develops one-dimensional complex Darboux factorizations, Schrödinger eigenmode
intertwining without higher superpotential derivatives, Wronskian scaling, S. Chandrasekhar's
rational superpotential unifying the Regge–Wheeler and Zerilli gravitational equations in tortoise
coordinates, and the Kerr/Schwarzschild gravitational Starobinsky–Teukolsky constant.

## Main definitions

* `PaperLib.SpinTeukolsky.darbouxForwardOp`, `PaperLib.SpinTeukolsky.darbouxBackwardOp`,
  `PaperLib.SpinTeukolsky.riccatiMinusPotential`, `PaperLib.SpinTeukolsky.riccatiPlusPotential`,
  `PaperLib.SpinTeukolsky.schrodinger1DOp`, `PaperLib.SpinTeukolsky.IsSchrodingerEigenmodeOn`,
  `PaperLib.SpinTeukolsky.schrodingerEigenmodeSubmodule`: Darboux operators, Riccati partner
  potentials, one-dimensional Schrödinger operator, eigenmode predicate, and global eigenspace
  submodule.
* `PaperLib.SpinTeukolsky.chandrasekharShift`,
  `PaperLib.SpinTeukolsky.chandrasekharSuperpotential`,
  `PaperLib.SpinTeukolsky.reggeWheelerPotential`, `PaperLib.SpinTeukolsky.zerilliPotential`,
  `PaperLib.SpinTeukolsky.starobinskyTeukolskyConstSq`: Chandrasekhar shift/superpotential,
  Regge–Wheeler and Zerilli gravitational potentials, and gravitational Starobinsky–Teukolsky
  constant.

## Main results

* `PaperLib.SpinTeukolsky.darbouxBackwardOp_darbouxForwardOp_apply`,
  `PaperLib.SpinTeukolsky.darbouxForwardOp_darbouxBackwardOp_apply`,
  `PaperLib.SpinTeukolsky.IsSchrodingerEigenmodeOn.darbouxForwardOp`,
  `PaperLib.SpinTeukolsky.IsSchrodingerEigenmodeOn.darbouxBackwardOp`,
  `PaperLib.SpinTeukolsky.darbouxEigenmodeLinearEquiv`,
  `PaperLib.SpinTeukolsky.wronskian_darbouxForwardOp_of_eigenmode`: Riccati–Schrödinger
  factorizations, eigenmode intertwining, eigenspace linear equivalence for $\mu \neq 0$, and
  Wronskian scaling by $\mu$.
* `PaperLib.SpinTeukolsky.hasDerivAt_chandrasekharSuperpotential`,
  `PaperLib.SpinTeukolsky.chandrasekharSuperpotential_sq_sub_deriv_eq_reggeWheeler`,
  `PaperLib.SpinTeukolsky.chandrasekharSuperpotential_sq_add_deriv_eq_zerilli`,
  `PaperLib.SpinTeukolsky.isSchrodingerEigenmodeOn_zerilli_of_reggeWheeler`,
  `PaperLib.SpinTeukolsky.isSchrodingerEigenmodeOn_reggeWheeler_of_zerilli`: Chandrasekhar Riccati
  duality and tortoise Regge–Wheeler $\leftrightarrow$ Zerilli eigenmode intertwining.
* `PaperLib.SpinTeukolsky.starobinskyTeukolskyConstSq_eq_add_sq`,
  `PaperLib.SpinTeukolsky.starobinskyTeukolskyConstSq_schwarzschild_eq_chandrasekharShift`,
  `PaperLib.SpinTeukolsky.starobinskyTeukolskyConstSq_schwarzschild_eq_norm_sq`,
  `PaperLib.SpinTeukolsky.starobinskyTeukolskyConstSq_pos_of_kerr`: Starobinsky–Teukolsky Kerr
  decomposition, Schwarzschild Chandrasekhar bridge, static limit, and Kerr positivity.

## References

* S. Chandrasekhar, *The Mathematical Theory of Black Holes*, Oxford University Press (1983).
* M. Dafermos, G. Holzegel, I. Rodnianski, *The linear stability of the Schwarzschild solution to
  gravitational perturbations*, Acta Math. 222 (2019), 1–214.
* S. Mano, H. Suzuki, E. Takasugi, *Analytic Solutions of the Regge–Wheeler Equation and the
  Post-Minkowskian Expansion*, Prog. Theor. Phys. 96 (1996), 549–566.
* Y. Choquet-Bruhat, *General Relativity and the Einstein Equations*, Oxford Univ. Press (2008).
* R. Penrose, W. Rindler, *Spinors and Space-Time*, Cambridge University Press (1984).
* Bjørn Jensen, *A novel isospectral deformation chain in supersymmetric quantum mechanics*,
  arXiv:1208.1243 (2012) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace PaperLib.SpinTeukolsky

/-! ### Section 1: Darboux Operators, Riccati Potentials, and Chandrasekhar Definitions -/

/-- Forward Darboux operator $(\mathcal{D}^+_\beta u)(x) := u'(x) + \beta(x) u(x)$. -/
def darbouxForwardOp (β u : ℝ → ℂ) (x : ℝ) : ℂ := deriv u x + β x * u x

/-- Function-level defining formula for `darbouxForwardOp`. -/
theorem darbouxForwardOp_def (β u : ℝ → ℂ) :
    darbouxForwardOp β u = fun x ↦ deriv u x + β x * u x := (rfl)

/-- Pointwise evaluation of `darbouxForwardOp β u` at $x$. -/
@[grind =] theorem darbouxForwardOp_apply (β u : ℝ → ℂ) (x : ℝ) :
    darbouxForwardOp β u x = deriv u x + β x * u x := (rfl)

/-- Backward Darboux operator $(\mathcal{D}^-_\beta u)(x) := -u'(x) + \beta(x) u(x)$. -/
def darbouxBackwardOp (β u : ℝ → ℂ) (x : ℝ) : ℂ := -deriv u x + β x * u x

/-- Function-level defining formula for `darbouxBackwardOp`. -/
theorem darbouxBackwardOp_def (β u : ℝ → ℂ) :
    darbouxBackwardOp β u = fun x ↦ -deriv u x + β x * u x := (rfl)

/-- Pointwise evaluation of `darbouxBackwardOp β u` at $x$. -/
@[grind =] theorem darbouxBackwardOp_apply (β u : ℝ → ℂ) (x : ℝ) :
    darbouxBackwardOp β u x = -deriv u x + β x * u x := (rfl)

/-- Minus Riccati partner potential $V^-_\beta(x) := \beta(x)^2 - \beta'(x)$. -/
def riccatiMinusPotential (β : ℝ → ℂ) (x : ℝ) : ℂ := β x ^ 2 - deriv β x

/-- Function-level defining formula for `riccatiMinusPotential`. -/
theorem riccatiMinusPotential_def (β : ℝ → ℂ) :
    riccatiMinusPotential β = fun x ↦ β x ^ 2 - deriv β x := (rfl)

/-- Pointwise evaluation of `riccatiMinusPotential β` at $x$. -/
@[grind =] theorem riccatiMinusPotential_apply (β : ℝ → ℂ) (x : ℝ) :
    riccatiMinusPotential β x = β x ^ 2 - deriv β x := (rfl)

/-- Plus Riccati partner potential $V^+_\beta(x) := \beta(x)^2 + \beta'(x)$. -/
def riccatiPlusPotential (β : ℝ → ℂ) (x : ℝ) : ℂ := β x ^ 2 + deriv β x

/-- Function-level defining formula for `riccatiPlusPotential`. -/
theorem riccatiPlusPotential_def (β : ℝ → ℂ) :
    riccatiPlusPotential β = fun x ↦ β x ^ 2 + deriv β x := (rfl)

/-- Pointwise evaluation of `riccatiPlusPotential β` at $x$. -/
@[grind =] theorem riccatiPlusPotential_apply (β : ℝ → ℂ) (x : ℝ) :
    riccatiPlusPotential β x = β x ^ 2 + deriv β x := (rfl)

/-- One-dimensional Schrödinger operator $(\mathcal{H}_V u)(x) := -u''(x) + V(x) u(x)$. -/
def schrodinger1DOp (V u : ℝ → ℂ) (x : ℝ) : ℂ := -deriv (deriv u) x + V x * u x

/-- Function-level defining formula for `schrodinger1DOp`. -/
theorem schrodinger1DOp_def (V u : ℝ → ℂ) :
    schrodinger1DOp V u = fun x ↦ -deriv (deriv u) x + V x * u x := (rfl)

/-- Pointwise evaluation of `schrodinger1DOp V u` at $x$. -/
@[grind =] theorem schrodinger1DOp_apply (V u : ℝ → ℂ) (x : ℝ) :
    schrodinger1DOp V u x = -deriv (deriv u) x + V x * u x := (rfl)

/-- Classical $\mu$-eigenmode predicate for `schrodinger1DOp V` on $U \subseteq \mathbb{R}$: both
$u$ and $u'$ are differentiable on $U$, and $-u''(x) + V(x) u(x) = \mu u(x)$ for all $x \in U$. -/
def IsSchrodingerEigenmodeOn (V : ℝ → ℂ) (μ : ℂ) (U : Set ℝ) (u : ℝ → ℂ) : Prop :=
  DifferentiableOn ℝ u U ∧ DifferentiableOn ℝ (deriv u) U ∧
    ∀ x ∈ U, schrodinger1DOp V u x = μ * u x

/-- Definitional equality expanding `IsSchrodingerEigenmodeOn`. -/
theorem isSchrodingerEigenmodeOn_def (V : ℝ → ℂ) (μ : ℂ) (U : Set ℝ) (u : ℝ → ℂ) :
    IsSchrodingerEigenmodeOn V μ U u =
      (DifferentiableOn ℝ u U ∧ DifferentiableOn ℝ (deriv u) U ∧
        ∀ x ∈ U, schrodinger1DOp V u x = μ * u x) := (rfl)

/-- Equivalence characterizing `IsSchrodingerEigenmodeOn`. -/
theorem isSchrodingerEigenmodeOn_iff (V : ℝ → ℂ) (μ : ℂ) (U : Set ℝ) (u : ℝ → ℂ) :
    IsSchrodingerEigenmodeOn V μ U u ↔
      DifferentiableOn ℝ u U ∧ DifferentiableOn ℝ (deriv u) U ∧
        ∀ x ∈ U, schrodinger1DOp V u x = μ * u x := (Iff.rfl)

/-- Chandrasekhar's spectral shift $\kappa_{\mathrm{C}}(M, n) := \frac{n (n + 1)}{3 M}$. -/
def chandrasekharShift (M n : ℝ) : ℝ := n * (n + 1) / (3 * M)

/-- Evaluation of `chandrasekharShift M n`. -/
@[grind =] theorem chandrasekharShift_apply (M n : ℝ) :
    chandrasekharShift M n = n * (n + 1) / (3 * M) := (rfl)

/-- Chandrasekhar's rational radial superpotential $\beta_{\mathrm{C}}(M, n; r) := \frac{3 M (r -
2 M)}{r^2 (n r + 3 M)} + \kappa_{\mathrm{C}}(M, n)$ generating both the Regge–Wheeler and Zerilli
gravitational potentials. -/
def chandrasekharSuperpotential (M n r : ℝ) : ℝ :=
  3 * M * (r - 2 * M) / (r ^ 2 * (n * r + 3 * M)) + chandrasekharShift M n

/-- Function-level defining formula for `chandrasekharSuperpotential`. -/
theorem chandrasekharSuperpotential_def (M n : ℝ) : chandrasekharSuperpotential M n = fun r ↦
      3 * M * (r - 2 * M) / (r ^ 2 * (n * r + 3 * M)) + chandrasekharShift M n := (rfl)

/-- Pointwise evaluation of `chandrasekharSuperpotential M n` at $r$. -/
@[grind =] theorem chandrasekharSuperpotential_apply (M n r : ℝ) :
    chandrasekharSuperpotential M n r =
      3 * M * (r - 2 * M) / (r ^ 2 * (n * r + 3 * M)) + chandrasekharShift M n := (rfl)

/-- Axial Regge–Wheeler gravitational perturbation potential $V_{\mathrm{RW}}(M, n; r) := \frac{r
- 2 M}{r} \left(\frac{2 n + 2}{r^2} - \frac{6 M}{r^3}\right)$. -/
def reggeWheelerPotential (M n r : ℝ) : ℝ := (r - 2 * M) / r * ((2 * n + 2) / r ^ 2 - 6 * M / r ^ 3)

/-- Function-level defining formula for `reggeWheelerPotential`. -/
theorem reggeWheelerPotential_def (M n : ℝ) : reggeWheelerPotential M n = fun r ↦
      (r - 2 * M) / r * ((2 * n + 2) / r ^ 2 - 6 * M / r ^ 3) := (rfl)

/-- Pointwise evaluation of `reggeWheelerPotential M n` at $r$. -/
@[grind =] theorem reggeWheelerPotential_apply (M n r : ℝ) : reggeWheelerPotential M n r =
      (r - 2 * M) / r * ((2 * n + 2) / r ^ 2 - 6 * M / r ^ 3) := (rfl)

/-- Polar Zerilli gravitational perturbation potential $V_{\mathrm{Z}}(M, n; r) := \frac{r - 2
M}{r}\, \frac{2 n^2 (n + 1) r^3 + 6 n^2 M r^2 + 18 n M^2 r + 18 M^3}{r^3 (n r + 3 M)^2}$. -/
def zerilliPotential (M n r : ℝ) : ℝ :=
  (r - 2 * M) / r *
    ((2 * n ^ 2 * (n + 1) * r ^ 3 + 6 * n ^ 2 * M * r ^ 2 +
      18 * n * M ^ 2 * r + 18 * M ^ 3) / (r ^ 3 * (n * r + 3 * M) ^ 2))

/-- Function-level defining formula for `zerilliPotential`. -/
theorem zerilliPotential_def (M n : ℝ) : zerilliPotential M n = fun r ↦
      (r - 2 * M) / r *
        ((2 * n ^ 2 * (n + 1) * r ^ 3 + 6 * n ^ 2 * M * r ^ 2 +
          18 * n * M ^ 2 * r + 18 * M ^ 3) / (r ^ 3 * (n * r + 3 * M) ^ 2)) := (rfl)

/-- Pointwise evaluation of `zerilliPotential M n` at $r$. -/
@[grind =] theorem zerilliPotential_apply (M n r : ℝ) : zerilliPotential M n r =
      (r - 2 * M) / r *
        ((2 * n ^ 2 * (n + 1) * r ^ 3 + 6 * n ^ 2 * M * r ^ 2 +
          18 * n * M ^ 2 * r + 18 * M ^ 3) / (r ^ 3 * (n * r + 3 * M) ^ 2)) := (rfl)

/-- Squared modulus $\mathcal{C}_2^{\mathrm{ST}}(Q, M, a, m, \omega)$ of the gravitational
(spin-$2$) Starobinsky–Teukolsky constant for Kerr parameters $M, a, m, \omega \in \mathbb{R}$ and
angular separation parameter $Q \in \mathbb{R}$. -/
def starobinskyTeukolskyConstSq (Q M a m ω : ℝ) : ℝ :=
  ((Q + 2) ^ 2 + 4 * a * m * ω - 4 * a ^ 2 * ω ^ 2) *
      (Q ^ 2 + 36 * a * m * ω - 36 * a ^ 2 * ω ^ 2) +
    (2 * Q + 3) * (96 * a ^ 2 * ω ^ 2 - 48 * a * m * ω) +
    144 * ω ^ 2 * (M ^ 2 - a ^ 2)

/-- Evaluation of `starobinskyTeukolskyConstSq Q M a m ω`. -/
@[grind =] theorem starobinskyTeukolskyConstSq_apply (Q M a m ω : ℝ) :
    starobinskyTeukolskyConstSq Q M a m ω =
      ((Q + 2) ^ 2 + 4 * a * m * ω - 4 * a ^ 2 * ω ^ 2) *
          (Q ^ 2 + 36 * a * m * ω - 36 * a ^ 2 * ω ^ 2) +
        (2 * Q + 3) * (96 * a ^ 2 * ω ^ 2 - 48 * a * m * ω) +
        144 * ω ^ 2 * (M ^ 2 - a ^ 2) := (rfl)

/-! ### Algebraic and Linearity API for Darboux, Riccati, and Schrödinger Operators -/

private lemma deriv_smul_fun (c : ℂ) (u : ℝ → ℂ) : deriv (c • u) = c • deriv u := by
  ext x
  change deriv (fun y ↦ c * u y) x = c * deriv u x
  exact deriv_const_mul_field c

/-- The forward Darboux operator vanishes on the identically zero profile. -/
@[simp] theorem darbouxForwardOp_zero (β : ℝ → ℂ) : darbouxForwardOp β 0 = 0 := by
  ext x; simp [darbouxForwardOp_apply]

/-- The backward Darboux operator vanishes on the identically zero profile. -/
@[simp] theorem darbouxBackwardOp_zero (β : ℝ → ℂ) : darbouxBackwardOp β 0 = 0 := by
  ext x; simp [darbouxBackwardOp_apply]

/-- Pointwise additivity of `darbouxForwardOp β` on functions differentiable at $x$. -/
theorem darbouxForwardOp_add (β : ℝ → ℂ) {u v : ℝ → ℂ} {x : ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    darbouxForwardOp β (u + v) x = darbouxForwardOp β u x + darbouxForwardOp β v x := by
  simp only [darbouxForwardOp_apply, Pi.add_apply, deriv_add hu hv]; ring

/-- Pointwise additivity of `darbouxBackwardOp β` on functions differentiable at $x$. -/
theorem darbouxBackwardOp_add (β : ℝ → ℂ) {u v : ℝ → ℂ} {x : ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    darbouxBackwardOp β (u + v) x = darbouxBackwardOp β u x + darbouxBackwardOp β v x := by
  simp only [darbouxBackwardOp_apply, Pi.add_apply, deriv_add hu hv]; ring

/-- Complex scalar homogeneity of `darbouxForwardOp β` at $x$. -/
theorem darbouxForwardOp_smul (β : ℝ → ℂ) (c : ℂ) (u : ℝ → ℂ) (x : ℝ) :
    darbouxForwardOp β (c • u) x = c * darbouxForwardOp β u x := by
  simp only [darbouxForwardOp_apply, deriv_smul_fun, Pi.smul_apply, smul_eq_mul]; ring

/-- Complex scalar homogeneity of `darbouxBackwardOp β` at $x$. -/
theorem darbouxBackwardOp_smul (β : ℝ → ℂ) (c : ℂ) (u : ℝ → ℂ) (x : ℝ) :
    darbouxBackwardOp β (c • u) x = c * darbouxBackwardOp β u x := by
  simp only [darbouxBackwardOp_apply, deriv_smul_fun, Pi.smul_apply, smul_eq_mul]; ring

/-- Negation symmetry $(\mathcal{D}^-_{-\beta} u)(x) = -(\mathcal{D}^+_\beta u)(x)$. -/
theorem darbouxBackwardOp_neg (β u : ℝ → ℂ) (x : ℝ) :
    darbouxBackwardOp (-β) u x = -darbouxForwardOp β u x := by
  simp only [darbouxBackwardOp_apply, darbouxForwardOp_apply, Pi.neg_apply]; ring

/-- Negation symmetry $(\mathcal{D}^+_{-\beta} u)(x) = -(\mathcal{D}^-_\beta u)(x)$. -/
theorem darbouxForwardOp_neg (β u : ℝ → ℂ) (x : ℝ) :
    darbouxForwardOp (-β) u x = -darbouxBackwardOp β u x := by
  simp only [darbouxForwardOp_apply, darbouxBackwardOp_apply, Pi.neg_apply]; ring

/-- Sum of the Riccati partner potentials: $V^+_\beta(x) + V^-_\beta(x) = 2 \beta(x)^2$. -/
theorem riccatiPlusPotential_add_riccatiMinusPotential (β : ℝ → ℂ) (x : ℝ) :
    riccatiPlusPotential β x + riccatiMinusPotential β x = 2 * β x ^ 2 := by
  simp only [riccatiPlusPotential_apply, riccatiMinusPotential_apply]; ring

/-- Difference of the Riccati partner potentials: $V^+_\beta(x) - V^-_\beta(x) = 2 \beta'(x)$. -/
theorem riccatiPlusPotential_sub_riccatiMinusPotential (β : ℝ → ℂ) (x : ℝ) :
    riccatiPlusPotential β x - riccatiMinusPotential β x = 2 * deriv β x := by
  simp only [riccatiPlusPotential_apply, riccatiMinusPotential_apply]; ring

/-- Negating the superpotential swaps `riccatiMinusPotential` into `riccatiPlusPotential`. -/
@[simp] theorem riccatiMinusPotential_neg (β : ℝ → ℂ) :
    riccatiMinusPotential (-β) = riccatiPlusPotential β := by
  ext x; simp only [riccatiMinusPotential_apply, riccatiPlusPotential_apply, Pi.neg_apply,
    (deriv.neg : deriv (-β) x = -deriv β x)]; ring

/-- Negating the superpotential swaps `riccatiPlusPotential` into `riccatiMinusPotential`. -/
@[simp] theorem riccatiPlusPotential_neg (β : ℝ → ℂ) :
    riccatiPlusPotential (-β) = riccatiMinusPotential β := by
  ext x; simp only [riccatiPlusPotential_apply, riccatiMinusPotential_apply, Pi.neg_apply,
    (deriv.neg : deriv (-β) x = -deriv β x)]; ring

/-- The one-dimensional Schrödinger operator vanishes on the identically zero profile. -/
@[simp] theorem schrodinger1DOp_zero (V : ℝ → ℂ) : schrodinger1DOp V 0 = 0 := by
  ext x; simp [schrodinger1DOp_apply]

/-- Pointwise additivity of `schrodinger1DOp V` on functions twice differentiable on an open
set $U$. -/
theorem schrodinger1DOp_add (V : ℝ → ℂ) {u v : ℝ → ℂ} {U : Set ℝ} (hU : IsOpen U)
    (hu0 : DifferentiableOn ℝ u U) (hu1 : DifferentiableOn ℝ (deriv u) U)
    (hv0 : DifferentiableOn ℝ v U) (hv1 : DifferentiableOn ℝ (deriv v) U) {x : ℝ} (hx : x ∈ U) :
    schrodinger1DOp V (u + v) x = schrodinger1DOp V u x + schrodinger1DOp V v x := by
  have hev : deriv (u + v) =ᶠ[nhds x] deriv u + deriv v :=
    eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy ↦
      deriv_add (hu0.differentiableAt (hU.mem_nhds hy)) (hv0.differentiableAt (hU.mem_nhds hy))
  have hdd : deriv (deriv (u + v)) x = deriv (deriv u) x + deriv (deriv v) x := by
    rw [hev.deriv_eq]
    exact deriv_add (hu1.differentiableAt (hU.mem_nhds hx))
      (hv1.differentiableAt (hU.mem_nhds hx))
  simp only [schrodinger1DOp_apply, Pi.add_apply, hdd]; ring

/-- Complex scalar homogeneity of `schrodinger1DOp V` at $x$. -/
theorem schrodinger1DOp_smul (V : ℝ → ℂ) (c : ℂ) (u : ℝ → ℂ) (x : ℝ) :
    schrodinger1DOp V (c • u) x = c * schrodinger1DOp V u x := by
  simp only [schrodinger1DOp_apply, deriv_smul_fun, Pi.smul_apply, smul_eq_mul]; ring

/-! ### Section 2: Darboux Factorization, Eigenmode Intertwining, and Wronskian Scaling -/

/-- First derivative of `darbouxForwardOp β u` when $\beta$ is differentiable and $u$ is $C^2$. -/
theorem hasDerivAt_darbouxForwardOp {β u : ℝ → ℂ} {x : ℝ}
    (hβ : DifferentiableAt ℝ β x) (hu : ContDiffAt ℝ 2 u x) :
    HasDerivAt (darbouxForwardOp β u)
      (deriv (deriv u) x + deriv β x * u x + β x * deriv u x) x := by
  have hddu := ((hu.derivWithin (by norm_num) : ContDiffAt ℝ 1 (deriv u) x).differentiableAt
    (by norm_num)).hasDerivAt
  exact (HasDerivAt.add hddu
    (HasDerivAt.mul hβ.hasDerivAt (hu.differentiableAt (by norm_num)).hasDerivAt)).congr_deriv
    (by ring)

/-- First derivative of `darbouxBackwardOp β u` when $\beta$ is differentiable and $u$ is $C^2$. -/
theorem hasDerivAt_darbouxBackwardOp {β u : ℝ → ℂ} {x : ℝ}
    (hβ : DifferentiableAt ℝ β x) (hu : ContDiffAt ℝ 2 u x) :
    HasDerivAt (darbouxBackwardOp β u)
      (-deriv (deriv u) x + deriv β x * u x + β x * deriv u x) x := by
  have hddu := ((hu.derivWithin (by norm_num) : ContDiffAt ℝ 1 (deriv u) x).differentiableAt
    (by norm_num)).hasDerivAt
  exact (HasDerivAt.add hddu.neg
    (HasDerivAt.mul hβ.hasDerivAt (hu.differentiableAt (by norm_num)).hasDerivAt)).congr_deriv
    (by ring)

/-- Differentiability of $\mathcal{D}^+_\beta u$ at $x$ for differentiable $\beta$ and $C^2$ $u$. -/
theorem differentiableAt_darbouxForwardOp {β u : ℝ → ℂ} {x : ℝ}
    (hβ : DifferentiableAt ℝ β x) (hu : ContDiffAt ℝ 2 u x) :
    DifferentiableAt ℝ (darbouxForwardOp β u) x :=
  (hasDerivAt_darbouxForwardOp hβ hu).differentiableAt

/-- Differentiability of $\mathcal{D}^-_\beta u$ at $x$ for differentiable $\beta$ and $C^2$ $u$. -/
theorem differentiableAt_darbouxBackwardOp {β u : ℝ → ℂ} {x : ℝ}
    (hβ : DifferentiableAt ℝ β x) (hu : ContDiffAt ℝ 2 u x) :
    DifferentiableAt ℝ (darbouxBackwardOp β u) x :=
  (hasDerivAt_darbouxBackwardOp hβ hu).differentiableAt

/-- Pointwise Riccati–Schrödinger factorization $(\mathcal{D}^-_\beta (\mathcal{D}^+_\beta u))(x)
= (\mathcal{H}_{V^-_\beta} u)(x)$ when $\beta$ is differentiable at $x$ and $u$ is $C^2$ at $x$. -/
theorem darbouxBackwardOp_darbouxForwardOp_apply {β u : ℝ → ℂ} {x : ℝ}
    (hβ : DifferentiableAt ℝ β x) (hu : ContDiffAt ℝ 2 u x) :
    darbouxBackwardOp β (darbouxForwardOp β u) x =
      schrodinger1DOp (riccatiMinusPotential β) u x := by
  rw [darbouxBackwardOp_apply, (hasDerivAt_darbouxForwardOp hβ hu).deriv, darbouxForwardOp_apply,
    schrodinger1DOp_apply, riccatiMinusPotential_apply]; ring

/-- Pointwise Riccati–Schrödinger factorization $(\mathcal{D}^+_\beta (\mathcal{D}^-_\beta u))(x)
= (\mathcal{H}_{V^+_\beta} u)(x)$ when $\beta$ is differentiable at $x$ and $u$ is $C^2$ at $x$. -/
theorem darbouxForwardOp_darbouxBackwardOp_apply {β u : ℝ → ℂ} {x : ℝ}
    (hβ : DifferentiableAt ℝ β x) (hu : ContDiffAt ℝ 2 u x) :
    darbouxForwardOp β (darbouxBackwardOp β u) x =
      schrodinger1DOp (riccatiPlusPotential β) u x := by
  rw [darbouxForwardOp_apply, (hasDerivAt_darbouxBackwardOp hβ hu).deriv, darbouxBackwardOp_apply,
    schrodinger1DOp_apply, riccatiPlusPotential_apply]; ring

/-- For any $\mu$-eigenmode $u$ of `riccatiMinusPotential β` on an open set $U$, the derivative of
$\mathcal{D}^+_\beta u$ cancels $\beta'$ completely and equals $(\beta^2 - \mu) u + \beta u'$ on
$U$, requiring only first-order differentiability of $\beta$. -/
theorem hasDerivAt_darbouxForwardOp_of_eigenmode {β u : ℝ → ℂ} {μ : ℂ} {U : Set ℝ}
    (hU : IsOpen U) (hβ : DifferentiableOn ℝ β U)
    (hu : IsSchrodingerEigenmodeOn (riccatiMinusPotential β) μ U u) {x : ℝ} (hx : x ∈ U) :
    HasDerivAt (darbouxForwardOp β u) ((β x ^ 2 - μ) * u x + β x * deriv u x) x := by
  rcases hu with ⟨hu0, hu1, heig⟩
  have heq := heig x hx
  simp only [schrodinger1DOp_apply, riccatiMinusPotential_apply] at heq
  exact (HasDerivAt.add (hu1.differentiableAt (hU.mem_nhds hx)).hasDerivAt
    (HasDerivAt.mul (hβ.differentiableAt (hU.mem_nhds hx)).hasDerivAt
      (hu0.differentiableAt (hU.mem_nhds hx)).hasDerivAt)).congr_deriv (by linear_combination -heq)

/-- Derivative formula $(\mathcal{D}^+_\beta u)'(x) = (\beta(x)^2 - \mu) u(x) + \beta(x) u'(x)$
for a $\mu$-eigenmode $u$ of $V^-_\beta$ on an open set $U$. -/
theorem deriv_darbouxForwardOp_of_eigenmode {β u : ℝ → ℂ} {μ : ℂ} {U : Set ℝ}
    (hU : IsOpen U) (hβ : DifferentiableOn ℝ β U)
    (hu : IsSchrodingerEigenmodeOn (riccatiMinusPotential β) μ U u) {x : ℝ} (hx : x ∈ U) :
    deriv (darbouxForwardOp β u) x = (β x ^ 2 - μ) * u x + β x * deriv u x :=
  (hasDerivAt_darbouxForwardOp_of_eigenmode hU hβ hu hx).deriv

/-- Darboux eigenmode intertwining (forward direction): if $\beta$ is differentiable on an open
set $U$ and $u$ is a $\mu$-eigenmode of $V^-_\beta$ on $U$, then $\mathcal{D}^+_\beta u$ is a
$\mu$-eigenmode of $V^+_\beta$ on $U$ (without assuming $\beta$ is twice differentiable). -/
theorem IsSchrodingerEigenmodeOn.darbouxForwardOp {β u : ℝ → ℂ} {μ : ℂ} {U : Set ℝ}
    (hU : IsOpen U) (hβ : DifferentiableOn ℝ β U)
    (hu : IsSchrodingerEigenmodeOn (riccatiMinusPotential β) μ U u) :
    IsSchrodingerEigenmodeOn (riccatiPlusPotential β) μ U
      (PaperLib.SpinTeukolsky.darbouxForwardOp β u) := by
  have hd_at : ∀ x ∈ U, HasDerivAt (PaperLib.SpinTeukolsky.darbouxForwardOp β u)
      ((β x ^ 2 - μ) * u x + β x * deriv u x) x :=
    fun x hx ↦ hasDerivAt_darbouxForwardOp_of_eigenmode hU hβ hu hx
  rcases hu with ⟨hu0, hu1, heig⟩
  have hd2 : ∀ x ∈ U, HasDerivAt (deriv (PaperLib.SpinTeukolsky.darbouxForwardOp β u))
      (((2 * β x * deriv β x) * u x + (β x ^ 2 - μ) * deriv u x) +
        (deriv β x * deriv u x + β x * deriv (deriv u) x)) x := by
    intro x hx
    have hβx := (hβ.differentiableAt (hU.mem_nhds hx)).hasDerivAt
    have h1 : HasDerivAt (fun y ↦ (β y ^ 2 - μ) * u y + β y * deriv u y)
        (((2 * β x * deriv β x) * u x + (β x ^ 2 - μ) * deriv u x) +
          (deriv β x * deriv u x + β x * deriv (deriv u) x)) x :=
      (HasDerivAt.add (HasDerivAt.mul ((HasDerivAt.pow hβx 2).sub_const μ)
          (hu0.differentiableAt (hU.mem_nhds hx)).hasDerivAt)
        (HasDerivAt.mul hβx (hu1.differentiableAt (hU.mem_nhds hx)).hasDerivAt)).congr_deriv
        (by simp only [Pi.pow_apply]; ring)
    exact h1.congr_of_eventuallyEq
      (eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy ↦ (hd_at y hy).deriv)
  refine ⟨fun x hx ↦ (hd_at x hx).differentiableAt.differentiableWithinAt,
    fun x hx ↦ (hd2 x hx).differentiableAt.differentiableWithinAt, fun x hx ↦ ?_⟩
  have heq := heig x hx
  simp only [schrodinger1DOp_apply, riccatiMinusPotential_apply] at heq
  simp only [schrodinger1DOp_apply, riccatiPlusPotential_apply, darbouxForwardOp_apply,
    (hd2 x hx).deriv]
  linear_combination β x * heq

/-- Applying $\mathcal{D}^-_\beta$ to $\mathcal{D}^+_\beta u$ recovers $\mu u$ on $U$ for any
$\mu$-eigenmode $u$ of $V^-_\beta$ on an open set $U$. -/
theorem darbouxBackwardOp_darbouxForwardOp_of_eigenmode {β u : ℝ → ℂ} {μ : ℂ} {U : Set ℝ}
    (hU : IsOpen U) (hβ : DifferentiableOn ℝ β U)
    (hu : IsSchrodingerEigenmodeOn (riccatiMinusPotential β) μ U u) {x : ℝ} (hx : x ∈ U) :
    darbouxBackwardOp β (darbouxForwardOp β u) x = μ * u x := by
  rw [darbouxBackwardOp_apply, deriv_darbouxForwardOp_of_eigenmode hU hβ hu hx,
    darbouxForwardOp_apply]; ring

/-- Dual first-derivative cancellation for `darbouxBackwardOp β v` when $v$ is a $\mu$-eigenmode
of `riccatiPlusPotential β` on an open set $U$. -/
theorem hasDerivAt_darbouxBackwardOp_of_eigenmode {β v : ℝ → ℂ} {μ : ℂ} {U : Set ℝ}
    (hU : IsOpen U) (hβ : DifferentiableOn ℝ β U)
    (hv : IsSchrodingerEigenmodeOn (riccatiPlusPotential β) μ U v) {x : ℝ} (hx : x ∈ U) :
    HasDerivAt (darbouxBackwardOp β v) (-(β x ^ 2 - μ) * v x + β x * deriv v x) x := by
  have hv_neg : IsSchrodingerEigenmodeOn (riccatiMinusPotential (-β)) μ U v := by
    rwa [riccatiMinusPotential_neg]
  have hd := hasDerivAt_darbouxForwardOp_of_eigenmode hU hβ.neg hv_neg hx
  have heq : darbouxBackwardOp β v = fun y ↦ -darbouxForwardOp (-β) v y := by
    ext y; rw [darbouxForwardOp_neg, neg_neg]
  rw [heq]
  exact hd.neg.congr_deriv (by simp only [Pi.neg_apply]; ring)

/-- Derivative formula $(\mathcal{D}^-_\beta v)'(x) = -(\beta(x)^2 - \mu) v(x) + \beta(x) v'(x)$
for a $\mu$-eigenmode $v$ of $V^+_\beta$ on an open set $U$. -/
theorem deriv_darbouxBackwardOp_of_eigenmode {β v : ℝ → ℂ} {μ : ℂ} {U : Set ℝ}
    (hU : IsOpen U) (hβ : DifferentiableOn ℝ β U)
    (hv : IsSchrodingerEigenmodeOn (riccatiPlusPotential β) μ U v) {x : ℝ} (hx : x ∈ U) :
    deriv (darbouxBackwardOp β v) x = -(β x ^ 2 - μ) * v x + β x * deriv v x :=
  (hasDerivAt_darbouxBackwardOp_of_eigenmode hU hβ hv hx).deriv

/-- Applying $\mathcal{D}^+_\beta$ to $\mathcal{D}^-_\beta v$ recovers $\mu v$ on $U$ for any
$\mu$-eigenmode $v$ of $V^+_\beta$ on an open set $U$. -/
theorem darbouxForwardOp_darbouxBackwardOp_of_eigenmode {β v : ℝ → ℂ} {μ : ℂ} {U : Set ℝ}
    (hU : IsOpen U) (hβ : DifferentiableOn ℝ β U)
    (hv : IsSchrodingerEigenmodeOn (riccatiPlusPotential β) μ U v) {x : ℝ} (hx : x ∈ U) :
    darbouxForwardOp β (darbouxBackwardOp β v) x = μ * v x := by
  rw [darbouxForwardOp_apply, deriv_darbouxBackwardOp_of_eigenmode hU hβ hv hx,
    darbouxBackwardOp_apply]; ring

/-! ### Global Eigenspace Submodules and Linear Isomorphism -/

/-- The identically zero profile is a $\mu$-eigenmode of `schrodinger1DOp V` on any set $U$. -/
theorem isSchrodingerEigenmodeOn_zero (V : ℝ → ℂ) (μ : ℂ) (U : Set ℝ) :
    IsSchrodingerEigenmodeOn V μ U 0 := by
  refine ⟨differentiableOn_const 0, ?_, fun x _ ↦ by simp only [schrodinger1DOp_zero,
    Pi.zero_apply, mul_zero]⟩
  have h0 : deriv (0 : ℝ → ℂ) = 0 := by ext y; exact deriv_const y (0 : ℂ)
  rw [h0]; exact differentiableOn_const 0

/-- Closure of `IsSchrodingerEigenmodeOn V μ U` under addition on an open set $U$. -/
theorem IsSchrodingerEigenmodeOn.add {V : ℝ → ℂ} {μ : ℂ} {U : Set ℝ} {u v : ℝ → ℂ}
    (hU : IsOpen U) (hu : IsSchrodingerEigenmodeOn V μ U u)
    (hv : IsSchrodingerEigenmodeOn V μ U v) :
    IsSchrodingerEigenmodeOn V μ U (u + v) := by
  rcases hu with ⟨hu0, hu1, heigu⟩
  rcases hv with ⟨hv0, hv1, heigv⟩
  have hd1 : ∀ x ∈ U, deriv (u + v) x = deriv u x + deriv v x := fun x hx ↦
    deriv_add (hu0.differentiableAt (hU.mem_nhds hx)) (hv0.differentiableAt (hU.mem_nhds hx))
  refine ⟨hu0.add hv0, (hu1.add hv1).congr (fun x hx ↦ hd1 x hx), fun x hx ↦ ?_⟩
  rw [schrodinger1DOp_add V hU hu0 hu1 hv0 hv1 hx, heigu x hx, heigv x hx, Pi.add_apply]; ring

/-- Closure of `IsSchrodingerEigenmodeOn V μ U` under complex scalar multiplication. -/
theorem IsSchrodingerEigenmodeOn.smul {V : ℝ → ℂ} {μ : ℂ} {U : Set ℝ} (c : ℂ) {u : ℝ → ℂ}
    (hu : IsSchrodingerEigenmodeOn V μ U u) :
    IsSchrodingerEigenmodeOn V μ U (c • u) := by
  rcases hu with ⟨hu0, hu1, heigu⟩
  refine ⟨hu0.const_smul c, ?_, fun x hx ↦ ?_⟩
  · rw [deriv_smul_fun]; exact hu1.const_smul c
  · rw [schrodinger1DOp_smul, heigu x hx, Pi.smul_apply, smul_eq_mul]; ring

/-- Darboux eigenmode intertwining (backward direction): if $\beta$ is differentiable on an open
set $U$ and $v$ is a $\mu$-eigenmode of $V^+_\beta$ on $U$, then $\mathcal{D}^-_\beta v$ is a
$\mu$-eigenmode of $V^-_\beta$ on $U$. -/
theorem IsSchrodingerEigenmodeOn.darbouxBackwardOp {β v : ℝ → ℂ} {μ : ℂ} {U : Set ℝ}
    (hU : IsOpen U) (hβ : DifferentiableOn ℝ β U)
    (hv : IsSchrodingerEigenmodeOn (riccatiPlusPotential β) μ U v) :
    IsSchrodingerEigenmodeOn (riccatiMinusPotential β) μ U
      (PaperLib.SpinTeukolsky.darbouxBackwardOp β v) := by
  have hv_neg : IsSchrodingerEigenmodeOn (riccatiMinusPotential (-β)) μ U v := by
    rwa [riccatiMinusPotential_neg]
  have h_fwd := (hv_neg.darbouxForwardOp hU hβ.neg).smul (-1 : ℂ)
  rw [riccatiPlusPotential_neg] at h_fwd
  have heq : PaperLib.SpinTeukolsky.darbouxBackwardOp β v =
      (-1 : ℂ) • PaperLib.SpinTeukolsky.darbouxForwardOp (-β) v := by
    ext y; rw [Pi.smul_apply, smul_eq_mul, darbouxForwardOp_neg]; ring
  rwa [heq]

/-- Open-set left-inverse identity: when $\mu \neq 0$, $(\mu^{-1} \mathcal{D}^-_\beta) \circ
\mathcal{D}^+_\beta$ coincides with the identity on $U$ for every $\mu$-eigenmode $u$ of
$V^-_\beta$ on $U$. -/
theorem eqOn_inv_smul_darbouxBackwardOp_darbouxForwardOp {β u : ℝ → ℂ} {μ : ℂ} {U : Set ℝ}
    (hU : IsOpen U) (hβ : DifferentiableOn ℝ β U) (hμ : μ ≠ 0)
    (hu : IsSchrodingerEigenmodeOn (riccatiMinusPotential β) μ U u) :
    EqOn (μ⁻¹ • darbouxBackwardOp β (darbouxForwardOp β u)) u U := fun _ hx ↦ by
  rw [Pi.smul_apply, smul_eq_mul,
    darbouxBackwardOp_darbouxForwardOp_of_eigenmode hU hβ hu hx, inv_mul_cancel_left₀ hμ]

/-- Open-set right-inverse identity: when $\mu \neq 0$, $\mathcal{D}^+_\beta \circ (\mu^{-1}
\mathcal{D}^-_\beta)$ coincides with the identity on $U$ for every $\mu$-eigenmode $v$ of
$V^+_\beta$ on $U$. -/
theorem eqOn_darbouxForwardOp_inv_smul_darbouxBackwardOp {β v : ℝ → ℂ} {μ : ℂ} {U : Set ℝ}
    (hU : IsOpen U) (hβ : DifferentiableOn ℝ β U) (hμ : μ ≠ 0)
    (hv : IsSchrodingerEigenmodeOn (riccatiPlusPotential β) μ U v) :
    EqOn (darbouxForwardOp β (μ⁻¹ • darbouxBackwardOp β v)) v U := fun _ hx ↦ by
  rw [darbouxForwardOp_smul,
    darbouxForwardOp_darbouxBackwardOp_of_eigenmode hU hβ hv hx, inv_mul_cancel_left₀ hμ]

/-- Global $\mu$-eigenspace $\mathbb{C}$-submodule of `schrodinger1DOp V` on $\mathbb{R}$. -/
def schrodingerEigenmodeSubmodule (V : ℝ → ℂ) (μ : ℂ) : Submodule ℂ (ℝ → ℂ) where
  carrier := {u | IsSchrodingerEigenmodeOn V μ univ u}
  zero_mem' := isSchrodingerEigenmodeOn_zero V μ univ
  add_mem' hu hv := hu.add isOpen_univ hv
  smul_mem' c _ hu := hu.smul c

/-- Underlying carrier set of the global eigenspace submodule `schrodingerEigenmodeSubmodule`. -/
theorem schrodingerEigenmodeSubmodule_def (V : ℝ → ℂ) (μ : ℂ) :
    (schrodingerEigenmodeSubmodule V μ : Set (ℝ → ℂ)) =
      {u | IsSchrodingerEigenmodeOn V μ univ u} := (rfl)

/-- Membership characterization for `schrodingerEigenmodeSubmodule V μ`. -/
@[simp, grind =] theorem mem_schrodingerEigenmodeSubmodule_iff {V : ℝ → ℂ} {μ : ℂ} {u : ℝ → ℂ} :
    u ∈ schrodingerEigenmodeSubmodule V μ ↔ IsSchrodingerEigenmodeOn V μ univ u := (Iff.rfl)

/-- For any differentiable superpotential $\beta : \mathbb{R} \to \mathbb{C}$ and nonzero spectral
parameter $\mu \neq 0$, $\mathcal{D}^+_\beta$ and $\mu^{-1} \mathcal{D}^-_\beta$ form a
$\mathbb{C}$-linear isomorphism between the global $\mu$-eigenspaces of $V^-_\beta$ and
$V^+_\beta$. -/
def darbouxEigenmodeLinearEquiv (β : ℝ → ℂ) (hβ : Differentiable ℝ β) {μ : ℂ} (hμ : μ ≠ 0) :
    schrodingerEigenmodeSubmodule (riccatiMinusPotential β) μ ≃ₗ[ℂ]
      schrodingerEigenmodeSubmodule (riccatiPlusPotential β) μ where
  toFun u := ⟨darbouxForwardOp β u.val, u.property.darbouxForwardOp isOpen_univ hβ.differentiableOn⟩
  map_add' u v := by
    ext x; exact darbouxForwardOp_add β (u.property.1.differentiableAt univ_mem)
      (v.property.1.differentiableAt univ_mem)
  map_smul' c u := by ext x; exact darbouxForwardOp_smul β c u.val x
  invFun v := ⟨μ⁻¹ • darbouxBackwardOp β v.val,
    (v.property.darbouxBackwardOp isOpen_univ hβ.differentiableOn).smul μ⁻¹⟩
  left_inv u := by
    ext x; exact eqOn_inv_smul_darbouxBackwardOp_darbouxForwardOp
      isOpen_univ hβ.differentiableOn hμ u.property (mem_univ x)
  right_inv v := by
    ext x; exact eqOn_darbouxForwardOp_inv_smul_darbouxBackwardOp
      isOpen_univ hβ.differentiableOn hμ v.property (mem_univ x)

/-- Forward map evaluation of `darbouxEigenmodeLinearEquiv` as `darbouxForwardOp`. -/
@[simp] theorem darbouxEigenmodeLinearEquiv_apply (β : ℝ → ℂ) (hβ : Differentiable ℝ β)
    {μ : ℂ} (hμ : μ ≠ 0) (u : schrodingerEigenmodeSubmodule (riccatiMinusPotential β) μ) :
    (darbouxEigenmodeLinearEquiv β hβ hμ u : ℝ → ℂ) = darbouxForwardOp β u.val := (rfl)

/-- Inverse map evaluation of `darbouxEigenmodeLinearEquiv` as `μ⁻¹ • darbouxBackwardOp`. -/
@[simp] theorem darbouxEigenmodeLinearEquiv_symm_apply (β : ℝ → ℂ) (hβ : Differentiable ℝ β)
    {μ : ℂ} (hμ : μ ≠ 0) (v : schrodingerEigenmodeSubmodule (riccatiPlusPotential β) μ) :
    ((darbouxEigenmodeLinearEquiv β hβ hμ).symm v : ℝ → ℂ) = μ⁻¹ • darbouxBackwardOp β v.val :=
      (rfl)

/-! ### Wronskian Scaling Under Darboux Transformations -/

/-- Pointwise Wronskian scaling under `darbouxForwardOp`: if $\beta$ is differentiable at $x$ and
$u_1, u_2$ are $C^2$ at $x$ solving $(\mathcal{H}_{V^-_\beta} u_j)(x) = \mu u_j(x)$ ($j = 1, 2$),
then $\mathcal{W}(\mathcal{D}^+_\beta u_1, \mathcal{D}^+_\beta u_2)(x) = \mu\, \mathcal{W}(u_1,
u_2)(x)$. -/
theorem wronskian_darbouxForwardOp_of_contDiffAt {β u₁ u₂ : ℝ → ℂ} {μ : ℂ} {x : ℝ}
    (hβ : DifferentiableAt ℝ β x) (hu₁ : ContDiffAt ℝ 2 u₁ x) (hu₂ : ContDiffAt ℝ 2 u₂ x)
    (heig₁ : schrodinger1DOp (riccatiMinusPotential β) u₁ x = μ * u₁ x)
    (heig₂ : schrodinger1DOp (riccatiMinusPotential β) u₂ x = μ * u₂ x) :
    darbouxForwardOp β u₁ x * deriv (darbouxForwardOp β u₂) x -
        deriv (darbouxForwardOp β u₁) x * darbouxForwardOp β u₂ x =
      μ * (u₁ x * deriv u₂ x - deriv u₁ x * u₂ x) := by
  rw [(hasDerivAt_darbouxForwardOp hβ hu₁).deriv, (hasDerivAt_darbouxForwardOp hβ hu₂).deriv,
    darbouxForwardOp_apply, darbouxForwardOp_apply]
  simp only [schrodinger1DOp_apply, riccatiMinusPotential_apply] at heig₁ heig₂
  linear_combination -(deriv u₁ x + β x * u₁ x) * heig₂ + (deriv u₂ x + β x * u₂ x) * heig₁

/-- Dual pointwise Wronskian scaling under `darbouxBackwardOp`: if $\beta$ is differentiable at
$x$ and $v_1, v_2$ are $C^2$ at $x$ solving $(\mathcal{H}_{V^+_\beta} v_j)(x) = \mu v_j(x)$ ($j =
1, 2$), then $\mathcal{W}(\mathcal{D}^-_\beta v_1, \mathcal{D}^-_\beta v_2)(x) = \mu\,
\mathcal{W}(v_1, v_2)(x)$. -/
theorem wronskian_darbouxBackwardOp_of_contDiffAt {β v₁ v₂ : ℝ → ℂ} {μ : ℂ} {x : ℝ}
    (hβ : DifferentiableAt ℝ β x) (hv₁ : ContDiffAt ℝ 2 v₁ x) (hv₂ : ContDiffAt ℝ 2 v₂ x)
    (heig₁ : schrodinger1DOp (riccatiPlusPotential β) v₁ x = μ * v₁ x)
    (heig₂ : schrodinger1DOp (riccatiPlusPotential β) v₂ x = μ * v₂ x) :
    darbouxBackwardOp β v₁ x * deriv (darbouxBackwardOp β v₂) x -
        deriv (darbouxBackwardOp β v₁) x * darbouxBackwardOp β v₂ x =
      μ * (v₁ x * deriv v₂ x - deriv v₁ x * v₂ x) := by
  rw [(hasDerivAt_darbouxBackwardOp hβ hv₁).deriv, (hasDerivAt_darbouxBackwardOp hβ hv₂).deriv,
    darbouxBackwardOp_apply, darbouxBackwardOp_apply]
  simp only [schrodinger1DOp_apply, riccatiPlusPotential_apply] at heig₁ heig₂
  linear_combination (-deriv v₁ x + β x * v₁ x) * heig₂ - (-deriv v₂ x + β x * v₂ x) * heig₁

/-- Open-set Wronskian scaling under `darbouxForwardOp`: for $\mu$-eigenmodes $u_1, u_2$ of
$V^-_\beta$ on an open set $U$ (requiring only `DifferentiableOn ℝ β U`),
$\mathcal{W}(\mathcal{D}^+_\beta u_1, \mathcal{D}^+_\beta u_2)(x) = \mu\, \mathcal{W}(u_1,
u_2)(x)$ for all $x \in U$. -/
theorem wronskian_darbouxForwardOp_of_eigenmode {β u₁ u₂ : ℝ → ℂ} {μ : ℂ} {U : Set ℝ}
    (hU : IsOpen U) (hβ : DifferentiableOn ℝ β U)
    (hu₁ : IsSchrodingerEigenmodeOn (riccatiMinusPotential β) μ U u₁)
    (hu₂ : IsSchrodingerEigenmodeOn (riccatiMinusPotential β) μ U u₂) {x : ℝ} (hx : x ∈ U) :
    darbouxForwardOp β u₁ x * deriv (darbouxForwardOp β u₂) x -
        deriv (darbouxForwardOp β u₁) x * darbouxForwardOp β u₂ x =
      μ * (u₁ x * deriv u₂ x - deriv u₁ x * u₂ x) := by
  rw [deriv_darbouxForwardOp_of_eigenmode hU hβ hu₁ hx, darbouxForwardOp_apply,
    deriv_darbouxForwardOp_of_eigenmode hU hβ hu₂ hx, darbouxForwardOp_apply]; ring

/-- Dual open-set Wronskian scaling under `darbouxBackwardOp`: for $\mu$-eigenmodes $v_1, v_2$ of
$V^+_\beta$ on an open set $U$, $\mathcal{W}(\mathcal{D}^-_\beta v_1, \mathcal{D}^-_\beta v_2)(x)
= \mu\, \mathcal{W}(v_1, v_2)(x)$ for all $x \in U$. -/
theorem wronskian_darbouxBackwardOp_of_eigenmode {β v₁ v₂ : ℝ → ℂ} {μ : ℂ} {U : Set ℝ}
    (hU : IsOpen U) (hβ : DifferentiableOn ℝ β U)
    (hv₁ : IsSchrodingerEigenmodeOn (riccatiPlusPotential β) μ U v₁)
    (hv₂ : IsSchrodingerEigenmodeOn (riccatiPlusPotential β) μ U v₂) {x : ℝ} (hx : x ∈ U) :
    darbouxBackwardOp β v₁ x * deriv (darbouxBackwardOp β v₂) x -
        deriv (darbouxBackwardOp β v₁) x * darbouxBackwardOp β v₂ x =
      μ * (v₁ x * deriv v₂ x - deriv v₁ x * v₂ x) := by
  rw [deriv_darbouxBackwardOp_of_eigenmode hU hβ hv₁ hx, darbouxBackwardOp_apply,
    deriv_darbouxBackwardOp_of_eigenmode hU hβ hv₂ hx, darbouxBackwardOp_apply]; ring

/-! ### Section 3: Chandrasekhar's Regge–Wheeler–Zerilli Duality and Starobinsky Identities -/

/-- Exact radial derivative of Chandrasekhar's superpotential $\beta_{\mathrm{C}}(M, n; r)$ at any
radius where $r \neq 0$ and $n r + 3 M \neq 0$. -/
theorem hasDerivAt_chandrasekharSuperpotential {M n r : ℝ} (hr : r ≠ 0) (hnr : n * r + 3 * M ≠ 0) :
    HasDerivAt (chandrasekharSuperpotential M n)
      (3 * M * r * (-2 * n * r ^ 2 + (6 * n - 3) * M * r + 12 * M ^ 2) /
        (r ^ 4 * (n * r + 3 * M) ^ 2)) r := by
  have hN : HasDerivAt (fun y ↦ 3 * M * (y - 2 * M)) (3 * M * 1) r :=
    ((hasDerivAt_id r).sub_const (2 * M)).const_mul (3 * M)
  have hD : HasDerivAt (fun y ↦ y ^ 2 * (n * y + 3 * M))
      ((2 * r ^ (2 - 1) * 1) * (n * r + 3 * M) + r ^ 2 * (n * 1)) r :=
    HasDerivAt.mul (HasDerivAt.pow (hasDerivAt_id r) 2)
      (((hasDerivAt_id r).const_mul n).add_const (3 * M))
  have hq := (hN.div hD (mul_ne_zero (pow_ne_zero 2 hr) hnr)).add_const (chandrasekharShift M n)
  refine hq.congr_deriv ?_
  generalize hq_val : n * r + 3 * M = q at hnr ⊢
  field_simp; subst hq_val; ring

/-- Differentiability of `chandrasekharSuperpotential M n` at any radius where $r \neq 0$ and
$n r + 3 M \neq 0$. -/
theorem differentiableAt_chandrasekharSuperpotential {M n r : ℝ}
    (hr : r ≠ 0) (hnr : n * r + 3 * M ≠ 0) :
    DifferentiableAt ℝ (chandrasekharSuperpotential M n) r :=
  (hasDerivAt_chandrasekharSuperpotential hr hnr).differentiableAt

/-- Chandrasekhar's minus Riccati identity generating the axial Regge–Wheeler potential:
$\beta_{\mathrm{C}}(M, n; r)^2 - \frac{r - 2 M}{r} \beta_{\mathrm{C}}'(M, n; r) =
V_{\mathrm{RW}}(M, n; r) + \kappa_{\mathrm{C}}(M, n)^2$. -/
theorem chandrasekharSuperpotential_sq_sub_deriv_eq_reggeWheeler {M n r : ℝ}
    (hr : r ≠ 0) (hM : M ≠ 0) (hnr : n * r + 3 * M ≠ 0) :
    chandrasekharSuperpotential M n r ^ 2 -
        (r - 2 * M) / r * deriv (chandrasekharSuperpotential M n) r =
      reggeWheelerPotential M n r + chandrasekharShift M n ^ 2 := by
  rw [(hasDerivAt_chandrasekharSuperpotential hr hnr).deriv]
  simp only [chandrasekharSuperpotential_apply, chandrasekharShift_apply,
    reggeWheelerPotential_apply]
  generalize hq : n * r + 3 * M = q at hnr ⊢
  field_simp; subst hq; ring

/-- Chandrasekhar's plus Riccati identity generating the polar Zerilli potential:
$\beta_{\mathrm{C}}(M, n; r)^2 + \frac{r - 2 M}{r} \beta_{\mathrm{C}}'(M, n; r) =
V_{\mathrm{Z}}(M, n; r) + \kappa_{\mathrm{C}}(M, n)^2$. -/
theorem chandrasekharSuperpotential_sq_add_deriv_eq_zerilli {M n r : ℝ}
    (hr : r ≠ 0) (hM : M ≠ 0) (hnr : n * r + 3 * M ≠ 0) :
    chandrasekharSuperpotential M n r ^ 2 +
        (r - 2 * M) / r * deriv (chandrasekharSuperpotential M n) r =
      zerilliPotential M n r + chandrasekharShift M n ^ 2 := by
  rw [(hasDerivAt_chandrasekharSuperpotential hr hnr).deriv]
  simp only [chandrasekharSuperpotential_apply, chandrasekharShift_apply, zerilliPotential_apply]
  generalize hq : n * r + 3 * M = q at hnr ⊢
  field_simp; subst hq; ring

/-- Difference between the Zerilli and Regge–Wheeler potentials expressed as twice the tortoise
derivative of Chandrasekhar's superpotential. -/
theorem zerilliPotential_sub_reggeWheelerPotential {M n r : ℝ}
    (hr : r ≠ 0) (hM : M ≠ 0) (hnr : n * r + 3 * M ≠ 0) :
    zerilliPotential M n r - reggeWheelerPotential M n r =
      2 * ((r - 2 * M) / r * deriv (chandrasekharSuperpotential M n) r) := by
  linear_combination -(chandrasekharSuperpotential_sq_add_deriv_eq_zerilli hr hM hnr) +
    chandrasekharSuperpotential_sq_sub_deriv_eq_reggeWheeler hr hM hnr

/-- Sum of the Zerilli and Regge–Wheeler potentials expressed via the square of Chandrasekhar's
superpotential minus the squared spectral shift. -/
theorem zerilliPotential_add_reggeWheelerPotential {M n r : ℝ}
    (hr : r ≠ 0) (hM : M ≠ 0) (hnr : n * r + 3 * M ≠ 0) :
    zerilliPotential M n r + reggeWheelerPotential M n r =
      2 * (chandrasekharSuperpotential M n r ^ 2 - chandrasekharShift M n ^ 2) := by
  linear_combination -(chandrasekharSuperpotential_sq_add_deriv_eq_zerilli hr hM hnr) -
    chandrasekharSuperpotential_sq_sub_deriv_eq_reggeWheeler hr hM hnr

/-- On the Schwarzschild exterior region $r > 2 M$ with $M > 0$ and $n \ge 0$, all nonvanishing
hypotheses $r \neq 0$, $M \neq 0$, and $n r + 3 M \neq 0$ hold automatically. -/
theorem chandrasekhar_exterior_denominators_ne_zero {M n r : ℝ}
    (hM : 0 < M) (hn : 0 ≤ n) (hr : 2 * M < r) :
    r ≠ 0 ∧ M ≠ 0 ∧ n * r + 3 * M ≠ 0 := by
  have hr_pos : 0 < r := by linarith
  have hnr_nonneg : 0 ≤ n * r := mul_nonneg hn hr_pos.le
  exact ⟨hr_pos.ne', hM.ne', (by linarith : 0 < n * r + 3 * M).ne'⟩

/-! ### Tortoise-Coordinate Regge–Wheeler $\leftrightarrow$ Zerilli Eigenmode Intertwining -/

private lemma hasDerivAt_chandrasekhar_comp {M n ξ : ℝ} {z : ℝ → ℝ}
    (hz : HasDerivAt z ((z ξ - 2 * M) / z ξ) ξ) (hz0 : z ξ ≠ 0) (hnz : n * z ξ + 3 * M ≠ 0) :
    HasDerivAt (fun y ↦ (chandrasekharSuperpotential M n (z y) : ℂ))
      ((deriv (chandrasekharSuperpotential M n) (z ξ) * ((z ξ - 2 * M) / z ξ) : ℝ) : ℂ) ξ :=
  (((differentiableAt_chandrasekharSuperpotential hz0 hnz).hasDerivAt.comp ξ hz)).ofReal_comp

/-- Along an inverse tortoise coordinate $z$ satisfying $z'(\xi) = \frac{z(\xi) - 2 M}{z(\xi)}$,
the pulled-back superpotential $\xi \mapsto \beta_{\mathrm{C}}(M, n; z(\xi))$ has minus Riccati
potential equal to $V_{\mathrm{RW}}(M, n; z(\xi)) + \kappa_{\mathrm{C}}(M, n)^2$. -/
theorem riccatiMinusPotential_chandrasekhar_comp {M n ξ : ℝ} {z : ℝ → ℝ}
    (hz : HasDerivAt z ((z ξ - 2 * M) / z ξ) ξ)
    (hz0 : z ξ ≠ 0) (hM : M ≠ 0) (hnz : n * z ξ + 3 * M ≠ 0) :
    riccatiMinusPotential (fun y ↦ (chandrasekharSuperpotential M n (z y) : ℂ)) ξ =
      ((reggeWheelerPotential M n (z ξ) + chandrasekharShift M n ^ 2 : ℝ) : ℂ) := by
  rw [riccatiMinusPotential_apply, (hasDerivAt_chandrasekhar_comp hz hz0 hnz).deriv,
    ← chandrasekharSuperpotential_sq_sub_deriv_eq_reggeWheeler hz0 hM hnz]
  push_cast; ring

/-- Along an inverse tortoise coordinate $z$ satisfying $z'(\xi) = \frac{z(\xi) - 2 M}{z(\xi)}$,
the pulled-back superpotential $\xi \mapsto \beta_{\mathrm{C}}(M, n; z(\xi))$ has plus Riccati
potential equal to $V_{\mathrm{Z}}(M, n; z(\xi)) + \kappa_{\mathrm{C}}(M, n)^2$. -/
theorem riccatiPlusPotential_chandrasekhar_comp {M n ξ : ℝ} {z : ℝ → ℝ}
    (hz : HasDerivAt z ((z ξ - 2 * M) / z ξ) ξ)
    (hz0 : z ξ ≠ 0) (hM : M ≠ 0) (hnz : n * z ξ + 3 * M ≠ 0) :
    riccatiPlusPotential (fun y ↦ (chandrasekharSuperpotential M n (z y) : ℂ)) ξ =
      ((zerilliPotential M n (z ξ) + chandrasekharShift M n ^ 2 : ℝ) : ℂ) := by
  rw [riccatiPlusPotential_apply, (hasDerivAt_chandrasekhar_comp hz hz0 hnz).deriv,
    ← chandrasekharSuperpotential_sq_add_deriv_eq_zerilli hz0 hM hnz]
  push_cast; ring

private lemma differentiableOn_chandrasekhar_comp {M n : ℝ} {U : Set ℝ} {z : ℝ → ℝ}
    (hz : ∀ ξ ∈ U, HasDerivAt z ((z ξ - 2 * M) / z ξ) ξ)
    (hz0 : ∀ ξ ∈ U, z ξ ≠ 0) (hnz : ∀ ξ ∈ U, n * z ξ + 3 * M ≠ 0) :
    DifferentiableOn ℝ (fun y ↦ (chandrasekharSuperpotential M n (z y) : ℂ)) U := fun ξ hξ ↦
  (hasDerivAt_chandrasekhar_comp (hz ξ hξ) (hz0 ξ hξ)
    (hnz ξ hξ)).differentiableAt.differentiableWithinAt

private lemma isSchrodingerEigenmodeOn_congr_shift {V W : ℝ → ℂ} {μ c : ℂ} {U : Set ℝ} {u : ℝ → ℂ}
    (hVW : ∀ ξ ∈ U, W ξ = V ξ + c) :
    IsSchrodingerEigenmodeOn W (μ + c) U u ↔ IsSchrodingerEigenmodeOn V μ U u := by
  refine ⟨fun ⟨h0, h1, heig⟩ ↦ ⟨h0, h1, fun ξ hξ ↦ ?_⟩,
    fun ⟨h0, h1, heig⟩ ↦ ⟨h0, h1, fun ξ hξ ↦ ?_⟩⟩
  · have h := heig ξ hξ
    simp only [schrodinger1DOp_apply, hVW ξ hξ] at h ⊢; linear_combination h
  · have h := heig ξ hξ
    simp only [schrodinger1DOp_apply, hVW ξ hξ] at h ⊢; linear_combination h

private lemma riccati_chandrasekhar_comp_shifts {M n : ℝ} {U : Set ℝ} {z : ℝ → ℝ} (hM : M ≠ 0)
    (hz : ∀ ξ ∈ U, HasDerivAt z ((z ξ - 2 * M) / z ξ) ξ)
    (hz0 : ∀ ξ ∈ U, z ξ ≠ 0) (hnz : ∀ ξ ∈ U, n * z ξ + 3 * M ≠ 0) :
    (∀ ξ ∈ U, riccatiMinusPotential (fun y ↦ (chandrasekharSuperpotential M n (z y) : ℂ)) ξ =
        (reggeWheelerPotential M n (z ξ) : ℂ) + (chandrasekharShift M n : ℂ) ^ 2) ∧
      ∀ ξ ∈ U, riccatiPlusPotential (fun y ↦ (chandrasekharSuperpotential M n (z y) : ℂ)) ξ =
        (zerilliPotential M n (z ξ) : ℂ) + (chandrasekharShift M n : ℂ) ^ 2 :=
  ⟨fun ξ hξ ↦ by
    simpa using riccatiMinusPotential_chandrasekhar_comp (hz ξ hξ) (hz0 ξ hξ) hM (hnz ξ hξ),
   fun ξ hξ ↦ by
    simpa using riccatiPlusPotential_chandrasekhar_comp (hz ξ hξ) (hz0 ξ hξ) hM (hnz ξ hξ)⟩

/-- Tortoise-coordinate Chandrasekhar intertwining (Regge–Wheeler $\to$ Zerilli): on an open set
$U \subseteq \mathbb{R}$ where $z'(\xi) = \frac{z(\xi) - 2 M}{z(\xi)}$, applying
`darbouxForwardOp` with $\widetilde{\beta}(\xi) = \beta_{\mathrm{C}}(M, n; z(\xi))$ maps any
$\omega^2$-eigenmode $\psi$ of the Regge–Wheeler equation to an $\omega^2$-eigenmode of the
Zerilli equation, with round-trip composition equal to $(\omega^2 + \kappa_{\mathrm{C}}(M, n)^2)
\psi$. -/
theorem isSchrodingerEigenmodeOn_zerilli_of_reggeWheeler {M n : ℝ} {ω : ℂ} {U : Set ℝ}
    {z : ℝ → ℝ} {ψ : ℝ → ℂ} (hU : IsOpen U) (hM : M ≠ 0)
    (hz : ∀ ξ ∈ U, HasDerivAt z ((z ξ - 2 * M) / z ξ) ξ)
    (hz0 : ∀ ξ ∈ U, z ξ ≠ 0) (hnz : ∀ ξ ∈ U, n * z ξ + 3 * M ≠ 0)
    (hψ : IsSchrodingerEigenmodeOn (fun ξ ↦ (reggeWheelerPotential M n (z ξ) : ℂ)) (ω ^ 2) U ψ) :
    IsSchrodingerEigenmodeOn (fun ξ ↦ (zerilliPotential M n (z ξ) : ℂ)) (ω ^ 2) U
        (darbouxForwardOp (fun ξ ↦ (chandrasekharSuperpotential M n (z ξ) : ℂ)) ψ) ∧
      ∀ ξ ∈ U, darbouxBackwardOp (fun y ↦ (chandrasekharSuperpotential M n (z y) : ℂ))
          (darbouxForwardOp (fun y ↦ (chandrasekharSuperpotential M n (z y) : ℂ)) ψ) ξ =
        (ω ^ 2 + (chandrasekharShift M n : ℂ) ^ 2) * ψ ξ := by
  have hβ := differentiableOn_chandrasekhar_comp hz hz0 hnz
  obtain ⟨hminus, hplus⟩ := riccati_chandrasekhar_comp_shifts hM hz hz0 hnz
  have hψ' := (isSchrodingerEigenmodeOn_congr_shift hminus).mpr hψ
  exact ⟨(isSchrodingerEigenmodeOn_congr_shift hplus).mp (hψ'.darbouxForwardOp hU hβ),
    fun ξ hξ ↦ darbouxBackwardOp_darbouxForwardOp_of_eigenmode hU hβ hψ' hξ⟩

/-- Tortoise-coordinate Chandrasekhar intertwining (Zerilli $\to$ Regge–Wheeler): on an open set
$U \subseteq \mathbb{R}$ where $z'(\xi) = \frac{z(\xi) - 2 M}{z(\xi)}$, applying
`darbouxBackwardOp` with $\widetilde{\beta}(\xi) = \beta_{\mathrm{C}}(M, n; z(\xi))$ maps any
$\omega^2$-eigenmode $\phi$ of the Zerilli equation to an $\omega^2$-eigenmode of the
Regge–Wheeler equation, with round-trip composition equal to $(\omega^2 + \kappa_{\mathrm{C}}(M,
n)^2) \phi$. -/
theorem isSchrodingerEigenmodeOn_reggeWheeler_of_zerilli {M n : ℝ} {ω : ℂ} {U : Set ℝ}
    {z : ℝ → ℝ} {φ : ℝ → ℂ} (hU : IsOpen U) (hM : M ≠ 0)
    (hz : ∀ ξ ∈ U, HasDerivAt z ((z ξ - 2 * M) / z ξ) ξ)
    (hz0 : ∀ ξ ∈ U, z ξ ≠ 0) (hnz : ∀ ξ ∈ U, n * z ξ + 3 * M ≠ 0)
    (hφ : IsSchrodingerEigenmodeOn (fun ξ ↦ (zerilliPotential M n (z ξ) : ℂ)) (ω ^ 2) U φ) :
    IsSchrodingerEigenmodeOn (fun ξ ↦ (reggeWheelerPotential M n (z ξ) : ℂ)) (ω ^ 2) U
        (darbouxBackwardOp (fun ξ ↦ (chandrasekharSuperpotential M n (z ξ) : ℂ)) φ) ∧
      ∀ ξ ∈ U, darbouxForwardOp (fun y ↦ (chandrasekharSuperpotential M n (z y) : ℂ))
          (darbouxBackwardOp (fun y ↦ (chandrasekharSuperpotential M n (z y) : ℂ)) φ) ξ =
        (ω ^ 2 + (chandrasekharShift M n : ℂ) ^ 2) * φ ξ := by
  have hβ := differentiableOn_chandrasekhar_comp hz hz0 hnz
  obtain ⟨hminus, hplus⟩ := riccati_chandrasekhar_comp_shifts hM hz hz0 hnz
  have hφ' := (isSchrodingerEigenmodeOn_congr_shift hplus).mpr hφ
  exact ⟨(isSchrodingerEigenmodeOn_congr_shift hminus).mp (hφ'.darbouxBackwardOp hU hβ),
    fun ξ hξ ↦ darbouxForwardOp_darbouxBackwardOp_of_eigenmode hU hβ hφ' hξ⟩

/-- Strict positivity of Chandrasekhar's shifted spectral parameter $\mu = \omega^2 +
\kappa_{\mathrm{C}}(M, n)^2$ for real frequencies $\omega \in \mathbb{R}$ whenever $\omega \neq 0$
or $n (n + 1) \neq 0$ (with $M \neq 0$). -/
theorem sq_add_chandrasekharShift_sq_pos {M n ω : ℝ} (hM : M ≠ 0)
    (h : ω ≠ 0 ∨ (n ≠ 0 ∧ n + 1 ≠ 0)) :
    0 < ω ^ 2 + chandrasekharShift M n ^ 2 := by
  rcases h with hω | ⟨hn, hn1⟩
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hω) (sq_nonneg _)
  · have hκ_ne : chandrasekharShift M n ≠ 0 :=
      div_ne_zero (mul_ne_zero hn hn1) (mul_ne_zero three_ne_zero hM)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hκ_ne)

/-! ### Starobinsky–Teukolsky Constant Decomposition, Schwarzschild Bridge, and Kerr Positivity -/

/-- Kerr sum-of-squares decomposition of `starobinskyTeukolskyConstSq`. -/
theorem starobinskyTeukolskyConstSq_eq_add_sq (Q M a m ω : ℝ) :
    starobinskyTeukolskyConstSq Q M a m ω =
      (Q * (Q + 2) - 12 * a * ω * (a * ω - m)) ^ 2 +
        16 * Q * a * ω * ((6 - Q) * a * ω + Q * m) +
        144 * M ^ 2 * ω ^ 2 := by
  rw [starobinskyTeukolskyConstSq_apply]; ring

/-- Schwarzschild limit ($a = 0$, $Q = 2 n$) of the Starobinsky–Teukolsky constant:
$\mathcal{C}_2^{\mathrm{ST}}(2 n, M, 0, m, \omega) = 16 n^2 (n + 1)^2 + 144 M^2 \omega^2$. -/
theorem starobinskyTeukolskyConstSq_schwarzschild (M n m ω : ℝ) :
    starobinskyTeukolskyConstSq (2 * n) M 0 m ω =
      16 * n ^ 2 * (n + 1) ^ 2 + 144 * M ^ 2 * ω ^ 2 := by
  rw [starobinskyTeukolskyConstSq_eq_add_sq]; ring

/-- In the Schwarzschild limit ($a = 0$, $Q = 2 n$, $M \neq 0$), the Starobinsky–Teukolsky
constant coincides up to $(12 M)^2 = 144 M^2$ with Chandrasekhar's Darboux composition constant
$\omega^2 + \kappa_{\mathrm{C}}(M, n)^2$. -/
theorem starobinskyTeukolskyConstSq_schwarzschild_eq_chandrasekharShift
    {M : ℝ} (hM : M ≠ 0) (n m ω : ℝ) :
    starobinskyTeukolskyConstSq (2 * n) M 0 m ω =
      144 * M ^ 2 * (ω ^ 2 + chandrasekharShift M n ^ 2) := by
  rw [starobinskyTeukolskyConstSq_schwarzschild, chandrasekharShift_apply]; field_simp; ring

/-- Unconditional complex squared-norm factorization in the Schwarzschild limit:
$\mathcal{C}_2^{\mathrm{ST}}(2 n, M, 0, m, \omega) = |4 n (n + 1) + 12 i M \omega|^2$. -/
theorem starobinskyTeukolskyConstSq_schwarzschild_eq_norm_sq (M n m ω : ℝ) :
    starobinskyTeukolskyConstSq (2 * n) M 0 m ω =
      ‖((4 * n * (n + 1) : ℝ) : ℂ) + 12 * Complex.I * M * ω‖ ^ 2 := by
  have hc : (((4 * n * (n + 1) : ℝ) : ℂ) + 12 * Complex.I * M * ω) =
      ((4 * n * (n + 1) : ℝ) : ℂ) + ((12 * M * ω : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [starobinskyTeukolskyConstSq_schwarzschild, hc, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_add_mul_I]; ring

/-- Static limit $\mathcal{C}_2^{\mathrm{ST}}(Q, M, a, m, 0) = Q^2 (Q + 2)^2$. -/
theorem starobinskyTeukolskyConstSq_zero_freq (Q M a m : ℝ) :
    starobinskyTeukolskyConstSq Q M a m 0 = Q ^ 2 * (Q + 2) ^ 2 := by
  rw [starobinskyTeukolskyConstSq_eq_add_sq]; ring

/-- Nonnegativity of `starobinskyTeukolskyConstSq` in the static limit $\omega = 0$. -/
theorem starobinskyTeukolskyConstSq_zero_freq_nonneg (Q M a m : ℝ) :
    0 ≤ starobinskyTeukolskyConstSq Q M a m 0 := by
  rw [starobinskyTeukolskyConstSq_zero_freq]; positivity

/-- In the static limit $\omega = 0$, $\mathcal{C}_2^{\mathrm{ST}}(Q, M, a, m, 0) > 0$ if and only
if $Q \neq 0$ and $Q \neq -2$. -/
theorem starobinskyTeukolskyConstSq_zero_freq_pos_iff (Q M a m : ℝ) :
    0 < starobinskyTeukolskyConstSq Q M a m 0 ↔ Q ≠ 0 ∧ Q ≠ -2 := by
  rw [starobinskyTeukolskyConstSq_zero_freq]
  refine ⟨fun hpos ↦ ⟨fun hQ ↦ hpos.ne' (by rw [hQ]; ring), fun hQ ↦ hpos.ne' (by rw [hQ]; ring)⟩,
    fun ⟨hQ0, hQ2⟩ ↦ mul_pos (sq_pos_of_ne_zero hQ0) (sq_pos_of_ne_zero fun h ↦ hQ2 (by linarith))⟩

/-- Quantitative Kerr lower bound when $0 \le Q \le 6$ and $a m \omega \ge 0$. -/
theorem le_starobinskyTeukolskyConstSq_of_kerr {Q M a m ω : ℝ}
    (hQ0 : 0 ≤ Q) (hQ6 : Q ≤ 6) (hamω : 0 ≤ a * m * ω) :
    (Q * (Q + 2) - 12 * a * ω * (a * ω - m)) ^ 2 + 144 * M ^ 2 * ω ^ 2 ≤
      starobinskyTeukolskyConstSq Q M a m ω := by
  rw [starobinskyTeukolskyConstSq_eq_add_sq]
  have : 0 ≤ 6 - Q := sub_nonneg.mpr hQ6
  have h1 : 0 ≤ 16 * Q * (6 - Q) * (a * ω) ^ 2 := by positivity
  have h2 : 0 ≤ 16 * Q ^ 2 * (a * m * ω) := mul_nonneg (by positivity) hamω
  have heq : 16 * Q * a * ω * ((6 - Q) * a * ω + Q * m) =
      16 * Q * (6 - Q) * (a * ω) ^ 2 + 16 * Q ^ 2 * (a * m * ω) := by ring
  linarith [h1, h2, heq]

/-- Kerr Starobinsky–Teukolsky nonnegativity when $0 \le Q \le 6$ and $a m \omega \ge 0$. -/
theorem starobinskyTeukolskyConstSq_nonneg_of_kerr {Q M a m ω : ℝ}
    (hQ0 : 0 ≤ Q) (hQ6 : Q ≤ 6) (hamω : 0 ≤ a * m * ω) :
    0 ≤ starobinskyTeukolskyConstSq Q M a m ω := by
  have hle := le_starobinskyTeukolskyConstSq_of_kerr (M := M) hQ0 hQ6 hamω
  have hsq : 0 ≤ (Q * (Q + 2) - 12 * a * ω * (a * ω - m)) ^ 2 + 144 * M ^ 2 * ω ^ 2 := by positivity
  linarith

/-- Kerr positivity when $0 \le Q \le 6$, $a m \omega \ge 0$, $M \neq 0$, and $\omega \neq 0$. -/
theorem starobinskyTeukolskyConstSq_pos_of_kerr {Q M a m ω : ℝ}
    (hQ0 : 0 ≤ Q) (hQ6 : Q ≤ 6) (hamω : 0 ≤ a * m * ω) (hM : M ≠ 0) (hω : ω ≠ 0) :
    0 < starobinskyTeukolskyConstSq Q M a m ω := by
  have hle := le_starobinskyTeukolskyConstSq_of_kerr (M := M) hQ0 hQ6 hamω
  have hMω : 0 < 144 * M ^ 2 * ω ^ 2 :=
    mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hM)) (sq_pos_of_ne_zero hω)
  have hsq : 0 ≤ (Q * (Q + 2) - 12 * a * ω * (a * ω - m)) ^ 2 := sq_nonneg _
  linarith

/-! ### Section 4: Concrete Eigenmode and Gravitational Witnesses -/

/-- Positive plane-wave eigenmode witness: for a constant superpotential $\beta(x) = \kappa$ and
wavenumber $k \in \mathbb{C}$, the plane wave $u(x) = e^{i k x}$ is a classical $(\kappa^2 +
k^2)$-eigenmode of `schrodinger1DOp` with potential $V(x) = \kappa^2$ on any subset $U \subseteq
\mathbb{R}$. -/
theorem isSchrodingerEigenmodeOn_exp_const (κ k : ℂ) (U : Set ℝ) :
    IsSchrodingerEigenmodeOn (fun _ ↦ κ ^ 2) (κ ^ 2 + k ^ 2) U
      (fun x ↦ Complex.exp (Complex.I * k * (x : ℂ))) := by
  have hd1 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * k * (y : ℂ)))
      (Complex.I * k * Complex.exp (Complex.I * k * (x : ℂ))) x := fun x ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ Complex.I * k * (y : ℂ)) (Complex.I * k * 1) x :=
      ((hasDerivAt_id x).ofReal_comp).const_mul (Complex.I * k)
    exact hlin.cexp.congr_deriv (by ring)
  have hd1_eq : deriv (fun y : ℝ ↦ Complex.exp (Complex.I * k * (y : ℂ))) =
      fun x : ℝ ↦ Complex.I * k * Complex.exp (Complex.I * k * (x : ℂ)) :=
    funext fun x ↦ (hd1 x).deriv
  have hd2 : ∀ x : ℝ, HasDerivAt (deriv (fun y : ℝ ↦ Complex.exp (Complex.I * k * (y : ℂ))))
      ((Complex.I * k) * (Complex.I * k * Complex.exp (Complex.I * k * (x : ℂ)))) x := fun x ↦ by
    rw [hd1_eq]; exact (hd1 x).const_mul (Complex.I * k)
  refine ⟨fun x _ ↦ (hd1 x).differentiableAt.differentiableWithinAt,
    fun x _ ↦ (hd2 x).differentiableAt.differentiableWithinAt, fun x _ ↦ ?_⟩
  rw [schrodinger1DOp_apply, (hd2 x).deriv]
  linear_combination -(k ^ 2 * Complex.exp (Complex.I * k * (x : ℂ))) * Complex.I_sq

/-- Negative witness for `IsSchrodingerEigenmodeOn`: the quadratic profile $u(x) = x^2$ is not a
global eigenmode of any constant-potential Schrödinger operator on $\mathbb{R}$. -/
theorem not_isSchrodingerEigenmodeOn_sq (V μ : ℂ) :
    ¬ IsSchrodingerEigenmodeOn (fun _ ↦ V) μ univ (fun x : ℝ ↦ (x : ℂ) ^ 2) := by
  rintro ⟨-, -, heig⟩
  have hd1 : deriv (fun x : ℝ ↦ (x : ℂ) ^ 2) = fun x : ℝ ↦ 2 * (x : ℂ) := funext fun x ↦ by
    have hx : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ 2) (2 * (x : ℂ) ^ (2 - 1) * 1) x :=
      HasDerivAt.pow (hasDerivAt_id x).ofReal_comp 2
    exact hx.deriv.trans (by ring)
  have hd2 : deriv (deriv (fun y : ℝ ↦ (y : ℂ) ^ 2)) 0 = 2 := by
    rw [hd1]
    have hx : HasDerivAt (fun y : ℝ ↦ 2 * (y : ℂ)) (2 * 1) 0 :=
      (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul 2
    exact hx.deriv.trans (by ring)
  have h0 := heig 0 (mem_univ 0)
  rw [schrodinger1DOp_apply, hd2] at h0; norm_num at h0

/-- Concrete quadrupole ($\ell = 2$, $n = 2$) Schwarzschild ($M = 1$) witness at the photon sphere
$r = 3$: the axial Regge–Wheeler and polar Zerilli potentials are strictly distinct, even though
Chandrasekhar's Darboux transformation intertwines their eigenspaces. -/
theorem reggeWheelerPotential_quadrupole_ne_zerilliPotential :
    reggeWheelerPotential 1 2 3 ≠ zerilliPotential 1 2 3 := by
  rw [reggeWheelerPotential_apply, zerilliPotential_apply]; norm_num

/-- Concrete quadrupole ($Q = 4$, $n = 2$) unit-mass ($M = 1$) Schwarzschild ($a = 0$) evaluation
of the Starobinsky–Teukolsky constant at unit frequency $\omega = 1$:
$\mathcal{C}_2^{\mathrm{ST}}(4, 1, 0, 0, 1) = 720 > 0$. -/
theorem starobinskyTeukolskyConstSq_quadrupole_schwarzschild :
    starobinskyTeukolskyConstSq 4 1 0 0 1 = 720 ∧ 0 < starobinskyTeukolskyConstSq 4 1 0 0 1 := by
  rw [starobinskyTeukolskyConstSq_apply]; norm_num

end PaperLib.SpinTeukolsky

end
