module

public import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
public import PaperLib.Dynamics.KoopmanOperator.Generator
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Finite-Dimensional Galerkin Koopman Approximation and Exact Polynomial Subspaces

Develops the continuous-time Koopman Lie-derivative generator along ordinary differential equations,
the Lebesgue-orthonormal multivariate tensor Legendre basis on the hypercube $[-1, 1]^m$, polynomial
total-degree invariance under linear vector fields, finite-dimensional $L^2(\Omega)$ Galerkin
Koopman projection and spectral reconstruction, exact Legendre–Galerkin state propagation for linear
systems $\dot{x} = A x$ at any total degree $D \ge 1$, and concrete witnesses (the planar harmonic
oscillator and $D = 0$ degree-bound sharpness).

## Main declarations

- **Continuous-time Koopman Lie-derivative generator (`Dynamics`)**:
  `Dynamics.koopmanLieDeriv`, `Dynamics.koopmanLieDeriv_const`, `Dynamics.koopmanLieDeriv_add`,
  `Dynamics.koopmanLieDeriv_sub`, `Dynamics.koopmanLieDeriv_smul`,
  `Dynamics.koopmanLieDeriv_linear_comb`, `Dynamics.koopmanLieDeriv_finset_sum`,
  `HasDerivAt.comp_koopmanLieDeriv`, `Dynamics.koopmanLieDeriv_eq_sum_single`,
  `Dynamics.koopmanLieDeriv_eq_sum_partial`, `Dynamics.eq_exp_smul_mulVec_of_hasDerivAt`,
  `Dynamics.eq_exp_smul_mulVec_of_koopmanLieDeriv`, `Dynamics.eq_exp_diagonal_of_koopmanLieDeriv`.
- **Lebesgue-orthonormal Legendre basis on $[-1, 1]^m$ & linear Lie invariance (`Polynomial`)**:
  `Polynomial.lebesgueLegendreFun`, `Polynomial.integral_lebesgueLegendreFun_mul`,
  `Polynomial.tensorLebesgueLegendreFun`, `Polynomial.unitCube`,
  `Polynomial.measurableSet_unitCube`, `Polynomial.volume_unitCube`,
  `Polynomial.volume_unitCube_lt_top`, `Polynomial.integral_tensorLebesgueLegendreFun_mul`,
  `Polynomial.tensorLebesgueLegendrePoly`, `Polynomial.eval_tensorLebesgueLegendrePoly`,
  `Polynomial.totalDegree_tensorLebesgueLegendrePoly_le`,
  `Polynomial.exists_eq_sum_tensorLebesgueLegendrePoly`,
  `Polynomial.coord_eq_smul_tensorLebesgueLegendreFun`,
  `Polynomial.single_one_mem_principalLatticeFinset`, `Polynomial.mvPolyLieDerivLinear`,
  `Polynomial.eval_mvPolyLieDerivLinear`, `Polynomial.totalDegree_mvPolyLieDerivLinear_le`.
- **Galerkin Koopman matrices, eigendecomposition, and linear-ODE exactness (`Dynamics`)**:
  `Dynamics.galerkinKoopmanMatrix`, `Dynamics.galerkinObservableMatrix`,
  `Dynamics.galerkinKoopmanMatrix_eq_coeff`, `Dynamics.galerkinObservableMatrix_eq_coeff`,
  `Dynamics.galerkin_eq_exp_mulVec`, `Dynamics.galerkin_observable_eigendecomp`,
  `Dynamics.legendreGalerkin_linear_exact`, `Dynamics.legendreGalerkinBasis`,
  `Dynamics.legendreGalerkin_linear_exact_canonical`.
- **Concrete witnesses (`Dynamics`)**:
  `Dynamics.harmonicOscMatrix`, `Dynamics.harmonicOscMultiIndex`, `Dynamics.harmonicOscBasis`,
  `Dynamics.galerkinKoopmanMatrix_harmonicOsc`, `Dynamics.galerkinObservableMatrix_harmonicOsc`,
  `Dynamics.harmonicOsc_galerkin_exact`, `Dynamics.exists_degree_zero_galerkin_ne_trajectory`.

## References

* Simone Servadio, Roberto Armellin, Richard Linares, *A Koopman-Operator Control Optimization
  for Relative Motion in Space*, arXiv:2207.07079 (2022) (source licensed under CC0 1.0).
-/

public section

open PaperLib.Polynomial

open Finset MeasureTheory Matrix
open scoped ENNReal

/-! ### 1. Continuous-Time Koopman Lie-Derivative Generator -/

namespace Dynamics

section LieDeriv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Continuous-time Koopman Lie-derivative generator along a vector field `f : E → E` acting on an
observable `g : E → F`, evaluated at `x : E` via `ODE.koopmanGenerator f g x`. -/
@[expose] noncomputable def koopmanLieDeriv (f : E → E) (g : E → F) (x : E) : F :=
  ODE.koopmanGenerator f g x

/-- Definitional formula for `Dynamics.koopmanLieDeriv`. -/
theorem koopmanLieDeriv_def (f : E → E) (g : E → F) :
    koopmanLieDeriv f g = fun x ↦ fderiv ℝ g x (f x) := rfl

/-- Pointwise evaluation formula for `Dynamics.koopmanLieDeriv`. -/
@[simp, grind =]
theorem koopmanLieDeriv_apply (f : E → E) (g : E → F) (x : E) :
    koopmanLieDeriv f g x = fderiv ℝ g x (f x) := rfl

/-- The Koopman Lie derivative annihilates constant observables. -/
theorem koopmanLieDeriv_const (f : E → E) (c : F) (x : E) :
    koopmanLieDeriv f (fun _ ↦ c) x = 0 :=
  ODE.koopmanGenerator_const f c x

/-- Additivity of `Dynamics.koopmanLieDeriv` on observables differentiable at `x`. -/
theorem koopmanLieDeriv_add (f : E → E) {g₁ g₂ : E → F} {x : E}
    (hg₁ : DifferentiableAt ℝ g₁ x) (hg₂ : DifferentiableAt ℝ g₂ x) :
    koopmanLieDeriv f (fun y ↦ g₁ y + g₂ y) x =
      koopmanLieDeriv f g₁ x + koopmanLieDeriv f g₂ x :=
  ODE.koopmanGenerator_fun_add hg₁ hg₂

/-- Subtraction linearity of `Dynamics.koopmanLieDeriv` on observables differentiable at `x`. -/
theorem koopmanLieDeriv_sub (f : E → E) {g₁ g₂ : E → F} {x : E}
    (hg₁ : DifferentiableAt ℝ g₁ x) (hg₂ : DifferentiableAt ℝ g₂ x) :
    koopmanLieDeriv f (fun y ↦ g₁ y - g₂ y) x =
      koopmanLieDeriv f g₁ x - koopmanLieDeriv f g₂ x :=
  ODE.koopmanGenerator_fun_sub hg₁ hg₂

/-- Real scalar homogeneity of `Dynamics.koopmanLieDeriv` on an observable differentiable at `x`. -/
theorem koopmanLieDeriv_smul (f : E → E) (β : ℝ) {g : E → F} {x : E}
    (hg : DifferentiableAt ℝ g x) :
    koopmanLieDeriv f (fun y ↦ β • g y) x = β • koopmanLieDeriv f g x :=
  ODE.koopmanGenerator_fun_smul β hg

/-- Linearity of `Dynamics.koopmanLieDeriv` on linear combinations `β₁ • g₁ + β₂ • g₂`. -/
theorem koopmanLieDeriv_linear_comb (f : E → E) (β₁ β₂ : ℝ) {g₁ g₂ : E → F} {x : E}
    (hg₁ : DifferentiableAt ℝ g₁ x) (hg₂ : DifferentiableAt ℝ g₂ x) :
    koopmanLieDeriv f (fun y ↦ β₁ • g₁ y + β₂ • g₂ y) x =
      β₁ • koopmanLieDeriv f g₁ x + β₂ • koopmanLieDeriv f g₂ x := by
  rw [koopmanLieDeriv_add f (g₁ := fun y ↦ β₁ • g₁ y) (g₂ := fun y ↦ β₂ • g₂ y)
      (hg₁.const_smul β₁) (hg₂.const_smul β₂),
    koopmanLieDeriv_smul f β₁ hg₁, koopmanLieDeriv_smul f β₂ hg₂]

/-- Linearity of `Dynamics.koopmanLieDeriv` across finite linear combinations. -/
theorem koopmanLieDeriv_finset_sum {ι : Type*} (f : E → E) (s : Finset ι) (c : ι → ℝ)
    (Φ : ι → E → F) {x : E} (hΦ : ∀ i ∈ s, DifferentiableAt ℝ (Φ i) x) :
    koopmanLieDeriv f (fun y ↦ ∑ i ∈ s, c i • Φ i y) x =
      ∑ i ∈ s, c i • koopmanLieDeriv f (Φ i) x := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    have hi_diff : DifferentiableAt ℝ (Φ i) x := hΦ i (Finset.mem_cons_self i s)
    have hs_diff : ∀ j ∈ s, DifferentiableAt ℝ (Φ j) x :=
      fun j hj ↦ hΦ j (Finset.mem_cons_of_mem hj)
    have hsum_diff : DifferentiableAt ℝ (fun y ↦ ∑ j ∈ s, c j • Φ j y) x :=
      DifferentiableAt.fun_sum fun j hj ↦ (hs_diff j hj).const_smul (c j)
    simp only [Finset.sum_cons]
    rw [koopmanLieDeriv_add f (g₁ := fun y ↦ c i • Φ i y) (g₂ := fun y ↦ ∑ j ∈ s, c j • Φ j y)
        (hi_diff.const_smul (c i)) hsum_diff,
      koopmanLieDeriv_smul f (c i) hi_diff, ih hs_diff]

/-- **ODE chain rule for the Koopman Lie derivative**: along a trajectory `x : ℝ → E` satisfying
`HasDerivAt x (f (x t)) t`, any observable `g : E → F` differentiable at `x t` satisfies
`HasDerivAt (fun s ↦ g (x s)) (koopmanLieDeriv f g (x t)) t`. -/
theorem _root_.HasDerivAt.comp_koopmanLieDeriv {f : E → E} {g : E → F} {x : ℝ → E} {t : ℝ}
    (hx : HasDerivAt x (f (x t)) t) (hg : DifferentiableAt ℝ g (x t)) :
    HasDerivAt (fun s ↦ g (x s)) (koopmanLieDeriv f g (x t)) t :=
  ODE.hasDerivAt_comp_of_koopmanGenerator hx hg

end LieDeriv

section CoordinateAndODE

/-- Expansion of `koopmanLieDeriv` on `Fin m → ℝ` in the standard coordinate directions
`Pi.single j 1`. -/
theorem koopmanLieDeriv_eq_sum_single {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (g : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    koopmanLieDeriv f g x = ∑ j : Fin m, fderiv ℝ g x (Pi.single j 1) * f x j := by
  have hv : f x = ∑ j : Fin m, f x j • Pi.single j (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [koopmanLieDeriv_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ContinuousLinearMap.map_smul, smul_eq_mul, mul_comm]

/-- **Coordinate partial-derivative expansion** of `koopmanLieDeriv` for `g : (Fin m → ℝ) → ℝ`
differentiable at `x : Fin m → ℝ`. -/
theorem koopmanLieDeriv_eq_sum_partial {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    {g : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ} (hg : DifferentiableAt ℝ g x) :
    koopmanLieDeriv f g x =
      ∑ j : Fin m, deriv (fun s ↦ g (Function.update x j s)) (x j) * f x j := by
  rw [koopmanLieDeriv_eq_sum_single]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hupd : HasDerivAt (Function.update x j) (Pi.single j (1 : ℝ)) (x j) :=
    hasDerivAt_update x j (x j)
  have hx : Function.update x j (x j) = x := Function.update_eq_self j x
  have hg' : HasFDerivAt g (fderiv ℝ g x) (Function.update x j (x j)) :=
    hx.symm ▸ hg.hasFDerivAt
  have hgc : HasDerivAt (fun s ↦ g (Function.update x j s))
      (fderiv ℝ g x (Pi.single j 1)) (x j) :=
    hg'.comp_hasDerivAt (x j) hupd
  rw [hgc.deriv]

private lemma hasDerivAt_exp_sub_smul_entry {n : ℕ} (Λ : Matrix (Fin n) (Fin n) ℝ)
    (t s : ℝ) (i j : Fin n) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((t - u) • Λ) i j)
      (-(NormedSpace.exp ((t - s) • Λ) * Λ) i j) s := by
  open scoped Matrix.Norms.Operator in
  let proj : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  have hcomp := proj.hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_exp_smul_const Λ (t - s)).scomp s ((hasDerivAt_id s).const_sub t))
  exact (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by simp [proj]; rfl)

/-- Global matrix-exponential flow identity for linear ODEs `w' = Λ *ᵥ w` on `Fin n → ℝ`. -/
theorem eq_exp_smul_mulVec_of_hasDerivAt {n : ℕ} {Λ : Matrix (Fin n) (Fin n) ℝ}
    {w : ℝ → Fin n → ℝ} (hw : ∀ s : ℝ, HasDerivAt w (Λ *ᵥ w s) s) (t t₀ : ℝ) :
    w t = NormedSpace.exp ((t - t₀) • Λ) *ᵥ w t₀ := by
  let ψ : ℝ → Fin n → ℝ := fun s ↦ NormedSpace.exp ((t - s) • Λ) *ᵥ w s
  ext i
  have hψ : ∀ s : ℝ, HasDerivAt (fun u ↦ ψ u i) 0 s := fun s ↦ by
    let M : ℝ → Matrix (Fin n) (Fin n) ℝ := fun u ↦ NormedSpace.exp ((t - u) • Λ)
    have hsum : HasDerivAt (fun u ↦ ∑ j : Fin n, M u i j * w u j)
        (∑ j : Fin n, (-(M s * Λ) i j * w s j + M s i j * (Λ *ᵥ w s) j)) s :=
      HasDerivAt.fun_sum fun j _ ↦
        (hasDerivAt_exp_sub_smul_entry Λ t s i j).mul (hasDerivAt_pi.mp (hw s) j)
    refine hsum.congr_deriv ?_
    have hcancel : ∑ j : Fin n, (M s * Λ) i j * w s j = ∑ j : Fin n, M s i j * (Λ *ᵥ w s) j :=
      congrFun (Matrix.mulVec_mulVec (w s) (M s) Λ).symm i
    have hneg : ∑ j : Fin n, -(M s * Λ) i j * w s j = -∑ j : Fin n, (M s * Λ) i j * w s j := by
      simp [neg_mul]
    rw [Finset.sum_add_distrib, hneg, hcancel, neg_add_cancel]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hψ s).differentiableAt)
    (fun s ↦ (hψ s).deriv) t t₀
  simpa only [ψ, sub_self, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] using hconst

/-- **Koopman invariant-system ODE propagation**: if `x : ℝ → E` solves `x'(s) = f(x(s))`,
`Φ : E → Fin n → ℝ` is differentiable on `E`, and `koopmanLieDeriv f (Φ · i) y = (Λ *ᵥ Φ y) i`
for all `y` and `i`, then `Φ (x t) = NormedSpace.exp ((t - t₀) • Λ) *ᵥ Φ (x t₀)` for all
`t, t₀ : ℝ`. -/
theorem eq_exp_smul_mulVec_of_koopmanLieDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} {f : E → E} {x : ℝ → E} {Φ : E → Fin n → ℝ}
    {Λ : Matrix (Fin n) (Fin n) ℝ} (hx : ∀ s : ℝ, HasDerivAt x (f (x s)) s)
    (hΦ : Differentiable ℝ Φ)
    (hLie : ∀ (y : E) (i : Fin n), koopmanLieDeriv f (fun z ↦ Φ z i) y = (Λ *ᵥ Φ y) i)
    (t t₀ : ℝ) :
    Φ (x t) = NormedSpace.exp ((t - t₀) • Λ) *ᵥ Φ (x t₀) := by
  refine eq_exp_smul_mulVec_of_hasDerivAt (w := fun s ↦ Φ (x s)) (fun s ↦ ?_) t t₀
  rw [hasDerivAt_pi]
  intro i
  rw [← hLie (x s) i]
  exact (hx s).comp_koopmanLieDeriv ((differentiable_pi.mp hΦ i) (x s))

/-- **Diagonal Koopman eigenfunction propagation**: when `Λ = Matrix.diagonal lam`, each
coordinate observable evolves as `Φ (x t) i = Real.exp (lam i * (t - t₀)) * Φ (x t₀) i`. -/
theorem eq_exp_diagonal_of_koopmanLieDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} {f : E → E} {x : ℝ → E} {Φ : E → Fin n → ℝ}
    {lam : Fin n → ℝ} (hx : ∀ s : ℝ, HasDerivAt x (f (x s)) s) (hΦ : Differentiable ℝ Φ)
    (hLie : ∀ (y : E) (i : Fin n),
      koopmanLieDeriv f (fun z ↦ Φ z i) y = (Matrix.diagonal lam *ᵥ Φ y) i)
    (t t₀ : ℝ) (i : Fin n) :
    Φ (x t) i = Real.exp (lam i * (t - t₀)) * Φ (x t₀) i := by
  have hvec := congrFun (eq_exp_smul_mulVec_of_koopmanLieDeriv hx hΦ hLie t t₀) i
  rw [hvec, ← Matrix.diagonal_smul, Matrix.exp_diagonal, Matrix.mulVec_diagonal, Pi.coe_exp,
    Pi.smul_apply, smul_eq_mul, ← Real.exp_eq_exp_ℝ, mul_comm (t - t₀) (lam i)]

end CoordinateAndODE

end Dynamics

/-! ### 2. Lebesgue-Orthonormal Legendre Basis on `[-1, 1]^m` & Polynomial Invariance -/

namespace Polynomial

section UnivariateLebesgueLegendre

/-- The `n`-th $L^2([-1, 1])$-orthonormal Legendre polynomial function with respect to Lebesgue
measure: `P̃_n(x) = √((2n + 1) / 2) * P_n(x)`. -/
@[expose] noncomputable def lebesgueLegendreFun (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt ((2 * (n : ℝ) + 1) / 2) * Polynomial.aeval x (legendre n)

/-- Definitional formula for `Polynomial.lebesgueLegendreFun`. -/
theorem lebesgueLegendreFun_def (n : ℕ) :
    lebesgueLegendreFun n =
      fun x ↦ Real.sqrt ((2 * (n : ℝ) + 1) / 2) * Polynomial.aeval x (legendre n) := rfl

/-- Pointwise evaluation formula for `Polynomial.lebesgueLegendreFun`. -/
@[simp, grind =]
theorem lebesgueLegendreFun_apply (n : ℕ) (x : ℝ) :
    lebesgueLegendreFun n x =
      Real.sqrt ((2 * (n : ℝ) + 1) / 2) * Polynomial.aeval x (legendre n) := rfl

/-- The degree-0 Lebesgue-orthonormal Legendre function equals `√(1 / 2)`. -/
theorem lebesgueLegendreFun_zero (x : ℝ) :
    lebesgueLegendreFun 0 x = Real.sqrt (1 / 2) := by
  simp [lebesgueLegendreFun_apply]

/-- The degree-1 Lebesgue-orthonormal Legendre function equals `√(3 / 2) * x`. -/
theorem lebesgueLegendreFun_one (x : ℝ) :
    lebesgueLegendreFun 1 x = Real.sqrt (3 / 2) * x := by
  rw [lebesgueLegendreFun_apply, legendre_one, aeval_X]
  norm_num

/-- Every `lebesgueLegendreFun n` is differentiable on `ℝ`. -/
theorem differentiable_lebesgueLegendreFun (n : ℕ) :
    Differentiable ℝ (lebesgueLegendreFun n) := by
  rw [lebesgueLegendreFun_def]
  simp_rw [aeval_legendre_eq_eval_jacobiPoly]
  exact ((jacobiPoly ℝ 0 0 n).differentiable).const_mul _

/-- Every `lebesgueLegendreFun n` is continuous on `ℝ`. -/
theorem continuous_lebesgueLegendreFun (n : ℕ) :
    Continuous (lebesgueLegendreFun n) :=
  (differentiable_lebesgueLegendreFun n).continuous

/-- **Univariate $L^2([-1, 1])$ Lebesgue orthonormality** of `lebesgueLegendreFun`. -/
theorem integral_lebesgueLegendreFun_mul (m n : ℕ) :
    ∫ x in (-1 : ℝ)..1, lebesgueLegendreFun m x * lebesgueLegendreFun n x =
      if m = n then 1 else 0 := by
  have hrew : (fun x : ℝ ↦ lebesgueLegendreFun m x * lebesgueLegendreFun n x) =
      fun x ↦ (Real.sqrt ((2 * (m : ℝ) + 1) / 2) * Real.sqrt ((2 * (n : ℝ) + 1) / 2)) *
        (Polynomial.aeval x (legendre m) * Polynomial.aeval x (legendre n)) := by
    ext x
    simp only [lebesgueLegendreFun_apply]
    ring
  rw [hrew, intervalIntegral.integral_const_mul, integral_aeval_legendre_mul]
  split_ifs with hmn
  · subst hmn
    have hpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    rw [Real.mul_self_sqrt (by positivity)]
    field_simp [hpos.ne']
  · simp

end UnivariateLebesgueLegendre

section MultivariateLebesgueLegendre

/-- Multivariate tensor-product Lebesgue-orthonormal Legendre function on `Fin m → ℝ`:
`Ψ̃_α(x) = ∏ j : Fin m, lebesgueLegendreFun (α j) (x j)`. -/
@[expose] noncomputable def tensorLebesgueLegendreFun {m : ℕ} (α : Fin m → ℕ) (x : Fin m → ℝ) : ℝ :=
  ∏ j : Fin m, lebesgueLegendreFun (α j) (x j)

/-- Definitional formula for `Polynomial.tensorLebesgueLegendreFun`. -/
theorem tensorLebesgueLegendreFun_def {m : ℕ} (α : Fin m → ℕ) :
    tensorLebesgueLegendreFun α = fun x ↦ ∏ j : Fin m, lebesgueLegendreFun (α j) (x j) := rfl

/-- Pointwise evaluation formula for `Polynomial.tensorLebesgueLegendreFun`. -/
@[simp, grind =]
theorem tensorLebesgueLegendreFun_apply {m : ℕ} (α : Fin m → ℕ) (x : Fin m → ℝ) :
    tensorLebesgueLegendreFun α x = ∏ j : Fin m, lebesgueLegendreFun (α j) (x j) := rfl

/-- Value of the zero multi-index tensor Legendre function: `Ψ̃_0(x) = (√(1 / 2))^m`. -/
theorem tensorLebesgueLegendreFun_zero {m : ℕ} (x : Fin m → ℝ) :
    tensorLebesgueLegendreFun 0 x = Real.sqrt (1 / 2) ^ m := by
  have hcongr : (∏ j : Fin m, lebesgueLegendreFun ((0 : Fin m → ℕ) j) (x j)) =
      ∏ _ : Fin m, Real.sqrt (1 / 2) :=
    Finset.prod_congr rfl fun j _ ↦ lebesgueLegendreFun_zero (x j)
  rw [tensorLebesgueLegendreFun_apply, hcongr, Finset.prod_const, Finset.card_fin]

/-- Every `tensorLebesgueLegendreFun α` is differentiable on `Fin m → ℝ`. -/
theorem differentiable_tensorLebesgueLegendreFun {m : ℕ} (α : Fin m → ℕ) :
    Differentiable ℝ (tensorLebesgueLegendreFun α) := by
  rw [tensorLebesgueLegendreFun_def]
  have hprod : ∀ s : Finset (Fin m),
      Differentiable ℝ (fun x : Fin m → ℝ ↦ ∏ j ∈ s, lebesgueLegendreFun (α j) (x j)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j s hj ih =>
      have hj_diff : Differentiable ℝ (fun x : Fin m → ℝ ↦ lebesgueLegendreFun (α j) (x j)) :=
        (differentiable_lebesgueLegendreFun (α j)).comp (differentiable_apply j)
      simpa only [Finset.prod_cons] using hj_diff.fun_mul ih
  exact hprod Finset.univ

/-- Every `tensorLebesgueLegendreFun α` is continuous on `Fin m → ℝ`. -/
theorem continuous_tensorLebesgueLegendreFun {m : ℕ} (α : Fin m → ℕ) :
    Continuous (tensorLebesgueLegendreFun α) :=
  (differentiable_tensorLebesgueLegendreFun α).continuous

/-- The closed hypercube `[-1, 1]^m ⊆ (Fin m → ℝ)`. -/
@[expose] def unitCube (m : ℕ) : Set (Fin m → ℝ) :=
  Set.univ.pi fun _ : Fin m ↦ Set.Icc (-1 : ℝ) 1

/-- Definitional formula for `Polynomial.unitCube`. -/
theorem unitCube_def (m : ℕ) :
    unitCube m = Set.univ.pi fun _ : Fin m ↦ Set.Icc (-1 : ℝ) 1 := rfl

/-- Coordinate membership characterization for `Polynomial.unitCube`. -/
@[grind =]
theorem mem_unitCube_iff {m : ℕ} {x : Fin m → ℝ} :
    x ∈ unitCube m ↔ ∀ j : Fin m, x j ∈ Set.Icc (-1 : ℝ) 1 := by
  simp only [unitCube_def, Set.mem_univ_pi]

/-- Measurability of `Polynomial.unitCube m`. -/
theorem measurableSet_unitCube (m : ℕ) : MeasurableSet (unitCube m) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- Exact Lebesgue volume `(2 : ℝ≥0∞) ^ m` of `Polynomial.unitCube m`. -/
theorem volume_unitCube (m : ℕ) : volume (unitCube m) = (2 : ℝ≥0∞) ^ m := by
  rw [unitCube_def, MeasureTheory.volume_pi_pi]
  have h1 : volume (Set.Icc (-1 : ℝ) 1) = 2 := by
    rw [Real.volume_Icc]
    norm_num
  simp [h1]

/-- Finite Lebesgue volume of `Polynomial.unitCube m`. -/
theorem volume_unitCube_lt_top (m : ℕ) : volume (unitCube m) < ⊤ := by
  rw [volume_unitCube]
  exact ENNReal.pow_lt_top ENNReal.ofNat_lt_top

/-- **Multivariate $L^2([-1, 1]^m)$ Lebesgue orthonormality** of `tensorLebesgueLegendreFun`. -/
theorem integral_tensorLebesgueLegendreFun_mul {m : ℕ} (α β : Fin m → ℕ) :
    ∫ x in unitCube m, tensorLebesgueLegendreFun α x * tensorLebesgueLegendreFun β x =
      if α = β then 1 else 0 := by
  have hmul : (fun x : Fin m → ℝ ↦
      tensorLebesgueLegendreFun α x * tensorLebesgueLegendreFun β x) =
      fun x ↦ ∏ j : Fin m, (lebesgueLegendreFun (α j) (x j) * lebesgueLegendreFun (β j) (x j)) := by
    ext x
    simp [tensorLebesgueLegendreFun_apply, Finset.prod_mul_distrib]
  rw [hmul, unitCube_def, MeasureTheory.volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod
      (f := fun j t ↦ lebesgueLegendreFun (α j) t * lebesgueLegendreFun (β j) t)]
  have h1D : ∀ j : Fin m,
      (∫ t in Set.Icc (-1 : ℝ) 1, lebesgueLegendreFun (α j) t * lebesgueLegendreFun (β j) t) =
        if α j = β j then 1 else 0 := fun j ↦ by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_lebesgueLegendreFun_mul]
  simp_rw [h1D]
  split_ifs with hαβ
  · subst hαβ; simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hαβ
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Formal multivariate polynomial in `MvPolynomial (Fin m) ℝ` representing
`tensorLebesgueLegendreFun α`. -/
@[expose] noncomputable def tensorLebesgueLegendrePoly {m : ℕ} (α : Fin m → ℕ) :
    MvPolynomial (Fin m) ℝ :=
  ∏ j : Fin m,
    Real.sqrt ((2 * (α j : ℝ) + 1) / 2) •
      ((legendre (α j)).map (algebraMap ℚ ℝ)).eval₂ MvPolynomial.C (MvPolynomial.X j)

/-- Definitional formula for `Polynomial.tensorLebesgueLegendrePoly`. -/
theorem tensorLebesgueLegendrePoly_def {m : ℕ} (α : Fin m → ℕ) :
    tensorLebesgueLegendrePoly α =
      ∏ j : Fin m,
        Real.sqrt ((2 * (α j : ℝ) + 1) / 2) •
          ((legendre (α j)).map (algebraMap ℚ ℝ)).eval₂ MvPolynomial.C (MvPolynomial.X j) := rfl

/-- Evaluating `tensorLebesgueLegendrePoly α` at `x : Fin m → ℝ` recovers
`tensorLebesgueLegendreFun α x`. -/
@[simp, grind =]
theorem eval_tensorLebesgueLegendrePoly {m : ℕ} (α : Fin m → ℕ) (x : Fin m → ℝ) :
    MvPolynomial.eval x (tensorLebesgueLegendrePoly α) = tensorLebesgueLegendreFun α x := by
  rw [tensorLebesgueLegendrePoly_def, tensorLebesgueLegendreFun_apply, map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C,
    lebesgueLegendreFun_apply]
  congr 1
  have hev := Polynomial.hom_eval₂ ((legendre (α j)).map (algebraMap ℚ ℝ))
    MvPolynomial.C (MvPolynomial.eval x) (MvPolynomial.X j)
  have hcomp : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id ℝ := by
    ext r; simp
  rw [hev, hcomp, MvPolynomial.eval_X, Polynomial.eval₂_id, Polynomial.eval_map,
    Polynomial.aeval_def]

private lemma totalDegree_eval₂_C_X_le {m : ℕ} (q : ℝ[X]) (j : Fin m) :
    (q.eval₂ MvPolynomial.C (MvPolynomial.X j)).totalDegree ≤ q.natDegree := by
  have hexp : q.eval₂ MvPolynomial.C (MvPolynomial.X j) =
      ∑ k ∈ Finset.range (q.natDegree + 1),
        MvPolynomial.C (q.coeff k) * MvPolynomial.X j ^ k := by
    conv_lhs => rw [q.as_sum_range_C_mul_X_pow, ← Polynomial.coe_eval₂RingHom]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Polynomial.coe_eval₂RingHom]
  rw [hexp]
  refine MvPolynomial.totalDegree_finsetSum_le fun k hk ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)

/-- Total-degree bound `(tensorLebesgueLegendrePoly α).totalDegree ≤ ∑ j, α j`. -/
theorem totalDegree_tensorLebesgueLegendrePoly_le {m : ℕ} (α : Fin m → ℕ) :
    (tensorLebesgueLegendrePoly α).totalDegree ≤ ∑ j : Fin m, α j := by
  rw [tensorLebesgueLegendrePoly_def]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  exact (MvPolynomial.totalDegree_smul_le _ _).trans
    ((totalDegree_eval₂_C_X_le _ j).trans_eq (natDegree_map_legendre (R := ℝ) (α j)))

/-- **Multivariate Legendre basis expansion**: every polynomial `p : MvPolynomial (Fin m) ℝ` of
total degree `≤ D` is an `ℝ`-linear combination of `tensorLebesgueLegendrePoly α` over
`α ∈ MvPolynomial.principalLatticeFinset m D`. -/
theorem exists_eq_sum_tensorLebesgueLegendrePoly {m D : ℕ} {p : MvPolynomial (Fin m) ℝ}
    (hp : p.totalDegree ≤ D) :
    ∃ c : (Fin m → ℕ) → ℝ,
      p = ∑ α ∈ MvPolynomial.principalLatticeFinset m D,
        c α • tensorLebesgueLegendrePoly α := by
  let P := MvPolynomial.restrictTotalDegree (Fin m) ℝ D
  let ι := MvPolynomial.PrincipalLattice m D
  have hmem : ∀ α : ι, tensorLebesgueLegendrePoly α.val ∈ P := fun α ↦
    (MvPolynomial.mem_restrictTotalDegree (Fin m) D _).mpr
      ((totalDegree_tensorLebesgueLegendrePoly_le α.val).trans α.property)
  let T : (ι → ℝ) →ₗ[ℝ] P :=
    { toFun := fun c ↦ ∑ α : ι, c α • ⟨tensorLebesgueLegendrePoly α.val, hmem α⟩
      map_add' := fun c₁ c₂ ↦
        Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
      map_smul' := fun r c ↦
        Subtype.ext (by simp [Finset.smul_sum, mul_smul]) }
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hpoly : ∑ α : ι, c α • tensorLebesgueLegendrePoly α.val = 0 := by
      simpa [T, Submodule.coe_sum] using congrArg Subtype.val hc
    ext β
    have hzero : ∀ x : Fin m → ℝ,
        (∑ α : ι, c α * (tensorLebesgueLegendreFun α.val x * tensorLebesgueLegendreFun β.val x)) =
          0 := fun x ↦ by
      have hev := congrArg (MvPolynomial.eval x) hpoly
      simp only [map_sum, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq,
        MvPolynomial.eval_C, eval_tensorLebesgueLegendrePoly, map_zero] at hev
      calc
        ∑ α : ι, c α * (tensorLebesgueLegendreFun α.val x * tensorLebesgueLegendreFun β.val x)
          = (∑ α : ι, c α * tensorLebesgueLegendreFun α.val x) *
              tensorLebesgueLegendreFun β.val x := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := by rw [hev, zero_mul]
    have hcompact : IsCompact (unitCube m) := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hint : ∀ α ∈ (Finset.univ : Finset ι),
        IntegrableOn
          (fun x ↦ c α * (tensorLebesgueLegendreFun α.val x * tensorLebesgueLegendreFun β.val x))
          (unitCube m) volume := fun α _ ↦
      (continuous_const.mul ((continuous_tensorLebesgueLegendreFun α.val).mul
        (continuous_tensorLebesgueLegendreFun β.val))).continuousOn.integrableOn_compact hcompact
    have hI : ∫ x in unitCube m,
        (∑ α : ι, c α * (tensorLebesgueLegendreFun α.val x * tensorLebesgueLegendreFun β.val x)) =
          0 := by
      simp_rw [hzero]
      simp
    rw [integral_finsetSum Finset.univ hint] at hI
    simp_rw [integral_const_mul, integral_tensorLebesgueLegendreFun_mul] at hI
    have hsum_eq : (∑ α : ι, c α * if α.val = β.val then (1 : ℝ) else 0) = c β := by
      rw [Finset.sum_eq_single β]
      · simp
      · intro α _ hαβ
        have hne : α.val ≠ β.val := fun h ↦ hαβ (Subtype.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ β) h
    rwa [hsum_eq] at hI
  have hdim : Module.finrank ℝ (ι → ℝ) = Module.finrank ℝ P := by
    rw [Module.finrank_pi, MvPolynomial.card_principalLattice,
      MvPolynomial.finrank_restrictTotalDegree]
  have hsurj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  obtain ⟨c₀, hc₀⟩ := hsurj ⟨p, (MvPolynomial.mem_restrictTotalDegree (Fin m) D _).mpr hp⟩
  classical
  refine ⟨fun α ↦ if h : ∑ j : Fin m, α j ≤ D then c₀ ⟨α, h⟩ else 0, ?_⟩
  have hval : ∑ α : ι, c₀ α • tensorLebesgueLegendrePoly α.val = p := by
    simpa [T, Submodule.coe_sum] using congrArg Subtype.val hc₀
  rw [← hval]
  let e : (MvPolynomial.principalLatticeFinset m D : Type) ≃ ι :=
    { toFun := fun α ↦ ⟨α.val, MvPolynomial.mem_principalLatticeFinset_iff.mp α.property⟩
      invFun := fun α ↦ ⟨α.val, MvPolynomial.mem_principalLatticeFinset_iff.mpr α.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Finset.sum_coe_sort (MvPolynomial.principalLatticeFinset m D)]
  refine (Fintype.sum_equiv e _ _ fun α ↦ ?_).symm
  have hle : ∑ j : Fin m, α.val j ≤ D :=
    MvPolynomial.mem_principalLatticeFinset_iff.mp α.property
  simp [e, hle]

/-- Every standard unit multi-index `Pi.single i 1` lies in `principalLatticeFinset m D`
whenever `1 ≤ D`. -/
theorem single_one_mem_principalLatticeFinset {m D : ℕ} (i : Fin m) (hD : 1 ≤ D) :
    Pi.single i 1 ∈ MvPolynomial.principalLatticeFinset m D := by
  rw [MvPolynomial.mem_principalLatticeFinset_iff]
  simpa [Pi.single_apply] using hD

/-- **Coordinate projection identity**: each state coordinate `x i` equals
`√(2^m / 3) * tensorLebesgueLegendreFun (Pi.single i 1) x`. -/
theorem coord_eq_smul_tensorLebesgueLegendreFun {m : ℕ} (i : Fin m) (x : Fin m → ℝ) :
    x i = Real.sqrt ((2 : ℝ) ^ m / 3) * tensorLebesgueLegendreFun (Pi.single i 1) x := by
  have hm : 1 ≤ m := Nat.succ_le_of_lt ((Nat.zero_le (i : ℕ)).trans_lt i.isLt)
  let e_i : Fin m → ℕ := Pi.single i 1
  change x i = Real.sqrt ((2 : ℝ) ^ m / 3) * tensorLebesgueLegendreFun e_i x
  rw [tensorLebesgueLegendreFun_apply,
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ lebesgueLegendreFun (e_i j) (x j))
      (Finset.mem_univ i)]
  have hei_self : e_i i = 1 := Pi.single_eq_same i 1
  rw [hei_self, lebesgueLegendreFun_one]
  have herase : ∏ j ∈ Finset.univ.erase i, lebesgueLegendreFun (e_i j) (x j) =
      Real.sqrt (1 / 2) ^ (m - 1) := by
    have hcongr : ∏ j ∈ Finset.univ.erase i, lebesgueLegendreFun (e_i j) (x j) =
        ∏ _ ∈ Finset.univ.erase i, Real.sqrt (1 / 2) :=
      Finset.prod_congr rfl fun j hj ↦ by
        have hei_ne : e_i j = 0 := Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj) 1
        rw [hei_ne, lebesgueLegendreFun_zero]
    rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  rw [herase]
  have hsq_prod : Real.sqrt ((2 : ℝ) ^ m / 3) * Real.sqrt (3 / 2) * Real.sqrt (1 / 2) ^ (m - 1) =
      1 := by
    have hpow : ∀ k : ℕ, Real.sqrt (1 / 2) ^ k = Real.sqrt ((1 / 2 : ℝ) ^ k) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ, ih, ← Real.sqrt_mul (by positivity)]
    rw [hpow (m - 1), ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    have h1 : (2 : ℝ) ^ m / 3 * (3 / 2) * (1 / 2 : ℝ) ^ (m - 1) = 1 := by
      have hm_pow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel hm]
      have h2ne : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
      rw [hm_pow, one_div, inv_pow]
      field_simp [h2ne]
    rw [h1, Real.sqrt_one]
  calc
    x i = 1 * x i := (one_mul _).symm
    _ = (Real.sqrt ((2 : ℝ) ^ m / 3) * Real.sqrt (3 / 2) * Real.sqrt (1 / 2) ^ (m - 1)) * x i := by
        rw [hsq_prod]
    _ = Real.sqrt ((2 : ℝ) ^ m / 3) * (Real.sqrt (3 / 2) * x i * Real.sqrt (1 / 2) ^ (m - 1)) := by
        ring

/-- Formal Lie derivative of a multivariate polynomial `p : MvPolynomial (Fin m) ℝ` along the
linear vector field `x ↦ A *ᵥ x`:
`∑ j : Fin m, MvPolynomial.pderiv j p * ∑ k : Fin m, MvPolynomial.C (A j k) * MvPolynomial.X k`. -/
@[expose] noncomputable def mvPolyLieDerivLinear {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (p : MvPolynomial (Fin m) ℝ) : MvPolynomial (Fin m) ℝ :=
  ∑ j : Fin m, MvPolynomial.pderiv j p * ∑ k : Fin m, MvPolynomial.C (A j k) * MvPolynomial.X k

/-- Definitional formula for `Polynomial.mvPolyLieDerivLinear`. -/
theorem mvPolyLieDerivLinear_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (p : MvPolynomial (Fin m) ℝ) :
    mvPolyLieDerivLinear A p =
      ∑ j : Fin m,
        MvPolynomial.pderiv j p * ∑ k : Fin m, MvPolynomial.C (A j k) * MvPolynomial.X k := rfl

private lemma hasFDerivAt_mvPolynomial_eval {m : ℕ} (p : MvPolynomial (Fin m) ℝ)
    (x : Fin m → ℝ) :
    HasFDerivAt (fun y : Fin m → ℝ ↦ MvPolynomial.eval y p)
      (∑ j : Fin m, MvPolynomial.eval x (MvPolynomial.pderiv j p) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) x := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h0 : (∑ j : Fin m, MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.C a)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) = 0 := by
      simp
    rw [h0]
    simpa [MvPolynomial.eval_C] using hasFDerivAt_const a x
  | add q₁ q₂ h₁ h₂ =>
    have hlin : (∑ j : Fin m, MvPolynomial.eval x (MvPolynomial.pderiv j (q₁ + q₂)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) =
        (∑ j : Fin m, MvPolynomial.eval x (MvPolynomial.pderiv j q₁) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) +
        (∑ j : Fin m, MvPolynomial.eval x (MvPolynomial.pderiv j q₂) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [add_smul]
    rw [hlin]
    simpa only [map_add] using h₁.fun_add h₂
  | mul_X q i hq =>
    have hproj : HasFDerivAt (fun y : Fin m → ℝ ↦ y i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).hasFDerivAt
    have hmul := hq.mul hproj
    have hfun : (fun y : Fin m → ℝ ↦ MvPolynomial.eval y (q * MvPolynomial.X i)) =
        fun y ↦ MvPolynomial.eval y q * y i := by ext y; simp
    rw [hfun]
    refine hmul.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.eval_X, Finset.mul_sum]
    have hsplit : ∑ j : Fin m,
        (MvPolynomial.eval x (MvPolynomial.pderiv j q) * x i +
          MvPolynomial.eval x q * MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.X i))) *
            v j =
        (∑ j : Fin m, x i * (MvPolynomial.eval x (MvPolynomial.pderiv j q) * v j)) +
          ∑ j : Fin m,
            MvPolynomial.eval x q * MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.X i)) *
              v j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit]
    have hX : ∑ j : Fin m,
        MvPolynomial.eval x q * MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.X i)) *
          v j = MvPolynomial.eval x q * v i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hji), map_zero, mul_zero, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hX]
    ring

/-- **Analytic evaluation of `mvPolyLieDerivLinear`**: evaluating `mvPolyLieDerivLinear A p` at
`x` agrees with `Dynamics.koopmanLieDeriv (A *ᵥ ·) (fun y ↦ p.eval y) x`. -/
@[simp, grind =]
theorem eval_mvPolyLieDerivLinear {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (p : MvPolynomial (Fin m) ℝ) (x : Fin m → ℝ) :
    MvPolynomial.eval x (mvPolyLieDerivLinear A p) =
      Dynamics.koopmanLieDeriv (A *ᵥ ·) (fun y ↦ MvPolynomial.eval y p) x := by
  rw [Dynamics.koopmanLieDeriv_apply, (hasFDerivAt_mvPolynomial_eval p x).fderiv,
    mvPolyLieDerivLinear_def, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_mul, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct]

/-- **Total-degree invariance under linear vector fields**:
`(mvPolyLieDerivLinear A p).totalDegree ≤ p.totalDegree`. -/
theorem totalDegree_mvPolyLieDerivLinear_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (p : MvPolynomial (Fin m) ℝ) :
    (mvPolyLieDerivLinear A p).totalDegree ≤ p.totalDegree := by
  rw [mvPolyLieDerivLinear_def]
  refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
  by_cases h0 : MvPolynomial.pderiv j p = 0
  · simp [h0]
  · have hlin_deg : (∑ k : Fin m, MvPolynomial.C (A j k) * MvPolynomial.X k).totalDegree ≤ 1 :=
      MvPolynomial.totalDegree_finsetSum_le fun k _ ↦
        (MvPolynomial.totalDegree_mul _ _).trans
          (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
    have hpderiv_deg : (MvPolynomial.pderiv j p).totalDegree + 1 ≤ p.totalDegree := by
      have hnonempty : (MvPolynomial.pderiv j p).support.Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hemp
        apply h0
        ext d
        by_contra hcd
        have hmem : d ∈ (MvPolynomial.pderiv j p).support := MvPolynomial.mem_support_iff.mpr hcd
        rw [hemp] at hmem
        exact Finset.notMem_empty d hmem
      obtain ⟨d₀, hd₀⟩ := hnonempty
      have hsup : ∀ d ∈ (MvPolynomial.pderiv j p).support,
          d.sum (fun _ e ↦ e) + 1 ≤ p.totalDegree := fun d hd ↦ by
        have hne : (MvPolynomial.pderiv j p).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
        rw [MvPolynomial.coeff_pderiv] at hne
        have hp_mem : d + Finsupp.single j 1 ∈ p.support :=
          MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
        have hdeg := MvPolynomial.le_totalDegree hp_mem
        rwa [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl] at hdeg
      have hp_pos : 1 ≤ p.totalDegree := (Nat.le_add_left 1 _).trans (hsup d₀ hd₀)
      have hle_sub : (MvPolynomial.pderiv j p).totalDegree ≤ p.totalDegree - 1 := by
        rw [MvPolynomial.totalDegree]
        exact Finset.sup_le fun d hd ↦ Nat.le_sub_of_add_le (hsup d hd)
      omega
    exact (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add_left hlin_deg _).trans
      hpderiv_deg)

end MultivariateLebesgueLegendre

end Polynomial

/-! ### 3. Galerkin Koopman Matrix, Eigendecomposition, and Linear-ODE Exactness -/

namespace Dynamics

section GalerkinProjection

/-- Finite-dimensional $L^2(\Omega)$ Galerkin Koopman generator matrix
`K_{i, j} = ∫ x in Ω, koopmanLieDeriv f (Φ i) x * Φ j x`. -/
@[expose] noncomputable def galerkinKoopmanMatrix {m n : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (Φ : Fin n → (Fin m → ℝ) → ℝ) (Ω : Set (Fin m → ℝ)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ x in Ω, koopmanLieDeriv f (Φ i) x * Φ j x

/-- Definitional formula for `Dynamics.galerkinKoopmanMatrix`. -/
theorem galerkinKoopmanMatrix_def {m n : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (Φ : Fin n → (Fin m → ℝ) → ℝ) (Ω : Set (Fin m → ℝ)) :
    galerkinKoopmanMatrix f Φ Ω =
      Matrix.of fun i j ↦ ∫ x in Ω, koopmanLieDeriv f (Φ i) x * Φ j x := rfl

/-- Entrywise formula for `Dynamics.galerkinKoopmanMatrix`. -/
@[simp, grind =]
theorem galerkinKoopmanMatrix_apply {m n : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (Φ : Fin n → (Fin m → ℝ) → ℝ) (Ω : Set (Fin m → ℝ)) (i j : Fin n) :
    galerkinKoopmanMatrix f Φ Ω i j = ∫ x in Ω, koopmanLieDeriv f (Φ i) x * Φ j x := rfl

/-- Finite-dimensional $L^2(\Omega)$ Galerkin observable projection matrix
`C_{i, j} = ∫ x in Ω, g i x * Φ j x`. -/
@[expose] noncomputable def galerkinObservableMatrix {m p n : ℕ} (g : Fin p → (Fin m → ℝ) → ℝ)
    (Φ : Fin n → (Fin m → ℝ) → ℝ) (Ω : Set (Fin m → ℝ)) : Matrix (Fin p) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ x in Ω, g i x * Φ j x

/-- Definitional formula for `Dynamics.galerkinObservableMatrix`. -/
theorem galerkinObservableMatrix_def {m p n : ℕ} (g : Fin p → (Fin m → ℝ) → ℝ)
    (Φ : Fin n → (Fin m → ℝ) → ℝ) (Ω : Set (Fin m → ℝ)) :
    galerkinObservableMatrix g Φ Ω = Matrix.of fun i j ↦ ∫ x in Ω, g i x * Φ j x := rfl

/-- Entrywise formula for `Dynamics.galerkinObservableMatrix`. -/
@[simp, grind =]
theorem galerkinObservableMatrix_apply {m p n : ℕ} (g : Fin p → (Fin m → ℝ) → ℝ)
    (Φ : Fin n → (Fin m → ℝ) → ℝ) (Ω : Set (Fin m → ℝ)) (i : Fin p) (j : Fin n) :
    galerkinObservableMatrix g Φ Ω i j = ∫ x in Ω, g i x * Φ j x := rfl

private lemma integrableOn_mul_of_orthonormal {m n : ℕ} {Φ : Fin n → (Fin m → ℝ) → ℝ}
    {Ω : Set (Fin m → ℝ)} (hCont : ∀ k : Fin n, Continuous (Φ k))
    (hOrth : ∀ i j : Fin n, ∫ x in Ω, Φ i x * Φ j x = if i = j then 1 else 0)
    (k j : Fin n) :
    IntegrableOn (fun x ↦ Φ k x * Φ j x) Ω volume := by
  have hsq : ∀ r : Fin n, Integrable (fun x ↦ Φ r x * Φ r x) (volume.restrict Ω) := fun r ↦ by
    by_contra hni
    have h0 : ∫ x in Ω, Φ r x * Φ r x = 0 := integral_undef hni
    have h1 : ∫ x in Ω, Φ r x * Φ r x = 1 := by simpa using hOrth r r
    linarith
  exact (hsq k |>.add (hsq j)).mono'
    (((hCont k).mul (hCont j)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
      have hnonneg : 0 ≤ (|Φ k x| - |Φ j x|) ^ 2 := sq_nonneg _
      have hab : 0 ≤ |Φ k x| * |Φ j x| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      have hsq_k : |Φ k x| ^ 2 = Φ k x * Φ k x := by rw [sq_abs, sq]
      have hsq_j : |Φ j x| ^ 2 = Φ j x * Φ j x := by rw [sq_abs, sq]
      linarith)

private lemma coeff_eq_integral_of_orthonormal_forall {m n : ℕ} {Φ : Fin n → (Fin m → ℝ) → ℝ}
    {Ω : Set (Fin m → ℝ)} {h : (Fin m → ℝ) → ℝ} {c : Fin n → ℝ}
    (hCont : ∀ k : Fin n, Continuous (Φ k))
    (hOrth : ∀ i j : Fin n, ∫ x in Ω, Φ i x * Φ j x = if i = j then 1 else 0)
    (hc : ∀ x : Fin m → ℝ, h x = ∑ k : Fin n, c k * Φ k x) (j : Fin n) :
    c j = ∫ x in Ω, h x * Φ j x := by
  have hrew : (fun x : Fin m → ℝ ↦ h x * Φ j x) =
      fun x ↦ ∑ k : Fin n, c k * (Φ k x * Φ j x) := by
    ext x
    rw [hc x, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew, integral_finsetSum Finset.univ fun k _ ↦
    (integrableOn_mul_of_orthonormal hCont hOrth k j).const_mul (c k)]
  simp_rw [integral_const_mul, hOrth]
  rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
    (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp

/-- **Orthonormal Galerkin Koopman coefficient recovery**: if `Φ` is continuous and
$L^2(\Omega)$-orthonormal on a measurable set `Ω`, and
`koopmanLieDeriv f (Φ i) x = ∑ k, c k * Φ k x` on `Ω`, then
`c j = galerkinKoopmanMatrix f Φ Ω i j`. -/
theorem galerkinKoopmanMatrix_eq_coeff {m n : ℕ} {f : (Fin m → ℝ) → (Fin m → ℝ)}
    {Φ : Fin n → (Fin m → ℝ) → ℝ} {Ω : Set (Fin m → ℝ)} {c : Fin n → ℝ} {i : Fin n}
    (hΩ : MeasurableSet Ω) (hCont : ∀ k : Fin n, Continuous (Φ k))
    (hOrth : ∀ r s : Fin n, ∫ x in Ω, Φ r x * Φ s x = if r = s then 1 else 0)
    (hc : ∀ x ∈ Ω, koopmanLieDeriv f (Φ i) x = ∑ k : Fin n, c k * Φ k x) (j : Fin n) :
    c j = galerkinKoopmanMatrix f Φ Ω i j := by
  rw [galerkinKoopmanMatrix_apply,
    setIntegral_congr_fun hΩ fun x hx ↦ by rw [hc x hx]]
  exact coeff_eq_integral_of_orthonormal_forall hCont hOrth (fun _ ↦ rfl) j

/-- **Orthonormal Galerkin observable coefficient recovery**: if `Φ` is continuous and
$L^2(\Omega)$-orthonormal on a measurable set `Ω`, and `g i x = ∑ k, d k * Φ k x` on `Ω`, then
`d j = galerkinObservableMatrix g Φ Ω i j`. -/
theorem galerkinObservableMatrix_eq_coeff {m p n : ℕ} {g : Fin p → (Fin m → ℝ) → ℝ}
    {Φ : Fin n → (Fin m → ℝ) → ℝ} {Ω : Set (Fin m → ℝ)} {d : Fin n → ℝ} {i : Fin p}
    (hΩ : MeasurableSet Ω) (hCont : ∀ k : Fin n, Continuous (Φ k))
    (hOrth : ∀ r s : Fin n, ∫ x in Ω, Φ r x * Φ s x = if r = s then 1 else 0)
    (hd : ∀ x ∈ Ω, g i x = ∑ k : Fin n, d k * Φ k x) (j : Fin n) :
    d j = galerkinObservableMatrix g Φ Ω i j := by
  rw [galerkinObservableMatrix_apply,
    setIntegral_congr_fun hΩ fun x hx ↦ by rw [hd x hx]]
  exact coeff_eq_integral_of_orthonormal_forall hCont hOrth (fun _ ↦ rfl) j

/-- **Exact Galerkin Koopman propagation on invariant dictionaries**: when `Φ` is differentiable,
$L^2(\Omega)$-orthonormal, and spans a `koopmanLieDeriv f`-invariant subspace, every global
solution `x` of `x' = f(x)` satisfies
`(fun i ↦ Φ i (x t)) = exp((t - t₀) • galerkinKoopmanMatrix f Φ Ω) *ᵥ (fun i ↦ Φ i (x t₀))`. -/
theorem galerkin_eq_exp_mulVec {m n : ℕ} {f : (Fin m → ℝ) → (Fin m → ℝ)}
    {Φ : Fin n → (Fin m → ℝ) → ℝ} {Ω : Set (Fin m → ℝ)} {x : ℝ → Fin m → ℝ}
    (hDiff : ∀ i : Fin n, Differentiable ℝ (Φ i))
    (hOrth : ∀ i j : Fin n, ∫ y in Ω, Φ i y * Φ j y = if i = j then 1 else 0)
    (hx : ∀ s : ℝ, HasDerivAt x (f (x s)) s)
    (hSpan : ∀ i : Fin n, ∃ c : Fin n → ℝ,
      ∀ y : Fin m → ℝ, koopmanLieDeriv f (Φ i) y = ∑ k : Fin n, c k * Φ k y)
    (t t₀ : ℝ) :
    (fun i ↦ Φ i (x t)) =
      NormedSpace.exp ((t - t₀) • galerkinKoopmanMatrix f Φ Ω) *ᵥ (fun i ↦ Φ i (x t₀)) := by
  have hCont : ∀ k : Fin n, Continuous (Φ k) := fun k ↦ (hDiff k).continuous
  refine eq_exp_smul_mulVec_of_koopmanLieDeriv (Φ := fun z i ↦ Φ i z) hx
    (differentiable_pi.mpr hDiff) (fun y i ↦ ?_) t t₀
  obtain ⟨c, hc⟩ := hSpan i
  rw [hc y]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_eq_integral_of_orthonormal_forall hCont hOrth hc k, galerkinKoopmanMatrix_apply]

/-- **Spectral / similarity decomposition of Galerkin observable trajectories**: under the
hypotheses of `galerkin_eq_exp_mulVec`, if each observable `g i` lies in `span(Φ)` and
`V * galerkinKoopmanMatrix f Φ Ω = Λ * V` with `IsUnit V`, then `(fun i ↦ g i (x t))` equals
`(galerkinObservableMatrix g Φ Ω * V⁻¹ * exp((t - t₀) • Λ) * V) *ᵥ Φ(x t₀)`. -/
theorem galerkin_observable_eigendecomp {m p n : ℕ} {f : (Fin m → ℝ) → (Fin m → ℝ)}
    {Φ : Fin n → (Fin m → ℝ) → ℝ} {g : Fin p → (Fin m → ℝ) → ℝ} {Ω : Set (Fin m → ℝ)}
    {x : ℝ → Fin m → ℝ} {V Λ : Matrix (Fin n) (Fin n) ℝ}
    (hDiff : ∀ i : Fin n, Differentiable ℝ (Φ i))
    (hOrth : ∀ i j : Fin n, ∫ y in Ω, Φ i y * Φ j y = if i = j then 1 else 0)
    (hx : ∀ s : ℝ, HasDerivAt x (f (x s)) s)
    (hSpan : ∀ i : Fin n, ∃ c : Fin n → ℝ,
      ∀ y : Fin m → ℝ, koopmanLieDeriv f (Φ i) y = ∑ k : Fin n, c k * Φ k y)
    (hgSpan : ∀ i : Fin p, ∃ d : Fin n → ℝ, ∀ y : Fin m → ℝ, g i y = ∑ k : Fin n, d k * Φ k y)
    (hSim : V * galerkinKoopmanMatrix f Φ Ω = Λ * V) (hV : IsUnit V) (t t₀ : ℝ) :
    (fun i ↦ g i (x t)) =
      (galerkinObservableMatrix g Φ Ω * V⁻¹ * NormedSpace.exp ((t - t₀) • Λ) * V) *ᵥ
        (fun i ↦ Φ i (x t₀)) := by
  have hCont : ∀ k : Fin n, Continuous (Φ k) := fun k ↦ (hDiff k).continuous
  have hg_eq : (fun i ↦ g i (x t)) = galerkinObservableMatrix g Φ Ω *ᵥ (fun k ↦ Φ k (x t)) := by
    ext i
    obtain ⟨d, hd⟩ := hgSpan i
    rw [hd (x t)]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_eq_integral_of_orthonormal_forall hCont hOrth hd k, galerkinObservableMatrix_apply]
  have hV_det : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  have hK : galerkinKoopmanMatrix f Φ Ω = V⁻¹ * Λ * V := by
    calc
      galerkinKoopmanMatrix f Φ Ω = (V⁻¹ * V) * galerkinKoopmanMatrix f Φ Ω := by
        rw [Matrix.nonsing_inv_mul V hV_det, Matrix.one_mul]
      _ = V⁻¹ * (V * galerkinKoopmanMatrix f Φ Ω) := by rw [Matrix.mul_assoc]
      _ = V⁻¹ * (Λ * V) := by rw [hSim]
      _ = V⁻¹ * Λ * V := by rw [Matrix.mul_assoc]
  have hexp_K : NormedSpace.exp ((t - t₀) • galerkinKoopmanMatrix f Φ Ω) =
      V⁻¹ * NormedSpace.exp ((t - t₀) • Λ) * V := by
    have hsmul : (t - t₀) • galerkinKoopmanMatrix f Φ Ω = V⁻¹ * ((t - t₀) • Λ) * V := by
      rw [hK, Matrix.mul_smul, Matrix.smul_mul]
    rw [hsmul, Matrix.exp_conj' V ((t - t₀) • Λ) hV]
  rw [hg_eq, galerkin_eq_exp_mulVec hDiff hOrth hx hSpan t t₀, hexp_K, Matrix.mulVec_mulVec]
  simp [Matrix.mul_assoc]

/-- **Exactness of Multivariate Legendre–Galerkin Koopman Approximation on Linear ODEs**:
for any linear vector field `y ↦ A *ᵥ y` on `Fin m → ℝ`, truncation degree `D ≥ 1`, and bijection
`e : Fin n ≃ {α // α ∈ MvPolynomial.principalLatticeFinset m D}` indexing
`Φ k := Polynomial.tensorLebesgueLegendreFun (e k).val` on `Ω := Polynomial.unitCube m` with
full-state coordinate observable `g i y := y i`, every solution `x : ℝ → Fin m → ℝ` of
`x' = A *ᵥ x` satisfies both the exact Legendre–Galerkin Koopman reconstruction formula and the
state-space matrix exponential formula `x t = NormedSpace.exp ((t - t₀) • A) *ᵥ x t₀`. -/
theorem legendreGalerkin_linear_exact {m D n : ℕ} (hD : 1 ≤ D) (A : Matrix (Fin m) (Fin m) ℝ)
    (e : Fin n ≃ {α : Fin m → ℕ // α ∈ MvPolynomial.principalLatticeFinset m D})
    {x : ℝ → Fin m → ℝ} (hx : ∀ s : ℝ, HasDerivAt x (A *ᵥ x s) s) (t t₀ : ℝ) :
    let Φ : Fin n → (Fin m → ℝ) → ℝ := fun k ↦ Polynomial.tensorLebesgueLegendreFun (e k).val
    let g : Fin m → (Fin m → ℝ) → ℝ := fun i y ↦ y i
    let Ω : Set (Fin m → ℝ) := Polynomial.unitCube m
    x t = galerkinObservableMatrix g Φ Ω *ᵥ
        (NormedSpace.exp ((t - t₀) • galerkinKoopmanMatrix (A *ᵥ ·) Φ Ω) *ᵥ
          (fun k ↦ Φ k (x t₀))) ∧
      x t = NormedSpace.exp ((t - t₀) • A) *ᵥ x t₀ := by
  intro Φ g Ω
  refine ⟨?_, eq_exp_smul_mulVec_of_hasDerivAt hx t t₀⟩
  have hDiff : ∀ k : Fin n, Differentiable ℝ (Φ k) :=
    fun k ↦ Polynomial.differentiable_tensorLebesgueLegendreFun (e k).val
  have hCont : ∀ k : Fin n, Continuous (Φ k) := fun k ↦ (hDiff k).continuous
  have hOrth : ∀ k₁ k₂ : Fin n, ∫ y in Ω, Φ k₁ y * Φ k₂ y = if k₁ = k₂ then 1 else 0 := by
    intro k₁ k₂
    rw [Polynomial.integral_tensorLebesgueLegendreFun_mul]
    have heq : ((e k₁).val = (e k₂).val) ↔ (k₁ = k₂) :=
      ⟨fun h ↦ e.injective (Subtype.ext h), fun h ↦ by rw [h]⟩
    simp [heq]
  have hSpan : ∀ k : Fin n, ∃ c : Fin n → ℝ,
      ∀ y : Fin m → ℝ, koopmanLieDeriv (A *ᵥ ·) (Φ k) y = ∑ r : Fin n, c r * Φ r y := by
    intro k
    let p := Polynomial.tensorLebesgueLegendrePoly (e k).val
    have hp_deg : p.totalDegree ≤ D :=
      (Polynomial.totalDegree_tensorLebesgueLegendrePoly_le (e k).val).trans
        (MvPolynomial.mem_principalLatticeFinset_iff.mp (e k).property)
    let q := Polynomial.mvPolyLieDerivLinear A p
    have hq_deg : q.totalDegree ≤ D :=
      (Polynomial.totalDegree_mvPolyLieDerivLinear_le A p).trans hp_deg
    obtain ⟨c₀, hc₀⟩ := Polynomial.exists_eq_sum_tensorLebesgueLegendrePoly hq_deg
    refine ⟨fun r ↦ c₀ (e r).val, fun y ↦ ?_⟩
    have hΦ_eq : Φ k = fun z ↦ MvPolynomial.eval z p := by
      ext z; exact (Polynomial.eval_tensorLebesgueLegendrePoly (e k).val z).symm
    rw [hΦ_eq, ← Polynomial.eval_mvPolyLieDerivLinear A p y]
    change MvPolynomial.eval y q = ∑ r : Fin n, c₀ (e r).val * Φ r y
    rw [hc₀, map_sum, ← Finset.sum_coe_sort (MvPolynomial.principalLatticeFinset m D)]
    simp only [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C,
      Polynomial.eval_tensorLebesgueLegendrePoly]
    exact (Fintype.sum_equiv e _ _ fun r ↦ rfl).symm
  have hg_eq : x t = galerkinObservableMatrix g Φ Ω *ᵥ (fun r ↦ Φ r (x t)) := by
    ext i
    let r₀ : Fin n := e.symm ⟨Pi.single i 1, Polynomial.single_one_mem_principalLatticeFinset i hD⟩
    have hd : ∀ y : Fin m → ℝ,
        g i y = ∑ r : Fin n, (if r = r₀ then Real.sqrt ((2 : ℝ) ^ m / 3) else 0) * Φ r y := by
      intro y
      rw [Finset.sum_eq_single r₀ (fun r _ hr ↦ by simp [hr])
        (fun hr₀ ↦ absurd (Finset.mem_univ r₀) hr₀)]
      simp only [↓reduceIte]
      have hΦr₀ : Φ r₀ y = Polynomial.tensorLebesgueLegendreFun (Pi.single i 1) y := by
        dsimp only [Φ, r₀]
        rw [Equiv.apply_symm_apply]
      rw [hΦr₀, ← Polynomial.coord_eq_smul_tensorLebesgueLegendreFun i y]
    change g i (x t) = (galerkinObservableMatrix g Φ Ω *ᵥ (fun r ↦ Φ r (x t))) i
    rw [hd (x t)]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [coeff_eq_integral_of_orthonormal_forall hCont hOrth hd r, galerkinObservableMatrix_apply]
  rw [hg_eq, galerkin_eq_exp_mulVec hDiff hOrth hx hSpan t t₀]

/-- Canonical `Fin ((m + D).choose D)`-indexed tensor Lebesgue-Legendre dictionary on `[-1, 1]^m`
for total degree `≤ D`. -/
@[expose] noncomputable def legendreGalerkinBasis (m D : ℕ) :
    Fin ((m + D).choose D) → (Fin m → ℝ) → ℝ :=
  let e : Fin ((m + D).choose D) ≃ MvPolynomial.PrincipalLattice m D :=
    (Fintype.equivFinOfCardEq (MvPolynomial.card_principalLattice m D)).symm
  fun k ↦ Polynomial.tensorLebesgueLegendreFun (e k).val

/-- Definitional formula for `Dynamics.legendreGalerkinBasis`. -/
theorem legendreGalerkinBasis_def (m D : ℕ) :
    legendreGalerkinBasis m D =
      fun k ↦ Polynomial.tensorLebesgueLegendreFun
        (((Fintype.equivFinOfCardEq (MvPolynomial.card_principalLattice m D)).symm k).val) := rfl

/-- Pointwise evaluation formula for `Dynamics.legendreGalerkinBasis`. -/
@[simp, grind =]
theorem legendreGalerkinBasis_apply (m D : ℕ) (k : Fin ((m + D).choose D)) (x : Fin m → ℝ) :
    legendreGalerkinBasis m D k x =
      Polynomial.tensorLebesgueLegendreFun
        (((Fintype.equivFinOfCardEq (MvPolynomial.card_principalLattice m D)).symm k).val) x := rfl

/-- Canonical specialization of `legendreGalerkin_linear_exact` using `legendreGalerkinBasis m D`
of dimension `(m + D).choose D`. -/
theorem legendreGalerkin_linear_exact_canonical {m D : ℕ} (hD : 1 ≤ D)
    (A : Matrix (Fin m) (Fin m) ℝ) {x : ℝ → Fin m → ℝ}
    (hx : ∀ s : ℝ, HasDerivAt x (A *ᵥ x s) s) (t t₀ : ℝ) :
    let Φ := legendreGalerkinBasis m D
    let g : Fin m → (Fin m → ℝ) → ℝ := fun i y ↦ y i
    let Ω : Set (Fin m → ℝ) := Polynomial.unitCube m
    x t = galerkinObservableMatrix g Φ Ω *ᵥ
        (NormedSpace.exp ((t - t₀) • galerkinKoopmanMatrix (A *ᵥ ·) Φ Ω) *ᵥ
          (fun k ↦ Φ k (x t₀))) ∧
      x t = NormedSpace.exp ((t - t₀) • A) *ᵥ x t₀ := by
  let e₀ : Fin ((m + D).choose D) ≃ MvPolynomial.PrincipalLattice m D :=
    (Fintype.equivFinOfCardEq (MvPolynomial.card_principalLattice m D)).symm
  let eSub : MvPolynomial.PrincipalLattice m D ≃
      {α : Fin m → ℕ // α ∈ MvPolynomial.principalLatticeFinset m D} :=
    { toFun := fun α ↦ ⟨α.val, MvPolynomial.mem_principalLatticeFinset_iff.mpr α.property⟩
      invFun := fun α ↦ ⟨α.val, MvPolynomial.mem_principalLatticeFinset_iff.mp α.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact legendreGalerkin_linear_exact hD A (e₀.trans eSub) hx t t₀

end GalerkinProjection

/-! ### 4. Concrete Planar Harmonic Oscillator and Degree-Zero Sharpness Witnesses -/

section Witnesses

/-- State-transition generator matrix `!![0, 1; -1, 0]` of the planar harmonic oscillator
`x₀' = x₁, x₁' = -x₀`. -/
@[expose] def harmonicOscMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -1, 0]

/-- Definitional formula for `Dynamics.harmonicOscMatrix`. -/
theorem harmonicOscMatrix_def : harmonicOscMatrix = !![0, 1; -1, 0] := rfl

/-- Entrywise evaluation of `Dynamics.harmonicOscMatrix`. -/
@[simp, grind =]
theorem harmonicOscMatrix_apply (i j : Fin 2) :
    harmonicOscMatrix i j = !![0, 1; -1, 0] i j := rfl

/-- Explicit enumeration `(0, 0), (1, 0), (0, 1)` of the planar degree-`≤ 1` multi-index lattice. -/
@[expose] def harmonicOscMultiIndex : Fin 3 → Fin 2 → ℕ
  | 0 => ![0, 0]
  | 1 => ![1, 0]
  | 2 => ![0, 1]

/-- Definitional formula for `Dynamics.harmonicOscMultiIndex`. -/
theorem harmonicOscMultiIndex_def (k : Fin 3) :
    harmonicOscMultiIndex k = match k with | 0 => ![0, 0] | 1 => ![1, 0] | 2 => ![0, 1] := rfl

/-- Ordered degree-`≤ 1` Lebesgue-orthonormal tensor Legendre dictionary on `[-1, 1]^2`
corresponding to multi-indices `(0, 0), (1, 0), (0, 1)`. -/
@[expose] noncomputable def harmonicOscBasis (k : Fin 3) (x : Fin 2 → ℝ) : ℝ :=
  Polynomial.tensorLebesgueLegendreFun (harmonicOscMultiIndex k) x

/-- Definitional formula for `Dynamics.harmonicOscBasis`. -/
theorem harmonicOscBasis_def :
    harmonicOscBasis =
      fun k x ↦ Polynomial.tensorLebesgueLegendreFun (harmonicOscMultiIndex k) x := rfl

/-- Pointwise evaluation formula for `Dynamics.harmonicOscBasis`. -/
@[simp, grind =]
theorem harmonicOscBasis_apply (k : Fin 3) (x : Fin 2 → ℝ) :
    harmonicOscBasis k x = Polynomial.tensorLebesgueLegendreFun (harmonicOscMultiIndex k) x := rfl

private lemma harmonicOscMultiIndex_injective : Function.Injective harmonicOscMultiIndex := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [harmonicOscMultiIndex] at hij ⊢

private noncomputable def harmonicOscEquiv :
    Fin 3 ≃ {α : Fin 2 → ℕ // α ∈ MvPolynomial.principalLatticeFinset 2 1} := by
  refine Equiv.ofBijective
    (fun k ↦ ⟨harmonicOscMultiIndex k, by
      fin_cases k <;>
        simp [harmonicOscMultiIndex, MvPolynomial.mem_principalLatticeFinset_iff,
          Fin.sum_univ_two]⟩) ?_
  have hcard : Fintype.card (Fin 3) =
      Fintype.card {α : Fin 2 → ℕ // α ∈ MvPolynomial.principalLatticeFinset 2 1} := by
    rw [Fintype.card_fin, Fintype.card_coe, MvPolynomial.card_principalLatticeFinset]
    decide
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun i j h ↦ harmonicOscMultiIndex_injective (congrArg Subtype.val h), hcard⟩

private lemma harmonicOscEquiv_coe (k : Fin 3) :
    (harmonicOscEquiv k).val = harmonicOscMultiIndex k := by
  simp [harmonicOscEquiv]

private lemma harmonicOscBasis_zero (x : Fin 2 → ℝ) :
    harmonicOscBasis 0 x = 1 / 2 := by
  rw [harmonicOscBasis_apply, Polynomial.tensorLebesgueLegendreFun_apply, Fin.prod_univ_two]
  change Polynomial.lebesgueLegendreFun 0 (x 0) * Polynomial.lebesgueLegendreFun 0 (x 1) = 1 / 2
  rw [Polynomial.lebesgueLegendreFun_zero, Polynomial.lebesgueLegendreFun_zero,
    Real.mul_self_sqrt (by positivity)]

private lemma harmonicOscBasis_one (x : Fin 2 → ℝ) :
    harmonicOscBasis 1 x = (Real.sqrt 3 / 2) * x 0 := by
  have h : x 0 = Real.sqrt ((2 : ℝ) ^ 2 / 3) * harmonicOscBasis 1 x := by
    have hidx : harmonicOscMultiIndex 1 = Pi.single 0 1 := by
      ext j; fin_cases j <;> rfl
    simpa only [harmonicOscBasis_apply, hidx] using
      Polynomial.coord_eq_smul_tensorLebesgueLegendreFun (0 : Fin 2) x
  have hsq : Real.sqrt ((2 : ℝ) ^ 2 / 3) = 2 / Real.sqrt 3 := by
    rw [Real.sqrt_div (by positivity), show (2 : ℝ) ^ 2 = 4 by norm_num,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]]
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  rw [hsq] at h
  calc
    harmonicOscBasis 1 x = (Real.sqrt 3 / 2) * ((2 / Real.sqrt 3) * harmonicOscBasis 1 x) := by
      field_simp [hs3]
    _ = (Real.sqrt 3 / 2) * x 0 := by rw [← h]

private lemma harmonicOscBasis_two (x : Fin 2 → ℝ) :
    harmonicOscBasis 2 x = (Real.sqrt 3 / 2) * x 1 := by
  have h : x 1 = Real.sqrt ((2 : ℝ) ^ 2 / 3) * harmonicOscBasis 2 x := by
    have hidx : harmonicOscMultiIndex 2 = Pi.single 1 1 := by
      ext j; fin_cases j <;> rfl
    simpa only [harmonicOscBasis_apply, hidx] using
      Polynomial.coord_eq_smul_tensorLebesgueLegendreFun (1 : Fin 2) x
  have hsq : Real.sqrt ((2 : ℝ) ^ 2 / 3) = 2 / Real.sqrt 3 := by
    rw [Real.sqrt_div (by positivity), show (2 : ℝ) ^ 2 = 4 by norm_num,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]]
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  rw [hsq] at h
  calc
    harmonicOscBasis 2 x = (Real.sqrt 3 / 2) * ((2 / Real.sqrt 3) * harmonicOscBasis 2 x) := by
      field_simp [hs3]
    _ = (Real.sqrt 3 / 2) * x 1 := by rw [← h]

private lemma harmonicOscBasis_orthonormal (i j : Fin 3) :
    ∫ x in Polynomial.unitCube 2, harmonicOscBasis i x * harmonicOscBasis j x =
      if i = j then 1 else 0 := by
  simp_rw [harmonicOscBasis_apply]
  rw [Polynomial.integral_tensorLebesgueLegendreFun_mul]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, harmonicOscMultiIndex_injective.ne hij]

private lemma continuous_harmonicOscBasis (k : Fin 3) : Continuous (harmonicOscBasis k) :=
  Polynomial.continuous_tensorLebesgueLegendreFun (harmonicOscMultiIndex k)

/-- **Explicit `3 × 3` Galerkin Koopman matrix of the planar harmonic oscillator** on `[-1, 1]^2`
in the degree-`≤ 1` Lebesgue-orthonormal Legendre basis:
`!![0, 0, 0; 0, 0, 1; 0, -1, 0]`. -/
theorem galerkinKoopmanMatrix_harmonicOsc :
    galerkinKoopmanMatrix (harmonicOscMatrix *ᵥ ·) harmonicOscBasis (Polynomial.unitCube 2) =
      !![0, 0, 0; 0, 0, 1; 0, -1, 0] := by
  have hΩ := Polynomial.measurableSet_unitCube 2
  have hvf : ∀ x : Fin 2 → ℝ, (harmonicOscMatrix *ᵥ x) 0 = x 1 ∧
      (harmonicOscMatrix *ᵥ x) 1 = -x 0 := fun x ↦ by
    simp [harmonicOscMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hL0 : ∀ x ∈ Polynomial.unitCube 2,
      koopmanLieDeriv (harmonicOscMatrix *ᵥ ·) (harmonicOscBasis 0) x =
        ∑ k : Fin 3, (![0, 0, 0] : Fin 3 → ℝ) k * harmonicOscBasis k x := by
    intro x _
    have hfun : harmonicOscBasis 0 = fun _ ↦ (1 / 2 : ℝ) := funext harmonicOscBasis_zero
    rw [hfun, koopmanLieDeriv_const, Fin.sum_univ_three]
    change (0 : ℝ) = 0 * harmonicOscBasis 0 x + 0 * harmonicOscBasis 1 x + 0 * harmonicOscBasis 2 x
    ring
  have hL1 : ∀ x ∈ Polynomial.unitCube 2,
      koopmanLieDeriv (harmonicOscMatrix *ᵥ ·) (harmonicOscBasis 1) x =
        ∑ k : Fin 3, (![0, 0, 1] : Fin 3 → ℝ) k * harmonicOscBasis k x := by
    intro x _
    have hfun : harmonicOscBasis 1 = fun y : Fin 2 → ℝ ↦ (Real.sqrt 3 / 2) * y 0 :=
      funext harmonicOscBasis_one
    have hfderiv : HasFDerivAt (fun y : Fin 2 → ℝ ↦ (Real.sqrt 3 / 2) * y 0)
        ((Real.sqrt 3 / 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt).const_mul
        (Real.sqrt 3 / 2)
    rw [hfun, koopmanLieDeriv_apply, hfderiv.fderiv, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, (hvf x).1, Fin.sum_univ_three]
    change (Real.sqrt 3 / 2) * x 1 =
      0 * harmonicOscBasis 0 x + 0 * harmonicOscBasis 1 x + 1 * harmonicOscBasis 2 x
    rw [harmonicOscBasis_two]
    ring
  have hL2 : ∀ x ∈ Polynomial.unitCube 2,
      koopmanLieDeriv (harmonicOscMatrix *ᵥ ·) (harmonicOscBasis 2) x =
        ∑ k : Fin 3, (![0, -1, 0] : Fin 3 → ℝ) k * harmonicOscBasis k x := by
    intro x _
    have hfun : harmonicOscBasis 2 = fun y : Fin 2 → ℝ ↦ (Real.sqrt 3 / 2) * y 1 :=
      funext harmonicOscBasis_two
    have hfderiv : HasFDerivAt (fun y : Fin 2 → ℝ ↦ (Real.sqrt 3 / 2) * y 1)
        ((Real.sqrt 3 / 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt).const_mul
        (Real.sqrt 3 / 2)
    rw [hfun, koopmanLieDeriv_apply, hfderiv.fderiv, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, (hvf x).2, Fin.sum_univ_three]
    change (Real.sqrt 3 / 2) * (-x 0) =
      0 * harmonicOscBasis 0 x + (-1) * harmonicOscBasis 1 x + 0 * harmonicOscBasis 2 x
    rw [harmonicOscBasis_one]
    ring
  ext i j
  fin_cases i
  · exact (galerkinKoopmanMatrix_eq_coeff hΩ continuous_harmonicOscBasis
        harmonicOscBasis_orthonormal hL0 j).symm.trans (by fin_cases j <;> rfl)
  · exact (galerkinKoopmanMatrix_eq_coeff hΩ continuous_harmonicOscBasis
        harmonicOscBasis_orthonormal hL1 j).symm.trans (by fin_cases j <;> rfl)
  · exact (galerkinKoopmanMatrix_eq_coeff hΩ continuous_harmonicOscBasis
        harmonicOscBasis_orthonormal hL2 j).symm.trans (by fin_cases j <;> rfl)

/-- **Explicit `2 × 3` Galerkin observable projection matrix** of the state coordinates on
`[-1, 1]^2` in `harmonicOscBasis`: `!![0, 2 / √3, 0; 0, 0, 2 / √3]`. -/
theorem galerkinObservableMatrix_harmonicOsc :
    galerkinObservableMatrix (fun (i : Fin 2) (x : Fin 2 → ℝ) ↦ x i) harmonicOscBasis
        (Polynomial.unitCube 2) =
      !![0, 2 / Real.sqrt 3, 0; 0, 0, 2 / Real.sqrt 3] := by
  have hΩ := Polynomial.measurableSet_unitCube 2
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hg0 : ∀ x ∈ Polynomial.unitCube 2,
      x 0 = ∑ k : Fin 3, (![0, 2 / Real.sqrt 3, 0] : Fin 3 → ℝ) k * harmonicOscBasis k x := by
    intro x _
    rw [Fin.sum_univ_three]
    change x 0 =
      0 * harmonicOscBasis 0 x + (2 / Real.sqrt 3) * harmonicOscBasis 1 x +
        0 * harmonicOscBasis 2 x
    rw [harmonicOscBasis_one]
    field_simp [hs3]; ring
  have hg1 : ∀ x ∈ Polynomial.unitCube 2,
      x 1 = ∑ k : Fin 3, (![0, 0, 2 / Real.sqrt 3] : Fin 3 → ℝ) k * harmonicOscBasis k x := by
    intro x _
    rw [Fin.sum_univ_three]
    change x 1 =
      0 * harmonicOscBasis 0 x + 0 * harmonicOscBasis 1 x +
        (2 / Real.sqrt 3) * harmonicOscBasis 2 x
    rw [harmonicOscBasis_two]
    field_simp [hs3]; ring
  ext i j
  fin_cases i
  · exact (galerkinObservableMatrix_eq_coeff (g := fun (r : Fin 2) (y : Fin 2 → ℝ) ↦ y r) (i := 0)
        hΩ continuous_harmonicOscBasis harmonicOscBasis_orthonormal hg0 j).symm.trans
        (by fin_cases j <;> rfl)
  · exact (galerkinObservableMatrix_eq_coeff (g := fun (r : Fin 2) (y : Fin 2 → ℝ) ↦ y r) (i := 1)
        hΩ continuous_harmonicOscBasis harmonicOscBasis_orthonormal hg1 j).symm.trans
        (by fin_cases j <;> rfl)

/-- **Exact trigonometric harmonic-oscillator Galerkin reconstruction**: for any initial state
`![a, b] : Fin 2 → ℝ`, the trajectory `s ↦ ![a * cos s + b * sin s, -a * sin s + b * cos s]`
solves `x' = harmonicOscMatrix *ᵥ x` and is reconstructed without error by the `3 × 3`
Legendre–Galerkin Koopman operator for all `t : ℝ`. -/
theorem harmonicOsc_galerkin_exact (a b t : ℝ) :
    let x : ℝ → Fin 2 → ℝ :=
      fun s ↦ ![a * Real.cos s + b * Real.sin s, -a * Real.sin s + b * Real.cos s]
    x t = !![0, 2 / Real.sqrt 3, 0; 0, 0, 2 / Real.sqrt 3] *ᵥ
      (NormedSpace.exp (t • !![(0 : ℝ), 0, 0; 0, 0, 1; 0, -1, 0]) *ᵥ
        (fun k ↦ harmonicOscBasis k ![a, b])) := by
  intro x
  have hx : ∀ s : ℝ, HasDerivAt x (harmonicOscMatrix *ᵥ x s) s := fun s ↦ by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · have hd := ((Real.hasDerivAt_cos s).const_mul a).add ((Real.hasDerivAt_sin s).const_mul b)
      exact hd.congr_deriv (by
        simp [x, harmonicOscMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    · have hd := ((Real.hasDerivAt_sin s).const_mul (-a)).add ((Real.hasDerivAt_cos s).const_mul b)
      exact hd.congr_deriv (by
        simp [x, harmonicOscMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring)
  have hexact := (legendreGalerkin_linear_exact (by decide : 1 ≤ 1) harmonicOscMatrix
    harmonicOscEquiv hx t 0).1
  have hx0 : x 0 = ![a, b] := by
    ext i; fin_cases i <;> simp [x]
  have hΦ : (fun k ↦ Polynomial.tensorLebesgueLegendreFun (harmonicOscEquiv k).val) =
      harmonicOscBasis := by
    ext k y
    rw [harmonicOscEquiv_coe, harmonicOscBasis_apply]
  have hΦ_pt : (fun k ↦ Polynomial.tensorLebesgueLegendreFun (harmonicOscEquiv k).val (x 0)) =
      fun k ↦ harmonicOscBasis k ![a, b] := by
    ext k
    rw [hx0, harmonicOscEquiv_coe, harmonicOscBasis_apply]
  simpa only [hΦ, hΦ_pt, sub_zero, galerkinKoopmanMatrix_harmonicOsc,
    galerkinObservableMatrix_harmonicOsc] using hexact

/-- **Degree-zero sharpness (`1 ≤ D` cannot be dropped in `legendreGalerkin_linear_exact`)**:
at truncation degree `D = 0` in dimension `m = 1` with `A = !![1]` and trajectory `x(s) = ![e^s]`,
the Galerkin observable matrix vanishes identically by oddness on `[-1, 1]`, so the degree-0
Galerkin reconstruction equals `0 ≠ x(0)`. -/
theorem exists_degree_zero_galerkin_ne_trajectory :
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let Φ := legendreGalerkinBasis 1 0
    let g : Fin 1 → (Fin 1 → ℝ) → ℝ := fun i y ↦ y i
    let Ω : Set (Fin 1 → ℝ) := Polynomial.unitCube 1
    let x : ℝ → Fin 1 → ℝ := fun s ↦ ![Real.exp s]
    (∀ s : ℝ, HasDerivAt x (A *ᵥ x s) s) ∧
      galerkinObservableMatrix g Φ Ω *ᵥ
        (NormedSpace.exp (((0 : ℝ) - 0) • galerkinKoopmanMatrix (A *ᵥ ·) Φ Ω) *ᵥ
          (fun k ↦ Φ k (x 0))) ≠ x 0 := by
  intro A Φ g Ω x
  refine ⟨fun s ↦ ?_, ?_⟩
  · rw [hasDerivAt_pi]
    intro i
    fin_cases i
    exact (Real.hasDerivAt_exp s).congr_deriv (by
      simp [x, A, Matrix.mulVec, dotProduct])
  · have hC : galerkinObservableMatrix g Φ Ω = 0 := by
      let k₀ : Fin ((1 + 0).choose 0) := ⟨0, by decide⟩
      have hc1 : (1 + 0).choose 0 = 1 := rfl
      ext i j
      have hi : i = 0 := Fin.ext (by omega)
      have hj : j = k₀ := Fin.ext (by have := j.isLt; omega)
      subst hi hj
      rw [galerkinObservableMatrix_apply]
      change ∫ y in Ω, g 0 y * Φ k₀ y = 0
      have hα :
          ((Fintype.equivFinOfCardEq (MvPolynomial.card_principalLattice 1 0)).symm k₀).val =
            0 := by
        ext r
        have hle :=
          ((Fintype.equivFinOfCardEq (MvPolynomial.card_principalLattice 1 0)).symm k₀).property
        fin_cases r
        simpa using hle
      have hΦ0 : ∀ y : Fin 1 → ℝ, Φ k₀ y = Real.sqrt (1 / 2) := fun y ↦ by
        dsimp only [Φ]
        rw [legendreGalerkinBasis_apply, hα, Polynomial.tensorLebesgueLegendreFun_zero, pow_one]
      have hint : ∫ y in Ω, g 0 y * Φ k₀ y =
          (Real.sqrt (1 / 2) / (Real.sqrt (3 / 2) * Real.sqrt (1 / 2))) *
            (∫ y in Ω, Polynomial.tensorLebesgueLegendreFun ![1] y *
              Polynomial.tensorLebesgueLegendreFun ![0] y) := by
        have hrew : (fun y : Fin 1 → ℝ ↦ g 0 y * Φ k₀ y) =
            fun y ↦ (Real.sqrt (1 / 2) / (Real.sqrt (3 / 2) * Real.sqrt (1 / 2))) *
              (Polynomial.tensorLebesgueLegendreFun ![1] y *
                Polynomial.tensorLebesgueLegendreFun ![0] y) := by
          ext y
          rw [hΦ0 y]
          simp only [g, Polynomial.tensorLebesgueLegendreFun_apply, Fin.prod_univ_one,
            Matrix.cons_val_zero, Polynomial.lebesgueLegendreFun_one,
            Polynomial.lebesgueLegendreFun_zero]
          have hs3 : Real.sqrt (3 / 2) ≠ 0 := by positivity
          have hs1 : Real.sqrt (1 / 2) ≠ 0 := by positivity
          field_simp [hs3, hs1]
        rw [hrew, integral_const_mul]
      have hne10 : (![1] : Fin 1 → ℕ) ≠ ![0] := fun h ↦ by
        have := congrFun h 0; simp at this
      rw [hint, Polynomial.integral_tensorLebesgueLegendreFun_mul,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne10, mul_zero]
    rw [hC, Matrix.zero_mulVec]
    intro hcontra
    have h0 := congrFun hcontra 0
    simp [x] at h0

end Witnesses

end Dynamics
