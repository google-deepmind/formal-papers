module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import PaperLib.Analysis.Contour.WeightedArgument
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Connected.Basic
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Complex.Rectangle
import TauCeti.Analysis.Contour.Curve.Rectangle

/-!
# Retarded Exponential Quasipolynomials, Ruan–Wei Stability Switches, and Root Branches

Analytic root-counting and bifurcation infrastructure for retarded exponential quasipolynomials
and matrix discrete-delay characteristic functions.

A monic retarded exponential quasipolynomial of degree `n` with `m` nonnegative delays
`τ : Fin m → ℝ` and coefficient table `p : Fin (m + 1) → Fin n → ℂ` has the form
$$P(z; \tau) = z^n + \sum_{k=0}^{n-1} p_{0,k} z^k + \sum_{j=0}^{m-1}
  \left(\sum_{k=0}^{n-1} p_{j+1,k} z^k\right) e^{-\tau_j z}.$$
On every right half-plane $\Re z \ge -\sigma_0$ and bounded delay cube $\tau_j \in [0, T]$, the
exponential factors are uniformly bounded by $e^{\sigma_0 T}$ and the leading term $z^n$ dominates
all lower powers, confining all right-half-plane zeros to a uniform disk $\{|z| < R\}$.
Integrating the logarithmic derivative around the counterclockwise rectangle boundary
$[0, R] \times [-R, R]$ via `TauCeti.Contour.weightedArgumentPrinciple_mul_rectBoundary` yields
the total open right-half-plane zero multiplicity `ODE.rhpZeroCount` and proves the **Ruan–Wei
stability-switch theorem**: along any continuous parameter family without imaginary-axis zeros,
the open right-half-plane zero count is locally and hence globally constant.

We specialize this general theorem to retarded exponential quasipolynomials `ODE.retardedQuasipoly`
and to matrix discrete-delay characteristic functions `ODE.discreteDelayCharFun`
$\det(z I - J_0 - e^{-\tau z} J_1)$ (using Gershgorin strict diagonal dominance for the uniform
right-half-plane root radius bound and deriving the uniform spectral gap in the left half-plane).
We also establish the real-parameter implicit root-branch and transversality theorem for simple
roots via `ContDiffAt.implicitFunction` on $\mathbb{R} \times \mathbb{C} \to \mathbb{C}$, and
verify both a stability-switch witness ($J_0 = [-1]$, $J_1 = [-2]$, critical delay
$\tau_0 = 2\pi / (3\sqrt{3})$) and an absolute-stability witness ($J_0 = [-2]$, $J_1 = [-1]$).

## Main declarations

* Retarded exponential quasipolynomials: `ODE.retardedQuasipoly`, `ODE.retardedQuasipoly_def`,
  `ODE.retardedQuasipoly_apply`, `ODE.analyticAt_retardedQuasipoly`,
  `ODE.differentiable_retardedQuasipoly`, `ODE.continuous_retardedQuasipoly`,
  `ODE.continuous_retardedQuasipoly_uncurry`,
  `ODE.continuous_deriv_retardedQuasipoly_uncurry`,
  `ODE.exists_norm_lt_of_retardedQuasipoly_eq_zero`.
* Right-half-plane zero count & Ruan–Wei theorem: `ODE.rhpZeroCount`, `ODE.rhpZeroCount_def`,
  `ODE.rhpZeroCount_eq_zero_iff`, `ODE.rhpZeroCount_eq_of_no_imag_zeros`,
  `ODE.forall_re_neg_of_no_imag_zeros`, `ODE.ruanWei_rhpZeroCount_eq`,
  `ODE.ruanWei_forall_re_neg_of_no_imag_zeros`.
* Matrix discrete-delay characteristic quasipolynomials: `ODE.discreteDelayCharFun`,
  `ODE.discreteDelayCharFun_def`, `ODE.discreteDelayCharFun_zero_delay`,
  `ODE.discreteDelayCharFun_conj`, `ODE.differentiable_discreteDelayCharFun`,
  `ODE.continuous_discreteDelayCharFun_uncurry`,
  `ODE.continuous_deriv_discreteDelayCharFun_uncurry`,
  `ODE.exists_norm_lt_of_discreteDelayCharFun_eq_zero`,
  `ODE.exists_spectral_gap_of_discreteDelayCharFun`,
  `ODE.discreteDelayCharFun_forall_re_neg_on_Icc`.
* Complex implicit root branch & transversality:
  `ODE.exists_hasDerivAt_rootBranch_of_holomorphic`,
  `ODE.exists_re_pos_root_of_inv_re_pos`.
* Stability-switch & absolute-stability witnesses:
  `ODE.scalar_delay_stability_switch_witness`,
  `ODE.scalar_delay_absolute_stability_witness`.

## References

* Ruqaya Hussein, Sergey Kryzhevich, Khosro Tajbakhsh, *Residual fertility and delay in sterile
  insect population dynamics*, arXiv:2509.17519 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology Complex Set MeasureTheory Metric
open scoped Interval Real

namespace ODE

/-! ### Retarded Exponential Quasipolynomials -/

section RetardedQuasipoly

/-- A monic retarded exponential quasipolynomial of degree `n` with `m` real delays `τ : Fin m → ℝ`
and coefficient table `p : Fin (m + 1) → Fin n → ℂ`:
`z ^ n + ∑ k, p 0 k * z ^ k + ∑ j, (∑ k, p j.succ k * z ^ k) * exp (-z * τ j)`. -/
noncomputable def retardedQuasipoly {n m : ℕ} (p : Fin (m + 1) → Fin n → ℂ)
    (τ : Fin m → ℝ) (z : ℂ) : ℂ :=
  z ^ n + ∑ k : Fin n, p 0 k * z ^ (k : ℕ) +
    ∑ j : Fin m, (∑ k : Fin n, p j.succ k * z ^ (k : ℕ)) * Complex.exp (-z * (τ j : ℂ))

/-- Unfolding identity for `ODE.retardedQuasipoly`. -/
theorem retardedQuasipoly_def {n m : ℕ} (p : Fin (m + 1) → Fin n → ℂ)
    (τ : Fin m → ℝ) :
    retardedQuasipoly p τ = fun z ↦
      z ^ n + ∑ k : Fin n, p 0 k * z ^ (k : ℕ) +
        ∑ j : Fin m, (∑ k : Fin n, p j.succ k * z ^ (k : ℕ)) * Complex.exp (-z * (τ j : ℂ)) :=
  rfl

/-- Evaluation formula for `ODE.retardedQuasipoly`. -/
@[simp, grind =]
theorem retardedQuasipoly_apply {n m : ℕ} (p : Fin (m + 1) → Fin n → ℂ)
    (τ : Fin m → ℝ) (z : ℂ) :
    retardedQuasipoly p τ z =
      z ^ n + ∑ k : Fin n, p 0 k * z ^ (k : ℕ) +
        ∑ j : Fin m, (∑ k : Fin n, p j.succ k * z ^ (k : ℕ)) * Complex.exp (-z * (τ j : ℂ)) :=
  rfl

private lemma hasDerivAt_retardedQuasipoly {n m : ℕ} (p : Fin (m + 1) → Fin n → ℂ)
    (τ : Fin m → ℝ) (z : ℂ) :
    HasDerivAt (retardedQuasipoly p τ)
      ((n : ℂ) * z ^ (n - 1) +
        ∑ k : Fin n, p 0 k * ((k : ℕ) : ℂ) * z ^ ((k : ℕ) - 1) +
        ∑ j : Fin m,
          ((∑ k : Fin n, p j.succ k * ((k : ℕ) : ℂ) * z ^ ((k : ℕ) - 1)) *
              Complex.exp (-z * (τ j : ℂ)) +
            (∑ k : Fin n, p j.succ k * z ^ (k : ℕ)) *
              (Complex.exp (-z * (τ j : ℂ)) * (-(τ j : ℂ))))) z := by
  rw [retardedQuasipoly_def]
  have h1 : HasDerivAt (fun w : ℂ ↦ w ^ n) ((n : ℂ) * z ^ (n - 1)) z := by
    simpa using (hasDerivAt_pow n z)
  have hpoly : ∀ i : Fin (m + 1),
      HasDerivAt (fun w : ℂ ↦ ∑ k : Fin n, p i k * w ^ (k : ℕ))
        (∑ k : Fin n, p i k * ((k : ℕ) : ℂ) * z ^ ((k : ℕ) - 1)) z := fun i ↦
    HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun k : Fin n ↦ fun w : ℂ ↦ p i k * w ^ (k : ℕ))
      (A' := fun k : Fin n ↦ p i k * ((k : ℕ) : ℂ) * z ^ ((k : ℕ) - 1))
      (x := z) fun k _ ↦ by simpa [mul_assoc] using (hasDerivAt_pow (k : ℕ) z).const_mul (p i k)
  have h2 : HasDerivAt (fun w : ℂ ↦
      ∑ j : Fin m, (∑ k : Fin n, p j.succ k * w ^ (k : ℕ)) * Complex.exp (-w * (τ j : ℂ)))
      (∑ j : Fin m,
        ((∑ k : Fin n, p j.succ k * ((k : ℕ) : ℂ) * z ^ ((k : ℕ) - 1)) *
            Complex.exp (-z * (τ j : ℂ)) +
          (∑ k : Fin n, p j.succ k * z ^ (k : ℕ)) *
            (Complex.exp (-z * (τ j : ℂ)) * (-(τ j : ℂ))))) z := by
    refine HasDerivAt.fun_sum fun j _ ↦ (hpoly j.succ).mul ?_
    have hexp_arg : HasDerivAt (fun w : ℂ ↦ -w * (τ j : ℂ)) (-(τ j : ℂ)) z := by
      simpa using ((hasDerivAt_id z).neg.mul_const (τ j : ℂ))
    exact hexp_arg.cexp
  exact (h1.add (hpoly 0)).add h2

/-- Every retarded exponential quasipolynomial is entire (`Differentiable ℂ`). -/
theorem differentiable_retardedQuasipoly {n m : ℕ} (p : Fin (m + 1) → Fin n → ℂ)
    (τ : Fin m → ℝ) :
    Differentiable ℂ (retardedQuasipoly p τ) :=
  fun z ↦ (hasDerivAt_retardedQuasipoly p τ z).differentiableAt

/-- Every retarded exponential quasipolynomial is complex analytic at every point `z : ℂ`. -/
theorem analyticAt_retardedQuasipoly {n m : ℕ} (p : Fin (m + 1) → Fin n → ℂ)
    (τ : Fin m → ℝ) (z : ℂ) :
    AnalyticAt ℂ (retardedQuasipoly p τ) z :=
  Complex.analyticOnNhd_univ_iff_differentiable.mpr (differentiable_retardedQuasipoly p τ) z
    (mem_univ z)

/-- Every retarded exponential quasipolynomial is continuous in `z`. -/
theorem continuous_retardedQuasipoly {n m : ℕ} (p : Fin (m + 1) → Fin n → ℂ)
    (τ : Fin m → ℝ) :
    Continuous (retardedQuasipoly p τ) :=
  (differentiable_retardedQuasipoly p τ).continuous

/-- A retarded exponential quasipolynomial is jointly continuous in `(τ, z)`. -/
theorem continuous_retardedQuasipoly_uncurry {n m : ℕ} (p : Fin (m + 1) → Fin n → ℂ) :
    Continuous (fun x : (Fin m → ℝ) × ℂ ↦ retardedQuasipoly p x.1 x.2) := by
  simp only [retardedQuasipoly_apply]
  have hpoly : ∀ i : Fin (m + 1),
      Continuous (fun x : (Fin m → ℝ) × ℂ ↦ ∑ k : Fin n, p i k * x.2 ^ (k : ℕ)) := fun i ↦
    continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_snd.pow (k : ℕ))
  refine ((continuous_snd.pow n).add (hpoly 0)).add (continuous_finsetSum _ fun j _ ↦ ?_)
  have hτj : Continuous (fun x : (Fin m → ℝ) × ℂ ↦ (x.1 j : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_fst)
  exact (hpoly j.succ).mul (Complex.continuous_exp.comp (continuous_snd.neg.mul hτj))

/-- The complex `z`-derivative of a retarded exponential quasipolynomial is jointly continuous in
`(τ, z)`. -/
theorem continuous_deriv_retardedQuasipoly_uncurry {n m : ℕ} (p : Fin (m + 1) → Fin n → ℂ) :
    Continuous (fun x : (Fin m → ℝ) × ℂ ↦ deriv (retardedQuasipoly p x.1) x.2) := by
  have heq : (fun x : (Fin m → ℝ) × ℂ ↦ deriv (retardedQuasipoly p x.1) x.2) =
      fun x ↦
        (n : ℂ) * x.2 ^ (n - 1) +
          ∑ k : Fin n, p 0 k * ((k : ℕ) : ℂ) * x.2 ^ ((k : ℕ) - 1) +
          ∑ j : Fin m,
            ((∑ k : Fin n, p j.succ k * ((k : ℕ) : ℂ) * x.2 ^ ((k : ℕ) - 1)) *
                Complex.exp (-x.2 * (x.1 j : ℂ)) +
              (∑ k : Fin n, p j.succ k * x.2 ^ (k : ℕ)) *
                (Complex.exp (-x.2 * (x.1 j : ℂ)) * (-(x.1 j : ℂ)))) := by
    ext x
    exact (hasDerivAt_retardedQuasipoly p x.1 x.2).deriv
  rw [heq]
  have h1 : Continuous (fun x : (Fin m → ℝ) × ℂ ↦ (n : ℂ) * x.2 ^ (n - 1)) :=
    continuous_const.mul (continuous_snd.pow (n - 1))
  have hpoly' : ∀ i : Fin (m + 1),
      Continuous (fun x : (Fin m → ℝ) × ℂ ↦
        ∑ k : Fin n, p i k * ((k : ℕ) : ℂ) * x.2 ^ ((k : ℕ) - 1)) := fun i ↦
    continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_snd.pow ((k : ℕ) - 1))
  have hpoly : ∀ i : Fin (m + 1),
      Continuous (fun x : (Fin m → ℝ) × ℂ ↦ ∑ k : Fin n, p i k * x.2 ^ (k : ℕ)) := fun i ↦
    continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_snd.pow (k : ℕ))
  refine (h1.add (hpoly' 0)).add (continuous_finsetSum _ fun j _ ↦ ?_)
  have hτj : Continuous (fun x : (Fin m → ℝ) × ℂ ↦ (x.1 j : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_fst)
  have hexp : Continuous (fun x : (Fin m → ℝ) × ℂ ↦ Complex.exp (-x.2 * (x.1 j : ℂ))) :=
    Complex.continuous_exp.comp (continuous_snd.neg.mul hτj)
  exact ((hpoly' j.succ).mul hexp).add ((hpoly j.succ).mul (hexp.mul hτj.neg))

private lemma norm_sum_poly_le {n : ℕ} (c : Fin n → ℂ) {z : ℂ} (h1 : 1 ≤ ‖z‖) :
    ‖∑ k : Fin n, c k * z ^ (k : ℕ)‖ ≤ (∑ k : Fin n, ‖c k‖) * ‖z‖ ^ (n - 1) := by
  calc ‖∑ k : Fin n, c k * z ^ (k : ℕ)‖
      ≤ ∑ k : Fin n, ‖c k * z ^ (k : ℕ)‖ := norm_sum_le _ _
    _ = ∑ k : Fin n, ‖c k‖ * ‖z‖ ^ (k : ℕ) := by simp [norm_pow]
    _ ≤ ∑ k : Fin n, ‖c k‖ * ‖z‖ ^ (n - 1) :=
        Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (Nat.le_sub_one_of_lt k.isLt))
            (norm_nonneg _)
    _ = (∑ k : Fin n, ‖c k‖) * ‖z‖ ^ (n - 1) := (Finset.sum_mul _ _ _).symm

/-- **Uniform right-half-plane root radius bound for retarded quasipolynomials.**
For any `σ₀ ≥ 0` and `T : ℝ`, there exists `R > 0` such that for every delay vector
`τ : Fin m → ℝ` in `[0, T]^m`, every root `z : ℂ` of `retardedQuasipoly p τ` with `-σ₀ ≤ z.re`
satisfies `‖z‖ < R`. -/
theorem exists_norm_lt_of_retardedQuasipoly_eq_zero {n m : ℕ} (p : Fin (m + 1) → Fin n → ℂ)
    {σ₀ T : ℝ} (hσ₀ : 0 ≤ σ₀) :
    ∃ R > 0, ∀ τ : Fin m → ℝ, (∀ j, 0 ≤ τ j ∧ τ j ≤ T) →
      ∀ z : ℂ, -σ₀ ≤ z.re → retardedQuasipoly p τ z = 0 → ‖z‖ < R := by
  let C : ℝ := ∑ k : Fin n, ‖p 0 k‖ +
    (∑ j : Fin m, ∑ k : Fin n, ‖p j.succ k‖) * Real.exp (σ₀ * T)
  refine ⟨max 1 (C + 1), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro τ hτ z hzre hroot
  by_contra hnot
  push Not at hnot
  have h1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hnot
  have hC1 : C + 1 ≤ ‖z‖ := (le_max_right _ _).trans hnot
  have hrest_le : ‖∑ k : Fin n, p 0 k * z ^ (k : ℕ) +
      ∑ j : Fin m, (∑ k : Fin n, p j.succ k * z ^ (k : ℕ)) * Complex.exp (-z * (τ j : ℂ))‖ ≤
      C * ‖z‖ ^ (n - 1) := by
    refine (norm_add_le _ _).trans ?_
    have hsum0 := norm_sum_poly_le (p 0) h1
    have hsumj : ‖∑ j : Fin m, (∑ k : Fin n, p j.succ k * z ^ (k : ℕ)) *
        Complex.exp (-z * (τ j : ℂ))‖ ≤
        (∑ j : Fin m, ∑ k : Fin n, ‖p j.succ k‖) * Real.exp (σ₀ * T) * ‖z‖ ^ (n - 1) := by
      calc ‖∑ j : Fin m, (∑ k : Fin n, p j.succ k * z ^ (k : ℕ)) *
              Complex.exp (-z * (τ j : ℂ))‖
          ≤ ∑ j : Fin m, ‖(∑ k : Fin n, p j.succ k * z ^ (k : ℕ)) *
              Complex.exp (-z * (τ j : ℂ))‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin m, ((∑ k : Fin n, ‖p j.succ k‖) * ‖z‖ ^ (n - 1)) * Real.exp (σ₀ * T) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_mul, Complex.norm_exp]
            have hre : (-z * (τ j : ℂ)).re = -z.re * τ j := by simp
            rw [hre]
            have hexp_le : Real.exp (-z.re * τ j) ≤ Real.exp (σ₀ * T) := by
              refine Real.exp_le_exp.mpr ?_
              calc -z.re * τ j ≤ σ₀ * τ j := mul_le_mul_of_nonneg_right (by linarith) (hτ j).1
                _ ≤ σ₀ * T := mul_le_mul_of_nonneg_left (hτ j).2 hσ₀
            exact mul_le_mul (norm_sum_poly_le (p j.succ) h1) hexp_le (Real.exp_pos _).le
              (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
                (pow_nonneg (norm_nonneg _) _))
        _ = (∑ j : Fin m, ∑ k : Fin n, ‖p j.succ k‖) * Real.exp (σ₀ * T) * ‖z‖ ^ (n - 1) := by
            simp_rw [← Finset.sum_mul]; ring
    calc _ ≤ (∑ k : Fin n, ‖p 0 k‖) * ‖z‖ ^ (n - 1) +
          (∑ j : Fin m, ∑ k : Fin n, ‖p j.succ k‖) * Real.exp (σ₀ * T) * ‖z‖ ^ (n - 1) :=
          add_le_add hsum0 hsumj
      _ = C * ‖z‖ ^ (n - 1) := by simp only [C]; ring
  rw [retardedQuasipoly_apply, add_assoc] at hroot
  have hzn : ‖z‖ ^ n ≤ C * ‖z‖ ^ (n - 1) := by
    have hneg : z ^ n = -(∑ k : Fin n, p 0 k * z ^ (k : ℕ) +
        ∑ j : Fin m, (∑ k : Fin n, p j.succ k * z ^ (k : ℕ)) *
          Complex.exp (-z * (τ j : ℂ))) := eq_neg_of_add_eq_zero_left hroot
    calc ‖z‖ ^ n = ‖z ^ n‖ := (norm_pow z n).symm
      _ = ‖∑ k : Fin n, p 0 k * z ^ (k : ℕ) +
          ∑ j : Fin m, (∑ k : Fin n, p j.succ k * z ^ (k : ℕ)) *
            Complex.exp (-z * (τ j : ℂ))‖ := by rw [hneg, norm_neg]
      _ ≤ C * ‖z‖ ^ (n - 1) := hrest_le
  cases n with
  | zero =>
    simp only [C, Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_const_zero, zero_mul,
      add_zero, pow_zero] at hzn
    linarith
  | succ n =>
    have hpow_pos : 0 < ‖z‖ ^ n := pow_pos (lt_of_lt_of_le zero_lt_one h1) n
    have hzn' : ‖z‖ * ‖z‖ ^ n ≤ C * ‖z‖ ^ n := by simpa [pow_succ'] using hzn
    have hleC : ‖z‖ ≤ C := le_of_mul_le_mul_right hzn' hpow_pos
    linarith

end RetardedQuasipoly

/-! ### Open Right-Half-Plane Zero Count and General Ruan–Wei Theorem -/

section RuanWeiGeneral

/-- The total multiplicity of zeros of `f : ℂ → ℂ` in the open right half-plane `{z | 0 < z.re}`,
defined as `∑' z : {z : ℂ // 0 < z.re ∧ f z = 0}, analyticOrderNatAt f z.1` (and `0` when the
open right-half-plane zero set is empty or not summable in `ℕ`). -/
noncomputable def rhpZeroCount (f : ℂ → ℂ) : ℕ :=
  ∑' z : {z : ℂ // 0 < z.re ∧ f z = 0}, analyticOrderNatAt f z.val

/-- Unfolding identity for `ODE.rhpZeroCount`. -/
theorem rhpZeroCount_def (f : ℂ → ℂ) :
    rhpZeroCount f = ∑' z : {z : ℂ // 0 < z.re ∧ f z = 0}, analyticOrderNatAt f z.val :=
  rfl

private lemma finite_rhpZeros_of_bound {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : Differentiable ℂ f) (hbound : ∀ z : ℂ, 0 ≤ z.re → R ≤ ‖z‖ → f z ≠ 0) :
    {z : ℂ | 0 < z.re ∧ f z = 0}.Finite := by
  have han : AnalyticOnNhd ℂ f Set.univ := (Complex.analyticOnNhd_univ_iff_differentiable).mpr hf
  have hne : f (R : ℂ) ≠ 0 := hbound (R : ℂ) (by simp [hR.le]) (by simp [abs_of_pos hR])
  have hK : IsCompact (closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
  have hfin := han.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_univ (mem_univ _) hne
    hK (subset_univ _)
  refine hfin.subset fun z hz ↦ ?_
  refine ⟨?_, hz.2⟩
  rw [mem_closedBall_zero_iff]
  by_contra hgt
  push Not at hgt
  exact hbound z hz.1.le hgt.le hz.2

private lemma rhpZeroCount_eq_finset_sum {f : ℂ → ℂ} {S : Finset ℂ}
    (hS : ∀ z : ℂ, z ∈ S ↔ 0 < z.re ∧ f z = 0) :
    rhpZeroCount f = ∑ z ∈ S, analyticOrderNatAt f z := by
  rw [rhpZeroCount_def]
  have hfin : Finite {z : ℂ // 0 < z.re ∧ f z = 0} := by
    have hset : Set.Finite {z : ℂ | 0 < z.re ∧ f z = 0} :=
      S.finite_toSet.subset fun z hz ↦ (hS z).mpr hz
    exact hset.to_subtype
  have : Fintype {z : ℂ // 0 < z.re ∧ f z = 0} := Fintype.ofFinite _
  rw [tsum_fintype]
  refine Finset.sum_nbij (fun z ↦ z.val) (fun z _ ↦ (hS z.val).mpr z.property)
    (fun _ _ _ _ h ↦ Subtype.ext h) ?_ (fun _ _ ↦ rfl)
  intro z hz
  exact ⟨⟨z, (hS z).mp hz⟩, Finset.mem_univ _, rfl⟩

/-- If `f` is entire with a right-half-plane root radius bound `R > 0`, then `rhpZeroCount f = 0`
if and only if `f` has no zeros with `0 < z.re`. -/
theorem rhpZeroCount_eq_zero_iff {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : Differentiable ℂ f) (hbound : ∀ z : ℂ, 0 ≤ z.re → R ≤ ‖z‖ → f z ≠ 0) :
    rhpZeroCount f = 0 ↔ ∀ z : ℂ, 0 < z.re → f z ≠ 0 := by
  classical
  have hfin := finite_rhpZeros_of_bound hR hf hbound
  set S : Finset ℂ := hfin.toFinset
  have hS : ∀ z : ℂ, z ∈ S ↔ 0 < z.re ∧ f z = 0 := fun z ↦ by
    simp [S]
  rw [rhpZeroCount_eq_finset_sum hS, Finset.sum_eq_zero_iff]
  constructor
  · intro h z hzre hfz
    have hmem : z ∈ S := (hS z).mpr ⟨hzre, hfz⟩
    have hord0 : analyticOrderNatAt f z = 0 := h z hmem
    have han : AnalyticOnNhd ℂ f Set.univ :=
      (Complex.analyticOnNhd_univ_iff_differentiable).mpr hf
    have hne : f (R : ℂ) ≠ 0 := hbound (R : ℂ) (by simp [hR.le]) (by simp [abs_of_pos hR])
    have hnot_top : analyticOrderAt f z ≠ ⊤ := by
      intro htop
      have hzero_all := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (mem_univ z) (analyticOrderAt_eq_top.mp htop)
      exact hne (hzero_all (mem_univ _))
    have hord_ne : analyticOrderAt f z ≠ 0 := (han z (mem_univ _)).analyticOrderAt_ne_zero.mpr hfz
    rw [← Nat.cast_analyticOrderNatAt hnot_top, hord0] at hord_ne
    exact hord_ne rfl
  · intro h z hz
    exfalso
    exact h z ((hS z).mp hz).1 ((hS z).mp hz).2

private lemma ne_zero_on_frontier_rhpRect {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hbound : ∀ z : ℂ, 0 ≤ z.re → R ≤ ‖z‖ → f z ≠ 0)
    (himag : ∀ ω : ℝ, f (Complex.I * (ω : ℂ)) ≠ 0) :
    ∀ w ∈ frontier (Complex.Rectangle ⟨0, -R⟩ ⟨R, R⟩), f w ≠ 0 := by
  let z₁ : ℂ := ⟨0, -R⟩
  let z₂ : ℂ := ⟨R, R⟩
  have hre : z₁.re ≤ z₂.re := by simp [z₁, z₂, hR.le]
  have him : z₁.im ≤ z₂.im := by simp [z₁, z₂]; linarith
  intro w hw
  rw [Complex.frontier_rectangle, uIcc_of_le hre, uIcc_of_le him] at hw
  rcases hw with ⟨hwre, hwim | hwim⟩ | ⟨hwre | hwre, _⟩
  · exact hbound w hwre.1 (by
      have := Complex.abs_im_le_norm w
      rwa [hwim, show z₁.im = -R from rfl, abs_neg, abs_of_pos hR] at this)
  · exact hbound w hwre.1 (by
      have := Complex.abs_im_le_norm w
      rwa [hwim, show z₂.im = R from rfl, abs_of_pos hR] at this)
  · have hw_eq : w = Complex.I * (w.im : ℂ) := by apply Complex.ext <;> simp [hwre]
    rw [hw_eq]; exact himag w.im
  · have hwre_eq : w.re = R := hwre
    exact hbound w (by linarith) (by
      have := Complex.abs_re_le_norm w; rwa [hwre_eq, abs_of_pos hR] at this)

private lemma rhpZeroCount_eq_rectBoundary_integral {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : Differentiable ℂ f) (hbound : ∀ z : ℂ, 0 ≤ z.re → R ≤ ‖z‖ → f z ≠ 0)
    (himag : ∀ ω : ℝ, f (Complex.I * (ω : ℂ)) ≠ 0) :
    (rhpZeroCount f : ℂ) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ s in (0 : ℝ)..4,
          deriv (Complex.rectBoundary ⟨0, -R⟩ ⟨R, R⟩) s •
            logDeriv f (Complex.rectBoundary ⟨0, -R⟩ ⟨R, R⟩ s) := by
  classical
  let z₁ : ℂ := ⟨0, -R⟩
  let z₂ : ℂ := ⟨R, R⟩
  have hre : z₁.re ≤ z₂.re := by simp [z₁, z₂, hR.le]
  have him : z₁.im ≤ z₂.im := by simp [z₁, z₂]; linarith
  have han_univ : AnalyticOnNhd ℂ f Set.univ :=
    (Complex.analyticOnNhd_univ_iff_differentiable).mpr hf
  have hneR : f (R : ℂ) ≠ 0 := hbound (R : ℂ) (by simp [hR.le]) (by simp [abs_of_pos hR])
  let U : Set ℂ := Metric.ball 0 (2 * R + 1)
  have hU : IsOpen U := Metric.isOpen_ball
  have hRU : Complex.Rectangle z₁ z₂ ⊆ U := by
    intro w hw
    rw [Complex.Rectangle, mem_reProdIm, uIcc_of_le hre, uIcc_of_le him] at hw
    have hwre : |w.re| ≤ R := abs_le.mpr ⟨by linarith [hw.1.1], hw.1.2⟩
    have hwim : |w.im| ≤ R := abs_le.mpr ⟨by linarith [hw.2.1], hw.2.2⟩
    have hnorm : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hfinU : {z ∈ Metric.closedBall (0 : ℂ) (2 * R + 1) | f z = 0}.Finite :=
    han_univ.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_univ (mem_univ _) hneR
      (isCompact_closedBall 0 (2 * R + 1)) (subset_univ _)
  set S : Finset ℂ := hfinU.toFinset
  have hS_iff : ∀ z : ℂ, z ∈ S ↔ z ∈ Metric.closedBall (0 : ℂ) (2 * R + 1) ∧ f z = 0 := by
    intro z; simp [S]
  have hoff : ∀ z ∈ U, z ∉ S → AnalyticAt ℂ f z ∧ f z ≠ 0 := by
    intro z hzU hzS
    refine ⟨han_univ z (mem_univ _), fun hfz ↦ hzS ?_⟩
    exact (hS_iff z).mpr ⟨Metric.ball_subset_closedBall hzU, hfz⟩
  have hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt f s :=
    fun s _ _ ↦ (han_univ s (mem_univ _)).meromorphicAt
  have hord : ∀ s ∈ S, s ∈ U →
      meromorphicOrderAt f s = ((analyticOrderNatAt f s : ℤ) : WithTop ℤ) := by
    intro s _ _
    have hnot_top : analyticOrderAt f s ≠ ⊤ := by
      intro htop
      have hzero_all := han_univ.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (mem_univ s) (analyticOrderAt_eq_top.mp htop)
      exact hneR (hzero_all (mem_univ _))
    rw [(han_univ s (mem_univ _)).meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hnot_top]
    simp
  have hfr_ne := ne_zero_on_frontier_rhpRect hR hbound himag
  have hS_fr : ∀ s ∈ S, s ∉ frontier (Complex.Rectangle z₁ z₂) :=
    fun s hs hfr ↦ hfr_ne s hfr ((hS_iff s).mp hs).2
  have hwap := TauCeti.Contour.weightedArgumentPrinciple_mul_rectBoundary
    (f := f) (g := fun _ ↦ (1 : ℂ)) (S := S) (U := U)
    (ord := fun s ↦ (analyticOrderNatAt f s : ℤ))
    hre him hU hRU hoff hmero hord (differentiableOn_const 1) hS_fr
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  simp only [one_mul, mul_one, Int.cast_natCast] at hwap
  have hfilter : ∀ z : ℂ, z ∈ S.filter (· ∈ Complex.Rectangle z₁ z₂) ↔ 0 < z.re ∧ f z = 0 := by
    intro z
    rw [Finset.mem_filter, hS_iff]
    constructor
    · rintro ⟨⟨_, hfz⟩, hzR⟩
      have hnot_fr : z ∉ frontier (Complex.Rectangle z₁ z₂) := fun hfr ↦ hfr_ne z hfr hfz
      have hint := Complex.mem_Ioo_reProdIm_of_mem_rectangle hre him hzR hnot_fr
      exact ⟨hint.1.1, hfz⟩
    · rintro ⟨hzre, hfz⟩
      have hltR : ‖z‖ < R := by
        by_contra hge
        push Not at hge
        exact hbound z hzre.le hge hfz
      have hz_cb : z ∈ Metric.closedBall (0 : ℂ) (2 * R + 1) := by
        rw [mem_closedBall_zero_iff]
        linarith
      have hz_rect : z ∈ Complex.Rectangle z₁ z₂ := by
        rw [Complex.Rectangle, mem_reProdIm, uIcc_of_le hre, uIcc_of_le him]
        have hre_le : z.re ≤ R := (Complex.re_le_norm z).trans hltR.le
        have him_abs : |z.im| ≤ R := (Complex.abs_im_le_norm z).trans hltR.le
        rw [abs_le] at him_abs
        exact ⟨⟨hzre.le, hre_le⟩, ⟨by linarith [him_abs.1], him_abs.2⟩⟩
      exact ⟨⟨hz_cb, hfz⟩, hz_rect⟩
  rw [rhpZeroCount_eq_finset_sum hfilter, Nat.cast_sum]
  rw [hwap, inv_mul_cancel_left₀ h2pi]

private lemma continuousOn_rectBoundary_integral {F : ℝ → ℂ → ℂ} {a b R : ℝ}
    (hR : 0 < R) (hF_cont : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Set.univ))
    (hF'_cont : ContinuousOn (fun p : ℝ × ℂ ↦ deriv (F p.1) p.2) (Icc a b ×ˢ Set.univ))
    (hF_ne : ∀ t ∈ Icc a b, ∀ z ∈ frontier (Complex.Rectangle ⟨0, -R⟩ ⟨R, R⟩), F t z ≠ 0) :
    ContinuousOn
      (fun t : ℝ ↦
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∫ s in (0 : ℝ)..4,
            deriv (Complex.rectBoundary ⟨0, -R⟩ ⟨R, R⟩) s •
              logDeriv (F t) (Complex.rectBoundary ⟨0, -R⟩ ⟨R, R⟩ s))
      (Icc a b) := by
  let z₁ : ℂ := ⟨0, -R⟩
  let z₂ : ℂ := ⟨R, R⟩
  have hre : z₁.re ≤ z₂.re := by simp [z₁, z₂, hR.le]
  have him : z₁.im ≤ z₂.im := by simp [z₁, z₂]; linarith
  have hlog_cont : ContinuousOn (fun p : ℝ × ℂ ↦ logDeriv (F p.1) p.2)
      (Icc a b ×ˢ frontier (Complex.Rectangle z₁ z₂)) := by
    have heq : (fun p : ℝ × ℂ ↦ logDeriv (F p.1) p.2) =
        fun p ↦ deriv (F p.1) p.2 / F p.1 p.2 := by
      ext p; rfl
    rw [heq]
    refine ContinuousOn.div
      (hF'_cont.mono (Set.prod_mono_right (subset_univ _)))
      (hF_cont.mono (Set.prod_mono_right (subset_univ _))) ?_
    intro p hp
    exact hF_ne p.1 hp.1 p.2 hp.2
  have hrewrite : EqOn
      (fun t : ℝ ↦
        ∫ s in (0 : ℝ)..4,
          deriv (Complex.rectBoundary z₁ z₂) s • logDeriv (F t) (Complex.rectBoundary z₁ z₂ s))
      (fun t : ℝ ↦
        (∫ x : ℝ in (0 : ℝ)..R, logDeriv (F t) ((x : ℂ) + (-R : ℝ) * Complex.I)) -
        (∫ x : ℝ in (0 : ℝ)..R, logDeriv (F t) ((x : ℂ) + (R : ℝ) * Complex.I)) +
        Complex.I • (∫ y : ℝ in (-R : ℝ)..R, logDeriv (F t) ((R : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y : ℝ in (-R : ℝ)..R, logDeriv (F t) ((0 : ℂ) + (y : ℂ) * Complex.I)))
      (Icc a b) := by
    intro t ht
    have hcont_t : ContinuousOn (logDeriv (F t)) (frontier (Complex.Rectangle z₁ z₂)) := by
      have := hlog_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun z hz ↦ ⟨ht, hz⟩)
      exact this
    simpa [z₁, z₂] using Complex.integral_rectBoundary hcont_t
  -- Helper: parametric interval integral over `[c, d]` of a curve `γ : ℝ → ℂ` in the frontier
  -- is continuous on `Icc a b`
  have hparam_cont : ∀ (c d : ℝ) (hc : c ≤ d) (γ : ℝ → ℂ), Continuous γ →
      (∀ u ∈ Icc c d, γ u ∈ frontier (Complex.Rectangle z₁ z₂)) →
      ContinuousOn (fun t : ℝ ↦ ∫ u in c..d, logDeriv (F t) (γ u)) (Icc a b) := by
    intro c d hc γ hγ hγ_fr
    let G : (Icc a b) → ℝ → ℂ := fun t u ↦ logDeriv (F t.val) (γ (Set.projIcc c d hc u))
    have hG_cont : Continuous (Function.uncurry G) := by
      have hmap : Continuous (fun p : (Icc a b) × ℝ ↦ (p.1.val, γ (Set.projIcc c d hc p.2))) :=
        (continuous_subtypeVal.comp continuous_fst).prodMk
          (hγ.comp (continuous_subtypeVal.comp (continuous_projIcc.comp continuous_snd)))
      have hmaps : ∀ p : (Icc a b) × ℝ,
          (p.1.val, γ (Set.projIcc c d hc p.2)) ∈ Icc a b ×ˢ frontier (Complex.Rectangle z₁ z₂) :=
        fun p ↦ ⟨p.1.property, hγ_fr _ (Set.projIcc c d hc p.2).property⟩
      exact hlog_cont.comp_continuous hmap hmaps
    have hsub_cont : Continuous (fun t : Icc a b ↦ ∫ u in c..d, G t u) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG_cont c d
    have hsub_eq : (Icc a b).domRestrict (fun t : ℝ ↦ ∫ u in c..d, logDeriv (F t) (γ u)) =
        fun t : Icc a b ↦ ∫ u in c..d, G t u := by
      ext t
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hc] at hu
      simp [G, Set.projIcc_of_mem hc hu]
    rw [continuousOn_iff_continuous_domRestrict, hsub_eq]
    exact hsub_cont
  have hbot : ContinuousOn
      (fun t : ℝ ↦ ∫ x : ℝ in (0 : ℝ)..R, logDeriv (F t) ((x : ℂ) + (-R : ℝ) * Complex.I))
      (Icc a b) :=
    hparam_cont 0 R hR.le (fun x : ℝ ↦ (x : ℂ) + (-R : ℝ) * Complex.I) (by fun_prop) fun x hx ↦ by
      rw [Complex.frontier_rectangle, uIcc_of_le hre, uIcc_of_le him]
      exact Or.inl ⟨by simpa [z₁, z₂] using hx, Or.inl (by simp [z₁])⟩
  have htop : ContinuousOn
      (fun t : ℝ ↦ ∫ x : ℝ in (0 : ℝ)..R, logDeriv (F t) ((x : ℂ) + (R : ℝ) * Complex.I))
      (Icc a b) :=
    hparam_cont 0 R hR.le (fun x : ℝ ↦ (x : ℂ) + (R : ℝ) * Complex.I) (by fun_prop) fun x hx ↦ by
      rw [Complex.frontier_rectangle, uIcc_of_le hre, uIcc_of_le him]
      exact Or.inl ⟨by simpa [z₁, z₂] using hx, Or.inr (by simp [z₂])⟩
  have hright : ContinuousOn
      (fun t : ℝ ↦ ∫ y : ℝ in (-R : ℝ)..R, logDeriv (F t) ((R : ℂ) + (y : ℂ) * Complex.I))
      (Icc a b) :=
    hparam_cont (-R) R (by linarith) (fun y : ℝ ↦ (R : ℂ) + (y : ℂ) * Complex.I) (by fun_prop)
      fun y hy ↦ by
        rw [Complex.frontier_rectangle, uIcc_of_le hre, uIcc_of_le him]
        exact Or.inr ⟨Or.inr (by simp [z₂]), by simpa [z₁, z₂] using hy⟩
  have hleft : ContinuousOn
      (fun t : ℝ ↦ ∫ y : ℝ in (-R : ℝ)..R, logDeriv (F t) ((0 : ℂ) + (y : ℂ) * Complex.I))
      (Icc a b) :=
    hparam_cont (-R) R (by linarith) (fun y : ℝ ↦ (0 : ℂ) + (y : ℂ) * Complex.I) (by fun_prop)
      fun y hy ↦ by
        rw [Complex.frontier_rectangle, uIcc_of_le hre, uIcc_of_le him]
        exact Or.inr ⟨Or.inl (by simp [z₁]), by simpa [z₁, z₂] using hy⟩
  have hcomb : ContinuousOn
      (fun t : ℝ ↦
        (∫ x : ℝ in (0 : ℝ)..R, logDeriv (F t) ((x : ℂ) + (-R : ℝ) * Complex.I)) -
        (∫ x : ℝ in (0 : ℝ)..R, logDeriv (F t) ((x : ℂ) + (R : ℝ) * Complex.I)) +
        Complex.I • (∫ y : ℝ in (-R : ℝ)..R, logDeriv (F t) ((R : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y : ℝ in (-R : ℝ)..R, logDeriv (F t) ((0 : ℂ) + (y : ℂ) * Complex.I)))
      (Icc a b) :=
    ((hbot.sub htop).add (hright.const_smul Complex.I)).sub (hleft.const_smul Complex.I)
  exact (hcomb.congr hrewrite).const_mul _

/-- **General Ruan–Wei invariance of the open right-half-plane zero count.**
Let `F : ℝ → ℂ → ℂ` be a parameter family of entire functions on `[a, b]` that is jointly
continuous in `(t, z)` together with its `z`-derivative, has a uniform right-half-plane root
radius bound `R > 0`, and never vanishes on the imaginary axis for `t ∈ [a, b]`. Then
`rhpZeroCount (F t) = rhpZeroCount (F a)` for every `t ∈ [a, b]`. -/
theorem rhpZeroCount_eq_of_no_imag_zeros {F : ℝ → ℂ → ℂ} {a b R : ℝ}
    (hR : 0 < R) (hF_diff : ∀ t ∈ Icc a b, Differentiable ℂ (F t))
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Set.univ))
    (hF'_cont : ContinuousOn (fun p : ℝ × ℂ ↦ deriv (F p.1) p.2) (Icc a b ×ˢ Set.univ))
    (hbound : ∀ t ∈ Icc a b, ∀ z : ℂ, 0 ≤ z.re → R ≤ ‖z‖ → F t z ≠ 0)
    (himag : ∀ t ∈ Icc a b, ∀ ω : ℝ, F t (Complex.I * (ω : ℂ)) ≠ 0)
    {t : ℝ} (ht : t ∈ Icc a b) :
    rhpZeroCount (F t) = rhpZeroCount (F a) := by
  let z₁ : ℂ := ⟨0, -R⟩
  let z₂ : ℂ := ⟨R, R⟩
  have hfr_ne : ∀ s ∈ Icc a b, ∀ w ∈ frontier (Complex.Rectangle z₁ z₂), F s w ≠ 0 :=
    fun s hs ↦ ne_zero_on_frontier_rhpRect hR (hbound s hs) (himag s hs)
  have hcont_int := continuousOn_rectBoundary_integral hR hF_cont hF'_cont hfr_ne
  have heq_on : EqOn (fun s : ℝ ↦ (rhpZeroCount (F s) : ℂ))
      (fun s : ℝ ↦
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∫ u in (0 : ℝ)..4,
            deriv (Complex.rectBoundary z₁ z₂) u •
              logDeriv (F s) (Complex.rectBoundary z₁ z₂ u))
      (Icc a b) :=
    fun s hs ↦ rhpZeroCount_eq_rectBoundary_integral hR (hF_diff s hs) (hbound s hs) (himag s hs)
  have hcont_count_R : ContinuousOn (fun s : ℝ ↦ (rhpZeroCount (F s) : ℝ)) (Icc a b) := by
    have : (fun s : ℝ ↦ (rhpZeroCount (F s) : ℝ)) =
        Complex.re ∘ fun s : ℝ ↦ (rhpZeroCount (F s) : ℂ) := by ext s; simp
    exact this ▸ Complex.continuous_re.comp_continuousOn (hcont_int.congr heq_on)
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hcont_nat : ContinuousOn (fun s : ℝ ↦ rhpZeroCount (F s)) (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_discrete_rng]
    intro n
    have hpre : ((Icc a b).domRestrict (fun s : ℝ ↦ rhpZeroCount (F s))) ⁻¹' {n} =
        ((Icc a b).domRestrict (fun s : ℝ ↦ (rhpZeroCount (F s) : ℝ))) ⁻¹'
          Ioo ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) := by
      ext ⟨s, hs⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.domRestrict_apply, Set.mem_Ioo]
      refine ⟨fun h ↦ by rw [h]; constructor <;> linarith, fun ⟨h1, h2⟩ ↦ ?_⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ((rhpZeroCount (F s) : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
        linarith
      · have : (n : ℝ) + 1 ≤ ((rhpZeroCount (F s) : ℕ) : ℝ) := by exact_mod_cast hgt
        linarith
    rw [hpre]
    exact isOpen_Ioo.preimage (continuousOn_iff_continuous_domRestrict.mp hcont_count_R)
  exact isPreconnected_Icc.constant hcont_nat ht ha

/-- **Stability preservation along a parameter family without imaginary-axis crossings.**
Under the hypotheses of `ODE.rhpZeroCount_eq_of_no_imag_zeros`, if all zeros of `F a` lie in
the open left half-plane (`z.re < 0`), then all zeros of `F t` lie in the open left half-plane
for every `t ∈ [a, b]`. -/
theorem forall_re_neg_of_no_imag_zeros {F : ℝ → ℂ → ℂ} {a b R : ℝ}
    (hR : 0 < R) (hF_diff : ∀ t ∈ Icc a b, Differentiable ℂ (F t))
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Set.univ))
    (hF'_cont : ContinuousOn (fun p : ℝ × ℂ ↦ deriv (F p.1) p.2) (Icc a b ×ˢ Set.univ))
    (hbound : ∀ t ∈ Icc a b, ∀ z : ℂ, 0 ≤ z.re → R ≤ ‖z‖ → F t z ≠ 0)
    (himag : ∀ t ∈ Icc a b, ∀ ω : ℝ, F t (Complex.I * (ω : ℂ)) ≠ 0)
    (hinit : ∀ z : ℂ, F a z = 0 → z.re < 0)
    {t : ℝ} (ht : t ∈ Icc a b) {z : ℂ} (hz : F t z = 0) :
    z.re < 0 := by
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hcount_a : rhpZeroCount (F a) = 0 :=
    (rhpZeroCount_eq_zero_iff hR (hF_diff a ha) (hbound a ha)).mpr fun w hw hFw ↦
      not_lt_of_ge hw.le (hinit w hFw)
  have hcount_t : rhpZeroCount (F t) = 0 := by
    rw [rhpZeroCount_eq_of_no_imag_zeros hR hF_diff hF_cont hF'_cont hbound himag ht, hcount_a]
  have hno_pos : ∀ w : ℂ, 0 < w.re → F t w ≠ 0 :=
    (rhpZeroCount_eq_zero_iff hR (hF_diff t ht) (hbound t ht)).mp hcount_t
  rcases lt_trichotomy z.re 0 with hlt | heq | hgt
  · exact hlt
  · exfalso
    have hz_eq : z = Complex.I * (z.im : ℂ) := by apply Complex.ext <;> simp [heq]
    exact himag t ht z.im (hz_eq ▸ hz)
  · exact absurd hz (hno_pos z hgt)

private lemma exists_uniform_delay_bound {m : ℕ} {γ : ℝ → Fin m → ℝ} {a b : ℝ}
    (hab : (Icc a b).Nonempty) (hγ_cont : ContinuousOn γ (Icc a b))
    (hγ_nonneg : ∀ t ∈ Icc a b, ∀ j, 0 ≤ γ t j) :
    ∃ T ≥ 0, ∀ s ∈ Icc a b, ∀ j, 0 ≤ γ s j ∧ γ s j ≤ T := by
  have hbd : ∀ j : Fin m, ∃ M : ℝ, ∀ s ∈ Icc a b, γ s j ≤ M := by
    intro j
    obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn hab
      ((continuous_apply j).comp_continuousOn hγ_cont)
    exact ⟨γ s₀ j, fun s hs ↦ hs₀ hs⟩
  choose M hM using hbd
  refine ⟨max 0 (∑ j : Fin m, max 0 (M j)), le_max_left _ _, fun s hs j ↦ ⟨hγ_nonneg s hs j, ?_⟩⟩
  calc γ s j ≤ M j := hM j s hs
    _ ≤ max 0 (M j) := le_max_right _ _
    _ ≤ ∑ i : Fin m, max 0 (M i) :=
        Finset.single_le_sum (fun i _ ↦ le_max_left 0 (M i)) (Finset.mem_univ j)
    _ ≤ max 0 (∑ i : Fin m, max 0 (M i)) := le_max_right _ _

private lemma continuousOn_delay_path_prod {m : ℕ} {γ : ℝ → Fin m → ℝ} {a b : ℝ}
    (hγ_cont : ContinuousOn γ (Icc a b)) :
    ContinuousOn (fun q : ℝ × ℂ ↦ (γ q.1, q.2)) (Icc a b ×ˢ Set.univ) :=
  (hγ_cont.comp continuousOn_fst (Set.mapsTo_fst_prod)).prodMk continuousOn_snd

private lemma retardedQuasipoly_path_hypotheses {n m : ℕ} (p : Fin (m + 1) → Fin n → ℂ)
    {γ : ℝ → Fin m → ℝ} {a b : ℝ} (hab : (Icc a b).Nonempty)
    (hγ_cont : ContinuousOn γ (Icc a b)) (hγ_nonneg : ∀ t ∈ Icc a b, ∀ j, 0 ≤ γ t j) :
    ∃ R > 0,
      ContinuousOn (Function.uncurry fun s z ↦ retardedQuasipoly p (γ s) z)
        (Icc a b ×ˢ Set.univ) ∧
      ContinuousOn (fun q : ℝ × ℂ ↦ deriv (retardedQuasipoly p (γ q.1)) q.2)
        (Icc a b ×ˢ Set.univ) ∧
      ∀ s ∈ Icc a b, ∀ z : ℂ, 0 ≤ z.re → R ≤ ‖z‖ → retardedQuasipoly p (γ s) z ≠ 0 := by
  obtain ⟨T, _, hγ_bdd⟩ := exists_uniform_delay_bound hab hγ_cont hγ_nonneg
  obtain ⟨R, hR, hRbound⟩ := exists_norm_lt_of_retardedQuasipoly_eq_zero p (T := T) le_rfl
  have hmap := continuousOn_delay_path_prod hγ_cont
  have hF_cont : ContinuousOn (Function.uncurry fun s z ↦ retardedQuasipoly p (γ s) z)
      (Icc a b ×ˢ Set.univ) := by
    have hcomp := (continuous_retardedQuasipoly_uncurry p).comp_continuousOn hmap
    exact hcomp.congr fun ⟨_, _⟩ _ ↦ rfl
  have hF'_cont : ContinuousOn (fun q : ℝ × ℂ ↦ deriv (retardedQuasipoly p (γ q.1)) q.2)
      (Icc a b ×ˢ Set.univ) := by
    have hcomp := (continuous_deriv_retardedQuasipoly_uncurry p).comp_continuousOn hmap
    exact hcomp.congr fun ⟨_, _⟩ _ ↦ rfl
  refine ⟨R, hR, hF_cont, hF'_cont, fun s hs z hzre hznorm hzero ↦ ?_⟩
  have hlt := hRbound (γ s) (hγ_bdd s hs) z (by linarith) hzero
  linarith

/-- **Ruan–Wei theorem for retarded exponential quasipolynomials.**
Along any continuous path of nonnegative delay vectors `γ : ℝ → Fin m → ℝ` on `[a, b]` along
which `retardedQuasipoly p (γ t)` never vanishes on the imaginary axis, the open right-half-plane
zero multiplicity `rhpZeroCount (retardedQuasipoly p (γ t))` is constant on `[a, b]`. -/
theorem ruanWei_rhpZeroCount_eq {n m : ℕ} (p : Fin (m + 1) → Fin n → ℂ)
    {γ : ℝ → Fin m → ℝ} {a b : ℝ} (hγ_cont : ContinuousOn γ (Icc a b))
    (hγ_nonneg : ∀ t ∈ Icc a b, ∀ j, 0 ≤ γ t j)
    (himag : ∀ t ∈ Icc a b, ∀ ω : ℝ, retardedQuasipoly p (γ t) (Complex.I * (ω : ℂ)) ≠ 0)
    {t : ℝ} (ht : t ∈ Icc a b) :
    rhpZeroCount (retardedQuasipoly p (γ t)) = rhpZeroCount (retardedQuasipoly p (γ a)) := by
  obtain ⟨R, hR, hF_cont, hF'_cont, hbound⟩ :=
    retardedQuasipoly_path_hypotheses p ⟨t, ht⟩ hγ_cont hγ_nonneg
  exact rhpZeroCount_eq_of_no_imag_zeros (F := fun s z ↦ retardedQuasipoly p (γ s) z) hR
    (fun s _ ↦ differentiable_retardedQuasipoly p (γ s)) hF_cont hF'_cont hbound himag ht

/-- **Ruan–Wei stability criterion for retarded exponential quasipolynomials.**
If `retardedQuasipoly p (γ a)` has all roots in the open left half-plane and no root crosses the
imaginary axis along the continuous nonnegative delay path `γ` on `[a, b]`, then every root of
`retardedQuasipoly p (γ t)` has negative real part for all `t ∈ [a, b]`. -/
theorem ruanWei_forall_re_neg_of_no_imag_zeros {n m : ℕ} (p : Fin (m + 1) → Fin n → ℂ)
    {γ : ℝ → Fin m → ℝ} {a b : ℝ} (hγ_cont : ContinuousOn γ (Icc a b))
    (hγ_nonneg : ∀ t ∈ Icc a b, ∀ j, 0 ≤ γ t j)
    (himag : ∀ t ∈ Icc a b, ∀ ω : ℝ, retardedQuasipoly p (γ t) (Complex.I * (ω : ℂ)) ≠ 0)
    (hinit : ∀ z : ℂ, retardedQuasipoly p (γ a) z = 0 → z.re < 0)
    {t : ℝ} (ht : t ∈ Icc a b) {z : ℂ} (hz : retardedQuasipoly p (γ t) z = 0) :
    z.re < 0 := by
  obtain ⟨R, hR, hF_cont, hF'_cont, hbound⟩ :=
    retardedQuasipoly_path_hypotheses p ⟨t, ht⟩ hγ_cont hγ_nonneg
  exact forall_re_neg_of_no_imag_zeros (F := fun s z ↦ retardedQuasipoly p (γ s) z) hR
    (fun s _ ↦ differentiable_retardedQuasipoly p (γ s)) hF_cont hF'_cont hbound himag hinit ht hz

end RuanWeiGeneral

/-! ### Matrix Discrete-Delay Characteristic Quasipolynomial -/

section DiscreteDelayCharFun

/-- The characteristic quasipolynomial $\det(z I - J_0 - e^{-\tau z} J_1)$ of the linear
discrete-delay differential system $x'(t) = J_0 x(t) + J_1 x(t - \tau)$. -/
noncomputable def discreteDelayCharFun {d : ℕ} (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ)
    (τ : ℝ) (z : ℂ) : ℂ :=
  ((z • (1 : Matrix (Fin d) (Fin d) ℂ)) - J₀.map Complex.ofReal -
    Complex.exp (-z * (τ : ℂ)) • J₁.map Complex.ofReal).det

/-- Unfolding identity for `ODE.discreteDelayCharFun`. -/
theorem discreteDelayCharFun_def {d : ℕ} (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ) :
    discreteDelayCharFun J₀ J₁ τ = fun z ↦
      ((z • (1 : Matrix (Fin d) (Fin d) ℂ)) - J₀.map Complex.ofReal -
        Complex.exp (-z * (τ : ℂ)) • J₁.map Complex.ofReal).det :=
  rfl

/-- At zero delay `τ = 0`, `discreteDelayCharFun J₀ J₁ 0 z` reduces to the characteristic
polynomial `det (z • 1 - (J₀ + J₁).map ofReal)`. -/
@[simp, grind =]
theorem discreteDelayCharFun_zero_delay {d : ℕ} (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) (z : ℂ) :
    discreteDelayCharFun J₀ J₁ 0 z =
      ((z • (1 : Matrix (Fin d) (Fin d) ℂ)) - (J₀ + J₁).map Complex.ofReal).det := by
  unfold discreteDelayCharFun
  congr 1
  ext i j
  simp [sub_sub]

/-- Conjugate symmetry of `ODE.discreteDelayCharFun`: real matrices yield
`discreteDelayCharFun J₀ J₁ τ (star z) = star (discreteDelayCharFun J₀ J₁ τ z)`. -/
@[grind =]
theorem discreteDelayCharFun_conj {d : ℕ} (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ) (z : ℂ) :
    discreteDelayCharFun J₀ J₁ τ (star z) = star (discreteDelayCharFun J₀ J₁ τ z) := by
  unfold discreteDelayCharFun
  change _ = starRingEnd ℂ _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [← Complex.exp_conj, Matrix.one_apply]
  split_ifs <;> simp

private lemma discreteDelayCharFun_eq_sum {d : ℕ} (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ)
    (τ : ℝ) (z : ℂ) :
    discreteDelayCharFun J₀ J₁ τ z =
      ∑ σ : Equiv.Perm (Fin d),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : Fin d,
            ((if σ i = i then z else 0) - (J₀ (σ i) i : ℂ) -
              Complex.exp (-z * (τ : ℂ)) * (J₁ (σ i) i : ℂ)) := by
  unfold discreteDelayCharFun
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [Matrix.one_apply]

private lemma hasDerivAt_discreteDelayCharFun {d : ℕ} (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ)
    (τ : ℝ) (z : ℂ) :
    HasDerivAt (discreteDelayCharFun J₀ J₁ τ)
      (∑ σ : Equiv.Perm (Fin d),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∑ i : Fin d,
            (∏ j ∈ Finset.univ.erase i,
              ((if σ j = j then z else 0) - (J₀ (σ j) j : ℂ) -
                Complex.exp (-z * (τ : ℂ)) * (J₁ (σ j) j : ℂ))) *
            ((if σ i = i then (1 : ℂ) else 0) -
              Complex.exp (-z * (τ : ℂ)) * (-(τ : ℂ)) * (J₁ (σ i) i : ℂ))) z := by
  have heq : discreteDelayCharFun J₀ J₁ τ = fun w ↦
      ∑ σ : Equiv.Perm (Fin d),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : Fin d,
            ((if σ i = i then w else 0) - (J₀ (σ i) i : ℂ) -
              Complex.exp (-w * (τ : ℂ)) * (J₁ (σ i) i : ℂ)) :=
    funext (discreteDelayCharFun_eq_sum J₀ J₁ τ)
  rw [heq]
  refine HasDerivAt.fun_sum fun σ _ ↦ HasDerivAt.const_mul _ ?_
  have hprod := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin d)))
    (f := fun i w ↦ (if σ i = i then w else 0) - (J₀ (σ i) i : ℂ) -
      Complex.exp (-w * (τ : ℂ)) * (J₁ (σ i) i : ℂ))
    (f' := fun i ↦ (if σ i = i then (1 : ℂ) else 0) -
      Complex.exp (-z * (τ : ℂ)) * (-(τ : ℂ)) * (J₁ (σ i) i : ℂ))
    (x := z) fun i _ ↦ ?_
  · simpa [smul_eq_mul] using hprod
  · have hlin : HasDerivAt (fun w : ℂ ↦ if σ i = i then w else 0)
        (if σ i = i then (1 : ℂ) else 0) z := by
      split_ifs
      · exact hasDerivAt_id z
      · exact hasDerivAt_const z 0
    have hexp_arg : HasDerivAt (fun w : ℂ ↦ -w * (τ : ℂ)) (-(τ : ℂ)) z := by
      simpa using ((hasDerivAt_id z).neg.mul_const (τ : ℂ))
    have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w * (τ : ℂ)) * (J₁ (σ i) i : ℂ))
        (Complex.exp (-z * (τ : ℂ)) * (-(τ : ℂ)) * (J₁ (σ i) i : ℂ)) z :=
      hexp_arg.cexp.mul_const _
    exact (hlin.sub_const (J₀ (σ i) i : ℂ)).fun_sub hexp

/-- For every fixed delay `τ`, `discreteDelayCharFun J₀ J₁ τ` is entire (`Differentiable ℂ`). -/
theorem differentiable_discreteDelayCharFun {d : ℕ} (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ) :
    Differentiable ℂ (discreteDelayCharFun J₀ J₁ τ) :=
  fun z ↦ (hasDerivAt_discreteDelayCharFun J₀ J₁ τ z).differentiableAt

/-- `discreteDelayCharFun J₀ J₁` is jointly continuous in `(τ, z)`. -/
theorem continuous_discreteDelayCharFun_uncurry {d : ℕ} (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun p : ℝ × ℂ ↦ discreteDelayCharFun J₀ J₁ p.1 p.2) := by
  have heq : (fun p : ℝ × ℂ ↦ discreteDelayCharFun J₀ J₁ p.1 p.2) =
      fun p ↦
        ∑ σ : Equiv.Perm (Fin d),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ i : Fin d,
              ((if σ i = i then p.2 else 0) - (J₀ (σ i) i : ℂ) -
                Complex.exp (-p.2 * (p.1 : ℂ)) * (J₁ (σ i) i : ℂ)) :=
    funext fun p ↦ discreteDelayCharFun_eq_sum J₀ J₁ p.1 p.2
  rw [heq]
  refine continuous_finsetSum _ fun σ _ ↦ continuous_const.mul ?_
  refine continuous_finsetProd _ fun i _ ↦ ?_
  have h1 : Continuous (fun p : ℝ × ℂ ↦ if σ i = i then p.2 else 0) := by
    split_ifs <;> fun_prop
  have h2 : Continuous (fun p : ℝ × ℂ ↦ Complex.exp (-p.2 * (p.1 : ℂ)) * (J₁ (σ i) i : ℂ)) :=
    (Complex.continuous_exp.comp
      (continuous_snd.neg.mul (Complex.continuous_ofReal.comp continuous_fst))).mul continuous_const
  exact (h1.sub continuous_const).sub h2

/-- The complex `z`-derivative of `discreteDelayCharFun J₀ J₁` is jointly continuous in `(τ, z)`. -/
theorem continuous_deriv_discreteDelayCharFun_uncurry {d : ℕ} (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun p : ℝ × ℂ ↦ deriv (discreteDelayCharFun J₀ J₁ p.1) p.2) := by
  have heq : (fun p : ℝ × ℂ ↦ deriv (discreteDelayCharFun J₀ J₁ p.1) p.2) =
      fun p ↦
        ∑ σ : Equiv.Perm (Fin d),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∑ i : Fin d,
              (∏ j ∈ Finset.univ.erase i,
                ((if σ j = j then p.2 else 0) - (J₀ (σ j) j : ℂ) -
                  Complex.exp (-p.2 * (p.1 : ℂ)) * (J₁ (σ j) j : ℂ))) *
              ((if σ i = i then (1 : ℂ) else 0) -
                Complex.exp (-p.2 * (p.1 : ℂ)) * (-(p.1 : ℂ)) * (J₁ (σ i) i : ℂ)) :=
    funext fun p ↦ (hasDerivAt_discreteDelayCharFun J₀ J₁ p.1 p.2).deriv
  rw [heq]
  have hτ : Continuous (fun p : ℝ × ℂ ↦ (p.1 : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_fst
  have hexp : Continuous (fun p : ℝ × ℂ ↦ Complex.exp (-p.2 * (p.1 : ℂ))) :=
    Complex.continuous_exp.comp (continuous_snd.neg.mul hτ)
  refine continuous_finsetSum _ fun σ _ ↦ continuous_const.mul ?_
  refine continuous_finsetSum _ fun i _ ↦ Continuous.mul ?_ ?_
  · refine continuous_finsetProd _ fun j _ ↦ ?_
    have h1 : Continuous (fun p : ℝ × ℂ ↦ if σ j = j then p.2 else 0) := by
      split_ifs <;> fun_prop
    exact (h1.sub continuous_const).sub (hexp.mul continuous_const)
  · exact continuous_const.sub ((hexp.mul hτ.neg).mul continuous_const)

/-- **Uniform right-half-plane root radius bound for `ODE.discreteDelayCharFun`.**
For any `σ₀ ≥ 0` and `T : ℝ`, there exists `R > 0` such that for all `τ ∈ [0, T]` and all
`z : ℂ` with `-σ₀ ≤ z.re` and `R ≤ ‖z‖`, the matrix `z • 1 - J₀ - e^{-zτ} J₁` is strictly
diagonally dominant and hence `discreteDelayCharFun J₀ J₁ τ z ≠ 0`. -/
theorem exists_norm_lt_of_discreteDelayCharFun_eq_zero {d : ℕ}
    (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) {σ₀ T : ℝ} (hσ₀ : 0 ≤ σ₀) :
    ∃ R > 0, ∀ τ ∈ Icc (0 : ℝ) T, ∀ z : ℂ, -σ₀ ≤ z.re → R ≤ ‖z‖ →
      discreteDelayCharFun J₀ J₁ τ z ≠ 0 := by
  let M : ℝ := ∑ k : Fin d, ∑ j : Fin d, (‖J₀ k j‖ + ‖J₁ k j‖ * Real.exp (σ₀ * T))
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
  refine ⟨M + 1, by linarith, ?_⟩
  intro τ hτ z hzre hznorm
  rw [discreteDelayCharFun_def]
  set A : Matrix (Fin d) (Fin d) ℂ :=
    (z • (1 : Matrix (Fin d) (Fin d) ℂ)) - J₀.map Complex.ofReal -
      Complex.exp (-z * (τ : ℂ)) • J₁.map Complex.ofReal
  have hexp_le : ‖Complex.exp (-z * (τ : ℂ))‖ ≤ Real.exp (σ₀ * T) := by
    rw [Complex.norm_exp]
    have hre : (-z * (τ : ℂ)).re = -z.re * τ := by simp
    rw [hre]
    refine Real.exp_le_exp.mpr ?_
    have hneg : -z.re ≤ σ₀ := by linarith
    calc -z.re * τ ≤ σ₀ * τ := mul_le_mul_of_nonneg_right hneg hτ.1
      _ ≤ σ₀ * T := mul_le_mul_of_nonneg_left hτ.2 hσ₀
  refine det_ne_zero_of_sum_row_lt_diag fun k ↦ ?_
  have hrow_entry : ∀ j : Fin d,
      ‖(J₀ k j : ℂ) + Complex.exp (-z * (τ : ℂ)) * (J₁ k j : ℂ)‖ ≤
        ‖J₀ k j‖ + ‖J₁ k j‖ * Real.exp (σ₀ * T) := by
    intro j
    calc ‖(J₀ k j : ℂ) + Complex.exp (-z * (τ : ℂ)) * (J₁ k j : ℂ)‖
        ≤ ‖(J₀ k j : ℂ)‖ + ‖Complex.exp (-z * (τ : ℂ)) * (J₁ k j : ℂ)‖ := norm_add_le _ _
      _ = ‖J₀ k j‖ + ‖Complex.exp (-z * (τ : ℂ))‖ * ‖J₁ k j‖ := by simp
      _ ≤ ‖J₀ k j‖ + Real.exp (σ₀ * T) * ‖J₁ k j‖ := by gcongr
      _ = ‖J₀ k j‖ + ‖J₁ k j‖ * Real.exp (σ₀ * T) := by ring
  have hdiag : ‖z‖ - (‖J₀ k k‖ + ‖J₁ k k‖ * Real.exp (σ₀ * T)) ≤ ‖A k k‖ := by
    have hAkk : A k k = z - ((J₀ k k : ℂ) + Complex.exp (-z * (τ : ℂ)) * (J₁ k k : ℂ)) := by
      simp [A, sub_sub]
    rw [hAkk]
    have htri := norm_sub_norm_le z ((J₀ k k : ℂ) + Complex.exp (-z * (τ : ℂ)) * (J₁ k k : ℂ))
    linarith [hrow_entry k]
  have hoff : ∑ j ∈ Finset.univ.erase k, ‖A k j‖ ≤
      ∑ j ∈ Finset.univ.erase k, (‖J₀ k j‖ + ‖J₁ k j‖ * Real.exp (σ₀ * T)) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hne : k ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hAkj : A k j = -((J₀ k j : ℂ) + Complex.exp (-z * (τ : ℂ)) * (J₁ k j : ℂ)) := by
      simp [A, Matrix.one_apply_ne hne]; ring
    rw [hAkj, norm_neg]
    exact hrow_entry j
  have hsum_k :
      (∑ j ∈ Finset.univ.erase k, (‖J₀ k j‖ + ‖J₁ k j‖ * Real.exp (σ₀ * T))) +
        (‖J₀ k k‖ + ‖J₁ k k‖ * Real.exp (σ₀ * T)) ≤ M := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    exact Finset.single_le_sum
      (f := fun i ↦ ∑ j : Fin d, (‖J₀ i j‖ + ‖J₁ i j‖ * Real.exp (σ₀ * T)))
      (fun i _ ↦ Finset.sum_nonneg fun _ _ ↦
        add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le))
      (Finset.mem_univ k)
  linarith

/-- **Uniform spectral gap in the left half-plane for a stable discrete-delay matrix system.**
If `0 ≤ τ` and every root of `discreteDelayCharFun J₀ J₁ τ` has strictly negative real part, then
there exists `α > 0` such that every root satisfies `z.re < -2 * α`, and in particular
`discreteDelayCharFun J₀ J₁ τ z ≠ 0` whenever `-α ≤ z.re`. -/
theorem exists_spectral_gap_of_discreteDelayCharFun {d : ℕ}
    (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstab : ∀ z : ℂ, discreteDelayCharFun J₀ J₁ τ z = 0 → z.re < 0) :
    ∃ α > 0, (∀ z : ℂ, discreteDelayCharFun J₀ J₁ τ z = 0 → z.re < -2 * α) ∧
      (∀ z : ℂ, -α ≤ z.re → discreteDelayCharFun J₀ J₁ τ z ≠ 0) := by
  obtain ⟨R, hR, hbound⟩ :=
    exists_norm_lt_of_discreteDelayCharFun_eq_zero J₀ J₁ (σ₀ := 1) (T := τ) zero_le_one
  let K : Set ℂ := {z : ℂ | -1 ≤ z.re ∧ z.re ≤ 0 ∧ ‖z‖ ≤ R}
  have hK_closed : IsClosed K :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        (isClosed_le continuous_norm continuous_const))
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset hK_closed fun z hz ↦ by
      simpa [mem_closedBall_zero_iff] using hz.2.2
  let Z : Set ℂ := K ∩ {z : ℂ | discreteDelayCharFun J₀ J₁ τ z = 0}
  have hZ_closed : IsClosed Z :=
    hK_closed.inter (isClosed_eq (differentiable_discreteDelayCharFun J₀ J₁ τ).continuous
      continuous_const)
  have hZ_compact : IsCompact Z := hK_compact.of_isClosed_subset hZ_closed Set.inter_subset_left
  have hmemZ : ∀ z : ℂ, -1 ≤ z.re → discreteDelayCharFun J₀ J₁ τ z = 0 → z ∈ Z := by
    intro z hge hfz
    have hnorm : ‖z‖ < R := by
      by_contra hnot; push Not at hnot
      exact hbound τ ⟨hτ, le_rfl⟩ z hge hnot hfz
    exact ⟨⟨hge, (hstab z hfz).le, hnorm.le⟩, hfz⟩
  by_cases hZ_empty : Z.Nonempty
  · obtain ⟨z₀, hz₀Z, hz₀max⟩ :=
      hZ_compact.exists_isMaxOn hZ_empty Complex.continuous_re.continuousOn
    have hz₀neg : z₀.re < 0 := hstab z₀ hz₀Z.2
    have hz₀_ge : -1 ≤ z₀.re := hz₀Z.1.1
    refine ⟨-z₀.re / 3, by linarith, fun z hfz ↦ ?_, fun z hzre hfz ↦ ?_⟩
    · by_cases hge : -1 ≤ z.re
      · have hle : z.re ≤ z₀.re := hz₀max (hmemZ z hge hfz)
        linarith
      · linarith
    · have hle : z.re ≤ z₀.re := hz₀max (hmemZ z (by linarith) hfz)
      linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hZ_empty
    refine ⟨1 / 3, by norm_num, fun z hfz ↦ ?_, fun z hzre hfz ↦ ?_⟩
    · by_contra hnot; push Not at hnot
      have hzZ := hmemZ z (by linarith) hfz
      rw [hZ_empty] at hzZ; exact hzZ
    · have hzZ := hmemZ z (by linarith) hfz
      rw [hZ_empty] at hzZ; exact hzZ

/-- **Ruan–Wei stability criterion for matrix discrete-delay systems.**
If `0 ≤ a`, `discreteDelayCharFun J₀ J₁ a` has all roots in the open left half-plane, and
`discreteDelayCharFun J₀ J₁ τ` never vanishes on the imaginary axis for `τ ∈ [a, b]`, then every
root of `discreteDelayCharFun J₀ J₁ τ` has negative real part for every `τ ∈ [a, b]`. -/
theorem discreteDelayCharFun_forall_re_neg_on_Icc {d : ℕ}
    (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hinit : ∀ z : ℂ, discreteDelayCharFun J₀ J₁ a z = 0 → z.re < 0)
    (himag : ∀ τ ∈ Icc a b, ∀ ω : ℝ,
      discreteDelayCharFun J₀ J₁ τ (Complex.I * (ω : ℂ)) ≠ 0)
    {τ : ℝ} (hτ : τ ∈ Icc a b) {z : ℂ} (hz : discreteDelayCharFun J₀ J₁ τ z = 0) :
    z.re < 0 := by
  obtain ⟨R, hR, hbound⟩ :=
    exists_norm_lt_of_discreteDelayCharFun_eq_zero J₀ J₁ (σ₀ := 0) (T := b) le_rfl
  refine forall_re_neg_of_no_imag_zeros (F := discreteDelayCharFun J₀ J₁) hR
    (fun s _ ↦ differentiable_discreteDelayCharFun J₀ J₁ s)
    (continuous_discreteDelayCharFun_uncurry J₀ J₁).continuousOn
    (continuous_deriv_discreteDelayCharFun_uncurry J₀ J₁).continuousOn
    (fun s hs w hwre hwnorm ↦ hbound s ⟨ha.trans hs.1, hs.2⟩ w (by simpa using hwre) hwnorm)
    himag hinit hτ hz

end DiscreteDelayCharFun

/-! ### Complex Implicit Root Branch and Transversality Theorem -/

section ImplicitRootBranch

/-- **Real-parameter complex implicit root branch theorem.**
Let `F : ℝ → ℂ → ℂ` be `C¹` over `ℝ` at `(τ₀, z₀)` with `F τ₀ z₀ = 0`, complex `z`-derivative
`dz ≠ 0` at `z₀`, and real `τ`-derivative `dτ` at `τ₀`. Then there exist `δ > 0` and a root branch
`lam : ℝ → ℂ` such that `lam τ₀ = z₀`, `F τ (lam τ) = 0` for all `τ ∈ (τ₀ - δ, τ₀ + δ)`, and
`HasDerivAt lam (-dτ / dz) τ₀`. -/
theorem exists_hasDerivAt_rootBranch_of_holomorphic {F : ℝ → ℂ → ℂ} {τ₀ : ℝ} {z₀ dz dτ : ℂ}
    (hC1 : ContDiffAt ℝ 1 (Function.uncurry F) (τ₀, z₀))
    (hzero : F τ₀ z₀ = 0)
    (hdz : HasDerivAt (F τ₀) dz z₀) (hdz_ne : dz ≠ 0)
    (hdτ : HasDerivAt (fun τ ↦ F τ z₀) dτ τ₀) :
    ∃ δ > 0, ∃ lam : ℝ → ℂ,
      lam τ₀ = z₀ ∧
      (∀ τ ∈ Ioo (τ₀ - δ) (τ₀ + δ), F τ (lam τ) = 0) ∧
      HasDerivAt lam (-dτ / dz) τ₀ := by
  let f : ℝ × ℂ → ℂ := Function.uncurry F
  have hf_fderiv : HasFDerivAt f (fderiv ℝ f (τ₀, z₀)) (τ₀, z₀) :=
    (hC1.differentiableAt (by simp)).hasFDerivAt
  have hinr_eq : fderiv ℝ f (τ₀, z₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℂ =
      (ContinuousLinearMap.mulLeftRight ℂ ℂ dz 1).restrictScalars ℝ := by
    have hcomp_fderiv : HasFDerivAt (F τ₀)
        (fderiv ℝ f (τ₀, z₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℂ) z₀ :=
      hf_fderiv.comp z₀ ((hasFDerivAt_const τ₀ z₀).prodMk (hasFDerivAt_id z₀))
    rw [hcomp_fderiv.unique (hdz.hasFDerivAt.restrictScalars ℝ)]
    ext w; simp [mul_comm]
  have hinl_eq : ∀ s : ℝ, (fderiv ℝ f (τ₀, z₀) ∘L ContinuousLinearMap.inl ℝ ℝ ℂ) s = s • dτ := by
    have hinl : HasFDerivAt (fun τ : ℝ ↦ (τ, z₀)) (ContinuousLinearMap.inl ℝ ℝ ℂ) τ₀ :=
      (hasFDerivAt_id τ₀).prodMk (hasFDerivAt_const z₀ τ₀)
    have hcomp_fderiv : HasFDerivAt (fun τ : ℝ ↦ F τ z₀)
        (fderiv ℝ f (τ₀, z₀) ∘L ContinuousLinearMap.inl ℝ ℝ ℂ) τ₀ :=
      HasFDerivAt.comp (g := f) (f := fun τ : ℝ ↦ (τ, z₀)) τ₀ hf_fderiv hinl
    intro s; rw [hcomp_fderiv.unique hdτ.hasFDerivAt]; simp
  let e_dz : ℂ ≃L[ℝ] ℂ :=
    { toFun := fun w ↦ dz * w
      invFun := fun w ↦ dz⁻¹ * w
      map_add' := fun x y ↦ mul_add dz x y
      map_smul' := fun r x ↦ by simp [Complex.real_smul]; ring
      left_inv := fun w ↦ by simp [← mul_assoc, inv_mul_cancel₀ hdz_ne]
      right_inv := fun w ↦ by simp [← mul_assoc, mul_inv_cancel₀ hdz_ne]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hinr_eq_e : fderiv ℝ f (τ₀, z₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℂ = (e_dz : ℂ →L[ℝ] ℂ) := by
    rw [hinr_eq]; ext w; simp [e_dz]
  have hinv : (fderiv ℝ f (τ₀, z₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℂ).IsInvertible :=
    hinr_eq_e ▸ ContinuousLinearMap.isInvertible_equiv
  let lam : ℝ → ℂ := hC1.implicitFunction (by simp) hinv
  have hlam0 : lam τ₀ = z₀ := hC1.implicitFunction_apply_self (by simp) hinv
  have hev : ∀ᶠ τ in 𝓝 τ₀, F τ (lam τ) = 0 := by
    simpa [f, Function.uncurry, hzero] using hC1.eventually_apply_implicitFunction (by simp) hinv
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hderiv : HasDerivAt lam (-dτ / dz) τ₀ := by
    have h1 := (hC1.hasStrictFDerivAt_implicitFunction (by simp) hinv).hasFDerivAt.hasDerivAt
    have hval :
        (-(fderiv ℝ f (τ₀, z₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℂ).inverse ∘L
          (fderiv ℝ f (τ₀, z₀) ∘L ContinuousLinearMap.inl ℝ ℝ ℂ)) (1 : ℝ) = -dτ / dz := by
      simp only [ContinuousLinearMap.comp_apply, neg_apply, hinl_eq 1, one_smul]
      rw [hinr_eq_e, ContinuousLinearMap.inverse_equiv]
      change -(dz⁻¹ * dτ) = -dτ / dz
      ring
    rwa [hval] at h1
  refine ⟨δ, hδ, lam, hlam0, fun τ hτ ↦ hball ?_, hderiv⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩

/-- **Transversality criterion for instability onset across the imaginary axis.**
If `(τ₀, z₀)` is a simple imaginary-axis root (`z₀.re = 0`, `dz ≠ 0`, `dτ ≠ 0`) with positive
inverse-derivative real part `0 < (-dz / dτ).re`, then the crossing speed `(-dτ / dz).re` is
strictly positive and there exists `η > 0` such that for every `τ ∈ (τ₀, τ₀ + η)`, `F τ` has a
root with strictly positive real part. -/
theorem exists_re_pos_root_of_inv_re_pos {F : ℝ → ℂ → ℂ} {τ₀ : ℝ} {z₀ dz dτ : ℂ}
    (hC1 : ContDiffAt ℝ 1 (Function.uncurry F) (τ₀, z₀))
    (hzero : F τ₀ z₀ = 0) (hz₀re : z₀.re = 0)
    (hdz : HasDerivAt (F τ₀) dz z₀) (hdz_ne : dz ≠ 0)
    (hdτ : HasDerivAt (fun τ ↦ F τ z₀) dτ τ₀) (hdτ_ne : dτ ≠ 0)
    (htrans : 0 < (-dz / dτ).re) :
    0 < (-dτ / dz).re ∧
      ∃ η > 0, ∀ τ ∈ Ioo τ₀ (τ₀ + η), ∃ z : ℂ, F τ z = 0 ∧ 0 < z.re := by
  have hspeed : 0 < (-dτ / dz).re := by
    have hinv_eq : -dτ / dz = (-dz / dτ)⁻¹ := by
      field_simp [hdz_ne, hdτ_ne]
    rw [hinv_eq, Complex.inv_re]
    exact div_pos htrans (Complex.normSq_pos.mpr (div_ne_zero (neg_ne_zero.mpr hdz_ne) hdτ_ne))
  refine ⟨hspeed, ?_⟩
  obtain ⟨δ, hδ, lam, hlam0, hroot, hderiv⟩ :=
    exists_hasDerivAt_rootBranch_of_holomorphic hC1 hzero hdz hdz_ne hdτ
  have hre_deriv : HasDerivAt (fun τ ↦ (lam τ).re) (-dτ / dz).re τ₀ := by
    simpa [Function.comp_def] using
      (Complex.reCLM.hasFDerivAt.comp τ₀ hderiv.hasFDerivAt).hasDerivAt
  have hslope := hre_deriv.tendsto_slope_zero_right
  have hev_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ * ((lam (τ₀ + t)).re - (lam τ₀).re) := by
    have hmem : Ioi (0 : ℝ) ∈ 𝓝 (-dτ / dz).re := Ioi_mem_nhds hspeed
    filter_upwards [hslope hmem] with t ht
    simpa [slope_def_field, smul_eq_mul, div_eq_inv_mul] using ht
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_pos
  obtain ⟨ε, hε, hε_prop⟩ := hev_pos
  refine ⟨min δ ε, lt_min hδ hε, fun τ hτ ↦ ?_⟩
  have hτ_mem : τ ∈ Ioo (τ₀ - δ) (τ₀ + δ) :=
    ⟨by linarith [hτ.1], lt_of_lt_of_le hτ.2 (add_le_add_right (min_le_left _ _) _)⟩
  refine ⟨lam τ, hroot τ hτ_mem, ?_⟩
  have ht_pos : 0 < τ - τ₀ := sub_pos.mpr hτ.1
  have ht_lt : dist (τ - τ₀) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    linarith [hτ.2, min_le_right δ ε]
  have hpos_prod := hε_prop ht_lt ht_pos
  rw [add_sub_cancel, hlam0, hz₀re, sub_zero] at hpos_prod
  exact pos_of_mul_pos_right hpos_prod (inv_pos.mpr ht_pos).le

end ImplicitRootBranch

/-! ### Positive and Sharpness Witnesses -/

section Witnesses

private lemma discreteDelayCharFun_fin_one (a b τ : ℝ) (z : ℂ) :
    discreteDelayCharFun (Matrix.of fun (_ _ : Fin 1) ↦ a) (Matrix.of fun (_ _ : Fin 1) ↦ b) τ z =
      z - (a : ℂ) - (b : ℂ) * Complex.exp (-z * (τ : ℂ)) := by
  unfold discreteDelayCharFun
  rw [Matrix.det_fin_one]
  simp [mul_comm]

private lemma scalar_imag_zero_eq {a b τ ω : ℝ} :
    (Complex.I * (ω : ℂ) - (a : ℂ) - (b : ℂ) * Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) = 0) ↔
      (a + b * Real.cos (ω * τ) = 0 ∧ ω + b * Real.sin (ω * τ) = 0) := by
  have hexp : Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) =
      (Real.cos (ω * τ) : ℂ) - (Real.sin (ω * τ) : ℂ) * Complex.I := by
    have harg : -(Complex.I * (ω : ℂ)) * (τ : ℂ) = (-(ω * τ) : ℝ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg]
  rw [hexp, Complex.ext_iff]
  simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, zero_re, zero_im,
    mul_zero, mul_one, zero_mul, sub_zero, zero_sub, add_zero]
  constructor
  · rintro ⟨hre, him⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hre, him⟩
    exact ⟨by linarith, by linarith⟩

/-- **Stability-switch witness for the scalar delay equation `x'(t) = -x(t) - 2 x(t - τ)`.**
With `J₀ = [-1]`, `J₁ = [-2]`, and critical delay `τ₀ = 2π / (3√3)` at Hopf frequency `ω₀ = √3`:
1. At `τ = 0`, every root has `z.re < 0`;
2. At `τ = τ₀`, `I * ω₀` is a root of `discreteDelayCharFun J₀ J₁ τ₀`;
3. For every `τ ∈ [0, τ₀)`, every root has `z.re < 0`;
4. For all `τ` in some right neighborhood `(τ₀, τ₀ + η)`, there exists an unstable root with
   `0 < z.re`. -/
theorem scalar_delay_stability_switch_witness :
    let J₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (-1 : ℝ)
    let J₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (-2 : ℝ)
    let τ₀ : ℝ := 2 * Real.pi / (3 * Real.sqrt 3)
    let ω₀ : ℝ := Real.sqrt 3
    (∀ z : ℂ, discreteDelayCharFun J₀ J₁ 0 z = 0 → z.re < 0) ∧
    discreteDelayCharFun J₀ J₁ τ₀ (Complex.I * (ω₀ : ℂ)) = 0 ∧
    (∀ τ ∈ Ico (0 : ℝ) τ₀, ∀ z : ℂ, discreteDelayCharFun J₀ J₁ τ z = 0 → z.re < 0) ∧
    (∃ η > 0, ∀ τ ∈ Ioo τ₀ (τ₀ + η),
      ∃ z : ℂ, discreteDelayCharFun J₀ J₁ τ z = 0 ∧ 0 < z.re) := by
  intro J₀ J₁ τ₀ ω₀
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hτ₀_pos : 0 < τ₀ := by positivity
  have hω₀τ₀ : ω₀ * τ₀ = 2 * Real.pi / 3 := by
    dsimp [ω₀, τ₀]
    field_simp [hsqrt3_pos.ne']
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  -- (1) Stability at τ = 0
  have hinit : ∀ z : ℂ, discreteDelayCharFun J₀ J₁ 0 z = 0 → z.re < 0 := by
    intro z hz
    rw [discreteDelayCharFun_fin_one] at hz
    have hz3 : z = -3 := by
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Complex.ofReal_neg,
        Complex.ofReal_one, Complex.ofReal_ofNat] at hz
      linear_combination hz
    rw [hz3]
    norm_num
  -- (2) Imaginary root at τ₀
  have hcrit : discreteDelayCharFun J₀ J₁ τ₀ (Complex.I * (ω₀ : ℂ)) = 0 := by
    rw [discreteDelayCharFun_fin_one, scalar_imag_zero_eq, hω₀τ₀, hcos, hsin]
    constructor
    · ring
    · dsimp [ω₀]; ring
  -- (3) Stability on [0, τ₀)
  have hno_imag_lt : ∀ τ ∈ Ico (0 : ℝ) τ₀, ∀ ω : ℝ,
      discreteDelayCharFun J₀ J₁ τ (Complex.I * (ω : ℂ)) ≠ 0 := by
    intro τ hτ ω hzero
    rw [discreteDelayCharFun_fin_one, scalar_imag_zero_eq] at hzero
    obtain ⟨h1, h2⟩ := hzero
    have hcos_eq : Real.cos (ω * τ) = -(1 / 2) := by linarith
    have hsin_eq : Real.sin (ω * τ) = ω / 2 := by linarith
    have hωsq : ω ^ 2 = 3 := by
      have hsc := Real.sin_sq_add_cos_sq (ω * τ)
      rw [hsin_eq, hcos_eq] at hsc
      linarith
    have hω_abs : |ω| = Real.sqrt 3 := by
      rw [← Real.sqrt_sq_eq_abs, hωsq]
    have hprod_lt : |ω| * τ < 2 * Real.pi / 3 := by
      rw [hω_abs]
      calc Real.sqrt 3 * τ < Real.sqrt 3 * τ₀ := mul_lt_mul_of_pos_left hτ.2 hsqrt3_pos
        _ = 2 * Real.pi / 3 := hω₀τ₀
    have hprod_nonneg : 0 ≤ |ω| * τ := mul_nonneg (abs_nonneg ω) hτ.1
    have hcos_abs : Real.cos (|ω| * τ) = -(1 / 2) := by
      rcases le_or_gt 0 ω with hω | hω
      · rw [abs_of_nonneg hω]; exact hcos_eq
      · rw [abs_of_neg hω, neg_mul, Real.cos_neg]; exact hcos_eq
    have hlt_pi : |ω| * τ < Real.pi := by linarith [Real.pi_pos]
    have h2pi3_le : 2 * Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
    have hstrict := Real.strictAntiOn_cos ⟨hprod_nonneg, hlt_pi.le⟩
      ⟨by positivity, h2pi3_le⟩ hprod_lt
    linarith [hcos_abs, hcos]
  have hstab_Ico : ∀ τ ∈ Ico (0 : ℝ) τ₀, ∀ z : ℂ,
      discreteDelayCharFun J₀ J₁ τ z = 0 → z.re < 0 := by
    intro τ hτ z hz
    exact discreteDelayCharFun_forall_re_neg_on_Icc J₀ J₁ le_rfl hinit
      (fun s hs ω ↦ hno_imag_lt s ⟨hs.1, lt_of_le_of_lt hs.2 hτ.2⟩ ω)
      ⟨hτ.1, le_rfl⟩ hz
  -- (4) Transversality at (τ₀, I * ω₀)
  have hunstable : ∃ η > 0, ∀ τ ∈ Ioo τ₀ (τ₀ + η),
      ∃ z : ℂ, discreteDelayCharFun J₀ J₁ τ z = 0 ∧ 0 < z.re := by
    let z₀ : ℂ := Complex.I * (ω₀ : ℂ)
    let F : ℝ → ℂ → ℂ := discreteDelayCharFun J₀ J₁
    have hF_eval : ∀ τ z, F τ z = z + 1 + 2 * Complex.exp (-z * (τ : ℂ)) := by
      intro τ z
      change discreteDelayCharFun J₀ J₁ τ z = _
      rw [discreteDelayCharFun_fin_one]
      push_cast; ring
    have hFun_eq : Function.uncurry F = fun p : ℝ × ℂ ↦
        p.2 + 1 + 2 * Complex.exp (-p.2 * (p.1 : ℂ)) := by
      ext ⟨τ, z⟩; exact hF_eval τ z
    have hC1 : ContDiffAt ℝ 1 (Function.uncurry F) (τ₀, z₀) := by
      rw [hFun_eq]
      have harg : ContDiff ℝ 1 (fun p : ℝ × ℂ ↦ -p.2 * (p.1 : ℂ)) :=
        contDiff_snd.neg.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)
      have hexp : ContDiff ℝ 1 (fun p : ℝ × ℂ ↦ Complex.exp (-p.2 * (p.1 : ℂ))) :=
        ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp harg
      exact ((contDiff_snd.add contDiff_const).add (contDiff_const.mul hexp)).contDiffAt
    have hexp0 : 2 * Complex.exp (-z₀ * (τ₀ : ℂ)) = -(z₀ + 1) := by
      have h0 := hcrit
      rw [discreteDelayCharFun_fin_one] at h0
      simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat] at h0
      linear_combination h0
    let dz : ℂ := 1 - 2 * (τ₀ : ℂ) * Complex.exp (-z₀ * (τ₀ : ℂ))
    let dτ : ℂ := -2 * z₀ * Complex.exp (-z₀ * (τ₀ : ℂ))
    have hdz : HasDerivAt (F τ₀) dz z₀ := by
      have hFτ : F τ₀ = fun z ↦ z + 1 + 2 * Complex.exp (-z * (τ₀ : ℂ)) := funext (hF_eval τ₀)
      rw [hFτ]
      have h1 : HasDerivAt (fun z : ℂ ↦ z + 1) 1 z₀ := (hasDerivAt_id z₀).add_const 1
      have harg : HasDerivAt (fun z : ℂ ↦ -z * (τ₀ : ℂ)) (-(τ₀ : ℂ)) z₀ := by
        simpa using (hasDerivAt_id z₀).neg.mul_const (τ₀ : ℂ)
      convert h1.add (harg.cexp.const_mul (2 : ℂ)) using 1
      dsimp [dz]; ring
    have hdτ : HasDerivAt (fun τ : ℝ ↦ F τ z₀) dτ τ₀ := by
      have hFz : (fun τ : ℝ ↦ F τ z₀) = fun τ : ℝ ↦ z₀ + 1 + 2 * Complex.exp (-z₀ * (τ : ℂ)) :=
        funext fun τ ↦ hF_eval τ z₀
      rw [hFz]
      have hcexp : HasDerivAt (fun τ : ℝ ↦ Complex.exp (-z₀ * (τ : ℂ)))
          (Complex.exp (-z₀ * (τ₀ : ℂ)) * (-z₀)) τ₀ := by
        have harg : HasDerivAt (fun w : ℂ ↦ -z₀ * w) (-z₀) (τ₀ : ℂ) := by
          simpa using (hasDerivAt_id (τ₀ : ℂ)).const_mul (-z₀)
        exact harg.cexp.comp_ofReal
      convert (hcexp.const_mul (2 : ℂ)).const_add (z₀ + 1) using 1
      dsimp [dτ]; ring
    have hz₀_ne : z₀ ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hsqrt3_pos.ne')
    have hz₀1_ne : z₀ + 1 ≠ 0 := by
      intro h; have hre := congrArg Complex.re h; simp [z₀] at hre
    have hdτ_eq : dτ = z₀ * (z₀ + 1) := by
      dsimp [dτ]; linear_combination -z₀ * hexp0
    have hdz_eq : dz = 1 + (τ₀ : ℂ) * (z₀ + 1) := by
      dsimp [dz]; linear_combination -(τ₀ : ℂ) * hexp0
    have hdτ_ne : dτ ≠ 0 := hdτ_eq ▸ mul_ne_zero hz₀_ne hz₀1_ne
    have hdz_ne : dz ≠ 0 := by
      intro h
      have hre := congrArg Complex.re (hdz_eq.symm.trans h)
      simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, z₀, zero_re,
        zero_mul, sub_zero, mul_zero, zero_add] at hre
      linarith
    have htrans : 0 < (-dz / dτ).re := by
      have hratio : -dz / dτ = -((z₀ * (z₀ + 1))⁻¹) - (τ₀ : ℂ) / z₀ := by
        rw [hdz_eq, hdτ_eq]; field_simp [hz₀_ne, hz₀1_ne]; ring
      rw [hratio, sub_re, neg_re]
      have hterm2 : ((τ₀ : ℂ) / z₀).re = 0 := by
        dsimp [z₀]
        have : (τ₀ : ℂ) / (Complex.I * (ω₀ : ℂ)) = (-(τ₀ / ω₀) : ℝ) * Complex.I := by
          field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hsqrt3_pos.ne']
          push_cast; simp [Complex.I_sq]
        rw [this]; simp
      have hprod : z₀ * (z₀ + 1) = (-3 : ℂ) + (ω₀ : ℂ) * Complex.I := by
        dsimp [z₀]
        have hsq : ((ω₀ : ℂ) ^ 2) = 3 := by exact_mod_cast hsqrt3_sq
        calc Complex.I * (ω₀ : ℂ) * (Complex.I * (ω₀ : ℂ) + 1)
            = Complex.I ^ 2 * (ω₀ : ℂ) ^ 2 + (ω₀ : ℂ) * Complex.I := by ring
          _ = (-3 : ℂ) + (ω₀ : ℂ) * Complex.I := by rw [Complex.I_sq, hsq]; ring
      rw [hterm2, sub_zero, hprod, Complex.inv_re]
      have hden : 0 < Complex.normSq ((-3 : ℂ) + (ω₀ : ℂ) * Complex.I) :=
        Complex.normSq_pos.mpr (by rw [← hprod]; exact mul_ne_zero hz₀_ne hz₀1_ne)
      have hnum : ((-3 : ℂ) + (ω₀ : ℂ) * Complex.I).re = -3 := by simp
      rw [hnum]
      exact neg_pos.mpr (div_neg_of_neg_of_pos (by norm_num) hden)
    exact (exists_re_pos_root_of_inv_re_pos hC1 hcrit (by simp [z₀]) hdz hdz_ne hdτ hdτ_ne
      htrans).2
  exact ⟨hinit, hcrit, hstab_Ico, hunstable⟩

/-- **Absolute-stability witness for the scalar delay equation `x'(t) = -2 x(t) - x(t - τ)`.**
With `J₀ = [-2]` and `J₁ = [-1]`, every characteristic root of `discreteDelayCharFun J₀ J₁ τ`
satisfies `z.re < 0` for every nonnegative delay `τ ≥ 0`. -/
theorem scalar_delay_absolute_stability_witness :
    let J₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (-2 : ℝ)
    let J₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (-1 : ℝ)
    ∀ τ : ℝ, 0 ≤ τ → ∀ z : ℂ, discreteDelayCharFun J₀ J₁ τ z = 0 → z.re < 0 := by
  intro J₀ J₁ τ hτ z hz
  rw [discreteDelayCharFun_fin_one] at hz
  by_contra hnot
  push Not at hnot
  have heq : z + 2 = -Complex.exp (-z * (τ : ℂ)) := by
    simp only [Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_one] at hz
    linear_combination hz
  have hnorm_lhs : 2 ≤ ‖z + 2‖ := by
    have hre : 2 ≤ (z + 2).re := by simp; linarith
    exact hre.trans (Complex.re_le_norm (z + 2))
  have hnorm_rhs : ‖-Complex.exp (-z * (τ : ℂ))‖ ≤ 1 := by
    rw [norm_neg, Complex.norm_exp]
    have hre : (-z * (τ : ℂ)).re = -z.re * τ := by simp
    rw [hre]
    have hle : -z.re * τ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hτ
    exact Real.exp_le_one_iff.mpr hle
  rw [heq] at hnorm_lhs
  linarith

end Witnesses

end ODE
