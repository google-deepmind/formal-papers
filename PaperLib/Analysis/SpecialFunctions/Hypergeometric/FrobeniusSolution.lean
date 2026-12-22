module

public import PaperLib.Analysis.SpecialFunctions.Racah

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Generalized Hypergeometric Differential Equation, Frobenius Solutions, and Monodromy Polynomials

This module develops the complex analytic and algebraic theory of the order-`n` generalized
hypergeometric differential equation using the Euler differential operator `θ = z d/dz`:

1. **Euler differential operator `θ = z d/dz` and polynomial operators `P(θ)`**
   (`Hypergeometric.eulerThetaOp`, `Hypergeometric.iterEulerThetaOp`, `Hypergeometric.evalThetaOp`,
   `Hypergeometric.hypergeometricPolyRight`, `Hypergeometric.hypergeometricPolyLeft`,
   `Hypergeometric.hypergeometricDiffOp`): linearity, operator multiplication `P(θ) ∘ Q(θ)`,
   conjugation shift `P(θ)(z ^ c * g(z)) = z ^ c * P(θ + c)(g(z))` on `Complex.slitPlane`, and
   termwise action `P(θ)(∑' m, a m * z ^ m) = ∑' m, P(m) * a m * z ^ m` on the open unit disk.
2. **Unit-disk convergence, analyticity, and Frobenius solutions**
   (`Hypergeometric.NonResonantLower`, `Hypergeometric.summable_generalized_of_norm_lt_one`,
   `Hypergeometric.analyticOnNhd_generalized_ball`, `Hypergeometric.frobeniusBranch`,
   `Hypergeometric.hypergeometricDiffOp_frobeniusBranch_eq_zero`): convergence and analyticity of
   `ₚF_q` (`p ≤ q + 1`) on `‖z‖ < 1` via `Complex.regularizedHGFun`, and verification that each
   Frobenius branch `y_j(z) = z ^ (1 - β j) * ₙ₊₁Fₙ(1 + α - β j; 1 + β̂_j - β j; z)` annihilates
   `∏_k (θ + β k - 1) - z ∏_k (θ + α k)` on `Complex.slitPlane ∩ Metric.ball 0 1`.
3. **Linear independence of Frobenius branches** (`Hypergeometric.NonResonantDiff`,
   `Hypergeometric.linearIndependent_frobeniusBranch`): under non-resonance
   `∀ i ≠ j, ∀ k : ℤ, β i - β j ≠ k`, the `n + 1` Frobenius branches are `ℂ`-linearly independent
   on `Complex.slitPlane ∩ Metric.ball 0 1`.
4. **Exponential-root monodromy characteristic polynomials** (`Hypergeometric.expRootPoly`,
   `Hypergeometric.isCoprime_expRootPoly_iff`): monicity, degree, constant term, and the
   coprimality criterion `IsCoprime (expRootPoly α) (expRootPoly β) ↔ ∀ i j k, α i - β j ≠ k`.

## Main declarations

* `Hypergeometric.eulerThetaOp`, `Hypergeometric.iterEulerThetaOp`, `Hypergeometric.evalThetaOp`,
  `Hypergeometric.evalThetaOp_mul`, `Hypergeometric.evalThetaOp_cpow_mul`,
  `Hypergeometric.evalThetaOp_pow_series`.
* `Hypergeometric.hypergeometricPolyRight`, `Hypergeometric.hypergeometricPolyLeft`,
  `Hypergeometric.hypergeometricDiffOp`.
* `Hypergeometric.NonResonantLower`, `Hypergeometric.summable_generalized_of_norm_lt_one`,
  `Hypergeometric.analyticOnNhd_generalized_ball`, `Hypergeometric.frobeniusBranch`,
  `Hypergeometric.hypergeometricDiffOp_frobeniusBranch_eq_zero`.
* `Hypergeometric.NonResonantDiff`, `Hypergeometric.linearIndependent_frobeniusBranch`.
* `Hypergeometric.expRootPoly`, `Hypergeometric.expRootPoly_monic`,
  `Hypergeometric.expRootPoly_natDegree`, `Hypergeometric.expRootPoly_degree`,
  `Hypergeometric.expRootPoly_eval_zero`, `Hypergeometric.isCoprime_expRootPoly_iff`.
-/

@[expose] public section

noncomputable section

namespace Hypergeometric

open Filter Finset Polynomial
open scoped Nat Topology

/-! ### 1. Euler Differential Operator `θ = z d/dz` and Polynomial Operators `P(θ)` -/

section EulerTheta

/-- The complex Euler differential operator `(θ f)(z) = z * deriv f z`. -/
def eulerThetaOp (f : ℂ → ℂ) (z : ℂ) : ℂ := z * deriv f z

/-- Definitional expansion of `Hypergeometric.eulerThetaOp`. -/
theorem eulerThetaOp_def (f : ℂ → ℂ) : eulerThetaOp f = fun z ↦ z * deriv f z := rfl

/-- Pointwise evaluation of `Hypergeometric.eulerThetaOp`. -/
@[simp, grind =] theorem eulerThetaOp_apply (f : ℂ → ℂ) (z : ℂ) :
    eulerThetaOp f z = z * deriv f z := rfl

/-- The Euler operator annihilates the zero function. -/
theorem eulerThetaOp_zero (z : ℂ) : eulerThetaOp (0 : ℂ → ℂ) z = 0 := by
  simp [eulerThetaOp_apply]

/-- The Euler operator annihilates every constant function. -/
theorem eulerThetaOp_const (c z : ℂ) : eulerThetaOp (fun _ ↦ c) z = 0 := by
  simp [eulerThetaOp_apply]

/-- Scalar homogeneity of `Hypergeometric.eulerThetaOp`. -/
theorem eulerThetaOp_const_mul (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    eulerThetaOp (fun w ↦ c * f w) z = c * eulerThetaOp f z := by
  rw [eulerThetaOp_apply, eulerThetaOp_apply, deriv_const_mul_field]; ring

/-- Additivity of `Hypergeometric.eulerThetaOp` on differentiable functions. -/
theorem eulerThetaOp_add {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) :
    eulerThetaOp (fun w ↦ f w + g w) z = eulerThetaOp f z + eulerThetaOp g z := by
  rw [eulerThetaOp_apply, eulerThetaOp_apply, eulerThetaOp_apply, deriv_fun_add hf hg]; ring

/-- Finite-sum additivity of `Hypergeometric.eulerThetaOp`. -/
theorem eulerThetaOp_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ) {z : ℂ}
    (hF : ∀ i ∈ s, DifferentiableAt ℂ (F i) z) :
    eulerThetaOp (fun w ↦ ∑ i ∈ s, F i w) z = ∑ i ∈ s, eulerThetaOp (F i) z := by
  rw [eulerThetaOp_apply, deriv_fun_sum hF, mul_sum]; exact sum_congr rfl fun _ _ ↦ rfl

/-- Congruence of `Hypergeometric.eulerThetaOp` under local equality in `𝓝 z`. -/
theorem eulerThetaOp_congr_of_eventuallyEq {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    eulerThetaOp f z = eulerThetaOp g z := by
  rw [eulerThetaOp_apply, eulerThetaOp_apply, h.deriv_eq]

/-- Product rule for `θ = z d/dz` acting on `w ↦ w ^ c * g w` for `z ∈ Complex.slitPlane`. -/
theorem eulerThetaOp_cpow_mul (c : ℂ) {g : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ Complex.slitPlane) (hg : DifferentiableAt ℂ g z) :
    eulerThetaOp (fun w ↦ w ^ c * g w) z = z ^ c * (c * g z + eulerThetaOp g z) := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hd_mul : HasDerivAt (fun w : ℂ ↦ w ^ c * g w)
      (c * z ^ (c - 1) * g z + z ^ c * deriv g z) z :=
    (Complex.hasStrictDerivAt_cpow_const hz).hasDerivAt.mul hg.hasDerivAt
  have hpow : z * z ^ (c - 1) = z ^ c := by
    calc z * z ^ (c - 1) = z ^ (1 : ℂ) * z ^ (c - 1) := by rw [Complex.cpow_one]
      _ = z ^ (1 + (c - 1)) := (Complex.cpow_add 1 (c - 1) hz0).symm
      _ = z ^ c := by ring_nf
  rw [eulerThetaOp_apply, eulerThetaOp_apply, hd_mul.deriv]
  linear_combination c * g z * hpow

/-- Analyticity is preserved by `Hypergeometric.eulerThetaOp`. -/
theorem analyticAt_eulerThetaOp {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (eulerThetaOp f) z := by
  rw [eulerThetaOp_def]; exact analyticAt_id.mul hf.deriv

/-- The `k`-th iterate `θ^k` of the Euler differential operator. -/
def iterEulerThetaOp (k : ℕ) (f : ℂ → ℂ) : ℂ → ℂ := eulerThetaOp^[k] f

/-- Definitional expansion of `Hypergeometric.iterEulerThetaOp`. -/
theorem iterEulerThetaOp_def (k : ℕ) (f : ℂ → ℂ) :
    iterEulerThetaOp k f = eulerThetaOp^[k] f := rfl

@[simp, grind =] theorem iterEulerThetaOp_zero (f : ℂ → ℂ) : iterEulerThetaOp 0 f = f := rfl

@[simp, grind =] theorem iterEulerThetaOp_succ (k : ℕ) (f : ℂ → ℂ) :
    iterEulerThetaOp (k + 1) f = eulerThetaOp (iterEulerThetaOp k f) :=
  Function.iterate_succ_apply' eulerThetaOp k f

@[simp] theorem iterEulerThetaOp_zero_fun (k : ℕ) (z : ℂ) :
    iterEulerThetaOp k (0 : ℂ → ℂ) z = 0 := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    have h0 : iterEulerThetaOp k (0 : ℂ → ℂ) = 0 := funext ih
    simp [iterEulerThetaOp_succ, h0]

/-- Scalar homogeneity of `Hypergeometric.iterEulerThetaOp`. -/
theorem iterEulerThetaOp_const_mul (k : ℕ) (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    iterEulerThetaOp k (fun w ↦ c * f w) z = c * iterEulerThetaOp k f z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    have hfun : iterEulerThetaOp k (fun w ↦ c * f w) = fun w ↦ c * iterEulerThetaOp k f w :=
      funext ih
    rw [iterEulerThetaOp_succ, iterEulerThetaOp_succ, hfun, eulerThetaOp_const_mul]

/-- Local congruence of `Hypergeometric.iterEulerThetaOp` in `𝓝 z`. -/
theorem iterEulerThetaOp_congr_of_eventuallyEq (k : ℕ) {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    iterEulerThetaOp k f =ᶠ[𝓝 z] iterEulerThetaOp k g := by
  induction k with
  | zero => exact h
  | succ k ih =>
    filter_upwards [ih.eventuallyEq_nhds] with w hw
    rw [iterEulerThetaOp_succ, iterEulerThetaOp_succ]; exact eulerThetaOp_congr_of_eventuallyEq hw

/-- Analyticity is preserved by `Hypergeometric.iterEulerThetaOp`. -/
theorem analyticAt_iterEulerThetaOp (k : ℕ) {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (iterEulerThetaOp k f) z := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [iterEulerThetaOp_succ]; exact analyticAt_eulerThetaOp ih

/-- Polynomial differential operator `P(θ)` evaluated on `f` at `z`. -/
def evalThetaOp (P : ℂ[X]) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  P.sum fun k c ↦ c * iterEulerThetaOp k f z

/-- Definitional expansion of `Hypergeometric.evalThetaOp`. -/
theorem evalThetaOp_def (P : ℂ[X]) (f : ℂ → ℂ) (z : ℂ) :
    evalThetaOp P f z = P.sum fun k c ↦ c * iterEulerThetaOp k f z := rfl

@[simp] theorem evalThetaOp_zero (f : ℂ → ℂ) (z : ℂ) : evalThetaOp 0 f z = 0 := by
  simp [evalThetaOp_def]

@[simp] theorem evalThetaOp_C (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    evalThetaOp (C c) f z = c * f z := by
  rw [evalThetaOp_def, Polynomial.sum_C_index (by simp), iterEulerThetaOp_zero]

@[simp] theorem evalThetaOp_one (f : ℂ → ℂ) (z : ℂ) : evalThetaOp 1 f z = f z := by
  rw [← map_one C, evalThetaOp_C, one_mul]

@[simp] theorem evalThetaOp_X (f : ℂ → ℂ) (z : ℂ) : evalThetaOp X f z = eulerThetaOp f z := by
  rw [evalThetaOp_def, Polynomial.sum_X_index (by simp), one_mul, iterEulerThetaOp_succ,
    iterEulerThetaOp_zero]

/-- Monomial evaluation `evalThetaOp (X ^ k) f z = iterEulerThetaOp k f z`. -/
@[simp] theorem evalThetaOp_X_pow (k : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    evalThetaOp (X ^ k) f z = iterEulerThetaOp k f z := by
  rw [evalThetaOp_def, Polynomial.sum, Polynomial.support_X_pow]; simp

/-- Additivity of `Hypergeometric.evalThetaOp` in the polynomial argument. -/
theorem evalThetaOp_add (P Q : ℂ[X]) (f : ℂ → ℂ) (z : ℂ) :
    evalThetaOp (P + Q) f z = evalThetaOp P f z + evalThetaOp Q f z := by
  classical
  let s := P.support ∪ Q.support
  have hPQ : ∑ k ∈ (P + Q).support, (P + Q).coeff k * iterEulerThetaOp k f z =
      ∑ k ∈ s, (P + Q).coeff k * iterEulerThetaOp k f z :=
    sum_subset Polynomial.support_add fun k _ hk ↦ by rw [notMem_support_iff.mp hk, zero_mul]
  have hP : ∑ k ∈ P.support, P.coeff k * iterEulerThetaOp k f z =
      ∑ k ∈ s, P.coeff k * iterEulerThetaOp k f z :=
    sum_subset subset_union_left fun k _ hk ↦ by rw [notMem_support_iff.mp hk, zero_mul]
  have hQ : ∑ k ∈ Q.support, Q.coeff k * iterEulerThetaOp k f z =
      ∑ k ∈ s, Q.coeff k * iterEulerThetaOp k f z :=
    sum_subset subset_union_right fun k _ hk ↦ by rw [notMem_support_iff.mp hk, zero_mul]
  rw [evalThetaOp_def, evalThetaOp_def, evalThetaOp_def, Polynomial.sum, Polynomial.sum,
    Polynomial.sum, hPQ, hP, hQ, ← sum_add_distrib]
  exact sum_congr rfl fun k _ ↦ by rw [coeff_add, add_mul]

/-- Scalar-polynomial multiplication for `Hypergeometric.evalThetaOp`. -/
theorem evalThetaOp_C_mul (c : ℂ) (P : ℂ[X]) (f : ℂ → ℂ) (z : ℂ) :
    evalThetaOp (C c * P) f z = c * evalThetaOp P f z := by
  rw [evalThetaOp_def, evalThetaOp_def, Polynomial.sum, Polynomial.sum, mul_sum]
  have hsub : (C c * P).support ⊆ P.support := fun k hk ↦ by
    rw [mem_support_iff] at hk ⊢; rw [coeff_C_mul] at hk; exact right_ne_zero_of_mul hk
  rw [sum_subset hsub (fun k _ hk ↦ by rw [notMem_support_iff.mp hk, zero_mul])]
  exact sum_congr rfl fun k _ ↦ by rw [coeff_C_mul, mul_assoc]

/-- Local congruence of `Hypergeometric.evalThetaOp` under equality in `𝓝 z`. -/
theorem evalThetaOp_congr_of_eventuallyEq (P : ℂ[X]) {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    evalThetaOp P f z = evalThetaOp P g z := by
  rw [evalThetaOp_def, evalThetaOp_def, Polynomial.sum, Polynomial.sum]
  exact sum_congr rfl fun k _ ↦ by rw [(iterEulerThetaOp_congr_of_eventuallyEq k h).eq_of_nhds]

/-- Analyticity is preserved by `Hypergeometric.evalThetaOp`. -/
theorem analyticAt_evalThetaOp (P : ℂ[X]) {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (evalThetaOp P f) z := by
  have hfun : evalThetaOp P f = fun w ↦ ∑ k ∈ P.support, P.coeff k * iterEulerThetaOp k f w := rfl
  rw [hfun]
  exact Finset.analyticAt_fun_sum P.support fun k _ ↦
    analyticAt_const.mul (analyticAt_iterEulerThetaOp k hf)

/-- Action of `X * P` via `θ` on an analytic function. -/
theorem evalThetaOp_X_mul (P : ℂ[X]) {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    evalThetaOp (X * P) f z = eulerThetaOp (evalThetaOp P f) z := by
  have hfun : evalThetaOp P f = fun w ↦ ∑ k ∈ P.support, P.coeff k * iterEulerThetaOp k f w := rfl
  have hsupp : (P * X).support = P.support.map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext k; cases k <;> simp [coeff_mul_X]
  rw [hfun, eulerThetaOp_finset_sum]
  · calc evalThetaOp (X * P) f z = evalThetaOp (P * X) f z := by rw [mul_comm]
      _ = ∑ k ∈ P.support, P.coeff k * iterEulerThetaOp (k + 1) f z := by
          rw [evalThetaOp_def, Polynomial.sum, hsupp, sum_map]
          exact sum_congr rfl fun k _ ↦ by simp [coeff_mul_X]
      _ = ∑ k ∈ P.support, eulerThetaOp (fun w ↦ P.coeff k * iterEulerThetaOp k f w) z :=
          sum_congr rfl fun k _ ↦ by rw [eulerThetaOp_const_mul, iterEulerThetaOp_succ]
  · intro k _; exact (analyticAt_const.mul (analyticAt_iterEulerThetaOp k hf)).differentiableAt

/-- Operator multiplication `(P * Q)(θ) f = P(θ)(Q(θ) f)` for analytic `f`. -/
theorem evalThetaOp_mul (P Q : ℂ[X]) {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    evalThetaOp (P * Q) f z = evalThetaOp P (evalThetaOp Q f) z := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ => rw [add_mul, evalThetaOp_add, evalThetaOp_add, ih₁, ih₂]
  | monomial k a =>
    induction k generalizing z with
    | zero => rw [monomial_zero_left, evalThetaOp_C_mul, evalThetaOp_C]
    | succ k ihk =>
      have hmon : monomial (k + 1) a = X * monomial k a := by rw [mul_comm, monomial_mul_X]
      rw [hmon, mul_assoc, evalThetaOp_X_mul _ hf,
        evalThetaOp_X_mul _ (analyticAt_evalThetaOp Q hf)]
      refine eulerThetaOp_congr_of_eventuallyEq ?_
      filter_upwards [hf.eventually_analyticAt] with w hw using ihk hw

private lemma analyticAt_cpow_const (c : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    AnalyticAt ℂ (fun w : ℂ ↦ w ^ c) z := by
  have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ w ^ c) Complex.slitPlane := fun w hw ↦
    ((Complex.hasStrictDerivAt_cpow_const hw).hasDerivAt.differentiableAt).differentiableWithinAt
  exact (hdiff.analyticOnNhd Complex.isOpen_slitPlane) z hz

/-- **Shift identity for `P(θ)`**: for `g` analytic at `z ∈ Complex.slitPlane`,
`P(θ)(w ↦ w ^ c * g w) z = z ^ c * P(θ + c)(g) z`. -/
theorem evalThetaOp_cpow_mul (P : ℂ[X]) (c : ℂ) {g : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ Complex.slitPlane) (hg : AnalyticAt ℂ g z) :
    evalThetaOp P (fun w ↦ w ^ c * g w) z = z ^ c * evalThetaOp (P.comp (X + C c)) g z := by
  induction P using Polynomial.induction_on' generalizing z with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [evalThetaOp_add, Polynomial.add_comp, evalThetaOp_add, mul_add, ih₁ hz hg, ih₂ hz hg]
  | monomial k a =>
    induction k generalizing z with
    | zero => rw [monomial_zero_left, Polynomial.C_comp, evalThetaOp_C, evalThetaOp_C]; ring
    | succ k ihk =>
      have hmon : monomial (k + 1) a = X * monomial k a := by rw [mul_comm, monomial_mul_X]
      have hmul_ana : AnalyticAt ℂ (fun w ↦ w ^ c * g w) z :=
        (analyticAt_cpow_const c hz).mul hg
      rw [hmon, evalThetaOp_X_mul _ hmul_ana]
      have hev : evalThetaOp (monomial k a) (fun w ↦ w ^ c * g w) =ᶠ[𝓝 z]
          fun w ↦ w ^ c * evalThetaOp ((monomial k a).comp (X + C c)) g w := by
        filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz, hg.eventually_analyticAt]
          with w hw hgw
        exact ihk hw hgw
      rw [eulerThetaOp_congr_of_eventuallyEq hev,
        eulerThetaOp_cpow_mul c hz
          (analyticAt_evalThetaOp ((monomial k a).comp (X + C c)) hg).differentiableAt,
        ← evalThetaOp_X_mul _ hg, ← evalThetaOp_C_mul, ← evalThetaOp_add]
      congr 2
      rw [Polynomial.mul_comp, Polynomial.X_comp, add_mul, add_comm]

private lemma hasSum_eulerThetaOp_of_hasSum_pow_series {a : ℕ → ℂ} {g : ℂ → ℂ}
    (hg : ∀ w : ℂ, ‖w‖ < 1 → HasSum (fun m : ℕ ↦ a m * w ^ m) (g w)) :
    ∀ w : ℂ, ‖w‖ < 1 → HasSum (fun m : ℕ ↦ (m : ℂ) * a m * w ^ m) (eulerThetaOp g w) := by
  intro z hz
  set R : ℝ := (‖z‖ + 1) / 2 with hR_def
  set R' : ℝ := (R + 1) / 2 with hR'_def
  have hR0 : 0 < R := by rw [hR_def]; positivity
  have hR1 : R < 1 := by rw [hR_def]; linarith
  have hRR' : R < R' := by rw [hR'_def]; linarith
  have hR'0 : 0 < R' := hR0.trans hRR'
  have hR'1 : R' < 1 := by rw [hR'_def]; linarith
  have hzR : z ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, hR_def]; linarith
  have hsum_R' : Summable (fun m : ℕ ↦ a m * (R' : ℂ) ^ m) :=
    (hg (R' : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg hR'0.le]; exact hR'1)).summable
  have htend0 : Tendsto (fun m : ℕ ↦ ‖a m * (R' : ℂ) ^ m‖) atTop (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using hsum_R'.tendsto_cofinite_zero.norm
  obtain ⟨C, hC_pos, hC⟩ : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ‖a m‖ * R' ^ m ≤ C := by
    obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ htend0).subset_closedBall 0
    refine ⟨max B 1, by positivity, fun m ↦ ?_⟩
    have hm : ‖a m * (R' : ℂ) ^ m‖ ≤ B := by
      have := hB (Set.mem_range_self m)
      rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_norm] at this
    calc ‖a m‖ * R' ^ m = ‖a m * (R' : ℂ) ^ m‖ := by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR'0.le]
      _ ≤ max B 1 := hm.trans (le_max_left _ _)
  let q : ℝ := R / R'
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one hR'0).mpr hRR'
  let f : ℕ → ℂ → ℂ := fun m w ↦ a m * w ^ m
  let f' : ℕ → ℂ → ℂ := fun m w ↦ (m : ℂ) * a m * w ^ (m - 1)
  let u : ℕ → ℝ := fun m ↦ match m with
    | 0 => 0
    | k + 1 => (C / R') * ((k + 1 : ℝ) * q ^ k)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    have hgeom : Summable (fun k : ℕ ↦ (k : ℝ) * q ^ k) := by
      simpa only [pow_one] using
        summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hq0])
    have hgeom' : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) * q ^ k) := by
      simpa [add_mul, one_mul] using hgeom.add (summable_geometric_of_lt_one hq0 hq1)
    exact hgeom'.mul_left (C / R')
  have hf_deriv : ∀ m w, w ∈ Metric.ball (0 : ℂ) R → HasDerivAt (f m) (f' m w) w := fun m w _ ↦
    ((hasDerivAt_pow m w).const_mul (a m)).congr_deriv (by dsimp [f']; ring)
  have hf_bound : ∀ m w, w ∈ Metric.ball (0 : ℂ) R → ‖f' m w‖ ≤ u m := by
    intro m w hw; rw [Metric.mem_ball, dist_zero_right] at hw
    cases m with
    | zero => simp [f', u]
    | succ k =>
      dsimp only [f', u]
      rw [Nat.add_sub_cancel, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
      have h1 : ‖a (k + 1)‖ ≤ C / R' ^ (k + 1) := by
        rw [le_div_iff₀ (pow_pos hR'0 _)]; exact hC (k + 1)
      have h2 : ‖w‖ ^ k ≤ R ^ k := pow_le_pow_left₀ (norm_nonneg w) hw.le k
      calc ((k + 1 : ℕ) : ℝ) * ‖a (k + 1)‖ * ‖w‖ ^ k
          ≤ ((k + 1 : ℕ) : ℝ) * (C / R' ^ (k + 1)) * R ^ k := by gcongr
        _ = (C / R') * (((k : ℝ) + 1) * q ^ k) := by
            simp only [q, div_pow, pow_succ, Nat.cast_add, Nat.cast_one]; field_simp [hR'0.ne']
  have hd := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℂ) R) (y₀ := 0) hu
    Metric.isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected hf_deriv hf_bound
    (Metric.mem_ball_self hR0) (hg 0 (by simp)).summable hzR
  have hcongr : (fun w : ℂ ↦ ∑' m, f m w) =ᶠ[𝓝 z] g := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : ℂ) 1 by
      simpa [Metric.mem_ball, dist_zero_right] using hz)] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw; exact (hg w hw).tsum_eq
  have hsum_f' : HasSum (fun m ↦ f' m z) (deriv g z) := by
    rw [(hd.congr_of_eventuallyEq hcongr.symm).deriv]
    exact (Summable.of_norm_bounded hu (fun m ↦ hf_bound m z hzR)).hasSum
  rw [eulerThetaOp_apply]
  refine (hsum_f'.mul_left z).congr_fun fun m ↦ ?_
  cases m with
  | zero => simp [f']
  | succ k => dsimp only [f']; rw [Nat.add_sub_cancel, pow_succ]; ring

/-- Iterated termwise action of `θ^k` on a unit-disk power series. -/
theorem hasSum_iterEulerThetaOp_pow_series (k : ℕ) {a : ℕ → ℂ} {g : ℂ → ℂ}
    (hg : ∀ w : ℂ, ‖w‖ < 1 → HasSum (fun m : ℕ ↦ a m * w ^ m) (g w)) :
    ∀ w : ℂ, ‖w‖ < 1 → HasSum (fun m : ℕ ↦ (m : ℂ) ^ k * a m * w ^ m) (iterEulerThetaOp k g w) := by
  induction k with
  | zero => intro w hw; simpa [iterEulerThetaOp_zero] using hg w hw
  | succ k ih =>
    intro w hw
    rw [iterEulerThetaOp_succ]
    exact (hasSum_eulerThetaOp_of_hasSum_pow_series ih w hw).congr_fun fun m ↦ by
      rw [pow_succ]; ring

/-- Termwise `HasSum` action of `P(θ)` on a unit-disk power series. -/
theorem hasSum_evalThetaOp_pow_series (P : ℂ[X]) {a : ℕ → ℂ} {g : ℂ → ℂ}
    (hg : ∀ w : ℂ, ‖w‖ < 1 → HasSum (fun m : ℕ ↦ a m * w ^ m) (g w))
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ ↦ P.eval (m : ℂ) * a m * z ^ m) (evalThetaOp P g z) := by
  have hsum : HasSum (fun m : ℕ ↦ ∑ k ∈ P.support, P.coeff k * ((m : ℂ) ^ k * a m * z ^ m))
      (∑ k ∈ P.support, P.coeff k * iterEulerThetaOp k g z) :=
    hasSum_sum fun k _ ↦ (hasSum_iterEulerThetaOp_pow_series k hg z hz).mul_left (P.coeff k)
  rw [evalThetaOp_def, Polynomial.sum]
  refine hsum.congr_fun fun m ↦ ?_
  rw [Polynomial.eval_eq_sum, Polynomial.sum, sum_mul, sum_mul]
  exact sum_congr rfl fun k _ ↦ by ring

/-- Termwise `tsum` action of `P(θ)` on a unit-disk power series:
`evalThetaOp P g z = ∑' m, P.eval (m : ℂ) * a m * z ^ m`. -/
theorem evalThetaOp_pow_series (P : ℂ[X]) {a : ℕ → ℂ} {g : ℂ → ℂ}
    (hg : ∀ w : ℂ, ‖w‖ < 1 → HasSum (fun m : ℕ ↦ a m * w ^ m) (g w))
    {z : ℂ} (hz : ‖z‖ < 1) :
    evalThetaOp P g z = ∑' m : ℕ, P.eval (m : ℂ) * a m * z ^ m :=
  (hasSum_evalThetaOp_pow_series P hg hz).tsum_eq.symm

/-- The lower-parameter operator polynomial `∏ j, (X + C (β j - 1))`. -/
def hypergeometricPolyRight {n : ℕ} (β : Fin n → ℂ) : ℂ[X] :=
  ∏ j : Fin n, (X + C (β j - 1))

/-- Definitional expansion of `Hypergeometric.hypergeometricPolyRight`. -/
theorem hypergeometricPolyRight_def {n : ℕ} (β : Fin n → ℂ) :
    hypergeometricPolyRight β = ∏ j : Fin n, (X + C (β j - 1)) := rfl

@[simp] theorem eval_hypergeometricPolyRight {n : ℕ} (β : Fin n → ℂ) (x : ℂ) :
    (hypergeometricPolyRight β).eval x = ∏ j : Fin n, (x + (β j - 1)) := by
  rw [hypergeometricPolyRight_def, eval_prod]
  exact prod_congr rfl fun _ _ ↦ by simp

/-- The upper-parameter operator polynomial `∏ j, (X + C (α j))`. -/
def hypergeometricPolyLeft {n : ℕ} (α : Fin n → ℂ) : ℂ[X] :=
  ∏ j : Fin n, (X + C (α j))

/-- Definitional expansion of `Hypergeometric.hypergeometricPolyLeft`. -/
theorem hypergeometricPolyLeft_def {n : ℕ} (α : Fin n → ℂ) :
    hypergeometricPolyLeft α = ∏ j : Fin n, (X + C (α j)) := rfl

@[simp] theorem eval_hypergeometricPolyLeft {n : ℕ} (α : Fin n → ℂ) (x : ℂ) :
    (hypergeometricPolyLeft α).eval x = ∏ j : Fin n, (x + α j) := by
  rw [hypergeometricPolyLeft_def, eval_prod]
  exact prod_congr rfl fun _ _ ↦ by simp

/-- The order-`n` generalized hypergeometric differential operator
`(∏_j (θ + β_j - 1) - z ∏_j (θ + α_j)) f`. -/
def hypergeometricDiffOp {n : ℕ} (α β : Fin n → ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  evalThetaOp (hypergeometricPolyRight β) f z - z * evalThetaOp (hypergeometricPolyLeft α) f z

/-- Definitional expansion of `Hypergeometric.hypergeometricDiffOp`. -/
theorem hypergeometricDiffOp_def {n : ℕ} (α β : Fin n → ℂ) (f : ℂ → ℂ) :
    hypergeometricDiffOp α β f = fun z ↦
      evalThetaOp (hypergeometricPolyRight β) f z -
        z * evalThetaOp (hypergeometricPolyLeft α) f z := rfl

/-- Pointwise evaluation of `Hypergeometric.hypergeometricDiffOp`. -/
@[simp, grind =] theorem hypergeometricDiffOp_apply {n : ℕ} (α β : Fin n → ℂ)
    (f : ℂ → ℂ) (z : ℂ) :
    hypergeometricDiffOp α β f z =
      evalThetaOp (hypergeometricPolyRight β) f z -
        z * evalThetaOp (hypergeometricPolyLeft α) f z := rfl

end EulerTheta

/-! ### 2. Unit-Disk Convergence, Analyticity, and Frobenius Solutions -/

section FrobeniusSolutions

/-- Non-resonance (non-pole) condition on lower parameters: no `b j` is a non-positive integer. -/
def NonResonantLower {p : ℕ} (b : Fin p → ℂ) : Prop :=
  ∀ j : Fin p, ∀ m : ℕ, b j + (m : ℂ) ≠ 0

/-- Characterization of `Hypergeometric.NonResonantLower`. -/
@[simp, grind =] theorem nonResonantLower_iff {p : ℕ} (b : Fin p → ℂ) :
    NonResonantLower b ↔ ∀ j : Fin p, ∀ m : ℕ, b j + (m : ℂ) ≠ 0 := Iff.rfl

/-- Factorization of `Hypergeometric.generalizedCoeff` into its `z = 1` coefficient and `z ^ k`. -/
theorem generalizedCoeff_eq_mul_pow {K : Type*} [Field K] {p q : ℕ}
    (a : Fin p → K) (b : Fin q → K) (z : K) (k : ℕ) :
    generalizedCoeff a b z k = generalizedCoeff a b 1 k * z ^ k := by
  rw [generalizedCoeff_def, generalizedCoeff_def, one_pow, mul_one, mul_div_right_comm]

private lemma radius_regularizedHGFunSeries_ge_one_of_le {p q : ℕ} (hpq : p ≤ q + 1)
    (a : Fin p → ℂ) (b : Fin q → ℂ) :
    1 ≤ (Complex.regularizedHGFunSeries
      (Multiset.ofList (List.ofFn a)) (Multiset.ofList (List.ofFn b))).radius := by
  have hca : (Multiset.ofList (List.ofFn a)).card = p := by simp
  have hcb : (Multiset.ofList (List.ofFn b)).card = q := by simp
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · exact Complex.radius_regularizedHGFunSeries_ge_one (by rw [hca, hcb])
  · rw [Complex.radius_regularizedHGFunSeries_eq_top (by rw [hca, hcb]; omega)]; exact le_top

/-- Under `NonResonantLower b`, `generalized a b z` agrees with
`(∏ j, Complex.Gamma (b j)) * Complex.regularizedHGFun (ofFn a) (ofFn b) z`. -/
theorem generalized_eq_gamma_prod_mul_regularizedHGFun {p q : ℕ}
    (a : Fin p → ℂ) {b : Fin q → ℂ} (hb : NonResonantLower b) (z : ℂ) :
    generalized a b z =
      (∏ j : Fin q, Complex.Gamma (b j)) *
        Complex.regularizedHGFun
          (Multiset.ofList (List.ofFn a)) (Multiset.ofList (List.ofFn b)) z := by
  rw [generalized_def, Complex.regularizedHGFun, FormalMultilinearSeries.sum, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [← gamma_prod_mul_regularizedHGFunCoeff_eq_generalizedCoeff a b z k hb]
  simp only [Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul]; ring

/-- On `‖z‖ < 1`, the generalized hypergeometric series `ₚF_q` (`p ≤ q + 1`) is summable under
`NonResonantLower b`. -/
theorem summable_generalizedCoeff_of_norm_lt_one {p q : ℕ} (hpq : p ≤ q + 1)
    (a : Fin p → ℂ) {b : Fin q → ℂ} (hb : NonResonantLower b) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun m : ℕ ↦ generalizedCoeff a b z m) := by
  have hmem : z ∈ Metric.eball (0 : ℂ) (Complex.regularizedHGFunSeries
      (Multiset.ofList (List.ofFn a)) (Multiset.ofList (List.ofFn b))).radius :=
    Metric.eball_subset_eball (radius_regularizedHGFunSeries_ge_one_of_le hpq a b) (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right]; exact ENNReal.ofReal_lt_one.mpr hz)
  refine (((Complex.regularizedHGFunSeries _ _).summable hmem).mul_left
    (∏ j : Fin q, Complex.Gamma (b j))).congr fun m ↦ ?_
  rw [← gamma_prod_mul_regularizedHGFunCoeff_eq_generalizedCoeff a b z m hb]
  simp only [Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul]; ring

/-- Unit-disk summability of `_{n+1}F_n` under `NonResonantLower β`. -/
theorem summable_generalized_of_norm_lt_one {n : ℕ} (α : Fin (n + 1) → ℂ) {β : Fin n → ℂ}
    (hβ : NonResonantLower β) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun m : ℕ ↦ generalizedCoeff α β 1 m * z ^ m) := by
  simpa only [← generalizedCoeff_eq_mul_pow] using
    summable_generalizedCoeff_of_norm_lt_one (le_refl (n + 1)) α hβ hz

/-- `HasSum` representation of `generalized a b z` on `‖z‖ < 1` for `p ≤ q + 1`. -/
theorem hasSum_generalized_of_norm_lt_one {p q : ℕ} (hpq : p ≤ q + 1)
    (a : Fin p → ℂ) {b : Fin q → ℂ} (hb : NonResonantLower b) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ ↦ generalizedCoeff a b 1 m * z ^ m) (generalized a b z) := by
  rw [generalized_def]
  exact (summable_generalizedCoeff_of_norm_lt_one hpq a hb hz).hasSum.congr_fun fun m ↦
    (generalizedCoeff_eq_mul_pow a b z m).symm

/-- Analyticity of `generalized a b` on `Metric.ball 0 1` for `p ≤ q + 1` under
`NonResonantLower b`. -/
theorem analyticOnNhd_generalized_ball_of_le {p q : ℕ} (hpq : p ≤ q + 1)
    (a : Fin p → ℂ) {b : Fin q → ℂ} (hb : NonResonantLower b) :
    AnalyticOnNhd ℂ (generalized a b) (Metric.ball 0 1) := by
  have hfun : generalized a b = fun z ↦
      (∏ j : Fin q, Complex.Gamma (b j)) *
        Complex.regularizedHGFun
          (Multiset.ofList (List.ofFn a)) (Multiset.ofList (List.ofFn b)) z :=
    funext fun z ↦ generalized_eq_gamma_prod_mul_regularizedHGFun a hb z
  rw [hfun]
  refine analyticOnNhd_const.mul fun z hz ↦ (Complex.regularizedHGFunSeries _ _).analyticOnNhd z ?_
  refine Metric.eball_subset_eball (radius_regularizedHGFunSeries_ge_one_of_le hpq a b) ?_
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [Metric.mem_eball, edist_dist, dist_zero_right]
  exact ENNReal.ofReal_lt_one.mpr hz

/-- Analyticity of `_{n+1}F_n` on `Metric.ball 0 1` under `NonResonantLower β`. -/
theorem analyticOnNhd_generalized_ball {n : ℕ} (α : Fin (n + 1) → ℂ) {β : Fin n → ℂ}
    (hβ : NonResonantLower β) :
    AnalyticOnNhd ℂ (generalized α β) (Metric.ball 0 1) :=
  analyticOnNhd_generalized_ball_of_le (le_refl (n + 1)) α hβ

/-- The `j`-th local Frobenius solution branch near `z = 0`:
`y_j(z) = z ^ (1 - β j) * ₙ₊₁Fₙ(1 + α - β j; 1 + β̂_j - β j; z)`. -/
def frobeniusBranch {n : ℕ} (α β : Fin (n + 1) → ℂ) (j : Fin (n + 1)) (z : ℂ) : ℂ :=
  z ^ (1 - β j) *
    generalized (fun i : Fin (n + 1) ↦ 1 + α i - β j)
      (fun k : Fin n ↦ 1 + β (j.succAbove k) - β j) z

/-- Definitional expansion of `Hypergeometric.frobeniusBranch`. -/
theorem frobeniusBranch_def {n : ℕ} (α β : Fin (n + 1) → ℂ) (j : Fin (n + 1)) (z : ℂ) :
    frobeniusBranch α β j z =
      z ^ (1 - β j) *
        generalized (fun i : Fin (n + 1) ↦ 1 + α i - β j)
          (fun k : Fin n ↦ 1 + β (j.succAbove k) - β j) z := rfl

/-- Analyticity of `Hypergeometric.frobeniusBranch α β j` on `Complex.slitPlane ∩ Metric.ball 0 1`
when the shifted lower parameters satisfy `NonResonantLower`. -/
theorem analyticOnNhd_frobeniusBranch {n : ℕ} (α β : Fin (n + 1) → ℂ) (j : Fin (n + 1))
    (hβ : NonResonantLower (fun k : Fin n ↦ 1 + β (j.succAbove k) - β j)) :
    AnalyticOnNhd ℂ (frobeniusBranch α β j) (Complex.slitPlane ∩ Metric.ball 0 1) :=
  fun z ⟨hz_slit, hz_ball⟩ ↦
    (analyticAt_cpow_const (1 - β j) hz_slit).mul (analyticOnNhd_generalized_ball _ hβ z hz_ball)

/-- **Frobenius local solution theorem**: on `Complex.slitPlane ∩ Metric.ball 0 1`, the `j`-th
Frobenius branch `frobeniusBranch α β j` satisfies the order-`(n + 1)` generalized hypergeometric
differential equation `hypergeometricDiffOp α β (frobeniusBranch α β j) z = 0` whenever
`NonResonantLower (fun k : Fin n ↦ 1 + β (j.succAbove k) - β j)`. -/
theorem hypergeometricDiffOp_frobeniusBranch_eq_zero {n : ℕ} (α β : Fin (n + 1) → ℂ)
    (j : Fin (n + 1))
    (hβ : NonResonantLower (fun k : Fin n ↦ 1 + β (j.succAbove k) - β j))
    {z : ℂ} (hz_slit : z ∈ Complex.slitPlane) (hz_ball : ‖z‖ < 1) :
    hypergeometricDiffOp α β (frobeniusBranch α β j) z = 0 := by
  let a' : Fin (n + 1) → ℂ := fun i ↦ 1 + α i - β j
  let b' : Fin n → ℂ := fun k ↦ 1 + β (j.succAbove k) - β j
  let g : ℂ → ℂ := generalized a' b'
  have hg_ana : AnalyticAt ℂ g z :=
    analyticOnNhd_generalized_ball a' hβ z
      (by simpa [Metric.mem_ball, dist_zero_right] using hz_ball)
  have hg_sum : ∀ w : ℂ, ‖w‖ < 1 →
      HasSum (fun m : ℕ ↦ generalizedCoeff a' b' 1 m * w ^ m) (g w) :=
    fun w hw ↦ hasSum_generalized_of_norm_lt_one (le_refl (n + 1)) a' hβ hw
  have hbranch : frobeniusBranch α β j = fun w ↦ w ^ (1 - β j) * g w := rfl
  rw [hypergeometricDiffOp_apply, hbranch,
    evalThetaOp_cpow_mul _ (1 - β j) hz_slit hg_ana,
    evalThetaOp_cpow_mul _ (1 - β j) hz_slit hg_ana]
  have hR := hasSum_evalThetaOp_pow_series
    ((hypergeometricPolyRight β).comp (X + C (1 - β j))) hg_sum hz_ball
  have hL := (hasSum_evalThetaOp_pow_series
    ((hypergeometricPolyLeft α).comp (X + C (1 - β j))) hg_sum hz_ball).mul_left z
  have hR_eval : ∀ m : ℕ,
      ((hypergeometricPolyRight β).comp (X + C (1 - β j))).eval (m : ℂ) =
        (m : ℂ) * ∏ k : Fin n, (b' k + (m : ℂ) - 1) := by
    intro m
    rw [Polynomial.eval_comp, eval_add, eval_X, eval_C, eval_hypergeometricPolyRight,
      Fin.prod_univ_succAbove _ j]
    exact congrArg₂ (· * ·) (by ring) (prod_congr rfl fun k _ ↦ by dsimp [b']; ring)
  have hL_eval : ∀ m : ℕ,
      ((hypergeometricPolyLeft α).comp (X + C (1 - β j))).eval (m : ℂ) =
        ∏ i : Fin (n + 1), (a' i + (m : ℂ)) := by
    intro m
    rw [Polynomial.eval_comp, eval_add, eval_X, eval_C, eval_hypergeometricPolyLeft]
    exact prod_congr rfl fun i _ ↦ by dsimp [a']; ring
  have hR_shift : HasSum (fun r : ℕ ↦
      (((r : ℂ) + 1) * ∏ k : Fin n, (b' k + (r : ℂ))) *
        (generalizedCoeff a' b' 1 (r + 1) * z ^ (r + 1)))
      (evalThetaOp ((hypergeometricPolyRight β).comp (X + C (1 - β j))) g z) := by
    rw [← hasSum_nat_add_iff' 1] at hR
    have h0 : ∑ i ∈ range 1, ((hypergeometricPolyRight β).comp (X + C (1 - β j))).eval (i : ℂ) *
        generalizedCoeff a' b' 1 i * z ^ i = 0 := by
      rw [sum_range_one, hR_eval 0]; simp
    rw [h0, sub_zero] at hR
    refine hR.congr_fun fun r ↦ ?_
    rw [hR_eval (r + 1), Nat.cast_add, Nat.cast_one]
    have hprod : ∏ k : Fin n, (b' k + ((r : ℂ) + 1) - 1) = ∏ k : Fin n, (b' k + (r : ℂ)) :=
      prod_congr rfl fun _ _ ↦ by ring
    rw [hprod]; ring
  have hL_eq : HasSum (fun r : ℕ ↦
      (((r : ℂ) + 1) * ∏ k : Fin n, (b' k + (r : ℂ))) *
        (generalizedCoeff a' b' 1 (r + 1) * z ^ (r + 1)))
      (z * evalThetaOp ((hypergeometricPolyLeft α).comp (X + C (1 - β j))) g z) := by
    refine hL.congr_fun fun r ↦ ?_
    rw [hL_eval r]
    have hfac : (((r + 1).factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpoch : ∀ k : Fin n, (ascPochhammer ℂ (r + 1)).eval (b' k) ≠ 0 := fun k h0 ↦ by
      rw [ascPochhammer_eval_eq_zero_iff] at h0
      rcases h0 with ⟨m, _, hm⟩
      exact hβ k m (by linear_combination hm)
    have hrec := mul_generalizedCoeff_succ a' b' z r hfac hpoch
    rw [generalizedCoeff_eq_mul_pow a' b' z (r + 1), generalizedCoeff_eq_mul_pow a' b' z r] at hrec
    linear_combination hrec
  rw [hR_shift.unique hL_eq]; ring

end FrobeniusSolutions

/-! ### 3. Linear Independence of the `n + 1` Frobenius Branches -/

section LinearIndependence

/-- Pairwise non-resonance condition on exponents: no difference `β i - β j` (`i ≠ j`) is an
integer. -/
def NonResonantDiff {m : ℕ} (β : Fin m → ℂ) : Prop :=
  ∀ i j : Fin m, i ≠ j → ∀ k : ℤ, β i - β j ≠ (k : ℂ)

/-- Characterization of `Hypergeometric.NonResonantDiff`. -/
@[simp, grind =] theorem nonResonantDiff_iff {m : ℕ} (β : Fin m → ℂ) :
    NonResonantDiff β ↔ ∀ i j : Fin m, i ≠ j → ∀ k : ℤ, β i - β j ≠ (k : ℂ) := Iff.rfl

/-- `NonResonantDiff β` implies `NonResonantLower` for every Frobenius branch's shifted lower
parameters. -/
theorem NonResonantDiff.nonResonantLower_frobenius {n : ℕ} {β : Fin (n + 1) → ℂ}
    (hβ : NonResonantDiff β) (j : Fin (n + 1)) :
    NonResonantLower (fun k : Fin n ↦ 1 + β (j.succAbove k) - β j) := by
  intro k m h0
  apply hβ (j.succAbove k) j (Fin.succAbove_ne j k) (-((m + 1 : ℕ) : ℤ))
  push_cast; linear_combination h0

private lemma tendsto_zero_of_exp_linear_comb {ι : Type*} (J : Finset ι) (c : ι → ℂ) (ω : ι → ℝ)
    (hω : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ω i ≠ ω j)
    (hF : Tendsto (fun t : ℝ ↦ ∑ j ∈ J, c j * Complex.exp (((ω j * t : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 0)) :
    ∀ j₀ ∈ J, c j₀ = 0 := by
  classical
  intro j₀ hj₀; by_contra hc0
  set S : ℝ := 1 + ∑ j ∈ J, |ω j| with hS_def
  have hS_pos : 0 < S := by rw [hS_def]; linarith [sum_nonneg fun j (_ : j ∈ J) ↦ abs_nonneg (ω j)]
  set h : ℝ := Real.pi / S with hh_def
  have hh_pos : 0 < h := div_pos Real.pi_pos hS_pos
  let E : ι → ℝ → ℂ := fun j t ↦ Complex.exp (((ω j * t : ℝ) : ℂ) * Complex.I)
  let u : ι → ℂ := fun j ↦ E j h
  have hu_ne : ∀ j ∈ J.erase j₀, u j₀ ≠ u j := by
    intro j hj heq
    have hne : j ≠ j₀ := (mem_erase.mp hj).1
    have hjJ : j ∈ J := (mem_erase.mp hj).2
    have hω_ne : ω j₀ ≠ ω j := hω j₀ hj₀ j hjJ hne.symm
    rcases Complex.exp_eq_exp_iff_exists_int.mp heq with ⟨m, hm⟩
    have him := congrArg Complex.im hm
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, Complex.intCast_re,
      Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
    have hdiff : (ω j₀ - ω j) * h = (m : ℝ) * (2 * Real.pi) := by linarith
    have hm0 : m ≠ 0 := by
      intro hm0; rw [hm0, Int.cast_zero, zero_mul] at hdiff
      exact (mul_eq_zero.mp hdiff).elim (fun h1 ↦ hω_ne (sub_eq_zero.mp h1)) hh_pos.ne'
    have h1m : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    have hge : 2 * Real.pi ≤ |(ω j₀ - ω j) * h| := by
      rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      nlinarith [Real.pi_pos]
    have hlt : |(ω j₀ - ω j) * h| < 2 * Real.pi := by
      rw [abs_mul, abs_of_pos hh_pos]
      have hle1 : |ω j₀| ≤ ∑ k ∈ J, |ω k| := single_le_sum (fun k _ ↦ abs_nonneg (ω k)) hj₀
      have hle2 : |ω j| ≤ ∑ k ∈ J, |ω k| := single_le_sum (fun k _ ↦ abs_nonneg (ω k)) hjJ
      have hltS : |ω j₀ - ω j| < 2 * S := by linarith [abs_sub (ω j₀) (ω j)]
      calc |ω j₀ - ω j| * h < (2 * S) * (Real.pi / S) := mul_lt_mul_of_pos_right hltS hh_pos
        _ = 2 * Real.pi := by field_simp [hS_pos.ne']
    linarith
  let P : ℂ[X] := ∏ j ∈ J.erase j₀, (X - C (u j))
  have hP_eval_j₀ : P.eval (u j₀) ≠ 0 := by
    rw [eval_prod, prod_ne_zero_iff]
    intro j hj; simp only [eval_sub, eval_X, eval_C]; exact sub_ne_zero.mpr (hu_ne j hj)
  have hP_eval_other : ∀ j ∈ J, j ≠ j₀ → P.eval (u j) = 0 := fun j hj hne ↦ by
    rw [eval_prod]; exact prod_eq_zero (mem_erase.mpr ⟨hne, hj⟩) (by simp)
  let F : ℝ → ℂ := fun t ↦ ∑ j ∈ J, c j * E j t
  have hshift_eq : ∀ N : ℕ,
      ∑ m ∈ range (P.natDegree + 1), P.coeff m * F (((N + m : ℕ) : ℝ) * h) =
        c j₀ * E j₀ ((N : ℝ) * h) * P.eval (u j₀) := by
    intro N
    have hexp : ∀ j : ι, ∀ m : ℕ, E j (((N + m : ℕ) : ℝ) * h) = E j ((N : ℝ) * h) * u j ^ m :=
      fun j m ↦ by
        dsimp only [E, u]; rw [← Complex.exp_natCast_mul,
          ← Complex.exp_add]; congr 1; push_cast; ring
    calc ∑ m ∈ range (P.natDegree + 1), P.coeff m * F (((N + m : ℕ) : ℝ) * h)
        = ∑ m ∈ range (P.natDegree + 1),
            ∑ j ∈ J, P.coeff m * (c j * (E j ((N : ℝ) * h) * u j ^ m)) :=
          sum_congr rfl fun m _ ↦ by
            dsimp only [F]; rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by rw [hexp j m]
      _ = ∑ j ∈ J, c j * E j ((N : ℝ) * h) *
            ∑ m ∈ range (P.natDegree + 1), P.coeff m * u j ^ m := by
          rw [sum_comm]
          exact sum_congr rfl fun j _ ↦ by rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ j ∈ J, c j * E j ((N : ℝ) * h) * P.eval (u j) :=
          sum_congr rfl fun j _ ↦ by rw [Polynomial.eval_eq_sum_range]
      _ = c j₀ * E j₀ ((N : ℝ) * h) * P.eval (u j₀) :=
          sum_eq_single j₀ (fun j hj hne ↦ by rw [hP_eval_other j hj hne, mul_zero])
            (fun h ↦ absurd hj₀ h)
  have htend_lhs : Tendsto (fun N : ℕ ↦
      ∑ m ∈ range (P.natDegree + 1), P.coeff m * F (((N + m : ℕ) : ℝ) * h)) atTop (𝓝 0) := by
    have hzero : (0 : ℂ) = ∑ _m ∈ range (P.natDegree + 1), (0 : ℂ) := by simp
    rw [hzero]; refine tendsto_finsetSum _ fun m _ ↦ ?_
    have harg : Tendsto (fun N : ℕ ↦ (((N + m : ℕ) : ℝ) * h)) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hh_pos).congr
        fun N ↦ by push_cast; rfl
    have h := (hF.comp harg).const_mul (P.coeff m); rw [mul_zero] at h; exact h
  have htend_norm : Tendsto (fun _ : ℕ ↦ ‖c j₀‖ * ‖P.eval (u j₀)‖) atTop (𝓝 0) := by
    have h0 := htend_lhs.norm; rw [norm_zero] at h0
    refine h0.congr fun N ↦ ?_
    rw [hshift_eq N, norm_mul, norm_mul]; dsimp only [E]
    rw [Complex.norm_exp_ofReal_mul_I, mul_one]
  exact (mul_ne_zero (norm_ne_zero_iff.mpr hc0) (norm_ne_zero_iff.mpr hP_eval_j₀))
    (tendsto_nhds_unique tendsto_const_nhds htend_norm)

/-- **Linear independence of the `n + 1` Frobenius branches**: under `NonResonantDiff β`, the
branches `frobeniusBranch α β j` (`j : Fin (n + 1)`) are `ℂ`-linearly independent on the slit
open unit disk `{w : ℂ // w ∈ Complex.slitPlane ∧ ‖w‖ < 1}`. -/
theorem linearIndependent_frobeniusBranch {n : ℕ} (α β : Fin (n + 1) → ℂ)
    (hβ : NonResonantDiff β) :
    LinearIndependent ℂ (fun j : Fin (n + 1) ↦
      (fun z : {w : ℂ // w ∈ Complex.slitPlane ∧ ‖w‖ < 1} ↦ frobeniusBranch α β j z.val)) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro c hc; by_contra hnot; push Not at hnot
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ c j ≠ 0
  have hS_ne : S.Nonempty := by rcases hnot with ⟨j, hj⟩; exact ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
  let lam : Fin (n + 1) → ℂ := fun j ↦ 1 - β j
  obtain ⟨j_min, hj_min_mem, hj_min⟩ := S.exists_min_image (fun j ↦ (lam j).re) hS_ne
  set μ : ℝ := (lam j_min).re
  let J₀ : Finset (Fin (n + 1)) := S.filter fun j ↦ (lam j).re = μ
  let x : ℝ → ℂ := fun t ↦ ((Real.exp (-t) : ℝ) : ℂ)
  let E : Fin (n + 1) → ℝ → ℂ := fun j t ↦ Complex.exp (((-(lam j).im * t : ℝ) : ℂ) * Complex.I)
  let g : Fin (n + 1) → ℂ → ℂ := fun j w ↦
    generalized (fun i : Fin (n + 1) ↦ 1 + α i - β j)
      (fun k : Fin n ↦ 1 + β (j.succAbove k) - β j) w
  have hg_cont : ∀ j, ContinuousAt (g j) 0 := fun j ↦
    (analyticOnNhd_generalized_ball _ (hβ.nonResonantLower_frobenius j) 0
      (Metric.mem_ball_self zero_lt_one)).continuousAt
  have hg_zero : ∀ j, g j 0 = 1 := fun j ↦ generalized_zero _ _
  have hx_tend : Tendsto x atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    rwa [Complex.ofReal_zero] at h
  have hmul_cpow : ∀ j t, Complex.exp ((μ * t : ℝ) : ℂ) * x t ^ lam j =
      ((Real.exp (-(((lam j).re - μ) * t)) : ℝ) : ℂ) * E j t := fun j t ↦ by
    have hpos : (0 : ℝ) < Real.exp (-t) := Real.exp_pos (-t)
    dsimp only [x, E]
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
      ← Complex.ofReal_log hpos.le, Real.log_exp, Complex.ofReal_neg, Complex.ofReal_exp,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1; apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]; ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]; ring
  have hsum_zero_pos : ∀ t : ℝ, 0 < t →
      ∑ j ∈ S, c j * (Complex.exp ((μ * t : ℝ) : ℂ) * x t ^ lam j * g j (x t)) = 0 := by
    intro t ht
    have hpos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    let z : {w : ℂ // w ∈ Complex.slitPlane ∧ ‖w‖ < 1} :=
      ⟨x t, Complex.ofReal_mem_slitPlane.mpr hpos, by
        rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
        exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
    have hz_eq := congrFun hc z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hz_eq
    have hS_eq : ∑ j ∈ S, c j * frobeniusBranch α β j z.val = 0 := by
      rw [← hz_eq]; refine Finset.sum_subset (subset_univ S) fun j _ hjS ↦ ?_
      have hc0 : c j = 0 := by by_contra hne; exact hjS (mem_filter.mpr ⟨mem_univ j, hne⟩)
      rw [hc0, zero_mul]
    calc ∑ j ∈ S, c j * (Complex.exp ((μ * t : ℝ) : ℂ) * x t ^ lam j * g j (x t))
        = Complex.exp ((μ * t : ℝ) : ℂ) * ∑ j ∈ S, c j * frobeniusBranch α β j z.val := by
          rw [mul_sum]
          exact sum_congr rfl fun j _ ↦ by dsimp only [z, frobeniusBranch, lam, g]; ring
      _ = 0 := by rw [hS_eq, mul_zero]
  have hF_tend : Tendsto (fun t : ℝ ↦ ∑ j ∈ J₀, c j * E j t) atTop (𝓝 0) := by
    have hrem1 : Tendsto (fun t : ℝ ↦ ∑ j ∈ J₀, c j * E j t * (g j (x t) - 1)) atTop (𝓝 0) := by
      rw [show (0 : ℂ) = ∑ _j ∈ J₀, (0 : ℂ) by simp]; refine tendsto_finsetSum _ fun j _ ↦ ?_
      have hg1 : Tendsto (fun t : ℝ ↦ g j (x t) - 1) atTop (𝓝 0) := by
        simpa [hg_zero j] using ((hg_cont j).tendsto.comp hx_tend).sub_const 1
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have h := (hg1.norm).const_mul ‖c j‖; rw [norm_zero, mul_zero] at h
      exact h.congr fun t ↦ by
        rw [norm_mul, norm_mul]; dsimp only [E]; rw [Complex.norm_exp_ofReal_mul_I, mul_one]
    have hrem2 : Tendsto (fun t : ℝ ↦
        ∑ j ∈ S \ J₀, c j * (Complex.exp ((μ * t : ℝ) : ℂ) * x t ^ lam j * g j (x t)))
        atTop (𝓝 0) := by
      rw [show (0 : ℂ) = ∑ _j ∈ S \ J₀, (0 : ℂ) by simp]; refine tendsto_finsetSum _ fun j hj ↦ ?_
      have hjS : j ∈ S := (mem_sdiff.mp hj).1
      have hpos_δ : 0 < (lam j).re - μ :=
        sub_pos.mpr (lt_of_le_of_ne (hj_min j hjS)
          (fun heq ↦ (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨hjS, heq.symm⟩)))
      have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-(((lam j).re - μ) * t))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hpos_δ))
      have hg_tend : Tendsto (fun t : ℝ ↦ ‖g j (x t)‖) atTop (𝓝 1) := by
        simpa [hg_zero j] using ((hg_cont j).tendsto.comp hx_tend).norm
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have h := (hexp0.mul hg_tend).const_mul ‖c j‖; rw [zero_mul, mul_zero] at h
      exact h.congr fun t ↦ by
        rw [hmul_cpow j t, norm_mul, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]; dsimp only [E]
        rw [Complex.norm_exp_ofReal_mul_I, mul_one]
    have hneg_rem : Tendsto (fun t : ℝ ↦
        -(∑ j ∈ J₀, c j * E j t * (g j (x t) - 1)) -
          ∑ j ∈ S \ J₀, c j * (Complex.exp ((μ * t : ℝ) : ℂ) * x t ^ lam j * g j (x t)))
        atTop (𝓝 0) := by simpa using hrem1.neg.sub hrem2
    refine hneg_rem.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hsplit := hsum_zero_pos t ht
    rw [← sum_sdiff (filter_subset (fun j ↦ (lam j).re = μ) S)] at hsplit
    have hJ₀_eq : ∑ j ∈ J₀, c j * (Complex.exp ((μ * t : ℝ) : ℂ) * x t ^ lam j * g j (x t)) =
        (∑ j ∈ J₀, c j * E j t) + ∑ j ∈ J₀, c j * E j t * (g j (x t) - 1) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun j hj ↦ ?_
      rw [hmul_cpow j t, (mem_filter.mp hj).2, sub_self, zero_mul, neg_zero, Real.exp_zero,
        Complex.ofReal_one, one_mul]; ring
    rw [hJ₀_eq] at hsplit; linear_combination -hsplit
  have hω_inj : ∀ i ∈ J₀, ∀ j ∈ J₀, i ≠ j → -(lam i).im ≠ -(lam j).im := by
    intro i hi j hj hne him
    have hlam_eq : lam i = lam j :=
      Complex.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) (by linarith)
    apply hβ i j hne 0
    simp only [Int.cast_zero]; dsimp only [lam] at hlam_eq; linear_combination -hlam_eq
  exact (mem_filter.mp hj_min_mem).2
    (tendsto_zero_of_exp_linear_comb J₀ c (fun j ↦ -(lam j).im) hω_inj hF_tend
      j_min (mem_filter.mpr ⟨hj_min_mem, rfl⟩))

end LinearIndependence

/-! ### 4. Exponential-Root Monodromy Characteristic Polynomials -/

section MonodromyPolynomials

/-- The exponential-root monodromy characteristic polynomial
`∏ j : Fin n, (X - C (Complex.exp (2 * π * I * α j)))`. -/
def expRootPoly {n : ℕ} (α : Fin n → ℂ) : ℂ[X] :=
  ∏ j : Fin n, (X - C (Complex.exp (2 * Real.pi * Complex.I * α j)))

/-- Definitional expansion of `Hypergeometric.expRootPoly`. -/
theorem expRootPoly_def {n : ℕ} (α : Fin n → ℂ) :
    expRootPoly α = ∏ j : Fin n, (X - C (Complex.exp (2 * Real.pi * Complex.I * α j))) := rfl

/-- `Hypergeometric.expRootPoly α` is monic. -/
theorem expRootPoly_monic {n : ℕ} (α : Fin n → ℂ) : (expRootPoly α).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _

/-- `Hypergeometric.expRootPoly α` has `natDegree = n`. -/
@[simp] theorem expRootPoly_natDegree {n : ℕ} (α : Fin n → ℂ) : (expRootPoly α).natDegree = n := by
  rw [expRootPoly_def, natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]; simp

/-- `Hypergeometric.expRootPoly α` has `degree = n`. -/
@[simp] theorem expRootPoly_degree {n : ℕ} (α : Fin n → ℂ) : (expRootPoly α).degree = n := by
  rw [Polynomial.degree_eq_natDegree (expRootPoly_monic α).ne_zero, expRootPoly_natDegree]

/-- Pointwise evaluation of `Hypergeometric.expRootPoly α`. -/
@[simp] theorem expRootPoly_eval {n : ℕ} (α : Fin n → ℂ) (z : ℂ) :
    (expRootPoly α).eval z = ∏ j : Fin n, (z - Complex.exp (2 * Real.pi * Complex.I * α j)) := by
  rw [expRootPoly_def, eval_prod]; exact prod_congr rfl fun _ _ ↦ by simp

/-- Constant term evaluation of `Hypergeometric.expRootPoly α`:
`(expRootPoly α).eval 0 = (-1) ^ n * Complex.exp (2 * π * I * ∑ j, α j)`. -/
theorem expRootPoly_eval_zero {n : ℕ} (α : Fin n → ℂ) :
    (expRootPoly α).eval 0 =
      (-1 : ℂ) ^ n * Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin n, α j) := by
  rw [expRootPoly_eval, mul_sum, Complex.exp_sum]
  calc ∏ j : Fin n, (0 - Complex.exp (2 * Real.pi * Complex.I * α j))
      = ∏ j : Fin n, ((-1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * α j)) :=
        prod_congr rfl fun _ _ ↦ by ring
    _ = (∏ _j : Fin n, (-1 : ℂ)) * ∏ j : Fin n, Complex.exp (2 * Real.pi * Complex.I * α j) :=
        prod_mul_distrib
    _ = (-1 : ℂ) ^ n * ∏ j : Fin n, Complex.exp (2 * Real.pi * Complex.I * α j) := by simp

/-- `Hypergeometric.expRootPoly α` does not vanish at `0`. -/
theorem expRootPoly_eval_zero_ne_zero {n : ℕ} (α : Fin n → ℂ) : (expRootPoly α).eval 0 ≠ 0 := by
  rw [expRootPoly_eval_zero]
  exact mul_ne_zero (pow_ne_zero n (by norm_num)) (Complex.exp_ne_zero _)

private lemma isCoprime_X_sub_C_iff {K : Type*} [Field K] (a b : K) :
    IsCoprime (X - C a) (X - C b) ↔ a ≠ b := by
  constructor
  · intro h hab; subst hab
    have hdeg := natDegree_eq_zero_of_isUnit (isCoprime_self.mp h)
    rw [natDegree_X_sub_C] at hdeg; exact one_ne_zero hdeg
  · intro hne; exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit

private lemma exp_two_pi_I_mul_eq_iff (a b : ℂ) :
    Complex.exp (2 * Real.pi * Complex.I * a) = Complex.exp (2 * Real.pi * Complex.I * b) ↔
      ∃ k : ℤ, a - b = (k : ℂ) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, mul_left_cancel₀ h2piI (by linear_combination hk)⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by linear_combination (2 * Real.pi * Complex.I) * hk⟩

/-- **Monodromy polynomial coprimality criterion**: `expRootPoly α` and `expRootPoly β` are coprime
if and only if no difference `α i - β j` is an integer. -/
theorem isCoprime_expRootPoly_iff {p q : ℕ} (α : Fin p → ℂ) (β : Fin q → ℂ) :
    IsCoprime (expRootPoly α) (expRootPoly β) ↔
      ∀ (i : Fin p) (j : Fin q) (k : ℤ), α i - β j ≠ (k : ℂ) := by
  rw [expRootPoly_def, expRootPoly_def, IsCoprime.prod_left_iff]
  simp_rw [IsCoprime.prod_right_iff, isCoprime_X_sub_C_iff, mem_univ, true_implies, Ne,
    exp_two_pi_I_mul_eq_iff, not_exists]

end MonodromyPolynomials

/-! ### 5. Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Non-vacuity witness for `Hypergeometric.NonResonantLower`. -/
theorem nonResonantLower_const_one (n : ℕ) :
    NonResonantLower (fun _ : Fin n ↦ (1 : ℂ)) := by
  intro _ m h0
  have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Non-tautology witness for `Hypergeometric.NonResonantLower`. -/
theorem not_nonResonantLower_const_zero (n : ℕ) :
    ¬ NonResonantLower (fun _ : Fin (n + 1) ↦ (0 : ℂ)) := fun h ↦ h 0 0 (by simp)

/-- Non-vacuity witness for `Hypergeometric.NonResonantDiff` on `Fin 2 → ℂ`. -/
theorem nonResonantDiff_zero_half :
    NonResonantDiff (![(0 : ℂ), (1 / 2 : ℂ)] : Fin 2 → ℂ) := by
  intro i j hne k hk
  fin_cases i <;> fin_cases j
  · exact hne rfl
  · have hre : -(1 / 2 : ℝ) = (k : ℝ) := by simpa using congrArg Complex.re hk
    have h2z : (2 : ℤ) * k = -1 := by exact_mod_cast (by linarith : (2 : ℝ) * (k : ℝ) = -1)
    omega
  · have hre : (1 / 2 : ℝ) = (k : ℝ) := by simpa using congrArg Complex.re hk
    have h2z : (2 : ℤ) * k = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (k : ℝ) = 1)
    omega
  · exact hne rfl

/-- Non-tautology witness for `Hypergeometric.NonResonantDiff` on `Fin 2 → ℂ`. -/
theorem not_nonResonantDiff_zero_one :
    ¬ NonResonantDiff (![(0 : ℂ), (1 : ℂ)] : Fin 2 → ℂ) :=
  fun h ↦ h 1 0 (by decide) 1 (by simp)

end Witnesses

end Hypergeometric

end
