module

public import PaperLib.Analysis.Approximation.ChebyshevSystem
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Taylor Polynomials, Sharp Lagrange Remainder Bounds, and Wronskian Approximation

Univariate Taylor polynomials and their exact derivative and polynomial-reproduction identities,
sharp Lagrange remainder bounds for functions and their first derivatives on compact intervals,
basis-change covariance of the smooth Wronskian, simultaneous polynomial approximation from spaces
with nonvanishing Wronskian, and concrete Wronskian computations for monomial,
exponential-polynomial, odd-sine, and trigonometric bases.

## Main declarations

* `Real.taylorPolyAt`, `Real.taylorPoly`, `Real.taylorPoly_eval`, `Real.natDegree_taylorPoly_le`:
  degree-`k` Taylor polynomial of `f : ℝ → ℝ` around `xBar`, as a function and as an element of
  `Polynomial ℝ`, with evaluation, linearity, and degree APIs.
* `Real.hasDerivAt_taylorPolyAt_succ`, `Real.deriv_taylorPolyAt_succ`,
  `Real.deriv_taylorPolyAt_zero`, `Real.taylorPolyAt_polynomial_eval`: exact differentiation of
  Taylor polynomials and exact reproduction of polynomials of degree at most `k`.
* `Real.abs_sub_taylorPolyAt_le`, `Real.abs_sub_taylorPolyAt_le_diam`,
  `Real.abs_deriv_sub_deriv_taylorPolyAt_le`, `Real.abs_deriv_sub_deriv_taylorPolyAt_le_diam`:
  sharp Lagrange remainder bounds for `f` and `deriv f` on `[a, b]` with exact `(k + 1)!` and `k!`
  denominators.
* `Real.smoothWronskianMatrix_linearComb`, `Real.smoothWronskian_linearComb`,
  `Real.exists_mem_span_sub_polynomial_le`: basis-change covariance of `Real.smoothWronskianMatrix`
  and `Real.smoothWronskian`, and simultaneous value-and-derivative polynomial approximation from
  the span of a smooth basis with invertible Wronskian matrix.
* `Real.monomialBasis`, `Real.smoothWronskian_monomialBasis`,
  `Real.smoothWronskian_monomialBasis_pos`: monomial basis and its strictly positive Wronskian.
* `Real.expPolyBasis`, `Real.smoothWronskian_expPolyBasis`,
  `Real.smoothWronskian_expPolyBasis_ne_zero`: exponential-polynomial basis and its nonvanishing
  Wronskian for `α ≠ 0`.
* `Real.oddSineBasis`, `Real.smoothWronskian_oddSineBasis_eq_zero`,
  `Real.oddSineBasis_symmetric_sum`, `Real.oddSineBasis_quad_approx_lower_bound`: vanishing
  Wronskian and sharp `h^2 / 2` quadratic approximation lower bound for the odd-sine space.
* `Real.trigBasis`, `Real.smoothWronskian_trigBasis`, `Real.smoothWronskian_trigBasis_ne_zero`:
  trigonometric basis with Wronskian `α ^ 3`.
-/

@[expose] public section

open Set
open scoped ContDiff Matrix Nat

namespace Real

/-! ### 1. Taylor Polynomials and Sharp Lagrange Derivative Remainder Bounds -/

section TaylorPoly

/-- The degree-`k` Taylor polynomial of `f : ℝ → ℝ` around `xBar`, evaluated at `x`. -/
noncomputable def taylorPolyAt (f : ℝ → ℝ) (k : ℕ) (xBar x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (k + 1), iteratedDeriv n f xBar / (n ! : ℝ) * (x - xBar) ^ n

theorem taylorPolyAt_def (f : ℝ → ℝ) (k : ℕ) (xBar : ℝ) :
    taylorPolyAt f k xBar = fun x ↦
      ∑ n ∈ Finset.range (k + 1), iteratedDeriv n f xBar / (n ! : ℝ) * (x - xBar) ^ n := rfl

@[simp, grind =] theorem taylorPolyAt_apply (f : ℝ → ℝ) (k : ℕ) (xBar x : ℝ) :
    taylorPolyAt f k xBar x =
      ∑ n ∈ Finset.range (k + 1), iteratedDeriv n f xBar / (n ! : ℝ) * (x - xBar) ^ n := rfl

/-- The degree-`0` Taylor polynomial of `f` around `xBar` is constantly `f xBar`. -/
theorem taylorPolyAt_zero (f : ℝ → ℝ) (xBar x : ℝ) :
    taylorPolyAt f 0 xBar x = f xBar := by
  simp

/-- Evaluating the degree-`k` Taylor polynomial of `f` around `xBar` at `xBar` yields `f xBar`. -/
theorem taylorPolyAt_self (f : ℝ → ℝ) (k : ℕ) (xBar : ℝ) :
    taylorPolyAt f k xBar xBar = f xBar := by
  rw [taylorPolyAt_apply, Finset.sum_range_succ']
  simp

/-- Additivity of `taylorPolyAt` for functions that are `C^k` at `xBar`. -/
theorem taylorPolyAt_add {f g : ℝ → ℝ} {k : ℕ} {xBar : ℝ}
    (hf : ContDiffAt ℝ k f xBar) (hg : ContDiffAt ℝ k g xBar) (x : ℝ) :
    taylorPolyAt (f + g) k xBar x = taylorPolyAt f k xBar x + taylorPolyAt g k xBar x := by
  simp only [taylorPolyAt_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnk : (n : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) :=
    Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hn))
  rw [iteratedDeriv_add (hf.of_le hnk) (hg.of_le hnk), add_div, add_mul]

/-- Subtractivity of `taylorPolyAt` for functions that are `C^k` at `xBar`. -/
theorem taylorPolyAt_sub {f g : ℝ → ℝ} {k : ℕ} {xBar : ℝ}
    (hf : ContDiffAt ℝ k f xBar) (hg : ContDiffAt ℝ k g xBar) (x : ℝ) :
    taylorPolyAt (f - g) k xBar x = taylorPolyAt f k xBar x - taylorPolyAt g k xBar x := by
  simp only [taylorPolyAt_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnk : (n : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) :=
    Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hn))
  rw [iteratedDeriv_sub (hf.of_le hnk) (hg.of_le hnk), sub_div, sub_mul]

/-- Scalar homogeneity of `taylorPolyAt`. -/
theorem taylorPolyAt_smul (c : ℝ) (f : ℝ → ℝ) (k : ℕ) (xBar x : ℝ) :
    taylorPolyAt (c • f) k xBar x = c * taylorPolyAt f k xBar x := by
  simp only [taylorPolyAt_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [iteratedDeriv_const_smul_field, smul_eq_mul, mul_div_assoc, mul_assoc]

/-- Finite-sum additivity of `taylorPolyAt` for functions that are `C^k` at `xBar`. -/
theorem taylorPolyAt_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {k : ℕ} {xBar : ℝ}
    (hf : ∀ i ∈ s, ContDiffAt ℝ k (f i) xBar) (x : ℝ) :
    taylorPolyAt (∑ i ∈ s, f i) k xBar x = ∑ i ∈ s, taylorPolyAt (f i) k xBar x := by
  simp only [taylorPolyAt_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnk : (n : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) :=
    Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hn))
  rw [iteratedDeriv_sum fun i hi ↦ (hf i hi).of_le hnk, Finset.sum_div, Finset.sum_mul]

/-- The degree-`≤ k` Taylor polynomial of `f : ℝ → ℝ` around `xBar` as an element of
`Polynomial ℝ`. -/
noncomputable def taylorPoly (f : ℝ → ℝ) (k : ℕ) (xBar : ℝ) : Polynomial ℝ :=
  ∑ n ∈ Finset.range (k + 1),
    Polynomial.C (iteratedDeriv n f xBar / (n ! : ℝ)) * (Polynomial.X - Polynomial.C xBar) ^ n

theorem taylorPoly_def (f : ℝ → ℝ) (k : ℕ) (xBar : ℝ) :
    taylorPoly f k xBar = ∑ n ∈ Finset.range (k + 1),
      Polynomial.C (iteratedDeriv n f xBar / (n ! : ℝ)) *
        (Polynomial.X - Polynomial.C xBar) ^ n := rfl

/-- Evaluating `taylorPoly f k xBar` at `x` agrees with `taylorPolyAt f k xBar x`. -/
theorem taylorPoly_eval (f : ℝ → ℝ) (k : ℕ) (xBar x : ℝ) :
    (taylorPoly f k xBar).eval x = taylorPolyAt f k xBar x := by
  rw [taylorPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp

/-- The Taylor polynomial `taylorPoly f k xBar` has natural degree at most `k`. -/
theorem natDegree_taylorPoly_le (f : ℝ → ℝ) (k : ℕ) (xBar : ℝ) :
    (taylorPoly f k xBar).natDegree ≤ k := by
  rw [taylorPoly_def]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le k, fun n hn ↦ ?_⟩
  have hnk : n ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  calc
    (Polynomial.C (iteratedDeriv n f xBar / (n ! : ℝ)) *
        (Polynomial.X - Polynomial.C xBar) ^ n).natDegree
      ≤ (Polynomial.C (iteratedDeriv n f xBar / (n ! : ℝ))).natDegree +
          ((Polynomial.X - Polynomial.C xBar) ^ n).natDegree := Polynomial.natDegree_mul_le
    _ ≤ 0 + n * (Polynomial.X - Polynomial.C xBar).natDegree := by
        rw [Polynomial.natDegree_C]
        exact Nat.add_le_add_left Polynomial.natDegree_pow_le 0
    _ = n := by simp
    _ ≤ k := hnk

/-- Exact derivative of the degree-`(k + 1)` Taylor polynomial:
`(T^{k+1} f)' = T^k (f')`. -/
theorem hasDerivAt_taylorPolyAt_succ (f : ℝ → ℝ) (k : ℕ) (xBar x : ℝ) :
    HasDerivAt (taylorPolyAt f (k + 1) xBar) (taylorPolyAt (deriv f) k xBar x) x := by
  have hterm : ∀ n : ℕ, HasDerivAt
      (fun t ↦ iteratedDeriv n f xBar / (n ! : ℝ) * (t - xBar) ^ n)
      (iteratedDeriv n f xBar / (n ! : ℝ) * (n * (x - xBar) ^ (n - 1) * 1)) x := fun n ↦
    (((hasDerivAt_id x).sub_const xBar).pow n).const_mul _
  refine (HasDerivAt.fun_sum fun n _ ↦ hterm n).congr_deriv ?_
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, taylorPolyAt_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.add_sub_cancel, mul_one]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hn1]

/-- Function-level derivative identity
`deriv (taylorPolyAt f (k + 1) xBar) = taylorPolyAt (deriv f) k xBar`. -/
theorem deriv_taylorPolyAt_succ (f : ℝ → ℝ) (k : ℕ) (xBar : ℝ) :
    deriv (taylorPolyAt f (k + 1) xBar) = taylorPolyAt (deriv f) k xBar :=
  funext fun x ↦ (hasDerivAt_taylorPolyAt_succ f k xBar x).deriv

/-- The degree-`0` Taylor polynomial is constant and therefore has derivative `0`. -/
theorem deriv_taylorPolyAt_zero (f : ℝ → ℝ) (xBar : ℝ) :
    deriv (taylorPolyAt f 0 xBar) = 0 := by
  ext x
  have hconst : taylorPolyAt f 0 xBar = fun _ ↦ f xBar := funext fun _ ↦ taylorPolyAt_zero f xBar _
  rw [hconst, deriv_const, Pi.zero_apply]

/-- Exact polynomial reproduction: if `p.natDegree ≤ k`, then the degree-`k` Taylor polynomial of
`t ↦ p.eval t` around any `xBar` agrees identically with `p.eval`. -/
theorem taylorPolyAt_polynomial_eval (p : Polynomial ℝ) {k : ℕ} (hp : p.natDegree ≤ k)
    (xBar x : ℝ) : taylorPolyAt (fun t ↦ p.eval t) k xBar x = p.eval x := by
  induction k generalizing p x with
  | zero =>
    rw [taylorPolyAt_zero]
    have hp0 : p = Polynomial.C (p.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hp)
    rw [hp0, Polynomial.eval_C, Polynomial.eval_C]
  | succ k ih =>
    let g : ℝ → ℝ := fun t ↦ p.eval t - taylorPolyAt (fun s ↦ p.eval s) (k + 1) xBar t
    have hderiv_p : deriv (fun s ↦ p.eval s) = fun s ↦ p.derivative.eval s :=
      funext fun s ↦ (p.hasDerivAt s).deriv
    have hdeg : p.derivative.natDegree ≤ k :=
      (Polynomial.natDegree_derivative_le p).trans (Nat.sub_le_of_le_add hp)
    have hderiv_g : ∀ t : ℝ, deriv g t = 0 := fun t ↦ by
      have hg : HasDerivAt g
          (p.derivative.eval t - taylorPolyAt (deriv (fun s ↦ p.eval s)) k xBar t) t :=
        (p.hasDerivAt t).sub (hasDerivAt_taylorPolyAt_succ (fun s ↦ p.eval s) k xBar t)
      rw [hg.deriv, hderiv_p, ih p.derivative hdeg t, sub_self]
    have hdiff_g : Differentiable ℝ g := fun t ↦
      ((p.hasDerivAt t).sub
        (hasDerivAt_taylorPolyAt_succ (fun s ↦ p.eval s) k xBar t)).differentiableAt
    have hg_eq : g x = g xBar := is_const_of_deriv_eq_zero hdiff_g hderiv_g x xBar
    have hg0 : g xBar = 0 := by simp only [g, taylorPolyAt_self, sub_self]
    linarith [hg_eq, hg0]

private lemma taylorWithinEval_uIcc_eq_taylorPolyAt {f : ℝ → ℝ} {k : ℕ} {xBar x : ℝ}
    (hne : xBar ≠ x) (hf : ContDiffAt ℝ (k + 1) f xBar) :
    taylorWithinEval f k (uIcc xBar x) xBar x = taylorPolyAt f k xBar x := by
  rw [taylor_within_apply, taylorPolyAt_apply]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnk : n ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  have hcd : ContDiffAt ℝ n f xBar := hf.of_le (Nat.cast_le.mpr (hnk.trans (Nat.le_succ k)))
  have hiter : iteratedDerivWithin n f (uIcc xBar x) xBar = iteratedDeriv n f xBar := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc hne) hcd left_mem_uIcc]
  rw [hiter, smul_eq_mul]
  ring

/-- Sharp Lagrange remainder bound on `[a, b]` around `xBar ∈ [a, b]` with exact `(k + 1)!`
denominator. -/
theorem abs_sub_taylorPolyAt_le {f : ℝ → ℝ} {k : ℕ} {a b xBar x M : ℝ}
    (hxBar : xBar ∈ Icc a b) (hx : x ∈ Icc a b)
    (hf : ∀ y ∈ Icc a b, ContDiffAt ℝ (k + 1) f y)
    (hM : ∀ y ∈ Icc a b, |iteratedDeriv (k + 1) f y| ≤ M) :
    |f x - taylorPolyAt f k xBar x| ≤ M * |x - xBar| ^ (k + 1) / ((k + 1)! : ℝ) := by
  rcases eq_or_ne xBar x with rfl | hne
  · rw [taylorPolyAt_self, sub_self, sub_self, abs_zero, zero_pow (Nat.succ_ne_zero k), mul_zero,
      zero_div]
  · have hsub : uIcc xBar x ⊆ Icc a b := uIcc_subset_Icc hxBar hx
    have hf_on : ContDiffOn ℝ (k + 1) f (uIcc xBar x) :=
      fun y hy ↦ (hf y (hsub hy)).contDiffWithinAt
    obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne hf_on
    rw [taylorWithinEval_uIcc_eq_taylorPolyAt hne (hf xBar hxBar)] at hrem
    have hξ_mem : ξ ∈ Icc a b := hsub (Ioo_subset_Icc_self hξ)
    rw [hrem, abs_div, abs_mul, abs_pow, Nat.abs_cast]
    gcongr
    exact hM ξ hξ_mem

/-- Diameter form of the sharp Lagrange remainder bound on `[a, b]` around `xBar ∈ [a, b]`. -/
theorem abs_sub_taylorPolyAt_le_diam {f : ℝ → ℝ} {k : ℕ} {a b xBar x M : ℝ}
    (hxBar : xBar ∈ Icc a b) (hx : x ∈ Icc a b)
    (hf : ∀ y ∈ Icc a b, ContDiffAt ℝ (k + 1) f y)
    (hM : ∀ y ∈ Icc a b, |iteratedDeriv (k + 1) f y| ≤ M) :
    |f x - taylorPolyAt f k xBar x| ≤ M * (b - a) ^ (k + 1) / ((k + 1)! : ℝ) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM xBar hxBar)
  have hdist : |x - xBar| ≤ b - a := abs_sub_le_iff.mpr ⟨by linarith [hx.2, hxBar.1],
    by linarith [hxBar.2, hx.1]⟩
  exact (abs_sub_taylorPolyAt_le hxBar hx hf hM).trans (by gcongr)

/-- Sharp Lagrange remainder bound for the first derivative on `[a, b]` around `xBar ∈ [a, b]`
with exact `k!` denominator. -/
theorem abs_deriv_sub_deriv_taylorPolyAt_le {f : ℝ → ℝ} {k : ℕ} {a b xBar x M : ℝ}
    (hxBar : xBar ∈ Icc a b) (hx : x ∈ Icc a b)
    (hf : ∀ y ∈ Icc a b, ContDiffAt ℝ (k + 1) f y)
    (hM : ∀ y ∈ Icc a b, |iteratedDeriv (k + 1) f y| ≤ M) :
    |deriv f x - deriv (taylorPolyAt f k xBar) x| ≤ M * |x - xBar| ^ k / (k ! : ℝ) := by
  cases k with
  | zero =>
    rw [deriv_taylorPolyAt_zero, Pi.zero_apply, sub_zero, pow_zero, mul_one, Nat.factorial_zero,
      Nat.cast_one, div_one]
    simpa [iteratedDeriv_one] using hM x hx
  | succ m =>
    rw [deriv_taylorPolyAt_succ]
    refine abs_sub_taylorPolyAt_le (f := deriv f) (k := m) hxBar hx ?_ ?_
    · intro y hy
      have hcd : ContDiffAt ℝ ((m + 1 + 1 : ℕ) : WithTop ℕ∞) f y := by
        simpa using hf y hy
      simpa using hcd.derivWithin (m := (m + 1 : ℕ)) (by norm_cast)
    · intro y hy
      rw [← iteratedDeriv_succ']
      exact hM y hy

/-- Diameter form of the sharp Lagrange derivative remainder bound on `[a, b]` around
`xBar ∈ [a, b]`. -/
theorem abs_deriv_sub_deriv_taylorPolyAt_le_diam {f : ℝ → ℝ} {k : ℕ} {a b xBar x M : ℝ}
    (hxBar : xBar ∈ Icc a b) (hx : x ∈ Icc a b)
    (hf : ∀ y ∈ Icc a b, ContDiffAt ℝ (k + 1) f y)
    (hM : ∀ y ∈ Icc a b, |iteratedDeriv (k + 1) f y| ≤ M) :
    |deriv f x - deriv (taylorPolyAt f k xBar) x| ≤ M * (b - a) ^ k / (k ! : ℝ) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM xBar hxBar)
  have hdist : |x - xBar| ≤ b - a := abs_sub_le_iff.mpr ⟨by linarith [hx.2, hxBar.1],
    by linarith [hxBar.2, hx.1]⟩
  exact (abs_deriv_sub_deriv_taylorPolyAt_le hxBar hx hf hM).trans (by gcongr)

end TaylorPoly

/-! ### 2. Basis-Change Covariance and Wronskian Simultaneous Polynomial Approximation -/

section WronskianApprox

/-- Basis-change covariance for the smooth Wronskian matrix: taking right linear combinations
`j ↦ ∑ l, A l j * v l` multiplies `smoothWronskianMatrix v xBar` on the right by `A`. -/
theorem smoothWronskianMatrix_linearComb {n : ℕ} (v : Fin n → ℝ → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (xBar : ℝ)
    (hv : ∀ j, ContDiffAt ℝ (n - 1 : ℕ) (v j) xBar) :
    smoothWronskianMatrix (fun j t ↦ ∑ l, A l j * v l t) xBar =
      smoothWronskianMatrix v xBar * A := by
  ext i j
  rw [smoothWronskianMatrix_apply, Matrix.mul_apply]
  have hfun : (fun t ↦ ∑ l : Fin n, A l j * v l t) = ∑ l : Fin n, (fun t ↦ A l j * v l t) := by
    ext t; simp
  rw [hfun, iteratedDeriv_sum fun l _ ↦ (contDiffAt_const (c := A l j)).mul
    ((hv l).of_le (Nat.cast_le.mpr (Nat.le_pred_of_lt i.isLt)))]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, smoothWronskianMatrix_apply, mul_comm]

/-- Basis-change covariance for the smooth Wronskian determinant. -/
theorem smoothWronskian_linearComb {n : ℕ} (v : Fin n → ℝ → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (xBar : ℝ)
    (hv : ∀ j, ContDiffAt ℝ (n - 1 : ℕ) (v j) xBar) :
    smoothWronskian (fun j t ↦ ∑ l, A l j * v l t) xBar = smoothWronskian v xBar * A.det := by
  rw [smoothWronskian_def, smoothWronskianMatrix_linearComb v A xBar hv, Matrix.det_mul,
    ← smoothWronskian_def]

/-- **Wronskian simultaneous polynomial approximation**: if `v : Fin (k + 1) → ℝ → ℝ` consists of
`C^{k+1}` functions on `[a, b]` with nonvanishing Wronskian at `xBar ∈ [a, b]`, bounded
`‖W(xBar)⁻¹‖_∞ ≤ C_W`, and uniformly bounded `(k + 1)`-th derivatives `|v_j^{(k+1)}| ≤ M`, then
every polynomial `p` of degree at most `k` with `|p^{(l)}(xBar)| ≤ Q_p` is simultaneously
approximated in value (`O((b - a)^{k+1})`) and derivative (`O((b - a)^k)`) by an element of
`Submodule.span ℝ (Set.range v)`. -/
theorem exists_mem_span_sub_polynomial_le {k : ℕ} {v : Fin (k + 1) → ℝ → ℝ}
    {a b xBar M C_W Q_p : ℝ} {p : Polynomial ℝ}
    (hxBar : xBar ∈ Icc a b)
    (hv : ∀ j, ∀ y ∈ Icc a b, ContDiffAt ℝ (k + 1) (v j) y)
    (hM : ∀ j, ∀ y ∈ Icc a b, |iteratedDeriv (k + 1) (v j) y| ≤ M)
    (hW : smoothWronskian v xBar ≠ 0)
    (hCW : ∀ j, ∑ l : Fin (k + 1), |(smoothWronskianMatrix v xBar)⁻¹ j l| ≤ C_W)
    (hp : p.natDegree ≤ k)
    (hQp : ∀ l : Fin (k + 1), |iteratedDeriv (l : ℕ) (fun t ↦ p.eval t) xBar| ≤ Q_p) :
    ∃ f ∈ Submodule.span ℝ (Set.range v),
      (∀ y ∈ Icc a b, ContDiffAt ℝ (k + 1) f y) ∧
      ∀ x ∈ Icc a b,
        |p.eval x - f x| ≤ ((k + 1 : ℝ) * C_W * Q_p * M / ((k + 1)! : ℝ)) * (b - a) ^ (k + 1) ∧
        |deriv (fun t ↦ p.eval t) x - deriv f x| ≤
          ((k + 1 : ℝ) * C_W * Q_p * M / (k ! : ℝ)) * (b - a) ^ k := by
  let W : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := smoothWronskianMatrix v xBar
  let q : Fin (k + 1) → ℝ := fun l ↦ iteratedDeriv (l : ℕ) (fun t ↦ p.eval t) xBar
  let c : Fin (k + 1) → ℝ := W⁻¹ *ᵥ q
  let f : ℝ → ℝ := ∑ j : Fin (k + 1), c j • v j
  have hWc : W *ᵥ c = q := by
    change W *ᵥ (W⁻¹ *ᵥ q) = q
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv W (isUnit_iff_ne_zero.mpr hW),
      Matrix.one_mulVec]
  have hQp0 : 0 ≤ Q_p := (abs_nonneg _).trans (hQp 0)
  have hCW0 : 0 ≤ C_W := (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (hCW 0)
  have hc_bound : ∀ j : Fin (k + 1), |c j| ≤ C_W * Q_p := fun j ↦ by
    calc
      |c j| = |∑ l : Fin (k + 1), W⁻¹ j l * q l| := rfl
      _ ≤ ∑ l : Fin (k + 1), |W⁻¹ j l * q l| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ l : Fin (k + 1), |W⁻¹ j l| * |q l| := by simp_rw [abs_mul]
      _ ≤ ∑ l : Fin (k + 1), |W⁻¹ j l| * Q_p :=
          Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hQp l) (abs_nonneg _)
      _ = (∑ l : Fin (k + 1), |W⁻¹ j l|) * Q_p := (Finset.sum_mul _ _ _).symm
      _ ≤ C_W * Q_p := mul_le_mul_of_nonneg_right (hCW j) hQp0
  have hp_eq : (fun t ↦ p.eval t) = fun t ↦ ∑ j : Fin (k + 1), c j * taylorPolyAt (v j) k xBar t :=
    funext fun t ↦ by
      rw [← taylorPolyAt_polynomial_eval p hp xBar t, taylorPolyAt_apply,
        ← Fin.sum_univ_eq_sum_range _ (k + 1)]
      have hterm : ∀ l : Fin (k + 1),
          iteratedDeriv (l : ℕ) (fun s ↦ p.eval s) xBar / ((l : ℕ)! : ℝ) * (t - xBar) ^ (l : ℕ) =
          ∑ j : Fin (k + 1),
            c j * (iteratedDeriv (l : ℕ) (v j) xBar / ((l : ℕ)! : ℝ) * (t - xBar) ^ (l : ℕ)) := by
        intro l
        have hl := congrFun hWc l
        simp only [Matrix.mulVec, dotProduct, W, smoothWronskianMatrix_apply, q] at hl
        rw [← hl, Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum, taylorPolyAt_apply, Fin.sum_univ_eq_sum_range (fun n ↦
        iteratedDeriv n (v j) xBar / (n ! : ℝ) * (t - xBar) ^ n) (k + 1)]
  have hf_span : f ∈ Submodule.span ℝ (Set.range v) :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hf_eq : f = fun t ↦ ∑ j : Fin (k + 1), c j * v j t := by
    ext t; simp [f]
  have hf_cd : ∀ y ∈ Icc a b, ContDiffAt ℝ (k + 1) f y := fun y hy ↦ by
    rw [hf_eq]
    exact ContDiffAt.sum fun j _ ↦ (contDiffAt_const (c := c j)).mul (hv j y hy)
  refine ⟨f, hf_span, hf_cd, fun x hx ↦ ⟨?_, ?_⟩⟩
  · have hsub : p.eval x - f x =
        ∑ j : Fin (k + 1), c j * (taylorPolyAt (v j) k xBar x - v j x) := by
      have hpx := congrFun hp_eq x
      simp only [hpx, f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib,
        ← mul_sub]
    calc
      |p.eval x - f x|
        = |∑ j : Fin (k + 1), c j * (taylorPolyAt (v j) k xBar x - v j x)| := by rw [hsub]
      _ ≤ ∑ j : Fin (k + 1), |c j * (taylorPolyAt (v j) k xBar x - v j x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin (k + 1), |c j| * |v j x - taylorPolyAt (v j) k xBar x| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_sub_comm]
      _ ≤ ∑ _j : Fin (k + 1), (C_W * Q_p) * (M * (b - a) ^ (k + 1) / ((k + 1)! : ℝ)) := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul (hc_bound j)
            (abs_sub_taylorPolyAt_le_diam hxBar hx (hv j) (hM j)) (abs_nonneg _)
            (mul_nonneg hCW0 hQp0)
      _ = ((k + 1 : ℝ) * C_W * Q_p * M / ((k + 1)! : ℝ)) * (b - a) ^ (k + 1) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]
          ring
  · have hdiff_tp : ∀ j : Fin (k + 1),
        DifferentiableAt ℝ (taylorPolyAt (v j) k xBar) x := fun j ↦ by
      cases k with
      | zero =>
        rw [show taylorPolyAt (v j) 0 xBar = fun _ ↦ v j xBar from
          funext fun _ ↦ taylorPolyAt_zero _ _ _]
        exact differentiableAt_const _
      | succ m => exact (hasDerivAt_taylorPolyAt_succ (v j) m xBar x).differentiableAt
    have hdiff_v : ∀ j : Fin (k + 1), DifferentiableAt ℝ (v j) x := fun j ↦
      ((hv j x hx).of_le (Nat.cast_le.mpr (Nat.succ_le_succ (Nat.zero_le k)))).differentiableAt
        one_ne_zero
    have hderiv_p : deriv (fun t ↦ p.eval t) x =
        ∑ j : Fin (k + 1), c j * deriv (taylorPolyAt (v j) k xBar) x := by
      rw [hp_eq, deriv_fun_sum fun j _ ↦ (hdiff_tp j).const_mul (c j)]
      exact Finset.sum_congr rfl fun j _ ↦ deriv_const_mul (c j) (hdiff_tp j)
    have hderiv_f : deriv f x = ∑ j : Fin (k + 1), c j * deriv (v j) x := by
      rw [hf_eq, deriv_fun_sum fun j _ ↦ (hdiff_v j).const_mul (c j)]
      exact Finset.sum_congr rfl fun j _ ↦ deriv_const_mul (c j) (hdiff_v j)
    have hsub : deriv (fun t ↦ p.eval t) x - deriv f x =
        ∑ j : Fin (k + 1), c j * (deriv (taylorPolyAt (v j) k xBar) x - deriv (v j) x) := by
      rw [hderiv_p, hderiv_f, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (mul_sub _ _ _).symm
    calc
      |deriv (fun t ↦ p.eval t) x - deriv f x|
        = |∑ j : Fin (k + 1), c j * (deriv (taylorPolyAt (v j) k xBar) x - deriv (v j) x)| := by
          rw [hsub]
      _ ≤ ∑ j : Fin (k + 1), |c j * (deriv (taylorPolyAt (v j) k xBar) x - deriv (v j) x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin (k + 1), |c j| * |deriv (v j) x - deriv (taylorPolyAt (v j) k xBar) x| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_sub_comm]
      _ ≤ ∑ _j : Fin (k + 1), (C_W * Q_p) * (M * (b - a) ^ k / (k ! : ℝ)) := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul (hc_bound j)
            (abs_deriv_sub_deriv_taylorPolyAt_le_diam hxBar hx (hv j) (hM j)) (abs_nonneg _)
            (mul_nonneg hCW0 hQp0)
      _ = ((k + 1 : ℝ) * C_W * Q_p * M / (k ! : ℝ)) * (b - a) ^ k := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]
          ring

end WronskianApprox

/-! ### 3. Concrete Wronskian Computations and Examples -/

section Examples

/-- The monomial basis `j ↦ (x ↦ x ^ j)` of polynomials of degree at most `d`. -/
def monomialBasis (d : ℕ) : Fin (d + 1) → ℝ → ℝ :=
  fun j x ↦ x ^ (j : ℕ)

theorem monomialBasis_def (d : ℕ) :
    monomialBasis d = fun (j : Fin (d + 1)) (x : ℝ) ↦ x ^ (j : ℕ) := rfl

@[simp, grind =] theorem monomialBasis_apply (d : ℕ) (j : Fin (d + 1)) (x : ℝ) :
    monomialBasis d j x = x ^ (j : ℕ) := rfl

/-- The smooth Wronskian of the monomial basis `{1, x, ..., x^d}` is constantly `∏ i, i!`. -/
theorem smoothWronskian_monomialBasis (d : ℕ) (xBar : ℝ) :
    smoothWronskian (monomialBasis d) xBar = ∏ i : Fin (d + 1), (i.val ! : ℝ) := by
  have htri : (smoothWronskianMatrix (monomialBasis d) xBar).IsUpperTriangular := fun i j hij ↦ by
    have hij' : (j : ℕ) < (i : ℕ) := hij
    rw [smoothWronskianMatrix_apply]
    change iteratedDeriv (i : ℕ) (· ^ (j : ℕ)) xBar = 0
    rw [iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr hij', Nat.cast_zero, zero_mul]
  rw [smoothWronskian_def, Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [smoothWronskianMatrix_apply]
  change iteratedDeriv (i : ℕ) (· ^ (i : ℕ)) xBar = (i.val ! : ℝ)
  rw [iteratedDeriv_pow, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]

/-- The smooth Wronskian of `monomialBasis d` is strictly positive everywhere. -/
theorem smoothWronskian_monomialBasis_pos (d : ℕ) (xBar : ℝ) :
    0 < smoothWronskian (monomialBasis d) xBar := by
  rw [smoothWronskian_monomialBasis]
  exact Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)

/-- The exponential-polynomial basis `{1, x, ..., x^(d-1), exp (α * x)}` of dimension `d + 1`. -/
noncomputable def expPolyBasis (d : ℕ) (α : ℝ) : Fin (d + 1) → ℝ → ℝ :=
  fun j x ↦ if j.val < d then x ^ (j : ℕ) else Real.exp (α * x)

theorem expPolyBasis_def (d : ℕ) (α : ℝ) :
    expPolyBasis d α = fun (j : Fin (d + 1)) (x : ℝ) ↦
      if j.val < d then x ^ (j : ℕ) else Real.exp (α * x) := rfl

@[simp, grind =] theorem expPolyBasis_apply (d : ℕ) (α : ℝ) (j : Fin (d + 1)) (x : ℝ) :
    expPolyBasis d α j x = if j.val < d then x ^ (j : ℕ) else Real.exp (α * x) := rfl

/-- The smooth Wronskian of the exponential-polynomial basis `{1, x, ..., x^(d-1), exp (α * x)}`
at `xBar` equals `(∏ i : Fin d, i!) * α ^ d * exp (α * xBar)`. -/
theorem smoothWronskian_expPolyBasis (d : ℕ) (α xBar : ℝ) :
    smoothWronskian (expPolyBasis d α) xBar =
      (∏ i : Fin d, (i.val ! : ℝ)) * α ^ d * Real.exp (α * xBar) := by
  have hcol_lt : ∀ j : Fin (d + 1), j.val < d → expPolyBasis d α j = fun x ↦ x ^ (j : ℕ) :=
    fun j hj ↦ funext fun x ↦ by simp [hj]
  have hcol_last : expPolyBasis d α (Fin.last d) = fun x ↦ Real.exp (α * x) :=
    funext fun x ↦ by simp
  have htri : (smoothWronskianMatrix (expPolyBasis d α) xBar).IsUpperTriangular := fun i j hij ↦ by
    have hij' : (j : ℕ) < (i : ℕ) := hij
    have hjd : j.val < d := lt_of_lt_of_le hij' (Nat.le_of_lt_succ i.isLt)
    rw [smoothWronskianMatrix_apply, hcol_lt j hjd, iteratedDeriv_pow,
      Nat.descFactorial_eq_zero_iff_lt.mpr hij', Nat.cast_zero, zero_mul]
  rw [smoothWronskian_def, Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_castSucc, mul_assoc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [smoothWronskianMatrix_apply, hcol_lt i.castSucc i.isLt, Fin.val_castSucc,
      iteratedDeriv_pow, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
  · rw [smoothWronskianMatrix_apply, hcol_last, Fin.val_last, iteratedDeriv_exp_const_mul]

/-- For `α ≠ 0`, the smooth Wronskian of `expPolyBasis d α` is nonzero everywhere. -/
theorem smoothWronskian_expPolyBasis_ne_zero (d : ℕ) {α : ℝ} (hα : α ≠ 0) (xBar : ℝ) :
    smoothWronskian (expPolyBasis d α) xBar ≠ 0 := by
  rw [smoothWronskian_expPolyBasis]
  refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero d hα)) (Real.exp_ne_zero _)
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

private lemma deriv_sin_mul_sub (α xBar : ℝ) :
    deriv (fun x ↦ Real.sin (α * (x - xBar))) = fun x ↦ α * Real.cos (α * (x - xBar)) := by
  ext x
  have hlin : HasDerivAt (fun t ↦ α * (t - xBar)) α x := by
    simpa using ((hasDerivAt_id x).sub_const xBar).const_mul α
  rw [hlin.sin.deriv, mul_comm]

private lemma deriv_cos_mul_sub (α xBar : ℝ) :
    deriv (fun x ↦ Real.cos (α * (x - xBar))) = fun x ↦ -α * Real.sin (α * (x - xBar)) := by
  ext x
  have hlin : HasDerivAt (fun t ↦ α * (t - xBar)) α x := by
    simpa using ((hasDerivAt_id x).sub_const xBar).const_mul α
  rw [hlin.cos.deriv]
  ring

/-- The three-function basis `{1, x - xBar, sin (α * (x - xBar))}` centered at `xBar`. -/
noncomputable def oddSineBasis (α xBar : ℝ) : Fin 3 → ℝ → ℝ :=
  ![fun _ ↦ 1, fun x ↦ x - xBar, fun x ↦ Real.sin (α * (x - xBar))]

theorem oddSineBasis_def (α xBar : ℝ) :
    oddSineBasis α xBar = ![fun _ ↦ 1, fun x ↦ x - xBar, fun x ↦ Real.sin (α * (x - xBar))] := rfl

@[simp, grind =] theorem oddSineBasis_zero (α xBar x : ℝ) : oddSineBasis α xBar 0 x = 1 := rfl

@[simp, grind =] theorem oddSineBasis_one (α xBar x : ℝ) : oddSineBasis α xBar 1 x = x - xBar := rfl

@[simp, grind =] theorem oddSineBasis_two (α xBar x : ℝ) :
    oddSineBasis α xBar 2 x = Real.sin (α * (x - xBar)) := rfl

/-- The smooth Wronskian of `oddSineBasis α xBar` vanishes at `xBar` because all three second
derivatives vanish at `xBar`. -/
theorem smoothWronskian_oddSineBasis_eq_zero (α xBar : ℝ) :
    smoothWronskian (oddSineBasis α xBar) xBar = 0 := by
  have hd2_0 : iteratedDeriv 2 (oddSineBasis α xBar 0) xBar = 0 := by
    change iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℝ)) xBar = 0
    rw [iteratedDeriv_const]; simp
  have hd2_1 : iteratedDeriv 2 (oddSineBasis α xBar 1) xBar = 0 := by
    have h1 : deriv (oddSineBasis α xBar 1) = fun _ ↦ (1 : ℝ) :=
      funext fun x ↦ by
        change deriv (fun t ↦ t - xBar) x = 1
        exact ((hasDerivAt_id x).sub_const xBar).deriv
    rw [iteratedDeriv_succ', h1, iteratedDeriv_one, deriv_const]
  have hd2_2 : iteratedDeriv 2 (oddSineBasis α xBar 2) xBar = 0 := by
    have h1 : deriv (oddSineBasis α xBar 2) = fun x ↦ α * Real.cos (α * (x - xBar)) :=
      deriv_sin_mul_sub α xBar
    have h2 : deriv (fun x ↦ α * Real.cos (α * (x - xBar))) xBar =
        α * (-α * Real.sin (α * (xBar - xBar))) := by
      have hdiff : DifferentiableAt ℝ (fun x ↦ Real.cos (α * (x - xBar))) xBar :=
        ((Real.hasDerivAt_cos _).comp xBar
          (((hasDerivAt_id xBar).sub_const xBar).const_mul α)).differentiableAt
      rw [deriv_const_mul α hdiff, deriv_cos_mul_sub]
    rw [iteratedDeriv_succ', h1, iteratedDeriv_one, h2]
    simp
  rw [smoothWronskian_three, hd2_0, hd2_1, hd2_2]
  ring

/-- Every function in `span {1, x - xBar, sin (α * (x - xBar))}` satisfies the symmetry identity
`f (xBar + h) + f (xBar - h) = 2 * f xBar`. -/
theorem oddSineBasis_symmetric_sum {α xBar : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ Submodule.span ℝ (Set.range (oddSineBasis α xBar))) (h : ℝ) :
    f (xBar + h) + f (xBar - h) = 2 * f xBar := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro g ⟨i, rfl⟩
    fin_cases i
    · change (1 : ℝ) + 1 = 2 * 1; ring
    · change (xBar + h - xBar) + (xBar - h - xBar) = 2 * (xBar - xBar); ring
    · change Real.sin (α * (xBar + h - xBar)) + Real.sin (α * (xBar - h - xBar)) =
        2 * Real.sin (α * (xBar - xBar))
      simp [mul_neg, Real.sin_neg]
  · simp
  · intro g₁ g₂ _ _ ih₁ ih₂
    simp only [Pi.add_apply]
    linarith
  · intro c g _ ih
    simp only [Pi.smul_apply, smul_eq_mul]
    calc
      c * g (xBar + h) + c * g (xBar - h) = c * (g (xBar + h) + g (xBar - h)) := by ring
      _ = c * (2 * g xBar) := by rw [ih]
      _ = 2 * (c * g xBar) := by ring

/-- Sharp quadratic approximation lower bound: on `[xBar - h, xBar + h]` (`0 ≤ h`), every element
of `span {1, x - xBar, sin (α * (x - xBar))}` has supremum distance at least `h ^ 2 / 2` from
`x ↦ (x - xBar) ^ 2`. -/
theorem oddSineBasis_quad_approx_lower_bound {α xBar h : ℝ} (hh : 0 ≤ h) {f : ℝ → ℝ}
    (hf : f ∈ Submodule.span ℝ (Set.range (oddSineBasis α xBar))) :
    ∃ x ∈ Icc (xBar - h) (xBar + h), h ^ 2 / 2 ≤ |(x - xBar) ^ 2 - f x| := by
  have hsym := oddSineBasis_symmetric_sum hf h
  by_contra hlt
  push Not at hlt
  have h1 := hlt (xBar + h) ⟨by linarith, le_rfl⟩
  have h2 := hlt (xBar - h) ⟨le_rfl, by linarith⟩
  have h0 := hlt xBar ⟨by linarith, by linarith⟩
  have he1 : (xBar + h - xBar) ^ 2 - f (xBar + h) ≤ |(xBar + h - xBar) ^ 2 - f (xBar + h)| :=
    le_abs_self _
  have he2 : (xBar - h - xBar) ^ 2 - f (xBar - h) ≤ |(xBar - h - xBar) ^ 2 - f (xBar - h)| :=
    le_abs_self _
  have he0 : -((xBar - xBar) ^ 2 - f xBar) ≤ |(xBar - xBar) ^ 2 - f xBar| :=
    neg_le_abs _
  linarith

/-- The three-function trigonometric basis `{1, cos (α * (x - xBar)), sin (α * (x - xBar))}`
centered at `xBar`. -/
noncomputable def trigBasis (α xBar : ℝ) : Fin 3 → ℝ → ℝ :=
  ![fun _ ↦ 1, fun x ↦ Real.cos (α * (x - xBar)), fun x ↦ Real.sin (α * (x - xBar))]

theorem trigBasis_def (α xBar : ℝ) :
    trigBasis α xBar =
      ![fun _ ↦ 1, fun x ↦ Real.cos (α * (x - xBar)), fun x ↦ Real.sin (α * (x - xBar))] := rfl

@[simp, grind =] theorem trigBasis_zero (α xBar x : ℝ) : trigBasis α xBar 0 x = 1 := rfl

@[simp, grind =] theorem trigBasis_one (α xBar x : ℝ) :
    trigBasis α xBar 1 x = Real.cos (α * (x - xBar)) := rfl

@[simp, grind =] theorem trigBasis_two (α xBar x : ℝ) :
    trigBasis α xBar 2 x = Real.sin (α * (x - xBar)) := rfl

/-- The smooth Wronskian of `trigBasis α xBar` at `xBar` equals `α ^ 3`. -/
theorem smoothWronskian_trigBasis (α xBar : ℝ) :
    smoothWronskian (trigBasis α xBar) xBar = α ^ 3 := by
  have hd1_0 : deriv (trigBasis α xBar 0) xBar = 0 := deriv_const xBar (1 : ℝ)
  have hd1_1 : deriv (trigBasis α xBar 1) xBar = 0 := by
    change deriv (fun x ↦ Real.cos (α * (x - xBar))) xBar = 0
    rw [deriv_cos_mul_sub]; simp
  have hd1_2 : deriv (trigBasis α xBar 2) xBar = α := by
    change deriv (fun x ↦ Real.sin (α * (x - xBar))) xBar = α
    rw [deriv_sin_mul_sub]; simp
  have hd2_0 : iteratedDeriv 2 (trigBasis α xBar 0) xBar = 0 := by
    change iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℝ)) xBar = 0
    rw [iteratedDeriv_const]; simp
  have hd2_1 : iteratedDeriv 2 (trigBasis α xBar 1) xBar = -(α ^ 2) := by
    have hdiff : DifferentiableAt ℝ (fun x ↦ Real.sin (α * (x - xBar))) xBar :=
      ((Real.hasDerivAt_sin _).comp xBar
        (((hasDerivAt_id xBar).sub_const xBar).const_mul α)).differentiableAt
    rw [iteratedDeriv_succ', show deriv (trigBasis α xBar 1) =
      fun x ↦ -α * Real.sin (α * (x - xBar)) from deriv_cos_mul_sub α xBar,
      iteratedDeriv_one, deriv_const_mul (-α) hdiff, deriv_sin_mul_sub]
    simp; ring
  have hd2_2 : iteratedDeriv 2 (trigBasis α xBar 2) xBar = 0 := by
    have hdiff : DifferentiableAt ℝ (fun x ↦ Real.cos (α * (x - xBar))) xBar :=
      ((Real.hasDerivAt_cos _).comp xBar
        (((hasDerivAt_id xBar).sub_const xBar).const_mul α)).differentiableAt
    rw [iteratedDeriv_succ', show deriv (trigBasis α xBar 2) =
      fun x ↦ α * Real.cos (α * (x - xBar)) from deriv_sin_mul_sub α xBar,
      iteratedDeriv_one, deriv_const_mul α hdiff, deriv_cos_mul_sub]
    simp
  rw [smoothWronskian_three, trigBasis_zero, trigBasis_one, trigBasis_two,
    hd1_0, hd1_1, hd1_2, hd2_0, hd2_1, hd2_2]
  simp; ring

/-- For `α ≠ 0`, the smooth Wronskian of `trigBasis α xBar` is nonzero at `xBar`. -/
theorem smoothWronskian_trigBasis_ne_zero {α : ℝ} (hα : α ≠ 0) (xBar : ℝ) :
    smoothWronskian (trigBasis α xBar) xBar ≠ 0 := by
  rw [smoothWronskian_trigBasis]
  exact pow_ne_zero 3 hα

end Examples

end Real
