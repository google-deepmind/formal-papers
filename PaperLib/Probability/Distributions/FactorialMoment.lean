/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Exponential

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Data.Nat.Factorial.NatCast
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Factorial Moment Functional, Exponential Integrals, and 1D Factorial Conjecture

This module develops the polynomial factorial-moment functional `p ↦ ∑ k, p.coeff k * k!`, its
half-line Laplace/exponential integral representations, and the one-variable Factorial Conjecture:

1. **Factorial Moment Functional**:
   Over any semiring `R`, `Polynomial.factorialMomentFunctional` is the `R`-linear map
   `R[X] →ₗ[R] R` sending `∑ k, c_k X^k` to `∑ k, c_k * (k! : R)`, together with its complete
   simplification API (`factorialMomentFunctional_monomial`, `factorialMomentFunctional_C`,
   `factorialMomentFunctional_one`, `factorialMomentFunctional_X_pow`,
   `factorialMomentFunctional_X`, `factorialMomentFunctional_C_mul`,
   `map_factorialMomentFunctional`).
2. **Half-Line Exponential and `expMeasure` Integrals**:
   Via `TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi` and
   `TauCeti.integral_pow_mul_exp_neg_mul_Ioi`, polynomial evaluation against `e^{-a t}` on `(0, ∞)`
   and against `ProbabilityTheory.expMeasure 1` reproduces `factorialMomentFunctional` over both
   `ℝ` and `ℂ` (`Polynomial.integral_eval_mul_exp_neg_Ioi`,
   `Polynomial.integral_eval_expMeasure_one`, `Polynomial.integral_complex_eval_mul_exp_neg_Ioi`,
   `Polynomial.integral_complex_eval_expMeasure_one`).
3. **One-Variable Factorial Conjecture (van den Essen--Wright--Zhao, 2011)**:
   If `p : ℂ[X]` satisfies `(p ^ m).factorialMomentFunctional = 0` for all `m ≥ 1`, then `p = 0`
   (`Polynomial.eq_zero_of_forall_factorialMomentFunctional_pow_eq_zero`), extending via any
   injective ring homomorphism into `ℂ` (`_of_injective`, `_real`). The proof normalizes to
   monic `p = X^(d-1)(X + a) + R` (`deg R ≤ d - 2`) and takes `(dm)!⁻¹ L(p^m) → exp(a / d) ≠ 0`
   by Tannery's dominated convergence theorem and elementary descending-factorial bounds.
4. **Witnesses and Sharpness**:
   Concrete witnesses verify that `m = 1` vanishing alone does not force `p = 0` (`X - 1` has
   `L(X - 1) = 0` and `L((X - 1)^2) = 1`), and verify non-vacuity of the integral evaluation.

## Main declarations

* `Polynomial.factorialMomentFunctional`: the `R`-linear functional sending `X^k` to `k!`.
* `Polynomial.factorialMomentFunctional_def`, `Polynomial.factorialMomentFunctional_eq_sum_range`,
  `Polynomial.factorialMomentFunctional_monomial`, `Polynomial.factorialMomentFunctional_C`,
  `Polynomial.factorialMomentFunctional_one`, `Polynomial.factorialMomentFunctional_X_pow`,
  `Polynomial.factorialMomentFunctional_X`, `Polynomial.factorialMomentFunctional_C_mul`,
  `Polynomial.map_factorialMomentFunctional`: core algebraic API.
* `Polynomial.integrableOn_eval_mul_exp_neg_mul_Ioi`,
  `Polynomial.integral_eval_mul_exp_neg_mul_Ioi`, `Polynomial.integral_eval_mul_exp_neg_Ioi`,
  `Polynomial.integral_eval_expMeasure_one`,
  `Polynomial.integrableOn_complex_eval_mul_exp_neg_Ioi`,
  `Polynomial.integral_complex_eval_mul_exp_neg_Ioi`,
  `Polynomial.integral_complex_eval_expMeasure_one`: half-line exponential and `expMeasure 1`
  integral representations.
* `Polynomial.eq_zero_of_forall_factorialMomentFunctional_pow_eq_zero`,
  `Polynomial.forall_factorialMomentFunctional_pow_eq_zero_iff`,
  `Polynomial.eq_zero_of_forall_factorialMomentFunctional_pow_eq_zero_of_injective`,
  `Polynomial.eq_zero_of_forall_factorialMomentFunctional_pow_eq_zero_real`: the one-variable
  Factorial Conjecture over `ℂ`, subrings of `ℂ`, and `ℝ`.
* `Polynomial.factorialMomentFunctional_X_sub_one_real`,
  `Polynomial.factorialMomentFunctional_X_sub_one_sq_real`,
  `Polynomial.integral_expMeasure_one_X_sq_add_one`: sharpness and non-vacuity witnesses.

## References

* Michael Wilson, *A face-isolation proof of the two-variable Gaussian Moments Conjecture*,
  arXiv:2607.23887 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Nat

namespace Polynomial

section Functional

variable {R : Type*} [Semiring R]

/-- The `R`-linear factorial-moment functional on `R[X]`, sending `∑ k, c_k X^k` to
`∑ k, c_k * (k! : R)`. -/
noncomputable def factorialMomentFunctional : R[X] →ₗ[R] R where
  toFun p := ∑ k ∈ p.support, p.coeff k * (k ! : R)
  map_add' p q := by
    classical
    have hp : p.support ⊆ p.support ∪ q.support := Finset.subset_union_left
    have hq : q.support ⊆ p.support ∪ q.support := Finset.subset_union_right
    have hpq : (p + q).support ⊆ p.support ∪ q.support := support_add
    rw [Finset.sum_subset hpq (fun k _ hk ↦ by rw [notMem_support_iff.mp hk, zero_mul]),
      Finset.sum_subset hp (fun k _ hk ↦ by rw [notMem_support_iff.mp hk, zero_mul]),
      Finset.sum_subset hq (fun k _ hk ↦ by rw [notMem_support_iff.mp hk, zero_mul]),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_add, add_mul]
  map_smul' c p := by
    classical
    have hcp : (c • p).support ⊆ p.support := support_smul c p
    rw [Finset.sum_subset hcp (fun k _ hk ↦ by rw [notMem_support_iff.mp hk, zero_mul]),
      RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_assoc]

/-- Definitional expansion of `Polynomial.factorialMomentFunctional`. -/
theorem factorialMomentFunctional_def (p : R[X]) :
    p.factorialMomentFunctional = ∑ k ∈ p.support, p.coeff k * (k ! : R) := rfl

/-- Over any `Finset.range N` strictly above `p.natDegree`, `p.factorialMomentFunctional` equals
the truncated sum `∑ k ∈ Finset.range N, p.coeff k * (k! : R)`. -/
theorem factorialMomentFunctional_eq_sum_range (p : R[X]) {N : ℕ} (hN : p.natDegree < N) :
    p.factorialMomentFunctional = ∑ k ∈ Finset.range N, p.coeff k * (k ! : R) := by
  classical
  have hsub : p.support ⊆ Finset.range N := fun k hk ↦
    Finset.mem_range.mpr ((le_natDegree_of_ne_zero (mem_support_iff.mp hk)).trans_lt hN)
  rw [factorialMomentFunctional_def]
  exact Finset.sum_subset hsub fun k _ hk ↦ by simp [notMem_support_iff.mp hk]

@[simp, grind =]
theorem factorialMomentFunctional_monomial (k : ℕ) (a : R) :
    (monomial k a).factorialMomentFunctional = a * (k ! : R) := by
  rw [factorialMomentFunctional_eq_sum_range _ (natDegree_monomial_le a |>.trans_lt
    (Nat.lt_succ_self k))]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j hj hjk
    simp [coeff_monomial, hjk.symm]
  · simp

@[simp, grind =]
theorem factorialMomentFunctional_C (a : R) :
    (C a).factorialMomentFunctional = a := by
  simpa using factorialMomentFunctional_monomial 0 a

@[simp, grind =]
theorem factorialMomentFunctional_one :
    (1 : R[X]).factorialMomentFunctional = 1 := by
  simpa using factorialMomentFunctional_C (1 : R)

@[simp, grind =]
theorem factorialMomentFunctional_X_pow (k : ℕ) :
    (X ^ k : R[X]).factorialMomentFunctional = (k ! : R) := by
  simp [X_pow_eq_monomial]

@[simp, grind =]
theorem factorialMomentFunctional_X :
    (X : R[X]).factorialMomentFunctional = 1 := by
  simpa using factorialMomentFunctional_X_pow (R := R) 1

@[simp, grind =]
theorem factorialMomentFunctional_C_mul (a : R) (p : R[X]) :
    (C a * p).factorialMomentFunctional = a * p.factorialMomentFunctional := by
  rw [← smul_eq_C_mul, LinearMap.map_smul, smul_eq_mul]

@[simp, grind =]
theorem map_factorialMomentFunctional {S : Type*} [Semiring S] (f : R →+* S) (p : R[X]) :
    (p.map f).factorialMomentFunctional = f p.factorialMomentFunctional := by
  rw [factorialMomentFunctional_eq_sum_range _ (natDegree_map_le.trans_lt (Nat.lt_succ_self _)),
    factorialMomentFunctional_eq_sum_range p (Nat.lt_succ_self _), map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_map, map_mul, map_natCast]

end Functional

section Integrals

open MeasureTheory ProbabilityTheory

/-- For any real polynomial `p` and `a > 0`, `t ↦ p.eval t * exp (-(a * t))` is integrable on
`(0, ∞)`. -/
theorem integrableOn_eval_mul_exp_neg_mul_Ioi (p : ℝ[X]) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ p.eval t * Real.exp (-(a * t))) (Set.Ioi 0) := by
  have heq : (fun t : ℝ ↦ p.eval t * Real.exp (-(a * t))) =
      fun t : ℝ ↦ ∑ k ∈ Finset.range (p.natDegree + 1),
        p.coeff k * (t ^ k * Real.exp (-(a * t))) := by
    ext t
    rw [eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq]
  exact integrable_finsetSum _ fun k _ ↦
    (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k ha).const_mul (p.coeff k)

/-- Half-line Laplace moment formula for real polynomials: for `a > 0`,
`∫ t in Ioi 0, p.eval t * exp (-(a * t)) = ∑ k ≤ p.natDegree, p.coeff k * k! / a ^ (k + 1)`. -/
theorem integral_eval_mul_exp_neg_mul_Ioi (p : ℝ[X]) {a : ℝ} (ha : 0 < a) :
    ∫ t in Set.Ioi (0 : ℝ), p.eval t * Real.exp (-(a * t)) =
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * (k ! : ℝ) / a ^ (k + 1) := by
  have heq : (fun t : ℝ ↦ p.eval t * Real.exp (-(a * t))) =
      fun t : ℝ ↦ ∑ k ∈ Finset.range (p.natDegree + 1),
        p.coeff k * (t ^ k * Real.exp (-(a * t))) := by
    ext t
    rw [eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq, integral_finsetSum _ fun k _ ↦
    (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k ha).const_mul (p.coeff k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi k ha, mul_div_assoc']

/-- Half-line unit-rate exponential integral representation of `factorialMomentFunctional` on
`ℝ[X]`. -/
theorem integral_eval_mul_exp_neg_Ioi (p : ℝ[X]) :
    ∫ t in Set.Ioi (0 : ℝ), p.eval t * Real.exp (-t) = p.factorialMomentFunctional := by
  have h := integral_eval_mul_exp_neg_mul_Ioi p zero_lt_one
  simp only [one_mul, one_pow, div_one] at h
  rw [h, factorialMomentFunctional_eq_sum_range p (Nat.lt_succ_self _)]

/-- Every real polynomial is integrable against `ProbabilityTheory.expMeasure r` for `r > 0`. -/
theorem integrable_eval_expMeasure (p : ℝ[X]) {r : ℝ} (hr : 0 < r) :
    Integrable (fun t : ℝ ↦ p.eval t) (expMeasure r) := by
  have heq : (fun t : ℝ ↦ p.eval t) =
      fun t : ℝ ↦ ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * t ^ k := by
    ext t
    rw [eval_eq_sum_range]
  rw [heq]
  exact integrable_finsetSum _ fun k _ ↦
    (TauCeti.Probability.integrable_pow_expMeasure hr k).const_mul (p.coeff k)

/-- Expectation of `p.eval` under the unit-rate exponential distribution equals
`p.factorialMomentFunctional`. -/
theorem integral_eval_expMeasure_one (p : ℝ[X]) :
    ∫ t : ℝ, p.eval t ∂(expMeasure 1) = p.factorialMomentFunctional := by
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi zero_lt_one]
  simpa only [one_mul, mul_one, smul_eq_mul, mul_comm] using integral_eval_mul_exp_neg_Ioi p

/-- For any complex polynomial `p`, `t ↦ p.eval (t : ℂ) * exp (-t)` is integrable on `(0, ∞)`. -/
theorem integrableOn_complex_eval_mul_exp_neg_Ioi (p : ℂ[X]) :
    IntegrableOn (fun t : ℝ ↦ p.eval (t : ℂ) * Complex.exp (-(t : ℂ))) (Set.Ioi 0) := by
  have heq : (fun t : ℝ ↦ p.eval (t : ℂ) * Complex.exp (-(t : ℂ))) =
      fun t : ℝ ↦ ∑ k ∈ Finset.range (p.natDegree + 1),
        p.coeff k * Complex.ofRealCLM (t ^ k * Real.exp (-t)) := by
    ext t
    rw [eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Complex.ofRealCLM_apply, Complex.ofReal_exp]
    ring
  rw [heq]
  refine integrable_finsetSum _ fun k _ ↦ ?_
  have hk : IntegrableOn (fun t : ℝ ↦ t ^ k * Real.exp (-t)) (Set.Ioi 0) := by
    simpa only [one_mul] using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k zero_lt_one
  exact (Complex.ofRealCLM.integrable_comp hk).const_mul (p.coeff k)

/-- Half-line unit-rate exponential integral representation of `factorialMomentFunctional` on
`ℂ[X]`. -/
theorem integral_complex_eval_mul_exp_neg_Ioi (p : ℂ[X]) :
    ∫ t in Set.Ioi (0 : ℝ), p.eval (t : ℂ) * Complex.exp (-(t : ℂ)) =
      p.factorialMomentFunctional := by
  have hterm : ∀ k : ℕ,
      IntegrableOn (fun t : ℝ ↦ t ^ k * Real.exp (-t)) (Set.Ioi 0) := fun k ↦ by
    simpa only [one_mul] using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k zero_lt_one
  have heq : (fun t : ℝ ↦ p.eval (t : ℂ) * Complex.exp (-(t : ℂ))) =
      fun t : ℝ ↦ ∑ k ∈ Finset.range (p.natDegree + 1),
        p.coeff k * Complex.ofRealCLM (t ^ k * Real.exp (-t)) := by
    ext t
    rw [eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Complex.ofRealCLM_apply, Complex.ofReal_exp]
    ring
  rw [heq, integral_finsetSum _ fun k _ ↦
    (Complex.ofRealCLM.integrable_comp (hterm k)).const_mul (p.coeff k),
    factorialMomentFunctional_eq_sum_range p (Nat.lt_succ_self _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, Complex.ofRealCLM.integral_comp_comm (hterm k)]
  have hval : ∫ t in Set.Ioi (0 : ℝ), t ^ k * Real.exp (-t) = (k ! : ℝ) := by
    simpa only [one_mul, one_pow, div_one] using
      TauCeti.integral_pow_mul_exp_neg_mul_Ioi k zero_lt_one
  rw [hval, Complex.ofRealCLM_apply, Complex.ofReal_natCast]

/-- Expectation of `fun t : ℝ ↦ p.eval (t : ℂ)` under `ProbabilityTheory.expMeasure 1` equals
`p.factorialMomentFunctional`. -/
theorem integral_complex_eval_expMeasure_one (p : ℂ[X]) :
    ∫ t : ℝ, p.eval (t : ℂ) ∂(expMeasure 1) = p.factorialMomentFunctional := by
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi zero_lt_one]
  simpa only [one_mul, mul_one, Complex.real_smul, Complex.ofReal_exp, Complex.ofReal_neg,
    mul_comm] using integral_complex_eval_mul_exp_neg_Ioi p

end Integrals

section FactorialConjecture1D

open Filter
open scoped Topology

private noncomputable def polyL1Norm (p : ℂ[X]) : ℝ :=
  ∑ k ∈ p.support, ‖p.coeff k‖

private lemma polyL1Norm_nonneg (p : ℂ[X]) : 0 ≤ polyL1Norm p :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

private lemma polyL1Norm_mul_le (p q : ℂ[X]) :
    polyL1Norm (p * q) ≤ polyL1Norm p * polyL1Norm q := by
  classical
  have hsub : (p * q).support ⊆ Finset.image (fun uv : ℕ × ℕ ↦ uv.1 + uv.2)
      (p.support ×ˢ q.support) := by
    intro k hk
    have hne : (p * q).coeff k ≠ 0 := mem_support_iff.mp hk
    rw [coeff_mul] at hne
    obtain ⟨⟨i, j⟩, hij, hij_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    refine Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨?_, ?_⟩,
      Finset.mem_antidiagonal.mp hij⟩ <;>
    · rw [mem_support_iff]
      intro h0
      simp [h0] at hij_ne
  calc
    polyL1Norm (p * q)
        ≤ ∑ k ∈ Finset.image (fun uv : ℕ × ℕ ↦ uv.1 + uv.2) (p.support ×ˢ q.support),
            ‖(p * q).coeff k‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
    _ ≤ ∑ k ∈ Finset.image (fun uv : ℕ × ℕ ↦ uv.1 + uv.2) (p.support ×ˢ q.support),
            ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, ‖p.coeff ij.1‖ * ‖q.coeff ij.2‖ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [coeff_mul]
          refine (norm_sum_le _ _).trans_eq ?_
          exact Finset.sum_congr rfl fun ij _ ↦ norm_mul _ _
    _ ≤ ∑ uv ∈ p.support ×ˢ q.support, ‖p.coeff uv.1‖ * ‖q.coeff uv.2‖ := by
          have hpair : ∀ k : ℕ,
              ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, ‖p.coeff ij.1‖ * ‖q.coeff ij.2‖ =
              ∑ uv ∈ (p.support ×ˢ q.support).filter (fun uv ↦ uv.1 + uv.2 = k),
                ‖p.coeff uv.1‖ * ‖q.coeff uv.2‖ := by
            intro k
            have hanti :
                ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, ‖p.coeff ij.1‖ * ‖q.coeff ij.2‖ =
                ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal k).filter
                  (fun ij ↦ ij ∈ p.support ×ˢ q.support),
                    ‖p.coeff ij.1‖ * ‖q.coeff ij.2‖ := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) fun ij hij_mem hij ↦ ?_
              have hnot : ¬ (ij.1 ∈ p.support ∧ ij.2 ∈ q.support) := fun h12 ↦
                hij (Finset.mem_filter.mpr ⟨hij_mem, Finset.mem_product.mpr h12⟩)
              by_cases h1 : ij.1 ∈ p.support
              · have h2 : ij.2 ∉ q.support := fun h2 ↦ hnot ⟨h1, h2⟩
                simp [notMem_support_iff.mp h2]
              · simp [notMem_support_iff.mp h1]
            rw [hanti]
            refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
            ext uv
            simp [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_product, and_comm]
          simp_rw [hpair]
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun uv : ℕ × ℕ ↦ uv.1 + uv.2)
            fun _ h ↦ Finset.mem_image_of_mem _ h]
    _ = polyL1Norm p * polyL1Norm q := by
          rw [Finset.sum_product]
          dsimp only
          rw [← Finset.sum_mul_sum]
          rfl

private lemma polyL1Norm_pow_le (p : ℂ[X]) (l : ℕ) :
    polyL1Norm (p ^ l) ≤ polyL1Norm p ^ l := by
  induction l with
  | zero =>
      have h1 : (1 : ℂ[X]).support = {0} := by
        simpa using support_C (one_ne_zero : (1 : ℂ) ≠ 0)
      simp [polyL1Norm, h1]
  | succ l ih =>
      rw [pow_succ, pow_succ]
      exact (polyL1Norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (polyL1Norm_nonneg p))

private lemma deg_one_limit (a : ℂ) :
    Tendsto (fun m : ℕ ↦ ((X + C a : ℂ[X]) ^ m).factorialMomentFunctional / (m ! : ℂ))
      atTop (𝓝 (Complex.exp a)) := by
  have hpow : ∀ m : ℕ,
      ((X + C a : ℂ[X]) ^ m).factorialMomentFunctional / (m ! : ℂ) =
        ∑ j ∈ Finset.range (m + 1), a ^ j / (j ! : ℂ) := by
    intro m
    have hadd : (X + C a : ℂ[X]) ^ m =
        ∑ j ∈ Finset.range (m + 1), C (a ^ j * (m.choose j : ℂ)) * X ^ (m - j) := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← C_pow, map_mul, map_natCast]
      ring
    rw [hadd, map_sum]
    have hsum : (∑ j ∈ Finset.range (m + 1),
        (C (a ^ j * (m.choose j : ℂ)) * X ^ (m - j)).factorialMomentFunctional) =
        (m ! : ℂ) * ∑ j ∈ Finset.range (m + 1), a ^ j / (j ! : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [factorialMomentFunctional_C_mul, factorialMomentFunctional_X_pow]
      have hfac : (m.choose j : ℂ) * (j ! : ℂ) * ((m - j)! : ℂ) = (m ! : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjm
      have hj0 : (j ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      calc
        a ^ j * (m.choose j : ℂ) * ((m - j)! : ℂ)
            = a ^ j * ((m.choose j : ℂ) * (j ! : ℂ) * ((m - j)! : ℂ)) / (j ! : ℂ) := by
              field_simp [hj0]
        _ = (m ! : ℂ) * (a ^ j / (j ! : ℂ)) := by rw [hfac]; ring
    have hm0 : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [hsum, mul_div_cancel_left₀ _ hm0]
  simp_rw [hpow]
  rw [Complex.exp_eq_exp_ℂ]
  exact ((NormedSpace.expSeries_div_hasSum_exp a).tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)

private noncomputable def descRatio (d m j : ℕ) : ℝ :=
  (m.descFactorial j : ℝ) / ((d * m).descFactorial j : ℝ)

private lemma descRatio_nonneg (d m j : ℕ) : 0 ≤ descRatio d m j := by
  unfold descRatio
  positivity

private lemma descRatio_le_one {d : ℕ} (hd : 1 ≤ d) (m j : ℕ) :
    descRatio d m j ≤ 1 := by
  unfold descRatio
  have hle : m.descFactorial j ≤ (d * m).descFactorial j :=
    Nat.descFactorial_le j (Nat.le_mul_of_pos_left m hd)
  by_cases h0 : ((d * m).descFactorial j : ℝ) = 0
  · simp [h0]
  · exact (div_le_one (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h0))).mpr
      (Nat.cast_le.mpr hle)

private lemma tendsto_descRatio {d : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    Tendsto (fun m : ℕ ↦ descRatio d m j) atTop (𝓝 ((d : ℝ)⁻¹ ^ j)) := by
  induction j with
  | zero =>
      simp [descRatio]
  | succ j ih =>
      have hfac : (fun m : ℕ ↦ descRatio d m (j + 1)) =ᶠ[atTop]
          fun m ↦ ((m - j : ℝ) / (d * m - j : ℝ)) * descRatio d m j := by
        filter_upwards [eventually_ge_atTop (j + 1)] with m hm
        unfold descRatio
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
        have hmj : j ≤ m := Nat.le_of_succ_le hm
        have hdmj : j ≤ d * m := hmj.trans (Nat.le_mul_of_pos_left m hd)
        push_cast [Nat.cast_sub hmj, Nat.cast_sub hdmj]
        rw [div_mul_div_comm]
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hstep : Tendsto (fun m : ℕ ↦ (m - j : ℝ) / (d * m - j : ℝ)) atTop (𝓝 (d : ℝ)⁻¹) := by
        have hrew : (fun m : ℕ ↦ (m - j : ℝ) / (d * m - j : ℝ)) =ᶠ[atTop]
            fun m ↦ (1 - (j : ℝ) / m) / ((d : ℝ) - (j : ℝ) / m) := by
          filter_upwards [eventually_ge_atTop 1] with m hm
          have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hm0]
        refine Tendsto.congr' hrew.symm ?_
        have hj0 : Tendsto (fun m : ℕ ↦ (j : ℝ) / m) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have hquot :
            Tendsto (fun m : ℕ ↦ (1 - (j : ℝ) / m) / ((d : ℝ) - (j : ℝ) / m)) atTop
              (𝓝 ((1 - (0 : ℝ)) / ((d : ℝ) - 0))) :=
          ((tendsto_const_nhds.sub hj0).div (tendsto_const_nhds.sub hj0) (by simpa using hd0))
        simpa [one_div] using hquot
      have hmul := hstep.mul ih
      rw [← pow_succ'] at hmul
      exact Tendsto.congr' hfac.symm hmul

private lemma main_piece_limit {d : ℕ} (hd : 1 ≤ d) (a : ℂ) :
    Tendsto (fun m : ℕ ↦
        ((X ^ (d - 1) * (X + C a) : ℂ[X]) ^ m).factorialMomentFunctional / ((d * m)! : ℂ))
      atTop (𝓝 (Complex.exp (a / (d : ℂ)))) := by
  let T : ℕ → ℕ → ℂ := fun m j ↦
    if j ≤ m then (descRatio d m j : ℂ) * (a ^ j / (j ! : ℂ)) else 0
  have hsum : ∀ m : ℕ,
      ((X ^ (d - 1) * (X + C a) : ℂ[X]) ^ m).factorialMomentFunctional / ((d * m)! : ℂ) =
        ∑' j : ℕ, T m j := by
    intro m
    have hpow : (X ^ (d - 1) * (X + C a) : ℂ[X]) ^ m =
        ∑ j ∈ Finset.range (m + 1), C (a ^ j * (m.choose j : ℂ)) * X ^ (d * m - j) := by
      rw [mul_pow, ← pow_mul, add_comm X (C a), add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hexp : (d - 1) * m + (m - j) = d * m - j := by
        calc
          (d - 1) * m + (m - j) = ((d - 1) * m + m) - j := (Nat.add_sub_assoc hjm _).symm
          _ = d * m - j := by rw [← add_one_mul, Nat.sub_add_cancel hd]
      calc
        X ^ ((d - 1) * m) * (C a ^ j * X ^ (m - j) * ↑(m.choose j))
            = (C (a ^ j) * C (m.choose j : ℂ)) * (X ^ ((d - 1) * m) * X ^ (m - j)) := by
              rw [← C_pow, ← map_natCast C]; ring
        _ = C (a ^ j * (m.choose j : ℂ)) * X ^ (d * m - j) := by
              rw [← C_mul, ← pow_add, hexp]
    rw [hpow, map_sum, tsum_eq_sum (s := Finset.range (m + 1))
      (fun j hj ↦ by
        have hnot : ¬ j ≤ m := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hj
        simp [T, hnot])]
    have hterm : ∑ j ∈ Finset.range (m + 1),
        (C (a ^ j * (m.choose j : ℂ)) * X ^ (d * m - j)).factorialMomentFunctional =
        ((d * m)! : ℂ) * ∑ j ∈ Finset.range (m + 1), T m j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjdm : j ≤ d * m := hjm.trans (Nat.le_mul_of_pos_left m hd)
      have hm_desc : (m.descFactorial j : ℂ) = (j ! : ℂ) * (m.choose j : ℂ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose m j
      have hdm_fac : ((d * m - j)! : ℂ) * ((d * m).descFactorial j : ℂ) = ((d * m)! : ℂ) := by
        exact_mod_cast Nat.factorial_mul_descFactorial hjdm
      have hdesc_pos : (0 : ℕ) < (d * m).descFactorial j :=
        Nat.descFactorial_pos.mpr hjdm
      have hdesc0 : ((d * m).descFactorial j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdesc_pos.ne'
      have hj0 : (j ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      simp only [T, hjm, ↓reduceIte, descRatio, Complex.ofReal_div, Complex.ofReal_natCast]
      rw [factorialMomentFunctional_C_mul, factorialMomentFunctional_X_pow]
      calc
        a ^ j * (m.choose j : ℂ) * ((d * m - j)! : ℂ)
            = (a ^ j / (j ! : ℂ)) * ((j ! : ℂ) * (m.choose j : ℂ)) * ((d * m - j)! : ℂ) := by
              field_simp [hj0]
        _ = (a ^ j / (j ! : ℂ)) * (m.descFactorial j : ℂ) * ((d * m - j)! : ℂ) := by rw [hm_desc]
        _ = ((d * m)! : ℂ) * (((m.descFactorial j : ℂ) / ((d * m).descFactorial j : ℂ)) *
              (a ^ j / (j ! : ℂ))) := by
              rw [← hdm_fac]; field_simp [hdesc0]
    have hdm0 : ((d * m)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hterm, mul_div_cancel_left₀ _ hdm0]
  have htannery : Tendsto (fun m : ℕ ↦ ∑' j : ℕ, T m j) atTop
      (𝓝 (∑' j : ℕ, ((d : ℂ)⁻¹ ^ j) * (a ^ j / (j ! : ℂ)))) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun j : ℕ ↦ ‖a‖ ^ j / (j ! : ℝ))
      (Real.summable_pow_div_factorial ‖a‖) (fun j ↦ ?_) ?_
    · have hlim : Tendsto (fun m : ℕ ↦ (descRatio d m j : ℂ) * (a ^ j / (j ! : ℂ))) atTop
          (𝓝 (((((d : ℝ)⁻¹ ^ j : ℝ) : ℂ)) * (a ^ j / (j ! : ℂ)))) :=
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_descRatio hd j)).mul tendsto_const_nhds)
      have hev : (fun m : ℕ ↦ T m j) =ᶠ[atTop]
          fun m ↦ (descRatio d m j : ℂ) * (a ^ j / (j ! : ℂ)) := by
        filter_upwards [eventually_ge_atTop j] with m hm
        simp [T, hm]
      simpa using hlim.congr' hev.symm
    · filter_upwards with m
      intro j
      dsimp only [T]
      split_ifs with hjm
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (descRatio_nonneg d m j),
          norm_div, norm_pow, Complex.norm_natCast]
        exact mul_le_of_le_one_left (by positivity) (descRatio_le_one hd m j)
      · rw [norm_zero]
        positivity
  have hexp : (∑' j : ℕ, ((d : ℂ)⁻¹ ^ j) * (a ^ j / (j ! : ℂ))) = Complex.exp (a / (d : ℂ)) := by
    have hrew : (fun j : ℕ ↦ ((d : ℂ)⁻¹ ^ j) * (a ^ j / (j ! : ℂ))) =
        fun j : ℕ ↦ (a / (d : ℂ)) ^ j / (j ! : ℂ) := by
      ext j
      rw [div_pow, inv_eq_one_div, div_pow]
      ring
    rw [hrew, Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (a / (d : ℂ))).tsum_eq
  rw [hexp] at htannery
  exact htannery.congr fun m ↦ (hsum m).symm

private lemma nat_remainder_descFactorial_bound {d m l : ℕ} (hd : 2 ≤ d)
    (hl1 : 1 ≤ l) (hlm : l ≤ m) :
    m * 2 ^ l * m.descFactorial l ≤ (d * m).descFactorial (2 * l) := by
  have h1 : m * 2 ^ l * m.descFactorial l ≤ (2 * m).descFactorial (2 * l) := by
    induction l with
    | zero => omega
    | succ l ih =>
        rcases eq_or_ne l 0 with rfl | hl0
        · simp only [zero_add, pow_one, mul_one, Nat.descFactorial_succ, Nat.descFactorial_zero,
            Nat.sub_zero]
          have hm1 : 1 ≤ m := by omega
          have h2m1 : m ≤ 2 * m - 1 := by omega
          nlinarith
        · have hl1' : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl0
          have hlm' : l ≤ m := Nat.le_of_succ_le hlm
          have ih' := ih hl1' hlm'
          have hml : 1 ≤ m - l := by omega
          have hstep : m * 2 ^ (l + 1) * m.descFactorial (l + 1) =
              (m * 2 ^ l * m.descFactorial l) * (2 * (m - l)) := by
            rw [pow_succ, Nat.descFactorial_succ]
            ring
          have hrhs : (2 * m).descFactorial (2 * (l + 1)) =
              (2 * m).descFactorial (2 * l) * (2 * (m - l)) * (2 * (m - l) - 1) := by
            have heq : 2 * (l + 1) = (2 * l + 1) + 1 := by omega
            rw [heq, Nat.descFactorial_succ, Nat.descFactorial_succ]
            have h1' : 2 * m - 2 * l = 2 * (m - l) := by omega
            have h2' : 2 * m - (2 * l + 1) = 2 * (m - l) - 1 := by omega
            rw [h1', h2']
            ring
          rw [hstep, hrhs]
          have hmul1 : (m * 2 ^ l * m.descFactorial l) * (2 * (m - l)) ≤
              (2 * m).descFactorial (2 * l) * (2 * (m - l)) :=
            Nat.mul_le_mul_right _ ih'
          have hmul2 : (2 * m).descFactorial (2 * l) * (2 * (m - l)) ≤
              (2 * m).descFactorial (2 * l) * (2 * (m - l)) * (2 * (m - l) - 1) :=
            Nat.le_mul_of_pos_right _ (by omega)
          exact hmul1.trans hmul2
  exact h1.trans (Nat.descFactorial_le (2 * l) (Nat.mul_le_mul_right m hd))

private lemma choose_mul_factorial_sub_two_le {d m l : ℕ} (hd : 2 ≤ d)
    (hl1 : 1 ≤ l) (hlm : l ≤ m) :
    (m.choose l : ℝ) * ((d * m - 2 * l)! : ℝ) / ((d * m)! : ℝ) ≤
      1 / ((m : ℝ) * 2 ^ l * (l ! : ℝ)) := by
  have h2lm : 2 * l ≤ d * m := by
    have : 2 * l ≤ 2 * m := by omega
    exact this.trans (Nat.mul_le_mul_right m hd)
  have hnat : m.choose l * (d * m - 2 * l)! * (m * 2 ^ l * l !) ≤ (d * m)! := by
    calc
      m.choose l * (d * m - 2 * l)! * (m * 2 ^ l * l !)
          = (m * 2 ^ l * m.descFactorial l) * (d * m - 2 * l)! := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
      _ ≤ (d * m).descFactorial (2 * l) * (d * m - 2 * l)! :=
            Nat.mul_le_mul_right _ (nat_remainder_descFactorial_bound hd hl1 hlm)
      _ = (d * m)! := by
            rw [Nat.mul_comm, Nat.factorial_mul_descFactorial h2lm]
  have hden1 : (0 : ℝ) < ((d * m)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hden2 : (0 : ℝ) < (m : ℝ) * 2 ^ l * (l ! : ℝ) := by
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    positivity
  rw [div_le_div_iff₀ hden1 hden2, one_mul]
  exact_mod_cast hnat

private lemma inner_remainder_sum_bound {d m l : ℕ} (hd : 2 ≤ d) (hlm : l ≤ m) (a : ℂ) :
    ∑ j ∈ Finset.range (m - l + 1),
      ((m - l).choose j : ℝ) * ‖a‖ ^ j * ((d * m - 2 * l - j)! : ℝ) / ((d * m - 2 * l)! : ℝ) ≤
        Real.exp ‖a‖ := by
  have hterm : ∀ j ∈ Finset.range (m - l + 1),
      ((m - l).choose j : ℝ) * ‖a‖ ^ j * ((d * m - 2 * l - j)! : ℝ) / ((d * m - 2 * l)! : ℝ) ≤
        ‖a‖ ^ j / (j ! : ℝ) := by
    intro j hj
    have hjml : j ≤ m - l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hmldm : m - l ≤ d * m - 2 * l := by
      have : 2 * m ≤ d * m := Nat.mul_le_mul_right m hd
      omega
    have hjdm : j ≤ d * m - 2 * l := hjml.trans hmldm
    have hnat : (m - l).choose j * j ! * (d * m - 2 * l - j)! ≤ (d * m - 2 * l)! := by
      calc
        (m - l).choose j * j ! * (d * m - 2 * l - j)!
            = (m - l).descFactorial j * (d * m - 2 * l - j)! := by
              rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
        _ ≤ (d * m - 2 * l).descFactorial j * (d * m - 2 * l - j)! :=
              Nat.mul_le_mul_right _ (Nat.descFactorial_le j hmldm)
        _ = (d * m - 2 * l)! := by
              rw [Nat.mul_comm, Nat.factorial_mul_descFactorial hjdm]
    have hden1 : (0 : ℝ) < ((d * m - 2 * l)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hden2 : (0 : ℝ) < (j ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
    rw [div_le_div_iff₀ hden1 hden2]
    have hreal : ((m - l).choose j : ℝ) * ((d * m - 2 * l - j)! : ℝ) * (j ! : ℝ) ≤
        ((d * m - 2 * l)! : ℝ) := by
      have : (m - l).choose j * (d * m - 2 * l - j)! * j ! ≤ (d * m - 2 * l)! := by
        simpa [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using hnat
      exact_mod_cast this
    calc
      ((m - l).choose j : ℝ) * ‖a‖ ^ j * ((d * m - 2 * l - j)! : ℝ) * (j ! : ℝ)
          = ‖a‖ ^ j * (((m - l).choose j : ℝ) * ((d * m - 2 * l - j)! : ℝ) * (j ! : ℝ)) := by
            ring
      _ ≤ ‖a‖ ^ j * ((d * m - 2 * l)! : ℝ) :=
            mul_le_mul_of_nonneg_left hreal (pow_nonneg (norm_nonneg a) j)
  refine (Finset.sum_le_sum hterm).trans ?_
  have hsum_le :
      ∑ j ∈ Finset.range (m - l + 1), ‖a‖ ^ j / (j ! : ℝ) ≤
        ∑' j : ℕ, ‖a‖ ^ j / (j ! : ℝ) :=
    (Real.summable_pow_div_factorial ‖a‖).sum_le_tsum (Finset.range (m - l + 1))
      fun _ _ ↦ by positivity
  refine hsum_le.trans_eq ?_
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq

private lemma factorialMomentFunctional_norm_le_of_natDegree_le (q : ℂ[X]) {N : ℕ}
    (hq : q.natDegree ≤ N) :
    ‖q.factorialMomentFunctional‖ ≤ polyL1Norm q * (N ! : ℝ) := by
  rw [factorialMomentFunctional_def]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ k ∈ q.support, ‖q.coeff k * (k ! : ℂ)‖
        = ∑ k ∈ q.support, ‖q.coeff k‖ * (k ! : ℝ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [norm_mul, Complex.norm_natCast]
    _ ≤ ∑ k ∈ q.support, ‖q.coeff k‖ * (N ! : ℝ) := by
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact_mod_cast Nat.factorial_le
            ((le_natDegree_of_ne_zero (mem_support_iff.mp hk)).trans hq)
    _ = polyL1Norm q * (N ! : ℝ) := (Finset.sum_mul _ _ _).symm

private lemma remainder_term_norm_le {d m l : ℕ} (hd : 2 ≤ d) (hl1 : 1 ≤ l) (hlm : l ≤ m)
    (a : ℂ) {R : ℂ[X]} (hR : R.natDegree ≤ d - 2) :
    ‖(((X ^ (d - 1) * (X + C a) : ℂ[X]) ^ (m - l) * R ^ l *
        (m.choose l : ℂ[X])).factorialMomentFunctional)‖ ≤
      ((polyL1Norm R / 2) ^ l / (l ! : ℝ)) * (Real.exp ‖a‖ * ((d * m)! : ℝ) / m) := by
  let Q : ℂ[X] := X ^ (d - 1) * (X + C a)
  have hQpow : Q ^ (m - l) =
      ∑ j ∈ Finset.range (m - l + 1),
        C (a ^ j * ((m - l).choose j : ℂ)) * X ^ (d * (m - l) - j) := by
    dsimp [Q]
    rw [mul_pow, ← pow_mul, add_comm X (C a), add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjml : j ≤ m - l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hexp : (d - 1) * (m - l) + (m - l - j) = d * (m - l) - j := by
      calc
        (d - 1) * (m - l) + (m - l - j)
            = ((d - 1) * (m - l) + (m - l)) - j := (Nat.add_sub_assoc hjml _).symm
        _ = d * (m - l) - j := by
            rw [← add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ d)]
    calc
      X ^ ((d - 1) * (m - l)) * (C a ^ j * X ^ (m - l - j) * ↑((m - l).choose j))
          = (C (a ^ j) * C ((m - l).choose j : ℂ)) *
              (X ^ ((d - 1) * (m - l)) * X ^ (m - l - j)) := by
            rw [← C_pow, ← map_natCast C]; ring
      _ = C (a ^ j * ((m - l).choose j : ℂ)) * X ^ (d * (m - l) - j) := by
            rw [← C_mul, ← pow_add, hexp]
  have hcoeff : ((m.choose l : ℂ[X])) = C (m.choose l : ℂ) := (map_natCast C _).symm
  rw [hcoeff, hQpow, Finset.sum_mul, Finset.sum_mul, map_sum]
  refine (norm_sum_le _ _).trans ?_
  have hdegRl : (R ^ l).natDegree ≤ (d - 2) * l :=
    (natDegree_pow_le).trans (Nat.mul_le_mul_left l hR |>.trans_eq (Nat.mul_comm l _))
  have hsub : ∀ j ∈ Finset.range (m - l + 1),
      ‖((C (a ^ j * ((m - l).choose j : ℂ)) * X ^ (d * (m - l) - j) * R ^ l *
          C (m.choose l : ℂ)).factorialMomentFunctional)‖ ≤
        (m.choose l : ℝ) * (polyL1Norm R ^ l) * ((m - l).choose j : ℝ) * ‖a‖ ^ j *
          ((d * m - 2 * l - j)! : ℝ) := by
    intro j hj
    have hjml : j ≤ m - l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    let piece : ℂ[X] := X ^ (d * (m - l) - j) * R ^ l
    have hrew : C (a ^ j * ((m - l).choose j : ℂ)) * X ^ (d * (m - l) - j) * R ^ l *
        C (m.choose l : ℂ) =
        C ((m.choose l : ℂ) * a ^ j * ((m - l).choose j : ℂ)) * piece := by
      dsimp [piece]
      simp only [map_mul]
      ring
    rw [hrew, factorialMomentFunctional_C_mul, norm_mul, norm_mul, norm_mul,
      Complex.norm_natCast, norm_pow, Complex.norm_natCast]
    have hdeg_piece : piece.natDegree ≤ d * m - 2 * l - j := by
      refine natDegree_mul_le.trans ?_
      have h1 : (X ^ (d * (m - l) - j) : ℂ[X]).natDegree ≤ d * (m - l) - j := natDegree_X_pow_le _
      have h2 : d * (m - l) - j + (d - 2) * l ≤ d * m - 2 * l - j := by
        have hdm1 : d * (m - l) = d * m - d * l := Nat.mul_sub_left_distrib d m l
        have hdl2 : 2 * l ≤ d * l := Nat.mul_le_mul_right l hd
        have hdlm : d * l ≤ d * m := Nat.mul_le_mul_left d hlm
        have hjm' : j ≤ d * (m - l) := hjml.trans (Nat.le_mul_of_pos_left _ (by omega))
        have hadd : (d - 2) * l = d * l - 2 * l := Nat.mul_sub_right_distrib d 2 l
        omega
      exact (Nat.add_le_add h1 hdegRl).trans h2
    have hfac_piece := factorialMomentFunctional_norm_le_of_natDegree_le piece hdeg_piece
    have hnorm_piece : polyL1Norm piece ≤ polyL1Norm R ^ l := by
      have hXnorm : polyL1Norm (X ^ (d * (m - l) - j) : ℂ[X]) ≤ 1 := by
        simp [polyL1Norm, X_pow_eq_monomial]
      calc
        polyL1Norm piece ≤ polyL1Norm (X ^ (d * (m - l) - j) : ℂ[X]) * polyL1Norm (R ^ l) :=
          polyL1Norm_mul_le _ _
        _ ≤ 1 * polyL1Norm R ^ l :=
          mul_le_mul hXnorm (polyL1Norm_pow_le R l) (polyL1Norm_nonneg _) zero_le_one
        _ = polyL1Norm R ^ l := one_mul _
    have hpiece_le := hfac_piece.trans (mul_le_mul_of_nonneg_right hnorm_piece (Nat.cast_nonneg _))
    refine (mul_le_mul_of_nonneg_left hpiece_le (by positivity)).trans_eq ?_
    ring
  calc
    ∑ j ∈ Finset.range (m - l + 1),
        ‖((C (a ^ j * ((m - l).choose j : ℂ)) * X ^ (d * (m - l) - j) * R ^ l *
            C (m.choose l : ℂ)).factorialMomentFunctional)‖
        ≤ ∑ j ∈ Finset.range (m - l + 1),
            (m.choose l : ℝ) * polyL1Norm R ^ l * ((m - l).choose j : ℝ) * ‖a‖ ^ j *
              ((d * m - 2 * l - j)! : ℝ) := Finset.sum_le_sum hsub
    _ = ((m.choose l : ℝ) * ((d * m - 2 * l)! : ℝ)) * polyL1Norm R ^ l *
          ∑ j ∈ Finset.range (m - l + 1),
            ((m - l).choose j : ℝ) * ‖a‖ ^ j * ((d * m - 2 * l - j)! : ℝ) /
              ((d * m - 2 * l)! : ℝ) := by
          have hdm2l0 : ((d * m - 2 * l)! : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          field_simp [hdm2l0]
    _ ≤ ((m.choose l : ℝ) * ((d * m - 2 * l)! : ℝ)) * polyL1Norm R ^ l * Real.exp ‖a‖ := by
          refine mul_le_mul_of_nonneg_left (inner_remainder_sum_bound hd hlm a) ?_
          have := polyL1Norm_nonneg R
          positivity
    _ ≤ (1 / ((m : ℝ) * 2 ^ l * (l ! : ℝ)) * ((d * m)! : ℝ)) * polyL1Norm R ^ l * Real.exp ‖a‖ := by
          have hchoose := choose_mul_factorial_sub_two_le hd hl1 hlm
          have hchoose' : (m.choose l : ℝ) * ((d * m - 2 * l)! : ℝ) ≤
              1 / ((m : ℝ) * 2 ^ l * (l ! : ℝ)) * ((d * m)! : ℝ) :=
            (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))).mp hchoose
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hchoose' (pow_nonneg (polyL1Norm_nonneg R) l))
            (Real.exp_pos _).le
    _ = ((polyL1Norm R / 2) ^ l / (l ! : ℝ)) * (Real.exp ‖a‖ * ((d * m)! : ℝ) / m) := by
          rw [div_pow]; ring

private lemma remainder_piece_tendsto_zero {d : ℕ} (hd : 2 ≤ d) (a : ℂ) {R : ℂ[X]}
    (hR : R.natDegree ≤ d - 2) :
    Tendsto (fun m : ℕ ↦
        (((X ^ (d - 1) * (X + C a) : ℂ[X]) + R) ^ m -
            (X ^ (d - 1) * (X + C a) : ℂ[X]) ^ m).factorialMomentFunctional /
          ((d * m)! : ℂ))
      atTop (𝓝 0) := by
  let Q : ℂ[X] := X ^ (d - 1) * (X + C a)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbound : ∀ m : ℕ, 1 ≤ m →
      ‖((Q + R) ^ m - Q ^ m).factorialMomentFunctional / ((d * m)! : ℂ)‖ ≤
        Real.exp (‖a‖ + polyL1Norm R / 2) / (m : ℝ) := by
    intro m hm
    have hpow : (Q + R) ^ m - Q ^ m =
        ∑ l ∈ Finset.range m, Q ^ (m - (l + 1)) * R ^ (l + 1) * (m.choose (l + 1) : ℂ[X]) := by
      rw [add_comm Q R, add_pow, Finset.sum_range_succ']
      simp only [pow_zero, Nat.sub_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
        add_sub_cancel_right]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hpow, map_sum, norm_div, Complex.norm_natCast]
    have hterm : ∑ l ∈ Finset.range m,
        ‖(Q ^ (m - (l + 1)) * R ^ (l + 1) * (m.choose (l + 1) : ℂ[X])).factorialMomentFunctional‖ ≤
        ∑ l ∈ Finset.range m,
          ((polyL1Norm R / 2) ^ (l + 1) / ((l + 1)! : ℝ)) *
            (Real.exp ‖a‖ * ((d * m)! : ℝ) / m) := by
      refine Finset.sum_le_sum fun l hl ↦ ?_
      have hlm : l + 1 ≤ m := Finset.mem_range.mp hl
      exact remainder_term_norm_le hd (Nat.succ_pos l) hlm a hR
    have hsum_le :
        ∑ l ∈ Finset.range m, (polyL1Norm R / 2) ^ (l + 1) / ((l + 1)! : ℝ) ≤
          Real.exp (polyL1Norm R / 2) := by
      have htsum : ∑ l ∈ Finset.range m, (polyL1Norm R / 2) ^ (l + 1) / ((l + 1)! : ℝ) ≤
          ∑' k : ℕ, (polyL1Norm R / 2) ^ k / (k ! : ℝ) := by
        have hshift :
            ∑ l ∈ Finset.range m, (polyL1Norm R / 2) ^ (l + 1) / ((l + 1)! : ℝ) ≤
              ∑ k ∈ Finset.range (m + 1), (polyL1Norm R / 2) ^ k / (k ! : ℝ) := by
          rw [Finset.sum_range_succ']
          exact le_add_of_nonneg_right (by positivity)
        refine hshift.trans ((Real.summable_pow_div_factorial _).sum_le_tsum _ fun _ _ ↦ ?_)
        exact div_nonneg (pow_nonneg (div_nonneg (polyL1Norm_nonneg R) zero_le_two) _)
          (Nat.cast_nonneg _)
      refine htsum.trans_eq ?_
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hfac_pos : (0 : ℝ) < ((d * m)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    calc
      ‖∑ l ∈ Finset.range m,
          (Q ^ (m - (l + 1)) * R ^ (l + 1) * (m.choose (l + 1) : ℂ[X])).factorialMomentFunctional‖ /
          ((d * m)! : ℝ)
          ≤ (∑ l ∈ Finset.range m,
              ‖(Q ^ (m - (l + 1)) * R ^ (l + 1) *
                (m.choose (l + 1) : ℂ[X])).factorialMomentFunctional‖) / ((d * m)! : ℝ) :=
            div_le_div_of_nonneg_right (norm_sum_le _ _) hfac_pos.le
      _ ≤ (∑ l ∈ Finset.range m,
              ((polyL1Norm R / 2) ^ (l + 1) / ((l + 1)! : ℝ)) *
                (Real.exp ‖a‖ * ((d * m)! : ℝ) / m)) / ((d * m)! : ℝ) :=
            div_le_div_of_nonneg_right hterm hfac_pos.le
      _ = (∑ l ∈ Finset.range m, (polyL1Norm R / 2) ^ (l + 1) / ((l + 1)! : ℝ)) *
            (Real.exp ‖a‖ / m) := by
            rw [← Finset.sum_mul]
            field_simp [hfac_pos.ne']
      _ ≤ Real.exp (polyL1Norm R / 2) * (Real.exp ‖a‖ / m) :=
            mul_le_mul_of_nonneg_right hsum_le (div_nonneg (Real.exp_pos _).le hm_pos.le)
      _ = Real.exp (‖a‖ + polyL1Norm R / 2) / (m : ℝ) := by
            rw [Real.exp_add, mul_div_assoc', mul_comm (Real.exp (polyL1Norm R / 2))]
  have hzero : Tendsto (fun m : ℕ ↦ Real.exp (‖a‖ + polyL1Norm R / 2) / (m : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact hbound m hm

private lemma monic_splitting (p : ℂ[X]) (hp : p.Monic) (hd : 2 ≤ p.natDegree) :
    let d := p.natDegree
    let a := p.coeff (d - 1)
    let R := ∑ k ∈ Finset.range (d - 1), C (p.coeff k) * X ^ k
    p = X ^ (d - 1) * (X + C a) + R ∧ R.natDegree ≤ d - 2 := by
  intro d a R
  have hQ : X ^ (d - 1) * (X + C a) = X ^ d + C a * X ^ (d - 1) := by
    rw [mul_add, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d), mul_comm (X ^ (d - 1)) (C a)]
  have hR_coeff : ∀ k : ℕ, R.coeff k = if k ∈ Finset.range (d - 1) then p.coeff k else 0 := by
    intro k
    dsimp [R]
    rw [finsetSum_coeff]
    simp_rw [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
  refine ⟨?_, ?_⟩
  · ext k
    rw [coeff_add, hQ, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, hR_coeff]
    rcases lt_trichotomy k (d - 1) with hk_lt | rfl | hk_gt
    · have hk_ne_d : k ≠ d := by omega
      have hk_ne_pred : k ≠ d - 1 := by omega
      have hk_mem : k ∈ Finset.range (d - 1) := Finset.mem_range.mpr hk_lt
      simp [hk_ne_d, hk_ne_pred, hk_mem]
    · have hne_d : d - 1 ≠ d := by omega
      have hnot_mem : ¬ d - 1 ∈ Finset.range (d - 1) := by simp [Finset.mem_range]
      simp [hne_d, hnot_mem, a]
    · have hnot_mem : ¬ k ∈ Finset.range (d - 1) := by
        simp only [Finset.mem_range, not_lt]; omega
      have hne_pred : k ≠ d - 1 := by omega
      rcases lt_trichotomy k d with hk_lt_d | rfl | hk_gt_d
      · omega
      · have hp_lead : p.coeff d = 1 := hp.leadingCoeff
        simp [hp_lead, hne_pred, hnot_mem]
      · have hk_ne_d : k ≠ d := by omega
        have hp_zero : p.coeff k = 0 := coeff_eq_zero_of_natDegree_lt hk_gt_d
        simp [hp_zero, hk_ne_d, hne_pred, hnot_mem]
  · refine natDegree_sum_le_of_forall_le (Finset.range (d - 1)) _ fun k hk ↦ ?_
    have hk_le : k ≤ d - 2 := by
      rw [Finset.mem_range] at hk
      omega
    exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le k).trans hk_le)

/-- **One-variable Factorial Conjecture (van den Essen--Wright--Zhao, 2011).**
If `p : ℂ[X]` satisfies `(p ^ m).factorialMomentFunctional = 0` for every integer `m ≥ 1`,
then `p = 0`. -/
theorem eq_zero_of_forall_factorialMomentFunctional_pow_eq_zero (p : ℂ[X])
    (h : ∀ m : ℕ, 1 ≤ m → (p ^ m).factorialMomentFunctional = 0) : p = 0 := by
  by_contra hp0
  rcases eq_or_ne p.natDegree 0 with hd0 | hdne0
  · obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hd0
    have hc0 : c ≠ 0 := by simpa using hp0
    have h1 := h 1 le_rfl
    rw [pow_one, factorialMomentFunctional_C] at h1
    exact hc0 h1
  · have hd_pos : 1 ≤ p.natDegree := Nat.one_le_iff_ne_zero.mpr hdne0
    let q : ℂ[X] := C (p.leadingCoeff⁻¹) * p
    have hq_monic : q.Monic := by
      dsimp [q]
      rw [Monic, leadingCoeff_C_mul_of_isUnit
        (inv_ne_zero (leadingCoeff_ne_zero.mpr hp0)).isUnit,
        inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hp0)]
    have hq_deg : q.natDegree = p.natDegree := by
      dsimp [q]
      exact natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hp0))
    have hq_pow : ∀ m : ℕ, 1 ≤ m → (q ^ m).factorialMomentFunctional = 0 := fun m hm ↦ by
      dsimp [q]
      rw [mul_pow, ← C_pow, factorialMomentFunctional_C_mul, h m hm, mul_zero]
    rcases eq_or_lt_of_le hd_pos with hd1 | hd2
    · have hq1 : q.natDegree = 1 := hq_deg.trans hd1.symm
      have hq_eq : q = X + C (q.coeff 0) := by
        ext k
        rcases lt_trichotomy k 1 with hk0 | rfl | hk1
        · obtain rfl : k = 0 := by omega
          simp [coeff_X_zero]
        · have h1 : q.coeff 1 = 1 := by
            rw [← hq1]
            exact hq_monic.leadingCoeff
          simp [h1]
        · have hklt : q.natDegree < k := hq1.symm ▸ hk1
          have hk0 : k ≠ 0 := by omega
          simp [coeff_eq_zero_of_natDegree_lt hklt, coeff_X_of_ne_one hk1.ne', coeff_C, hk0]
      have hlim := deg_one_limit (q.coeff 0)
      have hzero : (fun m : ℕ ↦ ((X + C (q.coeff 0) : ℂ[X]) ^ m).factorialMomentFunctional /
          (m ! : ℂ)) =ᶠ[atTop] 0 := by
        filter_upwards [eventually_ge_atTop 1] with m hm
        rw [← hq_eq, hq_pow m hm, zero_div]
        rfl
      have h0lim : Tendsto (fun m : ℕ ↦
          ((X + C (q.coeff 0) : ℂ[X]) ^ m).factorialMomentFunctional / (m ! : ℂ))
          atTop (𝓝 0) := tendsto_const_nhds.congr' hzero.symm
      exact Complex.exp_ne_zero _ (tendsto_nhds_unique hlim h0lim)
    · have hqd : 2 ≤ q.natDegree := by omega
      let d := q.natDegree
      let a := q.coeff (d - 1)
      let R := ∑ k ∈ Finset.range (d - 1), C (q.coeff k) * X ^ k
      let Q : ℂ[X] := X ^ (d - 1) * (X + C a)
      obtain ⟨hq_split, hR_deg⟩ := monic_splitting q hq_monic hqd
      have hmain := main_piece_limit (by omega : 1 ≤ d) a
      have hrem := remainder_piece_tendsto_zero hqd a hR_deg
      have hsub := hmain.add hrem
      have hsimp : (fun m : ℕ ↦
          (Q ^ m).factorialMomentFunctional / ((d * m)! : ℂ) +
            ((Q + R) ^ m - Q ^ m).factorialMomentFunctional / ((d * m)! : ℂ)) =ᶠ[atTop] 0 := by
        filter_upwards [eventually_ge_atTop 1] with m hm
        rw [← add_div, ← map_add, add_sub_cancel, ← hq_split, hq_pow m hm, zero_div]
        rfl
      have h0lim : Tendsto (fun m : ℕ ↦
          (Q ^ m).factorialMomentFunctional / ((d * m)! : ℂ) +
            ((Q + R) ^ m - Q ^ m).factorialMomentFunctional / ((d * m)! : ℂ))
          atTop (𝓝 0) := tendsto_const_nhds.congr' hsimp.symm
      rw [add_zero] at hsub
      exact Complex.exp_ne_zero _ (tendsto_nhds_unique hsub h0lim)

/-- A complex polynomial has vanishing factorial moments on all positive powers `p ^ m` (`m ≥ 1`)
if and only if `p = 0`. -/
theorem forall_factorialMomentFunctional_pow_eq_zero_iff (p : ℂ[X]) :
    (∀ m : ℕ, 1 ≤ m → (p ^ m).factorialMomentFunctional = 0) ↔ p = 0 :=
  ⟨eq_zero_of_forall_factorialMomentFunctional_pow_eq_zero p, by
    rintro rfl m hm
    rw [zero_pow (by omega), map_zero]⟩

/-- One-variable Factorial Conjecture for any semiring `R` admitting an injective ring
homomorphism into `ℂ`. -/
theorem eq_zero_of_forall_factorialMomentFunctional_pow_eq_zero_of_injective
    {R : Type*} [Semiring R] (f : R →+* ℂ) (hf : Function.Injective f) (p : R[X])
    (h : ∀ m : ℕ, 1 ≤ m → (p ^ m).factorialMomentFunctional = 0) : p = 0 := by
  have hpC : p.map f = 0 := by
    refine eq_zero_of_forall_factorialMomentFunctional_pow_eq_zero (p.map f) fun m hm ↦ ?_
    rw [← Polynomial.map_pow, map_factorialMomentFunctional, h m hm, map_zero]
  exact map_injective f hf (hpC.trans (Polynomial.map_zero f).symm)

/-- One-variable Factorial Conjecture over `ℝ[X]`. -/
theorem eq_zero_of_forall_factorialMomentFunctional_pow_eq_zero_real (p : ℝ[X])
    (h : ∀ m : ℕ, 1 ≤ m → (p ^ m).factorialMomentFunctional = 0) : p = 0 :=
  eq_zero_of_forall_factorialMomentFunctional_pow_eq_zero_of_injective
    Complex.ofRealHom Complex.ofReal_injective p h

end FactorialConjecture1D

section Witnesses

open MeasureTheory ProbabilityTheory

/-- Sharpness witness for `m = 1`: `(X - 1 : ℝ[X])` has vanishing first factorial moment. -/
theorem factorialMomentFunctional_X_sub_one_real :
    ((X - 1 : ℝ[X])).factorialMomentFunctional = 0 := by
  rw [map_sub, factorialMomentFunctional_X, factorialMomentFunctional_one, sub_self]

/-- Sharpness witness for `m = 2`: `(X - 1 : ℝ[X]) ^ 2` has nonzero factorial moment `1`, showing
that `m = 1` vanishing alone does not force `p = 0`. -/
theorem factorialMomentFunctional_X_sub_one_sq_real :
    (((X - 1 : ℝ[X]) ^ 2)).factorialMomentFunctional = 1 := by
  have hexp : ((X - 1 : ℝ[X]) ^ 2) = X ^ 2 - 2 * X + 1 := by ring
  rw [hexp, map_add, map_sub, factorialMomentFunctional_X_pow,
    show (2 : ℝ[X]) * X = C 2 * X from rfl, factorialMomentFunctional_C_mul,
    factorialMomentFunctional_X, factorialMomentFunctional_one]
  norm_num [Nat.factorial]

/-- Non-vacuity integral witness: the unit-rate exponential expectation of `t ↦ (t : ℂ)^2 + 1`
equals `3`. -/
theorem integral_expMeasure_one_X_sq_add_one :
    ∫ t : ℝ, ((X ^ 2 + 1 : ℂ[X])).eval (t : ℂ) ∂(expMeasure 1) = 3 := by
  rw [integral_complex_eval_expMeasure_one, map_add, factorialMomentFunctional_X_pow,
    factorialMomentFunctional_one]
  norm_num [Nat.factorial]

end Witnesses

end Polynomial
