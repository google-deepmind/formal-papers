/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.CasoratiWeierstrass
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Complex.FiniteOrder
public import TauCeti.Analysis.Complex.PartialDeriv

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Complex.BorelCaratheodory
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Liouville
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.MvPolynomial.Deriv

/-!
# Multivariate Finite-Order Entire Functions and Zero-Free Hadamard Factorization

This module develops multivariate finite-order entire function theory on complex normed spaces
and `Fin n → ℂ`:

1. **Growth order and transcendental entire functions**:
   `Complex.OrderLEOn`, `Complex.IsFiniteOrderOn`, and `Complex.IsTranscendentalEntireOn`,
   with algebraic closure laws, affine-substitution and partial-derivative stability, line-slice
   reduction to `TauCeti.OrderLE` and `TauCeti.IsFiniteOrder`, polynomial and exponential bounds,
   and `Fin 1` equivalence with `Complex.IsTranscendentalEntire`.
2. **Zero-free Hadamard factorization**:
   `Differentiable.exists_eq_cexp_polynomial_of_ne_zero` in one variable,
   `Differentiable.exists_eq_cexp_of_ne_zero` (global holomorphic logarithms of zero-free entire
   functions via radial path integration), and
   `Differentiable.exists_eq_cexp_mvPolynomial_of_ne_zero` (multivariate zero-free finite-order
   entire functions are exponentials of multivariate polynomials).

## Main declarations

* `Complex.OrderLEOn`, `Complex.orderLEOn_def`, `Complex.orderLEOn_const`,
  `Complex.OrderLEOn.mono`, `Complex.OrderLEOn.add`, `Complex.OrderLEOn.mul`,
  `Complex.OrderLEOn.comp_smul_add`, `Complex.OrderLEOn.line_slice`:
  multivariate growth order bounds.
* `Complex.IsFiniteOrderOn`, `Complex.isFiniteOrderOn_def`, `Complex.isFiniteOrderOn_iff`,
  `Complex.isFiniteOrderOn_const`, `Complex.IsFiniteOrderOn.add`, `Complex.IsFiniteOrderOn.mul`,
  `Complex.IsFiniteOrderOn.comp_add`, `Complex.IsFiniteOrderOn.line_slice`,
  `Complex.isFiniteOrderOn_iff_exists_bound`, `Complex.isFiniteOrderOn_iff_tauCeti`,
  `Complex.mvPolynomial_isFiniteOrderOn`, `Complex.cexp_mvPolynomial_isFiniteOrderOn`,
  `Complex.IsFiniteOrderOn.partialDeriv`, `Complex.IsFiniteOrderOn.iterate_partialDeriv`:
  multivariate finite-order predicate and closure properties.
* `Complex.IsTranscendentalEntireOn`, `Complex.isTranscendentalEntireOn_def`,
  `Complex.isTranscendentalEntireOn_iff`, `Complex.isTranscendentalEntireOn_finOne_iff`,
  `Complex.isTranscendentalEntireOn_comp_add_iff`:
  multivariate transcendental entire functions.
* `Differentiable.exists_eq_cexp_polynomial_of_ne_zero`,
  `Differentiable.exists_eq_cexp_of_ne_zero`,
  `Differentiable.exists_eq_cexp_mvPolynomial_of_ne_zero`,
  `Differentiable.exists_eq_cexp_mvPolynomial_of_mul_eq_one`:
  one- and several-variable zero-free finite-order Hadamard factorization.

## References

* Goutam Haldar, *Characterization of entire solutions of systems of quadratic trinomial
  difference and partial differential difference equations in $\mathbb{C}^n$*, arXiv:2311.00011
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Asymptotics Bornology Filter Function Metric Polynomial Set Topology
open scoped TauCeti

namespace Complex

/-! ### Section 1: Multivariate Growth Order and Transcendental Entire Functions -/

section Order

variable {E : Type*} [NormedAddCommGroup E]

/-- A map `f : E → ℂ` has growth order at most `A : ℝ` if for every `A' > A`,
`f z = O(exp (‖z‖ ^ A'))` along `cobounded E`. -/
def OrderLEOn (f : E → ℂ) (A : ℝ) : Prop :=
  ∀ A' > A, f =O[cobounded E] fun z ↦ Real.exp (‖z‖ ^ A')

/-- Definitional characterization of `Complex.OrderLEOn`. -/
theorem orderLEOn_def (f : E → ℂ) (A : ℝ) :
    OrderLEOn f A ↔ ∀ A' > A, f =O[cobounded E] fun z ↦ Real.exp (‖z‖ ^ A') :=
  Iff.rfl

/-- Constant functions have growth order at most `A` for every `A : ℝ`. -/
@[simp]
theorem orderLEOn_const (c : ℂ) (A : ℝ) : OrderLEOn (fun _ : E ↦ c) A := fun A' _ ↦
  (isBigO_const_one ℝ c _).trans <| isBigO_of_le _ fun z ↦ by
    simpa using Real.one_le_exp (Real.rpow_nonneg (norm_nonneg z) A')

namespace OrderLEOn

variable {f g : E → ℂ} {A B : ℝ}

/-- Monotonicity of `Complex.OrderLEOn` in the growth exponent. -/
theorem mono (hf : OrderLEOn f A) (hAB : A ≤ B) : OrderLEOn f B :=
  fun A' hA' ↦ hf A' (hAB.trans_lt hA')

/-- A sum of two functions of order at most `A` has order at most `A`. -/
theorem add (hf : OrderLEOn f A) (hg : OrderLEOn g A) : OrderLEOn (fun z ↦ f z + g z) A :=
  fun A' hA' ↦ (hf A' hA').add (hg A' hA')

/-- Negation preserves `Complex.OrderLEOn`. -/
theorem neg (hf : OrderLEOn f A) : OrderLEOn (fun z ↦ -f z) A :=
  fun A' hA' ↦ (hf A' hA').neg_left

/-- A difference of two functions of order at most `A` has order at most `A`. -/
theorem sub (hf : OrderLEOn f A) (hg : OrderLEOn g A) : OrderLEOn (fun z ↦ f z - g z) A :=
  fun A' hA' ↦ (hf A' hA').sub (hg A' hA')

/-- A product of two functions of order at most `A` has order at most `A`. -/
theorem mul (hf : OrderLEOn f A) (hg : OrderLEOn g A) : OrderLEOn (fun z ↦ f z * g z) A := by
  intro A' hA'
  have h₁ : A < (A + A') / 2 := by linarith
  have h₂ : (A + A') / 2 < A' := by linarith
  refine ((hf _ h₁).mul (hg _ h₁)).trans <|
    (TauCeti.isBigO_exp_mul_norm_rpow 2 h₂).congr_left fun z ↦ ?_
  rw [← Real.exp_add, two_mul]

/-- Scalar multiplication by a constant preserves `Complex.OrderLEOn`. -/
theorem const_mul (hf : OrderLEOn f A) (c : ℂ) : OrderLEOn (fun z ↦ c * f z) A :=
  (orderLEOn_const c A).mul hf

/-- Integer powers preserve `Complex.OrderLEOn`. -/
theorem pow (hf : OrderLEOn f A) (n : ℕ) : OrderLEOn (fun z ↦ f z ^ n) A := by
  induction n with
  | zero => simp
  | succ n ih => simpa [pow_succ] using ih.mul hf

/-- Finite sums preserve `Complex.OrderLEOn`. -/
theorem sum {ι : Type*} {t : Finset ι} {F : ι → E → ℂ} (h : ∀ i ∈ t, OrderLEOn (F i) A) :
    OrderLEOn (fun z ↦ ∑ i ∈ t, F i z) A :=
  fun A' hA' ↦ (IsBigO.sum fun i hi ↦ h i hi A' hA').congr_left fun z ↦ Finset.sum_apply z t F

/-- Finite products preserve `Complex.OrderLEOn`. -/
theorem prod {ι : Type*} {t : Finset ι} {F : ι → E → ℂ} (h : ∀ i ∈ t, OrderLEOn (F i) A) :
    OrderLEOn (fun z ↦ ∏ i ∈ t, F i z) A := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i t)).mul
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- An affine substitution `z ↦ a • z + c` preserves `Complex.OrderLEOn`. -/
theorem comp_smul_add [NormedSpace ℂ E] (h : OrderLEOn f A) (a : ℂ) (c : E) :
    OrderLEOn (fun z ↦ f (a • z + c)) A := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  intro A' hA'
  have h₁ : A < (A + A') / 2 := by linarith
  have h₂ : (A + A') / 2 < A' := by linarith
  have hsmul : Tendsto (fun z : E ↦ a • z) (cobounded E) (cobounded E) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine ((tendsto_norm_atTop_iff_cobounded.2 tendsto_id).const_mul_atTop
      (norm_pos_iff.mpr ha)).congr fun z ↦ ?_
    simp [norm_smul]
  have ht : Tendsto (fun z : E ↦ a • z + c) (cobounded E) (cobounded E) :=
    (tendsto_add_const_cobounded c).comp hsmul
  refine ((h _ h₁).comp_tendsto ht).trans ?_
  rcases le_or_gt ((A + A') / 2) 0 with h₀ | h₀
  · refine IsBigO.of_bound (Real.exp 1) ?_
    filter_upwards [ht.eventually (eventually_cobounded_le_norm 1)] with z hz
    have h₃ : 1 ≤ Real.exp (‖z‖ ^ A') := Real.one_le_exp (Real.rpow_nonneg (norm_nonneg z) _)
    have h₄ : ‖a • z + c‖ ^ ((A + A') / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hz h₀
    simp only [Function.comp_apply, Real.norm_eq_abs, Real.abs_exp]
    calc Real.exp (‖a • z + c‖ ^ ((A + A') / 2)) ≤ Real.exp 1 := Real.exp_le_exp.2 h₄
      _ ≤ Real.exp 1 * Real.exp (‖z‖ ^ A') := le_mul_of_one_le_right (Real.exp_pos 1).le h₃
  · refine (IsBigO.of_bound 1 ?_).trans
        (TauCeti.isBigO_exp_mul_norm_rpow ((‖a‖ + ‖c‖) ^ ((A + A') / 2)) h₂)
    filter_upwards [eventually_cobounded_le_norm 1] with z hz
    simp only [Function.comp_apply, Real.norm_eq_abs, Real.abs_exp, one_mul, Real.exp_le_exp]
    rw [← Real.mul_rpow (by positivity) (norm_nonneg z)]
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ h₀.le
    calc ‖a • z + c‖ ≤ ‖a‖ * ‖z‖ + ‖c‖ * 1 := by
          rw [mul_one, ← norm_smul]; exact norm_add_le _ _
      _ ≤ ‖a‖ * ‖z‖ + ‖c‖ * ‖z‖ := by gcongr
      _ = (‖a‖ + ‖c‖) * ‖z‖ := by ring

/-- Restriction of a function of order at most `A` to any complex affine line has one-variable
growth order at most `A`. -/
theorem line_slice [NormedSpace ℂ E] (h : OrderLEOn f A) (z₀ v : E) :
    TauCeti.OrderLE (fun t : ℂ ↦ f (z₀ + t • v)) A := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rw [TauCeti.orderLE_def]
  intro A' hA'
  have h₁ : A < (A + A') / 2 := by linarith
  have h₂ : (A + A') / 2 < A' := by linarith
  have htv : Tendsto (fun t : ℂ ↦ t • v) (cobounded ℂ) (cobounded E) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine ((tendsto_norm_atTop_iff_cobounded.2 tendsto_id).atTop_mul_const
      (norm_pos_iff.mpr hv)).congr fun t ↦ ?_
    simp [norm_smul]
  have ht : Tendsto (fun t : ℂ ↦ z₀ + t • v) (cobounded ℂ) (cobounded E) :=
    (tendsto_const_add_cobounded z₀).comp htv
  refine ((h _ h₁).comp_tendsto ht).trans ?_
  rcases le_or_gt ((A + A') / 2) 0 with h₀ | h₀
  · refine IsBigO.of_bound (Real.exp 1) ?_
    filter_upwards [ht.eventually (eventually_cobounded_le_norm 1)] with t ht1
    have h₃ : 1 ≤ Real.exp (‖t‖ ^ A') := Real.one_le_exp (Real.rpow_nonneg (norm_nonneg t) _)
    have h₄ : ‖z₀ + t • v‖ ^ ((A + A') / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 h₀
    simp only [Function.comp_apply, Real.norm_eq_abs, Real.abs_exp]
    calc Real.exp (‖z₀ + t • v‖ ^ ((A + A') / 2)) ≤ Real.exp 1 := Real.exp_le_exp.2 h₄
      _ ≤ Real.exp 1 * Real.exp (‖t‖ ^ A') := le_mul_of_one_le_right (Real.exp_pos 1).le h₃
  · refine (IsBigO.of_bound 1 ?_).trans
        (TauCeti.isBigO_exp_mul_norm_rpow ((‖v‖ + ‖z₀‖) ^ ((A + A') / 2)) h₂)
    filter_upwards [eventually_cobounded_le_norm 1] with t ht1
    simp only [Function.comp_apply, Real.norm_eq_abs, Real.abs_exp, one_mul, Real.exp_le_exp]
    rw [← Real.mul_rpow (by positivity) (norm_nonneg t)]
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ h₀.le
    calc ‖z₀ + t • v‖ ≤ ‖t‖ * ‖v‖ + ‖z₀‖ * 1 := by
          rw [mul_one, ← norm_smul, add_comm]; exact norm_add_le _ _
      _ ≤ ‖t‖ * ‖v‖ + ‖z₀‖ * ‖t‖ := by gcongr
      _ = (‖v‖ + ‖z₀‖) * ‖t‖ := by ring

end OrderLEOn

/-- A map `f : E → ℂ` has finite growth order if `OrderLEOn f A` holds for some `A : ℝ`. -/
def IsFiniteOrderOn (f : E → ℂ) : Prop :=
  ∃ A : ℝ, OrderLEOn f A

/-- Definitional characterization of `Complex.IsFiniteOrderOn`. -/
theorem isFiniteOrderOn_def (f : E → ℂ) :
    IsFiniteOrderOn f ↔ ∃ A : ℝ, OrderLEOn f A :=
  Iff.rfl

/-- Characterization of `Complex.IsFiniteOrderOn` via `Cobounded` big-O bounds. -/
@[grind =]
theorem isFiniteOrderOn_iff {f : E → ℂ} :
    IsFiniteOrderOn f ↔ ∃ A : ℝ, ∀ A' > A, f =O[cobounded E] fun z ↦ Real.exp (‖z‖ ^ A') :=
  Iff.rfl

/-- Constant functions have finite growth order. -/
@[simp]
theorem isFiniteOrderOn_const (c : ℂ) : IsFiniteOrderOn (fun _ : E ↦ c) :=
  ⟨0, orderLEOn_const c 0⟩

namespace IsFiniteOrderOn

variable {f g : E → ℂ}

/-- Any finite-order function admits a nonnegative growth-order bound. -/
theorem exists_nonneg (hf : IsFiniteOrderOn f) : ∃ A : ℝ, 0 ≤ A ∧ OrderLEOn f A := by
  obtain ⟨A, hA⟩ := hf
  exact ⟨max A 0, le_max_right _ _, hA.mono (le_max_left _ _)⟩

/-- Sums of finite-order functions have finite order. -/
theorem add (hf : IsFiniteOrderOn f) (hg : IsFiniteOrderOn g) :
    IsFiniteOrderOn (fun z ↦ f z + g z) := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  exact ⟨max A B, (hA.mono (le_max_left _ _)).add (hB.mono (le_max_right _ _))⟩

/-- Negatives of finite-order functions have finite order. -/
theorem neg (hf : IsFiniteOrderOn f) : IsFiniteOrderOn (fun z ↦ -f z) := by
  obtain ⟨A, hA⟩ := hf
  exact ⟨A, hA.neg⟩

/-- Differences of finite-order functions have finite order. -/
theorem sub (hf : IsFiniteOrderOn f) (hg : IsFiniteOrderOn g) :
    IsFiniteOrderOn (fun z ↦ f z - g z) := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  exact ⟨max A B, (hA.mono (le_max_left _ _)).sub (hB.mono (le_max_right _ _))⟩

/-- Products of finite-order functions have finite order. -/
theorem mul (hf : IsFiniteOrderOn f) (hg : IsFiniteOrderOn g) :
    IsFiniteOrderOn (fun z ↦ f z * g z) := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  exact ⟨max A B, (hA.mono (le_max_left _ _)).mul (hB.mono (le_max_right _ _))⟩

/-- Constant multiples of finite-order functions have finite order. -/
theorem const_mul (hf : IsFiniteOrderOn f) (c : ℂ) : IsFiniteOrderOn (fun z ↦ c * f z) := by
  obtain ⟨A, hA⟩ := hf
  exact ⟨A, hA.const_mul c⟩

/-- Integer powers of finite-order functions have finite order. -/
theorem pow (hf : IsFiniteOrderOn f) (n : ℕ) : IsFiniteOrderOn (fun z ↦ f z ^ n) := by
  obtain ⟨A, hA⟩ := hf
  exact ⟨A, hA.pow n⟩

/-- Affine substitutions preserve finite growth order. -/
theorem comp_smul_add [NormedSpace ℂ E] (hf : IsFiniteOrderOn f) (a : ℂ) (c : E) :
    IsFiniteOrderOn (fun z ↦ f (a • z + c)) := by
  obtain ⟨A, hA⟩ := hf
  exact ⟨A, hA.comp_smul_add a c⟩

/-- Translations preserve finite growth order. -/
theorem comp_add [NormedSpace ℂ E] (hf : IsFiniteOrderOn f) (c : E) :
    IsFiniteOrderOn (fun z ↦ f (z + c)) := by
  simpa using hf.comp_smul_add 1 c

/-- Any complex-affine line slice of a finite-order function has finite one-variable order. -/
theorem line_slice [NormedSpace ℂ E] (hf : IsFiniteOrderOn f) (z₀ v : E) :
    TauCeti.IsFiniteOrder (fun t : ℂ ↦ f (z₀ + t • v)) := by
  obtain ⟨A, hA⟩ := hf
  exact TauCeti.OrderLE.isFiniteOrder (hA.line_slice z₀ v)

end IsFiniteOrderOn

/-- On a proper normed space (in particular `Fin n → ℂ`), a continuous function has finite order
if and only if it satisfies a global exponential-of-power bound `‖f z‖ ≤ C * exp (‖z‖ ^ A)` with
`0 < A` and `0 < C`. -/
theorem isFiniteOrderOn_iff_exists_bound [ProperSpace E] {f : E → ℂ} (hf : Continuous f) :
    IsFiniteOrderOn f ↔ ∃ A : ℝ, 0 < A ∧ ∃ C > 0, ∀ z, ‖f z‖ ≤ C * Real.exp (‖z‖ ^ A) := by
  constructor
  · intro h
    obtain ⟨A₀, hA₀0, hA₀⟩ := h.exists_nonneg
    let B₀ := A₀ + 1
    have hB₀ : A₀ < B₀ := by dsimp [B₀]; linarith
    have hB₀0 : 0 < B₀ := by dsimp [B₀]; linarith
    let g : E → ℝ := fun z ↦ Real.exp (‖z‖ ^ B₀)
    have hg : Continuous g :=
      Real.continuous_exp.comp (continuous_norm.rpow_const fun _ ↦ Or.inr hB₀0.le)
    have hq : Continuous (fun z ↦ ‖f z‖ / g z) :=
      hf.norm.div hg (fun z ↦ Real.exp_ne_zero _)
    have hO : (fun z ↦ ‖f z‖ / g z) =O[cocompact E] (1 : E → ℝ) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact (div_isBoundedUnder_of_isBigO (hA₀ B₀ hB₀).norm_left).isBigO_const one_ne_zero
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
      (hq.isBounded_range_iff_isBigO.mpr hO)
    refine ⟨B₀, hB₀0, max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun z ↦ ?_⟩
    apply (div_le_iff₀ (Real.exp_pos _)).mp
    exact (le_abs_self _).trans ((hC _ (Set.mem_range_self z)).trans (le_max_left _ _))
  · rintro ⟨A, _, C, _, hC⟩
    refine ⟨A, fun B hB ↦ ?_⟩
    have hO : f =O[cobounded E] (fun z ↦ Real.exp (‖z‖ ^ A)) :=
      IsBigO.of_bound C (Filter.Eventually.of_forall fun z ↦ by simpa using hC z)
    exact hO.trans (by simpa using TauCeti.isBigO_exp_mul_norm_rpow (E := E) 1 hB)

/-- On `ℂ`, `Complex.IsFiniteOrderOn` agrees with `TauCeti.IsFiniteOrder`. -/
theorem isFiniteOrderOn_iff_tauCeti (f : ℂ → ℂ) :
    IsFiniteOrderOn f ↔ TauCeti.IsFiniteOrder f := by
  simp only [isFiniteOrderOn_def, TauCeti.isFiniteOrder_def, orderLEOn_def, TauCeti.orderLE_def]

private lemma mvPolynomial_eval_isBigO_norm_pow {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    (fun z : Fin n → ℂ ↦ MvPolynomial.eval z P) =O[cobounded (Fin n → ℂ)]
      fun z ↦ ‖z‖ ^ P.totalDegree := by
  have hfun : (fun z : Fin n → ℂ ↦ MvPolynomial.eval z P) =
      fun z ↦ ∑ d ∈ P.support, P.coeff d * ∏ i ∈ d.support, z i ^ d i :=
    funext fun z ↦ MvPolynomial.eval_eq z P
  rw [hfun]
  have hterm : ∀ d ∈ P.support,
      (fun z : Fin n → ℂ ↦ P.coeff d * ∏ i ∈ d.support, z i ^ d i) =O[cobounded (Fin n → ℂ)]
        fun z ↦ ‖z‖ ^ P.totalDegree := by
    intro d hd
    have hnorm :
        (fun z : Fin n → ℂ ↦ P.coeff d * ∏ i ∈ d.support, z i ^ d i) =O[cobounded (Fin n → ℂ)]
          fun z ↦ ‖z‖ ^ (∑ i ∈ d.support, d i) := by
      refine IsBigO.of_bound ‖P.coeff d‖ ?_
      filter_upwards with z
      calc ‖P.coeff d * ∏ i ∈ d.support, z i ^ d i‖
          = ‖P.coeff d‖ * ∏ i ∈ d.support, ‖z i‖ ^ d i := by
            simp [norm_prod, norm_pow]
        _ ≤ ‖P.coeff d‖ * ∏ i ∈ d.support, ‖z‖ ^ d i := by
            gcongr with i _
            exact norm_le_pi_norm z i
        _ = ‖P.coeff d‖ * ‖z‖ ^ (∑ i ∈ d.support, d i) := by rw [Finset.prod_pow_eq_pow_sum]
        _ = ‖P.coeff d‖ * ‖‖z‖ ^ (∑ i ∈ d.support, d i)‖ := by
            rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) _)]
    refine hnorm.trans ?_
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_cobounded_le_norm 1] with z hz
    have hdeg : ∑ i ∈ d.support, d i ≤ P.totalDegree := by
      simpa [Finsupp.sum] using MvPolynomial.le_totalDegree hd
    simpa [Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) _)] using pow_le_pow_right₀ hz hdeg
  exact (IsBigO.sum hterm).congr_left fun z ↦ Finset.sum_apply z P.support _

/-- Every multivariate polynomial evaluation `z ↦ MvPolynomial.eval z P` has growth order at most
`0` and hence finite order. -/
theorem mvPolynomial_orderLEOn_eval {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    OrderLEOn (fun z ↦ MvPolynomial.eval z P) 0 := fun _ hA' ↦
  (mvPolynomial_eval_isBigO_norm_pow P).trans (TauCeti.isBigO_norm_pow_exp_norm_rpow _ hA')

/-- Every multivariate polynomial evaluation has finite growth order. -/
theorem mvPolynomial_isFiniteOrderOn {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    IsFiniteOrderOn (fun z ↦ MvPolynomial.eval z P) :=
  ⟨0, mvPolynomial_orderLEOn_eval P⟩

/-- Every exponential of a multivariate polynomial `z ↦ Complex.exp (MvPolynomial.eval z P)` has
growth order at most `P.totalDegree`. -/
theorem cexp_mvPolynomial_orderLEOn {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    OrderLEOn (fun z ↦ Complex.exp (MvPolynomial.eval z P)) P.totalDegree := by
  intro A' hA'
  obtain ⟨C, _, hb⟩ := (mvPolynomial_eval_isBigO_norm_pow P).exists_pos
  obtain ⟨L, _, hL⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp hb.bound
  have hlt : (P.totalDegree : ℝ) < A' := by exact_mod_cast hA'
  have hpow : (fun r : ℝ ↦ C * r ^ P.totalDegree) =o[atTop] fun r : ℝ ↦ r ^ A' := by
    apply (Asymptotics.isLittleO_iff_tendsto' _).mpr
    · have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr hlt)).const_mul C
      rw [mul_zero] at ht
      apply ht.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have hrp : r ^ P.totalDegree = r ^ (P.totalDegree : ℝ) := (Real.rpow_natCast r _).symm
      rw [hrp, mul_div_assoc, ← Real.rpow_sub hr]
      ring_nf
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr h0
      exact absurd h0 (Real.rpow_pos_of_pos hr A').ne'
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hpow.bound zero_lt_one)
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_cobounded_le_norm (max (max L M) 1)] with z hz
  have hzL : L ≤ ‖z‖ := ((le_max_left L M).trans (le_max_left _ 1)).trans hz
  have hzM : M ≤ ‖z‖ := ((le_max_right L M).trans (le_max_left _ 1)).trans hz
  have hPz : ‖MvPolynomial.eval z P‖ ≤ C * ‖z‖ ^ P.totalDegree := by
    simpa [Set.mem_ofPred_eq, Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) _)] using hL hzL
  have hre : (MvPolynomial.eval z P).re ≤ ‖z‖ ^ A' := by
    calc (MvPolynomial.eval z P).re ≤ ‖MvPolynomial.eval z P‖ := re_le_norm _
      _ ≤ C * ‖z‖ ^ P.totalDegree := hPz
      _ ≤ ‖C * ‖z‖ ^ P.totalDegree‖ := le_abs_self _
      _ ≤ 1 * ‖‖z‖ ^ A'‖ := hM ‖z‖ hzM
      _ = ‖z‖ ^ A' := by simp [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
  simp only [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, Complex.norm_exp]
  exact Real.exp_le_exp.mpr hre

/-- Every exponential of a multivariate polynomial `z ↦ Complex.exp (MvPolynomial.eval z P)` has
finite growth order. -/
theorem cexp_mvPolynomial_isFiniteOrderOn {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    IsFiniteOrderOn (fun z ↦ Complex.exp (MvPolynomial.eval z P)) :=
  ⟨P.totalDegree, cexp_mvPolynomial_orderLEOn P⟩

/-- Partial differentiation in a coordinate direction preserves finite growth order of entire
functions on `Fin n → ℂ`. -/
theorem IsFiniteOrderOn.partialDeriv {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf_diff : Differentiable ℂ f) (hf_ord : IsFiniteOrderOn f) (i : Fin n) :
    IsFiniteOrderOn (TauCeti.partialDeriv i f) := by
  obtain ⟨A, hA0, C, hC, hbd⟩ :=
    (isFiniteOrderOn_iff_exists_bound hf_diff.continuous).mp hf_ord
  refine (isFiniteOrderOn_iff_exists_bound
    (TauCeti.differentiable_partialDeriv hf_diff i).continuous).mpr ?_
  let R₀ : ℝ := max 1 (2 ^ A)
  refine ⟨A + 1, by positivity, C * Real.exp ((R₀ + 1) ^ A), by positivity, fun z ↦ ?_⟩
  have hline_diff : Differentiable ℂ (fun s : ℂ ↦ f (Function.update z i s)) :=
    hf_diff.comp (differentiable_pi.2 fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj])
  have hderiv : TauCeti.partialDeriv i f z = deriv (fun s : ℂ ↦ f (Function.update z i s)) (z i) :=
    TauCeti.partialDeriv_eq_deriv_update (hf_diff z) i
  have hcirc : ∀ w ∈ sphere (z i) 1,
      ‖f (Function.update z i w)‖ ≤ C * Real.exp ((‖z‖ + 1) ^ A) := by
    intro w hw
    have hwz : ‖w - z i‖ = 1 := by simpa [mem_sphere_iff_norm] using hw
    have hnorm_u : ‖Function.update z i w‖ ≤ ‖z‖ + 1 := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      by_cases hj : j = i
      · subst hj
        calc ‖Function.update z j w j‖ = ‖w‖ := by simp
          _ = ‖(w - z j) + z j‖ := by ring_nf
          _ ≤ ‖w - z j‖ + ‖z j‖ := norm_add_le _ _
          _ ≤ 1 + ‖z‖ := by rw [hwz]; gcongr; exact norm_le_pi_norm z j
          _ = ‖z‖ + 1 := by ring
      · simp only [Function.update_of_ne hj]
        exact (norm_le_pi_norm z j).trans (by linarith)
    calc ‖f (Function.update z i w)‖ ≤ C * Real.exp (‖Function.update z i w‖ ^ A) := hbd _
      _ ≤ C * Real.exp ((‖z‖ + 1) ^ A) := by
          gcongr
  have h_est : ‖TauCeti.partialDeriv i f z‖ ≤ C * Real.exp ((‖z‖ + 1) ^ A) := by
    rw [hderiv, ← iteratedDeriv_one]
    have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1 zero_lt_one
      hline_diff.diffContOnCl hcirc
    simpa using h1
  refine h_est.trans ?_
  by_cases hz : ‖z‖ ≤ R₀
  · have hexp_le : Real.exp ((‖z‖ + 1) ^ A) ≤ Real.exp ((R₀ + 1) ^ A) :=
      Real.exp_le_exp.mpr (Real.rpow_le_rpow (by positivity) (by linarith) hA0.le)
    calc C * Real.exp ((‖z‖ + 1) ^ A) ≤ C * Real.exp ((R₀ + 1) ^ A) := by gcongr
      _ ≤ C * Real.exp ((R₀ + 1) ^ A) * Real.exp (‖z‖ ^ (A + 1)) :=
          le_mul_of_one_le_right (by positivity)
            (Real.one_le_exp (Real.rpow_nonneg (norm_nonneg z) _))
  · push Not at hz
    have hz1 : 1 ≤ ‖z‖ := (le_max_left 1 (2 ^ A)).trans hz.le
    have hz2 : 2 ^ A ≤ ‖z‖ := (le_max_right 1 (2 ^ A)).trans hz.le
    have hpow : (‖z‖ + 1) ^ A ≤ ‖z‖ ^ (A + 1) := by
      calc (‖z‖ + 1) ^ A ≤ (2 * ‖z‖) ^ A :=
            Real.rpow_le_rpow (by positivity) (by linarith) hA0.le
        _ = 2 ^ A * ‖z‖ ^ A := Real.mul_rpow (by norm_num) (norm_nonneg z)
        _ ≤ ‖z‖ * ‖z‖ ^ A := by gcongr
        _ = ‖z‖ ^ (A + 1) := by
            rw [Real.rpow_add (zero_lt_one.trans_le hz1), Real.rpow_one, mul_comm]
    calc C * Real.exp ((‖z‖ + 1) ^ A) ≤ C * Real.exp (‖z‖ ^ (A + 1)) := by gcongr
      _ ≤ C * Real.exp ((R₀ + 1) ^ A) * Real.exp (‖z‖ ^ (A + 1)) := by
          rw [mul_assoc]
          gcongr
          exact le_mul_of_one_le_left (Real.exp_pos _).le
            (Real.one_le_exp (Real.rpow_nonneg (by positivity) _))

/-- Iterated partial differentiation in a coordinate direction preserves finite growth order of
entire functions on `Fin n → ℂ`. -/
theorem IsFiniteOrderOn.iterate_partialDeriv {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf_diff : Differentiable ℂ f) (hf_ord : IsFiniteOrderOn f) (i : Fin n) (k : ℕ) :
    IsFiniteOrderOn ((TauCeti.partialDeriv i)^[k] f) := by
  induction k with
  | zero => exact hf_ord
  | succ k ih =>
    rw [iterate_succ_apply']
    exact ih.partialDeriv (TauCeti.differentiable_iterate_partialDeriv hf_diff i k) i

/-- An entire function `f : (Fin n → ℂ) → ℂ` is transcendental if it does not coincide with the
evaluation of any multivariate polynomial `P : MvPolynomial (Fin n) ℂ`. -/
def IsTranscendentalEntireOn {n : ℕ} (f : (Fin n → ℂ) → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∀ P : MvPolynomial (Fin n) ℂ, f ≠ fun z ↦ MvPolynomial.eval z P

/-- Definitional characterization of `Complex.IsTranscendentalEntireOn`. -/
theorem isTranscendentalEntireOn_def {n : ℕ} (f : (Fin n → ℂ) → ℂ) :
    IsTranscendentalEntireOn f ↔
      Differentiable ℂ f ∧ ∀ P : MvPolynomial (Fin n) ℂ, f ≠ fun z ↦ MvPolynomial.eval z P :=
  Iff.rfl

/-- Simplifier characterization of `Complex.IsTranscendentalEntireOn`. -/
@[simp, grind =]
theorem isTranscendentalEntireOn_iff {n : ℕ} {f : (Fin n → ℂ) → ℂ} :
    IsTranscendentalEntireOn f ↔
      Differentiable ℂ f ∧ ∀ P : MvPolynomial (Fin n) ℂ, f ≠ fun z ↦ MvPolynomial.eval z P :=
  Iff.rfl

/-- A transcendental entire function on `Fin n → ℂ` is complex differentiable everywhere. -/
theorem IsTranscendentalEntireOn.differentiable {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : IsTranscendentalEntireOn f) : Differentiable ℂ f :=
  hf.1

/-- A transcendental entire function on `Fin n → ℂ` does not equal any polynomial evaluation. -/
theorem IsTranscendentalEntireOn.ne_mvPolynomial_eval {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : IsTranscendentalEntireOn f) (P : MvPolynomial (Fin n) ℂ) :
    f ≠ fun z ↦ MvPolynomial.eval z P :=
  hf.2 P

/-- No multivariate polynomial evaluation is transcendental entire. -/
theorem not_isTranscendentalEntireOn_mvPolynomial {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    ¬ IsTranscendentalEntireOn (fun z ↦ MvPolynomial.eval z P) := fun h ↦
  h.ne_mvPolynomial_eval P rfl

/-- For `n = 1`, `Complex.IsTranscendentalEntireOn` corresponds to `Complex.IsTranscendentalEntire`
under `z ↦ fun _ : Fin 1 ↦ z`. -/
theorem isTranscendentalEntireOn_finOne_iff (f : (Fin 1 → ℂ) → ℂ) :
    IsTranscendentalEntireOn f ↔ IsTranscendentalEntire (fun z : ℂ ↦ f (fun _ ↦ z)) := by
  have hconst : ∀ z : Fin 1 → ℂ, (fun _ : Fin 1 ↦ z 0) = z := fun z ↦ funext fun i ↦ by
    fin_cases i; rfl
  have heval₁ : ∀ (p : ℂ[X]) (z : Fin 1 → ℂ),
      MvPolynomial.eval z (p.eval₂ MvPolynomial.C (MvPolynomial.X 0)) = p.eval (z 0) := by
    intro p z
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial k a => simp
  have heval₂ : ∀ (P : MvPolynomial (Fin 1) ℂ) (x : ℂ),
      (MvPolynomial.eval₂ Polynomial.C (fun _ ↦ Polynomial.X) P).eval x =
        MvPolynomial.eval (fun _ : Fin 1 ↦ x) P := by
    intro P x
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  constructor
  · rintro ⟨hd, hne⟩
    refine ⟨hd.comp (differentiable_pi.2 fun _ ↦ differentiable_id), fun p hp ↦ ?_⟩
    refine hne (p.eval₂ MvPolynomial.C (MvPolynomial.X 0)) ?_
    ext z
    have h0 := congrFun hp (z 0)
    rw [hconst z] at h0
    rw [h0, heval₁]
  · rintro ⟨hd, hne⟩
    refine ⟨?_, fun P hP ↦ ?_⟩
    · have hfn : f = fun z : Fin 1 → ℂ ↦ f (fun _ ↦ z 0) := funext fun z ↦ by rw [hconst z]
      rw [hfn]
      exact hd.comp (differentiable_apply 0)
    · refine hne (MvPolynomial.eval₂ Polynomial.C (fun _ ↦ Polynomial.X) P) ?_
      ext x
      have h0 := congrFun hP (fun _ ↦ x)
      rw [h0, heval₂]

/-- Translation preserves `Complex.IsTranscendentalEntireOn`. -/
theorem isTranscendentalEntireOn_comp_add_iff {n : ℕ} (f : (Fin n → ℂ) → ℂ) (c : Fin n → ℂ) :
    IsTranscendentalEntireOn (fun z ↦ f (z + c)) ↔ IsTranscendentalEntireOn f := by
  have shiftPoly (d : Fin n → ℂ) (P : MvPolynomial (Fin n) ℂ) :
      ∃ Q : MvPolynomial (Fin n) ℂ,
        ∀ z : Fin n → ℂ, MvPolynomial.eval z Q = MvPolynomial.eval (z + d) P := by
    refine ⟨MvPolynomial.eval₂ MvPolynomial.C (fun i ↦ MvPolynomial.X i + MvPolynomial.C (d i)) P,
      fun z ↦ ?_⟩
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  constructor
  · rintro ⟨hd, hne⟩
    refine ⟨?_, fun P hP ↦ ?_⟩
    · have hfn : f = fun z ↦ f ((z - c) + c) := funext fun z ↦ by simp
      rw [hfn]
      exact hd.comp (differentiable_id.sub_const c)
    · obtain ⟨Q, hQ⟩ := shiftPoly c P
      refine hne Q ?_
      ext z
      rw [hQ z, congrFun hP (z + c)]
  · rintro ⟨hd, hne⟩
    refine ⟨hd.comp (differentiable_id.add_const c), fun P hP ↦ ?_⟩
    obtain ⟨Q, hQ⟩ := shiftPoly (-c) P
    refine hne Q ?_
    ext z
    rw [hQ z]
    have hz := congrFun hP (z - c)
    simpa [sub_eq_add_neg] using hz

end Order

end Complex

/-! ### Section 2: Zero-Free Hadamard Factorization -/

section HadamardZeroFree

/-- **One-variable zero-free finite-order Hadamard factorization**: an entire function `f : ℂ → ℂ`
with no zeros and finite order is the exponential of a complex polynomial. -/
theorem Differentiable.exists_eq_cexp_polynomial_of_ne_zero {f : ℂ → ℂ}
    (hf_diff : Differentiable ℂ f) (hf_ne : ∀ z : ℂ, f z ≠ 0)
    (hf_ord : TauCeti.IsFiniteOrder f) :
    ∃ P : Polynomial ℂ, ∀ z : ℂ, f z = Complex.exp (P.eval z) := by
  obtain ⟨H, hH_diff, hH_eq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp
    (convex_univ.isSimplyConnected Set.univ_nonempty) isOpen_univ hf_diff.differentiableOn
    (by rintro ⟨z, _, hz⟩; exact hf_ne z hz)
  have hH_univ : Differentiable ℂ H := differentiableOn_univ.mp hH_diff
  have hexp_eq : ∀ z : ℂ, Complex.exp (H z) = f z := fun z ↦ hH_eq (mem_univ z)
  obtain ⟨p, hp0, C, _, hC⟩ := (TauCeti.isFiniteOrder_iff_exists_bound hf_diff.continuous).mp hf_ord
  have hO_exp : (fun z ↦ Complex.exp (H z)) =O[cobounded ℂ] fun z ↦ Real.exp (‖z‖ ^ p) :=
    Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun z ↦ by
      simpa [hexp_eq z] using hC z)
  have hH_O : H =O[cobounded ℂ] fun z ↦ ‖z‖ ^ p :=
    hH_univ.isBigO_of_cexp_isBigO hp0.le hO_exp
  obtain ⟨m, hm⟩ := exists_nat_ge p
  have hH_o : H =o[cobounded ℂ] (· ^ (m + 1)) := by
    have hr_real : (fun r : ℝ ↦ r ^ p) =o[atTop] fun r : ℝ ↦ r ^ (m + 1) := by
      apply (Asymptotics.isLittleO_iff_tendsto' _).mpr
      · have hlt : p < ((m + 1 : ℕ) : ℝ) :=
          lt_of_le_of_lt hm (by exact_mod_cast Nat.lt_succ_self m)
        apply (tendsto_rpow_neg_atTop (sub_pos.mpr hlt)).congr'
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        rw [← Real.rpow_natCast r (m + 1), ← Real.rpow_sub hr]
        ring_nf
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr h0
        exact absurd h0 (pow_ne_zero (m + 1) hr.ne')
    have hpow_norm : (fun z : ℂ ↦ ‖z‖ ^ p) =o[cobounded ℂ] fun z : ℂ ↦ ‖z‖ ^ (m + 1) :=
      hr_real.comp_tendsto (tendsto_norm_atTop_iff_cobounded.2 tendsto_id)
    have hnorm_pow : (fun z : ℂ ↦ ‖z‖ ^ (m + 1)) =O[cobounded ℂ] fun z : ℂ ↦ z ^ (m + 1) :=
      Asymptotics.isBigO_of_le _ fun z ↦ by simp [norm_pow]
    exact hH_O.trans_isLittleO (hpow_norm.trans_isBigO hnorm_pow)
  obtain ⟨P, _, hP⟩ := hH_univ.exists_eq_polynomial_eval_of_isLittleO_pow hH_o
  exact ⟨P, fun z ↦ by rw [← hexp_eq z, hP]⟩

/-- **Global holomorphic logarithm on a finite-dimensional complex normed space**: every zero-free
entire function `f : E → ℂ` admits an entire function `G : E → ℂ` with `f z = exp (G z)`. -/
theorem Differentiable.exists_eq_cexp_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {f : E → ℂ}
    (hf_diff : Differentiable ℂ f) (hf_ne : ∀ z : E, f z ≠ 0) :
    ∃ G : E → ℂ, Differentiable ℂ G ∧ ∀ z : E, f z = Complex.exp (G z) := by
  let L₀ : ℂ := Complex.log (f 0)
  let Φ : E → ℝ → ℂ := fun z t ↦ (fderiv ℂ f ((t : ℂ) • z) z) / f ((t : ℂ) • z)
  let G : E → ℂ := fun z ↦ L₀ + ∫ t in (0 : ℝ)..1, Φ z t
  have hΦ_cont : Continuous (fun p : E × ℝ ↦ Φ p.1 p.2) := by
    have hsmul : Continuous (fun p : E × ℝ ↦ (p.2 : ℂ) • p.1) :=
      (Complex.continuous_ofReal.comp continuous_snd).smul continuous_fst
    have hfderiv_cont : Continuous (fun z : E ↦ fderiv ℂ f z) :=
      (hf_diff.fderiv_of_finiteDimensional).continuous
    exact ((hfderiv_cont.comp hsmul).clm_apply continuous_fst).div
      (hf_diff.continuous.comp hsmul) (fun p ↦ hf_ne _)
  have hG_eq : ∀ z : E, f z = Complex.exp (G z) := by
    intro z
    let u : ℝ → ℂ := fun t ↦ ∫ s in (0 : ℝ)..t, Φ z s
    have hu_cont : Continuous (Φ z) := hΦ_cont.comp (continuous_const.prodMk continuous_id)
    have hu_deriv : ∀ t : ℝ, HasDerivAt u (Φ z t) t := fun t ↦
      intervalIntegral.integral_hasDerivAt_right (hu_cont.intervalIntegrable 0 t)
        (hu_cont.stronglyMeasurableAtFilter _ _) hu_cont.continuousAt
    have hline_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f ((s : ℂ) • z))
        (fderiv ℂ f ((t : ℂ) • z) z) t := fun t ↦ by
      have hsc : HasDerivAt (fun s : ℝ ↦ (s : ℂ) • z) z t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).smul_const z
      exact ((hf_diff ((t : ℂ) • z)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hsc
    have hprod_deriv : ∀ t : ℝ,
        HasDerivAt (fun s : ℝ ↦ f ((s : ℂ) • z) * Complex.exp (-u s)) 0 t := fun t ↦ by
      have hexp := ((hu_deriv t).neg).cexp
      have hmul := (hline_deriv t).mul hexp
      convert hmul using 1
      have hne : f ((t : ℂ) • z) ≠ 0 := hf_ne _
      simp only [Φ]
      field_simp [hne]
      ring
    have hprod_diff : Differentiable ℝ (fun s : ℝ ↦ f ((s : ℂ) • z) * Complex.exp (-u s)) :=
      fun t ↦ (hprod_deriv t).differentiableAt
    have hconst : f ((1 : ℝ) • z) * Complex.exp (-u 1) = f ((0 : ℝ) • z) * Complex.exp (-u 0) :=
      is_const_of_deriv_eq_zero hprod_diff (fun t ↦ (hprod_deriv t).deriv) 1 0
    have h0 : f 0 = Complex.exp L₀ := (Complex.exp_log (hf_ne 0)).symm
    have h1 : f ((1 : ℂ) • z) * Complex.exp (-u 1) = Complex.exp L₀ := by
      simpa [u, h0] using hconst
    rw [one_smul] at h1
    have hinv : f z = Complex.exp L₀ * Complex.exp (u 1) := by
      calc f z = (f z * Complex.exp (-u 1)) * Complex.exp (u 1) := by
            rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
        _ = Complex.exp L₀ * Complex.exp (u 1) := by rw [h1]
    rw [hinv, ← Complex.exp_add]
  have hG_cont : Continuous G :=
    continuous_const.add
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hΦ_cont 0 1)
  refine ⟨G, fun z₀ ↦ ?_, hG_eq⟩
  have hstrip : ∀ᶠ z in 𝓝 z₀, |(G z - G z₀).im| < Real.pi := by
    have hc : ContinuousAt (fun z ↦ |(G z - G z₀).im|) z₀ :=
      (continuous_abs.comp Complex.continuous_im).continuousAt.comp
        (hG_cont.continuousAt.sub continuousAt_const)
    exact hc (Iio_mem_nhds (by simp [Real.pi_pos]))
  have hlocal : G =ᶠ[𝓝 z₀] fun z ↦ G z₀ + Complex.log (f z / f z₀) := by
    filter_upwards [hstrip] with z hz
    have hexp : Complex.exp (G z - G z₀) = f z / f z₀ := by
      rw [Complex.exp_sub, ← hG_eq z, ← hG_eq z₀]
    rw [← hexp, Complex.log_exp (by linarith [abs_lt.mp hz |>.1]) (abs_lt.mp hz).2.le]
    ring
  have hdiv_diff : DifferentiableAt ℂ (fun z : E ↦ f z / f z₀) z₀ := by
    simpa [div_eq_mul_inv] using (hf_diff z₀).mul_const (f z₀)⁻¹
  have hlog_diff : DifferentiableAt ℂ (fun z : E ↦ G z₀ + Complex.log (f z / f z₀)) z₀ :=
    (hdiv_diff.clog (by rw [div_self (hf_ne z₀)]; exact Complex.one_mem_slitPlane)).const_add (G z₀)
  exact hlog_diff.congr_of_eventuallyEq hlocal

private lemma borelCaratheodory_unit_slice {n : ℕ} {G : (Fin n → ℂ) → ℂ}
    (hG_diff : Differentiable ℂ G) {A C : ℝ} (_hA : 0 < A) (hC : 0 < C)
    (hbd : ∀ z, ‖Complex.exp (G z)‖ ≤ C * Real.exp (‖z‖ ^ A)) (z : Fin n → ℂ) :
    ‖G z‖ ≤ 2 * (|Real.log C| + (2 * ‖z‖) ^ A + 1) + 3 * ‖G 0‖ := by
  let h : ℂ → ℂ := fun t ↦ G (t • z)
  have hh_diff : Differentiable ℂ h := hG_diff.comp (differentiable_id.smul_const z)
  let M : ℝ := |Real.log C| + (2 * ‖z‖) ^ A + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hM_bound : Set.MapsTo h (ball 0 2) {w | w.re ≤ M} := by
    intro t ht
    have hcirc : ∀ s ∈ sphere (0 : ℂ) 2, ‖Complex.exp (h s)‖ ≤ C * Real.exp ((2 * ‖z‖) ^ A) := by
      intro s hs
      have hs2 : ‖s‖ = 2 := by simpa [mem_sphere_iff_norm] using hs
      have hsz : ‖s • z‖ = 2 * ‖z‖ := by rw [norm_smul, hs2]
      simpa [h, hsz] using hbd (s • z)
    have hre := hh_diff.re_le_log_of_forall_mem_sphere_norm_cexp_le (by positivity) hcirc ht
    have hlog : Real.log (C * Real.exp ((2 * ‖z‖) ^ A)) = Real.log C + (2 * ‖z‖) ^ A := by
      rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [hlog] at hre
    rw [Set.mem_ofPred_eq]
    have habs := le_abs_self (Real.log C)
    dsimp [M]
    linarith
  have h1ball : (1 : ℂ) ∈ ball 0 2 := by simp
  have hbc := Complex.borelCaratheodory hM hh_diff.differentiableOn hM_bound zero_lt_two h1ball
  have hG1 : h 1 = G z := by simp [h]
  have hG0 : h 0 = G 0 := by simp [h]
  rw [hG1, hG0, norm_one] at hbc
  exact hbc.trans_eq (by dsimp [M]; ring)

private lemma entire_eq_mvPolynomial_of_poly_bound :
    ∀ {n : ℕ} {G : (Fin n → ℂ) → ℂ} {d : ℕ} {K : ℝ},
      Differentiable ℂ G → (∀ z, ‖G z‖ ≤ K * (1 + ‖z‖ ^ d)) →
      ∃ P : MvPolynomial (Fin n) ℂ, ∀ z, G z = MvPolynomial.eval z P
  | 0, G, _, _, _, _ => by
    refine ⟨MvPolynomial.C (G 0), fun z ↦ ?_⟩
    rw [Subsingleton.elim z 0, MvPolynomial.eval_C]
  | n + 1, G, d, K, hG_diff, hbd => by
    have hK0 : 0 ≤ K := by
      have h0 := hbd 0
      have h1 : (0 : ℝ) < 1 + ‖(0 : Fin (n + 1) → ℂ)‖ ^ d := by positivity
      by_contra hlt
      push Not at hlt
      have : K * (1 + ‖(0 : Fin (n + 1) → ℂ)‖ ^ d) < 0 := mul_neg_of_neg_of_pos hlt h1
      linarith [norm_nonneg (G 0)]
    have hcons_diff : ∀ y : Fin n → ℂ,
        Differentiable ℂ (fun x : ℂ ↦ G (Fin.cons x y : Fin (n + 1) → ℂ)) := fun y ↦
      hG_diff.comp
        (differentiable_pi.2 (Fin.cases differentiable_id fun j ↦ differentiable_const (y j)))
    have hiter_eq : ∀ (j : ℕ) (y : Fin n → ℂ) (x : ℂ),
        iteratedDeriv j (fun s : ℂ ↦ G (Fin.cons s y : Fin (n + 1) → ℂ)) x =
          ((TauCeti.partialDeriv 0)^[j] G) (Fin.cons x y : Fin (n + 1) → ℂ) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro y x
        rw [iteratedDeriv_succ, iterate_succ_apply',
          TauCeti.partialDeriv_eq_deriv_update
            (TauCeti.differentiable_iterate_partialDeriv hG_diff 0 j _) 0]
        simp only [Fin.cons_zero]
        congr 1
        ext s
        have hupd : Function.update (Fin.cons x y : Fin (n + 1) → ℂ) 0 s = Fin.cons s y := by
          ext i
          refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp
        rw [hupd, ih y s]
    have hpoly_y : ∀ y : Fin n → ℂ, ∃ p : Polynomial ℂ,
        p.natDegree ≤ d ∧ (fun x : ℂ ↦ G (Fin.cons x y : Fin (n + 1) → ℂ)) = p.eval := by
      intro y
      refine (hcons_diff y).exists_eq_polynomial_eval_of_isLittleO_pow ?_
      have hO : (fun x : ℂ ↦ G (Fin.cons x y : Fin (n + 1) → ℂ)) =O[cobounded ℂ]
          fun x : ℂ ↦ x ^ d := by
        refine IsBigO.of_bound (K * (1 + 2 ^ d)) ?_
        filter_upwards [eventually_cobounded_le_norm (max 1 ‖y‖)] with x hx
        have hx1 : 1 ≤ ‖x‖ := (le_max_left 1 ‖y‖).trans hx
        have hyx : ‖y‖ ≤ ‖x‖ := (le_max_right 1 ‖y‖).trans hx
        have hnorm_cons : ‖(Fin.cons x y : Fin (n + 1) → ℂ)‖ ≤ ‖x‖ := by
          rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
          intro i
          refine Fin.cases (by simp) (fun k ↦ ?_) i
          simp only [Fin.cons_succ]
          exact (norm_le_pi_norm y k).trans hyx
        have h2d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
        calc ‖G (Fin.cons x y : Fin (n + 1) → ℂ)‖
            ≤ K * (1 + ‖(Fin.cons x y : Fin (n + 1) → ℂ)‖ ^ d) := hbd _
          _ ≤ K * (1 + ‖x‖ ^ d) := by gcongr
          _ ≤ K * (‖x‖ ^ d + ‖x‖ ^ d) := by gcongr; exact one_le_pow₀ hx1
          _ = K * 2 * ‖x‖ ^ d := by ring
          _ ≤ K * (1 + 2 ^ d) * ‖x ^ d‖ := by
              rw [norm_pow]
              gcongr
              linarith
      have hl : (fun x : ℂ ↦ x ^ d) =o[cobounded ℂ] fun x : ℂ ↦ x ^ (d + 1) := by
        apply (Asymptotics.isLittleO_iff_tendsto' _).mpr
        · have hlim : Tendsto (fun x : ℂ ↦ x⁻¹) (cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
          apply hlim.congr'
          filter_upwards [eventually_ne_cobounded (0 : ℂ)] with x hx
          rw [pow_succ, div_mul_eq_div_div, div_self (pow_ne_zero d hx), one_div]
        · filter_upwards [eventually_ne_cobounded (0 : ℂ)] with x hx hpow
          exact absurd (eq_zero_of_pow_eq_zero hpow) hx
      exact hO.trans_isLittleO hl
    let cFun : ℕ → (Fin n → ℂ) → ℂ := fun j y ↦
      ((TauCeti.partialDeriv 0)^[j] G) (Fin.cons (0 : ℂ) y : Fin (n + 1) → ℂ) / (j.factorial : ℂ)
    have hc_diff : ∀ j, Differentiable ℂ (cFun j) := fun j ↦ by
      have hG' : Differentiable ℂ ((TauCeti.partialDeriv 0)^[j] G) :=
        TauCeti.differentiable_iterate_partialDeriv hG_diff 0 j
      have harg : Differentiable ℂ (fun y : Fin n → ℂ ↦ (Fin.cons (0 : ℂ) y : Fin (n + 1) → ℂ)) :=
        differentiable_pi.2
          (Fin.cases (differentiable_const (0 : ℂ)) fun k ↦ differentiable_apply k)
      simpa [cFun, div_eq_mul_inv] using (hG'.comp harg).mul_const ((j.factorial : ℂ)⁻¹)
    have hc_bound : ∀ j : ℕ, ∀ y : Fin n → ℂ, ‖cFun j y‖ ≤ K * (1 + 2 ^ d) * (1 + ‖y‖ ^ d) := by
      intro j y
      have hcirc : ∀ w ∈ sphere (0 : ℂ) 1,
          ‖G (Fin.cons w y : Fin (n + 1) → ℂ)‖ ≤ K * (1 + 2 ^ d) * (1 + ‖y‖ ^ d) := by
        intro w hw
        have hw1 : ‖w‖ = 1 := by simpa [mem_sphere_iff_norm] using hw
        have hnorm_c : ‖(Fin.cons w y : Fin (n + 1) → ℂ)‖ ≤ 1 + ‖y‖ := by
          rw [pi_norm_le_iff_of_nonneg (by positivity)]
          intro i
          refine Fin.cases ?_ (fun k ↦ ?_) i
          · simp [hw1, norm_nonneg]
          · simp only [Fin.cons_succ]; exact (norm_le_pi_norm y k).trans (by linarith)
        have hpow_le : (1 + ‖y‖) ^ d ≤ 2 ^ d * (1 + ‖y‖ ^ d) := by
          have hm : (max 1 ‖y‖) ^ d ≤ 1 + ‖y‖ ^ d := by
            rcases le_total 1 ‖y‖ with h1y | hy1
            · rw [max_eq_right h1y]; linarith
            · rw [max_eq_left hy1, one_pow]; linarith [pow_nonneg (norm_nonneg y) d]
          calc (1 + ‖y‖) ^ d ≤ (2 * max 1 ‖y‖) ^ d := by
                gcongr; linarith [le_max_left (1 : ℝ) ‖y‖, le_max_right (1 : ℝ) ‖y‖]
            _ = 2 ^ d * (max 1 ‖y‖) ^ d := mul_pow 2 _ d
            _ ≤ 2 ^ d * (1 + ‖y‖ ^ d) := by gcongr
        calc ‖G (Fin.cons w y : Fin (n + 1) → ℂ)‖
            ≤ K * (1 + ‖(Fin.cons w y : Fin (n + 1) → ℂ)‖ ^ d) := hbd _
          _ ≤ K * (1 + (1 + ‖y‖) ^ d) := by gcongr
          _ ≤ K * (1 + 2 ^ d * (1 + ‖y‖ ^ d)) := by gcongr
          _ ≤ K * ((1 + 2 ^ d) * (1 + ‖y‖ ^ d)) := by
              gcongr
              have h2d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
              nlinarith [pow_nonneg (norm_nonneg y) d]
          _ = K * (1 + 2 ^ d) * (1 + ‖y‖ ^ d) := by ring
      have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j zero_lt_one
        (hcons_diff y).diffContOnCl hcirc
      rw [hiter_eq j y 0] at hcauchy
      have hfac : (0 : ℝ) < j.factorial := Nat.cast_pos.mpr (Nat.factorial_pos j)
      simpa [cFun, norm_div, Complex.norm_natCast, div_le_iff₀ hfac,
        mul_comm (j.factorial : ℝ)] using hcauchy
    have hcoeff_poly : ∀ j : ℕ, ∃ Q : MvPolynomial (Fin n) ℂ,
        ∀ y, cFun j y = MvPolynomial.eval y Q :=
      fun j ↦ entire_eq_mvPolynomial_of_poly_bound (hc_diff j) (hc_bound j)
    choose Q hQ using hcoeff_poly
    let P : MvPolynomial (Fin (n + 1)) ℂ := (MvPolynomial.finSuccEquiv ℂ n).symm
      (∑ j ∈ Finset.range (d + 1), Polynomial.C (Q j) * Polynomial.X ^ j)
    refine ⟨P, fun z ↦ ?_⟩
    obtain ⟨p, hp_deg, hp_eq⟩ := hpoly_y (Fin.tail z)
    have hG_sum : G (Fin.cons (z 0) (Fin.tail z) : Fin (n + 1) → ℂ) =
        ∑ j ∈ Finset.range (d + 1), cFun j (Fin.tail z) * (z 0) ^ j := by
      have hp_eval := congrFun hp_eq (z 0)
      rw [hp_eval, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp_deg)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hid := Polynomial.iteratedDeriv_eval_zero p j
      rw [← funext (fun x ↦ congrFun hp_eq x), hiter_eq j (Fin.tail z) 0] at hid
      have hfac_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hcj : p.coeff j = cFun j (Fin.tail z) := by
        dsimp only [cFun]
        field_simp [hfac_ne]
        rw [mul_comm]
        exact hid.symm
      rw [hcj]
    have hP_eval : MvPolynomial.eval z P =
        ∑ j ∈ Finset.range (d + 1), cFun j (Fin.tail z) * (z 0) ^ j := by
      conv_lhs => rw [← Fin.cons_self_tail z, MvPolynomial.eval_eq_eval_mv_eval']
      simp only [P, AlgEquiv.apply_symm_apply, Polynomial.map_sum, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
      rw [Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [hQ j (Fin.tail z)]
    rw [← Fin.cons_self_tail z, hG_sum, ← hP_eval, Fin.cons_self_tail]

/-- **Multivariate zero-free finite-order Hadamard factorization**: every entire function
`f : (Fin n → ℂ) → ℂ` with no zeros and finite order is the exponential of a multivariate
polynomial `P : MvPolynomial (Fin n) ℂ`. -/
theorem Differentiable.exists_eq_cexp_mvPolynomial_of_ne_zero {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf_diff : Differentiable ℂ f) (hf_ne : ∀ z : Fin n → ℂ, f z ≠ 0)
    (hf_ord : Complex.IsFiniteOrderOn f) :
    ∃ P : MvPolynomial (Fin n) ℂ, ∀ z : Fin n → ℂ, f z = Complex.exp (MvPolynomial.eval z P) := by
  obtain ⟨G, hG_diff, hG_eq⟩ := hf_diff.exists_eq_cexp_of_ne_zero hf_ne
  obtain ⟨A, hA0, C, hC0, hbd⟩ :=
    (Complex.isFiniteOrderOn_iff_exists_bound hf_diff.continuous).mp hf_ord
  have hG_exp_bd : ∀ z, ‖Complex.exp (G z)‖ ≤ C * Real.exp (‖z‖ ^ A) := fun z ↦ by
    simpa [← hG_eq z] using hbd z
  let d : ℕ := Nat.ceil A
  have hd : A ≤ (d : ℝ) := Nat.le_ceil A
  let K0 : ℝ := 2 * |Real.log C| + 2 + 3 * ‖G 0‖ + 2 * 2 ^ A
  have hG_poly_bd : ∀ z : Fin n → ℂ, ‖G z‖ ≤ K0 * (1 + ‖z‖ ^ d) := fun z ↦ by
    have hbc := borelCaratheodory_unit_slice hG_diff hA0 hC0 hG_exp_bd z
    have hrpow : ‖z‖ ^ A ≤ 1 + ‖z‖ ^ d := by
      rcases le_or_gt ‖z‖ 1 with hz1 | hz1
      · have h1 := Real.rpow_le_one (norm_nonneg z) hz1 hA0.le
        linarith [pow_nonneg (norm_nonneg z) d]
      · have h1 := Real.rpow_le_rpow_of_exponent_le hz1.le hd
        rw [Real.rpow_natCast] at h1
        linarith
    have h2z : (2 * ‖z‖) ^ A = 2 ^ A * ‖z‖ ^ A := Real.mul_rpow (by norm_num) (norm_nonneg z)
    have hpow_sum : 2 * 2 ^ A * ‖z‖ ^ A ≤ 2 * 2 ^ A * (1 + ‖z‖ ^ d) := by gcongr
    have hconst_le : 2 * |Real.log C| + 2 + 3 * ‖G 0‖ ≤
        (2 * |Real.log C| + 2 + 3 * ‖G 0‖) * (1 + ‖z‖ ^ d) :=
      le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (norm_nonneg z) d])
    dsimp only [K0]
    linarith
  obtain ⟨P, hP⟩ := entire_eq_mvPolynomial_of_poly_bound hG_diff hG_poly_bd
  exact ⟨P, fun z ↦ by rw [hG_eq z, hP z]⟩

/-- **Product-to-one factorization**: if `f, g : (Fin n → ℂ) → ℂ` are entire, `f` has finite
order, and `f z * g z = 1` everywhere, then `f = exp ∘ P` and `g = exp ∘ (-P)` for a
multivariate polynomial `P : MvPolynomial (Fin n) ℂ`. -/
theorem Differentiable.exists_eq_cexp_mvPolynomial_of_mul_eq_one {n : ℕ}
    {f g : (Fin n → ℂ) → ℂ} (hf_diff : Differentiable ℂ f) (hf_ord : Complex.IsFiniteOrderOn f)
    (hfg : ∀ z : Fin n → ℂ, f z * g z = 1) :
    ∃ P : MvPolynomial (Fin n) ℂ,
      (∀ z : Fin n → ℂ, f z = Complex.exp (MvPolynomial.eval z P)) ∧
      (∀ z : Fin n → ℂ, g z = Complex.exp (-MvPolynomial.eval z P)) := by
  have hf_ne : ∀ z, f z ≠ 0 := fun z hz ↦ by
    have h := hfg z
    simp [hz] at h
  obtain ⟨P, hP⟩ := hf_diff.exists_eq_cexp_mvPolynomial_of_ne_zero hf_ne hf_ord
  refine ⟨P, hP, fun z ↦ ?_⟩
  have h := hfg z
  rw [hP z] at h
  rw [Complex.exp_neg]
  exact eq_inv_of_mul_eq_one_right h

end HadamardZeroFree
