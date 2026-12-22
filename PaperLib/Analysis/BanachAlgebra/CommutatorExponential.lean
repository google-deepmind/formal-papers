/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Basic
public import TauCeti.Analysis.ODE.DysonSeries
public import TauCeti.Geometry.Lie.Adjoint.OperatorExponential

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Integral
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Commutator Exponentials, Commuting Dyson Collapse, Suzuki–Zassenhaus, and Glauber

This module develops Banach-algebra commutator exponential identities over `ℝ` and `ℂ`, the
collapse of Dyson series on pointwise commuting continuous paths, the perturbed-shift exponential
factorization for commutator eigenvectors, Suzuki's time-ordered integral Zassenhaus formula, and
Glauber's exponential factorization for central-step commutators under standard Lean axioms.

## Main declarations

* `NormedSpace.exp_continuousCommutator_apply_rclike`,
  `NormedSpace.exp_neg_continuousCommutator_apply`,
  `NormedSpace.exp_smul_continuousCommutator_apply`,
  `NormedSpace.exp_smul_continuousCommutator_apply_eq_tsum`: Hadamard conjugation and power-series
  expansions for `exp (TauCeti.Lie.continuousCommutator 𝕜 x)` over `[RCLike 𝕜]`.
* `NormedSpace.hasDerivAt_exp_smul_mul_mul_exp_neg_smul`,
  `NormedSpace.hasDerivAt_iterate_continuousCommutator_conj`,
  `NormedSpace.iteratedDeriv_exp_smul_conj_eq`, `NormedSpace.iteratedDeriv_exp_smul_conj_zero`:
  iterated derivatives of `t ↦ exp (t • a) * b * exp (-(t • a))`.
* `NormedSpace.pow_continuousCommutator_apply_of_commutator_eq`,
  `NormedSpace.exp_continuousCommutator_apply_of_commutator_eq`,
  `NormedSpace.exp_neg_continuousCommutator_apply_of_commutator_eq`,
  `NormedSpace.exp_continuousCommutator_sub_one_apply_of_step`,
  `NormedSpace.exp_neg_continuousCommutator_sub_one_apply_of_step`: closed-form eigenvector and
  one-step shifted commutator exponential evaluations.
* `NormedSpace.dysonTerm_eq_pow_integral_div_factorial`, `NormedSpace.dysonSeries_eq_exp_integral`,
  `NormedSpace.dysonSeriesLeft_eq_exp_integral`, `NormedSpace.dysonSeriesLeft_smul_const_eq_exp`,
  `NormedSpace.exp_mul_exp_smul_of_commutator_eq`,
  `NormedSpace.exp_add_smul_eq_exp_mul_exp_of_commutator_eq`: commuting Dyson collapse,
  exponential braiding, and perturbed-shift factorization.
* `NormedSpace.suzukiGenerator`, `NormedSpace.dysonSeriesLeft_suzukiGenerator_eq`,
  `NormedSpace.exp_smul_add_eq_exp_mul_exp_mul_dysonSeriesLeft_suzuki`,
  `NormedSpace.exp_add_eq_exp_mul_exp_mul_dysonSeriesLeft_suzuki`,
  `NormedSpace.exp_add_eq_of_commutator_commute`,
  `NormedSpace.exp_add_eq_of_commutator_eq_smul_one`,
  `Matrix.suzukiGenerator_single_zero_zero_single_zero_one`: Suzuki's integral Zassenhaus formula
  (M. Suzuki, *J. Math. Phys.* 26 (1985), 601–612), Glauber's formulas, and `2 × 2` matrix check.

## References

* Léonce Dupays, Jean-Christophe Pain, *Closed forms of the Zassenhaus formula*,
  arXiv:2107.01204 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory NormedSpace Topology
open scoped Nat

/-! ### Conjugation derivative in real Banach algebras -/

namespace NormedSpace

/-- Derivative of the conjugation curve `s ↦ exp (s • a) * b * exp (-(s • a))` at an arbitrary
real time `t`, generalizing `TauCeti.hasDerivAt_exp_mul_const_mul_exp_neg`. -/
theorem hasDerivAt_exp_smul_mul_mul_exp_neg_smul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (a b : A) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ exp (s • a) * b * exp (-(s • a)))
      (exp (t • a) * (a * b - b * a) * exp (-(t • a))) t := by
  have hL : HasDerivAt (fun s : ℝ ↦ exp (s • a)) (exp (t • a) * a) t :=
    hasDerivAt_exp_smul_const a t
  have hR : HasDerivAt (fun s : ℝ ↦ exp (-(s • a))) (-a * exp (-(t • a))) t := by
    simpa only [← smul_neg] using hasDerivAt_exp_smul_const' (-a) t
  exact ((hL.mul_const b).mul hR).congr_deriv (by noncomm_ring)

/-! ### Hadamard conjugation and commutator exponentials -/

section HadamardConjugation

open TauCeti.Lie (continuousCommutator continuousCommutator_apply)

section HadamardRCLike

variable {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]

/-- **Hadamard's lemma over `ℝ` or `ℂ`.** Exponentiating the continuous commutator operator gives
conjugation by the algebra exponential. -/
theorem exp_continuousCommutator_apply_rclike (x y : A) :
    exp (continuousCommutator 𝕜 x) y = exp x * y * exp (-x) := by
  let +nondep : NormedAlgebra ℚ (A →L[𝕜] A) := .restrictScalars ℚ 𝕜 _
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ 𝕜 A
  let L := ContinuousLinearMap.mul 𝕜 A x
  let R' := (ContinuousLinearMap.mul 𝕜 A).flip x
  have hcomm : Commute L R' := by
    ext z
    simp only [L, R', mul_apply_eq_comp, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.flip_apply, mul_assoc]
  have hcommutator : continuousCommutator 𝕜 x = L - R' := by
    ext z
    simp [L, R']
  rw [hcommutator, sub_eq_add_neg, exp_add_of_commute hcomm.neg_right, mul_apply_eq_comp]
  have hneg : -R' = (ContinuousLinearMap.mul 𝕜 A).flip (-x) := by
    simpa only [R'] using (map_neg (ContinuousLinearMap.mul 𝕜 A).flip x).symm
  rw [hneg, TauCeti.exp_mulRight_apply, TauCeti.exp_mulLeft_apply, mul_assoc]

/-- Exponentiating the negated continuous commutator operator gives inverse conjugation by the
algebra exponential. -/
theorem exp_neg_continuousCommutator_apply (x y : A) :
    exp (-continuousCommutator 𝕜 x) y = exp (-x) * y * exp x := by
  rw [← map_neg (continuousCommutator 𝕜), exp_continuousCommutator_apply_rclike, neg_neg]

/-- Conjugation by `exp (t • x)` equals the exponential of the scaled commutator operator. -/
theorem exp_smul_continuousCommutator_apply (t : 𝕜) (x y : A) :
    exp (t • continuousCommutator 𝕜 x) y = exp (t • x) * y * exp (-(t • x)) := by
  rw [← map_smul (continuousCommutator 𝕜), exp_continuousCommutator_apply_rclike]

/-- Power-series expansion of `exp (continuousCommutator 𝕜 (t • x)) y` in iterated
commutators. -/
theorem exp_smul_continuousCommutator_apply_eq_tsum (t : 𝕜) (x y : A) :
    exp (continuousCommutator 𝕜 (t • x)) y =
      ∑' n : ℕ, ((n !⁻¹ : 𝕜) * t ^ n) • ((continuousCommutator 𝕜 x ^ n) y) := by
  rw [map_smul (continuousCommutator 𝕜)]
  have hsum := (exp_series_hasSum_exp' (𝕂 := 𝕜)
    (t • continuousCommutator 𝕜 x)).mapL (ContinuousLinearMap.apply 𝕜 A y)
  simp only [ContinuousLinearMap.apply_apply, map_smul, smul_pow, smul_smul] at hsum
  exact hsum.tsum_eq.symm

end HadamardRCLike

section IteratedDerivReal

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- Derivative step for the tower of iterated commutator conjugations. -/
theorem hasDerivAt_iterate_continuousCommutator_conj (a b : A) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ exp (s • a) * ((continuousCommutator ℝ a ^ n) b) * exp (-(s • a)))
      (exp (t • a) * ((continuousCommutator ℝ a ^ (n + 1)) b) * exp (-(t • a))) t := by
  have h := hasDerivAt_exp_smul_mul_mul_exp_neg_smul a ((continuousCommutator ℝ a ^ n) b) t
  simpa only [pow_succ', mul_apply_eq_comp, continuousCommutator_apply] using h

/-- **Hadamard iterated-derivative formula.** The `n`-th derivative of
`s ↦ exp (s • a) * b * exp (-(s • a))` at `t` is the conjugation of
`(continuousCommutator ℝ a ^ n) b`. -/
theorem iteratedDeriv_exp_smul_conj_eq (a b : A) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun s : ℝ ↦ exp (s • a) * b * exp (-(s • a))) t =
      exp (t • a) * ((continuousCommutator ℝ a ^ n) b) * exp (-(t • a)) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun s : ℝ ↦ exp (s • a) * b * exp (-(s • a))) =
        fun s : ℝ ↦ exp (s • a) * ((continuousCommutator ℝ a ^ n) b) * exp (-(s • a)) :=
      funext ih
    rw [hfun]
    exact (hasDerivAt_iterate_continuousCommutator_conj a b n t).deriv

/-- At `t = 0`, the `n`-th derivative of `s ↦ exp (s • a) * b * exp (-(s • a))` is the `n`-fold
iterated commutator `(continuousCommutator ℝ a ^ n) b`. -/
theorem iteratedDeriv_exp_smul_conj_zero (a b : A) (n : ℕ) :
    iteratedDeriv n (fun s : ℝ ↦ exp (s • a) * b * exp (-(s • a))) 0 =
      (continuousCommutator ℝ a ^ n) b := by
  simpa using iteratedDeriv_exp_smul_conj_eq a b n 0

end IteratedDerivReal

section EigenvectorAndStep

variable {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]

/-- If `y` is a commutator eigenvector of `x` with eigenvalue `μ`, then the `n`-th iterate of
`continuousCommutator 𝕜 x` scales `y` by `μ ^ n`. -/
theorem pow_continuousCommutator_apply_of_commutator_eq {x y : A} {μ : 𝕜}
    (h : x * y - y * x = μ • y) (n : ℕ) :
    (continuousCommutator 𝕜 x ^ n) y = μ ^ n • y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, continuousCommutator_apply, h, smul_smul,
      mul_comm, pow_succ']

variable [CompleteSpace A]

/-- Closed-form conjugation of a commutator eigenvector: if `x * y - y * x = μ • y`, then
`exp (continuousCommutator 𝕜 (t • x)) y = exp (t * μ) • y`. -/
theorem exp_continuousCommutator_apply_of_commutator_eq {x y : A} {μ : 𝕜}
    (h : x * y - y * x = μ • y) (t : 𝕜) :
    exp (continuousCommutator 𝕜 (t • x)) y = exp (t * μ) • y := by
  refine ContinuousLinearMap.exp_apply_of_apply_eq_smul (continuousCommutator 𝕜 (t • x)) ?_
  rw [continuousCommutator_apply, smul_mul_assoc, mul_smul_comm, ← smul_sub, h, smul_smul]

/-- Closed-form inverse conjugation of a commutator eigenvector: if `x * y - y * x = μ • y`, then
`exp (-continuousCommutator 𝕜 (s • x)) y = exp (-(s * μ)) • y`. -/
theorem exp_neg_continuousCommutator_apply_of_commutator_eq {x y : A} {μ : 𝕜}
    (h : x * y - y * x = μ • y) (s : 𝕜) :
    exp (-continuousCommutator 𝕜 (s • x)) y = exp (-(s * μ)) • y := by
  rw [← map_neg (continuousCommutator 𝕜), ← neg_smul,
    exp_continuousCommutator_apply_of_commutator_eq h (-s), neg_mul]

/-- Closed-form evaluation of `(exp (continuousCommutator 𝕜 (t • x)) - 1) y` when
`continuousCommutator 𝕜 x y = z` and `continuousCommutator 𝕜 x z = μ • z`. -/
theorem exp_continuousCommutator_sub_one_apply_of_step {x y z : A} {μ : 𝕜}
    (hy : continuousCommutator 𝕜 x y = z)
    (hz : continuousCommutator 𝕜 x z = μ • z) (t : 𝕜) :
    (exp (continuousCommutator 𝕜 (t • x)) - 1) y =
      (t * oneSubExpNegDivSelf 𝕜 (-(t * μ))) • z := by
  rw [sub_apply, one_apply_eq_self, map_smul (continuousCommutator 𝕜)]
  have hsum := (exp_series_hasSum_exp' (𝕂 := 𝕜)
    (t • continuousCommutator 𝕜 x)).mapL (ContinuousLinearMap.apply 𝕜 A y)
  simp only [ContinuousLinearMap.apply_apply, map_smul, smul_pow, smul_smul] at hsum
  have hsplit := hsum.summable.tsum_eq_zero_add
  have h0 : ((0 !⁻¹ : 𝕜) * t ^ 0) • ((continuousCommutator 𝕜 x ^ 0) y) = y := by simp
  rw [← hsum.tsum_eq, hsplit, h0, add_sub_cancel_left]
  have hz' : x * z - z * x = μ • z := by simpa [continuousCommutator_apply] using hz
  have hterm (k : ℕ) :
      (((k + 1)!⁻¹ : 𝕜) * t ^ (k + 1)) • ((continuousCommutator 𝕜 x ^ (k + 1)) y) =
        (t * (((k + 1).factorial⁻¹ : 𝕜) * (-(-(t * μ))) ^ k)) • z := by
    rw [pow_succ (continuousCommutator 𝕜 x), mul_apply_eq_comp, hy,
      pow_continuousCommutator_apply_of_commutator_eq hz' k, smul_smul, neg_neg, mul_pow,
      pow_succ' t]
    congr 1
    ring
  simp_rw [hterm]
  have hs := ((summable_oneSubExpNegDivSelf (𝕂 := 𝕜) (-(t * μ))).hasSum.mul_left t).smul_const z
  simpa only [oneSubExpNegDivSelf_eq_tsum, smul_eq_mul, smul_smul] using hs.tsum_eq

/-- Closed-form evaluation of `(exp (-continuousCommutator 𝕜 (s • x)) - 1) y` when
`continuousCommutator 𝕜 x y = z` and `continuousCommutator 𝕜 x z = μ • z`. -/
theorem exp_neg_continuousCommutator_sub_one_apply_of_step {x y z : A} {μ : 𝕜}
    (hy : continuousCommutator 𝕜 x y = z)
    (hz : continuousCommutator 𝕜 x z = μ • z) (s : 𝕜) :
    (exp (-continuousCommutator 𝕜 (s • x)) - 1) y =
      (-s * oneSubExpNegDivSelf 𝕜 (s * μ)) • z := by
  rw [← map_neg (continuousCommutator 𝕜), ← neg_smul,
    exp_continuousCommutator_sub_one_apply_of_step hy hz (-s)]
  simp only [neg_mul, neg_neg]

end EigenvectorAndStep

end HadamardConjugation

/-! ### Commuting-path Dyson collapse, perturbed-shift exponential, Suzuki, and Glauber -/

section CommutingDyson

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

private lemma commute_integral_right {p : ℝ → A} (hp : Continuous p)
    (hcomm : ∀ r s : ℝ, Commute (p r) (p s)) (t r : ℝ) :
    Commute (∫ s in (0 : ℝ)..t, p s) (p r) := by
  rw [Commute, SemiconjBy]
  have hi : IntervalIntegrable p volume 0 t := hp.intervalIntegrable 0 t
  have h1 := ((ContinuousLinearMap.mul ℝ A).flip (p r)).intervalIntegral_comp_comm hi
  have h2 := (ContinuousLinearMap.mul ℝ A (p r)).intervalIntegral_comp_comm hi
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] at h1 h2
  rw [← h1, ← h2]
  exact intervalIntegral.integral_congr fun s _ ↦ (hcomm s r).eq

private lemma hasDerivAt_pow_integral {p : ℝ → A} (hp : Continuous p)
    (hcomm : ∀ r s : ℝ, Commute (p r) (p s)) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (∫ s in (0 : ℝ)..u, p s) ^ (n + 1))
      (((n + 1 : ℕ) : ℝ) • ((∫ s in (0 : ℝ)..t, p s) ^ n * p t)) t := by
  let I : ℝ → A := fun u ↦ ∫ s in (0 : ℝ)..u, p s
  have hI (u : ℝ) : HasDerivAt I (p u) u := (hp.integral_hasStrictDerivAt 0 u).hasDerivAt
  induction n with
  | zero => simpa [I] using hI t
  | succ k ih =>
    have hc : Commute (p t) (I t) := (commute_integral_right hp hcomm t t).symm
    have hfun : (fun u : ℝ ↦ (∫ s in (0 : ℝ)..u, p s) ^ (k + 1 + 1)) =
        fun u ↦ (∫ s in (0 : ℝ)..u, p s) ^ (k + 1) * I u := funext fun u ↦ pow_succ _ _
    rw [hfun]
    refine (ih.mul (hI t)).congr_deriv ?_
    dsimp only [I]
    rw [smul_mul_assoc, mul_assoc, hc.eq, ← mul_assoc, ← pow_succ]
    nth_rw 2 [← one_smul ℝ ((∫ s in (0 : ℝ)..t, p s) ^ (k + 1) * p t)]
    rw [← add_smul]
    push_cast
    rfl

/-- Each Dyson term of a pointwise commuting continuous path collapses to the corresponding
Taylor term `(n ! : ℝ)⁻¹ • (∫₀ᵗ p s ds) ^ n`. -/
theorem dysonTerm_eq_pow_integral_div_factorial {p : ℝ → A} (hp : Continuous p)
    (hcomm : ∀ r s : ℝ, Commute (p r) (p s)) (n : ℕ) (t : ℝ) :
    TauCeti.dysonTerm p n t = (n ! : ℝ)⁻¹ • (∫ s in (0 : ℝ)..t, p s) ^ n := by
  induction n generalizing t with
  | zero => simp [TauCeti.dysonTerm_zero]
  | succ n ih =>
    rw [TauCeti.dysonTerm_succ]
    have hcongr : ∫ s in (0 : ℝ)..t, TauCeti.dysonTerm p n s * p s =
        ∫ s in (0 : ℝ)..t, (n ! : ℝ)⁻¹ • ((∫ u in (0 : ℝ)..s, p u) ^ n * p s) :=
      intervalIntegral.integral_congr fun s _ ↦ by rw [ih s, smul_mul_assoc]
    rw [hcongr, intervalIntegral.integral_smul]
    have hIcont : Continuous fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, p s :=
      intervalIntegral.continuous_primitive (fun _ _ ↦ hp.intervalIntegrable _ _) 0
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (f := fun u : ℝ ↦ (∫ s in (0 : ℝ)..u, p s) ^ (n + 1))
      (f' := fun u : ℝ ↦ ((n + 1 : ℕ) : ℝ) • ((∫ s in (0 : ℝ)..u, p s) ^ n * p u))
      (fun u _ ↦ hasDerivAt_pow_integral hp hcomm n u)
      ((continuous_const.smul ((hIcont.pow n).mul hp)).intervalIntegrable 0 t)
    simp only [intervalIntegral.integral_same, ne_eq, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, not_false_eq_true, zero_pow, sub_zero] at hftc
    have hpull : ∫ s in (0 : ℝ)..t, (∫ u in (0 : ℝ)..s, p u) ^ n * p s =
        ((n + 1 : ℝ))⁻¹ • (∫ s in (0 : ℝ)..t, p s) ^ (n + 1) := by
      have hsmul := intervalIntegral.integral_smul (μ := volume) ((n + 1 : ℕ) : ℝ)
        (fun u : ℝ ↦ (∫ s in (0 : ℝ)..u, p s) ^ n * p u) (a := 0) (b := t)
      have hinv := congrArg (fun z : A ↦ ((n + 1 : ℝ))⁻¹ • z) (hsmul.symm.trans hftc)
      simpa only [smul_smul, Nat.cast_succ, inv_mul_cancel₀ (by positivity : (n + 1 : ℝ) ≠ 0),
        one_smul] using hinv
    rw [hpull, smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv]
    refine congrArg (· • (∫ s in (0 : ℝ)..t, p s) ^ (n + 1)) ?_
    push_cast; ring

/-- **Commuting-path Dyson collapse.** For a pointwise commuting continuous path `p`,
`TauCeti.dysonSeries p t = exp (∫₀ᵗ p s ds)`. -/
theorem dysonSeries_eq_exp_integral {p : ℝ → A} (hp : Continuous p)
    (hcomm : ∀ r s : ℝ, Commute (p r) (p s)) (t : ℝ) :
    TauCeti.dysonSeries p t = exp (∫ s in (0 : ℝ)..t, p s) := by
  let +nondep : NormedAlgebra ℚ A := TauCeti.normedAlgebraRatOfReal
  have hsum : HasSum (fun n : ℕ ↦ TauCeti.dysonTerm p n t) (exp (∫ s in (0 : ℝ)..t, p s)) :=
    (exp_series_hasSum_exp' (𝕂 := ℝ) (∫ s in (0 : ℝ)..t, p s)).congr_fun fun n ↦
      dysonTerm_eq_pow_integral_div_factorial hp hcomm n t
  exact (TauCeti.hasSum_dysonSeries hp t).unique hsum

/-- **Commuting-path left-Dyson collapse.** For a pointwise commuting continuous path `p`,
`TauCeti.dysonSeriesLeft p t = exp (∫₀ᵗ p s ds)`. -/
theorem dysonSeriesLeft_eq_exp_integral {p : ℝ → A} (hp : Continuous p)
    (hcomm : ∀ r s : ℝ, Commute (p r) (p s)) (t : ℝ) :
    TauCeti.dysonSeriesLeft p t = exp (∫ s in (0 : ℝ)..t, p s) := by
  apply MulOpposite.op_injective
  rw [TauCeti.op_dysonSeriesLeft,
    dysonSeries_eq_exp_integral (p := fun s ↦ MulOpposite.op (p s))
      (MulOpposite.continuous_op.comp hp) (fun r s ↦ (hcomm r s).op), ← exp_op]
  exact congrArg exp <|
    (MulOpposite.opContinuousLinearEquiv ℝ).toContinuousLinearMap.intervalIntegral_comp_comm
      (hp.intervalIntegrable 0 t)

end CommutingDyson

/-- For a continuous scalar path `f : ℝ → 𝕜` and fixed `z : A` over `[RCLike 𝕜]`, the left Dyson
series of `s ↦ f s • z` equals `exp ((∫₀ᵗ f s ds) • z)`. -/
theorem dysonSeriesLeft_smul_const_eq_exp {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A]
    [NormedAlgebra 𝕜 A] [CompleteSpace A] {f : ℝ → 𝕜} (hf : Continuous f) (z : A) (t : ℝ) :
    let +nondep : NormedAlgebra ℝ A := .restrictScalars ℝ 𝕜 A
    TauCeti.dysonSeriesLeft (fun s ↦ f s • z) t = exp ((∫ s in (0 : ℝ)..t, f s) • z) := by
  intro _
  have hp : Continuous fun s : ℝ ↦ f s • z := hf.smul continuous_const
  rw [dysonSeriesLeft_eq_exp_integral hp
    (fun r s ↦ ((Commute.refl z).smul_left _).smul_right _) t]
  exact congrArg exp <|
    ((ContinuousLinearMap.toSpanSingleton 𝕜 z).restrictScalars ℝ).intervalIntegral_comp_comm
      (hf.intervalIntegrable 0 t)

section PerturbedShift

variable {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]

include 𝕜 in
private lemma exp_mul_exp_neg_eq_one (a : A) : exp a * exp (-a) = 1 := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ 𝕜 A
  rw [← exp_add_of_commute (Commute.refl a).neg_right, add_neg_cancel, exp_zero]

include 𝕜 in
private lemma exp_neg_mul_exp_eq_one (a : A) : exp (-a) * exp a = 1 := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ 𝕜 A
  rw [← exp_add_of_commute (Commute.refl a).neg_left, neg_add_cancel, exp_zero]

private lemma integral_const_mul_rclike (c : 𝕜) {a b : ℝ} {f : ℝ → 𝕜}
    (hf : IntervalIntegrable f volume a b) :
    c * ∫ s in a..b, f s = ∫ s in a..b, c * f s := by
  simpa only [ContinuousLinearMap.mul_apply'] using
    ((ContinuousLinearMap.mul ℝ 𝕜 c).intervalIntegral_comp_comm hf).symm

private lemma oneSubExpNegDivSelf_eq_integral_rclike (w : 𝕜) :
    oneSubExpNegDivSelf 𝕜 w = ∫ r in (0 : ℝ)..1, exp (-((r : 𝕜) * w)) := by
  have hreal : oneSubExpNegDivSelf 𝕜 w = oneSubExpNegDivSelf ℝ w := by
    rw [oneSubExpNegDivSelf_eq_tsum, oneSubExpNegDivSelf_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_inv, RCLike.ofReal_natCast, smul_eq_mul]
  rw [hreal, oneSubExpNegDivSelf_eq_integral_exp]
  exact intervalIntegral.integral_congr fun r _ ↦ by rw [RCLike.real_smul_eq_coe_mul, mul_neg]

/-- **Exponential braiding of a commutator eigenvector.** If `a * z - z * a = μ • z`, then
`exp a * exp (c • z) = exp ((exp μ * c) • z) * exp a` for every `c : 𝕜`. -/
theorem exp_mul_exp_smul_of_commutator_eq {a z : A} {μ : 𝕜}
    (h : a * z - z * a = μ • z) (c : 𝕜) :
    exp a * exp (c • z) = exp ((exp μ * c) • z) * exp a := by
  let L : A →L[𝕜] A :=
    ((ContinuousLinearMap.mul 𝕜 A).flip (exp (-a))).comp (ContinuousLinearMap.mul 𝕜 A (exp a))
  have hpow (n : ℕ) : exp a * (c • z) ^ n * exp (-a) = ((exp μ * c) • z) ^ n := by
    induction n with
    | zero => simpa using exp_mul_exp_neg_eq_one (𝕜 := 𝕜) a
    | succ n ih =>
      have h1 : exp a * (c • z) * exp (-a) = (exp μ * c) • z := by
        have had := (exp_continuousCommutator_apply_rclike (𝕜 := 𝕜) a (c • z)).symm
        have heig := exp_continuousCommutator_apply_of_commutator_eq h (1 : 𝕜)
        rw [one_smul, one_mul] at heig
        rw [had, map_smul, heig, smul_smul, mul_comm]
      calc
        exp a * (c • z) ^ (n + 1) * exp (-a)
            = exp a * ((c • z) ^ n * (exp (-a) * exp a) * (c • z)) * exp (-a) := by
                rw [exp_neg_mul_exp_eq_one (𝕜 := 𝕜), mul_one, pow_succ]
        _ = (exp a * (c • z) ^ n * exp (-a)) * (exp a * (c • z) * exp (-a)) := by noncomm_ring
        _ = ((exp μ * c) • z) ^ (n + 1) := by rw [ih, h1, ← pow_succ]
  have hs1 := (exp_series_hasSum_exp' (𝕂 := 𝕜) (c • z)).mapL L
  have hs2 := exp_series_hasSum_exp' (𝕂 := 𝕜) ((exp μ * c) • z)
  have hconj : exp a * exp (c • z) * exp (-a) = exp ((exp μ * c) • z) :=
    (hs1.congr_fun fun n ↦ by
      simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.mul_apply', map_smul, hpow]).unique hs2
  calc
    exp a * exp (c • z) = (exp a * exp (c • z) * exp (-a)) * exp a := by
      rw [mul_assoc, exp_neg_mul_exp_eq_one (𝕜 := 𝕜), mul_one]
    _ = exp ((exp μ * c) • z) * exp a := by rw [hconj]

private lemma dysonSeriesLeft_smul_eq_exp [NormedAlgebra ℝ A] [IsScalarTower ℝ 𝕜 A]
    {f : ℝ → 𝕜} (hf : Continuous f) (z : A) (t : ℝ) :
    TauCeti.dysonSeriesLeft (fun s ↦ f s • z) t = exp ((∫ s in (0 : ℝ)..t, f s) • z) := by
  have hp : Continuous fun s : ℝ ↦ f s • z := hf.smul continuous_const
  rw [dysonSeriesLeft_eq_exp_integral hp
    (fun r s ↦ ((Commute.refl z).smul_left _).smul_right _) t]
  exact congrArg exp <|
    ((ContinuousLinearMap.toSpanSingleton 𝕜 z).restrictScalars ℝ).intervalIntegral_comp_comm
      (hf.intervalIntegrable (μ := volume) 0 t)

/-- **Perturbed-shift exponential formula.** If `a * b - b * a = μ • b`, then for every `β : 𝕜`,
`exp (a + β • b) = exp a * exp ((β * oneSubExpNegDivSelf 𝕜 μ) • b)`. -/
theorem exp_add_smul_eq_exp_mul_exp_of_commutator_eq {a b : A} {μ : 𝕜}
    (h : a * b - b * a = μ • b) (β : 𝕜) :
    exp (a + β • b) = exp a * exp ((β * oneSubExpNegDivSelf 𝕜 μ) • b) := by
  let : NormedAlgebra ℝ A := .restrictScalars ℝ 𝕜 A
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ 𝕜 A
  have : IsScalarTower ℝ 𝕜 A := .restrictScalars ℝ 𝕜 A
  let Y : ℝ → A := fun s ↦ exp (-(s • a)) * exp (s • (a + β • b))
  let f : ℝ → 𝕜 := fun s ↦ β * exp (-((s : 𝕜) * μ))
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have hY : ∀ s : ℝ, HasDerivAt Y ((f s • b) * Y s) s := by
    intro s
    have hL : HasDerivAt (fun r : ℝ ↦ exp (-(r • a))) (exp (-(s • a)) * (-a)) s := by
      simpa only [← smul_neg] using hasDerivAt_exp_smul_const (-a) s
    have hR : HasDerivAt (fun r : ℝ ↦ exp (r • (a + β • b)))
        ((a + β • b) * exp (s • (a + β • b))) s := hasDerivAt_exp_smul_const' (a + β • b) s
    have hconj : exp (-(s • a)) * (β • b) * exp (s • a) = f s • b := by
      rw [(algebraMap_smul 𝕜 s a).symm, ← exp_neg_continuousCommutator_apply (𝕜 := 𝕜),
        map_smul, exp_neg_continuousCommutator_apply_of_commutator_eq h (s : 𝕜),
        smul_smul]
    refine (hL.mul hR).congr_deriv ?_
    dsimp only [Y]
    calc
      exp (-(s • a)) * (-a) * exp (s • (a + β • b)) +
            exp (-(s • a)) * ((a + β • b) * exp (s • (a + β • b)))
          = (exp (-(s • a)) * (β • b) * exp (s • a)) *
              (exp (-(s • a)) * exp (s • (a + β • b))) := by
              have := exp_mul_exp_neg_eq_one (𝕜 := 𝕜) (s • a)
              calc _ = exp (-(s • a)) * (β • b) * (exp (s • a) * exp (-(s • a))) *
                    exp (s • (a + β • b)) := by rw [this, mul_one]; noncomm_ring
                _ = _ := by noncomm_ring
      _ = (f s • b) * (exp (-(s • a)) * exp (s • (a + β • b))) := by rw [hconj]
  have hsol := TauCeti.eq_dysonSeriesLeft_mul (p := fun s ↦ f s • b)
    (hf.smul continuous_const) hY 1
  have hint : ∫ s in (0 : ℝ)..1, f s = β * oneSubExpNegDivSelf 𝕜 μ := by
    dsimp only [f]
    rw [← integral_const_mul_rclike β (Continuous.intervalIntegrable (by fun_prop) 0 1),
      oneSubExpNegDivSelf_eq_integral_rclike]
  simp only [Y, zero_smul, neg_zero, exp_zero, mul_one, one_smul,
    dysonSeriesLeft_smul_eq_exp hf b 1, hint] at hsol
  calc
    exp (a + β • b) = exp a * (exp (-a) * exp (a + β • b)) := by
      rw [← mul_assoc, exp_mul_exp_neg_eq_one (𝕜 := 𝕜), one_mul]
    _ = exp a * exp ((β * oneSubExpNegDivSelf 𝕜 μ) • b) := by rw [hsol]

end PerturbedShift

/-! ### Suzuki's integral Zassenhaus formula -/

section Suzuki

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- **Suzuki's integral Zassenhaus generator.** Defined by
`exp (-ad (s • y)) ((exp (-ad (s • x)) - 1) y)`. -/
def suzukiGenerator (x y : A) (s : ℝ) : A :=
  exp (-TauCeti.Lie.continuousCommutator ℝ (s • y))
    ((exp (-TauCeti.Lie.continuousCommutator ℝ (s • x)) - 1) y)

/-- Unfolding identity for `NormedSpace.suzukiGenerator`. -/
theorem suzukiGenerator_def (x y : A) :
    suzukiGenerator x y = fun s : ℝ ↦
      exp (-TauCeti.Lie.continuousCommutator ℝ (s • y))
        ((exp (-TauCeti.Lie.continuousCommutator ℝ (s • x)) - 1) y) := by rfl

@[simp, grind =]
theorem suzukiGenerator_apply (x y : A) (s : ℝ) :
    suzukiGenerator x y s =
      exp (-TauCeti.Lie.continuousCommutator ℝ (s • y))
        ((exp (-TauCeti.Lie.continuousCommutator ℝ (s • x)) - 1) y) := by rfl

/-- Suzuki's generator vanishes at `s = 0`. -/
theorem suzukiGenerator_zero (x y : A) : suzukiGenerator x y 0 = 0 := by
  simp

variable [CompleteSpace A]

/-- Explicit conjugation formula for Suzuki's generator:
`suzukiGenerator x y s = exp (-(s • y)) * exp (-(s • x)) * y * exp (s • x) * exp (s • y) - y`. -/
theorem suzukiGenerator_apply_eq (x y : A) (s : ℝ) :
    suzukiGenerator x y s =
      exp (-(s • y)) * exp (-(s • x)) * y * exp (s • x) * exp (s • y) - y := by
  let +nondep : NormedAlgebra ℚ A := TauCeti.normedAlgebraRatOfReal
  rw [suzukiGenerator_apply, sub_apply, one_apply_eq_self, map_sub,
    exp_neg_continuousCommutator_apply, exp_neg_continuousCommutator_apply,
    exp_neg_continuousCommutator_apply]
  have hy : exp (-(s • y)) * y * exp (s • y) = y := by
    rw [mul_assoc _ y _, (((Commute.refl y).smul_right s).exp_right).eq, ← mul_assoc,
      exp_neg_mul_exp_eq_one (𝕜 := ℝ) (s • y), one_mul]
  rw [hy]
  simp only [mul_assoc]

/-- Suzuki's generator is continuous in the integration parameter `s`. -/
theorem continuous_suzukiGenerator (x y : A) : Continuous (suzukiGenerator x y) := by
  let +nondep : NormedAlgebra ℚ A := TauCeti.normedAlgebraRatOfReal
  rw [funext (suzukiGenerator_apply_eq x y)]
  fun_prop

/-- **Suzuki's integral formula (quotient form).** The left Dyson series of `suzukiGenerator x y`
equals `exp (-(t • y)) * exp (-(t • x)) * exp (t • (x + y))`. -/
theorem dysonSeriesLeft_suzukiGenerator_eq (x y : A) (t : ℝ) :
    TauCeti.dysonSeriesLeft (suzukiGenerator x y) t =
      exp (-(t • y)) * exp (-(t • x)) * exp (t • (x + y)) := by
  let +nondep : NormedAlgebra ℚ A := TauCeti.normedAlgebraRatOfReal
  let G : ℝ → A := fun s ↦ exp (-(s • y)) * exp (-(s • x)) * exp (s • (x + y))
  have hG : ∀ s : ℝ, HasDerivAt G (suzukiGenerator x y s * G s) s := by
    intro s
    have hA : HasDerivAt (fun r : ℝ ↦ exp (-(r • y))) (-y * exp (-(s • y))) s := by
      simpa only [← smul_neg] using hasDerivAt_exp_smul_const' (-y) s
    have hB : HasDerivAt (fun r : ℝ ↦ exp (-(r • x))) (exp (-(s • x)) * (-x)) s := by
      simpa only [← smul_neg] using hasDerivAt_exp_smul_const (-x) s
    have hC : HasDerivAt (fun r : ℝ ↦ exp (r • (x + y))) ((x + y) * exp (s • (x + y))) s :=
      hasDerivAt_exp_smul_const' (x + y) s
    have hinv_xy : (exp (s • x) * exp (s • y)) * (exp (-(s • y)) * exp (-(s • x))) = 1 := by
      calc (exp (s • x) * exp (s • y)) * (exp (-(s • y)) * exp (-(s • x)))
          = exp (s • x) * (exp (s • y) * exp (-(s • y))) * exp (-(s • x)) := by noncomm_ring
        _ = 1 := by rw [exp_mul_exp_neg_eq_one (𝕜 := ℝ), mul_one, exp_mul_exp_neg_eq_one (𝕜 := ℝ)]
    refine ((hA.mul hB).mul hC).congr_deriv ?_
    rw [suzukiGenerator_apply_eq]
    dsimp only [G]
    calc
      (-y * exp (-(s • y)) * exp (-(s • x)) + exp (-(s • y)) * (exp (-(s • x)) * (-x))) *
            exp (s • (x + y)) +
          exp (-(s • y)) * exp (-(s • x)) * ((x + y) * exp (s • (x + y)))
          = (exp (-(s • y)) * exp (-(s • x)) * y *
              ((exp (s • x) * exp (s • y)) * (exp (-(s • y)) * exp (-(s • x)))) -
            y * (exp (-(s • y)) * exp (-(s • x)))) * exp (s • (x + y)) := by
            rw [hinv_xy, mul_one]; noncomm_ring
      _ = (exp (-(s • y)) * exp (-(s • x)) * y * exp (s • x) * exp (s • y) - y) *
            (exp (-(s • y)) * exp (-(s • x)) * exp (s • (x + y))) := by noncomm_ring
  simpa [G] using (TauCeti.eq_dysonSeriesLeft_mul (continuous_suzukiGenerator x y) hG t).symm

/-- **Suzuki's integral Zassenhaus formula (scaled).**
`exp (t • (x + y)) = exp (t • x) * exp (t • y) * TauCeti.dysonSeriesLeft (suzukiGenerator x y) t`.
-/
theorem exp_smul_add_eq_exp_mul_exp_mul_dysonSeriesLeft_suzuki (x y : A) (t : ℝ) :
    exp (t • (x + y)) =
      exp (t • x) * exp (t • y) * TauCeti.dysonSeriesLeft (suzukiGenerator x y) t := by
  rw [dysonSeriesLeft_suzukiGenerator_eq]
  calc
    exp (t • (x + y)) = (exp (t • x) * (exp (t • y) * exp (-(t • y))) * exp (-(t • x))) *
        exp (t • (x + y)) := by
      rw [exp_mul_exp_neg_eq_one (𝕜 := ℝ), mul_one, exp_mul_exp_neg_eq_one (𝕜 := ℝ), one_mul]
    _ = exp (t • x) * exp (t • y) * (exp (-(t • y)) * exp (-(t • x)) * exp (t • (x + y))) := by
      noncomm_ring

/-- **Suzuki's integral Zassenhaus formula (`t = 1`).**
`exp (x + y) = exp x * exp y * TauCeti.dysonSeriesLeft (suzukiGenerator x y) 1`. -/
theorem exp_add_eq_exp_mul_exp_mul_dysonSeriesLeft_suzuki (x y : A) :
    exp (x + y) = exp x * exp y * TauCeti.dysonSeriesLeft (suzukiGenerator x y) 1 := by
  simpa using exp_smul_add_eq_exp_mul_exp_mul_dysonSeriesLeft_suzuki x y 1

end Suzuki

/-! ### Glauber's central-commutator exponential formulas -/

section Glauber

variable {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]

private lemma exp_add_eq_right_of_commutator_commute {x y : A}
    (hx : x * (x * y - y * x) - (x * y - y * x) * x = 0)
    (hy : y * (x * y - y * x) - (x * y - y * x) * y = 0) :
    exp (x + y) = exp x * exp y * exp (-(2⁻¹ : 𝕜) • (x * y - y * x)) := by
  let : NormedAlgebra ℝ A := .restrictScalars ℝ 𝕜 A
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ 𝕜 A
  have : IsScalarTower ℝ 𝕜 A := .restrictScalars ℝ 𝕜 A
  set z : A := x * y - y * x
  have hgen : suzukiGenerator x y = fun s : ℝ ↦ (-(s : 𝕜)) • z := by
    ext s
    rw [suzukiGenerator_apply_eq, (algebraMap_smul 𝕜 s x).symm, (algebraMap_smul 𝕜 s y).symm]
    have hcomm_y : exp (-((s : 𝕜) • y)) * y * exp ((s : 𝕜) • y) = y := by
      have h0 := exp_neg_continuousCommutator_apply_of_commutator_eq
        (𝕜 := 𝕜) (μ := (0 : 𝕜)) (x := y) (y := y) (by simp) (s : 𝕜)
      rwa [exp_neg_continuousCommutator_apply, mul_zero, neg_zero, exp_zero,
        one_smul] at h0
    have h1 : exp (-((s : 𝕜) • y)) * exp (-((s : 𝕜) • x)) * y * exp ((s : 𝕜) • x) *
          exp ((s : 𝕜) • y) - y =
        exp (-TauCeti.Lie.continuousCommutator 𝕜 ((s : 𝕜) • y))
          ((exp (-TauCeti.Lie.continuousCommutator 𝕜 ((s : 𝕜) • x)) - 1) y) := by
      rw [sub_apply, one_apply_eq_self, map_sub, exp_neg_continuousCommutator_apply,
        exp_neg_continuousCommutator_apply, exp_neg_continuousCommutator_apply, hcomm_y]
      noncomm_ring
    have hstep := exp_neg_continuousCommutator_sub_one_apply_of_step (𝕜 := 𝕜)
      (x := x) (y := y) (z := z) (μ := (0 : 𝕜)) (TauCeti.Lie.continuousCommutator_apply 𝕜 x y)
      (by simp [TauCeti.Lie.continuousCommutator_apply, hx]) (s : 𝕜)
    have houter := exp_neg_continuousCommutator_apply_of_commutator_eq
      (𝕜 := 𝕜) (x := y) (y := z) (μ := (0 : 𝕜))
      (show y * z - z * y = (0 : 𝕜) • z by rw [hy, zero_smul]) (s : 𝕜)
    rw [h1, hstep, mul_zero, oneSubExpNegDivSelf_zero, mul_one, map_smul, houter,
      mul_zero, neg_zero, exp_zero, one_smul]
  have hint : ∫ s in (0 : ℝ)..1, -(s : 𝕜) = -(2⁻¹ : 𝕜) := by
    rw [intervalIntegral.integral_neg]
    have h := (RCLike.ofRealCLM (K := 𝕜)).intervalIntegral_comp_comm
      (continuous_id.intervalIntegrable (μ := volume) (0 : ℝ) 1)
    simp only [RCLike.ofRealCLM_apply, id_eq, integral_id, sub_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
    rw [h]; push_cast; ring
  have hf : Continuous fun s : ℝ ↦ -(s : 𝕜) := RCLike.continuous_ofReal.neg
  rw [exp_add_eq_exp_mul_exp_mul_dysonSeriesLeft_suzuki, hgen,
    dysonSeriesLeft_smul_eq_exp hf z 1, hint]

/-- **Glauber's formula.** Whenever `[x, y]` commutes with both `x` and `y`, all three right,
centered, and left Zassenhaus factorizations collapse to exponent `-(2⁻¹ : 𝕜) • [x, y]` and
`exp x * exp y = exp y * exp x * exp [x, y]`. -/
theorem exp_add_eq_of_commutator_commute {x y : A}
    (hx : x * (x * y - y * x) - (x * y - y * x) * x = 0)
    (hy : y * (x * y - y * x) - (x * y - y * x) * y = 0) :
    exp (x + y) = exp x * exp y * exp (-(2⁻¹ : 𝕜) • (x * y - y * x)) ∧
      exp (x + y) = exp x * exp (-(2⁻¹ : 𝕜) • (x * y - y * x)) * exp y ∧
      exp (x + y) = exp (-(2⁻¹ : 𝕜) • (x * y - y * x)) * exp x * exp y ∧
      exp x * exp y = exp y * exp x * exp (x * y - y * x) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ 𝕜 A
  set z : A := x * y - y * x
  have hR := exp_add_eq_right_of_commutator_commute (𝕜 := 𝕜) hx hy
  have hy_comm : exp y * exp (-(2⁻¹ : 𝕜) • z) = exp (-(2⁻¹ : 𝕜) • z) * exp y := by
    simpa using exp_mul_exp_smul_of_commutator_eq (𝕜 := 𝕜) (μ := (0 : 𝕜))
      (show y * z - z * y = (0 : 𝕜) • z by rw [hy, zero_smul]) (-(2⁻¹ : 𝕜))
  have hx_comm : exp x * exp (-(2⁻¹ : 𝕜) • z) = exp (-(2⁻¹ : 𝕜) • z) * exp x := by
    simpa using exp_mul_exp_smul_of_commutator_eq (𝕜 := 𝕜) (μ := (0 : 𝕜))
      (show x * z - z * x = (0 : 𝕜) • z by rw [hx, zero_smul]) (-(2⁻¹ : 𝕜))
  have hC : exp (x + y) = exp x * exp (-(2⁻¹ : 𝕜) • z) * exp y := by
    rw [hR, mul_assoc (exp x), hy_comm, ← mul_assoc]
  have hL : exp (x + y) = exp (-(2⁻¹ : 𝕜) • z) * exp x * exp y := by rw [hC, hx_comm]
  have hyx_z : y * x - x * y = -z := by dsimp only [z]; abel
  have hswap := exp_add_eq_right_of_commutator_commute (𝕜 := 𝕜) (x := y) (y := x)
    (by rw [hyx_z, show y * -z - -z * y = -(y * z - z * y) by noncomm_ring, hy, neg_zero])
    (by rw [hyx_z, show x * -z - -z * x = -(x * z - z * x) by noncomm_ring, hx, neg_zero])
  rw [add_comm y x, hyx_z, smul_neg, neg_smul, neg_neg, hR] at hswap
  have hmul := congrArg (· * exp ((2⁻¹ : 𝕜) • z)) hswap
  rw [mul_assoc (exp x * exp y), ← exp_add_smul, neg_add_cancel, zero_smul, exp_zero, mul_one,
    mul_assoc (exp y * exp x), ← exp_add_smul,
    show (2⁻¹ : 𝕜) + (2⁻¹ : 𝕜) = 1 by norm_num, one_smul] at hmul
  exact ⟨hR, hC, hL, hmul⟩

/-- **Central-commutator Glauber formula.** If `[x, y] = c • 1`, then
`exp (x + y) = exp x * exp y * exp (-(2⁻¹ : 𝕜) • [x, y])` together with centered, left, and
commutation forms. -/
theorem exp_add_eq_of_commutator_eq_smul_one {x y : A} {c : 𝕜}
    (h : x * y - y * x = c • 1) :
    exp (x + y) = exp x * exp y * exp (-(2⁻¹ : 𝕜) • (x * y - y * x)) ∧
      exp (x + y) = exp x * exp (-(2⁻¹ : 𝕜) • (x * y - y * x)) * exp y ∧
      exp (x + y) = exp (-(2⁻¹ : 𝕜) • (x * y - y * x)) * exp x * exp y ∧
      exp x * exp y = exp y * exp x * exp (x * y - y * x) :=
  exp_add_eq_of_commutator_commute
    (by rw [h, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, sub_self])
    (by rw [h, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, sub_self])

end Glauber

end NormedSpace

/-! ### Noncommutative `2 × 2` matrix check -/

namespace Matrix

section MatrixCheck

open scoped Matrix.Norms.Operator

private lemma exp_smul_of_sq_eq_zero {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {q : A} (hq : q ^ 2 = 0) (t : ℝ) :
    exp (t • q) = 1 + t • q := by
  let +nondep : NormedAlgebra ℚ A := TauCeti.normedAlgebraRatOfReal
  have hpow : ∀ n : ℕ, 2 ≤ n → q ^ n = 0 := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_add, hq, mul_zero]
  have htail : HasSum (fun n : ℕ ↦ ((n + 2)!⁻¹ : ℝ) • (t • q) ^ (n + 2)) (0 : A) := by
    have hzero : (fun n : ℕ ↦ ((n + 2)!⁻¹ : ℝ) • (t • q) ^ (n + 2)) = fun _ ↦ 0 := by
      funext n
      rw [smul_pow, hpow (n + 2) (by omega), smul_zero, smul_zero]
    rw [hzero]
    exact hasSum_zero
  have hfull : HasSum (fun n : ℕ ↦ (n !⁻¹ : ℝ) • (t • q) ^ n) (1 + t • q) := by
    rw [← hasSum_nat_add_iff' 2 (f := fun n : ℕ ↦ (n !⁻¹ : ℝ) • (t • q) ^ n)]
    simpa [Finset.sum_range_succ] using htail
  exact (exp_series_hasSum_exp' (𝕂 := ℝ) (t • q)).unique hfull

/-- Concrete noncommutative matrix evaluation on `Matrix (Fin 2) (Fin 2) ℝ` verifying the
commutator step, Hadamard identity, Suzuki generator, commuting Dyson collapse, and Suzuki
Zassenhaus factorization on `e₀₀` and `e₀₁`. -/
theorem suzukiGenerator_single_zero_zero_single_zero_one (s t : ℝ) :
    let x : Matrix (Fin 2) (Fin 2) ℝ := single 0 0 1
    let y : Matrix (Fin 2) (Fin 2) ℝ := single 0 1 1
    x * y - y * x = y ∧ y ≠ 0 ∧
      TauCeti.Lie.continuousCommutator ℝ x y = y ∧
      exp (TauCeti.Lie.continuousCommutator ℝ (t • x)) y = Real.exp t • y ∧
      NormedSpace.suzukiGenerator x y s = (Real.exp (-s) - 1) • y ∧
      TauCeti.dysonSeriesLeft (NormedSpace.suzukiGenerator x y) t =
        1 + (1 - Real.exp (-t) - t) • y ∧
      exp (t • (x + y)) = exp (t • x) * exp (t • y) * (1 + (1 - Real.exp (-t) - t) • y) := by
  dsimp only
  set x : Matrix (Fin 2) (Fin 2) ℝ := single 0 0 1
  set y : Matrix (Fin 2) (Fin 2) ℝ := single 0 1 1
  have hy2 : y ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [y, sq, Matrix.mul_apply, Matrix.single]
  have hxy_comm : x * y - y * x = y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [x, y, Matrix.mul_apply, Matrix.single]
  have hy_ne : y ≠ 0 := by
    intro h
    have := congrFun (congrFun h 0) 1
    simp [y, Matrix.single] at this
  have hcx : TauCeti.Lie.continuousCommutator ℝ x y = y := by
    simp [TauCeti.Lie.continuousCommutator_apply, hxy_comm]
  have hhad : exp (TauCeti.Lie.continuousCommutator ℝ (t • x)) y = Real.exp t • y := by
    have h := NormedSpace.exp_continuousCommutator_apply_of_commutator_eq
      (𝕜 := ℝ) (μ := (1 : ℝ)) (x := x) (y := y) (by rw [one_smul]; exact hxy_comm) t
    simpa [Real.exp_eq_exp_ℝ] using h
  have hgen (r : ℝ) : NormedSpace.suzukiGenerator x y r = (Real.exp (-r) - 1) • y := by
    have hstep := NormedSpace.exp_neg_continuousCommutator_sub_one_apply_of_step
      (𝕜 := ℝ) (μ := (1 : ℝ)) hcx (by rw [one_smul]; exact hcx) r
    have houter : exp (-TauCeti.Lie.continuousCommutator ℝ (r • y)) y = y := by
      have h0 := NormedSpace.exp_neg_continuousCommutator_apply_of_commutator_eq
        (𝕜 := ℝ) (μ := (0 : ℝ)) (x := y) (y := y) (by simp) r
      simpa only [mul_zero, neg_zero, exp_zero, one_smul] using h0
    have hcoeff : -r * oneSubExpNegDivSelf ℝ r = Real.exp (-r) - 1 := by
      rw [neg_mul, mul_oneSubExpNegDivSelf, Real.exp_eq_exp_ℝ]
      ring
    rw [NormedSpace.suzukiGenerator_apply, hstep, mul_one, map_smul, houter, hcoeff]
  have hdyson : TauCeti.dysonSeriesLeft (NormedSpace.suzukiGenerator x y) t =
      1 + (1 - Real.exp (-t) - t) • y := by
    have hfun : NormedSpace.suzukiGenerator x y = fun r : ℝ ↦ (Real.exp (-r) - 1) • y :=
      funext hgen
    have hint : ∫ r in (0 : ℝ)..t, (Real.exp (-r) - 1 : ℝ) = 1 - Real.exp (-t) - t := by
      have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun s : ℝ ↦ -Real.exp (-s) - s) (Real.exp (-r) - 1) r := fun r _ ↦
        (((hasDerivAt_neg r).exp.neg).fun_sub (hasDerivAt_id r)).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_exp.comp continuous_neg).sub continuous_const |>.intervalIntegrable 0 t)]
      simp; ring
    have hq : ((1 - Real.exp (-t) - t) • y) ^ 2 = 0 := by
      rw [smul_pow, hy2, smul_zero]
    have hdy := NormedSpace.dysonSeriesLeft_smul_const_eq_exp (𝕜 := ℝ)
      (f := fun r : ℝ ↦ Real.exp (-r) - 1) (by fun_prop) y t
    dsimp only at hdy
    rw [hfun, hdy, hint, ← one_smul ℝ ((1 - Real.exp (-t) - t) • y),
      exp_smul_of_sq_eq_zero hq 1, one_smul]
  have hfac : exp (t • (x + y)) =
      exp (t • x) * exp (t • y) * (1 + (1 - Real.exp (-t) - t) • y) := by
    rw [← hdyson]
    exact NormedSpace.exp_smul_add_eq_exp_mul_exp_mul_dysonSeriesLeft_suzuki x y t
  exact ⟨hxy_comm, hy_ne, hcx, hhad, hgen s, hdyson, hfac⟩

end MatrixCheck

end Matrix

end
