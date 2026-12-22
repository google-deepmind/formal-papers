module

public import Mathlib.NumberTheory.LSeries.HurwitzZeta

import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Lerch Theta Kernels and Weak/Strong Functional Equation Pairs

This module defines the parity-decomposed two-variable Lerch theta kernels `lerchEvenKernel` and
`lerchOddKernel`, their constant terms `lerchEvenConst`, the `WeakFEPair` instances
`lerchEvenFEPair` and `lerchOddFEPair`, and the uncompleted parity components `lerchPhiEven`,
`lerchPhiOdd`, and `lerchPhiIoc` on the fundamental domain $a \in (0, 1]$, together with their
holomorphy, $1$-periodicity in $x$, and Dirichlet series representations for $\mathrm{Re}(s) > 1$.

This serves as the reusable kernel/Mellin-FE layer supporting
`PaperLib.NumberTheory.LSeries.LerchFunctionalEquation`.

## Main declarations

- `LerchZeta.lerchEvenKernel`, `LerchZeta.lerchOddKernel`,
  `LerchZeta.lerchEvenConst`: two-variable Jacobi theta kernels and asymptotic constants.
- `LerchZeta.lerchCompletedEven`, `LerchZeta.lerchCompletedOdd`,
  `LerchZeta.lerchPhiEven`, `LerchZeta.lerchPhiOdd`,
  `LerchZeta.lerchPhiIoc`: completed and uncompleted parity components of the Lerch zeta function.
- `LerchZeta.lerchCompletedEven_one_sub`,
  `LerchZeta.lerchCompletedOdd_one_sub`, `LerchZeta.hasSum_lerchPhiIoc`,
  `LerchZeta.lerchPhiIoc_of_int`: Mellin functional equations, Dirichlet series on
  $\mathrm{Re}(s) > 1$, and agreement with `HurwitzZeta.hurwitzZeta` at integer frequencies.

## References

* Yuan He, *Reciprocity formulas for certain generalized Hardy-Berndt sums*, arXiv:2401.00774
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Real Set Filter MeasureTheory Asymptotics
open scoped Topology ComplexConjugate

namespace LerchZeta

/-- Even Lerch theta kernel $K_0(x, a; t) = e^{-\pi a^2 t} \theta(x + i a t, i t)$ for $t > 0$. -/
noncomputable def lerchEvenKernel (x a t : ℝ) : ℂ :=
  if t ≤ 0 then 0
  else Complex.exp (-(π : ℂ) * (a : ℂ) ^ 2 * (t : ℂ)) *
    jacobiTheta₂ ((x : ℂ) + (a : ℂ) * I * (t : ℂ)) (I * (t : ℂ))

/-- Odd Lerch theta kernel $K_1(x, a; t)$ for $t > 0$. -/
noncomputable def lerchOddKernel (x a t : ℝ) : ℂ :=
  if t ≤ 0 then 0
  else Complex.exp (-(π : ℂ) * (a : ℂ) ^ 2 * (t : ℂ)) *
    (jacobiTheta₂' ((x : ℂ) + (a : ℂ) * I * (t : ℂ)) (I * (t : ℂ)) / (2 * (π : ℂ) * I) +
      (a : ℂ) * jacobiTheta₂ ((x : ℂ) + (a : ℂ) * I * (t : ℂ)) (I * (t : ℂ)))

/-- Constant term $c_0(x, a)$ of `lerchEvenKernel x a` at $t \to \infty$. -/
noncomputable def lerchEvenConst (x a : ℝ) : ℂ :=
  let _ := Classical.propDecidable
  if ∃ n : ℤ, (n : ℝ) + a = 0 then
    Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (x : ℂ))
  else 0

@[simp, grind =]
lemma lerchEvenKernel_of_nonpos (x a : ℝ) {t : ℝ} (ht : t ≤ 0) :
    lerchEvenKernel x a t = 0 := by
  rw [lerchEvenKernel, ite_eq_left ht]

@[simp, grind =]
lemma lerchOddKernel_of_nonpos (x a : ℝ) {t : ℝ} (ht : t ≤ 0) :
    lerchOddKernel x a t = 0 := by
  rw [lerchOddKernel, ite_eq_left ht]

lemma lerchEvenConst_of_not_int (x : ℝ) {a : ℝ} (ha : ∀ n : ℤ, (n : ℝ) + a ≠ 0) :
    lerchEvenConst x a = 0 := by
  classical rw [lerchEvenConst, ite_eq_right (by push Not; exact ha)]

lemma lerchEvenConst_eq_ite_addCircle (x a : ℝ) :
    lerchEvenConst x a =
      if (a : UnitAddCircle) = 0 then
        Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (x : ℂ))
      else 0 := by
  classical
  have hiff : (∃ n : ℤ, (n : ℝ) + a = 0) ↔ (a : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨-n, by rw [zsmul_one]; push_cast; linarith⟩
    · rintro ⟨k, hk⟩
      rw [zsmul_one] at hk
      exact ⟨-k, by push_cast; linarith⟩
  simp only [lerchEvenConst, hiff]

lemma lerchEvenConst_of_int {x a : ℝ} {n : ℤ} (hn : (n : ℝ) + a = 0) :
    lerchEvenConst x a = Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (x : ℂ)) := by
  classical rw [lerchEvenConst, ite_eq_left ⟨n, hn⟩]

@[simp, grind =]
lemma lerchEvenConst_add_int (x : ℝ) (k : ℤ) (a : ℝ) :
    lerchEvenConst (x + (k : ℝ)) a = lerchEvenConst x a := by
  rw [lerchEvenConst_eq_ite_addCircle, lerchEvenConst_eq_ite_addCircle]
  split_ifs with ha
  · rw [AddCircle.coe_eq_zero_iff] at ha
    rcases ha with ⟨m, hm⟩
    rw [zsmul_one] at hm
    rw [← hm, show -2 * (π : ℂ) * I * ((m : ℝ) : ℂ) * ((x + (k : ℝ) : ℝ) : ℂ) =
        -2 * (π : ℂ) * I * ((m : ℝ) : ℂ) * (x : ℂ) +
          ((-(m * k) : ℤ) : ℂ) * (2 * (π : ℂ) * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rfl

private lemma jacobiTheta₂_add_intCast_left (z τ : ℂ) (k : ℤ) :
    jacobiTheta₂ (z + (k : ℤ)) τ = jacobiTheta₂ z τ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, jacobiTheta₂_add_left, ih]
  | pred k ih =>
    have h1 := (jacobiTheta₂_add_left ((z + ((-k : ℤ) : ℂ)) - 1) τ).symm
    rw [sub_add_cancel] at h1
    rw [Int.cast_sub, Int.cast_one, show z + (((-(k : ℤ) : ℤ) : ℂ) - 1) =
      (z + ((-k : ℤ) : ℂ)) - 1 by push_cast; ring, h1, ih]

private lemma jacobiTheta₂'_add_intCast_left (z τ : ℂ) (k : ℤ) :
    jacobiTheta₂' (z + (k : ℤ)) τ = jacobiTheta₂' z τ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, jacobiTheta₂'_add_left, ih]
  | pred k ih =>
    have h1 := (jacobiTheta₂'_add_left ((z + ((-k : ℤ) : ℂ)) - 1) τ).symm
    rw [sub_add_cancel] at h1
    rw [Int.cast_sub, Int.cast_one, show z + (((-(k : ℤ) : ℤ) : ℂ) - 1) =
      (z + ((-k : ℤ) : ℂ)) - 1 by push_cast; ring, h1, ih]

@[simp, grind =]
lemma lerchEvenKernel_add_int (x : ℝ) (k : ℤ) (a t : ℝ) :
    lerchEvenKernel (x + (k : ℝ)) a t = lerchEvenKernel x a t := by
  by_cases ht : t ≤ 0
  · simp [lerchEvenKernel, ht]
  · rw [lerchEvenKernel, lerchEvenKernel, ite_eq_right ht, ite_eq_right ht,
      show (((x + (k : ℝ) : ℝ) : ℂ) + (a : ℂ) * I * (t : ℂ)) =
        ((x : ℂ) + (a : ℂ) * I * (t : ℂ)) + (k : ℤ) by push_cast; ring,
      jacobiTheta₂_add_intCast_left]

@[simp, grind =]
lemma lerchOddKernel_add_int (x : ℝ) (k : ℤ) (a t : ℝ) :
    lerchOddKernel (x + (k : ℝ)) a t = lerchOddKernel x a t := by
  by_cases ht : t ≤ 0
  · simp [lerchOddKernel, ht]
  · rw [lerchOddKernel, lerchOddKernel, ite_eq_right ht, ite_eq_right ht,
      show (((x + (k : ℝ) : ℝ) : ℂ) + (a : ℂ) * I * (t : ℂ)) =
        ((x : ℂ) + (a : ℂ) * I * (t : ℂ)) + (k : ℤ) by push_cast; ring,
      jacobiTheta₂_add_intCast_left, jacobiTheta₂'_add_intCast_left]

private lemma lerchEvenKernel_of_int {x : ℝ} {k : ℤ} (hx : x = k) (a t : ℝ) :
    lerchEvenKernel x a t = (HurwitzZeta.evenKernel (a : UnitAddCircle) t : ℂ) := by
  subst hx
  rcases le_or_gt t 0 with ht | ht
  · rw [lerchEvenKernel, ite_eq_left ht, HurwitzZeta.evenKernel_undef _ ht, ofReal_zero]
  · rw [← zero_add (k : ℝ), lerchEvenKernel_add_int 0 k a t, lerchEvenKernel,
      ite_eq_right ht.not_ge]
    simpa [mul_assoc] using (HurwitzZeta.evenKernel_def a t).symm

private lemma lerchOddKernel_of_int {x : ℝ} {k : ℤ} (hx : x = k) (a t : ℝ) :
    lerchOddKernel x a t = (HurwitzZeta.oddKernel (a : UnitAddCircle) t : ℂ) := by
  subst hx
  rcases le_or_gt t 0 with ht | ht
  · rw [lerchOddKernel, ite_eq_left ht, HurwitzZeta.oddKernel_undef _ ht, ofReal_zero]
  · rw [← zero_add (k : ℝ), lerchOddKernel_add_int 0 k a t, lerchOddKernel,
      ite_eq_right ht.not_ge]
    simpa [mul_assoc] using (HurwitzZeta.oddKernel_def' a t).symm

lemma hasSum_int_lerchEvenKernel (x a : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ ↦ Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ)) *
      (rexp (-π * ((n : ℝ) + a) ^ 2 * t) : ℂ)) (lerchEvenKernel x a t) := by
  rw [lerchEvenKernel, ite_eq_right ht.not_ge]
  have hτ : 0 < (I * (t : ℂ)).im := by simpa using ht
  have hterm : ∀ n : ℤ,
      Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ)) *
        (rexp (-π * ((n : ℝ) + a) ^ 2 * t) : ℂ) =
      Complex.exp (-(π : ℂ) * (a : ℂ) ^ 2 * (t : ℂ)) *
        jacobiTheta₂_term n ((x : ℂ) + (a : ℂ) * I * (t : ℂ)) (I * (t : ℂ)) := fun n ↦ by
    rw [jacobiTheta₂_term, ofReal_exp, ← Complex.exp_add]
    push_cast
    have hexp_eq :
        2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ) + -(π : ℂ) * ((n : ℂ) + (a : ℂ)) ^ 2 * (t : ℂ) =
        -(π : ℂ) * (a : ℂ) ^ 2 * (t : ℂ) +
          (2 * (π : ℂ) * I * (n : ℂ) * ((x : ℂ) + (a : ℂ) * I * (t : ℂ)) +
            (π : ℂ) * I * (n : ℂ) ^ 2 * (I * (t : ℂ))) := by
      calc 2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ) + -(π : ℂ) * ((n : ℂ) + (a : ℂ)) ^ 2 * (t : ℂ)
          = -(π : ℂ) * (a : ℂ) ^ 2 * (t : ℂ) +
              (2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ) +
                (2 * (π : ℂ) * (n : ℂ) * (a : ℂ) * (t : ℂ) +
                  (π : ℂ) * (n : ℂ) ^ 2 * (t : ℂ)) * I ^ 2) := by
            rw [I_sq]; ring
        _ = _ := by ring
    rw [← Complex.exp_add]
    exact congrArg Complex.exp hexp_eq
  simpa only [hterm] using (hasSum_jacobiTheta₂_term _ hτ).mul_left _

lemma hasSum_int_lerchOddKernel (x a : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ ↦ (((n : ℝ) + a : ℝ) : ℂ) *
      Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ)) *
      (rexp (-π * ((n : ℝ) + a) ^ 2 * t) : ℂ)) (lerchOddKernel x a t) := by
  rw [lerchOddKernel, ite_eq_right ht.not_ge]
  have hτ : 0 < (I * (t : ℂ)).im := by simpa using ht
  have h1 := hasSum_jacobiTheta₂_term ((x : ℂ) + (a : ℂ) * I * (t : ℂ)) hτ
  have h2 := hasSum_jacobiTheta₂'_term ((x : ℂ) + (a : ℂ) * I * (t : ℂ)) hτ
  refine (((h2.div_const (2 * (π : ℂ) * I)).add (h1.mul_left (a : ℂ))).mul_left
    (Complex.exp (-(π : ℂ) * (a : ℂ) ^ 2 * (t : ℂ)))).congr_fun fun n ↦ ?_
  rw [jacobiTheta₂'_term]
  have hdiv : 2 * (π : ℂ) * I * (n : ℂ) *
      jacobiTheta₂_term n ((x : ℂ) + (a : ℂ) * I * (t : ℂ)) (I * (t : ℂ)) /
      (2 * (π : ℂ) * I) =
      (n : ℂ) * jacobiTheta₂_term n ((x : ℂ) + (a : ℂ) * I * (t : ℂ)) (I * (t : ℂ)) := by
    rw [mul_assoc (2 * (π : ℂ) * I), mul_div_cancel_left₀ _ two_pi_I_ne_zero]
  rw [hdiv, ← add_mul, jacobiTheta₂_term, ofReal_exp]
  have hexp_eq :
      -(π : ℂ) * (a : ℂ) ^ 2 * (t : ℂ) +
        (2 * (π : ℂ) * I * (n : ℂ) * ((x : ℂ) + (a : ℂ) * I * (t : ℂ)) +
          (π : ℂ) * I * (n : ℂ) ^ 2 * (I * (t : ℂ))) =
      2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ) + -(π : ℂ) * ((n : ℂ) + (a : ℂ)) ^ 2 * (t : ℂ) := by
    calc -(π : ℂ) * (a : ℂ) ^ 2 * (t : ℂ) +
          (2 * (π : ℂ) * I * (n : ℂ) * ((x : ℂ) + (a : ℂ) * I * (t : ℂ)) +
            (π : ℂ) * I * (n : ℂ) ^ 2 * (I * (t : ℂ)))
        = -(π : ℂ) * (a : ℂ) ^ 2 * (t : ℂ) +
            2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ) +
            (2 * (π : ℂ) * (n : ℂ) * (a : ℂ) * (t : ℂ) + (π : ℂ) * (n : ℂ) ^ 2 * (t : ℂ)) *
              I ^ 2 := by ring
      _ = _ := by rw [I_sq]; ring
  calc (((n : ℝ) + a : ℝ) : ℂ) * Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ)) *
        Complex.exp (((-π * ((n : ℝ) + a) ^ 2 * t : ℝ) : ℂ))
      = ((n : ℂ) + (a : ℂ)) *
          (Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ)) *
            Complex.exp (-(π : ℂ) * ((n : ℂ) + (a : ℂ)) ^ 2 * (t : ℂ))) := by
        push_cast; rw [mul_assoc]
    _ = ((n : ℂ) + (a : ℂ)) *
          Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ) +
            -(π : ℂ) * ((n : ℂ) + (a : ℂ)) ^ 2 * (t : ℂ)) := by rw [← Complex.exp_add]
    _ = Complex.exp (-(π : ℂ) * (a : ℂ) ^ 2 * (t : ℂ)) *
          (((n : ℂ) + (a : ℂ)) *
            Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * ((x : ℂ) + (a : ℂ) * I * (t : ℂ)) +
              (π : ℂ) * I * (n : ℂ) ^ 2 * (I * (t : ℂ)))) := by
        rw [← hexp_eq, Complex.exp_add]; ring

private lemma hasSum_int_lerchEvenKernel₀ (x a : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ ↦ if (n : ℝ) + a = 0 then (0 : ℂ)
      else Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ)) *
        (rexp (-π * ((n : ℝ) + a) ^ 2 * t) : ℂ))
      (lerchEvenKernel x a t - lerchEvenConst x a) := by
  classical
  by_cases ha : ∃ n : ℤ, (n : ℝ) + a = 0
  · rcases ha with ⟨m, hm⟩
    have hm' : a = -(m : ℝ) := eq_neg_of_add_eq_zero_right hm
    have huniq : ∀ n : ℤ, (n : ℝ) + a = 0 ↔ n = m := fun n ↦ by
      rw [hm']; constructor <;> intro h
      · exact Int.cast_injective (by linarith : (n : ℝ) = (m : ℝ))
      · subst h; ring
    simp_rw [huniq]
    rw [lerchEvenConst_of_int hm]
    have hval : Complex.exp (2 * (π : ℂ) * I * (m : ℂ) * (x : ℂ)) *
        (rexp (-π * ((m : ℝ) + a) ^ 2 * t) : ℂ) =
        Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (x : ℂ)) := by
      rw [hm, zero_pow two_ne_zero, mul_zero, zero_mul, Real.exp_zero, ofReal_one,
        mul_one, hm']
      push_cast; ring_nf
    simpa only [hval] using hasSum_ite_sub_hasSum (hasSum_int_lerchEvenKernel x a ht) m
  · have ha' : ∀ n : ℤ, (n : ℝ) + a ≠ 0 := by push Not at ha; exact ha
    rw [lerchEvenConst_of_not_int x ha', sub_zero]
    simpa [ha'] using hasSum_int_lerchEvenKernel x a ht

lemma continuousOn_lerchEvenKernel (x a : ℝ) : ContinuousOn (lerchEvenKernel x a) (Ioi 0) := by
  intro t (ht : 0 < t)
  have hcont : ContinuousAt (fun u : ℝ ↦
      Complex.exp (-(π : ℂ) * (a : ℂ) ^ 2 * (u : ℂ)) *
        jacobiTheta₂ ((x : ℂ) + (a : ℂ) * I * (u : ℂ)) (I * (u : ℂ))) t := by
    refine ContinuousAt.mul (by fun_prop) ?_
    exact (continuousAt_jacobiTheta₂ _ (by simpa using ht)).comp
      (f := fun u : ℝ ↦ ((x : ℂ) + (a : ℂ) * I * (u : ℂ), I * (u : ℂ))) (by fun_prop)
  refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_
    (by rw [lerchEvenKernel, ite_eq_right ht.not_ge])
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  rw [lerchEvenKernel, ite_eq_right hu.not_ge]

lemma continuousOn_lerchOddKernel (x a : ℝ) : ContinuousOn (lerchOddKernel x a) (Ioi 0) := by
  intro t (ht : 0 < t)
  have hcont : ContinuousAt (fun u : ℝ ↦
      Complex.exp (-(π : ℂ) * (a : ℂ) ^ 2 * (u : ℂ)) *
        (jacobiTheta₂' ((x : ℂ) + (a : ℂ) * I * (u : ℂ)) (I * (u : ℂ)) / (2 * (π : ℂ) * I) +
          (a : ℂ) * jacobiTheta₂ ((x : ℂ) + (a : ℂ) * I * (u : ℂ)) (I * (u : ℂ)))) t := by
    refine ContinuousAt.mul (by fun_prop) (ContinuousAt.add ?_ ?_)
    · refine ContinuousAt.div_const ?_ _
      exact (continuousAt_jacobiTheta₂' _ (by simpa using ht)).comp
        (f := fun u : ℝ ↦ ((x : ℂ) + (a : ℂ) * I * (u : ℂ), I * (u : ℂ))) (by fun_prop)
    · refine continuousAt_const.mul ?_
      exact (continuousAt_jacobiTheta₂ _ (by simpa using ht)).comp
        (f := fun u : ℝ ↦ ((x : ℂ) + (a : ℂ) * I * (u : ℂ), I * (u : ℂ))) (by fun_prop)
  refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_
    (by rw [lerchOddKernel, ite_eq_right ht.not_ge])
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  rw [lerchOddKernel, ite_eq_right hu.not_ge]

private lemma lerch_kernel_exp_aux (x a : ℝ) {t : ℝ} (ht : 0 < t) :
    Complex.exp (-(π : ℂ) * (a : ℂ) ^ 2 * ((1 / t : ℝ) : ℂ)) *
      Complex.exp (-(π : ℂ) * I * ((x : ℂ) + (a : ℂ) * I * ((1 / t : ℝ) : ℂ)) ^ 2 /
        (I * ((1 / t : ℝ) : ℂ))) =
    Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (x : ℂ)) *
      Complex.exp (-(π : ℂ) * (x : ℂ) ^ 2 * (t : ℂ)) := by
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast
  field_simp [ht.ne', I_ne_zero]
  calc -(a : ℂ) ^ 2 + -((t : ℂ) * (x : ℂ) + (a : ℂ) * I) ^ 2
      = -(a : ℂ) ^ 2 - (t : ℂ) ^ 2 * (x : ℂ) ^ 2 - 2 * (t : ℂ) * (x : ℂ) * (a : ℂ) * I -
          (a : ℂ) ^ 2 * I ^ 2 := by ring
    _ = (t : ℂ) * (x : ℂ) * (-((a : ℂ) * I * 2) + -((t : ℂ) * (x : ℂ))) := by
        rw [I_sq]; ring

private lemma lerch_kernel_sqrt_aux {t : ℝ} (ht : 0 < t) :
    1 / (-I * (I * ((1 / t : ℝ) : ℂ))) ^ (1 / 2 : ℂ) = ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
  have ht1 : 0 < 1 / t := one_div_pos.mpr ht
  have hpow : -I * (I * ((1 / t : ℝ) : ℂ)) = ((1 / t : ℝ) : ℂ) := by
    rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  rw [hpow, show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    ← ofReal_cpow ht1.le, one_div, one_div, Real.inv_rpow ht.le, ofReal_inv, inv_inv]

private lemma lerch_kernel_z_div_aux (x a : ℝ) {t : ℝ} (ht : 0 < t) :
    ((x : ℂ) + (a : ℂ) * I * ((1 / t : ℝ) : ℂ)) / (I * ((1 / t : ℝ) : ℂ)) =
      -(((-a : ℝ) : ℂ) + (x : ℂ) * I * (t : ℂ)) := by
  push_cast
  field_simp [ht.ne', I_ne_zero]
  rw [show I * (-((a : ℂ)) + (x : ℂ) * I * (t : ℂ)) =
      (x : ℂ) * (t : ℂ) * I ^ 2 - (a : ℂ) * I by ring, I_sq]
  ring

/-- Pointwise modular inversion formula for the even Lerch theta kernel: for all
$x, a \in \mathbb{R}$ and $t > 0$,
$K_0(x, a; 1 / t) = e^{-2\pi i a x}\,t^{1/2}\,K_0(-a, x; t)$. -/
theorem lerchEvenKernel_functional_equation (x a : ℝ) {t : ℝ} (ht : 0 < t) :
    lerchEvenKernel x a (1 / t) =
      Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (x : ℂ)) *
        ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * lerchEvenKernel (-a) x t := by
  have ht1 : 0 < 1 / t := one_div_pos.mpr ht
  rw [lerchEvenKernel, ite_eq_right ht1.not_ge, lerchEvenKernel, ite_eq_right ht.not_ge]
  set z : ℂ := (x : ℂ) + (a : ℂ) * I * ((1 / t : ℝ) : ℂ)
  set τ : ℂ := I * ((1 / t : ℝ) : ℂ)
  have h1 : -1 / τ = I * (t : ℂ) := by
    dsimp only [τ]; push_cast
    rw [one_div, div_eq_mul_inv, mul_inv, inv_I, inv_inv]; ring
  rw [jacobiTheta₂_functional_equation z τ, h1, lerch_kernel_z_div_aux x a ht,
    jacobiTheta₂_neg_left, lerch_kernel_sqrt_aux ht]
  have h4 := lerch_kernel_exp_aux x a ht
  calc Complex.exp (-(π : ℂ) * (a : ℂ) ^ 2 * ((1 / t : ℝ) : ℂ)) *
        (((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-(π : ℂ) * I * z ^ 2 / τ) *
          jacobiTheta₂ (((-a : ℝ) : ℂ) + (x : ℂ) * I * (t : ℂ)) (I * (t : ℂ)))
      = ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          (Complex.exp (-(π : ℂ) * (a : ℂ) ^ 2 * ((1 / t : ℝ) : ℂ)) *
            Complex.exp (-(π : ℂ) * I * z ^ 2 / τ)) *
          jacobiTheta₂ (((-a : ℝ) : ℂ) + (x : ℂ) * I * (t : ℂ)) (I * (t : ℂ)) := by ring
    _ = ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          (Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (x : ℂ)) *
            Complex.exp (-(π : ℂ) * (x : ℂ) ^ 2 * (t : ℂ))) *
          jacobiTheta₂ (((-a : ℝ) : ℂ) + (x : ℂ) * I * (t : ℂ)) (I * (t : ℂ)) := by
          rw [show Complex.exp (-(π : ℂ) * (a : ℂ) ^ 2 * ((1 / t : ℝ) : ℂ)) *
              Complex.exp (-(π : ℂ) * I * z ^ 2 / τ) =
              Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (x : ℂ)) *
                Complex.exp (-(π : ℂ) * (x : ℂ) ^ 2 * (t : ℂ)) from h4]
    _ = _ := by push_cast; ring

/-- Pointwise modular inversion formula for the odd Lerch theta kernel: for all
$x, a \in \mathbb{R}$ and $t > 0$,
$K_1(x, a; 1 / t) = i\,e^{-2\pi i a x}\,t^{3/2}\,K_1(-a, x; t)$. -/
theorem lerchOddKernel_functional_equation (x a : ℝ) {t : ℝ} (ht : 0 < t) :
    lerchOddKernel x a (1 / t) =
      I * Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (x : ℂ)) *
        ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) * lerchOddKernel (-a) x t := by
  have ht1 : 0 < 1 / t := one_div_pos.mpr ht
  rw [lerchOddKernel, ite_eq_right ht1.not_ge, lerchOddKernel, ite_eq_right ht.not_ge]
  set z : ℂ := (x : ℂ) + (a : ℂ) * I * ((1 / t : ℝ) : ℂ)
  set τ : ℂ := I * ((1 / t : ℝ) : ℂ)
  have h1 : -1 / τ = I * (t : ℂ) := by
    dsimp only [τ]; push_cast
    rw [one_div, div_eq_mul_inv, mul_inv, inv_I, inv_inv]; ring
  have ht32 : ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) = ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (t : ℂ) := by
    rw [← ofReal_mul, ← Real.rpow_add_one ht.ne']; norm_num
  set w : ℂ := ((-a : ℝ) : ℂ) + (x : ℂ) * I * (t : ℂ)
  rw [jacobiTheta₂'_functional_equation z τ, jacobiTheta₂_functional_equation z τ,
    h1, lerch_kernel_z_div_aux x a ht, jacobiTheta₂_neg_left, jacobiTheta₂'_neg_left,
    lerch_kernel_sqrt_aux ht]
  have hexp_pull :
      Complex.exp (-(π : ℂ) * (a : ℂ) ^ 2 * ((1 / t : ℝ) : ℂ)) *
        (((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-(π : ℂ) * I * z ^ 2 / τ) / τ *
            (-jacobiTheta₂' w (I * (t : ℂ)) - 2 * (π : ℂ) * I * z * jacobiTheta₂ w (I * (t : ℂ))) /
            (2 * (π : ℂ) * I) +
          (a : ℂ) *
            (((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-(π : ℂ) * I * z ^ 2 / τ) *
              jacobiTheta₂ w (I * (t : ℂ)))) =
      (Complex.exp (-(π : ℂ) * (a : ℂ) ^ 2 * ((1 / t : ℝ) : ℂ)) *
        Complex.exp (-(π : ℂ) * I * z ^ 2 / τ)) *
        ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        ((-jacobiTheta₂' w (I * (t : ℂ)) - 2 * (π : ℂ) * I * z * jacobiTheta₂ w (I * (t : ℂ))) /
            (τ * (2 * (π : ℂ) * I)) +
          (a : ℂ) * jacobiTheta₂ w (I * (t : ℂ))) := by
    ring
  rw [hexp_pull]
  have h4 := lerch_kernel_exp_aux x a ht
  rw [show Complex.exp (-(π : ℂ) * (a : ℂ) ^ 2 * ((1 / t : ℝ) : ℂ)) *
      Complex.exp (-(π : ℂ) * I * z ^ 2 / τ) =
      Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (x : ℂ)) *
        Complex.exp (-(π : ℂ) * (x : ℂ) ^ 2 * (t : ℂ)) from h4, ht32]
  have hlin :
      (-jacobiTheta₂' w (I * (t : ℂ)) - 2 * (π : ℂ) * I * z * jacobiTheta₂ w (I * (t : ℂ))) /
          (τ * (2 * (π : ℂ) * I)) +
        (a : ℂ) * jacobiTheta₂ w (I * (t : ℂ)) =
      I * (t : ℂ) *
        (jacobiTheta₂' w (I * (t : ℂ)) / (2 * (π : ℂ) * I) +
          (x : ℂ) * jacobiTheta₂ w (I * (t : ℂ))) := by
    dsimp only [z, τ]; push_cast
    field_simp [ht.ne', I_ne_zero, Real.pi_ne_zero]
    calc -((t : ℂ) * jacobiTheta₂' w (I * (t : ℂ))) -
          I * 2 * (π : ℂ) * ((t : ℂ) * (x : ℂ) + I * (a : ℂ)) * jacobiTheta₂ w (I * (t : ℂ)) +
          I ^ 2 * 2 * (π : ℂ) * (a : ℂ) * jacobiTheta₂ w (I * (t : ℂ))
        = -((t : ℂ) * jacobiTheta₂' w (I * (t : ℂ))) -
            I * 2 * (π : ℂ) * (t : ℂ) * (x : ℂ) * jacobiTheta₂ w (I * (t : ℂ)) := by ring
      _ = I ^ 2 * (t : ℂ) *
            (jacobiTheta₂' w (I * (t : ℂ)) +
              I * 2 * (π : ℂ) * (x : ℂ) * jacobiTheta₂ w (I * (t : ℂ))) := by
          rw [I_sq]; ring
  rw [hlin]; ring

lemma isBigO_atTop_lerchEvenKernel_sub (x a : ℝ) :
    ∀ r : ℝ, (fun t : ℝ ↦ lerchEvenKernel x a t - lerchEvenConst x a) =O[atTop] (· ^ r) := by
  intro r
  obtain ⟨p, hp, hp'⟩ := HurwitzKernelBounds.isBigO_atTop_F_int_zero_sub (a : UnitAddCircle)
  have hle : (fun t : ℝ ↦ lerchEvenKernel x a t - lerchEvenConst x a) =O[atTop]
      (fun t : ℝ ↦ HurwitzKernelBounds.F_int 0 (a : UnitAddCircle) t -
        if (a : UnitAddCircle) = 0 then (1 : ℝ) else 0) := by
    refine Eventually.isBigO ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have hF : HurwitzKernelBounds.F_int 0 (a : UnitAddCircle) t -
        (if (a : UnitAddCircle) = 0 then (1 : ℝ) else 0) =
        ∑' n : ℤ, if (n : ℝ) + a = 0 then (0 : ℝ) else rexp (-π * ((n : ℝ) + a) ^ 2 * t) := by
      have h1 := HurwitzZeta.hasSum_int_evenKernel₀ a ht
      have h2 := HurwitzZeta.hasSum_int_evenKernel a ht
      have hev : HurwitzZeta.evenKernel (a : UnitAddCircle) t =
          HurwitzKernelBounds.F_int 0 (a : UnitAddCircle) t := by
        rw [← h2.tsum_eq]
        simp [HurwitzKernelBounds.F_int, HurwitzKernelBounds.f_int]
      rw [← hev, ← h1.tsum_eq]
    rw [hF, ← (hasSum_int_lerchEvenKernel₀ x a ht).tsum_eq]
    have hterm_norm : ∀ n : ℤ,
        ‖if (n : ℝ) + a = 0 then (0 : ℂ)
          else Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ)) *
            (rexp (-π * ((n : ℝ) + a) ^ 2 * t) : ℂ)‖ =
          if (n : ℝ) + a = 0 then (0 : ℝ) else rexp (-π * ((n : ℝ) + a) ^ 2 * t) := fun n ↦ by
      split_ifs
      · simp
      · rw [norm_mul, show 2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ) =
            ((2 * π * n * x : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_of_nonneg
          (exp_pos _).le]
    have hsum_real : Summable
        (fun n : ℤ ↦ if (n : ℝ) + a = 0 then (0 : ℝ) else rexp (-π * ((n : ℝ) + a) ^ 2 * t)) :=
      (HurwitzKernelBounds.summable_f_int 0 a ht).of_nonneg_of_le
        (fun _ ↦ by split_ifs <;> positivity) fun n ↦ by
        split_ifs
        · rw [HurwitzKernelBounds.f_int]; positivity
        · simp [HurwitzKernelBounds.f_int]
    have hsum_norm : Summable (fun n : ℤ ↦
        ‖if (n : ℝ) + a = 0 then (0 : ℂ)
          else Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ)) *
            (rexp (-π * ((n : ℝ) + a) ^ 2 * t) : ℂ)‖) := by
      simp_rw [hterm_norm]; exact hsum_real
    exact (norm_tsum_le_tsum_norm hsum_norm).trans
      (hsum_norm.tsum_le_tsum (fun n ↦ (hterm_norm n).le) hsum_real)
  exact (hle.trans hp').trans (isLittleO_exp_neg_mul_rpow_atTop hp r).isBigO

lemma isBigO_atTop_lerchOddKernel (x a : ℝ) :
    ∀ r : ℝ, lerchOddKernel x a =O[atTop] (· ^ r) := by
  intro r
  obtain ⟨p, hp, hp'⟩ := HurwitzKernelBounds.isBigO_atTop_F_int_one (a : UnitAddCircle)
  have hle : lerchOddKernel x a =O[atTop] (HurwitzKernelBounds.F_int 1 (a : UnitAddCircle)) := by
    refine Eventually.isBigO ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have hF : HurwitzKernelBounds.F_int 1 (a : UnitAddCircle) t =
        ∑' n : ℤ, |(n : ℝ) + a| * rexp (-π * ((n : ℝ) + a) ^ 2 * t) := by
      simp [HurwitzKernelBounds.F_int, HurwitzKernelBounds.f_int]
    rw [hF, ← (hasSum_int_lerchOddKernel x a ht).tsum_eq]
    have hterm_norm : ∀ n : ℤ,
        ‖(((n : ℝ) + a : ℝ) : ℂ) * Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ)) *
          (rexp (-π * ((n : ℝ) + a) ^ 2 * t) : ℂ)‖ =
        |(n : ℝ) + a| * rexp (-π * ((n : ℝ) + a) ^ 2 * t) := fun n ↦ by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show 2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ) = ((2 * π * n * x : ℝ) : ℂ) * I by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (exp_pos _).le]
    have hsum1 : Summable (fun n : ℤ ↦ |(n : ℝ) + a| * rexp (-π * ((n : ℝ) + a) ^ 2 * t)) :=
      (HurwitzKernelBounds.summable_f_int 1 a ht).congr fun n ↦ by simp [HurwitzKernelBounds.f_int]
    have hsum_norm : Summable (fun n : ℤ ↦
        ‖(((n : ℝ) + a : ℝ) : ℂ) * Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ)) *
          (rexp (-π * ((n : ℝ) + a) ^ 2 * t) : ℂ)‖) := by
      simp_rw [hterm_norm]; exact hsum1
    exact (norm_tsum_le_tsum_norm hsum_norm).trans
      (hsum_norm.tsum_le_tsum (fun n ↦ (hterm_norm n).le) hsum1)
  exact (hle.trans hp').trans (isLittleO_exp_neg_mul_rpow_atTop hp r).isBigO

/-- Weak Mellin functional-equation pair for the even Lerch theta kernel. -/
noncomputable def lerchEvenFEPair (x a : ℝ) : WeakFEPair ℂ where
  f := lerchEvenKernel x a
  g := lerchEvenKernel (-a) x
  hf_int := (continuousOn_lerchEvenKernel x a).locallyIntegrableOn measurableSet_Ioi
  hg_int := (continuousOn_lerchEvenKernel (-a) x).locallyIntegrableOn measurableSet_Ioi
  k := 1 / 2
  hk := one_half_pos
  ε := Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (x : ℂ))
  hε := Complex.exp_ne_zero _
  f₀ := lerchEvenConst x a
  g₀ := lerchEvenConst (-a) x
  hf_top := isBigO_atTop_lerchEvenKernel_sub x a
  hg_top := isBigO_atTop_lerchEvenKernel_sub (-a) x
  h_feq t ht := by rw [smul_eq_mul, lerchEvenKernel_functional_equation x a ht]

/-- Strong Mellin functional-equation pair for the odd Lerch theta kernel. -/
noncomputable def lerchOddFEPair (x a : ℝ) : WeakFEPair ℂ where
  f := lerchOddKernel x a
  g := lerchOddKernel (-a) x
  hf_int := (continuousOn_lerchOddKernel x a).locallyIntegrableOn measurableSet_Ioi
  hg_int := (continuousOn_lerchOddKernel (-a) x).locallyIntegrableOn measurableSet_Ioi
  k := 3 / 2
  hk := by norm_num
  ε := I * Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (x : ℂ))
  hε := mul_ne_zero I_ne_zero (Complex.exp_ne_zero _)
  f₀ := 0
  g₀ := 0
  hf_top r := by simpa only [sub_zero] using isBigO_atTop_lerchOddKernel x a r
  hg_top r := by simpa only [sub_zero] using isBigO_atTop_lerchOddKernel (-a) x r
  h_feq t ht := by rw [smul_eq_mul, lerchOddKernel_functional_equation x a ht]

lemma isStrong_lerchOddFEPair (x a : ℝ) : IsStrongFEPair (lerchOddFEPair x a) where
  hf₀ := rfl
  hg₀ := rfl

/-- Completed even Lerch zeta function $\Lambda_0(x, a; s)$. -/
noncomputable def lerchCompletedEven (x a : ℝ) (s : ℂ) : ℂ :=
  (lerchEvenFEPair x a).Λ (s / 2) / 2

/-- Completed odd Lerch zeta function $\Lambda_1(x, a; s)$. -/
noncomputable def lerchCompletedOdd (x a : ℝ) (s : ℂ) : ℂ :=
  (lerchOddFEPair x a).Λ ((s + 1) / 2) / 2

/-- Uncompleted even Lerch parity component $\Phi_0(x, a; s)$. -/
noncomputable def lerchPhiEven (x a : ℝ) : ℂ → ℂ :=
  Function.update (fun s ↦ lerchCompletedEven x a s / Gammaℝ s) 0 (-lerchEvenConst x a / 2)

/-- Uncompleted odd Lerch parity component $\Phi_1(x, a; s)$. -/
noncomputable def lerchPhiOdd (x a : ℝ) (s : ℂ) : ℂ :=
  lerchCompletedOdd x a s / Gammaℝ (s + 1)

/-- Fundamental-domain ($a \in (0, 1]$) Lerch zeta function $\Phi_{\mathrm{Ioc}}(x, a; s)$. -/
noncomputable def lerchPhiIoc (x a : ℝ) (s : ℂ) : ℂ :=
  lerchPhiEven x a s + lerchPhiOdd x a s

lemma lerchCompletedEven_def (x a : ℝ) (s : ℂ) :
    lerchCompletedEven x a s = (lerchEvenFEPair x a).Λ (s / 2) / 2 := rfl

lemma lerchCompletedOdd_def (x a : ℝ) (s : ℂ) :
    lerchCompletedOdd x a s = (lerchOddFEPair x a).Λ ((s + 1) / 2) / 2 := rfl

lemma lerchPhiEven_def (x a : ℝ) :
    lerchPhiEven x a =
      Function.update (fun s ↦ lerchCompletedEven x a s / Gammaℝ s) 0 (-lerchEvenConst x a / 2) :=
  rfl

lemma lerchPhiOdd_def (x a : ℝ) (s : ℂ) :
    lerchPhiOdd x a s = lerchCompletedOdd x a s / Gammaℝ (s + 1) := rfl

lemma lerchPhiIoc_def (x a : ℝ) (s : ℂ) :
    lerchPhiIoc x a s = lerchPhiEven x a s + lerchPhiOdd x a s := rfl

lemma differentiableAt_lerchCompletedEven (x a : ℝ) {s : ℂ}
    (hs0 : s ≠ 0 ∨ lerchEvenConst x a = 0) (hs1 : s ≠ 1 ∨ lerchEvenConst (-a) x = 0) :
    DifferentiableAt ℂ (lerchCompletedEven x a) s := by
  refine (((lerchEvenFEPair x a).differentiableAt_Λ ?_ ?_).comp s
    (differentiableAt_id.div_const _)).div_const _
  · rcases hs0 with h | h <;> simp [lerchEvenFEPair, h]
  · refine hs1.imp (fun h heq ↦ ?_) (fun h ↦ by simp [lerchEvenFEPair, h])
    exact h ((div_left_inj₀ two_ne_zero).mp (by simpa [lerchEvenFEPair] using heq))

private lemma lerchCompletedEven_residue_zero (x a : ℝ) :
    Tendsto (fun s ↦ s * lerchCompletedEven x a s) (𝓝[≠] 0) (𝓝 (-lerchEvenConst x a)) := by
  have h1 : Tendsto (fun s : ℂ ↦ s * (lerchEvenFEPair x a).Λ s) (𝓝[≠] 0)
      (𝓝 (-lerchEvenConst x a)) := by
    simpa [lerchEvenFEPair, smul_eq_mul] using (lerchEvenFEPair x a).Λ_residue_zero
  have hdiv : Tendsto (fun s : ℂ ↦ s / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    have hmap :=
      (Homeomorph.mulRight₀ (2⁻¹ : ℂ) (inv_ne_zero two_ne_zero)).map_punctured_nhds_eq (0 : ℂ)
    have hfun : (fun s : ℂ ↦ s / 2) = fun s : ℂ ↦ s * (2⁻¹ : ℂ) := by
      ext s; simp [div_eq_mul_inv]
    rw [hfun]
    have h0 : (Homeomorph.mulRight₀ (2⁻¹ : ℂ) (inv_ne_zero two_ne_zero)) (0 : ℂ) = 0 := zero_mul _
    rw [h0] at hmap
    exact hmap.le
  refine (h1.comp hdiv).congr fun s ↦ ?_
  simp only [Function.comp_apply, lerchCompletedEven]; ring

lemma differentiableAt_lerchPhiEven (x a : ℝ) {s : ℂ}
    (hs : (∀ k : ℤ, x ≠ k) ∨ s ≠ 1) :
    DifferentiableAt ℂ (lerchPhiEven x a) s := by
  have hg0 : (∀ k : ℤ, x ≠ k) → lerchEvenConst (-a) x = 0 := fun hx ↦
    lerchEvenConst_of_not_int (-a) fun n hn ↦ hx (-n) (by push_cast; linarith)
  rcases ne_or_eq s 1 with hs1 | rfl
  · exact HurwitzZeta.differentiableAt_update_of_residue
      (fun t ht0 ht1 ↦ differentiableAt_lerchCompletedEven x a (Or.inl ht0) (Or.inl ht1))
      (lerchCompletedEven_residue_zero x a) s hs1
  · have hx : ∀ k : ℤ, x ≠ k := hs.resolve_right (by simp)
    have hdiff : DifferentiableAt ℂ (fun u ↦ lerchCompletedEven x a u / Gammaℝ u) 1 :=
      (differentiableAt_lerchCompletedEven x a (Or.inl one_ne_zero) (Or.inr (hg0 hx))).mul
        differentiable_Gammaℝ_inv.differentiableAt
    refine hdiff.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds one_ne_zero] with u hu
    rw [lerchPhiEven, Function.update_of_ne hu]

lemma differentiable_lerchPhiOdd (x a : ℝ) : Differentiable ℂ (lerchPhiOdd x a) := by
  have hcomp : Differentiable ℂ (lerchCompletedOdd x a) :=
    ((isStrong_lerchOddFEPair x a).differentiable_Λ.comp
      ((differentiable_id.add_const 1).div_const 2)).div_const 2
  exact hcomp.mul (differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1))

private lemma lerchEven_symm_εg_eq_add_int (x : ℝ) (k : ℤ) (a : ℝ) :
    (lerchEvenFEPair (x + (k : ℝ)) a).ε • (lerchEvenFEPair (x + (k : ℝ)) a).g₀ =
      (lerchEvenFEPair x a).ε • (lerchEvenFEPair x a).g₀ := by
  simp only [lerchEvenFEPair, smul_eq_mul]
  rw [lerchEvenConst_eq_ite_addCircle, lerchEvenConst_eq_ite_addCircle]
  have hiff : ((x + (k : ℝ) : ℝ) : UnitAddCircle) = 0 ↔ (x : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_eq_zero_iff, AddCircle.coe_eq_zero_iff]
    constructor
    · rintro ⟨m, hm⟩; rw [zsmul_one] at hm; exact ⟨m - k, by rw [zsmul_one]; push_cast; linarith⟩
    · rintro ⟨m, hm⟩; rw [zsmul_one] at hm; exact ⟨m + k, by rw [zsmul_one]; push_cast; linarith⟩
  by_cases hx : (x : UnitAddCircle) = 0
  · have hx' : ((x + (k : ℝ) : ℝ) : UnitAddCircle) = 0 := hiff.mpr hx
    rw [ite_eq_left hx', ite_eq_left hx]
    rw [AddCircle.coe_eq_zero_iff] at hx
    rcases hx with ⟨m, hm⟩
    rw [zsmul_one] at hm
    have hx_eq : x = (m : ℝ) := hm.symm
    rw [hx_eq, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  · have hx' : ((x + (k : ℝ) : ℝ) : UnitAddCircle) ≠ 0 := mt hiff.mp hx
    rw [ite_eq_right hx', ite_eq_right hx, mul_zero, mul_zero]

@[simp, grind =]
lemma lerchPhiEven_add_int (x : ℝ) (k : ℤ) (a : ℝ) (s : ℂ) :
    lerchPhiEven (x + (k : ℝ)) a s = lerchPhiEven x a s := by
  have hf : (lerchEvenFEPair (x + (k : ℝ)) a).f = (lerchEvenFEPair x a).f := by
    ext t; exact lerchEvenKernel_add_int x k a t
  have hf0 : (lerchEvenFEPair (x + (k : ℝ)) a).f₀ = (lerchEvenFEPair x a).f₀ :=
    lerchEvenConst_add_int x k a
  have hεg := lerchEven_symm_εg_eq_add_int x k a
  have hf_mod : (lerchEvenFEPair (x + (k : ℝ)) a).f_modif = (lerchEvenFEPair x a).f_modif := by
    ext t
    simp only [WeakFEPair.f_modif, Pi.add_apply]
    have hL : (Ioi 1).indicator (fun u ↦ (lerchEvenFEPair (x + (k : ℝ)) a).f u -
          (lerchEvenFEPair (x + (k : ℝ)) a).f₀) t =
        (Ioi 1).indicator (fun u ↦ (lerchEvenFEPair x a).f u - (lerchEvenFEPair x a).f₀) t := by
      rw [hf, hf0]
    have hR : (Ioo 0 1).indicator (fun u ↦ (lerchEvenFEPair (x + (k : ℝ)) a).f u -
          ((lerchEvenFEPair (x + (k : ℝ)) a).ε * ↑(u ^ (-(lerchEvenFEPair (x + (k : ℝ)) a).k))) •
            (lerchEvenFEPair (x + (k : ℝ)) a).g₀) t =
        (Ioo 0 1).indicator (fun u ↦ (lerchEvenFEPair x a).f u -
          ((lerchEvenFEPair x a).ε * ↑(u ^ (-(lerchEvenFEPair x a).k))) •
            (lerchEvenFEPair x a).g₀) t := by
      by_cases ht : t ∈ Ioo 0 1
      · rw [indicator_of_mem ht, indicator_of_mem ht, hf]
        have hk_eq : (lerchEvenFEPair (x + (k : ℝ)) a).k = (lerchEvenFEPair x a).k := rfl
        have hεg' : (lerchEvenFEPair (x + (k : ℝ)) a).ε * (lerchEvenFEPair (x + (k : ℝ)) a).g₀ =
            (lerchEvenFEPair x a).ε * (lerchEvenFEPair x a).g₀ := hεg
        simp only [smul_eq_mul, hk_eq]
        congr 1
        calc (lerchEvenFEPair (x + (k : ℝ)) a).ε * ↑(t ^ (-(lerchEvenFEPair x a).k)) *
              (lerchEvenFEPair (x + (k : ℝ)) a).g₀
            = ↑(t ^ (-(lerchEvenFEPair x a).k)) *
                ((lerchEvenFEPair (x + (k : ℝ)) a).ε * (lerchEvenFEPair (x + (k : ℝ)) a).g₀) := by
              ring
          _ = ↑(t ^ (-(lerchEvenFEPair x a).k)) *
                ((lerchEvenFEPair x a).ε * (lerchEvenFEPair x a).g₀) := by rw [hεg']
          _ = _ := by ring
      · simp [indicator_of_notMem ht]
    rw [hL, hR]
  have hΛ : (lerchEvenFEPair (x + (k : ℝ)) a).Λ (s / 2) = (lerchEvenFEPair x a).Λ (s / 2) := by
    have hk_eq : (lerchEvenFEPair (x + (k : ℝ)) a).k = (lerchEvenFEPair x a).k := rfl
    simp only [WeakFEPair.Λ, WeakFEPair.Λ₀]
    rw [hf_mod, hf0, hk_eq]
    congr 1
    simp only [smul_eq_mul]
    rw [← mul_div_right_comm, ← mul_div_right_comm]
    have hεg' : (lerchEvenFEPair (x + (k : ℝ)) a).ε * (lerchEvenFEPair (x + (k : ℝ)) a).g₀ =
        (lerchEvenFEPair x a).ε * (lerchEvenFEPair x a).g₀ := hεg
    rw [hεg']
  have hce_s : lerchCompletedEven (x + (k : ℝ)) a s = lerchCompletedEven x a s := by
    simp only [lerchCompletedEven]
    rw [hΛ]
  simp only [lerchPhiEven]
  rw [lerchEvenConst_add_int]
  by_cases hs0 : s = 0
  · subst hs0; simp
  · rw [Function.update_of_ne hs0, Function.update_of_ne hs0, hce_s]

@[simp, grind =]
lemma lerchPhiOdd_add_int (x : ℝ) (k : ℤ) (a : ℝ) (s : ℂ) :
    lerchPhiOdd (x + (k : ℝ)) a s = lerchPhiOdd x a s := by
  have hf : (lerchOddFEPair (x + (k : ℝ)) a).f = (lerchOddFEPair x a).f := by
    ext t; exact lerchOddKernel_add_int x k a t
  have hΛ : (lerchOddFEPair (x + (k : ℝ)) a).Λ ((s + 1) / 2) =
      (lerchOddFEPair x a).Λ ((s + 1) / 2) := by
    rw [(isStrong_lerchOddFEPair (x + (k : ℝ)) a).Λ_eq, (isStrong_lerchOddFEPair x a).Λ_eq, hf]
  simp only [lerchPhiOdd, lerchCompletedOdd]
  rw [hΛ]

lemma hasSum_lerchPhiEven (x a : ℝ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℤ ↦ Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ)) /
        ((|(n : ℝ) + a| : ℝ) : ℂ) ^ s / 2)
      (lerchPhiEven x a s) := by
  have hs0 : s ≠ 0 := ne_zero_of_one_lt_re hs
  rw [lerchPhiEven, Function.update_of_ne hs0, lerchCompletedEven]
  have hF : ∀ t ∈ Ioi (0 : ℝ),
      HasSum (fun n : ℤ ↦ if (n : ℝ) + a = 0 then (0 : ℂ)
        else (Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ)) / 2) *
          rexp (-π * ((n : ℝ) + a) ^ 2 * t))
        ((lerchEvenKernel x a t - lerchEvenConst x a) / 2) := fun t (ht : 0 < t) ↦ by
    refine ((hasSum_int_lerchEvenKernel₀ x a ht).div_const 2).congr_fun fun n ↦ ?_
    split_ifs <;> simp [div_mul_eq_mul_div]
  have hmellin : (lerchEvenFEPair x a).Λ (s / 2) / 2 =
      mellin (fun t ↦ (lerchEvenKernel x a t - lerchEvenConst x a) / 2) (s / 2) := by
    rw [mellin_div_const]
    congr 1
    refine ((lerchEvenFEPair x a).hasMellin (?_ : 1 / 2 < (s / 2).re)).2.symm
    rwa [div_ofNat_re, div_lt_div_iff_of_pos_right two_pos]
  rw [hmellin]
  have hsum_base : Summable (fun n : ℤ ↦ (1 : ℝ) / |(n : ℝ) + a| ^ s.re / 2) :=
    ((summable_one_div_int_add_rpow a s.re).mpr hs).div_const 2
  have hsum : Summable (fun n : ℤ ↦
      ‖Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ)) / 2‖ / |(n : ℝ) + a| ^ s.re) := by
    refine hsum_base.congr fun n ↦ ?_
    rw [norm_div, RCLike.norm_ofNat,
      show 2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ) = ((2 * π * n * x : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, div_right_comm]
  have hm := (hasSum_mellin_pi_mul_sq (zero_lt_one.trans hs) hF hsum).div_const (Gammaℝ s)
  have hGr : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos (zero_lt_one.trans hs)
  have hleft : ∀ n : ℤ,
      Gammaℝ s * (Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ)) / 2) /
        ((|(n : ℝ) + a| : ℝ) : ℂ) ^ s / Gammaℝ s =
      Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ)) /
        ((|(n : ℝ) + a| : ℝ) : ℂ) ^ s / 2 := fun n ↦ by
    calc Gammaℝ s * (Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ)) / 2) /
          ((|(n : ℝ) + a| : ℝ) : ℂ) ^ s / Gammaℝ s
        = (Gammaℝ s / Gammaℝ s) *
            (Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ)) /
              ((|(n : ℝ) + a| : ℝ) : ℂ) ^ s / 2) := by ring
      _ = _ := by rw [div_self hGr, one_mul]
  exact hm.congr_fun fun n ↦ (hleft n).symm

private lemma hasSum_lerchCompletedOdd (x a : ℝ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℤ ↦ Gammaℝ (s + 1) *
        (Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ)) / 2) *
        (SignType.sign ((n : ℝ) + a) : ℂ) / ((|(n : ℝ) + a| : ℝ) : ℂ) ^ s)
      (lerchCompletedOdd x a s) := by
  let r : ℤ → ℝ := fun n ↦ (n : ℝ) + a
  let c : ℤ → ℂ := fun n ↦ Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ)) / 2
  have hF : ∀ t ∈ Ioi (0 : ℝ),
      HasSum (fun n : ℤ ↦ c n * r n * rexp (-π * (r n) ^ 2 * t))
        (lerchOddKernel x a t / 2) := fun t (ht : 0 < t) ↦ by
    refine ((hasSum_int_lerchOddKernel x a ht).div_const 2).congr_fun fun n ↦ ?_
    simp only [r, c, div_mul_eq_mul_div]; ring
  have hsum : Summable (fun n : ℤ ↦ ‖c n‖ / |r n| ^ s.re) := by
    have hcn : ∀ n : ℤ, ‖c n‖ = 1 / 2 := fun n ↦ by
      simp only [c, norm_div, RCLike.norm_ofNat,
        show 2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ) = ((2 * π * n * x : ℝ) : ℂ) * I by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    simp_rw [hcn, ← mul_one_div (1 / 2 : ℝ)]
    exact ((summable_one_div_int_add_rpow a s.re).mpr hs).mul_left (1 / 2)
  rw [lerchCompletedOdd, (isStrong_lerchOddFEPair x a).Λ_eq]
  exact mellin_div_const .. ▸ hasSum_mellin_pi_mul_sq' (zero_lt_one.trans hs) hF hsum

lemma hasSum_lerchPhiOdd (x a : ℝ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℤ ↦ (SignType.sign ((n : ℝ) + a) : ℂ) *
        Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ)) /
        ((|(n : ℝ) + a| : ℝ) : ℂ) ^ s / 2)
      (lerchPhiOdd x a s) := by
  have hs1 : 0 < (s + 1).re := by rw [add_re, one_re]; linarith
  have hGr1 : Gammaℝ (s + 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs1
  have hm := (hasSum_lerchCompletedOdd x a hs).div_const (Gammaℝ (s + 1))
  rw [← lerchPhiOdd_def] at hm
  refine hm.congr_fun fun n ↦ ?_
  calc (SignType.sign ((n : ℝ) + a) : ℂ) *
        Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ)) /
        ((|(n : ℝ) + a| : ℝ) : ℂ) ^ s / 2
      = (Gammaℝ (s + 1) / Gammaℝ (s + 1)) *
          ((SignType.sign ((n : ℝ) + a) : ℂ) *
            Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ)) /
            ((|(n : ℝ) + a| : ℝ) : ℂ) ^ s / 2) := by rw [div_self hGr1, one_mul]
    _ = Gammaℝ (s + 1) * (Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ)) / 2) *
          (SignType.sign ((n : ℝ) + a) : ℂ) / ((|(n : ℝ) + a| : ℝ) : ℂ) ^ s / Gammaℝ (s + 1) := by
          ring

lemma hasSum_lerchPhiIoc (x : ℝ) {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ)) /
        ((n + a : ℝ) : ℂ) ^ s)
      (lerchPhiIoc x a s) := by
  have hs0 : s ≠ 0 := ne_zero_of_one_lt_re hs
  have h := (hasSum_lerchPhiEven x a hs).add (hasSum_lerchPhiOdd x a hs)
  have hsplit := h.nat_add_neg_add_one
  refine hsplit.congr_fun fun n ↦ ?_
  have hpos : (0 : ℝ) < (n : ℝ) + a :=
    lt_of_lt_of_le ha.1 (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hnonpos : (-(n + 1 : ℤ) : ℝ) + a ≤ 0 := by push_cast; linarith [ha.2]
  have habs_pos : |((n : ℝ) + a)| = (n : ℝ) + a := abs_of_pos hpos
  have hsgn_pos : SignType.sign ((n : ℝ) + a) = 1 := sign_pos hpos
  have hleft :
      Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ)) /
          ((|(n : ℝ) + a| : ℝ) : ℂ) ^ s / 2 +
        (SignType.sign ((n : ℝ) + a) : ℂ) *
          Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ)) /
          ((|(n : ℝ) + a| : ℝ) : ℂ) ^ s / 2 =
      Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ)) / ((n + a : ℝ) : ℂ) ^ s := by
    rw [habs_pos, hsgn_pos, SignType.coe_one, one_mul, add_halves]
  have hright :
      Complex.exp (2 * (π : ℂ) * I * (-(n + 1 : ℤ) : ℂ) * (x : ℂ)) /
          ((|(-(n + 1 : ℤ) : ℝ) + a| : ℝ) : ℂ) ^ s / 2 +
        (SignType.sign ((-(n + 1 : ℤ) : ℝ) + a) : ℂ) *
          Complex.exp (2 * (π : ℂ) * I * (-(n + 1 : ℤ) : ℂ) * (x : ℂ)) /
          ((|(-(n + 1 : ℤ) : ℝ) + a| : ℝ) : ℂ) ^ s / 2 = 0 := by
    rcases lt_or_eq_of_le hnonpos with hneg | hzero
    · have hsgn_neg : SignType.sign ((-(n + 1 : ℤ) : ℝ) + a) = -1 := _root_.sign_neg hneg
      rw [hsgn_neg, SignType.coe_neg, SignType.coe_one, neg_one_mul, neg_div, neg_div,
        add_neg_cancel]
    · rw [hzero, abs_zero, ofReal_zero, zero_cpow hs0, div_zero, zero_div, div_zero, zero_div,
        add_zero]
  simp only [Int.cast_natCast, Int.cast_neg, Int.cast_add, Int.cast_one] at hleft hright ⊢
  rw [← add_zero
    (Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (x : ℂ)) / ((n + a : ℝ) : ℂ) ^ s),
    ← hleft, ← hright, add_add_add_comm]

lemma lerchPhiIoc_of_int {x : ℝ} {k : ℤ} (hx : x = k) {a : ℝ} (s : ℂ) :
    lerchPhiIoc x a s = HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s := by
  subst hx
  have heven : lerchPhiEven (k : ℝ) a s = HurwitzZeta.hurwitzZetaEven (a : UnitAddCircle) s := by
    rw [← zero_add (k : ℝ), lerchPhiEven_add_int 0 k a s]
    have hf : (lerchEvenFEPair 0 a).f = (HurwitzZeta.hurwitzEvenFEPair (a : UnitAddCircle)).f := by
      ext t
      change lerchEvenKernel 0 a t = (HurwitzZeta.evenKernel (a : UnitAddCircle) t : ℂ)
      exact lerchEvenKernel_of_int (k := 0) (by simp) a t
    have hf0 :
        (lerchEvenFEPair 0 a).f₀ = (HurwitzZeta.hurwitzEvenFEPair (a : UnitAddCircle)).f₀ := by
      simp [lerchEvenFEPair, HurwitzZeta.hurwitzEvenFEPair, lerchEvenConst_eq_ite_addCircle]
    have hεg : (lerchEvenFEPair 0 a).ε • (lerchEvenFEPair 0 a).g₀ =
        (HurwitzZeta.hurwitzEvenFEPair (a : UnitAddCircle)).ε •
          (HurwitzZeta.hurwitzEvenFEPair (a : UnitAddCircle)).g₀ := by
      simp [lerchEvenFEPair, HurwitzZeta.hurwitzEvenFEPair, lerchEvenConst_eq_ite_addCircle]
    have hf_mod : (lerchEvenFEPair 0 a).f_modif =
        (HurwitzZeta.hurwitzEvenFEPair (a : UnitAddCircle)).f_modif := by
      ext t
      simp only [WeakFEPair.f_modif, Pi.add_apply]
      have hL : (Ioi 1).indicator (fun u ↦ (lerchEvenFEPair 0 a).f u -
            (lerchEvenFEPair 0 a).f₀) t =
          (Ioi 1).indicator (fun u ↦ (HurwitzZeta.hurwitzEvenFEPair (a : UnitAddCircle)).f u -
            (HurwitzZeta.hurwitzEvenFEPair (a : UnitAddCircle)).f₀) t := by rw [hf, hf0]
      have hR : (Ioo 0 1).indicator (fun u ↦ (lerchEvenFEPair 0 a).f u -
            ((lerchEvenFEPair 0 a).ε * ↑(u ^ (-(lerchEvenFEPair 0 a).k))) •
              (lerchEvenFEPair 0 a).g₀) t =
          (Ioo 0 1).indicator (fun u ↦ (HurwitzZeta.hurwitzEvenFEPair (a : UnitAddCircle)).f u -
            ((HurwitzZeta.hurwitzEvenFEPair (a : UnitAddCircle)).ε *
              ↑(u ^ (-(HurwitzZeta.hurwitzEvenFEPair (a : UnitAddCircle)).k))) •
                (HurwitzZeta.hurwitzEvenFEPair (a : UnitAddCircle)).g₀) t := by
        by_cases ht : t ∈ Ioo 0 1
        · rw [indicator_of_mem ht, indicator_of_mem ht, hf]
          have hk_eq : (lerchEvenFEPair 0 a).k =
              (HurwitzZeta.hurwitzEvenFEPair (a : UnitAddCircle)).k := rfl
          have hεg' : (lerchEvenFEPair 0 a).ε * (lerchEvenFEPair 0 a).g₀ =
              (HurwitzZeta.hurwitzEvenFEPair (a : UnitAddCircle)).ε *
                (HurwitzZeta.hurwitzEvenFEPair (a : UnitAddCircle)).g₀ := hεg
          simp only [smul_eq_mul, hk_eq]
          congr 1
          calc (lerchEvenFEPair 0 a).ε *
                ↑(t ^ (-(HurwitzZeta.hurwitzEvenFEPair (a : UnitAddCircle)).k)) *
                (lerchEvenFEPair 0 a).g₀
              = ↑(t ^ (-(HurwitzZeta.hurwitzEvenFEPair (a : UnitAddCircle)).k)) *
                  ((lerchEvenFEPair 0 a).ε * (lerchEvenFEPair 0 a).g₀) := by ring
            _ = ↑(t ^ (-(HurwitzZeta.hurwitzEvenFEPair (a : UnitAddCircle)).k)) *
                  ((HurwitzZeta.hurwitzEvenFEPair (a : UnitAddCircle)).ε *
                    (HurwitzZeta.hurwitzEvenFEPair (a : UnitAddCircle)).g₀) := by rw [hεg']
            _ = _ := by ring
        · simp [indicator_of_notMem ht]
      rw [hL, hR]
    have hΛ : (lerchEvenFEPair 0 a).Λ (s / 2) =
        (HurwitzZeta.hurwitzEvenFEPair (a : UnitAddCircle)).Λ (s / 2) := by
      have hk_eq : (lerchEvenFEPair 0 a).k =
          (HurwitzZeta.hurwitzEvenFEPair (a : UnitAddCircle)).k := rfl
      simp only [WeakFEPair.Λ, WeakFEPair.Λ₀]
      rw [hf_mod, hf0, hk_eq]
      congr 1
      simp only [smul_eq_mul]
      rw [← mul_div_right_comm, ← mul_div_right_comm]
      have hεg' : (lerchEvenFEPair 0 a).ε * (lerchEvenFEPair 0 a).g₀ =
          (HurwitzZeta.hurwitzEvenFEPair (a : UnitAddCircle)).ε *
            (HurwitzZeta.hurwitzEvenFEPair (a : UnitAddCircle)).g₀ := hεg
      rw [hεg']
    have hconst : lerchEvenConst 0 a = if (a : UnitAddCircle) = 0 then (1 : ℂ) else 0 := by
      rw [lerchEvenConst_eq_ite_addCircle]; split_ifs <;> simp
    have hce : lerchCompletedEven 0 a s =
        HurwitzZeta.completedHurwitzZetaEven (a : UnitAddCircle) s := by
      simp only [lerchCompletedEven, HurwitzZeta.completedHurwitzZetaEven]
      rw [hΛ]
    rw [lerchPhiEven, HurwitzZeta.hurwitzZetaEven, hconst]
    by_cases hs0 : s = 0
    · subst hs0; simp; split_ifs <;> norm_num
    · rw [Function.update_of_ne hs0, Function.update_of_ne hs0, hce]
  have hodd : lerchPhiOdd (k : ℝ) a s = HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle) s := by
    rw [← zero_add (k : ℝ), lerchPhiOdd_add_int 0 k a s]
    have hf : (lerchOddFEPair 0 a).f = (HurwitzZeta.hurwitzOddFEPair (a : UnitAddCircle)).f := by
      ext t
      change lerchOddKernel 0 a t = (HurwitzZeta.oddKernel (a : UnitAddCircle) t : ℂ)
      exact lerchOddKernel_of_int (k := 0) (by simp) a t
    have hΛ : (lerchOddFEPair 0 a).Λ ((s + 1) / 2) =
        (HurwitzZeta.hurwitzOddFEPair (a : UnitAddCircle)).Λ ((s + 1) / 2) := by
      rw [(isStrong_lerchOddFEPair 0 a).Λ_eq, (HurwitzZeta.isStrong_hurwitzOddFEPair _).Λ_eq, hf]
    simp [lerchPhiOdd, lerchCompletedOdd, hΛ, HurwitzZeta.hurwitzZetaOdd,
      HurwitzZeta.completedHurwitzZetaOdd]
  rw [lerchPhiIoc, heven, hodd, HurwitzZeta.hurwitzZeta]

lemma lerchCompletedEven_one_sub (x a : ℝ) (s : ℂ) :
    lerchCompletedEven x a (1 - s) =
      Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (x : ℂ)) * lerchCompletedEven (-a) x s := by
  have hsymm_f : (lerchEvenFEPair x a).symm.f = (lerchEvenFEPair (-a) x).f := rfl
  have hsymm_f0 : (lerchEvenFEPair x a).symm.f₀ = (lerchEvenFEPair (-a) x).f₀ := rfl
  have hsymm_εg : (lerchEvenFEPair x a).symm.ε • (lerchEvenFEPair x a).symm.g₀ =
      (lerchEvenFEPair (-a) x).ε • (lerchEvenFEPair (-a) x).g₀ := by
    simp only [WeakFEPair.symm, lerchEvenFEPair, smul_eq_mul]
    rw [lerchEvenConst_eq_ite_addCircle, lerchEvenConst_eq_ite_addCircle]
    have hiff : ((-a : ℝ) : UnitAddCircle) = 0 ↔ (a : UnitAddCircle) = 0 := by
      simp [QuotientAddGroup.mk_neg]
    by_cases ha : (a : UnitAddCircle) = 0
    · have hna : ((-a : ℝ) : UnitAddCircle) = 0 := hiff.mpr ha
      rw [ite_eq_left ha, ite_eq_left hna]
      rw [AddCircle.coe_eq_zero_iff] at ha
      rcases ha with ⟨m, hm⟩
      rw [zsmul_one] at hm
      have ha_eq : a = (m : ℝ) := hm.symm
      rw [ha_eq, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    · have hna : ((-a : ℝ) : UnitAddCircle) ≠ 0 := mt hiff.mp ha
      rw [ite_eq_right ha, ite_eq_right hna, mul_zero, mul_zero]
  have hsymm_mod : (lerchEvenFEPair x a).symm.f_modif = (lerchEvenFEPair (-a) x).f_modif := by
    ext t
    simp only [WeakFEPair.f_modif, Pi.add_apply]
    have hL : (Ioi 1).indicator (fun u ↦ (lerchEvenFEPair x a).symm.f u -
          (lerchEvenFEPair x a).symm.f₀) t =
        (Ioi 1).indicator (fun u ↦ (lerchEvenFEPair (-a) x).f u -
          (lerchEvenFEPair (-a) x).f₀) t := by rw [hsymm_f, hsymm_f0]
    have hR : (Ioo 0 1).indicator (fun u ↦ (lerchEvenFEPair x a).symm.f u -
          ((lerchEvenFEPair x a).symm.ε * ↑(u ^ (-(lerchEvenFEPair x a).symm.k))) •
            (lerchEvenFEPair x a).symm.g₀) t =
        (Ioo 0 1).indicator (fun u ↦ (lerchEvenFEPair (-a) x).f u -
          ((lerchEvenFEPair (-a) x).ε * ↑(u ^ (-(lerchEvenFEPair (-a) x).k))) •
            (lerchEvenFEPair (-a) x).g₀) t := by
      by_cases ht : t ∈ Ioo 0 1
      · rw [indicator_of_mem ht, indicator_of_mem ht, hsymm_f]
        have hk_eq : (lerchEvenFEPair x a).symm.k = (lerchEvenFEPair (-a) x).k := rfl
        have hsymm_εg' : (lerchEvenFEPair x a).symm.ε * (lerchEvenFEPair x a).symm.g₀ =
            (lerchEvenFEPair (-a) x).ε * (lerchEvenFEPair (-a) x).g₀ := hsymm_εg
        simp only [smul_eq_mul, hk_eq]
        congr 1
        calc (lerchEvenFEPair x a).symm.ε * ↑(t ^ (-(lerchEvenFEPair (-a) x).k)) *
              (lerchEvenFEPair x a).symm.g₀
            = ↑(t ^ (-(lerchEvenFEPair (-a) x).k)) *
                ((lerchEvenFEPair x a).symm.ε * (lerchEvenFEPair x a).symm.g₀) := by ring
          _ = ↑(t ^ (-(lerchEvenFEPair (-a) x).k)) *
                ((lerchEvenFEPair (-a) x).ε * (lerchEvenFEPair (-a) x).g₀) := by rw [hsymm_εg']
          _ = _ := by ring
      · simp [indicator_of_notMem ht]
    rw [hL, hR]
  have hsymm_Λ : (lerchEvenFEPair x a).symm.Λ (s / 2) = (lerchEvenFEPair (-a) x).Λ (s / 2) := by
    have hk_eq : (lerchEvenFEPair x a).symm.k = (lerchEvenFEPair (-a) x).k := rfl
    simp only [WeakFEPair.Λ, WeakFEPair.Λ₀]
    rw [hsymm_mod, hsymm_f0, hk_eq]
    congr 1
    simp only [smul_eq_mul]
    rw [← mul_div_right_comm, ← mul_div_right_comm]
    have hsymm_εg' : (lerchEvenFEPair x a).symm.ε * (lerchEvenFEPair x a).symm.g₀ =
        (lerchEvenFEPair (-a) x).ε * (lerchEvenFEPair (-a) x).g₀ := hsymm_εg
    rw [hsymm_εg']
  rw [lerchCompletedEven, lerchCompletedEven, sub_div,
    (by simp : (1 / 2 : ℂ) = ↑(1 / 2 : ℝ)),
    (by rfl : (1 / 2 : ℝ) = (lerchEvenFEPair x a).k),
    (lerchEvenFEPair x a).functional_equation (s / 2),
    (by rfl : (lerchEvenFEPair x a).ε = Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (x : ℂ))),
    smul_eq_mul, mul_div_assoc, hsymm_Λ]

lemma lerchCompletedOdd_one_sub (x a : ℝ) (s : ℂ) :
    lerchCompletedOdd x a (1 - s) =
      I * Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (x : ℂ)) * lerchCompletedOdd (-a) x s := by
  have hsymm_Λ : (lerchOddFEPair x a).symm.Λ ((s + 1) / 2) =
      (lerchOddFEPair (-a) x).Λ ((s + 1) / 2) := by
    rw [(isStrong_lerchOddFEPair x a).symm_Λ_eq, (isStrong_lerchOddFEPair (-a) x).Λ_eq]
    rfl
  rw [lerchCompletedOdd, lerchCompletedOdd,
    (by push_cast; ring : (1 - s + 1) / 2 = ↑(3 / 2 : ℝ) - (s + 1) / 2),
    (by rfl : (3 / 2 : ℝ) = (lerchOddFEPair x a).k),
    (lerchOddFEPair x a).functional_equation ((s + 1) / 2),
    (by rfl : (lerchOddFEPair x a).ε =
      I * Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (x : ℂ))),
    smul_eq_mul, mul_div_assoc, hsymm_Λ]

end LerchZeta
