module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Polynomial-Weighted Radial Integrals, Hadamard Radial Quotients, and Derivative Recurrences

This module formalizes the one-dimensional polynomial-weighted radial and transverse slice integrals
arising in the hyperplane-slice reduction of the Radon transform in odd and even dimensions,
together with their Fundamental Theorem of Calculus identities, $C^\infty$ smoothness, Hadamard
division identities, and higher-order derivative recurrences at the origin:
1. **Odd radial moments and polynomial-weighted radial integrals**
   (`MeasureTheory.radialMomentIntegral`, `MeasureTheory.radialPolyIntegral`): binomial expansion,
   `Function.Even` parity, Fundamental Theorem of Calculus $\Psi_0'(s) = -s S(s)$, polynomial
   derivative recurrence $\Psi_{j+1}'(s) = -2(j + 1)s \Psi_j(s)$, and $C^\infty$ regularity.
2. **Leibniz origin rule and iterated derivative recurrences**
   (`MeasureTheory.iteratedDeriv_succ_const_mul_self_zero`,
   `MeasureTheory.iteratedDeriv_even_radialPolyIntegral_zero`): origin evaluation of
   $(c \cdot s \cdot g(s))^{(m+1)}$, higher-order recurrence
   $\Psi_{j+1}^{(k+2)}(0) = -2(j + 1)(k + 1)\Psi_j^{(k)}(0)$, and closed-form factorial formula
   $\Psi_j^{(2j+2)}(0) = (-1)^{j+1}(2j + 1)!\, S(0)$.
3. **Iterated derivative parity, Hadamard radial quotients, and transverse polynomial integrals**
   (`Function.Even.deriv`, `MeasureTheory.evenRadialQuotient`,
   `MeasureTheory.evenTransversePolyIntegral`): parity of derivatives and iterated derivatives over
   normed spaces, Hadamard division $S'(r) = r Q_S(r)$, smooth chain rule for
   $t \mapsto S(\sqrt{t^2 + \rho^2})$, integration by parts in $\rho$, and closed-form $(2j)$-th
   origin derivative $\widetilde{\Omega}_j^{(2j)}(0)$.

## Main declarations

- `MeasureTheory.radialMomentIntegral`, `MeasureTheory.radialPolyIntegral`,
  `MeasureTheory.radialPolyIntegral_eq_sum_radialMomentIntegral`
- `MeasureTheory.hasDerivAt_radialMomentIntegral`, `MeasureTheory.deriv_radialMomentIntegral`,
  `MeasureTheory.hasDerivAt_radialPolyIntegral_zero`,
  `MeasureTheory.hasDerivAt_radialPolyIntegral_succ`,
  `MeasureTheory.deriv_radialPolyIntegral_zero`, `MeasureTheory.deriv_radialPolyIntegral_succ`,
  `MeasureTheory.contDiff_radialMomentIntegral`, `MeasureTheory.contDiff_radialPolyIntegral`
- `MeasureTheory.iteratedDeriv_succ_const_mul_self_zero`,
  `MeasureTheory.iteratedDeriv_two_radialPolyIntegral_zero`,
  `MeasureTheory.iteratedDeriv_succ_succ_radialPolyIntegral_succ_zero`,
  `MeasureTheory.iteratedDeriv_radialPolyIntegral_succ_zero`,
  `MeasureTheory.iteratedDeriv_even_radialPolyIntegral_zero`
- `Function.Even.deriv`, `Function.Odd.deriv`, `Function.Even.deriv_zero`,
  `Function.Even.iteratedDeriv_even`, `Function.Even.iteratedDeriv_odd`,
  `Function.Odd.iteratedDeriv_even`, `Function.Odd.iteratedDeriv_odd`,
  `Function.Even.iteratedDeriv_odd_zero`, `Function.Odd.iteratedDeriv_even_zero`
- `MeasureTheory.evenRadialQuotient`, `MeasureTheory.deriv_eq_mul_evenRadialQuotient`,
  `MeasureTheory.evenRadialQuotient_eq_div`, `MeasureTheory.contDiff_evenRadialQuotient`,
  `MeasureTheory.even_evenRadialQuotient`, `MeasureTheory.evenRadialQuotient_eq_zero_of_abs_ge`,
  `MeasureTheory.hasDerivAt_even_comp_sqrt_sq_add_sq`
- `MeasureTheory.evenTransversePolyIntegral`, `MeasureTheory.even_evenTransversePolyIntegral`,
  `MeasureTheory.evenTransversePolyIntegral_eq_zero_of_abs_ge`,
  `MeasureTheory.hasDerivAt_evenTransversePolyIntegral`,
  `MeasureTheory.deriv_evenTransversePolyIntegral`,
  `MeasureTheory.contDiff_evenTransversePolyIntegral`,
  `MeasureTheory.evenTransversePolyIntegral_evenRadialQuotient_succ_eq`,
  `MeasureTheory.hasDerivAt_evenTransversePolyIntegral_succ`,
  `MeasureTheory.deriv_evenTransversePolyIntegral_succ`,
  `MeasureTheory.iteratedDeriv_succ_succ_evenTransversePolyIntegral_succ_zero`,
  `MeasureTheory.iteratedDeriv_even_evenTransversePolyIntegral_zero`

## References

* Divyansh Agrawal, Nisha Singhal, *d-plane transform: unique and non-unique continuation*,
  arXiv:2502.07249 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

section PolynomialDerivativeRecurrence

open intervalIntegral Finset
open scoped Topology ContDiff

namespace MeasureTheory

/-- The $m$-th odd radial moment integral $\int_s^R S(r) r^{2m+1}\,dr$ of $S$ truncated at $R$. -/
noncomputable def radialMomentIntegral (S : ℝ → ℝ) (R : ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  ∫ r in s..R, S r * r ^ (2 * m + 1)

/-- Function-level unfolding of `MeasureTheory.radialMomentIntegral`. -/
lemma radialMomentIntegral_def (S : ℝ → ℝ) (R : ℝ) (m : ℕ) :
    radialMomentIntegral S R m = fun s ↦ ∫ r in s..R, S r * r ^ (2 * m + 1) := rfl

/-- Pointwise evaluation of `MeasureTheory.radialMomentIntegral`. -/
@[simp low, grind =]
theorem radialMomentIntegral_apply (S : ℝ → ℝ) (R : ℝ) (m : ℕ) (s : ℝ) :
    radialMomentIntegral S R m s = ∫ r in s..R, S r * r ^ (2 * m + 1) := rfl

/-- At $s = R$, the odd radial moment integral $M_m(S, R, R)$ vanishes. -/
@[simp, grind =]
theorem radialMomentIntegral_self (S : ℝ → ℝ) (R : ℝ) (m : ℕ) :
    radialMomentIntegral S R m R = 0 := by simp [radialMomentIntegral]

/-- The $j$-th polynomial-weighted radial integral $\Psi_j(S, R, s) =
\int_s^R S(r) (r^2 - s^2)^j r\,dr$. -/
noncomputable def radialPolyIntegral (S : ℝ → ℝ) (R : ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  ∫ r in s..R, S r * (r ^ 2 - s ^ 2) ^ j * r

/-- Function-level unfolding of `MeasureTheory.radialPolyIntegral`. -/
lemma radialPolyIntegral_def (S : ℝ → ℝ) (R : ℝ) (j : ℕ) :
    radialPolyIntegral S R j = fun s ↦ ∫ r in s..R, S r * (r ^ 2 - s ^ 2) ^ j * r := rfl

/-- Pointwise evaluation of `MeasureTheory.radialPolyIntegral`. -/
@[simp low, grind =]
theorem radialPolyIntegral_apply (S : ℝ → ℝ) (R : ℝ) (j : ℕ) (s : ℝ) :
    radialPolyIntegral S R j s = ∫ r in s..R, S r * (r ^ 2 - s ^ 2) ^ j * r := rfl

/-- At $s = R$, the polynomial-weighted radial integral $\Psi_j(S, R, R)$ vanishes. -/
@[simp, grind =]
theorem radialPolyIntegral_self (S : ℝ → ℝ) (R : ℝ) (j : ℕ) :
    radialPolyIntegral S R j R = 0 := by simp [radialPolyIntegral]

/-- At $j = 0$, $\Psi_0(S, R, s)$ coincides with $M_0(S, R, s)$. -/
@[simp, grind =]
theorem radialPolyIntegral_zero (S : ℝ → ℝ) (R s : ℝ) :
    radialPolyIntegral S R 0 s = radialMomentIntegral S R 0 s := by
  simp [radialPolyIntegral, radialMomentIntegral]

/-- If $S : \mathbb{R} \to \mathbb{R}$ is continuous and even, then $\Psi_j(S, R, -s) =
\Psi_j(S, R, s)$. -/
theorem radialPolyIntegral_neg {S : ℝ → ℝ} (hS : Continuous S) (heven : Function.Even S)
    (R : ℝ) (j : ℕ) (s : ℝ) :
    radialPolyIntegral S R j (-s) = radialPolyIntegral S R j s := by
  rw [radialPolyIntegral_apply, radialPolyIntegral_apply]
  simp only [neg_sq]
  have hint1 : IntervalIntegrable (fun r ↦ S r * (r ^ 2 - s ^ 2) ^ j * r) volume (-s) s :=
    (by fun_prop : Continuous fun r ↦ S r * (r ^ 2 - s ^ 2) ^ j * r).intervalIntegrable (-s) s
  have hint2 : IntervalIntegrable (fun r ↦ S r * (r ^ 2 - s ^ 2) ^ j * r) volume s R :=
    (by fun_prop : Continuous fun r ↦ S r * (r ^ 2 - s ^ 2) ^ j * r).intervalIntegrable s R
  rw [← integral_add_adjacent_intervals hint1 hint2]
  have hodd : (∫ r in (-s)..s, S r * (r ^ 2 - s ^ 2) ^ j * r) = 0 := by
    have hcomp := integral_comp_neg (fun r ↦ S r * (r ^ 2 - s ^ 2) ^ j * r) (a := -s) (b := s)
    rw [neg_neg] at hcomp
    have hneg : (∫ x in (-s)..s, S (-x) * ((-x) ^ 2 - s ^ 2) ^ j * (-x)) =
        -(∫ x in (-s)..s, S x * (x ^ 2 - s ^ 2) ^ j * x) := by
      rw [← intervalIntegral.integral_neg]
      exact integral_congr fun x _ ↦ by simp [heven x]
    linarith
  rw [hodd, zero_add]

/-- If $S$ is continuous and even, then $s \mapsto \Psi_j(S, R, s)$ is even on $\mathbb{R}$. -/
theorem even_radialPolyIntegral {S : ℝ → ℝ} (hS : Continuous S) (heven : Function.Even S)
    (R : ℝ) (j : ℕ) : Function.Even (radialPolyIntegral S R j) :=
  radialPolyIntegral_neg hS heven R j

/-- Pointwise binomial expansion $S(r)(r^2 - s^2)^j r =
\sum_{m=0}^j \binom{j}{m} (-s^2)^{j-m} S(r) r^{2m+1}$. -/
theorem mul_sub_sq_pow_mul_eq_sum (S : ℝ → ℝ) (j : ℕ) (s r : ℝ) :
    S r * (r ^ 2 - s ^ 2) ^ j * r =
      ∑ m ∈ range (j + 1),
        ((j.choose m : ℝ) * (-s ^ 2) ^ (j - m)) * (S r * r ^ (2 * m + 1)) := by
  rw [sub_eq_add_neg (r ^ 2) (s ^ 2), add_pow, mul_sum, sum_mul]
  refine sum_congr rfl fun m _ ↦ ?_
  have hpow : (r ^ 2) ^ m * r = r ^ (2 * m + 1) := by rw [← pow_mul, ← pow_succ]
  calc
    S r * ((r ^ 2) ^ m * (-s ^ 2) ^ (j - m) * (j.choose m : ℝ)) * r =
        ((j.choose m : ℝ) * (-s ^ 2) ^ (j - m)) * (S r * ((r ^ 2) ^ m * r)) := by ring
    _ = ((j.choose m : ℝ) * (-s ^ 2) ^ (j - m)) * (S r * r ^ (2 * m + 1)) := by rw [hpow]

/-- Binomial expansion $\Psi_j(S, R, s) = \sum_{m=0}^j \binom{j}{m} (-s^2)^{j-m} M_m(S, R, s)$ for
continuous $S$. -/
theorem radialPolyIntegral_eq_sum_radialMomentIntegral {S : ℝ → ℝ} (hS : Continuous S)
    (R : ℝ) (j : ℕ) (s : ℝ) :
    radialPolyIntegral S R j s =
      ∑ m ∈ range (j + 1),
        ((j.choose m : ℝ) * (-s ^ 2) ^ (j - m)) * radialMomentIntegral S R m s := by
  rw [radialPolyIntegral_apply]
  simp_rw [mul_sub_sq_pow_mul_eq_sum S j s]
  rw [intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun m _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    rfl
  · intro m _
    exact (by fun_prop : Continuous fun r ↦
      ((j.choose m : ℝ) * (-s ^ 2) ^ (j - m)) * (S r * r ^ (2 * m + 1))).intervalIntegrable s R

/-- Fundamental theorem of calculus $\frac{d}{ds} M_m(S, R, s) = -S(s) s^{2m+1}$ for continuous
$S$. -/
theorem hasDerivAt_radialMomentIntegral {S : ℝ → ℝ} (hS : Continuous S) (R : ℝ) (m : ℕ) (s : ℝ) :
    HasDerivAt (radialMomentIntegral S R m) (-(S s * s ^ (2 * m + 1))) s := by
  have hcont : Continuous (fun r : ℝ ↦ S r * r ^ (2 * m + 1)) := by fun_prop
  have hd : HasDerivAt (fun t ↦ ∫ r in R..t, S r * r ^ (2 * m + 1))
      (S s * s ^ (2 * m + 1)) s :=
    integral_hasDerivAt_right (hcont.intervalIntegrable R s)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 s)) hcont.continuousAt
  rw [show radialMomentIntegral S R m = fun t ↦ -(∫ r in R..t, S r * r ^ (2 * m + 1)) from
    funext (integral_symm R)]
  exact hd.neg

/-- Pointwise derivative `deriv (radialMomentIntegral S R m) s = -(S s * s ^ (2 * m + 1))`. -/
theorem deriv_radialMomentIntegral {S : ℝ → ℝ} (hS : Continuous S) (R : ℝ) (m : ℕ) (s : ℝ) :
    deriv (radialMomentIntegral S R m) s = -(S s * s ^ (2 * m + 1)) :=
  (hasDerivAt_radialMomentIntegral hS R m s).deriv

/-- Fundamental theorem of calculus $\Psi_0'(S, R, s) = -s S(s)$ for continuous $S$. -/
theorem hasDerivAt_radialPolyIntegral_zero {S : ℝ → ℝ} (hS : Continuous S) (R s : ℝ) :
    HasDerivAt (radialPolyIntegral S R 0) (-(s * S s)) s := by
  rw [funext (radialPolyIntegral_zero S R)]
  convert hasDerivAt_radialMomentIntegral hS R 0 s using 1
  ring

private lemma choose_succ_mul_sub {j m : ℕ} (hm : m ≤ j) :
    (j + 1).choose m * (j + 1 - m) = (j + 1) * j.choose m := by
  rw [← Nat.choose_symm (by omega : m ≤ j + 1), ← Nat.choose_symm hm,
    show j + 1 - m = (j - m) + 1 by omega]
  exact (Nat.add_one_mul_choose_eq j (j - m)).symm

private lemma hasDerivAt_neg_sq_pow (d : ℕ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (-t ^ 2) ^ d) ((d : ℝ) * (-s ^ 2) ^ (d - 1) * (-2 * s)) s := by
  have hd : HasDerivAt (fun t : ℝ ↦ -t ^ 2) (-2 * s) s := by
    convert (hasDerivAt_pow 2 s).neg using 1
    ring
  exact hd.pow d

private lemma sum_choose_neg_sq_pow_mul_neg_eq_zero (S : ℝ → ℝ) (j : ℕ) (s : ℝ) :
    (∑ m ∈ range (j + 2),
      (((j + 1).choose m : ℝ) * (-s ^ 2) ^ (j + 1 - m)) * (-(S s * s ^ (2 * m + 1)))) = 0 := by
  have h1 := mul_sub_sq_pow_mul_eq_sum S (j + 1) s s
  rw [sub_self, zero_pow (Nat.succ_ne_zero j), mul_zero, zero_mul] at h1
  calc
    (∑ m ∈ range (j + 2),
        (((j + 1).choose m : ℝ) * (-s ^ 2) ^ (j + 1 - m)) * (-(S s * s ^ (2 * m + 1)))) =
      -(∑ m ∈ range (j + 2),
        (((j + 1).choose m : ℝ) * (-s ^ 2) ^ (j + 1 - m)) * (S s * s ^ (2 * m + 1))) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun m _ ↦ by ring
    _ = -0 := by rw [← h1]
    _ = 0 := neg_zero

/-- Polynomial derivative recurrence $\frac{d}{ds}\Psi_{j+1}(S, R, s) = -2(j + 1) s \Psi_j(S, R,
s)$ for continuous $S$. -/
theorem hasDerivAt_radialPolyIntegral_succ {S : ℝ → ℝ} (hS : Continuous S)
    (R : ℝ) (j : ℕ) (s : ℝ) :
    HasDerivAt (radialPolyIntegral S R (j + 1))
      (-2 * (j + 1 : ℝ) * s * radialPolyIntegral S R j s) s := by
  rw [funext (radialPolyIntegral_eq_sum_radialMomentIntegral hS R (j + 1))]
  have hterm : ∀ m ∈ range (j + 2),
      HasDerivAt (fun t ↦ (((j + 1).choose m : ℝ) * (-t ^ 2) ^ (j + 1 - m)) *
        radialMomentIntegral S R m t)
        ((((j + 1).choose m : ℝ) *
          ((j + 1 - m : ℕ) * (-s ^ 2) ^ (j + 1 - m - 1) * (-2 * s))) *
            radialMomentIntegral S R m s +
          (((j + 1).choose m : ℝ) * (-s ^ 2) ^ (j + 1 - m)) *
            (-(S s * s ^ (2 * m + 1)))) s := fun m _ ↦
    ((hasDerivAt_neg_sq_pow (j + 1 - m) s).const_mul
      ((j + 1).choose m : ℝ)).mul (hasDerivAt_radialMomentIntegral hS R m s)
  convert HasDerivAt.fun_sum hterm using 1
  rw [sum_add_distrib, sum_choose_neg_sq_pow_mul_neg_eq_zero S j s, add_zero, sum_range_succ]
  simp only [Nat.sub_self, CharP.cast_eq_zero, zero_mul, mul_zero, add_zero]
  rw [radialPolyIntegral_eq_sum_radialMomentIntegral hS R j s, mul_sum]
  refine (sum_congr rfl fun m hm ↦ ?_).symm
  have hle : m ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hchoose : ((j + 1).choose m : ℝ) * ((j + 1 - m : ℕ) : ℝ) =
      (j + 1 : ℝ) * (j.choose m : ℝ) := by exact_mod_cast choose_succ_mul_sub hle
  rw [show j + 1 - m - 1 = j - m by omega]
  linear_combination (-2 * s * (-s ^ 2) ^ (j - m) * radialMomentIntegral S R m s) * hchoose

/-- Pointwise derivative `deriv (radialPolyIntegral S R 0) s = -(s * S s)`. -/
theorem deriv_radialPolyIntegral_zero {S : ℝ → ℝ} (hS : Continuous S) (R s : ℝ) :
    deriv (radialPolyIntegral S R 0) s = -(s * S s) :=
  (hasDerivAt_radialPolyIntegral_zero hS R s).deriv

/-- Pointwise derivative recurrence for `radialPolyIntegral`. -/
theorem deriv_radialPolyIntegral_succ {S : ℝ → ℝ} (hS : Continuous S) (R : ℝ) (j : ℕ) (s : ℝ) :
    deriv (radialPolyIntegral S R (j + 1)) s =
      -2 * (j + 1 : ℝ) * s * radialPolyIntegral S R j s :=
  (hasDerivAt_radialPolyIntegral_succ hS R j s).deriv

/-- Smoothness $M_m(S, R, \cdot) \in C^\infty$ for $S \in C^\infty$. -/
theorem contDiff_radialMomentIntegral {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S) (R : ℝ) (m : ℕ) :
    ContDiff ℝ ∞ (radialMomentIntegral S R m) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_radialMomentIntegral hS.continuous R m s).differentiableAt, ?_⟩
  rw [funext (deriv_radialMomentIntegral hS.continuous R m)]
  exact (hS.mul (contDiff_id.pow (2 * m + 1))).neg

/-- Smoothness $\Psi_j(S, R, \cdot) \in C^\infty$ for $S \in C^\infty$. -/
theorem contDiff_radialPolyIntegral {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S) (R : ℝ) (j : ℕ) :
    ContDiff ℝ ∞ (radialPolyIntegral S R j) := by
  rw [funext (radialPolyIntegral_eq_sum_radialMomentIntegral hS.continuous R j)]
  refine ContDiff.sum fun m _ ↦ ?_
  exact (contDiff_const.mul ((contDiff_id.pow 2).neg.pow (j - m))).mul
    (contDiff_radialMomentIntegral hS R m)

end MeasureTheory

end PolynomialDerivativeRecurrence

section IteratedDerivRecurrenceAtZero

open scoped Topology ContDiff

namespace MeasureTheory

/-- Leibniz rule at $0$ for $(c \cdot s \cdot g(s))^{(m+1)} = c(m + 1) g^{(m)}(0)$. -/
theorem iteratedDeriv_succ_const_mul_self_zero {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (c : ℝ) (m : ℕ) :
    iteratedDeriv (m + 1) (fun t ↦ c * t * g t) 0 =
      c * (m + 1 : ℝ) * iteratedDeriv m g 0 := by
  have hlin : ContDiffAt ℝ (m + 1 : ℕ) (fun t : ℝ ↦ c * t) 0 :=
    (contDiff_const.mul contDiff_id).contDiffAt
  have hd1 : deriv (fun t : ℝ ↦ c * t) = fun _ ↦ c := funext fun _ ↦ by simp
  have heq : (fun t ↦ c * t * g t) = (fun t ↦ c * t) * g := rfl
  rw [heq, iteratedDeriv_mul hlin (hg.contDiffAt.of_le (by simp)), Finset.sum_eq_single 1]
  · rw [Nat.choose_one_right, Nat.add_sub_cancel, iteratedDeriv_one, hd1]
    push_cast
    ring
  · intro i _ hi1
    rcases i with _ | _ | i
    · simp
    · exact absurd rfl hi1
    · rw [iteratedDeriv_succ', iteratedDeriv_succ', hd1]
      simp
  · intro h1
    exact absurd (Finset.mem_range.mpr (by omega)) h1

/-- Second derivative $\Psi_0''(S, R, 0) = -S(0)$ at the origin. -/
theorem iteratedDeriv_two_radialPolyIntegral_zero {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S) (R : ℝ) :
    iteratedDeriv 2 (radialPolyIntegral S R 0) 0 = -S 0 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ']
  have hderiv : deriv (radialPolyIntegral S R 0) = fun t ↦ (-1 : ℝ) * t * S t := by
    ext t
    rw [deriv_radialPolyIntegral_zero hS.continuous R t]
    ring
  rw [hderiv, iteratedDeriv_succ_const_mul_self_zero hS (-1) 0, iteratedDeriv_zero]
  ring

/-- General origin recurrence $\Psi_{j+1}^{(k+2)}(S, R, 0) = -2(j + 1)(k + 1) \Psi_j^{(k)}(S, R,
0)$. -/
theorem iteratedDeriv_succ_succ_radialPolyIntegral_succ_zero {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S)
    (R : ℝ) (j k : ℕ) :
    iteratedDeriv (k + 2) (radialPolyIntegral S R (j + 1)) 0 =
      -2 * (j + 1 : ℝ) * (k + 1 : ℝ) * iteratedDeriv k (radialPolyIntegral S R j) 0 := by
  rw [show k + 2 = (k + 1) + 1 from rfl, iteratedDeriv_succ',
    funext (deriv_radialPolyIntegral_succ hS.continuous R j),
    iteratedDeriv_succ_const_mul_self_zero (contDiff_radialPolyIntegral hS R j)
      (-2 * (j + 1 : ℝ)) k]

/-- Diagonal origin recurrence $\Psi_{j+1}^{(2j+4)}(S, R, 0) = -(2j + 2)(2j + 3) \Psi_j^{(2j+2)}(S,
R, 0)$. -/
theorem iteratedDeriv_radialPolyIntegral_succ_zero {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S)
    (R : ℝ) (j : ℕ) :
    iteratedDeriv (2 * (j + 1) + 2) (radialPolyIntegral S R (j + 1)) 0 =
      -(2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 3) *
        iteratedDeriv (2 * j + 2) (radialPolyIntegral S R j) 0 := by
  rw [show 2 * (j + 1) + 2 = (2 * j + 2) + 2 by omega,
    iteratedDeriv_succ_succ_radialPolyIntegral_succ_zero hS R j (2 * j + 2)]
  push_cast
  ring

/-- Closed-form factorial evaluation $\Psi_j^{(2j+2)}(S, R, 0) = (-1)^{j+1} (2j + 1)!\, S(0)$. -/
theorem iteratedDeriv_even_radialPolyIntegral_zero {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S)
    (R : ℝ) (j : ℕ) :
    iteratedDeriv (2 * j + 2) (radialPolyIntegral S R j) 0 =
      (-1 : ℝ) ^ (j + 1) * ((2 * j + 1).factorial : ℝ) * S 0 := by
  induction j with
  | zero =>
    rw [Nat.mul_zero, zero_add, iteratedDeriv_two_radialPolyIntegral_zero hS R]
    simp
  | succ j ih =>
    rw [iteratedDeriv_radialPolyIntegral_succ_zero hS R j, ih]
    have hfact : (2 * (j + 1) + 1).factorial =
        (2 * j + 3) * ((2 * j + 2) * (2 * j + 1).factorial) := by
      rw [show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by omega, Nat.factorial_succ,
        show 2 * j + 2 = (2 * j + 1) + 1 by omega, Nat.factorial_succ]
    rw [hfact]
    push_cast
    rw [pow_succ]
    ring

end MeasureTheory

end IteratedDerivRecurrenceAtZero

section IteratedDerivParity

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The derivative of an even function $f : \mathbb{K} \to F$ is odd. -/
theorem Function.Even.deriv {f : 𝕜 → F} (hf : f.Even) : (_root_.deriv f).Odd := fun x ↦ by
  simpa only [funext hf, neg_neg] using deriv_comp_neg f (-x)

/-- The derivative of an odd function $f : \mathbb{K} \to F$ is even. -/
theorem Function.Odd.deriv {f : 𝕜 → F} (hf : f.Odd) : (_root_.deriv f).Even := fun x ↦ by
  have h := deriv_comp_neg f x
  rw [show (fun y ↦ f (-y)) = fun y ↦ -f y from funext hf, deriv.fun_neg, neg_inj] at h
  exact h.symm

/-- Even-order iterated derivatives $f^{(2j)}$ of an even function are even. -/
theorem Function.Even.iteratedDeriv_two_mul {f : 𝕜 → F} (hf : f.Even) (j : ℕ) :
    (iteratedDeriv (2 * j) f).Even := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, iteratedDeriv_succ, iteratedDeriv_succ]
    exact ih.deriv.deriv

/-- Odd-order iterated derivatives $f^{(2j+1)}$ of an even function are odd. -/
theorem Function.Even.iteratedDeriv_two_mul_add_one {f : 𝕜 → F} (hf : f.Even) (j : ℕ) :
    (iteratedDeriv (2 * j + 1) f).Odd := by
  rw [iteratedDeriv_succ]
  exact (hf.iteratedDeriv_two_mul j).deriv

/-- If $f$ is even and $n$ is even, then $f^{(n)}$ is even. -/
theorem Function.Even.iteratedDeriv_even {f : 𝕜 → F} (hf : f.Even) {n : ℕ} (hn : Even n) :
    (iteratedDeriv n f).Even := by
  rcases hn with ⟨j, rfl⟩
  rw [← two_mul]
  exact hf.iteratedDeriv_two_mul j

/-- If $f$ is even and $n$ is odd, then $f^{(n)}$ is odd. -/
theorem Function.Even.iteratedDeriv_odd {f : 𝕜 → F} (hf : f.Even) {n : ℕ} (hn : Odd n) :
    (iteratedDeriv n f).Odd := by
  rcases hn with ⟨j, rfl⟩
  exact hf.iteratedDeriv_two_mul_add_one j

/-- Even-order iterated derivatives $f^{(2j)}$ of an odd function are odd. -/
theorem Function.Odd.iteratedDeriv_two_mul {f : 𝕜 → F} (hf : f.Odd) (j : ℕ) :
    (iteratedDeriv (2 * j) f).Odd := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, iteratedDeriv_succ, iteratedDeriv_succ]
    exact ih.deriv.deriv

/-- Odd-order iterated derivatives $f^{(2j+1)}$ of an odd function are even. -/
theorem Function.Odd.iteratedDeriv_two_mul_add_one {f : 𝕜 → F} (hf : f.Odd) (j : ℕ) :
    (iteratedDeriv (2 * j + 1) f).Even := by
  rw [iteratedDeriv_succ]
  exact (hf.iteratedDeriv_two_mul j).deriv

/-- If $f$ is odd and $n$ is even, then $f^{(n)}$ is odd. -/
theorem Function.Odd.iteratedDeriv_even {f : 𝕜 → F} (hf : f.Odd) {n : ℕ} (hn : Even n) :
    (iteratedDeriv n f).Odd := by
  rcases hn with ⟨j, rfl⟩
  rw [← two_mul]
  exact hf.iteratedDeriv_two_mul j

/-- If $f$ is odd and $n$ is odd, then $f^{(n)}$ is even. -/
theorem Function.Odd.iteratedDeriv_odd {f : 𝕜 → F} (hf : f.Odd) {n : ℕ} (hn : Odd n) :
    (iteratedDeriv n f).Even := by
  rcases hn with ⟨j, rfl⟩
  exact hf.iteratedDeriv_two_mul_add_one j

end IteratedDerivParity

section IteratedDerivParityAtZero

private lemma odd_apply_zero_of_torsionFree {α β : Type*} [NegZeroClass α] [AddCommGroup β]
    [IsAddTorsionFree β] {f : α → β} (hf : f.Odd) : f 0 = 0 :=
  IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute (n := 2) (by decide) (.all _ _)
    (by rw [two_nsmul, smul_zero, eq_neg_iff_add_eq_zero.mp (by simpa using hf 0)])

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [IsAddTorsionFree F]

/-- If $f : \mathbb{K} \to F$ is even and $F$ is additively torsion-free, then $f'(0) = 0$. -/
theorem Function.Even.deriv_zero {f : 𝕜 → F} (hf : f.Even) : _root_.deriv f 0 = 0 :=
  odd_apply_zero_of_torsionFree hf.deriv

/-- If $f$ is even, $F$ is additively torsion-free, and $n$ is odd, then $f^{(n)}(0) = 0$. -/
theorem Function.Even.iteratedDeriv_odd_zero {f : 𝕜 → F} (hf : f.Even) {n : ℕ} (hn : Odd n) :
    iteratedDeriv n f 0 = 0 :=
  odd_apply_zero_of_torsionFree (hf.iteratedDeriv_odd hn)

/-- If $f$ is even and $F$ is additively torsion-free, then $f^{(2j+1)}(0) = 0$. -/
theorem Function.Even.iteratedDeriv_two_mul_add_one_zero {f : 𝕜 → F} (hf : f.Even) (j : ℕ) :
    iteratedDeriv (2 * j + 1) f 0 = 0 :=
  hf.iteratedDeriv_odd_zero ⟨j, rfl⟩

/-- If $f$ is odd, $F$ is additively torsion-free, and $n$ is even, then $f^{(n)}(0) = 0$. -/
theorem Function.Odd.iteratedDeriv_even_zero {f : 𝕜 → F} (hf : f.Odd) {n : ℕ} (hn : Even n) :
    iteratedDeriv n f 0 = 0 :=
  odd_apply_zero_of_torsionFree (hf.iteratedDeriv_even hn)

end IteratedDerivParityAtZero

section EvenProfileTransversePolyRecurrence

open Set Filter intervalIntegral
open scoped Real Topology ContDiff Interval

namespace MeasureTheory

/-- Hadamard second-derivative radial quotient $Q_S(r) = \int_0^1 S''(t r)\, dt$. -/
noncomputable def evenRadialQuotient (S : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, iteratedDeriv 2 S (t * r)

/-- Function-level unfolding of `MeasureTheory.evenRadialQuotient`. -/
lemma evenRadialQuotient_def (S : ℝ → ℝ) :
    evenRadialQuotient S = fun r ↦ ∫ t in (0 : ℝ)..1, iteratedDeriv 2 S (t * r) := rfl

/-- Pointwise evaluation of `MeasureTheory.evenRadialQuotient`. -/
@[simp low, grind =]
theorem evenRadialQuotient_apply (S : ℝ → ℝ) (r : ℝ) :
    evenRadialQuotient S r = ∫ t in (0 : ℝ)..1, iteratedDeriv 2 S (t * r) := rfl

/-- At $r = 0$, the Hadamard radial quotient $Q_S(0)$ evaluates to $S''(0)$. -/
@[simp, grind =]
theorem evenRadialQuotient_zero (S : ℝ → ℝ) :
    evenRadialQuotient S 0 = iteratedDeriv 2 S 0 := by simp [evenRadialQuotient]

/-- Hadamard division identity $S'(r) = r\, Q_S(r)$ for even $S \in C^\infty(\mathbb{R})$. -/
theorem deriv_eq_mul_evenRadialQuotient {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S)
    (heven : Function.Even S) (r : ℝ) :
    deriv S r = r * evenRadialQuotient S r := by
  let g : ℝ → ℝ := fun t ↦ deriv S (t * r)
  have hS1_cd : ContDiff ℝ ∞ (deriv S) := (contDiff_infty_iff_deriv.mp hS).2
  have hg_cd : ContDiff ℝ 1 g :=
    (hS1_cd.of_le (by simp)).comp (contDiff_id.mul contDiff_const)
  have hg_deriv : ∀ t : ℝ, deriv g t = r * iteratedDeriv 2 S (t * r) := fun t ↦ by
    have hd1 : HasDerivAt (deriv S) (iteratedDeriv 2 S (t * r)) (t * r) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      exact ((contDiff_infty_iff_deriv.mp hS1_cd).1 (t * r)).hasDerivAt
    have hd2 : HasDerivAt (fun u : ℝ ↦ u * r) r t := by simpa using (hasDerivAt_id t).mul_const r
    have hcomp := hd1.comp t hd2
    have hcomp' : HasDerivAt g (iteratedDeriv 2 S (t * r) * r) t := hcomp
    rw [hcomp'.deriv, mul_comm]
  have hftc := integral_deriv_of_contDiffOn_uIcc (a := (0 : ℝ)) (b := 1) hg_cd.contDiffOn
  have hg0 : g 0 = 0 := by simp [g, heven.deriv_zero]
  have hg1 : g 1 = deriv S r := by simp [g]
  rw [hg0, hg1, sub_zero] at hftc
  simp_rw [hg_deriv, intervalIntegral.integral_const_mul] at hftc
  exact hftc.symm

private lemma hasDerivAt_intervalIntegral_of_continuous_deriv
    {K K' : ℝ → ℝ → ℝ} (hK : Continuous (Function.uncurry K))
    (hK' : Continuous (Function.uncurry K'))
    (hderiv : ∀ s ρ, HasDerivAt (fun t ↦ K t ρ) (K' s ρ) s) (a b s₀ : ℝ) :
    HasDerivAt (fun s ↦ ∫ ρ in a..b, K s ρ) (∫ ρ in a..b, K' s₀ ρ) s₀ := by
  have hcomp : IsCompact (Metric.closedBall s₀ 1 ×ˢ uIcc a b) :=
    (isCompact_closedBall s₀ 1).prod isCompact_uIcc
  obtain ⟨C, hC⟩ :=
    hcomp.exists_bound_of_continuousOn (continuous_norm.comp hK').continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.closedBall s₀ 1) (bound := fun _ ↦ C)
    (Metric.closedBall_mem_nhds s₀ zero_lt_one) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · exact Eventually.of_forall fun s ↦
      (hK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (hK.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  · exact (hK'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun ρ hρ s hs ↦ by
      simpa using hC (s, ρ) ⟨hs, uIoc_subset_uIcc hρ⟩
  · exact Eventually.of_forall fun ρ _ s _ ↦ hderiv s ρ

private lemma hasDerivAt_intervalIntegral_pow_mul_comp_mul {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G)
    (k : ℕ) (r : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ∫ t in (0 : ℝ)..1, t ^ k * G (t * u))
      (∫ t in (0 : ℝ)..1, t ^ (k + 1) * deriv G (t * r)) r := by
  let K : ℝ → ℝ → ℝ := fun u t ↦ t ^ k * G (t * u)
  let K' : ℝ → ℝ → ℝ := fun u t ↦ t ^ (k + 1) * deriv G (t * u)
  have hG_cont : Continuous G := hG.continuous
  have hG'_cont : Continuous (deriv G) := hG.continuous_deriv le_rfl
  have hK : Continuous (Function.uncurry K) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.2 ^ k * G (p.2 * p.1))
  have hK' : Continuous (Function.uncurry K') :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.2 ^ (k + 1) * deriv G (p.2 * p.1))
  have hderiv : ∀ u t, HasDerivAt (fun v ↦ K v t) (K' u t) u := fun u t ↦ by
    have hd_lin : HasDerivAt (fun v : ℝ ↦ t * v) t u := by
      simpa using (hasDerivAt_id u).const_mul t
    have hdG : HasDerivAt G (deriv G (t * u)) (t * u) :=
      ((hG.differentiable one_ne_zero).differentiableAt).hasDerivAt
    have hcomp : HasDerivAt (fun v ↦ K v t) (t ^ k * (deriv G (t * u) * t)) u :=
      (hdG.comp u hd_lin).const_mul (t ^ k)
    convert hcomp using 1
    dsimp only [K']
    rw [pow_succ]
    ring
  exact hasDerivAt_intervalIntegral_of_continuous_deriv hK hK' hderiv 0 1 r

private lemma contDiff_nat_intervalIntegral_pow_mul_comp_mul (m : ℕ) {G : ℝ → ℝ}
    (hG : ContDiff ℝ ∞ G) (k : ℕ) :
    ContDiff ℝ m (fun r : ℝ ↦ ∫ t in (0 : ℝ)..1, t ^ k * G (t * r)) := by
  induction m generalizing G k with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact Differentiable.continuous fun r ↦
      (hasDerivAt_intervalIntegral_pow_mul_comp_mul (hG.of_le (by simp)) k r).differentiableAt
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun r ↦ (hasDerivAt_intervalIntegral_pow_mul_comp_mul
      (hG.of_le (by simp)) k r).differentiableAt, by simp, ?_⟩
    rw [funext fun r ↦
      (hasDerivAt_intervalIntegral_pow_mul_comp_mul (hG.of_le (by simp)) k r).deriv]
    exact ih (contDiff_infty_iff_deriv.mp hG).2 (k + 1)

/-- Smoothness $Q_S \in C^\infty(\mathbb{R})$ for $S \in C^\infty(\mathbb{R})$. -/
theorem contDiff_evenRadialQuotient {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S) :
    ContDiff ℝ ∞ (evenRadialQuotient S) := by
  have heq : evenRadialQuotient S = fun r : ℝ ↦
      ∫ t in (0 : ℝ)..1, t ^ 0 * iteratedDeriv 2 S (t * r) := funext fun r ↦ by
    simp [evenRadialQuotient]
  rw [heq]
  have hS2 : ContDiff ℝ ∞ (iteratedDeriv 2 S) := by
    rw [iteratedDeriv_eq_iterate]
    exact hS.iterate_deriv 2
  exact contDiff_infty.mpr fun m ↦ contDiff_nat_intervalIntegral_pow_mul_comp_mul m hS2 0

/-- Even symmetry $Q_S(-r) = Q_S(r)$ for even $S$. -/
theorem evenRadialQuotient_neg {S : ℝ → ℝ} (heven : Function.Even S) (r : ℝ) :
    evenRadialQuotient S (-r) = evenRadialQuotient S r := by
  rw [evenRadialQuotient_apply, evenRadialQuotient_apply]
  exact integral_congr fun t _ ↦ by simpa [mul_neg] using heven.iteratedDeriv_two_mul 1 (t * r)

/-- Evenness of `evenRadialQuotient` for even $S$. -/
theorem even_evenRadialQuotient {S : ℝ → ℝ} (heven : Function.Even S) :
    Function.Even (evenRadialQuotient S) :=
  evenRadialQuotient_neg heven

/-- Away from $0$, $Q_S(r) = S'(r) / r$ for even $S \in C^\infty(\mathbb{R})$. -/
theorem evenRadialQuotient_eq_div {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S)
    (heven : Function.Even S) {r : ℝ} (hr : r ≠ 0) :
    evenRadialQuotient S r = deriv S r / r := by
  rw [deriv_eq_mul_evenRadialQuotient hS heven r, mul_div_cancel_left₀ _ hr]

/-- For any even function $S : \mathbb{R} \to \mathbb{R}$ and $r \in \mathbb{R}$,
$S(|r|) = S(r)$. -/
theorem even_apply_abs {S : ℝ → ℝ} (heven : Function.Even S) (r : ℝ) : S |r| = S r := by
  rcases le_total 0 r with hr | hr <;> simp [abs_of_nonneg, abs_of_nonpos, hr, heven.eq]

private lemma deriv_eq_zero_of_ge {F : ℝ → ℝ} {a : ℝ} (hF : ContDiff ℝ 1 F)
    (hsupp : ∀ v, a ≤ v → F v = 0) {u : ℝ} (hu : a ≤ u) :
    deriv F u = 0 := by
  have hgt : ∀ v > a, deriv F v = 0 := fun v hv ↦ by
    have heq : F =ᶠ[𝓝 v] 0 := (eventually_gt_nhds hv).mono fun w hw ↦ hsupp w hw.le
    exact heq.deriv_eq.trans (deriv_const v 0)
  rcases eq_or_lt_of_le hu with rfl | hlt
  · exact tendsto_nhds_unique
      ((hF.continuous_deriv le_rfl).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi a)))
      (tendsto_const_nhds.congr'
        (eventually_nhdsWithin_of_forall fun v (hv : a < v) ↦ (hgt v hv).symm))
  · exact hgt u hlt

/-- If an even $C^1$ function $S : \mathbb{R} \to \mathbb{R}$ vanishes for $|r| \ge R$, then
$S'(r) = 0$ for all $|r| \ge R$. -/
theorem deriv_eq_zero_of_abs_ge {S : ℝ → ℝ} (hS : ContDiff ℝ 1 S)
    (heven : Function.Even S) {R : ℝ} (hsupp : ∀ r, R ≤ |r| → S r = 0)
    {r : ℝ} (hr : R ≤ |r|) : deriv S r = 0 := by
  have hge_zero : ∀ u : ℝ, R ≤ u → deriv S u = 0 := fun u hu ↦
    deriv_eq_zero_of_ge hS (fun v hv ↦ hsupp v (hv.trans (le_abs_self v))) hu
  rcases le_abs.mp hr with hge | hle
  · exact hge_zero r hge
  · have hneg := heven.deriv (-r)
    rw [neg_neg, hge_zero (-r) hle] at hneg
    linarith

/-- Support preservation: if even $S \in C^\infty$ vanishes outside $(-R, R)$ ($R > 0$), then so
does $Q_S$. -/
theorem evenRadialQuotient_eq_zero_of_abs_ge {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S)
    (heven : Function.Even S) {R : ℝ} (hR : 0 < R) (hsupp : ∀ r, R ≤ |r| → S r = 0)
    {r : ℝ} (hr : R ≤ |r|) : evenRadialQuotient S r = 0 := by
  have hr_ne : r ≠ 0 := fun hr0 ↦ by simp [hr0, hR.not_ge] at hr
  rw [evenRadialQuotient_eq_div hS heven hr_ne,
    deriv_eq_zero_of_abs_ge (hS.of_le (by simp)) heven hsupp hr, zero_div]

/-- Universal smooth chain rule $\frac{d}{dt}\big|_{t=s} S(\sqrt{t^2 + \rho^2}) =
s\, Q_S(\sqrt{s^2 + \rho^2})$ for even $S \in C^\infty$. -/
theorem hasDerivAt_even_comp_sqrt_sq_add_sq {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S)
    (heven : Function.Even S) (s ρ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ S √(t ^ 2 + ρ ^ 2))
      (s * evenRadialQuotient S √(s ^ 2 + ρ ^ 2)) s := by
  by_cases hρ : ρ = 0
  · subst hρ
    have hfun : (fun t : ℝ ↦ S √(t ^ 2 + 0 ^ 2)) = S := by
      ext t
      rw [sq (0 : ℝ), mul_zero, add_zero, Real.sqrt_sq_eq_abs, even_apply_abs heven]
    have hval : s * evenRadialQuotient S √(s ^ 2 + 0 ^ 2) = deriv S s := by
      rw [sq (0 : ℝ), mul_zero, add_zero, Real.sqrt_sq_eq_abs,
        even_apply_abs (even_evenRadialQuotient heven),
        ← deriv_eq_mul_evenRadialQuotient hS heven]
    rw [hfun, hval]
    exact ((hS.differentiable (by simp)).differentiableAt).hasDerivAt
  · have hpos : 0 < s ^ 2 + ρ ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg s) (sq_pos_of_ne_zero hρ)
    have hne : √(s ^ 2 + ρ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hd_sq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + ρ ^ 2) (2 * s) s := by
      convert (hasDerivAt_pow 2 s).add_const (ρ ^ 2) using 1
      ring
    have hdS : HasDerivAt S (deriv S √(s ^ 2 + ρ ^ 2)) √(s ^ 2 + ρ ^ 2) :=
      ((hS.differentiable (by simp)).differentiableAt).hasDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ S √(t ^ 2 + ρ ^ 2))
        (deriv S √(s ^ 2 + ρ ^ 2) * (2 * s / (2 * √(s ^ 2 + ρ ^ 2)))) s :=
      hdS.comp s (hd_sq.sqrt hpos.ne')
    convert hcomp using 1
    rw [deriv_eq_mul_evenRadialQuotient hS heven √(s ^ 2 + ρ ^ 2)]
    field_simp [hne]

/-- The $j$-th transverse polynomial integral $\widetilde{\Omega}_j(S, R, s) =
\int_{-R}^R S(\sqrt{s^2 + \rho^2})\, \rho^{2j}\, d\rho$. -/
noncomputable def evenTransversePolyIntegral (S : ℝ → ℝ) (R : ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  ∫ ρ in (-R)..R, S √(s ^ 2 + ρ ^ 2) * ρ ^ (2 * j)

/-- Function-level unfolding of `MeasureTheory.evenTransversePolyIntegral`. -/
lemma evenTransversePolyIntegral_def (S : ℝ → ℝ) (R : ℝ) (j : ℕ) :
    evenTransversePolyIntegral S R j =
      fun s ↦ ∫ ρ in (-R)..R, S √(s ^ 2 + ρ ^ 2) * ρ ^ (2 * j) := rfl

/-- Pointwise evaluation of `MeasureTheory.evenTransversePolyIntegral`. -/
@[simp low, grind =]
theorem evenTransversePolyIntegral_apply (S : ℝ → ℝ) (R : ℝ) (j : ℕ) (s : ℝ) :
    evenTransversePolyIntegral S R j s = ∫ ρ in (-R)..R, S √(s ^ 2 + ρ ^ 2) * ρ ^ (2 * j) := rfl

/-- Reflection invariance $\widetilde{\Omega}_j(S, R, -s) = \widetilde{\Omega}_j(S, R, s)$. -/
@[simp, grind =]
theorem evenTransversePolyIntegral_neg (S : ℝ → ℝ) (R : ℝ) (j : ℕ) (s : ℝ) :
    evenTransversePolyIntegral S R j (-s) = evenTransversePolyIntegral S R j s := by
  simp [evenTransversePolyIntegral]

/-- Evenness of $s \mapsto \widetilde{\Omega}_j(S, R, s)$. -/
theorem even_evenTransversePolyIntegral (S : ℝ → ℝ) (R : ℝ) (j : ℕ) :
    Function.Even (evenTransversePolyIntegral S R j) :=
  evenTransversePolyIntegral_neg S R j

/-- Absolute-value invariance $\widetilde{\Omega}_j(S, R, |s|) = \widetilde{\Omega}_j(S, R, s)$. -/
@[simp, grind =]
theorem evenTransversePolyIntegral_abs (S : ℝ → ℝ) (R : ℝ) (j : ℕ) (s : ℝ) :
    evenTransversePolyIntegral S R j |s| = evenTransversePolyIntegral S R j s :=
  even_apply_abs (even_evenTransversePolyIntegral S R j) s

/-- Vanishing of $\widetilde{\Omega}_j(S, R, s)$ outside $(-R, R)$ when $S$ vanishes outside
$(-R, R)$ ($R \ge 0$). -/
theorem evenTransversePolyIntegral_eq_zero_of_abs_ge {S : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ r, R ≤ |r| → S r = 0) (j : ℕ) {s : ℝ} (hs : R ≤ |s|) :
    evenTransversePolyIntegral S R j s = 0 := by
  rw [evenTransversePolyIntegral_apply]
  have hzero : ∀ ρ : ℝ, S √(s ^ 2 + ρ ^ 2) * ρ ^ (2 * j) = 0 := fun ρ ↦ by
    have h1 : R ^ 2 ≤ s ^ 2 := by rwa [sq_le_sq, abs_of_nonneg hR]
    have h2 : R ≤ |√(s ^ 2 + ρ ^ 2)| := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_sq hR]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ρ])
    simp [hsupp _ h2]
  simp [hzero]

/-- Differentiation under the integral sign $\frac{d}{ds}\widetilde{\Omega}_j(S, R, s) =
s\, \widetilde{\Omega}_j(Q_S, R, s)$ for even $S \in C^\infty$. -/
theorem hasDerivAt_evenTransversePolyIntegral {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S)
    (heven : Function.Even S) (R : ℝ) (j : ℕ) (s : ℝ) :
    HasDerivAt (evenTransversePolyIntegral S R j)
      (s * evenTransversePolyIntegral (evenRadialQuotient S) R j s) s := by
  let K : ℝ → ℝ → ℝ := fun t ρ ↦ S √(t ^ 2 + ρ ^ 2) * ρ ^ (2 * j)
  let K' : ℝ → ℝ → ℝ := fun t ρ ↦ t * (evenRadialQuotient S √(t ^ 2 + ρ ^ 2) * ρ ^ (2 * j))
  have hS_cont : Continuous S := hS.continuous
  have hQ_cont : Continuous (evenRadialQuotient S) := (contDiff_evenRadialQuotient hS).continuous
  have hK : Continuous (Function.uncurry K) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ S √(p.1 ^ 2 + p.2 ^ 2) * p.2 ^ (2 * j))
  have hK' : Continuous (Function.uncurry K') :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      p.1 * (evenRadialQuotient S √(p.1 ^ 2 + p.2 ^ 2) * p.2 ^ (2 * j)))
  have hderiv : ∀ t ρ, HasDerivAt (fun u ↦ K u ρ) (K' t ρ) t := fun t ρ ↦ by
    convert (hasDerivAt_even_comp_sqrt_sq_add_sq hS heven t ρ).mul_const (ρ ^ (2 * j)) using 1
    dsimp only [K']
    ring
  have hd : HasDerivAt (evenTransversePolyIntegral S R j) (∫ ρ in (-R)..R, K' s ρ) s :=
    hasDerivAt_intervalIntegral_of_continuous_deriv hK hK' hderiv (-R) R s
  convert hd using 1
  rw [evenTransversePolyIntegral_apply, ← intervalIntegral.integral_const_mul]

/-- Pointwise derivative `deriv (evenTransversePolyIntegral S R j) s = s * ...`. -/
theorem deriv_evenTransversePolyIntegral {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S)
    (heven : Function.Even S) (R : ℝ) (j : ℕ) (s : ℝ) :
    deriv (evenTransversePolyIntegral S R j) s =
      s * evenTransversePolyIntegral (evenRadialQuotient S) R j s :=
  (hasDerivAt_evenTransversePolyIntegral hS heven R j s).deriv

private lemma contDiff_nat_evenTransversePolyIntegral (m : ℕ) {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S)
    (heven : Function.Even S) (R : ℝ) (j : ℕ) :
    ContDiff ℝ m (evenTransversePolyIntegral S R j) := by
  induction m generalizing S with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact Differentiable.continuous fun s ↦
      (hasDerivAt_evenTransversePolyIntegral hS heven R j s).differentiableAt
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun s ↦ (hasDerivAt_evenTransversePolyIntegral hS heven R j s).differentiableAt,
      by simp, ?_⟩
    rw [funext (deriv_evenTransversePolyIntegral hS heven R j)]
    exact contDiff_id.mul (ih (contDiff_evenRadialQuotient hS) (even_evenRadialQuotient heven))

/-- Smoothness $\widetilde{\Omega}_j(S, R, \cdot) \in C^\infty(\mathbb{R})$ for even
$S \in C^\infty(\mathbb{R})$. -/
theorem contDiff_evenTransversePolyIntegral {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S)
    (heven : Function.Even S) (R : ℝ) (j : ℕ) :
    ContDiff ℝ ∞ (evenTransversePolyIntegral S R j) :=
  contDiff_infty.mpr fun m ↦ contDiff_nat_evenTransversePolyIntegral m hS heven R j

private lemma hasDerivAt_pow_odd_mul_even_comp_sqrt_sq_add_sq {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S)
    (heven : Function.Even S) (j : ℕ) (s ρ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ u ^ (2 * j + 1) * S √(s ^ 2 + u ^ 2))
      ((2 * (j : ℝ) + 1) * (S √(s ^ 2 + ρ ^ 2) * ρ ^ (2 * j)) +
        evenRadialQuotient S √(s ^ 2 + ρ ^ 2) * ρ ^ (2 * (j + 1))) ρ := by
  have hd_S : HasDerivAt (fun u : ℝ ↦ S √(s ^ 2 + u ^ 2))
      (ρ * evenRadialQuotient S √(s ^ 2 + ρ ^ 2)) ρ := by
    have hcomm : (fun u : ℝ ↦ S √(s ^ 2 + u ^ 2)) = fun u : ℝ ↦ S √(u ^ 2 + s ^ 2) :=
      funext fun u ↦ by rw [add_comm (s ^ 2)]
    rw [hcomm, add_comm (s ^ 2)]
    exact hasDerivAt_even_comp_sqrt_sq_add_sq hS heven ρ s
  have hdpow : HasDerivAt (fun u : ℝ ↦ u ^ (2 * j + 1)) ((2 * j + 1 : ℕ) * ρ ^ (2 * j)) ρ := by
    simpa using hasDerivAt_pow (2 * j + 1) ρ
  have hpow : ρ ^ (2 * j + 1) * ρ = ρ ^ (2 * (j + 1)) := by
    rw [← pow_succ, show 2 * j + 1 + 1 = 2 * (j + 1) by omega]
  convert hdpow.mul hd_S using 1
  push_cast
  rw [← hpow]
  ring

/-- Integration by parts $\widetilde{\Omega}_{j+1}(Q_S, R, s) = -(2j + 1)\widetilde{\Omega}_j(S, R,
s)$ when $S(\sqrt{s^2 + R^2}) = 0$. -/
theorem evenTransversePolyIntegral_evenRadialQuotient_succ_eq {S : ℝ → ℝ}
    (hS : ContDiff ℝ ∞ S) (heven : Function.Even S)
    (R : ℝ) (j : ℕ) (s : ℝ) (hR : S √(s ^ 2 + R ^ 2) = 0) :
    evenTransversePolyIntegral (evenRadialQuotient S) R (j + 1) s =
      -(2 * (j : ℝ) + 1) * evenTransversePolyIntegral S R j s := by
  let H : ℝ → ℝ := fun ρ ↦ ρ ^ (2 * j + 1) * S √(s ^ 2 + ρ ^ 2)
  have hS_cont : Continuous S := hS.continuous
  have hQ_cont : Continuous (evenRadialQuotient S) := (contDiff_evenRadialQuotient hS).continuous
  have hH_deriv : ∀ ρ : ℝ, deriv H ρ =
      (2 * (j : ℝ) + 1) * (S √(s ^ 2 + ρ ^ 2) * ρ ^ (2 * j)) +
        evenRadialQuotient S √(s ^ 2 + ρ ^ 2) * ρ ^ (2 * (j + 1)) :=
    fun ρ ↦ (hasDerivAt_pow_odd_mul_even_comp_sqrt_sq_add_sq hS heven j s ρ).deriv
  have hH_cd : ContDiff ℝ 1 H := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun ρ ↦
      (hasDerivAt_pow_odd_mul_even_comp_sqrt_sq_add_sq hS heven j s ρ).differentiableAt, ?_⟩
    rw [funext hH_deriv]
    fun_prop
  have hftc := integral_deriv_of_contDiffOn_uIcc (a := -R) (b := R) hH_cd.contDiffOn
  have hHR : H R = 0 := by simp [H, hR]
  have hHmR : H (-R) = 0 := by simp [H, hR]
  rw [hHR, hHmR, sub_self] at hftc
  simp_rw [hH_deriv] at hftc
  have hint1 : IntervalIntegrable
      (fun ρ : ℝ ↦ (2 * (j : ℝ) + 1) * (S √(s ^ 2 + ρ ^ 2) * ρ ^ (2 * j))) volume (-R) R :=
    (by fun_prop : Continuous _).intervalIntegrable (-R) R
  have hint2 : IntervalIntegrable
      (fun ρ : ℝ ↦ evenRadialQuotient S √(s ^ 2 + ρ ^ 2) * ρ ^ (2 * (j + 1))) volume (-R) R :=
    (by fun_prop : Continuous _).intervalIntegrable (-R) R
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul] at hftc
  rw [evenTransversePolyIntegral_apply, evenTransversePolyIntegral_apply]
  linarith

/-- Derivative recurrence $\frac{d}{ds}\widetilde{\Omega}_{j+1}(S, R, s) =
-(2j + 1) s\, \widetilde{\Omega}_j(S, R, s)$ for compactly supported even $S \in C^\infty$. -/
theorem hasDerivAt_evenTransversePolyIntegral_succ {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S)
    (heven : Function.Even S) {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ r, R ≤ |r| → S r = 0)
    (j : ℕ) (s : ℝ) :
    HasDerivAt (evenTransversePolyIntegral S R (j + 1))
      (-(2 * (j : ℝ) + 1) * s * evenTransversePolyIntegral S R j s) s := by
  have hSR : S √(s ^ 2 + R ^ 2) = 0 := by
    refine hsupp √(s ^ 2 + R ^ 2) ?_
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    calc R = √(R ^ 2) := (Real.sqrt_sq hR).symm
      _ ≤ √(s ^ 2 + R ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg s])
  have hd := hasDerivAt_evenTransversePolyIntegral hS heven R (j + 1) s
  rw [evenTransversePolyIntegral_evenRadialQuotient_succ_eq hS heven R j s hSR] at hd
  convert hd using 1
  ring

/-- Pointwise derivative recurrence for `evenTransversePolyIntegral`. -/
theorem deriv_evenTransversePolyIntegral_succ {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S)
    (heven : Function.Even S) {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ r, R ≤ |r| → S r = 0)
    (j : ℕ) (s : ℝ) :
    deriv (evenTransversePolyIntegral S R (j + 1)) s =
      -(2 * (j : ℝ) + 1) * s * evenTransversePolyIntegral S R j s :=
  (hasDerivAt_evenTransversePolyIntegral_succ hS heven hR hsupp j s).deriv

/-- Origin recurrence $\widetilde{\Omega}_{j+1}^{(k+2)}(S, R, 0) =
-(2j + 1)(k + 1)\, \widetilde{\Omega}_j^{(k)}(S, R, 0)$. -/
theorem iteratedDeriv_succ_succ_evenTransversePolyIntegral_succ_zero {S : ℝ → ℝ}
    (hS : ContDiff ℝ ∞ S) (heven : Function.Even S) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ r, R ≤ |r| → S r = 0) (j k : ℕ) :
    iteratedDeriv (k + 2) (evenTransversePolyIntegral S R (j + 1)) 0 =
      -(2 * (j : ℝ) + 1) * (k + 1 : ℝ) *
        iteratedDeriv k (evenTransversePolyIntegral S R j) 0 := by
  rw [show k + 2 = (k + 1) + 1 from rfl, iteratedDeriv_succ',
    funext (deriv_evenTransversePolyIntegral_succ hS heven hR hsupp j),
    iteratedDeriv_succ_const_mul_self_zero
      (contDiff_evenTransversePolyIntegral hS heven R j) (-(2 * (j : ℝ) + 1)) k]

/-- Closed-form origin evaluation $\widetilde{\Omega}_j^{(2j)}(S, R, 0) =
(-1)^j \left(\prod_{k=0}^{j-1} (2k + 1)^2\right) \widetilde{\Omega}_0(S, R, 0)$. -/
theorem iteratedDeriv_even_evenTransversePolyIntegral_zero {S : ℝ → ℝ}
    (hS : ContDiff ℝ ∞ S) (heven : Function.Even S) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ r, R ≤ |r| → S r = 0) (j : ℕ) :
    iteratedDeriv (2 * j) (evenTransversePolyIntegral S R j) 0 =
      (-1 : ℝ) ^ j * (∏ m ∈ Finset.range j, (2 * (m : ℝ) + 1) ^ 2) *
        evenTransversePolyIntegral S R 0 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 from rfl,
      iteratedDeriv_succ_succ_evenTransversePolyIntegral_succ_zero hS heven hR hsupp j (2 * j),
      ih, Finset.prod_range_succ, pow_succ]
    push_cast
    ring

end MeasureTheory

end EvenProfileTransversePolyRecurrence
