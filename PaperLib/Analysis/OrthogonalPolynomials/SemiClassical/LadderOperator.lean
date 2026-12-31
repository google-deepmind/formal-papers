module

public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.MonicOrthogonal
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Chen--Ismail Ladder Operators and Compatibility Conditions

This module develops the general Chen--Ismail ladder operator formalism for monic orthogonal
polynomial sequences $\{P_n\}_{n \ge 0}$ on an arbitrary subset $s \subseteq \mathbb{R}$ with
respect to a weight $w : \mathbb{R} \to \mathbb{R}$, external potential derivative
$v' : \mathbb{R} \to \mathbb{R}$, and difference-quotient kernel $K : \mathbb{R} \to \mathbb{R}
\to \mathbb{R}$ satisfying $K(z, y)(z - y) = v'(z) - v'(y)$ on $D \times s$.

## Main declarations

* `Polynomial.chenIsmailA`, `Polynomial.chenIsmailB`: the Chen--Ismail ladder operator coefficients
  $A_n(z)$ and $B_n(z)$.
* `Polynomial.HasLadderIBP`: `Prop`-valued structure packaging the difference-quotient identity,
  polynomial integrability conditions, and weighted integration by parts on $s$.
* `Polynomial.HasLadderIBP.lowering_eq`, `Polynomial.HasLadderIBP.lowering_hasDerivAt`,
  `Polynomial.HasLadderIBP.lowering_deriv`: the lowering differential-difference relation
  $P_n'(z) + B_n(z) P_n(z) = \beta_n A_n(z) P_{n-1}(z)$.
* `Polynomial.HasLadderIBP.raising_eq`, `Polynomial.HasLadderIBP.raising_eq_pred`,
  `Polynomial.HasLadderIBP.raising_hasDerivAt`, `Polynomial.HasLadderIBP.raising_deriv`: the
  raising differential-difference relation
  $P_n'(z) - (B_{n+1}(z) + v'(z)) P_n(z) = -A_n(z) P_{n+1}(z)$.
* `Polynomial.HasLadderIBP.compatibility_s1`: the first compatibility identity $(S_1)$,
  $B_{n+1}(z) + B_n(z) = (z - \alpha_n) A_n(z) - v'(z)$.
* `Polynomial.HasLadderIBP.compatibility_s2`: the second compatibility identity $(S_2)$,
  $1 + (z - \alpha_n)(B_{n+1}(z) - B_n(z)) = \beta_{n+1} A_{n+1}(z) - \beta_n A_{n-1}(z)$.
* `Polynomial.HasLadderIBP.compatibility_s2prime`: the summed compatibility identity $(S_2')$,
  $B_n(z)^2 + v'(z) B_n(z) + \sum_{j=0}^{n-1} A_j(z) = \beta_n A_n(z) A_{n-1}(z)$.
* `Polynomial.hasLadderIBP_gaussian`, `Polynomial.isMonicOrthogonalOn_gaussian`,
  `Polynomial.not_hasLadderIBP_const_one`: positive and negative non-vacuity witnesses.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Polynomial

namespace Polynomial

/-! ### Chen--Ismail coefficients and integration-by-parts hypotheses -/

/-- The Chen--Ismail ladder operator coefficient
`A_n(z) = (∫ y in s, K(z, y) * (P_n(y))^2 * w(y)) / h_n` associated with the difference-quotient
kernel `K` of the external potential derivative `v'`. -/
noncomputable def chenIsmailA (s : Set ℝ) (w : ℝ → ℝ) (K : ℝ → ℝ → ℝ)
    (P : ℕ → ℝ[X]) (h : ℕ → ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  (∫ y in s, K z y * ((P n).eval y) ^ 2 * w y) / h n

theorem chenIsmailA_def (s : Set ℝ) (w : ℝ → ℝ) (K : ℝ → ℝ → ℝ)
    (P : ℕ → ℝ[X]) (h : ℕ → ℝ) (n : ℕ) (z : ℝ) :
    chenIsmailA s w K P h n z = (∫ y in s, K z y * ((P n).eval y) ^ 2 * w y) / h n :=
  rfl

/-- The Chen--Ismail ladder operator coefficient
`B_n(z) = (∫ y in s, K(z, y) * P_n(y) * P_{n-1}(y) * w(y)) / h_{n-1}` for `n ≥ 1`, and
`B_0(z) = 0`. -/
noncomputable def chenIsmailB (s : Set ℝ) (w : ℝ → ℝ) (K : ℝ → ℝ → ℝ)
    (P : ℕ → ℝ[X]) (h : ℕ → ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  if n = 0 then 0
  else (∫ y in s, K z y * (P n).eval y * (P (n - 1)).eval y * w y) / h (n - 1)

theorem chenIsmailB_def (s : Set ℝ) (w : ℝ → ℝ) (K : ℝ → ℝ → ℝ)
    (P : ℕ → ℝ[X]) (h : ℕ → ℝ) (n : ℕ) (z : ℝ) :
    chenIsmailB s w K P h n z =
      if n = 0 then 0
      else (∫ y in s, K z y * (P n).eval y * (P (n - 1)).eval y * w y) / h (n - 1) :=
  rfl

@[simp, grind =]
theorem chenIsmailB_zero (s : Set ℝ) (w : ℝ → ℝ) (K : ℝ → ℝ → ℝ)
    (P : ℕ → ℝ[X]) (h : ℕ → ℝ) (z : ℝ) :
    chenIsmailB s w K P h 0 z = 0 :=
  rfl

@[simp, grind =]
theorem chenIsmailB_succ (s : Set ℝ) (w : ℝ → ℝ) (K : ℝ → ℝ → ℝ)
    (P : ℕ → ℝ[X]) (h : ℕ → ℝ) (n : ℕ) (z : ℝ) :
    chenIsmailB s w K P h (n + 1) z =
      (∫ y in s, K z y * (P (n + 1)).eval y * (P n).eval y * w y) / h n := by
  simp [chenIsmailB_def]

/-- Integration-by-parts and difference-quotient kernel hypotheses on a set `s : Set ℝ` for a
weight `w`, potential derivative `v'`, kernel `K`, and domain `D : Set ℝ`. Mathematically,
`K(z, y) = (v'(z) - v'(y)) / (z - y)` for `y ≠ z`, and boundary terms vanish so that
`∫_s Q(y) v'(y) w(y) dy = ∫_s Q'(y) w(y) dy` for every polynomial `Q`. -/
structure HasLadderIBP (s : Set ℝ) (w : ℝ → ℝ) (v' : ℝ → ℝ) (K : ℝ → ℝ → ℝ)
    (D : Set ℝ) : Prop where
  /-- The integration domain `s` is null-measurable with respect to Lebesgue measure. -/
  nullMeasurableSet : MeasureTheory.NullMeasurableSet s
  /-- Difference-quotient identity `K(z, y) * (z - y) = v'(z) - v'(y)` on `D × s`. -/
  kernel_mul_sub : ∀ z ∈ D, ∀ y ∈ s, K z y * (z - y) = v' z - v' y
  /-- Integrability of `K(z, y) Q(y) w(y)` on `s` for every `z ∈ D` and polynomial `Q`. -/
  integrable_kernel :
    ∀ z ∈ D, ∀ Q : ℝ[X], MeasureTheory.IntegrableOn (fun y ↦ K z y * Q.eval y * w y) s
  /-- Integrability of `Q(y) v'(y) w(y)` on `s` for every polynomial `Q`. -/
  integrable_vDeriv :
    ∀ Q : ℝ[X], MeasureTheory.IntegrableOn (fun y ↦ Q.eval y * v' y * w y) s
  /-- Weighted integration by parts `∫_s Q(y) v'(y) w(y) = ∫_s Q'(y) w(y)` for all `Q`. -/
  ibp :
    ∀ Q : ℝ[X],
      ∫ y in s, Q.eval y * v' y * w y = ∫ y in s, (Polynomial.derivative Q).eval y * w y

/-! ### Private polynomial degree helpers -/

private lemma derivative_eq_zero_or_natDegree_lt {Q : ℝ[X]} {n : ℕ}
    (hd : Q.natDegree ≤ n) :
    Polynomial.derivative Q = 0 ∨ (Polynomial.derivative Q).natDegree < n := by
  by_cases h0 : Polynomial.derivative Q = 0
  · exact Or.inl h0
  · refine Or.inr ?_
    have hpos : 0 < Q.natDegree := by
      by_contra hle
      push Not at hle
      have hC : Q = C (Q.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hle)
      exact h0 (by rw [hC, derivative_C])
    exact lt_of_lt_of_le (lt_of_le_of_lt (natDegree_derivative_le Q) (Nat.sub_lt hpos one_pos)) hd

private lemma derivative_sub_C_mul_eq_zero_or_natDegree_lt {p q : ℝ[X]} {m : ℕ}
    (hp : p.Monic) (hdp : p.natDegree = m + 1)
    (hq : q.Monic) (hdq : q.natDegree = m) :
    Polynomial.derivative p - C (m + 1 : ℝ) * q = 0 ∨
      (Polynomial.derivative p - C (m + 1 : ℝ) * q).natDegree < m := by
  set R : ℝ[X] := Polynomial.derivative p - C (m + 1 : ℝ) * q
  by_cases h0 : R = 0
  · exact Or.inl h0
  · refine Or.inr ?_
    have hcoeff : ∀ k, m ≤ k → R.coeff k = 0 := by
      intro k hk
      simp only [R, coeff_sub, coeff_derivative, coeff_C_mul]
      rcases eq_or_lt_of_le hk with rfl | hlt
      · have hp1 : p.coeff (m + 1) = 1 := hdp ▸ hp.coeff_natDegree
        have hq1 : q.coeff m = 1 := hdq ▸ hq.coeff_natDegree
        rw [hp1, hq1]; ring
      · have hpk : p.coeff (k + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hdp]; omega)
        have hqk : q.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hdq]; exact hlt)
        simp [hpk, hqk]
    by_contra hle
    push Not at hle
    exact (leadingCoeff_ne_zero.mpr h0) (by rw [leadingCoeff]; exact hcoeff _ hle)

/-! ### Ladder operator equations and compatibility conditions -/

namespace HasLadderIBP

section Domain

variable {s : Set ℝ} {w v' : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {D D' : Set ℝ}

/-- Restricting the spectral domain `D` preserves `HasLadderIBP`. -/
theorem mono_domain (hL : HasLadderIBP s w v' K D) (hsub : D' ⊆ D) :
    HasLadderIBP s w v' K D' :=
  { nullMeasurableSet := hL.nullMeasurableSet
    kernel_mul_sub := fun z hz y hy ↦ hL.kernel_mul_sub z (hsub hz) y hy
    integrable_kernel := fun z hz Q ↦ hL.integrable_kernel z (hsub hz) Q
    integrable_vDeriv := hL.integrable_vDeriv
    ibp := hL.ibp }

end Domain

section Ladder

variable {s : Set ℝ} {w v' : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {D : Set ℝ}
  {P : ℕ → ℝ[X]} {h : ℕ → ℝ} (hL : HasLadderIBP s w v' K D)

include hL

private lemma integrable_kernel_mul {z : ℝ} (hz : z ∈ D) (Q R : ℝ[X]) :
    MeasureTheory.IntegrableOn (fun y ↦ K z y * Q.eval y * R.eval y * w y) s := by
  convert hL.integrable_kernel z hz (Q * R) using 1
  ext y; simp only [eval_mul]; ring

private lemma integrable_kernel_sq {z : ℝ} (hz : z ∈ D) (Q : ℝ[X]) :
    MeasureTheory.IntegrableOn (fun y ↦ K z y * (Q.eval y) ^ 2 * w y) s := by
  convert hL.integrable_kernel z hz (Q * Q) using 1
  ext y; simp only [eval_mul]; ring

private lemma integrable_y_mul_kernel_mul {z : ℝ} (hz : z ∈ D) (Q R : ℝ[X]) :
    MeasureTheory.IntegrableOn (fun y ↦ y * K z y * Q.eval y * R.eval y * w y) s := by
  convert hL.integrable_kernel z hz (X * Q * R) using 1
  ext y; simp only [eval_mul, eval_X]; ring

private lemma integrable_kernel_sub_mul {z : ℝ} (hz : z ∈ D) (Q R : ℝ[X]) :
    MeasureTheory.IntegrableOn (fun y ↦ K z y * (z - y) * Q.eval y * R.eval y * w y) s := by
  convert hL.integrable_kernel z hz ((C z - X) * Q * R) using 1
  ext y; simp only [eval_mul, eval_sub, eval_C, eval_X]; ring

private lemma ibp_mul (hO : IsMonicOrthogonalOn s w P h) (Q R : ℝ[X]) :
    ∫ y in s, Q.eval y * R.eval y * v' y * w y =
      (∫ y in s, (Polynomial.derivative Q).eval y * R.eval y * w y) +
        (∫ y in s, Q.eval y * (Polynomial.derivative R).eval y * w y) := by
  have hLhs : (fun y ↦ Q.eval y * R.eval y * v' y * w y) =
      fun y ↦ (Q * R).eval y * v' y * w y := by
    ext y; simp only [eval_mul]
  have hRhs : (fun y ↦ (Polynomial.derivative (Q * R)).eval y * w y) =
      fun y ↦ (Polynomial.derivative Q).eval y * R.eval y * w y +
        Q.eval y * (Polynomial.derivative R).eval y * w y := by
    ext y; simp only [derivative_mul, eval_add, eval_mul]; ring
  rw [hLhs, hL.ibp (Q * R), hRhs]
  exact MeasureTheory.integral_add
    (hO.integrableOn_eval_mul_eval_mul_weight (Polynomial.derivative Q) R)
    (hO.integrableOn_eval_mul_eval_mul_weight Q (Polynomial.derivative R))

private lemma integral_sq_mul_vDeriv (hO : IsMonicOrthogonalOn s w P h) (n : ℕ) :
    ∫ y in s, ((P n).eval y) ^ 2 * v' y * w y = 0 := by
  have hsq : (fun y ↦ ((P n).eval y) ^ 2 * v' y * w y) =
      fun y ↦ (P n).eval y * (P n).eval y * v' y * w y := by
    ext y; ring
  rw [hsq, hL.ibp_mul hO (P n) (P n)]
  have h1 : ∫ y in s, (Polynomial.derivative (P n)).eval y * (P n).eval y * w y = 0 :=
    hO.integral_eval_mul_eq_zero_of_natDegree_lt
      (derivative_eq_zero_or_natDegree_lt (hO.natDegree n).le)
  have h2 : ∫ y in s, (P n).eval y * (Polynomial.derivative (P n)).eval y * w y = 0 := by
    rw [show (fun y ↦ (P n).eval y * (Polynomial.derivative (P n)).eval y * w y) =
        fun y ↦ (Polynomial.derivative (P n)).eval y * (P n).eval y * w y by ext y; ring, h1]
  rw [h1, h2, add_zero]

private lemma integral_deriv_mul_eq_vDeriv (hO : IsMonicOrthogonalOn s w P h)
    {j n : ℕ} (hjn : j < n) :
    ∫ y in s, (Polynomial.derivative (P n)).eval y * (P j).eval y * w y =
      ∫ y in s, (P n).eval y * (P j).eval y * v' y * w y := by
  have hibp := hL.ibp_mul hO (P n) (P j)
  have hdeg : Polynomial.derivative (P j) = 0 ∨ (Polynomial.derivative (P j)).natDegree < n :=
    derivative_eq_zero_or_natDegree_lt (by rw [hO.natDegree j]; omega)
  have hzero : ∫ y in s, (P n).eval y * (Polynomial.derivative (P j)).eval y * w y = 0 := by
    rw [show (fun y ↦ (P n).eval y * (Polynomial.derivative (P j)).eval y * w y) =
        fun y ↦ (Polynomial.derivative (P j)).eval y * (P n).eval y * w y by ext y; ring]
    exact hO.integral_eval_mul_eq_zero_of_natDegree_lt hdeg
  linarith

private lemma integral_poly_succ_mul_vDeriv (hO : IsMonicOrthogonalOn s w P h) (m : ℕ) :
    ∫ y in s, (P (m + 1)).eval y * (P m).eval y * v' y * w y = (m + 1 : ℝ) * h m := by
  rw [← hL.integral_deriv_mul_eq_vDeriv hO (Nat.lt_succ_self m)]
  have hR : Polynomial.derivative (P (m + 1)) - C (m + 1 : ℝ) * P m = 0 ∨
      (Polynomial.derivative (P (m + 1)) - C (m + 1 : ℝ) * P m).natDegree < m :=
    derivative_sub_C_mul_eq_zero_or_natDegree_lt
      (hO.monic (m + 1)) (hO.natDegree (m + 1)) (hO.monic m) (hO.natDegree m)
  have hzero := hO.integral_eval_mul_eq_zero_of_natDegree_lt hR
  have hfun :
      (fun y ↦ (Polynomial.derivative (P (m + 1)) - C (m + 1 : ℝ) * P m).eval y *
          (P m).eval y * w y) =
        fun y ↦ (Polynomial.derivative (P (m + 1))).eval y * (P m).eval y * w y -
          (m + 1 : ℝ) * (((P m).eval y) ^ 2 * w y) := by
    ext y
    simp only [eval_sub, eval_mul, eval_C]
    ring
  rw [hfun, MeasureTheory.integral_sub] at hzero
  · rw [MeasureTheory.integral_const_mul, hO.integral_sq_eq m] at hzero
    linarith
  · exact hO.integrableOn_eval_mul_eval_mul_weight (Polynomial.derivative (P (m + 1))) (P m)
  · have h2 : (fun y ↦ (m + 1 : ℝ) * (((P m).eval y) ^ 2 * w y)) =
        fun y ↦ (m + 1 : ℝ) * ((P m).eval y * (P m).eval y * w y) := by
      ext y; ring
    rw [h2]
    exact (hO.integrable m m).const_mul (m + 1 : ℝ)

private lemma z_mul_B_succ_sub_y_integral (hO : IsMonicOrthogonalOn s w P h)
    (m : ℕ) {z : ℝ} (hz : z ∈ D) :
    z * chenIsmailB s w K P h (m + 1) z -
        (∫ y in s, y * K z y * (P (m + 1)).eval y * (P m).eval y * w y) / h m =
      -((m + 1 : ℝ)) := by
  have hKeq :
      ∫ y in s, K z y * (z - y) * (P (m + 1)).eval y * (P m).eval y * w y =
        ∫ y in s, (v' z * ((P (m + 1)).eval y * (P m).eval y * w y) -
          (P (m + 1)).eval y * (P m).eval y * v' y * w y) := by
    refine MeasureTheory.setIntegral_congr_fun₀ hL.nullMeasurableSet fun y hy ↦ ?_
    have hK := hL.kernel_mul_sub z hz y hy
    calc
      K z y * (z - y) * (P (m + 1)).eval y * (P m).eval y * w y
          = (v' z - v' y) * (P (m + 1)).eval y * (P m).eval y * w y := by rw [hK]
      _ = v' z * ((P (m + 1)).eval y * (P m).eval y * w y) -
            (P (m + 1)).eval y * (P m).eval y * v' y * w y := by ring
  have hRhs :
      ∫ y in s, (v' z * ((P (m + 1)).eval y * (P m).eval y * w y) -
          (P (m + 1)).eval y * (P m).eval y * v' y * w y) =
        -((m + 1 : ℝ) * h m) := by
    rw [MeasureTheory.integral_sub]
    · rw [MeasureTheory.integral_const_mul,
        hO.integral_mul_eq_zero (Nat.succ_ne_self m), mul_zero,
        hL.integral_poly_succ_mul_vDeriv hO m, zero_sub]
    · exact (hO.integrable (m + 1) m).const_mul (v' z)
    · have hfv : (fun y ↦ (P (m + 1)).eval y * (P m).eval y * v' y * w y) =
          fun y ↦ (P (m + 1) * P m).eval y * v' y * w y := by
        ext y; simp only [eval_mul]
      rw [hfv]
      exact hL.integrable_vDeriv (P (m + 1) * P m)
  have hLhs :
      ∫ y in s, K z y * (z - y) * (P (m + 1)).eval y * (P m).eval y * w y =
        z * (∫ y in s, K z y * (P (m + 1)).eval y * (P m).eval y * w y) -
          ∫ y in s, y * K z y * (P (m + 1)).eval y * (P m).eval y * w y := by
    have hsplit :
        (fun y ↦ K z y * (z - y) * (P (m + 1)).eval y * (P m).eval y * w y) =
          fun y ↦ z * (K z y * (P (m + 1)).eval y * (P m).eval y * w y) -
            y * K z y * (P (m + 1)).eval y * (P m).eval y * w y := by
      ext y; ring
    rw [hsplit, MeasureTheory.integral_sub, MeasureTheory.integral_const_mul]
    · exact (hL.integrable_kernel_mul hz (P (m + 1)) (P m)).const_mul z
    · exact hL.integrable_y_mul_kernel_mul hz (P (m + 1)) (P m)
  have hcomb :
      z * (∫ y in s, K z y * (P (m + 1)).eval y * (P m).eval y * w y) -
          ∫ y in s, y * K z y * (P (m + 1)).eval y * (P m).eval y * w y =
        -((m + 1 : ℝ) * h m) := by
    linarith [hKeq, hRhs, hLhs]
  rw [chenIsmailB_succ]
  have hm : h m ≠ 0 := hO.normSq_ne_zero m
  have hdiv := congrArg (fun t : ℝ ↦ t / h m) hcomb
  field_simp [hm] at hdiv ⊢
  linarith

/-- Lowering ladder operator equation for monic orthogonal polynomials:
`P_n'(z) + B_n(z) * P_n(z) = β_n * A_n(z) * P_{n-1}(z)` for all `n : ℕ` and `z ∈ D`. -/
theorem lowering_eq (hO : IsMonicOrthogonalOn s w P h) (n : ℕ) {z : ℝ} (hz : z ∈ D) :
    (Polynomial.derivative (P n)).eval z + chenIsmailB s w K P h n z * (P n).eval z =
      monicRecBeta h n * chenIsmailA s w K P h n z * (P (n - 1)).eval z := by
  cases n with
  | zero =>
    rw [hO.poly_zero_eq_one, derivative_one, chenIsmailB_zero, monicRecBeta_zero]
    simp
  | succ m =>
    have hdeg : (Polynomial.derivative (P (m + 1))).natDegree ≤ m := by
      have := natDegree_derivative_le (P (m + 1))
      rw [hO.natDegree (m + 1)] at this
      simpa using this
    have hproj := congrArg (Polynomial.eval z)
      (hO.eq_sum_proj (Polynomial.derivative (P (m + 1))) m hdeg)
    simp only [eval_finsetSum, eval_mul, eval_C] at hproj
    have hterm : ∀ j ∈ Finset.range (m + 1),
        (∫ y in s, (Polynomial.derivative (P (m + 1))).eval y * (P j).eval y * w y) / h j *
            (P j).eval z =
          -∫ y in s, K z y * ((z - y) * ((P j).eval z * (P j).eval y / h j)) *
            (P (m + 1)).eval y * w y := by
      intro j hj
      have hjm : j < m + 1 := Finset.mem_range.mp hj
      rw [hL.integral_deriv_mul_eq_vDeriv hO hjm]
      have hsub :
          ∫ y in s, (P (m + 1)).eval y * (P j).eval y * v' y * w y =
            -∫ y in s, K z y * (z - y) * (P (m + 1)).eval y * (P j).eval y * w y := by
        have hcongr :
            ∫ y in s, (P (m + 1)).eval y * (P j).eval y * v' y * w y =
              ∫ y in s, (v' z * ((P (m + 1)).eval y * (P j).eval y * w y) -
                K z y * (z - y) * (P (m + 1)).eval y * (P j).eval y * w y) := by
          refine MeasureTheory.setIntegral_congr_fun₀ hL.nullMeasurableSet fun y hy ↦ ?_
          have hK := hL.kernel_mul_sub z hz y hy
          linear_combination ((P (m + 1)).eval y * (P j).eval y * w y) * hK
        rw [hcongr, MeasureTheory.integral_sub]
        · rw [MeasureTheory.integral_const_mul,
            hO.integral_mul_eq_zero (Nat.ne_of_gt hjm), mul_zero, zero_sub]
        · exact (hO.integrable (m + 1) j).const_mul (v' z)
        · exact hL.integrable_kernel_sub_mul hz (P (m + 1)) (P j)
      rw [hsub]
      have hpull :
          (fun y ↦ K z y * ((z - y) * ((P j).eval z * (P j).eval y / h j)) *
              (P (m + 1)).eval y * w y) =
            fun y ↦ ((P j).eval z / h j) *
              (K z y * (z - y) * (P (m + 1)).eval y * (P j).eval y * w y) := by
        ext y; ring
      rw [hpull, MeasureTheory.integral_const_mul]
      ring
    have hsum_eq :
        (Polynomial.derivative (P (m + 1))).eval z =
          -∫ y in s, K z y * ((z - y) * christoffelDarbouxKernel P h (m + 1) z y) *
            (P (m + 1)).eval y * w y := by
      rw [hproj, Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
      congr 1
      rw [← MeasureTheory.integral_finsetSum]
      · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [christoffelDarbouxKernel_def, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul,
          Finset.sum_mul]
      · intro j _
        have hpull :
            (fun y ↦ K z y * ((z - y) * ((P j).eval z * (P j).eval y / h j)) *
                (P (m + 1)).eval y * w y) =
              fun y ↦ ((P j).eval z / h j) *
                (K z y * (z - y) * (P (m + 1)).eval y * (P j).eval y * w y) := by
          ext y; ring
        rw [hpull]
        exact (hL.integrable_kernel_sub_mul hz (P (m + 1)) (P j)).const_mul ((P j).eval z / h j)
    have hcd_int :
        ∫ y in s, K z y * ((z - y) * christoffelDarbouxKernel P h (m + 1) z y) *
            (P (m + 1)).eval y * w y =
          (P (m + 1)).eval z * chenIsmailB s w K P h (m + 1) z -
            (P m).eval z * (monicRecBeta h (m + 1) * chenIsmailA s w K P h (m + 1) z) := by
      have hfun :
          (fun y ↦ K z y * ((z - y) * christoffelDarbouxKernel P h (m + 1) z y) *
              (P (m + 1)).eval y * w y) =
            fun y ↦ ((P (m + 1)).eval z / h m) *
                (K z y * (P (m + 1)).eval y * (P m).eval y * w y) -
              ((P m).eval z / h m) * (K z y * ((P (m + 1)).eval y) ^ 2 * w y) := by
        ext y
        rw [hO.christoffelDarboux m z y]
        ring
      rw [hfun, MeasureTheory.integral_sub, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul]
      · rw [chenIsmailB_succ, monicRecBeta_succ, chenIsmailA_def]
        have hm1 : h (m + 1) ≠ 0 := hO.normSq_ne_zero (m + 1)
        have hm : h m ≠ 0 := hO.normSq_ne_zero m
        field_simp [hm, hm1]
      · exact (hL.integrable_kernel_mul hz (P (m + 1)) (P m)).const_mul ((P (m + 1)).eval z / h m)
      · exact (hL.integrable_kernel_sq hz (P (m + 1))).const_mul ((P m).eval z / h m)
    rw [hcd_int] at hsum_eq
    simp only [Nat.add_sub_cancel]
    linarith

/-- Derivative form (`HasDerivAt`) of the lowering ladder operator equation at `z ∈ D`. -/
theorem lowering_hasDerivAt (hO : IsMonicOrthogonalOn s w P h) (n : ℕ) {z : ℝ} (hz : z ∈ D) :
    HasDerivAt (fun x ↦ (P n).eval x)
      (monicRecBeta h n * chenIsmailA s w K P h n z * (P (n - 1)).eval z -
        chenIsmailB s w K P h n z * (P n).eval z) z := by
  have hd := (P n).hasDerivAt z
  have heq : (Polynomial.derivative (P n)).eval z =
      monicRecBeta h n * chenIsmailA s w K P h n z * (P (n - 1)).eval z -
        chenIsmailB s w K P h n z * (P n).eval z := by
    linarith [hL.lowering_eq hO n hz]
  rwa [heq] at hd

/-- `deriv` form of the lowering ladder operator equation at `z ∈ D`. -/
theorem lowering_deriv (hO : IsMonicOrthogonalOn s w P h) (n : ℕ) {z : ℝ} (hz : z ∈ D) :
    deriv (fun x ↦ (P n).eval x) z + chenIsmailB s w K P h n z * (P n).eval z =
      monicRecBeta h n * chenIsmailA s w K P h n z * (P (n - 1)).eval z := by
  rw [(hL.lowering_hasDerivAt hO n hz).deriv]
  ring

/-- First Chen--Ismail compatibility condition `(S₁)`:
`B_{n+1}(z) + B_n(z) = (z - α_n) * A_n(z) - v'(z)` for all `n : ℕ` and `z ∈ D`. -/
theorem compatibility_s1 (hO : IsMonicOrthogonalOn s w P h) (n : ℕ) {z : ℝ} (hz : z ∈ D) :
    chenIsmailB s w K P h (n + 1) z + chenIsmailB s w K P h n z =
      (z - monicRecAlpha s w P h n) * chenIsmailA s w K P h n z - v' z := by
  have hKeq :
      ∫ y in s, K z y * (z - y) * ((P n).eval y) ^ 2 * w y = v' z * h n := by
    have hcongr :
        ∫ y in s, K z y * (z - y) * ((P n).eval y) ^ 2 * w y =
          ∫ y in s, (v' z * (((P n).eval y) ^ 2 * w y) -
            ((P n).eval y) ^ 2 * v' y * w y) := by
      refine MeasureTheory.setIntegral_congr_fun₀ hL.nullMeasurableSet fun y hy ↦ ?_
      have hK := hL.kernel_mul_sub z hz y hy
      calc
        K z y * (z - y) * ((P n).eval y) ^ 2 * w y
            = (v' z - v' y) * ((P n).eval y) ^ 2 * w y := by rw [hK]
        _ = v' z * (((P n).eval y) ^ 2 * w y) - ((P n).eval y) ^ 2 * v' y * w y := by ring
    rw [hcongr, MeasureTheory.integral_sub]
    · rw [MeasureTheory.integral_const_mul, hO.integral_sq_eq n,
        hL.integral_sq_mul_vDeriv hO n, sub_zero]
    · have hsq : (fun y ↦ v' z * (((P n).eval y) ^ 2 * w y)) =
          fun y ↦ v' z * ((P n).eval y * (P n).eval y * w y) := by
        ext y; ring
      rw [hsq]
      exact (hO.integrable n n).const_mul (v' z)
    · have hfv : (fun y ↦ ((P n).eval y) ^ 2 * v' y * w y) =
          fun y ↦ (P n * P n).eval y * v' y * w y := by
        ext y; simp only [eval_mul]; ring
      rw [hfv]
      exact hL.integrable_vDeriv (P n * P n)
  have hdecomp :
      ∫ y in s, K z y * (z - y) * ((P n).eval y) ^ 2 * w y =
        (z - monicRecAlpha s w P h n) * (∫ y in s, K z y * ((P n).eval y) ^ 2 * w y) -
          (∫ y in s, K z y * (P (n + 1)).eval y * (P n).eval y * w y) -
          monicRecBeta h n * (∫ y in s, K z y * (P n).eval y * (P (n - 1)).eval y * w y) := by
    have hfun :
        (fun y ↦ K z y * (z - y) * ((P n).eval y) ^ 2 * w y) =
          fun y ↦
            ((z - monicRecAlpha s w P h n) * (K z y * ((P n).eval y) ^ 2 * w y) -
              K z y * (P (n + 1)).eval y * (P n).eval y * w y) -
              monicRecBeta h n * (K z y * (P n).eval y * (P (n - 1)).eval y * w y) := by
      ext y
      have hrec := hO.three_term_recurrence_eval n y
      linear_combination -(K z y * (P n).eval y * w y) * hrec
    rw [hfun, MeasureTheory.integral_sub, MeasureTheory.integral_sub,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    · exact (hL.integrable_kernel_sq hz (P n)).const_mul (z - monicRecAlpha s w P h n)
    · exact hL.integrable_kernel_mul hz (P (n + 1)) (P n)
    · exact ((hL.integrable_kernel_sq hz (P n)).const_mul (z - monicRecAlpha s w P h n)).sub
        (hL.integrable_kernel_mul hz (P (n + 1)) (P n))
    · exact (hL.integrable_kernel_mul hz (P n) (P (n - 1))).const_mul (monicRecBeta h n)
  have hcomb :
      (z - monicRecAlpha s w P h n) * (∫ y in s, K z y * ((P n).eval y) ^ 2 * w y) -
          (∫ y in s, K z y * (P (n + 1)).eval y * (P n).eval y * w y) -
          monicRecBeta h n * (∫ y in s, K z y * (P n).eval y * (P (n - 1)).eval y * w y) =
        v' z * h n := by
    linarith [hKeq, hdecomp]
  have hlast :
      monicRecBeta h n * (∫ y in s, K z y * (P n).eval y * (P (n - 1)).eval y * w y) / h n =
        chenIsmailB s w K P h n z := by
    cases n with
    | zero => simp
    | succ m =>
      rw [monicRecBeta_succ, chenIsmailB_succ]
      simp only [Nat.add_sub_cancel]
      have hm1 : h (m + 1) ≠ 0 := hO.normSq_ne_zero (m + 1)
      have hm : h m ≠ 0 := hO.normSq_ne_zero m
      field_simp [hm, hm1]
  have hn : h n ≠ 0 := hO.normSq_ne_zero n
  have hdiv := congrArg (fun t : ℝ ↦ t / h n) hcomb
  rw [sub_div, sub_div, mul_div_assoc, mul_div_cancel_right₀ _ hn, hlast,
    ← chenIsmailA_def, ← chenIsmailB_succ] at hdiv
  linarith

/-- Raising ladder operator equation for monic orthogonal polynomials:
`P_n'(z) - (B_{n+1}(z) + v'(z)) * P_n(z) = -A_n(z) * P_{n+1}(z)` for all `n : ℕ` and `z ∈ D`. -/
theorem raising_eq (hO : IsMonicOrthogonalOn s w P h) (n : ℕ) {z : ℝ} (hz : z ∈ D) :
    (Polynomial.derivative (P n)).eval z -
        (chenIsmailB s w K P h (n + 1) z + v' z) * (P n).eval z =
      -chenIsmailA s w K P h n z * (P (n + 1)).eval z := by
  have hlow := hL.lowering_eq hO n hz
  have hs1 := hL.compatibility_s1 hO n hz
  have hrec := hO.three_term_recurrence_eval n z
  linear_combination hlow - (P n).eval z * hs1 - chenIsmailA s w K P h n z * hrec

/-- Shifted raising ladder operator equation for `n ≥ 1`:
`P_{n-1}'(z) - (B_n(z) + v'(z)) * P_{n-1}(z) = -A_{n-1}(z) * P_n(z)` for `z ∈ D`. -/
theorem raising_eq_pred (hO : IsMonicOrthogonalOn s w P h) {n : ℕ} (hn : 1 ≤ n)
    {z : ℝ} (hz : z ∈ D) :
    (Polynomial.derivative (P (n - 1))).eval z -
        (chenIsmailB s w K P h n z + v' z) * (P (n - 1)).eval z =
      -chenIsmailA s w K P h (n - 1) z * (P n).eval z := by
  have h := hL.raising_eq hO (n - 1) hz
  rwa [Nat.sub_add_cancel hn] at h

/-- Derivative form (`HasDerivAt`) of the raising ladder operator equation at `z ∈ D`. -/
theorem raising_hasDerivAt (hO : IsMonicOrthogonalOn s w P h) (n : ℕ) {z : ℝ} (hz : z ∈ D) :
    HasDerivAt (fun x ↦ (P n).eval x)
      ((chenIsmailB s w K P h (n + 1) z + v' z) * (P n).eval z -
        chenIsmailA s w K P h n z * (P (n + 1)).eval z) z := by
  have hd := (P n).hasDerivAt z
  have heq : (Polynomial.derivative (P n)).eval z =
      (chenIsmailB s w K P h (n + 1) z + v' z) * (P n).eval z -
        chenIsmailA s w K P h n z * (P (n + 1)).eval z := by
    linarith [hL.raising_eq hO n hz]
  rwa [heq] at hd

/-- `deriv` form of the raising ladder operator equation at `z ∈ D`. -/
theorem raising_deriv (hO : IsMonicOrthogonalOn s w P h) (n : ℕ) {z : ℝ} (hz : z ∈ D) :
    deriv (fun x ↦ (P n).eval x) z -
        (chenIsmailB s w K P h (n + 1) z + v' z) * (P n).eval z =
      -chenIsmailA s w K P h n z * (P (n + 1)).eval z := by
  rw [(hL.raising_hasDerivAt hO n hz).deriv]
  ring

/-- Second Chen--Ismail compatibility condition `(S₂)`:
`1 + (z - α_n) * (B_{n+1}(z) - B_n(z)) = β_{n+1} * A_{n+1}(z) - β_n * A_{n-1}(z)` for all
`n : ℕ` and `z ∈ D`. -/
theorem compatibility_s2 (hO : IsMonicOrthogonalOn s w P h) (n : ℕ) {z : ℝ} (hz : z ∈ D) :
    1 + (z - monicRecAlpha s w P h n) *
        (chenIsmailB s w K P h (n + 1) z - chenIsmailB s w K P h n z) =
      monicRecBeta h (n + 1) * chenIsmailA s w K P h (n + 1) z -
        monicRecBeta h n * chenIsmailA s w K P h (n - 1) z := by
  cases n with
  | zero =>
    have h0 := hL.z_mul_B_succ_sub_y_integral hO 0 hz
    have hy0 :
        ∫ y in s, y * K z y * (P 1).eval y * (P 0).eval y * w y =
          (∫ y in s, K z y * ((P 1).eval y) ^ 2 * w y) +
            monicRecAlpha s w P h 0 *
              (∫ y in s, K z y * (P 1).eval y * (P 0).eval y * w y) := by
      have hfun :
          (fun y ↦ y * K z y * (P 1).eval y * (P 0).eval y * w y) =
            fun y ↦ K z y * ((P 1).eval y) ^ 2 * w y +
              monicRecAlpha s w P h 0 * (K z y * (P 1).eval y * (P 0).eval y * w y) := by
        ext y
        have hrec := hO.three_term_recurrence_eval 0 y
        rw [monicRecBeta_zero, zero_mul, add_zero] at hrec
        linear_combination (K z y * (P 1).eval y * w y) * hrec
      rw [hfun, MeasureTheory.integral_add, MeasureTheory.integral_const_mul]
      · exact hL.integrable_kernel_sq hz (P 1)
      · exact (hL.integrable_kernel_mul hz (P 1) (P 0)).const_mul (monicRecAlpha s w P h 0)
    rw [hy0, add_div, mul_div_assoc] at h0
    have hA1 : (∫ y in s, K z y * ((P 1).eval y) ^ 2 * w y) / h 0 =
        monicRecBeta h 1 * chenIsmailA s w K P h 1 z := by
      rw [monicRecBeta_succ, chenIsmailA_def]
      have h10 : h 1 ≠ 0 := hO.normSq_ne_zero 1
      have h00 : h 0 ≠ 0 := hO.normSq_ne_zero 0
      field_simp [h00, h10]
    rw [hA1, ← chenIsmailB_succ] at h0
    simp only [Nat.cast_zero, zero_add] at h0
    rw [chenIsmailB_zero, monicRecBeta_zero]
    linarith
  | succ m =>
    have hhi := hL.z_mul_B_succ_sub_y_integral hO (m + 1) hz
    have hlo := hL.z_mul_B_succ_sub_y_integral hO m hz
    set Icross : ℝ := ∫ y in s, K z y * (P (m + 2)).eval y * (P m).eval y * w y
    have hy_hi :
        ∫ y in s, y * K z y * (P (m + 2)).eval y * (P (m + 1)).eval y * w y =
          (∫ y in s, K z y * ((P (m + 2)).eval y) ^ 2 * w y) +
            monicRecAlpha s w P h (m + 1) *
              (∫ y in s, K z y * (P (m + 2)).eval y * (P (m + 1)).eval y * w y) +
            monicRecBeta h (m + 1) * Icross := by
      have hfun :
          (fun y ↦ y * K z y * (P (m + 2)).eval y * (P (m + 1)).eval y * w y) =
            fun y ↦
              (K z y * ((P (m + 2)).eval y) ^ 2 * w y +
                monicRecAlpha s w P h (m + 1) *
                  (K z y * (P (m + 2)).eval y * (P (m + 1)).eval y * w y)) +
                monicRecBeta h (m + 1) *
                  (K z y * (P (m + 2)).eval y * (P m).eval y * w y) := by
        ext y
        have hrec := hO.three_term_recurrence_eval (m + 1) y
        simp only [Nat.add_sub_cancel] at hrec
        linear_combination (K z y * (P (m + 2)).eval y * w y) * hrec
      rw [hfun, MeasureTheory.integral_add, MeasureTheory.integral_add,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      · exact hL.integrable_kernel_sq hz (P (m + 2))
      · exact (hL.integrable_kernel_mul hz (P (m + 2)) (P (m + 1))).const_mul
          (monicRecAlpha s w P h (m + 1))
      · exact (hL.integrable_kernel_sq hz (P (m + 2))).add
          ((hL.integrable_kernel_mul hz (P (m + 2)) (P (m + 1))).const_mul
            (monicRecAlpha s w P h (m + 1)))
      · exact (hL.integrable_kernel_mul hz (P (m + 2)) (P m)).const_mul
          (monicRecBeta h (m + 1))
    have hy_lo :
        ∫ y in s, y * K z y * (P (m + 1)).eval y * (P m).eval y * w y =
          Icross +
            monicRecAlpha s w P h (m + 1) *
              (∫ y in s, K z y * (P (m + 1)).eval y * (P m).eval y * w y) +
            monicRecBeta h (m + 1) * (∫ y in s, K z y * ((P m).eval y) ^ 2 * w y) := by
      have hfun :
          (fun y ↦ y * K z y * (P (m + 1)).eval y * (P m).eval y * w y) =
            fun y ↦
              (K z y * (P (m + 2)).eval y * (P m).eval y * w y +
                monicRecAlpha s w P h (m + 1) *
                  (K z y * (P (m + 1)).eval y * (P m).eval y * w y)) +
                monicRecBeta h (m + 1) * (K z y * ((P m).eval y) ^ 2 * w y) := by
        ext y
        have hrec := hO.three_term_recurrence_eval (m + 1) y
        simp only [Nat.add_sub_cancel] at hrec
        linear_combination (K z y * (P m).eval y * w y) * hrec
      rw [hfun, MeasureTheory.integral_add, MeasureTheory.integral_add,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      · exact hL.integrable_kernel_mul hz (P (m + 2)) (P m)
      · exact (hL.integrable_kernel_mul hz (P (m + 1)) (P m)).const_mul
          (monicRecAlpha s w P h (m + 1))
      · exact (hL.integrable_kernel_mul hz (P (m + 2)) (P m)).add
          ((hL.integrable_kernel_mul hz (P (m + 1)) (P m)).const_mul
            (monicRecAlpha s w P h (m + 1)))
      · exact (hL.integrable_kernel_sq hz (P m)).const_mul (monicRecBeta h (m + 1))
    have hm : h m ≠ 0 := hO.normSq_ne_zero m
    have hm1 : h (m + 1) ≠ 0 := hO.normSq_ne_zero (m + 1)
    have hm2 : h (m + 2) ≠ 0 := hO.normSq_ne_zero (m + 2)
    have hhi' :
        z * chenIsmailB s w K P h (m + 2) z -
            (monicRecBeta h (m + 2) * chenIsmailA s w K P h (m + 2) z +
              monicRecAlpha s w P h (m + 1) * chenIsmailB s w K P h (m + 2) z +
              Icross / h m) =
          -((m + 2 : ℝ)) := by
      rw [hy_hi, add_div, add_div, mul_div_assoc] at hhi
      have hterm1 : (∫ y in s, K z y * ((P (m + 2)).eval y) ^ 2 * w y) / h (m + 1) =
          monicRecBeta h (m + 2) * chenIsmailA s w K P h (m + 2) z := by
        rw [monicRecBeta_succ, chenIsmailA_def]
        field_simp [hm1, hm2]
      have hterm3 : monicRecBeta h (m + 1) * Icross / h (m + 1) = Icross / h m := by
        rw [monicRecBeta_succ]
        field_simp [hm, hm1]
      rw [hterm1, ← chenIsmailB_succ, hterm3] at hhi
      push_cast at hhi ⊢
      linarith
    have hlo' :
        z * chenIsmailB s w K P h (m + 1) z -
            (Icross / h m +
              monicRecAlpha s w P h (m + 1) * chenIsmailB s w K P h (m + 1) z +
              monicRecBeta h (m + 1) * chenIsmailA s w K P h m z) =
          -((m + 1 : ℝ)) := by
      rw [hy_lo, add_div, add_div, mul_div_assoc, mul_div_assoc] at hlo
      rw [← chenIsmailB_succ, ← chenIsmailA_def] at hlo
      exact hlo
    simp only [Nat.add_sub_cancel]
    linarith

/-- Summed Chen--Ismail compatibility condition `(S₂')`:
`B_n(z)^2 + v'(z) * B_n(z) + ∑_{j=0}^{n-1} A_j(z) = β_n * A_n(z) * A_{n-1}(z)` for all `n : ℕ`
and `z ∈ D`. -/
theorem compatibility_s2prime (hO : IsMonicOrthogonalOn s w P h) (n : ℕ)
    {z : ℝ} (hz : z ∈ D) :
    (chenIsmailB s w K P h n z) ^ 2 + v' z * chenIsmailB s w K P h n z +
        ∑ j ∈ Finset.range n, chenIsmailA s w K P h j z =
      monicRecBeta h n * chenIsmailA s w K P h n z * chenIsmailA s w K P h (n - 1) z := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel]
    have hs1 := hL.compatibility_s1 hO m hz
    have hs2 := hL.compatibility_s2 hO m hz
    linear_combination
      ih + chenIsmailA s w K P h m z * hs2 +
        (chenIsmailB s w K P h (m + 1) z - chenIsmailB s w K P h m z) * hs1

end Ladder

end HasLadderIBP

/-! ### Non-vacuity witnesses -/

private lemma integrable_pow_mul_exp_neg_sq (k : ℕ) :
    MeasureTheory.Integrable (fun x : ℝ ↦ x ^ k * Real.exp (-(x ^ 2))) := by
  have hk : (-1 : ℝ) < (k : ℝ) := by
    have h0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  simpa [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq (b := (1 : ℝ)) one_pos hk

/-- Positive non-vacuity witness for `HasLadderIBP`: the Gaussian weight `w(x) = exp (-x^2)` on
`Set.univ` with external potential derivative `v'(x) = 2 * x`, constant difference-quotient
kernel `K(z, y) = 2`, and full spectral domain `Set.univ`. -/
theorem hasLadderIBP_gaussian :
    HasLadderIBP Set.univ (fun x ↦ Real.exp (-(x ^ 2))) (fun x ↦ 2 * x)
      (fun _ _ ↦ 2) Set.univ where
  nullMeasurableSet := MeasureTheory.nullMeasurableSet_univ
  kernel_mul_sub := fun z _ y _ ↦ by ring
  integrable_kernel := fun _ _ Q ↦ by
    rw [MeasureTheory.integrableOn_univ]
    convert (TauCeti.integrable_eval_mul_exp_neg_sq Q).const_mul 2 using 1
    ext y; ring
  integrable_vDeriv := fun Q ↦ by
    rw [MeasureTheory.integrableOn_univ]
    convert TauCeti.integrable_eval_mul_exp_neg_sq (C (2 : ℝ) * X * Q) using 1
    ext y; simp only [eval_mul, eval_C, eval_X]; ring
  ibp := fun Q ↦ by
    simp only [MeasureTheory.setIntegral_univ]
    have hu : ∀ x ∈ tsupport (fun y : ℝ ↦ Real.exp (-(y ^ 2))),
        HasDerivAt (fun y ↦ Q.eval y) ((Polynomial.derivative Q).eval x) x :=
      fun x _ ↦ Q.hasDerivAt x
    have hv : ∀ x ∈ tsupport (fun y : ℝ ↦ Q.eval y),
        HasDerivAt (fun y : ℝ ↦ Real.exp (-(y ^ 2)))
          (-(2 * x) * Real.exp (-(x ^ 2))) x := fun x _ ↦ by
      have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
        simpa [pow_one] using hasDerivAt_pow 2 x
      have hsq : HasDerivAt (fun y : ℝ ↦ -(y ^ 2)) (-(2 * x)) x := by
        simpa [Pi.neg_def] using hpow.neg
      simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (-(x ^ 2))).comp x hsq
    have huv' : MeasureTheory.Integrable
        ((fun y : ℝ ↦ Q.eval y) * fun y : ℝ ↦ -(2 * y) * Real.exp (-(y ^ 2))) := by
      convert TauCeti.integrable_eval_mul_exp_neg_sq (-(C (2 : ℝ) * X * Q)) using 1
      ext y; simp only [Pi.mul_apply, eval_neg, eval_mul, eval_C, eval_X]; ring
    have hu'v : MeasureTheory.Integrable
        ((fun y : ℝ ↦ (Polynomial.derivative Q).eval y) *
          fun y : ℝ ↦ Real.exp (-(y ^ 2))) := by
      simpa [Pi.mul_def] using TauCeti.integrable_eval_mul_exp_neg_sq (Polynomial.derivative Q)
    have huv : MeasureTheory.Integrable
        ((fun y : ℝ ↦ Q.eval y) * fun y : ℝ ↦ Real.exp (-(y ^ 2))) := by
      simpa [Pi.mul_def] using TauCeti.integrable_eval_mul_exp_neg_sq Q
    have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
      hu hv huv' hu'v huv
    have hneg :
        (∫ y : ℝ, Q.eval y * (-(2 * y) * Real.exp (-(y ^ 2)))) =
          -(∫ y : ℝ, Q.eval y * (2 * y) * Real.exp (-(y ^ 2))) := by
      rw [← MeasureTheory.integral_neg]
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring)
    linarith

/-- Positive joint non-vacuity witness: the Gram--Schmidt monic orthogonal polynomials for the
Gaussian weight `w(x) = exp (-x^2)` on `Set.univ` satisfy `IsMonicOrthogonalOn`, pairing with
`hasLadderIBP_gaussian` to instantiate all Chen--Ismail ladder operator theorems. -/
theorem isMonicOrthogonalOn_gaussian :
    IsMonicOrthogonalOn Set.univ (fun x ↦ Real.exp (-(x ^ 2)))
      (gramSchmidtMonicPoly Set.univ (fun x ↦ Real.exp (-(x ^ 2))))
      (gramSchmidtNormSq Set.univ (fun x ↦ Real.exp (-(x ^ 2)))) := by
  refine isMonicOrthogonalOn_gramSchmidt Set.univ (fun x ↦ Real.exp (-(x ^ 2))) ?_ ?_
  · intro k
    rw [MeasureTheory.integrableOn_univ]
    exact integrable_pow_mul_exp_neg_sq k
  · intro Q hQ
    have hdiff : ((Set.Ioo (0 : ℝ) 1) \ (Q.roots.toFinset : Set ℝ)).Nonempty :=
      ((Set.Ioo_infinite zero_lt_one).sdiff Q.roots.toFinset.finite_toSet).nonempty
    obtain ⟨x₀, hx₀_mem, hx₀_not_root⟩ := hdiff
    have hx₀_ne : Q.eval x₀ ≠ 0 := fun heval ↦
      hx₀_not_root (by simp [Multiset.mem_toFinset, mem_roots hQ, heval])
    have hpos_x₀ : 0 < (Q.eval x₀) ^ 2 * Real.exp (-(x₀ ^ 2)) :=
      mul_pos (sq_pos_of_ne_zero hx₀_ne) (Real.exp_pos _)
    have hcont : Continuous (fun x : ℝ ↦ (Q.eval x) ^ 2 * Real.exp (-(x ^ 2))) :=
      (Q.continuous.pow 2).mul (Real.continuous_exp.comp (continuous_pow 2).neg)
    have hint_Ioo : 0 < ∫ x in Set.Ioo (0 : ℝ) 1, (Q.eval x) ^ 2 * Real.exp (-(x ^ 2)) := by
      have hint := intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
        (fun x _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
        ⟨x₀, Set.Ioo_subset_Icc_self hx₀_mem, hpos_x₀⟩
      rw [intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo] at hint
      exact hint
    have hint_univ : MeasureTheory.IntegrableOn
        (fun x : ℝ ↦ (Q.eval x) ^ 2 * Real.exp (-(x ^ 2))) Set.univ := by
      rw [MeasureTheory.integrableOn_univ]
      convert TauCeti.integrable_eval_mul_exp_neg_sq (Q * Q) using 1
      ext x; simp only [eval_mul]; ring
    have hle :
        ∫ x in Set.Ioo (0 : ℝ) 1, (Q.eval x) ^ 2 * Real.exp (-(x ^ 2)) ≤
          ∫ x in Set.univ, (Q.eval x) ^ 2 * Real.exp (-(x ^ 2)) :=
      MeasureTheory.setIntegral_mono_set hint_univ
        (Filter.Eventually.of_forall fun x ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
        (Filter.Eventually.of_forall fun _ _ ↦ trivial)
    exact lt_of_lt_of_le hint_Ioo hle

/-- Negative non-vacuity witness for `HasLadderIBP`: the constant weight `w = 1` on
`Set.Ioo (0 : ℝ) 1` with `v' = 0` and `K = 0` fails weighted integration by parts because the
boundary terms do not vanish. -/
theorem not_hasLadderIBP_const_one :
    ¬ HasLadderIBP (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ _ ↦ 0) Set.univ := by
  intro hL
  have hibp := hL.ibp X
  simp only [eval_X, mul_zero, zero_mul, MeasureTheory.integral_zero,
    derivative_X, eval_one, one_mul] at hibp
  have h1 : ∫ _ in Set.Ioo (0 : ℝ) 1, (1 : ℝ) = 1 := by simp
  linarith

end Polynomial

end
