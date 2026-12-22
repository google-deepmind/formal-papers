module

public import PaperLib.NumberTheory.Analytic.LargeSieve.Arithmetic
public import PaperLib.NumberTheory.Analytic.LargeSieve.Basic
public import PaperLib.NumberTheory.Analytic.LargeSieve.Inequality

import PaperLib.NumberTheory.Sieve.BilinearLargeSieve
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Dirichlet Polynomials, Logarithmic Windowing, and Gallagher's Continuous Large Sieve

Finite Dirichlet polynomials `LargeSieve.dirichletPoly`, vertical derivatives
`LargeSieve.dirichletPolyDeriv`, Gallagher windowed polynomials `LargeSieve.gallagherWindowedPoly`,
1D Sobolev bounds, and pointwise, continuous, hybrid, and dyadic multiplicative Large Sieve bounds.

## Main declarations

- `LargeSieve.dirichletPoly`, `LargeSieve.dirichletPolyDeriv`, `LargeSieve.gallagherWindowCoeff`,
  `LargeSieve.gallagherWindowedPoly`: Dirichlet polynomials and logarithmically windowed forms.
- `LargeSieve.dirichletPoly_norm_sq_sobolev_le`, `LargeSieve.sum_dirichletPoly_norm_sq_sobolev_le`:
  pointwise and summed Gallagher 1D Sobolev bounds on vertical intervals.
- `LargeSieve.largeSieve_dirichletPoly_Icc_gallagher_le`,
  `LargeSieve.integral_largeSieve_dirichletPoly_Icc_gallagher_le`,
  `LargeSieve.hybrid_largeSieve_dirichletPoly_Icc_le`,
  `LargeSieve.largeSieve_dirichletPoly_dyadic_midpoint_gallagher_le`: pointwise, continuous,
  hybrid, and dyadic multiplicative Large Sieve bounds.
-/

public section

open Finset MeasureTheory intervalIntegral DirichletCharacter
open scoped RealInnerProductSpace

namespace LargeSieve

/-! ### Dirichlet polynomials, vertical derivatives, and Gallagher windowing -/

/-- The Dirichlet polynomial $\sum_{n \in S,\, n \ge 1} a_n \exp(-i t \log n)$ over a finite
subset $S \subseteq \mathbb{N}$ at vertical frequency $t \in \mathbb{R}$. -/
noncomputable def dirichletPoly (S : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ S.filter (1 ≤ ·), a n * Complex.exp (-Complex.I * Real.log n * t)

/-- Definitional equality for `LargeSieve.dirichletPoly`. -/
theorem dirichletPoly_def (S : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) :
    dirichletPoly S a t =
      ∑ n ∈ S.filter (1 ≤ ·), a n * Complex.exp (-Complex.I * Real.log n * t) := by rfl

/-- Unfiltered sum formula for `LargeSieve.dirichletPoly` when every $n \in S$ satisfies
$1 \le n$. -/
theorem dirichletPoly_apply {S : Finset ℕ} (hS : ∀ n ∈ S, 1 ≤ n) (a : ℕ → ℂ) (t : ℝ) :
    dirichletPoly S a t = ∑ n ∈ S, a n * Complex.exp (-Complex.I * Real.log n * t) := by
  rw [dirichletPoly_def, filter_true_of_mem hS]

/-- On the empty index set, `LargeSieve.dirichletPoly` vanishes. -/
@[simp, grind =] theorem dirichletPoly_empty (a : ℕ → ℂ) (t : ℝ) : dirichletPoly ∅ a t = 0 := by
  simp [dirichletPoly_def]

/-- For the zero coefficient sequence, `LargeSieve.dirichletPoly` vanishes. -/
@[simp, grind =]
theorem dirichletPoly_zero_left (S : Finset ℕ) (t : ℝ) : dirichletPoly S 0 t = 0 := by
  simp [dirichletPoly_def]

/-- The vertical derivative $\sum_{n \in S,\, n \ge 1} (-i \log n)\,a_n \exp(-i t \log n)$ of
`LargeSieve.dirichletPoly` with respect to $t \in \mathbb{R}$. -/
noncomputable def dirichletPolyDeriv (S : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ S.filter (1 ≤ ·),
    (-Complex.I * Real.log n) * a n * Complex.exp (-Complex.I * Real.log n * t)

/-- Definitional equality for `LargeSieve.dirichletPolyDeriv`. -/
theorem dirichletPolyDeriv_def (S : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) :
    dirichletPolyDeriv S a t = ∑ n ∈ S.filter (1 ≤ ·),
      (-Complex.I * Real.log n) * a n * Complex.exp (-Complex.I * Real.log n * t) := by rfl

/-- Unfiltered sum formula for `LargeSieve.dirichletPolyDeriv` when every $n \in S$ satisfies
$1 \le n$. -/
theorem dirichletPolyDeriv_apply {S : Finset ℕ} (hS : ∀ n ∈ S, 1 ≤ n) (a : ℕ → ℂ) (t : ℝ) :
    dirichletPolyDeriv S a t =
      ∑ n ∈ S, (-Complex.I * Real.log n) * a n * Complex.exp (-Complex.I * Real.log n * t) := by
  rw [dirichletPolyDeriv_def, filter_true_of_mem hS]

/-- On the empty index set, `LargeSieve.dirichletPolyDeriv` vanishes. -/
@[simp, grind =]
theorem dirichletPolyDeriv_empty (a : ℕ → ℂ) (t : ℝ) : dirichletPolyDeriv ∅ a t = 0 := by
  simp [dirichletPolyDeriv_def]

/-- For the zero coefficient sequence, `LargeSieve.dirichletPolyDeriv` vanishes. -/
@[simp, grind =]
theorem dirichletPolyDeriv_zero_left (S : Finset ℕ) (t : ℝ) : dirichletPolyDeriv S 0 t = 0 := by
  simp [dirichletPolyDeriv_def]

/-- Gallagher's logarithmically centered window derivative coefficient
$a'_u(n) = -i(\log n - u)a_n$ for $n \ge 1$ (and $0$ at $n = 0$), centered at $u \in \mathbb{R}$. -/
noncomputable def gallagherWindowCoeff (u : ℝ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  if 1 ≤ n then (-Complex.I * (Real.log n - u)) * a n else 0

/-- Definitional equality for `LargeSieve.gallagherWindowCoeff`. -/
theorem gallagherWindowCoeff_def (u : ℝ) (a : ℕ → ℂ) (n : ℕ) :
    gallagherWindowCoeff u a n =
      if 1 ≤ n then (-Complex.I * (Real.log n - u)) * a n else 0 := by rfl

/-- Evaluation of `LargeSieve.gallagherWindowCoeff` for positive integers $n \ge 1$. -/
theorem gallagherWindowCoeff_apply (u : ℝ) (a : ℕ → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    gallagherWindowCoeff u a n = (-Complex.I * (Real.log n - u)) * a n := by
  rw [gallagherWindowCoeff_def, ite_eq_left_iff.mpr fun h ↦ absurd hn h]

/-- At $n = 0$, `LargeSieve.gallagherWindowCoeff` vanishes. -/
@[simp, grind =] theorem gallagherWindowCoeff_zero_right (u : ℝ) (a : ℕ → ℂ) :
    gallagherWindowCoeff u a 0 = 0 := by simp [gallagherWindowCoeff_def]

/-- For the zero coefficient sequence, `LargeSieve.gallagherWindowCoeff` vanishes. -/
@[simp, grind =] theorem gallagherWindowCoeff_zero_left (u : ℝ) (n : ℕ) :
    gallagherWindowCoeff u 0 n = 0 := by simp [gallagherWindowCoeff_def]

/-- Gallagher's logarithmically centered windowed Dirichlet polynomial
$\sum_{n \in S,\, n \ge 1} a_n \exp(-i(\log n - u)t)$ centered at $u \in \mathbb{R}$. -/
noncomputable def gallagherWindowedPoly (S : Finset ℕ) (a : ℕ → ℂ) (u t : ℝ) : ℂ :=
  ∑ n ∈ S.filter (1 ≤ ·), a n * Complex.exp (-Complex.I * (Real.log n - u) * t)

/-- Definitional equality for `LargeSieve.gallagherWindowedPoly`. -/
theorem gallagherWindowedPoly_def (S : Finset ℕ) (a : ℕ → ℂ) (u t : ℝ) :
    gallagherWindowedPoly S a u t =
      ∑ n ∈ S.filter (1 ≤ ·), a n * Complex.exp (-Complex.I * (Real.log n - u) * t) := by rfl

/-- Unfiltered sum formula for `LargeSieve.gallagherWindowedPoly` when every $n \in S$ satisfies
$1 \le n$. -/
theorem gallagherWindowedPoly_apply {S : Finset ℕ} (hS : ∀ n ∈ S, 1 ≤ n)
    (a : ℕ → ℂ) (u t : ℝ) :
    gallagherWindowedPoly S a u t =
      ∑ n ∈ S, a n * Complex.exp (-Complex.I * (Real.log n - u) * t) := by
  rw [gallagherWindowedPoly_def, filter_true_of_mem hS]

/-- On the empty index set, `LargeSieve.gallagherWindowedPoly` vanishes. -/
@[simp, grind =] theorem gallagherWindowedPoly_empty (a : ℕ → ℂ) (u t : ℝ) :
    gallagherWindowedPoly ∅ a u t = 0 := by simp [gallagherWindowedPoly_def]

/-- For the zero coefficient sequence, `LargeSieve.gallagherWindowedPoly` vanishes. -/
@[simp, grind =] theorem gallagherWindowedPoly_zero_left (S : Finset ℕ) (u t : ℝ) :
    gallagherWindowedPoly S 0 u t = 0 := by simp [gallagherWindowedPoly_def]

/-! ### Calculus and Gallagher 1D Sobolev bounds for Dirichlet polynomials -/

private lemma cexp_neg_I_mul_log_eq_cpow {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    Complex.exp (-Complex.I * Real.log n * t) = (n : ℂ) ^ (-Complex.I * t) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Complex.cpow_def_of_ne_zero hn_ne, ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
  congr 1; ring

/-- When every $n \in S$ satisfies $1 \le n$, `LargeSieve.dirichletPoly` coincides with
$\sum_{n \in S} a_n n^{-i t}$. -/
theorem dirichletPoly_eq_sum_cpow {S : Finset ℕ} (hS : ∀ n ∈ S, 1 ≤ n) (a : ℕ → ℂ) (t : ℝ) :
    dirichletPoly S a t = ∑ n ∈ S, a n * (n : ℂ) ^ (-Complex.I * t) := by
  rw [dirichletPoly_apply hS]
  exact sum_congr rfl fun n hn ↦ by rw [cexp_neg_I_mul_log_eq_cpow (hS n hn) t]

/-- At $t = 0$, for any finite set $S \subseteq \mathbb{N}$ of positive integers,
`LargeSieve.dirichletPoly` evaluates to $\sum_{n \in S} a_n$. -/
theorem dirichletPoly_zero_right {S : Finset ℕ} (hS : ∀ n ∈ S, 1 ≤ n) (a : ℕ → ℂ) :
    dirichletPoly S a 0 = ∑ n ∈ S, a n := by
  rw [dirichletPoly_apply hS]; simp

private lemma norm_cexp_neg_I_mul_real (c t : ℝ) :
    ‖Complex.exp (-Complex.I * c * t)‖ = 1 := by
  rw [show -Complex.I * (c : ℂ) * (t : ℂ) = (((-c * t : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_mul_cexp_neg_I_mul_log (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    ‖a n * Complex.exp (-Complex.I * Real.log n * t)‖ = ‖a n‖ := by
  rw [norm_mul, norm_cexp_neg_I_mul_real, mul_one]

/-- At logarithmic center $u = 0$, for $n \ge 1$, `LargeSieve.gallagherWindowCoeff` equals
$(-i \log n) a_n$. -/
theorem gallagherWindowCoeff_zero (a : ℕ → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    gallagherWindowCoeff 0 a n = (-Complex.I * Real.log n) * a n := by
  rw [gallagherWindowCoeff_apply 0 a hn]; simp

/-- For $n \ge 1$, `‖gallagherWindowCoeff u a n‖ = |log n - u| * ‖a n‖`. -/
theorem norm_gallagherWindowCoeff (u : ℝ) (a : ℕ → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ‖gallagherWindowCoeff u a n‖ = |Real.log n - u| * ‖a n‖ := by
  have h : (-Complex.I * ((Real.log n : ℂ) - u)) * a n =
      -Complex.I * ((Real.log n - u : ℝ) : ℂ) * a n := by push_cast; ring
  rw [gallagherWindowCoeff_apply u a hn, h, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]

/-- For $n \ge 1$, `‖gallagherWindowCoeff u a n‖ ^ 2 = (log n - u) ^ 2 * ‖a n‖ ^ 2`. -/
theorem norm_gallagherWindowCoeff_sq (u : ℝ) (a : ℕ → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ‖gallagherWindowCoeff u a n‖ ^ 2 = (Real.log n - u) ^ 2 * ‖a n‖ ^ 2 := by
  rw [norm_gallagherWindowCoeff u a hn, mul_pow, sq_abs]

/-- At logarithmic center $u = 0$, `LargeSieve.gallagherWindowedPoly` reduces to
`LargeSieve.dirichletPoly`. -/
@[simp, grind =] theorem gallagherWindowedPoly_zero (S : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) :
    gallagherWindowedPoly S a 0 t = dirichletPoly S a t := by
  simp [gallagherWindowedPoly_def, dirichletPoly_def]

/-- At logarithmic center $u = 0$, evaluating `LargeSieve.dirichletPoly` on
`LargeSieve.gallagherWindowCoeff 0 a` yields `LargeSieve.dirichletPolyDeriv`. -/
@[simp, grind =]
theorem dirichletPoly_gallagherWindowCoeff_zero (S : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) :
    dirichletPoly S (gallagherWindowCoeff 0 a) t = dirichletPolyDeriv S a t := by
  rw [dirichletPoly_def, dirichletPolyDeriv_def]
  exact sum_congr rfl fun n hn ↦ by rw [gallagherWindowCoeff_zero a (mem_filter.mp hn).2]

/-- Factoring out the phase $\exp(i u t)$ relates `LargeSieve.gallagherWindowedPoly` to
`LargeSieve.dirichletPoly`. -/
theorem gallagherWindowedPoly_eq_mul_dirichletPoly (S : Finset ℕ) (a : ℕ → ℂ) (u t : ℝ) :
    gallagherWindowedPoly S a u t =
      Complex.exp (Complex.I * u * t) * dirichletPoly S a t := by
  rw [gallagherWindowedPoly_def, dirichletPoly_def, mul_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring

/-- Norm equality `‖gallagherWindowedPoly S a u t‖ = ‖dirichletPoly S a t‖`. -/
theorem norm_gallagherWindowedPoly (S : Finset ℕ) (a : ℕ → ℂ) (u t : ℝ) :
    ‖gallagherWindowedPoly S a u t‖ = ‖dirichletPoly S a t‖ := by
  have hexp : ‖Complex.exp (Complex.I * (u : ℂ) * (t : ℂ))‖ = 1 := by
    rw [show Complex.I * (u : ℂ) * (t : ℂ) = (((u * t : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [gallagherWindowedPoly_eq_mul_dirichletPoly, norm_mul, hexp, one_mul]

private lemma hasDerivAt_cexp_const_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.exp (c * τ)) (c * Complex.exp (c * t)) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ c * (τ : ℂ)) (c * 1) t :=
    (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
  simpa [mul_comm] using hlin.cexp

/-- Vertical derivative of `LargeSieve.gallagherWindowedPoly` with respect to $t \in \mathbb{R}$. -/
theorem hasDerivAt_gallagherWindowedPoly (S : Finset ℕ) (a : ℕ → ℂ) (u t : ℝ) :
    HasDerivAt (gallagherWindowedPoly S a u)
      (gallagherWindowedPoly S (gallagherWindowCoeff u a) u t) t := by
  rw [funext (gallagherWindowedPoly_def S a u), gallagherWindowedPoly_def]
  have h : ∀ n ∈ S.filter (1 ≤ ·), HasDerivAt
      (fun τ : ℝ ↦ a n * Complex.exp (-Complex.I * (Real.log n - u) * τ))
      (gallagherWindowCoeff u a n * Complex.exp (-Complex.I * (Real.log n - u) * t)) t := by
    intro n hn
    have h1 := (hasDerivAt_cexp_const_mul (-Complex.I * (Real.log n - u)) t).const_mul (a n)
    rw [gallagherWindowCoeff_apply u a (mem_filter.mp hn).2]
    simpa [mul_assoc, mul_left_comm (a n)] using h1
  simpa [sum_fn] using HasDerivAt.sum h

/-- Vertical derivative of `LargeSieve.dirichletPoly` with respect to $t \in \mathbb{R}$. -/
theorem hasDerivAt_dirichletPoly (S : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) :
    HasDerivAt (dirichletPoly S a) (dirichletPolyDeriv S a t) t := by
  have h := hasDerivAt_gallagherWindowedPoly S a 0 t
  have h_fn : gallagherWindowedPoly S a 0 = dirichletPoly S a :=
    funext (gallagherWindowedPoly_zero S a)
  rwa [h_fn, gallagherWindowedPoly_zero, dirichletPoly_gallagherWindowCoeff_zero] at h

/-- Continuity of `LargeSieve.gallagherWindowedPoly` in the vertical frequency $t \in \mathbb{R}$.
-/
@[fun_prop] theorem continuous_gallagherWindowedPoly (S : Finset ℕ) (a : ℕ → ℂ) (u : ℝ) :
    Continuous (gallagherWindowedPoly S a u) := by
  rw [funext (gallagherWindowedPoly_def S a u)]
  exact continuous_finsetSum _ fun _ _ ↦ continuous_const.mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))

/-- Continuity of `LargeSieve.dirichletPoly` in the vertical frequency $t \in \mathbb{R}$. -/
@[fun_prop] theorem continuous_dirichletPoly (S : Finset ℕ) (a : ℕ → ℂ) :
    Continuous (dirichletPoly S a) := by
  rw [show dirichletPoly S a = gallagherWindowedPoly S a 0 from
    funext fun t ↦ (gallagherWindowedPoly_zero S a t).symm]
  exact continuous_gallagherWindowedPoly S a 0

/-- Continuity of `LargeSieve.dirichletPolyDeriv` in the vertical frequency $t \in \mathbb{R}$. -/
@[fun_prop] theorem continuous_dirichletPolyDeriv (S : Finset ℕ) (a : ℕ → ℂ) :
    Continuous (dirichletPolyDeriv S a) := by
  rw [show dirichletPolyDeriv S a = dirichletPoly S (gallagherWindowCoeff 0 a) from
    funext fun t ↦ (dirichletPoly_gallagherWindowCoeff_zero S a t).symm]
  exact continuous_dirichletPoly S (gallagherWindowCoeff 0 a)

private lemma gallagher_sobolev_1d {F F' G : ℝ → ℝ}
    (hF : Continuous F) (hF' : Continuous F') (hG : Continuous G)
    (hderiv : ∀ t, HasDerivAt F (F' t) t) (hFG : ∀ t, |F' t| ≤ G t)
    (τ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    F τ ≤ (1 / δ) * (∫ t in (τ - δ / 2)..(τ + δ / 2), F t) +
      (1 / 2) * (∫ t in (τ - δ / 2)..(τ + δ / 2), G t) := by
  set h : ℝ := δ / 2
  have hh_pos : 0 < h := half_pos hδ
  set U : ℝ → ℝ := fun t ↦ F t + h * G t
  have hU : Continuous U := hF.add (continuous_const.mul hG)
  have hG_nn : ∀ t, 0 ≤ G t := fun t ↦ (abs_nonneg (F' t)).trans (hFG t)
  have hleft : h * F τ ≤ ∫ t in (τ - h)..τ, U t := by
    have hd1 : ∀ t ∈ Set.uIcc (τ - h) τ,
        HasDerivAt (fun s ↦ (s - (τ - h)) * F s) (F t + (t - (τ - h)) * F' t) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ s - (τ - h)) 1 t := (hasDerivAt_id t).sub_const (τ - h)
      convert hlin.mul (hderiv t) using 1; ring
    have hint1 : IntervalIntegrable (fun t ↦ F t + (t - (τ - h)) * F' t) volume (τ - h) τ :=
      (hF.add ((continuous_id.sub continuous_const).mul hF')).intervalIntegrable _ _
    have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 hint1
    have hm1 := intervalIntegral.integral_mono_on (by linarith) hint1
      (hU.intervalIntegrable _ _) fun t ht ↦ by
        have h1 : (t - (τ - h)) * F' t ≤ h * G t :=
          ((mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith [ht.1])).trans
            (mul_le_mul_of_nonneg_right (by linarith [ht.2]) (abs_nonneg _))).trans
            (mul_le_mul_of_nonneg_left (hFG t) hh_pos.le)
        dsimp [U]; linarith
    linarith [show (τ - (τ - h)) * F τ - (τ - h - (τ - h)) * F (τ - h) = h * F τ by ring]
  have hright : h * F τ ≤ ∫ t in τ..(τ + h), U t := by
    have hd2 : ∀ t ∈ Set.uIcc τ (τ + h),
        HasDerivAt (fun s ↦ -(τ + h - s) * F s) (F t - (τ + h - t) * F' t) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ -(τ + h - s)) (-(-1)) t :=
        ((hasDerivAt_id t).const_sub (τ + h)).neg
      convert hlin.mul (hderiv t) using 1; ring
    have hint2 : IntervalIntegrable (fun t ↦ F t - (τ + h - t) * F' t) volume τ (τ + h) :=
      (hF.sub ((continuous_const.sub continuous_id).mul hF')).intervalIntegrable _ _
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 hint2
    have hm2 := intervalIntegral.integral_mono_on (by linarith) hint2
      (hU.intervalIntegrable _ _) fun t ht ↦ by
        have h2 : -((τ + h - t) * F' t) ≤ h * G t := by
          rw [show -((τ + h - t) * F' t) = (τ + h - t) * (-F' t) by ring]
          exact ((mul_le_mul_of_nonneg_left (neg_le_abs _) (by linarith [ht.2])).trans
            (mul_le_mul_of_nonneg_right (by linarith [ht.1]) (abs_nonneg _))).trans
            (mul_le_mul_of_nonneg_left (hFG t) hh_pos.le)
        dsimp [U]; linarith [hG_nn t]
    linarith [show -(τ + h - (τ + h)) * F (τ + h) - -(τ + h - τ) * F τ = h * F τ by ring]
  have hcomb : δ * F τ ≤ (∫ t in (τ - h)..(τ + h), F t) + h * (∫ t in (τ - h)..(τ + h), G t) := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hU.intervalIntegrable (τ - h) τ) (hU.intervalIntegrable τ (τ + h))
    have hsplit : ∫ t in (τ - h)..(τ + h), U t = (∫ t in (τ - h)..(τ + h), F t) +
        h * (∫ t in (τ - h)..(τ + h), G t) := by
      dsimp [U]; rw [intervalIntegral.integral_add (hF.intervalIntegrable _ _)
        ((hG.intervalIntegrable _ _).const_mul h), intervalIntegral.integral_const_mul]
    linarith [show δ * F τ = h * F τ + h * F τ by dsimp [h]; ring]
  refine ((le_div_iff₀' hδ).mpr hcomb).trans_eq ?_
  dsimp [h]; field_simp [hδ.ne']

private lemma sum_integral_disjoint_Ioc_le {ι : Type*} (s : Finset ι) (τ : ι → ℝ)
    {δ A B : ℝ} (hδ : 0 < δ) (hAB : A ≤ B)
    (hsub : ∀ i ∈ s, A ≤ τ i - δ / 2 ∧ τ i + δ / 2 ≤ B)
    (hsep : (s : Set ι).Pairwise fun i j ↦ δ ≤ |τ i - τ j|)
    {w : ℝ → ℝ} (hw_cont : Continuous w) (hw_nn : ∀ t, 0 ≤ w t) :
    ∑ i ∈ s, ∫ t in (τ i - δ / 2)..(τ i + δ / 2), w t ≤ ∫ t in A..B, w t := by
  set I : ι → Set ℝ := fun i ↦ Set.Ioc (τ i - δ / 2) (τ i + δ / 2)
  have hI_sub : ∀ i ∈ s, I i ⊆ Set.Ioc A B := fun i hi t ht ↦
    ⟨(hsub i hi).1.trans_lt ht.1, ht.2.trans (hsub i hi).2⟩
  have hI_disj : Pairwise (Function.onFun Disjoint fun x : {i // i ∈ s} ↦ I x.val) :=
    fun x y hxy ↦ Set.disjoint_left.mpr fun t hti htj ↦ by
      have hsp : δ ≤ |τ x.val - τ y.val| := hsep x.property y.property (Subtype.coe_ne_coe.mpr hxy)
      rcases le_total (τ x.val) (τ y.val) with hij_le | hji_le
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hij_le)] at hsp; linarith [hti.2, htj.1]
      · rw [abs_of_nonneg (sub_nonneg.mpr hji_le)] at hsp; linarith [htj.2, hti.1]
  have hw_AB : IntegrableOn w (Set.Ioc A B) :=
    hw_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have heq : ∑ i ∈ s, (∫ t in (τ i - δ / 2)..(τ i + δ / 2), w t) =
      ∑ x : {i // i ∈ s}, ∫ t in I x.val, w t :=
    (sum_congr rfl fun i _ ↦ intervalIntegral.integral_of_le (by linarith)).trans
      (sum_attach s fun i ↦ ∫ t in I i, w t).symm
  rw [heq, ← MeasureTheory.integral_iUnion_fintype (fun _ ↦ measurableSet_Ioc) hI_disj
    (fun x ↦ hw_AB.mono_set (hI_sub x.val x.property)), intervalIntegral.integral_of_le hAB]
  exact MeasureTheory.setIntegral_mono_set hw_AB (Filter.Eventually.of_forall hw_nn)
    (Filter.Eventually.of_forall fun t ht ↦ by
      rcases Set.mem_iUnion.mp ht with ⟨x, htx⟩; exact hI_sub x.val x.property htx)

/-- **Gallagher's 1D Sobolev inequality for Dirichlet polynomials**: for any finite subset
$S \subseteq \mathbb{N}$, logarithmic center $u \in \mathbb{R}$, vertical frequency
$\tau \in \mathbb{R}$, and $\delta, \lambda > 0$,
$\|D(S, a, \tau)\|^2 \le (1/\delta + \lambda/2) \int_{\tau-\delta/2}^{\tau+\delta/2}
\|D(S, a, t)\|^2\,dt + \frac{1}{2\lambda} \int_{\tau-\delta/2}^{\tau+\delta/2}
\|D(S, a'_u, t)\|^2\,dt$. -/
theorem dirichletPoly_norm_sq_sobolev_le (S : Finset ℕ) (a : ℕ → ℂ) (u τ : ℝ)
    {δ lam : ℝ} (hδ : 0 < δ) (hlam : 0 < lam) :
    ‖dirichletPoly S a τ‖ ^ 2 ≤
      (1 / δ + lam / 2) * (∫ t in (τ - δ / 2)..(τ + δ / 2), ‖dirichletPoly S a t‖ ^ 2) +
      (1 / (2 * lam)) *
        (∫ t in (τ - δ / 2)..(τ + δ / 2),
          ‖dirichletPoly S (gallagherWindowCoeff u a) t‖ ^ 2) := by
  set a' : ℕ → ℂ := gallagherWindowCoeff u a
  set W := gallagherWindowedPoly S a u
  set W' := gallagherWindowedPoly S a' u
  set F : ℝ → ℝ := fun t ↦ ‖dirichletPoly S a t‖ ^ 2
  set F₂ : ℝ → ℝ := fun t ↦ ‖dirichletPoly S a' t‖ ^ 2
  set F' : ℝ → ℝ := fun t ↦ 2 * ⟪W t, W' t⟫
  set G : ℝ → ℝ := fun t ↦ lam * F t + lam⁻¹ * F₂ t
  have hF : Continuous F := (continuous_pow 2).comp (continuous_dirichletPoly S a).norm
  have hF₂ : Continuous F₂ := (continuous_pow 2).comp (continuous_dirichletPoly S a').norm
  have hF' : Continuous F' := continuous_const.mul
    ((continuous_gallagherWindowedPoly S a u).inner (continuous_gallagherWindowedPoly S a' u))
  have hG : Continuous G := (hF.const_mul lam).add (hF₂.const_mul lam⁻¹)
  have hderiv : ∀ t, HasDerivAt F (F' t) t := fun t ↦ by
    rw [show F = fun s ↦ ‖W s‖ ^ 2 from funext fun s ↦ by simp [F, W, norm_gallagherWindowedPoly]]
    exact (hasDerivAt_gallagherWindowedPoly S a u t).norm_sq
  have hFG : ∀ t, |F' t| ≤ G t := fun t ↦ by
    have h_cs : |F' t| ≤ 2 * ‖dirichletPoly S a t‖ * ‖dirichletPoly S a' t‖ := by
      calc |2 * ⟪W t, W' t⟫| = 2 * |⟪W t, W' t⟫| := by rw [abs_mul, abs_of_pos zero_lt_two]
        _ ≤ 2 * (‖W t‖ * ‖W' t‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (W t) (W' t)) zero_le_two
        _ = 2 * ‖dirichletPoly S a t‖ * ‖dirichletPoly S a' t‖ := by
            simp [W, W', norm_gallagherWindowedPoly, mul_assoc]
    have h_sq : 0 ≤ lam⁻¹ * (lam * ‖dirichletPoly S a t‖ - ‖dirichletPoly S a' t‖) ^ 2 := by
      positivity
    have h_id : G t - 2 * ‖dirichletPoly S a t‖ * ‖dirichletPoly S a' t‖ =
        lam⁻¹ * (lam * ‖dirichletPoly S a t‖ - ‖dirichletPoly S a' t‖) ^ 2 := by
      dsimp [G, F, F₂]; field_simp [hlam.ne']; ring
    linarith
  have h_gal := gallagher_sobolev_1d hF hF' hG hderiv hFG τ hδ
  dsimp only [G] at h_gal
  rw [intervalIntegral.integral_add
    ((hF.const_mul lam).intervalIntegrable _ _) ((hF₂.const_mul lam⁻¹).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h_gal
  exact h_gal.trans_eq (by dsimp [F, F₂]; ring)

/-- Uncentered ($u = 0$) Gallagher 1D Sobolev inequality for `LargeSieve.dirichletPoly` in terms of
`LargeSieve.dirichletPolyDeriv`. -/
theorem dirichletPoly_norm_sq_sobolev_zero_le (S : Finset ℕ) (a : ℕ → ℂ) (τ : ℝ)
    {δ lam : ℝ} (hδ : 0 < δ) (hlam : 0 < lam) :
    ‖dirichletPoly S a τ‖ ^ 2 ≤
      (1 / δ + lam / 2) * (∫ t in (τ - δ / 2)..(τ + δ / 2), ‖dirichletPoly S a t‖ ^ 2) +
      (1 / (2 * lam)) * (∫ t in (τ - δ / 2)..(τ + δ / 2), ‖dirichletPolyDeriv S a t‖ ^ 2) := by
  simpa only [dirichletPoly_gallagherWindowCoeff_zero] using
    dirichletPoly_norm_sq_sobolev_le S a 0 τ hδ hlam

/-- Summed Gallagher 1D Sobolev bound over a finite set $s$ of $\delta$-spaced vertical frequencies
$(\tau_i)_{i \in s}$ with $[\tau_i - \delta/2, \tau_i + \delta/2] \subseteq [A, B]$. -/
theorem sum_dirichletPoly_norm_sq_sobolev_le {ι : Type*} (s : Finset ι) (τ : ι → ℝ)
    {δ A B lam : ℝ} (hδ : 0 < δ) (hAB : A ≤ B) (hlam : 0 < lam)
    (hsub : ∀ i ∈ s, A ≤ τ i - δ / 2 ∧ τ i + δ / 2 ≤ B)
    (hsep : (s : Set ι).Pairwise fun i j ↦ δ ≤ |τ i - τ j|)
    (S : Finset ℕ) (a : ℕ → ℂ) (u : ℝ) :
    ∑ i ∈ s, ‖dirichletPoly S a (τ i)‖ ^ 2 ≤
      (1 / δ + lam / 2) * (∫ t in A..B, ‖dirichletPoly S a t‖ ^ 2) +
      (1 / (2 * lam)) *
        (∫ t in A..B, ‖dirichletPoly S (gallagherWindowCoeff u a) t‖ ^ 2) := by
  have hF_cont : Continuous fun t ↦ ‖dirichletPoly S a t‖ ^ 2 :=
    (continuous_pow 2).comp (continuous_dirichletPoly S a).norm
  have hF'_cont : Continuous fun t ↦ ‖dirichletPoly S (gallagherWindowCoeff u a) t‖ ^ 2 :=
    (continuous_pow 2).comp (continuous_dirichletPoly S (gallagherWindowCoeff u a)).norm
  have h1 := sum_integral_disjoint_Ioc_le s τ hδ hAB hsub hsep hF_cont fun _ ↦ sq_nonneg _
  have h2 := sum_integral_disjoint_Ioc_le s τ hδ hAB hsub hsep hF'_cont fun _ ↦ sq_nonneg _
  calc ∑ i ∈ s, ‖dirichletPoly S a (τ i)‖ ^ 2
      ≤ (1 / δ + lam / 2) *
          (∑ i ∈ s, ∫ t in (τ i - δ / 2)..(τ i + δ / 2), ‖dirichletPoly S a t‖ ^ 2) +
        (1 / (2 * lam)) *
          (∑ i ∈ s, ∫ t in (τ i - δ / 2)..(τ i + δ / 2),
            ‖dirichletPoly S (gallagherWindowCoeff u a) t‖ ^ 2) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_le_sum fun i _ ↦ dirichletPoly_norm_sq_sobolev_le S a u (τ i) hδ hlam
    _ ≤ _ := by gcongr

/-- `Fintype` specialization of `LargeSieve.sum_dirichletPoly_norm_sq_sobolev_le` for a
`Pairwise` $\delta$-spaced vertical frequency family $\tau : \iota \to \mathbb{R}$. -/
theorem fintype_sum_dirichletPoly_norm_sq_sobolev_le {ι : Type*} [Fintype ι] (τ : ι → ℝ)
    {δ A B lam : ℝ} (hδ : 0 < δ) (hAB : A ≤ B) (hlam : 0 < lam)
    (hsub : ∀ i, A ≤ τ i - δ / 2 ∧ τ i + δ / 2 ≤ B)
    (hsep : Pairwise fun i j ↦ δ ≤ |τ i - τ j|)
    (S : Finset ℕ) (a : ℕ → ℂ) (u : ℝ) :
    ∑ i : ι, ‖dirichletPoly S a (τ i)‖ ^ 2 ≤
      (1 / δ + lam / 2) * (∫ t in A..B, ‖dirichletPoly S a t‖ ^ 2) +
      (1 / (2 * lam)) *
        (∫ t in A..B, ‖dirichletPoly S (gallagherWindowCoeff u a) t‖ ^ 2) :=
  sum_dirichletPoly_norm_sq_sobolev_le univ τ hδ hAB hlam (fun i _ ↦ hsub i)
    (hsep.set_pairwise _) S a u

/-- On $[1, L]$, the squared norms of `LargeSieve.gallagherWindowCoeff` at $u = 0$ are bounded by
$(\log L)^2 \sum_{n=1}^L \|a_n\|^2$. -/
theorem sum_norm_gallagherWindowCoeff_zero_sq_Icc_le (L : ℕ) (a : ℕ → ℂ) :
    ∑ n ∈ Icc 1 L, ‖gallagherWindowCoeff 0 a n‖ ^ 2 ≤
      (Real.log L) ^ 2 * ∑ n ∈ Icc 1 L, ‖a n‖ ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum fun n hn ↦ ?_
  rw [mem_Icc] at hn
  rw [norm_gallagherWindowCoeff_sq 0 a hn.1, sub_zero]
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn.1)
  have hlog_le : Real.log n ≤ Real.log L :=
    Real.log_le_log (Nat.cast_pos.mpr hn.1) (Nat.cast_le.mpr hn.2)
  gcongr

/-- On $(K, K']$ ($1 \le K \le K'$), centering at $u = (\log K + \log K') / 2$ bounds the squared
window coefficients by $((\log K' - \log K)/2)^2 \sum_{K < n \le K'} \|a_n\|^2$. -/
theorem sum_norm_gallagherWindowCoeff_midpoint_sq_Ioc_le {K K' : ℕ} (hK : 1 ≤ K) (hKK' : K ≤ K')
    (a : ℕ → ℂ) :
    ∑ n ∈ Ioc K K',
        ‖gallagherWindowCoeff ((Real.log K + Real.log K') / 2) a n‖ ^ 2 ≤
      ((Real.log K' - Real.log K) / 2) ^ 2 * ∑ n ∈ Ioc K K', ‖a n‖ ^ 2 := by
  set u : ℝ := (Real.log K + Real.log K') / 2
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [mul_sum]
  refine sum_le_sum fun n hn ↦ ?_
  rw [mem_Ioc] at hn
  have hlog_low : Real.log K ≤ Real.log n := Real.log_le_log hK_pos (Nat.cast_le.mpr hn.1.le)
  have hlog_high : Real.log n ≤ Real.log K' :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hn.2)
  have habs : |Real.log n - u| ≤ (Real.log K' - Real.log K) / 2 := by
    rw [abs_le]; dsimp [u]; exact ⟨by linarith, by linarith⟩
  have hlog_diff_nn : 0 ≤ (Real.log K' - Real.log K) / 2 := by
    have := Real.log_le_log hK_pos (Nat.cast_le.mpr hKK'); linarith
  rw [norm_gallagherWindowCoeff u a (by omega), mul_pow]
  gcongr

/-! ### Pointwise, continuous, hybrid, and dyadic multiplicative Large Sieve -/

/-- Compatibility of `LargeSieve.gallagherWindowCoeff` with Dirichlet character twisting. -/
theorem char_gallagherWindowCoeff_eq {q : ℕ} (u : ℝ) (a : ℕ → ℂ) (χ : DirichletCharacter ℂ q) :
    gallagherWindowCoeff u (fun m ↦ a m * χ (m : ZMod q)) =
      fun n ↦ gallagherWindowCoeff u a n * χ (n : ZMod q) := by
  ext n
  by_cases hn : 1 ≤ n
  · simp only [gallagherWindowCoeff_apply _ _ hn, mul_assoc]
  · simp [gallagherWindowCoeff_def, hn]

private lemma sum_mul_cexp_neg_I_mul_log_mul_char {S : Finset ℕ} (hS : ∀ n ∈ S, 1 ≤ n)
    (a : ℕ → ℂ) (t : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    (∑ n ∈ S, a n * Complex.exp (-Complex.I * Real.log n * t) * χ (n : ZMod q)) =
      dirichletPoly S (fun n ↦ a n * χ (n : ZMod q)) t := by
  rw [dirichletPoly_apply hS]; exact sum_congr rfl fun _ _ ↦ by ring

/-- **Pointwise multiplicative Large Sieve for Dirichlet polynomials**: for $Q \ge 1$,
$L \in \mathbb{N}$, $a : \mathbb{N} \to \mathbb{C}$, and vertical frequency $t \in \mathbb{R}$,
$\sum_{1 \le q \le Q} \frac{q}{\varphi(q)} \sum_{\chi \bmod q}^* \|D(I_L, a \cdot \chi, t)\|^2
\le (Q^2 + \pi L) \sum_{1 \le n \le L} \|a_n\|^2$. -/
theorem largeSieve_dirichletPoly_Icc_gallagher_le {Q : ℕ} (hQ : 1 ≤ Q) (L : ℕ)
    (a : ℕ → ℂ) (t : ℝ) :
    (∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
        ‖dirichletPoly (Icc 1 L) (fun n ↦ a n * χ (n : ZMod q)) t‖ ^ 2) ≤
      ((Q : ℝ) ^ 2 + Real.pi * L) * ∑ n ∈ Icc 1 L, ‖a n‖ ^ 2 := by
  have hIoc : Ioc 0 L = Icc 1 L := by ext n; simp only [mem_Ioc, mem_Icc]; omega
  have h := largeSieve_Ioc_gallagher_le hQ 0 L
    (fun n ↦ a n * Complex.exp (-Complex.I * Real.log n * t))
  simpa only [hIoc, Nat.sub_zero,
    sum_mul_cexp_neg_I_mul_log_mul_char (fun n hn ↦ (mem_Icc.mp hn).1),
    norm_mul_cexp_neg_I_mul_log] using h

/-- **Pointwise multiplicative Large Sieve for Dirichlet polynomials ($4(Q^2 + L)$ form)**:
for $Q \ge 1$, $L \in \mathbb{N}$, $a : \mathbb{N} \to \mathbb{C}$, and $t \in \mathbb{R}$,
$\sum_{1 \le q \le Q} \frac{q}{\varphi(q)} \sum_{\chi \bmod q}^* \|D(I_L, a \cdot \chi, t)\|^2
\le 4(Q^2 + L) \sum_{1 \le n \le L} \|a_n\|^2$. -/
theorem largeSieve_dirichletPoly_Icc_four_mul_le {Q : ℕ} (hQ : 1 ≤ Q) (L : ℕ)
    (a : ℕ → ℂ) (t : ℝ) :
    (∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
        ‖dirichletPoly (Icc 1 L) (fun n ↦ a n * χ (n : ZMod q)) t‖ ^ 2) ≤
      4 * ((Q : ℝ) ^ 2 + L) * ∑ n ∈ Icc 1 L, ‖a n‖ ^ 2 := by
  refine (largeSieve_dirichletPoly_Icc_gallagher_le hQ L a t).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ ↦ sq_nonneg _)
  nlinarith [Real.pi_le_four, sq_nonneg (Q : ℝ), Nat.cast_nonneg (α := ℝ) L]

/-- **Pointwise multiplicative Large Sieve for windowed derivative Dirichlet polynomials**:
for $Q \ge 1$, $L \in \mathbb{N}$, center $u \in \mathbb{R}$, $a : \mathbb{N} \to \mathbb{C}$, and
$t \in \mathbb{R}$,
$\sum_{1 \le q \le Q} \frac{q}{\varphi(q)} \sum_{\chi \bmod q}^*
\|D(I_L, (a \cdot \chi)'_u, t)\|^2 \le (Q^2 + \pi L) \sum_{1 \le n \le L} (\log n - u)^2 \|a_n\|^2$.
-/
theorem largeSieve_dirichletPoly_window_Icc_gallagher_le {Q : ℕ} (hQ : 1 ≤ Q) (L : ℕ)
    (u : ℝ) (a : ℕ → ℂ) (t : ℝ) :
    (∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
        ‖dirichletPoly (Icc 1 L)
          (gallagherWindowCoeff u (fun n ↦ a n * χ (n : ZMod q))) t‖ ^ 2) ≤
      ((Q : ℝ) ^ 2 + Real.pi * L) *
        ∑ n ∈ Icc 1 L, (Real.log n - u) ^ 2 * ‖a n‖ ^ 2 := by
  have h := largeSieve_dirichletPoly_Icc_gallagher_le hQ L (gallagherWindowCoeff u a) t
  simp_rw [char_gallagherWindowCoeff_eq]
  exact h.trans_eq (congr_arg _ (sum_congr rfl fun n hn ↦
    norm_gallagherWindowCoeff_sq u a (mem_Icc.mp hn).1))

/-- **Pointwise multiplicative Large Sieve for vertical derivative Dirichlet polynomials**:
for $Q \ge 1$, $L \in \mathbb{N}$, $a : \mathbb{N} \to \mathbb{C}$, and $t \in \mathbb{R}$,
$\sum_{1 \le q \le Q} \frac{q}{\varphi(q)} \sum_{\chi \bmod q}^* \|D'(I_L, a \cdot \chi, t)\|^2
\le (Q^2 + \pi L)(\log L)^2 \sum_{1 \le n \le L} \|a_n\|^2$. -/
theorem largeSieve_dirichletPolyDeriv_Icc_gallagher_le {Q : ℕ} (hQ : 1 ≤ Q) (L : ℕ)
    (a : ℕ → ℂ) (t : ℝ) :
    (∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
        ‖dirichletPolyDeriv (Icc 1 L) (fun n ↦ a n * χ (n : ZMod q)) t‖ ^ 2) ≤
      ((Q : ℝ) ^ 2 + Real.pi * L) * (Real.log L) ^ 2 * ∑ n ∈ Icc 1 L, ‖a n‖ ^ 2 := by
  have h1 := largeSieve_dirichletPoly_Icc_gallagher_le hQ L (gallagherWindowCoeff 0 a) t
  simp_rw [← char_gallagherWindowCoeff_eq, dirichletPoly_gallagherWindowCoeff_zero] at h1
  rw [mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left
    (sum_norm_gallagherWindowCoeff_zero_sq_Icc_le L a) (by positivity))

private lemma continuous_sum_primitive_dirichletPoly_norm_sq (Q : ℕ) (S : Finset ℕ) (a : ℕ → ℂ) :
    Continuous fun t : ℝ ↦
      ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
          ‖dirichletPoly S (fun n ↦ a n * χ (n : ZMod q)) t‖ ^ 2 :=
  continuous_finsetSum (Icc 1 Q) fun _ _ ↦ continuous_const.mul
    (continuous_finsetSum _ fun _ _ ↦ (continuous_pow 2).comp (continuous_dirichletPoly S _).norm)

/-- **Continuous multiplicative Large Sieve for Dirichlet polynomials**: integrating over any
vertical interval $[A, B]$ ($A \le B$) for $Q \ge 1$ and $L \in \mathbb{N}$ yields
$\int_A^B \sum_{1 \le q \le Q} \frac{q}{\varphi(q)} \sum_{\chi \bmod q}^*
\|D(I_L, a \cdot \chi, t)\|^2\,dt \le (B - A)(Q^2 + \pi L) \sum_{1 \le n \le L} \|a_n\|^2$. -/
theorem integral_largeSieve_dirichletPoly_Icc_gallagher_le {Q : ℕ} (hQ : 1 ≤ Q) (L : ℕ)
    (a : ℕ → ℂ) {A B : ℝ} (hAB : A ≤ B) :
    (∫ t in A..B,
      ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
          ‖dirichletPoly (Icc 1 L) (fun n ↦ a n * χ (n : ZMod q)) t‖ ^ 2) ≤
      (B - A) * ((Q : ℝ) ^ 2 + Real.pi * L) * ∑ n ∈ Icc 1 L, ‖a n‖ ^ 2 := by
  set C : ℝ := ((Q : ℝ) ^ 2 + Real.pi * L) * ∑ n ∈ Icc 1 L, ‖a n‖ ^ 2
  have h_int := (continuous_sum_primitive_dirichletPoly_norm_sq Q (Icc 1 L) a).intervalIntegrable
    (μ := volume) A B
  have h_mono := intervalIntegral.integral_mono_on hAB h_int (intervalIntegrable_const (c := C))
    fun t _ ↦ largeSieve_dirichletPoly_Icc_gallagher_le hQ L a t
  rw [intervalIntegral.integral_const, smul_eq_mul] at h_mono
  exact h_mono.trans_eq (by dsimp [C]; ring)

/-- **Continuous multiplicative Large Sieve for derivative Dirichlet polynomials**: integrating
over any vertical interval $[A, B]$ ($A \le B$) for $Q \ge 1$ and $L \in \mathbb{N}$ yields
$\int_A^B \sum_{1 \le q \le Q} \frac{q}{\varphi(q)} \sum_{\chi \bmod q}^*
\|D'(I_L, a \cdot \chi, t)\|^2\,dt \le (B - A)(Q^2 + \pi L)(\log L)^2
\sum_{1 \le n \le L} \|a_n\|^2$. -/
theorem integral_largeSieve_dirichletPolyDeriv_Icc_gallagher_le {Q : ℕ} (hQ : 1 ≤ Q) (L : ℕ)
    (a : ℕ → ℂ) {A B : ℝ} (hAB : A ≤ B) :
    (∫ t in A..B,
      ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
          ‖dirichletPolyDeriv (Icc 1 L) (fun n ↦ a n * χ (n : ZMod q)) t‖ ^ 2) ≤
      (B - A) * ((Q : ℝ) ^ 2 + Real.pi * L) * (Real.log L) ^ 2 * ∑ n ∈ Icc 1 L, ‖a n‖ ^ 2 := by
  have h := integral_largeSieve_dirichletPoly_Icc_gallagher_le hQ L (gallagherWindowCoeff 0 a) hAB
  simp_rw [← char_gallagherWindowCoeff_eq, dirichletPoly_gallagherWindowCoeff_zero] at h
  rw [mul_assoc ((B - A) * ((Q : ℝ) ^ 2 + Real.pi * L))]
  exact h.trans (mul_le_mul_of_nonneg_left (sum_norm_gallagherWindowCoeff_zero_sq_Icc_le L a)
    (mul_nonneg (sub_nonneg.mpr hAB) (by positivity)))

/-- **Gallagher's hybrid multiplicative Large Sieve for Dirichlet polynomials**: for $Q \ge 1$,
$L \in \mathbb{N}$, any finite set $s$ of $\delta$-spaced vertical frequencies $(\tau_i)_{i \in s}$
($\delta > 0$) with $[\tau_i - \delta/2, \tau_i + \delta/2] \subseteq [A, B]$ ($A \le B$), and any
$\lambda > 0$,
$\sum_{1 \le q \le Q} \frac{q}{\varphi(q)} \sum_{\chi \bmod q}^* \sum_{i \in s}
\|D(I_L, a \cdot \chi, \tau_i)\|^2 \le (B - A)(Q^2 + \pi L)
(1/\delta + \lambda/2 + (\log L)^2/(2\lambda)) \sum_{1 \le n \le L} \|a_n\|^2$. -/
theorem hybrid_largeSieve_dirichletPoly_Icc_le {ι : Type*} (s : Finset ι) (τ : ι → ℝ)
    {Q : ℕ} (hQ : 1 ≤ Q) (L : ℕ)
    {δ A B lam : ℝ} (hδ : 0 < δ) (hAB : A ≤ B) (hlam : 0 < lam)
    (hsub : ∀ i ∈ s, A ≤ τ i - δ / 2 ∧ τ i + δ / 2 ≤ B)
    (hsep : (s : Set ι).Pairwise fun i j ↦ δ ≤ |τ i - τ j|)
    (a : ℕ → ℂ) :
    (∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
        ∑ i ∈ s, ‖dirichletPoly (Icc 1 L) (fun n ↦ a n * χ (n : ZMod q)) (τ i)‖ ^ 2) ≤
      (B - A) * ((Q : ℝ) ^ 2 + Real.pi * L) *
        ((1 / δ + lam / 2) + (Real.log L) ^ 2 / (2 * lam)) *
        ∑ n ∈ Icc 1 L, ‖a n‖ ^ 2 := by
  have h_char : ∀ q : ℕ, ∀ χ : DirichletCharacter ℂ q,
      (∑ i ∈ s, ‖dirichletPoly (Icc 1 L) (fun n ↦ a n * χ (n : ZMod q)) (τ i)‖ ^ 2) ≤
        (1 / δ + lam / 2) *
          (∫ t in A..B, ‖dirichletPoly (Icc 1 L) (fun n ↦ a n * χ (n : ZMod q)) t‖ ^ 2) +
        (1 / (2 * lam)) *
          (∫ t in A..B, ‖dirichletPoly (Icc 1 L)
            (fun n ↦ gallagherWindowCoeff 0 a n * χ (n : ZMod q)) t‖ ^ 2) := fun q χ ↦ by
    simpa only [char_gallagherWindowCoeff_eq] using
      sum_dirichletPoly_norm_sq_sobolev_le s τ hδ hAB hlam hsub hsep
        (Icc 1 L) (fun n ↦ a n * χ (n : ZMod q)) 0
  have h_int_comm : ∀ b : ℕ → ℂ,
      (∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
          ∫ t in A..B, ‖dirichletPoly (Icc 1 L) (fun n ↦ b n * χ (n : ZMod q)) t‖ ^ 2) =
      ∫ t in A..B, ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
          ‖dirichletPoly (Icc 1 L) (fun n ↦ b n * χ (n : ZMod q)) t‖ ^ 2 := fun b ↦ by
    rw [intervalIntegral.integral_finsetSum]
    · refine sum_congr rfl fun q _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
      exact fun _ _ ↦ ((continuous_pow 2).comp
        (continuous_dirichletPoly (Icc 1 L) _).norm).intervalIntegrable A B
    · exact fun _ _ ↦ (continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
        (continuous_pow 2).comp (continuous_dirichletPoly (Icc 1 L) _).norm)).intervalIntegrable A B
  have h_sum_le : (∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
        ∑ i ∈ s, ‖dirichletPoly (Icc 1 L) (fun n ↦ a n * χ (n : ZMod q)) (τ i)‖ ^ 2) ≤
      (1 / δ + lam / 2) * (∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
          ∫ t in A..B, ‖dirichletPoly (Icc 1 L) (fun n ↦ a n * χ (n : ZMod q)) t‖ ^ 2) +
      (1 / (2 * lam)) * (∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
          ∫ t in A..B, ‖dirichletPoly (Icc 1 L)
            (fun n ↦ gallagherWindowCoeff 0 a n * χ (n : ZMod q)) t‖ ^ 2) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun q _ ↦ ?_
    rw [← mul_assoc, ← mul_assoc, mul_comm (1 / δ + lam / 2), mul_comm (1 / (2 * lam)),
      mul_assoc ((q : ℝ) / q.totient), mul_assoc ((q : ℝ) / q.totient), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun χ _ ↦ h_char q χ
  rw [h_int_comm a, h_int_comm (gallagherWindowCoeff 0 a)] at h_sum_le
  have hI1 := integral_largeSieve_dirichletPoly_Icc_gallagher_le hQ L a hAB
  have hI2' := (integral_largeSieve_dirichletPoly_Icc_gallagher_le hQ L
    (gallagherWindowCoeff 0 a) hAB).trans (mul_le_mul_of_nonneg_left
      (sum_norm_gallagherWindowCoeff_zero_sq_Icc_le L a)
      (mul_nonneg (sub_nonneg.mpr hAB) (by positivity)))
  exact (h_sum_le.trans (add_le_add (mul_le_mul_of_nonneg_left hI1 (by positivity))
    (mul_le_mul_of_nonneg_left hI2' (by positivity)))).trans_eq (by ring)

/-- `Fintype` specialization of `LargeSieve.hybrid_largeSieve_dirichletPoly_Icc_le` for a
`Pairwise` $\delta$-spaced vertical frequency family $\tau : \iota \to \mathbb{R}$. -/
theorem fintype_hybrid_largeSieve_dirichletPoly_Icc_le {ι : Type*} [Fintype ι] (τ : ι → ℝ)
    {Q : ℕ} (hQ : 1 ≤ Q) (L : ℕ)
    {δ A B lam : ℝ} (hδ : 0 < δ) (hAB : A ≤ B) (hlam : 0 < lam)
    (hsub : ∀ i, A ≤ τ i - δ / 2 ∧ τ i + δ / 2 ≤ B)
    (hsep : Pairwise fun i j ↦ δ ≤ |τ i - τ j|)
    (a : ℕ → ℂ) :
    (∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
        ∑ i : ι, ‖dirichletPoly (Icc 1 L) (fun n ↦ a n * χ (n : ZMod q)) (τ i)‖ ^ 2) ≤
      (B - A) * ((Q : ℝ) ^ 2 + Real.pi * L) *
        ((1 / δ + lam / 2) + (Real.log L) ^ 2 / (2 * lam)) *
        ∑ n ∈ Icc 1 L, ‖a n‖ ^ 2 :=
  hybrid_largeSieve_dirichletPoly_Icc_le univ τ hQ L hδ hAB hlam (fun i _ ↦ hsub i)
    (hsep.set_pairwise _) a

/-- **Pointwise multiplicative Large Sieve on a dyadic subinterval $(K, K']$**: for $Q \ge 1$,
$K, K' \in \mathbb{N}$, $a : \mathbb{N} \to \mathbb{C}$, and $t \in \mathbb{R}$,
$\sum_{1 \le q \le Q} \frac{q}{\varphi(q)} \sum_{\chi \bmod q}^*
\|D(\mathrm{Ioc}\,K\,K', a \cdot \chi, t)\|^2 \le (Q^2 + \pi \max(K' - K, 0))
\sum_{K < n \le K'} \|a_n\|^2$. -/
theorem largeSieve_dirichletPoly_dyadic_sub_gallagher_le {Q : ℕ} (hQ : 1 ≤ Q) (K K' : ℕ)
    (a : ℕ → ℂ) (t : ℝ) :
    (∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
        ‖dirichletPoly (Ioc K K') (fun n ↦ a n * χ (n : ZMod q)) t‖ ^ 2) ≤
      ((Q : ℝ) ^ 2 + Real.pi * (K' - K : ℕ)) * ∑ n ∈ Ioc K K', ‖a n‖ ^ 2 := by
  have h := largeSieve_Ioc_gallagher_le hQ K K'
    (fun n ↦ a n * Complex.exp (-Complex.I * Real.log n * t))
  simpa only [sum_mul_cexp_neg_I_mul_log_mul_char (fun n hn ↦ Nat.one_le_of_lt (mem_Ioc.mp hn).1),
    norm_mul_cexp_neg_I_mul_log] using h

/-- **Pointwise multiplicative Large Sieve on $(K, K']$ for midpoint-windowed derivative Dirichlet
polynomials**: for $Q \ge 1$ and $1 \le K < K'$, centering at $u = (\log K + \log K')/2$ yields
$\sum_{1 \le q \le Q} \frac{q}{\varphi(q)} \sum_{\chi \bmod q}^*
\|D(\mathrm{Ioc}\,K\,K', (a \cdot \chi)'_u, t)\|^2 \le (Q^2 + \pi(K' - K))
((\log K' - \log K)/2)^2 \sum_{K < n \le K'} \|a_n\|^2$. -/
theorem largeSieve_dirichletPoly_dyadic_midpoint_gallagher_le {Q K K' : ℕ} (hQ : 1 ≤ Q)
    (hK1 : 1 ≤ K) (hK : K < K') (a : ℕ → ℂ) (t : ℝ) :
    (∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
        ‖dirichletPoly (Ioc K K')
          (gallagherWindowCoeff ((Real.log K + Real.log K') / 2)
            (fun n ↦ a n * χ (n : ZMod q))) t‖ ^ 2) ≤
      ((Q : ℝ) ^ 2 + Real.pi * (K' - K : ℕ)) *
        ((Real.log K' - Real.log K) / 2) ^ 2 * ∑ n ∈ Ioc K K', ‖a n‖ ^ 2 := by
  set u : ℝ := (Real.log K + Real.log K') / 2
  have h1 := largeSieve_dirichletPoly_dyadic_sub_gallagher_le hQ K K' (gallagherWindowCoeff u a) t
  simp_rw [← char_gallagherWindowCoeff_eq] at h1
  rw [mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left
    (sum_norm_gallagherWindowCoeff_midpoint_sq_Ioc_le hK1 hK.le a) (by positivity))

end LargeSieve
