module

public import PaperLib.Analysis.SpecialFunctions.DiscreteBessel.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.FourierCharacter

/-!
# Discrete Bessel and Modified Bessel Functions: Integral Representations and Recurrences

This module develops the trigonometric Fourier-moment, integral-representation, and recurrence
theory for the Cuchta–Bohner–Slavík discrete modified Bessel function `discreteBesselI` ($I_n^c(t)$)
and discrete Bessel function `discreteBesselJ` ($J_n^c(t)$) over `ℂ` and `ℝ`:

1. **Fourier moments of powers of cosine and sine**:
   exact closed-form evaluations of $(2\pi)^{-1} \int_{-\pi}^{\pi} \cos^j u\,e^{inu}\,\mathrm{d}u$
   and $(2\pi)^{-1} \int_{-\pi}^{\pi} \sin^j u\,e^{inu}\,\mathrm{d}u$ for all $j, n \in \mathbb{N}$
   (both for `Complex.cos`/`Complex.sin` and coerced `Real.cos`/`Real.sin`), together with the
   quarter-period cosine power integral
   $\frac{2^{k+1}}{\pi}\int_0^{\pi/2} \cos^{2k}(x)\cos(2nx)\,\mathrm{d}x$.
2. **Discrete Hansen–Bessel integrals** (
 ):
   for every $\alpha \in \mathbb{C}$ and $n, k \in \mathbb{N}$,
   $(2\pi)^{-1} \int_{-\pi}^{\pi} (1 + \alpha\cos u)^k e^{inu}\,\mathrm{d}u = I_n^\alpha(k)$ and
   $(2\pi)^{-1} \int_{-\pi}^{\pi} (1 - i\alpha\sin u)^k e^{inu}\,\mathrm{d}u = J_n^\alpha(k)$,
   together with real-parameter specializations, real cosine integrals on $[-\pi, \pi]$ and
   $[0, \pi]$, and sharp global bounds $|I_n^\alpha(k)| \le (1 + |\alpha|)^k$ and
   $|J_n^c(t)| \le (\sqrt{1 + c^2})^t$.
3. **Time-step recurrences, contiguous order recurrence, four-step difference, and discrete
   $I \leftrightarrow J$ identity**: forward time-step
   recurrences for $I_0^c(k+1)$ and $I_n^c(k+1)$ ($n \ge 1$), periodic integration-by-parts
   contiguous order recurrence for $J_m^c$ ($m \ge 1$, both division-free for all $c$ and divided
   for $c \neq 0$), the four-step difference identity expressing $J_{2n}^c(t) - J_{2n+4}^c(t)$ via
   $J_{2n+1}^c(t+1)$ and $J_{2n+3}^c(t+1)$, and the finite convolution-type connection formula
   $J_{2n}^{2c}(t) = \sum_{k=0}^{\lfloor t/2 \rfloor} (-1)^{k+n} (2c^2)^k \binom{t}{2k} I_n^1(k)$
   over both `ℂ` and `ℝ`.

## Main declarations

* `Complex.integral_ofReal_cos_pow_mul_exp`, `Complex.integral_cos_pow_mul_exp`,
  `Complex.integral_ofReal_sin_pow_mul_exp`, `Complex.integral_sin_pow_mul_exp`,
  `Real.integral_cos_even_pow_mul_cos_eq_discreteBesselI`, `Real.integral_cos_even_pow_mul_cos`:
  Fourier moments of $\cos^j u$ and $\sin^j u$ on $[-\pi, \pi]$ and quarter-period cosine moments on
  $[0, \pi / 2]$.
* `Complex.discreteBesselI_eq_integral`, `Complex.discreteBesselI_eq_integral_ccos`,
  `Complex.discreteBesselJ_eq_integral`, `Complex.discreteBesselJ_eq_integral_csin`,
  `Complex.ofReal_discreteBesselI_eq_integral`, `Complex.ofReal_discreteBesselJ_eq_integral`,
  `Real.discreteBesselI_eq_re_integral`, `Real.discreteBesselJ_eq_re_integral`,
  `Real.discreteBesselI_eq_integral_cos`, `Real.discreteBesselI_eq_integral_cos_zero_pi`,
  `Complex.norm_discreteBesselI_le`, `Real.abs_discreteBesselJ_le_sqrt_pow`: discrete Hansen–Bessel
  integral representations and global exponential envelope bounds.
* `Complex.discreteBesselI_succ_zero`, `Complex.discreteBesselI_succ_of_pos`,
  `Real.discreteBesselI_succ_zero`, `Real.discreteBesselI_succ_of_pos`: forward time-step
  recurrences for $I_n^c$.
* `Complex.mul_discreteBesselJ_sub_one_add_discreteBesselJ_add_one`,
  `Complex.discreteBesselJ_sub_one_add_discreteBesselJ_add_one`,
  `Complex.discreteBesselJ_two_mul_sub_discreteBesselJ_two_mul_add_four`,
  `Real.mul_discreteBesselJ_sub_one_add_discreteBesselJ_add_one`,
  `Real.discreteBesselJ_sub_one_add_discreteBesselJ_add_one`,
  `Real.discreteBesselJ_two_mul_sub_discreteBesselJ_two_mul_add_four`: contiguous order recurrence
  and four-step difference reduction for $J_m^c$.
* `Complex.discreteBesselJ_two_mul_eq_sum_discreteBesselI_one`,
  `Real.discreteBesselJ_two_mul_eq_sum_discreteBesselI_one`: discrete $I \leftrightarrow J$
  connection identity.

## References

* Amar Bašić, Lejla Smajlović, Zenan Šabanac, *Discrete Space-Time Wave Kernels on Regular
  Trees*, arXiv:2606.27083 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory

/-! ### Part 1: Fourier Moments of Powers of Cosine and Sine -/

namespace Complex

private lemma two_pi_ne_zero_complex : (2 * Real.pi : ℂ) ≠ 0 :=
  mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)

/-- Exact Fourier moment of `(Real.cos u : ℂ) ^ j` against `exp (I * n * u)` on `[-π, π]`. -/
theorem integral_ofReal_cos_pow_mul_exp (j n : ℕ) :
    (2 * Real.pi : ℂ)⁻¹ *
        (∫ u in (-Real.pi)..Real.pi,
          (Real.cos u : ℂ) ^ j * Complex.exp (Complex.I * (n : ℂ) * u)) =
      if n ≤ j ∧ Even (j - n) then
        (1 / 2 : ℂ) ^ j * (j.choose ((j - n) / 2) : ℂ)
      else 0 := by
  have hexp_eq : ∀ u : ℝ,
      Complex.exp (Complex.I * (n : ℂ) * u) = Complex.exp (((n : ℤ) : ℂ) * u * Complex.I) := by
    intro u
    congr 1
    push_cast
    ring
  simp_rw [hexp_eq, TauCeti.integral_cos_pow_mul_cexp j (n : ℤ)]
  by_cases h : n ≤ j ∧ Even (j - n)
  · rw [ite_eq_left h]
    rcases h with ⟨hnj, k, hk⟩
    have hm_mem : (j - n) / 2 ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single ((j - n) / 2)]
    · have hzero : 2 * (((j - n) / 2 : ℕ) : ℤ) - (j : ℤ) + (n : ℤ) = 0 := by omega
      rw [ite_eq_left hzero]
      have hpi := two_pi_ne_zero_complex
      field_simp [hpi]
    · intro m _ hm_ne
      have hne : 2 * (m : ℤ) - (j : ℤ) + (n : ℤ) ≠ 0 := by omega
      rw [ite_eq_right hne, mul_zero]
    · intro hnot
      exact absurd hm_mem hnot
  · rw [ite_eq_right h]
    have hsum :
        (∑ m ∈ Finset.range (j + 1),
          (1 / 2 : ℂ) ^ j * (j.choose m : ℂ) *
            if 2 * (m : ℤ) - (j : ℤ) + (n : ℤ) = 0 then 2 * (Real.pi : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hne : 2 * (m : ℤ) - (j : ℤ) + (n : ℤ) ≠ 0 := by
        intro h0
        exact h ⟨by omega, m, by omega⟩
      rw [ite_eq_right hne, mul_zero]
    rw [hsum, mul_zero]

/-- Exact Fourier moment of `(Complex.cos u) ^ j` against `exp (I * n * u)` on `[-π, π]`. -/
theorem integral_cos_pow_mul_exp (j n : ℕ) :
    (2 * Real.pi : ℂ)⁻¹ *
        (∫ u in (-Real.pi)..Real.pi,
          (Complex.cos u) ^ j * Complex.exp (Complex.I * (n : ℂ) * u)) =
      if n ≤ j ∧ Even (j - n) then
        (1 / 2 : ℂ) ^ j * (j.choose ((j - n) / 2) : ℂ)
      else 0 := by
  simp_rw [← ofReal_cos]
  exact integral_ofReal_cos_pow_mul_exp j n

private lemma sin_pow_mul_exp_eq_sum (j n : ℕ) (u : ℝ) :
    (Complex.sin u) ^ j * Complex.exp (Complex.I * (n : ℂ) * u) =
      ∑ m ∈ Finset.range (j + 1),
        ((-1 : ℂ) ^ m / (2 * Complex.I) ^ j * (j.choose m : ℂ)) *
          Complex.exp (((j + n - 2 * m : ℤ) : ℂ) * u * Complex.I) := by
  have hsin : Complex.sin u = (-Complex.exp (-(u * Complex.I)) + Complex.exp (u * Complex.I)) /
      (2 * Complex.I) := by
    rw [Complex.sin, eq_div_iff (mul_ne_zero two_ne_zero I_ne_zero)]
    ring_nf
    rw [I_sq]
    ring
  rw [hsin, div_pow, div_mul_eq_mul_div, add_pow, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmj : m ≤ j := Finset.mem_range_succ_iff.mp hm
  have hneg_pow : (-Complex.exp (-(u * Complex.I))) ^ m =
      (-1 : ℂ) ^ m * Complex.exp (-(u * Complex.I)) ^ m := by
    rw [show -Complex.exp (-(u * Complex.I)) = (-1 : ℂ) * Complex.exp (-(u * Complex.I)) by ring,
      mul_pow]
  rw [hneg_pow, ← exp_natCast_mul, ← exp_natCast_mul]
  have hexp :
      Complex.exp ((m : ℂ) * -(u * Complex.I)) * Complex.exp (((j - m : ℕ) : ℂ) * (u * Complex.I)) *
          Complex.exp (Complex.I * (n : ℂ) * u) =
        Complex.exp (((j + n - 2 * m : ℤ) : ℂ) * u * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast [hmj]
    ring
  calc
    (-1 : ℂ) ^ m * Complex.exp ((m : ℂ) * -(u * Complex.I)) *
        Complex.exp (((j - m : ℕ) : ℂ) * (u * Complex.I)) * (j.choose m : ℂ) *
        Complex.exp (Complex.I * (n : ℂ) * u) / (2 * Complex.I) ^ j =
      ((-1 : ℂ) ^ m / (2 * Complex.I) ^ j * (j.choose m : ℂ)) *
        (Complex.exp ((m : ℂ) * -(u * Complex.I)) *
          Complex.exp (((j - m : ℕ) : ℂ) * (u * Complex.I)) *
          Complex.exp (Complex.I * (n : ℂ) * u)) := by ring
    _ = ((-1 : ℂ) ^ m / (2 * Complex.I) ^ j * (j.choose m : ℂ)) *
        Complex.exp (((j + n - 2 * m : ℤ) : ℂ) * u * Complex.I) := by rw [hexp]

/-- Exact Fourier moment of `(Complex.sin u) ^ j` against `exp (I * n * u)` on `[-π, π]`. -/
theorem integral_sin_pow_mul_exp (j n : ℕ) :
    (2 * Real.pi : ℂ)⁻¹ *
        (∫ u in (-Real.pi)..Real.pi,
          (Complex.sin u) ^ j * Complex.exp (Complex.I * (n : ℂ) * u)) =
      if n ≤ j ∧ Even (j - n) then
        (-1 : ℂ) ^ ((j + n) / 2) / (2 * Complex.I) ^ j * (j.choose ((j - n) / 2) : ℂ)
      else 0 := by
  simp_rw [sin_pow_mul_exp_eq_sum j n]
  rw [intervalIntegral.integral_finsetSum fun m _ ↦
    (by fun_prop : Continuous fun u : ℝ ↦
      ((-1 : ℂ) ^ m / (2 * Complex.I) ^ j * (j.choose m : ℂ)) *
        Complex.exp (((j + n - 2 * m : ℤ) : ℂ) * u * Complex.I)).intervalIntegrable _ _]
  have hterm : ∀ m ∈ Finset.range (j + 1),
      (∫ u in (-Real.pi)..Real.pi,
        ((-1 : ℂ) ^ m / (2 * Complex.I) ^ j * (j.choose m : ℂ)) *
          Complex.exp (((j + n - 2 * m : ℤ) : ℂ) * u * Complex.I)) =
      ((-1 : ℂ) ^ m / (2 * Complex.I) ^ j * (j.choose m : ℂ)) *
        if (j : ℤ) + (n : ℤ) - 2 * (m : ℤ) = 0 then 2 * (Real.pi : ℂ) else 0 := by
    intro m _
    rw [intervalIntegral.integral_const_mul, TauCeti.integral_cexp_intCast_mul_mul_I]
  rw [Finset.sum_congr rfl hterm]
  by_cases h : n ≤ j ∧ Even (j - n)
  · rw [ite_eq_left h]
    rcases h with ⟨hnj, k, hk⟩
    have hm_le : (j + n) / 2 ≤ j := by omega
    have hm_mem : (j + n) / 2 ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single ((j + n) / 2)]
    · have hzero : (j : ℤ) + (n : ℤ) - 2 * (((j + n) / 2 : ℕ) : ℤ) = 0 := by omega
      have hsymm : j.choose ((j + n) / 2) = j.choose ((j - n) / 2) := by
        rw [← Nat.choose_symm hm_le]
        congr 1
        omega
      rw [ite_eq_left hzero, hsymm]
      have hpi := two_pi_ne_zero_complex
      field_simp [hpi]
    · intro m _ hm_ne
      have hne : (j : ℤ) + (n : ℤ) - 2 * (m : ℤ) ≠ 0 := by omega
      rw [ite_eq_right hne, mul_zero]
    · intro hnot
      exact absurd hm_mem hnot
  · rw [ite_eq_right h]
    have hsum :
        (∑ m ∈ Finset.range (j + 1),
          ((-1 : ℂ) ^ m / (2 * Complex.I) ^ j * (j.choose m : ℂ)) *
            if (j : ℤ) + (n : ℤ) - 2 * (m : ℤ) = 0 then 2 * (Real.pi : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmj : m ≤ j := Finset.mem_range_succ_iff.mp hm
      have hne : (j : ℤ) + (n : ℤ) - 2 * (m : ℤ) ≠ 0 := by
        intro h0
        exact h ⟨by omega, j - m, by omega⟩
      rw [ite_eq_right hne, mul_zero]
    rw [hsum, mul_zero]

/-- Exact Fourier moment of `(Real.sin u : ℂ) ^ j` against `exp (I * n * u)` on `[-π, π]`. -/
theorem integral_ofReal_sin_pow_mul_exp (j n : ℕ) :
    (2 * Real.pi : ℂ)⁻¹ *
        (∫ u in (-Real.pi)..Real.pi,
          (Real.sin u : ℂ) ^ j * Complex.exp (Complex.I * (n : ℂ) * u)) =
      if n ≤ j ∧ Even (j - n) then
        (-1 : ℂ) ^ ((j + n) / 2) / (2 * Complex.I) ^ j * (j.choose ((j - n) / 2) : ℂ)
      else 0 := by
  simp_rw [ofReal_sin]
  exact integral_sin_pow_mul_exp j n

end Complex

namespace Real

/-- Quarter-period even cosine-power Fourier integral identified with `Real.discreteBesselI 1 n k`:
$\frac{2^{k+1}}{\pi}\int_0^{\pi/2} \cos^{2k}(x)\cos(2nx)\,\mathrm{d}x = I_n^1(k)$. -/
theorem integral_cos_even_pow_mul_cos_eq_discreteBesselI (k n : ℕ) :
    (2 ^ (k + 1) / Real.pi) *
        (∫ x in (0 : ℝ)..(Real.pi / 2), (Real.cos x) ^ (2 * k) * Real.cos (2 * (n : ℝ) * x)) =
      Real.discreteBesselI 1 n k := by
  let g : ℝ → ℝ := fun x ↦ (Real.cos x) ^ (2 * k) * Real.cos (2 * (n : ℝ) * x)
  have hg_cont : Continuous g := by fun_prop
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b :=
    fun a b ↦ hg_cont.intervalIntegrable a b
  have hg_even : ∀ x : ℝ, g (-x) = g x := by
    intro x
    simp only [g, Real.cos_neg, mul_neg]
  have hg_pi : ∀ x : ℝ, g (Real.pi - x) = g x := by
    intro x
    have hc1 : (Real.cos (Real.pi - x)) ^ (2 * k) = (Real.cos x) ^ (2 * k) := by
      rw [Real.cos_pi_sub, pow_mul, neg_sq, ← pow_mul]
    have hc2 : Real.cos (2 * (n : ℝ) * (Real.pi - x)) = Real.cos (2 * (n : ℝ) * x) := by
      have hper := (Real.cos_periodic.nat_mul n) (-(2 * (n : ℝ) * x))
      rw [Real.cos_neg] at hper
      convert hper using 2
      ring
    simp only [g, hc1, hc2]
  have hquarter : (∫ x in (-Real.pi)..Real.pi, g x) = 4 * ∫ x in (0 : ℝ)..(Real.pi / 2), g x := by
    have h1 : (∫ x in (-Real.pi)..0, g x) = ∫ x in (0 : ℝ)..Real.pi, g x := by
      have hneg := intervalIntegral.integral_comp_neg g (a := 0) (b := Real.pi)
      simp only [neg_zero, hg_even] at hneg
      exact hneg.symm
    have h2 : (∫ x in (Real.pi / 2)..Real.pi, g x) = ∫ x in (0 : ℝ)..(Real.pi / 2), g x := by
      have hsub := intervalIntegral.integral_comp_sub_left g Real.pi (a := 0) (b := Real.pi / 2)
      rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, sub_zero] at hsub
      simp only [hg_pi] at hsub
      exact hsub.symm
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg_int (-Real.pi) 0) (hg_int 0 Real.pi),
      h1,
      ← intervalIntegral.integral_add_adjacent_intervals (hg_int 0 (Real.pi / 2))
        (hg_int (Real.pi / 2) Real.pi),
      h2]
    ring
  have hC := congrArg Complex.re (Complex.integral_ofReal_cos_pow_mul_exp (2 * k) (2 * n))
  let F : ℝ → ℂ := fun u ↦
    (Real.cos u : ℂ) ^ (2 * k) * Complex.exp (Complex.I * ((2 * n : ℕ) : ℂ) * u)
  have hF_int : IntervalIntegrable F volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous F).intervalIntegrable _ _
  have hF_re : ∀ u : ℝ, (F u).re = g u := by
    intro u
    have hexp : Complex.I * ((2 * n : ℕ) : ℂ) * u = ((2 * (n : ℝ) * u : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    dsimp only [F, g]
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, hexp, Complex.exp_ofReal_mul_I_re]
  have hre_lhs :
      ((2 * Real.pi : ℂ)⁻¹ * ∫ u in (-Real.pi)..Real.pi, F u).re =
        (2 * Real.pi)⁻¹ * ∫ u in (-Real.pi)..Real.pi, g u := by
    have h2pi : (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    have hre_int : (∫ u in (-Real.pi)..Real.pi, F u).re = ∫ u in (-Real.pi)..Real.pi, (F u).re :=
      (Complex.reCLM.intervalIntegral_comp_comm hF_int).symm
    rw [h2pi, Complex.re_ofReal_mul, hre_int]
    exact congrArg ((2 * Real.pi)⁻¹ * ·) (intervalIntegral.integral_congr fun u _ ↦ hF_re u)
  change ((2 * Real.pi : ℂ)⁻¹ * ∫ u in (-Real.pi)..Real.pi, F u).re = _ at hC
  rw [hre_lhs, hquarter] at hC
  rw [discreteBesselI_one]
  by_cases hnk : n ≤ k
  · have hcond : 2 * n ≤ 2 * k ∧ Even (2 * k - 2 * n) := ⟨by omega, k - n, by omega⟩
    rw [ite_eq_left hcond] at hC
    rw [ite_eq_left hnk]
    rw [show (2 * k - 2 * n) / 2 = k - n by omega] at hC
    have hre_rhs :
        ((1 / 2 : ℂ) ^ (2 * k) * (((2 * k).choose (k - n) : ℕ) : ℂ)).re =
          (1 / 2 : ℝ) ^ (2 * k) * ((2 * k).choose (k - n) : ℝ) := by
      have hcast :
          (1 / 2 : ℂ) ^ (2 * k) * (((2 * k).choose (k - n) : ℕ) : ℂ) =
            (((1 / 2 : ℝ) ^ (2 * k) * ((2 * k).choose (k - n) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.ofReal_re]
    rw [hre_rhs] at hC
    have hmul := congrArg (fun y : ℝ ↦ (2 : ℝ) ^ k * y) hC
    have hpow : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (2 * k) = (1 / 2 : ℝ) ^ k := by
      rw [pow_mul, show (1 / 2 : ℝ) ^ 2 = (1 / 2 : ℝ) * (1 / 2 : ℝ) by ring, mul_pow, ← mul_assoc,
        ← mul_pow]
      norm_num
    calc
      (2 ^ (k + 1) / Real.pi) * ∫ x in (0 : ℝ)..(Real.pi / 2), g x =
        (2 : ℝ) ^ k * ((2 * Real.pi)⁻¹ * (4 * ∫ x in (0 : ℝ)..(Real.pi / 2), g x)) := by
          field_simp [Real.pi_ne_zero]
          ring
      _ = (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ (2 * k) * ((2 * k).choose (k - n) : ℝ)) := hmul
      _ = ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (2 * k)) * ((2 * k).choose (k - n) : ℝ) := by ring
      _ = (1 / 2 : ℝ) ^ k * ((2 * k).choose (k - n) : ℝ) := by rw [hpow]
  · have hcond : ¬(2 * n ≤ 2 * k ∧ Even (2 * k - 2 * n)) := fun hc ↦ hnk (by omega)
    rw [ite_eq_right hcond, Complex.zero_re] at hC
    rw [ite_eq_right hnk]
    have hpi : (2 * Real.pi)⁻¹ * 4 ≠ 0 := by positivity
    have hint0 : (∫ x in (0 : ℝ)..(Real.pi / 2), g x) = 0 := by
      have h0 : ((2 * Real.pi)⁻¹ * 4) * ∫ x in (0 : ℝ)..(Real.pi / 2), g x = 0 := by
        linarith
      exact (mul_eq_zero.mp h0).resolve_left hpi
    change (2 ^ (k + 1) / Real.pi) * (∫ x in (0 : ℝ)..(Real.pi / 2), g x) = 0
    rw [hint0, mul_zero]

/-- Quarter-period even cosine-power Fourier integral in binomial form:
$\frac{2^{k+1}}{\pi}\int_0^{\pi/2} \cos^{2k}(x)\cos(2nx)\,\mathrm{d}x =
2^{-k} \binom{2k}{k-n}$ for $n \le k$, and $0$ for $k < n$. -/
theorem integral_cos_even_pow_mul_cos (k n : ℕ) :
    (2 ^ (k + 1) / Real.pi) *
        (∫ x in (0 : ℝ)..(Real.pi / 2), (Real.cos x) ^ (2 * k) * Real.cos (2 * (n : ℝ) * x)) =
      (2 : ℝ) ^ (-(k : ℤ)) * if n ≤ k then ((2 * k).choose (k - n) : ℝ) else 0 := by
  rw [integral_cos_even_pow_mul_cos_eq_discreteBesselI, discreteBesselI_one]
  have hzpow : (2 : ℝ) ^ (-(k : ℤ)) = (1 / 2 : ℝ) ^ k := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, one_div]
  rw [hzpow]
  split_ifs <;> ring

end Real

/-! ### Part 2: Discrete Hansen–Bessel Integral Representations -/

namespace Complex

private lemma sum_ite_even_sub (n k : ℕ) (f : ℕ → ℂ) :
    (∑ j ∈ Finset.range (k + 1), if n ≤ j ∧ Even (j - n) then f j else 0) =
      if n ≤ k then ∑ ℓ ∈ Finset.range ((k - n) / 2 + 1), f (n + 2 * ℓ) else 0 := by
  split_ifs with hnk
  · rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij' (fun ℓ _ ↦ n + 2 * ℓ) (fun j _ ↦ (j - n) / 2) ?_ ?_ ?_ ?_ ?_
    · intro ℓ hℓ
      simp only [Finset.mem_range] at hℓ
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, ℓ, by omega⟩⟩
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hj_range, hnj, m, hm⟩
      simp only [Finset.mem_range] at hj_range ⊢
      omega
    · intro _ _; omega
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨_, hnj, m, hm⟩
      omega
    · intro _ _; rfl
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j ≤ k := Finset.mem_range_succ_iff.mp hj
    exact ite_eq_right fun hc ↦ hnk (hc.1.trans hjk)

/-- Discrete Hansen–Bessel integral representation of `Complex.discreteBesselI`:
$\frac{1}{2\pi}\int_{-\pi}^{\pi} (1 + \alpha\cos u)^k e^{inu}\,\mathrm{d}u = I_n^\alpha(k)$. -/
theorem discreteBesselI_eq_integral (α : ℂ) (n k : ℕ) :
    (2 * Real.pi : ℂ)⁻¹ *
        (∫ u in (-Real.pi)..Real.pi,
          (1 + α * Real.cos u) ^ k * Complex.exp (Complex.I * (n : ℂ) * u)) =
      Complex.discreteBesselI α n k := by
  have hexpand : ∀ u : ℝ,
      (1 + α * (Real.cos u : ℂ)) ^ k * Complex.exp (Complex.I * (n : ℂ) * u) =
        ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℂ) * α ^ j) *
            ((Real.cos u : ℂ) ^ j * Complex.exp (Complex.I * (n : ℂ) * u)) := by
    intro u
    rw [add_comm 1, add_pow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [one_pow, mul_one, mul_pow]; ring
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum fun j _ ↦
    (by fun_prop : Continuous fun u : ℝ ↦
      ((k.choose j : ℂ) * α ^ j) *
        ((Real.cos u : ℂ) ^ j * Complex.exp (Complex.I * (n : ℂ) * u))).intervalIntegrable _ _,
    Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      (2 * Real.pi : ℂ)⁻¹ *
          (∫ u in (-Real.pi)..Real.pi,
            ((k.choose j : ℂ) * α ^ j) *
              ((Real.cos u : ℂ) ^ j * Complex.exp (Complex.I * (n : ℂ) * u))) =
        if n ≤ j ∧ Even (j - n) then
          (k.choose j : ℂ) * α ^ j * ((1 / 2 : ℂ) ^ j * (j.choose ((j - n) / 2) : ℂ))
        else 0 := by
    intro j _
    rw [intervalIntegral.integral_const_mul, ← mul_assoc,
      mul_comm (2 * Real.pi : ℂ)⁻¹ ((k.choose j : ℂ) * α ^ j), mul_assoc,
      integral_ofReal_cos_pow_mul_exp, mul_ite, mul_zero]
  rw [Finset.sum_congr rfl hterm, sum_ite_even_sub]
  split_ifs with hnk
  · rw [discreteBesselI_eq_sum_choose α hnk]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [show (n + 2 * ℓ - n) / 2 = ℓ by omega, show 2 * ℓ + n = n + 2 * ℓ by omega,
      div_eq_mul_inv, mul_pow]
    ring
  · exact (discreteBesselI_of_lt α (Nat.lt_of_not_ge hnk)).symm

/-- Discrete Hansen–Bessel integral representation of `Complex.discreteBesselI` written with
`Complex.cos u`. -/
theorem discreteBesselI_eq_integral_ccos (α : ℂ) (n k : ℕ) :
    (2 * Real.pi : ℂ)⁻¹ *
        (∫ u in (-Real.pi)..Real.pi,
          (1 + α * Complex.cos u) ^ k * Complex.exp (Complex.I * (n : ℂ) * u)) =
      Complex.discreteBesselI α n k := by
  simp_rw [← ofReal_cos]
  exact discreteBesselI_eq_integral α n k

/-- Discrete Hansen–Bessel integral representation of `Complex.discreteBesselJ`:
$\frac{1}{2\pi}\int_{-\pi}^{\pi} (1 - i\alpha\sin u)^k e^{inu}\,\mathrm{d}u = J_n^\alpha(k)$. -/
theorem discreteBesselJ_eq_integral (α : ℂ) (n k : ℕ) :
    (2 * Real.pi : ℂ)⁻¹ *
        (∫ u in (-Real.pi)..Real.pi,
          (1 - Complex.I * α * Real.sin u) ^ k * Complex.exp (Complex.I * (n : ℂ) * u)) =
      Complex.discreteBesselJ α n k := by
  have hexpand : ∀ u : ℝ,
      (1 - Complex.I * α * (Real.sin u : ℂ)) ^ k * Complex.exp (Complex.I * (n : ℂ) * u) =
        ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℂ) * (-Complex.I * α) ^ j) *
            ((Real.sin u : ℂ) ^ j * Complex.exp (Complex.I * (n : ℂ) * u)) := by
    intro u
    rw [show 1 - Complex.I * α * (Real.sin u : ℂ) = (-Complex.I * α) * (Real.sin u : ℂ) + 1 by ring,
      add_pow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [one_pow, mul_one, mul_pow]; ring
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum fun j _ ↦
    (by fun_prop : Continuous fun u : ℝ ↦
      ((k.choose j : ℂ) * (-Complex.I * α) ^ j) *
        ((Real.sin u : ℂ) ^ j * Complex.exp (Complex.I * (n : ℂ) * u))).intervalIntegrable _ _,
    Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      (2 * Real.pi : ℂ)⁻¹ *
          (∫ u in (-Real.pi)..Real.pi,
            ((k.choose j : ℂ) * (-Complex.I * α) ^ j) *
              ((Real.sin u : ℂ) ^ j * Complex.exp (Complex.I * (n : ℂ) * u))) =
        if n ≤ j ∧ Even (j - n) then
          (k.choose j : ℂ) * (-Complex.I * α) ^ j *
            ((-1 : ℂ) ^ ((j + n) / 2) / (2 * Complex.I) ^ j * (j.choose ((j - n) / 2) : ℂ))
        else 0 := by
    intro j _
    rw [intervalIntegral.integral_const_mul, ← mul_assoc,
      mul_comm (2 * Real.pi : ℂ)⁻¹ ((k.choose j : ℂ) * (-Complex.I * α) ^ j), mul_assoc,
      integral_ofReal_sin_pow_mul_exp, mul_ite, mul_zero]
  rw [Finset.sum_congr rfl hterm, sum_ite_even_sub]
  split_ifs with hnk
  · rw [discreteBesselJ_eq_sum_choose α hnk]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [show (n + 2 * ℓ - n) / 2 = ℓ by omega,
      show (n + 2 * ℓ + n) / 2 = n + ℓ by omega,
      show 2 * ℓ + n = n + 2 * ℓ by omega]
    have hdiv :
        (-Complex.I * α) ^ (n + 2 * ℓ) *
            ((-1 : ℂ) ^ (n + ℓ) / (2 * Complex.I) ^ (n + 2 * ℓ)) =
          (-1 : ℂ) ^ ℓ * (α / 2) ^ (n + 2 * ℓ) := by
      have hcomm :
          (-Complex.I * α) ^ (n + 2 * ℓ) *
              ((-1 : ℂ) ^ (n + ℓ) / (2 * Complex.I) ^ (n + 2 * ℓ)) =
            ((-Complex.I * α) ^ (n + 2 * ℓ) / (2 * Complex.I) ^ (n + 2 * ℓ)) *
              (-1 : ℂ) ^ (n + ℓ) := by ring
      rw [hcomm, ← div_pow,
        show -Complex.I * α / (2 * Complex.I) = (-1 : ℂ) * (α / 2) by field_simp [I_ne_zero],
        mul_pow]
      calc
        ((-1 : ℂ) ^ (n + 2 * ℓ) * (α / 2) ^ (n + 2 * ℓ)) * (-1 : ℂ) ^ (n + ℓ) =
          ((-1 : ℂ) ^ (n + 2 * ℓ) * (-1 : ℂ) ^ (n + ℓ)) * (α / 2) ^ (n + 2 * ℓ) := by ring
        _ = (-1 : ℂ) ^ (2 * (n + ℓ) + ℓ) * (α / 2) ^ (n + 2 * ℓ) := by
          rw [← pow_add, show n + 2 * ℓ + (n + ℓ) = 2 * (n + ℓ) + ℓ by omega]
        _ = (-1 : ℂ) ^ ℓ * (α / 2) ^ (n + 2 * ℓ) := by
          rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    linear_combination (k.choose (n + 2 * ℓ) : ℂ) * ((n + 2 * ℓ).choose ℓ : ℂ) * hdiv
  · exact (discreteBesselJ_of_lt α (Nat.lt_of_not_ge hnk)).symm

/-- Discrete Hansen–Bessel integral representation of `Complex.discreteBesselJ` written with
`Complex.sin u`. -/
theorem discreteBesselJ_eq_integral_csin (α : ℂ) (n k : ℕ) :
    (2 * Real.pi : ℂ)⁻¹ *
        (∫ u in (-Real.pi)..Real.pi,
          (1 - Complex.I * α * Complex.sin u) ^ k * Complex.exp (Complex.I * (n : ℂ) * u)) =
      Complex.discreteBesselJ α n k := by
  simp_rw [← ofReal_sin]
  exact discreteBesselJ_eq_integral α n k

/-- Real-parameter complex integral identity for `Real.discreteBesselI`. -/
theorem ofReal_discreteBesselI_eq_integral (α : ℝ) (n k : ℕ) :
    ((Real.discreteBesselI α n k : ℝ) : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ u in (-Real.pi)..Real.pi,
          (1 + (α : ℂ) * Real.cos u) ^ k * Complex.exp (Complex.I * (n : ℂ) * u) := by
  rw [ofReal_discreteBesselI, ← discreteBesselI_eq_integral]

/-- Real-parameter complex integral identity for `Real.discreteBesselJ`. -/
theorem ofReal_discreteBesselJ_eq_integral (α : ℝ) (n k : ℕ) :
    ((Real.discreteBesselJ α n k : ℝ) : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ u in (-Real.pi)..Real.pi,
          (1 - Complex.I * (α : ℂ) * Real.sin u) ^ k * Complex.exp (Complex.I * (n : ℂ) * u) := by
  rw [ofReal_discreteBesselJ, ← discreteBesselJ_eq_integral]

/-- Global exponential envelope bound `‖discreteBesselI α n k‖ ≤ (1 + ‖α‖) ^ k`. -/
theorem norm_discreteBesselI_le (α : ℂ) (n k : ℕ) :
    ‖discreteBesselI α n k‖ ≤ (1 + ‖α‖) ^ k := by
  rw [← discreteBesselI_eq_integral, norm_mul, norm_inv,
    show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, norm_real,
        Real.norm_of_nonneg (by positivity)]]
  have hbound :
      ‖∫ u in (-Real.pi)..Real.pi,
        (1 + α * Real.cos u) ^ k * Complex.exp (Complex.I * (n : ℂ) * u)‖ ≤
      (1 + ‖α‖) ^ k * |Real.pi - (-Real.pi)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ ?_
    have hexp : ‖Complex.exp (Complex.I * (n : ℂ) * u)‖ = 1 := by
      rw [show Complex.I * (n : ℂ) * u = (((n : ℝ) * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
        norm_exp_ofReal_mul_I]
    rw [norm_mul, hexp, mul_one, norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ k
    calc
      ‖1 + α * (Real.cos u : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖α * (Real.cos u : ℂ)‖ := norm_add_le _ _
      _ = 1 + ‖α‖ * |Real.cos u| := by rw [norm_one, norm_mul, norm_real, Real.norm_eq_abs]
      _ ≤ 1 + ‖α‖ * 1 := by gcongr; exact Real.abs_cos_le_one u
      _ = 1 + ‖α‖ := by ring
  have habs : |Real.pi - (-Real.pi)| = 2 * Real.pi := by
    rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
  rw [habs] at hbound
  calc
    (2 * Real.pi)⁻¹ *
        ‖∫ u in (-Real.pi)..Real.pi,
          (1 + α * Real.cos u) ^ k * Complex.exp (Complex.I * (n : ℂ) * u)‖ ≤
      (2 * Real.pi)⁻¹ * ((1 + ‖α‖) ^ k * (2 * Real.pi)) := by gcongr
    _ = (1 + ‖α‖) ^ k := by field_simp [Real.pi_ne_zero]

end Complex

namespace Real

/-- Real-part representation of `Real.discreteBesselI` from the complex Hansen–Bessel integral. -/
theorem discreteBesselI_eq_re_integral (α : ℝ) (n k : ℕ) :
    Real.discreteBesselI α n k =
      (2 * Real.pi)⁻¹ *
        (∫ u in (-Real.pi)..Real.pi,
          (1 + (α : ℂ) * Real.cos u) ^ k * Complex.exp (Complex.I * (n : ℂ) * u)).re := by
  have h := congrArg Complex.re (Complex.ofReal_discreteBesselI_eq_integral α n k)
  have h2pi : (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [Complex.ofReal_re, h2pi, Complex.re_ofReal_mul] at h
  exact h

/-- Real-part representation of `Real.discreteBesselJ` from the complex Hansen–Bessel integral. -/
theorem discreteBesselJ_eq_re_integral (α : ℝ) (n k : ℕ) :
    Real.discreteBesselJ α n k =
      (2 * Real.pi)⁻¹ *
        (∫ u in (-Real.pi)..Real.pi,
          (1 - Complex.I * (α : ℂ) * Real.sin u) ^ k *
            Complex.exp (Complex.I * (n : ℂ) * u)).re := by
  have h := congrArg Complex.re (Complex.ofReal_discreteBesselJ_eq_integral α n k)
  have h2pi : (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [Complex.ofReal_re, h2pi, Complex.re_ofReal_mul] at h
  exact h

/-- Real cosine-integral representation of `Real.discreteBesselI` on `[-π, π]`:
$\frac{1}{2\pi}\int_{-\pi}^{\pi} (1 + \alpha\cos u)^k \cos(nu)\,\mathrm{d}u = I_n^\alpha(k)$. -/
theorem discreteBesselI_eq_integral_cos (α : ℝ) (n k : ℕ) :
    (2 * Real.pi)⁻¹ *
        (∫ u in (-Real.pi)..Real.pi, (1 + α * Real.cos u) ^ k * Real.cos ((n : ℝ) * u)) =
      Real.discreteBesselI α n k := by
  rw [discreteBesselI_eq_re_integral]
  congr 1
  let F : ℝ → ℂ := fun u ↦
    (1 + (α : ℂ) * Real.cos u) ^ k * Complex.exp (Complex.I * (n : ℂ) * u)
  have hF_int : IntervalIntegrable F volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous F).intervalIntegrable _ _
  have hre_int : (∫ u in (-Real.pi)..Real.pi, F u).re = ∫ u in (-Real.pi)..Real.pi, (F u).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hF_int).symm
  rw [hre_int]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hcast : (1 + (α : ℂ) * Real.cos u) ^ k = (((1 + α * Real.cos u) ^ k : ℝ) : ℂ) := by
    push_cast; rfl
  have hexp : Complex.I * (n : ℂ) * u = (((n : ℝ) * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
  dsimp only [F]
  rw [hcast, Complex.re_ofReal_mul, hexp, Complex.exp_ofReal_mul_I_re]

/-- Half-period real cosine-integral representation of `Real.discreteBesselI` on `[0, π]`:
$\frac{1}{\pi}\int_{0}^{\pi} (1 + \alpha\cos u)^k \cos(nu)\,\mathrm{d}u = I_n^\alpha(k)$. -/
theorem discreteBesselI_eq_integral_cos_zero_pi (α : ℝ) (n k : ℕ) :
    (Real.pi)⁻¹ *
        (∫ u in (0 : ℝ)..Real.pi, (1 + α * Real.cos u) ^ k * Real.cos ((n : ℝ) * u)) =
      Real.discreteBesselI α n k := by
  rw [← discreteBesselI_eq_integral_cos]
  let g : ℝ → ℝ := fun u ↦ (1 + α * Real.cos u) ^ k * Real.cos ((n : ℝ) * u)
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b :=
    fun a b ↦ (by fun_prop : Continuous g).intervalIntegrable a b
  have hg_even : ∀ u : ℝ, g (-u) = g u := by
    intro u
    simp only [g, Real.cos_neg, mul_neg]
  have h1 : (∫ u in (-Real.pi)..0, g u) = ∫ u in (0 : ℝ)..Real.pi, g u := by
    have hneg := intervalIntegral.integral_comp_neg g (a := 0) (b := Real.pi)
    simp only [neg_zero, hg_even] at hneg
    exact hneg.symm
  change Real.pi⁻¹ * ∫ u in (0 : ℝ)..Real.pi, g u =
    (2 * Real.pi)⁻¹ * ∫ u in (-Real.pi)..Real.pi, g u
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg_int (-Real.pi) 0) (hg_int 0 Real.pi),
    h1]
  field_simp [Real.pi_ne_zero]
  ring

/-- Sharp global exponential bound `|Real.discreteBesselJ c n t| ≤ (√(1 + c^2)) ^ t`. -/
theorem abs_discreteBesselJ_le_sqrt_pow (c : ℝ) (n t : ℕ) :
    |Real.discreteBesselJ c n t| ≤ Real.sqrt (1 + c ^ 2) ^ t := by
  have hnorm : |Real.discreteBesselJ c n t| = ‖Complex.discreteBesselJ (c : ℂ) n t‖ := by
    rw [← Complex.ofReal_discreteBesselJ, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, ← Complex.discreteBesselJ_eq_integral, norm_mul, norm_inv,
    show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]]
  have hbound :
      ‖∫ u in (-Real.pi)..Real.pi,
        (1 - Complex.I * (c : ℂ) * Real.sin u) ^ t * Complex.exp (Complex.I * (n : ℂ) * u)‖ ≤
      Real.sqrt (1 + c ^ 2) ^ t * |Real.pi - (-Real.pi)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ ?_
    have hexp : ‖Complex.exp (Complex.I * (n : ℂ) * u)‖ = 1 := by
      rw [show Complex.I * (n : ℂ) * u = (((n : ℝ) * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hexp, mul_one, norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ t
    have hnorm_sq : ‖1 - Complex.I * (c : ℂ) * Real.sin u‖ =
        Real.sqrt (1 + (c * Real.sin u) ^ 2) := by
      have hz_re : (1 - Complex.I * (c : ℂ) * (Real.sin u : ℂ)).re = 1 := by
        simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      have hz_im : (1 - Complex.I * (c : ℂ) * (Real.sin u : ℂ)).im = -(c * Real.sin u) := by
        simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [Complex.norm_def, Complex.normSq_apply, hz_re, hz_im]
      ring_nf
    rw [hnorm_sq]
    refine Real.sqrt_le_sqrt ?_
    have hsin : (Real.sin u) ^ 2 ≤ 1 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one u) 2
    nlinarith [sq_nonneg c]
  have habs : |Real.pi - (-Real.pi)| = 2 * Real.pi := by
    rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
  rw [habs] at hbound
  calc
    (2 * Real.pi)⁻¹ *
        ‖∫ u in (-Real.pi)..Real.pi,
          (1 - Complex.I * (c : ℂ) * Real.sin u) ^ t * Complex.exp (Complex.I * (n : ℂ) * u)‖ ≤
      (2 * Real.pi)⁻¹ * (Real.sqrt (1 + c ^ 2) ^ t * (2 * Real.pi)) := by gcongr
    _ = Real.sqrt (1 + c ^ 2) ^ t := by field_simp [Real.pi_ne_zero]

end Real

/-! ### Part 3: Time-Step Recurrences, Contiguous Recurrence, and $I \leftrightarrow J$ Identity -/

namespace Complex

private lemma ofReal_cos_mul_exp_nat_sub_add {m : ℕ} (hm : 1 ≤ m) (u : ℝ) :
    (Real.cos u : ℂ) * Complex.exp (Complex.I * (m : ℂ) * u) =
      (1 / 2 : ℂ) *
        (Complex.exp (Complex.I * ((m - 1 : ℕ) : ℂ) * u) +
          Complex.exp (Complex.I * ((m + 1 : ℕ) : ℂ) * u)) := by
  have hcos :
      (Real.cos u : ℂ) =
        (Complex.exp (u * Complex.I) + Complex.exp (-(u : ℂ) * Complex.I)) / 2 := by
    rw [ofReal_cos, Complex.cos]
  have hexp_sub :
      Complex.exp (-(u : ℂ) * Complex.I) * Complex.exp (Complex.I * (m : ℂ) * u) =
        Complex.exp (Complex.I * ((m - 1 : ℕ) : ℂ) * u) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast [hm]
    ring
  have hexp_add :
      Complex.exp (u * Complex.I) * Complex.exp (Complex.I * (m : ℂ) * u) =
        Complex.exp (Complex.I * ((m + 1 : ℕ) : ℂ) * u) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hcos, ← hexp_sub, ← hexp_add]
  ring

/-- Forward time-step recurrence for `Complex.discreteBesselI` at order `0`:
$I_0^c(k + 1) = I_0^c(k) + c\,I_1^c(k)$. -/
theorem discreteBesselI_succ_zero (c : ℂ) (k : ℕ) :
    discreteBesselI c 0 (k + 1) = discreteBesselI c 0 k + c * discreteBesselI c 1 k := by
  simp only [← discreteBesselI_eq_integral]
  let g : ℝ → ℂ := fun u ↦ (1 + c * Real.cos u) ^ k
  let fpos : ℝ → ℂ := fun u ↦ (1 + c * Real.cos u) ^ k * Complex.exp (Complex.I * (1 : ℂ) * u)
  let fneg : ℝ → ℂ :=
    fun u ↦ (1 + c * Real.cos u) ^ k * Complex.exp (Complex.I * (1 : ℂ) * (-u : ℝ))
  have hg_int : IntervalIntegrable g volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous g).intervalIntegrable _ _
  have hfpos_int : IntervalIntegrable fpos volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous fpos).intervalIntegrable _ _
  have hfneg_int : IntervalIntegrable fneg volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous fneg).intervalIntegrable _ _
  have hpt : ∀ u : ℝ,
      (1 + c * (Real.cos u : ℂ)) ^ (k + 1) * Complex.exp (Complex.I * ((0 : ℕ) : ℂ) * u) =
        g u + (c / 2) * (fpos u + fneg u) := by
    intro u
    have hcos : (Real.cos u : ℂ) =
        (Complex.exp (u * Complex.I) + Complex.exp (-(u : ℂ) * Complex.I)) / 2 := by
      rw [ofReal_cos, Complex.cos]
    simp only [g, fpos, fneg, Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      pow_succ]
    rw [hcos, show Complex.I * (u : ℂ) = (u : ℂ) * Complex.I by ring,
      show Complex.I * ((-u : ℝ) : ℂ) = -(u : ℂ) * Complex.I by push_cast; ring]
    ring
  have hsymm : (∫ u in (-Real.pi)..Real.pi, fneg u) = ∫ u in (-Real.pi)..Real.pi, fpos u := by
    have hneg := intervalIntegral.integral_comp_neg fpos (a := -Real.pi) (b := Real.pi)
    rw [neg_neg] at hneg
    exact (intervalIntegral.integral_congr fun u _ ↦ by simp [fpos, fneg]).trans hneg
  simp_rw [hpt]
  rw [intervalIntegral.integral_add hg_int ((hfpos_int.add hfneg_int).const_mul (c / 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add hfpos_int hfneg_int, hsymm]
  simp only [g, fpos, Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, Nat.cast_one]
  ring

/-- Forward time-step recurrence for `Complex.discreteBesselI` at positive order `1 ≤ n`:
$I_n^c(k + 1) = I_n^c(k) + \frac{c}{2}\bigl(I_{n-1}^c(k) + I_{n+1}^c(k)\bigr)$. -/
theorem discreteBesselI_succ_of_pos (c : ℂ) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    discreteBesselI c n (k + 1) =
      discreteBesselI c n k +
        (c / 2) * (discreteBesselI c (n - 1) k + discreteBesselI c (n + 1) k) := by
  simp only [← discreteBesselI_eq_integral]
  let fn : ℕ → ℝ → ℂ := fun m u ↦
    (1 + c * Real.cos u) ^ k * Complex.exp (Complex.I * (m : ℂ) * u)
  have hfn_int : ∀ m : ℕ, IntervalIntegrable (fn m) volume (-Real.pi) Real.pi :=
    fun m ↦ (by fun_prop : Continuous (fn m)).intervalIntegrable _ _
  have hpt : ∀ u : ℝ,
      (1 + c * (Real.cos u : ℂ)) ^ (k + 1) * Complex.exp (Complex.I * (n : ℂ) * u) =
        fn n u + (c / 2) * (fn (n - 1) u + fn (n + 1) u) := by
    intro u
    dsimp only [fn]
    linear_combination c * (1 + c * (Real.cos u : ℂ)) ^ k * ofReal_cos_mul_exp_nat_sub_add hn u
  simp_rw [hpt]
  rw [intervalIntegral.integral_add (hfn_int n)
      (((hfn_int (n - 1)).add (hfn_int (n + 1))).const_mul (c / 2)),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hfn_int (n - 1)) (hfn_int (n + 1))]
  dsimp only [fn]
  ring

/-- Division-free contiguous order recurrence for `Complex.discreteBesselJ` ($m \ge 1$):
$c(t + 1)\bigl(J_{m-1}^c(t) + J_{m+1}^c(t)\bigr) = 2m\,J_m^c(t + 1)$. -/
theorem mul_discreteBesselJ_sub_one_add_discreteBesselJ_add_one
    (c : ℂ) {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    c * ((t : ℂ) + 1) * (discreteBesselJ c (m - 1) t + discreteBesselJ c (m + 1) t) =
      2 * (m : ℂ) * discreteBesselJ c m (t + 1) := by
  let F : ℝ → ℂ := fun u ↦
    (1 - Complex.I * c * Real.sin u) ^ (t + 1) * Complex.exp (Complex.I * (m : ℂ) * u)
  let gm : ℕ → ℕ → ℝ → ℂ := fun r s u ↦
    (1 - Complex.I * c * Real.sin u) ^ s * Complex.exp (Complex.I * (r : ℂ) * u)
  have hgm_int : ∀ r s : ℕ, IntervalIntegrable (gm r s) volume (-Real.pi) Real.pi :=
    fun r s ↦ (by fun_prop : Continuous (gm r s)).intervalIntegrable _ _
  let F' : ℝ → ℂ := fun u ↦
    (-Complex.I * c * ((t : ℂ) + 1) / 2) * (gm (m - 1) t u + gm (m + 1) t u) +
      (Complex.I * (m : ℂ)) * gm m (t + 1) u
  have hderiv : ∀ u ∈ Set.uIcc (-Real.pi) Real.pi, HasDerivAt F (F' u) u := by
    intro u _
    have hsin : HasDerivAt (fun x : ℝ ↦ (Real.sin x : ℂ)) (Real.cos u : ℂ) u :=
      ofRealCLM.hasFDerivAt.comp_hasDerivAt u (Real.hasDerivAt_sin u)
    have hbase : HasDerivAt (fun x : ℝ ↦ 1 - Complex.I * c * (Real.sin x : ℂ))
        (-Complex.I * c * Real.cos u) u := by
      simpa [neg_mul] using (hsin.const_mul (Complex.I * c)).const_sub (1 : ℂ)
    have hpow : HasDerivAt (fun x : ℝ ↦ (1 - Complex.I * c * (Real.sin x : ℂ)) ^ (t + 1))
        (((t + 1 : ℕ) : ℂ) * (1 - Complex.I * c * (Real.sin u : ℂ)) ^ t *
          (-Complex.I * c * Real.cos u)) u :=
      hbase.pow (t + 1)
    have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * x))
        (Complex.exp (Complex.I * (m : ℂ) * u) * (Complex.I * (m : ℂ))) u := by
      have hlin : HasDerivAt (fun x : ℝ ↦ Complex.I * (m : ℂ) * (x : ℂ))
          (Complex.I * (m : ℂ)) u := by
        simpa using (ofRealCLM.hasDerivAt (x := u)).const_mul (Complex.I * (m : ℂ))
      exact hlin.cexp
    refine (hpow.mul hexp).congr_deriv ?_
    dsimp only [F', gm]
    rw [Nat.cast_add, Nat.cast_one]
    linear_combination
      (-Complex.I * c * ((t : ℂ) + 1)) * (1 - Complex.I * c * (Real.sin u : ℂ)) ^ t *
        ofReal_cos_mul_exp_nat_sub_add hm u
  have hF'_int : IntervalIntegrable F' volume (-Real.pi) Real.pi :=
    (((hgm_int (m - 1) t).add (hgm_int (m + 1) t)).const_mul _).add
      ((hgm_int m (t + 1)).const_mul _)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hF'_int
  have hper : F Real.pi - F (-Real.pi) = 0 := by
    have hexp_per :
        Complex.exp (Complex.I * (m : ℂ) * Real.pi) =
          Complex.exp (Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ)) :=
      Complex.exp_eq_exp_iff_exists_int.mpr ⟨m, by push_cast; ring⟩
    simp [F, hexp_per]
  rw [hper] at hftc
  have hlin : (2 * Real.pi : ℂ)⁻¹ * (∫ u in (-Real.pi)..Real.pi, F' u) = 0 := by
    rw [hftc, mul_zero]
  dsimp only [F'] at hlin
  rw [intervalIntegral.integral_add
      (((hgm_int (m - 1) t).add (hgm_int (m + 1) t)).const_mul _)
      ((hgm_int m (t + 1)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hgm_int (m - 1) t) (hgm_int (m + 1) t)] at hlin
  have hsub_int := discreteBesselJ_eq_integral c (m - 1) t
  have hadd_int := discreteBesselJ_eq_integral c (m + 1) t
  have hmid_int := discreteBesselJ_eq_integral c m (t + 1)
  have hrel :
      (-Complex.I * c * ((t : ℂ) + 1) / 2) *
          (discreteBesselJ c (m - 1) t + discreteBesselJ c (m + 1) t) +
        (Complex.I * (m : ℂ)) * discreteBesselJ c m (t + 1) = 0 := by
    rw [← hsub_int, ← hadd_int, ← hmid_int]
    dsimp only [gm] at hlin
    linear_combination hlin
  linear_combination 2 * Complex.I * hrel +
    (c * ((t : ℂ) + 1) * (discreteBesselJ c (m - 1) t + discreteBesselJ c (m + 1) t) -
      2 * (m : ℂ) * discreteBesselJ c m (t + 1)) * Complex.I_sq

/-- Contiguous order recurrence for `Complex.discreteBesselJ` ($m \ge 1$, $c \neq 0$):
$J_{m-1}^c(t) + J_{m+1}^c(t) = \frac{2m}{c(t + 1)}\,J_m^c(t + 1)$. -/
theorem discreteBesselJ_sub_one_add_discreteBesselJ_add_one
    {c : ℂ} (hc : c ≠ 0) {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    discreteBesselJ c (m - 1) t + discreteBesselJ c (m + 1) t =
      (2 * (m : ℂ) / (c * ((t : ℂ) + 1))) * discreteBesselJ c m (t + 1) := by
  have ht1 : ((t : ℂ) + 1) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero t
  have hden : c * ((t : ℂ) + 1) ≠ 0 := mul_ne_zero hc ht1
  have hmul := mul_discreteBesselJ_sub_one_add_discreteBesselJ_add_one c hm t
  rw [div_mul_eq_mul_div, eq_div_iff hden, mul_comm _ (c * ((t : ℂ) + 1))]
  exact hmul

/-- Exact four-step difference reduction for `Complex.discreteBesselJ` ($c \neq 0$):
$J_{2n}^c(t) - J_{2n+4}^c(t) =
\frac{2(2n+1)}{c(t+1)}\,J_{2n+1}^c(t+1) - \frac{2(2n+3)}{c(t+1)}\,J_{2n+3}^c(t+1)$. -/
theorem discreteBesselJ_two_mul_sub_discreteBesselJ_two_mul_add_four
    {c : ℂ} (hc : c ≠ 0) (n t : ℕ) :
    discreteBesselJ c (2 * n) t - discreteBesselJ c (2 * n + 4) t =
      (2 * (2 * (n : ℂ) + 1) / (c * ((t : ℂ) + 1))) * discreteBesselJ c (2 * n + 1) (t + 1) -
        (2 * (2 * (n : ℂ) + 3) / (c * ((t : ℂ) + 1))) *
          discreteBesselJ c (2 * n + 3) (t + 1) := by
  have h1 := discreteBesselJ_sub_one_add_discreteBesselJ_add_one hc (m := 2 * n + 1) (by omega) t
  have h2 := discreteBesselJ_sub_one_add_discreteBesselJ_add_one hc (m := 2 * n + 3) (by omega) t
  rw [show 2 * n + 1 - 1 = 2 * n by omega, show 2 * n + 1 + 1 = 2 * n + 2 by omega] at h1
  rw [show 2 * n + 3 - 1 = 2 * n + 2 by omega, show 2 * n + 3 + 1 = 2 * n + 4 by omega] at h2
  push_cast at h1 h2
  linear_combination h1 - h2

/-- Discrete $I \leftrightarrow J$ connection identity over `ℂ`:
$J_{2n}^{2c}(t) = \sum_{k=0}^{\lfloor t/2 \rfloor} (-1)^{k+n}\,(2c^2)^k \binom{t}{2k} I_n^1(k)$. -/
theorem discreteBesselJ_two_mul_eq_sum_discreteBesselI_one (c : ℂ) (n t : ℕ) :
    discreteBesselJ (2 * c) (2 * n) t =
      ∑ k ∈ Finset.range (t / 2 + 1),
        (-1 : ℂ) ^ (k + n) * (2 * c ^ 2) ^ k * (t.choose (2 * k) : ℂ) *
          discreteBesselI 1 n k := by
  by_cases ht : 2 * n ≤ t
  · have hsplit : t / 2 + 1 = n + ((t - 2 * n) / 2 + 1) := by omega
    rw [hsplit, Finset.sum_range_add]
    have hfirst :
        (∑ k ∈ Finset.range n,
          (-1 : ℂ) ^ (k + n) * (2 * c ^ 2) ^ k * (t.choose (2 * k) : ℂ) *
            discreteBesselI 1 n k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [discreteBesselI_of_lt 1 (Finset.mem_range.mp hk), mul_zero]
    rw [hfirst, zero_add, discreteBesselJ_eq_sum_choose (2 * c) ht]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [discreteBesselI_one_of_le (Nat.le_add_right n ℓ),
      show 2 * (n + ℓ) = 2 * n + 2 * ℓ by omega,
      show n + ℓ - n = ℓ by omega,
      show n + ℓ + n = 2 * n + ℓ by omega,
      pow_add (-1 : ℂ) (2 * n) ℓ, pow_mul (-1 : ℂ) 2 n, neg_one_sq, one_pow, one_mul,
      show 2 * c / 2 = c by ring]
    have hpow : (2 * c ^ 2) ^ (n + ℓ) * (1 / 2 : ℂ) ^ (n + ℓ) = c ^ (2 * ℓ + 2 * n) := by
      rw [← mul_pow, show 2 * c ^ 2 * (1 / 2 : ℂ) = c ^ 2 by ring, ← pow_mul,
        show 2 * (n + ℓ) = 2 * ℓ + 2 * n by omega]
    linear_combination -(-1 : ℂ) ^ ℓ * (t.choose (2 * n + 2 * ℓ) : ℂ) *
      ((2 * n + 2 * ℓ).choose ℓ : ℂ) * hpow
  · rw [discreteBesselJ_of_lt _ (Nat.lt_of_not_ge ht)]
    symm
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkn : k < n := by simp only [Finset.mem_range] at hk; omega
    rw [discreteBesselI_of_lt 1 hkn, mul_zero]

end Complex

namespace Real

/-- Forward time-step recurrence for `Real.discreteBesselI` at order `0`:
$I_0^c(k + 1) = I_0^c(k) + c\,I_1^c(k)$. -/
theorem discreteBesselI_succ_zero (c : ℝ) (k : ℕ) :
    discreteBesselI c 0 (k + 1) = discreteBesselI c 0 k + c * discreteBesselI c 1 k := by
  apply Complex.ofReal_injective; push_cast
  exact Complex.discreteBesselI_succ_zero (c : ℂ) k

/-- Forward time-step recurrence for `Real.discreteBesselI` at positive order `1 ≤ n`:
$I_n^c(k + 1) = I_n^c(k) + \frac{c}{2}\bigl(I_{n-1}^c(k) + I_{n+1}^c(k)\bigr)$. -/
theorem discreteBesselI_succ_of_pos (c : ℝ) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    discreteBesselI c n (k + 1) =
      discreteBesselI c n k +
        (c / 2) * (discreteBesselI c (n - 1) k + discreteBesselI c (n + 1) k) := by
  apply Complex.ofReal_injective; push_cast
  exact Complex.discreteBesselI_succ_of_pos (c : ℂ) hn k

/-- Division-free contiguous order recurrence for `Real.discreteBesselJ` ($m \ge 1$):
$c(t + 1)\bigl(J_{m-1}^c(t) + J_{m+1}^c(t)\bigr) = 2m\,J_m^c(t + 1)$. -/
theorem mul_discreteBesselJ_sub_one_add_discreteBesselJ_add_one
    (c : ℝ) {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    c * ((t : ℝ) + 1) * (discreteBesselJ c (m - 1) t + discreteBesselJ c (m + 1) t) =
      2 * (m : ℝ) * discreteBesselJ c m (t + 1) := by
  apply Complex.ofReal_injective; push_cast
  exact Complex.mul_discreteBesselJ_sub_one_add_discreteBesselJ_add_one (c : ℂ) hm t

/-- Contiguous order recurrence for `Real.discreteBesselJ` ($m \ge 1$, $c \neq 0$):
$J_{m-1}^c(t) + J_{m+1}^c(t) = \frac{2m}{c(t + 1)}\,J_m^c(t + 1)$. -/
theorem discreteBesselJ_sub_one_add_discreteBesselJ_add_one
    {c : ℝ} (hc : c ≠ 0) {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    discreteBesselJ c (m - 1) t + discreteBesselJ c (m + 1) t =
      (2 * (m : ℝ) / (c * ((t : ℝ) + 1))) * discreteBesselJ c m (t + 1) := by
  apply Complex.ofReal_injective; push_cast
  exact Complex.discreteBesselJ_sub_one_add_discreteBesselJ_add_one
    (Complex.ofReal_ne_zero.mpr hc) hm t

/-- Exact four-step difference reduction for `Real.discreteBesselJ` ($c \neq 0$):
$J_{2n}^c(t) - J_{2n+4}^c(t) =
\frac{2(2n+1)}{c(t+1)}\,J_{2n+1}^c(t+1) - \frac{2(2n+3)}{c(t+1)}\,J_{2n+3}^c(t+1)$. -/
theorem discreteBesselJ_two_mul_sub_discreteBesselJ_two_mul_add_four
    {c : ℝ} (hc : c ≠ 0) (n t : ℕ) :
    discreteBesselJ c (2 * n) t - discreteBesselJ c (2 * n + 4) t =
      (2 * (2 * (n : ℝ) + 1) / (c * ((t : ℝ) + 1))) * discreteBesselJ c (2 * n + 1) (t + 1) -
        (2 * (2 * (n : ℝ) + 3) / (c * ((t : ℝ) + 1))) *
          discreteBesselJ c (2 * n + 3) (t + 1) := by
  apply Complex.ofReal_injective; push_cast
  exact Complex.discreteBesselJ_two_mul_sub_discreteBesselJ_two_mul_add_four
    (Complex.ofReal_ne_zero.mpr hc) n t

/-- Discrete $I \leftrightarrow J$ connection identity over `ℝ`:
$J_{2n}^{2c}(t) = \sum_{k=0}^{\lfloor t/2 \rfloor} (-1)^{k+n}\,(2c^2)^k \binom{t}{2k} I_n^1(k)$. -/
theorem discreteBesselJ_two_mul_eq_sum_discreteBesselI_one (c : ℝ) (n t : ℕ) :
    discreteBesselJ (2 * c) (2 * n) t =
      ∑ k ∈ Finset.range (t / 2 + 1),
        (-1 : ℝ) ^ (k + n) * (2 * c ^ 2) ^ k * (t.choose (2 * k) : ℝ) *
          discreteBesselI 1 n k := by
  apply Complex.ofReal_injective; push_cast
  exact Complex.discreteBesselJ_two_mul_eq_sum_discreteBesselI_one (c : ℂ) n t

end Real
