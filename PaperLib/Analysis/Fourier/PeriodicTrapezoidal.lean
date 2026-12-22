/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Analytic.Complexification.Neighborhood
import TauCeti.Analysis.Fourier.Decay

/-!
# Periodic Trapezoidal Quadrature, Poisson Aliasing, and Exponential Convergence

For a period $L > 0$ and node count $N \in \mathbb{N}$, the $N$-point periodic trapezoidal rule on
$[0, L]$ and its centered counterpart on $[-L/2, L/2]$ are
\[
  I_N(f) = \frac{L}{N} \sum_{j=0}^{N-1} f\!\left(\frac{j L}{N}\right), \qquad
  I_N^{\mathrm{c}}(f) = \frac{L}{N}
    \sum_{j = -\lfloor N/2 \rfloor}^{\lceil N/2 \rceil - 1} f\!\left(\frac{j L}{N}\right).
\]
For $L$-periodic functions, $I_N^{\mathrm{c}}(f) = I_N(f)$ by modular reindexing, and on complex
Fourier modes $e_k(x) = e^{2\pi i k x / L}$ ($N \ge 1$) the rule satisfies the exact discrete
orthogonality / aliasing identity $I_N(e_k) = L$ if $N \mid k$ and $I_N(e_k) = 0$ otherwise.

When $f \colon \mathbb{R} \to \mathbb{C}$ is $L$-periodic and real-analytic on $\mathbb{R}$,
complexifying its real and imaginary parts via `AnalyticOnNhd.exists_complexification` and gluing
via the real-axis identity theorem `AnalyticAt.eventuallyEq_of_eventually_real` produces a
globally $L$-periodic holomorphic extension bounded on a horizontal strip
$\{z : |\Im z| \le \delta\}$ ($\delta > 0$). Contour shifting
(`TauCeti.norm_fourierCoeff_le_of_differentiableOn_strip`) then yields exponential decay
$|\hat{f}(k)| \le M e^{-2\pi |k| \delta / L}$, whence Poisson's aliasing formula
\[
  I_N(f) - \int_0^L f(x)\,dx = L \sum_{m \in \mathbb{Z} \setminus \{0\}} \hat{f}(m N)
\]
and geometric convergence $|I_N(f) - \int_0^L f(x)\,dx| < C e^{-a N}$ ($C > 0$, $a > 0$) for all
$N \ge 1$.

## Main declarations

* `Fourier.trapezoidalIntegral`, `Fourier.trapezoidalIntegralCentered`: standard and centered
  $N$-point periodic trapezoidal rules, with `_def` unfolding lemmas, `@[simp]` algebraic
  identities (`trapezoidalIntegral_zero_points`, `trapezoidalIntegral_add`,
  `trapezoidalIntegral_sub`, `trapezoidalIntegral_smul`, `trapezoidalIntegral_const`), and
  periodicity shift equivalence `trapezoidalIntegralCentered_eq_trapezoidalIntegral`.
* `Fourier.trapezoidalIntegral_cexp`, `Fourier.trapezoidalIntegralCentered_cexp`: exact Fourier
  mode quadrature / aliasing law for $x \mapsto \exp(2\pi i k x / L)$.
* `Fourier.exists_strip_holomorphic_of_analyticOnNhd_periodic`: $L$-periodic strip holomorphic
  extension of a real-analytic $L$-periodic function.
* `Fourier.exists_exp_decay_fourierCoeff_of_analyticOnNhd_periodic`: exponential decay of the
  Fourier coefficients of a real-analytic $L$-periodic function.
* `Fourier.hasSum_trapezoidalIntegral_sub_integral`,
  `Fourier.trapezoidalIntegral_sub_integral_eq_tsum`: Poisson aliasing series for the quadrature
  error.
* `Fourier.exists_exp_convergence_trapezoidalIntegral`,
  `Fourier.exists_exp_convergence_trapezoidalIntegralCentered`,
  `Fourier.exists_exp_convergence_trapezoidalIntegral_real`,
  `Fourier.exists_exp_convergence_trapezoidalIntegralCentered_real`: exponential convergence
  estimates in complex and real settings.
* `Fourier.trapezoidalIntegral_cos_witness`: exact quadrature of $\cos(2\pi x)$ on $[0, 1]$ for
  $N \ge 2$ versus $N = 1$ aliasing ($I_1 = 1 \ne 0$).

## References

* Hanwen Zhang, *Constructing optimal Wannier functions via potential theory: isolated single
  band for matrix models*, arXiv:2502.08641 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Set
open scoped BigOperators Real Topology

namespace Fourier

section DefinitionsAndAlgebra

/-- The $N$-point periodic trapezoidal quadrature rule on $[0, L]$ for $f \colon \mathbb{R} \to
\mathbb{C}$, defined as $\frac{L}{N} \sum_{j=0}^{N-1} f(j L / N)$. -/
noncomputable def trapezoidalIntegral (L : ℝ) (N : ℕ) (f : ℝ → ℂ) : ℂ :=
  (L / N : ℂ) * ∑ j ∈ Finset.range N, f (j * (L / N))

/-- Untagged definitional unfolding lemma for `Fourier.trapezoidalIntegral`. -/
theorem trapezoidalIntegral_def (L : ℝ) (N : ℕ) (f : ℝ → ℂ) :
    trapezoidalIntegral L N f = (L / N : ℂ) * ∑ j ∈ Finset.range N, f (j * (L / N)) :=
  rfl

/-- The $N$-point centered periodic trapezoidal quadrature rule on $[-L/2, L/2]$ for
$f \colon \mathbb{R} \to \mathbb{C}$, summing over $j \in [-\lfloor N/2 \rfloor, \lceil N/2 \rceil
- 1]$ via `-((N : ℤ) / 2)` to `(N + 1 : ℤ) / 2`. -/
noncomputable def trapezoidalIntegralCentered (L : ℝ) (N : ℕ) (f : ℝ → ℂ) : ℂ :=
  (L / N : ℂ) * ∑ j ∈ Finset.Ico (-((N : ℤ) / 2)) ((N + 1 : ℤ) / 2), f (j * (L / N))

/-- Untagged definitional unfolding lemma for `Fourier.trapezoidalIntegralCentered`. -/
theorem trapezoidalIntegralCentered_def (L : ℝ) (N : ℕ) (f : ℝ → ℂ) :
    trapezoidalIntegralCentered L N f =
      (L / N : ℂ) * ∑ j ∈ Finset.Ico (-((N : ℤ) / 2)) ((N + 1 : ℤ) / 2), f (j * (L / N)) :=
  rfl

private lemma centered_interval_sub (N : ℕ) :
    (N + 1 : ℤ) / 2 - -((N : ℤ) / 2) = (N : ℤ) := by
  rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩ <;> omega

private lemma centered_interval_bounds {N : ℕ} (hN : 0 < N) :
    -((N : ℤ) / 2) ≤ 0 ∧ (0 : ℤ) ≤ (N + 1 : ℤ) / 2 ∧
      -(N : ℤ) < -((N : ℤ) / 2) ∧ (N + 1 : ℤ) / 2 ≤ (N : ℤ) := by
  rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩ <;> omega

@[simp]
theorem trapezoidalIntegral_zero_points (L : ℝ) (f : ℝ → ℂ) :
    trapezoidalIntegral L 0 f = 0 := by
  simp [trapezoidalIntegral_def]

@[simp]
theorem trapezoidalIntegralCentered_zero_points (L : ℝ) (f : ℝ → ℂ) :
    trapezoidalIntegralCentered L 0 f = 0 := by
  simp [trapezoidalIntegralCentered_def]

@[simp]
theorem trapezoidalIntegral_zero_length (N : ℕ) (f : ℝ → ℂ) :
    trapezoidalIntegral 0 N f = 0 := by
  simp [trapezoidalIntegral_def]

@[simp]
theorem trapezoidalIntegralCentered_zero_length (N : ℕ) (f : ℝ → ℂ) :
    trapezoidalIntegralCentered 0 N f = 0 := by
  simp [trapezoidalIntegralCentered_def]

@[simp]
theorem trapezoidalIntegral_zero (L : ℝ) (N : ℕ) :
    trapezoidalIntegral L N (0 : ℝ → ℂ) = 0 := by
  simp [trapezoidalIntegral_def]

@[simp]
theorem trapezoidalIntegralCentered_zero (L : ℝ) (N : ℕ) :
    trapezoidalIntegralCentered L N (0 : ℝ → ℂ) = 0 := by
  simp [trapezoidalIntegralCentered_def]

@[simp]
theorem trapezoidalIntegral_add (L : ℝ) (N : ℕ) (f g : ℝ → ℂ) :
    trapezoidalIntegral L N (f + g) = trapezoidalIntegral L N f + trapezoidalIntegral L N g := by
  simp only [trapezoidalIntegral_def, Pi.add_apply, Finset.sum_add_distrib, mul_add]

@[simp]
theorem trapezoidalIntegralCentered_add (L : ℝ) (N : ℕ) (f g : ℝ → ℂ) :
    trapezoidalIntegralCentered L N (f + g) =
      trapezoidalIntegralCentered L N f + trapezoidalIntegralCentered L N g := by
  simp only [trapezoidalIntegralCentered_def, Pi.add_apply, Finset.sum_add_distrib, mul_add]

@[simp]
theorem trapezoidalIntegral_sub (L : ℝ) (N : ℕ) (f g : ℝ → ℂ) :
    trapezoidalIntegral L N (f - g) = trapezoidalIntegral L N f - trapezoidalIntegral L N g := by
  simp only [trapezoidalIntegral_def, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]

@[simp]
theorem trapezoidalIntegralCentered_sub (L : ℝ) (N : ℕ) (f g : ℝ → ℂ) :
    trapezoidalIntegralCentered L N (f - g) =
      trapezoidalIntegralCentered L N f - trapezoidalIntegralCentered L N g := by
  simp only [trapezoidalIntegralCentered_def, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]

@[simp]
theorem trapezoidalIntegral_neg (L : ℝ) (N : ℕ) (f : ℝ → ℂ) :
    trapezoidalIntegral L N (-f) = -trapezoidalIntegral L N f := by
  simp only [trapezoidalIntegral_def, Pi.neg_apply, Finset.sum_neg_distrib, mul_neg]

@[simp]
theorem trapezoidalIntegralCentered_neg (L : ℝ) (N : ℕ) (f : ℝ → ℂ) :
    trapezoidalIntegralCentered L N (-f) = -trapezoidalIntegralCentered L N f := by
  simp only [trapezoidalIntegralCentered_def, Pi.neg_apply, Finset.sum_neg_distrib, mul_neg]

@[simp]
theorem trapezoidalIntegral_smul (L : ℝ) (N : ℕ) (c : ℂ) (f : ℝ → ℂ) :
    trapezoidalIntegral L N (c • f) = c • trapezoidalIntegral L N f := by
  simp only [trapezoidalIntegral_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

@[simp]
theorem trapezoidalIntegralCentered_smul (L : ℝ) (N : ℕ) (c : ℂ) (f : ℝ → ℂ) :
    trapezoidalIntegralCentered L N (c • f) = c • trapezoidalIntegralCentered L N f := by
  simp only [trapezoidalIntegralCentered_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

@[simp]
theorem trapezoidalIntegral_const (L : ℝ) (N : ℕ) (c : ℂ) :
    trapezoidalIntegral L N (fun _ ↦ c) = if N = 0 then 0 else (L : ℂ) * c := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    simp only [hN, ↓reduceIte, trapezoidalIntegral_def, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    field_simp

@[simp]
theorem trapezoidalIntegralCentered_const (L : ℝ) (N : ℕ) (c : ℂ) :
    trapezoidalIntegralCentered L N (fun _ ↦ c) = if N = 0 then 0 else (L : ℂ) * c := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hcard : ((Finset.Ico (-((N : ℤ) / 2)) ((N + 1 : ℤ) / 2)).card : ℂ) = N := by
      rw [Int.card_Ico, centered_interval_sub N, Int.toNat_natCast]
    simp only [hN, ↓reduceIte, trapezoidalIntegralCentered_def, Finset.sum_const, nsmul_eq_mul,
      hcard]
    field_simp

theorem trapezoidalIntegral_const_of_ne_zero (L : ℝ) {N : ℕ} (hN : N ≠ 0) (c : ℂ) :
    trapezoidalIntegral L N (fun _ ↦ c) = (L : ℂ) * c := by
  simp [hN]

theorem trapezoidalIntegralCentered_const_of_ne_zero (L : ℝ) {N : ℕ} (hN : N ≠ 0) (c : ℂ) :
    trapezoidalIntegralCentered L N (fun _ ↦ c) = (L : ℂ) * c := by
  simp [hN]

theorem trapezoidalIntegral_ofReal (L : ℝ) (N : ℕ) (f : ℝ → ℝ) :
    trapezoidalIntegral L N (fun x ↦ (f x : ℂ)) =
      (((L / N) * ∑ j ∈ Finset.range N, f (j * (L / N)) : ℝ) : ℂ) := by
  simp only [trapezoidalIntegral_def, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_sum]

theorem trapezoidalIntegralCentered_ofReal (L : ℝ) (N : ℕ) (f : ℝ → ℝ) :
    trapezoidalIntegralCentered L N (fun x ↦ (f x : ℂ)) =
      (((L / N) * ∑ j ∈ Finset.Ico (-((N : ℤ) / 2)) ((N + 1 : ℤ) / 2), f (j * (L / N)) :
        ℝ) : ℂ) := by
  simp only [trapezoidalIntegralCentered_def, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_sum]

/-- For any $L$-periodic function $f \colon \mathbb{R} \to \mathbb{C}$, the centered $N$-point
trapezoidal sum equals the standard $N$-point trapezoidal sum on $[0, L]$. -/
theorem trapezoidalIntegralCentered_eq_trapezoidalIntegral
    {L : ℝ} {N : ℕ} {f : ℝ → ℂ} (hf : Function.Periodic f L) :
    trapezoidalIntegralCentered L N f = trapezoidalIntegral L N f := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  have hNZ : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hNpos
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [trapezoidalIntegralCentered_def, trapezoidalIntegral_def]
  congr 1
  set a : ℤ := -((N : ℤ) / 2)
  set b : ℤ := (N + 1 : ℤ) / 2
  have hab : b - a = (N : ℤ) := centered_interval_sub N
  obtain ⟨ha0, hb0, ha_gt, hb_le⟩ := centered_interval_bounds hNpos
  refine Finset.sum_bij'
    (fun j _ ↦ (j % (N : ℤ)).toNat)
    (fun k _ ↦ if (k : ℤ) < b then (k : ℤ) else (k : ℤ) - N)
    (fun j _ ↦ Finset.mem_range.mpr (by
      have hlt : j % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos j hNZ
      omega))
    (fun k hk ↦ Finset.mem_Ico.mpr (by
      have hkN : (k : ℤ) < N := Int.ofNat_lt.mpr (Finset.mem_range.mp hk)
      split_ifs <;> omega))
    (fun j hj ↦ by
      obtain ⟨haj, hjb⟩ := Finset.mem_Ico.mp hj
      have hmod0 : 0 ≤ j % (N : ℤ) := Int.emod_nonneg j hNZ.ne'
      have htoNat : ((j % (N : ℤ)).toNat : ℤ) = j % (N : ℤ) := Int.toNat_of_nonneg hmod0
      rw [htoNat]
      by_cases hj0 : 0 ≤ j
      · have hmod : j % (N : ℤ) = j := Int.emod_eq_of_lt hj0 (by omega)
        rw [hmod]
        simp [hjb]
      · have hj_neg : j < 0 := lt_of_not_ge hj0
        have hmod : j % (N : ℤ) = j + N := by
          have h1 : (j + (N : ℤ)) % (N : ℤ) = j % (N : ℤ) := Int.add_emod_right j N
          rw [← h1, Int.emod_eq_of_lt (by omega) (by omega)]
        have hnot_lt : ¬ (j % (N : ℤ) < b) := by omega
        rw [hmod] at hnot_lt ⊢
        simp [hnot_lt])
    (fun k hk ↦ by
      have hkN : (k : ℤ) < N := Int.ofNat_lt.mpr (Finset.mem_range.mp hk)
      split_ifs with hkb
      · have hmod : (k : ℤ) % (N : ℤ) = k := Int.emod_eq_of_lt (Int.natCast_nonneg k) hkN
        rw [hmod, Int.toNat_natCast]
      · have hsub : ((k : ℤ) - N) % (N : ℤ) = k := by
          rw [Int.sub_emod_right, Int.emod_eq_of_lt (Int.natCast_nonneg k) hkN]
        rw [hsub, Int.toNat_natCast])
    (fun j _ ↦ ?_)
  have hmod0 : 0 ≤ j % (N : ℤ) := Int.emod_nonneg j hNZ.ne'
  set k : ℕ := (j % (N : ℤ)).toNat
  set q : ℤ := j / (N : ℤ)
  have hj_eq : j = (k : ℤ) + q * (N : ℤ) := by
    have hk_eq : (k : ℤ) = j % (N : ℤ) := Int.toNat_of_nonneg hmod0
    rw [hk_eq, mul_comm q N]
    exact (Int.emod_add_mul_ediv j N).symm
  have hx : (j : ℝ) * (L / N) = (k : ℝ) * (L / N) + q • L := by
    have hjR : (j : ℝ) = (k : ℝ) + (q : ℝ) * (N : ℝ) := by exact_mod_cast hj_eq
    rw [hjR, zsmul_eq_mul]
    field_simp
  rw [hx, hf.zsmul q]

end DefinitionsAndAlgebra

section FourierModes

/-- **Exact Fourier mode quadrature and aliasing law.** For $L > 0$, $N \ge 1$, and $k \in
\mathbb{Z}$, the $N$-point periodic trapezoidal rule integrates $x \mapsto e^{2\pi i k x / L}$ to
$L$ when $N \mid k$ and to $0$ otherwise. -/
theorem trapezoidalIntegral_cexp {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) (k : ℤ) :
    trapezoidalIntegral L N (fun x ↦ Complex.exp (2 * Real.pi * Complex.I * k * x / L)) =
      if (N : ℤ) ∣ k then (L : ℂ) else 0 := by
  have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [trapezoidalIntegral_def]
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * k / N)
  have hterm : ∀ j : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * k * (((j : ℝ) * (L / N) : ℝ) : ℂ) / L) =
        ω ^ j := fun j ↦ by
    rw [← exp_natCast_mul]
    congr 1
    push_cast
    field_simp
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  by_cases hdvd : (N : ℤ) ∣ k
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨m, rfl⟩ := hdvd
    have hω : ω = 1 := by
      have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((N : ℤ) * m : ℤ) / N =
          m * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp
      rw [← Complex.exp_int_mul_two_pi_mul_I m, ← hexp]
    simp only [hω, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    field_simp
  · simp only [hdvd, ↓reduceIte]
    have hω_ne : ω ≠ 1 := by
      intro hω1
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hω1
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hk_eq : (k : ℂ) = ((N : ℤ) * m : ℤ) := by
        have h1 : 2 * (Real.pi : ℂ) * Complex.I * k =
            2 * (Real.pi : ℂ) * Complex.I * (m * N) := by
          calc 2 * (Real.pi : ℂ) * Complex.I * k
              = (2 * (Real.pi : ℂ) * Complex.I * k / N) * N := (div_mul_cancel₀ _ hNC).symm
            _ = (m * (2 * Real.pi * Complex.I)) * N := by rw [hm]
            _ = 2 * (Real.pi : ℂ) * Complex.I * (m * N) := by ring
        have h2 : (k : ℂ) = m * N := mul_left_cancel₀ h2piI h1
        push_cast
        rw [h2, mul_comm]
      exact hdvd ⟨m, Int.cast_injective hk_eq⟩
    have hωN : ω ^ N = 1 := by
      rw [← exp_natCast_mul]
      have hexp : (N : ℂ) * (2 * Real.pi * Complex.I * k / N) =
          k * (2 * Real.pi * Complex.I) := by
        field_simp
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    have hsum : ∑ j ∈ Finset.range N, ω ^ j = 0 := by
      have hgeom := mul_geom_sum ω N
      rw [hωN, sub_self, mul_eq_zero] at hgeom
      exact hgeom.resolve_left (sub_ne_zero.mpr hω_ne)
    rw [hsum, mul_zero]

/-- Centered counterpart of `Fourier.trapezoidalIntegral_cexp` for $L > 0$, $N \ge 1$, and
$k \in \mathbb{Z}$. -/
theorem trapezoidalIntegralCentered_cexp {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) (k : ℤ) :
    trapezoidalIntegralCentered L N
        (fun x ↦ Complex.exp (2 * Real.pi * Complex.I * k * x / L)) =
      if (N : ℤ) ∣ k then (L : ℂ) else 0 := by
  have hper : Function.Periodic
      (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * k * x / L)) L := fun x ↦ by
    dsimp only
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * k * ((x + L : ℝ) : ℂ) / L =
        2 * Real.pi * Complex.I * k * x / L + k * (2 * Real.pi * Complex.I) := by
      have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
      push_cast
      field_simp
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [trapezoidalIntegralCentered_eq_trapezoidalIntegral hper, trapezoidalIntegral_cexp hL hN k]

end FourierModes

section HolomorphicExtensionAndDecay

/-- A real-analytic function $h \colon \mathbb{R} \to \mathbb{R}$ extends to a holomorphic function
on an open neighborhood $W \subseteq \mathbb{C}$ containing $\mathbb{R}$. -/
private lemma exists_complexification_real_line {h : ℝ → ℝ} (hh : AnalyticOnNhd ℝ h Set.univ) :
    ∃ W : Set ℂ, IsOpen W ∧ (∀ x : ℝ, (x : ℂ) ∈ W) ∧
      ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G W ∧ ∀ x : ℝ, G x = h x := by
  let projℝ : (Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ↦ ℝ) ()
  have hh' : AnalyticOnNhd ℝ (fun t : Unit → ℝ ↦ h (t ())) Set.univ := fun t _ ↦
    (hh (t ()) (Set.mem_univ _)).comp_of_eq (projℝ.analyticAt t) rfl
  obtain ⟨W, hW, hWR, _, F, hF, hFh, _⟩ := hh'.exists_complexification isOpen_univ
  let embedℂ : ℂ →L[ℂ] (Unit → ℂ) :=
    ContinuousLinearMap.pi (fun _ : Unit ↦ ContinuousLinearMap.id ℂ ℂ)
  refine ⟨embedℂ ⁻¹' W, hW.preimage embedℂ.continuous, fun x ↦ ?_, F ∘ embedℂ,
    fun z hz ↦ (hF (embedℂ z) hz).comp (embedℂ.analyticAt z), fun x ↦ ?_⟩
  · have hx : (fun _ : Unit ↦ ((fun _ : Unit ↦ x) () : ℂ)) ∈ W :=
      (hWR (fun _ : Unit ↦ x)).mpr (Set.mem_univ _)
    simpa [embedℂ] using hx
  · have hx := hFh (fun _ : Unit ↦ x) (Set.mem_univ _)
    simpa [embedℂ] using hx

/-- Two holomorphic functions on a neighborhood of $0 \in \mathbb{C}$ that agree on $\mathbb{R}$
agree on a neighborhood of $0$ in $\mathbb{C}$. -/
private lemma analyticAt_zero_eventuallyEq_of_real {φ₁ φ₂ : ℂ → ℂ}
    (h1 : AnalyticAt ℂ φ₁ 0) (h2 : AnalyticAt ℂ φ₂ 0)
    (hreal : ∀ x : ℝ, φ₁ x = φ₂ x) :
    φ₁ =ᶠ[𝓝 0] φ₂ := by
  let projℂ : (Unit → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Unit ↦ ℂ) ()
  let embedℂ : ℂ →L[ℂ] (Unit → ℂ) :=
    ContinuousLinearMap.pi (fun _ : Unit ↦ ContinuousLinearMap.id ℂ ℂ)
  have h1' : AnalyticAt ℂ (fun z : Unit → ℂ ↦ φ₁ (z ())) (fun _ : Unit ↦ ((0 : ℝ) : ℂ)) :=
    h1.comp_of_eq (projℂ.analyticAt _) (by simp)
  have h2' : AnalyticAt ℂ (fun z : Unit → ℂ ↦ φ₂ (z ())) (fun _ : Unit ↦ ((0 : ℝ) : ℂ)) :=
    h2.comp_of_eq (projℂ.analyticAt _) (by simp)
  have heq : (fun z : Unit → ℂ ↦ φ₁ (z ())) =ᶠ[𝓝 (fun _ : Unit ↦ ((0 : ℝ) : ℂ))]
      (fun z : Unit → ℂ ↦ φ₂ (z ())) :=
    h1'.eventuallyEq_of_eventually_real h2' (Filter.Eventually.of_forall fun x ↦ hreal (x ()))
  have hcont : ContinuousAt embedℂ 0 := embedℂ.continuous.continuousAt
  have hembed0 : embedℂ 0 = fun _ : Unit ↦ ((0 : ℝ) : ℂ) := rfl
  rw [← hembed0] at heq
  exact hcont.eventually heq

private lemma convex_reProdIm_Ioo (a b c d : ℝ) : Convex ℝ (Set.Ioo a b ×ℂ Set.Ioo c d) := by
  have heq : Set.Ioo a b ×ℂ Set.Ioo c d =
      ({z : ℂ | a < z.re} ∩ {z : ℂ | z.re < b}) ∩
        ({z : ℂ | c < z.im} ∩ {z : ℂ | z.im < d}) := by
    ext z
    simp only [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_inter_iff]
    change (a < z.re ∧ z.re < b) ∧ c < z.im ∧ z.im < d ↔
      (a < z.re ∧ z.re < b) ∧ c < z.im ∧ z.im < d
    rfl
  rw [heq]
  exact ((convex_halfSpace_re_gt a).inter (convex_halfSpace_re_lt b)).inter
    ((convex_halfSpace_im_gt c).inter (convex_halfSpace_im_lt d))

/-- **Periodic strip holomorphic extension.** Every real-analytic $L$-periodic function
$f \colon \mathbb{R} \to \mathbb{C}$ ($L > 0$) extends to an $L$-periodic function
$g \colon \mathbb{C} \to \mathbb{C}$ that is holomorphic and bounded on a closed horizontal strip
$\{z \in \mathbb{C} : |\Im z| \le \delta\}$ for some $\delta > 0$. -/
theorem exists_strip_holomorphic_of_analyticOnNhd_periodic
    {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ} (hper : Function.Periodic f L)
    (hf : AnalyticOnNhd ℝ f Set.univ) :
    ∃ δ > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g {z : ℂ | |z.im| ≤ δ} ∧
        Function.Periodic g L ∧
        (∀ x : ℝ, g x = f x) ∧
        (∀ z : ℂ, |z.im| ≤ δ → ‖g z‖ ≤ M) := by
  have hre_an : AnalyticOnNhd ℝ (fun x : ℝ ↦ (f x).re) Set.univ := fun x _ ↦
    (Complex.reCLM.analyticAt (f x)).comp (hf x (Set.mem_univ _))
  have him_an : AnalyticOnNhd ℝ (fun x : ℝ ↦ (f x).im) Set.univ := fun x _ ↦
    (Complex.imCLM.analyticAt (f x)).comp (hf x (Set.mem_univ _))
  obtain ⟨W₁, hW₁, hW₁R, G₁, hG₁, hG₁eq⟩ := exists_complexification_real_line hre_an
  obtain ⟨W₂, hW₂, hW₂R, G₂, hG₂, hG₂eq⟩ := exists_complexification_real_line him_an
  set W : Set ℂ := W₁ ∩ W₂
  have hW : IsOpen W := hW₁.inter hW₂
  have hWR : ∀ x : ℝ, (x : ℂ) ∈ W := fun x ↦ ⟨hW₁R x, hW₂R x⟩
  set g₀ : ℂ → ℂ := fun z ↦ G₁ z + Complex.I * G₂ z
  have hg₀_an : AnalyticOnNhd ℂ g₀ W := fun z hz ↦
    (hG₁ z hz.1).add (analyticAt_const.mul (hG₂ z hz.2))
  have hg₀_real : ∀ x : ℝ, g₀ x = f x := fun x ↦ by
    simp only [g₀, hG₁eq x, hG₂eq x]
    rw [mul_comm Complex.I]
    exact Complex.re_add_im (f x)
  -- Thicken the compact real segment `[-L, 2L]` inside `W` to obtain a strip width `δ > 0`.
  set K : Set ℂ := (fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-L) (2 * L)
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hKW : K ⊆ W := by
    rintro z ⟨x, _, rfl⟩
    exact hWR x
  obtain ⟨r, hr, hrW⟩ := hK.exists_thickening_subset_open hW hKW
  set δ : ℝ := r / 3
  have hδ : 0 < δ := by positivity
  have hrect_sub : ∀ {z : ℂ}, z.re ∈ Set.Icc (-L) (2 * L) → |z.im| ≤ 2 * δ → z ∈ W := by
    intro z hre him
    refine hrW (Metric.mem_thickening_iff.mpr ⟨(z.re : ℂ), ⟨z.re, hre, rfl⟩, ?_⟩)
    have hzero : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [Complex.dist_eq, hzero, Complex.norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs]
    dsimp only [δ] at him
    linarith
  set U₀ : Set ℂ := Set.Ioo (-L) (2 * L) ×ℂ Set.Ioo (-2 * δ) (2 * δ)
  have hU₀_open : IsOpen U₀ := isOpen_Ioo.reProdIm isOpen_Ioo
  have hU₀W : U₀ ⊆ W := fun z hz ↦ by
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hz
    exact hrect_sub ⟨hz.1.1.le, hz.1.2.le⟩ (abs_le.mpr ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩)
  -- Show `g₀ (z + L) = g₀ z` on the connected open rectangle `V₀ = (-L, L) × (-2δ, 2δ)`.
  set V₀ : Set ℂ := Set.Ioo (-L) L ×ℂ Set.Ioo (-2 * δ) (2 * δ)
  have hV₀_open : IsOpen V₀ := isOpen_Ioo.reProdIm isOpen_Ioo
  have hV₀_preconn : IsPreconnected V₀ :=
    (convex_reProdIm_Ioo (-L) L (-2 * δ) (2 * δ)).isPreconnected
  have h0V₀ : (0 : ℂ) ∈ V₀ := by
    rw [Complex.mem_reProdIm, Complex.zero_re, Complex.zero_im, Set.mem_Ioo, Set.mem_Ioo]
    exact ⟨⟨by linarith, hL⟩, ⟨by linarith, by linarith⟩⟩
  have hV₀_sub : V₀ ⊆ U₀ := fun z hz ↦ by
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hz ⊢
    exact ⟨⟨hz.1.1, by linarith [hz.1.2]⟩, hz.2⟩
  have hV₀_shift : ∀ z ∈ V₀, z + (L : ℂ) ∈ U₀ := fun z hz ↦ by
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hz
    rw [Complex.mem_reProdIm, Complex.add_re, Complex.ofReal_re, Complex.add_im,
      Complex.ofReal_im, add_zero, Set.mem_Ioo, Set.mem_Ioo]
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
  have hg₀_shift_an : AnalyticOnNhd ℂ (fun z ↦ g₀ (z + L)) V₀ := fun z hz ↦
    (hg₀_an (z + L) (hU₀W (hV₀_shift z hz))).comp_of_eq
      (analyticAt_id.add analyticAt_const) rfl
  have hg₀_per_V₀ : Set.EqOn (fun z ↦ g₀ (z + L)) g₀ V₀ := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hg₀_shift_an
      (hg₀_an.mono (hV₀_sub.trans hU₀W)) hV₀_preconn h0V₀ ?_
    refine analyticAt_zero_eventuallyEq_of_real
      (hg₀_shift_an 0 h0V₀) (hg₀_an 0 (hU₀W (hV₀_sub h0V₀))) fun x ↦ ?_
    rw [← Complex.ofReal_add, hg₀_real (x + L), hg₀_real x, hper x]
  -- Define the globally `L`-periodic extension `g` via `toIcoDiv hL 0 z.re`.
  set g : ℂ → ℂ := fun z ↦ g₀ (z - (toIcoDiv hL 0 z.re : ℂ) * L)
  have hg_per : Function.Periodic g L := fun z ↦ by
    simp only [g]
    have hre : (z + (L : ℂ)).re = z.re + L := by simp
    rw [hre, toIcoDiv_add_right hL 0 z.re]
    congr 1
    push_cast
    ring
  have hg_real : ∀ x : ℝ, g x = f x := fun x ↦ by
    simp only [g, Complex.ofReal_re]
    set n : ℤ := toIcoDiv hL 0 x
    have hsub : (x : ℂ) - (n : ℂ) * (L : ℂ) = ((x - (n : ℝ) * L : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsub, hg₀_real]
    have hx_eq : x = (x - (n : ℝ) * L) + n • L := by rw [zsmul_eq_mul]; ring
    conv_rhs => rw [hx_eq, hper.zsmul n]
  have hg_diff : DifferentiableOn ℂ g {z : ℂ | |z.im| ≤ δ} := by
    intro z₀ hz₀
    change |z₀.im| ≤ δ at hz₀
    have hz₀_im : |z₀.im| < 2 * δ := by linarith
    have him_Ioo : z₀.im ∈ Set.Ioo (-2 * δ) (2 * δ) :=
      ⟨by linarith [(abs_lt.mp hz₀_im).1], by linarith [(abs_lt.mp hz₀_im).2]⟩
    set n₀ : ℤ := toIcoDiv hL 0 z₀.re
    have hw₀_mem : z₀.re - (n₀ : ℝ) * L ∈ Set.Ico 0 L := by
      have h := toIcoDiv_eq_iff (hp := hL) (a := (0 : ℝ)) (b := z₀.re) (n := n₀)
      simpa [n₀, zsmul_eq_mul] using h.mp rfl
    have hg_loc : g =ᶠ[𝓝 z₀] fun z ↦ g₀ (z - (n₀ : ℂ) * L) := by
      rcases eq_or_lt_of_le hw₀_mem.1 with hw₀_eq | hw₀_pos
      · set B : Set ℂ := Set.Ioo (z₀.re - L) (z₀.re + L) ×ℂ Set.Ioo (-2 * δ) (2 * δ)
        have hB_open : IsOpen B := isOpen_Ioo.reProdIm isOpen_Ioo
        have hz₀B : z₀ ∈ B := by
          rw [Complex.mem_reProdIm, Set.mem_Ioo]
          exact ⟨⟨by linarith, by linarith⟩, him_Ioo⟩
        filter_upwards [hB_open.mem_nhds hz₀B] with z hz
        rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hz
        have hre_sub : z.re - (n₀ : ℝ) * L ∈ Set.Ioo (-L) L :=
          ⟨by linarith [hz.1.1, hw₀_eq], by linarith [hz.1.2, hw₀_eq]⟩
        rcases le_or_gt 0 (z.re - (n₀ : ℝ) * L) with hnonneg | hneg
        · have hn_eq : toIcoDiv hL 0 z.re = n₀ := by
            rw [toIcoDiv_eq_iff, zero_add, zsmul_eq_mul]
            exact ⟨hnonneg, hre_sub.2⟩
          simp only [g, hn_eq]
        · have hn_eq : toIcoDiv hL 0 z.re = n₀ - 1 := by
            rw [toIcoDiv_eq_iff, zero_add, zsmul_eq_mul]
            push_cast
            exact ⟨by linarith [hre_sub.1], by linarith⟩
          have hwV₀ : z - (n₀ : ℂ) * L ∈ V₀ := by
            rw [Complex.mem_reProdIm, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
              Complex.intCast_re, Complex.ofReal_im, Complex.intCast_im, mul_zero, sub_zero,
              Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.intCast_im,
              Complex.ofReal_im, Complex.intCast_re, mul_zero, zero_mul, add_zero, sub_zero]
            exact ⟨hre_sub, hz.2⟩
          have hper_w := hg₀_per_V₀ hwV₀
          have hsub_eq : z - ((n₀ - 1 : ℤ) : ℂ) * L = (z - (n₀ : ℂ) * L) + L := by
            push_cast; ring
          simp only [g, hn_eq, hsub_eq, hper_w]
      · set B : Set ℂ :=
          Set.Ioo ((n₀ : ℝ) * L) (((n₀ + 1 : ℤ) : ℝ) * L) ×ℂ Set.Ioo (-2 * δ) (2 * δ)
        have hB_open : IsOpen B := isOpen_Ioo.reProdIm isOpen_Ioo
        have hz₀B : z₀ ∈ B := by
          rw [Complex.mem_reProdIm, Set.mem_Ioo]
          push_cast
          exact ⟨⟨by linarith, by linarith [hw₀_mem.2]⟩, him_Ioo⟩
        filter_upwards [hB_open.mem_nhds hz₀B] with z hz
        rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hz
        have hn_eq : toIcoDiv hL 0 z.re = n₀ := by
          rw [toIcoDiv_eq_iff, zero_add, zsmul_eq_mul]
          push_cast at hz
          exact ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
        simp only [g, hn_eq]
    have hw₀U₀ : z₀ - (n₀ : ℂ) * L ∈ U₀ := by
      rw [Complex.mem_reProdIm, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.intCast_re, Complex.ofReal_im, Complex.intCast_im, mul_zero, sub_zero,
        Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.intCast_im,
        Complex.ofReal_im, Complex.intCast_re, mul_zero, zero_mul, add_zero, sub_zero,
        Set.mem_Ioo]
      exact ⟨⟨by linarith [hw₀_mem.1], by linarith [hw₀_mem.2]⟩, him_Ioo⟩
    have hdiff_shift : DifferentiableAt ℂ (fun z ↦ g₀ (z - (n₀ : ℂ) * L)) z₀ :=
      ((hg₀_an _ (hU₀W hw₀U₀)).differentiableAt).comp z₀
        (differentiableAt_id.sub (differentiableAt_const _))
    exact (hdiff_shift.congr_of_eventuallyEq hg_loc).differentiableWithinAt
  -- Bound `g` on the closed strip `{z : |z.im| ≤ δ}` via `[-L, 2L] × [-δ, δ]`.
  set R : Set ℂ := Set.Icc (-L) (2 * L) ×ℂ Set.Icc (-δ) δ
  have hR_comp : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  have hR_sub : R ⊆ W := fun z hz ↦ by
    rw [Complex.mem_reProdIm, Set.mem_Icc, Set.mem_Icc] at hz
    exact hrect_sub hz.1 (abs_le.mpr ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩)
  obtain ⟨M, hM⟩ := hR_comp.exists_bound_of_continuousOn
    (hg₀_an.differentiableOn.continuousOn.mono hR_sub)
  have h0R : (0 : ℂ) ∈ R := by
    rw [Complex.mem_reProdIm, Complex.zero_re, Complex.zero_im, Set.mem_Icc, Set.mem_Icc]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hM0 : 0 ≤ M := (norm_nonneg (g₀ 0)).trans (hM 0 h0R)
  refine ⟨δ, hδ, M, hM0, g, hg_diff, hg_per, hg_real, fun z hz ↦ ?_⟩
  change |z.im| ≤ δ at hz
  set n : ℤ := toIcoDiv hL 0 z.re
  set w : ℂ := z - (n : ℂ) * L
  have hw_mem : w.re ∈ Set.Ico 0 L := by
    have h := toIcoDiv_eq_iff (hp := hL) (a := (0 : ℝ)) (b := z.re) (n := n)
    have hre : w.re = z.re - (n : ℝ) * L := by simp [w]
    rw [hre]
    simpa [n, zsmul_eq_mul] using h.mp rfl
  have hwR : w ∈ R := by
    rw [Complex.mem_reProdIm, Set.mem_Icc, Set.mem_Icc]
    have him : w.im = z.im := by simp [w]
    rw [him]
    exact ⟨⟨by linarith [hw_mem.1], by linarith [hw_mem.2]⟩, abs_le.mp hz⟩
  exact hM w hwR

/-- **Exponential decay of Fourier coefficients of real-analytic periodic functions.** If
$f \colon \mathbb{R} \to \mathbb{C}$ is $L$-periodic ($L > 0$) and real-analytic on $\mathbb{R}$,
then there exist $M \ge 0$ and $\delta > 0$ such that
$\|\hat{f}(k)\| \le M e^{-2\pi |k| \delta / L}$ for all $k \in \mathbb{Z}$. -/
theorem exists_exp_decay_fourierCoeff_of_analyticOnNhd_periodic
    {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ} (hper : Function.Periodic f L)
    (hf : AnalyticOnNhd ℝ f Set.univ) :
    ∃ M ≥ (0 : ℝ), ∃ δ > (0 : ℝ), ∀ k : ℤ,
      ‖AddCircle.fourierCoeff (hT :=
        ⟨hL⟩) hper.lift k‖ ≤ M * Real.exp (-2 * Real.pi * |k| * δ / L) := by
  obtain ⟨δ, hδ, M, hM0, g, hg_diff, hg_per, hg_real, hg_bound⟩ :=
    exists_strip_holomorphic_of_analyticOnNhd_periodic hL hper hf
  have hFact : Fact (0 < L) := ⟨hL⟩
  refine ⟨M, hM0, δ, hδ, fun k ↦ ?_⟩
  have hdecay := TauCeti.norm_fourierCoeff_le_of_differentiableOn_strip (T := L) hδ.le
    (f := hper.lift) (g := g) (fun x ↦ (hg_real x).symm) (fun z _ ↦ hg_per z) hg_diff hg_bound k
  have hexp : -(2 * Real.pi * |(k : ℝ)| * δ / L) =
      -2 * Real.pi * ((|k| : ℤ) : ℝ) * δ / L := by
    rw [Int.cast_abs]
    ring
  simpa only [hexp] using hdecay

end HolomorphicExtensionAndDecay

section PoissonAliasingAndConvergence

/-- **Poisson aliasing identity for the periodic trapezoidal rule (`HasSum` form).** For $L > 0$,
$N \ge 1$, and $f \colon \mathbb{R} \to \mathbb{C}$ real-analytic and $L$-periodic, the quadrature
error $I_N(f) - \int_0^L f(x)\,dx$ is the sum of the aliased Fourier coefficients
$L \sum_{m \ne 0} \hat{f}(m N)$. -/
theorem hasSum_trapezoidalIntegral_sub_integral
    {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) {f : ℝ → ℂ}
    (hper : Function.Periodic f L) (hf : AnalyticOnNhd ℝ f Set.univ) :
    HasSum
      (fun m : ℤ ↦ if m = 0 then (0 : ℂ) else
        (L : ℂ) * AddCircle.fourierCoeff (hT := ⟨hL⟩) hper.lift (m * N))
      (trapezoidalIntegral L N f - ∫ x in (0 : ℝ)..L, f x) := by
  obtain ⟨M, _, δ, hδ, hc_bound⟩ :=
    exists_exp_decay_fourierCoeff_of_analyticOnNhd_periodic hL hper hf
  set c : ℤ → ℂ := fun k ↦ AddCircle.fourierCoeff (hT := ⟨hL⟩) hper.lift k
  have hFact : Fact (0 < L) := ⟨hL⟩
  set r : ℝ := Real.exp (-2 * Real.pi * δ / L)
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := by
    have hnum : -2 * Real.pi * δ < 0 := by nlinarith [Real.pi_pos, hδ]
    exact Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos hnum hL)
  have hgeom : Summable (fun n : ℕ ↦ M * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left M
  have hnorm_summ : Summable (fun k : ℤ ↦ ‖c k‖) := by
    refine Summable.of_nat_of_neg ?_ ?_
    · refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      refine (hc_bound n).trans_eq ?_
      dsimp only [r]
      rw [← Real.exp_natCast_mul]
      congr 2
      rw [Int.cast_abs, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
      ring
    · refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      refine (hc_bound (-n)).trans_eq ?_
      dsimp only [r]
      rw [← Real.exp_natCast_mul]
      congr 2
      rw [Int.cast_abs, Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
      ring
  have hc_summ : Summable c := hnorm_summ.of_norm
  let F : C(AddCircle L, ℂ) := ⟨hper.lift, continuous_coinduced_dom.mpr hf.continuous⟩
  have hF_coeff : AddCircle.fourierCoeff F = c := rfl
  have hpt : ∀ x : ℝ,
      HasSum (fun k : ℤ ↦ c k * Complex.exp (2 * Real.pi * Complex.I * k * x / L)) (f x) := by
    intro x
    have hsum := AddCircle.hasSum_fourier_series_apply_of_summable
      (hF_coeff.symm ▸ hc_summ) (x : AddCircle L)
    have hFx : F (x : AddCircle L) = f x := hper.lift_coe x
    rw [hFx] at hsum
    refine hsum.congr_fun fun k ↦ ?_
    rw [smul_eq_mul, AddCircle.fourier_coe_apply, hF_coeff]
  have hsum_range : HasSum
      (fun k : ℤ ↦ ∑ j ∈ Finset.range N,
        c k * Complex.exp (2 * Real.pi * Complex.I * k * (((j : ℝ) * (L / N) : ℝ) : ℂ) / L))
      (∑ j ∈ Finset.range N, f ((j : ℝ) * (L / N))) :=
    hasSum_sum fun j _ ↦ hpt ((j : ℝ) * (L / N))
  have hsum_trap : HasSum
      (fun k : ℤ ↦ if (N : ℤ) ∣ k then (L : ℂ) * c k else 0)
      (trapezoidalIntegral L N f) := by
    have hmul := hsum_range.mul_left (L / N : ℂ)
    rw [← trapezoidalIntegral_def] at hmul
    refine hmul.congr_fun fun k ↦ ?_
    have h1 : (L / N : ℂ) * ∑ j ∈ Finset.range N,
          c k * Complex.exp (2 * Real.pi * Complex.I * k * (((j : ℝ) * (L / N) : ℝ) : ℂ) / L) =
        c k * trapezoidalIntegral L N
          (fun x ↦ Complex.exp (2 * Real.pi * Complex.I * k * x / L)) := by
      rw [trapezoidalIntegral_def]
      simp_rw [← Finset.mul_sum]
      ring
    rw [h1, trapezoidalIntegral_cexp hL hN k]
    split_ifs <;> ring
  -- Reindex along `m ↦ m * N` and subtract the `m = 0` integral term `L * c 0`.
  have hinj : Function.Injective (fun m : ℤ ↦ m * (N : ℤ)) :=
    mul_left_injective₀ (Int.natCast_ne_zero.mpr hN.ne')
  have hsum_sub : HasSum (fun m : ℤ ↦ (L : ℂ) * c (m * N)) (trapezoidalIntegral L N f) := by
    have hcomp : ((fun k : ℤ ↦ if (N : ℤ) ∣ k then (L : ℂ) * c k else (0 : ℂ)) ∘
        (fun m : ℤ ↦ m * (N : ℤ))) = fun m : ℤ ↦ (L : ℂ) * c (m * N) := by
      ext m
      simp [dvd_mul_left]
    rw [← hcomp, hinj.hasSum_iff]
    · exact hsum_trap
    · intro k hk
      have hndvd : ¬ (N : ℤ) ∣ k := by
        rintro ⟨m, rfl⟩
        exact hk ⟨m, mul_comm m N⟩
      rw [ite_eq_right_iff]
      intro hd
      exact False.elim (hndvd hd)
  have hint : ∫ x in (0 : ℝ)..L, f x = (L : ℂ) * c 0 := by
    have hfc0 := AddCircle.fourierCoeff_eq_intervalIntegral F 0 0
    rw [hF_coeff, zero_add, neg_zero] at hfc0
    have hint_eq : ∫ x in (0 : ℝ)..L, AddCircle.fourier (T :=
        L) 0 (x : AddCircle L) • F (x : AddCircle L) =
        ∫ x in (0 : ℝ)..L, f x := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [AddCircle.fourier_zero, one_smul]
      exact hper.lift_coe x
    rw [hint_eq, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one] at hfc0
    have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    rw [hfc0]
    field_simp
  rw [hint]
  have h0 : HasSum (fun m : ℤ ↦ if m = 0 then (L : ℂ) * c 0 else 0) ((L : ℂ) * c 0) :=
    hasSum_ite_eq (0 : ℤ) ((L : ℂ) * c 0)
  change HasSum (fun m : ℤ ↦ if m = 0 then (0 : ℂ) else (L : ℂ) * c (m * N))
    (trapezoidalIntegral L N f - (L : ℂ) * c 0)
  refine (hsum_sub.sub h0).congr_fun fun m ↦ ?_
  by_cases hm : m = 0
  · subst hm; simp
  · simp [hm]

/-- **Poisson aliasing identity for the periodic trapezoidal rule.** For $L > 0$, $N \ge 1$, and
$f \colon \mathbb{R} \to \mathbb{C}$ real-analytic and $L$-periodic,
\[
  I_N(f) - \int_0^L f(x)\,dx = \sum_{m \in \mathbb{Z} \setminus \{0\}} L \hat{f}(m N).
\] -/
theorem trapezoidalIntegral_sub_integral_eq_tsum
    {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) {f : ℝ → ℂ}
    (hper : Function.Periodic f L) (hf : AnalyticOnNhd ℝ f Set.univ) :
    trapezoidalIntegral L N f - ∫ x in (0 : ℝ)..L, f x =
      ∑' m : ℤ, if m = 0 then (0 : ℂ) else
        (L : ℂ) * AddCircle.fourierCoeff (hT := ⟨hL⟩) hper.lift (m * N) :=
  (hasSum_trapezoidalIntegral_sub_integral hL hN hper hf).tsum_eq.symm

/-- Centered counterpart of `Fourier.trapezoidalIntegral_sub_integral_eq_tsum`. -/
theorem trapezoidalIntegralCentered_sub_integral_eq_tsum
    {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) {f : ℝ → ℂ}
    (hper : Function.Periodic f L) (hf : AnalyticOnNhd ℝ f Set.univ) :
    trapezoidalIntegralCentered L N f - ∫ x in (0 : ℝ)..L, f x =
      ∑' m : ℤ, if m = 0 then (0 : ℂ) else
        (L : ℂ) * AddCircle.fourierCoeff (hT := ⟨hL⟩) hper.lift (m * N) := by
  rw [trapezoidalIntegralCentered_eq_trapezoidalIntegral hper,
    trapezoidalIntegral_sub_integral_eq_tsum hL hN hper hf]

/-- **Exponential convergence of the periodic trapezoidal rule.** If $f \colon \mathbb{R} \to
\mathbb{C}$ is $L$-periodic ($L > 0$) and real-analytic on $\mathbb{R}$, then there exist
$C > 0$ and $a > 0$ such that
\[
  \left\|I_N(f) - \int_0^L f(x)\,dx\right\| < C e^{-a N}
\]
for every $N \ge 1$. -/
theorem exists_exp_convergence_trapezoidalIntegral
    {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ} (hper : Function.Periodic f L)
    (hf : AnalyticOnNhd ℝ f Set.univ) :
    ∃ C > (0 : ℝ), ∃ a > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
      ‖trapezoidalIntegral L N f - ∫ x in (0 : ℝ)..L, f x‖ < C * Real.exp (-a * N) := by
  obtain ⟨M, hM0, δ, hδ, hc_bound⟩ :=
    exists_exp_decay_fourierCoeff_of_analyticOnNhd_periodic hL hper hf
  set a : ℝ := 2 * Real.pi * δ / L
  have ha : 0 < a := by positivity
  set r : ℝ := Real.exp (-a)
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  -- Majorize the aliased tail uniformly across `N ≥ 1` by `w m * exp (-a * N)`.
  set w : ℤ → ℝ := fun m ↦ if m = 0 then 0 else L * M * Real.exp (-a * (|(m : ℝ)| - 1))
  have hw_nonneg : ∀ m : ℤ, 0 ≤ w m := fun m ↦ by
    dsimp only [w]
    split_ifs
    · exact le_rfl
    · positivity
  have hgeom : Summable (fun n : ℕ ↦ L * M * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left (L * M)
  have hnat_summ : Summable (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else L * M * r ^ (n - 1)) := by
    rw [← summable_nat_add_iff 1]
    simpa using hgeom
  have hw_summ : Summable w := by
    refine Summable.of_nat_of_neg ?_ ?_
    · refine hnat_summ.of_nonneg_of_le (fun n ↦ hw_nonneg n) fun n ↦ ?_
      cases n with
      | zero => simp [w]
      | succ k =>
        have hk0 : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
        have habs : |(((k + 1 : ℕ) : ℤ) : ℝ)| = (k : ℝ) + 1 := by
          rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (k + 1)), Nat.cast_add,
            Nat.cast_one]
        simp only [w, hk0, ↓reduceIte, habs, add_sub_cancel_right, Nat.add_sub_cancel, r,
          ← Real.exp_natCast_mul]
        rw [mul_comm (k : ℝ) (-a), ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k)]
    · refine hnat_summ.of_nonneg_of_le (fun n ↦ hw_nonneg (-n)) fun n ↦ ?_
      cases n with
      | zero => simp [w]
      | succ k =>
        have hk0 : (-((k + 1 : ℕ) : ℤ)) ≠ 0 := by omega
        have habs : |((-((k + 1 : ℕ) : ℤ) : ℤ) : ℝ)| = (k : ℝ) + 1 := by
          rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (k + 1)),
            Nat.cast_add, Nat.cast_one]
        simp only [w, hk0, ↓reduceIte, habs, add_sub_cancel_right, Nat.add_sub_cancel, r,
          ← Real.exp_natCast_mul]
        rw [mul_comm (k : ℝ) (-a), ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k)]
  have htsum_nn : 0 ≤ ∑' m : ℤ, w m := tsum_nonneg hw_nonneg
  refine ⟨(∑' m : ℤ, w m) + 1, by linarith, a, ha, fun N hN ↦ ?_⟩
  rw [trapezoidalIntegral_sub_integral_eq_tsum hL hN hper hf]
  set g : ℤ → ℂ := fun m ↦ if m = 0 then (0 : ℂ) else
    (L : ℂ) * AddCircle.fourierCoeff (hT := ⟨hL⟩) hper.lift (m * N)
  have hg_le : ∀ m : ℤ, ‖g m‖ ≤ w m * Real.exp (-a * N) := fun m ↦ by
    by_cases hm : m = 0
    · subst hm; simp [g, w]
    · simp only [g, hm, ↓reduceIte, w, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hL]
      have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
        have hmZ : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
        exact_mod_cast hmZ
      have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hterm := hc_bound (m * N)
      have hNabs : |(N : ℝ)| = N := abs_of_nonneg (Nat.cast_nonneg N)
      have hexp_eq : -2 * Real.pi * ((|m * (N : ℤ)| : ℤ) : ℝ) * δ / L =
          -a * |(m : ℝ)| * N := by
        rw [Int.cast_abs, Int.cast_mul, Int.cast_natCast, abs_mul, hNabs]
        simp only [a]
        ring
      rw [hexp_eq] at hterm
      have hexp_le : Real.exp (-a * |(m : ℝ)| * N) ≤
          Real.exp (-a * (|(m : ℝ)| - 1)) * Real.exp (-a * N) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hprod : a * (|(m : ℝ)| - 1) ≤ a * (|(m : ℝ)| - 1) * N :=
          le_mul_of_one_le_right (mul_nonneg ha.le (sub_nonneg.mpr hm1)) hNR
        linarith
      calc L * ‖AddCircle.fourierCoeff (hT := ⟨hL⟩) hper.lift (m * N)‖
          ≤ L * (M * Real.exp (-a * |(m : ℝ)| * N)) :=
            mul_le_mul_of_nonneg_left hterm hL.le
        _ ≤ L * (M * (Real.exp (-a * (|(m : ℝ)| - 1)) * Real.exp (-a * N))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hM0) hL.le
        _ = (L * M * Real.exp (-a * (|(m : ℝ)| - 1))) * Real.exp (-a * N) := by ring
  have hwN_summ : Summable (fun m : ℤ ↦ w m * Real.exp (-a * N)) :=
    hw_summ.mul_right (Real.exp (-a * N))
  have hg_norm_summ : Summable (fun m : ℤ ↦ ‖g m‖) :=
    hwN_summ.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg_le
  calc ‖∑' m : ℤ, g m‖
      ≤ ∑' m : ℤ, ‖g m‖ := norm_tsum_le_tsum_norm hg_norm_summ
    _ ≤ ∑' m : ℤ, w m * Real.exp (-a * N) :=
        hg_norm_summ.tsum_le_tsum hg_le hwN_summ
    _ = (∑' m : ℤ, w m) * Real.exp (-a * N) := tsum_mul_right
    _ < ((∑' m : ℤ, w m) + 1) * Real.exp (-a * N) :=
        mul_lt_mul_of_pos_right (lt_add_one _) (Real.exp_pos _)

/-- Centered counterpart of `Fourier.exists_exp_convergence_trapezoidalIntegral`. -/
theorem exists_exp_convergence_trapezoidalIntegralCentered
    {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ} (hper : Function.Periodic f L)
    (hf : AnalyticOnNhd ℝ f Set.univ) :
    ∃ C > (0 : ℝ), ∃ a > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
      ‖trapezoidalIntegralCentered L N f - ∫ x in (0 : ℝ)..L, f x‖ < C * Real.exp (-a * N) := by
  simpa only [trapezoidalIntegralCentered_eq_trapezoidalIntegral hper] using
    exists_exp_convergence_trapezoidalIntegral hL hper hf

/-- Real-valued version of `Fourier.exists_exp_convergence_trapezoidalIntegral`. -/
theorem exists_exp_convergence_trapezoidalIntegral_real
    {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ} (hper : Function.Periodic f L)
    (hf : AnalyticOnNhd ℝ f Set.univ) :
    ∃ C > (0 : ℝ), ∃ a > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
      |(L / N) * ∑ j ∈ Finset.range N, f (j * (L / N)) - ∫ x in (0 : ℝ)..L, f x| <
        C * Real.exp (-a * N) := by
  have hperℂ : Function.Periodic (fun x : ℝ ↦ (f x : ℂ)) L := fun x ↦ by
    simp [hper x]
  have hfℂ : AnalyticOnNhd ℝ (fun x : ℝ ↦ (f x : ℂ)) Set.univ := fun x _ ↦
    (Complex.ofRealCLM.analyticAt (f x)).comp (hf x (Set.mem_univ _))
  obtain ⟨C, hC, a, ha, hbound⟩ := exists_exp_convergence_trapezoidalIntegral hL hperℂ hfℂ
  refine ⟨C, hC, a, ha, fun N hN ↦ ?_⟩
  have h := hbound N hN
  rw [trapezoidalIntegral_ofReal, intervalIntegral.integral_ofReal, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-- Centered real-valued version of `Fourier.exists_exp_convergence_trapezoidalIntegralCentered`. -/
theorem exists_exp_convergence_trapezoidalIntegralCentered_real
    {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ} (hper : Function.Periodic f L)
    (hf : AnalyticOnNhd ℝ f Set.univ) :
    ∃ C > (0 : ℝ), ∃ a > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
      |(L / N) * ∑ j ∈ Finset.Ico (-((N : ℤ) / 2)) ((N + 1 : ℤ) / 2), f (j * (L / N)) -
          ∫ x in (0 : ℝ)..L, f x| <
        C * Real.exp (-a * N) := by
  have hperℂ : Function.Periodic (fun x : ℝ ↦ (f x : ℂ)) L := fun x ↦ by
    simp [hper x]
  have hfℂ : AnalyticOnNhd ℝ (fun x : ℝ ↦ (f x : ℂ)) Set.univ := fun x _ ↦
    (Complex.ofRealCLM.analyticAt (f x)).comp (hf x (Set.mem_univ _))
  obtain ⟨C, hC, a, ha, hbound⟩ :=
    exists_exp_convergence_trapezoidalIntegralCentered hL hperℂ hfℂ
  refine ⟨C, hC, a, ha, fun N hN ↦ ?_⟩
  have h := hbound N hN
  rw [trapezoidalIntegralCentered_ofReal, intervalIntegral.integral_ofReal, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at h
  exact h

end PoissonAliasingAndConvergence

section Witnesses

/-- **Active quadrature and aliasing witness for $f(x) = \cos(2\pi x)$ on $[0, 1]$.**
For every $N \ge 2$, the $N$-point periodic trapezoidal rule integrates $\cos(2\pi x)$ over
$[0, 1]$ to its exact value $0$, whereas at $N = 1$ aliasing of the frequencies $\pm 1$ produces
$I_1(\cos(2\pi \cdot)) = 1 \ne 0$. -/
theorem trapezoidalIntegral_cos_witness :
    (∀ N : ℕ, 2 ≤ N →
      trapezoidalIntegral 1 N (fun x : ℝ ↦ Complex.cos (2 * Real.pi * x)) =
        ∫ x in (0 : ℝ)..1, Complex.cos (2 * Real.pi * x)) ∧
    trapezoidalIntegral 1 1 (fun x : ℝ ↦ Complex.cos (2 * Real.pi * x)) = 1 ∧
    ∫ x in (0 : ℝ)..1, Complex.cos (2 * Real.pi * x) = (0 : ℂ) ∧
    trapezoidalIntegral 1 1 (fun x : ℝ ↦ Complex.cos (2 * Real.pi * x)) ≠
      ∫ x in (0 : ℝ)..1, Complex.cos (2 * Real.pi * x) := by
  have hint : ∫ x in (0 : ℝ)..1, Complex.cos (2 * Real.pi * x) = (0 : ℂ) := by
    have hcoe : (fun x : ℝ ↦ Complex.cos (2 * Real.pi * x)) =
        fun x : ℝ ↦ ((Real.cos (2 * Real.pi * x) : ℝ) : ℂ) := funext fun x ↦ by
      rw [Complex.ofReal_cos]
      push_cast
      rfl
    rw [hcoe, intervalIntegral.integral_ofReal]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hreal : ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * x) = 0 := by
      have h := intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ Real.cos u) h2pi
        (a := 0) (b := 1)
      rw [mul_zero, mul_one, integral_cos, Real.sin_two_pi, Real.sin_zero, sub_zero, smul_zero] at h
      exact h
    rw [hreal, Complex.ofReal_zero]
  have hcos_eq : (fun x : ℝ ↦ Complex.cos (2 * Real.pi * x)) =
      (1 / 2 : ℂ) • (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (1 : ℤ) * x / 1)) +
      (1 / 2 : ℂ) • (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (-1 : ℤ) * x / 1)) := by
    ext x
    rw [Complex.cos, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have h1 : (2 * (Real.pi : ℂ) * (x : ℂ)) * Complex.I =
        2 * Real.pi * Complex.I * (1 : ℤ) * x / 1 := by
      push_cast; ring
    have h2 : -(2 * (Real.pi : ℂ) * (x : ℂ)) * Complex.I =
        2 * Real.pi * Complex.I * (-1 : ℤ) * x / 1 := by
      push_cast; ring
    rw [h1, h2]
    ring
  have htrap : ∀ {N : ℕ}, 0 < N →
      trapezoidalIntegral 1 N (fun x : ℝ ↦ Complex.cos (2 * Real.pi * x)) =
        (if (N : ℤ) ∣ 1 then (1 / 2 : ℂ) else 0) +
        (if (N : ℤ) ∣ -1 then (1 / 2 : ℂ) else 0) := by
    intro N hN
    have hc1 := trapezoidalIntegral_cexp zero_lt_one hN 1
    have hc2 := trapezoidalIntegral_cexp zero_lt_one hN (-1)
    simp only [Complex.ofReal_one] at hc1 hc2
    rw [hcos_eq, trapezoidalIntegral_add, trapezoidalIntegral_smul, trapezoidalIntegral_smul,
      hc1, hc2]
    split_ifs <;> simp [smul_eq_mul]
  have h1 : trapezoidalIntegral 1 1 (fun x : ℝ ↦ Complex.cos (2 * Real.pi * x)) = 1 := by
    rw [htrap one_pos]
    norm_num
  refine ⟨fun N hN ↦ ?_, h1, hint, ?_⟩
  · rw [htrap (by omega), hint]
    have hnd1 : ¬ ((N : ℤ) ∣ 1) := fun h ↦ by
      have hle := Int.le_of_dvd one_pos h
      omega
    have hnd2 : ¬ ((N : ℤ) ∣ -1) := fun h ↦ hnd1 (Int.dvd_neg.mp h)
    simp [hnd1, hnd2]
  · rw [h1, hint]
    exact one_ne_zero

end Witnesses

end Fourier
