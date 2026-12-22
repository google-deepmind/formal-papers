/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Effective Perron formula for shifted Dirichlet series

This module extends the arithmetic Perron formula of
`TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula` to shifted Dirichlet series
`w ↦ LSeries a (s + w)` and proves quantitative finite-height error bounds for both non-integer
and integer cutoffs under standard Lean axioms, following Titchmarsh's effective Perron lemma.

For a coefficient sequence `a : ℕ → ℂ`, a complex shift `s : ℂ`, a real abscissa `c > 0`, a
cutoff `x > 0`, and a truncation height `T > 0`, `PaperLib.LSeries.perronIntegral a s x c T`
represents `(2πi)⁻¹ ∫_{c - iT}^{c + iT} L(a, s + w) (x ^ w / w) dw`, parameterized by
`w = c + i t`.

## Main declarations

* `PaperLib.LSeries.perronIntegral`, `PaperLib.LSeries.perronIntegral_def`,
  `PaperLib.LSeries.perronIntegral_height_zero`, `PaperLib.LSeries.perronIntegral_zero`:
  the truncated shifted Perron integral and its defining and boundary identities.
* `PaperLib.LSeries.LSeries_term_LSeries_term`, `PaperLib.LSeries.LSeries_LSeries_term`,
  `PaperLib.LSeries.LSeriesSummable_LSeries_term_iff`:
  shift identities reducing `LSeries a (s + w)` to `LSeries (LSeries.term a s) w`.
* `PaperLib.LSeries.perronIntegral_eq_tsum`:
  termwise expansion of the shifted Perron integral in terms of `TauCeti.truncatedPerronKernel`.
* `PaperLib.LSeries.Ico_one_ceil_eq_Icc_floor`, `PaperLib.LSeries.Ico_one_eq_Icc_sub_one`:
  rewrite helpers converting `Finset.Ico 1 ⌈x⌉₊` and `Finset.Ico 1 N` to inclusive intervals.
* `PaperLib.LSeries.norm_truncatedPerronKernel_one_sub_half_le`:
  endpoint kernel bound `‖truncatedPerronKernel 1 c T - 1 / 2‖ ≤ c / (π * T)`.
* `PaperLib.LSeries.norm_perronIntegral_sub_sum_le`,
  `PaperLib.LSeries.norm_perronIntegral_sub_sum_le_div_log`,
  `PaperLib.LSeries.norm_perronIntegral_sub_sum_nat_le`:
  base series error bounds for off-integer and integer cutoffs.
* `PaperLib.LSeries.effectivePerron_nonInt_raw`, `PaperLib.LSeries.effectivePerron_nonInt`,
  `PaperLib.LSeries.effectivePerron_nat_raw`, `PaperLib.LSeries.effectivePerron_nat`:
  quantitative effective Perron bounds under a monotone coefficient majorant `‖a n‖ ≤ C₁ * ψ n`
  and absolute convergence on `Re w = s.re + c > 1`.

## References

* E. C. Titchmarsh, revised by D. R. Heath-Brown, *The Theory of the Riemann Zeta-Function*,
  2nd ed., Oxford University Press, 1986, Chapter III, Lemma 3.12, ISBN `0-19-853369-1`.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed.,
  Graduate Studies in Mathematics **163**, American Mathematical Society, 2015,
  `doi:10.1090/gsm/163`.
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*,
  Cambridge University Press, 2006, `doi:10.1017/cbo9780511618314`.
* Brian Diaz, Pascal Normanyo, *Dirichlet Series and Asymptotics for Generalized Legendre
  Factorials*, arXiv:2603.13720 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.LSeries

open Complex Filter MeasureTheory TauCeti Topology

open scoped Real

/-! ### Shifted Perron integral and `LSeries` shift identities -/

/-- The truncated shifted Perron integral
`(2πi)⁻¹ ∫_{c - iT}^{c + iT} L(a, s + w) (x ^ w / w) dw`, parameterized by `w = c + i t`
for `t ∈ [-T, T]`. -/
noncomputable def perronIntegral (a : ℕ → ℂ) (s : ℂ) (x c T : ℝ) : ℂ :=
  ((2 * π : ℝ) : ℂ)⁻¹ *
    ∫ t in -T..T, LSeries a (s + ((c : ℂ) + t * I)) * perronIntegrand x c t

/-- Defining equation of `PaperLib.LSeries.perronIntegral`. -/
theorem perronIntegral_def (a : ℕ → ℂ) (s : ℂ) (x c T : ℝ) :
    perronIntegral a s x c T =
      ((2 * π : ℝ) : ℂ)⁻¹ *
        ∫ t in -T..T, LSeries a (s + ((c : ℂ) + t * I)) * perronIntegrand x c t := by
  rfl

/-- At zero truncation height the shifted Perron integral vanishes. -/
@[simp]
theorem perronIntegral_height_zero (a : ℕ → ℂ) (s : ℂ) (x c : ℝ) :
    perronIntegral a s x c 0 = 0 := by
  simp [perronIntegral_def]

/-- At cutoff `0` the shifted Perron integral vanishes. -/
@[simp]
theorem perronIntegral_zero (a : ℕ → ℂ) (s : ℂ) (c T : ℝ) :
    perronIntegral a s 0 c T = 0 := by
  simp [perronIntegral_def]

/-- Shifting the coefficients of an `L`-series by `s` shifts the argument by `s` termwise. -/
@[scoped simp]
theorem LSeries_term_LSeries_term (a : ℕ → ℂ) (s w : ℂ) (n : ℕ) :
    LSeries.term (LSeries.term a s) w n = LSeries.term a (s + w) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn,
      div_div, ← Complex.cpow_add s w (Nat.cast_ne_zero.mpr hn)]

/-- Shifting the coefficients of an `L`-series by `s` evaluates the `L`-series at `s + w`. -/
@[scoped simp]
theorem LSeries_LSeries_term (a : ℕ → ℂ) (s w : ℂ) :
    LSeries (LSeries.term a s) w = LSeries a (s + w) :=
  tsum_congr fun n ↦ LSeries_term_LSeries_term a s w n

/-- Absolute convergence of the shifted `L`-series at `w` is equivalent to absolute convergence
of the original `L`-series at `s + w`. -/
@[scoped simp]
theorem LSeriesSummable_LSeries_term_iff (a : ℕ → ℂ) (s w : ℂ) :
    LSeriesSummable (LSeries.term a s) w ↔ LSeriesSummable a (s + w) :=
  summable_congr fun n ↦ LSeries_term_LSeries_term a s w n

private theorem lSeriesSummable_term_of_real_add {a : ℕ → ℂ} {s : ℂ} {c : ℝ}
    (hsum : LSeriesSummable a ((s.re + c : ℝ) : ℂ)) :
    LSeriesSummable (LSeries.term a s) (c : ℂ) := by
  rw [LSeriesSummable_LSeries_term_iff]
  exact (LSeriesSummable_iff_of_re_eq_re (by simp)).mpr hsum

/-- Termwise expansion of `PaperLib.LSeries.perronIntegral` as a series of truncated Perron kernels
weighted by `LSeries.term a s n`. -/
theorem perronIntegral_eq_tsum {a : ℕ → ℂ} {s : ℂ} {x c T : ℝ}
    (hx : 0 < x) (hc : 0 < c) (hT : 0 ≤ T)
    (hsum : LSeriesSummable a ((s.re + c : ℝ) : ℂ)) :
    perronIntegral a s x c T =
      ∑' n : ℕ, LSeries.term a s n * truncatedPerronKernel (x / n) c T := by
  rw [perronIntegral_def]
  have hfn : (fun t : ℝ ↦ LSeries a (s + ((c : ℂ) + t * I)) * perronIntegrand x c t) =
      fun t : ℝ ↦ LSeries (LSeries.term a s) ((c : ℂ) + t * I) * perronIntegrand x c t := by
    ext t
    rw [LSeries_LSeries_term]
  rw [hfn]
  exact truncatedPerron_LSeries hx hc hT (lSeriesSummable_term_of_real_add hsum)

/-! ### Index interval rewrite helpers -/

/-- When `x > 0` is not a natural number, `Finset.Ico 1 ⌈x⌉₊` coincides with `Finset.Icc 1 ⌊x⌋₊`. -/
theorem Ico_one_ceil_eq_Icc_floor {x : ℝ} (hx : 0 < x) (hnot : ∀ m : ℕ, (m : ℝ) ≠ x) :
    Finset.Ico 1 ⌈x⌉₊ = Finset.Icc 1 ⌊x⌋₊ := by
  ext n
  simp only [Finset.mem_Ico, Finset.mem_Icc, Nat.lt_ceil, Nat.le_floor_iff hx.le]
  exact and_congr_right fun _ ↦ ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle (hnot n)⟩

/-- For every natural number `N`, `Finset.Ico 1 N` coincides with `Finset.Icc 1 (N - 1)`. -/
theorem Ico_one_eq_Icc_sub_one (N : ℕ) :
    Finset.Ico 1 N = Finset.Icc 1 (N - 1) := by
  ext n
  simp only [Finset.mem_Ico, Finset.mem_Icc]
  omega

/-! ### Endpoint kernel bound and base Perron error bounds -/

private theorem arctan_le_self {y : ℝ} (hy : 0 ≤ y) : Real.arctan y ≤ y := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ u - Real.arctan u) (1 - (1 + t ^ 2)⁻¹) t := by
    intro t
    have h := (hasDerivAt_id' t).fun_sub (Real.hasDerivAt_arctan t)
    simpa [one_div] using h
  have hmono : Monotone fun u : ℝ ↦ u - Real.arctan u :=
    monotone_of_deriv_nonneg (fun t ↦ (hderiv t).differentiableAt) fun t ↦ by
      rw [(hderiv t).deriv]
      have hge : (1 : ℝ) ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
      have hinv : (1 + t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
      linarith
  have h0 := hmono hy
  simp only [Real.arctan_zero, sub_zero] at h0
  linarith

/-- Quantitative error bound for the truncated Perron kernel at the endpoint `x = 1`:
for `c > 0` and `T > 0`, `‖truncatedPerronKernel 1 c T - 1 / 2‖ ≤ c / (π * T)`. -/
theorem norm_truncatedPerronKernel_one_sub_half_le {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    ‖truncatedPerronKernel 1 c T - 1 / 2‖ ≤ c / (π * T) := by
  have hcomp : Real.arctan (c / T) = π / 2 - Real.arctan (T / c) := by
    rw [← inv_div T c, Real.arctan_inv_of_pos (div_pos hT hc)]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hsub : truncatedPerronKernel 1 c T - 1 / 2 =
      ((-(π⁻¹ * Real.arctan (c / T)) : ℝ) : ℂ) := by
    rw [truncatedPerronKernel_one hc.ne']
    have hr : π⁻¹ * Real.arctan (T / c) - 1 / 2 = -(π⁻¹ * Real.arctan (c / T)) := by
      rw [hcomp]
      field_simp
      ring
    have hcast : ((π⁻¹ * Real.arctan (T / c) : ℝ) : ℂ) - 1 / 2 =
        ((π⁻¹ * Real.arctan (T / c) - 1 / 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, hr]
  rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le)
      (Real.arctan_nonneg.mpr (div_pos hc hT).le))]
  calc π⁻¹ * Real.arctan (c / T)
      ≤ π⁻¹ * (c / T) := by gcongr; exact arctan_le_self (div_pos hc hT).le
    _ = c / (π * T) := by ring

private theorem norm_term_mul_kernelError_eq (a : ℕ → ℂ) (s : ℂ) {x : ℝ} (hx : 0 ≤ x)
    (c T : ℝ) (n : ℕ) :
    ‖LSeries.term a s n‖ * ((x / n) ^ c / (π * T * |Real.log (x / n)|)) =
      (x ^ c / (π * T)) *
        (‖LSeries.term a ((s.re + c : ℝ) : ℂ) n‖ / |Real.log (x / n)|) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq, ite_eq_right hn, ite_eq_right hn,
      Complex.ofReal_re, Real.div_rpow hx hn_pos.le, Real.rpow_add hn_pos]
    ring

/-- Base finite-height Perron error bound for a shifted Dirichlet series off the support
endpoints: `‖perronIntegral a s x c T - ∑_{1 ≤ n < x} a n / n ^ s‖` is bounded by the series of
termwise smoothed-step kernel errors. -/
theorem norm_perronIntegral_sub_sum_le {a : ℕ → ℂ} {s : ℂ} {x c T : ℝ}
    (hx : 0 < x) (hc : 0 < c) (hT : 0 < T)
    (hoff : ∀ n : ℕ, a n ≠ 0 → x ≠ n)
    (hsum : LSeriesSummable a ((s.re + c : ℝ) : ℂ)) :
    ‖perronIntegral a s x c T - ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, LSeries.term a s n‖
      ≤ ∑' n : ℕ, ‖LSeries.term a s n‖ * ((x / n) ^ c / (π * T * |Real.log (x / n)|)) := by
  have hoff' : ∀ n : ℕ, LSeries.term a s n ≠ 0 → x ≠ n := by
    intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · exact absurd (LSeries.term_zero a s) hn
    · apply hoff n
      intro ha0
      apply hn
      rw [LSeries.term_of_ne_zero hn0, ha0, zero_div]
  have hfn : (fun t : ℝ ↦ LSeries a (s + ((c : ℂ) + t * I)) * perronIntegrand x c t) =
      fun t : ℝ ↦ LSeries (LSeries.term a s) ((c : ℂ) + t * I) * perronIntegrand x c t := by
    ext t
    rw [LSeries_LSeries_term]
  rw [perronIntegral_def, hfn]
  exact norm_truncatedPerron_LSeries_sub_sum_le hx hc hT hoff'
    (lSeriesSummable_term_of_real_add hsum)

/-- Factored form of `PaperLib.LSeries.norm_perronIntegral_sub_sum_le` pulling out `x ^ c / (π * T)`
and combining `n ^ s.re` with `n ^ c` into `LSeries.term a ((s.re + c : ℝ) : ℂ) n`. -/
theorem norm_perronIntegral_sub_sum_le_div_log {a : ℕ → ℂ} {s : ℂ} {x c T : ℝ}
    (hx : 0 < x) (hc : 0 < c) (hT : 0 < T)
    (hoff : ∀ n : ℕ, a n ≠ 0 → x ≠ n)
    (hsum : LSeriesSummable a ((s.re + c : ℝ) : ℂ)) :
    ‖perronIntegral a s x c T - ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, LSeries.term a s n‖
      ≤ (x ^ c / (π * T)) *
        ∑' n : ℕ, ‖LSeries.term a ((s.re + c : ℝ) : ℂ) n‖ / |Real.log (x / n)| := by
  refine (norm_perronIntegral_sub_sum_le hx hc hT hoff hsum).trans_eq ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun n ↦ norm_term_mul_kernelError_eq a s hx.le c T n

private theorem log_two_le_abs_log_div_of_far {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hfar : y ≤ x / 2 ∨ 2 * x ≤ y) :
    Real.log 2 ≤ |Real.log (x / y)| := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases hfar with hle | hge
  · have h2 : 2 ≤ x / y := (le_div_iff₀ hy).2 (by linarith)
    have hlog : Real.log 2 ≤ Real.log (x / y) := Real.log_le_log two_pos h2
    rw [abs_of_pos (lt_of_lt_of_le hlog2 hlog)]
    exact hlog
  · have hhalf : x / y ≤ 1 / 2 := (div_le_iff₀ hy).2 (by linarith)
    have hlog : Real.log (x / y) ≤ Real.log (1 / 2) := Real.log_le_log (div_pos hx hy) hhalf
    rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at hlog
    rw [abs_of_nonpos (by linarith)]
    linarith

private theorem summable_kernelError_ite {a : ℕ → ℂ} {s : ℂ} {x c T : ℝ}
    (hx : 0 < x) (hT : 0 < T) (hsum : LSeriesSummable a ((s.re + c : ℝ) : ℂ)) (N : ℕ) :
    Summable fun n : ℕ ↦ if n = N then (0 : ℝ) else
      ‖LSeries.term a s n‖ * ((x / n) ^ c / (π * T * |Real.log (x / n)|)) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hg : Summable fun n : ℕ ↦
      (x ^ c / (π * Real.log 2 * T)) * ‖LSeries.term a ((s.re + c : ℝ) : ℂ) n‖ :=
    hsum.norm.mul_left _
  refine Summable.of_norm_bounded_eventually_nat hg ?_
  filter_upwards [Filter.eventually_ge_atTop ⌈2 * x⌉₊, Filter.eventually_gt_atTop 0] with n hn hn0
  split_ifs with hN
  · rw [norm_zero]
    positivity
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn0
    have hfar : Real.log 2 ≤ |Real.log (x / n)| :=
      log_two_le_abs_log_div_of_far hx hn_pos (Or.inr (Nat.ceil_le.1 hn))
    rw [Real.norm_of_nonneg (by positivity), norm_term_mul_kernelError_eq a s hx.le c T n]
    have hbound : (x ^ c / (π * T)) *
        (‖LSeries.term a ((s.re + c : ℝ) : ℂ) n‖ / |Real.log (x / n)|) ≤
        (x ^ c / (π * T)) * (‖LSeries.term a ((s.re + c : ℝ) : ℂ) n‖ / Real.log 2) := by
      gcongr
    exact hbound.trans_eq (by ring)

/-- Base finite-height Perron error bound at a positive integer cutoff `N`: comparing
`PaperLib.LSeries.perronIntegral a s N c T` with
`(∑_{1 ≤ n < N} a n / n ^ s) + (a N / N ^ s) / 2` splits off the endpoint error
`‖LSeries.term a s N‖ * (c / (π * T))` from the off-endpoint kernel error series. -/
theorem norm_perronIntegral_sub_sum_nat_le {a : ℕ → ℂ} {s : ℂ} {N : ℕ}
    (hN : 0 < N) {c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    (hsum : LSeriesSummable a ((s.re + c : ℝ) : ℂ)) :
    ‖perronIntegral a s N c T
        - ((∑ n ∈ Finset.Ico 1 N, LSeries.term a s n) + LSeries.term a s N / 2)‖
      ≤ ‖LSeries.term a s N‖ * (c / (π * T))
        + ∑' n : ℕ, if n = N then 0 else
            ‖LSeries.term a s n‖ * (((N : ℝ) / n) ^ c / (π * T * |Real.log ((N : ℝ) / n)|)) := by
  have hx : (0 : ℝ) < N := Nat.cast_pos.2 hN
  let f := LSeries.term a s
  let D : ℕ → ℂ := fun n ↦
    f n * truncatedPerronKernel ((N : ℝ) / n) c T - f n * perronStep ((N : ℝ) / n)
  let M₁ : ℕ → ℝ := fun n ↦ if n = N then ‖f N‖ * (c / (π * T)) else 0
  let M₂ : ℕ → ℝ := fun n ↦ if n = N then 0 else
    ‖f n‖ * (((N : ℝ) / n) ^ c / (π * T * |Real.log ((N : ℝ) / n)|))
  have hM₁ : Summable M₁ := summable_of_ne_finset_zero (s := {N}) fun n hn ↦ by
    simp only [Finset.mem_singleton] at hn
    simp [M₁, hn]
  have hM₂ : Summable M₂ := summable_kernelError_ite hx hT hsum N
  have hM : Summable fun n ↦ M₁ n + M₂ n := hM₁.add hM₂
  have hstep : ∀ n : ℕ, ‖D n‖ ≤ M₁ n + M₂ n := by
    intro n
    by_cases hnN : n = N
    · subst hnN
      simp only [D, M₁, M₂, ↓reduceIte, add_zero, div_self hx.ne', perronStep_one, ← mul_sub,
        norm_mul]
      gcongr
      exact norm_truncatedPerronKernel_one_sub_half_le hc hT
    · simp only [D, M₁, M₂, ite_eq_right hnN, zero_add]
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp only [f, LSeries.term_zero, zero_mul, sub_zero, norm_zero]
        positivity
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn0
        have hne1 : (N : ℝ) / n ≠ 1 := by
          intro h1
          exact hnN (Nat.cast_injective ((div_eq_one_iff_eq hn_pos.ne').1 h1).symm)
        rw [← mul_sub, norm_mul]
        gcongr
        exact norm_truncatedPerronKernel_sub_step_le (div_pos hx hn_pos) hne1 hc hT
  have hDnorm : Summable fun n ↦ ‖D n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hstep hM
  have hD : Summable D := .of_norm hDnorm
  have hB : Summable fun n : ℕ ↦ f n * perronStep ((N : ℝ) / n) :=
    summable_of_ne_finset_zero (s := Finset.Ico 1 (N + 1)) fun n hn ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp [f]
      · have hgt : N < n := by
          simp only [Finset.mem_Ico, not_and, not_lt, Nat.succ_le_iff] at hn
          exact hn hn0
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn0
        rw [perronStep_of_lt_one ((div_lt_one hn_pos).2 (Nat.cast_lt.2 hgt)), mul_zero]
  have hA : Summable fun n : ℕ ↦ f n * truncatedPerronKernel ((N : ℝ) / n) c T := by
    simpa [D] using hD.add hB
  rw [perronIntegral_eq_tsum hx hc hT.le hsum, ← tsum_mul_perronStep_natCast hN f, ← hA.tsum_sub hB]
  calc ‖∑' n : ℕ, D n‖
      ≤ ∑' n : ℕ, ‖D n‖ := norm_tsum_le_tsum_norm hDnorm
    _ ≤ ∑' n : ℕ, (M₁ n + M₂ n) := Summable.tsum_le_tsum hstep hDnorm hM
    _ = (∑' n : ℕ, M₁ n) + ∑' n : ℕ, M₂ n := hM₁.tsum_add hM₂
    _ = ‖f N‖ * (c / (π * T)) + ∑' n : ℕ, M₂ n := by
        rw [tsum_eq_single N (fun n hn ↦ by simp [M₁, hn])]
        simp [M₁]

/-! ### Quantitative effective Perron bounds -/

private theorem abs_log_div_ge_of_le_two_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hy2 : y ≤ 2 * x) (hne : y ≠ x) :
    |x - y| / (2 * x) ≤ |Real.log (x / y)| := by
  rcases hne.lt_or_gt with hlt | hgt
  · have hpos : 0 < Real.log (x / y) := Real.log_pos ((one_lt_div hy).2 hlt)
    have hle : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
    have hlog : (x - y) / x ≤ Real.log (x / y) := by
      have hneg : Real.log (x / y) = -Real.log (y / x) := by
        rw [← Real.log_inv, inv_div]
      rw [hneg]
      have : 1 - y / x = (x - y) / x := by field_simp
      linarith
    rw [abs_of_pos hpos, abs_of_pos (sub_pos.mpr hlt)]
    have h2 : (x - y) / (2 * x) ≤ (x - y) / x := by
      have hsub : 0 < x - y := sub_pos.mpr hlt
      gcongr
      linarith
    exact h2.trans hlog
  · have hneg : Real.log (x / y) < 0 := Real.log_neg (div_pos hx hy) ((div_lt_one hy).2 hgt)
    have hle : Real.log (x / y) ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx hy)
    have hlog : (y - x) / y ≤ -Real.log (x / y) := by
      have : 1 - x / y = (y - x) / y := by field_simp
      linarith
    rw [abs_of_neg hneg, abs_of_neg (sub_neg.mpr hgt), neg_sub]
    have h2 : (y - x) / (2 * x) ≤ (y - x) / y := by
      have hsub : 0 < y - x := sub_pos.mpr hgt
      gcongr
    exact h2.trans hlog

private theorem kernelError_near_term_le {a : ℕ → ℂ} {ψ : ℝ → ℝ} {C₁ : ℝ}
    {s : ℂ} {x c T : ℝ} (hx : 0 < x) (hT : 0 < T) (hσc : 0 < s.re + c)
    {n : ℕ} (hn1 : 1 ≤ n) (hlo : x / 2 ≤ n) (hhi : (n : ℝ) ≤ 2 * x) (hne : (n : ℝ) ≠ x)
    (han : ‖a n‖ ≤ C₁ * ψ n) :
    ‖LSeries.term a s n‖ * ((x / n) ^ c / (π * T * |Real.log (x / n)|)) ≤
      (2 * 2 ^ (s.re + c) / π) * C₁ * ψ n * x ^ (1 - s.re) / (T * |x - n|) := by
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hlog : |x - n| / (2 * x) ≤ |Real.log (x / n)| :=
    abs_log_div_ge_of_le_two_mul hx hn_pos hhi hne
  have habs_pos : 0 < |x - n| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  have hden_pos : 0 < |x - n| / (2 * x) := div_pos habs_pos (by positivity)
  have hpow : (x / 2) ^ (s.re + c) ≤ (n : ℝ) ^ (s.re + c) :=
    Real.rpow_le_rpow (by positivity) hlo hσc.le
  have hpow_pos : 0 < (x / 2) ^ (s.re + c) := Real.rpow_pos_of_pos (by positivity) _
  have hCψ : 0 ≤ C₁ * ψ n := (norm_nonneg _).trans han
  rw [norm_term_mul_kernelError_eq a s hx.le c T n, LSeries.norm_term_eq, ite_eq_right hn0,
    Complex.ofReal_re]
  calc (x ^ c / (π * T)) * (‖a n‖ / (n : ℝ) ^ (s.re + c) / |Real.log (x / n)|)
      ≤ (x ^ c / (π * T)) *
          (C₁ * ψ n / (x / 2) ^ (s.re + c) / (|x - n| / (2 * x))) := by
        gcongr
    _ = (2 * 2 ^ (s.re + c) / π) * C₁ * ψ n * x ^ (1 - s.re) / (T * |x - n|) := by
        rw [Real.div_rpow hx.le zero_le_two, Real.rpow_add hx, Real.rpow_sub hx, Real.rpow_one]
        have hxs : x ^ s.re ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
        have hxc : x ^ c ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
        have h2p : (2 : ℝ) ^ (s.re + c) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
        have hpi : π ≠ 0 := Real.pi_ne_zero
        have hT' : T ≠ 0 := hT.ne'
        have habs' : |x - n| ≠ 0 := habs_pos.ne'
        field_simp

private theorem natCast_ne_of_ne_nearest {x : ℝ} {N n : ℕ} (hN : |x - N| ≤ 1 / 2)
    (hne : n ≠ N) : (n : ℝ) ≠ x := by
  intro heq
  rw [abs_le] at hN
  rcases hne.lt_or_gt with hlt | hgt
  · have : (n : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith
  · have : (N : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith

private theorem two_mul_le_nearest_add_floor_add_one {x : ℝ} (hx : 0 ≤ x) {N : ℕ}
    (hN : |x - N| ≤ 1 / 2) :
    2 * x ≤ ((N + ⌊x⌋₊ + 1 : ℕ) : ℝ) := by
  have hN_ge : x - 1 / 2 ≤ N := by linarith [(abs_le.1 hN).2]
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have hlt_fl : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  push_cast
  by_cases hfrac : x - (⌊x⌋₊ : ℝ) ≤ 1 / 2
  · have hlt : ⌊x⌋₊ < N + 1 := by
      exact_mod_cast (by linarith : (⌊x⌋₊ : ℝ) < (N : ℝ) + 1)
    have hle : (⌊x⌋₊ : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp hlt
    linarith
  · have hlt : ⌊x⌋₊ < N := by
      exact_mod_cast (by linarith : (⌊x⌋₊ : ℝ) < (N : ℝ))
    have hle : (⌊x⌋₊ : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith

private theorem sum_inv_abs_sub_near_le {x : ℝ} (hx : 1 ≤ x) {N : ℕ} (hN : |x - N| ≤ 1 / 2) :
    ∑ n ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter
        (fun n ↦ n ≠ N ∧ x / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * x),
      (|x - (n : ℝ)|)⁻¹ ≤ 4 * (1 + Real.log x) := by
  classical
  have hN_bounds := abs_le.1 hN
  let S := (Finset.Icc 1 ⌊2 * x⌋₊).filter
    (fun n ↦ n ≠ N ∧ x / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * x)
  let S_lt := S.filter (· < N)
  let S_gt := S.filter (N < ·)
  have hdisj : Disjoint S_lt S_gt := Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hunion : S = S_lt ∪ S_gt := by
    ext n
    simp only [S_lt, S_gt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hn
      have hne : n ≠ N := (Finset.mem_filter.1 hn).2.1
      rcases hne.lt_or_gt with hlt | hgt
      · exact Or.inl ⟨hn, hlt⟩
      · exact Or.inr ⟨hn, hgt⟩
    · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
  have hharm : ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, 2 * (k : ℝ)⁻¹ ≤ 2 * (1 + Real.log x) := by
    rw [← Finset.mul_sum]
    have hcast : ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (k : ℝ)⁻¹ = (harmonic ⌊x⌋₊ : ℝ) := by
      simp [harmonic_eq_sum_Icc]
    rw [hcast]
    gcongr
    exact harmonic_floor_le_one_add_log x hx
  have hlt_le : ∑ n ∈ S_lt, (|x - (n : ℝ)|)⁻¹ ≤ 2 * (1 + Real.log x) := by
    have hpt : ∀ n ∈ S_lt, (|x - (n : ℝ)|)⁻¹ ≤ 2 * ((N - n : ℕ) : ℝ)⁻¹ := by
      intro n hn
      have hlt : n < N := (Finset.mem_filter.1 hn).2
      have hk1 : (1 : ℝ) ≤ ((N - n : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_pos_of_lt hlt
      have hk_cast : ((N - n : ℕ) : ℝ) = (N : ℝ) - n := Nat.cast_sub hlt.le
      have hge : ((N - n : ℕ) : ℝ) / 2 ≤ x - n := by linarith
      have hpos : 0 < ((N - n : ℕ) : ℝ) / 2 := by linarith
      rw [abs_of_pos (lt_of_lt_of_le hpos hge)]
      calc (x - n)⁻¹ ≤ (((N - n : ℕ) : ℝ) / 2)⁻¹ := inv_anti₀ hpos hge
        _ = 2 * ((N - n : ℕ) : ℝ)⁻¹ := by rw [inv_div, div_eq_mul_inv, mul_comm]
    have hinj : Set.InjOn (fun n : ℕ ↦ N - n) (S_lt : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      dsimp only at heq
      have h1 : n₁ < N := (Finset.mem_filter.1 hn₁).2
      have h2 : n₂ < N := (Finset.mem_filter.1 hn₂).2
      omega
    have hsub : S_lt.image (fun n : ℕ ↦ N - n) ⊆ Finset.Icc 1 ⌊x⌋₊ := by
      intro k hk
      rcases Finset.mem_image.1 hk with ⟨n, hn, rfl⟩
      have hnS := (Finset.mem_filter.1 hn).1
      have hlt : n < N := (Finset.mem_filter.1 hn).2
      have hlo : x / 2 < (n : ℝ) := (Finset.mem_filter.1 hnS).2.2.1
      rw [Finset.mem_Icc]
      refine ⟨Nat.sub_pos_of_lt hlt, Nat.le_floor ?_⟩
      rw [Nat.cast_sub hlt.le]
      linarith
    calc ∑ n ∈ S_lt, (|x - (n : ℝ)|)⁻¹
        ≤ ∑ n ∈ S_lt, 2 * ((N - n : ℕ) : ℝ)⁻¹ := Finset.sum_le_sum hpt
      _ = ∑ k ∈ S_lt.image (fun n : ℕ ↦ N - n), 2 * (k : ℝ)⁻¹ :=
          (Finset.sum_image (f := fun k : ℕ ↦ 2 * (k : ℝ)⁻¹) hinj).symm
      _ ≤ ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, 2 * (k : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ 2 * (1 + Real.log x) := hharm
  have hgt_le : ∑ n ∈ S_gt, (|x - (n : ℝ)|)⁻¹ ≤ 2 * (1 + Real.log x) := by
    have hpt : ∀ n ∈ S_gt, (|x - (n : ℝ)|)⁻¹ ≤ 2 * ((n - N : ℕ) : ℝ)⁻¹ := by
      intro n hn
      have hgt : N < n := (Finset.mem_filter.1 hn).2
      have hk1 : (1 : ℝ) ≤ ((n - N : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_pos_of_lt hgt
      have hk_cast : ((n - N : ℕ) : ℝ) = (n : ℝ) - N := Nat.cast_sub hgt.le
      have hge : ((n - N : ℕ) : ℝ) / 2 ≤ (n : ℝ) - x := by linarith
      have hpos : 0 < ((n - N : ℕ) : ℝ) / 2 := by linarith
      rw [abs_sub_comm, abs_of_pos (lt_of_lt_of_le hpos hge)]
      calc ((n : ℝ) - x)⁻¹ ≤ (((n - N : ℕ) : ℝ) / 2)⁻¹ := inv_anti₀ hpos hge
        _ = 2 * ((n - N : ℕ) : ℝ)⁻¹ := by rw [inv_div, div_eq_mul_inv, mul_comm]
    have hinj : Set.InjOn (fun n : ℕ ↦ n - N) (S_gt : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      dsimp only at heq
      have h1 : N < n₁ := (Finset.mem_filter.1 hn₁).2
      have h2 : N < n₂ := (Finset.mem_filter.1 hn₂).2
      omega
    have hsub : S_gt.image (fun n : ℕ ↦ n - N) ⊆ Finset.Icc 1 ⌊x⌋₊ := by
      intro k hk
      rcases Finset.mem_image.1 hk with ⟨n, hn, rfl⟩
      have hnS := (Finset.mem_filter.1 hn).1
      have hgt : N < n := (Finset.mem_filter.1 hn).2
      have hhi : (n : ℝ) < 2 * x := (Finset.mem_filter.1 hnS).2.2.2
      have h2x := two_mul_le_nearest_add_floor_add_one (by linarith) hN
      have hn_lt : n < N + ⌊x⌋₊ + 1 := Nat.cast_lt.mp (lt_of_lt_of_le hhi h2x)
      rw [Finset.mem_Icc]
      omega
    calc ∑ n ∈ S_gt, (|x - (n : ℝ)|)⁻¹
        ≤ ∑ n ∈ S_gt, 2 * ((n - N : ℕ) : ℝ)⁻¹ := Finset.sum_le_sum hpt
      _ = ∑ k ∈ S_gt.image (fun n : ℕ ↦ n - N), 2 * (k : ℝ)⁻¹ :=
          (Finset.sum_image (f := fun k : ℕ ↦ 2 * (k : ℝ)⁻¹) hinj).symm
      _ ≤ ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, 2 * (k : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ 2 * (1 + Real.log x) := hharm
  calc ∑ n ∈ S, (|x - (n : ℝ)|)⁻¹
      = (∑ n ∈ S_lt, (|x - (n : ℝ)|)⁻¹) + ∑ n ∈ S_gt, (|x - (n : ℝ)|)⁻¹ := by
        rw [hunion, Finset.sum_union hdisj]
    _ ≤ 2 * (1 + Real.log x) + 2 * (1 + Real.log x) := add_le_add hlt_le hgt_le
    _ = 4 * (1 + Real.log x) := by ring

private theorem tsum_kernelError_excluding_near_le {a : ℕ → ℂ} {ψ : ℝ → ℝ} {C₁ : ℝ}
    (hC₁ : 0 ≤ C₁) (hψ_nn : ∀ y, 0 ≤ ψ y) (hψ_mono : Monotone ψ)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C₁ * ψ n)
    {s : ℂ} {x c T : ℝ} (hx : 1 ≤ x) (hT : 0 < T) (hσc : 1 < s.re + c)
    (hsum : LSeriesSummable a ((s.re + c : ℝ) : ℂ))
    {N : ℕ} (hN_near : |x - N| ≤ 1 / 2) :
    (∑' n : ℕ, if n = N then (0 : ℝ) else
        ‖LSeries.term a s n‖ * ((x / n) ^ c / (π * T * |Real.log (x / n)|)))
      ≤ (x ^ c / (π * Real.log 2 * T)) *
          (∑' n : ℕ, ‖LSeries.term a ((s.re + c : ℝ) : ℂ) n‖)
        + (8 * 2 ^ (s.re + c) / π) * C₁ * ψ (2 * x) * x ^ (1 - s.re)
            * (1 + Real.log x) / T := by
  classical
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hσc_pos : 0 < s.re + c := by linarith
  let F : ℕ → ℝ := fun n ↦ if n = N then 0 else
    ‖LSeries.term a s n‖ * ((x / n) ^ c / (π * T * |Real.log (x / n)|))
  let S : Finset ℕ := (Finset.Icc 1 ⌊2 * x⌋₊).filter
    (fun n ↦ n ≠ N ∧ x / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * x)
  let F_near : ℕ → ℝ := fun n ↦ if n ∈ S then F n else 0
  let F_far : ℕ → ℝ := fun n ↦ if n ∈ S then 0 else F n
  let G : ℕ → ℝ := fun n ↦
    (x ^ c / (π * Real.log 2 * T)) * ‖LSeries.term a ((s.re + c : ℝ) : ℂ) n‖
  have hF_split : F = fun n ↦ F_near n + F_far n := by
    ext n
    simp only [F_near, F_far]
    split_ifs <;> ring
  have hnear_sum : Summable F_near :=
    summable_of_ne_finset_zero (s := S) fun n hn ↦ by simp [F_near, hn]
  have hfar_le : ∀ n : ℕ, F_far n ≤ G n := by
    intro n
    simp only [F_far]
    split_ifs with hnS
    · positivity
    · simp only [F]
      split_ifs with hnN
      · positivity
      · rcases Nat.eq_zero_or_pos n with rfl | hn0
        · simp [G]
        · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn0
          have hfar : (n : ℝ) ≤ x / 2 ∨ 2 * x ≤ (n : ℝ) := by
            by_contra hnot
            push Not at hnot
            apply hnS
            refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hn0, Nat.le_floor hnot.2.le⟩,
              hnN, hnot.1, hnot.2⟩
          have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
          have hlog : Real.log 2 ≤ |Real.log (x / n)| :=
            log_two_le_abs_log_div_of_far hx_pos hn_pos hfar
          rw [norm_term_mul_kernelError_eq a s hx_pos.le c T n]
          have hbd : (x ^ c / (π * T)) *
              (‖LSeries.term a ((s.re + c : ℝ) : ℂ) n‖ / |Real.log (x / n)|) ≤
              (x ^ c / (π * T)) * (‖LSeries.term a ((s.re + c : ℝ) : ℂ) n‖ / Real.log 2) := by
            gcongr
          exact hbd.trans_eq (by dsimp [G]; ring)
  have hG_sum : Summable G := hsum.norm.mul_left _
  have hfar_sum : Summable F_far :=
    Summable.of_nonneg_of_le (fun n ↦ by simp only [F_far, F]; split_ifs <;> positivity)
      hfar_le hG_sum
  have hnear_bd : ∑ n ∈ S, F n ≤
      (8 * 2 ^ (s.re + c) / π) * C₁ * ψ (2 * x) * x ^ (1 - s.re) * (1 + Real.log x) / T := by
    let K := (2 * 2 ^ (s.re + c) / π) * C₁ * ψ (2 * x) * x ^ (1 - s.re) / T
    have hK_nn : 0 ≤ K := by
      have := hψ_nn (2 * x)
      positivity
    have hpt : ∀ n ∈ S, F n ≤ K * (|x - (n : ℝ)|)⁻¹ := by
      intro n hn
      have hmem := Finset.mem_filter.1 hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hmem.1).1
      have hnN : n ≠ N := hmem.2.1
      have hlo : x / 2 < (n : ℝ) := hmem.2.2.1
      have hhi : (n : ℝ) < 2 * x := hmem.2.2.2
      have hne : (n : ℝ) ≠ x := natCast_ne_of_ne_nearest hN_near hnN
      simp only [F, ite_eq_right hnN]
      have h1 := kernelError_near_term_le hx_pos hT hσc_pos hn1 hlo.le hhi.le hne (ha n hn1)
      have hψ : ψ n ≤ ψ (2 * x) := hψ_mono hhi.le
      have h2 : (2 * 2 ^ (s.re + c) / π) * C₁ * ψ n * x ^ (1 - s.re) / (T * |x - n|) ≤
          (2 * 2 ^ (s.re + c) / π) * C₁ * ψ (2 * x) * x ^ (1 - s.re) / (T * |x - n|) := by
        gcongr
      exact (h1.trans h2).trans_eq (by dsimp [K]; ring)
    calc ∑ n ∈ S, F n
        ≤ ∑ n ∈ S, K * (|x - (n : ℝ)|)⁻¹ := Finset.sum_le_sum hpt
      _ = K * ∑ n ∈ S, (|x - (n : ℝ)|)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ K * (4 * (1 + Real.log x)) :=
          mul_le_mul_of_nonneg_left (sum_inv_abs_sub_near_le hx hN_near) hK_nn
      _ = (8 * 2 ^ (s.re + c) / π) * C₁ * ψ (2 * x) * x ^ (1 - s.re)
            * (1 + Real.log x) / T := by
          dsimp [K]; ring
  have hfar_bd : ∑' n : ℕ, F_far n ≤
      (x ^ c / (π * Real.log 2 * T)) * (∑' n : ℕ, ‖LSeries.term a ((s.re + c : ℝ) : ℂ) n‖) := by
    calc ∑' n : ℕ, F_far n
        ≤ ∑' n : ℕ, G n := Summable.tsum_le_tsum hfar_le hfar_sum hG_sum
      _ = (x ^ c / (π * Real.log 2 * T)) *
            (∑' n : ℕ, ‖LSeries.term a ((s.re + c : ℝ) : ℂ) n‖) := tsum_mul_left
  calc ∑' n : ℕ, F n
      = (∑' n : ℕ, F_near n) + ∑' n : ℕ, F_far n := by
        rw [hF_split]
        exact hnear_sum.tsum_add hfar_sum
    _ = (∑ n ∈ S, F n) + ∑' n : ℕ, F_far n := by
        rw [tsum_eq_sum (s := S) fun n hn ↦ by simp [F_near, hn]]
        exact congrArg (· + _) (Finset.sum_congr rfl fun n hn ↦ by simp [F_near, hn])
    _ ≤ (x ^ c / (π * Real.log 2 * T)) *
          (∑' n : ℕ, ‖LSeries.term a ((s.re + c : ℝ) : ℂ) n‖)
        + (8 * 2 ^ (s.re + c) / π) * C₁ * ψ (2 * x) * x ^ (1 - s.re)
            * (1 + Real.log x) / T := by
        linarith

private theorem one_add_log_le_three_mul_log {x : ℝ} (hx : 2 ≤ x) :
    1 + Real.log x ≤ 3 * Real.log x := by
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx
  linarith

/-- Quantitative effective Perron formula at a non-integer cutoff `x ≥ 1` with nearest integer
`N`, expressed in terms of the absolute convergence sum `∑' n, ‖LSeries.term a (s.re + c) n‖`
and explicit constants. -/
theorem effectivePerron_nonInt_raw {a : ℕ → ℂ} {ψ : ℝ → ℝ} {C₁ : ℝ}
    (hC₁ : 0 ≤ C₁) (hψ_nn : ∀ y, 0 ≤ ψ y) (hψ_mono : Monotone ψ)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C₁ * ψ n)
    {s : ℂ} {x c T : ℝ} (hx : 1 ≤ x) (hc : 0 < c) (hT : 0 < T) (hσc : 1 < s.re + c)
    (hsum : LSeriesSummable a ((s.re + c : ℝ) : ℂ))
    {N : ℕ} (hN_ne : (N : ℝ) ≠ x) (hN_near : |x - N| ≤ 1 / 2) :
    ‖perronIntegral a s x c T - ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, LSeries.term a s n‖
      ≤ (x ^ c / (π * Real.log 2 * T)) *
          (∑' n : ℕ, ‖LSeries.term a ((s.re + c : ℝ) : ℂ) n‖)
        + (8 * 2 ^ (s.re + c) / π) * C₁ * ψ (2 * x) * x ^ (1 - s.re) * (1 + Real.log x) / T
        + (2 * 2 ^ (s.re + c) / π) * C₁ * ψ N * x ^ (1 - s.re) / (T * |x - N|) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hσc_pos : 0 < s.re + c := by linarith
  have hnot : ∀ n : ℕ, (n : ℝ) ≠ x := by
    intro n
    by_cases hnN : n = N
    · exact hnN ▸ hN_ne
    · exact natCast_ne_of_ne_nearest hN_near hnN
  have hoff : ∀ n : ℕ, a n ≠ 0 → x ≠ n := fun n _ h ↦ hnot n h.symm
  have hN_bounds := abs_le.1 hN_near
  have hN1 : 1 ≤ N := by
    have hpos : (0 : ℝ) < N := by linarith
    exact Nat.cast_pos.mp hpos
  have hN_lo : x / 2 ≤ N := by linarith
  have hN_hi : (N : ℝ) ≤ 2 * x := by linarith
  let E : ℕ → ℝ := fun n ↦
    ‖LSeries.term a s n‖ * ((x / n) ^ c / (π * T * |Real.log (x / n)|))
  let E₁ : ℕ → ℝ := fun n ↦ if n = N then E N else 0
  let E₂ : ℕ → ℝ := fun n ↦ if n = N then 0 else E n
  have hE_split : E = fun n ↦ E₁ n + E₂ n := by
    ext n
    simp only [E₁, E₂]
    split_ifs with h
    · subst h; simp
    · simp
  have hE₁_sum : Summable E₁ := summable_of_ne_finset_zero (s := {N}) fun n hn ↦ by
    simp only [Finset.mem_singleton] at hn
    simp [E₁, hn]
  have hE₂_sum : Summable E₂ := summable_kernelError_ite hx_pos hT hsum N
  have hEN_bd : E N ≤ (2 * 2 ^ (s.re + c) / π) * C₁ * ψ N * x ^ (1 - s.re) / (T * |x - N|) :=
    kernelError_near_term_le hx_pos hT hσc_pos hN1 hN_lo hN_hi hN_ne (ha N hN1)
  have hE₂_bd :=
    tsum_kernelError_excluding_near_le hC₁ hψ_nn hψ_mono ha hx hT hσc hsum hN_near
  calc ‖perronIntegral a s x c T - ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, LSeries.term a s n‖
      ≤ ∑' n : ℕ, E n := norm_perronIntegral_sub_sum_le hx_pos hc hT hoff hsum
    _ = (∑' n : ℕ, E₁ n) + ∑' n : ℕ, E₂ n := by
        rw [hE_split]
        exact hE₁_sum.tsum_add hE₂_sum
    _ = E N + ∑' n : ℕ, E₂ n := by
        rw [tsum_eq_single N (fun n hn ↦ by simp [E₁, hn])]
        simp [E₁]
    _ ≤ (x ^ c / (π * Real.log 2 * T)) *
          (∑' n : ℕ, ‖LSeries.term a ((s.re + c : ℝ) : ℂ) n‖)
        + (8 * 2 ^ (s.re + c) / π) * C₁ * ψ (2 * x) * x ^ (1 - s.re) * (1 + Real.log x) / T
        + (2 * 2 ^ (s.re + c) / π) * C₁ * ψ N * x ^ (1 - s.re) / (T * |x - N|) := by
        linarith

/-- Quantitative effective Perron formula at a non-integer cutoff `x ≥ 2` with nearest integer
`N`, combining the monotone coefficient bound `‖a n‖ ≤ C₁ * ψ n` with an abscissa growth bound
`∑' n, ‖LSeries.term a (s.re + c) n‖ ≤ C₂ / (s.re + c - 1) ^ α`. -/
theorem effectivePerron_nonInt {a : ℕ → ℂ} {ψ : ℝ → ℝ} {C₁ C₂ α : ℝ}
    (hC₁ : 0 ≤ C₁) (hψ_nn : ∀ y, 0 ≤ ψ y) (hψ_mono : Monotone ψ)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C₁ * ψ n)
    {s : ℂ} {x c T : ℝ} (hx : 2 ≤ x) (hc : 0 < c) (hT : 0 < T) (hσc : 1 < s.re + c)
    (hsum : LSeriesSummable a ((s.re + c : ℝ) : ℂ))
    (habsc : ∑' n : ℕ, ‖LSeries.term a ((s.re + c : ℝ) : ℂ) n‖ ≤ C₂ / (s.re + c - 1) ^ α)
    {N : ℕ} (hN_ne : (N : ℝ) ≠ x) (hN_near : |x - N| ≤ 1 / 2) :
    ‖perronIntegral a s x c T - ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, LSeries.term a s n‖
      ≤ (x ^ c / (π * Real.log 2 * T)) * (C₂ / (s.re + c - 1) ^ α)
        + (24 * 2 ^ (s.re + c) / π) * C₁ * ψ (2 * x) * x ^ (1 - s.re) * Real.log x / T
        + (2 * 2 ^ (s.re + c) / π) * C₁ * ψ N * x ^ (1 - s.re) / (T * |x - N|) := by
  have hx1 : 1 ≤ x := by linarith
  have hraw := effectivePerron_nonInt_raw hC₁ hψ_nn hψ_mono ha hx1 hc hT hσc hsum hN_ne hN_near
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : (x ^ c / (π * Real.log 2 * T)) *
        (∑' n : ℕ, ‖LSeries.term a ((s.re + c : ℝ) : ℂ) n‖) ≤
      (x ^ c / (π * Real.log 2 * T)) * (C₂ / (s.re + c - 1) ^ α) := by
    gcongr
  have hlog := one_add_log_le_three_mul_log hx
  have h2 : (8 * 2 ^ (s.re + c) / π) * C₁ * ψ (2 * x) * x ^ (1 - s.re) * (1 + Real.log x) / T ≤
      (24 * 2 ^ (s.re + c) / π) * C₁ * ψ (2 * x) * x ^ (1 - s.re) * Real.log x / T := by
    have hψ0 : 0 ≤ ψ (2 * x) := hψ_nn (2 * x)
    have hmul : (8 * 2 ^ (s.re + c) / π) * C₁ * ψ (2 * x) * x ^ (1 - s.re)
        * (1 + Real.log x) / T ≤
        (8 * 2 ^ (s.re + c) / π) * C₁ * ψ (2 * x) * x ^ (1 - s.re)
          * (3 * Real.log x) / T := by
      gcongr
    exact hmul.trans_eq (by ring)
  linarith

/-- Quantitative effective Perron formula at a positive integer cutoff `N ≥ 1`, expressed in terms
of the absolute convergence sum `∑' n, ‖LSeries.term a (s.re + c) n‖` and explicit constants. -/
theorem effectivePerron_nat_raw {a : ℕ → ℂ} {ψ : ℝ → ℝ} {C₁ : ℝ}
    (hC₁ : 0 ≤ C₁) (hψ_nn : ∀ y, 0 ≤ ψ y) (hψ_mono : Monotone ψ)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C₁ * ψ n)
    {s : ℂ} {N : ℕ} (hN : 1 ≤ N) {c T : ℝ} (hc : 0 < c) (hT : 0 < T) (hσc : 1 < s.re + c)
    (hsum : LSeriesSummable a ((s.re + c : ℝ) : ℂ)) :
    ‖perronIntegral a s N c T
        - ((∑ n ∈ Finset.Ico 1 N, LSeries.term a s n) + LSeries.term a s N / 2)‖
      ≤ ((N : ℝ) ^ c / (π * Real.log 2 * T)) *
          (∑' n : ℕ, ‖LSeries.term a ((s.re + c : ℝ) : ℂ) n‖)
        + (8 * 2 ^ (s.re + c) / π) * C₁ * ψ (2 * N) * (N : ℝ) ^ (1 - s.re)
            * (1 + Real.log N) / T
        + (1 / π) * C₁ * c * ψ N * (N : ℝ) ^ (-s.re) / T := by
  have hN0 : N ≠ 0 := Nat.one_le_iff_ne_zero.mp hN
  have hN_cast : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hnear : |(N : ℝ) - N| ≤ 1 / 2 := by norm_num
  have hbase := norm_perronIntegral_sub_sum_nat_le hN hc hT hsum
  have htail := tsum_kernelError_excluding_near_le hC₁ hψ_nn hψ_mono ha hN_cast hT hσc hsum hnear
  have hend : ‖LSeries.term a s N‖ * (c / (π * T)) ≤
      (1 / π) * C₁ * c * ψ N * (N : ℝ) ^ (-s.re) / T := by
    rw [LSeries.norm_term_eq, ite_eq_right hN0, div_eq_mul_inv,
      ← Real.rpow_neg (Nat.cast_nonneg N)]
    have hmul : ‖a N‖ * (N : ℝ) ^ (-s.re) * (c / (π * T)) ≤
        C₁ * ψ N * (N : ℝ) ^ (-s.re) * (c / (π * T)) := by
      have haN := ha N hN
      gcongr
    exact hmul.trans_eq (by ring)
  linarith

/-- Quantitative effective Perron formula at an integer cutoff `N ≥ 2`, combining the monotone
coefficient bound `‖a n‖ ≤ C₁ * ψ n` with an abscissa growth bound
`∑' n, ‖LSeries.term a (s.re + c) n‖ ≤ C₂ / (s.re + c - 1) ^ α`. -/
theorem effectivePerron_nat {a : ℕ → ℂ} {ψ : ℝ → ℝ} {C₁ C₂ α : ℝ}
    (hC₁ : 0 ≤ C₁) (hψ_nn : ∀ y, 0 ≤ ψ y) (hψ_mono : Monotone ψ)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C₁ * ψ n)
    {s : ℂ} {N : ℕ} (hN : 2 ≤ N) {c T : ℝ} (hc : 0 < c) (hT : 0 < T) (hσc : 1 < s.re + c)
    (hsum : LSeriesSummable a ((s.re + c : ℝ) : ℂ))
    (habsc : ∑' n : ℕ, ‖LSeries.term a ((s.re + c : ℝ) : ℂ) n‖ ≤ C₂ / (s.re + c - 1) ^ α) :
    ‖perronIntegral a s N c T
        - ((∑ n ∈ Finset.Ico 1 N, LSeries.term a s n) + LSeries.term a s N / 2)‖
      ≤ ((N : ℝ) ^ c / (π * Real.log 2 * T)) * (C₂ / (s.re + c - 1) ^ α)
        + (24 * 2 ^ (s.re + c) / π) * C₁ * ψ (2 * N) * (N : ℝ) ^ (1 - s.re) * Real.log N / T
        + (1 / π) * C₁ * c * ψ N * (N : ℝ) ^ (-s.re) / T := by
  have hN1 : 1 ≤ N := by omega
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hraw := effectivePerron_nat_raw hC₁ hψ_nn hψ_mono ha hN1 hc hT hσc hsum
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : ((N : ℝ) ^ c / (π * Real.log 2 * T)) *
        (∑' n : ℕ, ‖LSeries.term a ((s.re + c : ℝ) : ℂ) n‖) ≤
      ((N : ℝ) ^ c / (π * Real.log 2 * T)) * (C₂ / (s.re + c - 1) ^ α) := by
    gcongr
  have hlog := one_add_log_le_three_mul_log hN2
  have h2 : (8 * 2 ^ (s.re + c) / π) * C₁ * ψ (2 * N) * (N : ℝ) ^ (1 - s.re)
        * (1 + Real.log N) / T ≤
      (24 * 2 ^ (s.re + c) / π) * C₁ * ψ (2 * N) * (N : ℝ) ^ (1 - s.re) * Real.log N / T := by
    have hψ0 : 0 ≤ ψ (2 * N) := hψ_nn (2 * N)
    have hmul : (8 * 2 ^ (s.re + c) / π) * C₁ * ψ (2 * N) * (N : ℝ) ^ (1 - s.re)
        * (1 + Real.log N) / T ≤
        (8 * 2 ^ (s.re + c) / π) * C₁ * ψ (2 * N) * (N : ℝ) ^ (1 - s.re)
          * (3 * Real.log N) / T := by
      gcongr
    exact hmul.trans_eq (by ring)
  linarith

end PaperLib.LSeries
