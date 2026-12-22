module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.StirlingRightHalf

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit Gamma Ratio Expansion for the Rational Approximate Functional Equation

This module establishes the Stirling-based asymptotic expansion and global bound for the
normalized gamma ratio
$$R(t, w) = \exp\Bigl(\log\Gamma\bigl(\tfrac{1}{4} + \tfrac{it}{2} + \tfrac{w}{2}\bigr)
  - \log\Gamma\bigl(\tfrac{1}{4} + \tfrac{it}{2}\bigr)
  - \tfrac{w}{2}\bigl(\log\tfrac{t}{2} + \tfrac{i\pi}{2}\bigr)\Bigr)$$
along $\mathrm{Re}\, w = 1$ for $t \ge 100$, together with elementary $p$-series tail bounds and
right-half-plane upper/lower bounds on $\mathrm{Re}\log\Gamma(s)$ used by `RationalAfe`.
-/

@[expose] public section

open Complex Real Filter Topology MeasureTheory

namespace Nat.ExplicitPrimeAbundancy

/-! ### Elementary Series, Taylor, Argument, and Stirling Bounds -/

/-- Integral-comparison upper bound on the tail $\sum_{n > N} n^{-\alpha}$ for $\alpha > 1$ and
$N \ge 1$. -/
theorem tsum_nat_rpow_tail_le {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 1 ≤ N) :
    ∑' n : ℕ, (if N < n then (n : ℝ) ^ (-α) else 0) ≤
      (N : ℝ) ^ (1 - α) / (α - 1) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hterm_nonneg : ∀ n : ℕ, 0 ≤ (if N < n then (n : ℝ) ^ (-α) else 0) := by
    intro n; split_ifs
    · exact Real.rpow_nonneg (Nat.cast_nonneg n) _
    · exact le_rfl
  refine Real.tsum_le_of_sum_range_le hterm_nonneg fun M ↦ ?_
  by_cases hM : M ≤ N + 1
  · have hzero : ∑ n ∈ Finset.range M, (if N < n then (n : ℝ) ^ (-α) else 0) = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hlt : n < M := Finset.mem_range.mp hn
      simp [show ¬ N < n by omega]
    rw [hzero]
    exact div_nonneg (Real.rpow_nonneg hNpos.le _) (by linarith)
  · push Not at hM
    have hsplit : ∑ n ∈ Finset.range M, (if N < n then (n : ℝ) ^ (-α) else 0) =
        ∑ n ∈ Finset.Ico (N + 1) M, (n : ℝ) ^ (-α) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun n _ ↦ rfl
      ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hsplit]
    have hstep : ∀ n ∈ Finset.Ico (N + 1) M,
        (n : ℝ) ^ (-α) ≤ ∫ x in ((n - 1 : ℕ) : ℝ)..(n : ℝ), x ^ (-α) := by
      intro n hn
      have hn1 : N + 1 ≤ n := (Finset.mem_Ico.mp hn).1
      have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
        exact_mod_cast (by omega : n - 1 + 1 = n)
      have hle_ab : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by linarith
      have hconst : (n : ℝ) ^ (-α) =
          ∫ _x in ((n - 1 : ℕ) : ℝ)..(n : ℝ), (n : ℝ) ^ (-α) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        have : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by linarith
        rw [this, one_mul]
      rw [hconst]
      refine intervalIntegral.integral_mono_on hle_ab intervalIntegrable_const ?_ fun x hx ↦ ?_
      · refine ContinuousOn.intervalIntegrable ?_
        intro x hx
        rw [Set.uIcc_of_le hle_ab] at hx
        exact (Real.continuousAt_rpow_const x (-α) (Or.inl (by linarith [hx.1]))).continuousWithinAt
      · exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hx.2 (by linarith)
    have hsum_le : ∑ n ∈ Finset.Ico (N + 1) M, (n : ℝ) ^ (-α) ≤
        ∑ n ∈ Finset.Ico (N + 1) M, ∫ x in ((n - 1 : ℕ) : ℝ)..(n : ℝ), x ^ (-α) :=
      Finset.sum_le_sum hstep
    have htele : ∑ n ∈ Finset.Ico (N + 1) M, ∫ x in ((n - 1 : ℕ) : ℝ)..(n : ℝ), x ^ (-α) =
        ∫ x in (N : ℝ)..((M - 1 : ℕ) : ℝ), x ^ (-α) := by
      have hshift :
          ∑ n ∈ Finset.Ico (N + 1) M, ∫ x in ((n - 1 : ℕ) : ℝ)..(n : ℝ), x ^ (-α) =
            ∑ k ∈ Finset.Ico N (M - 1), ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), x ^ (-α) := by
        refine Finset.sum_bij (fun n _ ↦ n - 1) (fun n hn ↦ ?_) (fun a ha b hb h ↦ ?_)
          (fun k hk ↦ ⟨k + 1, ?_, by omega⟩) (fun n hn ↦ ?_)
        · simp only [Finset.mem_Ico] at hn ⊢; omega
        · simp only [Finset.mem_Ico] at ha hb; omega
        · simp only [Finset.mem_Ico] at hk ⊢; omega
        · simp only [Finset.mem_Ico] at hn
          have h1 : n - 1 + 1 = n := by omega
          rw [h1]
      rw [hshift]
      refine intervalIntegral.sum_integral_adjacent_intervals_Ico (by omega : N ≤ M - 1) ?_
      intro k hk
      have hk1 : N ≤ k := hk.1
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      refine ContinuousOn.intervalIntegrable ?_
      intro x hx
      rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ k : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ))] at hx
      exact (Real.continuousAt_rpow_const x (-α) (Or.inl (by linarith [hx.1]))).continuousWithinAt
    have hM1_ge : (N : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ M - 1)
    have h0not : (0 : ℝ) ∉ Set.uIcc (N : ℝ) ((M - 1 : ℕ) : ℝ) := by
      rw [Set.uIcc_of_le hM1_ge]; intro h0; linarith [h0.1]
    have heval : ∫ x in (N : ℝ)..((M - 1 : ℕ) : ℝ), x ^ (-α) =
        (((M - 1 : ℕ) : ℝ) ^ (-α + 1) - (N : ℝ) ^ (-α + 1)) / (-α + 1) :=
      integral_rpow (Or.inr ⟨by linarith, h0not⟩)
    rw [htele, heval] at hsum_le
    refine hsum_le.trans ?_
    have hexp : -α + 1 = 1 - α := by ring
    rw [hexp]
    have hMpos : 0 ≤ ((M - 1 : ℕ) : ℝ) ^ (1 - α) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hden_neg : 1 - α < 0 := by linarith
    have heq : (((M - 1 : ℕ) : ℝ) ^ (1 - α) - (N : ℝ) ^ (1 - α)) / (1 - α) =
        ((N : ℝ) ^ (1 - α) - ((M - 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1) := by
      have hne1 : (1 - α : ℝ) ≠ 0 := by linarith
      have hne2 : (α - 1 : ℝ) ≠ 0 := by linarith
      field_simp [hne1, hne2]; ring
    rw [heq]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- Explicit bound $\sum_{n \ge 1} n^{-3/2} \le 3$. -/
theorem tsum_nat_rpow_three_halves_le :
    ∑' n : ℕ, (if 1 ≤ n then (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0) ≤ 3 := by
  have hsumm : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using
      (Real.summable_nat_rpow_inv (p := (3 / 2 : ℝ))).mpr (by norm_num)
  have hsumm_gt : Summable (fun n : ℕ ↦ if 1 < n then (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0) :=
    hsumm.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity)
      (fun n ↦ by split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (Nat.cast_nonneg n) _])
  have hsumm_one : Summable (fun n : ℕ ↦ if n = 1 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by simp [show n ≠ 1 by simpa using hn]
  have hsplit : (fun n : ℕ ↦ if 1 ≤ n then (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0) =
      fun n : ℕ ↦ (if n = 1 then (1 : ℝ) else 0) +
        (if 1 < n then (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0) := by
    funext n
    by_cases h0 : n = 0
    · simp [h0]
    · by_cases h1 : n = 1
      · simp [h1]
      · have hgt : 1 < n := by omega
        simp [h1, hgt, hgt.le]
  rw [hsplit, hsumm_one.tsum_add hsumm_gt]
  have h1 : (∑' n : ℕ, if n = 1 then (1 : ℝ) else 0) = 1 := by simp
  rw [h1]
  have htail := tsum_nat_rpow_tail_le (α := (3 / 2 : ℝ)) (by norm_num) (N := 1) le_rfl
  norm_num at htail
  linarith

private lemma norm_log_one_add_sub_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 6) :
    ‖Complex.log (1 + u) - (u - u ^ 2 / 2)‖ ≤ (2 / 5 : ℝ) * ‖u‖ ^ 3 := by
  let g : ℝ → ℂ := fun r ↦ Complex.log (1 + (r : ℂ) * u) - ((r : ℂ) * u - ((r : ℂ) * u) ^ 2 / 2)
  have hre : ∀ r ∈ Set.uIcc (0 : ℝ) 1, (5 / 6 : ℝ) ≤ (1 + (r : ℂ) * u).re := by
    intro r hr
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hr
    have hnorm : ‖(r : ℂ) * u‖ ≤ 1 / 6 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
      nlinarith [norm_nonneg u, hr.2]
    have hre_ru := (abs_le.mp ((Complex.abs_re_le_norm ((r : ℂ) * u)).trans hnorm)).1
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hnorm_den : ∀ r ∈ Set.uIcc (0 : ℝ) 1, (5 / 6 : ℝ) ≤ ‖1 + (r : ℂ) * u‖ := fun r hr ↦
    (hre r hr).trans (Complex.re_le_norm _)
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt g (((r : ℂ) ^ 2 * u ^ 3) / (1 + (r : ℂ) * u)) r := by
    intro r hr
    have hpos : 0 < (1 + (r : ℂ) * u).re := by linarith [hre r hr]
    have hslit : 1 + (r : ℂ) * u ∈ Complex.slitPlane := Or.inl hpos
    have hne : 1 + (r : ℂ) * u ≠ 0 := by
      intro h0; rw [h0] at hpos; simp at hpos
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + (x : ℂ) * u) u r := by
      simpa using ((hasDerivAt_id r).ofReal_comp.mul_const u).const_add (1 : ℂ)
    have hlog : HasDerivAt (fun x : ℝ ↦ Complex.log (1 + (x : ℂ) * u))
        (u / (1 + (r : ℂ) * u)) r := by
      have hc := HasDerivAt.scomp r (Complex.hasDerivAt_log hslit) h1
      refine hc.congr_deriv ?_
      simp [smul_eq_mul, div_eq_mul_inv]
    have hlin : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * u) u r := by
      simpa using (hasDerivAt_id r).ofReal_comp.mul_const u
    have hsq : HasDerivAt (fun x : ℝ ↦ ((x : ℂ) * u) ^ 2 / 2) ((r : ℂ) * u ^ 2) r := by
      have hp := (hlin.pow 2).div_const (2 : ℂ)
      refine hp.congr_deriv ?_; ring
    have hg := hlog.sub (hlin.sub hsq)
    refine hg.congr_deriv ?_
    have hmul : (u / (1 + (r : ℂ) * u) - (u - (r : ℂ) * u ^ 2)) * (1 + (r : ℂ) * u) =
        (r : ℂ) ^ 2 * u ^ 3 := by
      rw [sub_mul, div_mul_cancel₀ u hne]; ring
    exact (eq_div_iff hne).mpr hmul
  have hint : IntervalIntegrable (fun r : ℝ ↦ ((r : ℂ) ^ 2 * u ^ 3) / (1 + (r : ℂ) * u))
      volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ ?_
    intro h0; have := hnorm_den r hr; rw [h0, norm_zero] at this; linarith
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = Complex.log (1 + u) - (u - u ^ 2 / 2) := by simp [g]
  rw [hg1, hg0, sub_zero] at hftc
  rw [← hftc]
  have hbd : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖((r : ℂ) ^ 2 * u ^ 3) / (1 + (r : ℂ) * u)‖ ≤ (6 / 5 : ℝ) * ‖u‖ ^ 3 * r ^ 2 := by
    intro r hr
    rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr.1]
    have hden := hnorm_den r (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hr)
    calc r ^ 2 * ‖u‖ ^ 3 / ‖1 + (r : ℂ) * u‖
        ≤ r ^ 2 * ‖u‖ ^ 3 / (5 / 6 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      _ = (6 / 5 : ℝ) * ‖u‖ ^ 3 * r ^ 2 := by ring
  have hnorm_int :=
    (intervalIntegral.norm_integral_le_integral_norm (zero_le_one : (0 : ℝ) ≤ 1)).trans
      (intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1) hint.norm
        (Continuous.intervalIntegrable (μ := volume) (by fun_prop) (0 : ℝ) 1) hbd)
  have hr2 : (∫ r in (0 : ℝ)..1, (6 / 5 : ℝ) * ‖u‖ ^ 3 * r ^ 2) = (2 / 5 : ℝ) * ‖u‖ ^ 3 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring
  linarith

private lemma norm_exp_sub_one_sub_le (z : ℂ) :
    ‖Complex.exp z - 1 - z‖ ≤ (Real.exp ‖z‖ / 2) * ‖z‖ ^ 2 := by
  have hexp1 : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖Complex.exp ((r : ℂ) * z) - 1‖ ≤ r * ‖z‖ * Real.exp ‖z‖ := by
    intro r hr
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) r,
        HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * z) - 1)
          (z * Complex.exp ((x : ℂ) * z)) x := by
      intro x _
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z x := by
        simpa using (hasDerivAt_id x).ofReal_comp.mul_const z
      simpa [mul_comm] using h1.cexp.sub_const (1 : ℂ)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _)
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_self, sub_zero] at hftc
    rw [← hftc]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := ‖z‖ * Real.exp ‖z‖) (a := (0 : ℝ)) (b := r)
      (f := fun x : ℝ ↦ z * Complex.exp ((x : ℂ) * z)) fun x hx ↦ by
        rw [Set.uIoc_of_le hr.1] at hx
        rw [norm_mul, Complex.norm_exp]
        have hre : ((x : ℂ) * z).re ≤ ‖z‖ := by
          calc ((x : ℂ) * z).re ≤ ‖(x : ℂ) * z‖ := Complex.re_le_norm _
            _ = x * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1]
            _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right (hx.2.trans hr.2) (norm_nonneg z)
            _ = ‖z‖ := one_mul _
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (norm_nonneg z)
    rw [sub_zero, abs_of_nonneg hr.1] at hle
    linarith
  have hderiv2 : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * z) - 1 - (s : ℂ) * z)
        (z * (Complex.exp ((r : ℂ) * z) - 1)) r := by
    intro r _
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z r := by
      simpa using (hasDerivAt_id r).ofReal_comp.mul_const z
    refine ((h1.cexp.sub_const (1 : ℂ)).sub h1).congr_deriv ?_; ring
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv2
    (Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _)
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    sub_self, sub_zero] at hftc2
  rw [← hftc2]
  have hbd2 : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖z * (Complex.exp ((r : ℂ) * z) - 1)‖ ≤ ‖z‖ ^ 2 * Real.exp ‖z‖ * r := by
    intro r hr
    rw [norm_mul]
    calc ‖z‖ * ‖Complex.exp ((r : ℂ) * z) - 1‖
        ≤ ‖z‖ * (r * ‖z‖ * Real.exp ‖z‖) :=
          mul_le_mul_of_nonneg_left (hexp1 r hr) (norm_nonneg z)
      _ = ‖z‖ ^ 2 * Real.exp ‖z‖ * r := by ring
  have hnorm_int :=
    (intervalIntegral.norm_integral_le_integral_norm (zero_le_one : (0 : ℝ) ≤ 1)).trans
      (intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
        (Continuous.intervalIntegrable (μ := volume) (by fun_prop) (0 : ℝ) 1)
        (Continuous.intervalIntegrable (μ := volume) (by fun_prop) (0 : ℝ) 1) hbd2)
  have hr1 : (∫ r in (0 : ℝ)..1, ‖z‖ ^ 2 * Real.exp ‖z‖ * r) =
      (Real.exp ‖z‖ / 2) * ‖z‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; norm_num; ring
  linarith

private lemma mul_arg_ge_of_re_pos {σ y : ℝ} (hσ : 0 < σ) :
    (Real.pi / 2) * |y| - σ ≤ y * Complex.arg ((σ : ℂ) + (y : ℂ) * I) := by
  set z : ℂ := (σ : ℂ) + (y : ℂ) * I
  have hz_re : z.re = σ := by simp [z]
  have hz_im : z.im = y := by simp [z]
  have habs : |Complex.arg z| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith))
  have harg_eq : Complex.arg z = Real.arctan (y / σ) := by
    have htan := Complex.tan_arg z
    rw [hz_re, hz_im] at htan
    rw [← htan, Real.arctan_tan (abs_lt.mp habs).1 (abs_lt.mp habs).2]
  rw [harg_eq]
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · have hpos : 0 < -y := by linarith
    have hdiv : (0 : ℝ) < σ / (-y) := by positivity
    have hat : Real.arctan ((-y) / σ) = Real.pi / 2 - Real.arctan (σ / (-y)) := by
      have hinv : (σ / (-y))⁻¹ = (-y) / σ := by field_simp [hσ.ne', hpos.ne']
      rw [← hinv, Real.arctan_inv_of_pos hdiv]
    have hneg : Real.arctan (y / σ) = -Real.arctan ((-y) / σ) := by
      rw [show y / σ = -((-y) / σ) by ring, Real.arctan_neg]
    have hle : Real.arctan (σ / (-y)) ≤ σ / (-y) := Real.arctan_le_self hdiv.le
    rw [abs_of_neg hy, hneg, hat]
    have hmul : (-y) * Real.arctan (σ / (-y)) ≤ (-y) * (σ / (-y)) :=
      mul_le_mul_of_nonneg_left hle hpos.le
    have hcancel : (-y) * (σ / (-y)) = σ := mul_div_cancel₀ σ hpos.ne'
    nlinarith
  · simp; linarith
  · have hdiv : (0 : ℝ) < σ / y := by positivity
    have hat : Real.arctan (y / σ) = Real.pi / 2 - Real.arctan (σ / y) := by
      have hinv : (σ / y)⁻¹ = y / σ := by field_simp [hσ.ne', hy.ne']
      rw [← hinv, Real.arctan_inv_of_pos hdiv]
    have hle : Real.arctan (σ / y) ≤ σ / y := Real.arctan_le_self hdiv.le
    rw [abs_of_pos hy, hat]
    have hmul : y * Real.arctan (σ / y) ≤ y * (σ / y) :=
      mul_le_mul_of_nonneg_left hle hy.le
    have hcancel : y * (σ / y) = σ := mul_div_cancel₀ σ hy.ne'
    nlinarith

/-- Explicit upper bound on $\mathrm{Re}\log\Gamma(s)$ for $\mathrm{Re}\,s > 0$. -/
theorem re_logGamma_le_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    (TauCeti.logGamma s).re ≤
      (s.re - 1 / 2) * Real.log ‖s‖ - (Real.pi / 2) * |s.im| +
        Real.log (2 * Real.pi) / 2 + 1 / (12 * s.re) + 1 / (25 * s.re ^ 2) := by
  have hst := norm_logGamma_sub_asymp_le_of_re_pos hs
  have hre_diff := (abs_le.mp ((Complex.abs_re_le_norm _).trans hst)).2
  have hre_asymp :
      ((s - 1 / 2) * Complex.log s - s + (Real.log (2 * Real.pi) / 2 : ℝ) + (12 * s)⁻¹).re =
        (s.re - 1 / 2) * Real.log ‖s‖ - s.im * Complex.arg s - s.re +
          Real.log (2 * Real.pi) / 2 + ((12 * s)⁻¹).re := by
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.div_ofNat_re, Complex.one_re, Complex.log_re, Complex.log_im, Complex.sub_im,
      Complex.div_ofNat_im, Complex.one_im, zero_div, sub_zero]
  have hnorm_ge : s.re ≤ ‖s‖ := Complex.re_le_norm s
  have hnorm_pos : 0 < ‖s‖ := lt_of_lt_of_le hs hnorm_ge
  have harg := mul_arg_ge_of_re_pos (y := s.im) hs
  have hs_eq : (s.re : ℂ) + (s.im : ℂ) * I = s := Complex.re_add_im s
  rw [hs_eq] at harg
  have h12 : ((12 * s)⁻¹).re ≤ 1 / (12 * s.re) := by
    calc ((12 * s)⁻¹).re ≤ ‖(12 * s)⁻¹‖ := Complex.re_le_norm _
      _ = 1 / (12 * ‖s‖) := by rw [norm_inv, norm_mul, Complex.norm_ofNat, one_div]
      _ ≤ 1 / (12 * s.re) := div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  have h25 : 1 / (25 * ‖s‖ ^ 2) ≤ 1 / (25 * s.re ^ 2) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
  simp only [Complex.sub_re] at hre_diff
  rw [hre_asymp] at hre_diff
  linarith

/-- Explicit lower bound on $\mathrm{Re}\log\Gamma(\tfrac{1}{4} + \tfrac{it}{2})$
for $t \ge 100$. -/
theorem re_logGamma_quarter_ge {t : ℝ} (ht : 100 ≤ t) :
    -(1 / 4 : ℝ) * Real.log ‖(1 / 4 : ℂ) + (t / 2 : ℝ) * I‖ - (Real.pi / 4) * t - 1 / 4 +
        Real.log (2 * Real.pi) / 2 - 1 / 1000 ≤
      (TauCeti.logGamma ((1 / 4 : ℂ) + (t / 2 : ℝ) * I)).re := by
  set z : ℂ := (1 / 4 : ℂ) + (t / 2 : ℝ) * I
  have hz_re : z.re = 1 / 4 := by simp [z]
  have hz_im : z.im = t / 2 := by simp [z]
  have hz_pos : 0 < z.re := by linarith
  have hst := norm_logGamma_sub_asymp_le_of_re_pos hz_pos
  have hre_diff := (abs_le.mp ((Complex.abs_re_le_norm _).trans hst)).1
  have hre_asymp :
      ((z - 1 / 2) * Complex.log z - z + (Real.log (2 * Real.pi) / 2 : ℝ) + (12 * z)⁻¹).re =
        -(1 / 4 : ℝ) * Real.log ‖z‖ - (t / 2) * Complex.arg z - 1 / 4 +
          Real.log (2 * Real.pi) / 2 + ((12 * z)⁻¹).re := by
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.div_ofNat_re, Complex.one_re, Complex.log_re, Complex.log_im, Complex.sub_im,
      Complex.div_ofNat_im, Complex.one_im, zero_div, sub_zero, hz_re, hz_im]
    ring
  have harg_lt : Complex.arg z < Real.pi / 2 :=
    Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hz_pos)
  have h12_nn : 0 ≤ ((12 * z)⁻¹).re := by
    rw [Complex.inv_re]
    have hre12 : (12 * z).re = 3 := by simp [z]; norm_num
    rw [hre12]
    exact div_nonneg (by norm_num) (Complex.normSq_nonneg _)
  have hnorm_ge : t / 2 ≤ ‖z‖ := by
    have := Complex.abs_im_le_norm z
    rw [hz_im, abs_of_pos (by linarith)] at this
    exact this
  have hnorm_pos : 0 < ‖z‖ := by linarith
  have h25 : 1 / (25 * ‖z‖ ^ 2) ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  simp only [Complex.sub_re] at hre_diff
  rw [hre_asymp] at hre_diff
  nlinarith

/-- Explicit eighth-power decay bound $e^{-x} \le (64/7)^4 / x^8$ for $x \ge 11$. -/
theorem exp_neg_le_div_pow_eight {x : ℝ} (hx : 11 ≤ x) :
    Real.exp (-x) ≤ (64 / 7 : ℝ) ^ 4 / x ^ 8 := by
  set u : ℝ := x / 4
  have hu : (11 / 4 : ℝ) ≤ u := by dsimp [u]; linarith
  have hu0 : 0 ≤ u := by linarith
  have hsum := Real.sum_le_exp_of_nonneg hu0 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
  norm_num at hsum
  have hpoly : (7 / 4 : ℝ) * u ^ 2 ≤
      1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 := by
    set s : ℝ := u - 11 / 4
    have hs : 0 ≤ s := by dsimp [s]; linarith
    have hid : 24 * (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 - (7 / 4) * u ^ 2) =
        s ^ 4 + 15 * s ^ 3 + (387 / 8 : ℝ) * s ^ 2 + (527 / 16 : ℝ) * s + 897 / 256 := by
      dsimp [s]; ring
    nlinarith [sq_nonneg s, sq_nonneg (s ^ 2), pow_nonneg hs 3, pow_nonneg hs 4]
  have hstep : (7 / 4 : ℝ) * u ^ 2 ≤ Real.exp u := by linarith
  have hpow4 : ((7 / 4 : ℝ) * u ^ 2) ^ 4 ≤ Real.exp u ^ 4 :=
    pow_le_pow_left₀ (by positivity) hstep 4
  have hexp4 : Real.exp u ^ 4 = Real.exp x := by
    rw [← Real.exp_natCast_mul]; congr 1; dsimp [u]; ring
  rw [hexp4] at hpow4
  have hlhs : ((7 / 4 : ℝ) * u ^ 2) ^ 4 = (7 / 64 : ℝ) ^ 4 * x ^ 8 := by
    dsimp [u]; ring
  rw [hlhs] at hpow4
  rw [Real.exp_neg, ← one_div]
  rw [div_le_div_iff₀ (Real.exp_pos x) (by positivity)]
  calc 1 * x ^ 8 = (64 / 7 : ℝ) ^ 4 * ((7 / 64 : ℝ) ^ 4 * x ^ 8) := by ring
    _ ≤ (64 / 7 : ℝ) ^ 4 * Real.exp x :=
      mul_le_mul_of_nonneg_left hpow4 (by positivity)

/-! ### Gamma Ratio Expansion and Global Bound -/

/-- Normalized gamma ratio along the shifted contour for the rational approximate functional
equation. -/
noncomputable def gammaRatio4 (t : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (TauCeti.logGamma ((1 / 4 : ℂ) + (t / 2 : ℝ) * I + w / 2) -
    TauCeti.logGamma ((1 / 4 : ℂ) + (t / 2 : ℝ) * I) -
    (w / 2) * ((Real.log (t / 2) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I))

/-- Continuity of $v \mapsto R(t, 1 + iv)$ on $\mathbb{R}$. -/
theorem continuous_gammaRatio4_line (t : ℝ) :
    Continuous (fun v : ℝ ↦ gammaRatio4 t (1 + (v : ℂ) * I)) := by
  unfold gammaRatio4
  refine Complex.continuous_exp.comp (((Continuous.sub ?_ continuous_const).sub ?_))
  · refine continuous_iff_continuousAt.mpr fun v ↦ ?_
    let g : ℝ → ℂ := fun u ↦ (1 / 4 : ℂ) + (t / 2 : ℝ) * I + (1 + (u : ℂ) * I) / 2
    have hg : Continuous g := by fun_prop
    have hslit : g v ∈ Complex.slitPlane := Or.inl (by simp [g]; norm_num)
    exact ContinuousAt.comp (g := TauCeti.logGamma) (f := g)
      (TauCeti.analyticOnNhd_logGamma _ hslit).continuousAt hg.continuousAt
  · fun_prop

/-- Exact factorization of $\Gamma_{\mathbb{R}}(s + w)/\Gamma_{\mathbb{R}}(s) \cdot e^{-i\pi w/4}$
on the line $w = 1 + iv$ into $(\sqrt{t/(2\pi)})^w \cdot R(t, w)$. -/
theorem gammaℝ_ratio_mul_exp_eq {t : ℝ} (ht : 100 ≤ t) (v : ℝ) :
    Complex.Gammaℝ (((1 / 2 : ℂ) + (t : ℂ) * I) + (1 + (v : ℂ) * I)) /
        Complex.Gammaℝ ((1 / 2 : ℂ) + (t : ℂ) * I) *
        Complex.exp (-I * ((Real.pi / 4 : ℝ) : ℂ) * (1 + (v : ℂ) * I)) =
      ((Real.sqrt (t / (2 * Real.pi)) : ℝ) : ℂ) ^ (1 + (v : ℂ) * I) *
        gammaRatio4 t (1 + (v : ℂ) * I) := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  set w : ℂ := 1 + (v : ℂ) * I
  set z : ℂ := (1 / 4 : ℂ) + (t / 2 : ℝ) * I
  have hz_eq : s / 2 = z := by simp only [s, z, Complex.ofReal_div, Complex.ofReal_ofNat]; ring
  have hz2_eq : (s + w) / 2 = z + w / 2 := by rw [add_div, hz_eq]
  have hz_slit : z ∈ Complex.slitPlane := Or.inl (by simp [z])
  have hz2_slit : z + w / 2 ∈ Complex.slitPlane := Or.inl (by simp [z, w]; norm_num)
  have hGR : ∀ u : ℂ, 0 < u.re →
      Complex.Gammaℝ u =
        Complex.exp (TauCeti.logGamma (u / 2) - (u / 2) * (Real.log Real.pi : ℂ)) := by
    intro u hu
    have hu_slit : u / 2 ∈ Complex.slitPlane := Or.inl (by simp [hu])
    rw [Complex.Gammaℝ_def, Complex.exp_sub, TauCeti.exp_logGamma hu_slit,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'),
      ← Complex.ofReal_log Real.pi_pos.le, eq_div_iff (Complex.exp_ne_zero _),
      mul_right_comm, ← Complex.exp_add]
    have h0 : (Real.log Real.pi : ℂ) * (-u / 2) + u / 2 * (Real.log Real.pi : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero, one_mul]
  rw [hGR (s + w) (by simp [s, w]; norm_num), hGR s (by simp [s]), hz2_eq, hz_eq,
    ← Complex.exp_sub, ← Complex.exp_add]
  have hsqrt_pos : 0 < Real.sqrt (t / (2 * Real.pi)) := Real.sqrt_pos.mpr (by positivity)
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'),
    ← Complex.ofReal_log hsqrt_pos.le, Real.log_sqrt (by positivity),
    Real.log_div (by linarith) (by positivity),
    show 2 * Real.pi = 2 * Real.pi from rfl,
    Real.log_mul (by norm_num) Real.pi_pos.ne']
  rw [gammaRatio4, ← Complex.exp_add]
  congr 1
  have hlog_t2 : Real.log (t / 2) = Real.log t - Real.log 2 :=
    Real.log_div (by linarith) (by norm_num)
  rw [hlog_t2]
  dsimp [z]
  push_cast
  ring

private lemma exp_045_le : Real.exp (45 / 100 : ℝ) ≤ 17 / 10 := by
  have h := Real.exp_bound (x := (45 / 100 : ℝ)) (by norm_num) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  linarith [(abs_le.mp h).2]

/-- Global polynomial bound $\|R(t, 1 + iv)\| \le 2(1 + |v|)$ for all $v \in \mathbb{R}$ and
$t \ge 100$. -/
theorem norm_gammaRatio4_le_global {t : ℝ} (ht : 100 ≤ t) (v : ℝ) :
    ‖gammaRatio4 t (1 + (v : ℂ) * I)‖ ≤ 2 * (1 + |v|) := by
  set z : ℂ := (1 / 4 : ℂ) + (t / 2 : ℝ) * I
  set w : ℂ := 1 + (v : ℂ) * I
  set z₂ : ℂ := z + w / 2
  have hz₂_re : z₂.re = 3 / 4 := by simp [z₂, z, w]; norm_num
  have hz₂_im : z₂.im = (t + v) / 2 := by simp [z₂, z, w]; ring
  have hz₂_pos : 0 < z₂.re := by linarith
  have hup := re_logGamma_le_of_re_pos hz₂_pos
  rw [hz₂_re, hz₂_im] at hup
  have hlo := re_logGamma_quarter_ge ht
  have hre_sub :
      ((w / 2) * ((Real.log (t / 2) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I)).re =
        (1 / 2 : ℝ) * Real.log (t / 2) - (Real.pi / 4) * v := by
    simp only [w, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.mul_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    ring
  rw [gammaRatio4, Complex.norm_exp, Complex.sub_re, Complex.sub_re, hre_sub]
  have hzt_pos : 0 < t / 2 := by linarith
  have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr fun h0 ↦ by
    have : z.re = 0 := by rw [h0]; simp
    simp [z] at this
  have hz₂_norm_pos : 0 < ‖z₂‖ := norm_pos_iff.mpr fun h0 ↦ by
    have : z₂.re = 0 := by rw [h0]; simp
    linarith
  have hvt : v + t - |t + v| ≤ 0 := by linarith [le_abs_self (t + v)]
  have hexp_le :
      (TauCeti.logGamma z₂).re - (TauCeti.logGamma z).re -
          ((1 / 2 : ℝ) * Real.log (t / 2) - (Real.pi / 4) * v) ≤
        (1 / 4 : ℝ) * Real.log (‖z₂‖ * ‖z‖ / (t / 2) ^ 2) + 45 / 100 := by
    have hlog_eq :
        (1 / 4 : ℝ) * Real.log ‖z₂‖ + (1 / 4 : ℝ) * Real.log ‖z‖ -
            (1 / 2 : ℝ) * Real.log (t / 2) =
          (1 / 4 : ℝ) * Real.log (‖z₂‖ * ‖z‖ / (t / 2) ^ 2) := by
      rw [Real.log_div (mul_pos hz₂_norm_pos hz_norm_pos).ne' (pow_ne_zero 2 hzt_pos.ne'),
        Real.log_mul hz₂_norm_pos.ne' hz_norm_pos.ne', Real.log_pow]
      push_cast; ring
    have habs_div : |(t + v) / 2| = |t + v| / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [habs_div] at hup
    have hpi_neg : (Real.pi / 4) * (v + t - |t + v|) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hvt
    linarith only [hup, hlo, hlog_eq, hpi_neg]
  have hnorm_z : ‖z‖ ≤ (1001 / 1000 : ℝ) * (t / 2) := by
    have hsq : ‖z‖ ^ 2 = (1 / 4 : ℝ) ^ 2 + (t / 2) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [z]; ring
    nlinarith only [hsq, ht, norm_nonneg z]
  have hnorm_z₂ : ‖z₂‖ ≤ (1015 / 1000 : ℝ) * (t / 2) * (1 + |v|) := by
    have hsq : ‖z₂‖ ^ 2 = (3 / 4 : ℝ) ^ 2 + ((t + v) / 2) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hz₂_re, hz₂_im]; ring
    have htv : |t + v| ≤ t + |v| := (abs_add_le t v).trans (by rw [abs_of_pos (by linarith)])
    have htv_sq : (t + v) ^ 2 ≤ (t + |v|) ^ 2 := by
      rw [← sq_abs (t + v)]
      exact pow_le_pow_left₀ (abs_nonneg _) htv 2
    have h1 : (t + |v|) / 2 ≤ (t / 2) * (1 + |v|) := by nlinarith only [ht, abs_nonneg v]
    have h2 : ((t + |v|) / 2) ^ 2 ≤ ((t / 2) * (1 + |v|)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have hsq_le : ‖z₂‖ ^ 2 ≤ ((1015 / 1000 : ℝ) * (t / 2) * (1 + |v|)) ^ 2 := by
      nlinarith only [hsq, htv_sq, h2, ht, abs_nonneg v, sq_nonneg (1 + |v|)]
    have hpos_rhs : (0 : ℝ) ≤ (1015 / 1000 : ℝ) * (t / 2) * (1 + |v|) := by positivity
    nlinarith only [hsq_le, norm_nonneg z₂, hpos_rhs]
  have hprod : ‖z₂‖ * ‖z‖ / (t / 2) ^ 2 ≤ (102 / 100 : ℝ) * (1 + |v|) := by
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul hnorm_z₂ hnorm_z (norm_nonneg z) (by positivity)
    nlinarith only [hmul, ht, abs_nonneg v]
  have hprod4 : ‖z₂‖ * ‖z‖ / (t / 2) ^ 2 ≤ (102 / 100 : ℝ) * (1 + |v|) ^ 4 := by
    refine hprod.trans ?_
    have h1 : (1 : ℝ) ≤ 1 + |v| := by linarith only [abs_nonneg v]
    have h2 : 1 + |v| ≤ (1 + |v|) ^ 2 := by nlinarith only [h1]
    have h4 : 1 + |v| ≤ (1 + |v|) ^ 4 := by nlinarith only [h1, h2, sq_nonneg (1 + |v|)]
    linarith only [h4]
  have hlog_mono : Real.log (‖z₂‖ * ‖z‖ / (t / 2) ^ 2) ≤
      Real.log ((102 / 100 : ℝ) * (1 + |v|) ^ 4) :=
    Real.log_le_log (by positivity) hprod4
  calc Real.exp ((TauCeti.logGamma z₂).re - (TauCeti.logGamma z).re -
          ((1 / 2 : ℝ) * Real.log (t / 2) - (Real.pi / 4) * v))
      ≤ Real.exp ((1 / 4 : ℝ) * Real.log ((102 / 100 : ℝ) * (1 + |v|) ^ 4) + 45 / 100) :=
        Real.exp_le_exp.mpr (by linarith only [hexp_le, hlog_mono])
    _ = ((102 / 100 : ℝ) * (1 + |v|) ^ 4) ^ (1 / 4 : ℝ) * Real.exp (45 / 100) := by
        rw [Real.exp_add, Real.rpow_def_of_pos (by positivity), mul_comm (1 / 4 : ℝ)]
    _ ≤ (102 / 100 : ℝ) * (1 + |v|) * Real.exp (45 / 100) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        have h1 : ((1 + |v|) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = 1 + |v| := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        have h2 : (102 / 100 : ℝ) ^ (1 / 4 : ℝ) ≤ 102 / 100 := by
          calc (102 / 100 : ℝ) ^ (1 / 4 : ℝ) ≤ (102 / 100 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 102 / 100 := Real.rpow_one _
        rw [h1]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h2 (by positivity)) (Real.exp_pos _).le
    _ ≤ 2 * (1 + |v|) := by
        nlinarith only [exp_045_le, abs_nonneg v]

private lemma log_mul_I_half_eq {t : ℝ} (ht : 0 < t) {u : ℂ}
    (hre : 0 < (1 + u).re) (him : (1 + u).im < 0) :
    Complex.log (((t / 2 : ℝ) : ℂ) * I * (1 + u)) =
      (Real.log (t / 2) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I + Complex.log (1 + u) := by
  have h1u_ne : (1 + u) ≠ 0 := fun h0 ↦ by rw [h0] at hre; simp at hre
  have harg_gt : -(Real.pi / 2) < Complex.arg (1 + u) :=
    Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hre)
  have harg_lt : Complex.arg (1 + u) < 0 := Complex.arg_neg_iff.mpr him
  set L : ℂ := (Real.log (t / 2) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I + Complex.log (1 + u)
  have hLim : L.im = Real.pi / 2 + Complex.arg (1 + u) := by
    simp [L, Complex.log_im]
  have hexpL : Complex.exp L = ((t / 2 : ℝ) : ℂ) * I * (1 + u) := by
    simp only [L]
    rw [Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by linarith),
      Complex.exp_log h1u_ne, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [← hexpL, Complex.log_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

private lemma gammaRatio4_log_err_poly {t v : ℝ} (ht : 100 ≤ t) :
    (t / 4) * (((|v| + 3 / 2) / t) ^ 3 + (1 / (2 * t)) ^ 3) +
      (1 / 4 : ℝ) * ((v ^ 2 + 9 / 4) / t ^ 2 + (1 / (2 * t)) ^ 2) +
      (58 / 100 : ℝ) * t * ((2 / 5 : ℝ) * ((|v| + 3 / 2) / t) ^ 3) +
      (51 / 100 : ℝ) * t * ((2 / 5 : ℝ) * (1 / (2 * t)) ^ 3) +
      ((20 / 100 : ℝ) * |v| + 20 / 100) / t ^ 2 +
      1 / (25 * ((425 / 1000 : ℝ) * t) ^ 2) + 1 / (25 * (t / 2) ^ 2) ≤
      ((50 / 100 : ℝ) * |v| ^ 3 + (250 / 100 : ℝ) * v ^ 2 + (360 / 100 : ℝ) * |v| + 3) /
        t ^ 2 := by
  have ht_pos : 0 < t := by linarith
  have htsq_pos : 0 < t ^ 2 := by positivity
  rw [← sub_nonneg]
  refine nonneg_of_mul_nonneg_left ?_ htsq_pos
  have hv2 : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
  have hrew :
      (((50 / 100 : ℝ) * |v| ^ 3 + (250 / 100 : ℝ) * v ^ 2 + (360 / 100 : ℝ) * |v| + 3) /
          t ^ 2 -
        ((t / 4) * (((|v| + 3 / 2) / t) ^ 3 + (1 / (2 * t)) ^ 3) +
          (1 / 4 : ℝ) * ((v ^ 2 + 9 / 4) / t ^ 2 + (1 / (2 * t)) ^ 2) +
          (58 / 100 : ℝ) * t * ((2 / 5 : ℝ) * ((|v| + 3 / 2) / t) ^ 3) +
          (51 / 100 : ℝ) * t * ((2 / 5 : ℝ) * (1 / (2 * t)) ^ 3) +
          ((20 / 100 : ℝ) * |v| + 20 / 100) / t ^ 2 +
          1 / (25 * ((425 / 1000 : ℝ) * t) ^ 2) + 1 / (25 * (t / 2) ^ 2))) * t ^ 2 =
        (18 / 1000 : ℝ) * |v| ^ 3 + (81 / 1000 : ℝ) * |v| ^ 2 +
          (1465 / 10000 : ℝ) * |v| + (63607 / 578000 : ℝ) := by
    rw [hv2]; field_simp [ht_pos.ne']; ring
  rw [hrew]
  positivity

private lemma gammaRatio4_log_alg {t v : ℝ} (ht : 100 ≤ t) (hv : |v| / t ≤ 142 / 1000) :
    let w : ℂ := 1 + (v : ℂ) * I
    let z : ℂ := (1 / 4 : ℂ) + (t / 2 : ℝ) * I
    let z₂ : ℂ := z + w / 2
    let a : ℂ := (((-(1 / (2 * t)) : ℝ) : ℂ)) * I
    let b : ℂ := ((v / t : ℝ) : ℂ) + ((-(3 / (2 * t)) : ℝ) : ℂ) * I
    let q : ℂ := (I / (4 * (t : ℂ))) * (w - w ^ 2)
    let ε₁ : ℂ := TauCeti.logGamma z -
      ((z - 1 / 2) * Complex.log z - z + (Real.log (2 * Real.pi) / 2 : ℝ) + (12 * z)⁻¹)
    let ε₂ : ℂ := TauCeti.logGamma z₂ -
      ((z₂ - 1 / 2) * Complex.log z₂ - z₂ + (Real.log (2 * Real.pi) / 2 : ℝ) + (12 * z₂)⁻¹)
    let r₁ : ℂ := Complex.log (1 + a) - (a - a ^ 2 / 2)
    let r₂ : ℂ := Complex.log (1 + b) - (b - b ^ 2 / 2)
    TauCeti.logGamma z₂ - TauCeti.logGamma z -
        (w / 2) * ((Real.log (t / 2) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) - q =
      (-(I * (t : ℂ) / 4) * (b ^ 3 - a ^ 3) + (1 / 4 : ℂ) * (b ^ 2 - a ^ 2)) +
        ((z₂ - 1 / 2) * r₂ - (z - 1 / 2) * r₁) +
        (((12 * z₂)⁻¹ - (12 * z)⁻¹) + (ε₂ - ε₁)) := by
  intro w z z₂ a b q ε₁ ε₂ r₁ r₂
  have ht_pos : 0 < t := by linarith
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
  have hz_fac : z = ((t / 2 : ℝ) : ℂ) * I * (1 + a) := by
    simp only [z, a, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp [ht_ne]; ring_nf; rw [Complex.I_sq]; ring
  have hz₂_fac : z₂ = ((t / 2 : ℝ) : ℂ) * I * (1 + b) := by
    simp only [z₂, z, w, b, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    field_simp [ht_ne]; ring_nf; rw [Complex.I_sq]; ring
  have h1a_re : 0 < (1 + a).re := by simp [a]
  have h1a_im : (1 + a).im < 0 := by
    simp only [a, Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add]
    have : (0 : ℝ) < 1 / (2 * t) := by positivity
    linarith
  have h1b_re : 0 < (1 + b).re := by
    simp only [b, Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    have h1 := (abs_le.mp (show |v / t| ≤ 142 / 1000 by rwa [abs_div, abs_of_pos ht_pos])).1
    linarith
  have h1b_im : (1 + b).im < 0 := by
    simp only [b, Complex.add_im, Complex.one_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    have : (0 : ℝ) < 3 / (2 * t) := by positivity
    linarith
  have hlog_z : Complex.log z =
      (Real.log (t / 2) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I + Complex.log (1 + a) := by
    rw [hz_fac]; exact log_mul_I_half_eq ht_pos h1a_re h1a_im
  have hlog_z₂ : Complex.log z₂ =
      (Real.log (t / 2) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I + Complex.log (1 + b) := by
    rw [hz₂_fac]; exact log_mul_I_half_eq ht_pos h1b_re h1b_im
  have halg :
      (z₂ - 1 / 2) * (b - b ^ 2 / 2) - (z - 1 / 2) * (a - a ^ 2 / 2) - w / 2 =
        q - (I * (t : ℂ) / 4) * (b ^ 3 - a ^ 3) + (1 / 4 : ℂ) * (b ^ 2 - a ^ 2) := by
    have hI3 : I ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring
    have hI4 : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
    simp only [q, z₂, z, w, a, b, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp [ht_ne]
    ring_nf
    rw [hI4, hI3, Complex.I_sq]
    ring
  have hz_lg : TauCeti.logGamma z =
      (z - 1 / 2) * Complex.log z - z + (Real.log (2 * Real.pi) / 2 : ℝ) + (12 * z)⁻¹ + ε₁ := by
    dsimp [ε₁]; ring
  have hz₂_lg : TauCeti.logGamma z₂ =
      (z₂ - 1 / 2) * Complex.log z₂ - z₂ + (Real.log (2 * Real.pi) / 2 : ℝ) + (12 * z₂)⁻¹ +
        ε₂ := by
    dsimp [ε₂]; ring
  have hla : Complex.log (1 + a) = a - a ^ 2 / 2 + r₁ := by dsimp [r₁]; ring
  have hlb : Complex.log (1 + b) = b - b ^ 2 / 2 + r₂ := by dsimp [r₂]; ring
  rw [hz_lg, hz₂_lg, hlog_z, hlog_z₂, hla, hlb]
  have hdiff_z : z₂ - z = w / 2 := by dsimp [z₂]; ring
  linear_combination halg - hdiff_z *
    ((Real.log (t / 2) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I + 1)

private lemma norm_gammaRatio4_log_err_le {t v : ℝ} (ht : 100 ≤ t)
    (hv : |v| ≤ Real.sqrt (2 * t)) :
    let w : ℂ := 1 + (v : ℂ) * I
    let q : ℂ := (I / (4 * (t : ℂ))) * (w - w ^ 2)
    ‖TauCeti.logGamma ((1 / 4 : ℂ) + (t / 2 : ℝ) * I + w / 2) -
        TauCeti.logGamma ((1 / 4 : ℂ) + (t / 2 : ℝ) * I) -
        (w / 2) * ((Real.log (t / 2) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) - q‖ ≤
      ((50 / 100 : ℝ) * |v| ^ 3 + (250 / 100 : ℝ) * v ^ 2 + (360 / 100 : ℝ) * |v| + 3) /
        t ^ 2 := by
  intro w q
  set z : ℂ := (1 / 4 : ℂ) + (t / 2 : ℝ) * I
  set z₂ : ℂ := z + w / 2
  set a : ℂ := (((-(1 / (2 * t)) : ℝ) : ℂ)) * I
  set b : ℂ := ((v / t : ℝ) : ℂ) + ((-(3 / (2 * t)) : ℝ) : ℂ) * I
  set ε₁ : ℂ := TauCeti.logGamma z -
    ((z - 1 / 2) * Complex.log z - z + (Real.log (2 * Real.pi) / 2 : ℝ) + (12 * z)⁻¹)
  set ε₂ : ℂ := TauCeti.logGamma z₂ -
    ((z₂ - 1 / 2) * Complex.log z₂ - z₂ + (Real.log (2 * Real.pi) / 2 : ℝ) + (12 * z₂)⁻¹)
  set r₁ : ℂ := Complex.log (1 + a) - (a - a ^ 2 / 2)
  set r₂ : ℂ := Complex.log (1 + b) - (b - b ^ 2 / 2)
  have ht_pos : 0 < t := by linarith
  have hv_sq : v ^ 2 ≤ 2 * t := by
    rw [← sq_abs v]
    exact (pow_le_pow_left₀ (abs_nonneg v) hv 2).trans (Real.sq_sqrt (by positivity)).le
  have hvt_le : |v| / t ≤ 142 / 1000 := by
    rw [div_le_iff₀ ht_pos]
    have hsq : |v| ^ 2 ≤ ((142 / 1000 : ℝ) * t) ^ 2 := by rw [sq_abs]; nlinarith only [ht, hv_sq]
    nlinarith only [hsq, ht, abs_nonneg v]
  rw [gammaRatio4_log_alg ht hvt_le]
  have ha_norm : ‖a‖ = 1 / (2 * t) := by
    simp only [a, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * t))]
  have hb_sq : ‖b‖ ^ 2 = (v ^ 2 + 9 / 4) / t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [b, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    field_simp [ht_pos.ne']; ring
  have hb_norm : ‖b‖ ≤ (|v| + 3 / 2) / t := by
    have hsq : ‖b‖ ^ 2 ≤ ((|v| + 3 / 2) / t) ^ 2 := by
      rw [hb_sq, div_pow]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg t)
      rw [← sq_abs v]; nlinarith only [abs_nonneg v]
    nlinarith only [hsq, norm_nonneg b, show (0 : ℝ) ≤ (|v| + 3 / 2) / t by positivity]
  have ha_le : ‖a‖ ≤ 1 / 6 := by rw [ha_norm, div_le_iff₀ (by linarith)]; linarith only [ht]
  have hb_le : ‖b‖ ≤ 1 / 6 := by
    refine hb_norm.trans ?_
    rw [div_le_iff₀ ht_pos]
    have h1 : |v| ≤ (142 / 1000 : ℝ) * t := (div_le_iff₀ ht_pos).mp hvt_le
    linarith only [ht, h1]
  have hz_ge : t / 2 ≤ ‖z‖ := by
    have := Complex.abs_im_le_norm z
    have him : z.im = t / 2 := by simp [z]
    rw [him, abs_of_pos (by linarith)] at this; exact this
  have hz₂_ge : (425 / 1000 : ℝ) * t ≤ ‖z₂‖ := by
    have := Complex.abs_im_le_norm z₂
    have him : z₂.im = (t + v) / 2 := by simp [z₂, z, w]; ring
    have hv_lo : -((142 / 1000 : ℝ) * t) ≤ v := (abs_le.mp ((div_le_iff₀ ht_pos).mp hvt_le)).1
    rw [him, abs_of_pos (by linarith only [ht, hv_lo])] at this
    linarith only [this, hv_lo, ht]
  have hz_half_le : ‖z - 1 / 2‖ ≤ (51 / 100 : ℝ) * t := by
    have hsq : ‖z - 1 / 2‖ ^ 2 = (1 / 4 : ℝ) ^ 2 + (t / 2) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [z]; ring
    nlinarith only [hsq, ht, norm_nonneg (z - 1 / 2)]
  have hz₂_half_le : ‖z₂ - 1 / 2‖ ≤ (58 / 100 : ℝ) * t := by
    have hsq : ‖z₂ - 1 / 2‖ ^ 2 = (1 / 4 : ℝ) ^ 2 + ((t + v) / 2) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [z₂, z, w]; ring
    have hv_hi : v ≤ (142 / 1000 : ℝ) * t := (abs_le.mp ((div_le_iff₀ ht_pos).mp hvt_le)).2
    have hv_lo : -((142 / 1000 : ℝ) * t) ≤ v := (abs_le.mp ((div_le_iff₀ ht_pos).mp hvt_le)).1
    nlinarith only [hsq, ht, hv_hi, hv_lo, norm_nonneg (z₂ - 1 / 2)]
  have hε₁ : ‖ε₁‖ ≤ 1 / (25 * (t / 2) ^ 2) :=
    (norm_logGamma_sub_asymp_le_of_re_pos (s := z) (by simp [z])).trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith only [hz_ge, ht]))
  have hε₂ : ‖ε₂‖ ≤ 1 / (25 * ((425 / 1000 : ℝ) * t) ^ 2) :=
    (norm_logGamma_sub_asymp_le_of_re_pos (s := z₂) (by simp [z₂, z, w]; norm_num)).trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith only [hz₂_ge, ht]))
  have hinv_diff : ‖(12 * z₂)⁻¹ - (12 * z)⁻¹‖ ≤ ((20 / 100 : ℝ) * |v| + 20 / 100) / t ^ 2 := by
    have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith only [hz_ge, ht])
    have hz₂0 : z₂ ≠ 0 := norm_pos_iff.mp (by linarith only [hz₂_ge, ht])
    have heq : (12 * z₂)⁻¹ - (12 * z)⁻¹ = -w / (24 * z * z₂) := by
      have hdz : z₂ - z = w / 2 := by dsimp [z₂]; ring
      field_simp [hz0, hz₂0]; linear_combination -12 * hdz
    rw [heq, norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat]
    have hw_le : ‖w‖ ≤ 1 + |v| := by
      calc ‖(1 : ℂ) + (v : ℂ) * I‖ ≤ ‖(1 : ℂ)‖ + ‖(v : ℂ) * I‖ := norm_add_le _ _
        _ = 1 + |v| := by simp [Complex.norm_real, Real.norm_eq_abs]
    calc ‖w‖ / (24 * ‖z‖ * ‖z₂‖)
        ≤ (1 + |v|) / (24 * (t / 2) * ((425 / 1000 : ℝ) * t)) :=
          div_le_div₀ (by positivity) hw_le (by positivity)
            (by nlinarith only [hz_ge, hz₂_ge, ht])
      _ ≤ ((20 / 100 : ℝ) * |v| + 20 / 100) / t ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [ht, abs_nonneg v]
  have hb3 : ‖b‖ ^ 3 ≤ ((|v| + 3 / 2) / t) ^ 3 := pow_le_pow_left₀ (norm_nonneg b) hb_norm 3
  have hp1 : ‖-(I * (t : ℂ) / 4) * (b ^ 3 - a ^ 3)‖ ≤
      (t / 4) * (((|v| + 3 / 2) / t) ^ 3 + (1 / (2 * t)) ^ 3) := by
    rw [norm_mul, norm_neg, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht_pos, Complex.norm_ofNat]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
    rw [norm_pow, norm_pow, ha_norm]
    linarith only [hb3]
  have hp2 : ‖(1 / 4 : ℂ) * (b ^ 2 - a ^ 2)‖ ≤
      (1 / 4 : ℝ) * ((v ^ 2 + 9 / 4) / t ^ 2 + (1 / (2 * t)) ^ 2) := by
    rw [norm_mul, show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
    rw [norm_pow, norm_pow, hb_sq, ha_norm]
  have hp3 : ‖(z₂ - 1 / 2) * r₂‖ ≤
      (58 / 100 : ℝ) * t * ((2 / 5 : ℝ) * ((|v| + 3 / 2) / t) ^ 3) := by
    rw [norm_mul]
    exact mul_le_mul hz₂_half_le
      ((norm_log_one_add_sub_le hb_le).trans (mul_le_mul_of_nonneg_left hb3 (by norm_num)))
      (norm_nonneg _) (by positivity)
  have hp4 : ‖(z - 1 / 2) * r₁‖ ≤
      (51 / 100 : ℝ) * t * ((2 / 5 : ℝ) * (1 / (2 * t)) ^ 3) := by
    rw [norm_mul, ← ha_norm]
    exact mul_le_mul hz_half_le (norm_log_one_add_sub_le ha_le) (norm_nonneg _) (by positivity)
  have hsum_tri :
      ‖(-(I * (t : ℂ) / 4) * (b ^ 3 - a ^ 3) + (1 / 4 : ℂ) * (b ^ 2 - a ^ 2)) +
          ((z₂ - 1 / 2) * r₂ - (z - 1 / 2) * r₁) +
          (((12 * z₂)⁻¹ - (12 * z)⁻¹) + (ε₂ - ε₁))‖ ≤
        ‖-(I * (t : ℂ) / 4) * (b ^ 3 - a ^ 3)‖ + ‖(1 / 4 : ℂ) * (b ^ 2 - a ^ 2)‖ +
          ‖(z₂ - 1 / 2) * r₂‖ + ‖(z - 1 / 2) * r₁‖ + ‖(12 * z₂)⁻¹ - (12 * z)⁻¹‖ +
          ‖ε₂‖ + ‖ε₁‖ := by
    have hA := norm_add_le
      ((-(I * (t : ℂ) / 4) * (b ^ 3 - a ^ 3) + (1 / 4 : ℂ) * (b ^ 2 - a ^ 2)) +
        ((z₂ - 1 / 2) * r₂ - (z - 1 / 2) * r₁))
      (((12 * z₂)⁻¹ - (12 * z)⁻¹) + (ε₂ - ε₁))
    have hB := norm_add_le
      (-(I * (t : ℂ) / 4) * (b ^ 3 - a ^ 3) + (1 / 4 : ℂ) * (b ^ 2 - a ^ 2))
      ((z₂ - 1 / 2) * r₂ - (z - 1 / 2) * r₁)
    have hC := norm_add_le (-(I * (t : ℂ) / 4) * (b ^ 3 - a ^ 3)) ((1 / 4 : ℂ) * (b ^ 2 - a ^ 2))
    have hD := norm_sub_le ((z₂ - 1 / 2) * r₂) ((z - 1 / 2) * r₁)
    have hE := norm_add_le ((12 * z₂)⁻¹ - (12 * z)⁻¹) (ε₂ - ε₁)
    have hF := norm_sub_le ε₂ ε₁
    linarith only [hA, hB, hC, hD, hE, hF]
  refine hsum_tri.trans ?_
  linarith only [hp1, hp2, hp3, hp4, hinv_diff, hε₁, hε₂, gammaRatio4_log_err_poly (v := v) ht]

/-- Quadratic asymptotic expansion of $R(t, 1 + iv)$ in $1/t$ for $|v| \le \sqrt{2t}$ and
$t \ge 100$. -/
theorem norm_gammaRatio4_sub_quad_le {t v : ℝ} (ht : 100 ≤ t)
    (hv : |v| ≤ Real.sqrt (2 * t)) :
    ‖gammaRatio4 t (1 + (v : ℂ) * I) -
        (1 + (I / (4 * (t : ℂ))) * ((1 + (v : ℂ) * I) - (1 + (v : ℂ) * I) ^ 2))‖ ≤
      ((20 / 100 : ℝ) * v ^ 4 + (50 / 100 : ℝ) * |v| ^ 3 + (280 / 100 : ℝ) * v ^ 2 +
        (360 / 100 : ℝ) * |v| + 312 / 100) / t ^ 2 := by
  set w : ℂ := 1 + (v : ℂ) * I
  set q : ℂ := (I / (4 * (t : ℂ))) * (w - w ^ 2)
  set E : ℂ := TauCeti.logGamma ((1 / 4 : ℂ) + (t / 2 : ℝ) * I + w / 2) -
    TauCeti.logGamma ((1 / 4 : ℂ) + (t / 2 : ℝ) * I) -
    (w / 2) * ((Real.log (t / 2) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) - q
  have ht_pos : 0 < t := by linarith
  have hv_sq : v ^ 2 ≤ 2 * t := by
    rw [← sq_abs v]
    exact (pow_le_pow_left₀ (abs_nonneg v) hv 2).trans (Real.sq_sqrt (by positivity)).le
  have hvt_le : |v| / t ≤ 142 / 1000 := by
    rw [div_le_iff₀ ht_pos]
    have hsq : |v| ^ 2 ≤ ((142 / 1000 : ℝ) * t) ^ 2 := by rw [sq_abs]; nlinarith only [ht, hv_sq]
    nlinarith only [hsq, ht, abs_nonneg v]
  have hE_le : ‖E‖ ≤
      ((50 / 100 : ℝ) * |v| ^ 3 + (250 / 100 : ℝ) * v ^ 2 + (360 / 100 : ℝ) * |v| + 3) /
        t ^ 2 := norm_gammaRatio4_log_err_le ht hv
  have hq_norm : ‖q‖ ≤ (v ^ 2 + 1 / 2) / (4 * t) := by
    have hww : w - w ^ 2 = ((v ^ 2 : ℝ) : ℂ) - (v : ℂ) * I := by
      dsimp [w]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hww_norm : ‖w - w ^ 2‖ ≤ v ^ 2 + 1 / 2 := by
      have hsq : ‖w - w ^ 2‖ ^ 2 = v ^ 4 + v ^ 2 := by
        rw [hww, Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero, Complex.sub_im,
          Complex.mul_im]
        ring
      nlinarith only [hsq, norm_nonneg (w - w ^ 2), sq_nonneg v]
    simp only [q, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
    calc 1 / (4 * t) * ‖w - w ^ 2‖ ≤ 1 / (4 * t) * (v ^ 2 + 1 / 2) :=
          mul_le_mul_of_nonneg_left hww_norm (by positivity)
      _ = (v ^ 2 + 1 / 2) / (4 * t) := by ring
  have hΔ_le : ‖q + E‖ ≤ ((37 / 100 : ℝ) * v ^ 2 + 18 / 100) / t := by
    refine (norm_add_le q E).trans ?_
    have hv_t : |v| ≤ (142 / 1000 : ℝ) * t := (div_le_iff₀ ht_pos).mp hvt_le
    have hv3 : |v| ^ 3 ≤ (142 / 1000 : ℝ) * t * v ^ 2 := by
      rw [show |v| ^ 3 = |v| * |v| ^ 2 by ring, sq_abs]
      exact mul_le_mul_of_nonneg_right hv_t (sq_nonneg v)
    have hv1 : |v| ≤ (1 / 2 : ℝ) * v ^ 2 + 1 / 2 := by
      nlinarith only [sq_nonneg (|v| - 1), sq_abs v]
    have hE_t : ‖E‖ ≤ ((115 / 1000 : ℝ) * v ^ 2 + 5 / 100) / t := by
      refine hE_le.trans ?_
      rw [div_le_div_iff₀ (by positivity) ht_pos]
      have hpoly : ((50 / 100 : ℝ) * |v| ^ 3 + (250 / 100 : ℝ) * v ^ 2 +
          (360 / 100 : ℝ) * |v| + 3) ≤
          (115 / 1000 : ℝ) * t * v ^ 2 + (5 / 100 : ℝ) * t := by
        nlinarith only [ht, sq_nonneg v, abs_nonneg v, hv3, hv1]
      have hmul := mul_le_mul_of_nonneg_right hpoly ht_pos.le
      linarith only [hmul, show ((115 / 1000 : ℝ) * t * v ^ 2 + (5 / 100 : ℝ) * t) * t =
        ((115 / 1000 : ℝ) * v ^ 2 + 5 / 100) * t ^ 2 by ring]
    have hsum : ‖q‖ + ‖E‖ ≤ (v ^ 2 + 1 / 2) / (4 * t) + ((115 / 1000 : ℝ) * v ^ 2 + 5 / 100) / t :=
      by linarith only [hq_norm, hE_t]
    refine hsum.trans ?_
    rw [show (v ^ 2 + 1 / 2) / (4 * t) = ((v ^ 2 + 1 / 2) / 4) / t by ring, ← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg v]) ht_pos.le
  have hΔ_75 : ‖q + E‖ ≤ 3 / 4 := by
    refine hΔ_le.trans ?_
    rw [div_le_iff₀ ht_pos]
    nlinarith only [ht, hv_sq]
  have hexp_75 : Real.exp ‖q + E‖ / 2 ≤ 11 / 10 := by
    have h1 : Real.exp ‖q + E‖ ≤ Real.exp (3 / 4 : ℝ) := Real.exp_le_exp.mpr hΔ_75
    have h2 := Real.exp_bound (x := (3 / 4 : ℝ)) (by norm_num) (n := 5) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h2
    norm_num at h2
    linarith only [h1, (abs_le.mp h2).2]
  have hfinal : gammaRatio4 t w - (1 + q) = (Complex.exp (q + E) - 1 - (q + E)) + E := by
    have hqE : q + E = TauCeti.logGamma ((1 / 4 : ℂ) + (t / 2 : ℝ) * I + w / 2) -
        TauCeti.logGamma ((1 / 4 : ℂ) + (t / 2 : ℝ) * I) -
        (w / 2) * ((Real.log (t / 2) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) := by
      dsimp [E]; ring
    rw [gammaRatio4, ← hqE]; ring
  rw [hfinal]
  have h1 : ‖Complex.exp (q + E) - 1 - (q + E) + E‖ ≤
      Real.exp ‖q + E‖ / 2 * ‖q + E‖ ^ 2 + ‖E‖ :=
    (norm_add_le _ _).trans (by linarith only [norm_exp_sub_one_sub_le (q + E)])
  have h2 : (Real.exp ‖q + E‖ / 2) * ‖q + E‖ ^ 2 ≤
      (11 / 10 : ℝ) * (((37 / 100 : ℝ) * v ^ 2 + 18 / 100) / t) ^ 2 :=
    mul_le_mul hexp_75 (pow_le_pow_left₀ (norm_nonneg _) hΔ_le 2) (sq_nonneg _) (by positivity)
  have h3 : (11 / 10 : ℝ) * (((37 / 100 : ℝ) * v ^ 2 + 18 / 100) / t) ^ 2 +
      ((50 / 100 : ℝ) * |v| ^ 3 + (250 / 100 : ℝ) * v ^ 2 + (360 / 100 : ℝ) * |v| + 3) /
        t ^ 2 ≤
      ((20 / 100 : ℝ) * v ^ 4 + (50 / 100 : ℝ) * |v| ^ 3 + (280 / 100 : ℝ) * v ^ 2 +
        (360 / 100 : ℝ) * |v| + 312 / 100) / t ^ 2 := by
    rw [div_pow, ← mul_div_assoc, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg t)
    nlinarith only [sq_nonneg v, sq_nonneg (v ^ 2), abs_nonneg v]
  linarith only [h1, h2, h3, hE_le]

end Nat.ExplicitPrimeAbundancy
