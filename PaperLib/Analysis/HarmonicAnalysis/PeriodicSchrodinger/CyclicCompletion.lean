/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaussSum.GeneralQuadratic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Cyclic Discrete Fourier Completion Inequality

Discrete Fourier completion bounds relating partial sums of length $N \le M$ to twisted
complete sums of length $M$ weighted by cyclic distance $\min(h, M - h)^{-1}$:

1. `AddCircle.sum_inv_min_le_two_mul_one_add_log`: harmonic cyclic-weight upper bound
   $\sum_{h=1}^{M-1} \min(h, M - h)^{-1} \le 2(1 + \log M)$.
2. `AddCircle.norm_partialSum_le_cyclicCompletion`: general cyclic discrete Fourier completion
   inequality for arbitrary complex sequences $c : \mathbb{N} \to \mathbb{C}$.
3. `AddCircle.norm_quadWeylSum_le_cyclicCompletion`: specialization to `GaussSum.quadWeylSum`.

## Main declarations

* `AddCircle.sum_inv_min_le_two_mul_one_add_log`,
  `AddCircle.norm_partialSum_le_cyclicCompletion`,
  `AddCircle.norm_quadWeylSum_le_cyclicCompletion`.

## References

* Alex Barron, *An $L^4$ maximal estimate for quadratic Weyl sums*, arXiv:2011.09885 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Real

namespace AddCircle

private lemma sin_pi_mul_ge_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    2 * u ≤ Real.sin (Real.pi * u) := by
  have h := Real.mul_le_sin (x := Real.pi * u) (by positivity) (by nlinarith [Real.pi_pos])
  rwa [show 2 / Real.pi * (Real.pi * u) = 2 * u by field_simp [Real.pi_ne_zero]] at h

/-- Harmonic weight bound
`∑ h ∈ Finset.Icc 1 (M - 1), (1 / (min h (M - h) : ℝ)) ≤ 2 * (1 + Real.log M)` for `M ≥ 1`. -/
theorem sum_inv_min_le_two_mul_one_add_log {M : ℕ} (hM : 1 ≤ M) :
    ∑ h ∈ Finset.Icc 1 (M - 1), (1 / (min h (M - h) : ℝ)) ≤ 2 * (1 + Real.log M) := by
  have hterm (h : ℕ) (hh : h ∈ Finset.Icc 1 (M - 1)) :
      1 / (min h (M - h) : ℝ) ≤ 1 / (h : ℝ) + 1 / ((M - h : ℕ) : ℝ) := by
    rw [Finset.mem_Icc] at hh
    have h1 : (0 : ℝ) < h := Nat.cast_pos.mpr hh.1
    have h2 : (0 : ℝ) < (M - h : ℕ) := Nat.cast_pos.mpr (by omega)
    have hsub : ((M - h : ℕ) : ℝ) = (M : ℝ) - (h : ℝ) := Nat.cast_sub (by omega)
    rcases le_total (h : ℝ) ((M : ℝ) - (h : ℝ)) with hle | hge
    · rw [min_eq_left hle]; linarith [one_div_nonneg.mpr h2.le]
    · rw [min_eq_right hge, ← hsub]; linarith [one_div_nonneg.mpr h1.le]
  have hsum1 : ∑ h ∈ Finset.Icc 1 (M - 1), (1 / (h : ℝ)) ≤ 1 + Real.log M := by
    have hlog_sum : ∀ n : ℕ, 1 ≤ n → ∑ h ∈ Finset.Icc 1 n, (1 / (h : ℝ)) ≤ 1 + Real.log n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
        have hstep : 1 / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log k := by
          have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
          rw [Real.log_div hk1_pos.ne' hk_pos.ne', inv_div] at hlog
          have hdiff : (1 : ℝ) - (k : ℝ) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) := by
            field_simp [hk1_pos.ne']; ring
          linarith
        push_cast; linarith
    rcases eq_or_ne M 1 with rfl | hM1
    · simp
    · have hM2 : 1 ≤ M - 1 := by omega
      have hlog_le := Real.log_le_log (Nat.cast_pos.mpr hM2)
        (by exact_mod_cast Nat.sub_le M 1 : ((M - 1 : ℕ) : ℝ) ≤ M)
      linarith [hlog_sum (M - 1) hM2]
  have hsum2 : ∑ h ∈ Finset.Icc 1 (M - 1), (1 / ((M - h : ℕ) : ℝ)) =
      ∑ h ∈ Finset.Icc 1 (M - 1), (1 / (h : ℝ)) :=
    Finset.sum_bij' (fun h _ ↦ M - h) (fun h _ ↦ M - h)
      (fun h hh ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hh; omega))
      (fun h hh ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hh; omega))
      (fun h hh ↦ by rw [Finset.mem_Icc] at hh; omega)
      (fun h hh ↦ by rw [Finset.mem_Icc] at hh; omega) (fun _ _ ↦ rfl)
  calc ∑ h ∈ Finset.Icc 1 (M - 1), (1 / (min h (M - h) : ℝ))
      ≤ ∑ h ∈ Finset.Icc 1 (M - 1), (1 / (h : ℝ) + 1 / ((M - h : ℕ) : ℝ)) := Finset.sum_le_sum hterm
    _ = (∑ h ∈ Finset.Icc 1 (M - 1), (1 / (h : ℝ))) +
          ∑ h ∈ Finset.Icc 1 (M - 1), (1 / ((M - h : ℕ) : ℝ)) := Finset.sum_add_distrib
    _ = 2 * ∑ h ∈ Finset.Icc 1 (M - 1), (1 / (h : ℝ)) := by rw [hsum2]; ring
    _ ≤ 2 * (1 + Real.log M) := by gcongr

private lemma norm_sum_exp_Icc_le {N M h : ℕ} (hM : 1 ≤ M) (hh1 : 1 ≤ h) (hh2 : h ≤ M - 1) :
    ‖∑ k ∈ Finset.Icc 1 N,
        Complex.exp (-2 * Real.pi * Complex.I * (h : ℂ) * (k : ℂ) / (M : ℂ))‖ ≤
      (M : ℝ) / (2 * (min h (M - h) : ℝ)) := by
  let θ : ℝ := -((h : ℝ) / (M : ℝ))
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))
  have hz_eq (k : ℕ) :
      Complex.exp (-2 * Real.pi * Complex.I * (h : ℂ) * (k : ℂ) / (M : ℂ)) = z ^ k := by
    dsimp [z, θ]; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  have hnorm_z : ‖z‖ = 1 := by
    dsimp [z]; rw [show 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) =
      ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hsub : ((M - h : ℕ) : ℝ) = (M : ℝ) - (h : ℝ) := Nat.cast_sub (by omega)
  have hsin_ge : 2 * ((min h (M - h) : ℝ) / (M : ℝ)) ≤ Real.sin (Real.pi * (h : ℝ) / (M : ℝ)) := by
    rcases le_total (h : ℝ) ((M : ℝ) - (h : ℝ)) with hle | hge
    · rw [min_eq_left hle]
      simpa [mul_div_assoc] using sin_pi_mul_ge_two_mul (by positivity)
        ((div_le_div_iff₀ hM_pos (by norm_num)).mpr (by linarith))
    · rw [min_eq_right hge, ← Real.sin_pi_sub]
      have harg : Real.pi - Real.pi * (h : ℝ) / (M : ℝ) =
          Real.pi * (((M : ℝ) - (h : ℝ)) / (M : ℝ)) := by field_simp [hM_pos.ne']
      rw [harg]
      exact sin_pi_mul_ge_two_mul (by rw [← hsub]; positivity)
        ((div_le_div_iff₀ hM_pos (by norm_num)).mpr (by linarith))
  have hmin_pos : (0 : ℝ) < (min h (M - h) : ℝ) := by
    rw [lt_min_iff]
    exact ⟨Nat.cast_pos.mpr hh1, by rw [← hsub]; exact Nat.cast_pos.mpr (by omega)⟩
  have hnorm_sub : 4 * ((min h (M - h) : ℝ) / (M : ℝ)) ≤ ‖z - 1‖ := by
    dsimp [z, θ]
    have hexp_arg : 2 * (Real.pi : ℂ) * Complex.I * ((-((h : ℝ) / (M : ℝ)) : ℝ) : ℂ) =
        Complex.I * ((-2 * Real.pi * (h : ℝ) / (M : ℝ) : ℝ) : ℂ) := by push_cast; ring
    have hsin_nn : 0 ≤ Real.sin (Real.pi * (h : ℝ) / (M : ℝ)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by
        rw [mul_div_assoc]
        exact mul_le_of_le_one_right Real.pi_pos.le
          ((div_le_one hM_pos).mpr (by exact_mod_cast (by omega : h ≤ M))))
    rw [hexp_arg, Complex.norm_exp_I_mul_ofReal_sub_one,
      show (-2 * Real.pi * (h : ℝ) / (M : ℝ)) / 2 = -(Real.pi * (h : ℝ) / (M : ℝ)) by ring,
      Real.sin_neg, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg hsin_nn]
    linarith
  have hz_ne1 : z ≠ 1 := fun h1 ↦ by
    rw [h1, sub_self, norm_zero] at hnorm_sub; linarith [div_pos hmin_pos hM_pos]
  rcases Nat.eq_zero_or_pos N with rfl | _
  · simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, norm_zero]
    positivity
  have hsum : ∑ k ∈ Finset.Icc 1 N, z ^ k = z * ((z ^ N - 1) / (z - 1)) := by
    have h1 : ∑ k ∈ Finset.Icc 1 N, z ^ k = ∑ j ∈ Finset.range N, z * z ^ j := by
      refine Finset.sum_bij (fun k _ ↦ k - 1) (fun k hk ↦ Finset.mem_range.mpr (by
        rw [Finset.mem_Icc] at hk; omega)) (fun k₁ hk₁ k₂ hk₂ h ↦ by
        rw [Finset.mem_Icc] at hk₁ hk₂; omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hj; omega), by omega⟩)
        (fun k hk ↦ by rw [← pow_succ', Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1])
    rw [h1, ← Finset.mul_sum, geom_sum_eq hz_ne1]
  simp_rw [hz_eq]; rw [hsum, norm_mul, hnorm_z, one_mul, norm_div]
  have hnum : ‖z ^ N - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by norm_num [norm_pow, hnorm_z])
  calc ‖z ^ N - 1‖ / ‖z - 1‖ ≤ 2 / (4 * ((min h (M - h) : ℝ) / (M : ℝ))) :=
        div_le_div₀ zero_le_two hnum (by positivity) hnorm_sub
    _ = (M : ℝ) / (2 * (min h (M - h) : ℝ)) := by field_simp [hM_pos.ne', hmin_pos.ne']; ring

/-- **Cyclic discrete Fourier completion inequality** for any complex sequence `c : ℕ → ℂ`
and integers `N ≤ M`, `1 ≤ M`:
`‖∑ n ∈ Finset.Icc 1 N, c n‖ ≤ ‖∑ n ∈ Finset.Icc 1 M, c n‖ +
  (1 / 2) * ∑ h ∈ Finset.Icc 1 (M - 1), (1 / (min h (M - h) : ℝ)) *
    ‖∑ n ∈ Finset.Icc 1 M, c n * Complex.exp (2 * Real.pi * Complex.I * h * n / M)‖`. -/
theorem norm_partialSum_le_cyclicCompletion (c : ℕ → ℂ) {N M : ℕ} (hNM : N ≤ M) (hM : 1 ≤ M) :
    ‖∑ n ∈ Finset.Icc 1 N, c n‖ ≤
      ‖∑ n ∈ Finset.Icc 1 M, c n‖ +
        (1 / 2 : ℝ) * ∑ h ∈ Finset.Icc 1 (M - 1), (1 / (min h (M - h) : ℝ)) *
          ‖∑ n ∈ Finset.Icc 1 M,
            c n * Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (n : ℂ) / (M : ℂ))‖ := by
  have : NeZero M := ⟨Nat.pos_iff_ne_zero.mp hM⟩
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hid : ∑ n ∈ Finset.Icc 1 N, c n =
      (1 / (M : ℂ)) * ∑ h ∈ Finset.range M,
        (∑ k ∈ Finset.Icc 1 N,
          Complex.exp (-2 * Real.pi * Complex.I * (h : ℂ) * (k : ℂ) / (M : ℂ))) *
        (∑ n ∈ Finset.Icc 1 M,
          c n * Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (n : ℂ) / (M : ℂ))) := by
    have hreord : (1 / (M : ℂ)) * ∑ h ∈ Finset.range M,
        (∑ k ∈ Finset.Icc 1 N,
          Complex.exp (-2 * Real.pi * Complex.I * (h : ℂ) * (k : ℂ) / (M : ℂ))) *
        (∑ n ∈ Finset.Icc 1 M,
          c n * Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (n : ℂ) / (M : ℂ))) =
        ∑ n ∈ Finset.Icc 1 M, c n *
          ((1 / (M : ℂ)) * ∑ k ∈ Finset.Icc 1 N, ∑ h ∈ Finset.range M,
            Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) *
              (((n : ℤ) - (k : ℤ) : ℤ) : ℂ) / (M : ℂ))) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun h _ ↦ ?_
      have hexp : Complex.exp (-2 * Real.pi * Complex.I * (h : ℂ) * (k : ℂ) / (M : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (n : ℂ) / (M : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) *
            (((n : ℤ) - (k : ℤ) : ℤ) : ℂ) / (M : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination (1 / (M : ℂ)) * c n * hexp
    rw [hreord]
    have hinner (n : ℕ) (hn : n ∈ Finset.Icc 1 M) :
        c n * ((1 / (M : ℂ)) * ∑ k ∈ Finset.Icc 1 N, ∑ h ∈ Finset.range M,
          Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) *
            (((n : ℤ) - (k : ℤ) : ℤ) : ℂ) / (M : ℂ))) =
        if n ∈ Finset.Icc 1 N then c n else 0 := by
      simp_rw [GaussSum.sum_range_exp_sub_div_eq_ite]
      have hmod (k : ℕ) (hk : k ∈ Finset.Icc 1 N) :
          ((n : ℤ) : ZMod M) = ((k : ℤ) : ZMod M) ↔ k = n := by
        rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]; rw [Finset.mem_Icc] at hn hk
        refine ⟨fun ⟨q, hq⟩ ↦ ?_, by rintro rfl; exact ⟨0, by simp⟩⟩
        rcases lt_trichotomy q 0 with hq0 | rfl | hq0
        · have : (M : ℤ) * q ≤ -(M : ℤ) := by nlinarith
          omega
        · omega
        · have : (M : ℤ) ≤ (M : ℤ) * q := by nlinarith
          omega
      have hite (k : ℕ) (hk : k ∈ Finset.Icc 1 N) :
          (if ((n : ℤ) : ZMod M) = ((k : ℤ) : ZMod M) then (M : ℂ) else 0) =
            if k = n then (M : ℂ) else 0 := by
        by_cases hkn : k = n
        · simp [hkn]
        · have hne : ((n : ℤ) : ZMod M) ≠ ((k : ℤ) : ZMod M) := fun h ↦ hkn ((hmod k hk).1 h)
          rw [ite_eq_right hkn, ite_eq_right hne]
      rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' (Finset.Icc 1 N) n]
      by_cases hnN : n ∈ Finset.Icc 1 N <;> simp [hnN, hM_ne]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 M).filter (· ∈ Finset.Icc 1 N) = Finset.Icc 1 N := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt]
  rw [hid, norm_mul, norm_div, norm_one, Complex.norm_natCast,
    show Finset.range M = insert 0 (Finset.Icc 1 (M - 1)) by
      ext h; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp)]
  have h0_term :
      ‖(∑ k ∈ Finset.Icc 1 N,
          Complex.exp (-2 * Real.pi * Complex.I * ((0 : ℕ) : ℂ) * (k : ℂ) / (M : ℂ))) *
        (∑ n ∈ Finset.Icc 1 M,
          c n * Complex.exp (2 * Real.pi * Complex.I * ((0 : ℕ) : ℂ) * (n : ℂ) / (M : ℂ)))‖ =
        (N : ℝ) * ‖∑ n ∈ Finset.Icc 1 M, c n‖ := by simp
  have hrest_norm :
      ‖∑ h ∈ Finset.Icc 1 (M - 1),
        (∑ k ∈ Finset.Icc 1 N,
          Complex.exp (-2 * Real.pi * Complex.I * (h : ℂ) * (k : ℂ) / (M : ℂ))) *
        (∑ n ∈ Finset.Icc 1 M,
          c n * Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (n : ℂ) / (M : ℂ)))‖ ≤
      ((M : ℝ) / 2) * ∑ h ∈ Finset.Icc 1 (M - 1), (1 / (min h (M - h) : ℝ)) *
        ‖∑ n ∈ Finset.Icc 1 M,
          c n * Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (n : ℂ) / (M : ℂ))‖ := by
    calc ‖∑ h ∈ Finset.Icc 1 (M - 1), _‖
        ≤ ∑ h ∈ Finset.Icc 1 (M - 1),
            ‖(∑ k ∈ Finset.Icc 1 N,
              Complex.exp (-2 * Real.pi * Complex.I * (h : ℂ) * (k : ℂ) / (M : ℂ))) *
            (∑ n ∈ Finset.Icc 1 M,
              c n * Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (n : ℂ) / (M : ℂ)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ h ∈ Finset.Icc 1 (M - 1), ((M : ℝ) / (2 * (min h (M - h) : ℝ))) *
            ‖∑ n ∈ Finset.Icc 1 M,
              c n * Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (n : ℂ) / (M : ℂ))‖ := by
          refine Finset.sum_le_sum fun h hh ↦ ?_; rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (norm_sum_exp_Icc_le hM (Finset.mem_Icc.mp hh).1
            (Finset.mem_Icc.mp hh).2) (norm_nonneg _)
      _ = ((M : ℝ) / 2) * ∑ h ∈ Finset.Icc 1 (M - 1), (1 / (min h (M - h) : ℝ)) *
            ‖∑ n ∈ Finset.Icc 1 M,
              c n * Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (n : ℂ) / (M : ℂ))‖ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  calc (1 / (M : ℝ)) * ‖_ + _‖
      ≤ (1 / (M : ℝ)) * (‖_‖ + ‖_‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ (1 / (M : ℝ)) * ((N : ℝ) * ‖∑ n ∈ Finset.Icc 1 M, c n‖ +
          ((M : ℝ) / 2) * ∑ h ∈ Finset.Icc 1 (M - 1), (1 / (min h (M - h) : ℝ)) *
            ‖∑ n ∈ Finset.Icc 1 M, c n * Complex.exp (2 * Real.pi * Complex.I *
              (h : ℂ) * (n : ℂ) / (M : ℂ))‖) := by
        rw [← h0_term]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hrest_norm) (by positivity)
    _ ≤ (1 / (M : ℝ)) * ((M : ℝ) * ‖∑ n ∈ Finset.Icc 1 M, c n‖ +
          ((M : ℝ) / 2) * ∑ h ∈ Finset.Icc 1 (M - 1), (1 / (min h (M - h) : ℝ)) *
            ‖∑ n ∈ Finset.Icc 1 M, c n * Complex.exp (2 * Real.pi * Complex.I *
              (h : ℂ) * (n : ℂ) / (M : ℂ))‖) := by gcongr
    _ = ‖∑ n ∈ Finset.Icc 1 M, c n‖ +
          (1 / 2 : ℝ) * ∑ h ∈ Finset.Icc 1 (M - 1), (1 / (min h (M - h) : ℝ)) *
            ‖∑ n ∈ Finset.Icc 1 M, c n * Complex.exp (2 * Real.pi * Complex.I *
              (h : ℂ) * (n : ℂ) / (M : ℂ))‖ := by field_simp [hM_pos.ne']

/-- **Cyclic discrete Fourier completion inequality for `GaussSum.quadWeylSum`**:
for all `N ≤ M`, `1 ≤ M`, and `(x, t) ∈ ℝ × ℝ`,
`‖GaussSum.quadWeylSum N x t‖ ≤ ‖GaussSum.quadWeylSum M x t‖ +
  (1 / 2) * ∑ h ∈ Finset.Icc 1 (M - 1), (1 / (min h (M - h) : ℝ)) *
    ‖GaussSum.quadWeylSum M (x + h / M) t‖`. -/
theorem norm_quadWeylSum_le_cyclicCompletion {N M : ℕ} (hNM : N ≤ M) (hM : 1 ≤ M) (x t : ℝ) :
    ‖GaussSum.quadWeylSum N x t‖ ≤
      ‖GaussSum.quadWeylSum M x t‖ +
        (1 / 2 : ℝ) * ∑ h ∈ Finset.Icc 1 (M - 1), (1 / (min h (M - h) : ℝ)) *
          ‖GaussSum.quadWeylSum M (x + (h : ℝ) / (M : ℝ)) t‖ := by
  let c : ℕ → ℂ := fun n ↦
    Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ) + (n : ℂ) ^ 2 * (t : ℂ)))
  have hcomp := norm_partialSum_le_cyclicCompletion c hNM hM
  have hN_eq : ∑ n ∈ Finset.Icc 1 N, c n = GaussSum.quadWeylSum N x t := by
    rw [GaussSum.quadWeylSum_def]
  have hM_eq : ∑ n ∈ Finset.Icc 1 M, c n = GaussSum.quadWeylSum M x t := by
    rw [GaussSum.quadWeylSum_def]
  have hshift_eq (h : ℕ) :
      ∑ n ∈ Finset.Icc 1 M, c n * Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (n : ℂ) /
        (M : ℂ)) = GaussSum.quadWeylSum M (x + (h : ℝ) / (M : ℝ)) t := by
    rw [GaussSum.quadWeylSum_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp [c]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hN_eq, hM_eq] at hcomp
  simpa only [hshift_eq] using hcomp

end AddCircle
end
end
