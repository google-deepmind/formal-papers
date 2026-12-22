module

public import PaperLib.NumberTheory.Multiplicative.Random.EulerTilt

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Probability.Independence.Integration
import PaperLib.NumberTheory.Multiplicative.Random.Orthogonality

/-!
# Single-Prime and Block-Level Tilted Moment Bounds

Quantitative estimates for the tilted prime-factor log-modulus random variables
$$X_p^{(S)}(t, \omega) = -2\log |1 - f(p, \omega) p^{-1/2 - it}|, \qquad
  X_p^{(R)}(t, \omega) = 2\log |1 + f(p, \omega) p^{-1/2 - it}|$$
under the product Radon–Nikodym tilted measure `primeTiltMeasure`, proved completely under
standard Lean axioms:

- elementary Taylor bounds for $-\log(1 - u)$, $\log(1 + u)$, and $e^y$, plus the convergent
  tail bound $\sum_{n \in S} n^{-3/2} \le 2$;
- single-prime tilted mean, variance, and bilateral MGF bounds for Steinhaus and Rademacher
  factors at primes $p \ge 11$;
- block-level mean-zero, variance-additivity, and bilateral sub-exponential MGF bounds for prime
  blocks $B \subseteq S$, feeding directly into `logarithmic_barrier_ballot_bound`.

## References

- A. J. Harper, *Moments of random multiplicative functions, I: Low moments, better than squareroot
  cancellation, and critical multiplicative chaos*, Forum of Mathematics, Pi **8** (2020), e1,
  DOI: `10.1017/fmp.2019.7`.
* William Verreault, *Almost sure upper bound for sums of random multiplicative functions and
  critical chaos*, arXiv:2608.21354 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory RandomMultiplicative Set
open scoped ENNReal NNReal Real

namespace PaperLib.RandomMultiplicative

/-! ### 1. Elementary Taylor and Convergent-Tail Bounds -/

/-- Third-order Taylor bound for $-\log(1 - u)$ on $[-4/5, 4/5]$:
$|-\log(1 - u) - (u + u^2 / 2)| \le 5 |u|^3$. -/
theorem abs_neg_log_one_sub_sub_le {u : ℝ} (hu : |u| ≤ 4 / 5) :
    |-Real.log (1 - u) - (u + u ^ 2 / 2)| ≤ 5 * |u| ^ 3 := by
  let h : ℝ → ℝ := fun s ↦ -Real.log (1 - s) - (s + s ^ 2 / 2)
  have hh0 : h 0 = 0 := by simp [h]
  have hconv : Convex ℝ (Set.Icc (-|u|) |u|) := convex_Icc _ _
  have hderiv : ∀ s ∈ Set.Icc (-|u|) |u|,
      HasDerivAt h (s ^ 2 / (1 - s)) s := fun s hs ↦ by
    have h1s : 0 < 1 - s := by linarith [hs.2, hu]
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := (hasDerivAt_id s).const_sub (1 : ℝ)
    have hlog : HasDerivAt (fun x ↦ -Real.log (1 - x)) (-((-1) / (1 - s))) s :=
      (h1.log (ne_of_gt h1s)).neg
    have hpoly : HasDerivAt (fun x : ℝ ↦ x + x ^ 2 / 2) (1 + s) s := by
      have hid : HasDerivAt (fun x : ℝ ↦ x) 1 s := hasDerivAt_id s
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) ((2 * s ^ 1) / 2) s :=
        (hasDerivAt_pow 2 s).div_const 2
      convert hid.add hsq using 1; ring
    convert hlog.sub hpoly using 1; field_simp [ne_of_gt h1s]; ring
  have hbd : ∀ s ∈ Set.Icc (-|u|) |u|, ‖s ^ 2 / (1 - s)‖ ≤ 5 * |u| ^ 2 := fun s hs ↦ by
    have hs_abs : |s| ≤ |u| := abs_le.mpr hs
    have h1s : (1 / 5 : ℝ) ≤ 1 - s := by linarith [hs.2, hu]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg s) (by linarith))]
    have hs2 : s ^ 2 ≤ |u| ^ 2 := by
      rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg s) hs_abs 2
    calc s ^ 2 / (1 - s) ≤ |u| ^ 2 / (1 / 5) :=
          div_le_div₀ (sq_nonneg |u|) hs2 (by norm_num) h1s
      _ = 5 * |u| ^ 2 := by ring
  have hmem0 : (0 : ℝ) ∈ Set.Icc (-|u|) |u| := ⟨by linarith [abs_nonneg u], abs_nonneg u⟩
  have hlip := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hderiv s hs).hasDerivWithinAt) hbd hmem0 (abs_le.mp le_rfl)
  rw [hh0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hlip
  calc |h u| ≤ 5 * |u| ^ 2 * |u| := hlip
    _ = 5 * |u| ^ 3 := by ring

/-- Third-order Taylor bound for $\log(1 + u)$ on $[-4/5, 4/5]$:
$|\log(1 + u) - (u - u^2 / 2)| \le 5 |u|^3$. -/
theorem abs_log_one_add_sub_le {u : ℝ} (hu : |u| ≤ 4 / 5) :
    |Real.log (1 + u) - (u - u ^ 2 / 2)| ≤ 5 * |u| ^ 3 := by
  have h := abs_neg_log_one_sub_sub_le (u := -u) (by simpa using hu)
  have heq : |-Real.log (1 - -u) - (-u + (-u) ^ 2 / 2)| =
      |Real.log (1 + u) - (u - u ^ 2 / 2)| := by rw [← abs_neg]; congr 1; ring_nf
  rw [← heq]; simpa only [abs_neg] using h

/-- Elementary quadratic upper bound $e^y \le 1 + y + 2 y^2$ for $|y| \le 2$. -/
theorem exp_le_one_add_add_two_sq {y : ℝ} (hy : |y| ≤ 2) :
    Real.exp y ≤ 1 + y + 2 * y ^ 2 := by
  let x : ℝ := y / 2
  have hx : |x| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hbd := Real.exp_bound hx (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hbd
  have hexp_x : Real.exp x ≤ 1 + x + (3 / 4 : ℝ) * x ^ 2 := by
    have h1 := (abs_sub_le_iff.mp hbd).1
    have h2 : |x| ^ 2 * (((2 : ℕ).succ : ℝ) / (((2 : ℕ).factorial : ℝ) * (2 : ℝ))) =
        (3 / 4 : ℝ) * x ^ 2 := by rw [sq_abs]; norm_num; ring
    linarith
  have hsq : Real.exp y ≤ (1 + x + (3 / 4 : ℝ) * x ^ 2) ^ 2 := by
    have heq : Real.exp y = (Real.exp x) ^ 2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [heq]
    exact pow_le_pow_left₀ (Real.exp_pos x).le hexp_x 2
  have hx3 : x ^ 3 ≤ x ^ 2 := by
    have hx_le : x ≤ 1 := (abs_le.mp hx).2
    nlinarith [sq_nonneg x]
  have hx4 : x ^ 4 ≤ x ^ 2 := by
    have hx2_le : x ^ 2 ≤ 1 := by
      rw [← sq_abs x]
      nlinarith [abs_nonneg x, hx]
    nlinarith [sq_nonneg x]
  have hy_eq : y = 2 * x := by ring
  have hexpand : (1 + x + (3 / 4 : ℝ) * x ^ 2) ^ 2 =
      1 + 2 * x + (5 / 2 : ℝ) * x ^ 2 + (3 / 2 : ℝ) * x ^ 3 + (9 / 16 : ℝ) * x ^ 4 := by ring
  rw [hy_eq] at hsq ⊢
  nlinarith [sq_nonneg x, hsq, hexpand, hx3, hx4]

/-- Elementary convergent tail bound: for any finite set $S$ of integers $\ge 2$,
$\sum_{n \in S} (n \sqrt{n})^{-1} \le 2$. -/
theorem sum_rpow_neg_three_halves_le {S : Finset ℕ} (hS : ∀ n ∈ S, 2 ≤ n) :
    ∑ n ∈ S, 1 / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤ 2 := by
  by_cases hne : S.Nonempty
  · let M : ℕ := S.max' hne
    have hsub : S ⊆ Finset.Icc 2 M := fun n hn ↦
      Finset.mem_Icc.mpr ⟨hS n hn, Finset.le_max' S n hn⟩
    have hstep : ∀ n : ℕ, 2 ≤ n →
        1 / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤
          2 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 2 / Real.sqrt (n : ℝ) := fun n hn ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hsn1_pos : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn1_pos
      have hsn1_le : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n 1)
      have hdiff : Real.sqrt (n : ℝ) ^ 2 - Real.sqrt ((n - 1 : ℕ) : ℝ) ^ 2 = 1 := by
        rw [Real.sq_sqrt hn_pos.le, Real.sq_sqrt hn1_pos.le]
        have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
        linarith
      have hsub_eq : 2 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 2 / Real.sqrt (n : ℝ) =
          2 / (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) *
            (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ))) := by
        have hsum_pos : 0 < Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) := by positivity
        field_simp [ne_of_gt hsn_pos, ne_of_gt hsn1_pos, ne_of_gt hsum_pos]
        nlinarith [hdiff]
      rw [hsub_eq]
      have hden_le : Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) *
          (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) ≤
          2 * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
          Real.mul_self_sqrt hn_pos.le
        nlinarith [hsn1_le, hsn_pos, hsn1_pos, hsq]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have htele : ∀ m : ℕ, 1 ≤ m →
        ∑ n ∈ Finset.Icc 2 (m + 1),
          (2 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 2 / Real.sqrt (n : ℝ)) =
          2 - 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
      intro m hm
      induction m with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = 0
        · subst hk
          simp [Finset.Icc_self]
        · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
          have hIcc : Finset.Icc 2 (k + 1 + 1) =
              insert (k + 2) (Finset.Icc 2 (k + 1)) := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          rw [hIcc, Finset.sum_insert (by simp), ih hk1]
          have : k + 2 - 1 = k + 1 := by omega
          rw [this]
          ring
    have hM2 : 2 ≤ M := hS M (Finset.max'_mem S hne)
    calc ∑ n ∈ S, 1 / ((n : ℝ) * Real.sqrt (n : ℝ))
        ≤ ∑ n ∈ Finset.Icc 2 M, 1 / ((n : ℝ) * Real.sqrt (n : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ ∑ n ∈ Finset.Icc 2 M,
            (2 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 2 / Real.sqrt (n : ℝ)) :=
          Finset.sum_le_sum fun n hn ↦ hstep n (Finset.mem_Icc.mp hn).1
      _ = 2 - 2 / Real.sqrt (M : ℝ) := by
          have hM_eq : M = (M - 1) + 1 := by omega
          have h := htele (M - 1) (by omega)
          simpa [← hM_eq] using h
      _ ≤ 2 := by
          have : 0 ≤ 2 / Real.sqrt (M : ℝ) := by positivity
          linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    norm_num

/-! ### 2. Complex Log-Modulus Taylor Expansions -/

private lemma abs_steinhaus_log_factor_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 3) :
    |-2 * Real.log ‖1 - z‖| ≤ 3 * ‖z‖ := by
  have hlow : 1 - ‖z‖ ≤ ‖1 - z‖ := by
    have := norm_sub_norm_le (1 : ℂ) z
    rwa [norm_one] at this
  have hhi : ‖1 - z‖ ≤ 1 + ‖z‖ := by
    calc ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le 1 z
      _ = 1 + ‖z‖ := by rw [norm_one]
  have hpos_low : 0 < 1 - ‖z‖ := by linarith
  have hpos_z : 0 < ‖1 - z‖ := lt_of_lt_of_le hpos_low hlow
  rw [abs_le]
  constructor
  · have hlog : Real.log ‖1 - z‖ ≤ ‖z‖ := by
      calc Real.log ‖1 - z‖ ≤ Real.log (1 + ‖z‖) := Real.log_le_log hpos_z hhi
        _ ≤ (1 + ‖z‖) - 1 := Real.log_le_sub_one_of_pos (by linarith [norm_nonneg z])
        _ = ‖z‖ := by ring
    linarith [norm_nonneg z]
  · have hlog : -Real.log ‖1 - z‖ ≤ (3 / 2 : ℝ) * ‖z‖ := by
      have h1 : -Real.log ‖1 - z‖ ≤ Real.log ((1 - ‖z‖)⁻¹) := by
        rw [Real.log_inv]
        exact neg_le_neg (Real.log_le_log hpos_low hlow)
      have h2 : Real.log ((1 - ‖z‖)⁻¹) ≤ (1 - ‖z‖)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr hpos_low)
      have h3 : (1 - ‖z‖)⁻¹ - 1 = ‖z‖ / (1 - ‖z‖) := by
        field_simp [ne_of_gt hpos_low]
        ring
      have h4 : ‖z‖ / (1 - ‖z‖) ≤ ‖z‖ / (2 / 3) :=
        div_le_div_of_nonneg_left (norm_nonneg z) (by norm_num) (by linarith)
      linarith
    linarith

private lemma abs_rademacher_log_factor_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 3) :
    |2 * Real.log ‖1 + z‖| ≤ 3 * ‖z‖ := by
  have h := abs_steinhaus_log_factor_le (z := -z) (by simpa using hz)
  simpa [sub_neg_eq_add, abs_neg] using h

private lemma steinhaus_log_expansion {z : ℂ} (hz : ‖z‖ ≤ 1 / 3) :
    |-2 * Real.log ‖1 - z‖ - (2 * z.re + (z ^ 2).re)| ≤ 70 * ‖z‖ ^ 3 := by
  have h1z_pos : 0 < ‖1 - z‖ := by
    have := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one] at this
    linarith
  let u : ℝ := 2 * z.re - ‖z‖ ^ 2
  have hnorm_sq : ‖1 - z‖ ^ 2 = 1 - u := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub, u,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hlog_eq : -2 * Real.log ‖1 - z‖ = -Real.log (1 - u) := by
    rw [← hnorm_sq, Real.log_pow]
    ring
  have hre_le : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have hu_bd : |u| ≤ (7 / 3 : ℝ) * ‖z‖ := by
    calc |u| = |2 * z.re - ‖z‖ ^ 2| := rfl
      _ ≤ |2 * z.re| + |‖z‖ ^ 2| := abs_sub _ _
      _ = 2 * |z.re| + ‖z‖ ^ 2 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_nonneg (sq_nonneg ‖z‖)]
      _ ≤ 2 * ‖z‖ + (1 / 3 : ℝ) * ‖z‖ := by nlinarith [norm_nonneg z]
      _ = (7 / 3 : ℝ) * ‖z‖ := by ring
  have hu_le : |u| ≤ 4 / 5 := by linarith
  have htay := abs_neg_log_one_sub_sub_le hu_le
  have hz2_re : (z ^ 2).re = 2 * z.re ^ 2 - ‖z‖ ^ 2 := by
    rw [sq, Complex.mul_re, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have halg : u + u ^ 2 / 2 - (2 * z.re + (z ^ 2).re) =
      -2 * z.re * ‖z‖ ^ 2 + ‖z‖ ^ 4 / 2 := by
    rw [hz2_re]
    dsimp only [u]
    ring
  have herr1 : |u + u ^ 2 / 2 - (2 * z.re + (z ^ 2).re)| ≤ (13 / 6 : ℝ) * ‖z‖ ^ 3 := by
    rw [halg]
    calc |-2 * z.re * ‖z‖ ^ 2 + ‖z‖ ^ 4 / 2|
        ≤ |-2 * z.re * ‖z‖ ^ 2| + |‖z‖ ^ 4 / 2| := abs_add_le _ _
      _ = 2 * |z.re| * ‖z‖ ^ 2 + ‖z‖ ^ 4 / 2 := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_nonneg (sq_nonneg ‖z‖),
            abs_of_nonneg (div_nonneg (pow_nonneg (norm_nonneg z) 4) (by norm_num))]
      _ ≤ 2 * ‖z‖ * ‖z‖ ^ 2 + (1 / 3 : ℝ) * ‖z‖ ^ 3 / 2 := by
          have h1 : 2 * |z.re| * ‖z‖ ^ 2 ≤ 2 * ‖z‖ * ‖z‖ ^ 2 := by
            nlinarith [sq_nonneg ‖z‖]
          have h2 : ‖z‖ ^ 4 ≤ (1 / 3 : ℝ) * ‖z‖ ^ 3 := by
            have : 0 ≤ ‖z‖ ^ 3 := pow_nonneg (norm_nonneg z) 3
            nlinarith
          linarith
      _ = (13 / 6 : ℝ) * ‖z‖ ^ 3 := by ring
  have hu3 : 5 * |u| ^ 3 ≤ 5 * ((7 / 3 : ℝ) * ‖z‖) ^ 3 := by
    have := pow_le_pow_left₀ (abs_nonneg u) hu_bd 3
    linarith
  rw [hlog_eq]
  have htri : |-Real.log (1 - u) - (2 * z.re + (z ^ 2).re)| ≤
      |-Real.log (1 - u) - (u + u ^ 2 / 2)| + |u + u ^ 2 / 2 - (2 * z.re + (z ^ 2).re)| := by
    have := abs_add_le (-Real.log (1 - u) - (u + u ^ 2 / 2))
      (u + u ^ 2 / 2 - (2 * z.re + (z ^ 2).re))
    simpa [sub_add_sub_cancel] using this
  have hcoeff : 5 * ((7 / 3 : ℝ) * ‖z‖) ^ 3 + (13 / 6 : ℝ) * ‖z‖ ^ 3 ≤ 70 * ‖z‖ ^ 3 := by
    have : 0 ≤ ‖z‖ ^ 3 := pow_nonneg (norm_nonneg z) 3
    nlinarith
  linarith

private lemma rademacher_log_expansion {z : ℂ} (hz : ‖z‖ ≤ 1 / 3) :
    |2 * Real.log ‖1 + z‖ - (2 * z.re - (z ^ 2).re)| ≤ 70 * ‖z‖ ^ 3 := by
  have h := steinhaus_log_expansion (z := -z) (by simpa using hz)
  have heq : |-2 * Real.log ‖1 - -z‖ - (2 * (-z).re + ((-z) ^ 2).re)| =
      |2 * Real.log ‖1 + z‖ - (2 * z.re - (z ^ 2).re)| := by
    rw [← abs_neg]
    simp only [sub_neg_eq_add, Complex.neg_re, neg_sq]
    congr 1
    ring
  rw [← heq]
  simpa only [norm_neg] using h

private lemma steinhaus_weight_approx {z : ℂ} (hz : ‖z‖ ≤ 1 / 3) :
    |(1 - ‖z‖ ^ 2) * (‖1 - z‖ ^ 2)⁻¹ - (1 + 2 * z.re)| ≤ 30 * ‖z‖ ^ 2 := by
  let u : ℝ := 2 * z.re - ‖z‖ ^ 2
  have hnorm_sq : ‖1 - z‖ ^ 2 = 1 - u := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub, u,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hre_le : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have hu_bd : |u| ≤ (7 / 3 : ℝ) * ‖z‖ := by
    calc |u| ≤ |2 * z.re| + |‖z‖ ^ 2| := abs_sub _ _
      _ = 2 * |z.re| + ‖z‖ ^ 2 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_nonneg (sq_nonneg ‖z‖)]
      _ ≤ 2 * ‖z‖ + (1 / 3 : ℝ) * ‖z‖ := by nlinarith [norm_nonneg z]
      _ = (7 / 3 : ℝ) * ‖z‖ := by ring
  have h1u : (2 / 9 : ℝ) ≤ 1 - u := by
    have : u ≤ (7 / 3 : ℝ) * (1 / 3) := by linarith [(abs_le.mp hu_bd).2]
    linarith
  have h1u_pos : 0 < 1 - u := by linarith
  have hinv : (1 - u)⁻¹ - (1 + 2 * z.re) = -‖z‖ ^ 2 + u ^ 2 / (1 - u) := by
    field_simp [ne_of_gt h1u_pos]
    dsimp only [u]
    ring
  have hinv_bd : |(1 - u)⁻¹ - (1 + 2 * z.re)| ≤ 26 * ‖z‖ ^ 2 := by
    rw [hinv]
    have hu2 : u ^ 2 ≤ (49 / 9 : ℝ) * ‖z‖ ^ 2 := by
      rw [← sq_abs u]
      have := pow_le_pow_left₀ (abs_nonneg u) hu_bd 2
      nlinarith
    have hq : u ^ 2 / (1 - u) ≤ (49 / 2 : ℝ) * ‖z‖ ^ 2 := by
      calc u ^ 2 / (1 - u) ≤ ((49 / 9 : ℝ) * ‖z‖ ^ 2) / (2 / 9) :=
            div_le_div₀ (by positivity) hu2 (by norm_num) h1u
        _ = (49 / 2 : ℝ) * ‖z‖ ^ 2 := by ring
    calc |-‖z‖ ^ 2 + u ^ 2 / (1 - u)|
        ≤ |-‖z‖ ^ 2| + |u ^ 2 / (1 - u)| := abs_add_le _ _
      _ = ‖z‖ ^ 2 + u ^ 2 / (1 - u) := by
          rw [abs_neg, abs_of_nonneg (sq_nonneg _),
            abs_of_nonneg (div_nonneg (sq_nonneg _) h1u_pos.le)]
      _ ≤ 26 * ‖z‖ ^ 2 := by linarith [sq_nonneg ‖z‖]
  have h1u_tight : (4 / 9 : ℝ) ≤ 1 - u := by
    rw [← hnorm_sq]
    have h1 : (2 / 3 : ℝ) ≤ ‖1 - z‖ := by
      have := norm_sub_norm_le (1 : ℂ) z
      rw [norm_one] at this
      linarith
    nlinarith
  have hinv_tight : (1 - u)⁻¹ ≤ 9 / 4 := by
    rw [inv_le_comm₀ h1u_pos (by norm_num)]
    norm_num
    linarith
  rw [hnorm_sq]
  have hsplit : (1 - ‖z‖ ^ 2) * (1 - u)⁻¹ - (1 + 2 * z.re) =
      ((1 - u)⁻¹ - (1 + 2 * z.re)) - ‖z‖ ^ 2 * (1 - u)⁻¹ := by ring
  rw [hsplit]
  calc |((1 - u)⁻¹ - (1 + 2 * z.re)) - ‖z‖ ^ 2 * (1 - u)⁻¹|
      ≤ |(1 - u)⁻¹ - (1 + 2 * z.re)| + |‖z‖ ^ 2 * (1 - u)⁻¹| := abs_sub _ _
    _ = |(1 - u)⁻¹ - (1 + 2 * z.re)| + ‖z‖ ^ 2 * (1 - u)⁻¹ := by
        rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr h1u_pos.le))]
    _ ≤ 26 * ‖z‖ ^ 2 + (9 / 4 : ℝ) * ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖z‖]
    _ ≤ 30 * ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖z‖]

/-! ### 3. Single-Prime Tilted Weights and Log-Modulus Coordinates -/

/-- Single-prime Steinhaus tilt weight
$w_p^{(S)}(t, w) = (1 - 1/p) \|1 - w p^{-1/2 - it}\|^{-2}$. -/
@[expose] def steinhausTiltWeight (t : ℝ) (p : ℕ) (w : ℂ) : ℝ :=
  (1 - 1 / (p : ℝ)) * (‖1 - w * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖ ^ 2)⁻¹

/-- Single-prime Rademacher tilt weight
$w_p^{(R)}(t, w) = (1 + 1/p)^{-1} \|1 + w p^{-1/2 - it}\|^2$. -/
@[expose] def rademacherTiltWeight (t : ℝ) (p : ℕ) (w : ℂ) : ℝ :=
  (1 + 1 / (p : ℝ))⁻¹ * ‖1 + w * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖ ^ 2

/-- Single-prime Steinhaus log-modulus coordinate $-2 \log \|1 - w p^{-1/2 - it}\|$. -/
@[expose] def steinhausLogCoord (t : ℝ) (p : ℕ) (w : ℂ) : ℝ :=
  -2 * Real.log ‖1 - w * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖

/-- Single-prime Rademacher log-modulus coordinate $2 \log \|1 + w p^{-1/2 - it}\|$. -/
@[expose] def rademacherLogCoord (t : ℝ) (p : ℕ) (w : ℂ) : ℝ :=
  2 * Real.log ‖1 + w * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖

theorem steinhausTiltWeight_def (t : ℝ) (p : ℕ) (w : ℂ) : steinhausTiltWeight t p w =
    (1 - 1 / (p : ℝ)) * (‖1 - w * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖ ^ 2)⁻¹ := rfl

theorem rademacherTiltWeight_def (t : ℝ) (p : ℕ) (w : ℂ) : rademacherTiltWeight t p w =
    (1 + 1 / (p : ℝ))⁻¹ * ‖1 + w * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖ ^ 2 := rfl

theorem steinhausLogCoord_def (t : ℝ) (p : ℕ) (w : ℂ) : steinhausLogCoord t p w =
    -2 * Real.log ‖1 - w * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖ := rfl

theorem rademacherLogCoord_def (t : ℝ) (p : ℕ) (w : ℂ) : rademacherLogCoord t p w =
    2 * Real.log ‖1 + w * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖ := rfl

@[simp] theorem steinhausLogCoord_zero (t : ℝ) (p : ℕ) : steinhausLogCoord t p 0 = 0 := by
  simp [steinhausLogCoord]

@[simp] theorem rademacherLogCoord_zero (t : ℝ) (p : ℕ) : rademacherLogCoord t p 0 = 0 := by
  simp [rademacherLogCoord]

private lemma four_re_sq_eq (z : ℂ) :
    4 * z.re ^ 2 = 2 * ‖z‖ ^ 2 + 2 * (z ^ 2).re := by
  rw [show z ^ 2 = z * z by ring, Complex.mul_re, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma abs_integral_le_integral_abs_real {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (g : Ω → ℝ) :
    |∫ ω, g ω ∂μ| ≤ ∫ ω, |g ω| ∂μ := by
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm g

private lemma prime_cpow_half_sq_re (p : ℕ) (hp : p.Prime) (t : ℝ) :
    (((p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) ^ 2).re =
      Real.cos (2 * t * Real.log (p : ℝ)) / (p : ℝ) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  rw [sq, ← Complex.cpow_add _ _ hp0, Complex.cpow_def_of_ne_zero hp0]
  have hlog : Complex.log (p : ℂ) = (Real.log (p : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hp_pos.le]
  rw [hlog]
  have hexp : ((Real.log (p : ℝ) : ℂ) *
      (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I) + -((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) =
      ((-Real.log (p : ℝ) : ℝ) : ℂ) + ((-(2 * t * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_add_mul_I]
  simp only [Complex.mul_re, Complex.exp_ofReal_re, Complex.exp_ofReal_im,
    Complex.add_re, Complex.cos_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, sub_zero, zero_mul, add_zero, Real.cos_neg, Real.exp_neg, Real.exp_log hp_pos]
  ring

private lemma inv_sqrt_le_one_third {p : ℕ} (hp : 11 ≤ p) :
    (Real.sqrt (p : ℝ))⁻¹ ≤ 1 / 3 := by
  have h3 : (3 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 9 ≤ p))
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  linarith

private lemma steinhaus_integral_prime_sq_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : IsSteinhausRandomMult μ f)
    {p : ℕ} (hp : p.Prime) :
    ∫ ω, (f p ω) ^ 2 ∂μ = 0 := by
  have h := hf.integral_mul_conj_eq (p * p) 1
  have hne : p * p ≠ 1 := by
    have := hp.two_le
    nlinarith
  simp only [hne] at h
  have hcongr : (fun ω ↦ f (p * p) ω * starRingEnd ℂ (f 1 ω)) = fun ω ↦ (f p ω) ^ 2 := by
    ext ω
    rw [hf.map_mul p p ω, hf.apply_one ω, map_one, mul_one, sq]
  rwa [hcongr] at h

/-- Single-prime Steinhaus tilted mean, variance, and bilateral MGF bounds for $p \ge 11$. -/
theorem IsSteinhausRandomMult.single_prime_tilted_bounds {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : IsSteinhausRandomMult μ f)
    {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) (t : ℝ) :
    let w := steinhausTiltWeight t p
    let X := steinhausLogCoord t p
    let m := ∫ ω, w (f p ω) * X (f p ω) ∂μ
    let v := ∫ ω, w (f p ω) * (X (f p ω) - m) ^ 2 ∂μ
    (∀ ω, 0 ≤ w (f p ω) ∧ w (f p ω) ≤ 3) ∧
    (∫ ω, w (f p ω) ∂μ = 1) ∧
    (∀ ω, |X (f p ω)| ≤ 3 / Real.sqrt (p : ℝ)) ∧
    |m - 2 / (p : ℝ)| ≤ 210 / ((p : ℝ) * Real.sqrt (p : ℝ)) ∧
    |v - 2 / (p : ℝ)| ≤ 650 / ((p : ℝ) * Real.sqrt (p : ℝ)) ∧
    (∫ ω, w (f p ω) * Real.exp (X (f p ω) - m) ∂μ ≤ Real.exp (2 * v)) ∧
    (∫ ω, w (f p ω) * Real.exp (-(X (f p ω) - m)) ∂μ ≤ Real.exp (2 * v)) := by
  have := hf.isProbabilityMeasure
  dsimp only
  set w := steinhausTiltWeight t p
  set X := steinhausLogCoord t p
  set m := ∫ ω, w (f p ω) * X (f p ω) ∂μ
  set v := ∫ ω, w (f p ω) * (X (f p ω) - m) ^ 2 ∂μ
  let ζ : ℂ := (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))
  let z : Ω → ℂ := fun ω ↦ f p ω * ζ
  have hζ_norm : ‖ζ‖ = (Real.sqrt (p : ℝ))⁻¹ := norm_prime_cpow_half p hp t
  have hz_norm : ∀ ω, ‖z ω‖ = (Real.sqrt (p : ℝ))⁻¹ := fun ω ↦ by
    simp only [z, norm_mul, hf.norm_prime hp ω, one_mul, hζ_norm]
  have hz_le : ∀ ω, ‖z ω‖ ≤ 1 / 3 := fun ω ↦ by
    rw [hz_norm ω]
    exact inv_sqrt_le_one_third hp11
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hsp_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hz_sq : ∀ ω, ‖z ω‖ ^ 2 = 1 / (p : ℝ) := fun ω ↦ by
    rw [hz_norm ω, inv_pow, Real.sq_sqrt hp_pos.le, one_div]
  have hz_cube : ∀ ω, ‖z ω‖ ^ 3 = 1 / ((p : ℝ) * Real.sqrt (p : ℝ)) := fun ω ↦ by
    rw [pow_succ, hz_sq ω, hz_norm ω]
    field_simp [ne_of_gt hp_pos, ne_of_gt hsp_pos]
  have hw_nonneg_le : ∀ ω, 0 ≤ w (f p ω) ∧ w (f p ω) ≤ 3 := fun ω ↦ by
    have h1p_nn : 0 ≤ 1 - 1 / (p : ℝ) := by
      have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
      have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one hp_pos]; exact this
      linarith
    have h1z : (2 / 3 : ℝ) ≤ ‖1 - z ω‖ := by
      have := norm_sub_norm_le (1 : ℂ) (z ω)
      rw [norm_one] at this
      linarith [hz_le ω]
    constructor
    · exact mul_nonneg h1p_nn (inv_nonneg.mpr (sq_nonneg _))
    · have hinv : (‖1 - z ω‖ ^ 2)⁻¹ ≤ 9 / 4 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        nlinarith
      have h1p_le : 1 - 1 / (p : ℝ) ≤ 1 := by
        have : 0 ≤ 1 / (p : ℝ) := by positivity
        linarith
      change (1 - 1 / (p : ℝ)) * (‖1 - z ω‖ ^ 2)⁻¹ ≤ 3
      nlinarith [inv_nonneg.mpr (sq_nonneg ‖1 - z ω‖)]
  have hw_int_one : ∫ ω, w (f p ω) ∂μ = 1 := by
    have hmul : (fun ω ↦ w (f p ω)) = fun ω ↦
        (1 - 1 / (p : ℝ)) * ‖(1 - f p ω * ζ)⁻¹‖ ^ 2 := by
      ext ω
      simp only [w, steinhausTiltWeight, norm_inv, inv_pow, ζ]
    rw [hmul, integral_const_mul, IsSteinhausRandomMult.integral_inv_norm_sq_prime hf hp t]
    have hne : 1 - 1 / (p : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have : 1 / (p : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by positivity) this
      linarith
    exact mul_inv_cancel₀ hne
  have hX_bd : ∀ ω, |X (f p ω)| ≤ 3 / Real.sqrt (p : ℝ) := fun ω ↦ by
    have h := abs_steinhaus_log_factor_le (hz_le ω)
    rw [hz_norm ω] at h
    simpa [X, steinhausLogCoord, z, ζ, div_eq_mul_inv] using h
  have hw_meas : Measurable (fun ω ↦ w (f p ω)) :=
    measurable_const.mul
      ((((measurable_const.sub ((hf.measurable p).mul_const ζ)).norm).pow_const 2).inv)
  have hX_meas : Measurable (fun ω ↦ X (f p ω)) :=
    measurable_const.mul (Real.measurable_log.comp
      ((measurable_const.sub ((hf.measurable p).mul_const ζ)).norm))
  have hz_meas : Measurable z := (hf.measurable p).mul_const ζ
  have hre_meas : Measurable (fun ω ↦ (z ω).re) := Complex.continuous_re.measurable.comp hz_meas
  have hre2_meas : Measurable (fun ω ↦ ((z ω) ^ 2).re) :=
    Complex.continuous_re.measurable.comp (hz_meas.pow_const 2)
  -- Moments of z.re and (z^2).re under μ
  have hz_int : Integrable z μ := (hf.isRandomMultiplicative.integrable p).mul_const ζ
  have hre_int : Integrable (fun ω ↦ (z ω).re) μ := Complex.reCLM.integrable_comp hz_int
  have hre_mean : ∫ ω, (z ω).re ∂μ = 0 := by
    have h0 : ∫ ω, z ω ∂μ = 0 := by
      rw [integral_mul_const, hf.isRandomMultiplicative.integral_prime_eq_zero hp, zero_mul]
    have hre : ∫ ω, (z ω).re ∂μ = Complex.reCLM (∫ ω, z ω ∂μ) :=
      Complex.reCLM.integral_comp_comm hz_int
    rw [hre, h0, map_zero]
  have hz2_int : Integrable (fun ω ↦ (z ω) ^ 2) μ :=
    Integrable.of_bound (hz_meas.pow_const 2).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
      rw [norm_pow, hz_sq ω]
      have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
      exact div_le_one_of_le₀ this hp_pos.le)
  have hre2_int : Integrable (fun ω ↦ ((z ω) ^ 2).re) μ := Complex.reCLM.integrable_comp hz2_int
  have hre2_mean : ∫ ω, ((z ω) ^ 2).re ∂μ = 0 := by
    have h0 : ∫ ω, (z ω) ^ 2 ∂μ = 0 := by
      have heq : (fun ω ↦ (z ω) ^ 2) = fun ω ↦ (f p ω) ^ 2 * ζ ^ 2 := by
        ext ω; simp [z, mul_pow]
      rw [heq, integral_mul_const, steinhaus_integral_prime_sq_eq_zero hf hp, zero_mul]
    have hre : ∫ ω, ((z ω) ^ 2).re ∂μ = Complex.reCLM (∫ ω, (z ω) ^ 2 ∂μ) :=
      Complex.reCLM.integral_comp_comm hz2_int
    rw [hre, h0, map_zero]
  -- Mean bound
  have hm_bd : |m - 2 / (p : ℝ)| ≤ 210 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
    let g : Ω → ℝ := fun ω ↦ 2 * (z ω).re + 3 * ((z ω) ^ 2).re + 2 / (p : ℝ)
    have hre12_int : Integrable (fun ω ↦ 2 * (z ω).re + 3 * ((z ω) ^ 2).re) μ :=
      (hre_int.const_mul 2).add (hre2_int.const_mul 3)
    have hg_int : Integrable g μ := hre12_int.add (integrable_const _)
    have hg_mean : ∫ ω, g ω ∂μ = 2 / (p : ℝ) := by
      dsimp only [g]
      rw [integral_add hre12_int (integrable_const _),
        integral_add (hre_int.const_mul 2) (hre2_int.const_mul 3),
        integral_const_mul, integral_const_mul, hre_mean, hre2_mean, integral_const]
      simp
    have hwX_int : Integrable (fun ω ↦ w (f p ω) * X (f p ω)) μ :=
      Integrable.of_bound (hw_meas.mul hX_meas).aestronglyMeasurable 9
        (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg_le ω).1]
        have hX1 : |X (f p ω)| ≤ 3 := by
          have := hX_bd ω
          have h1 : 1 ≤ Real.sqrt (p : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hp.one_le)
          calc |X (f p ω)| ≤ 3 / Real.sqrt (p : ℝ) := this
            _ ≤ 3 / 1 := div_le_div_of_nonneg_left (by norm_num) zero_lt_one h1
            _ = 3 := by ring
        nlinarith [(hw_nonneg_le ω).2, abs_nonneg (X (f p ω))])
    have hpt : ∀ ω, |w (f p ω) * X (f p ω) - g ω| ≤
        210 / ((p : ℝ) * Real.sqrt (p : ℝ)) := fun ω ↦ by
      have hw_app : |w (f p ω) - (1 + 2 * (z ω).re)| ≤ 30 * ‖z ω‖ ^ 2 := by
        have h := steinhaus_weight_approx (hz_le ω)
        have hweq : w (f p ω) = (1 - ‖z ω‖ ^ 2) * (‖1 - z ω‖ ^ 2)⁻¹ := by
          rw [hz_sq ω]; rfl
        rwa [hweq]
      have hX_app : |X (f p ω) - (2 * (z ω).re + ((z ω) ^ 2).re)| ≤ 70 * ‖z ω‖ ^ 3 :=
        steinhaus_log_expansion (hz_le ω)
      have hz2_id : 4 * (z ω).re ^ 2 = 2 / (p : ℝ) + 2 * ((z ω) ^ 2).re := by
        have h := four_re_sq_eq (z ω)
        rw [hz_sq ω] at h
        rw [show (2 : ℝ) / (p : ℝ) = 2 * (1 / (p : ℝ)) by ring]
        linarith
      have hprod : (1 + 2 * (z ω).re) * (2 * (z ω).re + ((z ω) ^ 2).re) - g ω =
          2 * (z ω).re * ((z ω) ^ 2).re := by
        dsimp only [g]
        linarith [hz2_id]
      have hsplit : w (f p ω) * X (f p ω) - g ω =
          (w (f p ω) - (1 + 2 * (z ω).re)) * X (f p ω) +
          (1 + 2 * (z ω).re) * (X (f p ω) - (2 * (z ω).re + ((z ω) ^ 2).re)) +
          2 * (z ω).re * ((z ω) ^ 2).re := by
        linarith [hprod]
      have h1 : |(w (f p ω) - (1 + 2 * (z ω).re)) * X (f p ω)| ≤ 90 * ‖z ω‖ ^ 3 := by
        rw [abs_mul]
        have hX3 : |X (f p ω)| ≤ 3 * ‖z ω‖ := abs_steinhaus_log_factor_le (hz_le ω)
        have := mul_le_mul hw_app hX3 (abs_nonneg _) (by positivity)
        linarith
      have h2 : |(1 + 2 * (z ω).re) * (X (f p ω) - (2 * (z ω).re + ((z ω) ^ 2).re))| ≤
          (5 / 3 : ℝ) * (70 * ‖z ω‖ ^ 3) := by
        rw [abs_mul]
        have h12 : |1 + 2 * (z ω).re| ≤ 5 / 3 := by
          have hre_z : |(z ω).re| ≤ 1 / 3 := (Complex.abs_re_le_norm (z ω)).trans (hz_le ω)
          rw [abs_le]
          constructor <;> linarith [abs_le.mp hre_z]
        exact mul_le_mul h12 hX_app (abs_nonneg _) (by norm_num)
      have h3 : |2 * (z ω).re * ((z ω) ^ 2).re| ≤ 2 * ‖z ω‖ ^ 3 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have ha : |(z ω).re| ≤ ‖z ω‖ := Complex.abs_re_le_norm (z ω)
        have hb : |((z ω) ^ 2).re| ≤ ‖z ω‖ ^ 2 := by
          calc |((z ω) ^ 2).re| ≤ ‖(z ω) ^ 2‖ := Complex.abs_re_le_norm _
            _ = ‖z ω‖ ^ 2 := norm_pow _ 2
        have := mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _)
        linarith
      rw [hsplit]
      have htri :
          |(w (f p ω) - (1 + 2 * (z ω).re)) * X (f p ω) +
              (1 + 2 * (z ω).re) * (X (f p ω) - (2 * (z ω).re + ((z ω) ^ 2).re)) +
              2 * (z ω).re * ((z ω) ^ 2).re| ≤
            |(w (f p ω) - (1 + 2 * (z ω).re)) * X (f p ω)| +
              |(1 + 2 * (z ω).re) * (X (f p ω) - (2 * (z ω).re + ((z ω) ^ 2).re))| +
              |2 * (z ω).re * ((z ω) ^ 2).re| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have hpow : 0 ≤ ‖z ω‖ ^ 3 := pow_nonneg (norm_nonneg _) 3
      have h210 : 210 / ((p : ℝ) * Real.sqrt (p : ℝ)) =
          210 * (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) := by ring
      rw [h210, ← hz_cube ω]
      linarith
    have hdiff : m - 2 / (p : ℝ) = ∫ ω, (w (f p ω) * X (f p ω) - g ω) ∂μ := by
      rw [integral_sub hwX_int hg_int, hg_mean]
    rw [hdiff]
    calc |∫ ω, (w (f p ω) * X (f p ω) - g ω) ∂μ|
        ≤ ∫ ω, |w (f p ω) * X (f p ω) - g ω| ∂μ := abs_integral_le_integral_abs_real _
      _ ≤ ∫ _ω, 210 / ((p : ℝ) * Real.sqrt (p : ℝ)) ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const _) (Eventually.of_forall hpt)
      _ = 210 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by simp
  -- Variance bound
  have hwX_int : Integrable (fun ω ↦ w (f p ω) * X (f p ω)) μ :=
    Integrable.of_bound (hw_meas.mul hX_meas).aestronglyMeasurable 9
      (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg_le ω).1]
      have h1 : 1 ≤ Real.sqrt (p : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hp.one_le)
      have hX1 : |X (f p ω)| ≤ 3 :=
        (hX_bd ω).trans (by rw [div_le_iff₀ hsp_pos]; linarith)
      nlinarith [(hw_nonneg_le ω).2, abs_nonneg (X (f p ω))])
  have hw_int : Integrable (fun ω ↦ w (f p ω)) μ :=
    Integrable.of_bound hw_meas.aestronglyMeasurable 3 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw_nonneg_le ω).1]; exact (hw_nonneg_le ω).2)
  have hwX2_int : Integrable (fun ω ↦ w (f p ω) * (X (f p ω)) ^ 2) μ :=
    Integrable.of_bound (hw_meas.mul (hX_meas.pow_const 2)).aestronglyMeasurable 27
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw_nonneg_le ω).1 (sq_nonneg _))]
        have h1 : 1 ≤ Real.sqrt (p : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hp.one_le)
        have hX1 : |X (f p ω)| ≤ 3 :=
          (hX_bd ω).trans (by rw [div_le_iff₀ hsp_pos]; linarith)
        have hX2 : (X (f p ω)) ^ 2 ≤ 9 := by rw [← sq_abs]; nlinarith [abs_nonneg (X (f p ω))]
        nlinarith [(hw_nonneg_le ω).2, sq_nonneg (X (f p ω))])
  have hv_eq : v = (∫ ω, w (f p ω) * (X (f p ω)) ^ 2 ∂μ) - m ^ 2 := by
    have hsub_int : Integrable (fun ω ↦
        w (f p ω) * (X (f p ω)) ^ 2 - (2 * m) * (w (f p ω) * X (f p ω))) μ :=
      hwX2_int.sub (hwX_int.const_mul (2 * m))
    have hcongr : (fun ω ↦ w (f p ω) * (X (f p ω) - m) ^ 2) =
        fun ω ↦ (w (f p ω) * (X (f p ω)) ^ 2 - (2 * m) * (w (f p ω) * X (f p ω))) +
          m ^ 2 * w (f p ω) := by
      ext ω; ring
    change ∫ ω, w (f p ω) * (X (f p ω) - m) ^ 2 ∂μ = _
    rw [hcongr, integral_add hsub_int (hw_int.const_mul (m ^ 2)),
      integral_sub hwX2_int (hwX_int.const_mul (2 * m)), integral_const_mul, integral_const_mul,
      hw_int_one]
    ring
  have hv_bd : |v - 2 / (p : ℝ)| ≤ 650 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
    let g2 : Ω → ℝ := fun ω ↦ 2 / (p : ℝ) + 2 * ((z ω) ^ 2).re
    have hg2_int : Integrable g2 μ := (integrable_const _).add (hre2_int.const_mul 2)
    have hg2_mean : ∫ ω, g2 ω ∂μ = 2 / (p : ℝ) := by
      rw [integral_add (integrable_const _) (hre2_int.const_mul 2), integral_const_mul,
        hre2_mean, integral_const]
      simp
    have hpt2 : ∀ ω, |w (f p ω) * (X (f p ω)) ^ 2 - g2 ω| ≤
        430 / ((p : ℝ) * Real.sqrt (p : ℝ)) := fun ω ↦ by
      have hz2_id : 4 * (z ω).re ^ 2 = g2 ω := by
        dsimp only [g2]
        have h := four_re_sq_eq (z ω)
        rw [hz_sq ω] at h
        rw [show (2 : ℝ) / (p : ℝ) = 2 * (1 / (p : ℝ)) by ring]
        linarith
      have hX_app : |X (f p ω) - 2 * (z ω).re| ≤ 25 * ‖z ω‖ ^ 2 := by
        have h1 : |X (f p ω) - (2 * (z ω).re + ((z ω) ^ 2).re)| ≤ 70 * ‖z ω‖ ^ 3 :=
          steinhaus_log_expansion (hz_le ω)
        have h2 : |((z ω) ^ 2).re| ≤ ‖z ω‖ ^ 2 :=
          (Complex.abs_re_le_norm _).trans (by rw [norm_pow])
        have htri : |X (f p ω) - 2 * (z ω).re| ≤
            |X (f p ω) - (2 * (z ω).re + ((z ω) ^ 2).re)| + |((z ω) ^ 2).re| := by
          have hadd := abs_add_le (X (f p ω) - (2 * (z ω).re + ((z ω) ^ 2).re)) ((z ω) ^ 2).re
          convert hadd using 1
          ring_nf
        have h70 : 70 * ‖z ω‖ ^ 3 ≤ (70 / 3 : ℝ) * ‖z ω‖ ^ 2 := by
          nlinarith [hz_le ω, sq_nonneg ‖z ω‖]
        have hsq_nn : 0 ≤ ‖z ω‖ ^ 2 := sq_nonneg ‖z ω‖
        linarith
      have hXsq_diff : |(X (f p ω)) ^ 2 - 4 * (z ω).re ^ 2| ≤ 125 * ‖z ω‖ ^ 3 := by
        have hfac : (X (f p ω)) ^ 2 - 4 * (z ω).re ^ 2 =
            (X (f p ω) - 2 * (z ω).re) * (X (f p ω) + 2 * (z ω).re) := by ring
        rw [hfac, abs_mul]
        have hsum : |X (f p ω) + 2 * (z ω).re| ≤ 5 * ‖z ω‖ := by
          calc |X (f p ω) + 2 * (z ω).re| ≤ |X (f p ω)| + |2 * (z ω).re| := abs_add_le _ _
            _ ≤ 3 * ‖z ω‖ + 2 * ‖z ω‖ := by
                have h1 : |X (f p ω)| ≤ 3 * ‖z ω‖ := abs_steinhaus_log_factor_le (hz_le ω)
                have h2 : |2 * (z ω).re| ≤ 2 * ‖z ω‖ := by
                  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                  linarith [Complex.abs_re_le_norm (z ω)]
                linarith
            _ = 5 * ‖z ω‖ := by ring
        have := mul_le_mul hX_app hsum (abs_nonneg _) (by positivity)
        linarith
      have hw1 : |w (f p ω) - 1| ≤ 12 * ‖z ω‖ := by
        have h1 : |w (f p ω) - (1 + 2 * (z ω).re)| ≤ 30 * ‖z ω‖ ^ 2 := by
          have h := steinhaus_weight_approx (hz_le ω)
          have hweq : w (f p ω) = (1 - ‖z ω‖ ^ 2) * (‖1 - z ω‖ ^ 2)⁻¹ := by
            rw [hz_sq ω]; rfl
          rwa [hweq]
        have htri : |w (f p ω) - 1| ≤ |w (f p ω) - (1 + 2 * (z ω).re)| + |2 * (z ω).re| := by
          have hadd := abs_add_le (w (f p ω) - (1 + 2 * (z ω).re)) (2 * (z ω).re)
          convert hadd using 1
          ring_nf
        have h2 : |2 * (z ω).re| ≤ 2 * ‖z ω‖ := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith [Complex.abs_re_le_norm (z ω)]
        have h3 : 30 * ‖z ω‖ ^ 2 ≤ 10 * ‖z ω‖ := by nlinarith [hz_le ω, norm_nonneg (z ω)]
        linarith
      rw [← hz2_id]
      have hsplit : w (f p ω) * (X (f p ω)) ^ 2 - 4 * (z ω).re ^ 2 =
          w (f p ω) * ((X (f p ω)) ^ 2 - 4 * (z ω).re ^ 2) +
          (w (f p ω) - 1) * (4 * (z ω).re ^ 2) := by ring
      rw [hsplit]
      have hA : |w (f p ω) * ((X (f p ω)) ^ 2 - 4 * (z ω).re ^ 2)| ≤ 375 * ‖z ω‖ ^ 3 := by
        rw [abs_mul, abs_of_nonneg (hw_nonneg_le ω).1]
        have := mul_le_mul (hw_nonneg_le ω).2 hXsq_diff (abs_nonneg _) (by norm_num)
        linarith
      have hB : |(w (f p ω) - 1) * (4 * (z ω).re ^ 2)| ≤ 48 * ‖z ω‖ ^ 3 := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * (z ω).re ^ 2)]
        have hre2 : 4 * (z ω).re ^ 2 ≤ 4 * ‖z ω‖ ^ 2 := by
          rw [← sq_abs (z ω).re]
          have := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (z ω)) 2
          linarith
        have := mul_le_mul hw1 hre2 (by positivity) (by positivity)
        linarith
      rw [show 430 / ((p : ℝ) * Real.sqrt (p : ℝ)) = 430 * (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) by
        ring, ← hz_cube ω]
      have hpow : 0 ≤ ‖z ω‖ ^ 3 := pow_nonneg (norm_nonneg _) 3
      linarith [abs_add_le (w (f p ω) * ((X (f p ω)) ^ 2 - 4 * (z ω).re ^ 2))
        ((w (f p ω) - 1) * (4 * (z ω).re ^ 2))]
    have hE2_bd : |(∫ ω, w (f p ω) * (X (f p ω)) ^ 2 ∂μ) - 2 / (p : ℝ)| ≤
        430 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      have hdiff : (∫ ω, w (f p ω) * (X (f p ω)) ^ 2 ∂μ) - 2 / (p : ℝ) =
          ∫ ω, (w (f p ω) * (X (f p ω)) ^ 2 - g2 ω) ∂μ := by
        rw [integral_sub hwX2_int hg2_int, hg2_mean]
      rw [hdiff]
      calc |∫ ω, (w (f p ω) * (X (f p ω)) ^ 2 - g2 ω) ∂μ|
          ≤ ∫ ω, |w (f p ω) * (X (f p ω)) ^ 2 - g2 ω| ∂μ := abs_integral_le_integral_abs_real _
        _ ≤ ∫ _ω, 430 / ((p : ℝ) * Real.sqrt (p : ℝ)) ∂μ :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (integrable_const _) (Eventually.of_forall hpt2)
        _ = 430 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by simp
    have hm_abs1 : |m| ≤ 3 / Real.sqrt (p : ℝ) := by
      calc |m| ≤ ∫ ω, |w (f p ω) * X (f p ω)| ∂μ := abs_integral_le_integral_abs_real _
        _ ≤ ∫ ω, w (f p ω) * (3 / Real.sqrt (p : ℝ)) ∂μ :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (hw_int.mul_const _) (Eventually.of_forall fun ω ↦ by
                dsimp only
                rw [abs_mul, abs_of_nonneg (hw_nonneg_le ω).1]
                exact mul_le_mul_of_nonneg_left (hX_bd ω) (hw_nonneg_le ω).1)
        _ = 3 / Real.sqrt (p : ℝ) := by
            rw [integral_mul_const (3 / Real.sqrt (p : ℝ)) (fun ω ↦ w (f p ω)),
              hw_int_one, one_mul]
    have hm_abs2 : |m| ≤ 72 / (p : ℝ) := by
      have hsp3 : (3 : ℝ) ≤ Real.sqrt (p : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 9 ≤ p))
      have h210 : 210 / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤ 70 / (p : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hp_pos]
        nlinarith
      have h1 := (abs_sub_le_iff.mp hm_bd).1
      have h2 := (abs_sub_le_iff.mp hm_bd).2
      have h72 : 70 / (p : ℝ) + 2 / (p : ℝ) = 72 / (p : ℝ) := by ring
      rw [abs_le]
      constructor <;> linarith [show 0 ≤ 2 / (p : ℝ) by positivity]
    have hm_sq : m ^ 2 ≤ 216 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      rw [← sq_abs m, sq]
      have := mul_le_mul hm_abs2 hm_abs1 (abs_nonneg m) (by positivity)
      calc |m| * |m| ≤ (72 / (p : ℝ)) * (3 / Real.sqrt (p : ℝ)) := this
        _ = 216 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring
    rw [hv_eq]
    have htri : |(∫ ω, w (f p ω) * (X (f p ω)) ^ 2 ∂μ) - m ^ 2 - 2 / (p : ℝ)| ≤
        |(∫ ω, w (f p ω) * (X (f p ω)) ^ 2 ∂μ) - 2 / (p : ℝ)| + m ^ 2 := by
      have h1 := abs_sub ((∫ ω, w (f p ω) * (X (f p ω)) ^ 2 ∂μ) - 2 / (p : ℝ)) (m ^ 2)
      rw [abs_of_nonneg (sq_nonneg m)] at h1
      convert h1 using 1
      ring_nf
    have h430 : 430 / ((p : ℝ) * Real.sqrt (p : ℝ)) + 216 / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤
        650 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      have hpos : 0 ≤ 1 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by positivity
      have heq : 650 / ((p : ℝ) * Real.sqrt (p : ℝ)) -
          (430 / ((p : ℝ) * Real.sqrt (p : ℝ)) + 216 / ((p : ℝ) * Real.sqrt (p : ℝ))) =
          4 * (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) := by ring
      linarith
    linarith
  -- Bilateral MGF bounds
  have hm_abs : |m| ≤ 3 / Real.sqrt (p : ℝ) := by
    calc |m| ≤ ∫ ω, |w (f p ω) * X (f p ω)| ∂μ := abs_integral_le_integral_abs_real _
      _ ≤ ∫ ω, w (f p ω) * (3 / Real.sqrt (p : ℝ)) ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (hw_int.mul_const _) (Eventually.of_forall fun ω ↦ by
              dsimp only
              rw [abs_mul, abs_of_nonneg (hw_nonneg_le ω).1]
              exact mul_le_mul_of_nonneg_left (hX_bd ω) (hw_nonneg_le ω).1)
      _ = 3 / Real.sqrt (p : ℝ) := by
          rw [integral_mul_const (3 / Real.sqrt (p : ℝ)) (fun ω ↦ w (f p ω)),
            hw_int_one, one_mul]
  have hY_le2 : ∀ ω, |X (f p ω) - m| ≤ 2 := fun ω ↦ by
    have hsp : (Real.sqrt (p : ℝ))⁻¹ ≤ 1 / 3 := inv_sqrt_le_one_third hp11
    calc |X (f p ω) - m| ≤ |X (f p ω)| + |m| := abs_sub _ _
      _ ≤ 3 / Real.sqrt (p : ℝ) + 3 / Real.sqrt (p : ℝ) := add_le_add (hX_bd ω) hm_abs
      _ = 6 * (Real.sqrt (p : ℝ))⁻¹ := by ring
      _ ≤ 2 := by linarith
  have hmgf : ∀ s : ℝ, |s| = 1 →
      ∫ ω, w (f p ω) * Real.exp (s * (X (f p ω) - m)) ∂μ ≤ Real.exp (2 * v) := fun s hs ↦ by
    have hdom_int : Integrable (fun ω ↦ w (f p ω) *
        (1 + s * (X (f p ω) - m) + 2 * (X (f p ω) - m) ^ 2)) μ := by
      have h1 : Integrable (fun ω ↦ w (f p ω) * (X (f p ω) - m)) μ := by
        have heq : (fun ω ↦ w (f p ω) * (X (f p ω) - m)) =
            fun ω ↦ w (f p ω) * X (f p ω) - m * w (f p ω) := by ext ω; ring
        rw [heq]
        exact hwX_int.sub (hw_int.const_mul m)
      have h2 : Integrable (fun ω ↦ w (f p ω) * (X (f p ω) - m) ^ 2) μ := by
        have heq : (fun ω ↦ w (f p ω) * (X (f p ω) - m) ^ 2) =
            fun ω ↦ (w (f p ω) * (X (f p ω)) ^ 2 - (2 * m) * (w (f p ω) * X (f p ω))) +
              m ^ 2 * w (f p ω) := by ext ω; ring
        rw [heq]
        exact (hwX2_int.sub (hwX_int.const_mul (2 * m))).add (hw_int.const_mul (m ^ 2))
      have heq : (fun ω ↦ w (f p ω) * (1 + s * (X (f p ω) - m) + 2 * (X (f p ω) - m) ^ 2)) =
          fun ω ↦ (w (f p ω) + s * (w (f p ω) * (X (f p ω) - m))) +
            2 * (w (f p ω) * (X (f p ω) - m) ^ 2) := by ext ω; ring
      rw [heq]
      exact (hw_int.add (h1.const_mul s)).add (h2.const_mul 2)
    have hmean0 : ∫ ω, w (f p ω) * (X (f p ω) - m) ∂μ = 0 := by
      have heq : (fun ω ↦ w (f p ω) * (X (f p ω) - m)) =
          fun ω ↦ w (f p ω) * X (f p ω) - m * w (f p ω) := by ext ω; ring
      rw [heq, integral_sub hwX_int (hw_int.const_mul m), integral_const_mul, hw_int_one]
      ring
    have hexp_int : Integrable (fun ω ↦ w (f p ω) * Real.exp (s * (X (f p ω) - m))) μ :=
      Integrable.of_bound
        (hw_meas.mul (Real.measurable_exp.comp
          (measurable_const.mul (hX_meas.sub measurable_const)))).aestronglyMeasurable
        (3 * Real.exp 2) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw_nonneg_le ω).1 (Real.exp_pos _).le)]
          have hle : s * (X (f p ω) - m) ≤ 2 := by
            calc s * (X (f p ω) - m) ≤ |s * (X (f p ω) - m)| := le_abs_self _
              _ = |X (f p ω) - m| := by rw [abs_mul, hs, one_mul]
              _ ≤ 2 := hY_le2 ω
          exact mul_le_mul (hw_nonneg_le ω).2 (Real.exp_le_exp.mpr hle)
            (Real.exp_pos _).le (by norm_num))
    calc ∫ ω, w (f p ω) * Real.exp (s * (X (f p ω) - m)) ∂μ
        ≤ ∫ ω, w (f p ω) * (1 + s * (X (f p ω) - m) + 2 * (X (f p ω) - m) ^ 2) ∂μ :=
          integral_mono hexp_int hdom_int fun ω ↦ by
            refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg_le ω).1
            have hs2 : (s * (X (f p ω) - m)) ^ 2 = (X (f p ω) - m) ^ 2 := by
              rw [mul_pow, ← sq_abs s, hs, one_pow, one_mul]
            have h := exp_le_one_add_add_two_sq (y := s * (X (f p ω) - m))
              (by rw [abs_mul, hs, one_mul]; exact hY_le2 ω)
            rwa [hs2] at h
      _ = 1 + 2 * v := by
          have h1 : Integrable (fun ω ↦ w (f p ω) * (X (f p ω) - m)) μ := by
            have heq : (fun ω ↦ w (f p ω) * (X (f p ω) - m)) =
                fun ω ↦ w (f p ω) * X (f p ω) - m * w (f p ω) := by ext ω; ring
            rw [heq]; exact hwX_int.sub (hw_int.const_mul m)
          have h2 : Integrable (fun ω ↦ w (f p ω) * (X (f p ω) - m) ^ 2) μ := by
            have heq : (fun ω ↦ w (f p ω) * (X (f p ω) - m) ^ 2) =
                fun ω ↦ (w (f p ω) * (X (f p ω)) ^ 2 - (2 * m) * (w (f p ω) * X (f p ω))) +
                  m ^ 2 * w (f p ω) := by ext ω; ring
            rw [heq]
            exact (hwX2_int.sub (hwX_int.const_mul (2 * m))).add (hw_int.const_mul (m ^ 2))
          have hadd12 : Integrable (fun ω ↦
              w (f p ω) + s * (w (f p ω) * (X (f p ω) - m))) μ :=
            hw_int.add (h1.const_mul s)
          have heq : (fun ω ↦ w (f p ω) * (1 + s * (X (f p ω) - m) + 2 * (X (f p ω) - m) ^ 2)) =
              fun ω ↦ (w (f p ω) + s * (w (f p ω) * (X (f p ω) - m))) +
                2 * (w (f p ω) * (X (f p ω) - m) ^ 2) := by ext ω; ring
          rw [heq, integral_add hadd12 (h2.const_mul 2),
            integral_add hw_int (h1.const_mul s), integral_const_mul, integral_const_mul,
            hw_int_one, hmean0]
          ring
      _ ≤ Real.exp (2 * v) := by linarith [Real.add_one_le_exp (2 * v)]
  exact ⟨hw_nonneg_le, hw_int_one, hX_bd, hm_bd, hv_bd,
    by simpa using hmgf 1 (by norm_num), by simpa using hmgf (-1) (by norm_num)⟩

/-- Single-prime Rademacher tilted mean, variance, and bilateral MGF bounds for $p \ge 11$. -/
theorem IsRademacherRandomMult.single_prime_tilted_bounds {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : IsRademacherRandomMult μ f)
    {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) (t : ℝ) :
    let w := rademacherTiltWeight t p
    let X := rademacherLogCoord t p
    let m := ∫ ω, w (f p ω) * X (f p ω) ∂μ
    let v := ∫ ω, w (f p ω) * (X (f p ω) - m) ^ 2 ∂μ
    (∀ ω, 0 ≤ w (f p ω) ∧ w (f p ω) ≤ 3) ∧
    (∫ ω, w (f p ω) ∂μ = 1) ∧
    (∀ ω, |X (f p ω)| ≤ 3 / Real.sqrt (p : ℝ)) ∧
    |m - (2 + Real.cos (2 * t * Real.log (p : ℝ))) / (p : ℝ)| ≤
      210 / ((p : ℝ) * Real.sqrt (p : ℝ)) ∧
    |v - (2 + 2 * Real.cos (2 * t * Real.log (p : ℝ))) / (p : ℝ)| ≤
      650 / ((p : ℝ) * Real.sqrt (p : ℝ)) ∧
    (∫ ω, w (f p ω) * Real.exp (X (f p ω) - m) ∂μ ≤ Real.exp (2 * v)) ∧
    (∫ ω, w (f p ω) * Real.exp (-(X (f p ω) - m)) ∂μ ≤ Real.exp (2 * v)) := by
  have := hf.isProbabilityMeasure
  dsimp only
  set w := rademacherTiltWeight t p
  set X := rademacherLogCoord t p
  set m := ∫ ω, w (f p ω) * X (f p ω) ∂μ
  set v := ∫ ω, w (f p ω) * (X (f p ω) - m) ^ 2 ∂μ
  let ζ : ℂ := (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))
  let z : Ω → ℂ := fun ω ↦ f p ω * ζ
  have hζ_norm : ‖ζ‖ = (Real.sqrt (p : ℝ))⁻¹ := norm_prime_cpow_half p hp t
  have hz_norm : ∀ ω, ‖z ω‖ = (Real.sqrt (p : ℝ))⁻¹ := fun ω ↦ by
    simp only [z, norm_mul, hf.norm_prime hp ω, one_mul, hζ_norm]
  have hz_le : ∀ ω, ‖z ω‖ ≤ 1 / 3 := fun ω ↦ by
    rw [hz_norm ω]
    exact inv_sqrt_le_one_third hp11
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hsp_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hz_sq : ∀ ω, ‖z ω‖ ^ 2 = 1 / (p : ℝ) := fun ω ↦ by
    rw [hz_norm ω, inv_pow, Real.sq_sqrt hp_pos.le, one_div]
  have hz_cube : ∀ ω, ‖z ω‖ ^ 3 = 1 / ((p : ℝ) * Real.sqrt (p : ℝ)) := fun ω ↦ by
    rw [pow_succ, hz_sq ω, hz_norm ω]
    field_simp [ne_of_gt hp_pos, ne_of_gt hsp_pos]
  have hz2_re_eq : ∀ ω, ((z ω) ^ 2).re = Real.cos (2 * t * Real.log (p : ℝ)) / (p : ℝ) := fun ω ↦ by
    have hsq : (z ω) ^ 2 = ζ ^ 2 := by
      simp only [z, mul_pow, hf.sq_prime hp ω, one_mul]
    rw [hsq]
    exact prime_cpow_half_sq_re p hp t
  have hw_exact : ∀ ω, w (f p ω) = 1 + (2 / (1 + 1 / (p : ℝ))) * (z ω).re := fun ω ↦ by
    have hnorm : ‖1 + z ω‖ ^ 2 = 1 + 2 * (z ω).re + 1 / (p : ℝ) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
      have hsq : (z ω).re ^ 2 + (z ω).im ^ 2 = 1 / (p : ℝ) := by
        rw [← hz_sq ω, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
      linarith
    change (1 + 1 / (p : ℝ))⁻¹ * ‖1 + z ω‖ ^ 2 = _
    rw [hnorm]
    have hne : (1 + 1 / (p : ℝ)) ≠ 0 := by positivity
    field_simp [hne]
    ring
  have hw_nonneg_le : ∀ ω, 0 ≤ w (f p ω) ∧ w (f p ω) ≤ 3 := fun ω ↦ by
    constructor
    · exact mul_nonneg (inv_nonneg.mpr (by positivity)) (sq_nonneg _)
    · rw [hw_exact ω]
      have hre : (z ω).re ≤ 1 / 3 :=
        (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hz_le ω))
      have hden : 1 ≤ 1 + 1 / (p : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]
      have h2le : 2 / (1 + 1 / (p : ℝ)) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
      have h2nn : 0 ≤ 2 / (1 + 1 / (p : ℝ)) := by positivity
      nlinarith
  have hw_int_one : ∫ ω, w (f p ω) ∂μ = 1 := by
    change ∫ ω, (1 + 1 / (p : ℝ))⁻¹ * ‖1 + f p ω * ζ‖ ^ 2 ∂μ = 1
    rw [integral_const_mul, IsRademacherRandomMult.integral_norm_sq_prime hf hp t]
    exact inv_mul_cancel₀ (by positivity)
  have hX_bd : ∀ ω, |X (f p ω)| ≤ 3 / Real.sqrt (p : ℝ) := fun ω ↦ by
    have h := abs_rademacher_log_factor_le (hz_le ω)
    rw [hz_norm ω] at h
    simpa [X, rademacherLogCoord, z, ζ, div_eq_mul_inv] using h
  have hw_meas : Measurable (fun ω ↦ w (f p ω)) :=
    measurable_const.mul (((measurable_const.add ((hf.measurable p).mul_const ζ)).norm).pow_const 2)
  have hX_meas : Measurable (fun ω ↦ X (f p ω)) :=
    measurable_const.mul (Real.measurable_log.comp
      ((measurable_const.add ((hf.measurable p).mul_const ζ)).norm))
  have hz_meas : Measurable z := (hf.measurable p).mul_const ζ
  have hz_int : Integrable z μ := (hf.isRandomMultiplicative.integrable p).mul_const ζ
  have hre_int : Integrable (fun ω ↦ (z ω).re) μ := Complex.reCLM.integrable_comp hz_int
  have hre_mean : ∫ ω, (z ω).re ∂μ = 0 := by
    have h0 : ∫ ω, z ω ∂μ = 0 := by
      rw [integral_mul_const, hf.integral_prime_eq_zero hp, zero_mul]
    have hre : ∫ ω, (z ω).re ∂μ = Complex.reCLM (∫ ω, z ω ∂μ) :=
      Complex.reCLM.integral_comp_comm hz_int
    rw [hre, h0, map_zero]
  have hw_int : Integrable (fun ω ↦ w (f p ω)) μ :=
    Integrable.of_bound hw_meas.aestronglyMeasurable 3 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw_nonneg_le ω).1]; exact (hw_nonneg_le ω).2)
  have hwX_int : Integrable (fun ω ↦ w (f p ω) * X (f p ω)) μ :=
    Integrable.of_bound (hw_meas.mul hX_meas).aestronglyMeasurable 9
      (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg_le ω).1]
      have h1 : 1 ≤ Real.sqrt (p : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hp.one_le)
      have hX1 : |X (f p ω)| ≤ 3 :=
        (hX_bd ω).trans (by rw [div_le_iff₀ hsp_pos]; linarith)
      nlinarith [(hw_nonneg_le ω).2, abs_nonneg (X (f p ω))])
  have hwX2_int : Integrable (fun ω ↦ w (f p ω) * (X (f p ω)) ^ 2) μ :=
    Integrable.of_bound (hw_meas.mul (hX_meas.pow_const 2)).aestronglyMeasurable 27
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw_nonneg_le ω).1 (sq_nonneg _))]
        have h1 : 1 ≤ Real.sqrt (p : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hp.one_le)
        have hX1 : |X (f p ω)| ≤ 3 :=
          (hX_bd ω).trans (by rw [div_le_iff₀ hsp_pos]; linarith)
        have hX2 : (X (f p ω)) ^ 2 ≤ 9 := by rw [← sq_abs]; nlinarith [abs_nonneg (X (f p ω))]
        nlinarith [(hw_nonneg_le ω).2, sq_nonneg (X (f p ω))])
  have hw_app : ∀ ω, |w (f p ω) - (1 + 2 * (z ω).re)| ≤ 2 * ‖z ω‖ ^ 3 := fun ω ↦ by
    rw [hw_exact ω]
    have hdiff : 1 + 2 / (1 + 1 / (p : ℝ)) * (z ω).re - (1 + 2 * (z ω).re) =
        -(2 / (p : ℝ)) / (1 + 1 / (p : ℝ)) * (z ω).re := by
      have hne : (1 + 1 / (p : ℝ)) ≠ 0 := by positivity
      field_simp [hne]
      ring
    rw [hdiff, abs_mul, abs_div, abs_neg, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]
    have hden : 1 ≤ 1 + 1 / (p : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]
    have h1 : 2 / (p : ℝ) / (1 + 1 / (p : ℝ)) ≤ 2 / (p : ℝ) :=
      div_le_self (by positivity) hden
    have h2 : |(z ω).re| ≤ ‖z ω‖ := Complex.abs_re_le_norm _
    calc 2 / (p : ℝ) / (1 + 1 / (p : ℝ)) * |(z ω).re|
        ≤ (2 / (p : ℝ)) * ‖z ω‖ := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = 2 * ‖z ω‖ ^ 3 := by rw [pow_succ, hz_sq ω]; ring
  let c : ℝ := Real.cos (2 * t * Real.log (p : ℝ))
  have hm_bd : |m - (2 + c) / (p : ℝ)| ≤ 210 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
    let g : Ω → ℝ := fun ω ↦ 2 * (z ω).re + (2 + c) / (p : ℝ)
    have hg_int : Integrable g μ := (hre_int.const_mul 2).add (integrable_const _)
    have hg_mean : ∫ ω, g ω ∂μ = (2 + c) / (p : ℝ) := by
      rw [integral_add (hre_int.const_mul 2) (integrable_const _), integral_const_mul,
        hre_mean, integral_const]
      simp
    have hpt : ∀ ω, |w (f p ω) * X (f p ω) - g ω| ≤
        210 / ((p : ℝ) * Real.sqrt (p : ℝ)) := fun ω ↦ by
      have hX_app : |X (f p ω) - (2 * (z ω).re - ((z ω) ^ 2).re)| ≤ 70 * ‖z ω‖ ^ 3 :=
        rademacher_log_expansion (hz_le ω)
      have hz2_id : 4 * (z ω).re ^ 2 - ((z ω) ^ 2).re = (2 + c) / (p : ℝ) := by
        have h1 : 4 * (z ω).re ^ 2 = 2 / (p : ℝ) + 2 * ((z ω) ^ 2).re := by
          have h := four_re_sq_eq (z ω)
          rw [hz_sq ω] at h
          rw [show (2 : ℝ) / (p : ℝ) = 2 * (1 / (p : ℝ)) by ring]
          linarith
        rw [h1, hz2_re_eq ω]
        dsimp only [c]
        ring
      have hsplit : w (f p ω) * X (f p ω) - g ω =
          (w (f p ω) - (1 + 2 * (z ω).re)) * X (f p ω) +
          (1 + 2 * (z ω).re) * (X (f p ω) - (2 * (z ω).re - ((z ω) ^ 2).re)) -
          2 * (z ω).re * ((z ω) ^ 2).re := by
        dsimp only [g]
        linarith [hz2_id]
      have h1 : |(w (f p ω) - (1 + 2 * (z ω).re)) * X (f p ω)| ≤ 6 * ‖z ω‖ ^ 3 := by
        rw [abs_mul]
        have hX3 : |X (f p ω)| ≤ 3 * ‖z ω‖ := abs_rademacher_log_factor_le (hz_le ω)
        have hX1 : |X (f p ω)| ≤ 1 := by linarith [hz_le ω]
        have := mul_le_mul (hw_app ω) hX1 (abs_nonneg _) (by positivity)
        linarith [pow_nonneg (norm_nonneg (z ω)) 3]
      have h2 : |(1 + 2 * (z ω).re) * (X (f p ω) - (2 * (z ω).re - ((z ω) ^ 2).re))| ≤
          (5 / 3 : ℝ) * (70 * ‖z ω‖ ^ 3) := by
        rw [abs_mul]
        have h12 : |1 + 2 * (z ω).re| ≤ 5 / 3 := by
          have hre_z : |(z ω).re| ≤ 1 / 3 := (Complex.abs_re_le_norm (z ω)).trans (hz_le ω)
          rw [abs_le]
          constructor <;> linarith [abs_le.mp hre_z]
        exact mul_le_mul h12 hX_app (abs_nonneg _) (by norm_num)
      have h3 : |2 * (z ω).re * ((z ω) ^ 2).re| ≤ 2 * ‖z ω‖ ^ 3 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have ha : |(z ω).re| ≤ ‖z ω‖ := Complex.abs_re_le_norm (z ω)
        have hb : |((z ω) ^ 2).re| ≤ ‖z ω‖ ^ 2 :=
          (Complex.abs_re_le_norm _).trans (by rw [norm_pow])
        have := mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _)
        linarith
      rw [hsplit]
      have htri :
          |(w (f p ω) - (1 + 2 * (z ω).re)) * X (f p ω) +
              (1 + 2 * (z ω).re) * (X (f p ω) - (2 * (z ω).re - ((z ω) ^ 2).re)) -
              2 * (z ω).re * ((z ω) ^ 2).re| ≤
            |(w (f p ω) - (1 + 2 * (z ω).re)) * X (f p ω)| +
              |(1 + 2 * (z ω).re) * (X (f p ω) - (2 * (z ω).re - ((z ω) ^ 2).re))| +
              |2 * (z ω).re * ((z ω) ^ 2).re| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have hpow : 0 ≤ ‖z ω‖ ^ 3 := pow_nonneg (norm_nonneg _) 3
      have h210 : 210 / ((p : ℝ) * Real.sqrt (p : ℝ)) =
          210 * (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) := by ring
      rw [h210, ← hz_cube ω]
      linarith
    have hdiff : m - (2 + c) / (p : ℝ) = ∫ ω, (w (f p ω) * X (f p ω) - g ω) ∂μ := by
      rw [integral_sub hwX_int hg_int, hg_mean]
    rw [hdiff]
    calc |∫ ω, (w (f p ω) * X (f p ω) - g ω) ∂μ|
        ≤ ∫ ω, |w (f p ω) * X (f p ω) - g ω| ∂μ := abs_integral_le_integral_abs_real _
      _ ≤ ∫ _ω, 210 / ((p : ℝ) * Real.sqrt (p : ℝ)) ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const _) (Eventually.of_forall hpt)
      _ = 210 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by simp
  have hv_eq : v = (∫ ω, w (f p ω) * (X (f p ω)) ^ 2 ∂μ) - m ^ 2 := by
    have hsub_int : Integrable (fun ω ↦
        w (f p ω) * (X (f p ω)) ^ 2 - (2 * m) * (w (f p ω) * X (f p ω))) μ :=
      hwX2_int.sub (hwX_int.const_mul (2 * m))
    have hcongr : (fun ω ↦ w (f p ω) * (X (f p ω) - m) ^ 2) =
        fun ω ↦ (w (f p ω) * (X (f p ω)) ^ 2 - (2 * m) * (w (f p ω) * X (f p ω))) +
          m ^ 2 * w (f p ω) := by ext ω; ring
    change ∫ ω, w (f p ω) * (X (f p ω) - m) ^ 2 ∂μ = _
    rw [hcongr, integral_add hsub_int (hw_int.const_mul (m ^ 2)),
      integral_sub hwX2_int (hwX_int.const_mul (2 * m)), integral_const_mul, integral_const_mul,
      hw_int_one]
    ring
  have hm_abs : |m| ≤ 3 / Real.sqrt (p : ℝ) := by
    calc |m| ≤ ∫ ω, |w (f p ω) * X (f p ω)| ∂μ := abs_integral_le_integral_abs_real _
      _ ≤ ∫ ω, w (f p ω) * (3 / Real.sqrt (p : ℝ)) ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (hw_int.mul_const _) (Eventually.of_forall fun ω ↦ by
              dsimp only
              rw [abs_mul, abs_of_nonneg (hw_nonneg_le ω).1]
              exact mul_le_mul_of_nonneg_left (hX_bd ω) (hw_nonneg_le ω).1)
      _ = 3 / Real.sqrt (p : ℝ) := by
          rw [integral_mul_const (3 / Real.sqrt (p : ℝ)) (fun ω ↦ w (f p ω)),
            hw_int_one, one_mul]
  have hv_bd : |v - (2 + 2 * c) / (p : ℝ)| ≤ 650 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
    have hpt2 : ∀ ω, |w (f p ω) * (X (f p ω)) ^ 2 - (2 + 2 * c) / (p : ℝ)| ≤
        430 / ((p : ℝ) * Real.sqrt (p : ℝ)) := fun ω ↦ by
      have hz2_id : 4 * (z ω).re ^ 2 = (2 + 2 * c) / (p : ℝ) := by
        have h1 : 4 * (z ω).re ^ 2 = 2 / (p : ℝ) + 2 * ((z ω) ^ 2).re := by
          have h := four_re_sq_eq (z ω)
          rw [hz_sq ω] at h
          rw [show (2 : ℝ) / (p : ℝ) = 2 * (1 / (p : ℝ)) by ring]
          linarith
        rw [h1, hz2_re_eq ω]
        dsimp only [c]
        ring
      have hX_app : |X (f p ω) - 2 * (z ω).re| ≤ 25 * ‖z ω‖ ^ 2 := by
        have h1 : |X (f p ω) - (2 * (z ω).re - ((z ω) ^ 2).re)| ≤ 70 * ‖z ω‖ ^ 3 :=
          rademacher_log_expansion (hz_le ω)
        have h2 : |((z ω) ^ 2).re| ≤ ‖z ω‖ ^ 2 :=
          (Complex.abs_re_le_norm _).trans (by rw [norm_pow])
        have htri : |X (f p ω) - 2 * (z ω).re| ≤
            |X (f p ω) - (2 * (z ω).re - ((z ω) ^ 2).re)| + |((z ω) ^ 2).re| := by
          have hsub := abs_sub (X (f p ω) - (2 * (z ω).re - ((z ω) ^ 2).re)) ((z ω) ^ 2).re
          convert hsub using 1
          ring_nf
        have h70 : 70 * ‖z ω‖ ^ 3 ≤ (70 / 3 : ℝ) * ‖z ω‖ ^ 2 := by
          nlinarith [hz_le ω, sq_nonneg ‖z ω‖]
        have hsq_nn : 0 ≤ ‖z ω‖ ^ 2 := sq_nonneg ‖z ω‖
        linarith
      have hXsq_diff : |(X (f p ω)) ^ 2 - 4 * (z ω).re ^ 2| ≤ 125 * ‖z ω‖ ^ 3 := by
        have hfac : (X (f p ω)) ^ 2 - 4 * (z ω).re ^ 2 =
            (X (f p ω) - 2 * (z ω).re) * (X (f p ω) + 2 * (z ω).re) := by ring
        rw [hfac, abs_mul]
        have hsum : |X (f p ω) + 2 * (z ω).re| ≤ 5 * ‖z ω‖ := by
          calc |X (f p ω) + 2 * (z ω).re| ≤ |X (f p ω)| + |2 * (z ω).re| := abs_add_le _ _
            _ ≤ 3 * ‖z ω‖ + 2 * ‖z ω‖ := by
                have h1 : |X (f p ω)| ≤ 3 * ‖z ω‖ := abs_rademacher_log_factor_le (hz_le ω)
                have h2 : |2 * (z ω).re| ≤ 2 * ‖z ω‖ := by
                  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                  linarith [Complex.abs_re_le_norm (z ω)]
                linarith
            _ = 5 * ‖z ω‖ := by ring
        have := mul_le_mul hX_app hsum (abs_nonneg _) (by positivity)
        linarith
      have hw1 : |w (f p ω) - 1| ≤ 2 * ‖z ω‖ := by
        rw [hw_exact ω, add_sub_cancel_left, abs_mul, abs_of_nonneg (by positivity)]
        have hden : 1 ≤ 1 + 1 / (p : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]
        have h2le : 2 / (1 + 1 / (p : ℝ)) ≤ 2 := div_le_self (by norm_num) hden
        exact mul_le_mul h2le (Complex.abs_re_le_norm _) (abs_nonneg _) (by norm_num)
      rw [← hz2_id]
      have hsplit : w (f p ω) * (X (f p ω)) ^ 2 - 4 * (z ω).re ^ 2 =
          w (f p ω) * ((X (f p ω)) ^ 2 - 4 * (z ω).re ^ 2) +
          (w (f p ω) - 1) * (4 * (z ω).re ^ 2) := by ring
      rw [hsplit]
      have hA : |w (f p ω) * ((X (f p ω)) ^ 2 - 4 * (z ω).re ^ 2)| ≤ 375 * ‖z ω‖ ^ 3 := by
        rw [abs_mul, abs_of_nonneg (hw_nonneg_le ω).1]
        have := mul_le_mul (hw_nonneg_le ω).2 hXsq_diff (abs_nonneg _) (by norm_num)
        linarith
      have hB : |(w (f p ω) - 1) * (4 * (z ω).re ^ 2)| ≤ 8 * ‖z ω‖ ^ 3 := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * (z ω).re ^ 2)]
        have hre2 : 4 * (z ω).re ^ 2 ≤ 4 * ‖z ω‖ ^ 2 := by
          rw [← sq_abs (z ω).re]
          have := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (z ω)) 2
          linarith
        have := mul_le_mul hw1 hre2 (by positivity) (by positivity)
        linarith
      rw [show 430 / ((p : ℝ) * Real.sqrt (p : ℝ)) = 430 * (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) by
        ring, ← hz_cube ω]
      have hpow : 0 ≤ ‖z ω‖ ^ 3 := pow_nonneg (norm_nonneg _) 3
      linarith [abs_add_le (w (f p ω) * ((X (f p ω)) ^ 2 - 4 * (z ω).re ^ 2))
        ((w (f p ω) - 1) * (4 * (z ω).re ^ 2))]
    have hE2_bd : |(∫ ω, w (f p ω) * (X (f p ω)) ^ 2 ∂μ) - (2 + 2 * c) / (p : ℝ)| ≤
        430 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      have hdiff : (∫ ω, w (f p ω) * (X (f p ω)) ^ 2 ∂μ) - (2 + 2 * c) / (p : ℝ) =
          ∫ ω, (w (f p ω) * (X (f p ω)) ^ 2 - (2 + 2 * c) / (p : ℝ)) ∂μ := by
        rw [integral_sub hwX2_int (integrable_const _), integral_const]
        simp
      rw [hdiff]
      calc |∫ ω, (w (f p ω) * (X (f p ω)) ^ 2 - (2 + 2 * c) / (p : ℝ)) ∂μ|
          ≤ ∫ ω, |w (f p ω) * (X (f p ω)) ^ 2 - (2 + 2 * c) / (p : ℝ)| ∂μ :=
            abs_integral_le_integral_abs_real _
        _ ≤ ∫ _ω, 430 / ((p : ℝ) * Real.sqrt (p : ℝ)) ∂μ :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (integrable_const _) (Eventually.of_forall hpt2)
        _ = 430 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by simp
    have hm_abs2 : |m| ≤ 73 / (p : ℝ) := by
      have hsp3 : (3 : ℝ) ≤ Real.sqrt (p : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 9 ≤ p))
      have h210 : 210 / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤ 70 / (p : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hp_pos]
        nlinarith
      have hc_le : |2 + c| ≤ 3 := by
        have := Real.abs_cos_le_one (2 * t * Real.log (p : ℝ))
        rw [abs_le]
        constructor <;> linarith [abs_le.mp this]
      have h2c : |(2 + c) / (p : ℝ)| ≤ 3 / (p : ℝ) := by
        rw [abs_div, abs_of_pos hp_pos]
        exact div_le_div_of_nonneg_right hc_le hp_pos.le
      have htri : |m| ≤ |m - (2 + c) / (p : ℝ)| + |(2 + c) / (p : ℝ)| := by
        have := abs_add_le (m - (2 + c) / (p : ℝ)) ((2 + c) / (p : ℝ))
        simpa [sub_add_cancel] using this
      have h73 : 70 / (p : ℝ) + 3 / (p : ℝ) = 73 / (p : ℝ) := by ring
      linarith
    have hm_sq : m ^ 2 ≤ 219 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      rw [← sq_abs m, sq]
      have := mul_le_mul hm_abs2 hm_abs (abs_nonneg m) (by positivity)
      calc |m| * |m| ≤ (73 / (p : ℝ)) * (3 / Real.sqrt (p : ℝ)) := this
        _ = 219 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring
    rw [hv_eq]
    have htri : |(∫ ω, w (f p ω) * (X (f p ω)) ^ 2 ∂μ) - m ^ 2 - (2 + 2 * c) / (p : ℝ)| ≤
        |(∫ ω, w (f p ω) * (X (f p ω)) ^ 2 ∂μ) - (2 + 2 * c) / (p : ℝ)| + m ^ 2 := by
      have h1 := abs_sub ((∫ ω, w (f p ω) * (X (f p ω)) ^ 2 ∂μ) - (2 + 2 * c) / (p : ℝ)) (m ^ 2)
      rw [abs_of_nonneg (sq_nonneg m)] at h1
      convert h1 using 1
      ring_nf
    have h430 : 430 / ((p : ℝ) * Real.sqrt (p : ℝ)) + 219 / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤
        650 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      have hpos : 0 ≤ 1 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by positivity
      have heq : 650 / ((p : ℝ) * Real.sqrt (p : ℝ)) -
          (430 / ((p : ℝ) * Real.sqrt (p : ℝ)) + 219 / ((p : ℝ) * Real.sqrt (p : ℝ))) =
          1 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring
      linarith
    linarith
  have hY_le2 : ∀ ω, |X (f p ω) - m| ≤ 2 := fun ω ↦ by
    have hsp : (Real.sqrt (p : ℝ))⁻¹ ≤ 1 / 3 := inv_sqrt_le_one_third hp11
    calc |X (f p ω) - m| ≤ |X (f p ω)| + |m| := abs_sub _ _
      _ ≤ 3 / Real.sqrt (p : ℝ) + 3 / Real.sqrt (p : ℝ) := add_le_add (hX_bd ω) hm_abs
      _ = 6 * (Real.sqrt (p : ℝ))⁻¹ := by ring
      _ ≤ 2 := by linarith
  have hmgf : ∀ s : ℝ, |s| = 1 →
      ∫ ω, w (f p ω) * Real.exp (s * (X (f p ω) - m)) ∂μ ≤ Real.exp (2 * v) := fun s hs ↦ by
    have h1 : Integrable (fun ω ↦ w (f p ω) * (X (f p ω) - m)) μ := by
      have heq : (fun ω ↦ w (f p ω) * (X (f p ω) - m)) =
          fun ω ↦ w (f p ω) * X (f p ω) - m * w (f p ω) := by ext ω; ring
      rw [heq]; exact hwX_int.sub (hw_int.const_mul m)
    have h2 : Integrable (fun ω ↦ w (f p ω) * (X (f p ω) - m) ^ 2) μ := by
      have heq : (fun ω ↦ w (f p ω) * (X (f p ω) - m) ^ 2) =
          fun ω ↦ (w (f p ω) * (X (f p ω)) ^ 2 - (2 * m) * (w (f p ω) * X (f p ω))) +
            m ^ 2 * w (f p ω) := by ext ω; ring
      rw [heq]; exact (hwX2_int.sub (hwX_int.const_mul (2 * m))).add (hw_int.const_mul (m ^ 2))
    have hdom_int : Integrable (fun ω ↦ w (f p ω) *
        (1 + s * (X (f p ω) - m) + 2 * (X (f p ω) - m) ^ 2)) μ := by
      have heq : (fun ω ↦ w (f p ω) * (1 + s * (X (f p ω) - m) + 2 * (X (f p ω) - m) ^ 2)) =
          fun ω ↦ (w (f p ω) + s * (w (f p ω) * (X (f p ω) - m))) +
            2 * (w (f p ω) * (X (f p ω) - m) ^ 2) := by ext ω; ring
      rw [heq]; exact (hw_int.add (h1.const_mul s)).add (h2.const_mul 2)
    have hmean0 : ∫ ω, w (f p ω) * (X (f p ω) - m) ∂μ = 0 := by
      have heq : (fun ω ↦ w (f p ω) * (X (f p ω) - m)) =
          fun ω ↦ w (f p ω) * X (f p ω) - m * w (f p ω) := by ext ω; ring
      rw [heq, integral_sub hwX_int (hw_int.const_mul m), integral_const_mul, hw_int_one]
      ring
    have hexp_int : Integrable (fun ω ↦ w (f p ω) * Real.exp (s * (X (f p ω) - m))) μ :=
      Integrable.of_bound
        (hw_meas.mul (Real.measurable_exp.comp
          (measurable_const.mul (hX_meas.sub measurable_const)))).aestronglyMeasurable
        (3 * Real.exp 2) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw_nonneg_le ω).1 (Real.exp_pos _).le)]
          have hle : s * (X (f p ω) - m) ≤ 2 := by
            calc s * (X (f p ω) - m) ≤ |s * (X (f p ω) - m)| := le_abs_self _
              _ = |X (f p ω) - m| := by rw [abs_mul, hs, one_mul]
              _ ≤ 2 := hY_le2 ω
          exact mul_le_mul (hw_nonneg_le ω).2 (Real.exp_le_exp.mpr hle)
            (Real.exp_pos _).le (by norm_num))
    calc ∫ ω, w (f p ω) * Real.exp (s * (X (f p ω) - m)) ∂μ
        ≤ ∫ ω, w (f p ω) * (1 + s * (X (f p ω) - m) + 2 * (X (f p ω) - m) ^ 2) ∂μ :=
          integral_mono hexp_int hdom_int fun ω ↦ by
            refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg_le ω).1
            have hs2 : (s * (X (f p ω) - m)) ^ 2 = (X (f p ω) - m) ^ 2 := by
              rw [mul_pow, ← sq_abs s, hs, one_pow, one_mul]
            have h := exp_le_one_add_add_two_sq (y := s * (X (f p ω) - m))
              (by rw [abs_mul, hs, one_mul]; exact hY_le2 ω)
            rwa [hs2] at h
      _ = 1 + 2 * v := by
          have hadd12 : Integrable (fun ω ↦
              w (f p ω) + s * (w (f p ω) * (X (f p ω) - m))) μ :=
            hw_int.add (h1.const_mul s)
          have heq : (fun ω ↦ w (f p ω) * (1 + s * (X (f p ω) - m) + 2 * (X (f p ω) - m) ^ 2)) =
              fun ω ↦ (w (f p ω) + s * (w (f p ω) * (X (f p ω) - m))) +
                2 * (w (f p ω) * (X (f p ω) - m) ^ 2) := by ext ω; ring
          rw [heq, integral_add hadd12 (h2.const_mul 2),
            integral_add hw_int (h1.const_mul s), integral_const_mul, integral_const_mul,
            hw_int_one, hmean0]
          ring
      _ ≤ Real.exp (2 * v) := by linarith [Real.add_one_le_exp (2 * v)]
  exact ⟨hw_nonneg_le, hw_int_one, hX_bd, hm_bd, hv_bd,
    by simpa using hmgf 1 (by norm_num), by simpa using hmgf (-1) (by norm_num)⟩

/-! ### 4. Block-Level Tilted Moment Bounds -/

/-- Block-level mean-zero, variance-additivity, and bilateral sub-exponential MGF bounds under
`primeTiltMeasure μ f S w` for any centered sum over a prime block $B \subseteq S$. -/
theorem block_tilted_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℂ} (hf_meas : ∀ n, Measurable (f n))
    (hf_ind : iIndepFun (fun p : {p : ℕ // p.Prime} ↦ f p.val) μ)
    {S B : Finset ℕ} (hBS : B ⊆ S) (hS : ∀ p ∈ S, p.Prime)
    {w : ℕ → ℂ → ℝ} (hw_meas : ∀ p ∈ S, Measurable (w p))
    (hw_nn : ∀ p ∈ S, ∀ ω, 0 ≤ w p (f p ω))
    (hw_bd : ∀ p ∈ S, ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, w p (f p ω) ≤ M)
    (hw_one : ∀ p ∈ S, ∫ ω, w p (f p ω) ∂μ = 1)
    {Y : ℕ → ℂ → ℝ} (hY_meas : ∀ p ∈ B, Measurable (Y p))
    (hY_bd : ∀ p ∈ B, ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, |Y p (f p ω)| ≤ M)
    (hY_mean : ∀ p ∈ B, ∫ ω, w p (f p ω) * Y p (f p ω) ∂μ = 0)
    {v : ℕ → ℝ} (hv_eq : ∀ p ∈ B, ∫ ω, w p (f p ω) * (Y p (f p ω)) ^ 2 ∂μ = v p)
    (hmgf_pos : ∀ p ∈ B, ∫ ω, w p (f p ω) * Real.exp (Y p (f p ω)) ∂μ ≤ Real.exp (2 * v p))
    (hmgf_neg : ∀ p ∈ B, ∫ ω, w p (f p ω) * Real.exp (-Y p (f p ω)) ∂μ ≤ Real.exp (2 * v p)) :
    let ν := primeTiltMeasure μ f S w
    let ξ : Ω → ℝ := fun ω ↦ ∑ p ∈ B, Y p (f p ω)
    (∫ ω, ξ ω ∂ν = 0) ∧
    (∫ ω, (ξ ω) ^ 2 ∂ν = ∑ p ∈ B, v p) ∧
    (Integrable (fun ω ↦ Real.exp (ξ ω)) ν ∧ Integrable (fun ω ↦ Real.exp (-ξ ω)) ν) ∧
    (∫ ω, Real.exp (ξ ω) ∂ν ≤ Real.exp (2 * ∑ p ∈ B, v p)) ∧
    (∫ ω, Real.exp (-ξ ω) ∂ν ≤ Real.exp (2 * ∑ p ∈ B, v p)) := by
  classical
  dsimp only
  set ν := primeTiltMeasure μ f S w
  set ξ : Ω → ℝ := fun ω ↦ ∑ p ∈ B, Y p (f p ω)
  have : IsProbabilityMeasure ν :=
    isProbabilityMeasure_primeTiltMeasure hf_meas hf_ind hS hw_meas hw_nn hw_bd hw_one
  have hν_ind : iIndepFun (fun p : S ↦ f p.val) ν :=
    iIndepFun_primeTiltMeasure hf_meas hf_ind hS hw_meas hw_nn hw_bd hw_one
  have hY_int : ∀ p ∈ B, Integrable (fun ω ↦ Y p (f p ω)) ν := fun p hp ↦ by
    obtain ⟨M, hM0, hM⟩ := hY_bd p hp
    exact Integrable.of_bound ((hY_meas p hp).comp (hf_meas p)).aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hM ω)
  have hY_mean_ν : ∀ p ∈ B, ∫ ω, Y p (f p ω) ∂ν = 0 := fun p hp ↦ by
    rw [integral_prime_primeTiltMeasure_eq hf_meas hf_ind hS hw_meas hw_nn hw_bd hw_one
      (hBS hp) (h := Y p) (hY_meas p hp) (hY_bd p hp)]
    exact hY_mean p hp
  have hξ_mean : ∫ ω, ξ ω ∂ν = 0 := by
    rw [integral_finsetSum B hY_int]
    exact Finset.sum_eq_zero hY_mean_ν
  have hY_sq_ν : ∀ p ∈ B, ∫ ω, (Y p (f p ω)) ^ 2 ∂ν = v p := fun p hp ↦ by
    obtain ⟨M, hM0, hM⟩ := hY_bd p hp
    rw [integral_prime_primeTiltMeasure_eq hf_meas hf_ind hS hw_meas hw_nn hw_bd hw_one
      (hBS hp) (h := fun z ↦ (Y p z) ^ 2) ((hY_meas p hp).pow_const 2)
      ⟨M ^ 2, sq_nonneg M, fun ω ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hM ω) 2⟩]
    exact hv_eq p hp
  have hξ_var : ∫ ω, (ξ ω) ^ 2 ∂ν = ∑ p ∈ B, v p := by
    have hsq_eq : (fun ω ↦ (ξ ω) ^ 2) =
        fun ω ↦ ∑ p ∈ B, ∑ q ∈ B, Y p (f p ω) * Y q (f q ω) := by
      ext ω
      simp only [ξ, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hsq_eq, integral_finsetSum B (fun p hp ↦ integrable_finsetSum B fun q hq ↦ by
      obtain ⟨Mp, _, hMp⟩ := hY_bd p hp
      obtain ⟨Mq, _, hMq⟩ := hY_bd q hq
      exact Integrable.of_bound
        (((hY_meas p hp).comp (hf_meas p)).mul
          ((hY_meas q hq).comp (hf_meas q))).aestronglyMeasurable
        (Mp * Mq) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hMp ω) (hMq ω) (abs_nonneg _) (by positivity)))]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [integral_finsetSum B fun q hq ↦ by
      obtain ⟨Mp, _, hMp⟩ := hY_bd p hp
      obtain ⟨Mq, _, hMq⟩ := hY_bd q hq
      exact Integrable.of_bound
        (((hY_meas p hp).comp (hf_meas p)).mul
          ((hY_meas q hq).comp (hf_meas q))).aestronglyMeasurable
        (Mp * Mq) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hMp ω) (hMq ω) (abs_nonneg _) (by positivity))]
    rw [Finset.sum_eq_single p]
    · simpa [sq] using hY_sq_ν p hp
    · intro q hq hqp
      have hind_pq : IndepFun (f p) (f q) ν :=
        hν_ind.indepFun (i := ⟨p, hBS hp⟩) (j := ⟨q, hBS hq⟩)
          (fun h ↦ hqp (congrArg Subtype.val h).symm)
      have hind_Y : IndepFun (Y p ∘ f p) (Y q ∘ f q) ν :=
        hind_pq.comp (hY_meas p hp) (hY_meas q hq)
      have hmul := IndepFun.integral_mul_eq_mul_integral hind_Y
        ((hY_meas p hp).comp (hf_meas p)).aestronglyMeasurable
        ((hY_meas q hq).comp (hf_meas q)).aestronglyMeasurable
      simp only [Pi.mul_apply, Function.comp_apply] at hmul
      rw [hmul, hY_mean_ν p hp, zero_mul]
    · intro hp'; exact absurd hp hp'
  have hξ_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, |ξ ω| ≤ M := by
    choose M hM0 hM using hY_bd
    refine ⟨∑ p ∈ B.attach, M p.val p.property, Finset.sum_nonneg fun p _ ↦ hM0 p.val p.property,
        fun ω ↦ ?_⟩
    calc |∑ p ∈ B, Y p (f p ω)|
        ≤ ∑ p ∈ B, |Y p (f p ω)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ p ∈ B.attach, |Y p.val (f p.val ω)| := (Finset.sum_attach B _).symm
      _ ≤ ∑ p ∈ B.attach, M p.val p.property := Finset.sum_le_sum fun p _ ↦ hM p.val p.property ω
  have hξ_meas : Measurable ξ :=
    Finset.measurable_sum B fun p hp ↦ (hY_meas p hp).comp (hf_meas p)
  have hexp_int_pos : Integrable (fun ω ↦ Real.exp (ξ ω)) ν := by
    obtain ⟨M, _, hM⟩ := hξ_bd
    exact Integrable.of_bound (Real.measurable_exp.comp hξ_meas).aestronglyMeasurable
      (Real.exp M) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hM ω)))
  have hexp_int_neg : Integrable (fun ω ↦ Real.exp (-ξ ω)) ν := by
    obtain ⟨M, _, hM⟩ := hξ_bd
    exact Integrable.of_bound (Real.measurable_exp.comp hξ_meas.neg).aestronglyMeasurable
      (Real.exp M) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (hM ω)))
  have hmgf_block : ∀ s : ℝ, |s| = 1 →
      (∀ p ∈ B, ∫ ω, w p (f p ω) * Real.exp (s * Y p (f p ω)) ∂μ ≤ Real.exp (2 * v p)) →
      ∫ ω, Real.exp (s * ξ ω) ∂ν ≤ Real.exp (2 * ∑ p ∈ B, v p) := fun s hs hsingle ↦ by
    rw [integral_primeTiltMeasure_eq hf_meas hw_meas hw_nn]
    let g : ℕ → ℂ → ℝ := fun p z ↦
      if p ∈ B then w p z * Real.exp (s * Y p z) else w p z
    have hprod_eq : (fun ω ↦ (∏ p ∈ S, w p (f p ω)) * Real.exp (s * ξ ω)) =
        fun ω ↦ ∏ p ∈ S, g p (f p ω) := by
      ext ω
      simp only [ξ, Finset.mul_sum, Real.exp_sum]
      rw [← Finset.prod_sdiff hBS, ← Finset.prod_sdiff hBS (f := fun p ↦ g p (f p ω)),
        mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      · exact Finset.prod_congr rfl fun p hp ↦ by
          simp only [g, (Finset.mem_sdiff.mp hp).2, ↓reduceIte]
      · exact Finset.prod_congr rfl fun p hp ↦ by simp only [g, hp, ↓reduceIte]
    have hg_meas : ∀ p ∈ S, Measurable (g p) := fun p hp ↦ by
      by_cases hpB : p ∈ B
      · simp only [g, hpB, ↓reduceIte]
        exact (hw_meas p hp).mul (Real.measurable_exp.comp (measurable_const.mul (hY_meas p hpB)))
      · simp only [g, hpB, ↓reduceIte]; exact hw_meas p hp
    have hg_bd : ∀ p ∈ S, ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, |g p (f p ω)| ≤ M := fun p hp ↦ by
      obtain ⟨Mw, hMw, hMw_bd⟩ := hw_bd p hp
      by_cases hpB : p ∈ B
      · obtain ⟨My, _, hMy_bd⟩ := hY_bd p hpB
        refine ⟨Mw * Real.exp My, by positivity, fun ω ↦ ?_⟩
        simp only [g, hpB, ↓reduceIte]
        rw [abs_of_nonneg (mul_nonneg (hw_nn p hp ω) (Real.exp_pos _).le)]
        refine mul_le_mul (hMw_bd ω) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hMw
        calc s * Y p (f p ω) ≤ |s * Y p (f p ω)| := le_abs_self _
          _ = |Y p (f p ω)| := by rw [abs_mul, hs, one_mul]
          _ ≤ My := hMy_bd ω
      · refine ⟨Mw, hMw, fun ω ↦ ?_⟩
        simp only [g, hpB, ↓reduceIte, abs_of_nonneg (hw_nn p hp ω)]; exact hMw_bd ω
    rw [hprod_eq, integral_prod_of_iIndepFun hf_meas hf_ind hS hg_meas hg_bd]
    have hsplit : (∏ p ∈ S, ∫ ω, g p (f p ω) ∂μ) =
        ∏ p ∈ B, ∫ ω, w p (f p ω) * Real.exp (s * Y p (f p ω)) ∂μ := by
      rw [← Finset.prod_sdiff hBS]
      have hcompl : ∏ p ∈ S \ B, ∫ ω, g p (f p ω) ∂μ = 1 :=
        Finset.prod_eq_one fun p hp ↦ by
          have hpS := (Finset.mem_sdiff.mp hp).1
          have hpB := (Finset.mem_sdiff.mp hp).2
          simp only [g, hpB, ↓reduceIte]; exact hw_one p hpS
      rw [hcompl, one_mul]
      exact Finset.prod_congr rfl fun p hp ↦ by simp only [g, hp, ↓reduceIte]
    rw [hsplit]
    calc ∏ p ∈ B, ∫ ω, w p (f p ω) * Real.exp (s * Y p (f p ω)) ∂μ
        ≤ ∏ p ∈ B, Real.exp (2 * v p) :=
          Finset.prod_le_prod₀
            (fun p hp ↦ integral_nonneg fun ω ↦ mul_nonneg (hw_nn p (hBS hp) ω) (Real.exp_pos _).le)
            hsingle
      _ = Real.exp (2 * ∑ p ∈ B, v p) := by rw [← Real.exp_sum, ← Finset.mul_sum]
  exact ⟨hξ_mean, hξ_var, ⟨hexp_int_pos, hexp_int_neg⟩,
    by simpa using hmgf_block 1 (by norm_num) (by simpa using hmgf_pos),
    by simpa using hmgf_block (-1) (by norm_num) (by simpa using hmgf_neg)⟩

end PaperLib.RandomMultiplicative
