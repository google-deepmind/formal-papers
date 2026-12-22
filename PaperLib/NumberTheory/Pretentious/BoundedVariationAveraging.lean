module

public import PaperLib.NumberTheory.Pretentious.Basic
public import Mathlib.Analysis.BoundedVariation

import PaperLib.NumberTheory.EulerProduct.HarmonicInterval
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hall–Tenenbaum Bounded-Variation Periodic Prime-Phase Averaging

Unconditional periodic prime-phase averaging estimates under standard Lean axioms for functions
of bounded variation, derived from the classical Prime Number Theorem
(`Chebyshev.exists_abs_theta_sub_self_le_exp_sqrt_log`), Jordan decomposition into monotone
functions, and Fubini layer-cake integration:

1. `Pretentious.exists_abs_sum_primesInRange_log_div_sub_log_unif_le`: uniform Chebyshev–Mertens
   logarithmic prime-sum bound
   $$\Bigl|\sum_{A < p \le B} \frac{\log p}{p} - \log \frac{B}{A}\Bigr| \le
     C_1 \exp(-c_1 \sqrt{\log A})$$
   for all $2 \le A \le B$, removing the $\log(B / A)$ growth factor via telescoping.
2. `Pretentious.exists_abs_sum_primesInRange_bv_log_div_sub_integral_le` and
   `Pretentious.exists_abs_sum_primesInRange_bv_log_div_sub_integral_sup_le`: Jordan-Fubini
   prime-sum approximation for any function $g$ of bounded variation on $[a, b]$ with
   $2 \le e^a \le e^b$.
3. `Pretentious.exists_abs_sum_primesInRange_periodic_bv_zero_mean_div_le`,
   `Pretentious.exists_abs_sum_primesInRange_periodic_bv_div_sub_le'`, and
   `Pretentious.exists_abs_sum_primesInRange_periodic_bv_div_sub_le`: Hall–Tenenbaum periodic
   bounded-variation prime-sum averaging over $w < p \le z$ without any upper cutoff in $z$.
4. `Pretentious.eVariationOn_indicator_of_ordConnected_le_two`,
   `Pretentious.eVariationOn_indicator_of_ordConnected_le`,
   `Pretentious.boundedVariationOn_indicator_of_ordConnected`,
   `Pretentious.eVariationOn_mul_indicator_of_ordConnected_le`, and
   `Pretentious.boundedVariationOn_mul_indicator_of_ordConnected`: total variation bounds for
   indicators of order-connected sets and their products with $1$-Lipschitz $1$-bounded maps.

## Main declarations

* `Pretentious.exists_abs_sum_primesInRange_log_div_sub_log_unif_le`
* `Pretentious.exists_abs_sum_primesInRange_bv_log_div_sub_integral_le`
* `Pretentious.exists_abs_sum_primesInRange_bv_log_div_sub_integral_sup_le`
* `Pretentious.exists_abs_sum_primesInRange_periodic_bv_zero_mean_div_le`
* `Pretentious.exists_abs_sum_primesInRange_periodic_bv_div_sub_le'`
* `Pretentious.exists_abs_sum_primesInRange_periodic_bv_div_sub_le`
* `Pretentious.eVariationOn_indicator_of_ordConnected_le_two`
* `Pretentious.eVariationOn_indicator_of_ordConnected_le`
* `Pretentious.boundedVariationOn_indicator_of_ordConnected`
* `Pretentious.eVariationOn_mul_indicator_of_ordConnected_le`
* `Pretentious.boundedVariationOn_mul_indicator_of_ordConnected`

## References

* Alexander P. Mangerel, *On a conjecture of Goldmakher*, arXiv:2605.29111 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Real Filter Finset MeasureTheory
open scoped BigOperators Topology ENNReal

namespace Pretentious

/-! ### Uniform Chebyshev–Mertens Prime Logarithmic Sum Estimate -/

section UniformPrimeLogSum

private lemma primesInRange_self_empty (a : ℝ) : primesInRange a a = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hp ↦ by
    rcases mem_primesInRange.mp hp with ⟨_, h1, h2⟩; linarith

private lemma primesInRange_split {A B C : ℝ} (hAB : A ≤ B) (hBC : B ≤ C) (φ : ℕ → ℝ) :
    ∑ p ∈ primesInRange A C, φ p = ∑ p ∈ primesInRange A B, φ p + ∑ p ∈ primesInRange B C, φ p := by
  rw [← primesInRange_union_primesInRange hAB hBC, Finset.sum_union (disjoint_primesInRange A B C)]

private lemma theta_nat_sub_theta_pred {n : ℕ} (hn : 1 ≤ n) :
    Chebyshev.theta (n : ℝ) - Chebyshev.theta ((n - 1 : ℕ) : ℝ) =
      if n.Prime then Real.log (n : ℝ) else 0 := by
  rw [Chebyshev.theta, Chebyshev.theta, Nat.floor_natCast, Nat.floor_natCast,
    show Finset.Ioc 0 n = insert n (Finset.Ioc 0 (n - 1)) by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega, Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.sum_insert (fun h ↦ by simp only [Finset.mem_filter, Finset.mem_Ioc] at h; omega)]
    ring
  · ring

private lemma sum_Ico_tele (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Ico a b, (f n - f (n + 1)) = f a - f b := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show Ico a (a + (k + 1)) = insert (a + k) (Ico a (a + k)) by
        ext x; simp only [mem_Ico, mem_insert]; omega,
      sum_insert (by simp), ih (by omega), show a + (k + 1) = a + k + 1 by omega]; ring

private lemma abel_theta_sub_self_Ioc (M_lo M_hi : ℕ) (hM : M_lo ≤ M_hi) : ∑ n ∈ Ioc M_lo M_hi,
      ((Chebyshev.theta (n : ℝ) - Chebyshev.theta ((n - 1 : ℕ) : ℝ)) - 1) / (n : ℝ) =
    (Chebyshev.theta (M_hi : ℝ) - (M_hi : ℝ)) / (M_hi : ℝ) -
    (Chebyshev.theta (M_lo : ℝ) - (M_lo : ℝ)) / (M_lo : ℝ) +
    ∑ n ∈ Ico M_lo M_hi,
      (Chebyshev.theta (n : ℝ) - (n : ℝ)) * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := by
  obtain ⟨k, rfl⟩ : ∃ k, M_hi = M_lo + k := ⟨M_hi - M_lo, by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show Ioc M_lo (M_lo + (k + 1)) = insert (M_lo + k + 1) (Ioc M_lo (M_lo + k)) by
        ext x; simp only [mem_Ioc, mem_insert]; omega, sum_insert (by simp),
      show Ico M_lo (M_lo + (k + 1)) = insert (M_lo + k) (Ico M_lo (M_lo + k)) by
        ext x; simp only [mem_Ico, mem_insert]; omega, sum_insert (by simp),
      ih (by omega), show M_lo + k + 1 - 1 = M_lo + k by omega,
      show ((M_lo + (k + 1) : ℕ) : ℝ) = ((M_lo + k : ℕ) : ℝ) + 1 by push_cast; ring,
      show ((M_lo + k + 1 : ℕ) : ℝ) = ((M_lo + k : ℕ) : ℝ) + 1 by push_cast; ring]
    have hMk1 : ((M_lo + k : ℕ) : ℝ) + 1 ≠ 0 := (by positivity); field_simp [hMk1]; ring

private lemma sum_Ico_log_nat_div (M_lo M_hi : ℕ) (hMlo : 1 ≤ M_lo) (hM : M_lo ≤ M_hi) :
    ∑ n ∈ Ico M_lo M_hi, Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) =
      Real.log ((M_hi : ℝ) / (M_lo : ℝ)) := by
  have hMlo_pos : (0 : ℝ) < M_lo := Nat.cast_pos.mpr hMlo
  obtain ⟨k, rfl⟩ : ∃ k, M_hi = M_lo + k := ⟨M_hi - M_lo, by omega⟩
  induction k with
  | zero => simp [div_self hMlo_pos.ne']
  | succ k ih =>
    have hk_pos : (0 : ℝ) < ((M_lo + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < ((M_lo + k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [show Ico M_lo (M_lo + (k + 1)) = insert (M_lo + k) (Ico M_lo (M_lo + k)) by
        ext x; simp only [mem_Ico, mem_insert]; omega, sum_insert (by simp), ih (by omega),
      show M_lo + (k + 1) = M_lo + k + 1 by omega,
      ← Real.log_mul (div_pos hk1_pos hk_pos).ne' (div_pos hk_pos hMlo_pos).ne',
      div_mul_div_cancel₀ hk_pos.ne']

private lemma abs_sum_Ioc_one_div_sub_log_le {A B : ℝ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    |∑ n ∈ Ioc ⌊A⌋₊ ⌊B⌋₊, (1 : ℝ) / (n : ℝ) - Real.log (B / A)| ≤ 6 / A := by
  set N_A : ℕ := ⌊A⌋₊; set N_B : ℕ := ⌊B⌋₊
  have hNA_ge1 : 1 ≤ N_A := Nat.le_floor (by norm_num; linarith)
  have hNA_le_NB : N_A ≤ N_B := Nat.floor_mono hAB
  have hNA_pos : (0 : ℝ) < N_A := Nat.cast_pos.mpr hNA_ge1
  have hNB_pos : (0 : ℝ) < N_B := Nat.cast_pos.mpr (hNA_ge1.trans hNA_le_NB)
  have hlog_step : ∀ n : ℕ, 1 ≤ n → ((n + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ∧
        Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ (n : ℝ)⁻¹ := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hlo := Real.one_sub_inv_le_log_of_pos (div_pos hn1_pos hn_pos); rw [inv_div] at hlo
    exact ⟨hlo.trans_eq' (by rw [hcast]; field_simp [hn1_pos.ne']; ring),
      (Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)).trans_eq
        (by rw [hcast]; field_simp [hn_pos.ne']; ring)⟩
  have hIoc_eq : ∑ n ∈ Ioc N_A N_B, (1 : ℝ) / (n : ℝ) = ∑ n ∈ Ico N_A N_B, ((n + 1 : ℕ) : ℝ)⁻¹ :=
    sum_bij (fun n _ ↦ n - 1)
      (fun n hn ↦ by rcases mem_Ioc.mp hn with ⟨_, _⟩; exact mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun _ h1 _ h2 _ ↦ by have := (mem_Ioc.mp h1).1; have := (mem_Ioc.mp h2).1; omega)
      (fun m hm ↦ by
        rcases mem_Ico.mp hm with ⟨_, _⟩; exact ⟨m + 1, mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun n hn ↦ by rw [one_div, show n - 1 + 1 = n by have := (mem_Ioc.mp hn).1; omega])
  have hpart1 : |∑ n ∈ Ioc N_A N_B, (1 : ℝ) / (n : ℝ) - Real.log ((N_B : ℝ) / (N_A : ℝ))| ≤
      (N_A : ℝ)⁻¹ := by
    have hlo : ∑ n ∈ Ioc N_A N_B, (1 : ℝ) / (n : ℝ) ≤ Real.log ((N_B : ℝ) / (N_A : ℝ)) := by
      rw [hIoc_eq, ← sum_Ico_log_nat_div N_A N_B hNA_ge1 hNA_le_NB]
      exact sum_le_sum fun n hn ↦ (hlog_step n (hNA_ge1.trans (mem_Ico.mp hn).1)).1
    have hhi : Real.log ((N_B : ℝ) / (N_A : ℝ)) ≤
        ∑ n ∈ Ioc N_A N_B, (1 : ℝ) / (n : ℝ) + (N_A : ℝ)⁻¹ := by
      have h1 : Real.log ((N_B : ℝ) / (N_A : ℝ)) ≤ ∑ n ∈ Ico N_A N_B, (n : ℝ)⁻¹ := by
        rw [← sum_Ico_log_nat_div N_A N_B hNA_ge1 hNA_le_NB]
        exact sum_le_sum fun n hn ↦ (hlog_step n (hNA_ge1.trans (mem_Ico.mp hn).1)).2
      have hdiff := sum_Ico_tele (fun n : ℕ ↦ (n : ℝ)⁻¹) N_A N_B hNA_le_NB
      rw [sum_sub_distrib, ← hIoc_eq] at hdiff; linarith [show (0 : ℝ) ≤ (N_B : ℝ)⁻¹ by positivity]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hlog_floor : ∀ {u : ℝ}, 2 ≤ u → |Real.log ((⌊u⌋₊ : ℝ) / u)| ≤ 2 / u := fun {u} hu ↦ by
    have hu_pos : 0 < u := by linarith
    have hfl_gt : u / 2 ≤ (⌊u⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one u
      have : (1 : ℝ) ≤ (⌊u⌋₊ : ℝ) := Nat.one_le_cast.mpr (Nat.le_floor (by norm_num; linarith))
      linarith
    have hq_pos : 0 < (⌊u⌋₊ : ℝ) / u := div_pos (by linarith) hu_pos
    rw [abs_of_nonpos
      (Real.log_nonpos hq_pos.le ((div_le_one hu_pos).mpr (Nat.floor_le hu_pos.le)))]
    have h1 := Real.one_sub_inv_le_log_of_pos hq_pos
    have h2 : 1 - ((⌊u⌋₊ : ℝ) / u)⁻¹ = -(u - (⌊u⌋₊ : ℝ)) / (⌊u⌋₊ : ℝ) := by
      field_simp [hu_pos.ne', (by linarith : (⌊u⌋₊ : ℝ) ≠ 0)]; ring
    have h4 : (u - (⌊u⌋₊ : ℝ)) / (⌊u⌋₊ : ℝ) ≤ 1 / (u / 2) :=
      div_le_div₀ zero_le_one (by linarith [Nat.lt_floor_add_one u]) (by linarith) hfl_gt
    rw [h2, neg_div] at h1; rw [one_div_div] at h4; linarith
  have hlog_err : |Real.log ((N_B : ℝ) / (N_A : ℝ)) - Real.log (B / A)| ≤ 2 / B + 2 / A := by
    rw [show Real.log ((N_B : ℝ) / (N_A : ℝ)) - Real.log (B / A) =
        Real.log ((N_B : ℝ) / B) - Real.log ((N_A : ℝ) / A) by
      rw [Real.log_div hNB_pos.ne' hNA_pos.ne', Real.log_div (by linarith) (by linarith),
        Real.log_div hNB_pos.ne' (by linarith), Real.log_div hNA_pos.ne' (by linarith)]; ring]
    exact (abs_sub _ _).trans (add_le_add (hlog_floor (hA.trans hAB)) (hlog_floor hA))
  have hNA_inv : (N_A : ℝ)⁻¹ ≤ 2 / A := by
    have : A / 2 ≤ (N_A : ℝ) := by
      have := Nat.lt_floor_add_one A; have : (1 : ℝ) ≤ (N_A : ℝ) := Nat.one_le_cast.mpr hNA_ge1
      linarith
    simpa [inv_div] using inv_anti₀ (by linarith) this
  have h2B : 2 / B ≤ 2 / A := by gcongr
  exact ((abs_sub_le (∑ n ∈ Ioc N_A N_B, (1 : ℝ) / (n : ℝ))
    (Real.log ((N_B : ℝ) / (N_A : ℝ))) (Real.log (B / A))).trans
    (add_le_add hpart1 hlog_err)).trans (by
      calc (N_A : ℝ)⁻¹ + (2 / B + 2 / A) ≤ 2 / A + (2 / A + 2 / A) := by gcongr
        _ = 6 / A := by ring)

private lemma sum_range_one_div_succ_sq_le (M : ℕ) :
    ∑ j ∈ Finset.range M, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 ≤ 2 := by
  have hterm : ∀ j ∈ Finset.range M, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 ≤
      2 * (1 / ((j + 1 : ℕ) : ℝ) - 1 / ((j + 2 : ℕ) : ℝ)) := fun j _ ↦ by
    have hm_ge1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 1)
    have hm_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by linarith
    rw [show ((j + 2 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) + 1 by push_cast; ring, ← sub_nonneg,
      show 2 * (1 / ((j + 1 : ℕ) : ℝ) - 1 / (((j + 1 : ℕ) : ℝ) + 1)) -
        1 / ((j + 1 : ℕ) : ℝ) ^ 2 = (((j + 1 : ℕ) : ℝ) - 1) /
        (((j + 1 : ℕ) : ℝ) ^ 2 * (((j + 1 : ℕ) : ℝ) + 1)) by
        field_simp [hm_pos.ne', (by linarith : ((j + 1 : ℕ) : ℝ) + 1 ≠ 0)]; ring]
    exact div_nonneg (by linarith) (by positivity)
  have htele := sum_Ico_tele (fun j : ℕ ↦ (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) 0 M (Nat.zero_le M)
  rw [Nat.Ico_zero_eq_range] at htele
  have hsum : ∑ j ∈ Finset.range M, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 ≤
      2 * (1 / ((0 + 1 : ℕ) : ℝ) - 1 / ((M + 1 : ℕ) : ℝ)) := by
    rw [← htele, Finset.mul_sum]; exact Finset.sum_le_sum hterm
  exact hsum.trans (by
    calc 2 * (1 / ((0 + 1 : ℕ) : ℝ) - 1 / ((M + 1 : ℕ) : ℝ))
        ≤ 2 * (1 - 0) := mul_le_mul_of_nonneg_left
          (sub_le_sub (by norm_num) (by positivity)) zero_le_two
      _ = 2 := by norm_num)

private lemma exp_neg_mul_sqrt_le_div_sq {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    Real.exp (-α * Real.sqrt x) ≤ (24 / α ^ 4) / x ^ 2 := by
  set u : ℝ := α * Real.sqrt x
  have hterm4 : (α ^ 4 * x ^ 2) / 24 ≤ Real.exp u := by
    have hu4 : u ^ 4 / (Nat.factorial 4 : ℝ) = (α ^ 4 * x ^ 2) / 24 := by
      have h4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num
      have h4x : Real.sqrt x ^ 4 = x ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hx.le]
      rw [h4]; dsimp only [u]; rw [mul_pow, h4x]
    rw [← hu4]
    exact (Finset.single_le_sum (f := fun i : ℕ ↦ u ^ i / (Nat.factorial i : ℝ))
      (fun i _ ↦ by positivity) (Finset.mem_range.mpr (by omega))).trans
      (Real.sum_le_exp_of_nonneg (mul_pos hα (Real.sqrt_pos.mpr hx)).le 5)
  rw [neg_mul, Real.exp_neg]; exact (inv_anti₀ (by positivity) hterm4).trans_eq (by ring)

private lemma sum_range_exp_neg_mul_sqrt_le {α : ℝ} (hα : 0 < α) (K : ℕ) :
    ∑ j ∈ Finset.range K, Real.exp (-α * Real.sqrt (j : ℝ)) ≤ 1 + 48 / α ^ 4 := by
  cases K with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | succ M =>
    rw [Finset.sum_range_succ']
    have htail : ∑ j ∈ Finset.range M, Real.exp (-α * Real.sqrt ((j + 1 : ℕ) : ℝ)) ≤ 48 / α ^ 4 :=
      calc ∑ j ∈ Finset.range M, Real.exp (-α * Real.sqrt ((j + 1 : ℕ) : ℝ))
          ≤ (24 / α ^ 4) * ∑ j ∈ Finset.range M, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦
              (exp_neg_mul_sqrt_le_div_sq hα (Nat.cast_pos.mpr (by omega : 0 < j + 1))).trans_eq
                (by ring)
        _ ≤ (24 / α ^ 4) * 2 :=
            mul_le_mul_of_nonneg_left (sum_range_one_div_succ_sq_le M) (by positivity)
        _ = 48 / α ^ 4 := by ring
    simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, Real.exp_zero]; linarith

private lemma one_div_four_mul_sq_log_le {n : ℕ} (hn : 2 ≤ n) :
    1 / (4 * ((n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2) ≤
      1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
  have hn_ge2 : (2 : ℝ) ≤ n := (by exact_mod_cast hn); have hn_pos : (0 : ℝ) < n := (by linarith)
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlog_n1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) := Real.log_pos (by push_cast; linarith)
  have hlog_diff : 1 / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
    rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hn1_pos hn_pos)
    have h2 : 1 - (((n + 1 : ℕ) : ℝ) / (n : ℝ))⁻¹ = 1 / ((n + 1 : ℕ) : ℝ) := by
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      field_simp [hn_pos.ne', (by linarith : (n : ℝ) + 1 ≠ 0)]; ring
    linarith
  have hlog_n1_le : Real.log ((n + 1 : ℕ) : ℝ) ≤ 4 * Real.log (n : ℝ) := by
    have hsq : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by push_cast; nlinarith
    have h2log : Real.log ((n + 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) :=
      (Real.log_le_log hn1_pos hsq).trans_eq (by rw [Real.log_pow]; norm_num)
    linarith
  rw [show 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) =
      (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
        (Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) by
    field_simp [hlog_n_pos.ne', hlog_n1_pos.ne'],
    show 1 / (4 * ((n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2) =
      (1 / ((n + 1 : ℕ) : ℝ)) / (Real.log (n : ℝ) * (4 * Real.log (n : ℝ))) by ring]
  exact div_le_div₀ (sub_nonneg.mpr (Real.log_le_log hn_pos (by push_cast; linarith)))
    hlog_diff (by positivity) (mul_le_mul_of_nonneg_left hlog_n1_le hlog_n_pos.le)

/-- Uniform Chebyshev–Mertens logarithmic prime-sum bound: there exist constants `c₁, C₁ > 0`
such that for all `2 ≤ A ≤ B`,
`|(∑ p ∈ primesInRange A B, log p / p) - log (B / A)| ≤ C₁ * exp (-c₁ * sqrt (log A))`. -/
theorem exists_abs_sum_primesInRange_log_div_sub_log_unif_le : ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧
      ∀ {A B : ℝ}, 2 ≤ A → A ≤ B →
        |∑ p ∈ primesInRange A B, Real.log (p : ℝ) / (p : ℝ) - Real.log (B / A)| ≤
          C₁ * Real.exp (-c₁ * Real.sqrt (Real.log A)) := by
  obtain ⟨c₀, C_pnt, hc₀, hC_pnt, htheta⟩ := Chebyshev.exists_abs_theta_sub_self_le_exp_sqrt_log
  set c₁ : ℝ := c₀ / 2; have hc₁ : 0 < c₁ := by positivity
  let K_inv : ℝ := Real.exp (c₁ ^ 2 / 4); let K_c : ℝ := Real.exp c₁
  let K_tail : ℝ := 1536 / (c₀ ^ 4 * Real.log 2)
  let C₁ : ℝ := C_pnt * K_c + C_pnt * K_c + C_pnt * K_c * K_tail + 6 * K_inv
  refine ⟨c₁, C₁, hc₁, by positivity [Real.log_pos one_lt_two], fun {A B} hA hAB ↦ ?_⟩
  set N_A : ℕ := ⌊A⌋₊; set N_B : ℕ := ⌊B⌋₊
  have hNA_ge2 : 2 ≤ N_A := Nat.le_floor (by exact_mod_cast hA)
  have hNA_le_NB : N_A ≤ N_B := (Nat.floor_mono hAB); have hA_pos : 0 < A := (by linarith)
  have hB_pos : 0 < B := (by linarith); let E_A : ℝ := Real.exp (-c₁ * Real.sqrt (Real.log A))
  have hA_inv : A⁻¹ ≤ K_inv * E_A := by
    have hsq : 0 ≤ (Real.sqrt (Real.log A) - c₁ / 2) ^ 2 := sq_nonneg _
    have hsqrt_sq : Real.sqrt (Real.log A) ^ 2 = Real.log A :=
      Real.sq_sqrt (Real.log_nonneg (by linarith))
    have hexp_le : -Real.log A ≤ c₁ ^ 2 / 4 + -c₁ * Real.sqrt (Real.log A) := by nlinarith
    exact (by rw [Real.exp_neg, Real.exp_log hA_pos] : A⁻¹ = Real.exp (-Real.log A)) ▸
      (Real.exp_le_exp.mpr hexp_le).trans_eq (by rw [Real.exp_add])
  have hNA_pos : (0 : ℝ) < N_A := Nat.cast_pos.mpr (by omega)
  have hsum_eq : ∑ p ∈ primesInRange A B, Real.log (p : ℝ) / (p : ℝ) = ∑ n ∈ Ioc N_A N_B,
        (Chebyshev.theta (n : ℝ) - Chebyshev.theta ((n - 1 : ℕ) : ℝ)) / (n : ℝ) := by
    have hP_sub : primesInRange A B ⊆ Ioc N_A N_B := fun p hp ↦ by
      rcases mem_primesInRange.mp hp with ⟨_, hpA, hpB⟩
      refine mem_Ioc.mpr ⟨?_, (Nat.le_floor_iff hB_pos.le).mpr hpB⟩
      by_contra hle; push Not at hle
      linarith [(Nat.cast_le.mpr hle).trans (Nat.floor_le hA_pos.le)]
    rw [← sum_subset hP_sub fun n hn hnP ↦ by
      rcases mem_Ioc.mp hn with ⟨hnA, hnB⟩
      have hn_not_prime : ¬ n.Prime := fun hp ↦ hnP <| mem_primesInRange.mpr ⟨hp, by
        have := Nat.lt_floor_add_one A; have : (N_A : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnA
        linarith, (Nat.cast_le.mpr hnB).trans (Nat.floor_le hB_pos.le)⟩
      rw [theta_nat_sub_theta_pred (by omega),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hn_not_prime), zero_div]]
    exact sum_congr rfl fun p hp ↦ by
      have hp_pr : p.Prime := (mem_primesInRange.mp hp).1
      rw [theta_nat_sub_theta_pred hp_pr.one_le, ite_eq_left_iff.mpr (fun h ↦ absurd hp_pr h)]
  have hE_c1_le : ∀ n : ℕ, N_A ≤ n → Real.exp (-c₁ * Real.sqrt (Real.log (n : ℝ))) ≤ K_c * E_A := by
    have hlog_le : Real.log A ≤ Real.log (N_A : ℝ) + 1 :=
      (Real.log_le_log hA_pos (by linarith [Nat.lt_floor_add_one A])).trans_eq
        (Real.log_mul hNA_pos.ne' two_ne_zero) |>.trans (by linarith [Real.log_two_lt_d9])
    have hsqrt_le : Real.sqrt (Real.log A) ≤ Real.sqrt (Real.log (N_A : ℝ)) + 1 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by
        have := Real.sq_sqrt (Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ N_A)))
        nlinarith [Real.sqrt_nonneg (Real.log (N_A : ℝ))]⟩
    intro n hn
    rw [show K_c * E_A = Real.exp (c₁ + -c₁ * Real.sqrt (Real.log A)) from (Real.exp_add c₁ _).symm]
    exact Real.exp_le_exp.mpr (by
      have := Real.sqrt_le_sqrt (Real.log_le_log hNA_pos (Nat.cast_le.mpr hn)); nlinarith)
  have hbd_theta : ∀ M : ℕ, N_A ≤ M →
      |(Chebyshev.theta (M : ℝ) - (M : ℝ)) / (M : ℝ)| ≤ C_pnt * K_c * E_A := fun M hM ↦ by
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hNA_ge2.trans hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
    rw [abs_div, abs_of_pos hM_pos, div_le_iff₀ hM_pos]
    have hE0 : Real.exp (-c₀ * Real.sqrt (Real.log (M : ℝ))) ≤ K_c * E_A := (Real.exp_le_exp.mpr (by
        have := Real.sqrt_nonneg (Real.log (M : ℝ)); dsimp only [c₁]; nlinarith)).trans
        (hE_c1_le M hM)
    exact (htheta _ hM2).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hE0 (by positivity : 0 ≤ C_pnt * (M : ℝ))])
  have hharm_err : |∑ n ∈ Ioc N_A N_B, (1 : ℝ) / (n : ℝ) - Real.log (B / A)| ≤ 6 * K_inv * E_A :=
    (abs_sum_Ioc_one_div_sub_log_le hA hAB).trans (by rw [div_eq_mul_inv]; nlinarith)
  have hbd_sum_ico :
      |∑ n ∈ Ico N_A N_B, (Chebyshev.theta (n : ℝ) - (n : ℝ)) * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)| ≤
        C_pnt * K_c * K_tail * E_A := by
    have hterm_bd : ∀ n ∈ Ico N_A N_B,
        |(Chebyshev.theta (n : ℝ) - (n : ℝ)) * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)| ≤
          C_pnt * K_c * E_A * (1536 / c₀ ^ 4) *
            (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := fun n hn ↦ by
      have hn_ge2 : 2 ≤ n := hNA_ge2.trans (mem_Ico.mp hn).1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn_ge2)
      have hdiff_nn : 0 ≤ (n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ :=
        sub_nonneg.mpr (inv_anti₀ hn_pos (by push_cast; linarith))
      have hmul_eq : (n : ℝ) * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) = 1 / ((n + 1 : ℕ) : ℝ) := by
        rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
        field_simp [hn_pos.ne', (by linarith : (n : ℝ) + 1 ≠ 0)]; ring
      have hsplit : Real.exp (-c₀ * Real.sqrt (Real.log (n : ℝ))) =
          Real.exp (-c₁ * Real.sqrt (Real.log (n : ℝ))) *
          Real.exp (-c₁ * Real.sqrt (Real.log (n : ℝ))) := by
        rw [← Real.exp_add]; congr 1; dsimp only [c₁]; ring
      have hE2 : Real.exp (-c₁ * Real.sqrt (Real.log (n : ℝ))) ≤
          (384 / c₀ ^ 4) / (Real.log (n : ℝ)) ^ 2 := by
        simpa [show (24 / c₁ ^ 4 : ℝ) = 384 / c₀ ^ 4 by dsimp only [c₁]; ring] using
          exp_neg_mul_sqrt_le_div_sq hc₁ hlogn_pos
      have htheta_n : |Chebyshev.theta (n : ℝ) - (n : ℝ)| ≤
          C_pnt * (n : ℝ) * (K_c * E_A) * ((384 / c₀ ^ 4) / (Real.log (n : ℝ)) ^ 2) :=
        calc |Chebyshev.theta (n : ℝ) - (n : ℝ)|
            ≤ C_pnt * (n : ℝ) * Real.exp (-c₀ * Real.sqrt (Real.log (n : ℝ))) :=
              htheta n (by exact_mod_cast hn_ge2)
          _ = C_pnt * (n : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (n : ℝ))) *
                Real.exp (-c₁ * Real.sqrt (Real.log (n : ℝ))) := by rw [hsplit]; ring
          _ ≤ _ := by have := hE_c1_le n (mem_Ico.mp hn).1; gcongr
      have hlog_tele := one_div_four_mul_sq_log_le hn_ge2; rw [abs_mul, abs_of_nonneg hdiff_nn]
      calc |Chebyshev.theta (n : ℝ) - (n : ℝ)| * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)
          ≤ C_pnt * K_c * E_A * (1536 / c₀ ^ 4) *
              (1 / (4 * ((n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2)) := by
            calc _ ≤ (C_pnt * (n : ℝ) * (K_c * E_A) * ((384 / c₀ ^ 4) / (Real.log (n : ℝ)) ^ 2)) *
                    ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) :=
                  mul_le_mul_of_nonneg_right htheta_n hdiff_nn
              _ = _ := by
                rw [show 1 / (4 * ((n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2) =
                    (1 / ((n + 1 : ℕ) : ℝ)) / (4 * (Real.log (n : ℝ)) ^ 2) by ring, ← hmul_eq]
                ring
        _ ≤ _ := by gcongr
    have htele := sum_Ico_tele (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) N_A N_B hNA_le_NB
    have hinv1 : 1 / Real.log (N_A : ℝ) ≤ 1 / Real.log 2 :=
      div_le_div_of_nonneg_left zero_le_one (Real.log_pos one_lt_two)
        (Real.log_le_log zero_lt_two (by exact_mod_cast hNA_ge2))
    have hinv2 : 0 ≤ 1 / Real.log (N_B : ℝ) :=
      div_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N_B)))
    calc |∑ n ∈ Ico N_A N_B,
            (Chebyshev.theta (n : ℝ) - (n : ℝ)) * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)|
        ≤ C_pnt * K_c * E_A * (1536 / c₀ ^ 4) *
            ∑ n ∈ Ico N_A N_B, (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]; exact (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_bd)
      _ ≤ C_pnt * K_c * E_A * (1536 / c₀ ^ 4) * (1 / Real.log 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = C_pnt * K_c * K_tail * E_A := by dsimp only [K_tail]; ring
  have hsub_eq : ∑ n ∈ Ioc N_A N_B,
      ((Chebyshev.theta (n : ℝ) - Chebyshev.theta ((n - 1 : ℕ) : ℝ)) - 1) / (n : ℝ) =
      (∑ p ∈ primesInRange A B, Real.log (p : ℝ) / (p : ℝ)) -
        ∑ n ∈ Ioc N_A N_B, (1 : ℝ) / (n : ℝ) := by
    rw [hsum_eq, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  have habel := abel_theta_sub_self_Ioc N_A N_B hNA_le_NB
  have htri : |∑ p ∈ primesInRange A B, Real.log (p : ℝ) / (p : ℝ) - Real.log (B / A)| ≤
      |(Chebyshev.theta (N_B : ℝ) - (N_B : ℝ)) / (N_B : ℝ)| +
      |(Chebyshev.theta (N_A : ℝ) - (N_A : ℝ)) / (N_A : ℝ)| +
      |∑ n ∈ Ico N_A N_B, (Chebyshev.theta (n : ℝ) - (n : ℝ)) * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)| +
      |∑ n ∈ Ioc N_A N_B, (1 : ℝ) / (n : ℝ) - Real.log (B / A)| := by
    rw [show ∑ p ∈ primesInRange A B, Real.log (p : ℝ) / (p : ℝ) - Real.log (B / A) =
        (Chebyshev.theta (N_B : ℝ) - (N_B : ℝ)) / (N_B : ℝ) -
        (Chebyshev.theta (N_A : ℝ) - (N_A : ℝ)) / (N_A : ℝ) +
        ∑ n ∈ Ico N_A N_B, (Chebyshev.theta (n : ℝ) - (n : ℝ)) * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) +
        (∑ n ∈ Ioc N_A N_B, (1 : ℝ) / (n : ℝ) - Real.log (B / A)) by linarith]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
  linarith [hbd_theta N_B hNA_le_NB, hbd_theta N_A le_rfl]

end UniformPrimeLogSum

/-! ### Monotone and Bounded-Variation Fubini Prime-Sum Approximation -/

section BoundedVariationFubini

private lemma intervalIntegrable_ite_lt (x c a b : ℝ) :
    IntervalIntegrable (fun y : ℝ ↦ if y < x then c else 0) volume a b := by
  refine IntegrableOn.intervalIntegrable (IntegrableOn.of_bound (by simp) ?_ |c| ?_)
  · exact (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const).aestronglyMeasurable
  · filter_upwards with y; split_ifs <;> simp

private lemma integral_ite_lt_eq {x M : ℝ} (hx : 0 ≤ x) (hxM : x ≤ M) :
    (∫ y in (0 : ℝ)..M, if y < x then (1 : ℝ) else 0) = x := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_ite_lt x 1 0 x) (intervalIntegrable_ite_lt x 1 x M)]
  have h1 : (∫ y in (0 : ℝ)..x, if y < x then (1 : ℝ) else 0) = x := by
    rw [intervalIntegral.integral_of_le hx]
    have hae : ∀ᵐ y ∂(volume.restrict (Set.Ioc 0 x)), (if y < x then (1 : ℝ) else 0) = (1 : ℝ) := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_iff.mpr (by simp : volume {y : ℝ | ¬ y ≠ x} = 0)] with y hyx hyIoc
      exact ite_eq_left (lt_of_le_of_ne hyIoc.2 hyx)
    rw [MeasureTheory.integral_congr_ae hae]; simp [hx]
  have h2 : (∫ y in x..M, if y < x then (1 : ℝ) else 0) = 0 := by
    rw [intervalIntegral.integral_of_le hxM]
    have hae : ∀ᵐ y ∂(volume.restrict (Set.Ioc x M)), (if y < x then (1 : ℝ) else 0) = (0 : ℝ) := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with y hyIoc; exact ite_eq_right (not_lt.mpr hyIoc.1.le)
    rw [MeasureTheory.integral_congr_ae hae]; simp
  rw [h1, h2, add_zero]

private lemma log_div_le_two_mul_exp_neg_sqrt {c₁ a : ℝ} (ha : 0 < a) {q : ℕ}
    (hqa : Real.exp a < q) :
    Real.log (q : ℝ) / (q : ℝ) ≤ 2 * Real.exp (c₁ ^ 2 / 2) * Real.exp (-c₁ * Real.sqrt a) := by
  have hq_pos : (0 : ℝ) < q := (Real.exp_pos a).trans hqa
  have hsqrt_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
  have hlog_le_sqrt : Real.log (q : ℝ) ≤ 2 * Real.sqrt (q : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos hsqrt_pos
    have h2 : Real.log (q : ℝ) = 2 * Real.log (Real.sqrt (q : ℝ)) := by
      conv_lhs => rw [← Real.sq_sqrt hq_pos.le]
      rw [Real.log_pow]; norm_num
    linarith
  have hdiv_le : Real.log (q : ℝ) / (q : ℝ) ≤ 2 * (Real.sqrt (q : ℝ))⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ hq_pos hsqrt_pos]
    nlinarith [Real.mul_self_sqrt hq_pos.le]
  have hsqrt_exp : (Real.sqrt (q : ℝ))⁻¹ = Real.exp (-Real.log (q : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hq_pos, ← Real.exp_neg]; congr 1; ring
  have hexp_le : Real.exp (-Real.log (q : ℝ) / 2) ≤
      Real.exp (c₁ ^ 2 / 2) * Real.exp (-c₁ * Real.sqrt a) := by
    have hlog_gt_a : a < Real.log (q : ℝ) := Real.log_exp a ▸ Real.log_lt_log (Real.exp_pos a) hqa
    have hsq : 0 ≤ (Real.sqrt a - c₁) ^ 2 := sq_nonneg _
    have hsqrt_sq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  rw [hsqrt_exp] at hdiv_le; linarith

private lemma abs_sum_primesInRange_monotone_zero_le
    {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hC₁ : 0 < C₁)
    (hunif : ∀ {A B : ℝ}, 2 ≤ A → A ≤ B →
      |∑ p ∈ primesInRange A B, Real.log (p : ℝ) / (p : ℝ) - Real.log (B / A)| ≤
        C₁ * Real.exp (-c₁ * Real.sqrt (Real.log A)))
    {p : ℝ → ℝ} {a b : ℝ} (ha2 : 2 ≤ Real.exp a) (hab : a ≤ b)
    (hp_mono : MonotoneOn p (Set.Icc a b)) (hp_a : p a = 0) :
    |∑ q ∈ primesInRange (Real.exp a) (Real.exp b),
        p (Real.log (q : ℝ)) * (Real.log (q : ℝ) / (q : ℝ)) - ∫ u in a..b, p u| ≤
      p b * (C₁ + 2 * Real.exp (c₁ ^ 2 / 2)) * Real.exp (-c₁ * Real.sqrt a) := by
  have ha_pos : 0 < a := Real.log_exp a ▸ Real.log_pos (by linarith)
  have hp_nn : ∀ u ∈ Set.Icc a b, 0 ≤ p u := fun u hu ↦
    hp_a ▸ hp_mono (Set.left_mem_Icc.mpr hab) hu hu.1
  have hp_le_b : ∀ u ∈ Set.Icc a b, p u ≤ p b := fun u hu ↦
    hp_mono hu (Set.right_mem_Icc.mpr hab) hu.2
  set M : ℝ := p b; have hM_nn : 0 ≤ M := hp_nn b (Set.right_mem_Icc.mpr hab)
  have hlog_mem : ∀ q ∈ primesInRange (Real.exp a) (Real.exp b),
      Real.log (q : ℝ) ∈ Set.Icc a b := fun q hq ↦ by
    rcases mem_primesInRange.mp hq with ⟨hq_pr, hqa, hqb⟩
    exact ⟨(Real.log_exp a ▸ Real.log_lt_log (Real.exp_pos a) hqa).le,
      Real.log_exp b ▸ Real.log_le_log (Nat.cast_pos.mpr hq_pr.pos) hqb⟩
  rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
  · have hp0 : ∀ u ∈ Set.Icc a b, p u = 0 := fun u hu ↦
      le_antisymm (hM0 ▸ hp_le_b u hu) (hp_nn u hu)
    rw [Finset.sum_eq_zero (fun q hq ↦ by rw [hp0 _ (hlog_mem q hq), zero_mul]),
      intervalIntegral.integral_congr (fun u hu ↦ hp0 u (Set.uIcc_of_le hab ▸ hu)),
      intervalIntegral.integral_zero, sub_zero, abs_zero, ← hM0, zero_mul, zero_mul]
  · let p_ext : ℝ → ℝ := fun u ↦ p (Set.projIcc a b hab u)
    have hp_ext_mono : Monotone p_ext := fun _ _ huv ↦
      hp_mono (Subtype.coe_prop _) (Subtype.coe_prop _) (Set.monotone_projIcc hab huv)
    have hp_ext_eq : Set.EqOn p_ext p (Set.Icc a b) := fun u hu ↦ by
      simp [p_ext, Set.projIcc_of_mem hab hu]
    let F : ℝ → ℝ → ℝ := fun u y ↦ if y < p_ext u then (1 : ℝ) else 0
    have hF_meas : Measurable F.uncurry :=
      Measurable.ite (measurableSet_lt measurable_snd (hp_ext_mono.measurable.comp measurable_fst))
        measurable_const measurable_const
    have hF_int : IntegrableOn F.uncurry (Set.uIoc a b ×ˢ Set.uIoc 0 M) volume :=
      IntegrableOn.of_bound
        (by
          rw [Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_lt_top (by simp) (by simp))
        hF_meas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun z ↦ by
          dsimp only [Function.uncurry, F]; split_ifs <;> norm_num)
    have hint_eq_swap : (∫ u in a..b, p u) = ∫ y in (0 : ℝ)..M, ∫ u in a..b, F u y := by
      rw [← MeasureTheory.intervalIntegral_intervalIntegral_swap hF_int]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le hab] at hu; dsimp only [F]; rw [hp_ext_eq hu]
      exact (integral_ite_lt_eq (hp_nn u hu) (hp_le_b u hu)).symm
    let P : Finset ℕ := primesInRange (Real.exp a) (Real.exp b)
    let w : ℕ → ℝ := fun q ↦ Real.log (q : ℝ) / (q : ℝ)
    have hsum_eq_int : ∑ q ∈ P, p (Real.log (q : ℝ)) * w q =
        ∫ y in (0 : ℝ)..M, ∑ q ∈ P, (if y < p (Real.log (q : ℝ)) then w q else 0) := by
      rw [intervalIntegral.integral_finsetSum (fun _ _ ↦ intervalIntegrable_ite_lt _ _ 0 M)]
      refine Finset.sum_congr rfl fun q hq ↦ ?_; have hmem := hlog_mem q hq
      rw [show (fun y : ℝ ↦ if y < p (Real.log (q : ℝ)) then w q else 0) =
          fun y : ℝ ↦ (if y < p (Real.log (q : ℝ)) then (1 : ℝ) else 0) * w q by
        ext y; split_ifs <;> ring, intervalIntegral.integral_mul_const,
        integral_ite_lt_eq (hp_nn _ hmem) (hp_le_b _ hmem)]
    have hint1 : IntervalIntegrable
        (fun y : ℝ ↦ ∑ q ∈ P, (if y < p (Real.log (q : ℝ)) then w q else 0)) volume 0 M := by
      have hfun : (∑ q ∈ P, fun y : ℝ ↦ if y < p (Real.log (q : ℝ)) then w q else 0) =
          fun y : ℝ ↦ ∑ q ∈ P, if y < p (Real.log (q : ℝ)) then w q else 0 := by
        ext y; exact Finset.sum_apply y P _
      rw [← hfun]; exact IntervalIntegrable.sum P (fun _ _ ↦ intervalIntegrable_ite_lt _ _ 0 M)
    have hint2 : IntervalIntegrable (fun y : ℝ ↦ ∫ u in a..b, F u y) volume 0 M := by
      have hprod_int : Integrable F.uncurry
          ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc 0 M))) := by
        rw [Measure.prod_restrict, ← Set.uIoc_of_le hab, ← Set.uIoc_of_le hM_pos.le]; exact hF_int
      rw [show (fun y : ℝ ↦ ∫ u in a..b, F u y) = fun y : ℝ ↦ ∫ u in Set.Ioc a b, F.uncurry (u, y)
        by ext y; rw [intervalIntegral.integral_of_le hab]; rfl]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hM_pos.le).mpr
        hprod_int.integral_prod_right
    have hy_bd : ∀ y ∈ Set.Ioo 0 M,
        |(∑ q ∈ P, (if y < p (Real.log (q : ℝ)) then w q else 0)) - ∫ u in a..b, F u y| ≤
          (C₁ + 2 * Real.exp (c₁ ^ 2 / 2)) * Real.exp (-c₁ * Real.sqrt a) := by
      intro y hy; let S_y : Set ℝ := ({ u ∈ Set.Icc a b | y < p u })
      have hb_Sy : b ∈ S_y := ⟨Set.right_mem_Icc.mpr hab, hy.2⟩
      have hbdd_Sy : BddBelow S_y := ⟨a, fun u hu ↦ hu.1.1⟩; set u_y : ℝ := sInf S_y
      have ha_uy : a ≤ u_y := le_csInf ⟨b, hb_Sy⟩ fun u hu ↦ hu.1.1
      have huy_b : u_y ≤ b := csInf_le hbdd_Sy hb_Sy
      have hIoc_sub : Set.Ioc u_y b ⊆ S_y := fun u hu ↦ by
        rcases (csInf_lt_iff hbdd_Sy ⟨b, hb_Sy⟩).mp hu.1 with ⟨v, hv, hvu⟩
        exact ⟨⟨ha_uy.trans hu.1.le, hu.2⟩,
          hv.2.trans_le (hp_mono hv.1 ⟨ha_uy.trans hu.1.le, hu.2⟩ hvu.le)⟩
      have hSy_sub : S_y ⊆ insert u_y (Set.Ioc u_y b) := fun u hu ↦ by
        rcases eq_or_lt_of_le (csInf_le hbdd_Sy hu) with h | h
        · exact Or.inl h.symm
        · exact Or.inr ⟨h, hu.1.2⟩
      have hint_u_eq : (∫ u in a..b, F u y) = b - u_y := by
        rw [intervalIntegral.integral_of_le hab]
        have hae_u : ∀ᵐ u ∂(volume.restrict (Set.Ioc a b)),
            F u y = Set.indicator (Set.Ioc u_y b) (fun _ ↦ (1 : ℝ)) u := by
          rw [ae_restrict_iff' measurableSet_Ioc]
          filter_upwards [ae_iff.mpr (by simp : volume {u : ℝ | ¬ u ≠ u_y} = 0)] with
            u hu_ne hu_Ioc
          have hu_Icc : u ∈ Set.Icc a b := ⟨hu_Ioc.1.le, hu_Ioc.2⟩
          dsimp only [F]; rw [hp_ext_eq hu_Icc]
          by_cases hu_mem : u ∈ Set.Ioc u_y b
          · rw [Set.indicator_of_mem hu_mem, ite_eq_left (hIoc_sub hu_mem).2]
          · rw [Set.indicator_of_notMem hu_mem, ite_eq_right fun hlt ↦ by
              rcases hSy_sub ⟨hu_Icc, hlt⟩ with rfl | hmem <;> contradiction]
        rw [MeasureTheory.integral_congr_ae hae_u,
          MeasureTheory.integral_indicator measurableSet_Ioc,
          MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
          Measure.restrict_apply measurableSet_Ioc,
          Set.inter_eq_self_of_subset_left (Set.Ioc_subset_Ioc_left ha_uy),
          Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr huy_b)]
      let P_y : Finset ℕ := P.filter (fun q ↦ y < p (Real.log (q : ℝ)))
      let Q_y : Finset ℕ := primesInRange (Real.exp u_y) (Real.exp b)
      have hQP : Q_y ⊆ P_y := fun q hq ↦ by
        rcases mem_primesInRange.mp hq with ⟨hq_pr, hquy, hqb⟩
        exact mem_filter.mpr
          ⟨mem_primesInRange.mpr ⟨hq_pr, (Real.exp_le_exp.mpr ha_uy).trans_lt hquy, hqb⟩,
            (hIoc_sub ⟨Real.log_exp u_y ▸ Real.log_lt_log (Real.exp_pos u_y) hquy,
              Real.log_exp b ▸ Real.log_le_log (Nat.cast_pos.mpr hq_pr.pos) hqb⟩).2⟩
      have hsum_filter : (∑ q ∈ P, (if y < p (Real.log (q : ℝ)) then w q else 0)) =
            (∑ q ∈ Q_y, w q) + ∑ q ∈ P_y \ Q_y, w q := by
        rw [← Finset.sum_filter]
        change ∑ q ∈ P_y, w q = (∑ q ∈ Q_y, w q) + ∑ q ∈ P_y \ Q_y, w q
        rw [← Finset.sum_sdiff hQP, add_comm]
      have hQ_err : |∑ q ∈ Q_y, w q - (b - u_y)| ≤ C₁ * Real.exp (-c₁ * Real.sqrt a) := by
        have h1 := hunif (ha2.trans (Real.exp_le_exp.mpr ha_uy)) (Real.exp_le_exp.mpr huy_b)
        rw [Real.log_div (Real.exp_pos b).ne' (Real.exp_pos u_y).ne'] at h1
        simp only [Real.log_exp] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by have := Real.sqrt_le_sqrt ha_uy; nlinarith)) hC₁.le)
      have hdiff_sub : ∀ q ∈ P_y \ Q_y, (q : ℝ) = Real.exp u_y := fun q hq ↦ by
        rcases mem_sdiff.mp hq with ⟨hqPy, hnqQy⟩
        rcases mem_filter.mp hqPy with ⟨hqP, hq_lt⟩
        rcases mem_primesInRange.mp hqP with ⟨hq_pr, _, hqb⟩
        have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pr.pos
        rcases hSy_sub ⟨hlog_mem q hqP, hq_lt⟩ with hlog_eq | hlog_Ioc
        · rw [← Real.exp_log hq_pos, hlog_eq]
        · exact absurd (mem_primesInRange.mpr ⟨hq_pr,
            by rw [← Real.exp_log hq_pos]; exact Real.exp_lt_exp.mpr hlog_Ioc.1, hqb⟩) hnqQy
      have hcard_le1 : (P_y \ Q_y).card ≤ 1 := Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ ↦
        Nat.cast_injective ((hdiff_sub q₁ hq₁).trans (hdiff_sub q₂ hq₂).symm)
      have hdiff_bd : |∑ q ∈ P_y \ Q_y, w q| ≤
          2 * Real.exp (c₁ ^ 2 / 2) * Real.exp (-c₁ * Real.sqrt a) :=
        calc |∑ q ∈ P_y \ Q_y, w q|
            ≤ ∑ _ ∈ P_y \ Q_y, 2 * Real.exp (c₁ ^ 2 / 2) * Real.exp (-c₁ * Real.sqrt a) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq ↦ by
                rcases mem_primesInRange.mp (mem_filter.mp (mem_sdiff.mp hq).1).1 with ⟨_, hqa, _⟩
                have hq2 : 2 < (q : ℝ) := lt_of_le_of_lt ha2 hqa
                rw [abs_of_nonneg (div_nonneg (Real.log_nonneg (by linarith))
                  (by linarith))]
                exact log_div_le_two_mul_exp_neg_sqrt ha_pos hqa)
          _ ≤ 1 * (2 * Real.exp (c₁ ^ 2 / 2) * Real.exp (-c₁ * Real.sqrt a)) := by
              rw [Finset.sum_const, nsmul_eq_mul]; gcongr; exact_mod_cast hcard_le1
          _ = _ := one_mul _
      rw [hsum_filter, hint_u_eq, show ((∑ q ∈ Q_y, w q) + ∑ q ∈ P_y \ Q_y, w q) - (b - u_y) =
          (∑ q ∈ Q_y, w q - (b - u_y)) + ∑ q ∈ P_y \ Q_y, w q by ring]
      exact ((abs_add_le _ _).trans (add_le_add hQ_err hdiff_bd)).trans_eq (by ring)
    rw [hsum_eq_int, hint_eq_swap, ← intervalIntegral.integral_sub hint1 hint2]
    have hae_y : ∀ᵐ y ∂(volume.restrict (Set.Ioc 0 M)),
        |(∑ q ∈ P, (if y < p (Real.log (q : ℝ)) then w q else 0)) - ∫ u in a..b, F u y| ≤
          (C₁ + 2 * Real.exp (c₁ ^ 2 / 2)) * Real.exp (-c₁ * Real.sqrt a) := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_iff.mpr (by simp : volume {y : ℝ | ¬ y ≠ M} = 0)] with y hyM hyIoc
      exact hy_bd y ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hyM⟩
    calc |∫ y in (0 : ℝ)..M,
            ((∑ q ∈ P, (if y < p (Real.log (q : ℝ)) then w q else 0)) - ∫ u in a..b, F u y)|
        ≤ ∫ y in Set.Ioc 0 M,
            |(∑ q ∈ P, (if y < p (Real.log (q : ℝ)) then w q else 0)) - ∫ u in a..b, F u y| := by
          rw [← intervalIntegral.integral_of_le hM_pos.le]
          exact intervalIntegral.abs_integral_le_integral_abs hM_pos.le
      _ ≤ ∫ _ in Set.Ioc 0 M, (C₁ + 2 * Real.exp (c₁ ^ 2 / 2)) * Real.exp (-c₁ * Real.sqrt a) :=
          MeasureTheory.integral_mono_ae
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hM_pos.le).mp (hint1.sub hint2).abs)
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hM_pos.le).mp intervalIntegrable_const)
            hae_y
      _ = M * (C₁ + 2 * Real.exp (c₁ ^ 2 / 2)) * Real.exp (-c₁ * Real.sqrt a) := by
          simp [hM_pos.le, mul_assoc]

/-- Jordan-Fubini prime-sum approximation for bounded variation functions: there exist constants
`c₁, C_fub > 0` such that for any `g : ℝ → ℝ` with `BoundedVariationOn g (Set.Icc a b)` and
`2 ≤ exp a` with `a ≤ b`,
`|(∑ p ∈ primesInRange (exp a) (exp b), g (log p) * (log p / p)) - ∫ u in a..b, g u| ≤
  C_fub * (|g a| + (eVariationOn g (Set.Icc a b)).toReal) * exp (-c₁ * sqrt a)`. -/
theorem exists_abs_sum_primesInRange_bv_log_div_sub_integral_le :
    ∃ c₁ C_fub : ℝ, 0 < c₁ ∧ 0 < C_fub ∧ ∀ {g : ℝ → ℝ} {a b : ℝ}, 2 ≤ Real.exp a → a ≤ b →
        BoundedVariationOn g (Set.Icc a b) →
        |∑ p ∈ primesInRange (Real.exp a) (Real.exp b),
            g (Real.log (p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ)) - ∫ u in a..b, g u| ≤
          C_fub * (|g a| + (eVariationOn g (Set.Icc a b)).toReal) *
            Real.exp (-c₁ * Real.sqrt a) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hunif⟩ := exists_abs_sum_primesInRange_log_div_sub_log_unif_le
  let C_fub : ℝ := C₁ + 2 * Real.exp (c₁ ^ 2 / 2)
  refine ⟨c₁, C_fub, hc₁, by positivity, fun {g} {a b} ha2 hab hbv ↦ ?_⟩
  obtain ⟨p, q, hp_mono, hq_mono, hg_eq, hvar⟩ :=
    hbv.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn'
  let p₁ : ℝ → ℝ := fun u ↦ p u - p a; let q₁ : ℝ → ℝ := fun u ↦ q u - q a
  have hp₁_mono : MonotoneOn p₁ (Set.Icc a b) := fun _ hu _ hv huv ↦
    sub_le_sub_right (hp_mono hu hv huv) (p a)
  have hq₁_mono : MonotoneOn q₁ (Set.Icc a b) := fun _ hu _ hv huv ↦
    sub_le_sub_right (hq_mono hu hv huv) (q a)
  have hg_split : ∀ u : ℝ, g u = p₁ u - q₁ u + g a := fun u ↦ by
    have hgu : g u = p u - q u := congrFun hg_eq u; have hga : g a = p a - q a := congrFun hg_eq a
    dsimp only [p₁, q₁]; linarith
  have hmono_int : ∀ {r : ℝ → ℝ}, MonotoneOn r (Set.Icc a b) → r a = 0 →
      IntervalIntegrable r volume a b := fun {r} hr hra ↦
    (hr.boundedVariationOn fun u hu ↦ by
      rw [abs_of_nonneg (hra ▸ hr (Set.left_mem_Icc.mpr hab) hu hu.1)]
      exact hr hu (Set.right_mem_Icc.mpr hab) hu.2).intervalIntegrable (by rw [Set.uIcc_of_le hab])
  have hp₁_int := hmono_int hp₁_mono (sub_self (p a))
  have hq₁_int := hmono_int hq₁_mono (sub_self (q a))
  have hint_split : (∫ u in a..b, g u) =
      (∫ u in a..b, p₁ u) - (∫ u in a..b, q₁ u) + g a * (b - a) := by
    rw [intervalIntegral.integral_congr (fun u _ ↦ hg_split u),
      intervalIntegral.integral_add (hp₁_int.sub hq₁_int) intervalIntegrable_const,
      intervalIntegral.integral_sub hp₁_int hq₁_int, intervalIntegral.integral_const,
      smul_eq_mul, mul_comm (b - a) (g a)]
  let P : Finset ℕ := primesInRange (Real.exp a) (Real.exp b)
  let w : ℕ → ℝ := fun r ↦ Real.log (r : ℝ) / (r : ℝ)
  have hsum_split : ∑ r ∈ P, g (Real.log (r : ℝ)) * w r = (∑ r ∈ P, p₁ (Real.log (r : ℝ)) * w r) -
      (∑ r ∈ P, q₁ (Real.log (r : ℝ)) * w r) + g a * (∑ r ∈ P, w r) := by
    rw [Finset.sum_congr rfl (fun (r : ℕ) _ ↦ show g (Real.log (r : ℝ)) * w r =
        p₁ (Real.log (r : ℝ)) * w r - q₁ (Real.log (r : ℝ)) * w r + g a * w r by
        rw [hg_split (Real.log (r : ℝ))]; ring),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hp₁_err :=
    abs_sum_primesInRange_monotone_zero_le hc₁ hC₁ hunif ha2 hab hp₁_mono (sub_self (p a))
  have hq₁_err :=
    abs_sum_primesInRange_monotone_zero_le hc₁ hC₁ hunif ha2 hab hq₁_mono (sub_self (q a))
  have hconst_err : |g a * (∑ r ∈ P, w r - (b - a))| ≤
      |g a| * C_fub * Real.exp (-c₁ * Real.sqrt a) := by
    have h1 := hunif ha2 (Real.exp_le_exp.mpr hab)
    rw [Real.log_div (Real.exp_pos b).ne' (Real.exp_pos a).ne'] at h1
    simp only [Real.log_exp] at h1
    have hC : C₁ ≤ C_fub := by dsimp only [C_fub]; linarith [Real.exp_pos (c₁ ^ 2 / 2)]
    rw [abs_mul]
    calc |g a| * |∑ r ∈ P, w r - (b - a)| ≤ |g a| * (C₁ * Real.exp (-c₁ * Real.sqrt a)) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = (|g a| * C₁) * Real.exp (-c₁ * Real.sqrt a) := by ring
      _ ≤ (|g a| * C_fub) * Real.exp (-c₁ * Real.sqrt a) := by gcongr
  have hpq_var : p₁ b + q₁ b = (eVariationOn g (Set.Icc a b)).toReal := by
    have hv := hvar a (Set.left_mem_Icc.mpr hab) b (Set.right_mem_Icc.mpr hab)
    rw [variationOnFromTo.eq_of_le _ _ hab, Set.inter_self] at hv; dsimp only [p₁, q₁]; linarith
  rw [show ∑ r ∈ P, g (Real.log (r : ℝ)) * w r - ∫ u in a..b, g u =
      ((∑ r ∈ P, p₁ (Real.log (r : ℝ)) * w r - ∫ u in a..b, p₁ u) -
       (∑ r ∈ P, q₁ (Real.log (r : ℝ)) * w r - ∫ u in a..b, q₁ u)) +
      g a * (∑ r ∈ P, w r - (b - a)) by rw [hsum_split, hint_split]; ring]
  calc |((∑ r ∈ P, p₁ (Real.log (r : ℝ)) * w r - ∫ u in a..b, p₁ u) -
          (∑ r ∈ P, q₁ (Real.log (r : ℝ)) * w r - ∫ u in a..b, q₁ u)) +
          g a * (∑ r ∈ P, w r - (b - a))|
      ≤ |∑ r ∈ P, p₁ (Real.log (r : ℝ)) * w r - ∫ u in a..b, p₁ u| +
          |∑ r ∈ P, q₁ (Real.log (r : ℝ)) * w r - ∫ u in a..b, q₁ u| +
          |g a * (∑ r ∈ P, w r - (b - a))| :=
        (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ C_fub * (|g a| + (eVariationOn g (Set.Icc a b)).toReal) * Real.exp (-c₁ * Real.sqrt a) := by
        rw [← hpq_var]; linarith

/-- Supremum-norm variant of `exists_abs_sum_primesInRange_bv_log_div_sub_integral_le` on
`Set.Icc a b`. -/
theorem exists_abs_sum_primesInRange_bv_log_div_sub_integral_sup_le :
    ∃ c₁ C_fub : ℝ, 0 < c₁ ∧ 0 < C_fub ∧ ∀ {g : ℝ → ℝ} {a b : ℝ}, 2 ≤ Real.exp a → a ≤ b →
        BoundedVariationOn g (Set.Icc a b) →
        |∑ p ∈ primesInRange (Real.exp a) (Real.exp b),
            g (Real.log (p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ)) - ∫ u in a..b, g u| ≤
          C_fub * (sSup ((fun u ↦ |g u|) '' Set.Icc a b) +
            (eVariationOn g (Set.Icc a b)).toReal) * Real.exp (-c₁ * Real.sqrt a) := by
  obtain ⟨c₁, C_fub, hc₁, hC_fub, hbv_est⟩ :=
    exists_abs_sum_primesInRange_bv_log_div_sub_integral_le
  refine ⟨c₁, C_fub, hc₁, hC_fub, fun {g} {a b} ha2 hab hbv ↦ ?_⟩
  have hbdd : BddAbove ((fun u ↦ |g u|) '' Set.Icc a b) := by
    refine ⟨|g a| + (eVariationOn g (Set.Icc a b)).toReal, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hdist : |g u - g a| ≤ (eVariationOn g (Set.Icc a b)).toReal := by
      simpa [Real.dist_eq] using hbv.dist_le hu (Set.left_mem_Icc.mpr hab)
    have htri : |g u| ≤ |g a| + |g u - g a| := by
      simpa [sub_add_cancel] using abs_add_le (g a) (g u - g a)
    linarith
  exact (hbv_est ha2 hab hbv).trans
    (by gcongr; exact le_csSup hbdd ⟨a, Set.left_mem_Icc.mpr hab, rfl⟩)

end BoundedVariationFubini

/-! ### Hall–Tenenbaum Periodic Bounded-Variation Prime-Phase Averaging -/

section PeriodicBoundedVariationAveraging

private lemma abs_le_eVariationOn_of_periodic_zero_mean {ψ : ℝ → ℝ}
    (hper : Function.Periodic ψ (2 * Real.pi))
    (hbv : BoundedVariationOn ψ (Set.Icc 0 (2 * Real.pi)))
    (hmean : (∫ u in (0 : ℝ)..(2 * Real.pi), ψ u) = 0) (u : ℝ) :
    |ψ u| ≤ (eVariationOn ψ (Set.Icc 0 (2 * Real.pi))).toReal := by
  obtain ⟨x, hx_mem, hux⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos u
  have hint : IntervalIntegrable ψ volume 0 (2 * Real.pi) :=
    hbv.intervalIntegrable (by rw [Set.uIcc_of_le Real.two_pi_pos.le])
  have habs_le : 2 * Real.pi * |ψ x| ≤
      2 * Real.pi * (eVariationOn ψ (Set.Icc 0 (2 * Real.pi))).toReal := by
    have hmono := (intervalIntegral.abs_integral_le_integral_abs Real.two_pi_pos.le).trans
      (intervalIntegral.integral_mono_on Real.two_pi_pos.le
        (intervalIntegrable_const.sub hint).abs intervalIntegrable_const
        fun y hy ↦ by simpa [Real.dist_eq] using hbv.dist_le ⟨hx_mem.1, hx_mem.2.le⟩ hy)
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint,
      intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul,
      sub_zero, hmean, sub_zero, abs_mul, abs_of_pos Real.two_pi_pos] at hmono
    exact hmono
  rw [hux]; exact le_of_mul_le_mul_left habs_le Real.two_pi_pos

private lemma eVariationOn_add_const_Icc (ψ : ℝ → ℝ) (a b s : ℝ) :
    eVariationOn (fun y ↦ ψ (y + s)) (Set.Icc a b) = eVariationOn ψ (Set.Icc (a + s) (b + s)) := by
  rw [← Set.image_add_const_Icc s a b]
  exact eVariationOn.comp_eq_of_monotoneOn ψ (fun y : ℝ ↦ y + s)
    ((monotone_id.add_const s).monotoneOn (Set.Icc a b))

private lemma eVariationOn_Icc_le_two_mul_of_periodic {ψ : ℝ → ℝ}
    (hper : Function.Periodic ψ (2 * Real.pi)) {c d : ℝ} (hlen : d - c ≤ 2 * Real.pi) :
    eVariationOn ψ (Set.Icc c d) ≤ 2 * eVariationOn ψ (Set.Icc 0 (2 * Real.pi)) := by
  set m : ℤ := ⌊c / (2 * Real.pi)⌋
  let c' : ℝ := c - (m : ℝ) * (2 * Real.pi); let d' : ℝ := d - (m : ℝ) * (2 * Real.pi)
  have hc'_nn : 0 ≤ c' := by
    have := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (c / (2 * Real.pi)))
    dsimp only [c']; linarith
  have hc'_lt : c' < 2 * Real.pi := by
    have := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (c / (2 * Real.pi)))
    dsimp only [c']; linarith
  have hshift_eq : eVariationOn ψ (Set.Icc c d) = eVariationOn ψ (Set.Icc c' d') := by
    have h2 : Set.Icc (c' + (m : ℝ) * (2 * Real.pi)) (d' + (m : ℝ) * (2 * Real.pi)) =
        Set.Icc c d := by congr 1 <;> dsimp only [c', d'] <;> ring
    have h3 : eVariationOn (fun y ↦ ψ (y + (m : ℝ) * (2 * Real.pi))) (Set.Icc c' d') =
        eVariationOn ψ (Set.Icc c' d') :=
      eVariationOn.congr fun y _ ↦ by rw [← zsmul_eq_mul]; exact hper.zsmul m y
    rw [← h2, ← eVariationOn_add_const_Icc ψ c' d' ((m : ℝ) * (2 * Real.pi)), h3]
  rw [hshift_eq]
  rcases le_or_gt d' (2 * Real.pi) with hd'2 | hd'2
  · have hmono : eVariationOn ψ (Set.Icc c' d') ≤ eVariationOn ψ (Set.Icc 0 (2 * Real.pi)) :=
      eVariationOn.mono ψ fun y hy ↦ ⟨hc'_nn.trans hy.1, hy.2.trans hd'2⟩
    exact hmono.trans ((one_mul _).symm.trans_le (by gcongr; norm_num))
  · have hadd := eVariationOn.Icc_add_Icc (s := Set.univ) ψ hc'_lt.le hd'2.le (Set.mem_univ _)
    simp only [Set.univ_inter] at hadd; rw [← hadd]
    have h1 : eVariationOn ψ (Set.Icc c' (2 * Real.pi)) ≤
        eVariationOn ψ (Set.Icc 0 (2 * Real.pi)) :=
      eVariationOn.mono ψ fun y hy ↦ ⟨hc'_nn.trans hy.1, hy.2⟩
    have h2 : eVariationOn ψ (Set.Icc (2 * Real.pi) d') ≤
        eVariationOn ψ (Set.Icc 0 (2 * Real.pi)) := by
      have hb : Set.Icc (0 + 2 * Real.pi) (d' - 2 * Real.pi + 2 * Real.pi) =
          Set.Icc (2 * Real.pi) d' := by congr 1 <;> ring
      rw [← hb, ← eVariationOn_add_const_Icc ψ 0 (d' - 2 * Real.pi) (2 * Real.pi),
        eVariationOn.congr fun y _ ↦ hper y]
      exact eVariationOn.mono ψ fun y hy ↦
        ⟨hy.1, hy.2.trans (by dsimp only [c', d'] at *; linarith)⟩
    exact (add_le_add h1 h2).trans_eq (two_mul _).symm

private lemma eVariationOn_comp_mul_le_of_periodic {ψ : ℝ → ℝ}
    (hper : Function.Periodic ψ (2 * Real.pi)) {t a b : ℝ} (ht : t ≠ 0)
    (hlen : b - a ≤ 2 * Real.pi / |t|) :
    eVariationOn (fun u ↦ ψ (t * u)) (Set.Icc a b) ≤
      2 * eVariationOn ψ (Set.Icc 0 (2 * Real.pi)) := by
  rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
  · have hlen' : t * a - t * b ≤ 2 * Real.pi := by
      have h1 := mul_le_mul_of_nonneg_left (abs_of_neg ht_neg ▸ hlen) (by linarith : 0 ≤ -t)
      rw [mul_div_cancel₀ _ (by linarith)] at h1; linarith
    have hcomp : eVariationOn (fun u ↦ ψ (t * u)) (Set.Icc a b) ≤
        eVariationOn ψ (Set.Icc (t * b) (t * a)) :=
      eVariationOn.comp_le_of_antitoneOn ψ (fun u : ℝ ↦ t * u)
        (fun _ _ _ _ huv ↦ mul_le_mul_of_nonpos_left huv ht_neg.le)
        (fun _ hu ↦ ⟨mul_le_mul_of_nonpos_left hu.2 ht_neg.le,
          mul_le_mul_of_nonpos_left hu.1 ht_neg.le⟩)
    exact hcomp.trans (eVariationOn_Icc_le_two_mul_of_periodic hper hlen')
  · have hlen' : t * b - t * a ≤ 2 * Real.pi := by
      have h1 := mul_le_mul_of_nonneg_left (abs_of_pos ht_pos ▸ hlen) ht_pos.le
      rw [mul_div_cancel₀ _ ht_pos.ne'] at h1; linarith
    have hcomp : eVariationOn (fun u ↦ ψ (t * u)) (Set.Icc a b) ≤
        eVariationOn ψ (Set.Icc (t * a) (t * b)) :=
      eVariationOn.comp_le_of_monotoneOn ψ (fun u : ℝ ↦ t * u)
        (fun _ _ _ _ huv ↦ mul_le_mul_of_nonneg_left huv ht_pos.le)
        (fun _ hu ↦ ⟨mul_le_mul_of_nonneg_left hu.1 ht_pos.le,
          mul_le_mul_of_nonneg_left hu.2 ht_pos.le⟩)
    exact hcomp.trans (eVariationOn_Icc_le_two_mul_of_periodic hper hlen')

private lemma boundedVariationOn_comp_mul_of_periodic {ψ : ℝ → ℝ}
    (hper : Function.Periodic ψ (2 * Real.pi))
    (hbv : BoundedVariationOn ψ (Set.Icc 0 (2 * Real.pi)))
    {t a b : ℝ} (ht : t ≠ 0) (hlen : b - a ≤ 2 * Real.pi / |t|) :
    BoundedVariationOn (fun u ↦ ψ (t * u)) (Set.Icc a b) :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hbv)
    (eVariationOn_comp_mul_le_of_periodic hper ht hlen)

private lemma integral_comp_mul_period_eq_zero {ψ : ℝ → ℝ}
    (hper : Function.Periodic ψ (2 * Real.pi))
    (hmean : (∫ u in (0 : ℝ)..(2 * Real.pi), ψ u) = 0)
    {t : ℝ} (ht : t ≠ 0) (v : ℝ) :
    (∫ u in v..(v + 2 * Real.pi / |t|), ψ (t * u)) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left ψ ht, smul_eq_mul]
  rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
  · rw [show t * (v + 2 * Real.pi / |t|) = t * v + -(2 * Real.pi) by
        rw [abs_of_neg ht_neg]; field_simp [ht_neg.ne'],
      hper.neg.intervalIntegral_add_eq (t * v) 0, zero_add, intervalIntegral.integral_symm,
      show (∫ x in (-(2 * Real.pi))..0, ψ x) = ∫ x in (0 : ℝ)..(2 * Real.pi), ψ x by
        simpa using hper.intervalIntegral_add_eq (-(2 * Real.pi)) 0, hmean, neg_zero, mul_zero]
  · rw [show t * (v + 2 * Real.pi / |t|) = t * v + 2 * Real.pi by
        rw [abs_of_pos ht_pos]; field_simp [ht_pos.ne'],
      hper.intervalIntegral_add_eq (t * v) 0, zero_add, hmean, mul_zero]

private lemma abs_inv_sub_inv_le {a u L : ℝ} (ha : 0 < a) (hau : a ≤ u) (huL : u - a ≤ L) :
    |u⁻¹ - a⁻¹| ≤ L / a ^ 2 := by
  have hu_pos : 0 < u := ha.trans_le hau; have hL_nn : 0 ≤ L := le_trans (sub_nonneg.mpr hau) huL
  rw [abs_of_nonpos (sub_nonpos.mpr (inv_anti₀ ha hau)), neg_sub,
    show a⁻¹ - u⁻¹ = (u - a) / (u * a) by field_simp [hu_pos.ne', ha.ne']]
  exact (div_le_div₀ hL_nn huL (mul_pos ha ha)
    (mul_le_mul_of_nonneg_right hau ha.le)).trans_eq (by ring)

private lemma abs_integral_comp_mul_div_sub_inv_mul_le {ψ : ℝ → ℝ}
    (hper : Function.Periodic ψ (2 * Real.pi))
    (hbv : BoundedVariationOn ψ (Set.Icc 0 (2 * Real.pi)))
    (hmean : (∫ u in (0 : ℝ)..(2 * Real.pi), ψ u) = 0)
    {t a b : ℝ} (ht : t ≠ 0) (ha : 0 < a) (hab : a ≤ b) (hlen : b - a ≤ 2 * Real.pi / |t|) :
    |(∫ u in a..b, ψ (t * u) / u) - a⁻¹ * ∫ u in a..b, ψ (t * u)| ≤
      (eVariationOn ψ (Set.Icc 0 (2 * Real.pi))).toReal * ((2 * Real.pi / |t|) / a) ^ 2 := by
  set L : ℝ := 2 * Real.pi / |t|; set V : ℝ := (eVariationOn ψ (Set.Icc 0 (2 * Real.pi))).toReal
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  have hint_comp : IntervalIntegrable (fun u ↦ ψ (t * u)) volume a b :=
    (boundedVariationOn_comp_mul_of_periodic hper hbv ht hlen).intervalIntegrable
      (by rw [Set.uIcc_of_le hab])
  have hint_div : IntervalIntegrable (fun u ↦ ψ (t * u) / u) volume a b := by
    simpa only [div_eq_mul_inv] using hint_comp.mul_continuousOn
      (continuousOn_inv₀.mono fun u hu ↦ by
        rw [Set.uIcc_of_le hab] at hu; exact (ha.trans_le hu.1).ne')
  have hint_a : IntervalIntegrable (fun u ↦ ψ (t * u) / a) volume a b := by
    simpa only [div_eq_mul_inv] using hint_comp.mul_const a⁻¹
  rw [show a⁻¹ * ∫ u in a..b, ψ (t * u) = ∫ u in a..b, ψ (t * u) / a by
      simp_rw [div_eq_mul_inv, mul_comm _ a⁻¹]
      exact (intervalIntegral.integral_const_mul a⁻¹ _).symm,
    ← intervalIntegral.integral_sub hint_div hint_a]
  have hpt : ∀ u ∈ Set.Icc a b, |ψ (t * u) / u - ψ (t * u) / a| ≤ V * (L / a ^ 2) := fun u hu ↦ by
    rw [show ψ (t * u) / u - ψ (t * u) / a = ψ (t * u) * (u⁻¹ - a⁻¹) by ring, abs_mul]
    exact mul_le_mul (abs_le_eVariationOn_of_periodic_zero_mean hper hbv hmean _)
      (abs_inv_sub_inv_le ha hu.1 (by linarith [hu.2])) (abs_nonneg _) hV_nn
  have hmono := (intervalIntegral.abs_integral_le_integral_abs hab).trans
    (intervalIntegral.integral_mono_on hab (hint_div.sub hint_a).abs intervalIntegrable_const hpt)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  calc |∫ u in a..b, (ψ (t * u) / u - ψ (t * u) / a)| ≤ (b - a) * (V * (L / a ^ 2)) := hmono
    _ ≤ L * (V * (L / a ^ 2)) := by gcongr
    _ = V * (L / a) ^ 2 := by ring

private lemma abs_sum_primesInRange_comp_mul_div_sub_integral_le
    {c₁ C_fub C₁ : ℝ} (hC_fub : 0 < C_fub)
    (hfub : ∀ {g : ℝ → ℝ} {a b : ℝ}, 2 ≤ Real.exp a → a ≤ b → BoundedVariationOn g (Set.Icc a b) →
      |∑ p ∈ primesInRange (Real.exp a) (Real.exp b),
          g (Real.log (p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ)) - ∫ u in a..b, g u| ≤
        C_fub * (|g a| + (eVariationOn g (Set.Icc a b)).toReal) * Real.exp (-c₁ * Real.sqrt a))
    (hunif : ∀ {A B : ℝ}, 2 ≤ A → A ≤ B →
      |∑ p ∈ primesInRange A B, Real.log (p : ℝ) / (p : ℝ) - Real.log (B / A)| ≤
        C₁ * Real.exp (-c₁ * Real.sqrt (Real.log A)))
    {ψ : ℝ → ℝ} (hper : Function.Periodic ψ (2 * Real.pi))
    (hbv : BoundedVariationOn ψ (Set.Icc 0 (2 * Real.pi)))
    (hmean : (∫ u in (0 : ℝ)..(2 * Real.pi), ψ u) = 0)
    {t a b : ℝ} (ht : t ≠ 0) (ha2 : 2 ≤ Real.exp a) (hab : a ≤ b)
    (hlen : b - a ≤ 2 * Real.pi / |t|) :
    |∑ p ∈ primesInRange (Real.exp a) (Real.exp b),
        ψ (t * Real.log (p : ℝ)) / (p : ℝ) - ∫ u in a..b, ψ (t * u) / u| ≤
      (eVariationOn ψ (Set.Icc 0 (2 * Real.pi))).toReal * (2 * ((2 * Real.pi / |t|) / a) ^ 2 +
         (C₁ * ((2 * Real.pi / |t|) / a) + 3 * C_fub) * (1 / a) *
           Real.exp (-c₁ * Real.sqrt a)) := by
  set L : ℝ := 2 * Real.pi / |t|; set V : ℝ := (eVariationOn ψ (Set.Icc 0 (2 * Real.pi))).toReal
  have ha_pos : 0 < a := Real.log_exp a ▸ Real.log_pos (by linarith)
  have hfub_bd :
      |a⁻¹ * (∑ p ∈ primesInRange (Real.exp a) (Real.exp b),
          ψ (t * Real.log (p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ)) - ∫ u in a..b, ψ (t * u))| ≤
        3 * C_fub * V * (1 / a) * Real.exp (-c₁ * Real.sqrt a) := by
    have hvar : (eVariationOn (fun u ↦ ψ (t * u)) (Set.Icc a b)).toReal ≤ 2 * V := by
      simpa [V, ENNReal.toReal_mul] using ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hbv)
        (eVariationOn_comp_mul_le_of_periodic hper ht hlen)
    have hga : |ψ (t * a)| ≤ V := abs_le_eVariationOn_of_periodic_zero_mean hper hbv hmean (t * a)
    have h1 := hfub ha2 hab (boundedVariationOn_comp_mul_of_periodic hper hbv ht hlen)
    have hC : 0 ≤ C_fub * Real.exp (-c₁ * Real.sqrt a) := (by positivity)
    rw [abs_mul, abs_of_pos (inv_pos.mpr ha_pos)]
    have h1' :
        |∑ p ∈ primesInRange (Real.exp a) (Real.exp b),
            ψ (t * Real.log (p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ)) -
            ∫ u in a..b, ψ (t * u)| ≤
          3 * C_fub * V * Real.exp (-c₁ * Real.sqrt a) :=
      h1.trans (by nlinarith)
    exact (mul_le_mul_of_nonneg_left h1' (inv_pos.mpr ha_pos).le).trans_eq
      (by rw [one_div]; ring)
  let P : Finset ℕ := primesInRange (Real.exp a) (Real.exp b)
  have hpnt_ub : ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) ≤ L + C₁ * Real.exp (-c₁ * Real.sqrt a) := by
    have h1 := (abs_le.mp (hunif ha2 (Real.exp_le_exp.mpr hab))).2
    rw [Real.log_div (Real.exp_pos b).ne' (Real.exp_pos a).ne', Real.log_exp, Real.log_exp] at h1
    linarith
  have hprime_diff :
      |∑ p ∈ P, ψ (t * Real.log (p : ℝ)) / (p : ℝ) -
        a⁻¹ * ∑ p ∈ P, ψ (t * Real.log (p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ))| ≤
        V * (L / a ^ 2) * (L + C₁ * Real.exp (-c₁ * Real.sqrt a)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)).trans
      (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hpnt_ub (by positivity))
    rcases mem_primesInRange.mp hp with ⟨hp_pr, hpa, hpb⟩
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pr.pos
    have hlogp_gt : a < Real.log (p : ℝ) := Real.log_exp a ▸ Real.log_lt_log (Real.exp_pos a) hpa
    have hlogp_le : Real.log (p : ℝ) ≤ b := Real.log_exp b ▸ Real.log_le_log hp_pos hpb
    have hlogp_pos : 0 < Real.log (p : ℝ) := ha_pos.trans hlogp_gt
    rw [show ψ (t * Real.log (p : ℝ)) / (p : ℝ) -
          a⁻¹ * (ψ (t * Real.log (p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ))) =
          ψ (t * Real.log (p : ℝ)) * ((Real.log (p : ℝ))⁻¹ - a⁻¹) *
            (Real.log (p : ℝ) / (p : ℝ)) by field_simp [hp_pos.ne', ha_pos.ne', hlogp_pos.ne'],
      abs_mul, abs_mul, abs_of_nonneg (div_nonneg hlogp_pos.le hp_pos.le)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (abs_le_eVariationOn_of_periodic_zero_mean hper hbv hmean _)
        (abs_inv_sub_inv_le ha_pos hlogp_gt.le (by linarith)) (abs_nonneg _)
        ENNReal.toReal_nonneg) (div_nonneg hlogp_pos.le hp_pos.le)
  rw [show ∑ p ∈ P, ψ (t * Real.log (p : ℝ)) / (p : ℝ) - ∫ u in a..b, ψ (t * u) / u =
      (∑ p ∈ P, ψ (t * Real.log (p : ℝ)) / (p : ℝ) -
        a⁻¹ * ∑ p ∈ P, ψ (t * Real.log (p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ))) +
      a⁻¹ * (∑ p ∈ P, ψ (t * Real.log (p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ)) -
        ∫ u in a..b, ψ (t * u)) -
      ((∫ u in a..b, ψ (t * u) / u) - a⁻¹ * ∫ u in a..b, ψ (t * u)) by ring]
  exact ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hprime_diff hfub_bd))
    (abs_integral_comp_mul_div_sub_inv_mul_le hper hbv hmean ht ha_pos hab hlen))).trans_eq
    (by ring)

private lemma sum_range_period_sq_bound (N : ℕ) :
    ∑ k ∈ Finset.range N, (2 * Real.pi / (1 + 2 * Real.pi * (k : ℝ))) ^ 2 ≤
      4 * Real.pi ^ 2 + 2 := by
  cases N with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | succ M =>
    rw [Finset.sum_range_succ']
    have htail : ∑ k ∈ Finset.range M,
        (2 * Real.pi / (1 + 2 * Real.pi * ((k + 1 : ℕ) : ℝ))) ^ 2 ≤ 2 := by
      refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (sum_range_one_div_succ_sq_le M)
      have hm_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : 2 * Real.pi / (1 + 2 * Real.pi * ((k + 1 : ℕ) : ℝ)) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hm_pos]; linarith
      exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (by ring)
    simp only [Nat.cast_zero, mul_zero, add_zero, div_one]; linarith

private lemma sum_range_exp_neg_mul_sqrt_shift_le {c_min t w : ℝ} (hc_min : 0 < c_min)
    (ht : 0 < |t|) (hw : 0 < Real.log w)
    (hcut : (2 / c_min) ^ 2 * (Real.log (2 + |t|)) ^ 2 ≤ Real.log w) (N : ℕ) :
    ∑ k ∈ Finset.range N,
        Real.exp (-c_min * Real.sqrt (Real.log w + (k : ℝ) * (2 * Real.pi / |t|))) ≤
      2 * (1 + 48 / ((c_min / 2) * Real.sqrt (2 * Real.pi)) ^ 4) := by
  set α_tail : ℝ := (c_min / 2) * Real.sqrt (2 * Real.pi)
  have hα_tail : 0 < α_tail := (by positivity)
  by_cases ht1 : |t| ≤ 1
  · refine ((Finset.sum_le_sum fun k _ ↦ Real.exp_le_exp.mpr ?_).trans
      (sum_range_exp_neg_mul_sqrt_le hα_tail N)).trans
      (by linarith [show (0 : ℝ) ≤ 1 + 48 / α_tail ^ 4 by positivity])
    have h1 : 2 * Real.pi * (k : ℝ) ≤ (k : ℝ) * (2 * Real.pi / |t|) := by
      rw [mul_comm (2 * Real.pi)]; gcongr
      exact (le_div_iff₀ ht).mpr (by nlinarith [Real.two_pi_pos])
    have hsqrt := Real.sqrt_le_sqrt (by linarith : 2 * Real.pi * (k : ℝ) ≤
      Real.log w + (k : ℝ) * (2 * Real.pi / |t|))
    rw [Real.sqrt_mul Real.two_pi_pos.le (k : ℝ)] at hsqrt
    have hnn : 0 ≤ Real.sqrt (2 * Real.pi) * Real.sqrt (k : ℝ) := (by positivity)
    dsimp only [α_tail]; nlinarith
  · push Not at ht1; set M : ℕ := ⌈|t|⌉₊; have hM_pos : 0 < M := Nat.ceil_pos.mpr ht
    have hexp_w_bd : Real.exp (-(c_min / 2) * Real.sqrt (Real.log w)) ≤ (2 + |t|)⁻¹ := by
      have hsqrt_ge : (2 / c_min) * Real.log (2 + |t|) ≤ Real.sqrt (Real.log w) :=
        Real.le_sqrt_of_sq_le (by ring_nf at hcut ⊢; linarith)
      have hexp_le : -(c_min / 2) * Real.sqrt (Real.log w) ≤ -Real.log (2 + |t|) := by
        have h1 := mul_le_mul_of_nonneg_left hsqrt_ge (by positivity : 0 ≤ c_min / 2)
        have h2 : (c_min / 2) * ((2 / c_min) * Real.log (2 + |t|)) = Real.log (2 + |t|) := by
          field_simp [hc_min.ne']
        linarith
      exact (Real.exp_le_exp.mpr hexp_le).trans_eq
        (by rw [Real.exp_neg, Real.exp_log (by linarith)])
    have hblock_bd : ∀ j r : ℕ, Real.exp
          (-c_min * Real.sqrt (Real.log w + ((M * j + r : ℕ) : ℝ) * (2 * Real.pi / |t|))) ≤
          (2 + |t|)⁻¹ * Real.exp (-α_tail * Real.sqrt (j : ℝ)) := fun j r ↦ by
      have h1 : |t| * (j : ℝ) ≤ ((M * j + r : ℕ) : ℝ) := by
        push_cast; nlinarith [Nat.le_ceil |t|, (Nat.cast_nonneg j : (0 : ℝ) ≤ j),
          (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
      have h2 : 2 * Real.pi * (j : ℝ) ≤ ((M * j + r : ℕ) : ℝ) * (2 * Real.pi / |t|) :=
        (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq' (by field_simp [ht.ne'])
      have hsqrt_ge : Real.sqrt (Real.log w) / 2 + Real.sqrt (2 * Real.pi) * Real.sqrt (j : ℝ) / 2 ≤
          Real.sqrt (Real.log w + ((M * j + r : ℕ) : ℝ) * (2 * Real.pi / |t|)) := by
        have hB : 0 ≤ 2 * Real.pi * (j : ℝ) := (by positivity)
        rw [← Real.sqrt_mul Real.two_pi_pos.le (j : ℝ)]; refine Real.le_sqrt_of_sq_le ?_
        have hsq : 0 ≤ (Real.sqrt (Real.log w) - Real.sqrt (2 * Real.pi * (j : ℝ))) ^ 2 :=
          sq_nonneg _
        have hs1 := Real.sq_sqrt hw.le; have hs2 := Real.sq_sqrt hB; linarith
      have hexp_split : Real.exp
            (-c_min * Real.sqrt (Real.log w + ((M * j + r : ℕ) : ℝ) * (2 * Real.pi / |t|))) ≤
            Real.exp (-(c_min / 2) * Real.sqrt (Real.log w)) *
              Real.exp (-α_tail * Real.sqrt (j : ℝ)) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; dsimp only [α_tail]; nlinarith
      exact hexp_split.trans (mul_le_mul_of_nonneg_right hexp_w_bd (Real.exp_pos _).le)
    have hsub_img : Finset.range N ⊆
        (Finset.range N ×ˢ Finset.range M).image (fun p : ℕ × ℕ ↦ M * p.1 + p.2) :=
      fun k hk ↦ Finset.mem_image.mpr ⟨(k / M, k % M), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (lt_of_le_of_lt (Nat.div_le_self k M) (Finset.mem_range.mp hk)),
          Finset.mem_range.mpr (Nat.mod_lt k hM_pos)⟩, Nat.div_add_mod k M⟩
    have hsum1 : ∑ k ∈ Finset.range N,
          Real.exp (-c_min * Real.sqrt (Real.log w + (k : ℝ) * (2 * Real.pi / |t|))) ≤
        ((M : ℝ) * (2 + |t|)⁻¹) * ∑ j ∈ Finset.range N, Real.exp (-α_tail * Real.sqrt (j : ℝ)) :=
      ((Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ ↦ (Real.exp_pos _).le).trans
        (Finset.sum_image_le_of_nonneg fun _ _ ↦ (Real.exp_pos _).le)).trans
        ((Finset.sum_le_sum fun p _ ↦ hblock_bd p.1 p.2).trans_eq (by
          rw [Finset.sum_product]
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]; ring))
    have hM_ratio : (M : ℝ) * (2 + |t|)⁻¹ ≤ 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith [Nat.ceil_lt_add_one ht.le]
    exact hsum1.trans (mul_le_mul hM_ratio (sum_range_exp_neg_mul_sqrt_le hα_tail N)
      (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) zero_le_two)

/-- **Hall–Tenenbaum zero-mean periodic bounded-variation prime-sum bound**: there exist constants
`c, C > 0` such that for any `2π`-periodic `φ : ℝ → ℝ` of bounded variation on `[0, 2π]` with
zero mean `∫ u in 0..2π, φ u = 0`, and any `t, w, z : ℝ` with `2 ≤ w ≤ z`, `1 ≤ |t| * log w`,
and `c * (log (2 + |t|)) ^ 2 ≤ log w`,
`|∑ p ∈ primesInRange w z, φ (t * log p) / p| ≤
  C * (eVariationOn φ (Set.Icc 0 (2 * Real.pi))).toReal`. -/
theorem exists_abs_sum_primesInRange_periodic_bv_zero_mean_div_le : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {φ : ℝ → ℝ} {t w z : ℝ}, (∀ u, φ (u + 2 * Real.pi) = φ u) →
        BoundedVariationOn φ (Set.Icc 0 (2 * Real.pi)) →
        (∫ u in (0 : ℝ)..(2 * Real.pi), φ u) = 0 → 2 ≤ w → w ≤ z →
        1 ≤ |t| * Real.log w → c * (Real.log (2 + |t|)) ^ 2 ≤ Real.log w →
        |∑ p ∈ primesInRange w z, φ (t * Real.log (p : ℝ)) / (p : ℝ)| ≤
          C * (eVariationOn φ (Set.Icc 0 (2 * Real.pi))).toReal := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hunif⟩ := exists_abs_sum_primesInRange_log_div_sub_log_unif_le
  obtain ⟨c₂, C_fub, hc₂, hC_fub, hfub⟩ := exists_abs_sum_primesInRange_bv_log_div_sub_integral_le
  set c_min : ℝ := min c₁ c₂; have hc_min : 0 < c_min := lt_min hc₁ hc₂
  have hunif' : ∀ {A B : ℝ}, 2 ≤ A → A ≤ B →
      |∑ p ∈ primesInRange A B, Real.log (p : ℝ) / (p : ℝ) - Real.log (B / A)| ≤
        C₁ * Real.exp (-c_min * Real.sqrt (Real.log A)) := fun hA hAB ↦ (hunif hA hAB).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left c₁ c₂)) (Real.sqrt_nonneg _))) hC₁.le)
  have hfub' : ∀ {g : ℝ → ℝ} {a b : ℝ}, 2 ≤ Real.exp a → a ≤ b →
      BoundedVariationOn g (Set.Icc a b) →
      |∑ p ∈ primesInRange (Real.exp a) (Real.exp b),
          g (Real.log (p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ)) - ∫ u in a..b, g u| ≤
        C_fub * (|g a| + (eVariationOn g (Set.Icc a b)).toReal) *
          Real.exp (-c_min * Real.sqrt a) := fun ha2 hab hbv ↦ (hfub ha2 hab hbv).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right c₁ c₂)) (Real.sqrt_nonneg _)))
      (by positivity))
  let S_exp : ℝ := 2 * (1 + 48 / ((c_min / 2) * Real.sqrt (2 * Real.pi)) ^ 4)
  let K_per : ℝ :=
    3 * (4 * Real.pi ^ 2 + 2) + ((C₁ * (2 * Real.pi) + 3 * C_fub) / Real.log 2) * S_exp
  let K_rem : ℝ :=
    2 * Real.pi + 2 * (2 * Real.pi) ^ 2 + (C₁ * (2 * Real.pi) + 3 * C_fub) / Real.log 2
  refine ⟨(2 / c_min) ^ 2, K_per + K_rem, by positivity, by positivity [Real.log_pos one_lt_two],
    fun {φ t w z} hper hbv hmean hw2 hwz htw hcut ↦ ?_⟩
  have hw_pos : 0 < w := (by linarith); have hz_pos : 0 < z := (by linarith)
  have hlogw_ge2 : Real.log 2 ≤ Real.log w := Real.log_le_log zero_lt_two hw2
  have hlogw_pos : 0 < Real.log w := lt_of_lt_of_le (Real.log_pos one_lt_two) hlogw_ge2
  have ht_ne : t ≠ 0 := (by rintro rfl; simp only [abs_zero, zero_mul] at htw; linarith)
  have ht_pos : 0 < |t| := abs_pos.mpr ht_ne
  let L : ℝ := 2 * Real.pi / |t|; have hL_pos : 0 < L := div_pos Real.two_pi_pos ht_pos
  let N_per : ℕ := ⌊(Real.log z - Real.log w) / L⌋₊
  let v : ℕ → ℝ := fun k ↦ Real.log w + (k : ℝ) * L
  have hv0 : v 0 = Real.log w := by simp [v]
  have hv_mono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → v k₁ ≤ v k₂ := fun hk ↦ by dsimp only [v]; gcongr
  have hv_Nper_le : v N_per ≤ Real.log z := by
    have h1 := mul_le_mul_of_nonneg_right
      (Nat.floor_le (div_nonneg (sub_nonneg.mpr (Real.log_le_log hw_pos hwz)) hL_pos.le)) hL_pos.le
    rw [div_mul_cancel₀ _ hL_pos.ne'] at h1; dsimp only [v]; linarith
  have hv_Nper_diff : Real.log z - v N_per < L := by
    have h1 := mul_lt_mul_of_pos_right
      (Nat.lt_floor_add_one ((Real.log z - Real.log w) / L)) hL_pos
    rw [add_mul, div_mul_cancel₀ _ hL_pos.ne', one_mul] at h1; dsimp only [v]; linarith
  have hind : ∀ N : ℕ, ∑ p ∈ primesInRange w (Real.exp (v N)),
      φ (t * Real.log (p : ℝ)) / (p : ℝ) = ∑ k ∈ Finset.range N,
      ∑ p ∈ primesInRange (Real.exp (v k)) (Real.exp (v (k + 1))),
        φ (t * Real.log (p : ℝ)) / (p : ℝ) := fun N ↦ by
    induction N with
    | zero => simp [hv0, Real.exp_log hw_pos, primesInRange_self_empty]
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih]
      exact primesInRange_split (Real.exp_log hw_pos ▸ hv0 ▸ Real.exp_le_exp.mpr
        (hv_mono (Nat.zero_le N))) (Real.exp_le_exp.mpr (hv_mono (Nat.le_succ N))) _
  set V : ℝ := (eVariationOn φ (Set.Icc 0 (2 * Real.pi))).toReal
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  have hL_div_vk : ∀ k : ℕ, L / v k ≤ 2 * Real.pi / (1 + 2 * Real.pi * (k : ℝ)) := fun k ↦ by
    have hlb : (1 + 2 * Real.pi * (k : ℝ)) / |t| ≤ v k := by
      dsimp only [v, L]; rw [add_div, mul_div_assoc', mul_comm (k : ℝ) (2 * Real.pi)]
      gcongr; exact (div_le_iff₀ ht_pos).mpr (by linarith)
    exact (div_le_div_of_nonneg_left hL_pos.le (by positivity) hlb).trans_eq
      (by dsimp only [L]; field_simp [ht_pos.ne'])
  have hL_div_vk_2pi : ∀ k : ℕ, L / v k ≤ 2 * Real.pi := fun k ↦
    (hL_div_vk k).trans ((div_le_div_of_nonneg_left Real.two_pi_pos.le zero_lt_one
      (le_add_of_nonneg_right (by positivity))).trans_eq (div_one _))
  have hseg_diff : ∀ {a b B : ℝ}, Real.log w ≤ a → a ≤ b → b - a ≤ L → L / a ≤ B →
      |∑ p ∈ primesInRange (Real.exp a) (Real.exp b),
          φ (t * Real.log (p : ℝ)) / (p : ℝ) - ∫ u in a..b, φ (t * u) / u| ≤
        V * (2 * B ^ 2 +
          ((C₁ * (2 * Real.pi) + 3 * C_fub) / Real.log 2) * Real.exp (-c_min * Real.sqrt a)) :=
    fun {a b B} ha hab hlen hLB ↦ by
      have ha_pos : 0 < a := hlogw_pos.trans_le ha
      refine (abs_sum_primesInRange_comp_mul_div_sub_integral_le hC_fub hfub' hunif' hper hbv
        hmean ht_ne (hw2.trans (Real.exp_log hw_pos ▸ Real.exp_le_exp.mpr ha)) hab hlen).trans
        (mul_le_mul_of_nonneg_left ?_ hV_nn)
      have hsq : (L / a) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (by positivity) hLB 2
      have hinv : 1 / a ≤ 1 / Real.log 2 :=
        div_le_div_of_nonneg_left zero_le_one (Real.log_pos one_lt_two) (hlogw_ge2.trans ha)
      have hLa : L / a ≤ 2 * Real.pi :=
        (div_le_div_of_nonneg_left hL_pos.le hlogw_pos ha).trans (hv0 ▸ hL_div_vk_2pi 0)
      have hnum : C₁ * (L / a) + 3 * C_fub ≤ C₁ * (2 * Real.pi) + 3 * C_fub := by gcongr
      have hbox := (mul_le_mul hnum hinv (by positivity) (by positivity)).trans_eq (by ring :
        (C₁ * (2 * Real.pi) + 3 * C_fub) * (1 / Real.log 2) =
          (C₁ * (2 * Real.pi) + 3 * C_fub) / Real.log 2)
      have hprod := mul_le_mul_of_nonneg_right hbox (Real.exp_pos (-c_min * Real.sqrt a)).le
      linarith
  have hrem_bd :
      |∑ p ∈ primesInRange (Real.exp (v N_per)) z, φ (t * Real.log (p : ℝ)) / (p : ℝ)| ≤
        K_rem * V := by
    have hvNp_ge_w : Real.log w ≤ v N_per := hv0 ▸ hv_mono (Nat.zero_le N_per)
    have hvNp_pos : 0 < v N_per := hlogw_pos.trans_le hvNp_ge_w
    have hdiff_rem := hseg_diff hvNp_ge_w hv_Nper_le hv_Nper_diff.le (hL_div_vk_2pi N_per)
    rw [Real.exp_log hz_pos] at hdiff_rem
    have hexp : Real.exp (-c_min * Real.sqrt (v N_per)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc_min.le) (Real.sqrt_nonneg _))
    have hint_div : IntervalIntegrable (fun u ↦ φ (t * u) / u) volume (v N_per) (Real.log z) := by
      simpa only [div_eq_mul_inv] using (boundedVariationOn_comp_mul_of_periodic hper hbv
        ht_ne hv_Nper_diff.le).intervalIntegrable (by rw [Set.uIcc_of_le hv_Nper_le])
        |>.mul_continuousOn (continuousOn_inv₀.mono fun u hu ↦ by
          rw [Set.uIcc_of_le hv_Nper_le] at hu; exact (hvNp_pos.trans_le hu.1).ne')
    have hint_rem : |∫ u in v N_per..Real.log z, φ (t * u) / u| ≤ 2 * Real.pi * V := by
      have hmono := (intervalIntegral.abs_integral_le_integral_abs hv_Nper_le).trans
        (intervalIntegral.integral_mono_on hv_Nper_le hint_div.abs intervalIntegrable_const
          fun u hu ↦ by
            rw [abs_div, abs_of_pos (hvNp_pos.trans_le hu.1)]; exact div_le_div₀ hV_nn
              (abs_le_eVariationOn_of_periodic_zero_mean hper hbv hmean _) hvNp_pos hu.1)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      calc |∫ u in v N_per..Real.log z, φ (t * u) / u|
          ≤ L * (V / v N_per) := hmono.trans (by gcongr)
        _ ≤ 2 * Real.pi * V :=
            (mul_le_mul_of_nonneg_right (hL_div_vk_2pi N_per) hV_nn).trans_eq' (by ring)
    have htri := abs_add_le
      (∑ p ∈ primesInRange (Real.exp (v N_per)) z, φ (t * Real.log (p : ℝ)) / (p : ℝ) -
        ∫ u in v N_per..Real.log z, φ (t * u) / u) (∫ u in v N_per..Real.log z, φ (t * u) / u)
    rw [sub_add_cancel] at htri
    have hprod := mul_le_mul_of_nonneg_left hexp (by positivity [Real.log_pos one_lt_two] :
      0 ≤ (C₁ * (2 * Real.pi) + 3 * C_fub) / Real.log 2)
    dsimp only [K_rem]; nlinarith
  have hper_term_bd : ∀ k : ℕ,
      |∑ p ∈ primesInRange (Real.exp (v k)) (Real.exp (v (k + 1))),
          φ (t * Real.log (p : ℝ)) / (p : ℝ)| ≤
        V * (3 * (2 * Real.pi / (1 + 2 * Real.pi * (k : ℝ))) ^ 2 +
          ((C₁ * (2 * Real.pi) + 3 * C_fub) / Real.log 2) * Real.exp (-c_min * Real.sqrt (v k))) :=
    fun k ↦ by
      have hvk_ge_w : Real.log w ≤ v k := hv0 ▸ hv_mono (Nat.zero_le k)
      have hv_succ : v (k + 1) = v k + L := by dsimp only [v]; push_cast; ring
      have hdiff_k := hseg_diff hvk_ge_w (by linarith : v k ≤ v k + L)
        (by dsimp only [L]; ring_nf; exact le_rfl) (hL_div_vk k)
      have hint_k := abs_integral_comp_mul_div_sub_inv_mul_le hper hbv hmean ht_ne
        (hlogw_pos.trans_le hvk_ge_w) (by linarith : v k ≤ v k + L)
        (by dsimp only [L]; ring_nf; exact le_rfl)
      rw [integral_comp_mul_period_eq_zero hper hmean ht_ne (v k), mul_zero, sub_zero] at hint_k
      rw [← hv_succ] at hdiff_k hint_k
      have hint_k' : |∫ u in v k..v (k + 1), φ (t * u) / u| ≤
          V * (2 * Real.pi / (1 + 2 * Real.pi * (k : ℝ))) ^ 2 :=
        hint_k.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (hL_div_vk k) 2) hV_nn)
      have htri := abs_add_le
        (∑ p ∈ primesInRange (Real.exp (v k)) (Real.exp (v (k + 1))),
          φ (t * Real.log (p : ℝ)) / (p : ℝ) - ∫ u in v k..v (k + 1), φ (t * u) / u)
        (∫ u in v k..v (k + 1), φ (t * u) / u)
      rw [sub_add_cancel] at htri
      exact (htri.trans (add_le_add hdiff_k hint_k')).trans_eq (by ring)
  have hsum_per_bd :
      |∑ k ∈ Finset.range N_per, ∑ p ∈ primesInRange (Real.exp (v k)) (Real.exp (v (k + 1))),
          φ (t * Real.log (p : ℝ)) / (p : ℝ)| ≤ K_per * V := by
    have h2 := sum_range_period_sq_bound N_per
    have h3 := sum_range_exp_neg_mul_sqrt_shift_le hc_min ht_pos hlogw_pos hcut N_per
    have h4 : 0 ≤ (C₁ * (2 * Real.pi) + 3 * C_fub) / Real.log 2 :=
      (by positivity [Real.log_pos one_lt_two])
    calc |∑ k ∈ Finset.range N_per, ∑ p ∈ primesInRange (Real.exp (v k)) (Real.exp (v (k + 1))),
            φ (t * Real.log (p : ℝ)) / (p : ℝ)|
        ≤ V * (3 * ∑ k ∈ Finset.range N_per, (2 * Real.pi / (1 + 2 * Real.pi * (k : ℝ))) ^ 2 +
            ((C₁ * (2 * Real.pi) + 3 * C_fub) / Real.log 2) *
              ∑ k ∈ Finset.range N_per, Real.exp (-c_min * Real.sqrt (v k))) :=
          ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun k _ ↦ hper_term_bd k)).trans_eq
            (by simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum])
      _ ≤ V * (3 * (4 * Real.pi ^ 2 + 2) +
            ((C₁ * (2 * Real.pi) + 3 * C_fub) / Real.log 2) * S_exp) := by gcongr
      _ = K_per * V := by dsimp only [K_per]; ring
  rw [primesInRange_split (Real.exp_log hw_pos ▸ hv0 ▸ Real.exp_le_exp.mpr
    (hv_mono (Nat.zero_le N_per))) (Real.exp_log hz_pos ▸ Real.exp_le_exp.mpr hv_Nper_le),
    hind N_per]
  exact ((abs_add_le _ _).trans (add_le_add hsum_per_bd hrem_bd)).trans_eq (by ring)

private lemma primesInRange_eq_sdiff_filter_prime {w z : ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z) :
    primesInRange w z =
      (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime \ (Finset.Icc 1 ⌊w⌋₊).filter Nat.Prime := by
  ext p
  simp only [mem_primesInRange, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, not_and]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨⟨h1.one_le, (Nat.le_floor_iff hz).mpr h3⟩, h1⟩,
      fun ⟨_, hle⟩ _ ↦ absurd ((Nat.le_floor_iff hw).mp hle) (not_le.mpr h2)⟩,
    fun ⟨⟨⟨_, h3⟩, h1⟩, hnot⟩ ↦ ⟨h1, ?_, (Nat.le_floor_iff hz).mp h3⟩⟩
  by_contra hle; push Not at hle; exact hnot ⟨h1.one_le, (Nat.le_floor_iff hw).mpr hle⟩ h1

/-- **Hall–Tenenbaum general periodic bounded-variation prime-sum bound**: there exist constants
`c, C > 0` such that for any `2π`-periodic `φ : ℝ → ℝ` of bounded variation on `[0, 2π]` and any
`t, w, z : ℝ` with `2 ≤ w ≤ z`, `1 ≤ |t| * log w`, and `c * (log (2 + |t|)) ^ 2 ≤ log w`,
`|∑ p ∈ primesInRange w z, φ (t * log p) / p -
    ((1 / (2 * π)) * ∫ u in 0..2π, φ u) * log (log z / log w)| ≤
  C * ((eVariationOn φ (Set.Icc 0 (2 * Real.pi))).toReal + |φ 0|)`. -/
theorem exists_abs_sum_primesInRange_periodic_bv_div_sub_le' : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {φ : ℝ → ℝ} {t w z : ℝ}, (∀ u, φ (u + 2 * Real.pi) = φ u) →
        BoundedVariationOn φ (Set.Icc 0 (2 * Real.pi)) → 2 ≤ w → w ≤ z →
        1 ≤ |t| * Real.log w → c * (Real.log (2 + |t|)) ^ 2 ≤ Real.log w →
        |∑ p ∈ primesInRange w z, φ (t * Real.log (p : ℝ)) / (p : ℝ) -
          ((1 / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), φ u) *
            Real.log (Real.log z / Real.log w)| ≤
          C * ((eVariationOn φ (Set.Icc 0 (2 * Real.pi))).toReal + |φ 0|) := by
  obtain ⟨c, C₀, hc, hC₀, hzm⟩ := exists_abs_sum_primesInRange_periodic_bv_zero_mean_div_le
  refine ⟨c, C₀ + 30 / Real.log 2, hc, by positivity [Real.log_pos one_lt_two], ?_⟩
  intro φ t w z hper hbv hw2 hwz htw hcut
  set V : ℝ := (eVariationOn φ (Set.Icc 0 (2 * Real.pi))).toReal
  set μ : ℝ := (1 / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), φ u
  let ψ : ℝ → ℝ := fun u ↦ φ u - μ
  have hψ_var : eVariationOn ψ (Set.Icc 0 (2 * Real.pi)) =
      eVariationOn φ (Set.Icc 0 (2 * Real.pi)) := by
    dsimp only [eVariationOn, ψ]; congr 1 with p : 1; congr 1 with i : 1
    exact edist_sub_right _ _ μ
  have hint : IntervalIntegrable φ volume 0 (2 * Real.pi) :=
    hbv.intervalIntegrable (by rw [Set.uIcc_of_le Real.two_pi_pos.le])
  have hψ_mean : (∫ u in (0 : ℝ)..(2 * Real.pi), ψ u) = 0 := by
    dsimp only [ψ, μ]; rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp [Real.two_pi_pos.ne']; ring
  have hzm_bd : |∑ p ∈ primesInRange w z, ψ (t * Real.log (p : ℝ)) / (p : ℝ)| ≤ C₀ * V := by
    simpa only [V, hψ_var] using hzm (fun u ↦ by dsimp only [ψ]; rw [hper u])
      (by rw [BoundedVariationOn, hψ_var]; exact hbv) hψ_mean hw2 hwz htw hcut
  have hμ_bd : |μ| ≤ V + |φ 0| := by
    have hint_le : |∫ u in (0 : ℝ)..(2 * Real.pi), φ u| ≤ 2 * Real.pi * (V + |φ 0|) := by
      have hm := (intervalIntegral.abs_integral_le_integral_abs Real.two_pi_pos.le).trans
        (intervalIntegral.integral_mono_on Real.two_pi_pos.le hint.abs
          (intervalIntegrable_const :
            IntervalIntegrable (fun _ ↦ V + |φ 0|) volume 0 (2 * Real.pi))
          fun u hu ↦ by
            have hd : |φ u - φ 0| ≤ V := by
              simpa [Real.dist_eq, V] using hbv.dist_le hu ⟨le_rfl, Real.two_pi_pos.le⟩
            have ht : |φ u| ≤ |φ 0| + |φ u - φ 0| := by
              simpa [sub_add_cancel] using abs_add_le (φ 0) (φ u - φ 0)
            linarith)
      rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
    dsimp only [μ]; rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
    exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq
      (by field_simp [Real.two_pi_pos.ne'])
  have hmert_bd : |∑ p ∈ primesInRange w z, (1 : ℝ) / (p : ℝ) -
      Real.log (Real.log z / Real.log w)| ≤ 30 / Real.log 2 := by
    rw [primesInRange_eq_sdiff_filter_prime (by linarith) (by linarith)]
    exact (EulerProduct.abs_sum_sdiff_prime_one_div_sub_log_div_le hw2 hwz).trans
      (div_le_div_of_nonneg_left (by norm_num) (Real.log_pos one_lt_two)
        (Real.log_le_log zero_lt_two hw2))
  have hsum_ψ : ∑ p ∈ primesInRange w z, ψ (t * Real.log (p : ℝ)) / (p : ℝ) =
      (∑ p ∈ primesInRange w z, φ (t * Real.log (p : ℝ)) / (p : ℝ)) -
      μ * ∑ p ∈ primesInRange w z, (1 : ℝ) / (p : ℝ) := by
    rw [Finset.sum_congr rfl (fun (p : ℕ) _ ↦ show ψ (t * Real.log (p : ℝ)) / (p : ℝ) =
        φ (t * Real.log (p : ℝ)) / (p : ℝ) - μ * ((1 : ℝ) / (p : ℝ)) by dsimp only [ψ]; ring),
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [show ∑ p ∈ primesInRange w z, φ (t * Real.log (p : ℝ)) / (p : ℝ) -
      μ * Real.log (Real.log z / Real.log w) =
      (∑ p ∈ primesInRange w z, ψ (t * Real.log (p : ℝ)) / (p : ℝ)) +
        μ * (∑ p ∈ primesInRange w z, (1 : ℝ) / (p : ℝ) - Real.log (Real.log z / Real.log w)) by
      rw [hsum_ψ]; ring]
  have htri := (abs_add_le _ _).trans (add_le_add hzm_bd
    ((abs_mul _ _).le.trans (mul_le_mul hμ_bd hmert_bd (abs_nonneg _) (by positivity))))
  nlinarith [abs_nonneg (φ 0)]

/-- **Hall–Tenenbaum bounded periodic bounded-variation prime-sum bound**: there exist constants
`c, C > 0` such that for any `2π`-periodic `φ : ℝ → ℝ` of bounded variation on `[0, 2π]`
satisfying `∀ u, |φ u| ≤ 1`, and any `t, w, z : ℝ` with `2 ≤ w ≤ z`, `1 ≤ |t| * log w`, and
`c * (log (2 + |t|)) ^ 2 ≤ log w`,
`|∑ p ∈ primesInRange w z, φ (t * log p) / p -
    ((1 / (2 * π)) * ∫ u in 0..2π, φ u) * log (log z / log w)| ≤
  C * ((eVariationOn φ (Set.Icc 0 (2 * Real.pi))).toReal + 1)`. -/
theorem exists_abs_sum_primesInRange_periodic_bv_div_sub_le : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {φ : ℝ → ℝ} {t w z : ℝ}, (∀ u, φ (u + 2 * Real.pi) = φ u) →
        BoundedVariationOn φ (Set.Icc 0 (2 * Real.pi)) → (∀ u, |φ u| ≤ 1) →
        2 ≤ w → w ≤ z → 1 ≤ |t| * Real.log w → c * (Real.log (2 + |t|)) ^ 2 ≤ Real.log w →
        |∑ p ∈ primesInRange w z, φ (t * Real.log (p : ℝ)) / (p : ℝ) -
          ((1 / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), φ u) *
            Real.log (Real.log z / Real.log w)| ≤
          C * ((eVariationOn φ (Set.Icc 0 (2 * Real.pi))).toReal + 1) := by
  obtain ⟨c, C, hc, hC, hgen⟩ := exists_abs_sum_primesInRange_periodic_bv_div_sub_le'
  exact ⟨c, C, hc, hC, fun hper hbv hbd hw2 hwz htw hcut ↦
    (hgen hper hbv hw2 hwz htw hcut).trans (mul_le_mul_of_nonneg_left (by linarith [hbd 0]) hC.le)⟩

end PeriodicBoundedVariationAveraging

/-! ### Bounded Variation of Order-Connected Indicators and Products -/

section OrdConnectedVariation

private lemma ordConnected_indicator_sum_le {α : Type*} [LinearOrder α]
    {S : Set α} (hS : S.OrdConnected) {u : ℕ → α} (hu : Monotone u) (n : ℕ) :
    (u n ∈ S → ∑ i ∈ Finset.range n, edist (Set.indicator S (fun _ ↦ (1 : ℝ)) (u (i + 1)))
        (Set.indicator S (fun _ ↦ (1 : ℝ)) (u i)) ≤ 1) ∧
    (u n ∉ S → ∑ i ∈ Finset.range n, edist (Set.indicator S (fun _ ↦ (1 : ℝ)) (u (i + 1)))
        (Set.indicator S (fun _ ↦ (1 : ℝ)) (u i)) ≤ 2) := by
  classical
  let g : α → ℝ := Set.indicator S (fun _ ↦ (1 : ℝ))
  have h1 : ∀ x y : α, edist (g y) (g x) ≤ 1 := fun x y ↦ by
    dsimp only [g]; by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]; refine ⟨fun hn1 ↦ ?_, fun hn1 ↦ ?_⟩
    · by_cases hn : u n ∈ S
      · rw [show edist (g (u (n + 1))) (g (u n)) = 0 by dsimp only [g]; simp [hn, hn1], add_zero]
        exact ih.1 hn
      · have h0 : ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            rw [Finset.mem_range] at hi; dsimp only [g]
            have hi1 : u (i + 1) ∉ S := fun h ↦ hn (hS.out h hn1 ⟨hu (by omega), hu n.le_succ⟩)
            have hi0 : u i ∉ S := fun h ↦ hn (hS.out h hn1 ⟨hu (by omega), hu n.le_succ⟩)
            simp [hi1, hi0]
        rw [h0, zero_add]; exact h1 (u n) (u (n + 1))
    · by_cases hn : u n ∈ S
      · exact (add_le_add (ih.1 hn) (h1 (u n) (u (n + 1)))).trans (by norm_num)
      · rw [show edist (g (u (n + 1))) (g (u n)) = 0 by dsimp only [g]; simp [hn, hn1], add_zero]
        exact ih.2 hn

/-- The extended-real total variation of the indicator of an order-connected set `S` on any set `s`
is at most `2`. -/
theorem eVariationOn_indicator_of_ordConnected_le_two {α : Type*} [LinearOrder α]
    {S : Set α} (hS : S.OrdConnected) (s : Set α) :
    eVariationOn (Set.indicator S (fun _ ↦ (1 : ℝ))) s ≤ 2 := by
  classical
  refine iSup_le fun ⟨n, u, hu, _⟩ ↦ ?_
  by_cases hn : u n ∈ S
  · exact ((ordConnected_indicator_sum_le hS hu n).1 hn).trans (by norm_num)
  · exact (ordConnected_indicator_sum_le hS hu n).2 hn

/-- The real total variation of the indicator of an order-connected set `S` on any set `s` is at
most `2`. -/
theorem eVariationOn_indicator_of_ordConnected_le {α : Type*} [LinearOrder α]
    {S : Set α} (hS : S.OrdConnected) (s : Set α) :
    (eVariationOn (Set.indicator S (fun _ ↦ (1 : ℝ))) s).toReal ≤ 2 := by
  simpa using ENNReal.toReal_mono (by norm_num) (eVariationOn_indicator_of_ordConnected_le_two hS s)

/-- The indicator of an order-connected set has bounded variation on every subset of a linear
order. -/
theorem boundedVariationOn_indicator_of_ordConnected {α : Type*} [LinearOrder α]
    {S : Set α} (hS : S.OrdConnected) (s : Set α) :
    BoundedVariationOn (Set.indicator S (fun _ ↦ (1 : ℝ))) s :=
  ne_top_of_le_ne_top (by norm_num) (eVariationOn_indicator_of_ordConnected_le_two hS s)

private lemma eVariationOn_mul_indicator_of_ordConnected_le_ennreal {f : ℝ → ℝ} {a b : ℝ}
    {S : Set ℝ} (hab : a ≤ b)
    (hf_lip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ |x - y|)
    (hf_bd : ∀ x ∈ Set.Icc a b, |f x| ≤ 1) (hS : S.OrdConnected) :
    eVariationOn (fun x ↦ f x * Set.indicator S (fun _ ↦ (1 : ℝ)) x) (Set.Icc a b) ≤
      ENNReal.ofReal ((b - a) + 2) := by
  let g : ℝ → ℝ := Set.indicator S (fun _ ↦ (1 : ℝ))
  have hf_norm : ∀ x ∈ Set.Icc a b, ‖f x‖ₑ ≤ 1 := fun x hx ↦ by
    rw [Real.eNorm_eq_ofReal_abs]; simpa using ENNReal.ofReal_le_ofReal (hf_bd x hx)
  have hg_norm : ∀ x ∈ Set.Icc a b, ‖g x‖ₑ ≤ 1 := fun x _ ↦ by
    rw [Real.eNorm_eq_ofReal_abs]; by_cases hx : x ∈ S <;> simp [g, hx]
  have hf_var : eVariationOn f (Set.Icc a b) ≤ ENNReal.ofReal (b - a) := by
    refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
    calc ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))
        ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (u (i + 1) - u i) := Finset.sum_le_sum fun i _ ↦ by
            rw [edist_dist, Real.dist_eq]
            exact ENNReal.ofReal_le_ofReal ((hf_lip _ (hus (i + 1)) _ (hus i)).trans_eq
              (abs_of_nonneg (sub_nonneg.mpr (hu (Nat.le_succ i)))))
      _ = ENNReal.ofReal (u n - u 0) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ sub_nonneg.mpr (hu (Nat.le_succ i))),
            Finset.sum_range_sub (fun i ↦ u i)]
      _ ≤ ENNReal.ofReal (b - a) := ENNReal.ofReal_le_ofReal (sub_le_sub (hus n).2 (hus 0).1)
  calc eVariationOn (fun x ↦ f x * g x) (Set.Icc a b)
      ≤ 1 * eVariationOn g (Set.Icc a b) + 1 * eVariationOn f (Set.Icc a b) :=
        eVariationOn_fun_mul_le hf_norm hg_norm
    _ ≤ 1 * 2 + 1 * ENNReal.ofReal (b - a) := by
        gcongr; exact eVariationOn_indicator_of_ordConnected_le_two hS (Set.Icc a b)
    _ = ENNReal.ofReal ((b - a) + 2) := by
        rw [one_mul, one_mul, add_comm, ENNReal.ofReal_add (sub_nonneg.mpr hab) zero_le_two]
        norm_num

/-- Total variation bound on `Set.Icc a b` for the product of a `1`-Lipschitz `1`-bounded real
function and the indicator of an order-connected set: `(eVariationOn ... (Set.Icc a b)).toReal ≤
(b - a) + 2`. -/
theorem eVariationOn_mul_indicator_of_ordConnected_le {f : ℝ → ℝ} {a b : ℝ} {S : Set ℝ}
    (hab : a ≤ b)
    (hf_lip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ |x - y|)
    (hf_bd : ∀ x ∈ Set.Icc a b, |f x| ≤ 1) (hS : S.OrdConnected) :
    (eVariationOn (fun x ↦ f x * Set.indicator S (fun _ ↦ (1 : ℝ)) x) (Set.Icc a b)).toReal ≤
      (b - a) + 2 := by
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne
    (eVariationOn_mul_indicator_of_ordConnected_le_ennreal hab hf_lip hf_bd hS)
  rwa [ENNReal.toReal_ofReal (by linarith)] at h1

/-- The product of a `1`-Lipschitz `1`-bounded real function and the indicator of an
order-connected set has bounded variation on `Set.Icc a b`. -/
theorem boundedVariationOn_mul_indicator_of_ordConnected {f : ℝ → ℝ} {a b : ℝ} {S : Set ℝ}
    (hf_lip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ |x - y|)
    (hf_bd : ∀ x ∈ Set.Icc a b, |f x| ≤ 1) (hS : S.OrdConnected) :
    BoundedVariationOn (fun x ↦ f x * Set.indicator S (fun _ ↦ (1 : ℝ)) x) (Set.Icc a b) := by
  rcases le_or_gt a b with hab | hba
  · exact ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne
      (eVariationOn_mul_indicator_of_ordConnected_le_ennreal hab hf_lip hf_bd hS)
  · rw [Set.Icc_eq_empty (not_le.mpr hba)]; simp [BoundedVariationOn]

end OrdConnectedVariation

end Pretentious
