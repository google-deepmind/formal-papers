/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SequenceSpace.DiscreteHardy

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Fischer–Keller–Pogorzelski Improved Discrete $L^p$ Hardy Inequality

This module establishes the Fischer–Keller–Pogorzelski pointwise improvement of Landau's discrete
$L^p$ Hardy inequality for all exponents `1 < p` over `[RCLike 𝕜]`:

* **FKP weight sequence `fkpHardyWeight p n`**:
  $w_n(p) = (1 - ((n - 1) / n)^{(p-1)/p})^{p-1} - (((n + 1) / n)^{(p-1)/p} - 1)^{p-1}$
  for `n ≥ 1` (and `0` at `n = 0`), specializing at `p = 2` to `2 - √(1 - 1/n) - √(1 + 1/n)`.
* **Discrete $\ell^p$-Picone inequality & improved Hardy bound**: elementary convexity proof of
  the finite-horizon inequality `∑_{n=1}^N w_n(p) ‖A n‖^p ≤ ∑_{n=1}^N ‖A n - A (n - 1)‖^p`,
  together with the finitely supported (`ℕ →₀ 𝕜`) and infinite-series forms under
  `Summable (‖A (n + 1) - A n‖^p)`.
* **Strict pointwise improvement and summability**: `((p - 1) / p)^p / n^p < fkpHardyWeight p n`
  for every `p > 1` and `n ≥ 1`, yielding strict improvement over Landau's discrete Hardy weight on
  every nonzero sequence vanishing at `0`, as well as `Summable (fun n ↦ fkpHardyWeight p (n + 1))`
  with total sum `≤ 1`.

## Main declarations

* `SequenceSpace.fkpHardyWeight`, `SequenceSpace.fkpHardyWeight_two`.
* `SequenceSpace.discrete_lp_picone_le`, `SequenceSpace.discrete_fkp_hardy_finset`,
  `SequenceSpace.discrete_fkp_hardy_finsupp`, `SequenceSpace.discrete_fkp_hardy_lt`,
  `SequenceSpace.discrete_fkp_hardy_of_summable`, `SequenceSpace.summable_fkpHardyWeight_mul`.
* `SequenceSpace.fkpHardyWeight_gt`, `SequenceSpace.fkpHardyWeight_pos`,
  `SequenceSpace.summable_fkpHardyWeight`, `SequenceSpace.tsum_fkpHardyWeight_le_one`.

## References

* Bikram Das, Atanu Manna, *On the improvements of Hardy and Copson inequalities*,
  arXiv:2209.02612 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset
open scoped BigOperators

namespace SequenceSpace

private lemma sum_Icc_one_eq_sum_range_fkp {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ n ∈ Finset.range N, f (n + 1) :=
  (Finset.sum_bij (fun n _ ↦ n + 1)
    (fun _ hn ↦ by rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun n hn ↦ ⟨n - 1, by rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega,
      by rw [Finset.mem_Icc] at hn; omega⟩)
    (fun _ _ ↦ rfl)).symm

private lemma finsupp_eq_zero_of_sup_lt_fkp {𝕜 : Type*} [Zero 𝕜] (φ : ℕ →₀ 𝕜) {n : ℕ}
    (hn : φ.support.sup id < n) : φ n = 0 := by
  by_contra hne
  have hle : n ≤ φ.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 hne)
  omega

/-! ### Section 1: FKP weight definition and `p = 2` specialization -/

section DefinitionAndBase

/-- Fischer–Keller–Pogorzelski improved discrete $p$-Hardy weight
`w_n(p) = (1 - ((n - 1) / n)^((p - 1)/p))^(p - 1) - (((n + 1) / n)^((p - 1)/p) - 1)^(p - 1)`
for `n ≥ 1` (and `0` at `n = 0`). -/
noncomputable def fkpHardyWeight (p : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else (1 - (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ ((p - 1) / p)) ^ (p - 1) -
    ((((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ ((p - 1) / p) - 1) ^ (p - 1)

theorem fkpHardyWeight_def (p : ℝ) (n : ℕ) :
    fkpHardyWeight p n =
      if n = 0 then 0
      else (1 - (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ ((p - 1) / p)) ^ (p - 1) -
        ((((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ ((p - 1) / p) - 1) ^ (p - 1) :=
  (rfl)

@[simp]
theorem fkpHardyWeight_zero (p : ℝ) : fkpHardyWeight p 0 = 0 := (rfl)

theorem fkpHardyWeight_apply {p : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    fkpHardyWeight p n =
      (1 - (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ ((p - 1) / p)) ^ (p - 1) -
        ((((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ ((p - 1) / p) - 1) ^ (p - 1) := by
  simp [fkpHardyWeight, show n ≠ 0 by omega]

theorem fkpHardyWeight_one {p : ℝ} (hp : 1 < p) :
    fkpHardyWeight p 1 = 1 - ((2 : ℝ) ^ ((p - 1) / p) - 1) ^ (p - 1) := by
  have ha0 : (p - 1) / p ≠ 0 := div_ne_zero (by linarith) (by linarith)
  simp only [fkpHardyWeight, one_ne_zero, ↓reduceIte, Nat.sub_self, Nat.cast_zero,
    Real.zero_rpow ha0, sub_zero, Real.one_rpow, Nat.cast_one, div_one, Nat.reduceAdd,
    Nat.cast_ofNat]

/-- At `p = 2` and `n ≥ 1`, `fkpHardyWeight 2 n = 2 - √(1 - 1/n) - √(1 + 1/n)`. -/
theorem fkpHardyWeight_two {n : ℕ} (hn : 1 ≤ n) :
    fkpHardyWeight 2 n = 2 - Real.sqrt (1 - 1 / (n : ℝ)) - Real.sqrt (1 + 1 / (n : ℝ)) := by
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have h1 : (((n - 1 : ℕ) : ℝ) / (n : ℝ)) = 1 - 1 / (n : ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_one]; field_simp [hn_pos.ne']
  have h2 : (((n + 1 : ℕ) : ℝ) / (n : ℝ)) = 1 + 1 / (n : ℝ) := by
    push_cast; field_simp [hn_pos.ne']
  rw [fkpHardyWeight_apply hn, show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num,
    show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_one, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow, h1, h2]
  ring

end DefinitionAndBase

/-! ### Section 2: Discrete $\ell^p$-Picone inequality and finite-horizon FKP Hardy -/

section DiscreteFKPHardy

/-- **Discrete $\ell^p$-Picone inequality**: for `p > 1`, `0 < u < v`, and `x, y ≥ 0`,
`(1 - u / v) ^ (p - 1) * x ^ p - (v / u - 1) ^ (p - 1) * y ^ p ≤ |x - y| ^ p`. -/
theorem discrete_lp_picone_le {p u v x y : ℝ} (hp : 1 < p) (hu : 0 < u) (huv : u < v)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (1 - u / v) ^ (p - 1) * x ^ p - (v / u - 1) ^ (p - 1) * y ^ p ≤ |x - y| ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hv : 0 < v := hu.trans huv
  let t : ℝ := u / v
  have ht0 : 0 < t := div_pos hu hv
  have ht1 : t < 1 := (div_lt_one hv).2 huv
  have ht_sub : 0 < 1 - t := sub_pos.2 ht1
  have hvu_sub : v / u - 1 = (1 - t) / t := by
    dsimp [t]; field_simp [hu.ne', hv.ne']
  change (1 - t) ^ (p - 1) * x ^ p - (v / u - 1) ^ (p - 1) * y ^ p ≤ |x - y| ^ p
  rw [hvu_sub]
  rcases hy.eq_or_lt with rfl | hy_pos
  · simp only [Real.zero_rpow hp0.ne', mul_zero, sub_zero]
    have hpow_le : (1 - t) ^ (p - 1) ≤ 1 :=
      Real.rpow_le_one ht_sub.le (by linarith) hp1.le
    calc (1 - t) ^ (p - 1) * x ^ p
        ≤ 1 * x ^ p := mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hx p)
      _ = |x| ^ p := by rw [one_mul, abs_of_nonneg hx]
  · let z : ℝ := x / y
    have hz0 : 0 ≤ z := div_nonneg hx hy_pos.le
    have hx_eq : x = y * z := by dsimp [z]; field_simp [hy_pos.ne']
    have h_scaled : (1 - t) ^ (p - 1) * z ^ p - ((1 - t) / t) ^ (p - 1) ≤ |z - 1| ^ p := by
      rcases le_or_gt z 1 with hz1 | hz1
      · have hzpow : z ^ p ≤ 1 := Real.rpow_le_one hz0 hz1 hp0.le
        have h1 : (1 - t) ^ (p - 1) * z ^ p ≤ (1 - t) ^ (p - 1) := by
          simpa using mul_le_mul_of_nonneg_left hzpow (Real.rpow_nonneg ht_sub.le (p - 1))
        have hfrac : 1 - t ≤ (1 - t) / t := le_div_self ht_sub.le ht0 ht1.le
        have h2 : (1 - t) ^ (p - 1) ≤ ((1 - t) / t) ^ (p - 1) :=
          Real.rpow_le_rpow ht_sub.le hfrac hp1.le
        have hle0 : (1 - t) ^ (p - 1) * z ^ p - ((1 - t) / t) ^ (p - 1) ≤ 0 := by linarith
        exact hle0.trans (Real.rpow_nonneg (abs_nonneg _) p)
      · have hz_sub : 0 ≤ z - 1 := sub_nonneg.2 hz1.le
        have hconv := (convexOn_rpow hp.le).2
          (show (z - 1) / (1 - t) ∈ Set.Ici (0 : ℝ) from div_nonneg hz_sub ht_sub.le)
          (show (1 / t) ∈ Set.Ici (0 : ℝ) from one_div_nonneg.2 ht0.le)
          ht_sub.le ht0.le (by ring)
        have hlin : (1 - t) • ((z - 1) / (1 - t)) + t • (1 / t) = z := by
          simp only [smul_eq_mul]
          field_simp [ht_sub.ne', ht0.ne']; ring
        rw [hlin] at hconv
        dsimp only at hconv
        have hpow_z : z ^ p ≤ (1 - t) ^ (1 - p) * (z - 1) ^ p + t ^ (1 - p) := by
          refine hconv.trans_eq ?_
          rw [smul_eq_mul, smul_eq_mul, Real.div_rpow hz_sub ht_sub.le,
            Real.div_rpow zero_le_one ht0.le, Real.one_rpow]
          have hd1 : (1 - t) * ((z - 1) ^ p / (1 - t) ^ p) = (1 - t) ^ (1 - p) * (z - 1) ^ p := by
            rw [mul_div_assoc', div_eq_mul_inv, Real.rpow_sub ht_sub, Real.rpow_one,
              div_eq_mul_inv]
            ring
          have hd2 : t * (1 / t ^ p) = t ^ (1 - p) := by
            rw [mul_one_div, Real.rpow_sub ht0, Real.rpow_one, div_eq_mul_inv]
          rw [hd1, hd2]
        have hmul := mul_le_mul_of_nonneg_left hpow_z (Real.rpow_nonneg ht_sub.le (p - 1))
        have hprod1 : (1 - t) ^ (p - 1) * ((1 - t) ^ (1 - p) * (z - 1) ^ p) = (z - 1) ^ p := by
          rw [← mul_assoc, ← Real.rpow_add ht_sub, show (p - 1) + (1 - p) = 0 by ring,
            Real.rpow_zero, one_mul]
        have hprod2 : (1 - t) ^ (p - 1) * t ^ (1 - p) = ((1 - t) / t) ^ (p - 1) := by
          rw [Real.div_rpow ht_sub.le ht0.le, div_eq_mul_inv, ← Real.rpow_neg ht0.le,
            show -(p - 1) = 1 - p by ring]
        rw [mul_add, hprod1, hprod2] at hmul
        rw [abs_of_nonneg hz_sub]
        linarith
    have hyp_pos : 0 < y ^ p := Real.rpow_pos_of_pos hy_pos p
    have hmul_y := mul_le_mul_of_nonneg_right h_scaled hyp_pos.le
    rw [sub_mul] at hmul_y
    calc (1 - t) ^ (p - 1) * x ^ p - ((1 - t) / t) ^ (p - 1) * y ^ p
        = (1 - t) ^ (p - 1) * z ^ p * y ^ p - ((1 - t) / t) ^ (p - 1) * y ^ p := by
            congr 1; rw [hx_eq, Real.mul_rpow hy_pos.le hz0, mul_comm (y ^ p) (z ^ p), mul_assoc]
      _ ≤ |z - 1| ^ p * y ^ p := hmul_y
      _ = |x - y| ^ p := by
            rw [← Real.mul_rpow (abs_nonneg _) hy_pos.le,
              show |z - 1| * y = |x - y| by
                rw [← abs_of_pos hy_pos, ← abs_mul, abs_of_pos hy_pos, sub_mul, one_mul,
                  show z * y = x by dsimp [z]; field_simp [hy_pos.ne']]]

/-- **Finite-horizon Fischer–Keller–Pogorzelski inequality**: for `p > 1` and any `A : ℕ → 𝕜` with
`A 0 = 0`, `∑ n ∈ Icc 1 N, fkpHardyWeight p n * ‖A n‖^p ≤ ∑ n ∈ Icc 1 N, ‖A n - A (n - 1)‖^p`. -/
theorem discrete_fkp_hardy_finset {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} (hp : 1 < p)
    {A : ℕ → 𝕜} (hA0 : A 0 = 0) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, fkpHardyWeight p n * ‖A n‖ ^ p ≤
      ∑ n ∈ Finset.Icc 1 N, ‖A n - A (n - 1)‖ ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  let a : ℝ := (p - 1) / p
  have ha0 : 0 < a := div_pos hp1 hp0
  let B : ℕ → ℝ := fun n ↦
    if n = 0 then 0
    else ((((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ a - 1) ^ (p - 1) * ‖A n‖ ^ p
  have hB0 : B 0 = 0 := by simp [B]
  have hBN_nonneg : 0 ≤ B N := by
    dsimp [B]
    split_ifs with hN0
    · exact le_rfl
    · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
      have hratio : 1 ≤ ((N + 1 : ℕ) : ℝ) / (N : ℝ) :=
        (one_le_div hN_pos).2 (by push_cast; linarith)
      have hpow1 : 1 ≤ (((N + 1 : ℕ) : ℝ) / (N : ℝ)) ^ a := Real.one_le_rpow hratio ha0.le
      exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.2 hpow1) (p - 1))
        (Real.rpow_nonneg (norm_nonneg _) p)
  have hstep : ∀ n ∈ Finset.Icc 1 N,
      fkpHardyWeight p n * ‖A n‖ ^ p ≤ ‖A n - A (n - 1)‖ ^ p + (B (n - 1) - B n) := fun n hn ↦ by
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    rcases eq_or_lt_of_le hn1 with rfl | hn2
    · rw [fkpHardyWeight_one hp]
      have hB1 : B 1 = ((2 : ℝ) ^ a - 1) ^ (p - 1) * ‖A 1‖ ^ p := by
        simp [B]; norm_num
      rw [hB0, zero_sub, hB1, Nat.sub_self, hA0, sub_zero]
      dsimp [a]; ring_nf; exact le_rfl
    · have hn_sub : 1 ≤ n - 1 := by omega
      have hu : 0 < ((n - 1 : ℕ) : ℝ) ^ a := Real.rpow_pos_of_pos (Nat.cast_pos.2 hn_sub) a
      have huv : ((n - 1 : ℕ) : ℝ) ^ a < (n : ℝ) ^ a :=
        Real.rpow_lt_rpow (Nat.cast_nonneg _) (by
          rw [Nat.cast_sub hn1, Nat.cast_one]; linarith) ha0
      have hpic := discrete_lp_picone_le hp hu huv (norm_nonneg (A n)) (norm_nonneg (A (n - 1)))
      have hsub1 : (1 - ((n - 1 : ℕ) : ℝ) ^ a / (n : ℝ) ^ a) ^ (p - 1) =
          (1 - (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ a) ^ (p - 1) := by
        rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      have hsub2 : ((n : ℝ) ^ a / ((n - 1 : ℕ) : ℝ) ^ a - 1) ^ (p - 1) =
          (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ a - 1) ^ (p - 1) := by
        rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      have hBn1 : B (n - 1) =
          (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ a - 1) ^ (p - 1) * ‖A (n - 1)‖ ^ p := by
        simp only [B, show n - 1 ≠ 0 by omega, ↓reduceIte]
        rw [Nat.sub_add_cancel hn1]
      have hBn : B n =
          ((((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ a - 1) ^ (p - 1) * ‖A n‖ ^ p := by
        simp [B, show n ≠ 0 by omega]
      have hnorm_le : |‖A n‖ - ‖A (n - 1)‖| ^ p ≤ ‖A n - A (n - 1)‖ ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) (abs_norm_sub_norm_le (A n) (A (n - 1))) hp0.le
      rw [hsub1, hsub2, ← hBn1] at hpic
      rw [fkpHardyWeight_apply hn1, sub_mul, hBn]
      linarith [hpic, hnorm_le]
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, sum_Icc_one_eq_sum_range_fkp (fun k ↦ B (k - 1) - B k) N] at hsum
  have hteles : ∑ n ∈ Finset.range N, (B (n + 1 - 1) - B (n + 1)) = B 0 - B N := by
    simpa only [Nat.add_sub_cancel] using Finset.sum_range_sub' B N
  rw [hteles, hB0, zero_sub] at hsum
  linarith

/-- **Fischer–Keller–Pogorzelski inequality on `ℕ →₀ 𝕜`**: for `p > 1` and `A : ℕ →₀ 𝕜` with
`A 0 = 0`, `∑' n, fkpHardyWeight p (n + 1) * ‖A (n + 1)‖^p ≤ ∑' n, ‖A (n + 1) - A n‖^p`. -/
theorem discrete_fkp_hardy_finsupp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} (hp : 1 < p)
    {A : ℕ →₀ 𝕜} (hA0 : A 0 = 0) :
    ∑' n : ℕ, fkpHardyWeight p (n + 1) * ‖A (n + 1)‖ ^ p ≤
      ∑' n : ℕ, ‖A (n + 1) - A n‖ ^ p := by
  have hp0 : 0 < p := by linarith
  let N : ℕ := A.support.sup id + 1
  have hzero1 : ∀ n ∉ Finset.range N, fkpHardyWeight p (n + 1) * ‖A (n + 1)‖ ^ p = 0 :=
    fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      simp [finsupp_eq_zero_of_sup_lt_fkp A (by omega : A.support.sup id < n + 1), hp0.ne']
  have hzero2 : ∀ n ∉ Finset.range N, ‖A (n + 1) - A n‖ ^ p = 0 := fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn
    simp [finsupp_eq_zero_of_sup_lt_fkp A (by omega : A.support.sup id < n + 1),
      finsupp_eq_zero_of_sup_lt_fkp A (by omega : A.support.sup id < n), hp0.ne']
  have hrhs_icc : ∑ n ∈ Finset.range N, ‖A (n + 1) - A n‖ ^ p =
      ∑ k ∈ Finset.Icc 1 N, ‖A k - A (k - 1)‖ ^ p := by
    rw [sum_Icc_one_eq_sum_range_fkp (fun k ↦ ‖A k - A (k - 1)‖ ^ p) N]
    exact Finset.sum_congr rfl fun n _ ↦ by simp only [Nat.add_sub_cancel]
  rw [tsum_eq_sum hzero1, tsum_eq_sum hzero2,
    ← sum_Icc_one_eq_sum_range_fkp (fun k ↦ fkpHardyWeight p k * ‖A k‖ ^ p) N, hrhs_icc]
  exact discrete_fkp_hardy_finset hp hA0 N

end DiscreteFKPHardy

/-! ### Section 3: Pointwise strict bound `((p - 1) / p)^p / n^p < fkpHardyWeight p n` -/

section PointwiseLowerBound

private lemma fkp_weight_one_gt {p : ℝ} (hp : 1 < p) :
    ((p - 1) / p) ^ p < fkpHardyWeight p 1 := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  let a : ℝ := (p - 1) / p
  let u : ℝ := 1 / p
  have ha0 : 0 < a := div_pos hp1 hp0
  have hu0 : 0 < u := one_div_pos.2 hp0
  have hau : a + u = 1 := by dsimp [a, u]; field_simp [hp0.ne']; ring
  have h2a : (2 : ℝ) ^ a < 1 + a := by
    have h := (Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos (w₁ := a) (w₂ := u)
      (p₁ := (2 : ℝ)) (p₂ := (1 : ℝ)) ha0 hu0 (by norm_num) zero_le_one hau).2 (by norm_num)
    rw [Real.one_rpow, mul_one] at h
    linarith
  have h2a_sub0 : 0 < (2 : ℝ) ^ a - 1 := sub_pos.2 (Real.one_lt_rpow (by norm_num) ha0)
  have hpow1 : ((2 : ℝ) ^ a - 1) ^ (p - 1) < a ^ (p - 1) :=
    Real.rpow_lt_rpow h2a_sub0.le (by linarith) hp1
  have hu_sum : u + (1 - u) = 1 := by ring
  have hu_lt : u * (2 - u) + (1 - u) * (1 - u) = 1 := by ring
  have h1ua : 1 - u = a := by dsimp [a, u]; field_simp [hp0.ne']
  have hu1 : u < 1 := (div_lt_one hp0).2 hp
  have h1u_pos : 0 < 1 - u := by linarith
  have h2u_pos : 0 < 2 - u := by linarith
  have hprod_lt : (2 - u) ^ u * (1 - u) ^ (1 - u) < 1 := by
    have h := (Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos (w₁ := u) (w₂ := 1 - u)
      (p₁ := 2 - u) (p₂ := 1 - u) hu0 h1u_pos h2u_pos.le h1u_pos.le hu_sum).2 (by linarith)
    exact h.trans_eq hu_lt
  have hrpow_p : ((2 - u) ^ u * (1 - u) ^ (1 - u)) ^ p < 1 := by
    have hnn : 0 ≤ (2 - u) ^ u * (1 - u) ^ (1 - u) :=
      mul_nonneg (Real.rpow_nonneg h2u_pos.le u) (Real.rpow_nonneg h1u_pos.le (1 - u))
    simpa [Real.one_rpow] using Real.rpow_lt_rpow hnn hprod_lt hp0
  have hsimp : ((2 - u) ^ u * (1 - u) ^ (1 - u)) ^ p = (1 + a) * a ^ (p - 1) := by
    have h2ua : 2 - u = 1 + a := by linarith
    rw [h1ua, h2ua, Real.mul_rpow (by positivity) (Real.rpow_nonneg ha0.le a),
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + a),
      ← Real.rpow_mul ha0.le,
      show u * p = 1 by dsimp [u]; field_simp [hp0.ne'],
      show a * p = p - 1 by dsimp [a]; field_simp [hp0.ne'],
      Real.rpow_one]
  have ha_sum : a ^ p + a ^ (p - 1) < 1 := by
    have hap : a * a ^ (p - 1) = a ^ p := by
      rw [← Real.rpow_one_add' ha0.le (by linarith : 1 + (p - 1) ≠ 0)]
      congr 1; ring
    rw [hsimp] at hrpow_p
    linarith [hap]
  rw [fkpHardyWeight_one hp]
  change a ^ p < 1 - ((2 : ℝ) ^ a - 1) ^ (p - 1)
  linarith

private lemma fkp_compare_aux {a x : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hx_lo : -(1 / 2 : ℝ) ≤ x) (hx_hi : x ≤ 1 / 2) (hx0 : x ≠ 0) :
    (1 + x) ^ a < 1 + a * x * (1 + ((5 - a) / 6) * x) ^ (-(3 * (1 - a) / (5 - a))) := by
  let c : ℝ := (5 - a) / 6
  let d : ℝ := (1 + a) / 3
  let v : ℝ := 3 * (1 - a) / (5 - a)
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hc_lt : c < 1 := by dsimp [c]; linarith
  have h1c : ∀ y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), 0 < 1 + c * y := fun y hy ↦ by
    nlinarith [hy.1, hy.2, hc_pos, hc_lt]
  have h1d : ∀ y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), 0 < 1 + d * y := fun y hy ↦ by
    dsimp [d]; nlinarith [hy.1, hy.2, ha0, ha1]
  have h1x : ∀ y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), 0 < 1 + y := fun y hy ↦ by
    linarith [hy.1]
  have hvc : (v + 1) * c = 2 * (2 - a) / 3 := by
    dsimp [v, c]
    have h5 : (5 : ℝ) - a ≠ 0 := by linarith
    field_simp [h5]; ring
  let L : ℝ → ℝ := fun y ↦ -(v + 1) * Real.log (1 + c * y) +
    Real.log (1 + d * y) + (1 - a) * Real.log (1 + y)
  let Lp : ℝ → ℝ := fun y ↦ (1 + a) * (2 - a) * (1 - a) * y ^ 2 /
    (18 * (1 + c * y) * (1 + d * y) * (1 + y))
  have hL_deriv : ∀ y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt L (Lp y) y := fun y hy ↦ by
    have hcy : 1 + c * y ≠ 0 := (h1c y hy).ne'
    have hdy : 1 + d * y ≠ 0 := (h1d y hy).ne'
    have hxy : 1 + y ≠ 0 := (h1x y hy).ne'
    have h1 : HasDerivAt (fun t ↦ 1 + c * t) c y :=
      (((hasDerivAt_id' y).const_mul c).const_add (1 : ℝ)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t ↦ 1 + d * t) d y :=
      (((hasDerivAt_id' y).const_mul d).const_add (1 : ℝ)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun t ↦ 1 + t) 1 y := (hasDerivAt_id' y).const_add (1 : ℝ)
    have hl1 : HasDerivAt (fun t ↦ -(v + 1) * Real.log (1 + c * t))
        (-(v + 1) * (c / (1 + c * y))) y :=
      (h1.log hcy).const_mul (-(v + 1))
    have hl2 : HasDerivAt (fun t ↦ Real.log (1 + d * t)) (d / (1 + d * y)) y := h2.log hdy
    have hl3 : HasDerivAt (fun t ↦ (1 - a) * Real.log (1 + t)) ((1 - a) * (1 / (1 + y))) y :=
      (h3.log hxy).const_mul (1 - a)
    refine ((hl1.add hl2).add hl3).congr_deriv ?_
    dsimp [Lp]
    rw [show -(v + 1) * (c / (1 + c * y)) = -((v + 1) * c) / (1 + c * y) by ring, hvc]
    have hden : 18 * (1 + c * y) * (1 + d * y) * (1 + y) ≠ 0 := by
      have hcy0 : 0 < 1 + c * y := h1c y hy
      have hdy0 : 0 < 1 + d * y := h1d y hy
      have hxy0 : 0 < 1 + y := h1x y hy
      positivity
    rw [eq_div_iff hden, add_mul, add_mul]
    have h1' : (-(2 * (2 - a) / 3) / (1 + c * y)) *
        (18 * (1 + c * y) * (1 + d * y) * (1 + y)) =
        -(12 * (2 - a) * (1 + d * y) * (1 + y)) := by
      calc (-(2 * (2 - a) / 3) / (1 + c * y)) *
            (18 * (1 + c * y) * (1 + d * y) * (1 + y))
          = -(12 * (2 - a) * (1 + d * y) * (1 + y)) * ((1 + c * y) / (1 + c * y)) := by ring
        _ = -(12 * (2 - a) * (1 + d * y) * (1 + y)) := by rw [div_self hcy, mul_one]
    have h2' : (d / (1 + d * y)) * (18 * (1 + c * y) * (1 + d * y) * (1 + y)) =
        18 * d * (1 + c * y) * (1 + y) := by
      calc (d / (1 + d * y)) * (18 * (1 + c * y) * (1 + d * y) * (1 + y))
          = 18 * d * (1 + c * y) * (1 + y) * ((1 + d * y) / (1 + d * y)) := by ring
        _ = 18 * d * (1 + c * y) * (1 + y) := by rw [div_self hdy, mul_one]
    have h3' : ((1 - a) * (1 / (1 + y))) * (18 * (1 + c * y) * (1 + d * y) * (1 + y)) =
        18 * (1 - a) * (1 + c * y) * (1 + d * y) := by
      calc ((1 - a) * (1 / (1 + y))) * (18 * (1 + c * y) * (1 + d * y) * (1 + y))
          = 18 * (1 - a) * (1 + c * y) * (1 + d * y) * ((1 + y) / (1 + y)) := by ring
        _ = 18 * (1 - a) * (1 + c * y) * (1 + d * y) := by rw [div_self hxy, mul_one]
    rw [h1', h2', h3']
    dsimp [c, d]
    ring
  have hL0 : L 0 = 0 := by simp [L]
  let Phi : ℝ → ℝ := fun y ↦ 1 + a * y * (1 + c * y) ^ (-v) - (1 + y) ^ a
  let Phip : ℝ → ℝ := fun y ↦ a * ((1 + c * y) ^ (-(v + 1)) * (1 + d * y) - (1 + y) ^ (a - 1))
  have hPhi_deriv : ∀ y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt Phi (Phip y) y :=
    fun y hy ↦ by
      have hcy : 0 < 1 + c * y := h1c y hy
      have hxy : 0 < 1 + y := h1x y hy
      have hc_der : HasDerivAt (fun t ↦ 1 + c * t) c y :=
        (((hasDerivAt_id' y).const_mul c).const_add (1 : ℝ)).congr_deriv (by ring)
      have hx_der : HasDerivAt (fun t ↦ 1 + t) 1 y := (hasDerivAt_id' y).const_add (1 : ℝ)
      have hpow1 : HasDerivAt (fun t ↦ (1 + c * t) ^ (-v))
          ((-v) * (1 + c * y) ^ (-v - 1) * c) y :=
        (hc_der.rpow_const (Or.inl hcy.ne')).congr_deriv (by ring)
      have hmul : HasDerivAt (fun t ↦ (a * t) * (1 + c * t) ^ (-v))
          (a * (1 + c * y) ^ (-v) + (a * y) * ((-v) * (1 + c * y) ^ (-v - 1) * c)) y :=
        ((((hasDerivAt_id' y).const_mul a).congr_deriv (by ring)).mul hpow1)
      have hpow2 : HasDerivAt (fun t ↦ (1 + t) ^ a) (a * (1 + y) ^ (a - 1) * 1) y :=
        (hx_der.rpow_const (Or.inl hxy.ne')).congr_deriv (by ring)
      refine (((hasDerivAt_const y (1 : ℝ)).add hmul).sub hpow2).congr_deriv ?_
      have hcv : c - c * v = d := by
        dsimp [c, d, v]
        have h5 : (5 : ℝ) - a ≠ 0 := by linarith
        field_simp [h5]; ring
      have hsplit : (1 + c * y) ^ (-v) = (1 + c * y) ^ (-(v + 1)) * (1 + c * y) := by
        rw [← Real.rpow_add_one hcy.ne']
        congr 1; ring
      dsimp [Phip]
      rw [zero_add, show -v - 1 = -(v + 1) by ring, hsplit]
      calc a * ((1 + c * y) ^ (-(v + 1)) * (1 + c * y)) +
            a * y * (-v * (1 + c * y) ^ (-(v + 1)) * c) - a * (1 + y) ^ (a - 1) * 1
          = a * ((1 + c * y) ^ (-(v + 1)) * (1 + (c - c * v) * y) - (1 + y) ^ (a - 1)) := by
              ring
        _ = a * ((1 + c * y) ^ (-(v + 1)) * (1 + d * y) - (1 + y) ^ (a - 1)) := by rw [hcv]
  have hPhi0 : Phi 0 = 0 := by simp [Phi]
  have hPhi_diff_id : ∀ y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), y ≠ 0 →
      0 < y * Phip y := fun y hy hy0 ↦ by
    have hcy : 0 < 1 + c * y := h1c y hy
    have hdy : 0 < 1 + d * y := h1d y hy
    have hxy : 0 < 1 + y := h1x y hy
    have hexp_L : Real.exp (L y) =
        (1 + c * y) ^ (-(v + 1)) * (1 + d * y) * (1 + y) ^ (1 - a) := by
      rw [Real.rpow_def_of_pos hcy, Real.rpow_def_of_pos hxy, ← Real.exp_log hdy,
        ← Real.exp_add, ← Real.exp_add]
      congr 1; dsimp [L]; ring
    have hPhip_fac : Phip y =
        a * (1 + y) ^ (a - 1) * (Real.exp (L y) - 1) := by
      have h1y_prod : (1 + y) ^ (a - 1) * (1 + y) ^ (1 - a) = 1 := by
        rw [← Real.rpow_add hxy, show (a - 1) + (1 - a) = 0 by ring, Real.rpow_zero]
      calc Phip y
          = a * ((1 + c * y) ^ (-(v + 1)) * (1 + d * y) - (1 + y) ^ (a - 1)) := rfl
        _ = a * ((1 + c * y) ^ (-(v + 1)) * (1 + d * y) *
              ((1 + y) ^ (a - 1) * (1 + y) ^ (1 - a)) - (1 + y) ^ (a - 1)) := by
              rw [h1y_prod, mul_one]
        _ = a * (1 + y) ^ (a - 1) *
              ((1 + c * y) ^ (-(v + 1)) * (1 + d * y) * (1 + y) ^ (1 - a) - 1) := by ring
        _ = a * (1 + y) ^ (a - 1) * (Real.exp (L y) - 1) := by rw [hexp_L]
    have hL_sign : 0 < y * L y := by
      rcases lt_or_gt_of_ne hy0 with hy_neg | hy_pos
      · have hcont : ContinuousOn L (Set.Icc y 0) := fun z hz ↦
          (hL_deriv z ⟨hy.1.trans hz.1, hz.2.trans (by norm_num)⟩).continuousAt.continuousWithinAt
        have hdiff : ∀ z ∈ Set.Ioo y 0, HasDerivAt L (Lp z) z := fun z hz ↦
          hL_deriv z ⟨hy.1.trans hz.1.le, hz.2.le.trans (by norm_num)⟩
        obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope L Lp hy_neg hcont hdiff
        have hLp_pos : 0 < Lp ξ := by
          dsimp [Lp]
          have hξ_mem : ξ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) :=
            ⟨hy.1.trans hξ.1.le, hξ.2.le.trans (by norm_num)⟩
          have hden : 0 < 18 * (1 + c * ξ) * (1 + d * ξ) * (1 + ξ) :=
            mul_pos (mul_pos (mul_pos (by norm_num) (h1c ξ hξ_mem)) (h1d ξ hξ_mem))
              (h1x ξ hξ_mem)
          have hnum : 0 < (1 + a) * (2 - a) * (1 - a) * ξ ^ 2 :=
            mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
              (sq_pos_of_ne_zero hξ.2.ne)
          exact div_pos hnum hden
        rw [hL0, zero_sub, eq_div_iff (sub_ne_zero.2 hy_neg.ne')] at heq
        have hLy : L y = Lp ξ * y := by linarith
        rw [hLy]
        exact mul_pos hLp_pos (sq_pos_of_ne_zero hy0) |> fun h ↦ by linarith [h]
      · have hcont : ContinuousOn L (Set.Icc 0 y) := fun z hz ↦
          (hL_deriv z ⟨(by norm_num : -(1 / 2 : ℝ) ≤ 0).trans hz.1,
            hz.2.trans hy.2⟩).continuousAt.continuousWithinAt
        have hdiff : ∀ z ∈ Set.Ioo 0 y, HasDerivAt L (Lp z) z := fun z hz ↦
          hL_deriv z ⟨(by norm_num : -(1 / 2 : ℝ) ≤ 0).trans hz.1.le, hz.2.le.trans hy.2⟩
        obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope L Lp hy_pos hcont hdiff
        have hLp_pos : 0 < Lp ξ := by
          dsimp [Lp]
          have hξ_mem : ξ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) :=
            ⟨(by norm_num : -(1 / 2 : ℝ) ≤ 0).trans hξ.1.le, hξ.2.le.trans hy.2⟩
          have hden : 0 < 18 * (1 + c * ξ) * (1 + d * ξ) * (1 + ξ) :=
            mul_pos (mul_pos (mul_pos (by norm_num) (h1c ξ hξ_mem)) (h1d ξ hξ_mem))
              (h1x ξ hξ_mem)
          have hnum : 0 < (1 + a) * (2 - a) * (1 - a) * ξ ^ 2 :=
            mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
              (sq_pos_of_ne_zero hξ.1.ne')
          exact div_pos hnum hden
        rw [hL0, sub_zero, sub_zero, eq_div_iff hy_pos.ne'] at heq
        have hLy : L y = Lp ξ * y := by linarith
        rw [hLy, ← mul_assoc, mul_comm y (Lp ξ), mul_assoc, ← sq]
        exact mul_pos hLp_pos (sq_pos_of_pos hy_pos)
    have hcoeff : 0 < a * (1 + y) ^ (a - 1) := mul_pos ha0 (Real.rpow_pos_of_pos hxy _)
    rw [hPhip_fac]
    rcases lt_or_gt_of_ne hy0 with hy_neg | hy_pos
    · have hL_neg : L y < 0 := by nlinarith
      have hexp_lt : Real.exp (L y) < 1 := Real.exp_lt_one_iff.2 hL_neg
      exact mul_pos_of_neg_of_neg hy_neg (mul_neg_of_pos_of_neg hcoeff (sub_neg.2 hexp_lt))
    · have hL_pos : 0 < L y := by nlinarith
      have hexp_gt : 1 < Real.exp (L y) := Real.one_lt_exp_iff.2 hL_pos
      exact mul_pos hy_pos (mul_pos hcoeff (sub_pos.2 hexp_gt))
  have hPhi_pos : 0 < Phi x := by
    rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
    · have hcont : ContinuousOn Phi (Set.Icc x 0) := fun z hz ↦
        (hPhi_deriv z ⟨hx_lo.trans hz.1, hz.2.trans (by norm_num)⟩).continuousAt.continuousWithinAt
      have hdiff : ∀ z ∈ Set.Ioo x 0, HasDerivAt Phi (Phip z) z := fun z hz ↦
        hPhi_deriv z ⟨hx_lo.trans hz.1.le, hz.2.le.trans (by norm_num)⟩
      obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope Phi Phip hx_neg hcont hdiff
      have hξ_mem : ξ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) :=
        ⟨hx_lo.trans hξ.1.le, hξ.2.le.trans (by norm_num)⟩
      have hprod := hPhi_diff_id ξ hξ_mem hξ.2.ne
      have hPhip_neg : Phip ξ < 0 := by nlinarith [hξ.2]
      rw [hPhi0, zero_sub, eq_div_iff (sub_ne_zero.2 hx_neg.ne')] at heq
      nlinarith
    · have hcont : ContinuousOn Phi (Set.Icc 0 x) := fun z hz ↦
        (hPhi_deriv z ⟨(by norm_num : -(1 / 2 : ℝ) ≤ 0).trans hz.1,
          hz.2.trans hx_hi⟩).continuousAt.continuousWithinAt
      have hdiff : ∀ z ∈ Set.Ioo 0 x, HasDerivAt Phi (Phip z) z := fun z hz ↦
        hPhi_deriv z ⟨(by norm_num : -(1 / 2 : ℝ) ≤ 0).trans hz.1.le, hz.2.le.trans hx_hi⟩
      obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope Phi Phip hx_pos hcont hdiff
      have hξ_mem : ξ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) :=
        ⟨(by norm_num : -(1 / 2 : ℝ) ≤ 0).trans hξ.1.le, hξ.2.le.trans hx_hi⟩
      have hprod := hPhi_diff_id ξ hξ_mem hξ.1.ne'
      have hPhip_pos : 0 < Phip ξ := by nlinarith [hξ.1]
      rw [hPhi0, sub_zero, sub_zero, eq_div_iff hx_pos.ne'] at heq
      nlinarith
  change 0 < 1 + a * x * (1 + c * x) ^ (-v) - (1 + x) ^ a at hPhi_pos
  linarith

private lemma rpow_neg_diff_gt {r u : ℝ} (hr0 : 0 < r) (hu0 : 0 < u) (hu1 : u ≤ 1 / 2) :
    2 * r * u < (1 - u) ^ (-r) - (1 + u) ^ (-r) := by
  let f : ℝ → ℝ := fun s ↦ (1 - s) ^ (-r) - (1 + s) ^ (-r) - 2 * r * s
  let f1 : ℝ → ℝ := fun s ↦ r * ((1 - s) ^ (-(r + 1)) + (1 + s) ^ (-(r + 1)) - 2)
  have hf_deriv : ∀ s ∈ Set.Icc (0 : ℝ) u, HasDerivAt f (f1 s) s := fun s hs ↦ by
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    have hs2 : 0 < 1 + s := by linarith [hs.1]
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s :=
      ((hasDerivAt_id' s).const_sub (1 : ℝ)).congr_deriv (by simp)
    have hadd : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 s := (hasDerivAt_id' s).const_add (1 : ℝ)
    have hd1 : HasDerivAt (fun t ↦ (1 - t) ^ (-r)) ((-r) * (1 - s) ^ (-r - 1) * (-1)) s :=
      (hsub.rpow_const (Or.inl hs1.ne')).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t ↦ (1 + t) ^ (-r)) ((-r) * (1 + s) ^ (-r - 1) * 1) s :=
      (hadd.rpow_const (Or.inl hs2.ne')).congr_deriv (by ring)
    have hd3 : HasDerivAt (fun t ↦ 2 * r * t) (2 * r) s :=
      ((hasDerivAt_id' s).const_mul (2 * r)).congr_deriv (by ring)
    refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
    dsimp [f1]
    rw [show -r - 1 = -(r + 1) by ring]; ring
  have hf1_pos : ∀ s ∈ Set.Ioo (0 : ℝ) u, 0 < f1 s := fun s hs ↦ by
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    have hs2 : 0 < 1 + s := by linarith [hs.1]
    have hprod_pos : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hprod_lt : 1 - s ^ 2 < 1 := by nlinarith [hs.1]
    have hexp : 1 < (1 - s ^ 2) ^ (-(r + 1)) := by
      simpa using Real.rpow_lt_rpow_of_exponent_gt hprod_pos hprod_lt (by linarith : -(r + 1) < 0)
    have hmul : (1 - s) ^ (-(r + 1)) * (1 + s) ^ (-(r + 1)) = (1 - s ^ 2) ^ (-(r + 1)) := by
      rw [← Real.mul_rpow hs1.le hs2.le, show (1 - s) * (1 + s) = 1 - s ^ 2 by ring]
    have hamgm : 2 * Real.sqrt ((1 - s) ^ (-(r + 1)) * (1 + s) ^ (-(r + 1))) ≤
        (1 - s) ^ (-(r + 1)) + (1 + s) ^ (-(r + 1)) := by
      have hsq : 0 ≤ (Real.sqrt ((1 - s) ^ (-(r + 1))) -
          Real.sqrt ((1 + s) ^ (-(r + 1)))) ^ 2 := sq_nonneg _
      have h1 := Real.sq_sqrt (Real.rpow_nonneg hs1.le (-(r + 1)))
      have h2 := Real.sq_sqrt (Real.rpow_nonneg hs2.le (-(r + 1)))
      rw [Real.sqrt_mul (Real.rpow_nonneg hs1.le (-(r + 1)))]
      nlinarith
    have hsqrt : 1 < Real.sqrt ((1 - s ^ 2) ^ (-(r + 1))) := by
      rw [Real.lt_sqrt zero_le_one]; simpa using hexp
    rw [hmul] at hamgm
    exact mul_pos hr0 (by linarith)
  have hcont : ContinuousOn f (Set.Icc 0 u) := fun s hs ↦
    (hf_deriv s hs).continuousAt.continuousWithinAt
  have hdiff : ∀ s ∈ Set.Ioo 0 u, HasDerivAt f (f1 s) s := fun s hs ↦
    hf_deriv s ⟨hs.1.le, hs.2.le⟩
  obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope f f1 hu0 hcont hdiff
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0, sub_zero, sub_zero, eq_div_iff hu0.ne'] at heq
  have hf_pos : 0 < f u := by linarith [mul_pos (hf1_pos ξ hξ) hu0]
  dsimp [f] at hf_pos
  linarith

/-- **Pointwise strict improvement over Landau's Hardy weight**: for every `p > 1` and `n ≥ 1`,
`((p - 1) / p) ^ p / n ^ p < fkpHardyWeight p n`. -/
theorem fkpHardyWeight_gt {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 1 ≤ n) :
    ((p - 1) / p) ^ p / (n : ℝ) ^ p < fkpHardyWeight p n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simpa using fkp_weight_one_gt hp
  · have hp0 : 0 < p := by linarith
    have hp1 : 0 < p - 1 := by linarith
    let a : ℝ := (p - 1) / p
    have ha0 : 0 < a := div_pos hp1 hp0
    have ha1 : a < 1 := (div_lt_one hp0).2 (by linarith)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    let t : ℝ := 1 / (n : ℝ)
    have ht0 : 0 < t := one_div_pos.2 hn_pos
    have ht_le : t ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast hn2 : (2 : ℝ) ≤ (n : ℝ))
    let c : ℝ := (5 - a) / 6
    let v : ℝ := 3 * (1 - a) / (5 - a)
    let r : ℝ := 3 * a / (5 - a)
    have hlow := fkp_compare_aux ha0 ha1 (by linarith : -(1 / 2 : ℝ) ≤ -t)
      (by linarith : -t ≤ 1 / 2) (by linarith : -t ≠ 0)
    have hhi := fkp_compare_aux ha0 ha1 (by linarith : -(1 / 2 : ℝ) ≤ t) ht_le ht0.ne'
    have hPhi_minus : a * (1 - c * t) ^ (-v) < (1 - (1 - t) ^ a) / t := by
      have h : a * t * (1 - c * t) ^ (-v) < 1 - (1 - t) ^ a := by
        calc a * t * (1 - c * t) ^ (-v)
            = -(a * (-t) * (1 + c * (-t)) ^ (-v)) := by
                rw [show 1 + c * (-t) = 1 - c * t by ring]; ring
          _ < 1 - (1 + (-t)) ^ a := by linarith [hlow]
          _ = 1 - (1 - t) ^ a := by ring_nf
      rw [lt_div_iff₀ ht0]
      have heq : a * (1 - c * t) ^ (-v) * t = a * t * (1 - c * t) ^ (-v) := by ring
      rw [heq]
      exact h
    have hPhi_plus : ((1 + t) ^ a - 1) / t < a * (1 + c * t) ^ (-v) := by
      rw [div_lt_iff₀ ht0]
      linarith [hhi]
    have hc_pos : 0 < c := by dsimp [c]; linarith
    have hc_lt : c < 1 := by dsimp [c]; linarith
    have h1ct_pos : 0 < 1 - c * t := by nlinarith
    have h1pt_pos : 0 < 1 + c * t := by positivity
    have hr_pos : 0 < r := div_pos (by positivity) (by linarith)
    have hvp : v * (p - 1) = r := by
      dsimp [v, r]
      have hpa : p - 1 = a / (1 - a) := by
        dsimp [a]; field_simp [hp0.ne']; ring
      have h5 : (5 : ℝ) - a ≠ 0 := by linarith
      have h1a : 1 - a ≠ 0 := by linarith
      rw [hpa]; field_simp [h5, h1a]
    have hpow_m : a ^ (p - 1) * (1 - c * t) ^ (-r) < ((1 - (1 - t) ^ a) / t) ^ (p - 1) := by
      have hlt := Real.rpow_lt_rpow (by positivity) hPhi_minus hp1
      refine hlt.trans_eq' ?_
      rw [Real.mul_rpow ha0.le (Real.rpow_nonneg h1ct_pos.le (-v)), ← Real.rpow_mul h1ct_pos.le,
        neg_mul, hvp]
    have hpow_p : (((1 + t) ^ a - 1) / t) ^ (p - 1) < a ^ (p - 1) * (1 + c * t) ^ (-r) := by
      have h0 : 0 ≤ ((1 + t) ^ a - 1) / t :=
        div_nonneg (sub_nonneg.2 (Real.one_le_rpow (by linarith) ha0.le)) ht0.le
      have hlt := Real.rpow_lt_rpow h0 hPhi_plus hp1
      refine hlt.trans_eq ?_
      rw [Real.mul_rpow ha0.le (Real.rpow_nonneg h1pt_pos.le (-v)), ← Real.rpow_mul h1pt_pos.le,
        neg_mul, hvp]
    have hdiff_rpow : a ^ p * t < ((1 - (1 - t) ^ a) / t) ^ (p - 1) -
        (((1 + t) ^ a - 1) / t) ^ (p - 1) := by
      have hu_pos : 0 < c * t := mul_pos hc_pos ht0
      have hu_le : c * t ≤ 1 / 2 := by nlinarith
      have hr_diff := rpow_neg_diff_gt hr_pos hu_pos hu_le
      have hrc : 2 * r * (c * t) = a * t := by
        dsimp [r, c]
        have h5 : (5 : ℝ) - a ≠ 0 := by linarith
        field_simp [h5]; ring
      rw [hrc] at hr_diff
      have hap : a ^ (p - 1) * (a * t) = a ^ p * t := by
        have h1 : a ^ (p - 1) * a = a ^ p := by
          rw [mul_comm, ← Real.rpow_one_add' ha0.le (by linarith : 1 + (p - 1) ≠ 0)]
          congr 1; ring
        calc a ^ (p - 1) * (a * t) = (a ^ (p - 1) * a) * t := by ring
          _ = a ^ p * t := by rw [h1]
      nlinarith [mul_lt_mul_of_pos_left hr_diff (Real.rpow_pos_of_pos ha0 (p - 1))]
    have hscale := div_lt_div_of_pos_right hdiff_rpow (Real.rpow_pos_of_pos hn_pos (p - 1))
    have hscale_lhs : (a ^ p * t) / (n : ℝ) ^ (p - 1) = a ^ p / (n : ℝ) ^ p := by
      have ht_eq : t = 1 / (n : ℝ) := rfl
      have hnp : (n : ℝ) * (n : ℝ) ^ (p - 1) = (n : ℝ) ^ p := by
        rw [← Real.rpow_one_add' hn_pos.le (by linarith : 1 + (p - 1) ≠ 0)]
        congr 1; ring
      rw [ht_eq]
      calc (a ^ p * (1 / (n : ℝ))) / (n : ℝ) ^ (p - 1)
          = a ^ p / ((n : ℝ) * (n : ℝ) ^ (p - 1)) := by ring
        _ = a ^ p / (n : ℝ) ^ p := by rw [hnp]
    have hdiv_pow : ∀ y : ℝ, 0 ≤ y →
        (y / t) ^ (p - 1) / (n : ℝ) ^ (p - 1) = y ^ (p - 1) := fun y hy ↦ by
      rw [← Real.div_rpow (div_nonneg hy ht0.le) hn_pos.le,
        show (y / t) / (n : ℝ) = y by dsimp [t]; field_simp [hn_pos.ne']]
    have hscale_rhs : (((1 - (1 - t) ^ a) / t) ^ (p - 1) -
        (((1 + t) ^ a - 1) / t) ^ (p - 1)) / (n : ℝ) ^ (p - 1) = fkpHardyWeight p n := by
      have hy1 : 0 ≤ 1 - (1 - t) ^ a :=
        sub_nonneg.2 (Real.rpow_le_one (by linarith) (by linarith) ha0.le)
      have hy2 : 0 ≤ (1 + t) ^ a - 1 :=
        sub_nonneg.2 (Real.one_le_rpow (by linarith) ha0.le)
      rw [sub_div, hdiv_pow _ hy1, hdiv_pow _ hy2, fkpHardyWeight_apply hn]
      dsimp [a]
      congr 2
      · rw [Nat.cast_sub hn, Nat.cast_one]; dsimp [t]; field_simp [hn_pos.ne']
      · push_cast; dsimp [t]; field_simp [hn_pos.ne']
    rw [hscale_lhs, hscale_rhs] at hscale
    exact hscale

/-- `fkpHardyWeight p n` is strictly positive for every `p > 1` and `n ≥ 1`. -/
theorem fkpHardyWeight_pos {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 1 ≤ n) :
    0 < fkpHardyWeight p n := by
  have hp0 : 0 < p := by linarith
  have h1 : 0 < ((p - 1) / p) ^ p / (n : ℝ) ^ p :=
    div_pos (Real.rpow_pos_of_pos (div_pos (by linarith) hp0) p)
      (Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) p)
  exact h1.trans (fkpHardyWeight_gt hp hn)

end PointwiseLowerBound

/-! ### Section 4: Infinite-series improvement, strict inequality, and summability -/

section SeriesAndSummability

/-- **Strict Fischer–Keller–Pogorzelski inequality on `C_c(ℕ₀)`**: for every `p > 1` and non-null
finitely supported `A : ℕ →₀ 𝕜` vanishing at `0`,
`((p - 1) / p)^p ∑' n, ‖A (n + 1)‖^p / (n + 1)^p < ∑' n, w_{n+1}(p) ‖A (n + 1)‖^p ≤
∑' n, ‖A (n + 1) - A n‖^p`. -/
theorem discrete_fkp_hardy_lt {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} (hp : 1 < p)
    {A : ℕ →₀ 𝕜} (hA0 : A 0 = 0) (hA_ne : A ≠ 0) :
    ((p - 1) / p) ^ p * ∑' n : ℕ, ‖A (n + 1)‖ ^ p / ((n + 1 : ℕ) : ℝ) ^ p <
        ∑' n : ℕ, fkpHardyWeight p (n + 1) * ‖A (n + 1)‖ ^ p ∧
      ∑' n : ℕ, fkpHardyWeight p (n + 1) * ‖A (n + 1)‖ ^ p ≤
        ∑' n : ℕ, ‖A (n + 1) - A n‖ ^ p := by
  have hp0 : 0 < p := by linarith
  refine ⟨?_, discrete_fkp_hardy_finsupp hp hA0⟩
  let N : ℕ := A.support.sup id + 1
  have hzero1 : ∀ n ∉ Finset.range N, ‖A (n + 1)‖ ^ p / ((n + 1 : ℕ) : ℝ) ^ p = 0 :=
    fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      simp [finsupp_eq_zero_of_sup_lt_fkp A (by omega : A.support.sup id < n + 1), hp0.ne']
  have hzero2 : ∀ n ∉ Finset.range N, fkpHardyWeight p (n + 1) * ‖A (n + 1)‖ ^ p = 0 :=
    fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      simp [finsupp_eq_zero_of_sup_lt_fkp A (by omega : A.support.sup id < n + 1), hp0.ne']
  rw [tsum_eq_sum hzero1, tsum_eq_sum hzero2, Finset.mul_sum]
  obtain ⟨k₀, hk₀⟩ := Finsupp.support_nonempty_iff.2 hA_ne
  have hk₀_pos : 1 ≤ k₀ := by
    by_contra hk0
    have heq0 : k₀ = 0 := by omega
    rw [Finsupp.mem_support_iff, heq0, hA0] at hk₀
    exact hk₀ rfl
  have hk₀_mem : k₀ - 1 ∈ Finset.range N := by
    rw [Finset.mem_range]
    have hle : k₀ ≤ A.support.sup id := Finset.le_sup (f := id) hk₀
    omega
  refine Finset.sum_lt_sum (fun n _ ↦ ?_) ⟨k₀ - 1, hk₀_mem, ?_⟩
  · have hlt := fkpHardyWeight_gt hp (n := n + 1) (by omega)
    calc ((p - 1) / p) ^ p * (‖A (n + 1)‖ ^ p / ((n + 1 : ℕ) : ℝ) ^ p)
        = (((p - 1) / p) ^ p / ((n + 1 : ℕ) : ℝ) ^ p) * ‖A (n + 1)‖ ^ p := by ring
      _ ≤ fkpHardyWeight p (n + 1) * ‖A (n + 1)‖ ^ p :=
          mul_le_mul_of_nonneg_right hlt.le (Real.rpow_nonneg (norm_nonneg _) p)
  · have hlt := fkpHardyWeight_gt hp hk₀_pos
    have hnorm : 0 < ‖A k₀‖ ^ p :=
      Real.rpow_pos_of_pos (norm_pos_iff.2 (Finsupp.mem_support_iff.1 hk₀)) p
    rw [Nat.sub_add_cancel hk₀_pos]
    calc ((p - 1) / p) ^ p * (‖A k₀‖ ^ p / (k₀ : ℝ) ^ p)
        = (((p - 1) / p) ^ p / (k₀ : ℝ) ^ p) * ‖A k₀‖ ^ p := by ring
      _ < fkpHardyWeight p k₀ * ‖A k₀‖ ^ p := mul_lt_mul_of_pos_right hlt hnorm

/-- **Total summability of FKP weights**: for every `p > 1`, `∑' n, fkpHardyWeight p (n + 1)`
converges and satisfies `∑' n, fkpHardyWeight p (n + 1) ≤ 1`. -/
theorem summable_fkpHardyWeight {p : ℝ} (hp : 1 < p) :
    Summable fun n : ℕ ↦ fkpHardyWeight p (n + 1) := by
  let A : ℕ → ℝ := fun n ↦ if n = 0 then 0 else 1
  have hA0 : A 0 = 0 := rfl
  refine summable_of_sum_range_le (c := 1)
    (fun n ↦ (fkpHardyWeight_pos hp (n := n + 1) (by omega)).le) fun N ↦ ?_
  have hfin := discrete_fkp_hardy_finset hp hA0 N
  have hlhs : ∑ n ∈ Finset.Icc 1 N, fkpHardyWeight p n * ‖A n‖ ^ p =
      ∑ n ∈ Finset.range N, fkpHardyWeight p (n + 1) := by
    rw [sum_Icc_one_eq_sum_range_fkp]
    exact Finset.sum_congr rfl fun n _ ↦ by simp [A]
  have hrhs : ∑ n ∈ Finset.Icc 1 N, ‖A n - A (n - 1)‖ ^ p ≤ 1 := by
    cases N with
    | zero => simp
    | succ M =>
      have hp0 : 0 < p := by linarith
      rw [sum_Icc_one_eq_sum_range_fkp, Finset.sum_range_succ']
      simp [A, hp0.ne']
  linarith [hlhs, hrhs, hfin]

/-- Total sum bound `∑' n, fkpHardyWeight p (n + 1) ≤ 1` for every `p > 1`. -/
theorem tsum_fkpHardyWeight_le_one {p : ℝ} (hp : 1 < p) :
    ∑' n : ℕ, fkpHardyWeight p (n + 1) ≤ 1 := by
  let A : ℕ → ℝ := fun n ↦ if n = 0 then 0 else 1
  refine (summable_fkpHardyWeight hp).tsum_le_of_sum_range_le fun N ↦ ?_
  have hfin := discrete_fkp_hardy_finset hp (A := A) rfl N
  have hlhs : ∑ n ∈ Finset.Icc 1 N, fkpHardyWeight p n * ‖A n‖ ^ p =
      ∑ n ∈ Finset.range N, fkpHardyWeight p (n + 1) := by
    rw [sum_Icc_one_eq_sum_range_fkp]
    exact Finset.sum_congr rfl fun n _ ↦ by simp [A]
  have hrhs : ∑ n ∈ Finset.Icc 1 N, ‖A n - A (n - 1)‖ ^ p ≤ 1 := by
    cases N with
    | zero => simp
    | succ M =>
      have hp0 : 0 < p := by linarith
      rw [sum_Icc_one_eq_sum_range_fkp, Finset.sum_range_succ']
      simp [A, hp0.ne']
  linarith

/-- Summability of `n ↦ fkpHardyWeight p (n + 1) * ‖A (n + 1)‖^p` whenever `A 0 = 0` and
`∑' n, ‖A (n + 1) - A n‖^p < ∞`. -/
theorem summable_fkpHardyWeight_mul {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} (hp : 1 < p)
    {A : ℕ → 𝕜} (hA0 : A 0 = 0) (hsum : Summable fun n : ℕ ↦ ‖A (n + 1) - A n‖ ^ p) :
    Summable fun n : ℕ ↦ fkpHardyWeight p (n + 1) * ‖A (n + 1)‖ ^ p := by
  refine summable_of_sum_range_le (c := ∑' n : ℕ, ‖A (n + 1) - A n‖ ^ p)
    (fun n ↦ mul_nonneg (fkpHardyWeight_pos hp (by omega)).le (Real.rpow_nonneg (norm_nonneg _) p))
    fun N ↦ ?_
  have hfin := discrete_fkp_hardy_finset hp hA0 N
  rw [sum_Icc_one_eq_sum_range_fkp] at hfin
  rw [sum_Icc_one_eq_sum_range_fkp (fun k ↦ ‖A k - A (k - 1)‖ ^ p)] at hfin
  have hrhs : ∑ x ∈ Finset.range N, ‖A (x + 1) - A (x + 1 - 1)‖ ^ p ≤
      ∑' n : ℕ, ‖A (n + 1) - A n‖ ^ p := by
    simp only [Nat.add_sub_cancel]
    exact hsum.sum_le_tsum (Finset.range N) fun k _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  exact hfin.trans hrhs

/-- **Infinite-series Fischer–Keller–Pogorzelski inequality** for any `A : ℕ → 𝕜` with `A 0 = 0`
and finite discrete `p`-gradient energy (`p > 1`), yielding both comparison bounds (strict whenever
some `A k ≠ 0`, `k ≥ 1`). -/
theorem discrete_fkp_hardy_of_summable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} (hp : 1 < p)
    {A : ℕ → 𝕜} (hA0 : A 0 = 0) (hsum : Summable fun n : ℕ ↦ ‖A (n + 1) - A n‖ ^ p) :
    ((p - 1) / p) ^ p * ∑' n : ℕ, ‖A (n + 1)‖ ^ p / ((n + 1 : ℕ) : ℝ) ^ p ≤
        ∑' n : ℕ, fkpHardyWeight p (n + 1) * ‖A (n + 1)‖ ^ p ∧
      ∑' n : ℕ, fkpHardyWeight p (n + 1) * ‖A (n + 1)‖ ^ p ≤
        ∑' n : ℕ, ‖A (n + 1) - A n‖ ^ p ∧
      (∀ n ≥ 1, A n ≠ 0 →
        ((p - 1) / p) ^ p * ∑' k : ℕ, ‖A (k + 1)‖ ^ p / ((k + 1 : ℕ) : ℝ) ^ p <
          ∑' k : ℕ, fkpHardyWeight p (k + 1) * ‖A (k + 1)‖ ^ p) := by
  have hp0 : 0 < p := by linarith
  have hsum_w := summable_fkpHardyWeight_mul hp hA0 hsum
  have hle_pt : ∀ k : ℕ,
      ((p - 1) / p) ^ p * (‖A (k + 1)‖ ^ p / ((k + 1 : ℕ) : ℝ) ^ p) ≤
        fkpHardyWeight p (k + 1) * ‖A (k + 1)‖ ^ p := fun k ↦ by
    have hgt := (fkpHardyWeight_gt hp (n := k + 1) (by omega)).le
    calc ((p - 1) / p) ^ p * (‖A (k + 1)‖ ^ p / ((k + 1 : ℕ) : ℝ) ^ p)
        = (((p - 1) / p) ^ p / ((k + 1 : ℕ) : ℝ) ^ p) * ‖A (k + 1)‖ ^ p := by ring
      _ ≤ fkpHardyWeight p (k + 1) * ‖A (k + 1)‖ ^ p :=
          mul_le_mul_of_nonneg_right hgt (Real.rpow_nonneg (norm_nonneg _) p)
  have hsum_landau : Summable fun k : ℕ ↦
      ((p - 1) / p) ^ p * (‖A (k + 1)‖ ^ p / ((k + 1 : ℕ) : ℝ) ^ p) :=
    hsum_w.of_nonneg_of_le
      (fun k ↦ mul_nonneg (Real.rpow_nonneg (div_nonneg (by linarith) hp0.le) p)
        (div_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg (Nat.cast_nonneg _) p)))
      hle_pt
  have h1 : ((p - 1) / p) ^ p * ∑' k : ℕ, ‖A (k + 1)‖ ^ p / ((k + 1 : ℕ) : ℝ) ^ p ≤
      ∑' k : ℕ, fkpHardyWeight p (k + 1) * ‖A (k + 1)‖ ^ p := by
    rw [← tsum_mul_left]
    exact hsum_landau.tsum_le_tsum hle_pt hsum_w
  have h2 : ∑' k : ℕ, fkpHardyWeight p (k + 1) * ‖A (k + 1)‖ ^ p ≤
      ∑' k : ℕ, ‖A (k + 1) - A k‖ ^ p := by
    refine hsum_w.tsum_le_of_sum_range_le fun N ↦ ?_
    have hfin := discrete_fkp_hardy_finset hp hA0 N
    rw [sum_Icc_one_eq_sum_range_fkp] at hfin
    rw [sum_Icc_one_eq_sum_range_fkp (fun k ↦ ‖A k - A (k - 1)‖ ^ p)] at hfin
    refine hfin.trans ?_
    simp only [Nat.add_sub_cancel]
    exact hsum.sum_le_tsum (Finset.range N) fun k _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  refine ⟨h1, h2, fun n hn hAne ↦ ?_⟩
  have hsum_raw : Summable fun k : ℕ ↦ ‖A (k + 1)‖ ^ p / ((k + 1 : ℕ) : ℝ) ^ p := by
    have hcoeff : ((p - 1) / p) ^ p ≠ 0 := (Real.rpow_pos_of_pos (div_pos (by linarith) hp0) p).ne'
    simpa only [inv_mul_cancel_left₀ hcoeff] using hsum_landau.mul_left (((p - 1) / p) ^ p)⁻¹
  rw [← tsum_mul_left]
  refine hsum_landau.tsum_lt_tsum hle_pt (i := n - 1) ?_ hsum_w
  have hgt := fkpHardyWeight_gt hp hn
  have hnorm : 0 < ‖A n‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.2 hAne) p
  rw [Nat.sub_add_cancel hn]
  calc ((p - 1) / p) ^ p * (‖A n‖ ^ p / (n : ℝ) ^ p)
      = (((p - 1) / p) ^ p / (n : ℝ) ^ p) * ‖A n‖ ^ p := by ring
    _ < fkpHardyWeight p n * ‖A n‖ ^ p := mul_lt_mul_of_pos_right hgt hnorm

end SeriesAndSummability

end SequenceSpace
