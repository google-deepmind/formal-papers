/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.PeriodicSchrodinger.Basic
public import PaperLib.NumberTheory.GaussSum.GeneralQuadratic

import PaperLib.Algebra.Group.ForwardDifference
import PaperLib.NumberTheory.ExponentialSum.KusminLandau
import PaperLib.NumberTheory.ExponentialSum.WeylDifferencing
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Bourgain's Dispersive Estimate for Quadratic Weyl Sums

This module establishes Bourgain's major-arc dispersive estimate for quadratic Weyl sums
`GaussSum.quadWeylSum` under coprime rational approximation of the time frequency, together with a
direct bridge to the periodic linear Schrödinger evolution `AddCircle.periodicSchrodingerSum`.

Given integers $1 \le q \le N$ and $a \in \mathbb{Z}$ with $\gcd(|a|, q) = 1$, and real frequencies
$x, t \in \mathbb{R}$ satisfying $|t - a / q| \le 1 / (q N)$, expanding the quadratic rational phase
modulo $q$ into its discrete Fourier coefficients `GaussSum.quadPhaseCoeff` splits the residue
classes $l \in \{0, \dots, q - 1\}$ into:
1. **Stationary and wrap-around residues** (at most $16$ classes), controlled uniformly via
   short-block Weyl squaring (`GaussSum.norm_sum_Ioc_exp_quad_short_le` and
   `GaussSum.norm_sum_Icc_exp_quad_le`);
2. **Non-stationary residues**, controlled via the discrete Kusmin--Landau inequality
   (`CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau`) and harmonic summation over the spacing of
   fractional parts modulo $1$ (`GaussSum.norm_sum_Icc_exp_quad_le_kusminLandau`).

Combining both regimes yields the explicit universal constant `GaussSum.bourgainDispersiveConst` and
the dispersive estimates `GaussSum.norm_quadWeylSum_le_bourgain` and
`GaussSum.norm_quadWeylSum_le_bourgain_log`.

## Main declarations

* Bridge to periodic Schrödinger sums: `GaussSum.quadWeylSum_eq_periodicSchrodingerSum`.
* Discrete Fourier expansion and inner quadratic bounds:
  `GaussSum.quadWeylSum_eq_sum_quadPhaseCoeff`, `GaussSum.norm_sum_Ioc_exp_quad_short_le`,
  `GaussSum.norm_sum_Icc_exp_quad_le`, `GaussSum.norm_sum_Icc_exp_quad_le_kusminLandau`.
* Bourgain's dispersive estimate: `GaussSum.bourgainDispersiveConst`,
  `GaussSum.bourgainDispersiveConst_pos`, `GaussSum.norm_quadWeylSum_le_bourgain`,
  `GaussSum.exists_pos_norm_quadWeylSum_le_bourgain`,
  `GaussSum.norm_quadWeylSum_le_bourgain_log`,
  `GaussSum.exists_pos_norm_quadWeylSum_le_bourgain_log`,
  `GaussSum.norm_periodicSchrodingerSum_one_le_bourgain_log`.

## References

* Alex Barron, *An $L^4$ maximal estimate for quadratic Weyl sums*, arXiv:2011.09885 (2021)
  (source licensed under CC BY 4.0).
-/

namespace GaussSum

open Complex Finset
open scoped Real fwdDiff

/-! ### Part 1: Bridge to `AddCircle.periodicSchrodingerSum` and Fourier Expansion Modulo `q` -/

/-- `GaussSum.quadWeylSum N x t` coincides with the unit-coefficient frequency-localized periodic
linear Schrödinger evolution `AddCircle.periodicSchrodingerSum (fun _ ↦ 1) (Finset.Icc 1 N) x t`. -/
public theorem quadWeylSum_eq_periodicSchrodingerSum (N : ℕ) (x t : ℝ) :
    quadWeylSum N x t =
      AddCircle.periodicSchrodingerSum (fun _ ↦ 1) (Icc (1 : ℤ) (N : ℤ)) x t := by
  rw [quadWeylSum_def, AddCircle.periodicSchrodingerSum_def]
  refine sum_bij' (fun n _ ↦ (n : ℤ)) (fun m _ ↦ m.toNat) ?_ ?_ ?_ ?_ ?_
  · intro n hn; rw [mem_Icc] at hn ⊢; omega
  · intro m hm; rw [mem_Icc] at hm ⊢; omega
  · intro n _; simp
  · intro m hm; rw [mem_Icc] at hm; omega
  · intro n _; simp

/-- Discrete Fourier decomposition of `GaussSum.quadWeylSum N x t` modulo $q > 0$ around a rational
time $a / q$: writing $\beta = t - a / q$, the quadratic Weyl sum splits into $q$ inner quadratic
exponential sums weighted by `GaussSum.quadPhaseCoeff a 0 q l`. -/
public theorem quadWeylSum_eq_sum_quadPhaseCoeff (N : ℕ) (a : ℤ) {q : ℕ} (hq : 0 < q) (x t : ℝ) :
    quadWeylSum N x t =
      ∑ l ∈ range q, quadPhaseCoeff a 0 q (l : ℤ) *
        ∑ n ∈ Icc 1 N, exp (2 * π * I *
          ((n : ℂ) * ((x + (l : ℝ) / (q : ℝ) : ℝ) : ℂ) +
            (n : ℂ) ^ 2 * ((t - (a : ℝ) / (q : ℝ) : ℝ) : ℂ))) := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [quadWeylSum_def]
  have hterm (n : ℕ) :
      exp (2 * π * I * ((n : ℂ) * (x : ℂ) + (n : ℂ) ^ 2 * (t : ℂ))) =
        ∑ l ∈ range q, quadPhaseCoeff a 0 q (l : ℤ) *
          exp (2 * π * I *
            ((n : ℂ) * ((x + (l : ℝ) / (q : ℝ) : ℝ) : ℂ) +
              (n : ℂ) ^ 2 * ((t - (a : ℝ) / (q : ℝ) : ℝ) : ℂ))) := by
    have hsplit :
        exp (2 * π * I * ((n : ℂ) * (x : ℂ) + (n : ℂ) ^ 2 * (t : ℂ))) =
          quadPhase a 0 q (n : ℤ) *
            exp (2 * π * I * ((n : ℂ) * (x : ℂ) +
              (n : ℂ) ^ 2 * ((t - (a : ℝ) / (q : ℝ) : ℝ) : ℂ))) := by
      rw [quadPhase_def, ← exp_add]
      congr 1; push_cast; field_simp; ring
    rw [hsplit, ← sum_quadPhaseCoeff_mul_exp a 0 hq (n : ℤ), sum_mul]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [mul_assoc, ← exp_add]
    congr 2; push_cast; field_simp; ring
  simp_rw [hterm]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm

/-! ### Part 2: Short-Block Quadratic Weyl Squaring and Uniform Inner Sum Bound -/

private lemma exp_quad_eq_stdExp (n : ℕ) (ξ β : ℝ) :
    exp (2 * π * I * ((n : ℂ) * (ξ : ℂ) + (n : ℂ) ^ 2 * (β : ℂ))) =
      CircleMethod.stdExp ((n : ℝ) * ξ + (n : ℝ) ^ 2 * β) := by
  rw [CircleMethod.stdExp_def]
  push_cast
  rfl

private lemma sum_Icc_inv_le_one_add_log (n : ℕ) :
    (∑ k ∈ Icc 1 n, (1 / (k : ℝ))) ≤ 1 + Real.log (n : ℝ) := by
  have h : (∑ k ∈ Icc 1 n, (1 / (k : ℝ))) = (harmonic n : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    simp only [one_div, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  exact h.trans_le (harmonic_le_one_add_log n)

private lemma distInt_eq_abs_of_abs_le_half {u : ℝ} (hu : |u| ≤ 1 / 2) :
    Real.distInt u = |u| := by
  refine le_antisymm (by simpa using Real.distInt_le_abs_sub_int u 0) ?_
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq u
  rw [hm]
  have hu_bounds := abs_le.mp hu
  rcases lt_trichotomy m 0 with hneg | rfl | hpos
  · have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    have hpos_sub : 0 ≤ u - (m : ℝ) := by linarith
    rcases le_or_gt 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0, abs_of_nonneg hpos_sub]; linarith
    · rw [abs_of_neg hu0, abs_of_nonneg hpos_sub]; linarith
  · simp
  · have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hpos
    have hneg_sub : u - (m : ℝ) ≤ 0 := by linarith
    rcases le_or_gt 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0, abs_of_nonpos hneg_sub]; linarith
    · rw [abs_of_neg hu0, abs_of_nonpos hneg_sub]; linarith

/-- Elementary Weyl-squaring bound on a short block `Finset.Ioc M (M + L)` ($1 \le L$): when
$0 < |\beta|$ and $4 L |\beta| \le 1 / 2$, the quadratic exponential sum is bounded in norm by
$\sqrt{(1 + \log L) / |\beta|}$. -/
public theorem norm_sum_Ioc_exp_quad_short_le (M : ℕ) {L : ℕ} (hL : 1 ≤ L) (ξ : ℝ) {β : ℝ}
    (hβ_pos : 0 < |β|) (hLβ : 4 * (L : ℝ) * |β| ≤ 1 / 2) :
    ‖∑ n ∈ Ioc M (M + L), exp (2 * π * I * ((n : ℂ) * (ξ : ℂ) + (n : ℂ) ^ 2 * (β : ℂ)))‖ ≤
      Real.sqrt ((1 + Real.log (L : ℝ)) / |β|) := by
  simp_rw [exp_quad_eq_stdExp]
  have hlog_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast hL)
  let f : ℤ → ℝ := fun j ↦ (j : ℝ) * (ξ + 2 * (M : ℝ) * β) + (j : ℝ) ^ 2 * β
  have hshift :
      ‖∑ n ∈ Ioc M (M + L), CircleMethod.stdExp ((n : ℝ) * ξ + (n : ℝ) ^ 2 * β)‖ =
        ‖∑ j ∈ Ico (1 : ℤ) ((L : ℤ) + 1), CircleMethod.stdExp (f j)‖ := by
    have hbij : ∑ n ∈ Ioc M (M + L), CircleMethod.stdExp ((n : ℝ) * ξ + (n : ℝ) ^ 2 * β) =
        CircleMethod.stdExp ((M : ℝ) * ξ + (M : ℝ) ^ 2 * β) *
          ∑ j ∈ Ico (1 : ℤ) ((L : ℤ) + 1), CircleMethod.stdExp (f j) := by
      rw [mul_sum]
      refine sum_bij' (fun n _ ↦ ((n - M : ℕ) : ℤ)) (fun j _ ↦ M + j.toNat) ?_ ?_ ?_ ?_ ?_
      · intro n hn; rw [mem_Ioc] at hn; rw [mem_Ico]; omega
      · intro j hj; rw [mem_Ico] at hj; rw [mem_Ioc]; omega
      · intro n hn; rw [mem_Ioc] at hn; omega
      · intro j hj; rw [mem_Ico] at hj; omega
      · intro n hn
        rw [mem_Ioc] at hn
        rw [← CircleMethod.stdExp_add]
        congr 1
        dsimp [f]
        have hn_cast : (((n - M : ℕ) : ℤ) : ℝ) = (n : ℝ) - (M : ℝ) := by
          rw [Int.cast_natCast, Nat.cast_sub hn.1.le]
        rw [hn_cast]
        ring
    rw [hbij, norm_mul, CircleMethod.norm_stdExp, one_mul]
  rw [hshift]
  have hsq := CircleMethod.norm_sum_stdExp_sq_le_add_two_mul
    (a := (1 : ℤ)) (b := (L : ℤ) + 1) (N := L) (by omega) f
  have hterm : ∀ h ∈ Ico 1 L,
      ‖∑ j ∈ Ico (max (1 : ℤ) (1 - (h : ℤ))) (min ((L : ℤ) + 1) ((L : ℤ) + 1 - (h : ℤ))),
          CircleMethod.stdExp (fwdDiff (h : ℤ) f j)‖ ≤
        1 / (4 * (h : ℝ) * |β|) := by
    intro h hh
    rw [mem_Ico] at hh
    have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh.1
    have hh_lt : (h : ℝ) < (L : ℝ) := by exact_mod_cast hh.2
    have hfd : ∀ j : ℤ, fwdDiff (h : ℤ) f j =
        (2 * (h : ℝ) * β) * (j : ℝ) + ((h : ℝ) * (ξ + 2 * (M : ℝ) * β) + (h : ℝ) ^ 2 * β) := by
      intro j
      rw [fwdDiff_apply]
      dsimp [f]
      push_cast
      ring
    simp_rw [hfd]
    have hlin := CircleMethod.norm_sum_Ico_stdExp_linear_le_linearExpBound
      (a := max (1 : ℤ) (1 - (h : ℤ))) (b := min ((L : ℤ) + 1) ((L : ℤ) + 1 - (h : ℤ)))
      (N := L) (by omega) (2 * (h : ℝ) * β)
      ((h : ℝ) * (ξ + 2 * (M : ℝ) * β) + (h : ℝ) ^ 2 * β)
    refine hlin.trans ?_
    have habs_le : |2 * (h : ℝ) * β| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hh_pos]
      have : 2 * (h : ℝ) * |β| ≤ 4 * (L : ℝ) * |β| := by nlinarith
      linarith
    have hdist : Real.distInt (2 * (h : ℝ) * β) = 2 * (h : ℝ) * |β| := by
      rw [distInt_eq_abs_of_abs_le_half habs_le, abs_mul, abs_mul, abs_of_pos two_pos,
        abs_of_pos hh_pos]
    have hdist_pos : 0 < Real.distInt (2 * (h : ℝ) * β) := by
      rw [hdist]; positivity
    rw [Real.linearExpBound_eq_of_distInt, ite_eq_right_iff.mpr fun h0 ↦ (hdist_pos.ne' h0).elim]
    exact (min_le_right _ _).trans_eq (by rw [hdist]; ring)
  have hsum_h :
      ∑ h ∈ Ico 1 L,
          ‖∑ j ∈ Ico (max (1 : ℤ) (1 - (h : ℤ))) (min ((L : ℤ) + 1) ((L : ℤ) + 1 - (h : ℤ))),
              CircleMethod.stdExp (fwdDiff (h : ℤ) f j)‖ ≤
        (1 / (4 * |β|)) * (1 + Real.log (L : ℝ)) := by
    have hsub : Ico 1 L ⊆ Icc 1 L := fun h hh ↦ by
      rw [mem_Ico] at hh; exact mem_Icc.mpr ⟨hh.1, hh.2.le⟩
    calc
      ∑ h ∈ Ico 1 L, _
          ≤ ∑ h ∈ Ico 1 L, (1 / (4 * (h : ℝ) * |β|)) := sum_le_sum hterm
      _ ≤ ∑ h ∈ Icc 1 L, (1 / (4 * (h : ℝ) * |β|)) :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = (1 / (4 * |β|)) * ∑ h ∈ Icc 1 L, (1 / (h : ℝ)) := by
          rw [mul_sum]
          refine sum_congr rfl fun h _ ↦ ?_
          ring
      _ ≤ (1 / (4 * |β|)) * (1 + Real.log (L : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_inv_le_one_add_log L) (by positivity)
  have hsq_bound : ‖∑ j ∈ Ico (1 : ℤ) ((L : ℤ) + 1), CircleMethod.stdExp (f j)‖ ^ 2 ≤
      (1 + Real.log (L : ℝ)) / |β| := by
    have h2 : (L : ℝ) + 2 * ((1 / (4 * |β|)) * (1 + Real.log (L : ℝ))) ≤
        (1 + Real.log (L : ℝ)) / |β| := by
      rw [le_div_iff₀ hβ_pos]
      have hmul1 : (L : ℝ) * |β| ≤ 1 / 8 := by linarith
      have hmul2 : 2 * ((1 / (4 * |β|)) * (1 + Real.log (L : ℝ))) * |β| =
          (1 / 2) * (1 + Real.log (L : ℝ)) := by field_simp [hβ_pos.ne']; ring
      nlinarith
    exact hsq.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hsum_h zero_le_two) (L : ℝ)).trans
      h2)
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hsq_bound

private lemma sum_Ioc_partition {G : Type*} [AddCommMonoid G] (g : ℕ → G) (B N : ℕ) :
    ∀ m : ℕ, ∑ k ∈ range m, (∑ n ∈ Ioc (k * B) (min N ((k + 1) * B)), g n) =
      ∑ n ∈ Ioc 0 (min N (m * B)), g n
  | 0 => by simp
  | m + 1 => by
      rw [sum_range_succ, sum_Ioc_partition g B N m]
      rcases le_or_gt N (m * B) with hNm | hNm
      · have hmin1 : min N (m * B) = N := min_eq_left hNm
        have hmin2 : min N ((m + 1) * B) = N := min_eq_left (hNm.trans (Nat.mul_le_mul_right B
          (Nat.le_succ m)))
        have hempty : Ioc (m * B) N = ∅ := Ioc_eq_empty (by omega)
        rw [hmin1, hmin2, hempty, sum_empty, add_zero]
      · have hmin1 : min N (m * B) = m * B := min_eq_right hNm.le
        have hdisj : Disjoint (Ioc 0 (m * B)) (Ioc (m * B) (min N ((m + 1) * B))) := by
          rw [disjoint_left]
          intro n hn1 hn2
          rw [mem_Ioc] at hn1 hn2
          omega
        have hunion : Ioc 0 (m * B) ∪ Ioc (m * B) (min N ((m + 1) * B)) =
            Ioc 0 (min N ((m + 1) * B)) := by
          have hle : m * B ≤ min N ((m + 1) * B) :=
            le_min hNm.le (Nat.mul_le_mul_right B (Nat.le_succ m))
          ext n; simp only [mem_union, mem_Ioc]; omega
        rw [hmin1, ← sum_union hdisj, hunion]

/-- Uniform bound on an inner quadratic exponential sum of length $N \ge 1$ when $|\beta| \le 1/N$:
$$\left\|\sum_{n=1}^N \exp(2\pi i (n \xi + n^2 \beta))\right\| \le
  32 \sqrt{1 + \log N}\,\frac{N}{1 + N \sqrt{|\beta|}}.$$ -/
public theorem norm_sum_Icc_exp_quad_le {N : ℕ} (hN : 1 ≤ N) (ξ : ℝ) {β : ℝ}
    (hβ : |β| ≤ 1 / (N : ℝ)) :
    ‖∑ n ∈ Icc 1 N, exp (2 * π * I * ((n : ℂ) * (ξ : ℂ) + (n : ℂ) ^ 2 * (β : ℂ)))‖ ≤
      32 * Real.sqrt (1 + Real.log (N : ℝ)) * (N : ℝ) /
        (1 + (N : ℝ) * Real.sqrt |β|) := by
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNR_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNR_ge1
  have hsqrt_ge1 : 1 ≤ Real.sqrt (1 + Real.log (N : ℝ)) := by
    rw [Real.one_le_sqrt]; linarith
  have hden_pos : 0 < 1 + (N : ℝ) * Real.sqrt |β| := by positivity
  have htriv :
      ‖∑ n ∈ Icc 1 N, exp (2 * π * I * ((n : ℂ) * (ξ : ℂ) + (n : ℂ) ^ 2 * (β : ℂ)))‖ ≤ (N : ℝ) := by
    simp_rw [exp_quad_eq_stdExp]
    exact (CircleMethod.norm_sum_stdExp_le_card _ _).trans_eq (by simp)
  rcases le_or_gt |β| (1 / (N : ℝ) ^ 2) with hβ_small | hβ_large
  · have hNsqrt : (N : ℝ) * Real.sqrt |β| ≤ 1 := by
      have hsq : Real.sqrt |β| ≤ 1 / (N : ℝ) := by
        refine (Real.sqrt_le_sqrt hβ_small).trans_eq ?_
        rw [one_div, Real.sqrt_inv, Real.sqrt_sq hNR_pos.le, one_div]
      calc (N : ℝ) * Real.sqrt |β| ≤ (N : ℝ) * (1 / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hsq hNR_pos.le
        _ = 1 := by field_simp
    refine htriv.trans ?_
    rw [le_div_iff₀ hden_pos]
    nlinarith
  · rcases le_or_gt N 16 with hN16 | hN16
    · have hNsqrt : (N : ℝ) * Real.sqrt |β| ≤ 4 := by
        have h1 : ((N : ℝ) * Real.sqrt |β|) ^ 2 ≤ 16 := by
          rw [mul_pow, Real.sq_sqrt (abs_nonneg β)]
          have hmul : (N : ℝ) ^ 2 * |β| ≤ (N : ℝ) ^ 2 * (1 / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hβ (sq_nonneg _)
          have hsimp : (N : ℝ) ^ 2 * (1 / (N : ℝ)) = (N : ℝ) := by field_simp
          have hNR16 : (N : ℝ) ≤ 16 := by exact_mod_cast hN16
          linarith
        have h2 := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq (by positivity),
          show Real.sqrt (16 : ℝ) = 4 by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h2
      refine htriv.trans ?_
      rw [le_div_iff₀ hden_pos]
      nlinarith
    · set B : ℕ := N / 16 + 1
      have h16B : N ≤ 16 * B := by dsimp [B]; omega
      have hBN8 : (B : ℝ) ≤ (N : ℝ) / 8 := by
        have hnat : 8 * B ≤ N := by dsimp [B]; omega
        have hR : (8 : ℝ) * (B : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnat
        linarith
      have hIcc_eq : Icc 1 N = Ioc 0 (min N (16 * B)) := by
        rw [min_eq_left h16B]
        ext n; simp only [mem_Icc, mem_Ioc]; omega
      rw [hIcc_eq, ← sum_Ioc_partition _ B N 16]
      have hβ_pos : 0 < |β| := lt_trans (by positivity) hβ_large
      have hblock : ∀ k ∈ range 16,
          ‖∑ n ∈ Ioc (k * B) (min N ((k + 1) * B)),
              exp (2 * π * I * ((n : ℂ) * (ξ : ℂ) + (n : ℂ) ^ 2 * (β : ℂ)))‖ ≤
            Real.sqrt ((1 + Real.log (N : ℝ)) / |β|) := by
        intro k _
        rcases le_or_gt (min N ((k + 1) * B)) (k * B) with hle | hgt
        · rw [Ioc_eq_empty (by omega), sum_empty, norm_zero]
          positivity
        · set L : ℕ := min N ((k + 1) * B) - k * B
          have hL1 : 1 ≤ L := by dsimp [L]; omega
          have hL_le_B : L ≤ B := by
            have : min N ((k + 1) * B) ≤ (k + 1) * B := min_le_right _ _
            have : (k + 1) * B = k * B + B := by ring
            dsimp [L]; omega
          have hL_le_N : L ≤ N := by
            have : min N ((k + 1) * B) ≤ N := min_le_left _ _
            dsimp [L]; omega
          have hmin_eq : min N ((k + 1) * B) = k * B + L := by dsimp [L]; omega
          have hLβ : 4 * (L : ℝ) * |β| ≤ 1 / 2 := by
            have hLR_B : (L : ℝ) ≤ (B : ℝ) := by exact_mod_cast hL_le_B
            calc 4 * (L : ℝ) * |β| ≤ 4 * ((N : ℝ) / 8) * (1 / (N : ℝ)) := by
                  have h1 : 4 * (L : ℝ) ≤ 4 * ((N : ℝ) / 8) := by linarith
                  exact mul_le_mul h1 hβ (abs_nonneg _) (by positivity)
              _ = 1 / 2 := by field_simp; ring
          rw [hmin_eq]
          refine (norm_sum_Ioc_exp_quad_short_le (k * B) hL1 ξ hβ_pos hLβ).trans ?_
          refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ hβ_pos.le)
          exact add_le_add_right (Real.log_le_log (Nat.cast_pos.mpr hL1)
            (by exact_mod_cast hL_le_N)) 1
      have hsum16 :
          ‖∑ k ∈ range 16, ∑ n ∈ Ioc (k * B) (min N ((k + 1) * B)),
              exp (2 * π * I * ((n : ℂ) * (ξ : ℂ) + (n : ℂ) ^ 2 * (β : ℂ)))‖ ≤
            (16 * Real.sqrt (1 + Real.log (N : ℝ))) / Real.sqrt |β| := by
        calc
          ‖∑ k ∈ range 16, _‖
              ≤ ∑ k ∈ range 16, ‖∑ n ∈ Ioc (k * B) (min N ((k + 1) * B)),
                  exp (2 * π * I * ((n : ℂ) * (ξ : ℂ) + (n : ℂ) ^ 2 * (β : ℂ)))‖ :=
            norm_sum_le _ _
          _ ≤ ∑ _k ∈ range 16, Real.sqrt ((1 + Real.log (N : ℝ)) / |β|) := sum_le_sum hblock
          _ = (16 * Real.sqrt (1 + Real.log (N : ℝ))) / Real.sqrt |β| := by
              rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat,
                Real.sqrt_div (by positivity), mul_div_assoc]
      refine hsum16.trans ?_
      have hNsqrt_gt1 : 1 < (N : ℝ) * Real.sqrt |β| := by
        have h1 : 1 / (N : ℝ) < Real.sqrt |β| := by
          have := Real.sqrt_lt_sqrt (by positivity) hβ_large
          rwa [one_div, Real.sqrt_inv, Real.sqrt_sq hNR_pos.le, ← one_div] at this
        have := mul_lt_mul_of_pos_left h1 hNR_pos
        rwa [mul_one_div_cancel hNR_pos.ne'] at this
      have hden_le : 1 + (N : ℝ) * Real.sqrt |β| ≤ 2 * ((N : ℝ) * Real.sqrt |β|) := by linarith
      have hsqrtβ_pos : 0 < Real.sqrt |β| := Real.sqrt_pos.mpr hβ_pos
      rw [div_le_div_iff₀ hsqrtβ_pos hden_pos]
      have hkey : (16 * Real.sqrt (1 + Real.log (N : ℝ))) * (1 + (N : ℝ) * Real.sqrt |β|) ≤
          (16 * Real.sqrt (1 + Real.log (N : ℝ))) * (2 * ((N : ℝ) * Real.sqrt |β|)) :=
        mul_le_mul_of_nonneg_left hden_le (by positivity)
      linarith

/-! ### Part 3: Kusmin--Landau Bound and Residue Spacing for Non-Stationary Frequencies -/

/-- Non-stationary Kusmin--Landau bound for an inner quadratic exponential sum: if $z = \xi -
\mathrm{round}(\xi)$ satisfies $4 N |\beta| \le |z|$ and $|z| + 2 N |\beta| \le 1 - |z| / 2$ with
$0 < |z|$, then
$$\left\|\sum_{n=1}^N \exp(2\pi i (n \xi + n^2 \beta))\right\| \le \frac{3}{|z|}.$$ -/
public theorem norm_sum_Icc_exp_quad_le_kusminLandau (N : ℕ) (ξ β : ℝ)
    (hz_pos : 0 < |ξ - round ξ|)
    (hβ_z : 4 * (N : ℝ) * |β| ≤ |ξ - round ξ|)
    (hz_hi : |ξ - round ξ| + 2 * (N : ℝ) * |β| ≤ 1 - |ξ - round ξ| / 2) :
    ‖∑ n ∈ Icc 1 N, exp (2 * π * I * ((n : ℂ) * (ξ : ℂ) + (n : ℂ) ^ 2 * (β : ℂ)))‖ ≤
      3 / |ξ - round ξ| := by
  set z : ℝ := ξ - round ξ
  have hz_half : |z| ≤ 1 / 2 := abs_sub_round ξ
  let φ : ℕ → ℝ := fun n ↦ (n : ℝ) * z + (n : ℝ) ^ 2 * β
  have hexp_eq : ∀ n : ℕ,
      exp (2 * π * I * ((n : ℂ) * (ξ : ℂ) + (n : ℂ) ^ 2 * (β : ℂ))) =
        CircleMethod.stdExp (φ n) := by
    intro n
    rw [exp_quad_eq_stdExp]
    have harg : (n : ℝ) * ξ + (n : ℝ) ^ 2 * β = φ n + (((n : ℤ) * round ξ : ℤ) : ℝ) := by
      dsimp [φ, z]; push_cast; ring
    rw [harg, CircleMethod.stdExp_add_intCast]
  simp_rw [hexp_eq]
  have hIcc_Ioc : Icc 1 N = Ioc 0 N := by
    ext n; simp only [mem_Icc, mem_Ioc]; omega
  rw [hIcc_Ioc]
  set θ : ℝ := |z| / 2
  have hθ0 : 0 < θ := by dsimp [θ]; linarith
  have hθ_half : θ ≤ 1 / 2 := by dsimp [θ]; linarith
  have hdiff : ∀ n : ℕ, φ (n + 1) - φ n = z + (2 * (n : ℝ) + 1) * β := fun n ↦ by
    dsimp [φ]; push_cast; ring
  have hmono : (∀ n₁ ∈ Ico 1 N, ∀ n₂ ∈ Ico 1 N, n₁ ≤ n₂ → φ (n₁ + 1) - φ n₁ ≤ φ (n₂ + 1) - φ n₂) ∨
      (∀ n₁ ∈ Ico 1 N, ∀ n₂ ∈ Ico 1 N, n₁ ≤ n₂ → φ (n₂ + 1) - φ n₂ ≤ φ (n₁ + 1) - φ n₁) := by
    rcases le_or_gt 0 β with hβ0 | hβ0
    · refine Or.inl fun n₁ _ n₂ _ hle ↦ ?_
      rw [hdiff, hdiff]
      have hleR : (n₁ : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hle
      nlinarith
    · refine Or.inr fun n₁ _ n₂ _ hle ↦ ?_
      rw [hdiff, hdiff]
      have hleR : (n₁ : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hle
      nlinarith
  have hpert : ∀ n ∈ Ico 1 N, |(2 * (n : ℝ) + 1) * β| ≤ 2 * (N : ℝ) * |β| := by
    intro n hn
    rw [mem_Ico] at hn
    have hn_le : 2 * (n : ℝ) + 1 ≤ 2 * (N : ℝ) := by
      have : 2 * n + 1 ≤ 2 * N := by omega
      exact_mod_cast this
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) + 1)]
    exact mul_le_mul_of_nonneg_right hn_le (abs_nonneg β)
  have h2Nβ_le : 2 * (N : ℝ) * |β| ≤ |z| / 2 := by
    linarith [hβ_z, abs_nonneg β, Nat.cast_nonneg (α := ℝ) N]
  have hz_hi' : |z| + 2 * (N : ℝ) * |β| ≤ 1 - |z| / 2 := hz_hi
  have hkl : ‖∑ n ∈ Ioc 0 N, CircleMethod.stdExp (φ n)‖ ≤ 1 + 1 / θ := by
    rcases lt_trichotomy z 0 with hz_neg | hz0 | hz_gt
    · refine CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau (k := -1) hθ0 hθ_half
        (fun n hn ↦ ?_) hmono
      rw [hdiff]
      have hp := abs_le.mp (hpert n hn)
      have hzp : |z| = -z := abs_of_neg hz_neg
      dsimp [θ]
      push_cast
      constructor <;> linarith
    · exfalso; rw [hz0, abs_zero] at hz_pos; exact lt_irrefl 0 hz_pos
    · refine CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau (k := 0) hθ0 hθ_half
        (fun n hn ↦ ?_) hmono
      rw [hdiff]
      have hp := abs_le.mp (hpert n hn)
      have hzp : |z| = z := abs_of_pos hz_gt
      dsimp [θ]
      push_cast
      constructor <;> linarith
  refine hkl.trans ?_
  dsimp [θ]
  have h1 : 1 ≤ 1 / |z| := (one_le_div hz_pos).mpr (hz_half.trans (by norm_num))
  have h2 : 1 / (|z| / 2) = 2 / |z| := by field_simp [hz_pos.ne']
  linarith [show 1 / |z| + 2 / |z| = 3 / |z| by ring]

private lemma one_le_abs_q_mul_diff (x : ℝ) {q l₁ l₂ : ℕ} (hl₁ : l₁ ∈ range q)
    (hl₂ : l₂ ∈ range q) (hne : l₁ ≠ l₂) :
    1 ≤ |(q : ℝ) * ((x + (l₁ : ℝ) / (q : ℝ) - round (x + (l₁ : ℝ) / (q : ℝ))) -
      (x + (l₂ : ℝ) / (q : ℝ) - round (x + (l₂ : ℝ) / (q : ℝ))))| := by
  rw [mem_range] at hl₁ hl₂
  have hq_pos : 0 < q := by omega
  set m₁ : ℤ := round (x + (l₁ : ℝ) / (q : ℝ))
  set m₂ : ℤ := round (x + (l₂ : ℝ) / (q : ℝ))
  set M : ℤ := ((l₁ : ℤ) - (l₂ : ℤ)) - (q : ℤ) * (m₁ - m₂)
  have hqR_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have hid : (q : ℝ) * ((x + (l₁ : ℝ) / (q : ℝ) - (m₁ : ℝ)) -
      (x + (l₂ : ℝ) / (q : ℝ) - (m₂ : ℝ))) = (M : ℝ) := by
    dsimp [M]
    push_cast
    field_simp [hqR_ne]
    ring
  rw [hid]
  have hM_ne : M ≠ 0 := by
    intro hM0
    have hdvd : (q : ℤ) ∣ ((l₁ : ℤ) - (l₂ : ℤ)) :=
      ⟨m₁ - m₂, by dsimp [M] at hM0; linarith⟩
    have hdvd_nat : q ∣ ((l₁ : ℤ) - (l₂ : ℤ)).natAbs := Int.natCast_dvd.mp hdvd
    have hpos_nat : 0 < ((l₁ : ℤ) - (l₂ : ℤ)).natAbs := by omega
    have hle_nat := Nat.le_of_dvd hpos_nat hdvd_nat
    omega
  exact_mod_cast Int.one_le_abs hM_ne

private lemma injOn_floor_toNat_of_one_le_abs_diff {S : Finset ℕ} {g : ℕ → ℝ}
    (hnn : ∀ l ∈ S, 0 ≤ g l)
    (hsep : ∀ l₁ ∈ S, ∀ l₂ ∈ S, l₁ ≠ l₂ → 1 ≤ |g l₁ - g l₂|) :
    Set.InjOn (fun l ↦ ⌊g l⌋.toNat) (S : Set ℕ) := by
  intro l₁ hl₁ l₂ hl₂ heq
  rw [mem_coe] at hl₁ hl₂
  by_contra hne
  have hfl : ⌊g l₁⌋ = ⌊g l₂⌋ := by
    have h1 := Int.floor_nonneg.mpr (hnn l₁ hl₁)
    have h2 := Int.floor_nonneg.mpr (hnn l₂ hl₂)
    have hto := congrArg (Int.ofNat : ℕ → ℤ) heq
    dsimp at hto
    rwa [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at hto
  have h1lo := Int.floor_le (g l₁)
  have h1hi := Int.lt_floor_add_one (g l₁)
  have h2lo := Int.floor_le (g l₂)
  have h2hi := Int.lt_floor_add_one (g l₂)
  rw [hfl] at h1lo h1hi
  have hlt : |g l₁ - g l₂| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith [hsep l₁ hl₁ l₂ hl₂ hne]

private lemma card_le_of_floor_toNat_sep {S : Finset ℕ} {g : ℕ → ℝ} (M : ℕ)
    (hnn : ∀ l ∈ S, 0 ≤ g l) (hle : ∀ l ∈ S, g l ≤ (M : ℝ))
    (hsep : ∀ l₁ ∈ S, ∀ l₂ ∈ S, l₁ ≠ l₂ → 1 ≤ |g l₁ - g l₂|) :
    S.card ≤ M + 1 := by
  have hinj := injOn_floor_toNat_of_one_le_abs_diff hnn hsep
  have himg : S.image (fun l ↦ ⌊g l⌋.toNat) ⊆ range (M + 1) := by
    intro k hk
    rcases mem_image.mp hk with ⟨l, hl, rfl⟩
    have hfl_lt : ⌊g l⌋ < ((M + 1 : ℕ) : ℤ) :=
      Int.floor_lt.mpr (by push_cast; linarith [hle l hl])
    exact mem_range.mpr ((Int.toNat_lt (Int.floor_nonneg.mpr (hnn l hl))).mpr hfl_lt)
  exact (Finset.card_image_of_injOn hinj).symm.trans_le ((card_le_card himg).trans_eq (by simp))

private lemma sum_three_div_le_of_floor_sep {S : Finset ℕ} {u : ℕ → ℝ} {q : ℕ}
    (hqR_pos : (0 : ℝ) < (q : ℝ))
    (hu_lo : ∀ l ∈ S, 4 / (q : ℝ) < u l) (hu_hi : ∀ l ∈ S, u l < 1)
    (hsep : ∀ l₁ ∈ S, ∀ l₂ ∈ S, l₁ ≠ l₂ → 1 ≤ |(q : ℝ) * (u l₁ - u l₂)|) :
    ∑ l ∈ S, (3 / u l) ≤ 3 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  let g : ℕ → ℝ := fun l ↦ (q : ℝ) * u l
  have hg_gt4 : ∀ l ∈ S, 4 < g l := fun l hl ↦ by
    dsimp [g]
    calc (4 : ℝ) = (q : ℝ) * (4 / (q : ℝ)) := by field_simp
      _ < (q : ℝ) * u l := mul_lt_mul_of_pos_left (hu_lo l hl) hqR_pos
  have hg_lt_q : ∀ l ∈ S, g l < (q : ℝ) := fun l hl ↦ by
    dsimp [g]; nlinarith [hu_hi l hl]
  have hnn : ∀ l ∈ S, 0 ≤ g l := fun l hl ↦ by linarith [hg_gt4 l hl]
  let f : ℕ → ℕ := fun l ↦ ⌊g l⌋.toNat
  have hinj : Set.InjOn f (S : Set ℕ) :=
    injOn_floor_toNat_of_one_le_abs_diff hnn fun l₁ hl₁ l₂ hl₂ hne ↦ by
      rw [show g l₁ - g l₂ = (q : ℝ) * (u l₁ - u l₂) by dsimp [g]; ring]
      exact hsep l₁ hl₁ l₂ hl₂ hne
  have himg : S.image f ⊆ Icc 1 q := by
    intro k hk
    rcases mem_image.mp hk with ⟨l, hl, rfl⟩
    have hfl_ge : (4 : ℤ) ≤ ⌊g l⌋ := Int.le_floor.mpr (by norm_cast; linarith [hg_gt4 l hl])
    have hfl_le : ⌊g l⌋ ≤ (q : ℤ) := Int.floor_le_iff.mpr (by push_cast; linarith [hg_lt_q l hl])
    dsimp [f]
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hterm_le : ∀ l ∈ S, 3 / u l ≤ 3 * (q : ℝ) * (1 / (f l : ℝ)) := fun l hl ↦ by
    have hu_pos : 0 < u l := lt_trans (by positivity) (hu_lo l hl)
    have hfl_ge : (4 : ℤ) ≤ ⌊g l⌋ := Int.le_floor.mpr (by norm_cast; linarith [hg_gt4 l hl])
    have hfl_cast : (f l : ℝ) = (⌊g l⌋ : ℝ) := by
      dsimp [f]; exact_mod_cast Int.toNat_of_nonneg (by omega)
    have hfl_pos : (0 : ℝ) < (f l : ℝ) := by
      rw [hfl_cast]; exact_mod_cast (by omega : (0 : ℤ) < ⌊g l⌋)
    have hfl_le_g : (f l : ℝ) ≤ (q : ℝ) * u l := by rw [hfl_cast]; exact Int.floor_le (g l)
    rw [show 3 * (q : ℝ) * (1 / (f l : ℝ)) = 3 * (q : ℝ) / (f l : ℝ) by ring,
      div_le_div_iff₀ hu_pos hfl_pos]
    nlinarith
  let w : ℕ → ℝ := fun k ↦ 3 * (q : ℝ) * (1 / (k : ℝ))
  calc
    ∑ l ∈ S, (3 / u l) ≤ ∑ l ∈ S, w (f l) := sum_le_sum hterm_le
    _ = ∑ k ∈ S.image f, w k := (sum_image (f := w) hinj).symm
    _ ≤ ∑ k ∈ Icc 1 q, w k :=
        sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by dsimp [w]; positivity
    _ = 3 * (q : ℝ) * ∑ k ∈ Icc 1 q, (1 / (k : ℝ)) := (mul_sum _ _ _).symm
    _ ≤ 3 * (q : ℝ) * (1 + Real.log (q : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_inv_le_one_add_log q) (by positivity)

private lemma card_badResidues_le (q : ℕ) (x : ℝ) :
    ((range q).filter (fun l : ℕ ↦
      |x + (l : ℝ) / (q : ℝ) - round (x + (l : ℝ) / (q : ℝ))| ≤ 4 / (q : ℝ) ∨
        1 / 2 - 2 / (q : ℝ) ≤
          |x + (l : ℝ) / (q : ℝ) - round (x + (l : ℝ) / (q : ℝ))|)).card ≤ 16 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · rw [range_zero, filter_empty, card_empty]; omega
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  set z : ℕ → ℝ := fun l ↦ x + (l : ℝ) / (q : ℝ) - round (x + (l : ℝ) / (q : ℝ))
  have hz_half : ∀ l, |z l| ≤ 1 / 2 := fun l ↦ abs_sub_round _
  have hsep_z : ∀ l₁ ∈ range q, ∀ l₂ ∈ range q, l₁ ≠ l₂ → 1 ≤ |(q : ℝ) * (z l₁ - z l₂)| :=
    fun l₁ hl₁ l₂ hl₂ hne ↦ one_le_abs_q_mul_diff x hl₁ hl₂ hne
  set B₁ := (range q).filter (fun l : ℕ ↦ 0 ≤ z l ∧ z l ≤ 4 / (q : ℝ))
  set B₂ := (range q).filter (fun l : ℕ ↦ -(4 / (q : ℝ)) ≤ z l ∧ z l < 0)
  set B₃ := (range q).filter (fun l : ℕ ↦ 1 / 2 - 2 / (q : ℝ) ≤ z l)
  set B₄ := (range q).filter (fun l : ℕ ↦ z l ≤ -(1 / 2 - 2 / (q : ℝ)))
  have hsub : (range q).filter (fun l : ℕ ↦ |z l| ≤ 4 / (q : ℝ) ∨ 1 / 2 - 2 / (q : ℝ) ≤ |z l|) ⊆
      (B₁ ∪ B₂) ∪ (B₃ ∪ B₄) := by
    intro l hl
    simp only [mem_filter, mem_union, B₁, B₂, B₃, B₄] at hl ⊢
    rcases hl with ⟨hlq, hlo | hhi⟩
    · have hab := abs_le.mp hlo
      rcases le_or_gt 0 (z l) with hz0 | hz0
      · exact Or.inl (Or.inl ⟨hlq, hz0, hab.2⟩)
      · exact Or.inl (Or.inr ⟨hlq, hab.1, hz0⟩)
    · rcases le_or_gt 0 (z l) with hz0 | hz0
      · rw [abs_of_nonneg hz0] at hhi; exact Or.inr (Or.inl ⟨hlq, hhi⟩)
      · rw [abs_of_neg hz0] at hhi; exact Or.inr (Or.inr ⟨hlq, by linarith⟩)
  have hc1 : B₁.card ≤ 5 :=
    card_le_of_floor_toNat_sep (g := fun l ↦ (q : ℝ) * z l) 4
      (fun l hl ↦ mul_nonneg hqR_pos.le (mem_filter.mp hl).2.1)
      (fun l hl ↦ (mul_le_mul_of_nonneg_left (mem_filter.mp hl).2.2 hqR_pos.le).trans_eq
        (by field_simp; norm_num))
      (fun l₁ hl₁ l₂ hl₂ hne ↦ by
        rw [show (q : ℝ) * z l₁ - (q : ℝ) * z l₂ = (q : ℝ) * (z l₁ - z l₂) by ring]
        exact hsep_z l₁ (mem_filter.mp hl₁).1 l₂ (mem_filter.mp hl₂).1 hne)
  have hc2 : B₂.card ≤ 5 :=
    card_le_of_floor_toNat_sep (g := fun l ↦ (q : ℝ) * (-z l)) 4
      (fun l hl ↦ mul_nonneg hqR_pos.le (by linarith [(mem_filter.mp hl).2.2]))
      (fun l hl ↦ (mul_le_mul_of_nonneg_left (by linarith [(mem_filter.mp hl).2.1] :
        -z l ≤ 4 / (q : ℝ)) hqR_pos.le).trans_eq (by field_simp; norm_num))
      (fun l₁ hl₁ l₂ hl₂ hne ↦ by
        rw [show (q : ℝ) * (-z l₁) - (q : ℝ) * (-z l₂) = -((q : ℝ) * (z l₁ - z l₂)) by ring,
          abs_neg]
        exact hsep_z l₁ (mem_filter.mp hl₁).1 l₂ (mem_filter.mp hl₂).1 hne)
  have hc3 : B₃.card ≤ 3 :=
    card_le_of_floor_toNat_sep (g := fun l ↦ (q : ℝ) * (1 / 2 - z l)) 2
      (fun l _ ↦ mul_nonneg hqR_pos.le (by linarith [(abs_le.mp (hz_half l)).2]))
      (fun l hl ↦ (mul_le_mul_of_nonneg_left (by linarith [(mem_filter.mp hl).2] :
        1 / 2 - z l ≤ 2 / (q : ℝ)) hqR_pos.le).trans_eq (by field_simp; norm_num))
      (fun l₁ hl₁ l₂ hl₂ hne ↦ by
        rw [show (q : ℝ) * (1 / 2 - z l₁) - (q : ℝ) * (1 / 2 - z l₂) =
            -((q : ℝ) * (z l₁ - z l₂)) by ring, abs_neg]
        exact hsep_z l₁ (mem_filter.mp hl₁).1 l₂ (mem_filter.mp hl₂).1 hne)
  have hc4 : B₄.card ≤ 3 :=
    card_le_of_floor_toNat_sep (g := fun l ↦ (q : ℝ) * (1 / 2 + z l)) 2
      (fun l _ ↦ mul_nonneg hqR_pos.le (by linarith [(abs_le.mp (hz_half l)).1]))
      (fun l hl ↦ (mul_le_mul_of_nonneg_left (by linarith [(mem_filter.mp hl).2] :
        1 / 2 + z l ≤ 2 / (q : ℝ)) hqR_pos.le).trans_eq (by field_simp; norm_num))
      (fun l₁ hl₁ l₂ hl₂ hne ↦ by
        rw [show (q : ℝ) * (1 / 2 + z l₁) - (q : ℝ) * (1 / 2 + z l₂) =
            (q : ℝ) * (z l₁ - z l₂) by ring]
        exact hsep_z l₁ (mem_filter.mp hl₁).1 l₂ (mem_filter.mp hl₂).1 hne)
  calc _ ≤ ((B₁ ∪ B₂) ∪ (B₃ ∪ B₄)).card := card_le_card hsub
    _ ≤ (B₁ ∪ B₂).card + (B₃ ∪ B₄).card := card_union_le _ _
    _ ≤ (B₁.card + B₂.card) + (B₃.card + B₄.card) :=
        Nat.add_le_add (card_union_le _ _) (card_union_le _ _)
    _ ≤ 16 := by omega

private lemma sum_goodResidues_inv_le {q : ℕ} (hq : 1 ≤ q) (x : ℝ) :
    ∑ l ∈ (range q).filter (fun l : ℕ ↦
      4 / (q : ℝ) < |x + (l : ℝ) / (q : ℝ) - round (x + (l : ℝ) / (q : ℝ))| ∧
        |x + (l : ℝ) / (q : ℝ) - round (x + (l : ℝ) / (q : ℝ))| < 1 / 2 - 2 / (q : ℝ)),
      (3 / |x + (l : ℝ) / (q : ℝ) - round (x + (l : ℝ) / (q : ℝ))|) ≤
      6 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  set z : ℕ → ℝ := fun l ↦ x + (l : ℝ) / (q : ℝ) - round (x + (l : ℝ) / (q : ℝ))
  have hsep_z : ∀ l₁ ∈ range q, ∀ l₂ ∈ range q, l₁ ≠ l₂ → 1 ≤ |(q : ℝ) * (z l₁ - z l₂)| :=
    fun l₁ hl₁ l₂ hl₂ hne ↦ one_le_abs_q_mul_diff x hl₁ hl₂ hne
  set G := (range q).filter (fun l : ℕ ↦ 4 / (q : ℝ) < |z l| ∧ |z l| < 1 / 2 - 2 / (q : ℝ))
  set Gpos := G.filter (fun l : ℕ ↦ 0 < z l)
  set Gneg := G.filter (fun l : ℕ ↦ ¬ 0 < z l)
  have hsplit := (sum_filter_add_sum_filter_not G (fun l : ℕ ↦ 0 < z l)
    (fun l : ℕ ↦ 3 / |z l|)).symm
  have hpos_sum : ∑ l ∈ Gpos, (3 / |z l|) ≤ 3 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    have hcongr : ∑ l ∈ Gpos, (3 / |z l|) = ∑ l ∈ Gpos, (3 / z l) :=
      sum_congr rfl fun l hl ↦ by rw [abs_of_pos (mem_filter.mp hl).2]
    rw [hcongr]
    refine sum_three_div_le_of_floor_sep hqR_pos (fun l hl ↦ ?_) (fun l hl ↦ ?_)
      (fun l₁ hl₁ l₂ hl₂ hne ↦ hsep_z l₁ (mem_filter.mp (mem_filter.mp hl₁).1).1
        l₂ (mem_filter.mp (mem_filter.mp hl₂).1).1 hne)
    · have hlo := (mem_filter.mp (mem_filter.mp hl).1).2.1
      rwa [abs_of_pos (mem_filter.mp hl).2] at hlo
    · have hhi := (mem_filter.mp (mem_filter.mp hl).1).2.2
      rw [abs_of_pos (mem_filter.mp hl).2] at hhi
      linarith [show (0 : ℝ) < 2 / (q : ℝ) by positivity]
  have hneg_sum : ∑ l ∈ Gneg, (3 / |z l|) ≤ 3 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    have hz_neg : ∀ l ∈ Gneg, z l < 0 := fun l hl ↦ by
      rcases mem_filter.mp hl with ⟨hlG, hnot⟩
      have hlo := (mem_filter.mp hlG).2.1
      have hne0 : z l ≠ 0 := fun h0 ↦ by
        rw [h0, abs_zero] at hlo; linarith [show (0 : ℝ) < 4 / (q : ℝ) by positivity]
      exact lt_of_le_of_ne (not_lt.mp hnot) hne0
    have hcongr : ∑ l ∈ Gneg, (3 / |z l|) = ∑ l ∈ Gneg, (3 / (-z l)) :=
      sum_congr rfl fun l hl ↦ by rw [abs_of_neg (hz_neg l hl)]
    rw [hcongr]
    refine sum_three_div_le_of_floor_sep hqR_pos (fun l hl ↦ ?_) (fun l hl ↦ ?_)
      (fun l₁ hl₁ l₂ hl₂ hne ↦ ?_)
    · have hlo := (mem_filter.mp (mem_filter.mp hl).1).2.1
      rwa [abs_of_neg (hz_neg l hl)] at hlo
    · have hhi := (mem_filter.mp (mem_filter.mp hl).1).2.2
      rw [abs_of_neg (hz_neg l hl)] at hhi
      linarith [show (0 : ℝ) < 2 / (q : ℝ) by positivity]
    · rw [show (q : ℝ) * (-z l₁ - -z l₂) = -((q : ℝ) * (z l₁ - z l₂)) by ring, abs_neg]
      exact hsep_z l₁ (mem_filter.mp (mem_filter.mp hl₁).1).1
        l₂ (mem_filter.mp (mem_filter.mp hl₂).1).1 hne
  rw [hsplit]
  linarith

/-! ### Part 4: Bourgain's Dispersive Estimate for Quadratic Weyl Sums -/

/-- Explicit universal constant $C_{\mathrm{B}} = 524 \sqrt{2}$ in Bourgain's dispersive estimate
`GaussSum.norm_quadWeylSum_le_bourgain`. -/
@[expose] public noncomputable def bourgainDispersiveConst : ℝ := 524 * Real.sqrt 2

/-- Defining value of `GaussSum.bourgainDispersiveConst`. -/
public theorem bourgainDispersiveConst_def : bourgainDispersiveConst = 524 * Real.sqrt 2 := rfl

/-- `GaussSum.bourgainDispersiveConst` is strictly positive. -/
public theorem bourgainDispersiveConst_pos : 0 < bourgainDispersiveConst := by
  rw [bourgainDispersiveConst_def]
  positivity

/-- **Bourgain's dispersive estimate for quadratic Weyl sums** (with $1 + \log N$): for all integers
$1 \le q \le N$ and $a \in \mathbb{Z}$ with $\gcd(|a|, q) = 1$, and all $x, t \in \mathbb{R}$
satisfying $|t - a / q| \le 1 / (q N)$,
$$\|W_N(x, t)\| \le C_{\mathrm{B}}\,(1 + \log N)\,
  \frac{N}{\sqrt{q}\,(1 + N \sqrt{|t - a / q|})}.$$ -/
public theorem norm_quadWeylSum_le_bourgain {N : ℕ} (hN : 1 ≤ N) {q : ℕ} (hq : 1 ≤ q)
    (hqN : q ≤ N) {a : ℤ} (ha : Nat.Coprime a.natAbs q) (x : ℝ) {t : ℝ}
    (ht : |t - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (N : ℝ))) :
    ‖quadWeylSum N x t‖ ≤
      bourgainDispersiveConst * (1 + Real.log (N : ℝ)) *
        ((N : ℝ) / (Real.sqrt (q : ℝ) * (1 + (N : ℝ) * Real.sqrt |t - (a : ℝ) / (q : ℝ)|))) := by
  have hq_pos : 0 < q := hq
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hqR_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hNR_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hqN_R : (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hqN
  have hsqrtq_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hqR_pos
  set β : ℝ := t - (a : ℝ) / (q : ℝ)
  have hβ_le_N : |β| ≤ 1 / (N : ℝ) :=
    ht.trans (one_div_le_one_div_of_le hNR_pos (by nlinarith))
  have hden_pos : 0 < 1 + (N : ℝ) * Real.sqrt |β| := by positivity
  let innerSum : ℕ → ℂ := fun l ↦
    ∑ n ∈ Icc 1 N, exp (2 * π * I *
      ((n : ℂ) * ((x + (l : ℝ) / (q : ℝ) : ℝ) : ℂ) + (n : ℂ) ^ 2 * (β : ℂ)))
  have hdecomp : quadWeylSum N x t =
      ∑ l ∈ range q, quadPhaseCoeff a 0 q (l : ℤ) * innerSum l :=
    quadWeylSum_eq_sum_quadPhaseCoeff N a hq_pos x t
  have hcoeff : ∀ l : ℕ, ‖quadPhaseCoeff a 0 q (l : ℤ)‖ ≤ Real.sqrt 2 / Real.sqrt (q : ℝ) :=
    fun l ↦ norm_quadPhaseCoeff_le_sqrt_two_div 0 hq_pos ha (l : ℤ)
  have hstep1 : ‖quadWeylSum N x t‖ ≤
      (Real.sqrt 2 / Real.sqrt (q : ℝ)) * ∑ l ∈ range q, ‖innerSum l‖ := by
    rw [hdecomp]
    calc
      ‖∑ l ∈ range q, quadPhaseCoeff a 0 q (l : ℤ) * innerSum l‖
          ≤ ∑ l ∈ range q, ‖quadPhaseCoeff a 0 q (l : ℤ) * innerSum l‖ := norm_sum_le _ _
      _ ≤ ∑ l ∈ range q, (Real.sqrt 2 / Real.sqrt (q : ℝ)) * ‖innerSum l‖ := by
          refine sum_le_sum fun l _ ↦ ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hcoeff l) (norm_nonneg _)
      _ = (Real.sqrt 2 / Real.sqrt (q : ℝ)) * ∑ l ∈ range q, ‖innerSum l‖ :=
          (mul_sum _ _ _).symm
  set z : ℕ → ℝ := fun l ↦ x + (l : ℝ) / (q : ℝ) - round (x + (l : ℝ) / (q : ℝ))
  let isBad : ℕ → Prop := fun l ↦ |z l| ≤ 4 / (q : ℝ) ∨ 1 / 2 - 2 / (q : ℝ) ≤ |z l|
  classical
  set bad := (range q).filter isBad
  set good := (range q).filter (fun l ↦ ¬ isBad l)
  have hsplit_sum : ∑ l ∈ range q, ‖innerSum l‖ =
      (∑ l ∈ bad, ‖innerSum l‖) + (∑ l ∈ good, ‖innerSum l‖) :=
    (sum_filter_add_sum_filter_not (range q) isBad (fun l ↦ ‖innerSum l‖)).symm
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNR_ge1
  have hsqrt_le_self : Real.sqrt (1 + Real.log (N : ℝ)) ≤ 1 + Real.log (N : ℝ) := by
    have h1 : 1 ≤ 1 + Real.log (N : ℝ) := by linarith
    have hsq : 1 + Real.log (N : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 2 := by nlinarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hbad_sum : ∑ l ∈ bad, ‖innerSum l‖ ≤
      512 * (1 + Real.log (N : ℝ)) * (N : ℝ) / (1 + (N : ℝ) * Real.sqrt |β|) := by
    have hunif : ∀ l ∈ bad, ‖innerSum l‖ ≤
        32 * (1 + Real.log (N : ℝ)) * (N : ℝ) / (1 + (N : ℝ) * Real.sqrt |β|) := by
      intro l _
      refine (norm_sum_Icc_exp_quad_le hN (x + (l : ℝ) / (q : ℝ)) hβ_le_N).trans ?_
      refine div_le_div_of_nonneg_right ?_ hden_pos.le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsqrt_le_self (by norm_num)) hNR_pos.le
    have hcard : (bad.card : ℝ) ≤ 16 := by exact_mod_cast card_badResidues_le q x
    calc
      ∑ l ∈ bad, ‖innerSum l‖
          ≤ ∑ _l ∈ bad,
              (32 * (1 + Real.log (N : ℝ)) * (N : ℝ) / (1 + (N : ℝ) * Real.sqrt |β|)) :=
            sum_le_sum hunif
      _ = (bad.card : ℝ) *
            (32 * (1 + Real.log (N : ℝ)) * (N : ℝ) / (1 + (N : ℝ) * Real.sqrt |β|)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ 16 * (32 * (1 + Real.log (N : ℝ)) * (N : ℝ) / (1 + (N : ℝ) * Real.sqrt |β|)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 512 * (1 + Real.log (N : ℝ)) * (N : ℝ) / (1 + (N : ℝ) * Real.sqrt |β|) := by ring
  have hgood_eq : good = (range q).filter
      (fun l : ℕ ↦ 4 / (q : ℝ) < |z l| ∧ |z l| < 1 / 2 - 2 / (q : ℝ)) := by
    ext l
    simp only [good, mem_filter, isBad, not_or, not_le]
  have hgood_sum : ∑ l ∈ good, ‖innerSum l‖ ≤ 6 * (q : ℝ) * (1 + Real.log (N : ℝ)) := by
    rw [hgood_eq]
    have hkl_each : ∀ l ∈ (range q).filter
        (fun l : ℕ ↦ 4 / (q : ℝ) < |z l| ∧ |z l| < 1 / 2 - 2 / (q : ℝ)),
        ‖innerSum l‖ ≤ 3 / |z l| := by
      intro l hl
      rcases (mem_filter.mp hl).2 with ⟨hlo, hhi⟩
      have hz_pos : 0 < |z l| := lt_trans (by positivity) hlo
      have h4Nβ : 4 * (N : ℝ) * |β| ≤ 4 / (q : ℝ) := by
        calc 4 * (N : ℝ) * |β| ≤ 4 * (N : ℝ) * (1 / ((q : ℝ) * (N : ℝ))) :=
              mul_le_mul_of_nonneg_left ht (by positivity)
          _ = 4 / (q : ℝ) := by field_simp
      have h2Nβ : 2 * (N : ℝ) * |β| ≤ 2 / (q : ℝ) := by
        calc 2 * (N : ℝ) * |β| ≤ 2 * (N : ℝ) * (1 / ((q : ℝ) * (N : ℝ))) :=
              mul_le_mul_of_nonneg_left ht (by positivity)
          _ = 2 / (q : ℝ) := by field_simp
      have hz_half : |z l| ≤ 1 / 2 := abs_sub_round _
      exact norm_sum_Icc_exp_quad_le_kusminLandau N (x + (l : ℝ) / (q : ℝ)) β hz_pos
        (h4Nβ.trans hlo.le) (by linarith)
    calc
      ∑ l ∈ (range q).filter (fun l : ℕ ↦ 4 / (q : ℝ) < |z l| ∧ |z l| < 1 / 2 - 2 / (q : ℝ)),
          ‖innerSum l‖
          ≤ ∑ l ∈ (range q).filter (fun l : ℕ ↦ 4 / (q : ℝ) < |z l| ∧ |z l| < 1 / 2 - 2 / (q : ℝ)),
              (3 / |z l|) := sum_le_sum hkl_each
      _ ≤ 6 * (q : ℝ) * (1 + Real.log (q : ℝ)) := sum_goodResidues_inv_le hq x
      _ ≤ 6 * (q : ℝ) * (1 + Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add_right (Real.log_le_log hqR_pos hqN_R) 1)
            (by positivity)
  have hq_den_le : (q : ℝ) * (1 + (N : ℝ) * Real.sqrt |β|) ≤ 2 * (N : ℝ) := by
    have h1 : (q : ℝ) * (N : ℝ) * Real.sqrt |β| ≤ (N : ℝ) := by
      have hsq : ((q : ℝ) * (N : ℝ) * Real.sqrt |β|) ^ 2 ≤ (N : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (abs_nonneg β)]
        have hm := mul_le_mul_of_nonneg_left ht (sq_nonneg ((q : ℝ) * (N : ℝ)))
        have hs : ((q : ℝ) * (N : ℝ)) ^ 2 * (1 / ((q : ℝ) * (N : ℝ))) = (q : ℝ) * (N : ℝ) := by
          field_simp
        rw [hs] at hm
        nlinarith
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hNR_pos.le] at hrt
    linarith
  have hq_le_div : (q : ℝ) ≤ 2 * (N : ℝ) / (1 + (N : ℝ) * Real.sqrt |β|) :=
    (le_div_iff₀ hden_pos).mpr hq_den_le
  have hgood_bound : ∑ l ∈ good, ‖innerSum l‖ ≤
      12 * (1 + Real.log (N : ℝ)) * (N : ℝ) / (1 + (N : ℝ) * Real.sqrt |β|) := by
    calc
      ∑ l ∈ good, ‖innerSum l‖
          ≤ 6 * (1 + Real.log (N : ℝ)) * (q : ℝ) := by linarith
      _ ≤ 6 * (1 + Real.log (N : ℝ)) * (2 * (N : ℝ) / (1 + (N : ℝ) * Real.sqrt |β|)) :=
          mul_le_mul_of_nonneg_left hq_le_div (by positivity)
      _ = 12 * (1 + Real.log (N : ℝ)) * (N : ℝ) / (1 + (N : ℝ) * Real.sqrt |β|) := by ring
  have htotal_inner : ∑ l ∈ range q, ‖innerSum l‖ ≤
      524 * (1 + Real.log (N : ℝ)) * (N : ℝ) / (1 + (N : ℝ) * Real.sqrt |β|) := by
    rw [hsplit_sum]
    linarith [show 512 * (1 + Real.log (N : ℝ)) * (N : ℝ) / (1 + (N : ℝ) * Real.sqrt |β|) +
      12 * (1 + Real.log (N : ℝ)) * (N : ℝ) / (1 + (N : ℝ) * Real.sqrt |β|) =
      524 * (1 + Real.log (N : ℝ)) * (N : ℝ) / (1 + (N : ℝ) * Real.sqrt |β|) by ring]
  refine hstep1.trans ?_
  calc
    (Real.sqrt 2 / Real.sqrt (q : ℝ)) * ∑ l ∈ range q, ‖innerSum l‖
        ≤ (Real.sqrt 2 / Real.sqrt (q : ℝ)) *
            (524 * (1 + Real.log (N : ℝ)) * (N : ℝ) / (1 + (N : ℝ) * Real.sqrt |β|)) :=
          mul_le_mul_of_nonneg_left htotal_inner (by positivity)
    _ = bourgainDispersiveConst * (1 + Real.log (N : ℝ)) *
          ((N : ℝ) / (Real.sqrt (q : ℝ) * (1 + (N : ℝ) * Real.sqrt |β|))) := by
        rw [bourgainDispersiveConst_def]
        field_simp [hsqrtq_pos.ne', hden_pos.ne']

/-- Existential constant form of `GaussSum.norm_quadWeylSum_le_bourgain`. -/
public theorem exists_pos_norm_quadWeylSum_le_bourgain :
    ∃ C > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ {q : ℕ}, 1 ≤ q → q ≤ N → ∀ {a : ℤ},
      Nat.Coprime a.natAbs q → ∀ (x : ℝ) {t : ℝ},
        |t - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (N : ℝ)) →
        ‖quadWeylSum N x t‖ ≤
          C * (1 + Real.log (N : ℝ)) *
            ((N : ℝ) / (Real.sqrt (q : ℝ) * (1 + (N : ℝ) * Real.sqrt |t - (a : ℝ) / (q : ℝ)|))) :=
  ⟨bourgainDispersiveConst, bourgainDispersiveConst_pos,
    fun {_} hN {_} hq hqN {_} ha x {_} ht ↦ norm_quadWeylSum_le_bourgain hN hq hqN ha x ht⟩

/-- **Bourgain's dispersive estimate for quadratic Weyl sums** (pure $\log N$ form for $N \ge 2$):
for all integers $N \ge 2$, $1 \le q \le N$, $a \in \mathbb{Z}$ with $\gcd(|a|, q) = 1$, and all
$x, t \in \mathbb{R}$ satisfying $|t - a / q| \le 1 / (q N)$,
$$\|W_N(x, t)\| \le C_{\mathrm{B}} (1 + (\log 2)^{-1})\,(\log N)\,
  \frac{N}{\sqrt{q}\,(1 + N \sqrt{|t - a / q|})}.$$ -/
public theorem norm_quadWeylSum_le_bourgain_log {N : ℕ} (hN : 2 ≤ N) {q : ℕ} (hq : 1 ≤ q)
    (hqN : q ≤ N) {a : ℤ} (ha : Nat.Coprime a.natAbs q) (x : ℝ) {t : ℝ}
    (ht : |t - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (N : ℝ))) :
    ‖quadWeylSum N x t‖ ≤
      (bourgainDispersiveConst * (1 + 1 / Real.log 2)) * Real.log (N : ℝ) *
        ((N : ℝ) / (Real.sqrt (q : ℝ) * (1 + (N : ℝ) * Real.sqrt |t - (a : ℝ) / (q : ℝ)|))) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hN)
  have hone_le : 1 ≤ (1 / Real.log 2) * Real.log (N : ℝ) := by
    rwa [one_div_mul_eq_div, one_le_div hlog2_pos]
  have h1_add_log : 1 + Real.log (N : ℝ) ≤ (1 + 1 / Real.log 2) * Real.log (N : ℝ) := by
    linarith
  refine (norm_quadWeylSum_le_bourgain (by omega) hq hqN ha x ht).trans ?_
  have hfac_nn : 0 ≤ (N : ℝ) /
      (Real.sqrt (q : ℝ) * (1 + (N : ℝ) * Real.sqrt |t - (a : ℝ) / (q : ℝ)|)) := by positivity
  have hstep : bourgainDispersiveConst * (1 + Real.log (N : ℝ)) ≤
      (bourgainDispersiveConst * (1 + 1 / Real.log 2)) * Real.log (N : ℝ) := by
    calc bourgainDispersiveConst * (1 + Real.log (N : ℝ))
        ≤ bourgainDispersiveConst * ((1 + 1 / Real.log 2) * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left h1_add_log bourgainDispersiveConst_pos.le
      _ = (bourgainDispersiveConst * (1 + 1 / Real.log 2)) * Real.log (N : ℝ) := by ring
  exact mul_le_mul_of_nonneg_right hstep hfac_nn

/-- Existential constant form of Bourgain's dispersive estimate with pure $\log N$ factor for
$N \ge 2$. -/
public theorem exists_pos_norm_quadWeylSum_le_bourgain_log :
    ∃ C > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {q : ℕ}, 1 ≤ q → q ≤ N → ∀ {a : ℤ},
      Nat.Coprime a.natAbs q → ∀ (x : ℝ) {t : ℝ},
        |t - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (N : ℝ)) →
        ‖quadWeylSum N x t‖ ≤
          C * Real.log (N : ℝ) *
            ((N : ℝ) / (Real.sqrt (q : ℝ) * (1 + (N : ℝ) * Real.sqrt |t - (a : ℝ) / (q : ℝ)|))) :=
  ⟨bourgainDispersiveConst * (1 + 1 / Real.log 2),
    mul_pos bourgainDispersiveConst_pos (add_pos_of_pos_of_nonneg zero_lt_one
      (one_div_nonneg.mpr (Real.log_nonneg (by norm_num)))),
    fun {_} hN {_} hq hqN {_} ha x {_} ht ↦ norm_quadWeylSum_le_bourgain_log hN hq hqN ha x ht⟩

/-- Bourgain's major-arc dispersive estimate stated directly for the unit-coefficient periodic
linear Schrödinger evolution `AddCircle.periodicSchrodingerSum (fun _ ↦ 1) (Finset.Icc 1 N) x t`
($N \ge 2$). -/
public theorem norm_periodicSchrodingerSum_one_le_bourgain_log {N : ℕ} (hN : 2 ≤ N)
    {q : ℕ} (hq : 1 ≤ q) (hqN : q ≤ N) {a : ℤ} (ha : Nat.Coprime a.natAbs q) (x : ℝ) {t : ℝ}
    (ht : |t - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (N : ℝ))) :
    ‖AddCircle.periodicSchrodingerSum (fun _ ↦ 1) (Icc (1 : ℤ) (N : ℤ)) x t‖ ≤
      (bourgainDispersiveConst * (1 + 1 / Real.log 2)) * Real.log (N : ℝ) *
        ((N : ℝ) / (Real.sqrt (q : ℝ) * (1 + (N : ℝ) * Real.sqrt |t - (a : ℝ) / (q : ℝ)|))) := by
  rw [← quadWeylSum_eq_periodicSchrodingerSum]
  exact norm_quadWeylSum_le_bourgain_log hN hq hqN ha x ht

end GaussSum
