/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Enumerative.HardyRamanujan.CircleMethod
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import PaperLib.NumberTheory.QSeries.EtaAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.Complex.Sqrt

/-!
# Hardy–Ramanujan–Odlyzko Asymptotic Formula for Integer Partitions

This module derives an unconditional proof under standard Lean axioms of the
Hardy–Ramanujan–Odlyzko asymptotic formula with quantitative $O(n^{-1/2})$ relative error for the
unrestricted integer partition function `Fintype.card (Nat.Partition n)`, combining the
circle-method integral representation
(`PaperLib.Combinatorics.Enumerative.HardyRamanujan.CircleMethod`) with Dedekind-eta modular
inversion (`QSeries.EtaAsymptotics`).

## Main declarations

* `PaperLib.Nat.Partition.boltzmannZ_le_mul_sqrt_mul_exp`: modular upper bound on `boltzmannZ t`
  for $0 < t \le 1$, giving $Z(t) \le 3\sqrt{t / (2\pi)}\exp(\pi^2 / (6t))$.
* `PaperLib.Nat.Partition.isBigO_card_partition_div_sub_one`: Hardy–Ramanujan–Odlyzko asymptotic
  with $O(n^{-1/2})$ relative error:
  $$p(n) \Big/ \Bigl(\frac{1}{4n\sqrt{3}}\exp\bigl(\pi\sqrt{2n/3}\bigr)\Bigr) - 1
    = O\bigl(n^{-1/2}\bigr).$$
* `PaperLib.Nat.Partition.isEquivalent_card_partition_hardyRamanujan`: first-order asymptotic
  equivalence $p(n) \sim \frac{1}{4n\sqrt{3}}\exp\bigl(\pi\sqrt{2n/3}\bigr)$.
* `PaperLib.Nat.Partition.boltzmannZ_one_le_three_mul_exp`: concrete witness at $t = 1$.

## References

* G. H. Hardy and S. Ramanujan, *Asymptotic Formulaae in Combinatory Analysis*, Proc. London Math.
  Soc. (2) **17** (1918), 75–115, `doi:10.1112/plms/s2-17.1.75`.
* H. Rademacher, *A Convergent Series for the Partition Function p(n)*, Proc. Natl. Acad. Sci. USA
  **23** (1937), 78–84, `doi:10.1073/pnas.23.2.78`.
* G. E. Andrews, *The Theory of Partitions*, Cambridge University Press, 1984,
  `doi:10.1017/cbo9780511608650`.
* B. Fristedt, *The Structure of Random Partitions of Large Integers*, Trans. Amer. Math. Soc.
  **337** (1993), 703–735, `doi:10.1090/s0002-9947-1993-1094553-1`.
-/

public section

open MeasureTheory Filter Asymptotics Complex Topology
open scoped BigOperators Real Nat

namespace PaperLib.Nat.Partition

open _root_.Nat.Partition

/-! ### Boltzmann Partition Function Upper Bound -/

private lemma real_exp_neg_two_le_quarter : Real.exp (-2) ≤ 1 / 4 := by
  have hexp : (4 : ℝ) ≤ Real.exp 2 := by
    have h1 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ Real.exp 1 ^ 2 := by gcongr
      _ = Real.exp 2 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) hexp

/-- Modular upper bound for Euler's partition generating function `boltzmannZ t`: for all
$0 < t \le 1$, $Z(t) \le 3\sqrt{t / (2\pi)} \exp(\pi^2 / (6t))$. -/
theorem boltzmannZ_le_mul_sqrt_mul_exp {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    boltzmannZ t ≤ 3 * Real.sqrt (t / (2 * Real.pi)) * Real.exp (Real.pi ^ 2 / (6 * t)) := by
  have hqR : |Real.exp (-t)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith
  have hmod := QSeries.inv_qPochhammerInf_cexp_neg_eq (z := (t : ℂ)) (by simpa using ht0)
  have hZ : (boltzmannZ t : ℂ) =
      (TauCeti.qPochhammerInf (Complex.exp (-(t : ℂ))) (Complex.exp (-(t : ℂ))))⁻¹ := by
    rw [boltzmannZ_eq_inv_qPochhammerInf ht0, Complex.ofReal_inv,
      QSeries.qPochhammerInf_ofReal _ hqR, Complex.ofReal_exp, Complex.ofReal_neg]
  rw [← hZ] at hmod
  have hnorm := congrArg (‖·‖) hmod
  rw [Complex.norm_real, Real.norm_of_nonneg (boltzmannZ_pos ht0).le, norm_mul, norm_mul] at hnorm
  have hsqrt : ‖((t : ℂ) / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2)‖ =
      Real.sqrt (t / (2 * Real.pi)) := by
    rw [show ((t : ℂ) / (2 * (Real.pi : ℂ))) = ((t / (2 * Real.pi) : ℝ) : ℂ) by
        push_cast; ring,
      show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.ofReal_re, Real.sqrt_eq_rpow]
  have hexp_norm : ‖Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * (t : ℂ)) - (t : ℂ) / 24)‖ ≤
      Real.exp (Real.pi ^ 2 / (6 * t)) := by
    rw [show ((Real.pi : ℂ) ^ 2 / (6 * (t : ℂ)) - (t : ℂ) / 24) =
        ((Real.pi ^ 2 / (6 * t) - t / 24 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_ofReal, Real.exp_le_exp]
    linarith
  let q₂ : ℂ := Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / (t : ℂ))
  have harg₂ : 2 ≤ 4 * Real.pi ^ 2 / t := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    rw [le_div_iff₀ ht0]; nlinarith
  have hq₂ : ‖q₂‖ ≤ 1 / 4 := by
    dsimp only [q₂]
    rw [show -4 * (Real.pi : ℂ) ^ 2 / (t : ℂ) = ((-(4 * Real.pi ^ 2 / t) : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_exp_ofReal]
    exact (Real.exp_le_exp.mpr (by linarith)).trans real_exp_neg_two_le_quarter
  have hP₄ : ‖(TauCeti.qPochhammerInf q₂ q₂)⁻¹‖ ≤ 3 := by
    have hdiff := norm_inv_qPochhammerInf_sub_one_le hq₂
    have htri := norm_sub_le ((TauCeti.qPochhammerInf q₂ q₂)⁻¹ - 1) (-1)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_one] at htri
    linarith
  rw [hnorm, hsqrt]
  have h1 : ‖Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * (t : ℂ)) - (t : ℂ) / 24)‖ *
      ‖(TauCeti.qPochhammerInf q₂ q₂)⁻¹‖ ≤ Real.exp (Real.pi ^ 2 / (6 * t)) * 3 :=
    mul_le_mul hexp_norm hP₄ (norm_nonneg _) (Real.exp_pos _).le
  calc Real.sqrt (t / (2 * Real.pi)) *
        ‖Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * (t : ℂ)) - (t : ℂ) / 24)‖ *
        ‖(TauCeti.qPochhammerInf q₂ q₂)⁻¹‖
      = Real.sqrt (t / (2 * Real.pi)) *
          (‖Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * (t : ℂ)) - (t : ℂ) / 24)‖ *
            ‖(TauCeti.qPochhammerInf q₂ q₂)⁻¹‖) := by ring
    _ ≤ Real.sqrt (t / (2 * Real.pi)) * (Real.exp (Real.pi ^ 2 / (6 * t)) * 3) :=
        mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    _ = 3 * Real.sqrt (t / (2 * Real.pi)) * Real.exp (Real.pi ^ 2 / (6 * t)) := by ring

private lemma boltzmannZ_le_three_mul_exp {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    boltzmannZ t ≤ 3 * Real.exp (Real.pi ^ 2 / (6 * t)) := by
  have h := boltzmannZ_le_mul_sqrt_mul_exp ht0 ht1
  have hsqrt : Real.sqrt (t / (2 * Real.pi)) ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one (by positivity)]; linarith [Real.pi_gt_three]
  calc boltzmannZ t ≤ 3 * Real.sqrt (t / (2 * Real.pi)) * Real.exp (Real.pi ^ 2 / (6 * t)) := h
    _ ≤ 3 * 1 * Real.exp (Real.pi ^ 2 / (6 * t)) := by gcongr
    _ = 3 * Real.exp (Real.pi ^ 2 / (6 * t)) := by ring

/-! ### Saddle-Point Parameters and Central-Arc Identities -/

private noncomputable def hrParamT (n : ℕ) : ℝ :=
  Real.pi / Real.sqrt (6 * (n : ℝ))

private noncomputable def hrParamA (n : ℕ) : ℝ :=
  Real.pi * Real.sqrt ((n : ℝ) / 6)

private noncomputable def hrLeadingTerm (n : ℕ) : ℝ :=
  (1 / (4 * (n : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3))

private noncomputable def hrCircleIntegrand (t : ℝ) (n : ℕ) (θ : ℝ) : ℂ :=
  Complex.exp (((t : ℂ) - Complex.I * (θ : ℂ)) * (n : ℂ)) *
    (TauCeti.qPochhammerInf (Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ))))
      (Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ)))))⁻¹

private lemma hrParamT_pos {n : ℕ} (hn : 1 ≤ n) : 0 < hrParamT n := by
  unfold hrParamT; positivity

private lemma hrParamA_pos {n : ℕ} (hn : 1 ≤ n) : 0 < hrParamA n := by
  unfold hrParamA; positivity

private lemma hrLeadingTerm_pos {n : ℕ} (hn : 1 ≤ n) : 0 < hrLeadingTerm n := by
  unfold hrLeadingTerm; positivity

private lemma hrParam_identities {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * hrParamT n = hrParamA n ∧
      Real.pi ^ 2 / (6 * hrParamT n) = hrParamA n ∧
      2 * hrParamA n = Real.pi * Real.sqrt (2 * (n : ℝ) / 3) ∧
      (2 * Real.pi)⁻¹ * hrParamT n * Real.sqrt (hrParamT n / (2 * Real.pi)) =
        (1 / (4 * (n : ℝ) * Real.sqrt 3)) * Real.sqrt (hrParamA n / Real.pi) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs6 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : (n : ℝ) * hrParamT n = hrParamA n := by
    rw [hrParamT, hrParamA, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_div hn0.le]
    calc (n : ℝ) * (Real.pi / (Real.sqrt 6 * Real.sqrt n))
        = (Real.sqrt n * Real.sqrt n) * (Real.pi / (Real.sqrt 6 * Real.sqrt n)) := by
          rw [Real.mul_self_sqrt hn0.le]
      _ = Real.pi * (Real.sqrt n / Real.sqrt 6) := by field_simp [hs6.ne', hsn.ne']
  have h2 : Real.pi ^ 2 / (6 * hrParamT n) = hrParamA n := by
    rw [hrParamT, hrParamA, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_div hn0.le]
    calc Real.pi ^ 2 / (6 * (Real.pi / (Real.sqrt 6 * Real.sqrt n)))
        = Real.pi ^ 2 / ((Real.sqrt 6 * Real.sqrt 6) *
            (Real.pi / (Real.sqrt 6 * Real.sqrt n))) := by rw [Real.mul_self_sqrt (by norm_num)]
      _ = Real.pi * (Real.sqrt n / Real.sqrt 6) := by field_simp [hs6.ne', hsn.ne', hpi]
  have h3 : 2 * hrParamA n = Real.pi * Real.sqrt (2 * (n : ℝ) / 3) := by
    rw [hrParamA, show 2 * (n : ℝ) / 3 = (2 : ℝ) ^ 2 * ((n : ℝ) / 6) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    ring
  have h4 : (2 * Real.pi)⁻¹ * hrParamT n * Real.sqrt (hrParamT n / (2 * Real.pi)) =
      (1 / (4 * (n : ℝ) * Real.sqrt 3)) * Real.sqrt (hrParamA n / Real.pi) := by
    have ht0 := hrParamT_pos hn
    have ha0 := hrParamA_pos hn
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    have hsn6 : 0 < Real.sqrt (6 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hlhs : ((2 * Real.pi)⁻¹ * hrParamT n * Real.sqrt (hrParamT n / (2 * Real.pi))) ^ 2 =
        1 / (48 * (n : ℝ) * Real.sqrt (6 * (n : ℝ))) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), inv_pow, hrParamT, div_pow,
        Real.sq_sqrt (by positivity)]
      field_simp [hpi, hsn6.ne']; norm_num
    have hrhs : ((1 / (4 * (n : ℝ) * Real.sqrt 3)) * Real.sqrt (hrParamA n / Real.pi)) ^ 2 =
        Real.sqrt ((n : ℝ) / 6) / (48 * (n : ℝ) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), one_div, inv_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by norm_num), hrParamA]
      field_simp [hpi, hn0.ne']; norm_num
    rw [hlhs, hrhs, div_eq_div_iff (by positivity) (by positivity)]
    have hrel : Real.sqrt ((n : ℝ) / 6) * Real.sqrt (6 * (n : ℝ)) = (n : ℝ) := by
      rw [← Real.sqrt_mul (by positivity),
        show ((n : ℝ) / 6) * (6 * (n : ℝ)) = (n : ℝ) ^ 2 by ring, Real.sqrt_sq hn0.le]
    calc 1 * (48 * (n : ℝ) ^ 2) = 48 * (n : ℝ) * (Real.sqrt ((n : ℝ) / 6) *
          Real.sqrt (6 * (n : ℝ))) := by rw [hrel]; ring
      _ = Real.sqrt ((n : ℝ) / 6) * (48 * (n : ℝ) * Real.sqrt (6 * (n : ℝ))) := by ring
  exact ⟨h1, h2, h3, h4⟩

private lemma hrParam_large_bounds {n : ℕ} (hn : 4096 ≤ n) :
    64 ≤ hrParamA n ∧ hrParamT n ≤ 1 / 2 ∧ (hrParamA n) ^ (-(1 / 3 : ℝ)) ≤ 1 / 4 ∧
      1 ≤ Real.sqrt (hrParamA n) * (hrParamA n) ^ (-(1 / 3 : ℝ)) ∧
      hrParamT n * (hrParamA n) ^ (-(1 / 3 : ℝ)) ≤ Real.pi := by
  have hnR : (4096 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hA64 : 64 ≤ hrParamA n := by
    rw [hrParamA]
    have hsq : (26 : ℝ) ≤ Real.sqrt ((n : ℝ) / 6) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
    nlinarith
  have ht_half : hrParamT n ≤ 1 / 2 := by
    rw [hrParamT, div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have hsq : (8 : ℝ) ≤ Real.sqrt (6 * (n : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
    linarith [Real.pi_lt_four]
  have hApos : 0 < hrParamA n := by linarith
  have hx0_le : (hrParamA n) ^ (-(1 / 3 : ℝ)) ≤ 1 / 4 := by
    have h64 : (64 : ℝ) ^ (-(1 / 3 : ℝ)) = 1 / 4 := by
      rw [show (64 : ℝ) = (4 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num [Real.rpow_neg_one]
    rw [← h64]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) hA64 (by norm_num)
  have hR_ge : 1 ≤ Real.sqrt (hrParamA n) * (hrParamA n) ^ (-(1 / 3 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hApos,
      show (1 / 2 : ℝ) + -(1 / 3 : ℝ) = 1 / 6 by norm_num]
    exact Real.one_le_rpow (by linarith) (by norm_num)
  have hdelta_le : hrParamT n * (hrParamA n) ^ (-(1 / 3 : ℝ)) ≤ Real.pi := by
    calc hrParamT n * (hrParamA n) ^ (-(1 / 3 : ℝ)) ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) :=
          mul_le_mul ht_half hx0_le (Real.rpow_nonneg hApos.le _) (by norm_num)
      _ ≤ Real.pi := by linarith
  exact ⟨hA64, ht_half, hx0_le, hR_ge, hdelta_le⟩

private noncomputable def hrModErrorFactor (t A x : ℝ) : ℂ :=
  let z : ℂ := (t : ℂ) * (1 - Complex.I * (x : ℂ))
  (1 - Complex.I * (x : ℂ)) ^ ((1 : ℂ) / 2) *
    Complex.exp (-Complex.I * (A : ℂ) * (x : ℂ) ^ 3 / (1 - Complex.I * (x : ℂ))) *
    Complex.exp (-(z / 24)) *
    (TauCeti.qPochhammerInf (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / z))
      (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / z)))⁻¹

private lemma hrCircleIntegrand_central_eq {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (2 * Real.pi)⁻¹ * hrParamT n * (hrCircleIntegrand (hrParamT n) n (hrParamT n * x)).re =
      hrLeadingTerm n * (Real.sqrt (hrParamA n / Real.pi) * Real.exp (-(hrParamA n * x ^ 2)) *
        (hrModErrorFactor (hrParamT n) (hrParamA n) x).re) := by
  set t : ℝ := hrParamT n
  set A : ℝ := hrParamA n
  have ht0 : 0 < t := hrParamT_pos hn
  rcases hrParam_identities hn with ⟨hnt, hpiA, h2A, hpre⟩
  let z : ℂ := (t : ℂ) * (1 - Complex.I * (x : ℂ))
  have hz_eq : (t : ℂ) - Complex.I * ((t * x : ℝ) : ℂ) = z := by dsimp only [z]; push_cast; ring
  have hz_re : 0 < z.re := by
    have hre : z.re = t := by dsimp only [z]; simp [Complex.mul_re]
    linarith
  have hmod := QSeries.inv_qPochhammerInf_cexp_neg_eq hz_re
  have hsqrt_split : (z / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2) =
      ((Real.sqrt (t / (2 * Real.pi)) : ℝ) : ℂ) * (1 - Complex.I * (x : ℂ)) ^ ((1 : ℂ) / 2) := by
    rw [show z / (2 * (Real.pi : ℂ)) = ((t / (2 * Real.pi) : ℝ) : ℂ) * (1 - Complex.I * (x : ℂ))
        by dsimp only [z]; push_cast; ring,
      Complex.ofReal_mul_cpow (by positivity),
      show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
  have h1ix_ne : (1 : ℂ) - Complex.I * (x : ℂ) ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre
  have hexp_id : z * (n : ℂ) + ((Real.pi : ℂ) ^ 2 / (6 * z) - z / 24) =
      (((2 * A - A * x ^ 2 : ℝ) : ℂ)) +
        (-Complex.I * (A : ℂ) * (x : ℂ) ^ 3 / (1 - Complex.I * (x : ℂ)) + -(z / 24)) := by
    have hntC : (n : ℂ) * (t : ℂ) = (A : ℂ) := by exact_mod_cast hnt
    have hpiAC : (Real.pi : ℂ) ^ 2 = 6 * (t : ℂ) * (A : ℂ) := by
      have h : Real.pi ^ 2 = 6 * t * A := by
        change Real.pi ^ 2 = 6 * hrParamT n * hrParamA n
        rw [← hpiA]; field_simp [(hrParamT_pos hn).ne']
      exact_mod_cast h
    have hzn : z * (n : ℂ) = (A : ℂ) * (1 - Complex.I * (x : ℂ)) := by
      dsimp only [z]; rw [mul_right_comm, mul_comm (t : ℂ) (n : ℂ), hntC]
    have hpi6z : (Real.pi : ℂ) ^ 2 / (6 * z) = (A : ℂ) / (1 - Complex.I * (x : ℂ)) := by
      dsimp only [z]; rw [hpiAC]
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
      field_simp [htC, h1ix_ne]
    have hcore : (A : ℂ) * (1 - Complex.I * (x : ℂ)) + (A : ℂ) / (1 - Complex.I * (x : ℂ)) =
        ((2 * A - A * x ^ 2 : ℝ) : ℂ) +
          -Complex.I * (A : ℂ) * (x : ℂ) ^ 3 / (1 - Complex.I * (x : ℂ)) := by
      field_simp [h1ix_ne]; push_cast; ring_nf; simp [Complex.I_sq]; ring
    rw [show z * (n : ℂ) + ((Real.pi : ℂ) ^ 2 / (6 * z) - z / 24) =
        (z * (n : ℂ) + (Real.pi : ℂ) ^ 2 / (6 * z)) - z / 24 by ring, hzn, hpi6z, hcore]
    ring
  have hfull : hrCircleIntegrand t n (t * x) =
      ((Real.sqrt (t / (2 * Real.pi)) * Real.exp (2 * A) * Real.exp (-(A * x ^ 2)) : ℝ) : ℂ) *
        hrModErrorFactor t A x := by
    have hexp_mul : Complex.exp (z * (n : ℂ)) *
        Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * z) - z / 24) =
        ((Real.exp (2 * A) * Real.exp (-(A * x ^ 2)) : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * (A : ℂ) * (x : ℂ) ^ 3 / (1 - Complex.I * (x : ℂ))) *
            Complex.exp (-(z / 24))) := by
      rw [← Complex.exp_add, hexp_id, Complex.exp_add, Complex.exp_add, Complex.ofReal_mul,
        Complex.ofReal_exp, Complex.ofReal_exp]
      push_cast
      rw [show (2 * (A : ℂ) - (A : ℂ) * (x : ℂ) ^ 2) =
          (2 * (A : ℂ)) + -((A : ℂ) * (x : ℂ) ^ 2) by ring, Complex.exp_add]
    have hlhs : hrCircleIntegrand t n (t * x) =
        ((Real.sqrt (t / (2 * Real.pi)) : ℝ) : ℂ) *
          (Complex.exp (z * (n : ℂ)) * Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * z) - z / 24)) *
          ((1 - Complex.I * (x : ℂ)) ^ ((1 : ℂ) / 2) *
            (TauCeti.qPochhammerInf (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / z))
              (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / z)))⁻¹) := by
      unfold hrCircleIntegrand; rw [hz_eq, hmod, hsqrt_split]; ring
    rw [hlhs, hexp_mul]
    unfold hrModErrorFactor; push_cast; ring
  rw [hfull, Complex.re_ofReal_mul]
  calc (2 * Real.pi)⁻¹ * t *
        (Real.sqrt (t / (2 * Real.pi)) * Real.exp (2 * A) * Real.exp (-(A * x ^ 2)) *
          (hrModErrorFactor t A x).re)
      = ((2 * Real.pi)⁻¹ * t * Real.sqrt (t / (2 * Real.pi))) * Real.exp (2 * A) *
          Real.exp (-(A * x ^ 2)) * (hrModErrorFactor t A x).re := by ring
    _ = ((1 / (4 * (n : ℝ) * Real.sqrt 3)) * Real.sqrt (A / Real.pi)) *
          Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) *
          Real.exp (-(A * x ^ 2)) * (hrModErrorFactor t A x).re := by rw [hpre, h2A]
    _ = hrLeadingTerm n * (Real.sqrt (A / Real.pi) * Real.exp (-(A * x ^ 2)) *
          (hrModErrorFactor t A x).re) := by unfold hrLeadingTerm; ring

/-! ### Central-Arc Factor Perturbation Bounds -/

private lemma hrModProd_re_sub_one_le {P₁ P₂ P₃ P₄ Q₁ Q₂ : ℂ} {x A t : ℝ}
    (ht0 : 0 ≤ t) (hx2 : 0 ≤ x ^ 2) (hAx4 : 0 ≤ A * x ^ 4) (hAx6 : 0 ≤ A ^ 2 * x ^ 6)
    (hPQ₁ : ‖P₁ - Q₁‖ ≤ x ^ 2 / 4) (hP₂ : ‖P₂‖ ≤ 3) (hQ₁ : ‖Q₁‖ ≤ 2)
    (hPQ₂ : ‖P₂ - Q₂‖ ≤ A * x ^ 4 + A ^ 2 * x ^ 6) (hQ₂ : ‖Q₂‖ ≤ 2)
    (hP₃ : ‖P₃‖ ≤ 1) (hP₃₁ : ‖P₃ - 1‖ ≤ t) (hP₄ : ‖P₄‖ ≤ 3) (hP₄₁ : ‖P₄ - 1‖ ≤ 4 * t)
    (hQ₁₂ : |(Q₁ * Q₂).re - 1| ≤ A * x ^ 4) :
    |(P₁ * P₂ * P₃ * P₄).re - 1| ≤
      3 * x ^ 2 + 7 * A * x ^ 4 + 6 * A ^ 2 * x ^ 6 + 28 * t := by
  have hQ₁₂_le : ‖Q₁ * Q₂‖ ≤ 4 := by
    have := mul_le_mul hQ₁ hQ₂ (norm_nonneg _) (by norm_num)
    rw [norm_mul]; linarith
  have hP₁₂ : ‖P₁ * P₂ - Q₁ * Q₂‖ ≤ x ^ 2 + 2 * A * x ^ 4 + 2 * A ^ 2 * x ^ 6 := by
    rw [show P₁ * P₂ - Q₁ * Q₂ = (P₁ - Q₁) * P₂ + Q₁ * (P₂ - Q₂) by ring]
    have hm1 := mul_le_mul hPQ₁ hP₂ (norm_nonneg _) (by positivity)
    have hm2 := mul_le_mul hQ₁ hPQ₂ (norm_nonneg _) (by norm_num)
    have htri := (norm_add_le ((P₁ - Q₁) * P₂) (Q₁ * (P₂ - Q₂))).trans
      (by rw [norm_mul, norm_mul])
    linarith
  have hP₃₄_le : ‖P₃ * P₄‖ ≤ 3 := by
    have := mul_le_mul hP₃ hP₄ (norm_nonneg _) (by norm_num)
    rw [norm_mul]; linarith
  have hP₃₄_sub : ‖P₃ * P₄ - 1‖ ≤ 7 * t := by
    rw [show P₃ * P₄ - 1 = (P₃ - 1) * P₄ + (P₄ - 1) by ring]
    have hm := mul_le_mul hP₃₁ hP₄ (norm_nonneg _) ht0
    have htri := (norm_add_le ((P₃ - 1) * P₄) (P₄ - 1)).trans (by rw [norm_mul])
    linarith
  have hprod : ‖P₁ * P₂ * P₃ * P₄ - Q₁ * Q₂‖ ≤
      3 * x ^ 2 + 6 * A * x ^ 4 + 6 * A ^ 2 * x ^ 6 + 28 * t := by
    rw [show P₁ * P₂ * P₃ * P₄ - Q₁ * Q₂ =
        (P₁ * P₂ - Q₁ * Q₂) * (P₃ * P₄) + (Q₁ * Q₂) * (P₃ * P₄ - 1) by ring]
    have ha1 := mul_le_mul hP₁₂ hP₃₄_le (norm_nonneg _) (by linarith)
    have ha2 := mul_le_mul hQ₁₂_le hP₃₄_sub (norm_nonneg _) (by norm_num)
    have htri := (norm_add_le ((P₁ * P₂ - Q₁ * Q₂) * (P₃ * P₄))
      ((Q₁ * Q₂) * (P₃ * P₄ - 1))).trans (by rw [norm_mul ((P₁ * P₂ - Q₁ * Q₂)),
        norm_mul (Q₁ * Q₂)])
    linarith
  have htri : |(P₁ * P₂ * P₃ * P₄).re - 1| ≤
      ‖P₁ * P₂ * P₃ * P₄ - Q₁ * Q₂‖ + |(Q₁ * Q₂).re - 1| := by
    rw [show (P₁ * P₂ * P₃ * P₄).re - 1 =
        (P₁ * P₂ * P₃ * P₄ - Q₁ * Q₂).re + ((Q₁ * Q₂).re - 1) by simp]
    have hre := Complex.abs_re_le_norm (P₁ * P₂ * P₃ * P₄ - Q₁ * Q₂)
    linarith [abs_add_le (P₁ * P₂ * P₃ * P₄ - Q₁ * Q₂).re ((Q₁ * Q₂).re - 1)]
  linarith

private lemma hrMod_tail_factors_bound {t x : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) (hx1 : |x| ≤ 1) :
    let z : ℂ := (t : ℂ) * (1 - Complex.I * (x : ℂ))
    let q₁ : ℂ := Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / z)
    let P₃ : ℂ := Complex.exp (-(z / 24))
    let P₄ : ℂ := (TauCeti.qPochhammerInf q₁ q₁)⁻¹
    ‖P₃‖ ≤ 1 ∧ ‖P₃ - 1‖ ≤ t ∧ ‖P₄‖ ≤ 3 ∧ ‖P₄ - 1‖ ≤ 4 * t := by
  intro z q₁ P₃ P₄
  have hP₃_le : ‖P₃‖ ≤ 1 := by
    dsimp only [P₃, z]; rw [Complex.norm_exp, Real.exp_le_one_iff]
    have hre : (-((t : ℂ) * (1 - Complex.I * (x : ℂ)) / 24)).re = -(t / 24) := by
      simp [Complex.mul_re]
    rw [hre]; linarith
  have hu_bd : ‖(1 : ℂ) - Complex.I * (x : ℂ)‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by simp [Complex.norm_real]; linarith)
  have hP₃_sub : ‖P₃ - 1‖ ≤ t := by
    have hzn2 : 2 * ‖-(z / 24)‖ ≤ t := by
      dsimp only [z]
      rw [norm_neg, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      norm_num; nlinarith [norm_nonneg ((1 : ℂ) - Complex.I * (x : ℂ))]
    exact (Complex.norm_exp_sub_one_le (by linarith : ‖-(z / 24)‖ ≤ 1)).trans hzn2
  have hq₁_norm : ‖q₁‖ ≤ Real.exp (-(2 / t)) := by
    dsimp only [q₁]; rw [Complex.norm_exp, Real.exp_le_exp]
    have hz_nsq : Complex.normSq z = t ^ 2 * (1 + x ^ 2) := by
      dsimp only [z]; rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_apply]
      simp [Complex.sub_re, Complex.sub_im]; ring
    have hz_re : z.re = t := by dsimp only [z]; simp [Complex.mul_re]
    have hq_re : (-4 * (Real.pi : ℂ) ^ 2 / z).re = -4 * Real.pi ^ 2 / (t * (1 + x ^ 2)) := by
      rw [show -4 * (Real.pi : ℂ) ^ 2 / z = ((-4 * Real.pi ^ 2 : ℝ) : ℂ) * z⁻¹ by push_cast; ring,
        Complex.re_ofReal_mul, Complex.inv_re, hz_nsq, hz_re]
      field_simp [ht0.ne']
    rw [hq_re, show -4 * Real.pi ^ 2 / (t * (1 + x ^ 2)) =
        -(4 * Real.pi ^ 2 / (t * (1 + x ^ 2))) by ring, neg_le_neg_iff,
      div_le_div_iff₀ ht0 (by positivity)]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [abs_nonneg x, sq_abs x]
    have h4pi : (4 : ℝ) * Real.pi ^ 2 > 36 := by nlinarith
    nlinarith
  have hq₁_quarter : ‖q₁‖ ≤ 1 / 4 :=
    hq₁_norm.trans <| (Real.exp_le_exp.mpr (by
      rw [neg_le_neg_iff, le_div_iff₀ ht0]; nlinarith)).trans real_exp_neg_two_le_quarter
  have hq₁_half_t : ‖q₁‖ ≤ t / 2 := by
    have h1y : 1 + 2 / t ≤ Real.exp (2 / t) := by linarith [Real.add_one_le_exp (2 / t)]
    refine hq₁_norm.trans ?_
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    calc (1 : ℝ) = (2 / t) * (t / 2) := by field_simp [ht0.ne']
      _ ≤ Real.exp (2 / t) * (t / 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = t / 2 * Real.exp (2 / t) := mul_comm _ _
  have hP₄_sub : ‖P₄ - 1‖ ≤ 4 * t := by
    have h := norm_inv_qPochhammerInf_sub_one_le hq₁_quarter; dsimp only [P₄]; linarith
  have hP₄_le : ‖P₄‖ ≤ 3 := by
    have htri := norm_sub_le (P₄ - 1) (-1)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_one] at htri; linarith
  exact ⟨hP₃_le, hP₃_sub, hP₄_le, hP₄_sub⟩

private lemma norm_hrModErrorFactor_re_sub_one_le {t A x : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) (hA : 1 ≤ A) (hx : |x| ≤ A ^ (-(1 / 3 : ℝ))) :
    |(hrModErrorFactor t A x).re - 1| ≤
      3 * x ^ 2 + 7 * A * x ^ 4 + 6 * A ^ 2 * x ^ 6 + 28 * t := by
  have hx1 : |x| ≤ 1 := hx.trans (Real.rpow_le_one_of_one_le_of_nonpos hA (by norm_num))
  have hAx3 : A * |x| ^ 3 ≤ 1 := by
    have hpow : |x| ^ 3 ≤ (A ^ (-(1 / 3 : ℝ))) ^ 3 := by gcongr
    have h3 : (A ^ (-(1 / 3 : ℝ))) ^ 3 = A⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num [Real.rpow_neg_one]
    rw [h3] at hpow
    calc A * |x| ^ 3 ≤ A * A⁻¹ := mul_le_mul_of_nonneg_left hpow (by linarith)
      _ = 1 := mul_inv_cancel₀ (by linarith)
  have hAx3_sq_id : (A * |x| ^ 3) ^ 2 = A ^ 2 * x ^ 6 := by
    rw [mul_pow, ← pow_mul, show 3 * 2 = 2 * 3 by rfl, pow_mul, sq_abs, ← pow_mul]
  have hAx3_sq : A ^ 2 * x ^ 6 ≤ 1 := by
    calc A ^ 2 * x ^ 6 = (A * |x| ^ 3) ^ 2 := hAx3_sq_id.symm
      _ ≤ 1 ^ 2 := by gcongr
      _ = 1 := one_pow 2
  let u : ℂ := 1 - Complex.I * (x : ℂ)
  have hu_norm_ge : 1 ≤ ‖u‖ := by simpa [u] using Complex.abs_re_le_norm u
  have hu_ne : u ≠ 0 := norm_pos_iff.mp (by linarith)
  let P₁ : ℂ := u ^ ((1 : ℂ) / 2)
  let Q₁ : ℂ := 1 - Complex.I * (x : ℂ) / 2
  have hP₁_sqrt : P₁ = Complex.sqrt u := by dsimp only [P₁]; rw [Complex.sqrt, one_div]
  have hP₁_re : 0 ≤ P₁.re := hP₁_sqrt ▸ Complex.sqrt_re_nonneg u
  have hsum_ge : 1 ≤ ‖P₁ + Q₁‖ := by
    have hre : (P₁ + Q₁).re = P₁.re + 1 := by simp [Q₁]
    exact (by linarith : 1 ≤ (P₁ + Q₁).re).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hsum_ne : P₁ + Q₁ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hPQ₁ : ‖P₁ - Q₁‖ ≤ x ^ 2 / 4 := by
    have hdiff_sq : P₁ ^ 2 - Q₁ ^ 2 = ((x ^ 2 / 4 : ℝ) : ℂ) := by
      have hsq : P₁ ^ 2 = u := by rw [hP₁_sqrt, Complex.sq_sqrt]
      rw [hsq]; dsimp only [u, Q₁]
      push_cast; ring_nf; simp [Complex.I_sq]; ring
    have hdiv : P₁ - Q₁ = ((x ^ 2 / 4 : ℝ) : ℂ) / (P₁ + Q₁) :=
      (eq_div_iff hsum_ne).mpr (by linear_combination hdiff_sq)
    rw [hdiv, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (div_le_iff₀ (by linarith)).mpr (by nlinarith [show 0 ≤ x ^ 2 / 4 by positivity])
  have hQ₁_le : ‖Q₁‖ ≤ 2 := by
    have hsq : ‖Q₁‖ ^ 2 ≤ 4 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : Q₁.re = 1 := by simp [Q₁]
      have him : Q₁.im = -(x / 2) := by simp [Q₁]
      rw [hre, him]; nlinarith [show x ^ 2 ≤ 1 by nlinarith [abs_nonneg x, sq_abs x]]
    nlinarith [norm_nonneg Q₁]
  let w : ℂ := -Complex.I * (A : ℂ) * (x : ℂ) ^ 3 / u
  let P₂ : ℂ := Complex.exp w
  let Q₂ : ℂ := 1 - Complex.I * ((A * x ^ 3 : ℝ) : ℂ)
  have hw_le : ‖w‖ ≤ A * |x| ^ 3 := by
    dsimp only [w]
    rw [norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact (div_le_iff₀ (by linarith)).mpr (by nlinarith [show 0 ≤ A * |x| ^ 3 by positivity])
  have hw_le1 : ‖w‖ ≤ 1 := hw_le.trans hAx3
  have hP₂_le : ‖P₂‖ ≤ 3 := by
    dsimp only [P₂]; rw [Complex.norm_exp]
    exact (Real.exp_le_exp.mpr (((le_abs_self w.re).trans
      (Complex.abs_re_le_norm w)).trans hw_le1)).trans Real.exp_one_lt_three.le
  have hPQ₂ : ‖P₂ - Q₂‖ ≤ A * x ^ 4 + A ^ 2 * x ^ 6 := by
    have h1' : ‖Complex.exp w - 1 - w‖ ≤ A ^ 2 * x ^ 6 := by
      refine (Complex.norm_exp_sub_one_sub_id_le hw_le1).trans ?_
      simpa [hAx3_sq_id] using sq_le_sq' (by linarith [norm_nonneg w] : -(A * |x| ^ 3) ≤ ‖w‖) hw_le
    have hrem : w - (-Complex.I * (A : ℂ) * (x : ℂ) ^ 3) = ((A * x ^ 4 : ℝ) : ℂ) / u := by
      apply (eq_div_iff hu_ne).mpr
      dsimp only [w, u]; rw [sub_mul, div_mul_cancel₀ _ hu_ne]; push_cast
      have hI2 : Complex.I ^ 2 + 1 = 0 := by simp [Complex.I_sq]
      linear_combination -(A : ℂ) * (x : ℂ) ^ 4 * hI2
    have h2 : ‖w - (-Complex.I * (A : ℂ) * (x : ℂ) ^ 3)‖ ≤ A * x ^ 4 := by
      rw [hrem, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact (div_le_iff₀ (by linarith)).mpr (by nlinarith [show 0 ≤ A * x ^ 4 by positivity])
    have hsplit : P₂ - Q₂ =
        (Complex.exp w - 1 - w) + (w - (-Complex.I * (A : ℂ) * (x : ℂ) ^ 3)) := by
      dsimp only [P₂, Q₂]; push_cast; ring
    rw [hsplit]; exact (norm_add_le _ _).trans (by linarith)
  have hQ₂_le : ‖Q₂‖ ≤ 2 := by
    have hsq : ‖Q₂‖ ^ 2 ≤ 4 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : Q₂.re = 1 := by
        dsimp only [Q₂]
        simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      have him : Q₂.im = -(A * x ^ 3) := by
        dsimp only [Q₂]
        simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hre, him]; nlinarith [hAx3_sq]
    nlinarith [norm_nonneg Q₂]
  have hQ₁₂_re : |(Q₁ * Q₂).re - 1| ≤ A * x ^ 4 := by
    have hre : (Q₁ * Q₂).re = 1 - A * x ^ 4 / 2 := by
      dsimp only [Q₁, Q₂]
      simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hre, sub_sub_cancel_left, abs_neg, abs_div,
      abs_of_nonneg (by positivity : 0 ≤ A * x ^ 4), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [show 0 ≤ A * x ^ 4 by positivity]
  rcases hrMod_tail_factors_bound ht0 ht1 hx1 with ⟨hP₃_le, hP₃_sub, hP₄_le, hP₄_sub⟩
  exact hrModProd_re_sub_one_le ht0.le (by positivity) (by positivity) (by positivity)
    hPQ₁ hP₂_le hQ₁_le hPQ₂ hQ₂_le hP₃_le hP₃_sub hP₄_le hP₄_sub hQ₁₂_re

/-! ### Gaussian Comparison and Outer Minor-Arc Bounds -/

private lemma pow_mul_exp_neg_le {A : ℝ} (hA : 0 < A) (m : ℕ) (x : ℝ) :
    x ^ (2 * m) * Real.exp (-(A * x ^ 2)) ≤
      (2 ^ m * (m ! : ℝ) * A⁻¹ ^ m) * Real.exp (-(A / 2) * x ^ 2) := by
  have hy : 0 ≤ A * x ^ 2 / 2 := by positivity
  have hpow := Real.pow_div_factorial_le_exp (A * x ^ 2 / 2) hy m
  have hfac : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hbound : (A * x ^ 2 / 2) ^ m * Real.exp (-(A * x ^ 2)) ≤
      (m ! : ℝ) * Real.exp (-(A / 2) * x ^ 2) := by
    have hsplit : Real.exp (-(A * x ^ 2)) =
        Real.exp (-(A * x ^ 2 / 2)) * Real.exp (-(A / 2) * x ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 : (A * x ^ 2 / 2) ^ m * Real.exp (-(A * x ^ 2 / 2)) ≤ (m ! : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ hfac).mp hpow)
        (Real.exp_nonneg (-(A * x ^ 2 / 2)))
      calc (A * x ^ 2 / 2) ^ m * Real.exp (-(A * x ^ 2 / 2))
          ≤ Real.exp (A * x ^ 2 / 2) * (m ! : ℝ) * Real.exp (-(A * x ^ 2 / 2)) := hm
        _ = (m ! : ℝ) * (Real.exp (A * x ^ 2 / 2) * Real.exp (-(A * x ^ 2 / 2))) := by ring
        _ = (m ! : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
  have hlhs : x ^ (2 * m) * Real.exp (-(A * x ^ 2)) =
      (2 ^ m * A⁻¹ ^ m) * ((A * x ^ 2 / 2) ^ m * Real.exp (-(A * x ^ 2))) := by
    have hAm : A ^ m ≠ 0 := pow_ne_zero m hA.ne'
    rw [div_pow, mul_pow, inv_pow, ← pow_mul]
    field_simp [hAm]
  rw [hlhs]
  calc (2 ^ m * A⁻¹ ^ m) * ((A * x ^ 2 / 2) ^ m * Real.exp (-(A * x ^ 2)))
      ≤ (2 ^ m * A⁻¹ ^ m) * ((m ! : ℝ) * Real.exp (-(A / 2) * x ^ 2)) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = (2 ^ m * (m ! : ℝ) * A⁻¹ ^ m) * Real.exp (-(A / 2) * x ^ 2) := by ring

private lemma integrable_sqrt_mul_exp_neg_sq {A : ℝ} (hA : 0 < A) :
    Integrable (fun x : ℝ ↦ Real.sqrt (A / Real.pi) * Real.exp (-(A * x ^ 2))) := by
  simpa [neg_mul] using (integrable_exp_neg_mul_sq hA).const_mul (Real.sqrt (A / Real.pi))

private lemma gaussian_full_integral {A : ℝ} (hA : 0 < A) :
    ∫ x : ℝ, Real.sqrt (A / Real.pi) * Real.exp (-(A * x ^ 2)) = 1 := by
  have hg : ∫ x : ℝ, Real.exp (-(A * x ^ 2)) = Real.sqrt (Real.pi / A) := by
    simpa [neg_mul] using integral_gaussian A
  rw [integral_const_mul, hg, ← Real.sqrt_mul (by positivity),
    show (A / Real.pi) * (Real.pi / A) = 1 by field_simp [hA.ne', Real.pi_ne_zero],
    Real.sqrt_one]

private lemma gaussian_half_norm_integral {A : ℝ} (hA : 0 < A) :
    ∫ x : ℝ, Real.sqrt (A / Real.pi) * Real.exp (-(A / 2) * x ^ 2) = Real.sqrt 2 := by
  have h2 : ∫ x : ℝ, Real.exp (-(A / 2) * x ^ 2) = Real.sqrt (Real.pi / (A / 2)) := by
    simpa [neg_mul] using integral_gaussian (A / 2)
  rw [integral_const_mul, h2, ← Real.sqrt_mul (by positivity)]
  congr 1; field_simp [hA.ne', Real.pi_ne_zero]

private lemma gaussian_tail_bound {A x₀ : ℝ} (hA : 0 < A) (hx₀ : 0 < x₀)
    (hR : 1 ≤ Real.sqrt A * x₀) :
    ∫ x in (Set.Iic (-x₀) ∪ Set.Ici x₀),
      Real.sqrt (A / Real.pi) * Real.exp (-(A * x ^ 2)) ≤
        Real.exp (-(A * x₀ ^ 2)) := by
  have hint : Integrable (fun x : ℝ ↦ Real.exp (-(A * x ^ 2))) := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq hA
  have hmul_int : Integrable (fun x : ℝ ↦ x * Real.exp (-(A * x ^ 2))) := by
    simpa [neg_mul] using integrable_mul_exp_neg_mul_sq hA
  have hdisj : Disjoint (Set.Iic (-x₀)) (Set.Ici x₀) :=
    Set.disjoint_iff.mpr fun x ⟨h1, h2⟩ ↦ by
      simp only [Set.mem_Iic, Set.mem_Ici] at h1 h2; linarith
  have hsymm : ∫ x in Set.Iic (-x₀), Real.exp (-(A * x ^ 2)) =
      ∫ x in Set.Ici x₀, Real.exp (-(A * x ^ 2)) := by
    have hcomp := integral_comp_neg_Iic (-x₀) (fun x : ℝ ↦ Real.exp (-(A * x ^ 2)))
    simp only [neg_neg, neg_sq] at hcomp
    rw [hcomp, integral_Ici_eq_integral_Ioi]
  have hright : ∫ x in Set.Ici x₀, Real.exp (-(A * x ^ 2)) ≤
      Real.exp (-(A * x₀ ^ 2)) / (2 * A * x₀) := by
    have hdom_int : IntegrableOn (fun x : ℝ ↦ (x / x₀) * Real.exp (-(A * x ^ 2))) (Set.Ici x₀) := by
      have h1 := (hmul_int.const_mul x₀⁻¹).integrableOn (s := Set.Ici x₀)
      exact h1.congr_fun (fun x _ ↦ by ring) measurableSet_Ici
    have hle : ∀ x ∈ Set.Ici x₀, Real.exp (-(A * x ^ 2)) ≤
        (x / x₀) * Real.exp (-(A * x ^ 2)) := fun x hx ↦ by
      have hx' : x₀ ≤ x := hx
      exact le_mul_of_one_le_left (Real.exp_nonneg _) ((one_le_div hx₀).mpr hx')
    have hstep := setIntegral_mono_on hint.integrableOn hdom_int measurableSet_Ici hle
    have hioi : ∫ x in Set.Ioi x₀, x * Real.exp (-(A * x ^ 2)) =
        Real.exp (-(A * x₀ ^ 2)) / (2 * A) := by
      have hderiv : ∀ x ∈ Set.Ici x₀, HasDerivAt
          (fun y : ℝ ↦ -(2 * A)⁻¹ * Real.exp (-(A * y ^ 2))) (x * Real.exp (-(A * x ^ 2))) x := by
        intro x _
        have h1 : HasDerivAt (fun y : ℝ ↦ -(A * y ^ 2)) (-(A * (2 * x))) x := by
          have h0 : HasDerivAt (fun y : ℝ ↦ (-A) * y ^ 2) ((-A) * ((2 : ℕ) * x ^ (2 - 1))) x :=
            (hasDerivAt_pow 2 x).const_mul (-A)
          simpa [neg_mul] using h0
        have h2 := h1.exp.const_mul (-(2 * A)⁻¹)
        rwa [show -(2 * A)⁻¹ * (Real.exp (-(A * x ^ 2)) * -(A * (2 * x))) =
          x * Real.exp (-(A * x ^ 2)) by field_simp [hA.ne']] at h2
      have htend : Tendsto (fun y : ℝ ↦ -(2 * A)⁻¹ * Real.exp (-(A * y ^ 2)))
          atTop (𝓝 (-(2 * A)⁻¹ * 0)) := by
        refine Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_)
        simpa [neg_mul] using
          ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.mpr hA))
      have hi := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hmul_int.integrableOn htend
      rw [hi]; ring
    have heval : ∫ x in Set.Ici x₀, (x / x₀) * Real.exp (-(A * x ^ 2)) =
        Real.exp (-(A * x₀ ^ 2)) / (2 * A * x₀) := by
      have hrew : (fun x : ℝ ↦ (x / x₀) * Real.exp (-(A * x ^ 2))) =
          fun x : ℝ ↦ x₀⁻¹ * (x * Real.exp (-(A * x ^ 2))) := by
        ext x; ring
      rw [hrew, integral_const_mul, integral_Ici_eq_integral_Ioi, hioi]
      field_simp [hA.ne', hx₀.ne']
    exact hstep.trans_eq heval
  have hunion : ∫ x in (Set.Iic (-x₀) ∪ Set.Ici x₀),
      Real.sqrt (A / Real.pi) * Real.exp (-(A * x ^ 2)) =
      Real.sqrt (A / Real.pi) * (2 * ∫ x in Set.Ici x₀, Real.exp (-(A * x ^ 2))) := by
    rw [integral_const_mul, setIntegral_union hdisj measurableSet_Ici
      hint.integrableOn hint.integrableOn, hsymm, two_mul]
  rw [hunion]
  have hcoef : Real.sqrt (A / Real.pi) * (2 * (Real.exp (-(A * x₀ ^ 2)) / (2 * A * x₀))) ≤
      Real.exp (-(A * x₀ ^ 2)) := by
    have hfac : Real.sqrt (A / Real.pi) / (A * x₀) ≤ 1 := by
      rw [div_le_one (by positivity), Real.sqrt_div hA.le]
      have hpi1 : 1 ≤ Real.sqrt Real.pi := by
        rw [Real.le_sqrt zero_le_one Real.pi_pos.le]; linarith [Real.pi_gt_three]
      have hAsq : A * x₀ = Real.sqrt A * (Real.sqrt A * x₀) := by
        rw [← mul_assoc, Real.mul_self_sqrt hA.le]
      rw [div_le_iff₀ (Real.sqrt_pos.mpr Real.pi_pos), hAsq]
      calc Real.sqrt A = Real.sqrt A * 1 * 1 := by ring
        _ ≤ Real.sqrt A * (Real.sqrt A * x₀) * Real.sqrt Real.pi := by gcongr
    calc Real.sqrt (A / Real.pi) * (2 * (Real.exp (-(A * x₀ ^ 2)) / (2 * A * x₀)))
        = (Real.sqrt (A / Real.pi) / (A * x₀)) * Real.exp (-(A * x₀ ^ 2)) := by
          field_simp [hA.ne', hx₀.ne']
      _ ≤ 1 * Real.exp (-(A * x₀ ^ 2)) :=
          mul_le_mul_of_nonneg_right hfac (Real.exp_nonneg _)
      _ = Real.exp (-(A * x₀ ^ 2)) := one_mul _
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hright zero_le_two)
    (Real.sqrt_nonneg _)).trans hcoef

private lemma central_arc_perturbation_le {t A x₀ : ℝ}
    (ht0 : 0 < t) (ha0 : 0 < A) (hA1 : 1 ≤ A) (ht_half : t ≤ 1 / 2)
    (hx0_pos : 0 < x₀) (hx0_pow : x₀ ≤ A ^ (-(1 / 3 : ℝ)))
    (hf_int : IntervalIntegrable (fun x : ℝ ↦
      Real.sqrt (A / Real.pi) * Real.exp (-(A * x ^ 2)) * (hrModErrorFactor t A x).re)
      volume (-x₀) x₀) :
    |(∫ x in (-x₀)..x₀,
        Real.sqrt (A / Real.pi) * Real.exp (-(A * x ^ 2)) * (hrModErrorFactor t A x).re) -
      ∫ x in (-x₀)..x₀, Real.sqrt (A / Real.pi) * Real.exp (-(A * x ^ 2))| ≤
      594 * A⁻¹ + 42 * t := by
  let g : ℝ → ℝ := fun x ↦ Real.sqrt (A / Real.pi) * Real.exp (-(A * x ^ 2))
  let h : ℝ → ℝ := fun x ↦ Real.sqrt (A / Real.pi) * Real.exp (-(A / 2) * x ^ 2)
  have hg_int : Integrable g := integrable_sqrt_mul_exp_neg_sq ha0
  have hh_int : Integrable h := by
    simpa [h, neg_mul] using (integrable_exp_neg_mul_sq (half_pos ha0)).const_mul _
  rw [← intervalIntegral.integral_sub hf_int (hg_int.intervalIntegrable (a := -x₀) (b := x₀))]
  have hdom_pt : ∀ x ∈ Set.Icc (-x₀) x₀,
      |g x * (hrModErrorFactor t A x).re - g x| ≤ (350 * A⁻¹ + 28 * t) * h x := fun x hx ↦ by
    have herr := norm_hrModErrorFactor_re_sub_one_le ht0 ht_half hA1 ((abs_le.mpr hx).trans hx0_pow)
    have hg_nonneg : 0 ≤ g x := by dsimp only [g]; positivity
    have hfactor : |g x * (hrModErrorFactor t A x).re - g x| =
        g x * |(hrModErrorFactor t A x).re - 1| := by
      rw [show g x * (hrModErrorFactor t A x).re - g x =
        g x * ((hrModErrorFactor t A x).re - 1) by ring, abs_mul, abs_of_nonneg hg_nonneg]
    rw [hfactor]
    have hpow1 := pow_mul_exp_neg_le ha0 1 x
    have hpow2 := pow_mul_exp_neg_le ha0 2 x
    have hpow3 := pow_mul_exp_neg_le ha0 3 x
    have hpow0 : Real.exp (-(A * x ^ 2)) ≤ Real.exp (-(A / 2) * x ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])
    have hsum : Real.exp (-(A * x ^ 2)) *
        (3 * x ^ 2 + 7 * A * x ^ 4 + 6 * A ^ 2 * x ^ 6 + 28 * t) ≤
        (350 * A⁻¹ + 28 * t) * Real.exp (-(A / 2) * x ^ 2) := by
      have h1 : 3 * x ^ 2 * Real.exp (-(A * x ^ 2)) ≤
          6 * A⁻¹ * Real.exp (-(A / 2) * x ^ 2) := by
        calc 3 * x ^ 2 * Real.exp (-(A * x ^ 2))
            = 3 * (x ^ (2 * 1) * Real.exp (-(A * x ^ 2))) := by ring
          _ ≤ 3 * ((2 ^ 1 * (1 ! : ℝ) * A⁻¹ ^ 1) * Real.exp (-(A / 2) * x ^ 2)) := by
              gcongr
          _ = 6 * A⁻¹ * Real.exp (-(A / 2) * x ^ 2) := by norm_num [Nat.factorial]; ring
      have h2 : 7 * A * x ^ 4 * Real.exp (-(A * x ^ 2)) ≤
          56 * A⁻¹ * Real.exp (-(A / 2) * x ^ 2) := by
        calc 7 * A * x ^ 4 * Real.exp (-(A * x ^ 2))
            = 7 * A * (x ^ (2 * 2) * Real.exp (-(A * x ^ 2))) := by ring
          _ ≤ 7 * A * ((2 ^ 2 * (2 ! : ℝ) * A⁻¹ ^ 2) * Real.exp (-(A / 2) * x ^ 2)) := by
              gcongr
          _ = 56 * A⁻¹ * Real.exp (-(A / 2) * x ^ 2) := by
              norm_num [Nat.factorial]; field_simp [ha0.ne']; ring
      have h3 : 6 * A ^ 2 * x ^ 6 * Real.exp (-(A * x ^ 2)) ≤
          288 * A⁻¹ * Real.exp (-(A / 2) * x ^ 2) := by
        calc 6 * A ^ 2 * x ^ 6 * Real.exp (-(A * x ^ 2))
            = 6 * A ^ 2 * (x ^ (2 * 3) * Real.exp (-(A * x ^ 2))) := by ring
          _ ≤ 6 * A ^ 2 * ((2 ^ 3 * (3 ! : ℝ) * A⁻¹ ^ 3) * Real.exp (-(A / 2) * x ^ 2)) := by
              gcongr
          _ = 288 * A⁻¹ * Real.exp (-(A / 2) * x ^ 2) := by
              norm_num [Nat.factorial]; field_simp [ha0.ne']; ring
      have h4 : 28 * t * Real.exp (-(A * x ^ 2)) ≤
          28 * t * Real.exp (-(A / 2) * x ^ 2) :=
        mul_le_mul_of_nonneg_left hpow0 (by positivity)
      calc Real.exp (-(A * x ^ 2)) * (3 * x ^ 2 + 7 * A * x ^ 4 + 6 * A ^ 2 * x ^ 6 + 28 * t)
          = 3 * x ^ 2 * Real.exp (-(A * x ^ 2)) + 7 * A * x ^ 4 * Real.exp (-(A * x ^ 2)) +
              6 * A ^ 2 * x ^ 6 * Real.exp (-(A * x ^ 2)) +
              28 * t * Real.exp (-(A * x ^ 2)) := by ring
        _ ≤ 6 * A⁻¹ * Real.exp (-(A / 2) * x ^ 2) + 56 * A⁻¹ * Real.exp (-(A / 2) * x ^ 2) +
              288 * A⁻¹ * Real.exp (-(A / 2) * x ^ 2) +
              28 * t * Real.exp (-(A / 2) * x ^ 2) := by gcongr
        _ = (350 * A⁻¹ + 28 * t) * Real.exp (-(A / 2) * x ^ 2) := by ring
    calc g x * |(hrModErrorFactor t A x).re - 1|
        ≤ g x * (3 * x ^ 2 + 7 * A * x ^ 4 + 6 * A ^ 2 * x ^ 6 + 28 * t) :=
          mul_le_mul_of_nonneg_left herr hg_nonneg
      _ = Real.sqrt (A / Real.pi) * (Real.exp (-(A * x ^ 2)) *
            (3 * x ^ 2 + 7 * A * x ^ 4 + 6 * A ^ 2 * x ^ 6 + 28 * t)) := by
          dsimp only [g]; ring
      _ ≤ Real.sqrt (A / Real.pi) * ((350 * A⁻¹ + 28 * t) * Real.exp (-(A / 2) * x ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)
      _ = (350 * A⁻¹ + 28 * t) * h x := by dsimp only [h]; ring
  have hh_cont : Continuous h := by dsimp only [h]; fun_prop
  have hnorm : |∫ x in (-x₀)..x₀, g x * (hrModErrorFactor t A x).re - g x| ≤
      ∫ x in (-x₀)..x₀, (350 * A⁻¹ + 28 * t) * h x := by
    have hbd : ∀ᵐ x ∂volume, x ∈ Set.Ioc (-x₀) x₀ →
        ‖g x * (hrModErrorFactor t A x).re - g x‖ ≤ (350 * A⁻¹ + 28 * t) * h x :=
      Eventually.of_forall fun x hx ↦ hdom_pt x (Set.Ioc_subset_Icc_self hx)
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le (by linarith) hbd
        ((hh_cont.const_mul (350 * A⁻¹ + 28 * t)).intervalIntegrable (-x₀) x₀)
  have hmono : ∫ x in (-x₀)..x₀, (350 * A⁻¹ + 28 * t) * h x ≤
      ∫ x : ℝ, (350 * A⁻¹ + 28 * t) * h x := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact MeasureTheory.setIntegral_le_integral (hh_int.const_mul _)
      (Eventually.of_forall fun x ↦ mul_nonneg (by positivity) (by dsimp only [h]; positivity))
  have heval : ∫ x : ℝ, (350 * A⁻¹ + 28 * t) * h x = (350 * A⁻¹ + 28 * t) * Real.sqrt 2 := by
    rw [integral_const_mul, gaussian_half_norm_integral ha0]
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_iff]; norm_num
  calc |∫ x in (-x₀)..x₀, (g x * (hrModErrorFactor t A x).re - g x)|
      ≤ (350 * A⁻¹ + 28 * t) * Real.sqrt 2 := hnorm.trans (hmono.trans_eq heval)
    _ ≤ (350 * A⁻¹ + 28 * t) * (3 / 2) := mul_le_mul_of_nonneg_left hsqrt2 (by positivity)
    _ ≤ 594 * A⁻¹ + 42 * t := by linarith [inv_nonneg.mpr ha0.le]

private lemma central_arc_diff_le {n : ℕ} (hn : 4096 ≤ n) :
    |((2 * Real.pi)⁻¹ *
        ∫ θ in (-(hrParamT n * (hrParamA n) ^ (-(1 / 3 : ℝ))))..
          (hrParamT n * (hrParamA n) ^ (-(1 / 3 : ℝ))),
          (hrCircleIntegrand (hrParamT n) n θ).re) - hrLeadingTerm n| ≤
      hrLeadingTerm n * (600 * (hrParamA n)⁻¹ + 42 * hrParamT n) := by
  have hn1 : 1 ≤ n := by omega
  set t : ℝ := hrParamT n
  set A : ℝ := hrParamA n
  let x₀ : ℝ := A ^ (-(1 / 3 : ℝ))
  have ht0 : 0 < t := hrParamT_pos hn1
  have ha0 : 0 < A := hrParamA_pos hn1
  have hL0 : 0 < hrLeadingTerm n := hrLeadingTerm_pos hn1
  rcases hrParam_large_bounds hn with ⟨hA64, ht_half, -, hR_ge, -⟩
  have hx0_pos : 0 < x₀ := Real.rpow_pos_of_pos ha0 _
  let g : ℝ → ℝ := fun x ↦ Real.sqrt (A / Real.pi) * Real.exp (-(A * x ^ 2))
  have hg_int : Integrable g := integrable_sqrt_mul_exp_neg_sq ha0
  have hsub : (2 * Real.pi)⁻¹ * (∫ θ in (-(t * x₀))..(t * x₀), (hrCircleIntegrand t n θ).re) =
      hrLeadingTerm n * ∫ x in (-x₀)..x₀, g x * (hrModErrorFactor t A x).re := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun θ : ℝ ↦ (hrCircleIntegrand t n θ).re) ht0.ne' (a := -x₀) (b := x₀)
    rw [smul_eq_mul, mul_neg] at hcomp
    have h1 : (2 * Real.pi)⁻¹ * (∫ θ in (-(t * x₀))..(t * x₀), (hrCircleIntegrand t n θ).re) =
        ∫ x in (-x₀)..x₀, (2 * Real.pi)⁻¹ * t * (hrCircleIntegrand t n (t * x)).re := by
      calc (2 * Real.pi)⁻¹ * (∫ θ in (-(t * x₀))..(t * x₀), (hrCircleIntegrand t n θ).re)
          = (2 * Real.pi)⁻¹ * (t * ∫ x in (-x₀)..x₀, (hrCircleIntegrand t n (t * x)).re) := by
            rw [hcomp, ← mul_assoc t, mul_inv_cancel₀ ht0.ne', one_mul]
        _ = ∫ x in (-x₀)..x₀, (2 * Real.pi)⁻¹ * t * (hrCircleIntegrand t n (t * x)).re := by
            rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
    rw [h1, show (fun x : ℝ ↦ (2 * Real.pi)⁻¹ * t * (hrCircleIntegrand t n (t * x)).re) =
        fun x : ℝ ↦ hrLeadingTerm n * (g x * (hrModErrorFactor t A x).re) from
        funext fun x ↦ hrCircleIntegrand_central_eq hn1 x,
      intervalIntegral.integral_const_mul]
  have hf_cont : Continuous fun x : ℝ ↦ g x * (hrModErrorFactor t A x).re := by
    have hθ : Continuous fun θ : ℝ ↦ hrCircleIntegrand t n θ :=
      (by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp (((t : ℂ) - Complex.I * (θ : ℂ)) * (n : ℂ))).mul
        (continuous_inv_qPochhammerInf_cexp_neg_sub_I_mul ht0)
    have hc : Continuous fun x : ℝ ↦ (hrCircleIntegrand t n (t * x)).re :=
      (Complex.continuous_re.comp hθ).comp (continuous_const.mul continuous_id)
    have hlin : Continuous fun x : ℝ ↦
        (hrLeadingTerm n)⁻¹ * ((2 * Real.pi)⁻¹ * t * (hrCircleIntegrand t n (t * x)).re) :=
      continuous_const.mul (continuous_const.mul hc)
    refine hlin.congr fun x ↦ ?_
    rw [hrCircleIntegrand_central_eq hn1 x, inv_mul_cancel_left₀ hL0.ne']
  have hpert := central_arc_perturbation_le ht0 ha0 (by linarith) ht_half hx0_pos le_rfl
    (hf_cont.intervalIntegrable (-x₀) x₀)
  have htail : |1 - ∫ x in (-x₀)..x₀, g x| ≤ 6 * A⁻¹ := by
    have hsplit : 1 - (∫ x in (-x₀)..x₀, g x) =
        ∫ x in (Set.Iic (-x₀) ∪ Set.Ici x₀), g x := by
      rw [← gaussian_full_integral ha0,
        intervalIntegral.integral_of_le (by linarith : -x₀ ≤ x₀)]
      have hadd := integral_add_compl (s := Set.Ioc (-x₀) x₀) measurableSet_Ioc hg_int
      have hci : ∫ x in Set.Ici x₀, g x = ∫ x in Set.Ioi x₀, g x := integral_Ici_eq_integral_Ioi
      have hdisj1 : Disjoint (Set.Iic (-x₀)) (Set.Ioi x₀) :=
        Set.disjoint_iff.mpr fun x ⟨h1, h2⟩ ↦ by
          simp only [Set.mem_Iic, Set.mem_Ioi] at h1 h2; linarith
      have hdisj2 : Disjoint (Set.Iic (-x₀)) (Set.Ici x₀) :=
        Set.disjoint_iff.mpr fun x ⟨h1, h2⟩ ↦ by
          simp only [Set.mem_Iic, Set.mem_Ici] at h1 h2; linarith
      have heq_compl : (Set.Ioc (-x₀) x₀)ᶜ = Set.Iic (-x₀) ∪ Set.Ioi x₀ := by
        ext x
        simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi,
          not_and_or, not_lt, not_le]
      rw [heq_compl, setIntegral_union hdisj1 measurableSet_Ioi
        hg_int.integrableOn hg_int.integrableOn] at hadd
      rw [setIntegral_union hdisj2 measurableSet_Ici
        hg_int.integrableOn hg_int.integrableOn, hci]
      linarith
    have hnonneg : 0 ≤ ∫ x in (Set.Iic (-x₀) ∪ Set.Ici x₀), g x :=
      setIntegral_nonneg (measurableSet_Iic.union measurableSet_Ici) fun x _ ↦ by
        dsimp only [g]; positivity
    rw [hsplit, abs_of_nonneg hnonneg]
    have htb := gaussian_tail_bound ha0 hx0_pos hR_ge
    have hexp_pow : A * x₀ ^ 2 = A ^ (1 / 3 : ℝ) := by
      dsimp only [x₀]
      calc A * (A ^ (-(1 / 3 : ℝ))) ^ (2 : ℕ)
          = A ^ (1 : ℝ) * A ^ (-(2 / 3 : ℝ)) := by
            rw [Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul ha0.le]; norm_num
        _ = A ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add ha0]; norm_num
    have hexp_le : Real.exp (-(A ^ (1 / 3 : ℝ))) ≤ 6 * A⁻¹ := by
      let y : ℝ := A ^ (1 / 3 : ℝ)
      have hy_pos : 0 < y := Real.rpow_pos_of_pos ha0 _
      have hy3 : y ^ 3 = A := by
        dsimp only [y]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul ha0.le]; norm_num
      have hpow3 := Real.pow_div_factorial_le_exp y hy_pos.le 3
      norm_num [Nat.factorial] at hpow3
      have h1 : A / 6 ≤ Real.exp y := by rw [← hy3]; exact hpow3
      rw [Real.exp_neg]
      have hinv := inv_anti₀ (by positivity) h1
      rwa [inv_div, div_eq_mul_inv] at hinv
    exact htb.trans (by rwa [hexp_pow])
  rw [hsub, show hrLeadingTerm n * (∫ x in (-x₀)..x₀, g x * (hrModErrorFactor t A x).re) -
      hrLeadingTerm n =
      hrLeadingTerm n * ((∫ x in (-x₀)..x₀, g x * (hrModErrorFactor t A x).re) - 1) by ring,
    abs_mul, abs_of_pos hL0]
  refine mul_le_mul_of_nonneg_left ?_ hL0.le
  have htri := abs_add_le
    ((∫ x in (-x₀)..x₀, g x * (hrModErrorFactor t A x).re) - ∫ x in (-x₀)..x₀, g x)
    ((∫ x in (-x₀)..x₀, g x) - 1)
  rw [sub_add_sub_cancel, abs_sub_comm (∫ x in (-x₀)..x₀, g x) 1] at htri
  linarith

private lemma outer_arc_pointwise_le {c : ℝ} (hc0 : 0 < c) {n : ℕ} (hn : 4096 ≤ n)
    (hminor : ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ {θ : ℝ}, |θ| ≤ Real.pi →
      ‖(boltzmannZ t : ℂ)⁻¹ *
        (TauCeti.qPochhammerInf (Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ))))
          (Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ)))))⁻¹‖ ≤
        Real.exp (-c * min (((⌊1 / t⌋₊ : ℝ) ^ 3) * θ ^ 2) (⌊1 / t⌋₊ : ℝ)))
    {θ : ℝ} (hθ_lo : hrParamT n * (hrParamA n) ^ (-(1 / 3 : ℝ)) ≤ |θ|) (hθ_hi : |θ| ≤ Real.pi) :
    |(hrCircleIntegrand (hrParamT n) n θ).re| ≤
      3 * Real.exp (2 * hrParamA n) * Real.exp (-(c / 32) * (hrParamA n) ^ (1 / 3 : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  set t : ℝ := hrParamT n
  set A : ℝ := hrParamA n
  let x₀ : ℝ := A ^ (-(1 / 3 : ℝ))
  have ht0 : 0 < t := hrParamT_pos hn1
  have ha0 : 0 < A := hrParamA_pos hn1
  rcases hrParam_identities hn1 with ⟨hnt, hpiA, -, -⟩
  rcases hrParam_large_bounds hn with ⟨hA64, ht_half, -, -, -⟩
  have hZ_pos : 0 < boltzmannZ t := boltzmannZ_pos ht0
  have hZ_ne : (boltzmannZ t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ_pos.ne'
  have hnorm_int : ‖hrCircleIntegrand t n θ‖ ≤
      3 * Real.exp (2 * A) *
        Real.exp (-c * min (((⌊1 / t⌋₊ : ℝ) ^ 3) * θ ^ 2) (⌊1 / t⌋₊ : ℝ)) := by
    have hsplit : hrCircleIntegrand t n θ =
        Complex.exp (((t : ℂ) - Complex.I * (θ : ℂ)) * (n : ℂ)) * (boltzmannZ t : ℂ) *
          ((boltzmannZ t : ℂ)⁻¹ *
            (TauCeti.qPochhammerInf (Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ))))
              (Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ)))))⁻¹) := by
      unfold hrCircleIntegrand; field_simp [hZ_ne]
    have hexp_n : ‖Complex.exp (((t : ℂ) - Complex.I * (θ : ℂ)) * (n : ℂ))‖ = Real.exp A := by
      rw [Complex.norm_exp]; congr 1
      have hre : (((t : ℂ) - Complex.I * (θ : ℂ)) * (n : ℂ)).re = (n : ℝ) * t := by
        simp [Complex.mul_re, Complex.sub_re, mul_comm]
      rw [hre, hnt]
    have hZ_le : ‖(boltzmannZ t : ℂ)‖ ≤ 3 * Real.exp A := by
      rw [Complex.norm_real, Real.norm_of_nonneg hZ_pos.le,
        ← show Real.pi ^ 2 / (6 * t) = A from hpiA]
      exact boltzmannZ_le_three_mul_exp ht0 (by linarith)
    rw [hsplit, norm_mul, norm_mul, hexp_n]
    have hmin := hminor ht0 (by linarith) hθ_hi
    calc Real.exp A * ‖(boltzmannZ t : ℂ)‖ *
          ‖(boltzmannZ t : ℂ)⁻¹ *
            (TauCeti.qPochhammerInf (Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ))))
              (Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ)))))⁻¹‖
        ≤ Real.exp A * (3 * Real.exp A) *
            Real.exp (-c * min (((⌊1 / t⌋₊ : ℝ) ^ 3) * θ ^ 2) (⌊1 / t⌋₊ : ℝ)) := by gcongr
      _ = 3 * Real.exp (2 * A) *
            Real.exp (-c * min (((⌊1 / t⌋₊ : ℝ) ^ 3) * θ ^ 2) (⌊1 / t⌋₊ : ℝ)) := by
          rw [show Real.exp A * (3 * Real.exp A) = 3 * (Real.exp A * Real.exp A) by ring,
            ← Real.exp_add, ← two_mul]
  have hK_lo : 1 / (2 * t) ≤ (⌊1 / t⌋₊ : ℝ) := by
    have h2 : (2 : ℝ) ≤ 1 / t := by rw [le_div_iff₀ ht0]; linarith
    have hlt := Nat.sub_one_lt_floor (1 / t)
    have hhalf : 1 / (2 * t) = (1 / t) / 2 := by ring
    linarith
  have ht_inv_A : 3 * A / 8 ≤ 1 / t := by
    have h1 : 1 / t = 6 * A / Real.pi ^ 2 := by
      have h : Real.pi ^ 2 = 6 * t * A := by
        rw [← show Real.pi ^ 2 / (6 * t) = A from hpiA]; field_simp [ht0.ne']
      field_simp [ht0.ne', Real.pi_ne_zero]; linarith
    have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    rw [h1, show (3 * A / 8 : ℝ) = 6 * A / 16 by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpi2
  have hmin_ge : A ^ (1 / 3 : ℝ) / 32 ≤
      min (((⌊1 / t⌋₊ : ℝ) ^ 3) * θ ^ 2) (⌊1 / t⌋₊ : ℝ) := by
    refine le_min ?_ ?_
    · have hθ2 : (t * x₀) ^ 2 ≤ θ ^ 2 := by
        rw [← sq_abs θ]; exact pow_le_pow_left₀ (by positivity) hθ_lo 2
      have hK3 : (1 / (2 * t)) ^ 3 ≤ (⌊1 / t⌋₊ : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hK_lo 3
      have hAx0 : A * x₀ ^ 2 = A ^ (1 / 3 : ℝ) := by
        dsimp only [x₀]
        calc A * (A ^ (-(1 / 3 : ℝ))) ^ (2 : ℕ)
            = A ^ (1 : ℝ) * A ^ (-(2 / 3 : ℝ)) := by
              rw [Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul ha0.le]; norm_num
          _ = A ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add ha0]; norm_num
      have hx0_t : A ^ (1 / 3 : ℝ) / 32 ≤ (1 / (2 * t)) ^ 3 * (t * x₀) ^ 2 := by
        have hprod : (1 / (2 * t)) ^ 3 * (t * x₀) ^ 2 = x₀ ^ 2 * (1 / t) / 8 := by
          field_simp [ht0.ne']; ring
        have h1 : x₀ ^ 2 * (3 * A / 8) / 8 ≤ x₀ ^ 2 * (1 / t) / 8 := by gcongr
        have h2 : x₀ ^ 2 * (3 * A / 8) / 8 = (3 / 64) * A ^ (1 / 3 : ℝ) := by
          rw [show x₀ ^ 2 * (3 * A / 8) / 8 = (3 / 64) * (A * x₀ ^ 2) by ring, hAx0]
        rw [hprod]; linarith [Real.rpow_pos_of_pos ha0 (1 / 3 : ℝ), h1, h2]
      exact hx0_t.trans (mul_le_mul hK3 hθ2 (by positivity) (by positivity))
    · have hA13 : A ^ (1 / 3 : ℝ) ≤ A := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ A)
          (by norm_num : (1 / 3 : ℝ) ≤ 1)
      have h1 : 3 * A / 16 ≤ 1 / (2 * t) := by
        have h2 := div_le_div_of_nonneg_right ht_inv_A (by norm_num : (0 : ℝ) ≤ 2)
        calc (3 * A / 16 : ℝ) = (3 * A / 8) / 2 := by ring
          _ ≤ (1 / t) / 2 := h2
          _ = 1 / (2 * t) := by ring
      linarith [Real.rpow_pos_of_pos ha0 (1 / 3 : ℝ)]
  have hexp_le : Real.exp (-c * min (((⌊1 / t⌋₊ : ℝ) ^ 3) * θ ^ 2) (⌊1 / t⌋₊ : ℝ)) ≤
      Real.exp (-(c / 32) * A ^ (1 / 3 : ℝ)) :=
    Real.exp_le_exp.mpr (by
      have h := mul_le_mul_of_nonneg_left hmin_ge hc0.le
      linarith)
  exact (Complex.abs_re_le_norm _).trans <| hnorm_int.trans <|
    mul_le_mul_of_nonneg_left hexp_le (by positivity)

private lemma outer_arc_tail_bound :
    ∃ C_out : ℝ, 0 < C_out ∧ ∀ {n : ℕ}, 4096 ≤ n →
      |(2 * Real.pi)⁻¹ *
        ((∫ θ in (-Real.pi)..(-(hrParamT n * (hrParamA n) ^ (-(1 / 3 : ℝ)))),
            (hrCircleIntegrand (hrParamT n) n θ).re) +
          ∫ θ in (hrParamT n * (hrParamA n) ^ (-(1 / 3 : ℝ)))..Real.pi,
            (hrCircleIntegrand (hrParamT n) n θ).re)| ≤
        hrLeadingTerm n * (C_out * (hrParamA n)⁻¹) := by
  rcases norm_boltzmannZ_inv_mul_inv_qPochhammerInf_le with ⟨c, hc0, hminor⟩
  let C_out : ℝ := 144 * ((9 ! : ℝ) / (c / 32) ^ 9)
  refine ⟨C_out, by positivity, fun {n} hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  set t : ℝ := hrParamT n
  set A : ℝ := hrParamA n
  let δ : ℝ := t * A ^ (-(1 / 3 : ℝ))
  have ht0 : 0 < t := hrParamT_pos hn1
  have ha0 : 0 < A := hrParamA_pos hn1
  rcases hrParam_identities hn1 with ⟨-, -, h2A, -⟩
  rcases hrParam_large_bounds hn with ⟨-, -, -, -, hδ_pi⟩
  have hδ0 : 0 < δ := mul_pos ht0 (Real.rpow_pos_of_pos ha0 _)
  let M : ℝ := 3 * Real.exp (2 * A) * Real.exp (-(c / 32) * A ^ (1 / 3 : ℝ))
  have hleft : |∫ θ in (-Real.pi)..(-δ), (hrCircleIntegrand t n θ).re| ≤ M * (Real.pi - δ) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := -δ)
      (C := M) fun θ hθ ↦ by
        rw [Set.uIoc_of_le (by linarith)] at hθ
        rw [Real.norm_eq_abs]
        have hθ_neg : θ < 0 := by linarith [hθ.2, hδ0]
        exact outer_arc_pointwise_le hc0 hn hminor
          (by rw [abs_of_neg hθ_neg]; linarith [hθ.2])
          (by rw [abs_of_neg hθ_neg]; linarith [hθ.1])
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ -δ - -Real.pi)] at hb
    exact hb.trans_eq (by ring)
  have hright : |∫ θ in δ..Real.pi, (hrCircleIntegrand t n θ).re| ≤ M * (Real.pi - δ) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := δ) (b := Real.pi)
      (C := M) fun θ hθ ↦ by
        rw [Set.uIoc_of_le hδ_pi] at hθ
        rw [Real.norm_eq_abs]
        have hθ_pos : 0 < θ := by linarith [hθ.1, hδ0]
        exact outer_arc_pointwise_le hc0 hn hminor
          (by rw [abs_of_pos hθ_pos]; exact hθ.1.le)
          (by rw [abs_of_pos hθ_pos]; exact hθ.2)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ Real.pi - δ)] at hb
    exact hb
  have hcomb : |(2 * Real.pi)⁻¹ * ((∫ θ in (-Real.pi)..(-δ), (hrCircleIntegrand t n θ).re) +
      ∫ θ in δ..Real.pi, (hrCircleIntegrand t n θ).re)| ≤ M := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have htri := abs_add_le (∫ θ in (-Real.pi)..(-δ), (hrCircleIntegrand t n θ).re)
      (∫ θ in δ..Real.pi, (hrCircleIntegrand t n θ).re)
    have hsum : |(∫ θ in (-Real.pi)..(-δ), (hrCircleIntegrand t n θ).re) +
        ∫ θ in δ..Real.pi, (hrCircleIntegrand t n θ).re| ≤ 2 * Real.pi * M := by
      have hM0 : 0 ≤ M := by dsimp only [M]; positivity
      nlinarith
    calc (2 * Real.pi)⁻¹ * |(∫ θ in (-Real.pi)..(-δ), (hrCircleIntegrand t n θ).re) +
          ∫ θ in δ..Real.pi, (hrCircleIntegrand t n θ).re|
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * M) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = M := inv_mul_cancel_left₀ (by positivity) M
  refine hcomb.trans ?_
  have hexp_decay : Real.exp (-(c / 32) * A ^ (1 / 3 : ℝ)) ≤
      ((9 ! : ℝ) / (c / 32) ^ 9) * (A ^ 2)⁻¹ * A⁻¹ := by
    let u : ℝ := (c / 32) * A ^ (1 / 3 : ℝ)
    have hu0 : 0 < u := by dsimp only [u]; positivity
    have hp9 := Real.pow_div_factorial_le_exp u hu0.le 9
    have hinv := inv_anti₀ (by positivity : (0 : ℝ) < u ^ 9 / (9 ! : ℝ)) hp9
    rw [inv_div] at hinv
    have hu9 : u ^ 9 = (c / 32) ^ 9 * A ^ 3 := by
      dsimp only [u]
      rw [mul_pow, ← Real.rpow_natCast (A ^ (1 / 3 : ℝ)) 9, ← Real.rpow_mul ha0.le,
        show (1 / 3 : ℝ) * (9 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    have hneg : Real.exp (-(c / 32) * A ^ (1 / 3 : ℝ)) = (Real.exp u)⁻¹ := by
      rw [← Real.exp_neg]; congr 1; dsimp only [u]; ring
    rw [hneg]
    refine hinv.trans_eq ?_
    rw [hu9]; field_simp [hc0.ne', ha0.ne']
  have hpre_lo : (48 * A ^ 2)⁻¹ ≤ 1 / (4 * (n : ℝ) * Real.sqrt 3) := by
    have hn_le : (n : ℝ) ≤ 6 * A ^ 2 := by
      have hsq : A ^ 2 = Real.pi ^ 2 * ((n : ℝ) / 6) := by
        dsimp only [A]; rw [hrParamA, mul_pow, Real.sq_sqrt (by positivity)]
      have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) / 6 by positivity]
    have hs3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have hden : 4 * (n : ℝ) * Real.sqrt 3 ≤ 48 * A ^ 2 := by nlinarith [Real.sqrt_nonneg 3]
    rw [one_div]
    exact inv_anti₀ (by positivity) hden
  calc M = 3 * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) *
          Real.exp (-(c / 32) * A ^ (1 / 3 : ℝ)) := by dsimp only [M]; rw [h2A]
    _ ≤ 3 * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) *
          (((9 ! : ℝ) / (c / 32) ^ 9) * (A ^ 2)⁻¹ * A⁻¹) :=
        mul_le_mul_of_nonneg_left hexp_decay (by positivity)
    _ = (48 * A ^ 2)⁻¹ * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) * (C_out * A⁻¹) := by
        dsimp only [C_out]; field_simp [ha0.ne']; ring
    _ ≤ (1 / (4 * (n : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) *
          (C_out * A⁻¹) := by gcongr
    _ = hrLeadingTerm n * (C_out * A⁻¹) := by unfold hrLeadingTerm; rfl




/-! ### Hardy–Ramanujan–Odlyzko Asymptotic Formula -/

/-- Quantitative Hardy–Ramanujan–Odlyzko asymptotic formula with $O(n^{-1/2})$ relative error:
$$\frac{p(n)}{\frac{1}{4n\sqrt{3}}\exp\bigl(\pi\sqrt{2n/3}\bigr)} - 1 = O\bigl(n^{-1/2}\bigr).$$ -/
theorem isBigO_card_partition_div_sub_one :
    (fun n : ℕ ↦
      (Fintype.card (_root_.Nat.Partition n) : ℝ) /
        ((1 / (4 * (n : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3))) - 1)
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  rcases outer_arc_tail_bound with ⟨C_out, -, hOuter⟩
  let K : ℝ := (600 + C_out) * (Real.sqrt 6 / Real.pi) + 42 * (Real.pi / Real.sqrt 6)
  refine IsBigO.of_bound K (eventually_atTop.mpr ⟨4096, fun n hn ↦ ?_⟩)
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  set t : ℝ := hrParamT n
  set A : ℝ := hrParamA n
  let x₀ : ℝ := A ^ (-(1 / 3 : ℝ))
  let δ : ℝ := t * x₀
  have ht0 : 0 < t := hrParamT_pos hn1
  have hL0 : 0 < hrLeadingTerm n := hrLeadingTerm_pos hn1
  have hcont : Continuous fun θ : ℝ ↦ (hrCircleIntegrand t n θ).re :=
    Complex.continuous_re.comp <| (Continuous.cexp (by fun_prop)).mul
      (continuous_inv_qPochhammerInf_cexp_neg_sub_I_mul ht0)
  have hsplit : ∫ θ in (-Real.pi)..Real.pi, (hrCircleIntegrand t n θ).re =
      (∫ θ in (-δ)..δ, (hrCircleIntegrand t n θ).re) +
        ((∫ θ in (-Real.pi)..(-δ), (hrCircleIntegrand t n θ).re) +
          ∫ θ in δ..Real.pi, (hrCircleIntegrand t n θ).re) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-Real.pi) (-δ) (μ := volume))
      (hcont.intervalIntegrable (-δ) δ (μ := volume))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-Real.pi) δ (μ := volume))
      (hcont.intervalIntegrable δ Real.pi (μ := volume))
    linarith
  have hdiff_id : (Fintype.card (_root_.Nat.Partition n) : ℝ) - hrLeadingTerm n =
      (((2 * Real.pi)⁻¹ * ∫ θ in (-δ)..δ, (hrCircleIntegrand t n θ).re) - hrLeadingTerm n) +
        (2 * Real.pi)⁻¹ * ((∫ θ in (-Real.pi)..(-δ), (hrCircleIntegrand t n θ).re) +
          ∫ θ in δ..Real.pi, (hrCircleIntegrand t n θ).re) := by
    rw [card_partition_eq_circle_integral_re ht0 n, show (fun θ : ℝ ↦
      (Complex.exp (((t : ℂ) - Complex.I * (θ : ℂ)) * (n : ℂ)) *
        (TauCeti.qPochhammerInf (Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ))))
          (Complex.exp (-((t : ℂ) - Complex.I * (θ : ℂ)))))⁻¹).re) =
      fun θ : ℝ ↦ (hrCircleIntegrand t n θ).re from rfl, hsplit]
    ring
  have hC : |((2 * Real.pi)⁻¹ * ∫ θ in (-δ)..δ, (hrCircleIntegrand t n θ).re) - hrLeadingTerm n| ≤
      hrLeadingTerm n * (600 * A⁻¹ + 42 * t) := central_arc_diff_le hn
  have hO : |(2 * Real.pi)⁻¹ * ((∫ θ in (-Real.pi)..(-δ), (hrCircleIntegrand t n θ).re) +
        ∫ θ in δ..Real.pi, (hrCircleIntegrand t n θ).re)| ≤ hrLeadingTerm n * (C_out * A⁻¹) :=
    hOuter hn
  have htotal : |(Fintype.card (_root_.Nat.Partition n) : ℝ) - hrLeadingTerm n| ≤
      hrLeadingTerm n * ((600 + C_out) * A⁻¹ + 42 * t) := by
    rw [hdiff_id]
    have htri := abs_add_le
      (((2 * Real.pi)⁻¹ * ∫ θ in (-δ)..δ, (hrCircleIntegrand t n θ).re) - hrLeadingTerm n)
      ((2 * Real.pi)⁻¹ * ((∫ θ in (-Real.pi)..(-δ), (hrCircleIntegrand t n θ).re) +
        ∫ θ in δ..Real.pi, (hrCircleIntegrand t n θ).re))
    linarith
  have hnrpow : (n : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt n)⁻¹ := by
    rw [Real.rpow_neg hn0.le, ← Real.sqrt_eq_rpow]
  have hAinv : A⁻¹ = (Real.sqrt 6 / Real.pi) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    dsimp only [A]; rw [hnrpow, hrParamA, Real.sqrt_div hn0.le]
    field_simp [Real.sqrt_pos.mpr hn0, Real.pi_ne_zero]
  have ht_eq : t = (Real.pi / Real.sqrt 6) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    dsimp only [t]
    rw [hnrpow, hrParamT, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6), div_mul_eq_div_div,
      div_eq_mul_inv]
  rw [show (1 / (4 * (n : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) =
      hrLeadingTerm n from rfl,
    Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _),
    show (Fintype.card (_root_.Nat.Partition n) : ℝ) / hrLeadingTerm n - 1 =
      ((Fintype.card (_root_.Nat.Partition n) : ℝ) - hrLeadingTerm n) / hrLeadingTerm n by
      field_simp [hL0.ne'],
    abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
  calc |(Fintype.card (_root_.Nat.Partition n) : ℝ) - hrLeadingTerm n|
      ≤ hrLeadingTerm n * ((600 + C_out) * A⁻¹ + 42 * t) := htotal
    _ = K * (n : ℝ) ^ (-(1 / 2 : ℝ)) * hrLeadingTerm n := by
        rw [hAinv, ht_eq]; dsimp only [K]; ring

/-- First-order Hardy–Ramanujan asymptotic equivalence:
$$p(n) \sim \frac{1}{4n\sqrt{3}}\exp\bigl(\pi\sqrt{2n/3}\bigr) \qquad (n \to \infty).$$ -/
theorem isEquivalent_card_partition_hardyRamanujan :
    (fun n : ℕ ↦ (Fintype.card (_root_.Nat.Partition n) : ℝ)) ~[atTop]
      (fun n : ℕ ↦
        (1 / (4 * (n : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3))) := by
  let L : ℕ → ℝ := fun n ↦
    (1 / (4 * (n : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3))
  have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  have hdiv : Tendsto (fun n : ℕ ↦ (Fintype.card (_root_.Nat.Partition n) : ℝ) / L n -
    1) atTop (𝓝 0) :=
    isBigO_card_partition_div_sub_one.trans_tendsto h0
  have hsub : Tendsto (fun n : ℕ ↦
      ((Fintype.card (_root_.Nat.Partition n) : ℝ) - L n) / L n) atTop (𝓝 0) := by
    refine hdiv.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hL : L n ≠ 0 := (hrLeadingTerm_pos hn).ne'
    field_simp [hL]
  change (fun n : ℕ ↦ (Fintype.card (_root_.Nat.Partition n) : ℝ)) ~[atTop] L
  rw [Asymptotics.IsEquivalent, isLittleO_iff_tendsto']
  · exact hsub.congr fun _ ↦ rfl
  · exact eventually_atTop.mpr ⟨1, fun n hn hLn ↦ absurd hLn (hrLeadingTerm_pos hn).ne'⟩

/-- Non-vacuity witness: evaluating `boltzmannZ_le_mul_sqrt_mul_exp` at `t = 1` gives an explicit
unconditional bound on Euler's generating function. -/
theorem boltzmannZ_one_le_three_mul_exp :
    boltzmannZ 1 ≤ 3 * Real.sqrt (1 / (2 * Real.pi)) * Real.exp (Real.pi ^ 2 / 6) := by
  simpa using boltzmannZ_le_mul_sqrt_mul_exp zero_lt_one le_rfl

end PaperLib.Nat.Partition
