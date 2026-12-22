module

public import PaperLib.NumberTheory.ArithmeticFunction.DivisorPartition.PeriodicFactor
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.NumberTheory.ArithmeticFunction.DivisorPartition.GeneratingSeries
import PaperLib.NumberTheory.Additive.BinaryPartition.GeneratingAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Uniform Main-Arc Convergence for the Divisor-Chain Ratio Series

This module establishes uniform main-arc convergence of `Nat.divisorChainRatio (exp (-t + I * θ))`
to the two-sided multiplicatively `2`-periodic factor `Nat.divisorChainPeriodicFactor t` as
`t → 0⁺` across the main arc `|θ| ≤ t * (log (1 / t)) ^ (-(3 / 8))`.

## Main Results

* `Nat.tendsto_divisorChainRatio_main_arc`: uniform convergence on the main arc
  `|θ| ≤ t * (Real.log (1 / t)) ^ (-(3 / 8))`.

All proofs use standard Lean axioms.

## References

* Noah Lebowitz-Lockard, *On a theorem of Erdős and Loxton*, arXiv:2504.03446 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Topology

namespace Nat

open PaperLib.Nat

private noncomputable def realArcTerm (u : ℝ) : ℝ :=
  (Real.exp (-(2 * u)) * (1 + (divisorChainTailGen (Complex.exp (-(u : ℂ)))).re)) /
    (binaryPartitionGen (Complex.exp (-((2 * u : ℝ) : ℂ)))).re

private noncomputable def mainArcTerm (u v : ℝ) : ℂ :=
  Complex.exp (-((2 * u : ℝ) : ℂ) + Complex.I * ((2 * v : ℝ) : ℂ)) *
      (1 + divisorChainTailGen (Complex.exp (-(u : ℂ) + Complex.I * (v : ℂ)))) /
    binaryPartitionGen (Complex.exp (-((2 * u : ℝ) : ℂ) + Complex.I * ((2 * v : ℝ) : ℂ)))

private lemma divisorChainPeriodicTerm_eq_realArcTerm (t : ℝ) (r : ℤ) :
    divisorChainPeriodicTerm t r = realArcTerm ((2 : ℝ) ^ r * t) := by
  have h2u : (2 : ℝ) ^ (r + 1) * t = 2 * ((2 : ℝ) ^ r * t) := by
    rw [zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0)]; ring
  simp only [divisorChainPeriodicTerm_def, realArcTerm, h2u]

private lemma realArcTerm_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ realArcTerm u := by
  have h1 := (divisorChainTailGen_exp_neg_ofReal hu).2
  have h2 := (binaryPartitionGen_exp_neg_ofReal (mul_pos zero_lt_two hu)).2
  dsimp [realArcTerm]; positivity

private lemma divisorChainPeriodicTerm_nonneg {t : ℝ} (ht : 0 < t) (r : ℤ) :
    0 ≤ divisorChainPeriodicTerm t r := by
  rw [divisorChainPeriodicTerm_eq_realArcTerm]
  exact realArcTerm_nonneg (mul_pos (zpow_pos zero_lt_two r) ht)

private lemma divisorChainPeriodicFactor_eq_tsum (t : ℝ) :
    divisorChainPeriodicFactor t = ∑' r : ℤ, divisorChainPeriodicTerm t r := by
  rw [divisorChainPeriodicFactor_def]; congr 1; ext r; rw [divisorChainPeriodicTerm_def]

private lemma binaryPartitionGen_exp_neg_re_eq_exp {t : ℝ} (ht : 0 < t) :
    (binaryPartitionGen (Complex.exp (-(t : ℂ)))).re =
      Real.exp ((binaryPartitionLogGen (t : ℂ)).re) := by
  rw [← exp_binaryPartitionLogGen (by simpa using ht : (0 : ℝ) < (t : ℂ).re), Complex.exp_re,
    binaryPartitionLogGen_ofReal_im ht, Real.cos_zero, mul_one]

private lemma tsum_int_split_nat_neg {f : ℤ → ℝ} (hf : Summable f) :
    (∑' r : ℤ, f r) = (∑' r : ℕ, f r) + ∑' k : ℕ, f (-(k + 1 : ℤ)) := by
  have h := summable_int_iff_summable_nat_and_neg.mp hf
  exact tsum_of_nat_of_neg_add_one h.1
    (((summable_nat_add_iff 1).mpr h.2).congr fun k ↦ by rw [Nat.cast_add, Nat.cast_one])

private lemma exists_shift_to_Icc_one_two {t : ℝ} (ht : 0 < t) :
    ∃ k : ℤ, (2 : ℝ) ^ (-k) * t ∈ Set.Icc (1 : ℝ) 2 := by
  set k : ℤ := ⌊Real.log t / Real.log 2⌋
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : (2 : ℝ) ^ k ≤ t := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos zero_lt_two, ← Real.exp_log ht]
    have hfl := (le_div_iff₀ hl2).mp (Int.floor_le (Real.log t / Real.log 2))
    exact Real.exp_le_exp.mpr (by linarith)
  have h2 : t ≤ (2 : ℝ) ^ (k + 1) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos zero_lt_two, ← Real.exp_log ht]
    have hfl := (div_lt_iff₀ hl2).mp (Int.lt_floor_add_one (Real.log t / Real.log 2))
    exact Real.exp_le_exp.mpr (by push_cast; linarith)
  refine ⟨k, ?_, ?_⟩
  · rw [zpow_neg, inv_mul_eq_div, one_le_div (zpow_pos zero_lt_two k)]; exact h1
  · rw [zpow_neg, inv_mul_eq_div, div_le_iff₀ (zpow_pos zero_lt_two k)]
    rw [zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0), mul_comm] at h2; exact h2

private lemma norm_exp_I_mul_sub_one_le (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ≤ |x| := by
  have hsq : ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ^ 2 ≤ x ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, mul_comm Complex.I (x : ℂ)]
    have hc : Real.cos x = 1 - 2 * (Real.sin (x / 2)) ^ 2 := by
      have h := Real.cos_two_mul' (x / 2)
      rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at h
      linarith [Real.sin_sq_add_cos_sq (x / 2)]
    have hs : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
      simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using Real.sin_two_mul (x / 2)
    have htrig : (Real.cos x - 1) * (Real.cos x - 1) + Real.sin x * Real.sin x =
        4 * (Real.sin (x / 2)) ^ 2 := by
      rw [hc, hs]; nlinarith [Real.sin_sq_add_cos_sq (x / 2)]
    have hsin : (Real.sin (x / 2)) ^ 2 ≤ (x / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
      exact sq_le_sq.mpr (by simpa [abs_abs] using Real.abs_sin_le_abs (x := x / 2))
    linarith
  nlinarith [norm_nonneg (Complex.exp (Complex.I * (x : ℂ)) - 1), abs_nonneg x, sq_abs x]

private lemma exists_norm_binaryPartitionGen_exp_sub_le_of_ge_half :
    ∃ K > (0 : ℝ), ∀ s : ℝ, 1 / 2 ≤ s → ∀ psi : ℝ,
      ‖binaryPartitionGen (Complex.exp (-(s : ℂ) + Complex.I * psi)) -
          binaryPartitionGen (Complex.exp (-(s : ℂ)))‖ ≤ K * |psi| := by
  obtain ⟨C, hC, hbound⟩ := binaryPartition_le_mul_pow (r := Real.exp (1 / 4))
    (Real.one_lt_exp_iff.mpr (by norm_num))
  have hsum_maj : Summable fun n : ℕ ↦
      (binaryPartition n : ℝ) * (n : ℝ) * (Real.exp (-(1 / 2 : ℝ))) ^ n :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ by
      have hn_exp : (n : ℝ) ≤ 8 * Real.exp ((n : ℝ) / 8) := by
        linarith [Real.add_one_le_exp ((n : ℝ) / 8)]
      have hmul : (Real.exp (1 / 4)) ^ n * Real.exp ((n : ℝ) / 8) *
          (Real.exp (-(1 / 2 : ℝ))) ^ n = (Real.exp (-(1 / 8 : ℝ))) ^ n := by
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add,
          ← Real.exp_add]; congr 1; ring
      exact le_trans (mul_le_mul (mul_le_mul (hbound n) hn_exp (Nat.cast_nonneg _) (by positivity))
        (le_refl _) (by positivity) (by positivity)) (by rw [← hmul]; ring_nf; rfl))
      ((summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left (8 * C))
  set K : ℝ := (∑' n : ℕ, (binaryPartition n : ℝ) * (n : ℝ) * (Real.exp (-(1 / 2 : ℝ))) ^ n) + 1
  have hK_pos : 0 < K := by
    have : 0 ≤ ∑' n : ℕ, (binaryPartition n : ℝ) * (n : ℝ) * (Real.exp (-(1 / 2 : ℝ))) ^ n :=
      tsum_nonneg fun _ ↦ by positivity
    dsimp [K]; linarith
  refine ⟨K, hK_pos, fun s hs psi ↦ ?_⟩
  have hs_pos : 0 < s := by linarith
  have hz1 : ‖Complex.exp (-(s : ℂ) + Complex.I * psi)‖ < 1 := by
    rw [Complex.norm_exp]; simp [Real.exp_lt_one_iff, hs_pos]
  have hz2 : ‖Complex.exp (-(s : ℂ))‖ < 1 := by
    rw [Complex.norm_exp]; simp [Real.exp_lt_one_iff, hs_pos]
  rw [binaryPartitionGen_def, binaryPartitionGen_def,
    ← (summable_binaryPartition_mul_pow hz1).tsum_sub (summable_binaryPartition_mul_pow hz2)]
  have hnorm_le : ∀ n : ℕ,
      ‖(binaryPartition n : ℂ) * (Complex.exp (-(s : ℂ) + Complex.I * psi)) ^ n -
          (binaryPartition n : ℂ) * (Complex.exp (-(s : ℂ))) ^ n‖ ≤
        ((binaryPartition n : ℝ) * (n : ℝ) * (Real.exp (-(1 / 2 : ℝ))) ^ n) * |psi| := fun n ↦ by
    have hfac : (binaryPartition n : ℂ) * (Complex.exp (-(s : ℂ) + Complex.I * psi)) ^ n -
          (binaryPartition n : ℂ) * (Complex.exp (-(s : ℂ))) ^ n =
        (binaryPartition n : ℂ) * (Complex.exp (-(s : ℂ))) ^ n *
          (Complex.exp (Complex.I * (((n : ℝ) * psi : ℝ) : ℂ)) - 1) := by
      rw [Complex.exp_add, mul_pow, ← Complex.exp_natCast_mul n (Complex.I * (psi : ℂ)),
        show (n : ℂ) * (Complex.I * (psi : ℂ)) = Complex.I * (((n : ℝ) * psi : ℝ) : ℂ) by
          push_cast; ring]
      ring
    rw [hfac, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_exp]
    simp only [Complex.neg_re, Complex.ofReal_re]
    have hphase := norm_exp_I_mul_sub_one_le ((n : ℝ) * psi)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at hphase
    have hexp : Real.exp (-s) ≤ Real.exp (-(1 / 2 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    exact le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.exp_pos _).le hexp n) (Nat.cast_nonneg _)) hphase (norm_nonneg _)
      (by positivity)) (by ring_nf; rfl)
  have hsum_norm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le
    (hsum_maj.mul_right |psi|)
  calc ‖∑' n : ℕ, _‖ ≤ ∑' n : ℕ, ‖_‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ (∑' n : ℕ, (binaryPartition n : ℝ) * (n : ℝ) * (Real.exp (-(1 / 2 : ℝ))) ^ n) * |psi| := by
        rw [← tsum_mul_right]; exact hsum_norm.tsum_le_tsum hnorm_le (hsum_maj.mul_right |psi|)
    _ ≤ K * |psi| := by dsimp [K]; nlinarith [abs_nonneg psi]

private lemma exists_tsum_zpow_fifth_exp_bound :
    ∃ C > (0 : ℝ), ∀ t : ℝ, 0 < t →
      (Summable fun r : ℤ ↦
          ((2 : ℝ) ^ r * t) ^ (1 / 5 : ℝ) * Real.exp (-(2 * ((2 : ℝ) ^ r * t)))) ∧
      (∑' r : ℤ, ((2 : ℝ) ^ r * t) ^ (1 / 5 : ℝ) * Real.exp (-(2 * ((2 : ℝ) ^ r * t)))) ≤ C := by
  have h2n : (2 : ℝ) ^ (-(1 / 5 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have h2p : (2 : ℝ) ^ (-(4 / 5 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  set K : ℝ := (2 : ℝ) ^ (1 / 5 : ℝ)
  have hK_nn : 0 ≤ K := (Real.rpow_pos_of_pos zero_lt_two _).le
  set M : ℤ → ℝ := fun r ↦ if 0 ≤ r then (K / 2) * ((2 : ℝ) ^ (-(4 / 5 : ℝ))) ^ r.toNat
    else K * ((2 : ℝ) ^ (-(1 / 5 : ℝ))) ^ (-r).toNat
  have hM_sum : Summable M := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨((summable_geometric_of_lt_one (Real.rpow_pos_of_pos zero_lt_two _).le h2p).mul_left
      (K / 2)).congr (fun n ↦ by simp [M]), ?_⟩
    rw [← summable_nat_add_iff 1]
    refine ((summable_nat_add_iff 1).mpr ((summable_geometric_of_lt_one
      (Real.rpow_pos_of_pos zero_lt_two _).le h2n).mul_left K)).congr fun n ↦ ?_
    have hneg : ¬ (0 : ℤ) ≤ -(((n + 1 : ℕ) : ℤ)) := by omega
    dsimp [M]; rw [show -((n : ℤ) + 1) = -(((n + 1 : ℕ) : ℤ)) by push_cast; ring,
      ite_eq_right_iff.mpr fun h ↦ absurd h hneg, neg_neg, Int.toNat_natCast]
  have hM : ∀ s ∈ Set.Icc (1 : ℝ) 2, ∀ r : ℤ,
      ((2 : ℝ) ^ r * s) ^ (1 / 5 : ℝ) * Real.exp (-(2 * ((2 : ℝ) ^ r * s))) ≤ M r := fun s hs r ↦ by
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
    have h2r_pos : 0 < (2 : ℝ) ^ r := zpow_pos zero_lt_two r
    have h2rβ_nn : 0 ≤ ((2 : ℝ) ^ r) ^ (1 / 5 : ℝ) := (Real.rpow_pos_of_pos h2r_pos _).le
    rw [Real.mul_rpow h2r_pos.le hs_pos.le]
    by_cases hr : 0 ≤ r
    · lift r to ℕ using hr
      have hexp_le : Real.exp (-(2 * ((2 : ℝ) ^ (r : ℤ) * s))) ≤ 1 / (2 * (2 : ℝ) ^ (r : ℤ)) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by positivity) (le_trans (by nlinarith [hs.1]) (Real.add_one_le_exp _))
      have hpow_eq : ((2 : ℝ) ^ (r : ℤ)) ^ (1 / 5 : ℝ) / (2 : ℝ) ^ (r : ℤ) =
          ((2 : ℝ) ^ (-(4 / 5 : ℝ))) ^ r := by
        rw [zpow_natCast, ← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_sub zero_lt_two, ← Real.rpow_natCast _ r, ← Real.rpow_mul zero_le_two]
        congr 1; ring
      rw [show M (r : ℤ) = (K / 2) * ((2 : ℝ) ^ (-(4 / 5 : ℝ))) ^ r by simp [M]]
      exact le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hs_pos.le hs.2 (by norm_num)) h2rβ_nn)
          hexp_le (Real.exp_pos _).le (mul_nonneg h2rβ_nn hK_nn))
        (by rw [← hpow_eq]; dsimp [K]; ring_nf; rfl)
    · rw [show M r = K * ((2 : ℝ) ^ (-(1 / 5 : ℝ))) ^ (-r).toNat by
        dsimp [M]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hr]
      have hpow_eq : ((2 : ℝ) ^ r) ^ (1 / 5 : ℝ) = ((2 : ℝ) ^ (-(1 / 5 : ℝ))) ^ (-r).toNat := by
        rw [← Real.rpow_intCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast _ (-r).toNat,
          ← Real.rpow_mul zero_le_two]; congr 1
        have hto : ((-r).toNat : ℝ) = -(r : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
        rw [hto]; ring
      exact le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hs_pos.le hs.2 (by norm_num)) h2rβ_nn)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
          (Real.exp_pos _).le (mul_nonneg h2rβ_nn hK_nn))
        (by rw [hpow_eq]; dsimp [K]; linarith)
  set C : ℝ := (∑' r : ℤ, M r) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑' r : ℤ, M r := tsum_nonneg fun r ↦ le_trans (mul_nonneg
      (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le) (hM 1 ⟨le_refl 1, by norm_num⟩ r)
    dsimp [C]; linarith
  refine ⟨C, hC_pos, fun t ht ↦ ?_⟩
  obtain ⟨k, hs_mem⟩ := exists_shift_to_Icc_one_two ht
  set s : ℝ := (2 : ℝ) ^ (-k) * t
  have hsum_s : Summable fun r : ℤ ↦
      ((2 : ℝ) ^ r * s) ^ (1 / 5 : ℝ) * Real.exp (-(2 * ((2 : ℝ) ^ r * s))) :=
    Summable.of_nonneg_of_le (fun r ↦ mul_nonneg (Real.rpow_nonneg
      (mul_pos (zpow_pos zero_lt_two r) (lt_of_lt_of_le zero_lt_one hs_mem.1)).le _)
      (Real.exp_pos _).le) (fun r ↦ hM s hs_mem r) hM_sum
  have hshift_eq : ∀ r : ℤ, (2 : ℝ) ^ (r + k) * s = (2 : ℝ) ^ r * t := fun r ↦ by
    dsimp [s]; rw [zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), mul_assoc, ← mul_assoc ((2 : ℝ) ^ k),
      ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]; simp
  refine ⟨((Equiv.addRight k).summable_iff.mpr hsum_s).congr fun r ↦ by simp [hshift_eq r], ?_⟩
  have htsum_eq : (∑' r : ℤ, ((2 : ℝ) ^ r * t) ^ (1 / 5 : ℝ) *
      Real.exp (-(2 * ((2 : ℝ) ^ r * t)))) =
      ∑' r : ℤ, ((2 : ℝ) ^ r * s) ^ (1 / 5 : ℝ) * Real.exp (-(2 * ((2 : ℝ) ^ r * s))) := by
    symm; rw [← (Equiv.addRight k).tsum_eq]; congr 1; ext r; simp [hshift_eq r]
  rw [htsum_eq]; linarith [hsum_s.tsum_le_tsum (fun r ↦ hM s hs_mem r) hM_sum]

private lemma tsum_ite_lt_rpow_le {t M β : ℝ} (ht : 0 < t) (hM : 0 < M) (hβ : 0 < β) :
    (Summable fun r : ℕ ↦ if (2 : ℝ) ^ r * t < M then ((2 : ℝ) ^ r * t) ^ β else 0) ∧
    (∑' r : ℕ, if (2 : ℝ) ^ r * t < M then ((2 : ℝ) ^ r * t) ^ β else 0) ≤
      M ^ β / (1 - (2 : ℝ) ^ (-β)) := by
  have h2β_pos : 0 < (2 : ℝ) ^ (-β) := Real.rpow_pos_of_pos zero_lt_two _
  have h2β_lt1 : (2 : ℝ) ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hex : ∃ n : ℕ, M ≤ (2 : ℝ) ^ n * t := by
    obtain ⟨n, hn⟩ := exists_nat_gt (M / t)
    have hpow : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
    exact ⟨n, ((div_lt_iff₀ ht).mp (lt_of_lt_of_le hn hpow)).le⟩
  classical
  set R : ℕ := Nat.find hex
  have hzero : ∀ r : ℕ, R ≤ r →
      (if (2 : ℝ) ^ r * t < M then ((2 : ℝ) ^ r * t) ^ β else 0) = 0 := fun r hr ↦
    ite_eq_right_iff.mpr fun h ↦ absurd (lt_of_le_of_lt (le_trans (Nat.find_spec hex)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hr) ht.le)) h) (lt_irrefl _)
  refine ⟨summable_of_ne_finset_zero (s := Finset.range R) fun r hr ↦
    hzero r (Nat.le_of_not_lt (by simpa [Finset.mem_range] using hr)), ?_⟩
  rw [tsum_eq_sum (s := Finset.range R) fun r hr ↦
    hzero r (Nat.le_of_not_lt (by simpa [Finset.mem_range] using hr))]
  rcases hR : R with _ | k
  · simp only [Finset.range_zero, Finset.sum_empty]
    exact div_nonneg (Real.rpow_pos_of_pos hM β).le (by linarith)
  · have hk_lt : (2 : ℝ) ^ k * t < M :=
      lt_of_not_ge (Nat.find_min hex (show k < Nat.find hex by change k < R; omega))
    have hterm_le : ∀ r ∈ Finset.range (k + 1),
        (if (2 : ℝ) ^ r * t < M then ((2 : ℝ) ^ r * t) ^ β else 0) ≤
          M ^ β * ((2 : ℝ) ^ (-β)) ^ (k - r) := fun r hr ↦ by
      have hr_le : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hru_lt : (2 : ℝ) ^ r * t < M := lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hr_le) ht.le) hk_lt
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hru_lt h]
      have hrel : (2 : ℝ) ^ r * t = ((2 : ℝ) ^ (k - r))⁻¹ * ((2 : ℝ) ^ k * t) := by
        rw [inv_mul_eq_div, eq_div_iff (pow_ne_zero _ (two_ne_zero : (2 : ℝ) ≠ 0)),
          mul_assoc, mul_comm t, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hr_le]
      have hpow_eq : (((2 : ℝ) ^ (k - r))⁻¹) ^ β = ((2 : ℝ) ^ (-β)) ^ (k - r) := by
        rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast (2 : ℝ) (k - r),
          ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two,
          ← Real.rpow_natCast _ (k - r), ← Real.rpow_mul zero_le_two]; congr 1; ring
      calc ((2 : ℝ) ^ r * t) ^ β
          ≤ (((2 : ℝ) ^ (k - r))⁻¹ * M) ^ β := Real.rpow_le_rpow (by positivity)
            (by rw [hrel]; exact mul_le_mul_of_nonneg_left hk_lt.le (by positivity)) hβ.le
        _ = M ^ β * ((2 : ℝ) ^ (-β)) ^ (k - r) := by
            rw [Real.mul_rpow (by positivity) hM.le, hpow_eq, mul_comm]
    calc (∑ r ∈ Finset.range (k + 1), _)
        ≤ M ^ β * ∑ r ∈ Finset.range (k + 1), ((2 : ℝ) ^ (-β)) ^ (k - r) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_le
      _ = M ^ β * ∑ j ∈ Finset.range (k + 1), ((2 : ℝ) ^ (-β)) ^ j := by
          congr 1; simpa [Nat.succ_sub_succ] using
            Finset.sum_range_reflect (fun j : ℕ ↦ ((2 : ℝ) ^ (-β)) ^ j) (k + 1)
      _ ≤ M ^ β / (1 - (2 : ℝ) ^ (-β)) := by
          rw [div_eq_mul_inv, ← tsum_geometric_of_lt_one h2β_pos.le h2β_lt1]
          exact mul_le_mul_of_nonneg_left
            ((summable_geometric_of_lt_one h2β_pos.le h2β_lt1).sum_le_tsum _
              fun j _ ↦ pow_nonneg h2β_pos.le j) (Real.rpow_pos_of_pos hM β).le

private lemma tsum_ite_gt_exp_le {t M : ℝ} (ht : 0 < t) (hM : 1 ≤ M) :
    (Summable fun r : ℕ ↦
        if M < (2 : ℝ) ^ r * t then Real.exp (-(2 * ((2 : ℝ) ^ r * t))) else 0) ∧
    (∑' r : ℕ, if M < (2 : ℝ) ^ r * t then Real.exp (-(2 * ((2 : ℝ) ^ r * t))) else 0) ≤
      2 * Real.exp (-(2 * M)) := by
  have hex : ∃ n : ℕ, M < (2 : ℝ) ^ n * t := by
    obtain ⟨n, hn⟩ := exists_nat_gt (M / t)
    have hpow : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
    exact ⟨n, (div_lt_iff₀ ht).mp (lt_of_lt_of_le hn hpow)⟩
  classical
  set R : ℕ := Nat.find hex
  have hR_gt : M < (2 : ℝ) ^ R * t := Nat.find_spec hex
  have hlt_exp : Real.exp (-(2 * M)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hhalf_exp : Real.exp (-(2 * M)) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    exact le_trans (inv_anti₀ (by norm_num : (0 : ℝ) < 3)
      (by linarith [Real.add_one_le_exp (2 * M)])) (by norm_num)
  have hshift_le : ∀ k : ℕ,
      (if M < (2 : ℝ) ^ (k + R) * t then Real.exp (-(2 * ((2 : ℝ) ^ (k + R) * t))) else 0) ≤
        Real.exp (-(2 * M)) * (Real.exp (-(2 * M))) ^ k := fun k ↦ by
    have h2k : (k + 1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self
    have hprod : ((k : ℝ) + 1) * M ≤ (2 : ℝ) ^ (k + R) * t := by
      rw [pow_add, mul_assoc]; exact mul_le_mul h2k hR_gt.le (by linarith) (by positivity)
    have hgt : M < (2 : ℝ) ^ (k + R) * t := by
      rw [pow_add, mul_assoc]
      exact lt_of_lt_of_le hR_gt (le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two))
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
    have hexp_le : Real.exp (-(2 * ((2 : ℝ) ^ (k + R) * t))) ≤
        Real.exp (-(2 * (((k : ℝ) + 1) * M))) := Real.exp_le_exp.mpr (by linarith)
    exact le_trans hexp_le (le_of_eq
        (by rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring))
  have hgeom := (summable_geometric_of_lt_one (Real.exp_pos _).le hlt_exp).mul_left
    (Real.exp (-(2 * M)))
  have hsum_shift := Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) hshift_le hgeom
  have hsum : Summable fun r : ℕ ↦
      if M < (2 : ℝ) ^ r * t then Real.exp (-(2 * ((2 : ℝ) ^ r * t))) else 0 :=
    (summable_nat_add_iff (f := fun r : ℕ ↦
      if M < (2 : ℝ) ^ r * t then Real.exp (-(2 * ((2 : ℝ) ^ r * t))) else 0) R).mp hsum_shift
  refine ⟨hsum, ?_⟩
  rw [← hsum.sum_add_tsum_nat_add R, Finset.sum_eq_zero fun r hr ↦ ite_eq_right_iff.mpr fun h ↦
      absurd h (Nat.find_min hex (Finset.mem_range.mp hr)), zero_add]
  have h1 : (∑' k : ℕ, if M < (2 : ℝ) ^ (k + R) * t then
      Real.exp (-(2 * ((2 : ℝ) ^ (k + R) * t))) else 0) ≤
      Real.exp (-(2 * M)) * (1 - Real.exp (-(2 * M)))⁻¹ := by
    rw [← tsum_geometric_of_lt_one (Real.exp_pos _).le hlt_exp, ← tsum_mul_left]
    exact hsum_shift.tsum_le_tsum hshift_le hgeom
  have hinv : (1 - Real.exp (-(2 * M)))⁻¹ ≤ 2 := by
    rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)
  nlinarith [Real.exp_pos (-(2 * M))]

private lemma norm_frac_sub_le {A₁ A₀ B₁ B₀ D₁ D₀ : ℂ} {δ : ℝ}
    (hA0 : A₀ ≠ 0) (hD0 : D₀ ≠ 0) (hD1 : D₁ ≠ 0)
    (hAnorm : ‖A₁‖ = ‖A₀‖) (hδ_le : δ ≤ 1 / 2) (hD_rel : ‖D₁ / D₀ - 1‖ ≤ δ) :
    ‖A₁ * B₁ / D₁ - A₀ * B₀ / D₀‖ ≤
      (‖A₁ / A₀ - 1‖ + 2 * δ) * ‖A₀ * B₀ / D₀‖ + 2 * ‖A₀‖ * (‖B₁ - B₀‖ / ‖D₀‖) := by
  have hD_lo : (1 / 2 : ℝ) ≤ ‖D₁ / D₀‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (D₁ / D₀); rw [norm_one, norm_sub_rev] at htri; linarith
  have hDinv : ‖D₀ / D₁‖ ≤ 2 := by
    rw [norm_div, show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num,
      show ‖D₀‖ / ‖D₁‖ = (‖D₁‖ / ‖D₀‖)⁻¹ by rw [inv_div]]
    exact inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (by simpa [norm_div] using hD_lo)
  have hDinv_sub : ‖D₀ / D₁ - 1‖ ≤ 2 * δ := by
    rw [show D₀ / D₁ - 1 = -(D₁ / D₀ - 1) * (D₀ / D₁) by field_simp; ring, norm_mul, norm_neg]
    exact le_trans (mul_le_mul hD_rel hDinv (norm_nonneg _) (le_trans (norm_nonneg _) hD_rel))
      (by ring_nf; rfl)
  rw [show A₁ * B₁ / D₁ - A₀ * B₀ / D₀ = (A₁ / A₀ - 1) * (A₀ * B₀ / D₀) +
      (A₁ * B₀ / D₀) * (D₀ / D₁ - 1) + (A₁ / D₁) * (B₁ - B₀) by field_simp; ring]
  have h2 : ‖(A₁ * B₀ / D₀) * (D₀ / D₁ - 1)‖ ≤ 2 * δ * ‖A₀ * B₀ / D₀‖ := by
    rw [norm_mul, norm_div, norm_mul, hAnorm, ← norm_mul, ← norm_div, mul_comm]
    exact mul_le_mul_of_nonneg_right hDinv_sub (norm_nonneg _)
  have h3 : ‖(A₁ / D₁) * (B₁ - B₀)‖ ≤ 2 * ‖A₀‖ * (‖B₁ - B₀‖ / ‖D₀‖) := by
    rw [norm_mul, norm_div, hAnorm,
      show ‖A₀‖ / ‖D₁‖ * ‖B₁ - B₀‖ = ‖D₀ / D₁‖ * ‖A₀‖ * (‖B₁ - B₀‖ / ‖D₀‖) by
        rw [norm_div]; have := norm_ne_zero_iff.mpr hD0; field_simp]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDinv (norm_nonneg _))
      (by positivity)
  have ht1 := norm_add_le ((A₁ / A₀ - 1) * (A₀ * B₀ / D₀) + (A₁ * B₀ / D₀) * (D₀ / D₁ - 1))
    ((A₁ / D₁) * (B₁ - B₀))
  have ht2 := norm_add_le ((A₁ / A₀ - 1) * (A₀ * B₀ / D₀)) ((A₁ * B₀ / D₀) * (D₀ / D₁ - 1))
  rw [norm_mul] at ht2; linarith

private lemma mainArc_region1_term_bound {u v t L α Cs Clow : ℝ}
    (ht : 0 < t) (hu : 0 < u) (hu_ge : t ≤ u) (hL_pos : 0 < L)
    (hL_eq : L = Real.log (1 / t)) (hα_nn : 0 ≤ α) (hα_le : α ≤ L ^ (-(3 / 8 : ℝ)))
    (hα_sixth : α ≤ 1 / 6) (hv_abs : |v| / u = α) (hCs : 0 < Cs) (hClow : 0 < Clow)
    (hsmall : (1 + (divisorChainTailGen (Complex.exp (-(u : ℂ)))).re) /
      (binaryPartitionGen (Complex.exp (-((2 * u : ℝ) : ℂ)))).re ≤ Clow * u ^ (1 / 2 : ℝ))
    (hsec : |(binaryPartitionLogGen (((2 * u : ℝ) : ℂ) - Complex.I * ((2 * v : ℝ) : ℂ)) -
      binaryPartitionLogGen ((2 * u : ℝ) : ℂ)).re| ≤
      Cs * ((2 * v / (2 * u)) ^ 2 * (Real.log (1 / (2 * u)) + 1) + |2 * v| / (2 * u))) :
    ‖mainArcTerm u v - (realArcTerm u : ℂ)‖ ≤
      Clow * (Real.exp (Cs * (L ^ (1 / 4 : ℝ) + 2)) + 1) * u ^ (1 / 2 : ℝ) := by
  have h2u_pos : 0 < 2 * u := mul_pos zero_lt_two hu
  have h1 := (divisorChainTailGen_exp_neg_ofReal hu).2
  have h2 := (binaryPartitionGen_exp_neg_ofReal h2u_pos).2
  have hp_le : realArcTerm u ≤ Clow * u ^ (1 / 2 : ℝ) := by
    dsimp [realArcTerm]; rw [mul_div_assoc]
    exact le_trans (mul_le_mul (Real.exp_le_one_iff.mpr (by linarith)) hsmall (by positivity)
      zero_le_one) (by rw [one_mul])
  have hα2L : (2 * v / (2 * u)) ^ 2 * (Real.log (1 / (2 * u)) + 1) + |2 * v| / (2 * u) ≤
      L ^ (1 / 4 : ℝ) + 2 := by
    have hrat_v : |2 * v| / (2 * u) = α := by
      rw [abs_mul, abs_of_pos zero_lt_two, mul_div_mul_left _ _ two_ne_zero]; exact hv_abs
    have hsq_v : (2 * v / (2 * u)) ^ 2 = α ^ 2 := by
      rw [← sq_abs (2 * v / (2 * u)), abs_div, abs_of_pos h2u_pos, hrat_v]
    have hlog_le_L : Real.log (1 / (2 * u)) ≤ L := by
      rw [hL_eq]; exact Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_left zero_le_one ht (by linarith))
    have hα2_le : α ^ 2 ≤ L ^ (-(3 / 4 : ℝ)) :=
      le_trans (by nlinarith : α ^ 2 ≤ (L ^ (-(3 / 8 : ℝ))) ^ (2 : ℕ))
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num)
    have hprod_L : α ^ 2 * L ≤ L ^ (1 / 4 : ℝ) := by
      calc α ^ 2 * L ≤ L ^ (-(3 / 4 : ℝ)) * L := mul_le_mul_of_nonneg_right hα2_le hL_pos.le
        _ = L ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add_one hL_pos.ne']; norm_num
    rw [hsq_v, hrat_v]; nlinarith [sq_nonneg α, hlog_le_L, hα_sixth]
  set w2 : ℂ := ((2 * u : ℝ) : ℂ) - Complex.I * ((2 * v : ℝ) : ℂ)
  have hneg_w2 : -((2 * u : ℝ) : ℂ) + Complex.I * ((2 * v : ℝ) : ℂ) = -w2 := by dsimp [w2]; ring
  have hbin_ratio : (binaryPartitionGen (Complex.exp (-((2 * u : ℝ) : ℂ)))).re /
      ‖binaryPartitionGen (Complex.exp (-w2))‖ ≤ Real.exp (Cs * (L ^ (1 / 4 : ℝ) + 2)) := by
    rw [← exp_binaryPartitionLogGen (by simp [w2, h2u_pos] : 0 < w2.re), Complex.norm_exp,
      binaryPartitionGen_exp_neg_re_eq_exp h2u_pos, ← Real.exp_sub]
    refine Real.exp_le_exp.mpr ?_
    have habs := (abs_le.mp hsec).1
    have hre : (binaryPartitionLogGen ((2 * u : ℝ) : ℂ)).re - (binaryPartitionLogGen w2).re =
        -(binaryPartitionLogGen w2 - binaryPartitionLogGen ((2 * u : ℝ) : ℂ)).re := by simp
    rw [hre]; nlinarith [hCs.le]
  have hnum_le : ‖1 + divisorChainTailGen (Complex.exp (-(u : ℂ) + Complex.I * (v : ℂ)))‖ ≤
      1 + (divisorChainTailGen (Complex.exp (-(u : ℂ)))).re := by
    have hz_n : ‖Complex.exp (-(u : ℂ) + Complex.I * (v : ℂ))‖ = Real.exp (-u) := by
      rw [Complex.norm_exp]; simp
    have hnt := norm_divisorChainTailGen_le (by rw [hz_n, Real.exp_lt_one_iff]; linarith)
    rw [hz_n, Complex.ofReal_exp, Complex.ofReal_neg] at hnt
    have := norm_add_le (1 : ℂ) (divisorChainTailGen (Complex.exp (-(u : ℂ) + Complex.I * (v : ℂ))))
    rw [norm_one] at this; linarith
  have hc_le : ‖mainArcTerm u v‖ ≤
      Clow * Real.exp (Cs * (L ^ (1 / 4 : ℝ) + 2)) * u ^ (1 / 2 : ℝ) := by
    dsimp [mainArcTerm]; rw [hneg_w2]
    have hw2_n : ‖Complex.exp (-w2)‖ = Real.exp (-(2 * u)) := by
      rw [← hneg_w2, Complex.norm_exp]; simp
    have hDpos : 0 < ‖binaryPartitionGen (Complex.exp (-w2))‖ :=
      norm_pos_iff.mpr (binaryPartitionGen_ne_zero (by rw [hw2_n, Real.exp_lt_one_iff]; linarith))
    rw [norm_div, norm_mul, hw2_n]
    calc Real.exp (-(2 * u)) * ‖1 + divisorChainTailGen _‖ /
            ‖binaryPartitionGen (Complex.exp (-w2))‖
        ≤ 1 * (Clow * u ^ (1 / 2 : ℝ) *
            (binaryPartitionGen (Complex.exp (-((2 * u : ℝ) : ℂ)))).re) /
            ‖binaryPartitionGen (Complex.exp (-w2))‖ :=
          div_le_div_of_nonneg_right (mul_le_mul (Real.exp_le_one_iff.mpr (by linarith))
            (le_trans hnum_le ((div_le_iff₀ (by linarith)).mp hsmall)) (norm_nonneg _) zero_le_one)
            hDpos.le
      _ = Clow * ((binaryPartitionGen (Complex.exp (-((2 * u : ℝ) : ℂ)))).re /
            ‖binaryPartitionGen (Complex.exp (-w2))‖) * u ^ (1 / 2 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbin_ratio hClow.le)
            (Real.rpow_pos_of_pos hu _).le
  have htri := norm_sub_le (mainArcTerm u v) (realArcTerm u : ℂ)
  rw [Complex.norm_real, Real.norm_of_nonneg (realArcTerm_nonneg hu)] at htri; linarith

private lemma mainArc_region2_term_bound {u v M₁ M₂ L α δ Cs Kbin C45' : ℝ}
    (hu : 0 < u) (hM₁ : 0 < M₁) (hM₁_eq : M₁ = Real.exp (-(L ^ (5 / 16 : ℝ))))
    (hM₁_le : M₁ ≤ u) (hu_le_M₂ : u ≤ M₂) (hM₂_pos : 0 < M₂) (hL_ge1 : 1 ≤ L)
    (hα_nn : 0 ≤ α) (hα_le : α ≤ L ^ (-(3 / 8 : ℝ))) (hα_L16 : α ≤ L ^ (-(1 / 16 : ℝ)))
    (hv_abs : |v| / u = α) (hCs : 0 < Cs) (hKbin : 0 < Kbin) (_hC45' : 0 < C45')
    (hδ_eq : δ = (4 * Cs + 2 * Kbin * M₂) * L ^ (-(1 / 16 : ℝ))) (hδ_half : δ ≤ 1 / 2)
    (hsec : u < 1 / 4 →
      ‖binaryPartitionLogGen (((2 * u : ℝ) : ℂ) - Complex.I * ((2 * v : ℝ) : ℂ)) -
        binaryPartitionLogGen ((2 * u : ℝ) : ℂ)‖ ≤
      Cs * (|2 * v| / (2 * u)) * (Real.log (1 / (2 * u)) + 1))
    (hbin_half : 1 / 2 ≤ 2 * u → ‖binaryPartitionGen (Complex.exp (-((2 * u : ℝ) : ℂ) +
      Complex.I * ((2 * v : ℝ) : ℂ))) - binaryPartitionGen (Complex.exp (-((2 * u : ℝ) : ℂ)))‖ ≤
      Kbin * |2 * v|)
    (h45' : (divisorChainTailGen (Complex.exp (-(((4 / 5 : ℝ) * u : ℝ) : ℂ)))).re ≤
      C45' * u ^ (1 / 5 : ℝ) * (binaryPartitionGen (Complex.exp (-((2 * u : ℝ) : ℂ)))).re) :
    ‖mainArcTerm u v - (realArcTerm u : ℂ)‖ ≤
      (2 * M₂ * α + 2 * δ) * realArcTerm u +
        10 * C45' * α * (u ^ (1 / 5 : ℝ) * Real.exp (-(2 * u))) := by
  have h2u_pos : 0 < 2 * u := mul_pos zero_lt_two hu
  have hL_pos : 0 < L := by linarith
  set A₁ : ℂ := Complex.exp (-((2 * u : ℝ) : ℂ) + Complex.I * ((2 * v : ℝ) : ℂ))
  set A₀ : ℂ := (Real.exp (-(2 * u)) : ℂ)
  set B₁ : ℂ := 1 + divisorChainTailGen (Complex.exp (-(u : ℂ) + Complex.I * (v : ℂ)))
  set B₀ : ℂ := 1 + divisorChainTailGen (Complex.exp (-(u : ℂ)))
  set D₁ : ℂ := binaryPartitionGen A₁
  set D₀ : ℂ := binaryPartitionGen (Complex.exp (-((2 * u : ℝ) : ℂ)))
  have hB0_eq : B₀ = ((1 + (divisorChainTailGen (Complex.exp (-(u : ℂ)))).re : ℝ) : ℂ) :=
    Complex.ext (by simp [B₀]) (by simp [B₀, (divisorChainTailGen_exp_neg_ofReal hu).1])
  have hD0_eq : D₀ = ((binaryPartitionGen (Complex.exp (-((2 * u : ℝ) : ℂ)))).re : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact (binaryPartitionGen_exp_neg_ofReal h2u_pos).1)
  have hp_eq : (realArcTerm u : ℂ) = A₀ * B₀ / D₀ := by
    dsimp [realArcTerm]; rw [hB0_eq, hD0_eq]; dsimp [A₀]; push_cast; rfl
  have hD0_ge1 : 1 ≤ D₀.re := (binaryPartitionGen_exp_neg_ofReal h2u_pos).2
  have hD0_norm : ‖D₀‖ = D₀.re := by
    rw [hD0_eq, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg (by linarith)]
  have hD0_ne : D₀ ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hD0_ge1; linarith
  have hA1_norm : ‖A₁‖ = Real.exp (-(2 * u)) := by dsimp [A₁]; rw [Complex.norm_exp]; simp
  have hD1_ne : D₁ ≠ 0 :=
    binaryPartitionGen_ne_zero (by rw [hA1_norm, Real.exp_lt_one_iff]; linarith)
  have hA0_ne : A₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hA0_norm : ‖A₀‖ = Real.exp (-(2 * u)) := by
    dsimp [A₀]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hA_rel : ‖A₁ / A₀ - 1‖ ≤ 2 * M₂ * α := by
    rw [show A₁ / A₀ = Complex.exp (Complex.I * ((2 * v : ℝ) : ℂ)) by
      dsimp [A₁, A₀]; rw [Complex.exp_add, Complex.ofReal_exp, Complex.ofReal_neg,
        mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]]
    calc ‖Complex.exp (Complex.I * ((2 * v : ℝ) : ℂ)) - 1‖ ≤ |2 * v| :=
          norm_exp_I_mul_sub_one_le (2 * v)
      _ = 2 * α * u := by
          rw [abs_mul, abs_of_pos zero_lt_two,
            show |v| = α * u by rw [← hv_abs, div_mul_cancel₀ _ hu.ne']]; ring
      _ ≤ 2 * M₂ * α := by nlinarith
  have hD_rel : ‖D₁ / D₀ - 1‖ ≤ δ := by
    have hL16p : 0 < L ^ (-(1 / 16 : ℝ)) := Real.rpow_pos_of_pos hL_pos _
    rcases lt_or_ge u (1 / 4 : ℝ) with hu_small | hu_big
    · set w2 : ℂ := ((2 * u : ℝ) : ℂ) - Complex.I * ((2 * v : ℝ) : ℂ)
      have hD_div : D₁ / D₀ = Complex.exp (binaryPartitionLogGen w2 -
          binaryPartitionLogGen ((2 * u : ℝ) : ℂ)) := by
        dsimp [D₁, D₀, A₁]
        rw [show -((2 * u : ℝ) : ℂ) + Complex.I * ((2 * v : ℝ) : ℂ) = -w2 by dsimp [w2]; ring,
          ← exp_binaryPartitionLogGen (by simp [w2, h2u_pos] : 0 < w2.re),
          ← exp_binaryPartitionLogGen (by simpa using h2u_pos : (0 : ℝ) < ((2 * u : ℝ) : ℂ).re),
          Complex.exp_sub]
      have hrat_v : |2 * v| / (2 * u) = α := by
        rw [abs_mul, abs_of_pos zero_lt_two, mul_div_mul_left _ _ two_ne_zero]; exact hv_abs
      have hlog_pos : 0 < Real.log (1 / (2 * u)) :=
        Real.log_pos (by rw [one_lt_div h2u_pos]; linarith)
      have hlog_u : Real.log (1 / (2 * u)) ≤ L ^ (5 / 16 : ℝ) :=
        le_trans (Real.log_le_log (by positivity)
          (div_le_div_of_nonneg_left zero_le_one hM₁ (by linarith)))
          (by rw [hM₁_eq, one_div, Real.log_inv, Real.log_exp, neg_neg])
      have hΔ_le : ‖binaryPartitionLogGen w2 - binaryPartitionLogGen ((2 * u : ℝ) : ℂ)‖ ≤
          2 * Cs * L ^ (-(1 / 16 : ℝ)) := by
        have hs := hsec hu_small; rw [hrat_v] at hs
        have hL516_ge1 : 1 ≤ L ^ (5 / 16 : ℝ) := Real.one_le_rpow hL_ge1 (by norm_num)
        calc _ ≤ Cs * L ^ (-(3 / 8 : ℝ)) * (2 * L ^ (5 / 16 : ℝ)) :=
              le_trans hs (mul_le_mul (mul_le_mul_of_nonneg_left hα_le hCs.le) (by linarith)
                (by linarith) (by positivity))
          _ = 2 * Cs * L ^ (-(1 / 16 : ℝ)) := by
              rw [show Cs * L ^ (-(3 / 8 : ℝ)) * (2 * L ^ (5 / 16 : ℝ)) =
                2 * Cs * (L ^ (-(3 / 8 : ℝ)) * L ^ (5 / 16 : ℝ)) by ring,
                ← Real.rpow_add hL_pos]; norm_num
      have hδ_ge : 4 * Cs * L ^ (-(1 / 16 : ℝ)) ≤ δ := by
        rw [hδ_eq]; nlinarith [mul_pos (mul_pos hKbin hM₂_pos) hL16p]
      have hΔ_le1 : ‖binaryPartitionLogGen w2 - binaryPartitionLogGen ((2 * u : ℝ) : ℂ)‖ ≤ 1 := by
        linarith
      rw [hD_div]; linarith [Complex.norm_exp_sub_one_le hΔ_le1]
    · rw [show D₁ / D₀ - 1 = (D₁ - D₀) / D₀ by field_simp, norm_div, hD0_norm]
      have h1 : 2 * Kbin * α * u ≤ 2 * Kbin * M₂ * α := by
        have := mul_le_mul_of_nonneg_left hu_le_M₂ (by positivity : 0 ≤ 2 * Kbin * α); linarith
      calc ‖D₁ - D₀‖ / D₀.re ≤ ‖D₁ - D₀‖ := _root_.div_le_self (norm_nonneg _) hD0_ge1
        _ ≤ Kbin * |2 * v| := hbin_half (by linarith)
        _ = 2 * Kbin * α * u := by
            rw [abs_mul, abs_of_pos zero_lt_two,
              show |v| = α * u by rw [← hv_abs, div_mul_cancel₀ _ hu.ne']]; ring
        _ ≤ 2 * Kbin * M₂ * L ^ (-(1 / 16 : ℝ)) :=
            le_trans h1 (mul_le_mul_of_nonneg_left hα_L16 (by positivity))
        _ ≤ δ := by rw [hδ_eq]; nlinarith [mul_pos hCs hL16p]
  have hB_diff : ‖B₁ - B₀‖ / ‖D₀‖ ≤ 5 * C45' * α * u ^ (1 / 5 : ℝ) := by
    rw [show B₁ - B₀ = divisorChainTailGen (Complex.exp (-(u : ℂ) + Complex.I * (v : ℂ))) -
        divisorChainTailGen (Complex.exp (-(u : ℂ))) by dsimp [B₁, B₀]; ring,
      hD0_norm, div_le_iff₀ (by linarith : 0 < D₀.re)]
    have hnb := norm_divisorChainTailGen_exp_sub_le hu v; rw [hv_abs] at hnb
    exact le_trans hnb (le_trans (mul_le_mul_of_nonneg_left h45' (by positivity)) (by ring_nf; rfl))
  have hmain_r := norm_frac_sub_le (B₁ := B₁) (B₀ := B₀) hA0_ne hD0_ne hD1_ne
    (by rw [hA1_norm, hA0_norm]) hδ_half hD_rel
  have hp_norm : ‖A₀ * B₀ / D₀‖ = realArcTerm u := by
    rw [← hp_eq, Complex.norm_real, Real.norm_of_nonneg (realArcTerm_nonneg hu)]
  rw [hp_norm, hA0_norm] at hmain_r
  rw [show mainArcTerm u v = A₁ * B₁ / D₁ from rfl, hp_eq]
  calc ‖A₁ * B₁ / D₁ - A₀ * B₀ / D₀‖
      ≤ (‖A₁ / A₀ - 1‖ + 2 * δ) * realArcTerm u +
          2 * Real.exp (-(2 * u)) * (‖B₁ - B₀‖ / ‖D₀‖) := hmain_r
    _ ≤ (2 * M₂ * α + 2 * δ) * realArcTerm u +
          2 * Real.exp (-(2 * u)) * (5 * C45' * α * u ^ (1 / 5 : ℝ)) := by
        have h1 : (‖A₁ / A₀ - 1‖ + 2 * δ) * realArcTerm u ≤
            (2 * M₂ * α + 2 * δ) * realArcTerm u :=
          mul_le_mul_of_nonneg_right (by linarith) (realArcTerm_nonneg hu)
        have h2 : 2 * Real.exp (-(2 * u)) * (‖B₁ - B₀‖ / ‖D₀‖) ≤
            2 * Real.exp (-(2 * u)) * (5 * C45' * α * u ^ (1 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_left hB_diff (by positivity)
        linarith
    _ = _ := by ring

private lemma mainArc_region3_term_bound {u v M₂ Kb Ctail1 : ℝ}
    (hu_gt : M₂ < u) (hM₂_ge1 : 1 ≤ M₂) (hKb : 0 < Kb)
    (hCtail1 : Ctail1 = 1 + (divisorChainTailGen (Complex.exp (-(1 : ℂ)))).re)
    (hM₂_bin : Real.exp (-(2 * M₂)) ≤ min (1 / 2) (1 / (2 * Kb)))
    (hb_zero : ∀ w : ℂ, ‖w‖ ≤ 1 / 2 → ‖binaryPartitionGen w - 1‖ ≤ Kb * ‖w‖) :
    ‖mainArcTerm u v - (realArcTerm u : ℂ)‖ ≤ 3 * Ctail1 * Real.exp (-(2 * u)) := by
  have hu : 0 < u := by linarith
  have h2u_pos : 0 < 2 * u := mul_pos zero_lt_two hu
  have hCtail1_nn : 0 ≤ Ctail1 := by
    rw [hCtail1]; have h0 := (divisorChainTailGen_exp_neg_ofReal zero_lt_one).2
    rw [Complex.ofReal_one] at h0; linarith
  set w : ℂ := Complex.exp (-((2 * u : ℝ) : ℂ) + Complex.I * ((2 * v : ℝ) : ℂ))
  have hw_n : ‖w‖ = Real.exp (-(2 * u)) := by dsimp [w]; rw [Complex.norm_exp]; simp
  have hw_le : ‖w‖ ≤ min (1 / 2) (1 / (2 * Kb)) :=
    le_trans (by rw [hw_n]; exact Real.exp_le_exp.mpr (by linarith)) hM₂_bin
  have hb_lo : (1 / 2 : ℝ) ≤ ‖binaryPartitionGen w‖ := by
    have hdiff : ‖binaryPartitionGen w - 1‖ ≤ 1 / 2 :=
      le_trans (hb_zero w (le_trans hw_le (min_le_left _ _)))
        (le_trans (mul_le_mul_of_nonneg_left (le_trans hw_le (min_le_right _ _)) hKb.le)
          (by field_simp; rfl))
    have htri := norm_sub_norm_le (1 : ℂ) (binaryPartitionGen w)
    rw [norm_one, norm_sub_rev] at htri; linarith
  have htail_le : 1 + (divisorChainTailGen (Complex.exp (-(u : ℂ)))).re ≤ Ctail1 := by
    have h : (divisorChainTailGen (Complex.exp (-(u : ℂ)))).re ≤
        (divisorChainTailGen (Complex.exp (-(1 : ℂ)))).re := by
      simpa using divisorChainTailGen_exp_neg_antitone zero_lt_one hu (by linarith)
    rw [hCtail1]; linarith
  have hnum_le : ‖1 + divisorChainTailGen (Complex.exp (-(u : ℂ) + Complex.I * (v : ℂ)))‖ ≤
      Ctail1 := by
    have hz_n : ‖Complex.exp (-(u : ℂ) + Complex.I * (v : ℂ))‖ = Real.exp (-u) := by
      rw [Complex.norm_exp]; simp
    have hnt := norm_divisorChainTailGen_le (by rw [hz_n, Real.exp_lt_one_iff]; linarith)
    rw [hz_n, Complex.ofReal_exp, Complex.ofReal_neg] at hnt
    have := norm_add_le (1 : ℂ) (divisorChainTailGen (Complex.exp (-(u : ℂ) + Complex.I * (v : ℂ))))
    rw [norm_one] at this; linarith
  have hc_le : ‖mainArcTerm u v‖ ≤ 2 * Ctail1 * Real.exp (-(2 * u)) := by
    dsimp [mainArcTerm]; rw [norm_div, norm_mul, hw_n]
    exact le_trans (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hnum_le (Real.exp_pos _).le) (by norm_num) hb_lo) (by ring_nf; rfl)
  have hp_le : realArcTerm u ≤ Ctail1 * Real.exp (-(2 * u)) := by
    dsimp [realArcTerm]; have h1 := (divisorChainTailGen_exp_neg_ofReal hu).2
    exact le_trans (_root_.div_le_self (mul_nonneg (Real.exp_pos _).le (by linarith))
      (binaryPartitionGen_exp_neg_ofReal h2u_pos).2)
      (by rw [mul_comm Ctail1]; exact mul_le_mul_of_nonneg_left htail_le (Real.exp_pos _).le)
  have htri := norm_sub_le (mainArcTerm u v) (realArcTerm u : ℂ)
  rw [Complex.norm_real, Real.norm_of_nonneg (realArcTerm_nonneg hu)] at htri; linarith

private lemma mainArc_region1_sum_bound {t L M₁ Cs Clow B_reg1 K_reg1 ε : ℝ}
    (ht : 0 < t) (hL_pos : 0 < L) (hM₁_pos : 0 < M₁)
    (hM₁_eq : M₁ = Real.exp (-(L ^ (5 / 16 : ℝ)))) (hCs : 0 < Cs) (hClow : 0 < Clow)
    (hK_reg1_pos : 0 < K_reg1) (hK_reg1_eq : K_reg1 = 2 * Clow / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))))
    (hB_reg1_eps : K_reg1 * Real.exp (-B_reg1) < ε / 5) (h4Cs : 4 * Cs ≤ L ^ (1 / 16 : ℝ))
    (hL516 : 4 * (2 * Cs + B_reg1) + 1 ≤ L ^ (5 / 16 : ℝ)) :
    let E_reg1 : ℝ := Clow * (Real.exp (Cs * (L ^ (1 / 4 : ℝ) + 2)) + 1)
    (Summable fun r : ℕ ↦ if (2 : ℝ) ^ r * t < M₁ then
        E_reg1 * ((2 : ℝ) ^ r * t) ^ (1 / 2 : ℝ) else 0) ∧
    (∑' r : ℕ, if (2 : ℝ) ^ r * t < M₁ then
        E_reg1 * ((2 : ℝ) ^ r * t) ^ (1 / 2 : ℝ) else 0) < ε / 5 := by
  intro E_reg1
  have h1r₂ : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num))
  obtain ⟨hg1_sum_raw, hg1_le_raw⟩ :=
    tsum_ite_lt_rpow_le ht hM₁_pos (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨(hg1_sum_raw.mul_left E_reg1).congr fun r ↦ by split_ifs <;> ring, ?_⟩
  rw [show (∑' r : ℕ, if (2 : ℝ) ^ r * t < M₁ then
        E_reg1 * ((2 : ℝ) ^ r * t) ^ (1 / 2 : ℝ) else 0) =
      E_reg1 * ∑' r : ℕ, if (2 : ℝ) ^ r * t < M₁ then ((2 : ℝ) ^ r * t) ^ (1 / 2 : ℝ) else 0 by
        rw [← tsum_mul_left]; congr 1; ext r; split_ifs <;> ring]
  have hE_le : E_reg1 ≤ 2 * Clow * Real.exp (Cs * (L ^ (1 / 4 : ℝ) + 2)) := by
    have := Real.one_le_exp (by positivity : 0 ≤ Cs * (L ^ (1 / 4 : ℝ) + 2))
    dsimp [E_reg1]; nlinarith
  have hexp_comb : Real.exp (Cs * (L ^ (1 / 4 : ℝ) + 2)) * M₁ ^ (1 / 2 : ℝ) ≤
      Real.exp (-B_reg1) := by
    rw [show M₁ ^ (1 / 2 : ℝ) = Real.exp (-(1 / 2) * L ^ (5 / 16 : ℝ)) by
      rw [hM₁_eq, ← Real.exp_mul]; congr 1; ring, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : Cs * L ^ (1 / 4 : ℝ) ≤ (1 / 4) * L ^ (5 / 16 : ℝ) := by
      rw [show L ^ (5 / 16 : ℝ) = L ^ (1 / 4 : ℝ) * L ^ (1 / 16 : ℝ) by
        rw [← Real.rpow_add hL_pos]; norm_num]
      nlinarith [Real.rpow_pos_of_pos hL_pos (1 / 4 : ℝ)]
    linarith
  have h1 := le_trans (mul_le_mul_of_nonneg_left hg1_le_raw (by dsimp [E_reg1]; positivity))
    (mul_le_mul_of_nonneg_right hE_le (by positivity))
  have hid : (2 * Clow * Real.exp (Cs * (L ^ (1 / 4 : ℝ) + 2))) *
        (M₁ ^ (1 / 2 : ℝ) / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))) =
      K_reg1 * (Real.exp (Cs * (L ^ (1 / 4 : ℝ) + 2)) * M₁ ^ (1 / 2 : ℝ)) := by
    rw [hK_reg1_eq]; ring
  linarith [mul_le_mul_of_nonneg_left hexp_comb hK_reg1_pos.le]

private lemma mainArc_region2_sum_bound {t L α δ M₂ K_δ C45' c_hi C5 K_reg2 ε : ℝ}
    (ht : 0 < t) (hL_pos : 0 < L) (hM₂_pos : 0 < M₂) (hK_δ : 0 < K_δ) (hC45' : 0 < C45')
    (hε : 0 < ε) (hα_L16 : α ≤ L ^ (-(1 / 16 : ℝ))) (hδ_eq : δ = K_δ * L ^ (-(1 / 16 : ℝ)))
    (hK_reg2_eq : K_reg2 = (2 * M₂ + 2 * K_δ) * c_hi + 10 * C45' * C5)
    (hL16_reg2 : 5 * K_reg2 / ε + 1 ≤ L ^ (1 / 16 : ℝ))
    (hper_hi : divisorChainPeriodicFactor t ≤ c_hi)
    (hfifth_sum : Summable fun r : ℤ ↦
      ((2 : ℝ) ^ r * t) ^ (1 / 5 : ℝ) * Real.exp (-(2 * ((2 : ℝ) ^ r * t))))
    (hfifth_le : (∑' r : ℤ, ((2 : ℝ) ^ r * t) ^ (1 / 5 : ℝ) *
      Real.exp (-(2 * ((2 : ℝ) ^ r * t)))) ≤ C5) :
    let g2 : ℕ → ℝ := fun r ↦ (2 * M₂ * α + 2 * δ) * divisorChainPeriodicTerm t r +
      10 * C45' * α * (((2 : ℝ) ^ r * t) ^ (1 / 5 : ℝ) * Real.exp (-(2 * ((2 : ℝ) ^ r * t))))
    Summable g2 ∧ (∑' r : ℕ, g2 r) < ε / 5 := by
  intro g2
  have hpTerm_nat_sum : Summable fun r : ℕ ↦ divisorChainPeriodicTerm t r :=
    (summable_int_iff_summable_nat_and_neg.mp (summable_divisorChainPeriodicTerm ht)).1
  have hfifth_nat_sum : Summable fun r : ℕ ↦
      ((2 : ℝ) ^ r * t) ^ (1 / 5 : ℝ) * Real.exp (-(2 * ((2 : ℝ) ^ r * t))) :=
    ((summable_int_iff_summable_nat_and_neg.mp hfifth_sum).1).congr fun r ↦ by simp [zpow_natCast]
  refine ⟨(hpTerm_nat_sum.mul_left _).add (hfifth_nat_sum.mul_left _), ?_⟩
  dsimp [g2]
  rw [Summable.tsum_add (hpTerm_nat_sum.mul_left _) (hfifth_nat_sum.mul_left _),
    tsum_mul_left, tsum_mul_left]
  have hp_nat_le : (∑' r : ℕ, divisorChainPeriodicTerm t r) ≤ c_hi := by
    have hsplit := tsum_int_split_nat_neg (summable_divisorChainPeriodicTerm ht)
    have hnn : 0 ≤ ∑' k : ℕ, divisorChainPeriodicTerm t (-(k + 1 : ℤ)) :=
      tsum_nonneg fun k ↦ divisorChainPeriodicTerm_nonneg ht _
    have hper_eq := divisorChainPeriodicFactor_eq_tsum t; linarith
  have h5_nat_le : (∑' r : ℕ, ((2 : ℝ) ^ r * t) ^ (1 / 5 : ℝ) *
      Real.exp (-(2 * ((2 : ℝ) ^ r * t)))) ≤ C5 := by
    have hsplit := tsum_int_split_nat_neg hfifth_sum
    have hnn : 0 ≤ ∑' k : ℕ, ((2 : ℝ) ^ (-(k + 1 : ℤ)) * t) ^ (1 / 5 : ℝ) *
        Real.exp (-(2 * ((2 : ℝ) ^ (-(k + 1 : ℤ)) * t))) :=
      tsum_nonneg fun k ↦ mul_nonneg (Real.rpow_nonneg
        (mul_pos (zpow_pos zero_lt_two _) ht).le _) (Real.exp_pos _).le
    rw [show (∑' r : ℕ, ((2 : ℝ) ^ r * t) ^ (1 / 5 : ℝ) * Real.exp (-(2 * ((2 : ℝ) ^ r * t)))) =
        ∑' r : ℕ, ((2 : ℝ) ^ (r : ℤ) * t) ^ (1 / 5 : ℝ) *
          Real.exp (-(2 * ((2 : ℝ) ^ (r : ℤ) * t))) by simp only [zpow_natCast]]
    linarith
  have hL16p : 0 < L ^ (-(1 / 16 : ℝ)) := Real.rpow_pos_of_pos hL_pos _
  have hpart1 : (2 * M₂ * α + 2 * δ) * (∑' r : ℕ, divisorChainPeriodicTerm t r) ≤
      (2 * M₂ + 2 * K_δ) * L ^ (-(1 / 16 : ℝ)) * c_hi :=
    mul_le_mul (by rw [hδ_eq]; nlinarith) hp_nat_le
      (tsum_nonneg fun r ↦ divisorChainPeriodicTerm_nonneg ht _) (by positivity)
  have hpart2 : 10 * C45' * α * (∑' r : ℕ, ((2 : ℝ) ^ r * t) ^ (1 / 5 : ℝ) *
      Real.exp (-(2 * ((2 : ℝ) ^ r * t)))) ≤ 10 * C45' * C5 * L ^ (-(1 / 16 : ℝ)) :=
    le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hα_L16 (by positivity)) h5_nat_le
      (tsum_nonneg fun _ ↦ by positivity) (by positivity)) (by ring_nf; rfl)
  have hfin : K_reg2 * L ^ (-(1 / 16 : ℝ)) < ε / 5 := by
    rw [Real.rpow_neg hL_pos.le, ← div_eq_mul_inv, div_lt_iff₀ (Real.rpow_pos_of_pos hL_pos _)]
    have h1 : 5 * K_reg2 / ε < L ^ (1 / 16 : ℝ) := by linarith
    rw [div_lt_iff₀ hε] at h1; linarith
  have hid : (2 * M₂ + 2 * K_δ) * L ^ (-(1 / 16 : ℝ)) * c_hi +
      10 * C45' * C5 * L ^ (-(1 / 16 : ℝ)) = K_reg2 * L ^ (-(1 / 16 : ℝ)) := by
    rw [hK_reg2_eq]; ring
  linarith

/-- Uniform main-arc convergence of `divisorChainRatio (exp (-t + I * θ))` to the multiplicatively
`2`-periodic factor `divisorChainPeriodicFactor t`. -/
theorem tendsto_divisorChainRatio_main_arc :
    ∀ ε > (0 : ℝ), ∃ t₀ > (0 : ℝ), ∀ t ∈ Set.Ioo (0 : ℝ) t₀, ∀ θ : ℝ,
      |θ| ≤ t * (Real.log (1 / t)) ^ (-(3 / 8 : ℝ)) →
        ‖divisorChainRatio (Complex.exp (-(t : ℂ) + Complex.I * θ)) -
          (divisorChainPeriodicFactor t : ℂ)‖ < ε := by
  intro ε hε
  obtain ⟨Kb, hKb, hb_zero⟩ := exists_norm_binaryPartitionGen_sub_one_le
  obtain ⟨Cs, hCs, hsec⟩ := exists_binaryPartitionLogGen_sector_diff_bounds
  obtain ⟨Kbin, hKbin, hbin_half⟩ := exists_norm_binaryPartitionGen_exp_sub_le_of_ge_half
  obtain ⟨Clow, hClow, hsmall⟩ := exists_one_add_divisorChainTailGen_div_le
  obtain ⟨C45, hC45, h45⟩ := exists_divisorChainTailGen_four_fifths_le
  obtain ⟨_, _, c_hi, hc_hi, hper_b⟩ := exists_divisorChainPeriodicFactor_bounds
  obtain ⟨Cneg, hCneg, hneg_b⟩ := exists_divisorChainPeriodicTerm_neg_tail_le
  obtain ⟨C5, hC5, hfifth⟩ := exists_tsum_zpow_fifth_exp_bound
  set Ctail1 : ℝ := 1 + (divisorChainTailGen (Complex.exp (-(1 : ℂ)))).re
  have hCtail1_pos : 0 < Ctail1 := by
    have h1 := (divisorChainTailGen_exp_neg_ofReal zero_lt_one).2
    rw [Complex.ofReal_one] at h1; dsimp [Ctail1]; linarith
  set C45' : ℝ := max C45 (divisorChainTailGen (Complex.exp (-((4 / 5 : ℝ) : ℂ)))).re
  have hC45'_pos : 0 < C45' := lt_of_lt_of_le hC45 (le_max_left _ _)
  set M₂ : ℝ := max (1 : ℝ) (max (Real.log (max 2 (2 * Kb)) / 2 + 1)
    (Real.log (30 * Ctail1 / ε + 1) / 2 + 1))
  have hM₂_ge1 : 1 ≤ M₂ := le_max_left _ _
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le zero_lt_one hM₂_ge1
  have hM₂_1 : Real.log (max 2 (2 * Kb)) / 2 + 1 ≤ M₂ :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hM₂_2 : Real.log (30 * Ctail1 / ε + 1) / 2 + 1 ≤ M₂ :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hM₂_bin : Real.exp (-(2 * M₂)) ≤ min (1 / 2) (1 / (2 * Kb)) := by
    have hexp : max 2 (2 * Kb) ≤ Real.exp (2 * M₂) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < max 2 (2 * Kb))]
      exact Real.exp_le_exp.mpr (by linarith [hM₂_1])
    rw [Real.exp_neg, le_min_iff]; constructor
    · rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num : (0 : ℝ) < 2) (le_trans (le_max_left _ _) hexp)
    · rw [one_div]; exact inv_anti₀ (by positivity) (le_trans (le_max_right _ _) hexp)
  have hM₂_eps : 6 * Ctail1 * Real.exp (-(2 * M₂)) < ε / 5 := by
    have hexp : 30 * Ctail1 / ε < Real.exp (2 * M₂) := by
      have h := Real.exp_lt_exp.mpr (by linarith [hM₂_2] : Real.log (30 * Ctail1 / ε + 1) < 2 * M₂)
      rw [Real.exp_log (by positivity)] at h; linarith
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    rw [div_lt_iff₀ hε] at hexp; linarith
  set r₂ : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have h1r₂ : 0 < 1 - r₂ := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num))
  set K_reg1 : ℝ := 2 * Clow / (1 - r₂); have hK_reg1_pos : 0 < K_reg1 := by positivity
  set K_δ : ℝ := 4 * Cs + 2 * Kbin * M₂; have hK_δ_pos : 0 < K_δ := by positivity
  set K_reg2 : ℝ := (2 * M₂ + 2 * K_δ) * c_hi + 10 * C45' * C5
  have hK_reg2_pos : 0 < K_reg2 := by positivity
  set B_reg1 : ℝ := Real.log (5 * K_reg1 / ε + 1) + 1
  have hB_reg1_pos : 0 < B_reg1 := by
    have hge1 : (1 : ℝ) ≤ 5 * K_reg1 / ε + 1 := by
      linarith [_root_.div_pos (mul_pos (by norm_num : (0 : ℝ) < 5) hK_reg1_pos) hε]
    dsimp [B_reg1]; linarith [Real.log_nonneg hge1]
  have hB_reg1_eps : K_reg1 * Real.exp (-B_reg1) < ε / 5 := by
    have hexp : 5 * K_reg1 / ε < Real.exp B_reg1 := by
      have h := Real.exp_lt_exp.mpr (lt_add_one (Real.log (5 * K_reg1 / ε + 1)))
      rw [Real.exp_log (by positivity)] at h; dsimp [B_reg1]; linarith
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    rw [div_lt_iff₀ hε] at hexp; linarith
  set A_min : ℝ := max (4 * Cs) (max (2 * K_δ) (5 * K_reg2 / ε + 1))
  set B_min : ℝ := max (Real.log 4 + 1) (4 * (2 * Cs + B_reg1) + 1)
  set L_min : ℝ := max 256 (max (A_min ^ (16 : ℕ)) (B_min ^ (4 : ℕ)))
  refine ⟨min (min 1 (Real.exp (-L_min))) ((ε / (5 * Cneg + 1)) ^ (2 : ℕ)), by positivity,
    fun t ht θ hθ ↦ ?_⟩
  have ht_pos : 0 < t := ht.1
  have ht_le1 : t ≤ 1 := le_trans ht.2.le (le_trans (min_le_left _ _) (min_le_left _ _))
  set L : ℝ := Real.log (1 / t)
  have hL_gt : L_min < L := by
    have ht_exp := lt_of_lt_of_le ht.2 (le_trans (min_le_left _ _) (min_le_right _ _))
    have h1t : Real.exp L_min < 1 / t := by
      rw [lt_div_iff₀ ht_pos]
      have := mul_lt_mul_of_pos_left ht_exp (Real.exp_pos L_min)
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this; linarith
    rw [← Real.log_exp L_min]; exact Real.log_lt_log (Real.exp_pos _) h1t
  have hL_ge256 : 256 ≤ L := le_trans (le_max_left _ _) hL_gt.le
  have hL_ge1 : 1 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  set α : ℝ := |θ| / t
  have hα_nn : 0 ≤ α := div_nonneg (abs_nonneg θ) ht_pos.le
  have hα_le : α ≤ L ^ (-(3 / 8 : ℝ)) := (div_le_iff₀ ht_pos).mpr (by simpa [mul_comm] using hθ)
  have hL16_ge : A_min ≤ L ^ (1 / 16 : ℝ) := by
    have hA_nn : 0 ≤ A_min := le_trans (by positivity) (le_max_left _ _)
    exact le_trans (by rw [← Real.rpow_natCast, ← Real.rpow_mul hA_nn]; norm_num)
      (Real.rpow_le_rpow (by positivity)
        (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_gt.le) (by norm_num))
  have hL516_ge : B_min ≤ L ^ (5 / 16 : ℝ) := by
    have hB_nn : 0 ≤ B_min := le_trans (by positivity) (le_max_left _ _)
    have hB_le : B_min ≤ L ^ (1 / 4 : ℝ) :=
      le_trans (by rw [← Real.rpow_natCast, ← Real.rpow_mul hB_nn]; norm_num)
        (Real.rpow_le_rpow (by positivity)
          (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL_gt.le) (by norm_num))
    exact le_trans hB_le (Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num))
  have hα_le_sixth : α ≤ 1 / 6 := by
    have h256 : (6 : ℝ) ≤ L ^ (3 / 8 : ℝ) := by
      have h2 : (6 : ℝ) ^ (8 : ℕ) ≤ L ^ (3 : ℕ) :=
        le_trans (by norm_num : (6 : ℝ) ^ (8 : ℕ) ≤ 256 ^ (3 : ℕ))
          (pow_le_pow_left₀ (by norm_num) hL_ge256 3)
      calc (6 : ℝ) = ((6 : ℝ) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (L ^ (3 : ℕ)) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
        _ = L ^ (3 / 8 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
    exact le_trans hα_le
      (by rw [Real.rpow_neg hL_pos.le, one_div]; exact inv_anti₀ (by norm_num) h256)
  have hα_le_L16 : α ≤ L ^ (-(1 / 16 : ℝ)) :=
    le_trans hα_le (Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num))
  set M₁ : ℝ := Real.exp (-(L ^ (5 / 16 : ℝ)))
  have hM₁_pos : 0 < M₁ := Real.exp_pos _
  have hM₁_lt : M₁ < 1 / 4 := by
    dsimp [M₁]; rw [Real.exp_neg, show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
    refine inv_strictAnti₀ (by norm_num) ?_
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    exact Real.exp_lt_exp.mpr (by linarith [le_trans (le_max_left _ _) hL516_ge])
  set z : ℂ := Complex.exp (-(t : ℂ) + Complex.I * θ)
  have hz_lt1 : ‖z‖ < 1 := by
    dsimp [z]; rw [Complex.norm_exp]; simp [Real.exp_lt_one_iff, ht_pos]
  set cTerm : ℕ → ℂ := fun r ↦ z ^ (2 ^ (r + 1)) * (1 + divisorChainTailGen (z ^ (2 ^ r))) /
      binaryPartitionGen (z ^ (2 ^ (r + 1)))
  have hcTerm_sum_norm : Summable fun r : ℕ ↦ ‖cTerm r‖ :=
    summable_norm_divisorChainRatio_term hz_lt1
  have hpTerm_nat_sum : Summable fun r : ℕ ↦ divisorChainPeriodicTerm t r :=
    (summable_int_iff_summable_nat_and_neg.mp (summable_divisorChainPeriodicTerm ht_pos)).1
  have hdiff_sum_norm : Summable fun r : ℕ ↦ ‖cTerm r - (divisorChainPeriodicTerm t r : ℂ)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun r ↦ by
        simpa [Complex.norm_real] using norm_sub_le (cTerm r) (divisorChainPeriodicTerm t r : ℂ))
      (hcTerm_sum_norm.add hpTerm_nat_sum.norm)
  have hmain_tri : ‖divisorChainRatio z - (divisorChainPeriodicFactor t : ℂ)‖ ≤
      (∑' r : ℕ, ‖cTerm r - (divisorChainPeriodicTerm t r : ℂ)‖) +
        (∑' k : ℕ, divisorChainPeriodicTerm t (-(k + 1 : ℤ))) := by
    have hsplit_per : (divisorChainPeriodicFactor t : ℂ) =
        (∑' r : ℕ, (divisorChainPeriodicTerm t r : ℂ)) +
          ((∑' k : ℕ, divisorChainPeriodicTerm t (-(k + 1 : ℤ)) : ℝ) : ℂ) := by
      rw [divisorChainPeriodicFactor_eq_tsum,
        tsum_int_split_nat_neg (summable_divisorChainPeriodicTerm ht_pos), Complex.ofReal_add,
        Complex.ofReal_tsum]
    have htsum_sub : (∑' r : ℕ, cTerm r) - (∑' r : ℕ, (divisorChainPeriodicTerm t r : ℂ)) =
        ∑' r : ℕ, (cTerm r - (divisorChainPeriodicTerm t r : ℂ)) :=
      (hcTerm_sum_norm.of_norm.tsum_sub (Complex.ofRealCLM.summable hpTerm_nat_sum)).symm
    rw [divisorChainRatio_def, hsplit_per, sub_add_eq_sub_sub, htsum_sub]
    have hneg_nn : 0 ≤ ∑' k : ℕ, divisorChainPeriodicTerm t (-(k + 1 : ℤ)) :=
      tsum_nonneg fun k ↦ divisorChainPeriodicTerm_nonneg ht_pos _
    have h1 := norm_sub_le (∑' r : ℕ, (cTerm r - (divisorChainPeriodicTerm t r : ℂ)))
      ((∑' k : ℕ, divisorChainPeriodicTerm t (-(k + 1 : ℤ)) : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hneg_nn] at h1
    linarith [norm_tsum_le_tsum_norm hdiff_sum_norm]
  have hpiece0 : (∑' k : ℕ, divisorChainPeriodicTerm t (-(k + 1 : ℤ))) < ε / 5 := by
    have hrt : t ^ (1 / 2 : ℝ) < ε / (5 * Cneg + 1) :=
      lt_of_lt_of_le (Real.rpow_lt_rpow ht_pos.le (lt_of_lt_of_le ht.2 (min_le_right _ _))
        (by norm_num)) (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num)
    calc (∑' k : ℕ, divisorChainPeriodicTerm t (-(k + 1 : ℤ))) ≤ Cneg * t ^ (1 / 2 : ℝ) :=
          hneg_b t ⟨ht_pos, ht_le1⟩
      _ < Cneg * (ε / (5 * Cneg + 1)) := mul_lt_mul_of_pos_left hrt hCneg
      _ < ε / 5 := by
          rw [show Cneg * (ε / (5 * Cneg + 1)) = (Cneg * ε) / (5 * Cneg + 1) by ring,
            div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  set δ : ℝ := K_δ * L ^ (-(1 / 16 : ℝ))
  have hδ_le_half : δ ≤ 1 / 2 := by
    have hge := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL16_ge
    dsimp [δ]
    rw [Real.rpow_neg hL_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hL_pos _)]
    linarith
  set E_reg1 : ℝ := Clow * (Real.exp (Cs * (L ^ (1 / 4 : ℝ) + 2)) + 1)
  set g1 : ℕ → ℝ := fun r ↦
    if (2 : ℝ) ^ r * t < M₁ then E_reg1 * ((2 : ℝ) ^ r * t) ^ (1 / 2 : ℝ) else 0
  set g2 : ℕ → ℝ := fun r ↦ (2 * M₂ * α + 2 * δ) * divisorChainPeriodicTerm t r +
      10 * C45' * α * (((2 : ℝ) ^ r * t) ^ (1 / 5 : ℝ) * Real.exp (-(2 * ((2 : ℝ) ^ r * t))))
  set g3 : ℕ → ℝ := fun r ↦
    if M₂ < (2 : ℝ) ^ r * t then 3 * Ctail1 * Real.exp (-(2 * ((2 : ℝ) ^ r * t))) else 0
  have hpt : ∀ r : ℕ, ‖cTerm r - (divisorChainPeriodicTerm t r : ℂ)‖ ≤ g1 r + g2 r + g3 r :=
    fun r ↦ by
      set u : ℝ := (2 : ℝ) ^ r * t; set v : ℝ := (2 : ℝ) ^ r * θ
      have hu_pos : 0 < u := mul_pos (pow_pos zero_lt_two r) ht_pos
      have h2u_pos : 0 < 2 * u := mul_pos zero_lt_two hu_pos
      have hv_abs : |v| / u = α := by
        dsimp [u, v, α]; rw [abs_mul, abs_of_pos (pow_pos zero_lt_two r)]
        have : (2 : ℝ) ^ r ≠ 0 := pow_ne_zero r two_ne_zero; field_simp
      have hv_le : |v| ≤ u / 6 := by
        have h := (div_le_iff₀ hu_pos).mp (hv_abs.le.trans hα_le_sixth); linarith
      have hcTerm_eq : cTerm r = mainArcTerm u v := by
        have hz_r : z ^ (2 ^ r) = Complex.exp (-(u : ℂ) + Complex.I * (v : ℂ)) := by
          dsimp [z, u, v]; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
        have hz_r1 : z ^ (2 ^ (r + 1)) =
            Complex.exp (-((2 * u : ℝ) : ℂ) + Complex.I * ((2 * v : ℝ) : ℂ)) := by
          dsimp [z, u, v]; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
        dsimp [cTerm, mainArcTerm]; rw [hz_r, hz_r1]
      have hpTerm_eq : divisorChainPeriodicTerm t r = realArcTerm u := by
        rw [divisorChainPeriodicTerm_eq_realArcTerm]; dsimp [u]; rw [zpow_natCast]
      have hg1_nn : 0 ≤ g1 r := by dsimp [g1, E_reg1]; split_ifs <;> positivity
      have hg2_nn : 0 ≤ g2 r := add_nonneg
        (mul_nonneg (by positivity) (divisorChainPeriodicTerm_nonneg ht_pos r)) (by positivity)
      have hg3_nn : 0 ≤ g3 r := by dsimp [g3]; split_ifs <;> positivity
      by_cases hR1 : u < M₁
      · have hu_lt_q : u < 1 / 4 := lt_trans hR1 hM₁_lt
        have hsmall_u := hsmall u ⟨hu_pos, by linarith⟩
        rw [show ((2 : ℝ) * u : ℂ) = ((2 * u : ℝ) : ℂ) by push_cast; ring] at hsmall_u
        have hbd := mainArc_region1_term_bound ht_pos hu_pos
          (le_mul_of_one_le_left ht_pos.le (one_le_pow₀ one_le_two)) hL_pos rfl hα_nn
          hα_le hα_le_sixth hv_abs hCs hClow hsmall_u
          (hsec (2 * u) ⟨h2u_pos, by linarith⟩ (2 * v)
            (by rw [abs_mul, abs_of_pos zero_lt_two]; linarith)).2
        have hg1_eq : g1 r = E_reg1 * u ^ (1 / 2 : ℝ) := ite_eq_left_iff.mpr fun h ↦ absurd hR1 h
        rw [hcTerm_eq, hpTerm_eq]; dsimp [E_reg1] at hg1_eq; linarith
      · by_cases hR3 : M₂ < u
        · have hbd := mainArc_region3_term_bound (v := v) hR3 hM₂_ge1 hKb rfl hM₂_bin hb_zero
          have hg3_eq : g3 r = 3 * Ctail1 * Real.exp (-(2 * u)) :=
            ite_eq_left_iff.mpr fun h ↦ absurd hR3 h
          rw [hcTerm_eq, hpTerm_eq]; linarith
        · push Not at hR1 hR3
          have h45'_u : (divisorChainTailGen (Complex.exp (-(((4 / 5 : ℝ) * u : ℝ) : ℂ)))).re ≤
              C45' * u ^ (1 / 5 : ℝ) *
                (binaryPartitionGen (Complex.exp (-((2 * u : ℝ) : ℂ)))).re := by
            rcases le_or_gt u 1 with hu1 | hu1
            · have h45u := h45 u ⟨hu_pos, hu1⟩
              rw [show ((2 : ℝ) * u : ℂ) = ((2 * u : ℝ) : ℂ) by push_cast; ring] at h45u
              have hb_nn : 0 ≤ (binaryPartitionGen (Complex.exp (-((2 * u : ℝ) : ℂ)))).re :=
                le_trans zero_le_one (binaryPartitionGen_exp_neg_ofReal h2u_pos).2
              exact le_trans h45u (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos hu_pos _).le)
                hb_nn)
            · have hant := divisorChainTailGen_exp_neg_antitone (by norm_num : (0 : ℝ) < 4 / 5)
                (by positivity : (0 : ℝ) < (4 / 5 : ℝ) * u) (by linarith)
              exact le_trans hant (le_trans (le_max_right _ _) (le_trans
                (le_mul_of_one_le_right hC45'_pos.le (Real.one_le_rpow hu1.le (by norm_num)))
                (le_mul_of_one_le_right (by positivity)
                  (binaryPartitionGen_exp_neg_ofReal h2u_pos).2)))
          have hbd := mainArc_region2_term_bound hu_pos hM₁_pos rfl hR1 hR3 hM₂_pos hL_ge1 hα_nn
            hα_le hα_le_L16 hv_abs hCs hKbin hC45'_pos rfl hδ_le_half
            (fun hu4 ↦ (hsec (2 * u) ⟨h2u_pos, by linarith⟩ (2 * v)
              (by rw [abs_mul, abs_of_pos zero_lt_two]; linarith)).1)
            (fun hu2 ↦ hbin_half (2 * u) hu2 (2 * v)) h45'_u
          have hg2_eq : g2 r = (2 * M₂ * α + 2 * δ) * realArcTerm u +
              10 * C45' * α * (u ^ (1 / 5 : ℝ) * Real.exp (-(2 * u))) := by
            dsimp [g2]; rw [hpTerm_eq]
          rw [hcTerm_eq, hpTerm_eq]; linarith
  obtain ⟨hg1_sum, hg1_bound⟩ := mainArc_region1_sum_bound ht_pos hL_pos hM₁_pos rfl hCs hClow
    hK_reg1_pos rfl hB_reg1_eps (le_trans (le_max_left _ _) hL16_ge)
    (le_trans (le_max_right _ _) hL516_ge)
  obtain ⟨hfifth_sum, hfifth_le⟩ := hfifth t ht_pos
  obtain ⟨hg2_sum, hg2_bound⟩ := mainArc_region2_sum_bound ht_pos hL_pos hM₂_pos hK_δ_pos
    hC45'_pos hε hα_le_L16 rfl rfl
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL16_ge)
    (hper_b t ht_pos).2 hfifth_sum hfifth_le
  obtain ⟨hg3_sum_raw, hg3_le_raw⟩ := tsum_ite_gt_exp_le ht_pos hM₂_ge1
  have hg3_sum : Summable g3 :=
    (hg3_sum_raw.mul_left (3 * Ctail1)).congr fun r ↦ by dsimp [g3]; split_ifs <;> ring
  have hg3_bound : (∑' r : ℕ, g3 r) < ε / 5 := by
    rw [show (∑' r : ℕ, g3 r) = 3 * Ctail1 * ∑' r : ℕ,
      if M₂ < (2 : ℝ) ^ r * t then Real.exp (-(2 * ((2 : ℝ) ^ r * t))) else 0 by
        rw [← tsum_mul_left]; congr 1; ext r; dsimp [g3]; split_ifs <;> ring]
    linarith [mul_le_mul_of_nonneg_left hg3_le_raw (by positivity : 0 ≤ 3 * Ctail1)]
  have hsum_main : (∑' r : ℕ, ‖cTerm r - (divisorChainPeriodicTerm t r : ℂ)‖) ≤
      (∑' r : ℕ, g1 r) + (∑' r : ℕ, g2 r) + (∑' r : ℕ, g3 r) :=
    le_trans (hdiff_sum_norm.tsum_le_tsum hpt ((hg1_sum.add hg2_sum).add hg3_sum)) (by
      rw [Summable.tsum_add (hg1_sum.add hg2_sum) hg3_sum, Summable.tsum_add hg1_sum hg2_sum])
  linarith

end Nat
