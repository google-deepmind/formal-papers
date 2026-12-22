module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ExplicitPsiBound
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeCountingProof
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeZetaZero
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PsiMasterBound
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaFiniteHeight
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroSums
import PaperLib.NumberTheory.ExplicitPrimeBounds.Hanson

/-!
# Rosser's 1941 Explicit Two-Sided Prime-Counting Bounds

This module proves Rosser's 1941 explicit two-sided bounds for the prime-counting function
$\pi(N)$ (J. Barkley Rosser, *Explicit bounds for some functions of prime numbers*, Amer. J. Math.
63(1), 1941, Theorem 29, eq. (67)), together with the $+1$ upper-bound variant and sharpness
counterexamples:

1. **Logarithmic threshold**: $4 < \log N$ for every $N \ge 55$, with sharpness witness
   $\log 54 < 4$.
2. **Explicit lower bound**: $\frac{N}{\log N + 2} < \pi(N)$ for all $N \ge 55$, proved via
   `ExplicitPrimeAbundancy.rosserSchoenfeldPrimeCountingBound_proved` for $N \ge 59$ and direct
   verification from $\pi(55) = 16$ and $e^4 < 55$ for $55 \le N \le 58$.
3. **Explicit upper bounds**: both $\pi(N) < \frac{N}{\log N - 4}$ and
   $\pi(N) + 1 < \frac{N}{\log N - 4}$ for all $N \ge 55$, proved via
   `Nat.primeCounting_le_125506_mul_div_log` on $55 \le N \le 10^7$ and via Abel summation from
   $M = 750\,000$ for $N \ge 10^7$ using `ExplicitPrimeAbundancy.theta_ge_rosser_schoenfeld` and
   an explicit Chebyshev upper bound $\theta(x) \le \psi(x) \le x(1 + 2 / \log x)$ for all
   $x \ge 750\,000$ (via `HannExplicitFormula` and `ZetaFiniteHeight` on
   $13.52 \le \log x \le 2000$ and `Complex.psi_div_x_sub_one_le` on $\log x \ge 2000$).
4. **Sign and threshold counterexamples**: concrete witnesses at $N = 55$ showing that replacing
   $\log N + 2$ by $\log N - 2$ fails for both $\pi(55) = 16$ and $\pi(55) + 1 = 17$, and that
   $\log 54 < 4$.

## Main declarations

- `Nat.four_lt_log`: $4 < \log N$ for all $N \ge 55$.
- `Nat.div_log_add_two_lt_primeCounting`: $\frac{N}{\log N + 2} < \pi(N)$ for all $N \ge 55$.
- `Nat.primeCounting_add_one_lt_div_log_sub_four`: $\pi(N) + 1 < \frac{N}{\log N - 4}$ for all
  $N \ge 55$.
- `Nat.primeCounting_lt_div_log_sub_four`: $\pi(N) < \frac{N}{\log N - 4}$ for all $N \ge 55$.
- `Nat.log_fifty_four_lt_four`: $\log 54 < 4$.
- `Nat.not_div_log_sub_two_lt_primeCounting_fifty_five`,
  `Nat.not_div_log_sub_two_lt_primeCounting_fifty_five_add_one`: concrete counterexamples at
  $N = 55$ showing $\neg \bigl(\frac{55}{\log 55 - 2} < \pi(55)\bigr)$ and
  $\neg \bigl(\frac{55}{\log 55 - 2} < \pi(55) + 1\bigr)$.

## References

* Michael Blank, *Are prime numbers and quadratic residues random?*, arXiv:2403.04490 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Real MeasureTheory Set Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace ExplicitPrimeBounds

/-! ### 1. Elementary Exponential, Logarithmic, and Division Bounds -/

private lemma pow_le_exp_nat {a : ℝ} (ha : 0 ≤ a) (k : ℕ) (h : a ≤ Real.exp 1) :
    a ^ k ≤ Real.exp (k : ℝ) := by
  rw [← mul_one (k : ℝ), Real.exp_natCast_mul]; exact pow_le_pow_left₀ ha h k

private lemma exp_nat_le_pow {b : ℝ} (k : ℕ) (h : Real.exp 1 ≤ b) :
    Real.exp (k : ℝ) ≤ b ^ k := by
  rw [← mul_one (k : ℝ), Real.exp_natCast_mul]; exact pow_le_pow_left₀ (Real.exp_pos 1).le h k

private lemma log_two_pow_le (k : ℕ) :
    Real.log ((2 ^ k : ℕ) : ℝ) ≤ (k : ℝ) * 693148 / 10 ^ 6 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  nlinarith [Real.log_two_lt_d9, Nat.cast_nonneg (α := ℝ) k]

private lemma le_log_two_pow (k : ℕ) :
    (k : ℝ) * 693147 / 10 ^ 6 ≤ Real.log ((2 ^ k : ℕ) : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) k]

private lemma nat_div_le_add_one (a : ℕ) {d : ℕ} (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ ((a / d + 1 : ℕ) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hd)]
  have h1 := Nat.div_add_mod a d; have h2 := Nat.mod_lt a hd
  exact_mod_cast (show a ≤ (a / d + 1) * d by rw [add_mul, one_mul, mul_comm _ d]; omega)

private lemma exp_half_ge : (13 / 8 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
  norm_num at hsum; linarith

private lemma exp_four_lt_fifty_five : Real.exp 4 < 55 := by
  have h1 := exp_nat_le_pow 4 (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 272 / 100)
  norm_num at h1; linarith

private lemma fifty_four_lt_exp_four : (54 : ℝ) < Real.exp 4 := by
  have h1 := pow_le_exp_nat (by norm_num) 4
    (by linarith [Real.exp_one_gt_d9] : (27182 / 10000 : ℝ) ≤ Real.exp 1)
  norm_num at h1; linarith

private lemma log_lt_five_of_55 : Real.log (55 : ℝ) < 5 := by
  have h1 := pow_le_exp_nat (by norm_num) 5
    (by linarith [Real.exp_one_gt_d9] : (2718 / 1000 : ℝ) ≤ Real.exp 1)
  norm_num at h1; exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith)

private lemma log_lt_eight_of_le_2000 {N : ℕ} (hN1 : 1 ≤ N) (hN2 : N ≤ 2000) :
    Real.log (N : ℝ) < 8 := by
  have h1 := pow_le_exp_nat (by norm_num) 8
    (by linarith [Real.exp_one_gt_d9] : (2718 / 1000 : ℝ) ≤ Real.exp 1)
  norm_num at h1
  have hNle : (N : ℝ) ≤ 2000 := by exact_mod_cast hN2
  exact (Real.log_lt_iff_lt_exp (by exact_mod_cast hN1)).mpr (hNle.trans_lt (by linarith))

private lemma log_lt_162_div_10_of_le_10M {N : ℕ} (hN1 : 1 ≤ N) (hN2 : N ≤ 10000000) :
    Real.log (N : ℝ) < 162 / 10 := by
  have h16 := pow_le_exp_nat (by norm_num) 16
    (by linarith [Real.exp_one_gt_d9] : (271828 / 100000 : ℝ) ≤ Real.exp 1)
  norm_num at h16
  have hfrac : (6 / 5 : ℝ) ≤ Real.exp (1 / 5 : ℝ) := by
    linarith [Real.add_one_le_exp (1 / 5 : ℝ)]
  have hsum : Real.exp (162 / 10 : ℝ) = Real.exp 16 * Real.exp (1 / 5 : ℝ) := by
    rw [← Real.exp_add]; congr 1; norm_num
  have hlt : (10000000 : ℝ) < Real.exp (162 / 10 : ℝ) := by
    rw [hsum]; nlinarith [Real.exp_pos (16 : ℝ)]
  have hNle : (N : ℝ) ≤ 10000000 := by exact_mod_cast hN2
  exact (Real.log_lt_iff_lt_exp (by exact_mod_cast hN1)).mpr (hNle.trans_lt hlt)

private lemma sixteen_lt_log_10M : (16 : ℝ) < Real.log (10000000 : ℝ) := by
  have h16 := exp_nat_le_pow 16 (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 27183 / 10000)
  norm_num at h16; exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith)

/-! ### 2. Explicit Chebyshev `ψ` Upper Bound on `13.52 ≤ log x ≤ 2000` -/

private lemma s4_band_bound {a b : ℕ} (ha10 : 10 ≤ a) (hab : a ≤ b)
    {laHi lbLo bound : ℝ} (hlaHi : Real.log (a : ℝ) ≤ laHi) (hlbLo : lbLo ≤ Real.log (b : ℝ))
    (hlb_ge : (183788 / 100000 : ℝ) ≤ lbLo)
    (hdiff_nn : 0 ≤ (3 * (laHi - 183787 / 100000) + 1) / (a : ℝ) ^ 3 -
      (3 * (lbLo - 183788 / 100000) + 1) / (b : ℝ) ^ 3)
    (hbnd :
      ((3 * (laHi - 183787 / 100000) + 1) / (a : ℝ) ^ 3 -
        (3 * (lbLo - 183788 / 100000) + 1) / (b : ℝ) ^ 3) / (18 * 314159 / 100000) +
      (2 * (4 * laHi + 21) / (a : ℝ) ^ 4 + (1 / (a : ℝ) ^ 4 - 1 / (b : ℝ) ^ 4)) ≤ bound) :
    ExplicitPrimeAbundancy.zetaZeroPowSum 4 (a : ℝ) (b : ℝ) ≤ bound := by
  have haR : (10 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha10
  have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have h4 := ExplicitPrimeAbundancy.zetaZeroPowSum_four_le haR habR
  have hlog2pi_lo := ExplicitPrimeAbundancy.log_two_pi_gt
  have hlog2pi_hi := ExplicitPrimeAbundancy.log_two_pi_lt
  have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hdiv_a_hi : Real.log ((a : ℝ) / (2 * π)) ≤ laHi - 183787 / 100000 := by
    rw [Real.log_div ha_pos.ne' (by positivity)]; linarith
  have hdiv_b_lo : lbLo - 183788 / 100000 ≤ Real.log ((b : ℝ) / (2 * π)) := by
    rw [Real.log_div hb_pos.ne' (by positivity)]; linarith
  have hdiv_b_nn : 0 ≤ 3 * Real.log ((b : ℝ) / (2 * π)) + 1 := by linarith
  have hnum_le :
      (3 * Real.log ((a : ℝ) / (2 * π)) + 1) / (a : ℝ) ^ 3 -
        (3 * Real.log ((b : ℝ) / (2 * π)) + 1) / (b : ℝ) ^ 3 ≤
      (3 * (laHi - 183787 / 100000) + 1) / (a : ℝ) ^ 3 -
        (3 * (lbLo - 183788 / 100000) + 1) / (b : ℝ) ^ 3 := by gcongr
  have hpi : (18 * 314159 / 100000 : ℝ) ≤ 18 * π := by linarith [Real.pi_gt_d6]
  have ht1 := div_le_div₀ hdiff_nn hnum_le (by norm_num) hpi
  have ht2 : 2 * (4 * Real.log (a : ℝ) + 21) / (a : ℝ) ^ 4 +
      (1 / (a : ℝ) ^ 4 - 1 / (b : ℝ) ^ 4) ≤
      2 * (4 * laHi + 21) / (a : ℝ) ^ 4 + (1 / (a : ℝ) ^ 4 - 1 / (b : ℝ) ^ 4) := by gcongr
  linarith

private lemma s4_band_9019_65536 :
    ExplicitPrimeAbundancy.zetaZeroPowSum 4 9019 65536 ≤ 57 / 10 ^ 14 :=
  s4_band_bound (a := 9019) (b := 65536) (by decide) (by decide)
    ExplicitPrimeAbundancy.log_9019_lt.le (by simpa using le_log_two_pow 16)
    (by norm_num) (by norm_num) (by norm_num)

private lemma s4_band_65536_1048576 :
    ExplicitPrimeAbundancy.zetaZeroPowSum 4 65536 1048576 ≤ 19 / 10 ^ 16 :=
  s4_band_bound (a := 65536) (b := 1048576) (by decide) (by decide)
    (by simpa using log_two_pow_le 16) (by simpa using le_log_two_pow 20)
    (by norm_num) (by norm_num) (by norm_num)

private lemma s4_tail_1048576 {T' : ℝ} (hT' : (1048576 : ℝ) ≤ T') :
    ExplicitPrimeAbundancy.zetaZeroPowSum 4 1048576 T' ≤ 57 / 10 ^ 20 := by
  have h4 := ExplicitPrimeAbundancy.zetaZeroPowSum_four_tail_le (a := 1048576) (b := T')
    (by norm_num) hT'
  have hlog2pi_lo := ExplicitPrimeAbundancy.log_two_pi_gt
  have h20_hi : Real.log (1048576 : ℝ) ≤ 20 * 693148 / 10 ^ 6 := by simpa using log_two_pow_le 20
  have hdiv : Real.log ((1048576 : ℝ) / (2 * π)) ≤ 12026 / 1000 := by
    rw [Real.log_div (by norm_num) (by positivity)]; linarith
  have hpi : (18 * 314159 / 100000 : ℝ) ≤ 18 * π := by linarith [Real.pi_gt_d6]
  have ht1 := div_le_div₀ (by norm_num : (0 : ℝ) ≤ 3 * (12026 / 1000) + 1)
    (by linarith : 3 * Real.log ((1048576 : ℝ) / (2 * π)) + 1 ≤ 3 * (12026 / 1000) + 1)
    (by positivity) (by gcongr : 18 * 314159 / 100000 * (1048576 : ℝ) ^ 3 ≤ 18 * π * 1048576 ^ 3)
  have ht2 : (8 * Real.log 1048576 + 43) / (1048576 : ℝ) ^ 4 ≤
      (8 * (20 * 693148 / 10 ^ 6) + 43) / 1048576 ^ 4 := by gcongr
  linarith [h4, ht1, ht2,
    show (3 * (12026 / 1000 : ℝ) + 1) / (18 * 314159 / 100000 * 1048576 ^ 3) +
      (8 * (20 * 693148 / 10 ^ 6) + 43) / 1048576 ^ 4 ≤ 57 / 10 ^ 20 by norm_num]

private lemma hann_le_chebyshevPsi {L x : ℝ} (hL : 0 < L) (hx : 0 < x) :
    Chebyshev.psi x ≤
      ∫ u in (0 : ℝ)..L, Chebyshev.psi (x * Real.exp L * Real.exp (-u)) *
        ExplicitPrimeAbundancy.hannWeight L u := by
  set y : ℝ := x * Real.exp L
  have hy : 0 < y := mul_pos hx (Real.exp_pos L)
  have hsub : Finset.Ioc 0 ⌊x⌋₊ ⊆ Finset.Ioc 0 ⌊y⌋₊ :=
    Finset.Ioc_subset_Ioc_right
      (Nat.floor_mono (le_mul_of_one_le_right hx.le (Real.one_le_exp hL.le)))
  rw [ExplicitPrimeAbundancy.hann_chebyshevPsi_eq_sum hL hy, Chebyshev.psi]
  have hle : ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n =
      ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
        Λ n * ExplicitPrimeAbundancy.hannRamp L (Real.log (y / (n : ℝ))) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hn).1
    have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp (Finset.mem_Ioc.mp hn).2
    have hge : L ≤ Real.log (y / (n : ℝ)) := by
      rw [Real.le_log_iff_exp_le (div_pos hy hn_pos), le_div_iff₀ hn_pos]
      simpa [y, mul_comm] using mul_le_mul_of_nonneg_right hnx (Real.exp_pos L).le
    rw [ExplicitPrimeAbundancy.hannRamp_of_ge hL hge, mul_one]
  rw [hle]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (ExplicitPrimeAbundancy.hannRamp_nonneg hL)

private lemma hann_psi_upper_bound {L x B : ℝ} (hL : 0 < L) (hL1 : L ≤ 1) (hx : 1 ≤ x)
    (hB : ∀ T : ℝ, 1 ≤ T → ExplicitPrimeAbundancy.zetaZeroSum L (x * Real.exp L) T ≤ B) :
    Chebyshev.psi x ≤
      x * Real.exp L + 136 + ExplicitPrimeAbundancy.hannLeftLineBound L (x * Real.exp L) +
        2 * B := by
  set y : ℝ := x * Real.exp L
  have hy1 : 1 ≤ y := one_le_mul_of_one_le_of_one_le hx (Real.one_le_exp hL.le)
  have h1 : Chebyshev.psi x ≤
      ∫ u in (0 : ℝ)..L, Chebyshev.psi (y * Real.exp (-u)) *
        ExplicitPrimeAbundancy.hannWeight L u := hann_le_chebyshevPsi hL (by linarith)
  have h2 := (abs_le.mp (ExplicitPrimeAbundancy.hann_explicit_formula_abs_le hL hL1 hy1 hB)).2
  have h3 : (ExplicitPrimeAbundancy.hannLaplace L 1).re ≤ 1 :=
    (abs_le.mp ((Complex.abs_re_le_norm (ExplicitPrimeAbundancy.hannLaplace L 1)).trans
      (ExplicitPrimeAbundancy.norm_hannLaplace_le_of_re_nonneg hL (by norm_num)))).2
  have h4 := (abs_le.mp (ExplicitPrimeAbundancy.abs_logDeriv_riemannZeta_zero_re_le
    (fun T _ ↦ ExplicitPrimeAbundancy.zetaZeroSum_one_one_le T))).1
  have h5 : y * (ExplicitPrimeAbundancy.hannLaplace L 1).re ≤ y := by nlinarith
  linarith

private lemma hann_four_factor_bound {lN a num e_s4 scale : ℕ}
    (hl : 0 < lN) (ha : 0 < a) (hω : 62832 < lN * a)
    (hscale : scale * 10 ^ e_s4 = 10 ^ 21) :
    ((8 * π ^ 2 / ((lN : ℝ) / 10 ^ 4) ^ 3) /
        (1 - (2 * π / (((lN : ℝ) / 10 ^ 4) * (a : ℝ))) ^ 2)) * ((num : ℝ) / 10 ^ e_s4) ≤
      (((79 * a ^ 2 * num * scale) / (lN * ((lN * a) ^ 2 - 62832 ^ 2)) + 1 : ℕ) : ℝ) /
        10 ^ 9 := by
  have hl_pos : (0 : ℝ) < lN := by exact_mod_cast hl
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
  have hpi2 : 8 * π ^ 2 ≤ 79 := by nlinarith [Real.pi_lt_d6, Real.pi_pos]
  have h2pi : 2 * π ≤ 62832 / 10000 := by linarith [Real.pi_lt_d6]
  have hω_sq : 62832 ^ 2 < (lN * a) ^ 2 := by nlinarith
  have hden_pos : 0 < lN * ((lN * a) ^ 2 - 62832 ^ 2) := mul_pos hl (Nat.sub_pos_of_lt hω_sq)
  have hrat : 2 * π / (((lN : ℝ) / 10 ^ 4) * (a : ℝ)) ≤ 62832 / ((lN : ℝ) * (a : ℝ)) := by
    rw [show (62832 : ℝ) / ((lN : ℝ) * (a : ℝ)) =
      (62832 / 10000 : ℝ) / (((lN : ℝ) / 10 ^ 4) * (a : ℝ)) by
      field_simp [hl_pos.ne', ha_pos.ne']; ring]
    exact div_le_div_of_nonneg_right h2pi (by positivity)
  have hden_ge :
      ((((lN * a) ^ 2 - 62832 ^ 2 : ℕ) : ℝ) / ((lN : ℝ) * (a : ℝ)) ^ 2) ≤
        1 - (2 * π / (((lN : ℝ) / 10 ^ 4) * (a : ℝ))) ^ 2 := by
    rw [Nat.cast_sub hω_sq.le]; push_cast
    have hsq := pow_le_pow_left₀ (by positivity) hrat 2
    have heq : 1 - (62832 / ((lN : ℝ) * (a : ℝ))) ^ 2 =
        (((lN : ℝ) * (a : ℝ)) ^ 2 - 62832 ^ 2) / ((lN : ℝ) * (a : ℝ)) ^ 2 := by
      field_simp [hl_pos.ne', ha_pos.ne']
    linarith
  have hfrac := div_le_div₀ (by positivity)
    (div_le_div_of_nonneg_right hpi2 (by positivity : (0 : ℝ) ≤ ((lN : ℝ) / 10 ^ 4) ^ 3))
    (div_pos (by exact_mod_cast Nat.sub_pos_of_lt hω_sq) (by positivity)) hden_ge
  set dN : ℕ := lN * ((lN * a) ^ 2 - 62832 ^ 2)
  set sN : ℕ := (lN * a) ^ 2 - 62832 ^ 2
  have hs_ne : (sN : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hω_sq).ne'
  have hd_eq : (dN : ℝ) = (lN : ℝ) * (sN : ℝ) := by dsimp only [dN, sN]; push_cast; ring
  have hscaleR : (scale : ℝ) * (10 : ℝ) ^ e_s4 = 10 ^ 21 := by exact_mod_cast hscale
  have hstep :
      ((79 / ((lN : ℝ) / 10 ^ 4) ^ 3) / ((sN : ℝ) / ((lN : ℝ) * (a : ℝ)) ^ 2)) *
          ((num : ℝ) / 10 ^ e_s4) =
        (((79 * a ^ 2 * num * scale : ℕ) : ℝ) / (dN : ℝ)) / 10 ^ 9 := by
    push_cast
    rw [hd_eq, show (scale : ℝ) = 10 ^ 21 / (10 : ℝ) ^ e_s4 by
      rw [eq_div_iff (by positivity)]; exact hscaleR]
    field_simp [hl_pos.ne', ha_pos.ne', hs_ne]
  calc ((8 * π ^ 2 / ((lN : ℝ) / 10 ^ 4) ^ 3) /
          (1 - (2 * π / (((lN : ℝ) / 10 ^ 4) * (a : ℝ))) ^ 2)) * ((num : ℝ) / 10 ^ e_s4)
      ≤ ((79 / ((lN : ℝ) / 10 ^ 4) ^ 3) / ((sN : ℝ) / ((lN : ℝ) * (a : ℝ)) ^ 2)) *
          ((num : ℝ) / 10 ^ e_s4) := mul_le_mul_of_nonneg_right hfrac (by positivity)
    _ = (((79 * a ^ 2 * num * scale : ℕ) : ℝ) / (dN : ℝ)) / 10 ^ 9 := hstep
    _ ≤ (((79 * a ^ 2 * num * scale) / dN + 1 : ℕ) : ℝ) / 10 ^ 9 :=
        div_le_div_of_nonneg_right (nat_div_le_add_one _ hden_pos) (by positivity)

private def expNegNat (k : ℕ) : ℕ := (10 ^ 9 * 1000 ^ k) / 2718 ^ k + 1

private lemma exp_neg_mul_cap_le {a num den cap : ℕ} {y : ℝ} (hden : 0 < den)
    (hy : (a : ℝ) / 100 ≤ Real.log y) :
    Real.exp (-((num : ℝ) / (den : ℝ) * Real.log y)) ≤
      (expNegNat (min (num * a / (100 * den)) cap) : ℝ) / 10 ^ 9 := by
  set d := 100 * den
  set k := min (num * a / d) cap
  have hdR : (0 : ℝ) < d := by dsimp [d]; positivity
  have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
  have hdiv : ((num * a / d : ℕ) : ℝ) ≤ (num : ℝ) * (a : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hdR]; exact_mod_cast Nat.div_mul_le_self (num * a) d
  have hmul : (num : ℝ) * (a : ℝ) / (d : ℝ) ≤ (num : ℝ) / (den : ℝ) * Real.log y := by
    calc (num : ℝ) * (a : ℝ) / (d : ℝ)
        = (num : ℝ) / (den : ℝ) * ((a : ℝ) / 100) := by
          dsimp [d]; push_cast; field_simp [hdenR.ne']
      _ ≤ (num : ℝ) / (den : ℝ) * Real.log y := mul_le_mul_of_nonneg_left hy (by positivity)
  have hk : (k : ℝ) ≤ (num : ℝ) / (den : ℝ) * Real.log y :=
    le_trans (by exact_mod_cast Nat.min_le_left _ cap) (hdiv.trans hmul)
  have hpow := pow_le_exp_nat (by norm_num) k
    (by linarith [Real.exp_one_gt_d9] : (2718 / 1000 : ℝ) ≤ Real.exp 1)
  have hexp :
      Real.exp (-((num : ℝ) / (den : ℝ) * Real.log y)) ≤ (1000 : ℝ) ^ k / (2718 : ℝ) ^ k := by
    calc Real.exp (-((num : ℝ) / (den : ℝ) * Real.log y)) ≤ Real.exp (-(k : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (k : ℝ))⁻¹ := Real.exp_neg _
      _ ≤ ((2718 / 1000 : ℝ) ^ k)⁻¹ := inv_anti₀ (by positivity) hpow
      _ = (1000 : ℝ) ^ k / (2718 : ℝ) ^ k := by rw [div_pow, inv_div]
  have hnat := nat_div_le_add_one (10 ^ 9 * 1000 ^ k) (pow_pos (by decide : 0 < 2718) k)
  have hrhs : (1000 : ℝ) ^ k / (2718 : ℝ) ^ k =
      (((10 ^ 9 * 1000 ^ k : ℕ) : ℝ) / ((2718 ^ k : ℕ) : ℝ)) / 10 ^ 9 := by
    push_cast; field_simp; norm_num
  have hcast : (expNegNat k : ℝ) / 10 ^ 9 =
      ((10 ^ 9 * 1000 ^ k / 2718 ^ k + 1 : ℕ) : ℝ) / 10 ^ 9 := rfl
  rw [hcast]
  exact hexp.trans (hrhs ▸ div_le_div_of_nonneg_right hnat (by positivity))

private lemma band_exp_coeff_9019 :
    (93 / 10000 : ℝ) ≤ 1 / ((966 / 100 : ℝ) * Real.log 65536) := by
  have hlog : Real.log ((65536 : ℕ) : ℝ) ≤ 16 * 693148 / 10 ^ 6 := by
    simpa using log_two_pow_le 16
  have hlog_pos : 0 < Real.log (65536 : ℝ) := Real.log_pos (by norm_num)
  rw [le_div_iff₀ (by positivity)]; norm_num at hlog; nlinarith

private lemma band_exp_coeff_65536 :
    (74 / 10000 : ℝ) ≤ 1 / ((966 / 100 : ℝ) * Real.log 1048576) := by
  have hlog : Real.log ((1048576 : ℕ) : ℝ) ≤ 20 * 693148 / 10 ^ 6 := by
    simpa using log_two_pow_le 20
  have hlog_pos : 0 < Real.log (1048576 : ℝ) := Real.log_pos (by norm_num)
  rw [le_div_iff₀ (by positivity)]; norm_num at hlog; nlinarith

private lemma upper_rh_band_le {L y : ℝ} (hL : 0 < L) (hy : 0 < y)
    {eHalf : ℕ} (heHalf : Real.exp (-Real.log y / 2) ≤ (eHalf : ℝ) / 10 ^ 9) :
    ExplicitPrimeAbundancy.zetaZeroBandSum L y 13 9019 ≤
      y * (((93 * eHalf / 10 + 1 : ℕ) : ℝ) / 10 ^ 9) := by
  have hstep : ExplicitPrimeAbundancy.zetaZeroBandSum L y 13 9019 ≤
      (y * Real.exp (-Real.log y / 2)) * ExplicitPrimeAbundancy.zetaZeroPowSum 1 13 9019 := by
    refine ExplicitPrimeAbundancy.zetaZeroBandSum_le_powSum (by norm_num) fun ρ hρ _ h9019 ↦ ?_
    obtain ⟨hre0, _, hζ0⟩ :=
      ExplicitPrimeAbundancy.zero_strip_of_zetaEntireCompletion_eq_zero hρ
    have him_pos : 0 < ρ.im := by linarith
    have hre_half : ρ.re = 1 / 2 :=
      (ExplicitPrimeAbundancy.riemannHypothesis_9019 hζ0 hre0
        (by rw [abs_of_pos him_pos]; exact h9019)).1
    have hy_half : y ^ ρ.re = y * Real.exp (-Real.log y / 2) := by
      rw [hre_half, Real.rpow_def_of_pos hy]; nth_rw 2 [← Real.exp_log hy]
      rw [← Real.exp_add]; congr 1; ring
    have hΦ := ExplicitPrimeAbundancy.norm_hannLaplace_div_le_one_div_im hL hre0.le him_pos
    rw [hy_half]
    calc y * Real.exp (-Real.log y / 2) * ‖ExplicitPrimeAbundancy.hannLaplace L ρ / ρ‖
        ≤ y * Real.exp (-Real.log y / 2) * (1 / ρ.im) :=
          mul_le_mul_of_nonneg_left hΦ (by positivity)
      _ = y * Real.exp (-Real.log y / 2) / ρ.im ^ 1 := by ring
  have hz : (93 / 10 : ℝ) * ((eHalf : ℝ) / 10 ^ 9) ≤ ((93 * eHalf / 10 + 1 : ℕ) : ℝ) / 10 ^ 9 := by
    rw [show (93 / 10 : ℝ) * ((eHalf : ℝ) / 10 ^ 9) =
      (((93 * eHalf : ℕ) : ℝ) / 10) / 10 ^ 9 by push_cast; ring]
    exact div_le_div_of_nonneg_right (nat_div_le_add_one (93 * eHalf) (by decide)) (by positivity)
  calc ExplicitPrimeAbundancy.zetaZeroBandSum L y 13 9019
      ≤ (y * Real.exp (-Real.log y / 2)) * (93 / 10) :=
        hstep.trans (mul_le_mul_of_nonneg_left
          ExplicitPrimeAbundancy.zetaZeroPowSum_13_9019_le (by positivity))
    _ ≤ y * ((93 / 10 : ℝ) * ((eHalf : ℝ) / 10 ^ 9)) := by
        nlinarith [mul_le_mul_of_nonneg_left heHalf hy.le]
    _ ≤ y * (((93 * eHalf / 10 + 1 : ℕ) : ℝ) / 10 ^ 9) := mul_le_mul_of_nonneg_left hz hy.le

private lemma upper_stechkin_band_le {lN : ℕ} (hl : 0 < lN) {y : ℝ} (hy1 : 1 ≤ y)
    {a b c : ℝ} (aN num e_s4 scale : ℕ)
    (ha_eq : a = (aN : ℝ)) (ha20 : 20 ≤ a) (hω : 62832 < lN * aN)
    (hc : c ≤ 1 / ((966 / 100) * Real.log b)) (hscale : scale * 10 ^ e_s4 = 10 ^ 21)
    (hs4 : ExplicitPrimeAbundancy.zetaZeroPowSum 4 a b ≤ (num : ℝ) / 10 ^ e_s4)
    {eB : ℕ} (heB : Real.exp (-c * Real.log y) ≤ (eB : ℝ) / 10 ^ 9) :
    let L : ℝ := (lN : ℝ) / 10 ^ 4
    let bN : ℕ := (79 * aN ^ 2 * num * scale) / (lN * ((lN * aN) ^ 2 - 62832 ^ 2)) + 1
    ExplicitPrimeAbundancy.zetaZeroBandSum L y a b ≤
      y * (((bN * eB / 10 ^ 9 + 1 : ℕ) : ℝ) / 10 ^ 9) := by
  intro L bN
  have hy_pos : 0 < y := by linarith
  have hL_pos : 0 < L := by simp only [L]; positivity
  have ha_posN : 0 < aN := by
    by_contra h0; have : aN = 0 := by omega
    subst this; simp at ha_eq; linarith
  have hωR : 2 * π / L < a := by
    rw [div_lt_iff₀ hL_pos, ha_eq]
    have h2pi : 2 * π < 62832 / 10000 := by linarith [Real.pi_lt_d6]
    have hlt : (62832 : ℝ) < (lN : ℝ) * (aN : ℝ) := by exact_mod_cast hω
    have heq : (aN : ℝ) * L = ((lN : ℝ) * (aN : ℝ)) / 10 ^ 4 := by simp only [L]; ring
    linarith
  set F : ℝ := (8 * π ^ 2 / L ^ 3) / (1 - (2 * π / (L * a)) ^ 2)
  have hF_nn : 0 ≤ F := by
    have h1 : 2 * π / (L * a) < 1 := by
      rw [div_lt_one (by positivity)]; rw [div_lt_iff₀ hL_pos] at hωR; linarith
    have h2 : 0 < 1 - (2 * π / (L * a)) ^ 2 := by
      have h0 : 0 < 2 * π / (L * a) := by positivity
      nlinarith only [h0, h1]
    positivity
  have hstep : ExplicitPrimeAbundancy.zetaZeroBandSum L y a b ≤
      (y * Real.exp (-c * Real.log y) * F) * ExplicitPrimeAbundancy.zetaZeroPowSum 4 a b := by
    refine ExplicitPrimeAbundancy.zetaZeroBandSum_le_powSum (by linarith) fun ρ hρ ha_im hb_im ↦ ?_
    obtain ⟨hre0, _, hζ0⟩ :=
      ExplicitPrimeAbundancy.zero_strip_of_zetaEntireCompletion_eq_zero hρ
    have him_pos : 0 < ρ.im := by linarith
    have hst := ExplicitPrimeAbundancy.riemannZeta_zero_free_stechkin hζ0 hre0
      (by rw [abs_of_pos him_pos]; linarith)
    rw [abs_of_pos him_pos] at hst
    have hlog_le : Real.log ρ.im ≤ Real.log b := Real.log_le_log him_pos hb_im
    have hlog_pos : 0 < Real.log ρ.im := Real.log_pos (by linarith)
    have hre_le : ρ.re - 1 ≤ -c := by
      have h1 := one_div_le_one_div_of_le (by positivity : 0 < (966 / 100 : ℝ) * Real.log ρ.im)
        (mul_le_mul_of_nonneg_left hlog_le (by norm_num))
      linarith
    have hy_b : y ^ ρ.re ≤ y * Real.exp (-c * Real.log y) := by
      have hy_eq : y ^ ρ.re = y * Real.exp ((ρ.re - 1) * Real.log y) := by
        rw [Real.rpow_def_of_pos hy_pos]; nth_rw 2 [← Real.exp_log hy_pos]
        rw [← Real.exp_add]; congr 1; ring
      rw [hy_eq]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_right hre_le (Real.log_nonneg hy1)).trans_eq (by ring))) hy_pos.le
    have hΦ := ExplicitPrimeAbundancy.norm_hannLaplace_div_le_four_pow hL_pos hωR hre0.le ha_im
    calc y ^ ρ.re * ‖ExplicitPrimeAbundancy.hannLaplace L ρ / ρ‖
        ≤ (y * Real.exp (-c * Real.log y)) * (F / ρ.im ^ 4) :=
          mul_le_mul hy_b hΦ (norm_nonneg _) (by positivity)
      _ = (y * Real.exp (-c * Real.log y) * F) / ρ.im ^ 4 := by ring
  have hfac := hann_four_factor_bound (lN := lN) (a := aN) (num := num) (e_s4 := e_s4)
    (scale := scale) hl ha_posN hω hscale
  rw [← ha_eq] at hfac
  have hF_bd : F * ExplicitPrimeAbundancy.zetaZeroPowSum 4 a b ≤ (bN : ℝ) / 10 ^ 9 :=
    (mul_le_mul_of_nonneg_left hs4 hF_nn).trans hfac
  have hmul_b : ((bN : ℝ) / 10 ^ 9) * ((eB : ℝ) / 10 ^ 9) ≤
      ((bN * eB / 10 ^ 9 + 1 : ℕ) : ℝ) / 10 ^ 9 := by
    rw [show ((bN : ℝ) / 10 ^ 9) * ((eB : ℝ) / 10 ^ 9) =
      (((bN * eB : ℕ) : ℝ) / 10 ^ 9) / 10 ^ 9 by push_cast; ring]
    have hnd := nat_div_le_add_one (bN * eB) (d := 10 ^ 9) (by decide)
    simp only [Nat.cast_pow, Nat.cast_ofNat] at hnd
    exact div_le_div_of_nonneg_right hnd (by positivity)
  calc ExplicitPrimeAbundancy.zetaZeroBandSum L y a b
      ≤ y * (F * ExplicitPrimeAbundancy.zetaZeroPowSum 4 a b) * Real.exp (-c * Real.log y) := by
        linarith
    _ ≤ y * ((bN : ℝ) / 10 ^ 9) * ((eB : ℝ) / 10 ^ 9) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hF_bd hy_pos.le) heB (Real.exp_pos _).le
          (by positivity)
    _ = y * (((bN : ℝ) / 10 ^ 9) * ((eB : ℝ) / 10 ^ 9)) := by ring
    _ ≤ y * (((bN * eB / 10 ^ 9 + 1 : ℕ) : ℝ) / 10 ^ 9) :=
        mul_le_mul_of_nonneg_left hmul_b hy_pos.le

private lemma upper_tail_band_le {lN : ℕ} (hl8 : 8 ≤ lN) {y T' : ℝ}
    (hy1 : 1 ≤ y) (hT' : (1048576 : ℝ) ≤ T') :
    let L : ℝ := (lN : ℝ) / 10 ^ 4
    let bT : ℕ := (79 * 1048576 ^ 2 * 57 * 10) / (lN * ((lN * 1048576) ^ 2 - 62832 ^ 2)) + 1
    ExplicitPrimeAbundancy.zetaZeroBandSum L y 1048576 T' ≤ y * ((bT : ℝ) / 10 ^ 9) := by
  intro L bT
  have hy_pos : 0 < y := by linarith
  have hL_pos : 0 < L := by simp only [L]; positivity
  have hωR : 2 * π / L < (1048576 : ℝ) := by
    rw [div_lt_iff₀ hL_pos]
    have h2pi : 2 * π < 62832 / 10000 := by linarith [Real.pi_lt_d6]
    have hlt : (62832 : ℝ) < (lN : ℝ) * 1048576 := by
      have : (8 : ℝ) ≤ lN := by exact_mod_cast hl8
      nlinarith
    have heq : (1048576 : ℝ) * L = ((lN : ℝ) * 1048576) / 10 ^ 4 := by simp only [L]; ring
    linarith
  set F : ℝ := (8 * π ^ 2 / L ^ 3) / (1 - (2 * π / (L * 1048576)) ^ 2)
  have hstep : ExplicitPrimeAbundancy.zetaZeroBandSum L y 1048576 T' ≤
      (y * F) * ExplicitPrimeAbundancy.zetaZeroPowSum 4 1048576 T' := by
    refine ExplicitPrimeAbundancy.zetaZeroBandSum_le_powSum (by norm_num) fun ρ hρ ha_im _ ↦ ?_
    obtain ⟨hre0, hre1, _⟩ :=
      ExplicitPrimeAbundancy.zero_strip_of_zetaEntireCompletion_eq_zero hρ
    have hy_le : y ^ ρ.re ≤ y :=
      (Real.rpow_le_rpow_of_exponent_le hy1 hre1.le).trans_eq (Real.rpow_one y)
    have hΦ := ExplicitPrimeAbundancy.norm_hannLaplace_div_le_four_pow hL_pos hωR hre0.le ha_im
    calc y ^ ρ.re * ‖ExplicitPrimeAbundancy.hannLaplace L ρ / ρ‖
        ≤ y * (F / ρ.im ^ 4) := mul_le_mul hy_le hΦ (norm_nonneg _) hy_pos.le
      _ = (y * F) / ρ.im ^ 4 := by ring
  have hfac := hann_four_factor_bound (lN := lN) (a := 1048576) (num := 57) (e_s4 := 20)
    (scale := 10) (by omega) (by norm_num) (by nlinarith) (by norm_num)
  have hF_nn : 0 ≤ F := by
    have h1 : 2 * π / (L * 1048576) < 1 := by
      rw [div_lt_one (by positivity)]; rw [div_lt_iff₀ hL_pos] at hωR; linarith
    have h2 : 0 < 1 - (2 * π / (L * 1048576)) ^ 2 := by
      have h0 : 0 < 2 * π / (L * 1048576) := by positivity
      nlinarith only [h0, h1]
    positivity
  calc ExplicitPrimeAbundancy.zetaZeroBandSum L y 1048576 T'
      ≤ (y * F) * (57 / 10 ^ 20) :=
        hstep.trans (mul_le_mul_of_nonneg_left (s4_tail_1048576 hT') (by positivity))
    _ = y * (F * (57 / 10 ^ 20)) := by ring
    _ ≤ y * ((bT : ℝ) / 10 ^ 9) := mul_le_mul_of_nonneg_left hfac hy_pos.le

private lemma hann_leftLineBound_div_le {L y : ℝ} (hL_ge : (8 / 10 ^ 4 : ℝ) ≤ L)
    (hL1 : L ≤ 1) (hy : 0 < y) :
    ExplicitPrimeAbundancy.hannLeftLineBound L y / y ≤
      Real.exp (-(3 / 2 : ℝ) * Real.log y) * 1823 := by
  have hL_pos : 0 < L := by linarith
  rw [ExplicitPrimeAbundancy.hannLeftLineBound_eq]
  have h4pi : 4 * π / L + 2 ≤ 400000 := by
    have h1 : 4 * π / L ≤ 4 * (315 / 100 : ℝ) / (8 / 10 ^ 4) :=
      div_le_div₀ (by positivity) (by linarith [Real.pi_lt_d6]) (by norm_num) hL_ge
    linarith
  have hlog1 : Real.log (4 * π / L + 2) ≤ 13 :=
    (Real.log_le_iff_le_exp (by positivity)).mpr (h4pi.trans ExplicitPrimeAbundancy.exp_13_gt.le)
  have hlog2 : Real.log (4 * π / L) ≤ 13 :=
    (Real.log_le_log (by positivity) (by linarith)).trans hlog1
  have hlog2_nn : 0 ≤ Real.log (4 * π / L) :=
    Real.log_nonneg ((one_le_div hL_pos).mpr (by linarith [Real.pi_gt_three]))
  have hinvL : 1 / L ≤ 1250 := by rw [div_le_iff₀ hL_pos]; linarith
  have hcoeff : 40 + (Real.log (4 * π / L + 2) + 28) * Real.log (4 * π / L) + 1 / L ≤ 1823 := by
    nlinarith
  have hypow : y ^ (-(1 / 2 : ℝ)) / y = Real.exp (-(3 / 2 : ℝ) * Real.log y) := by
    rw [Real.rpow_def_of_pos hy]; nth_rw 2 [← Real.exp_log hy]; rw [← Real.exp_sub]; congr 1; ring
  calc y ^ (-(1 / 2 : ℝ)) *
        (40 + (Real.log (4 * π / L + 2) + 28) * Real.log (4 * π / L) + 1 / L) / y
      = (y ^ (-(1 / 2 : ℝ)) / y) *
          (40 + (Real.log (4 * π / L + 2) + 28) * Real.log (4 * π / L) + 1 / L) := by ring
    _ ≤ Real.exp (-(3 / 2 : ℝ) * Real.log y) * 1823 := by
        rw [hypow]; exact mul_le_mul_of_nonneg_left hcoeff (Real.exp_pos _).le

private lemma upper_interval_alg {x L : ℝ} {lN uHiN eOne e32 zSum : ℕ}
    (hx_pos : 0 < x) (hL_pos : 0 < L) (hL1 : L ≤ 1) (hL_eq : L = (lN : ℝ) / 10 ^ 4)
    (hu_pos : 0 < Real.log x) (huHi : Real.log x ≤ (uHiN : ℝ) / 100)
    (hpsi : Chebyshev.psi x ≤ x * Real.exp L + 136 +
      ExplicitPrimeAbundancy.hannLeftLineBound L (x * Real.exp L) +
      2 * (x * Real.exp L * ((zSum : ℝ) / 10 ^ 9)))
    (hleft : ExplicitPrimeAbundancy.hannLeftLineBound L (x * Real.exp L) / (x * Real.exp L) ≤
      Real.exp (-(3 / 2 : ℝ) * Real.log (x * Real.exp L)) * 1823)
    (heOne : Real.exp (-Real.log (x * Real.exp L)) ≤ (eOne : ℝ) / 10 ^ 9)
    (he32 : Real.exp (-(3 / 2 : ℝ) * Real.log (x * Real.exp L)) ≤ (e32 : ℝ) / 10 ^ 9)
    (htot : uHiN * ((10 ^ 8 + 10 ^ 4 * lN + lN ^ 2) * (136 * eOne + 1823 * e32 + 2 * zSum) +
      (10 ^ 4 * lN + lN ^ 2) * 10 ^ 9) ≤ 2 * 10 ^ 19) :
    Chebyshev.psi x / x - 1 ≤ 2 / Real.log x := by
  set y : ℝ := x * Real.exp L
  have hy_pos : 0 < y := mul_pos hx_pos (Real.exp_pos L)
  have hexpL_bd : Real.exp L ≤ 1 + L + L ^ 2 := by
    have hb := Real.exp_bound' hL_pos.le hL1 (n := 2) (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, zero_add, pow_zero,
      div_one, Nat.cast_one, pow_one, Nat.cast_ofNat] at hb
    nlinarith [sq_nonneg L]
  have h136 : 136 / y ≤ 136 * Real.exp (-Real.log y) := by
    rw [Real.exp_neg, Real.exp_log hy_pos, div_eq_mul_inv]
  have hdiv_x : Chebyshev.psi x / x - 1 ≤
      (Real.exp L - 1) + Real.exp L * (136 * Real.exp (-Real.log y) +
        Real.exp (-(3 / 2 : ℝ) * Real.log y) * 1823 + 2 * ((zSum : ℝ) / 10 ^ 9)) := by
    have hpsi_div := div_le_div_of_nonneg_right hpsi hx_pos.le
    have hy_div_x : y / x = Real.exp L := by simp only [y]; field_simp [hx_pos.ne']
    have hleft_x : ExplicitPrimeAbundancy.hannLeftLineBound L y / x =
        Real.exp L * (ExplicitPrimeAbundancy.hannLeftLineBound L y / y) := by
      simp only [y]; field_simp [hx_pos.ne', (Real.exp_pos L).ne']
    have h136_x : 136 / x = Real.exp L * (136 / y) := by
      simp only [y]; field_simp [hx_pos.ne', (Real.exp_pos L).ne']
    have hB_x : 2 * (y * ((zSum : ℝ) / 10 ^ 9)) / x =
        Real.exp L * (2 * ((zSum : ℝ) / 10 ^ 9)) := by
      simp only [y]; field_simp [hx_pos.ne', (Real.exp_pos L).ne']
    have hm1 := mul_le_mul_of_nonneg_left hleft (Real.exp_pos L).le
    have hm2 := mul_le_mul_of_nonneg_left h136 (Real.exp_pos L).le
    have heq : (y + 136 + ExplicitPrimeAbundancy.hannLeftLineBound L y +
        2 * (y * ((zSum : ℝ) / 10 ^ 9))) / x - 1 =
        (y / x - 1) + (136 / x + ExplicitPrimeAbundancy.hannLeftLineBound L y / x +
          2 * (y * ((zSum : ℝ) / 10 ^ 9)) / x) := by ring
    linarith
  set expL := 10 ^ 8 + 10 ^ 4 * lN + lN ^ 2
  set inner := 136 * eOne + 1823 * e32 + 2 * zSum
  set tot := expL * inner + (10 ^ 4 * lN + lN ^ 2) * 10 ^ 9
  have hexpL_e8 : Real.exp L ≤ (expL : ℝ) / 10 ^ 8 := by
    rw [show (expL : ℝ) / 10 ^ 8 = 1 + L + L ^ 2 by simp only [expL, hL_eq]; push_cast; ring]
    exact hexpL_bd
  have hexpL_sub : Real.exp L - 1 ≤ (((10 ^ 4 * lN + lN ^ 2 : ℕ) : ℝ)) / 10 ^ 8 := by
    rw [show (((10 ^ 4 * lN + lN ^ 2 : ℕ) : ℝ)) / 10 ^ 8 = L + L ^ 2 by
      rw [hL_eq]; push_cast; ring]
    linarith
  have hinner_le : 136 * Real.exp (-Real.log y) + Real.exp (-(3 / 2 : ℝ) * Real.log y) * 1823 +
      2 * ((zSum : ℝ) / 10 ^ 9) ≤ (inner : ℝ) / 10 ^ 9 := by
    rw [show (inner : ℝ) / 10 ^ 9 =
      136 * ((eOne : ℝ) / 10 ^ 9) + 1823 * ((e32 : ℝ) / 10 ^ 9) + 2 * ((zSum : ℝ) / 10 ^ 9) by
      simp only [inner]; push_cast; ring]
    linarith
  have hprod := mul_le_mul hexpL_e8 hinner_le (by positivity) (by positivity)
  have htot_eq : ((expL : ℝ) / 10 ^ 8) * ((inner : ℝ) / 10 ^ 9) +
      (((10 ^ 4 * lN + lN ^ 2 : ℕ) : ℝ)) / 10 ^ 8 = (tot : ℝ) / 10 ^ 17 := by
    simp only [tot]; push_cast; ring
  have hpsi_tot : Chebyshev.psi x / x - 1 ≤ (tot : ℝ) / 10 ^ 17 := by linarith
  have htotR : ((uHiN : ℝ) * (tot : ℝ)) ≤ 2 * 10 ^ 19 := by exact_mod_cast htot
  have hbound2 : Real.log x * (Chebyshev.psi x / x - 1) ≤ 2 := by
    calc Real.log x * (Chebyshev.psi x / x - 1)
        ≤ Real.log x * ((tot : ℝ) / 10 ^ 17) := mul_le_mul_of_nonneg_left hpsi_tot hu_pos.le
      _ ≤ ((uHiN : ℝ) / 100) * ((tot : ℝ) / 10 ^ 17) :=
          mul_le_mul_of_nonneg_right huHi (by positivity)
      _ = ((uHiN : ℝ) * (tot : ℝ)) / 10 ^ 19 := by ring
      _ ≤ (2 * 10 ^ 19 : ℝ) / 10 ^ 19 := div_le_div_of_nonneg_right htotR (by positivity)
      _ = 2 := by norm_num
  exact (le_div_iff₀ hu_pos).mpr (by linarith)

private def checkUpperInterval (uLoN uHiN lN : ℕ) : Bool :=
  decide (1352 ≤ uLoN) && decide (uLoN < uHiN) && decide (8 ≤ lN) && decide (lN ≤ 50) &&
  let eHalf := expNegNat (min (uLoN / 200) 18)
  let eOne := expNegNat (min (uLoN / 100) 22)
  let e32 := expNegNat (min (3 * uLoN / 200) 22)
  let eB1 := expNegNat (min (93 * uLoN / 1000000) 15)
  let eB2 := expNegNat (min (74 * uLoN / 1000000) 15)
  let b1 := (79 * 9019 ^ 2 * 57 * 10 ^ 7) / (lN * ((lN * 9019) ^ 2 - 62832 ^ 2)) + 1
  let b2 := (79 * 65536 ^ 2 * 19 * 10 ^ 5) / (lN * ((lN * 65536) ^ 2 - 62832 ^ 2)) + 1
  let bT := (79 * 1048576 ^ 2 * 57 * 10) / (lN * ((lN * 1048576) ^ 2 - 62832 ^ 2)) + 1
  let zSum := (93 * eHalf / 10 + 1) + (b1 * eB1 / 10 ^ 9 + 1) + (b2 * eB2 / 10 ^ 9 + 1) + bT
  let expL := 10 ^ 8 + 10 ^ 4 * lN + lN ^ 2
  let inner := 136 * eOne + 1823 * e32 + 2 * zSum
  let tot := expL * inner + (10 ^ 4 * lN + lN ^ 2) * 10 ^ 9
  decide (uHiN * tot ≤ 2 * 10 ^ 19)

private lemma checkUpperInterval_sound {uLoN uHiN lN : ℕ} {x : ℝ}
    (hchk : checkUpperInterval uLoN uHiN lN = true) (hx : 750000 ≤ x)
    (huLo : (uLoN : ℝ) / 100 ≤ Real.log x) (huHi : Real.log x ≤ (uHiN : ℝ) / 100) :
    Chebyshev.psi x / x - 1 ≤ 2 / Real.log x := by
  simp only [checkUpperInterval, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨hu1352, _⟩, hl8⟩, hl50⟩, htot_le⟩ := hchk
  set L : ℝ := (lN : ℝ) / 10 ^ 4
  have hu_pos : 0 < Real.log x := by
    have : (1352 : ℝ) ≤ uLoN := by exact_mod_cast hu1352
    linarith
  have hx1 : 1 < x := by linarith
  have hx_pos : 0 < x := by linarith
  have hL_pos : 0 < L := by simp only [L]; positivity
  have hL_ge : (8 / 10 ^ 4 : ℝ) ≤ L := by
    simp only [L]; exact div_le_div_of_nonneg_right (by exact_mod_cast hl8) (by norm_num)
  have hL1 : L ≤ 1 := by
    have : (lN : ℝ) ≤ 50 := by exact_mod_cast hl50
    simp only [L]; linarith
  set y : ℝ := x * Real.exp L
  have hy_pos : 0 < y := mul_pos hx_pos (Real.exp_pos L)
  have hy1 : 1 ≤ y := one_le_mul_of_one_le_of_one_le hx1.le (Real.one_le_exp hL_pos.le)
  have hlogy_ge : (uLoN : ℝ) / 100 ≤ Real.log y := by
    simp only [y]; rw [Real.log_mul hx_pos.ne' (Real.exp_pos L).ne', Real.log_exp]; linarith
  have heHalf : Real.exp (-Real.log y / 2) ≤ (expNegNat (min (uLoN / 200) 18) : ℝ) / 10 ^ 9 := by
    rw [show (-Real.log y / 2 : ℝ) = -(((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) * Real.log y) by
      push_cast; ring]
    simpa only [one_mul] using
      exp_neg_mul_cap_le (num := 1) (den := 2) (cap := 18) (by decide) hlogy_ge
  have heOne : Real.exp (-Real.log y) ≤
      (expNegNat (min (uLoN / 100) 22) : ℝ) / 10 ^ 9 := by
    simpa only [Nat.cast_one, div_one, one_mul, show 100 * 1 = 100 by rfl] using
      exp_neg_mul_cap_le (num := 1) (den := 1) (cap := 22) (by decide) hlogy_ge
  have he32 : Real.exp (-(3 / 2 : ℝ) * Real.log y) ≤
      (expNegNat (min (3 * uLoN / 200) 22) : ℝ) / 10 ^ 9 := by
    simpa only [neg_mul, Nat.cast_ofNat, show 100 * 2 = 200 by rfl] using
      exp_neg_mul_cap_le (num := 3) (den := 2) (cap := 22) (by decide) hlogy_ge
  have heB1 : Real.exp (-(93 / 10000 : ℝ) * Real.log y) ≤
      (expNegNat (min (93 * uLoN / 1000000) 15) : ℝ) / 10 ^ 9 := by
    simpa only [neg_mul, Nat.cast_ofNat, show 100 * 10000 = 1000000 by rfl] using
      exp_neg_mul_cap_le (num := 93) (den := 10000) (cap := 15) (by decide) hlogy_ge
  have heB2 : Real.exp (-(74 / 10000 : ℝ) * Real.log y) ≤
      (expNegNat (min (74 * uLoN / 1000000) 15) : ℝ) / 10 ^ 9 := by
    simpa only [neg_mul, Nat.cast_ofNat, show 100 * 10000 = 1000000 by rfl] using
      exp_neg_mul_cap_le (num := 74) (den := 10000) (cap := 15) (by decide) hlogy_ge
  set eHalf := expNegNat (min (uLoN / 200) 18); set eOne := expNegNat (min (uLoN / 100) 22)
  set e32 := expNegNat (min (3 * uLoN / 200) 22)
  set eB1 := expNegNat (min (93 * uLoN / 1000000) 15)
  set eB2 := expNegNat (min (74 * uLoN / 1000000) 15)
  set b1 := (79 * 9019 ^ 2 * 57 * 10 ^ 7) / (lN * ((lN * 9019) ^ 2 - 62832 ^ 2)) + 1
  set b2 := (79 * 65536 ^ 2 * 19 * 10 ^ 5) / (lN * ((lN * 65536) ^ 2 - 62832 ^ 2)) + 1
  set bT := (79 * 1048576 ^ 2 * 57 * 10) / (lN * ((lN * 1048576) ^ 2 - 62832 ^ 2)) + 1
  set zSum := (93 * eHalf / 10 + 1) + (b1 * eB1 / 10 ^ 9 + 1) + (b2 * eB2 / 10 ^ 9 + 1) + bT
  have hB : ∀ T : ℝ, 1 ≤ T →
      ExplicitPrimeAbundancy.zetaZeroSum L y T ≤ y * ((zSum : ℝ) / 10 ^ 9) := fun T _ ↦ by
    have hsplit : ExplicitPrimeAbundancy.zetaZeroSum L y T ≤
        ExplicitPrimeAbundancy.zetaZeroBandSum L y 13 9019 +
        ExplicitPrimeAbundancy.zetaZeroBandSum L y 9019 65536 +
        ExplicitPrimeAbundancy.zetaZeroBandSum L y 65536 1048576 +
        ExplicitPrimeAbundancy.zetaZeroBandSum L y 1048576 (max 1048576 T) := by
      have h1 := ExplicitPrimeAbundancy.zetaZeroSum_le_bandSum (L := L) hy_pos
        (le_max_right 1048576 T) (by norm_num)
      rw [ExplicitPrimeAbundancy.zetaZeroBandSum_add (by norm_num)
          (by norm_num : (13 : ℝ) ≤ 1048576) (le_max_left _ _),
        ExplicitPrimeAbundancy.zetaZeroBandSum_add (by norm_num)
          (by norm_num : (13 : ℝ) ≤ 65536) (by norm_num),
        ExplicitPrimeAbundancy.zetaZeroBandSum_add (by norm_num)
          (by norm_num : (13 : ℝ) ≤ 9019) (by norm_num)] at h1
      exact h1
    have hRH := upper_rh_band_le hL_pos hy_pos heHalf
    have hB1 := upper_stechkin_band_le (lN := lN) (by omega) hy1 9019 57 14 (10 ^ 7) rfl
      (by norm_num) (by nlinarith) band_exp_coeff_9019 (by norm_num) s4_band_9019_65536 heB1
    have hB2 := upper_stechkin_band_le (lN := lN) (by omega) hy1 65536 19 16 (10 ^ 5) rfl
      (by norm_num) (by nlinarith) band_exp_coeff_65536 (by norm_num) s4_band_65536_1048576 heB2
    have hTail := upper_tail_band_le hl8 hy1 (le_max_left 1048576 T)
    change ExplicitPrimeAbundancy.zetaZeroBandSum L y 9019 65536 ≤
      y * (((b1 * eB1 / 10 ^ 9 + 1 : ℕ) : ℝ) / 10 ^ 9) at hB1
    change ExplicitPrimeAbundancy.zetaZeroBandSum L y 65536 1048576 ≤
      y * (((b2 * eB2 / 10 ^ 9 + 1 : ℕ) : ℝ) / 10 ^ 9) at hB2
    change ExplicitPrimeAbundancy.zetaZeroBandSum L y 1048576 (max 1048576 T) ≤
      y * ((bT : ℝ) / 10 ^ 9) at hTail
    have hsum_eq : y * (((93 * eHalf / 10 + 1 : ℕ) : ℝ) / 10 ^ 9) +
        y * (((b1 * eB1 / 10 ^ 9 + 1 : ℕ) : ℝ) / 10 ^ 9) +
        y * (((b2 * eB2 / 10 ^ 9 + 1 : ℕ) : ℝ) / 10 ^ 9) +
        y * ((bT : ℝ) / 10 ^ 9) = y * ((zSum : ℝ) / 10 ^ 9) := by
      simp only [zSum, Nat.cast_add]; ring
    linarith
  exact upper_interval_alg hx_pos hL_pos hL1 rfl hu_pos huHi
    (hann_psi_upper_bound hL_pos hL1 hx1.le hB)
    (hann_leftLineBound_div_le hL_ge hL1 hy_pos) heOne he32 htot_le

private lemma chk_up_0 : checkUpperInterval 1352 3400 40 = true := by decide

private lemma chk_up_1 : checkUpperInterval 3400 8500 40 = true := by decide

private lemma chk_up_2 : checkUpperInterval 8500 34000 34 = true := by decide

private lemma chk_up_3 : checkUpperInterval 34000 68000 18 = true := by decide

private lemma chk_up_4 : checkUpperInterval 68000 130000 11 = true := by decide

private lemma chk_up_5 : checkUpperInterval 130000 200000 8 = true := by decide

private lemma psi_upper_regime1 {x : ℝ} (hx : 750000 ≤ x) (hu : Real.log x ≤ 2000) :
    Chebyshev.psi x / x - 1 ≤ 2 / Real.log x := by
  have huLo : ((1352 : ℕ) : ℝ) / 100 ≤ Real.log x := by
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 750000) hx
    push_cast; linarith [ExplicitPrimeAbundancy.log_750000_gt, hlog]
  rcases le_or_gt (Real.log x) 34 with h1 | h1
  · exact checkUpperInterval_sound chk_up_0 hx huLo (by norm_num; exact h1)
  · rcases le_or_gt (Real.log x) 85 with h2 | h2
    · exact checkUpperInterval_sound chk_up_1 hx (by norm_num; exact h1.le) (by norm_num; exact h2)
    · rcases le_or_gt (Real.log x) 340 with h3 | h3
      · exact checkUpperInterval_sound chk_up_2 hx (by norm_num; exact h2.le)
          (by norm_num; exact h3)
      · rcases le_or_gt (Real.log x) 680 with h4 | h4
        · exact checkUpperInterval_sound chk_up_3 hx (by norm_num; exact h3.le)
            (by norm_num; exact h4)
        · rcases le_or_gt (Real.log x) 1300 with h5 | h5
          · exact checkUpperInterval_sound chk_up_4 hx (by norm_num; exact h4.le)
              (by norm_num; exact h5)
          · exact checkUpperInterval_sound chk_up_5 hx (by norm_num; exact h5.le)
              (by norm_num; exact hu)

/-! ### 3. Explicit Chebyshev `ψ` Upper Bound on `2000 ≤ log x` via `PsiMasterBound` -/

private lemma pow_four_le_exp_mul {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ 4 ≤ Real.exp ((17 / 2 : ℝ) * t) := by
  have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 17 / 2) ht) 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
  norm_num at hsum; nlinarith [sq_nonneg t, pow_nonneg ht 3, pow_nonneg ht 4]

private lemma pow_five_le_exp_mul {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ 5 ≤ Real.exp ((21 / 2 : ℝ) * t) := by
  have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 21 / 2) ht) 6
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
  norm_num at hsum; nlinarith [sq_nonneg t, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg ht 5]

private lemma regime2_term3b_le {L r η : ℝ} (hr1 : 1 ≤ r)
    (hL_eq : L = 2000 * r ^ 4) (hη0 : 0 < η) (hη1 : η ≤ 1 / 50)
    (hker : ((2 + 2 * η) / η) ^ 3 ≤ 9 * Real.exp ((51 / 2 : ℝ) * r)) :
    let T1 : ℝ := Real.exp (12 * r)
    L * (((1 / (3 * Real.pi * T1 ^ 3)) *
      (Real.log (T1 / (2 * Real.pi * Real.exp 1)) + 4 / 3) +
      (20 * Real.log T1 + 92) / T1 ^ 4) * ((2 + 2 * η) / η) ^ 3) ≤ 70 / 100 := by
  intro T1
  set t : ℝ := r - 1
  have hr_pos : 0 < r := by linarith
  have hlogT1 : Real.log T1 = 12 * r := Real.log_exp (12 * r)
  have h12_ge := pow_le_exp_nat (by norm_num) 12
    (by linarith [Real.exp_one_gt_d9] : (2718 / 1000 : ℝ) ≤ Real.exp 1)
  norm_num at h12_ge
  have hexp12_ge : (160000 : ℝ) ≤ T1 :=
    (by linarith : (160000 : ℝ) ≤ Real.exp 12).trans (Real.exp_le_exp.mpr (by linarith))
  have hlog2pe : (4 / 3 : ℝ) ≤ Real.log (2 * Real.pi * Real.exp 1) := by
    rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    linarith [ExplicitPrimeAbundancy.log_two_pi_gt]
  have hlog_div_le : Real.log (T1 / (2 * Real.pi * Real.exp 1)) + 4 / 3 ≤ 12 * r := by
    rw [Real.log_div (by linarith) (by positivity), hlogT1]; linarith
  have hlog_div_nn : 0 ≤ Real.log (T1 / (2 * Real.pi * Real.exp 1)) + 4 / 3 := by
    have hlt : 2 * Real.pi * Real.exp 1 < 18 := by
      nlinarith [Real.pi_lt_d2, Real.exp_one_lt_d9, Real.pi_pos, Real.exp_pos 1]
    linarith [Real.log_nonneg ((one_le_div (by positivity)).mpr
      (by linarith : 2 * Real.pi * Real.exp 1 ≤ T1))]
  have hpi3 : (9 : ℝ) ≤ 3 * Real.pi := by linarith [Real.pi_gt_three]
  have hp1 : (1 / (3 * Real.pi * T1 ^ 3)) *
      (Real.log (T1 / (2 * Real.pi * Real.exp 1)) + 4 / 3) ≤ (4 / 3 : ℝ) * r / T1 ^ 3 := by
    calc (1 / (3 * Real.pi * T1 ^ 3)) * (Real.log (T1 / (2 * Real.pi * Real.exp 1)) + 4 / 3)
        ≤ (1 / (9 * T1 ^ 3)) * (12 * r) :=
          mul_le_mul (div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr))
            hlog_div_le hlog_div_nn (by positivity)
      _ = (4 / 3 : ℝ) * r / T1 ^ 3 := by ring
  have hp2 : (20 * Real.log T1 + 92) / T1 ^ 4 ≤ (1 / 100 : ℝ) * r / T1 ^ 3 := by
    rw [hlogT1, show T1 ^ 4 = T1 * T1 ^ 3 by ring, div_mul_eq_div_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have htail_le : (1 / (3 * Real.pi * T1 ^ 3)) *
      (Real.log (T1 / (2 * Real.pi * Real.exp 1)) + 4 / 3) +
      (20 * Real.log T1 + 92) / T1 ^ 4 ≤ (135 / 100 : ℝ) * r * Real.exp (-36 * r) := by
    have hT3 : (T1 ^ 3)⁻¹ = Real.exp (-36 * r) := by
      simp only [T1, ← Real.exp_natCast_mul, ← Real.exp_neg]; congr 1; ring
    have hsum : (4 / 3 : ℝ) * r / T1 ^ 3 + (1 / 100 : ℝ) * r / T1 ^ 3 ≤
        (135 / 100 : ℝ) * r * Real.exp (-36 * r) := by
      rw [← hT3, show (4 / 3 : ℝ) * r / T1 ^ 3 + (1 / 100 : ℝ) * r / T1 ^ 3 =
        (4 / 3 + 1 / 100) * (r * (T1 ^ 3)⁻¹) by ring, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith
  have hr5_exp : r ^ 5 ≤ Real.exp ((21 / 2 : ℝ) * t) := by
    rw [show r = 1 + t by simp only [t]; ring]; exact pow_five_le_exp_mul (by linarith)
  have hcomb_exp : r ^ 5 * (Real.exp (-36 * r) * Real.exp ((51 / 2 : ℝ) * r)) ≤
      Real.exp (-(21 / 2 : ℝ)) := by
    have heq : Real.exp (-36 * r) * Real.exp ((51 / 2 : ℝ) * r) =
        Real.exp (-(21 / 2 : ℝ)) * Real.exp (-((21 / 2 : ℝ) * t)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; simp only [t]; ring
    rw [heq, ← mul_assoc, mul_comm (r ^ 5) (Real.exp (-(21 / 2 : ℝ))), mul_assoc]
    have hle1 : r ^ 5 * Real.exp (-((21 / 2 : ℝ) * t)) ≤ 1 := by
      calc r ^ 5 * Real.exp (-((21 / 2 : ℝ) * t))
          ≤ Real.exp ((21 / 2 : ℝ) * t) * Real.exp (-((21 / 2 : ℝ) * t)) :=
            mul_le_mul_of_nonneg_right hr5_exp (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hle1 (Real.exp_pos _).le
  have h10 := pow_le_exp_nat (by norm_num) 10
    (by linarith [Real.exp_one_gt_d9] : (271828 / 100000 : ℝ) ≤ Real.exp 1)
  norm_num at h10
  have hexp105_ge : (35792 : ℝ) ≤ Real.exp (21 / 2 : ℝ) := by
    rw [show (21 / 2 : ℝ) = 10 + 1 / 2 by norm_num, Real.exp_add]; nlinarith [exp_half_ge]
  have hinv105 : Real.exp (-(21 / 2 : ℝ)) ≤ 1 / 35792 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hexp105_ge
  rw [hL_eq]
  calc (2000 * r ^ 4) * (((1 / (3 * Real.pi * T1 ^ 3)) *
          (Real.log (T1 / (2 * Real.pi * Real.exp 1)) + 4 / 3) +
          (20 * Real.log T1 + 92) / T1 ^ 4) * ((2 + 2 * η) / η) ^ 3)
      ≤ (2000 * r ^ 4) * (((135 / 100 : ℝ) * r * Real.exp (-36 * r)) *
          (9 * Real.exp ((51 / 2 : ℝ) * r))) := by gcongr
    _ = 2000 * 9 * (135 / 100) *
          (r ^ 5 * (Real.exp (-36 * r) * Real.exp ((51 / 2 : ℝ) * r))) := by ring
    _ ≤ 2000 * 9 * (135 / 100) * (1 / 35792) := by gcongr; exact hcomb_exp.trans hinv105
    _ ≤ 70 / 100 := by norm_num

private lemma regime2_term4_le {L r : ℝ} (hL2000 : 2000 ≤ L) (hr1 : 1 ≤ r)
    (hL_eq : L = 2000 * r ^ 4) :
    let η : ℝ := Real.exp (-(17 / 2 : ℝ) * r)
    L * (12 * Real.exp (-L) + 30 * (Real.log (2 / η) + 2) ^ 2 * Real.exp (-2 * L)) ≤ 4 / 100 := by
  intro η
  have hL_pos : 0 < L := by linarith
  have hη0 : 0 < η := Real.exp_pos _
  have h1 : L * (12 * Real.exp (-L)) ≤ 72 / L ^ 2 := by
    have hexp : L ^ 3 / 6 ≤ Real.exp L := by
      have := Real.pow_div_factorial_le_exp L hL_pos.le 3; simpa [Nat.factorial] using this
    have hinv : Real.exp (-L) ≤ 6 / L ^ 3 := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]; linarith
    calc L * (12 * Real.exp (-L)) ≤ L * (12 * (6 / L ^ 3)) := by gcongr
      _ = 72 / L ^ 2 := by field_simp [hL_pos.ne']; norm_num
  have hlog_nn : 0 ≤ Real.log (2 / η) + 2 := by
    have hle1 : η ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith [Real.log_nonneg ((le_div_iff₀ hη0).mpr (by linarith : 1 * η ≤ 2))]
  have hlog_le : Real.log (2 / η) + 2 ≤ L := by
    rw [Real.log_div (by norm_num) hη0.ne', show η = Real.exp (-(17 / 2 : ℝ) * r) from rfl,
      Real.log_exp]
    have hlog2 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
    have hr_le : r ≤ r ^ 4 := by simpa using pow_le_pow_right₀ hr1 (by norm_num : 1 ≤ 4)
    rw [hL_eq]; nlinarith
  have h2 : L * (30 * (Real.log (2 / η) + 2) ^ 2 * Real.exp (-2 * L)) ≤ 60 / L := by
    have hexp2 : (2 * L) ^ 4 / 24 ≤ Real.exp (2 * L) := by
      have := Real.pow_div_factorial_le_exp (2 * L) (by linarith) 4
      simpa [Nat.factorial] using this
    have hinv2 : Real.exp (-2 * L) ≤ 2 / L ^ 4 := by
      rw [show -2 * L = -(2 * L) by ring, Real.exp_neg, inv_eq_one_div,
        div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      have hid : 2 * ((2 * L) ^ 4 / 24) = (4 / 3) * L ^ 4 := by ring
      linarith [pow_nonneg hL_pos.le 4]
    calc L * (30 * (Real.log (2 / η) + 2) ^ 2 * Real.exp (-2 * L))
        ≤ L * (30 * L ^ 2 * (2 / L ^ 4)) := by gcongr
      _ = 60 / L := by field_simp [hL_pos.ne']; norm_num
  have hb1 : 72 / L ^ 2 ≤ 72 / 2000 ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) hL2000 2)
  have hb2 : 60 / L ≤ 60 / 2000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL2000
  linarith [h1, h2, hb1, hb2, show L * (12 * Real.exp (-L) +
    30 * (Real.log (2 / η) + 2) ^ 2 * Real.exp (-2 * L)) =
    L * (12 * Real.exp (-L)) + L * (30 * (Real.log (2 / η) + 2) ^ 2 * Real.exp (-2 * L)) by ring]

private lemma psi_upper_regime2 {x : ℝ} (hx : 750000 ≤ x) (hu : 2000 ≤ Real.log x) :
    Chebyshev.psi x / x - 1 ≤ 2 / Real.log x := by
  set L : ℝ := Real.log x
  have hx_pos : 0 < x := by linarith
  have hL_pos : 0 < L := by linarith
  have hx_e10 : Real.exp 10 ≤ x := (Real.le_log_iff_exp_le hx_pos).mp (by linarith)
  set r : ℝ := (L / 2000) ^ (1 / 4 : ℝ)
  have hr_ge1 : 1 ≤ r := Real.one_le_rpow ((one_le_div (by norm_num)).mpr hu) (by norm_num)
  have hr_pos : 0 < r := by linarith
  have hr4 : r ^ 4 = L / 2000 := by
    simp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hL_eq : L = 2000 * r ^ 4 := by linarith [hr4]
  set t : ℝ := r - 1
  set η : ℝ := Real.exp (-(17 / 2 : ℝ) * r)
  set T1 : ℝ := Real.exp (12 * r)
  have hη0 : 0 < η := Real.exp_pos _
  have h8 := pow_le_exp_nat (by norm_num) 8
    (by linarith [Real.exp_one_gt_d9] : (2718 / 1000 : ℝ) ≤ Real.exp 1)
  norm_num at h8
  have hexp85_ge : (4839 : ℝ) ≤ Real.exp (17 / 2 : ℝ) := by
    rw [show (17 / 2 : ℝ) = 8 + 1 / 2 by norm_num, Real.exp_add]; nlinarith [exp_half_ge]
  have hη1 : η ≤ 1 / 50 := by
    calc η ≤ Real.exp (-(17 / 2 : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
      _ = (Real.exp (17 / 2 : ℝ))⁻¹ := Real.exp_neg _
      _ ≤ (4839 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp85_ge
      _ ≤ 1 / 50 := by norm_num
  have h7 := pow_le_exp_nat (by norm_num) 7
    (by linarith [Real.exp_one_gt_d9] : (2718 / 1000 : ℝ) ≤ Real.exp 1)
  norm_num at h7
  have hT1_gt : 671 < T1 := lt_of_lt_of_le (by linarith) (Real.exp_le_exp.mpr (by linarith))
  have hmaster := Complex.psi_div_x_sub_one_le hx_e10 hη0 hη1 hT1_gt
  dsimp only at hmaster
  have hr4_exp : r ^ 4 ≤ Real.exp ((17 / 2 : ℝ) * t) := by
    rw [show r = 1 + t by simp only [t]; ring]; exact pow_four_le_exp_mul (by linarith)
  have hT1 : L * ((3 / 2) * η + (3 / 2) * η ^ 2) ≤ 83 / 100 := by
    have hη_sq : (3 / 2 : ℝ) * η + (3 / 2) * η ^ 2 ≤ 2 * η := by
      nlinarith [sq_nonneg η, hη0, hη1]
    have hmul : L * ((3 / 2) * η + (3 / 2) * η ^ 2) ≤ 4000 * (r ^ 4 * η) := by
      rw [hL_eq]
      calc (2000 * r ^ 4) * ((3 / 2) * η + (3 / 2) * η ^ 2)
          ≤ (2000 * r ^ 4) * (2 * η) := mul_le_mul_of_nonneg_left hη_sq (by positivity)
        _ = 4000 * (r ^ 4 * η) := by ring
    have hr_η : r ^ 4 * η ≤ Real.exp (-(17 / 2 : ℝ)) := by
      have hexp_split : Real.exp ((17 / 2 : ℝ) * t) * η = Real.exp (-(17 / 2 : ℝ)) := by
        simp only [η, ← Real.exp_add, t]; congr 1; ring
      calc r ^ 4 * η ≤ Real.exp ((17 / 2 : ℝ) * t) * η :=
            mul_le_mul_of_nonneg_right hr4_exp hη0.le
        _ = Real.exp (-(17 / 2 : ℝ)) := hexp_split
    have hinv : Real.exp (-(17 / 2 : ℝ)) ≤ 1 / 4839 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hexp85_ge
    linarith
  have hT2 : L * ((7 / 2) * (1 + 2 * η) * Real.exp (-L / 2)) ≤ 1 / 1000 := by
    have hexp : (L / 2) ^ 3 / 6 ≤ Real.exp (L / 2) := by
      have := Real.pow_div_factorial_le_exp (L / 2) (by linarith) 3
      simpa [Nat.factorial] using this
    have hinv : Real.exp (-L / 2) ≤ 48 / L ^ 3 := by
      rw [show -L / 2 = -(L / 2) by ring, Real.exp_neg, inv_eq_one_div,
        div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      have h48 : L ^ 3 ≤ 48 * ((L / 2) ^ 3 / 6) := by ring_nf; linarith
      linarith
    calc L * ((7 / 2) * (1 + 2 * η) * Real.exp (-L / 2))
        ≤ L * (4 * (48 / L ^ 3)) := mul_le_mul_of_nonneg_left
            (mul_le_mul (by linarith) hinv (Real.exp_pos _).le (by norm_num)) hL_pos.le
      _ = 192 / L ^ 2 := by field_simp [hL_pos.ne']; norm_num
      _ ≤ 192 / 2000 ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
          (pow_le_pow_left₀ (by norm_num) hu 2)
      _ ≤ 1 / 1000 := by norm_num
  have hker : ((2 + 2 * η) / η) ^ 3 ≤ 9 * Real.exp ((51 / 2 : ℝ) * r) := by
    have hnum : (2 + 2 * η) ^ 3 ≤ 9 := by nlinarith [sq_nonneg η, hη0, hη1]
    have hinv : (η⁻¹) ^ 3 = Real.exp ((51 / 2 : ℝ) * r) := by
      simp only [η, ← Real.exp_neg, ← Real.exp_natCast_mul]; congr 1; ring
    rw [div_pow, div_eq_mul_inv, ← inv_pow, hinv]
    exact mul_le_mul_of_nonneg_right hnum (Real.exp_pos _).le
  have hlogT1 : Real.log T1 = 12 * r := Real.log_exp (12 * r)
  have hT3a : L * ((235 / 10 ^ 11) * Real.exp (-L / ((97 / 10) * Real.log T1)) *
      ((2 + 2 * η) / η) ^ 3) ≤ 35 / 100 := by
    rw [hlogT1]
    have hexp_arg : -L / ((97 / 10) * (12 * r)) + (51 / 2 : ℝ) * r ≤
        9 - (17 / 2 : ℝ) * t := by
      have hdiv_ge : (1718 / 100 : ℝ) * r ^ 3 ≤ L / ((97 / 10) * (12 * r)) := by
        rw [hL_eq, le_div_iff₀ (by positivity)]
        nlinarith [pow_nonneg hr_pos.le 4]
      have hr3_ge : 1 + 3 * t ≤ r ^ 3 := by
        have hid : r ^ 3 - 1 - 3 * t = t ^ 2 * (t + 3) := by simp only [t]; ring
        have : 0 ≤ t ^ 2 * (t + 3) := by positivity
        linarith
      have hr_t : r = 1 + t := by simp only [t]; ring
      rw [neg_div]
      linarith
    have hr_exp : r ^ 4 * (Real.exp (-L / ((97 / 10) * (12 * r))) *
        Real.exp ((51 / 2 : ℝ) * r)) ≤ Real.exp 9 := by
      rw [← Real.exp_add]
      calc r ^ 4 * Real.exp (-L / ((97 / 10) * (12 * r)) + (51 / 2 : ℝ) * r)
          ≤ Real.exp ((17 / 2 : ℝ) * t) * Real.exp (9 - (17 / 2 : ℝ) * t) :=
            mul_le_mul hr4_exp (Real.exp_le_exp.mpr hexp_arg) (Real.exp_pos _).le (by positivity)
        _ = Real.exp 9 := by rw [← Real.exp_add]; congr 1; ring
    have hexp9_le := exp_nat_le_pow 9
      (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 27183 / 10000)
    norm_num at hexp9_le
    calc L * ((235 / 10 ^ 11) * Real.exp (-L / ((97 / 10) * (12 * r))) *
            ((2 + 2 * η) / η) ^ 3)
        ≤ L * ((235 / 10 ^ 11) * Real.exp (-L / ((97 / 10) * (12 * r))) *
            (9 * Real.exp ((51 / 2 : ℝ) * r))) := by gcongr
      _ = 2000 * (235 / 10 ^ 11) * 9 * (r ^ 4 * (Real.exp (-L / ((97 / 10) * (12 * r))) *
            Real.exp ((51 / 2 : ℝ) * r))) := by nth_rw 1 [hL_eq]; ring
      _ ≤ 2000 * (235 / 10 ^ 11) * 9 * 8110 := by gcongr; exact hr_exp.trans (by linarith)
      _ ≤ 35 / 100 := by norm_num
  have hT3b := regime2_term3b_le hr_ge1 hL_eq hη0 hη1 hker
  have hT4 := regime2_term4_le hu hr_ge1 hL_eq
  have hmulL : L * (Chebyshev.psi x / x - 1) ≤ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hmaster hL_pos.le
    have hexpand : L * ((3 / 2) * η + (3 / 2) * η ^ 2 +
        (7 / 2) * (1 + 2 * η) * Real.exp (-L / 2) +
        ((235 / 10 ^ 11) * Real.exp (-L / ((97 / 10) * Real.log T1)) +
          ((1 / (3 * Real.pi * T1 ^ 3)) *
            (Real.log (T1 / (2 * Real.pi * Real.exp 1)) + 4 / 3) +
            (20 * Real.log T1 + 92) / T1 ^ 4)) * ((2 + 2 * η) / η) ^ 3 +
        12 * Real.exp (-L) + 30 * (Real.log (2 / η) + 2) ^ 2 * Real.exp (-2 * L)) =
      L * ((3 / 2) * η + (3 / 2) * η ^ 2) + L * ((7 / 2) * (1 + 2 * η) * Real.exp (-L / 2)) +
      L * ((235 / 10 ^ 11) * Real.exp (-L / ((97 / 10) * Real.log T1)) * ((2 + 2 * η) / η) ^ 3) +
      L * (((1 / (3 * Real.pi * T1 ^ 3)) * (Real.log (T1 / (2 * Real.pi * Real.exp 1)) + 4 / 3) +
        (20 * Real.log T1 + 92) / T1 ^ 4) * ((2 + 2 * η) / η) ^ 3) +
      L * (12 * Real.exp (-L) + 30 * (Real.log (2 / η) + 2) ^ 2 * Real.exp (-2 * L)) := by ring
    linarith [h1, hexpand, hT1, hT2, hT3a, hT3b, hT4]
  exact (le_div_iff₀ hL_pos).mpr (by linarith)

private lemma theta_le_mul_one_add_two_div_log {x : ℝ} (hx : 750000 ≤ x) :
    Chebyshev.theta x ≤ x * (1 + 2 / Real.log x) := by
  have hx_pos : 0 < x := by linarith
  have hpsi_div : Chebyshev.psi x / x - 1 ≤ 2 / Real.log x := by
    rcases le_or_gt (Real.log x) 2000 with hle | hgt
    · exact psi_upper_regime1 hx hle
    · exact psi_upper_regime2 hx hgt.le
  have hpsi := (div_le_iff₀ hx_pos).mp (show Chebyshev.psi x / x ≤ 1 + 2 / Real.log x by linarith)
  rw [mul_comm] at hpsi
  exact (Chebyshev.theta_le_psi x).trans hpsi

/-! ### 4. Abel Summation for `N ≥ 10^7` -/

private lemma integral_one_div_log_sq_add_two_cubed_le {a b : ℝ} (ha : 750000 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, (1 / Real.log t ^ 2 + 2 / Real.log t ^ 3) ≤
      (b / Real.log b ^ 2 + 6 * b / Real.log b ^ 3) -
      (a / Real.log a ^ 2 + 6 * a / Real.log a ^ 3) := by
  let F : ℝ → ℝ := fun t ↦ t / Real.log t ^ 2 + 6 * t / Real.log t ^ 3
  let g : ℝ → ℝ := fun t ↦ 1 / Real.log t ^ 2 + 4 / Real.log t ^ 3 - 18 / Real.log t ^ 4
  have hlog_ge : ∀ t : ℝ, a ≤ t → 13 ≤ Real.log t := fun t ht ↦ by
    have h1 : (1352 / 100 : ℝ) ≤ Real.log 750000 := ExplicitPrimeAbundancy.log_750000_gt.le
    have h2 : Real.log 750000 ≤ Real.log t := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt F (g t) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlog_ne : Real.log t ≠ 0 := (lt_of_lt_of_le (by norm_num) (hlog_ge t ht.1)).ne'
    have hdlog := Real.hasDerivAt_log ht_pos.ne'
    refine (((hasDerivAt_id t).div (hdlog.pow 2) (pow_ne_zero 2 hlog_ne)).add
      (((hasDerivAt_id t).const_mul 6).div (hdlog.pow 3) (pow_ne_zero 3 hlog_ne))).congr_deriv ?_
    simp only [g, id_eq, Pi.pow_apply]; field_simp [ht_pos.ne', hlog_ne]; ring
  have hg_cont : ContinuousOn g (Set.uIcc a b) := fun t ht ↦ by
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlog_ne : Real.log t ≠ 0 := (lt_of_lt_of_le (by norm_num) (hlog_ge t ht.1)).ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
  have hf_cont : ContinuousOn (fun t : ℝ ↦ 1 / Real.log t ^ 2 + 2 / Real.log t ^ 3)
      (Set.uIcc a b) := fun t ht ↦ by
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlog_ne : Real.log t ≠ 0 := (lt_of_lt_of_le (by norm_num) (hlog_ge t ht.1)).ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hg_cont.intervalIntegrable]
  refine intervalIntegral.integral_mono_on hab hf_cont.intervalIntegrable
    hg_cont.intervalIntegrable fun t ht ↦ ?_
  have hlogt : 13 ≤ Real.log t := hlog_ge t ht.1
  have hlog_pos : 0 < Real.log t := by linarith
  have hnum : 18 / Real.log t ^ 4 ≤ 2 / Real.log t ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [pow_pos hlog_pos 3]
  have hsplit_g : g t = 1 / Real.log t ^ 2 + 2 / Real.log t ^ 3 +
      (2 / Real.log t ^ 3 - 18 / Real.log t ^ 4) := by simp only [g]; ring
  linarith

private lemma log_sq_mul_11000_lt {x : ℝ} (hx : 10000000 ≤ x) :
    11000 * Real.log x ^ 2 < x := by
  set s : ℝ := Real.sqrt (x / 10000000)
  have hs_ge1 : 1 ≤ s := Real.one_le_sqrt.mpr ((one_le_div (by norm_num)).mpr hx)
  have hs_pos : 0 < s := by linarith
  have hs_sq : s ^ 2 = x / 10000000 := Real.sq_sqrt (by positivity)
  have hlog10M : Real.log (10000000 : ℝ) < 162 / 10 :=
    log_lt_162_div_10_of_le_10M (by norm_num) le_rfl
  have hlog_s : Real.log (x / 10000000) ≤ 2 * (s - 1) := by
    rw [← hs_sq, Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos hs_pos]
  have hlog_x : Real.log x ≤ (162 / 10 : ℝ) * s := by
    have hsplit : Real.log x = Real.log 10000000 + Real.log (x / 10000000) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
    nlinarith
  have hsq : Real.log x ^ 2 ≤ ((162 / 10 : ℝ) * s) ^ 2 :=
    pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_x 2
  calc 11000 * Real.log x ^ 2
      ≤ 11000 * ((162 / 10 : ℝ) * s) ^ 2 := by gcongr
    _ = 11000 * (162 / 10 : ℝ) ^ 2 / 10000000 * x := by rw [mul_pow, hs_sq]; ring
    _ < x := by linarith

private lemma primeCounting_add_one_lt_div_log_sub_four_large {N : ℕ} (hN : 10000000 ≤ N) :
    (N.primeCounting + 1 : ℝ) < (N : ℝ) / (Real.log (N : ℝ) - 4) := by
  set x : ℝ := (N : ℝ); set M : ℝ := 750000
  have hx10M : (10000000 : ℝ) ≤ x := show (10000000 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN
  have hxM : M ≤ x := by norm_num [M]; linarith
  have hL16 : 16 < Real.log x :=
    sixteen_lt_log_10M.trans_le (Real.log_le_log (by norm_num) hx10M)
  have hL_pos : 0 < Real.log x := by linarith
  have hL4_pos : 0 < Real.log x - 4 := by linarith
  have habel_x := Chebyshev.primeCounting_eq_theta_div_log_add_integral (by linarith : 2 ≤ x)
  have habel_M := Chebyshev.primeCounting_eq_theta_div_log_add_integral (by norm_num : (2 : ℝ) ≤ M)
  rw [Nat.floor_natCast] at habel_x
  rw [show Nat.floor M = 750000 by norm_num [M]] at habel_M
  have hint_2M : IntervalIntegrable
      (fun t ↦ Chebyshev.theta t / (t * Real.log t ^ 2)) volume 2 M :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (2 : ℝ) ≤ M)).mpr
      (Chebyshev.integrableOn_theta_div_id_mul_log_sq M)
  have hint_Mx : IntervalIntegrable
      (fun t ↦ Chebyshev.theta t / (t * Real.log t ^ 2)) volume M x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hxM).mpr
      ((Chebyshev.integrableOn_theta_div_id_mul_log_sq x).mono_set
        (Set.Icc_subset_Icc_left (by norm_num)))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_2M hint_Mx
  have hint_le : ∫ t in M..x, Chebyshev.theta t / (t * Real.log t ^ 2) ≤
      (x / Real.log x ^ 2 + 6 * x / Real.log x ^ 3) -
      (M / Real.log M ^ 2 + 6 * M / Real.log M ^ 3) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ 1 / Real.log t ^ 2 + 2 / Real.log t ^ 3)
        (Set.uIcc M x) := fun t ht ↦ by
      rw [Set.uIcc_of_le hxM] at ht
      have ht_pos : 0 < t := by norm_num [M] at ht; linarith [ht.1]
      have hlog_ne : Real.log t ≠ 0 := (Real.log_pos (by norm_num [M] at ht; linarith [ht.1])).ne'
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
    have hmono : ∫ t in M..x, Chebyshev.theta t / (t * Real.log t ^ 2) ≤
        ∫ t in M..x, (1 / Real.log t ^ 2 + 2 / Real.log t ^ 3) := by
      refine intervalIntegral.integral_mono_on hxM hint_Mx hcont.intervalIntegrable fun t ht ↦ ?_
      have ht_ge : 750000 ≤ t := by simp only [M] at ht; exact ht.1
      have ht_pos : 0 < t := by linarith
      have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith)
      have hth := theta_le_mul_one_add_two_div_log ht_ge
      calc Chebyshev.theta t / (t * Real.log t ^ 2)
          ≤ t * (1 + 2 / Real.log t) / (t * Real.log t ^ 2) :=
            div_le_div_of_nonneg_right hth (by positivity)
        _ = 1 / Real.log t ^ 2 + 2 / Real.log t ^ 3 := by field_simp [ht_pos.ne', hlog_pos.ne']
    exact hmono.trans (integral_one_div_log_sq_add_two_cubed_le le_rfl hxM)
  have hth_x : Chebyshev.theta x / Real.log x ≤ x / Real.log x + 2 * x / Real.log x ^ 2 := by
    have h1 := div_le_div_of_nonneg_right (theta_le_mul_one_add_two_div_log (x := x)
      (by linarith)) hL_pos.le
    have h2 : x * (1 + 2 / Real.log x) / Real.log x =
        x / Real.log x + 2 * x / Real.log x ^ 2 := by field_simp [hL_pos.ne']
    linarith
  have hbase_const :
      ((750000 : ℕ).primeCounting : ℝ) - Chebyshev.theta M / Real.log M -
        (M / Real.log M ^ 2 + 6 * M / Real.log M ^ 3) + 1 ≤ 11000 := by
    have hpiM : ((750000 : ℕ).primeCounting : ℝ) ≤ (125506 / 100000 : ℝ) * M / Real.log M := by
      simpa only [M, Nat.cast_ofNat] using
        Nat.primeCounting_le_125506_mul_div_log (n := 750000) (by decide)
    have hthM := ExplicitPrimeAbundancy.theta_ge_rosser_schoenfeld (x := M) (by norm_num [M])
    have hlogM_gt : (1352 / 100 : ℝ) < Real.log M := ExplicitPrimeAbundancy.log_750000_gt
    have hlogM_lt : Real.log M < (1353 / 100 : ℝ) := ExplicitPrimeAbundancy.log_750000_lt
    have hlogM_pos : 0 < Real.log M := by linarith
    have hpi_ub : ((750000 : ℕ).primeCounting : ℝ) ≤
        (125506 / 100000 : ℝ) * 750000 / (1352 / 100) :=
      hpiM.trans (div_le_div_of_nonneg_left (by norm_num [M]) (by norm_num) hlogM_gt.le)
    have hth_lb : 750000 / Real.log M - 750000 / (2 * Real.log M ^ 2) ≤
        Chebyshev.theta M / Real.log M := by
      have h1 := div_le_div_of_nonneg_right hthM hlogM_pos.le
      have h2 : M * (1 - 1 / (2 * Real.log M)) / Real.log M =
          750000 / Real.log M - 750000 / (2 * Real.log M ^ 2) := by
        simp only [M]; field_simp [hlogM_pos.ne']
      linarith
    have h750_1 : (750000 : ℝ) / (1353 / 100) ≤ 750000 / Real.log M :=
      div_le_div_of_nonneg_left (by norm_num) hlogM_pos hlogM_lt.le
    have h750_2 : (750000 : ℝ) / (2 * Real.log M ^ 2) ≤ 750000 / (2 * (1352 / 100) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [hlogM_gt])
    have hF_lb1 : (750000 : ℝ) / (1353 / 100) ^ 2 ≤ M / Real.log M ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num [M]) (pow_pos hlogM_pos 2)
        (pow_le_pow_left₀ hlogM_pos.le hlogM_lt.le 2)
    have hF_lb2 : 6 * (750000 : ℝ) / (1353 / 100) ^ 3 ≤ 6 * M / Real.log M ^ 3 :=
      div_le_div_of_nonneg_left (by norm_num [M]) (pow_pos hlogM_pos 3)
        (pow_le_pow_left₀ hlogM_pos.le hlogM_lt.le 3)
    linarith
  have hpi_ub : (N.primeCounting + 1 : ℝ) ≤
      x / Real.log x + 3 * x / Real.log x ^ 2 + 6 * x / Real.log x ^ 3 + 11000 := by
    have hdiff_eq : (N.primeCounting + 1 : ℝ) =
        (((750000 : ℕ).primeCounting : ℝ) - Chebyshev.theta M / Real.log M + 1) +
          Chebyshev.theta x / Real.log x +
          ∫ t in M..x, Chebyshev.theta t / (t * Real.log t ^ 2) := by
      rw [habel_x, habel_M, ← hsplit]; ring
    have hcomb_sum : (x / Real.log x + 2 * x / Real.log x ^ 2) +
        (x / Real.log x ^ 2 + 6 * x / Real.log x ^ 3) =
        x / Real.log x + 3 * x / Real.log x ^ 2 + 6 * x / Real.log x ^ 3 := by ring
    linarith [hdiff_eq, hint_le, hth_x, hbase_const, hcomb_sum]
  have hmul : (N.primeCounting + 1 : ℝ) * (Real.log x - 4) ≤
      x * (1 - 1 / Real.log x - 6 / Real.log x ^ 2 - 24 / Real.log x ^ 3) +
        11000 * (Real.log x - 4) := by
    have h1 := mul_le_mul_of_nonneg_right hpi_ub hL4_pos.le
    have hid : (x / Real.log x + 3 * x / Real.log x ^ 2 + 6 * x / Real.log x ^ 3 + 11000) *
        (Real.log x - 4) =
        x * (1 - 1 / Real.log x - 6 / Real.log x ^ 2 - 24 / Real.log x ^ 3) +
          11000 * (Real.log x - 4) := by field_simp [hL_pos.ne']; ring
    linarith
  have hsmall : 11000 * (Real.log x - 4) < x / Real.log x := by
    rw [lt_div_iff₀ hL_pos]; nlinarith [log_sq_mul_11000_lt hx10M]
  have hpos_rem : 0 < 6 * x / Real.log x ^ 2 + 24 * x / Real.log x ^ 3 := by positivity
  have hid2 : x * (1 - 1 / Real.log x - 6 / Real.log x ^ 2 - 24 / Real.log x ^ 3) =
      x - x / Real.log x - (6 * x / Real.log x ^ 2 + 24 * x / Real.log x ^ 3) := by ring
  rw [lt_div_iff₀ hL4_pos]; linarith

private lemma primeCounting_add_one_lt_of_log_lt {N : ℕ} {c : ℝ}
    (hN2 : 2 ≤ N) (hlog4 : 4 < Real.log (N : ℝ)) (hc : Real.log (N : ℝ) < c)
    (hdom : (125506 / 100000 : ℝ) * N * ((c - 4) / c) + (c - 4) ≤ N) :
    (N.primeCounting + 1 : ℝ) < (N : ℝ) / (Real.log (N : ℝ) - 4) := by
  have hhan := Nat.primeCounting_le_125506_mul_div_log hN2
  have hL_pos : 0 < Real.log (N : ℝ) := by linarith
  have hL4_pos : 0 < Real.log (N : ℝ) - 4 := by linarith
  have hc_pos : 0 < c := by linarith
  have hmul : (N.primeCounting + 1 : ℝ) * (Real.log N - 4) ≤
      ((125506 / 100000 : ℝ) * N / Real.log N + 1) * (Real.log N - 4) :=
    mul_le_mul_of_nonneg_right (by linarith) hL4_pos.le
  have hratio : (Real.log (N : ℝ) - 4) / Real.log (N : ℝ) < (c - 4) / c := by
    rw [div_lt_div_iff₀ hL_pos hc_pos]; nlinarith
  have hid : ((125506 / 100000 : ℝ) * N / Real.log N + 1) * (Real.log N - 4) =
      (125506 / 100000 : ℝ) * N * ((Real.log N - 4) / Real.log N) + (Real.log N - 4) := by
    field_simp [hL_pos.ne']
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h1 : (125506 / 100000 : ℝ) * N * ((Real.log N - 4) / Real.log N) <
      (125506 / 100000 : ℝ) * N * ((c - 4) / c) :=
    mul_lt_mul_of_pos_left hratio (by positivity)
  rw [lt_div_iff₀ hL4_pos]; linarith

end ExplicitPrimeBounds

namespace Nat

/-! ### 5. Main Rosser (1941) Theorems and Sharpness Counterexamples -/

/-- For every natural number $N \ge 55$, $4 < \log N$. -/
theorem four_lt_log {N : ℕ} (hN : 55 ≤ N) : (4 : ℝ) < Real.log N := by
  have h55 : (55 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog55 : (4 : ℝ) < Real.log (55 : ℝ) :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr ExplicitPrimeBounds.exp_four_lt_fifty_five
  exact hlog55.trans_le (Real.log_le_log (by norm_num) h55)

/-- **Rosser's 1941 lower bound** (Rosser 1941): for every natural number $N \ge 55$,
$\frac{N}{\log N + 2} < \pi(N)$. -/
theorem div_log_add_two_lt_primeCounting {N : ℕ} (hN : 55 ≤ N) :
    (N : ℝ) / (Real.log N + 2) < (N.primeCounting : ℝ) := by
  have h4 := four_lt_log hN
  have hL_pos : 0 < Real.log (N : ℝ) := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  by_cases h59 : 59 ≤ N
  · have hRS := ExplicitPrimeAbundancy.rosserSchoenfeldPrimeCountingBound_proved
      (N : ℝ) (by exact_mod_cast h59)
    rw [Nat.floor_natCast] at hRS
    have hcomp : (N : ℝ) / (Real.log N + 2) <
        (N : ℝ) / Real.log N * (1 + 1 / (2 * Real.log N)) := by
      have hid : (N : ℝ) / Real.log N * (1 + 1 / (2 * Real.log N)) =
          (N : ℝ) * (2 * Real.log N + 1) / (2 * Real.log N ^ 2) := by
        field_simp [hL_pos.ne']
      rw [hid, div_lt_div_iff₀ (by linarith) (by positivity)]
      have hpoly : 0 < (N : ℝ) * (5 * Real.log N + 2) := mul_pos hN_pos (by linarith)
      nlinarith
    exact hcomp.trans_le hRS
  · have hpi16 : (16 : ℝ) ≤ (N.primeCounting : ℝ) := by
      have h55 : (55 : ℕ).primeCounting = 16 := by decide
      exact_mod_cast h55 ▸ Nat.monotone_primeCounting hN
    have hN58 : (N : ℝ) ≤ 58 := by exact_mod_cast (by omega : N ≤ 58)
    rw [div_lt_iff₀ (by linarith)]; nlinarith

/-- **Rosser's 1941 $+1$ upper bound** (Rosser 1941): for every natural number $N \ge 55$,
$\pi(N) + 1 < \frac{N}{\log N - 4}$. -/
theorem primeCounting_add_one_lt_div_log_sub_four {N : ℕ} (hN : 55 ≤ N) :
    (N.primeCounting + 1 : ℝ) < (N : ℝ) / (Real.log N - 4) := by
  by_cases h2000 : N ≤ 2000
  · have hN_ge : (55 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact ExplicitPrimeBounds.primeCounting_add_one_lt_of_log_lt (by omega) (four_lt_log hN)
      (ExplicitPrimeBounds.log_lt_eight_of_le_2000 (by omega) h2000) (by linarith)
  · by_cases h10M : N ≤ 10000000
    · have hN_ge : (2000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2000 ≤ N)
      exact ExplicitPrimeBounds.primeCounting_add_one_lt_of_log_lt (by omega) (four_lt_log hN)
        (ExplicitPrimeBounds.log_lt_162_div_10_of_le_10M (by omega) h10M) (by linarith)
    · exact ExplicitPrimeBounds.primeCounting_add_one_lt_div_log_sub_four_large (by omega)

/-- **Rosser's 1941 upper bound** (Rosser 1941): for every natural number $N \ge 55$,
$\pi(N) < \frac{N}{\log N - 4}$. -/
theorem primeCounting_lt_div_log_sub_four {N : ℕ} (hN : 55 ≤ N) :
    (N.primeCounting : ℝ) < (N : ℝ) / (Real.log N - 4) :=
  (lt_add_one (N.primeCounting : ℝ)).trans (primeCounting_add_one_lt_div_log_sub_four hN)

/-- Threshold sharpness for $4 < \log N$ at $N = 54$: $\log 54 < 4$. -/
theorem log_fifty_four_lt_four : Real.log (54 : ℝ) < 4 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr ExplicitPrimeBounds.fifty_four_lt_exp_four

/-- Sign counterexample at $N = 55$: replacing $\log N + 2$ by $\log N - 2$ fails for
$\pi(55) = 16$. -/
theorem not_div_log_sub_two_lt_primeCounting_fifty_five :
    ¬ (55 : ℝ) / (Real.log 55 - 2) < ((55 : ℕ).primeCounting : ℝ) := by
  have h4 : (4 : ℝ) < Real.log 55 := by simpa using four_lt_log (N := 55) le_rfl
  have h5 := ExplicitPrimeBounds.log_lt_five_of_55
  have hpi : (55 : ℕ).primeCounting = 16 := by decide
  rw [hpi, Nat.cast_ofNat, not_lt, le_div_iff₀ (by linarith)]
  nlinarith

/-- Sign counterexample at $N = 55$: replacing $\log N + 2$ by $\log N - 2$ also fails for
$\pi(55) + 1 = 17$. -/
theorem not_div_log_sub_two_lt_primeCounting_fifty_five_add_one :
    ¬ (55 : ℝ) / (Real.log 55 - 2) < ((55 : ℕ).primeCounting + 1 : ℝ) := by
  have h4 : (4 : ℝ) < Real.log 55 := by simpa using four_lt_log (N := 55) le_rfl
  have h5 := ExplicitPrimeBounds.log_lt_five_of_55
  have hpi : (55 : ℕ).primeCounting = 16 := by decide
  rw [hpi, Nat.cast_ofNat, not_lt, le_div_iff₀ (by linarith)]
  nlinarith

end Nat
