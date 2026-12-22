module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Prime.Defs

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ExplicitPsiBound
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeCertEngine
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PsiMasterBound
import PaperLib.NumberTheory.ExplicitPrimeBounds.ChebyshevDiff

/-!
# Primes in Short Multiplicative Intervals $(x, \frac{2}{\sqrt{3}} x]$

This module proves unconditionally under standard Lean axioms that for every real number
$x \ge 33$, there exists a prime $p$ with $x < p \le \frac{2}{\sqrt{3}} x$, together with its
prefactor variant, integer-square corollary $3 p^2 \le m < 4 p^2$ for $m > 4356$, and threshold
sharpness counterexample at $x = 32$:

1. **Analytic regime ($x \ge 750000$)**: combining the smoothed explicit formula upper bound
   `Complex.psi_div_x_sub_one_le` (giving $\vartheta(x) \le \psi(x) \le 1.06 x$) with the
   unconditional Rosser--Schoenfeld lower bound `ExplicitPrimeAbundancy.theta_ge_rosser_schoenfeld`
   at $y = \frac{2}{\sqrt{3}} x$ yields $\vartheta(x) < \vartheta(y)$ since $\log y \ge 13$ and
   $\frac{2}{\sqrt{3}} \cdot \frac{25}{26} > 1.06$, whence
   `Chebyshev.exists_prime_Ioc_floor_of_theta_lt` produces a prime in $(x, y]$.
2. **Certified prime-chain regime ($33 \le x < 750000$)**: an explicit $75$-prime chain from $37$
   to $769123$ satisfying $3 q_{i+1}^2 \le 4 q_i^2$ (and $3 \cdot 37^2 \le 4 \cdot 33^2$), with
   primality certified via `ExplicitPrimeAbundancy.isPrimeSmall_iff` up to $863$ and
   `ExplicitPrimeAbundancy.prime_of_coprime_primorial863` on $(863, 877^2)$.

## Main declarations

- `Nat.exists_prime_gt_and_le_two_div_sqrt_three`
- `Nat.exists_prime_gt_and_le_two_div_sqrt_three'`
- `Nat.exists_prime_sq_between_three_four`
- `Nat.not_exists_prime_gt_and_le_two_div_sqrt_three_thirty_two`

## References

* Yuchen Ding, Lilu Zhao, *A new upper bound on Ruzsa's number on the Erd\H os-Tur\'{a}n
  conjecture*, arXiv:2307.12311 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

/-! ### 1. Analytic Regime ($x \ge 750000$) -/

private lemma exp_nat_gt_pow {k : ℕ} : (2718 / 1000 : ℝ) ^ k ≤ Real.exp k := by
  rw [← mul_one (k : ℝ), Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) k

private lemma exp_nat_le_pow {k : ℕ} : Real.exp k ≤ (272 / 100 : ℝ) ^ k := by
  rw [← mul_one (k : ℝ), Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) k

private lemma theta_le_106_mul {x : ℝ} (hx : 750000 ≤ x) :
    Chebyshev.theta x ≤ (106 / 100 : ℝ) * x := by
  have hx0 : 0 < x := by linarith
  have he10_ub : Real.exp 10 ≤ (272 / 100 : ℝ) ^ 10 := exp_nat_le_pow
  norm_num at he10_ub
  have hexp10 : Real.exp 10 ≤ x := by linarith
  have hL10 : 10 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hexp10
  have hmain := Complex.psi_div_x_sub_one_le hexp10 (η := (1 / 50 : ℝ)) (T1 := (1000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hmain
  have he5 : (148 : ℝ) ≤ Real.exp 5 := by
    have hpow := exp_nat_gt_pow (k := 5); norm_num at hpow; linarith
  have he7 : (1000 : ℝ) ≤ Real.exp 7 := by
    have hpow := exp_nat_gt_pow (k := 7); norm_num at hpow; linarith
  have he10 : (22000 : ℝ) ≤ Real.exp 10 := by
    have hpow := exp_nat_gt_pow (k := 10); norm_num at hpow; linarith
  have hlog1000 : Real.log (1000 : ℝ) ≤ 7 := (Real.log_le_iff_le_exp (by norm_num)).mpr he7
  have hlog100 : Real.log (100 : ℝ) ≤ 5 :=
    (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)
  have hexp5 : Real.exp (-Real.log x / 2) ≤ 1 / 148 := by
    calc Real.exp (-Real.log x / 2) ≤ Real.exp (-5) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 5)⁻¹ := Real.exp_neg 5
      _ ≤ (148 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he5
      _ = 1 / 148 := (one_div _).symm
  have hexp10_inv : Real.exp (-Real.log x) ≤ 1 / 22000 := by
    calc Real.exp (-Real.log x) ≤ Real.exp (-10) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 10)⁻¹ := Real.exp_neg 10
      _ ≤ (22000 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he10
      _ = 1 / 22000 := (one_div _).symm
  have hexp20 : Real.exp (-2 * Real.log x) ≤ (1 / 22000) ^ 2 := by
    rw [show Real.exp (-2 * Real.log x) = (Real.exp (-Real.log x)) ^ 2 by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hexp10_inv 2
  have hexp_st : Real.exp (-Real.log x / ((97 / 10 : ℝ) * Real.log 1000)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith)
      (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
  have hT1 : 1 / (3 * Real.pi * (1000 : ℝ) ^ 3) *
      (Real.log (1000 / (2 * Real.pi * Real.exp 1)) + 4 / 3) ≤ 7 / (9 * (1000 : ℝ) ^ 3) := by
    have hle100 : (1000 : ℝ) / (2 * Real.pi * Real.exp 1) ≤ 100 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_gt_three, Real.exp_one_gt_d9]
    have harg : Real.log (1000 / (2 * Real.pi * Real.exp 1)) + 4 / 3 ≤ 7 := by
      linarith [Real.log_le_log (by positivity) hle100]
    have hinv : 1 / (3 * Real.pi * (1000 : ℝ) ^ 3) ≤ 1 / (9 * (1000 : ℝ) ^ 3) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [Real.pi_gt_three])
    calc _ ≤ 1 / (3 * Real.pi * (1000 : ℝ) ^ 3) * 7 :=
          mul_le_mul_of_nonneg_left harg (by positivity)
      _ ≤ 1 / (9 * (1000 : ℝ) ^ 3) * 7 := mul_le_mul_of_nonneg_right hinv (by norm_num)
      _ = 7 / (9 * (1000 : ℝ) ^ 3) := by ring
  have hT2 : (20 * Real.log (1000 : ℝ) + 92) / (1000 : ℝ) ^ 4 ≤ 232 / (1000 : ℝ) ^ 4 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have htail : 30 * (Real.log (2 / (1 / 50 : ℝ)) + 2) ^ 2 * Real.exp (-2 * Real.log x) ≤
      30 * 49 * (1 / 22000) ^ 2 := by
    have hsq : (Real.log (2 / (1 / 50 : ℝ)) + 2) ^ 2 ≤ 49 := by
      rw [show (2 / (1 / 50 : ℝ)) = 100 by norm_num]
      nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 100)]
    linarith [mul_le_mul hsq hexp20 (Real.exp_pos _).le (by norm_num)]
  have hbc :
      ((235 / 10 ^ 11 : ℝ) * Real.exp (-Real.log x / ((97 / 10) * Real.log 1000)) +
        ((1 / (3 * Real.pi * (1000 : ℝ) ^ 3)) *
          (Real.log (1000 / (2 * Real.pi * Real.exp 1)) + 4 / 3) +
          (20 * Real.log 1000 + 92) / (1000 : ℝ) ^ 4)) *
        ((2 + 2 * (1 / 50 : ℝ)) / (1 / 50 : ℝ)) ^ 3 ≤
      ((235 / 10 ^ 11 : ℝ) + (7 / (9 * (1000 : ℝ) ^ 3) + 232 / (1000 : ℝ) ^ 4)) * 102 ^ 3 := by
    rw [show ((2 + 2 * (1 / 50 : ℝ)) / (1 / 50 : ℝ)) ^ 3 = 102 ^ 3 by norm_num]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    linarith [mul_le_mul_of_nonneg_left hexp_st (by positivity : (0 : ℝ) ≤ 235 / 10 ^ 11)]
  have hpsi : Chebyshev.psi x ≤ (106 / 100 : ℝ) * x := (div_le_iff₀ hx0).mp (by linarith)
  exact (Chebyshev.theta_le_psi x).trans hpsi

private lemma exists_prime_large {x : ℝ} (hx : 750000 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ 2 * x / Real.sqrt 3 := by
  set y : ℝ := 2 * x / Real.sqrt 3
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_lt : Real.sqrt 3 < 2 := by nlinarith
  have hxy : x < y := by
    dsimp only [y]
    rw [lt_div_iff₀ hsqrt3_pos]
    nlinarith
  have hy : 750000 ≤ y := hx.trans hxy.le
  have hy_pos : 0 < y := by linarith
  have hexp13 : Real.exp 13 ≤ (272 / 100 : ℝ) ^ 13 := exp_nat_le_pow
  norm_num at hexp13
  have hlogy : 13 ≤ Real.log y := (Real.le_log_iff_exp_le hy_pos).mpr (by linarith)
  have hlog_inv : 1 / (2 * Real.log y) ≤ 1 / 26 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have htheta_y_rs := ExplicitPrimeAbundancy.theta_ge_rosser_schoenfeld hy
  have htheta_y : y * (25 / 26 : ℝ) ≤ Chebyshev.theta y :=
    (mul_le_mul_of_nonneg_left (by linarith) hy_pos.le).trans htheta_y_rs
  have hcoeff_strict : (106 / 100 : ℝ) * Real.sqrt 3 < 25 / 13 := by
    nlinarith [hsq3, hsqrt3_pos]
  have hstrict : (106 / 100 : ℝ) * x < y * (25 / 26 : ℝ) := by
    rw [show y * (25 / 26 : ℝ) = (25 / 13 : ℝ) * x / Real.sqrt 3 by simp only [y]; ring,
      lt_div_iff₀ hsqrt3_pos]
    nlinarith
  have htheta_lt : Chebyshev.theta x < Chebyshev.theta y :=
    lt_of_le_of_lt (theta_le_106_mul hx) (lt_of_lt_of_le hstrict htheta_y)
  exact Chebyshev.exists_prime_Ioc_floor_of_theta_lt htheta_lt

/-! ### 2. Certified Prime-Chain Regime ($33 \le x < 750000$) -/

private def smallChain : List ℕ :=
  [37, 41, 47, 53, 61, 67, 73, 83, 89, 101, 113, 127, 139, 157, 181, 199, 229, 263, 293, 337,
   389, 449, 509, 587, 677, 773]

private def largeChain : List ℕ :=
  [887, 1021, 1171, 1327, 1531, 1759, 2029, 2341, 2699, 3109, 3583, 4133, 4759, 5483, 6329, 7307,
   8431, 9733, 11213, 12941, 14939, 17239, 19891, 22963, 26513, 30593, 35323, 40787, 47093, 54377,
   62773, 72481, 83689, 96601, 111539, 128767, 148669, 171659, 198197, 228853, 264221, 305093,
   352273, 406739, 469657, 542299, 626191, 723053, 769123]

private def largeChainInv : ℕ :=
  ExplicitPrimeAbundancy.bigNat5
    35189509967661986713025649159932954889614558591197615710842927
    379688660792514597468172326014116340841999503829675610769674944638814565038
    761967011218136685550766367574867167650726141544907401553451182603822014679
    168116880872979763598959719504180403453047105585897912905642003924296454105
    55605080300398218688221012099385173969369074364609717997992668224274854971

private lemma smallChain_spec :
    smallChain.all (fun p ↦ decide (p ≤ 863) && ExplicitPrimeAbundancy.isPrimeSmall p) = true :=
  rfl

private lemma largeChain_bounds :
    largeChain.all (fun p ↦ decide (863 < p) && decide (p < 877 * 877)) = true := rfl

private lemma largeChain_inv_mod :
    (largeChainInv * largeChain.prod) % ExplicitPrimeAbundancy.primorial863 = 1 := rfl

private lemma chain_prime (p : ℕ) (hp : p ∈ smallChain ++ largeChain) : p.Prime := by
  rcases List.mem_append.mp hp with hsm | hlg
  · have h := List.all_eq_true.mp smallChain_spec p hsm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact (ExplicitPrimeAbundancy.isPrimeSmall_iff (by omega)).mp h.2
  · have h := List.all_eq_true.mp largeChain_bounds p hlg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hcop_prod : Nat.Coprime largeChain.prod ExplicitPrimeAbundancy.primorial863 :=
      ExplicitPrimeAbundancy.coprime_of_mul_mod_primorial863 largeChain_inv_mod
    have hcop_p : Nat.Coprime p ExplicitPrimeAbundancy.primorial863 :=
      hcop_prod.coprime_dvd_left (List.dvd_prod hlg)
    exact ExplicitPrimeAbundancy.prime_of_coprime_primorial863 h.1 h.2 hcop_p

private def checkSqrtThreeChain (prev : ℕ) : List ℕ → Bool
  | [] => true
  | q :: rest =>
    decide (prev < q) && decide (3 * q ^ 2 ≤ 4 * prev ^ 2) && checkSqrtThreeChain q rest

private lemma fullChain_ok :
    checkSqrtThreeChain 33 (smallChain ++ largeChain) = true := rfl

private lemma fullChain_last :
    (smallChain ++ largeChain).getLast? = some 769123 := rfl

private lemma exists_prime_of_checkSqrtThreeChain :
    ∀ (prev : ℕ) (l : List ℕ) (last : ℕ),
      l.getLast? = some last →
      (∀ q ∈ l, q.Prime) →
      checkSqrtThreeChain prev l = true →
      ∀ {x : ℝ}, (prev : ℝ) ≤ x → x < (last : ℝ) →
        ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ 3 * (p : ℝ) ^ 2 ≤ 4 * x ^ 2
  | _, [], _, hlast, _, _, _, _, _ => by cases hlast
  | prev, q :: rest, last, hlast, hprimes, hchk, x, hprev, hxlast => by
    simp only [checkSqrtThreeChain, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨_, hsq⟩, hrest⟩ := hchk
    have hq : q.Prime := hprimes q (by simp)
    by_cases hxq : x < (q : ℝ)
    · refine ⟨q, hq, hxq, ?_⟩
      have hsqR : 3 * (q : ℝ) ^ 2 ≤ 4 * (prev : ℝ) ^ 2 := by exact_mod_cast hsq
      have hprev_sq : (prev : ℝ) ^ 2 ≤ x ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg prev) hprev 2
      linarith
    · have hqx : (q : ℝ) ≤ x := le_of_not_gt hxq
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast
        linarith
      | cons q' rest' =>
        simp only [List.getLast?_cons_cons] at hlast
        exact exists_prime_of_checkSqrtThreeChain q (q' :: rest') last hlast
          (fun r hr ↦ hprimes r (List.mem_cons_of_mem q hr)) hrest hqx hxlast

private lemma exists_prime_small {x : ℝ} (hx1 : 33 ≤ x) (hx2 : x < 750000) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ 2 * x / Real.sqrt 3 := by
  obtain ⟨p, hp, hgt, hsq⟩ := exists_prime_of_checkSqrtThreeChain 33 (smallChain ++ largeChain)
    769123 fullChain_last chain_prime fullChain_ok (by norm_num; linarith) (by norm_num; linarith)
  refine ⟨p, hp, hgt, ?_⟩
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [le_div_iff₀ hsqrt3_pos]
  have hsq_pow : ((p : ℝ) * Real.sqrt 3) ^ 2 ≤ (2 * x) ^ 2 := by
    calc ((p : ℝ) * Real.sqrt 3) ^ 2 = (p : ℝ) ^ 2 * Real.sqrt 3 ^ 2 := by ring
      _ = 3 * (p : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; ring
      _ ≤ 4 * x ^ 2 := hsq
      _ = (2 * x) ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq_pow

/-! ### 3. Public Short-Interval Prime Theorems and Sharpness Witness -/

/-- For every real number $x \ge 33$, there exists a prime $p$ satisfying
$x < p \le \frac{2 x}{\sqrt{3}}$. -/
theorem exists_prime_gt_and_le_two_div_sqrt_three {x : ℝ} (hx : 33 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ 2 * x / Real.sqrt 3 := by
  rcases lt_or_ge x 750000 with hlt | hge
  · exact exists_prime_small hx hlt
  · exact exists_prime_large hge

/-- Prefactor variant of `Nat.exists_prime_gt_and_le_two_div_sqrt_three`: for every real number
$x \ge 33$, there exists a prime $p$ satisfying $x < p \le \frac{2}{\sqrt{3}} x$. -/
theorem exists_prime_gt_and_le_two_div_sqrt_three' {x : ℝ} (hx : 33 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ 2 / Real.sqrt 3 * x := by
  obtain ⟨p, hp, hgt, hle⟩ := exists_prime_gt_and_le_two_div_sqrt_three hx
  exact ⟨p, hp, hgt, by rwa [div_mul_eq_mul_div]⟩

/-- For every natural number $m > 4356$, there exists a prime $p$ satisfying
$3 p^2 \le m < 4 p^2$. -/
theorem exists_prime_sq_between_three_four {m : ℕ} (hm : 4356 < m) :
    ∃ p : ℕ, p.Prime ∧ 3 * p ^ 2 ≤ m ∧ m < 4 * p ^ 2 := by
  set x : ℝ := Real.sqrt ((m : ℝ) / 4)
  have hmR : (4356 : ℝ) < m := by exact_mod_cast hm
  have hx_gt : 33 < x := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 33)]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  obtain ⟨p, hp, hgt, hle⟩ := exists_prime_gt_and_le_two_div_sqrt_three hx_gt.le
  have hx_sq : x ^ 2 = (m : ℝ) / 4 := Real.sq_sqrt (by positivity)
  have hm_lt : m < 4 * p ^ 2 := by
    have hpow : x ^ 2 < (p : ℝ) ^ 2 := pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) (by norm_num)
    rw [hx_sq] at hpow
    exact_mod_cast (by linarith : (m : ℝ) < 4 * (p : ℝ) ^ 2)
  have hm_ge : 3 * p ^ 2 ≤ m := by
    have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hmul : (p : ℝ) * Real.sqrt 3 ≤ 2 * x := (le_div_iff₀ hsqrt3_pos).mp hle
    have hpow : ((p : ℝ) * Real.sqrt 3) ^ 2 ≤ (2 * x) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmul 2
    have hsqR : 3 * (p : ℝ) ^ 2 ≤ (m : ℝ) := by
      calc 3 * (p : ℝ) ^ 2 = ((p : ℝ) * Real.sqrt 3) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
        _ ≤ (2 * x) ^ 2 := hpow
        _ = 4 * x ^ 2 := by ring
        _ = (m : ℝ) := by rw [hx_sq]; ring
    exact_mod_cast hsqR
  exact ⟨p, hp, hm_ge, hm_lt⟩

/-- Threshold sharpness at $x = 32$: there is no prime $p$ satisfying
$32 < p \le \frac{2 \cdot 32}{\sqrt{3}}$, because any such integer lies in $\{33, 34, 35, 36\}$. -/
theorem not_exists_prime_gt_and_le_two_div_sqrt_three_thirty_two :
    ¬ ∃ p : ℕ, p.Prime ∧ (32 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ 2 * 32 / Real.sqrt 3 := by
  rintro ⟨p, hp, hgt, hle⟩
  have hp_gt : 32 < p := by exact_mod_cast hgt
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hmul : (p : ℝ) * Real.sqrt 3 ≤ 64 := by
    have h := (le_div_iff₀ hsqrt3_pos).mp hle
    linarith
  have hpow : ((p : ℝ) * Real.sqrt 3) ^ 2 ≤ 64 ^ 2 :=
    pow_le_pow_left₀ (by positivity) hmul 2
  have hsqR : 3 * (p : ℝ) ^ 2 ≤ 4096 := by
    calc 3 * (p : ℝ) ^ 2 = ((p : ℝ) * Real.sqrt 3) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
      _ ≤ 64 ^ 2 := hpow
      _ = 4096 := by norm_num
  have hsqN : 3 * p ^ 2 ≤ 4096 := by exact_mod_cast hsqR
  have hp_le36 : p ≤ 36 := by nlinarith
  have hp_cases : p = 33 ∨ p = 34 ∨ p = 35 ∨ p = 36 := by omega
  rcases hp_cases with rfl | rfl | rfl | rfl <;> exact absurd hp (by decide)

end Nat
