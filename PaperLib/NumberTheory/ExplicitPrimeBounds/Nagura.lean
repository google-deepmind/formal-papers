module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Basic.Real.Basic

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserPsiBound
import PaperLib.NumberTheory.ExplicitPrimeBounds.ChebyshevDiff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum.Prime

/-!
# Nagura's Theorem: Primes in $(x, \frac{3}{2} x)$

This module proves the $(x, \frac{3}{2} x)$ prime-existence theorem (a sharpening of Bertrand's
postulate implied by Nagura's 1952 theorem on primes in $(x, \frac{6}{5} x)$): for every real
number $x \ge 8$, there exists a prime $p$ with $x < p < \frac{3}{2} x$.

The proof splits at $x = 200000$:
1. For $x \ge 200000$, setting $y = \frac{1499}{1000} x$ gives
   $\theta(y) \ge \frac{139}{100} x$ via the explicit lower bounds on $\theta$
   (`Nat.ExplicitPrimeAbundancy.theta_ge_of_ge_200000_le` and `theta_ge_of_ge_200000`), whereas
   Chebyshev's upper bound (`Chebyshev.theta_le_log4_mul_x`) together with
   $\log 4 = 2 \log 2 < \frac{13863}{10000}$ gives $\theta(x) \le (\log 4) x < \theta(y)$; the
   Chebyshev bridge `Chebyshev.exists_prime_Ioc_floor_of_theta_lt` then produces a prime
   $p \in (x, y] \subset (x, \frac{3}{2} x)$.
2. For $8 \le x < 200000$, a certified ladder of 28 primes ascending from $11$ to $273083$
   satisfies $a < p$ and $2 p < 3 a$ at each step, placing a prime strictly inside
   $(x, \frac{3}{2} x)$.

Natural-number and rational specializations and the sharpness witness at $x = 7$ (where the
open interval $(7, \frac{21}{2})$ contains only the composite integers $8, 9, 10$) are also
established.

## Main declarations

- `Nat.exists_prime_lt_and_lt_three_halves_mul`: for every real $x \ge 8$, there exists a prime
  $p$ with $x < p < \frac{3}{2} x$.
- `Nat.exists_prime_gt_and_two_mul_lt_three_mul`: natural-number form $n < p$ and $2 p < 3 n$
  for $n \ge 8$.
- `Nat.exists_prime_lt_and_lt_three_halves_mul_rat`: rational form $q < p < \frac{3}{2} q$ for
  $q \ge 8$.
- `Nat.not_exists_prime_gt_seven_lt_three_halves`: sharpness witness at $x = 7$.

## References

* Gianluca Amato, Maximilian F. Hasler, Giuseppe Melfi, Maurizio Parton, *Primitive abundant and
  weird numbers with many prime factors*, arXiv:1802.07178 (2018) (source licensed under CC BY
  4.0).
-/

public section

namespace Nat

/-! ### 1. Asymptotic Regime ($x \ge 200000$) -/

private lemma log_four_lt : Real.log 4 < (13863 / 10000 : ℝ) := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h4, Real.log_pow]
  linarith [Real.log_two_lt_d9]

private lemma exists_prime_lt_and_lt_three_halves_mul_large {x : ℝ} (hx : 200000 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) < (3 / 2 : ℝ) * x := by
  set y : ℝ := (1499 / 1000 : ℝ) * x
  have hx_pos : 0 < x := by linarith
  have hy200k : (200000 : ℝ) ≤ y := by dsimp [y]; linarith
  have hlogy : (122 / 10 : ℝ) ≤ Real.log y :=
    Nat.ExplicitPrimeAbundancy.log_200000_ge.trans (Real.log_le_log (by norm_num) hy200k)
  have htheta_y : (139 / 100 : ℝ) * x ≤ Chebyshev.theta y := by
    by_cases h120 : Real.log y ≤ 120
    · have hlow := Nat.ExplicitPrimeAbundancy.theta_ge_of_ge_200000_le hy200k h120
      have hdiv : (17 / 20 : ℝ) / Real.log y ≤ 17 / 244 := by
        have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 17 / 20)
          (by norm_num : (0 : ℝ) < 122 / 10) hlogy
        linarith
      have h1 : y * (1 - 17 / 244) ≤ y * (1 - 17 / 20 / Real.log y) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h2 : (139 / 100 : ℝ) * x ≤ y * (1 - 17 / 244) := by dsimp [y]; linarith
      exact h2.trans (h1.trans hlow)
    · have hlow := Nat.ExplicitPrimeAbundancy.theta_ge_of_ge_200000 hy200k
      have h120' : (120 : ℝ) ≤ Real.log y := le_of_not_ge h120
      have hdiv : (19 / 20 : ℝ) / Real.log y ≤ 19 / 2400 := by
        have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 19 / 20)
          (by norm_num : (0 : ℝ) < 120) h120'
        linarith
      have h1 : y * (1 - 19 / 2400) ≤ y * (1 - 19 / 20 / Real.log y) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h2 : (139 / 100 : ℝ) * x ≤ y * (1 - 19 / 2400) := by dsimp [y]; linarith
      exact h2.trans (h1.trans hlow)
  have htheta_x : Chebyshev.theta x < (13863 / 10000 : ℝ) * x :=
    (Chebyshev.theta_le_log4_mul_x hx_pos.le).trans_lt
      (mul_lt_mul_of_pos_right log_four_lt hx_pos)
  have hlt : Chebyshev.theta x < Chebyshev.theta y := by linarith
  obtain ⟨p, hp, hxp, hpy⟩ := Chebyshev.exists_prime_Ioc_floor_of_theta_lt hlt
  exact ⟨p, hp, hxp, hpy.trans_lt (by dsimp [y]; linarith)⟩

/-! ### 2. Certified Prime Ladder ($8 \le x < 200000$) -/

private def IsThreeHalvesLadder : ℕ → ℕ → List ℕ → Prop
  | a, b, [] => b ≤ a
  | a, b, p :: ps => p.Prime ∧ a < p ∧ 2 * p < 3 * a ∧ IsThreeHalvesLadder p b ps

private lemma exists_prime_of_isThreeHalvesLadder :
    ∀ {a b : ℕ} {L : List ℕ}, IsThreeHalvesLadder a b L →
      ∀ {x : ℝ}, (a : ℝ) ≤ x → x < (b : ℝ) →
        ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) < (3 / 2 : ℝ) * x
  | a, b, [], h, x, hax, hxb => by
      have hba : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
      linarith
  | a, b, p :: ps, ⟨hp, _, h2p, hrest⟩, x, hax, hxb => by
      by_cases hxp : x < (p : ℝ)
      · have h2pR : 2 * (p : ℝ) < 3 * (a : ℝ) := by exact_mod_cast h2p
        exact ⟨p, hp, hxp, by linarith⟩
      · exact exists_prime_of_isThreeHalvesLadder hrest (le_of_not_gt hxp) hxb

private lemma threeHalvesLadder_8_200000 :
    IsThreeHalvesLadder 8 200000
      [11, 13, 19, 23, 31, 43, 61, 89, 131, 193, 283, 421, 631, 941, 1409, 2113, 3169, 4751,
       7121, 10667, 15991, 23981, 35969, 53951, 80923, 121379, 182059, 273083] := by
  simp only [IsThreeHalvesLadder]
  norm_num

/-! ### 3. Main Theorem, Corollaries, and Sharpness Witness -/

/-- **Nagura's theorem (1952) in $(x, \frac{3}{2} x)$ form**: for every real number $x \ge 8$,
there exists a prime $p$ with $x < p < \frac{3}{2} x$. -/
theorem exists_prime_lt_and_lt_three_halves_mul {x : ℝ} (hx : 8 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) < (3 / 2 : ℝ) * x := by
  by_cases h200k : 200000 ≤ x
  · exact exists_prime_lt_and_lt_three_halves_mul_large h200k
  · exact exists_prime_of_isThreeHalvesLadder threeHalvesLadder_8_200000
      (by exact_mod_cast hx) (by push Not at h200k; exact_mod_cast h200k)

/-- Natural-number form of Nagura's theorem: for every natural number $n \ge 8$, there exists a
prime $p$ with $n < p$ and $2 p < 3 n$. -/
theorem exists_prime_gt_and_two_mul_lt_three_mul {n : ℕ} (hn : 8 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ 2 * p < 3 * n := by
  obtain ⟨p, hp, hnp, hlt⟩ :=
    exists_prime_lt_and_lt_three_halves_mul (x := (n : ℝ)) (by exact_mod_cast hn)
  have h2p : ((2 * p : ℕ) : ℝ) < ((3 * n : ℕ) : ℝ) := by push_cast; linarith
  exact ⟨p, hp, by exact_mod_cast hnp, by exact_mod_cast h2p⟩

/-- Rational form of Nagura's theorem: for every rational number $q \ge 8$, there exists a prime
$p$ with $q < p < \frac{3}{2} q$. -/
theorem exists_prime_lt_and_lt_three_halves_mul_rat {q : ℚ} (hq : 8 ≤ q) :
    ∃ p : ℕ, p.Prime ∧ q < (p : ℚ) ∧ (p : ℚ) < (3 / 2 : ℚ) * q := by
  obtain ⟨p, hp, hqp, hlt⟩ :=
    exists_prime_lt_and_lt_three_halves_mul (x := (q : ℝ)) (by exact_mod_cast hq)
  have hlt' : ((p : ℚ) : ℝ) < (((3 / 2 : ℚ) * q : ℚ) : ℝ) := by push_cast; linarith
  exact ⟨p, hp, by exact_mod_cast hqp, by exact_mod_cast hlt'⟩

/-- Sharpness witness for `Nat.exists_prime_lt_and_lt_three_halves_mul` at $x = 7$: there is no
prime $p$ with $7 < p < \frac{3}{2} \cdot 7$. -/
theorem not_exists_prime_gt_seven_lt_three_halves :
    ¬ ∃ p : ℕ, p.Prime ∧ (7 : ℝ) < p ∧ (p : ℝ) < (3 / 2 : ℝ) * 7 := by
  rintro ⟨p, hp, h7, hlt⟩
  have h7' : 7 < p := by exact_mod_cast h7
  have h2p : ((2 * p : ℕ) : ℝ) < ((21 : ℕ) : ℝ) := by push_cast; linarith
  have h2p' : 2 * p < 21 := by exact_mod_cast h2p
  have hcases : p = 8 ∨ p = 9 ∨ p = 10 := by omega
  rcases hcases with rfl | rfl | rfl <;> exact absurd hp (by decide)

end Nat
