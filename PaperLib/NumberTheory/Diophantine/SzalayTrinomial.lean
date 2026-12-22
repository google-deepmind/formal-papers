module

import PaperLib.NumberTheory.Diophantine.HalfIntegerPade
import PaperLib.NumberTheory.Diophantine.RamanujanNagell
import PaperLib.NumberTheory.Diophantine.SzalaySmallExponent
import PaperLib.NumberTheory.Diophantine.TwoPowSeventeen
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complete Classification of Szalay's Trinomial Equation $2^a \pm 2^b + 1 = z^2$

This module proves the complete classification of positive-integer solutions to Szalay's binary
trinomial exponential Diophantine equations $2^a + 2^b + 1 = z^2$ ($a \ge b \ge 1$) and
$2^a - 2^b + 1 = z^2$ ($a > b \ge 1$) under standard Lean axioms, following L. Szalay (*Indag.
Math. (N.S.)* 13(1) (2002), 131–142) and R. Scott and R. Styer (*J. Number Theory* 118 (2006),
344–356; *Integers* 6 (2006), #A17):

- $2^a + 2^b + 1 = z^2$ ($a \ge b \ge 1$, $z \ge 1$) holds if and only if
  $(a, b, z) = (2u, u + 1, 2^u + 1)$ for some $u \ge 1$, or $(a, b, z) \in \{(5, 4, 7),
  (9, 4, 23)\}$.
- $2^a - 2^b + 1 = z^2$ ($a > b \ge 1$, $z \ge 1$) holds if and only if
  $(a, b, z) = (2u, u + 1, 2^u - 1)$ for some $u \ge 2$, or $(a, b, z) \in \{(5, 3, 5),
  (7, 3, 11), (15, 3, 181)\}$.

The proof reduces $b \le 7$ to elementary factorizations, congruence obstructions modulo $3$ and
$5$, the Ramanujan–Nagell theorem ($b = 3, \delta = -1$), the classifications of $2^n - 31 = x^2$
($b = 5, \delta = -1$), $2^n - 127 = x^2$ ($b = 7, \delta = -1$), and $2^n + 17 = x^2$
($b = 4, \delta = 1$), and eliminates $b \ge 8$ unconditionally via coprime $v$-reduction
($a \ge 4b + 1$) and explicit off-diagonal half-integer hypergeometric Padé approximants
(`HalfIntegerPade`) using finite checks for $b \in \{8, 9, 10\}$, a $9$-pair scaled bridge for
$b \ge 11$, and a $[3m / m]$ dyadic-scaling cycle covering all large $a$.

## Main declarations

- `Nat.two_pow_add_two_pow_add_one_eq_sq_iff`: complete classification in $\mathbb{N}$ of
  $2^a + 2^b + 1 = z^2$ for $1 \le b \le a$ and $1 \le z$.
- `Nat.two_pow_sub_two_pow_add_one_eq_sq_iff`: complete classification in $\mathbb{N}$ of
  $2^a - 2^b + 1 = z^2$ for $1 \le b < a$ and $1 \le z$.
- `Int.two_pow_add_pm_two_pow_add_one_eq_sq_iff`: unified classification of
  $z^2 = 2^a + \delta \cdot 2^b + 1$ for $1 \le b < a$ and $\delta \in \{1, -1\}$.

## References

* Xuda Ye, *Classification of the Orbits of Three Quadratic Collatz-type Maps*, arXiv:2610.10660
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Diophantine

section SmallB

private lemma odd_z_of_szalay_eq {a b z : ℕ} {δ : ℤ} (hb : 1 ≤ b) (hba : b ≤ a)
    (hδ : δ = 1 ∨ δ = -1) (heq : (z : ℤ) ^ 2 = (2 : ℤ) ^ a + δ * (2 : ℤ) ^ b + 1) : Odd z := by
  rcases dvd_pow_self (2 : ℤ) (by omega : a ≠ 0) with ⟨qa, hqa⟩
  rcases dvd_pow_self (2 : ℤ) (by omega : b ≠ 0) with ⟨qb, hqb⟩
  have hz2 : ¬ (2 : ℤ) ∣ (z : ℤ) ^ 2 := by rcases hδ with rfl | rfl <;> omega
  have hz : ¬ (2 : ℤ) ∣ (z : ℤ) := fun hd ↦ hz2 (sq (z : ℤ) ▸ dvd_mul_of_dvd_left hd _)
  rw [Nat.odd_iff]; omega

private lemma eq_one_of_odd_of_dvd_two_pow {d n : ℕ} (hd : Odd d) (hdvd : d ∣ 2 ^ n) : d = 1 :=
  Nat.eq_one_of_dvd_one (((Nat.coprime_two_right.mpr hd).pow_right n).dvd_of_dvd_mul_left
    (by simpa using hdvd))

private lemma odd_diff_prod_eq_two_pow {u v n : ℕ} (hu : 1 ≤ u) (hdiff : Odd (v - u))
    (huv : u < v) (hprod : u * v = 2 ^ n) : u = 1 ∧ 2 ^ n = v := by
  rcases Nat.even_or_odd u with ⟨k, rfl⟩ | hu_odd
  · rcases hdiff with ⟨m, hm⟩
    have := eq_one_of_odd_of_dvd_two_pow (d := v) ⟨k + m, by omega⟩ ⟨k + k, by linarith⟩
    omega
  · have hu1 := eq_one_of_odd_of_dvd_two_pow hu_odd ⟨v, hprod.symm⟩
    exact ⟨hu1, by subst hu1; linarith⟩

private lemma szalay_eq_of_a_eq_b {b z : ℕ} (hb : 1 ≤ b)
    (heq : (z : ℤ) ^ 2 = (2 : ℤ) ^ b + 1 * (2 : ℤ) ^ b + 1) : b = 2 ∧ z = 3 := by
  rcases odd_z_of_szalay_eq hb le_rfl (Or.inl rfl) heq with ⟨t, rfl⟩; push_cast at heq
  have hb2Z : (2 : ℤ) ≤ (2 : ℤ) ^ b := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hb
  have ht1 : 1 ≤ t := by nlinarith
  have hprodZ : (4 : ℤ) * t * (t + 1) = (2 : ℤ) ^ (b + 1) := by rw [_root_.pow_succ']; nlinarith
  have hb2 : 2 ≤ b := by
    by_contra hlt; have hb1 : b = 1 := by omega
    subst hb1; norm_num at hprodZ; nlinarith
  have hprodN : t * (t + 1) = 2 ^ (b - 1) := by
    rw [show b + 1 = 2 + (b - 1) by omega, pow_add] at hprodZ
    exact_mod_cast (by norm_num at hprodZ; nlinarith : (t : ℤ) * (t + 1) = (2 : ℤ) ^ (b - 1))
  obtain ⟨rfl, hpow⟩ := odd_diff_prod_eq_two_pow ht1 ⟨0, by omega⟩ (by omega) hprodN
  have := Nat.pow_right_injective (by decide : 2 ≤ 2) (show 2 ^ (b - 1) = 2 ^ 1 by omega)
  omega

private lemma szalay_b_eq_one_impossible {a z : ℕ} {δ : ℤ} (ha : 2 ≤ a) (hδ : δ = 1 ∨ δ = -1)
    (heq : (z : ℤ) ^ 2 = (2 : ℤ) ^ a + δ * (2 : ℤ) ^ 1 + 1) : False := by
  rcases odd_z_of_szalay_eq le_rfl (by omega) hδ heq with ⟨t, rfl⟩
  rcases (show (4 : ℤ) ∣ (2 : ℤ) ^ a from (by norm_num : (4 : ℤ) = 2 ^ 2) ▸ pow_dvd_pow 2 ha)
    with ⟨q, hq⟩
  have hsq : ((2 * t + 1 : ℕ) : ℤ) ^ 2 = 4 * ((t : ℤ) * (t + 1)) + 1 := by push_cast; ring
  rcases hδ with rfl | rfl <;> omega

private lemma szalay_b_eq_two_impossible {a z : ℕ} {δ : ℤ} (ha : 3 ≤ a) (hδ : δ = 1 ∨ δ = -1)
    (heq : (z : ℤ) ^ 2 = (2 : ℤ) ^ a + δ * (2 : ℤ) ^ 2 + 1) : False := by
  rcases odd_z_of_szalay_eq (by omega) (by omega) hδ heq with ⟨t, rfl⟩
  rcases (show (8 : ℤ) ∣ (2 : ℤ) ^ a from (by norm_num : (8 : ℤ) = 2 ^ 3) ▸ pow_dvd_pow 2 ha)
    with ⟨q, hq⟩
  rcases Nat.even_mul_succ_self t with ⟨m, hm⟩
  have hmZ : (t : ℤ) * (t + 1) = m + m := by exact_mod_cast hm
  have hsq : ((2 * t + 1 : ℕ) : ℤ) ^ 2 = 8 * (m : ℤ) + 1 := by
    calc ((2 * t + 1 : ℕ) : ℤ) ^ 2 = 4 * ((t : ℤ) * (t + 1)) + 1 := by push_cast; ring
      _ = 8 * (m : ℤ) + 1 := by rw [hmZ]; ring
  rcases hδ with rfl | rfl <;> omega

private lemma szalay_b_eq_three_plus {a z : ℕ} (ha : 4 ≤ a)
    (heq : (z : ℤ) ^ 2 = (2 : ℤ) ^ a + 1 * (2 : ℤ) ^ 3 + 1) : a = 4 ∧ z = 5 := by
  rcases odd_z_of_szalay_eq (by omega) (by omega) (Or.inl rfl) heq with ⟨t, rfl⟩
  push_cast at heq
  have h16 : (16 : ℤ) ≤ (2 : ℤ) ^ a := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) ha
  have ht2 : 2 ≤ t := by nlinarith
  have hprodN : (t - 1) * (t + 2) = 2 ^ (a - 2) := by
    have h4 : (2 : ℤ) ^ a = 4 * (2 : ℤ) ^ (a - 2) := by
      rw [show a = 2 + (a - 2) by omega, pow_add]; norm_num
    exact_mod_cast (show ((t - 1 : ℕ) : ℤ) * ((t + 2 : ℕ) : ℤ) = (2 : ℤ) ^ (a - 2) by
      rw [Nat.cast_sub (by omega : 1 ≤ t)]; push_cast; nlinarith)
  obtain ⟨ht1, hpow⟩ := odd_diff_prod_eq_two_pow (by omega) ⟨1, by omega⟩ (by omega) hprodN
  have ht_eq : t = 2 := by omega
  subst ht_eq
  have := Nat.pow_right_injective (by decide : 2 ≤ 2) (show 2 ^ (a - 2) = 2 ^ 2 by omega)
  omega

private lemma szalay_b_eq_three_minus {a z : ℕ} (ha : 4 ≤ a)
    (heq : (z : ℤ) ^ 2 = (2 : ℤ) ^ a + (-1) * (2 : ℤ) ^ 3 + 1) :
    (a = 4 ∧ z = 3) ∨ (a = 5 ∧ z = 5) ∨ (a = 7 ∧ z = 11) ∨ (a = 15 ∧ z = 181) := by
  have hnat : 2 ^ a = z ^ 2 + 7 := by exact_mod_cast (by push_cast; linarith :
    ((2 ^ a : ℕ) : ℤ) = ((z ^ 2 + 7 : ℕ) : ℤ))
  rcases Nat.two_pow_sub_seven_eq_sq_iff.mp hnat with h | h | h | h | h
  · exfalso; omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

private lemma szalay_mod_three_cases {a b z : ℕ} {δ : ℤ} (ha : Odd a)
    (hcase : (b = 4 ∧ δ = -1) ∨ (b = 5 ∧ δ = 1) ∨ (b = 6 ∧ δ = -1) ∨ (b = 7 ∧ δ = 1))
    (heq : (z : ℤ) ^ 2 = (2 : ℤ) ^ a + δ * (2 : ℤ) ^ b + 1) : False := by
  have hmod3 : ∀ c : ℤ, (z : ℤ) ^ 2 = (2 : ℤ) ^ a + 3 * c → False := fun c hc ↦ by
    rcases ha with ⟨u, rfl⟩
    have h2pow : (2 : ℤ) ^ (2 * u + 1) ≡ 2 [ZMOD 3] := by
      rw [pow_succ, pow_mul]
      simpa using ((by decide : (2 : ℤ) ^ 2 ≡ 1 [ZMOD 3]).pow u).mul_right 2
    have hz_mod : ((z : ℤ) % 3) ^ 2 % 3 = 2 % 3 := ((Int.mod_modEq (z : ℤ) 3).pow 2).trans
      (by rw [hc]; simpa using h2pow.add (Int.modEq_zero_iff_dvd.mpr ⟨c, rfl⟩))
    set r := (z : ℤ) % 3; have : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have : r < 3 := Int.emod_lt_of_pos _ (by omega); interval_cases r <;> norm_num at hz_mod
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hmod3 (-5) (by linarith)
  · exact hmod3 11 (by linarith)
  · exact hmod3 (-21) (by linarith)
  · exact hmod3 43 (by linarith)

private lemma szalay_b_six_plus_impossible {a z : ℕ} (ha : Odd a)
    (heq : (z : ℤ) ^ 2 = (2 : ℤ) ^ a + 1 * (2 : ℤ) ^ 6 + 1) : False := by
  rcases ha with ⟨u, rfl⟩
  have h16 : (2 : ℤ) ^ 4 ≡ 1 [ZMOD 5] := by decide
  have h2pow : (2 : ℤ) ^ (2 * u + 1) ≡ 2 [ZMOD 5] ∨ (2 : ℤ) ^ (2 * u + 1) ≡ 3 [ZMOD 5] := by
    rcases Nat.even_or_odd u with ⟨q, hq⟩ | ⟨q, rfl⟩
    · left; rw [show 2 * u + 1 = 4 * q + 1 by omega, pow_succ, pow_mul]
      simpa using (h16.pow q).mul_right 2
    · right; rw [show 2 * (2 * q + 1) + 1 = 4 * q + 3 by omega, pow_add, pow_mul]
      have h1 := (h16.pow q).mul_right 8; rw [one_pow] at h1
      exact h1.trans (by decide : (1 : ℤ) * 8 ≡ 3 [ZMOD 5])
  have h5c : (5 : ℤ) * 13 ≡ 0 [ZMOD 5] := by decide
  have hz5 : (z : ℤ) ^ 2 = (2 : ℤ) ^ (2 * u + 1) + 5 * 13 := by linarith
  set r := (z : ℤ) % 5; have : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have : r < 5 := Int.emod_lt_of_pos _ (by omega)
  have hsq : r ^ 2 ≡ (2 : ℤ) ^ (2 * u + 1) [ZMOD 5] := by
    have hadd := ((Int.ModEq.refl ((2 : ℤ) ^ (2 * u + 1))).add h5c)
    rw [add_zero, ← hz5] at hadd
    exact ((Int.mod_modEq (z : ℤ) 5).pow 2).trans hadd
  rcases h2pow with h2 | h3
  · have hrm := (hsq.trans h2).eq; interval_cases r <;> norm_num at hrm
  · have hrm := (hsq.trans h3).eq; interval_cases r <;> norm_num at hrm

private lemma szalay_b_four_plus_impossible {a z : ℕ} (ha11 : 11 ≤ a)
    (heq : (z : ℤ) ^ 2 = (2 : ℤ) ^ a + 1 * (2 : ℤ) ^ 4 + 1) : False := by
  have hnat : 2 ^ a + 17 = z ^ 2 := by
    exact_mod_cast (by push_cast; linarith : ((2 ^ a + 17 : ℕ) : ℤ) = ((z ^ 2 : ℕ) : ℤ))
  rcases (Nat.two_pow_add_seventeen_eq_sq_iff a z).mp hnat with h | h | h | h <;> omega

private lemma szalay_b_five_minus_impossible {a z : ℕ} (ha15 : 15 ≤ a)
    (heq : (z : ℤ) ^ 2 = (2 : ℤ) ^ a + (-1) * (2 : ℤ) ^ 5 + 1) : False := by
  have hnat : 2 ^ a = z ^ 2 + 31 := by
    exact_mod_cast (by push_cast; linarith : ((2 ^ a : ℕ) : ℤ) = ((z ^ 2 + 31 : ℕ) : ℤ))
  rcases (Nat.two_pow_sub_thirty_one_eq_sq_iff a z).mp hnat with h | h <;> omega

private lemma szalay_b_seven_minus_impossible {a z : ℕ} (ha23 : 23 ≤ a)
    (heq : (z : ℤ) ^ 2 = (2 : ℤ) ^ a + (-1) * (2 : ℤ) ^ 7 + 1) : False := by
  have hnat : 2 ^ a = z ^ 2 + 127 := by
    exact_mod_cast (by push_cast; linarith : ((2 ^ a : ℕ) : ℤ) = ((z ^ 2 + 127 : ℕ) : ℤ))
  rcases (Nat.two_pow_sub_127_eq_sq_iff a z).mp hnat with h | h <;> omega

private lemma aux_k32_cubic {K d : ℤ} (hK32 : 32 ≤ K) (hd0 : 0 ≤ d) :
    (6 * K + d) + 1 < K * ((6 * K + d) ^ 2 - 32 * K ^ 2) := by
  have hK2 : 1024 ≤ K ^ 2 := by nlinarith
  have hK23 : 32 * K ^ 2 ≤ K ^ 3 := by nlinarith
  have h6K : 6 * K ≤ K ^ 2 := by nlinarith
  have : 0 ≤ (12 * K ^ 2 - 1) * d := mul_nonneg (by linarith) hd0
  have : 0 ≤ K * d ^ 2 := mul_nonneg (by linarith) (sq_nonneg d)
  nlinarith [show K * ((6 * K + d) ^ 2 - 32 * K ^ 2) - (6 * K + d + 1) =
    (4 * K ^ 3 - 6 * K - 1) + (12 * K ^ 2 - 1) * d + K * d ^ 2 by ring]

private lemma odd_sq_sub_two_pow_mod_eight {v m : ℕ} (hv : Odd v) (hm : 3 ≤ m) :
    ((v : ℤ) ^ 2 - (2 : ℤ) ^ m) % 8 = 1 := by
  have hsq : ((v : ℤ) ^ 2) % 8 = 1 := by
    rcases hv with ⟨k, rfl⟩
    rcases Int.even_or_odd (k : ℤ) with ⟨q, hq⟩ | ⟨q, hq⟩
    · have : ((2 * k + 1 : ℕ) : ℤ) ^ 2 = 8 * (2 * q ^ 2 + q) + 1 := by push_cast; rw [hq]; ring
      omega
    · have : ((2 * k + 1 : ℕ) : ℤ) ^ 2 = 8 * (2 * q ^ 2 + 3 * q + 1) + 1 := by
        push_cast; rw [hq]; ring
      omega
  rcases (show (8 : ℤ) ∣ (2 : ℤ) ^ m from
    (by norm_num : (8 : ℤ) = 2 ^ 3) ▸ pow_dvd_pow 2 hm) with ⟨q8, hq8⟩
  omega

private lemma szalay_v_b_ge_seven {b v m : ℕ} {δ ε K : ℤ}
    (hb7 : 7 ≤ b) (hm11 : 11 ≤ m) (hm_le : m ≤ 2 * b + 1) (hv_odd : Odd v)
    (hK : K = (2 : ℤ) ^ (b - 2)) (hm_rel : K * ((v : ℤ) ^ 2 - (2 : ℤ) ^ m) = δ - ε * v)
    (hrhs_abs : |δ - ε * (v : ℤ)| ≤ (v : ℤ) + 1) : False := by
  have hK32 : 32 ≤ K := by
    rw [hK]; simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (by omega : 5 ≤ b - 2)
  have h2m_le : (2 : ℤ) ^ m ≤ 32 * K ^ 2 := by
    have h1 := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (by omega : m ≤ 5 + 2 * (b - 2))
    have h2 : (2 : ℤ) ^ (5 + 2 * (b - 2)) = 32 * K ^ 2 := by
      rw [hK, pow_add, mul_comm 2 (b - 2), pow_mul, show (2 : ℤ) ^ 5 = 32 by norm_num]
    linarith
  have hv_lt : (v : ℤ) < 6 * K := by
    by_contra hge
    have hpos1 : (v : ℤ) + 1 < K * ((v : ℤ) ^ 2 - 32 * K ^ 2) := by
      rw [show (v : ℤ) = 6 * K + ((v : ℤ) - 6 * K) by ring]
      exact aux_k32_cubic hK32 (by linarith)
    have hpos2 := mul_le_mul_of_nonneg_left (by linarith : (v : ℤ) ^ 2 - 32 * K ^ 2 ≤
      (v : ℤ) ^ 2 - (2 : ℤ) ^ m) (by linarith : 0 ≤ K)
    linarith [(le_abs_self (δ - ε * (v : ℤ))).trans hrhs_abs]
  have hdiff_le : |(v : ℤ) ^ 2 - (2 : ℤ) ^ m| ≤ 6 := by
    have hKabs : |K| = K := abs_of_pos (by linarith)
    have h1 : K * |(v : ℤ) ^ 2 - (2 : ℤ) ^ m| < K * 7 := by
      rw [← hKabs, ← abs_mul, hm_rel, hKabs]; exact lt_of_le_of_lt hrhs_abs (by linarith)
    exact Int.lt_add_one_iff.mp (lt_of_mul_lt_mul_left h1 (by linarith))
  have hmod8 := odd_sq_sub_two_pow_mod_eight hv_odd (by omega : 3 ≤ m)
  have hdiff1 : (v : ℤ) ^ 2 - (2 : ℤ) ^ m = 1 := by
    rcases abs_le.mp hdiff_le with ⟨hl, hr⟩; omega
  have hprodN : (v - 1) * (v + 1) = 2 ^ m := by
    rcases hv_odd with ⟨kv, hkv⟩
    have hvm1 : ((v - 1 : ℕ) : ℤ) = (v : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ v)]; norm_num
    have hZ : ((v - 1 : ℕ) : ℤ) * ((v + 1 : ℕ) : ℤ) = (2 : ℤ) ^ m := by
      rw [hvm1]; push_cast; linarith
    exact_mod_cast hZ
  have hv_eq : v = 3 := by
    rcases hv_odd with ⟨kv, hkv⟩
    have hkvN : kv * (kv + 1) = 2 ^ (m - 2) := by
      have hvm : (v - 1) * (v + 1) = 4 * (kv * (kv + 1)) := by
        rw [show v - 1 = 2 * kv by omega, show v + 1 = 2 * (kv + 1) by omega]; ring
      have h2m : 2 ^ m = 4 * 2 ^ (m - 2) := by
        rw [show m = 2 + (m - 2) by omega, pow_add]; norm_num
      exact Nat.mul_left_cancel (by decide : 0 < 4) (by rw [← hvm, hprodN, h2m])
    have hkv1 : 1 ≤ kv := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, zero_mul] at hkvN; exact (by positivity : 0 < 2 ^ (m - 2)).ne hkvN
    obtain ⟨hkv_eq, _⟩ := odd_diff_prod_eq_two_pow hkv1 ⟨0, by omega⟩ (by omega) hkvN
    omega
  subst hv_eq; norm_num at hprodN
  have := Nat.pow_right_injective (by decide : 2 ≤ 2)
    (hprodN.symm.trans (by norm_num : 8 = 2 ^ 3))
  omega

private lemma szalay_v_reduction {a b z : ℕ} {δ : ℤ} (hb : 4 ≤ b) (hba : b < a)
    (hδ : δ = 1 ∨ δ = -1) (heq : (z : ℤ) ^ 2 = (2 : ℤ) ^ a + δ * (2 : ℤ) ^ b + 1) :
    (∃ u : ℕ, 3 ≤ u ∧ a = 2 * u ∧ b = u + 1 ∧ (z : ℤ) = (2 : ℤ) ^ u + δ) ∨
    (δ = 1 ∧ a = 5 ∧ b = 4 ∧ z = 7) ∨ (δ = 1 ∧ a = 9 ∧ b = 4 ∧ z = 23) ∨
    (Odd a ∧ (b = 4 → 11 ≤ a) ∧ (5 ≤ b → 4 * b - 5 ≤ a) ∧ (7 ≤ b → 4 * b + 1 ≤ a)) := by
  rcases odd_z_of_szalay_eq (by omega) (by omega) hδ heq with ⟨t, rfl⟩
  have ht2 : 2 ≤ t := by
    have h2b : (16 : ℤ) ≤ (2 : ℤ) ^ b := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hb
    have h2a : (2 : ℤ) * (2 : ℤ) ^ b ≤ (2 : ℤ) ^ a := by
      simpa [_root_.pow_succ'] using
        pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (by omega : b + 1 ≤ a)
    have heq' : (2 * (t : ℤ) + 1) ^ 2 = (2 : ℤ) ^ a + δ * (2 : ℤ) ^ b + 1 := by
      simpa [Nat.cast_add, Nat.cast_mul] using heq
    rcases hδ with rfl | rfl <;> nlinarith
  have hprod : (t : ℤ) * (t + 1) = (2 : ℤ) ^ (b - 2) * ((2 : ℤ) ^ (a - b) + δ) := by
    have h4 : (2 : ℤ) ^ b = 4 * (2 : ℤ) ^ (b - 2) := by
      rw [show b = 2 + (b - 2) by omega, pow_add]; norm_num
    have ha_eq : (2 : ℤ) ^ a = (2 : ℤ) ^ b * (2 : ℤ) ^ (a - b) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have hsq : ((2 * t + 1 : ℕ) : ℤ) ^ 2 = 4 * ((t : ℤ) * (t + 1)) + 1 := by push_cast; ring
    rw [ha_eq, h4] at heq; linarith
  obtain ⟨v, ε, hv1, hε, hzeq, hrel⟩ : ∃ (v : ℕ) (ε : ℤ), 1 ≤ v ∧ (ε = 1 ∨ ε = -1) ∧
      ((2 * t + 1 : ℕ) : ℤ) = (2 : ℤ) ^ (b - 1) * v + ε ∧
      (2 : ℤ) ^ (b - 2) * v ^ 2 + ε * v - δ = (2 : ℤ) ^ (a - b) := by
    let ε0 : ℤ := if t % 2 = 0 then 1 else -1
    have hε0 : ε0 = 1 ∨ ε0 = -1 := by simp only [ε0]; split_ifs <;> simp
    let s : ℕ := if t % 2 = 0 then t else t + 1
    have hcop_s : IsCoprime ((2 : ℤ) ^ (b - 2)) (2 * (t : ℤ) + 1 - s) :=
      (Int.isCoprime_two_left.mpr
        (by simp only [s]; split_ifs <;> exact ⟨t / 2, by omega⟩)).pow_left
    have hdvd_s : (2 : ℤ) ^ (b - 2) ∣ s := hcop_s.dvd_of_dvd_mul_right ⟨(2 : ℤ) ^ (a - b) + δ,
      by rw [show (s : ℤ) * (2 * (t : ℤ) + 1 - s) = (t : ℤ) * (t + 1) by
        simp only [s]; split_ifs <;> push_cast <;> ring, hprod]⟩
    rcases (Int.natCast_dvd_natCast.mp (by simpa using hdvd_s) : 2 ^ (b - 2) ∣ s) with ⟨v, hv⟩
    have hv1 : 1 ≤ v := by
      by_contra hv0; rw [show v = 0 by omega, mul_zero] at hv
      simp only [s] at hv; split_ifs at hv; omega
    have hzeq : ((2 * t + 1 : ℕ) : ℤ) = (2 : ℤ) ^ (b - 1) * v + ε0 := by
      have h2s : 2 * (s : ℤ) = (2 : ℤ) ^ (b - 1) * v := by exact_mod_cast
        (show 2 * s = 2 ^ (b - 1) * v by
          rw [hv, show b - 1 = 1 + (b - 2) by omega, pow_add]; ring)
      simp only [s, ε0] at h2s ⊢; split_ifs at h2s ⊢ <;> (push_cast at h2s ⊢; linarith)
    refine ⟨v, ε0, hv1, hε0, hzeq, ?_⟩
    have hε2 : ε0 ^ 2 = 1 := by rcases hε0 with h | h <;> rw [h] <;> norm_num
    have hb_split : (2 : ℤ) ^ (b - 1) * (2 : ℤ) ^ (b - 1) = (2 : ℤ) ^ b * (2 : ℤ) ^ (b - 2) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hb1 : 2 * (2 : ℤ) ^ (b - 1) = (2 : ℤ) ^ b := by
      conv_rhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
      ring
    have ha_split : (2 : ℤ) ^ a = (2 : ℤ) ^ b * (2 : ℤ) ^ (a - b) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have hmul : (2 : ℤ) ^ b * ((2 : ℤ) ^ (b - 2) * (v : ℤ) ^ 2 + ε0 * v) =
        (2 : ℤ) ^ b * ((2 : ℤ) ^ (a - b) + δ) := by
      rw [hzeq, ha_split] at heq
      linear_combination heq - (v : ℤ) ^ 2 * hb_split - ε0 * (v : ℤ) * hb1 - hε2
    linarith [mul_left_cancel₀ (by positivity : (2 : ℤ) ^ b ≠ 0) hmul]
  have hv_odd : Odd v := by
    rcases dvd_mul_of_dvd_left (dvd_pow_self (2 : ℤ) (by omega : b - 2 ≠ 0)) ((v : ℤ) ^ 2)
      with ⟨ql, hql⟩
    rcases dvd_pow_self (2 : ℤ) (by omega : a - b ≠ 0) with ⟨qr, hqr⟩
    rw [Nat.odd_iff]; have : 2 * ql + ε * (v : ℤ) - δ = 2 * qr := by linarith
    rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> omega
  by_cases hv_eq1 : v = 1
  · subst hv_eq1; push_cast at hrel
    by_cases hεδ : ε = δ
    · subst hεδ; left
      have := Nat.pow_right_injective (by decide : 2 ≤ 2) (by exact_mod_cast
        (by linarith : (2 : ℤ) ^ (b - 2) = (2 : ℤ) ^ (a - b)) : (2 : ℕ) ^ (b - 2) = 2 ^ (a - b))
      exact ⟨b - 1, by omega, by omega, by omega, by simpa using hzeq⟩
    · have hneg : ε = -δ := by rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> omega
      subst hneg
      have hab1 : a - b = 1 := by
        by_contra hab_ne
        rcases (show (4 : ℤ) ∣ (2 : ℤ) ^ (b - 2) from
          (by norm_num : (4 : ℤ) = 2 ^ 2) ▸ pow_dvd_pow 2 (by omega)) with ⟨ql, hql⟩
        rcases (show (4 : ℤ) ∣ (2 : ℤ) ^ (a - b) from
          (by norm_num : (4 : ℤ) = 2 ^ 2) ▸ pow_dvd_pow 2 (by omega)) with ⟨qr, hqr⟩
        rcases hδ with rfl | rfl <;> omega
      rw [hab1] at hrel
      rcases hδ with rfl | rfl
      · right; left
        have hb4 : b = 4 := by
          have := Nat.pow_right_injective (by decide : 2 ≤ 2) (by exact_mod_cast
            (by linarith : (2 : ℤ) ^ (b - 2) = 4) : (2 : ℕ) ^ (b - 2) = 2 ^ 2)
          omega
        subst hb4; have ha5 : a = 5 := by omega
        subst ha5; norm_num at hzeq; exact ⟨rfl, rfl, rfl, by omega⟩
      · exfalso; linarith [(by positivity : (0 : ℤ) < (2 : ℤ) ^ (b - 2))]
  · have hv3 : 3 ≤ v := by rcases hv_odd with ⟨kv, hkv⟩; omega
    have hK4 : (4 : ℤ) ≤ (2 : ℤ) ^ (b - 2) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (by omega : 2 ≤ b - 2)
    have ha_ge : 2 * b + 1 ≤ a := by
      have hge : (2 : ℤ) ^ (b + 1) ≤ (2 : ℤ) ^ (a - b) := by
        have h1 : (2 : ℤ) ^ (b + 1) = 8 * (2 : ℤ) ^ (b - 2) := by
          rw [show b + 1 = 3 + (b - 2) by omega, pow_add]; norm_num
        have h2 : -(v : ℤ) ≤ ε * v := by rcases hε with rfl | rfl <;> linarith
        have h3 : -1 ≤ -δ := by rcases hδ with rfl | rfl <;> norm_num
        linarith [mul_nonneg (by omega : (0 : ℤ) ≤ (v : ℤ) - 3)
          (by nlinarith : (0 : ℤ) ≤ (2 : ℤ) ^ (b - 2) * ((v : ℤ) + 3) - 1)]
      have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        (by exact_mod_cast hge : 2 ^ (b + 1) ≤ 2 ^ (a - b)); omega
    set m : ℕ := a - 2 * b + 2
    have hm3 : 3 ≤ m := by omega
    have hm_rel : (2 : ℤ) ^ (b - 2) * ((v : ℤ) ^ 2 - (2 : ℤ) ^ m) = δ - ε * v := by
      rw [show a - b = (b - 2) + m by omega, pow_add] at hrel; linarith
    have hrhs_abs : |δ - ε * (v : ℤ)| ≤ (v : ℤ) + 1 := by
      rw [abs_le]
      rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> constructor <;> linarith
    have hm_odd : Odd m := by
      rcases Nat.even_or_odd m with ⟨s2, hs2⟩ | hm_o
      · exfalso
        have h2s4 : (4 : ℤ) ≤ (2 : ℤ) ^ s2 := by
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (by omega : 2 ≤ s2)
        have hv_ne : (v : ℤ) ≠ (2 : ℤ) ^ s2 := by
          intro hvs; rcases hv_odd with ⟨kv, rfl⟩
          rcases dvd_pow_self (2 : ℤ) (by omega : s2 ≠ 0) with ⟨qs, hqs⟩; omega
        have habs1 : 1 ≤ |(v : ℤ) - (2 : ℤ) ^ s2| := Int.one_le_abs (sub_ne_zero.mpr hv_ne)
        have hfac : |(v : ℤ) ^ 2 - (2 : ℤ) ^ m| =
            |(v : ℤ) - (2 : ℤ) ^ s2| * (v + (2 : ℤ) ^ s2) := by
          rw [hs2, pow_add, show (v : ℤ) ^ 2 - (2 : ℤ) ^ s2 * (2 : ℤ) ^ s2 =
            ((v : ℤ) - (2 : ℤ) ^ s2) * (v + (2 : ℤ) ^ s2) by ring,
            abs_mul, abs_of_pos (a := (v : ℤ) + (2 : ℤ) ^ s2) (by omega)]
        have hlhs : 4 * ((v : ℤ) + 4) ≤ |(2 : ℤ) ^ (b - 2) * ((v : ℤ) ^ 2 - (2 : ℤ) ^ m)| := by
          rw [abs_mul, abs_of_pos (by positivity), hfac]
          exact mul_le_mul hK4 (by nlinarith) (by omega) (by positivity)
        rw [hm_rel] at hlhs; linarith
      · exact hm_o
    have ha_odd : Odd a := by rcases hm_odd with ⟨km, hkm⟩; exact ⟨b - 1 + km, by omega⟩
    have hv_diff_ne : (v : ℤ) ^ 2 - (2 : ℤ) ^ m ≠ 0 := by
      intro h0; rcases hv_odd with ⟨kv, rfl⟩
      rcases dvd_pow_self (2 : ℤ) (by omega : m ≠ 0) with ⟨qm, hqm⟩
      have : ((2 * kv + 1 : ℕ) : ℤ) ^ 2 = 4 * ((kv : ℤ) ^ 2 + kv) + 1 := by push_cast; ring
      omega
    have hv_ge_K : (2 : ℤ) ^ (b - 2) - 1 ≤ v := by
      have h1 := Int.one_le_abs hv_diff_ne
      have h2 : (2 : ℤ) ^ (b - 2) ≤ |(2 : ℤ) ^ (b - 2) * ((v : ℤ) ^ 2 - (2 : ℤ) ^ m)| := by
        rw [abs_mul, abs_of_pos (by positivity)]
        nlinarith [(by positivity : (0 : ℤ) < (2 : ℤ) ^ (b - 2))]
      rw [hm_rel] at h2; linarith
    by_cases hb4m3 : b = 4 ∧ m = 3
    · rcases hb4m3 with ⟨rfl, hm_eq3⟩; right; right; left
      have ha9 : a = 9 := by omega
      rw [hm_eq3] at hm_rel; norm_num at hm_rel
      have hv3_eq : v = 3 := by
        by_contra hv_ne3
        have hv5 : (5 : ℤ) ≤ v := by
          rcases hv_odd with ⟨kv, hkv⟩; exact_mod_cast (by omega : 5 ≤ v)
        have : 4 * ((v : ℤ) ^ 2 - 8) ≤ |δ - ε * v| := by rw [← hm_rel, abs_of_pos (by nlinarith)]
        nlinarith
      subst hv3_eq; norm_num at hm_rel
      have hδ1 : δ = 1 ∧ ε = -1 := by
        rcases hδ with rfl | rfl <;> rcases hε with rfl | rfl <;> omega
      rcases hδ1 with ⟨rfl, rfl⟩; norm_num at hzeq; exact ⟨rfl, ha9, rfl, by omega⟩
    · have ha4b5 : 5 ≤ b → 4 * b - 5 ≤ a := fun hb5 ↦ by
        by_contra ha_lt
        have hm_le : m ≤ 2 * b - 5 := by rcases hm_odd with ⟨km, hkm⟩; omega
        set K : ℤ := (2 : ℤ) ^ (b - 2)
        have hK8 : 8 ≤ K := by
          simpa [K] using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (by omega : 3 ≤ b - 2)
        have h2m_le : 2 * (2 : ℤ) ^ m ≤ K ^ 2 := by
          have h1 := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (by omega : m + 1 ≤ 2 * b - 4)
          rwa [_root_.pow_succ', show (2 : ℤ) ^ (2 * b - 4) = K ^ 2 by
            simp only [K, ← pow_mul]; congr 1; omega] at h1
        set d : ℤ := (v : ℤ) - (K - 1)
        have hd0 : 0 ≤ d := by simp [d]; linarith
        have hpos : 2 * ((v : ℤ) + 1) < 2 * (K * ((v : ℤ) ^ 2 - (2 : ℤ) ^ m)) := by
          have hv_eq : (v : ℤ) = K - 1 + d := by simp [d]
          have hdiff : 2 * ((v : ℤ) ^ 2 - (2 : ℤ) ^ m) ≥ 2 * (v : ℤ) ^ 2 - K ^ 2 := by linarith
          have hexp_d : K * (2 * (K - 1 + d) ^ 2 - K ^ 2) - 2 * (K + d) =
              K ^ 2 * (K - 4) + (4 * K * (K - 1) - 2) * d + 2 * K * d ^ 2 := by ring
          nlinarith
        linarith [(le_abs_self (δ - ε * (v : ℤ))).trans hrhs_abs]
      refine Or.inr (Or.inr (Or.inr ⟨ha_odd, fun hb4 ↦ by rcases hm_odd with ⟨km, hkm⟩; omega,
        ha4b5, fun hb7 ↦ ?_⟩))
      by_contra ha_lt; have ha_lo := ha4b5 (by omega)
      exact szalay_v_b_ge_seven hb7 (by omega) (by rcases hm_odd with ⟨km, hkm⟩; omega)
        hv_odd rfl hm_rel hrhs_abs

end SmallB

section PadeElim

private def powBit (a acc : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => acc
  | fuel + 1, n => powBit (a * a) (if n % 2 = 0 then acc else acc * a) fuel (n / 2)

private lemma powBit_eq (a acc : ℕ) :
    ∀ (fuel n : ℕ), n < 2 ^ fuel → powBit a acc fuel n = acc * a ^ n
  | 0, n, hn => by rw [show n = 0 by omega, powBit, pow_zero, mul_one]
  | fuel + 1, n, hn => by
      rw [powBit, powBit_eq (a * a) _ fuel (n / 2) (by rw [_root_.pow_succ'] at hn; omega),
        mul_pow, ← pow_add]
      split_ifs <;> [rw [show n / 2 + n / 2 = n by omega];
        rw [mul_assoc, ← _root_.pow_succ', show n / 2 + n / 2 + 1 = n by omega]]

private def powFast (a b : ℕ) : ℕ := powBit a 1 10 b

private lemma powFast_eq {a b : ℕ} (hb : b < 1024) : powFast a b = a ^ b := by
  simpa [powFast] using powBit_eq a 1 10 b hb

private def chooseFastGo : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | i + 1, n, k, acc => chooseFastGo i n (k + 1) (acc * (n - k) / (k + 1))

private lemma chooseFastGo_eq :
    ∀ (rem n k acc : ℕ), k + rem ≤ n → acc = Nat.choose n k →
      chooseFastGo rem n k acc = Nat.choose n (k + rem)
  | 0, n, k, acc, _, hacc => by simpa [chooseFastGo] using hacc
  | rem + 1, n, k, acc, hle, hacc => by
      have hstep : Nat.choose n k * (n - k) = Nat.choose n (k + 1) * (k + 1) := by
        have := Nat.choose_succ_right_eq n k; linarith
      have hnext : acc * (n - k) / (k + 1) = Nat.choose n (k + 1) := by
        rw [hacc, hstep]; exact Nat.mul_div_cancel _ (Nat.succ_pos k)
      rw [chooseFastGo, chooseFastGo_eq rem n (k + 1) _ (by omega) hnext,
        show k + 1 + rem = k + (rem + 1) by omega]

private def chooseFast (n k : ℕ) : ℕ := chooseFastGo k n 0 1

private lemma chooseFast_eq {n k : ℕ} (hk : k ≤ n) : chooseFast n k = Nat.choose n k := by
  simpa [chooseFast] using chooseFastGo_eq k n 0 1 (by omega) (by simp)

private lemma factorization_two_choose_le_of_mod {n k V : ℕ} (hkn : k ≤ n)
    (hmod : chooseFast n k % 2 ^ (V + 1) ≠ 0) : (Nat.choose n k).factorization 2 ≤ V := by
  rw [chooseFast_eq hkn] at hmod
  have hndvd : ¬ 2 ^ (V + 1) ∣ Nat.choose n k := fun hd ↦ hmod (Nat.mod_eq_zero_of_dvd hd)
  by_contra hgt
  exact hndvd ((Nat.prime_two.pow_dvd_iff_le_factorization
    (Nat.choose_pos hkn).ne').mpr (by omega))

private lemma szalay_pade_elim_of_dvd {u v b v0 a z : ℕ} {δ : ℤ}
    (hu : 1 ≤ u) (_hv : 1 ≤ v) (hb : 8 ≤ b) (hVb : v0 + 2 ≤ b)
    (hlo : 4 * b + 1 ≤ a) (hhi : a + 2 * v0 + 1 ≤ (u + v + 1) * (b - 2))
    (hδ : δ = 1 ∨ δ = -1) (heq : (z : ℤ) ^ 2 = (2 : ℤ) ^ a + δ * (2 : ℤ) ^ b + 1)
    (hC_dvd : 2 ^ v0 ∣ Nat.choose (u + v) v) (hC_ndvd : ¬ 2 ^ (v0 + 1) ∣ Nat.choose (u + v) v)
    (hP_lt :
      ((HalfIntegerPade.padeP u v).eval (-δ * (2 : ℤ) ^ (b - 2))).natAbs < 2 ^ (a + v0 - 2))
    (hQ_lt : 9 * ((HalfIntegerPade.padeQ u v).eval (-δ * (2 : ℤ) ^ (b - 2))).natAbs ^ 2 <
      2 ^ (a + 2 * v0 - 1)) : False := by
  set y : ℤ := -δ * (2 : ℤ) ^ (b - 2)
  have hy_dvd : (2 : ℤ) ^ v0 ∣ y :=
    dvd_mul_of_dvd_right (pow_dvd_pow (2 : ℤ) (by omega : v0 ≤ b - 2)) (-δ)
  have hQ_congr := HalfIntegerPade.two_pow_sub_one_dvd_padeQ_sub_choose (n2 := v) hu hy_dvd
  have hC_dvdZ : (2 : ℤ) ^ v0 ∣ (Nat.choose (u + v) v : ℤ) := Int.natCast_dvd_natCast.mpr hC_dvd
  have hC_ndvdZ : ¬ (2 : ℤ) ^ (v0 + 1) ∣ (Nat.choose (u + v) v : ℤ) := fun hd ↦
    hC_ndvd (Int.natCast_dvd_natCast.mp hd)
  have hQ_dvd : (2 : ℤ) ^ v0 ∣ (HalfIntegerPade.padeQ u v).eval y := by
    simpa using dvd_add
      (dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : v0 ≤ v0 + 1)) hQ_congr) hC_dvdZ
  have hQ_ndvd : ¬ (2 : ℤ) ^ (v0 + 1) ∣ (HalfIntegerPade.padeQ u v).eval y := fun hd ↦
    hC_ndvdZ (by simpa using dvd_sub hd hQ_congr)
  have hy_pow_dvd : (2 : ℤ) ^ ((u + v + 1) * (b - 2)) ∣ y ^ (u + v + 1) := by
    have : y ^ (u + v + 1) = (-δ) ^ (u + v + 1) * (2 : ℤ) ^ ((u + v + 1) * (b - 2)) := by
      simp only [y, mul_pow, ← pow_mul]; ring
    rw [this]; exact dvd_mul_left _ _
  have hR_dvd : (2 : ℤ) ^ (a + 2 * v0 + 1) ∣ ((HalfIntegerPade.padeP u v).eval y) ^ 2 -
      (1 - 4 * y) * ((HalfIntegerPade.padeQ u v).eval y) ^ 2 :=
    dvd_trans (pow_dvd_pow (2 : ℤ) hhi)
      (dvd_trans hy_pow_dvd (HalfIntegerPade.pow_dvd_eval_pade_rem (n2 := v) hu y))
  exact HalfIntegerPade.trinomial_sq_elim_of_pade_bounds (by omega) hlo hδ heq hQ_dvd hQ_ndvd
    hR_dvd hP_lt hQ_lt

private def checkAlgPade (u v b v0 lo hi : ℕ) : Bool :=
  let y : ℤ := (powFast 2 (b - 2) : ℤ)
  let c := chooseFast (u + v) v
  decide (1 ≤ u ∧ 1 ≤ v ∧ 8 ≤ b ∧ v0 + 2 ≤ b ∧ 4 * b + 1 ≤ lo ∧ lo ≤ hi ∧
    hi + 2 * v0 + 1 ≤ (u + v + 1) * (b - 2) ∧ hi + 2 * v0 - 1 < 1024 ∧
    c % powFast 2 v0 = 0 ∧ c % powFast 2 (v0 + 1) ≠ 0 ∧
    (HalfIntegerPade.evalPFast u v y).natAbs < powFast 2 (lo + v0 - 2) ∧
    (HalfIntegerPade.evalPFast u v (-y)).natAbs < powFast 2 (lo + v0 - 2) ∧
    9 * (HalfIntegerPade.evalQFast u v y).natAbs ^ 2 < powFast 2 (lo + 2 * v0 - 1) ∧
    9 * (HalfIntegerPade.evalQFast u v (-y)).natAbs ^ 2 < powFast 2 (lo + 2 * v0 - 1))

private lemma false_of_checkAlgPade {u v b v0 lo hi a z : ℕ} {δ : ℤ}
    (ha_lo : lo ≤ a) (ha_hi : a ≤ hi) (hδ : δ = 1 ∨ δ = -1)
    (heq : (z : ℤ) ^ 2 = (2 : ℤ) ^ a + δ * (2 : ℤ) ^ b + 1)
    (hw : checkAlgPade u v b v0 lo hi = true) : False := by
  simp only [checkAlgPade, decide_eq_true_eq] at hw
  rcases hw with ⟨hu1, hv1, hb8, hVb, h4b, hle, hhi, h1024, hc0, hc1, hpP, hpN, hqP, hqN⟩
  rw [powFast_eq (by omega), chooseFast_eq (by omega)] at hc0
  rw [powFast_eq (by omega), chooseFast_eq (by omega)] at hc1
  rw [powFast_eq (by omega), powFast_eq (by omega), HalfIntegerPade.evalPFast_eq] at hpP hpN
  rw [powFast_eq (by omega), powFast_eq (by omega), HalfIntegerPade.evalQFast_eq] at hqP hqN
  refine szalay_pade_elim_of_dvd hu1 hv1 hb8 hVb (by omega) (by omega) hδ heq
    (Nat.dvd_of_mod_eq_zero hc0) (fun hd ↦ hc1 (Nat.mod_eq_zero_of_dvd hd)) ?_ ?_
  · rcases hδ with rfl | rfl
    · simpa using lt_of_lt_of_le hpN (Nat.pow_le_pow_right (by norm_num) (by omega))
    · simpa using lt_of_lt_of_le hpP (Nat.pow_le_pow_right (by norm_num) (by omega))
  · rcases hδ with rfl | rfl
    · simpa using lt_of_lt_of_le hqN (Nat.pow_le_pow_right (by norm_num) (by omega))
    · simpa using lt_of_lt_of_le hqP (Nat.pow_le_pow_right (by norm_num) (by omega))

private def b8Tuples : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(4,1,0,33,35), (5,1,1,36,39), (6,2,2,41,49), (7,2,2,50,55), (7,3,3,56,59), (8,2,0,60,65),
   (9,3,2,66,73), (10,3,1,74,81), (11,3,2,82,85), (12,4,2,86,97), (14,4,2,98,109),
   (15,5,4,110,117), (16,5,0,118,131), (19,6,2,132,151), (21,7,3,152,167), (24,8,2,168,193),
   (27,9,4,194,213), (30,10,4,214,237), (33,11,2,238,265), (38,12,2,266,301),
   (43,14,3,302,341), (48,16,2,342,385)]

private def b9Tuples : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(4,1,0,37,41), (5,1,1,42,46), (6,2,2,47,58), (7,2,2,59,65), (8,2,0,66,76), (9,3,2,77,86),
   (11,3,2,87,100), (12,4,2,101,114), (14,5,2,115,135), (17,5,1,136,158), (19,7,3,159,182),
   (23,7,3,183,210), (26,9,2,211,247), (31,10,4,248,285)]

private def b10Tuples : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(4,1,0,41,47), (5,1,1,48,53), (6,2,2,54,67), (7,3,3,68,81), (9,3,2,82,99), (10,4,0,100,119),
   (13,5,3,120,145), (16,5,0,146,175), (19,7,3,176,209), (23,8,0,210,255)]

private lemma b8_tuples_ok :
    b8Tuples.all (fun t ↦ checkAlgPade t.1 t.2.1 8 t.2.2.1 t.2.2.2.1 t.2.2.2.2) = true := by
  let f : ℕ × ℕ × ℕ × ℕ × ℕ → Bool := fun t ↦ checkAlgPade t.1 t.2.1 8 t.2.2.1 t.2.2.2.1 t.2.2.2.2
  have h1 : (b8Tuples.take 8).all f = true := by decide
  have h2 : ((b8Tuples.drop 8).take 7).all f = true := by decide
  have h3 : (b8Tuples.drop 15).all f = true := by decide
  rw [← List.take_append_drop 8 b8Tuples, List.all_append, h1, Bool.true_and,
    ← List.take_append_drop 7 (b8Tuples.drop 8), List.all_append, h2, List.drop_drop, h3]; rfl

private lemma b9_tuples_ok :
    b9Tuples.all (fun t ↦ checkAlgPade t.1 t.2.1 9 t.2.2.1 t.2.2.2.1 t.2.2.2.2) = true := by
  let f : ℕ × ℕ × ℕ × ℕ × ℕ → Bool := fun t ↦ checkAlgPade t.1 t.2.1 9 t.2.2.1 t.2.2.2.1 t.2.2.2.2
  have h1 : (b9Tuples.take 7).all f = true := by decide
  have h2 : (b9Tuples.drop 7).all f = true := by decide
  rw [← List.take_append_drop 7 b9Tuples, List.all_append, h1, h2]; rfl

private lemma b10_tuples_ok :
    b10Tuples.all (fun t ↦ checkAlgPade t.1 t.2.1 10 t.2.2.1 t.2.2.2.1 t.2.2.2.2) = true := by
  decide

private lemma mem_interval_of_odd_chain {a : ℕ} (ha : Odd a) :
    ∀ (L : List (ℕ × ℕ × ℕ × ℕ × ℕ)), L ≠ [] →
      L.IsChain (fun p q ↦ q.2.2.2.1 ≤ p.2.2.2.2 + 1 ∨
        (p.2.2.2.2 % 2 = 1 ∧ q.2.2.2.1 ≤ p.2.2.2.2 + 2)) →
      L.head!.2.2.2.1 ≤ a → a ≤ L.getLast!.2.2.2.2 →
      ∃ t ∈ L, t.2.2.2.1 ≤ a ∧ a ≤ t.2.2.2.2
  | [], hne, _, _, _ => absurd rfl hne
  | [p], _, _, hlo, hhi => ⟨p, by simp, hlo, hhi⟩
  | p :: q :: rest, _, hch, hlo, hhi => by
      have hpair := (List.isChain_cons_cons.mp hch).1
      rcases le_or_gt a p.2.2.2.2 with hle | hgt
      · exact ⟨p, by simp, hlo, hle⟩
      · have hqlo : q.2.2.2.1 ≤ a := by
          rcases ha with ⟨k, rfl⟩; rcases hpair with h1 | ⟨hodd, h2⟩ <;> omega
        rw [show (p :: q :: rest).getLast! = (q :: rest).getLast! by simp] at hhi
        obtain ⟨t, ht, ht1, ht2⟩ := mem_interval_of_odd_chain ha (q :: rest) (by simp)
          (List.isChain_cons_cons.mp hch).2 (by simp only [List.head!_cons]; exact hqlo) hhi
        exact ⟨t, by simp [ht], ht1, ht2⟩

private lemma b_small_tuples_elim {b lo hi a z : ℕ} {δ : ℤ} (ha : Odd a)
    (ts : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (hne : ts ≠ [])
    (hch : ts.IsChain (fun p q ↦ q.2.2.2.1 ≤ p.2.2.2.2 + 1 ∨
      (p.2.2.2.2 % 2 = 1 ∧ q.2.2.2.1 ≤ p.2.2.2.2 + 2)))
    (hok : ts.all (fun t ↦ checkAlgPade t.1 t.2.1 b t.2.2.1 t.2.2.2.1 t.2.2.2.2) = true)
    (hhd : ts.head!.2.2.2.1 ≤ lo) (hlast : hi ≤ ts.getLast!.2.2.2.2) (hlo : lo ≤ a)
    (hhi : a ≤ hi) (hδ : δ = 1 ∨ δ = -1) (heq : (z : ℤ) ^ 2 = (2 : ℤ) ^ a + δ * (2 : ℤ) ^ b + 1) :
    False := by
  obtain ⟨t, ht, ht1, ht2⟩ :=
    mem_interval_of_odd_chain ha ts hne hch (hhd.trans hlo) (hhi.trans hlast)
  exact false_of_checkAlgPade ht1 ht2 hδ heq ((List.all_eq_true.mp hok) t ht)

private def checkBridge (u v v0 eP eQ : ℕ) : Bool :=
  let c := chooseFast (u + v) v
  decide (1 ≤ u ∧ 1 ≤ v ∧ v0 ≤ 9 ∧ eP < 1024 ∧ eQ < 1024 ∧
    c % powFast 2 v0 = 0 ∧ c % powFast 2 (v0 + 1) ≠ 0 ∧
    HalfIntegerPade.absSumPFast u v 512 < powFast 2 eP ∧
    9 * HalfIntegerPade.absSumQFast u v 512 ^ 2 < powFast 2 eQ)

private lemma false_of_checkBridge {u v v0 eP eQ b a z : ℕ} {δ : ℤ}
    (hb : 11 ≤ b) (hlo4 : 4 * b + 1 ≤ a) (hloP : eP + u * (b - 11) + 2 ≤ a + v0)
    (hloQ : eQ + 2 * v * (b - 11) + 1 ≤ a + 2 * v0)
    (hhi : a + 2 * v0 + 1 ≤ (u + v + 1) * (b - 2)) (hδ : δ = 1 ∨ δ = -1)
    (heq : (z : ℤ) ^ 2 = (2 : ℤ) ^ a + δ * (2 : ℤ) ^ b + 1)
    (hw : checkBridge u v v0 eP eQ = true) : False := by
  simp only [checkBridge, decide_eq_true_eq] at hw
  rcases hw with ⟨hu1, hv1, hv0_le, heP, heQ, hc0, hc1, hpS, hqS⟩
  rw [powFast_eq (by omega)] at hc0; rw [powFast_eq (by omega)] at hc1
  rw [powFast_eq heP] at hpS; rw [powFast_eq heQ] at hqS; rw [chooseFast_eq (by omega)] at hc0 hc1
  set y : ℤ := -δ * (2 : ℤ) ^ (b - 2)
  have hy_abs : y.natAbs = 512 * 2 ^ (b - 11) := by
    have hneg : (-δ).natAbs = 1 := by rcases hδ with rfl | rfl <;> decide
    rw [Int.natAbs_mul, hneg, one_mul, Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by rfl,
      show b - 2 = 9 + (b - 11) by omega, pow_add, show 2 ^ 9 = 512 by norm_num]
  have hs1 : 1 ≤ 2 ^ (b - 11) := Nat.one_le_two_pow
  have hP_lt : ((HalfIntegerPade.padeP u v).eval y).natAbs < 2 ^ (a + v0 - 2) := by
    have h1 := HalfIntegerPade.natAbs_eval_padeP_mul_le (n1 := u) (n2 := v) hs1 hy_abs
    have h2 : HalfIntegerPade.absSumPFast u v 512 * (2 ^ (b - 11)) ^ u <
        2 ^ (eP + u * (b - 11)) := by
      rw [pow_add, ← pow_mul, mul_comm (b - 11) u]
      exact Nat.mul_lt_mul_of_pos_right hpS (by positivity)
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hQ_lt : 9 * ((HalfIntegerPade.padeQ u v).eval y).natAbs ^ 2 < 2 ^ (a + 2 * v0 - 1) := by
    have h1 := HalfIntegerPade.natAbs_eval_padeQ_mul_le (n1 := u) (n2 := v) hs1 hy_abs
    have hsq : 9 * ((HalfIntegerPade.padeQ u v).eval y).natAbs ^ 2 ≤
        9 * HalfIntegerPade.absSumQFast u v 512 ^ 2 * (2 ^ (b - 11)) ^ (2 * v) := by
      calc 9 * ((HalfIntegerPade.padeQ u v).eval y).natAbs ^ 2
          ≤ 9 * (HalfIntegerPade.absSumQFast u v 512 * (2 ^ (b - 11)) ^ v) ^ 2 :=
            Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left h1 2)
        _ = 9 * HalfIntegerPade.absSumQFast u v 512 ^ 2 * (2 ^ (b - 11)) ^ (2 * v) := by
            rw [mul_pow, ← pow_mul, mul_comm v 2]; ring
    have h2 : 9 * HalfIntegerPade.absSumQFast u v 512 ^ 2 * (2 ^ (b - 11)) ^ (2 * v) <
        2 ^ (eQ + 2 * v * (b - 11)) := by
      rw [pow_add, ← pow_mul, mul_comm (b - 11) (2 * v)]
      exact Nat.mul_lt_mul_of_pos_right hqS (by positivity)
    exact lt_of_le_of_lt hsq (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) (by omega)))
  exact szalay_pade_elim_of_dvd hu1 hv1 (by omega) (by omega) hlo4 hhi hδ heq
    (Nat.dvd_of_mod_eq_zero hc0) (fun hd ↦ hc1 (Nat.mod_eq_zero_of_dvd hd)) hP_lt hQ_lt

private lemma pade_symbolic_bridge_elim {b a z : ℕ} {δ : ℤ} (hb : 11 ≤ b) (ha_odd : Odd a)
    (hlo : 4 * b + 1 ≤ a) (hhi : a ≤ (3 * b - 2) * 8 + 8) (hδ : δ = 1 ∨ δ = -1)
    (heq : (z : ℤ) ^ 2 = (2 : ℤ) ^ a + δ * (2 : ℤ) ^ b + 1) : False := by
  set d := b - 11; have hbm2 : b - 2 = d + 9 := by omega
  have chk : ∀ {u v v0 eP eQ : ℕ}, eP + u * d + 2 ≤ a + v0 → eQ + 2 * v * d + 1 ≤ a + 2 * v0 →
      a + 2 * v0 + 1 ≤ (u + v + 1) * (d + 9) → checkBridge u v v0 eP eQ = true → False :=
    fun h1 h2 h3 hw ↦ false_of_checkBridge hb hlo h1 h2 (by rw [hbm2]; exact h3) hδ heq hw
  rcases (by omega :
      a ≤ 6 * d + 53 ∨ (6 * d + 54 ≤ a ∧ a ≤ 8 * d + 71) ∨
      (8 * d + 72 ≤ a ∧ a ≤ 10 * d + 85) ∨ (10 * d + 86 ≤ a ∧ a ≤ 12 * d + 107) ∨
      (12 * d + 108 ≤ a ∧ a ≤ 15 * d + 134) ∨ (15 * d + 135 ≤ a ∧ a ≤ 19 * d + 164) ∨
      (19 * d + 165 ≤ a ∧ a ≤ 23 * d + 206) ∨ (23 * d + 207 ≤ a ∧ a ≤ 28 * d + 249) ∨
      (28 * d + 250 ≤ a)) with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact chk (by omega) (by omega) (by omega) (by decide : checkBridge 4 1 0 39 29 = true)
  · have h55 : 4 * d + 55 ≤ a := by
      by_cases hd0 : d = 0
      · rcases ha_odd with ⟨u, rfl⟩; omega
      · omega
    exact chk (by omega) (by omega) (by omega) (by decide : checkBridge 5 2 0 49 54 = true)
  · exact chk (by omega) (by omega) (by omega) (by decide : checkBridge 7 2 2 69 56 = true)
  · exact chk (by omega) (by omega) (by omega) (by decide : checkBridge 8 3 0 79 81 = true)
  · exact chk (by omega) (by omega) (by omega) (by decide : checkBridge 10 4 0 98 106 = true)
  · exact chk (by omega) (by omega) (by omega) (by decide : checkBridge 13 5 3 128 134 = true)
  · exact chk (by omega) (by omega) (by omega) (by decide : checkBridge 16 6 0 158 161 = true)
  · exact chk (by omega) (by omega) (by omega) (by decide : checkBridge 20 7 1 199 190 = true)
  · exact chk (by omega) (by omega) (by omega) (by decide : checkBridge 25 9 3 249 243 = true)

private lemma pade_three_mul_interval {m b V a z : ℕ} {δ : ℤ}
    (hm : 2 ≤ m) (hb : 8 ≤ b) (hVb : V + 2 ≤ b) (hδ : δ = 1 ∨ δ = -1)
    (heq : (z : ℤ) ^ 2 = (2 : ℤ) ^ a + δ * (2 : ℤ) ^ b + 1)
    (hv0 : (Nat.choose (4 * m) m).factorization 2 ≤ V)
    (hlo : (3 * b - 2) * m + 8 ≤ a) (hhi : a ≤ (4 * b - 8) * m + b - 3 - 2 * V) : False := by
  have hm1 : 1 ≤ m := by omega
  set v0 := (Nat.choose (4 * m) m).factorization 2
  have hC_pos : 0 < Nat.choose (4 * m) m := Nat.choose_pos (by omega)
  have h4b : 4 * b + 1 ≤ a := by have := Nat.mul_le_mul_left (3 * b - 2) hm; omega
  have hhi' : a + 2 * v0 + 1 ≤ (3 * m + m + 1) * (b - 2) := by
    have : 24 ≤ (4 * b - 8) * m := le_trans (by omega) (Nat.le_mul_of_pos_right _ hm1)
    have hexp : (3 * m + m + 1) * (b - 2) + 2 = (4 * b - 8) * m + b := by
      zify [show 2 ≤ b by omega, show 8 ≤ 4 * b by omega]; ring
    omega
  set y : ℤ := -δ * (2 : ℤ) ^ (b - 2)
  have hy_abs : y.natAbs = 2 ^ (b - 2) := by
    have hneg : (-δ).natAbs = 1 := by rcases hδ with rfl | rfl <;> decide
    rw [Int.natAbs_mul, hneg, one_mul, Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by rfl]
  have hP_lt : ((HalfIntegerPade.padeP (3 * m) m).eval y).natAbs < 2 ^ (a + v0 - 2) :=
    lt_of_lt_of_le (HalfIntegerPade.natAbs_eval_padeP_three_mul_lt hm1 hb hy_abs)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hQ_lt :
      9 * ((HalfIntegerPade.padeQ (3 * m) m).eval y).natAbs ^ 2 < 2 ^ (a + 2 * v0 - 1) := by
    have : (2 * b + 6) * m ≤ (3 * b - 2) * m := Nat.mul_le_mul_right m (by omega)
    exact lt_of_lt_of_le (HalfIntegerPade.nine_mul_sq_eval_padeQ_three_mul_lt hm1 hb hy_abs)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  exact szalay_pade_elim_of_dvd (u := 3 * m) (v := m) (by omega) hm1 hb (by omega) h4b hhi' hδ heq
    (by simpa [show 3 * m + m = 4 * m by omega] using Nat.ordProj_dvd (Nat.choose (4 * m) m) 2)
    (by simpa [show 3 * m + m = 4 * m by omega] using
      Nat.pow_succ_factorization_not_dvd hC_pos.ne' (by decide)) hP_lt hQ_lt

private def smallCycleVs1 : List ℕ := [8, 9, 10, 11, 12, 13, 14, 15, 16, 17]

private def smallCycleVs2 : List ℕ := [18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

private def smallCycleVs3 : List ℕ := [28, 30, 32, 33, 34, 35, 36, 38, 40]

private def smallCycleVs4 : List ℕ := [43, 44, 45, 46, 47, 48, 49, 50, 51]

private def smallCycleVs5 : List ℕ := [52, 54, 55, 56, 59, 60, 64]

private def smallCycleVs : List ℕ :=
  smallCycleVs1 ++ smallCycleVs2 ++ smallCycleVs3 ++ smallCycleVs4 ++ smallCycleVs5

private lemma smallCycleVs_v2_le :
    smallCycleVs.all (fun v ↦
      decide (2 ≤ v ∧ chooseFast (4 * v) v % (if v = 21 then 128 else 32) ≠ 0)) = true := by
  let p : ℕ → Bool := fun v ↦
    decide (2 ≤ v ∧ chooseFast (4 * v) v % (if v = 21 then 128 else 32) ≠ 0)
  have h1 : smallCycleVs1.all p = true := by decide
  have h2 : smallCycleVs2.all p = true := by decide
  have h3 : smallCycleVs3.all p = true := by decide
  have h4 : smallCycleVs4.all p = true := by decide
  have h5 : smallCycleVs5.all p = true := by decide
  simpa [p, smallCycleVs, List.all_append] using And.intro h1 (And.intro h2 (And.intro h3
    (And.intro h4 h5)))

private lemma factorization_two_choose_four_mul_le {v : ℕ} (hv : v ∈ smallCycleVs) :
    2 ≤ v ∧ (Nat.choose (4 * v) v).factorization 2 ≤ (if v = 21 then 6 else 4) := by
  have h1 := (List.all_eq_true.mp smallCycleVs_v2_le) v hv
  simp only [decide_eq_true_eq] at h1
  refine ⟨h1.1, factorization_two_choose_le_of_mod (by omega) ?_⟩
  split_ifs <;> simp_all

private lemma pade_three_mul_of_mem {b r v a z : ℕ} {δ : ℤ}
    (hb : 8 ≤ b) (hδ : δ = 1 ∨ δ = -1)
    (heq : (z : ℤ) ^ 2 = (2 : ℤ) ^ a + δ * (2 : ℤ) ^ b + 1)
    (hv : v ∈ smallCycleVs) (hv21 : r = 0 ∨ v ≠ 21) (hlo : (3 * b - 2) * (2 ^ r * v) + 8 ≤ a)
    (hhi : a ≤ (4 * b - 8) * (2 ^ r * v) + b - (if v = 21 then 15 else 11)) : False := by
  obtain ⟨hv2, hv0⟩ := factorization_two_choose_four_mul_le hv
  have hdy : (Nat.choose (4 * (2 ^ r * v)) (2 ^ r * v)).factorization 2 =
      (Nat.choose (4 * v) v).factorization 2 := by
    rw [show 4 * (2 ^ r * v) = 2 ^ r * (4 * v) by ring]
    exact HalfIntegerPade.factorization_two_choose_two_pow_mul r (4 * v) v
  have hm2 : 2 ≤ 2 ^ r * v := le_trans hv2 (Nat.le_mul_of_pos_left v (Nat.two_pow_pos r))
  by_cases hveq : v = 21
  · subst hveq; obtain rfl : r = 0 := hv21.resolve_right (by simp)
    exact pade_three_mul_interval (V := 6) hm2 hb (by omega) hδ heq
      (by rw [hdy]; simpa using hv0) hlo (by simp only [↓reduceIte] at hhi; omega)
  · exact pade_three_mul_interval (V := 4) hm2 hb (by omega) hδ heq
      (by rw [hdy]; simpa [hveq] using hv0) hlo (by simp only [hveq, ↓reduceIte] at hhi; omega)

private lemma pade_three_mul_chain_aux {b a z : ℕ} {δ : ℤ}
    (hb : 8 ≤ b) (hδ : δ = 1 ∨ δ = -1)
    (heq : (z : ℤ) ^ 2 = (2 : ℤ) ^ a + δ * (2 : ℤ) ^ b + 1) :
    ∀ (v0 : ℕ) (L : List ℕ), L ≠ [] → (∀ v ∈ L, v ∈ smallCycleVs) →
      (3 * b - 2) * v0 + 8 ≤ a → L.headI = v0 →
      L.IsChain (fun v₁ v₂ ↦
        (3 * b - 2) * v₂ + 8 ≤ (4 * b - 8) * v₁ + b - (if v₁ = 21 then 14 else 10)) →
      a ≤ (4 * b - 8) * L.getLastI + b - (if L.getLastI = 21 then 15 else 11) → False
  | _, [], hne, _, _, _, _, _ => absurd rfl hne
  | _, [v], _, hmem, hlo, hhd, _, hhi => by
      simp only [List.headI_cons, List.getLastI_eq_getLast?_getD, List.getLast?_singleton,
        Option.getD_some] at hhd hhi; subst hhd
      exact pade_three_mul_of_mem hb hδ heq (hmem v (by simp)) (Or.inl rfl) (by simpa) (by simpa)
  | _, v₁ :: v₂ :: rest, _, hmem, hlo, hhd, hch, hhi => by
      simp only [List.headI_cons] at hhd; subst hhd
      have hpair := (List.isChain_cons_cons.mp hch).1
      rw [show (v₁ :: v₂ :: rest).getLastI = (v₂ :: rest).getLastI by
        simp [List.getLastI_eq_getLast?_getD, List.getLast?_cons_cons]] at hhi
      rcases le_or_gt ((3 * b - 2) * v₂ + 8) a with hlo2 | hhi1
      · exact pade_three_mul_chain_aux hb hδ heq v₂ (v₂ :: rest) (by simp)
          (fun w hw ↦ hmem w (by simp [hw])) hlo2 rfl (List.isChain_cons_cons.mp hch).2 hhi
      · exact pade_three_mul_of_mem hb hδ heq (hmem v₁ (by simp)) (Or.inl rfl)
          (by simpa using hlo) (by simp only [pow_zero, one_mul]; split_ifs at hpair ⊢ <;> omega)

private lemma pade_three_mul_cycle_r {b a z : ℕ} {δ : ℤ}
    (hb : 8 ≤ b) (hδ : δ = 1 ∨ δ = -1)
    (heq : (z : ℤ) ^ 2 = (2 : ℤ) ^ a + δ * (2 : ℤ) ^ b + 1) :
    ∀ r : ℕ, (3 * b - 2) * (2 ^ r * 32) + 8 ≤ a →
      a ≤ (4 * b - 8) * (2 ^ r * 64) + b - 11 → False := by
  let cyc : List ℕ :=
    [32, 33, 34, 35, 36, 38, 40, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 59, 60, 64]
  have hcyc_mem : ∀ v ∈ cyc, v ∈ smallCycleVs ∧ v ≠ 21 := by decide
  have hcyc_ch : cyc.IsChain (fun v₁ v₂ ↦ 22 * v₂ + 14 ≤ 24 * v₁ ∧ 3 * v₂ ≤ 4 * v₁) := by decide
  have hchain_r : ∀ (r : ℕ) (v0 : ℕ) (L : List ℕ), L ≠ [] →
      (∀ v ∈ L, v ∈ smallCycleVs ∧ v ≠ 21) → L.headI = v0 →
      L.IsChain (fun v₁ v₂ ↦ 22 * v₂ + 14 ≤ 24 * v₁ ∧ 3 * v₂ ≤ 4 * v₁) →
      (3 * b - 2) * (2 ^ r * v0) + 8 ≤ a →
      a ≤ (4 * b - 8) * (2 ^ r * L.getLastI) + b - 11 → False := by
    intro r v0 L; induction L generalizing v0 with
    | nil => intro hne; exact absurd rfl hne
    | cons v₁ rest ih =>
        intro _ hmem hhd hch hlo hhi
        rcases rest with _ | ⟨v₂, tail⟩
        · simp only [List.headI_cons, List.getLastI_eq_getLast?_getD, List.getLast?_singleton,
            Option.getD_some] at hhd hhi; subst hhd
          exact pade_three_mul_of_mem hb hδ heq (hmem v₁ (by simp)).1
            (Or.inr (hmem v₁ (by simp)).2) hlo (by simpa [(hmem v₁ (by simp)).2] using hhi)
        · simp only [List.headI_cons] at hhd; subst hhd
          have hpair := (List.isChain_cons_cons.mp hch).1
          rw [show (v₁ :: v₂ :: tail).getLastI = (v₂ :: tail).getLastI by
            simp [List.getLastI_eq_getLast?_getD, List.getLast?_cons_cons]] at hhi
          rcases le_or_gt ((3 * b - 2) * (2 ^ r * v₂) + 8) a with hlo2 | hhi1
          · exact ih v₂ (by simp) (fun w hw ↦ hmem w (by simp [hw])) rfl
              (List.isChain_cons_cons.mp hch).2 hlo2 hhi
          · have hgap : (3 * b - 2) * (2 ^ r * v₂) + 8 ≤
                (4 * b - 8) * (2 ^ r * v₁) + b - 10 := by
              have h1z : (14 : ℤ) ≤
                  ((4 * (b : ℤ) - 8) * v₁ - (3 * (b : ℤ) - 2) * v₂) * (2 : ℤ) ^ r := by
                have hdiff : ((4 * (b : ℤ) - 8) * v₁ - (3 * (b : ℤ) - 2) * v₂) -
                    (24 * (v₁ : ℤ) - 22 * v₂) = ((b : ℤ) - 8) * (4 * v₁ - 3 * v₂) := by ring
                have hmul0 : 0 ≤ ((b : ℤ) - 8) * (4 * (v₁ : ℤ) - 3 * v₂) :=
                  mul_nonneg (by omega) (by exact_mod_cast (by omega : 0 ≤ 4 * (v₁ : ℤ) - 3 * v₂))
                have h2r : (1 : ℤ) ≤ (2 : ℤ) ^ r := by exact_mod_cast Nat.one_le_two_pow (n := r)
                nlinarith
              have hv1_pos : 2 ≤ 2 ^ r * v₁ := le_trans
                (factorization_two_choose_four_mul_le (hmem v₁ (by simp)).1).1
                (Nat.le_mul_of_pos_left v₁ (Nat.two_pow_pos r))
              have h10 : 10 ≤ (4 * b - 8) * (2 ^ r * v₁) + b := by
                have := Nat.mul_le_mul (show 24 ≤ 4 * b - 8 by omega) hv1_pos; omega
              zify [show 2 ≤ 3 * b by omega, show 8 ≤ 4 * b by omega, h10]; nlinarith
            exact pade_three_mul_of_mem hb hδ heq (hmem v₁ (by simp)).1
              (Or.inr (hmem v₁ (by simp)).2) hlo (by simpa [(hmem v₁ (by simp)).2] using
                show a ≤ (4 * b - 8) * (2 ^ r * v₁) + b - 11 by omega)
  intro r hlo hhi
  exact hchain_r r 32 cyc (by simp) hcyc_mem rfl hcyc_ch hlo
    (by rw [show cyc.getLastI = 64 by decide]; exact hhi)

private lemma pade_three_mul_from_thirty_two {b a z : ℕ} {δ : ℤ}
    (hb : 8 ≤ b) (hδ : δ = 1 ∨ δ = -1)
    (heq : (z : ℤ) ^ 2 = (2 : ℤ) ^ a + δ * (2 : ℤ) ^ b + 1)
    (hlo : (3 * b - 2) * 32 + 8 ≤ a) : False := by
  have hex : ∃ r : ℕ, (3 * b - 2) * (2 ^ r * 32) + 8 ≤ a ∧
      a ≤ (4 * b - 8) * (2 ^ r * 64) + b - 11 := by
    have hfin : ∃ N : ℕ, a ≤ (4 * b - 8) * (2 ^ N * 64) + b - 11 := by
      refine ⟨a, ?_⟩
      have := a.lt_two_pow_self; have := Nat.one_le_two_pow (n := a)
      have := Nat.mul_le_mul (show 24 ≤ 4 * b - 8 by omega) (show a + 1 ≤ 2 ^ a * 64 by nlinarith)
      omega
    obtain ⟨N, hN⟩ := hfin
    induction N with
    | zero => exact ⟨0, by simpa using hlo, hN⟩
    | succ k ih =>
        rcases le_or_gt ((3 * b - 2) * (2 ^ (k + 1) * 32) + 8) a with hge | hlt
        · exact ⟨k + 1, hge, hN⟩
        · rw [show 2 ^ (k + 1) * 32 = 2 ^ k * 64 by rw [pow_succ']; ring] at hlt
          have hstep : (3 * b - 2) * (2 ^ k * 64) + 128 ≤ (4 * b - 8) * (2 ^ k * 64) := by
            have h2k : (1 : ℤ) ≤ (2 : ℤ) ^ k := by exact_mod_cast Nat.one_le_two_pow (n := k)
            zify [show 2 ≤ 3 * b by omega, show 8 ≤ 4 * b by omega]; nlinarith
          exact ih (by omega)
  obtain ⟨r, hr_lo, hr_hi⟩ := hex
  exact pade_three_mul_cycle_r hb hδ heq r hr_lo hr_hi

private lemma ladder_step_mono {b0 b v₁ v₂ c : ℕ} (hb0 : 8 ≤ b0) (hb0_le : b0 ≤ b)
    (hv1 : 1 ≤ v₁) (hc : c ≤ 14) (h1 : (3 * b0 - 2) * v₂ + 8 ≤ (4 * b0 - 8) * v₁ + b0 - c)
    (h2 : 3 * v₂ ≤ 4 * v₁ + 1) : (3 * b - 2) * v₂ + 8 ≤ (4 * b - 8) * v₁ + b - c := by
  have h10 : c ≤ (4 * b0 - 8) * v₁ + b0 := by
    have := Nat.mul_le_mul (show 24 ≤ 4 * b0 - 8 by omega) hv1; omega
  have h1b : c ≤ (4 * b - 8) * v₁ + b := by
    have := Nat.mul_le_mul (show 24 ≤ 4 * b - 8 by omega) hv1; omega
  zify [show 2 ≤ 3 * b0 by omega, show 8 ≤ 4 * b0 by omega,
    show 2 ≤ 3 * b by omega, show 8 ≤ 4 * b by omega, h10, h1b] at h1 ⊢
  nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ (b : ℤ) - b0)
    (by omega : 0 ≤ 4 * (v₁ : ℤ) + 1 - 3 * v₂)]

private lemma b_ge_eight_impossible {a b z : ℕ} {δ : ℤ} (hb : 8 ≤ b) (ha_odd : Odd a)
    (hlo : 4 * b + 1 ≤ a) (hδ : δ = 1 ∨ δ = -1)
    (heq : (z : ℤ) ^ 2 = (2 : ℤ) ^ a + δ * (2 : ℤ) ^ b + 1) : False := by
  by_cases h32 : (3 * b - 2) * 32 + 8 ≤ a
  · exact pade_three_mul_from_thirty_two hb hδ heq h32
  · have lad_ge : ∀ {b0 : ℕ} {L : List ℕ}, 8 ≤ b0 → b0 ≤ b → L ≠ [] →
        (∀ v ∈ L, v ∈ smallCycleVs) → L.IsChain (fun v₁ v₂ ↦
          (3 * b0 - 2) * v₂ + 8 ≤ (4 * b0 - 8) * v₁ + b0 - (if v₁ = 21 then 14 else 10) ∧
          3 * v₂ ≤ 4 * v₁ + 1) →
        (3 * b - 2) * L.headI + 8 ≤ a → L.getLastI = 32 → False := by
      intro b0 L hb0 hb0_le hne hmem hch hloL hlast
      refine pade_three_mul_chain_aux hb hδ heq L.headI L hne hmem hloL rfl ?_
        (by rw [hlast]; simp only [show (32 = 21) = False by decide, ↓reduceIte]
            have : (3 * b - 2) * 32 + 8 ≤ (4 * b - 8) * 32 + b - 11 := by omega
            omega)
      rw [List.isChain_iff_getElem] at hch ⊢; intro i hi
      have hv1 := (factorization_two_choose_four_mul_le (hmem L[i] (List.getElem_mem _))).1
      split_ifs with h21 <;>
        exact ladder_step_mono hb0 hb0_le (by omega) (by first | exact le_rfl | decide)
          (by simpa [h21] using (hch i hi).1) (hch i hi).2
    rcases (by omega : b = 8 ∨ b = 9 ∨ b = 10 ∨ 11 ≤ b) with rfl | rfl | rfl | hb11
    · rcases le_or_gt 386 a with h386 | h385
      · exact lad_ge (b0 := 8) (L := [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32])
          (by decide) le_rfl (by simp) (by decide) (by decide) (by simp; omega) rfl
      · exact b_small_tuples_elim (lo := 33) (hi := 385) ha_odd b8Tuples (by decide) (by decide)
          b8_tuples_ok (by decide) (by decide) hlo (by omega) hδ heq
    · rcases le_or_gt 283 a with h283 | h282
      · rcases le_or_gt 308 a with h308 | h307
        · exact lad_ge (b0 := 9)
            (L := [12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 30, 32])
            (by decide) le_rfl (by simp) (by decide) (by decide) (by simp; omega) rfl
        · exact pade_three_mul_interval (m := 11) (b := 9) (V := 2) (by decide) (by decide)
            (by decide) hδ heq (factorization_two_choose_le_of_mod (by decide) (by decide))
            (by omega) (by omega)
      · exact b_small_tuples_elim (lo := 37) (hi := 282) ha_odd b9Tuples (by decide) (by decide)
          b9_tuples_ok (by decide) (by decide) hlo (by omega) hδ heq
    · rcases le_or_gt 260 a with h260 | h259
      · exact lad_ge (b0 := 10)
          (L := [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27,
            28, 30, 32]) (by decide) le_rfl (by simp) (by decide) (by decide) (by simp; omega) rfl
      · rcases le_or_gt 256 a with h256 | h255
        · exact pade_three_mul_interval (m := 8) (b := 10) (V := 2) (by decide) (by decide)
            (by decide) hδ heq (factorization_two_choose_le_of_mod (by decide) (by decide))
            (by omega) (by omega)
        · exact b_small_tuples_elim (lo := 41) (hi := 255) ha_odd b10Tuples (by decide)
            (by decide) b10_tuples_ok (by decide) (by decide) hlo (by omega) hδ heq
    · rcases le_or_gt ((3 * b - 2) * 8 + 8) a with h8 | h8_lt
      · exact lad_ge (b0 := 11)
          (L := [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28,
            30, 32]) (by decide) hb11 (by simp) (by decide) (by decide) h8 rfl
      · exact pade_symbolic_bridge_elim hb11 ha_odd hlo (by omega) hδ heq

end PadeElim

end Diophantine

namespace Int

/-- Complete classification of integer solutions to Szalay's trinomial Diophantine equation
$z^2 = 2^a + \delta \cdot 2^b + 1$ for $1 \le b < a$ and $\delta \in \{1, -1\}$: the solutions
are the infinite family $(a, b, z) = (2u, u + 1, 2^u + \delta)$ ($u \ge 2$) together with the five
sporadic solutions $(1, 5, 4, 7)$, $(1, 9, 4, 23)$, $(-1, 5, 3, 5)$, $(-1, 7, 3, 11)$, and
$(-1, 15, 3, 181)$ for $(\delta, a, b, z)$. -/
theorem two_pow_add_pm_two_pow_add_one_eq_sq_iff {a b z : ℕ} {δ : ℤ}
    (hb : 1 ≤ b) (hba : b < a) (hδ : δ = 1 ∨ δ = -1) :
    (z : ℤ) ^ 2 = (2 : ℤ) ^ a + δ * (2 : ℤ) ^ b + 1 ↔
      (∃ u : ℕ, 2 ≤ u ∧ a = 2 * u ∧ b = u + 1 ∧ (z : ℤ) = (2 : ℤ) ^ u + δ) ∨
        (δ = 1 ∧ a = 5 ∧ b = 4 ∧ z = 7) ∨ (δ = 1 ∧ a = 9 ∧ b = 4 ∧ z = 23) ∨
        (δ = -1 ∧ a = 5 ∧ b = 3 ∧ z = 5) ∨ (δ = -1 ∧ a = 7 ∧ b = 3 ∧ z = 11) ∨
        (δ = -1 ∧ a = 15 ∧ b = 3 ∧ z = 181) := by
  constructor
  · intro heq
    rcases (by omega : b = 1 ∨ b = 2 ∨ b = 3 ∨ 4 ≤ b) with rfl | rfl | rfl | hb4
    · exact False.elim (Diophantine.szalay_b_eq_one_impossible (by omega) hδ heq)
    · exact False.elim (Diophantine.szalay_b_eq_two_impossible (by omega) hδ heq)
    · rcases hδ with rfl | rfl
      · obtain ⟨rfl, rfl⟩ := Diophantine.szalay_b_eq_three_plus (by omega) heq
        exact Or.inl ⟨2, le_rfl, rfl, rfl, by norm_num⟩
      · rcases Diophantine.szalay_b_eq_three_minus (by omega) heq with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨2, le_rfl, rfl, rfl, by norm_num⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))))
    · rcases Diophantine.szalay_v_reduction hb4 hba hδ heq with
        ⟨u, hu, rfl, rfl, hzeq⟩ | h5 | h9 | ⟨ha_odd, h4, h5, h7⟩
      · exact Or.inl ⟨u, by omega, rfl, rfl, hzeq⟩
      · exact Or.inr (Or.inl h5)
      · exact Or.inr (Or.inr (Or.inl h9))
      · exfalso
        rcases (by omega : b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ 8 ≤ b) with
          rfl | rfl | rfl | rfl | hb8
        · rcases hδ with rfl | rfl
          · exact Diophantine.szalay_b_four_plus_impossible (h4 rfl) heq
          · exact Diophantine.szalay_mod_three_cases ha_odd (Or.inl ⟨rfl, rfl⟩) heq
        · rcases hδ with rfl | rfl
          · exact Diophantine.szalay_mod_three_cases ha_odd (Or.inr (Or.inl ⟨rfl, rfl⟩)) heq
          · exact Diophantine.szalay_b_five_minus_impossible (h5 (by decide)) heq
        · rcases hδ with rfl | rfl
          · exact Diophantine.szalay_b_six_plus_impossible ha_odd heq
          · exact Diophantine.szalay_mod_three_cases ha_odd
              (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) heq
        · rcases hδ with rfl | rfl
          · exact Diophantine.szalay_mod_three_cases ha_odd
              (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) heq
          · exact Diophantine.szalay_b_seven_minus_impossible (h5 (by decide)) heq
        · exact Diophantine.b_ge_eight_impossible hb8 ha_odd (h7 (by omega)) hδ heq
  · rintro (⟨u, hu, rfl, rfl, hzeq⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
    · rw [hzeq, mul_comm 2 u, pow_mul, pow_succ]; rcases hδ with rfl | rfl <;> ring
    all_goals norm_num

end Int

namespace Nat

/-- Complete classification of natural-number solutions to Szalay's additive trinomial equation
$2^a + 2^b + 1 = z^2$ for $1 \le b \le a$ and $1 \le z$: the solutions are $(2u, u + 1, 2^u + 1)$
for $u \ge 1$, together with $(5, 4, 7)$ and $(9, 4, 23)$. -/
theorem two_pow_add_two_pow_add_one_eq_sq_iff {a b z : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hba : b ≤ a) (hz : 1 ≤ z) :
    2 ^ a + 2 ^ b + 1 = z ^ 2 ↔
      (∃ u : ℕ, 1 ≤ u ∧ a = 2 * u ∧ b = u + 1 ∧ z = 2 ^ u + 1) ∨
        (a = 5 ∧ b = 4 ∧ z = 7) ∨ (a = 9 ∧ b = 4 ∧ z = 23) := by
  have hZ : 2 ^ a + 2 ^ b + 1 = z ^ 2 ↔ (z : ℤ) ^ 2 = (2 : ℤ) ^ a + 1 * (2 : ℤ) ^ b + 1 := by
    constructor <;> intro h
    · have hc : ((2 ^ a + 2 ^ b + 1 : ℕ) : ℤ) = ((z ^ 2 : ℕ) : ℤ) := by exact_mod_cast h
      push_cast at hc; linarith
    · exact_mod_cast (by
        have h' : (z : ℤ) ^ 2 = (2 : ℤ) ^ a + (2 : ℤ) ^ b + 1 := by linarith
        exact h'.symm : ((2 ^ a + 2 ^ b + 1 : ℕ) : ℤ) = ((z ^ 2 : ℕ) : ℤ))
  rw [hZ]; constructor
  · intro heq
    rcases eq_or_lt_of_le hba with rfl | hlt
    · obtain ⟨rfl, rfl⟩ := Diophantine.szalay_eq_of_a_eq_b hb heq
      exact Or.inl ⟨1, le_rfl, rfl, rfl, rfl⟩
    · rcases (Int.two_pow_add_pm_two_pow_add_one_eq_sq_iff hb hlt (Or.inl rfl)).mp heq with
        ⟨u, hu, rfl, rfl, hzeq⟩ | ⟨_, h5⟩ | ⟨_, h9⟩ | ⟨hneg, _⟩ | ⟨hneg, _⟩ | ⟨hneg, _⟩
      · exact Or.inl ⟨u, by omega, rfl, rfl, by exact_mod_cast hzeq⟩
      · exact Or.inr (Or.inl h5)
      · exact Or.inr (Or.inr h9)
      all_goals norm_num at hneg
  · rintro (⟨u, hu, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · push_cast; rw [mul_comm 2 u, pow_mul, pow_succ]; ring
    all_goals norm_num

/-- Complete classification of natural-number solutions to Szalay's subtractive trinomial equation
$2^a - 2^b + 1 = z^2$ for $1 \le b < a$ and $1 \le z$: the solutions are $(2u, u + 1, 2^u - 1)$
for $u \ge 2$, together with $(5, 3, 5)$, $(7, 3, 11)$, and $(15, 3, 181)$. -/
theorem two_pow_sub_two_pow_add_one_eq_sq_iff {a b z : ℕ}
    (hb : 1 ≤ b) (hba : b < a) (hz : 1 ≤ z) :
    2 ^ a - 2 ^ b + 1 = z ^ 2 ↔
      (∃ u : ℕ, 2 ≤ u ∧ a = 2 * u ∧ b = u + 1 ∧ z = 2 ^ u - 1) ∨
        (a = 5 ∧ b = 3 ∧ z = 5) ∨ (a = 7 ∧ b = 3 ∧ z = 11) ∨ (a = 15 ∧ b = 3 ∧ z = 181) := by
  have hle : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hba.le
  have hZ : 2 ^ a - 2 ^ b + 1 = z ^ 2 ↔ (z : ℤ) ^ 2 = (2 : ℤ) ^ a + (-1) * (2 : ℤ) ^ b + 1 := by
    constructor <;> intro h
    · have hc : ((2 ^ a - 2 ^ b + 1 : ℕ) : ℤ) = ((z ^ 2 : ℕ) : ℤ) := by exact_mod_cast h
      rw [Nat.cast_add, Nat.cast_sub hle] at hc; push_cast at hc; linarith
    · exact_mod_cast (by rw [Nat.cast_add, Nat.cast_sub hle]; push_cast; linarith :
        ((2 ^ a - 2 ^ b + 1 : ℕ) : ℤ) = ((z ^ 2 : ℕ) : ℤ))
  rw [hZ]; constructor
  · intro heq
    rcases (Int.two_pow_add_pm_two_pow_add_one_eq_sq_iff hb hba (Or.inr rfl)).mp heq with
      ⟨u, hu, rfl, rfl, hzeq⟩ | ⟨hneg, _⟩ | ⟨hneg, _⟩ | ⟨_, h5⟩ | ⟨_, h7⟩ | ⟨_, h15⟩
    · refine Or.inl ⟨u, hu, rfl, rfl, ?_⟩
      exact_mod_cast (by rw [Nat.cast_sub (Nat.one_le_two_pow : 1 ≤ 2 ^ u)]; push_cast; linarith :
        (z : ℤ) = ((2 ^ u - 1 : ℕ) : ℤ))
    · norm_num at hneg
    · norm_num at hneg
    · exact Or.inr (Or.inl h5)
    · exact Or.inr (Or.inr (Or.inl h7))
    · exact Or.inr (Or.inr (Or.inr h15))
  · rintro (⟨u, hu, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · rw [Nat.cast_sub (Nat.one_le_two_pow : 1 ≤ 2 ^ u)]
      push_cast; rw [mul_comm 2 u, pow_mul, pow_succ]; ring
    all_goals norm_num

end Nat

end
