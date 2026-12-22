module

public import Mathlib.Data.Nat.Prime.Defs

import PaperLib.NumberTheory.Diophantine.PellPowerPrime
import PaperLib.NumberTheory.Diophantine.QuarticDescent
import PaperLib.NumberTheory.Zsqrtd.EisensteinPrimes
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-Adic Obstructions to Prime Powers in Quadratic Forms

This module proves Nagell's two classical Diophantine theorems on prime-power values of
$x^2 + x + 1$ using two-adic valuation obstructions in the Eisenstein integers, together with
prime-exponent specializations of Størmer's and Lebesgue's equations bridged from
`PaperLib.NumberTheory.Diophantine.PellPowerPrime` and
`PaperLib.NumberTheory.Diophantine.QuarticDescent`:

1. **Størmer (1897)** (`Nat.sq_add_one_eq_two_mul_pow_prime_of_three_le`): for every odd prime
   $p \ge 3$, the equation $x^2 + 1 = 2 y^p$ in natural numbers has only the solution
   $x = 1, y = 1$ (bridged from `Nat.sq_add_one_eq_two_mul_pow_odd_prime`).
2. **Lebesgue (1850)** (`Nat.sq_add_one_ne_pow_odd_prime`): for every odd prime $p \ge 3$,
   the equation $x^2 + 1 = y^p$ has no solution in natural numbers with $x \ge 1$ (bridged from
   `Int.sq_add_one_eq_pow_iff`).
3. **Nagell (1921)** (`Nat.sq_add_self_add_one_ne_pow_prime_of_five_le`): for every prime
   $p \ge 5$, the equation $x^2 + x + 1 = y^p$ has no solution in natural numbers with
   $x \ge 1$.
4. **Nagell (1921)** (`Nat.sq_add_self_add_one_ne_three_mul_pow_prime_of_five_le`): for every
   prime $p \ge 5$, the equation $x^2 + x + 1 = 3 y^p$ has no solution in natural numbers with
   $x \ge 2$.

We also include unnamed sharpness examples showing that the prime and lower-bound hypotheses are
necessary ($239^2 + 1 = 2 \cdot 13^4$, $0^2 + 1 = 1^p$, $18^2 + 18 + 1 = 7^3$, and
$1^2 + 1 + 1 = 3 \cdot 1^p$).

All results are proved strictly under the standard Lean axioms.
-/

open QuadraticAlgebra

namespace PaperLib.NumberTheory.Diophantine.DyadicPowerObstructions

/-! ### Shared Two-Adic Valuation and Binomial Helpers -/

private theorem sum_range_split_ends {M : Type*} [AddCommMonoid M] {p : ℕ} (hp : 2 ≤ p)
    (f : ℕ → M) :
    ∑ j ∈ Finset.range (p + 1), f j = f 0 + f p + ∑ j ∈ Finset.Icc 1 (p - 1), f j := by
  have hrange : Finset.range (p + 1) = insert 0 (insert p (Finset.Icc 1 (p - 1))) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), add_assoc]

private theorem add_pow_eq_add_pow_add_prime_mul {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    (a b : R) : ∃ q : R, (a + b) ^ p = a ^ p + b ^ p + (p : R) * q := by
  refine ⟨∑ j ∈ Finset.Icc 1 (p - 1), a ^ j * b ^ (p - j) * ((p.choose j / p : ℕ) : R), ?_⟩
  rw [add_pow, sum_range_split_ends hp.two_le, Finset.mul_sum]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    Nat.sub_self, Nat.choose_self]
  rw [add_comm (b ^ p) (a ^ p)]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_Icc] at hj
  have hdvd : p ∣ p.choose j := hp.dvd_choose_self (by omega) (by omega)
  have hcast : (p.choose j : R) = (p : R) * ((p.choose j / p : ℕ) : R) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
  rw [hcast]; ring

private theorem not_sum_eq_zero_of_unique_min_two_dvd {S : Finset ℕ} {f : ℕ → ℤ} {i₀ M : ℕ}
    (hi₀ : i₀ ∈ S) (hmin : ¬ (2 : ℤ) ^ (M + 1) ∣ f i₀)
    (hrest : ∀ j ∈ S, j ≠ i₀ → (2 : ℤ) ^ (M + 1) ∣ f j) : ∑ j ∈ S, f j ≠ 0 := by
  intro hsum
  have hsplit : f i₀ + ∑ j ∈ S.erase i₀, f j = 0 := by
    rw [Finset.add_sum_erase S f hi₀, hsum]
  have hdvd : (2 : ℤ) ^ (M + 1) ∣ ∑ j ∈ S.erase i₀, f j :=
    Finset.dvd_sum fun j hj =>
      hrest j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
  exact hmin ((eq_neg_of_add_eq_zero_left hsplit) ▸ dvd_neg.mpr hdvd)

private theorem sign_eq_of_prime_dvd_mul_two_pow {p k : ℕ} {a b : ℤ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hdvd : (p : ℤ) ∣ (a - b) * (2 : ℤ) ^ k) : a = b := by
  have hcop : IsCoprime (p : ℤ) ((2 : ℤ) ^ k) :=
    (Int.prime_two.coprime_iff_not_dvd.mpr (by
      rw [← even_iff_two_dvd, Int.not_even_iff_odd]
      exact_mod_cast hp.odd_of_ne_two (by omega))).symm.pow_right
  have hp_dvd : (p : ℤ) ∣ a - b := hcop.dvd_of_dvd_mul_right hdvd
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rfl
  · have h2 : (p : ℤ) ∣ 2 := by simpa using hp_dvd
    have : (p : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) h2
    omega
  · have h2 : (p : ℤ) ∣ 2 := by simpa using dvd_neg.mpr hp_dvd
    have : (p : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) h2
    omega
  · rfl

private theorem int_odd_choose_sign_mod_four {w : ℤ} (hw : Odd w) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (4 : ℤ) ∣ ε * w - 1 := by
  rcases hw with ⟨k, rfl⟩
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨1, Or.inl rfl, ⟨m, by ring⟩⟩
  · exact ⟨-1, Or.inr rfl, ⟨-m - 1, by ring⟩⟩

private theorem two_pow_dvd_choose_mul_shift {p j r : ℕ}
    (hj : 3 ≤ j) (hjp : j ≤ p) (hr : 2 ^ r ∣ p - 1) :
    (2 : ℤ) ^ r ∣ (2 : ℤ) ^ (j - 2) * (p.choose j : ℤ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmul : j * (j - 1) * p.choose j = p * (p - 1) * (p - 2).choose (j - 2) := by
    have h1 := Nat.add_one_mul_choose_eq (p - 1) (j - 1)
    have h2 := Nat.add_one_mul_choose_eq (p - 2) (j - 2)
    rw [show p - 1 + 1 = p by omega, show j - 1 + 1 = j by omega] at h1
    rw [show p - 2 + 1 = p - 1 by omega, show j - 2 + 1 = j - 1 by omega] at h2
    calc j * (j - 1) * p.choose j = (p.choose j * j) * (j - 1) := by ring
      _ = p * ((p - 1).choose (j - 1) * (j - 1)) := by rw [← h1]; ring
      _ = p * (p - 1) * (p - 2).choose (j - 2) := by rw [← h2]; ring
  have hdvd_lhs : 2 ^ r ∣ j * (j - 1) * p.choose j := by
    rw [hmul]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr p) _
  set m := j * (j - 1)
  have hm_ne : m ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  set k := multiplicity 2 m
  have hk_dvd : 2 ^ k ∣ m := pow_multiplicity_dvd 2 m
  have hlt_pow_all : ∀ n, 3 ≤ n → n < 2 ^ (n - 1) := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ a ha ih => rw [show a + 1 - 1 = (a - 1) + 1 by omega, pow_succ]; omega
  have hlt_pow : j < 2 ^ (j - 1) := hlt_pow_all j hj
  have hk_lt : k < j - 1 := by
    by_contra hge; push Not at hge
    have h2m : 2 ^ (j - 1) ∣ j * (j - 1) := dvd_trans (Nat.pow_dvd_pow 2 hge) hk_dvd
    rcases Nat.even_or_odd j with ⟨u, hu⟩ | hodd
    · have hcop : Nat.Coprime (2 ^ (j - 1)) (j - 1) :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr (by
          rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact ⟨u - 1, by omega⟩)).pow_left _
      exact Nat.not_le.mpr hlt_pow (Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_right h2m))
    · have hcop : Nat.Coprime (2 ^ (j - 1)) j :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr (by
          rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hodd)).pow_left _
      exact Nat.not_le.mpr (by omega : j - 1 < 2 ^ (j - 1))
        (Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_left h2m))
  obtain ⟨q, hq⟩ := hk_dvd
  have hq_odd : Odd q := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]; intro ⟨q', hq'⟩
    have hle : k + 1 ≤ k :=
      (multiplicity_dvd_iff_le hm_ne).mp ⟨q', by rw [hq, hq']; ring⟩
    omega
  have hcop : Nat.Coprime (2 ^ r) q :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hq_odd)).pow_left _
  have hdvd_k : 2 ^ r ∣ 2 ^ k * p.choose j :=
    hcop.dvd_of_dvd_mul_left (by
      have heq : q * (2 ^ k * p.choose j) = m * p.choose j := by rw [hq]; ring
      rwa [heq])
  exact_mod_cast dvd_trans hdvd_k (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 (by omega)) _)

private theorem two_pow_choose_two_exact {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    let r := multiplicity 2 (p - 1)
    1 ≤ r ∧ (2 : ℤ) ^ (r - 1) ∣ (p.choose 2 : ℤ) ∧ ¬ (2 : ℤ) ^ r ∣ (p.choose 2 : ℤ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set r := multiplicity 2 (p - 1)
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hp1_even : Even (p - 1) := by rcases hp_odd with ⟨m, rfl⟩; exact ⟨m, by omega⟩
  have hr_pos : 1 ≤ r :=
    (multiplicity_dvd_iff_le (by omega : p - 1 ≠ 0)).mp (by
      simpa using even_iff_two_dvd.mp hp1_even)
  have h2c : 2 * p.choose 2 = p * (p - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (hp1_even.mul_left p))
  refine ⟨hr_pos, ?_, ?_⟩
  · have hr_dvd : 2 * 2 ^ (r - 1) ∣ 2 * p.choose 2 := by
      rw [← pow_succ', Nat.sub_add_cancel hr_pos, h2c]
      exact dvd_mul_of_dvd_right (pow_multiplicity_dvd 2 (p - 1)) p
    exact_mod_cast (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp hr_dvd
  · intro hdvd_int
    have hdiv : 2 ^ (r + 1) ∣ p * (p - 1) := by
      rw [← h2c, pow_succ']; exact Nat.mul_dvd_mul_left 2 (by exact_mod_cast hdvd_int)
    have hcop : Nat.Coprime (2 ^ (r + 1)) p :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by
        rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hp_odd)).pow_left _
    have hle : r + 1 ≤ r :=
      (multiplicity_dvd_iff_le (by omega : p - 1 ≠ 0)).mp (hcop.dvd_of_dvd_mul_left hdiv)
    omega

private theorem not_two_pow_dvd_mul_of_not_dvd {a b : ℤ} {m n : ℕ}
    (ha : (2 : ℤ) ^ m ∣ a) (ha' : ¬ (2 : ℤ) ^ (m + 1) ∣ a)
    (hb : (2 : ℤ) ^ n ∣ b) (hb' : ¬ (2 : ℤ) ^ (n + 1) ∣ b) :
    ¬ (2 : ℤ) ^ (m + n + 1) ∣ a * b := by
  obtain ⟨a₀, rfl⟩ := ha; obtain ⟨b₀, rfl⟩ := hb
  have ha0 : ¬ (2 : ℤ) ∣ a₀ := fun ⟨c, hc⟩ => ha' ⟨c, by rw [hc, pow_succ]; ring⟩
  have hb0 : ¬ (2 : ℤ) ∣ b₀ := fun ⟨c, hc⟩ => hb' ⟨c, by rw [hc, pow_succ]; ring⟩
  intro ⟨c, hc⟩
  have hmul : (2 : ℤ) ^ (m + n) * (a₀ * b₀) = (2 : ℤ) ^ (m + n) * (2 * c) := by
    calc (2 : ℤ) ^ (m + n) * (a₀ * b₀) = (2 : ℤ) ^ m * a₀ * ((2 : ℤ) ^ n * b₀) := by
          rw [pow_add]; ring
      _ = (2 : ℤ) ^ (m + n + 1) * c := hc
      _ = (2 : ℤ) ^ (m + n) * (2 * c) := by rw [pow_succ]; ring
  rcases Int.prime_two.dvd_or_dvd ⟨c, mul_left_cancel₀ (by positivity) hmul⟩ with h | h
  · exact ha0 h
  · exact hb0 h

private theorem not_two_pow_dvd_odd_mul {a b : ℤ} {m : ℕ}
    (ha : ¬ (2 : ℤ) ∣ a) (hb : ¬ (2 : ℤ) ^ (m + 1) ∣ b) :
    ¬ (2 : ℤ) ^ (m + 1) ∣ a * b := fun hdvd =>
  hb ((Int.prime_two.coprime_iff_not_dvd.mpr ha).pow_left.dvd_of_dvd_mul_left hdvd)

private theorem padicValInt_two_props {z : ℤ} (hz : z ≠ 0) (h4 : (4 : ℤ) ∣ z) :
    2 ≤ padicValInt 2 z ∧ ¬ (2 : ℤ) ^ (padicValInt 2 z + 1) ∣ z := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨?_, ?_⟩
  · rcases (padicValInt_dvd_iff 2 z).mp (by simpa using h4 : ((2 : ℕ) : ℤ) ^ 2 ∣ z) with h | h
    · exact absurd h hz
    · exact h
  · intro h
    have h' : ((2 : ℕ) : ℤ) ^ (padicValInt 2 z + 1) ∣ z := by simpa using h
    rcases (padicValInt_dvd_iff (p := 2) (padicValInt 2 z + 1) z).mp h' with h0 | hle
    · exact hz h0
    · exact Nat.not_succ_le_self _ hle

private theorem two_adic_j1_contra {p a₀ : ℕ} {z c₀ : ℤ} {c : ℕ → ℤ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hz : z ≠ 0) (h4 : (4 : ℤ) ∣ z) (hc₀ : ¬ (2 : ℤ) ∣ c₀)
    (hsum : ∑ j ∈ Finset.Icc 1 (p - 1), (p.choose j : ℤ) * c j * z ^ j = 0)
    (hc1 : c 1 = c₀ * (2 : ℤ) ^ a₀)
    (hrest : ∀ j ∈ Finset.Icc 2 (p - 1), ∃ a : ℕ, (2 : ℤ) ^ a ∣ c j ∧ a₀ + 1 ≤ a + 2 * (j - 1)) :
    False := by
  obtain ⟨ht, hz_not⟩ := padicValInt_two_props hz h4
  set t := padicValInt 2 z; set M := a₀ + t
  have hp_odd : ¬ (2 : ℤ) ∣ (p : ℤ) := fun h2 =>
    (Nat.not_even_iff_odd.mpr (hp.odd_of_ne_two (by omega)))
      (even_iff_two_dvd.mpr (by exact_mod_cast h2))
  have hmin : ¬ (2 : ℤ) ^ (M + 1) ∣ (p.choose 1 : ℤ) * c 1 * z ^ 1 := by
    rw [show (p.choose 1 : ℤ) * c 1 * z ^ 1 = ((p : ℤ) * c₀) * ((2 : ℤ) ^ a₀ * z) by
      rw [Nat.choose_one_right, pow_one, hc1]; ring]
    refine not_two_pow_dvd_odd_mul (fun h2 => (Int.prime_two.dvd_or_dvd h2).elim hp_odd hc₀) ?_
    intro hdvd
    rw [show (2 : ℤ) ^ (M + 1) = (2 : ℤ) ^ a₀ * (2 : ℤ) ^ (t + 1) by rw [← pow_add]; rfl] at hdvd
    exact hz_not ((mul_dvd_mul_iff_left (by positivity)).mp hdvd)
  have hge : ∀ j ∈ Finset.Icc 1 (p - 1), j ≠ 1 →
      (2 : ℤ) ^ (M + 1) ∣ (p.choose j : ℤ) * c j * z ^ j := by
    intro j hj hj1; simp only [Finset.mem_Icc] at hj
    obtain ⟨a, ha, hexp⟩ := hrest j (Finset.mem_Icc.mpr ⟨by omega, hj.2⟩)
    have hzj : (2 : ℤ) ^ (j * t) ∣ z ^ j := by
      rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd (padicValInt_dvd z) j
    have hprod : (2 : ℤ) ^ (a + j * t) ∣ (p.choose j : ℤ) * c j * z ^ j := by
      rw [mul_assoc, pow_add]; exact dvd_mul_of_dvd_right (mul_dvd_mul ha hzj) _
    have hjt : t + 2 * (j - 1) ≤ j * t := by
      have h1 : 2 * (j - 1) ≤ (j - 1) * t := by nlinarith
      have h2 : j * t = t + (j - 1) * t := by
        calc j * t = (1 + (j - 1)) * t := by rw [show 1 + (j - 1) = j by omega]
          _ = t + (j - 1) * t := by ring
      omega
    exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) hprod
  exact not_sum_eq_zero_of_unique_min_two_dvd
    (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hmin hge hsum

private theorem two_adic_j2_contra {p a₀ : ℕ} {z c₀ : ℤ} {c : ℕ → ℤ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hz : z ≠ 0) (h4 : (4 : ℤ) ∣ z) (hc₀ : ¬ (2 : ℤ) ∣ c₀)
    (hsum : ∑ j ∈ Finset.Icc 1 (p - 1), (p.choose j : ℤ) * c j * z ^ j = 0)
    (hc1 : c 1 = 0) (hc2 : c 2 = c₀ * (2 : ℤ) ^ a₀)
    (hrest : ∀ j ∈ Finset.Icc 3 (p - 1), ∃ a : ℕ, (2 : ℤ) ^ a ∣ c j ∧ a₀ ≤ a + (j - 2)) :
    False := by
  obtain ⟨ht, hz_not⟩ := padicValInt_two_props hz h4
  obtain ⟨hr_pos, hc2_dvd, hc2_not⟩ := two_pow_choose_two_exact hp hp3
  set r := multiplicity 2 (p - 1); set t := padicValInt 2 z; set M := (r - 1) + a₀ + 2 * t
  have hsum2 : ∑ j ∈ Finset.Icc 2 (p - 1), (p.choose j : ℤ) * c j * z ^ j = 0 := by
    have hIcc : Finset.Icc 1 (p - 1) = insert 1 (Finset.Icc 2 (p - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), hc1, mul_zero, zero_mul, zero_add] at hsum; exact hsum
  have hmin : ¬ (2 : ℤ) ^ (M + 1) ∣ (p.choose 2 : ℤ) * c 2 * z ^ 2 := by
    rw [show (p.choose 2 : ℤ) * c 2 * z ^ 2 =
      c₀ * (((p.choose 2 : ℤ) * (2 : ℤ) ^ a₀) * z ^ 2) by rw [hc2]; ring]
    refine not_two_pow_dvd_odd_mul hc₀ ?_
    have hp1_dvd : (2 : ℤ) ^ ((r - 1) + a₀) ∣ (p.choose 2 : ℤ) * (2 : ℤ) ^ a₀ := by
      rw [pow_add]; exact mul_dvd_mul_right hc2_dvd _
    have hp1_not : ¬ (2 : ℤ) ^ ((r - 1) + a₀ + 1) ∣ (p.choose 2 : ℤ) * (2 : ℤ) ^ a₀ := fun hd => by
      rw [show (2 : ℤ) ^ ((r - 1) + a₀ + 1) = (2 : ℤ) ^ r * (2 : ℤ) ^ a₀ by
        rw [← pow_add]; congr 1; omega] at hd
      exact hc2_not ((mul_dvd_mul_iff_right (by positivity)).mp hd)
    have hz_dvd : (2 : ℤ) ^ t ∣ z := padicValInt_dvd z
    have hz2_dvd : (2 : ℤ) ^ (2 * t) ∣ z ^ 2 := by
      rw [two_mul, pow_add, sq]; exact mul_dvd_mul hz_dvd hz_dvd
    have hz2_not : ¬ (2 : ℤ) ^ (2 * t + 1) ∣ z ^ 2 := by
      rw [two_mul, sq]; exact not_two_pow_dvd_mul_of_not_dvd hz_dvd hz_not hz_dvd hz_not
    exact not_two_pow_dvd_mul_of_not_dvd hp1_dvd hp1_not hz2_dvd hz2_not
  have hge : ∀ j ∈ Finset.Icc 2 (p - 1), j ≠ 2 →
      (2 : ℤ) ^ (M + 1) ∣ (p.choose j : ℤ) * c j * z ^ j := by
    intro j hj hj2; simp only [Finset.mem_Icc] at hj
    obtain ⟨a, ha, hexp⟩ := hrest j (Finset.mem_Icc.mpr ⟨by omega, hj.2⟩)
    have h1 : (2 : ℤ) ^ r ∣ (2 : ℤ) ^ (j - 2) * (p.choose j : ℤ) :=
      two_pow_dvd_choose_mul_shift (by omega) (by omega) (pow_multiplicity_dvd 2 (p - 1))
    have h3 : (2 : ℤ) ^ (j * t) ∣ z ^ j := by
      rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd (padicValInt_dvd z) j
    have hprod : (2 : ℤ) ^ (r + a + j * t) ∣
        (2 : ℤ) ^ (j - 2) * ((p.choose j : ℤ) * c j * z ^ j) := by
      rw [show (2 : ℤ) ^ (j - 2) * ((p.choose j : ℤ) * c j * z ^ j) =
        ((2 : ℤ) ^ (j - 2) * (p.choose j : ℤ)) * c j * z ^ j by ring, pow_add, pow_add]
      exact mul_dvd_mul (mul_dvd_mul h1 ha) h3
    have hjt : 2 * t + 2 * (j - 2) ≤ j * t := by
      have h1' : 2 * (j - 2) ≤ (j - 2) * t := by nlinarith
      have h2' : j * t = 2 * t + (j - 2) * t := by
        calc j * t = (2 + (j - 2)) * t := by rw [show 2 + (j - 2) = j by omega]
          _ = 2 * t + (j - 2) * t := by ring
      omega
    have hle : (2 : ℤ) ^ (j - 2) * (2 : ℤ) ^ (M + 1) ∣
        (2 : ℤ) ^ (j - 2) * ((p.choose j : ℤ) * c j * z ^ j) := by
      rw [← pow_add]; exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) hprod
    exact (mul_dvd_mul_iff_left (by positivity)).mp hle
  exact not_sum_eq_zero_of_unique_min_two_dvd
    (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hmin hge hsum2

/-! ### Eisenstein Integer Helpers for Nagell's Theorems -/

private abbrev eOmega : EisensteinInt := ⟨0, 1⟩

private abbrev eIota : EisensteinInt := ⟨-1, 2⟩

private theorem eisenstein_sum_re {ι : Type*} (s : Finset ι) (f : ι → EisensteinInt) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, QuadraticAlgebra.re_add, ih]

private theorem eisenstein_sum_im {ι : Type*} (s : Finset ι) (f : ι → EisensteinInt) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, QuadraticAlgebra.im_add, ih]

private theorem eisenstein_intCast_re (c : ℤ) : (c : EisensteinInt).re = c := rfl

private theorem eisenstein_intCast_mul_re (c : ℤ) (w : EisensteinInt) :
    ((c : EisensteinInt) * w).re = c * w.re := by simp

private theorem eisenstein_intCast_mul_im (c : ℤ) (w : EisensteinInt) :
    ((c : EisensteinInt) * w).im = c * w.im := by simp

private theorem eOmega_pow_mod_six (m : ℕ) : eOmega ^ m = eOmega ^ (m % 6) := by
  have h6 : eOmega ^ (6 * (m / 6)) = 1 := by
    rw [pow_mul, show eOmega ^ 6 = 1 by decide, one_pow]
  calc eOmega ^ m = eOmega ^ (6 * (m / 6) + m % 6) := by rw [Nat.div_add_mod]
    _ = eOmega ^ (6 * (m / 6)) * eOmega ^ (m % 6) := pow_add _ _ _
    _ = eOmega ^ (m % 6) := by rw [h6, one_mul]

private theorem star_eOmega_pow_mod_six (m : ℕ) :
    (star eOmega) ^ m = (star eOmega) ^ (m % 6) := by
  rw [← star_pow, eOmega_pow_mod_six, star_pow]

private theorem prime_ge_five_mod_six {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h3 : p % 3 ≠ 0 := fun h0 => by
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  omega

private theorem unit_pm_of_eisenstein_int_dvd_one {b : ℤ} (h : (b : EisensteinInt) ∣ 1) :
    b = 1 ∨ b = -1 := by
  have hnat : b.natAbs ^ 2 = 1 := Nat.dvd_one.mp (by
    simpa [EisensteinInt.natNorm_intCast] using map_dvd EisensteinInt.natNorm h)
  have h1 : b.natAbs = 1 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · rw [show b.natAbs = 0 by omega] at hnat; norm_num at hnat
    · nlinarith
  rcases Int.natAbs_eq b with h' | h' <;> rw [h1] at h' <;> omega

private theorem eisenstein_exists_pow_of_mul_star_eq_pow {α : EisensteinInt} {y p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p)
    (hcop : ∀ d : EisensteinInt, d ∣ α → d ∣ star α → IsUnit d)
    (hmul : α * star α = (y : EisensteinInt) ^ p) :
    ∃ γ : EisensteinInt, γ ^ p = α ∧ γ.norm = y := by
  have : IsDomain EisensteinInt := EisensteinInt.isDomain
  have : UniqueFactorizationMonoid EisensteinInt := EisensteinInt.uniqueFactorizationMonoid
  let : GCDMonoid EisensteinInt := UniqueFactorizationMonoid.toGCDMonoid EisensteinInt
  have hgcd : IsUnit (gcd α (star α)) := hcop _ (gcd_dvd_left _ _) (gcd_dvd_right _ _)
  obtain ⟨β, u, hu⟩ := exists_associated_pow_of_mul_eq_pow hgcd hmul
  have hu6 : (u : EisensteinInt) ^ 6 = 1 := by
    have hmem := EisensteinInt.mem_unitFinset_iff_isUnit.mpr u.isUnit
    rw [EisensteinInt.unitFinset_def] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h <;> rw [h] <;> decide
  obtain ⟨v, hv⟩ : ∃ v : EisensteinInt, v ^ p = u := by
    rcases prime_ge_five_mod_six hp hp5 with h | h
    · refine ⟨u, ?_⟩
      have h6 : (u : EisensteinInt) ^ (6 * (p / 6)) = 1 := by rw [pow_mul, hu6, one_pow]
      calc (u : EisensteinInt) ^ p = (u : EisensteinInt) ^ (6 * (p / 6) + 1) := by congr 1; omega
        _ = (u : EisensteinInt) ^ (6 * (p / 6)) * u := pow_succ _ _
        _ = u := by rw [h6, one_mul]
    · refine ⟨(u : EisensteinInt) ^ 5, ?_⟩
      have h6 : (u : EisensteinInt) ^ (6 * (5 * (p / 6) + 4)) = 1 := by rw [pow_mul, hu6, one_pow]
      calc ((u : EisensteinInt) ^ 5) ^ p =
            (u : EisensteinInt) ^ (6 * (5 * (p / 6) + 4) + 1) := by rw [← pow_mul]; congr 1; omega
        _ = (u : EisensteinInt) ^ (6 * (5 * (p / 6) + 4)) * u := pow_succ _ _
        _ = u := by rw [h6, one_mul]
  refine ⟨β * v, by rw [mul_pow, hv, hu], ?_⟩
  have hnorm_pow : (EisensteinInt.natNorm (β * v)) ^ p = y ^ p := by
    rw [← map_pow, mul_pow, hv, hu]
    have h1 : (α.norm : EisensteinInt) = (((y ^ p : ℕ) : ℤ) : EisensteinInt) := by
      rw [← EisensteinInt.mul_star_eq_norm, hmul]; push_cast; rfl
    have hα : (EisensteinInt.natNorm α : ℤ) = ((y ^ p : ℕ) : ℤ) := by
      rw [EisensteinInt.coe_natNorm]; exact congrArg QuadraticAlgebra.re h1
    exact_mod_cast hα
  rw [← EisensteinInt.coe_natNorm, Nat.pow_left_injective (by omega : p ≠ 0) hnorm_pow]

private theorem eOmega_sub_star_pow_im_cases (m : ℕ) :
    ((eOmega ^ m - (star eOmega) ^ m).im = 0 ∧ (m % 6 = 0 ∨ m % 6 = 3)) ∨
    ((eOmega ^ m - (star eOmega) ^ m).im = 2 ∧ (m % 6 = 1 ∨ m % 6 = 2)) ∨
    ((eOmega ^ m - (star eOmega) ^ m).im = -2 ∧ (m % 6 = 4 ∨ m % 6 = 5)) := by
  rw [eOmega_pow_mod_six, star_eOmega_pow_mod_six]
  have h0 : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
  rcases h0 with h | h | h | h | h | h <;> rw [h]
  · exact Or.inl ⟨by decide, Or.inl rfl⟩
  · exact Or.inr (Or.inl ⟨by decide, Or.inl rfl⟩)
  · exact Or.inr (Or.inl ⟨by decide, Or.inr rfl⟩)
  · exact Or.inl ⟨by decide, Or.inr rfl⟩
  · exact Or.inr (Or.inr ⟨by decide, Or.inl rfl⟩)
  · exact Or.inr (Or.inr ⟨by decide, Or.inr rfl⟩)

private theorem two_dvd_eOmega_sub_star_pow_im (m : ℕ) :
    (2 : ℤ) ∣ (eOmega ^ m - (star eOmega) ^ m).im := by
  rcases eOmega_sub_star_pow_im_cases m with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; exact dvd_zero 2
  · rw [h]
  · rw [h]; exact ⟨-1, by norm_num⟩

private theorem nagell_one_two_adic_contradiction {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {z : ℤ} (hz : z ≠ 0) (h4 : (4 : ℤ) ∣ z)
    (heq : ((((1 + z : ℤ) : EisensteinInt) + eIota) ^ p -
      (((1 + z : ℤ) : EisensteinInt) - eIota) ^ p).im =
      (((1 : EisensteinInt) + eIota) ^ p - ((1 : EisensteinInt) - eIota) ^ p).im) : False := by
  have h1p : (1 : EisensteinInt) + eIota = (2 : EisensteinInt) * eOmega := by decide
  have h1m : (1 : EisensteinInt) - eIota = (2 : EisensteinInt) * star eOmega := by decide
  set c : ℕ → ℤ := fun j =>
    (2 : ℤ) ^ (p - j) * (eOmega ^ (p - j) - (star eOmega) ^ (p - j)).im
  have hsum_full : ∑ j ∈ Finset.range (p + 1), (p.choose j : ℤ) * c j * z ^ j =
      (((2 : EisensteinInt) * eOmega) ^ p - ((2 : EisensteinInt) * star eOmega) ^ p).im := by
    have hterm : ∀ j, (p.choose j : ℤ) * c j * z ^ j =
        ((z : EisensteinInt) ^ j * ((2 : EisensteinInt) * eOmega) ^ (p - j) *
          (p.choose j : EisensteinInt) -
          (z : EisensteinInt) ^ j * ((2 : EisensteinInt) * star eOmega) ^ (p - j) *
          (p.choose j : EisensteinInt)).im := fun j => by
      rw [show (z : EisensteinInt) ^ j * ((2 : EisensteinInt) * eOmega) ^ (p - j) *
        (p.choose j : EisensteinInt) -
        (z : EisensteinInt) ^ j * ((2 : EisensteinInt) * star eOmega) ^ (p - j) *
        (p.choose j : EisensteinInt) =
        (((p.choose j : ℤ) * (2 : ℤ) ^ (p - j) * z ^ j : ℤ) : EisensteinInt) *
          (eOmega ^ (p - j) - (star eOmega) ^ (p - j)) by
          rw [mul_pow, mul_pow]; push_cast; ring, eisenstein_intCast_mul_im]
      simp only [c]; ring
    simp_rw [hterm]
    rw [← eisenstein_sum_im, Finset.sum_sub_distrib, ← add_pow, ← add_pow,
      show (z : EisensteinInt) + (2 : EisensteinInt) * eOmega =
        ((1 + z : ℤ) : EisensteinInt) + eIota by push_cast; rw [← h1p]; ring,
      show (z : EisensteinInt) + (2 : EisensteinInt) * star eOmega =
        ((1 + z : ℤ) : EisensteinInt) - eIota by push_cast; rw [← h1m]; ring, heq, h1p, h1m]
  rw [sum_range_split_ends hp.two_le] at hsum_full
  have hsum_Icc : ∑ j ∈ Finset.Icc 1 (p - 1), (p.choose j : ℤ) * c j * z ^ j = 0 := by
    have h0 : (p.choose 0 : ℤ) * c 0 * z ^ 0 =
        (((2 : EisensteinInt) * eOmega) ^ p - ((2 : EisensteinInt) * star eOmega) ^ p).im := by
      rw [show ((2 : EisensteinInt) * eOmega) ^ p - ((2 : EisensteinInt) * star eOmega) ^ p =
        (((2 : ℤ) ^ p : ℤ) : EisensteinInt) * (eOmega ^ p - (star eOmega) ^ p) by
        rw [mul_pow, mul_pow]; push_cast; ring, eisenstein_intCast_mul_im]; simp [c]
    have hp0 : (p.choose p : ℤ) * c p * z ^ p = 0 := by simp [c]
    rw [h0, hp0] at hsum_full; linarith
  rcases prime_ge_five_mod_six hp hp5 with hp6 | hp6
  · refine two_adic_j2_contra hp (by omega) hz h4 (a₀ := p - 1) (c₀ := -1)
      (by omega) hsum_Icc ?_ ?_ ?_
    · rcases eOmega_sub_star_pow_im_cases (p - 1) with ⟨h0, _⟩ | ⟨_, hb⟩ | ⟨_, hb⟩
      · simp only [c, h0, mul_zero]
      · omega
      · omega
    · rcases eOmega_sub_star_pow_im_cases (p - 2) with ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨h2, _⟩
      · omega
      · omega
      · simp only [c, h2, show p - 1 = (p - 2) + 1 by omega, pow_succ]; ring
    · intro j hj; simp only [Finset.mem_Icc] at hj
      exact ⟨p - j + 1, by
        rw [pow_succ]; exact mul_dvd_mul_left _ (two_dvd_eOmega_sub_star_pow_im (p - j)), by omega⟩
  · refine two_adic_j1_contra hp (by omega) hz h4 (a₀ := p) (c₀ := -1) (by omega) hsum_Icc ?_ ?_
    · rcases eOmega_sub_star_pow_im_cases (p - 1) with ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨h2, _⟩
      · omega
      · omega
      · simp only [c, h2]; conv_rhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
        ring
    · intro j hj; simp only [Finset.mem_Icc] at hj
      exact ⟨p - j + 1, by
        rw [pow_succ]; exact mul_dvd_mul_left _ (two_dvd_eOmega_sub_star_pow_im (p - j)), by omega⟩

private theorem nagell_two_two_adic_contradiction {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {z : ℤ} (hz : z ≠ 0) (h4 : (4 : ℤ) ∣ z)
    (heq : (((1 : EisensteinInt) + ((1 + z : ℤ) : EisensteinInt) * eIota) ^ p +
      ((1 : EisensteinInt) - ((1 + z : ℤ) : EisensteinInt) * eIota) ^ p).re =
      (((1 : EisensteinInt) + eIota) ^ p + ((1 : EisensteinInt) - eIota) ^ p).re) : False := by
  have h1p : (1 : EisensteinInt) + eIota = (2 : EisensteinInt) * eOmega := by decide
  have h1m : (1 : EisensteinInt) - eIota = (2 : EisensteinInt) * star eOmega := by decide
  set β : ℕ → ℕ → ℤ := fun m j =>
    (eOmega ^ m * eIota ^ j + (star eOmega) ^ m * (-eIota) ^ j).re
  set c : ℕ → ℤ := fun j => (2 : ℤ) ^ (p - j) * β (p - j) j
  have hsum_full : ∑ j ∈ Finset.range (p + 1), (p.choose j : ℤ) * c j * z ^ j =
      (((2 : EisensteinInt) * eOmega) ^ p + ((2 : EisensteinInt) * star eOmega) ^ p).re := by
    have hterm : ∀ j, (p.choose j : ℤ) * c j * z ^ j =
        (((z : EisensteinInt) * eIota) ^ j * ((2 : EisensteinInt) * eOmega) ^ (p - j) *
          (p.choose j : EisensteinInt) +
          ((z : EisensteinInt) * (-eIota)) ^ j * ((2 : EisensteinInt) * star eOmega) ^ (p - j) *
          (p.choose j : EisensteinInt)).re := fun j => by
      rw [show ((z : EisensteinInt) * eIota) ^ j * ((2 : EisensteinInt) * eOmega) ^ (p - j) *
        (p.choose j : EisensteinInt) +
        ((z : EisensteinInt) * (-eIota)) ^ j * ((2 : EisensteinInt) * star eOmega) ^ (p - j) *
        (p.choose j : EisensteinInt) =
        (((p.choose j : ℤ) * (2 : ℤ) ^ (p - j) * z ^ j : ℤ) : EisensteinInt) *
          (eOmega ^ (p - j) * eIota ^ j + (star eOmega) ^ (p - j) * (-eIota) ^ j) by
          rw [mul_pow, mul_pow, mul_pow, mul_pow]; push_cast; ring, eisenstein_intCast_mul_re]
      simp only [c, β]; ring
    simp_rw [hterm]
    rw [← eisenstein_sum_re, Finset.sum_add_distrib, ← add_pow, ← add_pow,
      show (z : EisensteinInt) * eIota + (2 : EisensteinInt) * eOmega =
        (1 : EisensteinInt) + ((1 + z : ℤ) : EisensteinInt) * eIota by
          push_cast; rw [← h1p]; ring,
      show (z : EisensteinInt) * (-eIota) + (2 : EisensteinInt) * star eOmega =
        (1 : EisensteinInt) - ((1 + z : ℤ) : EisensteinInt) * eIota by
          push_cast; rw [← h1m]; ring, heq, h1p, h1m]
  rw [sum_range_split_ends hp.two_le] at hsum_full
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  have hsum_Icc : ∑ j ∈ Finset.Icc 1 (p - 1), (p.choose j : ℤ) * c j * z ^ j = 0 := by
    have h0 : (p.choose 0 : ℤ) * c 0 * z ^ 0 =
        (((2 : EisensteinInt) * eOmega) ^ p + ((2 : EisensteinInt) * star eOmega) ^ p).re := by
      rw [show ((2 : EisensteinInt) * eOmega) ^ p + ((2 : EisensteinInt) * star eOmega) ^ p =
        (((2 : ℤ) ^ p : ℤ) : EisensteinInt) * (eOmega ^ p + (star eOmega) ^ p) by
        rw [mul_pow, mul_pow]; push_cast; ring, eisenstein_intCast_mul_re]; simp [c, β]
    have hp0 : (p.choose p : ℤ) * c p * z ^ p = 0 := by
      have hβp : β 0 p = 0 := by
        simp only [β, pow_zero, one_mul, hodd_p.neg_pow, add_neg_cancel]; rfl
      simp [c, hβp]
    rw [h0, hp0] at hsum_full; linarith
  rcases prime_ge_five_mod_six hp hp5 with hp6 | hp6
  · refine two_adic_j2_contra hp (by omega) hz h4 (a₀ := p - 2) (c₀ := -3)
      (by omega) hsum_Icc ?_ ?_ ?_
    · have hβ1 : β (p - 1) 1 = 0 := by
        dsimp only [β]
        rw [eOmega_pow_mod_six, star_eOmega_pow_mod_six, show (p - 1) % 6 = 0 by omega]; decide
      simp [c, hβ1]
    · have hβ2 : β (p - 2) 2 = -3 := by
        dsimp only [β]
        rw [eOmega_pow_mod_six, star_eOmega_pow_mod_six, show (p - 2) % 6 = 5 by omega]; decide
      simp only [c, hβ2]; ring
    · intro j hj; simp only [Finset.mem_Icc] at hj
      exact ⟨p - j, dvd_mul_right _ _, by omega⟩
  · refine two_adic_j1_contra hp (by omega) hz h4 (a₀ := p - 1) (c₀ := 3) (by omega) hsum_Icc ?_ ?_
    · have hβ1 : β (p - 1) 1 = 3 := by
        dsimp only [β]
        rw [eOmega_pow_mod_six, star_eOmega_pow_mod_six, show (p - 1) % 6 = 4 by omega]; decide
      simp only [c, hβ1]; ring
    · intro j hj; simp only [Finset.mem_Icc] at hj
      exact ⟨p - j, dvd_mul_right _ _, by omega⟩

end PaperLib.NumberTheory.Diophantine.DyadicPowerObstructions

/-! ### Public Main Theorems and Sharpness Witnesses -/

namespace Nat

public section

open PaperLib.NumberTheory.Diophantine.DyadicPowerObstructions

/-- **Størmer's Theorem (1897)**: for any odd prime $p \ge 3$, the only natural-number solution
to $x^2 + 1 = 2 y^p$ is $x = 1, y = 1$. Derived from
`PaperLib.NumberTheory.Diophantine.PellPowerPrime`. -/
theorem sq_add_one_eq_two_mul_pow_prime_of_three_le {p x y : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (h : x ^ 2 + 1 = 2 * y ^ p) : x = 1 ∧ y = 1 :=
  sq_add_one_eq_two_mul_pow_odd_prime hp (hp.odd_of_ne_two (by omega)) h

/-- **Lebesgue's Theorem (1850)**: for any odd prime $p \ge 3$, the equation $x^2 + 1 = y^p$ has
no natural-number solution with $x \ge 1$. Derived from
`PaperLib.NumberTheory.Diophantine.QuarticDescent`. -/
theorem sq_add_one_ne_pow_odd_prime {p x y : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hx : 1 ≤ x) :
    x ^ 2 + 1 ≠ y ^ p := by
  intro h
  have _ := hp.odd_of_ne_two (by linarith [hp3])
  have hZ : (x : ℤ) ^ 2 + 1 = (y : ℤ) ^ p := by exact_mod_cast h
  have hx0 : (x : ℤ) = 0 := (_root_.Int.sq_add_one_eq_pow_iff (by omega : 2 ≤ p)).mp hZ |>.1
  omega

/-- **Nagell's First Theorem (1921)**: for any prime $p \ge 5$, the equation
$x^2 + x + 1 = y^p$ has no natural-number solution with $x \ge 1$. -/
theorem sq_add_self_add_one_ne_pow_prime_of_five_le {p x y : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hx : 1 ≤ x) : x ^ 2 + x + 1 ≠ y ^ p := by
  intro h
  have hy2 : 2 ≤ y := by
    by_contra hy_lt
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (show y ≤ 1 by omega) with rfl | rfl
    · rw [zero_pow (by omega)] at h; omega
    · simp at h; nlinarith
  have h3_ndvd_y : ¬ 3 ∣ y := fun h3y => by
    have h9 : 9 ∣ x ^ 2 + x + 1 := by
      rw [h]
      simpa using dvd_trans (Nat.pow_dvd_pow 3 (show 2 ≤ p by omega)) (pow_dvd_pow_of_dvd h3y p)
    set q := x / 9; set r := x % 9
    have h9r : 9 ∣ r ^ 2 + r + 1 := by
      rw [(Nat.div_add_mod x 9).symm] at h9
      rw [show (9 * q + r) ^ 2 + (9 * q + r) + 1 =
        9 * (9 * q ^ 2 + 2 * q * r + q) + (r ^ 2 + r + 1) by ring] at h9
      exact (Nat.dvd_add_right ⟨9 * q ^ 2 + 2 * q * r + q, rfl⟩).mp h9
    have hc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
    rcases hc with h' | h' | h' | h' | h' | h' | h' | h' | h' <;> rw [h'] at h9r <;> omega
  set α : EisensteinInt := ⟨(x : ℤ), 1⟩
  have hcast : (x : ℤ) ^ 2 + (x : ℤ) * 1 + 1 ^ 2 = (y : ℤ) ^ p := by
    have := congrArg (Nat.cast : ℕ → ℤ) h; push_cast at this; linarith
  have hmul : α * star α = (y : EisensteinInt) ^ p := by
    rw [EisensteinInt.mul_star_eq_norm, EisensteinInt.norm_mk, hcast]; push_cast; rfl
  have hα_sub : α - star α = eIota := by rw [EisensteinInt.star_mk]; ext <;> simp [α]
  have hcop : ∀ d : EisensteinInt, d ∣ α → d ∣ star α → IsUnit d := by
    intro d ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩
    have hd_sub : d ∣ eIota := ⟨q₁ - q₂, by rw [← hα_sub, hq₂, hq₁]; ring⟩
    have hdvd3 : EisensteinInt.natNorm d ∣ 3 := by
      have h3 : EisensteinInt.natNorm eIota = 3 := by
        rw [EisensteinInt.natNorm_def, EisensteinInt.norm_mk]; norm_num
      rw [← h3]; exact map_dvd EisensteinInt.natNorm hd_sub
    have hdvd_yp : EisensteinInt.natNorm d ∣ y ^ p := by
      have hαn : EisensteinInt.natNorm α = y ^ p := by
        rw [EisensteinInt.natNorm_def, EisensteinInt.norm_mk, hcast, ← Nat.cast_pow,
          Int.natAbs_natCast]
      rw [← hαn]; exact map_dvd EisensteinInt.natNorm ⟨q₁, hq₁⟩
    rw [← EisensteinInt.natNorm_eq_one_iff]
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd3 with h1 | h3
    · exact h1
    · exfalso; rw [h3] at hdvd_yp
      exact h3_ndvd_y (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd_yp)
  obtain ⟨γ, hγ_pow, hγ_norm⟩ := eisenstein_exists_pow_of_mul_star_eq_pow hp hp5 hcop hmul
  set a := γ.re; set b := γ.im
  have hsub_dvd : (b : EisensteinInt) * eIota ∣ 1 * eIota := by
    have hγ_sub : γ - star γ = (b : EisensteinInt) * eIota := by
      have hγ_mk : γ = ⟨a, b⟩ := rfl
      rw [hγ_mk, EisensteinInt.star_mk]; ext <;> simp [eIota]; ring
    rw [one_mul, ← hγ_sub, ← hα_sub, ← hγ_pow, star_pow]
    exact sub_dvd_pow_sub_pow γ (star γ) p
  have : IsDomain EisensteinInt := EisensteinInt.isDomain
  have hb_pm : b = 1 ∨ b = -1 := unit_pm_of_eisenstein_int_dvd_one
    ((mul_dvd_mul_iff_right fun h0 => by
      have := congrArg QuadraticAlgebra.re h0; simp at this).mp hsub_dvd)
  set s₀ := 2 * a + b; set s₁ := b * s₀
  have h2γ : (2 : EisensteinInt) * γ = (s₀ : EisensteinInt) + (b : EisensteinInt) * eIota := by
    ext <;> simp [s₀, a, b, eIota]; ring
  have hs₁_odd : Odd s₁ := by
    rcases hb_pm with hb1 | hb1
    · exact ⟨a, by simp [s₁, s₀, hb1]⟩
    · exact ⟨-a, by simp [s₁, s₀, hb1]; ring⟩
  have hs₁_sq : s₁ ^ 2 + 3 = 4 * (y : ℤ) := by
    have hfn := EisensteinInt.four_mul_norm_eq γ; rw [hγ_norm] at hfn
    rcases hb_pm with hb1 | hb1 <;> simp only [s₁, s₀, a, b] at * <;> rw [hb1] at hfn ⊢ <;> linarith
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  have hpow₁ : (((s₁ : EisensteinInt) + eIota) ^ p - ((s₁ : EisensteinInt) - eIota) ^ p).im =
      b * (2 : ℤ) ^ (p + 1) := by
    have h1 : (s₁ : EisensteinInt) + eIota = (b : EisensteinInt) * ((2 : EisensteinInt) * γ) := by
      rw [h2γ]; rcases hb_pm with hb1 | hb1 <;> simp only [s₁, hb1] <;> push_cast <;> ring
    have h2 : (s₁ : EisensteinInt) - eIota =
        (b : EisensteinInt) * ((2 : EisensteinInt) * star γ) := by
      have hstar : star ((s₁ : EisensteinInt) + eIota) = (s₁ : EisensteinInt) - eIota := by
        rw [EisensteinInt.star_mk]; ext <;> simp [eIota]; ring
      rw [← hstar, h1, star_mul, star_mul,
        show star (b : EisensteinInt) = (b : EisensteinInt) by ext <;> simp,
        show star (2 : EisensteinInt) = (2 : EisensteinInt) by ext <;> simp]; ring
    have hbp : (b : EisensteinInt) ^ p = (b : EisensteinInt) := by
      rcases hb_pm with hb1 | hb1
      · rw [hb1]; simp
      · rw [hb1]; push_cast; exact hodd_p.neg_one_pow
    rw [h1, h2, mul_pow, mul_pow, mul_pow, mul_pow, hbp, ← mul_sub, ← mul_sub,
      ← star_pow, hγ_pow, hα_sub,
      show (b : EisensteinInt) * ((2 : EisensteinInt) ^ p * eIota) =
        ((b * (2 : ℤ) ^ p : ℤ) : EisensteinInt) * eIota by push_cast; ring,
      eisenstein_intCast_mul_im]
    simp only [pow_succ]; ring
  set σ : ℤ := if p % 6 = 1 then 1 else -1
  have hone_im : (((1 : EisensteinInt) + eIota) ^ p - ((1 : EisensteinInt) - eIota) ^ p).im =
      σ * (2 : ℤ) ^ (p + 1) := by
    rw [show (1 : EisensteinInt) + eIota = (2 : EisensteinInt) * eOmega by decide,
      show (1 : EisensteinInt) - eIota = (2 : EisensteinInt) * star eOmega by decide,
      mul_pow, mul_pow, ← mul_sub,
      show (2 : EisensteinInt) ^ p = (((2 : ℤ) ^ p : ℤ) : EisensteinInt) by push_cast; rfl,
      eisenstein_intCast_mul_im]
    rcases prime_ge_five_mod_six hp hp5 with hp6 | hp6
    · rcases eOmega_sub_star_pow_im_cases p with ⟨_, hb⟩ | ⟨h2, _⟩ | ⟨_, hb⟩
      · omega
      · rw [h2]; simp [σ, hp6, pow_succ]
      · omega
    · rcases eOmega_sub_star_pow_im_cases p with ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨h2, _⟩
      · omega
      · omega
      · rw [h2]; simp [σ, show p % 6 ≠ 1 by omega, pow_succ]
  have hb_eq_σ : b = σ := by
    have hexp : ∀ u : ℤ,
        (((u : EisensteinInt) + eIota) ^ p - ((u : EisensteinInt) - eIota) ^ p).im ≡
          (2 * eIota ^ p).im [ZMOD p] := fun u => by
      obtain ⟨q₁, hq₁⟩ := add_pow_eq_add_pow_add_prime_mul hp (u : EisensteinInt) eIota
      obtain ⟨q₂, hq₂⟩ := add_pow_eq_add_pow_add_prime_mul hp (u : EisensteinInt) (-eIota)
      have hd : ((u : EisensteinInt) + eIota) ^ p - ((u : EisensteinInt) - eIota) ^ p =
          2 * eIota ^ p + ((p : ℤ) : EisensteinInt) * (q₁ - q₂) := by
        rw [sub_eq_add_neg (u : EisensteinInt) eIota, hq₁, hq₂, hodd_p.neg_pow]; push_cast; ring
      have him := congrArg QuadraticAlgebra.im hd
      rw [QuadraticAlgebra.im_add, eisenstein_intCast_mul_im] at him
      rw [Int.modEq_iff_dvd]; exact ⟨-(q₁ - q₂).im, by linarith⟩
    have hmod := (hexp s₁).trans (hexp 1).symm
    simp only [Int.cast_one] at hmod
    rw [hpow₁, hone_im, Int.modEq_iff_dvd] at hmod
    have hdiff : (p : ℤ) ∣ (b - σ) * (2 : ℤ) ^ (p + 1) := by
      have : σ * (2 : ℤ) ^ (p + 1) - b * (2 : ℤ) ^ (p + 1) =
          -((b - σ) * (2 : ℤ) ^ (p + 1)) := by ring
      exact dvd_neg.mp (this ▸ hmod)
    exact sign_eq_of_prime_dvd_mul_two_pow hp (by omega) hb_pm
      (by simp only [σ]; split_ifs <;> simp) hdiff
  have him_eq : (((s₁ : EisensteinInt) + eIota) ^ p - ((s₁ : EisensteinInt) - eIota) ^ p).im =
      (((1 : EisensteinInt) + eIota) ^ p - ((1 : EisensteinInt) - eIota) ^ p).im := by
    rw [hpow₁, hone_im, hb_eq_σ]
  obtain ⟨ε, hε_pm, h4⟩ := int_odd_choose_sign_mod_four hs₁_odd
  set w := ε * s₁
  have hw_sq : w ^ 2 + 3 = 4 * (y : ℤ) := by
    rcases hε_pm with rfl | rfl <;> simp only [w] <;> linarith
  have hw_im : (((w : EisensteinInt) + eIota) ^ p - ((w : EisensteinInt) - eIota) ^ p).im =
      (((1 : EisensteinInt) + eIota) ^ p - ((1 : EisensteinInt) - eIota) ^ p).im := by
    rcases hε_pm with rfl | rfl
    · simpa [w] using him_eq
    · have heq_neg : (((-s₁ : ℤ) : EisensteinInt) + eIota) ^ p -
          (((-s₁ : ℤ) : EisensteinInt) - eIota) ^ p =
          ((s₁ : EisensteinInt) + eIota) ^ p - ((s₁ : EisensteinInt) - eIota) ^ p := by
        rw [show ((-s₁ : ℤ) : EisensteinInt) + eIota = -((s₁ : EisensteinInt) - eIota) by
          push_cast; ring,
          show ((-s₁ : ℤ) : EisensteinInt) - eIota = -((s₁ : EisensteinInt) + eIota) by
          push_cast; ring, hodd_p.neg_pow, hodd_p.neg_pow]; ring
      rw [show w = -s₁ by simp [w], heq_neg]; exact him_eq
  set z := w - 1
  by_cases hz : z = 0
  · rw [show w = 1 by omega] at hw_sq; omega
  · rw [show w = 1 + z by omega] at hw_im
    exact nagell_one_two_adic_contradiction hp hp5 hz h4 hw_im

/-- **Nagell's Second Theorem (1921)**: for any prime $p \ge 5$, the equation
$x^2 + x + 1 = 3 y^p$ has no natural-number solution with $x \ge 2$. -/
theorem sq_add_self_add_one_ne_three_mul_pow_prime_of_five_le {p x y : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (hx : 2 ≤ x) : x ^ 2 + x + 1 ≠ 3 * y ^ p := by
  intro h
  have h3_dvd : 3 ∣ x - 1 := by
    set q := x / 3; set r := x % 3
    have h3x : 3 ∣ x ^ 2 + x + 1 := ⟨y ^ p, h⟩
    have h3r : 3 ∣ r ^ 2 + r + 1 := by
      rw [(Nat.div_add_mod x 3).symm] at h3x
      rw [show (3 * q + r) ^ 2 + (3 * q + r) + 1 =
        3 * (3 * q ^ 2 + 2 * q * r + q) + (r ^ 2 + r + 1) by ring] at h3x
      exact (Nat.dvd_add_right ⟨3 * q ^ 2 + 2 * q * r + q, rfl⟩).mp h3x
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with h' | h' | h' <;> rw [h'] at h3r <;> omega
  obtain ⟨k, hk⟩ := h3_dvd
  have hy_pow : y ^ p = 3 * k ^ 2 + 3 * k + 1 := by
    rw [show x = 3 * k + 1 by omega] at h; linarith
  have hy2 : 2 ≤ y := by
    by_contra hy_lt
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (show y ≤ 1 by omega) with rfl | rfl
    · rw [zero_pow (by omega)] at hy_pow; omega
    · simp at hy_pow; omega
  set α : EisensteinInt := ⟨-(k : ℤ), 2 * (k : ℤ) + 1⟩
  have hmul : α * star α = (y : EisensteinInt) ^ p := by
    rw [EisensteinInt.mul_star_eq_norm, EisensteinInt.norm_mk]
    have hcast : (-(k : ℤ)) ^ 2 + -(k : ℤ) * (2 * (k : ℤ) + 1) + (2 * (k : ℤ) + 1) ^ 2 =
        (y : ℤ) ^ p := by
      have := congrArg (Nat.cast : ℕ → ℤ) hy_pow; push_cast at this; linarith
    rw [hcast]; push_cast; rfl
  have hsum_one : α + star α = 1 := by rw [EisensteinInt.star_mk]; ext <;> simp [α]; ring
  have hcop : ∀ d : EisensteinInt, d ∣ α → d ∣ star α → IsUnit d :=
    fun _ hd1 hd2 => isUnit_of_dvd_one (hsum_one ▸ dvd_add hd1 hd2)
  obtain ⟨γ, hγ_pow, hγ_norm⟩ := eisenstein_exists_pow_of_mul_star_eq_pow hp hp5 hcop hmul
  set a := γ.re; set b := γ.im; set u := 2 * a + b; set v := b
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  have hu_pm : u = 1 ∨ u = -1 := unit_pm_of_eisenstein_int_dvd_one (by
    have hγ_add : γ + star γ = (u : EisensteinInt) := by
      have hγ_mk : γ = ⟨a, b⟩ := rfl
      rw [hγ_mk, EisensteinInt.star_mk]; ext <;> simp [u]; ring
    rw [← hsum_one, ← hγ_pow, star_pow, ← hγ_add]
    exact hodd_p.add_dvd_pow_add_pow γ (star γ))
  have h2γ : (2 : EisensteinInt) * γ = (u : EisensteinInt) + (v : EisensteinInt) * eIota := by
    ext <;> simp [u, v, a, b, eIota]; ring
  set v₁ := u * v
  have hv₁_odd : Odd v₁ := by
    have hv_odd : Odd v := by
      rcases hu_pm with hu1 | hu1
      · exact ⟨-a, by simp only [u, v] at hu1 ⊢; linarith⟩
      · exact ⟨-a - 1, by simp only [u, v] at hu1 ⊢; linarith⟩
    rcases hu_pm with hu1 | hu1
    · simp only [v₁, hu1, one_mul]; exact hv_odd
    · simp only [v₁, hu1, neg_mul, one_mul]; exact hv_odd.neg
  have hv₁_sq : 1 + 3 * v₁ ^ 2 = 4 * (y : ℤ) := by
    have hfn := EisensteinInt.four_mul_norm_eq γ; rw [hγ_norm] at hfn
    change 4 * (y : ℤ) = u ^ 2 + 3 * v ^ 2 at hfn
    rcases hu_pm with hu1 | hu1 <;> simp only [v₁, hu1] at hfn ⊢ <;> linarith
  have hpow₁ : (((1 : EisensteinInt) + (v₁ : EisensteinInt) * eIota) ^ p +
      ((1 : EisensteinInt) - (v₁ : EisensteinInt) * eIota) ^ p).re = u * (2 : ℤ) ^ p := by
    have h1 : (1 : EisensteinInt) + (v₁ : EisensteinInt) * eIota =
        (u : EisensteinInt) * ((2 : EisensteinInt) * γ) := by
      rw [h2γ]; rcases hu_pm with hu1 | hu1 <;> simp only [v₁, hu1] <;> push_cast <;> ring
    have h2 : (1 : EisensteinInt) - (v₁ : EisensteinInt) * eIota =
        (u : EisensteinInt) * ((2 : EisensteinInt) * star γ) := by
      have hstar : star ((1 : EisensteinInt) + (v₁ : EisensteinInt) * eIota) =
          (1 : EisensteinInt) - (v₁ : EisensteinInt) * eIota := by
        rw [EisensteinInt.star_mk]; ext <;> simp [eIota]; ring
      rw [← hstar, h1, star_mul, star_mul,
        show star (u : EisensteinInt) = (u : EisensteinInt) by ext <;> simp,
        show star (2 : EisensteinInt) = (2 : EisensteinInt) by ext <;> simp]; ring
    have hup : (u : EisensteinInt) ^ p = (u : EisensteinInt) := by
      rcases hu_pm with hu1 | hu1
      · rw [hu1]; simp
      · rw [hu1]; push_cast; exact hodd_p.neg_one_pow
    rw [h1, h2, mul_pow, mul_pow, mul_pow, mul_pow, hup, ← mul_add, ← mul_add,
      ← star_pow, hγ_pow, hsum_one, mul_one,
      show (u : EisensteinInt) * (2 : EisensteinInt) ^ p =
        ((u * (2 : ℤ) ^ p : ℤ) : EisensteinInt) by push_cast; rfl,
      eisenstein_intCast_re]
  have hone_re : (((1 : EisensteinInt) + eIota) ^ p +
      ((1 : EisensteinInt) - eIota) ^ p).re = (2 : ℤ) ^ p := by
    have hsum_ω : eOmega ^ p + (star eOmega) ^ p = 1 := by
      rw [eOmega_pow_mod_six, star_eOmega_pow_mod_six]
      rcases prime_ge_five_mod_six hp hp5 with h' | h' <;> rw [h'] <;> decide
    rw [show (1 : EisensteinInt) + eIota = (2 : EisensteinInt) * eOmega by decide,
      show (1 : EisensteinInt) - eIota = (2 : EisensteinInt) * star eOmega by decide,
      mul_pow, mul_pow, ← mul_add, hsum_ω, mul_one,
      show (2 : EisensteinInt) ^ p = (((2 : ℤ) ^ p : ℤ) : EisensteinInt) by push_cast; rfl,
      eisenstein_intCast_re]
  have hu_eq_one : u = 1 := by
    have hmod_fn : ∀ t : ℤ,
        (((1 : EisensteinInt) + (t : EisensteinInt) * eIota) ^ p +
          ((1 : EisensteinInt) - (t : EisensteinInt) * eIota) ^ p).re ≡ 2 [ZMOD p] := fun t => by
      obtain ⟨q₁, hq₁⟩ := add_pow_eq_add_pow_add_prime_mul hp (1 : EisensteinInt)
        ((t : EisensteinInt) * eIota)
      obtain ⟨q₂, hq₂⟩ := add_pow_eq_add_pow_add_prime_mul hp (1 : EisensteinInt)
        (-((t : EisensteinInt) * eIota))
      have h1p : (1 : EisensteinInt) ^ p = 1 := one_pow p
      have hs : ((1 : EisensteinInt) + (t : EisensteinInt) * eIota) ^ p +
          ((1 : EisensteinInt) - (t : EisensteinInt) * eIota) ^ p =
          ((2 : ℤ) : EisensteinInt) + ((p : ℤ) : EisensteinInt) * (q₁ + q₂) := by
        rw [sub_eq_add_neg (1 : EisensteinInt), hq₁, hq₂, hodd_p.neg_pow, h1p]; push_cast; ring
      have hre := congrArg QuadraticAlgebra.re hs
      rw [QuadraticAlgebra.re_add (((2 : ℤ) : EisensteinInt)),
        eisenstein_intCast_re, eisenstein_intCast_mul_re] at hre
      rw [Int.modEq_iff_dvd]; exact ⟨-(q₁ + q₂).re, by linarith⟩
    have hmod2 : (((1 : EisensteinInt) + eIota) ^ p +
        ((1 : EisensteinInt) - eIota) ^ p).re ≡ 2 [ZMOD p] := by
      simpa using hmod_fn 1
    have hmod := (hmod_fn v₁).trans hmod2.symm
    rw [hpow₁, hone_re, Int.modEq_iff_dvd] at hmod
    have hdiff : (p : ℤ) ∣ (u - 1) * (2 : ℤ) ^ p := by
      have : (2 : ℤ) ^ p - u * (2 : ℤ) ^ p = -((u - 1) * (2 : ℤ) ^ p) := by ring
      exact dvd_neg.mp (this ▸ hmod)
    exact sign_eq_of_prime_dvd_mul_two_pow hp (by omega) hu_pm (Or.inl rfl) hdiff
  have hre_eq : (((1 : EisensteinInt) + (v₁ : EisensteinInt) * eIota) ^ p +
      ((1 : EisensteinInt) - (v₁ : EisensteinInt) * eIota) ^ p).re =
      (((1 : EisensteinInt) + eIota) ^ p + ((1 : EisensteinInt) - eIota) ^ p).re := by
    rw [hpow₁, hone_re, hu_eq_one, one_mul]
  obtain ⟨ε, hε_pm, h4⟩ := int_odd_choose_sign_mod_four hv₁_odd
  set w := ε * v₁
  have hw_sq : 1 + 3 * w ^ 2 = 4 * (y : ℤ) := by
    rcases hε_pm with rfl | rfl <;> simp only [w] <;> linarith
  have hw_re : (((1 : EisensteinInt) + (w : EisensteinInt) * eIota) ^ p +
      ((1 : EisensteinInt) - (w : EisensteinInt) * eIota) ^ p).re =
      (((1 : EisensteinInt) + eIota) ^ p + ((1 : EisensteinInt) - eIota) ^ p).re := by
    rcases hε_pm with rfl | rfl
    · simpa [w] using hre_eq
    · have hswap : ((1 : EisensteinInt) + ((-v₁ : ℤ) : EisensteinInt) * eIota) ^ p +
          ((1 : EisensteinInt) - ((-v₁ : ℤ) : EisensteinInt) * eIota) ^ p =
          ((1 : EisensteinInt) + (v₁ : EisensteinInt) * eIota) ^ p +
          ((1 : EisensteinInt) - (v₁ : EisensteinInt) * eIota) ^ p := by push_cast; ring
      rw [show w = -v₁ by simp [w], hswap]; exact hre_eq
  set z := w - 1
  by_cases hz : z = 0
  · rw [show w = 1 by omega] at hw_sq; omega
  · rw [show w = 1 + z by omega] at hw_re
    exact nagell_two_two_adic_contradiction hp hp5 hz h4 hw_re

-- Sharpness check for `Nat.sq_add_one_eq_two_mul_pow_prime_of_three_le`: the prime-exponent
-- hypothesis cannot be dropped to $4$, since $239^2 + 1 = 2 \cdot 13^4$.
example : 239 ^ 2 + 1 = 2 * 13 ^ 4 := by
  decide

-- Sharpness check for `Nat.sq_add_one_ne_pow_odd_prime`: the lower bound $x \ge 1$ cannot be
-- omitted, since $0^2 + 1 = 1^p$ for every exponent $p$.
example (p : ℕ) : 0 ^ 2 + 1 = 1 ^ p := by
  simp

-- Sharpness check for `Nat.sq_add_self_add_one_ne_pow_prime_of_five_le`: the lower bound
-- $p \ge 5$ cannot be weakened to $p = 3$, since $18^2 + 18 + 1 = 7^3$.
example : 18 ^ 2 + 18 + 1 = 7 ^ 3 := by
  decide

-- Sharpness check for `Nat.sq_add_self_add_one_ne_three_mul_pow_prime_of_five_le`: the
-- hypothesis $x \ge 2$ cannot be weakened to $x = 1$, since $1^2 + 1 + 1 = 3 \cdot 1^p$ for every
-- exponent $p$.
example (p : ℕ) : 1 ^ 2 + 1 + 1 = 3 * 1 ^ p := by
  simp

end

end Nat
