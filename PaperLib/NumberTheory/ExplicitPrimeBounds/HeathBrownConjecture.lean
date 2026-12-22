module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
# Heath-Brown's Conjecture on the Least Prime in an Arithmetic Progression

This module defines the canonical open-conjecture `Prop` predicates for Heath-Brown's
conjecture on the least prime in an arithmetic progression (D. R. Heath-Brown, *Almost-primes in
arithmetic progressions and short intervals*, Math. Proc. Cambridge Philos. Soc. 83 (1978),
357--375), in both the existential-exponent form (`Nat.HeathBrownLeastPrimeAPConjecture`) and
the universal-exponent form (`Nat.HeathBrownLeastPrimeAPConjectureStrong`, for every $A > 2$),
together with unfolding lemmas, the implication from the strong to the existential form, and
a verified modulus-$11$ witness across all coprime residue classes.

## Main declarations

- `Nat.HeathBrownLeastPrimeAPConjecture`: existential-exponent Heath-Brown conjecture asserting
  that there exist $A \ge 2$ and $L_0 \ge 3$ such that for all $l \ge L_0$ and all $b$ coprime
  to $l$, there is a prime $p \equiv b \pmod{l}$ with $p < l (\log l)^A$.
- `Nat.heathBrownLeastPrimeAPConjecture_def`, `Nat.heathBrownLeastPrimeAPConjecture_iff`:
  definitional and equivalence characterizations.
- `Nat.HeathBrownLeastPrimeAPConjectureStrong`: strong Heath-Brown conjecture asserting that for
  every $A > 2$ there exists $L_0 \ge 3$ such that for all $l \ge L_0$ and all $b$ coprime
  to $l$, there is a prime $p \equiv b \pmod{l}$ with $p < l (\log l)^A$.
- `Nat.heathBrownLeastPrimeAPConjectureStrong_def`,
  `Nat.heathBrownLeastPrimeAPConjectureStrong_iff`: definitional and equivalence
  characterizations.
- `Nat.HeathBrownLeastPrimeAPConjectureStrong.to_weak`: implication from the strong conjecture
  to the existential-exponent conjecture.
- `Nat.exists_prime_modEq_lt_mul_log_sq_eleven`: concrete witness at $l = 11$ verifying that
  every coprime residue class modulo $11$ contains a prime $p \le 43 < 11 (\log 11)^2$.

## References

* Thomas Wright, *Carmichael numbers and least common multiples of $p-1$*, arXiv:2409.16397
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

/-- **Heath-Brown's least prime in arithmetic progressions conjecture (existential form)**:
there exist $A \ge 2$ and a threshold $L_0 \ge 3$ such that for every modulus $l \ge L_0$ and
every residue $b$ coprime to $l$, there exists a prime $p \equiv b \pmod{l}$ satisfying
$p < l (\log l)^A$. -/
def HeathBrownLeastPrimeAPConjecture : Prop :=
  ∃ A : ℝ, 2 ≤ A ∧ ∃ L₀ : ℕ, 3 ≤ L₀ ∧
    ∀ l : ℕ, L₀ ≤ l → ∀ b : ℕ, Nat.Coprime b l →
      ∃ p : ℕ, p.Prime ∧ p ≡ b [MOD l] ∧
        (p : ℝ) < (l : ℝ) * (Real.log (l : ℝ)) ^ A

/-- Definitional unfolding of `Nat.HeathBrownLeastPrimeAPConjecture`. -/
theorem heathBrownLeastPrimeAPConjecture_def :
    HeathBrownLeastPrimeAPConjecture =
      ∃ A : ℝ, 2 ≤ A ∧ ∃ L₀ : ℕ, 3 ≤ L₀ ∧
        ∀ l : ℕ, L₀ ≤ l → ∀ b : ℕ, Nat.Coprime b l →
          ∃ p : ℕ, p.Prime ∧ p ≡ b [MOD l] ∧
            (p : ℝ) < (l : ℝ) * (Real.log (l : ℝ)) ^ A := rfl

/-- Equivalence characterization of `Nat.HeathBrownLeastPrimeAPConjecture`. -/
theorem heathBrownLeastPrimeAPConjecture_iff :
    HeathBrownLeastPrimeAPConjecture ↔
      ∃ A : ℝ, 2 ≤ A ∧ ∃ L₀ : ℕ, 3 ≤ L₀ ∧
        ∀ l : ℕ, L₀ ≤ l → ∀ b : ℕ, Nat.Coprime b l →
          ∃ p : ℕ, p.Prime ∧ p ≡ b [MOD l] ∧
            (p : ℝ) < (l : ℝ) * (Real.log (l : ℝ)) ^ A := Iff.rfl

/-- **Heath-Brown's least prime in arithmetic progressions conjecture (strong form, 1978)**:
for every real exponent $A > 2$, there exists a threshold $L_0 \ge 3$ such that for every
modulus $l \ge L_0$ and every residue $b$ coprime to $l$, there exists a prime
$p \equiv b \pmod{l}$ satisfying $p < l (\log l)^A$. -/
def HeathBrownLeastPrimeAPConjectureStrong : Prop :=
  ∀ A : ℝ, 2 < A → ∃ L₀ : ℕ, 3 ≤ L₀ ∧
    ∀ l : ℕ, L₀ ≤ l → ∀ b : ℕ, Nat.Coprime b l →
      ∃ p : ℕ, p.Prime ∧ p ≡ b [MOD l] ∧
        (p : ℝ) < (l : ℝ) * (Real.log (l : ℝ)) ^ A

/-- Definitional unfolding of `Nat.HeathBrownLeastPrimeAPConjectureStrong`. -/
theorem heathBrownLeastPrimeAPConjectureStrong_def :
    HeathBrownLeastPrimeAPConjectureStrong =
      ∀ A : ℝ, 2 < A → ∃ L₀ : ℕ, 3 ≤ L₀ ∧
        ∀ l : ℕ, L₀ ≤ l → ∀ b : ℕ, Nat.Coprime b l →
          ∃ p : ℕ, p.Prime ∧ p ≡ b [MOD l] ∧
            (p : ℝ) < (l : ℝ) * (Real.log (l : ℝ)) ^ A := rfl

/-- Equivalence characterization of `Nat.HeathBrownLeastPrimeAPConjectureStrong`. -/
theorem heathBrownLeastPrimeAPConjectureStrong_iff :
    HeathBrownLeastPrimeAPConjectureStrong ↔
      ∀ A : ℝ, 2 < A → ∃ L₀ : ℕ, 3 ≤ L₀ ∧
        ∀ l : ℕ, L₀ ≤ l → ∀ b : ℕ, Nat.Coprime b l →
          ∃ p : ℕ, p.Prime ∧ p ≡ b [MOD l] ∧
            (p : ℝ) < (l : ℝ) * (Real.log (l : ℝ)) ^ A := Iff.rfl

/-- The universal-exponent form of Heath-Brown's conjecture implies the existential-exponent
form (instantiating at $A = 3 > 2$). -/
theorem HeathBrownLeastPrimeAPConjectureStrong.to_weak
    (h : HeathBrownLeastPrimeAPConjectureStrong) :
    HeathBrownLeastPrimeAPConjecture :=
  ⟨3, by norm_num, h 3 (by norm_num)⟩

private lemma two_lt_log_eleven : (2 : ℝ) < Real.log 11 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hexp : Real.exp 2 ≤ (68 / 25 : ℝ) ^ 2 := by
    rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 2
  linarith [show (68 / 25 : ℝ) ^ 2 < 11 by norm_num]

private def leastPrimeModEleven : ℕ → ℕ
  | 1 => 23
  | 2 => 2
  | 3 => 3
  | 4 => 37
  | 5 => 5
  | 6 => 17
  | 7 => 7
  | 8 => 19
  | 9 => 31
  | _ => 43

private lemma leastPrimeModEleven_spec {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 10) :
    (leastPrimeModEleven r).Prime ∧ leastPrimeModEleven r % 11 = r ∧
      leastPrimeModEleven r ≤ 43 := by
  have hall : ∀ k ∈ Finset.Icc 1 10,
      (leastPrimeModEleven k).Prime ∧ leastPrimeModEleven k % 11 = k ∧
        leastPrimeModEleven k ≤ 43 := by decide
  exact hall r (Finset.mem_Icc.mpr ⟨hr1, hr2⟩)

/-- Concrete witness at modulus $l = 11$: every residue $b$ coprime to $11$ contains a prime
$p \le 43 < 11 (\log 11)^2$. -/
theorem exists_prime_modEq_lt_mul_log_sq_eleven {b : ℕ} (hb : Nat.Coprime b 11) :
    ∃ p : ℕ, p.Prime ∧ p ≡ b [MOD 11] ∧ (p : ℝ) < 11 * (Real.log 11) ^ (2 : ℝ) := by
  have hlog : (2 : ℝ) < Real.log 11 := two_lt_log_eleven
  have hbound : (44 : ℝ) < 11 * (Real.log 11) ^ (2 : ℝ) := by
    rw [Real.rpow_two]; nlinarith
  have hne : b % 11 ≠ 0 := by
    intro h0
    have hdvd : 11 ∣ b := Nat.dvd_of_mod_eq_zero h0
    exact absurd (Nat.dvd_gcd hdvd dvd_rfl) (by rw [hb]; decide)
  have hlt : b % 11 < 11 := Nat.mod_lt b (by decide)
  obtain ⟨hp, hmod, hle⟩ :=
    leastPrimeModEleven_spec (Nat.pos_of_ne_zero hne) (Nat.le_of_lt_succ hlt)
  refine ⟨leastPrimeModEleven (b % 11), hp, hmod, ?_⟩
  have hcast : ((leastPrimeModEleven (b % 11) : ℕ) : ℝ) ≤ 43 := by exact_mod_cast hle
  linarith

end Nat
