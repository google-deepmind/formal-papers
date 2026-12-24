module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Basic

/-!
# Heath-Brown's Conjecture on the Least Prime in an Arithmetic Progression

This module distinguishes two conjectural bounds for the least prime in a reduced residue
class: the existential-exponent hypothesis used by Wright
(`PaperLib.ExplicitPrimeBounds.HeathBrownLeastPrimeAPConjectureWeak`) and the uniform
logarithmic-square estimate stated as Heath-Brown's conjecture by Elsholtz (2008), p. 44,
Conjecture 1 (`PaperLib.ExplicitPrimeBounds.HeathBrownLeastPrimeAPConjecture`). It proves the
implication from the latter to the former and gives a modulus-$11$ witness. Neither asymptotic
conjecture is proved.

## Main declarations

- `PaperLib.ExplicitPrimeBounds.HeathBrownLeastPrimeAPConjectureWeak`:
  weaker existential-exponent hypothesis asserting that there exist $A \ge 2$ and $L_0 \ge 3$
  such that for all $l \ge L_0$ and all $b$ coprime to $l$, there is a prime
  $p \equiv b \pmod{l}$ with $p < l (\log l)^A$.
- `PaperLib.ExplicitPrimeBounds.heathBrownLeastPrimeAPConjectureWeak_def`,
  `PaperLib.ExplicitPrimeBounds.heathBrownLeastPrimeAPConjectureWeak_iff`:
  definitional and equivalence characterizations.
- `PaperLib.ExplicitPrimeBounds.HeathBrownLeastPrimeAPConjecture`:
  the uniform endpoint estimate $p \ll l (\log l)^2$ for the least prime in a reduced
  residue class.
- `PaperLib.ExplicitPrimeBounds.heathBrownLeastPrimeAPConjecture_def`,
  `PaperLib.ExplicitPrimeBounds.heathBrownLeastPrimeAPConjecture_iff`:
  definitional and equivalence characterizations.
- `PaperLib.ExplicitPrimeBounds.HeathBrownLeastPrimeAPConjecture.to_weak`:
  implication from the uniform endpoint conjecture to the existential-exponent conjecture.
- `PaperLib.ExplicitPrimeBounds.exists_prime_modEq_lt_mul_log_sq_eleven`:
  concrete witness at $l = 11$ verifying that every coprime residue class modulo $11$
  contains a prime $p \le 43 < 11 (\log 11)^2$.

## References

* D. R. Heath-Brown, *Almost-primes in arithmetic progressions and short intervals*,
  Math. Proc. Cambridge Philos. Soc. **83** (1978), 357–375, p. 357,
  DOI: `10.1017/S0305004100054657`.
* C. Elsholtz, *The number Γ(k) in Waring’s problem*, Acta Arith. **131** (2008),
  p. 44, Conjecture 1, DOI: `10.4064/aa131-1-3`.
* Thomas Wright, *Carmichael numbers and least common multiples of $p-1$*, arXiv:2409.16397
  (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ExplicitPrimeBounds

/-- **Weaker existential-exponent hypothesis**, as used by Wright, §1, (1):
there exist $A \ge 2$ and a threshold $L_0 \ge 3$ such that for every modulus $l \ge L_0$ and
every residue $b$ coprime to $l$, there exists a prime $p \equiv b \pmod{l}$ satisfying
$p < l (\log l)^A$. -/
@[expose] def HeathBrownLeastPrimeAPConjectureWeak : Prop :=
  ∃ A : ℝ, 2 ≤ A ∧ ∃ L₀ : ℕ, 3 ≤ L₀ ∧
    ∀ l : ℕ, L₀ ≤ l → ∀ b : ℕ, _root_.Nat.Coprime b l →
      ∃ p : ℕ, p.Prime ∧ p ≡ b [MOD l] ∧
        (p : ℝ) < (l : ℝ) * (Real.log (l : ℝ)) ^ A

/-- Definitional unfolding of
`PaperLib.ExplicitPrimeBounds.HeathBrownLeastPrimeAPConjectureWeak`. -/
theorem heathBrownLeastPrimeAPConjectureWeak_def :
    HeathBrownLeastPrimeAPConjectureWeak =
      ∃ A : ℝ, 2 ≤ A ∧ ∃ L₀ : ℕ, 3 ≤ L₀ ∧
        ∀ l : ℕ, L₀ ≤ l → ∀ b : ℕ, _root_.Nat.Coprime b l →
          ∃ p : ℕ, p.Prime ∧ p ≡ b [MOD l] ∧
            (p : ℝ) < (l : ℝ) * (Real.log (l : ℝ)) ^ A := rfl

/-- Equivalence characterization of
`PaperLib.ExplicitPrimeBounds.HeathBrownLeastPrimeAPConjectureWeak`. -/
theorem heathBrownLeastPrimeAPConjectureWeak_iff :
    HeathBrownLeastPrimeAPConjectureWeak ↔
      ∃ A : ℝ, 2 ≤ A ∧ ∃ L₀ : ℕ, 3 ≤ L₀ ∧
        ∀ l : ℕ, L₀ ≤ l → ∀ b : ℕ, _root_.Nat.Coprime b l →
          ∃ p : ℕ, p.Prime ∧ p ≡ b [MOD l] ∧
            (p : ℝ) < (l : ℝ) * (Real.log (l : ℝ)) ^ A := Iff.rfl

/-- **Heath-Brown's conjecture**, in the formulation of Elsholtz (2008), p. 44, Conjecture 1:
the least prime in each reduced residue class modulo `l` is $\ll l (\log l)^2$, with one
constant independent of both the modulus and the residue class. -/
@[expose] def HeathBrownLeastPrimeAPConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, 3 ≤ L₀ ∧
    ∀ l : ℕ, L₀ ≤ l → ∀ b : ℕ, _root_.Nat.Coprime b l →
      ∃ p : ℕ, p.Prime ∧ p ≡ b [MOD l] ∧
        (p : ℝ) ≤ C * ((l : ℝ) * (Real.log (l : ℝ)) ^ 2)

/-- Definitional unfolding of
`PaperLib.ExplicitPrimeBounds.HeathBrownLeastPrimeAPConjecture`. -/
theorem heathBrownLeastPrimeAPConjecture_def :
    HeathBrownLeastPrimeAPConjecture =
      ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, 3 ≤ L₀ ∧
        ∀ l : ℕ, L₀ ≤ l → ∀ b : ℕ, _root_.Nat.Coprime b l →
          ∃ p : ℕ, p.Prime ∧ p ≡ b [MOD l] ∧
            (p : ℝ) ≤ C * ((l : ℝ) * (Real.log (l : ℝ)) ^ 2) := rfl

/-- Equivalence characterization of
`PaperLib.ExplicitPrimeBounds.HeathBrownLeastPrimeAPConjecture`. -/
theorem heathBrownLeastPrimeAPConjecture_iff :
    HeathBrownLeastPrimeAPConjecture ↔
      ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, 3 ≤ L₀ ∧
        ∀ l : ℕ, L₀ ≤ l → ∀ b : ℕ, _root_.Nat.Coprime b l →
          ∃ p : ℕ, p.Prime ∧ p ≡ b [MOD l] ∧
            (p : ℝ) ≤ C * ((l : ℝ) * (Real.log (l : ℝ)) ^ 2) := Iff.rfl

/-- The uniform endpoint bound implies the existential-exponent conjecture: for sufficiently
large moduli one more factor of the logarithm absorbs the uniform constant. -/
theorem HeathBrownLeastPrimeAPConjecture.to_weak
    (h : HeathBrownLeastPrimeAPConjecture) : HeathBrownLeastPrimeAPConjectureWeak := by
  obtain ⟨C, _, L, hL, hprime⟩ := h
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.exp C)
  refine ⟨3, by norm_num, max L M, hL.trans (_root_.Nat.le_max_left _ _), ?_⟩
  intro l hl b hb
  have hlL := (_root_.Nat.le_max_left L M).trans hl
  have hlM : (M : ℝ) ≤ l := by exact_mod_cast (_root_.Nat.le_max_right L M).trans hl
  have hl₁ : (1 : ℝ) < l := by exact_mod_cast (show 1 < l by omega)
  have hl₀ := zero_lt_one.trans hl₁
  have hlog : C < Real.log (l : ℝ) := (Real.lt_log_iff_exp_lt hl₀).mpr (hM.trans_le hlM)
  obtain ⟨p, hp, hpb, hpbound⟩ := hprime l hlL b hb
  refine ⟨p, hp, hpb, hpbound.trans_lt ?_⟩
  calc
    C * ((l : ℝ) * Real.log (l : ℝ) ^ 2) = _ := mul_comm _ _
    _ < ((l : ℝ) * Real.log (l : ℝ) ^ 2) * Real.log (l : ℝ) :=
      mul_lt_mul_of_pos_left hlog (mul_pos hl₀ (sq_pos_of_pos (Real.log_pos hl₁)))
    _ = (l : ℝ) * Real.log (l : ℝ) ^ (3 : ℕ) := by ring
    _ = (l : ℝ) * Real.log (l : ℝ) ^ (3 : ℝ) := by
      rw [← Real.rpow_natCast (Real.log (l : ℝ)) 3, _root_.Nat.cast_ofNat]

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
theorem exists_prime_modEq_lt_mul_log_sq_eleven {b : ℕ} (hb : _root_.Nat.Coprime b 11) :
    ∃ p : ℕ, p.Prime ∧ p ≡ b [MOD 11] ∧ (p : ℝ) < 11 * (Real.log 11) ^ (2 : ℝ) := by
  have hlog : (2 : ℝ) < Real.log 11 := two_lt_log_eleven
  have hbound : (44 : ℝ) < 11 * (Real.log 11) ^ (2 : ℝ) := by
    rw [Real.rpow_two]; nlinarith
  have hne : b % 11 ≠ 0 := by
    intro h0
    have hdvd : 11 ∣ b := _root_.Nat.dvd_of_mod_eq_zero h0
    exact absurd (_root_.Nat.dvd_gcd hdvd dvd_rfl) (by rw [hb]; decide)
  have hlt : b % 11 < 11 := _root_.Nat.mod_lt b (by decide)
  obtain ⟨hp, hmod, hle⟩ :=
    leastPrimeModEleven_spec (_root_.Nat.pos_of_ne_zero hne) (_root_.Nat.le_of_lt_succ hlt)
  refine ⟨leastPrimeModEleven (b % 11), hp, hmod, ?_⟩
  have hcast : ((leastPrimeModEleven (b % 11) : ℕ) : ℝ) ≤ 43 := by exact_mod_cast hle
  linarith

end PaperLib.ExplicitPrimeBounds
