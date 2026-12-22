module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Squarefree

/-!
# Power-Free and Powerful Numbers

This module develops foundational arithmetic definitions and basic properties of $r$-free and
$r$-full (powerful) natural numbers and integers, together with prime-factorization
characterizations, modular obstruction lemmas, and concrete separation witnesses:
* `PaperLib.Nat.IsRFree r n`: natural numbers $n$ not divisible by the $r$-th power $p^r$ of any
  prime $p$, recovering $n = 1$ for $r = 1$ and `Squarefree n` for $r = 2$, together with closure
  under divisors (`PaperLib.Nat.isRFree_of_dvd`), monotonicity in $r$ (`PaperLib.Nat.IsRFree.mono`),
  and the prime-factorization characterization `n.factorization p < r` for $n \ne 0$;
* `PaperLib.Nat.IsRFull r n`: natural numbers $n$ ($r$-full, or squarefull/powerful when $r = 2$)
  such that $p \mid n$ implies $p^r \mid n$ for every prime $p$, together with closure under
  multiplication (`PaperLib.Nat.isRFull_mul`), antitonicity in $r$ (`PaperLib.Nat.IsRFull.anti`),
  and the prime-factorization characterization $r \le n.\mathrm{factorization}\ p$ at prime
  divisors $p \mid n$ for $n \ne 0$;
* modular non-membership obstructions (`PaperLib.Nat.not_isRFull_two_of_modEq`,
  `PaperLib.Nat.not_isRFree_and_not_isSquarefull_of_modEq`) showing that $n \equiv q \pmod{q^2}$
  for a prime $q$ prevents $n$ from being squarefull;
* integer extensions `PaperLib.Int.IsRFree r n` and `PaperLib.Int.IsRFull r n`, reduced to `Nat`
  via casts, negation invariance, and `Int.natAbs`, and bridged to `Squarefree` on `ℤ`;
* concrete positive and negative witnesses (`6`, `4`, `72`, `12`).

## Main declarations

- `PaperLib.Nat.IsRFree`, `PaperLib.Nat.isRFree_def`, `PaperLib.Nat.isRFree_iff`,
  `PaperLib.Nat.isRFree_two_iff_squarefree`, `PaperLib.Nat.isRFree_iff_factorization_lt`,
  `PaperLib.Nat.IsRFree.mono`: $r$-free natural numbers and their basic and factorization
  characterizations
- `PaperLib.Nat.IsRFull`, `PaperLib.Nat.isRFull_def`, `PaperLib.Nat.isRFull_iff`,
  `PaperLib.Nat.isRFull_mul`, `PaperLib.Nat.isRFull_iff_le_factorization`,
  `PaperLib.Nat.IsRFull.anti`: $r$-full (powerful) natural numbers and their basic and
  factorization characterizations
- `PaperLib.Nat.not_isRFree_of_prime_pow_dvd`,
  `PaperLib.Nat.not_isRFull_of_prime_dvd_of_not_pow_dvd`,
  `PaperLib.Nat.not_isRFull_two_of_modEq`,
  `PaperLib.Nat.not_isRFree_and_not_isSquarefull_of_modEq`: prime-power and congruence obstruction
  lemmas
- `PaperLib.Int.IsRFree`, `PaperLib.Int.IsRFull`, `PaperLib.Int.isRFree_natCast_iff`,
  `PaperLib.Int.isRFull_natCast_iff`, `PaperLib.Int.isRFree_neg_iff`,
  `PaperLib.Int.isRFull_neg_iff`, `PaperLib.Int.isRFree_natAbs_iff`,
  `PaperLib.Int.isRFull_natAbs_iff`, `PaperLib.Int.isRFree_two_iff_squarefree`,
  `PaperLib.Int.IsRFree.mono`, `PaperLib.Int.IsRFull.anti`: $r$-free and $r$-full integers
- `PaperLib.Nat.isRFree_two_six`, `PaperLib.Nat.not_isRFree_two_four`,
  `PaperLib.Nat.isRFull_two_seventyTwo`, `PaperLib.Nat.not_isRFull_three_seventyTwo`,
  `PaperLib.Nat.not_isRFull_two_twelve`, `PaperLib.Nat.isRFree_three_twelve`: concrete positive and
  negative witnesses

## References

* Yuchen Ding, *On three problems of Y.--G. Chen*, arXiv:2208.05774 (2022) (source licensed
  under CC BY 4.0).
-/

public section

/-! ### `r`-Free and `r`-Full Natural Numbers -/

namespace PaperLib.Nat

section Definitions

/-- A natural number `n` is `r`-*free* (`PaperLib.Nat.IsRFree r n`) if no prime `r`-th power
`p ^ r` divides `n`. -/
@[expose] def IsRFree (r n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ p ^ r ∣ n

/-- Explicit definition of `PaperLib.Nat.IsRFree`. -/
theorem isRFree_def (r n : ℕ) :
    IsRFree r n = ∀ p : ℕ, p.Prime → ¬ p ^ r ∣ n :=
  rfl

/-- Equivalence characterization of `PaperLib.Nat.IsRFree`: `n` is `r`-free if and only if no prime
`r`-th power `p ^ r` divides `n`. -/
@[grind =]
theorem isRFree_iff {r n : ℕ} :
    IsRFree r n ↔ ∀ p : ℕ, p.Prime → ¬ p ^ r ∣ n :=
  Iff.rfl

/-- A natural number `n` is `r`-*full* (`PaperLib.Nat.IsRFull r n`) if every prime divisor `p ∣ n`
satisfies `p ^ r ∣ n`. -/
@[expose] def IsRFull (r n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → p ^ r ∣ n

/-- Explicit definition of `PaperLib.Nat.IsRFull`. -/
theorem isRFull_def (r n : ℕ) :
    IsRFull r n = ∀ p : ℕ, p.Prime → p ∣ n → p ^ r ∣ n :=
  rfl

/-- Equivalence characterization of `PaperLib.Nat.IsRFull`: `n` is `r`-full if and only if every
prime divisor `p ∣ n` satisfies `p ^ r ∣ n`. -/
@[grind =]
theorem isRFull_iff {r n : ℕ} :
    IsRFull r n ↔ ∀ p : ℕ, p.Prime → p ∣ n → p ^ r ∣ n :=
  Iff.rfl

end Definitions

section BasicProperties

/-- A natural number `n` is `2`-free if and only if it is `Squarefree`. -/
theorem isRFree_two_iff_squarefree {n : ℕ} : IsRFree 2 n ↔ Squarefree n := by
  rw [isRFree_iff, Nat.squarefree_iff_prime_squarefree]
  simp only [pow_two]

/-- For `1 ≤ r`, `0` is not `r`-free. -/
theorem not_isRFree_zero {r : ℕ} (hr : 1 ≤ r) : ¬ IsRFree r 0 := by
  rcases r with _ | r
  · exact absurd hr (by decide)
  · exact fun h ↦ h 2 Nat.prime_two (dvd_zero _)

/-- No natural number `n` is `0`-free. -/
theorem not_isRFree_zero_exp (n : ℕ) : ¬ IsRFree 0 n :=
  fun h ↦ h 2 Nat.prime_two (by simp)

/-- A natural number `n` is `1`-free if and only if `n = 1`. -/
theorem isRFree_one_iff {n : ℕ} : IsRFree 1 n ↔ n = 1 := by
  refine ⟨fun h ↦ ?_, fun h p hp hp1 ↦ ?_⟩
  · by_contra hn1
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
    exact h p hp (by simpa using hpn)
  · subst h
    rw [pow_one] at hp1
    exact hp.ne_one (Nat.dvd_one.mp hp1)

/-- For `1 ≤ r`, `1` is `r`-free. -/
theorem isRFree_one_right {r : ℕ} (hr : 1 ≤ r) : IsRFree r 1 := by
  intro p hp hdiv
  have h1 : 1 < p ^ r := Nat.one_lt_pow (by omega) hp.one_lt
  have hle : p ^ r ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one hdiv
  omega

/-- Every natural number `n` is `0`-full. -/
theorem isRFull_zero_exp (n : ℕ) : IsRFull 0 n :=
  fun p _ _ ↦ by simp

/-- Every natural number `n` is `1`-full. -/
theorem isRFull_one_exp (n : ℕ) : IsRFull 1 n :=
  fun _ _ h ↦ by simpa using h

/-- `1` is `r`-full for every `r : ℕ`. -/
theorem isRFull_one_right (r : ℕ) : IsRFull r 1 :=
  fun _ hp hdiv ↦ absurd (Nat.dvd_one.mp hdiv) hp.ne_one

/-- `0` is `r`-full for every `r : ℕ`. -/
theorem isRFull_zero_right (r : ℕ) : IsRFull r 0 :=
  fun _ _ _ ↦ dvd_zero _

/-- Every prime `p` is `r`-free for every `r ≥ 2`. -/
theorem isRFree_prime {r p : ℕ} (hp : p.Prime) (hr : 2 ≤ r) : IsRFree r p := by
  intro q hq hqp
  have hq_dvd_p : q ∣ p := (dvd_pow_self q (by omega)).trans hqp
  have hpq_eq : p = q := (hp.dvd_iff_eq hq.ne_one).mp hq_dvd_p
  subst hpq_eq
  have hle : p ^ r ≤ p := Nat.le_of_dvd hp.pos hqp
  have hsq : p < p ^ 2 := by
    have := hp.two_le
    nlinarith
  have hpow : p ^ 2 ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr
  omega

/-- No prime `p` is `r`-full when `r ≥ 2`. -/
theorem not_isRFull_prime {r p : ℕ} (hp : p.Prime) (hr : 2 ≤ r) : ¬ IsRFull r p := by
  intro h
  have hd : p ^ r ∣ p := h p hp dvd_rfl
  have hle : p ^ r ≤ p := Nat.le_of_dvd hp.pos hd
  have hsq : p < p ^ 2 := by
    have := hp.two_le
    nlinarith
  have hpow : p ^ 2 ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr
  omega

/-- For a prime `p` and `r ≤ k`, `p ^ k` is not `r`-free. -/
theorem not_isRFree_prime_pow {r p k : ℕ} (hp : p.Prime) (hk : r ≤ k) :
    ¬ IsRFree r (p ^ k) :=
  fun h ↦ h p hp (pow_dvd_pow p hk)

/-- For a prime `p` and `r ≤ k`, `p ^ k` is `r`-full. -/
theorem isRFull_prime_pow {r p k : ℕ} (hp : p.Prime) (hk : r ≤ k) :
    IsRFull r (p ^ k) := by
  intro q hq hqpow
  have hqp : q ∣ p := hq.dvd_of_dvd_pow hqpow
  have hpq_eq : p = q := (hp.dvd_iff_eq hq.ne_one).mp hqp
  subst hpq_eq
  exact pow_dvd_pow p hk

/-- The product of two `r`-full natural numbers is `r`-full. -/
theorem isRFull_mul {r a b : ℕ} (ha : IsRFull r a) (hb : IsRFull r b) :
    IsRFull r (a * b) := by
  intro p hp hpab
  rcases hp.dvd_mul.mp hpab with hpa | hpb
  · exact (ha p hp hpa).trans (dvd_mul_right a b)
  · exact (hb p hp hpb).trans (dvd_mul_left b a)

/-- Any divisor of an `r`-free natural number is `r`-free. -/
theorem isRFree_of_dvd {r a b : ℕ} (hab : a ∣ b) (hb : IsRFree r b) : IsRFree r a :=
  fun p hp hpa ↦ hb p hp (hpa.trans hab)

/-- Being `r`-free is monotone in the exponent `r`: if `r₁ ≤ r₂` and `n` is `r₁`-free, then `n`
is `r₂`-free. -/
theorem IsRFree.mono {r₁ r₂ n : ℕ} (h : r₁ ≤ r₂) (hn : IsRFree r₁ n) : IsRFree r₂ n :=
  fun p hp h2 ↦ hn p hp ((pow_dvd_pow p h).trans h2)

/-- Being `r`-full is antitone in the exponent `r`: if `r₁ ≤ r₂` and `n` is `r₂`-full, then `n`
is `r₁`-full. -/
theorem IsRFull.anti {r₁ r₂ n : ℕ} (h : r₁ ≤ r₂) (hn : IsRFull r₂ n) : IsRFull r₁ n :=
  fun p hp hpn ↦ (pow_dvd_pow p h).trans (hn p hp hpn)

end BasicProperties

section Factorization

/-- For `n ≠ 0`, `n` is `r`-free if and only if `n.factorization p < r` for every `p : ℕ`. -/
theorem isRFree_iff_factorization_lt {r n : ℕ} (hn : n ≠ 0) :
    IsRFree r n ↔ ∀ p : ℕ, n.factorization p < r := by
  rw [isRFree_iff]
  refine ⟨fun h p ↦ ?_, fun h p hp hd ↦ ?_⟩
  · by_cases hp : p.Prime
    · exact not_le.mp fun hle ↦ h p hp ((hp.pow_dvd_iff_le_factorization hn).mpr hle)
    · rw [Nat.factorization_eq_zero_of_not_prime n hp]
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · exact False.elim (h 2 Nat.prime_two (by simp))
      · exact hr
  · exact (h p).not_ge ((hp.pow_dvd_iff_le_factorization hn).mp hd)

/-- For `n ≠ 0`, `n` is `r`-full if and only if `r ≤ n.factorization p` for every prime `p`
dividing `n`. -/
theorem isRFull_iff_le_factorization {r n : ℕ} (hn : n ≠ 0) :
    IsRFull r n ↔ ∀ p : ℕ, p.Prime → p ∣ n → r ≤ n.factorization p := by
  rw [isRFull_iff]
  exact forall₂_congr fun _ hp ↦ imp_congr_right fun _ ↦ hp.pow_dvd_iff_le_factorization hn

end Factorization

section Obstructions

/-- If `p` is prime and `p ^ r ∣ n`, then `n` is not `r`-free. -/
theorem not_isRFree_of_prime_pow_dvd {r n p : ℕ} (hp : p.Prime) (hd : p ^ r ∣ n) :
    ¬ IsRFree r n :=
  fun h ↦ h p hp hd

/-- If `p` is prime, `p ∣ n`, and `¬ p ^ r ∣ n`, then `n` is not `r`-full. -/
theorem not_isRFull_of_prime_dvd_of_not_pow_dvd {r n p : ℕ} (hp : p.Prime) (h1 : p ∣ n)
    (h2 : ¬ p ^ r ∣ n) : ¬ IsRFull r n :=
  fun h ↦ h2 (h p hp h1)

/-- If `q` is prime and `n ≡ q [MOD q ^ 2]`, then `n` is not `2`-full (squarefull). -/
theorem not_isRFull_two_of_modEq {n q : ℕ} (hq : q.Prime) (hmod : n ≡ q [MOD q ^ 2]) :
    ¬ IsRFull 2 n := by
  have h1 : q ∣ n := by
    have hq_mod : n ≡ q [MOD q] := hmod.of_dvd (dvd_pow_self q two_ne_zero)
    exact Nat.modEq_zero_iff_dvd.mp (hq_mod.trans Nat.modulus_modEq_zero)
  have h2 : ¬ q ^ 2 ∣ n := by
    intro hdiv
    have hmod_zero : n % q ^ 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdiv
    have hlt : q < q ^ 2 := by
      have := hq.two_le
      nlinarith
    have hq_eq : n % q ^ 2 = q := Eq.trans hmod (Nat.mod_eq_of_lt hlt)
    exact hq.ne_zero (hq_eq.symm.trans hmod_zero)
  exact not_isRFull_of_prime_dvd_of_not_pow_dvd hq h1 h2

/-- If `p` and `q` are primes with `p ^ r ∣ n` and `n ≡ q [MOD q ^ 2]`, then `n` is neither
`r`-free nor `2`-full (squarefull). -/
theorem not_isRFree_and_not_isSquarefull_of_modEq {r n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpr : p ^ r ∣ n) (hmod : n ≡ q [MOD q ^ 2]) : ¬ IsRFree r n ∧ ¬ IsRFull 2 n :=
  ⟨not_isRFree_of_prime_pow_dvd hp hpr, not_isRFull_two_of_modEq hq hmod⟩

end Obstructions

section Witnesses

/-- Positive witness: `6` is `2`-free (squarefree). -/
theorem isRFree_two_six : IsRFree 2 6 := by
  have h6 : (6 : ℕ) = 2 * 3 := rfl
  rw [isRFree_two_iff_squarefree, h6, Nat.squarefree_mul (by decide)]
  exact ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩

/-- Negative witness: `4` is not `2`-free because `2 ^ 2 ∣ 4`. -/
theorem not_isRFree_two_four : ¬ IsRFree 2 4 :=
  not_isRFree_of_prime_pow_dvd Nat.prime_two dvd_rfl

/-- Positive witness: `72 = 2 ^ 3 * 3 ^ 2` is `2`-full (powerful). -/
theorem isRFull_two_seventyTwo : IsRFull 2 72 := by
  have h72 : (72 : ℕ) = 2 ^ 3 * 3 ^ 2 := rfl
  rw [h72]
  exact isRFull_mul (isRFull_prime_pow Nat.prime_two (by decide))
    (isRFull_prime_pow Nat.prime_three (by decide))

/-- Negative witness: `72` is not `3`-full because `3 ∣ 72` while `¬ 3 ^ 3 ∣ 72`. -/
theorem not_isRFull_three_seventyTwo : ¬ IsRFull 3 72 :=
  not_isRFull_of_prime_dvd_of_not_pow_dvd Nat.prime_three (by decide) (by decide)

/-- Negative witness: `12` is not `2`-full because `3 ∣ 12` while `¬ 3 ^ 2 ∣ 12`. -/
theorem not_isRFull_two_twelve : ¬ IsRFull 2 12 :=
  not_isRFull_of_prime_dvd_of_not_pow_dvd Nat.prime_three (by decide) (by decide)

/-- Positive witness: `12` is `3`-free. -/
theorem isRFree_three_twelve : IsRFree 3 12 := by
  intro p hp hd
  have hle : p ^ 3 ≤ 12 := Nat.le_of_dvd (by decide) hd
  have hlt : p < 3 := by
    by_contra! h3
    have hpow : 3 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left h3 3
    omega
  have hp2 : p = 2 := by
    have := hp.two_le
    omega
  subst hp2
  exact (by decide : ¬ 2 ^ 3 ∣ 12) hd

end Witnesses

end PaperLib.Nat

/-! ### `r`-Free and `r`-Full Integers -/

namespace PaperLib.Int

/-- An integer `n` is `r`-*free* (`PaperLib.Int.IsRFree r n`) if no prime `r`-th power
`(p : ℤ) ^ r` divides `n`. -/
@[expose] def IsRFree (r : ℕ) (n : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ r ∣ n)

/-- Explicit definition of `PaperLib.Int.IsRFree`. -/
theorem isRFree_def (r : ℕ) (n : ℤ) :
    IsRFree r n = ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ r ∣ n) :=
  rfl

/-- Equivalence characterization of `PaperLib.Int.IsRFree`: `n` is `r`-free if and only if no prime
`r`-th power `(p : ℤ) ^ r` divides `n`. -/
@[grind =]
theorem isRFree_iff {r : ℕ} {n : ℤ} :
    IsRFree r n ↔ ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ r ∣ n) :=
  Iff.rfl

/-- An integer `n` is `r`-*full* (`PaperLib.Int.IsRFull r n`) if every prime divisor `(p : ℤ) ∣ n`
satisfies `(p : ℤ) ^ r ∣ n`. -/
@[expose] def IsRFull (r : ℕ) (n : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (p : ℤ) ∣ n → (p : ℤ) ^ r ∣ n

/-- Explicit definition of `PaperLib.Int.IsRFull`. -/
theorem isRFull_def (r : ℕ) (n : ℤ) :
    IsRFull r n = ∀ p : ℕ, p.Prime → (p : ℤ) ∣ n → (p : ℤ) ^ r ∣ n :=
  rfl

/-- Equivalence characterization of `PaperLib.Int.IsRFull`: `n` is `r`-full if and only if every
prime divisor `(p : ℤ) ∣ n` satisfies `(p : ℤ) ^ r ∣ n`. -/
@[grind =]
theorem isRFull_iff {r : ℕ} {n : ℤ} :
    IsRFull r n ↔ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ n → (p : ℤ) ^ r ∣ n :=
  Iff.rfl

/-- A natural cast `(n : ℤ)` is `r`-free as an integer if and only if `n` is `r`-free as a
natural number. -/
@[simp]
theorem isRFree_natCast_iff {r n : ℕ} :
    PaperLib.Int.IsRFree r (n : ℤ) ↔ PaperLib.Nat.IsRFree r n := by
  simp only [isRFree_iff, PaperLib.Nat.isRFree_iff]
  refine forall₂_congr fun p _ ↦ not_congr ?_
  rw [← _root_.Nat.cast_pow, _root_.Int.natCast_dvd_natCast]

/-- A natural cast `(n : ℤ)` is `r`-full as an integer if and only if `n` is `r`-full as a
natural number. -/
@[simp]
theorem isRFull_natCast_iff {r n : ℕ} :
    PaperLib.Int.IsRFull r (n : ℤ) ↔ PaperLib.Nat.IsRFull r n := by
  simp only [isRFull_iff, PaperLib.Nat.isRFull_iff]
  refine forall₂_congr fun p _ ↦ imp_congr ?_ ?_
  · rw [_root_.Int.natCast_dvd_natCast]
  · rw [← _root_.Nat.cast_pow, _root_.Int.natCast_dvd_natCast]

/-- Negation preserves `r`-freeness on `ℤ`. -/
@[simp]
theorem isRFree_neg_iff {r : ℕ} {n : ℤ} :
    PaperLib.Int.IsRFree r (-n) ↔ PaperLib.Int.IsRFree r n := by
  simp only [isRFree_iff, dvd_neg]

/-- Negation preserves `r`-fullness on `ℤ`. -/
@[simp]
theorem isRFull_neg_iff {r : ℕ} {n : ℤ} :
    PaperLib.Int.IsRFull r (-n) ↔ PaperLib.Int.IsRFull r n := by
  simp only [isRFull_iff, dvd_neg]

/-- An integer `n` is `r`-free if and only if `n.natAbs` is `r`-free on `ℕ`. -/
theorem isRFree_natAbs_iff {r : ℕ} {n : ℤ} :
    PaperLib.Int.IsRFree r n ↔ PaperLib.Nat.IsRFree r n.natAbs := by
  simp only [isRFree_iff, PaperLib.Nat.isRFree_iff]
  refine forall₂_congr fun p _ ↦ not_congr ?_
  rw [← _root_.Nat.cast_pow, _root_.Int.natCast_dvd]

/-- An integer `n` is `r`-full if and only if `n.natAbs` is `r`-full on `ℕ`. -/
theorem isRFull_natAbs_iff {r : ℕ} {n : ℤ} :
    PaperLib.Int.IsRFull r n ↔ PaperLib.Nat.IsRFull r n.natAbs := by
  simp only [isRFull_iff, PaperLib.Nat.isRFull_iff]
  refine forall₂_congr fun p _ ↦ imp_congr ?_ ?_
  · rw [_root_.Int.natCast_dvd]
  · rw [← _root_.Nat.cast_pow, _root_.Int.natCast_dvd]

/-- An integer `n` is `2`-free if and only if it is `Squarefree`. -/
theorem isRFree_two_iff_squarefree {n : ℤ} : PaperLib.Int.IsRFree 2 n ↔ Squarefree n := by
  rw [isRFree_natAbs_iff, PaperLib.Nat.isRFree_two_iff_squarefree, _root_.Int.squarefree_natAbs]

/-- Being `r`-free on `ℤ` is monotone in the exponent `r`. -/
theorem IsRFree.mono {r₁ r₂ : ℕ} {n : ℤ} (h : r₁ ≤ r₂) (hn : PaperLib.Int.IsRFree r₁ n) :
    PaperLib.Int.IsRFree r₂ n :=
  fun p hp h2 ↦ hn p hp ((pow_dvd_pow (p : ℤ) h).trans h2)

/-- Being `r`-full on `ℤ` is antitone in the exponent `r`. -/
theorem IsRFull.anti {r₁ r₂ : ℕ} {n : ℤ} (h : r₁ ≤ r₂) (hn : PaperLib.Int.IsRFull r₂ n) :
    PaperLib.Int.IsRFull r₁ n :=
  fun p hp hpn ↦ (pow_dvd_pow (p : ℤ) h).trans (hn p hp hpn)

end PaperLib.Int
