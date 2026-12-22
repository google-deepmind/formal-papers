module

public import Mathlib.NumberTheory.CarmichaelNumber

/-!
# Carmichael Numbers and Korselt's Criterion

Reusable theory of Carmichael numbers (absolute Fermat pseudoprimes) extending Mathlib's
`Nat.IsCarmichael` and `Nat.isCarmichael_iff_korselt` (`Mathlib.NumberTheory.CarmichaelNumber`):

1. **Congruence, unit-group, and Carmichael-exponent characterizations**: unfolding and congruence
   APIs over `ℕ`, `ℤ`, and `ZMod n` (`Nat.isCarmichael_def`, `Nat.isCarmichael_iff`,
   `Nat.IsCarmichael.pow_sub_one_modEq_one`, `Nat.IsCarmichael.int_pow_sub_one_modEq_one`,
   `Nat.isCarmichael_iff_forall_int_pow_sub_one_modEq_one`,
   `Nat.isCarmichael_iff_forall_fermatPsp`, `Nat.isCarmichael_iff_forall_unit_pow`), the
   unrestricted Fermat congruences $a^n \equiv a \pmod n$ for all bases
   (`Nat.IsCarmichael.pow_modEq_self`, `Nat.IsCarmichael.int_pow_modEq_self`,
   `Nat.IsCarmichael.zmod_pow_eq_self`, `Nat.isCarmichael_iff_forall_pow_modEq_self`,
   `Nat.isCarmichael_iff_forall_int_pow_modEq_self`,
   `Nat.isCarmichael_iff_forall_zmod_pow_eq_self`), Carmichael-exponent divisibility
   `Nat.isCarmichael_iff_carmichael_dvd`, the $n > 1$ Korselt formulation
   `Nat.isCarmichael_iff_korselt_one_lt`, and the four-way equivalence `Nat.isCarmichael_tfae`.
2. **Structural consequences of Korselt's criterion and Chernick's construction**: cofactor
   divisibility `Nat.IsCarmichael.sub_one_dvd_div_sub_one`, non-divisibility between prime factors
   and shifted prime factors `Nat.IsCarmichael.not_dvd_sub_one_of_dvd`, coprimality with
   $\lambda(n)$ and Euler's totient $\varphi(n)$ (`Nat.IsCarmichael.coprime_carmichael`,
   `Nat.IsCarmichael.coprime_totient`), exclusion of even integers, prime powers, and semiprimes
   (`Nat.not_isCarmichael_of_even`, `Nat.not_isCarmichael_prime_pow`,
   `Nat.not_isCarmichael_of_prime_mul_prime`), non-cyclicity of $(\mathbb{Z}/n\mathbb{Z})^\times$
   and strict inequality $\lambda(n) < \varphi(n)$ with $8 \mid \varphi(n)$
   (`Nat.IsCarmichael.not_isCyclic_units`, `Nat.IsCarmichael.carmichael_lt_totient`,
   `Nat.IsCarmichael.eight_dvd_totient`), the exact three-prime criterion
   `Nat.isCarmichael_prime_mul_prime_mul_prime_iff`, Chernick's universal three-prime family
   `Nat.isCarmichael_chernick` ($(6k+1)(12k+1)(18k+1)$), and the Hardy–Ramanujan taxicab Carmichael
   number `Nat.isCarmichael_1729`.
3. **Minimality of $561$ and hypothesis-sharpness counterexamples**: exact evaluations
   `Nat.carmichael_561` ($\lambda(561) = 80$) and `Nat.totient_561` ($\varphi(561) = 320$), a
   conceptual prime-factorization proof of `Nat.not_isCarmichael_of_lt_561` and
   `Nat.isLeast_isCarmichael_561`, and counterexamples showing that none of the four conditions in
   Korselt's criterion can be omitted (`Nat.korselt_counterexample_not_squarefree`,
   `Nat.korselt_counterexample_not_dvd`, `Nat.korselt_counterexample_three_primes_not_dvd`,
   `Nat.korselt_counterexample_prime`, `Nat.korselt_counterexample_one`).

Note: `Nat.IsCarmichael`, `Nat.IsCarmichael.two_lt`, `Nat.IsCarmichael.not_prime`,
`Nat.not_isCarmichael_zero`, `Nat.not_isCarmichael_one`, `Nat.Prime.not_isCarmichael`,
`Nat.IsCarmichael.odd`, `Nat.IsCarmichael.squarefree`, `Nat.IsCarmichael.carmichael_dvd_sub_one`,
`Nat.IsCarmichael.prime_sub_one_dvd`, `Nat.isCarmichael_iff_korselt`,
`Nat.IsCarmichael.three_le_card_primeFactors`, `Nat.isCarmichael_561`, and `Nat.isCarmichael_1105`
are re-exported from `Mathlib.NumberTheory.CarmichaelNumber`.

## Main declarations

- `Nat.isCarmichael_def`, `Nat.isCarmichael_iff`, `Nat.not_isCarmichael_two`,
  `Nat.IsCarmichael.one_lt`, `Nat.IsCarmichael.pos`, `Nat.IsCarmichael.ne_zero`,
  `Nat.IsCarmichael.pow_sub_one_modEq_one`, `Nat.IsCarmichael.int_pow_sub_one_modEq_one`,
  `Nat.isCarmichael_iff_forall_int_pow_sub_one_modEq_one`.
- `Nat.isCarmichael_iff_forall_fermatPsp`, `Nat.isCarmichael_iff_forall_unit_pow`,
  `Nat.IsCarmichael.pow_modEq_self`, `Nat.IsCarmichael.int_pow_modEq_self`,
  `Nat.IsCarmichael.zmod_pow_eq_self`, `Nat.isCarmichael_iff_forall_pow_modEq_self`,
  `Nat.isCarmichael_iff_forall_int_pow_modEq_self`,
  `Nat.isCarmichael_iff_forall_zmod_pow_eq_self`, `Nat.isCarmichael_iff_carmichael_dvd`,
  `Nat.isCarmichael_iff_korselt_one_lt`, `Nat.isCarmichael_tfae`.
- `Nat.IsCarmichael.sub_one_dvd_sub_one`, `Nat.IsCarmichael.sub_one_dvd_div_sub_one`,
  `Nat.IsCarmichael.not_dvd_sub_one_of_dvd`, `Nat.IsCarmichael.coprime_carmichael`,
  `Nat.IsCarmichael.coprime_totient`, `Nat.not_isCarmichael_of_even`,
  `Nat.not_isCarmichael_prime_pow`, `Nat.not_isCarmichael_of_prime_mul_prime`,
  `Nat.IsCarmichael.prod_primeFactors`, `Nat.IsCarmichael.not_isCyclic_units`,
  `Nat.IsCarmichael.carmichael_lt_totient`, `Nat.IsCarmichael.eight_dvd_totient`,
  `Nat.isCarmichael_prime_mul_prime_mul_prime_iff`, `Nat.isCarmichael_chernick`,
  `Nat.isCarmichael_1729`.
- `Nat.carmichael_561`, `Nat.totient_561`, `Nat.not_isCarmichael_of_lt_561`,
  `Nat.isLeast_isCarmichael_561`, `Nat.korselt_counterexample_not_squarefree`,
  `Nat.korselt_counterexample_not_dvd`, `Nat.korselt_counterexample_three_primes_not_dvd`,
  `Nat.korselt_counterexample_prime`, `Nat.korselt_counterexample_one`.

## References

* Anushka Tonapi, Dana Paquin, *On Coprime-Preserving Transformations and Dynamic Coprime
  Labeling*, arXiv:2603.22552 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Nat

/-! ### Basic API and congruence characterizations -/

private lemma two_lt_and_not_prime_iff_one_lt_and_not_prime {n : ℕ} :
    (2 < n ∧ ¬ n.Prime) ↔ (1 < n ∧ ¬ n.Prime) := by
  refine ⟨fun ⟨h2, hnp⟩ ↦ ⟨by omega, hnp⟩, fun ⟨h1, hnp⟩ ↦ ⟨?_, hnp⟩⟩
  by_contra hle
  have hn2 : n = 2 := by omega
  exact hnp (hn2 ▸ Nat.prime_two)

/-- Definitional unfolding of `Nat.IsCarmichael` in terms of `Nat.ProbablePrime`. -/
theorem isCarmichael_def (n : ℕ) :
    n.IsCarmichael ↔ 2 < n ∧ ¬ n.Prime ∧ ∀ b : ℕ, b.Coprime n → n.ProbablePrime b :=
  Iff.rfl

/-- `2` is prime and therefore not a Carmichael number. -/
@[simp]
theorem not_isCarmichael_two : ¬ IsCarmichael 2 :=
  Nat.prime_two.not_isCarmichael

/-- Every Carmichael number is strictly greater than `1`. -/
theorem IsCarmichael.one_lt {n : ℕ} (h : n.IsCarmichael) : 1 < n :=
  Nat.lt_of_succ_lt h.two_lt

/-- Every Carmichael number is strictly positive. -/
theorem IsCarmichael.pos {n : ℕ} (h : n.IsCarmichael) : 0 < n :=
  Nat.zero_lt_of_lt h.one_lt

/-- Every Carmichael number is nonzero. -/
theorem IsCarmichael.ne_zero {n : ℕ} (h : n.IsCarmichael) : n ≠ 0 :=
  h.pos.ne'

/-- If `n` is a Carmichael number and `a` is coprime to `n`, then $a^{n - 1} \equiv 1 \pmod n$. -/
theorem IsCarmichael.pow_sub_one_modEq_one {n a : ℕ} (h : n.IsCarmichael) (ha : a.Coprime n) :
    a ^ (n - 1) ≡ 1 [MOD n] := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    have hn1 : n = 1 := Nat.coprime_zero_left n |>.mp ha
    exact absurd hn1 (by have := h.two_lt; omega)
  exact (Nat.probablePrime_iff_modEq n (Nat.one_le_iff_ne_zero.mpr ha0)).mp
    (h.probablePrime_of_coprime ha)

/-- Characterization of Carmichael numbers by the Fermat congruence $a^{n - 1} \equiv 1 \pmod n$
for all natural numbers $a$ coprime to $n$. -/
@[grind =]
theorem isCarmichael_iff {n : ℕ} :
    n.IsCarmichael ↔ 1 < n ∧ ¬ n.Prime ∧ ∀ a : ℕ, a.Coprime n → a ^ (n - 1) ≡ 1 [MOD n] := by
  constructor
  · exact fun h ↦ ⟨h.one_lt, h.not_prime, fun a ha ↦ h.pow_sub_one_modEq_one ha⟩
  · rintro ⟨h1, hnp, hmod⟩
    obtain ⟨h2, _⟩ := two_lt_and_not_prime_iff_one_lt_and_not_prime.mpr ⟨h1, hnp⟩
    refine ⟨h2, hnp, fun b hb ↦ ?_⟩
    have hb0 : b ≠ 0 := by
      rintro rfl
      have hn1 : n = 1 := Nat.coprime_zero_left n |>.mp hb
      omega
    exact (Nat.probablePrime_iff_modEq n (Nat.one_le_iff_ne_zero.mpr hb0)).mpr (hmod b hb)

/-- Integer Fermat congruence for Carmichael numbers: if $n$ is a Carmichael number and
$\gcd(a, n) = 1$ for $a \in \mathbb{Z}$, then $a^{n - 1} \equiv 1 \pmod n$. -/
theorem IsCarmichael.int_pow_sub_one_modEq_one {n : ℕ} {a : ℤ} (h : n.IsCarmichael)
    (ha : IsCoprime a (n : ℤ)) : a ^ (n - 1) ≡ 1 [ZMOD (n : ℤ)] := by
  have hcop : IsCoprime (a : ZMod n) ((n : ℤ) : ZMod n) := ha.map (Int.castRingHom (ZMod n))
  rw [Int.cast_natCast, ZMod.natCast_self] at hcop
  have hu : IsUnit (a : ZMod n) := isCoprime_zero_right.mp hcop
  have hpow := congr_arg Units.val (h.zmod_unit_pow_sub_one hu.unit)
  rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] at hpow
  rw [← ZMod.intCast_eq_intCast_iff]
  simpa using hpow

/-- Integer Fermat characterization of Carmichael numbers: $n$ is a Carmichael number if and only if
$n > 1$ is not prime and $a^{n - 1} \equiv 1 \pmod n$ for every integer $a \in \mathbb{Z}$ with
$\gcd(a, n) = 1$. -/
theorem isCarmichael_iff_forall_int_pow_sub_one_modEq_one {n : ℕ} :
    n.IsCarmichael ↔
      1 < n ∧ ¬ n.Prime ∧ ∀ a : ℤ, IsCoprime a (n : ℤ) → a ^ (n - 1) ≡ 1 [ZMOD (n : ℤ)] := by
  refine ⟨fun h ↦ ⟨h.one_lt, h.not_prime, fun _ ha ↦ h.int_pow_sub_one_modEq_one ha⟩,
    fun ⟨h1, hnp, hz⟩ ↦ isCarmichael_iff.mpr ⟨h1, hnp, fun a ha ↦ ?_⟩⟩
  exact Int.natCast_modEq_iff.mp (by simpa using hz (a : ℤ) (Nat.isCoprime_iff_coprime.mpr ha))

/-- A natural number $n$ is a Carmichael number if and only if $n > 1$ is composite and $n$ is a
Fermat pseudoprime (`Nat.FermatPsp`) to every base $a \in \mathbb{N}$ coprime to $n$. -/
theorem isCarmichael_iff_forall_fermatPsp {n : ℕ} :
    n.IsCarmichael ↔ 1 < n ∧ ¬ n.Prime ∧ ∀ a : ℕ, a.Coprime n → n.FermatPsp a := by
  rw [isCarmichael_def]
  refine ⟨fun ⟨h2, hnp, hprob⟩ ↦ ⟨by omega, hnp, fun a ha ↦ ⟨hprob a ha, hnp, by omega⟩⟩, ?_⟩
  rintro ⟨h1, hnp, hpsp⟩
  obtain ⟨h2, _⟩ := two_lt_and_not_prime_iff_one_lt_and_not_prime.mpr ⟨h1, hnp⟩
  exact ⟨h2, hnp, fun a ha ↦ (hpsp a ha).1⟩

/-- Unit-group characterization of Carmichael numbers: $n$ is a Carmichael number if and only if
$n > 1$ is not prime and $u^{n - 1} = 1$ for every unit $u \in (\mathbb{Z}/n\mathbb{Z})^\times$. -/
theorem isCarmichael_iff_forall_unit_pow {n : ℕ} :
    n.IsCarmichael ↔ 1 < n ∧ ¬ n.Prime ∧ ∀ u : (ZMod n)ˣ, u ^ (n - 1) = 1 := by
  refine ⟨fun h ↦ ⟨h.one_lt, h.not_prime, fun u ↦ h.zmod_unit_pow_sub_one u⟩,
    fun ⟨h1, hnp, hu⟩ ↦ ?_⟩
  rw [isCarmichael_iff]
  refine ⟨h1, hnp, fun a ha ↦ ?_⟩
  have hval := congr_arg Units.val (hu (ZMod.unitOfCoprime a ha))
  rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at hval
  exact (ZMod.natCast_eq_natCast_iff (a ^ (n - 1)) 1 n).mp (by simpa [Nat.cast_pow] using hval)

/-- Carmichael-exponent characterization: $n$ is a Carmichael number if and only if $n > 1$ is not
prime and Carmichael's universal exponent $\lambda(n)$ divides $n - 1$. -/
theorem isCarmichael_iff_carmichael_dvd {n : ℕ} :
    n.IsCarmichael ↔ 1 < n ∧ ¬ n.Prime ∧ ArithmeticFunction.carmichael n ∣ n - 1 := by
  rw [isCarmichael_iff_forall_unit_pow]
  refine and_congr_right fun h1 ↦ and_congr_right fun _ ↦ ?_
  have hn0 : n ≠ 0 := by omega
  have : NeZero n := ⟨hn0⟩
  rw [ArithmeticFunction.carmichael_eq_exponent hn0, Monoid.exponent_dvd_iff_forall_pow_eq_one]

/-- Korselt's criterion stated with threshold $1 < n$ (equivalent to $2 < n$ since $2$ is prime):
$n$ is a Carmichael number if and only if $1 < n$, $n$ is not prime, $n$ is squarefree, and
$p - 1 \mid n - 1$ for every prime $p \mid n$. -/
theorem isCarmichael_iff_korselt_one_lt {n : ℕ} :
    n.IsCarmichael ↔
      1 < n ∧ ¬ n.Prime ∧ Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p - 1 ∣ n - 1 := by
  rw [isCarmichael_iff_korselt]
  refine ⟨fun ⟨h2, hnp, hsf, hd⟩ ↦ ⟨by omega, hnp, hsf, hd⟩, fun ⟨h1, hnp, hsf, hd⟩ ↦ ?_⟩
  exact ⟨(two_lt_and_not_prime_iff_one_lt_and_not_prime.mpr ⟨h1, hnp⟩).1, hnp, hsf, hd⟩

/-! ### Unrestricted Fermat congruence $a^n \equiv a \pmod n$ and four-way equivalence -/

/-- Every Carmichael number $n$ satisfies the unrestricted Fermat congruence
$a^n \equiv a \pmod n$ for all natural numbers $a \in \mathbb{N}$ (whether or not
$\gcd(a, n) = 1$). -/
theorem IsCarmichael.pow_modEq_self {n : ℕ} (h : n.IsCarmichael) (a : ℕ) :
    a ^ n ≡ a [MOD n] := by
  have hn0 : n ≠ 0 := h.ne_zero
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [zero_pow hn0, Nat.ModEq]
  have hle : a ≤ a ^ n := Nat.le_self_pow hn0 a
  suffices hdvd : n ∣ a ^ n - a by
    exact (Nat.modEq_iff_dvd' hle).mpr hdvd |>.symm
  nth_rw 1 [← Nat.prod_primeFactors_of_squarefree h.squarefree]
  have hprod_dvd : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      (∀ p ∈ s, p ∣ a ^ n - a) → ∏ p ∈ s, p ∣ a ^ n - a := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert q s hqs ih =>
      intro hs_prime hs_dvd
      rw [Finset.prod_insert hqs]
      have hqp : q.Prime := hs_prime q (Finset.mem_insert_self q s)
      have hcop : q.Coprime (∏ p ∈ s, p) := Nat.Coprime.prod_right fun p hp ↦
        (Nat.coprime_primes hqp (hs_prime p (Finset.mem_insert_of_mem hp))).mpr
          fun heq ↦ hqs (heq ▸ hp)
      exact hcop.mul_dvd_of_dvd_of_dvd (hs_dvd q (Finset.mem_insert_self q s))
        (ih (fun p hp ↦ hs_prime p (Finset.mem_insert_of_mem hp))
          (fun p hp ↦ hs_dvd p (Finset.mem_insert_of_mem hp)))
  refine hprod_dvd n.primeFactors (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) fun p hp ↦ ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  rw [← Nat.modEq_iff_dvd' hle]
  by_cases hpa : p ∣ a
  · have ha_zero : a ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpa
    calc a ≡ 0 [MOD p] := ha_zero
      _ = 0 ^ n := (zero_pow hn0).symm
      _ ≡ a ^ n [MOD p] := (ha_zero.pow n).symm
  · have hcop_ap : a.Coprime p := (hpp.coprime_iff_not_dvd.mpr hpa).symm
    have hflt : a ^ (p - 1) ≡ 1 [MOD p] := by
      simpa [Nat.totient_prime hpp] using Nat.ModEq.pow_totient hcop_ap
    obtain ⟨k, hk⟩ := h.prime_sub_one_dvd hpp hpn
    have hpow1 : a ^ (n - 1) ≡ 1 [MOD p] := by
      rw [hk, pow_mul]
      simpa [one_pow] using hflt.pow k
    have hn1 : 1 ≤ n := Nat.le_of_lt h.one_lt
    calc a = 1 * a := (one_mul a).symm
      _ ≡ a ^ (n - 1) * a [MOD p] := (hpow1.mul_right a).symm
      _ = a ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn1]

/-- Every Carmichael number $n$ satisfies $x^n = x$ for every residue class
$x \in \mathbb{Z}/n\mathbb{Z}$. -/
theorem IsCarmichael.zmod_pow_eq_self {n : ℕ} (h : n.IsCarmichael) (x : ZMod n) :
    x ^ n = x := by
  have : NeZero n := h.neZero
  rw [← ZMod.natCast_zmod_val x, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
  exact h.pow_modEq_self x.val

/-- Every Carmichael number $n$ satisfies $a^n \equiv a \pmod n$ for all integers
$a \in \mathbb{Z}$. -/
theorem IsCarmichael.int_pow_modEq_self {n : ℕ} (h : n.IsCarmichael) (a : ℤ) :
    a ^ n ≡ a [ZMOD (n : ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow]
  exact h.zmod_pow_eq_self (a : ZMod n)

/-- Fermat-for-all-bases characterization of Carmichael numbers over $\mathbb{N}$: $n$ is a
Carmichael number if and only if $n > 1$ is not prime and $a^n \equiv a \pmod n$ for every
$a \in \mathbb{N}$. -/
theorem isCarmichael_iff_forall_pow_modEq_self {n : ℕ} :
    n.IsCarmichael ↔ 1 < n ∧ ¬ n.Prime ∧ ∀ a : ℕ, a ^ n ≡ a [MOD n] := by
  constructor
  · exact fun h ↦ ⟨h.one_lt, h.not_prime, h.pow_modEq_self⟩
  · rintro ⟨h1, hnp, hall⟩
    rw [isCarmichael_iff]
    refine ⟨h1, hnp, fun a ha ↦ ?_⟩
    have hn1 : 1 ≤ n := Nat.le_of_lt h1
    have hmul : a ^ (n - 1) * a ≡ 1 * a [MOD n] := by
      rw [← pow_succ, Nat.sub_add_cancel hn1, one_mul]
      exact hall a
    exact Nat.ModEq.cancel_right_of_coprime ha.symm hmul

/-- Fermat-for-all-bases characterization of Carmichael numbers in $\mathbb{Z}/n\mathbb{Z}$: $n$ is
a Carmichael number if and only if $n > 1$ is not prime and $x^n = x$ for every
$x \in \mathbb{Z}/n\mathbb{Z}$. -/
theorem isCarmichael_iff_forall_zmod_pow_eq_self {n : ℕ} :
    n.IsCarmichael ↔ 1 < n ∧ ¬ n.Prime ∧ ∀ x : ZMod n, x ^ n = x := by
  rw [isCarmichael_iff_forall_pow_modEq_self]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, fun hx a ↦ ?_⟩
  · intro hall x
    by_cases hn0 : n = 0
    · subst hn0; omega
    have : NeZero n := ⟨hn0⟩
    rw [← ZMod.natCast_zmod_val x, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
    exact hall x.val
  · rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow]
    exact hx (a : ZMod n)

/-- Fermat-for-all-bases characterization of Carmichael numbers over $\mathbb{Z}$: $n$ is a
Carmichael number if and only if $n > 1$ is not prime and $a^n \equiv a \pmod n$ for every
$a \in \mathbb{Z}$. -/
theorem isCarmichael_iff_forall_int_pow_modEq_self {n : ℕ} :
    n.IsCarmichael ↔ 1 < n ∧ ¬ n.Prime ∧ ∀ a : ℤ, a ^ n ≡ a [ZMOD (n : ℤ)] := by
  rw [isCarmichael_iff_forall_pow_modEq_self]
  refine and_congr_right fun h1 ↦ and_congr_right fun hnp ↦ ⟨?_, fun hz a ↦ ?_⟩
  · intro hall
    have hc : n.IsCarmichael := isCarmichael_iff_forall_pow_modEq_self.mpr ⟨h1, hnp, hall⟩
    exact hc.int_pow_modEq_self
  · exact Int.natCast_modEq_iff.mp (by simpa using hz (a : ℤ))

/-- Four-way equivalence uniting `Nat.IsCarmichael`, the unrestricted Fermat congruence
$a^n \equiv a \pmod n$ for all bases, divisibility $\lambda(n) \mid n - 1$ by Carmichael's
universal exponent, and Korselt's prime-factor criterion. -/
theorem isCarmichael_tfae (n : ℕ) :
    [n.IsCarmichael,
      1 < n ∧ ¬ n.Prime ∧ ∀ a : ℕ, a ^ n ≡ a [MOD n],
      1 < n ∧ ¬ n.Prime ∧ ArithmeticFunction.carmichael n ∣ n - 1,
      1 < n ∧ ¬ n.Prime ∧ Squarefree n ∧
        ∀ p : ℕ, p.Prime → p ∣ n → p - 1 ∣ n - 1].TFAE := by
  tfae_have 1 ↔ 2 := isCarmichael_iff_forall_pow_modEq_self
  tfae_have 1 ↔ 3 := isCarmichael_iff_carmichael_dvd
  tfae_have 1 ↔ 4 := isCarmichael_iff_korselt_one_lt
  tfae_finish

/-! ### Structural consequences of Korselt's criterion and Chernick's construction -/

private lemma sub_one_dvd_mul_sub_one_iff {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) :
    p - 1 ∣ p * m - 1 ↔ p - 1 ∣ m - 1 := by
  have hpm : 1 ≤ p * m := Nat.mul_le_mul hp hm
  have hsplit : p * m - 1 = m * (p - 1) + (m - 1) := by
    zify [hp, hm, hpm]
    ring
  rw [hsplit, Nat.dvd_add_right ⟨m, mul_comm m (p - 1)⟩]

/-- Korselt's divisibility condition: if $n$ is a Carmichael number and $p$ is a prime dividing
$n$, then $p - 1 \mid n - 1$. -/
theorem IsCarmichael.sub_one_dvd_sub_one {n p : ℕ} (h : n.IsCarmichael) (hp : p.Prime)
    (hpn : p ∣ n) : p - 1 ∣ n - 1 :=
  h.prime_sub_one_dvd hp hpn

/-- Cofactor form of Korselt's divisibility condition: if $n$ is a Carmichael number and $p$ is a
prime dividing $n$, then $p - 1 \mid n / p - 1$. -/
theorem IsCarmichael.sub_one_dvd_div_sub_one {n p : ℕ} (h : n.IsCarmichael) (hp : p.Prime)
    (hpn : p ∣ n) : p - 1 ∣ n / p - 1 := by
  have hdiv_pos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd h.pos hpn) hp.pos
  have heq : p * (n / p) = n := Nat.mul_div_cancel' hpn
  have hdvd : p - 1 ∣ p * (n / p) - 1 := by
    rw [heq]
    exact h.sub_one_dvd_sub_one hp hpn
  exact (sub_one_dvd_mul_sub_one_iff hp.one_le hdiv_pos).mp hdvd

/-- No prime divisor $p$ of a Carmichael number $n$ can divide $q - 1$ for any prime divisor $q$
of $n$. -/
theorem IsCarmichael.not_dvd_sub_one_of_dvd {n p q : ℕ} (h : n.IsCarmichael) (hp : p.Prime)
    (hpn : p ∣ n) (hq : q.Prime) (hqn : q ∣ n) : ¬ p ∣ q - 1 := by
  intro hpq
  have hpn1 : p ∣ n - 1 := hpq.trans (h.sub_one_dvd_sub_one hq hqn)
  have hp1 : p ∣ 1 := by
    have hadd : (n - 1) + 1 = n := Nat.sub_add_cancel (Nat.le_of_lt h.one_lt)
    exact (Nat.dvd_add_right hpn1).mp (hadd ▸ hpn)
  exact hp.not_dvd_one hp1

/-- Every Carmichael number $n$ is coprime to its Carmichael exponent $\lambda(n)$. -/
theorem IsCarmichael.coprime_carmichael {n : ℕ} (h : n.IsCarmichael) :
    n.Coprime (ArithmeticFunction.carmichael n) := by
  have hcop : n.Coprime (n - 1) := by
    have hn1 : 1 ≤ n := Nat.le_of_lt h.one_lt
    simpa [Nat.sub_add_cancel hn1] using
      (Nat.coprime_self_add_left (m := n - 1) (n := 1)).mpr (Nat.coprime_one_left (n - 1))
  exact hcop.coprime_dvd_right h.carmichael_dvd_sub_one

private lemma totient_eq_prod_sub_one_of_isCarmichael {n : ℕ} (h : n.IsCarmichael) :
    n.totient = ∏ q ∈ n.primeFactors, (q - 1) := by
  have hmul := Nat.totient_mul_prod_primeFactors n
  rw [Nat.prod_primeFactors_of_squarefree h.squarefree, mul_comm] at hmul
  exact Nat.eq_of_mul_eq_mul_left h.pos hmul

/-- Every Carmichael number $n$ is coprime to Euler's totient $\varphi(n)$
($\gcd(n, \varphi(n)) = 1$). -/
theorem IsCarmichael.coprime_totient {n : ℕ} (h : n.IsCarmichael) : n.Coprime n.totient := by
  rw [totient_eq_prod_sub_one_of_isCarmichael h]
  refine Nat.coprime_of_dvd fun p hp hpn hp_prod ↦ ?_
  have hex : ∀ s : Finset ℕ, p ∣ ∏ q ∈ s, (q - 1) → ∃ q ∈ s, p ∣ q - 1 := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => intro hd; simp only [Finset.prod_empty] at hd; exact (hp.not_dvd_one hd).elim
    | insert q s hqs ih =>
      intro hd; rw [Finset.prod_insert hqs] at hd
      rcases hp.dvd_mul.mp hd with hpq | hps
      · exact ⟨q, Finset.mem_insert_self q s, hpq⟩
      · obtain ⟨r, hrs, hpr⟩ := ih hps
        exact ⟨r, Finset.mem_insert_of_mem hrs, hpr⟩
  obtain ⟨q, hq_mem, hpq⟩ := hex n.primeFactors hp_prod
  exact h.not_dvd_sub_one_of_dvd hp hpn (Nat.prime_of_mem_primeFactors hq_mem)
    (Nat.dvd_of_mem_primeFactors hq_mem) hpq

/-- No even natural number is a Carmichael number. -/
theorem not_isCarmichael_of_even {n : ℕ} (hn : Even n) : ¬ n.IsCarmichael := fun h ↦
  Nat.not_even_iff_odd.mpr h.odd hn

/-- No prime power $p^k$ ($k \in \mathbb{N}$) is a Carmichael number. -/
theorem not_isCarmichael_prime_pow {p k : ℕ} (hp : p.Prime) : ¬ (p ^ k).IsCarmichael := by
  intro h
  rcases k with _ | _ | k
  · exact not_isCarmichael_one h
  · exact hp.not_isCarmichael (pow_one p ▸ h)
  · exact hp.not_isUnit (h.squarefree p ⟨p ^ k, by ring⟩)

/-- No product of two primes $p \cdot q$ (distinct or equal) is a Carmichael number. -/
theorem not_isCarmichael_of_prime_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ¬ (p * q).IsCarmichael := by
  intro h
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · have hd := h.sub_one_dvd_sub_one hq (dvd_mul_left q p)
    rw [mul_comm] at hd
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt)
      ((sub_one_dvd_mul_sub_one_iff hq.one_le hp.one_le).mp hd)
    have := hp.one_le; omega
  · exact hp.not_isUnit (h.squarefree p dvd_rfl)
  · have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt)
      ((sub_one_dvd_mul_sub_one_iff hp.one_le hq.one_le).mp
        (h.sub_one_dvd_sub_one hp (dvd_mul_right p q)))
    have := hq.one_le; omega

/-- Every Carmichael number equals the product of its distinct prime factors. -/
theorem IsCarmichael.prod_primeFactors {n : ℕ} (h : n.IsCarmichael) :
    ∏ p ∈ n.primeFactors, p = n :=
  Nat.prod_primeFactors_of_squarefree h.squarefree

/-- For every Carmichael number $n$, Euler's totient $\varphi(n)$ is divisible by $8$. -/
theorem IsCarmichael.eight_dvd_totient {n : ℕ} (h : n.IsCarmichael) : 8 ∣ n.totient := by
  rw [totient_eq_prod_sub_one_of_isCarmichael h]
  have h2_dvd : ∀ p ∈ n.primeFactors, 2 ∣ p - 1 := fun p hp ↦ by
    obtain ⟨k, hk⟩ := h.odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    exact ⟨k, by omega⟩
  have hpow : 2 ^ n.primeFactors.card ∣ ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [← Finset.prod_const]; exact Finset.prod_dvd_prod_of_dvd _ _ h2_dvd
  exact (Nat.pow_dvd_pow 2 h.three_le_card_primeFactors).trans hpow

/-- For every Carmichael number $n$, the unit group $(\mathbb{Z}/n\mathbb{Z})^\times$ is not
cyclic. -/
theorem IsCarmichael.not_isCyclic_units {n : ℕ} (h : n.IsCarmichael) : ¬ IsCyclic (ZMod n)ˣ := by
  rw [ZMod.isCyclic_units_iff]
  rintro (rfl | rfl | rfl | h4 | ⟨p, k, hp, _, _, rfl | rfl⟩)
  · exact not_isCarmichael_zero h
  · exact not_isCarmichael_one h
  · exact not_isCarmichael_two h
  · exact not_isCarmichael_of_even (by decide : Even 4) (h4 ▸ h)
  · exact not_isCarmichael_prime_pow hp h
  · exact not_isCarmichael_of_even ⟨p ^ k, two_mul (p ^ k)⟩ h

/-- For every Carmichael number $n$, Carmichael's exponent is strictly smaller than Euler's
totient: $\lambda(n) < \varphi(n)$. -/
theorem IsCarmichael.carmichael_lt_totient {n : ℕ} (h : n.IsCarmichael) :
    ArithmeticFunction.carmichael n < n.totient := by
  have hle : ArithmeticFunction.carmichael n ≤ n.totient :=
    Nat.le_of_dvd (Nat.totient_pos.mpr h.pos) (ArithmeticFunction.carmichael_dvd_totient n)
  refine lt_of_le_of_ne hle fun heq ↦ h.not_isCyclic_units ?_
  have : NeZero n := h.neZero
  rw [IsCyclic.iff_exponent_eq_card, ← Fintype.card_eq_nat_card, ZMod.card_units_eq_totient,
    ← ArithmeticFunction.carmichael_eq_exponent h.ne_zero]
  exact heq

/-- Exact Korselt characterization for a product of three pairwise distinct primes $p, q, r$:
$p q r$ is a Carmichael number if and only if $p - 1 \mid q r - 1$, $q - 1 \mid p r - 1$, and
$r - 1 \mid p q - 1$. -/
theorem isCarmichael_prime_mul_prime_mul_prime_iff {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (p * q * r).IsCarmichael ↔
      p - 1 ∣ q * r - 1 ∧ q - 1 ∣ p * r - 1 ∧ r - 1 ∣ p * q - 1 := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hr2 := hr.two_le
  have hgt2 : 2 < p * q * r := by
    calc 2 < 2 * 2 * 2 := by decide
      _ ≤ p * q * r := Nat.mul_le_mul (Nat.mul_le_mul hp2 hq2) hr2
  have hnp : ¬ (p * q * r).Prime := by
    have hpq1 : p * q ≠ 1 := by nlinarith
    exact Nat.not_prime_mul hpq1 hr.ne_one
  have hcop_pq : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have hcop_pr : p.Coprime r := (Nat.coprime_primes hp hr).mpr hpr
  have hcop_qr : q.Coprime r := (Nat.coprime_primes hq hr).mpr hqr
  have hsf : Squarefree (p * q * r) := by
    have hsf_pq : Squarefree (p * q) :=
      (Nat.squarefree_mul hcop_pq).mpr ⟨hp.squarefree, hq.squarefree⟩
    exact (Nat.squarefree_mul (hcop_pr.mul_left hcop_qr)).mpr ⟨hsf_pq, hr.squarefree⟩
  have hiff_p : p - 1 ∣ p * q * r - 1 ↔ p - 1 ∣ q * r - 1 := by
    rw [mul_assoc]
    exact sub_one_dvd_mul_sub_one_iff hp.one_le (Nat.mul_le_mul hq.one_le hr.one_le)
  have hiff_q : q - 1 ∣ p * q * r - 1 ↔ q - 1 ∣ p * r - 1 := by
    rw [show p * q * r = q * (p * r) by ring]
    exact sub_one_dvd_mul_sub_one_iff hq.one_le (Nat.mul_le_mul hp.one_le hr.one_le)
  have hiff_r : r - 1 ∣ p * q * r - 1 ↔ r - 1 ∣ p * q - 1 := by
    rw [show p * q * r = r * (p * q) by ring]
    exact sub_one_dvd_mul_sub_one_iff hr.one_le (Nat.mul_le_mul hp.one_le hq.one_le)
  rw [isCarmichael_iff_korselt]
  constructor
  · rintro ⟨_, _, _, hdvd⟩
    exact ⟨hiff_p.mp (hdvd p hp (dvd_mul_of_dvd_left (dvd_mul_right p q) r)),
      hiff_q.mp (hdvd q hq (dvd_mul_of_dvd_left (dvd_mul_left q p) r)),
      hiff_r.mp (hdvd r hr (dvd_mul_left r (p * q)))⟩
  · rintro ⟨hdp, hdq, hdr⟩
    refine ⟨hgt2, hnp, hsf, fun ℓ hℓ hℓ_dvd ↦ ?_⟩
    rcases hℓ.dvd_mul.mp hℓ_dvd with hℓ_pq | hℓ_r
    · rcases hℓ.dvd_mul.mp hℓ_pq with hℓ_p | hℓ_q
      · rcases (Nat.dvd_prime hp).mp hℓ_p with rfl | rfl
        · exact absurd hℓ Nat.not_prime_one
        · exact hiff_p.mpr hdp
      · rcases (Nat.dvd_prime hq).mp hℓ_q with rfl | rfl
        · exact absurd hℓ Nat.not_prime_one
        · exact hiff_q.mpr hdq
    · rcases (Nat.dvd_prime hr).mp hℓ_r with rfl | rfl
      · exact absurd hℓ Nat.not_prime_one
      · exact hiff_r.mpr hdr

/-- Chernick's universal three-prime construction: for every positive natural number $k$, if
$6k + 1$, $12k + 1$, and $18k + 1$ are all prime, then $(6k + 1)(12k + 1)(18k + 1)$ is a
Carmichael number. -/
theorem isCarmichael_chernick {k : ℕ} (hk : 0 < k) (h6 : (6 * k + 1).Prime)
    (h12 : (12 * k + 1).Prime) (h18 : (18 * k + 1).Prime) :
    ((6 * k + 1) * (12 * k + 1) * (18 * k + 1)).IsCarmichael := by
  rw [isCarmichael_prime_mul_prime_mul_prime_iff h6 h12 h18 (by omega) (by omega) (by omega)]
  refine ⟨⟨36 * k + 5, ?_⟩, ⟨9 * k + 2, ?_⟩, ⟨4 * k + 1, ?_⟩⟩
  · rw [Nat.add_sub_cancel]
    have hmul : (12 * k + 1) * (18 * k + 1) = 6 * k * (36 * k + 5) + 1 := by ring
    rw [hmul, Nat.add_sub_cancel]
  · rw [Nat.add_sub_cancel]
    have hmul : (6 * k + 1) * (18 * k + 1) = 12 * k * (9 * k + 2) + 1 := by ring
    rw [hmul, Nat.add_sub_cancel]
  · rw [Nat.add_sub_cancel]
    have hmul : (6 * k + 1) * (12 * k + 1) = 18 * k * (4 * k + 1) + 1 := by ring
    rw [hmul, Nat.add_sub_cancel]

/-- The Hardy–Ramanujan taxicab integer $1729 = 7 \cdot 13 \cdot 19$ is a Carmichael number
(the $k = 1$ instance of Chernick's construction). -/
theorem isCarmichael_1729 : IsCarmichael 1729 := by
  have hc := isCarmichael_chernick (k := 1) (by decide) (by decide) (by decide) (by decide)
  simpa using hc

/-! ### Concrete benchmark $561$, minimality (`IsLeast`), and Korselt sharpness witnesses -/

/-- Exact evaluation $\lambda(561) = 80$ via $561 = 3 \cdot 11 \cdot 17$. -/
theorem carmichael_561 : ArithmeticFunction.carmichael 561 = 80 := by
  have h187 : ArithmeticFunction.carmichael 187 = 80 := by
    rw [show (187 : ℕ) = 11 * 17 from rfl, ArithmeticFunction.carmichael_mul (by decide),
      ArithmeticFunction.carmichael_of_prime (by decide),
      ArithmeticFunction.carmichael_of_prime (by decide)]
    decide
  rw [show (561 : ℕ) = 3 * 187 from rfl, ArithmeticFunction.carmichael_mul (by decide),
    ArithmeticFunction.carmichael_of_prime (by decide), h187]
  decide

/-- Exact evaluation $\varphi(561) = 320$ via $561 = 3 \cdot 11 \cdot 17$ (showing in particular
that $\lambda(561) = 80 \mid 560$ whereas $\varphi(561) = 320 \nmid 560$). -/
theorem totient_561 : Nat.totient 561 = 320 := by
  have h187 : Nat.totient 187 = 160 := by
    rw [show (187 : ℕ) = 11 * 17 from rfl, Nat.totient_mul (by decide),
      Nat.totient_prime (by decide), Nat.totient_prime (by decide)]
  rw [show (561 : ℕ) = 3 * 187 from rfl, Nat.totient_mul (by decide),
    Nat.totient_prime (by decide), h187]

private lemma exists_three_smallest_primeFactors {n : ℕ} (hsf : Squarefree n)
    (hcard : 3 ≤ n.primeFactors.card) :
    ∃ p q r : ℕ, ∃ t : Finset ℕ,
      p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ r ∈ n.primeFactors ∧
      p < q ∧ q < r ∧ (∀ w ∈ t, w ∈ n.primeFactors ∧ r < w) ∧
      n = p * q * r * ∏ w ∈ t, w := by
  let s₁ := n.primeFactors
  have hs₁_card : 3 ≤ s₁.card := hcard
  have hs₁ : s₁.Nonempty := Finset.card_pos.mp (by omega)
  let p := s₁.min' hs₁
  have hp_mem : p ∈ s₁ := Finset.min'_mem s₁ hs₁
  let s₂ := s₁.erase p
  have hs₂_card : 2 ≤ s₂.card := by
    rw [Finset.card_erase_of_mem hp_mem]; omega
  have hs₂ : s₂.Nonempty := Finset.card_pos.mp (by omega)
  let q := s₂.min' hs₂
  have hq_s₂ : q ∈ s₂ := Finset.min'_mem s₂ hs₂
  have hq_mem : q ∈ s₁ := Finset.mem_of_mem_erase hq_s₂
  have hpq : p < q :=
    lt_of_le_of_ne (Finset.min'_le s₁ q hq_mem) (Finset.ne_of_mem_erase hq_s₂).symm
  let s₃ := s₂.erase q
  have hs₃_card : 1 ≤ s₃.card := by
    rw [Finset.card_erase_of_mem hq_s₂]; omega
  have hs₃ : s₃.Nonempty := Finset.card_pos.mp (by omega)
  let r := s₃.min' hs₃
  have hr_s₃ : r ∈ s₃ := Finset.min'_mem s₃ hs₃
  have hr_s₂ : r ∈ s₂ := Finset.mem_of_mem_erase hr_s₃
  have hr_mem : r ∈ s₁ := Finset.mem_of_mem_erase hr_s₂
  have hqr : q < r :=
    lt_of_le_of_ne (Finset.min'_le s₂ r hr_s₂) (Finset.ne_of_mem_erase hr_s₃).symm
  let t := s₃.erase r
  refine ⟨p, q, r, t, hp_mem, hq_mem, hr_mem, hpq, hqr, ?_, ?_⟩
  · intro w hw
    have hw_s₃ : w ∈ s₃ := Finset.mem_of_mem_erase hw
    have hw_s₂ : w ∈ s₂ := Finset.mem_of_mem_erase hw_s₃
    exact ⟨Finset.mem_of_mem_erase hw_s₂,
      lt_of_le_of_ne (Finset.min'_le s₃ w hw_s₃) (Finset.ne_of_mem_erase hw).symm⟩
  · have hprod₁ : ∏ x ∈ s₁, x = p * ∏ x ∈ s₂, x :=
      (Finset.mul_prod_erase s₁ (fun x ↦ x) hp_mem).symm
    have hprod₂ : ∏ x ∈ s₂, x = q * ∏ x ∈ s₃, x :=
      (Finset.mul_prod_erase s₂ (fun x ↦ x) hq_s₂).symm
    have hprod₃ : ∏ x ∈ s₃, x = r * ∏ x ∈ t, x :=
      (Finset.mul_prod_erase s₃ (fun x ↦ x) hr_s₃).symm
    calc n = ∏ x ∈ s₁, x := (Nat.prod_primeFactors_of_squarefree hsf).symm
      _ = p * (q * (r * ∏ w ∈ t, w)) := by rw [hprod₁, hprod₂, hprod₃]
      _ = p * q * r * ∏ w ∈ t, w := by ring

/-- No natural number strictly less than $561$ is a Carmichael number. -/
theorem not_isCarmichael_of_lt_561 {n : ℕ} (hn : n < 561) : ¬ n.IsCarmichael := by
  intro h
  obtain ⟨p, q, r, t, hp_mem, hq_mem, hr_mem, hpq, hqr, ht, hprod⟩ :=
    exists_three_smallest_primeFactors h.squarefree h.three_le_card_primeFactors
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hp_odd : Odd p := h.odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp_mem)
  have hq_odd : Odd q := h.odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq_mem)
  have hr_odd : Odd r := h.odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hr_mem)
  have hp3 : 3 ≤ p := by obtain ⟨a, ha⟩ := hp_odd; have := hp.two_le; omega
  have hq5 : 5 ≤ q := by obtain ⟨a, ha⟩ := hp_odd; obtain ⟨b, hb⟩ := hq_odd; omega
  have hr7 : 7 ≤ r := by obtain ⟨b, hb⟩ := hq_odd; obtain ⟨c, hc⟩ := hr_odd; omega
  have ht_pos : ∀ w ∈ t, 1 ≤ w := fun w hw ↦ (Nat.prime_of_mem_primeFactors (ht w hw).1).one_le
  have ht_empty : t = ∅ := by
    by_contra hne
    obtain ⟨w, hw⟩ := Finset.ne_empty_iff_nonempty.mp hne
    obtain ⟨hw_pf, hrw⟩ := ht w hw
    have hw_odd : Odd w := h.odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hw_pf)
    have hw9 : 9 ≤ w := by obtain ⟨c, hc⟩ := hr_odd; obtain ⟨d, hd⟩ := hw_odd; omega
    have hrest_pos : 1 ≤ ∏ x ∈ t.erase w, x :=
      Finset.one_le_prod fun x hx ↦ ht_pos x (Finset.mem_of_mem_erase hx)
    have hprod_t : w ≤ ∏ x ∈ t, x := by
      rw [← Finset.mul_prod_erase t (fun x ↦ x) hw]; exact Nat.le_mul_of_pos_right w hrest_pos
    have hbig : 3 * 5 * 7 * 9 ≤ n := by
      rw [hprod]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp3 hq5) hr7) (hw9.trans hprod_t)
    omega
  subst ht_empty
  simp only [Finset.prod_empty, mul_one] at hprod
  have hq_ne9 : q ≠ 9 := fun heq ↦ (by decide : ¬ Nat.Prime 9) (heq ▸ hq)
  have hr_ne15 : r ≠ 15 := fun heq ↦ (by decide : ¬ Nat.Prime 15) (heq ▸ hr)
  obtain ⟨_, hq_dvd, hr_dvd⟩ := (isCarmichael_prime_mul_prime_mul_prime_iff hp hq hr hpq.ne
    (hpq.trans hqr).ne hqr.ne).mp (hprod ▸ h)
  have hp_lt7 : p < 7 := by
    by_contra hp7
    have hq11 : 11 ≤ q := by obtain ⟨a, ha⟩ := hp_odd; obtain ⟨b, hb⟩ := hq_odd; omega
    have hr13 : 13 ≤ r := by obtain ⟨b, hb⟩ := hq_odd; obtain ⟨c, hc⟩ := hr_odd; omega
    have hbig : 7 * 11 * 13 ≤ n := by
      rw [hprod]; exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) hq11) hr13
    omega
  have hp_cases : p = 3 ∨ p = 5 := by obtain ⟨a, ha⟩ := hp_odd; omega
  rcases hp_cases with rfl | rfl
  · have hq_lt13 : q < 13 := by
      by_contra hq13
      have hr15 : 15 ≤ r := by obtain ⟨b, hb⟩ := hq_odd; obtain ⟨c, hc⟩ := hr_odd; omega
      have hbig : 3 * 13 * 15 ≤ n := by
        rw [hprod]; exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) hr15
      omega
    have hq_cases : q = 5 ∨ q = 7 ∨ q = 11 := by obtain ⟨b, hb⟩ := hq_odd; omega
    rcases hq_cases with rfl | rfl | rfl
    · have hr_le : r - 1 ≤ 14 := Nat.le_of_dvd (by decide : 0 < 3 * 5 - 1) hr_dvd
      have hr_vals : r = 7 ∨ r = 9 ∨ r = 11 ∨ r = 13 := by obtain ⟨c, hc⟩ := hr_odd; omega
      rcases hr_vals with rfl | rfl | rfl | rfl <;> exact absurd hr_dvd (by decide)
    · obtain ⟨k, hk⟩ := hq_dvd; omega
    · have hr_vals : r = 13 ∨ r = 15 := by obtain ⟨c, hc⟩ := hr_odd; omega
      rcases hr_vals with rfl | rfl <;> exact absurd hr_dvd (by decide)
  · have hq_lt11 : q < 11 := by
      by_contra hq11
      have hr13 : 13 ≤ r := by obtain ⟨b, hb⟩ := hq_odd; obtain ⟨c, hc⟩ := hr_odd; omega
      have hbig : 5 * 11 * 13 ≤ n := by
        rw [hprod]; exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) hr13
      omega
    have hq7 : q = 7 := by obtain ⟨b, hb⟩ := hq_odd; omega
    subst hq7
    have hr_vals : r = 9 ∨ r = 11 ∨ r = 13 ∨ r = 15 := by obtain ⟨c, hc⟩ := hr_odd; omega
    rcases hr_vals with rfl | rfl | rfl | rfl <;> exact absurd hr_dvd (by decide)

/-- $561 = 3 \cdot 11 \cdot 17$ is the least Carmichael number. -/
theorem isLeast_isCarmichael_561 : IsLeast {n : ℕ | n.IsCarmichael} 561 :=
  ⟨isCarmichael_561, fun n (hn : n.IsCarmichael) ↦
    le_of_not_gt fun hlt ↦ not_isCarmichael_of_lt_561 hlt hn⟩

/-- Sharpness of `Squarefree n` in Korselt's criterion: $n = 9 = 3^2$ satisfies $1 < 9$, is not
prime, and satisfies $p - 1 \mid 9 - 1$ for every prime $p \mid 9$, yet is not squarefree and is
not a Carmichael number. -/
theorem korselt_counterexample_not_squarefree :
    1 < 9 ∧ ¬ Nat.Prime 9 ∧ (∀ p : ℕ, p.Prime → p ∣ 9 → p - 1 ∣ 9 - 1) ∧ ¬ IsCarmichael 9 := by
  refine ⟨by decide, by decide, ?_, not_isCarmichael_of_lt_561 (by decide)⟩
  intro p hp hp9
  have hp3 : p ∣ 3 := hp.dvd_of_dvd_pow (show p ∣ 3 ^ 2 from hp9)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hp3 with rfl | rfl
  · exact absurd hp Nat.not_prime_one
  · decide

/-- Sharpness of the divisibility condition in Korselt's criterion: $n = 15 = 3 \cdot 5$ satisfies
$1 < 15$, is not prime, and is squarefree, yet fails $5 - 1 \mid 15 - 1$ and is not a Carmichael
number. -/
theorem korselt_counterexample_not_dvd :
    1 < 15 ∧ ¬ Nat.Prime 15 ∧ Squarefree 15 ∧ ¬ IsCarmichael 15 := by
  refine ⟨by decide, by decide, ?_, not_isCarmichael_of_lt_561 (by decide)⟩
  rw [show (15 : ℕ) = 3 * 5 from rfl, Nat.squarefree_mul (by decide)]
  exact ⟨(by decide : Nat.Prime 3).squarefree, (by decide : Nat.Prime 5).squarefree⟩

/-- Three-prime sharpness witness for the divisibility condition in Korselt's criterion:
$n = 105 = 3 \cdot 5 \cdot 7$ is odd, composite, and squarefree with three distinct prime factors,
yet fails $7 - 1 \mid 105 - 1$ and is not a Carmichael number. -/
theorem korselt_counterexample_three_primes_not_dvd :
    1 < 105 ∧ ¬ Nat.Prime 105 ∧ Odd 105 ∧ Squarefree 105 ∧
      (105 : ℕ).primeFactors.card = 3 ∧ ¬ IsCarmichael 105 := by
  have hsf15 : Squarefree 15 := korselt_counterexample_not_dvd.2.2.1
  have hsf105 : Squarefree 105 := by
    rw [show (105 : ℕ) = 15 * 7 from rfl, Nat.squarefree_mul (by decide)]
    exact ⟨hsf15, (by decide : Nat.Prime 7).squarefree⟩
  refine ⟨by decide, by decide, by decide, hsf105, ?_, not_isCarmichael_of_lt_561 (by decide)⟩
  have hpf15 : (15 : ℕ).primeFactors = {3, 5} := by
    rw [show (15 : ℕ) = 3 * 5 from rfl, Nat.primeFactors_mul (by decide) (by decide),
      Nat.Prime.primeFactors (by decide), Nat.Prime.primeFactors (by decide)]
    rfl
  rw [show (105 : ℕ) = 15 * 7 from rfl, Nat.primeFactors_mul (by decide) (by decide), hpf15,
    Nat.Prime.primeFactors (by decide)]
  decide

/-- Sharpness of `¬ n.Prime` in Korselt's criterion: $n = 7$ satisfies $1 < 7$, is squarefree, and
satisfies $p - 1 \mid 7 - 1$ for every prime $p \mid 7$, yet is prime and therefore not a
Carmichael number. -/
theorem korselt_counterexample_prime :
    1 < 7 ∧ Squarefree 7 ∧ (∀ p : ℕ, p.Prime → p ∣ 7 → p - 1 ∣ 7 - 1) ∧ ¬ IsCarmichael 7 := by
  have hp7 : Nat.Prime 7 := by decide
  refine ⟨by decide, hp7.squarefree, ?_, hp7.not_isCarmichael⟩
  intro p hp hdvd
  rcases (Nat.dvd_prime hp7).mp hdvd with rfl | rfl
  · exact absurd hp Nat.not_prime_one
  · exact dvd_rfl

/-- Sharpness of `1 < n` in Korselt's criterion: $n = 1$ is not prime, is squarefree, and
vacuously satisfies $p - 1 \mid 1 - 1$ for every prime $p \mid 1$, yet is not a Carmichael
number. -/
theorem korselt_counterexample_one :
    ¬ Nat.Prime 1 ∧ Squarefree 1 ∧ (∀ p : ℕ, p.Prime → p ∣ 1 → p - 1 ∣ 1 - 1) ∧
      ¬ IsCarmichael 1 :=
  ⟨Nat.not_prime_one, squarefree_one, fun p hp (hdvd : p ∣ 1) ↦ (hp.not_dvd_one hdvd).elim,
    not_isCarmichael_one⟩

end Nat
