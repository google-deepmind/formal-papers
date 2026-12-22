module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.NumberTheory.CarmichaelNumber

import Mathlib.Tactic.Simproc.Factors

/-!
# Base-b Digit Sums, Carmichael Divisor Properties, and the Kellner–Sondow Criterion

This module develops the arithmetic of base-`b` digit sums `Nat.digitSum`, extends Mathlib's
`Nat.IsCarmichael` API with R. D. Carmichael's divisor theorems and the Kellner–Sondow digit-sum
characterization, and introduces primary Carmichael numbers (`Nat.IsPrimaryCarmichael`) together
with concrete benchmark witnesses.

## Main declarations

- `Nat.digitSum`, `Nat.digitSum_def`, `Nat.digitSum_zero`, `Nat.digitSum_of_lt`,
  `Nat.digitSum_pos_iff`, `Nat.digitSum_le`, `Nat.digitSum_pow`,
  `Nat.digitSum_eq_one_iff_exists_pow`, `Nat.digitSum_ofDigits`:
  base-`b` digit sum of a natural number and its foundational identities.
- `Nat.digitSum_eq_sum_toNat_of_int_poly`, `Nat.digitSum_of_int_poly_sum`:
  ergonomic evaluation of `Nat.digitSum b n` from a base-`b` positional polynomial expansion with
  integer coefficients lying in `[0, b)`.
- `Nat.digitSum_modEq`, `Nat.digitSum_succ_modEq_one_of_dvd`,
  `Nat.le_digitSum_of_squarefree_composite`:
  modular congruences modulo `b - 1` and the lower bound `p ≤ digitSum p m` for squarefree
  composite numbers satisfying `digitSum p m ≡ 1 [MOD p - 1]`.
- `Nat.isCarmichael_iff_int_modEq`:
  integer-congruence characterization of `Nat.IsCarmichael`.
- `Nat.IsCarmichael.one_lt_div_of_prime_dvd`, `Nat.IsCarmichael.prime_sub_one_dvd_div_sub_one`,
  `Nat.IsCarmichael.prime_sq_lt`, `Nat.IsCarmichael.not_prime_dvd_prime_sub_one`:
  R. D. Carmichael's divisor properties for prime factors of a Carmichael number.
- `Nat.isCarmichael_iff_digitSum`:
  the Kellner–Sondow characterization of Carmichael numbers via base-`p` digit sums.
- `Nat.IsPrimaryCarmichael`, `Nat.isPrimaryCarmichael_def`, `Nat.isPrimaryCarmichael_iff`,
  `Nat.IsPrimaryCarmichael.isCarmichael`, `Nat.IsPrimaryCarmichael.digitSum_eq`,
  `Nat.digitSum_three_561`, `Nat.not_isPrimaryCarmichael_561`,
  `Nat.isPrimaryCarmichael_1729`:
  primary Carmichael numbers (`digitSum p m = p` for every prime `p ∣ m`) with the non-primary
  witness `561` (`digitSum 3 561 = 7 ≠ 3`) and primary witness `1729 = 7 * 13 * 19`.

## References

- R. D. Carmichael, *Note on a new number theory function*, Bull. Amer. Math. Soc. **16** (1910),
  232–238.
- R. D. Carmichael, *On composite numbers $P$ which satisfy the Fermat congruence
  $a^{P-1} \equiv 1 \pmod{P}$*, Amer. Math. Monthly **19** (1912), 22–27.
- B. C. Kellner and J. Sondow, *On Carmichael and polygonal numbers, Bernoulli polynomials, and
  sums of base-$p$ digits*, Integers **21** (2021), #A52, 1–21.
* Sridhar Tamilvanan, Subramani Muthukrishnan, *A new characterization for the Lucas-Carmichael
  Integers and sums of base-$p$ digits*, arXiv:2311.08012 (2023) (source licensed under CC BY
  4.0).
-/

public section

namespace Nat

/-! ### 1. Base-`b` Digit Sums and Positional Expansions -/

/-- The sum of the base-`b` digits of a natural number `n`. -/
@[expose]
def digitSum (b n : ℕ) : ℕ :=
  (Nat.digits b n).sum

/-- Definitional unfolding of `Nat.digitSum`. -/
lemma digitSum_def (b n : ℕ) : digitSum b n = (Nat.digits b n).sum :=
  rfl

/-- The base-`b` digit sum of `0` is `0`. -/
@[simp, grind =]
theorem digitSum_zero (b : ℕ) : digitSum b 0 = 0 := by
  simp [digitSum_def]

/-- For `2 ≤ b` and `n < b`, the base-`b` digit sum of `n` is `n` itself. -/
@[simp]
theorem digitSum_of_lt {b n : ℕ} (hb : 2 ≤ b) (hn : n < b) : digitSum b n = n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [digitSum_def, Nat.digits_of_two_le_of_pos hb (Nat.pos_of_ne_zero hn0),
      Nat.mod_eq_of_lt hn, Nat.div_eq_of_lt hn, Nat.digits_zero, List.sum_cons, List.sum_nil,
      add_zero]

/-- For `2 ≤ b`, the base-`b` digit sum of `n` is positive if and only if `n` is positive. -/
theorem digitSum_pos_iff {b n : ℕ} (hb : 2 ≤ b) : 0 < digitSum b n ↔ 0 < n := by
  refine ⟨fun h ↦ Nat.pos_of_ne_zero fun hn ↦ by subst hn; simp at h, fun hn ↦ ?_⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [digitSum_def, Nat.digits_of_two_le_of_pos hb hn, List.sum_cons]
    rcases Nat.eq_zero_or_pos (n % b) with hmod | hmod
    · have hdiv_pos : 0 < n / b := by
        have hlt : b ≤ n := by
          by_contra! hnb
          rw [Nat.mod_eq_of_lt hnb] at hmod
          omega
        exact Nat.div_pos hlt (by omega)
      have hdiv_lt : n / b < n := Nat.div_lt_self hn (by omega)
      have := ih (n / b) hdiv_lt hdiv_pos
      rw [digitSum_def] at this
      omega
    · omega

/-- The base-`b` digit sum of `n` never exceeds `n`. -/
theorem digitSum_le (b n : ℕ) : digitSum b n ≤ n :=
  Nat.digit_sum_le b n

/-- For `2 ≤ b`, every power `b ^ k` has base-`b` digit sum equal to `1`. -/
@[simp]
theorem digitSum_pow {b : ℕ} (hb : 2 ≤ b) (k : ℕ) : digitSum b (b ^ k) = 1 := by
  rw [digitSum_def, ← mul_one (b ^ k), Nat.digits_base_pow_mul (by omega) one_pos,
    Nat.digits_of_lt b 1 one_ne_zero (by omega), List.sum_append, List.sum_replicate,
    smul_zero, zero_add, List.sum_cons, List.sum_nil, add_zero]

/-- For `2 ≤ b`, `digitSum b n = 1` if and only if `n` is a power of `b`. -/
theorem digitSum_eq_one_iff_exists_pow {b n : ℕ} (hb : 2 ≤ b) :
    digitSum b n = 1 ↔ ∃ k : ℕ, n = b ^ k := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hn : 0 < n := (digitSum_pos_iff hb).mp (by omega)
    let L := Nat.digits b n
    have hne : L ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne'
    have hsplit := List.dropLast_append_getLast hne
    have hsum : L.dropLast.sum + L.getLast hne = 1 := by
      have hs := congrArg List.sum hsplit
      rw [List.sum_append, List.sum_singleton] at hs
      rw [digitSum_def] at h
      dsimp [L] at hs
      exact hs.trans h
    have hlast_ne : L.getLast hne ≠ 0 := Nat.getLast_digit_ne_zero b hn.ne'
    have hlast : L.getLast hne = 1 := by omega
    have hdrop_sum : L.dropLast.sum = 0 := by omega
    have hdrop_zero : ∀ d ∈ L.dropLast, d = 0 := List.sum_eq_zero_iff.mp hdrop_sum
    have hdrop_rep : L.dropLast = List.replicate L.dropLast.length 0 :=
      List.eq_replicate_iff.mpr ⟨rfl, hdrop_zero⟩
    refine ⟨L.dropLast.length, ?_⟩
    calc
      n = Nat.ofDigits b L := (Nat.ofDigits_digits b n).symm
      _ = Nat.ofDigits b (List.replicate L.dropLast.length 0 ++ [1]) := by
        conv_lhs => rw [← hsplit, hdrop_rep, hlast]
      _ = Nat.ofDigits b (List.replicate L.dropLast.length 0) +
          b ^ (List.replicate L.dropLast.length 0).length * Nat.ofDigits b [1] :=
        Nat.ofDigits_append
      _ = b ^ L.dropLast.length := by
        simp [Nat.ofDigits_replicate_zero]
  · rintro ⟨k, rfl⟩
    exact digitSum_pow hb k

/-- For `2 ≤ b` and a list `L` of digits strictly less than `b`, the base-`b` digit sum of
`Nat.ofDigits b L` is `L.sum`. -/
theorem digitSum_ofDigits {b : ℕ} (hb : 2 ≤ b) {L : List ℕ} (hL : ∀ d ∈ L, d < b) :
    digitSum b (Nat.ofDigits b L) = L.sum :=
  Nat.sum_digits_ofDigits_eq_sum (by omega) ⟨rfl, hL⟩

private lemma ofDigits_ofFn (b : ℕ) :
    ∀ (k : ℕ) (f : Fin k → ℕ),
      Nat.ofDigits b (List.ofFn f) = ∑ i : Fin k, f i * b ^ (i : ℕ)
  | 0, f => by simp
  | k + 1, f => by
    rw [List.ofFn_succ, Nat.ofDigits_cons, ofDigits_ofFn b k (fun i ↦ f i.succ),
      Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- If `n` is represented as a base-`b` polynomial `∑ i, c i * b ^ i` with integer coefficients
satisfying `0 ≤ c i < b`, then `digitSum b n = ∑ i, (c i).toNat`. -/
theorem digitSum_eq_sum_toNat_of_int_poly {b n k : ℕ} (hb : 2 ≤ b) (c : Fin k → ℤ)
    (hn : (n : ℤ) = ∑ i : Fin k, c i * (b : ℤ) ^ (i : ℕ))
    (hc : ∀ i : Fin k, 0 ≤ c i ∧ c i < (b : ℤ)) :
    digitSum b n = ∑ i : Fin k, (c i).toNat := by
  let f : Fin k → ℕ := fun i ↦ (c i).toNat
  let L : List ℕ := List.ofFn f
  have hL : ∀ d ∈ L, d < b := by
    intro d hd
    rw [List.mem_ofFn] at hd
    obtain ⟨i, rfl⟩ := hd
    have hi := hc i
    exact Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg hi.1]; exact hi.2)
  have hof : Nat.ofDigits b L = n := by
    refine Int.natCast_inj.mp ?_
    rw [ofDigits_ofFn b k f, Nat.cast_sum]
    calc
      ∑ i : Fin k, ((f i * b ^ (i : ℕ) : ℕ) : ℤ)
        = ∑ i : Fin k, c i * (b : ℤ) ^ (i : ℕ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [f, Int.toNat_of_nonneg (hc i).1]
      _ = (n : ℤ) := hn.symm
  rw [← hof, digitSum_ofDigits hb hL, List.sum_ofFn]

/-- If `n` is represented as a base-`b` polynomial `∑ i, c i * b ^ i` with integer coefficients
satisfying `0 ≤ c i < b`, then `(digitSum b n : ℤ) = ∑ i, c i`. -/
theorem digitSum_of_int_poly_sum {b n k : ℕ} (hb : 2 ≤ b) (c : Fin k → ℤ)
    (hn : (n : ℤ) = ∑ i : Fin k, c i * (b : ℤ) ^ (i : ℕ))
    (hc : ∀ i : Fin k, 0 ≤ c i ∧ c i < (b : ℤ)) :
    (digitSum b n : ℤ) = ∑ i : Fin k, c i := by
  rw [digitSum_eq_sum_toNat_of_int_poly hb c hn hc, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Int.toNat_of_nonneg (hc i).1

/-- For every `m > 0`, the base-`(m + 1)` digit sum of `n` is congruent to `n` modulo `m`. -/
theorem digitSum_modEq (m n : ℕ) (hm : 0 < m) : digitSum (m + 1) n ≡ n [MOD m] := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm1
  · exact Nat.modEq_one
  · rw [digitSum_def]
    have hmod : (m + 1) % m = 1 := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hm1]
    exact (Nat.modEq_digits_sum m (m + 1) hmod n).symm

/-- If `1 ≤ n` and `d ∣ n`, then `digitSum (d + 1) (n + 1) ≡ 1 [MOD d]`. -/
theorem digitSum_succ_modEq_one_of_dvd {d n : ℕ} (hn : 1 ≤ n) (hd : d ∣ n) :
    digitSum (d + 1) (n + 1) ≡ 1 [MOD d] := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h ↦ by
    subst h
    rw [zero_dvd_iff] at hd
    omega
  have h1 : n + 1 ≡ 1 [MOD d] := by
    simpa using (Nat.modEq_zero_iff_dvd.mpr hd).add_right 1
  exact (digitSum_modEq d (n + 1) hd_pos).trans h1

/-- If `m > 1` is squarefree and composite, `p` is a prime divisor of `m`, and
`digitSum p m ≡ 1 [MOD (p - 1)]`, then `p ≤ digitSum p m`. -/
theorem le_digitSum_of_squarefree_composite {p m : ℕ} (hp : p.Prime) (hpm : p ∣ m)
    (hsf : Squarefree m) (hcomp : ¬ m.Prime) (hm : 1 < m)
    (hmod : digitSum p m ≡ 1 [MOD (p - 1)]) : p ≤ digitSum p m := by
  by_contra! hlt
  have hpos : 0 < digitSum p m := (digitSum_pos_iff hp.two_le).mpr (by omega)
  have hs1 : digitSum p m = 1 := by
    rcases eq_or_lt_of_le hp.two_le with hp2 | hp2
    · omega
    · have hdvd : p - 1 ∣ digitSum p m - 1 := (Nat.modEq_iff_dvd' hpos).mp hmod.symm
      have hlt_sub : digitSum p m - 1 < p - 1 := by omega
      have hsub0 : digitSum p m - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt_sub
      omega
  obtain ⟨k, hk⟩ := (digitSum_eq_one_iff_exists_pow hp.two_le).mp hs1
  rcases k with _ | _ | k
  · rw [pow_zero] at hk
    exact hp.not_dvd_one (hk ▸ hpm)
  · rw [pow_one] at hk
    exact hcomp (hk ▸ hp)
  · have hsq : p * p ∣ m := by
      rw [hk, pow_succ, pow_succ, mul_assoc]
      exact dvd_mul_left (p * p) (p ^ k)
    exact hp.not_isUnit (hsf p hsq)

/-! ### 2. Classical Carmichael Divisor Properties and Kellner–Sondow Criterion -/

/-- A natural number `m` is a Carmichael number if and only if `1 < m`, `m` is not prime, and
`a ^ (m - 1) ≡ 1 [ZMOD m]` for every integer `a` coprime to `m`. -/
theorem isCarmichael_iff_int_modEq {m : ℕ} :
    m.IsCarmichael ↔
      1 < m ∧ ¬ m.Prime ∧ ∀ a : ℤ, IsCoprime a (m : ℤ) → a ^ (m - 1) ≡ 1 [ZMOD (m : ℤ)] := by
  refine ⟨fun hm ↦ ?_, ?_⟩
  · refine ⟨by have := hm.two_lt; omega, hm.not_prime, fun a ha ↦ ?_⟩
    have hunit : IsUnit (a : ZMod m) :=
      isCoprime_zero_right.mp <| by
        simpa using ha.map (Int.castRingHom (ZMod m))
    obtain ⟨u, hu⟩ := hunit
    have hpow := hm.zmod_unit_pow_sub_one u
    rw [Int.ModEq, ← ZMod.intCast_eq_intCast_iff', Int.cast_pow, Int.cast_one, ← hu,
      ← Units.val_pow_eq_pow_val, hpow, Units.val_one]
  · rintro ⟨hm1, hmp, ha⟩
    have hm2 : 2 < m := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm1) with rfl | h2
      · exact False.elim (hmp Nat.prime_two)
      · exact h2
    refine ⟨hm2, hmp, fun b hb ↦ ?_⟩
    have hb_pos : 0 < b := Nat.pos_of_ne_zero fun hb0 ↦ by
      subst hb0
      simp only [coprime_zero_left] at hb
      omega
    have hmod := ha (b : ℤ) (Nat.isCoprime_iff_coprime.mpr hb)
    have hdvd_z : (m : ℤ) ∣ (b : ℤ) ^ (m - 1) - 1 := Int.modEq_iff_dvd.mp hmod.symm
    have hpow_pos : 1 ≤ b ^ (m - 1) := Nat.one_le_pow _ _ hb_pos
    rw [ProbablePrime, ← Int.natCast_dvd_natCast, Int.ofNat_sub hpow_pos, Nat.cast_pow,
      Nat.cast_one]
    exact hdvd_z

/-- For any prime factor `p` of a Carmichael number `m`, the quotient `m / p` satisfies
`1 < m / p`. -/
theorem IsCarmichael.one_lt_div_of_prime_dvd {m p : ℕ} (hm : m.IsCarmichael) (hp : p.Prime)
    (hpm : p ∣ m) : 1 < m / p := by
  have hm_eq : p * (m / p) = m := Nat.mul_div_cancel' hpm
  by_contra! hle
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · rw [h0, mul_zero] at hm_eq
    have := hm.two_lt
    omega
  · rw [h1, mul_one] at hm_eq
    exact hm.not_prime (hm_eq ▸ hp)

/-- R. D. Carmichael's divisor theorem: if `p` is a prime dividing a Carmichael number `m`, then
`p - 1 ∣ m / p - 1`. -/
theorem IsCarmichael.prime_sub_one_dvd_div_sub_one {m p : ℕ} (hm : m.IsCarmichael) (hp : p.Prime)
    (hpm : p ∣ m) : p - 1 ∣ m / p - 1 := by
  have h1 : p - 1 ∣ m - 1 := hm.prime_sub_one_dvd hp hpm
  have hq : 1 ≤ m / p := (hm.one_lt_div_of_prime_dvd hp hpm).le
  have hm_ge : 1 ≤ m := by have := hm.two_lt; omega
  have hp_ge : 1 ≤ p := hp.one_le
  rw [← Int.natCast_dvd_natCast] at h1 ⊢
  have hdiv : ((p - 1 : ℕ) : ℤ) ∣ ((m - 1 : ℕ) : ℤ) - ((p - 1 : ℕ) : ℤ) * ((m / p : ℕ) : ℤ) :=
    _root_.dvd_sub h1 (dvd_mul_right ((p - 1 : ℕ) : ℤ) ((m / p : ℕ) : ℤ))
  have hid : ((m / p - 1 : ℕ) : ℤ) =
      ((m - 1 : ℕ) : ℤ) - ((p - 1 : ℕ) : ℤ) * ((m / p : ℕ) : ℤ) := by
    have hmul : ((p * (m / p) : ℕ) : ℤ) = (m : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' hpm
    rw [Nat.cast_mul] at hmul
    rw [Int.ofNat_sub hq, Int.ofNat_sub hm_ge, Int.ofNat_sub hp_ge]
    linear_combination hmul
  rwa [hid]

/-- Every prime factor `p` of a Carmichael number `m` satisfies `p ^ 2 < m`. -/
theorem IsCarmichael.prime_sq_lt {m p : ℕ} (hm : m.IsCarmichael) (hp : p.Prime)
    (hpm : p ∣ m) : p ^ 2 < m := by
  have hq : 1 < m / p := hm.one_lt_div_of_prime_dvd hp hpm
  have hdvd : p - 1 ∣ m / p - 1 := hm.prime_sub_one_dvd_div_sub_one hp hpm
  have hle : p - 1 ≤ m / p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hq) hdvd
  have hp_le : p ≤ m / p := by omega
  have hne : p ≠ m / p := by
    intro heq
    have hsq : p * p ∣ m := by
      rw [← Nat.mul_div_cancel' hpm, ← heq]
    exact hp.not_isUnit (hm.squarefree p hsq)
  have hp_lt : p < m / p := lt_of_le_of_ne hp_le hne
  calc
    p ^ 2 = p * p := pow_two p
    _ < p * (m / p) := Nat.mul_lt_mul_of_pos_left hp_lt hp.pos
    _ = m := Nat.mul_div_cancel' hpm

/-- R. D. Carmichael's non-divisibility theorem: if `p` and `q` are primes dividing a Carmichael
number `m`, then `p` does not divide `q - 1`. -/
theorem IsCarmichael.not_prime_dvd_prime_sub_one {m p q : ℕ} (hm : m.IsCarmichael) (hp : p.Prime)
    (hq : q.Prime) (hpm : p ∣ m) (hqm : q ∣ m) : ¬ (p ∣ q - 1) := by
  intro hpq
  have hdvd : p ∣ m - 1 := dvd_trans hpq (hm.prime_sub_one_dvd hq hqm)
  have hm_ge : 1 ≤ m := by have := hm.two_lt; omega
  have h1 : p ∣ 1 := by
    have hsub := Nat.dvd_sub hpm hdvd
    rwa [Nat.sub_sub_self hm_ge] at hsub
  exact hp.not_dvd_one h1

/-- **Kellner–Sondow theorem**: an integer `m > 1` is a Carmichael number if and only if `m` is
squarefree and every prime factor `p` of `m` satisfies `p ≤ digitSum p m` and
`digitSum p m ≡ 1 [MOD (p - 1)]`. -/
theorem isCarmichael_iff_digitSum {m : ℕ} (hm : 1 < m) :
    m.IsCarmichael ↔
      Squarefree m ∧ ∀ p : ℕ, p.Prime → p ∣ m →
        p ≤ digitSum p m ∧ digitSum p m ≡ 1 [MOD (p - 1)] := by
  refine ⟨fun hc ↦ ⟨hc.squarefree, fun p hp hpm ↦ ?_⟩, ?_⟩
  · have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    have hmod_m : m ≡ 1 [MOD (p - 1)] :=
      ((Nat.modEq_iff_dvd' hm.le).mpr (hc.prime_sub_one_dvd hp hpm)).symm
    have hmod : digitSum p m ≡ 1 [MOD (p - 1)] := by
      have hdm := digitSum_modEq (p - 1) m hp1
      rw [Nat.sub_add_cancel hp.one_le] at hdm
      exact hdm.trans hmod_m
    exact ⟨le_digitSum_of_squarefree_composite hp hpm hc.squarefree hc.not_prime hm hmod, hmod⟩
  · rintro ⟨hsf, hfor⟩
    have hnp : ¬ m.Prime := by
      intro hmp
      have hle := (hfor m hmp dvd_rfl).1
      have h1 : digitSum m m = 1 := by
        simpa using digitSum_pow hmp.two_le 1
      omega
    have hm2 : 2 < m := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | h2
      · exact False.elim (hnp Nat.prime_two)
      · exact h2
    refine isCarmichael_iff_korselt.mpr ⟨hm2, hnp, hsf, fun p hp hpm ↦ ?_⟩
    have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    have hdm := digitSum_modEq (p - 1) m hp1
    rw [Nat.sub_add_cancel hp.one_le] at hdm
    have hm_mod : 1 ≡ m [MOD (p - 1)] := ((hfor p hp hpm).2.symm.trans hdm)
    exact (Nat.modEq_iff_dvd' hm.le).mp hm_mod

/-! ### 3. Primary Carmichael Numbers and Benchmark Witnesses -/

/-- A natural number `m` is a **primary Carmichael number** if `m` is a Carmichael number and
`digitSum p m = p` for every prime factor `p` of `m`. -/
@[expose]
def IsPrimaryCarmichael (m : ℕ) : Prop :=
  m.IsCarmichael ∧ ∀ p : ℕ, p.Prime → p ∣ m → digitSum p m = p

/-- Definitional unfolding of `Nat.IsPrimaryCarmichael`. -/
lemma isPrimaryCarmichael_def (m : ℕ) :
    IsPrimaryCarmichael m = (m.IsCarmichael ∧ ∀ p : ℕ, p.Prime → p ∣ m → digitSum p m = p) :=
  rfl

/-- Unfolding characterization of `Nat.IsPrimaryCarmichael`. -/
@[simp, grind =]
theorem isPrimaryCarmichael_iff (m : ℕ) :
    IsPrimaryCarmichael m ↔ m.IsCarmichael ∧ ∀ p : ℕ, p.Prime → p ∣ m → digitSum p m = p :=
  Iff.rfl

/-- Every primary Carmichael number is a Carmichael number. -/
theorem IsPrimaryCarmichael.isCarmichael {m : ℕ} (hm : IsPrimaryCarmichael m) : m.IsCarmichael :=
  hm.1

/-- For a primary Carmichael number `m` and any prime divisor `p` of `m`, `digitSum p m = p`. -/
theorem IsPrimaryCarmichael.digitSum_eq {m p : ℕ} (hm : IsPrimaryCarmichael m) (hp : p.Prime)
    (hpm : p ∣ m) : digitSum p m = p :=
  hm.2 p hp hpm

/-- The base-`3` digit sum of `561 = 2 \cdot 3^5 + 2 \cdot 3^3 + 2 \cdot 3^2 + 1 \cdot 3` is
`7`. -/
theorem digitSum_three_561 : digitSum 3 561 = 7 := by
  have h561 : Nat.ofDigits 3 [0, 1, 2, 2, 0, 2] = 561 := by norm_num [Nat.ofDigits]
  rw [← h561, digitSum_ofDigits (by omega)]
  · norm_num
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- `561` is the smallest Carmichael number (`Nat.isCarmichael_561`), yet is not a primary
Carmichael number because `digitSum 3 561 = 7 ≠ 3`. -/
theorem not_isPrimaryCarmichael_561 : ¬ IsPrimaryCarmichael 561 := by
  intro h
  have h3 : digitSum 3 561 = 3 :=
    h.digitSum_eq Nat.prime_three (by norm_num)
  rw [digitSum_three_561] at h3
  norm_num at h3

private lemma isCarmichael_1729 : IsCarmichael 1729 := by
  simp [isCarmichael_iff_korselt_primeFactorsList]
  norm_num

/-- `1729 = 7 * 13 * 19` is a primary Carmichael number: `digitSum 7 1729 = 7`,
`digitSum 13 1729 = 13`, and `digitSum 19 1729 = 19`. -/
theorem isPrimaryCarmichael_1729 : IsPrimaryCarmichael 1729 := by
  refine ⟨isCarmichael_1729, fun p hp hpm ↦ ?_⟩
  have hfact : 1729 = 7 * (13 * 19) := by norm_num
  rw [hfact] at hpm
  rcases hp.dvd_mul.mp hpm with h7 | h13_19
  · have hp7 : p = 7 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h7
    subst hp7
    have hof : Nat.ofDigits 7 [0, 2, 0, 5] = 1729 := by norm_num [Nat.ofDigits]
    rw [← hof, digitSum_ofDigits (by omega)]
    · norm_num
    · intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> norm_num
  · rcases hp.dvd_mul.mp h13_19 with h13 | h19
    · have hp13 : p = 13 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h13
      subst hp13
      have hof : Nat.ofDigits 13 [0, 3, 10] = 1729 := by norm_num [Nat.ofDigits]
      rw [← hof, digitSum_ofDigits (by omega)]
      · norm_num
      · intro d hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> norm_num
    · have hp19 : p = 19 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h19
      subst hp19
      have hof : Nat.ofDigits 19 [0, 15, 4] = 1729 := by norm_num [Nat.ofDigits]
      rw [← hof, digitSum_ofDigits (by omega)]
      · norm_num
      · intro d hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> norm_num

end Nat
