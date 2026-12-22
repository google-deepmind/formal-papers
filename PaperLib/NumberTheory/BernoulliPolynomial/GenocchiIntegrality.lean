module

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import PaperLib.NumberTheory.BernoulliPolynomial.Genocchi
public import Mathlib.Data.Nat.Factorization.Basic

import PaperLib.NumberTheory.BernoulliPolynomial.AdamsCongruence
import PaperLib.NumberTheory.BernoulliPolynomial.ToddDenominator

/-!
# Integrality and Odd-Part Divisibility of Genocchi Numbers

This module establishes the classical arithmetic theory of the Genocchi numbers
$G_n = 2(1 - 2^n) B_n$ (Genocchi, 1852; Comtet, 1974) and its consequences for the constant terms
$E_n(0)$ of Euler polynomials:

1. **Euler–Genocchi origin bridge**: over every commutative $\mathbb{Q}$-algebra $R$,
   $(n + 1) E_n(0) = G_{n+1}$ and $E_n(0) = G_{n+1} / (n + 1)$, with rational and real
   specializations (`Polynomial.aeval_euler_zero_eq_genocchiNumber`,
   `Polynomial.aeval_euler_zero_div`, `Polynomial.eval_euler_zero_eq_genocchiNumber_div`,
   `Bernoulli.eulerFun_zero_eq_genocchiNumber_div`).
2. **Genocchi's integrality theorem (1852)**: every Genocchi number $G_n \in \mathbb{Q}$ has
   reduced denominator $1$ (`Bernoulli.genocchiNumber_den_eq_one`,
   `Bernoulli.exists_intCast_eq_genocchiNumber`), proved via the von Staudt–Clausen theorem and
   Fermat's little theorem. We package the canonical integer sequence `Bernoulli.intGenocchi`
   together with its cast lemmas and initial values through $n = 8$.
3. **Odd-part divisibility and dyadic denominators**: for every integer $n \ge 1$, the odd part
   $n_{\mathrm{odd}} = \mathrm{ordCompl}_2(n)$ divides $G_n$ in $\mathbb{Z}$
   (`Bernoulli.ordCompl_two_dvd_natAbs_intGenocchi`, `Bernoulli.ordCompl_two_dvd_intGenocchi`),
   combining Adams's congruence when $(q - 1) \nmid 2k$ with an elementary $q$-adic lifting
   identity and von Staudt–Clausen squarefreeness when $(q - 1) \mid 2k$. Consequently, for every
   $n \in \mathbb{N}$, $\mathrm{den}(G_{n+1} / (n + 1)) \mid 2^{v_2(n + 1)}$ and
   $G_{n+1} / (n + 1) = a / 2^e$ with $a \in \mathbb{Z}$ and $e \le v_2(n + 1)$
   (`Bernoulli.den_genocchiNumber_div_dvd_two_pow`, `Bernoulli.exists_dyadic_genocchiNumber_div`),
   with sharpness witnessed at $n = 6$ ($|G_6| = 3 = 6_{\mathrm{odd}}$) and $n = 7$
   ($G_8 / 8 = 17 / 8$, $\mathrm{den} = 2^3 = 2^{v_2(8)}$).

All results are proved unconditionally under standard Lean axioms.

## Main declarations

- `Polynomial.aeval_euler_zero_eq_genocchiNumber`, `Polynomial.aeval_euler_zero_div`,
  `Polynomial.eval_euler_zero_eq_genocchiNumber_div`,
  `Bernoulli.eulerFun_zero_eq_genocchiNumber_div`: Euler polynomial evaluation at $0$ via
  $G_{n+1} / (n + 1)$
- `Bernoulli.genocchiNumber_den_eq_one`, `Bernoulli.exists_intCast_eq_genocchiNumber`:
  Genocchi's integrality theorem $G_n \in \mathbb{Z}$
- `Bernoulli.intGenocchi`, `Bernoulli.intGenocchi_def`, `Bernoulli.ratCast_intGenocchi`,
  `Bernoulli.cast_intGenocchi`: integer Genocchi sequence and $\mathbb{Q}$-algebra casts
- `Bernoulli.ordCompl_two_dvd_natAbs_intGenocchi`, `Bernoulli.ordCompl_two_dvd_intGenocchi`:
  divisibility of $G_n$ by the odd part $\mathrm{ordCompl}_2(n)$ for $n \ge 1$
- `Bernoulli.den_genocchiNumber_div_dvd_two_pow`, `Bernoulli.exists_dyadic_genocchiNumber_div`:
  dyadic denominator bound $\mathrm{den}(G_{n+1}/(n+1)) \mid 2^{v_2(n+1)}$ and dyadic
  representation

## References

* Bakir Farhi, *On the sum of the values of a polynomial at natural numbers which form a
  decreasing arithmetic progression*, arXiv:2110.07400 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Polynomial

/-- Over any commutative $\mathbb{Q}$-algebra $R$, evaluating the $n$-th Euler polynomial at $0$
yields $E_n(0) = G_{n+1} / (n + 1)$. -/
theorem aeval_euler_zero_div {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    Polynomial.aeval (0 : R) (Polynomial.euler n) =
      algebraMap ℚ R (genocchiNumber (n + 1) / (n + 1 : ℚ)) := by
  rw [Polynomial.aeval_euler_zero, genocchiNumber_eq_mul_bernoulli]
  congr 1
  ring

/-- Over any commutative $\mathbb{Q}$-algebra $R$, $(n + 1) E_n(0) = G_{n+1}$. -/
theorem aeval_euler_zero_eq_genocchiNumber {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    (n + 1 : R) * Polynomial.aeval (0 : R) (Polynomial.euler n) =
      algebraMap ℚ R (genocchiNumber (n + 1)) := by
  have hn : (n + 1 : ℚ) ≠ 0 := by positivity
  have hcast : (n + 1 : R) = algebraMap ℚ R (n + 1 : ℚ) := by
    simp [map_add, map_natCast, map_one]
  rw [aeval_euler_zero_div, hcast, ← map_mul, mul_div_cancel₀ _ hn]

/-- Rational evaluation of the $n$-th Euler polynomial at $0$ in terms of `genocchiNumber`:
$E_n(0) = G_{n+1} / (n + 1)$. -/
theorem eval_euler_zero_eq_genocchiNumber_div (n : ℕ) :
    (Polynomial.euler n).eval 0 = genocchiNumber (n + 1) / (n + 1 : ℚ) := by
  simpa using aeval_euler_zero_div (R := ℚ) n

end Polynomial

namespace Bernoulli

section EulerOriginBridge

/-- Real evaluation of the $n$-th Euler polynomial at $0$ in terms of `genocchiNumber`:
$E_n(0) = G_{n+1} / (n + 1)$. -/
theorem eulerFun_zero_eq_genocchiNumber_div (n : ℕ) :
    eulerFun n 0 = (genocchiNumber (n + 1) : ℝ) / (n + 1 : ℝ) := by
  rw [eulerFun_def, Polynomial.aeval_euler_zero_div]
  simp

end EulerOriginBridge

section GenocchiIntegrality

/-- Fermat's little theorem specialized to $2^{2k} - 1$: for every odd prime $p$ with
$(p - 1) \mid 2k$, $p$ divides $2^{2k} - 1$. -/
private lemma odd_prime_dvd_two_pow_sub_one {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hdvd : p - 1 ∣ m) : p ∣ 2 ^ m - 1 := by
  have hfp : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, rfl⟩ := hdvd
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hp_dvd_two : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_dvd_two)
  have hpow : (2 : ZMod p) ^ ((p - 1) * r) = 1 := by
    rw [pow_mul, ZMod.pow_card_sub_one_eq_one h2_ne, one_pow]
  have hsub : ((2 ^ ((p - 1) * r) - 1 : ℕ) : ZMod p) = 0 := by
    have h1le : 1 ≤ 2 ^ ((p - 1) * r) := Nat.one_le_pow _ _ (by decide)
    rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hpow, sub_self]
  exact (ZMod.natCast_eq_zero_iff _ p).mp hsub

/-- For every $k \ge 1$, the von Staudt–Clausen denominator $\mathrm{den}(B_{2k})$ divides
$2(2^{2k} - 1)$. -/
private lemma den_bernoulli_two_mul_dvd_two_mul_pow_sub_one {k : ℕ} (hk : 1 ≤ k) :
    (bernoulli (2 * k)).den ∣ 2 * (2 ^ (2 * k) - 1) := by
  set d := (bernoulli (2 * k)).den
  set M := 2 * (2 ^ (2 * k) - 1)
  have hd_ne : d ≠ 0 := Rat.den_nz _
  have hpow_ge : 4 ≤ 2 ^ (2 * k) := by
    calc 4 = 2 ^ (2 * 1) := by decide
      _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
  have hM_ne : M ≠ 0 := by omega
  rw [← Nat.factorization_le_iff_dvd hd_ne hM_ne]
  intro p
  by_cases hp : p.Prime
  · by_cases hpd : p ∣ d
    · have hd_le : d.factorization p ≤ 1 := by
        by_contra hgt
        have h2le : 2 ≤ d.factorization p := by omega
        have hsq : p * p ∣ d := by
          simpa [sq] using (hp.pow_dvd_iff_le_factorization hd_ne).mpr h2le
        exact hp.ne_one (Nat.isUnit_iff.mp ((squarefree_den_bernoulli_two_mul k) p hsq))
      have hpM : p ∣ M := by
        by_cases hp2 : p = 2
        · subst hp2; exact dvd_mul_right 2 _
        · have hpk : p - 1 ∣ 2 * k := (prime_dvd_den_bernoulli_two_mul_iff hp hk).mp hpd
          exact dvd_mul_of_dvd_right (odd_prime_dvd_two_pow_sub_one hp hp2 hpk) 2
      have h1le : 1 ≤ M.factorization p := (hp.dvd_iff_one_le_factorization hM_ne).mp hpM
      omega
    · simp [Nat.factorization_eq_zero_of_not_dvd hpd]
  · simp [Nat.factorization_eq_zero_of_not_prime d hp]

/-- **Genocchi's Theorem (1852)**: every Genocchi number $G_n \in \mathbb{Q}$ has reduced
denominator $1$, i.e., $G_n$ is an integer. -/
@[simp, grind =]
theorem genocchiNumber_den_eq_one (n : ℕ) : (genocchiNumber n).den = 1 := by
  rcases n with _ | _ | m
  · simp
  · simp
  · rcases Nat.even_or_odd (m + 2) with ⟨k, hk_eq⟩ | hodd
    · rw [hk_eq, ← two_mul]
      have hk : 1 ≤ k := by omega
      obtain ⟨c, hc⟩ := den_bernoulli_two_mul_dvd_two_mul_pow_sub_one hk
      have h1le : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow _ _ (by decide)
      have heq : genocchiNumber (2 * k) =
          ((-((c : ℤ) * (bernoulli (2 * k)).num) : ℤ) : ℚ) := by
        rw [genocchiNumber_eq_mul_bernoulli]
        have hM : (2 : ℚ) * (1 - (2 : ℚ) ^ (2 * k)) =
            -(((2 * (2 ^ (2 * k) - 1) : ℕ) : ℚ)) := by
          rw [Nat.cast_mul, Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
          ring
        rw [hM, hc, Nat.cast_mul]
        push_cast
        calc -(((bernoulli (2 * k)).den : ℚ) * (c : ℚ)) * bernoulli (2 * k)
            = -(c : ℚ) * (bernoulli (2 * k) * ((bernoulli (2 * k)).den : ℚ)) := by ring
          _ = -(c : ℚ) * ((bernoulli (2 * k)).num : ℚ) := by rw [Rat.mul_den_eq_num]
          _ = -((c : ℚ) * ((bernoulli (2 * k)).num : ℚ)) := by ring
      rw [heq]
      rfl
    · rw [genocchiNumber_eq_zero_of_odd hodd (by omega), Rat.den_zero]

/-- **Genocchi's Theorem (integer witness form)**: every rational Genocchi number $G_n$ is the
cast of an integer. -/
theorem exists_intCast_eq_genocchiNumber (n : ℕ) : ∃ z : ℤ, (z : ℚ) = genocchiNumber n := by
  refine ⟨(genocchiNumber n).num, ?_⟩
  simpa [genocchiNumber_den_eq_one n] using (genocchiNumber n).num_div_den

/-- The integer-valued Genocchi sequence $G_n \in \mathbb{Z}$, defined as the numerator of
`genocchiNumber n` (whose denominator is $1$ by `Bernoulli.genocchiNumber_den_eq_one`). -/
def intGenocchi (n : ℕ) : ℤ := (genocchiNumber n).num

/-- Definitional formula for `Bernoulli.intGenocchi` as `(genocchiNumber n).num`. -/
theorem intGenocchi_def (n : ℕ) : intGenocchi n = (genocchiNumber n).num := by rfl

/-- The rational cast of `Bernoulli.intGenocchi n` equals `genocchiNumber n`. -/
@[simp, norm_cast, grind =]
theorem ratCast_intGenocchi (n : ℕ) : (intGenocchi n : ℚ) = genocchiNumber n := by
  simpa [intGenocchi, genocchiNumber_den_eq_one n] using (genocchiNumber n).num_div_den

/-- Over any ring $R$ that is a $\mathbb{Q}$-algebra, the integer cast of `Bernoulli.intGenocchi n`
agrees with the $\mathbb{Q}$-algebra map applied to `genocchiNumber n`. -/
@[grind =]
theorem cast_intGenocchi {R : Type*} [Ring R] [Algebra ℚ R] (n : ℕ) :
    (intGenocchi n : R) = algebraMap ℚ R (genocchiNumber n) := by
  rw [← ratCast_intGenocchi n, map_intCast]

/-- Every odd Genocchi integer $G_n$ with $n > 1$ vanishes. -/
theorem intGenocchi_eq_zero_of_odd {n : ℕ} (hn : Odd n) (h1 : 1 < n) : intGenocchi n = 0 := by
  rw [intGenocchi_def, genocchiNumber_eq_zero_of_odd hn h1, Rat.num_zero]

/-- At $n = 0$, $G_0 = 0$. -/
@[simp, grind =]
theorem intGenocchi_zero : intGenocchi 0 = 0 := by
  simp [intGenocchi_def]

/-- At $n = 1$, $G_1 = 1$. -/
@[simp, grind =]
theorem intGenocchi_one : intGenocchi 1 = 1 := by
  simp [intGenocchi_def]

/-- At $n = 2$, $G_2 = -1$. -/
@[simp, grind =]
theorem intGenocchi_two : intGenocchi 2 = -1 := by
  simp [intGenocchi_def]

/-- At $n = 3$, $G_3 = 0$. -/
@[simp, grind =]
theorem intGenocchi_three : intGenocchi 3 = 0 := by
  simp [intGenocchi_def]

/-- At $n = 4$, $G_4 = 1$. -/
@[simp, grind =]
theorem intGenocchi_four : intGenocchi 4 = 1 := by
  simp [intGenocchi_def]

/-- At $n = 5$, $G_5 = 0$. -/
@[simp, grind =]
theorem intGenocchi_five : intGenocchi 5 = 0 := by
  simp [intGenocchi_def]

/-- At $n = 6$, $G_6 = -3$. -/
@[simp, grind =]
theorem intGenocchi_six : intGenocchi 6 = -3 := by
  simp [intGenocchi_def]

/-- At $n = 7$, $G_7 = 0$. -/
@[simp, grind =]
theorem intGenocchi_seven : intGenocchi 7 = 0 := by
  exact intGenocchi_eq_zero_of_odd ⟨3, by ring⟩ (by decide)

private lemma genocchiNumber_seven_priv : genocchiNumber 7 = 0 :=
  genocchiNumber_eq_zero_of_odd ⟨3, by ring⟩ (by decide)

private lemma genocchiNumber_eight_priv : genocchiNumber 8 = 17 := by
  have hc1 : (Nat.choose 8 1 : ℚ) = 8 := mod_cast (by decide : Nat.choose 8 1 = 8)
  have hc2 : (Nat.choose 8 2 : ℚ) = 28 := mod_cast (by decide : Nat.choose 8 2 = 28)
  have hc4 : (Nat.choose 8 4 : ℚ) = 70 := mod_cast (by decide : Nat.choose 8 4 = 70)
  have hc6 : (Nat.choose 8 6 : ℚ) = 28 := mod_cast (by decide : Nat.choose 8 6 = 28)
  have hr := sum_choose_genocchiNumber_add_genocchiNumber 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, genocchiNumber_zero, genocchiNumber_one,
    genocchiNumber_two, genocchiNumber_three, genocchiNumber_four, genocchiNumber_five,
    genocchiNumber_six, genocchiNumber_seven_priv, hc1, hc2, hc4, hc6] at hr
  norm_num at hr
  linarith

/-- At $n = 8$, $G_8 = 17$. -/
@[simp, grind =]
theorem intGenocchi_eight : intGenocchi 8 = 17 := by
  rw [intGenocchi_def, genocchiNumber_eight_priv]
  norm_num

end GenocchiIntegrality

section OddPartDivisibility

/-- Exact natural-number relation between $|G_{2k}|$ and the reduced fraction of $B_{2k}$:
$\mathrm{den}(B_{2k}) \cdot |G_{2k}| = 2(2^{2k} - 1) \cdot |\mathrm{num}(B_{2k})|$. -/
private lemma den_bernoulli_mul_natAbs_intGenocchi (k : ℕ) :
    (bernoulli (2 * k)).den * (intGenocchi (2 * k)).natAbs =
      2 * (2 ^ (2 * k) - 1) * (bernoulli (2 * k)).num.natAbs := by
  have h1le : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow _ _ (by decide)
  have hrat : ((((bernoulli (2 * k)).den : ℤ) * intGenocchi (2 * k) : ℤ) : ℚ) =
      ((-((2 * (2 ^ (2 * k) - 1) : ℕ) : ℤ) * (bernoulli (2 * k)).num : ℤ) : ℚ) := by
    push_cast
    rw [genocchiNumber_eq_mul_bernoulli, Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one]
    calc ((bernoulli (2 * k)).den : ℚ) * (2 * (1 - 2 ^ (2 * k)) * bernoulli (2 * k))
        = 2 * (1 - 2 ^ (2 * k)) * (bernoulli (2 * k) * ((bernoulli (2 * k)).den : ℚ)) := by ring
      _ = 2 * (1 - 2 ^ (2 * k)) * ((bernoulli (2 * k)).num : ℚ) := by rw [Rat.mul_den_eq_num]
      _ = -(2 * (2 ^ (2 * k) - 1)) * ((bernoulli (2 * k)).num : ℚ) := by ring
  have hint : ((bernoulli (2 * k)).den : ℤ) * intGenocchi (2 * k) =
      -((2 * (2 ^ (2 * k) - 1) : ℕ) : ℤ) * (bernoulli (2 * k)).num :=
    Int.cast_injective hrat
  have hnat := congrArg Int.natAbs hint
  simpa only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast] using hnat

/-- For any $y \ge 1$ and $r \in \mathbb{N}$, $y - 1$ divides $y^r - 1$. -/
private lemma sub_one_dvd_pow_sub_one {y : ℕ} (hy : 1 ≤ y) (r : ℕ) :
    y - 1 ∣ y ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr1 : 1 ≤ y ^ r := Nat.one_le_pow _ _ hy
    have hsucc1 : 1 ≤ y ^ (r + 1) := Nat.one_le_pow _ _ hy
    have hsplit : y ^ (r + 1) - 1 = y * (y ^ r - 1) + (y - 1) := by
      zify [hy, hr1, hsucc1]
      ring
    rw [hsplit]
    exact Nat.dvd_add (dvd_mul_of_dvd_right ih y) (dvd_refl _)

/-- Elementary $q$-adic lifting lemma: if $a \ge 1$ and $q \mid (a - 1)$, then
$q^{e + 1} \mid (a^{q^e} - 1)$ for every $e \in \mathbb{N}$. -/
private lemma pow_succ_dvd_pow_pow_sub_one {q a : ℕ} (hq : 1 ≤ q) (ha : 1 ≤ a)
    (hdvd : q ∣ a - 1) (e : ℕ) : q ^ (e + 1) ∣ a ^ (q ^ e) - 1 := by
  induction e with
  | zero => simpa using hdvd
  | succ e ih =>
    set x := a ^ (q ^ e)
    have hx : 1 ≤ x := Nat.one_le_pow _ _ ha
    have hpow_eq : a ^ (q ^ (e + 1)) = x ^ q := by rw [pow_succ, pow_mul]
    rw [hpow_eq]
    have hgeom : (x - 1) * (∑ j ∈ Finset.range q, x ^ j) = x ^ q - 1 := by
      have hz : ((x : ℤ) - 1) * (∑ j ∈ Finset.range q, (x : ℤ) ^ j) = (x : ℤ) ^ q - 1 := by
        rw [mul_comm, geom_sum_mul]
      have hx_pow : 1 ≤ x ^ q := Nat.one_le_pow _ _ hx
      refine Int.ofNat_inj.mp ?_
      calc (((x - 1) * ∑ j ∈ Finset.range q, x ^ j : ℕ) : ℤ)
          = ((x : ℤ) - 1) * (∑ j ∈ Finset.range q, (x : ℤ) ^ j) := by
            simp [Nat.cast_sub hx]
        _ = (x : ℤ) ^ q - 1 := hz
        _ = ((x ^ q - 1 : ℕ) : ℤ) := by simp [Nat.cast_sub hx_pow]
    have hq_dvd_x : q ∣ x - 1 := (dvd_pow_self q (Nat.succ_ne_zero e)).trans ih
    have hne : NeZero q := ⟨by omega⟩
    have hx_mod : (x : ZMod q) = 1 := by
      have hsub0 : ((x - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hq_dvd_x
      rw [Nat.cast_sub hx, Nat.cast_one, sub_eq_zero] at hsub0
      exact hsub0
    have hsum_dvd : q ∣ ∑ j ∈ Finset.range q, x ^ j := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      simp [hx_mod]
    rw [← hgeom, pow_succ]
    exact mul_dvd_mul ih hsum_dvd

/-- For any odd prime $q$ with $(q - 1) \mid 2k$ and $q^e \mid 2k$, one has
$q^{e + 1} \mid (2^{2k} - 1)$. -/
private lemma prime_pow_succ_dvd_two_pow_sub_one {q k e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hpk : q - 1 ∣ 2 * k) (hqe : q ^ e ∣ 2 * k) : q ^ (e + 1) ∣ 2 ^ (2 * k) - 1 := by
  obtain ⟨m, hm⟩ := hpk
  have hq3 : 3 ≤ q := by
    have hgt := hq.two_le
    omega
  have hcop : Nat.Coprime (q ^ e) (q - 1) := by
    refine (hq.coprime_iff_not_dvd.mpr ?_).pow_left e
    intro hd
    have hle := Nat.le_of_dvd (by omega) hd
    omega
  have hqe_m : q ^ e ∣ m := hcop.dvd_of_dvd_mul_left (hm ▸ hqe)
  obtain ⟨r, rfl⟩ := hqe_m
  have hbase : q ∣ 2 ^ (q - 1) - 1 := odd_prime_dvd_two_pow_sub_one hq hq2 (dvd_refl _)
  have hlift : q ^ (e + 1) ∣ (2 ^ (q - 1)) ^ (q ^ e) - 1 :=
    pow_succ_dvd_pow_pow_sub_one (by omega) (Nat.one_le_pow _ _ (by decide)) hbase e
  rw [← pow_mul] at hlift
  have hdvd_r : 2 ^ ((q - 1) * q ^ e) - 1 ∣ (2 ^ ((q - 1) * q ^ e)) ^ r - 1 :=
    sub_one_dvd_pow_sub_one (Nat.one_le_pow _ _ (by decide)) r
  rw [← pow_mul] at hdvd_r
  rw [hm, ← mul_assoc]
  exact hlift.trans hdvd_r

/-- Every odd prime power $q^{v_q(2k)}$ ($k \ge 1$) divides $|G_{2k}|$. -/
private lemma odd_prime_pow_factorization_dvd_natAbs_intGenocchi {q k : ℕ} (hq : q.Prime)
    (hq2 : q ≠ 2) (hk : 1 ≤ k) :
    q ^ (2 * k).factorization q ∣ (intGenocchi (2 * k)).natAbs := by
  set e := (2 * k).factorization q
  have hrel := den_bernoulli_mul_natAbs_intGenocchi k
  by_cases hpk : q - 1 ∣ 2 * k
  · have hqe : q ^ e ∣ 2 * k := Nat.ordProj_dvd (2 * k) q
    have hpow_M : q ^ (e + 1) ∣ 2 * (2 ^ (2 * k) - 1) * (bernoulli (2 * k)).num.natAbs :=
      dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (prime_pow_succ_dvd_two_pow_sub_one hq hq2 hpk hqe) 2) _
    rw [← hrel] at hpow_M
    have hqd : q ∣ (bernoulli (2 * k)).den :=
      (prime_dvd_den_bernoulli_two_mul_iff hq hk).mpr hpk
    obtain ⟨d', hd'⟩ := hqd
    have hnd' : ¬ q ∣ d' := by
      intro hqd'
      obtain ⟨c, rfl⟩ := hqd'
      exact hq.ne_one
        (Nat.isUnit_iff.mp ((squarefree_den_bernoulli_two_mul k) q ⟨c, by rw [hd']; ring⟩))
    have hmul : q * q ^ e ∣ q * (d' * (intGenocchi (2 * k)).natAbs) := by
      simpa only [pow_succ', hd', mul_assoc] using hpow_M
    have hdiv : q ^ e ∣ d' * (intGenocchi (2 * k)).natAbs :=
      Nat.dvd_of_mul_dvd_mul_left hq.pos hmul
    exact ((hq.coprime_iff_not_dvd.mpr hnd').pow_left e).dvd_of_dvd_mul_left hdiv
  · have hpow_num : q ^ e ∣ (bernoulli (2 * k)).num.natAbs :=
      prime_pow_dvd_num_bernoulli_of_not_dvd hq hk hpk
    have hpow_rhs : q ^ e ∣ (bernoulli (2 * k)).den * (intGenocchi (2 * k)).natAbs := by
      rw [hrel]
      exact dvd_mul_of_dvd_right hpow_num _
    have hnd : ¬ q ∣ (bernoulli (2 * k)).den :=
      fun hd ↦ hpk ((prime_dvd_den_bernoulli_two_mul_iff hq hk).mp hd)
    exact ((hq.coprime_iff_not_dvd.mpr hnd).pow_left e).dvd_of_dvd_mul_left hpow_rhs

/-- For every integer $n \ge 1$, the odd part $\mathrm{ordCompl}_2(n)$ divides $|G_n|$. -/
theorem ordCompl_two_dvd_natAbs_intGenocchi {n : ℕ} (hn : 1 ≤ n) :
    ordCompl[2] n ∣ (intGenocchi n).natAbs := by
  rcases eq_or_lt_of_le hn with rfl | hn1
  · simp
  · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hodd
    · rw [← two_mul] at hn1 ⊢
      have hk : 1 ≤ k := by omega
      have hord_ne : ordCompl[2] (2 * k) ≠ 0 := by
        have hpos : 0 < ordCompl[2] (2 * k) := Nat.ordCompl_pos 2 (by omega)
        omega
      have hG_ne : (intGenocchi (2 * k)).natAbs ≠ 0 := by
        have hrel := den_bernoulli_mul_natAbs_intGenocchi k
        have hB_ne : (bernoulli (2 * k)).num.natAbs ≠ 0 :=
          Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr (bernoulli_two_mul_ne_zero k))
        have hpow_ge : 4 ≤ 2 ^ (2 * k) := by
          calc 4 = 2 ^ (2 * 1) := by decide
            _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
        intro h0
        rw [h0, mul_zero] at hrel
        have hpos : 0 < 2 * (2 ^ (2 * k) - 1) * (bernoulli (2 * k)).num.natAbs :=
          Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hB_ne)
        omega
      rw [← Nat.factorization_le_iff_dvd hord_ne hG_ne]
      intro q
      by_cases hq : q.Prime
      · by_cases hq2 : q = 2
        · subst hq2
          have hnot2 : ¬ 2 ∣ ordCompl[2] (2 * k) :=
            Nat.not_dvd_ordCompl Nat.prime_two (by omega)
          simp [Nat.factorization_eq_zero_of_not_dvd hnot2]
        · have hle_2k : (ordCompl[2] (2 * k)).factorization q ≤ (2 * k).factorization q :=
            (Nat.factorization_le_iff_dvd hord_ne (by omega)).mpr
              (Nat.ordCompl_dvd (2 * k) 2) q
          have hdvd := odd_prime_pow_factorization_dvd_natAbs_intGenocchi hq hq2 hk
          exact hle_2k.trans ((hq.pow_dvd_iff_le_factorization hG_ne).mp hdvd)
      · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
    · rw [intGenocchi_eq_zero_of_odd hodd hn1]
      simp

/-- **Odd-part divisibility of Genocchi numbers**: for every integer $n \ge 1$, the odd part
$\mathrm{ordCompl}_2(n)$ of $n$ divides the integer Genocchi number $G_n$. -/
theorem ordCompl_two_dvd_intGenocchi {n : ℕ} (hn : 1 ≤ n) :
    ((ordCompl[2] n : ℕ) : ℤ) ∣ intGenocchi n := by
  rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  exact ordCompl_two_dvd_natAbs_intGenocchi hn

/-- If $(d : \mathbb{Q}) \cdot r$ is an integer cast, then $r.\mathrm{den} \mid d$. -/
private lemma den_dvd_of_natCast_mul_eq_intCast {r : ℚ} {d : ℕ} {a : ℤ}
    (h : (d : ℚ) * r = (a : ℚ)) : r.den ∣ d := by
  have hrat : (((d : ℤ) * r.num : ℤ) : ℚ) = ((a * (r.den : ℤ) : ℤ) : ℚ) := by
    push_cast
    calc (d : ℚ) * (r.num : ℚ)
        = (d : ℚ) * (r * (r.den : ℚ)) := by rw [Rat.mul_den_eq_num]
      _ = ((d : ℚ) * r) * (r.den : ℚ) := by ring
      _ = (a : ℚ) * (r.den : ℚ) := by rw [h]
  have hnat : d * r.num.natAbs = a.natAbs * r.den := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using
      congrArg Int.natAbs (Int.cast_injective hrat)
  have hdvd : r.den ∣ d * r.num.natAbs := ⟨a.natAbs, by rw [hnat, mul_comm]⟩
  exact r.reduced.symm.dvd_of_dvd_mul_right hdvd

/-- For every $n \in \mathbb{N}$, the reduced denominator of $G_{n+1} / (n + 1)$ divides
$2^{v_2(n + 1)}$. -/
theorem den_genocchiNumber_div_dvd_two_pow (n : ℕ) :
    (genocchiNumber (n + 1) / (n + 1 : ℚ)).den ∣ 2 ^ (n + 1).factorization 2 := by
  set m : ℕ := ordCompl[2] (n + 1)
  obtain ⟨a, ha⟩ := ordCompl_two_dvd_intGenocchi (n := n + 1) (by omega)
  have hord_mul : 2 ^ (n + 1).factorization 2 * m = n + 1 :=
    Nat.ordProj_mul_ordCompl_eq_self (n + 1) 2
  have hord_pos : 0 < m := Nat.ordCompl_pos 2 (by omega)
  have hord_ne : (m : ℚ) ≠ 0 := by positivity
  have hmul : (((2 ^ (n + 1).factorization 2 : ℕ) : ℚ)) *
      (genocchiNumber (n + 1) / (n + 1 : ℚ)) = (a : ℚ) := by
    have hn1_cast : (n + 1 : ℚ) =
        ((2 ^ (n + 1).factorization 2 : ℕ) : ℚ) * (m : ℚ) := by
      exact_mod_cast hord_mul.symm
    have hG_cast : genocchiNumber (n + 1) = (m : ℚ) * (a : ℚ) := by
      rw [← ratCast_intGenocchi, ha, Int.cast_mul, Int.cast_natCast]
    rw [hn1_cast, hG_cast]
    field_simp
  exact den_dvd_of_natCast_mul_eq_intCast hmul

/-- **Dyadic representation of $G_{n+1} / (n + 1)$**: for every $n \in \mathbb{N}$, there exist
$a \in \mathbb{Z}$ and $e \le v_2(n + 1)$ such that $G_{n+1} / (n + 1) = a / 2^e$. -/
theorem exists_dyadic_genocchiNumber_div (n : ℕ) :
    ∃ (a : ℤ) (e : ℕ),
      e ≤ (n + 1).factorization 2 ∧
        genocchiNumber (n + 1) / (n + 1 : ℚ) = (a : ℚ) / 2 ^ e := by
  set r := genocchiNumber (n + 1) / (n + 1 : ℚ)
  obtain ⟨e, he_le, hden⟩ :=
    (Nat.dvd_prime_pow Nat.prime_two).mp (den_genocchiNumber_div_dvd_two_pow n)
  refine ⟨r.num, e, he_le, ?_⟩
  calc r = (r.num : ℚ) / (r.den : ℚ) := r.num_div_den.symm
    _ = (r.num : ℚ) / 2 ^ e := by rw [hden, Nat.cast_pow, Nat.cast_ofNat]

end OddPartDivisibility

section SharpnessWitnesses

/-- Sharpness of odd-part divisibility at $n = 6$: $|G_6| = 3 = \mathrm{ordCompl}_2(6)$. -/
theorem natAbs_intGenocchi_six_eq_ordCompl_two :
    (intGenocchi 6).natAbs = ordCompl[2] 6 := by
  have hord : ordCompl[2] 6 = 3 := by
    change ordCompl[2] (2 ^ 1 * 3) = 3
    exact Nat.ordCompl_pow_mul_of_not_dvd 1 Nat.prime_two (by decide)
  rw [intGenocchi_six, hord]
  rfl

/-- Concrete evaluation $G_8 / 8 = 17 / 8$ (equivalently $E_7(0) = 17 / 8$). -/
theorem genocchiNumber_eight_div_eight :
    genocchiNumber 8 / (8 : ℚ) = 17 / 8 := by
  rw [← ratCast_intGenocchi 8, intGenocchi_eight]
  norm_num

/-- Sharpness of the dyadic denominator bound at $n = 7$:
$\mathrm{den}(G_8 / 8) = 8 = 2^{v_2(8)}$, attaining the upper bound $e = v_2(n + 1) = 3$. -/
theorem den_genocchiNumber_eight_div_eight :
    (genocchiNumber (7 + 1) / (7 + 1 : ℚ)).den = 2 ^ (7 + 1).factorization 2 := by
  have hfac : (8 : ℕ).factorization 2 = 3 := by
    change (2 ^ 3 : ℕ).factorization 2 = 3
    exact Nat.factorization_pow_self Nat.prime_two
  have hlhs : (genocchiNumber (7 + 1) / (7 + 1 : ℚ)).den = 8 := by
    have h8 : (7 + 1 : ℚ) = (8 : ℚ) := by norm_num
    rw [h8, genocchiNumber_eight_div_eight]
    norm_num
  rw [hlhs]
  change 8 = 2 ^ (8 : ℕ).factorization 2
  rw [hfac]
  rfl

end SharpnessWitnesses

end Bernoulli
