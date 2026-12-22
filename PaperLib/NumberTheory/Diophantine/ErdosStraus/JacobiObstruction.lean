module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Modular Square Congruences and Jacobi Obstructions for Erdős–Straus Moduli

This module establishes elementary modular-square congruences and quadratic-reciprocity
evaluations under standard Lean axioms for moduli of the forms $24$, $4 u - 1$, and
$4 d n - 1$ arising in the modular obstruction theory of the Erdős–Straus conjecture.

1. **Squares modulo $8$, $3$, and $24$**: every odd natural number $n$ satisfies
   $n^2 \equiv 1 \pmod 8$, every natural number $n$ not divisible by $3$ satisfies
   $n^2 \equiv 1 \pmod 3$, and consequently every odd natural number $n$ with $3 \nmid n$
   (in particular every prime $p > 3$) satisfies $n^2 \equiv 1 \pmod{24}$ and $24 \mid n^2 - 1$.
2. **Quadratic nonresidues modulo $4 u - 1$**: for every $u > 0$, the modulus $4 u - 1$ satisfies
   $(4 u - 1) \bmod 4 = 3$, admits at least one prime divisor $q \equiv 3 \pmod 4$, has Jacobi
   symbol $J(-1 \mid 4 u - 1) = -1$, and admits no square root of $-1$ in $\mathrm{ZMod}(4 u - 1)$;
   consequently, no unit in $\mathrm{ZMod}(4 u - 1)$ can be a square simultaneously with its
   negation.
3. **Jacobi and Legendre symbols modulo $4 d n - 1$**: for all positive integers $d, n > 0$,
   quadratic reciprocity and the supplementary laws at $-1$ and $2$ yield
   $J(n \mid 4 d n - 1) = 1$ and $J(-n \mid 4 d n - 1) = -1$. In particular, $-n$ is never a
   square in $\mathrm{ZMod}(4 d n - 1)$ (even when $4 d n - 1$ is composite), while if
   $4 d n - 1$ is prime then $n$ is a quadratic residue in $\mathrm{ZMod}(4 d n - 1)$. The
   composite modulus $15 = 4 \cdot 2 \cdot 2 - 1 = 4 \cdot 4 \cdot 1 - 1$ witnesses that primality
   of $4 d n - 1$ is indispensable for concluding squareness of $n$.

## Main results

- `PaperLib.Nat.sq_mod_eight_of_odd`, `PaperLib.Nat.sq_mod_three_of_not_dvd`: modulo-$8$ and
  modulo-$3$ square identities.
- `PaperLib.Nat.sq_mod_twenty_four_of_odd`, `PaperLib.Nat.sq_modEq_twenty_four_of_odd`,
  `PaperLib.Nat.intCast_sq_modEq_twenty_four_of_odd`,
  `PaperLib.Nat.twenty_four_dvd_sq_sub_one_of_odd`: $n^2 \equiv 1 \pmod{24}$ for odd $n$ with
  $3 \nmid n$.
- `PaperLib.Nat.Prime.sq_mod_twenty_four`, `PaperLib.Nat.Prime.sq_modEq_twenty_four`,
  `PaperLib.Nat.Prime.intCast_sq_modEq_twenty_four`,
  `PaperLib.Nat.Prime.twenty_four_dvd_sq_sub_one`: $p^2 \equiv 1 \pmod{24}$ for primes $p > 3$.
- `PaperLib.Nat.four_mul_sub_one_mod_four`, `PaperLib.Nat.odd_four_mul_sub_one`,
  `PaperLib.Nat.exists_prime_dvd_mod_four_eq_three`,
  `PaperLib.Nat.exists_prime_dvd_four_mul_sub_one_mod_four_eq_three`: arithmetic and prime
  divisors $q \equiv 3 \pmod 4$ of $4 u - 1$.
- `PaperLib.Nat.jacobiSym_neg_one_four_mul_sub_one`,
  `PaperLib.Nat.not_isSquare_neg_one_zmod_four_mul_sub_one`,
  `PaperLib.Nat.not_isSquare_zmod_four_mul_sub_one_of_isUnit_of_neg_isSquare`,
  `PaperLib.Nat.not_isSquare_zmod_four_mul_sub_one_of_neg_isSquare`: $-1$ and negations of coprime
  squares are nonsquares modulo $4 u - 1$.
- `PaperLib.Nat.isCoprime_four_mul_sub_one_right`, `PaperLib.Nat.coprime_four_mul_sub_one_right`:
  coprimality of $n$ and $4 d n - 1$.
- `PaperLib.Nat.jacobiSym_odd_of_dvd_four_mul_sub_one`,
  `PaperLib.Nat.jacobiSym_four_mul_sub_one`, `PaperLib.Nat.jacobiSym_neg_four_mul_sub_one`: Jacobi
  symbol evaluations $J(n \mid 4 d n - 1) = 1$ and $J(-n \mid 4 d n - 1) = -1$.
- `PaperLib.Nat.legendreSym_four_mul_sub_one`, `PaperLib.Nat.legendreSym_neg_four_mul_sub_one`,
  `PaperLib.Nat.isSquare_zmod_four_mul_sub_one_of_prime`,
  `PaperLib.Nat.isSquare_natCast_zmod_four_mul_sub_one_of_prime`,
  `PaperLib.Nat.not_isSquare_neg_zmod_four_mul_sub_one`,
  `PaperLib.Nat.not_isSquare_neg_natCast_zmod_four_mul_sub_one`: Legendre symbol and modular
  squareness consequences modulo $4 d n - 1$.

## References

- K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, Graduate Texts in
  Mathematics, Springer, 1990, DOI `10.1007/978-1-4757-2103-4`.
- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, Oxford University
  Press, 2008, DOI `10.1093/oso/9780199219858.001.0001`.
- R. C. Vaughan, *On a problem of Erdős, Straus and Schinzel*, Mathematika 17 (1970), no. 2,
  193–198, DOI `10.1112/s0025579300002886`.
- C. Elsholtz and T. Tao, *Counting the Number of Solutions to the Erdős–Straus Equation on Unit
  Fractions*, J. Austral. Math. Soc. 94 (2013), no. 1, 50–105, DOI `10.1017/s1446788712000468`.
* Miguel Angel Lopez, *A Complete Congruence System for the Erdos-Straus Conjecture*,
  arXiv:2404.01508 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Nat

open _root_.Nat

section SqModTwentyFour

/-- Every odd natural number $n$ satisfies $n^2 \bmod 8 = 1$. -/
theorem sq_mod_eight_of_odd {n : ℕ} (hodd : Odd n) : n ^ 2 % 8 = 1 := by
  have h2 : n % 2 = 1 := odd_iff.mp hodd
  have h8 : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rw [pow_mod]
  rcases h8 with h | h | h | h <;> rw [h]

/-- Every natural number $n$ not divisible by $3$ satisfies $n^2 \bmod 3 = 1$. -/
theorem sq_mod_three_of_not_dvd {n : ℕ} (h3 : ¬ 3 ∣ n) : n ^ 2 % 3 = 1 := by
  have hm3 : n % 3 = 1 ∨ n % 3 = 2 := by
    have h0 : n % 3 ≠ 0 := fun h ↦ h3 (dvd_of_mod_eq_zero h)
    omega
  rw [pow_mod]
  rcases hm3 with h | h <;> rw [h]

/-- Every odd natural number $n$ not divisible by $3$ satisfies $n^2 \bmod 24 = 1$. -/
theorem sq_mod_twenty_four_of_odd {n : ℕ} (hodd : Odd n) (h3 : ¬ 3 ∣ n) :
    n ^ 2 % 24 = 1 := by
  have h8 : n ^ 2 % 8 = 1 := sq_mod_eight_of_odd hodd
  have hm3 : n ^ 2 % 3 = 1 := sq_mod_three_of_not_dvd h3
  omega

/-- Every odd natural number $n$ not divisible by $3$ satisfies $n^2 \equiv 1 \pmod{24}$. -/
theorem sq_modEq_twenty_four_of_odd {n : ℕ} (hodd : Odd n) (h3 : ¬ 3 ∣ n) :
    n ^ 2 ≡ 1 [MOD 24] := by
  rw [ModEq, sq_mod_twenty_four_of_odd hodd h3]

/-- For every odd natural number $n$ not divisible by $3$, the integer square $(n : \mathbb{Z})^2$
is congruent to $1$ modulo $24$. -/
theorem intCast_sq_modEq_twenty_four_of_odd {n : ℕ} (hodd : Odd n) (h3 : ¬ 3 ∣ n) :
    ((n : ℤ) ^ 2) ≡ 1 [ZMOD 24] := by
  have hnat : ((n ^ 2 : ℕ) : ℤ) ≡ (1 : ℕ) [ZMOD (24 : ℕ)] :=
    Int.natCast_modEq_iff.mpr (sq_modEq_twenty_four_of_odd hodd h3)
  simpa using hnat

/-- For every odd natural number $n$ not divisible by $3$, $24$ divides $n^2 - 1$. -/
theorem twenty_four_dvd_sq_sub_one_of_odd {n : ℕ} (hodd : Odd n) (h3 : ¬ 3 ∣ n) :
    24 ∣ n ^ 2 - 1 := by
  have hn1 : 1 ≤ n ^ 2 := by
    have hpos : 0 < n := hodd.pos
    exact _root_.Nat.one_le_pow 2 n hpos
  exact (modEq_iff_dvd' hn1).mp (sq_modEq_twenty_four_of_odd hodd h3).symm

/-- Every prime $p > 3$ satisfies $p^2 \bmod 24 = 1$. -/
theorem Prime.sq_mod_twenty_four {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    p ^ 2 % 24 = 1 := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have h3 : ¬ 3 ∣ p := fun hdvd ↦ by
    rcases (dvd_prime hp).mp hdvd with h | h <;> omega
  exact sq_mod_twenty_four_of_odd hodd h3

/-- Every prime $p > 3$ satisfies $p^2 \equiv 1 \pmod{24}$. -/
theorem Prime.sq_modEq_twenty_four {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    p ^ 2 ≡ 1 [MOD 24] := by
  rw [ModEq, Prime.sq_mod_twenty_four hp hp3]

/-- For every prime $p > 3$, the integer square $(p : \mathbb{Z})^2$ is congruent to $1$
modulo $24$. -/
theorem Prime.intCast_sq_modEq_twenty_four {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ((p : ℤ) ^ 2) ≡ 1 [ZMOD 24] := by
  have hnat : ((p ^ 2 : ℕ) : ℤ) ≡ (1 : ℕ) [ZMOD (24 : ℕ)] :=
    Int.natCast_modEq_iff.mpr (Prime.sq_modEq_twenty_four hp hp3)
  simpa using hnat

/-- For every prime $p > 3$, $24$ divides $p^2 - 1$. -/
theorem Prime.twenty_four_dvd_sq_sub_one {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    24 ∣ p ^ 2 - 1 :=
  (modEq_iff_dvd' (_root_.Nat.one_le_pow 2 p hp.pos)).mp
    (Prime.sq_modEq_twenty_four hp hp3).symm

end SqModTwentyFour

section FourMulSubOne

/-- For every positive natural number $u > 0$, $(4 u - 1) \bmod 4 = 3$. -/
theorem four_mul_sub_one_mod_four {u : ℕ} (hu : 0 < u) : (4 * u - 1) % 4 = 3 := by
  omega

/-- For every positive natural number $u > 0$, $4 u - 1$ is odd. -/
theorem odd_four_mul_sub_one {u : ℕ} (hu : 0 < u) : Odd (4 * u - 1) :=
  odd_iff.mpr (by omega)

/-- Every natural number $m$ satisfying $m \bmod 4 = 3$ has a prime divisor $q \mid m$ with
$q \bmod 4 = 3$. -/
theorem exists_prime_dvd_mod_four_eq_three {m : ℕ} (hm : m % 4 = 3) :
    ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q % 4 = 3 := by
  have hm1 : m ≠ 1 := by omega
  let q : ℕ := m.minFac
  have hq_prime : q.Prime := minFac_prime hm1
  have hq_dvd : q ∣ m := minFac_dvd m
  obtain ⟨k, hmk⟩ := hq_dvd
  have hq_odd : q % 2 = 1 := by
    by_contra hq2
    have h2 : q % 2 = 0 := by omega
    have hd2 : 2 ∣ m := (dvd_of_mod_eq_zero h2).trans ⟨k, hmk⟩
    omega
  rcases odd_mod_four_iff.mp hq_odd with hq1 | hq3
  · have hk_lt : k < m := by
      have hm_pos : 0 < m := by omega
      have hq_gt : 1 < q := hq_prime.one_lt
      nlinarith
    have hk3 : k % 4 = 3 := by
      have hmul : (q * k) % 4 = 3 := hmk ▸ hm
      rw [mul_mod, hq1, one_mul, mod_mod] at hmul
      exact hmul
    obtain ⟨r, hr_prime, hr_dvd, hr3⟩ := exists_prime_dvd_mod_four_eq_three hk3
    exact ⟨r, hr_prime, hr_dvd.trans ⟨q, by rw [hmk, mul_comm]⟩, hr3⟩
  · exact ⟨q, hq_prime, ⟨k, hmk⟩, hq3⟩
termination_by m

/-- For every positive natural number $u > 0$, the modulus $4 u - 1$ admits a prime divisor
$q \mid 4 u - 1$ satisfying $q \bmod 4 = 3$. -/
theorem exists_prime_dvd_four_mul_sub_one_mod_four_eq_three {u : ℕ} (hu : 0 < u) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 4 * u - 1 ∧ q % 4 = 3 :=
  exists_prime_dvd_mod_four_eq_three (four_mul_sub_one_mod_four hu)

/-- For every positive natural number $u > 0$, the Jacobi symbol $J(-1 \mid 4 u - 1)$ equals
$-1$. -/
theorem jacobiSym_neg_one_four_mul_sub_one {u : ℕ} (hu : 0 < u) :
    jacobiSym (-1) (4 * u - 1) = -1 := by
  rw [jacobiSym.at_neg_one (odd_four_mul_sub_one hu),
    ZMod.χ₄_nat_three_mod_four (four_mul_sub_one_mod_four hu)]

/-- For every positive natural number $u > 0$, $-1$ is not a square in $\mathrm{ZMod}(4 u - 1)$. -/
theorem not_isSquare_neg_one_zmod_four_mul_sub_one {u : ℕ} (hu : 0 < u) :
    ¬ IsSquare (-1 : ZMod (4 * u - 1)) := by
  obtain ⟨q, hq_prime, hq_dvd, hq3⟩ := exists_prime_dvd_four_mul_sub_one_mod_four_eq_three hu
  have hfact : Fact q.Prime := ⟨hq_prime⟩
  intro hsq
  have hsq_q : IsSquare (-1 : ZMod q) := by
    simpa only [map_neg, map_one] using hsq.map (ZMod.castHom hq_dvd (ZMod q))
  exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq_q) hq3

/-- In $\mathrm{ZMod}(4 u - 1)$ with $u > 0$, if $z$ is a unit whose negation $-z$ is a square,
then $z$ itself is not a square. -/
theorem not_isSquare_zmod_four_mul_sub_one_of_isUnit_of_neg_isSquare {u : ℕ} (hu : 0 < u)
    {z : ZMod (4 * u - 1)} (hz : IsUnit z) (hsq : IsSquare (-z)) :
    ¬ IsSquare z := by
  rintro ⟨r, rfl⟩
  obtain ⟨s, hs⟩ := hsq
  obtain ⟨v, hv⟩ := hz
  have hinv : (↑v⁻¹ : ZMod (4 * u - 1)) * (r * r) = 1 := by
    rw [← hv, Units.inv_mul]
  refine not_isSquare_neg_one_zmod_four_mul_sub_one hu ⟨s * ↑v⁻¹ * r, ?_⟩
  calc (-1 : ZMod (4 * u - 1))
      = -(((↑v⁻¹ : ZMod (4 * u - 1)) * (r * r)) ^ 2) := by rw [hinv, one_pow]
    _ = (↑v⁻¹ : ZMod (4 * u - 1)) ^ 2 * (-(r * r)) * (r * r) := by ring
    _ = (↑v⁻¹ : ZMod (4 * u - 1)) ^ 2 * (s * s) * (r * r) := by rw [hs]
    _ = (s * ↑v⁻¹ * r) * (s * ↑v⁻¹ * r) := by ring

/-- For $u > 0$ and any integer $a$ coprime to $4 u - 1$, if $-a$ reduces to a square in
$\mathrm{ZMod}(4 u - 1)$, then $a$ does not reduce to a square in $\mathrm{ZMod}(4 u - 1)$. -/
theorem not_isSquare_zmod_four_mul_sub_one_of_neg_isSquare {u : ℕ} (hu : 0 < u) {a : ℤ}
    (hcop : IsCoprime a ((4 * u - 1 : ℕ) : ℤ))
    (hsq : IsSquare ((-a : ℤ) : ZMod (4 * u - 1))) :
    ¬ IsSquare ((a : ℤ) : ZMod (4 * u - 1)) := by
  obtain ⟨x, y, hxy⟩ := hcop
  have hunit : IsUnit ((a : ℤ) : ZMod (4 * u - 1)) := by
    refine IsUnit.of_mul_eq_one_right (x : ZMod (4 * u - 1)) ?_
    have hcast := congr_arg (Int.cast : ℤ → ZMod (4 * u - 1)) hxy
    push_cast at hcast
    rw [ZMod.natCast_self, mul_zero, add_zero] at hcast
    exact hcast
  have hsq' : IsSquare (-((a : ℤ) : ZMod (4 * u - 1))) := by
    simpa only [Int.cast_neg] using hsq
  exact not_isSquare_zmod_four_mul_sub_one_of_isUnit_of_neg_isSquare hu hunit hsq'

end FourMulSubOne

section JacobiFourMulSubOne

/-- For all positive natural numbers $d, n > 0$, the integers $n$ and $4 d n - 1$ are coprime. -/
theorem isCoprime_four_mul_sub_one_right {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    IsCoprime (n : ℤ) ((4 * d * n - 1 : ℕ) : ℤ) := by
  have h1 : 1 ≤ 4 * d * n := _root_.Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine ⟨4 * (d : ℤ), -1, ?_⟩
  rw [Int.ofNat_sub h1]
  push_cast
  ring

/-- For all positive natural numbers $d, n > 0$, $n$ and $4 d n - 1$ are coprime. -/
theorem coprime_four_mul_sub_one_right {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    n.Coprime (4 * d * n - 1) :=
  Int.isCoprime_iff_gcd_eq_one.mp (isCoprime_four_mul_sub_one_right hd hn)

/-- If $M \bmod 4 = 3$, $m$ is odd, and $m \mid M + 1$ in $\mathbb{Z}$, then the Jacobi symbol
$J(m \mid M)$ equals $1$. -/
theorem jacobiSym_odd_of_dvd_four_mul_sub_one {M m : ℕ} (hM : M % 4 = 3) (hm : Odd m)
    (hdvd : (m : ℤ) ∣ (M : ℤ) + 1) : jacobiSym (m : ℤ) M = 1 := by
  have hM_odd : Odd M := odd_iff.mpr (by omega)
  have hmod : (M : ℤ) % (m : ℤ) = (-1 : ℤ) % (m : ℤ) := by
    refine (Int.modEq_iff_dvd.mpr ?_).eq
    obtain ⟨k, hk⟩ := hdvd
    exact ⟨-k, by linarith⟩
  have hJM : jacobiSym (M : ℤ) m = ZMod.χ₄ m := by
    rw [jacobiSym.mod_left' hmod, jacobiSym.at_neg_one hm]
  rcases odd_mod_four_iff.mp (odd_iff.mp hm) with hm1 | hm3
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four hm1 hM_odd, hJM,
      ZMod.χ₄_nat_one_mod_four hm1]
  · rw [jacobiSym.quadratic_reciprocity_three_mod_four hm3 hM, hJM,
      ZMod.χ₄_nat_three_mod_four hm3, neg_neg]

/-- For all positive natural numbers $d, n > 0$, the Jacobi symbol $J(n \mid 4 d n - 1)$ equals
$1$. -/
theorem jacobiSym_four_mul_sub_one {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    jacobiSym (n : ℤ) (4 * d * n - 1) = 1 := by
  obtain ⟨k, m, hm_odd, rfl⟩ := exists_eq_two_pow_mul_odd hn.ne'
  have hdn : 0 < d * (2 ^ k * m) := _root_.Nat.mul_pos hd hn
  have hM4 : (4 * d * (2 ^ k * m) - 1) % 4 = 3 := by
    have heq : 4 * d * (2 ^ k * m) = 4 * (d * (2 ^ k * m)) := by ring
    rw [heq]
    exact four_mul_sub_one_mod_four hdn
  have hdvd : (m : ℤ) ∣ ((4 * d * (2 ^ k * m) - 1 : ℕ) : ℤ) + 1 := by
    have h1 : 1 ≤ 4 * d * (2 ^ k * m) := by omega
    refine ⟨4 * (d : ℤ) * 2 ^ k, ?_⟩
    rw [Int.ofNat_sub h1]
    push_cast
    ring
  have hJm : jacobiSym (m : ℤ) (4 * d * (2 ^ k * m) - 1) = 1 :=
    jacobiSym_odd_of_dvd_four_mul_sub_one hM4 hm_odd hdvd
  push_cast
  rw [jacobiSym.mul_left, jacobiSym.pow_left, hJm, mul_one]
  rcases k with _ | k
  · exact pow_zero _
  · have hM_odd : Odd (4 * d * (2 ^ (k + 1) * m) - 1) := odd_iff.mpr (by omega)
    have hM8 : (4 * d * (2 ^ (k + 1) * m) - 1) % 8 = 7 := by
      have hm_pos : 0 < m := hm_odd.pos
      have hk_pos : 0 < 2 ^ k := _root_.Nat.pos_of_ne_zero (by positivity)
      have hmul8 : 4 * d * (2 ^ (k + 1) * m) = 8 * (d * 2 ^ k * m) := by
        rw [pow_succ']
        ring
      have hdm : 0 < d * 2 ^ k * m := _root_.Nat.mul_pos (_root_.Nat.mul_pos hd hk_pos) hm_pos
      rw [hmul8]
      omega
    have hJ2 : jacobiSym 2 (4 * d * (2 ^ (k + 1) * m) - 1) = 1 := by
      rw [jacobiSym.at_two hM_odd, ZMod.χ₈_nat_eq_if_mod_eight]
      have hM2 : (4 * d * (2 ^ (k + 1) * m) - 1) % 2 = 1 := by omega
      simp [hM2, hM8]
    rw [hJ2, one_pow]

/-- For all positive natural numbers $d, n > 0$, the Jacobi symbol $J(-n \mid 4 d n - 1)$ equals
$-1$. -/
theorem jacobiSym_neg_four_mul_sub_one {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    jacobiSym (-(n : ℤ)) (4 * d * n - 1) = -1 := by
  have heq : 4 * d * n = 4 * (d * n) := by ring
  rw [neg_eq_neg_one_mul, jacobiSym.mul_left, jacobiSym_four_mul_sub_one hd hn, mul_one, heq,
    jacobiSym_neg_one_four_mul_sub_one (_root_.Nat.mul_pos hd hn)]

/-- When $4 d n - 1$ is prime ($d, n > 0$), the Legendre symbol $\left(\frac{n}{4 d n - 1}\right)$
equals $1$. -/
theorem legendreSym_four_mul_sub_one {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    [Fact (4 * d * n - 1).Prime] :
    legendreSym (4 * d * n - 1) (n : ℤ) = 1 := by
  rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym_four_mul_sub_one hd hn]

/-- When $4 d n - 1$ is prime ($d, n > 0$), the Legendre symbol
$\left(\frac{-n}{4 d n - 1}\right)$ equals $-1$. -/
theorem legendreSym_neg_four_mul_sub_one {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    [Fact (4 * d * n - 1).Prime] :
    legendreSym (4 * d * n - 1) (-(n : ℤ)) = -1 := by
  rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym_neg_four_mul_sub_one hd hn]

/-- If $d, n > 0$ and $4 d n - 1$ is prime, then $(n : \mathbb{Z})$ reduces to a square in
$\mathrm{ZMod}(4 d n - 1)$. -/
theorem isSquare_zmod_four_mul_sub_one_of_prime {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hp : (4 * d * n - 1).Prime) :
    IsSquare ((n : ℤ) : ZMod (4 * d * n - 1)) := by
  have hfact : Fact (4 * d * n - 1).Prime := ⟨hp⟩
  exact ZMod.isSquare_of_jacobiSym_eq_one (jacobiSym_four_mul_sub_one hd hn)

/-- If $d, n > 0$ and $4 d n - 1$ is prime, then $(n : \mathrm{ZMod}(4 d n - 1))$ is a square. -/
theorem isSquare_natCast_zmod_four_mul_sub_one_of_prime {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hp : (4 * d * n - 1).Prime) :
    IsSquare (n : ZMod (4 * d * n - 1)) := by
  simpa only [Int.cast_natCast] using isSquare_zmod_four_mul_sub_one_of_prime hd hn hp

/-- For all positive natural numbers $d, n > 0$ (without assuming $4 d n - 1$ is prime),
$-(n : \mathbb{Z})$ does not reduce to a square in $\mathrm{ZMod}(4 d n - 1)$. -/
theorem not_isSquare_neg_zmod_four_mul_sub_one {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    ¬ IsSquare ((-(n : ℤ) : ℤ) : ZMod (4 * d * n - 1)) :=
  ZMod.nonsquare_of_jacobiSym_eq_neg_one (jacobiSym_neg_four_mul_sub_one hd hn)

/-- For all positive natural numbers $d, n > 0$ (without assuming $4 d n - 1$ is prime),
$-(n : \mathrm{ZMod}(4 d n - 1))$ is not a square. -/
theorem not_isSquare_neg_natCast_zmod_four_mul_sub_one {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    ¬ IsSquare (-(n : ZMod (4 * d * n - 1))) := by
  simpa only [Int.cast_neg, Int.cast_natCast] using not_isSquare_neg_zmod_four_mul_sub_one hd hn

/- Composite sharpness witness at modulus $15 = 4 \cdot 2 \cdot 2 - 1 = 4 \cdot 4 \cdot 1 - 1$:
$15$ is composite, $2$ is not a square in $\mathrm{ZMod}\,15$ despite $J(2 \mid 15) = 1$ (showing
that primality cannot be omitted in `isSquare_zmod_four_mul_sub_one_of_prime`), whereas $1$ is a
square in $\mathrm{ZMod}\,15$. -/
example : ¬ (15 : ℕ).Prime ∧ ¬ IsSquare (2 : ZMod 15) ∧ IsSquare (1 : ZMod 15) :=
  ⟨by decide, by decide, IsSquare.one⟩

end JacobiFourMulSubOne

end PaperLib.Nat
