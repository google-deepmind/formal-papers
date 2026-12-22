module

public import PaperLib.NumberTheory.Zsqrtd.GaussianCounting
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar

import PaperLib.NumberTheory.Zsqrtd.GaussianValuation
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.PadicValNat
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet

/-!
# Jacobi's Two-Square Representation Formula and Divisor-Count Parity

Exact lattice-point counts on `GaussianInt.normShellFinset` (`r₂(n) = #{z ∈ ℤ[i] | Nm(z) = n}`)
and parity applications to sums of two and three squares, proved under standard Lean axioms:

1. **The modulo-$4$ quadratic character (`GaussianInt.chiFour`)**: non-principal Dirichlet
   character modulo $4$, factored onto Mathlib's canonical `ZMod.χ₄ : MulChar (ZMod 4) ℤ`
   (`GaussianInt.chiFour_eq_χ₄`), with full congruence, parity, and multiplicativity API.
2. **Twisted divisor sum (`GaussianInt.chiFourDivisorSum`)**: $D_{\chi_4}(n) = \sum_{d \mid n}
   \chi_4(d)$ via `ZMod.χ₄` (`GaussianInt.chiFourDivisorSum_eq_sum_χ₄`), dyadic invariance
   $D_{\chi_4}(2n) = D_{\chi_4}(n)$, coprime multiplicativity, prime-power evaluations, vanishing
   when a prime $q \equiv 3 \pmod 4$ appears to an odd exponent, and product formula
   $\prod_{p \equiv 1 \pmod 4} (v_p(n) + 1)$.
3. **Jacobi's two-square formula**: dyadic shell invariance
   `GaussianInt.card_normShellFinset_two_mul`, odd-shell count via `Associates GaussianInt`, the
   exact formula `GaussianInt.card_normShellFinset_eq_four_mul` ($r_2(n) = 4\,D_{\chi_4}(n)$ for
   all $n \ne 0$), and concrete shell evaluations at $n \in \{1, 2, 5, 10, 15, 25\}$.
4. **Divisor-count parity applications**: `Nat.odd_sigma_zero_iff` ($\tau(n)$ is odd iff $n$ is a
   square), `Nat.half_sigma_zero_modEq_two_of_mod_four_eq_one`, and
   `Nat.four_dvd_sum_sigma_zero_sub_sq_of_mod_four_eq_two` ($4 \mid \sum_{1 \le k, k^2 < N}
   \tau(N - k^2)$ when $N \equiv 2 \pmod 4$ is not a sum of two squares).

## Main declarations

- `GaussianInt.chiFour`, `GaussianInt.chiFour_eq_χ₄`, `GaussianInt.chiFour_def`,
  `GaussianInt.chiFour_zero`, `GaussianInt.chiFour_one`, `GaussianInt.chiFour_two`,
  `GaussianInt.chiFour_three`, `GaussianInt.chiFour_even`, `GaussianInt.chiFour_mod_four`,
  `GaussianInt.chiFour_mul`, `GaussianInt.chiFour_pow`.
- `GaussianInt.chiFourDivisorSum`, `GaussianInt.chiFourDivisorSum_def`,
  `GaussianInt.chiFourDivisorSum_eq_sum_χ₄`, `GaussianInt.chiFourDivisorSum_zero`,
  `GaussianInt.chiFourDivisorSum_one`, `GaussianInt.chiFourDivisorSum_two_mul`,
  `GaussianInt.chiFourDivisorSum_mul_of_coprime`, `GaussianInt.chiFourDivisorSum_prime_pow_two`,
  `GaussianInt.chiFourDivisorSum_prime_pow_mod_four_eq_one`,
  `GaussianInt.chiFourDivisorSum_prime_pow_mod_four_eq_three`,
  `GaussianInt.chiFourDivisorSum_eq_zero_of_odd_factorization`,
  `GaussianInt.chiFourDivisorSum_eq_prod_of_even_factorization`,
  `GaussianInt.chiFourDivisorSum_nonneg`.
- `GaussianInt.card_normShellFinset_two_mul`, `GaussianInt.card_normShellFinset_odd`,
  `GaussianInt.card_normShellFinset_eq_four_mul`, `GaussianInt.card_normShellFinset_one`,
  `GaussianInt.card_normShellFinset_two`, `GaussianInt.card_normShellFinset_five`,
  `GaussianInt.card_normShellFinset_ten`, `GaussianInt.card_normShellFinset_fifteen`,
  `GaussianInt.card_normShellFinset_twentyFive`.
- `Nat.odd_sigma_zero_iff`, `Nat.half_sigma_zero_modEq_two_of_mod_four_eq_one`,
  `Nat.four_dvd_sum_sigma_zero_sub_sq_of_mod_four_eq_two`.

## References

- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed.,
  Oxford University Press, 2008. DOI: `10.1093/oso/9780199219858.001.0001`.
- K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed.,
  Springer GTM 84, 1990. DOI: `10.1007/978-1-4757-2103-4`.
- D. A. Cox, *Primes of the Form $x^2 + ny^2$*, 2nd ed., Wiley, 2013.
  DOI: `10.1002/9781118400722`.
- H. Davenport, *Multiplicative Number Theory*, 2nd ed., Springer GTM 74, 1980.
  DOI: `10.1007/978-1-4757-5927-3`.
* Sittinon Jirattikansakul, Teeradej Kittipassorn, Kraiwich Kongsiri, Nitipon Moonwichit, Kirati
  Sriamorn, *Congruences via Partitions with Exactly Two Part Sizes*, arXiv:2604.25394 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace GaussianInt

open Zsqrtd

/-! ### The modulo-4 character `chiFour` -/

/-- The non-principal Dirichlet character modulo $4$, evaluated on $d \in \mathbb{N}$ via
Mathlib's `ZMod.χ₄`: $\chi_4(d) = 1$ for $d \equiv 1 \pmod 4$, $-1$ for $d \equiv 3 \pmod 4$,
and $0$ for even $d$. -/
@[expose] def chiFour (d : ℕ) : ℤ :=
  ZMod.χ₄ d

/-- Identification of `GaussianInt.chiFour` with Mathlib's `ZMod.χ₄`. -/
theorem chiFour_eq_χ₄ (d : ℕ) : chiFour d = ZMod.χ₄ d := rfl

/-- Explicit residue formula for `GaussianInt.chiFour`. -/
theorem chiFour_def (d : ℕ) :
    chiFour d = if d % 4 = 1 then 1 else if d % 4 = 3 then -1 else 0 := by
  rw [chiFour, ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> first | rfl | omega

/-- $\chi_4(0) = 0$. -/
@[simp, grind =] theorem chiFour_zero : chiFour 0 = 0 := by
  rw [chiFour, ZMod.χ₄_nat_eq_if_mod_four]; rfl

/-- $\chi_4(1) = 1$. -/
@[simp, grind =] theorem chiFour_one : chiFour 1 = 1 := by
  simp only [chiFour, Nat.cast_one, map_one]

/-- $\chi_4(2) = 0$. -/
@[simp, grind =] theorem chiFour_two : chiFour 2 = 0 := by
  rw [chiFour, ZMod.χ₄_nat_eq_if_mod_four]; rfl

/-- $\chi_4(3) = -1$. -/
@[simp, grind =] theorem chiFour_three : chiFour 3 = -1 :=
  ZMod.χ₄_nat_three_mod_four rfl

/-- $\chi_4(d) = 0$ whenever $d$ is even. -/
theorem chiFour_even {d : ℕ} (hd : Even d) : chiFour d = 0 := by
  rw [chiFour, ZMod.χ₄_nat_eq_if_mod_four, Nat.even_iff.mp hd]; rfl

/-- $\chi_4$ depends only on the residue modulo $4$. -/
@[simp, grind =] theorem chiFour_mod_four (d : ℕ) : chiFour (d % 4) = chiFour d :=
  (ZMod.χ₄_nat_mod_four d).symm

/-- Complete multiplicativity of $\chi_4$: $\chi_4(a b) = \chi_4(a)\,\chi_4(b)$. -/
@[simp, grind =] theorem chiFour_mul (a b : ℕ) :
    chiFour (a * b) = chiFour a * chiFour b := by
  simp only [chiFour, Nat.cast_mul, map_mul]

/-- Powers under $\chi_4$: $\chi_4(a^k) = \chi_4(a)^k$. -/
@[simp, grind =] theorem chiFour_pow (a k : ℕ) : chiFour (a ^ k) = chiFour a ^ k := by
  simp only [chiFour, Nat.cast_pow, map_pow]

/-! ### The divisor sum `chiFourDivisorSum` -/

/-- The twisted divisor sum $D_{\chi_4}(n) = \sum_{d \mid n} \chi_4(d)$ (with $D_{\chi_4}(0) = 0$).
-/
@[expose] def chiFourDivisorSum (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, ZMod.χ₄ d

/-- Definitional formula for `GaussianInt.chiFourDivisorSum`. -/
theorem chiFourDivisorSum_def (n : ℕ) :
    chiFourDivisorSum n = ∑ d ∈ n.divisors, chiFour d := rfl

/-- Formula expressing `GaussianInt.chiFourDivisorSum` directly via Mathlib's `ZMod.χ₄`. -/
theorem chiFourDivisorSum_eq_sum_χ₄ (n : ℕ) :
    chiFourDivisorSum n = ∑ d ∈ n.divisors, ZMod.χ₄ d := rfl

/-- By convention, `chiFourDivisorSum 0 = 0`. -/
@[simp, grind =] theorem chiFourDivisorSum_zero : chiFourDivisorSum 0 = 0 := by
  simp [chiFourDivisorSum]

/-- `chiFourDivisorSum 1 = 1`. -/
@[simp, grind =] theorem chiFourDivisorSum_one : chiFourDivisorSum 1 = 1 := by
  simp [chiFourDivisorSum]

/-- Multiplying by $2$ leaves `chiFourDivisorSum` unchanged because even divisors contribute $0$.
-/
@[simp, grind =] theorem chiFourDivisorSum_two_mul (n : ℕ) :
    chiFourDivisorSum (2 * n) = chiFourDivisorSum n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [chiFourDivisorSum, chiFourDivisorSum]
    refine (Finset.sum_subset (Nat.divisors_subset_of_dvd (by omega) (dvd_mul_left n 2))
      fun d hd hdn ↦ ?_).symm
    have hdvd2n : d ∣ 2 * n := (Nat.mem_divisors.mp hd).1
    have hndvd : ¬ (d ∣ n) := fun h ↦ hdn (Nat.mem_divisors.mpr ⟨h, hn⟩)
    have heven : Even d := (Nat.even_or_odd d).resolve_right fun hodd ↦
      hndvd ((Nat.coprime_two_right.mpr hodd).dvd_of_dvd_mul_left hdvd2n)
    rw [ZMod.χ₄_nat_eq_if_mod_four, Nat.even_iff.mp heven]; rfl

/-- Multiplicativity of `chiFourDivisorSum` on coprime arguments. -/
theorem chiFourDivisorSum_mul_of_coprime {m n : ℕ} (h : m.Coprime n) :
    chiFourDivisorSum (m * n) = chiFourDivisorSum m * chiFourDivisorSum n := by
  rw [chiFourDivisorSum, chiFourDivisorSum, chiFourDivisorSum,
    Nat.Coprime.divisors_mul h, Finset.sum_map]
  trans ∑ p ∈ m.divisors ×ˢ n.divisors, ZMod.χ₄ (p.1 * p.2 : ℕ)
  · exact Finset.sum_attach (m.divisors ×ˢ n.divisors) (fun p ↦ ZMod.χ₄ (p.1 * p.2 : ℕ))
  · rw [Finset.sum_product, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      simp only [Nat.cast_mul, map_mul]

private lemma chiFourDivisorSum_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    chiFourDivisorSum n = ∏ p ∈ n.primeFactors, chiFourDivisorSum (p ^ n.factorization p) := by
  have hmult := Nat.multiplicative_factorization chiFourDivisorSum
    (fun _ _ h ↦ chiFourDivisorSum_mul_of_coprime h) chiFourDivisorSum_one hn
  rw [hmult, Finsupp.prod]
  exact Finset.prod_congr n.support_factorization fun _ _ ↦ rfl

/-- `chiFourDivisorSum (2 ^ k) = 1` for every $k \in \mathbb{N}$. -/
@[simp, grind =] theorem chiFourDivisorSum_prime_pow_two (k : ℕ) :
    chiFourDivisorSum (2 ^ k) = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', chiFourDivisorSum_two_mul, ih]

/-- For a prime $p \equiv 1 \pmod 4$, `chiFourDivisorSum (p ^ k) = k + 1`. -/
theorem chiFourDivisorSum_prime_pow_mod_four_eq_one {p k : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 1) : chiFourDivisorSum (p ^ k) = (k : ℤ) + 1 := by
  rw [chiFourDivisorSum, Nat.sum_divisors_prime_pow hp]
  simp [Nat.cast_pow, map_pow, ZMod.χ₄_nat_one_mod_four hp4]

/-- For a prime $p \equiv 3 \pmod 4$, `chiFourDivisorSum (p ^ k)` equals $1$ when $k$ is even and
$0$ when $k$ is odd. -/
theorem chiFourDivisorSum_prime_pow_mod_four_eq_three {p k : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 3) : chiFourDivisorSum (p ^ k) = if Even k then 1 else 0 := by
  rw [chiFourDivisorSum, Nat.sum_divisors_prime_pow hp]
  simp_rw [Nat.cast_pow, map_pow, ZMod.χ₄_nat_three_mod_four hp4]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simp only [hk, hk1, ↓reduceIte]
      rw [pow_succ, hk.neg_one_pow]; ring
    · have hk1 : Even (k + 1) := by simpa [Nat.even_add_one] using hk
      have hodd : Odd k := Nat.not_even_iff_odd.mp hk
      simp only [hk, hk1, ↓reduceIte]
      rw [pow_succ, hodd.neg_one_pow]; ring

/-- If some prime $q \equiv 3 \pmod 4$ has an odd exponent in the factorization of $n$, then
`chiFourDivisorSum n = 0`. -/
theorem chiFourDivisorSum_eq_zero_of_odd_factorization {n q : ℕ} (hq : q.Prime)
    (hq4 : q % 4 = 3) (hodd : Odd (n.factorization q)) : chiFourDivisorSum n = 0 := by
  have hn : n ≠ 0 := by rintro rfl; simp at hodd
  have hqmem : q ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    intro h0; simp [h0] at hodd
  rw [chiFourDivisorSum_eq_prod_primeFactors hn]
  refine Finset.prod_eq_zero hqmem ?_
  have hne : ¬ Even (n.factorization q) := Nat.not_even_iff_odd.mpr hodd
  simp only [chiFourDivisorSum_prime_pow_mod_four_eq_three hq hq4, hne, ↓reduceIte]

/-- If every prime factor $q \equiv 3 \pmod 4$ of $n \ne 0$ appears to an even exponent, then
`chiFourDivisorSum n = ∏ p ∈ n.primeFactors with p % 4 = 1, ((n.factorization p : ℤ) + 1)`. -/
theorem chiFourDivisorSum_eq_prod_of_even_factorization {n : ℕ} (hn : n ≠ 0)
    (heven : ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (n.factorization q)) :
    chiFourDivisorSum n =
      ∏ p ∈ n.primeFactors with p % 4 = 1, ((n.factorization p : ℤ) + 1) := by
  rw [chiFourDivisorSum_eq_prod_primeFactors hn, Finset.prod_filter]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  by_cases hp1 : p % 4 = 1
  · simp only [hp1, ↓reduceIte, chiFourDivisorSum_prime_pow_mod_four_eq_one hp_prime hp1]
  · simp only [hp1, ↓reduceIte]
    rcases hp_prime.eq_two_or_odd with rfl | hodd
    · exact chiFourDivisorSum_prime_pow_two _
    · have hp3 : p % 4 = 3 := by omega
      simp only [chiFourDivisorSum_prime_pow_mod_four_eq_three hp_prime hp3,
        heven p hp hp3, ↓reduceIte]

/-- `chiFourDivisorSum n` is nonnegative for every $n \in \mathbb{N}$. -/
theorem chiFourDivisorSum_nonneg (n : ℕ) : 0 ≤ chiFourDivisorSum n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · by_cases heven : ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (n.factorization q)
    · rw [chiFourDivisorSum_eq_prod_of_even_factorization hn heven]
      exact Finset.prod_nonneg fun p _ ↦ by positivity
    · push Not at heven
      obtain ⟨q, hq, hq4, hodd⟩ := heven
      rw [chiFourDivisorSum_eq_zero_of_odd_factorization (Nat.prime_of_mem_primeFactors hq) hq4
        hodd]

/-! ### Exact count of `GaussianInt.normShellFinset` -/

private lemma even_re_add_im_of_even_norm {w : GaussianInt} {k : ℕ}
    (hw : w.re * w.re - (-1) * w.im * w.im = (2 * k : ℤ)) :
    2 ∣ w.re + w.im ∧ 2 ∣ w.im - w.re := by
  rcases Int.even_or_odd w.re with ⟨r, hr⟩ | ⟨r, hr⟩ <;>
    rcases Int.even_or_odd w.im with ⟨s, hs⟩ | ⟨s, hs⟩ <;> rw [hr, hs] at hw ⊢
  · exact ⟨⟨r + s, by ring⟩, ⟨s - r, by ring⟩⟩
  · exfalso
    have h2 : ((r + r) * (r + r) - (-1) * (2 * s + 1) * (2 * s + 1)) % 2 = 1 := by ring_nf; omega
    omega
  · exfalso
    have h2 : ((2 * r + 1) * (2 * r + 1) - (-1) * (s + s) * (s + s)) % 2 = 1 := by ring_nf; omega
    omega
  · exact ⟨⟨r + s + 1, by ring⟩, ⟨s - r, by ring⟩⟩

/-- Multiplying by $1 + i$ gives a bijection from `normShellFinset k` onto
`normShellFinset (2 * k)`. -/
theorem card_normShellFinset_two_mul (k : ℕ) :
    (normShellFinset (2 * k)).card = (normShellFinset k).card := by
  symm
  refine Finset.card_nbij' (fun z : GaussianInt ↦ ⟨1, 1⟩ * z)
    (fun w : GaussianInt ↦ ⟨(w.re + w.im) / 2, (w.im - w.re) / 2⟩) ?_ ?_ ?_ ?_
  · intro z hz
    rw [Finset.mem_coe, mem_normShellFinset] at hz ⊢
    rw [Zsqrtd.norm_mul, hz]
    simp [Zsqrtd.norm]
  · intro w hw
    rw [Finset.mem_coe, mem_normShellFinset, Zsqrtd.norm] at hw ⊢
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := even_re_add_im_of_even_norm (by exact_mod_cast hw)
    have hre_eq : w.re = a - b := by omega
    have him_eq : w.im = a + b := by omega
    rw [hre_eq, him_eq] at hw
    push_cast at hw
    have hre : (w.re + w.im) / 2 = a := by omega
    have him : (w.im - w.re) / 2 = b := by omega
    dsimp only; rw [hre, him]
    linarith [show (a - b) * (a - b) - -1 * (a + b) * (a + b) = 2 * (a * a - -1 * b * b) by ring]
  · intro z _; ext <;> simp <;> omega
  · intro w hw
    rw [Finset.mem_coe, mem_normShellFinset, Zsqrtd.norm] at hw
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := even_re_add_im_of_even_norm (by exact_mod_cast hw)
    ext <;> simp <;> omega

private lemma natAbs_sq_sum_of_norm_eq {z : GaussianInt} {m : ℕ} (hz : z.norm = (m : ℤ)) :
    z.re.natAbs ^ 2 + z.im.natAbs ^ 2 = m := by
  have hnat := GaussianInt.natAbs_norm_eq z
  rw [← sq, ← sq] at hnat
  have hzn : z.norm.natAbs = m := Int.ofNat.inj ((Int.natAbs_of_nonneg z.norm_nonneg).trans hz)
  omega

section OddShellHelpers

open UniqueFactorizationMonoid

private noncomputable def assocNormHom : Associates GaussianInt →* ℕ where
  toFun := Quotient.lift (fun x : GaussianInt ↦ x.norm.natAbs)
    (fun _ _ h ↦ congrArg Int.natAbs (Zsqrtd.norm_eq_of_associated (by decide) h))
  map_one' := by rw [Associates.one_eq_mk_one]; rfl
  map_mul' a b := by
    obtain ⟨x, rfl⟩ := Associates.exists_rep a
    obtain ⟨y, rfl⟩ := Associates.exists_rep b
    change (x * y).norm.natAbs = x.norm.natAbs * y.norm.natAbs
    rw [Zsqrtd.norm_mul, Int.natAbs_mul]

private lemma assocNormHom_mk (x : GaussianInt) :
    assocNormHom (Associates.mk x) = x.norm.natAbs := rfl

private lemma assocNormHom_natCast (m : ℕ) :
    assocNormHom (Associates.mk (m : GaussianInt)) = m ^ 2 := by
  rw [assocNormHom_mk, Zsqrtd.norm_natCast, Int.natAbs_mul, ← sq, Int.natAbs_natCast]

private lemma mk_finset_prod {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) :
    Associates.mk (∏ i ∈ s, f i) = ∏ i ∈ s, Associates.mk (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Associates.mk_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ← Associates.mk_mul_mk, ih]

private lemma norm_finset_prod {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) :
    (∏ i ∈ s, f i).norm = ∏ i ∈ s, (f i).norm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Zsqrtd.norm]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Zsqrtd.norm_mul, ih]

private lemma norm_pow_eq (x : GaussianInt) (k : ℕ) : (x ^ k).norm = x.norm ^ k := by
  induction k with
  | zero => simp [Zsqrtd.norm]
  | succ k ih => rw [pow_succ, pow_succ, Zsqrtd.norm_mul, ih]

private lemma card_normShellFinset_eq_four_mul_card_image [DecidableEq (Associates GaussianInt)]
    {n : ℕ} (hn : n ≠ 0) :
    (normShellFinset n).card = 4 * ((normShellFinset n).image Associates.mk).card := by
  rw [Finset.card_eq_sum_card_fiberwise (s := normShellFinset n)
    (t := (normShellFinset n).image Associates.mk) (f := Associates.mk)
    (fun _ hx ↦ Finset.mem_image_of_mem _ hx), mul_comm 4, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp ha
  have hx₀0 : x₀ ≠ 0 := fun h0 ↦ by
    have hnorm := mem_normShellFinset.mp hx₀
    simp [h0] at hnorm
    exact hn (Int.ofNat.inj hnorm.symm)
  have hfib : (normShellFinset n).filter (fun x ↦ Associates.mk x = Associates.mk x₀) =
      unitFinset.image (· * x₀) := by
    ext x
    simp only [Finset.mem_filter, mem_normShellFinset, Finset.mem_image,
      mem_unitFinset_iff_isUnit, Associates.mk_eq_mk_iff_associated]
    constructor
    · rintro ⟨_, hass⟩
      obtain ⟨u, hu⟩ := hass.symm
      exact ⟨(u : GaussianInt), u.isUnit, mul_comm x₀ (u : GaussianInt) ▸ hu⟩
    · rintro ⟨u, hu, rfl⟩
      have hu1 : u.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by decide) u).mpr hu
      refine ⟨?_, (associated_unit_mul_left x₀ u hu)⟩
      rw [Zsqrtd.norm_mul, hu1, one_mul, mem_normShellFinset.mp hx₀]
  rw [hfib, Finset.card_image_of_injective _ (mul_left_injective₀ hx₀0), card_unitFinset]

private lemma irreducible_of_prime_norm {π : GaussianInt} {p : ℕ} (hp : p.Prime)
    (hnorm : π.norm = p) : Irreducible π := by
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have h1 := (Zsqrtd.norm_eq_one_iff' (by decide) π).mpr hu
    rw [hnorm] at h1
    exact hp.ne_one (Int.ofNat.inj h1)
  · have hmul : a.norm.natAbs * b.norm.natAbs = p := by
      have hmulz : a.norm * b.norm = (p : ℤ) := by rw [← Zsqrtd.norm_mul, ← hab, hnorm]
      have ha : (a.norm.natAbs : ℤ) = a.norm := Int.natAbs_of_nonneg (norm_nonneg a)
      have hb : (b.norm.natAbs : ℤ) = b.norm := Int.natAbs_of_nonneg (norm_nonneg b)
      exact Int.ofNat.inj (by simpa [Int.natCast_mul, ha, hb] using hmulz)
    have hdvd : a.norm.natAbs ∣ p := ⟨b.norm.natAbs, hmul.symm⟩
    rcases (Nat.dvd_prime hp).mp hdvd with ha1 | hap
    · refine Or.inl ((Zsqrtd.norm_eq_one_iff' (by decide) a).mp ?_)
      rw [← Int.natAbs_of_nonneg (norm_nonneg a), ha1]; rfl
    · have hb1 : b.norm.natAbs = 1 := by
        rw [hap] at hmul
        exact Nat.eq_of_mul_eq_mul_left hp.pos (hmul.trans (mul_one p).symm)
      refine Or.inr ((Zsqrtd.norm_eq_one_iff' (by decide) b).mp ?_)
      rw [← Int.natAbs_of_nonneg (norm_nonneg b), hb1]; rfl

private lemma splitPrime_spec {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) :
    ∃ π : GaussianInt, π.norm = p ∧ Irreducible (Associates.mk π) ∧
      Irreducible (Associates.mk (star π)) ∧
      Associates.mk π ≠ Associates.mk (star π) ∧
      Associates.mk π * Associates.mk (star π) = Associates.mk (p : GaussianInt) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (by omega : p % 4 ≠ 3)
  let π : GaussianInt := ⟨a, b⟩
  have hnorm : π.norm = p := by
    have hcast : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = p := by exact_mod_cast hab
    simpa [π, Zsqrtd.norm, sq] using hcast
  have hnorm_star : (star π).norm = p := by rw [Zsqrtd.norm_conj, hnorm]
  refine ⟨π, hnorm, Associates.irreducible_mk.mpr (irreducible_of_prime_norm hp hnorm),
    Associates.irreducible_mk.mpr (irreducible_of_prime_norm hp hnorm_star), ?_, ?_⟩
  · intro heq
    obtain ⟨u, hu⟩ := (Associates.mk_eq_mk_iff_associated.mp heq).symm
    have hu_mem := GaussianInt.isUnit_iff_eq.mp u.isUnit
    have hpi : π = (u : GaussianInt) * star π := mul_comm (star π) u ▸ hu.symm
    rcases hu_mem with h | h | h | h
    · have him : (b : ℤ) = -(b : ℤ) := by
        simpa [π, h, Zsqrtd.ext_iff] using congrArg Zsqrtd.im hpi
      have hb0 : b = 0 := by omega
      rw [hb0] at hab
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hab
      exact hp.not_isSquare ⟨a, by rw [← hab, sq]⟩
    · have hre : (a : ℤ) = -(a : ℤ) := by
        simpa [π, h, Zsqrtd.ext_iff] using congrArg Zsqrtd.re hpi
      have ha0 : a = 0 := by omega
      rw [ha0] at hab
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hab
      exact hp.not_isSquare ⟨b, by rw [← hab, sq]⟩
    · have hre : (a : ℤ) = (b : ℤ) := by
        simpa [π, h, Zsqrtd.ext_iff] using congrArg Zsqrtd.re hpi
      have hab_eq : a = b := by omega
      rw [hab_eq, ← two_mul] at hab
      have h2dvd : 2 ∣ p := ⟨b ^ 2, hab.symm⟩
      rcases (Nat.dvd_prime hp).mp h2dvd with h21 | h2p <;> omega
    · have hre : (a : ℤ) = -(b : ℤ) := by
        simpa [π, h, Zsqrtd.ext_iff] using congrArg Zsqrtd.re hpi
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      rw [ha0, hb0] at hab
      exact hp.ne_zero (by omega)
  · rw [Associates.mk_mul_mk, ← Zsqrtd.norm_eq_mul_conj, hnorm]; simp

private lemma count_finset_prod [DecidableEq (Associates GaussianInt)]
    [∀ p : Associates GaussianInt, Decidable (Irreducible p)]
    {ι : Type*} (s : Finset ι) (f : ι → Associates GaussianInt)
    (hf : ∀ i ∈ s, f i ≠ 0) {p : Associates GaussianInt} (hp : Irreducible p) :
    p.count (∏ i ∈ s, f i).factors = ∑ i ∈ s, p.count (f i).factors := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Associates.count_zero hp]
  | insert i s hi ih =>
    have hprod_ne : ∏ j ∈ s, f j ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      Associates.count_mul (hf i (Finset.mem_insert_self i s)) hprod_ne hp,
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

private lemma count_prod_pow_of_mem [DecidableEq (Associates GaussianInt)]
    [∀ p : Associates GaussianInt, Decidable (Irreducible p)]
    {ι : Type*} (s : Finset ι) (g : ι → Associates GaussianInt) (e : ι → ℕ)
    (hg : ∀ i ∈ s, Irreducible (g i)) (hinj : Set.InjOn g s) {i : ι} (hi : i ∈ s) :
    (g i).count (∏ j ∈ s, g j ^ e j).factors = e i := by
  have hQ := hg i hi
  rw [count_finset_prod s _ (fun j hj ↦ pow_ne_zero _ (hg j hj).ne_zero) hQ,
    Finset.sum_eq_single i]
  · rw [Associates.count_pow hQ.ne_zero hQ, Associates.count_self hQ, mul_one]
  · intro j hj hne
    have hne_g : g i ≠ g j := fun heq ↦ hne (hinj hj hi heq.symm)
    rw [Associates.count_pow (hg j hj).ne_zero hQ,
      Associates.count_eq_zero_of_ne hQ (hg j hj) hne_g, mul_zero]
  · intro hnot; exact absurd hi hnot

private lemma count_prod_pow_of_not_mem [DecidableEq (Associates GaussianInt)]
    [∀ p : Associates GaussianInt, Decidable (Irreducible p)]
    {ι : Type*} (s : Finset ι) (g : ι → Associates GaussianInt) (e : ι → ℕ)
    (hg : ∀ i ∈ s, Irreducible (g i)) {q : Associates GaussianInt} (hq : Irreducible q)
    (hnot : ∀ j ∈ s, q ≠ g j) :
    q.count (∏ j ∈ s, g j ^ e j).factors = 0 := by
  rw [count_finset_prod s _ (fun j hj ↦ pow_ne_zero _ (hg j hj).ne_zero) hq]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Associates.count_pow (hg j hj).ne_zero hq,
    Associates.count_eq_zero_of_ne hq (hg j hj) (hnot j hj), mul_zero]

private lemma eq_of_prod_prime_pow_eq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {f g : ℕ → ℕ} (hprod : ∏ p ∈ S, p ^ f p = ∏ p ∈ S, p ^ g p) :
    ∀ p ∈ S, f p = g p := by
  have hfac (h : ℕ → ℕ) : (∏ p ∈ S, p ^ h p).factorization =
      ∑ p ∈ S, Finsupp.single p (h p) := by
    rw [Nat.factorization_prod (fun p hp ↦ pow_ne_zero _ (hS p hp).ne_zero)]
    exact Finset.sum_congr rfl fun p hp ↦ (hS p hp).factorization_pow
  have hsum_apply (t : ℕ → ℕ →₀ ℕ) (p : ℕ) : (∑ x ∈ S, t x) p = ∑ x ∈ S, t x p := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha _ => simp [Finset.sum_insert ha]
  intro p hp
  have heq := congrArg (fun k ↦ k.factorization p) hprod
  rw [hfac f, hfac g, hsum_apply, hsum_apply] at heq
  simpa [Finsupp.single_apply, hp] using heq

private lemma normShellFinset_empty_of_odd_mod_four_eq_three {n q : ℕ}
    (hq : q ∈ n.primeFactors) (hq4 : q % 4 = 3) (hodd : Odd (n.factorization q)) :
    normShellFinset n = ∅ := by
  ext z; simp only [mem_normShellFinset, Finset.notMem_empty, iff_false]
  intro hnorm
  have hsq : ∃ a b : ℕ, n = a ^ 2 + b ^ 2 :=
    ⟨z.re.natAbs, z.im.natAbs, (natAbs_sq_sum_of_norm_eq hnorm).symm⟩
  have hval := (Nat.eq_sq_add_sq_iff.mp hsq) q hq hq4
  rw [Nat.padicValNat_def, ← Nat.factorization_def n (Nat.prime_of_mem_primeFactors hq)] at hval
  exact (Nat.not_even_iff_odd.mpr hodd) hval

private noncomputable def splitPrime (p : ℕ) : GaussianInt :=
  if h : p.Prime ∧ p % 4 = 1 then (splitPrime_spec h.1 h.2).choose else 1

private noncomputable def oddSplitP₁ (p : ℕ) : Associates GaussianInt :=
  Associates.mk (splitPrime p)

private noncomputable def oddSplitP₂ (p : ℕ) : Associates GaussianInt :=
  Associates.mk (star (splitPrime p))

private def oddSplitP₃ (q : ℕ) : Associates GaussianInt := Associates.mk (q : GaussianInt)

private lemma splitPrime_prop {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) :
    (splitPrime p).norm = p ∧ Irreducible (oddSplitP₁ p) ∧ Irreducible (oddSplitP₂ p) ∧
      oddSplitP₁ p ≠ oddSplitP₂ p ∧
      oddSplitP₁ p * oddSplitP₂ p = Associates.mk (p : GaussianInt) := by
  have hcond : p.Prime ∧ p % 4 = 1 := ⟨hp, hp1⟩
  simp only [oddSplitP₁, oddSplitP₂, splitPrime, hcond]
  exact (splitPrime_spec hp hp1).choose_spec

private lemma oddSplitP₃_irr {q : ℕ} (hq : q.Prime) (hq3 : q % 4 = 3) :
    Irreducible (oddSplitP₃ q) := by
  have : Fact q.Prime := ⟨hq⟩
  exact Associates.irreducible_mk.mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mpr
    ((GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime q).mpr hq3))

private lemma assocNormHom_oddSplitP₁ {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) :
    assocNormHom (oddSplitP₁ p) = p := by
  rw [oddSplitP₁, assocNormHom_mk, (splitPrime_prop hp hp1).1, Int.natAbs_natCast]

private lemma assocNormHom_oddSplitP₂ {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) :
    assocNormHom (oddSplitP₂ p) = p := by
  rw [oddSplitP₂, assocNormHom_mk, Zsqrtd.norm_conj, (splitPrime_prop hp hp1).1]; simp

private lemma oddSplitP₁_ne_oddSplitP₂ {p p' : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1)
    (hp' : p'.Prime) (hp'1 : p' % 4 = 1) : oddSplitP₁ p ≠ oddSplitP₂ p' := fun heq ↦ by
  have hneq : p = p' := by
    have := congrArg assocNormHom heq
    rwa [assocNormHom_oddSplitP₁ hp hp1, assocNormHom_oddSplitP₂ hp' hp'1] at this
  subst hneq
  exact (splitPrime_prop hp hp1).2.2.2.1 heq

private lemma oddSplitP₁_ne_oddSplitP₃ {p q : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) :
    oddSplitP₁ p ≠ oddSplitP₃ q := fun heq ↦ by
  have hsq := congrArg assocNormHom heq
  rw [assocNormHom_oddSplitP₁ hp hp1, oddSplitP₃, assocNormHom_natCast] at hsq
  exact hp.not_isSquare ⟨q, by rw [hsq, sq]⟩

private lemma oddSplitP₂_ne_oddSplitP₃ {p q : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) :
    oddSplitP₂ p ≠ oddSplitP₃ q := fun heq ↦ by
  have hsq := congrArg assocNormHom heq
  rw [assocNormHom_oddSplitP₂ hp hp1, oddSplitP₃, assocNormHom_natCast] at hsq
  exact hp.not_isSquare ⟨q, by rw [hsq, sq]⟩

private lemma odd_primeFactors_filter_disj_union {n : ℕ} (hn : Odd n) :
    Disjoint (n.primeFactors.filter fun p ↦ p % 4 = 1)
      (n.primeFactors.filter fun q ↦ q % 4 = 3) ∧
    (n.primeFactors.filter fun p ↦ p % 4 = 1) ∪
      (n.primeFactors.filter fun q ↦ q % 4 = 3) = n.primeFactors := by
  have hpart : ∀ p ∈ n.primeFactors, p % 4 = 1 ∨ p % 4 = 3 := fun p hp ↦ by
    have hp_odd : Odd p := hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have := Nat.odd_iff.mp hp_odd; omega
  refine ⟨Finset.disjoint_filter.mpr fun p _ h1 h3 ↦ by omega, ?_⟩
  ext p; simp only [Finset.mem_union, Finset.mem_filter]
  exact ⟨fun h ↦ h.elim And.left And.left,
    fun hp ↦ (hpart p hp).elim (fun h1 ↦ Or.inl ⟨hp, h1⟩) (fun h3 ↦ Or.inr ⟨hp, h3⟩)⟩

private lemma oddShell_count_prod [DecidableEq (Associates GaussianInt)]
    [∀ p : Associates GaussianInt, Decidable (Irreducible p)]
    {S₁ S₃ : Finset ℕ}
    (hS₁ : ∀ p ∈ S₁, p.Prime ∧ p % 4 = 1) (hS₃ : ∀ q ∈ S₃, q.Prime ∧ q % 4 = 3)
    (e₁ e₂ e₃ : ℕ → ℕ) :
    let prod := (∏ p ∈ S₁, oddSplitP₁ p ^ e₁ p) * (∏ p ∈ S₁, oddSplitP₂ p ^ e₂ p) *
      (∏ q ∈ S₃, oddSplitP₃ q ^ e₃ q)
    prod ≠ 0 ∧ (∀ p ∈ S₁, (oddSplitP₁ p).count prod.factors = e₁ p) ∧
    (∀ p ∈ S₁, (oddSplitP₂ p).count prod.factors = e₂ p) ∧
    (∀ q ∈ S₃, (oddSplitP₃ q).count prod.factors = e₃ q) ∧
    (∀ Q, Irreducible Q →
      Q ∉ (S₁.image oddSplitP₁ ∪ S₁.image oddSplitP₂) ∪ S₃.image oddSplitP₃ →
      Q.count prod.factors = 0) := by
  have hP₁_irr : ∀ p ∈ S₁, Irreducible (oddSplitP₁ p) := fun p hp ↦
    (splitPrime_prop (hS₁ p hp).1 (hS₁ p hp).2).2.1
  have hP₂_irr : ∀ p ∈ S₁, Irreducible (oddSplitP₂ p) := fun p hp ↦
    (splitPrime_prop (hS₁ p hp).1 (hS₁ p hp).2).2.2.1
  have hP₃_irr : ∀ q ∈ S₃, Irreducible (oddSplitP₃ q) := fun q hq ↦
    oddSplitP₃_irr (hS₃ q hq).1 (hS₃ q hq).2
  have hP₁_inj : Set.InjOn oddSplitP₁ S₁ := fun p hp p' hp' heq ↦ by
    have := congrArg assocNormHom heq
    rwa [assocNormHom_oddSplitP₁ (hS₁ p hp).1 (hS₁ p hp).2,
      assocNormHom_oddSplitP₁ (hS₁ p' hp').1 (hS₁ p' hp').2] at this
  have hP₂_inj : Set.InjOn oddSplitP₂ S₁ := fun p hp p' hp' heq ↦ by
    have := congrArg assocNormHom heq
    rwa [assocNormHom_oddSplitP₂ (hS₁ p hp).1 (hS₁ p hp).2,
      assocNormHom_oddSplitP₂ (hS₁ p' hp').1 (hS₁ p' hp').2] at this
  have hP₃_inj : Set.InjOn oddSplitP₃ S₃ := fun q _ q' _ heq ↦
    Nat.pow_left_injective two_ne_zero
      (by simpa [oddSplitP₃, assocNormHom_natCast] using congrArg assocNormHom heq)
  have hne1 : ∏ p ∈ S₁, oddSplitP₁ p ^ e₁ p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero _ (hP₁_irr p hp).ne_zero
  have hne2 : ∏ p ∈ S₁, oddSplitP₂ p ^ e₂ p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero _ (hP₂_irr p hp).ne_zero
  have hne3 : ∏ q ∈ S₃, oddSplitP₃ q ^ e₃ q ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq ↦ pow_ne_zero _ (hP₃_irr q hq).ne_zero
  have hsplit (Q : Associates GaussianInt) (hQ : Irreducible Q) :
      Q.count ((∏ p ∈ S₁, oddSplitP₁ p ^ e₁ p) * (∏ p ∈ S₁, oddSplitP₂ p ^ e₂ p) *
        (∏ q ∈ S₃, oddSplitP₃ q ^ e₃ q)).factors =
      Q.count (∏ p ∈ S₁, oddSplitP₁ p ^ e₁ p).factors +
      Q.count (∏ p ∈ S₁, oddSplitP₂ p ^ e₂ p).factors +
      Q.count (∏ q ∈ S₃, oddSplitP₃ q ^ e₃ q).factors := by
    rw [Associates.count_mul (mul_ne_zero hne1 hne2) hne3 hQ,
      Associates.count_mul hne1 hne2 hQ]
  refine ⟨mul_ne_zero (mul_ne_zero hne1 hne2) hne3, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hsplit _ (hP₁_irr p hp), count_prod_pow_of_mem S₁ oddSplitP₁ e₁ hP₁_irr hP₁_inj hp,
      count_prod_pow_of_not_mem S₁ oddSplitP₂ e₂ hP₂_irr (hP₁_irr p hp)
        (fun _ hp' ↦ oddSplitP₁_ne_oddSplitP₂ (hS₁ p hp).1 (hS₁ p hp).2
          (hS₁ _ hp').1 (hS₁ _ hp').2),
      count_prod_pow_of_not_mem S₃ oddSplitP₃ e₃ hP₃_irr (hP₁_irr p hp)
        (fun _ _ ↦ oddSplitP₁_ne_oddSplitP₃ (hS₁ p hp).1 (hS₁ p hp).2)]
    omega
  · intro p hp
    rw [hsplit _ (hP₂_irr p hp),
      count_prod_pow_of_not_mem S₁ oddSplitP₁ e₁ hP₁_irr (hP₂_irr p hp)
        (fun _ hp' ↦ (oddSplitP₁_ne_oddSplitP₂ (hS₁ _ hp').1 (hS₁ _ hp').2
          (hS₁ p hp).1 (hS₁ p hp).2).symm),
      count_prod_pow_of_mem S₁ oddSplitP₂ e₂ hP₂_irr hP₂_inj hp,
      count_prod_pow_of_not_mem S₃ oddSplitP₃ e₃ hP₃_irr (hP₂_irr p hp)
        (fun _ _ ↦ oddSplitP₂_ne_oddSplitP₃ (hS₁ p hp).1 (hS₁ p hp).2)]
    omega
  · intro q hq
    rw [hsplit _ (hP₃_irr q hq),
      count_prod_pow_of_not_mem S₁ oddSplitP₁ e₁ hP₁_irr (hP₃_irr q hq)
        (fun _ hp ↦ (oddSplitP₁_ne_oddSplitP₃ (hS₁ _ hp).1 (hS₁ _ hp).2).symm),
      count_prod_pow_of_not_mem S₁ oddSplitP₂ e₂ hP₂_irr (hP₃_irr q hq)
        (fun _ hp ↦ (oddSplitP₂_ne_oddSplitP₃ (hS₁ _ hp).1 (hS₁ _ hp).2).symm),
      count_prod_pow_of_mem S₃ oddSplitP₃ e₃ hP₃_irr hP₃_inj hq]
    omega
  · intro Q hQ hQnot
    rw [hsplit Q hQ,
      count_prod_pow_of_not_mem S₁ oddSplitP₁ e₁ hP₁_irr hQ
        (fun p hp h ↦ hQnot (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨p, hp, h.symm⟩)))),
      count_prod_pow_of_not_mem S₁ oddSplitP₂ e₂ hP₂_irr hQ
        (fun p hp h ↦ hQnot (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨p, hp, h.symm⟩)))),
      count_prod_pow_of_not_mem S₃ oddSplitP₃ e₃ hP₃_irr hQ
        (fun q hq h ↦ hQnot (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨q, hq, h.symm⟩)))]

private lemma oddShell_assoc_factorization [DecidableEq (Associates GaussianInt)]
    [∀ p : Associates GaussianInt, Decidable (Irreducible p)]
    {n : ℕ} (hn : Odd n)
    {b : Associates GaussianInt} (hb : b ∈ (normShellFinset n).image Associates.mk) :
    let S₁ := n.primeFactors.filter (fun p ↦ p % 4 = 1)
    let S₃ := n.primeFactors.filter (fun q ↦ q % 4 = 3)
    b = (∏ p ∈ S₁, oddSplitP₁ p ^ (oddSplitP₁ p).count b.factors) *
      (∏ p ∈ S₁, oddSplitP₂ p ^ (n.factorization p - (oddSplitP₁ p).count b.factors)) *
      (∏ q ∈ S₃, oddSplitP₃ q ^ (n.factorization q / 2)) := by
  have hn0 : n ≠ 0 := hn.pos.ne'
  let S₁ := n.primeFactors.filter (fun p ↦ p % 4 = 1)
  let S₃ := n.primeFactors.filter (fun q ↦ q % 4 = 3)
  obtain ⟨hdisj, hunion⟩ := odd_primeFactors_filter_disj_union hn
  have hS₁ : ∀ p ∈ S₁, p.Prime ∧ p % 4 = 1 := fun p hp ↦
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  have hS₃ : ∀ q ∈ S₃, q.Prime ∧ q % 4 = 3 := fun q hq ↦
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
  let a := Associates.mk (n : GaussianInt)
  have ha0 : a ≠ 0 := by simpa [a, Associates.mk_eq_zero, Nat.cast_eq_zero] using hn0
  have ha_eq : a =
      (∏ p ∈ S₁, oddSplitP₁ p ^ n.factorization p) *
      (∏ p ∈ S₁, oddSplitP₂ p ^ n.factorization p) *
      (∏ q ∈ S₃, oddSplitP₃ q ^ n.factorization q) := by
    have hcast : (n : GaussianInt) =
        ∏ p ∈ n.primeFactors, (p : GaussianInt) ^ n.factorization p := by
      exact_mod_cast Nat.prod_primeFactors_pow_factorization hn0
    rw [show a = Associates.mk (n : GaussianInt) from rfl, hcast,
      mk_finset_prod n.primeFactors _, ← hunion, Finset.prod_union hdisj,
      ← Finset.prod_mul_distrib]
    congr 1
    · refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [Associates.mk_pow, ← (splitPrime_prop (hS₁ p hp).1 (hS₁ p hp).2).2.2.2.2, mul_pow]
    · exact Finset.prod_congr rfl fun q _ ↦ Associates.mk_pow _ _
  let allP := (S₁.image oddSplitP₁ ∪ S₁.image oddSplitP₂) ∪ S₃.image oddSplitP₃
  have ha_counts_not : ∀ Q : Associates GaussianInt, Irreducible Q → Q ∉ allP →
      Q.count a.factors = 0 := by
    rw [ha_eq]; exact (oddShell_count_prod hS₁ hS₃ _ _ _).2.2.2.2
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hb
  have hznorm : z.norm = n := mem_normShellFinset.mp hz
  have hb0 : Associates.mk z ≠ 0 := by
    simpa [Associates.mk_eq_zero, ← norm_eq_zero, hznorm] using hn0
  have hb_dvd_a : Associates.mk z ∣ a := ⟨Associates.mk (star z), by
    rw [Associates.mk_mul_mk, ← Zsqrtd.norm_eq_mul_conj, hznorm]; rfl⟩
  let e₁ := fun p ↦ (oddSplitP₁ p).count (Associates.mk z).factors
  let e₂ := fun p ↦ (oddSplitP₂ p).count (Associates.mk z).factors
  let e₃ := fun q ↦ (oddSplitP₃ q).count (Associates.mk z).factors
  have hpc := oddShell_count_prod hS₁ hS₃ e₁ e₂ e₃
  have hb_fac : Associates.mk z =
      (∏ p ∈ S₁, oddSplitP₁ p ^ e₁ p) * (∏ p ∈ S₁, oddSplitP₂ p ^ e₂ p) *
      (∏ q ∈ S₃, oddSplitP₃ q ^ e₃ q) := by
    refine Associates.eq_of_eq_counts hb0 hpc.1 fun Q hQ ↦ ?_
    by_cases hQmem : Q ∈ allP
    · simp only [allP, Finset.mem_union, Finset.mem_image] at hQmem
      rcases hQmem with (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨q, hq, rfl⟩
      · exact (hpc.2.1 p hp).symm
      · exact (hpc.2.2.1 p hp).symm
      · exact (hpc.2.2.2.1 q hq).symm
    · exact (Nat.eq_zero_of_le_zero
        ((Associates.count_le_count_of_le ha0 hQ hb_dvd_a).trans_eq
          (ha_counts_not Q hQ hQmem))).trans (hpc.2.2.2.2 Q hQ hQmem).symm
  have hnorm_eq : n = (∏ p ∈ S₁, p ^ (e₁ p + e₂ p)) * (∏ q ∈ S₃, q ^ (2 * e₃ q)) := by
    have := congrArg assocNormHom hb_fac
    rw [assocNormHom_mk, Int.ofNat.inj ((Int.natAbs_of_nonneg z.norm_nonneg).trans hznorm),
      map_mul, map_mul, map_prod, map_prod, map_prod, ← Finset.prod_mul_distrib] at this
    rw [this]
    congr 1
    · refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [map_pow, map_pow, assocNormHom_oddSplitP₁ (hS₁ p hp).1 (hS₁ p hp).2,
        assocNormHom_oddSplitP₂ (hS₁ p hp).1 (hS₁ p hp).2, pow_add]
    · exact Finset.prod_congr rfl fun q _ ↦ by
        rw [map_pow, oddSplitP₃, assocNormHom_natCast q, pow_mul]
  let exp_fn := fun r ↦ if r % 4 = 1 then e₁ r + e₂ r else 2 * e₃ r
  have hnorm_eq' : ∏ r ∈ n.primeFactors, r ^ n.factorization r =
      ∏ r ∈ n.primeFactors, r ^ exp_fn r := by
    calc ∏ r ∈ n.primeFactors, r ^ n.factorization r
        = n := (Nat.prod_primeFactors_pow_factorization hn0).symm
      _ = (∏ p ∈ S₁, p ^ (e₁ p + e₂ p)) * (∏ q ∈ S₃, q ^ (2 * e₃ q)) := hnorm_eq
      _ = ∏ r ∈ n.primeFactors, r ^ exp_fn r := by
          rw [← hunion, Finset.prod_union hdisj]
          congr 1
          · exact Finset.prod_congr rfl fun p hp ↦ by simp [exp_fn, (Finset.mem_filter.mp hp).2]
          · exact Finset.prod_congr rfl fun q hq ↦ by
              have hq1 : q % 4 ≠ 1 := by have := (Finset.mem_filter.mp hq).2; omega
              simp [exp_fn, hq1]
  have hexp_eq := eq_of_prod_prime_pow_eq (fun r hr ↦ Nat.prime_of_mem_primeFactors hr) hnorm_eq'
  dsimp only; conv_lhs => rw [hb_fac]
  congr 1
  · congr 1
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_fac := hexp_eq p (Finset.mem_filter.mp hp).1
    simp only [exp_fn, (Finset.mem_filter.mp hp).2, ↓reduceIte] at hp_fac
    rw [show e₂ p = n.factorization p - e₁ p by omega]
  · refine Finset.prod_congr rfl fun q hq ↦ ?_
    have hq1 : q % 4 ≠ 1 := by have := (Finset.mem_filter.mp hq).2; omega
    have hq_fac := hexp_eq q (Finset.mem_filter.mp hq).1
    simp only [exp_fn, hq1, ↓reduceIte] at hq_fac
    rw [show e₃ q = n.factorization q / 2 by omega]

private lemma oddShell_bijection [DecidableEq (Associates GaussianInt)]
    {n : ℕ} (hn : Odd n)
    (heven : ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (n.factorization q)) :
    ((normShellFinset n).image Associates.mk).card =
      ∏ p ∈ n.primeFactors with p % 4 = 1, (n.factorization p + 1) := by
  classical
  have hn0 : n ≠ 0 := hn.pos.ne'
  let S₁ := n.primeFactors.filter (fun p ↦ p % 4 = 1)
  let S₃ := n.primeFactors.filter (fun p ↦ p % 4 = 3)
  obtain ⟨hdisj, hunion⟩ := odd_primeFactors_filter_disj_union hn
  have hS₁ : ∀ p ∈ S₁, p.Prime ∧ p % 4 = 1 := fun p hp ↦
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  have hS₃ : ∀ q ∈ S₃, q.Prime ∧ q % 4 = 3 := fun q hq ↦
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
  let img := (normShellFinset n).image Associates.mk
  let T := ∀ p : S₁, Fin (n.factorization p.val + 1)
  have hT_card : Fintype.card T = ∏ p ∈ S₁, (n.factorization p + 1) := by
    rw [Fintype.card_pi]; simp only [Fintype.card_fin]
    exact Finset.prod_coe_sort S₁ (fun p ↦ n.factorization p + 1)
  rw [← hT_card]
  let φ : img → T := fun ⟨b, hb⟩ p ↦ ⟨(oddSplitP₁ p.val).count b.factors, by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hb
    have hznorm : z.norm = n := mem_normShellFinset.mp hz
    have hp_pr := (hS₁ p.val p.property).1
    have hp1 := (hS₁ p.val p.property).2
    have hpow_dvd : oddSplitP₁ p.val ^ (oddSplitP₁ p.val).count (Associates.mk z).factors ∣
        Associates.mk z :=
      Associates.prime_pow_dvd_iff_le (by
        simpa [Associates.mk_eq_zero, ← norm_eq_zero, hznorm] using hn0)
        (splitPrime_prop hp_pr hp1).2.1 |>.mpr le_rfl
    have hndvd : p.val ^ (oddSplitP₁ p.val).count (Associates.mk z).factors ∣ n := by
      have hm := map_dvd assocNormHom hpow_dvd
      rw [map_pow, assocNormHom_oddSplitP₁ hp_pr hp1, assocNormHom_mk,
        Int.ofNat.inj ((Int.natAbs_of_nonneg z.norm_nonneg).trans hznorm)] at hm
      exact hm
    exact Nat.lt_succ_of_le ((hp_pr.pow_dvd_iff_le_factorization hn0).mp hndvd)⟩
  let ψ_elem : T → GaussianInt := fun f ↦
    (∏ p ∈ S₁.attach, splitPrime p.val ^ (f p).val *
      star (splitPrime p.val) ^ (n.factorization p.val - (f p).val)) *
    (∏ q ∈ S₃, (q : GaussianInt) ^ (n.factorization q / 2))
  let ψ : T → Associates GaussianInt := fun f ↦ Associates.mk (ψ_elem f)
  have hψ_eq (f : T) : ψ f =
      (∏ p ∈ S₁.attach, oddSplitP₁ p.val ^ (f p).val *
        oddSplitP₂ p.val ^ (n.factorization p.val - (f p).val)) *
      (∏ q ∈ S₃, oddSplitP₃ q ^ (n.factorization q / 2)) := by
    simp only [ψ, ψ_elem, oddSplitP₁, oddSplitP₂, oddSplitP₃, ← Associates.mk_mul_mk,
      mk_finset_prod, Associates.mk_pow]
  have hψ_mem (f : T) : ψ f ∈ img := by
    refine Finset.mem_image.mpr ⟨ψ_elem f, mem_normShellFinset.mpr ?_, rfl⟩
    have hnorm1 : (∏ p ∈ S₁.attach,
        splitPrime p.val ^ (f p).val *
          star (splitPrime p.val) ^ (n.factorization p.val - (f p).val)).norm =
        ∏ p ∈ S₁, (p : ℤ) ^ n.factorization p := by
      rw [norm_finset_prod,
        ← Finset.prod_attach (s := S₁) (fun p ↦ (p : ℤ) ^ n.factorization p)]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      have hle : (f p).val ≤ n.factorization p.val := Nat.le_of_lt_succ (f p).isLt
      rw [Zsqrtd.norm_mul, norm_pow_eq, norm_pow_eq, Zsqrtd.norm_conj,
        (splitPrime_prop (hS₁ p.val p.property).1 (hS₁ p.val p.property).2).1,
        ← pow_add, Nat.add_sub_cancel' hle]
    have hnorm3 : (∏ q ∈ S₃, (q : GaussianInt) ^ (n.factorization q / 2)).norm =
        ∏ q ∈ S₃, (q : ℤ) ^ n.factorization q := by
      rw [norm_finset_prod]
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      obtain ⟨k, hk⟩ := heven q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
      have hk2 : 2 * (n.factorization q / 2) = n.factorization q := by omega
      rw [norm_pow_eq, Zsqrtd.norm_natCast, ← sq, ← pow_mul, hk2]
    rw [Zsqrtd.norm_mul, hnorm1, hnorm3, ← Finset.prod_union hdisj, hunion]
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hbij : Function.Bijective φ := by
    constructor
    · rintro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ heq
      have hcnt : ∀ p : S₁, (oddSplitP₁ p.val).count b₁.factors =
          (oddSplitP₁ p.val).count b₂.factors := fun p ↦ congrArg Fin.val (congrFun heq p)
      congr 1; rw [oddShell_assoc_factorization hn hb₁, oddShell_assoc_factorization hn hb₂]
      congr 1; congr 1
      · exact Finset.prod_congr rfl fun p hp ↦ by rw [hcnt ⟨p, hp⟩]
      · exact Finset.prod_congr rfl fun p hp ↦ by rw [hcnt ⟨p, hp⟩]
    · intro f
      refine ⟨⟨ψ f, hψ_mem f⟩, ?_⟩
      ext p
      let e₁ := fun q ↦ if h : q ∈ S₁ then (f ⟨q, h⟩).val else 0
      let e₂ := fun q ↦ if h : q ∈ S₁ then n.factorization q - (f ⟨q, h⟩).val else 0
      let e₃ := fun q ↦ n.factorization q / 2
      have hψf : ψ f = (∏ q ∈ S₁, oddSplitP₁ q ^ e₁ q) * (∏ q ∈ S₁, oddSplitP₂ q ^ e₂ q) *
          (∏ q ∈ S₃, oddSplitP₃ q ^ e₃ q) := by
        rw [hψ_eq f, ← Finset.prod_mul_distrib]
        congr 1
        rw [← Finset.prod_attach (s := S₁) (fun q ↦ oddSplitP₁ q ^ e₁ q * oddSplitP₂ q ^ e₂ q)]
        exact Finset.prod_congr rfl fun q _ ↦ by simp [e₁, e₂, q.property]
      have hcnt := (oddShell_count_prod hS₁ hS₃ e₁ e₂ e₃).2.1 p.val p.property
      change (oddSplitP₁ p.val).count (ψ f).factors = (f p).val
      rw [hψf, hcnt]; simp [e₁, p.property]
  rw [← Fintype.card_coe img]
  exact Fintype.card_of_bijective hbij

end OddShellHelpers

/-- Exact shell count for odd $n$: $r_2(n) = 4\,D_{\chi_4}(n)$. -/
theorem card_normShellFinset_odd {n : ℕ} (hn : Odd n) :
    ((normShellFinset n).card : ℤ) = 4 * chiFourDivisorSum n := by
  classical
  have hn0 : n ≠ 0 := hn.pos.ne'
  by_cases heven : ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (n.factorization q)
  · rw [chiFourDivisorSum_eq_prod_of_even_factorization hn0 heven,
      card_normShellFinset_eq_four_mul_card_image hn0]
    norm_cast
    rw [oddShell_bijection hn heven]
  · push Not at heven
    obtain ⟨q, hq, hq4, hodd⟩ := heven
    have hq_prime := Nat.prime_of_mem_primeFactors hq
    rw [chiFourDivisorSum_eq_zero_of_odd_factorization hq_prime hq4 hodd,
      normShellFinset_empty_of_odd_mod_four_eq_three hq hq4 hodd]
    simp

/-- **Jacobi's two-square representation formula**: for every nonzero $n \in \mathbb{N}$,
$r_2(n) = 4\,D_{\chi_4}(n)$. -/
theorem card_normShellFinset_eq_four_mul {n : ℕ} (hn : n ≠ 0) :
    ((normShellFinset n).card : ℤ) = 4 * chiFourDivisorSum n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hodd
    · have hk0 : k ≠ 0 := by omega
      have hlt : k < k + k := by omega
      rw [← two_mul, card_normShellFinset_two_mul, chiFourDivisorSum_two_mul]
      exact ih k hlt hk0
    · exact card_normShellFinset_odd hodd

/-- Sanity witness: $r_2(1) = 4$. -/
theorem card_normShellFinset_one : (normShellFinset 1).card = 4 := by
  have h := card_normShellFinset_eq_four_mul (n := 1) one_ne_zero
  rw [chiFourDivisorSum_one] at h; omega

/-- Sanity witness: $r_2(2) = 4$. -/
theorem card_normShellFinset_two : (normShellFinset 2).card = 4 := by
  rw [show (2 : ℕ) = 2 * 1 by rfl, card_normShellFinset_two_mul, card_normShellFinset_one]

/-- Sanity witness: $r_2(5) = 8$. -/
theorem card_normShellFinset_five : (normShellFinset 5).card = 8 := by
  have h := card_normShellFinset_eq_four_mul (n := 5) (by decide)
  have h5 : chiFourDivisorSum 5 = 2 := by
    simpa using chiFourDivisorSum_prime_pow_mod_four_eq_one
      (p := 5) (k := 1) (by decide) (by decide)
  rw [h5] at h; omega

/-- Sanity witness: $r_2(10) = 8$. -/
theorem card_normShellFinset_ten : (normShellFinset 10).card = 8 := by
  rw [show (10 : ℕ) = 2 * 5 by rfl, card_normShellFinset_two_mul, card_normShellFinset_five]

/-- Sanity witness: $r_2(15) = 0$. -/
theorem card_normShellFinset_fifteen : (normShellFinset 15).card = 0 := by
  have h := card_normShellFinset_eq_four_mul (n := 15) (by decide)
  have h15 : chiFourDivisorSum 15 = 0 := by
    rw [show (15 : ℕ) = 3 * 5 by rfl, chiFourDivisorSum_mul_of_coprime (by decide)]
    have h3 : chiFourDivisorSum 3 = 0 := by
      simpa using chiFourDivisorSum_prime_pow_mod_four_eq_three
        (p := 3) (k := 1) (by decide) (by decide)
    rw [h3, zero_mul]
  rw [h15] at h; omega

/-- Sanity witness: $r_2(25) = 12$. -/
theorem card_normShellFinset_twentyFive : (normShellFinset 25).card = 12 := by
  have h := card_normShellFinset_eq_four_mul (n := 25) (by decide)
  have h25 : chiFourDivisorSum 25 = 3 := by
    simpa using chiFourDivisorSum_prime_pow_mod_four_eq_one
      (p := 5) (k := 2) (by decide) (by decide)
  rw [h25] at h; omega

end GaussianInt

/-! ### Parity of divisor counts and $\tau(N - k^2)$ sums for $N \equiv 2 \pmod 4$ -/

namespace Nat

open scoped ArithmeticFunction.sigma

private lemma card_filter_lt_div_eq_gt_div {n : ℕ} (hn : n ≠ 0) (P : ℕ → Prop)
    [DecidablePred P] (hP : ∀ d ∈ n.divisors, P d → P (n / d)) :
    (n.divisors.filter fun d ↦ P d ∧ d < n / d).card =
      (n.divisors.filter fun d ↦ P d ∧ n / d < d).card := by
  refine Finset.card_nbij' (fun d ↦ n / d) (fun d ↦ n / d) ?_ ?_ ?_ ?_
  · intro d hd
    rw [Finset.mem_coe, Finset.mem_filter] at hd ⊢
    obtain ⟨hd_div, hPd, hlt⟩ := hd
    have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd_div).1
    refine ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd_dvd, hn⟩, hP d hd_div hPd, ?_⟩
    rwa [Nat.div_div_self hd_dvd hn]
  · intro d hd
    rw [Finset.mem_coe, Finset.mem_filter] at hd ⊢
    obtain ⟨hd_div, hPd, hlt⟩ := hd
    have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd_div).1
    refine ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd_dvd, hn⟩, hP d hd_div hPd, ?_⟩
    rwa [Nat.div_div_self hd_dvd hn]
  · intro d hd
    rw [Finset.mem_coe, Finset.mem_filter] at hd
    exact Nat.div_div_self (Nat.mem_divisors.mp hd.1).1 hn
  · intro d hd
    rw [Finset.mem_coe, Finset.mem_filter] at hd
    exact Nat.div_div_self (Nat.mem_divisors.mp hd.1).1 hn

/-- For every nonzero $n \in \mathbb{N}$, $\tau(n) = \sigma_0(n)$ is odd if and only if $n$ is a
square. -/
theorem odd_sigma_zero_iff {n : ℕ} (hn : n ≠ 0) : Odd (σ 0 n) ↔ IsSquare n := by
  rw [ArithmeticFunction.sigma_zero_apply]
  have heq_card := card_filter_lt_div_eq_gt_div hn (fun _ ↦ True) (fun _ _ _ ↦ trivial)
  have hpart : n.divisors =
      (n.divisors.filter fun d ↦ d = n / d) ∪
        ((n.divisors.filter fun d ↦ True ∧ d < n / d) ∪
          (n.divisors.filter fun d ↦ True ∧ n / d < d)) := by
    ext d; simp only [Finset.mem_union, Finset.mem_filter, true_and]
    constructor
    · intro hd
      rcases lt_trichotomy d (n / d) with h | h | h
      · exact Or.inr (Or.inl ⟨hd, h⟩)
      · exact Or.inl ⟨hd, h⟩
      · exact Or.inr (Or.inr ⟨hd, h⟩)
    · rintro (⟨hd, _⟩ | ⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
  have hdisj1 : Disjoint (n.divisors.filter fun d ↦ d = n / d)
      ((n.divisors.filter fun d ↦ True ∧ d < n / d) ∪
        (n.divisors.filter fun d ↦ True ∧ n / d < d)) := by
    rw [Finset.disjoint_union_right]
    constructor <;> exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hdisj2 : Disjoint (n.divisors.filter fun d ↦ True ∧ d < n / d)
      (n.divisors.filter fun d ↦ True ∧ n / d < d) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hcard : n.divisors.card = (n.divisors.filter fun d ↦ d = n / d).card +
      2 * (n.divisors.filter fun d ↦ True ∧ d < n / d).card := by
    conv_lhs => rw [hpart]
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2, ← heq_card,
      two_mul]
  have hfix : ∀ d, d ∈ n.divisors.filter (fun d ↦ d = n / d) ↔ d * d = n := fun d ↦ by
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd_dvd, _⟩, heq⟩
      calc d * d = d * (n / d) := by nth_rw 2 [heq]
        _ = n := Nat.mul_div_cancel' hd_dvd
    · rintro rfl
      exact ⟨⟨dvd_mul_right d d, hn⟩, (Nat.mul_div_cancel_left d (by
        rcases eq_or_ne d 0 with rfl | hd0
        · simp at hn
        · exact Nat.pos_of_ne_zero hd0)).symm⟩
  rw [hcard]
  by_cases hsq : IsSquare n
  · obtain ⟨r, rfl⟩ := hsq
    have hsing : (r * r).divisors.filter (fun d ↦ d = r * r / d) = {r} := by
      ext d; rw [hfix, Finset.mem_singleton]
      exact ⟨fun h ↦ Nat.mul_self_inj.mp h, fun h ↦ h ▸ rfl⟩
    rw [hsing, Finset.card_singleton]
    exact ⟨fun _ ↦ ⟨r, rfl⟩, fun _ ↦ ⟨_, by ring⟩⟩
  · have hemp : n.divisors.filter (fun d ↦ d = n / d) = ∅ := by
      ext d; simp only [Finset.notMem_empty, iff_false]; rw [hfix]
      exact fun h ↦ hsq ⟨d, h.symm⟩
    rw [hemp, Finset.card_empty, zero_add]
    exact ⟨fun ⟨k, hk⟩ ↦ by omega, fun h ↦ absurd h hsq⟩

private lemma even_of_odd_sq_add_sq_mod_four_eq_one {a b m : ℕ} (hm4 : m % 4 = 1)
    (ha : Odd a) (hab : a ^ 2 + b ^ 2 = m) : Even b := by
  rcases ha with ⟨r, rfl⟩
  rcases Nat.even_or_odd b with hb | ⟨k, rfl⟩
  · exact hb
  · exfalso
    have h4 : ((2 * r + 1) ^ 2 + (2 * k + 1) ^ 2) % 4 = 2 := by ring_nf; omega
    omega

private lemma odd_of_even_sq_add_sq_mod_four_eq_one {a b m : ℕ} (hm4 : m % 4 = 1)
    (ha : Even a) (hab : a ^ 2 + b ^ 2 = m) : Odd b := by
  rcases ha with ⟨r, rfl⟩
  rcases Nat.even_or_odd b with ⟨k, rfl⟩ | hb
  · exfalso
    have h4 : ((r + r) ^ 2 + (k + k) ^ 2) % 4 = 0 := by ring_nf; omega
    omega
  · exact hb

private lemma mem_divisors_mod_four_of_mod_four_eq_one {m d : ℕ} (hm4 : m % 4 = 1)
    (hd : d ∈ m.divisors) : d % 4 = 1 ∨ d % 4 = 3 := by
  have hd_dvd : d ∣ m := (Nat.mem_divisors.mp hd).1
  have hd_odd : d % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
    · have h2dvd : 2 ∣ m := dvd_trans (Nat.dvd_of_mod_eq_zero h0) hd_dvd; omega
    · exact h1
  omega

private lemma even_card_divisors_mod_four_eq_three {m : ℕ} (hm4 : m % 4 = 1)
    (hnsq : ¬ IsSquare m) :
    Even (m.divisors.filter fun d ↦ d % 4 = 3).card := by
  have hm0 : m ≠ 0 := by omega
  have hS₃_sub : ∀ d ∈ m.divisors, d % 4 = 3 → (m / d) % 4 = 3 := fun d hd hd3 ↦ by
    have hmul := congrArg (· % 4) (Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1)
    rw [Nat.mul_mod, hd3, hm4] at hmul
    have hlt : (m / d) % 4 < 4 := Nat.mod_lt _ (by decide)
    generalize (m / d) % 4 = r at hlt hmul
    interval_cases r <;> simp at hmul ⊢
  have heq := card_filter_lt_div_eq_gt_div hm0 (fun d ↦ d % 4 = 3) hS₃_sub
  have hpart : m.divisors.filter (fun d ↦ d % 4 = 3) =
      (m.divisors.filter fun d ↦ d % 4 = 3 ∧ d < m / d) ∪
        (m.divisors.filter fun d ↦ d % 4 = 3 ∧ m / d < d) := by
    ext d; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hd, hd3⟩
      have hne : d ≠ m / d := fun heq_d ↦ hnsq ⟨d, by
        calc m = d * (m / d) := (Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1).symm
          _ = d * d := by rw [← heq_d]⟩
      exact (lt_or_gt_of_ne hne).elim (fun h ↦ Or.inl ⟨hd, hd3, h⟩)
        (fun h ↦ Or.inr ⟨hd, hd3, h⟩)
    · rintro (⟨hd, hd3, _⟩ | ⟨hd, hd3, _⟩) <;> exact ⟨hd, hd3⟩
  have hdisj : Disjoint (m.divisors.filter fun d ↦ d % 4 = 3 ∧ d < m / d)
      (m.divisors.filter fun d ↦ d % 4 = 3 ∧ m / d < d) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  rw [hpart, Finset.card_union_of_disjoint hdisj, ← heq, ← two_mul]
  exact even_two_mul _

private lemma card_normShellFinset_odd_re_eq_four_mul {m : ℕ} (hm4 : m % 4 = 1)
    (hnsq : ¬ IsSquare m) :
    ((GaussianInt.normShellFinset m).filter fun z : GaussianInt ↦ Odd z.re.natAbs).card =
      4 * ((Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter
        fun p : ℕ × ℕ ↦ Odd p.1 ∧ Even p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = m).card := by
  let Sgn : Finset (Bool × Bool) := Finset.univ
  rw [show 4 = Sgn.card by decide, ← Finset.card_product]
  symm
  refine Finset.card_nbij'
    (fun q : (Bool × Bool) × (ℕ × ℕ) ↦
      (⟨if q.1.1 then (q.2.1 : ℤ) else -(q.2.1 : ℤ),
        if q.1.2 then (q.2.2 : ℤ) else -(q.2.2 : ℤ)⟩ : GaussianInt))
    (fun z : GaussianInt ↦ ((decide (0 ≤ z.re), decide (0 ≤ z.im)),
      (z.re.natAbs, z.im.natAbs))) ?_ ?_ ?_ ?_
  · rintro ⟨⟨s₁, s₂⟩, ⟨a, b⟩⟩ hq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_Icc] at hq
    obtain ⟨_, ⟨⟨_, _⟩, ⟨_, _⟩⟩, ha_odd, _, hab_eq⟩ := hq
    rw [Finset.mem_coe, Finset.mem_filter, GaussianInt.mem_normShellFinset]
    refine ⟨?_, by cases s₁ <;> simpa using ha_odd⟩
    have hsq : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (m : ℤ) := by exact_mod_cast hab_eq
    rw [Zsqrtd.norm]
    rcases s₁ <;> rcases s₂ <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
      ring_nf at hsq ⊢ <;> exact hsq
  · intro z hz
    rw [Finset.mem_coe, Finset.mem_filter, GaussianInt.mem_normShellFinset] at hz
    have hsq_sum := GaussianInt.natAbs_sq_sum_of_norm_eq hz.1
    have ha_pos : 1 ≤ z.re.natAbs := by
      by_contra h; have ha0 : z.re.natAbs = 0 := by omega
      rw [ha0, zero_pow two_ne_zero, zero_add, sq] at hsq_sum
      exact hnsq ⟨z.im.natAbs, hsq_sum.symm⟩
    have hb_pos : 1 ≤ z.im.natAbs := by
      by_contra h; have hb0 : z.im.natAbs = 0 := by omega
      rw [hb0, zero_pow two_ne_zero, add_zero, sq] at hsq_sum
      exact hnsq ⟨z.re.natAbs, hsq_sum.symm⟩
    have hb_even := even_of_odd_sq_add_sq_mod_four_eq_one hm4 hz.2 hsq_sum
    have ha_le : z.re.natAbs ≤ m :=
      (Nat.le_self_pow two_ne_zero _).trans (hsq_sum ▸ Nat.le_add_right _ _)
    have hb_le : z.im.natAbs ≤ m :=
      (Nat.le_self_pow two_ne_zero _).trans (hsq_sum ▸ Nat.le_add_left _ _)
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le⟩,
        Finset.mem_Icc.mpr ⟨hb_pos, hb_le⟩⟩, hz.2, hb_even, hsq_sum⟩⟩
  · rintro ⟨⟨s₁, s₂⟩, ⟨a, b⟩⟩ hq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_Icc] at hq
    obtain ⟨_, ⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, _⟩ := hq
    have ha1' : 1 ≤ a := ha1
    have hb1' : 1 ≤ b := hb1
    have hane : a ≠ 0 := by omega
    have hbne : b ≠ 0 := by omega
    cases s₁ <;> cases s₂ <;> simp [Int.natAbs_natCast, Int.natAbs_neg, hane, hbne]
  · intro z hz
    rw [Finset.mem_coe, Finset.mem_filter, GaussianInt.mem_normShellFinset] at hz
    have hsq_sum := GaussianInt.natAbs_sq_sum_of_norm_eq hz.1
    have ha0 : z.re ≠ 0 := fun h0 ↦ hnsq ⟨z.im.natAbs, by
      simp [h0, sq] at hsq_sum; exact hsq_sum.symm⟩
    have hb0 : z.im ≠ 0 := fun h0 ↦ hnsq ⟨z.re.natAbs, by
      simp [h0, sq] at hsq_sum; exact hsq_sum.symm⟩
    ext
    · by_cases hre : 0 ≤ z.re
      · simp [hre]
      · have hre' : z.re ≤ 0 := by omega
        simp [hre, Int.ofNat_natAbs_of_nonpos hre']
    · by_cases him : 0 ≤ z.im
      · simp [him]
      · have him' : z.im ≤ 0 := by omega
        simp [him, Int.ofNat_natAbs_of_nonpos him']

/-- For a non-square natural number $m \equiv 1 \pmod 4$, $\tau(m) / 2$ has the same parity as the
number of representations $m = a^2 + b^2$ with $a, b \ge 1$, $a$ odd, and $b$ even. -/
theorem half_sigma_zero_modEq_two_of_mod_four_eq_one {m : ℕ} (hm4 : m % 4 = 1)
    (hnsq : ¬ IsSquare m) :
    σ 0 m / 2 ≡ ((Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter
      fun p : ℕ × ℕ ↦ Odd p.1 ∧ Even p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = m).card [MOD 2] := by
  have hm0 : m ≠ 0 := by omega
  have heven_sigma : Even (σ 0 m) :=
    Nat.not_odd_iff_even.mp (mt (odd_sigma_zero_iff hm0).mp hnsq)
  let S₃ := m.divisors.filter (fun d ↦ d % 4 = 3)
  let S₁ := m.divisors.filter (fun d ↦ d % 4 = 1)
  have hS_disj : Disjoint S₁ S₃ := Finset.disjoint_filter.mpr fun _ _ h1 h3 ↦ by omega
  have hS_union : m.divisors = S₁ ∪ S₃ := by
    ext d; simp only [S₁, S₃, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hd ↦ (mem_divisors_mod_four_of_mod_four_eq_one hm4 hd).elim
      (fun h1 ↦ Or.inl ⟨hd, h1⟩) (fun h3 ↦ Or.inr ⟨hd, h3⟩), fun h ↦ h.elim And.left And.left⟩
  have hsigma_eq : σ 0 m = S₁.card + S₃.card := by
    rw [ArithmeticFunction.sigma_zero_apply, hS_union, Finset.card_union_of_disjoint hS_disj]
  have hchi_eq : GaussianInt.chiFourDivisorSum m = (S₁.card : ℤ) - (S₃.card : ℤ) := by
    rw [GaussianInt.chiFourDivisorSum_eq_sum_χ₄, hS_union, Finset.sum_union hS_disj]
    have hs1 : ∑ d ∈ S₁, ZMod.χ₄ d = ∑ _ ∈ S₁, (1 : ℤ) :=
      Finset.sum_congr rfl fun d hd ↦ ZMod.χ₄_nat_one_mod_four (Finset.mem_filter.mp hd).2
    have hs3 : ∑ d ∈ S₃, ZMod.χ₄ d = ∑ _ ∈ S₃, (-1 : ℤ) :=
      Finset.sum_congr rfl fun d hd ↦ ZMod.χ₄_nat_three_mod_four (Finset.mem_filter.mp hd).2
    rw [hs1, hs3]
    simp [sub_eq_add_neg]
  let P := (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter
    fun p : ℕ × ℕ ↦ Odd p.1 ∧ Even p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = m
  let A := (GaussianInt.normShellFinset m).filter fun z : GaussianInt ↦ Odd z.re.natAbs
  let B := (GaussianInt.normShellFinset m).filter fun z : GaussianInt ↦ Even z.re.natAbs
  have hshell_part : GaussianInt.normShellFinset m = A ∪ B := by
    ext z; simp only [A, B, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hz ↦ (Nat.even_or_odd z.re.natAbs).elim (fun he ↦ Or.inr ⟨hz, he⟩)
      (fun ho ↦ Or.inl ⟨hz, ho⟩), fun h ↦ h.elim And.left And.left⟩
  have hshell_disj : Disjoint A B :=
    Finset.disjoint_filter.mpr fun z _ ho he ↦ Nat.not_even_iff_odd.mpr ho he
  have hAB_card : A.card = B.card := by
    refine Finset.card_nbij' (fun z : GaussianInt ↦ ⟨z.im, z.re⟩)
      (fun z : GaussianInt ↦ ⟨z.im, z.re⟩) ?_ ?_ (fun _ _ ↦ by ext <;> rfl)
      (fun _ _ ↦ by ext <;> rfl)
    · intro z hz
      rw [Finset.mem_coe, Finset.mem_filter, GaussianInt.mem_normShellFinset] at hz ⊢
      exact ⟨by simpa [Zsqrtd.norm, add_comm] using hz.1,
        even_of_odd_sq_add_sq_mod_four_eq_one hm4 hz.2 (GaussianInt.natAbs_sq_sum_of_norm_eq hz.1)⟩
    · intro z hz
      rw [Finset.mem_coe, Finset.mem_filter, GaussianInt.mem_normShellFinset] at hz ⊢
      exact ⟨by simpa [Zsqrtd.norm, add_comm] using hz.1,
        odd_of_even_sq_add_sq_mod_four_eq_one hm4 hz.2 (GaussianInt.natAbs_sq_sum_of_norm_eq hz.1)⟩
  have hAP_card : A.card = 4 * P.card :=
    card_normShellFinset_odd_re_eq_four_mul hm4 hnsq
  have hjac := GaussianInt.card_normShellFinset_eq_four_mul hm0
  have hshell_card : (GaussianInt.normShellFinset m).card = 8 * P.card := by
    rw [hshell_part, Finset.card_union_of_disjoint hshell_disj, ← hAB_card, hAP_card]; omega
  have hchi_P : GaussianInt.chiFourDivisorSum m = 2 * (P.card : ℤ) := by omega
  obtain ⟨k, hk⟩ := even_card_divisors_mod_four_eq_three hm4 hnsq
  obtain ⟨t, ht⟩ := heven_sigma
  have hsig_div : σ 0 m = 2 * (σ 0 m / 2) := by omega
  have hsig_z : (σ 0 m : ℤ) = 2 * ((σ 0 m / 2 : ℕ) : ℤ) := by exact_mod_cast hsig_div
  have h1 : (σ 0 m : ℤ) - GaussianInt.chiFourDivisorSum m = 2 * (S₃.card : ℤ) := by
    rw [hsigma_eq, hchi_eq]; push_cast; ring
  have hS3 : (S₃.card : ℤ) = 2 * (k : ℤ) := by exact_mod_cast hk.trans (two_mul k).symm
  rw [hchi_P, hsig_z, hS3] at h1
  change (σ 0 m / 2) % 2 = P.card % 2; zify; omega

private def modFourTwoQ (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p : ℕ × ℕ ↦ (2 * p.1) ^ 2 + 2 * p.2 ^ 2 = N

private def modFourTwoT (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 N ×ˢ Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
    fun t : ℕ × ℕ × ℕ ↦ Odd t.1 ∧ Odd t.2.1 ∧ Even t.2.2 ∧ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = N

private lemma even_k_sum_modEq_Q_card {N : ℕ} (hN4 : N % 4 = 2) :
    ∑ k ∈ ((Finset.Ico 1 N).filter (fun k ↦ k ^ 2 < N)).filter Even,
      (σ 0 (N - k ^ 2) / 2) ≡ (modFourTwoQ N).card [MOD 2] := by
  let Ke := ((Finset.Ico 1 N).filter (fun k ↦ k ^ 2 < N)).filter Even
  have hterm : ∀ k ∈ Ke, σ 0 (N - k ^ 2) / 2 ≡
      (if IsSquare ((N - k ^ 2) / 2) then 1 else 0) [MOD 2] := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_filter] at hk
    obtain ⟨⟨_, hk_lt⟩, ⟨r, rfl⟩⟩ := hk
    have h4 : (r + r) ^ 2 = 4 * r ^ 2 := by ring
    let u := (N - (r + r) ^ 2) / 2
    have hu_odd : Odd u := by rw [Nat.odd_iff]; omega
    have hu0 : u ≠ 0 := hu_odd.pos.ne'
    have hmul : N - (r + r) ^ 2 = 2 * u := by omega
    have hsig : σ 0 (N - (r + r) ^ 2) = 2 * σ 0 u := by
      rw [hmul, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (Nat.coprime_two_left.mpr hu_odd), show σ 0 2 = 2 by decide]
    have hdiv : σ 0 (N - (r + r) ^ 2) / 2 = σ 0 u := by omega
    rw [hdiv, Nat.ModEq]
    change σ 0 u % 2 = (if IsSquare u then 1 else 0) % 2
    by_cases hsq : IsSquare u
    · simp only [hsq, ↓reduceIte]; exact Nat.odd_iff.mp ((odd_sigma_zero_iff hu0).mpr hsq)
    · simp only [hsq, ↓reduceIte]
      exact Nat.even_iff.mp (Nat.not_odd_iff_even.mp (mt (odd_sigma_zero_iff hu0).mp hsq))
  have hsum1 : ∑ k ∈ Ke, (σ 0 (N - k ^ 2) / 2) ≡
      ∑ k ∈ Ke, (if IsSquare ((N - k ^ 2) / 2) then 1 else 0) [MOD 2] := by
    rw [Nat.ModEq, Finset.sum_nat_mod]; nth_rw 2 [Finset.sum_nat_mod]
    exact congrArg (· % 2) (Finset.sum_congr rfl fun k hk ↦ hterm k hk)
  have hsum2 : ∑ k ∈ Ke, (if IsSquare ((N - k ^ 2) / 2) then 1 else 0) =
      (modFourTwoQ N).card := by
    rw [Finset.sum_boole, Nat.cast_id]
    refine Finset.card_nbij'
      (fun k ↦ (k / 2, Nat.sqrt ((N - k ^ 2) / 2))) (fun p ↦ 2 * p.1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter,
        Finset.mem_Ico] at hk
      obtain ⟨⟨⟨⟨hk1, hkN⟩, hk_lt⟩, ⟨r, hr⟩⟩, ⟨y, hy⟩⟩ := hk
      have hy_sq : y * y = (N - k ^ 2) / 2 := hy.symm
      have hsqrt : Nat.sqrt ((N - k ^ 2) / 2) = y := by rw [← hy_sq, Nat.sqrt_eq]
      dsimp only; rw [hsqrt, show k / 2 = r by omega]
      simp only [modFourTwoQ, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      have hk4 : k ^ 2 = 4 * r ^ 2 := by rw [hr]; ring
      have h2r : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
      have hm2 : 2 * y ^ 2 = N - k ^ 2 := by rw [sq, hy_sq]; omega
      have hy0 : 1 ≤ y := Nat.pos_of_ne_zero fun hyz ↦ by simp [hyz] at hm2; omega
      exact ⟨⟨⟨by omega, by omega⟩, ⟨hy0, (Nat.le_self_pow two_ne_zero y).trans (by omega)⟩⟩,
        by omega⟩
    · rintro ⟨x, y⟩ hp
      simp only [modFourTwoQ, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc] at hp
      obtain ⟨⟨⟨hx1, _⟩, ⟨hy1, _⟩⟩, hxy⟩ := hp
      simp only [Ke, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
      have hy_pos : 0 < 2 * y ^ 2 := by positivity
      have hx2N : 2 * x < N := by
        have : 2 * x ≤ (2 * x) ^ 2 := Nat.le_self_pow two_ne_zero _; omega
      have hsq_lt : (2 * x) ^ 2 < N := by omega
      exact ⟨⟨⟨⟨by omega, hx2N⟩, hsq_lt⟩, ⟨x, by omega⟩⟩, ⟨y, by rw [← sq]; omega⟩⟩
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at hk
      dsimp only; obtain ⟨⟨_, ⟨r, hr⟩⟩, _⟩ := hk; omega
    · rintro ⟨x, y⟩ hp
      simp only [modFourTwoQ, Finset.mem_coe, Finset.mem_filter] at hp
      have heq : (N - (2 * x) ^ 2) / 2 = y ^ 2 := by omega
      simp [heq]
  exact hsum1.trans (hsum2 ▸ Nat.ModEq.refl _)

private lemma odd_k_sum_modEq_T_card {N : ℕ} (hN4 : N % 4 = 2)
    (hnsq : ¬ ∃ a b : ℕ, a ^ 2 + b ^ 2 = N) :
    ∑ k ∈ ((Finset.Ico 1 N).filter (fun k ↦ k ^ 2 < N)).filter Odd,
      (σ 0 (N - k ^ 2) / 2) ≡ (modFourTwoT N).card [MOD 2] := by
  let Ko := ((Finset.Ico 1 N).filter (fun k ↦ k ^ 2 < N)).filter Odd
  let P_of (k : ℕ) := (Finset.Icc 1 (N - k ^ 2) ×ˢ Finset.Icc 1 (N - k ^ 2)).filter
    fun p : ℕ × ℕ ↦ Odd p.1 ∧ Even p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = N - k ^ 2
  have hterm : ∀ k ∈ Ko, σ 0 (N - k ^ 2) / 2 ≡ (P_of k).card [MOD 2] := fun k hk ↦ by
    rw [Finset.mem_filter, Finset.mem_filter] at hk
    obtain ⟨⟨_, hk_lt⟩, ⟨r, rfl⟩⟩ := hk
    have h4 : (2 * r + 1) ^ 2 = 4 * (r ^ 2 + r) + 1 := by ring
    have hm4 : (N - (2 * r + 1) ^ 2) % 4 = 1 := by omega
    exact half_sigma_zero_modEq_two_of_mod_four_eq_one hm4
      (fun ⟨a, ha⟩ ↦ hnsq ⟨2 * r + 1, a, by rw [sq a, ← ha]; omega⟩)
  have hsum1 : ∑ k ∈ Ko, (σ 0 (N - k ^ 2) / 2) ≡ ∑ k ∈ Ko, (P_of k).card [MOD 2] := by
    rw [Nat.ModEq, Finset.sum_nat_mod]; nth_rw 2 [Finset.sum_nat_mod]
    exact congrArg (· % 2) (Finset.sum_congr rfl fun k hk ↦ hterm k hk)
  have hsum2 : ∑ k ∈ Ko, (P_of k).card = (modFourTwoT N).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_nbij'
      (fun x : (k : ℕ) × (ℕ × ℕ) ↦ (x.1, x.2.1, x.2.2))
      (fun t : ℕ × ℕ × ℕ ↦ ⟨t.1, (t.2.1, t.2.2)⟩) ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    · rintro ⟨k, a, b⟩ hx
      simp only [Finset.mem_coe, Finset.mem_sigma, Ko, P_of, Finset.mem_filter,
        Finset.mem_Ico, Finset.mem_product, Finset.mem_Icc] at hx
      obtain ⟨⟨⟨⟨hk1, hkN⟩, hk_lt⟩, hk_odd⟩,
        ⟨⟨⟨ha1, ha_le⟩, ⟨hb1, hb_le⟩⟩, ha_odd, hb_ev, hab⟩⟩ := hx
      simp only [modFourTwoT, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨hk1, hkN.le⟩, ⟨ha1, ha_le.trans (Nat.sub_le _ _)⟩,
        ⟨hb1, hb_le.trans (Nat.sub_le _ _)⟩⟩, hk_odd, ha_odd, hb_ev, by omega⟩
    · rintro ⟨k, a, b⟩ ht
      simp only [modFourTwoT, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc] at ht
      obtain ⟨⟨⟨hk1, _⟩, ⟨ha1, _⟩, ⟨hb1, _⟩⟩, hk_odd, ha_odd, hb_ev, hkab⟩ := ht
      have hk_lt : k ^ 2 < N := by have : 1 ≤ a ^ 2 := Nat.one_le_pow _ _ ha1; omega
      have hkN : k < N := (Nat.le_self_pow two_ne_zero k).trans_lt hk_lt
      have ha_le : a ≤ N - k ^ 2 := (Nat.le_self_pow two_ne_zero a).trans (by omega)
      have hb_le : b ≤ N - k ^ 2 := (Nat.le_self_pow two_ne_zero b).trans (by omega)
      simp only [Finset.mem_coe, Finset.mem_sigma, Ko, P_of, Finset.mem_filter,
        Finset.mem_Ico, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨⟨hk1, hkN⟩, hk_lt⟩, hk_odd⟩, ⟨⟨⟨ha1, ha_le⟩, ⟨hb1, hb_le⟩⟩, ha_odd, hb_ev,
        by omega⟩⟩
  exact hsum1.trans (hsum2 ▸ Nat.ModEq.refl _)

private lemma T_card_modEq_Q_card {N : ℕ} (hN4 : N % 4 = 2) :
    (modFourTwoT N).card ≡ (modFourTwoQ N).card [MOD 2] := by
  let T := modFourTwoT N
  let Td := T.filter fun t ↦ t.1 = t.2.1
  let Tlt := T.filter fun t ↦ t.1 < t.2.1
  let Tgt := T.filter fun t ↦ t.2.1 < t.1
  have hT_part : T = Td ∪ (Tlt ∪ Tgt) := by
    ext ⟨k, a, b⟩; simp only [Td, Tlt, Tgt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ht
      rcases lt_trichotomy k a with h | h | h
      · exact Or.inr (Or.inl ⟨ht, h⟩)
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr (Or.inr ⟨ht, h⟩)
    · rintro (⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
  have hdisj1 : Disjoint Td (Tlt ∪ Tgt) := Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega,
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega⟩
  have hdisj2 : Disjoint Tlt Tgt := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hlt_gt : Tlt.card = Tgt.card := by
    refine Finset.card_nbij' (fun t ↦ (t.2.1, t.1, t.2.2)) (fun t ↦ (t.2.1, t.1, t.2.2))
      ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    · rintro ⟨k, a, b⟩ ht
      simp only [Tlt, Tgt, T, modFourTwoT, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc] at ht ⊢
      obtain ⟨⟨⟨hk, ha, hb⟩, hko, hao, hbe, hsum⟩, hlt⟩ := ht
      exact ⟨⟨⟨ha, hk, hb⟩, hao, hko, hbe, by linarith⟩, hlt⟩
    · rintro ⟨k, a, b⟩ ht
      simp only [Tlt, Tgt, T, modFourTwoT, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc] at ht ⊢
      obtain ⟨⟨⟨hk, ha, hb⟩, hko, hao, hbe, hsum⟩, hgt⟩ := ht
      exact ⟨⟨⟨ha, hk, hb⟩, hao, hko, hbe, by linarith⟩, hgt⟩
  have hTd_Q : Td.card = (modFourTwoQ N).card := by
    refine Finset.card_nbij' (fun t ↦ (t.2.2 / 2, t.1)) (fun p ↦ (p.2, p.2, 2 * p.1))
      ?_ ?_ ?_ ?_
    · rintro ⟨k, a, b⟩ ht
      simp only [Td, T, modFourTwoT, modFourTwoQ, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_product, Finset.mem_Icc] at ht ⊢
      obtain ⟨⟨⟨⟨hk1, hkN⟩, _, ⟨hb1, hbN⟩⟩, _, _, ⟨r, hr⟩, hsum⟩, heq⟩ := ht
      have hr_div : b / 2 = r := by omega
      rw [hr_div]
      exact ⟨⟨⟨by omega, by omega⟩, ⟨hk1, hkN⟩⟩, by rw [← heq] at hsum; nlinarith⟩
    · rintro ⟨x, y⟩ hp
      simp only [modFourTwoQ, Td, T, modFourTwoT, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_product, Finset.mem_Icc] at hp ⊢
      obtain ⟨⟨⟨hx1, hxN⟩, ⟨hy1, hyN⟩⟩, hsum⟩ := hp
      have hy_odd : Odd y := (Nat.even_or_odd y).resolve_left fun ⟨r, hr⟩ ↦ by
        rw [hr] at hsum
        have h4 : (2 * x) ^ 2 + 2 * (r + r) ^ 2 = 4 * (x ^ 2 + 2 * r ^ 2) := by ring
        omega
      have hx2N : 2 * x ≤ N := (Nat.le_self_pow two_ne_zero (2 * x)).trans (by omega)
      exact ⟨⟨⟨⟨hy1, hyN⟩, ⟨hy1, hyN⟩, ⟨by omega, hx2N⟩⟩, hy_odd, hy_odd, ⟨x, by omega⟩,
        by nlinarith⟩, trivial⟩
    · rintro ⟨k, a, b⟩ ht
      simp only [Td, T, modFourTwoT, Finset.mem_coe, Finset.mem_filter] at ht
      obtain ⟨⟨_, _, _, ⟨r, hr⟩, _⟩, heq⟩ := ht
      ext <;> simp <;> omega
    · rintro ⟨x, y⟩ _; simp
  rw [show modFourTwoT N = T from rfl, hT_part, Finset.card_union_of_disjoint hdisj1,
    Finset.card_union_of_disjoint hdisj2, ← hlt_gt, ← two_mul, hTd_Q, Nat.ModEq]
  omega

/-- If $N \equiv 2 \pmod 4$ is not a sum of two squares, then
$4 \mid \sum_{1 \le k,\, k^2 < N} \tau(N - k^2)$. -/
theorem four_dvd_sum_sigma_zero_sub_sq_of_mod_four_eq_two {N : ℕ} (hN4 : N % 4 = 2)
    (hnsq : ¬ ∃ a b : ℕ, a ^ 2 + b ^ 2 = N) :
    4 ∣ ∑ k ∈ (Finset.Ico 1 N).filter (fun k ↦ k ^ 2 < N), σ 0 (N - k ^ 2) := by
  let K := (Finset.Ico 1 N).filter (fun k ↦ k ^ 2 < N)
  let Ke := K.filter Even
  let Ko := K.filter Odd
  have hK_part : K = Ke ∪ Ko := by
    ext k; simp only [Ke, Ko, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hk ↦ (Nat.even_or_odd k).elim (fun he ↦ Or.inl ⟨hk, he⟩)
      (fun ho ↦ Or.inr ⟨hk, ho⟩), fun h ↦ h.elim And.left And.left⟩
  have hK_disj : Disjoint Ke Ko :=
    Finset.disjoint_filter.mpr fun _ _ he ho ↦ Nat.not_even_iff_odd.mpr ho he
  have hK_even_sigma : ∀ k ∈ K, Even (σ 0 (N - k ^ 2)) := by
    intro k hk
    have hk_lt : k ^ 2 < N := (Finset.mem_filter.mp hk).2
    have hm0 : N - k ^ 2 ≠ 0 := by omega
    rw [← Nat.not_odd_iff_even, odd_sigma_zero_iff hm0]
    rintro ⟨a, ha⟩
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have h4 : (r + r) ^ 2 = 4 * r ^ 2 := by ring
      have ha4 : a * a % 4 = (a % 4) * (a % 4) % 4 := Nat.mul_mod a a 4
      have ha_lt : a % 4 < 4 := Nat.mod_lt a (by decide)
      generalize a % 4 = rem at ha_lt ha4; interval_cases rem <;> omega
    · exact hnsq ⟨2 * r + 1, a, by rw [sq a, ← ha]; omega⟩
  have hsum_twice : ∑ k ∈ K, σ 0 (N - k ^ 2) = 2 * ∑ k ∈ K, (σ 0 (N - k ^ 2) / 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨t, ht⟩ := hK_even_sigma k hk; omega
  rw [hsum_twice]
  suffices h2 : 2 ∣ ∑ k ∈ K, (σ 0 (N - k ^ 2) / 2) by obtain ⟨m, hm⟩ := h2; exact ⟨m, by omega⟩
  rw [hK_part, Finset.sum_union hK_disj]
  have hcomb := (even_k_sum_modEq_Q_card hN4).add
    ((odd_k_sum_modEq_T_card hN4 hnsq).trans (T_card_modEq_Q_card hN4))
  dsimp only [Ke, Ko, K]; rw [Nat.ModEq] at hcomb; omega

/-- Non-vacuity witness: $6 \equiv 2 \pmod 4$ is not a sum of two squares, and
$4 \mid \sum_{1 \le k,\, k^2 < 6} \tau(6 - k^2)$. -/
theorem four_dvd_sum_sigma_zero_sub_sq_six :
    4 ∣ ∑ k ∈ (Finset.Ico 1 6).filter (fun k ↦ k ^ 2 < 6), σ 0 (6 - k ^ 2) := by
  refine four_dvd_sum_sigma_zero_sub_sq_of_mod_four_eq_two (by decide) ?_
  rintro ⟨a, b, hab⟩
  have ha : a < 3 := by nlinarith
  have hb : b < 3 := by nlinarith
  interval_cases a <;> interval_cases b <;> omega

/-- Non-vacuity witness: $14 \equiv 2 \pmod 4$ is not a sum of two squares, and
$4 \mid \sum_{1 \le k,\, k^2 < 14} \tau(14 - k^2)$. -/
theorem four_dvd_sum_sigma_zero_sub_sq_fourteen :
    4 ∣ ∑ k ∈ (Finset.Ico 1 14).filter (fun k ↦ k ^ 2 < 14), σ 0 (14 - k ^ 2) := by
  refine four_dvd_sum_sigma_zero_sub_sq_of_mod_four_eq_two (by decide) ?_
  rintro ⟨a, b, hab⟩
  have ha : a < 4 := by nlinarith
  have hb : b < 4 := by nlinarith
  interval_cases a <;> interval_cases b <;> omega

end Nat
