module

public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.RingTheory.Radical.NatInt

/-!
# Primorials and the Jacobsthal Function

This module develops the zero-indexed primorial product `Nat.primorialProd` and the Jacobsthal
function `Nat.jacobsthal` on the natural numbers, together with their divisibility, totient,
Chinese Remainder Theorem monotonicity, radical invariance, and small-primorial exact evaluations.

## Main declarations

- `Nat.primorialProd`: product $\prod_{i < r} p_i$ of the first $r$ primes, with squarefreeness,
  prime-factorization, totient, distinct-prime-factor count $\omega(\cdot)$, lower bounds via
  $\omega(n)$, and exact evaluations up to $r = 9$.
- `Nat.jacobsthal`: the Jacobsthal function $j(n)$ defined for $n \ge 1$ as the least
  $L \in \mathbb{N}$ such that every $L$ consecutive integers contain an integer coprime to $n$
  (and $0$ at $n = 0$).
- `Nat.jacobsthal_le_iff_forall_nat`, `Nat.jacobsthal_le_iff_forall_int`,
  `Nat.exists_consecutive_nat_not_coprime_of_lt_jacobsthal`,
  `Nat.exists_consecutive_int_not_coprime`: equivalences over $\mathbb{N}$ and $\mathbb{Z}$ and
  maximal non-coprime gap witnesses of length $j(n) - 1$.
- `Nat.jacobsthal_mono_dvd`, `Nat.jacobsthal_radical`, `Nat.jacobsthal_prime_pow`,
  `Nat.jacobsthal_two_mul_le`, `Nat.jacobsthal_lt_mul_prime`,
  `Nat.strictMono_jacobsthal_primorialProd`: divisibility monotonicity, radical invariance, prime
  powers, parity doubling, CRT strict increase on multiplying by a fresh prime, and strict
  monotonicity along primorials.
- `Nat.jacobsthal_two`, `Nat.jacobsthal_six`, `Nat.jacobsthal_thirty`,
  `Nat.jacobsthal_two_hundred_ten`, `Nat.jacobsthal_two_thousand_three_hundred_ten`,
  `Nat.jacobsthal_thirty_thousand_thirty`: exact evaluations $j(2) = 2$, $j(6) = 4$, $j(30) = 6$,
  $j(210) = 10$, $j(2310) = 14$, and $j(30030) = 22$.

## References

* Grace Natalie Jaffe, *Denominators in the Farey Sequence, the Stern Sequence, and the
  Frobenius Problem with Relatively Prime Multipliers*, arXiv:2610.17267 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Finset

open scoped ArithmeticFunction.omega

namespace Nat

/-! ### Primorial products -/

/-- The product $\prod_{i < r} p_i$ of the first $r$ primes, zero-indexed via
`Nat.nth Nat.Prime`. -/
noncomputable def primorialProd (r : ℕ) : ℕ :=
  ∏ i ∈ Finset.range r, Nat.nth Nat.Prime i

/-- Definitional formula for `Nat.primorialProd`. -/
theorem primorialProd_def (r : ℕ) :
    primorialProd r = ∏ i ∈ Finset.range r, Nat.nth Nat.Prime i :=
  rfl

/-- Empty primorial `primorialProd 0 = 1`. -/
@[simp, grind =]
theorem primorialProd_zero : primorialProd 0 = 1 := by
  simp [primorialProd_def]

/-- Step recurrence `primorialProd (r + 1) = primorialProd r * Nat.nth Nat.Prime r`. -/
theorem primorialProd_succ (r : ℕ) :
    primorialProd (r + 1) = primorialProd r * Nat.nth Nat.Prime r := by
  rw [primorialProd_def, primorialProd_def, Finset.prod_range_succ]

private lemma prime_nth_prime (i : ℕ) : (Nat.nth Nat.Prime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private lemma strictMono_nth_prime : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

/-- Positivity of `Nat.primorialProd` for every $r \in \mathbb{N}$. -/
theorem primorialProd_pos (r : ℕ) : 0 < primorialProd r := by
  rw [primorialProd_def]
  exact Finset.prod_pos fun i _ ↦ (prime_nth_prime i).pos

/-- Nonvanishing of `Nat.primorialProd` for every $r \in \mathbb{N}$. -/
theorem primorialProd_ne_zero (r : ℕ) : primorialProd r ≠ 0 :=
  (primorialProd_pos r).ne'

/-- Strict monotonicity of `Nat.primorialProd`. -/
theorem strictMono_primorialProd : StrictMono primorialProd := by
  refine strictMono_nat_of_lt_succ fun r ↦ ?_
  rw [primorialProd_succ]
  exact lt_mul_of_one_lt_right (primorialProd_pos r) (prime_nth_prime r).one_lt

private lemma coprime_primorialProd_nth_prime (r : ℕ) :
    Nat.Coprime (primorialProd r) (Nat.nth Nat.Prime r) := by
  rw [primorialProd_def]
  refine Nat.Coprime.prod_left fun i hi ↦ ?_
  have hne : Nat.nth Nat.Prime i ≠ Nat.nth Nat.Prime r :=
    strictMono_nth_prime.injective.ne (Finset.mem_range.mp hi).ne
  exact (Nat.coprime_primes (prime_nth_prime i) (prime_nth_prime r)).mpr hne

/-- Every primorial `Nat.primorialProd r` is squarefree. -/
theorem squarefree_primorialProd (r : ℕ) : Squarefree (primorialProd r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [primorialProd_succ, Nat.squarefree_mul (coprime_primorialProd_nth_prime r)]
    exact ⟨ih, (prime_nth_prime r).squarefree⟩

/-- A prime $p$ divides `Nat.primorialProd r` if and only if $p = p_i$ for some $i < r$. -/
theorem prime_dvd_primorialProd_iff {p r : ℕ} (hp : p.Prime) :
    p ∣ primorialProd r ↔ ∃ i < r, p = Nat.nth Nat.Prime i := by
  rw [primorialProd_def, hp.prime.dvd_finsetProd_iff]
  refine exists_congr fun i ↦ ?_
  simp only [Finset.mem_range]
  exact and_congr_right fun _ ↦ Nat.prime_dvd_prime_iff_eq hp (prime_nth_prime i)

/-- Every prime $p_i$ with $i < r$ divides `Nat.primorialProd r`. -/
theorem nth_prime_dvd_primorialProd {i r : ℕ} (hi : i < r) :
    Nat.nth Nat.Prime i ∣ primorialProd r :=
  (prime_dvd_primorialProd_iff (prime_nth_prime i)).mpr ⟨i, hi, rfl⟩

/-- The number of distinct prime factors of `primorialProd r` is `r`. -/
@[simp, grind =]
theorem cardDistinctFactors_primorialProd (r : ℕ) : ω (primorialProd r) = r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [primorialProd_succ, ArithmeticFunction.cardDistinctFactors_mul
        (coprime_primorialProd_nth_prime r),
      ih, ArithmeticFunction.cardDistinctFactors_apply_prime (prime_nth_prime r)]

/-- Euler totient formula for `Nat.primorialProd r`. -/
theorem totient_primorialProd (r : ℕ) :
    (primorialProd r).totient = ∏ i ∈ Finset.range r, (Nat.nth Nat.Prime i - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [primorialProd_succ, Nat.totient_mul (coprime_primorialProd_nth_prime r), ih,
      Nat.totient_prime (prime_nth_prime r), Finset.prod_range_succ]

/-- For $k \le \omega(n)$, `primorialProd k` is at most the radical product $\prod_{p \mid n} p$. -/
theorem primorialProd_le_prod_primeFactors {n k : ℕ} (hk : k ≤ ω n) :
    primorialProd k ≤ ∏ p ∈ n.primeFactors, p := by
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors] at hk
  let s := n.primeFactors
  let f := s.orderEmbOfFin rfl
  have hnth : ∀ j : Fin s.card, Nat.nth Nat.Prime j.val ≤ f j := by
    rintro ⟨j, hj⟩
    induction j with
    | zero =>
      rw [Nat.nth_prime_zero_eq_two]
      exact (Nat.prime_of_mem_primeFactors (s.orderEmbOfFin_mem rfl ⟨0, hj⟩)).two_le
    | succ j ih =>
      have hj' : j < s.card := Nat.lt_of_succ_lt hj
      have hlt : Nat.nth Nat.Prime j < f ⟨j + 1, hj⟩ :=
        lt_of_le_of_lt (ih hj') (f.strictMono (Nat.lt_succ_self j))
      have hp : (f ⟨j + 1, hj⟩).Prime :=
        Nat.prime_of_mem_primeFactors (s.orderEmbOfFin_mem rfl ⟨j + 1, hj⟩)
      exact (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hp).mpr hlt
  have hprod_eq : primorialProd k = ∏ j : Fin k, Nat.nth Nat.Prime j.val := by
    rw [primorialProd_def, ← Fin.prod_univ_eq_prod_range]
  have hle_emb : ∏ j : Fin k, Nat.nth Nat.Prime j.val ≤ ∏ j : Fin k, f (Fin.castLE hk j) := by
    gcongr with j
    exact hnth (Fin.castLE hk j)
  have hsub :
      ∏ j : Fin k, f (Fin.castLE hk j) ≤ ∏ j : Fin s.card, f j := by
    have himg : (Finset.univ : Finset (Fin k)).image (Fin.castLE hk) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hinj : Function.Injective (Fin.castLE hk) := Fin.castLE_injective hk
    rw [← Finset.prod_image (f := f) fun _ _ _ _ h ↦ hinj h]
    exact Finset.prod_le_prod_of_subset_of_one_le himg fun j _ _ ↦
      (Nat.prime_of_mem_primeFactors (s.orderEmbOfFin_mem rfl j)).pos
  have hfull : ∏ j : Fin s.card, f j = ∏ p ∈ n.primeFactors, p := by
    change ∏ j : Fin s.card, f j = ∏ p ∈ s, p
    conv_rhs => rw [← Finset.map_orderEmbOfFin_univ s rfl, Finset.prod_map]
    rfl
  exact hprod_eq ▸ (hle_emb.trans (hsub.trans hfull.le))

/-- If $1 \le n$ and $k \le \omega(n)$, then `primorialProd k ≤ n`. -/
theorem primorialProd_le_of_cardDistinctFactors_le {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ ω n) :
    primorialProd k ≤ n :=
  (primorialProd_le_prod_primeFactors hk).trans (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))

/-- If $1 \le n$ and $n < \mathrm{primorialProd}\ r$, then $\omega(n) < r$. -/
theorem cardDistinctFactors_lt_of_lt_primorialProd {n r : ℕ} (hn : 1 ≤ n)
    (hlt : n < primorialProd r) : ω n < r := by
  by_contra! hle
  exact (primorialProd_le_of_cardDistinctFactors_le hn hle).not_gt hlt

private lemma nth_prime_five : Nat.nth Nat.Prime 5 = 13 := by
  have hcount : Nat.count Nat.Prime 13 = 5 := by decide
  rw [← hcount]
  exact Nat.nth_count (by decide)

private lemma nth_prime_six : Nat.nth Nat.Prime 6 = 17 := by
  have hcount : Nat.count Nat.Prime 17 = 6 := by decide
  rw [← hcount]
  exact Nat.nth_count (by decide)

private lemma nth_prime_seven : Nat.nth Nat.Prime 7 = 19 := by
  have hcount : Nat.count Nat.Prime 19 = 7 := by decide
  rw [← hcount]
  exact Nat.nth_count (by decide)

private lemma nth_prime_eight : Nat.nth Nat.Prime 8 = 23 := by
  have hcount : Nat.count Nat.Prime 23 = 8 := by decide
  rw [← hcount]
  exact Nat.nth_count (by decide)

/-- Concrete evaluation `primorialProd 1 = 2`. -/
theorem primorialProd_one : primorialProd 1 = 2 := by
  rw [primorialProd_succ, primorialProd_zero, Nat.nth_prime_zero_eq_two, one_mul]

/-- Concrete evaluation `primorialProd 2 = 6`. -/
theorem primorialProd_two : primorialProd 2 = 6 := by
  rw [primorialProd_succ, primorialProd_one, Nat.nth_prime_one_eq_three]

/-- Concrete evaluation `primorialProd 3 = 30`. -/
theorem primorialProd_three : primorialProd 3 = 30 := by
  rw [primorialProd_succ, primorialProd_two, Nat.nth_prime_two_eq_five]

/-- Concrete evaluation `primorialProd 4 = 210`. -/
theorem primorialProd_four : primorialProd 4 = 210 := by
  rw [primorialProd_succ, primorialProd_three, Nat.nth_prime_three_eq_seven]

/-- Concrete evaluation `primorialProd 5 = 2310`. -/
theorem primorialProd_five : primorialProd 5 = 2310 := by
  rw [primorialProd_succ, primorialProd_four, Nat.nth_prime_four_eq_eleven]

/-- Concrete evaluation `primorialProd 6 = 30030`. -/
theorem primorialProd_six : primorialProd 6 = 30030 := by
  rw [primorialProd_succ, primorialProd_five, nth_prime_five]

/-- Concrete evaluation `primorialProd 7 = 510510`. -/
theorem primorialProd_seven : primorialProd 7 = 510510 := by
  rw [primorialProd_succ, primorialProd_six, nth_prime_six]

/-- Concrete evaluation `primorialProd 8 = 9699690`. -/
theorem primorialProd_eight : primorialProd 8 = 9699690 := by
  rw [primorialProd_succ, primorialProd_seven, nth_prime_seven]

/-- Concrete evaluation `primorialProd 9 = 223092870`. -/
theorem primorialProd_nine : primorialProd 9 = 223092870 := by
  rw [primorialProd_succ, primorialProd_eight, nth_prime_eight]

/-! ### The Jacobsthal function -/

private lemma forall_nat_coprime_self {n : ℕ} (hn : 1 ≤ n) :
    ∀ a < n, ∃ i < n, Nat.Coprime (a + i) n := by
  intro a ha
  rcases eq_or_lt_of_le hn with rfl | hn2
  · exact ⟨0, by omega, by simp⟩
  · by_cases ha0 : a = 0
    · exact ⟨1, by omega, by simp [ha0]⟩
    · by_cases ha1 : a = 1
      · exact ⟨0, by omega, by simp [ha1]⟩
      · refine ⟨n + 1 - a, by omega, ?_⟩
        have hsum : a + (n + 1 - a) = n + 1 := by omega
        rw [hsum]
        exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left n)

/-- For every positive natural number $n$, every residue class $a < n$ admits an offset $i < n$
with $a + i$ coprime to $n$. -/
theorem exists_jacobsthal_bound (n : ℕ) (hn : 1 ≤ n) :
    ∃ L : ℕ, ∀ a < n, ∃ i < L, Nat.Coprime (a + i) n :=
  ⟨n, forall_nat_coprime_self hn⟩

/-- The Jacobsthal function $j(n)$: for $n \ge 1$, the least $L \in \mathbb{N}$ such that every
block of $L$ consecutive integers contains an integer coprime to $n$; extended by $0$ at
$n = 0$. -/
def jacobsthal (n : ℕ) : ℕ :=
  if h : 1 ≤ n then Nat.find (exists_jacobsthal_bound n h) else 0

/-- Definitional formula for `Nat.jacobsthal`. -/
theorem jacobsthal_def (n : ℕ) :
    jacobsthal n = if h : 1 ≤ n then Nat.find (exists_jacobsthal_bound n h) else 0 :=
  rfl

/-- Boundary value `jacobsthal 0 = 0`. -/
@[simp, grind =]
theorem jacobsthal_zero : jacobsthal 0 = 0 := by
  simp [jacobsthal_def]

private lemma coprime_add_mod_iff {a i n : ℕ} :
    Nat.Coprime (a + i) n ↔ Nat.Coprime (a % n + i) n := by
  have hmod : a + i ≡ a % n + i [MOD n] := (Nat.mod_modEq a n).symm.add_right i
  simp only [Nat.Coprime, hmod.gcd_eq]

private lemma forall_nat_coprime_iff_lt {n L : ℕ} (hn : 1 ≤ n) :
    (∀ a : ℕ, ∃ i < L, Nat.Coprime (a + i) n) ↔
      ∀ a < n, ∃ i < L, Nat.Coprime (a + i) n := by
  refine ⟨fun h a _ ↦ h a, fun h a ↦ ?_⟩
  obtain ⟨i, hi, hcop⟩ := h (a % n) (Nat.mod_lt a hn)
  exact ⟨i, hi, coprime_add_mod_iff.mpr hcop⟩

/-- Universal characterization of `jacobsthal n ≤ L` over all natural-number starting points. -/
theorem jacobsthal_le_iff_forall_nat {n L : ℕ} (hn : 1 ≤ n) :
    jacobsthal n ≤ L ↔ ∀ a : ℕ, ∃ i < L, Nat.Coprime (a + i) n := by
  rw [jacobsthal_def, dite_eq_left hn, forall_nat_coprime_iff_lt hn]
  constructor
  · intro hle a ha
    obtain ⟨i, hi, hcop⟩ := Nat.find_spec (exists_jacobsthal_bound n hn) a ha
    exact ⟨i, lt_of_lt_of_le hi hle, hcop⟩
  · intro hL
    exact Nat.find_min' (exists_jacobsthal_bound n hn) hL

/-- Positivity of `Nat.jacobsthal n` for every $n \ge 1$. -/
theorem jacobsthal_pos {n : ℕ} (hn : 1 ≤ n) : 0 < jacobsthal n := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  have hle : jacobsthal n ≤ 0 := h0.le
  obtain ⟨i, hi, _⟩ := (jacobsthal_le_iff_forall_nat hn).mp hle 0
  omega

/-- Base value `jacobsthal 1 = 1`. -/
@[simp, grind =]
theorem jacobsthal_one : jacobsthal 1 = 1 := by
  refine le_antisymm ?_ (jacobsthal_pos le_rfl)
  exact (jacobsthal_le_iff_forall_nat le_rfl).mpr fun a ↦ ⟨0, Nat.zero_lt_one, by simp⟩

/-- Lower bound `2 ≤ jacobsthal n` for every $n \ge 2$. -/
theorem two_le_jacobsthal {n : ℕ} (hn : 2 ≤ n) : 2 ≤ jacobsthal n := by
  by_contra! hlt
  have hle : jacobsthal n ≤ 1 := by omega
  obtain ⟨i, hi, hcop⟩ := (jacobsthal_le_iff_forall_nat (by omega)).mp hle 0
  have hi0 : i = 0 := by omega
  rw [hi0, add_zero, Nat.coprime_zero_left] at hcop
  omega

/-- Trivial upper bound `jacobsthal n ≤ n` for all $n \in \mathbb{N}$. -/
theorem jacobsthal_le_self (n : ℕ) : jacobsthal n ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [jacobsthal_le_iff_forall_nat hn, forall_nat_coprime_iff_lt hn]
    exact forall_nat_coprime_self hn

private lemma int_gcd_add_natCast_eq {a : ℤ} {n i : ℕ} (hn : 1 ≤ n) :
    Int.gcd (a + (i : ℤ)) (n : ℤ) = Nat.gcd ((a % (n : ℤ)).toNat + i) n := by
  have hn0 : (0 : ℤ) < n := Int.natCast_pos.mpr hn
  have hmod_nonneg : 0 ≤ a % (n : ℤ) := Int.emod_nonneg a hn0.ne'
  set r : ℕ := (a % (n : ℤ)).toNat
  have hr : (r : ℤ) = a % (n : ℤ) := Int.toNat_of_nonneg hmod_nonneg
  have hdiv : a = (n : ℤ) * (a / (n : ℤ)) + (r : ℤ) := by
    rw [hr, Int.mul_ediv_add_emod]
  have hadd : a + (i : ℤ) = ((r + i : ℕ) : ℤ) + (a / (n : ℤ)) * (n : ℤ) := by
    push_cast
    linarith
  rw [hadd, Int.gcd_add_mul_right_left, Int.gcd_natCast_natCast]

/-- Universal characterization of `jacobsthal n ≤ L` over all integer starting points. -/
theorem jacobsthal_le_iff_forall_int {n L : ℕ} (hn : 1 ≤ n) :
    jacobsthal n ≤ L ↔ ∀ a : ℤ, ∃ i < L, Int.gcd (a + i) n = 1 := by
  rw [jacobsthal_le_iff_forall_nat hn]
  constructor
  · intro h a
    obtain ⟨i, hi, hcop⟩ := h (a % (n : ℤ)).toNat
    refine ⟨i, hi, ?_⟩
    rw [int_gcd_add_natCast_eq hn]
    exact hcop
  · intro h a
    obtain ⟨i, hi, hgcd⟩ := h (a : ℤ)
    refine ⟨i, hi, ?_⟩
    rw [← Int.natCast_add, Int.gcd_natCast_natCast] at hgcd
    exact hgcd

/-- Existence of `jacobsthal n - 1` consecutive natural numbers none of which is coprime to `n`. -/
theorem exists_consecutive_nat_not_coprime_of_lt_jacobsthal {n : ℕ} (hn : 1 ≤ n) :
    ∃ a : ℕ, ∀ i < jacobsthal n - 1, ¬ Nat.Coprime (a + i) n := by
  have hpos : 0 < jacobsthal n := jacobsthal_pos hn
  have hnot : ¬ jacobsthal n ≤ jacobsthal n - 1 := by omega
  rw [jacobsthal_le_iff_forall_nat hn] at hnot
  push Not at hnot
  exact hnot

/-- Existence of `jacobsthal n - 1` consecutive integers none of which is coprime to `n`. -/
theorem exists_consecutive_int_not_coprime {n : ℕ} (hn : 1 ≤ n) :
    ∃ a : ℤ, ∀ i < jacobsthal n - 1, Int.gcd (a + i) n ≠ 1 := by
  obtain ⟨a, ha⟩ := exists_consecutive_nat_not_coprime_of_lt_jacobsthal hn
  refine ⟨(a : ℤ), fun i hi hgcd ↦ ha i hi ?_⟩
  rwa [← Int.natCast_add, Int.gcd_natCast_natCast] at hgcd

/-- Divisibility monotonicity of `Nat.jacobsthal` on positive integers. -/
theorem jacobsthal_mono_dvd {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hdvd : d ∣ n) :
    jacobsthal d ≤ jacobsthal n := by
  rw [jacobsthal_le_iff_forall_nat hd]
  intro a
  obtain ⟨i, hi, hcop⟩ := (jacobsthal_le_iff_forall_nat hn).mp le_rfl a
  exact ⟨i, hi, hcop.coprime_dvd_right hdvd⟩

/-- Radical invariance of `Nat.jacobsthal`: $j(\mathrm{rad}(n)) = j(n)$ for all $n \ge 1$. -/
theorem jacobsthal_radical {n : ℕ} (hn : 1 ≤ n) :
    jacobsthal (UniqueFactorizationMonoid.radical n) = jacobsthal n := by
  refine le_antisymm ?_ ?_
  · exact jacobsthal_mono_dvd (Nat.radical_pos n) hn UniqueFactorizationMonoid.radical_dvd_self
  · rw [jacobsthal_le_iff_forall_nat hn]
    intro a
    obtain ⟨i, hi, hcop⟩ := (jacobsthal_le_iff_forall_nat (Nat.radical_pos n)).mp le_rfl a
    exact ⟨i, hi, (hcop.pow_right n).coprime_dvd_right (Nat.dvd_radical_pow_self (by omega))⟩

/-- Exact value `jacobsthal (p ^ k) = 2` for every prime $p$ and exponent $k \ge 1$. -/
theorem jacobsthal_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    jacobsthal (p ^ k) = 2 := by
  have hpos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  have hk0 : k ≠ 0 := by omega
  have htwo : 2 ≤ p ^ k := hp.two_le.trans (Nat.le_self_pow hk0 p)
  refine le_antisymm ?_ (two_le_jacobsthal htwo)
  rw [jacobsthal_le_iff_forall_nat hpos]
  intro a
  by_cases hpa : p ∣ a
  · refine ⟨1, by omega, ?_⟩
    refine (Nat.coprime_pow_right_iff hk (a + 1) p).mpr ?_
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hpa1
    exact hp.not_dvd_one ((Nat.dvd_add_right hpa).mp hpa1)
  · exact ⟨0, by omega, (Nat.coprime_pow_right_iff hk (a + 0) p).mpr
      (hp.coprime_iff_not_dvd.mpr hpa).symm⟩

/-- Doubling bound `jacobsthal (2 * m) ≤ 2 * jacobsthal m` for every odd $m \ge 1$. -/
theorem jacobsthal_two_mul_le {m : ℕ} (hm : 1 ≤ m) (hodd : ¬ 2 ∣ m) :
    jacobsthal (2 * m) ≤ 2 * jacobsthal m := by
  have h2m : 1 ≤ 2 * m := by omega
  have hcop2m : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr hodd
  rw [jacobsthal_le_iff_forall_nat h2m]
  intro a
  set b : ℕ := if 2 ∣ a then a + 1 else a
  have hb_odd : ¬ 2 ∣ b := by
    dsimp only [b]
    split_ifs with h2a <;> omega
  have hbm_even : 2 ∣ b + m := by omega
  obtain ⟨k, hk, hcopk⟩ :=
    (jacobsthal_le_iff_forall_nat hm).mp le_rfl ((b + m) / 2)
  have hmul : 2 * ((b + m) / 2 + k) = b + 2 * k + m := by omega
  have hcop_mul : Nat.Coprime (2 * ((b + m) / 2 + k)) m := hcop2m.mul_left hcopk
  rw [hmul, Nat.coprime_add_self_left] at hcop_mul
  have hodd_bk : ¬ 2 ∣ b + 2 * k := by omega
  have hcop_two : Nat.Coprime (b + 2 * k) 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hodd_bk).symm
  refine ⟨b - a + 2 * k, ?_, ?_⟩
  · dsimp only [b]
    split_ifs <;> omega
  · have hsum : a + (b - a + 2 * k) = b + 2 * k := by
      dsimp only [b]
      split_ifs <;> omega
    rw [hsum]
    exact hcop_two.mul_right hcop_mul

/-- Strict increase of the Jacobsthal function when multiplying $m \ge 1$ by an unused prime $p$. -/
theorem jacobsthal_lt_mul_prime {m p : ℕ} (hm : 1 ≤ m) (hp : p.Prime) (hndvd : ¬ p ∣ m) :
    jacobsthal m + 1 ≤ jacobsthal (p * m) := by
  set L : ℕ := jacobsthal m
  have hLpos : 1 ≤ L := jacobsthal_pos hm
  have hpm_pos : 1 ≤ p * m := Nat.succ_le_of_lt (Nat.mul_pos hp.pos hm)
  obtain ⟨a, ha⟩ := exists_consecutive_nat_not_coprime_of_lt_jacobsthal hm
  have hcop_pm : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hndvd
  set b : ℕ := p * L - (L - 1)
  obtain ⟨x, hxp, hxm⟩ := Nat.chineseRemainder hcop_pm b a
  by_contra! hlt
  have hle : jacobsthal (p * m) ≤ L := by omega
  obtain ⟨i, hi, hcop⟩ := (jacobsthal_le_iff_forall_nat hpm_pos).mp hle x
  rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hi) with hilt | rfl
  · have hmod : x + i ≡ a + i [MOD m] := hxm.add_right i
    have hcop_m : Nat.Coprime (x + i) m := hcop.coprime_dvd_right (dvd_mul_left m p)
    have hcop_a : Nat.Coprime (a + i) m := by
      simpa only [Nat.Coprime, hmod.gcd_eq] using hcop_m
    exact ha i hilt hcop_a
  · have hb_add : b + (L - 1) = p * L := by
      have hL_le : L - 1 ≤ p * L :=
        (Nat.sub_le L 1).trans (Nat.le_mul_of_pos_left L hp.pos)
      dsimp only [b]
      omega
    have hmodp : x + (L - 1) ≡ p * L [MOD p] := by
      rw [← hb_add]
      exact hxp.add_right (L - 1)
    have hpdvd : p ∣ x + (L - 1) :=
      (hmodp.dvd_iff (dvd_refl p)).mpr (dvd_mul_right p L)
    have hcop_p : Nat.Coprime (x + (L - 1)) p := hcop.coprime_dvd_right (dvd_mul_right p m)
    exact hp.not_dvd_one (hcop_p ▸ Nat.dvd_gcd hpdvd (dvd_refl p))

/-- Strict monotonicity of `r ↦ jacobsthal (primorialProd r)`. -/
theorem strictMono_jacobsthal_primorialProd :
    StrictMono (fun r ↦ jacobsthal (primorialProd r)) := by
  refine strictMono_nat_of_lt_succ fun r ↦ ?_
  have hndvd : ¬ Nat.nth Nat.Prime r ∣ primorialProd r := by
    rw [prime_dvd_primorialProd_iff (prime_nth_prime r)]
    rintro ⟨i, hi, heq⟩
    exact hi.ne (strictMono_nth_prime.injective heq.symm)
  rw [primorialProd_succ, mul_comm]
  exact jacobsthal_lt_mul_prime (primorialProd_pos r) (prime_nth_prime r) hndvd

/-! ### Exact evaluations on small primorials -/

private lemma card_filter_dvd_odd_le {a m p L k : ℕ} (hm2 : 2 ∣ m) (hp : p.Prime)
    (hp2 : p ≠ 2) (hL : L ≤ k * (2 * p)) :
    ((Finset.range L).filter fun i ↦ Nat.Coprime (a % m + i) m ∧ p ∣ a + i).card ≤ k := by
  set B := (Finset.range L).filter fun i ↦ Nat.Coprime (a % m + i) m ∧ p ∣ a + i
  have hstep : ∀ i₁ ∈ B, ∀ i₂ ∈ B, i₁ < i₂ → i₁ + 2 * p ≤ i₂ := by
    intro i₁ hi₁ i₂ hi₂ hlt
    simp only [Finset.mem_filter, Finset.mem_range, B] at hi₁ hi₂
    rcases hi₁ with ⟨_, hcop₁, hdvd₁⟩
    rcases hi₂ with ⟨_, hcop₂, hdvd₂⟩
    have hdvd_p : p ∣ i₂ - i₁ := by
      have hsub : (a + i₂) - (a + i₁) = i₂ - i₁ := by omega
      rw [← hsub]
      exact Nat.dvd_sub hdvd₂ hdvd₁
    have hodd₁ : (a + i₁) % 2 = 1 := by
      have hcop_2 : Nat.Coprime (a + i₁) 2 :=
        (coprime_add_mod_iff.mpr hcop₁).coprime_dvd_right hm2
      by_contra hnot
      have h2dvd : 2 ∣ a + i₁ := by omega
      exact Nat.prime_two.not_dvd_one (hcop_2 ▸ Nat.dvd_gcd h2dvd (dvd_refl 2))
    have hodd₂ : (a + i₂) % 2 = 1 := by
      have hcop_2 : Nat.Coprime (a + i₂) 2 :=
        (coprime_add_mod_iff.mpr hcop₂).coprime_dvd_right hm2
      by_contra hnot
      have h2dvd : 2 ∣ a + i₂ := by omega
      exact Nat.prime_two.not_dvd_one (hcop_2 ▸ Nat.dvd_gcd h2dvd (dvd_refl 2))
    have hdvd_2 : 2 ∣ i₂ - i₁ := by omega
    have hcop_p2 : Nat.Coprime p 2 :=
      (Nat.coprime_primes hp Nat.prime_two).mpr hp2
    have hdvd_2p : 2 * p ∣ i₂ - i₁ := by
      rw [mul_comm]
      exact hcop_p2.mul_dvd_of_dvd_of_dvd hdvd_p hdvd_2
    have hpos_diff : 0 < i₂ - i₁ := by omega
    have hle_diff : 2 * p ≤ i₂ - i₁ := Nat.le_of_dvd hpos_diff hdvd_2p
    omega
  have h2p_pos : 0 < 2 * p := mul_pos (by decide) hp.pos
  have hmaps : Set.MapsTo (fun i ↦ i / (2 * p)) (B : Set ℕ) (Finset.range k : Set ℕ) := by
    intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, B] at hi ⊢
    exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le hi.1 (mul_comm k (2 * p) ▸ hL))
  have hinj : (B : Set ℕ).InjOn (fun i ↦ i / (2 * p)) := by
    intro i₁ hi₁ i₂ hi₂ heq
    dsimp only at heq
    rcases Nat.lt_trichotomy i₁ i₂ with hlt | rfl | hlt
    · exfalso
      have hstep_le : i₁ + 2 * p ≤ i₂ := hstep i₁ hi₁ i₂ hi₂ hlt
      have hdiv_lt : i₁ / (2 * p) < i₂ / (2 * p) := by
        have h1 : i₁ / (2 * p) + 1 = (i₁ + 2 * p) / (2 * p) :=
          (Nat.add_div_right i₁ h2p_pos).symm
        have h2 : (i₁ + 2 * p) / (2 * p) ≤ i₂ / (2 * p) := Nat.div_le_div_right hstep_le
        omega
      omega
    · rfl
    · exfalso
      have hstep_le : i₂ + 2 * p ≤ i₁ := hstep i₂ hi₂ i₁ hi₁ hlt
      have hdiv_lt : i₂ / (2 * p) < i₁ / (2 * p) := by
        have h1 : i₂ / (2 * p) + 1 = (i₂ + 2 * p) / (2 * p) :=
          (Nat.add_div_right i₂ h2p_pos).symm
        have h2 : (i₂ + 2 * p) / (2 * p) ≤ i₁ / (2 * p) := Nat.div_le_div_right hstep_le
        omega
      omega
  simpa only [Finset.card_range] using Finset.card_le_card_of_injOn _ hmaps hinj

private lemma card_filter_coprime_eq_count (r L : ℕ) :
    ((Finset.range L).filter fun i ↦ Nat.Coprime (r + i) 30).card =
      Nat.count (fun i ↦ Nat.Coprime (r + i) 30) L :=
  (Nat.count_eq_card_filter_range (fun i ↦ Nat.Coprime (r + i) 30) L).symm

/-- Concrete evaluation `jacobsthal 2 = 2`. -/
theorem jacobsthal_two : jacobsthal 2 = 2 := by
  simpa using jacobsthal_prime_pow prime_two le_rfl

/-- Concrete evaluation `jacobsthal 6 = 4`. -/
theorem jacobsthal_six : jacobsthal 6 = 4 := by
  refine le_antisymm ?_ ?_
  · have h6 : (6 : ℕ) = 2 * 3 := by norm_num
    have h3 : jacobsthal 3 = 2 := by simpa using jacobsthal_prime_pow prime_three le_rfl
    simpa [h6, h3] using jacobsthal_two_mul_le (m := 3) (by decide) (by decide)
  · by_contra! hlt
    have hle : jacobsthal 6 ≤ 3 := by omega
    obtain ⟨i, hi, hcop⟩ := (jacobsthal_le_iff_forall_nat (by decide)).mp hle 2
    have hnone : ∀ j < 3, ¬ Nat.Coprime (2 + j) 6 := by decide
    exact hnone i hi hcop

/-- Concrete evaluation `jacobsthal 30 = 6`. -/
theorem jacobsthal_thirty : jacobsthal 30 = 6 := by
  refine le_antisymm ?_ ?_
  · rw [jacobsthal_le_iff_forall_nat (by decide), forall_nat_coprime_iff_lt (by decide)]
    decide
  · by_contra! hlt
    have hle : jacobsthal 30 ≤ 5 := by omega
    obtain ⟨i, hi, hcop⟩ := (jacobsthal_le_iff_forall_nat (by decide)).mp hle 2
    have hnone : ∀ j < 5, ¬ Nat.Coprime (2 + j) 30 := by decide
    exact hnone i hi hcop

/-- Concrete evaluation `jacobsthal 210 = 10`. -/
theorem jacobsthal_two_hundred_ten : jacobsthal 210 = 10 := by
  refine le_antisymm ?_ ?_
  · have h210 : (210 : ℕ) = 30 * 7 := by norm_num
    rw [jacobsthal_le_iff_forall_nat (by decide)]
    intro a
    set S := (Finset.range 10).filter fun i ↦ Nat.Coprime (a % 30 + i) 30
    set B := (Finset.range 10).filter fun i ↦ Nat.Coprime (a % 30 + i) 30 ∧ 7 ∣ a + i
    have hS_ge : 2 ≤ S.card := by
      rw [show S.card = Nat.count (fun i ↦ Nat.Coprime (a % 30 + i) 30) 10 from
        card_filter_coprime_eq_count (a % 30) 10]
      have hcount : ∀ r < 30, 2 ≤ Nat.count (fun i ↦ Nat.Coprime (r + i) 30) 10 := by decide
      exact hcount (a % 30) (Nat.mod_lt a (by decide))
    have hB_le : B.card ≤ 1 :=
      card_filter_dvd_odd_le (k := 1) (by decide) prime_seven (by decide) (by decide)
    have hB_sub : B ⊆ S := by
      intro i hi
      simp only [Finset.mem_filter, S, B] at hi ⊢
      exact ⟨hi.1, hi.2.1⟩
    have hdiff_pos : 0 < (S \ B).card := by
      rw [Finset.card_sdiff_of_subset hB_sub]
      omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hdiff_pos
    rw [Finset.mem_sdiff] at hi
    simp only [Finset.mem_filter, Finset.mem_range, S, B] at hi
    rcases hi with ⟨⟨hiL, hcop30⟩, hnotB⟩
    have hnot7 : ¬ 7 ∣ a + i := fun hd ↦ hnotB ⟨hiL, hcop30, hd⟩
    have hcop7 : Nat.Coprime (a + i) 7 := (prime_seven.coprime_iff_not_dvd.mpr hnot7).symm
    refine ⟨i, hiL, ?_⟩
    rw [h210]
    exact (coprime_add_mod_iff.mpr hcop30).mul_right hcop7
  · by_contra! hlt
    have hle : jacobsthal 210 ≤ 9 := by omega
    obtain ⟨i, hi, hcop⟩ := (jacobsthal_le_iff_forall_nat (by decide)).mp hle 2
    have hnone : ∀ j < 9, ¬ Nat.Coprime (2 + j) 210 := by decide
    exact hnone i hi hcop

/-- Concrete evaluation `jacobsthal 2310 = 14`. -/
theorem jacobsthal_two_thousand_three_hundred_ten : jacobsthal 2310 = 14 := by
  refine le_antisymm ?_ ?_
  · have h2310 : (2310 : ℕ) = 30 * (7 * 11) := by norm_num
    rw [jacobsthal_le_iff_forall_nat (by decide)]
    intro a
    set S := (Finset.range 14).filter fun i ↦ Nat.Coprime (a % 30 + i) 30
    set B7 := (Finset.range 14).filter fun i ↦ Nat.Coprime (a % 30 + i) 30 ∧ 7 ∣ a + i
    set B11 := (Finset.range 14).filter fun i ↦ Nat.Coprime (a % 30 + i) 30 ∧ 11 ∣ a + i
    have hS_ge : 3 ≤ S.card := by
      rw [show S.card = Nat.count (fun i ↦ Nat.Coprime (a % 30 + i) 30) 14 from
        card_filter_coprime_eq_count (a % 30) 14]
      have hcount : ∀ r < 30, 3 ≤ Nat.count (fun i ↦ Nat.Coprime (r + i) 30) 14 := by decide
      exact hcount (a % 30) (Nat.mod_lt a (by decide))
    have hB7_le : B7.card ≤ 1 :=
      card_filter_dvd_odd_le (k := 1) (by decide) prime_seven (by decide) (by decide)
    have hB11_le : B11.card ≤ 1 :=
      card_filter_dvd_odd_le (k := 1) (by decide) prime_eleven (by decide) (by decide)
    have hsub : B7 ∪ B11 ⊆ S := by
      intro i hi
      simp only [Finset.mem_union, Finset.mem_filter, S, B7, B11] at hi ⊢
      rcases hi with ⟨hiL, hcop, _⟩ | ⟨hiL, hcop, _⟩ <;> exact ⟨hiL, hcop⟩
    have hdiff_pos : 0 < (S \ (B7 ∪ B11)).card := by
      rw [Finset.card_sdiff_of_subset hsub]
      have hunion : (B7 ∪ B11).card ≤ B7.card + B11.card := Finset.card_union_le B7 B11
      omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hdiff_pos
    rw [Finset.mem_sdiff, Finset.mem_union] at hi
    simp only [Finset.mem_filter, Finset.mem_range, S, B7, B11] at hi
    rcases hi with ⟨⟨hiL, hcop30⟩, hnot⟩
    have hnot7 : ¬ 7 ∣ a + i := fun hd ↦ hnot (Or.inl ⟨hiL, hcop30, hd⟩)
    have hnot11 : ¬ 11 ∣ a + i := fun hd ↦ hnot (Or.inr ⟨hiL, hcop30, hd⟩)
    have hcop7 : Nat.Coprime (a + i) 7 := (prime_seven.coprime_iff_not_dvd.mpr hnot7).symm
    have hcop11 : Nat.Coprime (a + i) 11 := (prime_eleven.coprime_iff_not_dvd.mpr hnot11).symm
    refine ⟨i, hiL, ?_⟩
    rw [h2310]
    exact (coprime_add_mod_iff.mpr hcop30).mul_right (hcop7.mul_right hcop11)
  · by_contra! hlt
    have hle : jacobsthal 2310 ≤ 13 := by omega
    obtain ⟨i, hi, hcop⟩ := (jacobsthal_le_iff_forall_nat (by decide)).mp hle 114
    have hnone : ∀ j < 13, ¬ Nat.Coprime (114 + j) 2310 := by decide
    exact hnone i hi hcop

/-- Concrete evaluation `jacobsthal 30030 = 22`. -/
theorem jacobsthal_thirty_thousand_thirty : jacobsthal 30030 = 22 := by
  have hp13 : Nat.Prime 13 := by decide
  refine le_antisymm ?_ ?_
  · have h30030 : (30030 : ℕ) = 30 * (7 * (11 * 13)) := by norm_num
    rw [jacobsthal_le_iff_forall_nat (by decide)]
    intro a
    set S := (Finset.range 22).filter fun i ↦ Nat.Coprime (a % 30 + i) 30
    set B7 := (Finset.range 22).filter fun i ↦ Nat.Coprime (a % 30 + i) 30 ∧ 7 ∣ a + i
    set B11 := (Finset.range 22).filter fun i ↦ Nat.Coprime (a % 30 + i) 30 ∧ 11 ∣ a + i
    set B13 := (Finset.range 22).filter fun i ↦ Nat.Coprime (a % 30 + i) 30 ∧ 13 ∣ a + i
    have hS_ge : 5 ≤ S.card := by
      rw [show S.card = Nat.count (fun i ↦ Nat.Coprime (a % 30 + i) 30) 22 from
        card_filter_coprime_eq_count (a % 30) 22]
      have hcount : ∀ r < 30, 5 ≤ Nat.count (fun i ↦ Nat.Coprime (r + i) 30) 22 := by decide
      exact hcount (a % 30) (Nat.mod_lt a (by decide))
    have hB7_le : B7.card ≤ 2 :=
      card_filter_dvd_odd_le (k := 2) (by decide) prime_seven (by decide) (by decide)
    have hB11_le : B11.card ≤ 1 :=
      card_filter_dvd_odd_le (k := 1) (by decide) prime_eleven (by decide) (by decide)
    have hB13_le : B13.card ≤ 1 :=
      card_filter_dvd_odd_le (k := 1) (by decide) hp13 (by decide) (by decide)
    have hsub : B7 ∪ (B11 ∪ B13) ⊆ S := by
      intro i hi
      simp only [Finset.mem_union, Finset.mem_filter, S, B7, B11, B13] at hi ⊢
      rcases hi with ⟨hiL, hcop, _⟩ | ⟨hiL, hcop, _⟩ | ⟨hiL, hcop, _⟩ <;> exact ⟨hiL, hcop⟩
    have hdiff_pos : 0 < (S \ (B7 ∪ (B11 ∪ B13))).card := by
      rw [Finset.card_sdiff_of_subset hsub]
      have hu1 : (B7 ∪ (B11 ∪ B13)).card ≤ B7.card + (B11 ∪ B13).card :=
        Finset.card_union_le B7 (B11 ∪ B13)
      have hu2 : (B11 ∪ B13).card ≤ B11.card + B13.card := Finset.card_union_le B11 B13
      omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hdiff_pos
    rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_union] at hi
    simp only [Finset.mem_filter, Finset.mem_range, S, B7, B11, B13] at hi
    rcases hi with ⟨⟨hiL, hcop30⟩, hnot⟩
    have hnot7 : ¬ 7 ∣ a + i := fun hd ↦ hnot (Or.inl ⟨hiL, hcop30, hd⟩)
    have hnot11 : ¬ 11 ∣ a + i := fun hd ↦ hnot (Or.inr (Or.inl ⟨hiL, hcop30, hd⟩))
    have hnot13 : ¬ 13 ∣ a + i := fun hd ↦ hnot (Or.inr (Or.inr ⟨hiL, hcop30, hd⟩))
    have hcop7 : Nat.Coprime (a + i) 7 := (prime_seven.coprime_iff_not_dvd.mpr hnot7).symm
    have hcop11 : Nat.Coprime (a + i) 11 := (prime_eleven.coprime_iff_not_dvd.mpr hnot11).symm
    have hcop13 : Nat.Coprime (a + i) 13 := (hp13.coprime_iff_not_dvd.mpr hnot13).symm
    refine ⟨i, hiL, ?_⟩
    rw [h30030]
    exact (coprime_add_mod_iff.mpr hcop30).mul_right
      (hcop7.mul_right (hcop11.mul_right hcop13))
  · by_contra! hlt
    have hle : jacobsthal 30030 ≤ 21 := by omega
    obtain ⟨i, hi, hcop⟩ := (jacobsthal_le_iff_forall_nat (by decide)).mp hle 9440
    have hnone : ∀ j < 21, ¬ Nat.Coprime (9440 + j) 30030 := by decide
    exact hnone i hi hcop

end Nat
