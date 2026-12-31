module

public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Pocklington's Primality Criterion and Factored-Part Certificates

This module formalizes Pocklington's primality theorem (1914) under standard Lean axioms,
establishing both the prime-factor congruence $F \mid r - 1$ for every prime divisor $r \mid n$ and
the primality conclusion under $n < (F + 1)^2$ from unit root-difference witnesses in `ZMod n`. It
then develops a decidable single-base witness checker `Nat.checkPocklingtonSingleBase` powered
by Lean core's binary modular exponentiation `Nat.powMod`. Its soundness theorem assumes separately
that the supplied list covers every prime divisor of $F$; the Boolean checker does not verify this
coverage. The module handles natural subtraction without underflow, specializes to $3$-smooth
factored parts $F = 2 \cdot 3^k$, and records certified prime witnesses alongside the counterexample
to omitting the size condition at $n = 15$, $F = 2$.

## Main declarations

- `Nat.prime_dvd_sub_one_of_pocklington`: Pocklington's prime-divisor congruence showing $F \mid
  r - 1$ for every prime $r \mid n$ when each prime $q \mid F$ admits $a \in \mathbb{Z}/n\mathbb{Z}$
  with $a^{n - 1} = 1$ and `IsUnit (a ^ ((n - 1) / q) - 1)`.
- `Nat.prime_of_pocklington`: Pocklington's primality theorem deducing `n.Prime` when additionally
  $n < (F + 1)^2$.
- `Nat.checkPocklingtonSingleBase`, `Nat.checkPocklingtonSingleBase_def`,
  `Nat.checkPocklingtonSingleBase_eq_true_iff`, `Nat.cast_powMod_add_sub_one`,
  `Nat.prime_of_checkPocklingtonSingleBase`: decidable `Nat.powMod` single-base Pocklington
  witness checker, subtraction-free `ZMod n` bridge, and soundness given prime-divisor coverage.
- `Nat.mem_two_three_of_prime_dvd_two_mul_three_pow`,
  `Nat.prime_of_checkPocklingtonTwoThreePow`: specialization of `Nat.checkPocklingtonSingleBase` to
  smooth factored parts $F = 2 \cdot 3^k$ with prime divisor list `[2, 3]`.
- `Nat.prime_73_of_pocklington`, `Nat.prime_6763_of_pocklington`,
  `Nat.prime_10627_of_pocklington`, `Nat.prime_29947_of_pocklington`: explicit primes certified via
  `Nat.checkPocklingtonSingleBase`.
- `Nat.not_prime_15_pocklington_sharp`, `Nat.checkPocklingtonSingleBase_15_false`: the other
  hypotheses alone do not imply primality, as shown by $n = 15 = 3 \cdot 5$ with $F = 2$ and
  $a = -1$.

## References

* J. Brillhart, D. H. Lehmer and J. L. Selfridge, *New Primality Criteria and Factorizations of*
  $2^m \pm 1$, Math. Comp. **29** (1975), 620–647, Theorem 4 and Corollary 1 (p. 623),
  `doi:10.2307/2005583`. Their statements use an even factored part coprime to the remaining
  factor of $N-1$ and the threshold $F_1 > \sqrt N$ for primality; the Lean declarations here
  allow an arbitrary divisor $F$ of $n-1$ and the threshold $n < (F + 1)^2$.
* V. R. Pratt, *Every Prime Has a Succinct Certificate*, SIAM J. Comput. **4** (1975), 214–220,
  `doi:10.1137/0204018`, related certificate proof systems (not the Boolean checker here).
* Bowman Hall, *U-Bit Collapse in Arnault Composites: Probing the Boundary of Strong Lucas
  Pseudoprimes*, arXiv:2601.19817 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

/-! ### 1. Pocklington's Primality Criterion -/

section Criterion

private lemma factorization_le_of_dvd_of_not_dvd_div {m M q : ℕ} (hq : q.Prime) (hqM : q ∣ M)
    (hM : M ≠ 0) (hdvd : m ∣ M) (hndvd : ¬ m ∣ M / q) :
    M.factorization q ≤ m.factorization q := by
  have hm : m ≠ 0 := by
    rintro rfl
    exact hM (zero_dvd_iff.mp hdvd)
  have hdiv_mul : M / q * q = M := Nat.div_mul_cancel hqM
  have hdiv_ne : M / q ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdiv_mul
    exact hM hdiv_mul.symm
  by_contra hlt
  push Not at hlt
  refine hndvd ((Nat.factorization_le_iff_dvd hm hdiv_ne).mp fun p ↦ ?_)
  have hfac_eq : M.factorization p = (M / q).factorization p + q.factorization p := by
    calc
      M.factorization p = (M / q * q).factorization p := by rw [hdiv_mul]
      _ = (M / q).factorization p + q.factorization p := by
        rw [Nat.factorization_mul hdiv_ne hq.ne_zero, add_apply]
  by_cases hpq : p = q
  · subst hpq
    rw [hq.factorization_self] at hfac_eq
    omega
  · have hqp : q.factorization p = 0 := by
      rw [hq.factorization, Finsupp.single_eq_of_ne hpq]
    have hmp : m.factorization p ≤ M.factorization p :=
      (Nat.factorization_le_iff_dvd hm hM).mpr hdvd p
    omega

/-- **Pocklington's divisor congruence**: if $1 < n$, $F \mid n - 1$, and for every prime
$q \mid F$ there exists $a \in \mathbb{Z}/n\mathbb{Z}$ with $a^{n - 1} = 1$ and
`IsUnit (a ^ ((n - 1) / q) - 1)`, then every prime divisor $r$ of $n$ satisfies $F \mid r - 1$. -/
theorem prime_dvd_sub_one_of_pocklington {n F r : ℕ} (hn : 1 < n) (hdvd : F ∣ n - 1)
    (hr : r.Prime) (hrn : r ∣ n)
    (hwit : ∀ q : ℕ, q.Prime → q ∣ F →
      ∃ a : ZMod n, a ^ (n - 1) = 1 ∧ IsUnit (a ^ ((n - 1) / q) - 1)) :
    F ∣ r - 1 := by
  have hn1_ne : n - 1 ≠ 0 := by omega
  have hF_ne : F ≠ 0 := by
    rintro rfl
    exact hn1_ne (zero_dvd_iff.mp hdvd)
  have hr1_ne : r - 1 ≠ 0 := by
    have := hr.two_le
    omega
  refine (Nat.factorization_le_iff_dvd hF_ne hr1_ne).mp fun q ↦ ?_
  by_cases hq : q.Prime
  · by_cases hqF : q ∣ F
    · obtain ⟨a, ha_pow, ha_unit⟩ := hwit q hq hqF
      have : Fact r.Prime := ⟨hr⟩
      let f : ZMod n →+* ZMod r := ZMod.castHom hrn (ZMod r)
      let b : ZMod r := f a
      have hb_pow : b ^ (n - 1) = 1 := by
        dsimp only [b]
        rw [← map_pow, ha_pow, map_one]
      have hb_ne_zero : b ≠ 0 := by
        intro hb0
        rw [hb0, zero_pow hn1_ne] at hb_pow
        exact zero_ne_one hb_pow
      have hb_sub_unit : IsUnit (b ^ ((n - 1) / q) - 1) := by
        have hmap : f (a ^ ((n - 1) / q) - 1) = b ^ ((n - 1) / q) - 1 := by
          simp only [b, map_sub, map_pow, map_one]
        exact hmap ▸ ha_unit.map f
      have hb_ne_one : b ^ ((n - 1) / q) ≠ 1 :=
        sub_ne_zero.mp hb_sub_unit.ne_zero
      have hord_dvd_n1 : orderOf b ∣ n - 1 := orderOf_dvd_of_pow_eq_one hb_pow
      have hord_ndvd : ¬ orderOf b ∣ (n - 1) / q :=
        fun hd ↦ hb_ne_one (orderOf_dvd_iff_pow_eq_one.mp hd)
      have hord_ne : orderOf b ≠ 0 := by
        rintro h0
        exact hn1_ne (zero_dvd_iff.mp (h0 ▸ hord_dvd_n1))
      have hF_le_n1 : F.factorization q ≤ (n - 1).factorization q :=
        (Nat.factorization_le_iff_dvd hF_ne hn1_ne).mpr hdvd q
      have hn1_le_ord : (n - 1).factorization q ≤ (orderOf b).factorization q :=
        factorization_le_of_dvd_of_not_dvd_div hq (hqF.trans hdvd) hn1_ne hord_dvd_n1 hord_ndvd
      have hfermat : b ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one hb_ne_zero
      have hord_le_r1 : (orderOf b).factorization q ≤ (r - 1).factorization q :=
        (Nat.factorization_le_iff_dvd hord_ne hr1_ne).mpr (orderOf_dvd_of_pow_eq_one hfermat) q
      exact hF_le_n1.trans (hn1_le_ord.trans hord_le_r1)
    · simp [Nat.factorization_eq_zero_of_not_dvd hqF]
  · simp [Nat.factorization_eq_zero_of_not_prime F hq]

/-- **Pocklington's primality theorem (1914)**: if $1 < n$, $F \mid n - 1$, $n < (F + 1)^2$, and
for every prime $q \mid F$ there exists $a \in \mathbb{Z}/n\mathbb{Z}$ with $a^{n - 1} = 1$ and
`IsUnit (a ^ ((n - 1) / q) - 1)`, then $n$ is prime. -/
theorem prime_of_pocklington {n F : ℕ} (hn : 1 < n) (hdvd : F ∣ n - 1) (hlt : n < (F + 1) ^ 2)
    (hwit : ∀ q : ℕ, q.Prime → q ∣ F →
      ∃ a : ZMod n, a ^ (n - 1) = 1 ∧ IsUnit (a ^ ((n - 1) / q) - 1)) :
    n.Prime := by
  by_contra hnp
  let r := n.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrn : r ∣ n := Nat.minFac_dvd n
  have hsq : r ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
  have hFr : F ∣ r - 1 := prime_dvd_sub_one_of_pocklington hn hdvd hr hrn hwit
  have hr_ge : 2 ≤ r := hr.two_le
  have hF_le : F ≤ r - 1 := Nat.le_of_dvd (by omega) hFr
  have hF1_le : F + 1 ≤ r := by omega
  have hpow_le : (F + 1) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hF1_le 2
  omega

end Criterion

/-! ### 2. Single-Base Modular-Exponentiation Certificates -/

section Certificate

/-- Decidable single-base Pocklington witness checker using binary modular exponentiation
`Nat.powMod`. Given candidate `n`, factored divisor `F` of `n - 1`, witness base `a`, and a
supplied list `primes`, it verifies `1 < n`, `0 < F`, `(n - 1) % F = 0`,
`n < (F + 1) ^ 2`, `Nat.powMod a (n - 1) n = 1`, and coprimality of
`Nat.powMod a ((n - 1) / q) n + n - 1` with `n` for every `q ∈ primes`.

The checker does not test primality of list entries or whether the list covers every prime
divisor of `F`. The soundness theorem `prime_of_checkPocklingtonSingleBase` requires the latter
as a separate hypothesis. For example, `checkPocklingtonSingleBase 15 14 14 [2] = true` although
`15` is composite: the prime divisor `7` of `14` is missing from the supplied list. -/
def checkPocklingtonSingleBase (n F a : ℕ) (primes : List ℕ) : Bool :=
  decide (1 < n) && decide (0 < F) && decide ((n - 1) % F = 0) &&
    decide (n < (F + 1) ^ 2) && decide (Nat.powMod a (n - 1) n = 1) &&
    primes.all (fun q ↦ decide (Nat.gcd (Nat.powMod a ((n - 1) / q) n + n - 1) n = 1))

/-- Definitional unfolding of `Nat.checkPocklingtonSingleBase`. -/
theorem checkPocklingtonSingleBase_def (n F a : ℕ) (primes : List ℕ) :
    checkPocklingtonSingleBase n F a primes =
      (decide (1 < n) && decide (0 < F) && decide ((n - 1) % F = 0) &&
        decide (n < (F + 1) ^ 2) && decide (Nat.powMod a (n - 1) n = 1) &&
        primes.all (fun q ↦
          decide (Nat.gcd (Nat.powMod a ((n - 1) / q) n + n - 1) n = 1))) := rfl

/-- Propositional characterization of `Nat.checkPocklingtonSingleBase n F a primes = true` as
the conjunction of `1 < n`, `0 < F`, `(n - 1) % F = 0`, `n < (F + 1) ^ 2`,
`Nat.powMod a (n - 1) n = 1`, and coprimality of `Nat.powMod a ((n - 1) / q) n + n - 1` with `n`
for all `q ∈ primes`. -/
@[simp, grind =]
theorem checkPocklingtonSingleBase_eq_true_iff (n F a : ℕ) (primes : List ℕ) :
    checkPocklingtonSingleBase n F a primes = true ↔
      1 < n ∧ 0 < F ∧ (n - 1) % F = 0 ∧ n < (F + 1) ^ 2 ∧
        Nat.powMod a (n - 1) n = 1 ∧
        ∀ q ∈ primes, Nat.gcd (Nat.powMod a ((n - 1) / q) n + n - 1) n = 1 := by
  simp only [checkPocklingtonSingleBase, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    and_assoc]

/-- For $1 \le n$, casting `Nat.powMod a k n + n - 1` to `ZMod n` equals `(a : ZMod n) ^ k - 1`
with zero natural-number subtraction underflow. -/
theorem cast_powMod_add_sub_one {n : ℕ} (hn : 1 ≤ n) (a k : ℕ) :
    ((Nat.powMod a k n + n - 1 : ℕ) : ZMod n) = (a : ZMod n) ^ k - 1 := by
  have hsub : Nat.powMod a k n + n - 1 + 1 = Nat.powMod a k n + n :=
    Nat.sub_add_cancel (by omega)
  apply eq_sub_of_add_eq
  calc
    ((Nat.powMod a k n + n - 1 : ℕ) : ZMod n) + 1
      = ((Nat.powMod a k n + n - 1 + 1 : ℕ) : ZMod n) := by push_cast; rfl
    _ = ((Nat.powMod a k n + n : ℕ) : ZMod n) := by rw [hsub]
    _ = ((Nat.powMod a k n : ℕ) : ZMod n) + (n : ZMod n) := by push_cast; rfl
    _ = ((a ^ k % n : ℕ) : ZMod n) := by rw [ZMod.natCast_self, add_zero, Nat.powMod_def]
    _ = (a : ZMod n) ^ k := by rw [ZMod.natCast_mod, Nat.cast_pow]

/-- Soundness of `Nat.checkPocklingtonSingleBase`: if `primes` contains every prime divisor of `F`
and `checkPocklingtonSingleBase n F a primes = true`, then `n` is prime. -/
theorem prime_of_checkPocklingtonSingleBase {n F a : ℕ} {primes : List ℕ}
    (hprimes : ∀ q : ℕ, q.Prime → q ∣ F → q ∈ primes)
    (hcert : checkPocklingtonSingleBase n F a primes = true) :
    n.Prime := by
  obtain ⟨hn, _, hmod, hlt, hpow, hgcd⟩ :=
    (checkPocklingtonSingleBase_eq_true_iff n F a primes).mp hcert
  refine prime_of_pocklington hn (Nat.dvd_of_mod_eq_zero hmod) hlt fun q hq hqF ↦ ?_
  refine ⟨(a : ZMod n), ?_, ?_⟩
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← Nat.powMod_def, hpow, Nat.cast_one]
  · rw [← cast_powMod_add_sub_one (by omega : 1 ≤ n) a ((n - 1) / q)]
    exact (ZMod.isUnit_iff_coprime _ n).mpr (hgcd q (hprimes q hq hqF))

/-- Every prime divisor $q$ of $2 \cdot 3^k$ belongs to `[2, 3]`. -/
theorem mem_two_three_of_prime_dvd_two_mul_three_pow {q k : ℕ} (hq : q.Prime)
    (hdvd : q ∣ 2 * 3 ^ k) : q ∈ ([2, 3] : List ℕ) := by
  rcases hq.dvd_mul.mp hdvd with h2 | h3k
  · have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2
    simp [hq2]
  · have hq3 : q = 3 :=
      (Nat.prime_dvd_prime_iff_eq hq (by decide : (3 : ℕ).Prime)).mp (hq.dvd_of_dvd_pow h3k)
    simp [hq3]

/-- Smooth Pocklington certificate specialization for $F = 2 \cdot 3^k$: if
`checkPocklingtonSingleBase n (2 * 3 ^ k) a [2, 3] = true`, then `n` is prime. -/
theorem prime_of_checkPocklingtonTwoThreePow {n k a : ℕ}
    (hcert : checkPocklingtonSingleBase n (2 * 3 ^ k) a [2, 3] = true) : n.Prime :=
  prime_of_checkPocklingtonSingleBase
    (fun _ hq hdvd ↦ mem_two_three_of_prime_dvd_two_mul_three_pow hq hdvd) hcert

end Certificate

/-! ### 3. Certified Prime Witnesses and Necessity of a Size Condition -/

section Witnesses

private lemma mem_of_prime_dvd_list_prod {q : ℕ} :
    ∀ {ps : List ℕ}, q.Prime → (∀ p ∈ ps, p.Prime) → q ∣ ps.prod → q ∈ ps
  | [], hq, _, hdvd => False.elim (hq.not_dvd_one hdvd)
  | p :: rest, hq, hps, hdvd => by
    rw [List.prod_cons] at hdvd
    rcases hq.dvd_mul.mp hdvd with hp | hrest
    · have hqp : q = p :=
        (Nat.prime_dvd_prime_iff_eq hq (hps p List.mem_cons_self)).mp hp
      exact hqp ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem p
        (mem_of_prime_dvd_list_prod hq (fun r hr ↦ hps r (List.mem_cons_of_mem p hr)) hrest)

/-- Smooth Pocklington primality witness: $73$ is prime via $F = 2 \cdot 3^2 = 18$ and base
$a = 5$. -/
theorem prime_73_of_pocklington : (73 : ℕ).Prime :=
  prime_of_checkPocklingtonTwoThreePow (k := 2) (a := 5) rfl

/-- Pocklington primality witness: $6763$ is prime via $6762 = 98 \cdot 69$, $F = 98 = 2 \cdot
7^2$, prime factor list `[2, 7]`, and base $a = 2$. -/
theorem prime_6763_of_pocklington : (6763 : ℕ).Prime := by
  refine prime_of_checkPocklingtonSingleBase (F := 98) (a := 2) (primes := [2, 7]) ?_ (by decide)
  intro q hq hdvd
  have hmem : q ∈ ([2, 7, 7] : List ℕ) :=
    mem_of_prime_dvd_list_prod hq (by decide) (by simpa using hdvd)
  simpa using hmem

/-- Pocklington primality witness: $10627$ is prime via $10626 = 154 \cdot 69$, $F = 154 = 2 \cdot
7 \cdot 11$, prime factor list `[2, 7, 11]`, and base $a = 3$. -/
theorem prime_10627_of_pocklington : (10627 : ℕ).Prime := by
  refine prime_of_checkPocklingtonSingleBase (F := 154) (a := 3) (primes := [2, 7, 11]) ?_
    (by decide)
  intro q hq hdvd
  exact mem_of_prime_dvd_list_prod hq (by decide) (by simpa using hdvd)

/-- Pocklington primality witness: $29947$ is prime via $29946 = 217 \cdot 138$, $F = 217 = 7 \cdot
31$, prime factor list `[7, 31]`, and base $a = 3$. -/
theorem prime_29947_of_pocklington : (29947 : ℕ).Prime := by
  refine prime_of_checkPocklingtonSingleBase (F := 217) (a := 3) (primes := [7, 31]) ?_ (by decide)
  intro q hq hdvd
  exact mem_of_prime_dvd_list_prod hq (by decide) (by simpa using hdvd)

/-- The size hypothesis in `Nat.prime_of_pocklington` cannot simply be omitted: for $n = 15$ and
$F = 2$, we have $1 < 15$, $2 \mid 15 - 1$, and for every prime $q \mid 2$ the residue $a = -1 \in
\mathbb{Z}/15\mathbb{Z}$ satisfies $a^{14} = 1$ and `IsUnit (a ^ (14 / q) - 1)`, while
`¬ (15 < (2 + 1) ^ 2)` and `¬ (15 : ℕ).Prime`. -/
theorem not_prime_15_pocklington_sharp :
    1 < (15 : ℕ) ∧ 2 ∣ 15 - 1 ∧
      (∀ q : ℕ, q.Prime → q ∣ 2 →
        ∃ a : ZMod 15, a ^ 14 = 1 ∧ IsUnit (a ^ (14 / q) - 1)) ∧
      ¬ (15 < (2 + 1) ^ 2) ∧ ¬ (15 : ℕ).Prime := by
  refine ⟨by decide, by decide, ?_, by decide, by decide⟩
  intro q hq hq2
  have hq_eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2
  subst hq_eq
  refine ⟨(-1 : ZMod 15), by decide, ?_⟩
  exact IsUnit.of_mul_eq_one (-8 : ZMod 15) (by decide)

/-- Negative witness for `Nat.checkPocklingtonSingleBase`: $n = 15$, $F = 2$, $a = 14$ is rejected
because $15 < (2 + 1)^2 = 9$ fails. -/
theorem checkPocklingtonSingleBase_15_false :
    checkPocklingtonSingleBase 15 2 14 [2] = false := rfl

end Witnesses

end Nat
