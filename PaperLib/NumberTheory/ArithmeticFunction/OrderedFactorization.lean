module

public import PaperLib.Combinatorics.Enumerative.BooleanChainBound
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Ordered Factorizations (Kalmár's Function)

Combinatorial and arithmetic theory of ordered factorizations of positive integers into factors
$> 1$, i.e. Kalmár's function $f(n)$ (Kalmár 1931, Hille 1936, Chor–Lemke–Mador 2000):

- `Nat.orderedFactorizations`: strong-recursive finset of lists of integers $> 1$ with product $n$
  (`0 ↦ ∅`, `1 ↦ {[]}`), membership characterization, and proper-divisor cardinality recursion.
- `ArithmeticFunction.orderedFactorization`: $f(n) = |n.\mathrm{orderedFactorizations}|$,
  positivity, recurrence uniqueness, $\sum_{d \mid n} f(d) = 2 f(n)$ ($n > 1$), and
  $(\zeta * f)(n) = 2 f(n) - \delta_1(n)$ over $\mathbb{Z}$.
- Hille's Möbius-inversion recurrence over `n.divisors.erase 1` and
  `n.primeFactors.powerset.erase ∅`.
- Prime-exponent invariance (`orderedFactorization_eq_of_primeFactors_equiv`, swaps) and the
  squarefree ordered Bell evaluation $f(\prod_{p \in s} p) = \mathrm{orderedBell}(|s|)$.
- Chor–Lemke–Mador explicit formulas for $p^c$ and $p^c q^d$, the general reduction formula for
  $p^c q^d N$, and concrete witnesses at $n = 2, 6, 12$.

## Main declarations

- `Nat.orderedFactorizations`, `Nat.orderedFactorizations_zero`, `Nat.orderedFactorizations_one`,
  `Nat.orderedFactorizations_of_one_lt`, `Nat.mem_orderedFactorizations`,
  `Nat.card_orderedFactorizations_of_one_lt`.
- `ArithmeticFunction.orderedFactorization`, `ArithmeticFunction.orderedFactorization_def`,
  `ArithmeticFunction.orderedFactorization_apply`, `ArithmeticFunction.orderedFactorization_one`,
  `ArithmeticFunction.orderedFactorization_eq_sum_properDivisors`,
  `ArithmeticFunction.orderedFactorization_pos`,
  `ArithmeticFunction.orderedFactorization_eq_of_rec`,
  `ArithmeticFunction.sum_divisors_orderedFactorization`,
  `ArithmeticFunction.zeta_mul_orderedFactorization_int`.
- `ArithmeticFunction.orderedFactorization_eq_two_mul_sum_moebius`,
  `ArithmeticFunction.orderedFactorization_eq_two_mul_sum_primeFactors`.
- `ArithmeticFunction.orderedFactorization_eq_of_primeFactors_equiv`,
  `ArithmeticFunction.orderedFactorization_prime_swap`,
  `ArithmeticFunction.orderedFactorization_prime_pow_mul_swap`.
- `ArithmeticFunction.orderedFactorization_prod_primes`.
- `ArithmeticFunction.orderedFactorization_prime_pow`,
  `ArithmeticFunction.two_mul_orderedFactorization_prime_pow_mul_prime_pow`,
  `ArithmeticFunction.orderedFactorization_prime_pow_mul_prime_pow`,
  `ArithmeticFunction.orderedFactorization_prime_pow_mul_prime_pow_mul`.
- `ArithmeticFunction.orderedFactorization_two`, `ArithmeticFunction.orderedFactorization_six`,
  `ArithmeticFunction.orderedFactorization_twelve`.

## References

* Thomas Fink, *Recursively divisible numbers*, arXiv:1912.07979 (2019) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Finset

/-! ### 1. Ordered factorizations finset -/

namespace Nat

/-- The finite set of ordered factorizations of `n : ℕ` into factors strictly greater than `1`,
defined by strong recursion: `0 ↦ ∅`, `1 ↦ {[]}`, and for `1 < n`, prepending `n / m` to each
ordered factorization of every proper divisor `m` of `n`. -/
def orderedFactorizations (n : ℕ) : Finset (List ℕ) :=
  if n = 0 then ∅
  else if n = 1 then {[]}
  else
    n.properDivisors.attach.biUnion fun m ↦
      have : m.val < n := (Nat.mem_properDivisors.1 m.property).2
      (orderedFactorizations m.val).image fun l ↦ (n / m.val) :: l
termination_by n

/-- Zero admits no ordered factorizations: `orderedFactorizations 0 = ∅`. -/
@[simp]
theorem orderedFactorizations_zero : orderedFactorizations 0 = ∅ := by
  rw [orderedFactorizations]; simp

/-- One admits only the empty ordered factorization: `orderedFactorizations 1 = {[]}`. -/
@[simp]
theorem orderedFactorizations_one : orderedFactorizations 1 = {[]} := by
  rw [orderedFactorizations]; simp

/-- Recursive description of `Nat.orderedFactorizations n` for `1 < n` as a `Finset.biUnion` over
proper divisors `m` of `n`. -/
theorem orderedFactorizations_of_one_lt {n : ℕ} (hn : 1 < n) :
    orderedFactorizations n =
      n.properDivisors.biUnion fun m ↦ (orderedFactorizations m).image fun l ↦ (n / m) :: l := by
  rw [orderedFactorizations, ite_eq_right (by omega), ite_eq_right (by omega)]
  ext l; simp

/-- Characterization of membership in `n.orderedFactorizations` for nonzero `n`: a list `l` lies
in `n.orderedFactorizations` if and only if every entry of `l` exceeds `1` and `l.prod = n`. -/
@[simp]
theorem mem_orderedFactorizations {n : ℕ} (hn : n ≠ 0) {l : List ℕ} :
    l ∈ n.orderedFactorizations ↔ (∀ x ∈ l, 1 < x) ∧ l.prod = n := by
  induction n using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    rcases eq_or_ne n 1 with rfl | hn1
    · rw [orderedFactorizations_one, mem_singleton]
      refine ⟨by rintro rfl; simp, fun ⟨hgt, hprod⟩ ↦ ?_⟩
      cases l with
      | nil => rfl
      | cons a t =>
        have := hgt a List.mem_cons_self
        have := (mul_eq_one.1 (by simpa using hprod : a * t.prod = 1)).1; omega
    · rw [orderedFactorizations_of_one_lt (by omega), mem_biUnion]
      constructor
      · rintro ⟨m, hm, hl⟩
        rcases mem_image.1 hl with ⟨l', hl', rfl⟩
        obtain ⟨hmdvd, hmlt⟩ := Nat.mem_properDivisors.1 hm
        have hm0 : m ≠ 0 := fun h0 ↦ hn (zero_dvd_iff.1 (h0 ▸ hmdvd))
        obtain ⟨hgt', hprod'⟩ := (ih m hmlt hm0).1 hl'
        have hdiv_mul : n / m * m = n := Nat.div_mul_cancel hmdvd
        have hdiv_gt1 : 1 < n / m := by
          by_contra hle; have := Nat.mul_le_mul_right m (Nat.le_of_not_lt hle); omega
        refine ⟨fun x hx ↦ (List.mem_cons.1 hx).elim (· ▸ hdiv_gt1) (hgt' x),
          by simp [hprod', hdiv_mul]⟩
      · rintro ⟨hgt, hprod⟩
        cases l with
        | nil => simp only [List.prod_nil] at hprod; omega
        | cons a t =>
          have ha := hgt a List.mem_cons_self
          have hmul : a * t.prod = n := by simpa using hprod
          have hm0 : t.prod ≠ 0 := fun h0 ↦ hn (by rw [← hmul, h0, mul_zero])
          have hmpos : 0 < t.prod := Nat.pos_of_ne_zero hm0
          have hmlt : t.prod < n := by nlinarith
          exact ⟨t.prod, Nat.mem_properDivisors.2 ⟨⟨a, by rw [← hmul, mul_comm]⟩, hmlt⟩,
            mem_image.2 ⟨t, (ih t.prod hmlt hm0).2
              ⟨fun x hx ↦ hgt x (List.mem_cons_of_mem a hx), rfl⟩,
              by rw [← hmul, Nat.mul_div_cancel a hmpos]⟩⟩

/-- For `1 < n`, the cardinality of `n.orderedFactorizations` equals the sum of the cardinalities
of `m.orderedFactorizations` over all proper divisors `m` of `n`. -/
theorem card_orderedFactorizations_of_one_lt {n : ℕ} (hn : 1 < n) :
    #(n.orderedFactorizations) = ∑ m ∈ n.properDivisors, #(m.orderedFactorizations) := by
  rw [orderedFactorizations_of_one_lt hn, card_biUnion]
  · exact sum_congr rfl fun _ _ ↦
      Finset.card_image_of_injective _ fun _ _ h ↦ (List.cons.inj h).2
  · intro m₁ hm₁ m₂ hm₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro l hl₁ hl₂
    rcases mem_image.1 hl₁ with ⟨_, _, rfl⟩
    rcases mem_image.1 hl₂ with ⟨_, _, heq⟩
    have hq : n / m₁ = n / m₂ := (List.cons.inj heq).1.symm
    have hmul₁ := Nat.mul_div_cancel' (Nat.mem_properDivisors.1 (mem_coe.1 hm₁)).1
    have hmul₂ := Nat.mul_div_cancel' (Nat.mem_properDivisors.1 (mem_coe.1 hm₂)).1
    have hq_ne : n / m₁ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hmul₁; omega
    exact hne (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq_ne) (by rw [hmul₁, hq, hmul₂]))

end Nat

/-! ### 2. Kalmár's ordered factorization arithmetic function -/

namespace ArithmeticFunction

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- Kalmár's ordered factorization arithmetic function $f \in \mathcal{A}(\mathbb{N})$, sending
`n : ℕ` to `#(n.orderedFactorizations)` (with `f 0 = 0` and `f 1 = 1`). -/
def orderedFactorization : ArithmeticFunction ℕ where
  toFun n := #(n.orderedFactorizations)
  map_zero' := by simp

/-- Unfolded `ZeroHom` definition of `ArithmeticFunction.orderedFactorization`. -/
theorem orderedFactorization_def :
    orderedFactorization = ⟨fun n ↦ #(n.orderedFactorizations), by simp⟩ := rfl

/-- Evaluation of `ArithmeticFunction.orderedFactorization` at `n : ℕ`. -/
theorem orderedFactorization_apply (n : ℕ) :
    orderedFactorization n = #(n.orderedFactorizations) := rfl

/-- Base value `orderedFactorization 1 = 1`. -/
@[simp]
theorem orderedFactorization_one : orderedFactorization 1 = 1 := by
  rw [orderedFactorization_apply, Nat.orderedFactorizations_one, card_singleton]

/-- Proper-divisor recurrence for Kalmár's function: for `1 < n`,
`orderedFactorization n = ∑ m ∈ n.properDivisors, orderedFactorization m`. -/
theorem orderedFactorization_eq_sum_properDivisors {n : ℕ} (hn : 1 < n) :
    orderedFactorization n = ∑ m ∈ n.properDivisors, orderedFactorization m := by
  simpa [orderedFactorization_apply] using Nat.card_orderedFactorizations_of_one_lt hn

/-- Kalmár's function is strictly positive on every nonzero natural number. -/
theorem orderedFactorization_pos {n : ℕ} (hn : n ≠ 0) : 0 < orderedFactorization n := by
  rcases eq_or_ne n 1 with rfl | hn1
  · simp
  · exact card_pos.2 ⟨[n], (Nat.mem_orderedFactorizations hn).2
      ⟨fun x hx ↦ by rw [List.mem_singleton.1 hx]; omega, by simp⟩⟩

/-- Uniqueness of Kalmár's function from `f 1 = 1` and its proper-divisor recurrence. -/
theorem orderedFactorization_eq_of_rec {f : ℕ → ℕ} (h1 : f 1 = 1)
    (hrec : ∀ n, 1 < n → f n = ∑ m ∈ n.properDivisors, f m) {n : ℕ} (hn : n ≠ 0) :
    f n = orderedFactorization n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 1 with rfl | hn1
    · rw [h1, orderedFactorization_one]
    · rw [hrec n (by omega), orderedFactorization_eq_sum_properDivisors (by omega)]
      refine sum_congr rfl fun m hm ↦ ?_
      obtain ⟨hmdvd, hmlt⟩ := Nat.mem_properDivisors.1 hm
      exact ih m hmlt fun h0 ↦ hn (zero_dvd_iff.1 (h0 ▸ hmdvd))

/-- Divisor-sum doubling identity: for `1 < n`,
`∑ d ∈ n.divisors, orderedFactorization d = 2 * orderedFactorization n`. -/
theorem sum_divisors_orderedFactorization {n : ℕ} (hn : 1 < n) :
    ∑ d ∈ n.divisors, orderedFactorization d = 2 * orderedFactorization n := by
  rw [← Nat.insert_self_properDivisors (by omega : n ≠ 0),
    sum_insert Nat.self_notMem_properDivisors,
    ← orderedFactorization_eq_sum_properDivisors hn, two_mul]

/-- Dirichlet convolution relation over `ℤ`: for every `n : ℕ`,
`((ζ * orderedFactorization) n : ℤ)` equals
`2 * (orderedFactorization n : ℤ) - ((1 : ArithmeticFunction ℕ) n : ℤ)`. -/
theorem zeta_mul_orderedFactorization_int (n : ℕ) :
    ((ζ * orderedFactorization) n : ℤ) =
      2 * (orderedFactorization n : ℤ) - ((1 : ArithmeticFunction ℕ) n : ℤ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rcases eq_or_ne n 1 with rfl | hn1
    · simp
    · rw [zeta_mul_apply, sum_divisors_orderedFactorization (by omega),
        ArithmeticFunction.one_apply_ne hn1]
      push_cast; ring

/-! ### 3. Möbius-inversion inclusion-exclusion recurrence (Hille 1936) -/

private lemma moebius_mul_natCoe_apply (f : ArithmeticFunction ℕ) {n : ℕ} (hn : n ≠ 0) :
    (μ * (f : ArithmeticFunction ℤ)) n =
      (f n : ℤ) - ∑ d ∈ n.divisors.erase 1, (-(μ d : ℤ)) * (f (n / d) : ℤ) := by
  rw [ArithmeticFunction.mul_apply]
  simp_rw [natCoe_apply]
  rw [Nat.sum_divisorsAntidiagonal (f := fun d m ↦ (μ d : ℤ) * (f m : ℤ)),
    ← add_sum_erase _ _ (Nat.one_mem_divisors.2 hn), moebius_apply_one, one_mul, Nat.div_one,
    sub_eq_add_neg, ← sum_neg_distrib]
  exact congrArg _ (sum_congr rfl fun _ _ ↦ by ring)

private lemma coe_zeta_mul_orderedFactorization_int :
    (ζ : ArithmeticFunction ℤ) * (orderedFactorization : ArithmeticFunction ℤ) =
      (orderedFactorization : ArithmeticFunction ℤ) +
        (orderedFactorization : ArithmeticFunction ℤ) - 1 := by
  ext n
  rw [← natCoe_mul, natCoe_apply, zeta_mul_orderedFactorization_int, sub_apply, add_apply,
    natCoe_apply, ArithmeticFunction.one_apply, ArithmeticFunction.one_apply]
  split_ifs <;> simp <;> ring

/-- **Hille's Möbius-inversion recurrence**: for every `1 < n`,
`(orderedFactorization n : ℤ)` equals
`2 * ∑ d ∈ n.divisors.erase 1, (-(μ d : ℤ)) * (orderedFactorization (n / d) : ℤ) + (μ n : ℤ)`. -/
theorem orderedFactorization_eq_two_mul_sum_moebius {n : ℕ} (hn : 1 < n) :
    (orderedFactorization n : ℤ) =
      2 * ∑ d ∈ n.divisors.erase 1, (-(μ d : ℤ)) * (orderedFactorization (n / d) : ℤ) +
        (μ n : ℤ) := by
  have hmul := congrArg (μ * ·) coe_zeta_mul_orderedFactorization_int
  rw [← mul_assoc, moebius_mul_coe_zeta, one_mul, mul_sub, mul_add, mul_one] at hmul
  have heval := DFunLike.congr_fun hmul n
  simp only [natCoe_apply, sub_apply, add_apply] at heval
  rw [moebius_mul_natCoe_apply orderedFactorization (by omega)] at heval; linarith

private lemma squarefree_prod_of_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) :=
  squarefree_prod_of_pairwise_isCoprime
    (fun _ hp _ hq hpq ↦ Nat.coprime_iff_isRelPrime.1 <|
      (Nat.coprime_primes (hs _ hp) (hs _ hq)).2 hpq)
    fun _ hp ↦ (hs _ hp).prime.squarefree

private lemma moebius_prod_of_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    μ (∏ p ∈ s, p) = (-1 : ℤ) ^ #s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    have hp_prime := hs p (mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq ↦ hs q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes hp_prime (hs_prime q hq)).2 fun heq ↦ hp (heq ▸ hq)
    rw [prod_insert hp, isMultiplicative_moebius.map_mul_of_coprime hcop,
      moebius_apply_prime hp_prime, ih hs_prime, card_insert_of_notMem hp, pow_succ']

private lemma neg_one_pow_succ_sub_one {k : ℕ} (hk : 1 ≤ k) :
    (-1 : ℤ) ^ k = -((-1 : ℤ) ^ (k - 1)) := by
  conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  ring

private lemma sum_divisors_erase_one_moebius {n : ℕ} (hn : n ≠ 0) (g : ℕ → ℤ) :
    ∑ d ∈ n.divisors.erase 1, (-(μ d : ℤ)) * g (n / d) =
      ∑ T ∈ n.primeFactors.powerset.erase ∅, (-1 : ℤ) ^ (#T - 1) * g (n / ∏ p ∈ T, p) := by
  classical
  have hfilt : ∑ d ∈ n.divisors.erase 1, (-(μ d : ℤ)) * g (n / d) =
      ∑ d ∈ (n.divisors.erase 1).filter Squarefree, (-(μ d : ℤ)) * g (n / d) :=
    (sum_filter_of_ne fun d _ hne ↦ by
      by_contra hnsq
      exact hne (by rw [moebius_eq_zero_of_not_squarefree hnsq, neg_zero, zero_mul])).symm
  rw [hfilt]; symm
  refine sum_nbij' (fun T ↦ ∏ p ∈ T, p) Nat.primeFactors ?_ ?_
    (fun T hT ↦ Nat.primeFactors_prod fun p hp ↦
      Nat.prime_of_mem_primeFactors (mem_powerset.1 (mem_erase.1 hT).2 hp))
    (fun d hd ↦ Nat.prod_primeFactors_of_squarefree (mem_filter.1 hd).2) ?_
  · intro T hT
    obtain ⟨hTne, hTsub⟩ := mem_erase.1 hT
    have hTsub' : T ⊆ n.primeFactors := mem_powerset.1 hTsub
    have hTprime : ∀ p ∈ T, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors (hTsub' hp)
    have hne1 : ∏ p ∈ T, p ≠ 1 := fun h1 ↦ by
      obtain ⟨p, hp⟩ := Finset.ne_empty_iff_nonempty.1 hTne
      exact (hTprime p hp).ne_one (Nat.eq_one_of_dvd_one (h1 ▸ dvd_prod_of_mem _ hp))
    exact mem_filter.2 ⟨mem_erase.2 ⟨hne1, Nat.mem_divisors.2
      ⟨(prod_dvd_prod_of_subset _ _ _ hTsub').trans (Nat.prod_primeFactors_dvd n), hn⟩⟩,
      squarefree_prod_of_primes hTprime⟩
  · intro d hd
    obtain ⟨hd_er, hdsq⟩ := mem_filter.1 hd
    obtain ⟨hd1, hd_div⟩ := mem_erase.1 hd_er
    have hd0 := hdsq.ne_zero
    have hne_emp : d.primeFactors ≠ ∅ := fun hemp ↦ by
      rcases Nat.primeFactors_eq_empty.1 hemp with rfl | rfl <;> contradiction
    exact mem_erase.2
      ⟨hne_emp, mem_powerset.2 (Nat.primeFactors_mono (Nat.mem_divisors.1 hd_div).1 hn)⟩
  · intro T hT
    obtain ⟨hTne, hTsub⟩ := mem_erase.1 hT
    rw [moebius_prod_of_primes fun p hp ↦ Nat.prime_of_mem_primeFactors (mem_powerset.1 hTsub hp),
      neg_one_pow_succ_sub_one (Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1 hTne)), neg_neg]

/-- **Prime-factor inclusion-exclusion recurrence**: for every `1 < n`,
`(orderedFactorization n : ℤ)` equals `2 * ∑ T ∈ n.primeFactors.powerset.erase ∅,
(-1 : ℤ) ^ (#T - 1) * (orderedFactorization (n / ∏ p ∈ T, p) : ℤ) + (μ n : ℤ)`. -/
theorem orderedFactorization_eq_two_mul_sum_primeFactors {n : ℕ} (hn : 1 < n) :
    (orderedFactorization n : ℤ) =
      2 * ∑ T ∈ n.primeFactors.powerset.erase ∅,
        (-1 : ℤ) ^ (#T - 1) * (orderedFactorization (n / ∏ p ∈ T, p) : ℤ) + (μ n : ℤ) := by
  rw [orderedFactorization_eq_two_mul_sum_moebius hn,
    sum_divisors_erase_one_moebius (by omega : n ≠ 0) (fun m ↦ (orderedFactorization m : ℤ))]

/-! ### 4. Prime-exponent invariance -/

private def mapDivByEquiv {m n : ℕ} (e : m.primeFactors ≃ n.primeFactors) (d : ℕ) : ℕ :=
  ∏ p : m.primeFactors, (e p).val ^ d.factorization p.val

private lemma mapDivByEquiv_ne_zero {m n : ℕ} (e : m.primeFactors ≃ n.primeFactors) (d : ℕ) :
    mapDivByEquiv e d ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun p _ ↦
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (e p).property).ne_zero

private lemma prod_map_mapDivByEquiv {m n : ℕ} (e : m.primeFactors ≃ n.primeFactors) :
    ∀ l : List ℕ, (∀ x ∈ l, x ≠ 0) →
      (l.map (mapDivByEquiv e)).prod = mapDivByEquiv e l.prod
  | [], _ => by simp [mapDivByEquiv]
  | a :: t, h => by
    have ha := h a List.mem_cons_self
    have ht : ∀ x ∈ t, x ≠ 0 := fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    have htprod : t.prod ≠ 0 := List.prod_ne_zero fun h0 ↦ ht 0 h0 rfl
    rw [List.map_cons, List.prod_cons, List.prod_cons, prod_map_mapDivByEquiv e t ht]
    simp only [mapDivByEquiv, Nat.factorization_mul ha htprod, add_apply, pow_add,
      Finset.prod_mul_distrib]

private lemma factorization_mapDivByEquiv {m n : ℕ} (e : m.primeFactors ≃ n.primeFactors)
    (d q : ℕ) :
    (mapDivByEquiv e d).factorization q =
      if hq : q ∈ n.primeFactors then d.factorization (e.symm ⟨q, hq⟩).val else 0 := by
  classical
  have hne : ∀ p : m.primeFactors, (e p).val ^ d.factorization p.val ≠ 0 := fun p ↦
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (e p).property).ne_zero
  rw [mapDivByEquiv, Nat.factorization_prod (fun p _ ↦ hne p), sum_apply]
  have hterm : ∀ p : m.primeFactors, ((e p).val ^ d.factorization p.val).factorization q =
      if q = (e p).val then d.factorization p.val else 0 := fun p ↦ by
    rw [(Nat.prime_of_mem_primeFactors (e p).property).factorization_pow, Finsupp.single_apply]
  simp_rw [hterm]
  split_ifs with hq
  · rw [Finset.sum_eq_single (e.symm ⟨q, hq⟩)]
    · simp
    · intro p _ hpne
      exact ite_eq_right fun heq ↦ hpne (e.injective (Subtype.ext (by simpa using heq.symm)))
    · exact fun hnot ↦ (hnot (Finset.mem_univ _)).elim
  · exact Finset.sum_eq_zero fun p _ ↦ ite_eq_right fun (heq : q = (e p).val) ↦
      hq (heq ▸ (e p).property)

private lemma mapDivByEquiv_symm_left {m n : ℕ} (hm : m ≠ 0) (e : m.primeFactors ≃ n.primeFactors)
    {d : ℕ} (hd : d ∣ m) :
    mapDivByEquiv e.symm (mapDivByEquiv e d) = d := by
  have hd0 : d ≠ 0 := fun h0 ↦ hm (zero_dvd_iff.1 (h0 ▸ hd))
  have h1 : mapDivByEquiv e.symm (mapDivByEquiv e d) =
      ∏ q : n.primeFactors, (e.symm q).val ^ d.factorization (e.symm q).val :=
    Finset.prod_congr rfl fun q _ ↦ by rw [factorization_mapDivByEquiv e d q.val, dite_eq_left
        q.property]
  rw [h1, Fintype.prod_equiv e.symm (fun q ↦ (e.symm q).val ^ d.factorization (e.symm q).val)
    (fun p ↦ p.val ^ d.factorization p.val) (fun _ ↦ rfl),
    Finset.prod_coe_sort (s := m.primeFactors) (f := fun p ↦ p ^ d.factorization p),
    ← Finset.prod_subset (Nat.support_factorization d ▸ Nat.primeFactors_mono hd hm)]
  · exact Nat.prod_factorization_pow_eq_self hd0
  · exact fun p _ hpnot ↦ by rw [Finsupp.notMem_support_iff.1 hpnot, pow_zero]

private lemma map_mem_orderedFactorizations {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (e : m.primeFactors ≃ n.primeFactors)
    (he : ∀ p : m.primeFactors, m.factorization p.val = n.factorization (e p).val)
    {l : List ℕ} (hl : l ∈ m.orderedFactorizations) :
    l.map (mapDivByEquiv e) ∈ n.orderedFactorizations := by
  obtain ⟨hgt, hprod⟩ := (Nat.mem_orderedFactorizations hm).1 hl
  have hself : mapDivByEquiv e m = n := by
    have h1 : mapDivByEquiv e m = ∏ p : m.primeFactors, (e p).val ^ n.factorization (e p).val :=
      Finset.prod_congr rfl fun p _ ↦ by rw [he p]
    rw [h1, Fintype.prod_equiv e (fun p ↦ (e p).val ^ n.factorization (e p).val)
      (fun q ↦ q.val ^ n.factorization q.val) (fun _ ↦ rfl),
      Finset.prod_coe_sort (s := n.primeFactors) (f := fun q ↦ q ^ n.factorization q),
      ← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hn
  rw [Nat.mem_orderedFactorizations hn]
  refine ⟨fun y hy ↦ ?_, by rw [prod_map_mapDivByEquiv e l (fun x hx ↦ by have := hgt x hx; omega),
    hprod, hself]⟩
  rcases List.mem_map.1 hy with ⟨x, hx, rfl⟩
  have hne0 := mapDivByEquiv_ne_zero e x
  have hne1 : mapDivByEquiv e x ≠ 1 := fun h1 ↦ by
    have hinv := mapDivByEquiv_symm_left hm e (hprod ▸ List.dvd_prod hx)
    rw [h1] at hinv
    have h1' : mapDivByEquiv e.symm 1 = 1 := by simp [mapDivByEquiv]
    have := hgt x hx; omega
  omega

/-- **Prime-exponent invariance of Kalmár's function**: if `m` and `n` are nonzero natural numbers
whose prime factors are in bijection `e : m.primeFactors ≃ n.primeFactors` preserving $p$-adic
valuations, then `orderedFactorization m = orderedFactorization n`. -/
theorem orderedFactorization_eq_of_primeFactors_equiv {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (e : m.primeFactors ≃ n.primeFactors)
    (he : ∀ p : m.primeFactors, m.factorization p.val = n.factorization (e p).val) :
    orderedFactorization m = orderedFactorization n := by
  have he_symm : ∀ q : n.primeFactors, n.factorization q.val = m.factorization (e.symm q).val :=
    fun q ↦ by rw [he (e.symm q)]; simp
  simp_rw [orderedFactorization_apply]
  refine Finset.card_nbij' (List.map (mapDivByEquiv e)) (List.map (mapDivByEquiv e.symm))
    (fun _ hl ↦ map_mem_orderedFactorizations hm hn e he hl)
    (fun _ hl ↦ map_mem_orderedFactorizations hn hm e.symm he_symm hl)
    (fun l hl ↦ by
      rw [List.map_map]
      exact (List.map_congr_left fun x hx ↦ mapDivByEquiv_symm_left hm e
        (((Nat.mem_orderedFactorizations hm).1 hl).2 ▸ List.dvd_prod hx)).trans (List.map_id l))
    (fun l hl ↦ by
      rw [List.map_map]
      exact (List.map_congr_left fun x hx ↦ by
        simpa using mapDivByEquiv_symm_left hn e.symm
          (((Nat.mem_orderedFactorizations hn).1 hl).2 ▸ List.dvd_prod hx)).trans (List.map_id l))

/-- Swapping the exponents of two distinct primes `p, q` not dividing `N ≠ 0` preserves
`orderedFactorization`. -/
theorem orderedFactorization_prime_swap {p q N : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hN : N ≠ 0) (hpN : ¬ p ∣ N) (hqN : ¬ q ∣ N) (a b : ℕ) :
    orderedFactorization (p ^ a * q ^ b * N) = orderedFactorization (p ^ b * q ^ a * N) := by
  classical
  have hne : ∀ x y, p ^ x * q ^ y * N ≠ 0 := fun x y ↦
    mul_ne_zero (mul_ne_zero (pow_ne_zero x hp.ne_zero) (pow_ne_zero y hq.ne_zero)) hN
  have hfac : ∀ x y r, (p ^ x * q ^ y * N).factorization r =
      (if r = p then x else 0) + (if r = q then y else 0) + N.factorization r := fun x y r ↦ by
    rw [Nat.factorization_mul (mul_ne_zero (pow_ne_zero x hp.ne_zero) (pow_ne_zero y hq.ne_zero))
        hN, Nat.factorization_mul (pow_ne_zero x hp.ne_zero) (pow_ne_zero y hq.ne_zero),
      hp.factorization_pow, hq.factorization_pow]
    simp [Finsupp.single_apply]
  have hpN_fac := Nat.factorization_eq_zero_of_not_dvd hpN
  have hqN_fac := Nat.factorization_eq_zero_of_not_dvd hqN
  have hswap : ∀ r, (p ^ a * q ^ b * N).factorization r =
      (p ^ b * q ^ a * N).factorization (Equiv.swap p q r) := fun r ↦ by
    rw [hfac a b r, hfac b a (Equiv.swap p q r)]
    by_cases hrp : r = p
    · subst hrp; simp [hpq, hpq.symm, hpN_fac, hqN_fac]
    · by_cases hrq : r = q
      · subst hrq; simp [hpq, hpq.symm, hpN_fac, hqN_fac]
      · rw [Equiv.swap_apply_of_ne_of_ne hrp hrq]; simp [hrp, hrq]
  have hmem : ∀ r, r ∈ (p ^ a * q ^ b * N).primeFactors ↔
      Equiv.swap p q r ∈ (p ^ b * q ^ a * N).primeFactors := fun r ↦ by
    rw [← Nat.support_factorization, ← Nat.support_factorization, Finsupp.mem_support_iff,
      Finsupp.mem_support_iff, hswap r]
  exact orderedFactorization_eq_of_primeFactors_equiv (hne a b) (hne b a)
    ⟨fun r ↦ ⟨Equiv.swap p q r.val, (hmem r.val).1 r.property⟩,
      fun r ↦ ⟨Equiv.swap p q r.val, (hmem (Equiv.swap p q r.val)).2 (by simp [r.property])⟩,
      fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩ fun r ↦ hswap r.val

/-- Replacing a prime power `p ^ a` by `q ^ a` alongside a cofactor `N ≠ 0` divisible by neither
`p` nor `q` preserves `orderedFactorization`. -/
theorem orderedFactorization_prime_pow_mul_swap {p q N : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hN : N ≠ 0) (hpN : ¬ p ∣ N) (hqN : ¬ q ∣ N) (a : ℕ) :
    orderedFactorization (p ^ a * N) = orderedFactorization (q ^ a * N) := by
  by_cases hpq : p = q
  · subst hpq; rfl
  · simpa using orderedFactorization_prime_swap hp hq hpq hN hpN hqN a 0

/-! ### 5. Squarefree products and Ordered Bell numbers -/

/-- **Squarefree ordered factorizations and ordered Bell numbers**: for any finite set `s` of
primes, `orderedFactorization (∏ p ∈ s, p) = Nat.orderedBell #s`. -/
theorem orderedFactorization_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    orderedFactorization (∏ p ∈ s, p) = Nat.orderedBell #s := by
  generalize hk : #s = k
  induction k using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    cases k with
    | zero => obtain rfl : s = ∅ := card_eq_zero.1 hk; simp
    | succ r =>
      set n := ∏ p ∈ s, p
      have hn_gt1 : 1 < n := by
        obtain ⟨p, hp⟩ := card_pos.1 (by omega : 0 < #s)
        have hn_pos : 0 < n := Nat.pos_of_ne_zero
          (Finset.prod_ne_zero_iff.2 fun q hq ↦ (hs q hq).ne_zero)
        exact lt_of_lt_of_le (hs p hp).one_lt (Nat.le_of_dvd hn_pos (dvd_prod_of_mem _ hp))
      have hn_sq := squarefree_prod_of_primes hs
      have hn_pf := Nat.primeFactors_prod hs
      rw [orderedFactorization_eq_sum_properDivisors hn_gt1]
      have hbij : ∑ m ∈ n.properDivisors, orderedFactorization m =
          ∑ t ∈ s.powerset.erase s, orderedFactorization (∏ p ∈ t, p) := by
        symm
        refine sum_nbij' (fun t ↦ ∏ p ∈ t, p) Nat.primeFactors ?_ ?_
          (fun t ht ↦ Nat.primeFactors_prod fun p hp ↦ hs p (mem_powerset.1 (mem_erase.1 ht).2 hp))
          (fun m hm ↦ Nat.prod_primeFactors_of_squarefree
            (hn_sq.squarefree_of_dvd (Nat.mem_properDivisors.1 hm).1)) (fun _ _ ↦ rfl)
        · intro t ht
          obtain ⟨htne, htsub⟩ := mem_erase.1 ht
          have htsub' : t ⊆ s := mem_powerset.1 htsub
          have hdvd : ∏ p ∈ t, p ∣ n := prod_dvd_prod_of_subset _ _ _ htsub'
          refine Nat.mem_properDivisors.2 ⟨hdvd, lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd)
            fun heq ↦ htne ?_⟩
          rw [← Nat.primeFactors_prod fun p hp ↦ hs p (htsub' hp), heq, hn_pf]
        · intro m hm
          obtain ⟨hmdvd, hmlt⟩ := Nat.mem_properDivisors.1 hm
          have hmsq := hn_sq.squarefree_of_dvd hmdvd
          exact mem_erase.2 ⟨fun heq ↦ by
              have : m = n := by rw [← Nat.prod_primeFactors_of_squarefree hmsq, heq]
              omega,
            mem_powerset.2 (hn_pf ▸ Nat.primeFactors_mono hmdvd (by omega))⟩
      have hih : ∑ t ∈ s.powerset.erase s, orderedFactorization (∏ p ∈ t, p) =
          ∑ t ∈ s.powerset.erase s, Nat.orderedBell #t := sum_congr rfl fun t ht ↦ by
        obtain ⟨htne, htsub⟩ := mem_erase.1 ht
        have htsub' : t ⊆ s := mem_powerset.1 htsub
        exact ih #t (hk ▸ card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨htsub', htne⟩))
          (fun p hp ↦ hs p (htsub' hp)) rfl
      rw [hbij, hih]
      have hpow := Finset.sum_powerset_apply_card (fun j ↦ Nat.orderedBell j) (x := s)
      rw [← add_sum_erase _ _ (mem_powerset_self s), hk, sum_range_succ, Nat.choose_self,
        one_smul] at hpow
      simp only [smul_eq_mul] at hpow
      rw [Nat.orderedBell_succ]; omega

/-! ### 6. Chor–Lemke–Mador explicit and reduction formulas -/

/-- Prime-power evaluation: for any prime `p` and `1 ≤ c`,
`orderedFactorization (p ^ c) = 2 ^ (c - 1)`. -/
theorem orderedFactorization_prime_pow {p : ℕ} (hp : p.Prime) {c : ℕ} (hc : 1 ≤ c) :
    orderedFactorization (p ^ c) = 2 ^ (c - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hc; clear hc
  induction k with
  | zero =>
    rw [orderedFactorization_eq_sum_properDivisors (by simpa using hp.one_lt),
      pow_one, hp.properDivisors]; simp
  | succ k ih =>
    have hpd : (p ^ (k + 1 + 1)).properDivisors = (p ^ (k + 1)).divisors := by
      ext m
      rw [Nat.mem_properDivisors, Nat.mem_divisors, Nat.dvd_prime_pow hp, Nat.dvd_prime_pow hp]
      constructor
      · rintro ⟨⟨i, _, rfl⟩, hlt⟩
        have := (Nat.pow_lt_pow_iff_right hp.one_lt).1 hlt
        exact ⟨⟨i, by omega, rfl⟩, pow_ne_zero _ hp.ne_zero⟩
      · rintro ⟨⟨i, hi, rfl⟩, _⟩
        exact ⟨⟨i, by omega, rfl⟩, (Nat.pow_lt_pow_iff_right hp.one_lt).2 (by omega)⟩
    rw [orderedFactorization_eq_sum_properDivisors (one_lt_pow₀ hp.one_lt (by omega)), hpd,
      sum_divisors_orderedFactorization (one_lt_pow₀ hp.one_lt (by omega)), ih]
    simp only [Nat.add_sub_cancel, pow_succ']

private lemma prime_pow_mul_eq_one_iff {p a N : ℕ} (hp : p.Prime) :
    p ^ a * N = 1 ↔ a = 0 ∧ N = 1 := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; simp⟩
  obtain ⟨hpa, hN1⟩ := mul_eq_one.1 h
  exact ⟨by by_contra ha; exact (one_lt_pow₀ hp.one_lt ha).ne' hpa, hN1⟩

private def aAux (n : ℕ) : ℕ := (ζ * orderedFactorization) n

private lemma aAux_of_ne_one {n : ℕ} (hn : n ≠ 1) : aAux n = 2 * orderedFactorization n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [aAux]
  · rw [aAux, zeta_mul_apply, sum_divisors_orderedFactorization (by omega)]

private lemma aAux_prime_pow {p : ℕ} (hp : p.Prime) : ∀ c : ℕ, aAux (p ^ c) = 2 ^ c
  | 0 => by simp [aAux]
  | c + 1 => by
    rw [aAux_of_ne_one (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero c)).ne',
      orderedFactorization_prime_pow hp (Nat.succ_pos c)]; simp [pow_succ']

private lemma aAux_prime_pow_mul_swap {p q N : ℕ} (hp : p.Prime) (hq : q.Prime) (hN : N ≠ 0)
    (hpN : ¬ p ∣ N) (hqN : ¬ q ∣ N) (a : ℕ) :
    aAux (p ^ a * N) = aAux (q ^ a * N) := by
  by_cases h1 : p ^ a * N = 1
  · rw [h1, (prime_pow_mul_eq_one_iff hq).2 ((prime_pow_mul_eq_one_iff hp).1 h1)]
  · have h2 : q ^ a * N ≠ 1 := fun h ↦
      h1 ((prime_pow_mul_eq_one_iff hp).2 ((prime_pow_mul_eq_one_iff hq).1 h))
    rw [aAux_of_ne_one h1, aAux_of_ne_one h2,
      orderedFactorization_prime_pow_mul_swap hp hq hN hpN hqN a]

private lemma aAux_eq_two_mul_sum_primeFactors {n : ℕ} (hn : 1 < n) :
    (aAux n : ℤ) = 2 * ∑ T ∈ n.primeFactors.powerset.erase ∅,
        (-1 : ℤ) ^ (#T - 1) * (aAux (n / ∏ p ∈ T, p) : ℤ) := by
  have hmu : (μ * ((ζ * orderedFactorization : ArithmeticFunction ℕ) : ArithmeticFunction ℤ)) n =
      (orderedFactorization n : ℤ) := by
    rw [natCoe_mul, ← mul_assoc, moebius_mul_coe_zeta, one_mul, natCoe_apply]
  rw [moebius_mul_natCoe_apply (ζ * orderedFactorization) (by omega)] at hmu
  change (aAux n : ℤ) - ∑ d ∈ n.divisors.erase 1, (-(μ d : ℤ)) * (aAux (n / d) : ℤ) = _ at hmu
  have ha_eq : (aAux n : ℤ) = 2 * (orderedFactorization n : ℤ) := by
    rw [aAux_of_ne_one (by omega)]; push_cast; ring
  rw [← sum_divisors_erase_one_moebius (by omega : n ≠ 0) (fun m ↦ (aAux m : ℤ))]; linarith

private lemma sum_powerset_erase_empty_insert {A : Finset ℕ} {p : ℕ} (hp : p ∉ A)
    (g : Finset ℕ → ℤ) :
    ∑ T ∈ (insert p A).powerset.erase ∅, g T =
      g {p} + ∑ S ∈ A.powerset.erase ∅, (g S + g (insert p S)) := by
  classical
  have hdisj : Disjoint A.powerset (A.powerset.image (insert p)) :=
    Finset.disjoint_left.2 fun _ hT1 hT2 ↦ by
      rcases mem_image.1 hT2 with ⟨S, _, rfl⟩
      exact hp (mem_powerset.1 hT1 (mem_insert_self p S))
  have hfull := sum_union hdisj (f := g)
  rw [← Finset.powerset_insert, ← add_sum_erase _ _ (empty_mem_powerset (insert p A)),
    ← add_sum_erase _ _ (empty_mem_powerset A), sum_image] at hfull
  · rw [← add_sum_erase _ _ (empty_mem_powerset A), insert_empty_eq] at hfull
    rw [sum_add_distrib]; linarith
  · intro S₁ hS₁ S₂ hS₂ heq
    have hp₁ : p ∉ S₁ := fun h ↦ hp (mem_powerset.1 (mem_coe.1 hS₁) h)
    have hp₂ : p ∉ S₂ := fun h ↦ hp (mem_powerset.1 (mem_coe.1 hS₂) h)
    simpa [erase_insert hp₁, erase_insert hp₂] using congrArg (fun X ↦ X.erase p) heq

private lemma prod_mem_powerset_erase_empty {N : ℕ} {S : Finset ℕ}
    (hS : S ∈ N.primeFactors.powerset.erase ∅) :
    1 ≤ #S ∧ (∏ r ∈ S, r) ∣ N ∧ 1 < ∏ r ∈ S, r := by
  obtain ⟨hSne, hSsub⟩ := mem_erase.1 hS
  have hSsub' : S ⊆ N.primeFactors := mem_powerset.1 hSsub
  obtain ⟨r, hr⟩ := ne_empty_iff_nonempty.1 hSne
  have hpos : 0 < ∏ t ∈ S, t := Nat.pos_of_ne_zero
    (Finset.prod_ne_zero_iff.2 fun t ht ↦ (Nat.prime_of_mem_primeFactors (hSsub' ht)).ne_zero)
  exact ⟨card_pos.2 ⟨r, hr⟩,
    (prod_dvd_prod_of_subset _ _ _ hSsub').trans (Nat.prod_primeFactors_dvd N),
    lt_of_lt_of_le (Nat.prime_of_mem_primeFactors (hSsub' hr)).one_lt
      (Nat.le_of_dvd hpos (dvd_prod_of_mem _ hr))⟩

private lemma sum_primeFactors_insert {p N : ℕ} (hp : p.Prime) (hN : N ≠ 0) (hpN : ¬ p ∣ N)
    (c : ℕ) (f : ℕ → ℤ) :
    ∑ T ∈ (p ^ (c + 1) * N).primeFactors.powerset.erase ∅,
        (-1 : ℤ) ^ (#T - 1) * f ((p ^ (c + 1) * N) / ∏ r ∈ T, r) =
      f (p ^ c * N) +
        ∑ S ∈ N.primeFactors.powerset.erase ∅,
          (-1 : ℤ) ^ (#S - 1) *
            (f (p ^ (c + 1) * (N / ∏ r ∈ S, r)) - f (p ^ c * (N / ∏ r ∈ S, r))) := by
  have hp_not : p ∉ N.primeFactors := fun h ↦ hpN (Nat.dvd_of_mem_primeFactors h)
  rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hN,
    Nat.primeFactors_prime_pow (Nat.succ_ne_zero c) hp, singleton_union,
    sum_powerset_erase_empty_insert hp_not]
  have hdiv : (p ^ (c + 1) * N) / p = p ^ c * N := by
    rw [show p ^ (c + 1) * N = (p ^ c * N) * p by rw [pow_succ]; ring]
    exact Nat.mul_div_cancel _ hp.pos
  congr 1
  · simp [hdiv]
  · refine sum_congr rfl fun S hS ↦ ?_
    obtain ⟨hcard_pos, hd_dvd, hd_gt1⟩ := prod_mem_powerset_erase_empty hS
    have hpS : p ∉ S := fun h ↦ hp_not (mem_powerset.1 (mem_erase.1 hS).2 h)
    have hdiv2 : (p ^ (c + 1) * N) / ∏ r ∈ insert p S, r = p ^ c * (N / ∏ r ∈ S, r) := by
      rw [prod_insert hpS, show p ^ (c + 1) * N = (p * ∏ r ∈ S, r) * (p ^ c * (N / ∏ r ∈ S, r)) by
        rw [pow_succ]; nth_rw 1 [← Nat.mul_div_cancel' hd_dvd]; ring]
      exact Nat.mul_div_cancel_left _ (Nat.mul_pos hp.pos (by omega))
    rw [Nat.mul_div_assoc _ hd_dvd, hdiv2, card_insert_of_notMem hpS, Nat.add_sub_cancel,
      neg_one_pow_succ_sub_one hcard_pos]; ring

private lemma aAux_prime_pow_mul_rec {p N : ℕ} (hp : p.Prime) (hN : N ≠ 0) (hpN : ¬ p ∣ N)
    (m : ℕ) :
    (aAux (p ^ (m + 1) * N) : ℤ) =
      2 * ((aAux (p ^ m * N) : ℤ) +
        ∑ S ∈ N.primeFactors.powerset.erase ∅,
          (-1 : ℤ) ^ (#S - 1) *
            ((aAux (p ^ (m + 1) * (N / ∏ r ∈ S, r)) : ℤ) -
              (aAux (p ^ m * (N / ∏ r ∈ S, r)) : ℤ))) := by
  have hgt : 1 < p ^ (m + 1) * N := by
    have h1 : 1 < p ^ (m + 1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero m)
    have h2 : 1 ≤ N := Nat.pos_of_ne_zero hN; nlinarith
  rw [aAux_eq_two_mul_sum_primeFactors hgt,
    sum_primeFactors_insert hp hN hpN m (fun x ↦ (aAux x : ℤ))]

private lemma aAux_prime_pow_mul_prime_pow_mul_rec {p q N : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hN : N ≠ 0) (hpN : ¬ p ∣ N) (hqN : ¬ q ∣ N) (c d : ℕ) :
    (aAux (p ^ (c + 1) * q ^ (d + 1) * N) : ℤ) =
      2 * ((aAux (p ^ c * q ^ (d + 1) * N) : ℤ) + (aAux (p ^ (c + 1) * q ^ d * N) : ℤ) -
        (aAux (p ^ c * q ^ d * N) : ℤ) +
        ∑ S ∈ N.primeFactors.powerset.erase ∅,
          (-1 : ℤ) ^ (#S - 1) *
            ((aAux (p ^ (c + 1) * q ^ (d + 1) * (N / ∏ r ∈ S, r)) : ℤ) -
              (aAux (p ^ c * q ^ (d + 1) * (N / ∏ r ∈ S, r)) : ℤ) -
              (aAux (p ^ (c + 1) * q ^ d * (N / ∏ r ∈ S, r)) : ℤ) +
              (aAux (p ^ c * q ^ d * (N / ∏ r ∈ S, r)) : ℤ))) := by
  have hpM : ¬ p ∣ q ^ (d + 1) * N := fun h ↦
    (hp.dvd_mul.1 h).elim
      (fun hqpow ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow hqpow))) hpN
  rw [mul_assoc, aAux_prime_pow_mul_rec hp (mul_ne_zero (pow_ne_zero _ hq.ne_zero) hN) hpM c,
    sum_primeFactors_insert hq hN hqN d
      (fun x ↦ (aAux (p ^ (c + 1) * x) : ℤ) - (aAux (p ^ c * x) : ℤ))]
  simp only [mul_assoc]; congr 1; rw [← add_assoc]
  exact congrArg₂ (· + ·) (by ring) (sum_congr rfl fun _ _ ↦ by ring)

private def delannoySum (c d : ℕ) : ℕ := ∑ i ∈ range (d + 1), d.choose i * (c + i).choose i

private lemma delannoy_diff (c d : ℕ) :
    delannoySum (c + 1) d =
      delannoySum c d + ∑ j ∈ range d, d.choose (j + 1) * (c + 1 + j).choose j := by
  simp only [delannoySum]
  rw [sum_range_succ', sum_range_succ' (f := fun i ↦ d.choose i * (c + i).choose i)]
  have hsplit : ∑ j ∈ range d, d.choose (j + 1) * (c + 1 + (j + 1)).choose (j + 1) =
      (∑ j ∈ range d, d.choose (j + 1) * (c + (j + 1)).choose (j + 1)) +
        ∑ j ∈ range d, d.choose (j + 1) * (c + 1 + j).choose j := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    have hch : (c + 1 + (j + 1)).choose (j + 1) =
        (c + (j + 1)).choose (j + 1) + (c + 1 + j).choose j := by
      rw [show c + 1 + (j + 1) = (c + 1 + j) + 1 by omega, Nat.choose_succ_succ, add_comm,
        show c + (j + 1) = c + 1 + j by omega]
    rw [hch, mul_add]
  rw [hsplit]; simp only [Nat.choose_zero_right]; ring

private lemma delannoy_rec (c d : ℕ) :
    delannoySum (c + 1) (d + 1) + delannoySum c d =
      delannoySum c (d + 1) + 2 * delannoySum (c + 1) d := by
  rw [delannoy_diff c (d + 1)]
  have h1 : ∑ j ∈ range (d + 1), (d + 1).choose (j + 1) * (c + 1 + j).choose j =
      delannoySum (c + 1) d + ∑ j ∈ range (d + 1), d.choose (j + 1) * (c + 1 + j).choose j := by
    rw [delannoySum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by rw [Nat.choose_succ_succ, add_mul]
  rw [h1, sum_range_succ (f := fun j ↦ d.choose (j + 1) * (c + 1 + j).choose j),
    Nat.choose_eq_zero_of_lt (Nat.lt_succ_self d), zero_mul, add_zero]
  linarith [delannoy_diff c d]

private lemma aAux_prime_pow_mul_prime_pow {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ∀ (s c d : ℕ), c + d = s → aAux (p ^ c * q ^ d) = 2 ^ c * delannoySum c d := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro c d hcd
    cases c with
    | zero =>
      rw [pow_zero, one_mul, pow_zero, one_mul, aAux_prime_pow hq d]
      simp [delannoySum, Nat.sum_range_choose]
    | succ c =>
      cases d with
      | zero => rw [pow_zero, mul_one, aAux_prime_pow hp (c + 1)]; simp [delannoySum]
      | succ d =>
        have hrec := aAux_prime_pow_mul_prime_pow_mul_rec hp hq hpq (by decide : (1 : ℕ) ≠ 0)
          (fun h ↦ hp.ne_one (Nat.eq_one_of_dvd_one h))
          (fun h ↦ hq.ne_one (Nat.eq_one_of_dvd_one h)) c d
        simp only [mul_one, Nat.primeFactors_one, powerset_empty, erase_singleton, sum_empty,
          add_zero] at hrec
        have hdrec : (delannoySum (c + 1) (d + 1) : ℤ) + delannoySum c d =
            delannoySum c (d + 1) + 2 * delannoySum (c + 1) d := by
          exact_mod_cast delannoy_rec c d
        zify
        rw [hrec, ih (c + (d + 1)) (by omega) c (d + 1) rfl,
          ih ((c + 1) + d) (by omega) (c + 1) d rfl, ih (c + d) (by omega) c d rfl]
        push_cast; rw [pow_succ' (2 : ℤ) c]
        have := congrArg ((2 : ℤ) * (2 : ℤ) ^ c * ·) hdrec; linarith

/-- **Chor–Lemke–Mador two-prime formula (doubled form)**: for distinct primes `p, q` and
`1 ≤ c + d`, `2 * orderedFactorization (p ^ c * q ^ d)` equals
`2 ^ c * ∑ i ∈ Finset.range (d + 1), d.choose i * (c + i).choose i`. -/
theorem two_mul_orderedFactorization_prime_pow_mul_prime_pow {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) {c d : ℕ} (hcd : 1 ≤ c + d) :
    2 * orderedFactorization (p ^ c * q ^ d) =
      2 ^ c * ∑ i ∈ range (d + 1), d.choose i * (c + i).choose i := by
  have hne1 : p ^ c * q ^ d ≠ 1 := fun h1 ↦ by
    obtain ⟨hc0, hqd⟩ := (prime_pow_mul_eq_one_iff hp).1 h1
    have hd0 := ((prime_pow_mul_eq_one_iff hq).1 (by rw [mul_one]; exact hqd)).1; omega
  rw [← aAux_of_ne_one hne1]
  exact aAux_prime_pow_mul_prime_pow hp hq hpq (c + d) c d rfl

/-- **Chor–Lemke–Mador two-prime formula**: for distinct primes `p, q`, `1 ≤ c`, and `d : ℕ`,
`orderedFactorization (p ^ c * q ^ d)` equals
`2 ^ (c - 1) * ∑ i ∈ Finset.range (d + 1), d.choose i * (c + i).choose i`. -/
theorem orderedFactorization_prime_pow_mul_prime_pow {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {c : ℕ} (hc : 1 ≤ c) (d : ℕ) :
    orderedFactorization (p ^ c * q ^ d) =
      2 ^ (c - 1) * ∑ i ∈ range (d + 1), d.choose i * (c + i).choose i := by
  have h2 := two_mul_orderedFactorization_prime_pow_mul_prime_pow hp hq hpq (by omega : 1 ≤ c + d)
  rw [show 2 ^ c = 2 * 2 ^ (c - 1) by conv_lhs => rw [← Nat.sub_add_cancel hc, pow_succ'],
    mul_assoc] at h2
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2

private def trinomialKernel (c d m : ℕ) : ℤ :=
  if m ≤ c + d then (-1 : ℤ) ^ (c + d - m) * (d.choose (c + d - m) : ℤ) * (m.choose d : ℤ) else 0

private lemma trinomialKernel_succ_succ (c d m : ℕ) :
    trinomialKernel (c + 1) (d + 1) (m + 1) =
      trinomialKernel c (d + 1) m + trinomialKernel (c + 1) d m - trinomialKernel c d m := by
  unfold trinomialKernel
  split_ifs
  · set k := c + d - m
    rw [show (c + 1) + (d + 1) - (m + 1) = k + 1 by omega,
      show c + (d + 1) - m = k + 1 by omega, show (c + 1) + d - m = k + 1 by omega,
      Nat.choose_succ_succ d k, Nat.choose_succ_succ m d, pow_succ]
    push_cast; ring
  · have hm : m = c + d + 1 := by omega
    subst hm
    rw [show (c + 1) + (d + 1) - (c + d + 1 + 1) = 0 by omega,
      show c + (d + 1) - (c + d + 1) = 0 by omega, show (c + 1) + d - (c + d + 1) = 0 by omega]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one, sub_zero]
    have := Nat.choose_succ_succ (c + d + 1) d
    exact_mod_cast (by linarith : (c + d + 1 + 1).choose (d + 1) =
      (c + d + 1).choose (d + 1) + (c + d + 1).choose d)
  all_goals omega

private lemma trinomialKernel_combine {p q M : ℕ} (c d : ℕ)
    (h1 : (aAux (p ^ c * q ^ (d + 1) * M) : ℤ) =
      ∑ m ∈ range (c + (d + 1) + 1), trinomialKernel c (d + 1) m * (aAux (p ^ m * M) : ℤ))
    (h2 : (aAux (p ^ (c + 1) * q ^ d * M) : ℤ) =
      ∑ m ∈ range ((c + 1) + d + 1), trinomialKernel (c + 1) d m * (aAux (p ^ m * M) : ℤ))
    (h3 : (aAux (p ^ c * q ^ d * M) : ℤ) =
      ∑ m ∈ range (c + d + 1), trinomialKernel c d m * (aAux (p ^ m * M) : ℤ)) :
    (aAux (p ^ c * q ^ (d + 1) * M) : ℤ) + (aAux (p ^ (c + 1) * q ^ d * M) : ℤ) -
        (aAux (p ^ c * q ^ d * M) : ℤ) =
      ∑ m ∈ range (c + d + 2),
        trinomialKernel (c + 1) (d + 1) (m + 1) * (aAux (p ^ m * M) : ℤ) := by
  have h3' : (aAux (p ^ c * q ^ d * M) : ℤ) =
      ∑ m ∈ range (c + d + 2), trinomialKernel c d m * (aAux (p ^ m * M) : ℤ) := by
    rw [h3]; symm
    rw [sum_range_succ, trinomialKernel, ite_eq_right (by omega), zero_mul, add_zero]
  rw [show c + (d + 1) + 1 = c + d + 2 by omega] at h1
  rw [show (c + 1) + d + 1 = c + d + 2 by omega] at h2
  rw [h1, h2, h3', ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ by rw [trinomialKernel_succ_succ]; ring

private lemma aAux_prime_pow_mul_prime_pow_mul :
    ∀ (N : ℕ), N ≠ 0 → ∀ (s c d : ℕ), c + d = s →
      ∀ {p q : ℕ}, p.Prime → q.Prime → p ≠ q → ¬ p ∣ N → ¬ q ∣ N →
        (aAux (p ^ c * q ^ d * N) : ℤ) =
          ∑ m ∈ range (c + d + 1), trinomialKernel c d m * (aAux (p ^ m * N) : ℤ) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ihN =>
    intro hN s
    induction s using Nat.strong_induction_on with
    | ind s ihS =>
      intro c d hcd p q hp hq hpq hpN hqN
      cases c with
      | zero =>
        rw [pow_zero, one_mul, zero_add, aAux_prime_pow_mul_swap hq hp hN hqN hpN d,
          Finset.sum_eq_single d]
        · simp [trinomialKernel]
        · intro m hm hmd
          have hlt : m < d := by have := mem_range.1 hm; omega
          simp [trinomialKernel, Nat.choose_eq_zero_of_lt hlt]
        · exact fun hnot ↦ (hnot (mem_range.2 (Nat.lt_succ_self d))).elim
      | succ c =>
        cases d with
        | zero =>
          rw [pow_zero, mul_one, add_zero, Finset.sum_eq_single (c + 1)]
          · simp [trinomialKernel]
          · intro m hm hmc
            obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero
              (by have := mem_range.1 hm; omega : c + 1 + 0 - m ≠ 0)
            simp [trinomialKernel, hr]
          · exact fun hnot ↦ (hnot (mem_range.2 (Nat.lt_succ_self (c + 1)))).elim
        | succ d =>
          have hk0 : trinomialKernel (c + 1) (d + 1) 0 = 0 := by simp [trinomialKernel]
          rw [aAux_prime_pow_mul_prime_pow_mul_rec hp hq hpq hN hpN hqN c d]
          have hbase := trinomialKernel_combine c d
            (ihS (c + (d + 1)) (by omega) c (d + 1) rfl hp hq hpq hpN hqN)
            (ihS ((c + 1) + d) (by omega) (c + 1) d rfl hp hq hpq hpN hqN)
            (ihS (c + d) (by omega) c d rfl hp hq hpq hpN hqN)
          have hS_step : ∀ S ∈ N.primeFactors.powerset.erase ∅,
              (-1 : ℤ) ^ (#S - 1) * ((aAux (p ^ (c + 1) * q ^ (d + 1) * (N / ∏ r ∈ S, r)) : ℤ) -
                (aAux (p ^ c * q ^ (d + 1) * (N / ∏ r ∈ S, r)) : ℤ) -
                (aAux (p ^ (c + 1) * q ^ d * (N / ∏ r ∈ S, r)) : ℤ) +
                (aAux (p ^ c * q ^ d * (N / ∏ r ∈ S, r)) : ℤ)) =
                ∑ m ∈ range (c + d + 2), trinomialKernel (c + 1) (d + 1) (m + 1) *
                  ((-1 : ℤ) ^ (#S - 1) * ((aAux (p ^ (m + 1) * (N / ∏ r ∈ S, r)) : ℤ) -
                    (aAux (p ^ m * (N / ∏ r ∈ S, r)) : ℤ))) := by
            intro S hS
            obtain ⟨_, hD_dvd, hD_gt1⟩ := prod_mem_powerset_erase_empty hS
            set N' := N / ∏ r ∈ S, r
            have hne : N' ≠ 0 := fun h0 ↦ hN <| by
              have hmul : N' * ∏ r ∈ S, r = N := Nat.div_mul_cancel hD_dvd
              rw [h0, zero_mul] at hmul; exact hmul.symm
            have ihN' := ihN N' (Nat.div_lt_self (Nat.pos_of_ne_zero hN) hD_gt1) hne
            have hpN' : ¬ p ∣ N' := fun h ↦ hpN (h.trans (Nat.div_dvd_of_dvd hD_dvd))
            have hqN' : ¬ q ∣ N' := fun h ↦ hqN (h.trans (Nat.div_dvd_of_dvd hD_dvd))
            have htop := ihN' ((c + 1) + (d + 1)) (c + 1) (d + 1) rfl hp hq hpq hpN' hqN'
            rw [show (c + 1) + (d + 1) + 1 = (c + d + 2) + 1 by omega, sum_range_succ',
              hk0, zero_mul, add_zero] at htop
            have hbot := trinomialKernel_combine c d
              (ihN' (c + (d + 1)) c (d + 1) rfl hp hq hpq hpN' hqN')
              (ihN' ((c + 1) + d) (c + 1) d rfl hp hq hpq hpN' hqN')
              (ihN' (c + d) c d rfl hp hq hpq hpN' hqN')
            rw [show ∀ a b e f : ℤ, a - b - e + f = a - (b + e - f) from fun _ _ _ _ ↦ by ring,
              htop, hbot, ← sum_sub_distrib, Finset.mul_sum]
            exact sum_congr rfl fun _ _ ↦ by ring
          rw [hbase, sum_congr rfl hS_step, sum_comm, ← sum_add_distrib, Finset.mul_sum]; symm
          rw [show (c + 1) + (d + 1) + 1 = (c + d + 2) + 1 by omega, sum_range_succ',
            hk0, zero_mul, add_zero]
          exact sum_congr rfl fun m _ ↦ by
            rw [← Finset.mul_sum, aAux_prime_pow_mul_rec hp hN hpN m]; ring

/-- **General Chor–Lemke–Mador reduction formula**: for distinct primes `p, q` not dividing
`N ≠ 0` and all `c, d : ℕ`, `(orderedFactorization (p ^ c * q ^ d * N) : ℤ)` equals
`∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ j * (d.choose j : ℤ) * ((c + d - j).choose d : ℤ) *
(orderedFactorization (p ^ (c + d - j) * N) : ℤ)`. -/
theorem orderedFactorization_prime_pow_mul_prime_pow_mul {p q N : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hN : N ≠ 0) (hpN : ¬ p ∣ N) (hqN : ¬ q ∣ N) (c d : ℕ) :
    (orderedFactorization (p ^ c * q ^ d * N) : ℤ) =
      ∑ j ∈ range (d + 1),
        (-1 : ℤ) ^ j * (d.choose j : ℤ) * ((c + d - j).choose d : ℤ) *
          (orderedFactorization (p ^ (c + d - j) * N) : ℤ) := by
  have ha := aAux_prime_pow_mul_prime_pow_mul N hN (c + d) c d rfl hp hq hpq hpN hqN
  let K : ℕ → ℤ := fun j ↦ (-1 : ℤ) ^ j * (d.choose j : ℤ) * ((c + d - j).choose d : ℤ)
  have hsplit : ∑ m ∈ range (c + d + 1), trinomialKernel c d m * (aAux (p ^ m * N) : ℤ) =
      ∑ m ∈ Icc c (c + d), trinomialKernel c d m * (aAux (p ^ m * N) : ℤ) := by
    symm
    refine sum_subset (fun m hm ↦ mem_range.2 (by have := (mem_Icc.1 hm).2; omega)) fun m hm hI ↦ ?_
    have := mem_range.1 hm; simp only [mem_Icc, not_and_or, not_le] at hI
    simp only [trinomialKernel, ite_eq_left (by omega : m ≤ c + d),
      Nat.choose_eq_zero_of_lt (by omega : d < c + d - m), Nat.cast_zero, mul_zero, zero_mul]
  have hreindex : ∑ m ∈ Icc c (c + d), trinomialKernel c d m * (aAux (p ^ m * N) : ℤ) =
      ∑ j ∈ range (d + 1), K j * (aAux (p ^ (c + d - j) * N) : ℤ) :=
    sum_nbij' (fun m ↦ c + d - m) (fun j ↦ c + d - j)
      (fun m hm ↦ mem_range.2 (by obtain ⟨_, _⟩ := mem_Icc.1 hm; omega))
      (fun j hj ↦ mem_Icc.2 (by have := mem_range.1 hj; omega))
      (fun m hm ↦ by obtain ⟨_, _⟩ := mem_Icc.1 hm; omega)
      (fun j hj ↦ by have := mem_range.1 hj; omega)
      (fun m hm ↦ by obtain ⟨_, hle⟩ := mem_Icc.1 hm
                     simp [K, trinomialKernel, hle, show c + d - (c + d - m) = m by omega])
  rw [hsplit, hreindex] at ha
  by_cases htriv : c = 0 ∧ d = 0 ∧ N = 1
  · rcases htriv with ⟨rfl, rfl, rfl⟩; simp
  · have hlhs_ne1 : p ^ c * q ^ d * N ≠ 1 := fun h1 ↦ by
      rw [mul_assoc] at h1
      obtain ⟨hc0, hqN1⟩ := (prime_pow_mul_eq_one_iff hp).1 h1
      obtain ⟨hd0, hN1⟩ := (prime_pow_mul_eq_one_iff hq).1 hqN1
      exact htriv ⟨hc0, hd0, hN1⟩
    rw [aAux_of_ne_one hlhs_ne1] at ha
    have hrhs_eq : ∑ j ∈ range (d + 1), K j * (aAux (p ^ (c + d - j) * N) : ℤ) =
        2 * ∑ j ∈ range (d + 1), K j * (orderedFactorization (p ^ (c + d - j) * N) : ℤ) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hj)
      by_cases h1 : p ^ (c + d - j) * N = 1
      · obtain ⟨hm0, hN1⟩ := (prime_pow_mul_eq_one_iff hp).1 h1
        have hd_pos : 0 < d := by by_contra hd0; exact htriv ⟨by omega, by omega, hN1⟩
        simp [K, hm0, Nat.choose_eq_zero_of_lt hd_pos]
      · rw [aAux_of_ne_one h1]; push_cast; ring
    rw [hrhs_eq] at ha; push_cast at ha; change _ = ∑ j ∈ range (d + 1), K j * _; linarith

/-! ### 7. Concrete witnesses -/

/-- Concrete evaluation `orderedFactorization 2 = 1` (unique factorization `[2]`). -/
theorem orderedFactorization_two : orderedFactorization 2 = 1 := by
  simpa using orderedFactorization_prime_pow Nat.prime_two (by decide : 1 ≤ 1)

/-- Concrete evaluation `orderedFactorization 6 = 3` (`[6]`, `[2, 3]`, `[3, 2]`). -/
theorem orderedFactorization_six : orderedFactorization 6 = 3 := by
  have h := orderedFactorization_prod_primes (s := {2, 3}) fun p hp ↦ by
    simp only [mem_insert, mem_singleton] at hp
    exact hp.elim (· ▸ Nat.prime_two) (· ▸ Nat.prime_three)
  simpa [show ∏ p ∈ ({2, 3} : Finset ℕ), p = 6 by decide,
    show #({2, 3} : Finset ℕ) = 2 by decide] using h

/-- Concrete evaluation `orderedFactorization 12 = 8`. -/
theorem orderedFactorization_twelve : orderedFactorization 12 = 8 := by
  have h := orderedFactorization_prime_pow_mul_prime_pow Nat.prime_two Nat.prime_three
    (by decide) (by decide : 1 ≤ 2) 1
  rw [show 2 ^ 2 * 3 ^ 1 = 12 by decide] at h
  exact h.trans (by decide)

end ArithmeticFunction
