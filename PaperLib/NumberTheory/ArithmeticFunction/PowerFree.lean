module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.Data.Rat.SquarefreePart

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic

/-!
# Power-Free Integers, Gegenbauer's Asymptotic, and Rational Power-Class Representatives

This module develops the arithmetic, analytic, and group-theoretic foundations of $k$-free natural
numbers and integers, quantitative real Dirichlet series tails for the reciprocal of the Riemann
zeta function, Leopold Gegenbauer's asymptotic formula for $k$-free integer counts, and canonical
$n$-free integer representatives of rational $n$-th power classes:

1. **$k$-free natural numbers and integers (`Nat.IsKFree`, `Int.IsKFree`)**: prime-power and
   non-unit-power characterizations, zero/one/squarefree boundary cases, exponent monotonicity,
   divisor inheritance, computable decidability, unique $k$-th power core factorization
   $n = a^k b$ (`Nat.existsUnique_pow_mul_isKFree`), and the Möbius divisor-sum indicator identity
   $\sum_{d \mid n,\, d^k \mid n} \mu(d) = \mathbf{1}_{k\text{-free}}(n)$
   (`Nat.sum_divisors_ite_pow_dvd_moebius`).
2. **Real reciprocal Riemann zeta series and $p$-series tails**: real Dirichlet series evaluations
   $\sum_{d=1}^\infty \mu(d) / d^s = 1 / \mathrm{Re}\,\zeta(s)$ for $s > 1$
   (`ArithmeticFunction.hasSum_moebius_div_rpow`, `ArithmeticFunction.tsum_moebius_div_rpow`) and
   specializations to $s = k \ge 2$, together with the explicit tail bound
   $\sum_{d > x} d^{-s} \le \frac{s}{s - 1}\,x^{1 - s}$ for $s > 1$, $x \ge 1$
   (`Real.tsum_ite_lt_one_div_rpow_le`) and $O(x^{1 - s})$ asymptotics for the unsigned tail,
   Möbius tail, and Möbius partial-sum remainder.
3. **Counting $k$-free integers and Gegenbauer's theorem (`Nat.kFreeCount`)**: finiteness, two-sided
   signed integer count (`Nat.ncard_setOf_int_isKFree_and_abs_le`,
   `Int.card_filter_isKFree_Icc_eq_two_mul_kFreeCount`), exact finite Möbius formula
   $\sum_{1 \le d \le \lfloor X^{1/k} \rfloor} \mu(d)\,\lfloor X / d^k \rfloor$
   (`Nat.cast_kFreeCount_eq_sum_moebius`), explicit uniform remainder bounds
   $|Q_k(X) - X / \mathrm{Re}\,\zeta(k)| \le \frac{2k - 1}{k - 1}\,X^{1/k}$
   (`Nat.abs_kFreeCount_sub_le`) and signed-integer bound (`Int.abs_ncard_isKFree_sub_le`),
   and Gegenbauer's $O(X^{1/k})$ asymptotics (`Nat.isBigO_kFreeCount_sub`,
   `Int.isBigO_ncard_isKFree_sub`).
4. **Rational power-class representatives (`Rat.quotientPowEquivIsKFreeInt`)**: for every positive
   even exponent $n$, every coset in $\mathbb{Q}^\times / (\mathbb{Q}^\times)^n$ contains a unique
   $n$-free integer representative (`Rat.existsUnique_isKFree_int_coset`,
   `Rat.existsUnique_isKFree_int_mul_pow`), assembling into the canonical equivalence
   `Rat.quotientPowEquivIsKFreeInt` compatible at $n = 2$ with `Rat.squarefreePart`, complemented
   by concrete evaluations (`Nat.kFreeCount_two_ten`, `Nat.kFreeCount_three_ten`,
   `Int.card_filter_isKFree_Icc_two_ten`) and sharpness counterexamples at $n = 3$ and $n = 0$.

## Main declarations

- `Nat.IsKFree`, `Int.IsKFree`: $k$-free predicates on `ℕ` and `ℤ` with characterizations via
  prime powers, non-unit powers, prime factorizations, `Int.natAbs`, and `Squarefree`.
- `Nat.existsUnique_pow_mul_isKFree`, `Nat.sum_divisors_ite_pow_dvd_moebius`: unique factorization
  $n = a^k b$ ($a > 0$, $b$ $k$-free) for $k \ge 1$, $n \neq 0$, and the Möbius $k$-th power
  divisor-sum indicator identity.
- `ArithmeticFunction.hasSum_moebius_div_rpow`, `ArithmeticFunction.tsum_moebius_div_rpow`,
  `ArithmeticFunction.hasSum_moebius_div_pow`, `ArithmeticFunction.tsum_moebius_div_pow`: real
  Dirichlet series evaluations $\sum_{d=0}^\infty \mu(d) / d^s = 1 / \mathrm{Re}\,\zeta(s)$.
- `Real.summable_ite_lt_one_div_rpow`, `Real.tsum_ite_lt_one_div_rpow_le`,
  `Real.isBigO_tsum_ite_lt_one_div_rpow`, `ArithmeticFunction.abs_tsum_ite_lt_moebius_div_rpow_le`,
  `ArithmeticFunction.isBigO_tsum_ite_lt_moebius_div_rpow`,
  `ArithmeticFunction.abs_sum_Icc_moebius_div_rpow_sub_le`,
  `ArithmeticFunction.isBigO_sum_Icc_moebius_div_rpow_sub`: explicit $\frac{s}{s - 1}\,x^{1 - s}$
  tail bounds and $O(x^{1 - s})$ asymptotics.
- `Nat.kFreeCount`, `Nat.ncard_setOf_int_isKFree_and_abs_le`,
  `Int.card_filter_isKFree_Icc_eq_two_mul_kFreeCount`,
  `Nat.cast_kFreeCount_eq_sum_moebius`, `Nat.abs_kFreeCount_sub_le`, `Nat.isBigO_kFreeCount_sub`,
  `Int.abs_ncard_isKFree_sub_le`, `Int.isBigO_ncard_isKFree_sub`:
  counting functions of $k$-free natural numbers and signed integers, exact finite Möbius formula,
  explicit uniform error bounds, and Gegenbauer's $O(X^{1/k})$ theorem.
- `Rat.existsUnique_isKFree_int_mul_pow`, `Rat.existsUnique_isKFree_int_coset`,
  `Rat.quotientPowEquivIsKFreeInt`, `Rat.quotientPowEquivIsKFreeInt_two_val_eq_squarefreePart`:
  unique $n$-free integer representatives in $\mathbb{Q}^\times / (\mathbb{Q}^\times)^n$ for
  positive even $n$ and compatibility with `Rat.squarefreePart`.
- `Nat.kFreeCount_two_ten`, `Nat.kFreeCount_three_ten`, `Int.card_filter_isKFree_Icc_two_ten`,
  `Rat.isKFree_three_one_and_neg_one_same_coset`, `Rat.not_existsUnique_isKFree_three_int_coset`,
  `Rat.not_exists_isKFree_zero_int`: concrete witnesses and sharpness counterexamples.

## References

* Adrian Barquero-Sanchez, Jimmy Calvo-Monge, *The density and distribution of CM elliptic
  curves over $\mathbb{Q}$*, arXiv:2411.13526 (2024) (source licensed under CC BY 4.0).
-/

public section

/-! ### $k$-Free Natural Numbers, Core Factorization, and Möbius Indicator -/

namespace Nat

section IsKFree

/-- A natural number `n` is `k`-free (`Nat.IsKFree k n`) if no prime `k`-th power `p ^ k`
divides `n`. -/
def IsKFree (k n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ p ^ k ∣ n

/-- Definitional unfolding of `Nat.IsKFree`. -/
theorem isKFree_def (k n : ℕ) :
    IsKFree k n = (∀ p : ℕ, p.Prime → ¬ p ^ k ∣ n) := by
  rfl

/-- Equivalence characterization of `Nat.IsKFree`. -/
@[simp, grind =]
theorem isKFree_iff {k n : ℕ} :
    IsKFree k n ↔ ∀ p : ℕ, p.Prime → ¬ p ^ k ∣ n := by
  rfl

/-- Zero is not `k`-free for any `k : ℕ`, witnessed by the prime `2`. -/
theorem not_isKFree_zero_right (k : ℕ) : ¬ IsKFree k 0 :=
  fun h ↦ h 2 Nat.prime_two (dvd_zero (2 ^ k))

/-- Every `k`-free natural number is nonzero. -/
theorem IsKFree.ne_zero {k n : ℕ} (h : IsKFree k n) : n ≠ 0 :=
  fun hn ↦ not_isKFree_zero_right k (hn ▸ h)

/-- Every `k`-free natural number is strictly positive. -/
theorem IsKFree.pos {k n : ℕ} (h : IsKFree k n) : 0 < n :=
  Nat.pos_of_ne_zero h.ne_zero

/-- No natural number is `0`-free, since `2 ^ 0 = 1` divides every `n : ℕ`. -/
theorem not_isKFree_zero_left (n : ℕ) : ¬ IsKFree 0 n :=
  fun h ↦ h 2 Nat.prime_two (by simp)

/-- A natural number is `1`-free if and only if it equals `1`. -/
theorem isKFree_one_left_iff {n : ℕ} : IsKFree 1 n ↔ n = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hn1
    have hp : n.minFac.Prime := Nat.minFac_prime hn1
    exact h n.minFac hp (by simpa using Nat.minFac_dvd n)
  · rintro rfl p hp hdiv
    exact hp.not_dvd_one (by simpa using hdiv)

/-- Every `k`-free witness forces `1 ≤ k`. -/
theorem IsKFree.one_le_left {k n : ℕ} (h : IsKFree k n) : 1 ≤ k := by
  by_contra hk
  have hk0 : k = 0 := by omega
  subst hk0
  exact not_isKFree_zero_left n h

/-- For `1 ≤ k`, `1` is `k`-free. -/
theorem isKFree_one_right {k : ℕ} (hk : 1 ≤ k) : IsKFree k 1 := by
  intro p hp hdiv
  exact hp.not_dvd_one ((dvd_pow_self p (by omega : k ≠ 0)).trans hdiv)

/-- `1` is `k`-free if and only if `1 ≤ k`. -/
theorem isKFree_one_right_iff {k : ℕ} : IsKFree k 1 ↔ 1 ≤ k :=
  ⟨IsKFree.one_le_left, isKFree_one_right⟩

/-- A natural number is `2`-free if and only if it is `Squarefree`. -/
theorem isKFree_two_iff_squarefree {n : ℕ} : IsKFree 2 n ↔ Squarefree n := by
  rw [isKFree_iff, Nat.squarefree_iff_prime_squarefree]
  simp only [sq]

/-- Monotonicity of `Nat.IsKFree` in the exponent `k`. -/
theorem IsKFree.mono {k₁ k₂ n : ℕ} (hk : k₁ ≤ k₂) (h : IsKFree k₁ n) : IsKFree k₂ n :=
  fun p hp hdiv ↦ h p hp ((Nat.pow_dvd_pow p hk).trans hdiv)

/-- Any divisor of a `k`-free natural number is `k`-free. -/
theorem IsKFree.of_dvd {k d n : ℕ} (hd : d ∣ n) (hn : IsKFree k n) : IsKFree k d :=
  fun p hp hdiv ↦ hn p hp (hdiv.trans hd)

/-- Non-unit power characterization: `n` is `k`-free if and only if no `k`-th power `d ^ k` with
`1 < d` divides `n`. -/
theorem isKFree_iff_forall_gt_one {k n : ℕ} :
    IsKFree k n ↔ ∀ d : ℕ, 1 < d → ¬ d ^ k ∣ n := by
  refine ⟨fun h d hd hdiv ↦ ?_, fun h p hp ↦ h p hp.one_lt⟩
  have hp : d.minFac.Prime := Nat.minFac_prime (by omega : d ≠ 1)
  exact h d.minFac hp ((pow_dvd_pow_of_dvd (Nat.minFac_dvd d) k).trans hdiv)

/-- Prime-factorization characterization: for `1 ≤ k` and `n ≠ 0`, `n` is `k`-free if and only if
every prime valuation `n.factorization p` is strictly less than `k`. -/
theorem isKFree_iff_factorization_lt {k n : ℕ} (hk : 1 ≤ k) (hn : n ≠ 0) :
    IsKFree k n ↔ ∀ p : ℕ, n.factorization p < k := by
  rw [isKFree_iff]
  refine ⟨fun h p ↦ ?_, fun h p hp ↦ ?_⟩
  · by_cases hp : p.Prime
    · have hndvd := h p hp
      rw [hp.pow_dvd_iff_le_factorization hn] at hndvd
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime n hp]
      omega
  · rw [hp.pow_dvd_iff_le_factorization hn]
    exact not_le.mpr (h p)

/-- Bounded prime-divisor characterization: for `1 ≤ k` and `n ≠ 0`, `n` is `k`-free if and only if
no prime `p ∈ Finset.Icc 2 n` satisfies `p ^ k ∣ n`. -/
theorem isKFree_iff_Icc_two {k n : ℕ} (hk : 1 ≤ k) (hn : n ≠ 0) :
    IsKFree k n ↔ ∀ p ∈ Finset.Icc 2 n, p.Prime → ¬ p ^ k ∣ n := by
  rw [isKFree_iff]
  refine ⟨fun h p _ hp ↦ h p hp, fun h p hp hdiv ↦ ?_⟩
  have hp_le : p ≤ n :=
    (Nat.le_self_pow (by omega : k ≠ 0) p).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv)
  exact h p (Finset.mem_Icc.mpr ⟨hp.two_le, hp_le⟩) hp hdiv

/-- Computable decidability of `Nat.IsKFree k n`. -/
instance instDecidableIsKFree (k n : ℕ) : Decidable (IsKFree k n) := by
  by_cases hk : 1 ≤ k
  · by_cases hn : n = 0
    · exact isFalse (hn ▸ not_isKFree_zero_right k)
    · exact decidable_of_iff' (∀ p ∈ Finset.Icc 2 n, p.Prime → ¬ p ^ k ∣ n)
        (isKFree_iff_Icc_two hk hn)
  · exact isFalse (by
      obtain rfl : k = 0 := by omega
      exact not_isKFree_zero_left n)

private lemma eq_of_mul_add_eq {k q₁ q₂ r₁ r₂ : ℕ} (hr₁ : r₁ < k) (hr₂ : r₂ < k)
    (heq : k * q₁ + r₁ = k * q₂ + r₂) : q₁ = q₂ ∧ r₁ = r₂ := by
  have hq : q₁ = q₂ := by
    rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
    · exfalso; nlinarith
    · rfl
    · exfalso; nlinarith
  subst hq
  exact ⟨rfl, Nat.add_left_cancel heq⟩

private lemma factorization_prod_primeFactors_pow {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (e : ℕ → ℕ) (q : ℕ) :
    (∏ p ∈ s, p ^ e p).factorization q = if q ∈ s then e q else 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert p t hp_notmem ih =>
    have hp_prime : p.Prime := hs p (Finset.mem_insert_self p t)
    have ht_prime : ∀ r ∈ t, r.Prime := fun r hr ↦ hs r (Finset.mem_insert_of_mem hr)
    have hp_ne : p ^ e p ≠ 0 := pow_ne_zero _ hp_prime.ne_zero
    have ht_ne : (∏ r ∈ t, r ^ e r) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r hr ↦ pow_ne_zero _ (ht_prime r hr).ne_zero
    rw [Finset.prod_insert hp_notmem, Nat.factorization_mul hp_ne ht_ne,
      hp_prime.factorization_pow, FunLike.coe_add, Pi.add_apply, Finsupp.single_apply,
      ih ht_prime]
    by_cases hpq : p = q
    · subst hpq
      simp [hp_notmem]
    · have hqp : q ≠ p := Ne.symm hpq
      simp [hqp]

/-- Unique $k$-th power core decomposition: for `1 ≤ k` and `n ≠ 0`, `n` factors uniquely as
`a ^ k * b` with `0 < a` and `Nat.IsKFree k b`. -/
theorem existsUnique_pow_mul_isKFree {k n : ℕ} (hk : 1 ≤ k) (hn : n ≠ 0) :
    ∃! p : ℕ × ℕ, 0 < p.1 ∧ IsKFree k p.2 ∧ n = p.1 ^ k * p.2 := by
  set s := n.primeFactors
  have hs_prime : ∀ p ∈ s, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  let a : ℕ := ∏ p ∈ s, p ^ (n.factorization p / k)
  let b : ℕ := ∏ p ∈ s, p ^ (n.factorization p % k)
  have ha_pos : 0 < a := Finset.prod_pos fun p hp ↦ pow_pos (hs_prime p hp).pos _
  have hb_pos : 0 < b := Finset.prod_pos fun p hp ↦ pow_pos (hs_prime p hp).pos _
  have hb_free : IsKFree k b := by
    rw [isKFree_iff_factorization_lt hk hb_pos.ne']
    intro q
    rw [factorization_prod_primeFactors_pow hs_prime (fun p ↦ n.factorization p % k) q]
    split_ifs
    · exact Nat.mod_lt _ hk
    · omega
  have hab : n = a ^ k * b := by
    have hprod : a ^ k * b = n.factorization.prod (· ^ ·) := by
      change a ^ k * b = ∏ p ∈ n.factorization.support, p ^ n.factorization p
      rw [Nat.support_factorization, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [← pow_mul', ← pow_add, Nat.div_add_mod]
    rw [hprod, Nat.prod_factorization_pow_eq_self hn]
  refine ⟨(a, b), ⟨ha_pos, hb_free, hab⟩, ?_⟩
  rintro ⟨a₁, b₁⟩ ⟨ha₁, hb₁, hn₁⟩
  have hb₁_lt := (isKFree_iff_factorization_lt hk hb₁.ne_zero).mp hb₁
  have hb_lt := (isKFree_iff_factorization_lt hk hb_pos.ne').mp hb_free
  have hfact : ∀ p : ℕ, a₁.factorization p = a.factorization p ∧
      b₁.factorization p = b.factorization p := by
    intro p
    have heq : (a₁ ^ k * b₁).factorization p = (a ^ k * b).factorization p := by
      rw [← hn₁, ← hab]
    rw [Nat.factorization_mul (pow_ne_zero k ha₁.ne') hb₁.ne_zero,
      Nat.factorization_mul (pow_ne_zero k ha_pos.ne') hb_pos.ne',
      Nat.factorization_pow, Nat.factorization_pow] at heq
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at heq
    exact eq_of_mul_add_eq (hb₁_lt p) (hb_lt p) heq
  refine Prod.ext ?_ ?_
  · exact Nat.eq_of_factorization_eq ha₁.ne' ha_pos.ne' fun p ↦ (hfact p).1
  · exact Nat.eq_of_factorization_eq hb₁.ne_zero hb_pos.ne' fun p ↦ (hfact p).2

/-- Möbius divisor-sum indicator identity for $k$-free positive integers: for `1 ≤ k` and
`1 ≤ n`, summing `μ(d)` over the positive divisors `d` of `n` satisfying `d ^ k ∣ n` yields `1` if
`n` is `k`-free and `0` otherwise. -/
theorem sum_divisors_ite_pow_dvd_moebius {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (∑ d ∈ n.divisors, if d ^ k ∣ n then (ArithmeticFunction.moebius d : ℤ) else 0) =
      if IsKFree k n then 1 else 0 := by
  open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta in
  have hn0 : n ≠ 0 := by omega
  obtain ⟨⟨a, b⟩, h_ab_spec, huniq⟩ := existsUnique_pow_mul_isKFree hk hn0
  have ha_pos : 0 < a := h_ab_spec.1
  have hb_free : IsKFree k b := h_ab_spec.2.1
  have hab : n = a ^ k * b := h_ab_spec.2.2
  have hdvd_iff : ∀ d : ℕ, d ^ k ∣ n ↔ d ∣ a := by
    intro d
    refine ⟨fun hd ↦ ?_, fun hd ↦ (pow_dvd_pow_of_dvd hd k).trans ⟨b, hab⟩⟩
    have hd0 : d ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega : k ≠ 0)] at hd
      exact hn0 (zero_dvd_iff.mp hd)
    rw [← Nat.factorization_le_iff_dvd hd0 ha_pos.ne']
    intro p
    have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero k hd0) hn0).mpr hd p
    rw [hab, Nat.factorization_mul (pow_ne_zero k ha_pos.ne') hb_free.ne_zero,
      Nat.factorization_pow, Nat.factorization_pow] at hle
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hle
    have hbp : b.factorization p < k :=
      (isKFree_iff_factorization_lt hk hb_free.ne_zero).mp hb_free p
    by_contra! hlt
    nlinarith
  have han : a ∣ n := (dvd_pow_self a (by omega : k ≠ 0)).trans ⟨b, hab⟩
  have hsum_eq :
      (∑ d ∈ n.divisors, if d ^ k ∣ n then (μ d : ℤ) else 0) = ∑ d ∈ a.divisors, (μ d : ℤ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, hdvd_iff]
    exact ⟨fun ⟨_, hda⟩ ↦ ⟨hda, ha_pos.ne'⟩, fun ⟨hda, _⟩ ↦ ⟨⟨hda.trans han, hn0⟩, hda⟩⟩
  have hmoeb : (∑ d ∈ a.divisors, (μ d : ℤ)) = if a = 1 then 1 else 0 := by
    have hconv : ((μ * (ζ : ArithmeticFunction ℤ)) a) = ∑ d ∈ a.divisors, (μ d : ℤ) :=
      ArithmeticFunction.coe_mul_zeta_apply
    rw [← hconv, ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  have ha_one_iff : a = 1 ↔ IsKFree k n := by
    refine ⟨fun ha1 ↦ ?_, fun hn_free ↦ ?_⟩
    · rw [hab, ha1, one_pow, one_mul]
      exact hb_free
    · have heq := huniq (1, n) ⟨one_pos, hn_free, by simp⟩
      exact (Prod.mk.inj heq).1.symm
  rw [hsum_eq, hmoeb]
  simp only [ha_one_iff]

end IsKFree

end Nat

/-! ### $k$-Free Integers -/

namespace Int

/-- An integer `z` is `k`-free (`Int.IsKFree k z`) if no prime `k`-th power `(p : ℤ) ^ k`
divides `z`. -/
def IsKFree (k : ℕ) (z : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ k ∣ z

/-- Definitional unfolding of `Int.IsKFree`. -/
theorem isKFree_def (k : ℕ) (z : ℤ) :
    IsKFree k z = (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ k ∣ z) := by
  rfl

/-- Equivalence characterization of `Int.IsKFree`. -/
@[grind =]
theorem isKFree_iff {k : ℕ} {z : ℤ} :
    IsKFree k z ↔ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ k ∣ z := by
  rfl

/-- Zero is not `k`-free in `ℤ` for any `k : ℕ`. -/
theorem not_isKFree_zero_right (k : ℕ) : ¬ IsKFree k 0 :=
  fun h ↦ h 2 Nat.prime_two (dvd_zero ((2 : ℤ) ^ k))

/-- Every `k`-free integer is nonzero. -/
theorem IsKFree.ne_zero {k : ℕ} {z : ℤ} (h : IsKFree k z) : z ≠ 0 :=
  fun hz ↦ not_isKFree_zero_right k (hz ▸ h)

/-- No integer is `0`-free, since `(2 : ℤ) ^ 0 = 1` divides every `z : ℤ`. -/
theorem not_isKFree_zero_left (z : ℤ) : ¬ IsKFree 0 z :=
  fun h ↦ h 2 Nat.prime_two (by simp)

/-- Negation invariance of `Int.IsKFree`. -/
@[simp, grind =]
theorem isKFree_neg {k : ℕ} {z : ℤ} : IsKFree k (-z) ↔ IsKFree k z := by
  simp [isKFree_iff]

/-- Compatibility of `Int.IsKFree` with `Nat.IsKFree` under `Nat.cast`. -/
@[simp, grind =]
theorem isKFree_natCast {k n : ℕ} : IsKFree k (n : ℤ) ↔ Nat.IsKFree k n := by
  simp only [isKFree_iff, Nat.isKFree_iff]
  refine forall₂_congr fun p _ ↦ not_congr ?_
  exact_mod_cast Iff.rfl

/-- An integer `z` is `k`-free if and only if its absolute value `z.natAbs` is `k`-free in `ℕ`. -/
theorem isKFree_iff_natAbs {k : ℕ} {z : ℤ} : IsKFree k z ↔ Nat.IsKFree k z.natAbs := by
  rcases Int.natAbs_eq z with h | h
  · conv_lhs => rw [h]
    exact isKFree_natCast
  · conv_lhs => rw [h]
    exact isKFree_neg.trans isKFree_natCast

/-- Computable decidability of `Int.IsKFree k z` via `z.natAbs`. -/
instance instDecidableIsKFree (k : ℕ) (z : ℤ) : Decidable (IsKFree k z) := by
  exact decidable_of_iff' (Nat.IsKFree k z.natAbs) isKFree_iff_natAbs

/-- For `1 ≤ k`, `(1 : ℤ)` is `k`-free. -/
theorem isKFree_one_right {k : ℕ} (hk : 1 ≤ k) : IsKFree k 1 :=
  isKFree_natCast.mpr (Nat.isKFree_one_right hk)

/-- For `1 ≤ k`, `(-1 : ℤ)` is `k`-free. -/
theorem isKFree_neg_one_right {k : ℕ} (hk : 1 ≤ k) : IsKFree k (-1) :=
  isKFree_neg.mpr (isKFree_one_right hk)

/-- Monotonicity of `Int.IsKFree` in the exponent `k`. -/
theorem IsKFree.mono {k₁ k₂ : ℕ} {z : ℤ} (hk : k₁ ≤ k₂) (h : IsKFree k₁ z) : IsKFree k₂ z :=
  isKFree_iff_natAbs.mpr ((isKFree_iff_natAbs.mp h).mono hk)

/-- Any integer divisor of a `k`-free integer is `k`-free. -/
theorem IsKFree.of_dvd {k : ℕ} {d z : ℤ} (hd : d ∣ z) (hz : IsKFree k z) : IsKFree k d :=
  isKFree_iff_natAbs.mpr ((isKFree_iff_natAbs.mp hz).of_dvd (Int.natAbs_dvd_natAbs.mpr hd))

/-- An integer is `2`-free if and only if it is `Squarefree`. -/
theorem isKFree_two_iff_squarefree {z : ℤ} : IsKFree 2 z ↔ Squarefree z := by
  rw [isKFree_iff_natAbs, Nat.isKFree_two_iff_squarefree, Int.squarefree_natAbs]

/-- Non-unit power characterization in `ℤ`: `z` is `k`-free if and only if no `k`-th power
`(d : ℤ) ^ k` with `1 < d` divides `z`. -/
theorem isKFree_iff_forall_gt_one {k : ℕ} {z : ℤ} :
    IsKFree k z ↔ ∀ d : ℕ, 1 < d → ¬ (d : ℤ) ^ k ∣ z := by
  rw [isKFree_iff_natAbs, Nat.isKFree_iff_forall_gt_one]
  refine forall₂_congr fun d _ ↦ not_congr ?_
  rw [← Int.natCast_pow, Int.ofNat_dvd_left]

end Int

/-! ### Real Riemann Zeta Reciprocal and Quantitative $p$-Series Tails -/

namespace Real

/-- For `1 < s` and any cutoff `x : ℝ`, the real $p$-series tail
`d ↦ if x < (d : ℝ) then 1 / (d : ℝ) ^ s else 0` is summable. -/
theorem summable_ite_lt_one_div_rpow {s : ℝ} (hs : 1 < s) (x : ℝ) :
    Summable (fun d : ℕ ↦ if x < (d : ℝ) then 1 / (d : ℝ) ^ s else 0) := by
  refine Summable.of_nonneg_of_le (fun d ↦ ?_) (fun d ↦ ?_)
    (Real.summable_one_div_nat_rpow.mpr hs)
  · split_ifs <;> positivity
  · split_ifs
    · exact le_rfl
    · positivity

private lemma one_div_succ_rpow_le_sub_div {s : ℝ} (hs : 1 < s) {m : ℕ} (hm : 1 ≤ m) :
    1 / ((m + 1 : ℕ) : ℝ) ^ s ≤
      ((m : ℝ) ^ (1 - s) - ((m + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (1 - s)) (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) :=
    continuousOn_id.rpow_const fun t ht ↦ Or.inl (hm_pos.trans_le ht.1).ne'
  have hderiv : ∀ t ∈ Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
      HasDerivAt (fun t : ℝ ↦ t ^ (1 - s)) ((1 - s) * t ^ (1 - s - 1)) t :=
    fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (hm_pos.trans ht.1).ne')
  obtain ⟨c, ⟨hcm, hcm1⟩, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - s))
    (fun t : ℝ ↦ (1 - s) * t ^ (1 - s - 1)) hlt hcont hderiv
  have hc_pos : 0 < c := hm_pos.trans hcm
  have hdenom : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
  rw [hdenom, div_one] at hc_eq
  have hsub : ((m : ℝ) ^ (1 - s) - ((m + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1) = 1 / c ^ s := by
    have hs1 : s - 1 ≠ 0 := by linarith
    have hc_pow : c ^ (1 - s - 1) = 1 / c ^ s := by
      rw [show 1 - s - 1 = -s by ring, Real.rpow_neg hc_pos.le, one_div]
    rw [hc_pow] at hc_eq
    rw [div_eq_iff hs1]
    linarith
  rw [hsub]
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hc_pos s)
    (Real.rpow_le_rpow hc_pos.le hcm1.le (by linarith))

private lemma sum_range_one_div_add_two_rpow_le {s : ℝ} (hs : 1 < s) {N : ℕ} (hN : 1 ≤ N)
    (K : ℕ) :
    (∑ k ∈ Finset.range K, 1 / ((N + 2 + k : ℕ) : ℝ) ^ s) ≤
      ((N + 1 : ℕ) : ℝ) ^ (1 - s) / (s - 1) := by
  have htele : ∀ K : ℕ,
      (∑ k ∈ Finset.range K,
        (((N + 1 + k : ℕ) : ℝ) ^ (1 - s) - ((N + 2 + k : ℕ) : ℝ) ^ (1 - s)) / (s - 1)) =
        (((N + 1 : ℕ) : ℝ) ^ (1 - s) - ((N + 1 + K : ℕ) : ℝ) ^ (1 - s)) / (s - 1) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      have hcast : ((N + 2 + K : ℕ) : ℝ) = ((N + 1 + (K + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : N + 2 + K = N + 1 + (K + 1))
      rw [hcast]
      ring
  calc
    (∑ k ∈ Finset.range K, 1 / ((N + 2 + k : ℕ) : ℝ) ^ s)
      ≤ ∑ k ∈ Finset.range K,
          (((N + 1 + k : ℕ) : ℝ) ^ (1 - s) - ((N + 2 + k : ℕ) : ℝ) ^ (1 - s)) / (s - 1) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hsucc : N + 2 + k = (N + 1 + k) + 1 := by omega
        rw [hsucc]
        exact one_div_succ_rpow_le_sub_div hs (by omega : 1 ≤ N + 1 + k)
    _ = (((N + 1 : ℕ) : ℝ) ^ (1 - s) - ((N + 1 + K : ℕ) : ℝ) ^ (1 - s)) / (s - 1) := htele K
    _ ≤ ((N + 1 : ℕ) : ℝ) ^ (1 - s) / (s - 1) := by
        have hnonneg : 0 ≤ ((N + 1 + K : ℕ) : ℝ) ^ (1 - s) := by positivity
        exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- Explicit quantitative upper bound on the real $p$-series tail: for `1 < s` and `1 ≤ x`,
`∑' d : ℕ, (if x < (d : ℝ) then 1 / (d : ℝ) ^ s else 0) ≤ (s / (s - 1)) * x ^ (1 - s)`. -/
theorem tsum_ite_lt_one_div_rpow_le {s x : ℝ} (hs : 1 < s) (hx : 1 ≤ x) :
    (∑' d : ℕ, if x < (d : ℝ) then 1 / (d : ℝ) ^ s else 0) ≤
      (s / (s - 1)) * x ^ (1 - s) := by
  set f : ℕ → ℝ := fun d ↦ if x < (d : ℝ) then 1 / (d : ℝ) ^ s else 0
  have hf_nonneg : ∀ d : ℕ, 0 ≤ f d := fun d ↦ by simp only [f]; split_ifs <;> positivity
  set N : ℕ := ⌊x⌋₊
  have hx0 : 0 ≤ x := by linarith
  have hN1 : 1 ≤ N := (Nat.le_floor_iff hx0).mpr (by simpa using hx)
  have hx_lt_N1 : x < ((N + 1 : ℕ) : ℝ) := by
    simpa [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one x
  have hx_pos : 0 < x := by linarith
  have h_N1_le_x_rpow : ((N + 1 : ℕ) : ℝ) ^ (1 - s) ≤ x ^ (1 - s) :=
    Real.rpow_le_rpow_of_nonpos hx_pos hx_lt_N1.le (by linarith)
  have hfirst : f (N + 1) ≤ x ^ (1 - s) := by
    simp only [f, hx_lt_N1, ↓reduceIte]
    calc
      1 / ((N + 1 : ℕ) : ℝ) ^ s ≤ 1 / x ^ s :=
        one_div_le_one_div_of_le (Real.rpow_pos_of_pos hx_pos s)
          (Real.rpow_le_rpow hx_pos.le hx_lt_N1.le (by linarith))
      _ = x ^ (-s) := by rw [one_div, Real.rpow_neg hx_pos.le]
      _ ≤ x ^ (1 - s) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hsum_eq : ∀ K : ℕ,
      (∑ d ∈ Finset.range (N + 2 + K), f d) =
        f (N + 1) + ∑ k ∈ Finset.range K, 1 / ((N + 2 + k : ℕ) : ℝ) ^ s := by
    intro K
    induction K with
    | zero =>
      have hN20 : N + 2 + 0 = (N + 1) + 1 := by omega
      rw [hN20, Finset.sum_range_succ, Finset.sum_range_zero, add_zero]
      have hzero : (∑ d ∈ Finset.range (N + 1), f d) = 0 := by
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        have hnot_lt : ¬ x < (d : ℝ) := not_lt.mpr
          ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))).trans (Nat.floor_le hx0))
        simp only [f, hnot_lt, ↓reduceIte]
      rw [hzero, zero_add]
    | succ K ih =>
      have hN2_succ : N + 2 + (K + 1) = (N + 2 + K) + 1 := by omega
      rw [hN2_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]
      congr 2
      have hk_gt : x < ((N + 2 + K : ℕ) : ℝ) :=
        hx_lt_N1.trans_le (by exact_mod_cast (by omega : N + 1 ≤ N + 2 + K))
      simp only [f, hk_gt, ↓reduceIte]
  have hrange : ∀ K : ℕ, (∑ d ∈ Finset.range (N + 2 + K), f d) ≤ (s / (s - 1)) * x ^ (1 - s) := by
    intro K
    rw [hsum_eq K]
    have htail := (sum_range_one_div_add_two_rpow_le hs hN1 K).trans
      (div_le_div_of_nonneg_right h_N1_le_x_rpow (by linarith))
    have hcomb : x ^ (1 - s) + x ^ (1 - s) / (s - 1) = (s / (s - 1)) * x ^ (1 - s) := by
      have hs1 : s - 1 ≠ 0 := by linarith
      field_simp
      ring
    linarith
  refine Real.tsum_le_of_sum_le hf_nonneg fun F ↦ ?_
  have hsub : F ⊆ Finset.range (N + 2 + F.sup id) := by
    intro d hd
    rw [Finset.mem_range]
    have hsup : d ≤ F.sup id := Finset.le_sup (f := id) hd
    omega
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ ↦ hf_nonneg d).trans
    (hrange (F.sup id))

/-- For `1 < s`, the real $p$-series tail is `O(x ^ (1 - s))` as `x → ∞`. -/
theorem isBigO_tsum_ite_lt_one_div_rpow {s : ℝ} (hs : 1 < s) :
    (fun x : ℝ ↦ ∑' d : ℕ, if x < (d : ℝ) then 1 / (d : ℝ) ^ s else 0)
      =O[Filter.atTop] (fun x : ℝ ↦ x ^ (1 - s)) := by
  refine Asymptotics.IsBigO.of_bound (s / (s - 1)) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  have hnonneg : 0 ≤ ∑' d : ℕ, if x < (d : ℝ) then 1 / (d : ℝ) ^ s else 0 :=
    tsum_nonneg fun d ↦ by split_ifs <;> positivity
  have hrpow : 0 ≤ x ^ (1 - s) := by positivity
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hrpow]
  exact tsum_ite_lt_one_div_rpow_le hs hx

end Real

namespace ArithmeticFunction

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta LSeries.notation ComplexOrder

/-- For real `s > 1`, the real Möbius Dirichlet series `∑ d, μ(d) / d ^ s` sums to
`1 / (riemannZeta s).re` (with the `d = 0` term equal to `0`). -/
theorem hasSum_moebius_div_rpow {s : ℝ} (hs : 1 < s) :
    HasSum (fun d : ℕ ↦ (μ d : ℝ) / (d : ℝ) ^ s) (1 / (riemannZeta s).re) := by
  have hsC : 1 < (s : ℂ).re := by simpa using hs
  have hsum : LSeriesHasSum ↗μ (s : ℂ) (LSeries ↗μ (s : ℂ)) :=
    (LSeriesSummable_moebius_iff.mpr hsC).LSeriesHasSum
  have hmul := LSeries_zeta_mul_Lseries_moebius hsC
  rw [LSeries_zeta_eq_riemannZeta hsC] at hmul
  have hpos := riemannZeta_pos_of_one_lt hs
  obtain ⟨hre_pos, him_zero⟩ := Complex.pos_iff.mp hpos
  have hzeta_real : riemannZeta (s : ℂ) = ((riemannZeta (s : ℂ)).re : ℂ) :=
    Complex.ext rfl him_zero.symm
  rw [hzeta_real] at hmul
  have hval : LSeries ↗μ (s : ℂ) = ((1 / (riemannZeta (s : ℂ)).re : ℝ) : ℂ) := by
    rw [eq_inv_of_mul_eq_one_right hmul]
    push_cast
    rw [one_div]
  rw [hval] at hsum
  refine Complex.hasSum_ofReal.mp (hsum.congr_fun fun d ↦ ?_)
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · simp only [LSeries.term, hd, ↓reduceIte]
    rw [Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_cpow (Nat.cast_nonneg d),
      Complex.ofReal_natCast]

/-- Summability of the real Möbius Dirichlet series `d ↦ (μ d : ℝ) / (d : ℝ) ^ s` for `1 < s`. -/
theorem summable_moebius_div_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun d : ℕ ↦ (μ d : ℝ) / (d : ℝ) ^ s) :=
  (hasSum_moebius_div_rpow hs).summable

/-- `tsum` evaluation of the real Möbius Dirichlet series:
`(∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ s) = 1 / (riemannZeta s).re` for `1 < s`. -/
theorem tsum_moebius_div_rpow {s : ℝ} (hs : 1 < s) :
    (∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ s) = 1 / (riemannZeta s).re :=
  (hasSum_moebius_div_rpow hs).tsum_eq

/-- Specialization of `ArithmeticFunction.hasSum_moebius_div_rpow` to natural exponents `2 ≤ k`. -/
theorem hasSum_moebius_div_pow {k : ℕ} (hk : 2 ≤ k) :
    HasSum (fun d : ℕ ↦ (μ d : ℝ) / (d : ℝ) ^ k) (1 / (riemannZeta k).re) := by
  have hs : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  simpa [Real.rpow_natCast] using hasSum_moebius_div_rpow hs

/-- Summability of `d ↦ (μ d : ℝ) / (d : ℝ) ^ k` for `2 ≤ k`. -/
theorem summable_moebius_div_pow {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun d : ℕ ↦ (μ d : ℝ) / (d : ℝ) ^ k) :=
  (hasSum_moebius_div_pow hk).summable

/-- `tsum` evaluation `(∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ k) = 1 / (riemannZeta k).re` for
`2 ≤ k`. -/
theorem tsum_moebius_div_pow {k : ℕ} (hk : 2 ≤ k) :
    (∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ k) = 1 / (riemannZeta k).re :=
  (hasSum_moebius_div_pow hk).tsum_eq

/-- For `1 < s` and any cutoff `x : ℝ`, the Möbius Dirichlet series tail
`d ↦ if x < (d : ℝ) then (μ d : ℝ) / (d : ℝ) ^ s else 0` is summable. -/
theorem summable_ite_lt_moebius_div_rpow {s : ℝ} (hs : 1 < s) (x : ℝ) :
    Summable (fun d : ℕ ↦ if x < (d : ℝ) then (μ d : ℝ) / (d : ℝ) ^ s else 0) := by
  refine Summable.of_norm_bounded (Real.summable_ite_lt_one_div_rpow hs x) fun d ↦ ?_
  split_ifs
  · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ (d : ℝ) ^ s)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast abs_moebius_le_one
  · simp

/-- Explicit upper bound on the Möbius Dirichlet series tail for `1 < s` and `1 ≤ x`. -/
theorem abs_tsum_ite_lt_moebius_div_rpow_le {s x : ℝ} (hs : 1 < s) (hx : 1 ≤ x) :
    |∑' d : ℕ, if x < (d : ℝ) then (μ d : ℝ) / (d : ℝ) ^ s else 0| ≤
      (s / (s - 1)) * x ^ (1 - s) := by
  have hnorm_sum : Summable (fun d : ℕ ↦
      ‖if x < (d : ℝ) then (μ d : ℝ) / (d : ℝ) ^ s else 0‖) :=
    (summable_ite_lt_moebius_div_rpow hs x).norm
  rw [← Real.norm_eq_abs]
  calc
    ‖∑' d : ℕ, if x < (d : ℝ) then (μ d : ℝ) / (d : ℝ) ^ s else 0‖
      ≤ ∑' d : ℕ, ‖if x < (d : ℝ) then (μ d : ℝ) / (d : ℝ) ^ s else 0‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' d : ℕ, if x < (d : ℝ) then 1 / (d : ℝ) ^ s else 0 := by
        refine hnorm_sum.tsum_le_tsum (fun d ↦ ?_) (Real.summable_ite_lt_one_div_rpow hs x)
        split_ifs
        · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ (d : ℝ) ^ s)]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact_mod_cast abs_moebius_le_one
        · simp
    _ ≤ (s / (s - 1)) * x ^ (1 - s) := Real.tsum_ite_lt_one_div_rpow_le hs hx

/-- For `1 < s`, the Möbius Dirichlet series tail is `O(x ^ (1 - s))` as `x → ∞`. -/
theorem isBigO_tsum_ite_lt_moebius_div_rpow {s : ℝ} (hs : 1 < s) :
    (fun x : ℝ ↦ ∑' d : ℕ, if x < (d : ℝ) then (μ d : ℝ) / (d : ℝ) ^ s else 0)
      =O[Filter.atTop] (fun x : ℝ ↦ x ^ (1 - s)) := by
  refine Asymptotics.IsBigO.of_bound (s / (s - 1)) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  have hrpow : 0 ≤ x ^ (1 - s) := by positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrpow]
  exact abs_tsum_ite_lt_moebius_div_rpow_le hs hx

/-- Exact remainder identity for partial sums of the real Möbius Dirichlet series: for `1 < s` and
`0 ≤ x`, subtracting `1 / (riemannZeta s).re` from the partial sum up to `⌊x⌋₊` leaves the negated
tail above `x`. -/
theorem sum_Icc_moebius_div_rpow_sub_eq_neg_tsum {s x : ℝ} (hs : 1 < s) (hx : 0 ≤ x) :
    (∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (μ d : ℝ) / (d : ℝ) ^ s) - 1 / (riemannZeta s).re =
      -∑' d : ℕ, if x < (d : ℝ) then (μ d : ℝ) / (d : ℝ) ^ s else 0 := by
  set headF : ℕ → ℝ := fun d ↦ if d ∈ Finset.Icc 1 ⌊x⌋₊ then (μ d : ℝ) / (d : ℝ) ^ s else 0
  set tailF : ℕ → ℝ := fun d ↦ if x < (d : ℝ) then (μ d : ℝ) / (d : ℝ) ^ s else 0
  have hhead_eq : (∑ d ∈ Finset.Icc 1 ⌊x⌋₊, headF d) =
      ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (μ d : ℝ) / (d : ℝ) ^ s :=
    Finset.sum_congr rfl fun d hd ↦ by simp only [headF, hd, ↓reduceIte]
  have hhead_sum : HasSum headF (∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (μ d : ℝ) / (d : ℝ) ^ s) :=
    hhead_eq ▸ hasSum_sum_of_ne_finset_zero fun d hd ↦ by simp only [headF, hd, ↓reduceIte]
  have htail_sum : HasSum tailF (∑' d : ℕ, tailF d) :=
    (summable_ite_lt_moebius_div_rpow hs x).hasSum
  have hpointwise : (fun d : ℕ ↦ headF d + tailF d) = fun d : ℕ ↦ (μ d : ℝ) / (d : ℝ) ^ s := by
    ext d
    rcases eq_or_ne d 0 with rfl | hd0
    · have hnot : ¬ x < (0 : ℝ) := not_lt.mpr hx
      simp [headF, tailF, hnot]
    · by_cases hdx : (d : ℝ) ≤ x
      · have hmem : d ∈ Finset.Icc 1 ⌊x⌋₊ :=
          Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hd0, (Nat.le_floor_iff hx).mpr hdx⟩
        have hnot_lt : ¬ x < (d : ℝ) := not_lt.mpr hdx
        simp only [headF, tailF, hmem, hnot_lt, ↓reduceIte, add_zero]
      · have hlt : x < (d : ℝ) := lt_of_not_ge hdx
        have hnotmem : d ∉ Finset.Icc 1 ⌊x⌋₊ := fun hm ↦
          hdx ((Nat.le_floor_iff hx).mp (Finset.mem_Icc.mp hm).2)
        simp only [headF, tailF, hnotmem, hlt, ↓reduceIte, zero_add]
  have hadd := (hhead_sum.add htail_sum).tsum_eq
  rw [hpointwise, tsum_moebius_div_rpow hs] at hadd
  linarith

/-- Explicit remainder bound for partial sums of the real Möbius Dirichlet series for `1 < s` and
`1 ≤ x`. -/
theorem abs_sum_Icc_moebius_div_rpow_sub_le {s x : ℝ} (hs : 1 < s) (hx : 1 ≤ x) :
    |(∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (μ d : ℝ) / (d : ℝ) ^ s) - 1 / (riemannZeta s).re| ≤
      (s / (s - 1)) * x ^ (1 - s) := by
  rw [sum_Icc_moebius_div_rpow_sub_eq_neg_tsum hs (by linarith), abs_neg]
  exact abs_tsum_ite_lt_moebius_div_rpow_le hs hx

/-- For `1 < s`, the partial-sum error `(∑ d ∈ Finset.Icc 1 ⌊x⌋₊, μ(d) / d ^ s) - 1 / Re ζ(s)` is
`O(x ^ (1 - s))` as `x → ∞`. -/
theorem isBigO_sum_Icc_moebius_div_rpow_sub {s : ℝ} (hs : 1 < s) :
    (fun x : ℝ ↦ (∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (μ d : ℝ) / (d : ℝ) ^ s) - 1 / (riemannZeta s).re)
      =O[Filter.atTop] (fun x : ℝ ↦ x ^ (1 - s)) := by
  refine Asymptotics.IsBigO.of_bound (s / (s - 1)) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  have hrpow : 0 ≤ x ^ (1 - s) := by positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrpow]
  exact abs_sum_Icc_moebius_div_rpow_sub_le hs hx

end ArithmeticFunction

/-! ### Counting $k$-Free Integers and Gegenbauer's Asymptotic Formula -/

namespace Nat

section Gegenbauer

open scoped ArithmeticFunction.Moebius

/-- Counting function `Q_k(X)` of `k`-free natural numbers `n ≤ X`. -/
noncomputable def kFreeCount (k : ℕ) (X : ℝ) : ℕ :=
  {n : ℕ | IsKFree k n ∧ (n : ℝ) ≤ X}.ncard

/-- Definitional unfolding of `Nat.kFreeCount`. -/
theorem kFreeCount_def (k : ℕ) (X : ℝ) :
    kFreeCount k X = {n : ℕ | IsKFree k n ∧ (n : ℝ) ≤ X}.ncard := by
  rfl

private lemma setOf_isKFree_and_le_eq_coe_filter (k : ℕ) (X : ℝ) :
    {n : ℕ | IsKFree k n ∧ (n : ℝ) ≤ X} =
      (((Finset.Icc 1 ⌊X⌋₊).filter (IsKFree k) : Finset ℕ) : Set ℕ) := by
  ext n
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨hfree, hnX⟩ ↦ ?_, fun ⟨⟨_, hn_le⟩, hfree⟩ ↦ ⟨hfree, ?_⟩⟩
  · have hX0 : 0 ≤ X := (Nat.cast_nonneg n).trans hnX
    exact ⟨⟨hfree.pos, (Nat.le_floor_iff hX0).mpr hnX⟩, hfree⟩
  · have hX0 : 0 ≤ X := by
      by_contra! hneg
      rw [Nat.floor_of_nonpos hneg.le] at hn_le
      exact absurd (hfree.pos.trans_le hn_le) (by decide)
    exact (Nat.cast_le.mpr hn_le).trans (Nat.floor_le hX0)

/-- The set `{n : ℕ | Nat.IsKFree k n ∧ (n : ℝ) ≤ X}` is finite for all `k : ℕ` and `X : ℝ`. -/
theorem finite_setOf_isKFree_and_le (k : ℕ) (X : ℝ) :
    {n : ℕ | IsKFree k n ∧ (n : ℝ) ≤ X}.Finite := by
  rw [setOf_isKFree_and_le_eq_coe_filter]
  exact Finset.finite_toSet _

/-- Computable `Finset` cardinality formula for `Nat.kFreeCount k X`. -/
theorem kFreeCount_eq_card_filter_Icc (k : ℕ) (X : ℝ) :
    kFreeCount k X = ((Finset.Icc 1 ⌊X⌋₊).filter (IsKFree k)).card := by
  rw [kFreeCount_def, setOf_isKFree_and_le_eq_coe_filter, Set.ncard_coe_finset]

/-- Below `X < 1`, no `k`-free natural number satisfies `(n : ℝ) ≤ X`, so `kFreeCount k X = 0`. -/
theorem kFreeCount_eq_zero_of_lt_one {k : ℕ} {X : ℝ} (hX : X < 1) :
    kFreeCount k X = 0 := by
  rw [kFreeCount_eq_card_filter_Icc, Nat.floor_eq_zero.mpr hX]
  simp

/-- Since every `k`-free natural number satisfies `1 ≤ n`, restricting to `1 ≤ n` does not change
`Nat.kFreeCount k X`. -/
theorem kFreeCount_eq_ncard_one_le (k : ℕ) (X : ℝ) :
    kFreeCount k X = {n : ℕ | 1 ≤ n ∧ IsKFree k n ∧ (n : ℝ) ≤ X}.ncard := by
  rw [kFreeCount_def]
  congr 1
  ext n
  exact ⟨fun ⟨hf, hX⟩ ↦ ⟨hf.pos, hf, hX⟩, fun ⟨_, hf, hX⟩ ↦ ⟨hf, hX⟩⟩

/-- At `X = 0`, `Nat.kFreeCount k 0 = 0`. -/
@[simp, grind =]
theorem kFreeCount_zero (k : ℕ) : kFreeCount k 0 = 0 :=
  kFreeCount_eq_zero_of_lt_one zero_lt_one

/-- When `k = 0`, no natural number is `0`-free so `Nat.kFreeCount 0 X = 0`. -/
theorem kFreeCount_zero_left (X : ℝ) : kFreeCount 0 X = 0 := by
  rw [kFreeCount_eq_card_filter_Icc,
    Finset.filter_eq_empty_iff.mpr (fun n _ ↦ not_isKFree_zero_left n), Finset.card_empty]

/-- For `1 ≤ X`, `Nat.kFreeCount 1 X = 1` (since `1` is the unique `1`-free natural number). -/
theorem kFreeCount_one_left {X : ℝ} (hX : 1 ≤ X) : kFreeCount 1 X = 1 := by
  have hfloor : 1 ≤ ⌊X⌋₊ := Nat.floor_pos.mpr hX
  rw [kFreeCount_eq_card_filter_Icc]
  have hfilt : (Finset.Icc 1 ⌊X⌋₊).filter (IsKFree 1) = {1} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, isKFree_one_left_iff]
    exact ⟨fun ⟨_, hn1⟩ ↦ hn1, fun hn1 ↦ ⟨⟨hn1 ▸ le_rfl, hn1 ▸ hfloor⟩, hn1⟩⟩
  rw [hfilt, Finset.card_singleton]

/-- `Nat.kFreeCount k` is monotone in the cutoff `X : ℝ`. -/
theorem kFreeCount_mono {k : ℕ} : Monotone (kFreeCount k) := fun _ _ hXY ↦ by
  rw [kFreeCount_eq_card_filter_Icc, kFreeCount_eq_card_filter_Icc]
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_mono hXY)))

/-- `Nat.kFreeCount k X` is monotone in the exponent `k : ℕ`. -/
@[gcongr]
theorem kFreeCount_mono_left {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (X : ℝ) :
    kFreeCount k₁ X ≤ kFreeCount k₂ X := by
  rw [kFreeCount_eq_card_filter_Icc, kFreeCount_eq_card_filter_Icc]
  exact Finset.card_le_card fun n hn ↦ by
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.mono hk⟩

/-- For `0 ≤ X`, `(Nat.kFreeCount k X : ℝ) ≤ X`. -/
theorem kFreeCount_le (k : ℕ) {X : ℝ} (hX : 0 ≤ X) : (kFreeCount k X : ℝ) ≤ X := by
  have hfl : kFreeCount k X ≤ ⌊X⌋₊ := by
    rw [kFreeCount_eq_card_filter_Icc]
    exact (Finset.card_filter_le _ _).trans_eq (by simp)
  exact (Nat.cast_le.mpr hfl).trans (Nat.floor_le hX)

private lemma setOf_int_isKFree_and_abs_le_eq_union (k : ℕ) (X : ℝ) :
    {z : ℤ | Int.IsKFree k z ∧ |(z : ℝ)| ≤ X} =
      ((fun n : ℕ ↦ (n : ℤ)) '' {n : ℕ | IsKFree k n ∧ (n : ℝ) ≤ X}) ∪
        ((fun n : ℕ ↦ -(n : ℤ)) '' {n : ℕ | IsKFree k n ∧ (n : ℝ) ≤ X}) := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image]
  refine ⟨fun ⟨hz_free, hz_le⟩ ↦ ?_, ?_⟩
  · have hn_free : IsKFree k z.natAbs := Int.isKFree_iff_natAbs.mp hz_free
    obtain hz | hz := Int.natAbs_eq z
    · left
      have hn_le : (z.natAbs : ℝ) ≤ X := by
        have habs : |(z : ℝ)| = (z.natAbs : ℝ) := by
          conv_lhs => rw [hz]
          rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
        rwa [← habs]
      exact ⟨z.natAbs, ⟨hn_free, hn_le⟩, hz.symm⟩
    · right
      have hn_le : (z.natAbs : ℝ) ≤ X := by
        have habs : |(z : ℝ)| = (z.natAbs : ℝ) := by
          conv_lhs => rw [hz]
          rw [Int.cast_neg, Int.cast_natCast, abs_neg,
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
        rwa [← habs]
      exact ⟨z.natAbs, ⟨hn_free, hn_le⟩, hz.symm⟩
  · rintro (⟨n, ⟨hn_free, hn_le⟩, rfl⟩ | ⟨n, ⟨hn_free, hn_le⟩, rfl⟩)
    · refine ⟨Int.isKFree_natCast.mpr hn_free, ?_⟩
      rwa [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    · refine ⟨Int.isKFree_neg.mpr (Int.isKFree_natCast.mpr hn_free), ?_⟩
      rwa [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]

/-- The set `{z : ℤ | Int.IsKFree k z ∧ |(z : ℝ)| ≤ X}` of `k`-free integers of bounded absolute
value is finite. -/
theorem finite_setOf_int_isKFree_and_abs_le (k : ℕ) (X : ℝ) :
    {z : ℤ | Int.IsKFree k z ∧ |(z : ℝ)| ≤ X}.Finite := by
  rw [setOf_int_isKFree_and_abs_le_eq_union]
  exact ((finite_setOf_isKFree_and_le k X).image _).union
    ((finite_setOf_isKFree_and_le k X).image _)

/-- Symmetric integer count: for all `k : ℕ` and `X : ℝ` (in particular for `1 ≤ k` and `0 ≤ X`),
there are exactly `2 * Nat.kFreeCount k X` `k`-free integers `z` with `|(z : ℝ)| ≤ X`. -/
theorem ncard_setOf_int_isKFree_and_abs_le (k : ℕ) (X : ℝ) :
    {z : ℤ | Int.IsKFree k z ∧ |(z : ℝ)| ≤ X}.ncard = 2 * kFreeCount k X := by
  set S := {n : ℕ | IsKFree k n ∧ (n : ℝ) ≤ X}
  have hS_fin : S.Finite := finite_setOf_isKFree_and_le k X
  have hdisj : Disjoint ((fun n : ℕ ↦ (n : ℤ)) '' S) ((fun n : ℕ ↦ -(n : ℤ)) '' S) := by
    rw [Set.disjoint_iff]
    rintro z ⟨⟨n₁, hn₁, rfl⟩, ⟨n₂, _, heq⟩⟩
    have h₁ : (0 : ℤ) < (n₁ : ℤ) := Nat.cast_pos.mpr hn₁.1.pos
    have h₂ : (0 : ℤ) ≤ (n₂ : ℤ) := Nat.cast_nonneg n₂
    linarith
  have hinj₁ : Function.Injective (fun n : ℕ ↦ (n : ℤ)) := Nat.cast_injective
  have hinj₂ : Function.Injective (fun n : ℕ ↦ -(n : ℤ)) :=
    fun _ _ h ↦ Nat.cast_injective (neg_inj.mp h)
  rw [setOf_int_isKFree_and_abs_le_eq_union,
    Set.ncard_union_eq hdisj (hS_fin.image _) (hS_fin.image _),
    Set.ncard_image_of_injective S hinj₁, Set.ncard_image_of_injective S hinj₂,
    ← two_mul, kFreeCount_def]

private lemma card_Icc_filter_dvd {N m : ℕ} (hm : 0 < m) :
    ((Finset.Icc 1 N).filter (fun n ↦ m ∣ n)).card = N / m := by
  have hbij : (Finset.Icc 1 (N / m)).map ⟨fun q ↦ m * q, mul_right_injective₀ hm.ne'⟩ =
      (Finset.Icc 1 N).filter (fun n ↦ m ∣ n) := by
    ext n
    simp only [Finset.mem_map, Finset.mem_Icc, Function.Embedding.coeFn_mk, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rintro ⟨q, ⟨hq1, hqN⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hm hq1, ?_⟩, dvd_mul_right m q⟩
      exact (mul_comm m q) ▸ (Nat.le_div_iff_mul_le hm).mp hqN
    · rintro ⟨⟨hn1, hnN⟩, ⟨q, rfl⟩⟩
      have hq1 : 1 ≤ q := by
        by_contra! hq0
        obtain rfl : q = 0 := by omega
        omega
      exact ⟨q, ⟨hq1, (Nat.le_div_iff_mul_le hm).mpr (by simpa [mul_comm] using hnN)⟩, rfl⟩
  rw [← hbij, Finset.card_map, Nat.card_Icc, Nat.add_sub_cancel]

/-- Exact finite Möbius formula for `Nat.kFreeCount` at exponent `1 ≤ k` and cutoff `0 ≤ X`:
`(Nat.kFreeCount k X : ℤ) = ∑ d ∈ Finset.Icc 1 ⌊X ^ (1 / (k : ℝ))⌋₊, μ(d) * ⌊X / d ^ k⌋₊`. -/
theorem cast_kFreeCount_eq_sum_moebius_of_one_le {k : ℕ} {X : ℝ} (hk : 1 ≤ k) (hX : 0 ≤ X) :
    (kFreeCount k X : ℤ) =
      ∑ d ∈ Finset.Icc 1 ⌊X ^ (1 / (k : ℝ))⌋₊,
        ArithmeticFunction.moebius d * (⌊X / ((d ^ k : ℕ) : ℝ)⌋₊ : ℤ) := by
  set N := ⌊X⌋₊
  set D := ⌊X ^ (1 / (k : ℝ))⌋₊
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hd_le_D : ∀ {n d : ℕ}, n ∈ Finset.Icc 1 N → d ^ k ∣ n → d ∈ Finset.Icc 1 D := by
    intro n d hn hdn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    have hd_pos : 0 < d := by
      by_contra! hd0
      obtain rfl : d = 0 := by omega
      rw [zero_pow (by omega : k ≠ 0)] at hdn
      have : n = 0 := zero_dvd_iff.mp hdn
      omega
    have hdk_le_X : ((d : ℝ) ^ k) ≤ X := by
      have hdk_le_n : d ^ k ≤ n := Nat.le_of_dvd hn1 hdn
      have hcast : ((d ^ k : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hdk_le_n
      rw [Nat.cast_pow] at hcast
      exact hcast.trans ((Nat.cast_le.mpr hnN).trans (Nat.floor_le hX))
    have hd_le_rpow : (d : ℝ) ≤ X ^ (1 / (k : ℝ)) := by
      have hpow_eq : (((d : ℝ) ^ k) ^ (1 / (k : ℝ))) = (d : ℝ) := by
        rw [← Real.rpow_natCast (d : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg d),
          mul_one_div_cancel hk_ne, Real.rpow_one]
      rw [← hpow_eq]
      exact Real.rpow_le_rpow (by positivity) hdk_le_X (by positivity)
    exact Finset.mem_Icc.mpr ⟨hd_pos, (Nat.le_floor_iff (by positivity)).mpr hd_le_rpow⟩
  have hcount_sum : (kFreeCount k X : ℤ) =
      ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 D, if d ^ k ∣ n then (μ d : ℤ) else 0 := by
    rw [kFreeCount_eq_card_filter_Icc, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    obtain ⟨hn1, _⟩ := Finset.mem_Icc.mp hn
    have hmoeb := (sum_divisors_ite_pow_dvd_moebius hk hn1).symm
    have hcast : ((if IsKFree k n then 1 else 0 : ℕ) : ℤ) = if IsKFree k n then 1 else 0 := by
      split_ifs <;> rfl
    rw [hcast, hmoeb, ← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨fun ⟨⟨_, _⟩, hdk⟩ ↦ ⟨hd_le_D hn hdk, hdk⟩, fun ⟨_, hdk⟩ ↦ ?_⟩
    exact ⟨⟨(dvd_pow_self d (by omega : k ≠ 0)).trans hdk, by omega⟩, hdk⟩
  rw [hcount_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
    card_Icc_filter_dvd (pow_pos hd1 k), Nat.floor_div_natCast]

/-- Exact finite Möbius formula for `Nat.kFreeCount` for `2 ≤ k` and `0 ≤ X`. -/
theorem cast_kFreeCount_eq_sum_moebius {k : ℕ} {X : ℝ} (hk : 2 ≤ k) (hX : 0 ≤ X) :
    (kFreeCount k X : ℤ) =
      ∑ d ∈ Finset.Icc 1 ⌊X ^ (1 / (k : ℝ))⌋₊,
        ArithmeticFunction.moebius d * (⌊X / ((d ^ k : ℕ) : ℝ)⌋₊ : ℤ) :=
  cast_kFreeCount_eq_sum_moebius_of_one_le (by omega) hX

private lemma one_le_riemannZeta_re_of_one_lt {s : ℝ} (hs : 1 < s) :
    1 ≤ (riemannZeta s).re := by
  have hhas := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs
  have hle : ((0 : ℕ) + 1 : ℝ) ^ (-s) ≤ ∑' n : ℕ, ((n : ℝ) + 1) ^ (-s) :=
    hhas.summable.le_tsum 0 fun n _ ↦ by positivity
  rw [hhas.tsum_eq] at hle
  simpa using hle

/-- Explicit uniform Gegenbauer error bound: for `2 ≤ k` and `0 ≤ X`,
`|(Nat.kFreeCount k X : ℝ) - X / (riemannZeta k).re| ≤ ((2 * k - 1) / (k - 1)) * X ^ (1 / k)`. -/
theorem abs_kFreeCount_sub_le {k : ℕ} {X : ℝ} (hk : 2 ≤ k) (hX : 0 ≤ X) :
    |(kFreeCount k X : ℝ) - X / (riemannZeta k).re| ≤
      ((2 * (k : ℝ) - 1) / ((k : ℝ) - 1)) * X ^ (1 / (k : ℝ)) := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hs : (1 : ℝ) < (k : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hkC : ((k : ℝ) : ℂ) = (k : ℂ) := Complex.ofReal_natCast k
  rcases lt_or_ge X 1 with hX1 | hX1
  · rw [kFreeCount_eq_zero_of_lt_one hX1, Nat.cast_zero, zero_sub, abs_neg]
    have hzeta1 : 1 ≤ (riemannZeta (k : ℂ)).re := by
      simpa [hkC] using one_le_riemannZeta_re_of_one_lt hs
    have hdiv_nonneg : 0 ≤ X / (riemannZeta (k : ℂ)).re :=
      div_nonneg hX (by linarith)
    have hdiv_le_X : X / (riemannZeta (k : ℂ)).re ≤ X :=
      _root_.div_le_self hX hzeta1
    have hX_le_rpow : X ≤ X ^ (1 / (k : ℝ)) := by
      rcases eq_or_lt_of_le hX with rfl | hX_pos
      · rw [Real.zero_rpow (one_div_ne_zero hk_pos.ne')]
      · calc
          X = X ^ (1 : ℝ) := (Real.rpow_one X).symm
          _ ≤ X ^ (1 / (k : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_ge hX_pos hX1.le
                (div_le_one_of_le₀ (by linarith) hk_pos.le)
    have hcoeff : 1 ≤ (2 * (k : ℝ) - 1) / ((k : ℝ) - 1) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hrpow_nonneg : 0 ≤ X ^ (1 / (k : ℝ)) := Real.rpow_nonneg hX _
    rw [abs_of_nonneg hdiv_nonneg]
    have h1 : X / (riemannZeta (k : ℂ)).re ≤ X ^ (1 / (k : ℝ)) := hdiv_le_X.trans hX_le_rpow
    have h2 : 1 * X ^ (1 / (k : ℝ)) ≤
        ((2 * (k : ℝ) - 1) / ((k : ℝ) - 1)) * X ^ (1 / (k : ℝ)) :=
      mul_le_mul_of_nonneg_right hcoeff hrpow_nonneg
    linarith
  · set x : ℝ := X ^ (1 / (k : ℝ))
    have hx1 : 1 ≤ x := Real.one_le_rpow hX1 (by positivity)
    have hx_pos : 0 < x := by linarith
    have hx_pow : x ^ (k : ℝ) = X := by
      rw [← Real.rpow_mul hX, one_div_mul_cancel hk_pos.ne', Real.rpow_one]
    have hformula : (kFreeCount k X : ℝ) =
        ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (μ d : ℝ) * (⌊X / (d : ℝ) ^ k⌋₊ : ℝ) := by
      have hint := congrArg (Int.cast (R := ℝ)) (cast_kFreeCount_eq_sum_moebius hk hX)
      simpa [x, Int.cast_sum, Int.cast_mul, Nat.cast_pow] using hint
    set A : ℝ := ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
      (μ d : ℝ) * ((⌊X / (d : ℝ) ^ k⌋₊ : ℝ) - X / (d : ℝ) ^ k)
    set B : ℝ := X * ((∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (μ d : ℝ) / (d : ℝ) ^ (k : ℝ)) -
      1 / (riemannZeta (k : ℝ)).re)
    have hdecomp : (kFreeCount k X : ℝ) - X / (riemannZeta k).re = A + B := by
      dsimp only [A, B]
      rw [hformula, hkC]
      have hsum_split :
          (∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
            (μ d : ℝ) * ((⌊X / (d : ℝ) ^ k⌋₊ : ℝ) - X / (d : ℝ) ^ k)) =
          (∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (μ d : ℝ) * (⌊X / (d : ℝ) ^ k⌋₊ : ℝ)) -
          X * (∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (μ d : ℝ) / (d : ℝ) ^ (k : ℝ)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Real.rpow_natCast]
        ring
      rw [hsum_split]
      ring
    have hpart1 : |A| ≤ x := by
      calc
        |A| ≤ ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
            |(μ d : ℝ) * ((⌊X / (d : ℝ) ^ k⌋₊ : ℝ) - X / (d : ℝ) ^ k)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) := by
            refine Finset.sum_le_sum fun d _ ↦ ?_
            rw [abs_mul]
            have hmoeb : |(μ d : ℝ)| ≤ 1 := by
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one
            have hy_nonneg : 0 ≤ X / (d : ℝ) ^ k := by positivity
            have hfl_le : (⌊X / (d : ℝ) ^ k⌋₊ : ℝ) ≤ X / (d : ℝ) ^ k := Nat.floor_le hy_nonneg
            have hfl_gt : X / (d : ℝ) ^ k < (⌊X / (d : ℝ) ^ k⌋₊ : ℝ) + 1 :=
              Nat.lt_floor_add_one _
            have hfrac : |(⌊X / (d : ℝ) ^ k⌋₊ : ℝ) - X / (d : ℝ) ^ k| ≤ 1 :=
              abs_le.mpr ⟨by linarith, by linarith⟩
            simpa using mul_le_mul hmoeb hfrac (abs_nonneg _) zero_le_one
        _ = (⌊x⌋₊ : ℝ) := by simp
        _ ≤ x := Nat.floor_le (by positivity)
    have hpart2 : |B| ≤ ((k : ℝ) / ((k : ℝ) - 1)) * x := by
      dsimp only [B]
      rw [abs_mul, abs_of_nonneg hX]
      have hrem := ArithmeticFunction.abs_sum_Icc_moebius_div_rpow_sub_le hs hx1
      have hmul := mul_le_mul_of_nonneg_left hrem hX
      have hXx : X * (((k : ℝ) / ((k : ℝ) - 1)) * x ^ (1 - (k : ℝ))) =
          ((k : ℝ) / ((k : ℝ) - 1)) * x := by
        calc
          X * (((k : ℝ) / ((k : ℝ) - 1)) * x ^ (1 - (k : ℝ)))
            = ((k : ℝ) / ((k : ℝ) - 1)) * (x ^ (k : ℝ) * x ^ (1 - (k : ℝ))) := by
                rw [← hx_pow]; ring
          _ = ((k : ℝ) / ((k : ℝ) - 1)) * x ^ ((k : ℝ) + (1 - (k : ℝ))) := by
                rw [← Real.rpow_add hx_pos]
          _ = ((k : ℝ) / ((k : ℝ) - 1)) * x := by
                rw [show (k : ℝ) + (1 - (k : ℝ)) = 1 by ring, Real.rpow_one]
      rwa [hXx] at hmul
    have hcomb : x + ((k : ℝ) / ((k : ℝ) - 1)) * x =
        ((2 * (k : ℝ) - 1) / ((k : ℝ) - 1)) * x := by
      have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    have habs_add : |A + B| ≤ |A| + |B| := abs_add_le A B
    rw [hdecomp]
    linarith

/-- Exponent-independent Gegenbauer error bound: for `2 ≤ k` and `0 ≤ X`,
`|(Nat.kFreeCount k X : ℝ) - X / (riemannZeta k).re| ≤ 3 * X ^ (1 / k)`. -/
theorem abs_kFreeCount_sub_le_three_mul {k : ℕ} {X : ℝ} (hk : 2 ≤ k) (hX : 0 ≤ X) :
    |(kFreeCount k X : ℝ) - X / (riemannZeta k).re| ≤ 3 * X ^ (1 / (k : ℝ)) := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hcoeff : (2 * (k : ℝ) - 1) / ((k : ℝ) - 1) ≤ 3 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h1 := abs_kFreeCount_sub_le hk hX
  have h2 := mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hX (1 / (k : ℝ)))
  linarith

/-- **Gegenbauer's theorem**: for every integer `2 ≤ k`,
`(Nat.kFreeCount k X : ℝ) - X / (riemannZeta k).re = O(X ^ (1 / k))` as `X → ∞`. -/
theorem isBigO_kFreeCount_sub {k : ℕ} (hk : 2 ≤ k) :
    (fun X : ℝ ↦ (kFreeCount k X : ℝ) - X / (riemannZeta k).re)
      =O[Filter.atTop] (fun X : ℝ ↦ X ^ (1 / (k : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound ((2 * (k : ℝ) - 1) / ((k : ℝ) - 1)) ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with X hX
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hX _)]
  exact abs_kFreeCount_sub_le hk hX

end Gegenbauer

end Nat

namespace Int

section SignedCount

private lemma mem_Icc_neg_floor_iff_abs_le {X : ℝ} {m : ℤ} :
    m ∈ Finset.Icc (-⌊X⌋) ⌊X⌋ ↔ |(m : ℝ)| ≤ X := by
  rw [Finset.mem_Icc, abs_le]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hhiR : (m : ℝ) ≤ X := ((Int.cast_le (R := ℝ)).mpr hhi).trans (Int.floor_le X)
    have hnegR : -(m : ℝ) ≤ X := by
      have : (-m : ℤ) ≤ ⌊X⌋ := by omega
      exact_mod_cast ((Int.cast_le (R := ℝ)).mpr this).trans (Int.floor_le X)
    exact ⟨by linarith, hhiR⟩
  · rintro ⟨hlo, hhi⟩
    have h1 : m ≤ ⌊X⌋ := Int.le_floor.mpr hhi
    have h2 : -m ≤ ⌊X⌋ := Int.le_floor.mpr (by push_cast; linarith)
    exact ⟨by omega, h1⟩

/-- Signed-integer `k`-free counting formula on `Finset.Icc (-⌊X⌋) ⌊X⌋`:
`((Finset.Icc (-⌊X⌋) ⌊X⌋).filter (Int.IsKFree k)).card = 2 * Nat.kFreeCount k X`. -/
theorem card_filter_isKFree_Icc_eq_two_mul_kFreeCount (k : ℕ) (X : ℝ) :
    ((Finset.Icc (-⌊X⌋) ⌊X⌋).filter (Int.IsKFree k)).card = 2 * Nat.kFreeCount k X := by
  have hset : {z : ℤ | Int.IsKFree k z ∧ |(z : ℝ)| ≤ X} =
      (((Finset.Icc (-⌊X⌋) ⌊X⌋).filter (Int.IsKFree k) : Finset ℤ) : Set ℤ) := by
    ext m
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
      mem_Icc_neg_floor_iff_abs_le]
    exact and_comm
  rw [← Set.ncard_coe_finset, ← hset, Nat.ncard_setOf_int_isKFree_and_abs_le]

/-- Uniform Gegenbauer error bound for signed `k`-free integers: for `2 ≤ k` and `0 ≤ X`,
`|({z : ℤ | Int.IsKFree k z ∧ |(z : ℝ)| ≤ X}.ncard : ℝ) - 2 * X / (riemannZeta k).re|
  ≤ 2 * ((2 * k - 1) / (k - 1)) * X ^ (1 / k)`. -/
theorem abs_ncard_isKFree_sub_le {k : ℕ} {X : ℝ} (hk : 2 ≤ k) (hX : 0 ≤ X) :
    |({z : ℤ | Int.IsKFree k z ∧ |(z : ℝ)| ≤ X}.ncard : ℝ) - 2 * X / (riemannZeta k).re| ≤
      2 * ((2 * (k : ℝ) - 1) / ((k : ℝ) - 1)) * X ^ (1 / (k : ℝ)) := by
  rw [Nat.ncard_setOf_int_isKFree_and_abs_le, Nat.cast_mul, Nat.cast_ofNat]
  have hmul : (2 : ℝ) * (Nat.kFreeCount k X : ℝ) - 2 * X / (riemannZeta k).re =
      2 * ((Nat.kFreeCount k X : ℝ) - X / (riemannZeta k).re) := by ring
  rw [hmul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    2 * |(Nat.kFreeCount k X : ℝ) - X / (riemannZeta k).re|
        ≤ 2 * (((2 * (k : ℝ) - 1) / ((k : ℝ) - 1)) * X ^ (1 / (k : ℝ))) :=
          mul_le_mul_of_nonneg_left (Nat.abs_kFreeCount_sub_le hk hX) (by norm_num)
    _ = 2 * ((2 * (k : ℝ) - 1) / ((k : ℝ) - 1)) * X ^ (1 / (k : ℝ)) := by ring

/-- Gegenbauer's asymptotic for signed `k`-free integers along `Filter.atTop`: for `2 ≤ k`,
`#{z ∈ ℤ : |z| ≤ X, Int.IsKFree k z} - 2 X / Re(ζ(k)) = O(X ^ (1 / k))`. -/
theorem isBigO_ncard_isKFree_sub {k : ℕ} (hk : 2 ≤ k) :
    (fun X : ℝ ↦ ({z : ℤ | Int.IsKFree k z ∧ |(z : ℝ)| ≤ X}.ncard : ℝ) -
        2 * X / (riemannZeta k).re) =O[Filter.atTop]
      (fun X : ℝ ↦ X ^ (1 / (k : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound (2 * ((2 * (k : ℝ) - 1) / ((k : ℝ) - 1))) ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with X hX
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hX _)]
  exact abs_ncard_isKFree_sub_le hk hX

end SignedCount

end Int

/-! ### Unique $n$-Free Integer Representatives in $\mathbb{Q}^\times / (\mathbb{Q}^\times)^n$ -/

namespace Rat

section PowerCoset

private lemma coset_eq_iff_exists_mul_pow {n : ℕ} {z : ℤ} (hz : Int.IsKFree n z) (r : ℚˣ) :
    QuotientGroup.mk (s := MonoidHom.range (powMonoidHom n))
        (Units.mk0 (z : ℚ) (Int.cast_ne_zero.mpr hz.ne_zero)) =
      QuotientGroup.mk r ↔
      ∃ q : ℚˣ, (r : ℚ) * (q : ℚ) ^ n = (z : ℚ) := by
  set u : ℚˣ := Units.mk0 (z : ℚ) (Int.cast_ne_zero.mpr hz.ne_zero)
  rw [eq_comm, QuotientGroup.eq]
  simp only [MonoidHom.mem_range, powMonoidHom_apply]
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨q, ?_⟩, fun ⟨q, hq⟩ ↦ ⟨q, ?_⟩⟩
  · have hmul : r * q ^ n = u := by rw [hq, mul_inv_cancel_left]
    have hval : ((r * q ^ n : ℚˣ) : ℚ) = (u : ℚ) := congrArg Units.val hmul
    simpa [u] using hval
  · refine Units.ext ?_
    have hr0 : (r : ℚ) ≠ 0 := Units.ne_zero r
    simpa [u] using (eq_inv_mul_iff_mul_eq₀ hr0).mpr hq

/-- Unwrapped existence and uniqueness of the $n$-free integer power-class representative: for
`1 ≤ n`, `Even n`, and every `r : ℚˣ`, there exists a unique integer `z` that is `n`-free and
satisfies `(r : ℚ) * (q : ℚ) ^ n = (z : ℚ)` for some `q : ℚˣ`. -/
theorem existsUnique_isKFree_int_mul_pow {n : ℕ} (hn : 1 ≤ n) (heven : Even n) (r : ℚˣ) :
    ∃! z : ℤ, Int.IsKFree n z ∧ ∃ q : ℚˣ, (r : ℚ) * (q : ℚ) ^ n = (z : ℚ) := by
  have hr0 : (r : ℚ) ≠ 0 := Units.ne_zero r
  have hnum0 : (r : ℚ).num ≠ 0 := Rat.num_ne_zero.mpr hr0
  have hden_pos : 0 < (r : ℚ).den := (r : ℚ).den_pos
  set M : ℤ := (r : ℚ).num * ((r : ℚ).den : ℤ) ^ (n - 1)
  have hM0 : M ≠ 0 := mul_ne_zero hnum0 (pow_ne_zero _ (Nat.cast_ne_zero.mpr hden_pos.ne'))
  have hr_den_pow : (r : ℚ) * ((r : ℚ).den : ℚ) ^ n = (M : ℚ) := by
    have hn_eq : n = 1 + (n - 1) := by omega
    conv_lhs => rw [hn_eq, pow_add, pow_one, ← mul_assoc, Rat.mul_den_eq_num]
    simp [M]
  obtain ⟨⟨a, b⟩, h_ab_spec, _⟩ :=
    Nat.existsUnique_pow_mul_isKFree hn (Int.natAbs_ne_zero.mpr hM0)
  have ha_pos : 0 < a := h_ab_spec.1
  have hb_free : Nat.IsKFree n b := h_ab_spec.2.1
  have hab : M.natAbs = a ^ n * b := h_ab_spec.2.2
  let z₀ : ℤ := if 0 < M then (b : ℤ) else -(b : ℤ)
  have hz₀_free : Int.IsKFree n z₀ := by
    dsimp only [z₀]
    split_ifs
    · exact Int.isKFree_natCast.mpr hb_free
    · exact Int.isKFree_neg.mpr (Int.isKFree_natCast.mpr hb_free)
  have hM_eq : M = (a : ℤ) ^ n * z₀ := by
    have habZ : (M.natAbs : ℤ) = (a : ℤ) ^ n * (b : ℤ) := by exact_mod_cast hab
    dsimp only [z₀]
    split_ifs with hpos
    · have hM_abs : M = (M.natAbs : ℤ) := (Int.natAbs_of_nonneg hpos.le).symm
      rw [hM_abs, habZ]
    · have hneg : M < 0 := lt_of_le_of_ne (not_lt.mp hpos) hM0
      have hM_abs : M = -(M.natAbs : ℤ) := by
        rcases Int.natAbs_eq M with h | h <;> omega
      rw [mul_neg, hM_abs, habZ]
  have hz₀_coset : ∃ q : ℚˣ, (r : ℚ) * (q : ℚ) ^ n = (z₀ : ℚ) := by
    have ha_q0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha_pos.ne'
    have hden_q0 : ((r : ℚ).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
    let q₀ : ℚˣ := Units.mk0 (((r : ℚ).den : ℚ) / (a : ℚ)) (div_ne_zero hden_q0 ha_q0)
    refine ⟨q₀, ?_⟩
    change (r : ℚ) * (((r : ℚ).den : ℚ) / (a : ℚ)) ^ n = (z₀ : ℚ)
    rw [div_pow, ← mul_div_assoc, hr_den_pow, hM_eq]
    push_cast
    exact mul_div_cancel_left₀ (z₀ : ℚ) (pow_ne_zero n ha_q0)
  refine ⟨z₀, ⟨hz₀_free, hz₀_coset⟩, ?_⟩
  rintro z₁ ⟨hz₁_free, ⟨q₁, hq₁⟩⟩
  obtain ⟨q₀, hq₀⟩ := hz₀_coset
  have hsign : (0 < z₁ ↔ 0 < z₀) := by
    have hq₁_pos : 0 < (q₁ : ℚ) ^ n := heven.pow_pos (Units.ne_zero q₁)
    have hq₀_pos : 0 < (q₀ : ℚ) ^ n := heven.pow_pos (Units.ne_zero q₀)
    have hs₁ : 0 < (z₁ : ℚ) ↔ 0 < (r : ℚ) := by
      rw [← hq₁, mul_pos_iff_of_pos_right hq₁_pos]
    have hs₀ : 0 < (z₀ : ℚ) ↔ 0 < (r : ℚ) := by
      rw [← hq₀, mul_pos_iff_of_pos_right hq₀_pos]
    exact_mod_cast hs₁.trans hs₀.symm
  let u : ℚˣ := q₀⁻¹ * q₁
  have hu_eq : (z₀ : ℚ) * (u : ℚ) ^ n = (z₁ : ℚ) := by
    have hu_val : (u : ℚ) = (q₀ : ℚ)⁻¹ * (q₁ : ℚ) := by simp [u]
    rw [hu_val, mul_pow, inv_pow, ← hq₀, ← hq₁]
    have hq₀_ne : (q₀ : ℚ) ^ n ≠ 0 := pow_ne_zero n (Units.ne_zero q₀)
    field_simp
  have hu0 : (u : ℚ) ≠ 0 := Units.ne_zero u
  have hclear_q :
      (z₀ : ℚ) * ((u : ℚ).num : ℚ) ^ n = (z₁ : ℚ) * ((u : ℚ).den : ℚ) ^ n := by
    have hden_ne : ((u : ℚ).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (u : ℚ).den_pos.ne'
    have hu_rat : (u : ℚ) = ((u : ℚ).num : ℚ) / ((u : ℚ).den : ℚ) := ((u : ℚ).num_div_den).symm
    rw [hu_rat, div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero n hden_ne)] at hu_eq
    exact hu_eq
  have hclear_z : z₀ * (u : ℚ).num ^ n = z₁ * ((u : ℚ).den : ℤ) ^ n := by
    exact_mod_cast hclear_q
  have hclear_nat :
      (u : ℚ).num.natAbs ^ n * z₀.natAbs = (u : ℚ).den ^ n * z₁.natAbs := by
    have h := congrArg Int.natAbs hclear_z
    simpa [Int.natAbs_mul, Int.natAbs_pow, mul_comm] using h
  set K : ℕ := (u : ℚ).num.natAbs ^ n * z₀.natAbs
  have hunum_pos : 0 < (u : ℚ).num.natAbs :=
    Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hu0)
  have hK0 : K ≠ 0 :=
    mul_ne_zero (pow_ne_zero n hunum_pos.ne') (Int.natAbs_ne_zero.mpr hz₀_free.ne_zero)
  obtain ⟨_, _, huniqK⟩ := Nat.existsUnique_pow_mul_isKFree hn hK0
  have hp₀ : ((u : ℚ).num.natAbs, z₀.natAbs) = ((u : ℚ).den, z₁.natAbs) := by
    have h1 := huniqK ((u : ℚ).num.natAbs, z₀.natAbs)
      ⟨hunum_pos, Int.isKFree_iff_natAbs.mp hz₀_free, rfl⟩
    have h2 := huniqK ((u : ℚ).den, z₁.natAbs)
      ⟨(u : ℚ).den_pos, Int.isKFree_iff_natAbs.mp hz₁_free, hclear_nat⟩
    exact h1.trans h2.symm
  have habs_eq : z₀.natAbs = z₁.natAbs := (Prod.mk.inj hp₀).2
  have hz₁0 : z₁ ≠ 0 := hz₁_free.ne_zero
  have hz₀0 : z₀ ≠ 0 := hz₀_free.ne_zero
  rcases Int.natAbs_eq z₁ with hz₁_abs | hz₁_abs <;>
    rcases Int.natAbs_eq z₀ with hz₀_abs | hz₀_abs <;> omega

/-- Quotient-group existence and uniqueness: for `1 ≤ n`, `Even n`, and every `r : ℚˣ`, there
exists a unique integer `z` that is `n`-free and whose image in
`ℚˣ ⧸ MonoidHom.range (powMonoidHom n)` equals `QuotientGroup.mk r`. -/
theorem existsUnique_isKFree_int_coset {n : ℕ} (hn : 1 ≤ n) (heven : Even n) (r : ℚˣ) :
    ∃! z : ℤ, ∃ hz : Int.IsKFree n z,
      QuotientGroup.mk (s := MonoidHom.range (powMonoidHom n))
          (Units.mk0 (z : ℚ) (Int.cast_ne_zero.mpr hz.ne_zero)) =
        QuotientGroup.mk r := by
  have hequiv : ∀ z : ℤ,
      (∃ hz : Int.IsKFree n z,
        QuotientGroup.mk (s := MonoidHom.range (powMonoidHom n))
            (Units.mk0 (z : ℚ) (Int.cast_ne_zero.mpr hz.ne_zero)) =
          QuotientGroup.mk r) ↔
      (Int.IsKFree n z ∧ ∃ q : ℚˣ, (r : ℚ) * (q : ℚ) ^ n = (z : ℚ)) := by
    intro z
    exact ⟨fun ⟨hz, hmk⟩ ↦ ⟨hz, (coset_eq_iff_exists_mul_pow hz r).mp hmk⟩,
      fun ⟨hz, hq⟩ ↦ ⟨hz, (coset_eq_iff_exists_mul_pow hz r).mpr hq⟩⟩
  simpa only [hequiv] using existsUnique_isKFree_int_mul_pow hn heven r

private lemma isKFreeIntToQuotient_bijective {n : ℕ} (hn : 1 ≤ n) (heven : Even n) :
    Function.Bijective (fun z : {z : ℤ // Int.IsKFree n z} ↦
      QuotientGroup.mk (s := MonoidHom.range (powMonoidHom n))
        (Units.mk0 (z.val : ℚ) (Int.cast_ne_zero.mpr z.property.ne_zero))) := by
  refine ⟨fun z₁ z₂ heq ↦ ?_, fun c ↦ ?_⟩
  · set r : ℚˣ := Units.mk0 (z₂.val : ℚ) (Int.cast_ne_zero.mpr z₂.property.ne_zero)
    obtain ⟨_, _, huniq⟩ := existsUnique_isKFree_int_coset hn heven r
    have h₁ := huniq z₁.val ⟨z₁.property, heq⟩
    have h₂ := huniq z₂.val ⟨z₂.property, rfl⟩
    exact Subtype.ext (h₁.trans h₂.symm)
  · refine QuotientGroup.induction_on c fun r ↦ ?_
    obtain ⟨z, ⟨hz, hmk⟩, _⟩ := existsUnique_isKFree_int_coset hn heven r
    exact ⟨⟨z, hz⟩, hmk⟩

/-- Canonical bijection between the rational $n$-th power class group
`ℚˣ ⧸ MonoidHom.range (powMonoidHom n)` and the subtype `{z : ℤ // Int.IsKFree n z}` of $n$-free
integers for `1 ≤ n` and `Even n`. -/
noncomputable def quotientPowEquivIsKFreeInt {n : ℕ} (hn : 1 ≤ n) (heven : Even n) :
    (ℚˣ ⧸ MonoidHom.range (powMonoidHom n)) ≃ {z : ℤ // Int.IsKFree n z} :=
  (Equiv.ofBijective
    (fun z : {z : ℤ // Int.IsKFree n z} ↦
      QuotientGroup.mk (s := MonoidHom.range (powMonoidHom n))
        (Units.mk0 (z.val : ℚ) (Int.cast_ne_zero.mpr z.property.ne_zero)))
    (isKFreeIntToQuotient_bijective hn heven)).symm

/-- Inverse evaluation of `Rat.quotientPowEquivIsKFreeInt`: an $n$-free integer `z` maps to the
power coset of `(z : ℚ)`. -/
@[simp, grind =]
theorem quotientPowEquivIsKFreeInt_symm_apply {n : ℕ} (hn : 1 ≤ n) (heven : Even n)
    (z : {z : ℤ // Int.IsKFree n z}) :
    (quotientPowEquivIsKFreeInt hn heven).symm z =
      QuotientGroup.mk (s := MonoidHom.range (powMonoidHom n))
        (Units.mk0 (z.val : ℚ) (Int.cast_ne_zero.mpr z.property.ne_zero)) := by
  rfl

/-- Characterization of `Rat.quotientPowEquivIsKFreeInt` on `QuotientGroup.mk r`. -/
theorem quotientPowEquivIsKFreeInt_mk_eq_iff {n : ℕ} (hn : 1 ≤ n) (heven : Even n) (r : ℚˣ)
    (z : {z : ℤ // Int.IsKFree n z}) :
    quotientPowEquivIsKFreeInt hn heven (QuotientGroup.mk r) = z ↔
      ∃ q : ℚˣ, (r : ℚ) * (q : ℚ) ^ n = (z.val : ℚ) := by
  rw [← Equiv.eq_symm_apply, quotientPowEquivIsKFreeInt_symm_apply, eq_comm,
    coset_eq_iff_exists_mul_pow z.property r]

/-- Forward evaluation of `Rat.quotientPowEquivIsKFreeInt` on the coset of a unit `u : ℚˣ` whose
rational value equals an $n$-free integer `(z : ℚ)`. -/
theorem quotientPowEquivIsKFreeInt_apply_mk_of_val_eq {n : ℕ} (hn : 1 ≤ n) (heven : Even n)
    {u : ℚˣ} {z : ℤ} (hz : Int.IsKFree n z) (hu : (u : ℚ) = (z : ℚ)) :
    quotientPowEquivIsKFreeInt hn heven (QuotientGroup.mk u) = ⟨z, hz⟩ :=
  (quotientPowEquivIsKFreeInt_mk_eq_iff hn heven u ⟨z, hz⟩).mpr ⟨1, by simp [hu]⟩

/-- Forward evaluation of `Rat.quotientPowEquivIsKFreeInt` on `Units.mk0 (z : ℚ) h0` for an
$n$-free integer `z`. -/
theorem quotientPowEquivIsKFreeInt_apply_mk_intCast {n : ℕ} (hn : 1 ≤ n) (heven : Even n)
    {z : ℤ} (hz : Int.IsKFree n z) {h0 : (z : ℚ) ≠ 0} :
    quotientPowEquivIsKFreeInt hn heven (QuotientGroup.mk (Units.mk0 (z : ℚ) h0)) =
      ⟨z, hz⟩ :=
  quotientPowEquivIsKFreeInt_apply_mk_of_val_eq hn heven hz rfl

/-- Every coset representative produced by `Rat.quotientPowEquivIsKFreeInt` on `QuotientGroup.mk r`
differs from `(r : ℚ)` by an $n$-th power `(q : ℚ) ^ n` with `q : ℚˣ`. -/
theorem exists_mul_pow_quotientPowEquivIsKFreeInt_mk {n : ℕ} (hn : 1 ≤ n) (heven : Even n)
    (r : ℚˣ) :
    ∃ q : ℚˣ, (r : ℚ) * (q : ℚ) ^ n =
      ((quotientPowEquivIsKFreeInt hn heven (QuotientGroup.mk r)).val : ℚ) :=
  (quotientPowEquivIsKFreeInt_mk_eq_iff hn heven r _).mp rfl

/-- The identity coset `1` maps under `Rat.quotientPowEquivIsKFreeInt` to `1 : ℤ`. -/
@[simp, grind =]
theorem quotientPowEquivIsKFreeInt_apply_one {n : ℕ} (hn : 1 ≤ n) (heven : Even n) :
    quotientPowEquivIsKFreeInt hn heven 1 = ⟨1, Int.isKFree_one_right hn⟩ := by
  rw [← QuotientGroup.mk_one]
  exact quotientPowEquivIsKFreeInt_apply_mk_of_val_eq hn heven (Int.isKFree_one_right hn) (by simp)

/-- Every $n$-th power `q ^ n` in `ℚˣ` maps under `Rat.quotientPowEquivIsKFreeInt` to `1 : ℤ`. -/
theorem quotientPowEquivIsKFreeInt_apply_mk_pow {n : ℕ} (hn : 1 ≤ n) (heven : Even n) (q : ℚˣ) :
    quotientPowEquivIsKFreeInt hn heven (QuotientGroup.mk (q ^ n)) =
      ⟨1, Int.isKFree_one_right hn⟩ :=
  (quotientPowEquivIsKFreeInt_mk_eq_iff hn heven (q ^ n) ⟨1, Int.isKFree_one_right hn⟩).mpr
    ⟨q⁻¹, by simp⟩

/-- At `n = 2`, `Rat.quotientPowEquivIsKFreeInt` agrees with `TauCeti`'s `Rat.squarefreePart` on
every `r : ℚˣ`. -/
theorem quotientPowEquivIsKFreeInt_two_val_eq_squarefreePart (r : ℚˣ) :
    (quotientPowEquivIsKFreeInt (by decide : 1 ≤ 2) even_two (QuotientGroup.mk r)).val =
      (r : ℚ).squarefreePart := by
  set z := quotientPowEquivIsKFreeInt (by decide : 1 ≤ 2) even_two (QuotientGroup.mk r)
  obtain ⟨q, hq⟩ :=
    (quotientPowEquivIsKFreeInt_mk_eq_iff (by decide : 1 ≤ 2) even_two r z).mp rfl
  have hsf : Squarefree z.val := Int.isKFree_two_iff_squarefree.mp z.property
  symm
  refine (Rat.squarefreePart_eq_iff hsf).mpr ⟨(q : ℚ)⁻¹, inv_ne_zero (Units.ne_zero q), ?_⟩
  rw [← hq, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 (Units.ne_zero q)), mul_one]

end PowerCoset

end Rat

/-! ### Concrete Witnesses and Sharpness Counterexamples -/

namespace Nat

/-- Concrete evaluation: there are exactly `7` squarefree (`2`-free) positive integers `≤ 10`,
namely `1, 2, 3, 5, 6, 7, 10`. -/
theorem kFreeCount_two_ten : kFreeCount 2 10 = 7 := by
  rw [kFreeCount_eq_card_filter_Icc, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num,
    Nat.floor_natCast]
  decide

/-- Concrete evaluation: there are exactly `9` cubefree (`3`-free) positive integers `≤ 10`,
namely `1, 2, 3, 4, 5, 6, 7, 9, 10`. -/
theorem kFreeCount_three_ten : kFreeCount 3 10 = 9 := by
  rw [kFreeCount_eq_card_filter_Icc, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num,
    Nat.floor_natCast]
  decide

end Nat

namespace Int

/-- Concrete signed counting evaluation: `[-10, 10]` contains `14 = 2 * 7` squarefree integers. -/
theorem card_filter_isKFree_Icc_two_ten :
    ((Finset.Icc (-10 : ℤ) 10).filter (Int.IsKFree 2)).card = 14 := by
  decide

end Int

namespace Rat

/-- Sharpness of `Even n` at the odd exponent `n = 3`: both `1` and `-1` satisfy `Int.IsKFree 3`
and `1 ≠ -1`, yet `(1 : ℚˣ) / (-1 : ℚˣ) = (-1 : ℚˣ) ^ 3 ∈ MonoidHom.range (powMonoidHom 3)`, so
`1` and `-1` represent the same coset in `ℚˣ ⧸ MonoidHom.range (powMonoidHom 3)`. -/
theorem isKFree_three_one_and_neg_one_same_coset :
    Int.IsKFree 3 (1 : ℤ) ∧
      Int.IsKFree 3 (-1 : ℤ) ∧
      (1 : ℤ) ≠ -1 ∧
      (1 : ℚˣ) / (-1 : ℚˣ) = (-1 : ℚˣ) ^ 3 ∧
      (1 : ℚˣ) / (-1 : ℚˣ) ∈ MonoidHom.range (powMonoidHom 3) ∧
      QuotientGroup.mk (s := MonoidHom.range (powMonoidHom 3)) (1 : ℚˣ) =
        QuotientGroup.mk (-1 : ℚˣ) := by
  have hdiv : (1 : ℚˣ) / (-1 : ℚˣ) = (-1 : ℚˣ) ^ 3 := by
    ext
    norm_num
  have hmem : (1 : ℚˣ) / (-1 : ℚˣ) ∈ MonoidHom.range (powMonoidHom 3) :=
    ⟨-1, hdiv.symm⟩
  have hmk : QuotientGroup.mk (s := MonoidHom.range (powMonoidHom 3)) (1 : ℚˣ) =
      QuotientGroup.mk (-1 : ℚˣ) := by
    rw [QuotientGroup.eq]
    exact ⟨-1, by ext; norm_num⟩
  exact ⟨Int.isKFree_one_right (by decide), Int.isKFree_neg_one_right (by decide), by decide,
    hdiv, hmem, hmk⟩

/-- Consequently, uniqueness in `Rat.existsUnique_isKFree_int_coset` fails at `n = 3` (`1 ≤ 3`
holds, `Even 3` fails) on the identity coset `r = 1`. -/
theorem not_existsUnique_isKFree_three_int_coset :
    ¬ ∃! z : ℤ, ∃ hz : Int.IsKFree 3 z,
      QuotientGroup.mk (s := MonoidHom.range (powMonoidHom 3))
          (Units.mk0 (z : ℚ) (Int.cast_ne_zero.mpr hz.ne_zero)) =
        QuotientGroup.mk (1 : ℚˣ) := by
  rintro ⟨z, _, huniq⟩
  obtain ⟨h1, hm1, hne, _, _, hmk⟩ := isKFree_three_one_and_neg_one_same_coset
  have hu1 : Units.mk0 ((1 : ℤ) : ℚ) (Int.cast_ne_zero.mpr h1.ne_zero) = (1 : ℚˣ) :=
    Units.ext (by simp)
  have hum1 : Units.mk0 ((-1 : ℤ) : ℚ) (Int.cast_ne_zero.mpr hm1.ne_zero) = (-1 : ℚˣ) :=
    Units.ext (by simp)
  have hz1 : (1 : ℤ) = z := huniq 1 ⟨h1, by rw [hu1]⟩
  have hzm1 : (-1 : ℤ) = z := huniq (-1) ⟨hm1, by rw [hum1, hmk.symm]⟩
  exact hne (hz1.trans hzm1.symm)

/-- Sharpness of `1 ≤ n` at `n = 0`: `Even 0` holds, yet no integer is `0`-free. -/
theorem not_exists_isKFree_zero_int : Even 0 ∧ ¬ ∃ z : ℤ, Int.IsKFree 0 z :=
  ⟨Even.zero, fun ⟨z, hz⟩ ↦ Int.not_isKFree_zero_left z hz⟩

end Rat
