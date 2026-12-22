module

public import PaperLib.Meta.Megatheorem
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum.Prime

/-!
# Primes in Short Intervals and the Baker–Harman–Pintz Theorem

This module develops short-interval prime-counting bridges on `ℝ`, proves the unconditional
exponent-`1` base case (Bertrand's postulate) and two sharpness counterexamples under standard
Lean axioms, registers the Baker–Harman–Pintz short-interval prime theorem ($\theta = 21/40$) as
the canonical `PaperLib` missing-pillar megatheorem
`PaperLib.Nat.baker_harman_pintz_short_interval_primes`, and derives standard
`@[megatheorem_corollary]` consequences for prime existence in half-open short intervals and
power-saving bounds on gaps between consecutive primes.

## Main declarations

- `PaperLib.Nat.mem_primesLE_sdiff_iff`: set-difference membership in
  `Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊y⌋₊` characterizes primes $p$ in the real half-open interval
  $(y, x]$ when $y \ge 0$.
- `PaperLib.Nat.card_primesLE_sdiff_eq_primeCounting_sub`: for $y \le x$, the cardinality of
  `Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊y⌋₊` equals `Nat.primeCounting ⌊x⌋₊ - Nat.primeCounting ⌊y⌋₊`.
- `PaperLib.Nat.primeCounting_lt_iff_exists_prime_Ioc`: for $0 \le y \le x$, strict increase
  `Nat.primeCounting ⌊y⌋₊ < Nat.primeCounting ⌊x⌋₊` is equivalent to the existence of a prime in
  $(y, x]$.
- `PaperLib.Nat.exists_prime_Ioc_two_mul`, `PaperLib.Nat.nth_prime_gap_le_self`,
  `PaperLib.Nat.nth_prime_gap_isBigO_one`: unmarked $\theta = 1$ base-case prime existence on
  $(x, 2x]$ ($x \ge 1$) and $O(p_n^1)$ prime-gap bounds proved under standard Lean axioms from
  Bertrand's postulate.
- `PaperLib.Nat.primeCounting_sub_at_126_eq_zero`,
  `PaperLib.Nat.not_exists_pos_short_interval_primes_from_two`: unmarked sharpness counterexample
  at $x = 126$ (inside the prime-free interval $[114, 126]$) showing that the threshold $X_0$ in
  the Baker–Harman–Pintz theorem cannot be lowered to $2$, proved under standard Lean axioms.
- `PaperLib.Nat.exists_prime_free_Ioc`, `PaperLib.Nat.not_nth_prime_gap_isBigO_const`: unmarked
  factorial construction of arbitrarily long prime-free intervals and refutation of $O(1)$
  prime-gap bounds ($\theta = 0$), proved under standard Lean axioms.
- `PaperLib.Nat.baker_harman_pintz_short_interval_primes` (`megatheorem`): Baker–Harman–Pintz
  (2001) lower bound $c x^{21/40} / \log x \le \pi(\lfloor x \rfloor) - \pi(\lfloor x - x^{21/40}
  \rfloor)$ for all $x \ge X_0$.
- `PaperLib.Nat.exists_prime_Ioc_sub_rpow`, `PaperLib.Nat.exists_prime_Ioc_add_two_mul_rpow`:
  `@[megatheorem_corollary]` prime existence in $(x - x^{21/40}, x]$ and $(u, u + 2 u^{21/40}]$.
- `PaperLib.Nat.nth_prime_gap_isBigO_twenty_one_fortieths`,
  `PaperLib.Nat.nth_prime_gap_isBigO_of_ge`, `PaperLib.Nat.exists_nth_prime_gap_le_rpow_of_ge`:
  `@[megatheorem_corollary]` asymptotic and uniform global $O(p_n^\theta)$ consecutive-prime gap
  bounds for every $\theta \ge 21/40$.

## Source correspondence

- `PaperLib.Nat.mem_primesLE_sdiff_iff`,
  `PaperLib.Nat.card_primesLE_sdiff_eq_primeCounting_sub`,
  `PaperLib.Nat.primeCounting_lt_iff_exists_prime_Ioc`.
- `PaperLib.Nat.exists_prime_Ioc_two_mul`,
  `PaperLib.Nat.nth_prime_gap_le_self`, `PaperLib.Nat.nth_prime_gap_isBigO_one`,
  `PaperLib.Nat.primeCounting_sub_at_126_eq_zero`,
  `PaperLib.Nat.not_exists_pos_short_interval_primes_from_two`,
  `PaperLib.Nat.exists_prime_free_Ioc`, `PaperLib.Nat.not_nth_prime_gap_isBigO_const`.
- `PaperLib.Nat.baker_harman_pintz_short_interval_primes`
  (Baker, Harman, and Pintz, *Proc. London Math. Soc.* (3) 83 (2001), no. 3, 532–562, Theorem 1).
- `PaperLib.Nat.exists_prime_Ioc_sub_rpow`,
  `PaperLib.Nat.exists_prime_Ioc_add_two_mul_rpow`,
  `PaperLib.Nat.nth_prime_gap_isBigO_twenty_one_fortieths`,
  `PaperLib.Nat.nth_prime_gap_isBigO_of_ge`, `PaperLib.Nat.exists_nth_prime_gap_le_rpow_of_ge`.

## References

* Hisanobu Shinya, *A note on gaps*, arXiv:0809.3458 (2008) (source licensed under CC BY 3.0).
-/

public section

namespace PaperLib.Nat

/-! ### 1. Short-Interval Prime-Counting Bridges -/

/-- For any nonnegative lower endpoint $y \ge 0$ and any real upper endpoint $x \in \mathbb{R}$, an
integer $p \in \mathbb{N}$ belongs to the finite set difference
`Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊y⌋₊` if and only if $p$ is prime and $y < p \le x$. -/
theorem mem_primesLE_sdiff_iff {y x : ℝ} (hy : 0 ≤ y) {p : ℕ} :
    p ∈ Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊y⌋₊ ↔ p.Prime ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ x := by
  rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
  refine ⟨fun ⟨⟨hpx, hp⟩, hnot⟩ ↦ ?_, fun ⟨hp, hyp, hpx⟩ ↦ ?_⟩
  · have hxnonneg : 0 ≤ x := by
      by_contra hxneg
      push Not at hxneg
      rw [Nat.floor_of_nonpos hxneg.le] at hpx
      have hp2 : 2 ≤ p := hp.two_le
      omega
    have hpy : ¬ (p : ℝ) ≤ y := fun hle ↦ hnot ⟨(Nat.le_floor_iff hy).mpr hle, hp⟩
    exact ⟨hp, lt_of_not_ge hpy, (Nat.le_floor_iff hxnonneg).mp hpx⟩
  · have hxnonneg : 0 ≤ x := hy.trans (hyp.le.trans hpx)
    refine ⟨⟨(Nat.le_floor_iff hxnonneg).mpr hpx, hp⟩, fun ⟨hpy, _⟩ ↦ ?_⟩
    exact hyp.not_ge ((Nat.le_floor_iff hy).mp hpy)

/-- For any real numbers $y \le x$, the number of elements in
`Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊y⌋₊` equals the prime-counting difference
`Nat.primeCounting ⌊x⌋₊ - Nat.primeCounting ⌊y⌋₊`. -/
theorem card_primesLE_sdiff_eq_primeCounting_sub {y x : ℝ} (hyx : y ≤ x) :
    (Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊y⌋₊).card =
      Nat.primeCounting ⌊x⌋₊ - Nat.primeCounting ⌊y⌋₊ := by
  have hsub : Nat.primesLE ⌊y⌋₊ ⊆ Nat.primesLE ⌊x⌋₊ :=
    Nat.primesLE_mono (Nat.floor_mono hyx)
  rw [Finset.card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting]

/-- For real numbers $0 \le y \le x$, strict inequality
`Nat.primeCounting ⌊y⌋₊ < Nat.primeCounting ⌊x⌋₊` holds if and only if there exists a prime $p$ in
the half-open interval $(y, x]$. -/
theorem primeCounting_lt_iff_exists_prime_Ioc {y x : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    Nat.primeCounting ⌊y⌋₊ < Nat.primeCounting ⌊x⌋₊ ↔
      ∃ p : ℕ, p.Prime ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ x := by
  rw [← Nat.sub_pos_iff_lt, ← card_primesLE_sdiff_eq_primeCounting_sub hyx, Finset.card_pos]
  simp only [Finset.Nonempty, mem_primesLE_sdiff_iff hy]

/-! ### 2. Base Case ($\theta = 1$) and Sharpness Counterexamples -/

/-- Real-interval form of Bertrand's postulate ($\theta = 1$ base case): for every real $x \ge 1$,
there exists a prime number $p$ satisfying $x < p \le 2x$. -/
theorem exists_prime_Ioc_two_mul {x : ℝ} (hx : 1 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ 2 * x := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hfloor_pos : ⌊x⌋₊ ≠ 0 := by
    have h1 : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr (by norm_num [hx])
    omega
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊x⌋₊ hfloor_pos
  refine ⟨p, hp, ?_, ?_⟩
  · have hsucc : (⌊x⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    exact (Nat.lt_floor_add_one x).trans_le hsucc
  · have hp_le : (p : ℝ) ≤ 2 * (⌊x⌋₊ : ℝ) := by exact_mod_cast hle
    exact hp_le.trans (mul_le_mul_of_nonneg_left (Nat.floor_le hx0) (by positivity))

/-- Every consecutive prime gap $p_{n+1} - p_n$ is at most $p_n$, proved unconditionally from
Bertrand's postulate. -/
theorem nth_prime_gap_le_self (n : ℕ) :
    Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime n := by
  have hprime : (Nat.nth Nat.Prime n).Prime := Nat.prime_nth_prime n
  obtain ⟨p, hp, hgt, hle⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (Nat.nth Nat.Prime n) hprime.ne_zero
  have hsucc_le : Nat.nth Nat.Prime (n + 1) ≤ p :=
    (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hp).mpr hgt
  omega

/-- Unconditional $\theta = 1$ asymptotic prime-gap bound: consecutive prime gaps satisfy
$p_{n+1} - p_n = O(p_n^1)$ as $n \to \infty$. -/
theorem nth_prime_gap_isBigO_one :
    (fun n : ℕ ↦ ((Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : ℕ) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ) ^ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n ↦ ?_)
  have hgap : ((Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : ℕ) : ℝ) ≤
      (Nat.nth Nat.Prime n : ℝ) := by exact_mod_cast nth_prime_gap_le_self n
  have hnonneg : (0 : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.rpow_one, Real.norm_of_nonneg hnonneg, one_mul]
  exact hgap

/-- Exact numerical helper: $126^{21/40} < 13$, verified via $126^{21} < 13^{40}$. -/
private lemma rpow_126_twenty_one_fortieths_lt_thirteen :
    (126 : ℝ) ^ ((21 : ℝ) / 40) < 13 := by
  have hnonneg : 0 ≤ (126 : ℝ) ^ ((21 : ℝ) / 40) := by positivity
  have hpow : ((126 : ℝ) ^ ((21 : ℝ) / 40)) ^ (40 : ℕ) < (13 : ℝ) ^ (40 : ℕ) := by
    rw [← Real.rpow_natCast ((126 : ℝ) ^ ((21 : ℝ) / 40)) 40,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 126)]
    have hexp : ((21 : ℝ) / 40) * (40 : ℕ) = (21 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 40 (by positivity) hpow

/-- Every integer in the interval $[114, 126]$ is composite. -/
private lemma not_prime_of_Icc_114_126 {p : ℕ} (h1 : 114 ≤ p) (h2 : p ≤ 126) : ¬ p.Prime := by
  interval_cases p <;> norm_num

/-- At $x = 126$, the short interval $(126 - 126^{21/40}, 126]$ lies strictly inside the prime-free
region $(113, 126]$, so the short-interval prime count vanishes:
$\pi(\lfloor 126 \rfloor) - \pi(\lfloor 126 - 126^{21/40} \rfloor) = 0$. -/
theorem primeCounting_sub_at_126_eq_zero :
    Nat.primeCounting ⌊(126 : ℝ)⌋₊ -
      Nat.primeCounting ⌊(126 : ℝ) - (126 : ℝ) ^ ((21 : ℝ) / 40)⌋₊ = 0 := by
  have hlt13 : (126 : ℝ) ^ ((21 : ℝ) / 40) < 13 := rpow_126_twenty_one_fortieths_lt_thirteen
  have h113_le : (113 : ℝ) ≤ (126 : ℝ) - (126 : ℝ) ^ ((21 : ℝ) / 40) := by linarith
  have hfloor_ge : 113 ≤ ⌊(126 : ℝ) - (126 : ℝ) ^ ((21 : ℝ) / 40)⌋₊ :=
    (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast h113_le)
  have hfloor_126 : ⌊(126 : ℝ)⌋₊ = 126 := by norm_num
  have hsub : Nat.primesLE 126 ⊆ Nat.primesLE 113 := by
    intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    refine ⟨?_, hp.2⟩
    by_contra hgt
    exact not_prime_of_Icc_114_126 (by omega) hp.1 hp.2
  have hle_126_113 : Nat.primeCounting 126 ≤ Nat.primeCounting 113 := by
    rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
    exact Finset.card_le_card hsub
  have hle_count :
      Nat.primeCounting ⌊(126 : ℝ)⌋₊ ≤
        Nat.primeCounting ⌊(126 : ℝ) - (126 : ℝ) ^ ((21 : ℝ) / 40)⌋₊ := by
    rw [hfloor_126]
    exact hle_126_113.trans (Nat.monotone_primeCounting hfloor_ge)
  exact Nat.sub_eq_zero_of_le hle_count

/-- Threshold sharpness for short-interval primes: there is no positive constant $c > 0$ such that
$c x^{21/40} / \log x \le \pi(\lfloor x \rfloor) - \pi(\lfloor x - x^{21/40} \rfloor)$ holds for
all $x \ge 2$; hence an asymptotic threshold $X_0 > 126$ is indispensable. -/
theorem not_exists_pos_short_interval_primes_from_two :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 2 ≤ x →
      c * x ^ ((21 : ℝ) / 40) / Real.log x ≤
        (Nat.primeCounting ⌊x⌋₊ : ℝ) -
          (Nat.primeCounting ⌊x - x ^ ((21 : ℝ) / 40)⌋₊ : ℝ) := by
  rintro ⟨c, hc, hbound⟩
  have h126 := hbound 126 (by norm_num)
  have hfloor_le : ⌊(126 : ℝ) - (126 : ℝ) ^ ((21 : ℝ) / 40)⌋₊ ≤ ⌊(126 : ℝ)⌋₊ :=
    Nat.floor_mono (sub_le_self 126 (by positivity))
  have hcount_le :
      Nat.primeCounting ⌊(126 : ℝ) - (126 : ℝ) ^ ((21 : ℝ) / 40)⌋₊ ≤
        Nat.primeCounting ⌊(126 : ℝ)⌋₊ :=
    Nat.monotone_primeCounting hfloor_le
  have hcount_ge :
      Nat.primeCounting ⌊(126 : ℝ)⌋₊ ≤
        Nat.primeCounting ⌊(126 : ℝ) - (126 : ℝ) ^ ((21 : ℝ) / 40)⌋₊ :=
    Nat.le_of_sub_eq_zero primeCounting_sub_at_126_eq_zero
  have hcount_eq :
      Nat.primeCounting ⌊(126 : ℝ)⌋₊ =
        Nat.primeCounting ⌊(126 : ℝ) - (126 : ℝ) ^ ((21 : ℝ) / 40)⌋₊ :=
    le_antisymm hcount_ge hcount_le
  rw [hcount_eq, sub_self] at h126
  have hpos_rpow : 0 < (126 : ℝ) ^ ((21 : ℝ) / 40) := Real.rpow_pos_of_pos (by norm_num) _
  have hpos_log : 0 < Real.log 126 := Real.log_pos (by norm_num)
  have hpos_lhs : 0 < c * (126 : ℝ) ^ ((21 : ℝ) / 40) / Real.log 126 :=
    _root_.div_pos (mul_pos hc hpos_rpow) hpos_log
  linarith

/-- Arbitrarily long prime-free intervals: for every length $M \in \mathbb{N}$, there exists an
integer $N \ge 2$ such that $(N, N + M]$ contains no prime numbers. -/
theorem exists_prime_free_Ioc (M : ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ p : ℕ, N < p → p ≤ N + M → ¬ p.Prime := by
  refine ⟨(M + 2).factorial + 1, ?_, fun p hgt hle hp ↦ ?_⟩
  · have hfac_pos : 0 < (M + 2).factorial := Nat.factorial_pos (M + 2)
    omega
  · set k : ℕ := p - (M + 2).factorial
    have hfac_ge_two : 2 ≤ (M + 2).factorial := by
      have hmono : (2 : ℕ).factorial ≤ (M + 2).factorial := Nat.factorial_le (by omega)
      simpa using hmono
    have hk_ge_two : 2 ≤ k := by omega
    have hk_le : k ≤ M + 2 := by omega
    have hp_eq : p = (M + 2).factorial + k := by omega
    have hk_dvd_fac : k ∣ (M + 2).factorial := Nat.dvd_factorial (by omega) hk_le
    have hk_dvd_p : k ∣ p := by
      rw [hp_eq]
      exact dvd_add hk_dvd_fac dvd_rfl
    rcases hp.eq_one_or_self_of_dvd k hk_dvd_p with hk1 | hkp
    · omega
    · omega

/-- Exponent sharpness at $\theta = 0$: consecutive prime gaps are not $O(1)$ as $n \to \infty$. -/
theorem not_nth_prime_gap_isBigO_const :
    ¬ ((fun n : ℕ ↦ ((Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : ℕ) : ℝ)) =O[Filter.atTop]
      (fun _ : ℕ ↦ (1 : ℝ))) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  rw [Filter.eventually_atTop] at hC
  obtain ⟨n₀, hn₀⟩ := hC
  let M : ℕ := Nat.nth Nat.Prime n₀ + ⌊max C 0⌋₊ + 1
  obtain ⟨N, hN2, hfree⟩ := exists_prime_free_Ioc M
  have hnth_n₀_le_N : Nat.nth Nat.Prime n₀ ≤ N := by
    by_contra hlt
    push Not at hlt
    have hle_NM : Nat.nth Nat.Prime n₀ ≤ N + M := by omega
    exact hfree (Nat.nth Nat.Prime n₀) hlt hle_NM (Nat.prime_nth_prime n₀)
  have hcount_gt : n₀ < Nat.count Nat.Prime (N + 1) :=
    (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mpr (Nat.lt_succ_of_le hnth_n₀_le_N)
  let n : ℕ := Nat.count Nat.Prime (N + 1) - 1
  have hn_succ : n + 1 = Nat.count Nat.Prime (N + 1) := by omega
  have hn₀_le : n₀ ≤ n := by omega
  have hnth_n_le : Nat.nth Nat.Prime n ≤ N := by
    have hlt_succ : n < Nat.count Nat.Prime (N + 1) := by omega
    have hlt_N1 : Nat.nth Nat.Prime n < N + 1 :=
      (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mp hlt_succ
    omega
  have hN_lt_nth_succ : N < Nat.nth Nat.Prime (n + 1) := by
    by_contra hle
    push Not at hle
    have hlt_N1 : Nat.nth Nat.Prime (n + 1) < N + 1 := Nat.lt_succ_of_le hle
    have hlt_cnt : n + 1 < Nat.count Nat.Prime (N + 1) :=
      (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mpr hlt_N1
    omega
  have hNM_lt : N + M < Nat.nth Nat.Prime (n + 1) := by
    by_contra hle
    push Not at hle
    exact hfree (Nat.nth Nat.Prime (n + 1)) hN_lt_nth_succ hle (Nat.prime_nth_prime (n + 1))
  have hM_lt_gap : M < Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n := by omega
  have hbound_n := hn₀ n hn₀_le
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), norm_one, mul_one] at hbound_n
  have hC_lt_M : C < (M : ℝ) := by
    have h1 : C ≤ max C 0 := le_max_left C 0
    have h2 : max C 0 < (⌊max C 0⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (max C 0)
    have h3 : (⌊max C 0⌋₊ : ℝ) + 1 ≤ (M : ℝ) := by
      exact_mod_cast (by omega : ⌊max C 0⌋₊ + 1 ≤ M)
    linarith
  have hM_lt_real : (M : ℝ) < ((Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : ℕ) : ℝ) := by
    exact_mod_cast hM_lt_gap
  linarith

/-! ### 3. Canonical Baker–Harman–Pintz Short-Interval Prime Megatheorem -/

/-- **Baker–Harman–Pintz Short-Interval Prime Theorem**: there exist constants $c > 0$ and
$X_0 \ge 2$ such that for every real number $x \ge X_0$, the half-open interval
$(x - x^{21/40}, x]$ contains at least $c x^{21/40} / \log x$ prime numbers:
\[
  \frac{c \, x^{21/40}}{\log x} \le \pi(\lfloor x \rfloor) - \pi(\lfloor x - x^{21/40} \rfloor).
\]

Reference: R. C. Baker, G. Harman, and J. Pintz (2001), *The difference between consecutive
primes, II*, Proc. London Math. Soc. (3) 83, no. 3, 532–562, Theorem 1 (improving
R. C. Baker and G. Harman (1996), *The difference between consecutive primes*, Proc. London
Math. Soc. (3) 72, no. 2, 261–280). -/
megatheorem baker_harman_pintz_short_interval_primes :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      c * x ^ ((21 : ℝ) / 40) / Real.log x ≤
        (Nat.primeCounting ⌊x⌋₊ : ℝ) -
          (Nat.primeCounting ⌊x - x ^ ((21 : ℝ) / 40)⌋₊ : ℝ)

/-! ### 4. Short-Interval Prime Existence and Prime-Gap Corollaries -/

/-- Numerical helper: $3^{21/40} < 2$, proved via $3^{21} < 2^{40}$. -/
private lemma rpow_three_twenty_one_fortieths_lt_two :
    (3 : ℝ) ^ ((21 : ℝ) / 40) < 2 := by
  have hpow : ((3 : ℝ) ^ ((21 : ℝ) / 40)) ^ (40 : ℕ) < (2 : ℝ) ^ (40 : ℕ) := by
    rw [← Real.rpow_natCast ((3 : ℝ) ^ ((21 : ℝ) / 40)) 40,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 3)]
    have hexp : ((21 : ℝ) / 40) * (40 : ℕ) = (21 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 40 (by positivity) hpow

/-- Consequence of the Baker–Harman–Pintz theorem: there exists $X_0 \ge 2$ such that for every
real number $x \ge X_0$, the backward short interval $(x - x^{21/40}, x]$ contains at least one
prime number. -/
@[megatheorem_corollary]
theorem exists_prime_Ioc_sub_rpow :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      ∃ p : ℕ, p.Prime ∧ x - x ^ ((21 : ℝ) / 40) < (p : ℝ) ∧ (p : ℝ) ≤ x := by
  obtain ⟨c, hc, X₀, hX₀, hbhp⟩ := baker_harman_pintz_short_interval_primes
  refine ⟨X₀, hX₀, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := hX₀.trans hx
  have hx1 : 1 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hrpow_le : x ^ ((21 : ℝ) / 40) ≤ x := by
    calc
      x ^ ((21 : ℝ) / 40) ≤ x ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x
  have hy_nonneg : 0 ≤ x - x ^ ((21 : ℝ) / 40) := sub_nonneg.mpr hrpow_le
  have hyx : x - x ^ ((21 : ℝ) / 40) ≤ x := sub_le_self x (by positivity)
  rw [← primeCounting_lt_iff_exists_prime_Ioc hy_nonneg hyx]
  have hpos_lhs : 0 < c * x ^ ((21 : ℝ) / 40) / Real.log x :=
    _root_.div_pos (mul_pos hc (Real.rpow_pos_of_pos hxpos _)) (Real.log_pos (by linarith))
  have hdiff_pos :
      0 < (Nat.primeCounting ⌊x⌋₊ : ℝ) -
        (Nat.primeCounting ⌊x - x ^ ((21 : ℝ) / 40)⌋₊ : ℝ) :=
    hpos_lhs.trans_le (hbhp x hx)
  have hcast_lt :
      (Nat.primeCounting ⌊x - x ^ ((21 : ℝ) / 40)⌋₊ : ℝ) <
        (Nat.primeCounting ⌊x⌋₊ : ℝ) := sub_pos.mp hdiff_pos
  exact_mod_cast hcast_lt

/-- Forward short-interval prime existence: there exists $X_1 \ge 2$ such that for every real
number $u \ge X_1$, the half-open interval $(u, u + 2 u^{21/40}]$ contains at least one prime
number. -/
@[megatheorem_corollary]
theorem exists_prime_Ioc_add_two_mul_rpow :
    ∃ X₁ : ℝ, 2 ≤ X₁ ∧ ∀ u : ℝ, X₁ ≤ u →
      ∃ p : ℕ, p.Prime ∧ u < (p : ℝ) ∧ (p : ℝ) ≤ u + 2 * u ^ ((21 : ℝ) / 40) := by
  obtain ⟨X₀, hX₀, hsub⟩ := exists_prime_Ioc_sub_rpow
  refine ⟨X₀, hX₀, fun u hu ↦ ?_⟩
  have hu2 : 2 ≤ u := hX₀.trans hu
  have hu1 : 1 ≤ u := by linarith
  have hupos : 0 < u := by linarith
  let x : ℝ := u + 2 * u ^ ((21 : ℝ) / 40)
  have hurpow_pos : 0 < u ^ ((21 : ℝ) / 40) := Real.rpow_pos_of_pos hupos _
  have hx_ge : X₀ ≤ x := by
    have hu_le_x : u ≤ x := le_add_of_nonneg_right (by positivity)
    exact hu.trans hu_le_x
  obtain ⟨p, hp, hgt, hle⟩ := hsub x hx_ge
  have hurpow_le_u : u ^ ((21 : ℝ) / 40) ≤ u := by
    calc
      u ^ ((21 : ℝ) / 40) ≤ u ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
      _ = u := Real.rpow_one u
  have hx_le_3u : x ≤ 3 * u := by
    dsimp [x]
    linarith
  have hxrpow_lt : x ^ ((21 : ℝ) / 40) < 2 * u ^ ((21 : ℝ) / 40) := by
    calc
      x ^ ((21 : ℝ) / 40) ≤ (3 * u) ^ ((21 : ℝ) / 40) :=
        Real.rpow_le_rpow (by positivity) hx_le_3u (by positivity)
      _ = (3 : ℝ) ^ ((21 : ℝ) / 40) * u ^ ((21 : ℝ) / 40) :=
        Real.mul_rpow (by positivity) hupos.le
      _ < 2 * u ^ ((21 : ℝ) / 40) :=
        mul_lt_mul_of_pos_right rpow_three_twenty_one_fortieths_lt_two hurpow_pos
  have hu_lt : u < x - x ^ ((21 : ℝ) / 40) := by
    dsimp [x]
    linarith
  exact ⟨p, hp, hu_lt.trans hgt, hle⟩

/-- Baker–Harman–Pintz asymptotic prime-gap bound: consecutive prime gaps satisfy
$p_{n+1} - p_n = O(p_n^{21/40})$ as $n \to \infty$. -/
@[megatheorem_corollary]
theorem nth_prime_gap_isBigO_twenty_one_fortieths :
    (fun n : ℕ ↦ ((Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : ℕ) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ) ^ ((21 : ℝ) / 40)) := by
  obtain ⟨X₁, hX₁, hprime⟩ := exists_prime_Ioc_add_two_mul_rpow
  refine Asymptotics.IsBigO.of_bound 2 ?_
  rw [Filter.eventually_atTop]
  refine ⟨⌈X₁⌉₊, fun n hn ↦ ?_⟩
  have hX₁_nonneg : 0 ≤ X₁ := by linarith
  have hn_le_nth : n ≤ Nat.nth Nat.Prime n := by
    have h2 := Nat.add_two_le_nth_prime n
    omega
  have hu_ge : X₁ ≤ (Nat.nth Nat.Prime n : ℝ) := by
    calc
      X₁ ≤ (⌈X₁⌉₊ : ℝ) := Nat.le_ceil X₁
      _ ≤ (n : ℝ) := by exact_mod_cast hn
      _ ≤ (Nat.nth Nat.Prime n : ℝ) := by exact_mod_cast hn_le_nth
  obtain ⟨p, hp, hgt, hle⟩ := hprime (Nat.nth Nat.Prime n : ℝ) hu_ge
  have hgt_nat : Nat.nth Nat.Prime n < p := by exact_mod_cast hgt
  have hsucc_le : Nat.nth Nat.Prime (n + 1) ≤ p :=
    (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hp).mpr hgt_nat
  have hnth_le_succ : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (n + 1) :=
    (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (Nat.lt_succ_self n) |>.le
  have hgap_le :
      ((Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : ℕ) : ℝ) ≤
        2 * (Nat.nth Nat.Prime n : ℝ) ^ ((21 : ℝ) / 40) := by
    rw [Nat.cast_sub hnth_le_succ]
    have hsucc_real : (Nat.nth Nat.Prime (n + 1) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hsucc_le
    linarith
  have hrpow_nonneg : 0 ≤ (Nat.nth Nat.Prime n : ℝ) ^ ((21 : ℝ) / 40) := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrpow_nonneg]
  exact hgap_le

/-- Monotonicity of consecutive prime-gap big-$O$ bounds: for every exponent $\theta \ge 21/40$,
consecutive prime gaps satisfy $p_{n+1} - p_n = O(p_n^\theta)$ as $n \to \infty$. -/
@[megatheorem_corollary]
theorem nth_prime_gap_isBigO_of_ge {θ : ℝ} (hθ : (21 : ℝ) / 40 ≤ θ) :
    (fun n : ℕ ↦ ((Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : ℕ) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ) ^ θ) := by
  refine nth_prime_gap_isBigO_twenty_one_fortieths.trans ?_
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n ↦ ?_)
  have h1 : (1 : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) := by
    have h2 : 2 ≤ Nat.nth Nat.Prime n := (Nat.prime_nth_prime n).two_le
    exact_mod_cast (by omega : 1 ≤ Nat.nth Nat.Prime n)
  have hle : (Nat.nth Nat.Prime n : ℝ) ^ ((21 : ℝ) / 40) ≤ (Nat.nth Nat.Prime n : ℝ) ^ θ :=
    Real.rpow_le_rpow_of_exponent_le h1 hθ
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
  exact hle

/-- Uniform global consecutive prime-gap bound: for every exponent $\theta \ge 21/40$, there exists
a positive constant $C > 0$ such that $p_{n+1} - p_n \le C p_n^\theta$ holds for every index
$n \in \mathbb{N}$. -/
@[megatheorem_corollary]
theorem exists_nth_prime_gap_le_rpow_of_ge {θ : ℝ} (hθ : (21 : ℝ) / 40 ≤ θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ((Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : ℕ) : ℝ) ≤
        C * (Nat.nth Nat.Prime n : ℝ) ^ θ := by
  have hO := nth_prime_gap_isBigO_of_ge hθ
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C₀, hC₀⟩ := hO
  rw [Filter.eventually_atTop] at hC₀
  obtain ⟨n₀, hn₀⟩ := hC₀
  let g : ℕ → ℝ := fun k ↦ ((Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k : ℕ) : ℝ)
  let B : ℝ := ∑ k ∈ Finset.range n₀, g k
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun k _ ↦ Nat.cast_nonneg _
  refine ⟨max C₀ B + 1, by positivity, fun n ↦ ?_⟩
  have h1_base : (1 : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) := by
    have h2 : 2 ≤ Nat.nth Nat.Prime n := (Nat.prime_nth_prime n).two_le
    exact_mod_cast (by omega : 1 ≤ Nat.nth Nat.Prime n)
  have h1_rpow : (1 : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) ^ θ := by
    calc
      (1 : ℝ) = (Nat.nth Nat.Prime n : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ (Nat.nth Nat.Prime n : ℝ) ^ θ :=
        Real.rpow_le_rpow_of_exponent_le h1_base (by linarith)
  have hrpow_nonneg : 0 ≤ (Nat.nth Nat.Prime n : ℝ) ^ θ := by linarith
  by_cases hn : n₀ ≤ n
  · have htail := hn₀ n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrpow_nonneg] at htail
    have hC₀_le : C₀ ≤ max C₀ B + 1 :=
      (le_max_left C₀ B).trans (le_add_of_nonneg_right zero_le_one)
    exact htail.trans (mul_le_mul_of_nonneg_right hC₀_le hrpow_nonneg)
  · have hmem : n ∈ Finset.range n₀ := Finset.mem_range.mpr (lt_of_not_ge hn)
    have hle_B : g n ≤ B := Finset.single_le_sum (f := g) (fun k _ ↦ Nat.cast_nonneg _) hmem
    have hB_le : B ≤ max C₀ B + 1 :=
      (le_max_right C₀ B).trans (le_add_of_nonneg_right zero_le_one)
    calc
      g n ≤ B * 1 := by linarith
      _ ≤ B * (Nat.nth Nat.Prime n : ℝ) ^ θ := mul_le_mul_of_nonneg_left h1_rpow hB_nonneg
      _ ≤ (max C₀ B + 1) * (Nat.nth Nat.Prime n : ℝ) ^ θ :=
        mul_le_mul_of_nonneg_right hB_le hrpow_nonneg

end PaperLib.Nat
