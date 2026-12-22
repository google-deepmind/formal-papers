module

public import PaperLib.NumberTheory.Sieve.BrunTitchmarsh

import Mathlib.NumberTheory.AbelSummation

/-!
# Prachar's Shifted-Prime Divisor Count and Second-Moment Identities

Prachar's shifted-prime divisor finset $\mathcal{P}^*(n) = \{p \text{ prime} : p - 1 \mid n\}$
($n \ge 1$, empty at $n = 0$), the shifted-prime divisor count $\omega^*(n) = |\mathcal{P}^*(n)|$
(Prachar 1955; Erdős–Prachar 1955), its real-cutoff truncation $\omega^*_{\le y}(n)$, the exact
floor-LCM double-counting identity for $\sum_{1 \le n \le N} \omega^*_{\le y}(n)^2$, the sharp
boundary second-moment comparison against $\sum_{1 \le n \le \lfloor x \rfloor_+} \omega^*(n)^2$,
the Murty–Murty Euler-totient GCD prime-pair LCM identity (R. M. Murty and V. K. Murty 2021),
unconditional upper and $\sqrt{x}$-truncated lower second-moment sandwiches, Abel summation
(integration by parts) for progression prime reciprocals $\sum_{p \in \mathcal{P}_d(x)} 1/p$, and
the canonical statement of the open Murty–Murty conjecture (`Nat.MurtyOmegaStarConjecture`).

## Main declarations

- `Nat.shiftedPrimeDivisors`, `Nat.omegaStar`: shifted-prime divisor finset and Prachar's
  shifted-prime divisor count $\omega^*(n)$, with `Nat.mem_shiftedPrimeDivisors_iff`,
  `Nat.omegaStar_eq_ncard`, concrete evaluations at $0, 1, 2, 6$, `Nat.one_le_omegaStar`, and
  `Nat.omegaStar_le_card_divisors`.
- `Nat.omegaStarLE`: truncated shifted-prime divisor count $\omega^*_{\le y}(n)$, monotonicity and
  boundary comparisons (`Nat.omegaStarLE_le_omegaStar`, `Nat.omegaStar_eq_omegaStarLE_of_lt`,
  `Nat.omegaStar_le_omegaStarLE_add_one`), exact floor-LCM second moment
  (`Nat.sum_Icc_omegaStarLE_sq_eq`), and $4\sqrt{x} + 1$ truncation comparison
  (`Nat.sum_Icc_omegaStar_sq_sub_omegaStarLE_sq_bounds`).
- `Nat.sum_primesLE_inv_lcm_sub_one_eq`, `Nat.sum_Icc_omegaStar_sq_le_mul_sum_inv_lcm_add`,
  `Nat.mul_sum_totient_primesCongrOne_sqrt_sub_le_sum_Icc_omegaStar_sq`: exact Euler-totient GCD
  prime-pair LCM identity and unconditional upper and $\sqrt{x}$-truncated lower second-moment
  bounds for $\omega^*$.
- `Nat.sum_inv_primesCongrOne_eq_add_integral`,
  `Nat.integral_primeCountingMod_div_sq_le_sum_inv`,
  `Nat.integral_primeCountingMod_div_sq_le_sum_inv_sub_one`: integration by parts for
  $\sum_{p \in \mathcal{P}_d(x)} 1/p$ and $[x^{3/4}, x]$ integral lower bounds for
  $\sum_{p \in \mathcal{P}_d(x)} 1/p$ and $\sum_{p \in \mathcal{P}_d(x)} 1/(p - 1)$.
- `Nat.MurtyOmegaStarConjecture`, `Nat.MurtyOmegaStarConjecture.isTheta`: open conjecture of
  R. M. Murty and V. K. Murty (2021) asserting $\sum_{n \le x} \omega^*(n)^2 \sim C x \log x$ for
  some $C > 0$, together with its $\Theta(x \log x)$ consequence.

## References

* Yuchen Ding, *On a conjecture of R. M. Murty and V. K. Murty*, arXiv:2208.06704 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace Nat

/-! ### Shifted-prime divisor finset and Prachar's $\omega^*$ function -/

/-- Finite set of primes $p$ such that $p - 1$ is a positive divisor of $n$ (empty at $n = 0$). -/
def shiftedPrimeDivisors (n : ℕ) : Finset ℕ :=
  (n.divisors.image (· + 1)).filter Nat.Prime

/-- Definitional equation for `Nat.shiftedPrimeDivisors`. -/
theorem shiftedPrimeDivisors_def (n : ℕ) :
    shiftedPrimeDivisors n = (n.divisors.image (· + 1)).filter Nat.Prime := by rfl

/-- At $n = 0$, `Nat.shiftedPrimeDivisors 0` is empty. -/
@[simp, grind =]
theorem shiftedPrimeDivisors_zero : shiftedPrimeDivisors 0 = ∅ := by simp [shiftedPrimeDivisors_def]

/-- Membership characterization of `Nat.shiftedPrimeDivisors`: $p \in \mathcal{P}^*(n)$ if and only
if $n \ne 0$, $p$ is prime, and $p - 1 \mid n$. -/
@[simp, grind =]
theorem mem_shiftedPrimeDivisors_iff {n p : ℕ} :
    p ∈ shiftedPrimeDivisors n ↔ n ≠ 0 ∧ p.Prime ∧ p - 1 ∣ n := by
  rw [shiftedPrimeDivisors_def, Finset.mem_filter, Finset.mem_image]
  refine ⟨fun ⟨⟨d, hd, hdp⟩, hp⟩ ↦ ?_, fun ⟨hn, hp, hdvd⟩ ↦ ?_⟩
  · rcases Nat.mem_divisors.mp hd with ⟨hdn, hn⟩
    exact ⟨hn, hp, by simpa [← hdp] using hdn⟩
  · exact ⟨⟨p - 1, Nat.mem_divisors.mpr ⟨hdvd, hn⟩, Nat.sub_add_cancel hp.one_le⟩, hp⟩

/-- Every prime $p \in \mathcal{P}^*(n)$ satisfies $p \le n + 1$. -/
theorem le_add_one_of_mem_shiftedPrimeDivisors {n p : ℕ} (hp : p ∈ shiftedPrimeDivisors n) :
    p ≤ n + 1 := by
  rcases mem_shiftedPrimeDivisors_iff.mp hp with ⟨hn, hprime, hdvd⟩
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
  have := hprime.one_le; omega

/-- Prachar's shifted-prime divisor count $\omega^*(n)$, counting primes $p$ with $p - 1 \mid n$
for $n \ge 1$ (and normalized by $\omega^*(0) = 0$). -/
def omegaStar (n : ℕ) : ℕ := (shiftedPrimeDivisors n).card

/-- Definitional equation for `Nat.omegaStar`. -/
theorem omegaStar_def (n : ℕ) : omegaStar n = (shiftedPrimeDivisors n).card := by rfl

/-- At $n = 0$, `Nat.omegaStar 0` equals $0$. -/
@[simp, grind =]
theorem omegaStar_zero : omegaStar 0 = 0 := by simp [omegaStar_def]

/-- Agreement of `Nat.omegaStar n` with `Set.ncard {p : ℕ | p.Prime ∧ p - 1 ∣ n}` for all
$n \in \mathbb{N}$ (at $n = 0$, the set of all primes is infinite, so `Set.ncard` evaluates to
$0 = \omega^*(0)$). -/
theorem omegaStar_eq_ncard (n : ℕ) :
    omegaStar n = Set.ncard {p : ℕ | p.Prime ∧ p - 1 ∣ n} := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hset : {p : ℕ | p.Prime ∧ p - 1 ∣ 0} = {p : ℕ | p.Prime} := by ext p; simp
    rw [omegaStar_zero, hset, Nat.infinite_setOfPred_prime.ncard]
  · have hset : {p : ℕ | p.Prime ∧ p - 1 ∣ n} = (shiftedPrimeDivisors n : Set ℕ) := by
      ext p; simp [mem_shiftedPrimeDivisors_iff, hn]
    rw [hset, Set.ncard_coe_finset, omegaStar_def]

/-- Concrete evaluation $\omega^*(1) = 1$ ($\mathcal{P}^*(1) = \{2\}$). -/
@[simp]
theorem omegaStar_one : omegaStar 1 = 1 := by decide

/-- Concrete evaluation $\omega^*(2) = 2$ ($\mathcal{P}^*(2) = \{2, 3\}$). -/
theorem omegaStar_two : omegaStar 2 = 2 := by decide

/-- Concrete evaluation $\omega^*(6) = 3$ ($\mathcal{P}^*(6) = \{2, 3, 7\}$). -/
theorem omegaStar_six : omegaStar 6 = 3 := by decide

/-- For every positive integer $n \ge 1$, the prime $p = 2$ satisfies $2 - 1 \mid n$, so
$1 \le \omega^*(n)$. -/
theorem one_le_omegaStar {n : ℕ} (hn : 1 ≤ n) : 1 ≤ omegaStar n := by
  rw [omegaStar_def]
  exact Finset.one_le_card.mpr
    ⟨2, mem_shiftedPrimeDivisors_iff.mpr ⟨by omega, Nat.prime_two, one_dvd n⟩⟩

/-- For every $n \in \mathbb{N}$, $\omega^*(n)$ is bounded above by the divisor count
$|\mathcal{D}(n)|$. -/
theorem omegaStar_le_card_divisors (n : ℕ) : omegaStar n ≤ n.divisors.card := by
  rw [omegaStar_def, shiftedPrimeDivisors_def]
  exact (Finset.card_filter_le _ _).trans Finset.card_image_le

/-! ### Truncated shifted-prime divisor count and second-moment boundary comparison -/

/-- Truncated shifted-prime divisor count $\omega^*_{\le y}(n)$, counting primes
$p \le \lfloor y \rfloor_+$ such that $p - 1 \mid n$. -/
noncomputable def omegaStarLE (y : ℝ) (n : ℕ) : ℕ :=
  ((Nat.primesLE ⌊y⌋₊).filter (fun p ↦ p - 1 ∣ n)).card

/-- Definitional equation for `Nat.omegaStarLE`. -/
theorem omegaStarLE_def (y : ℝ) (n : ℕ) :
    omegaStarLE y n = ((Nat.primesLE ⌊y⌋₊).filter (fun p ↦ p - 1 ∣ n)).card := by rfl

/-- When $y < 2$, no prime satisfies $p \le \lfloor y \rfloor_+$, so $\omega^*_{\le y}(n) = 0$. -/
@[simp]
theorem omegaStarLE_of_lt_two {y : ℝ} (hy : y < 2) (n : ℕ) : omegaStarLE y n = 0 := by
  rw [omegaStarLE_def]
  have hfl : ⌊y⌋₊ < 2 := by
    by_cases hy0 : 0 ≤ y
    · exact (Nat.floor_lt hy0).mpr (by exact_mod_cast hy)
    · rw [Nat.floor_of_nonpos (not_le.mp hy0).le]; decide
  interval_cases ⌊y⌋₊ <;> simp

/-- Monotonicity of `Nat.omegaStarLE` in the real cutoff $y$. -/
theorem omegaStarLE_mono_left {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) (n : ℕ) :
    omegaStarLE y₁ n ≤ omegaStarLE y₂ n := by
  rw [omegaStarLE_def, omegaStarLE_def]
  refine Finset.card_le_card (Finset.filter_subset_filter _ fun p hp ↦ ?_)
  rw [Nat.mem_primesLE] at hp ⊢
  exact ⟨hp.1.trans (Nat.floor_mono hy), hp.2⟩

/-- For every $n \ge 1$ and $y \in \mathbb{R}$, $\omega^*_{\le y}(n) \le \omega^*(n)$. -/
theorem omegaStarLE_le_omegaStar {y : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    omegaStarLE y n ≤ omegaStar n := by
  rw [omegaStarLE_def, omegaStar_def]
  refine Finset.card_le_card fun p hp ↦ ?_
  rcases Finset.mem_filter.mp hp with ⟨hpP, hdvd⟩
  exact mem_shiftedPrimeDivisors_iff.mpr ⟨by omega, (Nat.mem_primesLE.mp hpP).2, hdvd⟩

/-- Sharpness witness for the hypothesis $1 \le n$ in `Nat.omegaStarLE_le_omegaStar`: at $n = 0$
and $y = 2$, $\omega^*(0) = 0 < 1 = \omega^*_{\le 2}(0)$. -/
theorem omegaStar_lt_omegaStarLE_zero : omegaStar 0 < omegaStarLE 2 0 := by
  rw [omegaStar_zero, omegaStarLE_def, show ⌊(2 : ℝ)⌋₊ = 2 by norm_num]; decide

/-- When $1 \le n < \lfloor y \rfloor_+$, every prime $p$ with $p - 1 \mid n$ satisfies
$p \le n + 1 \le \lfloor y \rfloor_+$, so $\omega^*(n) = \omega^*_{\le y}(n)$. -/
theorem omegaStar_eq_omegaStarLE_of_lt {y : ℝ} {n : ℕ} (hn : 1 ≤ n) (hny : n < ⌊y⌋₊) :
    omegaStar n = omegaStarLE y n := by
  rw [omegaStar_def, omegaStarLE_def]; congr 1; ext p
  rw [mem_shiftedPrimeDivisors_iff, Finset.mem_filter, Nat.mem_primesLE]
  refine ⟨fun ⟨_, hp, hdvd⟩ ↦ ?_, fun ⟨⟨_, hp⟩, hdvd⟩ ↦ ⟨by omega, hp, hdvd⟩⟩
  have := Nat.le_of_dvd (by omega) hdvd
  have := hp.one_le; exact ⟨⟨by omega, hp⟩, hdvd⟩

/-- When $1 \le n \le \lfloor y \rfloor_+$, at most the single integer $\lfloor y \rfloor_+ + 1$
can belong to $\mathcal{P}^*(n)$ without lying in `Nat.primesLE ⌊y⌋₊`, yielding
$\omega^*(n) \le \omega^*_{\le y}(n) + 1$. -/
theorem omegaStar_le_omegaStarLE_add_one {y : ℝ} {n : ℕ} (hn : 1 ≤ n) (hny : n ≤ ⌊y⌋₊) :
    omegaStar n ≤ omegaStarLE y n + 1 := by
  rcases eq_or_lt_of_le hny with heq | hlt
  · rw [omegaStar_def, omegaStarLE_def, ← heq]
    have hsub : shiftedPrimeDivisors n ⊆
        insert (n + 1) ((Nat.primesLE n).filter (fun p ↦ p - 1 ∣ n)) := fun p hp ↦ by
      have hplen : p ≤ n + 1 := le_add_one_of_mem_shiftedPrimeDivisors hp
      rcases mem_shiftedPrimeDivisors_iff.mp hp with ⟨_, hprime, hdvd⟩
      rcases eq_or_lt_of_le hplen with rfl | hltp
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, hprime⟩, hdvd⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  · rw [omegaStar_eq_omegaStarLE_of_lt hn hlt]; omega

private lemma card_filter_dvd_Icc_eq (N : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ((Finset.Icc 1 N).filter (fun n ↦ d ∣ n)).card = N / d := by
  have hbij : (Finset.Icc 1 (N / d)).image (fun k ↦ d * k) =
      (Finset.Icc 1 N).filter (fun n ↦ d ∣ n) := by
    ext n; simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_filter]
    refine ⟨fun ⟨k, ⟨hk1, hkN⟩, hkn⟩ ↦ ?_, fun ⟨⟨hn1, hnN⟩, k, hnk⟩ ↦ ?_⟩
    · subst hkn
      exact ⟨⟨hk1.trans (Nat.le_mul_of_pos_left k hd),
        (Nat.mul_le_mul_left d hkN).trans (Nat.mul_div_le N d)⟩, dvd_mul_right d k⟩
    · subst hnk
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at hn1
      exact ⟨k, ⟨hk1, (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hnN)⟩, rfl⟩
  rw [← hbij, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega : d ≠ 0)),
    Nat.card_Icc, Nat.add_sub_cancel]

private lemma card_divisors_le_two_mul_sqrt (N : ℕ) : N.divisors.card ≤ 2 * N.sqrt := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  rw [← Finset.card_filter_add_card_filter_not (fun d ↦ d ≤ N.sqrt)]
  have hle : (N.divisors.filter (fun d ↦ d ≤ N.sqrt)).card ≤ N.sqrt := by
    refine (Finset.card_le_card (t := Finset.Icc 1 N.sqrt) fun d hd ↦ ?_).trans (by simp)
    rcases Finset.mem_filter.mp hd with ⟨hdN, hds⟩
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdN, hds⟩
  have hgt : (N.divisors.filter (fun d ↦ ¬ d ≤ N.sqrt)).card ≤ N.sqrt := by
    refine (Finset.card_le_card_of_injOn (t := Finset.Icc 1 N.sqrt) (fun d ↦ N / d)
      (fun d hd ↦ ?_) (fun d₁ hd₁ d₂ hd₂ heq ↦ ?_)).trans (by simp)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hd ⊢
      rcases Nat.mem_divisors.mp hd.1 with ⟨hdvd, _⟩
      have hmul : d * (N / d) = N := Nat.mul_div_cancel' hdvd
      have hpos : 1 ≤ N / d := by
        rcases eq_or_ne (N / d) 0 with h0 | hne
        · rw [h0, mul_zero] at hmul; exact absurd hmul.symm hN0
        · exact Nat.pos_of_ne_zero hne
      have hlt_sq : N < (N.sqrt + 1) * (N.sqrt + 1) := Nat.lt_succ_sqrt N
      refine ⟨hpos, ?_⟩
      by_contra! hcontra
      have := Nat.mul_le_mul (by omega : N.sqrt + 1 ≤ d) (by omega : N.sqrt + 1 ≤ N / d)
      omega
    · simp only [Finset.mem_coe, Finset.mem_filter] at hd₁ hd₂; dsimp only at heq
      have h1 := (Nat.mem_divisors.mp hd₁.1).1
      have h2 := (Nat.mem_divisors.mp hd₂.1).1
      have hq_pos : 0 < N / d₁ := by
        have hmul := Nat.mul_div_cancel' h1
        rcases eq_or_ne (N / d₁) 0 with h0 | hne
        · rw [h0, mul_zero] at hmul; exact absurd hmul.symm hN0
        · exact Nat.pos_of_ne_zero hne
      calc d₁ = (d₁ * (N / d₁)) / (N / d₁) := (Nat.mul_div_cancel d₁ hq_pos).symm
        _ = N / (N / d₁) := by rw [Nat.mul_div_cancel' h1]
        _ = N / (N / d₂) := by rw [heq]
        _ = (d₂ * (N / d₂)) / (N / d₂) := by rw [Nat.mul_div_cancel' h2]
        _ = d₂ := Nat.mul_div_cancel d₂ (heq ▸ hq_pos)
  omega

/-- Exact floor-LCM double-counting identity for the second moment of `Nat.omegaStarLE`:
for every real cutoff $y$ and every $N \in \mathbb{N}$,
$\sum_{n=1}^N \omega^*_{\le y}(n)^2 =
\sum_{p \le \lfloor y \rfloor_+} \sum_{q \le \lfloor y \rfloor_+}
\lfloor N / \mathrm{lcm}(p - 1, q - 1) \rfloor$. -/
theorem sum_Icc_omegaStarLE_sq_eq (y : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (Nat.omegaStarLE y n) ^ 2 =
      ∑ p ∈ Nat.primesLE ⌊y⌋₊, ∑ q ∈ Nat.primesLE ⌊y⌋₊, N / ((p - 1).lcm (q - 1)) := by
  have hsq : ∀ n : ℕ, (omegaStarLE y n) ^ 2 =
      ∑ p ∈ Nat.primesLE ⌊y⌋₊, ∑ q ∈ Nat.primesLE ⌊y⌋₊,
        if (p - 1).lcm (q - 1) ∣ n then 1 else 0 := fun n ↦ by
    rw [sq, omegaStarLE_def, Finset.card_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [Nat.lcm_dvd_iff]
    by_cases hp : p - 1 ∣ n <;> by_cases hq : q - 1 ∣ n <;> simp [hp, hq]
  simp_rw [hsq]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [← Finset.card_filter]
  have hp2 : 2 ≤ p := (Nat.mem_primesLE.mp hp).2.two_le
  have hq2 : 2 ≤ q := (Nat.mem_primesLE.mp hq).2.two_le
  exact card_filter_dvd_Icc_eq N (Nat.lcm_pos (by omega : 0 < p - 1) (by omega : 0 < q - 1))

/-- Boundary comparison between the second moments of `Nat.omegaStar` and `Nat.omegaStarLE x` on
$[1, \lfloor x \rfloor_+]$ for $x \ge 1$: their difference is nonnegative and at most
$4 \sqrt{x} + 1$. -/
theorem sum_Icc_omegaStar_sq_sub_omegaStarLE_sq_bounds {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Nat.omegaStar n : ℝ) ^ 2) -
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Nat.omegaStarLE x n : ℝ) ^ 2) ∧
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Nat.omegaStar n : ℝ) ^ 2) -
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Nat.omegaStarLE x n : ℝ) ^ 2) ≤
        4 * Real.sqrt x + 1 := by
  have hN1 : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx
  refine ⟨sub_nonneg.mpr (Finset.sum_le_sum fun n hn ↦ ?_), ?_⟩
  · exact pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast omegaStarLE_le_omegaStar (Finset.mem_Icc.mp hn).1) 2
  · rw [← Finset.sum_sub_distrib, ← Finset.insert_right_Ico hN1,
      Finset.sum_insert Finset.right_notMem_Ico]
    have htail : ∑ n ∈ Finset.Ico 1 ⌊x⌋₊,
        ((omegaStar n : ℝ) ^ 2 - (omegaStarLE x n : ℝ) ^ 2) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        rcases Finset.mem_Ico.mp hn with ⟨hn1, hnx⟩
        rw [omegaStar_eq_omegaStarLE_of_lt hn1 hnx, sub_self]
    rw [htail, add_zero]
    have htop : (omegaStar ⌊x⌋₊ : ℝ) ≤ (omegaStarLE x ⌊x⌋₊ : ℝ) + 1 := by
      exact_mod_cast omegaStar_le_omegaStarLE_add_one hN1 le_rfl
    have hdiff : (omegaStar ⌊x⌋₊ : ℝ) ^ 2 - (omegaStarLE x ⌊x⌋₊ : ℝ) ^ 2 ≤
        2 * (omegaStarLE x ⌊x⌋₊ : ℝ) + 1 := by
      nlinarith [htop, show (0 : ℝ) ≤ (omegaStar ⌊x⌋₊ : ℝ) by positivity,
        show (0 : ℝ) ≤ (omegaStarLE x ⌊x⌋₊ : ℝ) by positivity]
    have hdiv_le : (omegaStarLE x ⌊x⌋₊ : ℝ) ≤ 2 * (⌊x⌋₊.sqrt : ℝ) := by
      exact_mod_cast ((omegaStarLE_le_omegaStar hN1).trans
        (omegaStar_le_card_divisors ⌊x⌋₊)).trans (card_divisors_le_two_mul_sqrt ⌊x⌋₊)
    have hsqrt_le : (⌊x⌋₊.sqrt : ℝ) ≤ Real.sqrt x := by
      refine (Real.le_sqrt (by positivity) (by linarith)).mpr ?_
      calc (⌊x⌋₊.sqrt : ℝ) ^ 2 = ((⌊x⌋₊.sqrt * ⌊x⌋₊.sqrt : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.sqrt_le ⌊x⌋₊
        _ ≤ x := Nat.floor_le (by linarith)
    linarith

/-! ### Euler-totient GCD prime-pair LCM identity and second-moment sandwich -/

/-- Exact Murty–Murty Euler-totient GCD identity for reciprocal LCMs of shifted primes:
for every $y \in \mathbb{R}$,
$\sum_{p, q \le \lfloor y \rfloor_+} \frac{1}{\mathrm{lcm}(p - 1, q - 1)} =
\sum_{d=1}^{\lfloor y \rfloor_+} \varphi(d)
\left(\sum_{p \in \mathcal{P}_d(y)} \frac{1}{p - 1}\right)^2$. -/
theorem sum_primesLE_inv_lcm_sub_one_eq (y : ℝ) :
    (∑ p ∈ Nat.primesLE ⌊y⌋₊, ∑ q ∈ Nat.primesLE ⌊y⌋₊, (((p - 1).lcm (q - 1) : ℕ) : ℝ)⁻¹) =
      ∑ d ∈ Finset.Icc 1 ⌊y⌋₊,
        (d.totient : ℝ) * (∑ p ∈ Nat.primesCongrOne d y, (((p - 1 : ℕ) : ℝ)⁻¹)) ^ 2 := by
  have hterm : ∀ p ∈ Nat.primesLE ⌊y⌋₊, ∀ q ∈ Nat.primesLE ⌊y⌋₊,
      (((p - 1).lcm (q - 1) : ℕ) : ℝ)⁻¹ =
        ∑ d ∈ Finset.Icc 1 ⌊y⌋₊,
          if d ∣ p - 1 ∧ d ∣ q - 1 then
            (d.totient : ℝ) * (((p - 1 : ℕ) : ℝ)⁻¹ * (((q - 1 : ℕ) : ℝ)⁻¹))
          else 0 := fun p hp q hq ↦ by
    rcases Nat.mem_primesLE.mp hp with ⟨hpy, hp_prime⟩
    rcases Nat.mem_primesLE.mp hq with ⟨hqy, hq_prime⟩
    have ha_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp_prime.one_lt
    have hb_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq_prime.one_lt
    have hgcd_pos : 0 < (p - 1).gcd (q - 1) := Nat.gcd_pos_of_pos_left _ ha_pos
    have hlcm_pos : 0 < (p - 1).lcm (q - 1) := Nat.lcm_pos ha_pos hb_pos
    have haR : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast ha_pos
    have hbR : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast hb_pos
    have hlcmR : (0 : ℝ) < (((p - 1).lcm (q - 1) : ℕ) : ℝ) := by exact_mod_cast hlcm_pos
    have hmul : ((p - 1).gcd (q - 1) : ℝ) * (((p - 1).lcm (q - 1) : ℕ) : ℝ) =
        ((p - 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm (p - 1) (q - 1)
    have hinv_eq : (((p - 1).lcm (q - 1) : ℕ) : ℝ)⁻¹ =
        (((p - 1).gcd (q - 1) : ℕ) : ℝ) * (((p - 1 : ℕ) : ℝ)⁻¹ * (((q - 1 : ℕ) : ℝ)⁻¹)) := by
      field_simp [haR.ne', hbR.ne', hlcmR.ne']; linarith
    have hdiv_eq : ((p - 1).gcd (q - 1)).divisors =
        (Finset.Icc 1 ⌊y⌋₊).filter (fun d ↦ d ∣ p - 1 ∧ d ∣ q - 1) := by
      ext d; rw [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc, Nat.dvd_gcd_iff]
      exact ⟨fun ⟨⟨hdp, hdq⟩, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hdp ha_pos,
        (Nat.le_of_dvd ha_pos hdp).trans (by omega)⟩, hdp, hdq⟩,
        fun ⟨_, hdp, hdq⟩ ↦ ⟨⟨hdp, hdq⟩, hgcd_pos.ne'⟩⟩
    have htot_sum : (((p - 1).gcd (q - 1) : ℕ) : ℝ) =
        ∑ d ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun d ↦ d ∣ p - 1 ∧ d ∣ q - 1), (d.totient : ℝ) := by
      rw [← hdiv_eq]; exact_mod_cast (Nat.sum_totient ((p - 1).gcd (q - 1))).symm
    rw [hinv_eq, htot_sum, Finset.sum_mul, Finset.sum_filter]
  calc
    (∑ p ∈ Nat.primesLE ⌊y⌋₊, ∑ q ∈ Nat.primesLE ⌊y⌋₊, (((p - 1).lcm (q - 1) : ℕ) : ℝ)⁻¹)
      = ∑ p ∈ Nat.primesLE ⌊y⌋₊, ∑ q ∈ Nat.primesLE ⌊y⌋₊, ∑ d ∈ Finset.Icc 1 ⌊y⌋₊,
          if d ∣ p - 1 ∧ d ∣ q - 1 then
            (d.totient : ℝ) * (((p - 1 : ℕ) : ℝ)⁻¹ * (((q - 1 : ℕ) : ℝ)⁻¹))
          else 0 :=
        Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ hterm p hp q hq
    _ = ∑ d ∈ Finset.Icc 1 ⌊y⌋₊, ∑ p ∈ Nat.primesLE ⌊y⌋₊, ∑ q ∈ Nat.primesLE ⌊y⌋₊,
          if d ∣ p - 1 ∧ d ∣ q - 1 then
            (d.totient : ℝ) * (((p - 1 : ℕ) : ℝ)⁻¹ * (((q - 1 : ℕ) : ℝ)⁻¹))
          else 0 := by
        rw [Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm]; exact Finset.sum_comm
    _ = ∑ d ∈ Finset.Icc 1 ⌊y⌋₊,
          (d.totient : ℝ) * (∑ p ∈ Nat.primesCongrOne d y, (((p - 1 : ℕ) : ℝ)⁻¹)) ^ 2 := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        have hfilt : (Nat.primesLE ⌊y⌋₊).filter (fun p ↦ d ∣ p - 1) =
            Nat.primesCongrOne d y := by
          ext p; rw [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primesCongrOne_iff_le_floor]
          exact ⟨fun ⟨⟨hpy, hp⟩, hdvd⟩ ↦ ⟨hp, hpy,
            (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr ⟨hp, hdvd⟩).modEq⟩,
            fun ⟨hp, hpy, hmod⟩ ↦ ⟨⟨hpy, hp⟩,
              (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mp
                (Nat.isPrimeCongrOne_iff.mpr ⟨hp, hmod⟩)).2⟩⟩
        have hinner : (∑ p ∈ Nat.primesLE ⌊y⌋₊, ∑ q ∈ Nat.primesLE ⌊y⌋₊,
            if d ∣ p - 1 ∧ d ∣ q - 1 then
              (d.totient : ℝ) * (((p - 1 : ℕ) : ℝ)⁻¹ * (((q - 1 : ℕ) : ℝ)⁻¹))
            else 0) =
            (d.totient : ℝ) *
              ((∑ p ∈ (Nat.primesLE ⌊y⌋₊).filter (fun p ↦ d ∣ p - 1), (((p - 1 : ℕ) : ℝ)⁻¹)) *
               (∑ q ∈ (Nat.primesLE ⌊y⌋₊).filter (fun q ↦ d ∣ q - 1), (((q - 1 : ℕ) : ℝ)⁻¹))) := by
          simp_rw [Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          by_cases hdp : d ∣ p - 1 <;> by_cases hdq : d ∣ q - 1 <;> simp [hdp, hdq]
        rw [hinner, hfilt, ← sq]

/-- Unconditional upper second-moment inequality for `Nat.omegaStar` ($x \ge 1$):
$\sum_{n=1}^{\lfloor x \rfloor_+} \omega^*(n)^2 \le
x \sum_{p, q \le \lfloor x \rfloor_+} \frac{1}{\mathrm{lcm}(p - 1, q - 1)} + 4\sqrt{x} + 1$. -/
theorem sum_Icc_omegaStar_sq_le_mul_sum_inv_lcm_add {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Nat.omegaStar n : ℝ) ^ 2) ≤
      x * (∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ q ∈ Nat.primesLE ⌊x⌋₊,
        (((p - 1).lcm (q - 1) : ℕ) : ℝ)⁻¹) + 4 * Real.sqrt x + 1 := by
  have hbd := (sum_Icc_omegaStar_sq_sub_omegaStarLE_sq_bounds hx).2
  have hid : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (omegaStarLE x n : ℝ) ^ 2) =
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ q ∈ Nat.primesLE ⌊x⌋₊,
        ((⌊x⌋₊ / ((p - 1).lcm (q - 1)) : ℕ) : ℝ) := by
    exact_mod_cast sum_Icc_omegaStarLE_sq_eq x ⌊x⌋₊
  have hle_lcm : (∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ q ∈ Nat.primesLE ⌊x⌋₊,
      ((⌊x⌋₊ / ((p - 1).lcm (q - 1)) : ℕ) : ℝ)) ≤
      x * (∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ q ∈ Nat.primesLE ⌊x⌋₊,
        (((p - 1).lcm (q - 1) : ℕ) : ℝ)⁻¹) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q hq ↦ ?_
    have hp2 : 2 ≤ p := (Nat.mem_primesLE.mp hp).2.two_le
    have hq2 : 2 ≤ q := (Nat.mem_primesLE.mp hq).2.two_le
    set L := (p - 1).lcm (q - 1)
    have hL_pos : (0 : ℝ) < (L : ℝ) := by
      exact_mod_cast Nat.lcm_pos (by omega : 0 < p - 1) (by omega : 0 < q - 1)
    rw [← div_eq_mul_inv, le_div_iff₀ hL_pos]
    calc ((⌊x⌋₊ / L : ℕ) : ℝ) * (L : ℝ)
        = (((⌊x⌋₊ / L) * L : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ L
      _ ≤ x := Nat.floor_le (by linarith)
  linarith

/-- Unconditional $\sqrt{x}$-truncated lower second-moment inequality for `Nat.omegaStar`
($x \ge 1$):
$x \sum_{d=1}^{\lfloor \sqrt{x} \rfloor_+} \varphi(d)
\left(\sum_{p \in \mathcal{P}_d(\sqrt{x})} \frac{1}{p - 1}\right)^2 - x \le
\sum_{n=1}^{\lfloor x \rfloor_+} \omega^*(n)^2$. -/
theorem mul_sum_totient_primesCongrOne_sqrt_sub_le_sum_Icc_omegaStar_sq {x : ℝ} (hx : 1 ≤ x) :
    x * (∑ d ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
        (d.totient : ℝ) * (∑ p ∈ Nat.primesCongrOne d (Real.sqrt x), (((p - 1 : ℕ) : ℝ)⁻¹)) ^ 2) -
      x ≤
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Nat.omegaStar n : ℝ) ^ 2 := by
  let y := Real.sqrt x
  have hmono : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (omegaStarLE y n : ℝ) ^ 2) ≤
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (omegaStar n : ℝ) ^ 2 :=
    Finset.sum_le_sum fun n hn ↦ pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast omegaStarLE_le_omegaStar (Finset.mem_Icc.mp hn).1) 2
  have hid : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (omegaStarLE y n : ℝ) ^ 2) =
      ∑ p ∈ Nat.primesLE ⌊y⌋₊, ∑ q ∈ Nat.primesLE ⌊y⌋₊,
        ((⌊x⌋₊ / ((p - 1).lcm (q - 1)) : ℕ) : ℝ) := by
    exact_mod_cast sum_Icc_omegaStarLE_sq_eq y ⌊x⌋₊
  have hterm_lo : ∀ p ∈ Nat.primesLE ⌊y⌋₊, ∀ q ∈ Nat.primesLE ⌊y⌋₊,
      x * (((p - 1).lcm (q - 1) : ℕ) : ℝ)⁻¹ - 1 ≤
        ((⌊x⌋₊ / ((p - 1).lcm (q - 1)) : ℕ) : ℝ) := fun p hp q hq ↦ by
    have hp2 : 2 ≤ p := (Nat.mem_primesLE.mp hp).2.two_le
    have hq2 : 2 ≤ q := (Nat.mem_primesLE.mp hq).2.two_le
    set L := (p - 1).lcm (q - 1)
    have hL_nat : 0 < L := Nat.lcm_pos (by omega : 0 < p - 1) (by omega : 0 < q - 1)
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_nat
    have hx_lt : x ≤ (L : ℝ) * (((⌊x⌋₊ / L : ℕ) : ℝ) + 1) :=
      (Nat.lt_floor_add_one x).le.trans (by exact_mod_cast Nat.lt_mul_div_succ ⌊x⌋₊ hL_nat)
    have hdiv : x * (L : ℝ)⁻¹ ≤ ((⌊x⌋₊ / L : ℕ) : ℝ) + 1 := by
      rwa [← div_eq_mul_inv, div_le_iff₀' hL_pos]
    linarith
  have hsum_lo : x * (∑ p ∈ Nat.primesLE ⌊y⌋₊, ∑ q ∈ Nat.primesLE ⌊y⌋₊,
        (((p - 1).lcm (q - 1) : ℕ) : ℝ)⁻¹) - ((Nat.primesLE ⌊y⌋₊).card : ℝ) ^ 2 ≤
      ∑ p ∈ Nat.primesLE ⌊y⌋₊, ∑ q ∈ Nat.primesLE ⌊y⌋₊,
        ((⌊x⌋₊ / ((p - 1).lcm (q - 1)) : ℕ) : ℝ) := by
    have h1 := Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ hterm_lo p hp q hq
    have h2 : (∑ p ∈ Nat.primesLE ⌊y⌋₊, ∑ q ∈ Nat.primesLE ⌊y⌋₊,
        (x * (((p - 1).lcm (q - 1) : ℕ) : ℝ)⁻¹ - 1)) =
        x * (∑ p ∈ Nat.primesLE ⌊y⌋₊, ∑ q ∈ Nat.primesLE ⌊y⌋₊,
          (((p - 1).lcm (q - 1) : ℕ) : ℝ)⁻¹) - ((Nat.primesLE ⌊y⌋₊).card : ℝ) ^ 2 := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
      ring
    linarith
  have hcard_sq : ((Nat.primesLE ⌊y⌋₊).card : ℝ) ^ 2 ≤ x := by
    have hsub : Nat.primesLE ⌊y⌋₊ ⊆ Finset.Icc 1 ⌊y⌋₊ := fun p hp ↦
      Finset.mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.one_le, (Nat.mem_primesLE.mp hp).1⟩
    have hcard_nat : (Nat.primesLE ⌊y⌋₊).card ≤ ⌊y⌋₊ := (Finset.card_le_card hsub).trans (by simp)
    have hcard_real : ((Nat.primesLE ⌊y⌋₊).card : ℝ) ≤ y :=
      (show ((Nat.primesLE ⌊y⌋₊).card : ℝ) ≤ (⌊y⌋₊ : ℝ) by exact_mod_cast hcard_nat).trans
        (Nat.floor_le (Real.sqrt_nonneg x))
    exact (pow_le_pow_left₀ (by positivity) hcard_real 2).trans_eq (Real.sq_sqrt (by linarith))
  rw [← sum_primesLE_inv_lcm_sub_one_eq y]
  linarith

/-! ### Integration by parts for progression prime reciprocals -/

private lemma filter_Icc_zero_isPrimeCongrOne_eq (d : ℕ) (t : ℝ) :
    (Finset.Icc 0 ⌊t⌋₊).filter (Nat.IsPrimeCongrOne d) = Nat.primesCongrOne d t := by
  ext p
  rw [Finset.mem_filter, Finset.mem_Icc, Nat.isPrimeCongrOne_iff,
    Nat.mem_primesCongrOne_iff_le_floor]
  exact ⟨fun ⟨⟨_, hpt⟩, hp, hmod⟩ ↦ ⟨hp, hpt, hmod⟩,
    fun ⟨hp, hpt, hmod⟩ ↦ ⟨⟨Nat.zero_le p, hpt⟩, hp, hmod⟩⟩

private lemma sum_Icc_zero_boole_isPrimeCongrOne (d : ℕ) (t : ℝ) :
    (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (if Nat.IsPrimeCongrOne d k then (1 : ℝ) else 0)) =
      (Nat.primeCountingMod t d 1 : ℝ) := by
  rw [Finset.sum_boole, filter_Icc_zero_isPrimeCongrOne_eq, ← Nat.primeCountingMod_one_right]

/-- Integration by parts (Abel summation) for reciprocal primes congruent to $1$ modulo $d$:
for $d \ge 1$ and $x \ge 2$,
$\sum_{p \in \mathcal{P}_d(x)} \frac{1}{p} =
\frac{\pi(x; d, 1)}{x} + \int_2^x \frac{\pi(t; d, 1)}{t^2}\,\mathrm{d}t$. -/
theorem sum_inv_primesCongrOne_eq_add_integral {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 2 ≤ x) :
    (∑ p ∈ Nat.primesCongrOne d x, (p : ℝ)⁻¹) =
      (Nat.primeCountingMod x d 1 : ℝ) / x +
        ∫ t in (2 : ℝ)..x, (Nat.primeCountingMod t d 1 : ℝ) / t ^ 2 := by
  let c : ℕ → ℝ := fun k ↦ if Nat.IsPrimeCongrOne d k then 1 else 0
  let f : ℝ → ℝ := fun t ↦ t⁻¹
  have hc0 : c 0 = 0 := ite_eq_right_iff.mpr fun h ↦ absurd (hd.trans_lt h.lt) (by omega)
  have hc1 : c 1 = 0 := ite_eq_right_iff.mpr fun h ↦ absurd (hd.trans_lt h.lt) (by omega)
  have hf_diff : ∀ t ∈ Set.Icc (2 : ℝ) x, DifferentiableAt ℝ f t := fun t ht ↦
    differentiableAt_inv (by linarith [ht.1])
  have hderiv : deriv f = fun t : ℝ ↦ -(t ^ 2)⁻¹ := by ext t; exact deriv_inv
  have hf_int : MeasureTheory.IntegrableOn (deriv f) (Set.Icc (2 : ℝ) x) := by
    rw [hderiv]
    exact (ContinuousOn.neg (ContinuousOn.inv₀ (continuousOn_pow 2)
      fun t ht ↦ by positivity [ht.1])).integrableOn_Icc
  have habel := sum_mul_eq_sub_integral_mul₁ c hc0 hc1 x hf_diff hf_int
  have hlhs : (∑ k ∈ Finset.Icc 0 ⌊x⌋₊, f k * c k) =
      ∑ p ∈ Nat.primesCongrOne d x, (p : ℝ)⁻¹ := by
    dsimp [f, c]; simp_rw [mul_boole]
    rw [← Finset.sum_filter, filter_Icc_zero_isPrimeCongrOne_eq]
  have hrhs1 : f x * (∑ k ∈ Finset.Icc 0 ⌊x⌋₊, c k) =
      (Nat.primeCountingMod x d 1 : ℝ) / x := by
    dsimp [f, c]; rw [sum_Icc_zero_boole_isPrimeCongrOne, div_eq_inv_mul]
  have hint_eq : (∫ t in Set.Ioc (2 : ℝ) x, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) =
      -(∫ t in (2 : ℝ)..x, (Nat.primeCountingMod t d 1 : ℝ) / t ^ 2) := by
    rw [intervalIntegral.integral_of_le hx, ← MeasureTheory.integral_neg]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    dsimp [c]; rw [hderiv, sum_Icc_zero_boole_isPrimeCongrOne, div_eq_mul_inv]; ring
  rw [hlhs, hrhs1, hint_eq, sub_neg_eq_add] at habel
  exact habel

/-- For $d \ge 1$ and $x \ge 16$, truncating the Abel integral on $[2, x]$ to $[x^{3/4}, x]$
and dropping the nonnegative boundary term $\pi(x; d, 1) / x$ gives
$\int_{x^{3/4}}^x \frac{\pi(t; d, 1)}{t^2}\,\mathrm{d}t \le
\sum_{p \in \mathcal{P}_d(x)} \frac{1}{p}$. -/
theorem integral_primeCountingMod_div_sq_le_sum_inv {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 16 ≤ x) :
    (∫ t in (x ^ (3 / 4 : ℝ))..x, (Nat.primeCountingMod t d 1 : ℝ) / t ^ 2) ≤
      ∑ p ∈ Nat.primesCongrOne d x, (p : ℝ)⁻¹ := by
  let a : ℝ := x ^ (3 / 4 : ℝ)
  have h16_rpow : (2 : ℝ) ≤ (16 : ℝ) ^ (3 / 4 : ℝ) := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h2a : (2 : ℝ) ≤ a := h16_rpow.trans (Real.rpow_le_rpow (by norm_num) hx (by norm_num))
  have hax : a ≤ x :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one x)
  let c : ℕ → ℝ := fun k ↦ if Nat.IsPrimeCongrOne d k then 1 else 0
  let g : ℝ → ℝ := fun t ↦ (Nat.primeCountingMod t d 1 : ℝ) / t ^ 2
  have hg_int_Icc : MeasureTheory.IntegrableOn g (Set.Icc (2 : ℝ) x) := by
    have hbase : MeasureTheory.IntegrableOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Set.Icc (2 : ℝ) x) :=
      (ContinuousOn.inv₀ (continuousOn_pow 2) fun t ht ↦ by positivity [ht.1]).integrableOn_Icc
    refine (integrableOn_mul_sum_Icc (c := c) (m := 0) (by norm_num : (0 : ℝ) ≤ 2)
      hbase).congr_fun (fun t _ ↦ ?_) measurableSet_Icc
    dsimp [c, g]; rw [sum_Icc_zero_boole_isPrimeCongrOne, div_eq_inv_mul]
  have hint1 : IntervalIntegrable g MeasureTheory.volume (2 : ℝ) a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h2a).mpr
      (hg_int_Icc.mono_set (Set.Icc_subset_Icc_right hax))
  have hint2 : IntervalIntegrable g MeasureTheory.volume a x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hax).mpr
      (hg_int_Icc.mono_set (Set.Icc_subset_Icc_left h2a))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hint1_nonneg : 0 ≤ ∫ t in (2 : ℝ)..a, g t :=
    intervalIntegral.integral_nonneg h2a fun t _ ↦ by dsimp [g]; positivity
  have hterm_nonneg : 0 ≤ (Nat.primeCountingMod x d 1 : ℝ) / x := by positivity
  have habel := sum_inv_primesCongrOne_eq_add_integral hd (by linarith : (2 : ℝ) ≤ x)
  dsimp [g] at hsplit hint1_nonneg ⊢; linarith

/-- For $d \ge 1$ and $x \ge 16$, comparing $1 / p \le 1 / (p - 1)$ termwise on
$\mathcal{P}_d(x)$ gives
$\int_{x^{3/4}}^x \frac{\pi(t; d, 1)}{t^2}\,\mathrm{d}t \le
\sum_{p \in \mathcal{P}_d(x)} \frac{1}{p - 1}$. -/
theorem integral_primeCountingMod_div_sq_le_sum_inv_sub_one {d : ℕ} (hd : 1 ≤ d)
    {x : ℝ} (hx : 16 ≤ x) :
    (∫ t in (x ^ (3 / 4 : ℝ))..x, (Nat.primeCountingMod t d 1 : ℝ) / t ^ 2) ≤
      ∑ p ∈ Nat.primesCongrOne d x, (((p - 1 : ℕ) : ℝ)⁻¹) := by
  refine (integral_primeCountingMod_div_sq_le_sum_inv hd hx).trans
    (Finset.sum_le_sum fun p hp ↦ ?_)
  have hp_prime : p.Prime := (Nat.mem_primesCongrOne_iff.mp hp).1
  exact inv_anti₀ (by exact_mod_cast Nat.sub_pos_of_lt hp_prime.one_lt)
    (by exact_mod_cast Nat.sub_le p 1)

/-! ### The Murty–Murty conjecture on the second moment of $\omega^*$ -/

/-- **Murty–Murty Shifted-Prime Omega Second-Moment Conjecture** (open; R. M. Murty and
V. K. Murty, "A variant of the Hardy–Ramanujan theorem", *Hardy–Ramanujan J.* **44** (2021),
32–40): there exists a positive constant $C > 0$ such that
$\sum_{1 \le n \le \lfloor x \rfloor_+} \omega^*(n)^2 \sim C x \log x$ as $x \to \infty$. -/
def MurtyOmegaStarConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧
    Asymptotics.IsEquivalent Filter.atTop
      (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Nat.omegaStar n : ℝ) ^ 2)
      (fun x : ℝ ↦ C * x * Real.log x)

/-- Definitional equality for `Nat.MurtyOmegaStarConjecture`. -/
theorem murtyOmegaStarConjecture_def :
    MurtyOmegaStarConjecture =
      (∃ C : ℝ, 0 < C ∧
        Asymptotics.IsEquivalent Filter.atTop
          (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Nat.omegaStar n : ℝ) ^ 2)
          (fun x : ℝ ↦ C * x * Real.log x)) := by rfl

/-- Unfolding equivalence for `Nat.MurtyOmegaStarConjecture`. -/
@[simp, grind =]
theorem murtyOmegaStarConjecture_iff :
    MurtyOmegaStarConjecture ↔
      ∃ C : ℝ, 0 < C ∧
        Asymptotics.IsEquivalent Filter.atTop
          (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Nat.omegaStar n : ℝ) ^ 2)
          (fun x : ℝ ↦ C * x * Real.log x) := by rfl

/-- Conditional on `Nat.MurtyOmegaStarConjecture`, the second moment
$\sum_{1 \le n \le \lfloor x \rfloor_+} \omega^*(n)^2$ has exact order of magnitude
$\Theta(x \log x)$ as $x \to \infty$. -/
theorem MurtyOmegaStarConjecture.isTheta (h : MurtyOmegaStarConjecture) :
    Asymptotics.IsTheta Filter.atTop
      (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Nat.omegaStar n : ℝ) ^ 2)
      (fun x : ℝ ↦ x * Real.log x) := by
  rcases murtyOmegaStarConjecture_iff.mp h with ⟨C, hC, heq⟩
  have hθ := heq.isTheta
  simp_rw [mul_assoc] at hθ
  exact (Asymptotics.isTheta_const_mul_right hC.ne').mp hθ

end Nat

end
