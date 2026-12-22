module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.PrimeCounting

import TauCeti.NumberTheory.PrimeCounting

/-!
# Prime Gaps and Cramér's Conjecture

This module defines the zero-indexed prime-gap sequence
`PaperLib.Nat.primeGap n = Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n` (so that in
$1$-indexed prime notation $p_m = \mathrm{nth}\ \mathrm{Prime}\ (m - 1)$, the $m$-th gap is
$g_m = p_{m+1} - p_m = \mathrm{primeGap}\ (m - 1)$ for $m \ge 1$), establishes its foundational
positivity, parity, and prime-counting interval properties, and formalizes the canonical (under
standard Lean axioms) statements of Cramér's conjecture (`PaperLib.Nat.CramersConjecture`) and
Cramér's conditional Riemann-hypothesis bound (`PaperLib.Nat.CramerRHPrimeGapBound`) following
Mathlib's `RiemannHypothesis` pattern.

Every declaration in this module uses only standard Lean axioms (zero `megatheorem`, zero
`@[megatheorem_corollary]`, zero `sorry`, zero custom axioms).

## Main declarations

- `PaperLib.Nat.primeGap`, `PaperLib.Nat.primeGap_def`: zero-indexed consecutive prime difference
  `Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n`.
- `PaperLib.Nat.nth_prime_lt_nth_prime_succ`, `PaperLib.Nat.nth_prime_le_nth_prime_succ`,
  `PaperLib.Nat.primeGap_pos`, `PaperLib.Nat.primeGap_ne_zero`,
  `PaperLib.Nat.nth_prime_add_primeGap`, `PaperLib.Nat.even_primeGap`,
  `PaperLib.Nat.two_le_primeGap`:
  strict monotonicity, positivity, parity for `n ≥ 1`, and lower bound `2 ≤ primeGap n` for
  `n ≥ 1`.
- `PaperLib.Nat.primeCounting_eq_of_mem_Ico`, `PaperLib.Nat.primeCounting_eq_iff_mem_Ico`,
  `PaperLib.Nat.card_Ico_nth_prime`:
  constant value `m` of `Nat.primeCounting` on `[p_{m-1}, p_m)` and $1$-indexed prime-gap length.
- `PaperLib.Nat.primeGap_zero`, `PaperLib.Nat.primeGap_one`, `PaperLib.Nat.primeGap_two`,
  `PaperLib.Nat.primeGap_three`: exact initial prime gaps `1, 2, 2, 4`.
- `PaperLib.Nat.HasPrimeGapLogSqBound`, `PaperLib.Nat.hasPrimeGapLogSqBound_def`,
  `PaperLib.Nat.hasPrimeGapLogSqBound_iff`, `PaperLib.Nat.CramersConjecture`,
  `PaperLib.Nat.cramersConjecture_def`, `PaperLib.Nat.cramersConjecture_iff`:
  explicit-constant and existential statements of Cramér's conjecture $g_n = O((\log p_n)^2)$.
- `PaperLib.Nat.HasRHPrimeGapBound`, `PaperLib.Nat.hasRHPrimeGapBound_def`,
  `PaperLib.Nat.hasRHPrimeGapBound_iff`, `PaperLib.Nat.CramerRHPrimeGapBound`,
  `PaperLib.Nat.cramerRHPrimeGapBound_def`, `PaperLib.Nat.cramerRHPrimeGapBound_iff`:
  explicit-constant and existential statements of Cramér's conditional bound
  $g_n = O(\sqrt{p_n} \log p_n)$.
- `PaperLib.Nat.HasPrimeGapLogSqBound.mono`, `PaperLib.Nat.HasRHPrimeGapBound.mono`,
  `PaperLib.Nat.cramersConjecture_iff_isBigO`, `PaperLib.Nat.cramerRHPrimeGapBound_iff_isBigO`,
  `PaperLib.Nat.HasPrimeGapLogSqBound.hasRHPrimeGapBound`,
  `PaperLib.Nat.cramerRHPrimeGapBound_of_cramersConjecture`,
  `PaperLib.Nat.not_hasPrimeGapLogSqBound_of_nonpos`,
  `PaperLib.Nat.not_hasPrimeGapLogSqBound_zero`,
  `PaperLib.Nat.not_hasRHPrimeGapBound_of_nonpos`, `PaperLib.Nat.not_hasRHPrimeGapBound_zero`:
  constant monotonicity, `Filter.atTop` `IsBigO` equivalences, conditional implication, and
  boundary sharpness at `C ≤ 0`.

## References

* John M. Campbell, *The prime-counting Copeland-Erdős constant*, arXiv:2309.13520 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Asymptotics Filter

namespace PaperLib.Nat

/-! ### 1. Prime Gaps and Prime-Counting Intervals -/

/-- The `n`-th zero-indexed prime gap
`p_{n+1} - p_n = Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n`, so `primeGap 0 = 3 - 2 = 1`,
`primeGap 1 = 5 - 3 = 2`, and for `m ≥ 1`, `primeGap (m - 1)` is the `m`-th prime gap in
`1`-indexed notation. -/
noncomputable def primeGap (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n

/-- Definitional equality for `PaperLib.Nat.primeGap`. -/
lemma primeGap_def (n : ℕ) :
    primeGap n = Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n := by
  rfl

/-- Consecutive primes in the increasing enumeration are strictly ordered. -/
theorem nth_prime_lt_nth_prime_succ (n : ℕ) :
    Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + 1) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)

/-- Consecutive primes in the increasing enumeration are ordered. -/
theorem nth_prime_le_nth_prime_succ (n : ℕ) :
    Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (n + 1) :=
  (nth_prime_lt_nth_prime_succ n).le

/-- Every prime gap is strictly positive. -/
@[simp]
theorem primeGap_pos (n : ℕ) : 0 < primeGap n :=
  Nat.sub_pos_of_lt (nth_prime_lt_nth_prime_succ n)

/-- Every prime gap is nonzero. -/
theorem primeGap_ne_zero (n : ℕ) : primeGap n ≠ 0 :=
  (primeGap_pos n).ne'

/-- Adding the `n`-th prime gap to the `n`-th prime recovers the `(n + 1)`-st prime. -/
@[simp]
theorem nth_prime_add_primeGap (n : ℕ) :
    Nat.nth Nat.Prime n + primeGap n = Nat.nth Nat.Prime (n + 1) :=
  Nat.add_sub_of_le (nth_prime_le_nth_prime_succ n)

private lemma odd_nth_prime {n : ℕ} (hn : 1 ≤ n) : Odd (Nat.nth Nat.Prime n) := by
  have hge : 3 ≤ Nat.nth Nat.Prime n := by
    calc
      3 = Nat.nth Nat.Prime 1 := Nat.nth_prime_one_eq_three.symm
      _ ≤ Nat.nth Nat.Prime n :=
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hn
  exact (Nat.prime_nth_prime n).odd_of_ne_two (by omega)

/-- Every prime gap from `n ≥ 1` onward is even, being the difference of two odd primes. -/
theorem even_primeGap {n : ℕ} (hn : 1 ≤ n) : Even (primeGap n) := by
  obtain ⟨a, ha⟩ := odd_nth_prime hn
  obtain ⟨b, hb⟩ := odd_nth_prime (by omega : 1 ≤ n + 1)
  have hle := nth_prime_le_nth_prime_succ n
  refine ⟨b - a, ?_⟩
  rw [primeGap_def]
  omega

/-- Every prime gap from `n ≥ 1` onward is at least `2`. -/
theorem two_le_primeGap {n : ℕ} (hn : 1 ≤ n) : 2 ≤ primeGap n := by
  have hpos := primeGap_pos n
  obtain ⟨k, hk⟩ := even_primeGap hn
  omega

/-- On the half-open interval `[p_{m-1}, p_m)` (`m ≥ 1`), the prime counting function
`Nat.primeCounting` takes the constant value `m`. -/
theorem primeCounting_eq_of_mem_Ico {m x : ℕ} (hm : 1 ≤ m)
    (hlo : Nat.nth Nat.Prime (m - 1) ≤ x) (hhi : x < Nat.nth Nat.Prime m) :
    x.primeCounting = m := by
  have hge : m ≤ x.primeCounting := by
    have hmono := Nat.monotone_primeCounting hlo
    rw [Nat.primeCounting_nth_prime] at hmono
    omega
  have hle : x.primeCounting ≤ m := by
    rw [Nat.primeCounting_eq_primeCounting'_succ]
    have hmono := Nat.monotone_primeCounting' (Nat.succ_le_of_lt hhi)
    rwa [Nat.primeCounting'_nth_eq] at hmono
  exact le_antisymm hle hge

/-- For `m ≥ 1`, `x.primeCounting = m` holds if and only if `x` lies in `[p_{m-1}, p_m)`. -/
theorem primeCounting_eq_iff_mem_Ico {m x : ℕ} (hm : 1 ≤ m) :
    x.primeCounting = m ↔ Nat.nth Nat.Prime (m - 1) ≤ x ∧ x < Nat.nth Nat.Prime m := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hlo, hhi⟩ ↦ primeCounting_eq_of_mem_Ico hm hlo hhi⟩
  · by_contra hlt
    push Not at hlt
    have hmono := Nat.monotone_primeCounting' (Nat.succ_le_of_lt hlt)
    rw [Nat.primeCounting'_nth_eq, ← Nat.primeCounting_eq_primeCounting'_succ, h] at hmono
    omega
  · by_contra hle
    push Not at hle
    have hmono := Nat.monotone_primeCounting hle
    rw [Nat.primeCounting_nth_prime, h] at hmono
    omega

/-- In `1`-indexed prime notation (`m ≥ 1`), the interval length `p_m - p_{m-1}` equals
`primeGap (m - 1)`. -/
theorem card_Ico_nth_prime (m : ℕ) (hm : 1 ≤ m) :
    Nat.nth Nat.Prime m - Nat.nth Nat.Prime (m - 1) = primeGap (m - 1) := by
  rw [primeGap_def, Nat.sub_add_cancel hm]

/-- The `0`-th prime gap `3 - 2` equals `1`. -/
@[simp]
theorem primeGap_zero : primeGap 0 = 1 := by
  simp [primeGap_def]

/-- The `1`-st prime gap `5 - 3` equals `2`. -/
@[simp]
theorem primeGap_one : primeGap 1 = 2 := by
  simp [primeGap_def]

/-- The `2`-nd prime gap `7 - 5` equals `2`. -/
@[simp]
theorem primeGap_two : primeGap 2 = 2 := by
  simp [primeGap_def]

/-- The `3`-rd prime gap `11 - 7` equals `4`. -/
@[simp]
theorem primeGap_three : primeGap 3 = 4 := by
  simp [primeGap_def]

/-! ### 2. Cramér's Prime-Gap Conjecture and Conditional RH Bound -/

/-- Explicit-constant predicate for Cramér's prime-gap bound: every prime gap from `n ≥ 1` onward
satisfies `g_n ≤ C * (log p_n) ^ 2`. -/
def HasPrimeGapLogSqBound (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → (primeGap n : ℝ) ≤ C * (Real.log (Nat.nth Nat.Prime n : ℝ)) ^ 2

/-- Definitional equality for `PaperLib.Nat.HasPrimeGapLogSqBound`. -/
lemma hasPrimeGapLogSqBound_def (C : ℝ) :
    HasPrimeGapLogSqBound C =
      (∀ n : ℕ, 1 ≤ n → (primeGap n : ℝ) ≤ C * (Real.log (Nat.nth Nat.Prime n : ℝ)) ^ 2) := by
  rfl

/-- Unfolding characterization of `PaperLib.Nat.HasPrimeGapLogSqBound`. -/
@[grind =]
theorem hasPrimeGapLogSqBound_iff {C : ℝ} :
    HasPrimeGapLogSqBound C ↔
      ∀ n : ℕ, 1 ≤ n → (primeGap n : ℝ) ≤ C * (Real.log (Nat.nth Nat.Prime n : ℝ)) ^ 2 :=
  Iff.rfl

/-- **Cramér's Conjecture** (1936): there exists a constant `C > 0` such that
`p_{n+1} - p_n ≤ C (log p_n)^2` for all `n ≥ 1`. -/
def CramersConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧ HasPrimeGapLogSqBound C

/-- Definitional equality for `PaperLib.Nat.CramersConjecture`. -/
lemma cramersConjecture_def :
    CramersConjecture = (∃ C : ℝ, 0 < C ∧ HasPrimeGapLogSqBound C) := by
  rfl

/-- Unfolding characterization of `PaperLib.Nat.CramersConjecture`. -/
@[grind =]
theorem cramersConjecture_iff :
    CramersConjecture ↔ ∃ C : ℝ, 0 < C ∧ HasPrimeGapLogSqBound C :=
  Iff.rfl

/-- Explicit-constant predicate for Cramér's conditional Riemann-hypothesis prime-gap bound:
every prime gap from `n ≥ 1` onward satisfies `g_n ≤ C * sqrt p_n * log p_n`. -/
def HasRHPrimeGapBound (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (primeGap n : ℝ) ≤ C * Real.sqrt (Nat.nth Nat.Prime n : ℝ) * Real.log (Nat.nth Nat.Prime n : ℝ)

/-- Definitional equality for `PaperLib.Nat.HasRHPrimeGapBound`. -/
lemma hasRHPrimeGapBound_def (C : ℝ) :
    HasRHPrimeGapBound C =
      (∀ n : ℕ, 1 ≤ n →
        (primeGap n : ℝ) ≤
          C * Real.sqrt (Nat.nth Nat.Prime n : ℝ) * Real.log (Nat.nth Nat.Prime n : ℝ)) := by
  rfl

/-- Unfolding characterization of `PaperLib.Nat.HasRHPrimeGapBound`. -/
@[grind =]
theorem hasRHPrimeGapBound_iff {C : ℝ} :
    HasRHPrimeGapBound C ↔
      ∀ n : ℕ, 1 ≤ n →
        (primeGap n : ℝ) ≤
          C * Real.sqrt (Nat.nth Nat.Prime n : ℝ) * Real.log (Nat.nth Nat.Prime n : ℝ) :=
  Iff.rfl

/-- **Cramér's Conditional RH Prime-Gap Bound** (1920): there exists a constant `C > 0` such that
`p_{n+1} - p_n ≤ C sqrt(p_n) log p_n` for all `n ≥ 1`. -/
def CramerRHPrimeGapBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ HasRHPrimeGapBound C

/-- Definitional equality for `PaperLib.Nat.CramerRHPrimeGapBound`. -/
lemma cramerRHPrimeGapBound_def :
    CramerRHPrimeGapBound = (∃ C : ℝ, 0 < C ∧ HasRHPrimeGapBound C) := by
  rfl

/-- Unfolding characterization of `PaperLib.Nat.CramerRHPrimeGapBound`. -/
@[grind =]
theorem cramerRHPrimeGapBound_iff :
    CramerRHPrimeGapBound ↔ ∃ C : ℝ, 0 < C ∧ HasRHPrimeGapBound C :=
  Iff.rfl

private lemma two_le_nth_prime_real (n : ℕ) : (2 : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) := by
  have h2 : 2 ≤ Nat.nth Nat.Prime n := by linarith [Nat.add_two_le_nth_prime n]
  exact_mod_cast h2

private lemma log_nth_prime_pos (n : ℕ) : 0 < Real.log (Nat.nth Nat.Prime n : ℝ) :=
  Real.log_pos (by linarith [two_le_nth_prime_real n])

/-- Parameter monotonicity for `PaperLib.Nat.HasPrimeGapLogSqBound`. -/
theorem HasPrimeGapLogSqBound.mono {C₁ C₂ : ℝ} (h : HasPrimeGapLogSqBound C₁) (hC : C₁ ≤ C₂) :
    HasPrimeGapLogSqBound C₂ := fun n hn ↦
  (h n hn).trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _))

/-- Parameter monotonicity for `PaperLib.Nat.HasRHPrimeGapBound`. -/
theorem HasRHPrimeGapBound.mono {C₁ C₂ : ℝ} (h : HasRHPrimeGapBound C₁) (hC : C₁ ≤ C₂) :
    HasRHPrimeGapBound C₂ := by
  intro n hn
  have hnonneg :
      0 ≤ Real.sqrt (Nat.nth Nat.Prime n : ℝ) * Real.log (Nat.nth Nat.Prime n : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (log_nth_prime_pos n).le
  calc
    (primeGap n : ℝ) ≤
        C₁ * Real.sqrt (Nat.nth Nat.Prime n : ℝ) * Real.log (Nat.nth Nat.Prime n : ℝ) := h n hn
    _ = C₁ * (Real.sqrt (Nat.nth Nat.Prime n : ℝ) * Real.log (Nat.nth Nat.Prime n : ℝ)) := by ring
    _ ≤ C₂ * (Real.sqrt (Nat.nth Nat.Prime n : ℝ) * Real.log (Nat.nth Nat.Prime n : ℝ)) :=
        mul_le_mul_of_nonneg_right hC hnonneg
    _ = C₂ * Real.sqrt (Nat.nth Nat.Prime n : ℝ) * Real.log (Nat.nth Nat.Prime n : ℝ) := by ring

/-- Cramér's conjecture is equivalent to the asymptotic big-$O$ bound
`primeGap n = O((log p_n)^2)` along `Filter.atTop`. -/
theorem cramersConjecture_iff_isBigO :
    CramersConjecture ↔
      (fun n ↦ (primeGap n : ℝ)) =O[Filter.atTop]
        (fun n ↦ (Real.log (Nat.nth Nat.Prime n : ℝ)) ^ 2) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨C, _, hC⟩
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    exact hC n hn
  · intro hO
    obtain ⟨C₀, hbound⟩ := hO.bound
    rw [eventually_atTop] at hbound
    obtain ⟨N, hN⟩ := hbound
    let C₁ : ℝ := ∑ k ∈ Finset.range N,
      (primeGap k : ℝ) / (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ 2
    refine ⟨max 1 (max C₀ C₁), by positivity, fun n hn ↦ ?_⟩
    by_cases hNn : N ≤ n
    · have h1 := hN n hNn
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)] at h1
      have hC0 : C₀ ≤ max 1 (max C₀ C₁) := le_trans (le_max_left _ _) (le_max_right _ _)
      exact h1.trans (mul_le_mul_of_nonneg_right hC0 (sq_nonneg _))
    · have hlt : n < N := Nat.lt_of_not_le hNn
      have hsq_pos : 0 < (Real.log (Nat.nth Nat.Prime n : ℝ)) ^ 2 :=
        sq_pos_of_pos (log_nth_prime_pos n)
      have hterm :
          (primeGap n : ℝ) / (Real.log (Nat.nth Nat.Prime n : ℝ)) ^ 2 ≤ C₁ :=
        Finset.single_le_sum
          (f := fun k ↦ (primeGap k : ℝ) / (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ 2)
          (fun k _ ↦ div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
          (Finset.mem_range.mpr hlt)
      have hC1 :
          (primeGap n : ℝ) / (Real.log (Nat.nth Nat.Prime n : ℝ)) ^ 2 ≤ max 1 (max C₀ C₁) :=
        hterm.trans (le_trans (le_max_right _ _) (le_max_right _ _))
      exact (div_le_iff₀ hsq_pos).mp hC1

/-- Cramér's conditional RH prime-gap bound is equivalent to the asymptotic big-$O$ bound
`primeGap n = O(sqrt(p_n) log p_n)` along `Filter.atTop`. -/
theorem cramerRHPrimeGapBound_iff_isBigO :
    CramerRHPrimeGapBound ↔
      (fun n ↦ (primeGap n : ℝ)) =O[Filter.atTop]
        (fun n ↦ Real.sqrt (Nat.nth Nat.Prime n : ℝ) * Real.log (Nat.nth Nat.Prime n : ℝ)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨C, _, hC⟩
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnonneg :
        0 ≤ Real.sqrt (Nat.nth Nat.Prime n : ℝ) * Real.log (Nat.nth Nat.Prime n : ℝ) :=
      mul_nonneg (Real.sqrt_nonneg _) (log_nth_prime_pos n).le
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hnonneg, ← mul_assoc]
    exact hC n hn
  · intro hO
    obtain ⟨C₀, hbound⟩ := hO.bound
    rw [eventually_atTop] at hbound
    obtain ⟨N, hN⟩ := hbound
    let C₁ : ℝ := ∑ k ∈ Finset.range N,
      (primeGap k : ℝ) /
        (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ))
    refine ⟨max 1 (max C₀ C₁), by positivity, fun n hn ↦ ?_⟩
    have hprod_pos :
        0 < Real.sqrt (Nat.nth Nat.Prime n : ℝ) * Real.log (Nat.nth Nat.Prime n : ℝ) :=
      mul_pos (Real.sqrt_pos.mpr (by linarith [two_le_nth_prime_real n])) (log_nth_prime_pos n)
    by_cases hNn : N ≤ n
    · have h1 := hN n hNn
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hprod_pos.le,
        ← mul_assoc] at h1
      have hC0 : C₀ ≤ max 1 (max C₀ C₁) := le_trans (le_max_left _ _) (le_max_right _ _)
      calc
        (primeGap n : ℝ) ≤
            C₀ * Real.sqrt (Nat.nth Nat.Prime n : ℝ) * Real.log (Nat.nth Nat.Prime n : ℝ) := h1
        _ = C₀ * (Real.sqrt (Nat.nth Nat.Prime n : ℝ) * Real.log (Nat.nth Nat.Prime n : ℝ)) := by
            ring
        _ ≤ max 1 (max C₀ C₁) *
              (Real.sqrt (Nat.nth Nat.Prime n : ℝ) * Real.log (Nat.nth Nat.Prime n : ℝ)) :=
            mul_le_mul_of_nonneg_right hC0 hprod_pos.le
        _ = max 1 (max C₀ C₁) *
              Real.sqrt (Nat.nth Nat.Prime n : ℝ) * Real.log (Nat.nth Nat.Prime n : ℝ) := by
            ring
    · have hlt : n < N := Nat.lt_of_not_le hNn
      have hterm :
          (primeGap n : ℝ) /
            (Real.sqrt (Nat.nth Nat.Prime n : ℝ) * Real.log (Nat.nth Nat.Prime n : ℝ)) ≤ C₁ := by
        refine Finset.single_le_sum
          (f := fun k ↦
            (primeGap k : ℝ) /
              (Real.sqrt (Nat.nth Nat.Prime k : ℝ) * Real.log (Nat.nth Nat.Prime k : ℝ)))
          (fun k _ ↦ div_nonneg (Nat.cast_nonneg _) ?_)
          (Finset.mem_range.mpr hlt)
        exact mul_nonneg (Real.sqrt_nonneg _) (log_nth_prime_pos k).le
      have hC1 :
          (primeGap n : ℝ) /
            (Real.sqrt (Nat.nth Nat.Prime n : ℝ) * Real.log (Nat.nth Nat.Prime n : ℝ)) ≤
            max 1 (max C₀ C₁) :=
        hterm.trans (le_trans (le_max_right _ _) (le_max_right _ _))
      have hdiv := (div_le_iff₀ hprod_pos).mp hC1
      linarith [show max 1 (max C₀ C₁) *
          (Real.sqrt (Nat.nth Nat.Prime n : ℝ) * Real.log (Nat.nth Nat.Prime n : ℝ)) =
          max 1 (max C₀ C₁) * Real.sqrt (Nat.nth Nat.Prime n : ℝ) *
            Real.log (Nat.nth Nat.Prime n : ℝ) by ring]

/-- Any explicit Cramér `(log p_n)^2` bound with constant `C` yields the `sqrt(p_n) log p_n` bound
with constant `2 * C`, since `log x = 2 log(sqrt x) ≤ 2 sqrt x` for `x > 0`. -/
theorem HasPrimeGapLogSqBound.hasRHPrimeGapBound {C : ℝ} (h : HasPrimeGapLogSqBound C) :
    HasRHPrimeGapBound (2 * C) := by
  have h1 := h 1 le_rfl
  have hCpos : 0 < C := by
    have hgap : (0 : ℝ) < (primeGap 1 : ℝ) := by norm_num
    have hsq : 0 < (Real.log (Nat.nth Nat.Prime 1 : ℝ)) ^ 2 := sq_pos_of_pos (log_nth_prime_pos 1)
    nlinarith
  intro n hn
  set x : ℝ := (Nat.nth Nat.Prime n : ℝ)
  have hx : 0 < x := by linarith [two_le_nth_prime_real n]
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hlog_eq : Real.log x = 2 * Real.log (Real.sqrt x) := by
    calc
      Real.log x = Real.log ((Real.sqrt x) ^ 2) := by rw [Real.sq_sqrt hx.le]
      _ = 2 * Real.log (Real.sqrt x) := by rw [Real.log_pow]; norm_num
  have hlog_le : Real.log x ≤ 2 * Real.sqrt x := by
    linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
  have hlog_pos : 0 < Real.log x := log_nth_prime_pos n
  calc
    (primeGap n : ℝ) ≤ C * (Real.log x) ^ 2 := h n hn
    _ = C * (Real.log x * Real.log x) := by ring
    _ ≤ C * ((2 * Real.sqrt x) * Real.log x) := by
        gcongr
    _ = (2 * C) * Real.sqrt x * Real.log x := by ring

/-- Cramér's conjecture implies Cramér's conditional RH prime-gap bound. -/
theorem cramerRHPrimeGapBound_of_cramersConjecture :
    CramersConjecture → CramerRHPrimeGapBound := by
  rintro ⟨C, hC, h⟩
  exact ⟨2 * C, by linarith, h.hasRHPrimeGapBound⟩

/-- Boundary sharpness: `PaperLib.Nat.HasPrimeGapLogSqBound C` fails for every nonpositive
`C ≤ 0`. -/
theorem not_hasPrimeGapLogSqBound_of_nonpos {C : ℝ} (hC : C ≤ 0) :
    ¬ HasPrimeGapLogSqBound C := by
  intro h
  have h1 := h 1 le_rfl
  have hnonpos : C * (Real.log (Nat.nth Nat.Prime 1 : ℝ)) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hC (sq_nonneg _)
  have hgap : (primeGap 1 : ℝ) = 2 := by norm_num
  linarith

/-- Boundary sharpness at `C = 0`: `PaperLib.Nat.HasPrimeGapLogSqBound 0` is false. -/
theorem not_hasPrimeGapLogSqBound_zero : ¬ HasPrimeGapLogSqBound 0 :=
  not_hasPrimeGapLogSqBound_of_nonpos le_rfl

/-- Boundary sharpness: `PaperLib.Nat.HasRHPrimeGapBound C` fails for every nonpositive
`C ≤ 0`. -/
theorem not_hasRHPrimeGapBound_of_nonpos {C : ℝ} (hC : C ≤ 0) :
    ¬ HasRHPrimeGapBound C := by
  intro h
  have h1 := h 1 le_rfl
  have hprod :
      0 ≤ Real.sqrt (Nat.nth Nat.Prime 1 : ℝ) * Real.log (Nat.nth Nat.Prime 1 : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (log_nth_prime_pos 1).le
  have hnonpos :
      C * Real.sqrt (Nat.nth Nat.Prime 1 : ℝ) * Real.log (Nat.nth Nat.Prime 1 : ℝ) ≤ 0 := by
    rw [mul_assoc]
    exact mul_nonpos_of_nonpos_of_nonneg hC hprod
  have hgap : (primeGap 1 : ℝ) = 2 := by norm_num
  linarith

/-- Boundary sharpness at `C = 0`: `PaperLib.Nat.HasRHPrimeGapBound 0` is false. -/
theorem not_hasRHPrimeGapBound_zero : ¬ HasRHPrimeGapBound 0 :=
  not_hasRHPrimeGapBound_of_nonpos le_rfl

end PaperLib.Nat
