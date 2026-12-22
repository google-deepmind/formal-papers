module

public import PaperLib.NumberTheory.SmoothNumbers.Dickman
public import PaperLib.NumberTheory.SmoothNumbers.ShiftedPrimes
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import Mathlib.Tactic.NormNum.Prime

/-!
# Pomerance's Conjecture on Smooth Shifted Primes

This module formalizes Pomerance's 1980 asymptotic conjecture on the count of primes $p \le x$
whose predecessor $p - 1$ is $x^c$-smooth, together with basic equivalences, membership
characterizations, cardinality upper bounds, and a concrete benchmark evaluation, all under
standard Lean axioms:

* `Nat.PomeranceShiftedPrimeSmoothConjecture`: for every $c \in (0, 1)$, the number of primes
  $p \le x$ with $P^+(p - 1) \le x^c$ is asymptotic to $\rho(1 / c) \pi(x)$ as $x \to \infty$,
  where $\rho$ is the Dickman function (`dickmanRho`) and $\pi$ is the prime-counting function
  (`Nat.primeCounting`);
* `Nat.pomeranceShiftedPrimeSmoothConjecture_iff_tendsto_div`: equivalence with the ratio limit
  $|\mathcal{P}_1(x, x^c)| / \pi(\lfloor x \rfloor) \to \rho(1 / c)$ as $x \to \infty$;
* `Nat.mem_smoothShiftedPrimesUpTo_one_rpow_iff`: greatest-prime-factor membership
  characterization for the $x^c$-smooth shifted prime set $\mathcal{P}_1(x, x^c)$ when $c > 0$;
* `Nat.card_smoothShiftedPrimesUpTo_le_primeCounting`: trivial cardinality upper bound
  $|\mathcal{P}_a(X, z)| \le \pi(\lfloor X \rfloor)$;
* `Nat.card_smoothShiftedPrimesUpTo_one_five_rpow_half`: exact evaluation
  $|\mathcal{P}_1(5, 5^{1/2})| = 3$.

## References

* Carl Pomerance, *Popular values of Euler's function*, Mathematika **27** (1980), 84–89.
* Yuchen Ding, *On a conjecture on shifted primes with large prime factors*, arXiv:2208.11316
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Nat

open Filter Finset
open scoped Asymptotics

/-- Pomerance's 1980 conjecture on smooth shifted primes: for every $c \in (0, 1)$, the number
of primes $p \le x$ such that $p - 1$ is $x^c$-smooth is asymptotic to $\rho(1 / c) \pi(x)$
as $x \to \infty$, where $\rho$ is the Dickman function. -/
def PomeranceShiftedPrimeSmoothConjecture : Prop :=
  ∀ c ∈ Set.Ioo (0 : ℝ) 1,
    (fun x : ℝ ↦ ((Nat.smoothShiftedPrimesUpTo 1 x (x ^ c)).card : ℝ)) ~[Filter.atTop]
      (fun x : ℝ ↦ dickmanRho (1 / c) * (Nat.primeCounting ⌊x⌋₊ : ℝ))

/-- Explicit definition of `Nat.PomeranceShiftedPrimeSmoothConjecture`. -/
theorem pomeranceShiftedPrimeSmoothConjecture_def :
    PomeranceShiftedPrimeSmoothConjecture =
      (∀ c ∈ Set.Ioo (0 : ℝ) 1,
        (fun x : ℝ ↦ ((Nat.smoothShiftedPrimesUpTo 1 x (x ^ c)).card : ℝ)) ~[Filter.atTop]
          (fun x : ℝ ↦ dickmanRho (1 / c) * (Nat.primeCounting ⌊x⌋₊ : ℝ))) := by
  unfold PomeranceShiftedPrimeSmoothConjecture
  rfl

/-- Equivalence characterization of `Nat.PomeranceShiftedPrimeSmoothConjecture`. -/
@[simp, grind =]
theorem pomeranceShiftedPrimeSmoothConjecture_iff :
    PomeranceShiftedPrimeSmoothConjecture ↔
      ∀ c ∈ Set.Ioo (0 : ℝ) 1,
        (fun x : ℝ ↦ ((Nat.smoothShiftedPrimesUpTo 1 x (x ^ c)).card : ℝ)) ~[Filter.atTop]
          (fun x : ℝ ↦ dickmanRho (1 / c) * (Nat.primeCounting ⌊x⌋₊ : ℝ)) := by
  rw [pomeranceShiftedPrimeSmoothConjecture_def]

/-- Ratio-limit formulation of Pomerance's conjecture on smooth shifted primes: for every
$c \in (0, 1)$, the density $|\mathcal{P}_1(x, x^c)| / \pi(\lfloor x \rfloor)$ converges to
$\rho(1 / c)$ as $x \to \infty$. -/
theorem pomeranceShiftedPrimeSmoothConjecture_iff_tendsto_div :
    PomeranceShiftedPrimeSmoothConjecture ↔
      ∀ c ∈ Set.Ioo (0 : ℝ) 1,
        Tendsto
          (fun x : ℝ ↦
            ((Nat.smoothShiftedPrimesUpTo 1 x (x ^ c)).card : ℝ) /
              (Nat.primeCounting ⌊x⌋₊ : ℝ))
          Filter.atTop (nhds (dickmanRho (1 / c))) := by
  rw [pomeranceShiftedPrimeSmoothConjecture_def]
  refine forall₂_congr fun c _ ↦ ?_
  have hρ_pos : 0 < dickmanRho (1 / c) := dickmanRho_pos (1 / c)
  have hρ_ne : dickmanRho (1 / c) ≠ 0 := hρ_pos.ne'
  have hden : ∀ᶠ x : ℝ in Filter.atTop,
      dickmanRho (1 / c) * (Nat.primeCounting ⌊x⌋₊ : ℝ) ≠ 0 := by
    refine Filter.eventually_atTop.mpr ⟨2, fun x hx ↦ ?_⟩
    have hfl : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    have hpi : Nat.primeCounting ⌊x⌋₊ ≠ 0 := by
      rw [ne_eq, Nat.primeCounting_eq_zero_iff]
      omega
    exact mul_ne_zero hρ_ne (Nat.cast_ne_zero.mpr hpi)
  rw [Asymptotics.isEquivalent_iff_tendsto_one hden]
  constructor
  · intro h
    have hmul := h.const_mul (dickmanRho (1 / c))
    rw [mul_one] at hmul
    refine hmul.congr fun x ↦ ?_
    change dickmanRho (1 / c) *
        (((Nat.smoothShiftedPrimesUpTo 1 x (x ^ c)).card : ℝ) /
          (dickmanRho (1 / c) * (Nat.primeCounting ⌊x⌋₊ : ℝ))) =
      ((Nat.smoothShiftedPrimesUpTo 1 x (x ^ c)).card : ℝ) / (Nat.primeCounting ⌊x⌋₊ : ℝ)
    rw [← mul_div_assoc, mul_div_mul_left _ _ hρ_ne]
  · intro h
    have hdiv := h.div_const (dickmanRho (1 / c))
    rw [div_self hρ_ne] at hdiv
    refine hdiv.congr fun x ↦ ?_
    change (((Nat.smoothShiftedPrimesUpTo 1 x (x ^ c)).card : ℝ) /
        (Nat.primeCounting ⌊x⌋₊ : ℝ)) / dickmanRho (1 / c) =
      ((Nat.smoothShiftedPrimesUpTo 1 x (x ^ c)).card : ℝ) /
        (dickmanRho (1 / c) * (Nat.primeCounting ⌊x⌋₊ : ℝ))
    rw [div_div, mul_comm]

/-- Greatest-prime-factor membership characterization for $\mathcal{P}_1(x, x^c)$ when $c > 0$:
any prime $p \le x$ forces $x \ge 2$, hence $x^c \ge 1$, so the condition on prime factors of
$p - 1$ is equivalent to $P^+(p - 1) \le x^c$ without a separate hypothesis on $x$. -/
theorem mem_smoothShiftedPrimesUpTo_one_rpow_iff {c x : ℝ} (hc0 : 0 < c) {p : ℕ} :
    p ∈ Nat.smoothShiftedPrimesUpTo 1 x (x ^ c) ↔
      p.Prime ∧ (p : ℝ) ≤ x ∧ ((p - 1).maxPrimeFac : ℝ) ≤ x ^ c := by
  constructor
  · intro hp
    have h1 := Nat.mem_smoothShiftedPrimesUpTo_one.mp hp
    have hx : (1 : ℝ) ≤ x := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h1.1.two_le
      linarith [h1.2.1]
    have hxc : (1 : ℝ) ≤ x ^ c := Real.one_le_rpow hx hc0.le
    exact (Nat.mem_smoothShiftedPrimesUpTo_one_iff_maxPrimeFac hxc).mp hp
  · rintro ⟨hp, hp_le, hmax⟩
    have hx : (1 : ℝ) ≤ x := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      linarith
    have hxc : (1 : ℝ) ≤ x ^ c := Real.one_le_rpow hx hc0.le
    exact (Nat.mem_smoothShiftedPrimesUpTo_one_iff_maxPrimeFac hxc).mpr ⟨hp, hp_le, hmax⟩

/-- Trivial cardinality upper bound: every $z$-smooth $a$-shifted prime up to $X$ is a prime
up to $\lfloor X \rfloor$. -/
theorem card_smoothShiftedPrimesUpTo_le_primeCounting (a : ℤ) (X z : ℝ) :
    (Nat.smoothShiftedPrimesUpTo a X z).card ≤ Nat.primeCounting ⌊X⌋₊ := by
  rw [Nat.smoothShiftedPrimesUpTo_def, ← Nat.primesLE_card_eq_primeCounting]
  exact Finset.card_filter_le _ _

/-- Concrete benchmark evaluation: for $x = 5$ and $c = 1 / 2$, all three primes $2, 3, 5 \le 5$
satisfy $P^+(p - 1) \le 2 \le \sqrt{5}$, so $|\mathcal{P}_1(5, 5^{1/2})| = 3$. -/
theorem card_smoothShiftedPrimesUpTo_one_five_rpow_half :
    (Nat.smoothShiftedPrimesUpTo 1 5 ((5 : ℝ) ^ (1 / 2 : ℝ))).card = 3 := by
  have hsqrt : (2 : ℝ) ≤ (5 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have hset : Nat.smoothShiftedPrimesUpTo 1 5 ((5 : ℝ) ^ (1 / 2 : ℝ)) = {2, 3, 5} := by
    ext p
    rw [mem_smoothShiftedPrimesUpTo_one_rpow_iff (by positivity : (0 : ℝ) < 1 / 2)]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hp5, -⟩
      have hle : p ≤ 5 := by exact_mod_cast hp5
      have hne0 : p ≠ 0 := hp.ne_zero
      have hne1 : p ≠ 1 := hp.ne_one
      have hne4 : p ≠ 4 := fun h ↦ by
        rw [h] at hp
        exact absurd hp (by decide)
      omega
    · rintro (rfl | rfl | rfl)
      · refine ⟨by decide, by norm_num, ?_⟩
        have h1 : (2 - 1 : ℕ).maxPrimeFac = 1 := by
          simp
        rw [h1]
        linarith
      · refine ⟨by decide, by norm_num, ?_⟩
        have h2 : (3 - 1 : ℕ).maxPrimeFac = 2 := by
          simp [Nat.Prime.maxPrimeFac_eq_self Nat.prime_two]
        rw [h2]
        exact_mod_cast hsqrt
      · refine ⟨by decide, by norm_num, ?_⟩
        have h4 : (5 - 1 : ℕ).maxPrimeFac = 2 := by
          have hpow : (5 - 1 : ℕ) = 2 ^ 2 := rfl
          rw [hpow, Nat.maxPrimeFac_pow (by decide : 2 ≠ 0)]
          exact Nat.Prime.maxPrimeFac_eq_self Nat.prime_two
        rw [h4]
        exact_mod_cast hsqrt
  rw [hset]
  decide

end Nat
