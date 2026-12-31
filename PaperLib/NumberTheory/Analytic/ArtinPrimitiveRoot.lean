module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Artin's Primitive Root Conjecture: Positive Density for Natural Bases

This module defines the prime counting function for primes modulo which a given natural number is a
primitive root, together with the positive-density `Prop` predicates
`Nat.ArtinPrimitiveRootConjectureAt` and `Nat.ArtinPrimitiveRootConjecture`.

Emil Artin's 1927 conjecture concerns integer bases other than $0$, $\pm 1$, and perfect squares.
Hooley (*On Artin's conjecture*, J. Reine Angew. Math. 225 (1967), 209–220, §1 and §7)
reports Artin's infinitude and density predictions and proves the conditional result for such
integer bases, with an explicit positive density and error term, under the relevant
Dedekind-zeta Riemann hypotheses.

The predicates here restrict the base to natural numbers and assert existence of a positive
limiting constant. Neither the explicit density and error term nor Hooley's conditional
theorem is formalized by these definitions.

## Main declarations

- `Nat.primitiveRootPrimeCount`: count of primes $p \le \lfloor x \rfloor$ not dividing $q$ for
  which $q \bmod p$ has multiplicative order $p - 1$.
- `Nat.ArtinPrimitiveRootConjectureAt`: open-conjecture predicate asserting that
  `primitiveRootPrimeCount q x / (x / log x)` converges to a strictly positive constant $c > 0$
  as $x \to \infty$.
- `Nat.ArtinPrimitiveRootConjecture`: the existential positive-density assertion over all
  non-square natural numbers $q \ge 2$.
- `Nat.primitiveRootPrimeCount_sq_le_one`, `Nat.not_artinPrimitiveRootConjectureAt_zero`,
  `Nat.not_artinPrimitiveRootConjectureAt_one`, `Nat.not_artinPrimitiveRootConjectureAt_sq`:
  unconditional sharpness results showing that the conjecture fails for $q = 0$, $q = 1$, and
  every perfect square $q = m^2$.
- `Nat.ArtinPrimitiveRootConjecture.at_prime`: specialization of `ArtinPrimitiveRootConjecture`
  to any prime base $p$.

## References

* Christopher Hooley, *On Artin's conjecture*, J. Reine Angew. Math. 225 (1967), 209–220,
  §1 and §7, `doi:10.1515/crll.1967.225.209`.
* Karin Halupczok, Marvin Ohst, *Density properties of fractions with Euler's totient function*,
  arXiv:2411.11065 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology

namespace Nat

/-! ### Prime Counting Function for Primitive Roots -/

section PrimitiveRootCount

/-- Number of primes `p ≤ ⌊x⌋₊` not dividing `q` for which `q` is a primitive root modulo `p`,
i.e., `orderOf (q : ZMod p) = p - 1`. -/
noncomputable def primitiveRootPrimeCount (q : ℕ) (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter
    (fun p ↦ p.Prime ∧ ¬ p ∣ q ∧ orderOf (q : ZMod p) = p - 1)).card

/-- Unfolding identity for `Nat.primitiveRootPrimeCount`. -/
theorem primitiveRootPrimeCount_def (q : ℕ) (x : ℝ) :
    primitiveRootPrimeCount q x =
      ((Finset.Icc 1 ⌊x⌋₊).filter
        (fun p ↦ p.Prime ∧ ¬ p ∣ q ∧ orderOf (q : ZMod p) = p - 1)).card :=
  rfl

/-- For `x < 2`, no prime lies in `[1, ⌊x⌋₊]`, so `primitiveRootPrimeCount q x = 0`. -/
theorem primitiveRootPrimeCount_of_lt_two (q : ℕ) {x : ℝ} (hx : x < 2) :
    primitiveRootPrimeCount q x = 0 := by
  rw [primitiveRootPrimeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  have hle : p ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hp).2
  have hfl : ⌊x⌋₊ < 2 := Nat.floor_lt' (by norm_num) |>.mpr hx
  intro ⟨hprime, _, _⟩
  have := hprime.two_le
  omega

/-- `primitiveRootPrimeCount q` is monotone in the cutoff `x`. -/
theorem primitiveRootPrimeCount_mono (q : ℕ) : Monotone (primitiveRootPrimeCount q) := by
  intro x y hxy
  rw [primitiveRootPrimeCount_def, primitiveRootPrimeCount_def]
  refine Finset.card_le_card fun p hp ↦ ?_
  have h1 := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp h1.1).1, le_trans (Finset.mem_Icc.mp h1.1).2 (Nat.floor_mono hxy)⟩, h1.2⟩

/-- Every prime divides `0`, so `primitiveRootPrimeCount 0 x = 0`. -/
@[simp]
theorem primitiveRootPrimeCount_zero_left (x : ℝ) : primitiveRootPrimeCount 0 x = 0 := by
  rw [primitiveRootPrimeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ ⟨_, hndvd, _⟩
  exact hndvd (dvd_zero p)

/-- For any perfect square `m ^ 2`, at most one prime (namely `p = 2` when `m` is odd) can have
`m ^ 2` as a primitive root modulo `p`, because for every odd prime `p ∤ m` Fermat's little theorem
implies `((m ^ 2 : ℕ) : ZMod p) ^ ((p - 1) / 2) = 1`, giving `orderOf ≤ (p - 1) / 2 < p - 1`. -/
theorem primitiveRootPrimeCount_sq_le_one (m : ℕ) (x : ℝ) :
    primitiveRootPrimeCount (m ^ 2) x ≤ 1 := by
  rw [primitiveRootPrimeCount_def]
  have hsub :
      (Finset.Icc 1 ⌊x⌋₊).filter
        (fun p ↦ p.Prime ∧ ¬ p ∣ m ^ 2 ∧ orderOf ((m ^ 2 : ℕ) : ZMod p) = p - 1) ⊆ {2} := by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hprime, hndvd, hord⟩
    rw [Finset.mem_singleton]
    by_contra hp2
    have hp_ge3 : 3 ≤ p := by
      have := hprime.two_le
      omega
    have hp_odd : Odd p := hprime.odd_of_ne_two hp2
    have hndvd_m : ¬ p ∣ m := fun hm ↦ hndvd (dvd_pow hm (by norm_num))
    have : Fact p.Prime := ⟨hprime⟩
    have hm_ne : (m : ZMod p) ≠ 0 := by
      intro h0
      exact hndvd_m ((ZMod.natCast_eq_zero_iff m p).mp h0)
    have hfermat : (m : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hm_ne
    have heven : 2 ∣ p - 1 := by
      rcases hp_odd with ⟨k, rfl⟩
      exact ⟨k, by omega⟩
    have hpow : ((m ^ 2 : ℕ) : ZMod p) ^ ((p - 1) / 2) = 1 := by
      rw [Nat.cast_pow, ← pow_mul, Nat.mul_div_cancel' heven]
      exact hfermat
    have hpos : 0 < (p - 1) / 2 := by omega
    have hdvd : orderOf ((m ^ 2 : ℕ) : ZMod p) ∣ (p - 1) / 2 :=
      orderOf_dvd_of_pow_eq_one hpow
    have hle : orderOf ((m ^ 2 : ℕ) : ZMod p) ≤ (p - 1) / 2 := Nat.le_of_dvd hpos hdvd
    omega
  exact (Finset.card_le_card hsub).trans (by simp)

end PrimitiveRootCount

/-! ### Positive-Density Predicates and Sharpness -/

section ArtinConjecture

/-- **Artin's positive-density assertion at a natural base `q : ℕ`**: there exists a strictly
positive asymptotic density `c > 0` such that the number of primes `p ≤ x` modulo which `q` is a
primitive root satisfies `primitiveRootPrimeCount q x ~ c * (x / log x)` as `x → ∞`.

For admissible natural bases this is an existential-density version of Artin's conjecture.
Hooley (*On Artin's conjecture*, §7) gives the stronger conditional asymptotic for admissible
integer bases, including an explicit density and error term, not specified by this predicate. -/
def ArtinPrimitiveRootConjectureAt (q : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    Tendsto (fun x : ℝ ↦ (primitiveRootPrimeCount q x : ℝ) / (x / Real.log x)) atTop (𝓝 c)

/-- Unfolding identity for `Nat.ArtinPrimitiveRootConjectureAt`. -/
theorem artinPrimitiveRootConjectureAt_def (q : ℕ) :
    ArtinPrimitiveRootConjectureAt q =
      (∃ c : ℝ, 0 < c ∧
        Tendsto (fun x : ℝ ↦ (primitiveRootPrimeCount q x : ℝ) / (x / Real.log x))
          atTop (𝓝 c)) :=
  rfl

/-- Characterization of `Nat.ArtinPrimitiveRootConjectureAt`. -/
@[simp]
theorem artinPrimitiveRootConjectureAt_iff (q : ℕ) :
    ArtinPrimitiveRootConjectureAt q ↔
      ∃ c : ℝ, 0 < c ∧
        Tendsto (fun x : ℝ ↦ (primitiveRootPrimeCount q x : ℝ) / (x / Real.log x))
          atTop (𝓝 c) :=
  Iff.rfl

/-- **Artin's positive-density assertion for natural-number bases**: every natural number `q ≥ 2`
that is not a perfect square satisfies `ArtinPrimitiveRootConjectureAt q`.

Literature: E. Artin (1927); C. Hooley, *On Artin's conjecture*, J. Reine Angew. Math. 225 (1967),
209–220, §7. This formulation does not include Hooley's Riemann hypotheses or his explicit
constant and error term. -/
def ArtinPrimitiveRootConjecture : Prop :=
  ∀ q : ℕ, 2 ≤ q → ¬ IsSquare q → ArtinPrimitiveRootConjectureAt q

/-- Unfolding identity for `Nat.ArtinPrimitiveRootConjecture`. -/
theorem artinPrimitiveRootConjecture_def :
    ArtinPrimitiveRootConjecture =
      (∀ q : ℕ, 2 ≤ q → ¬ IsSquare q → ArtinPrimitiveRootConjectureAt q) :=
  rfl

/-- Characterization of `Nat.ArtinPrimitiveRootConjecture`. -/
@[simp]
theorem artinPrimitiveRootConjecture_iff :
    ArtinPrimitiveRootConjecture ↔
      ∀ q : ℕ, 2 ≤ q → ¬ IsSquare q → ArtinPrimitiveRootConjectureAt q :=
  Iff.rfl

/-- Artin's primitive root conjecture fails for every perfect square `m ^ 2`. -/
theorem not_artinPrimitiveRootConjectureAt_sq (m : ℕ) :
    ¬ ArtinPrimitiveRootConjectureAt (m ^ 2) := by
  rintro ⟨c, hc_pos, htend⟩
  have hzero :
      Tendsto (fun x : ℝ ↦ (primitiveRootPrimeCount (m ^ 2) x : ℝ) / (x / Real.log x))
        atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    refine squeeze_zero' ?_ ?_ hlog_div
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      have hx_pos : (0 : ℝ) < x := by linarith
      have hlog : 0 < Real.log x := Real.log_pos (by linarith)
      exact div_nonneg (Nat.cast_nonneg _) (div_nonneg hx_pos.le hlog.le)
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      have hx_pos : (0 : ℝ) < x := by linarith
      have hlog : 0 < Real.log x := Real.log_pos (by linarith)
      have hcnt : (primitiveRootPrimeCount (m ^ 2) x : ℝ) ≤ 1 := by
        exact_mod_cast primitiveRootPrimeCount_sq_le_one m x
      have hdiv_pos : 0 < x / Real.log x := _root_.div_pos hx_pos hlog
      calc
        (primitiveRootPrimeCount (m ^ 2) x : ℝ) / (x / Real.log x)
            ≤ 1 / (x / Real.log x) := div_le_div_of_nonneg_right hcnt hdiv_pos.le
        _ = Real.log x / x := one_div_div x (Real.log x)
  have hc0 : c = 0 := tendsto_nhds_unique htend hzero
  linarith

/-- Artin's primitive root conjecture fails at `q = 0`. -/
theorem not_artinPrimitiveRootConjectureAt_zero : ¬ ArtinPrimitiveRootConjectureAt 0 := by
  have h := not_artinPrimitiveRootConjectureAt_sq 0
  rwa [zero_pow two_ne_zero] at h

/-- Artin's primitive root conjecture fails at `q = 1`. -/
theorem not_artinPrimitiveRootConjectureAt_one : ¬ ArtinPrimitiveRootConjectureAt 1 := by
  have h := not_artinPrimitiveRootConjectureAt_sq 1
  rwa [one_pow] at h

/-- Under `ArtinPrimitiveRootConjecture`, every prime `p` satisfies
`ArtinPrimitiveRootConjectureAt p`. -/
theorem ArtinPrimitiveRootConjecture.at_prime {p : ℕ} (hArtin : ArtinPrimitiveRootConjecture)
    (hp : p.Prime) : ArtinPrimitiveRootConjectureAt p := by
  refine hArtin p hp.two_le ?_
  rintro ⟨m, hm⟩
  have h1 : m ∣ p := ⟨m, hm⟩
  rcases hp.eq_one_or_self_of_dvd m h1 with rfl | rfl
  · norm_num at hm; exact hp.ne_one hm
  · have := hp.two_le
    nlinarith

end ArtinConjecture

end Nat
