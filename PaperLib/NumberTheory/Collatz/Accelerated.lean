module

public import PaperLib.NumberTheory.Collatz.StoppingTime
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# The Accelerated Syracuse Map and $2$-adic Exponent Codes

This module extends the Collatz infrastructure with the accelerated (Syracuse) Collatz map
`Nat.collatzSyracuseStep`, exponent codes along Syracuse trajectories, affine orbit identities,
and the $2$-adic realization of exponent sequences in $\mathbb{Z}_2$:

1. **Accelerated (Syracuse) Collatz map** `Nat.collatzSyracuseStep`
   ($S(n) = (3n + 1) / 2^{\nu_2(3n + 1)}$, formalized via `Nat.divMaxPow` and
   `multiplicity 2`): oddness, positivity, $2$-adic valuation lower bounds on odd inputs, the
   real growth bound $S(n) + 1 \le \frac{3}{2}(n + 1)$, and orbit/conjecture equivalences with
   `PaperLib.Nat.collatzStep`, `Nat.collatzClassicStep`, `Nat.CollatzTerminates`, and
   `PaperLib.Nat.CollatzConjecture`.
2. **Exponent codes, cumulative sums, and affine orbit identities**:
   `Nat.collatzExponentCode`, `Nat.collatzExponentSum`, and `Nat.collatzAffineOffset`, together
   with monotonicity, $3 \nmid C_k(a)$ for $k \ge 1$, the exact affine orbit formula
   $2^{S_k(n)} S^k(n) = 3^k n + C_k(a(n))$, and iterated real upper bounds.
3. **$2$-adic start realization in $\mathbb{Z}_2$**:
   `Nat.collatzStartPadic` ($-\sum_{j=0}^{\infty} 3^{-(j+1)} 2^{S_j(a)} \in \mathbb{Z}_2$),
   ultrametric summability whenever $S_k(a) \to \infty$, exact truncations modulo $2^{S_k(a)}$,
   recovery of every $n \in \mathbb{N}$ from its exponent code `Nat.collatzExponentCode n`, and
   concrete witnesses at $n = 5$ and the constant sequence $a \equiv 1$.

Every declaration in this module uses only standard Lean axioms (zero `sorry`, zero custom
axioms, zero `megatheorem`).

## Main declarations

- `Nat.collatzSyracuseStep`, `Nat.collatzSyracuseStep_def`, `Nat.collatzSyracuseStep_zero`,
  `Nat.collatzSyracuseStep_one`, `Nat.collatzSyracuseStep_five`,
  `Nat.two_pow_mul_collatzSyracuseStep`, `Nat.odd_collatzSyracuseStep`,
  `Nat.collatzSyracuseStep_pos`, `Nat.collatzSyracuseStep_iterate_one`,
  `Nat.odd_iterate_collatzSyracuseStep`, `Nat.iterate_collatzSyracuseStep_pos`,
  `Nat.one_le_multiplicity_two_three_mul_add_one`, `Nat.two_mul_collatzSyracuseStep_le`,
  `Nat.collatzSyracuseStep_le`, `Nat.collatzSyracuseStep_add_one_le_real`,
  `Nat.iterate_collatzStep_two_pow_mul`, `Nat.iterate_collatzClassicStep_two_pow_mul`,
  `Nat.iterate_collatzStep_multiplicity_eq_syracuse`,
  `Nat.iterate_collatzClassicStep_multiplicity_add_one_eq_syracuse`,
  `Nat.collatzTerminates_iff_exists_iterate_collatzSyracuseStep_eq_one`,
  `Nat.collatzConjecture_iff_syracuse`.
- `Nat.collatzExponentCode`, `Nat.collatzExponentCode_def`, `Nat.collatzExponentCode_zero`,
  `Nat.collatzExponentCode_succ`, `Nat.one_le_collatzExponentCode`,
  `Nat.one_le_collatzExponentCode_of_pos`.
- `Nat.collatzExponentSum`, `Nat.collatzExponentSum_def`, `Nat.collatzExponentSum_zero`,
  `Nat.collatzExponentSum_succ`, `Nat.collatzExponentSum_mono`, `Nat.le_collatzExponentSum`,
  `Nat.collatzExponentSum_congr`, `Nat.sub_one_le_collatzExponentSum_collatzExponentCode`,
  `Nat.tendsto_collatzExponentSum_collatzExponentCode`.
- `Nat.collatzAffineOffset`, `Nat.collatzAffineOffset_def`, `Nat.collatzAffineOffset_zero`,
  `Nat.collatzAffineOffset_succ`, `Nat.not_three_dvd_collatzAffineOffset`,
  `Nat.collatzAffineOffset_congr`, `Nat.two_pow_mul_iterate_collatzSyracuseStep_eq`,
  `Nat.iterate_collatzSyracuseStep_add_one_le_real`,
  `Nat.iterate_collatzSyracuseStep_add_one_le_real_of_one_le`.
- `Nat.collatzStartPadic`, `Nat.collatzStartPadic_def`,
  `Nat.summable_collatzStartPadic_of_tendsto`, `Nat.summable_collatzStartPadic_of_one_le`,
  `Nat.toZModPow_collatzStartPadic_mul`, `Nat.toZModPow_collatzStartPadic_eq`,
  `Nat.collatzStartPadic_collatzExponentCode`, `Nat.collatzExponentCode_five`,
  `Nat.collatzStartPadic_const_one`.

## References

* Oliver Kramer, *Adaptive Search in Collatz Exponent-Code Space via 2-adic and 3-adic
  Constraints*, arXiv:2607.10041 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

open PaperLib.Nat

/-! ### 1. The Accelerated (Syracuse) Collatz Map -/

/-- The accelerated (Syracuse) Collatz map $S : \mathbb{N} \to \mathbb{N}$ sending $n$ to the
odd part of $3n + 1$, namely $(3n + 1) / 2^{\nu_2(3n + 1)}$. -/
def collatzSyracuseStep (n : ℕ) : ℕ :=
  (3 * n + 1).divMaxPow 2

/-- Definitional unfolding of `Nat.collatzSyracuseStep`. -/
lemma collatzSyracuseStep_def (n : ℕ) :
    collatzSyracuseStep n = (3 * n + 1).divMaxPow 2 :=
  rfl

/-- Evaluation of `Nat.collatzSyracuseStep` at `0`: $S(0) = 1$. -/
@[simp, grind =]
theorem collatzSyracuseStep_zero : collatzSyracuseStep 0 = 1 := by
  rw [collatzSyracuseStep_def]
  simp

/-- Evaluation of `Nat.collatzSyracuseStep` at `1`: $S(1) = 1$. -/
@[simp, grind =]
theorem collatzSyracuseStep_one : collatzSyracuseStep 1 = 1 := by
  rw [collatzSyracuseStep_def]
  rw [show 3 * 1 + 1 = 2 ^ 2 by rfl, divMaxPow_base_pow two_ne_zero 2]

/-- Evaluation of `Nat.collatzSyracuseStep` at `5`: $S(5) = 1$. -/
theorem collatzSyracuseStep_five : collatzSyracuseStep 5 = 1 := by
  rw [collatzSyracuseStep_def]
  rw [show 3 * 5 + 1 = 2 ^ 4 by rfl, divMaxPow_base_pow two_ne_zero 4]

/-- Factorization of $3n + 1$ into its $2$-power part and its Syracuse image:
$2^{\nu_2(3n + 1)} S(n) = 3n + 1$. -/
theorem two_pow_mul_collatzSyracuseStep (n : ℕ) :
    2 ^ multiplicity 2 (3 * n + 1) * collatzSyracuseStep n = 3 * n + 1 :=
  pow_multiplicity_mul_divMaxPow 2 (3 * n + 1)

/-- The image of any natural number under `Nat.collatzSyracuseStep` is odd. -/
theorem odd_collatzSyracuseStep (n : ℕ) : Odd (collatzSyracuseStep n) :=
  not_even_iff_odd.mp fun hev ↦
    not_dvd_divMaxPow (by omega : 1 < 2) (succ_ne_zero (3 * n)) (even_iff_two_dvd.mp hev)

/-- `Nat.collatzSyracuseStep` always returns a positive integer. -/
theorem collatzSyracuseStep_pos (n : ℕ) : 0 < collatzSyracuseStep n := by
  obtain ⟨m, hm⟩ := odd_collatzSyracuseStep n
  omega

/-- Iterates of `Nat.collatzSyracuseStep` starting at `1` stay fixed at `1`. -/
@[simp, grind =]
theorem collatzSyracuseStep_iterate_one (k : ℕ) : collatzSyracuseStep^[k] 1 = 1 :=
  Function.iterate_fixed collatzSyracuseStep_one k

/-- Every iterate of `Nat.collatzSyracuseStep` from an odd starting value is odd. -/
theorem odd_iterate_collatzSyracuseStep {n : ℕ} (hn : Odd n) (k : ℕ) :
    Odd (collatzSyracuseStep^[k] n) := by
  cases k with
  | zero => simpa using hn
  | succ k =>
    rw [Function.iterate_succ_apply']
    exact odd_collatzSyracuseStep _

/-- Every iterate of `Nat.collatzSyracuseStep` from a positive starting value is positive. -/
theorem iterate_collatzSyracuseStep_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < collatzSyracuseStep^[k] n := by
  cases k with
  | zero => simpa using hn
  | succ k =>
    rw [Function.iterate_succ_apply']
    exact collatzSyracuseStep_pos _

/-- For every odd integer $n$, $2 \mid 3n + 1$, so $\nu_2(3n + 1) \ge 1$. -/
theorem one_le_multiplicity_two_three_mul_add_one {n : ℕ} (hn : Odd n) :
    1 ≤ multiplicity 2 (3 * n + 1) := by
  refine (pow_dvd_iff_le_multiplicity (by omega : 2 ≠ 1) (succ_ne_zero (3 * n))).mp ?_
  rw [pow_one]
  obtain ⟨m, rfl⟩ := hn
  exact ⟨3 * m + 2, by omega⟩

/-- One-step inequality on odd inputs: $2\,S(n) \le 3n + 1$. -/
theorem two_mul_collatzSyracuseStep_le {n : ℕ} (hn : Odd n) :
    2 * collatzSyracuseStep n ≤ 3 * n + 1 := by
  have h1 := one_le_multiplicity_two_three_mul_add_one hn
  calc
    2 * collatzSyracuseStep n = 2 ^ 1 * collatzSyracuseStep n := by rw [pow_one]
    _ ≤ 2 ^ multiplicity 2 (3 * n + 1) * collatzSyracuseStep n :=
      Nat.mul_le_mul_right _ (pow_le_pow_right₀ (by omega : 1 ≤ 2) h1)
    _ = 3 * n + 1 := two_pow_mul_collatzSyracuseStep n

/-- General upper bound $S(n) \le 3n + 1$ valid for all $n \in \mathbb{N}$. -/
theorem collatzSyracuseStep_le (n : ℕ) : collatzSyracuseStep n ≤ 3 * n + 1 := by
  calc
    collatzSyracuseStep n = 1 * collatzSyracuseStep n := (one_mul _).symm
    _ ≤ 2 ^ multiplicity 2 (3 * n + 1) * collatzSyracuseStep n :=
      Nat.mul_le_mul_right _ (one_le_pow₀ (by omega : 1 ≤ 2))
    _ = 3 * n + 1 := two_pow_mul_collatzSyracuseStep n

/-- Real one-step growth bound on odd integers: $S(n) + 1 \le \frac{3}{2}(n + 1)$. -/
theorem collatzSyracuseStep_add_one_le_real {n : ℕ} (hn : Odd n) :
    (collatzSyracuseStep n : ℝ) + 1 ≤ (3 / 2 : ℝ) * ((n : ℝ) + 1) := by
  have hnat : 2 * (collatzSyracuseStep n + 1) ≤ 3 * (n + 1) := by
    have h := two_mul_collatzSyracuseStep_le hn
    omega
  have hreal : (2 : ℝ) * ((collatzSyracuseStep n : ℝ) + 1) ≤ 3 * ((n : ℝ) + 1) := by
    exact_mod_cast hnat
  linarith

/-- Halving $k$ times under `PaperLib.Nat.collatzStep`: $T^k(2^k m) = m$. -/
theorem iterate_collatzStep_two_pow_mul (k m : ℕ) :
    collatzStep^[k] (2 ^ k * m) = m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, Function.iterate_succ_apply, collatzStep_two_mul, ih]

/-- Halving $k$ times under `Nat.collatzClassicStep`: $C^k(2^k m) = m$. -/
theorem iterate_collatzClassicStep_two_pow_mul (k m : ℕ) :
    collatzClassicStep^[k] (2 ^ k * m) = m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, Function.iterate_succ_apply, collatzClassicStep_two_mul, ih]

/-- For odd $n$, iterating the shortcut map $T$ exactly $\nu_2(3n + 1)$ times produces $S(n)$. -/
theorem iterate_collatzStep_multiplicity_eq_syracuse {n : ℕ} (hn : Odd n) :
    collatzStep^[multiplicity 2 (3 * n + 1)] n = collatzSyracuseStep n := by
  have hv := one_le_multiplicity_two_three_mul_add_one hn
  set v := multiplicity 2 (3 * n + 1)
  have hv_succ : v = (v - 1) + 1 := by omega
  have htwo : 2 * collatzStep n = 3 * n + 1 := two_mul_collatzStep_of_odd hn
  have hmul : 2 ^ v * collatzSyracuseStep n = 3 * n + 1 := two_pow_mul_collatzSyracuseStep n
  have hstep : collatzStep n = 2 ^ (v - 1) * collatzSyracuseStep n := by
    rw [hv_succ, pow_succ', mul_assoc] at hmul
    omega
  rw [hv_succ, Function.iterate_succ_apply, hstep, iterate_collatzStep_two_pow_mul]

/-- For odd $n$, iterating the classical map $C$ exactly $\nu_2(3n + 1) + 1$ times produces
$S(n)$. -/
theorem iterate_collatzClassicStep_multiplicity_add_one_eq_syracuse {n : ℕ} (hn : Odd n) :
    collatzClassicStep^[multiplicity 2 (3 * n + 1) + 1] n = collatzSyracuseStep n := by
  rw [Function.iterate_succ_apply, collatzClassicStep_of_odd hn]
  nth_rw 2 [← two_pow_mul_collatzSyracuseStep n]
  rw [iterate_collatzClassicStep_two_pow_mul]

private theorem exists_iterate_collatzStep_eq_iterate_collatzSyracuseStep {n : ℕ} (hn : Odd n)
    (k : ℕ) : ∃ m : ℕ, collatzStep^[m] n = collatzSyracuseStep^[k] n := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    have hodd : Odd (collatzSyracuseStep^[k] n) := odd_iterate_collatzSyracuseStep hn k
    refine ⟨multiplicity 2 (3 * collatzSyracuseStep^[k] n + 1) + m, ?_⟩
    rw [Function.iterate_add_apply, hm, iterate_collatzStep_multiplicity_eq_syracuse hodd,
      Function.iterate_succ_apply']

private theorem exists_iterate_collatzSyracuseStep_of_collatzStep :
    ∀ m n : ℕ, Odd n → collatzStep^[m] n = 1 → ∃ k : ℕ, collatzSyracuseStep^[k] n = 1 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro n hn hm
    rcases eq_or_ne m 0 with rfl | hm0
    · exact ⟨0, hm⟩
    · set v := multiplicity 2 (3 * n + 1)
      have hv : 1 ≤ v := one_le_multiplicity_two_three_mul_add_one hn
      by_cases hvm : v ≤ m
      · have hsplit : m = (m - v) + v := by omega
        have hm' : collatzStep^[m - v] (collatzSyracuseStep n) = 1 := by
          rw [hsplit, Function.iterate_add_apply,
            iterate_collatzStep_multiplicity_eq_syracuse hn] at hm
          exact hm
        obtain ⟨k, hk⟩ := ih (m - v) (by omega) (collatzSyracuseStep n)
          (odd_collatzSyracuseStep n) hm'
        exact ⟨k + 1, by rw [Function.iterate_succ_apply, hk]⟩
      · exfalso
        have hm1 : 1 ≤ m := pos_of_ne_zero hm0
        set m' := m - 1
        set r := v - m
        have hm_succ : m = m' + 1 := by omega
        have hv_eq : v = 1 + m' + r := by omega
        have htwo : 2 * collatzStep n = 3 * n + 1 := two_mul_collatzStep_of_odd hn
        have hmul : 2 ^ v * collatzSyracuseStep n = 3 * n + 1 :=
          two_pow_mul_collatzSyracuseStep n
        have hstep : collatzStep n = 2 ^ m' * (2 ^ r * collatzSyracuseStep n) := by
          rw [hv_eq, pow_add, pow_add, pow_one] at hmul
          have h2 : 2 * collatzStep n = 2 * (2 ^ m' * (2 ^ r * collatzSyracuseStep n)) := by
            linarith
          omega
        have hval : collatzStep^[m] n = 2 ^ r * collatzSyracuseStep n := by
          rw [hm_succ, Function.iterate_succ_apply, hstep, iterate_collatzStep_two_pow_mul]
        have hr : 1 ≤ r := by omega
        have hpow2 : 2 ≤ 2 ^ r := by
          simpa using pow_le_pow_right₀ (by omega : 1 ≤ 2) hr
        have hspos : 1 ≤ collatzSyracuseStep n := collatzSyracuseStep_pos n
        have hge2 : 2 ≤ 2 ^ r * collatzSyracuseStep n := by nlinarith
        omega

/-- Orbit termination equivalence between `Nat.CollatzTerminates` and `Nat.collatzSyracuseStep`
for every odd starting integer. -/
theorem collatzTerminates_iff_exists_iterate_collatzSyracuseStep_eq_one {n : ℕ} (hn : Odd n) :
    CollatzTerminates n ↔ ∃ k : ℕ, collatzSyracuseStep^[k] n = 1 := by
  constructor
  · rintro ⟨m, hm⟩
    exact exists_iterate_collatzSyracuseStep_of_collatzStep m n hn hm
  · rintro ⟨k, hk⟩
    obtain ⟨m, hm⟩ := exists_iterate_collatzStep_eq_iterate_collatzSyracuseStep hn k
    exact ⟨m, hm.trans hk⟩

/-- Equivalence between `PaperLib.Nat.CollatzConjecture` and the Syracuse formulation over all
odd natural numbers. -/
theorem collatzConjecture_iff_syracuse :
    CollatzConjecture ↔ ∀ n : ℕ, Odd n → ∃ k : ℕ, collatzSyracuseStep^[k] n = 1 := by
  rw [collatzConjecture_iff_exists_zero_le]
  constructor
  · intro h n hn
    obtain ⟨a, rfl⟩ := hn
    exact (collatzTerminates_iff_exists_iterate_collatzSyracuseStep_eq_one ⟨a, rfl⟩).mp
      (h (2 * a + 1) (by omega))
  · intro h n hn
    set v := multiplicity 2 n
    set m := n.divMaxPow 2
    have hfact : 2 ^ v * m = n := pow_multiplicity_mul_divMaxPow 2 n
    have hm_odd : Odd m := not_even_iff_odd.mp fun hev ↦
      not_dvd_divMaxPow (by omega : 1 < 2) (by omega : n ≠ 0) (even_iff_two_dvd.mp hev)
    have hm_term : CollatzTerminates m :=
      (collatzTerminates_iff_exists_iterate_collatzSyracuseStep_eq_one hm_odd).mpr (h m hm_odd)
    have hstep : collatzStep^[v] n = m := by
      conv_lhs => rw [← hfact]
      exact iterate_collatzStep_two_pow_mul v m
    exact CollatzTerminates.of_iterate v (by simpa [hstep] using hm_term)

/-! ### 2. Exponent Codes, Cumulative Sums, and Affine Orbit Identities -/

/-- The $k$-th $2$-adic exponent code along the Syracuse trajectory of $n$:
$a_k(n) := \nu_2(3\,S^k(n) + 1)$. -/
noncomputable def collatzExponentCode (n k : ℕ) : ℕ :=
  multiplicity 2 (3 * collatzSyracuseStep^[k] n + 1)

/-- Definitional unfolding of `Nat.collatzExponentCode`. -/
lemma collatzExponentCode_def (n k : ℕ) :
    collatzExponentCode n k = multiplicity 2 (3 * collatzSyracuseStep^[k] n + 1) :=
  rfl

/-- Initial term of `Nat.collatzExponentCode`: $a_0(n) = \nu_2(3n + 1)$. -/
theorem collatzExponentCode_zero (n : ℕ) :
    collatzExponentCode n 0 = multiplicity 2 (3 * n + 1) :=
  rfl

/-- Shift identity for `Nat.collatzExponentCode`: $a_{k + 1}(n) = a_k(S(n))$. -/
theorem collatzExponentCode_succ (n k : ℕ) :
    collatzExponentCode n (k + 1) = collatzExponentCode (collatzSyracuseStep n) k := by
  simp only [collatzExponentCode_def, Function.iterate_succ_apply]

/-- Positivity of every exponent code along the Syracuse orbit of an odd integer. -/
theorem one_le_collatzExponentCode {n : ℕ} (hn : Odd n) (k : ℕ) :
    1 ≤ collatzExponentCode n k :=
  one_le_multiplicity_two_three_mul_add_one (odd_iterate_collatzSyracuseStep hn k)

/-- For every $n \in \mathbb{N}$ and every $k \ge 1$, the $k$-th Syracuse iterate is odd, so
$a_k(n) \ge 1$. -/
theorem one_le_collatzExponentCode_of_pos (n k : ℕ) (hk : 1 ≤ k) :
    1 ≤ collatzExponentCode n k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [collatzExponentCode_succ]
  exact one_le_collatzExponentCode (odd_collatzSyracuseStep n) m

/-- Cumulative sum $S_k(a) := \sum_{i = 0}^{k - 1} a_i$ of an exponent sequence $a : \mathbb{N} \to
\mathbb{N}$. -/
def collatzExponentSum (a : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, a i

/-- Definitional unfolding of `Nat.collatzExponentSum`. -/
lemma collatzExponentSum_def (a : ℕ → ℕ) (k : ℕ) :
    collatzExponentSum a k = ∑ i ∈ Finset.range k, a i :=
  rfl

/-- Empty exponent sum: $S_0(a) = 0$. -/
@[simp, grind =]
theorem collatzExponentSum_zero (a : ℕ → ℕ) : collatzExponentSum a 0 = 0 := by
  simp [collatzExponentSum_def]

/-- One-step recurrence for `Nat.collatzExponentSum`: $S_{k + 1}(a) = S_k(a) + a_k$. -/
theorem collatzExponentSum_succ (a : ℕ → ℕ) (k : ℕ) :
    collatzExponentSum a (k + 1) = collatzExponentSum a k + a k := by
  rw [collatzExponentSum_def, collatzExponentSum_def, Finset.sum_range_succ]

/-- The cumulative exponent sum $k \mapsto S_k(a)$ is monotone nondecreasing. -/
theorem collatzExponentSum_mono (a : ℕ → ℕ) : Monotone (collatzExponentSum a) :=
  monotone_nat_of_le_succ fun k ↦ by
    rw [collatzExponentSum_succ]
    omega

/-- Linear lower bound $k \le S_k(a)$ whenever $a_i \ge 1$ for all $i$. -/
theorem le_collatzExponentSum {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ a i) (k : ℕ) :
    k ≤ collatzExponentSum a k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [collatzExponentSum_succ]
    have hk := ha k
    omega

/-- Prefix congruence for `Nat.collatzExponentSum`: $S_k(a)$ depends only on $a_i$ for $i < k$. -/
theorem collatzExponentSum_congr {a b : ℕ → ℕ} {k : ℕ} (h : ∀ i < k, a i = b i) :
    collatzExponentSum a k = collatzExponentSum b k :=
  Finset.sum_congr rfl fun i hi ↦ h i (Finset.mem_range.mp hi)

/-- Lower bound $k - 1 \le S_k(a(n))$ valid for every $n \in \mathbb{N}$ (even when $a_0(n) = 0$).
-/
theorem sub_one_le_collatzExponentSum_collatzExponentCode (n k : ℕ) :
    k - 1 ≤ collatzExponentSum (collatzExponentCode n) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [collatzExponentSum_succ]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 := one_le_collatzExponentCode_of_pos n k (pos_of_ne_zero hk)
      omega

/-- For every $n \in \mathbb{N}$, the cumulative exponent sum $S_k(a(n))$ diverges to $+\infty$. -/
theorem tendsto_collatzExponentSum_collatzExponentCode (n : ℕ) :
    Filter.Tendsto (collatzExponentSum (collatzExponentCode n)) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦
    ⟨b + 1, fun k hk ↦ by
      have hsub := sub_one_le_collatzExponentSum_collatzExponentCode n k
      omega⟩

/-- The affine offset $C_k(a) := \sum_{j = 0}^{k - 1} 3^{k - 1 - j} 2^{S_j(a)}$ associated to an
exponent sequence $a : \mathbb{N} \to \mathbb{N}$. -/
def collatzAffineOffset (a : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, 3 ^ (k - 1 - j) * 2 ^ collatzExponentSum a j

/-- Definitional unfolding of `Nat.collatzAffineOffset`. -/
lemma collatzAffineOffset_def (a : ℕ → ℕ) (k : ℕ) :
    collatzAffineOffset a k =
      ∑ j ∈ Finset.range k, 3 ^ (k - 1 - j) * 2 ^ collatzExponentSum a j :=
  rfl

/-- Empty affine offset: $C_0(a) = 0$. -/
@[simp, grind =]
theorem collatzAffineOffset_zero (a : ℕ → ℕ) : collatzAffineOffset a 0 = 0 := by
  simp [collatzAffineOffset_def]

/-- One-step recurrence for `Nat.collatzAffineOffset`:
$C_{k + 1}(a) = 3\,C_k(a) + 2^{S_k(a)}$. -/
theorem collatzAffineOffset_succ (a : ℕ → ℕ) (k : ℕ) :
    collatzAffineOffset a (k + 1) = 3 * collatzAffineOffset a k + 2 ^ collatzExponentSum a k := by
  rw [collatzAffineOffset_def, Finset.sum_range_succ, collatzAffineOffset_def, Finset.mul_sum]
  simp only [Nat.add_sub_cancel_right, Nat.sub_self, pow_zero, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjlt : j < k := Finset.mem_range.mp hj
  have hexp : k - j = (k - 1 - j) + 1 := by omega
  rw [hexp, pow_succ']
  ring

/-- For every $k \ge 1$ and every exponent sequence $a$, $3 \nmid C_k(a)$. -/
theorem not_three_dvd_collatzAffineOffset (a : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ¬ 3 ∣ collatzAffineOffset a k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [collatzAffineOffset_succ]
  intro hdvd
  have h2 : 3 ∣ 2 ^ collatzExponentSum a m :=
    (Nat.dvd_add_right (Nat.dvd_mul_right 3 _)).mp hdvd
  have h3 : 3 ∣ 2 := (by decide : Prime 3).dvd_of_dvd_pow h2
  omega

/-- Prefix congruence for `Nat.collatzAffineOffset`: $C_k(a)$ depends only on $a_i$ for
$i < k - 1$. -/
theorem collatzAffineOffset_congr {a b : ℕ → ℕ} {k : ℕ} (h : ∀ i < k - 1, a i = b i) :
    collatzAffineOffset a k = collatzAffineOffset b k := by
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjlt : j < k := Finset.mem_range.mp hj
  rw [collatzExponentSum_congr fun i hi ↦ h i (by omega)]

/-- Exact affine orbit identity for `Nat.collatzSyracuseStep`: for all $n, k \in \mathbb{N}$,
$2^{S_k(a(n))} S^k(n) = 3^k n + C_k(a(n))$. -/
theorem two_pow_mul_iterate_collatzSyracuseStep_eq (n k : ℕ) :
    2 ^ collatzExponentSum (collatzExponentCode n) k * collatzSyracuseStep^[k] n =
      3 ^ k * n + collatzAffineOffset (collatzExponentCode n) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [collatzExponentSum_succ, pow_add, mul_assoc, Function.iterate_succ_apply']
    have hstep : 2 ^ collatzExponentCode n k * collatzSyracuseStep (collatzSyracuseStep^[k] n) =
        3 * collatzSyracuseStep^[k] n + 1 :=
      two_pow_mul_collatzSyracuseStep (collatzSyracuseStep^[k] n)
    rw [hstep, mul_add, mul_one, ← mul_assoc, mul_comm (2 ^ collatzExponentSum _ k) 3, mul_assoc,
      ih, collatzAffineOffset_succ]
    rw [pow_succ']
    ring

/-- Iterated real growth bound from an odd starting value:
$S^k(n) + 1 \le (n + 1) (3/2)^k$. -/
theorem iterate_collatzSyracuseStep_add_one_le_real {n : ℕ} (hn : Odd n) (k : ℕ) :
    (collatzSyracuseStep^[k] n : ℝ) + 1 ≤ ((n : ℝ) + 1) * (3 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hodd : Odd (collatzSyracuseStep^[k] n) := odd_iterate_collatzSyracuseStep hn k
    have hstep := collatzSyracuseStep_add_one_le_real hodd
    have hmul : (3 / 2 : ℝ) * ((collatzSyracuseStep^[k] n : ℝ) + 1) ≤
        (3 / 2 : ℝ) * (((n : ℝ) + 1) * (3 / 2 : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_left ih (by norm_num)
    calc
      (collatzSyracuseStep (collatzSyracuseStep^[k] n) : ℝ) + 1
          ≤ (3 / 2 : ℝ) * ((collatzSyracuseStep^[k] n : ℝ) + 1) := hstep
      _ ≤ (3 / 2 : ℝ) * (((n : ℝ) + 1) * (3 / 2 : ℝ) ^ k) := hmul
      _ = ((n : ℝ) + 1) * (3 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring

/-- Iterated real growth bound valid for every $n \in \mathbb{N}$ and $k \ge 1$:
$S^k(n) + 1 \le (3n + 2)(3/2)^{k - 1}$. -/
theorem iterate_collatzSyracuseStep_add_one_le_real_of_one_le {n : ℕ} (k : ℕ) (hk : 1 ≤ k) :
    (collatzSyracuseStep^[k] n : ℝ) + 1 ≤ (3 * (n : ℝ) + 2) * (3 / 2 : ℝ) ^ (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, Function.iterate_succ_apply]
  have h1 := iterate_collatzSyracuseStep_add_one_le_real (odd_collatzSyracuseStep n) m
  have hle : (collatzSyracuseStep n : ℝ) + 1 ≤ 3 * (n : ℝ) + 2 := by
    have hnat : collatzSyracuseStep n + 1 ≤ 3 * n + 2 := by
      have := collatzSyracuseStep_le n
      omega
    exact_mod_cast hnat
  have hpow_nonneg : 0 ≤ (3 / 2 : ℝ) ^ m := by positivity
  exact h1.trans (mul_le_mul_of_nonneg_right hle hpow_nonneg)

/-! ### 3. $2$-adic Start Realization in $\mathbb{Z}_2$ -/

/-- The $2$-adic start associated to an exponent sequence $a : \mathbb{N} \to \mathbb{N}$:
$\Phi(a) := -\sum_{j = 0}^{\infty} 3^{-(j + 1)} 2^{S_j(a)} \in \mathbb{Z}_2$. -/
noncomputable def collatzStartPadic (a : ℕ → ℕ) : ℤ_[2] :=
  -∑' j : ℕ, (Ring.inverse (3 : ℤ_[2])) ^ (j + 1) * (2 : ℤ_[2]) ^ collatzExponentSum a j

/-- Definitional unfolding of `Nat.collatzStartPadic`. -/
lemma collatzStartPadic_def (a : ℕ → ℕ) :
    collatzStartPadic a =
      -∑' j : ℕ, (Ring.inverse (3 : ℤ_[2])) ^ (j + 1) * (2 : ℤ_[2]) ^ collatzExponentSum a j :=
  rfl

/-- Ultrametric convergence of the defining series of `Nat.collatzStartPadic` whenever
$S_k(a) \to +\infty$. -/
theorem summable_collatzStartPadic_of_tendsto {a : ℕ → ℕ}
    (ha : Filter.Tendsto (collatzExponentSum a) Filter.atTop Filter.atTop) :
    Summable fun j : ℕ ↦
      (Ring.inverse (3 : ℤ_[2])) ^ (j + 1) * (2 : ℤ_[2]) ^ collatzExponentSum a j := by
  let f : ℕ → ℤ_[2] := fun j ↦
    (Ring.inverse (3 : ℤ_[2])) ^ (j + 1) * (2 : ℤ_[2]) ^ collatzExponentSum a j
  change Summable f
  have hpow : Filter.Tendsto (fun j : ℕ ↦ ((2 : ℝ)⁻¹) ^ collatzExponentSum a j)
      Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp ha
  refine summable_iff_vanishing_norm.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hpow.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨Finset.range N, fun t ht ↦ ?_⟩
  have hbound : ∀ j ∈ t, ‖f j‖ ≤ ε / 2 := by
    intro j hj
    have hjN : N ≤ j := by
      have hnot := Finset.disjoint_left.mp ht hj
      simpa only [Finset.mem_range, not_lt] using hnot
    have hnorm : ‖f j‖ ≤ ((2 : ℝ)⁻¹) ^ collatzExponentSum a j := by
      calc
        ‖f j‖ = ‖Ring.inverse (3 : ℤ_[2])‖ ^ (j + 1) *
            ‖(2 : ℤ_[2]) ^ collatzExponentSum a j‖ := by
          simp [f]
        _ ≤ 1 ^ (j + 1) * ‖(2 : ℤ_[2]) ^ collatzExponentSum a j‖ := by
          gcongr
          exact PadicInt.norm_le_one _
        _ = ((2 : ℝ)⁻¹) ^ collatzExponentSum a j := by
          rw [one_pow, one_mul]
          change ‖((2 : ℕ) : ℤ_[2]) ^ collatzExponentSum a j‖ = _
          rw [PadicInt.norm_p_pow, zpow_neg, zpow_natCast, inv_pow, Nat.cast_ofNat]
    exact hnorm.trans (hN j hjN).le
  have hsum := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le hbound
  linarith

/-- Convergence of the defining series of `Nat.collatzStartPadic` whenever $a_i \ge 1$ for all
$i \in \mathbb{N}$. -/
theorem summable_collatzStartPadic_of_one_le {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ a i) :
    Summable fun j : ℕ ↦
      (Ring.inverse (3 : ℤ_[2])) ^ (j + 1) * (2 : ℤ_[2]) ^ collatzExponentSum a j :=
  summable_collatzStartPadic_of_tendsto
    (Filter.tendsto_atTop_mono (le_collatzExponentSum ha) Filter.tendsto_id)

private lemma zmod_three_mul_inv (m : ℕ) :
    (3 : ZMod (2 ^ m)) * (3 : ZMod (2 ^ m))⁻¹ = 1 := by
  have hcop : Coprime 3 (2 ^ m) := (by decide : Coprime 3 2).pow_right m
  simpa [cast_ofNat] using ZMod.coe_mul_inv_eq_one 3 hcop

private lemma zmod_inv_mul_three (m : ℕ) :
    (3 : ZMod (2 ^ m))⁻¹ * (3 : ZMod (2 ^ m)) = 1 := by
  rw [mul_comm, zmod_three_mul_inv]

private lemma toZModPow_inverse_three (m : ℕ) :
    PadicInt.toZModPow m (Ring.inverse (3 : ℤ_[2])) = (3 : ZMod (2 ^ m))⁻¹ := by
  have h3unit : IsUnit (3 : ℤ_[2]) :=
    PadicInt.isUnit_natCast_of_coprime (by decide : Coprime 2 3)
  have h3inv : (3 : ℤ_[2]) * Ring.inverse (3 : ℤ_[2]) = 1 :=
    Ring.mul_inverse_cancel _ h3unit
  have hz3 : (3 : ZMod (2 ^ m)) * PadicInt.toZModPow m (Ring.inverse (3 : ℤ_[2])) = 1 := by
    have hcongr := congrArg (PadicInt.toZModPow m) h3inv
    simpa [map_mul, map_one, map_ofNat] using hcongr
  calc
    PadicInt.toZModPow m (Ring.inverse (3 : ℤ_[2]))
        = ((3 : ZMod (2 ^ m))⁻¹ * (3 : ZMod (2 ^ m))) *
            PadicInt.toZModPow m (Ring.inverse (3 : ℤ_[2])) := by
          rw [zmod_inv_mul_three, one_mul]
    _ = (3 : ZMod (2 ^ m))⁻¹ *
            ((3 : ZMod (2 ^ m)) * PadicInt.toZModPow m (Ring.inverse (3 : ℤ_[2]))) := by
          rw [mul_assoc]
    _ = (3 : ZMod (2 ^ m))⁻¹ := by rw [hz3, mul_one]

/-- Exact finite truncation formula for `Nat.collatzStartPadic` modulo $2^{S_k(a)}$. -/
theorem toZModPow_collatzStartPadic_eq {a : ℕ → ℕ}
    (ha : Filter.Tendsto (collatzExponentSum a) Filter.atTop Filter.atTop) (k : ℕ) :
    PadicInt.toZModPow (collatzExponentSum a k) (collatzStartPadic a) =
      -∑ j ∈ Finset.range k,
        ((3 : ZMod (2 ^ collatzExponentSum a k))⁻¹) ^ (j + 1) *
          ((2 ^ collatzExponentSum a j : ℕ) : ZMod (2 ^ collatzExponentSum a k)) := by
  let f : ℕ → ℤ_[2] := fun j ↦
    (Ring.inverse (3 : ℤ_[2])) ^ (j + 1) * (2 : ℤ_[2]) ^ collatzExponentSum a j
  have hs : Summable f := summable_collatzStartPadic_of_tendsto ha
  have hmap := hs.map_tsum (PadicInt.toZModPow (collatzExponentSum a k))
    (PadicInt.continuous_toZModPow (collatzExponentSum a k))
  have hvanish : ∀ j ∉ Finset.range k,
      PadicInt.toZModPow (collatzExponentSum a k) (f j) = 0 := by
    intro j hj
    have hkj : k ≤ j := by simpa only [Finset.mem_range, not_lt] using hj
    have hle : collatzExponentSum a k ≤ collatzExponentSum a j :=
      collatzExponentSum_mono a hkj
    rw [PadicInt.toZModPow_eq_zero_iff_dvd]
    exact dvd_mul_of_dvd_right (pow_dvd_pow (2 : ℤ_[2]) hle) _
  rw [collatzStartPadic_def, map_neg, hmap, tsum_eq_sum hvanish]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h2cast :
      (2 : ℤ_[2]) ^ collatzExponentSum a j = ((2 ^ collatzExponentSum a j : ℕ) : ℤ_[2]) := by
    push_cast
    rfl
  rw [map_mul, map_pow, toZModPow_inverse_three, h2cast, map_natCast]

/-- Modular affine equation satisfied by `Nat.collatzStartPadic`:
$3^k \Phi(a) + C_k(a) \equiv 0 \pmod{2^{S_k(a)}}$. -/
theorem toZModPow_collatzStartPadic_mul {a : ℕ → ℕ}
    (ha : Filter.Tendsto (collatzExponentSum a) Filter.atTop Filter.atTop) (k : ℕ) :
    (3 : ZMod (2 ^ collatzExponentSum a k)) ^ k *
        PadicInt.toZModPow (collatzExponentSum a k) (collatzStartPadic a) +
      (collatzAffineOffset a k : ZMod (2 ^ collatzExponentSum a k)) = 0 := by
  rw [toZModPow_collatzStartPadic_eq ha k, mul_neg, Finset.mul_sum]
  have hsum :
      ∑ j ∈ Finset.range k,
          (3 : ZMod (2 ^ collatzExponentSum a k)) ^ k *
            (((3 : ZMod (2 ^ collatzExponentSum a k))⁻¹) ^ (j + 1) *
              ((2 ^ collatzExponentSum a j : ℕ) : ZMod (2 ^ collatzExponentSum a k))) =
        (collatzAffineOffset a k : ZMod (2 ^ collatzExponentSum a k)) := by
    rw [collatzAffineOffset_def, cast_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < k := Finset.mem_range.mp hj
    have hsplit : k = (k - 1 - j) + (j + 1) := by omega
    simp only [cast_mul, cast_pow, cast_ofNat, ← mul_assoc]
    congr 1
    have hpow : (3 : ZMod (2 ^ collatzExponentSum a k)) ^ k =
        (3 : ZMod (2 ^ collatzExponentSum a k)) ^ (k - 1 - j) *
          (3 : ZMod (2 ^ collatzExponentSum a k)) ^ (j + 1) := by
      have h := congrArg ((3 : ZMod (2 ^ collatzExponentSum a k)) ^ ·) hsplit
      simpa [pow_add] using h
    calc
      (3 : ZMod (2 ^ collatzExponentSum a k)) ^ k *
          ((3 : ZMod (2 ^ collatzExponentSum a k))⁻¹) ^ (j + 1)
          = (3 : ZMod (2 ^ collatzExponentSum a k)) ^ (k - 1 - j) *
              ((3 : ZMod (2 ^ collatzExponentSum a k)) *
                (3 : ZMod (2 ^ collatzExponentSum a k))⁻¹) ^ (j + 1) := by
            rw [hpow, mul_assoc, ← mul_pow]
      _ = (3 : ZMod (2 ^ collatzExponentSum a k)) ^ (k - 1 - j) := by
            rw [zmod_three_mul_inv, one_pow, mul_one]
  rw [hsum, neg_add_cancel]

/-- Recovery of any natural number $n \in \mathbb{N}$ from its Syracuse exponent code:
$\Phi(a(n)) = n$ in $\mathbb{Z}_2$. -/
theorem collatzStartPadic_collatzExponentCode (n : ℕ) :
    collatzStartPadic (collatzExponentCode n) = (n : ℤ_[2]) := by
  refine PadicInt.ext_of_toZModPow.mp fun m ↦ ?_
  set k := m + 1
  set S := collatzExponentSum (collatzExponentCode n) k
  have hmS : m ≤ S := by
    simpa [k] using sub_one_le_collatzExponentSum_collatzExponentCode n (m + 1)
  have htend := tendsto_collatzExponentSum_collatzExponentCode n
  have h1 := toZModPow_collatzStartPadic_mul htend k
  have h2nat := two_pow_mul_iterate_collatzSyracuseStep_eq n k
  have h2 : (3 : ZMod (2 ^ S)) ^ k * PadicInt.toZModPow S (n : ℤ_[2]) +
      (collatzAffineOffset (collatzExponentCode n) k : ZMod (2 ^ S)) = 0 := by
    have hcast := congrArg (fun t : ℕ ↦ (t : ZMod (2 ^ S))) h2nat
    rw [cast_mul, ZMod.natCast_self, zero_mul, cast_add, cast_mul, cast_pow, cast_ofNat] at hcast
    rw [map_natCast]
    exact hcast.symm
  have hmul : (3 : ZMod (2 ^ S)) ^ k *
        PadicInt.toZModPow S (collatzStartPadic (collatzExponentCode n)) =
      (3 : ZMod (2 ^ S)) ^ k * PadicInt.toZModPow S (n : ℤ_[2]) := by
    have hsub := congrArg₂ (· - ·) h1 h2
    simpa only [sub_zero, add_sub_add_right_eq_sub, sub_eq_zero] using hsub
  have hEqS : PadicInt.toZModPow S (collatzStartPadic (collatzExponentCode n)) =
      PadicInt.toZModPow S (n : ℤ_[2]) := by
    have hmul' := congrArg (((3 : ZMod (2 ^ S))⁻¹) ^ k * ·) hmul
    simpa only [← mul_assoc, ← mul_pow, zmod_inv_mul_three, one_pow, one_mul] using hmul'
  rw [← PadicInt.cast_toZModPow m S hmS, hEqS, PadicInt.cast_toZModPow m S hmS]

/-- Concrete exponent-code witness at $n = 5$: $a_0(5) = 4$ and $a_k(5) = 2$ for all $k \ge 1$. -/
theorem collatzExponentCode_five (k : ℕ) :
    collatzExponentCode 5 k = if k = 0 then 4 else 2 := by
  cases k with
  | zero =>
    rw [collatzExponentCode_zero, ite_eq_left rfl]
    rw [show 3 * 5 + 1 = 2 ^ 4 by rfl, multiplicity_base_pow (by omega : 1 < 2) 4]
  | succ k =>
    have hne : k + 1 ≠ 0 := succ_ne_zero k
    rw [ite_eq_right hne, collatzExponentCode_succ, collatzSyracuseStep_five,
      collatzExponentCode_def, collatzSyracuseStep_iterate_one]
    rw [show 3 * 1 + 1 = 2 ^ 2 by rfl, multiplicity_base_pow (by omega : 1 < 2) 2]

private lemma collatzAffineOffset_const_one_add (k : ℕ) :
    collatzAffineOffset (fun _ ↦ 1) k + 2 ^ k = 3 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsum : collatzExponentSum (fun _ ↦ 1) k = k := by
      simp [collatzExponentSum_def]
    rw [collatzAffineOffset_succ, hsum, pow_succ', pow_succ']
    omega

/-- Concrete $2$-adic start witness: the constant exponent sequence $a \equiv 1$ realizes $-1$ in
$\mathbb{Z}_2$, corresponding to the negative fixed point $S(-1) = -1$. -/
theorem collatzStartPadic_const_one :
    collatzStartPadic (fun _ ↦ 1) = (-1 : ℤ_[2]) := by
  refine PadicInt.ext_of_toZModPow.mp fun k ↦ ?_
  have ha : ∀ i : ℕ, 1 ≤ (1 : ℕ) := fun _ ↦ le_refl 1
  have htend : Filter.Tendsto (collatzExponentSum (fun _ ↦ 1)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (le_collatzExponentSum ha) Filter.tendsto_id
  have hsumk : collatzExponentSum (fun _ ↦ 1) k = k := by
    simp [collatzExponentSum_def]
  have h1 := toZModPow_collatzStartPadic_mul htend k
  rw [hsumk] at h1
  have h2nat := collatzAffineOffset_const_one_add k
  have h2cast : (collatzAffineOffset (fun _ ↦ 1) k : ZMod (2 ^ k)) =
      (3 : ZMod (2 ^ k)) ^ k := by
    have h := congrArg (fun t : ℕ ↦ (t : ZMod (2 ^ k))) h2nat
    rw [cast_add, ZMod.natCast_self, add_zero, cast_pow, cast_ofNat] at h
    exact h
  rw [h2cast] at h1
  have hmul : (3 : ZMod (2 ^ k)) ^ k *
      PadicInt.toZModPow k (collatzStartPadic (fun _ ↦ 1)) =
      (3 : ZMod (2 ^ k)) ^ k * PadicInt.toZModPow k (-1 : ℤ_[2]) := by
    rw [map_neg, map_one, mul_neg, mul_one]
    exact add_eq_zero_iff_eq_neg.mp h1
  have hmul' := congrArg (((3 : ZMod (2 ^ k))⁻¹) ^ k * ·) hmul
  simpa only [← mul_assoc, ← mul_pow, zmod_inv_mul_three, one_pow, one_mul] using hmul'

end Nat
