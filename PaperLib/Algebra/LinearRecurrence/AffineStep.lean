module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Ring.Periodic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Non-Autonomous Affine Step Recurrences and Discrete Minimal Periods

This module develops two complementary pieces of discrete recurrence infrastructure:

1. **Non-autonomous `k`-step affine recurrences** (`namespace LinearRecurrence`): closed-form
   unrolling for recurrences `U (n + k) = Θ n * U n + Λ n` over an arbitrary commutative semiring,
   exact converse characterizations for `0 < k`, reduction of coupled alternating `m`-step affine
   systems to decoupled `2 * m`-step recurrences, constant-coefficient specializations (including
   the unit-multiplier case `θ = 1` and the alternating sign case `θ = -1` over commutative rings,
   together with triangular-exponent sign identities), and multiplicative `k`-step ratio iteration
   over commutative groups with zero.
2. **Discrete minimal positive periods on `ℕ`** (`namespace Function`): subtraction and greatest
   common divisor closure of periods on `ℕ`, the least positive period predicate
   `Function.IsLeastPosPeriod` built directly on Mathlib's `Function.Periodic`, divisibility of
   every period by the least positive period, existence of the least positive period from any
   positive period, proper-divisor and period-4 characterizations, and product-pair periodicity.

## Main declarations

* `LinearRecurrence.affineStepClosedForm`, `LinearRecurrence.affineStepClosedForm_def`,
  `LinearRecurrence.affineStepClosedForm_zero`, `LinearRecurrence.affineStepClosedForm_succ`:
  closed-form unrolling of a non-autonomous `k`-step affine recurrence and its step equations.
* `LinearRecurrence.eq_affineStepClosedForm_of_recurrence`,
  `LinearRecurrence.forall_affineStep_iff_eq_affineStepClosedForm`,
  `LinearRecurrence.forall_affineStep_iff_eq_affineStepClosedForm_lt`: forward closed form and
  exact characterizations of `k`-step affine recurrences (globally and on residue classes `j < k`).
* `LinearRecurrence.step_two_mul_of_coupled_affine`,
  `LinearRecurrence.step_two_mul_snd_of_coupled_affine`: decoupling of alternating `m`-step affine
  systems into `2 * m`-step affine recurrences.
* `LinearRecurrence.affineStepClosedForm_const`,
  `LinearRecurrence.eq_const_affineStepClosedForm_of_recurrence`,
  `LinearRecurrence.affineStepClosedForm_one`,
  `LinearRecurrence.eq_add_mul_of_add_const_recurrence`,
  `LinearRecurrence.affineStepClosedForm_neg_one`,
  `LinearRecurrence.sum_range_neg_one_pow`, `LinearRecurrence.sum_range_succ_neg_one_pow`,
  `LinearRecurrence.prod_range_succ_neg_one_pow_succ`,
  `LinearRecurrence.neg_one_pow_tri_even`, `LinearRecurrence.neg_one_pow_tri_odd`:
  constant-coefficient specializations and alternating-sign / triangular-exponent identities.
* `LinearRecurrence.eq_mul_prod_div_of_ratio_recurrence`: multiplicative `k`-step ratio iteration
  over a commutative group with zero.
* `Function.Periodic.nat_sub`, `Function.Periodic.nat_gcd`: subtraction and GCD closure for
  periods on `ℕ`.
* `Function.IsLeastPosPeriod`, `Function.isLeastPosPeriod_def`, `Function.isLeastPosPeriod_iff`,
  `Function.IsLeastPosPeriod.pos`, `Function.IsLeastPosPeriod.periodic`,
  `Function.IsLeastPosPeriod.le_of_periodic`, `Function.IsLeastPosPeriod.unique`,
  `Function.IsLeastPosPeriod.dvd_of_periodic`, `Function.exists_isLeastPosPeriod_of_periodic`,
  `Function.isLeastPosPeriod_iff_periodic_and_not_proper_dvd`,
  `Function.isLeastPosPeriod_four_iff`, `Function.periodic_prodMk_iff`:
  minimal positive period API on `ℕ`.
* `LinearRecurrence.exists_affineStepClosedForm_witness_int`,
  `LinearRecurrence.exists_not_affineStepClosedForm_witness_int`,
  `Function.isLeastPosPeriod_mod_four`, `Function.not_isLeastPosPeriod_mod_two_four`:
  concrete nontrivial positive and negative witnesses on `ℤ` and `ℕ`.

## Source correspondence

* `def:affine-step-closed-form`: `LinearRecurrence.affineStepClosedForm`,
  `LinearRecurrence.affineStepClosedForm_zero`, `LinearRecurrence.affineStepClosedForm_succ`
* `thm:affine-step-characterization`: `LinearRecurrence.eq_affineStepClosedForm_of_recurrence`,
  `LinearRecurrence.forall_affineStep_iff_eq_affineStepClosedForm`,
  `LinearRecurrence.forall_affineStep_iff_eq_affineStepClosedForm_lt`
* `prop:coupled-affine-decoupling`: `LinearRecurrence.step_two_mul_of_coupled_affine`,
  `LinearRecurrence.step_two_mul_snd_of_coupled_affine`
* `prop:affine-step-const-and-signs`: `LinearRecurrence.affineStepClosedForm_const`,
  `LinearRecurrence.eq_const_affineStepClosedForm_of_recurrence`,
  `LinearRecurrence.affineStepClosedForm_one`,
  `LinearRecurrence.eq_add_mul_of_add_const_recurrence`,
  `LinearRecurrence.affineStepClosedForm_neg_one`,
  `LinearRecurrence.sum_range_neg_one_pow`, `LinearRecurrence.sum_range_succ_neg_one_pow`,
  `LinearRecurrence.prod_range_succ_neg_one_pow_succ`,
  `LinearRecurrence.neg_one_pow_tri_even`, `LinearRecurrence.neg_one_pow_tri_odd`
* `prop:ratio-step-iteration`: `LinearRecurrence.eq_mul_prod_div_of_ratio_recurrence`
* `lem:nat-period-sub-gcd`: `Function.Periodic.nat_sub`, `Function.Periodic.nat_gcd`
* `def:nat-least-pos-period`: `Function.IsLeastPosPeriod`, `Function.isLeastPosPeriod_def`,
  `Function.isLeastPosPeriod_iff`
* `thm:nat-least-pos-period`: `Function.IsLeastPosPeriod.dvd_of_periodic`,
  `Function.exists_isLeastPosPeriod_of_periodic`,
  `Function.isLeastPosPeriod_iff_periodic_and_not_proper_dvd`,
  `Function.isLeastPosPeriod_four_iff`, `Function.periodic_prodMk_iff`
* `prop:affine-step-and-period-witnesses`:
  `LinearRecurrence.exists_affineStepClosedForm_witness_int`,
  `LinearRecurrence.exists_not_affineStepClosedForm_witness_int`,
  `Function.isLeastPosPeriod_mod_four`, `Function.not_isLeastPosPeriod_mod_two_four`

## References

* Feihu Liu, Jinlong Tang, Guoce Xin, Chen Zhang, *Counterexamples to the Minimum Period
  Conjecture for Restricted Partition Functions*, arXiv:2608.02085 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace LinearRecurrence

/-! ### Non-Autonomous `k`-Step Affine Recurrences -/

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Closed-form unrolling after `s` steps of step size `k` starting from residue `j` and initial
value `u₀` for a non-autonomous affine recurrence `U (n + k) = Θ n * U n + Λ n`. -/
def affineStepClosedForm (k : ℕ) (Θ Λ : ℕ → R) (u₀ : R) (j s : ℕ) : R :=
  u₀ * (∏ t ∈ Finset.range s, Θ (k * t + j)) +
    ∑ l ∈ Finset.range s, Λ (k * l + j) * ∏ t ∈ Finset.Ico (l + 1) s, Θ (k * t + j)

/-- Definitional formula for `LinearRecurrence.affineStepClosedForm`. -/
theorem affineStepClosedForm_def (k : ℕ) (Θ Λ : ℕ → R) (u₀ : R) (j s : ℕ) :
    affineStepClosedForm k Θ Λ u₀ j s =
      u₀ * (∏ t ∈ Finset.range s, Θ (k * t + j)) +
        ∑ l ∈ Finset.range s, Λ (k * l + j) * ∏ t ∈ Finset.Ico (l + 1) s, Θ (k * t + j) :=
  rfl

/-- At `s = 0` steps, `affineStepClosedForm` returns the initial value `u₀`. -/
@[simp, grind =]
theorem affineStepClosedForm_zero (k : ℕ) (Θ Λ : ℕ → R) (u₀ : R) (j : ℕ) :
    affineStepClosedForm k Θ Λ u₀ j 0 = u₀ := by
  simp [affineStepClosedForm]

/-- One-step recurrence relation satisfied by `affineStepClosedForm` in the step count `s`. -/
theorem affineStepClosedForm_succ (k : ℕ) (Θ Λ : ℕ → R) (u₀ : R) (j s : ℕ) :
    affineStepClosedForm k Θ Λ u₀ j (s + 1) =
      Θ (k * s + j) * affineStepClosedForm k Θ Λ u₀ j s + Λ (k * s + j) := by
  simp only [affineStepClosedForm, Finset.prod_range_succ, Finset.sum_range_succ,
    Finset.Ico_self, Finset.prod_empty, mul_one, mul_add]
  have hsum :
      ∑ l ∈ Finset.range s, Λ (k * l + j) * ∏ t ∈ Finset.Ico (l + 1) (s + 1), Θ (k * t + j) =
        Θ (k * s + j) *
          ∑ l ∈ Finset.range s, Λ (k * l + j) * ∏ t ∈ Finset.Ico (l + 1) s, Θ (k * t + j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hle : l + 1 ≤ s := Finset.mem_range.mp hl
    rw [Finset.prod_Ico_succ_top hle]
    ring
  rw [hsum]
  ring

/-- Any sequence `U : ℕ → R` obeying the non-autonomous `k`-step affine recurrence
`U (n + k) = Θ n * U n + Λ n` agrees with `affineStepClosedForm` along every arithmetic
progression `s ↦ k * s + j`. -/
theorem eq_affineStepClosedForm_of_recurrence {k : ℕ} {Θ Λ U : ℕ → R}
    (hrec : ∀ n, U (n + k) = Θ n * U n + Λ n) (j s : ℕ) :
    U (k * s + j) = affineStepClosedForm k Θ Λ (U j) j s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hidx : k * (s + 1) + j = (k * s + j) + k := by ring
    rw [hidx, hrec, ih, affineStepClosedForm_succ]

/-- For a positive step size `k > 0`, a sequence `U : ℕ → R` satisfies the non-autonomous `k`-step
affine recurrence `U (n + k) = Θ n * U n + Λ n` if and only if it equals `affineStepClosedForm` on
every residue class `j < k`. -/
theorem forall_affineStep_iff_eq_affineStepClosedForm_lt {k : ℕ} (hk : 0 < k) {Θ Λ U : ℕ → R} :
    (∀ n, U (n + k) = Θ n * U n + Λ n) ↔
      ∀ s j, j < k → U (k * s + j) = affineStepClosedForm k Θ Λ (U j) j s := by
  refine ⟨fun hrec s j _ ↦ eq_affineStepClosedForm_of_recurrence hrec j s, fun hform n ↦ ?_⟩
  set s := n / k
  set j := n % k
  have hj : j < k := Nat.mod_lt n hk
  have hn : n = k * s + j := (Nat.div_add_mod n k).symm
  have hnk : n + k = k * (s + 1) + j := by rw [hn]; ring
  rw [hnk, hform (s + 1) j hj, affineStepClosedForm_succ, ← hform s j hj, ← hn]

/-- For a positive step size `k > 0`, a sequence `U : ℕ → R` satisfies the non-autonomous `k`-step
affine recurrence `U (n + k) = Θ n * U n + Λ n` if and only if
`U (k * s + j) = affineStepClosedForm k Θ Λ (U j) j s` for all `s, j : ℕ`. -/
theorem forall_affineStep_iff_eq_affineStepClosedForm {k : ℕ} (hk : 0 < k) {Θ Λ U : ℕ → R} :
    (∀ n, U (n + k) = Θ n * U n + Λ n) ↔
      ∀ s j, U (k * s + j) = affineStepClosedForm k Θ Λ (U j) j s := by
  refine ⟨fun hrec s j ↦ eq_affineStepClosedForm_of_recurrence hrec j s, fun hform ↦ ?_⟩
  exact (forall_affineStep_iff_eq_affineStepClosedForm_lt hk).mpr fun s j _ ↦ hform s j

/-! ### Coupled Alternating `m`-Step Affine Systems -/

/-- Decoupling the first component of a coupled alternating `m`-step affine system into a
`2 * m`-step affine recurrence. -/
theorem step_two_mul_of_coupled_affine {m : ℕ} {A B E F U V : ℕ → R}
    (hU : ∀ n, U (n + m) = A n * V n + B n) (hV : ∀ n, V (n + m) = E n * U n + F n) (n : ℕ) :
    U (n + 2 * m) = (A (n + m) * E n) * U n + (A (n + m) * F n + B (n + m)) := by
  have hidx : n + 2 * m = (n + m) + m := by ring
  rw [hidx, hU (n + m), hV n]
  ring

/-- Decoupling the second component of a coupled alternating `m`-step affine system into a
`2 * m`-step affine recurrence. -/
theorem step_two_mul_snd_of_coupled_affine {m : ℕ} {A B E F U V : ℕ → R}
    (hU : ∀ n, U (n + m) = A n * V n + B n) (hV : ∀ n, V (n + m) = E n * U n + F n) (n : ℕ) :
    V (n + 2 * m) = (E (n + m) * A n) * V n + (E (n + m) * B n + F (n + m)) :=
  step_two_mul_of_coupled_affine hV hU n

/-! ### Constant-Coefficient Specializations -/

/-- Constant-coefficient specialization of `affineStepClosedForm`: when `Θ` is constantly `θ` and
`Λ` is constantly `lam`, the unrolled formula reduces to `u₀ * θ ^ s + lam * ∑ l < s, θ ^ l`. -/
theorem affineStepClosedForm_const (k : ℕ) (θ lam u₀ : R) (j s : ℕ) :
    affineStepClosedForm k (fun _ ↦ θ) (fun _ ↦ lam) u₀ j s =
      u₀ * θ ^ s + lam * ∑ l ∈ Finset.range s, θ ^ l := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [affineStepClosedForm_succ, ih, Finset.sum_range_succ']
    simp only [pow_zero, pow_succ]
    rw [← Finset.sum_mul]
    ring

/-- Closed form for a constant-coefficient `k`-step affine recurrence
`U (n + k) = θ * U n + lam`. -/
theorem eq_const_affineStepClosedForm_of_recurrence {k : ℕ} {θ lam : R} {U : ℕ → R}
    (hrec : ∀ n, U (n + k) = θ * U n + lam) (j s : ℕ) :
    U (k * s + j) = U j * θ ^ s + lam * ∑ l ∈ Finset.range s, θ ^ l := by
  rw [eq_affineStepClosedForm_of_recurrence (Θ := fun _ ↦ θ) (Λ := fun _ ↦ lam) hrec j s,
    affineStepClosedForm_const]

/-- Unit-multiplier specialization (`θ = 1`) of `affineStepClosedForm`. -/
theorem affineStepClosedForm_one (k : ℕ) (lam u₀ : R) (j s : ℕ) :
    affineStepClosedForm k (fun _ ↦ (1 : R)) (fun _ ↦ lam) u₀ j s = u₀ + s * lam := by
  rw [affineStepClosedForm_const]
  simp [mul_comm]

/-- Closed form for an additive constant-shift `k`-step recurrence `U (n + k) = U n + lam`. -/
theorem eq_add_mul_of_add_const_recurrence {k : ℕ} {lam : R} {U : ℕ → R}
    (hrec : ∀ n, U (n + k) = U n + lam) (j s : ℕ) :
    U (k * s + j) = U j + s * lam := by
  have hrec' : ∀ n, U (n + k) = (1 : R) * U n + lam := fun n ↦ by simpa using hrec n
  rw [eq_affineStepClosedForm_of_recurrence (Θ := fun _ ↦ (1 : R)) (Λ := fun _ ↦ lam) hrec' j s,
    affineStepClosedForm_one]

end CommSemiring

/-! ### Alternating-Sign Sums and Triangular-Exponent Products -/

section CommRing

variable {R : Type*} [CommRing R]

/-- Partial sum of `(-1 : R) ^ l` over `l ∈ Finset.range s`: `0` when `s` is even and `1` when
`s` is odd. -/
theorem sum_range_neg_one_pow (s : ℕ) :
    ∑ l ∈ Finset.range s, (-1 : R) ^ l = if Even s then 0 else 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hs : Even s
    · have hs' : ¬ Even (s + 1) := by simpa [Nat.even_add_one] using hs
      simp [hs, hs', hs.neg_one_pow]
    · have hs' : Even (s + 1) := (Nat.even_add_one).mpr hs
      have hodd : Odd s := Nat.not_even_iff_odd.mp hs
      simp [hs, hs', hodd.neg_one_pow]

/-- Partial sum of `(-1 : R) ^ l` over `l ∈ Finset.range (s + 1)`: `1` when `s` is even and `0`
when `s` is odd. -/
theorem sum_range_succ_neg_one_pow (s : ℕ) :
    ∑ l ∈ Finset.range (s + 1), (-1 : R) ^ l = if Even s then 1 else 0 := by
  rw [sum_range_neg_one_pow]
  by_cases hs : Even s
  · have hs' : ¬ Even (s + 1) := by simpa [Nat.even_add_one] using hs
    simp [hs, hs']
  · have hs' : Even (s + 1) := (Nat.even_add_one).mpr hs
    simp [hs, hs']

/-- Alternating-multiplier specialization (`θ = -1`) of `affineStepClosedForm` over a commutative
ring. -/
theorem affineStepClosedForm_neg_one (k : ℕ) (lam u₀ : R) (j s : ℕ) :
    affineStepClosedForm k (fun _ ↦ (-1 : R)) (fun _ ↦ lam) u₀ j s =
      u₀ * (-1 : R) ^ s + lam * (if Even s then 0 else 1) := by
  rw [affineStepClosedForm_const, sum_range_neg_one_pow]

/-- Product of `(-1 : R) ^ (s + 1)` over `s ∈ Finset.range (n + 1)` equals `(-1)` raised to the
`(n + 1)`-st triangular number `(n + 1) * (n + 2) / 2`. -/
theorem prod_range_succ_neg_one_pow_succ (n : ℕ) :
    ∏ s ∈ Finset.range (n + 1), (-1 : R) ^ (s + 1) = (-1 : R) ^ ((n + 1) * (n + 2) / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, ← pow_add]
    congr 1
    have htri : (n + 1) * (n + 2) / 2 + (n + 2) = (n + 2) * (n + 3) / 2 := by
      have h1 : 2 * ((n + 1) * (n + 2) / 2) = (n + 1) * (n + 2) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self (n + 1)).two_dvd
      have h2 : 2 * ((n + 2) * (n + 3) / 2) = (n + 2) * (n + 3) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self (n + 2)).two_dvd
      have hmul : 2 * ((n + 1) * (n + 2) / 2 + (n + 2)) = 2 * ((n + 2) * (n + 3) / 2) := by
        calc
          2 * ((n + 1) * (n + 2) / 2 + (n + 2))
              = 2 * ((n + 1) * (n + 2) / 2) + 2 * (n + 2) := by ring
          _ = (n + 1) * (n + 2) + 2 * (n + 2) := by rw [h1]
          _ = (n + 2) * (n + 3) := by ring
          _ = 2 * ((n + 2) * (n + 3) / 2) := h2.symm
      omega
    exact htri

/-- Triangular-exponent sign simplification for odd-index triangular numbers
`(2 * m + 1) * (2 * m + 2) / 2`. -/
theorem neg_one_pow_tri_even (m : ℕ) :
    (-1 : R) ^ ((2 * m + 1) * (2 * m + 2) / 2) = (-1 : R) ^ (m + 1) := by
  have h1 : (2 * m + 1) * (2 * m + 2) / 2 = (2 * m + 1) * (m + 1) := by
    have hmul : (2 * m + 1) * (2 * m + 2) = ((2 * m + 1) * (m + 1)) * 2 := by ring
    rw [hmul, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  have h2 : (2 * m + 1) * (m + 1) = 2 * (m * (m + 1)) + (m + 1) := by ring
  rw [h1, h2, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Triangular-exponent sign simplification for even-index triangular numbers
`(2 * m + 2) * (2 * m + 3) / 2`. -/
theorem neg_one_pow_tri_odd (m : ℕ) :
    (-1 : R) ^ ((2 * m + 2) * (2 * m + 3) / 2) = (-1 : R) ^ (m + 1) := by
  have h1 : (2 * m + 2) * (2 * m + 3) / 2 = (m + 1) * (2 * m + 3) := by
    have hmul : (2 * m + 2) * (2 * m + 3) = ((m + 1) * (2 * m + 3)) * 2 := by ring
    rw [hmul, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  have h2 : (m + 1) * (2 * m + 3) = 2 * ((m + 1) * (m + 1)) + (m + 1) := by ring
  rw [h1, h2, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

end CommRing

/-! ### Multiplicative `k`-Step Ratio Iteration -/

section CommGroupWithZero

variable {K : Type*} [CommGroupWithZero K]

/-- Multiplicative `k`-step ratio iteration: any sequence `x : ℕ → K` satisfying
`x (n + k) = x n * (P n / Q n)` unrolls along `n ↦ k * n + j` as a product of the ratios. -/
theorem eq_mul_prod_div_of_ratio_recurrence {k : ℕ} {x P Q : ℕ → K}
    (hrec : ∀ n, x (n + k) = x n * (P n / Q n)) (j n : ℕ) :
    x (k * n + j) = x j * ∏ s ∈ Finset.range n, (P (k * s + j) / Q (k * s + j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hidx : k * (n + 1) + j = (k * n + j) + k := by ring
    rw [hidx, hrec, ih, Finset.prod_range_succ, mul_assoc]

end CommGroupWithZero

/-! ### Concrete Nontrivial Witness on `ℤ` -/

/-- Non-vacuity witness on `ℤ`: the non-autonomous `2`-step affine recurrence
`U (n + 2) = (n + 1) * U n + 1` with `U 0 = 1`, `U 1 = 2` matches `affineStepClosedForm` and
attains `U 4 = 1 * (1 * 3) + (1 * 3 + 1) = 7`. -/
theorem exists_affineStepClosedForm_witness_int :
    ∃ (Θ Λ U : ℕ → ℤ),
      (∀ n, U (n + 2) = Θ n * U n + Λ n) ∧
        affineStepClosedForm 2 Θ Λ (U 0) 0 2 = 7 ∧ U 4 = 7 := by
  let Θ : ℕ → ℤ := fun n ↦ (n : ℤ) + 1
  let Λ : ℕ → ℤ := fun _ ↦ 1
  let U : ℕ → ℤ := fun n ↦
    affineStepClosedForm 2 Θ Λ (if n % 2 = 0 then 1 else 2) (n % 2) (n / 2)
  have hUrec : ∀ n, U (n + 2) = Θ n * U n + Λ n := by
    intro n
    have hmod : (n + 2) % 2 = n % 2 := by omega
    have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
    have hidx : 2 * (n / 2) + n % 2 = n := by omega
    dsimp only [U]
    rw [hmod, hdiv, affineStepClosedForm_succ, hidx]
  have hU0 : U 0 = 1 := by
    dsimp only [U]
    simp
  have hval : affineStepClosedForm 2 Θ Λ (U 0) 0 2 = 7 := by
    rw [hU0, affineStepClosedForm_succ, affineStepClosedForm_succ, affineStepClosedForm_zero]
    norm_num [Θ, Λ]
  refine ⟨Θ, Λ, U, hUrec, hval, ?_⟩
  have h4 := eq_affineStepClosedForm_of_recurrence hUrec 0 2
  simpa [hval] using h4

/-- Negative witness on `ℤ`: the constant-zero sequence does not satisfy the `2`-step affine
recurrence with `Θ n = n + 1` and `Λ n = 1`, and disagrees with `affineStepClosedForm` at
`s = 1`. -/
theorem exists_not_affineStepClosedForm_witness_int :
    ∃ (Θ Λ U : ℕ → ℤ),
      ¬ (∀ n, U (n + 2) = Θ n * U n + Λ n) ∧
        U 2 ≠ affineStepClosedForm 2 Θ Λ (U 0) 0 1 := by
  refine ⟨fun n ↦ (n : ℤ) + 1, fun _ ↦ 1, fun _ ↦ 0, ?_, ?_⟩
  · intro h
    have h0 := h 0
    norm_num at h0
  · rw [affineStepClosedForm_succ, affineStepClosedForm_zero]
    norm_num

end LinearRecurrence

/-! ### Discrete Minimal Positive Period on `ℕ` -/

namespace Function

section NatPeriod

variable {α : Type*}

/-- If `f : ℕ → α` has periods `a ≤ b`, then `b - a` is also a period of `f`. -/
theorem Periodic.nat_sub {f : ℕ → α} {a b : ℕ}
    (ha : Periodic f a) (hb : Periodic f b) (hab : a ≤ b) :
    Periodic f (b - a) := by
  intro n
  have hadd : n + (b - a) + a = n + b := by omega
  calc
    f (n + (b - a)) = f (n + (b - a) + a) := (ha (n + (b - a))).symm
    _ = f (n + b) := by rw [hadd]
    _ = f n := hb n

/-- If `f : ℕ → α` has periods `a` and `b`, then `Nat.gcd a b` is also a period of `f`. -/
theorem Periodic.nat_gcd {f : ℕ → α} {a b : ℕ}
    (ha : Periodic f a) (hb : Periodic f b) :
    Periodic f (Nat.gcd a b) := by
  induction a, b using Nat.gcd.induction with
  | H0 b => simpa using hb
  | H1 a b ha_pos ih =>
    rw [Nat.gcd_rec]
    apply ih _ ha
    have hdiv : b % a = b - b / a * a := by
      rw [Nat.mod_eq_sub_mul_div, mul_comm]
    rw [hdiv]
    exact (ha.nat_mul (b / a)).nat_sub hb (by rw [mul_comm]; exact Nat.mul_div_le b a)

/-- Predicate asserting that `p : ℕ` is the least positive period of `f : ℕ → α`. -/
def IsLeastPosPeriod (f : ℕ → α) (p : ℕ) : Prop :=
  0 < p ∧ Periodic f p ∧ ∀ q, 0 < q → Periodic f q → p ≤ q

/-- Definitional equality for `Function.IsLeastPosPeriod`. -/
theorem isLeastPosPeriod_def (f : ℕ → α) (p : ℕ) :
    IsLeastPosPeriod f p = (0 < p ∧ Periodic f p ∧ ∀ q, 0 < q → Periodic f q → p ≤ q) :=
  rfl

/-- Characterization of `Function.IsLeastPosPeriod` by positivity, periodicity, and minimality. -/
@[grind =]
theorem isLeastPosPeriod_iff (f : ℕ → α) (p : ℕ) :
    IsLeastPosPeriod f p ↔ 0 < p ∧ Periodic f p ∧ ∀ q, 0 < q → Periodic f q → p ≤ q :=
  Iff.rfl

/-- The least positive period is strictly positive. -/
theorem IsLeastPosPeriod.pos {f : ℕ → α} {p : ℕ} (hp : IsLeastPosPeriod f p) : 0 < p :=
  hp.1

/-- A least positive period of `f` is in particular a period of `f`. -/
theorem IsLeastPosPeriod.periodic {f : ℕ → α} {p : ℕ} (hp : IsLeastPosPeriod f p) :
    Periodic f p :=
  hp.2.1

/-- The least positive period divides or is bounded by any positive period; specifically `p ≤ q`
for every positive period `q`. -/
theorem IsLeastPosPeriod.le_of_periodic {f : ℕ → α} {p q : ℕ} (hp : IsLeastPosPeriod f p)
    (hq_pos : 0 < q) (hq : Periodic f q) : p ≤ q :=
  hp.2.2 q hq_pos hq

/-- Uniqueness of the least positive period of `f : ℕ → α`. -/
theorem IsLeastPosPeriod.unique {f : ℕ → α} {p₁ p₂ : ℕ}
    (h₁ : IsLeastPosPeriod f p₁) (h₂ : IsLeastPosPeriod f p₂) : p₁ = p₂ :=
  le_antisymm (h₁.le_of_periodic h₂.pos h₂.periodic) (h₂.le_of_periodic h₁.pos h₁.periodic)

/-- Every period `d : ℕ` (including `d = 0`) of `f : ℕ → α` is divisible by the least positive
period `p`. -/
theorem IsLeastPosPeriod.dvd_of_periodic {f : ℕ → α} {p d : ℕ}
    (hp : IsLeastPosPeriod f p) (hd : Periodic f d) : p ∣ d := by
  have hgcd_per : Periodic f (Nat.gcd p d) := hp.periodic.nat_gcd hd
  have hgcd_pos : 0 < Nat.gcd p d := Nat.gcd_pos_of_pos_left d hp.pos
  have hle : p ≤ Nat.gcd p d := hp.le_of_periodic hgcd_pos hgcd_per
  have hge : Nat.gcd p d ≤ p := Nat.gcd_le_left d hp.pos
  have heq : Nat.gcd p d = p := le_antisymm hge hle
  rw [← heq]
  exact Nat.gcd_dvd_right p d

/-- Any function `f : ℕ → α` possessing a positive period `d` possesses a least positive period `p`,
and `p ∣ d`. -/
theorem exists_isLeastPosPeriod_of_periodic {f : ℕ → α} {d : ℕ}
    (hd_pos : 0 < d) (hd : Periodic f d) :
    ∃ p, IsLeastPosPeriod f p ∧ p ∣ d := by
  classical
  have hex : ∃ q, 0 < q ∧ Periodic f q := ⟨d, hd_pos, hd⟩
  let p := Nat.find hex
  have hp_spec : 0 < p ∧ Periodic f p := Nat.find_spec hex
  have hp : IsLeastPosPeriod f p :=
    ⟨hp_spec.1, hp_spec.2, fun q hq_pos hq ↦ Nat.find_min' hex ⟨hq_pos, hq⟩⟩
  exact ⟨p, hp, hp.dvd_of_periodic hd⟩

/-- A positive integer `d` is the least positive period of `f : ℕ → α` if and only if `d` is a
period of `f` and no proper divisor `q ∣ d` (`q < d`) is a period of `f`. -/
theorem isLeastPosPeriod_iff_periodic_and_not_proper_dvd {f : ℕ → α} {d : ℕ} (hd_pos : 0 < d) :
    IsLeastPosPeriod f d ↔ Periodic f d ∧ ∀ q, q ∣ d → q < d → ¬ Periodic f q := by
  constructor
  · intro hd
    refine ⟨hd.periodic, fun q hqd hqlt hqper ↦ ?_⟩
    have hqpos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hpos
      · exact absurd (zero_dvd_iff.mp hqd) hd_pos.ne'
      · exact hpos
    exact absurd (hd.le_of_periodic hqpos hqper) (not_le_of_gt hqlt)
  · rintro ⟨hd, hno⟩
    obtain ⟨p, hp, hpd⟩ := exists_isLeastPosPeriod_of_periodic hd_pos hd
    have hple : p ≤ d := Nat.le_of_dvd hd_pos hpd
    have hpeq : p = d := by
      rcases lt_or_eq_of_le hple with hlt | heq
      · exact absurd hp.periodic (hno p hpd hlt)
      · exact heq
    rwa [← hpeq]

/-- Characterization of minimal positive period `4`: `4` is the least positive period of `f : ℕ → α`
if and only if `f` is `4`-periodic and neither `1`-periodic nor `2`-periodic. -/
theorem isLeastPosPeriod_four_iff {f : ℕ → α} :
    IsLeastPosPeriod f 4 ↔ Periodic f 4 ∧ ¬ Periodic f 1 ∧ ¬ Periodic f 2 := by
  rw [isLeastPosPeriod_iff_periodic_and_not_proper_dvd (by decide : 0 < 4)]
  constructor
  · rintro ⟨h4, hno⟩
    exact ⟨h4, hno 1 ⟨4, rfl⟩ (by decide), hno 2 ⟨2, rfl⟩ (by decide)⟩
  · rintro ⟨h4, h1, h2⟩
    refine ⟨h4, fun q hq4 hqlt ↦ ?_⟩
    have hq_cases : q = 1 ∨ q = 2 := by
      rcases hq4 with ⟨m, hm⟩
      have hq3 : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
      rcases hq3 with rfl | rfl | rfl | rfl <;> omega
    rcases hq_cases with rfl | rfl
    · exact h1
    · exact h2

/-- A pair of sequences `n ↦ (f n, g n)` is `p`-periodic if and only if both components `f` and `g`
are `p`-periodic. -/
theorem periodic_prodMk_iff {β : Type*} {f : ℕ → α} {g : ℕ → β} {p : ℕ} :
    Periodic (fun n ↦ (f n, g n)) p ↔ Periodic f p ∧ Periodic g p := by
  constructor
  · intro h
    exact ⟨fun n ↦ congrArg Prod.fst (h n), fun n ↦ congrArg Prod.snd (h n)⟩
  · rintro ⟨hf, hg⟩ n
    exact Prod.ext (hf n) (hg n)

/-! ### Positive and Negative Witnesses for `IsLeastPosPeriod` -/

/-- Positive witness: `n ↦ n % 4` has least positive period `4`. -/
theorem isLeastPosPeriod_mod_four : IsLeastPosPeriod (fun n ↦ n % 4) 4 := by
  rw [isLeastPosPeriod_four_iff]
  refine ⟨fun n ↦ by dsimp only; omega, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have h := h1 0
    norm_num at h
  · have h := h2 0
    norm_num at h

/-- Negative witness: `n ↦ n % 2` is `4`-periodic, yet `4` is not its least positive period. -/
theorem not_isLeastPosPeriod_mod_two_four : ¬ IsLeastPosPeriod (fun n ↦ n % 2) 4 := by
  rw [isLeastPosPeriod_four_iff]
  rintro ⟨_, _, hnot2⟩
  exact hnot2 fun n ↦ by dsimp only; omega

end NatPeriod

end Function
