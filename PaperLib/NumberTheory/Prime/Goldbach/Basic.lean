module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Bounds.Defs

import Mathlib.Tactic.NormNum.Prime

/-!
# Goldbach Prime Decompositions and the Strong Goldbach Conjecture

This module formalizes elementary and structural infrastructure for Goldbach prime decompositions
of natural numbers together with the canonical open-conjecture predicate `GoldbachConjecture`,
modeled on Mathlib's `RiemannHypothesis` pattern: every even natural number strictly greater than
`2` is the sum of two prime numbers.

Every declaration in this module is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `megatheorem` declarations, zero
`@[megatheorem_corollary]` tags, zero `sorry`, and zero `native_decide`.

## Main declarations

- **Goldbach prime sets, bounds, involution symmetry, and representation counts**
  (`namespace Goldbach`):
  - `Goldbach.primes`, `Goldbach.primes_def`, `Goldbach.mem_primes_iff`,
    `Goldbach.mem_primes_iff_exists_prime_add`, `Goldbach.mem_primes_of_prime_of_add_eq`:
    the set `{p : ℕ | p.Prime ∧ (m - p).Prime}` and its truncated-subtraction-free additive
    characterization.
  - `Goldbach.prime_of_mem_primes`, `Goldbach.prime_sub_of_mem_primes`,
    `Goldbach.lt_of_mem_primes`, `Goldbach.le_of_mem_primes`, `Goldbach.add_sub_of_mem_primes`,
    `Goldbach.two_le_of_mem_primes`, `Goldbach.two_le_sub_of_mem_primes`,
    `Goldbach.four_le_of_mem_primes`, `Goldbach.le_sub_two_of_mem_primes`,
    `Goldbach.sub_mem_primes_of_mem`, `Goldbach.sub_mem_primes_iff`, `Goldbach.primesInvolution`:
    elementary bounds, reflection stability `p ↦ m - p`, and the self-inverse equivalence on
    `Goldbach.primes m`.
  - `Goldbach.primesFinset`, `Goldbach.primesFinset_def`, `Goldbach.mem_primesFinset_iff`,
    `Goldbach.coe_primesFinset`, `Goldbach.primes_finite`, `Goldbach.primes_bddAbove`,
    `Goldbach.repCount`, `Goldbach.repCount_def`, `Goldbach.repCount_eq_zero_iff`,
    `Goldbach.repCount_pos_iff`, `Goldbach.unorderedRepCount`,
    `Goldbach.repCount_eq_two_mul_lt_add_ite`,
    `Goldbach.odd_repCount_iff_exists_prime_two_mul`, `Goldbach.even_repCount_iff`:
    finite-set realization, ordered and unordered representation counts, and the involution parity
    law characterizing when `Goldbach.repCount m` is odd.
- **Parity structure, modular exclusions, and small benchmarks** (`namespace Goldbach`):
  - `Goldbach.primes_eq_empty_of_le_three`, `Goldbach.two_notMem_primes`,
    `Goldbach.odd_of_mem_primes`, `Goldbach.three_le_of_mem_primes`,
    `Goldbach.le_sub_three_of_mem_primes`, `Goldbach.even_add_three_of_mem_primes`,
    `Goldbach.three_notMem_primes_of_dvd_of_six_lt`,
    `Goldbach.five_le_of_mem_primes_of_dvd_of_six_lt`:
    vanishing for `m ≤ 3`, oddness and bounds for even `m ≥ 6`, shift closure `p ↦ p + 3`, and
    modulo-`3` prime exclusions.
  - `Goldbach.eq_two_or_sub_eq_two_of_odd`, `Goldbach.primes_subset_pair_of_odd`,
    `Goldbach.primes_eq_pair_of_odd_of_prime`, `Goldbach.primes_eq_empty_of_odd_of_not_prime`:
    complete determination of `Goldbach.primes m` for odd `m`.
  - `Goldbach.primes_four`, `Goldbach.primes_six`, `Goldbach.primes_eight`,
    `Goldbach.primes_ten`, `Goldbach.primes_eleven`, and exact `repCount` evaluations.
- **Two-prime sums, exception sets, and odd non-sums** (`namespace Goldbach`):
  - `Goldbach.IsSumOfTwoPrimes`, `Goldbach.isSumOfTwoPrimes_def`, `Goldbach.isSumOfTwoPrimes_iff`,
    `Goldbach.primes_nonempty_iff_isSumOfTwoPrimes`,
    `Goldbach.primes_eq_empty_iff_not_isSumOfTwoPrimes`,
    `Goldbach.isSumOfTwoPrimes_iff_prime_sub_two_of_odd`.
  - `Goldbach.exceptions`, `Goldbach.exceptions_def`, `Goldbach.mem_exceptions_iff`,
    `Goldbach.six_notMem_exceptions`, `Goldbach.eight_notMem_exceptions`,
    `Goldbach.ten_notMem_exceptions`.
  - `Goldbach.isSumOfTwoPrimes_four`, `Goldbach.isSumOfTwoPrimes_six`,
    `Goldbach.isSumOfTwoPrimes_eight`, `Goldbach.isSumOfTwoPrimes_ten`,
    `Goldbach.not_isSumOfTwoPrimes_eleven`, `Goldbach.not_isSumOfTwoPrimes_twenty_seven`,
    `Goldbach.infinite_odd_not_isSumOfTwoPrimes`.
- **Canonical Strong Goldbach Conjecture and conditional consequences**:
  - `GoldbachConjecture`, `goldbachConjecture_def`, `goldbachConjecture_iff`,
    `goldbachConjecture_tfae`, `goldbachConjecture_iff_primes_nonempty`,
    `goldbachConjecture_iff_six_le_primes_nonempty`,
    `goldbachConjecture_iff_six_le_isSumOfTwoPrimes`,
    `goldbachConjecture_iff_exceptions_eq_empty`, `goldbachConjecture_iff_repCount_pos`.
  - `GoldbachConjecture.isSumOfTwoPrimes`, `GoldbachConjecture.primes_nonempty`,
    `GoldbachConjecture.exists_odd_primes_le`,
    `GoldbachConjecture.exists_three_primes_of_five_lt`,
    `GoldbachConjecture.exists_three_odd_primes_of_odd_of_nine_le`, together with unconditional
    threshold-sharpness counterexamples (`Goldbach.not_exists_odd_primes_four`,
    `Goldbach.not_exists_three_primes_of_le_five`,
    `Goldbach.not_exists_three_odd_primes_of_le_eight`).

## References

* Lourival Lima, Jorge Vielma, *Goldbach and Alexandroff Shake Hands*, arXiv:2610.25573 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace Goldbach

/-! ### 1. Goldbach Prime Sets, Involution Symmetry, and Representation Counts -/

/-- For a natural number `m`, the **Goldbach prime set** `Goldbach.primes m` is the set of prime
numbers `p` such that `m - p` is also prime. Because `(0 : ℕ).Prime` is false, truncated
subtraction on `ℕ` introduces no spurious elements: `p ∈ Goldbach.primes m` forces `p < m` and
`p + (m - p) = m`. -/
def primes (m : ℕ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ (m - p).Prime}

/-- Definitional equality for `Goldbach.primes`. -/
lemma primes_def (m : ℕ) : Goldbach.primes m = {p : ℕ | p.Prime ∧ (m - p).Prime} := by rfl

/-- Membership characterization for `Goldbach.primes`. -/
@[simp, grind =]
theorem mem_primes_iff {m p : ℕ} : p ∈ Goldbach.primes m ↔ p.Prime ∧ (m - p).Prime := Iff.rfl

/-- Every element of `Goldbach.primes m` is prime. -/
theorem prime_of_mem_primes {m p : ℕ} (hp : p ∈ Goldbach.primes m) : p.Prime := hp.1

/-- If `p ∈ Goldbach.primes m`, then the complementary summand `m - p` is prime. -/
theorem prime_sub_of_mem_primes {m p : ℕ} (hp : p ∈ Goldbach.primes m) : (m - p).Prime := hp.2

/-- Every element `p ∈ Goldbach.primes m` satisfies `p < m` (since `0` is not prime). -/
theorem lt_of_mem_primes {m p : ℕ} (hp : p ∈ Goldbach.primes m) : p < m := by
  by_contra hge
  have hzero : m - p = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hge)
  exact Nat.not_prime_zero (hzero ▸ hp.2)

/-- Weak upper bound `p ≤ m` for `p ∈ Goldbach.primes m`. -/
theorem le_of_mem_primes {m p : ℕ} (hp : p ∈ Goldbach.primes m) : p ≤ m :=
  (lt_of_mem_primes hp).le

/-- Exact additive decomposition `p + (m - p) = m` for `p ∈ Goldbach.primes m`. -/
theorem add_sub_of_mem_primes {m p : ℕ} (hp : p ∈ Goldbach.primes m) : p + (m - p) = m :=
  Nat.add_sub_of_le (le_of_mem_primes hp)

/-- Subtraction-guard equivalence: `p ∈ Goldbach.primes m` if and only if `p` is prime and there
exists a prime `q` with `m = p + q`, confirming that truncated `ℕ` subtraction introduces no
spurious primes. -/
theorem mem_primes_iff_exists_prime_add {m p : ℕ} :
    p ∈ Goldbach.primes m ↔ p.Prime ∧ ∃ q : ℕ, q.Prime ∧ m = p + q := by
  constructor
  · intro hp
    exact ⟨hp.1, m - p, hp.2, (add_sub_of_mem_primes hp).symm⟩
  · rintro ⟨hp, q, hq, rfl⟩
    exact ⟨hp, by simpa using hq⟩

/-- Introduction rule for `Goldbach.primes` from an explicit prime decomposition `m = p + q`. -/
theorem mem_primes_of_prime_of_add_eq {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : m = p + q) :
    p ∈ Goldbach.primes m :=
  mem_primes_iff_exists_prime_add.mpr ⟨hp, q, hq, h⟩

/-- Every element of `Goldbach.primes m` is at least `2`. -/
theorem two_le_of_mem_primes {m p : ℕ} (hp : p ∈ Goldbach.primes m) : 2 ≤ p :=
  hp.1.two_le

/-- For `p ∈ Goldbach.primes m`, the complementary prime `m - p` is at least `2`. -/
theorem two_le_sub_of_mem_primes {m p : ℕ} (hp : p ∈ Goldbach.primes m) : 2 ≤ m - p :=
  hp.2.two_le

/-- Any natural number admitting a Goldbach prime `p ∈ Goldbach.primes m` satisfies `4 ≤ m`. -/
theorem four_le_of_mem_primes {m p : ℕ} (hp : p ∈ Goldbach.primes m) : 4 ≤ m := by
  have h1 := two_le_of_mem_primes hp
  have h2 := two_le_sub_of_mem_primes hp
  have h3 := add_sub_of_mem_primes hp
  omega

/-- Every element `p ∈ Goldbach.primes m` satisfies `p ≤ m - 2`. -/
theorem le_sub_two_of_mem_primes {m p : ℕ} (hp : p ∈ Goldbach.primes m) : p ≤ m - 2 := by
  have h2 := two_le_sub_of_mem_primes hp
  have hle := le_of_mem_primes hp
  omega

/-- Reflection stability: `Goldbach.primes m` is closed under `p ↦ m - p`. -/
theorem sub_mem_primes_of_mem {m p : ℕ} (hp : p ∈ Goldbach.primes m) :
    m - p ∈ Goldbach.primes m := by
  rw [mem_primes_iff, Nat.sub_sub_self (le_of_mem_primes hp)]
  exact ⟨hp.2, hp.1⟩

/-- Reflection equivalence on `Goldbach.primes m` for `p ≤ m`. -/
theorem sub_mem_primes_iff {m p : ℕ} (hpm : p ≤ m) :
    m - p ∈ Goldbach.primes m ↔ p ∈ Goldbach.primes m := by
  rw [mem_primes_iff, mem_primes_iff, Nat.sub_sub_self hpm, and_comm]

/-- The canonical order-reversing reflection equivalence `p ↦ m - p` on `Goldbach.primes m`. -/
def primesInvolution (m : ℕ) : Goldbach.primes m ≃ Goldbach.primes m where
  toFun x := ⟨m - x.val, sub_mem_primes_of_mem x.property⟩
  invFun x := ⟨m - x.val, sub_mem_primes_of_mem x.property⟩
  left_inv x := Subtype.ext (Nat.sub_sub_self (le_of_mem_primes x.property))
  right_inv x := Subtype.ext (Nat.sub_sub_self (le_of_mem_primes x.property))

@[simp, grind =]
theorem coe_primesInvolution_apply {m : ℕ} (x : Goldbach.primes m) :
    (primesInvolution m x : ℕ) = m - x.val := by rfl

@[simp, grind =]
theorem primesInvolution_symm (m : ℕ) : (primesInvolution m).symm = primesInvolution m := by rfl

@[simp, grind =]
theorem primesInvolution_apply_apply {m : ℕ} (x : Goldbach.primes m) :
    primesInvolution m (primesInvolution m x) = x := (primesInvolution m).left_inv x

/-- Fixed points of `primesInvolution m` correspond to decompositions `m = 2 * p`. -/
theorem primesInvolution_eq_self_iff {m : ℕ} (x : Goldbach.primes m) :
    primesInvolution m x = x ↔ 2 * x.val = m := by
  rw [Subtype.ext_iff, coe_primesInvolution_apply]
  have hle := le_of_mem_primes x.property
  omega

/-- Computable `Finset` realization of `Goldbach.primes m`, filtering `{0, ..., m - 1}` for
primes `p` whose complement `m - p` is prime. -/
def primesFinset (m : ℕ) : Finset ℕ :=
  (Finset.range m).filter fun p ↦ p.Prime ∧ (m - p).Prime

/-- Definitional equality for `Goldbach.primesFinset`. -/
lemma primesFinset_def (m : ℕ) :
    Goldbach.primesFinset m = (Finset.range m).filter fun p ↦ p.Prime ∧ (m - p).Prime :=
  by rfl

/-- Membership in `Goldbach.primesFinset m` is equivalent to `p.Prime ∧ (m - p).Prime`. -/
@[simp, grind =]
theorem mem_primesFinset_iff {m p : ℕ} :
    p ∈ Goldbach.primesFinset m ↔ p.Prime ∧ (m - p).Prime := by
  rw [primesFinset_def, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_mem_primes h, h⟩⟩

/-- Equivalence between `Finset` membership and `Set` membership for Goldbach primes. -/
theorem mem_primesFinset_iff_mem_primes {m p : ℕ} :
    p ∈ Goldbach.primesFinset m ↔ p ∈ Goldbach.primes m := by simp

/-- Coercing `Goldbach.primesFinset m` to `Set ℕ` recovers `Goldbach.primes m`. -/
@[simp]
theorem coe_primesFinset (m : ℕ) : (Goldbach.primesFinset m : Set ℕ) = Goldbach.primes m := by
  ext p; simp

/-- For every natural number `m`, the Goldbach prime set `Goldbach.primes m` is finite. -/
theorem primes_finite (m : ℕ) : (Goldbach.primes m).Finite := by
  rw [← coe_primesFinset]
  exact (Goldbach.primesFinset m).finite_toSet

/-- For every natural number `m`, `Goldbach.primes m` is bounded above. -/
theorem primes_bddAbove (m : ℕ) : BddAbove (Goldbach.primes m) :=
  ⟨m, fun _ hp ↦ le_of_mem_primes hp⟩

/-- The **ordered Goldbach representation count** `Goldbach.repCount m`, equal to the number of
primes `p < m` for which `m - p` is prime (equivalently, the number of ordered pairs `(p, q)` of
primes with `p + q = m`). -/
def repCount (m : ℕ) : ℕ := (Goldbach.primesFinset m).card

/-- Definitional equality for `Goldbach.repCount`. -/
lemma repCount_def (m : ℕ) : Goldbach.repCount m = (Goldbach.primesFinset m).card := by rfl

/-- Trivial upper bound `Goldbach.repCount m ≤ m`. -/
theorem repCount_le (m : ℕ) : Goldbach.repCount m ≤ m := by
  rw [repCount_def, primesFinset_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- `Goldbach.repCount m = 0` if and only if `Goldbach.primes m = ∅`. -/
@[simp, grind =]
theorem repCount_eq_zero_iff {m : ℕ} :
    Goldbach.repCount m = 0 ↔ Goldbach.primes m = ∅ := by
  rw [repCount_def, Finset.card_eq_zero, ← Finset.coe_eq_empty, coe_primesFinset]

/-- `0 < Goldbach.repCount m` if and only if `Goldbach.primes m` is nonempty. -/
@[simp, grind =]
theorem repCount_pos_iff {m : ℕ} :
    0 < Goldbach.repCount m ↔ (Goldbach.primes m).Nonempty := by
  rw [repCount_def, Finset.card_pos, ← Finset.coe_nonempty, coe_primesFinset]

/-- The **unordered Goldbach partition count** `Goldbach.unorderedRepCount m`, counting primes
`p ∈ Goldbach.primesFinset m` with `2 * p ≤ m` (i.e., prime pairs `p ≤ q` with `p + q = m`). -/
def unorderedRepCount (m : ℕ) : ℕ :=
  ((Goldbach.primesFinset m).filter fun p ↦ 2 * p ≤ m).card

/-- Definitional equality for `Goldbach.unorderedRepCount`. -/
lemma unorderedRepCount_def (m : ℕ) :
    Goldbach.unorderedRepCount m =
      ((Goldbach.primesFinset m).filter fun p ↦ 2 * p ≤ m).card :=
  by rfl

/-- The unordered Goldbach partition count never exceeds the ordered count. -/
theorem unorderedRepCount_le_repCount (m : ℕ) :
    Goldbach.unorderedRepCount m ≤ Goldbach.repCount m := by
  rw [unorderedRepCount_def, repCount_def]
  exact Finset.card_filter_le _ _

/-- Reflection pairs the strict upper half with the strict lower half. The weak lower
half already counts each unordered decomposition once, including any equal pair. -/
private theorem repCount_eq_unordered_add_lt (m : ℕ) :
    Goldbach.repCount m = Goldbach.unorderedRepCount m +
      ((Goldbach.primesFinset m).filter fun p ↦ 2 * p < m).card := by
  have h := Finset.card_filter_add_card_filter_not (s := Goldbach.primesFinset m)
    (fun p ↦ 2 * p ≤ m)
  refine h.symm.trans (congrArg (Goldbach.unorderedRepCount m + ·) ?_)
  refine Finset.card_nbij' (m - ·) (m - ·) ?_ ?_ ?_ ?_
  all_goals
    intro p hp
    rw [Finset.mem_coe, Finset.mem_filter, mem_primesFinset_iff_mem_primes] at hp
    have hpm := le_of_mem_primes hp.1
    first
    | exact Nat.sub_sub_self hpm
    | rw [Finset.mem_coe, Finset.mem_filter, mem_primesFinset_iff_mem_primes]
      exact ⟨sub_mem_primes_of_mem hp.1, by dsimp only; omega⟩

/-- Pairing `p` with `m - p` counts each decomposition with `2 * p < m` twice, and the equal
pair once if it exists. Using `2 * p < m` rather than `p < m / 2` avoids rounding for odd `m`. -/
theorem repCount_eq_two_mul_lt_add_ite (m : ℕ) :
    Goldbach.repCount m =
      2 * ((Goldbach.primesFinset m).filter fun p ↦ 2 * p < m).card +
        if Even m ∧ (m / 2).Prime then 1 else 0 := by
  set s := Goldbach.primesFinset m
  set sLt := s.filter fun p ↦ 2 * p < m
  set sEq := s.filter fun p ↦ 2 * p = m
  have hunord : Goldbach.unorderedRepCount m = sLt.card + sEq.card := by
    have h := Finset.card_filter_add_card_filter_not (s := s.filter fun p ↦ 2 * p ≤ m)
      (fun p ↦ 2 * p < m)
    rw [Finset.filter_filter, Finset.filter_filter] at h
    refine h.symm.trans (congrArg₂ (· + ·) ?_ ?_)
    all_goals exact congrArg Finset.card (Finset.filter_congr fun p _ ↦ by omega)
  have hsEq : sEq.card = if Even m ∧ (m / 2).Prime then 1 else 0 := by
    split_ifs with hmid
    · rcases hmid with ⟨⟨k, rfl⟩, hk⟩
      have hdiv : (k + k) / 2 = k := by omega
      rw [hdiv] at hk
      have heq_set : sEq = {k} := by
        ext p
        simp only [sEq, s, Finset.mem_filter, mem_primesFinset_iff, Finset.mem_singleton]
        exact ⟨fun h ↦ by have hp := h.2; omega,
          fun hp ↦ hp.symm ▸ ⟨⟨hk, by simpa [Nat.add_sub_cancel] using hk⟩, by omega⟩⟩
      simp [heq_set]
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      simp only [sEq, s, Finset.mem_filter, mem_primesFinset_iff] at hp
      exact hmid ⟨⟨p, by omega⟩, by rw [show m / 2 = p by omega]; exact hp.1.1⟩
  rw [repCount_eq_unordered_add_lt, hunord, hsEq, two_mul]
  exact add_right_comm _ _ _

/-- The ordered Goldbach count `Goldbach.repCount m` is at most twice the unordered count. -/
theorem repCount_le_two_mul_unorderedRepCount (m : ℕ) :
    Goldbach.repCount m ≤ 2 * Goldbach.unorderedRepCount m := by
  rw [repCount_eq_unordered_add_lt, two_mul, unorderedRepCount_def]
  exact Nat.add_le_add le_rfl (Finset.card_le_card
    (Finset.monotone_filter_right _ fun _ _ h ↦ h.le))

/-- `0 < Goldbach.unorderedRepCount m` iff `0 < Goldbach.repCount m`. -/
@[simp, grind =]
theorem unorderedRepCount_pos_iff {m : ℕ} :
    0 < Goldbach.unorderedRepCount m ↔ 0 < Goldbach.repCount m := by
  have h1 := unorderedRepCount_le_repCount m
  have h2 := repCount_le_two_mul_unorderedRepCount m
  omega

/-- Parity law for ordered Goldbach counts: `Goldbach.repCount m` is odd if and only if `m = 2 * p`
for some prime `p`. -/
theorem odd_repCount_iff_exists_prime_two_mul {m : ℕ} :
    Odd (Goldbach.repCount m) ↔ ∃ p : ℕ, p.Prime ∧ m = 2 * p := by
  rw [repCount_eq_two_mul_lt_add_ite]
  set k := ((Goldbach.primesFinset m).filter fun p ↦ 2 * p < m).card
  constructor
  · intro hodd
    split_ifs at hodd with hmid
    · rcases hmid with ⟨⟨p, hp_eq⟩, hp_prime⟩
      have hdiv : m / 2 = p := by omega
      exact ⟨p, hdiv ▸ hp_prime, by omega⟩
    · rcases hodd with ⟨q, hq⟩; omega
  · rintro ⟨p, hp, rfl⟩
    have hmid : Even (2 * p) ∧ (2 * p / 2).Prime := ⟨⟨p, by omega⟩, by simpa using hp⟩
    split_ifs
    exact ⟨k, rfl⟩

/-- Complementary parity law: `Goldbach.repCount m` is even if and only if `m` is not twice a
prime. -/
theorem even_repCount_iff {m : ℕ} :
    Even (Goldbach.repCount m) ↔ ∀ p : ℕ, p.Prime → m ≠ 2 * p := by
  rw [← Nat.not_odd_iff_even, odd_repCount_iff_exists_prime_two_mul]
  push Not
  rfl

/-! ### 2. Parity Structure, Modular Exclusions, and Small Benchmarks -/

/-- For `m ≤ 3`, the Goldbach prime set `Goldbach.primes m` is empty. -/
theorem primes_eq_empty_of_le_three {m : ℕ} (hm : m ≤ 3) : Goldbach.primes m = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro p hp
  have h4 := four_le_of_mem_primes hp
  omega

@[simp]
theorem primes_zero : Goldbach.primes 0 = ∅ :=
  primes_eq_empty_of_le_three (by decide)

@[simp]
theorem primes_one : Goldbach.primes 1 = ∅ :=
  primes_eq_empty_of_le_three (by decide)

@[simp]
theorem primes_two : Goldbach.primes 2 = ∅ :=
  primes_eq_empty_of_le_three (by decide)

@[simp]
theorem primes_three : Goldbach.primes 3 = ∅ :=
  primes_eq_empty_of_le_three (by decide)

/-- For `m ≤ 3`, `Goldbach.repCount m = 0`. -/
theorem repCount_eq_zero_of_le_three {m : ℕ} (hm : m ≤ 3) : Goldbach.repCount m = 0 :=
  repCount_eq_zero_iff.mpr (primes_eq_empty_of_le_three hm)

/-- For an even natural number `m ≥ 6`, `2` does not belong to `Goldbach.primes m` (since `m - 2`
is an even integer strictly greater than `2`, hence composite). -/
theorem two_notMem_primes {m : ℕ} (heven : Even m) (h6 : 6 ≤ m) :
    2 ∉ Goldbach.primes m := by
  rintro ⟨-, hsub_prime⟩
  rcases heven with ⟨k, rfl⟩
  have hev_sub : Even (k + k - 2) := ⟨k - 1, by omega⟩
  have heq2 : k + k - 2 = 2 := (Nat.Prime.even_iff hsub_prime).mp hev_sub
  omega

/-- For even `m ≥ 6`, every prime `p ∈ Goldbach.primes m` is odd. -/
theorem odd_of_mem_primes {m p : ℕ} (heven : Even m) (h6 : 6 ≤ m)
    (hp : p ∈ Goldbach.primes m) : Odd p := by
  rcases hp.1.eq_two_or_odd' with rfl | hodd
  · exact False.elim (two_notMem_primes heven h6 hp)
  · exact hodd

/-- For even `m ≥ 6`, every prime `p ∈ Goldbach.primes m` satisfies `3 ≤ p`. -/
theorem three_le_of_mem_primes {m p : ℕ} (heven : Even m) (h6 : 6 ≤ m)
    (hp : p ∈ Goldbach.primes m) : 3 ≤ p := by
  have h2 := two_le_of_mem_primes hp
  have hne : p ≠ 2 := fun h ↦ two_notMem_primes heven h6 (h ▸ hp)
  omega

/-- For even `m ≥ 6`, every prime `p ∈ Goldbach.primes m` satisfies `p ≤ m - 3`. -/
theorem le_sub_three_of_mem_primes {m p : ℕ} (heven : Even m) (h6 : 6 ≤ m)
    (hp : p ∈ Goldbach.primes m) : p ≤ m - 3 := by
  have h3 : 3 ≤ m - p := three_le_of_mem_primes heven h6 (sub_mem_primes_of_mem hp)
  have hle := le_of_mem_primes hp
  omega

/-- Shifted Goldbach closure: if `m ≥ 6` is even and `p ∈ Goldbach.primes m`, then `p + 3` is
again an even integer at least `6`. -/
theorem even_add_three_of_mem_primes {m p : ℕ} (heven : Even m) (h6 : 6 ≤ m)
    (hp : p ∈ Goldbach.primes m) : Even (p + 3) ∧ 6 ≤ p + 3 := by
  rcases odd_of_mem_primes heven h6 hp with ⟨k, rfl⟩
  have h3 := three_le_of_mem_primes heven h6 ⟨hp.1, hp.2⟩
  exact ⟨⟨k + 2, by omega⟩, by omega⟩

/-- Modulo-`3` exclusion: if `3 ∣ m` and `6 < m`, then `3 ∉ Goldbach.primes m` because `m - 3` is
a multiple of `3` strictly greater than `3`. -/
theorem three_notMem_primes_of_dvd_of_six_lt {m : ℕ} (hdvd : 3 ∣ m) (hgt : 6 < m) :
    3 ∉ Goldbach.primes m := by
  rintro ⟨-, hsub⟩
  rcases hdvd with ⟨k, rfl⟩
  have hdvd_sub : 3 ∣ 3 * k - 3 := ⟨k - 1, by omega⟩
  rcases (Nat.dvd_prime hsub).mp hdvd_sub with h | heq <;> omega

/-- If `3 ∣ m` and `6 < m`, then no `p ∈ Goldbach.primes m` is divisible by `3`. -/
theorem not_three_dvd_of_mem_primes_of_dvd_of_six_lt {m p : ℕ} (hdvd : 3 ∣ m) (hgt : 6 < m)
    (hp : p ∈ Goldbach.primes m) : ¬ 3 ∣ p := by
  intro hp3
  rcases (Nat.dvd_prime hp.1).mp hp3 with h1 | rfl
  · omega
  · exact three_notMem_primes_of_dvd_of_six_lt hdvd hgt hp

/-- If `m` is even with `3 ∣ m` and `6 < m`, then every `p ∈ Goldbach.primes m` satisfies
`5 ≤ p ≤ m - 5`. -/
theorem five_le_of_mem_primes_of_dvd_of_six_lt {m p : ℕ} (heven : Even m) (hdvd : 3 ∣ m)
    (hgt : 6 < m) (hp : p ∈ Goldbach.primes m) : 5 ≤ p ∧ p ≤ m - 5 := by
  have hlower : ∀ q ∈ Goldbach.primes m, 5 ≤ q := fun q hq ↦ by
    have hodd := odd_of_mem_primes heven (by omega) hq
    have h3 := three_le_of_mem_primes heven (by omega) hq
    have hne3 : q ≠ 3 := fun h ↦ three_notMem_primes_of_dvd_of_six_lt hdvd hgt (h ▸ hq)
    rcases hodd with ⟨k, rfl⟩; omega
  have hp5 := hlower p hp
  have hsub5 := hlower (m - p) (sub_mem_primes_of_mem hp)
  have hle := le_of_mem_primes hp
  exact ⟨hp5, by omega⟩

/-- Parity force for odd `m`: if `m` is odd and `p ∈ Goldbach.primes m`, then either `p = 2` or
`m - p = 2`. -/
theorem eq_two_or_sub_eq_two_of_odd {m p : ℕ} (hodd : Odd m) (hp : p ∈ Goldbach.primes m) :
    p = 2 ∨ m - p = 2 := by
  rcases hp.1.eq_two_or_odd' with rfl | ⟨a, ha⟩
  · exact Or.inl rfl
  · rcases hp.2.eq_two_or_odd' with hsub2 | ⟨b, hb⟩
    · exact Or.inr hsub2
    · rcases hodd with ⟨c, hc⟩
      have hsum := add_sub_of_mem_primes hp
      omega

/-- For odd `m`, `Goldbach.primes m` is contained in `{2, m - 2}`. -/
theorem primes_subset_pair_of_odd {m : ℕ} (hodd : Odd m) :
    Goldbach.primes m ⊆ {2, m - 2} := by
  intro p hp
  rcases eq_two_or_sub_eq_two_of_odd hodd hp with rfl | hsub
  · simp
  · have hle := le_of_mem_primes hp
    have hp_eq : p = m - 2 := by omega
    simp [hp_eq]

/-- Complete evaluation for odd `m` when `m - 2` is prime: `Goldbach.primes m = {2, m - 2}`. -/
theorem primes_eq_pair_of_odd_of_prime {m : ℕ} (hodd : Odd m) (hm2 : (m - 2).Prime) :
    Goldbach.primes m = {2, m - 2} := by
  refine Set.Subset.antisymm (primes_subset_pair_of_odd hodd) ?_
  intro p hp
  have hm_ge : 4 ≤ m := by
    rcases hodd with ⟨k, rfl⟩
    have h2 := hm2.two_le
    omega
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl
  · exact ⟨Nat.prime_two, hm2⟩
  · refine ⟨hm2, ?_⟩
    rw [show m - (m - 2) = 2 by omega]
    exact Nat.prime_two

/-- Complete evaluation for odd `m` when `m - 2` is not prime: `Goldbach.primes m = ∅`. -/
theorem primes_eq_empty_of_odd_of_not_prime {m : ℕ} (hodd : Odd m) (hm2 : ¬ (m - 2).Prime) :
    Goldbach.primes m = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro p hp
  have hmem := primes_subset_pair_of_odd hodd hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with rfl | rfl
  · exact hm2 hp.2
  · exact hm2 hp.1

/-- For odd `m` with `m - 2` prime, `Goldbach.repCount m = 2`. -/
theorem repCount_eq_two_of_odd_of_prime {m : ℕ} (hodd : Odd m) (hm2 : (m - 2).Prime) :
    Goldbach.repCount m = 2 := by
  have hne : 2 ≠ m - 2 := by
    rcases hodd with ⟨k, rfl⟩
    omega
  have hset : (Goldbach.primesFinset m : Set ℕ) = ({2, m - 2} : Finset ℕ) := by
    rw [coe_primesFinset, primes_eq_pair_of_odd_of_prime hodd hm2]
    simp
  rw [repCount_def, Finset.coe_inj.mp hset, Finset.card_pair hne]

/-- For odd `m` with `m - 2` composite or `< 2`, `Goldbach.repCount m = 0`. -/
theorem repCount_eq_zero_of_odd_of_not_prime {m : ℕ} (hodd : Odd m) (hm2 : ¬ (m - 2).Prime) :
    Goldbach.repCount m = 0 :=
  repCount_eq_zero_iff.mpr (primes_eq_empty_of_odd_of_not_prime hodd hm2)

/-- Helper converting a `Finset` evaluation of `primesFinset` to `Goldbach.primes`. -/
private lemma primes_eq_of_primesFinset_eq {m : ℕ} {s : Finset ℕ}
    (hs : Goldbach.primesFinset m = s) : Goldbach.primes m = (s : Set ℕ) := by
  rw [← coe_primesFinset, hs]

/-- Benchmark evaluation: `Goldbach.primes 4 = {2}` (`4 = 2 + 2`). -/
theorem primes_four : Goldbach.primes 4 = {2} := by
  simpa using primes_eq_of_primesFinset_eq (m := 4) (s := {2}) (by decide)

/-- Benchmark evaluation: `Goldbach.primes 6 = {3}` (`6 = 3 + 3`). -/
theorem primes_six : Goldbach.primes 6 = {3} := by
  simpa using primes_eq_of_primesFinset_eq (m := 6) (s := {3}) (by decide)

/-- Benchmark evaluation: `Goldbach.primes 8 = {3, 5}` (`8 = 3 + 5 = 5 + 3`). -/
theorem primes_eight : Goldbach.primes 8 = {3, 5} := by
  simpa using primes_eq_of_primesFinset_eq (m := 8) (s := {3, 5}) (by decide)

/-- Benchmark evaluation: `Goldbach.primes 10 = {3, 5, 7}` (`10 = 3 + 7 = 5 + 5 = 7 + 3`). -/
theorem primes_ten : Goldbach.primes 10 = {3, 5, 7} := by
  simpa using primes_eq_of_primesFinset_eq (m := 10) (s := {3, 5, 7}) (by decide)

/-- Odd negative benchmark: `Goldbach.primes 11 = ∅` (since `11 - 2 = 9 = 3 ^ 2` is composite). -/
theorem primes_eleven : Goldbach.primes 11 = ∅ :=
  primes_eq_empty_of_odd_of_not_prime ⟨5, rfl⟩ (by norm_num)

@[simp]
theorem repCount_four : Goldbach.repCount 4 = 1 := by decide

@[simp]
theorem repCount_six : Goldbach.repCount 6 = 1 := by decide

@[simp]
theorem repCount_eight : Goldbach.repCount 8 = 2 := by decide

@[simp]
theorem repCount_ten : Goldbach.repCount 10 = 3 := by decide

@[simp]
theorem repCount_eleven : Goldbach.repCount 11 = 0 := by decide

/-! ### 3. Two-Prime Sums, Exception Sets, and Odd Non-Sums -/

/-- A natural number `m` is a **sum of two primes** if `m = p + q` for some primes `p, q : ℕ`. -/
def IsSumOfTwoPrimes (m : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + q

/-- Definitional equality for `Goldbach.IsSumOfTwoPrimes`. -/
lemma isSumOfTwoPrimes_def (m : ℕ) :
    Goldbach.IsSumOfTwoPrimes m = (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + q) := by rfl

/-- Unfolding characterization of `PaperLib.Goldbach.IsSumOfTwoPrimes`. -/
@[grind =]
theorem isSumOfTwoPrimes_iff {m : ℕ} :
    Goldbach.IsSumOfTwoPrimes m ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + q := Iff.rfl

/-- `Goldbach.primes m` is nonempty if and only if `m` is a sum of two primes. -/
theorem primes_nonempty_iff_isSumOfTwoPrimes {m : ℕ} :
    (Goldbach.primes m).Nonempty ↔ Goldbach.IsSumOfTwoPrimes m := by
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨p, q, hp, hq, hm⟩ ↦ ⟨p, mem_primes_of_prime_of_add_eq hp hq hm⟩⟩
  rcases mem_primes_iff_exists_prime_add.mp hp with ⟨hp_prime, q, hq_prime, hm⟩
  exact ⟨p, q, hp_prime, hq_prime, hm⟩

/-- `Goldbach.primes m = ∅` if and only if `m` is not a sum of two primes. -/
theorem primes_eq_empty_iff_not_isSumOfTwoPrimes {m : ℕ} :
    Goldbach.primes m = ∅ ↔ ¬ Goldbach.IsSumOfTwoPrimes m := by
  rw [← Set.not_nonempty_iff_eq_empty, primes_nonempty_iff_isSumOfTwoPrimes]

/-- `0 < Goldbach.repCount m` if and only if `m` is a sum of two primes. -/
theorem repCount_pos_iff_isSumOfTwoPrimes {m : ℕ} :
    0 < Goldbach.repCount m ↔ Goldbach.IsSumOfTwoPrimes m :=
  repCount_pos_iff.trans primes_nonempty_iff_isSumOfTwoPrimes

/-- `Goldbach.repCount m = 0` if and only if `m` is not a sum of two primes. -/
theorem repCount_eq_zero_iff_not_isSumOfTwoPrimes {m : ℕ} :
    Goldbach.repCount m = 0 ↔ ¬ Goldbach.IsSumOfTwoPrimes m :=
  repCount_eq_zero_iff.trans primes_eq_empty_iff_not_isSumOfTwoPrimes

/-- Every sum of two primes satisfies `4 ≤ m`. -/
theorem four_le_of_isSumOfTwoPrimes {m : ℕ} (hm : Goldbach.IsSumOfTwoPrimes m) : 4 ≤ m := by
  obtain ⟨p, hp⟩ := primes_nonempty_iff_isSumOfTwoPrimes.mpr hm
  exact four_le_of_mem_primes hp

/-- No natural number `m ≤ 3` is a sum of two primes. -/
theorem not_isSumOfTwoPrimes_of_le_three {m : ℕ} (hm : m ≤ 3) :
    ¬ Goldbach.IsSumOfTwoPrimes m :=
  primes_eq_empty_iff_not_isSumOfTwoPrimes.mp (primes_eq_empty_of_le_three hm)

/-- An odd natural number `m` is a sum of two primes if and only if `m - 2` is prime. -/
theorem isSumOfTwoPrimes_iff_prime_sub_two_of_odd {m : ℕ} (hodd : Odd m) :
    Goldbach.IsSumOfTwoPrimes m ↔ (m - 2).Prime := by
  rw [← primes_nonempty_iff_isSumOfTwoPrimes]
  by_cases hm2 : (m - 2).Prime
  · rw [primes_eq_pair_of_odd_of_prime hodd hm2]; simp [hm2]
  · rw [primes_eq_empty_of_odd_of_not_prime hodd hm2]; simp [hm2]

/-- The **Goldbach exception set** `Goldbach.exceptions` consists of all even natural numbers
`m ≥ 6` whose Goldbach prime set `Goldbach.primes m` is empty (note `m = 4 = 2 + 2` is already
unconditionally representable). -/
def exceptions : Set ℕ := {m : ℕ | Even m ∧ 6 ≤ m ∧ Goldbach.primes m = ∅}

/-- Definitional equality for `Goldbach.exceptions`. -/
lemma exceptions_def :
    Goldbach.exceptions = {m : ℕ | Even m ∧ 6 ≤ m ∧ Goldbach.primes m = ∅} := by rfl

/-- Membership characterization for `PaperLib.Goldbach.exceptions`. -/
@[grind =]
theorem mem_exceptions_iff {m : ℕ} :
    m ∈ Goldbach.exceptions ↔ Even m ∧ 6 ≤ m ∧ Goldbach.primes m = ∅ := Iff.rfl

/-- Characterization of `Goldbach.exceptions` via `Goldbach.IsSumOfTwoPrimes`. -/
theorem mem_exceptions_iff_not_isSumOfTwoPrimes {m : ℕ} :
    m ∈ Goldbach.exceptions ↔ Even m ∧ 6 ≤ m ∧ ¬ Goldbach.IsSumOfTwoPrimes m := by
  rw [mem_exceptions_iff, primes_eq_empty_iff_not_isSumOfTwoPrimes]

/-- Numbers strictly below `6` never belong to `Goldbach.exceptions`. -/
theorem notMem_exceptions_of_lt_six {m : ℕ} (hm : m < 6) : m ∉ Goldbach.exceptions := by
  rw [mem_exceptions_iff]
  omega

/-- `6` is not a Goldbach exception (`6 = 3 + 3`). -/
theorem six_notMem_exceptions : 6 ∉ Goldbach.exceptions := by
  rw [mem_exceptions_iff, ← repCount_eq_zero_iff]; simp

/-- `8` is not a Goldbach exception (`8 = 3 + 5`). -/
theorem eight_notMem_exceptions : 8 ∉ Goldbach.exceptions := by
  rw [mem_exceptions_iff, ← repCount_eq_zero_iff]; simp

/-- `10` is not a Goldbach exception (`10 = 3 + 7 = 5 + 5`). -/
theorem ten_notMem_exceptions : 10 ∉ Goldbach.exceptions := by
  rw [mem_exceptions_iff, ← repCount_eq_zero_iff]; simp

/-- Positive witness: `4 = 2 + 2` is a sum of two primes. -/
theorem isSumOfTwoPrimes_four : Goldbach.IsSumOfTwoPrimes 4 :=
  primes_nonempty_iff_isSumOfTwoPrimes.mp (by rw [primes_four]; simp)

/-- Positive odd witness: `5 = 2 + 3` is a sum of two primes. -/
theorem isSumOfTwoPrimes_five : Goldbach.IsSumOfTwoPrimes 5 :=
  ⟨2, 3, Nat.prime_two, Nat.prime_three, rfl⟩

/-- Positive witness: `6 = 3 + 3` is a sum of two primes. -/
theorem isSumOfTwoPrimes_six : Goldbach.IsSumOfTwoPrimes 6 :=
  primes_nonempty_iff_isSumOfTwoPrimes.mp (by rw [primes_six]; simp)

/-- Positive odd witness: `7 = 2 + 5` is a sum of two primes. -/
theorem isSumOfTwoPrimes_seven : Goldbach.IsSumOfTwoPrimes 7 :=
  (isSumOfTwoPrimes_iff_prime_sub_two_of_odd ⟨3, rfl⟩).mpr (by norm_num)

/-- Positive witness: `8 = 3 + 5` is a sum of two primes. -/
theorem isSumOfTwoPrimes_eight : Goldbach.IsSumOfTwoPrimes 8 :=
  primes_nonempty_iff_isSumOfTwoPrimes.mp (by rw [primes_eight]; simp)

/-- Positive witness: `10 = 3 + 7` is a sum of two primes. -/
theorem isSumOfTwoPrimes_ten : Goldbach.IsSumOfTwoPrimes 10 :=
  primes_nonempty_iff_isSumOfTwoPrimes.mp (by rw [primes_ten]; simp)

/-- Negative witness: `11` is the smallest odd integer `≥ 5` that is not a sum of two primes
(since `11 - 2 = 9 = 3 ^ 2`). -/
theorem not_isSumOfTwoPrimes_eleven : ¬ Goldbach.IsSumOfTwoPrimes 11 :=
  primes_eq_empty_iff_not_isSumOfTwoPrimes.mp primes_eleven

/-- Every term of the arithmetic progression `27 + 30 * k` is odd. -/
theorem odd_twenty_seven_add_thirty_mul (k : ℕ) : Odd (27 + 30 * k) :=
  ⟨13 + 15 * k, by omega⟩

/-- Every term of the arithmetic progression `27 + 30 * k` is composite (`3` divides
`27 + 30 * k > 3`). -/
theorem not_prime_twenty_seven_add_thirty_mul (k : ℕ) : ¬ (27 + 30 * k).Prime := by
  intro hp
  have hdvd : 3 ∣ 27 + 30 * k := ⟨9 + 10 * k, by omega⟩
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | heq <;> omega

/-- Every term of the arithmetic progression `27 + 30 * k` fails to be a sum of two primes, since
`(27 + 30 * k) - 2 = 25 + 30 * k = 5 * (5 + 6 * k)` is composite. -/
theorem not_isSumOfTwoPrimes_twenty_seven_add_thirty_mul (k : ℕ) :
    ¬ Goldbach.IsSumOfTwoPrimes (27 + 30 * k) := by
  rw [isSumOfTwoPrimes_iff_prime_sub_two_of_odd (odd_twenty_seven_add_thirty_mul k)]
  intro hp
  have hdvd : 5 ∣ 27 + 30 * k - 2 := ⟨5 + 6 * k, by omega⟩
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | heq <;> omega

/-- Negative composite odd witness: `27` is neither prime nor a sum of two primes. -/
theorem not_isSumOfTwoPrimes_twenty_seven : ¬ Goldbach.IsSumOfTwoPrimes 27 := by
  simpa using not_isSumOfTwoPrimes_twenty_seven_add_thirty_mul 0

/-- There are infinitely many odd composite natural numbers that are not the sum of two primes
(hence not the sum of one or two primes). -/
theorem infinite_odd_not_prime_and_not_isSumOfTwoPrimes :
    {n : ℕ | Odd n ∧ ¬ n.Prime ∧ ¬ Goldbach.IsSumOfTwoPrimes n}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 27 + 30 * k)
    (fun a b hab ↦ by dsimp at hab; omega) fun k ↦ ?_
  exact ⟨odd_twenty_seven_add_thirty_mul k, not_prime_twenty_seven_add_thirty_mul k,
    not_isSumOfTwoPrimes_twenty_seven_add_thirty_mul k⟩

/-- There are infinitely many odd natural numbers that are not representable as the sum of two
primes. -/
theorem infinite_odd_not_isSumOfTwoPrimes :
    {n : ℕ | Odd n ∧ ¬ Goldbach.IsSumOfTwoPrimes n}.Infinite := by
  refine infinite_odd_not_prime_and_not_isSumOfTwoPrimes.mono ?_
  rintro n ⟨hodd, -, hns⟩
  exact ⟨hodd, hns⟩

/-- Unconditional sharpness at `m = 4`: `4 = 2 + 2` has no representation as a sum of two odd
primes. -/
theorem not_exists_odd_primes_four :
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ 4 = p + q := by
  rintro ⟨p, q, hp, hq, ⟨a, rfl⟩, ⟨b, rfl⟩, hsum⟩
  have ha : 1 ≤ a := by have := hp.two_le; omega
  have hb : 1 ≤ b := by have := hq.two_le; omega
  omega

/-- Unconditional sharpness for ternary sums: no natural number `n ≤ 5` is a sum of three primes
(since every prime is at least `2`). -/
theorem not_exists_three_primes_of_le_five {n : ℕ} (hn : n ≤ 5) :
    ¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ n = p + q + r := by
  rintro ⟨p, q, r, hp, hq, hr, rfl⟩
  have h1 := hp.two_le
  have h2 := hq.two_le
  have h3 := hr.two_le
  omega

/-- Unconditional sharpness for odd ternary sums: no natural number `n ≤ 8` is a sum of three odd
primes (in particular, `7 = 2 + 2 + 3` has no odd-prime ternary decomposition). -/
theorem not_exists_three_odd_primes_of_le_eight {n : ℕ} (hn : n ≤ 8) :
    ¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ Odd p ∧ Odd q ∧ Odd r ∧ n = p + q + r := by
  rintro ⟨p, q, r, hp, hq, hr, ⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩, rfl⟩
  have ha : 1 ≤ a := by have := hp.two_le; omega
  have hb : 1 ≤ b := by have := hq.two_le; omega
  have hc : 1 ≤ c := by have := hr.two_le; omega
  omega

end Goldbach

/-! ### 4. The Strong Goldbach Conjecture and Conditional Consequences -/

/-- The **Strong Goldbach Conjecture** (Christian Goldbach, letter to Leonhard Euler, June 7,
1742; Euler's prime formulation, June 30, 1742): every even natural number strictly greater than
`2` is the sum of two prime numbers. -/
def GoldbachConjecture : Prop :=
  ∀ m : ℕ, Even m → 2 < m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + q

/-- Definitional equality for `GoldbachConjecture`. -/
lemma goldbachConjecture_def :
    GoldbachConjecture =
      (∀ m : ℕ, Even m → 2 < m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + q) :=
  by rfl

/-- Unfolding characterization of `PaperLib.GoldbachConjecture`. -/
@[grind =]
theorem goldbachConjecture_iff :
    GoldbachConjecture ↔
      ∀ m : ℕ, Even m → 2 < m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + q :=
  Iff.rfl

/-- Six-way equivalence for `PaperLib.GoldbachConjecture`:
1. `GoldbachConjecture` (`∀ m, Even m → 2 < m → ∃ p q, p.Prime ∧ q.Prime ∧ m = p + q`);
2. Nonemptiness of `Goldbach.primes m` for all even `m > 2`;
3. Nonemptiness of `Goldbach.primes m` for all even `m ≥ 6` (since `m = 4 = 2 + 2` holds
   unconditionally);
4. `Goldbach.IsSumOfTwoPrimes m` for all even `m ≥ 6`;
5. Emptiness of the Goldbach exception set `Goldbach.exceptions = ∅`;
6. Positivity of `Goldbach.repCount m` for all even `m > 2`. -/
theorem goldbachConjecture_tfae :
    List.TFAE
      [ GoldbachConjecture,
        ∀ m : ℕ, Even m → 2 < m → (Goldbach.primes m).Nonempty,
        ∀ m : ℕ, Even m → 6 ≤ m → (Goldbach.primes m).Nonempty,
        ∀ m : ℕ, Even m → 6 ≤ m → Goldbach.IsSumOfTwoPrimes m,
        Goldbach.exceptions = ∅,
        ∀ m : ℕ, Even m → 2 < m → 0 < Goldbach.repCount m ] := by
  tfae_have 1 → 2 := by
    intro h m heven hm
    exact Goldbach.primes_nonempty_iff_isSumOfTwoPrimes.mpr (h m heven hm)
  tfae_have 2 → 3 := by
    intro h m heven h6
    exact h m heven (by omega)
  tfae_have 3 → 4 := by
    intro h m heven h6
    exact Goldbach.primes_nonempty_iff_isSumOfTwoPrimes.mp (h m heven h6)
  tfae_have 4 → 5 := by
    intro h
    rw [Set.eq_empty_iff_forall_notMem]
    intro m hm
    rw [Goldbach.mem_exceptions_iff_not_isSumOfTwoPrimes] at hm
    exact hm.2.2 (h m hm.1 hm.2.1)
  tfae_have 5 → 3 := by
    intro h m heven h6
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hmem : m ∈ Goldbach.exceptions := ⟨heven, h6, hemp⟩
    rw [h] at hmem
    exact hmem
  tfae_have 3 → 2 := by
    intro h m heven hm
    by_cases h6 : 6 ≤ m
    · exact h m heven h6
    · rcases heven with ⟨k, rfl⟩
      have hm4 : k + k = 4 := by omega
      rw [hm4, Goldbach.primes_four]
      exact ⟨2, rfl⟩
  tfae_have 2 → 6 := by
    intro h m heven hm
    exact Goldbach.repCount_pos_iff.mpr (h m heven hm)
  tfae_have 6 → 1 := by
    intro h m heven hm
    exact Goldbach.repCount_pos_iff_isSumOfTwoPrimes.mp (h m heven hm)
  tfae_finish

/-- Equivalence of `GoldbachConjecture` with nonemptiness of `Goldbach.primes m` for all even
`m > 2`. -/
theorem goldbachConjecture_iff_primes_nonempty :
    GoldbachConjecture ↔ ∀ m : ℕ, Even m → 2 < m → (Goldbach.primes m).Nonempty :=
  goldbachConjecture_tfae.out 1 2

/-- Equivalence of `GoldbachConjecture` with nonemptiness of `Goldbach.primes m` for all even
`m ≥ 6`. -/
theorem goldbachConjecture_iff_six_le_primes_nonempty :
    GoldbachConjecture ↔ ∀ m : ℕ, Even m → 6 ≤ m → (Goldbach.primes m).Nonempty :=
  goldbachConjecture_tfae.out 1 3

/-- Equivalence of `GoldbachConjecture` with `Goldbach.IsSumOfTwoPrimes m` for all even `m ≥ 6`. -/
theorem goldbachConjecture_iff_six_le_isSumOfTwoPrimes :
    GoldbachConjecture ↔ ∀ m : ℕ, Even m → 6 ≤ m → Goldbach.IsSumOfTwoPrimes m :=
  goldbachConjecture_tfae.out 1 4

/-- Equivalence of `GoldbachConjecture` with emptiness of `Goldbach.exceptions`. -/
theorem goldbachConjecture_iff_exceptions_eq_empty :
    GoldbachConjecture ↔ Goldbach.exceptions = ∅ :=
  goldbachConjecture_tfae.out 1 5

/-- Equivalence of `GoldbachConjecture` with positivity of `Goldbach.repCount m` for all even
`m > 2`. -/
theorem goldbachConjecture_iff_repCount_pos :
    GoldbachConjecture ↔ ∀ m : ℕ, Even m → 2 < m → 0 < Goldbach.repCount m :=
  goldbachConjecture_tfae.out 1 6

/-- Under `GoldbachConjecture`, every even natural number `m > 2` is a sum of two primes. -/
theorem GoldbachConjecture.isSumOfTwoPrimes (h : GoldbachConjecture) {m : ℕ}
    (heven : Even m) (hm : 2 < m) : Goldbach.IsSumOfTwoPrimes m :=
  h m heven hm

/-- Under `GoldbachConjecture`, `Goldbach.primes m` is nonempty for every even `m > 2`. -/
theorem GoldbachConjecture.primes_nonempty (h : GoldbachConjecture) {m : ℕ}
    (heven : Even m) (hm : 2 < m) : (Goldbach.primes m).Nonempty :=
  goldbachConjecture_iff_primes_nonempty.mp h m heven hm

/-- Under `GoldbachConjecture`, `0 < Goldbach.repCount m` for every even `m > 2`. -/
theorem GoldbachConjecture.repCount_pos (h : GoldbachConjecture) {m : ℕ}
    (heven : Even m) (hm : 2 < m) : 0 < Goldbach.repCount m :=
  goldbachConjecture_iff_repCount_pos.mp h m heven hm

/-- Under `GoldbachConjecture`, `0 < Goldbach.unorderedRepCount m` for every even `m > 2`. -/
theorem GoldbachConjecture.unorderedRepCount_pos (h : GoldbachConjecture) {m : ℕ}
    (heven : Even m) (hm : 2 < m) : 0 < Goldbach.unorderedRepCount m :=
  Goldbach.unorderedRepCount_pos_iff.mpr (h.repCount_pos heven hm)

/-- Under `GoldbachConjecture`, every even natural number `m ≥ 6` can be written as `m = p + q`
with `p, q` odd primes satisfying `p ≤ q`. -/
theorem GoldbachConjecture.exists_odd_primes_le (h : GoldbachConjecture) {m : ℕ}
    (heven : Even m) (h6 : 6 ≤ m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≤ q ∧ m = p + q := by
  obtain ⟨p, hp⟩ := h.primes_nonempty heven (by omega)
  have hsub : m - p ∈ Goldbach.primes m := Goldbach.sub_mem_primes_of_mem hp
  have hp_odd : Odd p := Goldbach.odd_of_mem_primes heven h6 hp
  have hq_odd : Odd (m - p) := Goldbach.odd_of_mem_primes heven h6 hsub
  have hsum : m = p + (m - p) := (Goldbach.add_sub_of_mem_primes hp).symm
  rcases le_total p (m - p) with hle | hle
  · exact ⟨p, m - p, hp.1, hp.2, hp_odd, hq_odd, hle, hsum⟩
  · exact ⟨m - p, p, hp.2, hp.1, hq_odd, hp_odd, hle, by omega⟩

/-- Shifted Goldbach decomposition under `GoldbachConjecture`: if `m ≥ 6` is even and
`p ∈ Goldbach.primes m`, then `p + 3` is itself the sum of two odd primes `q₁ ≤ q₂`. -/
theorem GoldbachConjecture.exists_odd_primes_le_add_three_of_mem_primes (h : GoldbachConjecture)
    {m p : ℕ} (heven : Even m) (h6 : 6 ≤ m) (hp : p ∈ Goldbach.primes m) :
    ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ Odd q₁ ∧ Odd q₂ ∧ q₁ ≤ q₂ ∧ p + 3 = q₁ + q₂ := by
  obtain ⟨hev3, h6_3⟩ := Goldbach.even_add_three_of_mem_primes heven h6 hp
  exact h.exists_odd_primes_le hev3 h6_3

/-- **Euler's Conditional Ternary Goldbach Deduction (1742)**: assuming `GoldbachConjecture`,
every natural number `n > 5` is the sum of three prime numbers (`n - 2` is even and `> 2` when `n`
is even, while `n - 3` is even and `> 2` when `n` is odd). -/
theorem GoldbachConjecture.exists_three_primes_of_five_lt (h : GoldbachConjecture) {n : ℕ}
    (hn : 5 < n) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ n = p + q + r := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hev : Even (k + k - 2) := ⟨k - 1, by omega⟩
    obtain ⟨p, q, hp, hq, hsum⟩ := h (k + k - 2) hev (by omega)
    exact ⟨p, q, 2, hp, hq, Nat.prime_two, by omega⟩
  · have hev : Even (2 * k + 1 - 3) := ⟨k - 1, by omega⟩
    obtain ⟨p, q, hp, hq, hsum⟩ := h (2 * k + 1 - 3) hev (by omega)
    exact ⟨p, q, 3, hp, hq, Nat.prime_three, by omega⟩

/-- Odd ternary refinement under `GoldbachConjecture`: every odd natural number `n ≥ 9` is the sum
of three **odd** prime numbers. -/
theorem GoldbachConjecture.exists_three_odd_primes_of_odd_of_nine_le (h : GoldbachConjecture)
    {n : ℕ} (hodd : Odd n) (h9 : 9 ≤ n) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ Odd p ∧ Odd q ∧ Odd r ∧ n = p + q + r := by
  rcases hodd with ⟨k, rfl⟩
  have hev : Even (2 * k + 1 - 3) := ⟨k - 1, by omega⟩
  obtain ⟨p, q, hp, hq, hp_odd, hq_odd, -, hsum⟩ :=
    h.exists_odd_primes_le hev (by omega)
  exact ⟨p, q, 3, hp, hq, Nat.prime_three, hp_odd, hq_odd, ⟨1, rfl⟩, by omega⟩

end PaperLib
