module

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import PaperLib.RingTheory.HabiroRing.QAnalogue

import Mathlib.Tactic.FieldSimp

/-!
# Lucastorials and Lucasnomial (Fibonomial) Coefficients

This file develops Lucastorials `lucasFactorial p q n = ∏ i ∈ Icc 1 n, lucasU p q i` and
Lucasnomial (generalized Fibonomial) coefficients over commutative semirings, commutative rings,
ordered rings, and fields on top of `LinearRecurrence.lucasU` and `QAnalogue`.

We provide:
* `LinearRecurrence.lucasFactorial`: the Lucastorial `{n}_{p,q}!`, with product representations,
  ring-homomorphism functoriality, positivity over ordered rings for `0 < p` and `q ≤ 0`, and its
  evaluation `α ^ (n.choose 2) * QAnalogue.qFactorial (β / α) n` when `p = α + β`, `q = α * β`.
* `LinearRecurrence.lucasBinomRoots`: the division-free polynomial Lucasnomial coefficient defined
  recursively by the `(α, β)`-Pascal recurrence over any commutative semiring `R`, satisfying both
  symmetric Pascal recurrences, symmetry under `k ↔ n - k`, the denominator-free factorial identity
  `C n k * ({k}! * {n - k}!) = {n}!`, absorption, and the `QAnalogue.qBinom` bridge.
* `LinearRecurrence.lucasBinom`: the field-valued Lucasnomial ratio
  `{n}_{p,q}! / ({k}_{p,q}! * {n - k}_{p,q}!)` (`0` for `n < k`), together with symmetry,
  absorption, and the `(α, β)`-Pascal recurrences under nonvanishing denominators.

## Main declarations

* `LinearRecurrence.lucasFactorial`, `LinearRecurrence.lucasU_eq_sum_pow_mul_pow`,
  `LinearRecurrence.lucasU_eq_pow_mul_qInt`,
  `LinearRecurrence.lucasFactorial_eq_pow_mul_qFactorial`.
* `LinearRecurrence.lucasBinomRoots`, `LinearRecurrence.lucasBinomRoots_succ_succ`,
  `LinearRecurrence.lucasBinomRoots_succ_succ'`, `LinearRecurrence.lucasBinomRoots_symm`,
  `LinearRecurrence.lucasBinomRoots_sub_self`,
  `LinearRecurrence.lucasBinomRoots_mul_lucasFactorial`,
  `LinearRecurrence.lucasBinomRoots_succ_mul_lucasU`,
  `LinearRecurrence.lucasBinomRoots_eq_pow_mul_qBinom`.
* `LinearRecurrence.lucasBinom`, `LinearRecurrence.lucasBinom_eq_lucasBinomRoots`,
  `LinearRecurrence.lucasBinom_succ_succ`, `LinearRecurrence.lucasBinom_succ_succ'`,
  `LinearRecurrence.lucasBinom_succ_mul_lucasU`.

## References

* Ronald Orozco López, *Lucas-Pantograph Type Exponential, Trigonometric, and Hyperbolic
  Functions*, arXiv:2601.15272 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace LinearRecurrence

/-! ### 1. Lucastorials and Symmetric-Root Sums -/

section LucasFactorial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The Lucastorial `{n}_{p,q}! = ∏ i ∈ [1, n], lucasU p q i` over a commutative ring `R`,
defined recursively by `{0}! = 1` and `{n + 1}! = {n}! * lucasU p q (n + 1)`. -/
def lucasFactorial (p q : R) : ℕ → R
  | 0 => 1
  | n + 1 => lucasFactorial p q n * lucasU p q (n + 1)

/-- Base case `lucasFactorial p q 0 = 1`. -/
@[simp, grind =]
theorem lucasFactorial_zero (p q : R) : lucasFactorial p q 0 = 1 := by
  unfold lucasFactorial
  rfl

/-- Step recurrence `lucasFactorial p q (n + 1) = lucasFactorial p q n * lucasU p q (n + 1)`. -/
@[grind =]
theorem lucasFactorial_succ (p q : R) (n : ℕ) :
    lucasFactorial p q (n + 1) = lucasFactorial p q n * lucasU p q (n + 1) := by
  conv_lhs => unfold lucasFactorial

/-- Explicit structural unfolding of `LinearRecurrence.lucasFactorial`. -/
theorem lucasFactorial_def (p q : R) (n : ℕ) :
    lucasFactorial p q n = match n with
      | 0 => 1
      | n + 1 => lucasFactorial p q n * lucasU p q (n + 1) := by
  cases n with
  | zero => exact lucasFactorial_zero p q
  | succ n => exact lucasFactorial_succ p q n

/-- Evaluation `lucasFactorial p q 1 = 1`. -/
@[simp, grind =]
theorem lucasFactorial_one (p q : R) : lucasFactorial p q 1 = 1 := by
  simp [lucasFactorial_succ]

/-- Product representation `lucasFactorial p q n = ∏ i ∈ Finset.range n, lucasU p q (i + 1)`. -/
theorem lucasFactorial_eq_prod_range (p q : R) (n : ℕ) :
    lucasFactorial p q n = ∏ i ∈ Finset.range n, lucasU p q (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [lucasFactorial_succ, ih, Finset.prod_range_succ]

/-- Product representation `lucasFactorial p q n = ∏ i ∈ Finset.Icc 1 n, lucasU p q i`. -/
theorem lucasFactorial_eq_prod_Icc (p q : R) (n : ℕ) :
    lucasFactorial p q n = ∏ i ∈ Finset.Icc 1 n, lucasU p q i := by
  induction n with
  | zero => simp
  | succ n ih => rw [lucasFactorial_succ, ih, Finset.prod_Icc_succ_top (Nat.succ_pos n)]

/-- Functoriality of `LinearRecurrence.lucasFactorial` under ring homomorphisms. -/
theorem map_lucasFactorial (f : R →+* S) (p q : R) (n : ℕ) :
    f (lucasFactorial p q n) = lucasFactorial (f p) (f q) n := by
  have hU : ∀ k, f (lucasU p q k) = lucasU (f p) (f q) k := fun k ↦ by
    induction k using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more k ih0 ih1 =>
      simp only [lucasU_add_two, map_sub, map_mul, ih0, ih1]
  induction n with
  | zero => simp
  | succ n ih => simp [lucasFactorial_succ, ih, hU]

/-- Nonvanishing of `lucasFactorial p q n` when every positive-index Lucas term up to `n` is
nonzero in an integral domain `R`. -/
theorem lucasFactorial_ne_zero [IsDomain R] {p q : R} {n : ℕ}
    (hreg : ∀ m, 1 ≤ m → m ≤ n → lucasU p q m ≠ 0) :
    lucasFactorial p q n ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lucasFactorial_succ]
    exact mul_ne_zero (ih fun m hm1 hmn ↦ hreg m hm1 (le_trans hmn (Nat.le_succ n)))
      (hreg (n + 1) (Nat.succ_pos n) le_rfl)

/-- Symmetric-root homogeneous polynomial expansion of `lucasU (α + β) (α * β)`:
for all `α, β : R` and `n : ℕ`,
`lucasU (α + β) (α * β) n = ∑ j ∈ Finset.range n, α ^ (n - 1 - j) * β ^ j`. -/
theorem lucasU_eq_sum_pow_mul_pow (α β : R) (n : ℕ) :
    lucasU (α + β) (α * β) n = ∑ j ∈ Finset.range n, α ^ (n - 1 - j) * β ^ j := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [lucasU_add_two, ih0, ih1]
    have hsplit1 :
        α * ∑ j ∈ Finset.range (n + 1), α ^ (n - j) * β ^ j =
          ∑ j ∈ Finset.range (n + 1), α ^ (n + 1 - j) * β ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hsub : n + 1 - j = (n - j) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    have hsplit2 :
        β * ∑ j ∈ Finset.range (n + 1), α ^ (n - j) * β ^ j =
          ∑ j ∈ Finset.range n, α ^ (n - j) * β ^ (j + 1) + β ^ (n + 1) := by
      rw [Finset.mul_sum, Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, one_mul]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ]
        ring
      · rw [← pow_succ']
    have hmul :
        α * β * ∑ j ∈ Finset.range n, α ^ (n - 1 - j) * β ^ j =
          ∑ j ∈ Finset.range n, α ^ (n - j) * β ^ (j + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rcases n with _ | n'
      · exact absurd hj (Nat.not_lt_zero j)
      · have hsub : n' + 1 - j = (n' - j) + 1 := by omega
        have hsub0 : n' + 1 - 1 - j = n' - j := by omega
        rw [hsub0, hsub, pow_succ, pow_succ]
        ring
    have hrhs :
        ∑ j ∈ Finset.range (n + 2), α ^ (n + 2 - 1 - j) * β ^ j =
          ∑ j ∈ Finset.range (n + 1), α ^ (n + 1 - j) * β ^ j + β ^ (n + 1) := by
      rw [Finset.sum_range_succ]
      have h0 : n + 2 - 1 - (n + 1) = 0 := by omega
      rw [h0, pow_zero, one_mul]
      congr 1
    calc
      (α + β) * ∑ j ∈ Finset.range (n + 1), α ^ (n + 1 - 1 - j) * β ^ j -
          α * β * ∑ j ∈ Finset.range n, α ^ (n - 1 - j) * β ^ j
        = α * ∑ j ∈ Finset.range (n + 1), α ^ (n - j) * β ^ j +
            β * ∑ j ∈ Finset.range (n + 1), α ^ (n - j) * β ^ j -
            ∑ j ∈ Finset.range n, α ^ (n - j) * β ^ (j + 1) := by
          simp only [Nat.add_sub_cancel]
          rw [hmul, add_mul]
      _ = ∑ j ∈ Finset.range (n + 1), α ^ (n + 1 - j) * β ^ j + β ^ (n + 1) := by
          rw [hsplit1, hsplit2]
          ring
      _ = ∑ j ∈ Finset.range (n + 2), α ^ (n + 2 - 1 - j) * β ^ j := hrhs.symm

/-- Splitting identity for `lucasU (α + β) (α * β)`: for `k ≤ n`,
`lucasU (α + β) (α * β) (n + 1) = α ^ (k + 1) * lucasU (α + β) (α * β) (n - k) +
β ^ (n - k) * lucasU (α + β) (α * β) (k + 1)`. -/
theorem lucasU_succ_split (α β : R) {n k : ℕ} (hkn : k ≤ n) :
    lucasU (α + β) (α * β) (n + 1) =
      α ^ (k + 1) * lucasU (α + β) (α * β) (n - k) +
        β ^ (n - k) * lucasU (α + β) (α * β) (k + 1) := by
  rw [lucasU_eq_sum_pow_mul_pow, lucasU_eq_sum_pow_mul_pow, lucasU_eq_sum_pow_mul_pow]
  have hsplit : n + 1 = (n - k) + (k + 1) := by omega
  rw [Finset.mul_sum, Finset.mul_sum]
  have h1 :
      ∑ j ∈ Finset.range (n - k), α ^ (k + 1) * (α ^ (n - k - 1 - j) * β ^ j) =
        ∑ j ∈ Finset.range (n - k), α ^ (n - j) * β ^ j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hexp : k + 1 + (n - k - 1 - j) = n - j := by omega
    rw [← mul_assoc, ← pow_add, hexp]
  have h2 :
      ∑ j ∈ Finset.range (k + 1), β ^ (n - k) * (α ^ (k + 1 - 1 - j) * β ^ j) =
        ∑ j ∈ Finset.range (k + 1), α ^ (n - ((n - k) + j)) * β ^ ((n - k) + j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hexp : k + 1 - 1 - j = n - ((n - k) + j) := by omega
    rw [hexp, pow_add]
    ring
  rw [h1, h2]
  have hrange :
      ∑ j ∈ Finset.range (n + 1), α ^ (n + 1 - 1 - j) * β ^ j =
        ∑ j ∈ Finset.range (n - k), α ^ (n - j) * β ^ j +
          ∑ j ∈ Finset.range (k + 1), α ^ (n - ((n - k) + j)) * β ^ ((n - k) + j) := by
    rw [hsplit, Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show n - k + (k + 1) - 1 - j = n - j by omega]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show n - k + (k + 1) - 1 - (n - k + j) = n - (n - k + j) by omega]
  exact hrange

/-- Recursion `lucasU (α + β) (α * β) (m + 1) = α * lucasU (α + β) (α * β) m + β ^ m` in any
commutative ring `R`. -/
theorem lucasU_succ_eq_mul_add_pow (α β : R) (m : ℕ) :
    lucasU (α + β) (α * β) (m + 1) = α * lucasU (α + β) (α * β) m + β ^ m := by
  cases m with
  | zero => simp
  | succ m =>
    have h := lucasU_succ_split α β (n := m + 1) (k := 0) (Nat.zero_le _)
    simpa only [Nat.zero_add, pow_one, Nat.sub_zero, lucasU_one, mul_one] using h

end LucasFactorial

section OrderedLucas

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Positivity of `lucasU p q n` in a strictly ordered commutative ring `R` for `0 < p`,
`q ≤ 0`, and `1 ≤ n`. -/
theorem lucasU_pos_of_pos_of_nonpos {p q : R} (hp : 0 < p) (hq : q ≤ 0) {n : ℕ} (hn : 1 ≤ n) :
    0 < lucasU p q n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using hp
  | more m ih0 ih1 =>
    rw [show m + 2 + 1 = (m + 1) + 2 by omega, lucasU_add_two]
    have h1 : 0 < lucasU p q (m + 1 + 1) := ih1 (by omega)
    have h0 : 0 ≤ lucasU p q (m + 1) := (ih0 (by omega)).le
    have hp1 : 0 < p * lucasU p q (m + 1 + 1) := mul_pos hp h1
    have hq0 : q * lucasU p q (m + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hq h0
    exact sub_pos.mpr (lt_of_le_of_lt hq0 hp1)

/-- Positivity of `lucasFactorial p q n` in a strictly ordered commutative ring `R` for `0 < p`
and `q ≤ 0`. -/
theorem lucasFactorial_pos_of_pos_of_nonpos {p q : R} (hp : 0 < p) (hq : q ≤ 0) (n : ℕ) :
    0 < lucasFactorial p q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lucasFactorial_succ]
    exact mul_pos ih (lucasU_pos_of_pos_of_nonpos hp hq (Nat.succ_pos n))

end OrderedLucas

section LucasFactorialField

variable {K : Type*} [Field K]

/-- Expression of `lucasU (α + β) (α * β) (n + 1)` as `α ^ n * QAnalogue.qInt (β / α) (n + 1)`
when `α ≠ 0` in a field `K`. -/
theorem lucasU_eq_pow_mul_qInt {α β : K} (hα : α ≠ 0) (n : ℕ) :
    lucasU (α + β) (α * β) (n + 1) = α ^ n * QAnalogue.qInt (β / α) (n + 1) := by
  rw [lucasU_eq_sum_pow_mul_pow, QAnalogue.qInt_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [Nat.add_sub_cancel, div_pow]
  have hjle : j ≤ n := Nat.lt_succ_iff.mp hj
  have hpow : α ^ n = α ^ (n - j) * α ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjle]
  rw [hpow]
  field_simp [hα]

/-- Expression of `lucasFactorial (α + β) (α * β) n` as
`α ^ (n.choose 2) * QAnalogue.qFactorial (β / α) n` when `α ≠ 0` in a field `K`. -/
theorem lucasFactorial_eq_pow_mul_qFactorial {α β : K} (hα : α ≠ 0) (n : ℕ) :
    lucasFactorial (α + β) (α * β) n = α ^ (n.choose 2) * QAnalogue.qFactorial (β / α) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lucasFactorial_succ, ih, lucasU_eq_pow_mul_qInt hα n, QAnalogue.qFactorial_succ]
    have hch : (n + 1).choose 2 = n.choose 2 + n := by
      simp [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [hch, pow_add]
    ring

end LucasFactorialField

/-! ### 2. Division-Free Symmetric-Root Lucasnomial Coefficients -/

section LucasBinomRoots

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- The division-free symmetric-root Lucasnomial coefficient `lucasBinomRoots α β n k` over a
commutative semiring `R`, defined recursively by the `(α, β)`-Pascal recurrence
`C (n + 1) (k + 1) = α ^ (k + 1) * C n (k + 1) + β ^ (n - k) * C n k`. -/
def lucasBinomRoots (α β : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => α ^ (k + 1) * lucasBinomRoots α β n (k + 1) +
      β ^ (n - k) * lucasBinomRoots α β n k

/-- Boundary value `lucasBinomRoots α β n 0 = 1`. -/
@[simp, grind =]
theorem lucasBinomRoots_zero_right (α β : R) (n : ℕ) : lucasBinomRoots α β n 0 = 1 := by
  cases n <;> unfold lucasBinomRoots <;> rfl

/-- Boundary value `lucasBinomRoots α β 0 (k + 1) = 0`. -/
@[grind =]
theorem lucasBinomRoots_zero_left_succ (α β : R) (k : ℕ) :
    lucasBinomRoots α β 0 (k + 1) = 0 := by
  unfold lucasBinomRoots
  rfl

/-- Primary Pascal recurrence for `lucasBinomRoots`:
`C (n + 1) (k + 1) = α ^ (k + 1) * C n (k + 1) + β ^ (n - k) * C n k`. -/
@[grind =]
theorem lucasBinomRoots_succ_succ (α β : R) (n k : ℕ) :
    lucasBinomRoots α β (n + 1) (k + 1) =
      α ^ (k + 1) * lucasBinomRoots α β n (k + 1) + β ^ (n - k) * lucasBinomRoots α β n k := by
  conv_lhs => unfold lucasBinomRoots

/-- Explicit structural unfolding of `LinearRecurrence.lucasBinomRoots`. -/
theorem lucasBinomRoots_def (α β : R) (n k : ℕ) :
    lucasBinomRoots α β n k =
      match n, k with
      | _, 0 => 1
      | 0, _ + 1 => 0
      | n + 1, k + 1 => α ^ (k + 1) * lucasBinomRoots α β n (k + 1) +
          β ^ (n - k) * lucasBinomRoots α β n k := by
  cases n with
  | zero =>
    cases k with
    | zero => exact lucasBinomRoots_zero_right α β 0
    | succ k => exact lucasBinomRoots_zero_left_succ α β k
  | succ n =>
    cases k with
    | zero => exact lucasBinomRoots_zero_right α β (n + 1)
    | succ k => exact lucasBinomRoots_succ_succ α β n k

/-- Vanishing of `lucasBinomRoots α β n k` for `n < k`. -/
@[simp, grind =]
theorem lucasBinomRoots_eq_zero_of_lt (α β : R) {n k : ℕ} (h : n < k) :
    lucasBinomRoots α β n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact absurd h (Nat.lt_irrefl 0)
    | succ k => exact lucasBinomRoots_zero_left_succ α β k
  | succ n ih =>
    cases k with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ k =>
      have hnk : n < k := Nat.lt_of_succ_lt_succ h
      rw [lucasBinomRoots_succ_succ, ih (Nat.lt_succ_of_lt hnk), ih hnk, mul_zero, mul_zero,
        add_zero]

/-- Diagonal evaluation `lucasBinomRoots α β n n = 1`. -/
@[simp, grind =]
theorem lucasBinomRoots_self (α β : R) (n : ℕ) : lucasBinomRoots α β n n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lucasBinomRoots_succ_succ, lucasBinomRoots_eq_zero_of_lt α β (Nat.lt_succ_self n),
      Nat.sub_self, pow_zero, one_mul, mul_zero, zero_add, ih]

/-- Evaluation `lucasBinomRoots α β n 1 = ∑ j ∈ Finset.range n, α ^ j * β ^ (n - 1 - j)`. -/
theorem lucasBinomRoots_one_right (α β : R) (n : ℕ) :
    lucasBinomRoots α β n 1 = ∑ j ∈ Finset.range n, α ^ j * β ^ (n - 1 - j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lucasBinomRoots_succ_succ, ih, lucasBinomRoots_zero_right, Nat.sub_zero, mul_one,
      Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, one_mul]
    refine congrArg (· + β ^ n) (Finset.sum_congr rfl fun j _ ↦ ?_)
    have hsub1 : n - (j + 1) = n - 1 - j := by omega
    rw [hsub1, pow_succ]
    ring

/-- Functoriality of `lucasBinomRoots` under semiring homomorphisms. -/
theorem map_lucasBinomRoots (f : R →+* S) (α β : R) (n k : ℕ) :
    f (lucasBinomRoots α β n k) = lucasBinomRoots (f α) (f β) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k => simp [lucasBinomRoots_succ_succ, ih]

/-- Dual Pascal recurrence for `lucasBinomRoots`:
`C (n + 1) (k + 1) = β ^ (k + 1) * C n (k + 1) + α ^ (n - k) * C n k`. -/
theorem lucasBinomRoots_succ_succ' (α β : R) (n k : ℕ) :
    lucasBinomRoots α β (n + 1) (k + 1) =
      β ^ (k + 1) * lucasBinomRoots α β n (k + 1) + α ^ (n - k) * lucasBinomRoots α β n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    rcases le_or_gt (n + 1) k with hge | hlt
    · rcases eq_or_lt_of_le hge with rfl | hgt
      · simp
      · have hgt1 : n + 1 < k + 1 := by omega
        have hgt2 : n + 2 < k + 1 := by omega
        rw [lucasBinomRoots_eq_zero_of_lt α β hgt2, lucasBinomRoots_eq_zero_of_lt α β hgt1,
          lucasBinomRoots_eq_zero_of_lt α β hgt, mul_zero, mul_zero, add_zero]
    · cases k with
      | zero =>
        rw [lucasBinomRoots_one_right, lucasBinomRoots_one_right, lucasBinomRoots_zero_right,
          Nat.sub_zero, mul_one, Finset.sum_range_succ, Finset.mul_sum]
        simp only [show n + 2 - 1 - (n + 1) = 0 by omega, pow_zero, mul_one]
        refine congrArg (· + α ^ (n + 1)) (Finset.sum_congr rfl fun j hj ↦ ?_)
        rw [Finset.mem_range] at hj
        have hsub1 : n + 2 - 1 - j = (n + 1 - 1 - j) + 1 := by omega
        rw [hsub1, pow_succ]
        ring
      | succ r =>
        have hexp1 : (r + 2) + (n - (r + 1)) = n + 1 := by omega
        have hexp2 : (n - r) + (r + 1) = n + 1 := by omega
        have hsub : n + 1 - (r + 1) = n - r := by omega
        have ha1 : α ^ (r + 2) * (α ^ (n - (r + 1)) * lucasBinomRoots α β n (r + 1)) =
            α ^ (n + 1) * lucasBinomRoots α β n (r + 1) := by
          rw [← mul_assoc, ← pow_add, hexp1]
        have hb1 : β ^ (n - r) * (β ^ (r + 1) * lucasBinomRoots α β n (r + 1)) =
            β ^ (n + 1) * lucasBinomRoots α β n (r + 1) := by
          rw [← mul_assoc, ← pow_add, hexp2]
        have hb2 : β ^ (r + 2) * (β ^ (n - (r + 1)) * lucasBinomRoots α β n (r + 1)) =
            β ^ (n + 1) * lucasBinomRoots α β n (r + 1) := by
          rw [← mul_assoc, ← pow_add, hexp1]
        have ha2 : α ^ (n - r) * (α ^ (r + 1) * lucasBinomRoots α β n (r + 1)) =
            α ^ (n + 1) * lucasBinomRoots α β n (r + 1) := by
          rw [← mul_assoc, ← pow_add, hexp2]
        calc
          lucasBinomRoots α β (n + 2) (r + 2)
            = α ^ (r + 2) * lucasBinomRoots α β (n + 1) (r + 2) +
                β ^ (n + 1 - (r + 1)) * lucasBinomRoots α β (n + 1) (r + 1) :=
              lucasBinomRoots_succ_succ α β (n + 1) (r + 1)
          _ = α ^ (r + 2) * (β ^ (r + 2) * lucasBinomRoots α β n (r + 2) +
                  α ^ (n - (r + 1)) * lucasBinomRoots α β n (r + 1)) +
                β ^ (n - r) * (β ^ (r + 1) * lucasBinomRoots α β n (r + 1) +
                  α ^ (n - r) * lucasBinomRoots α β n r) := by
              rw [ih (r + 1), ih r, hsub]
          _ = β ^ (r + 2) * (α ^ (r + 2) * lucasBinomRoots α β n (r + 2)) +
                (α ^ (n + 1) + β ^ (n + 1)) * lucasBinomRoots α β n (r + 1) +
                α ^ (n - r) * β ^ (n - r) * lucasBinomRoots α β n r := by
              rw [mul_add, mul_add, ha1, hb1]
              ring
          _ = β ^ (r + 2) * (α ^ (r + 2) * lucasBinomRoots α β n (r + 2) +
                  β ^ (n - (r + 1)) * lucasBinomRoots α β n (r + 1)) +
                α ^ (n - r) * (α ^ (r + 1) * lucasBinomRoots α β n (r + 1) +
                  β ^ (n - r) * lucasBinomRoots α β n r) := by
              rw [mul_add, mul_add, hb2, ha2]
              ring
          _ = β ^ (r + 2) * lucasBinomRoots α β (n + 1) (r + 2) +
                α ^ (n + 1 - (r + 1)) * lucasBinomRoots α β (n + 1) (r + 1) := by
              rw [← lucasBinomRoots_succ_succ α β n (r + 1),
                ← lucasBinomRoots_succ_succ α β n r, hsub]

/-- Root-swap symmetry `lucasBinomRoots α β n k = lucasBinomRoots β α n k`. -/
theorem lucasBinomRoots_symm (α β : R) (n k : ℕ) :
    lucasBinomRoots α β n k = lucasBinomRoots β α n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [lucasBinomRoots_succ_succ, ih (k + 1), ih k, ← lucasBinomRoots_succ_succ' β α n k]

/-- Index symmetry `lucasBinomRoots α β n (n - k) = lucasBinomRoots α β n k` for `k ≤ n`. -/
theorem lucasBinomRoots_sub_self (α β : R) {n k : ℕ} (h : k ≤ n) :
    lucasBinomRoots α β n (n - k) = lucasBinomRoots α β n k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero h
    simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ r =>
      rcases eq_or_lt_of_le h with heq | hlt
      · obtain rfl : r = n := Nat.succ.inj heq
        simp
      · have hr1 : r + 1 ≤ n := by omega
        have hr0 : r ≤ n := Nat.le_of_succ_le hr1
        have hsub1 : n + 1 - (r + 1) = (n - (r + 1)) + 1 := by omega
        have hsub2 : n - (r + 1) + 1 = n - r := by omega
        have hsub3 : n - (n - (r + 1)) = r + 1 := by omega
        rw [hsub1, lucasBinomRoots_succ_succ', hsub2, ih hr0, ih hr1, hsub3, add_comm,
          ← lucasBinomRoots_succ_succ]

end LucasBinomRoots

section LucasBinomRootsRing

variable {R : Type*} [CommRing R]

/-- At `(α, β)` with `α + β = p` and `α * β = q`, `lucasBinomRoots α β n 1 = lucasU p q n`. -/
theorem lucasBinomRoots_one_right_eq_lucasU (α β : R) (n : ℕ) :
    lucasBinomRoots α β n 1 = lucasU (α + β) (α * β) n := by
  rw [lucasBinomRoots_one_right, lucasU_eq_sum_pow_mul_pow]
  refine Finset.sum_bij (fun j _ ↦ n - 1 - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
    (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · rw [Finset.mem_range] at hj ⊢; omega
  · rw [Finset.mem_range] at hj₁ hj₂; omega
  · rw [Finset.mem_range] at hj
    exact ⟨n - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
  · rw [Finset.mem_range] at hj
    have h1 : n - 1 - (n - 1 - j) = j := by omega
    rw [h1, mul_comm]

/-- Denominator-free factorial identity for symmetric-root Lucasnomial coefficients in a
commutative ring `R`: for `k ≤ n`,
`lucasBinomRoots α β n k * (lucasFactorial p q k * lucasFactorial p q (n - k)) =
lucasFactorial p q n` where `p = α + β` and `q = α * β`. -/
theorem lucasBinomRoots_mul_lucasFactorial (α β : R) {n k : ℕ} (h : k ≤ n) :
    lucasBinomRoots α β n k *
        (lucasFactorial (α + β) (α * β) k * lucasFactorial (α + β) (α * β) (n - k)) =
      lucasFactorial (α + β) (α * β) n := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero h
    simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases eq_or_lt_of_le h with heq | hlt
      · obtain rfl : k = n := by omega
        simp
      · have hk1 : k + 1 ≤ n := by omega
        have hk0 : k ≤ n := Nat.le_of_succ_le hk1
        have hsub1 : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
        have hsub2 : n - (k + 1) + 1 = n - k := by omega
        have hfk : lucasFactorial (α + β) (α * β) (k + 1) =
            lucasFactorial (α + β) (α * β) k * lucasU (α + β) (α * β) (k + 1) :=
          lucasFactorial_succ (α + β) (α * β) k
        have hfnk : lucasFactorial (α + β) (α * β) (n + 1 - (k + 1)) =
            lucasFactorial (α + β) (α * β) (n - (k + 1)) * lucasU (α + β) (α * β) (n - k) := by
          rw [hsub1, lucasFactorial_succ, hsub2]
        calc
          lucasBinomRoots α β (n + 1) (k + 1) *
              (lucasFactorial (α + β) (α * β) (k + 1) *
                lucasFactorial (α + β) (α * β) (n + 1 - (k + 1)))
            = α ^ (k + 1) *
                (lucasBinomRoots α β n (k + 1) *
                  (lucasFactorial (α + β) (α * β) (k + 1) *
                    lucasFactorial (α + β) (α * β) (n - (k + 1)))) *
                lucasU (α + β) (α * β) (n - k) +
              (lucasBinomRoots α β n k *
                (lucasFactorial (α + β) (α * β) k *
                  lucasFactorial (α + β) (α * β) (n - k))) *
                β ^ (n - k) * lucasU (α + β) (α * β) (k + 1) := by
              rw [lucasBinomRoots_succ_succ, add_mul]
              congr 1
              · rw [hfnk]; ring
              · rw [show n + 1 - (k + 1) = n - k by omega, hfk]; ring
          _ = lucasFactorial (α + β) (α * β) n *
                (α ^ (k + 1) * lucasU (α + β) (α * β) (n - k) +
                  β ^ (n - k) * lucasU (α + β) (α * β) (k + 1)) := by
              rw [ih hk1, ih hk0]
              ring
          _ = lucasFactorial (α + β) (α * β) (n + 1) := by
              rw [← lucasU_succ_split α β hk0, lucasFactorial_succ]

/-- Left-associated denominator-free factorial identity for `lucasBinomRoots`. -/
theorem lucasBinomRoots_mul_lucasFactorial_mul (α β : R) {n k : ℕ} (h : k ≤ n) :
    lucasBinomRoots α β n k *
        lucasFactorial (α + β) (α * β) k * lucasFactorial (α + β) (α * β) (n - k) =
      lucasFactorial (α + β) (α * β) n := by
  rw [mul_assoc, lucasBinomRoots_mul_lucasFactorial α β h]

/-- Absorption identity for `lucasBinomRoots`:
`lucasBinomRoots α β (d + 1) (k + 1) * lucasU (α + β) (α * β) (k + 1) =
lucasU (α + β) (α * β) (d + 1) * lucasBinomRoots α β d k`. -/
theorem lucasBinomRoots_succ_mul_lucasU (α β : R) (d k : ℕ) :
    lucasBinomRoots α β (d + 1) (k + 1) * lucasU (α + β) (α * β) (k + 1) =
      lucasU (α + β) (α * β) (d + 1) * lucasBinomRoots α β d k := by
  induction d generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [lucasBinomRoots_eq_zero_of_lt α β (by omega : 1 < k + 2), zero_mul,
        lucasBinomRoots_zero_left_succ, mul_zero]
  | succ d ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_add, lucasU_one, mul_one, lucasBinomRoots_zero_right]
      exact lucasBinomRoots_one_right_eq_lucasU α β (d + 2)
    | succ r =>
      rcases le_or_gt (d + 1) r with hge | hlt
      · rcases eq_or_lt_of_le hge with rfl | hgt
        · simp
        · have h1 : d + 2 < r + 2 := by omega
          have h2 : d + 1 < r + 1 := by omega
          rw [lucasBinomRoots_eq_zero_of_lt α β h1, zero_mul,
            lucasBinomRoots_eq_zero_of_lt α β h2, mul_zero]
      · have hsub : d + 1 - (r + 1) = d - r := by omega
        have hexp : (d - r) + (r + 1) = d + 1 := by omega
        calc
          lucasBinomRoots α β (d + 2) (r + 2) * lucasU (α + β) (α * β) (r + 2)
            = (α ^ (r + 2) * lucasBinomRoots α β (d + 1) (r + 2) +
                β ^ (d + 1 - (r + 1)) * lucasBinomRoots α β (d + 1) (r + 1)) *
                lucasU (α + β) (α * β) (r + 2) := by
              rw [lucasBinomRoots_succ_succ]
          _ = α ^ (r + 2) * (lucasBinomRoots α β (d + 1) (r + 2) *
                  lucasU (α + β) (α * β) (r + 2)) +
                β ^ (d - r) * lucasBinomRoots α β (d + 1) (r + 1) *
                  (α * lucasU (α + β) (α * β) (r + 1) + β ^ (r + 1)) := by
              rw [add_mul, mul_assoc (α ^ (r + 2)), hsub, lucasU_succ_eq_mul_add_pow]
          _ = α ^ (r + 2) * (lucasU (α + β) (α * β) (d + 1) *
                  lucasBinomRoots α β d (r + 1)) +
                α * β ^ (d - r) * (lucasBinomRoots α β (d + 1) (r + 1) *
                  lucasU (α + β) (α * β) (r + 1)) +
                β ^ (d + 1) * lucasBinomRoots α β (d + 1) (r + 1) := by
              rw [ih (r + 1), mul_add, ← add_assoc]
              congr 1
              · ring
              · rw [mul_assoc (β ^ (d - r)), mul_comm (lucasBinomRoots α β (d + 1) (r + 1)),
                  ← mul_assoc, ← pow_add, hexp]
          _ = α * lucasU (α + β) (α * β) (d + 1) *
                  (α ^ (r + 1) * lucasBinomRoots α β d (r + 1) +
                    β ^ (d - r) * lucasBinomRoots α β d r) +
                β ^ (d + 1) * lucasBinomRoots α β (d + 1) (r + 1) := by
              rw [ih r, pow_succ α (r + 1)]
              ring
          _ = (α * lucasU (α + β) (α * β) (d + 1) + β ^ (d + 1)) *
                lucasBinomRoots α β (d + 1) (r + 1) := by
              rw [← lucasBinomRoots_succ_succ α β d r]
              ring
          _ = lucasU (α + β) (α * β) (d + 2) * lucasBinomRoots α β (d + 1) (r + 1) := by
              rw [← lucasU_succ_eq_mul_add_pow]

/-- Dual absorption identity for `lucasBinomRoots`:
`lucasBinomRoots α β (d + 1) k * lucasU (α + β) (α * β) (d + 1 - k) =
lucasU (α + β) (α * β) (d + 1) * lucasBinomRoots α β d k`. -/
theorem lucasBinomRoots_mul_lucasU_sub (α β : R) (d k : ℕ) :
    lucasBinomRoots α β (d + 1) k * lucasU (α + β) (α * β) (d + 1 - k) =
      lucasU (α + β) (α * β) (d + 1) * lucasBinomRoots α β d k := by
  by_cases hle : k ≤ d
  · have h1 : k ≤ d + 1 := Nat.le_succ_of_le hle
    have hsub : d + 1 - k = (d - k) + 1 := by omega
    rw [← lucasBinomRoots_sub_self α β h1, hsub, lucasBinomRoots_succ_mul_lucasU,
      lucasBinomRoots_sub_self α β hle]
  · by_cases heq : k = d + 1
    · subst heq
      rw [Nat.sub_self, lucasU_zero, mul_zero,
        lucasBinomRoots_eq_zero_of_lt α β (Nat.lt_succ_self d), mul_zero]
    · have hgt1 : d < k := by omega
      have hgt2 : d + 1 < k := by omega
      rw [lucasBinomRoots_eq_zero_of_lt α β hgt2, lucasBinomRoots_eq_zero_of_lt α β hgt1,
        zero_mul, mul_zero]

end LucasBinomRootsRing

/-! ### 3. Bridge to Gaussian $q$-Binomials and Field-Valued Lucasnomial Coefficients -/

section LucasBinomField

variable {K : Type*} [Field K]

/-- Bridge between `lucasBinomRoots` and `QAnalogue.qBinom`: in any field `K` with `α ≠ 0`,
`lucasBinomRoots α β n k = α ^ (k * (n - k)) * QAnalogue.qBinom (β / α) n k`. -/
theorem lucasBinomRoots_eq_pow_mul_qBinom {α β : K} (hα : α ≠ 0) (n k : ℕ) :
    lucasBinomRoots α β n k = α ^ (k * (n - k)) * QAnalogue.qBinom (β / α) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases le_or_gt (n + 1) (k + 1) with hge | hlt
      · rcases eq_or_lt_of_le hge with heq | hgt
        · obtain rfl : k = n := Nat.succ.inj heq.symm
          simp
        · rw [lucasBinomRoots_eq_zero_of_lt α β hgt, QAnalogue.qBinom_eq_zero_of_lt (β / α) hgt,
            mul_zero]
      · have hk1 : k + 1 ≤ n := Nat.lt_succ_iff.mp hlt
        rw [lucasBinomRoots_succ_succ, ih (k + 1), ih k, QAnalogue.qBinom_succ_succ']
        have hsub : n + 1 - (k + 1) = n - k := by omega
        have hnk : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub]
        have hterm1 :
            α ^ (k + 1) * (α ^ ((k + 1) * (n - (k + 1))) * QAnalogue.qBinom (β / α) n (k + 1)) =
              α ^ ((k + 1) * (n - k)) * QAnalogue.qBinom (β / α) n (k + 1) := by
          rw [hnk, mul_add, mul_one, pow_add]
          ring
        have hterm2 :
            β ^ (n - k) * (α ^ (k * (n - k)) * QAnalogue.qBinom (β / α) n k) =
              α ^ ((k + 1) * (n - k)) * ((β / α) ^ (n - k) * QAnalogue.qBinom (β / α) n k) := by
          rw [div_pow, add_mul, one_mul, pow_add]
          field_simp [hα]
        rw [hterm1, hterm2, mul_add]

/-- The field-valued Lucasnomial coefficient `{n}_{p,q}! / ({k}_{p,q}! * {n - k}_{p,q}!)`
for `k ≤ n` (`0` for `n < k`). -/
def lucasBinom (p q : K) (n k : ℕ) : K :=
  if k ≤ n then lucasFactorial p q n / (lucasFactorial p q k * lucasFactorial p q (n - k)) else 0

/-- Defining formula for `LinearRecurrence.lucasBinom`. -/
theorem lucasBinom_def (p q : K) (n k : ℕ) :
    lucasBinom p q n k =
      if k ≤ n then lucasFactorial p q n / (lucasFactorial p q k * lucasFactorial p q (n - k))
      else 0 := by
  unfold lucasBinom
  rfl

/-- Boundary value `lucasBinom p q n 0 = 1` whenever `lucasFactorial p q n ≠ 0`. -/
theorem lucasBinom_zero_right {p q : K} {n : ℕ} (hn : lucasFactorial p q n ≠ 0) :
    lucasBinom p q n 0 = 1 := by
  simp [lucasBinom_def, hn]

/-- Boundary value `lucasBinom p q 0 (k + 1) = 0`. -/
@[grind =]
theorem lucasBinom_zero_left_succ (p q : K) (k : ℕ) : lucasBinom p q 0 (k + 1) = 0 := by
  simp [lucasBinom_def]

/-- Vanishing `lucasBinom p q n k = 0` for `n < k`. -/
@[simp, grind =]
theorem lucasBinom_eq_zero_of_lt (p q : K) {n k : ℕ} (h : n < k) : lucasBinom p q n k = 0 := by
  simp [lucasBinom_def, not_le.mpr h]

/-- Diagonal evaluation `lucasBinom p q n n = 1` whenever `lucasFactorial p q n ≠ 0`. -/
theorem lucasBinom_self {p q : K} {n : ℕ} (hn : lucasFactorial p q n ≠ 0) :
    lucasBinom p q n n = 1 := by
  simp [lucasBinom_def, hn]

/-- Evaluation `lucasBinom p q n 1 = lucasU p q n` for `1 ≤ n` when
`lucasFactorial p q (n - 1) ≠ 0`. -/
theorem lucasBinom_one_right {p q : K} {n : ℕ} (hn1 : 1 ≤ n)
    (hfac : lucasFactorial p q (n - 1) ≠ 0) :
    lucasBinom p q n 1 = lucasU p q n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  have hfac' : lucasFactorial p q m ≠ 0 := by simpa only [Nat.add_sub_cancel] using hfac
  simp only [lucasBinom_def, Nat.le_add_left, ↓reduceIte, lucasFactorial_one, one_mul,
    Nat.add_sub_cancel]
  rw [lucasFactorial_succ, mul_div_cancel_left₀ _ hfac']

/-- Symmetry `lucasBinom p q n (n - k) = lucasBinom p q n k` for `k ≤ n`. -/
theorem lucasBinom_sub_self (p q : K) {n k : ℕ} (h : k ≤ n) :
    lucasBinom p q n (n - k) = lucasBinom p q n k := by
  have h1 : n - k ≤ n := Nat.sub_le n k
  have h2 : n - (n - k) = k := Nat.sub_sub_self h
  simp [lucasBinom_def, h, h1, h2, mul_comm]

/-- Identification of `lucasBinom (α + β) (α * β) n k` with `lucasBinomRoots α β n k` when
`lucasFactorial (α + β) (α * β) k ≠ 0` and `lucasFactorial (α + β) (α * β) (n - k) ≠ 0`. -/
theorem lucasBinom_eq_lucasBinomRoots {α β : K} {n k : ℕ}
    (hk : lucasFactorial (α + β) (α * β) k ≠ 0)
    (hnk : lucasFactorial (α + β) (α * β) (n - k) ≠ 0) :
    lucasBinom (α + β) (α * β) n k = lucasBinomRoots α β n k := by
  by_cases h : k ≤ n
  · simp only [lucasBinom_def, h, ↓reduceIte]
    rw [div_eq_iff (mul_ne_zero hk hnk)]
    exact (lucasBinomRoots_mul_lucasFactorial α β h).symm
  · have hlt : n < k := Nat.lt_of_not_ge h
    rw [lucasBinom_eq_zero_of_lt (α + β) (α * β) hlt, lucasBinomRoots_eq_zero_of_lt α β hlt]

/-- Denominator-cleared factorial product for `lucasBinom` when `k ≤ n` and denominators are
nonzero. -/
theorem lucasBinom_mul_lucasFactorial {p q : K} {n k : ℕ} (h : k ≤ n)
    (hk : lucasFactorial p q k ≠ 0) (hnk : lucasFactorial p q (n - k) ≠ 0) :
    lucasBinom p q n k * (lucasFactorial p q k * lucasFactorial p q (n - k)) =
      lucasFactorial p q n := by
  simp only [lucasBinom_def, h, ↓reduceIte]
  exact div_mul_cancel₀ _ (mul_ne_zero hk hnk)

/-- Absorption identity `lucasBinom p q (d + 1) (k + 1) * lucasU p q (k + 1) =
lucasU p q (d + 1) * lucasBinom p q d k` under nonvanishing denominators. -/
theorem lucasBinom_succ_mul_lucasU {p q : K} {d k : ℕ}
    (hk1 : lucasFactorial p q (k + 1) ≠ 0) (hdk : lucasFactorial p q (d - k) ≠ 0) :
    lucasBinom p q (d + 1) (k + 1) * lucasU p q (k + 1) =
      lucasU p q (d + 1) * lucasBinom p q d k := by
  by_cases h : k ≤ d
  · have h1 : k + 1 ≤ d + 1 := Nat.succ_le_succ h
    have hk0 : lucasFactorial p q k ≠ 0 := by
      intro hz
      apply hk1
      rw [lucasFactorial_succ, hz, zero_mul]
    have hu : lucasU p q (k + 1) ≠ 0 := by
      intro hz
      apply hk1
      rw [lucasFactorial_succ, hz, mul_zero]
    have hsub : d + 1 - (k + 1) = d - k := by omega
    simp only [lucasBinom_def, h1, h, ↓reduceIte, hsub, lucasFactorial_succ]
    field_simp [hk0, hdk, hu]
  · have hgt1 : d < k := Nat.lt_of_not_ge h
    have hgt2 : d + 1 < k + 1 := Nat.succ_lt_succ hgt1
    rw [lucasBinom_eq_zero_of_lt p q hgt2, lucasBinom_eq_zero_of_lt p q hgt1, zero_mul, mul_zero]

/-- Primary Lucas-Pascal recurrence over a field `K`: for `p = α + β`, `q = α * β`, and
`1 ≤ k ≤ n` with nonvanishing factorials up to `n`,
`lucasBinom p q (n + 1) k = α ^ k * lucasBinom p q n k +
β ^ (n + 1 - k) * lucasBinom p q n (k - 1)`. -/
theorem lucasBinom_succ_succ {α β : K} {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hreg : ∀ m, m ≤ n + 1 → lucasFactorial (α + β) (α * β) m ≠ 0) :
    lucasBinom (α + β) (α * β) (n + 1) k =
      α ^ k * lucasBinom (α + β) (α * β) n k +
        β ^ (n + 1 - k) * lucasBinom (α + β) (α * β) n (k - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.add_sub_cancel, show n + 1 - (r + 1) = n - r by omega]
  rw [lucasBinom_eq_lucasBinomRoots (hreg _ (by omega)) (hreg _ (by omega)),
    lucasBinom_eq_lucasBinomRoots (hreg _ (by omega)) (hreg _ (by omega)),
    lucasBinom_eq_lucasBinomRoots (hreg _ (by omega)) (hreg _ (by omega))]
  exact lucasBinomRoots_succ_succ α β n r

/-- Dual Lucas-Pascal recurrence over a field `K`: for `p = α + β`, `q = α * β`, and
`1 ≤ k ≤ n` with nonvanishing factorials up to `n`,
`lucasBinom p q (n + 1) k = β ^ k * lucasBinom p q n k +
α ^ (n + 1 - k) * lucasBinom p q n (k - 1)`. -/
theorem lucasBinom_succ_succ' {α β : K} {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hreg : ∀ m, m ≤ n + 1 → lucasFactorial (α + β) (α * β) m ≠ 0) :
    lucasBinom (α + β) (α * β) (n + 1) k =
      β ^ k * lucasBinom (α + β) (α * β) n k +
        α ^ (n + 1 - k) * lucasBinom (α + β) (α * β) n (k - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.add_sub_cancel, show n + 1 - (r + 1) = n - r by omega]
  rw [lucasBinom_eq_lucasBinomRoots (hreg _ (by omega)) (hreg _ (by omega)),
    lucasBinom_eq_lucasBinomRoots (hreg _ (by omega)) (hreg _ (by omega)),
    lucasBinom_eq_lucasBinomRoots (hreg _ (by omega)) (hreg _ (by omega))]
  exact lucasBinomRoots_succ_succ' α β n r

end LucasBinomField

/-! ### 4. Non-Vacuity and Non-Tautology Witnesses on `ℤ` and `ℚ` -/

/-- Non-vacuous Fibonomial witness on `ℚ`: `{4}_{1,-1}! / ({2}_{1,-1}! {2}_{1,-1}!) = 6`. -/
example : lucasBinom (1 : ℚ) (-1) 4 2 = 6 := by
  norm_num [lucasBinom_def, lucasFactorial_succ, lucasFactorial_zero,
    lucasU_add_two, lucasU_zero, lucasU_one]

/-- Non-vacuous positivity witness on `ℚ` for Fibonacci parameters `(p, q) = (1, -1)`. -/
example (n : ℕ) : 0 < lucasFactorial (1 : ℚ) (-1) n :=
  lucasFactorial_pos_of_pos_of_nonpos (by norm_num) (by norm_num) n

/-- Non-tautology negative witness on `ℤ`: for singular elliptic parameters `(p, q) = (1, 1)`,
`lucasU 1 1 3 = 0` and hence `lucasFactorial 1 1 3 = 0`. -/
example : lucasU (1 : ℤ) 1 3 = 0 ∧ lucasFactorial (1 : ℤ) 1 3 = 0 := by
  norm_num [lucasFactorial_succ, lucasFactorial_zero, lucasU_add_two, lucasU_zero, lucasU_one]

end LinearRecurrence
