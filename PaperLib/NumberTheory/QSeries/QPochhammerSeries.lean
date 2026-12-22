module

public import PaperLib.NumberTheory.LSeries.LambertSeries.Basic
public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coefficientwise Dominance, Rothe's $q$-Binomial Identity, and Infinite $q$-Pochhammer Series

This module develops formal power-series coefficientwise dominance, integer-indexed Gaussian
$q$-binomials, Rothe's finite $q$-binomial theorem, and integer-indexed and infinite formal
$q$-Pochhammer series over commutative rings and fields:

1. **Coefficientwise dominance (`PowerSeries.CoeffDom`)**: defines the partial order relation
   $A(q) \succeq B(q)$ (`∀ n, B.coeff n ≤ A.coeff n`) on $R\llbracket X \rrbracket$, proves
   reflexivity, transitivity, antisymmetry, compatibility with addition, multiplication by
   nonnegative series, finite sums/products, `expand`, `invOneSubXPow`, and `invOfUnit` of
   $1 - b$ for nonnegative $b$.
2. **Integer-indexed $q$-binomials and Rothe's $q$-binomial identity (`QAnalogue`)**: defines
   `QAnalogue.intQBinom` extending `QAnalogue.qBinom` by zero outside $0 \le n \le m$, proves
   nonnegativity of `qInt`, `qBinom`, and `intQBinom` on nonnegative series, and establishes
   Rothe's $q$-binomial theorem
   $\sum_{k=0}^N z^k q^{\binom{k}{2}} \begin{bmatrix} N \\ k \end{bmatrix}_q = (-z; q)_N$
   (`QAnalogue.rothe_qBinom`).
3. **Integer-indexed and infinite $q$-Pochhammer series (`PowerSeries`)**: defines
   `PowerSeries.qPochhammerInt` for $(c X^d; X^s)_N$ ($N \in \mathbb{Z}$) and
   `PowerSeries.qPochhammerInfSeries` for $(a; X^s)_\infty$, proves `HasProd` convergence in
   `PowerSeries.WithPiTopology`, shift and parity factorizations, Euler's identity
   $(-X; X)_\infty (X; X^2)_\infty = 1$, coefficient stabilization of finite $q$-binomials to
   $(X^s; X^s)_m^{-1}$, and coefficient nonnegativity.

## Main declarations

- `PowerSeries.CoeffDom`, `PowerSeries.coeffDom_invOneSubXPow_nonneg`,
  `PowerSeries.coeffDom_invOfUnit_one_sub_nonneg`, `PowerSeries.one_sub_pow_mul_invOneSubXPow`.
- `QAnalogue.intQBinom`, `QAnalogue.intQBinom_mul_qPochhammer`, `QAnalogue.rothe_qBinom`.
- `PowerSeries.qPochhammerInt`, `PowerSeries.isUnit_qPochhammerInt`,
  `PowerSeries.qPochhammerInt_add_one`.
- `PowerSeries.qPochhammerInfSeries`, `PowerSeries.hasProd_qPochhammerInfSeries`,
  `PowerSeries.qPochhammerInfSeries_mul_shift`, `PowerSeries.qPochhammerInfSeries_even_odd`,
  `PowerSeries.qPochhammerInfSeries_mul_neg`, `PowerSeries.euler_qPochhammerInfSeries`,
  `PowerSeries.coeff_qBinom_eq_coeff_invOfUnit_qPochhammer`.

## References

* Alexander Berkovich, Aritram Dhar, *Finite analogs of partition bias related to hook length
  two and a variant of Sylvester's map*, arXiv:2503.17571 (2025) (source licensed under CC BY
  4.0).
-/

public section

open scoped BigOperators Finset PowerSeries PowerSeries.WithPiTopology

/-! ### Section 1: Formal Power-Series Coefficient Dominance and $(1 - X^k)^{-1}$ -/

namespace PowerSeries

section CoeffDomPreorder
variable {R : Type*} [Semiring R] [Preorder R]

/-- Coefficientwise dominance $A(q) \succeq B(q)$ between formal power series, defined by
`B.coeff n ≤ A.coeff n` for every `n : ℕ`. -/
def CoeffDom (A B : R⟦X⟧) : Prop := ∀ n : ℕ, B.coeff n ≤ A.coeff n

theorem coeffDom_def (A B : R⟦X⟧) : CoeffDom A B = ∀ n : ℕ, B.coeff n ≤ A.coeff n := by rfl

@[grind =] theorem coeffDom_iff {A B : R⟦X⟧} : CoeffDom A B ↔ ∀ n : ℕ, B.coeff n ≤ A.coeff n := by
  rfl

@[simp] theorem coeffDom_refl (A : R⟦X⟧) : CoeffDom A A := fun _ ↦ le_rfl

/-- Transitivity of `PowerSeries.CoeffDom`. -/
theorem CoeffDom.trans {A B C : R⟦X⟧} (hAB : CoeffDom A B) (hBC : CoeffDom B C) :
    CoeffDom A C := fun n ↦ (hBC n).trans (hAB n)

theorem coeffDom_zero_iff {A : R⟦X⟧} : CoeffDom A 0 ↔ ∀ n : ℕ, 0 ≤ A.coeff n := by
  simp [coeffDom_iff]

@[simp, grind =] theorem coeffDom_C_iff {r s : R} : CoeffDom (C r) (C s) ↔ s ≤ r := by
  rw [coeffDom_iff]; refine ⟨fun h ↦ by simpa using h 0, fun h n ↦ ?_⟩
  cases n <;> [simpa using h; simp]

/-- Every monomial $X^k$ coefficientwise dominates `0` when $0 \le 1$. -/
theorem coeffDom_X_pow [ZeroLEOneClass R] (k : ℕ) : CoeffDom ((X : R⟦X⟧) ^ k) 0 := fun n ↦ by
  rw [map_zero, coeff_X_pow]; split_ifs <;> [exact zero_le_one; exact le_rfl]

/-- The constant series `1` coefficientwise dominates `0` when $0 \le 1$. -/
theorem coeffDom_one [ZeroLEOneClass R] : CoeffDom (1 : R⟦X⟧) 0 := by
  simpa using coeffDom_X_pow (R := R) 0

@[simp, grind =] theorem coeffDom_X_pow_mul_iff (k : ℕ) {A B : R⟦X⟧} :
    CoeffDom (X ^ k * A) (X ^ k * B) ↔ CoeffDom A B := by
  rw [coeffDom_iff, coeffDom_iff]
  refine ⟨fun h n ↦ by simpa [coeff_X_pow_mul] using h (n + k), fun h m ↦ ?_⟩
  rw [coeff_X_pow_mul', coeff_X_pow_mul']; split_ifs <;> [exact h (m - k); exact le_rfl]

/-- `PowerSeries.expand` preserves `CoeffDom`. -/
theorem coeffDom_expand {S : Type*} [CommRing S] [Preorder S] (p : ℕ) (hp : p ≠ 0)
    {A B : S⟦X⟧} (h : CoeffDom A B) : CoeffDom (expand p hp A) (expand p hp B) := fun n ↦ by
  by_cases hdvd : p ∣ n
  · obtain ⟨q, rfl⟩ := hdvd; simpa [coeff_expand_mul] using h q
  · rw [coeff_expand_of_not_dvd p hp A hdvd, coeff_expand_of_not_dvd p hp B hdvd]
end CoeffDomPreorder

section CoeffDomOrdered
/-- Antisymmetry of `PowerSeries.CoeffDom`. -/
theorem CoeffDom.antisymm {R : Type*} [Semiring R] [PartialOrder R] {A B : R⟦X⟧}
    (hAB : CoeffDom A B) (hBA : CoeffDom B A) : A = B := ext fun n ↦ le_antisymm (hBA n) (hAB n)

section AddMono
variable {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedAddMonoid R]
/-- Termwise addition preserves `PowerSeries.CoeffDom`. -/
theorem CoeffDom.add {A₁ A₂ B₁ B₂ : R⟦X⟧} (h₁ : CoeffDom A₁ B₁) (h₂ : CoeffDom A₂ B₂) :
    CoeffDom (A₁ + A₂) (B₁ + B₂) :=
  fun n ↦ by simpa only [map_add] using add_le_add (h₁ n) (h₂ n)

theorem coeffDom_add_of_nonneg_left {A B C : R⟦X⟧} (hAB : CoeffDom A B) (hC : CoeffDom C 0) :
    CoeffDom (C + A) B := by simpa using CoeffDom.add hC hAB

theorem coeffDom_add_of_nonneg_right {A B C : R⟦X⟧} (hAB : CoeffDom A B) (hC : CoeffDom C 0) :
    CoeffDom (A + C) B := by simpa using CoeffDom.add hAB hC

/-- Finite sums preserve `PowerSeries.CoeffDom`. -/
theorem coeffDom_sum {ι : Type*} (s : Finset ι) {f g : ι → R⟦X⟧}
    (h : ∀ i ∈ s, CoeffDom (f i) (g i)) : CoeffDom (∑ i ∈ s, f i) (∑ i ∈ s, g i) := fun n ↦ by
  simp only [map_sum]; exact Finset.sum_le_sum fun i hi ↦ h i hi n
end AddMono

theorem coeffDom_iff_sub_nonneg {R : Type*} [Ring R] [PartialOrder R] [IsOrderedAddMonoid R]
    {A B : R⟦X⟧} : CoeffDom A B ↔ CoeffDom (A - B) 0 := by
  simp only [coeffDom_iff, map_sub, map_zero, sub_nonneg]

section MulMono
variable {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
/-- Multiplication on the left by a nonnegative-coefficient power series preserves `CoeffDom`. -/
theorem CoeffDom.mul_left_of_nonneg {C A B : R⟦X⟧} (hC : CoeffDom C 0) (hAB : CoeffDom A B) :
    CoeffDom (C * A) (C * B) := fun n ↦ by
  rw [coeff_mul, coeff_mul]
  exact Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hAB p.2) (by simpa using hC p.1)

/-- Multiplication on the right by a nonnegative-coefficient power series preserves `CoeffDom`. -/
theorem CoeffDom.mul_right_of_nonneg {A B C : R⟦X⟧} (hAB : CoeffDom A B) (hC : CoeffDom C 0) :
    CoeffDom (A * C) (B * C) := fun n ↦ by
  rw [coeff_mul, coeff_mul]
  exact Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right (hAB p.1) (by simpa using hC p.2)

/-- Product of two nonnegative-coefficient power series has nonnegative coefficients. -/
theorem CoeffDom.mul_nonneg {A B : R⟦X⟧} (hA : CoeffDom A 0) (hB : CoeffDom B 0) :
    CoeffDom (A * B) 0 := by simpa using hA.mul_left_of_nonneg hB
end MulMono

/-- Finite product of nonnegative-coefficient power series has nonnegative coefficients. -/
theorem coeffDom_prod_nonneg {ι R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    (s : Finset ι) {f : ι → R⟦X⟧} (h : ∀ i ∈ s, CoeffDom (f i) 0) :
    CoeffDom (∏ i ∈ s, f i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffDom_one (R := R)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul_nonneg
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
end CoeffDomOrdered

section InvOneSubXPowBridge
/-- Telescoping cancellation $(1 - X^{k m}) (1 - X^k)^{-1} = [m]_{X^k}$ for $k \ne 0$. -/
theorem one_sub_pow_mul_invOneSubXPow (R : Type*) [CommRing R] {k : ℕ} (hk : k ≠ 0) (m : ℕ) :
    (1 - (X : R⟦X⟧) ^ (k * m)) * PaperLib.PowerSeries.invOneSubXPow R k =
      QAnalogue.qInt ((X : R⟦X⟧) ^ k) m := by
  rw [pow_mul, ← QAnalogue.one_sub_mul_qInt, mul_right_comm,
    PaperLib.PowerSeries.one_sub_X_pow_mul_invOneSubXPow hk, one_mul]

/-- Right-multiplied form $(1 - X^k)^{-1} (1 - X^{k m}) = [m]_{X^k}$ for $k \ne 0$. -/
theorem invOneSubXPow_mul_one_sub_pow (R : Type*) [CommRing R] {k : ℕ} (hk : k ≠ 0) (m : ℕ) :
    PaperLib.PowerSeries.invOneSubXPow R k * (1 - (X : R⟦X⟧) ^ (k * m)) =
      QAnalogue.qInt ((X : R⟦X⟧) ^ k) m := by
  rw [mul_comm, one_sub_pow_mul_invOneSubXPow R hk m]

/-- Nonnegativity of all coefficients of `invOneSubXPow R k`. -/
theorem coeffDom_invOneSubXPow_nonneg {R : Type*} [Semiring R] [PartialOrder R] [ZeroLEOneClass R]
    (k : ℕ) : CoeffDom (PaperLib.PowerSeries.invOneSubXPow R k) 0 := fun n ↦ by
  rw [map_zero, PaperLib.PowerSeries.coeff_invOneSubXPow]
  split_ifs <;> [exact zero_le_one; exact le_rfl]

/-- Nonnegativity of `(1 - b).invOfUnit 1` when `b` has nonnegative coefficients. -/
theorem coeffDom_invOfUnit_one_sub_nonneg {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {b : R⟦X⟧} (hb : CoeffDom b 0) :
    CoeffDom ((1 - b).invOfUnit 1) 0 := by
  rw [coeffDom_zero_iff]; intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [coeff_invOfUnit]; split_ifs with hn
    · simp only [inv_one, Units.val_one]; exact zero_le_one
    · simp only [inv_one, Units.val_one, neg_one_mul]
      have hrew :
          -∑ x ∈ Finset.antidiagonal n,
              (if x.2 < n then coeff x.1 (1 - b) * coeff x.2 ((1 - b).invOfUnit 1) else 0) =
            ∑ x ∈ Finset.antidiagonal n,
              (if x.2 < n then coeff x.1 b * coeff x.2 ((1 - b).invOfUnit 1) else 0) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.mem_antidiagonal] at hx; split_ifs with hlt
        · rw [map_sub, coeff_one, ite_eq_right (by omega : x.1 ≠ 0), zero_sub, neg_mul, neg_neg]
        · exact neg_zero
      rw [hrew]; refine Finset.sum_nonneg fun x _ ↦ ?_
      split_ifs with hlt <;> [exact mul_nonneg (by simpa using hb x.1) (ih x.2 hlt); exact le_rfl]
end InvOneSubXPowBridge
end PowerSeries

/-! ### Section 2: Integer-Indexed Gaussian $q$-Binomials and Rothe's $q$-Binomial Theorem -/

namespace QAnalogue

section IntQBinomSemiring
variable {R : Type*} [Semiring R]

/-- Integer-indexed Gaussian $q$-binomial coefficient $\begin{bmatrix} m \\ n \end{bmatrix}_q$,
equal to `QAnalogue.qBinom q m.toNat n.toNat` for $0 \le n \le m$ and `0` otherwise. -/
def intQBinom (q : R) (m n : ℤ) : R :=
  if 0 ≤ n ∧ n ≤ m then QAnalogue.qBinom q m.toNat n.toNat else 0

theorem intQBinom_def (q : R) (m n : ℤ) :
    intQBinom q m n = if 0 ≤ n ∧ n ≤ m then QAnalogue.qBinom q m.toNat n.toNat else 0 := by rfl

@[simp, grind =] theorem intQBinom_natCast (q : R) (m n : ℕ) :
    intQBinom q (m : ℤ) (n : ℤ) = qBinom q m n := by
  rw [intQBinom_def]; split_ifs <;> [simp; exact (qBinom_eq_zero_of_lt q (by omega)).symm]

/-- Evaluation of `intQBinom q m n` in the nonvanishing range `0 ≤ n ≤ m`. -/
theorem intQBinom_of_nonneg_of_le (q : R) {m n : ℤ} (hn : 0 ≤ n) (hmn : n ≤ m) :
    intQBinom q m n = qBinom q m.toNat n.toNat := by simp [intQBinom_def, hn, hmn]

@[simp, grind =] theorem intQBinom_eq_zero_of_neg_right (q : R) {m n : ℤ} (hn : n < 0) :
    intQBinom q m n = 0 := by rw [intQBinom_def, ite_eq_right (by omega)]

@[simp, grind =] theorem intQBinom_eq_zero_of_lt (q : R) {m n : ℤ} (hmn : m < n) :
    intQBinom q m n = 0 := by rw [intQBinom_def, ite_eq_right (by omega)]

@[simp, grind =] theorem intQBinom_eq_zero_of_neg_left (q : R) {m n : ℤ} (hm : m < 0) :
    intQBinom q m n = 0 := by rw [intQBinom_def, ite_eq_right (by omega)]

@[simp, grind =] theorem intQBinom_zero_right_of_nonneg (q : R) {m : ℤ} (hm : 0 ≤ m) :
    intQBinom q m 0 = 1 := by simp [intQBinom_def, hm]

@[simp, grind =] theorem intQBinom_self_of_nonneg (q : R) {m : ℤ} (hm : 0 ≤ m) :
    intQBinom q m m = 1 := by simp [intQBinom_def, hm]

/-- At right index `1`, `intQBinom q m 1` agrees with `qInt q m.toNat` for $0 \le m$. -/
theorem intQBinom_one_right_of_nonneg (q : R) {m : ℤ} (hm : 0 ≤ m) :
    intQBinom q m 1 = qInt q m.toNat := by
  rcases eq_or_lt_of_le hm with rfl | hpos
  · simp
  · rw [intQBinom_of_nonneg_of_le q (by omega) (by omega), show (1 : ℤ).toNat = 1 from rfl,
      qBinom_one_right]

/-- Symmetry $\begin{bmatrix} m \\ m - n \end{bmatrix}_q = \begin{bmatrix} m \\ n \end{bmatrix}_q$
for $0 \le n \le m$. -/
theorem intQBinom_sub_self (q : R) {m n : ℤ} (hn : 0 ≤ n) (hmn : n ≤ m) :
    intQBinom q m (m - n) = intQBinom q m n := by
  rw [intQBinom_of_nonneg_of_le q (by omega) (by omega), intQBinom_of_nonneg_of_le q hn hmn,
    show (m - n).toNat = m.toNat - n.toNat by omega, qBinom_sub_self q (by omega)]

/-- Ring homomorphisms commute with `intQBinom`. -/
theorem map_intQBinom {S : Type*} [Semiring S] (f : R →+* S) (q : R) (m n : ℤ) :
    f (intQBinom q m n) = intQBinom (f q) m n := by
  rw [intQBinom_def, intQBinom_def]
  split_ifs <;> [exact map_qBinom f q m.toNat n.toNat; exact map_zero f]
end IntQBinomSemiring

/-- Denominator-cleared $q$-Pochhammer identity
$\begin{bmatrix} m \\ n \end{bmatrix}_q (q; q)_n (q; q)_{m - n} = (q; q)_m$ for $0 \le n \le m$. -/
theorem intQBinom_mul_qPochhammer {R : Type*} [CommRing R] (q : R) {m n : ℤ}
    (hn : 0 ≤ n) (hmn : n ≤ m) :
    intQBinom q m n * qPochhammer q q n.toNat * qPochhammer q q (m - n).toNat =
      qPochhammer q q m.toNat := by
  rw [intQBinom_of_nonneg_of_le q hn hmn, show (m - n).toNat = m.toNat - n.toNat by omega]
  exact qBinom_mul_qPochhammer_mul_qPochhammer q (by omega)

/-- **Rothe's finite $q$-binomial theorem**: over any commutative ring `R`,
$$\sum_{k = 0}^N z^k q^{\binom{k}{2}} \begin{bmatrix} N \\ k \end{bmatrix}_q = (-z; q)_N.$$ -/
theorem rothe_qBinom {R : Type*} [CommRing R] (z q : R) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), z ^ k * q ^ k.choose 2 * qBinom q N k =
      qPochhammer (-z) q N := by
  induction N generalizing z with
  | zero => simp [qPochhammer_def]
  | succ N ih =>
    rw [qPochhammer_succ_left, sub_neg_eq_add, show -z * q = -(z * q) by ring, ← ih (z * q),
      add_mul, one_mul]
    have h1 : ∑ k ∈ Finset.range (N + 1), (z * q) ^ k * q ^ k.choose 2 * qBinom q N k =
        1 + ∑ k ∈ Finset.range N,
          z ^ (k + 1) * q ^ (k + 1).choose 2 * (q ^ (k + 1) * qBinom q N (k + 1)) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.choose_zero_succ, one_mul, qBinom_zero_right, add_comm]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow, Nat.choose_succ_succ, Nat.choose_one_right, add_comm k, pow_add]; ring
    have h2 : z * ∑ k ∈ Finset.range (N + 1), (z * q) ^ k * q ^ k.choose 2 * qBinom q N k =
        (∑ k ∈ Finset.range N, z ^ (k + 1) * q ^ (k + 1).choose 2 * qBinom q N k) +
          z ^ (N + 1) * q ^ (N + 1).choose 2 := by
      rw [Finset.mul_sum, Finset.sum_range_succ]; congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_pow, Nat.choose_succ_succ, Nat.choose_one_right, add_comm k, pow_add]; ring
      · rw [mul_pow, Nat.choose_succ_succ, Nat.choose_one_right, add_comm N, pow_add, qBinom_self]
        ring
    rw [h2, h1, show (1 : R) + (∑ k ∈ Finset.range N,
        z ^ (k + 1) * q ^ (k + 1).choose 2 * (q ^ (k + 1) * qBinom q N (k + 1))) +
        ((∑ k ∈ Finset.range N, z ^ (k + 1) * q ^ (k + 1).choose 2 * qBinom q N k) +
          z ^ (N + 1) * q ^ (N + 1).choose 2) =
      1 + ((∑ k ∈ Finset.range N,
          z ^ (k + 1) * q ^ (k + 1).choose 2 * (q ^ (k + 1) * qBinom q N (k + 1))) +
        (∑ k ∈ Finset.range N, z ^ (k + 1) * q ^ (k + 1).choose 2 * qBinom q N k)) +
        z ^ (N + 1) * q ^ (N + 1).choose 2 by ring, ← Finset.sum_add_distrib]
    conv_lhs =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [pow_zero, Nat.choose_zero_succ, one_mul, qBinom_zero_right, qBinom_self, mul_one]
    have hmid : ∑ k ∈ Finset.range N,
          z ^ (k + 1) * q ^ (k + 1).choose 2 * qBinom q (N + 1) (k + 1) =
        ∑ k ∈ Finset.range N,
          (z ^ (k + 1) * q ^ (k + 1).choose 2 * (q ^ (k + 1) * qBinom q N (k + 1)) +
            z ^ (k + 1) * q ^ (k + 1).choose 2 * qBinom q N k) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [qBinom_succ_succ]; ring
    rw [hmid]; ring
end QAnalogue

namespace PowerSeries
section QAnalogueNonneg
variable {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
/-- Nonnegativity of `QAnalogue.qInt q n` when `CoeffDom q 0`. -/
theorem coeffDom_qInt_nonneg {q : R⟦X⟧} (hq : CoeffDom q 0) (n : ℕ) :
    CoeffDom (QAnalogue.qInt q n) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [QAnalogue.qInt_succ]; exact coeffDom_add_of_nonneg_right ih
      (by simpa using coeffDom_prod_nonneg (Finset.range n) (f := fun _ ↦ q) fun _ _ ↦ hq)

/-- Nonnegativity of `QAnalogue.qBinom q m n` when `CoeffDom q 0`. -/
theorem coeffDom_qBinom_nonneg {q : R⟦X⟧} (hq : CoeffDom q 0) (m n : ℕ) :
    CoeffDom (QAnalogue.qBinom q m n) 0 := by
  induction m generalizing n with
  | zero => cases n <;> [simpa using coeffDom_one (R := R); simp]
  | succ m ih =>
    cases n with
    | zero => simpa using coeffDom_one (R := R)
    | succ n =>
      rw [QAnalogue.qBinom_succ_succ]
      have hpow : CoeffDom (q ^ (n + 1)) 0 := by
        simpa using coeffDom_prod_nonneg (Finset.range (n + 1)) (f := fun _ ↦ q) fun _ _ ↦ hq
      exact coeffDom_add_of_nonneg_left (ih n) (hpow.mul_nonneg (ih (n + 1)))

/-- Nonnegativity of `QAnalogue.intQBinom q m n` when `CoeffDom q 0`. -/
theorem coeffDom_intQBinom_nonneg {q : R⟦X⟧} (hq : CoeffDom q 0) (m n : ℤ) :
    CoeffDom (QAnalogue.intQBinom q m n) 0 := by
  rw [QAnalogue.intQBinom_def]
  split_ifs <;> [exact coeffDom_qBinom_nonneg hq m.toNat n.toNat; exact coeffDom_refl 0]
end QAnalogueNonneg

/-! ### Section 3: Integer-Indexed and Infinite Formal $q$-Pochhammer Series -/

section QPochhammerInt
variable {K : Type*} [Field K]
/-- Integer-indexed formal $q$-Pochhammer symbol $(c X^d ; X^s)_N \in K\llbracket X \rrbracket$
over a field `K`. -/
noncomputable def qPochhammerInt (c : K) (d s : ℕ) (N : ℤ) : K⟦X⟧ :=
  if 0 ≤ N then QAnalogue.qPochhammer (C c * X ^ d) (X ^ s) N.toNat
  else if 0 ≤ (d : ℤ) + N * (s : ℤ) then
    Ring.inverse (∏ j ∈ Finset.range (-N).toNat,
      (1 - C c * X ^ ((d : ℤ) + (N + j) * (s : ℤ)).toNat))
  else 0

theorem qPochhammerInt_def (c : K) (d s : ℕ) (N : ℤ) :
    qPochhammerInt c d s N =
      if 0 ≤ N then QAnalogue.qPochhammer (C c * X ^ d) (X ^ s) N.toNat
      else if 0 ≤ (d : ℤ) + N * (s : ℤ) then
        Ring.inverse (∏ j ∈ Finset.range (-N).toNat,
          (1 - C c * X ^ ((d : ℤ) + (N + j) * (s : ℤ)).toNat))
      else 0 := by rfl

@[simp, grind =] theorem qPochhammerInt_natCast (c : K) (d s : ℕ) (n : ℕ) :
    qPochhammerInt c d s (n : ℤ) = QAnalogue.qPochhammer (C c * X ^ d) (X ^ s) n := by
  simp [qPochhammerInt_def]

@[simp, grind =] theorem qPochhammerInt_zero (c : K) (d s : ℕ) :
    qPochhammerInt c d s 0 = 1 := by simpa using qPochhammerInt_natCast c d s 0

theorem qPochhammerInt_of_nonneg (c : K) (d s : ℕ) {N : ℤ} (hN : 0 ≤ N) :
    qPochhammerInt c d s N = QAnalogue.qPochhammer (C c * X ^ d) (X ^ s) N.toNat := by
  simp [qPochhammerInt_def, hN]

theorem qPochhammerInt_of_neg (c : K) (d s : ℕ) {N : ℤ} (hN : N < 0)
    (hd : 0 ≤ (d : ℤ) + N * (s : ℤ)) :
    qPochhammerInt c d s N =
      Ring.inverse (∏ j ∈ Finset.range (-N).toNat,
        (1 - C c * X ^ ((d : ℤ) + (N + j) * (s : ℤ)).toNat)) := by
  rw [qPochhammerInt_def, ite_eq_right (not_le.mpr hN), ite_eq_left hd]

/-- Identification of negative-index `qPochhammerInt` with `Ring.inverse` of the shifted finite
$q$-Pochhammer symbol $(c X^{d + N s}; X^s)_{-N}$. -/
theorem qPochhammerInt_of_neg_eq_inverse_qPochhammer (c : K) (d s : ℕ) {N : ℤ}
    (hN : N < 0) (hd : 0 ≤ (d : ℤ) + N * (s : ℤ)) :
    qPochhammerInt c d s N =
      Ring.inverse (QAnalogue.qPochhammer
        (C c * X ^ ((d : ℤ) + N * (s : ℤ)).toNat) (X ^ s) (-N).toNat) := by
  rw [qPochhammerInt_of_neg c d s hN hd, QAnalogue.qPochhammer_def]
  congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hlin : (d : ℤ) + (N + (j : ℤ)) * (s : ℤ) =
      ((d : ℤ) + N * (s : ℤ)) + (s * j : ℕ) := by push_cast; ring
  have hexp : ((d : ℤ) + (N + (j : ℤ)) * (s : ℤ)).toNat =
      ((d : ℤ) + N * (s : ℤ)).toNat + s * j := by rw [hlin]; omega
  rw [hexp, pow_add, ← mul_assoc, pow_mul]

private lemma isUnit_qPochhammer_monomial {c : K} {d s : ℕ} (hc : 1 ≤ d ∨ c ≠ 1) (n : ℕ) :
    IsUnit (QAnalogue.qPochhammer (C c * X ^ d) (X ^ s) n) := by
  rw [isUnit_iff_constantCoeff, QAnalogue.qPochhammer_def, map_prod, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]; intro k _
  rw [map_sub, map_one, map_mul, map_mul, constantCoeff_C, mul_assoc c, ← map_mul, ← pow_mul,
    ← pow_add]
  rcases Nat.eq_zero_or_pos (d + s * k) with hzero | hpos
  · rw [hzero, pow_zero, map_one, mul_one]; exact sub_ne_zero.mpr (hc.resolve_left (by omega)).symm
  · rw [map_pow, constantCoeff_X, zero_pow hpos.ne', mul_zero, sub_zero]; exact one_ne_zero

/-- `qPochhammerInt c d s N` is a unit in `K⟦X⟧` whenever `0 ≤ d + N * s` and either
`(1 ≤ d ∧ 1 ≤ d + N * s)` or `c ≠ 1`. -/
theorem isUnit_qPochhammerInt {c : K} {d s : ℕ} {N : ℤ}
    (hd : 0 ≤ (d : ℤ) + N * (s : ℤ))
    (hc : (1 ≤ d ∧ 1 ≤ (d : ℤ) + N * (s : ℤ)) ∨ c ≠ 1) :
    IsUnit (qPochhammerInt c d s N) := by
  rcases le_or_gt 0 N with hN | hN
  · rw [qPochhammerInt_of_nonneg c d s hN]
    exact isUnit_qPochhammer_monomial (hc.imp_left And.left) N.toNat
  · rw [qPochhammerInt_of_neg_eq_inverse_qPochhammer c d s hN hd, isUnit_ringInverse]
    exact isUnit_qPochhammer_monomial (hc.imp_left fun h ↦ by omega) (-N).toNat

/-- Right-step recurrence $(c X^d ; X^s)_{N + 1} = (c X^d ; X^s)_N (1 - c X^{d + N s})$. -/
theorem qPochhammerInt_add_one {c : K} {d s : ℕ} {N : ℤ}
    (hd : 0 ≤ (d : ℤ) + N * (s : ℤ))
    (hc : (1 ≤ d ∧ 1 ≤ (d : ℤ) + N * (s : ℤ)) ∨ c ≠ 1) :
    qPochhammerInt c d s (N + 1) =
      qPochhammerInt c d s N * (1 - C c * X ^ ((d : ℤ) + N * (s : ℤ)).toNat) := by
  rcases le_or_gt 0 N with hN | hN
  · rw [qPochhammerInt_of_nonneg c d s (by omega), qPochhammerInt_of_nonneg c d s hN,
      show (N + 1).toNat = N.toNat + 1 by omega, QAnalogue.qPochhammer_succ_right]; congr 2
    have hlin : (d : ℤ) + N * (s : ℤ) = ((d + s * N.toNat : ℕ) : ℤ) := by
      have hNeq : N = (N.toNat : ℤ) := (Int.toNat_of_nonneg hN).symm
      conv_lhs => rw [hNeq]
      push_cast; ring
    rw [hlin, Int.toNat_natCast, pow_add, pow_mul, mul_assoc]
  · set d' : ℕ := ((d : ℤ) + N * (s : ℤ)).toNat
    have hu1 : IsUnit (1 - C c * (X : K⟦X⟧) ^ d') := by
      simpa [QAnalogue.qPochhammer_one] using
        isUnit_qPochhammer_monomial (K := K) (c := c) (d := d') (s := s)
          (hc.imp (fun h ↦ by omega) id) 1
    rcases eq_or_lt_of_le (by omega : N + 1 ≤ 0) with hzero | hneg1
    · obtain rfl : N = -1 := by omega
      simp only [neg_add_cancel, qPochhammerInt_zero]
      rw [qPochhammerInt_of_neg_eq_inverse_qPochhammer c d s (by omega) hd]
      simp only [neg_neg, Int.toNat_one, QAnalogue.qPochhammer_one]
      exact (Ring.inverse_mul_cancel _ hu1).symm
    · have hd_next : 0 ≤ (d : ℤ) + (N + 1) * (s : ℤ) := by
        have hs0 : (0 : ℤ) ≤ s := by omega
        linarith
      rw [qPochhammerInt_of_neg_eq_inverse_qPochhammer c d s hneg1 hd_next,
        qPochhammerInt_of_neg_eq_inverse_qPochhammer c d s hN hd]
      have hk : (-N).toNat = (-(N + 1)).toNat + 1 := by omega
      have hd'_next : ((d : ℤ) + (N + 1) * (s : ℤ)).toNat = d' + s := by
        have hlin : (d : ℤ) + (N + 1) * (s : ℤ) = ((d : ℤ) + N * (s : ℤ)) + (s : ℤ) := by ring
        rw [hlin]; omega
      rw [hk, QAnalogue.qPochhammer_succ_left, mul_assoc (C c), ← pow_add, ← hd'_next,
        Ring.inverse_mul (Or.inl hu1), mul_assoc, Ring.inverse_mul_cancel _ hu1, mul_one]

/-- `(-X^2; X)_{L - 2}` is a unit in `K⟦X⟧` for every `1 ≤ L`. -/
theorem isUnit_qPochhammerInt_neg_one_two {L : ℕ} (hL : 1 ≤ L) :
    IsUnit (qPochhammerInt (-1 : K) 2 1 ((L : ℤ) - 2)) :=
  isUnit_qPochhammerInt (by omega) (Or.inl ⟨by decide, by omega⟩)

/-- `(-X^3; X)_{L - 4}` is a unit in `K⟦X⟧` for every `1 ≤ L` in characteristic zero. -/
theorem isUnit_qPochhammerInt_neg_one_three [CharZero K] {L : ℕ} (hL : 1 ≤ L) :
    IsUnit (qPochhammerInt (-1 : K) 3 1 ((L : ℤ) - 4)) :=
  isUnit_qPochhammerInt (by omega) (Or.inr (by norm_num))

end QPochhammerInt

section QPochhammerInfSeries
variable {R : Type*} [CommRing R]

/-- Infinite formal $q$-Pochhammer series $(a; X^s)_\infty = \prod_{k=0}^\infty (1 - a X^{s k})
\in R\llbracket X \rrbracket$ for $s \ge 1$, totalized to $0$ when $s = 0$. -/
noncomputable def qPochhammerInfSeries (a : R⟦X⟧) (s : ℕ) : R⟦X⟧ :=
  if s = 0 then 0 else mk fun n ↦ coeff n (QAnalogue.qPochhammer a (X ^ s) (n + 1))

theorem qPochhammerInfSeries_def (a : R⟦X⟧) (s : ℕ) :
    qPochhammerInfSeries a s =
      if s = 0 then 0 else mk fun n ↦ coeff n (QAnalogue.qPochhammer a (X ^ s) (n + 1)) := by rfl

@[simp, grind =] theorem qPochhammerInfSeries_zero_right (a : R⟦X⟧) :
    qPochhammerInfSeries a 0 = 0 := by simp [qPochhammerInfSeries_def]

theorem coeff_qPochhammerInfSeries (a : R⟦X⟧) (s : ℕ) (hs : 1 ≤ s) (n : ℕ) :
    coeff n (qPochhammerInfSeries a s) =
      coeff n (QAnalogue.qPochhammer a (X ^ s) (n + 1)) := by
  rw [qPochhammerInfSeries_def, ite_eq_right (by omega), coeff_mk]

theorem coeff_qPochhammerInfSeries_eq_of_lt (a : R⟦X⟧) (s : ℕ) (hs : 1 ≤ s) {n M : ℕ}
    (hM : n < M) :
    coeff n (qPochhammerInfSeries a s) = coeff n (QAnalogue.qPochhammer a (X ^ s) M) := by
  rw [coeff_qPochhammerInfSeries a s hs, QAnalogue.qPochhammer_def, QAnalogue.qPochhammer_def]; symm
  refine coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono hM) fun i hi ↦ ?_
  rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi
  rw [sub_sub_cancel_left, ← pow_mul]
  have hle : n + 1 ≤ s * i := (by omega : n + 1 ≤ 1 * i).trans (Nat.mul_le_mul_right i hs)
  exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) hle) a)

theorem X_pow_dvd_qPochhammerInfSeries_sub (a : R⟦X⟧) (s : ℕ) (hs : 1 ≤ s) {n M : ℕ}
    (hM : n < M) :
    X ^ (n + 1) ∣ qPochhammerInfSeries a s - QAnalogue.qPochhammer a (X ^ s) M := by
  rw [X_pow_dvd_iff]; intro k hk
  rw [map_sub, coeff_qPochhammerInfSeries_eq_of_lt a s hs (M := M) (by omega), sub_self]

@[simp, grind =] theorem constantCoeff_qPochhammerInfSeries (a : R⟦X⟧) (s : ℕ) (hs : 1 ≤ s) :
    constantCoeff (qPochhammerInfSeries a s) = 1 - constantCoeff a := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_qPochhammerInfSeries a s hs,
    QAnalogue.qPochhammer_one, coeff_zero_eq_constantCoeff, map_sub, map_one]

theorem constantCoeff_qPochhammerInfSeries_of_eq_zero {a : R⟦X⟧} (ha : constantCoeff a = 0)
    (s : ℕ) (hs : 1 ≤ s) : constantCoeff (qPochhammerInfSeries a s) = 1 := by
  rw [constantCoeff_qPochhammerInfSeries a s hs, ha, sub_zero]

@[simp, grind =] theorem qPochhammerInfSeries_zero_left (s : ℕ) (hs : 1 ≤ s) :
    qPochhammerInfSeries (0 : R⟦X⟧) s = 1 := by
  ext n; rw [coeff_qPochhammerInfSeries _ s hs, QAnalogue.qPochhammer_def]; simp

/-- Ring homomorphisms commute with `qPochhammerInfSeries`. -/
theorem map_qPochhammerInfSeries {S : Type*} [CommRing S] (φ : R →+* S)
    (a : R⟦X⟧) (s : ℕ) :
    map φ (qPochhammerInfSeries a s) = qPochhammerInfSeries (map φ a) s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · ext n
    rw [coeff_map, coeff_qPochhammerInfSeries _ s hs, coeff_qPochhammerInfSeries _ s hs,
      ← coeff_map, QAnalogue.map_qPochhammer]; simp

/-- `HasProd` bridge: $\prod_{k=0}^\infty (1 - a X^{s k})$ converges in
`PowerSeries.WithPiTopology` to `qPochhammerInfSeries a s`. -/
theorem hasProd_qPochhammerInfSeries [TopologicalSpace R] (a : R⟦X⟧) (s : ℕ) (hs : 1 ≤ s) :
    HasProd (fun k : ℕ ↦ 1 - a * (X ^ s) ^ k) (qPochhammerInfSeries a s) := by
  have hq : constantCoeff ((X : R⟦X⟧) ^ s) = 0 := by
    rw [map_pow, constantCoeff_X, zero_pow (by omega)]
  simpa [qPochhammerInfSeries_def, show s ≠ 0 by omega, QAnalogue.qPochhammer_def] using
    hasProd_one_sub_mul_pow a hq

theorem multipliable_qPochhammerInfSeries [TopologicalSpace R] (a : R⟦X⟧) (s : ℕ) (hs : 1 ≤ s) :
    Multipliable fun k : ℕ ↦ 1 - a * (X ^ s) ^ k :=
  (hasProd_qPochhammerInfSeries a s hs).multipliable

theorem qPochhammerInfSeries_eq_tprod [TopologicalSpace R] [T2Space R]
    (a : R⟦X⟧) (s : ℕ) (hs : 1 ≤ s) :
    qPochhammerInfSeries a s = ∏' k : ℕ, (1 - a * (X ^ s) ^ k) :=
  (hasProd_qPochhammerInfSeries a s hs).tprod_eq.symm

/-- Unit invertibility of `qPochhammerInfSeries a s` when `constantCoeff a = 0` and `1 ≤ s`. -/
theorem isUnit_qPochhammerInfSeries {a : R⟦X⟧} (ha : constantCoeff a = 0) (s : ℕ) (hs : 1 ≤ s) :
    IsUnit (qPochhammerInfSeries a s) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_qPochhammerInfSeries_of_eq_zero ha s hs]
  exact isUnit_one

theorem mul_invOfUnit_qPochhammerInfSeries {a : R⟦X⟧} (ha : constantCoeff a = 0)
    (s : ℕ) (hs : 1 ≤ s) :
    qPochhammerInfSeries a s * (qPochhammerInfSeries a s).invOfUnit 1 = 1 :=
  mul_invOfUnit _ 1 (constantCoeff_qPochhammerInfSeries_of_eq_zero ha s hs)

theorem invOfUnit_mul_qPochhammerInfSeries {a : R⟦X⟧} (ha : constantCoeff a = 0)
    (s : ℕ) (hs : 1 ≤ s) :
    (qPochhammerInfSeries a s).invOfUnit 1 * qPochhammerInfSeries a s = 1 :=
  invOfUnit_mul _ 1 (constantCoeff_qPochhammerInfSeries_of_eq_zero ha s hs)

private lemma coeff_eq_of_X_pow_dvd_sub {f g : R⟦X⟧} {n : ℕ} (h : X ^ (n + 1) ∣ f - g) :
    coeff n f = coeff n g := by
  have h0 := X_pow_dvd_iff.mp h n (Nat.lt_succ_self n); rwa [map_sub, sub_eq_zero] at h0

private lemma coeff_mul_eq_of_X_pow_dvd {P Q P₀ Q₀ : R⟦X⟧} {n : ℕ}
    (hP : X ^ (n + 1) ∣ P - P₀) (hQ : X ^ (n + 1) ∣ Q - Q₀) :
    coeff n (P * Q) = coeff n (P₀ * Q₀) :=
  coeff_eq_of_X_pow_dvd_sub <| by
    rw [show P * Q - P₀ * Q₀ = (P - P₀) * Q + P₀ * (Q - Q₀) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hP Q) (dvd_mul_of_dvd_right hQ P₀)

/-- One-step shift factorization $(a; X^s)_\infty = (1 - a) (a X^s; X^s)_\infty$. -/
theorem qPochhammerInfSeries_step (a : R⟦X⟧) (s : ℕ) (hs : 1 ≤ s) :
    qPochhammerInfSeries a s = (1 - a) * qPochhammerInfSeries (a * X ^ s) s := by
  ext n
  rw [coeff_qPochhammerInfSeries_eq_of_lt a s hs (Nat.lt_succ_of_lt (Nat.lt_succ_self n)),
    QAnalogue.qPochhammer_succ_left a (X ^ s) (n + 1)]
  exact (coeff_eq_of_X_pow_dvd_sub (mul_sub (1 - a) _ _ ▸ dvd_mul_of_dvd_right
    (X_pow_dvd_qPochhammerInfSeries_sub (a * X ^ s) s hs (Nat.lt_succ_self n)) (1 - a))).symm

/-- `m`-step shift factorization $(a; X^s)_\infty = (a; X^s)_m (a X^{s m}; X^s)_\infty$. -/
theorem qPochhammerInfSeries_mul_shift (a : R⟦X⟧) (s : ℕ) (hs : 1 ≤ s) (m : ℕ) :
    qPochhammerInfSeries a s =
      QAnalogue.qPochhammer a (X ^ s) m * qPochhammerInfSeries (a * (X ^ s) ^ m) s := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [qPochhammerInfSeries_step a s hs, ih (a * X ^ s), ← mul_assoc,
      ← QAnalogue.qPochhammer_succ_left]; congr 2; rw [mul_assoc, ← pow_succ']

/-- Even-odd index factorization $(a; X^s)_\infty = (a; X^{2 s})_\infty (a X^s; X^{2 s})_\infty$. -/
theorem qPochhammerInfSeries_even_odd (a : R⟦X⟧) (s : ℕ) (hs : 1 ≤ s) :
    qPochhammerInfSeries a s =
      qPochhammerInfSeries a (2 * s) * qPochhammerInfSeries (a * X ^ s) (2 * s) := by
  ext n
  have hprod :
      QAnalogue.qPochhammer a (X ^ s) (2 * (n + 1)) =
        QAnalogue.qPochhammer a (X ^ (2 * s)) (n + 1) *
          QAnalogue.qPochhammer (a * X ^ s) (X ^ (2 * s)) (n + 1) := by
    clear * -
    induction n with
    | zero =>
      rw [show 2 * (0 + 1) = 2 from rfl, QAnalogue.qPochhammer_succ_right,
        QAnalogue.qPochhammer_one, QAnalogue.qPochhammer_one, QAnalogue.qPochhammer_one, pow_one]
    | succ k ih =>
      rw [show 2 * (k + 2) = 2 * (k + 1) + 1 + 1 by omega,
        QAnalogue.qPochhammer_succ_right a _ (2 * (k + 1) + 1),
        QAnalogue.qPochhammer_succ_right a _ (2 * (k + 1)), ih,
        QAnalogue.qPochhammer_succ_right a (X ^ (2 * s)) (k + 1),
        QAnalogue.qPochhammer_succ_right (a * X ^ s) (X ^ (2 * s)) (k + 1)]
      have heven : ((X : R⟦X⟧) ^ s) ^ (2 * (k + 1)) = ((X : R⟦X⟧) ^ (2 * s)) ^ (k + 1) := by
        rw [← pow_mul, ← pow_mul]; congr 1; ring
      have hodd : a * ((X : R⟦X⟧) ^ s) ^ (2 * (k + 1) + 1) =
          a * X ^ s * ((X : R⟦X⟧) ^ (2 * s)) ^ (k + 1) := by
        rw [mul_assoc, ← pow_mul, ← pow_mul, ← pow_add]; congr 2; ring
      rw [heven, hodd]; ring
  rw [coeff_qPochhammerInfSeries_eq_of_lt a s hs (by omega : n < 2 * (n + 1)), hprod]
  exact (coeff_mul_eq_of_X_pow_dvd
    (X_pow_dvd_qPochhammerInfSeries_sub a (2 * s) (by omega) (Nat.lt_succ_self n))
    (X_pow_dvd_qPochhammerInfSeries_sub (a * X ^ s) (2 * s) (by omega) (Nat.lt_succ_self n))).symm

/-- Difference-of-squares product identity
$(a; X^s)_\infty (-a; X^s)_\infty = (a^2; X^{2 s})_\infty$. -/
theorem qPochhammerInfSeries_mul_neg (a : R⟦X⟧) (s : ℕ) (hs : 1 ≤ s) :
    qPochhammerInfSeries a s * qPochhammerInfSeries (-a) s =
      qPochhammerInfSeries (a ^ 2) (2 * s) := by
  ext n
  have hprod :
      QAnalogue.qPochhammer a (X ^ s) (n + 1) * QAnalogue.qPochhammer (-a) (X ^ s) (n + 1) =
        QAnalogue.qPochhammer (a ^ 2) (X ^ (2 * s)) (n + 1) := by
    rw [QAnalogue.qPochhammer_def, QAnalogue.qPochhammer_def, QAnalogue.qPochhammer_def,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← pow_mul, ← pow_mul, show 2 * s * k = 2 * (s * k) by ring, pow_mul' (X : R⟦X⟧) 2]; ring
  rw [coeff_qPochhammerInfSeries _ (2 * s) (by omega), ← hprod]
  exact coeff_mul_eq_of_X_pow_dvd
    (X_pow_dvd_qPochhammerInfSeries_sub a s hs (Nat.lt_succ_self n))
    (X_pow_dvd_qPochhammerInfSeries_sub (-a) s hs (Nat.lt_succ_self n))

/-- **Euler's $q$-Pochhammer identity**: $(-X; X)_\infty (X; X^2)_\infty = 1$ in $R\llbracket X
\rrbracket$ over any commutative ring `R`. -/
theorem euler_qPochhammerInfSeries :
    qPochhammerInfSeries (-X : R⟦X⟧) 1 * qPochhammerInfSeries (X : R⟦X⟧) 2 = 1 := by
  have hsplit : qPochhammerInfSeries (X : R⟦X⟧) 1 =
      qPochhammerInfSeries (X : R⟦X⟧) 2 * qPochhammerInfSeries ((X : R⟦X⟧) ^ 2) 2 := by
    simpa only [Nat.mul_one, pow_one, ← sq] using
      qPochhammerInfSeries_even_odd (X : R⟦X⟧) 1 (by decide)
  have hsq : qPochhammerInfSeries (X : R⟦X⟧) 1 * qPochhammerInfSeries (-X : R⟦X⟧) 1 =
      qPochhammerInfSeries ((X : R⟦X⟧) ^ 2) 2 :=
    qPochhammerInfSeries_mul_neg (X : R⟦X⟧) 1 (by decide)
  refine (isUnit_qPochhammerInfSeries (R := R) (a := X ^ 2) (by simp) 2
    (by decide)).mul_left_cancel ?_
  calc qPochhammerInfSeries ((X : R⟦X⟧) ^ 2) 2 *
        (qPochhammerInfSeries (-X : R⟦X⟧) 1 * qPochhammerInfSeries (X : R⟦X⟧) 2)
      = (qPochhammerInfSeries (X : R⟦X⟧) 2 * qPochhammerInfSeries ((X : R⟦X⟧) ^ 2) 2) *
          qPochhammerInfSeries (-X : R⟦X⟧) 1 := by ring
    _ = qPochhammerInfSeries (X : R⟦X⟧) 1 * qPochhammerInfSeries (-X : R⟦X⟧) 1 := by rw [← hsplit]
    _ = qPochhammerInfSeries ((X : R⟦X⟧) ^ 2) 2 * 1 := by rw [hsq, mul_one]

/-- Commuted form of Euler's identity: $(X; X^2)_\infty (-X; X)_\infty = 1$. -/
theorem mul_euler_qPochhammerInfSeries :
    qPochhammerInfSeries (X : R⟦X⟧) 2 * qPochhammerInfSeries (-X : R⟦X⟧) 1 = 1 := by
  rw [mul_comm, euler_qPochhammerInfSeries]

/-- Identification $(-X; X)_\infty = ((X; X^2)_\infty)^{-1}$ via `PowerSeries.invOfUnit`. -/
theorem qPochhammerInfSeries_neg_X_eq_invOfUnit :
    qPochhammerInfSeries (-X : R⟦X⟧) 1 = (qPochhammerInfSeries (X : R⟦X⟧) 2).invOfUnit 1 := by
  refine (isUnit_qPochhammerInfSeries (R := R) (a := X) (by simp) 2 (by decide)).mul_right_cancel ?_
  rw [euler_qPochhammerInfSeries,
    invOfUnit_mul_qPochhammerInfSeries (R := R) (a := X) (by simp) 2 (by decide)]

private lemma constantCoeff_qPochhammer_eq_one {a q : R⟦X⟧} (ha0 : constantCoeff a = 0) (L : ℕ) :
    constantCoeff (QAnalogue.qPochhammer a q L) = 1 := by
  rw [QAnalogue.qPochhammer_def, map_prod]; exact Finset.prod_eq_one fun k _ ↦ by simp [ha0]

/-- Coefficient stabilization of finite $q$-Pochhammer inverses for `n < M`. -/
theorem coeff_invOfUnit_qPochhammer_eq_of_lt {a : R⟦X⟧} (ha0 : constantCoeff a = 0)
    (s : ℕ) (hs : 1 ≤ s) {n M : ℕ} (hM : n < M) :
    coeff n ((qPochhammerInfSeries a s).invOfUnit 1) =
      coeff n ((QAnalogue.qPochhammer a (X ^ s) M).invOfUnit 1) := by
  set P := qPochhammerInfSeries a s; set Q := QAnalogue.qPochhammer a (X ^ s) M
  refine coeff_eq_of_X_pow_dvd_sub ?_
  have hP := mul_invOfUnit_qPochhammerInfSeries ha0 s hs
  have hQ := mul_invOfUnit Q 1 (constantCoeff_qPochhammer_eq_one ha0 M)
  have hdiff : P.invOfUnit 1 - Q.invOfUnit 1 = -(P - Q) * (P.invOfUnit 1 * Q.invOfUnit 1) := by
    calc P.invOfUnit 1 - Q.invOfUnit 1
        = P.invOfUnit 1 * (Q * Q.invOfUnit 1) - (P * P.invOfUnit 1) * Q.invOfUnit 1 := by
            rw [hQ, hP, mul_one, one_mul]
      _ = -(P - Q) * (P.invOfUnit 1 * Q.invOfUnit 1) := by ring
  rw [hdiff]
  exact dvd_mul_of_dvd_left (dvd_neg.mpr (X_pow_dvd_qPochhammerInfSeries_sub a s hs hM)) _

/-- Coefficientwise convergence $\lim_{L \to \infty} \begin{bmatrix} L \\ m \end{bmatrix}_{X^s} =
\frac{1}{(X^s; X^s)_m}$ whenever $n \le L - m$ and $m \le L$. -/
theorem coeff_qBinom_eq_coeff_invOfUnit_qPochhammer (s : ℕ) (hs : 1 ≤ s)
    {n L m : ℕ} (hLm : n ≤ L - m) (hmL : m ≤ L) :
    coeff n (QAnalogue.qBinom ((X : R⟦X⟧) ^ s) L m) =
      coeff n ((QAnalogue.qPochhammer ((X : R⟦X⟧) ^ s) (X ^ s) m).invOfUnit 1) := by
  set q : R⟦X⟧ := X ^ s
  have hq0 : constantCoeff q = 0 := by simp [q, zero_pow (by omega : s ≠ 0)]
  have hdvd_sub : ∀ {A B : ℕ}, A ≤ B → q ^ (A + 1) ∣
      QAnalogue.qPochhammer q q B - QAnalogue.qPochhammer q q A := by
    intro A B hAB; obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hAB
    rw [QAnalogue.qPochhammer_add, ← mul_sub_one, ← pow_succ']
    refine dvd_mul_of_dvd_right ?_ _; clear hAB
    induction t with
    | zero => simp
    | succ t ih =>
      rw [QAnalogue.qPochhammer_succ_right,
        show QAnalogue.qPochhammer (q ^ (A + 1)) q t * (1 - q ^ (A + 1) * q ^ t) - 1 =
          (QAnalogue.qPochhammer (q ^ (A + 1)) q t - 1) -
            q ^ (A + 1) * (QAnalogue.qPochhammer (q ^ (A + 1)) q t * q ^ t) by ring]
      exact dvd_sub ih (dvd_mul_right _ _)
  refine coeff_eq_of_X_pow_dvd_sub ?_
  have hdvd_mul : X ^ (n + 1) ∣ (QAnalogue.qPochhammer q q m * QAnalogue.qPochhammer q q (L - m)) *
      (QAnalogue.qBinom q L m - (QAnalogue.qPochhammer q q m).invOfUnit 1) := by
    have hrew : (QAnalogue.qPochhammer q q m * QAnalogue.qPochhammer q q (L - m)) *
        (QAnalogue.qBinom q L m - (QAnalogue.qPochhammer q q m).invOfUnit 1) =
        (QAnalogue.qPochhammer q q L - QAnalogue.qPochhammer q q n) -
          (QAnalogue.qPochhammer q q (L - m) - QAnalogue.qPochhammer q q n) := by
      rw [mul_sub,
        show (QAnalogue.qPochhammer q q m * QAnalogue.qPochhammer q q (L - m)) *
            QAnalogue.qBinom q L m =
          QAnalogue.qBinom q L m * QAnalogue.qPochhammer q q m *
            QAnalogue.qPochhammer q q (L - m) by ring,
        QAnalogue.qBinom_mul_qPochhammer_mul_qPochhammer q hmL,
        mul_right_comm _ (QAnalogue.qPochhammer q q (L - m)),
        mul_invOfUnit _ 1 (constantCoeff_qPochhammer_eq_one hq0 m), one_mul]; ring
    rw [hrew]
    exact (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hq0) (n + 1)).trans
      (dvd_sub (hdvd_sub (by omega)) (hdvd_sub hLm))
  obtain ⟨u, hu⟩ : IsUnit (QAnalogue.qPochhammer q q m * QAnalogue.qPochhammer q q (L - m)) := by
    rw [isUnit_iff_constantCoeff, map_mul, constantCoeff_qPochhammer_eq_one hq0,
      constantCoeff_qPochhammer_eq_one hq0, mul_one]; exact isUnit_one
  rw [← hu] at hdvd_mul
  simpa only [← mul_assoc, Units.inv_mul, one_mul] using
    dvd_mul_of_dvd_right hdvd_mul (u⁻¹ : (R⟦X⟧)ˣ).val

/-- Nonnegativity of `(-a; q)_L` when `CoeffDom a 0` and `CoeffDom q 0`. -/
theorem coeffDom_qPochhammer_neg_nonneg [PartialOrder R] [IsOrderedRing R]
    {a q : R⟦X⟧} (ha : CoeffDom a 0) (hq : CoeffDom q 0) (L : ℕ) :
    CoeffDom (QAnalogue.qPochhammer (-a) q L) 0 := by
  rw [QAnalogue.qPochhammer_def]; refine coeffDom_prod_nonneg (Finset.range L) fun k _ ↦ ?_
  rw [neg_mul, sub_neg_eq_add]
  have hqk : CoeffDom (q ^ k) 0 := by
    simpa using coeffDom_prod_nonneg (Finset.range k) (f := fun _ ↦ q) fun _ _ ↦ hq
  exact coeffDom_add_of_nonneg_right coeffDom_one (ha.mul_nonneg hqk)

/-- Nonnegativity of `((a; q)_L)^{-1}` for `constantCoeff a = 0`, `CoeffDom a 0`, `CoeffDom q 0`. -/
theorem coeffDom_invOfUnit_qPochhammer_nonneg [PartialOrder R] [IsOrderedRing R]
    {a q : R⟦X⟧} (ha0 : constantCoeff a = 0) (ha : CoeffDom a 0) (hq : CoeffDom q 0) (L : ℕ) :
    CoeffDom ((QAnalogue.qPochhammer a q L).invOfUnit 1) 0 := by
  have heq : (QAnalogue.qPochhammer a q L).invOfUnit 1 =
      ∏ k ∈ Finset.range L, (1 - a * q ^ k).invOfUnit 1 := by
    have hu : IsUnit (QAnalogue.qPochhammer a q L) :=
      isUnit_iff_constantCoeff.mpr <| by
        rw [constantCoeff_qPochhammer_eq_one ha0 L]; exact isUnit_one
    refine hu.mul_left_cancel ?_
    rw [mul_invOfUnit _ 1 (constantCoeff_qPochhammer_eq_one ha0 L), QAnalogue.qPochhammer_def,
      ← Finset.prod_mul_distrib]
    exact (Finset.prod_eq_one fun k _ ↦ mul_invOfUnit _ 1 (by simp [ha0])).symm
  rw [heq]; refine coeffDom_prod_nonneg (Finset.range L) fun k _ ↦ ?_
  have hqk : CoeffDom (q ^ k) 0 := by
    simpa using coeffDom_prod_nonneg (Finset.range k) (f := fun _ ↦ q) fun _ _ ↦ hq
  exact coeffDom_invOfUnit_one_sub_nonneg (ha.mul_nonneg hqk)

/-- Nonnegativity of `(-a; X^s)_\infty` when `CoeffDom a 0`. -/
theorem coeffDom_qPochhammerInfSeries_neg_nonneg [PartialOrder R] [IsOrderedRing R]
    {a : R⟦X⟧} (ha : CoeffDom a 0) (s : ℕ) :
    CoeffDom (qPochhammerInfSeries (-a) s) 0 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [coeffDom_refl]
  · intro n
    rw [coeff_qPochhammerInfSeries _ s hs]
    exact coeffDom_qPochhammer_neg_nonneg ha (coeffDom_X_pow s) (n + 1) n

/-- Nonnegativity of `((a; X^s)_\infty)^{-1}` when `constantCoeff a = 0`, `CoeffDom a 0`,
and `1 ≤ s`. -/
theorem coeffDom_invOfUnit_qPochhammerInfSeries_nonneg [PartialOrder R] [IsOrderedRing R]
    {a : R⟦X⟧} (ha0 : constantCoeff a = 0) (ha : CoeffDom a 0) (s : ℕ) (hs : 1 ≤ s) :
    CoeffDom ((qPochhammerInfSeries a s).invOfUnit 1) 0 := fun n ↦ by
  rw [coeff_invOfUnit_qPochhammer_eq_of_lt ha0 s hs (Nat.lt_succ_self n)]
  exact coeffDom_invOfUnit_qPochhammer_nonneg ha0 ha (coeffDom_X_pow s) (n + 1) n

end QPochhammerInfSeries
end PowerSeries

end
