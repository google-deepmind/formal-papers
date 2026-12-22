module

public import PaperLib.Algebra.Polynomial.FiniteDifference
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Binomial Transform and Boyadzhiev Finite-Difference Identities

This module develops the discrete binomial transform `PaperLib.Combinatorics.binomialTransform`
over an arbitrary additive commutative monoid `M` and the inverse binomial transform
`PaperLib.Combinatorics.invBinomialTransform` over an arbitrary additive commutative group `M`,
together with binomial inversion, iterated unit-step backward differences
`(backwardDiff (1 : ℕ))^[m]` on `ℕ`, Boyadzhiev's binomial-difference and product transformation
identities, a characteristic-zero harmonic alternating binomial sum, and Euler's polynomial and
rational binomial transformations.

## Main declarations

- **Definitions and basic APIs (`PaperLib.Combinatorics`)**:
  `PaperLib.Combinatorics.binomialTransform`, `binomialTransform_nsmul_apply`,
  `binomialTransform_def`, `binomialTransform_apply`, `binomialTransform_zero_index`,
  `map_binomialTransform`, `binomialTransform_zero`, `binomialTransform_add`,
  `binomialTransform_neg`, `binomialTransform_sub`, `binomialTransform_smul`,
  `binomialTransform_congr`, `binomialTransform_const`, `binomialTransform_pow`,
  `PaperLib.Combinatorics.invBinomialTransform`, `invBinomialTransform_zsmul_def`,
  `invBinomialTransform_zsmul_apply`, `invBinomialTransform_def`, `invBinomialTransform_apply`,
  `invBinomialTransform_zero_index`, `map_invBinomialTransform`, `invBinomialTransform_zero`,
  `invBinomialTransform_add`, `invBinomialTransform_neg`, `invBinomialTransform_sub`,
  `invBinomialTransform_smul`, `invBinomialTransform_congr`, `invBinomialTransform_const`,
  `invBinomialTransform_pow`.
- **Binomial inversion**: `PaperLib.Combinatorics.invBinomialTransform_binomialTransform`,
  `PaperLib.Combinatorics.binomialTransform_invBinomialTransform`,
  `PaperLib.Combinatorics.binomialTransform_eq_iff`.
- **Iterated backward differences on `ℕ` and Boyadzhiev identities**:
  `PaperLib.Combinatorics.backwardDiff_nat_iterate_eq_sum_range`,
  `PaperLib.Combinatorics.backwardDiff_nat_iterate_eq_sum_range_le`,
  `PaperLib.Combinatorics.choose_mul_backwardDiff_nat_iterate`,
  `PaperLib.Combinatorics.sum_choose_mul_choose_eq_choose_mul_backwardDiff`,
  `PaperLib.Combinatorics.sum_Icc_choose_sub_eq_backwardDiff`,
  `PaperLib.Combinatorics.sum_Icc_choose_mul_choose_neg_one_pow_div`.
- **Boyadzhiev product transformations and Euler transforms**:
  `PaperLib.Combinatorics.sum_choose_mul_eq_sum_choose_mul_backwardDiff`,
  `PaperLib.Combinatorics.sum_choose_mul_eq_double_sum`,
  `PaperLib.Combinatorics.sum_choose_mul_pow_eq_sum_backwardDiff`,
  `PaperLib.Combinatorics.euler_binomialTransform_poly`,
  `PaperLib.Combinatorics.euler_binomialTransform_poly_div`.
- **Concrete domain evaluations**: `PaperLib.Combinatorics.binomialTransform_one_eq_two_pow`,
  `PaperLib.Combinatorics.backwardDiff_nat_iterate_two_pow`,
  `PaperLib.Combinatorics.backwardDiff_nat_iterate_two_pow_one_zero`.

## References

* R. Sanchez Peregrino, *New proofs of some theorems for binomial transform and Fibonacci
  powers*, arXiv:2204.02194 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics

section AddCommMonoid

variable {M : Type*} [AddCommMonoid M]

/-- The binomial transform of a sequence `a : ℕ → M` over an additive commutative monoid `M`,
defined at index `n` by $\mathcal{B}(a)_n = \sum_{k=0}^{n} \binom{n}{k} \cdot a_k$. -/
@[expose]
def binomialTransform (a : ℕ → M) (n : ℕ) : M :=
  ∑ k ∈ Finset.range (n + 1), n.choose k • a k

/-- Pointwise additive expansion of `PaperLib.Combinatorics.binomialTransform` in terms of
natural-number scalar multiplication. -/
theorem binomialTransform_nsmul_apply (a : ℕ → M) (n : ℕ) :
    binomialTransform a n = ∑ k ∈ Finset.range (n + 1), n.choose k • a k :=
  rfl

/-- Evaluation of `binomialTransform a` at index `0`: $\mathcal{B}(a)_0 = a_0$. -/
theorem binomialTransform_zero_index (a : ℕ → M) :
    binomialTransform a 0 = a 0 := by
  simp [binomialTransform]

/-- Compatibility of `binomialTransform` with additive monoid homomorphisms. -/
theorem map_binomialTransform {S F : Type*} [AddCommMonoid S] [FunLike F M S]
    [AddMonoidHomClass F M S] (f : F) (a : ℕ → M) (n : ℕ) :
    f (binomialTransform a n) = binomialTransform (f ∘ a) n := by
  simp [binomialTransform, map_sum, map_nsmul]

@[simp]
theorem binomialTransform_zero :
    binomialTransform (0 : ℕ → M) = 0 := by
  ext n
  simp [binomialTransform]

@[simp]
theorem binomialTransform_add (a b : ℕ → M) :
    binomialTransform (a + b) = binomialTransform a + binomialTransform b := by
  ext n
  simp [binomialTransform, Finset.sum_add_distrib]

@[simp]
theorem binomialTransform_smul {R : Type*} [DistribSMul R M] (c : R) (a : ℕ → M) :
    binomialTransform (c • a) = c • binomialTransform a := by
  ext n
  simp only [binomialTransform, Pi.smul_apply]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact (map_nsmul (DistribSMul.toAddMonoidHom M c) (n.choose k) (a k)).symm

/-- Congruence of `PaperLib.Combinatorics.binomialTransform`: `binomialTransform a n` depends
only on `a k` for `k ≤ n`. -/
theorem binomialTransform_congr {a b : ℕ → M} {n : ℕ} (h : ∀ k ≤ n, a k = b k) :
    binomialTransform a n = binomialTransform b n := by
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

end AddCommMonoid

section AddCommGroup

variable {M : Type*} [AddCommGroup M]

@[simp]
theorem binomialTransform_neg (a : ℕ → M) :
    binomialTransform (-a) = -binomialTransform a := by
  ext n
  simp [binomialTransform, Finset.sum_neg_distrib]

@[simp]
theorem binomialTransform_sub (a b : ℕ → M) :
    binomialTransform (a - b) = binomialTransform a - binomialTransform b := by
  ext n
  simp [binomialTransform, nsmul_sub, Finset.sum_sub_distrib]

/-- The inverse binomial transform of a sequence `b : ℕ → M` over an additive commutative group
`M`, defined at index `n` by
$\mathcal{B}^{-1}(b)_n = \sum_{k=0}^{n} (-1)^{n-k} \binom{n}{k} \cdot b_k$. -/
@[expose]
def invBinomialTransform (b : ℕ → M) (n : ℕ) : M :=
  ∑ k ∈ Finset.range (n + 1), ((-1 : ℤ) ^ (n - k) * (n.choose k : ℤ)) • b k

/-- Function-level additive expansion of `PaperLib.Combinatorics.invBinomialTransform` in terms of
integer scalar multiplication. -/
theorem invBinomialTransform_zsmul_def (b : ℕ → M) :
    invBinomialTransform b =
      fun n ↦ ∑ k ∈ Finset.range (n + 1), ((-1 : ℤ) ^ (n - k) * (n.choose k : ℤ)) • b k :=
  rfl

/-- Pointwise additive expansion of `PaperLib.Combinatorics.invBinomialTransform` in terms of
integer scalar multiplication. -/
theorem invBinomialTransform_zsmul_apply (b : ℕ → M) (n : ℕ) :
    invBinomialTransform b n =
      ∑ k ∈ Finset.range (n + 1), ((-1 : ℤ) ^ (n - k) * (n.choose k : ℤ)) • b k :=
  rfl

/-- Evaluation of `invBinomialTransform b` at index `0`: $\mathcal{B}^{-1}(b)_0 = b_0$. -/
theorem invBinomialTransform_zero_index (b : ℕ → M) :
    invBinomialTransform b 0 = b 0 := by
  simp [invBinomialTransform]

/-- Compatibility of `invBinomialTransform` with additive monoid homomorphisms. -/
theorem map_invBinomialTransform {S F : Type*} [AddCommGroup S] [FunLike F M S]
    [AddMonoidHomClass F M S] (f : F) (b : ℕ → M) (n : ℕ) :
    f (invBinomialTransform b n) = invBinomialTransform (f ∘ b) n := by
  simp [invBinomialTransform, map_sum, map_zsmul]

@[simp]
theorem invBinomialTransform_zero :
    invBinomialTransform (0 : ℕ → M) = 0 := by
  ext n
  simp [invBinomialTransform]

@[simp]
theorem invBinomialTransform_add (a b : ℕ → M) :
    invBinomialTransform (a + b) = invBinomialTransform a + invBinomialTransform b := by
  ext n
  simp [invBinomialTransform, smul_add, Finset.sum_add_distrib]

@[simp]
theorem invBinomialTransform_neg (b : ℕ → M) :
    invBinomialTransform (-b) = -invBinomialTransform b := by
  ext n
  simp [invBinomialTransform, Finset.sum_neg_distrib]

@[simp]
theorem invBinomialTransform_sub (a b : ℕ → M) :
    invBinomialTransform (a - b) = invBinomialTransform a - invBinomialTransform b := by
  ext n
  simp [invBinomialTransform, smul_sub, Finset.sum_sub_distrib]

@[simp]
theorem invBinomialTransform_smul {R : Type*} [DistribSMul R M] (c : R) (b : ℕ → M) :
    invBinomialTransform (c • b) = c • invBinomialTransform b := by
  ext n
  simp only [invBinomialTransform, Pi.smul_apply]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact (map_zsmul (DistribSMul.toAddMonoidHom M c) _ (b k)).symm

/-- Congruence of `PaperLib.Combinatorics.invBinomialTransform`: `invBinomialTransform b n`
depends only on `b k` for `k ≤ n`. -/
theorem invBinomialTransform_congr {a b : ℕ → M} {n : ℕ} (h : ∀ k ≤ n, a k = b k) :
    invBinomialTransform a n = invBinomialTransform b n := by
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- The inverse binomial transform of a constant sequence `n ↦ c` equals `c` at `n = 0` and `0`
for `n ≥ 1`. -/
theorem invBinomialTransform_const (c : M) (n : ℕ) :
    invBinomialTransform (fun _ ↦ c) n = if n = 0 then c else 0 := by
  rw [invBinomialTransform_zsmul_apply, ← Finset.sum_smul, ← Finset.sum_range_reflect]
  have hsum :
      (∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - (n + 1 - 1 - k)) *
          (n.choose (n + 1 - 1 - k) : ℤ)) =
        ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (n.choose k : ℤ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show n + 1 - 1 - k = n - k by omega, Nat.sub_sub_self hkn, Nat.choose_symm hkn]
  rw [hsum, Int.alternating_sum_range_choose]
  split_ifs <;> simp

end AddCommGroup

section Semiring

variable {R : Type*} [Semiring R]

/-- Definitional equation for `PaperLib.Combinatorics.binomialTransform` over a semiring `R`. -/
theorem binomialTransform_def (a : ℕ → R) :
    binomialTransform a = fun n ↦ ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * a k := by
  ext n
  simp [binomialTransform, nsmul_eq_mul]

@[simp, grind =]
theorem binomialTransform_apply (a : ℕ → R) (n : ℕ) :
    binomialTransform a n = ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * a k := by
  simp [binomialTransform, nsmul_eq_mul]

/-- The binomial transform of a constant sequence `n ↦ c` at index `n` equals `2 ^ n * c`. -/
theorem binomialTransform_const (c : R) (n : ℕ) :
    binomialTransform (fun _ ↦ c) n = (2 : R) ^ n * c := by
  rw [binomialTransform_apply, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose,
    Nat.cast_pow, Nat.cast_ofNat]

/-- The binomial transform of a geometric sequence `k ↦ x ^ k` at index `n` equals `(x + 1) ^ n`. -/
theorem binomialTransform_pow (x : R) (n : ℕ) :
    binomialTransform (fun k ↦ x ^ k) n = (x + 1) ^ n := by
  rw [binomialTransform_apply, (Commute.one_right x).add_pow n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, mul_one, Nat.cast_comm (n.choose k) (x ^ k)]

end Semiring

section Ring

variable {R : Type*} [Ring R]

/-- Definitional equation for `PaperLib.Combinatorics.invBinomialTransform` over a ring `R`. -/
theorem invBinomialTransform_def (b : ℕ → R) :
    invBinomialTransform b =
      fun n ↦ ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (n - k) * (n.choose k : R) * b k := by
  ext n
  simp [invBinomialTransform, zsmul_eq_mul]

@[simp, grind =]
theorem invBinomialTransform_apply (b : ℕ → R) (n : ℕ) :
    invBinomialTransform b n =
      ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (n - k) * (n.choose k : R) * b k := by
  simp [invBinomialTransform, zsmul_eq_mul]

/-- The inverse binomial transform of a geometric sequence `k ↦ x ^ k` at index `n` equals
`(x - 1) ^ n`. -/
theorem invBinomialTransform_pow (x : R) (n : ℕ) :
    invBinomialTransform (fun k ↦ x ^ k) n = (x - 1) ^ n := by
  rw [invBinomialTransform_apply, sub_eq_add_neg,
    (Commute.neg_right (Commute.one_right x)).add_pow n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc, Nat.cast_comm (n.choose k) (x ^ k), ← mul_assoc,
    ((Commute.neg_one_left x).pow_pow (n - k) k).eq]

end Ring

section SharedHelpers

private lemma sum_choose_mul_sum_choose_nsmul {M : Type*} [AddCommMonoid M]
    (n : ℕ) (g : ℕ → ℕ → M) :
    (∑ k ∈ Finset.range (n + 1), n.choose k •
        ∑ j ∈ Finset.range (k + 1), k.choose j • g j k) =
      ∑ j ∈ Finset.range (n + 1), n.choose j •
        ∑ r ∈ Finset.range (n - j + 1), (n - j).choose r • g j (j + r) := by
  have h1 :
      (∑ k ∈ Finset.range (n + 1), n.choose k •
          ∑ j ∈ Finset.range (k + 1), k.choose j • g j k) =
        ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          if j ≤ k then (n.choose k * k.choose j) • g j k else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.smul_sum, ← Finset.sum_filter]
    have hfilt : (Finset.range (n + 1)).filter (· ≤ k) = Finset.range (k + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      have hk' := Finset.mem_range.mp hk
      omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_nsmul']
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← Finset.sum_filter, Finset.smul_sum]
  refine Finset.sum_bij (fun k _ ↦ k - j)
    (fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      omega)
    (fun k₁ hk₁ k₂ hk₂ heq ↦ by
      simp only [Finset.mem_filter] at hk₁ hk₂
      omega)
    (fun r hr ↦ ⟨j + r, by
      simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
      omega, by omega⟩)
    (fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      have hjk : j ≤ k := hk.2
      rw [Nat.add_sub_cancel' hjk, Nat.choose_mul hjk, mul_nsmul'])

private lemma sum_choose_mul_sum_choose {R : Type*} [CommRing R] (n : ℕ) (g : ℕ → ℕ → R) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : R) *
        ∑ j ∈ Finset.range (k + 1), (k.choose j : R) * g j k) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : R) *
        ∑ r ∈ Finset.range (n - j + 1), ((n - j).choose r : R) * g j (j + r) := by
  simpa only [nsmul_eq_mul] using sum_choose_mul_sum_choose_nsmul n g

private lemma sum_choose_mul_neg_one_pow_eq_ite {R : Type*} [CommRing R] (m : ℕ) :
    (∑ r ∈ Finset.range (m + 1), (m.choose r : R) * (-1 : R) ^ r) =
      if m = 0 then 1 else 0 := by
  have h := add_pow (-1 : R) 1 m
  simp only [one_pow, mul_one, neg_add_cancel] at h
  have hcomm :
      (∑ r ∈ Finset.range (m + 1), (m.choose r : R) * (-1 : R) ^ r) =
        ∑ r ∈ Finset.range (m + 1), (-1 : R) ^ r * (m.choose r : R) :=
    Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  rw [hcomm, ← h]
  cases m <;> simp

private lemma sum_choose_mul_neg_one_pow_sub_eq_ite {R : Type*} [CommRing R] (m : ℕ) :
    (∑ r ∈ Finset.range (m + 1), (m.choose r : R) * (-1 : R) ^ (m - r)) =
      if m = 0 then 1 else 0 := by
  have h := add_pow (1 : R) (-1) m
  simp only [one_pow, one_mul, add_neg_cancel] at h
  have hcomm :
      (∑ r ∈ Finset.range (m + 1), (m.choose r : R) * (-1 : R) ^ (m - r)) =
        ∑ r ∈ Finset.range (m + 1), (-1 : R) ^ (m - r) * (m.choose r : R) :=
    Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  rw [hcomm, ← h]
  cases m <;> simp

end SharedHelpers

section Inversion

variable {M : Type*} [AddCommGroup M]

/-- Binomial inversion: `invBinomialTransform (binomialTransform a) n = a n` for every
sequence `a : ℕ → M` in an additive commutative group `M` and `n : ℕ`. -/
theorem invBinomialTransform_binomialTransform (a : ℕ → M) (n : ℕ) :
    invBinomialTransform (binomialTransform a) n = a n := by
  have h0 : invBinomialTransform (binomialTransform a) n =
      ∑ k ∈ Finset.range (n + 1), n.choose k •
        ∑ j ∈ Finset.range (k + 1), k.choose j • ((-1 : ℤ) ^ (n - k) • a j) := by
    simp only [invBinomialTransform_zsmul_apply, binomialTransform_nsmul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [← natCast_zsmul, smul_smul]
    congr 1
    ring
  rw [h0, sum_choose_mul_sum_choose_nsmul]
  have h1 :
      (∑ j ∈ Finset.range (n + 1), n.choose j •
          ∑ r ∈ Finset.range (n - j + 1),
            (n - j).choose r • ((-1 : ℤ) ^ (n - (j + r)) • a j)) =
        ∑ j ∈ Finset.range (n + 1), if j = n then a j else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hinner :
        (∑ r ∈ Finset.range (n - j + 1),
            (n - j).choose r • ((-1 : ℤ) ^ (n - (j + r)) • a j)) =
          (∑ r ∈ Finset.range (n - j + 1),
            ((n - j).choose r : ℤ) * (-1 : ℤ) ^ ((n - j) - r)) • a j := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Nat.sub_add_eq, ← natCast_zsmul, smul_smul, mul_comm]
    rw [hinner, sum_choose_mul_neg_one_pow_sub_eq_ite]
    split_ifs with hnj hjn_eq
    · subst hjn_eq
      simp
    · omega
    · omega
    · simp
  rw [h1, Finset.sum_ite_eq']
  simp

/-- Binomial inversion: `binomialTransform (invBinomialTransform b) n = b n` for every
sequence `b : ℕ → M` in an additive commutative group `M` and `n : ℕ`. -/
theorem binomialTransform_invBinomialTransform (b : ℕ → M) (n : ℕ) :
    binomialTransform (invBinomialTransform b) n = b n := by
  have h0 : binomialTransform (invBinomialTransform b) n =
      ∑ k ∈ Finset.range (n + 1), n.choose k •
        ∑ j ∈ Finset.range (k + 1), k.choose j • ((-1 : ℤ) ^ (k - j) • b j) := by
    simp only [binomialTransform_nsmul_apply, invBinomialTransform_zsmul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [← natCast_zsmul, smul_smul]
    congr 1
    ring
  rw [h0, sum_choose_mul_sum_choose_nsmul]
  have h1 :
      (∑ j ∈ Finset.range (n + 1), n.choose j •
          ∑ r ∈ Finset.range (n - j + 1),
            (n - j).choose r • ((-1 : ℤ) ^ (j + r - j) • b j)) =
        ∑ j ∈ Finset.range (n + 1), if j = n then b j else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hinner :
        (∑ r ∈ Finset.range (n - j + 1),
            (n - j).choose r • ((-1 : ℤ) ^ (j + r - j) • b j)) =
          (∑ r ∈ Finset.range (n - j + 1),
            ((n - j).choose r : ℤ) * (-1 : ℤ) ^ r) • b j := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Nat.add_sub_cancel_left, ← natCast_zsmul, smul_smul, mul_comm]
    rw [hinner, sum_choose_mul_neg_one_pow_eq_ite]
    split_ifs with hnj hjn_eq
    · subst hjn_eq
      simp
    · omega
    · omega
    · simp
  rw [h1, Finset.sum_ite_eq']
  simp

/-- Functional characterization of the binomial transform: `binomialTransform a = b` if and only
if `a = invBinomialTransform b`. -/
theorem binomialTransform_eq_iff (a b : ℕ → M) :
    binomialTransform a = b ↔ a = invBinomialTransform b := by
  constructor
  · rintro rfl
    ext n
    exact (invBinomialTransform_binomialTransform a n).symm
  · rintro rfl
    ext n
    exact binomialTransform_invBinomialTransform b n

end Inversion

section BackwardDiffIdentities

variable {R : Type*} [CommRing R]

/-- Alternating binomial sum representation of the `m`-th unit-step backward difference on `ℕ`
for `m ≤ n`. -/
theorem backwardDiff_nat_iterate_eq_sum_range (b : ℕ → R) {m n : ℕ} (hmn : m ≤ n) :
    (backwardDiff (1 : ℕ))^[m] b n =
      ∑ k ∈ Finset.range (m + 1), (-1 : R) ^ k * (m.choose k : R) * b (n - k) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    have hm_le_n : m ≤ n := by omega
    have hm_le_pred : m ≤ n - 1 := by omega
    rw [Function.iterate_succ_apply', backwardDiff_apply, ih hm_le_n, ih hm_le_pred]
    let f : ℕ → R := fun k ↦ (-1 : R) ^ k * (m.choose k : R) * b (n - k)
    have hfirst : (∑ k ∈ Finset.range (m + 1), f k) =
        f 0 + ∑ j ∈ Finset.range (m + 1), f (j + 1) := by
      have hzero : f (m + 1) = 0 := by
        simp [f]
      rw [← add_zero (∑ k ∈ Finset.range (m + 1), f k), ← hzero, ← Finset.sum_range_succ,
        Finset.sum_range_succ', add_comm]
    have hsecond :
        (∑ j ∈ Finset.range (m + 1), (-1 : R) ^ j * (m.choose j : R) * b (n - 1 - j)) =
          ∑ j ∈ Finset.range (m + 1),
            -((-1 : R) ^ (j + 1) * (m.choose j : R) * b (n - (j + 1))) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.sub_sub, add_comm 1 j, pow_succ]
      ring
    rw [hfirst, hsecond, sub_eq_add_neg, ← Finset.sum_neg_distrib, add_assoc,
      ← Finset.sum_add_distrib]
    nth_rw 2 [Finset.sum_range_succ']
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [f, Nat.choose_succ_succ, Nat.cast_add]
      ring
    · simp [f]

/-- Extended-range alternating binomial sum representation of the `m`-th unit-step backward
difference on `ℕ` for `m ≤ n`. -/
theorem backwardDiff_nat_iterate_eq_sum_range_le (b : ℕ → R) {m n : ℕ} (hmn : m ≤ n) :
    (backwardDiff (1 : ℕ))^[m] b n =
      ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (m.choose k : R) * b (n - k) := by
  rw [backwardDiff_nat_iterate_eq_sum_range b hmn]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
  have hmk : m < k := by
    rw [Finset.mem_range] at hk
    omega
  simp [Nat.choose_eq_zero_of_lt hmk]

/-- Weighted binomial identity expressing $\binom{n}{m} (\nabla^m b)_n$ as an alternating sum
over `j ≤ n` for `m ≤ n`. -/
theorem choose_mul_backwardDiff_nat_iterate (b : ℕ → R) {m n : ℕ} (hmn : m ≤ n) :
    (n.choose m : R) * (backwardDiff (1 : ℕ))^[m] b n =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : R) * (j.choose (n - m) : R) * (-1 : R) ^ (n - j) * b j := by
  rw [backwardDiff_nat_iterate_eq_sum_range_le b hmn, Finset.mul_sum,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : n + 1 - 1 - j = n - j := by omega
  have hsub2 : n - (n - j) = j := Nat.sub_sub_self hjn
  rw [hsub, hsub2]
  have hch : n.choose m * m.choose (n - j) = n.choose j * j.choose (n - m) := by
    by_cases hnj : n - j ≤ m
    · rw [Nat.choose_mul hnj, Nat.choose_symm hjn]
      have hsym : (n - (n - j)).choose (m - (n - j)) = j.choose (n - m) := by
        rw [hsub2, ← Nat.choose_symm (by omega : m - (n - j) ≤ j)]
        congr 1
        omega
      rw [hsym]
    · have hlt1 : m < n - j := by omega
      have hlt2 : j < n - m := by omega
      rw [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2, mul_zero, mul_zero]
  have hchR : (n.choose m : R) * (m.choose (n - j) : R) =
      (n.choose j : R) * (j.choose (n - m) : R) := by
    rw [← Nat.cast_mul, hch, Nat.cast_mul]
  calc
    (n.choose m : R) * ((-1 : R) ^ (n - j) * (m.choose (n - j) : R) * b j) =
        ((n.choose m : R) * (m.choose (n - j) : R)) * (-1 : R) ^ (n - j) * b j := by ring
    _ = (n.choose j : R) * (j.choose (n - m) : R) * (-1 : R) ^ (n - j) * b j := by rw [hchR]

/-- Boyadzhiev interval binomial identity expressing the `m`-th backward difference of
`binomialTransform a` at `n` as $\sum_{k=m}^n \binom{n-m}{k-m} a_k$ for `m ≤ n`. -/
theorem sum_Icc_choose_sub_eq_backwardDiff (a : ℕ → R) {m n : ℕ} (hmn : m ≤ n) :
    (∑ k ∈ Finset.Icc m n, ((n - m).choose (k - m) : R) * a k) =
      (backwardDiff (1 : ℕ))^[m] (binomialTransform a) n := by
  have hrewrite : ∀ p q : ℕ, p ≤ q →
      (∑ k ∈ Finset.Icc p q, ((q - p).choose (k - p) : R) * a k) =
        ∑ k ∈ Finset.range (q + 1), if p ≤ k then ((q - p).choose (k - p) : R) * a k else 0 := by
    intro p q _
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
    omega
  induction m generalizing n with
  | zero =>
    rw [hrewrite 0 n hmn]
    simp
  | succ m ih =>
    have hm_le_n : m ≤ n := by omega
    have hm_le_pred : m ≤ n - 1 := by omega
    rw [Function.iterate_succ_apply', backwardDiff_apply, ← ih hm_le_n, ← ih hm_le_pred,
      hrewrite m n hm_le_n, hrewrite m (n - 1) hm_le_pred, hrewrite (m + 1) n hmn]
    have hpred :
        (∑ k ∈ Finset.range ((n - 1) + 1),
            if m ≤ k then ((n - 1 - m).choose (k - m) : R) * a k else 0) =
          ∑ k ∈ Finset.range (n + 1),
            if m ≤ k then ((n - 1 - m).choose (k - m) : R) * a k else 0 := by
      have hn1 : (n - 1) + 1 = n := by omega
      rw [hn1, Finset.sum_range_succ]
      have hzero : (if m ≤ n then ((n - 1 - m).choose (n - m) : R) * a n else 0) = 0 := by
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm_le_n h)]
        have hlt : n - 1 - m < n - m := by omega
        simp [Nat.choose_eq_zero_of_lt hlt]
      rw [hzero, add_zero]
    rw [hpred, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkm : m + 1 ≤ k
    · have hkm' : m ≤ k := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkm' h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hkm' h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hkm h)]
      have hnm : n - m = (n - (m + 1)) + 1 := by omega
      have hnm1 : n - 1 - m = n - (m + 1) := by omega
      have hkm1 : k - m = (k - (m + 1)) + 1 := by omega
      rw [hnm, hnm1, hkm1, Nat.choose_succ_succ, Nat.cast_add]
      ring
    · by_cases hkm' : m ≤ k
      · have heq : k = m := by omega
        subst heq
        simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkm'),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hkm'),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hkm), sub_zero]

/-- Boyadzhiev binomial-difference identity relating $\sum_{k=0}^n \binom{n}{k}\binom{k}{m} a_k$
to $\binom{n}{m} (\nabla^m \mathcal{B}(a))_n$ for `m ≤ n`. -/
theorem sum_choose_mul_choose_eq_choose_mul_backwardDiff (a : ℕ → R) {m n : ℕ} (hmn : m ≤ n) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : R) * (k.choose m : R) * a k) =
      (n.choose m : R) * (backwardDiff (1 : ℕ))^[m] (binomialTransform a) n := by
  rw [← sum_Icc_choose_sub_eq_backwardDiff a hmn, Finset.mul_sum]
  have h1 :
      (∑ k ∈ Finset.range (n + 1), (n.choose k : R) * (k.choose m : R) * a k) =
        ∑ k ∈ Finset.Icc m n, (n.choose k : R) * (k.choose m : R) * a k := by
    symm
    refine Finset.sum_subset (fun k hk ↦ ?_) fun k hk hnot ↦ ?_
    · rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega
    · rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc] at hnot
      have hkm : k < m := by omega
      simp [Nat.choose_eq_zero_of_lt hkm]
  rw [h1]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hch : n.choose k * k.choose m = n.choose m * (n - m).choose (k - m) :=
    Nat.choose_mul hk.1
  have hchR : (n.choose k : R) * (k.choose m : R) =
      (n.choose m : R) * ((n - m).choose (k - m) : R) := by
    rw [← Nat.cast_mul, hch, Nat.cast_mul]
  rw [hchR, mul_assoc]

private lemma sum_Icc_neg_one_pow_mul_choose_mul_choose_pred
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (∑ k ∈ Finset.Icc m n, (-1 : R) ^ k * (n.choose k : R) * ((k - 1).choose (m - 1) : R)) =
      (-1 : R) ^ m := by
  induction n, hmn using Nat.le_induction with
  | base =>
    simp
  | succ n hmn' ih =>
    have hsplit :
        (∑ k ∈ Finset.Icc m (n + 1),
            (-1 : R) ^ k * ((n + 1).choose k : R) * ((k - 1).choose (m - 1) : R)) =
          (∑ k ∈ Finset.Icc m (n + 1),
              (-1 : R) ^ k * (n.choose (k - 1) : R) * ((k - 1).choose (m - 1) : R)) +
            (∑ k ∈ Finset.Icc m (n + 1),
              (-1 : R) ^ k * (n.choose k : R) * ((k - 1).choose (m - 1) : R)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hk1 : k = (k - 1) + 1 := by omega
      have hch : (n + 1).choose k = n.choose (k - 1) + n.choose k := by
        nth_rw 1 [hk1]
        nth_rw 3 [hk1]
        exact Nat.choose_succ_succ n (k - 1)
      rw [hch, Nat.cast_add]
      ring
    have hsecond :
        (∑ k ∈ Finset.Icc m (n + 1),
            (-1 : R) ^ k * (n.choose k : R) * ((k - 1).choose (m - 1) : R)) = (-1 : R) ^ m := by
      rw [← ih]
      symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.le_succ n)) fun k hk hnot ↦ ?_
      rw [Finset.mem_Icc] at hk hnot
      have hkn : k = n + 1 := by omega
      subst hkn
      simp
    have hfirst :
        (∑ k ∈ Finset.Icc m (n + 1),
            (-1 : R) ^ k * (n.choose (k - 1) : R) * ((k - 1).choose (m - 1) : R)) = 0 := by
      have hbij :
          (∑ k ∈ Finset.Icc m (n + 1),
              (-1 : R) ^ k * (n.choose (k - 1) : R) * ((k - 1).choose (m - 1) : R)) =
            (-1 : R) ^ m * (n.choose (m - 1) : R) *
              ∑ r ∈ Finset.range ((n - m + 1) + 1),
                ((n - m + 1).choose r : R) * (-1 : R) ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ ↦ k - m)
          (fun k hk ↦ by
            rw [Finset.mem_Icc] at hk
            rw [Finset.mem_range]
            omega)
          (fun k₁ hk₁ k₂ hk₂ heq ↦ by
            rw [Finset.mem_Icc] at hk₁ hk₂
            omega)
          (fun r hr ↦ ⟨m + r, by
            rw [Finset.mem_range] at hr
            rw [Finset.mem_Icc]
            omega, by omega⟩)
          (fun k hk ↦ by
            rw [Finset.mem_Icc] at hk
            have hk1 : k - 1 = (m - 1) + (k - m) := by omega
            have hn1 : n - (m - 1) = n - m + 1 := by omega
            have hch : n.choose (k - 1) * (k - 1).choose (m - 1) =
                n.choose (m - 1) * (n - m + 1).choose (k - m) := by
              rw [hk1, ← hn1, Nat.choose_mul (by omega), Nat.add_sub_cancel_left]
            have hchR : (n.choose (k - 1) : R) * ((k - 1).choose (m - 1) : R) =
                (n.choose (m - 1) : R) * ((n - m + 1).choose (k - m) : R) := by
              rw [← Nat.cast_mul, hch, Nat.cast_mul]
            have hpow : (-1 : R) ^ k = (-1 : R) ^ m * (-1 : R) ^ (k - m) := by
              rw [← pow_add, Nat.add_sub_cancel' hk.1]
            calc
              (-1 : R) ^ k * (n.choose (k - 1) : R) * ((k - 1).choose (m - 1) : R) =
                  (-1 : R) ^ k * ((n.choose (k - 1) : R) * ((k - 1).choose (m - 1) : R)) := by ring
              _ = (-1 : R) ^ m * (-1 : R) ^ (k - m) *
                    ((n.choose (m - 1) : R) * ((n - m + 1).choose (k - m) : R)) := by
                  rw [hpow, hchR]
              _ = (-1 : R) ^ m * (n.choose (m - 1) : R) *
                    (((n - m + 1).choose (k - m) : R) * (-1 : R) ^ (k - m)) := by ring)
      rw [hbij, sum_choose_mul_neg_one_pow_eq_ite]
      simp
    rw [hsplit, hfirst, hsecond, zero_add]

private lemma succ_mul_choose_eq (a b : ℕ) :
    (a + 1) * a.choose b = (b + 1) * (a + 1).choose (b + 1) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp
    | succ b => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < b + 2)]
  | succ a ih =>
    cases b with
    | zero => simp
    | succ b =>
      have h1 := ih (b + 1)
      have h2 := ih b
      have hpas : (a + 1).choose (b + 1) = a.choose b + a.choose (b + 1) :=
        Nat.choose_succ_succ a b
      rw [Nat.choose_succ_succ (a + 1) (b + 1)]
      calc
        (a + 1 + 1) * (a + 1).choose (b + 1) =
            (a + 1) * (a + 1).choose (b + 1) + (a + 1).choose (b + 1) := by ring
        _ = (a + 1) * a.choose b + (a + 1) * a.choose (b + 1) + (a + 1).choose (b + 1) := by
          rw [hpas]
          ring
        _ = (b + 1) * (a + 1).choose (b + 1) + (b + 1 + 1) * (a + 1).choose (b + 1 + 1) +
              (a + 1).choose (b + 1) := by
          rw [h1, h2]
        _ = (b + 1 + 1) * ((a + 1).choose (b + 1) + (a + 1).choose (b + 1 + 1)) := by
          ring

/-- Harmonic alternating binomial identity over any field of characteristic zero:
$\sum_{k=m}^n \binom{n}{k}\binom{k}{m} \frac{(-1)^k}{k} = \frac{(-1)^m}{m}$ for
`1 ≤ m ≤ n`. -/
theorem sum_Icc_choose_mul_choose_neg_one_pow_div {K : Type*} [Field K] [CharZero K]
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (∑ k ∈ Finset.Icc m n, (n.choose k : K) * (k.choose m : K) * ((-1 : K) ^ k / (k : K))) =
      (-1 : K) ^ m / (m : K) := by
  have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrew :
      (∑ k ∈ Finset.Icc m n, (n.choose k : K) * (k.choose m : K) * ((-1 : K) ^ k / (k : K))) =
        (∑ k ∈ Finset.Icc m n,
          (-1 : K) ^ k * (n.choose k : K) * ((k - 1).choose (m - 1) : K)) / (m : K) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk0 : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnat : k * (k - 1).choose (m - 1) = m * k.choose m := by
      have hk1 : (k - 1) + 1 = k := by omega
      have hm1 : (m - 1) + 1 = m := by omega
      have hsucc := succ_mul_choose_eq (k - 1) (m - 1)
      rwa [hk1, hm1] at hsucc
    have hK : (k : K) * ((k - 1).choose (m - 1) : K) = (m : K) * (k.choose m : K) := by
      rw [← Nat.cast_mul, hnat, Nat.cast_mul]
    have hdiv : (k.choose m : K) / (k : K) = ((k - 1).choose (m - 1) : K) / (m : K) := by
      rw [div_eq_div_iff hk0 hm0, mul_comm _ (m : K), ← hK, mul_comm]
    calc
      (n.choose k : K) * (k.choose m : K) * ((-1 : K) ^ k / (k : K)) =
          (-1 : K) ^ k * (n.choose k : K) * ((k.choose m : K) / (k : K)) := by ring
      _ = (-1 : K) ^ k * (n.choose k : K) * (((k - 1).choose (m - 1) : K) / (m : K)) := by
          rw [hdiv]
      _ = (-1 : K) ^ k * (n.choose k : K) * ((k - 1).choose (m - 1) : K) / (m : K) := by ring
  rw [hrew, sum_Icc_neg_one_pow_mul_choose_mul_choose_pred hm hmn]

end BackwardDiffIdentities

section BoyadzhievAndEuler

variable {R : Type*} [CommRing R]

/-- Boyadzhiev product transformation expressing $\sum_{k=0}^n \binom{n}{k} a_k c_k$ in terms
of the inverse binomial transform of `c` and the iterated backward differences of
`binomialTransform a`. -/
theorem sum_choose_mul_eq_sum_choose_mul_backwardDiff (a c : ℕ → R) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : R) * a k * c k) =
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : R) * invBinomialTransform c m *
          (backwardDiff (1 : ℕ))^[m] (binomialTransform a) n := by
  have h1 :
      (∑ k ∈ Finset.range (n + 1), (n.choose k : R) * a k * c k) =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : R) *
          ∑ m ∈ Finset.range (k + 1), (k.choose m : R) * (a k * invBinomialTransform c m) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hc : c k = binomialTransform (invBinomialTransform c) k :=
      (binomialTransform_invBinomialTransform c k).symm
    nth_rw 1 [hc]
    simp_rw [binomialTransform_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [h1, sum_choose_mul_sum_choose]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [← sum_Icc_choose_sub_eq_backwardDiff a hmn, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_bij (fun r _ ↦ m + r)
    (fun r hr ↦ by
      rw [Finset.mem_range] at hr
      rw [Finset.mem_Icc]
      omega)
    (fun r₁ _ r₂ _ heq ↦ by omega)
    (fun k hk ↦ ⟨k - m, by
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega, by
      rw [Finset.mem_Icc] at hk
      omega⟩)
    (fun r _ ↦ by
      rw [Nat.add_sub_cancel_left]
      ring)

/-- Boyadzhiev double-sum product transformation expressing
$\sum_{k=0}^n \binom{n}{k} a_k c_k$ in terms of `binomialTransform a` and
`invBinomialTransform c`. -/
theorem sum_choose_mul_eq_double_sum (a c : ℕ → R) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : R) * a k * c k) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ k * (n.choose k : R) * binomialTransform a (n - k) *
          ∑ l ∈ Finset.range (n + 1), ((n - k).choose l : R) * invBinomialTransform c (l + k) := by
  rw [sum_choose_mul_eq_sum_choose_mul_backwardDiff]
  have h1 :
      (∑ m ∈ Finset.range (n + 1),
          (n.choose m : R) * invBinomialTransform c m *
            (backwardDiff (1 : ℕ))^[m] (binomialTransform a) n) =
        ∑ m ∈ Finset.range (n + 1), (n.choose m : R) *
          ∑ k ∈ Finset.range (m + 1), (m.choose k : R) *
            ((-1 : R) ^ k * binomialTransform a (n - k) * invBinomialTransform c m) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    simp_rw [backwardDiff_nat_iterate_eq_sum_range (binomialTransform a) hmn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [h1, sum_choose_mul_sum_choose]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Finset.mul_sum, Finset.mul_sum]
  have hsub :
      (∑ l ∈ Finset.range (n - k + 1),
          (-1 : R) ^ k * (n.choose k : R) * binomialTransform a (n - k) *
            (((n - k).choose l : R) * invBinomialTransform c (l + k))) =
        ∑ l ∈ Finset.range (n + 1),
          (-1 : R) ^ k * (n.choose k : R) * binomialTransform a (n - k) *
            (((n - k).choose l : R) * invBinomialTransform c (l + k)) := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun l hl hnot ↦ ?_
    rw [Finset.mem_range] at hl hnot
    have hlt : n - k < l := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  rw [← hsub]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [add_comm k l]
  ring

/-- Boyadzhiev power-difference transformation expressing
$\sum_{k=0}^n \binom{n}{k} a_k x^k$ in terms of powers of `x - 1` and the iterated backward
differences of `binomialTransform a`. -/
theorem sum_choose_mul_pow_eq_sum_backwardDiff (a : ℕ → R) (x : R) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : R) * a k * x ^ k) =
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : R) * (backwardDiff (1 : ℕ))^[m] (binomialTransform a) n * (x - 1) ^ m := by
  rw [sum_choose_mul_eq_sum_choose_mul_backwardDiff a (fun k ↦ x ^ k) n]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [invBinomialTransform_pow]
  ring

/-- Euler's polynomial binomial transformation:
$\sum_{k=0}^n \binom{n}{k} e_k x^k =
\sum_{j=0}^n \binom{n}{j} \mathcal{B}(e)_j x^j (1 - x)^{n-j}$. -/
theorem euler_binomialTransform_poly (e : ℕ → R) (x : R) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : R) * e k * x ^ k) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : R) * binomialTransform e j * x ^ j * (1 - x) ^ (n - j) := by
  have hrhs :
      (∑ j ∈ Finset.range (n + 1),
          (n.choose j : R) * binomialTransform e j * x ^ j * (1 - x) ^ (n - j)) =
        ∑ j ∈ Finset.range (n + 1), (n.choose j : R) *
          ∑ k ∈ Finset.range (j + 1),
            (j.choose k : R) * (e k * x ^ j * (1 - x) ^ (n - j)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [binomialTransform_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hrhs, sum_choose_mul_sum_choose]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hinner :
      (∑ r ∈ Finset.range (n - k + 1),
          ((n - k).choose r : R) * (e k * x ^ (k + r) * (1 - x) ^ (n - (k + r)))) =
        e k * x ^ k *
          ∑ r ∈ Finset.range (n - k + 1),
            x ^ r * (1 - x) ^ ((n - k) - r) * ((n - k).choose r : R) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [pow_add, Nat.sub_add_eq]
    ring
  have hpow : (∑ r ∈ Finset.range (n - k + 1),
      x ^ r * (1 - x) ^ ((n - k) - r) * ((n - k).choose r : R)) = 1 := by
    rw [← add_pow x (1 - x) (n - k)]
    simp
  rw [hinner, hpow, mul_one, mul_assoc]

/-- Rational form of Euler's binomial transformation over any field `K` for `x ≠ 1`:
$\sum_{k=0}^n \binom{n}{k} e_k x^k =
(1 - x)^n \sum_{j=0}^n \binom{n}{j} \mathcal{B}(e)_j \bigl(\frac{x}{1-x}\bigr)^j$. -/
theorem euler_binomialTransform_poly_div {K : Type*} [Field K] (e : ℕ → K) {x : K} (hx : x ≠ 1)
    (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : K) * e k * x ^ k) =
      (1 - x) ^ n *
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : K) * binomialTransform e j * (x / (1 - x)) ^ j := by
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx.symm
  rw [euler_binomialTransform_poly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpow : (1 - x) ^ n = (1 - x) ^ j * (1 - x) ^ (n - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hjn]
  rw [div_pow, hpow]
  field_simp

end BoyadzhievAndEuler

section ConcreteEvaluations

variable {R : Type*} [CommRing R]

/-- Concrete evaluation: the binomial transform of the constant-one sequence `1 : ℕ → R` at index
`n` equals `2 ^ n`. -/
theorem binomialTransform_one_eq_two_pow (n : ℕ) :
    binomialTransform (1 : ℕ → R) n = (2 : R) ^ n := by
  simpa using binomialTransform_const (1 : R) n

/-- Concrete evaluation: for `m ≤ n`, the `m`-th unit-step backward difference of `k ↦ 2 ^ k`
at `n` equals `2 ^ (n - m)`. -/
theorem backwardDiff_nat_iterate_two_pow {m n : ℕ} (hmn : m ≤ n) :
    (backwardDiff (1 : ℕ))^[m] (fun k : ℕ ↦ (2 : R) ^ k) n = (2 : R) ^ (n - m) := by
  have hseq : (fun k : ℕ ↦ (2 : R) ^ k) = binomialTransform (1 : ℕ → R) :=
    funext fun k ↦ (binomialTransform_one_eq_two_pow k).symm
  rw [hseq, ← sum_Icc_choose_sub_eq_backwardDiff (1 : ℕ → R) hmn]
  have hsum :
      (∑ k ∈ Finset.Icc m n, ((n - m).choose (k - m) : R) * (1 : ℕ → R) k) =
        ∑ r ∈ Finset.range (n - m + 1), ((n - m).choose r : R) := by
    refine Finset.sum_bij (fun k _ ↦ k - m)
      (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_range]
        omega)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        rw [Finset.mem_Icc] at hk₁ hk₂
        omega)
      (fun r hr ↦ ⟨m + r, by
        rw [Finset.mem_range] at hr
        rw [Finset.mem_Icc]
        omega, by omega⟩)
      (fun _ _ ↦ by simp)
  rw [hsum, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]

/-- Boundary sharpness witness: at `m = 1, n = 0` (violating `m ≤ n`), the unit-step backward
difference of `k ↦ (2 : ℤ) ^ k` at `0` equals `0 ≠ 2 ^ (0 - 1)`. -/
theorem backwardDiff_nat_iterate_two_pow_one_zero :
    (backwardDiff (1 : ℕ))^[1] (fun k : ℕ ↦ (2 : ℤ) ^ k) 0 ≠ (2 : ℤ) ^ (0 - 1) := by
  simp

end ConcreteEvaluations

end PaperLib.Combinatorics
