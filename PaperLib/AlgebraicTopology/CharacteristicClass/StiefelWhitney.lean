module

public import PaperLib.AlgebraicTopology.CharacteristicClass.SteenrodSquare

import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Graded Stiefel–Whitney Sequences, Whitney Product Theorem, and Wu's Power-of-Two Theorem

This module develops sphere Euler characteristics, Stiefel obstruction moduli, graded
Stiefel–Whitney sequences (`IsStiefelWhitneySeq`, `IsOrientableSW`, `IsSpinSW`), the total Whitney
product theorem, graded Wu realization, mod-`2` power-of-two binomial congruences, Wu's unreduced
formula (`IsWuStiefelWhitney`), Wu's power-of-two theorem, and polynomial splitting models.

## Main declarations

- `AlgebraicTopology.sphereEulerChar`, `AlgebraicTopology.stiefelModulus`: sphere Euler
  characteristic and Stiefel primary obstruction modulus.
- `AlgebraicTopology.IsStiefelWhitneySeq`, `AlgebraicTopology.IsOrientableSW`,
  `AlgebraicTopology.IsSpinSW`, `AlgebraicTopology.SatisfiesWuThreeSW`: graded Stiefel–Whitney
  sequence mixins.
- `AlgebraicTopology.topStiefelWhitney`, `AlgebraicTopology.totalStiefelWhitney`,
  `AlgebraicTopology.swWhitneySum`, `AlgebraicTopology.totalStiefelWhitney_swWhitneySum`: top class,
  total class, and the multiplicative total Whitney product theorem.
- `AlgebraicTopology.SteenrodSquares.isStiefelWhitneySeq_wuStiefelWhitney`: graded Wu realization.
- `AlgebraicTopology.powTwoRem`, `AlgebraicTopology.wuBinom` (with non-truncation lemma
  `wuBinom_sub_intCast`), `AlgebraicTopology.wuSummand`,
  `AlgebraicTopology.IsWuStiefelWhitney`,
  `AlgebraicTopology.IsWuStiefelWhitney.exists_pow_two_of_first_nonzero`: Wu's power-of-two theorem.
- `Polynomial.splittingSWSeq`, `Polynomial.sphereTwoSWSeq`, `Polynomial.tautologicalLineSWSeq`,
  `Polynomial.rankThreeSpinNonWuSeq`, `Polynomial.quatLineSWSeq`, `Polynomial.degreeSixSWSeq`:
  polynomial models and `[Nontrivial]` witnesses.
-/

@[expose] public section

universe u

namespace AlgebraicTopology
open DirectSum Polynomial

/-! ### Sphere Euler characteristic and Stiefel obstruction modulus -/

/-- The sphere Euler characteristic `χ(S^n) = 1 + (-1)^n : ℤ`. -/
def sphereEulerChar (n : ℕ) : ℤ := 1 + (-1 : ℤ) ^ n

/-- Definitional unfolding of `sphereEulerChar`. -/
theorem sphereEulerChar_def (n : ℕ) : sphereEulerChar n = 1 + (-1 : ℤ) ^ n := rfl

/-- The Euler characteristic of `S^0` is `2`. -/
@[simp, grind =] theorem sphereEulerChar_zero : sphereEulerChar 0 = 2 := rfl

/-- The Euler characteristic of `S^1` is `0`. -/
@[simp, grind =] theorem sphereEulerChar_one : sphereEulerChar 1 = 0 := rfl

/-- The Euler characteristic of `S^2` is `2`. -/
theorem sphereEulerChar_two : sphereEulerChar 2 = 2 := rfl

/-- `2`-periodicity of the sphere Euler characteristic: `χ(S^{n+2}) = χ(S^n)`. -/
@[simp, grind =] theorem sphereEulerChar_add_two (n : ℕ) :
    sphereEulerChar (n + 2) = sphereEulerChar n := by
  rw [sphereEulerChar_def, sphereEulerChar_def, pow_add]; ring

/-- Every even-dimensional sphere `S^{2m}` has Euler characteristic `2`. -/
@[simp, grind =] theorem sphereEulerChar_two_mul (m : ℕ) : sphereEulerChar (2 * m) = 2 := by
  rw [sphereEulerChar_def, Even.neg_one_pow ⟨m, by ring⟩]; rfl

/-- Every odd-dimensional sphere `S^{2m+1}` has Euler characteristic `0`. -/
@[simp, grind =] theorem sphereEulerChar_two_mul_add_one (m : ℕ) :
    sphereEulerChar (2 * m + 1) = 0 := by
  rw [sphereEulerChar_def, Odd.neg_one_pow ⟨m, rfl⟩]; rfl

/-- For even `n`, `sphereEulerChar n = 2`. -/
theorem sphereEulerChar_eq_two_of_even {n : ℕ} (hn : Even n) : sphereEulerChar n = 2 := by
  rcases hn with ⟨m, rfl⟩; rw [← two_mul, sphereEulerChar_two_mul]

/-- For odd `n`, `sphereEulerChar n = 0`. -/
theorem sphereEulerChar_eq_zero_of_odd {n : ℕ} (hn : Odd n) : sphereEulerChar n = 0 := by
  rcases hn with ⟨m, rfl⟩; exact sphereEulerChar_two_mul_add_one m

/-- `sphereEulerChar n = 2` holds if and only if `Even n`. -/
theorem sphereEulerChar_eq_two_iff_even (n : ℕ) : sphereEulerChar n = 2 ↔ Even n := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩ <;> simp

/-- `sphereEulerChar n = 0` holds if and only if `Odd n`. -/
theorem sphereEulerChar_eq_zero_iff_odd (n : ℕ) : sphereEulerChar n = 0 ↔ Odd n := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩ <;> simp

/-- Nonnegativity `0 ≤ sphereEulerChar n`. -/
theorem sphereEulerChar_nonneg (n : ℕ) : 0 ≤ sphereEulerChar n := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩ <;> simp

/-- Upper bound `sphereEulerChar n ≤ 2`. -/
theorem sphereEulerChar_le_two (n : ℕ) : sphereEulerChar n ≤ 2 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩ <;> simp

/-- `sphereEulerChar n` is even for every `n : ℕ`. -/
theorem even_sphereEulerChar (n : ℕ) : Even (sphereEulerChar n) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact sphereEulerChar_two_mul m ▸ ⟨1, rfl⟩
  · exact sphereEulerChar_two_mul_add_one m ▸ ⟨0, rfl⟩

/-- The primary obstruction modulus `m(n, k) ∈ {0, 2}` of the Stiefel manifold `V_k(ℝ^n)`, equal to
`2` when `2 ≤ k ≤ n` and `(n - k) % 2 = 1`, and `0` otherwise. -/
def stiefelModulus (n k : ℕ) : ℕ :=
  if 2 ≤ k ∧ k ≤ n ∧ (n - k) % 2 = 1 then 2 else 0

/-- Definitional unfolding of `stiefelModulus`. -/
theorem stiefelModulus_def (n k : ℕ) :
    stiefelModulus n k = if 2 ≤ k ∧ k ≤ n ∧ (n - k) % 2 = 1 then 2 else 0 := rfl

/-- When `2 ≤ k ≤ n` and `(n - k) % 2 = 1`, `stiefelModulus n k = 2`. -/
theorem stiefelModulus_eq_two_of_odd {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (hodd : (n - k) % 2 = 1) : stiefelModulus n k = 2 := by
  rw [stiefelModulus_def, ite_eq_left_iff]; exact fun hnot ↦ (hnot ⟨hk, hkn, hodd⟩).elim

/-- When `(n : ℤ) - (k : ℤ)` is even, `stiefelModulus n k = 0`. -/
theorem stiefelModulus_eq_zero_of_even {n k : ℕ} (heven : Even ((n : ℤ) - (k : ℤ))) :
    stiefelModulus n k = 0 := by
  rw [stiefelModulus_def, ite_eq_right_iff]
  rintro ⟨_, hkn, hodd⟩; rcases heven with ⟨m, hm⟩; omega

/-- For `2 ≤ k ≤ n`, `stiefelModulus n k = 0` holds if and only if `Even (n - k)`. -/
theorem stiefelModulus_eq_zero_iff_even {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    stiefelModulus n k = 0 ↔ Even (n - k) := by
  rw [stiefelModulus_def, Nat.even_iff]
  by_cases hodd : (n - k) % 2 = 1; · simp [hk, hkn, hodd]
  simp [hk, hkn, hodd]; omega

/-- For `2 ≤ k ≤ n`, `stiefelModulus n k = 2` holds if and only if `Odd (n - k)`. -/
theorem stiefelModulus_eq_two_iff_odd {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    stiefelModulus n k = 2 ↔ Odd (n - k) := by
  rw [stiefelModulus_def, Nat.odd_iff]
  by_cases hodd : (n - k) % 2 = 1 <;> simp [hk, hkn, hodd]

/-- When `n < k`, `stiefelModulus n k = 0`. -/
theorem stiefelModulus_eq_zero_of_lt {n k : ℕ} (hlt : n < k) : stiefelModulus n k = 0 := by
  rw [stiefelModulus_def, ite_eq_right_iff]; rintro ⟨_, hkn, _⟩; omega

/-- When `k ≤ 1`, `stiefelModulus n k = 0`. -/
theorem stiefelModulus_eq_zero_of_le_one {n k : ℕ} (hk : k ≤ 1) : stiefelModulus n k = 0 := by
  rw [stiefelModulus_def, ite_eq_right_iff]; rintro ⟨hk2, _, _⟩; omega

/-- Upper bound `stiefelModulus n k ≤ 2`. -/
theorem stiefelModulus_le_two (n k : ℕ) : stiefelModulus n k ≤ 2 := by
  rw [stiefelModulus_def]; split_ifs <;> omega

/-- `stiefelModulus n k` is even for all `n, k : ℕ`. -/
theorem even_stiefelModulus (n k : ℕ) : Even (stiefelModulus n k) := by
  rw [stiefelModulus_def]; split_ifs; exacts [⟨1, rfl⟩, ⟨0, rfl⟩]

/-! ### Graded Stiefel–Whitney sequences, total Whitney product theorem, and Wu realization -/

section GradedSWDefinitions
variable {A : ℕ → Type u} [∀ i, AddCommMonoid (A i)]

/-- A graded sequence `w : ∀ i, A i` is *orientable* if `w 1 = 0`. -/
class IsOrientableSW (w : ∀ i : ℕ, A i) : Prop where
  /-- Vanishing of `w 1`. -/ w_one_eq_zero : w 1 = 0

/-- Characterization of `IsOrientableSW w` as `w 1 = 0`. -/
@[simp, grind =] theorem isOrientableSW_iff (w : ∀ i : ℕ, A i) : IsOrientableSW w ↔ w 1 = 0 :=
  ⟨fun h ↦ h.w_one_eq_zero, fun h ↦ ⟨h⟩⟩

/-- A graded sequence `w : ∀ i, A i` is *spin* if `w 1 = 0` and `w 2 = 0`. -/
class IsSpinSW (w : ∀ i : ℕ, A i) : Prop extends IsOrientableSW w where
  /-- Vanishing of `w 2`. -/ w_two_eq_zero : w 2 = 0

/-- Characterization of `IsSpinSW w` as `w 1 = 0 ∧ w 2 = 0`. -/
@[simp, grind =] theorem isSpinSW_iff (w : ∀ i : ℕ, A i) :
    IsSpinSW w ↔ w 1 = 0 ∧ w 2 = 0 :=
  ⟨fun h ↦ ⟨h.w_one_eq_zero, h.w_two_eq_zero⟩, fun ⟨h1, h2⟩ ↦ @IsSpinSW.mk A _ w ⟨h1⟩ h2⟩

/-- Top Stiefel–Whitney (mod-`2` Euler) class `e_2(n, w) = w n` at rank `n`. -/
def topStiefelWhitney {B : ℕ → Type u} (n : ℕ) (w : ∀ i : ℕ, B i) : B n := w n

/-- Evaluation of `topStiefelWhitney n w` is `w n`. -/
@[simp, grind =] theorem topStiefelWhitney_apply {B : ℕ → Type u} (n : ℕ) (w : ∀ i : ℕ, B i) :
    topStiefelWhitney n w = w n := rfl

/-- Total Stiefel–Whitney element `∑ i ∈ Finset.range (n + 1), DirectSum.of A i (w i)` in
`⨁ i, A i`. -/
def totalStiefelWhitney (n : ℕ) (w : ∀ i : ℕ, A i) : ⨁ i : ℕ, A i :=
  ∑ i ∈ Finset.range (n + 1), DirectSum.of A i (w i)

/-- Definitional unfolding of `totalStiefelWhitney`. -/
theorem totalStiefelWhitney_def (n : ℕ) (w : ∀ i : ℕ, A i) :
    totalStiefelWhitney n w = ∑ i ∈ Finset.range (n + 1), DirectSum.of A i (w i) := rfl

/-- For `m ≤ n`, the degree-`m` component of `totalStiefelWhitney n w` is `w m`. -/
@[simp, grind =] theorem totalStiefelWhitney_apply_of_le {n m : ℕ} (w : ∀ i : ℕ, A i)
    (hm : m ≤ n) : totalStiefelWhitney n w m = w m := by
  rw [totalStiefelWhitney_def, DirectSum.sum_apply, Finset.sum_eq_single m]
  exacts [DirectSum.of_eq_same m (w m), fun i _ h ↦ DirectSum.of_eq_of_ne i m _ h.symm,
    fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hnot]

/-- For `n < m`, the degree-`m` component of `totalStiefelWhitney n w` vanishes. -/
@[simp, grind =] theorem totalStiefelWhitney_apply_of_gt {n m : ℕ} (w : ∀ i : ℕ, A i)
    (hm : n < m) : totalStiefelWhitney n w m = 0 := by
  rw [totalStiefelWhitney_def, DirectSum.sum_apply]
  exact Finset.sum_eq_zero fun i hi ↦ DirectSum.of_eq_of_ne i m (w i)
    (by have := Finset.mem_range.mp hi; omega)

/-- `IsStiefelWhitneySeq n w` asserts `w 0 = 1` and `w i = 0` for all `n < i`. -/
class IsStiefelWhitneySeq [GradedMonoid.GOne A] (n : ℕ) (w : ∀ i : ℕ, A i) : Prop where
  /-- Degree-`0` normalization. -/ w_zero : w 0 = GradedMonoid.GOne.one
  /-- Dimension vanishing above `n`. -/ w_eq_zero_of_gt {i : ℕ} (h : n < i) : w i = 0

/-- Characterization of `IsStiefelWhitneySeq n w` by degree-`0` normalization and vanishing above
`n`. -/
@[simp, grind =] theorem isStiefelWhitneySeq_iff [GradedMonoid.GOne A] (n : ℕ) (w : ∀ i : ℕ, A i) :
    IsStiefelWhitneySeq n w ↔ w 0 = GradedMonoid.GOne.one ∧ ∀ i : ℕ, n < i → w i = 0 :=
  ⟨fun h ↦ ⟨h.w_zero, fun _ hi ↦ h.w_eq_zero_of_gt hi⟩, fun ⟨h0, hgt⟩ ↦ ⟨h0, fun hi ↦ hgt _ hi⟩⟩

/-- Rank monotonicity: a rank-`m` Stiefel–Whitney sequence is also of rank `n` when `m ≤ n`. -/
theorem IsStiefelWhitneySeq.mono [GradedMonoid.GOne A] {m n : ℕ} {w : ∀ i : ℕ, A i}
    (hmn : m ≤ n) [hw : IsStiefelWhitneySeq m w] : IsStiefelWhitneySeq n w :=
  ⟨hw.w_zero, fun hi ↦ hw.w_eq_zero_of_gt (lt_of_le_of_lt hmn hi)⟩

/-- For any rank-`n` Stiefel–Whitney sequence `w`, `totalStiefelWhitney n w m = w m` for all `m`. -/
theorem IsStiefelWhitneySeq.totalStiefelWhitney_apply [GradedMonoid.GOne A]
    {n : ℕ} {w : ∀ i : ℕ, A i} [hw : IsStiefelWhitneySeq n w] (m : ℕ) :
    totalStiefelWhitney n w m = w m := by
  by_cases hm : m ≤ n
  · exact totalStiefelWhitney_apply_of_le w hm
  · rw [totalStiefelWhitney_apply_of_gt w (Nat.lt_of_not_ge hm),
      hw.w_eq_zero_of_gt (Nat.lt_of_not_ge hm)]

/-- Degree-`3` Wu relation `w 3 = w 1 · w 2` on a graded type family with `GradedMonoid.GMul`. -/
class SatisfiesWuThreeSW {B : ℕ → Type u} [GradedMonoid.GMul B] (w : ∀ i : ℕ, B i) : Prop where
  /-- Degree-`3` Wu identity. -/ w_three_eq_mul : w 3 = GradedMonoid.GMul.mul (w 1) (w 2)

/-- Characterization of `SatisfiesWuThreeSW w` as `w 3 = w 1 · w 2`. -/
@[simp, grind =] theorem satisfiesWuThreeSW_iff {B : ℕ → Type u} [GradedMonoid.GMul B]
    (w : ∀ i : ℕ, B i) : SatisfiesWuThreeSW w ↔ w 3 = GradedMonoid.GMul.mul (w 1) (w 2) :=
  ⟨fun h ↦ h.w_three_eq_mul, fun h ↦ ⟨h⟩⟩

/-- The `i`-th Cauchy cup-product summand `w₁ i · w₂ (m - i)` in `A m` for `i ≤ m` (`0` for
`m < i`). -/
def swWhitneyTerm [GradedMonoid.GMul A] (w₁ w₂ : ∀ i : ℕ, A i) (m i : ℕ) : A m :=
  if h : i + (m - i) = m then h ▸ GradedMonoid.GMul.mul (w₁ i) (w₂ (m - i)) else 0

/-- Definitional unfolding of `swWhitneyTerm`. -/
theorem swWhitneyTerm_def [GradedMonoid.GMul A] (w₁ w₂ : ∀ i : ℕ, A i) (m i : ℕ) :
    swWhitneyTerm w₁ w₂ m i =
      if h : i + (m - i) = m then h ▸ GradedMonoid.GMul.mul (w₁ i) (w₂ (m - i)) else 0 := rfl

/-- For `i ≤ m`, `swWhitneyTerm w₁ w₂ m i` evaluates to the transported product
`w₁ i · w₂ (m - i)`. -/
@[simp, grind =] theorem swWhitneyTerm_of_le [GradedMonoid.GMul A] (w₁ w₂ : ∀ i : ℕ, A i)
    (m i : ℕ) (hi : i ≤ m) : swWhitneyTerm w₁ w₂ m i =
      (by omega : i + (m - i) = m) ▸ GradedMonoid.GMul.mul (w₁ i) (w₂ (m - i)) := by
  simp only [swWhitneyTerm, show i + (m - i) = m by omega, ↓reduceDIte]

/-- For `m < i`, `swWhitneyTerm w₁ w₂ m i` vanishes. -/
@[simp, grind =] theorem swWhitneyTerm_of_gt [GradedMonoid.GMul A] (w₁ w₂ : ∀ i : ℕ, A i)
    (m i : ℕ) (hi : m < i) : swWhitneyTerm w₁ w₂ m i = 0 := by
  simp only [swWhitneyTerm, show ¬ (i + (m - i) = m) by omega, ↓reduceDIte]

/-- Graded Whitney sum `(w₁ ⊕ w₂)_m = ∑ i ∈ Finset.range (m + 1), swWhitneyTerm w₁ w₂ m i`. -/
def swWhitneySum [GradedMonoid.GMul A] (w₁ w₂ : ∀ i : ℕ, A i) (m : ℕ) : A m :=
  ∑ i ∈ Finset.range (m + 1), swWhitneyTerm w₁ w₂ m i

/-- Evaluation formula for `swWhitneySum` in degree `m`. -/
@[simp, grind =] theorem swWhitneySum_apply [GradedMonoid.GMul A] (w₁ w₂ : ∀ i : ℕ, A i) (m : ℕ) :
    swWhitneySum w₁ w₂ m = ∑ i ∈ Finset.range (m + 1), swWhitneyTerm w₁ w₂ m i := rfl

/-- Degree-`0` evaluation of `swWhitneySum`: `(w₁ ⊕ w₂)_0 = w₁ 0 · w₂ 0`. -/
theorem swWhitneySum_zero [GradedMonoid.GMul A] (w₁ w₂ : ∀ i : ℕ, A i) :
    swWhitneySum w₁ w₂ 0 = GradedMonoid.GMul.mul (w₁ 0) (w₂ 0) := by
  rw [swWhitneySum_apply, Finset.sum_range_one, swWhitneyTerm_of_le _ _ 0 0 le_rfl]
end GradedSWDefinitions

section GradedSemiringWhitneyProduct
variable {A : ℕ → Type u} [∀ i, AddCommMonoid (A i)]
private lemma eq_rec_zero_graded {a b : ℕ} (h : a = b) : (h ▸ (0 : A a) : A b) = 0 := by
  subst h; rfl

private lemma of_apply_eq_rec_graded {a b : ℕ} (h : a = b) (x : A a) :
    DirectSum.of A a x b = h ▸ x := by subst h; exact DirectSum.of_eq_same a x

variable [DirectSum.GSemiring A]
private lemma gMul_one_left_graded (n : ℕ) (x : A n) :
    Nat.zero_add n ▸ GradedMonoid.GMul.mul (GradedMonoid.GOne.one : A 0) x = x := by
  have h := GradedMonoid.GMonoid.one_mul (GradedMonoid.mk n x)
  exact eq_of_heq ((eqRec_heq (Nat.zero_add n) _).trans (Sigma.mk.inj h).2)

private lemma gMul_one_right_graded (n : ℕ) (x : A n) :
    GradedMonoid.GMul.mul x (GradedMonoid.GOne.one : A 0) = x := by
  have h := GradedMonoid.GMonoid.mul_one (GradedMonoid.mk n x)
  exact eq_of_heq (Sigma.mk.inj h).2

/-- Every rank-`n` Stiefel–Whitney sequence with `n ≤ 1` satisfies `SatisfiesWuThreeSW`. -/
theorem IsStiefelWhitneySeq.satisfiesWuThreeSW_of_le_one {n : ℕ} {w : ∀ i : ℕ, A i}
    [hw : IsStiefelWhitneySeq n w] (hn : n ≤ 1) : SatisfiesWuThreeSW w where
  w_three_eq_mul := by
    rw [hw.w_eq_zero_of_gt (by omega : n < 2), hw.w_eq_zero_of_gt (by omega : n < 3),
      DirectSum.GNonUnitalNonAssocSemiring.mul_zero]

/-- For Stiefel–Whitney sequences `w₁, w₂`, `swWhitneySum w₁ w₂ 0 = 1`. -/
theorem swWhitneySum_zero_of_isStiefelWhitneySeq {n₁ n₂ : ℕ} {w₁ w₂ : ∀ i : ℕ, A i}
    [hw₁ : IsStiefelWhitneySeq n₁ w₁] [hw₂ : IsStiefelWhitneySeq n₂ w₂] :
    swWhitneySum w₁ w₂ 0 = GradedMonoid.GOne.one := by
  rw [swWhitneySum_zero, hw₁.w_zero, hw₂.w_zero, gMul_one_right_graded]

/-- Degree-`1` additivity of `swWhitneySum`: `(w₁ ⊕ w₂)_1 = w₁ 1 + w₂ 1`. -/
theorem swWhitneySum_one {n₁ n₂ : ℕ} {w₁ w₂ : ∀ i : ℕ, A i}
    [hw₁ : IsStiefelWhitneySeq n₁ w₁] [hw₂ : IsStiefelWhitneySeq n₂ w₂] :
    swWhitneySum w₁ w₂ 1 = w₁ 1 + w₂ 1 := by
  have h1 : GradedMonoid.GMul.mul (GradedMonoid.GOne.one : A 0) (w₂ 1) = w₂ 1 :=
    gMul_one_left_graded 1 (w₂ 1)
  rw [swWhitneySum_apply, Finset.sum_range_succ, Finset.sum_range_one,
    swWhitneyTerm_of_le _ _ 1 0 (by decide), swWhitneyTerm_of_le _ _ 1 1 le_rfl]
  dsimp only [Nat.sub_zero, Nat.sub_self]
  rw [hw₁.w_zero, hw₂.w_zero, h1, gMul_one_right_graded 1 (w₁ 1), add_comm]

/-- Degree-`2` expansion of `swWhitneySum`: `(w₁ ⊕ w₂)_2 = w₁ 2 + w₁ 1 · w₂ 1 + w₂ 2`. -/
theorem swWhitneySum_two {n₁ n₂ : ℕ} {w₁ w₂ : ∀ i : ℕ, A i}
    [hw₁ : IsStiefelWhitneySeq n₁ w₁] [hw₂ : IsStiefelWhitneySeq n₂ w₂] :
    swWhitneySum w₁ w₂ 2 = w₁ 2 + GradedMonoid.GMul.mul (w₁ 1) (w₂ 1) + w₂ 2 := by
  have h2 : GradedMonoid.GMul.mul (GradedMonoid.GOne.one : A 0) (w₂ 2) = w₂ 2 :=
    gMul_one_left_graded 2 (w₂ 2)
  rw [swWhitneySum_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    swWhitneyTerm_of_le _ _ 2 0 (by decide), swWhitneyTerm_of_le _ _ 2 1 (by decide),
    swWhitneyTerm_of_le _ _ 2 2 le_rfl]
  dsimp only [Nat.sub_zero, Nat.reduceSub]
  rw [hw₁.w_zero, hw₂.w_zero, h2, gMul_one_right_graded 2 (w₁ 2)]; ac_rfl

private lemma swWhitneyTerm_eq_zero_of_exceed {n₁ n₂ m i : ℕ} {w₁ w₂ : ∀ k : ℕ, A k}
    [hw₁ : IsStiefelWhitneySeq n₁ w₁] [hw₂ : IsStiefelWhitneySeq n₂ w₂] (him : i ≤ m)
    (hex : n₁ < i ∨ n₂ < m - i) : swWhitneyTerm w₁ w₂ m i = 0 := by
  rw [swWhitneyTerm_of_le _ _ m i him]
  rcases hex with hi1 | hi2
  · rw [hw₁.w_eq_zero_of_gt hi1, DirectSum.GNonUnitalNonAssocSemiring.zero_mul, eq_rec_zero_graded]
  · rw [hw₂.w_eq_zero_of_gt hi2, DirectSum.GNonUnitalNonAssocSemiring.mul_zero, eq_rec_zero_graded]

/-- If `w₁` has rank `n₁` and `w₂` has rank `n₂`, then `swWhitneySum w₁ w₂` has rank `n₁ + n₂`. -/
theorem IsStiefelWhitneySeq.swWhitneySum {n₁ n₂ : ℕ} {w₁ w₂ : ∀ i : ℕ, A i}
    [IsStiefelWhitneySeq n₁ w₁] [IsStiefelWhitneySeq n₂ w₂] :
    IsStiefelWhitneySeq (n₁ + n₂) (swWhitneySum w₁ w₂) where
  w_zero := swWhitneySum_zero_of_isStiefelWhitneySeq (n₁ := n₁) (n₂ := n₂)
  w_eq_zero_of_gt {m} hm := by
    rw [swWhitneySum_apply]
    exact Finset.sum_eq_zero fun i hi ↦ swWhitneyTerm_eq_zero_of_exceed (n₁ := n₁) (n₂ := n₂)
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) (by omega)

/-- Multiplicativity of `topStiefelWhitney` under `swWhitneySum`. -/
theorem topStiefelWhitney_swWhitneySum {n₁ n₂ : ℕ} {w₁ w₂ : ∀ i : ℕ, A i}
    [IsStiefelWhitneySeq n₁ w₁] [IsStiefelWhitneySeq n₂ w₂] :
    topStiefelWhitney (n₁ + n₂) (swWhitneySum w₁ w₂) =
      GradedMonoid.GMul.mul (topStiefelWhitney n₁ w₁) (topStiefelWhitney n₂ w₂) := by
  rw [topStiefelWhitney_apply, topStiefelWhitney_apply, topStiefelWhitney_apply,
    swWhitneySum_apply, Finset.sum_eq_single n₁]
  · rw [swWhitneyTerm_of_le _ _ (n₁ + n₂) n₁ (Nat.le_add_right n₁ n₂)]
    have haux : ∀ (d : ℕ) (hd : d = n₂) (h : n₁ + d = n₁ + n₂),
        h ▸ GradedMonoid.GMul.mul (w₁ n₁) (w₂ d) = GradedMonoid.GMul.mul (w₁ n₁) (w₂ n₂) := by
      rintro d rfl h; rfl
    exact haux (n₁ + n₂ - n₁) (Nat.add_sub_cancel_left n₁ n₂) _
  · exact fun i hi hne ↦ swWhitneyTerm_eq_zero_of_exceed (n₁ := n₁) (n₂ := n₂)
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) (by omega)
  · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot

/-- **Total Whitney Product Theorem**: in `⨁ i, A i`,
`totalStiefelWhitney (n₁ + n₂) (swWhitneySum w₁ w₂) = totalStiefelWhitney n₁ w₁ *
totalStiefelWhitney n₂ w₂`. -/
theorem totalStiefelWhitney_swWhitneySum {n₁ n₂ : ℕ} {w₁ w₂ : ∀ i : ℕ, A i}
    [hw₁ : IsStiefelWhitneySeq n₁ w₁] [hw₂ : IsStiefelWhitneySeq n₂ w₂] :
    totalStiefelWhitney (n₁ + n₂) (swWhitneySum w₁ w₂) =
      totalStiefelWhitney n₁ w₁ * totalStiefelWhitney n₂ w₂ := by
  have hmul_eq :
      totalStiefelWhitney n₁ w₁ * totalStiefelWhitney n₂ w₂ =
        ∑ i ∈ Finset.range (n₁ + 1), ∑ j ∈ Finset.range (n₂ + 1),
          DirectSum.of A (i + j) (GradedMonoid.GMul.mul (w₁ i) (w₂ j)) := by
    rw [totalStiefelWhitney_def, totalStiefelWhitney_def, Finset.sum_mul_sum]
    simp only [DirectSum.of_mul_of]
  rw [hmul_eq]; ext m; simp only [DirectSum.sum_apply]
  by_cases hm : m ≤ n₁ + n₂
  · rw [totalStiefelWhitney_apply_of_le _ hm, swWhitneySum_apply]
    have hinner : ∀ i : ℕ,
        ∑ j ∈ Finset.range (n₂ + 1),
          (DirectSum.of A (i + j) (GradedMonoid.GMul.mul (w₁ i) (w₂ j))) m =
        swWhitneyTerm w₁ w₂ m i := by
      intro i
      by_cases him : i ≤ m
      · by_cases hjm : m - i ≤ n₂
        · rw [Finset.sum_eq_single (m - i), swWhitneyTerm_of_le _ _ _ _ him]
          exacts [of_apply_eq_rec_graded (by omega) _,
            fun j _ _ ↦ DirectSum.of_eq_of_ne (i + j) m _ (by omega),
            fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjm)) hnot]
        · rw [swWhitneyTerm_eq_zero_of_exceed (n₁ := n₁) (n₂ := n₂) him (Or.inr (by omega))]
          exact Finset.sum_eq_zero fun j hj ↦ DirectSum.of_eq_of_ne (i + j) m _
            (by have := Finset.mem_range.mp hj; omega)
      · rw [swWhitneyTerm_of_gt _ _ _ _ (by omega)]
        exact Finset.sum_eq_zero fun j _ ↦ DirectSum.of_eq_of_ne (i + j) m _ (by omega)
    simp_rw [hinner]
    by_cases hmn1 : m ≤ n₁
    · exact Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hnot ↦
        swWhitneyTerm_of_gt _ _ _ _ (by simp only [Finset.mem_range] at hnot; omega)
    · symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi hnot ↦ ?_
      exact swWhitneyTerm_eq_zero_of_exceed (n₁ := n₁) (n₂ := n₂)
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        (Or.inl (by simp only [Finset.mem_range] at hnot; omega))
  · rw [totalStiefelWhitney_apply_of_gt _ (by omega)]; symm
    exact Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦
      DirectSum.of_eq_of_ne (i + j) m _
        (by have := Finset.mem_range.mp hi; have := Finset.mem_range.mp hj; omega)

/-- Two-out-of-three right orientability cancellation for `swWhitneySum`. -/
theorem isOrientableSW_swWhitneySum_iff_right {n₁ n₂ : ℕ} {w₁ w₂ : ∀ i : ℕ, A i}
    [IsStiefelWhitneySeq n₁ w₁] [IsStiefelWhitneySeq n₂ w₂] [hor₁ : IsOrientableSW w₁] :
    IsOrientableSW (swWhitneySum w₁ w₂) ↔ IsOrientableSW w₂ := by
  rw [isOrientableSW_iff, isOrientableSW_iff, swWhitneySum_one (n₁ := n₁) (n₂ := n₂),
    hor₁.w_one_eq_zero, zero_add]

/-- Two-out-of-three left orientability cancellation for `swWhitneySum`. -/
theorem isOrientableSW_swWhitneySum_iff_left {n₁ n₂ : ℕ} {w₁ w₂ : ∀ i : ℕ, A i}
    [IsStiefelWhitneySeq n₁ w₁] [IsStiefelWhitneySeq n₂ w₂] [hor₂ : IsOrientableSW w₂] :
    IsOrientableSW (swWhitneySum w₁ w₂) ↔ IsOrientableSW w₁ := by
  rw [isOrientableSW_iff, isOrientableSW_iff, swWhitneySum_one (n₁ := n₁) (n₂ := n₂),
    hor₂.w_one_eq_zero, add_zero]

/-- Two-out-of-three right spin cancellation for `swWhitneySum`. -/
theorem isSpinSW_swWhitneySum_iff_right {n₁ n₂ : ℕ} {w₁ w₂ : ∀ i : ℕ, A i}
    [IsStiefelWhitneySeq n₁ w₁] [IsStiefelWhitneySeq n₂ w₂] [hs₁ : IsSpinSW w₁] :
    IsSpinSW (swWhitneySum w₁ w₂) ↔ IsSpinSW w₂ := by
  rw [isSpinSW_iff, isSpinSW_iff, swWhitneySum_one (n₁ := n₁) (n₂ := n₂),
    swWhitneySum_two (n₁ := n₁) (n₂ := n₂), hs₁.w_one_eq_zero, hs₁.w_two_eq_zero,
    DirectSum.GNonUnitalNonAssocSemiring.zero_mul, zero_add, zero_add, zero_add]

/-- Two-out-of-three left spin cancellation for `swWhitneySum`. -/
theorem isSpinSW_swWhitneySum_iff_left {n₁ n₂ : ℕ} {w₁ w₂ : ∀ i : ℕ, A i}
    [IsStiefelWhitneySeq n₁ w₁] [IsStiefelWhitneySeq n₂ w₂] [hs₂ : IsSpinSW w₂] :
    IsSpinSW (swWhitneySum w₁ w₂) ↔ IsSpinSW w₁ := by
  rw [isSpinSW_iff, isSpinSW_iff, swWhitneySum_one (n₁ := n₁) (n₂ := n₂),
    swWhitneySum_two (n₁ := n₁) (n₂ := n₂), hs₂.w_one_eq_zero, hs₂.w_two_eq_zero,
    DirectSum.GNonUnitalNonAssocSemiring.mul_zero, add_zero, add_zero, add_zero]
end GradedSemiringWhitneyProduct

section GradedWuRealization
variable {A : ℕ → Type u} [∀ i, AddCommMonoid (A i)]

/-- If `c : ℕ → R` vanishes above `n / 2`, then `polyWuCoeff c i = 0` for all `n < i`. -/
theorem polyWuCoeff_eq_zero_of_gt {R : Type*} [Semiring R] {n i : ℕ} {c : ℕ → R}
    (hc : ∀ r : ℕ, n / 2 < r → c r = 0) (hi : n < i) : polyWuCoeff c i = 0 := by
  rw [polyWuCoeff_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : i - j < j
  · simp [Nat.choose_eq_zero_of_lt hj]
  · rw [hc (i - j) (by omega), mul_zero]

namespace SteenrodSquares
/-- If `v r = 0` for all `n / 2 < r`, then `wuStiefelWhitney v i = 0` for all `n < i`. -/
theorem wuStiefelWhitney_eq_zero_of_gt [GradedMonoid.GMul A] [SteenrodSquares A]
    [IsSteenrodAlgebra A] {n i : ℕ} {v : ∀ m, A m}
    (hv : ∀ r : ℕ, n / 2 < r → v r = 0) (hi : n < i) : wuStiefelWhitney v i = 0 := by
  have hz {a b : ℕ} (h : a = b) : (h ▸ (0 : A a) : A b) = 0 := by subst h; rfl
  rw [wuStiefelWhitney_def]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : i - j.val < j.val
  · rw [IsSteenrodAlgebra.sq_of_gt (v (i - j.val)) hj]; exact hz _
  · rw [hv (i - j.val) (by omega), map_zero]; exact hz _

/-- **Graded Wu Realization**: if `v 0 = 1` and `v r = 0` for `n / 2 < r`, then
`wuStiefelWhitney v` is a rank-`n` Stiefel–Whitney sequence. -/
theorem isStiefelWhitneySeq_wuStiefelWhitney [DirectSum.GSemiring A] [SteenrodSquares A]
    [IsSteenrodAlgebra A] {n : ℕ} {v : ∀ m, A m}
    (hv0 : v 0 = GradedMonoid.GOne.one) (hv : ∀ r : ℕ, n / 2 < r → v r = 0) :
    IsStiefelWhitneySeq n (wuStiefelWhitney v) where
  w_zero := (wuStiefelWhitney_zero_deg v).trans hv0
  w_eq_zero_of_gt hi := wuStiefelWhitney_eq_zero_of_gt hv hi

/-- In a Steenrod algebra, `wuStiefelWhitney v` is orientable iff `v 1 = 0`. -/
theorem isOrientableSW_wuStiefelWhitney_iff [GradedMonoid.GMul A] [SteenrodSquares A]
    [IsSteenrodAlgebra A] (v : ∀ m, A m) : IsOrientableSW (wuStiefelWhitney v) ↔ v 1 = 0 := by
  rw [isOrientableSW_iff, wuStiefelWhitney_one_deg]

/-- In a graded semiring Steenrod algebra, `wuStiefelWhitney v` is spin iff `v 1 = 0 ∧ v 2 = 0`. -/
theorem isSpinSW_wuStiefelWhitney_iff [DirectSum.GSemiring A] [SteenrodSquares A]
    [IsSteenrodAlgebra A] (v : ∀ m, A m) : IsSpinSW (wuStiefelWhitney v) ↔ v 1 = 0 ∧ v 2 = 0 := by
  rw [isSpinSW_iff, wuStiefelWhitney_one_deg, wuStiefelWhitney_two_deg]
  refine ⟨fun ⟨hv1, hv2⟩ ↦ ⟨hv1, ?_⟩, fun ⟨hv1, hv2⟩ ↦ ⟨hv1, ?_⟩⟩
  · rwa [hv1, DirectSum.GNonUnitalNonAssocSemiring.zero_mul, add_zero] at hv2
  · rw [hv1, hv2, DirectSum.GNonUnitalNonAssocSemiring.zero_mul, add_zero]
end SteenrodSquares
end GradedWuRealization

/-! ### Power-of-two binomial congruences, unreduced Wu formula, and Wu's theorem -/

/-- Highest power-of-two remainder `k(m) = m - 2 ^ Nat.log 2 m`. -/
def powTwoRem (m : ℕ) : ℕ := m - 2 ^ Nat.log 2 m

/-- Definitional unfolding of `powTwoRem`. -/
theorem powTwoRem_def (m : ℕ) : powTwoRem m = m - 2 ^ Nat.log 2 m := rfl

/-- On exact powers of `2`, the remainder `powTwoRem (2 ^ k)` vanishes. -/
@[simp, grind =] theorem powTwoRem_two_pow (k : ℕ) : powTwoRem (2 ^ k) = 0 := by
  rw [powTwoRem_def, Nat.log_pow (by decide : 1 < 2) k, Nat.sub_self]

/-- For `0 < m`, `2 ^ Nat.log 2 m + powTwoRem m = m`. -/
theorem two_pow_log_add_powTwoRem {m : ℕ} (hm : 0 < m) :
    2 ^ Nat.log 2 m + powTwoRem m = m := Nat.add_sub_of_le (Nat.pow_log_le_self 2 (Nat.ne_of_gt hm))

/-- For `0 < m`, `powTwoRem m < 2 ^ Nat.log 2 m`. -/
theorem powTwoRem_lt_two_pow {m : ℕ} (hm : 0 < m) : powTwoRem m < 2 ^ Nat.log 2 m := by
  have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  have := Nat.pow_log_le_self 2 (Nat.ne_of_gt hm); rw [pow_succ] at hlt; rw [powTwoRem_def]; omega

/-- For `0 < m`, `powTwoRem m = 0` iff `∃ s : ℕ, m = 2 ^ s`. -/
theorem powTwoRem_eq_zero_iff_exists_pow_two {m : ℕ} (hm : 0 < m) :
    powTwoRem m = 0 ↔ ∃ s : ℕ, m = 2 ^ s :=
  ⟨fun h0 ↦ ⟨Nat.log 2 m, by have := two_pow_log_add_powTwoRem hm; omega⟩,
    by rintro ⟨s, rfl⟩; exact powTwoRem_two_pow s⟩

/-- If `0 < m` is not a power of `2`, then `0 < powTwoRem m`. -/
theorem powTwoRem_pos_of_not_exists_pow_two {m : ℕ} (hm : 0 < m) (hnot : ¬ ∃ r : ℕ, m = 2 ^ r) :
    0 < powTwoRem m := by
  by_contra hle
  exact hnot ((powTwoRem_eq_zero_iff_exists_pow_two hm).mp (by omega))

/-- Frobenius polynomial identity `(1 + X) ^ (2 ^ r) = 1 + X ^ (2 ^ r)` in `(ZMod 2)[X]`. -/
theorem one_add_X_pow_two_pow_zmod_two (r : ℕ) :
    ((1 + X : (ZMod 2)[X]) ^ (2 ^ r)) = 1 + X ^ (2 ^ r) := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, pow_mul, ih, CharTwo.add_sq, one_pow, ← pow_mul]

/-- For `0 < k < 2 ^ r`, `((2 ^ r).choose k : ZMod 2) = 0`. -/
theorem choose_two_pow_zmod_two {r k : ℕ} (hk0 : 0 < k) (hkr : k < 2 ^ r) :
    ((Nat.choose (2 ^ r) k : ℕ) : ZMod 2) = 0 := by
  rw [← Polynomial.coeff_one_add_X_pow (ZMod 2) (2 ^ r) k, one_add_X_pow_two_pow_zmod_two]
  simp [coeff_one, coeff_X_pow, show k ≠ 0 ∧ k ≠ 2 ^ r by omega]

/-- For `k < 2 ^ r`, `((2 ^ r - 1).choose k : ZMod 2) = 1`. -/
@[grind =] theorem choose_two_pow_sub_one_zmod_two {r k : ℕ} (hkr : k < 2 ^ r) :
    ((Nat.choose (2 ^ r - 1) k : ℕ) : ZMod 2) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hc := Nat.choose_succ_left (2 ^ r - 1) (k + 1) (Nat.succ_pos k)
    rw [Nat.sub_add_cancel Nat.one_le_two_pow, Nat.add_sub_cancel] at hc
    have h0 := choose_two_pow_zmod_two (Nat.succ_pos k) hkr
    rw [hc, Nat.cast_add, ih (by omega)] at h0; exact CharTwo.add_eq_zero.mp h0 ▸ rfl

/-- Mod-`2` Wu binomial coefficient `c_Wu(j, k, t) : ZMod 2`, equal to `1` at `t = 0` and
`((j - k + (t - 1)).choose t : ZMod 2)` for `1 ≤ t`. -/
def wuBinom (j k t : ℕ) : ZMod 2 :=
  if t = 0 then 1 else (Nat.choose (j - k + (t - 1)) t : ZMod 2)

/-- Definitional unfolding of `wuBinom`. -/
theorem wuBinom_def (j k t : ℕ) :
    wuBinom j k t = if t = 0 then 1 else (Nat.choose (j - k + (t - 1)) t : ZMod 2) := rfl

/-- At `t = 0`, `wuBinom j k 0 = 1`. -/
@[simp, grind =] theorem wuBinom_zero (j k : ℕ) : wuBinom j k 0 = 1 := rfl

/-- For `0 < t`, `wuBinom j k t` evaluates to `((j - k + (t - 1)).choose t : ZMod 2)`. -/
theorem wuBinom_of_pos (j k : ℕ) {t : ℕ} (ht : 0 < t) :
    wuBinom j k t = (Nat.choose (j - k + (t - 1)) t : ZMod 2) := by simp [wuBinom_def, ht.ne']

/-- Non-truncation equivalence: for `k ≤ j` and `1 ≤ t`, natural subtraction in `j - k + (t - 1)`
coincides with integer subtraction `(j : ℤ) - k + t - 1`. -/
theorem wuBinom_sub_intCast {j k t : ℕ} (hkj : k ≤ j) (ht : 1 ≤ t) :
    ((j - k + (t - 1) : ℕ) : ℤ) = (j : ℤ) - k + t - 1 := by omega

/-- At `k = j` and `0 < t`, `wuBinom j j t = 0`. -/
theorem wuBinom_self_of_pos (j : ℕ) {t : ℕ} (ht : 0 < t) : wuBinom j j t = 0 := by
  rw [wuBinom_of_pos j j ht, Nat.sub_self, Nat.zero_add,
    Nat.choose_eq_zero_of_lt (by omega : t - 1 < t), Nat.cast_zero]

/-- For `k ≤ j`, `wuBinom j k k = ((j - 1).choose k : ZMod 2)`. -/
theorem wuBinom_self_right {j k : ℕ} (hkj : k ≤ j) :
    wuBinom j k k = (Nat.choose (j - 1) k : ZMod 2) := by
  rcases k with _ | k
  · simp [wuBinom_def]
  · rw [wuBinom_of_pos j (k + 1) (Nat.succ_pos k)]; congr 2; omega

private lemma not_exists_pow_two_of_between {m r : ℕ} (hlo : 2 ^ r < m) (hhi : m < 2 ^ (r + 1)) :
    ¬ ∃ s : ℕ, m = 2 ^ s := by
  rintro ⟨s, rfl⟩
  by_cases hsr : s ≤ r
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) hsr; omega
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show r + 1 ≤ s by omega); omega

/-- Adams/Atiyah–Hirzebruch `{1, 2, 4, 8}` vanishing criterion: if every minimal positive nonzero
degree of `w` lies in `{1, 2, 4, 8}` and `w 1 = w 2 = w 4 = w 8 = 0`, then `w n = 0` for all
`0 < n`. -/
theorem sw_eq_zero_of_first_nonzero_mem_one_two_four_eight
    {H : ℕ → Type*} [∀ n, Zero (H n)] (w : ∀ n : ℕ, H n)
    (hfirst : ∀ m : ℕ, 0 < m → (∀ i : ℕ, 1 ≤ i → i < m → w i = 0) →
      w m ≠ 0 → m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 8)
    (hw1 : w 1 = 0) (hw2 : w 2 = 0) (hw4 : w 4 = 0) (hw8 : w 8 = 0)
    {n : ℕ} (hn : 0 < n) : w n = 0 := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    by_contra hwm
    have hprev : ∀ i : ℕ, 1 ≤ i → i < m → w i = 0 := fun i hi1 him ↦ ih i him (by omega)
    rcases hfirst m hn hprev hwm with rfl | rfl | rfl | rfl <;> contradiction

section UnreducedWuFormula
variable {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)] [∀ n, Module (ZMod 2) (A n)]

/-- The `t`-th summand `wuBinom j k t • (w (k - t) · w (j + t))` in `A (j + k)` of Wu's unreduced
formula for `Sqᵏ_j(w_j)` (`0` when `k < t`). -/
def wuSummand [GradedMonoid.GMul A] (w : ∀ n : ℕ, A n) (j k t : ℕ) : A (j + k) :=
  if h : (k - t) + (j + t) = j + k then
    wuBinom j k t • (h ▸ GradedMonoid.GMul.mul (w (k - t)) (w (j + t)))
  else 0

/-- Definitional unfolding of `wuSummand`. -/
theorem wuSummand_def [GradedMonoid.GMul A] (w : ∀ n : ℕ, A n) (j k t : ℕ) :
    wuSummand w j k t = if h : (k - t) + (j + t) = j + k then
        wuBinom j k t • (h ▸ GradedMonoid.GMul.mul (w (k - t)) (w (j + t)))
      else 0 := rfl

/-- For `t ≤ k`, `wuSummand w j k t` evaluates to `wuBinom j k t • (w (k - t) · w (j + t))`
transported to degree `j + k`. -/
@[simp, grind =] theorem wuSummand_of_le [GradedMonoid.GMul A] (w : ∀ n : ℕ, A n) (j k t : ℕ)
    (ht : t ≤ k) : wuSummand w j k t = wuBinom j k t • ((by omega : (k - t) + (j + t) = j + k) ▸
        GradedMonoid.GMul.mul (w (k - t)) (w (j + t))) := by
  simp only [wuSummand, show (k - t) + (j + t) = j + k by omega, ↓reduceDIte]

/-- For `k < t`, `wuSummand w j k t` vanishes. -/
@[simp, grind =] theorem wuSummand_of_gt [GradedMonoid.GMul A] (w : ∀ n : ℕ, A n) (j k t : ℕ)
    (ht : k < t) : wuSummand w j k t = 0 := by
  simp only [wuSummand, show ¬ ((k - t) + (j + t) = j + k) by omega, ↓reduceDIte]

/-- At `k = j`, `∑ t ∈ Finset.range (j + 1), wuSummand w j j t = w j · w j`. -/
theorem sum_wuSummand_self [GradedMonoid.GMul A] (w : ∀ n : ℕ, A n) (j : ℕ) :
    ∑ t ∈ Finset.range (j + 1), wuSummand w j j t = GradedMonoid.GMul.mul (w j) (w j) := by
  rw [Finset.sum_range_succ', Finset.sum_eq_zero fun t ht ↦ by
      rw [wuSummand_of_le w j j (t + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp ht)),
        wuBinom_self_of_pos j (Nat.succ_pos t), zero_smul],
    zero_add, wuSummand_of_le w j j 0 (Nat.zero_le j), wuBinom_zero, one_smul]; rfl

variable [DirectSum.GSemiring A]

/-- When `t ≤ k` and `w (k - t) = 0`, `wuSummand w j k t = 0`. -/
theorem wuSummand_eq_zero_of_w_sub_eq_zero {w : ∀ n : ℕ, A n} {j k t : ℕ} (ht : t ≤ k)
    (hw : w (k - t) = 0) : wuSummand w j k t = 0 := by
  rw [wuSummand_of_le w j k t ht, hw, DirectSum.GNonUnitalNonAssocSemiring.zero_mul,
    eq_rec_zero_graded, smul_zero]

/-- When `w 0 = 1`, `wuSummand w j k k = wuBinom j k k • w (j + k)`. -/
theorem wuSummand_self_right {w : ∀ n : ℕ, A n} (hw0 : w 0 = GradedMonoid.GOne.one) (j k : ℕ) :
    wuSummand w j k k = wuBinom j k k • w (j + k) := by
  rw [wuSummand_of_le w j k k le_rfl]
  have haux : ∀ (z : ℕ) (hz : z = 0) (h : z + (j + k) = j + k),
      h ▸ GradedMonoid.GMul.mul (w z) (w (j + k)) =
        Nat.zero_add (j + k) ▸ GradedMonoid.GMul.mul (w 0) (w (j + k)) := by
    rintro z rfl h; rfl
  rw [haux (k - k) (Nat.sub_self k), hw0, gMul_one_left_graded (j + k) (w (j + k))]

variable [SteenrodSquares A]

/-- `IsWuStiefelWhitney w` asserts `IsSteenrodAlgebra A`, `w 0 = 1`, and Wu's formula. -/
class IsWuStiefelWhitney (w : ∀ n : ℕ, A n) : Prop where
  /-- Ambient Steenrod algebra on `A`. -/ [toIsSteenrodAlgebra : IsSteenrodAlgebra A]
  /-- Degree-`0` normalization. -/ w_zero : w 0 = GradedMonoid.GOne.one
  /-- Unreduced Wu formula (`1 ≤ j`, `k ≤ j`). -/
  sq_w_eq_sum_wuSummand {j k : ℕ} (hj : 1 ≤ j) (hkj : k ≤ j) :
    SteenrodSquares.sq k j (w j) = ∑ t ∈ Finset.range (k + 1), wuSummand w j k t

attribute [instance] IsWuStiefelWhitney.toIsSteenrodAlgebra

/-- Characterization of `IsWuStiefelWhitney w` by its three defining conditions. -/
@[simp, grind =] theorem isWuStiefelWhitney_iff (w : ∀ n : ℕ, A n) :
    IsWuStiefelWhitney w ↔ IsSteenrodAlgebra A ∧ w 0 = GradedMonoid.GOne.one ∧
      ∀ (j k : ℕ), 1 ≤ j → k ≤ j →
        SteenrodSquares.sq k j (w j) = ∑ t ∈ Finset.range (k + 1), wuSummand w j k t :=
  ⟨fun h ↦ ⟨h.toIsSteenrodAlgebra, h.w_zero, fun _ _ hj hkj ↦ h.sq_w_eq_sum_wuSummand hj hkj⟩,
    fun ⟨hA, hw0, hwu⟩ ↦ @IsWuStiefelWhitney.mk _ _ _ _ _ w hA hw0 fun hj hkj ↦ hwu _ _ hj hkj⟩

namespace IsWuStiefelWhitney
variable {w : ∀ n : ℕ, A n} [IsWuStiefelWhitney w]

/-- Reduced Wu formula under low-degree vanishing: if `1 ≤ j`, `k ≤ j`, and `w i = 0` for all
`1 ≤ i ≤ k`, then `Sqᵏ_j(w_j) = ((j - 1).choose k : ZMod 2) • w (j + k)`. -/
theorem sq_w_eq_of_w_eq_zero_le {j k : ℕ} (hj : 1 ≤ j) (hkj : k ≤ j)
    (hvan : ∀ i : ℕ, 1 ≤ i → i ≤ k → w i = 0) :
    SteenrodSquares.sq k j (w j) = ((Nat.choose (j - 1) k : ℕ) : ZMod 2) • w (j + k) := by
  rw [IsWuStiefelWhitney.sq_w_eq_sum_wuSummand (w := w) hj hkj, Finset.sum_range_succ,
    Finset.sum_eq_zero fun t ht ↦ wuSummand_eq_zero_of_w_sub_eq_zero
      (by have := Finset.mem_range.mp ht; omega) (hvan (k - t)
        (by have := Finset.mem_range.mp ht; omega) (by omega)),
    zero_add, wuSummand_self_right (IsWuStiefelWhitney.w_zero (w := w)), wuBinom_self_right hkj]

/-- Power-of-two Wu reduction: if `k < 2 ^ r` and `w i = 0` for `1 ≤ i ≤ k`, then
`Sqᵏ_{2^r}(w_{2^r}) = w (2 ^ r + k)`. -/
theorem sq_w_pow_two_eq_of_le {r k : ℕ} (hkr : k < 2 ^ r)
    (hvan : ∀ i : ℕ, 1 ≤ i → i ≤ k → w i = 0) :
    SteenrodSquares.sq k (2 ^ r) (w (2 ^ r)) = w (2 ^ r + k) := by
  rw [sq_w_eq_of_w_eq_zero_le (w := w) Nat.one_le_two_pow (le_of_lt hkr) hvan,
    choose_two_pow_sub_one_zmod_two hkr, one_smul]

/-- If `0 < m` is not a power of `2` and `w i = 0` for all `1 ≤ i < m`, then `w m = 0`. -/
theorem w_eq_zero_of_not_pow_two {m : ℕ} (hm : 0 < m) (hnot : ¬ ∃ r : ℕ, m = 2 ^ r)
    (hprev : ∀ i : ℕ, 1 ≤ i → i < m → w i = 0) : w m = 0 := by
  have hsum := two_pow_log_add_powTwoRem hm
  have hk_pos := powTwoRem_pos_of_not_exists_pow_two hm hnot
  have hwu := sq_w_pow_two_eq_of_le (w := w) (powTwoRem_lt_two_pow hm) fun i hi1 hik ↦
    hprev i hi1 (by have := @Nat.one_le_two_pow (Nat.log 2 m); omega)
  rw [hprev (2 ^ Nat.log 2 m) Nat.one_le_two_pow (by omega), map_zero] at hwu
  rw [← hsum, ← hwu]

/-- **Wu's Power-of-Two Theorem**: if `0 < m` is the smallest positive degree with `w m ≠ 0`, then
`∃ r : ℕ, m = 2 ^ r`. -/
theorem exists_pow_two_of_first_nonzero {m : ℕ} (hm : 0 < m)
    (hprev : ∀ i : ℕ, 1 ≤ i → i < m → w i = 0) (hwm : w m ≠ 0) : ∃ r : ℕ, m = 2 ^ r := by
  by_contra hnot
  exact hwm (w_eq_zero_of_not_pow_two hm hnot hprev)

private lemma w_eq_zero_of_between {m r : ℕ} (hlo : 2 ^ r < m) (hhi : m < 2 ^ (r + 1))
    (hprev : ∀ i : ℕ, 1 ≤ i → i ≤ m - 1 → w i = 0) : w m = 0 :=
  w_eq_zero_of_not_pow_two (by omega) (not_exists_pow_two_of_between hlo hhi) fun i hi1 him ↦
    hprev i hi1 (by omega)

/-- Vanishing in degree `3`: if `w i = 0` for `1 ≤ i ≤ 2`, then `w 3 = 0`. -/
theorem w_three_eq_zero (h : ∀ i : ℕ, 1 ≤ i → i ≤ 2 → w i = 0) : w 3 = 0 :=
  w_eq_zero_of_between (r := 1) (by decide) (by decide) h

/-- Vanishing in degree `5`: if `w i = 0` for `1 ≤ i ≤ 4`, then `w 5 = 0`. -/
theorem w_five_eq_zero (h : ∀ i : ℕ, 1 ≤ i → i ≤ 4 → w i = 0) : w 5 = 0 :=
  w_eq_zero_of_between (r := 2) (by decide) (by decide) h

/-- Vanishing in degree `6`: if `w i = 0` for `1 ≤ i ≤ 5`, then `w 6 = 0`. -/
theorem w_six_eq_zero (h : ∀ i : ℕ, 1 ≤ i → i ≤ 5 → w i = 0) : w 6 = 0 :=
  w_eq_zero_of_between (r := 2) (by decide) (by decide) h
end IsWuStiefelWhitney
end UnreducedWuFormula
end AlgebraicTopology

/-! ### Polynomial splitting models and Wu witnesses on `Polynomial.monomialSubmodule` -/

namespace Polynomial
open AlgebraicTopology

/-- Homogeneous sequence `i ↦ monomialLinearEquiv R i (P.coeff i)` in `monomialSubmodule R`
associated with `P : R[X]`. -/
noncomputable def monomialSeq (R : Type*) [Semiring R] (P : R[X]) (i : ℕ) :
    monomialSubmodule R i := monomialLinearEquiv R i (P.coeff i)

/-- Evaluation of `monomialSeq R P` in degree `i`. -/
@[simp, grind =] theorem monomialSeq_apply (R : Type*) [Semiring R] (P : R[X]) (i : ℕ) :
    monomialSeq R P i = monomialLinearEquiv R i (P.coeff i) := rfl

/-- Under `monomialSeq`, `swWhitneySum` corresponds to polynomial multiplication `P * Q`. -/
theorem swWhitneySum_monomialSeq {R : Type*} [Semiring R] (P Q : R[X]) :
    swWhitneySum (monomialSeq R P) (monomialSeq R Q) = monomialSeq R (P * Q) := by
  funext m
  rw [swWhitneySum_apply, monomialSeq_apply, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ P.coeff i * Q.coeff j) m, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [swWhitneyTerm_of_le _ _ m i him, monomialSeq_apply, monomialSeq_apply,
    gMul_monomialLinearEquiv, eq_rec_monomialLinearEquiv]

/-- `IsStiefelWhitneySeq n (monomialSeq R P)` holds iff `P.coeff 0 = 1` and `P.coeff i = 0` for
`n < i`. -/
theorem isStiefelWhitneySeq_monomialSeq_iff {R : Type*} [Semiring R] (n : ℕ) (P : R[X]) :
    IsStiefelWhitneySeq n (monomialSeq R P) ↔ P.coeff 0 = 1 ∧ ∀ i : ℕ, n < i → P.coeff i = 0 := by
  rw [isStiefelWhitneySeq_iff, gOne_eq_monomialLinearEquiv R, monomialSeq_apply,
    (monomialLinearEquiv R 0).injective.eq_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
  rw [monomialSeq_apply, ← (monomialLinearEquiv R i).map_zero,
    (monomialLinearEquiv R i).injective.eq_iff]

/-- Negative `[Nontrivial]` witness: `1 + X ^ 2` on `monomialSubmodule (ZMod 2)` satisfies
degree-`0` normalization yet has a nonzero degree-`2` class, hence fails `IsStiefelWhitneySeq 1`. -/
theorem not_isStiefelWhitneySeq_one_one_add_X_sq :
    ¬ IsStiefelWhitneySeq 1 (monomialSeq (ZMod 2) (1 + X ^ 2)) := by
  rw [isStiefelWhitneySeq_monomialSeq_iff]
  rintro ⟨_, hgt⟩
  have h2 := hgt 2 (by decide)
  simp [coeff_one, coeff_X_pow] at h2

/-- Negative `[Nontrivial]` witness: the zero polynomial on `monomialSubmodule (ZMod 2)` fails
degree-`0` normalization `w 0 = 1`, hence fails `IsStiefelWhitneySeq n` for every `n : ℕ`. -/
theorem not_isStiefelWhitneySeq_zero_poly (n : ℕ) :
    ¬ IsStiefelWhitneySeq n (monomialSeq (ZMod 2) 0) := by
  rw [isStiefelWhitneySeq_monomialSeq_iff]
  rintro ⟨h0, _⟩
  simp at h0

/-- `IsOrientableSW (monomialSeq R P)` holds iff `P.coeff 1 = 0`. -/
theorem isOrientableSW_monomialSeq_iff {R : Type*} [Semiring R] (P : R[X]) :
    IsOrientableSW (monomialSeq R P) ↔ P.coeff 1 = 0 := by
  rw [isOrientableSW_iff, monomialSeq_apply, ← (monomialLinearEquiv R 1).map_zero,
    (monomialLinearEquiv R 1).injective.eq_iff]

/-- `IsSpinSW (monomialSeq R P)` holds iff `P.coeff 1 = 0 ∧ P.coeff 2 = 0`. -/
theorem isSpinSW_monomialSeq_iff {R : Type*} [Semiring R] (P : R[X]) :
    IsSpinSW (monomialSeq R P) ↔ P.coeff 1 = 0 ∧ P.coeff 2 = 0 := by
  rw [isSpinSW_iff, monomialSeq_apply, monomialSeq_apply, ← (monomialLinearEquiv R 1).map_zero,
    ← (monomialLinearEquiv R 2).map_zero, (monomialLinearEquiv R 1).injective.eq_iff,
    (monomialLinearEquiv R 2).injective.eq_iff]

/-- `SatisfiesWuThreeSW (monomialSeq R P)` holds iff `P.coeff 3 = P.coeff 1 * P.coeff 2`. -/
theorem satisfiesWuThreeSW_monomialSeq_iff {R : Type*} [Semiring R] (P : R[X]) :
    SatisfiesWuThreeSW (monomialSeq R P) ↔ P.coeff 3 = P.coeff 1 * P.coeff 2 := by
  rw [satisfiesWuThreeSW_iff, monomialSeq_apply, monomialSeq_apply, monomialSeq_apply,
    gMul_monomialLinearEquiv, (monomialLinearEquiv R 3).injective.eq_iff]

private lemma coeff_prod_one_add_C_mul_X {R : Type*} [CommSemiring R] {ι : Type*}
    (s : Finset ι) (α : ι → R) :
    (∏ i ∈ s, (1 + C (α i) * X)).coeff 0 = 1 ∧
      (∏ i ∈ s, (1 + C (α i) * X)).coeff 1 = ∑ i ∈ s, α i ∧
      (∏ i ∈ s, (1 + C (α i) * X)).natDegree ≤ s.card := by
  classical
  have h0 : ∀ t : Finset ι, (∏ i ∈ t, (1 + C (α i) * X)).coeff 0 = 1 := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a u ha ih => rw [Finset.prod_insert ha, mul_coeff_zero, ih]; simp
  refine ⟨h0 s, ?_, (natDegree_prod_le s _).trans ((Finset.sum_le_card_nsmul s _ 1 fun _ _ ↦
      (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans
        (by simp [natDegree_X_le])))).trans_eq (Nat.mul_one s.card))⟩
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, add_mul, one_mul, mul_assoc, coeff_add,
      coeff_C_mul, coeff_X_mul, h0 t, ih, mul_one, add_comm]

/-- Splitting-root Stiefel–Whitney sequence `monomialSeq R (∏ i, (1 + C (α i) * X))`. -/
noncomputable def splittingSWSeq (R : Type*) [CommSemiring R] {ι : Type*} [Fintype ι]
    (α : ι → R) : ∀ i : ℕ, monomialSubmodule R i := monomialSeq R (∏ i : ι, (1 + C (α i) * X))

/-- Definitional unfolding of `splittingSWSeq`. -/
theorem splittingSWSeq_def (R : Type*) [CommSemiring R] {ι : Type*} [Fintype ι] (α : ι → R) :
    splittingSWSeq R α = monomialSeq R (∏ i : ι, (1 + C (α i) * X)) := rfl

/-- `splittingSWSeq R α` is a Stiefel–Whitney sequence of rank `Fintype.card ι`. -/
instance instIsStiefelWhitneySeqSplittingSWSeq (R : Type*) [CommSemiring R] {ι : Type*}
    [Fintype ι] (α : ι → R) : IsStiefelWhitneySeq (Fintype.card ι) (splittingSWSeq R α) := by
  rw [splittingSWSeq_def, isStiefelWhitneySeq_monomialSeq_iff]
  refine ⟨(coeff_prod_one_add_C_mul_X Finset.univ α).1, fun k hk ↦ ?_⟩
  refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ hk)
  simpa using (coeff_prod_one_add_C_mul_X Finset.univ α).2.2

/-- Disjoint union `Sum.elim α β` of splitting roots corresponds to `swWhitneySum`. -/
theorem splittingSWSeq_sumElim (R : Type*) [CommSemiring R] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (α : ι → R) (β : κ → R) :
    splittingSWSeq R (Sum.elim α β) = swWhitneySum (splittingSWSeq R α) (splittingSWSeq R β) := by
  rw [splittingSWSeq_def, splittingSWSeq_def, splittingSWSeq_def, swWhitneySum_monomialSeq]
  congr 1; simp [Fintype.prod_sum_type]

/-- `splittingSWSeq R α` is orientable iff `∑ i, α i = 0`. -/
theorem isOrientableSW_splittingSWSeq_iff (R : Type*) [CommSemiring R] {ι : Type*} [Fintype ι]
    (α : ι → R) : IsOrientableSW (splittingSWSeq R α) ↔ ∑ i : ι, α i = 0 := by
  rw [splittingSWSeq_def, isOrientableSW_monomialSeq_iff,
    (coeff_prod_one_add_C_mul_X Finset.univ α).2.1]

/-- Rank-`2` trivial Stiefel–Whitney sequence `1` (`TS^2` model) on `monomialSubmodule (ZMod 2)`. -/
noncomputable def sphereTwoSWSeq : ∀ i : ℕ, monomialSubmodule (ZMod 2) i :=
  splittingSWSeq (ZMod 2) (0 : Fin 2 → ZMod 2)

/-- `sphereTwoSWSeq` is a rank-`2` Stiefel–Whitney sequence. -/
instance instIsStiefelWhitneySeqSphereTwo : IsStiefelWhitneySeq 2 sphereTwoSWSeq :=
  instIsStiefelWhitneySeqSplittingSWSeq (ZMod 2) (0 : Fin 2 → ZMod 2)

/-- `sphereTwoSWSeq` is spin. -/
instance instIsSpinSWSphereTwo : IsSpinSW sphereTwoSWSeq := by
  have h1 : (∏ i : Fin 2, (1 + C ((0 : Fin 2 → ZMod 2) i) * X)) = 1 := by simp
  rw [sphereTwoSWSeq, splittingSWSeq_def, h1, isSpinSW_monomialSeq_iff]; simp [coeff_one]

/-- Rank-`1` tautological line bundle sequence `1 + X` (`γ^1 → ℝP^∞` model) on
`monomialSubmodule (ZMod 2)`. -/
noncomputable def tautologicalLineSWSeq : ∀ i : ℕ, monomialSubmodule (ZMod 2) i :=
  splittingSWSeq (ZMod 2) (fun _ : Fin 1 ↦ (1 : ZMod 2))

/-- `tautologicalLineSWSeq` is a rank-`1` Stiefel–Whitney sequence. -/
instance instIsStiefelWhitneySeqTautologicalLine : IsStiefelWhitneySeq 1 tautologicalLineSWSeq :=
  instIsStiefelWhitneySeqSplittingSWSeq (ZMod 2) (fun _ : Fin 1 ↦ (1 : ZMod 2))

/-- `tautologicalLineSWSeq` (`1 + X`) is not orientable. -/
theorem not_isOrientableSW_tautologicalLineSWSeq : ¬ IsOrientableSW tautologicalLineSWSeq := by
  rw [tautologicalLineSWSeq, isOrientableSW_splittingSWSeq_iff]; decide

/-- `tautologicalLineSWSeq` (`1 + X`) is not spin. -/
theorem not_isSpinSW_tautologicalLineSWSeq : ¬ IsSpinSW tautologicalLineSWSeq :=
  fun h ↦ not_isOrientableSW_tautologicalLineSWSeq h.toIsOrientableSW

/-- Rank-`3` spin sequence `1 + X ^ 3` on `monomialSubmodule (ZMod 2)` with `w_3 ≠ w_1 · w_2`. -/
noncomputable def rankThreeSpinNonWuSeq : ∀ i : ℕ, monomialSubmodule (ZMod 2) i :=
  monomialSeq (ZMod 2) (1 + X ^ 3)

/-- `rankThreeSpinNonWuSeq` is a rank-`3` Stiefel–Whitney sequence. -/
instance instIsStiefelWhitneySeqRankThreeSpinNonWu :
    IsStiefelWhitneySeq 3 rankThreeSpinNonWuSeq := by
  rw [rankThreeSpinNonWuSeq, isStiefelWhitneySeq_monomialSeq_iff]
  exact ⟨by simp, fun i hi ↦ by simp [coeff_one, coeff_X_pow, show i ≠ 0 ∧ i ≠ 3 by omega]⟩

/-- `rankThreeSpinNonWuSeq` (`1 + X ^ 3`) is spin. -/
instance instIsSpinSWRankThreeSpinNonWu : IsSpinSW rankThreeSpinNonWuSeq := by
  rw [rankThreeSpinNonWuSeq, isSpinSW_monomialSeq_iff]; simp [coeff_one, coeff_X_pow]

/-- `rankThreeSpinNonWuSeq` (`1 + X ^ 3`) violates `SatisfiesWuThreeSW` (`w_3 ≠ w_1 · w_2`). -/
theorem not_satisfiesWuThreeSW_rankThreeSpinNonWuSeq :
    ¬ SatisfiesWuThreeSW rankThreeSpinNonWuSeq := by
  rw [rankThreeSpinNonWuSeq, satisfiesWuThreeSW_monomialSeq_iff]; simp [coeff_one, coeff_X_pow]

/-- Scalar coefficient sequence `1` on `{0, 4}` and `0` elsewhere (`ℍP^∞` model `1 + X^4`). -/
def quatLineCoeff (n : ℕ) : ZMod 2 := if n = 0 ∨ n = 4 then 1 else 0

/-- Evaluation of `quatLineCoeff` at degree `n`. -/
@[simp, grind =] theorem quatLineCoeff_apply (n : ℕ) :
    quatLineCoeff n = if n = 0 ∨ n = 4 then 1 else 0 := rfl

/-- Homogeneous Stiefel–Whitney sequence `1 + X ^ 4` (`γ_ℍ^1 → ℍP^∞` model) on
`monomialSubmodule (ZMod 2)`. -/
noncomputable def quatLineSWSeq (n : ℕ) : monomialSubmodule (ZMod 2) n :=
  monomialLinearEquiv (ZMod 2) n (quatLineCoeff n)

/-- Definitional unfolding of `quatLineSWSeq`. -/
theorem quatLineSWSeq_def (n : ℕ) :
    quatLineSWSeq n = monomialLinearEquiv (ZMod 2) n (quatLineCoeff n) := rfl

/-- `quatLineSWSeq 4 = X ^ 4` is nonzero. -/
theorem quatLineSWSeq_four_ne_zero : quatLineSWSeq 4 ≠ 0 := fun h ↦ by
  have h0 : quatLineCoeff 4 = 0 := by
    simpa [quatLineSWSeq_def] using congrArg (monomialLinearEquiv (ZMod 2) 4).symm h
  revert h0; decide

/-- Evaluation of `wuSummand` on monomial sequences in `monomialSubmodule (ZMod 2)` for `t ≤ k`. -/
theorem wuSummand_monomialLinearEquiv_of_le (c : ℕ → ZMod 2) (j k t : ℕ) (ht : t ≤ k) :
    wuSummand (A := fun m ↦ monomialSubmodule (ZMod 2) m)
      (fun m ↦ monomialLinearEquiv (ZMod 2) m (c m)) j k t =
      monomialLinearEquiv (ZMod 2) (j + k) (wuBinom j k t * (c (k - t) * c (j + t))) := by
  rw [wuSummand_of_le _ _ _ _ ht, gMul_monomialLinearEquiv, eq_rec_monomialLinearEquiv,
    ← LinearEquiv.map_smul, smul_eq_mul]

private lemma quatLineCoeff_wu_sum_fin :
    ∀ jf kf : Fin 5, 1 ≤ jf.val → kf.val ≤ jf.val →
      (Nat.choose jf.val kf.val : ZMod 2) * quatLineCoeff jf.val = ∑ t ∈ Finset.range (kf.val + 1),
        wuBinom jf.val kf.val t * (quatLineCoeff (kf.val - t) * quatLineCoeff (jf.val + t)) := by
            decide

private lemma quatLineCoeff_wu_sum {j k : ℕ} (hj : 1 ≤ j) (hkj : k ≤ j) :
    (Nat.choose j k : ZMod 2) * quatLineCoeff j = ∑ t ∈ Finset.range (k + 1),
        wuBinom j k t * (quatLineCoeff (k - t) * quatLineCoeff (j + t)) := by
  by_cases hj5 : j < 5
  · exact quatLineCoeff_wu_sum_fin ⟨j, hj5⟩ ⟨k, by omega⟩ hj hkj
  · rw [quatLineCoeff_apply, ite_eq_right_iff.mpr fun h ↦ by omega, mul_zero]; symm
    exact Finset.sum_eq_zero fun t _ ↦ by
      rw [quatLineCoeff_apply (j + t), ite_eq_right_iff.mpr fun h ↦ by omega, mul_zero, mul_zero]

/-- `quatLineSWSeq` (`1 + X ^ 4`) satisfies `IsWuStiefelWhitney` on `monomialSubmodule (ZMod 2)`. -/
instance instIsWuStiefelWhitneyQuatLine : IsWuStiefelWhitney quatLineSWSeq where
  w_zero := (gOne_eq_monomialLinearEquiv (ZMod 2)).symm
  sq_w_eq_sum_wuSummand {j k} hj hkj := by
    have hsum :
        ∑ t ∈ Finset.range (k + 1),
          wuSummand (A := fun m ↦ monomialSubmodule (ZMod 2) m) quatLineSWSeq j k t =
        monomialLinearEquiv (ZMod 2) (j + k)
          (∑ t ∈ Finset.range (k + 1),
            wuBinom j k t * (quatLineCoeff (k - t) * quatLineCoeff (j + t))) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun t ht ↦
        wuSummand_monomialLinearEquiv_of_le quatLineCoeff j k t
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
    rw [hsum, quatLineSWSeq_def, sq_monomialLinearEquiv, quatLineCoeff_wu_sum hj hkj]

/-- Positive `[Nontrivial]` witness: `1 + X ^ 4` satisfies `IsWuStiefelWhitney` with `w 4 ≠ 0`. -/
theorem exists_isWuStiefelWhitney : Nontrivial (monomialSubmodule (ZMod 2) 4) ∧
    ∃ w : ∀ n : ℕ, monomialSubmodule (ZMod 2) n, IsWuStiefelWhitney w ∧ w 4 ≠ 0 :=
  ⟨(monomialLinearEquiv (ZMod 2) 4).symm.toEquiv.nontrivial, quatLineSWSeq, inferInstance,
    quatLineSWSeq_four_ne_zero⟩

/-- Normalized degree-`6` sequence `1 + X ^ 6` on `monomialSubmodule (ZMod 2)`. -/
noncomputable def degreeSixSWSeq (n : ℕ) : monomialSubmodule (ZMod 2) n :=
  monomialLinearEquiv (ZMod 2) n (if n = 0 ∨ n = 6 then 1 else 0)

/-- Evaluation of `degreeSixSWSeq` in degree `n`. -/
@[simp, grind =] theorem degreeSixSWSeq_apply (n : ℕ) :
    degreeSixSWSeq n = monomialLinearEquiv (ZMod 2) n (if n = 0 ∨ n = 6 then 1 else 0) := rfl

/-- `degreeSixSWSeq` (`1 + X ^ 6`) violates `IsWuStiefelWhitney` on `monomialSubmodule (ZMod 2)`. -/
theorem not_isWuStiefelWhitney_degreeSixSWSeq : ¬ IsWuStiefelWhitney degreeSixSWSeq := fun hW ↦ by
  have h6 : degreeSixSWSeq 6 = 0 :=
    @IsWuStiefelWhitney.w_six_eq_zero (fun m ↦ monomialSubmodule (ZMod 2) m) _ _ _ _ degreeSixSWSeq
      hW fun i hi1 hi5 ↦ by
        rw [degreeSixSWSeq_apply, ite_eq_right_iff.mpr fun h ↦ by omega, map_zero]
  have hc := congrArg (monomialLinearEquiv (ZMod 2) 6).symm h6
  rw [degreeSixSWSeq_apply, LinearEquiv.symm_apply_apply, map_zero,
    ite_eq_left_iff.mpr fun h ↦ (h (Or.inr rfl)).elim] at hc
  exact one_ne_zero hc

/-- Negative `[Nontrivial]` witness: `1 + X ^ 6` is normalized yet fails `IsWuStiefelWhitney`. -/
theorem exists_not_isWuStiefelWhitney : Nontrivial (monomialSubmodule (ZMod 2) 6) ∧
    ∃ w : ∀ n : ℕ, monomialSubmodule (ZMod 2) n,
      w 0 = GradedMonoid.GOne.one (A := fun m ↦ monomialSubmodule (ZMod 2) m) ∧
      ¬ IsWuStiefelWhitney w :=
  ⟨(monomialLinearEquiv (ZMod 2) 6).symm.toEquiv.nontrivial, degreeSixSWSeq,
    (gOne_eq_monomialLinearEquiv (ZMod 2)).symm, not_isWuStiefelWhitney_degreeSixSWSeq⟩
end Polynomial
