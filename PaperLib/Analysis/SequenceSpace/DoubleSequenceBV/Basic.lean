module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Finset.Range

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Abel

/-!
# Bivariate Difference Operator `Δ₁₁` and Rectangular Prefix Sums

This file develops the algebraic theory of the bivariate finite difference operator `Δ₁₁` and its
two-sided inverse, the rectangular prefix sum operator `Σ₁₁`, on double sequences `ℕ × ℕ → G`
indexed from `(0, 0)`.

Using zero-boundary extension `zeroPad x` (which shifts `x (m, n)` to `(m + 1, n + 1)` and vanishes
whenever either coordinate is `0`), the operator `delta11` is defined by
`delta11 x (m, n) = zeroPad x (m + 1, n + 1) - zeroPad x (m, n + 1) - zeroPad x (m + 1, n)
+ zeroPad x (m, n)`.
We prove that `delta11` and `rectPrefixSum` are two-sided inverses on double sequences valued in any
additive commutative group, and package `delta11` as a linear equivalence over any semiring.

## Main declarations

* `DoubleSequenceBV.zeroPad`: zero-boundary extension of a double sequence `ℕ × ℕ → G`.
* `DoubleSequenceBV.delta11`: the bivariate finite difference operator `Δ₁₁`.
* `DoubleSequenceBV.rectPrefixSum`: the rectangular prefix sum operator `Σ₁₁`.
* `DoubleSequenceBV.rectPrefixSum_delta11`, `DoubleSequenceBV.delta11_rectPrefixSum`: exact
  two-sided inversion between `delta11` and `rectPrefixSum`.
* `DoubleSequenceBV.delta11_injective`, `DoubleSequenceBV.delta11_eq_iff`: injectivity of
  `delta11`.
* `DoubleSequenceBV.delta11LinearEquiv`: `delta11` as a linear equivalence
  `(ℕ × ℕ → M) ≃ₗ[R] (ℕ × ℕ → M)` with inverse `rectPrefixSum`.

## References

* Q. M. Danish Lohani, Ashutosh Tiwari, Mohd Shoaib Khan, *Spatial Metric Space for Pattern
  Recognition Problems*, arXiv:2312.12020 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace DoubleSequenceBV

section ZeroPad

/-- Extend a double sequence `x : ℕ × ℕ → G` by zero along the boundary axes `i = 0` and `j = 0`,
placing `x (m, n)` at `(m + 1, n + 1)`. -/
def zeroPad {G : Type*} [Zero G] (x : ℕ × ℕ → G) : ℕ × ℕ → G
  | (0, _) => 0
  | (_, 0) => 0
  | (m + 1, n + 1) => x (m, n)

@[simp, grind =]
theorem zeroPad_zero_left {G : Type*} [Zero G] (x : ℕ × ℕ → G) (n : ℕ) :
    zeroPad x (0, n) = 0 := rfl

@[simp, grind =]
theorem zeroPad_zero_right {G : Type*} [Zero G] (x : ℕ × ℕ → G) (m : ℕ) :
    zeroPad x (m, 0) = 0 := by
  cases m <;> rfl

@[simp, grind =]
theorem zeroPad_succ_succ {G : Type*} [Zero G] (x : ℕ × ℕ → G) (m n : ℕ) :
    zeroPad x (m + 1, n + 1) = x (m, n) := rfl

@[simp, grind =]
theorem zeroPad_zero {G : Type*} [Zero G] :
    zeroPad (0 : ℕ × ℕ → G) = 0 := by
  ext ⟨m, n⟩
  cases m <;> cases n <;> rfl

@[simp, grind =]
theorem zeroPad_add {G : Type*} [AddZeroClass G] (x y : ℕ × ℕ → G) :
    zeroPad (x + y) = zeroPad x + zeroPad y := by
  ext ⟨m, n⟩
  cases m with
  | zero => simp
  | succ m =>
    cases n with
    | zero => simp
    | succ n => rfl

@[simp, grind =]
theorem zeroPad_neg {G : Type*} [AddGroup G] (x : ℕ × ℕ → G) :
    zeroPad (-x) = -zeroPad x := by
  ext ⟨m, n⟩
  cases m with
  | zero => simp
  | succ m =>
    cases n with
    | zero => simp
    | succ n => rfl

@[simp, grind =]
theorem zeroPad_sub {G : Type*} [AddGroup G] (x y : ℕ × ℕ → G) :
    zeroPad (x - y) = zeroPad x - zeroPad y := by
  ext ⟨m, n⟩
  cases m with
  | zero => simp
  | succ m =>
    cases n with
    | zero => simp
    | succ n => rfl

@[simp, grind =]
theorem zeroPad_smul {R M : Type*} [Zero M] [SMulZeroClass R M] (r : R) (x : ℕ × ℕ → M) :
    zeroPad (r • x) = r • zeroPad x := by
  ext ⟨m, n⟩
  cases m with
  | zero => simp
  | succ m =>
    cases n with
    | zero => simp
    | succ n => rfl

end ZeroPad

section Delta11

/-- The bivariate finite difference operator `Δ₁₁` on a double sequence `x : ℕ × ℕ → G` with
zero-boundary convention:
`delta11 x (m, n) = zeroPad x (m + 1, n + 1) - zeroPad x (m, n + 1) - zeroPad x (m + 1, n)
+ zeroPad x (m, n)`. -/
def delta11 {G : Type*} [AddCommGroup G] (x : ℕ × ℕ → G) (p : ℕ × ℕ) : G :=
  zeroPad x (p.1 + 1, p.2 + 1) - zeroPad x (p.1, p.2 + 1) -
    zeroPad x (p.1 + 1, p.2) + zeroPad x (p.1, p.2)

/-- Unfolding formula for `delta11`. -/
theorem delta11_def {G : Type*} [AddCommGroup G] (x : ℕ × ℕ → G) (p : ℕ × ℕ) :
    delta11 x p =
      zeroPad x (p.1 + 1, p.2 + 1) - zeroPad x (p.1, p.2 + 1) -
        zeroPad x (p.1 + 1, p.2) + zeroPad x (p.1, p.2) := rfl

@[simp, grind =]
theorem delta11_zero_zero {G : Type*} [AddCommGroup G] (x : ℕ × ℕ → G) :
    delta11 x (0, 0) = x (0, 0) := by
  simp [delta11_def]

@[simp, grind =]
theorem delta11_zero_succ {G : Type*} [AddCommGroup G] (x : ℕ × ℕ → G) (n : ℕ) :
    delta11 x (0, n + 1) = x (0, n + 1) - x (0, n) := by
  simp [delta11_def]

@[simp, grind =]
theorem delta11_succ_zero {G : Type*} [AddCommGroup G] (x : ℕ × ℕ → G) (m : ℕ) :
    delta11 x (m + 1, 0) = x (m + 1, 0) - x (m, 0) := by
  simp [delta11_def]

@[simp, grind =]
theorem delta11_succ_succ {G : Type*} [AddCommGroup G] (x : ℕ × ℕ → G) (m n : ℕ) :
    delta11 x (m + 1, n + 1) =
      x (m + 1, n + 1) - x (m, n + 1) - x (m + 1, n) + x (m, n) := by
  simp [delta11_def]

@[simp, grind =]
theorem delta11_zero {G : Type*} [AddCommGroup G] :
    delta11 (0 : ℕ × ℕ → G) = 0 := by
  ext ⟨m, n⟩
  simp [delta11_def]

@[simp, grind =]
theorem delta11_add {G : Type*} [AddCommGroup G] (x y : ℕ × ℕ → G) :
    delta11 (x + y) = delta11 x + delta11 y := by
  ext ⟨m, n⟩
  simp only [delta11_def, zeroPad_add, Pi.add_apply]
  abel

@[simp, grind =]
theorem delta11_neg {G : Type*} [AddCommGroup G] (x : ℕ × ℕ → G) :
    delta11 (-x) = -delta11 x := by
  ext ⟨m, n⟩
  simp only [delta11_def, zeroPad_neg, Pi.neg_apply]
  abel

@[simp, grind =]
theorem delta11_sub {G : Type*} [AddCommGroup G] (x y : ℕ × ℕ → G) :
    delta11 (x - y) = delta11 x - delta11 y := by
  ext ⟨m, n⟩
  simp only [delta11_def, zeroPad_sub, Pi.sub_apply]
  abel

@[simp, grind =]
theorem delta11_smul {R M : Type*} [AddCommGroup M] [DistribSMul R M]
    (r : R) (x : ℕ × ℕ → M) :
    delta11 (r • x) = r • delta11 x := by
  ext ⟨m, n⟩
  simp only [delta11_def, zeroPad_smul, Pi.smul_apply, smul_add, smul_sub]

end Delta11

section RectPrefixSum

/-- The rectangular prefix sum operator `Σ₁₁` on a double sequence `w : ℕ × ℕ → G`:
`rectPrefixSum w (m, n) = ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1), w (i, j)`. -/
def rectPrefixSum {G : Type*} [AddCommMonoid G] (w : ℕ × ℕ → G) (p : ℕ × ℕ) : G :=
  ∑ i ∈ Finset.range (p.1 + 1), ∑ j ∈ Finset.range (p.2 + 1), w (i, j)

/-- Unfolding formula for `rectPrefixSum`. -/
theorem rectPrefixSum_def {G : Type*} [AddCommMonoid G] (w : ℕ × ℕ → G) (p : ℕ × ℕ) :
    rectPrefixSum w p =
      ∑ i ∈ Finset.range (p.1 + 1), ∑ j ∈ Finset.range (p.2 + 1), w (i, j) := rfl

@[simp, grind =]
theorem rectPrefixSum_zero {G : Type*} [AddCommMonoid G] :
    rectPrefixSum (0 : ℕ × ℕ → G) = 0 := by
  ext ⟨m, n⟩
  simp [rectPrefixSum_def]

@[simp, grind =]
theorem rectPrefixSum_add {G : Type*} [AddCommMonoid G] (u v : ℕ × ℕ → G) :
    rectPrefixSum (u + v) = rectPrefixSum u + rectPrefixSum v := by
  ext ⟨m, n⟩
  simp [rectPrefixSum_def, Finset.sum_add_distrib]

@[simp, grind =]
theorem rectPrefixSum_neg {G : Type*} [AddCommGroup G] (w : ℕ × ℕ → G) :
    rectPrefixSum (-w) = -rectPrefixSum w := by
  ext ⟨m, n⟩
  simp [rectPrefixSum_def]

@[simp, grind =]
theorem rectPrefixSum_sub {G : Type*} [AddCommGroup G] (u v : ℕ × ℕ → G) :
    rectPrefixSum (u - v) = rectPrefixSum u - rectPrefixSum v := by
  ext ⟨m, n⟩
  simp [rectPrefixSum_def, Finset.sum_sub_distrib]

@[simp, grind =]
theorem rectPrefixSum_smul {R M : Type*} [AddCommMonoid M] [DistribSMul R M]
    (r : R) (w : ℕ × ℕ → M) :
    rectPrefixSum (r • w) = r • rectPrefixSum w := by
  ext ⟨m, n⟩
  simp [rectPrefixSum_def, Finset.smul_sum]

end RectPrefixSum

section Inversion

private lemma sum_range_sub_succ {G : Type*} [AddCommGroup G] (f : ℕ → G) (k : ℕ) :
    ∑ j ∈ Finset.range k, (f (j + 1) - f j) = f k - f 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    abel

private lemma zeroPad_rectPrefixSum {G : Type*} [AddCommMonoid G] (w : ℕ × ℕ → G) (m n : ℕ) :
    zeroPad (rectPrefixSum w) (m, n) =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, w (i, j) := by
  cases m with
  | zero => simp
  | succ m =>
    cases n with
    | zero => simp
    | succ n => rfl

/-- Rectangular prefix summation is a left inverse to `delta11`. -/
@[simp, grind =]
theorem rectPrefixSum_delta11 {G : Type*} [AddCommGroup G] (x : ℕ × ℕ → G) :
    rectPrefixSum (delta11 x) = x := by
  ext ⟨m, n⟩
  rw [rectPrefixSum_def]
  have hinner : ∀ i : ℕ,
      ∑ j ∈ Finset.range (n + 1), delta11 x (i, j) =
        zeroPad x (i + 1, n + 1) - zeroPad x (i, n + 1) := by
    intro i
    have hterm : ∀ j : ℕ,
        delta11 x (i, j) =
          (zeroPad x (i + 1, j + 1) - zeroPad x (i, j + 1)) -
            (zeroPad x (i + 1, j) - zeroPad x (i, j)) := by
      intro j
      rw [delta11_def]
      abel
    simp_rw [hterm]
    rw [sum_range_sub_succ (fun j ↦ zeroPad x (i + 1, j) - zeroPad x (i, j)) (n + 1)]
    simp
  simp_rw [hinner]
  rw [sum_range_sub_succ (fun i ↦ zeroPad x (i, n + 1)) (m + 1)]
  simp

/-- The bivariate difference operator `delta11` is a left inverse to `rectPrefixSum`. -/
@[simp, grind =]
theorem delta11_rectPrefixSum {G : Type*} [AddCommGroup G] (w : ℕ × ℕ → G) :
    delta11 (rectPrefixSum w) = w := by
  ext ⟨m, n⟩
  rw [delta11_def, zeroPad_rectPrefixSum, zeroPad_rectPrefixSum,
    zeroPad_rectPrefixSum, zeroPad_rectPrefixSum]
  simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
  abel

/-- The bivariate difference operator `delta11` is injective. -/
theorem delta11_injective {G : Type*} [AddCommGroup G] :
    Function.Injective (delta11 (G := G)) :=
  Function.LeftInverse.injective rectPrefixSum_delta11

/-- Two double sequences have the same `delta11` image if and only if they are equal. -/
@[simp, grind =]
theorem delta11_eq_iff {G : Type*} [AddCommGroup G] {x y : ℕ × ℕ → G} :
    delta11 x = delta11 y ↔ x = y :=
  delta11_injective.eq_iff

/-- The bivariate difference operator `delta11` packaged as an `R`-linear equivalence
`(ℕ × ℕ → M) ≃ₗ[R] (ℕ × ℕ → M)` with inverse `rectPrefixSum`. -/
def delta11LinearEquiv (R : Type*) {M : Type*} [Semiring R] [AddCommGroup M] [Module R M] :
    (ℕ × ℕ → M) ≃ₗ[R] (ℕ × ℕ → M) where
  toFun := delta11
  map_add' := delta11_add
  map_smul' := delta11_smul
  invFun := rectPrefixSum
  left_inv := rectPrefixSum_delta11
  right_inv := delta11_rectPrefixSum

@[simp, grind =]
theorem delta11LinearEquiv_apply {R M : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] (x : ℕ × ℕ → M) :
    delta11LinearEquiv R x = delta11 x := rfl

@[simp, grind =]
theorem delta11LinearEquiv_symm_apply {R M : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] (w : ℕ × ℕ → M) :
    (delta11LinearEquiv R).symm w = rectPrefixSum w := rfl

end Inversion

end DoubleSequenceBV
