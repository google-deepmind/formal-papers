module

public import PaperLib.LinearAlgebra.Matrix.Kronecker

/-!
# Nilpotent Sylvester Equations, Generalized Sylvester Operators, and Block-Triangular Nilpotency

This module develops the pure-algebraic solvability theory of standard and generalized Sylvester
equations driven by nilpotent matrices over arbitrary (possibly non-commutative) rings and
commutative rings, together with nilpotency of block upper-triangular matrices:

1. **Nilpotent Sylvester unique solvability over arbitrary rings**: explicit finite Neumann-series
   telescoping identities and unique solvability of `A * X - X * B = C` over any `[Ring R]` when
   `IsNilpotent A` and `IsUnit B`
   (via `-∑ k ∈ Finset.range N, A ^ k * C * Ring.inverse B ^ (k + 1)`) or symmetrically when
   `IsUnit A` and `IsNilpotent B`
   (via `∑ k ∈ Finset.range N, Ring.inverse A ^ (k + 1) * C * B ^ k`), together with `[CommRing R]`
   bijectivity specializations for `Matrix.sylvesterMap`.
2. **Generalized nilpotent Sylvester equation `V * X - U * X * B = C` for arbitrary `B`**: left
   reduction by `Ring.inverse V` to the Stein-type equation `X - W * X * B = D` with
   `W = Ring.inverse V * U`, finite Neumann-series telescoping and unique solvability for arbitrary
   (possibly singular and non-nilpotent) `B` whenever `IsUnit V` and
   `IsNilpotent (Ring.inverse V * U)`, and the bundled `R`-linear operator
   `Matrix.genSylvesterLinearMap` over `[CommRing R]`.
3. **Block upper-triangular nilpotency**: preservation of `IsNilpotent` under
   `Matrix.fromBlocks A C 0 B` whenever `IsNilpotent A` and `IsNilpotent B`.
4. **Concrete `Fin 2` witnesses over `ℚ`**: positive unique-solvability witness with nonzero
   nilpotent `U`, unit `V = 1`, and nonzero singular non-nilpotent `B`, alongside hypothesis
   sharpness counterexamples when `V⁻¹ * U` is not nilpotent or `B` is not a unit.

## Main declarations

* `Matrix.sylvester_sub_neg_sum_range`, `Matrix.neg_sum_range_sylvester_sub`,
  `Matrix.sylvester_sub_eq_iff_of_pow_eq_zero_left`, `Matrix.sylvester_sub_sum_range`,
  `Matrix.sum_range_sylvester_sub`, `Matrix.sylvester_sub_eq_iff_of_pow_eq_zero_right`,
  `Matrix.existsUnique_sylvester_sub_of_isNilpotent_left`,
  `Matrix.existsUnique_sylvester_sub_of_isNilpotent_right`,
  `Matrix.bijective_sylvesterMap_of_isNilpotent_left`,
  `Matrix.bijective_sylvesterMap_of_isNilpotent_right`: telescoping identities, closed-form
  uniqueness equivalences, and unique solvability for left- and right-nilpotent Sylvester equations.
* `Matrix.sub_mul_mul_sum_range`, `Matrix.sum_range_sub_mul_mul`,
  `Matrix.sub_mul_mul_eq_iff_of_pow_eq_zero`, `Matrix.genSylvester_eq_iff_of_isUnit`,
  `Matrix.genSylvester_eq_iff_of_isUnit_of_pow_eq_zero`,
  `Matrix.existsUnique_genSylvester_of_isUnit_isNilpotent`, `Matrix.genSylvesterLinearMap`,
  `Matrix.genSylvesterLinearMap_def`, `Matrix.genSylvesterLinearMap_apply`,
  `Matrix.genSylvesterLinearMap_zero`, `Matrix.genSylvesterLinearMap_one_eq_sylvesterMap`,
  `Matrix.ring_inverse_eq_inv_of_isUnit`,
  `Matrix.bijective_genSylvesterLinearMap_of_isUnit_isNilpotent`: generalized nilpotent Sylvester
  solvability and linear operator API.
* `Matrix.exists_fromBlocks_upper_pow`, `Matrix.isNilpotent_fromBlocks`,
  `Matrix.isNilpotent_fromBlocks_zero_left`, `Matrix.isNilpotent_fromBlocks_zero_right`: block
  upper-triangular nilpotency.
* `Matrix.isNilpotent_upper_fin_two_rat`, `Matrix.not_isUnit_proj_fin_two_rat`,
  `Matrix.not_isNilpotent_proj_fin_two_rat`, `Matrix.bijective_genSylvesterLinearMap_fin_two_rat`,
  `Matrix.not_isNilpotent_one_fin_two_rat`,
  `Matrix.not_bijective_genSylvesterLinearMap_one_fin_two_rat`,
  `Matrix.not_bijective_sylvesterMap_zero_fin_two_rat`,
  `Matrix.exists_nilpotent_sylvester_fin_two_witnesses`: positive and sharpness witnesses on
  `Fin 2` over `ℚ`.

## References

* Hongguo Xu, *Invariant subspace perturbation of a matrix with Jordan blocks*, arXiv:2311.12219
  (2023) (source licensed under CC0 1.0).
-/

public section

namespace Matrix

/-! ### 1. Nilpotent Sylvester unique solvability over arbitrary rings -/

section NilpotentSylvesterRing

variable {m n R : Type*} [Ring R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Left-nilpotent Sylvester telescoping identity over any ring `R`: when `IsUnit B`, evaluating
`X ↦ A * X - X * B` on `-∑ k ∈ Finset.range N, A ^ k * C * Ring.inverse B ^ (k + 1)` yields
`C - A ^ N * C * Ring.inverse B ^ N`. -/
theorem sylvester_sub_neg_sum_range (A : Matrix m m R) {B : Matrix n n R} (hB : IsUnit B)
    (C : Matrix m n R) (N : ℕ) :
    A * (-∑ k ∈ Finset.range N, A ^ k * C * Ring.inverse B ^ (k + 1)) -
      (-∑ k ∈ Finset.range N, A ^ k * C * Ring.inverse B ^ (k + 1)) * B =
      C - A ^ N * C * Ring.inverse B ^ N := by
  rw [Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add, neg_add_eq_sub, Matrix.sum_mul,
    Matrix.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ k : ℕ,
      A ^ k * C * Ring.inverse B ^ (k + 1) * B - A * (A ^ k * C * Ring.inverse B ^ (k + 1)) =
        A ^ k * C * Ring.inverse B ^ k - A ^ (k + 1) * C * Ring.inverse B ^ (k + 1) := fun k ↦ by
    have hR : A ^ k * C * Ring.inverse B ^ (k + 1) * B = A ^ k * C * Ring.inverse B ^ k := by
      rw [pow_succ (Ring.inverse B) k, Matrix.mul_assoc (A ^ k * C),
        Matrix.mul_assoc (Ring.inverse B ^ k), Ring.inverse_mul_cancel B hB, Matrix.mul_one]
    have hL : A * (A ^ k * C * Ring.inverse B ^ (k + 1)) =
        A ^ (k + 1) * C * Ring.inverse B ^ (k + 1) := by
      rw [← Matrix.mul_assoc A (A ^ k * C), ← Matrix.mul_assoc A (A ^ k), ← pow_succ' A k]
    rw [hR, hL]
  simp_rw [hterm]
  rw [Finset.sum_range_sub' (fun k ↦ A ^ k * C * Ring.inverse B ^ k) N, pow_zero, pow_zero,
    Matrix.one_mul, Matrix.mul_one]

/-- Left-nilpotent Sylvester uniqueness telescoping identity over any ring `R`: when `IsUnit B`,
`-∑ k ∈ Finset.range N, A ^ k * (A * X - X * B) * Ring.inverse B ^ (k + 1)` equals
`X - A ^ N * X * Ring.inverse B ^ N`. -/
theorem neg_sum_range_sylvester_sub (A : Matrix m m R) {B : Matrix n n R} (hB : IsUnit B)
    (X : Matrix m n R) (N : ℕ) :
    -∑ k ∈ Finset.range N, A ^ k * (A * X - X * B) * Ring.inverse B ^ (k + 1) =
      X - A ^ N * X * Ring.inverse B ^ N := by
  rw [← Finset.sum_neg_distrib]
  have hterm : ∀ k : ℕ,
      -(A ^ k * (A * X - X * B) * Ring.inverse B ^ (k + 1)) =
        A ^ k * X * Ring.inverse B ^ k - A ^ (k + 1) * X * Ring.inverse B ^ (k + 1) := fun k ↦ by
    have h1 : A ^ k * (X * B) * Ring.inverse B ^ (k + 1) = A ^ k * X * Ring.inverse B ^ k := by
      rw [pow_succ' (Ring.inverse B) k, ← Matrix.mul_assoc (A ^ k) X B,
        Matrix.mul_assoc (A ^ k * X) B, ← Matrix.mul_assoc B (Ring.inverse B),
        Ring.mul_inverse_cancel B hB, Matrix.one_mul]
    have h2 : A ^ k * (A * X) * Ring.inverse B ^ (k + 1) =
        A ^ (k + 1) * X * Ring.inverse B ^ (k + 1) := by
      rw [← Matrix.mul_assoc (A ^ k) A X, ← pow_succ A k]
    rw [Matrix.mul_sub, Matrix.sub_mul, neg_sub, h1, h2]
  simp_rw [hterm]
  rw [Finset.sum_range_sub' (fun k ↦ A ^ k * X * Ring.inverse B ^ k) N, pow_zero, pow_zero,
    Matrix.one_mul, Matrix.mul_one]

/-- Over any ring `R`, if `A ^ N = 0` and `IsUnit B`, then `A * X - X * B = C` holds if and only
if `X = -∑ k ∈ Finset.range N, A ^ k * C * Ring.inverse B ^ (k + 1)`. -/
theorem sylvester_sub_eq_iff_of_pow_eq_zero_left {A : Matrix m m R} {B : Matrix n n R} {N : ℕ}
    (hA : A ^ N = 0) (hB : IsUnit B) {X C : Matrix m n R} :
    A * X - X * B = C ↔ X = -∑ k ∈ Finset.range N, A ^ k * C * Ring.inverse B ^ (k + 1) := by
  constructor
  · intro h
    have htel := neg_sum_range_sylvester_sub A hB X N
    rw [h, hA, Matrix.zero_mul, Matrix.zero_mul, sub_zero] at htel
    exact htel.symm
  · rintro rfl
    rw [sylvester_sub_neg_sum_range A hB C N, hA, Matrix.zero_mul, Matrix.zero_mul, sub_zero]

/-- **Left-nilpotent Sylvester unique solvability**: over any ring `R`, if `IsNilpotent A` and
`IsUnit B`, then for every `C : Matrix m n R` there exists a unique `X : Matrix m n R` satisfying
`A * X - X * B = C`. -/
theorem existsUnique_sylvester_sub_of_isNilpotent_left {A : Matrix m m R} {B : Matrix n n R}
    (hA : IsNilpotent A) (hB : IsUnit B) (C : Matrix m n R) :
    ∃! X : Matrix m n R, A * X - X * B = C := by
  obtain ⟨N, hN⟩ := hA
  exact ⟨-∑ k ∈ Finset.range N, A ^ k * C * Ring.inverse B ^ (k + 1),
    (sylvester_sub_eq_iff_of_pow_eq_zero_left hN hB).mpr rfl,
    fun _ hX ↦ (sylvester_sub_eq_iff_of_pow_eq_zero_left hN hB).mp hX⟩

/-- Right-nilpotent Sylvester telescoping identity over any ring `R`: when `IsUnit A`, evaluating
`X ↦ A * X - X * B` on `∑ k ∈ Finset.range N, Ring.inverse A ^ (k + 1) * C * B ^ k` yields
`C - Ring.inverse A ^ N * C * B ^ N`. -/
theorem sylvester_sub_sum_range {A : Matrix m m R} (hA : IsUnit A) (B : Matrix n n R)
    (C : Matrix m n R) (N : ℕ) :
    A * (∑ k ∈ Finset.range N, Ring.inverse A ^ (k + 1) * C * B ^ k) -
      (∑ k ∈ Finset.range N, Ring.inverse A ^ (k + 1) * C * B ^ k) * B =
      C - Ring.inverse A ^ N * C * B ^ N := by
  rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib]
  have hterm : ∀ k : ℕ,
      A * (Ring.inverse A ^ (k + 1) * C * B ^ k) -
        Ring.inverse A ^ (k + 1) * C * B ^ k * B =
        Ring.inverse A ^ k * C * B ^ k - Ring.inverse A ^ (k + 1) * C * B ^ (k + 1) := fun k ↦ by
    have hL : A * (Ring.inverse A ^ (k + 1) * C * B ^ k) = Ring.inverse A ^ k * C * B ^ k := by
      rw [pow_succ' (Ring.inverse A) k, ← Matrix.mul_assoc A, ← Matrix.mul_assoc A,
        ← Matrix.mul_assoc A (Ring.inverse A), Ring.mul_inverse_cancel A hA, Matrix.one_mul]
    have hR : Ring.inverse A ^ (k + 1) * C * B ^ k * B =
        Ring.inverse A ^ (k + 1) * C * B ^ (k + 1) := by
      rw [Matrix.mul_assoc (Ring.inverse A ^ (k + 1) * C), ← pow_succ B k]
    rw [hL, hR]
  simp_rw [hterm]
  rw [Finset.sum_range_sub' (fun k ↦ Ring.inverse A ^ k * C * B ^ k) N, pow_zero, pow_zero,
    Matrix.one_mul, Matrix.mul_one]

/-- Right-nilpotent Sylvester uniqueness telescoping identity over any ring `R`: when `IsUnit A`,
`∑ k ∈ Finset.range N, Ring.inverse A ^ (k + 1) * (A * X - X * B) * B ^ k` equals
`X - Ring.inverse A ^ N * X * B ^ N`. -/
theorem sum_range_sylvester_sub {A : Matrix m m R} (hA : IsUnit A) (B : Matrix n n R)
    (X : Matrix m n R) (N : ℕ) :
    ∑ k ∈ Finset.range N, Ring.inverse A ^ (k + 1) * (A * X - X * B) * B ^ k =
      X - Ring.inverse A ^ N * X * B ^ N := by
  have hterm : ∀ k : ℕ,
      Ring.inverse A ^ (k + 1) * (A * X - X * B) * B ^ k =
        Ring.inverse A ^ k * X * B ^ k - Ring.inverse A ^ (k + 1) * X * B ^ (k + 1) := fun k ↦ by
    have h1 : Ring.inverse A ^ (k + 1) * (A * X) * B ^ k = Ring.inverse A ^ k * X * B ^ k := by
      rw [pow_succ (Ring.inverse A) k, ← Matrix.mul_assoc (Ring.inverse A ^ k * Ring.inverse A),
        Matrix.mul_assoc (Ring.inverse A ^ k) (Ring.inverse A) A, Ring.inverse_mul_cancel A hA,
        Matrix.mul_one]
    have h2 : Ring.inverse A ^ (k + 1) * (X * B) * B ^ k =
        Ring.inverse A ^ (k + 1) * X * B ^ (k + 1) := by
      rw [← Matrix.mul_assoc (Ring.inverse A ^ (k + 1)) X B,
        Matrix.mul_assoc (Ring.inverse A ^ (k + 1) * X) B (B ^ k), ← pow_succ' B k]
    rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2]
  simp_rw [hterm]
  rw [Finset.sum_range_sub' (fun k ↦ Ring.inverse A ^ k * X * B ^ k) N, pow_zero, pow_zero,
    Matrix.one_mul, Matrix.mul_one]

/-- Over any ring `R`, if `IsUnit A` and `B ^ N = 0`, then `A * X - X * B = C` holds if and only
if `X = ∑ k ∈ Finset.range N, Ring.inverse A ^ (k + 1) * C * B ^ k`. -/
theorem sylvester_sub_eq_iff_of_pow_eq_zero_right {A : Matrix m m R} {B : Matrix n n R} {N : ℕ}
    (hA : IsUnit A) (hB : B ^ N = 0) {X C : Matrix m n R} :
    A * X - X * B = C ↔ X = ∑ k ∈ Finset.range N, Ring.inverse A ^ (k + 1) * C * B ^ k := by
  constructor
  · intro h
    have htel := sum_range_sylvester_sub hA B X N
    rw [h, hB, Matrix.mul_zero, sub_zero] at htel
    exact htel.symm
  · rintro rfl
    rw [sylvester_sub_sum_range hA B C N, hB, Matrix.mul_zero, sub_zero]

/-- **Right-nilpotent Sylvester unique solvability**: over any ring `R`, if `IsUnit A` and
`IsNilpotent B`, then for every `C : Matrix m n R` there exists a unique `X : Matrix m n R`
satisfying `A * X - X * B = C`. -/
theorem existsUnique_sylvester_sub_of_isNilpotent_right {A : Matrix m m R} {B : Matrix n n R}
    (hA : IsUnit A) (hB : IsNilpotent B) (C : Matrix m n R) :
    ∃! X : Matrix m n R, A * X - X * B = C := by
  obtain ⟨N, hN⟩ := hB
  exact ⟨∑ k ∈ Finset.range N, Ring.inverse A ^ (k + 1) * C * B ^ k,
    (sylvester_sub_eq_iff_of_pow_eq_zero_right hA hN).mpr rfl,
    fun _ hX ↦ (sylvester_sub_eq_iff_of_pow_eq_zero_right hA hN).mp hX⟩

end NilpotentSylvesterRing

section NilpotentSylvesterCommRing

variable {m n R : Type*} [CommRing R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Over any commutative ring `R`, `Matrix.sylvesterMap A B` is bijective whenever `IsNilpotent A`
and `IsUnit B`. -/
theorem bijective_sylvesterMap_of_isNilpotent_left {A : Matrix m m R} {B : Matrix n n R}
    (hA : IsNilpotent A) (hB : IsUnit B) : Function.Bijective (sylvesterMap A B) := by
  rw [Function.bijective_iff_existsUnique]; intro C
  simpa only [sylvesterMap_apply] using existsUnique_sylvester_sub_of_isNilpotent_left hA hB C

/-- Over any commutative ring `R`, `Matrix.sylvesterMap A B` is bijective whenever `IsUnit A` and
`IsNilpotent B`. -/
theorem bijective_sylvesterMap_of_isNilpotent_right {A : Matrix m m R} {B : Matrix n n R}
    (hA : IsUnit A) (hB : IsNilpotent B) : Function.Bijective (sylvesterMap A B) := by
  rw [Function.bijective_iff_existsUnique]; intro C
  simpa only [sylvesterMap_apply] using existsUnique_sylvester_sub_of_isNilpotent_right hA hB C

end NilpotentSylvesterCommRing

/-! ### 2. Generalized nilpotent Sylvester equation `V * X - U * X * B = C` -/

section GenSylvesterTelescoping

variable {m n R : Type*} [Ring R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Finite Neumann-series left telescoping identity for `X ↦ X - W * X * B` over any ring `R` and
arbitrary `B : Matrix n n R`. -/
theorem sub_mul_mul_sum_range (W : Matrix m m R) (B : Matrix n n R) (D : Matrix m n R) (N : ℕ) :
    (∑ k ∈ Finset.range N, W ^ k * D * B ^ k) -
      W * (∑ k ∈ Finset.range N, W ^ k * D * B ^ k) * B =
      D - W ^ N * D * B ^ N := by
  rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib]
  have hterm : ∀ k : ℕ,
      W ^ k * D * B ^ k - W * (W ^ k * D * B ^ k) * B =
        W ^ k * D * B ^ k - W ^ (k + 1) * D * B ^ (k + 1) := fun k ↦ by
    rw [← Matrix.mul_assoc W (W ^ k * D), ← Matrix.mul_assoc W (W ^ k), ← pow_succ' W k,
      Matrix.mul_assoc (W ^ (k + 1) * D) (B ^ k) B, ← pow_succ B k]
  simp_rw [hterm]
  rw [Finset.sum_range_sub' (fun k ↦ W ^ k * D * B ^ k) N, pow_zero, pow_zero,
    Matrix.one_mul, Matrix.mul_one]

/-- Finite Neumann-series right telescoping identity for `X ↦ X - W * X * B` over any ring `R` and
arbitrary `B : Matrix n n R`. -/
theorem sum_range_sub_mul_mul (W : Matrix m m R) (B : Matrix n n R) (X : Matrix m n R) (N : ℕ) :
    ∑ k ∈ Finset.range N, W ^ k * (X - W * X * B) * B ^ k =
      X - W ^ N * X * B ^ N := by
  have hterm : ∀ k : ℕ,
      W ^ k * (X - W * X * B) * B ^ k =
        W ^ k * X * B ^ k - W ^ (k + 1) * X * B ^ (k + 1) := fun k ↦ by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc (W ^ k) (W * X) B,
      ← Matrix.mul_assoc (W ^ k) W X, ← pow_succ W k,
      Matrix.mul_assoc (W ^ (k + 1) * X) B (B ^ k), ← pow_succ' B k]
  simp_rw [hterm]
  rw [Finset.sum_range_sub' (fun k ↦ W ^ k * X * B ^ k) N, pow_zero, pow_zero,
    Matrix.one_mul, Matrix.mul_one]

/-- Over any ring `R`, if `W ^ N = 0`, then for arbitrary `B : Matrix n n R` the equation
`X - W * X * B = D` holds if and only if `X = ∑ k ∈ Finset.range N, W ^ k * D * B ^ k`. -/
theorem sub_mul_mul_eq_iff_of_pow_eq_zero {W : Matrix m m R} {N : ℕ} (hW : W ^ N = 0)
    (B : Matrix n n R) {X D : Matrix m n R} :
    X - W * X * B = D ↔ X = ∑ k ∈ Finset.range N, W ^ k * D * B ^ k := by
  constructor
  · intro h
    have htel := sum_range_sub_mul_mul W B X N
    rw [h, hW, Matrix.zero_mul, Matrix.zero_mul, sub_zero] at htel
    exact htel.symm
  · rintro rfl
    rw [sub_mul_mul_sum_range W B D N, hW, Matrix.zero_mul, Matrix.zero_mul, sub_zero]

end GenSylvesterTelescoping

section GenSylvesterReduction

variable {m n R : Type*} [Ring R] [Fintype m] [Fintype n] [DecidableEq m]

/-- Left multiplication by `Ring.inverse V` reduces `V * X - U * X * B = C` equivalently to
`X - (Ring.inverse V * U) * X * B = Ring.inverse V * C` whenever `IsUnit V`. -/
theorem genSylvester_eq_iff_of_isUnit {U V : Matrix m m R} {B : Matrix n n R} (hV : IsUnit V)
    {X C : Matrix m n R} :
    V * X - U * X * B = C ↔
      X - (Ring.inverse V * U) * X * B = Ring.inverse V * C := by
  constructor
  · intro h
    calc
      X - (Ring.inverse V * U) * X * B
        = (Ring.inverse V * V) * X - Ring.inverse V * (U * X * B) := by
            rw [Ring.inverse_mul_cancel V hV, Matrix.one_mul, Matrix.mul_assoc (Ring.inverse V) U X,
              Matrix.mul_assoc (Ring.inverse V) (U * X) B]
      _ = Ring.inverse V * (V * X - U * X * B) := by
            rw [Matrix.mul_sub, Matrix.mul_assoc (Ring.inverse V) V X]
      _ = Ring.inverse V * C := by rw [h]
  · intro h
    calc
      V * X - U * X * B
        = V * (X - (Ring.inverse V * U) * X * B) := by
            rw [Matrix.mul_sub, ← Matrix.mul_assoc V ((Ring.inverse V * U) * X) B,
              ← Matrix.mul_assoc V (Ring.inverse V * U) X, ← Matrix.mul_assoc V (Ring.inverse V) U,
              Ring.mul_inverse_cancel V hV, Matrix.one_mul]
      _ = V * (Ring.inverse V * C) := by rw [h]
      _ = C := by rw [← Matrix.mul_assoc V (Ring.inverse V) C, Ring.mul_inverse_cancel V hV,
          Matrix.one_mul]

/-- Closed-form solution equivalence for `V * X - U * X * B = C` over any ring `R` when `IsUnit V`
and `(Ring.inverse V * U) ^ N = 0`, valid for arbitrary `B : Matrix n n R`. -/
theorem genSylvester_eq_iff_of_isUnit_of_pow_eq_zero [DecidableEq n]
    {U V : Matrix m m R} {B : Matrix n n R} {N : ℕ} (hV : IsUnit V)
    (hNil : (Ring.inverse V * U) ^ N = 0) {X C : Matrix m n R} :
    V * X - U * X * B = C ↔
      X = ∑ k ∈ Finset.range N, (Ring.inverse V * U) ^ k * (Ring.inverse V * C) * B ^ k :=
  (genSylvester_eq_iff_of_isUnit hV).trans (sub_mul_mul_eq_iff_of_pow_eq_zero hNil B)

/-- **Generalized nilpotent Sylvester unique solvability**: over any ring `R`, if `IsUnit V` and
`IsNilpotent (Ring.inverse V * U)`, then for arbitrary `B : Matrix n n R` and every
`C : Matrix m n R` there exists a unique `X : Matrix m n R` satisfying `V * X - U * X * B = C`. -/
theorem existsUnique_genSylvester_of_isUnit_isNilpotent {U V : Matrix m m R} {B : Matrix n n R}
    (hV : IsUnit V) (hNil : IsNilpotent (Ring.inverse V * U)) (C : Matrix m n R) :
    ∃! X : Matrix m n R, V * X - U * X * B = C := by
  classical
  obtain ⟨N, hN⟩ := hNil
  exact ⟨∑ k ∈ Finset.range N, (Ring.inverse V * U) ^ k * (Ring.inverse V * C) * B ^ k,
    (genSylvester_eq_iff_of_isUnit_of_pow_eq_zero hV hN).mpr rfl,
    fun _ hX ↦ (genSylvester_eq_iff_of_isUnit_of_pow_eq_zero hV hN).mp hX⟩

end GenSylvesterReduction

section GenSylvesterLinearMap

variable {m n R : Type*} [CommRing R] [Fintype m] [Fintype n]

/-- The generalized Sylvester linear operator `X ↦ V * X - U * X * B` on `Matrix m n R` over a
commutative ring `R`. -/
def genSylvesterLinearMap (V U : Matrix m m R) (B : Matrix n n R) :
    Matrix m n R →ₗ[R] Matrix m n R :=
  mulLeftLinearMap n R V - mulRightLinearMap m R B ∘ₗ mulLeftLinearMap n R U

/-- Definitional expansion of `Matrix.genSylvesterLinearMap`. -/
theorem genSylvesterLinearMap_def (V U : Matrix m m R) (B : Matrix n n R) :
    genSylvesterLinearMap V U B =
      mulLeftLinearMap n R V - mulRightLinearMap m R B ∘ₗ mulLeftLinearMap n R U := by
  rfl

/-- Applying `Matrix.genSylvesterLinearMap V U B` to `X` returns `V * X - U * X * B`. -/
@[simp, grind =]
theorem genSylvesterLinearMap_apply (V U : Matrix m m R) (B : Matrix n n R) (X : Matrix m n R) :
    genSylvesterLinearMap V U B X = V * X - U * X * B := by
  simp only [genSylvesterLinearMap_def, LinearMap.sub_apply, LinearMap.comp_apply,
    mulLeftLinearMap_apply, mulRightLinearMap_apply]

/-- When `V = 0` and `U = 0`, `Matrix.genSylvesterLinearMap 0 0 B` is the zero linear map. -/
@[simp, grind =]
theorem genSylvesterLinearMap_zero (B : Matrix n n R) :
    genSylvesterLinearMap (0 : Matrix m m R) 0 B = 0 := by
  ext X i j
  simp

/-- Specializing `U = 1` recovers the standard Sylvester operator `Matrix.sylvesterMap V B`. -/
theorem genSylvesterLinearMap_one_eq_sylvesterMap [DecidableEq m]
    (V : Matrix m m R) (B : Matrix n n R) :
    genSylvesterLinearMap V 1 B = sylvesterMap V B := by
  ext X i j
  simp

end GenSylvesterLinearMap

section GenSylvesterBijective

variable {m n R : Type*} [CommRing R] [Fintype m] [Fintype n] [DecidableEq m]

/-- Over a commutative ring `R`, `Ring.inverse V` coincides with the nonsingular matrix inverse
`V⁻¹` whenever `IsUnit V`. -/
theorem ring_inverse_eq_inv_of_isUnit {V : Matrix m m R} (hV : IsUnit V) :
    Ring.inverse V = V⁻¹ := by
  have hdet : IsUnit V.det := (isUnit_iff_isUnit_det V).mp hV
  calc
    Ring.inverse V = Ring.inverse V * (V * V⁻¹) := by rw [mul_nonsing_inv V hdet, Matrix.mul_one]
    _ = (Ring.inverse V * V) * V⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = V⁻¹ := by rw [Ring.inverse_mul_cancel V hV, Matrix.one_mul]

/-- Over any commutative ring `R`, if `IsUnit V` and `IsNilpotent (V⁻¹ * U)`, then
`Matrix.genSylvesterLinearMap V U B` is bijective for every `B : Matrix n n R`. -/
theorem bijective_genSylvesterLinearMap_of_isUnit_isNilpotent {V U : Matrix m m R}
    {B : Matrix n n R} (hV : IsUnit V) (hNil : IsNilpotent (V⁻¹ * U)) :
    Function.Bijective (genSylvesterLinearMap V U B) := by
  rw [Function.bijective_iff_existsUnique]
  intro C
  have hNil' : IsNilpotent (Ring.inverse V * U) := by
    rwa [ring_inverse_eq_inv_of_isUnit hV]
  simpa only [genSylvesterLinearMap_apply] using
    existsUnique_genSylvester_of_isUnit_isNilpotent (B := B) hV hNil' C

end GenSylvesterBijective

/-! ### 3. Block upper-triangular nilpotency -/

section BlockNilpotent

variable {m n R : Type*} [Semiring R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Every `k`-th power of an upper block-triangular matrix `Matrix.fromBlocks A C 0 B` is upper
block-triangular with diagonal blocks `A ^ k` and `B ^ k`. -/
theorem exists_fromBlocks_upper_pow (A : Matrix m m R) (C : Matrix m n R) (B : Matrix n n R)
    (k : ℕ) :
    ∃ Cₖ : Matrix m n R, (fromBlocks A C 0 B) ^ k = fromBlocks (A ^ k) Cₖ 0 (B ^ k) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨Cₖ, hk⟩ := ih
    refine ⟨A ^ k * C + Cₖ * B, ?_⟩
    rw [pow_succ, hk, fromBlocks_multiply]
    simp [pow_succ]

/-- **Block upper-triangular nilpotency**: if `IsNilpotent A` and `IsNilpotent B`, then the block
upper-triangular matrix `Matrix.fromBlocks A C 0 B` is nilpotent for every off-diagonal block
`C : Matrix m n R`. -/
theorem isNilpotent_fromBlocks {A : Matrix m m R} {B : Matrix n n R} {C : Matrix m n R}
    (hA : IsNilpotent A) (hB : IsNilpotent B) :
    IsNilpotent (fromBlocks A C 0 B) := by
  obtain ⟨p, hp⟩ := hA
  obtain ⟨q, hq⟩ := hB
  obtain ⟨Cp, hMp⟩ := exists_fromBlocks_upper_pow A C B p
  obtain ⟨Cq, hMq⟩ := exists_fromBlocks_upper_pow A C B q
  refine ⟨p + q, ?_⟩
  rw [pow_add, hMp, hMq, hp, hq, fromBlocks_multiply]
  simp

/-- If `IsNilpotent B`, then `Matrix.fromBlocks 0 C 0 B` is nilpotent for every `C : Matrix m n R`.
-/
theorem isNilpotent_fromBlocks_zero_left {B : Matrix n n R} {C : Matrix m n R}
    (hB : IsNilpotent B) :
    IsNilpotent (fromBlocks (0 : Matrix m m R) C 0 B) :=
  isNilpotent_fromBlocks IsNilpotent.zero hB

/-- If `IsNilpotent A`, then `Matrix.fromBlocks A C 0 0` is nilpotent for every `C : Matrix m n R`.
-/
theorem isNilpotent_fromBlocks_zero_right {A : Matrix m m R} {C : Matrix m n R}
    (hA : IsNilpotent A) :
    IsNilpotent (fromBlocks A C 0 (0 : Matrix n n R)) :=
  isNilpotent_fromBlocks hA IsNilpotent.zero

end BlockNilpotent

/-! ### 4. Concrete `Fin 2` positive and sharpness witnesses over `ℚ` -/

section Witnesses

/-- On `Fin 2` over `ℚ`, the strictly upper-triangular elementary matrix `e₀₁` defined via
`Matrix.of` is nilpotent of index `2`. -/
theorem isNilpotent_upper_fin_two_rat :
    IsNilpotent (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℚ) else 0) := by
  refine ⟨2, ?_⟩; ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply]

/-- On `Fin 2` over `ℚ`, the rank-one coordinate projection matrix `e₀₀` is not a unit. -/
theorem not_isUnit_proj_fin_two_rat :
    ¬ IsUnit (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℚ) else 0) := by
  intro hB
  let B : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℚ) else 0
  have h11 := congr_fun₂ (Ring.mul_inverse_cancel B hB) 1 1
  simp [B, Matrix.mul_apply] at h11

/-- On `Fin 2` over `ℚ`, the rank-one coordinate projection matrix `e₀₀` is not nilpotent. -/
theorem not_isNilpotent_proj_fin_two_rat :
    ¬ IsNilpotent (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℚ) else 0) := by
  rintro ⟨k, hk⟩
  let B : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℚ) else 0
  have hpow : ∀ m : ℕ, (B ^ m) 0 0 = 1 := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]; simp [B, ih]
  have h00 : (B ^ k) 0 0 = 0 := congr_fun₂ hk 0 0
  exact one_ne_zero (hpow k ▸ h00)

/-- Positive witness on `Fin 2` over `ℚ`: for unit `V = 1`, nonzero nilpotent `U = e₀₁`, and
singular non-nilpotent `B = e₀₀`, `Matrix.genSylvesterLinearMap V U B` is bijective. -/
theorem bijective_genSylvesterLinearMap_fin_two_rat :
    Function.Bijective
      (genSylvesterLinearMap (1 : Matrix (Fin 2) (Fin 2) ℚ)
        (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℚ) else 0)
        (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℚ) else 0)) := by
  apply bijective_genSylvesterLinearMap_of_isUnit_isNilpotent isUnit_one
  rw [inv_one, Matrix.one_mul]; exact isNilpotent_upper_fin_two_rat

/-- On `Fin 2` over `ℚ`, `(1 : Matrix (Fin 2) (Fin 2) ℚ)⁻¹ * 1` is not nilpotent. -/
theorem not_isNilpotent_one_fin_two_rat :
    ¬ IsNilpotent ((1 : Matrix (Fin 2) (Fin 2) ℚ)⁻¹ * 1) := by
  rw [inv_one, Matrix.one_mul]; rintro ⟨k, hk⟩; rw [one_pow] at hk
  exact one_ne_zero (α := ℚ) (congr_fun₂ hk 0 0)

/-- Sharpness witness on `Fin 2` over `ℚ` for the nilpotency hypothesis on `V⁻¹ * U`: when
`V = U = B = 1`, `IsUnit V` holds while `V⁻¹ * U = 1` is not nilpotent, and
`Matrix.genSylvesterLinearMap 1 1 1` fails to be bijective. -/
theorem not_bijective_genSylvesterLinearMap_one_fin_two_rat :
    ¬ Function.Bijective
      (genSylvesterLinearMap (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 (1 : Matrix (Fin 2) (Fin 2) ℚ)) := by
  intro hbij
  have heq :
      genSylvesterLinearMap (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 (1 : Matrix (Fin 2) (Fin 2) ℚ) 0 =
      genSylvesterLinearMap (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 := by
    simp
  exact zero_ne_one (α := ℚ) (congr_fun₂ (hbij.1 heq) 0 0)

/-- Sharpness witness on `Fin 2` over `ℚ` for the unit hypothesis on `B` in
`Matrix.bijective_sylvesterMap_of_isNilpotent_left`: when `A = 0` and `B = 0`, `IsNilpotent A`
holds while `B` is not a unit, and `Matrix.sylvesterMap 0 0` fails to be bijective. -/
theorem not_bijective_sylvesterMap_zero_fin_two_rat :
    ¬ Function.Bijective
      (sylvesterMap (0 : Matrix (Fin 2) (Fin 2) ℚ) (0 : Matrix (Fin 2) (Fin 2) ℚ)) := by
  intro hbij
  have heq :
      sylvesterMap (0 : Matrix (Fin 2) (Fin 2) ℚ) (0 : Matrix (Fin 2) (Fin 2) ℚ) 0 =
      sylvesterMap (0 : Matrix (Fin 2) (Fin 2) ℚ) (0 : Matrix (Fin 2) (Fin 2) ℚ) 1 := by simp
  exact zero_ne_one (α := ℚ) (congr_fun₂ (hbij.1 heq) 0 0)

/-- Combined positive non-vacuity and hypothesis-sharpness witnesses on `Matrix (Fin 2) (Fin 2) ℚ`
for `Matrix.genSylvesterLinearMap` and `Matrix.sylvesterMap`. -/
theorem exists_nilpotent_sylvester_fin_two_witnesses :
    (∃ V U B : Matrix (Fin 2) (Fin 2) ℚ,
      IsUnit V ∧ U ≠ 0 ∧ IsNilpotent (V⁻¹ * U) ∧ B ≠ 0 ∧ ¬ IsUnit B ∧ ¬ IsNilpotent B ∧
        Function.Bijective (genSylvesterLinearMap V U B)) ∧
    (IsUnit (1 : Matrix (Fin 2) (Fin 2) ℚ) ∧
      ¬ IsNilpotent ((1 : Matrix (Fin 2) (Fin 2) ℚ)⁻¹ * 1) ∧
      ¬ Function.Bijective
        (genSylvesterLinearMap (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 (1 : Matrix (Fin 2) (Fin 2) ℚ))) ∧
    (IsNilpotent (0 : Matrix (Fin 2) (Fin 2) ℚ) ∧
      ¬ IsUnit (0 : Matrix (Fin 2) (Fin 2) ℚ) ∧
      ¬ Function.Bijective
        (sylvesterMap (0 : Matrix (Fin 2) (Fin 2) ℚ) (0 : Matrix (Fin 2) (Fin 2) ℚ))) := by
  let U : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℚ) else 0
  let B : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℚ) else 0
  have hU_ne : U ≠ 0 := fun h ↦ one_ne_zero (α := ℚ) (by simpa [U] using congr_fun₂ h 0 1)
  have hB_ne : B ≠ 0 := fun h ↦ one_ne_zero (α := ℚ) (by simpa [B] using congr_fun₂ h 0 0)
  have hNil : IsNilpotent ((1 : Matrix (Fin 2) (Fin 2) ℚ)⁻¹ * U) := by
    rw [inv_one, Matrix.one_mul]; exact isNilpotent_upper_fin_two_rat
  have hnotUnit0 : ¬ IsUnit (0 : Matrix (Fin 2) (Fin 2) ℚ) := fun h0 ↦ by
    have hmul := Ring.mul_inverse_cancel (0 : Matrix (Fin 2) (Fin 2) ℚ) h0
    rw [Matrix.zero_mul] at hmul; exact zero_ne_one (α := ℚ) (congr_fun₂ hmul 0 0)
  exact ⟨⟨1, U, B, isUnit_one, hU_ne, hNil, hB_ne, not_isUnit_proj_fin_two_rat,
      not_isNilpotent_proj_fin_two_rat, bijective_genSylvesterLinearMap_fin_two_rat⟩,
    ⟨isUnit_one, not_isNilpotent_one_fin_two_rat,
      not_bijective_genSylvesterLinearMap_one_fin_two_rat⟩,
    ⟨IsNilpotent.zero, hnotUnit0, not_bijective_sylvesterMap_zero_fin_two_rat⟩⟩

end Witnesses

end Matrix
