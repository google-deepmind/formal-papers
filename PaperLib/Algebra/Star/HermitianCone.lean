/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Category.StarAlgCat.Adjunction
public import Mathlib.Basic.Real.Star
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

import Mathlib.Analysis.Real.Sqrt

/-!
# Cones of Sums of Hermitian Squares and Order Units in Star-Algebras

This module develops algebraic infrastructure for the cone of sums of Hermitian squares
$\Sigma^2 A = \{\sum_{k=1}^m a_k^* a_k\}$ in a $*$-semiring $A$ and for algebraic order units in
real subspaces of real $*$-algebras.

## Main definitions

* `StarAlgebra.sumOfHermitianSquares`, `StarAlgebra.sumOfHermitianSquares_def`:
  the additive submonoid of finite sums of Hermitian squares `star a * a` in a $*$-semiring `A`.
* `StarAlgebra.embedTwoByTwo`, `StarAlgebra.embedTwoByTwo_def`:
  `2 × 2` principal block embedding into `Matrix n n A` via coordinate-selector congruence.
* `StarAlgebra.IsOrderUnit`, `StarAlgebra.isOrderUnit_def`:
  order-unit predicate for real subspaces of real $*$-algebras with respect to
  `StarAlgebra.sumOfHermitianSquares`.

## Main results

* `StarAlgebra.star_mul_self_mem_sumOfHermitianSquares`,
  `StarAlgebra.mul_star_self_mem_sumOfHermitianSquares`,
  `StarAlgebra.sum_star_mul_self_mem_sumOfHermitianSquares`,
  `StarAlgebra.mem_sumOfHermitianSquares_iff_exists_fin_sum`,
  `StarAlgebra.isSelfAdjoint_of_mem_sumOfHermitianSquares`,
  `StarAlgebra.one_mem_sumOfHermitianSquares`,
  `StarAlgebra.smul_mem_sumOfHermitianSquares`,
  `StarAlgebra.star_mul_mul_mem_sumOfHermitianSquares`,
  `StarAlgebra.mul_mul_star_mem_sumOfHermitianSquares`,
  `StarAlgebra.map_mem_sumOfHermitianSquares`:
  core cone closure properties, self-adjointness, real nonnegative scaling, congruence invariance,
  and functoriality under $*$-ring homomorphisms.
* `StarAlgebra.conjTranspose_mul_mul_mem_sumOfHermitianSquares`,
  `StarAlgebra.quadForm_mem_sumOfHermitianSquares`,
  `StarAlgebra.diagonal_mem_sumOfHermitianSquares`,
  `StarAlgebra.diagonal_const_mem_sumOfHermitianSquares`,
  `StarAlgebra.embedTwoByTwo_mem_sumOfHermitianSquares`:
  rectangular matrix congruence, scalar quadratic forms, diagonal matrices, and `2 × 2` principal
  block embeddings into matrix cones of sums of Hermitian squares.
* `StarAlgebra.isOrderUnit_iff`, `StarAlgebra.IsOrderUnit.mem`,
  `StarAlgebra.IsOrderUnit.exists_nonneg_smul_add_mem`,
  `StarAlgebra.IsOrderUnit.exists_nonneg_smul_sub_mem`,
  `StarAlgebra.IsOrderUnit.smul_of_pos`, `StarAlgebra.isOrderUnit_smul_iff_of_pos`,
  `StarAlgebra.IsOrderUnit.of_sub_mem_sumOfHermitianSquares`,
  `StarAlgebra.IsOrderUnit.of_exists_pos_smul_sub_mem`,
  `StarAlgebra.IsOrderUnit.map_of_surjective`:
  order units in real subspaces of real $*$-algebras, positive scaling, domination permanence, and
  surjective positive $*$-linear transport.
* `StarAlgebra.isOrderUnit_top_one_monoidAlgebra`,
  `StarAlgebra.isOrderUnit_top_one_matrix_of_isOrderUnit_top_one`,
  `StarAlgebra.isOrderUnit_top_one_matrix_monoidAlgebra`,
  `StarAlgebra.isOrderUnit_top_real_one`, `StarAlgebra.not_isOrderUnit_top_real_zero`,
  `StarAlgebra.not_isOrderUnit_top_real_neg_one`:
  order-unit theorems for the identity in real group $*$-algebras `MonoidAlgebra ℝ G` and matrix
  algebras `Matrix n n (MonoidAlgebra ℝ G)` (under `open scoped GroupStarAlgebra`), together with
  concrete examples on `ℝ`.

## References

* V. I. Paulsen, *Completely Bounded Maps and Operator Algebras* (2002), Cambridge Studies in
  Advanced Mathematics 78, Chapter 1, doi:10.1017/cbo9780511546631, ISBN 978-0-521-81669-4.
* J. W. Helton, I. Klep, and S. McCullough, *Free Convex Algebraic Geometry* (2013), Semidefinite
  Optimization and Convex Algebraic Geometry, MOS-SIAM Series on Optimization 13, 341--405,
  doi:10.1137/1.9781611972290.ch8.
* Piotr Mizerka, Piotr W. Nowak, *On order units in the augmentation ideal*, arXiv:2301.07590
  (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace StarAlgebra

/-! ### Cone of sums of Hermitian squares -/

section SumOfHermitianSquares

/-- The additive submonoid of sums of Hermitian squares `star a * a` in a $*$-semiring `A`. -/
@[expose] def sumOfHermitianSquares (A : Type*) [Semiring A] [StarRing A] : AddSubmonoid A :=
  AddSubmonoid.closure {x : A | ∃ a : A, x = star a * a}

/-- Unfolding formula for `StarAlgebra.sumOfHermitianSquares`. -/
theorem sumOfHermitianSquares_def (A : Type*) [Semiring A] [StarRing A] :
    sumOfHermitianSquares A = AddSubmonoid.closure {x : A | ∃ a : A, x = star a * a} :=
  rfl

variable {A : Type*} [Semiring A] [StarRing A]

/-- Every Hermitian square `star a * a` belongs to `sumOfHermitianSquares A`. -/
@[simp]
theorem star_mul_self_mem_sumOfHermitianSquares (a : A) :
    star a * a ∈ sumOfHermitianSquares A :=
  AddSubmonoid.subset_closure ⟨a, rfl⟩

/-- Every product `a * star a` belongs to `sumOfHermitianSquares A`. -/
@[simp]
theorem mul_star_self_mem_sumOfHermitianSquares (a : A) :
    a * star a ∈ sumOfHermitianSquares A := by
  simpa [star_star] using star_mul_self_mem_sumOfHermitianSquares (star a)

/-- Any finite `Finset` sum of Hermitian squares belongs to `sumOfHermitianSquares A`. -/
theorem sum_star_mul_self_mem_sumOfHermitianSquares {ι : Type*} (s : Finset ι) (f : ι → A) :
    ∑ i ∈ s, star (f i) * f i ∈ sumOfHermitianSquares A :=
  sum_mem fun i _ ↦ star_mul_self_mem_sumOfHermitianSquares (f i)

/-- An element belongs to `sumOfHermitianSquares A` if and only if it is a finite sum
`∑ i : Fin n, star (a i) * a i`. -/
theorem mem_sumOfHermitianSquares_iff_exists_fin_sum {x : A} :
    x ∈ sumOfHermitianSquares A ↔ ∃ (n : ℕ) (a : Fin n → A), x = ∑ i, star (a i) * a i := by
  constructor
  · intro hx
    induction hx using AddSubmonoid.closure_induction with
    | mem y hy =>
      rcases hy with ⟨a, rfl⟩
      exact ⟨1, fun _ ↦ a, by simp⟩
    | zero =>
      exact ⟨0, Fin.elim0, by simp⟩
    | add y z _ _ hy hz =>
      rcases hy with ⟨m, a, rfl⟩
      rcases hz with ⟨k, b, rfl⟩
      refine ⟨m + k, Fin.append a b, ?_⟩
      rw [Fin.sum_univ_add]
      congr 1 <;>
        apply Finset.sum_congr rfl <;>
        intro i _ <;>
        simp [Fin.append_left, Fin.append_right]
  · rintro ⟨n, a, rfl⟩
    exact sum_star_mul_self_mem_sumOfHermitianSquares Finset.univ a

/-- Every element of `sumOfHermitianSquares A` is self-adjoint. -/
theorem isSelfAdjoint_of_mem_sumOfHermitianSquares {x : A} (hx : x ∈ sumOfHermitianSquares A) :
    IsSelfAdjoint x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    rcases hy with ⟨a, rfl⟩
    exact IsSelfAdjoint.star_mul_self a
  | zero => exact IsSelfAdjoint.zero A
  | add _ _ _ _ hy hz => exact hy.add hz

/-- The multiplicative identity `1` belongs to `sumOfHermitianSquares A`. -/
@[simp]
theorem one_mem_sumOfHermitianSquares : (1 : A) ∈ sumOfHermitianSquares A := by
  simpa [star_one] using star_mul_self_mem_sumOfHermitianSquares (1 : A)

/-- The cone `sumOfHermitianSquares A` is invariant under congruence `x ↦ star b * x * b`. -/
theorem star_mul_mul_mem_sumOfHermitianSquares {x : A} (hx : x ∈ sumOfHermitianSquares A) (b : A) :
    star b * x * b ∈ sumOfHermitianSquares A := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    rcases hy with ⟨a, rfl⟩
    have hEq : star b * (star a * a) * b = star (a * b) * (a * b) := by
      rw [star_mul]; simp [mul_assoc]
    rw [hEq]
    exact star_mul_self_mem_sumOfHermitianSquares (a * b)
  | zero => simp
  | add y z _ _ hy hz => rw [mul_add, add_mul]; exact add_mem hy hz

/-- The cone `sumOfHermitianSquares A` is invariant under congruence `x ↦ b * x * star b`. -/
theorem mul_mul_star_mem_sumOfHermitianSquares {x : A} (hx : x ∈ sumOfHermitianSquares A) (b : A) :
    b * x * star b ∈ sumOfHermitianSquares A := by
  simpa [star_star] using star_mul_mul_mem_sumOfHermitianSquares hx (star b)

/-- Any (unital or non-unital) $*$-ring homomorphism maps `sumOfHermitianSquares A` into
`sumOfHermitianSquares B`. -/
theorem map_mem_sumOfHermitianSquares {F B : Type*} [Semiring B] [StarRing B]
    [FunLike F A B] [NonUnitalRingHomClass F A B] [StarHomClass F A B]
    (f : F) {x : A} (hx : x ∈ sumOfHermitianSquares A) :
    f x ∈ sumOfHermitianSquares B := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    rcases hy with ⟨a, rfl⟩
    rw [map_mul, map_star]
    exact star_mul_self_mem_sumOfHermitianSquares (f a)
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz

end SumOfHermitianSquares

section RealScaling

variable {A : Type*} [Semiring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]

/-- In a real $*$-algebra, `sumOfHermitianSquares A` is closed under scaling by nonnegative
real numbers. -/
theorem smul_mem_sumOfHermitianSquares {r : ℝ} (hr : 0 ≤ r) {x : A}
    (hx : x ∈ sumOfHermitianSquares A) : r • x ∈ sumOfHermitianSquares A := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    rcases hy with ⟨a, rfl⟩
    have hEq : r • (star a * a) = star (Real.sqrt r • a) * (Real.sqrt r • a) := by
      rw [star_smul, star_trivial (Real.sqrt r), smul_mul_assoc, mul_smul_comm, smul_smul,
        Real.mul_self_sqrt hr]
    rw [hEq]
    exact star_mul_self_mem_sumOfHermitianSquares (Real.sqrt r • a)
  | zero => simp
  | add y z _ _ hy hz => rw [smul_add]; exact add_mem hy hz

end RealScaling

/-! ### Matrix cones, congruence, quadratic forms, and `2 × 2` embeddings -/

section MatrixCone

private lemma conjTranspose_mul_self_mem_sumOfHermitianSquares {n m A : Type*}
    [Fintype n] [Fintype m] [DecidableEq m] [Semiring A] [StarRing A] (X : Matrix n m A) :
    Xᴴ * X ∈ sumOfHermitianSquares (Matrix m m A) := by
  by_cases hm : Nonempty m
  · obtain ⟨r₀⟩ := hm
    have hEq : Xᴴ * X =
        ∑ k : n,
          star (Matrix.of fun r c : m ↦ if r = r₀ then X k c else 0) *
            (Matrix.of fun r c : m ↦ if r = r₀ then X k c else 0) := by
      ext p q
      rw [Matrix.sum_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_eq_single r₀]
      · simp
      · intro r _ hr
        simp [hr]
      · intro hr0
        exact False.elim (hr0 (Finset.mem_univ r₀))
    rw [hEq]
    exact sum_star_mul_self_mem_sumOfHermitianSquares Finset.univ _
  · have hzero : Xᴴ * X = 0 := by
      ext p q
      exact False.elim (hm ⟨p⟩)
    rw [hzero]
    exact zero_mem _

/-- Rectangular matrix congruence preserves sums of Hermitian squares: if
`M ∈ sumOfHermitianSquares (Matrix n n A)` and `B : Matrix n m A`, then
`Bᴴ * M * B ∈ sumOfHermitianSquares (Matrix m m A)`. -/
theorem conjTranspose_mul_mul_mem_sumOfHermitianSquares {n m A : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Semiring A] [StarRing A]
    {M : Matrix n n A} (hM : M ∈ sumOfHermitianSquares (Matrix n n A)) (B : Matrix n m A) :
    Bᴴ * M * B ∈ sumOfHermitianSquares (Matrix m m A) := by
  induction hM using AddSubmonoid.closure_induction with
  | mem N hN =>
    rcases hN with ⟨C, rfl⟩
    have hEq : Bᴴ * (star C * C) * B = (C * B)ᴴ * (C * B) := by
      rw [Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose]
      simp [Matrix.mul_assoc]
    rw [hEq]
    exact conjTranspose_mul_self_mem_sumOfHermitianSquares (C * B)
  | zero =>
    simp
  | add X Y _ _ hX hY =>
    rw [Matrix.mul_add, Matrix.add_mul]
    exact add_mem hX hY

/-- Evaluating a matrix in `sumOfHermitianSquares (Matrix n n A)` on a vector `d : n → A`
yields a scalar quadratic form in `sumOfHermitianSquares A`. -/
theorem quadForm_mem_sumOfHermitianSquares {n A : Type*} [Fintype n] [DecidableEq n]
    [Semiring A] [StarRing A] {M : Matrix n n A} (hM : M ∈ sumOfHermitianSquares (Matrix n n A))
    (d : n → A) :
    ∑ i : n, ∑ j : n, star (d i) * M i j * d j ∈ sumOfHermitianSquares A := by
  induction hM using AddSubmonoid.closure_induction with
  | mem N hN =>
    rcases hN with ⟨C, rfl⟩
    have hEq :
        ∑ i : n, ∑ j : n, star (d i) * (star C * C) i j * d j =
          ∑ k : n, star (∑ j : n, C k j * d j) * (∑ j : n, C k j * d j) := by
      calc
        ∑ i : n, ∑ j : n, star (d i) * (star C * C) i j * d j
            = ∑ i : n, ∑ j : n, ∑ k : n, star (d i) * (star (C k i) * C k j) * d j := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp [Matrix.star_apply]
        _ = ∑ k : n, ∑ i : n, ∑ j : n, star (C k i * d i) * (C k j * d j) := by
              trans ∑ i : n, ∑ k : n, ∑ j : n, star (C k i * d i) * (C k j * d j)
              · refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                rw [star_mul]
                simp [mul_assoc]
              · exact Finset.sum_comm
        _ = ∑ k : n, star (∑ i : n, C k i * d i) * (∑ j : n, C k j * d j) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [star_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
    rw [hEq]
    exact sum_star_mul_self_mem_sumOfHermitianSquares Finset.univ _
  | zero =>
    simp
  | add X Y _ _ hX hY =>
    have hEq :
        ∑ i : n, ∑ j : n, star (d i) * (X + Y) i j * d j =
          (∑ i : n, ∑ j : n, star (d i) * X i j * d j) +
            (∑ i : n, ∑ j : n, star (d i) * Y i j * d j) := by
      simp_rw [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    rw [hEq]
    exact add_mem hX hY

/-- A diagonal matrix with a single entry in `sumOfHermitianSquares A` belongs to
`sumOfHermitianSquares (Matrix n n A)`. -/
private lemma diagonal_single_mem_sumOfHermitianSquares {n A : Type*} [Fintype n] [DecidableEq n]
    [Semiring A] [StarRing A] (k : n) {x : A} (hx : x ∈ sumOfHermitianSquares A) :
    Matrix.diagonal (fun i ↦ if i = k then x else 0) ∈ sumOfHermitianSquares (Matrix n n A) := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    rcases hy with ⟨a, rfl⟩
    let E : Matrix n n A := Matrix.diagonal (fun i ↦ if i = k then a else 0)
    have hstarE : star E = Matrix.diagonal (fun i ↦ if i = k then star a else 0) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases hik : i = k <;> simp [E, hik]
      · simp [E, hij, Ne.symm hij]
    have hE : Matrix.diagonal (fun i ↦ if i = k then star a * a else 0) = star E * E := by
      rw [hstarE, Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      by_cases hik : i = k <;> simp [hik]
    rw [hE]
    exact star_mul_self_mem_sumOfHermitianSquares E
  | zero =>
    have h0 : Matrix.diagonal (fun i : n ↦ if i = k then (0 : A) else 0) = 0 := by
      ext i j
      simp
    rw [h0]
    exact zero_mem _
  | add y z _ _ hy hz =>
    have hadd :
        Matrix.diagonal (fun i ↦ if i = k then y + z else 0) =
          Matrix.diagonal (fun i ↦ if i = k then y else 0) +
            Matrix.diagonal (fun i ↦ if i = k then z else 0) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases hik : i = k <;> simp [hik]
      · simp [hij]
    rw [hadd]
    exact add_mem hy hz

/-- A diagonal matrix whose diagonal entries belong to `sumOfHermitianSquares A` belongs to
`sumOfHermitianSquares (Matrix n n A)`. -/
theorem diagonal_mem_sumOfHermitianSquares {n A : Type*} [Fintype n] [DecidableEq n]
    [Semiring A] [StarRing A] {f : n → A} (hf : ∀ i, f i ∈ sumOfHermitianSquares A) :
    Matrix.diagonal f ∈ sumOfHermitianSquares (Matrix n n A) := by
  have hdecomp : Matrix.diagonal f =
      ∑ k : n, Matrix.diagonal (fun i ↦ if i = k then f k else 0) := by
    ext i j
    rw [Matrix.sum_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [hdecomp]
  exact sum_mem fun k _ ↦ diagonal_single_mem_sumOfHermitianSquares k (hf k)

/-- A constant diagonal matrix `Matrix.diagonal (fun _ ↦ x)` with `x ∈ sumOfHermitianSquares A`
belongs to `sumOfHermitianSquares (Matrix n n A)`. -/
theorem diagonal_const_mem_sumOfHermitianSquares {n A : Type*} [Fintype n] [DecidableEq n]
    [Semiring A] [StarRing A] {x : A} (hx : x ∈ sumOfHermitianSquares A) :
    Matrix.diagonal (fun _ : n ↦ x) ∈ sumOfHermitianSquares (Matrix n n A) :=
  diagonal_mem_sumOfHermitianSquares fun _ ↦ hx

/-- The `2 × n` coordinate selector matrix placing row `0` at column `i` and row `1` at column
`j`. -/
private def twoByTwoSelector {n A : Type*} [DecidableEq n] [Zero A] [One A] (i j : n) :
    Matrix (Fin 2) n A :=
  Matrix.of fun r k ↦ if r = 0 then (if k = i then 1 else 0) else (if k = j then 1 else 0)

/-- Embed a `2 × 2` matrix `M` into `Matrix n n A` at rows and columns `(i, j)` via congruence
`Pᴴ * M * P` where `P` selects coordinates `i` and `j`. When `i ≠ j`, the `(i, i)`, `(i, j)`,
`(j, i)`, and `(j, j)` entries equal `M 0 0`, `M 0 1`, `M 1 0`, and `M 1 1`, and all other
entries vanish. -/
@[expose] def embedTwoByTwo {n A : Type*} [DecidableEq n] [AddCommMonoid A] (i j : n)
    (M : Matrix (Fin 2) (Fin 2) A) : Matrix n n A :=
  Matrix.of fun a b ↦
    (if a = i then (if b = i then M 0 0 else 0) + (if b = j then M 0 1 else 0) else 0) +
      (if a = j then (if b = i then M 1 0 else 0) + (if b = j then M 1 1 else 0) else 0)

/-- Definitional entrywise formula for `StarAlgebra.embedTwoByTwo`. -/
theorem embedTwoByTwo_def {n A : Type*} [DecidableEq n] [AddCommMonoid A] (i j : n)
    (M : Matrix (Fin 2) (Fin 2) A) (a b : n) :
    embedTwoByTwo i j M a b =
      (if a = i then (if b = i then M 0 0 else 0) + (if b = j then M 0 1 else 0) else 0) +
        (if a = j then (if b = i then M 1 0 else 0) + (if b = j then M 1 1 else 0) else 0) :=
  rfl

/-- Congruence factorization `embedTwoByTwo i j M = Pᴴ * M * P` with the `2 × n` coordinate
selector matrix `P`. -/
private lemma embedTwoByTwo_eq_conjTranspose_mul_mul {n A : Type*} [DecidableEq n]
    [Semiring A] [StarRing A] (i j : n) (M : Matrix (Fin 2) (Fin 2) A) :
    embedTwoByTwo i j M =
      (twoByTwoSelector (A := A) i j)ᴴ * M * twoByTwoSelector (A := A) i j := by
  ext a b
  rw [embedTwoByTwo_def]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, twoByTwoSelector, Matrix.of_apply,
    Fin.sum_univ_two, Fin.isValue]
  by_cases hij : i = j
  · subst hij
    by_cases hai : a = i <;> by_cases hbi : b = i <;>
      simp [hai, hbi, add_assoc, add_left_comm]
  · by_cases hai : a = i <;> by_cases haj : a = j <;>
      by_cases hbi : b = i <;> by_cases hbj : b = j <;>
      simp [hij, Ne.symm hij, hai, haj, hbi, hbj]

/-- Entrywise evaluation formula for `StarAlgebra.embedTwoByTwo`. -/
@[simp, grind =]
theorem embedTwoByTwo_apply {n A : Type*} [DecidableEq n] [AddCommMonoid A] (i j : n)
    (M : Matrix (Fin 2) (Fin 2) A) (a b : n) :
    embedTwoByTwo i j M a b =
      (if a = i then (if b = i then M 0 0 else 0) + (if b = j then M 0 1 else 0) else 0) +
        (if a = j then (if b = i then M 1 0 else 0) + (if b = j then M 1 1 else 0) else 0) :=
  rfl

/-- Entrywise `(i, i)` evaluation of `embedTwoByTwo i j M` when `i ≠ j`. -/
theorem embedTwoByTwo_apply_ii {n A : Type*} [DecidableEq n] [AddCommMonoid A] {i j : n}
    (hij : i ≠ j) (M : Matrix (Fin 2) (Fin 2) A) : embedTwoByTwo i j M i i = M 0 0 := by
  simp [hij]

/-- Entrywise `(i, j)` evaluation of `embedTwoByTwo i j M` when `i ≠ j`. -/
theorem embedTwoByTwo_apply_ij {n A : Type*} [DecidableEq n] [AddCommMonoid A] {i j : n}
    (hij : i ≠ j) (M : Matrix (Fin 2) (Fin 2) A) : embedTwoByTwo i j M i j = M 0 1 := by
  simp [hij, hij.symm]

/-- Entrywise `(j, i)` evaluation of `embedTwoByTwo i j M` when `i ≠ j`. -/
theorem embedTwoByTwo_apply_ji {n A : Type*} [DecidableEq n] [AddCommMonoid A] {i j : n}
    (hij : i ≠ j) (M : Matrix (Fin 2) (Fin 2) A) : embedTwoByTwo i j M j i = M 1 0 := by
  simp [hij, hij.symm]

/-- Entrywise `(j, j)` evaluation of `embedTwoByTwo i j M` when `i ≠ j`. -/
theorem embedTwoByTwo_apply_jj {n A : Type*} [DecidableEq n] [AddCommMonoid A] {i j : n}
    (hij : i ≠ j) (M : Matrix (Fin 2) (Fin 2) A) : embedTwoByTwo i j M j j = M 1 1 := by
  simp [hij.symm]

/-- Off-block entries of `embedTwoByTwo i j M` vanish. -/
theorem embedTwoByTwo_apply_of_ne {n A : Type*} [DecidableEq n] [AddCommMonoid A] {i j a b : n}
    (h : (a ≠ i ∧ a ≠ j) ∨ (b ≠ i ∧ b ≠ j)) (M : Matrix (Fin 2) (Fin 2) A) :
    embedTwoByTwo i j M a b = 0 := by
  rcases h with ⟨hai, haj⟩ | ⟨hbi, hbj⟩
  · simp [hai, haj]
  · simp [hbi, hbj]

/-- Embedding a `2 × 2` matrix in `sumOfHermitianSquares (Matrix (Fin 2) (Fin 2) A)` at
positions `(i, j)` yields a matrix in `sumOfHermitianSquares (Matrix n n A)`. -/
theorem embedTwoByTwo_mem_sumOfHermitianSquares {n A : Type*} [Fintype n] [DecidableEq n]
    [Semiring A] [StarRing A] (i j : n) {M : Matrix (Fin 2) (Fin 2) A}
    (hM : M ∈ sumOfHermitianSquares (Matrix (Fin 2) (Fin 2) A)) :
    embedTwoByTwo i j M ∈ sumOfHermitianSquares (Matrix n n A) := by
  rw [embedTwoByTwo_eq_conjTranspose_mul_mul]
  exact conjTranspose_mul_mul_mem_sumOfHermitianSquares hM (twoByTwoSelector i j)

end MatrixCone

/-! ### Algebraic order units in subspaces of real $*$-algebras -/

section OrderUnit

section Basic

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]

/-- An element `u` of a real subspace `V : Submodule ℝ A` is an *order unit* for `V` (with
respect to the cone of sums of Hermitian squares `sumOfHermitianSquares A`) if `u ∈ V` and every
self-adjoint element `v ∈ V` can be translated into `sumOfHermitianSquares A` by adding a
nonnegative real multiple of `u`. -/
@[expose] def IsOrderUnit (V : Submodule ℝ A) (u : A) : Prop :=
  u ∈ V ∧ ∀ v ∈ V, IsSelfAdjoint v → ∃ r : ℝ, 0 ≤ r ∧ v + r • u ∈ sumOfHermitianSquares A

/-- Unfolding formula for `StarAlgebra.IsOrderUnit`. -/
theorem isOrderUnit_def (V : Submodule ℝ A) (u : A) :
    IsOrderUnit V u ↔
      u ∈ V ∧ ∀ v ∈ V, IsSelfAdjoint v → ∃ r : ℝ, 0 ≤ r ∧ v + r • u ∈ sumOfHermitianSquares A :=
  Iff.rfl

/-- Characterization of `IsOrderUnit V u` with membership in
`(V : Set A) ∩ (sumOfHermitianSquares A : Set A)`. -/
theorem isOrderUnit_iff (V : Submodule ℝ A) (u : A) :
    IsOrderUnit V u ↔
      u ∈ V ∧ ∀ v ∈ V, IsSelfAdjoint v →
        ∃ r : ℝ, 0 ≤ r ∧ v + r • u ∈ (V : Set A) ∩ (sumOfHermitianSquares A : Set A) := by
  constructor
  · rintro ⟨hu, h⟩
    refine ⟨hu, fun v hv hsv ↦ ?_⟩
    rcases h v hv hsv with ⟨r, hr, hmem⟩
    exact ⟨r, hr, V.add_mem hv (V.smul_mem r hu), hmem⟩
  · rintro ⟨hu, h⟩
    refine ⟨hu, fun v hv hsv ↦ ?_⟩
    rcases h v hv hsv with ⟨r, hr, _, hmem⟩
    exact ⟨r, hr, hmem⟩

/-- An order unit `u` of `V` belongs to `V`. -/
theorem IsOrderUnit.mem {V : Submodule ℝ A} {u : A} (hu : IsOrderUnit V u) : u ∈ V :=
  hu.1

/-- For an order unit `u` of `V` and any self-adjoint `v ∈ V`, there exists `r ≥ 0` with
`v + r • u ∈ sumOfHermitianSquares A`. -/
theorem IsOrderUnit.exists_nonneg_smul_add_mem {V : Submodule ℝ A} {u : A} (hu : IsOrderUnit V u)
    {v : A} (hv : v ∈ V) (hsv : IsSelfAdjoint v) :
    ∃ r : ℝ, 0 ≤ r ∧ v + r • u ∈ sumOfHermitianSquares A :=
  hu.2 v hv hsv

/-- For an order unit `u` of `V` and any self-adjoint `v ∈ V`, there exists `r ≥ 0` with
`r • u - v ∈ sumOfHermitianSquares A`. -/
theorem IsOrderUnit.exists_nonneg_smul_sub_mem {V : Submodule ℝ A} {u : A} (hu : IsOrderUnit V u)
    {v : A} (hv : v ∈ V) (hsv : IsSelfAdjoint v) :
    ∃ r : ℝ, 0 ≤ r ∧ r • u - v ∈ sumOfHermitianSquares A := by
  rcases hu.2 (-v) (V.neg_mem hv) hsv.neg with ⟨r, hr, hmem⟩
  refine ⟨r, hr, ?_⟩
  rwa [neg_add_eq_sub] at hmem

/-- Positive scalar multiples of an order unit are order units. -/
theorem IsOrderUnit.smul_of_pos {V : Submodule ℝ A} {u : A} (hu : IsOrderUnit V u)
    {c : ℝ} (hc : 0 < c) : IsOrderUnit V (c • u) := by
  refine ⟨V.smul_mem c hu.1, fun v hv hsv ↦ ?_⟩
  rcases hu.2 v hv hsv with ⟨r, hr, hmem⟩
  refine ⟨r / c, div_nonneg hr hc.le, ?_⟩
  rw [smul_smul, div_mul_cancel₀ r hc.ne']
  exact hmem

/-- For `0 < c`, `c • u` is an order unit of `V` if and only if `u` is an order unit of `V`. -/
theorem isOrderUnit_smul_iff_of_pos {V : Submodule ℝ A} {u : A} {c : ℝ} (hc : 0 < c) :
    IsOrderUnit V (c • u) ↔ IsOrderUnit V u := by
  constructor
  · intro hcu
    have hinv : IsOrderUnit V (c⁻¹ • (c • u)) := hcu.smul_of_pos (inv_pos.mpr hc)
    rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hinv
  · exact fun hu ↦ hu.smul_of_pos hc

end Basic

section StarModule

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]

/-- Domination permanence: if `u` is an order unit of `V`, `w ∈ V`, `0 < c`, and
`c • w - u ∈ sumOfHermitianSquares A`, then `w` is an order unit of `V`. -/
theorem IsOrderUnit.of_sub_mem_sumOfHermitianSquares {V : Submodule ℝ A} {u w : A}
    (hu : IsOrderUnit V u) (hw : w ∈ V) {c : ℝ} (hc : 0 < c)
    (hdom : c • w - u ∈ sumOfHermitianSquares A) : IsOrderUnit V w := by
  refine ⟨hw, fun v hv hsv ↦ ?_⟩
  rcases hu.2 v hv hsv with ⟨r, hr, hmem⟩
  refine ⟨r * c, mul_nonneg hr hc.le, ?_⟩
  have hEq : v + (r * c) • w = (v + r • u) + r • (c • w - u) := by
    rw [smul_sub, mul_smul]
    abel
  rw [hEq]
  exact add_mem hmem (smul_mem_sumOfHermitianSquares hr hdom)

/-- Existential form of domination permanence for order units. -/
theorem IsOrderUnit.of_exists_pos_smul_sub_mem {V : Submodule ℝ A} {u w : A}
    (hu : IsOrderUnit V u) (hw : w ∈ V)
    (hdom : ∃ c : ℝ, 0 < c ∧ c • w - u ∈ sumOfHermitianSquares A) : IsOrderUnit V w := by
  rcases hdom with ⟨c, hc, hmem⟩
  exact hu.of_sub_mem_sumOfHermitianSquares hw hc hmem

/-- Surjective $*$-preserving positive $\mathbb{R}$-linear maps transport order units from `V`
to `W` whenever `V` is $*$-invariant. -/
theorem IsOrderUnit.map_of_surjective {B : Type*} [Ring B] [StarRing B] [Algebra ℝ B]
    (f : A →ₗ[ℝ] B) {V : Submodule ℝ A} {W : Submodule ℝ B}
    (hVW : Submodule.map f V = W) (hVstar : ∀ x ∈ V, star x ∈ V)
    (hfstar : ∀ x, f (star x) = star (f x))
    (hfpos : ∀ x ∈ sumOfHermitianSquares A, f x ∈ sumOfHermitianSquares B)
    {u : A} (hu : IsOrderUnit V u) : IsOrderUnit W (f u) := by
  have hfu : f u ∈ W := hVW ▸ Submodule.mem_map_of_mem hu.1
  refine ⟨hfu, fun w hw hsw ↦ ?_⟩
  have hw' : w ∈ Submodule.map f V := hVW.symm ▸ hw
  rcases Submodule.mem_map.mp hw' with ⟨x, hxV, rfl⟩
  let v : A := ((2 : ℝ)⁻¹) • (x + star x)
  have hvV : v ∈ V := V.smul_mem _ (V.add_mem hxV (hVstar x hxV))
  have hsv : IsSelfAdjoint v := by
    change star v = v
    simp [v, star_smul, star_add, add_comm]
  have hfv : f v = f x := by
    simp only [v, map_smul, map_add, hfstar, hsw.star_eq]
    rw [← two_smul ℝ (f x), smul_smul]
    norm_num
  rcases hu.2 v hvV hsv with ⟨r, hr, hmem⟩
  refine ⟨r, hr, ?_⟩
  have hmap : f v + r • f u ∈ sumOfHermitianSquares B := by
    simpa only [map_add, map_smul] using hfpos _ hmem
  rwa [hfv] at hmap

end StarModule

end OrderUnit

/-! ### Order unit `1` in group $*$-algebras `ℝ[G]` and matrix group $*$-algebras `M_n(ℝ[G])` -/

section GroupStarAlgebraOrderUnit

open scoped GroupStarAlgebra

private lemma add_smul_one_mem_of_single {G : Type*} [Group G] (g : G) (c : ℝ) :
    MonoidAlgebra.single g c + MonoidAlgebra.single g⁻¹ c + (2 * |c|) • (1 : MonoidAlgebra ℝ G) ∈
      sumOfHermitianSquares (MonoidAlgebra ℝ G) := by
  by_cases hc : c = 0
  · subst hc
    simp
  · let s : ℝ := if 0 ≤ c then 1 else -1
    have hs_mul : s * s = 1 := by
      dsimp only [s]
      split_ifs <;> norm_num
    have hs_abs : s * |c| = c := by
      dsimp only [s]
      split_ifs with h
      · simp [abs_of_nonneg h]
      · simp [abs_of_neg (lt_of_not_ge h)]
    let u : MonoidAlgebra ℝ G := MonoidAlgebra.single g (1 : ℝ)
    let a : MonoidAlgebra ℝ G := (1 : MonoidAlgebra ℝ G) + s • u
    have hstar_u : star u = MonoidAlgebra.single g⁻¹ (1 : ℝ) := by
      simp [u]
    have hu_mul : star u * u = (1 : MonoidAlgebra ℝ G) := by
      rw [hstar_u]
      simp [u, MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def]
    have hsq : star a * a =
        (2 : ℝ) • (1 : MonoidAlgebra ℝ G) + s • (u + star u) := by
      have h1 : star a = (1 : MonoidAlgebra ℝ G) + s • star u := by
        simp [a, star_add, star_smul]
      rw [h1]
      calc
        ((1 : MonoidAlgebra ℝ G) + s • star u) * ((1 : MonoidAlgebra ℝ G) + s • u)
            = 1 + s • u + s • star u + (s * s) • (star u * u) := by
              rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one,
                smul_mul_assoc, mul_smul_comm, smul_smul, add_assoc]
              abel
        _ = (2 : ℝ) • (1 : MonoidAlgebra ℝ G) + s • (u + star u) := by
              rw [hs_mul, one_smul, hu_mul, smul_add, two_smul]
              abel
    have hscaled :
        |c| • (star a * a) =
          MonoidAlgebra.single g c + MonoidAlgebra.single g⁻¹ c +
            (2 * |c|) • (1 : MonoidAlgebra ℝ G) := by
      rw [hsq, smul_add, smul_smul, smul_smul, mul_comm |c| 2, mul_comm |c| s, hs_abs,
        hstar_u, smul_add]
      simp only [u, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      abel
    rw [← hscaled]
    exact smul_mem_sumOfHermitianSquares (abs_nonneg c) (star_mul_self_mem_sumOfHermitianSquares a)

private lemma exists_add_star_smul_one_mem_monoidAlgebra {G : Type*} [Group G]
    (v : MonoidAlgebra ℝ G) :
    ∃ r : ℝ, 0 ≤ r ∧
      v + star v + (2 * r) • (1 : MonoidAlgebra ℝ G) ∈
        sumOfHermitianSquares (MonoidAlgebra ℝ G) := by
  induction v using MonoidAlgebra.induction_linear with
  | zero =>
    exact ⟨0, le_rfl, by simp⟩
  | add x y hx hy =>
    rcases hx with ⟨rx, hrx, hxm⟩
    rcases hy with ⟨ry, hry, hym⟩
    refine ⟨rx + ry, add_nonneg hrx hry, ?_⟩
    have hEq :
        x + y + star (x + y) + (2 * (rx + ry)) • (1 : MonoidAlgebra ℝ G) =
          (x + star x + (2 * rx) • (1 : MonoidAlgebra ℝ G)) +
            (y + star y + (2 * ry) • (1 : MonoidAlgebra ℝ G)) := by
      rw [star_add, mul_add, add_smul]
      abel
    rw [hEq]
    exact add_mem hxm hym
  | single g c =>
    refine ⟨|c|, abs_nonneg c, ?_⟩
    simpa [MonoidAlgebra.star_single_of_group, star_trivial] using add_smul_one_mem_of_single g c

/-- The identity `1` is an order unit in the full real group $*$-algebra `MonoidAlgebra ℝ G`
(under `open scoped GroupStarAlgebra`). -/
theorem isOrderUnit_top_one_monoidAlgebra {G : Type*} [Group G] :
    IsOrderUnit (⊤ : Submodule ℝ (MonoidAlgebra ℝ G)) 1 := by
  refine ⟨Submodule.mem_top, fun v _ hsv ↦ ?_⟩
  rcases exists_add_star_smul_one_mem_monoidAlgebra v with ⟨r, hr, hmem⟩
  refine ⟨r, hr, ?_⟩
  have hEq :
      v + r • (1 : MonoidAlgebra ℝ G) =
        ((2 : ℝ)⁻¹) • (v + star v + (2 * r) • (1 : MonoidAlgebra ℝ G)) := by
    rw [hsv.star_eq, ← two_smul ℝ v, smul_add, smul_smul, smul_smul]
    norm_num
    ring_nf
  rw [hEq]
  exact smul_mem_sumOfHermitianSquares (by positivity) hmem

private def offDiagBlock {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    (r : ℝ) (x : A) : Matrix (Fin 2) (Fin 2) A :=
  Matrix.of fun a b : Fin 2 ↦
    if a = 0 then (if b = 0 then r • (1 : A) else x)
    else (if b = 0 then star x else r • (1 : A))

private lemma offDiagBlock_mem_sumOfHermitianSquares {A : Type*}
    [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    (hunit : IsOrderUnit (⊤ : Submodule ℝ A) 1) (x : A) :
    ∃ r : ℝ, 0 ≤ r ∧ offDiagBlock r x ∈ sumOfHermitianSquares (Matrix (Fin 2) (Fin 2) A) := by
  rcases hunit.exists_nonneg_smul_sub_mem Submodule.mem_top (IsSelfAdjoint.star_mul_self x) with
    ⟨s, hs, hs_mem⟩
  let r : ℝ := max s 1
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right s 1)
  have hr_nonneg : 0 ≤ r := hr_pos.le
  have hrem_mem : r • (1 : A) - star x * x ∈ sumOfHermitianSquares A := by
    have hEq : r • (1 : A) - star x * x = (s • (1 : A) - star x * x) + (r - s) • (1 : A) := by
      rw [sub_smul]; abel
    rw [hEq]
    exact add_mem hs_mem
      (smul_mem_sumOfHermitianSquares (sub_nonneg.mpr (le_max_left s 1))
        one_mem_sumOfHermitianSquares)
  have hschur_mem : r • (1 : A) - r⁻¹ • (star x * x) ∈ sumOfHermitianSquares A := by
    have hEq :
        r • (1 : A) - r⁻¹ • (star x * x) =
          r⁻¹ • (r • (1 : A) - star x * x) + (r - 1) • (1 : A) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul, sub_smul, one_smul]; abel
    rw [hEq]
    exact add_mem
      (smul_mem_sumOfHermitianSquares (inv_nonneg.mpr hr_nonneg) hrem_mem)
      (smul_mem_sumOfHermitianSquares (sub_nonneg.mpr (le_max_right s 1))
        one_mem_sumOfHermitianSquares)
  refine ⟨r, hr_nonneg, ?_⟩
  let U : Matrix (Fin 2) (Fin 2) A :=
    Matrix.of fun a b : Fin 2 ↦
      if a = 0 then (if b = 0 then Real.sqrt r • (1 : A) else (Real.sqrt r)⁻¹ • x) else 0
  let D : Matrix (Fin 2) (Fin 2) A :=
    Matrix.diagonal fun a : Fin 2 ↦ if a = 0 then 0 else r • (1 : A) - r⁻¹ • (star x * x)
  have hdecomp : offDiagBlock r x = star U * U + D := by
    have hsqrt_ne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
    have hsqrt_sq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr_nonneg
    have hinv_sq : (Real.sqrt r)⁻¹ * (Real.sqrt r)⁻¹ = r⁻¹ := by rw [← mul_inv, hsqrt_sq]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [offDiagBlock, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.star_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Fin.isValue, U, D]
    · simp [star_smul, smul_smul, hsqrt_sq]
    · simp [star_smul, smul_smul, inv_mul_cancel₀ hsqrt_ne]
    · simp [star_smul, smul_smul, mul_inv_cancel₀ hsqrt_ne]
    · simp [star_smul, smul_smul, hinv_sq]
  rw [hdecomp]
  refine add_mem (star_mul_self_mem_sumOfHermitianSquares U)
    (diagonal_mem_sumOfHermitianSquares fun a ↦ ?_)
  fin_cases a
  · simp
  · simpa using hschur_mem

private noncomputable def offDiagSum {n A : Type*} [Fintype n] [DecidableEq n]
    [Ring A] [StarRing A] [Algebra ℝ A] (rOff : n × n → ℝ) (M : Matrix n n A) : Matrix n n A :=
  ∑ i : n, ∑ j ∈ Finset.univ.filter (fun j : n ↦ j ≠ i),
    ((2 : ℝ)⁻¹) • embedTwoByTwo i j (offDiagBlock (rOff (i, j)) (M i j))

private lemma offDiagSum_apply_eq {n A : Type*} [Fintype n] [DecidableEq n]
    [Ring A] [StarRing A] [Algebra ℝ A] (rOff : n × n → ℝ) (M : Matrix n n A) (i : n) :
    offDiagSum rOff M i i =
      (((2 : ℝ)⁻¹) *
        ((∑ j ∈ Finset.univ.filter (fun j : n ↦ j ≠ i), rOff (i, j)) +
          ∑ j ∈ Finset.univ.filter (fun j : n ↦ j ≠ i), rOff (j, i))) • (1 : A) := by
  simp only [offDiagSum, Matrix.sum_apply, Matrix.smul_apply]
  have hinner :
      ∀ a : n,
        ∑ b ∈ Finset.univ.filter (fun j : n ↦ j ≠ a),
            ((2 : ℝ)⁻¹) • embedTwoByTwo a b (offDiagBlock (rOff (a, b)) (M a b)) i i =
          if a = i then
            ∑ b ∈ Finset.univ.filter (fun j : n ↦ j ≠ i), ((2 : ℝ)⁻¹ * rOff (i, b)) • (1 : A)
          else
            ((2 : ℝ)⁻¹ * rOff (a, i)) • (1 : A) := by
    intro a
    by_cases hai : a = i
    · subst hai
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [embedTwoByTwo_apply_ii (Finset.mem_filter.mp hb).2.symm]
      simp [offDiagBlock, mul_smul]
    · simp only [hai, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · rw [embedTwoByTwo_apply_jj hai]
        simp [offDiagBlock, mul_smul]
      · intro b _ hbi
        rw [embedTwoByTwo_apply_of_ne (Or.inl ⟨Ne.symm hai, Ne.symm hbi⟩), smul_zero]
      · intro hi_not
        exact False.elim (hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Ne.symm hai⟩))
  simp_rw [hinner]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  have herase :
      (∑ a ∈ Finset.univ.erase i,
          if a = i then
            ∑ b ∈ Finset.univ.filter (fun j : n ↦ j ≠ i), ((2 : ℝ)⁻¹ * rOff (i, b)) • (1 : A)
          else
            ((2 : ℝ)⁻¹ * rOff (a, i)) • (1 : A)) =
        ∑ a ∈ Finset.univ.filter (fun j : n ↦ j ≠ i), ((2 : ℝ)⁻¹ * rOff (a, i)) • (1 : A) := by
    rw [Finset.filter_ne']
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    simp [(Finset.mem_erase.mp ha).1]
  rw [herase]
  simp only [mul_add, add_smul, Finset.mul_sum, Finset.sum_smul]

private lemma offDiagSum_apply_ne {n A : Type*} [Fintype n] [DecidableEq n]
    [Ring A] [StarRing A] [Algebra ℝ A] (rOff : n × n → ℝ) {M : Matrix n n A}
    (hsM : IsSelfAdjoint M) {i j : n} (hij : i ≠ j) :
    offDiagSum rOff M i j = M i j := by
  simp only [offDiagSum, Matrix.sum_apply, Matrix.smul_apply]
  have hinner :
      ∀ a : n,
        ∑ b ∈ Finset.univ.filter (fun k : n ↦ k ≠ a),
            ((2 : ℝ)⁻¹) • embedTwoByTwo a b (offDiagBlock (rOff (a, b)) (M a b)) i j =
          if a = i then ((2 : ℝ)⁻¹) • M i j
          else if a = j then ((2 : ℝ)⁻¹) • M i j
          else 0 := by
    intro a
    by_cases hai : a = i
    · subst hai
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single j]
      · rw [embedTwoByTwo_apply_ij hij]; simp [offDiagBlock]
      · intro b _ hbj
        rw [embedTwoByTwo_apply_of_ne (Or.inr ⟨hij.symm, Ne.symm hbj⟩), smul_zero]
      · intro hj_not
        exact False.elim (hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij.symm⟩))
    · by_cases haj : a = j
      · subst haj
        simp only [hai, ↓reduceIte]
        rw [Finset.sum_eq_single i]
        · rw [embedTwoByTwo_apply_ji hij.symm]
          have hstar_ji : star (M a i) = M i a := by
            simpa [Matrix.star_apply] using congr_fun (congr_fun hsM.star_eq i) a
          simp [offDiagBlock, hstar_ji]
        · intro b _ hbi
          rw [embedTwoByTwo_apply_of_ne (Or.inl ⟨hij, Ne.symm hbi⟩), smul_zero]
        · intro hi_not
          exact False.elim (hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩))
      · simp only [hai, haj, ↓reduceIte]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        by_cases hbi : b = i
        · subst hbi
          rw [embedTwoByTwo_apply_of_ne (Or.inr ⟨Ne.symm haj, hij.symm⟩), smul_zero]
        · rw [embedTwoByTwo_apply_of_ne (Or.inl ⟨Ne.symm hai, Ne.symm hbi⟩), smul_zero]
  simp_rw [hinner]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  simp only [hij.symm, ↓reduceIte]
  have hrest :
      (∑ a ∈ (Finset.univ.erase i).erase j,
          if a = i then ((2 : ℝ)⁻¹) • M i j
          else if a = j then ((2 : ℝ)⁻¹) • M i j
          else 0) = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have haj : a ≠ j := (Finset.mem_erase.mp ha).1
    have hai : a ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
    simp [hai, haj]
  rw [hrest, add_zero, ← add_smul]
  norm_num

/-- If `1` is an order unit in a real $*$-algebra `A`, then `1` is an order unit in
`Matrix n n A`. -/
theorem isOrderUnit_top_one_matrix_of_isOrderUnit_top_one {n A : Type*} [Fintype n] [DecidableEq n]
    [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    (hunit : IsOrderUnit (⊤ : Submodule ℝ A) 1) :
    IsOrderUnit (⊤ : Submodule ℝ (Matrix n n A)) 1 := by
  refine ⟨Submodule.mem_top, fun M _ hsM ↦ ?_⟩
  -- Step 1: bound each diagonal entry and each `2 × 2` off-diagonal block separately.
  have hdiag : ∀ i : n, ∃ r : ℝ, 0 ≤ r ∧ M i i + r • (1 : A) ∈ sumOfHermitianSquares A := by
    intro i
    have hsi : IsSelfAdjoint (M i i) := by
      change star (M i i) = M i i
      simpa [Matrix.star_apply] using congr_fun (congr_fun hsM.star_eq i) i
    exact hunit.exists_nonneg_smul_add_mem Submodule.mem_top hsi
  choose rDiag hrDiag_nonneg hrDiag_mem using hdiag
  choose rOff hrOff_nonneg hrOff_mem using
    fun p : n × n ↦ offDiagBlock_mem_sumOfHermitianSquares hunit (M p.1 p.2)
  let rTot : ℝ := (∑ i : n, rDiag i) + ∑ i : n, ∑ j : n, rOff (i, j)
  have hrTot_nonneg : 0 ≤ rTot :=
    add_nonneg (Finset.sum_nonneg fun i _ ↦ hrDiag_nonneg i)
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hrOff_nonneg (i, j))
  refine ⟨rTot, hrTot_nonneg, ?_⟩
  -- Step 2: check nonnegativity of remaining diagonal scalars after off-diagonal traces.
  let rem (i : n) : ℝ :=
    rTot - rDiag i -
      ((2 : ℝ)⁻¹) *
        ((∑ j ∈ Finset.univ.filter (fun j : n ↦ j ≠ i), rOff (i, j)) +
          ∑ j ∈ Finset.univ.filter (fun j : n ↦ j ≠ i), rOff (j, i))
  have hrem_nonneg : ∀ i : n, 0 ≤ rem i := by
    intro i
    have hdiag_le : rDiag i ≤ ∑ k : n, rDiag k :=
      Finset.single_le_sum (fun k _ ↦ hrDiag_nonneg k) (Finset.mem_univ i)
    have hrow_le :
        ∑ j ∈ Finset.univ.filter (fun j : n ↦ j ≠ i), rOff (i, j) ≤
          ∑ k : n, ∑ j : n, rOff (k, j) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun j _ _ ↦ hrOff_nonneg (i, j)).trans
        (Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ hrOff_nonneg (k, j))
          (Finset.mem_univ i))
    have hcol_le :
        ∑ j ∈ Finset.univ.filter (fun j : n ↦ j ≠ i), rOff (j, i) ≤
          ∑ k : n, ∑ j : n, rOff (k, j) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun j _ _ ↦ hrOff_nonneg (j, i)).trans
        (Finset.sum_le_sum fun j _ ↦
          Finset.single_le_sum (fun k _ ↦ hrOff_nonneg (j, k)) (Finset.mem_univ i))
    dsimp only [rem, rTot]
    linarith
  -- Step 3: decompose `M + rTot • 1` into diagonal, off-diagonal blocks, and remainder.
  have hM_eq :
      M + rTot • (1 : Matrix n n A) =
        Matrix.diagonal (fun i ↦ M i i + rDiag i • (1 : A)) + offDiagSum rOff M +
          Matrix.diagonal (fun i ↦ rem i • (1 : A)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        Matrix.diagonal_apply_eq, offDiagSum_apply_eq]
      dsimp only [rem]
      rw [sub_smul, sub_smul]
      abel
    · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero,
        add_zero, Matrix.diagonal_apply_ne _ hij, zero_add, offDiagSum_apply_ne rOff hsM hij]
  rw [hM_eq]
  refine add_mem (add_mem (diagonal_mem_sumOfHermitianSquares hrDiag_mem) ?_)
    (diagonal_mem_sumOfHermitianSquares fun i ↦
      smul_mem_sumOfHermitianSquares (hrem_nonneg i) one_mem_sumOfHermitianSquares)
  refine sum_mem fun i _ ↦ sum_mem fun j _ ↦ ?_
  exact smul_mem_sumOfHermitianSquares (by positivity)
    (embedTwoByTwo_mem_sumOfHermitianSquares i j (hrOff_mem (i, j)))

/-- The identity matrix `1` is an order unit in the full matrix real group $*$-algebra
`Matrix n n (MonoidAlgebra ℝ G)` (under `open scoped GroupStarAlgebra`). -/
theorem isOrderUnit_top_one_matrix_monoidAlgebra {n G : Type*} [Fintype n] [DecidableEq n]
    [Group G] :
    IsOrderUnit (⊤ : Submodule ℝ (Matrix n n (MonoidAlgebra ℝ G))) 1 :=
  isOrderUnit_top_one_matrix_of_isOrderUnit_top_one isOrderUnit_top_one_monoidAlgebra

end GroupStarAlgebraOrderUnit

/-! ### Concrete witnesses and sharpness on `ℝ` -/

section ConcreteReal

private lemma nonneg_of_mem_sumOfHermitianSquares_real {x : ℝ}
    (hx : x ∈ sumOfHermitianSquares ℝ) : 0 ≤ x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    rcases hy with ⟨a, rfl⟩
    simpa [star_trivial] using mul_self_nonneg a
  | zero => exact le_rfl
  | add _ _ _ _ hy hz => exact add_nonneg hy hz

/-- `1` is an order unit in `ℝ`. -/
theorem isOrderUnit_top_real_one : IsOrderUnit (⊤ : Submodule ℝ ℝ) 1 := by
  refine ⟨Submodule.mem_top, fun v _ _ ↦ ?_⟩
  refine ⟨|v|, abs_nonneg v, ?_⟩
  have hnonneg : 0 ≤ v + |v| := by
    have := neg_abs_le v
    linarith
  have hEq : v + |v| • (1 : ℝ) = star (Real.sqrt (v + |v|)) * Real.sqrt (v + |v|) := by
    simp [star_trivial, Real.mul_self_sqrt hnonneg]
  rw [hEq]
  exact star_mul_self_mem_sumOfHermitianSquares _

/-- `0` is not an order unit in `ℝ`. -/
theorem not_isOrderUnit_top_real_zero : ¬ IsOrderUnit (⊤ : Submodule ℝ ℝ) 0 := by
  intro h
  rcases h.2 (-1 : ℝ) Submodule.mem_top (IsSelfAdjoint.neg (IsSelfAdjoint.one ℝ)) with ⟨r, _, hmem⟩
  have h0 : 0 ≤ (-1 : ℝ) + r • (0 : ℝ) := nonneg_of_mem_sumOfHermitianSquares_real hmem
  rw [smul_zero, add_zero] at h0
  linarith

/-- `-1` is not an order unit in `ℝ`. -/
theorem not_isOrderUnit_top_real_neg_one : ¬ IsOrderUnit (⊤ : Submodule ℝ ℝ) (-1) := by
  intro h
  rcases h.2 (-1 : ℝ) Submodule.mem_top (IsSelfAdjoint.neg (IsSelfAdjoint.one ℝ)) with
    ⟨r, hr, hmem⟩
  have h0 : 0 ≤ (-1 : ℝ) + r • (-1 : ℝ) := nonneg_of_mem_sumOfHermitianSquares_real hmem
  simp only [smul_eq_mul] at h0
  linarith

end ConcreteReal

end StarAlgebra
