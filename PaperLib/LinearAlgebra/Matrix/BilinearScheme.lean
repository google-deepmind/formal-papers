/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Bilinear Matrix Multiplication Schemes and Brent Trilinear Equations

This module develops integer-weighted rank-`r` bilinear matrix multiplication schemes
`Matrix.BilinearMulScheme m k n r` over arbitrary (possibly noncommutative) rings `R` without
change of basis, together with the Brent trilinear tensor equations characterizing universal
exactness, ternary weight predicates, naive unshared addition counts, and canonical witnesses for
standard matrix multiplication and Strassen's `2 × 2` rank-7 algorithm. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Matrix.BilinearMulScheme`: a rank-`r` bilinear scheme on `(m × k) × (k × n) → m × n` given
  by integer weight matrices `leftWeight`, `rightWeight`, and `outWeight`.
* `Matrix.BilinearMulScheme.evalLeft`, `Matrix.BilinearMulScheme.evalRight`,
  `Matrix.BilinearMulScheme.eval`: linear projections and bilinear product evaluation over any
  ring `R`, with `@[simp, grind =]` entry formulas and bilinearity lemmas.
* `Matrix.BilinearMulScheme.IsExact`: universal exactness across all associative rings.
* `Matrix.BilinearMulScheme.SatisfiesBrent`: the Brent Kronecker-delta trilinear tensor equations.
* `Matrix.BilinearMulScheme.IsTernary`, `Matrix.BilinearMulScheme.linearFormNaiveAddCost`,
  `Matrix.BilinearMulScheme.naiveAddCost`: ternary weight predicate (`{-1, 0, 1}`) and naive
  unshared binary addition count.
* `Matrix.BilinearMulScheme.standard`, `Matrix.BilinearMulScheme.strassen`: canonical exact
  ternary schemes for general `(m × k) × (k × n)` multiplication and Strassen's `2 × 2` rank-7
  multiplication.

## Main results

* `Matrix.BilinearMulScheme.isExact_of_satisfiesBrent`,
  `Matrix.BilinearMulScheme.satisfiesBrent_iff_isExact`: characterization of universal exactness
  across all associative rings via the Brent trilinear tensor equations.
* `Matrix.BilinearMulScheme.satisfiesBrent_standard`, `Matrix.BilinearMulScheme.isExact_standard`,
  `Matrix.BilinearMulScheme.isTernary_standard`: Brent exactness and ternarity of the schoolbook
  multiplication scheme.
* `Matrix.BilinearMulScheme.isExact_strassen`, `Matrix.BilinearMulScheme.satisfiesBrent_strassen`,
  `Matrix.BilinearMulScheme.isTernary_strassen`, `Matrix.BilinearMulScheme.naiveAddCost_strassen`:
  exactness, Brent equations, ternarity, and naive addition count `18` for Strassen's scheme.

## References

* D. A. Bini and V. Ya. Pan, *Polynomial and Matrix Computations*, Progress in Theoretical
  Computer Science, Birkhäuser, Boston, 1994, `doi:10.1007/978-1-4612-0265-3`,
  `ISBN 9781461266860`.
* R. P. Brent, *Error analysis of algorithms for matrix multiplication and triangular decomposition
  using Winograd's identity*, Numerische Mathematik **16** (1970), 145–156,
  `doi:10.1007/bf02308867`.
* V. Strassen, *Gaussian elimination is not optimal*, Numerische Mathematik **13** (1969),
  354–356, `doi:10.1007/bf02165411`.
* Joshua Stapleton, *A 60-Addition, Rank-23 Scheme for Exact 3x3 Matrix Multiplication*,
  arXiv:2508.03857 (2025) (source licensed under CC BY 4.0).

## Tags

matrix multiplication, bilinear scheme, Brent equations, Strassen algorithm, bilinear complexity
-/

public section

namespace Matrix

/-- An integer-weighted rank-`r` bilinear scheme for multiplying `m × k` and `k × n` matrices in
the standard entry basis, computing
`C i j = ∑ l : Fin r, outWeight l i j • (evalLeft A l * evalRight B l)`. -/
@[ext]
structure BilinearMulScheme (m k n : Type*) (r : ℕ) where
  /-- Left-factor integer weights selecting linear combinations of entries of `A`. -/
  leftWeight : Fin r → Matrix m k ℤ
  /-- Right-factor integer weights selecting linear combinations of entries of `B`. -/
  rightWeight : Fin r → Matrix k n ℤ
  /-- Output integer weights recombining the `r` bilinear products into entries of `C`. -/
  outWeight : Fin r → Matrix m n ℤ

namespace BilinearMulScheme

section EvalLeft

variable {m k n : Type*} [Fintype m] [Fintype k] {r : ℕ}

/-- The `l`-th left scalar linear combination of entries of `A : Matrix m k R`. -/
@[expose]
def evalLeft (S : BilinearMulScheme m k n r) {R : Type*} [AddCommGroup R] (A : Matrix m k R)
    (l : Fin r) : R :=
  ∑ i : m, ∑ p : k, S.leftWeight l i p • A i p

/-- Definitional unfolding of `evalLeft`. -/
theorem evalLeft_def (S : BilinearMulScheme m k n r) {R : Type*} [AddCommGroup R]
    (A : Matrix m k R) (l : Fin r) :
    S.evalLeft A l = ∑ i : m, ∑ p : k, S.leftWeight l i p • A i p :=
  rfl

/-- Evaluating `evalLeft` on the zero matrix yields `0`. -/
@[simp, grind =]
theorem evalLeft_zero (S : BilinearMulScheme m k n r) (R : Type*) [AddCommGroup R] (l : Fin r) :
    S.evalLeft (0 : Matrix m k R) l = 0 := by
  simp [evalLeft_def]

/-- `evalLeft` distributes over matrix addition. -/
@[simp, grind =]
theorem evalLeft_add (S : BilinearMulScheme m k n r) {R : Type*} [AddCommGroup R]
    (A₁ A₂ : Matrix m k R) (l : Fin r) :
    S.evalLeft (A₁ + A₂) l = S.evalLeft A₁ l + S.evalLeft A₂ l := by
  simp [evalLeft_def, smul_add, Finset.sum_add_distrib]

/-- `evalLeft` commutes with matrix negation. -/
@[simp, grind =]
theorem evalLeft_neg (S : BilinearMulScheme m k n r) {R : Type*} [AddCommGroup R]
    (A : Matrix m k R) (l : Fin r) :
    S.evalLeft (-A) l = -S.evalLeft A l := by
  simp [evalLeft_def, Finset.sum_neg_distrib]

end EvalLeft

section EvalRight

variable {m k n : Type*} [Fintype k] [Fintype n] {r : ℕ}

/-- The `l`-th right scalar linear combination of entries of `B : Matrix k n R`. -/
@[expose]
def evalRight (S : BilinearMulScheme m k n r) {R : Type*} [AddCommGroup R] (B : Matrix k n R)
    (l : Fin r) : R :=
  ∑ p : k, ∑ j : n, S.rightWeight l p j • B p j

/-- Definitional unfolding of `evalRight`. -/
theorem evalRight_def (S : BilinearMulScheme m k n r) {R : Type*} [AddCommGroup R]
    (B : Matrix k n R) (l : Fin r) :
    S.evalRight B l = ∑ p : k, ∑ j : n, S.rightWeight l p j • B p j :=
  rfl

/-- Evaluating `evalRight` on the zero matrix yields `0`. -/
@[simp, grind =]
theorem evalRight_zero (S : BilinearMulScheme m k n r) (R : Type*) [AddCommGroup R] (l : Fin r) :
    S.evalRight (0 : Matrix k n R) l = 0 := by
  simp [evalRight_def]

/-- `evalRight` distributes over matrix addition. -/
@[simp, grind =]
theorem evalRight_add (S : BilinearMulScheme m k n r) {R : Type*} [AddCommGroup R]
    (B₁ B₂ : Matrix k n R) (l : Fin r) :
    S.evalRight (B₁ + B₂) l = S.evalRight B₁ l + S.evalRight B₂ l := by
  simp [evalRight_def, smul_add, Finset.sum_add_distrib]

/-- `evalRight` commutes with matrix negation. -/
@[simp, grind =]
theorem evalRight_neg (S : BilinearMulScheme m k n r) {R : Type*} [AddCommGroup R]
    (B : Matrix k n R) (l : Fin r) :
    S.evalRight (-B) l = -S.evalRight B l := by
  simp [evalRight_def, Finset.sum_neg_distrib]

end EvalRight

section Eval

variable {m k n : Type*} [Fintype m] [Fintype k] [Fintype n] {r : ℕ}

/-- The `m × n` matrix produced by evaluating the rank-`r` bilinear scheme `S` on `A` and `B`
over an arbitrary (possibly noncommutative) ring `R`. -/
@[expose]
def eval (S : BilinearMulScheme m k n r) {R : Type*} [Ring R] (A : Matrix m k R)
    (B : Matrix k n R) : Matrix m n R :=
  Matrix.of fun i j ↦ ∑ l : Fin r, S.outWeight l i j • (S.evalLeft A l * S.evalRight B l)

/-- Definitional unfolding of `eval`. -/
theorem eval_def (S : BilinearMulScheme m k n r) {R : Type*} [Ring R] (A : Matrix m k R)
    (B : Matrix k n R) :
    S.eval A B =
      Matrix.of fun i j ↦ ∑ l : Fin r, S.outWeight l i j • (S.evalLeft A l * S.evalRight B l) :=
  rfl

/-- Entrywise formula for `eval`. -/
@[simp, grind =]
theorem eval_apply (S : BilinearMulScheme m k n r) {R : Type*} [Ring R] (A : Matrix m k R)
    (B : Matrix k n R) (i : m) (j : n) :
    S.eval A B i j = ∑ l : Fin r, S.outWeight l i j • (S.evalLeft A l * S.evalRight B l) :=
  rfl

/-- Evaluating `eval` with zero left factor yields the zero matrix. -/
@[simp, grind =]
theorem eval_zero_left (S : BilinearMulScheme m k n r) {R : Type*} [Ring R] (B : Matrix k n R) :
    S.eval (0 : Matrix m k R) B = 0 := by
  ext i j
  simp

/-- Evaluating `eval` with zero right factor yields the zero matrix. -/
@[simp, grind =]
theorem eval_zero_right (S : BilinearMulScheme m k n r) {R : Type*} [Ring R] (A : Matrix m k R) :
    S.eval A (0 : Matrix k n R) = 0 := by
  ext i j
  simp

/-- `eval` distributes over matrix addition in the left argument. -/
@[simp, grind =]
theorem eval_add_left (S : BilinearMulScheme m k n r) {R : Type*} [Ring R]
    (A₁ A₂ : Matrix m k R) (B : Matrix k n R) :
    S.eval (A₁ + A₂) B = S.eval A₁ B + S.eval A₂ B := by
  ext i j
  simp [add_mul, smul_add, Finset.sum_add_distrib]

/-- `eval` distributes over matrix addition in the right argument. -/
@[simp, grind =]
theorem eval_add_right (S : BilinearMulScheme m k n r) {R : Type*} [Ring R]
    (A : Matrix m k R) (B₁ B₂ : Matrix k n R) :
    S.eval A (B₁ + B₂) = S.eval A B₁ + S.eval A B₂ := by
  ext i j
  simp [mul_add, smul_add, Finset.sum_add_distrib]

end Eval

section Brent

variable {m k n : Type*} [Fintype m] [Fintype k] [Fintype n] {r : ℕ}

/-- A bilinear scheme `S` is exact in universe `u` if `S.eval A B = A * B` for every associative
ring `R : Type u` and all matrices `A : Matrix m k R`, `B : Matrix k n R`. -/
@[expose]
def IsExact (S : BilinearMulScheme m k n r) : Prop :=
  ∀ (R : Type*) [Ring R] (A : Matrix m k R) (B : Matrix k n R), S.eval A B = A * B

/-- The Brent trilinear tensor equations: for every output index `(i, j)` and input indices
`(a, b)` and `(c, d)`, the trilinear contraction of `outWeight`, `leftWeight`, and `rightWeight`
equals `1` if `i = a ∧ b = c ∧ d = j` and `0` otherwise. -/
@[expose]
def SatisfiesBrent (S : BilinearMulScheme m k n r) : Prop :=
  ∀ (i a : m) (b c : k) (j d : n),
    (∑ l : Fin r, S.outWeight l i j * S.leftWeight l a b * S.rightWeight l c d) =
      by classical exact if i = a ∧ b = c ∧ d = j then 1 else 0

private lemma sum_zsmul {ι : Type*} {R : Type*} [AddCommGroup R]
    (s : Finset ι) (g : ι → ℤ) (x : R) :
    ∑ l ∈ s, g l • x = (∑ l ∈ s, g l) • x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert l s hls ih => rw [Finset.sum_insert hls, Finset.sum_insert hls, ih, add_smul]

private lemma eval_apply_expanded (S : BilinearMulScheme m k n r) {R : Type*} [Ring R]
    (A : Matrix m k R) (B : Matrix k n R) (i : m) (j : n) :
    S.eval A B i j =
      ∑ a : m, ∑ b : k, ∑ c : k, ∑ d : n,
        (∑ l : Fin r, S.outWeight l i j * S.leftWeight l a b * S.rightWeight l c d) •
          (A a b * B c d) := by
  have hl (l : Fin r) :
      S.outWeight l i j • (S.evalLeft A l * S.evalRight B l) =
        ∑ a : m, ∑ b : k, ∑ c : k, ∑ d : n,
          (S.outWeight l i j * S.leftWeight l a b * S.rightWeight l c d) • (A a b * B c d) := by
    rw [evalLeft_def, evalRight_def, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, mul_smul, mul_smul]
  rw [eval_apply, Finset.sum_congr rfl fun l _ ↦ hl l, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  exact sum_zsmul Finset.univ _ _

/-- Any bilinear scheme satisfying the Brent trilinear equations computes exact matrix products
over every associative ring `R` (without requiring commutativity of `R`). -/
theorem isExact_of_satisfiesBrent {S : BilinearMulScheme m k n r} (h : S.SatisfiesBrent) :
    S.IsExact := by
  classical
  intro R _ A B
  ext i j
  rw [eval_apply_expanded, Matrix.mul_apply]
  have h1 (a : m) (b c : k) (d : n) :
      (∑ l : Fin r, S.outWeight l i j * S.leftWeight l a b * S.rightWeight l c d) •
        (A a b * B c d) =
      if i = a ∧ b = c ∧ d = j then A a b * B c d else 0 := by
    rw [h i a b c j d]
    split_ifs
    · exact one_smul _ _
    · exact zero_smul _ _
  simp only [h1]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp only [true_and]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
    · simp
    · intro c _ hcb
      simp [Ne.symm hcb]
  · intro a _ hai
    simp [Ne.symm hai]

/-- Matrix unit in `Matrix p q (ULift ℤ)` with `⟨1⟩` at `(a, b)` and `0` elsewhere. -/
@[expose]
noncomputable def basisMat {p q : Type*} (a : p) (b : q) : Matrix p q (ULift ℤ) :=
  Matrix.of fun i j ↦ by
    classical
    exact if i = a ∧ j = b then ⟨1⟩ else 0

omit [Fintype n] in
private lemma evalLeft_basisMat (S : BilinearMulScheme m k n r) (a : m) (b : k) (l : Fin r) :
    S.evalLeft (basisMat a b) l = (⟨S.leftWeight l a b⟩ : ULift ℤ) := by
  classical
  rw [evalLeft_def]
  simp only [basisMat, Matrix.of_apply, zsmul_eq_mul]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
    · simp only [and_self, ↓reduceIte]
      ext
      simp
    · intro p _ hpb
      simp [hpb]
  · intro i' _ hia
    simp [hia]

omit [Fintype m] in
private lemma evalRight_basisMat (S : BilinearMulScheme m k n r) (c : k) (d : n) (l : Fin r) :
    S.evalRight (basisMat c d) l = (⟨S.rightWeight l c d⟩ : ULift ℤ) := by
  classical
  rw [evalRight_def]
  simp only [basisMat, Matrix.of_apply, zsmul_eq_mul]
  rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ c)]
  · rw [Finset.sum_eq_single_of_mem d (Finset.mem_univ d)]
    · simp only [and_self, ↓reduceIte]
      ext
      simp
    · intro j' _ hjd
      simp [hjd]
  · intro p _ hpc
    simp [hpc]

private lemma sum_uLift_mk_down (s : Finset (Fin r)) (f : Fin r → ℤ) :
    (∑ l ∈ s, (⟨f l⟩ : ULift ℤ)).down = ∑ l ∈ s, f l := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert l s hls ih =>
    rw [Finset.sum_insert hls, Finset.sum_insert hls]
    exact congrArg (f l + ·) ih

/-- Universal exactness across associative rings is equivalent to the Brent trilinear tensor
equations. -/
theorem satisfiesBrent_iff_isExact (S : BilinearMulScheme m k n r) :
    S.SatisfiesBrent ↔ S.IsExact := by
  classical
  refine ⟨isExact_of_satisfiesBrent, fun h i a b c j d ↦ ?_⟩
  have hZ := congrFun (congrFun (h (ULift ℤ) (basisMat a b) (basisMat c d)) i) j
  rw [eval_apply, Matrix.mul_apply] at hZ
  have hRHS :
      (∑ x : k, basisMat a b i x * basisMat c d x j) =
      (if i = a ∧ b = c ∧ d = j then (⟨1⟩ : ULift ℤ) else 0) := by
    simp only [basisMat, Matrix.of_apply]
    by_cases hia : i = a
    · subst hia
      rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
      · by_cases hbc : b = c <;> by_cases hdj : d = j
        · subst hbc; subst hdj; ext; simp
        · have hjd : j ≠ d := fun hEq ↦ hdj hEq.symm
          simp [hbc, hdj, hjd]
        · simp [hbc, hdj]
        · simp [hbc, hdj]
      · intro x _ hxb
        simp [hxb]
    · simp [hia]
  have hLHS :
      (∑ l : Fin r,
        S.outWeight l i j • (S.evalLeft (basisMat a b) l * S.evalRight (basisMat c d) l)) =
      ∑ l : Fin r, (⟨S.outWeight l i j * S.leftWeight l a b * S.rightWeight l c d⟩ : ULift ℤ) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [evalLeft_basisMat, evalRight_basisMat]
    ext
    simp [mul_assoc]
  rw [hLHS, hRHS] at hZ
  have hVal := congrArg ULift.down hZ
  rw [sum_uLift_mk_down Finset.univ] at hVal
  by_cases hcond : i = a ∧ b = c ∧ d = j <;> simpa [hcond] using hVal

end Brent

section TernaryAndCost

variable {m k n : Type*} [Fintype m] [Fintype k] [Fintype n] {r : ℕ}

/-- All entries of `leftWeight`, `rightWeight`, and `outWeight` belong to the ternary alphabet
`{-1, 0, 1}`. -/
@[expose]
def IsTernary (S : BilinearMulScheme m k n r) : Prop :=
  (∀ l i p, S.leftWeight l i p ∈ ({-1, 0, 1} : Set ℤ)) ∧
  (∀ l p j, S.rightWeight l p j ∈ ({-1, 0, 1} : Set ℤ)) ∧
  (∀ l i j, S.outWeight l i j ∈ ({-1, 0, 1} : Set ℤ))

/-- Naive binary addition/subtraction cost of evaluating a single linear form with integer
coefficients `f : ι → ℤ` without common-subexpression sharing: `nnz - 1` when `nnz ≥ 1` and `0`
otherwise. -/
@[expose]
def linearFormNaiveAddCost {ι : Type*} [Fintype ι] (f : ι → ℤ) : ℕ :=
  (Finset.univ.filter fun x ↦ f x ≠ 0).card - 1

/-- Total naive unshared binary addition/subtraction count across all `r` left linear forms, `r`
right linear forms, and `|m| * |n|` output linear forms. -/
@[expose]
def naiveAddCost (S : BilinearMulScheme m k n r) : ℕ :=
  (∑ l : Fin r, linearFormNaiveAddCost fun p : m × k ↦ S.leftWeight l p.1 p.2) +
  (∑ l : Fin r, linearFormNaiveAddCost fun p : k × n ↦ S.rightWeight l p.1 p.2) +
  (∑ i : m, ∑ j : n, linearFormNaiveAddCost fun l : Fin r ↦ S.outWeight l i j)

end TernaryAndCost

section Examples

/-- Canonical equivalence indexing `Fin (m * k * n)` by triples `((i, b), j)`. -/
@[expose]
def finProdEquiv (m k n : ℕ) : Fin (m * k * n) ≃ (Fin m × Fin k) × Fin n :=
  (finProdFinEquiv (m := m * k) (n := n)).symm.trans
    ((finProdFinEquiv (m := m) (n := k)).symm.prodCongr (Equiv.refl (Fin n)))

/-- Integer matrix unit with `1` at `(a, b)` and `0` elsewhere. -/
@[expose]
def elemMatrix {p q : ℕ} (a : Fin p) (b : Fin q) : Matrix (Fin p) (Fin q) ℤ :=
  Matrix.of fun i j ↦ if i = a ∧ j = b then 1 else 0

/-- The standard schoolbook bilinear scheme for `(m × k) × (k × n)` matrix multiplication using
`m * k * n` scalar multiplications. -/
@[expose]
def standard (m k n : ℕ) : BilinearMulScheme (Fin m) (Fin k) (Fin n) (m * k * n) where
  leftWeight l :=
    let idx := finProdEquiv m k n l
    elemMatrix idx.1.1 idx.1.2
  rightWeight l :=
    let idx := finProdEquiv m k n l
    elemMatrix idx.1.2 idx.2
  outWeight l :=
    let idx := finProdEquiv m k n l
    elemMatrix idx.1.1 idx.2

/-- The standard schoolbook scheme satisfies the Brent trilinear equations. -/
theorem satisfiesBrent_standard (m k n : ℕ) : (standard m k n).SatisfiesBrent := by
  intro i a b c j d
  simp only [standard, elemMatrix, Matrix.of_apply]
  have hsum := Equiv.sum_comp (finProdEquiv m k n) fun idx : (Fin m × Fin k) × Fin n ↦
    (if i = idx.1.1 ∧ j = idx.2 then (1 : ℤ) else 0) *
      (if a = idx.1.1 ∧ b = idx.1.2 then 1 else 0) *
      (if c = idx.1.2 ∧ d = idx.2 then 1 else 0)
  rw [hsum, Finset.sum_eq_single_of_mem ((i, b), j) (Finset.mem_univ _)]
  · by_cases hia : i = a <;> by_cases hbc : b = c <;> by_cases hdj : d = j <;>
      simp [hia, hbc, hdj, eq_comm]
  · intro idx _ hne
    by_cases h1 : i = idx.1.1 ∧ j = idx.2
    · have h2 : b ≠ idx.1.2 := by
        intro hb
        apply hne
        ext <;> simp [h1.1, h1.2, hb]
      simp [h2]
    · simp [h1]

/-- The standard schoolbook scheme is exact over every associative ring. -/
theorem isExact_standard (m k n : ℕ) : (standard m k n).IsExact :=
  isExact_of_satisfiesBrent (satisfiesBrent_standard m k n)

/-- The standard schoolbook scheme uses only ternary weights `{-1, 0, 1}`. -/
theorem isTernary_standard (m k n : ℕ) : (standard m k n).IsTernary := by
  refine ⟨?_, ?_, ?_⟩ <;> intro l x y <;> simp only [standard, elemMatrix, Matrix.of_apply] <;>
    split_ifs <;> simp

/-- Left factor weight matrices for Strassen's `2 × 2` rank-7 multiplication scheme. -/
@[expose]
def strassenLeft : Fin 7 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => Matrix.of fun i j ↦ if (i, j) = (0, 0) ∨ (i, j) = (1, 1) then 1 else 0
  | 1 => Matrix.of fun i j ↦ if (i, j) = (1, 0) ∨ (i, j) = (1, 1) then 1 else 0
  | 2 => Matrix.of fun i j ↦ if (i, j) = (0, 0) then 1 else 0
  | 3 => Matrix.of fun i j ↦ if (i, j) = (1, 1) then 1 else 0
  | 4 => Matrix.of fun i j ↦ if (i, j) = (0, 0) ∨ (i, j) = (0, 1) then 1 else 0
  | 5 => Matrix.of fun i j ↦ if (i, j) = (1, 0) then 1 else if (i, j) = (0, 0) then -1 else 0
  | 6 => Matrix.of fun i j ↦ if (i, j) = (0, 1) then 1 else if (i, j) = (1, 1) then -1 else 0

/-- Right factor weight matrices for Strassen's `2 × 2` rank-7 multiplication scheme. -/
@[expose]
def strassenRight : Fin 7 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => Matrix.of fun i j ↦ if (i, j) = (0, 0) ∨ (i, j) = (1, 1) then 1 else 0
  | 1 => Matrix.of fun i j ↦ if (i, j) = (0, 0) then 1 else 0
  | 2 => Matrix.of fun i j ↦ if (i, j) = (0, 1) then 1 else if (i, j) = (1, 1) then -1 else 0
  | 3 => Matrix.of fun i j ↦ if (i, j) = (1, 0) then 1 else if (i, j) = (0, 0) then -1 else 0
  | 4 => Matrix.of fun i j ↦ if (i, j) = (1, 1) then 1 else 0
  | 5 => Matrix.of fun i j ↦ if (i, j) = (0, 0) ∨ (i, j) = (0, 1) then 1 else 0
  | 6 => Matrix.of fun i j ↦ if (i, j) = (1, 0) ∨ (i, j) = (1, 1) then 1 else 0

/-- Output recombination weight matrices for Strassen's `2 × 2` rank-7 multiplication scheme. -/
@[expose]
def strassenOut : Fin 7 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => Matrix.of fun i j ↦ if (i, j) = (0, 0) ∨ (i, j) = (1, 1) then 1 else 0
  | 1 => Matrix.of fun i j ↦ if (i, j) = (1, 0) then 1 else if (i, j) = (1, 1) then -1 else 0
  | 2 => Matrix.of fun i j ↦ if (i, j) = (0, 1) ∨ (i, j) = (1, 1) then 1 else 0
  | 3 => Matrix.of fun i j ↦ if (i, j) = (0, 0) ∨ (i, j) = (1, 0) then 1 else 0
  | 4 => Matrix.of fun i j ↦ if (i, j) = (0, 1) then 1 else if (i, j) = (0, 0) then -1 else 0
  | 5 => Matrix.of fun i j ↦ if (i, j) = (1, 1) then 1 else 0
  | 6 => Matrix.of fun i j ↦ if (i, j) = (0, 0) then 1 else 0

/-- Strassen's rank-7 bilinear scheme for `2 × 2` matrix multiplication over arbitrary
noncommutative rings. -/
@[expose]
def strassen : BilinearMulScheme (Fin 2) (Fin 2) (Fin 2) 7 where
  leftWeight := strassenLeft
  rightWeight := strassenRight
  outWeight := strassenOut

/-- Strassen's `2 × 2` rank-7 scheme is exact over every associative ring. -/
theorem isExact_strassen : strassen.IsExact := by
  intro R _ A B
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [eval_apply, evalLeft_def, evalRight_def, Fin.sum_univ_succ,
      Fin.sum_univ_zero, Matrix.mul_apply] <;>
    dsimp [strassen, strassenLeft, strassenRight, strassenOut] <;>
    simp only [one_smul, neg_smul, zero_smul, add_zero, zero_add, neg_add_rev,
      mul_add, add_mul, mul_neg, neg_mul] <;>
    abel

/-- Strassen's `2 × 2` rank-7 scheme satisfies the Brent trilinear equations. -/
theorem satisfiesBrent_strassen : strassen.SatisfiesBrent :=
  (satisfiesBrent_iff_isExact.{0, 0, 0, 0} strassen).mpr isExact_strassen.{0}

/-- Strassen's `2 × 2` rank-7 scheme uses only ternary weights `{-1, 0, 1}`. -/
theorem isTernary_strassen : strassen.IsTernary := by
  refine ⟨?_, ?_, ?_⟩ <;> intro l x y <;> fin_cases l <;> fin_cases x <;> fin_cases y <;> decide

/-- Strassen's `2 × 2` rank-7 scheme has naive unshared addition cost `18`. -/
theorem naiveAddCost_strassen : strassen.naiveAddCost = 18 := by
  decide

end Examples

end BilinearMulScheme

end Matrix
