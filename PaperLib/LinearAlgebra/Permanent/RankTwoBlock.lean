/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.Permanent.CarlitzLevine
import PaperLib.LinearAlgebra.Permanent.KroneckerBounds
import TauCeti.LinearAlgebra.Matrix.Permanent.Basic

/-!
# Block-Repeated Permanents, Exact Low-Rank Identities, and the Rank-Two Conjecture

For a square matrix $T \in M_n(R)$, the $2 \times 2$ block-repeated matrix
$$
  B(T) = \begin{pmatrix} T & T \\ T & T \end{pmatrix} \in M_{n \oplus n}(R)
$$
is simultaneously permutation-equivalent to the Kronecker product $J_2 \otimes T$, where
$J_2 \in M_2(R)$ is the $2 \times 2$ all-ones matrix. While general permanents are combinatorially
intractable, permanents of matrices of rank at most two enjoy rich determinantal and algebraic
structure (cf. A. W. Marcus, *A determinantal identity for the permanent of a rank 2 matrix*,
Amer. Math. Monthly **129** (2022), no. 9, 865–871; R. A. Brualdi, *Permanent of the direct
product of matrices*, Pacific J. Math. **16** (1966), 471–482).

This module establishes:
1. Exact permanent formulas for rank-one outer products `vecMulVec u v` and their $2 \times 2$
   block repetitions over any commutative semiring, proving the exact identity
   $\mathrm{per}(B(T)) = \binom{2n}{n} \mathrm{per}(T)^2$ for every matrix $T$ of rank at most $1$
   over a field, together with the Kronecker-product identification
   $\mathrm{per}(B(T)) = \mathrm{per}(J_2 \otimes T)$ and Brualdi's lower bound
   $2^n \mathrm{per}(T)^2 \le \mathrm{per}(B(T))$ for nonnegative matrices.
2. The exact algebraic identity for $2 \times 2$ matrices over any commutative ring,
   $$
     \binom{4}{2} \mathrm{per}(T)^2 - \mathrm{per}\begin{pmatrix} T & T \\ T & T \end{pmatrix}
     = 2 \det(T)^2,
   $$
   together with the resulting universal inequality $\mathrm{per}(B(T)) \le 6\,\mathrm{per}(T)^2$
   and the characterization of equality by $\det(T) = 0$.
3. The canonical open conjecture `Matrix.RankTwoBlockPermanentConjecture` asserting
   $\mathrm{per}(B(T)) \le \binom{2n}{n} \mathrm{per}(T)^2$ for every real $n \times n$ matrix $T$
   of rank at most $2$, together with unconditional proofs of the base cases $n = 0, 1, 2$ under
   standard Lean axioms.
4. Sharpness of the rank threshold $\mathrm{rank}(T) \le 2$: an explicit $3 \times 3$ real matrix
   $T$ of rank $3$ satisfying $\binom{6}{3} \mathrm{per}(T)^2 = 20 < 24 = \mathrm{per}(B(T))$.

## Main declarations

* `Matrix.exists_vecMulVec_of_rank_le_one`: rank-at-most-one outer-product factorization over a
  field.
* `Matrix.permanent_vecMulVec`: $\mathrm{per}(u v^{\mathsf{T}}) = n! (\prod_i u_i)(\prod_j v_j)$.
* `Matrix.permanent_fromBlocks_eq_permanent_kronecker`:
  $\mathrm{per}(B(T)) = \mathrm{per}(J_2 \otimes T)$.
* `Matrix.two_pow_mul_permanent_sq_le_permanent_fromBlocks`:
  $2^n \mathrm{per}(T)^2 \le \mathrm{per}(B(T))$ for entrywise nonnegative $T$.
* `Matrix.permanent_fromBlocks_vecMulVec`,
  `Matrix.permanent_fromBlocks_eq_choose_mul_sq_of_rank_le_one`:
  $\mathrm{per}(B(T)) = \binom{2n}{n} \mathrm{per}(T)^2$ for outer products and matrices of rank
  at most $1$.
* `Matrix.choose_four_two_mul_permanent_sq_sub_fromBlocks_fin_two`,
  `Matrix.permanent_fromBlocks_le_choose_mul_sq_fin_two`,
  `Matrix.permanent_fromBlocks_eq_choose_mul_sq_fin_two_iff`,
  `Matrix.permanent_fromBlocks_lt_choose_mul_sq_fin_two_of_det_ne_zero`: exact $2 \times 2$
  identity $6\,\mathrm{per}(T)^2 - \mathrm{per}(B(T)) = 2 \det(T)^2$ and its inequality and
  equality consequences.
* `Matrix.RankTwoBlockPermanentConjectureAt`, `Matrix.RankTwoBlockPermanentConjecture`,
  `Matrix.RankTwoBlockPermanentConjecture.bound`: canonical statement and projection API of the
  rank-two block permanent conjecture.
* `Matrix.rankTwoBlockPermanentConjectureAt_zero`, `Matrix.rankTwoBlockPermanentConjectureAt_one`,
  `Matrix.rankTwoBlockPermanentConjectureAt_two`: unconditional proofs for $n = 0, 1, 2$.
* `Matrix.exists_rank_three_permanent_fromBlocks_gt`: rank-$3$ sharpness counterexample at
  $n = 3$.
-/

public section

namespace Matrix

open scoped Kronecker

/-! ### 1. Outer Products, Kronecker Identification, and Rank-At-Most-One Matrices -/

section OuterProductAndKronecker

private def finTwoProdEquivSum (n : ℕ) : Fin 2 × Fin n ≃ Fin n ⊕ Fin n where
  toFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  invFun s := Sum.elim (fun i ↦ (0, i)) (fun i ↦ (1, i)) s
  left_inv := fun ⟨a, i⟩ ↦ by fin_cases a <;> rfl
  right_inv := fun s ↦ by cases s <;> rfl

/-- Every matrix of rank at most `1` over a field factors as a single outer product
`vecMulVec u v`. -/
theorem exists_vecMulVec_of_rank_le_one {F m n : Type*} [Field F] [Finite n]
    {M : Matrix m n F} (hM : M.rank ≤ 1) :
    ∃ (u : m → F) (v : n → F), M = vecMulVec u v := by
  have := Fintype.ofFinite n
  obtain ⟨L, R', hLR⟩ := exists_eq_mul_of_rank_le M hM
  refine ⟨fun i ↦ L i 0, fun j ↦ R' 0 j, ?_⟩
  ext i j
  rw [hLR, Matrix.mul_apply, Fin.sum_univ_one, vecMulVec_apply]

/-- The permanent of an `n × n` outer product `vecMulVec u v` over any commutative semiring equals
`n! * (∏ i, u i) * (∏ j, v j)`. -/
theorem permanent_vecMulVec {R : Type*} [CommSemiring R] {n : ℕ} (u v : Fin n → R) :
    (vecMulVec u v).permanent = (n.factorial : R) * (∏ i, u i) * (∏ j, v j) := by
  let J : Matrix (Fin n) (Fin n) R := Matrix.of fun _ _ ↦ (1 : R)
  let A : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ v j * J i j
  have huv : vecMulVec u v = Matrix.of fun i j ↦ u i * A i j := by
    ext i j
    simp [A, J, vecMulVec_apply]
  rw [huv, permanent_mul_column, permanent_mul_row, permanent_allOnes]
  ring

/-- Reindexing rows and columns simultaneously identifies the permanent of the `2 × 2`
block-repeated matrix `fromBlocks T T T T` with the permanent of the Kronecker product
`J₂ ⊗ₖ T`, where `J₂` is the `2 × 2` all-ones matrix. -/
theorem permanent_fromBlocks_eq_permanent_kronecker {R : Type*} [CommSemiring R] {n : ℕ}
    (T : Matrix (Fin n) (Fin n) R) :
    (Matrix.fromBlocks T T T T).permanent =
      ((Matrix.of fun _ _ : Fin 2 ↦ (1 : R)) ⊗ₖ T).permanent := by
  let J₂ : Matrix (Fin 2) (Fin 2) R := Matrix.of fun _ _ ↦ (1 : R)
  let e : Fin 2 × Fin n ≃ Fin n ⊕ Fin n := finTwoProdEquivSum n
  have hre : (J₂ ⊗ₖ T).reindex e e = Matrix.fromBlocks T T T T := by
    ext r c
    cases r <;> cases c <;> simp [J₂, e, finTwoProdEquivSum]
  rw [← hre, permanent_reindex]

/-- For any entrywise nonnegative `n × n` matrix `T` over a linearly strict-ordered commutative
semiring, the `2 × 2` block repetition satisfies the lower bound
`2 ^ n * T.permanent ^ 2 ≤ (fromBlocks T T T T).permanent`. -/
theorem two_pow_mul_permanent_sq_le_permanent_fromBlocks {R : Type*} [CommSemiring R]
    [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ} {T : Matrix (Fin n) (Fin n) R}
    (hT : ∀ i j, 0 ≤ T i j) :
    (2 : R) ^ n * T.permanent ^ 2 ≤ (Matrix.fromBlocks T T T T).permanent := by
  let J₂ : Matrix (Fin 2) (Fin 2) R := Matrix.of fun _ _ ↦ (1 : R)
  have hJ : ∀ i j : Fin 2, 0 ≤ J₂ i j := fun _ _ ↦ zero_le_one
  have hperJ : J₂.permanent = 2 := by
    simpa [J₂] using permanent_allOnes R 2
  rw [permanent_fromBlocks_eq_permanent_kronecker, ← hperJ]
  exact pow_permanent_mul_pow_permanent_le_permanent_kronecker hJ hT

/-- For any outer product `vecMulVec u v` of size `n × n` over a commutative semiring, the
`2 × 2` block repetition satisfies
`per(fromBlocks (u vᵀ) (u vᵀ) (u vᵀ) (u vᵀ)) = ((2 * n).choose n) * per(u vᵀ) ^ 2`. -/
theorem permanent_fromBlocks_vecMulVec {R : Type*} [CommSemiring R] {n : ℕ} (u v : Fin n → R) :
    (Matrix.fromBlocks (vecMulVec u v) (vecMulVec u v)
      (vecMulVec u v) (vecMulVec u v)).permanent =
      (Nat.choose (2 * n) n : R) * (vecMulVec u v).permanent ^ 2 := by
  let B := Matrix.fromBlocks (vecMulVec u v) (vecMulVec u v) (vecMulVec u v) (vecMulVec u v)
  let u' : Fin (n + n) → R := fun i ↦ Sum.elim u u (finSumFinEquiv.symm i)
  let v' : Fin (n + n) → R := fun j ↦ Sum.elim v v (finSumFinEquiv.symm j)
  have hsub : ∀ r c : Fin n ⊕ Fin n, B r c = Sum.elim u u r * Sum.elim v v c := fun r c ↦ by
    cases r <;> cases c <;> rfl
  have hre : B.reindex finSumFinEquiv finSumFinEquiv = vecMulVec u' v' := by
    ext i j
    exact hsub (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
  have hprod_u : ∏ i : Fin (n + n), u' i = (∏ i : Fin n, u i) ^ 2 := by
    calc
      ∏ i : Fin (n + n), u' i
        = ∏ s : Fin n ⊕ Fin n, Sum.elim u u s :=
          Equiv.prod_comp finSumFinEquiv.symm (Sum.elim u u)
      _ = (∏ i : Fin n, u i) * (∏ i : Fin n, u i) := Fintype.prod_sum_type (Sum.elim u u)
      _ = (∏ i : Fin n, u i) ^ 2 := (sq _).symm
  have hprod_v : ∏ j : Fin (n + n), v' j = (∏ j : Fin n, v j) ^ 2 := by
    calc
      ∏ j : Fin (n + n), v' j
        = ∏ s : Fin n ⊕ Fin n, Sum.elim v v s :=
          Equiv.prod_comp finSumFinEquiv.symm (Sum.elim v v)
      _ = (∏ j : Fin n, v j) * (∏ j : Fin n, v j) := Fintype.prod_sum_type (Sum.elim v v)
      _ = (∏ j : Fin n, v j) ^ 2 := (sq _).symm
  have hchoose_nat : (2 * n).choose n * n.factorial * n.factorial = (n + n).factorial := by
    simpa [Nat.two_mul] using Nat.add_choose_mul_factorial_mul_factorial n n
  have hchoose :
      ((n + n).factorial : R) =
        (Nat.choose (2 * n) n : R) * (n.factorial : R) * (n.factorial : R) := by
    have hcast := congrArg (Nat.cast : ℕ → R) hchoose_nat.symm
    simpa only [Nat.cast_mul] using hcast
  calc
    B.permanent
      = (B.reindex finSumFinEquiv finSumFinEquiv).permanent :=
        (permanent_reindex finSumFinEquiv finSumFinEquiv B).symm
    _ = (vecMulVec u' v').permanent := by rw [hre]
    _ = ((n + n).factorial : R) * (∏ i, u' i) * (∏ j, v' j) := permanent_vecMulVec u' v'
    _ = (Nat.choose (2 * n) n : R) * (vecMulVec u v).permanent ^ 2 := by
        rw [hprod_u, hprod_v, hchoose, permanent_vecMulVec]
        ring

/-- Every `n × n` matrix `T` of rank at most `1` over a field satisfies the exact block-permanent
identity `(fromBlocks T T T T).permanent = ((2 * n).choose n) * T.permanent ^ 2`. -/
theorem permanent_fromBlocks_eq_choose_mul_sq_of_rank_le_one {F : Type*} [Field F] {n : ℕ}
    {T : Matrix (Fin n) (Fin n) F} (hT : T.rank ≤ 1) :
    (Matrix.fromBlocks T T T T).permanent = (Nat.choose (2 * n) n : F) * T.permanent ^ 2 := by
  obtain ⟨u, v, rfl⟩ := exists_vecMulVec_of_rank_le_one hT
  exact permanent_fromBlocks_vecMulVec u v

end OuterProductAndKronecker

/-! ### 2. Small-Order Row Expansions and the Exact `2 × 2` Identity -/

section FinTwoIdentity

private lemma permanent_succ_row_zero {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    A.permanent = ∑ j : Fin (n + 1), A 0 j * (A.submatrix Fin.succ j.succAbove).permanent := by
  rw [← Matrix.permanent_transpose A, Matrix.permanent_succ_column A.transpose 0]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Matrix.permanent_transpose]
  rfl

private lemma permanent_fin_one {R : Type*} [CommSemiring R] (A : Matrix (Fin 1) (Fin 1) R) :
    A.permanent = A 0 0 := by
  rw [permanent_succ_row_zero, Fin.sum_univ_one]
  simp [permanent_isEmpty]

private lemma permanent_fin_two {R : Type*} [CommSemiring R] (A : Matrix (Fin 2) (Fin 2) R) :
    A.permanent = A 0 0 * A 1 1 + A 0 1 * A 1 0 := by
  rw [permanent_succ_row_zero, Fin.sum_univ_two, permanent_fin_one, permanent_fin_one]
  rfl

private lemma permanent_fin_three {R : Type*} [CommSemiring R] (A : Matrix (Fin 3) (Fin 3) R) :
    A.permanent =
      A 0 0 * (A 1 1 * A 2 2 + A 1 2 * A 2 1) +
        A 0 1 * (A 1 0 * A 2 2 + A 1 2 * A 2 0) +
        A 0 2 * (A 1 0 * A 2 1 + A 1 1 * A 2 0) := by
  rw [permanent_succ_row_zero, Fin.sum_univ_three,
    permanent_fin_two, permanent_fin_two, permanent_fin_two]
  rfl

private lemma permanent_fin_four {R : Type*} [CommSemiring R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.permanent =
      A 0 0 *
          (A 1 1 * (A 2 2 * A 3 3 + A 2 3 * A 3 2) +
            A 1 2 * (A 2 1 * A 3 3 + A 2 3 * A 3 1) +
            A 1 3 * (A 2 1 * A 3 2 + A 2 2 * A 3 1)) +
        A 0 1 *
          (A 1 0 * (A 2 2 * A 3 3 + A 2 3 * A 3 2) +
            A 1 2 * (A 2 0 * A 3 3 + A 2 3 * A 3 0) +
            A 1 3 * (A 2 0 * A 3 2 + A 2 2 * A 3 0)) +
        A 0 2 *
          (A 1 0 * (A 2 1 * A 3 3 + A 2 3 * A 3 1) +
            A 1 1 * (A 2 0 * A 3 3 + A 2 3 * A 3 0) +
            A 1 3 * (A 2 0 * A 3 1 + A 2 1 * A 3 0)) +
        A 0 3 *
          (A 1 0 * (A 2 1 * A 3 2 + A 2 2 * A 3 1) +
            A 1 1 * (A 2 0 * A 3 2 + A 2 2 * A 3 0) +
            A 1 2 * (A 2 0 * A 3 1 + A 2 1 * A 3 0)) := by
  rw [permanent_succ_row_zero, Fin.sum_univ_four,
    permanent_fin_three, permanent_fin_three, permanent_fin_three, permanent_fin_three]
  rfl

private lemma permanent_fin_five {R : Type*} [CommSemiring R] (A : Matrix (Fin 5) (Fin 5) R) :
    A.permanent =
      A 0 0 * (A.submatrix Fin.succ (0 : Fin 5).succAbove).permanent +
        A 0 1 * (A.submatrix Fin.succ (1 : Fin 5).succAbove).permanent +
        A 0 2 * (A.submatrix Fin.succ (2 : Fin 5).succAbove).permanent +
        A 0 3 * (A.submatrix Fin.succ (3 : Fin 5).succAbove).permanent +
        A 0 4 * (A.submatrix Fin.succ (4 : Fin 5).succAbove).permanent := by
  rw [permanent_succ_row_zero, Fin.sum_univ_castSucc, Fin.sum_univ_four]
  rfl

private lemma permanent_fin_six {R : Type*} [CommSemiring R] (A : Matrix (Fin 6) (Fin 6) R) :
    A.permanent =
      A 0 0 * (A.submatrix Fin.succ (0 : Fin 6).succAbove).permanent +
        A 0 1 * (A.submatrix Fin.succ (1 : Fin 6).succAbove).permanent +
        A 0 2 * (A.submatrix Fin.succ (2 : Fin 6).succAbove).permanent +
        A 0 3 * (A.submatrix Fin.succ (3 : Fin 6).succAbove).permanent +
        A 0 4 * (A.submatrix Fin.succ (4 : Fin 6).succAbove).permanent +
        A 0 5 * (A.submatrix Fin.succ (5 : Fin 6).succAbove).permanent := by
  rw [permanent_succ_row_zero, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_four]
  rfl

/-- **Exact `2 × 2` block-permanent identity**: for every `2 × 2` matrix `T` over a commutative
ring `R`,
`(Nat.choose 4 2 : R) * T.permanent ^ 2 - (fromBlocks T T T T).permanent = 2 * T.det ^ 2`. -/
theorem choose_four_two_mul_permanent_sq_sub_fromBlocks_fin_two {R : Type*} [CommRing R]
    (T : Matrix (Fin 2) (Fin 2) R) :
    (Nat.choose 4 2 : R) * T.permanent ^ 2 - (Matrix.fromBlocks T T T T).permanent =
      2 * T.det ^ 2 := by
  let B4 : Matrix (Fin 4) (Fin 4) R :=
    Matrix.of fun i j ↦
      if i.val % 2 = 0 then (if j.val % 2 = 0 then T 0 0 else T 0 1)
      else (if j.val % 2 = 0 then T 1 0 else T 1 1)
  have hre : (Matrix.fromBlocks T T T T).reindex finSumFinEquiv finSumFinEquiv = B4 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hB4 : (Matrix.fromBlocks T T T T).permanent = B4.permanent := by
    rw [← permanent_reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks T T T T), hre]
  have hchoose : (Nat.choose 4 2 : R) = 6 := by
    rw [show Nat.choose 4 2 = 6 by decide]
    norm_num
  rw [hB4, hchoose, permanent_fin_two T, det_fin_two T, permanent_fin_four]
  dsimp [B4]
  ring

/-- Over any linearly strict-ordered commutative ring `R`, every `2 × 2` matrix `T` satisfies
`(fromBlocks T T T T).permanent ≤ (Nat.choose 4 2 : R) * T.permanent ^ 2`. -/
theorem permanent_fromBlocks_le_choose_mul_sq_fin_two {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (T : Matrix (Fin 2) (Fin 2) R) :
    (Matrix.fromBlocks T T T T).permanent ≤ (Nat.choose 4 2 : R) * T.permanent ^ 2 := by
  have hnonneg : 0 ≤ 2 * T.det ^ 2 := mul_nonneg zero_le_two (sq_nonneg T.det)
  rw [← choose_four_two_mul_permanent_sq_sub_fromBlocks_fin_two T] at hnonneg
  exact sub_nonneg.mp hnonneg

/-- Over an integral domain `R` with `2 ≠ 0`, a `2 × 2` matrix `T` attains equality in
`(fromBlocks T T T T).permanent = (Nat.choose 4 2 : R) * T.permanent ^ 2` if and only if
`T.det = 0`. -/
theorem permanent_fromBlocks_eq_choose_mul_sq_fin_two_iff {R : Type*} [CommRing R] [IsDomain R]
    [NeZero (2 : R)] (T : Matrix (Fin 2) (Fin 2) R) :
    (Matrix.fromBlocks T T T T).permanent = (Nat.choose 4 2 : R) * T.permanent ^ 2 ↔
      T.det = 0 := by
  rw [eq_comm, ← sub_eq_zero, choose_four_two_mul_permanent_sq_sub_fromBlocks_fin_two T,
    mul_eq_zero, or_iff_right (NeZero.ne (2 : R)), sq_eq_zero_iff]

/-- Over a linearly strict-ordered commutative ring `R`, any `2 × 2` matrix `T` with `T.det ≠ 0`
satisfies the strict inequality
`(fromBlocks T T T T).permanent < (Nat.choose 4 2 : R) * T.permanent ^ 2`. -/
theorem permanent_fromBlocks_lt_choose_mul_sq_fin_two_of_det_ne_zero {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] {T : Matrix (Fin 2) (Fin 2) R} (hdet : T.det ≠ 0) :
    (Matrix.fromBlocks T T T T).permanent < (Nat.choose 4 2 : R) * T.permanent ^ 2 := by
  have hpos : 0 < 2 * T.det ^ 2 := mul_pos zero_lt_two (sq_pos_of_ne_zero hdet)
  rw [← choose_four_two_mul_permanent_sq_sub_fromBlocks_fin_two T] at hpos
  exact sub_pos.mp hpos

end FinTwoIdentity

/-! ### 3. The Rank-Two Block Permanent Conjecture and Unconditional Base Cases -/

section ConjectureAndBaseCases

/-- Fixed-order form of the **Rank-Two Block Permanent Conjecture** at matrix order `n`: every
real `n × n` matrix `T` of rank at most `2` satisfies
`(fromBlocks T T T T).permanent ≤ ((2 * n).choose n) * T.permanent ^ 2`. -/
def RankTwoBlockPermanentConjectureAt (n : ℕ) : Prop :=
  ∀ T : Matrix (Fin n) (Fin n) ℝ,
    T.rank ≤ 2 →
      (Matrix.fromBlocks T T T T).permanent ≤ (Nat.choose (2 * n) n : ℝ) * T.permanent ^ 2

theorem rankTwoBlockPermanentConjectureAt_def (n : ℕ) :
    RankTwoBlockPermanentConjectureAt n =
      ∀ T : Matrix (Fin n) (Fin n) ℝ,
        T.rank ≤ 2 →
          (Matrix.fromBlocks T T T T).permanent ≤
            (Nat.choose (2 * n) n : ℝ) * T.permanent ^ 2 := by rfl

theorem rankTwoBlockPermanentConjectureAt_iff (n : ℕ) :
    RankTwoBlockPermanentConjectureAt n ↔
      ∀ T : Matrix (Fin n) (Fin n) ℝ,
        T.rank ≤ 2 →
          (Matrix.fromBlocks T T T T).permanent ≤
            (Nat.choose (2 * n) n : ℝ) * T.permanent ^ 2 := by rfl

/-- **The Rank-Two Block Permanent Conjecture**: for every `n : ℕ` and every real `n × n` matrix
`T` of rank at most `2`, the permanent of the `2 × 2` block repetition `fromBlocks T T T T` is at
most `((2 * n).choose n) * T.permanent ^ 2`. -/
def RankTwoBlockPermanentConjecture : Prop :=
  ∀ n : ℕ, RankTwoBlockPermanentConjectureAt n

theorem rankTwoBlockPermanentConjecture_def :
    RankTwoBlockPermanentConjecture = ∀ n : ℕ, RankTwoBlockPermanentConjectureAt n := by rfl

theorem rankTwoBlockPermanentConjecture_iff :
    RankTwoBlockPermanentConjecture ↔ ∀ n : ℕ, RankTwoBlockPermanentConjectureAt n := by rfl

/-- Elimination helper applying `RankTwoBlockPermanentConjecture` to any real `n × n` matrix `T`
of rank at most `2`. -/
theorem RankTwoBlockPermanentConjecture.bound {n : ℕ} (h : RankTwoBlockPermanentConjecture)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.rank ≤ 2) :
    (Matrix.fromBlocks T T T T).permanent ≤ (Nat.choose (2 * n) n : ℝ) * T.permanent ^ 2 :=
  (rankTwoBlockPermanentConjectureAt_iff n).mp (rankTwoBlockPermanentConjecture_iff.mp h n) T hT

/-- Unconditional proof of `RankTwoBlockPermanentConjectureAt 0`. -/
theorem rankTwoBlockPermanentConjectureAt_zero : RankTwoBlockPermanentConjectureAt 0 := by
  rw [rankTwoBlockPermanentConjectureAt_iff]
  intro T _
  simp [permanent_isEmpty]

/-- Unconditional proof of `RankTwoBlockPermanentConjectureAt 1`. -/
theorem rankTwoBlockPermanentConjectureAt_one : RankTwoBlockPermanentConjectureAt 1 := by
  rw [rankTwoBlockPermanentConjectureAt_iff]
  intro T _
  have hrank : T.rank ≤ 1 := by
    simpa using T.rank_le_width
  exact (permanent_fromBlocks_eq_choose_mul_sq_of_rank_le_one hrank).le

/-- Unconditional proof of `RankTwoBlockPermanentConjectureAt 2` via the exact `2 × 2` identity
`6 * T.permanent ^ 2 - (fromBlocks T T T T).permanent = 2 * T.det ^ 2`. -/
theorem rankTwoBlockPermanentConjectureAt_two : RankTwoBlockPermanentConjectureAt 2 := by
  rw [rankTwoBlockPermanentConjectureAt_iff]
  intro T _
  exact permanent_fromBlocks_le_choose_mul_sq_fin_two T

end ConjectureAndBaseCases

/-! ### 4. Sharpness of the Rank-At-Most-Two Hypothesis (`n = 3`) -/

section Sharpness

/-- **Sharpness of the rank-`≤ 2` condition**: there exists a real `3 × 3` matrix `T` of rank `3`
(with rows `(1, 1, 1)`, `(1, -1, 0)`, and `(1, 0, -1)`) satisfying `T.permanent = -1` and
`(fromBlocks T T T T).permanent = 24`, so
`((2 * 3).choose 3) * T.permanent ^ 2 = 20 < 24 = (fromBlocks T T T T).permanent`. -/
theorem exists_rank_three_permanent_fromBlocks_gt :
    ∃ T : Matrix (Fin 3) (Fin 3) ℝ,
      T.rank = 3 ∧
        (Nat.choose 6 3 : ℝ) * T.permanent ^ 2 < (Matrix.fromBlocks T T T T).permanent := by
  let T : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      if i.val = 0 then 1
      else if i.val = 1 then (if j.val = 0 then 1 else if j.val = 1 then -1 else 0)
      else (if j.val = 0 then 1 else if j.val = 2 then -1 else 0)
  let B6 : Matrix (Fin 6) (Fin 6) ℝ :=
    Matrix.of fun i j ↦
      if i.val % 3 = 0 then 1
      else if i.val % 3 = 1 then (if j.val % 3 = 0 then 1 else if j.val % 3 = 1 then -1 else 0)
      else (if j.val % 3 = 0 then 1 else if j.val % 3 = 2 then -1 else 0)
  have hdet : T.det ≠ 0 := by
    rw [det_fin_three]
    norm_num [T]
  have hrank : T.rank = 3 := by
    simpa using rank_of_det_ne_zero hdet
  have hperT : T.permanent = -1 := by
    rw [permanent_fin_three]
    norm_num [T]
  have hre : (Matrix.fromBlocks T T T T).reindex finSumFinEquiv finSumFinEquiv = B6 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hperB : (Matrix.fromBlocks T T T T).permanent = 24 := by
    rw [← permanent_reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks T T T T), hre,
      permanent_fin_six]
    simp only [permanent_fin_five, permanent_fin_four, submatrix_apply]
    norm_num [B6, Fin.succAbove, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
  refine ⟨T, hrank, ?_⟩
  rw [hperT, hperB, show Nat.choose 6 3 = 20 by decide]
  norm_num

end Sharpness

end Matrix
