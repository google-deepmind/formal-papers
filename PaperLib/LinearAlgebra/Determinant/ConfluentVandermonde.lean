/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Confluent (Hermite / Enriched) Vandermonde Matrices and Full Row Rank

This module develops confluent (Hermite / enriched) Vandermonde matrices over commutative
semirings and establishes their full-row-rank, kernel-dimension, row-independence, and square
determinant criteria over characteristic-zero fields:

1. **Confluent Vandermonde matrices and coefficient-polynomial evaluation**
   (`Matrix.confluentVandermondeBlock`, `Matrix.confluentVandermondeFin`):
   for dimensions `d h : ℕ`, multiplicity bounds `s : Fin h → ℕ`, and evaluation nodes
   `a : Fin h → R`, the matrix `Matrix.confluentVandermondeBlock d s a` has rows indexed by the
   dependent sum `(ℓ : Fin h) × Fin (s ℓ + 1)` and columns indexed by `Fin d`, with entry
   `((Polynomial.derivative^[k.val]) (Polynomial.X ^ j.val)).eval (a ℓ)`. Over any commutative
   semiring, this equals `(Nat.descFactorial j.val k.val : R) * a ℓ ^ (j.val - k.val)` uniformly
   for all `j` and `k` (`Matrix.confluentVandermondeBlock_apply_eq_descFactorial`), and left
   multiplication of a coefficient vector `c : Fin d → R` evaluates the `k`-th iterated derivative
   of `((Polynomial.degreeLTEquiv R d).symm c : R[X])` at `a ℓ`
   (`Matrix.confluentVandermondeBlock_mulVec_apply`). Reindexing rows along the canonical
   prefix-sum equivalence `finSigmaFinEquiv` produces the flattened
   `Fin (∑ ℓ, (s ℓ + 1)) × Fin d` matrix `Matrix.confluentVandermondeFin d s a`.
2. **Derivative-root multiplicity criterion in characteristic zero**
   (`Matrix.forall_eval_iterate_derivative_eq_zero_iff_pow_dvd`):
   over any field `K` of characteristic zero, `∀ k : Fin (m + 1), (derivative^[k.1] P).eval x = 0`
   holds if and only if `(X - C x) ^ (m + 1) ∣ P`.
3. **Kernel, rank, row independence, and square invertibility**
   (`Matrix.mem_ker_mulVecLin_confluentVandermondeBlock_iff`,
   `Matrix.finrank_ker_mulVecLin_confluentVandermondeBlock`,
   `Matrix.rank_confluentVandermondeBlock`, `Matrix.rank_confluentVandermondeFin`,
   `Matrix.mulVec_surjective_confluentVandermondeBlock`,
   `Matrix.linearIndependent_row_confluentVandermondeBlock`,
   `Matrix.det_confluentVandermondeFin_ne_zero`):
   when `K` is a characteristic-zero field, `a : Fin h → K` is injective, and
   `∑ ℓ : Fin h, (s ℓ + 1) ≤ d`, the kernel of `confluentVandermondeBlock d s a` consists
   precisely of coefficient vectors whose polynomial
   `((Polynomial.degreeLTEquiv K d).symm c : K[X])` is divisible by
   `∏ ℓ : Fin h, (X - C (a ℓ)) ^ (s ℓ + 1)`. Constructing a linear isomorphism from that kernel to
   polynomials of degree strictly less than `d - ∑ ℓ, (s ℓ + 1)` gives exact kernel dimension
   `d - ∑ ℓ, (s ℓ + 1)` and hence full row rank `∑ ℓ, (s ℓ + 1)` (as well as surjectivity of
   `mulVec`, linear independence of rows, and nonvanishing determinant when
   `∑ ℓ, (s ℓ + 1) = d`).
4. **Non-vacuity and sharpness witnesses**:
   a positive `3 × 3` witness over `ℚ` (`h = 2`, `s = ![1, 0]`, `a = ![0, 1]`, `d = 3`) with
   determinant `1 ≠ 0` and rank `3`, a non-injective node counterexample over `ℚ` (`h = 2`,
   `s = ![0, 0]`, `a = ![1, 1]`, `d = 2`) with rank `1 < 2`, and a characteristic-`2` counterexample
   over `ZMod 2` (`h = 1`, `s = ![2]`, `a = ![0]`, `d = 3`) whose third row vanishes identically so
   rank is `< 3`.

## Main declarations

* `Matrix.confluentVandermondeBlock`, `Matrix.confluentVandermondeBlock_def`,
  `Matrix.confluentVandermondeBlock_apply`,
  `Matrix.confluentVandermondeBlock_apply_eq_descFactorial`,
  `Matrix.confluentVandermondeBlock_map`,
  `Matrix.confluentVandermondeFin`, `Matrix.confluentVandermondeFin_def`,
  `Matrix.confluentVandermondeFin_apply`, `Matrix.confluentVandermondeFin_map`
* `Matrix.confluentVandermondeBlock_mulVec_apply`,
  `Matrix.confluentVandermondeFin_mulVec_apply`
* `Matrix.forall_eval_iterate_derivative_eq_zero_iff_pow_dvd`
* `Matrix.mem_ker_mulVecLin_confluentVandermondeBlock_iff`,
  `Matrix.finrank_ker_mulVecLin_confluentVandermondeBlock`,
  `Matrix.rank_confluentVandermondeBlock`, `Matrix.rank_confluentVandermondeFin`,
  `Matrix.mulVec_surjective_confluentVandermondeBlock`,
  `Matrix.mulVec_surjective_confluentVandermondeFin`,
  `Matrix.linearIndependent_row_confluentVandermondeBlock`,
  `Matrix.linearIndependent_row_confluentVandermondeFin`,
  `Matrix.det_confluentVandermondeFin_ne_zero`, `Matrix.isUnit_confluentVandermondeFin`
* `Matrix.confluentVandermondeFin_witness_rat`, `Matrix.confluentVandermondeFin_dup_node_rat`,
  `Matrix.confluentVandermondeFin_char_two_counterexample`

## References

* Riccardo Camerlo, Carla Massaza, *Reducibility by polynomial functions*, arXiv:2301.12771
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial

namespace Matrix

/-! ### 1. Confluent Vandermonde matrices and prefix-sum row reindexing -/

section Defs

variable {R : Type*}

/-- The block-indexed confluent (Hermite / enriched) Vandermonde matrix associated with `d`
columns, `h` nodes `a : Fin h → R`, and derivative orders `0, …, s ℓ` at each node `ℓ : Fin h`.
Its `(⟨ℓ, k⟩, j)`-entry is the evaluation of the `k`-th derivative of `X ^ j` at `a ℓ`. -/
noncomputable def confluentVandermondeBlock [CommSemiring R] (d : ℕ) {h : ℕ} (s : Fin h → ℕ)
    (a : Fin h → R) : Matrix ((ℓ : Fin h) × Fin (s ℓ + 1)) (Fin d) R :=
  Matrix.of fun p j ↦ ((Polynomial.derivative^[p.2.val]) (Polynomial.X ^ j.val : R[X])).eval (a p.1)

/-- Definitional unfolding of `Matrix.confluentVandermondeBlock`. -/
theorem confluentVandermondeBlock_def [CommSemiring R] (d : ℕ) {h : ℕ} (s : Fin h → ℕ)
    (a : Fin h → R) :
    confluentVandermondeBlock d s a =
      Matrix.of fun p j ↦
        ((Polynomial.derivative^[p.2.val]) (Polynomial.X ^ j.val : R[X])).eval (a p.1) := rfl

/-- Entrywise evaluation of `Matrix.confluentVandermondeBlock`. -/
@[simp, grind =]
theorem confluentVandermondeBlock_apply [CommSemiring R] (d : ℕ) {h : ℕ} (s : Fin h → ℕ)
    (a : Fin h → R) (ℓ : Fin h) (k : Fin (s ℓ + 1)) (j : Fin d) :
    confluentVandermondeBlock d s a ⟨ℓ, k⟩ j =
      ((Polynomial.derivative^[k.val]) (Polynomial.X ^ j.val : R[X])).eval (a ℓ) := rfl

/-- Uniform closed-form entry formula for `Matrix.confluentVandermondeBlock`:
the `(⟨ℓ, k⟩, j)`-entry equals `(Nat.descFactorial j.1 k.1 : R) * a ℓ ^ (j.1 - k.1)`
for all `j` and `k` (vanishing automatically when `j.1 < k.1` via `Nat.descFactorial`). -/
theorem confluentVandermondeBlock_apply_eq_descFactorial [CommSemiring R] (d : ℕ) {h : ℕ}
    (s : Fin h → ℕ) (a : Fin h → R) (ℓ : Fin h) (k : Fin (s ℓ + 1)) (j : Fin d) :
    confluentVandermondeBlock d s a ⟨ℓ, k⟩ j =
      (Nat.descFactorial j.val k.val : R) * a ℓ ^ (j.val - k.val) := by
  rw [confluentVandermondeBlock_apply, Polynomial.iterate_derivative_X_pow_eq_C_mul,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

/-- Ring-homomorphism naturality for `Matrix.confluentVandermondeBlock`. -/
theorem confluentVandermondeBlock_map {S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (d : ℕ) {h : ℕ} (s : Fin h → ℕ) (a : Fin h → R) :
    (confluentVandermondeBlock d s a).map φ = confluentVandermondeBlock d s (φ ∘ a) := by
  ext ⟨ℓ, k⟩ j
  rw [Matrix.map_apply, confluentVandermondeBlock_apply_eq_descFactorial,
    confluentVandermondeBlock_apply_eq_descFactorial, map_mul, map_natCast, map_pow,
    Function.comp_apply]

/-- The `Fin`-indexed confluent (enriched) Vandermonde matrix with `∑ ℓ, (s ℓ + 1)` rows and
`d` columns, obtained from `Matrix.confluentVandermondeBlock` via `finSigmaFinEquiv`. -/
noncomputable def confluentVandermondeFin [CommSemiring R] (d : ℕ) {h : ℕ} (s : Fin h → ℕ)
    (a : Fin h → R) : Matrix (Fin (∑ ℓ : Fin h, (s ℓ + 1))) (Fin d) R :=
  (confluentVandermondeBlock d s a).submatrix finSigmaFinEquiv.symm id

/-- Definitional unfolding of `Matrix.confluentVandermondeFin`. -/
theorem confluentVandermondeFin_def [CommSemiring R] (d : ℕ) {h : ℕ} (s : Fin h → ℕ)
    (a : Fin h → R) :
    confluentVandermondeFin d s a =
      (confluentVandermondeBlock d s a).submatrix finSigmaFinEquiv.symm id := rfl

/-- Entrywise evaluation of `Matrix.confluentVandermondeFin` at a block index `⟨ℓ, k⟩`. -/
@[simp, grind =]
theorem confluentVandermondeFin_apply [CommSemiring R] (d : ℕ) {h : ℕ} (s : Fin h → ℕ)
    (a : Fin h → R) (ℓ : Fin h) (k : Fin (s ℓ + 1)) (j : Fin d) :
    confluentVandermondeFin d s a (finSigmaFinEquiv ⟨ℓ, k⟩) j =
      confluentVandermondeBlock d s a ⟨ℓ, k⟩ j := by
  simp [confluentVandermondeFin_def]

/-- Ring-homomorphism naturality for `Matrix.confluentVandermondeFin`. -/
theorem confluentVandermondeFin_map {S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (d : ℕ) {h : ℕ} (s : Fin h → ℕ) (a : Fin h → R) :
    (confluentVandermondeFin d s a).map φ = confluentVandermondeFin d s (φ ∘ a) := by
  ext i j
  rw [Matrix.map_apply, confluentVandermondeFin_def, confluentVandermondeFin_def,
    Matrix.submatrix_apply, Matrix.submatrix_apply, id_eq]
  obtain ⟨⟨ℓ, k⟩, hk⟩ := (finSigmaFinEquiv (n := fun ℓ ↦ s ℓ + 1)).surjective i
  rw [← hk, Equiv.symm_apply_apply, confluentVandermondeBlock_apply_eq_descFactorial,
    confluentVandermondeBlock_apply_eq_descFactorial, map_mul, map_natCast, map_pow,
    Function.comp_apply]

end Defs

/-! ### 2. Coefficient polynomials and matrix-vector evaluation -/

section PolyEval

variable {R : Type*} [CommSemiring R]

/-- Core evaluation identity: multiplying `Matrix.confluentVandermondeBlock d s a` by a
coefficient vector `c : Fin d → R` evaluates
`(derivative^[k.1] ((Polynomial.degreeLTEquiv R d).symm c : R[X])).eval (a ℓ)` on row `⟨ℓ, k⟩`. -/
theorem confluentVandermondeBlock_mulVec_apply (d : ℕ) {h : ℕ} (s : Fin h → ℕ) (a : Fin h → R)
    (c : Fin d → R) (ℓ : Fin h) (k : Fin (s ℓ + 1)) :
    ((confluentVandermondeBlock d s a).mulVec c) ⟨ℓ, k⟩ =
      ((Polynomial.derivative^[k.val])
        ((Polynomial.degreeLTEquiv R d).symm c : R[X])).eval (a ℓ) := by
  have hpoly : ((Polynomial.degreeLTEquiv R d).symm c : R[X]) =
      ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ j.val := by
    change ∑ j : Fin d, Polynomial.monomial j.val (c j) = _
    simp_rw [Polynomial.C_mul_X_pow_eq_monomial]
  rw [hpoly, Polynomial.iterate_derivative_sum]
  simp_rw [Polynomial.iterate_derivative_C_mul]
  rw [Polynomial.eval_finsetSum]
  dsimp [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm]

/-- Flattened evaluation identity for `Matrix.confluentVandermondeFin`. -/
theorem confluentVandermondeFin_mulVec_apply (d : ℕ) {h : ℕ} (s : Fin h → ℕ) (a : Fin h → R)
    (c : Fin d → R) (ℓ : Fin h) (k : Fin (s ℓ + 1)) :
    ((confluentVandermondeFin d s a).mulVec c) (finSigmaFinEquiv ⟨ℓ, k⟩) =
      ((Polynomial.derivative^[k.val])
        ((Polynomial.degreeLTEquiv R d).symm c : R[X])).eval (a ℓ) := by
  rw [← confluentVandermondeBlock_mulVec_apply d s a c ℓ k]
  simp only [Matrix.mulVec, dotProduct, confluentVandermondeFin_apply]

end PolyEval

/-! ### 3. Derivative-root divisibility in characteristic zero -/

section RootMultiplicity

/-- Over a characteristic-zero field `K`, a polynomial `P : K[X]` is divisible by
`(X - C x) ^ (m + 1)` if and only if `P` and its first `m` iterated derivatives vanish at `x`. -/
theorem forall_eval_iterate_derivative_eq_zero_iff_pow_dvd {K : Type*} [Field K] [CharZero K]
    (P : K[X]) (x : K) (m : ℕ) :
    (∀ k : Fin (m + 1), ((Polynomial.derivative^[k.val]) P).eval x = 0) ↔
      (Polynomial.X - Polynomial.C x) ^ (m + 1) ∣ P := by
  by_cases hP : P = 0
  · subst hP
    simp
  · rw [← Polynomial.le_rootMultiplicity_iff hP, ← Nat.lt_iff_add_one_le,
      Polynomial.lt_rootMultiplicity_iff_isRoot_iterate_derivative hP]
    constructor
    · intro h k hk
      exact h ⟨k, Nat.lt_succ_of_le hk⟩
    · intro h ⟨k, hk⟩
      exact h k (Nat.lt_succ_iff.mp hk)

end RootMultiplicity

/-! ### 4. Kernel, rank, row independence, and square nonsingularity -/

section RankAndNonsingularity

section Helpers

variable {K : Type*} [Field K]

private lemma monic_prod_X_sub_C_pow {h : ℕ} (s : Fin h → ℕ) (a : Fin h → K) :
    (∏ ℓ : Fin h, (Polynomial.X - Polynomial.C (a ℓ)) ^ (s ℓ + 1)).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun ℓ _ ↦ (Polynomial.monic_X_sub_C (a ℓ)).pow (s ℓ + 1)

private lemma natDegree_prod_X_sub_C_pow {h : ℕ} (s : Fin h → ℕ) (a : Fin h → K) :
    (∏ ℓ : Fin h, (Polynomial.X - Polynomial.C (a ℓ)) ^ (s ℓ + 1)).natDegree =
      ∑ ℓ : Fin h, (s ℓ + 1) := by
  rw [Polynomial.natDegree_prod_of_monic _ _ fun ℓ _ ↦ (Polynomial.monic_X_sub_C (a ℓ)).pow _]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]

private lemma prod_X_sub_C_pow_mul_mem_degreeLT {d h : ℕ} {s : Fin h → ℕ} {a : Fin h → K}
    (hsd : ∑ ℓ : Fin h, (s ℓ + 1) ≤ d) {q : K[X]}
    (hq : q ∈ Polynomial.degreeLT K (d - ∑ ℓ : Fin h, (s ℓ + 1))) :
    (∏ ℓ : Fin h, (Polynomial.X - Polynomial.C (a ℓ)) ^ (s ℓ + 1)) * q ∈
      Polynomial.degreeLT K d := by
  set Q := ∏ ℓ : Fin h, (Polynomial.X - Polynomial.C (a ℓ)) ^ (s ℓ + 1)
  rw [Polynomial.mem_degreeLT] at hq ⊢
  calc
    (Q * q).degree ≤ Q.degree + q.degree := Polynomial.degree_mul_le _ _
    _ = (Q.natDegree : WithBot ℕ) + q.degree := by
        rw [Polynomial.degree_eq_natDegree (monic_prod_X_sub_C_pow s a).ne_zero]
    _ < (Q.natDegree : WithBot ℕ) + ((d - ∑ ℓ : Fin h, (s ℓ + 1) : ℕ) : WithBot ℕ) :=
        WithBot.add_lt_add_left (WithBot.coe_ne_bot) hq
    _ = (d : WithBot ℕ) := by
        norm_cast
        rw [natDegree_prod_X_sub_C_pow, Nat.add_sub_cancel' hsd]

end Helpers

variable {K : Type*} [Field K] [CharZero K]

/-- Kernel characterization for `Matrix.confluentVandermondeBlock`: when `a : Fin h → K` is
injective, `c` lies in `LinearMap.ker (confluentVandermondeBlock d s a).mulVecLin` if and only if
`∏ ℓ : Fin h, (X - C (a ℓ)) ^ (s ℓ + 1)` divides `((Polynomial.degreeLTEquiv K d).symm c : K[X])`.
-/
theorem mem_ker_mulVecLin_confluentVandermondeBlock_iff {d h : ℕ} {s : Fin h → ℕ} {a : Fin h → K}
    (ha : Function.Injective a) (c : Fin d → K) :
    c ∈ LinearMap.ker (confluentVandermondeBlock d s a).mulVecLin ↔
      (∏ ℓ : Fin h, (Polynomial.X - Polynomial.C (a ℓ)) ^ (s ℓ + 1)) ∣
        ((Polynomial.degreeLTEquiv K d).symm c : K[X]) := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have hmul :
      (confluentVandermondeBlock d s a).mulVec c = 0 ↔
        ∀ ℓ : Fin h, ∀ k : Fin (s ℓ + 1),
          ((Polynomial.derivative^[k.val])
            ((Polynomial.degreeLTEquiv K d).symm c : K[X])).eval (a ℓ) = 0 := by
    constructor
    · intro h0 ℓ k
      rw [← confluentVandermondeBlock_mulVec_apply d s a c ℓ k, h0, Pi.zero_apply]
    · intro h0
      ext ⟨ℓ, k⟩
      rw [confluentVandermondeBlock_mulVec_apply, Pi.zero_apply]
      exact h0 ℓ k
  rw [hmul]
  simp_rw [forall_eval_iterate_derivative_eq_zero_iff_pow_dvd]
  constructor
  · intro hdvd
    refine Fintype.prod_dvd_of_coprime ?_ hdvd
    intro ℓ₁ ℓ₂ hne
    exact (Polynomial.pairwise_coprime_X_sub_C ha hne).pow
  · intro hprod ℓ
    exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ ℓ)).trans hprod

/-- Kernel dimension of `Matrix.confluentVandermondeBlock d s a`: under `Function.Injective a` and
`∑ ℓ : Fin h, (s ℓ + 1) ≤ d`,
`Module.finrank K (LinearMap.ker (confluentVandermondeBlock d s a).mulVecLin) = d - ∑ ℓ, (s ℓ + 1)`.
-/
theorem finrank_ker_mulVecLin_confluentVandermondeBlock {d h : ℕ} {s : Fin h → ℕ} {a : Fin h → K}
    (ha : Function.Injective a) (hsd : ∑ ℓ : Fin h, (s ℓ + 1) ≤ d) :
    Module.finrank K (LinearMap.ker (confluentVandermondeBlock d s a).mulVecLin) =
      d - ∑ ℓ : Fin h, (s ℓ + 1) := by
  set Q : K[X] := ∏ ℓ : Fin h, (Polynomial.X - Polynomial.C (a ℓ)) ^ (s ℓ + 1)
  have hQ_monic : Q.Monic := monic_prod_X_sub_C_pow s a
  have hQ_ne : Q ≠ 0 := hQ_monic.ne_zero
  have hQ_deg : Q.natDegree = ∑ ℓ : Fin h, (s ℓ + 1) := natDegree_prod_X_sub_C_pow s a
  have hdiv_mem : ∀ c : Fin d → K,
      c ∈ LinearMap.ker (confluentVandermondeBlock d s a).mulVecLin →
        ((Polynomial.degreeLTEquiv K d).symm c : K[X]) /ₘ Q ∈
          Polynomial.degreeLT K (d - ∑ ℓ : Fin h, (s ℓ + 1)) := by
    intro c hc
    rw [Polynomial.mem_degreeLT]
    set P : K[X] := ((Polynomial.degreeLTEquiv K d).symm c : K[X])
    have hdvd : Q ∣ P :=
      (mem_ker_mulVecLin_confluentVandermondeBlock_iff ha c).mp hc
    have hrem : P %ₘ Q = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hQ_monic).mpr hdvd
    have hmul : Q * (P /ₘ Q) = P := by
      have hadd := Polynomial.modByMonic_add_div P Q
      rwa [hrem, zero_add] at hadd
    by_cases hq0 : P /ₘ Q = 0
    · rw [hq0, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · have hdeg_pc : P.degree < (d : WithBot ℕ) :=
        Polynomial.mem_degreeLT.mp ((Polynomial.degreeLTEquiv K d).symm c).property
      have hdeg_mul : P.degree = Q.degree + (P /ₘ Q).degree := by
        conv_lhs => rw [← hmul]
        rw [mul_comm]
        exact (hQ_monic.degree_mul).trans (add_comm _ _)
      rw [hdeg_mul, Polynomial.degree_eq_natDegree hQ_ne, hQ_deg,
        Polynomial.degree_eq_natDegree hq0, ← Nat.cast_add, Nat.cast_lt] at hdeg_pc
      rw [Polynomial.degree_eq_natDegree hq0, Nat.cast_lt]
      omega
  have hinv_mem : ∀ q : Polynomial.degreeLT K (d - ∑ ℓ : Fin h, (s ℓ + 1)),
      Polynomial.degreeLTEquiv K d
          ⟨Q * q.val, prod_X_sub_C_pow_mul_mem_degreeLT hsd q.property⟩ ∈
        LinearMap.ker (confluentVandermondeBlock d s a).mulVecLin := by
    intro q
    rw [mem_ker_mulVecLin_confluentVandermondeBlock_iff ha, LinearEquiv.symm_apply_apply]
    exact dvd_mul_right Q q.val
  let e : LinearMap.ker (confluentVandermondeBlock d s a).mulVecLin ≃ₗ[K]
      Polynomial.degreeLT K (d - ∑ ℓ : Fin h, (s ℓ + 1)) :=
    { toFun := fun c ↦
        ⟨((Polynomial.degreeLTEquiv K d).symm c.val : K[X]) /ₘ Q, hdiv_mem c.val c.property⟩
      map_add' := fun c₁ c₂ ↦ by
        ext1
        change ((Polynomial.degreeLTEquiv K d).symm (c₁.val + c₂.val) : K[X]) /ₘ Q =
          ((Polynomial.degreeLTEquiv K d).symm c₁.val : K[X]) /ₘ Q +
            ((Polynomial.degreeLTEquiv K d).symm c₂.val : K[X]) /ₘ Q
        rw [map_add, Submodule.coe_add, Polynomial.add_divByMonic]
      map_smul' := fun r c ↦ by
        ext1
        change ((Polynomial.degreeLTEquiv K d).symm (r • c.val) : K[X]) /ₘ Q =
          r • (((Polynomial.degreeLTEquiv K d).symm c.val : K[X]) /ₘ Q)
        rw [map_smul, SetLike.val_smul, Polynomial.smul_divByMonic]
      invFun := fun q ↦
        ⟨Polynomial.degreeLTEquiv K d
            ⟨Q * q.val, prod_X_sub_C_pow_mul_mem_degreeLT hsd q.property⟩,
          hinv_mem q⟩
      left_inv := fun ⟨c, hc⟩ ↦ by
        ext1
        have hdvd : Q ∣ ((Polynomial.degreeLTEquiv K d).symm c : K[X]) :=
          (mem_ker_mulVecLin_confluentVandermondeBlock_iff ha c).mp hc
        have hrem : ((Polynomial.degreeLTEquiv K d).symm c : K[X]) %ₘ Q = 0 :=
          (Polynomial.modByMonic_eq_zero_iff_dvd hQ_monic).mpr hdvd
        have hmul : Q * (((Polynomial.degreeLTEquiv K d).symm c : K[X]) /ₘ Q) =
            ((Polynomial.degreeLTEquiv K d).symm c : K[X]) := by
          have hadd := Polynomial.modByMonic_add_div
            ((Polynomial.degreeLTEquiv K d).symm c : K[X]) Q
          rwa [hrem, zero_add] at hadd
        have hsub :
            (⟨Q * (((Polynomial.degreeLTEquiv K d).symm c : K[X]) /ₘ Q),
              prod_X_sub_C_pow_mul_mem_degreeLT hsd (hdiv_mem c hc)⟩ :
              Polynomial.degreeLT K d) = (Polynomial.degreeLTEquiv K d).symm c := by
          ext1
          exact hmul
        change Polynomial.degreeLTEquiv K d _ = c
        rw [hsub, LinearEquiv.apply_symm_apply]
      right_inv := fun ⟨q, hq⟩ ↦ by
        ext1
        change ((Polynomial.degreeLTEquiv K d).symm
          (Polynomial.degreeLTEquiv K d
            ⟨Q * q, prod_X_sub_C_pow_mul_mem_degreeLT hsd hq⟩) : K[X]) /ₘ Q = q
        rw [LinearEquiv.symm_apply_apply]
        exact Polynomial.mul_divByMonic_cancel_left q hQ_monic }
  rw [e.finrank_eq, Module.finrank_eq_card_basis (Polynomial.degreeLT.basis K _), Fintype.card_fin]

/-- **Main Theorem (Full Row Rank of Confluent Vandermonde Matrix)**:
for `a : Fin h → K` injective and `∑ ℓ : Fin h, (s ℓ + 1) ≤ d` over a characteristic-zero
field `K`, the rank of `Matrix.confluentVandermondeBlock d s a` equals `∑ ℓ : Fin h, (s ℓ + 1)`.
-/
theorem rank_confluentVandermondeBlock {d h : ℕ} {s : Fin h → ℕ} {a : Fin h → K}
    (ha : Function.Injective a) (hsd : ∑ ℓ : Fin h, (s ℓ + 1) ≤ d) :
    (confluentVandermondeBlock d s a).rank = ∑ ℓ : Fin h, (s ℓ + 1) := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (confluentVandermondeBlock d s a).mulVecLin
  rw [Module.finrank_fin_fun, finrank_ker_mulVecLin_confluentVandermondeBlock ha hsd] at hrk
  rw [← Matrix.finrank_range_mulVecLin]
  omega

/-- Full row rank for the flattened `Fin`-indexed confluent Vandermonde matrix
`Matrix.confluentVandermondeFin`. -/
theorem rank_confluentVandermondeFin {d h : ℕ} {s : Fin h → ℕ} {a : Fin h → K}
    (ha : Function.Injective a) (hsd : ∑ ℓ : Fin h, (s ℓ + 1) ≤ d) :
    (confluentVandermondeFin d s a).rank = ∑ ℓ : Fin h, (s ℓ + 1) := by
  rw [confluentVandermondeFin_def]
  change ((confluentVandermondeBlock d s a).submatrix
    finSigmaFinEquiv.symm (Equiv.refl (Fin d))).rank = _
  rw [Matrix.rank_submatrix, rank_confluentVandermondeBlock ha hsd]

/-- Surjectivity of `mulVec` for `Matrix.confluentVandermondeBlock` (generalized Hermite
interpolation existence). -/
theorem mulVec_surjective_confluentVandermondeBlock {d h : ℕ} {s : Fin h → ℕ} {a : Fin h → K}
    (ha : Function.Injective a) (hsd : ∑ ℓ : Fin h, (s ℓ + 1) ≤ d) :
    Function.Surjective (confluentVandermondeBlock d s a).mulVec := by
  rw [Matrix.mulVec_surjective_iff_rank_eq_card, rank_confluentVandermondeBlock ha hsd,
    Fintype.card_sigma]
  simp [Fintype.card_fin]

/-- Surjectivity of `mulVec` for `Matrix.confluentVandermondeFin`. -/
theorem mulVec_surjective_confluentVandermondeFin {d h : ℕ} {s : Fin h → ℕ} {a : Fin h → K}
    (ha : Function.Injective a) (hsd : ∑ ℓ : Fin h, (s ℓ + 1) ≤ d) :
    Function.Surjective (confluentVandermondeFin d s a).mulVec := by
  rw [Matrix.mulVec_surjective_iff_rank_eq_card, rank_confluentVandermondeFin ha hsd,
    Fintype.card_fin]

/-- Linear independence of the rows of `Matrix.confluentVandermondeBlock`. -/
theorem linearIndependent_row_confluentVandermondeBlock {d h : ℕ} {s : Fin h → ℕ} {a : Fin h → K}
    (ha : Function.Injective a) (hsd : ∑ ℓ : Fin h, (s ℓ + 1) ≤ d) :
    LinearIndependent K (confluentVandermondeBlock d s a).row := by
  rw [← Matrix.vecMul_injective_iff, ← Matrix.rank_eq_card_iff_vecMul_injective,
    rank_confluentVandermondeBlock ha hsd, Fintype.card_sigma]
  simp [Fintype.card_fin]

/-- Linear independence of the rows of `Matrix.confluentVandermondeFin`. -/
theorem linearIndependent_row_confluentVandermondeFin {d h : ℕ} {s : Fin h → ℕ} {a : Fin h → K}
    (ha : Function.Injective a) (hsd : ∑ ℓ : Fin h, (s ℓ + 1) ≤ d) :
    LinearIndependent K (confluentVandermondeFin d s a).row := by
  rw [← Matrix.vecMul_injective_iff, ← Matrix.rank_eq_card_iff_vecMul_injective,
    rank_confluentVandermondeFin ha hsd, Fintype.card_fin]

/-- Square nonsingularity: when `∑ ℓ : Fin h, (s ℓ + 1) = d`, the determinant of the square
reindexed matrix `Matrix.confluentVandermondeFin d s a` is nonzero. -/
theorem det_confluentVandermondeFin_ne_zero {d h : ℕ} {s : Fin h → ℕ} {a : Fin h → K}
    (ha : Function.Injective a) (hsd : ∑ ℓ : Fin h, (s ℓ + 1) = d) :
    ((confluentVandermondeFin d s a).submatrix id (finCongr hsd)).det ≠ 0 := by
  have hli : LinearIndependent K
      ((confluentVandermondeFin d s a).submatrix id (finCongr hsd)).row := by
    have hr := linearIndependent_row_confluentVandermondeFin ha hsd.le
    rw [← Matrix.vecMul_injective_iff] at hr ⊢
    intro u v huv
    apply hr
    ext j
    have hj := congr_fun huv ((finCongr hsd).symm j)
    simpa [Matrix.vecMul, dotProduct, Matrix.submatrix_apply] using hj
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  exact hv_ne ((Matrix.vecMul_injective_iff.mpr hli) (hv0.trans (Matrix.zero_vecMul _).symm))

/-- Square invertibility: when `∑ ℓ : Fin h, (s ℓ + 1) = d`, the square reindexed matrix is a
unit. -/
theorem isUnit_confluentVandermondeFin {d h : ℕ} {s : Fin h → ℕ} {a : Fin h → K}
    (ha : Function.Injective a) (hsd : ∑ ℓ : Fin h, (s ℓ + 1) = d) :
    IsUnit ((confluentVandermondeFin d s a).submatrix id (finCongr hsd)) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact Ne.isUnit (det_confluentVandermondeFin_ne_zero ha hsd)

end RankAndNonsingularity

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive `3 × 3` witness over `ℚ`: for `h = 2`, `s = ![1, 0]`, `a = ![0, 1]`, `d = 3`,
`confluentVandermondeFin 3 ![1, 0] ![0, 1]` has rank `3` and determinant `1 ≠ 0`. -/
theorem confluentVandermondeFin_witness_rat :
    let s : Fin 2 → ℕ := ![1, 0]
    let a : Fin 2 → ℚ := ![0, 1]
    (confluentVandermondeFin 3 s a).rank = 3 ∧
      ((confluentVandermondeFin 3 s a).submatrix id
        (finCongr (by decide : ∑ ℓ : Fin 2, (s ℓ + 1) = 3))).det = 1 ∧
      ((confluentVandermondeFin 3 s a).submatrix id
        (finCongr (by decide : ∑ ℓ : Fin 2, (s ℓ + 1) = 3))).det ≠ 0 := by
  dsimp only
  have ha : Function.Injective (![0, 1] : Fin 2 → ℚ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij
  have hrk : (confluentVandermondeFin 3 ![1, 0] (![0, 1] : Fin 2 → ℚ)).rank = 3 :=
    rank_confluentVandermondeFin ha (by decide : ∑ ℓ : Fin 2, (![1, 0] ℓ + 1) ≤ 3)
  have hsum : ∑ ℓ : Fin 2, ((![1, 0] : Fin 2 → ℕ) ℓ + 1) = 3 := by decide
  have hdet_ne :
      ((confluentVandermondeFin 3 ![1, 0] (![0, 1] : Fin 2 → ℚ)).submatrix id
        (finCongr hsum)).det ≠ 0 :=
    det_confluentVandermondeFin_ne_zero ha hsum
  have hr0 : finSigmaFinEquiv (n := fun ℓ : Fin 2 ↦ (![1, 0] : Fin 2 → ℕ) ℓ + 1) ⟨0, 0⟩ =
      finCongr hsum.symm 0 := by
    ext; simp [finSigmaFinEquiv_apply]
  have hr1 : finSigmaFinEquiv (n := fun ℓ : Fin 2 ↦ (![1, 0] : Fin 2 → ℕ) ℓ + 1) ⟨0, 1⟩ =
      finCongr hsum.symm 1 := by
    ext; simp [finSigmaFinEquiv_apply]
  have hr2 : finSigmaFinEquiv (n := fun ℓ : Fin 2 ↦ (![1, 0] : Fin 2 → ℕ) ℓ + 1) ⟨1, 0⟩ =
      finCongr hsum.symm 2 := by
    ext; simp [finSigmaFinEquiv_apply]
  let M : Matrix (Fin (∑ ℓ : Fin 2, ((![1, 0] : Fin 2 → ℕ) ℓ + 1)))
      (Fin (∑ ℓ : Fin 2, ((![1, 0] : Fin 2 → ℕ) ℓ + 1))) ℚ :=
    (confluentVandermondeFin 3 ![1, 0] (![0, 1] : Fin 2 → ℚ)).submatrix id (finCongr hsum)
  let E : Matrix (Fin 3) (Fin 3) ℚ := M.submatrix (finCongr hsum.symm) (finCongr hsum.symm)
  have hentry1 : ∀ (ℓ : Fin 2) (k : Fin ((![1, 0] : Fin 2 → ℕ) ℓ + 1)) (j : Fin 3),
      confluentVandermondeFin 3 ![1, 0] (![0, 1] : Fin 2 → ℚ)
          (finSigmaFinEquiv (n := fun ℓ : Fin 2 ↦ (![1, 0] : Fin 2 → ℕ) ℓ + 1) ⟨ℓ, k⟩) j =
        (Nat.descFactorial j.val k.val : ℚ) * (![0, 1] : Fin 2 → ℚ) ℓ ^ (j.val - k.val) := by
    intro ℓ k j
    rw [confluentVandermondeFin_apply, confluentVandermondeBlock_apply_eq_descFactorial]
  have hE : E = Matrix.of (fun i j : Fin 3 ↦
      if i = 0 then (if j = 0 then 1 else 0)
      else if i = 1 then (if j = 1 then 1 else 0)
      else 1) := by
    ext i j
    have hc : ∀ x : Fin 3, (finCongr hsum) (finCongr hsum.symm x) = x :=
      (finCongr hsum).apply_symm_apply
    fin_cases i <;> fin_cases j <;>
    · dsimp [E, M]
      rw [hc]
      first | rw [← hr0, hentry1] | rw [← hr1, hentry1] | rw [← hr2, hentry1]
      norm_num [Nat.descFactorial]
  have hdetE : E.det = 1 := by
    rw [hE, Matrix.det_fin_three]
    norm_num
  have hdetM : M.det = E.det := (Matrix.det_submatrix_equiv_self (finCongr hsum.symm) M).symm
  refine ⟨hrk, hdetM.trans hdetE, hdet_ne⟩

/-- Sharpness of injectivity of `a`: over `ℚ`, with `h = 2`, `s = ![0, 0]`, `a = ![1, 1]`, and
`d = 2`, the matrix has identical rows `(1, 1)`, determinant `0`, and rank `1 < 2`. -/
theorem confluentVandermondeFin_dup_node_rat :
    let s : Fin 2 → ℕ := ![0, 0]
    let a : Fin 2 → ℚ := ![1, 1]
    ((confluentVandermondeFin 2 s a).submatrix id
        (finCongr (by decide : ∑ ℓ : Fin 2, (s ℓ + 1) = 2))).det = 0 ∧
      (confluentVandermondeFin 2 s a).rank = 1 ∧
      (confluentVandermondeFin 2 s a).rank < 2 := by
  dsimp only
  have hsum : ∑ ℓ : Fin 2, ((![0, 0] : Fin 2 → ℕ) ℓ + 1) = 2 := by decide
  have hr0 : finSigmaFinEquiv (n := fun ℓ : Fin 2 ↦ (![0, 0] : Fin 2 → ℕ) ℓ + 1) ⟨0, 0⟩ =
      finCongr hsum.symm 0 := by
    ext; simp [finSigmaFinEquiv_apply]
  have hr1 : finSigmaFinEquiv (n := fun ℓ : Fin 2 ↦ (![0, 0] : Fin 2 → ℕ) ℓ + 1) ⟨1, 0⟩ =
      finCongr hsum.symm 1 := by
    ext; simp [finSigmaFinEquiv_apply]
  let N : Matrix (Fin (∑ ℓ : Fin 2, ((![0, 0] : Fin 2 → ℕ) ℓ + 1)))
      (Fin (∑ ℓ : Fin 2, ((![0, 0] : Fin 2 → ℕ) ℓ + 1))) ℚ :=
    (confluentVandermondeFin 2 ![0, 0] (![1, 1] : Fin 2 → ℚ)).submatrix id (finCongr hsum)
  let M : Matrix (Fin 2) (Fin 2) ℚ := N.submatrix (finCongr hsum.symm) (finCongr hsum.symm)
  have hentry2 : ∀ (ℓ : Fin 2) (k : Fin ((![0, 0] : Fin 2 → ℕ) ℓ + 1)) (j : Fin 2),
      confluentVandermondeFin 2 ![0, 0] (![1, 1] : Fin 2 → ℚ)
          (finSigmaFinEquiv (n := fun ℓ : Fin 2 ↦ (![0, 0] : Fin 2 → ℕ) ℓ + 1) ⟨ℓ, k⟩) j =
        (Nat.descFactorial j.val k.val : ℚ) * (![1, 1] : Fin 2 → ℚ) ℓ ^ (j.val - k.val) := by
    intro ℓ k j
    rw [confluentVandermondeFin_apply, confluentVandermondeBlock_apply_eq_descFactorial]
  have hM : M = Matrix.of (fun _ _ : Fin 2 ↦ (1 : ℚ)) := by
    ext i j
    have hc : ∀ x : Fin 2, (finCongr hsum) (finCongr hsum.symm x) = x :=
      (finCongr hsum).apply_symm_apply
    fin_cases i <;> fin_cases j <;>
    · dsimp [M, N]
      rw [hc]
      first | rw [← hr0, hentry2] | rw [← hr1, hentry2]
      norm_num [Nat.descFactorial]
  have hrkN : N.rank = (confluentVandermondeFin 2 ![0, 0] (![1, 1] : Fin 2 → ℚ)).rank := by
    dsimp [N]
    exact Matrix.rank_submatrix _ (Equiv.refl _) (finCongr hsum)
  have hrkM : M.rank = N.rank := by
    dsimp [M]
    exact Matrix.rank_submatrix _ (finCongr hsum.symm) (finCongr hsum.symm)
  have hdetM : M.det = 0 := by
    rw [hM, Matrix.det_fin_two]
    norm_num
  have hdetN : N.det = 0 :=
    (Matrix.det_submatrix_equiv_self (finCongr hsum.symm) N).symm.trans hdetM
  have hrkM1 : M.rank = 1 := by
    rw [← finrank_span_range_col, hM]
    have hrange : Set.range (Matrix.of (fun _ _ : Fin 2 ↦ (1 : ℚ))).col = {fun _ ↦ 1} := by
      ext v
      simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_singleton_iff]
      exact ⟨by rintro (rfl | rfl) <;> rfl, fun h ↦ Or.inl h.symm⟩
    rw [hrange, finrank_span_singleton (fun h0 ↦ one_ne_zero (congrFun h0 0))]
  have hrk1 : (confluentVandermondeFin 2 ![0, 0] (![1, 1] : Fin 2 → ℚ)).rank = 1 :=
    (hrkM.trans hrkN).symm.trans hrkM1
  exact ⟨hdetN, hrk1, by omega⟩

/-- Sharpness of `[CharZero K]`: over `ZMod 2`, for `h = 1`, `s = ![2]`, `a = ![0]`, and
`d = 3`, row `(0, 2)` of `confluentVandermondeBlock` vanishes identically (since `2! = 2 = 0` in
`ZMod 2`), so `confluentVandermondeFin 3 s a` has determinant `0` and rank `< 3`. -/
theorem confluentVandermondeFin_char_two_counterexample :
    let s : Fin 1 → ℕ := ![2]
    let a : Fin 1 → ZMod 2 := ![0]
    (∀ j : Fin 3, confluentVandermondeBlock 3 s a ⟨0, 2⟩ j = 0) ∧
      ((confluentVandermondeFin 3 s a).submatrix id
        (finCongr (by decide : ∑ ℓ : Fin 1, (s ℓ + 1) = 3))).det = 0 ∧
      (confluentVandermondeFin 3 s a).rank < 3 := by
  dsimp only
  have hrow :
      ∀ j : Fin 3, confluentVandermondeBlock 3 ![2] (![0] : Fin 1 → ZMod 2) ⟨0, 2⟩ j = 0 := by
    intro j
    rw [confluentVandermondeBlock_apply_eq_descFactorial]
    fin_cases j <;> decide
  have hsum : ∑ ℓ : Fin 1, ((![2] : Fin 1 → ℕ) ℓ + 1) = 3 := by decide
  have hr2 : finSigmaFinEquiv (n := fun ℓ : Fin 1 ↦ (![2] : Fin 1 → ℕ) ℓ + 1) ⟨0, 2⟩ =
      finCongr hsum.symm 2 := by
    ext; simp [finSigmaFinEquiv_apply]
  let N : Matrix (Fin (∑ ℓ : Fin 1, ((![2] : Fin 1 → ℕ) ℓ + 1)))
      (Fin (∑ ℓ : Fin 1, ((![2] : Fin 1 → ℕ) ℓ + 1))) (ZMod 2) :=
    (confluentVandermondeFin 3 ![2] (![0] : Fin 1 → ZMod 2)).submatrix id (finCongr hsum)
  let M : Matrix (Fin 3) (Fin 3) (ZMod 2) := N.submatrix (finCongr hsum.symm) (finCongr hsum.symm)
  have hM_row2 : ∀ j : Fin 3, M 2 j = 0 := by
    intro j
    have hc : ∀ x : Fin 3, (finCongr hsum) (finCongr hsum.symm x) = x :=
      (finCongr hsum).apply_symm_apply
    dsimp [M, N]
    rw [hc, ← hr2, confluentVandermondeFin_apply]
    exact hrow j
  have hdetM : M.det = 0 := Matrix.det_eq_zero_of_row_eq_zero 2 hM_row2
  have hdetN : N.det = 0 :=
    (Matrix.det_submatrix_equiv_self (finCongr hsum.symm) N).symm.trans hdetM
  have hrkN : N.rank = (confluentVandermondeFin 3 ![2] (![0] : Fin 1 → ZMod 2)).rank := by
    dsimp [N]
    exact Matrix.rank_submatrix _ (Equiv.refl _) (finCongr hsum)
  have hrkM : M.rank = N.rank := by
    dsimp [M]
    exact Matrix.rank_submatrix _ (finCongr hsum.symm) (finCongr hsum.symm)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hlt : M.rank < 3 := by
    by_contra! hge
    have heq : M.rank = 3 := le_antisymm (Matrix.rank_le_width M) hge
    have hinj : Function.Injective M.vecMul :=
      (Matrix.rank_eq_card_iff_vecMul_injective M).mp (by simpa using heq)
    let v : Fin 3 → ZMod 2 := fun i ↦ if i = 2 then 1 else 0
    have h0 : M.vecMul v = 0 := by
      ext j
      rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single (2 : Fin 3)]
      · simp [v, hM_row2 j]
      · intro i _ hi
        simp [v, hi]
      · intro h2
        exact absurd (Finset.mem_univ (2 : Fin 3)) h2
    have hv : v = 0 := hinj (h0.trans (Matrix.zero_vecMul M).symm)
    have hv2 := congr_fun hv 2
    simp [v] at hv2
  exact ⟨hrow, hdetN, (hrkM.trans hrkN) ▸ hlt⟩

end Witnesses

end Matrix
