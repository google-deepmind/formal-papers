/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.Matrix.Adjugate
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Row-Replacement Determinants and Codimension-One Hyperplane Invariance

This module develops row-replacement determinant identities and adjugate exchange formulas over an
arbitrary commutative ring `R`, together with the minimum row-deletion rank
`Matrix.minRowDeletionRank` and codimension-one hyperplane invariance theorems over a field `K`,
proved under standard Lean axioms.

## Main definitions

* `Matrix.minRowDeletionRank`: the minimum rank obtained by zeroing out (equivalently deleting) any
  single row of a matrix `A : Matrix m n R`, defaulting to `0` when `m` is empty.

## Main results

* `Matrix.adjugate_updateRow_col_self`, `Matrix.dotProduct_row_adjugate_col`,
  `Matrix.mulVec_adjugate_col`: basic row-replacement determinant and adjugate identities over any
  commutative ring `R`.
* `Matrix.det_updateRow_pow_mul_det_eq_sum`, `Matrix.det_updateRow_smul_adjugate_col_eq`,
  `Matrix.det_updateRow_mul_det_updateRow_eq`: universal adjugate-exchange and row-replacement
  factorization identities over any commutative ring `R`.
* `Matrix.rank_updateRow_zero_eq_rank_submatrix_ne`, `Matrix.minRowDeletionRank_le_rank`,
  `Matrix.minRowDeletionRank_le_card_sub_one`,
  `Matrix.minRowDeletionRank_eq_card_sub_one_iff_forall_rank`,
  `Matrix.minRowDeletionRank_eq_card_sub_one_iff_forall_linearIndependent`,
  `Matrix.minRowDeletionRank_eq_card_sub_one_iff_forall_adjugate_col_ne_zero`: order,
  submatrix-rank, and maximal-deletion characterizations of `Matrix.minRowDeletionRank`.
* `Matrix.exists_det_updateRow_ne_zero_of_minRowDeletionRank_eq`,
  `Matrix.dotProduct_adjugate_col_ne_zero_of_det_updateRow_ne_zero`,
  `Matrix.exists_dotProduct_adjugate_col_ne_zero`: nonvanishing of adjugate pairings across all
  row indices when `A.det = 0` and `A.minRowDeletionRank = card n - 1`.
* `Matrix.rank_add_one_eq_card_of_minRowDeletionRank_eq`, `Matrix.span_row_ne_eq_span_row`,
  `Matrix.det_updateRow_eq_zero_iff_mem_span_row`, `Matrix.det_updateRow_eq_zero_iff_forall`,
  `Matrix.det_updateRow_eq_zero_iff_exists`,
  `Matrix.dotProduct_adjugate_col_eq_zero_iff_mem_span_row`,
  `Matrix.rank_le_of_forall_det_updateRow_eq_zero`,
  `Matrix.det_submatrix_eq_zero_of_forall_det_updateRow_eq_zero`,
  `Matrix.rank_fromRows_eq_of_forall_det_updateRow_eq_zero`: codimension-one hyperplane invariance
  and stacked/submatrix rank bounds over a field `K`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  doi:10.1017/cbo9781139020411.
* N. Bourbaki, *Algebra I. Chapters 1–3*, Springer-Verlag, 1998, ISBN 3-540-64243-9.
* S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2023, doi:10.1007/978-3-031-41026-0.
* Mike R. Jeffrey, *Elementary catastrophes underlying bifurcations of vector fields and PDEs*,
  arXiv:2310.14818 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Commutative ring row-replacement & adjugate exchange identities -/

section CommRingIdentities

variable {n R : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- Column `k` of the adjugate is independent of row `k`: replacing row `k` of `A` by `w` does not
change column `k` of `A.adjugate`. -/
theorem adjugate_updateRow_col_self (A : Matrix n n R) (k : n) (w : n → R) (i : n) :
    (A.updateRow k w).adjugate i k = A.adjugate i k := by
  rw [adjugate_apply, adjugate_apply, updateRow_idem]

/-- Pairing row `i` of `A` with column `k` of `A.adjugate` yields `A.det` when `i = k` and `0`
otherwise. -/
theorem dotProduct_row_adjugate_col (A : Matrix n n R) (i k : n) :
    A i ⬝ᵥ (fun r ↦ A.adjugate r k) = if i = k then A.det else 0 := by
  have h := congr($(A.mul_adjugate) i k)
  simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using h

/-- Multiplying `A` on the right by column `k` of `A.adjugate` yields `A.det • Pi.single k 1`. -/
theorem mulVec_adjugate_col (A : Matrix n n R) (k : n) :
    A *ᵥ (fun i ↦ A.adjugate i k) = A.det • Pi.single k 1 := by
  ext i
  simpa [mulVec, Pi.single_apply] using dotProduct_row_adjugate_col A i k

/-- Universal power-sum identity relating `(A.updateRow k₀ w).det ^ (card n - 1) * V.det` to
the row-replacement determinants `(A.updateRow k₀ (V r)).det`. -/
theorem det_updateRow_pow_mul_det_eq_sum (A V : Matrix n n R) (k₀ : n) (w : n → R) :
    let J := A.updateRow k₀ w
    let P := V * J.adjugate
    J.det ^ (Fintype.card n - 1) * V.det =
      ∑ r : n, P.adjugate k₀ r * (A.updateRow k₀ (V r)).det := by
  intro J P
  have hdet : J.det ^ (Fintype.card n - 1) * V.det = P.det := by
    rw [mul_comm, ← det_adjugate J, ← det_mul]
  have hP : P.det = ∑ r : n, P.adjugate k₀ r * P r k₀ := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congr($(P.adjugate_mul) k₀ k₀).symm
  rw [hdet, hP]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hPr : P r k₀ = (A.updateRow k₀ (V r)).det := by
    rw [det_updateRow_eq_dotProduct_adjugate]
    simp only [P, Matrix.mul_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [adjugate_updateRow_col_self, mul_comm]
  rw [hPr]

/-- Universal adjugate column exchange identity: scaling column `k` of `A.adjugate` by
`(A.updateRow k₀ w).det` decomposes as a linear combination of column `k₀` of `A.adjugate` and
column `k` of `(A.updateRow k₀ w).adjugate`. -/
theorem det_updateRow_smul_adjugate_col_eq (A : Matrix n n R) {k₀ k : n} (hk : k ≠ k₀)
    (w : n → R) :
    (A.updateRow k₀ w).det • (fun i ↦ A.adjugate i k) =
      (w ⬝ᵥ (fun i ↦ A.adjugate i k)) • (fun i ↦ A.adjugate i k₀) +
        A.det • (fun i ↦ (A.updateRow k₀ w).adjugate i k) := by
  let J := A.updateRow k₀ w
  let c : n → R := fun i ↦ A.adjugate i k
  have hJc : J *ᵥ c = (w ⬝ᵥ c) • Pi.single k₀ 1 + A.det • Pi.single k 1 := by
    ext i
    simp only [mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hi : i = k₀
    · simp [J, hi, hk.symm]
    · simp only [J, updateRow_ne hi]
      rw [dotProduct_row_adjugate_col A i k]
      by_cases hik : i = k
      · subst hik; simp [hk]
      · simp [hi, hik]
  have hmul := congrArg (J.adjugate *ᵥ ·) hJc
  have hlhs : J.adjugate *ᵥ (J *ᵥ c) = J.det • c := by
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  have hrhs1 : J.adjugate *ᵥ Pi.single k₀ 1 = fun i ↦ A.adjugate i k₀ := by
    ext i
    simp [J, mulVec, dotProduct_single, adjugate_updateRow_col_self]
  have hrhs2 : J.adjugate *ᵥ Pi.single k 1 = fun i ↦ J.adjugate i k := by
    ext i
    simp [mulVec, dotProduct_single]
  rw [hlhs, mulVec_add, mulVec_smul, mulVec_smul, hrhs1, hrhs2] at hmul
  exact hmul

/-- Universal two-row replacement determinant exchange formula over any commutative ring `R`. -/
theorem det_updateRow_mul_det_updateRow_eq (A : Matrix n n R) {k₀ k : n} (hk : k ≠ k₀)
    (w v : n → R) :
    (A.updateRow k₀ w).det * (A.updateRow k v).det =
      (w ⬝ᵥ (fun i ↦ A.adjugate i k)) * (A.updateRow k₀ v).det +
        A.det * (v ⬝ᵥ (fun i ↦ (A.updateRow k₀ w).adjugate i k)) := by
  have hdot := congrArg (· ⬝ᵥ v) (det_updateRow_smul_adjugate_col_eq A hk w)
  simp only [smul_dotProduct, add_dotProduct, smul_eq_mul] at hdot
  rw [← det_updateRow_eq_dotProduct_adjugate A k v,
    ← det_updateRow_eq_dotProduct_adjugate A k₀ v,
    dotProduct_comm (fun i ↦ (A.updateRow k₀ w).adjugate i k) v] at hdot
  exact hdot

end CommRingIdentities

/-! ### 2. Minimum row-deletion rank & codimension-one hyperplane invariance -/

section RowDeletionSubmatrix

variable {m n R : Type*} [Semiring R] [DecidableEq m]

/-- Zeroing row `j` of `A` produces a matrix of the same rank as the submatrix obtained by deleting
row `j`. -/
theorem rank_updateRow_zero_eq_rank_submatrix_ne (A : Matrix m n R) (j : m) :
    (A.updateRow j 0).rank = (A.submatrix (Subtype.val : {i : m // i ≠ j} → m) id).rank := by
  let A' := A.submatrix (Subtype.val : {i : m // i ≠ j} → m) id
  let f : (m → R) →ₗ[R] ({i : m // i ≠ j} → R) :=
    { toFun := fun v i ↦ v i.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let g : ({i : m // i ≠ j} → R) →ₗ[R] (m → R) :=
    { toFun := fun z i ↦ if h : i = j then 0 else z ⟨i, h⟩
      map_add' := fun z₁ z₂ ↦ by ext i; by_cases h : i = j <;> simp [h]
      map_smul' := fun c z ↦ by ext i; by_cases h : i = j <;> simp [h] }
  have hf_col (k : n) : f ((A.updateRow j 0).col k) = A'.col k := by
    ext ⟨i, hi⟩
    simp [f, A', col_apply, hi]
  have hg_col (k : n) : g (A'.col k) = (A.updateRow j 0).col k := by
    ext i
    by_cases hi : i = j
    · subst hi; simp [g, col_apply]
    · simp [g, A', col_apply, hi]
  have hf_mem {y : m → R} (hy : y ∈ Submodule.span R (Set.range (A.updateRow j 0).col)) :
      f y ∈ Submodule.span R (Set.range A'.col) := by
    have hle : Submodule.span R (Set.range (A.updateRow j 0).col) ≤
        (Submodule.span R (Set.range A'.col)).comap f := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨k, (hf_col k).symm⟩
    exact hle hy
  have hg_mem {z : {i : m // i ≠ j} → R} (hz : z ∈ Submodule.span R (Set.range A'.col)) :
      g z ∈ Submodule.span R (Set.range (A.updateRow j 0).col) := by
    have hle : Submodule.span R (Set.range A'.col) ≤
        (Submodule.span R (Set.range (A.updateRow j 0).col)).comap g := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨k, (hg_col k).symm⟩
    exact hle hz
  have hj_zero {y : m → R} (hy : y ∈ Submodule.span R (Set.range (A.updateRow j 0).col)) :
      y j = 0 := by
    have hle : Submodule.span R (Set.range (A.updateRow j 0).col) ≤
        LinearMap.ker (LinearMap.proj (R := R) (φ := fun _ : m ↦ R) j) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      simp [col_apply]
    exact hle hy
  let e : Submodule.span R (Set.range (A.updateRow j 0).col) ≃ₗ[R]
      Submodule.span R (Set.range A'.col) :=
    { toFun := fun y ↦ ⟨f y.val, hf_mem y.property⟩
      invFun := fun z ↦ ⟨g z.val, hg_mem z.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun y ↦ by
        ext i
        by_cases hi : i = j
        · subst hi; simp [g, hj_zero y.property]
        · simp [f, g, hi]
      right_inv := fun z ↦ by
        ext ⟨i, hi⟩
        simp [f, g, hi] }
  rw [← Matrix.finrank_span_range_col, ← Matrix.finrank_span_range_col, e.finrank_eq]

end RowDeletionSubmatrix

section MinRowDeletionRank

variable {m n R : Type*} [Semiring R] [Fintype m] [DecidableEq m]

/-- The minimum rank obtained by zeroing out (equivalently deleting) any single row of
`A : Matrix m n R`; defaults to `0` when `m` is empty. -/
@[expose] noncomputable def minRowDeletionRank (A : Matrix m n R) : ℕ :=
  if h : 0 < Fintype.card m then
    have : Nonempty m := Fintype.card_pos_iff.mp h
    Finset.univ.inf' Finset.univ_nonempty (fun j ↦ (A.updateRow j 0).rank)
  else 0

/-- Definitional equation for `Matrix.minRowDeletionRank`. -/
theorem minRowDeletionRank_def (A : Matrix m n R) :
    A.minRowDeletionRank =
      if h : 0 < Fintype.card m then
        have : Nonempty m := Fintype.card_pos_iff.mp h
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ (A.updateRow j 0).rank)
      else 0 := rfl

/-- When the row index type is empty, `Matrix.minRowDeletionRank` is `0`. -/
@[simp, grind =]
theorem minRowDeletionRank_of_isEmpty [IsEmpty m] (A : Matrix m n R) :
    A.minRowDeletionRank = 0 := by
  rw [minRowDeletionRank_def, dite_eq_right (fun h ↦ absurd h (by simp))]

/-- When `m` is nonempty, `Matrix.minRowDeletionRank` equals the infimum of `(A.updateRow j 0).rank`
over `j : m`. -/
@[simp, grind =]
theorem minRowDeletionRank_eq_inf' [Nonempty m] (A : Matrix m n R) :
    A.minRowDeletionRank =
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ (A.updateRow j 0).rank) := by
  rw [minRowDeletionRank_def, dite_eq_left Fintype.card_pos]

/-- `Matrix.minRowDeletionRank` is bounded above by `(A.updateRow j 0).rank` for every `j : m`. -/
theorem minRowDeletionRank_le (A : Matrix m n R) (j : m) :
    A.minRowDeletionRank ≤ (A.updateRow j 0).rank := by
  have : Nonempty m := ⟨j⟩
  rw [minRowDeletionRank_eq_inf']
  exact Finset.inf'_le (fun j ↦ (A.updateRow j 0).rank) (Finset.mem_univ j)

/-- For nonempty `m`, `k ≤ A.minRowDeletionRank` holds if and only if every single-row deletion has
rank at least `k`. -/
theorem le_minRowDeletionRank_iff [Nonempty m] (A : Matrix m n R) {k : ℕ} :
    k ≤ A.minRowDeletionRank ↔ ∀ j : m, k ≤ (A.updateRow j 0).rank := by
  rw [minRowDeletionRank_eq_inf', Finset.le_inf'_iff]
  simp

/-- Minimum row-deletion rank never exceeds the rank of `A`. -/
theorem minRowDeletionRank_le_rank [StrongRankCondition R] (A : Matrix m n R) :
    A.minRowDeletionRank ≤ A.rank := by
  by_cases hm : Nonempty m
  · obtain ⟨j⟩ := hm
    calc
      A.minRowDeletionRank ≤ (A.updateRow j 0).rank := A.minRowDeletionRank_le j
      _ = (A.submatrix (Subtype.val : {i : m // i ≠ j} → m) id).rank :=
        A.rank_updateRow_zero_eq_rank_submatrix_ne j
      _ ≤ A.rank := by
        rw [← cRank_toNat_eq_rank, ← cRank_toNat_eq_rank]
        exact Cardinal.toNat_le_toNat (A.cRank_submatrix_le _ id)
          (A.cRank_le_card_height.trans_lt (Cardinal.lt_aleph0.mpr ⟨_, rfl⟩))
  · have : IsEmpty m := not_nonempty_iff.mp hm
    simp

/-- For a square matrix `A : Matrix n n R` over a ring satisfying the strong rank condition,
`A.minRowDeletionRank ≤ Fintype.card n - 1`. -/
theorem minRowDeletionRank_le_card_sub_one [StrongRankCondition R] [Fintype n] [DecidableEq n]
    (A : Matrix n n R) :
    A.minRowDeletionRank ≤ Fintype.card n - 1 := by
  by_cases hn : Nonempty n
  · obtain ⟨j⟩ := hn
    calc
      A.minRowDeletionRank ≤ (A.updateRow j 0).rank := A.minRowDeletionRank_le j
      _ = (A.submatrix (Subtype.val : {i : n // i ≠ j} → n) id).rank :=
        A.rank_updateRow_zero_eq_rank_submatrix_ne j
      _ ≤ Fintype.card {i : n // i ≠ j} := rank_le_card_height _
      _ = Fintype.card n - 1 := by
        simp [ne_eq]
  · have : IsEmpty n := not_nonempty_iff.mp hn
    simp

end MinRowDeletionRank

section HyperplaneInvariance

variable {n K : Type*} [Field K] [Fintype n] [DecidableEq n]

private theorem rank_updateRow_zero_le_card_sub_one (A : Matrix n n K) (j : n) :
    (A.updateRow j 0).rank ≤ Fintype.card n - 1 := by
  rw [A.rank_updateRow_zero_eq_rank_submatrix_ne j]
  refine (rank_le_card_height _).trans_eq ?_
  simp [ne_eq]

/-- Over a field, for nonempty `n`, `A.minRowDeletionRank = Fintype.card n - 1` holds if and only
if every single-row deletion `(A.updateRow j 0)` has corank `1`. -/
theorem minRowDeletionRank_eq_card_sub_one_iff_forall_rank [Nonempty n] (A : Matrix n n K) :
    A.minRowDeletionRank = Fintype.card n - 1 ↔
      ∀ j : n, (A.updateRow j 0).rank + 1 = Fintype.card n := by
  have hpos : 0 < Fintype.card n := Fintype.card_pos
  have hle : A.minRowDeletionRank ≤ Fintype.card n - 1 := A.minRowDeletionRank_le_card_sub_one
  rw [le_antisymm_iff, and_iff_right hle, le_minRowDeletionRank_iff]
  refine forall_congr' fun j ↦ ?_
  have hj := rank_updateRow_zero_le_card_sub_one A j
  omega

/-- Over a field, for nonempty `n`, `A.minRowDeletionRank = Fintype.card n - 1` holds if and only
if for every `j : n`, the remaining rows `{A i | i ≠ j}` are linearly independent. -/
theorem minRowDeletionRank_eq_card_sub_one_iff_forall_linearIndependent [Nonempty n]
    (A : Matrix n n K) :
    A.minRowDeletionRank = Fintype.card n - 1 ↔
      ∀ j : n, LinearIndependent K (fun i : {i : n // i ≠ j} ↦ A i) := by
  rw [minRowDeletionRank_eq_card_sub_one_iff_forall_rank]
  refine forall_congr' fun j ↦ ?_
  have hpos : 0 < Fintype.card n := Fintype.card_pos
  have hcard : Fintype.card {i : n // i ≠ j} = Fintype.card n - 1 := by
    simp [ne_eq]
  have hsub :
      (A.updateRow j 0).rank =
        Module.finrank K (Submodule.span K (Set.range fun i : {i : n // i ≠ j} ↦ A i)) := by
    rw [A.rank_updateRow_zero_eq_rank_submatrix_ne j, ← finrank_span_range_row]
    rfl
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hcard, ← hsub]
  omega

/-- Over a field, for nonempty `n`, `A.minRowDeletionRank = Fintype.card n - 1` holds if and only
if every column of `A.adjugate` is nonzero. -/
theorem minRowDeletionRank_eq_card_sub_one_iff_forall_adjugate_col_ne_zero [Nonempty n]
    (A : Matrix n n K) :
    A.minRowDeletionRank = Fintype.card n - 1 ↔
      ∀ j : n, (fun i ↦ A.adjugate i j) ≠ 0 := by
  rw [minRowDeletionRank_eq_card_sub_one_iff_forall_rank]
  refine forall_congr' fun j ↦ ?_
  have hdet0 : (A.updateRow j 0).det = 0 := det_eq_zero_of_row_eq_zero j (by simp)
  rw [rank_add_one_eq_card_iff_det_eq_zero_and_adjugate_ne_zero, and_iff_right hdet0]
  constructor
  · intro hadj hcol
    apply hadj
    ext i k
    by_cases hk : k = j
    · subst hk
      rw [adjugate_updateRow_col_self]
      exact congrFun hcol i
    · rw [adjugate_apply]
      exact det_eq_zero_of_row_eq_zero j (by simp [updateRow_ne (Ne.symm hk)])
  · intro hcol hadj
    apply hcol
    ext i
    simp [← adjugate_updateRow_col_self A j 0 i, hadj]

/-- If `A.minRowDeletionRank = Fintype.card n - 1`, then for every row index `k₀` there exists a
replacement vector `w` with `(A.updateRow k₀ w).det ≠ 0`. -/
theorem exists_det_updateRow_ne_zero_of_minRowDeletionRank_eq [Nonempty n] {A : Matrix n n K}
    (hsub : A.minRowDeletionRank = Fintype.card n - 1) (k₀ : n) :
    ∃ w : n → K, (A.updateRow k₀ w).det ≠ 0 := by
  have hcol : (fun i ↦ A.adjugate i k₀) ≠ 0 :=
    (minRowDeletionRank_eq_card_sub_one_iff_forall_adjugate_col_ne_zero A).mp hsub k₀
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hcol
  refine ⟨Pi.single i₀ 1, ?_⟩
  rwa [det_updateRow_eq_dotProduct_adjugate, dotProduct_single, mul_one]

/-- When `A.minRowDeletionRank = Fintype.card n - 1` and `A.det = 0`, any replacement vector `w`
making `(A.updateRow k₀ w).det ≠ 0` pairs nontrivially with every column of `A.adjugate`. -/
theorem dotProduct_adjugate_col_ne_zero_of_det_updateRow_ne_zero [Nonempty n]
    {A : Matrix n n K} (hsub : A.minRowDeletionRank = Fintype.card n - 1) (hdet : A.det = 0)
    {k₀ : n} {w : n → K} (hw : (A.updateRow k₀ w).det ≠ 0) (k : n) :
    w ⬝ᵥ (fun i ↦ A.adjugate i k) ≠ 0 := by
  by_cases hk : k = k₀
  · subst hk
    rwa [dotProduct_comm, ← det_updateRow_eq_dotProduct_adjugate]
  · obtain ⟨v, hv⟩ := exists_det_updateRow_ne_zero_of_minRowDeletionRank_eq hsub k
    have hex := det_updateRow_mul_det_updateRow_eq A hk w v
    rw [hdet, zero_mul, add_zero] at hex
    have hprod : (w ⬝ᵥ (fun i ↦ A.adjugate i k)) * (A.updateRow k₀ v).det ≠ 0 := by
      rw [← hex]
      exact mul_ne_zero hw hv
    exact left_ne_zero_of_mul hprod

/-- When `A.minRowDeletionRank = Fintype.card n - 1` and `A.det = 0`, there exists a vector
`w : n → K` pairing nontrivially with every column of `A.adjugate`. -/
theorem exists_dotProduct_adjugate_col_ne_zero [Nonempty n] {A : Matrix n n K}
    (hsub : A.minRowDeletionRank = Fintype.card n - 1) (hdet : A.det = 0) :
    ∃ w : n → K, ∀ k : n, w ⬝ᵥ (fun i ↦ A.adjugate i k) ≠ 0 := by
  obtain ⟨k₀⟩ := ‹Nonempty n›
  obtain ⟨w, hw⟩ := exists_det_updateRow_ne_zero_of_minRowDeletionRank_eq hsub k₀
  exact ⟨w, fun k ↦ dotProduct_adjugate_col_ne_zero_of_det_updateRow_ne_zero hsub hdet hw k⟩

/-- If `A.minRowDeletionRank = Fintype.card n - 1` and `A.det = 0`, then `A` has corank `1`. -/
theorem rank_add_one_eq_card_of_minRowDeletionRank_eq {A : Matrix n n K}
    (hsub : A.minRowDeletionRank = Fintype.card n - 1) (hdet : A.det = 0) :
    A.rank + 1 = Fintype.card n := by
  have hlt : A.rank < Fintype.card n := det_eq_zero_iff_rank_lt_card.mp hdet
  have hle : Fintype.card n - 1 ≤ A.rank := hsub ▸ A.minRowDeletionRank_le_rank
  omega

/-- Under `A.minRowDeletionRank = Fintype.card n - 1` and `A.det = 0`, deleting any single row `j`
of `A` leaves the row span unchanged. -/
theorem span_row_ne_eq_span_row [Nonempty n] {A : Matrix n n K}
    (hsub : A.minRowDeletionRank = Fintype.card n - 1) (hdet : A.det = 0) (j : n) :
    Submodule.span K (Set.range fun i : {i : n // i ≠ j} ↦ A i) =
      Submodule.span K (Set.range A.row) := by
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact ⟨i.val, rfl⟩
  · have hr1 : (A.updateRow j 0).rank + 1 = Fintype.card n :=
      (minRowDeletionRank_eq_card_sub_one_iff_forall_rank A).mp hsub j
    have hr2 : A.rank + 1 = Fintype.card n :=
      rank_add_one_eq_card_of_minRowDeletionRank_eq hsub hdet
    have hfin1 :
        Module.finrank K (Submodule.span K (Set.range fun i : {i : n // i ≠ j} ↦ A i)) =
          (A.updateRow j 0).rank := by
      rw [A.rank_updateRow_zero_eq_rank_submatrix_ne j, ← finrank_span_range_row]
      rfl
    rw [hfin1, finrank_span_range_row]
    omega

/-- **Hyperplane membership criterion via row replacement.** Under
`A.minRowDeletionRank = Fintype.card n - 1` and `A.det = 0`, `(A.updateRow j v).det = 0` if and
only if `v` lies in the row span of `A`. -/
theorem det_updateRow_eq_zero_iff_mem_span_row [Nonempty n] {A : Matrix n n K}
    (hsub : A.minRowDeletionRank = Fintype.card n - 1) (hdet : A.det = 0) (j : n) (v : n → K) :
    (A.updateRow j v).det = 0 ↔ v ∈ Submodule.span K (Set.range A.row) := by
  constructor
  · intro hv
    have hlt : (A.updateRow j v).rank < Fintype.card n := det_eq_zero_iff_rank_lt_card.mp hv
    let E_j := Submodule.span K (Set.range fun i : {i : n // i ≠ j} ↦ A i)
    let E_v := Submodule.span K (Set.range (A.updateRow j v).row)
    have hle : E_j ≤ E_v := Submodule.span_mono <| by
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      exact ⟨i, by ext s; simp [hi]⟩
    have hfin_j : Module.finrank K E_j + 1 = Fintype.card n := by
      have hfin_eq :
          Module.finrank K E_j = Module.finrank K (Submodule.span K (Set.range A.row)) :=
        congrArg (fun S : Submodule K (n → K) ↦ Module.finrank K S)
          (span_row_ne_eq_span_row hsub hdet j)
      rw [hfin_eq, finrank_span_range_row]
      exact rank_add_one_eq_card_of_minRowDeletionRank_eq hsub hdet
    have hfin_v : Module.finrank K E_v < Fintype.card n := by
      rwa [finrank_span_range_row]
    have hfin_le : Module.finrank K E_j ≤ Module.finrank K E_v := Submodule.finrank_mono hle
    have hEq : E_j = E_v := Submodule.eq_of_le_of_finrank_eq hle (by omega)
    have hv_mem : v ∈ E_v := Submodule.subset_span ⟨j, by ext s; simp⟩
    rw [← span_row_ne_eq_span_row hsub hdet j]
    exact (SetLike.ext_iff.mp hEq v).mpr hv_mem
  · intro hv
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hv
    rw [← hc]
    change (A.updateRow j (∑ i, c i • A i)).det = 0
    rw [det_updateRow_sum, hdet, smul_zero]

/-- **Hyperplane invariance (universal form).** Under `A.minRowDeletionRank = Fintype.card n - 1`
and `A.det = 0`, `(A.updateRow j v).det = 0` holds if and only if `(A.updateRow k v).det = 0` for
every row index `k : n`. -/
theorem det_updateRow_eq_zero_iff_forall [Nonempty n] {A : Matrix n n K}
    (hsub : A.minRowDeletionRank = Fintype.card n - 1) (hdet : A.det = 0) (j : n) (v : n → K) :
    (A.updateRow j v).det = 0 ↔ ∀ k : n, (A.updateRow k v).det = 0 := by
  simp only [det_updateRow_eq_zero_iff_mem_span_row hsub hdet]
  exact ⟨fun h _ ↦ h, fun h ↦ h j⟩

/-- **Hyperplane invariance (existential form).** Under `A.minRowDeletionRank = Fintype.card n - 1`
and `A.det = 0`, `(A.updateRow j v).det = 0` holds if and only if `(A.updateRow k v).det = 0` for
some row index `k : n`. -/
theorem det_updateRow_eq_zero_iff_exists [Nonempty n] {A : Matrix n n K}
    (hsub : A.minRowDeletionRank = Fintype.card n - 1) (hdet : A.det = 0) (j : n) (v : n → K) :
    (A.updateRow j v).det = 0 ↔ ∃ k : n, (A.updateRow k v).det = 0 := by
  simp only [det_updateRow_eq_zero_iff_mem_span_row hsub hdet]
  exact ⟨fun h ↦ ⟨j, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- Under `A.minRowDeletionRank = Fintype.card n - 1` and `A.det = 0`, every column of
`A.adjugate` defines the exact orthogonal linear equation cutting out the row span of `A`. -/
theorem dotProduct_adjugate_col_eq_zero_iff_mem_span_row [Nonempty n] {A : Matrix n n K}
    (hsub : A.minRowDeletionRank = Fintype.card n - 1) (hdet : A.det = 0) (j : n) (v : n → K) :
    ((fun i ↦ A.adjugate i j) ⬝ᵥ v) = 0 ↔ v ∈ Submodule.span K (Set.range A.row) := by
  rw [← det_updateRow_eq_dotProduct_adjugate,
    det_updateRow_eq_zero_iff_mem_span_row hsub hdet]

/-- If every row of `B : Matrix m n K` annihilates at least one row-replacement determinant of `A`
(under `A.minRowDeletionRank = Fintype.card n - 1` and `A.det = 0`), then
`B.rank ≤ Fintype.card n - 1`. -/
theorem rank_le_of_forall_det_updateRow_eq_zero [Nonempty n] {m : Type*} [Finite m]
    {A : Matrix n n K} (hsub : A.minRowDeletionRank = Fintype.card n - 1) (hdet : A.det = 0)
    (B : Matrix m n K) (hB : ∀ i : m, ∃ k : n, (A.updateRow k (B i)).det = 0) :
    B.rank ≤ Fintype.card n - 1 := by
  have hle : Submodule.span K (Set.range B.row) ≤ Submodule.span K (Set.range A.row) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨k, hk⟩ := hB i
    exact (det_updateRow_eq_zero_iff_mem_span_row hsub hdet k (B i)).mp hk
  have hfin := Submodule.finrank_mono hle
  rw [finrank_span_range_row, finrank_span_range_row] at hfin
  have hrA := rank_add_one_eq_card_of_minRowDeletionRank_eq hsub hdet
  omega

/-- If every row of `B : Matrix m n K` annihilates at least one row-replacement determinant of `A`
(under `A.minRowDeletionRank = Fintype.card n - 1` and `A.det = 0`), then every maximal square
submatrix of `B` is singular. -/
theorem det_submatrix_eq_zero_of_forall_det_updateRow_eq_zero [Nonempty n] {m : Type*}
    {A : Matrix n n K} (hsub : A.minRowDeletionRank = Fintype.card n - 1) (hdet : A.det = 0)
    (B : Matrix m n K) (hB : ∀ i : m, ∃ k : n, (A.updateRow k (B i)).det = 0)
    (ρ : Fin (Fintype.card n) → m) (γ : Fin (Fintype.card n) → n) :
    (B.submatrix ρ γ).det = 0 := by
  rw [det_eq_zero_iff_rank_lt_card, Fintype.card_fin]
  have hB' : (B.submatrix ρ id).rank ≤ Fintype.card n - 1 :=
    rank_le_of_forall_det_updateRow_eq_zero hsub hdet (B.submatrix ρ id) fun i ↦ hB (ρ i)
  have hsub_le : (B.submatrix ρ γ).rank ≤ (B.submatrix ρ id).rank := by
    have hcomp : B.submatrix ρ γ = (B.submatrix ρ id).submatrix id γ := by
      ext i j; rfl
    rw [hcomp]
    exact (B.submatrix ρ id).rank_submatrix_le id γ
  have hpos : 0 < Fintype.card n := Fintype.card_pos
  omega

/-- If every row of `B : Matrix m n K` annihilates at least one row-replacement determinant of `A`
(under `A.minRowDeletionRank = Fintype.card n - 1` and `A.det = 0`), then stacking `B` below `A`
preserves corank `1`. -/
theorem rank_fromRows_eq_of_forall_det_updateRow_eq_zero [Nonempty n] {m : Type*} [Finite m]
    {A : Matrix n n K} (hsub : A.minRowDeletionRank = Fintype.card n - 1) (hdet : A.det = 0)
    (B : Matrix m n K) (hB : ∀ i : m, ∃ k : n, (A.updateRow k (B i)).det = 0) :
    (Matrix.fromRows A B).rank + 1 = Fintype.card n := by
  have hspan : Submodule.span K (Set.range (Matrix.fromRows A B).row) =
      Submodule.span K (Set.range A.row) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨i | i, rfl⟩
      · exact Submodule.subset_span ⟨i, by ext j; rfl⟩
      · obtain ⟨k, hk⟩ := hB i
        exact (det_updateRow_eq_zero_iff_mem_span_row hsub hdet k (B i)).mp hk
    · rintro _ ⟨i, rfl⟩
      exact ⟨Sum.inl i, by ext j; rfl⟩
  rw [← finrank_span_range_row, hspan, finrank_span_range_row]
  exact rank_add_one_eq_card_of_minRowDeletionRank_eq hsub hdet

end HyperplaneInvariance

/-! ### 3. Non-vacuity and sharpness witnesses -/

section Witnesses

variable {K : Type*} [Field K]

/-- Non-vacuity witness over any field `K`: the `2 × 2` matrix with both rows equal to `![1, 0]`
has `A.det = 0`, `A.minRowDeletionRank = 1`, `A.rank = 1`, and separates hyperplane membership
(`![2, 0]`) from non-membership (`![0, 1]`) via row-replacement determinants. -/
theorem exists_minRowDeletionRank_eq_and_det_eq_zero_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) K) (v₁ v₂ : Fin 2 → K),
      A.det = 0 ∧
      A.minRowDeletionRank = 1 ∧
      A.rank = 1 ∧
      (∀ k : Fin 2, (A.updateRow k v₁).det = 0) ∧
      v₁ ∈ Submodule.span K (Set.range A.row) ∧
      (∀ k : Fin 2, (A.updateRow k v₂).det ≠ 0) ∧
      v₂ ∉ Submodule.span K (Set.range A.row) := by
  let A : Matrix (Fin 2) (Fin 2) K := Matrix.of fun _ j ↦ if j = 0 then (1 : K) else 0
  let v₁ : Fin 2 → K := ![2, 0]
  let v₂ : Fin 2 → K := ![0, 1]
  have hdet : A.det = 0 := by
    rw [det_fin_two]
    simp [A]
  have hsub : A.minRowDeletionRank = Fintype.card (Fin 2) - 1 := by
    rw [minRowDeletionRank_eq_card_sub_one_iff_forall_adjugate_col_ne_zero]
    intro j h0
    have h1j := congrFun h0 1
    rw [adjugate_fin_two] at h1j
    fin_cases j <;> simp [A] at h1j
  have hsub1 : A.minRowDeletionRank = 1 :=
    hsub.trans (by simp)
  have hrank : A.rank = 1 := by
    have hr := rank_add_one_eq_card_of_minRowDeletionRank_eq hsub hdet
    rw [Fintype.card_fin] at hr
    omega
  have hv₁_mem : v₁ ∈ Submodule.span K (Set.range A.row) := by
    rw [← det_updateRow_eq_zero_iff_mem_span_row hsub hdet 0 v₁, det_fin_two]
    simp [A, v₁]
  have hv₁_all : ∀ k : Fin 2, (A.updateRow k v₁).det = 0 :=
    (det_updateRow_eq_zero_iff_forall hsub hdet 0 v₁).mp
      ((det_updateRow_eq_zero_iff_mem_span_row hsub hdet 0 v₁).mpr hv₁_mem)
  have hv₂_all : ∀ k : Fin 2, (A.updateRow k v₂).det ≠ 0 := fun k ↦ by
    rw [det_fin_two]
    fin_cases k <;> simp [A, v₂]
  have hv₂_not : v₂ ∉ Submodule.span K (Set.range A.row) := fun hmem ↦
    hv₂_all 0 ((det_updateRow_eq_zero_iff_mem_span_row hsub hdet 0 v₂).mpr hmem)
  exact ⟨A, v₁, v₂, hdet, hsub1, hrank, hv₁_all, hv₁_mem, hv₂_all, hv₂_not⟩

/-- Sharpness witness over any field `K`: `diagonal ![1, 0]` has `det = 0` and `rank = 1` yet
`minRowDeletionRank = 0 < 1`, and replacing row `0` vs row `1` by `![0, 1]` yields determinant `0`
at row `0` and determinant `1 ≠ 0` at row `1`. -/
theorem exists_minRowDeletionRank_lt_hyperplane_failure :
    ∃ (A : Matrix (Fin 2) (Fin 2) K) (v : Fin 2 → K),
      A.det = 0 ∧
      A.minRowDeletionRank = 0 ∧
      A.minRowDeletionRank < Fintype.card (Fin 2) - 1 ∧
      (A.updateRow 0 v).det = 0 ∧
      (A.updateRow 1 v).det = 1 ∧
      (A.updateRow 1 v).det ≠ 0 := by
  let A : Matrix (Fin 2) (Fin 2) K := diagonal ![(1 : K), 0]
  let v : Fin 2 → K := ![0, 1]
  have hdet : A.det = 0 := by
    rw [det_diagonal, Fin.prod_univ_two]
    simp
  have hzero : A.updateRow 0 0 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hmin0 : A.minRowDeletionRank = 0 := by
    apply Nat.eq_zero_of_le_zero
    have hle := A.minRowDeletionRank_le 0
    rwa [hzero, rank_zero] at hle
  have hlt : A.minRowDeletionRank < Fintype.card (Fin 2) - 1 := by
    rw [hmin0, Fintype.card_fin]
    omega
  have hv0 : (A.updateRow 0 v).det = 0 := by
    rw [det_fin_two]
    simp [A, v]
  have hv1 : (A.updateRow 1 v).det = 1 := by
    rw [det_fin_two]
    simp [A, v]
  exact ⟨A, v, hdet, hmin0, hlt, hv0, hv1, by rw [hv1]; exact one_ne_zero⟩

end Witnesses

end Matrix
