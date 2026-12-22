/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.PersistentHomology.MatrixReduction
public import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Lazy Matrix Reduction and the Nigmetov–Morozov Nested Pivot Lemma

This module extends standard left-to-right column reduction
(`AlgebraicTopology.reduceMatrix`) to paired matrix reduction `(R, V)` tracking the column
operations matrix `V`, proves the fundamental algebraic invariants `D * V = R` and upper
unitriangularity of `V`, and formalizes the Lazy Reduction Lemma of Nigmetov and Morozov
(2024, Lemma 1) together with its nested-pair corollary under standard Lean axioms.

Given a square matrix $D \in M_N(K)$ over a field $K$, `AlgebraicTopology.reduceMatrixPair D`
starts from `(D, 1)` and executes `AlgebraicTopology.reduceColPairFuel` left to right across
columns `0, …, N - 1`, applying the exact same column subtractions `c • R.col k` and
`c • V.col k` at each pivot collision `lowPivot? r = lowPivot? (R.col k)`. Thus
`(reduceMatrixPair D).1 = reduceMatrix D`
(`AlgebraicTopology.reduceMatrixPair_fst_eq_reduceMatrix`), `D * V = R`
(`AlgebraicTopology.reduceMatrixPair_mul_eq`), and `V := reduceMatrixV D` is upper
unitriangular (`AlgebraicTopology.isUpperTriangular_reduceMatrixV`,
`AlgebraicTopology.diag_reduceMatrixV`, `AlgebraicTopology.isUpperUnitriangular_reduceMatrixV`)
with determinant `1` and hence invertible (`AlgebraicTopology.det_reduceMatrixV`,
`AlgebraicTopology.isUnit_reduceMatrixV`).

Whenever `(reduceMatrix D).col i = 0` and `i < j`, `V i j = 0`
(`AlgebraicTopology.lazyReduction_zero_of_col_eq_zero`). More generally, whenever `j₁ < j₂`,
`lowPivot? ((reduceMatrix D).col j₁) = some i₁`, `lowPivot? ((reduceMatrix D).col j₂) = some i₂`,
and `i₁ < i₂`, we have `V j₁ j₂ = 0` (`AlgebraicTopology.lazyReduction_zero_of_lowPivot?_lt`).
Equivalently, for strictly upper-triangular `D`, any nonzero off-diagonal entry `V j₁ j₂ ≠ 0`
with `j₁ < j₂` and `lowPivot? (R.col j₂) = some i₂` forces a nested persistence pair
`i₂ < i₁ < j₁ < j₂` (`AlgebraicTopology.lazyReduction_nested_of_ne_zero`). Two concrete
boundary-matrix witnesses over `ZMod 2` illustrate nontrivial reduction and nested column
collisions.

## Main definitions

- `AlgebraicTopology.reduceColPairFuel`, `AlgebraicTopology.reduceColPair`,
  `AlgebraicTopology.reduceStepPair`, `AlgebraicTopology.reducePrefixPair`,
  `AlgebraicTopology.reduceMatrixPair`, `AlgebraicTopology.reduceMatrixR`,
  `AlgebraicTopology.reduceMatrixV`: paired left-to-right column reduction `(R, V)`.

## Main results

- `AlgebraicTopology.reduceMatrixPair_fst_eq_reduceMatrix`,
  `AlgebraicTopology.reduceMatrixPair_mul_eq`, `AlgebraicTopology.mul_reduceMatrixV_eq`:
  factorization `D * V = reduceMatrix D`.
- `AlgebraicTopology.isUpperTriangular_reduceMatrixV`, `AlgebraicTopology.diag_reduceMatrixV`,
  `AlgebraicTopology.isUpperUnitriangular_reduceMatrixV`, `AlgebraicTopology.det_reduceMatrixV`,
  `AlgebraicTopology.isUnit_reduceMatrixV`: upper unitriangularity and invertibility of `V`.
- `AlgebraicTopology.lazyReduction_zero_of_col_eq_zero`,
  `AlgebraicTopology.lazyReduction_lt_of_ne_zero`,
  `AlgebraicTopology.lazyReduction_zero_of_lowPivot?_lt`,
  `AlgebraicTopology.lazyReduction_nested_of_ne_zero`: Nigmetov–Morozov Lazy Reduction Lemma
  and nested persistence pair corollary.
- `AlgebraicTopology.reduceMatrixV_exampleBoundaryMatrix`,
  `AlgebraicTopology.exampleNestedBoundaryMatrix`: concrete $3 \times 3$ and $4 \times 4$
  boundary-matrix witnesses over `ZMod 2`.

## References

- Herbert Edelsbrunner, David Letscher, and Afra Zomorodian, *Topological persistence and
  simplification*, Discrete & Computational Geometry **28** (2002), no. 4, 511–533,
  doi:10.1007/s00454-002-2885-2.
- Arnur Nigmetov and Dmitriy Morozov, *Topological optimization with big steps*,
  Discrete & Computational Geometry **72** (2024), no. 1, 310–344,
  doi:10.1007/s00454-023-00613-x, arXiv:2203.16748.
* Tamal K. Dey, Tao Hou, Dmitriy Morozov, *Apex Representatives*, arXiv:2502.17704 (2025)
  (source licensed under CC BY 4.0).

## Tags

persistent homology, matrix reduction, lazy reduction, upper unitriangular, nested persistence
pairs
-/

public section

namespace AlgebraicTopology

/-! ### Paired left-to-right column reduction -/

section PairedReduction

/-- Structurally fueled inner loop reducing column vector `r` against columns `k < j` of `R`
while applying identical column operations to `v` against columns `k < j` of `V`. -/
noncomputable def reduceColPairFuel {N : ℕ} {K : Type*} [Field K]
    (R V : Matrix (Fin N) (Fin N) K) (j : Fin N) :
    (Fin N → K) → (Fin N → K) → ℕ → (Fin N → K) × (Fin N → K)
  | r, v, 0 => (r, v)
  | r, v, fuel + 1 =>
      let _ := Classical.propDecidable
      match lowPivot? r with
      | none => (r, v)
      | some i =>
          if h : ∃ k : Fin N, k < j ∧ lowPivot? (R.col k) = some i then
            let k := Classical.choose h
            let c := r i / R i k
            reduceColPairFuel R V j (r - c • R.col k) (v - c • V.col k) fuel
          else
            (r, v)

/-- Unfolding of `reduceColPairFuel` at `0` fuel. -/
@[simp, grind =]
lemma reduceColPairFuel_zero {N : ℕ} {K : Type*} [Field K]
    (R V : Matrix (Fin N) (Fin N) K) (j : Fin N) (r v : Fin N → K) :
    reduceColPairFuel R V j r v 0 = (r, v) := (rfl)

/-- Unfolding of `reduceColPairFuel` at `fuel + 1`. -/
lemma reduceColPairFuel_succ {N : ℕ} {K : Type*} [Field K]
    (R V : Matrix (Fin N) (Fin N) K) (j : Fin N) (r v : Fin N → K) (fuel : ℕ) :
    reduceColPairFuel R V j r v (fuel + 1) =
      let _ := Classical.propDecidable
      match lowPivot? r with
      | none => (r, v)
      | some i =>
          if h : ∃ k : Fin N, k < j ∧ lowPivot? (R.col k) = some i then
            let k := Classical.choose h
            let c := r i / R i k
            reduceColPairFuel R V j (r - c • R.col k) (v - c • V.col k) fuel
          else
            (r, v) := (rfl)

/-- The first component of `reduceColPairFuel` agrees with `reduceColFuel`. -/
@[simp]
lemma reduceColPairFuel_fst {N : ℕ} {K : Type*} [Field K]
    (R V : Matrix (Fin N) (Fin N) K) (j : Fin N) :
    ∀ (fuel : ℕ) (r v : Fin N → K),
      (reduceColPairFuel R V j r v fuel).1 = reduceColFuel R j r fuel
  | 0, r, v => by rw [reduceColPairFuel_zero, reduceColFuel_zero]
  | fuel + 1, r, v => by
      rw [reduceColPairFuel_succ, reduceColFuel_succ]
      dsimp only
      cases lowPivot? r with
      | none => rfl
      | some i =>
          dsimp only
          by_cases h : ∃ k : Fin N, k < j ∧ lowPivot? (R.col k) = some i
          · rw [dite_eq_left h, dite_eq_left h]
            exact reduceColPairFuel_fst R V j fuel _ _
          · rw [dite_eq_right h, dite_eq_right h]

/-- Paired reduction of column `j` of `(R, V)` against earlier columns `k < j` using `N` steps
of fuel. -/
noncomputable def reduceColPair {N : ℕ} {K : Type*} [Field K]
    (R V : Matrix (Fin N) (Fin N) K) (j : Fin N) : (Fin N → K) × (Fin N → K) :=
  reduceColPairFuel R V j (R.col j) (V.col j) N

/-- Definitional unfolding of `reduceColPair`. -/
lemma reduceColPair_def {N : ℕ} {K : Type*} [Field K]
    (R V : Matrix (Fin N) (Fin N) K) (j : Fin N) :
    reduceColPair R V j = reduceColPairFuel R V j (R.col j) (V.col j) N := (rfl)

/-- The first component of `reduceColPair` equals `reduceCol`. -/
@[simp]
lemma reduceColPair_fst {N : ℕ} {K : Type*} [Field K]
    (R V : Matrix (Fin N) (Fin N) K) (j : Fin N) :
    (reduceColPair R V j).1 = reduceCol R j := by
  rw [reduceColPair_def, reduceCol_def, reduceColPairFuel_fst]

/-- Single paired matrix reduction step replacing column `j` of `R` and `V` by the components of
`reduceColPair R V j`. -/
noncomputable def reduceStepPair {N : ℕ} {K : Type*} [Field K]
    (R V : Matrix (Fin N) (Fin N) K) (j : Fin N) :
    Matrix (Fin N) (Fin N) K × Matrix (Fin N) (Fin N) K :=
  let p := reduceColPair R V j
  (Matrix.of fun i k ↦ if k = j then p.1 i else R i k,
   Matrix.of fun i k ↦ if k = j then p.2 i else V i k)

/-- Definitional unfolding of `reduceStepPair`. -/
lemma reduceStepPair_def {N : ℕ} {K : Type*} [Field K]
    (R V : Matrix (Fin N) (Fin N) K) (j : Fin N) :
    reduceStepPair R V j =
      (Matrix.of fun i k ↦ if k = j then (reduceColPair R V j).1 i else R i k,
       Matrix.of fun i k ↦ if k = j then (reduceColPair R V j).2 i else V i k) := (rfl)

/-- The first component of `reduceStepPair R V j` equals `reduceStep R j`. -/
@[simp]
lemma reduceStepPair_fst {N : ℕ} {K : Type*} [Field K]
    (R V : Matrix (Fin N) (Fin N) K) (j : Fin N) :
    (reduceStepPair R V j).1 = reduceStep R j := by
  ext i k
  rw [reduceStepPair_def]
  dsimp only
  rw [Matrix.of_apply, reduceStep_apply, reduceColPair_fst]

/-- Entry formula for the second component of `reduceStepPair`. -/
@[simp, grind =]
lemma reduceStepPair_snd_apply {N : ℕ} {K : Type*} [Field K]
    (R V : Matrix (Fin N) (Fin N) K) (j i k : Fin N) :
    (reduceStepPair R V j).2 i k = if k = j then (reduceColPair R V j).2 i else V i k := by
  rw [reduceStepPair_def]
  rfl

/-- Column `j` of `(reduceStepPair R V j).2` equals `(reduceColPair R V j).2`. -/
@[simp, grind =]
lemma col_reduceStepPair_snd_self {N : ℕ} {K : Type*} [Field K]
    (R V : Matrix (Fin N) (Fin N) K) (j : Fin N) :
    (reduceStepPair R V j).2.col j = (reduceColPair R V j).2 := by
  ext i
  simp [Matrix.col_apply]

/-- Columns `k ≠ j` of `V` are unchanged by `reduceStepPair R V j`. -/
@[simp]
lemma col_reduceStepPair_snd_of_ne {N : ℕ} {K : Type*} [Field K]
    (R V : Matrix (Fin N) (Fin N) K) {j k : Fin N} (hk : k ≠ j) :
    (reduceStepPair R V j).2.col k = V.col k := by
  ext i
  simp [Matrix.col_apply, hk]

/-- Paired prefix left-to-right column reduction over the first `q` columns of `D`, starting
from `(D, 1)`. -/
noncomputable def reducePrefixPair {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) :
    ℕ → Matrix (Fin N) (Fin N) K × Matrix (Fin N) (Fin N) K
  | 0 => (D, (1 : Matrix (Fin N) (Fin N) K))
  | q + 1 =>
      if h : q < N then
        let p := reducePrefixPair D q
        reduceStepPair p.1 p.2 ⟨q, h⟩
      else
        reducePrefixPair D q

/-- Unfolding of `reducePrefixPair` at `0`. -/
@[simp, grind =]
lemma reducePrefixPair_zero {N : ℕ} {K : Type*} [Field K] (D : Matrix (Fin N) (Fin N) K) :
    reducePrefixPair D 0 = (D, (1 : Matrix (Fin N) (Fin N) K)) := (rfl)

/-- Unfolding of `reducePrefixPair` at `q + 1` when `q < N`. -/
lemma reducePrefixPair_succ_of_lt {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) {q : ℕ} (hq : q < N) :
    reducePrefixPair D (q + 1) =
      reduceStepPair (reducePrefixPair D q).1 (reducePrefixPair D q).2 ⟨q, hq⟩ := by
  rw [reducePrefixPair, dite_eq_left hq]

/-- Unfolding of `reducePrefixPair` at `q + 1` when `N ≤ q`. -/
lemma reducePrefixPair_succ_of_le {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) {q : ℕ} (hq : N ≤ q) :
    reducePrefixPair D (q + 1) = reducePrefixPair D q := by
  rw [reducePrefixPair, dite_eq_right (not_lt_of_ge hq)]

/-- The first component of `reducePrefixPair D q` equals `reducePrefix D q`. -/
@[simp]
lemma reducePrefixPair_fst {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) :
    ∀ q : ℕ, (reducePrefixPair D q).1 = reducePrefix D q
  | 0 => by rw [reducePrefixPair_zero, reducePrefix_zero]
  | q + 1 => by
      by_cases hq : q < N
      · rw [reducePrefixPair_succ_of_lt D hq, reducePrefix_succ_of_lt D hq,
          reduceStepPair_fst, reducePrefixPair_fst D q]
      · rw [reducePrefixPair_succ_of_le D (le_of_not_gt hq),
          reducePrefix_succ_of_le D (le_of_not_gt hq), reducePrefixPair_fst D q]

/-- Full paired left-to-right column reduction `(R, V)` of `D : Matrix (Fin N) (Fin N) K`. -/
noncomputable def reduceMatrixPair {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) : Matrix (Fin N) (Fin N) K × Matrix (Fin N) (Fin N) K :=
  reducePrefixPair D N

/-- Definitional unfolding of `reduceMatrixPair`. -/
lemma reduceMatrixPair_def {N : ℕ} {K : Type*} [Field K] (D : Matrix (Fin N) (Fin N) K) :
    reduceMatrixPair D = reducePrefixPair D N := (rfl)

/-- Reduced matrix `R = reduceMatrix D` in the paired column reduction `(R, V)`. -/
noncomputable abbrev reduceMatrixR {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) : Matrix (Fin N) (Fin N) K :=
  reduceMatrix D

/-- Upper-unitriangular column-operations matrix `V` produced by `reduceMatrixPair D`,
satisfying `D * V = reduceMatrix D`. -/
noncomputable abbrev reduceMatrixV {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) : Matrix (Fin N) (Fin N) K :=
  (reduceMatrixPair D).2

/-- Definitional unfolding of `reduceMatrixV`. -/
lemma reduceMatrixV_def {N : ℕ} {K : Type*} [Field K] (D : Matrix (Fin N) (Fin N) K) :
    reduceMatrixV D = (reduceMatrixPair D).2 := rfl

/-- The first component of `reduceMatrixPair D` equals `reduceMatrix D`. -/
@[simp]
theorem reduceMatrixPair_fst_eq_reduceMatrix {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) :
    (reduceMatrixPair D).1 = reduceMatrix D := by
  rw [reduceMatrixPair_def, reduceMatrix_def, reducePrefixPair_fst]

end PairedReduction

/-! ### Core factorization, triangularity, and stabilization invariants -/

section CoreInvariants

private lemma col_mul_eq_mulVec {m n p : Type*} {K : Type*} [Fintype n]
    [NonUnitalNonAssocSemiring K] (A : Matrix m n K) (B : Matrix n p K) (k : p) :
    (A * B).col k = A.mulVec (B.col k) := by
  ext i
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply]

private lemma reduceColPairFuel_mulVec {N : ℕ} {K : Type*} [Field K]
    (D R V : Matrix (Fin N) (Fin N) K) (j : Fin N)
    (hDV : ∀ k : Fin N, k < j → D.mulVec (V.col k) = R.col k) :
    ∀ (fuel : ℕ) (r v : Fin N → K), D.mulVec v = r →
      D.mulVec (reduceColPairFuel R V j r v fuel).2 =
        (reduceColPairFuel R V j r v fuel).1
  | 0, r, v, hrv => by
      rw [reduceColPairFuel_zero]
      exact hrv
  | fuel + 1, r, v, hrv => by
      rw [reduceColPairFuel_succ]
      dsimp only
      cases lowPivot? r with
      | none => exact hrv
      | some i =>
          dsimp only
          by_cases h : ∃ k : Fin N, k < j ∧ lowPivot? (R.col k) = some i
          · rw [dite_eq_left h]
            let k : Fin N := Classical.choose h
            let c : K := r i / R i k
            have hk : k < j := (Classical.choose_spec h).1
            refine reduceColPairFuel_mulVec D R V j hDV fuel _ _ ?_
            rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hrv, hDV k hk]
          · rw [dite_eq_right h]
            exact hrv

private lemma reducePrefixPair_mul_eq {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) :
    ∀ q : ℕ, D * (reducePrefixPair D q).2 = (reducePrefixPair D q).1
  | 0 => by rw [reducePrefixPair_zero]; simp
  | q + 1 => by
      have ih := reducePrefixPair_mul_eq D q
      by_cases hq : q < N
      · rw [reducePrefixPair_succ_of_lt D hq]
        let j₀ : Fin N := ⟨q, hq⟩
        have hDV : ∀ k : Fin N,
            D.mulVec ((reducePrefixPair D q).2.col k) = (reducePrefixPair D q).1.col k :=
          fun k ↦ by rw [← col_mul_eq_mulVec, ih]
        ext i k
        change ((D * (reduceStepPair (reducePrefixPair D q).1
          (reducePrefixPair D q).2 j₀).2).col k) i =
          ((reduceStepPair (reducePrefixPair D q).1
            (reducePrefixPair D q).2 j₀).1.col k) i
        rw [col_mul_eq_mulVec]
        by_cases hkj : k = j₀
        · rw [hkj, col_reduceStepPair_snd_self, reduceStepPair_fst, col_reduceStep_self,
            ← reduceColPair_fst, reduceColPair_def,
            reduceColPairFuel_mulVec D (reducePrefixPair D q).1 (reducePrefixPair D q).2 j₀
              (fun l _ ↦ hDV l) N ((reducePrefixPair D q).1.col j₀)
              ((reducePrefixPair D q).2.col j₀) (hDV j₀)]
        · rw [col_reduceStepPair_snd_of_ne _ _ hkj, reduceStepPair_fst,
            col_reduceStep_of_ne _ hkj, hDV k]
      · rw [reducePrefixPair_succ_of_le D (le_of_not_gt hq)]
        exact ih

/-- Paired column reduction produces the matrix factorization `D * V = R`. -/
theorem reduceMatrixPair_mul_eq {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) :
    D * (reduceMatrixPair D).2 = (reduceMatrixPair D).1 := by
  rw [reduceMatrixPair_def]
  exact reducePrefixPair_mul_eq D N

/-- The column-operations matrix `V = reduceMatrixV D` satisfies `D * V = reduceMatrix D`. -/
theorem mul_reduceMatrixV_eq {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) :
    D * reduceMatrixV D = reduceMatrix D := by
  rw [reduceMatrixV_def, reduceMatrixPair_mul_eq, reduceMatrixPair_fst_eq_reduceMatrix]

private lemma reduceColPairFuel_snd_eq_of_le {N : ℕ} {K : Type*} [Field K]
    (R V : Matrix (Fin N) (Fin N) K) (j : Fin N)
    (hV : ∀ k : Fin N, k < j → ∀ i : Fin N, j ≤ i → V i k = 0) :
    ∀ (fuel : ℕ) (r v : Fin N → K) {i : Fin N}, j ≤ i →
      (reduceColPairFuel R V j r v fuel).2 i = v i
  | 0, r, v, i, _ => by rw [reduceColPairFuel_zero]
  | fuel + 1, r, v, i, hij => by
      rw [reduceColPairFuel_succ]
      dsimp only
      cases lowPivot? r with
      | none => rfl
      | some p =>
          dsimp only
          by_cases h : ∃ k : Fin N, k < j ∧ lowPivot? (R.col k) = some p
          · rw [dite_eq_left h]
            let k : Fin N := Classical.choose h
            have hk : k < j := (Classical.choose_spec h).1
            rw [reduceColPairFuel_snd_eq_of_le R V j hV fuel _ _ hij]
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
            rw [hV k hk i hij, mul_zero, sub_zero]
          · rw [dite_eq_right h]

private lemma reducePrefixPair_isUpperUnitriangular {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) :
    ∀ q : ℕ, (reducePrefixPair D q).2.IsUpperUnitriangular
  | 0 => by
      rw [reducePrefixPair_zero]
      exact Matrix.isUpperUnitriangular_one
  | q + 1 => by
      have ih := reducePrefixPair_isUpperUnitriangular D q
      by_cases hq : q < N
      · rw [reducePrefixPair_succ_of_lt D hq]
        have hV_sub : ∀ k : Fin N, k < ⟨q, hq⟩ → ∀ i : Fin N, ⟨q, hq⟩ ≤ i →
            (reducePrefixPair D q).2 i k = 0 :=
          fun k hk i hi ↦ ih.isUpperTriangular (lt_of_lt_of_le hk hi)
        rw [Matrix.isUpperUnitriangular_def]
        refine ⟨fun i k hki ↦ ?_, fun i ↦ ?_⟩
        · rw [reduceStepPair_snd_apply]
          by_cases hkj : k = ⟨q, hq⟩
          · rw [hkj, ite_eq_left rfl, reduceColPair_def, reduceColPairFuel_snd_eq_of_le
              (reducePrefixPair D q).1 (reducePrefixPair D q).2 ⟨q, hq⟩ hV_sub N
              ((reducePrefixPair D q).1.col ⟨q, hq⟩) ((reducePrefixPair D q).2.col ⟨q, hq⟩)
              (le_of_lt (hkj ▸ hki))]
            exact ih.isUpperTriangular (hkj ▸ hki)
          · rw [ite_eq_right hkj]
            exact ih.isUpperTriangular hki
        · rw [reduceStepPair_snd_apply]
          by_cases hij : i = ⟨q, hq⟩
          · rw [hij, ite_eq_left rfl, reduceColPair_def, reduceColPairFuel_snd_eq_of_le
              (reducePrefixPair D q).1 (reducePrefixPair D q).2 ⟨q, hq⟩ hV_sub N
              ((reducePrefixPair D q).1.col ⟨q, hq⟩) ((reducePrefixPair D q).2.col ⟨q, hq⟩)
              le_rfl]
            exact ih.apply_diag ⟨q, hq⟩
          · rw [ite_eq_right hij]
            exact ih.apply_diag i
      · rw [reducePrefixPair_succ_of_le D (le_of_not_gt hq)]
        exact ih

/-- The column-operations matrix `reduceMatrixV D` is upper unitriangular. -/
theorem isUpperUnitriangular_reduceMatrixV {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) :
    (reduceMatrixV D).IsUpperUnitriangular := by
  rw [reduceMatrixV_def, reduceMatrixPair_def]
  exact reducePrefixPair_isUpperUnitriangular D N

/-- The column-operations matrix `reduceMatrixV D` is upper triangular. -/
theorem isUpperTriangular_reduceMatrixV {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) :
    (reduceMatrixV D).IsUpperTriangular :=
  (isUpperUnitriangular_reduceMatrixV D).isUpperTriangular

/-- Every diagonal entry of `reduceMatrixV D` equals `1`. -/
@[simp]
theorem diag_reduceMatrixV {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) (i : Fin N) :
    (reduceMatrixV D) i i = 1 :=
  (isUpperUnitriangular_reduceMatrixV D).apply_diag i

/-- The column-operations matrix `reduceMatrixV D` has determinant `1`. -/
@[simp]
theorem det_reduceMatrixV {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) :
    (reduceMatrixV D).det = 1 :=
  (isUpperUnitriangular_reduceMatrixV D).det_eq_one

/-- The column-operations matrix `reduceMatrixV D` is invertible. -/
theorem isUnit_reduceMatrixV {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) :
    IsUnit (reduceMatrixV D) :=
  (Matrix.isUnit_iff_isUnit_det (reduceMatrixV D)).mpr
    (by rw [det_reduceMatrixV]; exact isUnit_one)

private lemma col_reducePrefixPair_of_le {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) :
    ∀ (m : ℕ) {j : Fin N}, m ≤ j.val →
      (reducePrefixPair D m).1.col j = D.col j ∧
        (reducePrefixPair D m).2.col j = (1 : Matrix (Fin N) (Fin N) K).col j
  | 0, _, _ => by
      rw [reducePrefixPair_zero]
      exact ⟨rfl, rfl⟩
  | m + 1, j, hmj => by
      have hm : m < N := lt_of_le_of_lt (Nat.le_of_succ_le hmj) j.isLt
      rw [reducePrefixPair_succ_of_lt D hm]
      have hne : j ≠ ⟨m, hm⟩ := fun h ↦ by
        have : j.val = m := congrArg Fin.val h
        omega
      have ih := col_reducePrefixPair_of_le D m (Nat.le_of_succ_le hmj)
      refine ⟨?_, ?_⟩
      · rw [reduceStepPair_fst, col_reduceStep_of_ne _ hne]
        exact ih.1
      · rw [col_reduceStepPair_snd_of_ne _ _ hne]
        exact ih.2

private lemma col_reducePrefixPair_stabilize {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) (m : ℕ) :
    ∀ (q : ℕ), m ≤ q → ∀ {j : Fin N}, j.val < m →
      (reducePrefixPair D q).1.col j = (reducePrefixPair D m).1.col j ∧
        (reducePrefixPair D q).2.col j = (reducePrefixPair D m).2.col j
  | 0, hmq, j, hjm => by
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmq
      omega
  | q + 1, hmq, j, hjm => by
      rcases eq_or_lt_of_le hmq with rfl | hlt
      · exact ⟨rfl, rfl⟩
      · have hmq' : m ≤ q := Nat.le_of_lt_succ hlt
        have ih := col_reducePrefixPair_stabilize D m q hmq' hjm
        by_cases hq : q < N
        · rw [reducePrefixPair_succ_of_lt D hq]
          have hne : j ≠ ⟨q, hq⟩ := fun h ↦ by
            have : j.val = q := congrArg Fin.val h
            omega
          refine ⟨?_, ?_⟩
          · rw [reduceStepPair_fst, col_reduceStep_of_ne _ hne]
            exact ih.1
          · rw [col_reduceStepPair_snd_of_ne _ _ hne]
            exact ih.2
        · rw [reducePrefixPair_succ_of_le D (le_of_not_gt hq)]
          exact ih

end CoreInvariants

/-! ### Nigmetov–Morozov Lazy Reduction Lemma and nested pivot corollary -/

section LazyReductionLemma

private lemma reduceColPairFuel_snd_eq_zero_of_row {N : ℕ} {K : Type*} [Field K]
    (R V : Matrix (Fin N) (Fin N) K) (j i : Fin N)
    (hVrow : ∀ k : Fin N, k < j → R.col k ≠ 0 → V i k = 0) :
    ∀ (fuel : ℕ) (r v : Fin N → K), v i = 0 →
      (reduceColPairFuel R V j r v fuel).2 i = 0
  | 0, r, v, hvi => by
      rw [reduceColPairFuel_zero]
      exact hvi
  | fuel + 1, r, v, hvi => by
      rw [reduceColPairFuel_succ]
      dsimp only
      cases lowPivot? r with
      | none => exact hvi
      | some p =>
          dsimp only
          by_cases h : ∃ k : Fin N, k < j ∧ lowPivot? (R.col k) = some p
          · rw [dite_eq_left h]
            let k : Fin N := Classical.choose h
            have hk_lt : k < j := (Classical.choose_spec h).1
            have hk_piv : lowPivot? (R.col k) = some p := (Classical.choose_spec h).2
            have hk_ne : R.col k ≠ 0 := by
              intro h0
              rw [h0, lowPivot?_zero] at hk_piv
              cases hk_piv
            refine reduceColPairFuel_snd_eq_zero_of_row R V j i hVrow fuel _ _ ?_
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
            rw [hvi, hVrow k hk_lt hk_ne, mul_zero, sub_zero]
          · rw [dite_eq_right h]
            exact hvi

private lemma reducePrefixPair_zero_of_col_eq_zero {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) {i : Fin N}
    (hzero : (reduceMatrix D).col i = 0) :
    ∀ (q : ℕ) {j : Fin N}, i < j → (reducePrefixPair D q).2 i j = 0
  | 0, j, hij => by
      rw [reducePrefixPair_zero]
      exact Matrix.one_apply_ne (ne_of_lt hij)
  | q + 1, j, hij => by
      have ih : ∀ {j : Fin N}, i < j → (reducePrefixPair D q).2 i j = 0 :=
        fun hij' ↦ reducePrefixPair_zero_of_col_eq_zero D hzero q hij'
      by_cases hq : q < N
      · rw [reducePrefixPair_succ_of_lt D hq, reduceStepPair_snd_apply]
        by_cases hjj : j = ⟨q, hq⟩
        · rw [hjj, ite_eq_left rfl, reduceColPair_def]
          have hVrow : ∀ k : Fin N, k < ⟨q, hq⟩ →
              (reducePrefixPair D q).1.col k ≠ 0 → (reducePrefixPair D q).2 i k = 0 := by
            intro k hkj hkne
            rcases lt_trichotomy k i with hki | rfl | hik
            · exact (reducePrefixPair_isUpperUnitriangular D q).isUpperTriangular hki
            · exfalso
              apply hkne
              have hk_lt_q : k.val < q := hkj
              have hstab :=
                (col_reducePrefixPair_stabilize D q N (le_of_lt hq) hk_lt_q).1
              have hred : (reducePrefixPair D q).1.col k = (reduceMatrix D).col k := by
                rw [reduceMatrix_def, ← reducePrefixPair_fst, hstab]
              exact hred.trans hzero
            · exact ih hik
          exact reduceColPairFuel_snd_eq_zero_of_row
            (reducePrefixPair D q).1 (reducePrefixPair D q).2 ⟨q, hq⟩ i hVrow N
            ((reducePrefixPair D q).1.col ⟨q, hq⟩) ((reducePrefixPair D q).2.col ⟨q, hq⟩)
            (ih (hjj ▸ hij))
        · rw [ite_eq_right hjj]
          exact ih hij
      · rw [reducePrefixPair_succ_of_le D (le_of_not_gt hq)]
        exact ih hij

/-- If `i < j` and column `i` of `reduceMatrix D` is zero, then `(reduceMatrixV D) i j = 0`. -/
theorem lazyReduction_zero_of_col_eq_zero {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) {i j : Fin N} (hij : i < j)
    (hzero : (reduceMatrix D).col i = 0) :
    (reduceMatrixV D) i j = 0 := by
  rw [reduceMatrixV_def, reduceMatrixPair_def]
  exact reducePrefixPair_zero_of_col_eq_zero D hzero N hij

private lemma lowPivot?_reduceColPairFuel_le {N : ℕ} {K : Type*} [Field K]
    (R V : Matrix (Fin N) (Fin N) K) (j : Fin N) :
    ∀ (fuel : ℕ) (r v : Fin N → K) {i_final : Fin N},
      lowPivot? (reduceColPairFuel R V j r v fuel).1 = some i_final →
      ∃ p : Fin N, lowPivot? r = some p ∧ i_final ≤ p
  | 0, r, v, i_final, h => by
      rw [reduceColPairFuel_zero] at h
      exact ⟨i_final, h, le_rfl⟩
  | fuel + 1, r, v, i_final, h => by
      rw [reduceColPairFuel_succ] at h
      dsimp only at h
      cases hr : lowPivot? r with
      | none =>
          rw [hr] at h
          dsimp only at h
          rw [hr] at h
          cases h
      | some p₀ =>
          rw [hr] at h
          dsimp only at h
          by_cases hex : ∃ k : Fin N, k < j ∧ lowPivot? (R.col k) = some p₀
          · rw [dite_eq_left hex] at h
            let k : Fin N := Classical.choose hex
            have hk_piv : lowPivot? (R.col k) = some p₀ := (Classical.choose_spec hex).2
            obtain ⟨p₁, hp₁, hle⟩ := lowPivot?_reduceColPairFuel_le R V j fuel _ _ h
            have hlt : p₁ < p₀ := by
              change lowPivot? (r - (r p₀ / R.col k p₀) • R.col k) = some p₁ at hp₁
              exact lowPivot?_sub_cancel_lt hr hk_piv hp₁
            exact ⟨p₀, rfl, le_of_lt (lt_of_le_of_lt hle hlt)⟩
          · rw [dite_eq_right hex] at h
            rw [hr] at h
            obtain ⟨rfl⟩ := Option.some.inj h
            exact ⟨i_final, rfl, le_rfl⟩

private lemma exists_col_of_reduceColPairFuel_snd_ne {N : ℕ} {K : Type*} [Field K]
    (R V : Matrix (Fin N) (Fin N) K) (j j₁ : Fin N) :
    ∀ (fuel : ℕ) (r v : Fin N → K) {i_final : Fin N},
      lowPivot? (reduceColPairFuel R V j r v fuel).1 = some i_final →
      (reduceColPairFuel R V j r v fuel).2 j₁ ≠ v j₁ →
      ∃ k : Fin N, k < j ∧ V j₁ k ≠ 0 ∧
        ∃ p : Fin N, lowPivot? (R.col k) = some p ∧ i_final < p
  | 0, r, v, i_final, _, h_ne => by
      rw [reduceColPairFuel_zero] at h_ne
      exact False.elim (h_ne rfl)
  | fuel + 1, r, v, i_final, h_piv, h_ne => by
      rw [reduceColPairFuel_succ] at h_piv h_ne
      dsimp only at h_piv h_ne
      cases hr : lowPivot? r with
      | none =>
          rw [hr] at h_piv
          dsimp only at h_piv
          rw [hr] at h_piv
          cases h_piv
      | some p₀ =>
          rw [hr] at h_piv h_ne
          dsimp only at h_piv h_ne
          by_cases hex : ∃ k : Fin N, k < j ∧ lowPivot? (R.col k) = some p₀
          · rw [dite_eq_left hex] at h_piv h_ne
            let k₀ : Fin N := Classical.choose hex
            have hk₀_lt : k₀ < j := (Classical.choose_spec hex).1
            have hk₀_piv : lowPivot? (R.col k₀) = some p₀ := (Classical.choose_spec hex).2
            obtain ⟨p₁, hp₁, hle⟩ := lowPivot?_reduceColPairFuel_le R V j fuel _ _ h_piv
            have hp₁_lt : p₁ < p₀ := by
              change lowPivot? (r - (r p₀ / R.col k₀ p₀) • R.col k₀) = some p₁ at hp₁
              exact lowPivot?_sub_cancel_lt hr hk₀_piv hp₁
            have hi_lt : i_final < p₀ := lt_of_le_of_lt hle hp₁_lt
            by_cases hVjk : V j₁ k₀ = 0
            · have hv_eq : (v - (r p₀ / R p₀ k₀) • V.col k₀) j₁ = v j₁ := by
                simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, hVjk]
              rw [← hv_eq] at h_ne
              exact exists_col_of_reduceColPairFuel_snd_ne R V j j₁ fuel _ _ h_piv h_ne
            · exact ⟨k₀, hk₀_lt, hVjk, p₀, hk₀_piv, hi_lt⟩
          · rw [dite_eq_right hex] at h_ne
            exact False.elim (h_ne rfl)

/-- If `j₁ < j₂`, `(reduceMatrixV D) j₁ j₂ ≠ 0`, and
`lowPivot? ((reduceMatrix D).col j₂) = some i₂`, then column `j₁` of `reduceMatrix D` has some low
pivot `i₁` strictly greater than `i₂`. -/
theorem lazyReduction_lt_of_ne_zero {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) :
    ∀ {j₁ j₂ i₂ : Fin N}, j₁ < j₂ →
      (reduceMatrixV D) j₁ j₂ ≠ 0 →
      lowPivot? ((reduceMatrix D).col j₂) = some i₂ →
      ∃ i₁ : Fin N, lowPivot? ((reduceMatrix D).col j₁) = some i₁ ∧ i₂ < i₁ := by
  have hstrong :
      ∀ (m : ℕ) {j₁ j₂ i₂ : Fin N}, j₂.val = m → j₁ < j₂ →
        (reduceMatrixV D) j₁ j₂ ≠ 0 →
        lowPivot? ((reduceMatrix D).col j₂) = some i₂ →
        ∃ i₁ : Fin N, lowPivot? ((reduceMatrix D).col j₁) = some i₁ ∧ i₂ < i₁ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
        intro j₁ j₂ i₂ hm hj hV_ne hp₂
        let R := (reducePrefixPair D j₂.val).1
        let V := (reducePrefixPair D j₂.val).2
        have hstepR : (reduceMatrix D).col j₂ = (reduceColPair R V j₂).1 := by
          have hstab :=
            (col_reducePrefixPair_stabilize D (j₂.val + 1) N j₂.isLt (Nat.lt_succ_self _)).1
          rw [reduceMatrix_def, ← reducePrefixPair_fst, hstab,
            reducePrefixPair_succ_of_lt D j₂.isLt, reduceStepPair_fst, col_reduceStep_self,
            ← reduceColPair_fst]
        have hstepV : (reduceMatrixV D).col j₂ = (reduceColPair R V j₂).2 := by
          have hstab :=
            (col_reducePrefixPair_stabilize D (j₂.val + 1) N j₂.isLt (Nat.lt_succ_self _)).2
          rw [reduceMatrixV_def, reduceMatrixPair_def, hstab,
            reducePrefixPair_succ_of_lt D j₂.isLt, col_reduceStepPair_snd_self]
        have hV_init : V.col j₂ j₁ = 0 := by
          have hpre := (col_reducePrefixPair_of_le D j₂.val le_rfl).2
          change V.col j₂ j₁ = 0
          rw [hpre, Matrix.col_apply, Matrix.one_apply_ne (ne_of_lt hj)]
        have hp₂' : lowPivot? (reduceColPairFuel R V j₂ (R.col j₂) (V.col j₂) N).1 = some i₂ := by
          rwa [← reduceColPair_def, ← hstepR]
        have hV_ne' :
            (reduceColPairFuel R V j₂ (R.col j₂) (V.col j₂) N).2 j₁ ≠ V.col j₂ j₁ := by
          rw [← reduceColPair_def, ← hstepV, Matrix.col_apply, hV_init]
          exact hV_ne
        obtain ⟨k, hkj₂, hVjk, p, hkp, hi₂p⟩ :=
          exists_col_of_reduceColPairFuel_snd_ne R V j₂ j₁ N (R.col j₂) (V.col j₂) hp₂' hV_ne'
        have hk_lt_j₂ : k.val < j₂.val := hkj₂
        have hstab_k := col_reducePrefixPair_stabilize D j₂.val N (le_of_lt j₂.isLt) hk_lt_j₂
        have hRk : R.col k = (reduceMatrix D).col k := by
          rw [reduceMatrix_def, ← reducePrefixPair_fst, hstab_k.1]
        have hVk : V.col k = (reduceMatrixV D).col k := by
          rw [reduceMatrixV_def, reduceMatrixPair_def, hstab_k.2]
        have hkp_final : lowPivot? ((reduceMatrix D).col k) = some p := by
          rwa [← hRk]
        have hVk_ne : (reduceMatrixV D) j₁ k ≠ 0 := by
          change (reduceMatrixV D).col k j₁ ≠ 0
          rw [← hVk]
          exact hVjk
        have hj₁k : j₁ ≤ k := by
          by_contra hlt
          exact hVk_ne (isUpperTriangular_reduceMatrixV D (lt_of_not_ge hlt))
        rcases eq_or_lt_of_le hj₁k with rfl | hj₁k_lt
        · exact ⟨p, hkp_final, hi₂p⟩
        · obtain ⟨i₁, hp₁, hpi₁⟩ := ih k.val (hm ▸ hkj₂) rfl hj₁k_lt hVk_ne hkp_final
          exact ⟨i₁, hp₁, lt_trans hi₂p hpi₁⟩
  intro j₁ j₂ i₂ hj hV_ne hp₂
  exact hstrong j₂.val rfl hj hV_ne hp₂

/-- **Nigmetov–Morozov Lazy Reduction Lemma** (Lemma 1 of Nigmetov–Morozov, 2024):
if `j₁ < j₂`, `lowPivot? ((reduceMatrix D).col j₁) = some i₁`,
`lowPivot? ((reduceMatrix D).col j₂) = some i₂`, and `i₁ < i₂`, then
`(reduceMatrixV D) j₁ j₂ = 0`. -/
theorem lazyReduction_zero_of_lowPivot?_lt {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) {j₁ j₂ i₁ i₂ : Fin N} (hj : j₁ < j₂)
    (hp₁ : lowPivot? ((reduceMatrix D).col j₁) = some i₁)
    (hp₂ : lowPivot? ((reduceMatrix D).col j₂) = some i₂)
    (hi : i₁ < i₂) :
    (reduceMatrixV D) j₁ j₂ = 0 := by
  by_contra hV_ne
  obtain ⟨i₁', hp₁', hi₂_lt⟩ := lazyReduction_lt_of_ne_zero D hj hV_ne hp₂
  have heq : i₁' = i₁ := Option.some.inj (hp₁'.symm.trans hp₁)
  subst heq
  exact absurd (lt_trans hi hi₂_lt) (lt_irrefl i₁')

/-- **Nested Persistence Pair Corollary**: for strictly upper-triangular `D`, if `j₁ < j₂`,
`(reduceMatrixV D) j₁ j₂ ≠ 0`, and `lowPivot? ((reduceMatrix D).col j₂) = some i₂`, then
`reduceMatrix D` has a persistence pair `(i₁, j₁)` strictly nested inside `(i₂, j₂)`, i.e.,
`i₂ < i₁ < j₁ < j₂`. -/
theorem lazyReduction_nested_of_ne_zero {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) (hup : ∀ i j : Fin N, D i j ≠ 0 → i < j)
    {j₁ j₂ i₂ : Fin N} (hj : j₁ < j₂) (hV : (reduceMatrixV D) j₁ j₂ ≠ 0)
    (hp₂ : lowPivot? ((reduceMatrix D).col j₂) = some i₂) :
    ∃ i₁ : Fin N, lowPivot? ((reduceMatrix D).col j₁) = some i₁ ∧
      i₂ < i₁ ∧ i₁ < j₁ ∧ j₁ < j₂ := by
  obtain ⟨i₁, hp₁, hi₂i₁⟩ := lazyReduction_lt_of_ne_zero D hj hV hp₂
  exact ⟨i₁, hp₁, hi₂i₁, lowPivot?_col_lt D hup hp₁, hj⟩

end LazyReductionLemma

/-! ### Concrete nontrivial witnesses over ZMod 2 -/

section Witness

private lemma reduceColFuel_succ_no_match {N : ℕ} {K : Type*} [Field K]
    (R : Matrix (Fin N) (Fin N) K) (j : Fin N) (r : Fin N → K) (fuel : ℕ)
    {p : Fin N} (hr : lowPivot? r = some p)
    (hnomatch : ∀ k : Fin N, k < j → lowPivot? (R.col k) ≠ some p) :
    reduceColFuel R j r (fuel + 1) = r := by
  rw [reduceColFuel_succ, hr]
  dsimp only
  rw [dite_eq_right]
  rintro ⟨k, hk, hkpiv⟩
  exact hnomatch k hk hkpiv

private lemma reduceColPairFuel_succ_no_match {N : ℕ} {K : Type*} [Field K]
    (R V : Matrix (Fin N) (Fin N) K) (j : Fin N) (r v : Fin N → K) (fuel : ℕ)
    {p : Fin N} (hr : lowPivot? r = some p)
    (hnomatch : ∀ k : Fin N, k < j → lowPivot? (R.col k) ≠ some p) :
    reduceColPairFuel R V j r v (fuel + 1) = (r, v) := by
  rw [reduceColPairFuel_succ, hr]
  dsimp only
  rw [dite_eq_right]
  rintro ⟨k, hk, hkpiv⟩
  exact hnomatch k hk hkpiv

private lemma reduceColPairFuel_succ_unique {N : ℕ} {K : Type*} [Field K]
    (R V : Matrix (Fin N) (Fin N) K) (j : Fin N) (r v : Fin N → K) (fuel : ℕ)
    {p k₀ : Fin N} (hr : lowPivot? r = some p)
    (hk₀_lt : k₀ < j) (hk₀_piv : lowPivot? (R.col k₀) = some p)
    (huniq : ∀ k : Fin N, k < j → lowPivot? (R.col k) = some p → k = k₀) :
    reduceColPairFuel R V j r v (fuel + 1) =
      reduceColPairFuel R V j (r - (r p / R p k₀) • R.col k₀)
        (v - (r p / R p k₀) • V.col k₀) fuel := by
  have hex : ∃ k : Fin N, k < j ∧ lowPivot? (R.col k) = some p := ⟨k₀, hk₀_lt, hk₀_piv⟩
  rw [reduceColPairFuel_succ, hr]
  dsimp only
  rw [dite_eq_left hex]
  have hchoose : Classical.choose hex = k₀ :=
    huniq _ (Classical.choose_spec hex).1 (Classical.choose_spec hex).2
  rw [hchoose]

private lemma reducePrefixPair_step_of_col_eq_zero {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) {q : ℕ} (hq : q < N)
    (hcol : D.col ⟨q, hq⟩ = 0) :
    (reducePrefixPair D (q + 1)).1.col ⟨q, hq⟩ = 0 ∧
      (reducePrefixPair D (q + 1)).2.col ⟨q, hq⟩ =
        (1 : Matrix (Fin N) (Fin N) K).col ⟨q, hq⟩ := by
  cases N with
  | zero => exact absurd hq (Nat.not_lt_zero _)
  | succ m =>
      have hpre := col_reducePrefixPair_of_le D q le_rfl (j := ⟨q, hq⟩)
      have hcol' : (reducePrefixPair D q).1.col ⟨q, hq⟩ = 0 := hpre.1.trans hcol
      rw [reducePrefixPair_succ_of_lt D hq]
      refine ⟨?_, ?_⟩
      · rw [reduceStepPair_fst, col_reduceStep_self, reduceCol_def, reducePrefixPair_fst,
          ← reducePrefixPair_fst, hcol', reduceColFuel_succ, lowPivot?_zero]
      · rw [col_reduceStepPair_snd_self, reduceColPair_def, hcol', reduceColPairFuel_succ,
          lowPivot?_zero, hpre.2]

private lemma reducePrefixPair_step_of_no_match {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) {q : ℕ} (hq : q < N) {p : Fin N}
    (hpiv : lowPivot? (D.col ⟨q, hq⟩) = some p)
    (hnomatch : ∀ k : Fin N, k < ⟨q, hq⟩ →
      lowPivot? ((reducePrefixPair D q).1.col k) ≠ some p) :
    (reducePrefixPair D (q + 1)).1.col ⟨q, hq⟩ = D.col ⟨q, hq⟩ ∧
      (reducePrefixPair D (q + 1)).2.col ⟨q, hq⟩ =
        (1 : Matrix (Fin N) (Fin N) K).col ⟨q, hq⟩ := by
  cases N with
  | zero => exact absurd hq (Nat.not_lt_zero _)
  | succ m =>
      have hpre := col_reducePrefixPair_of_le D q le_rfl (j := ⟨q, hq⟩)
      have hpiv' : lowPivot? ((reducePrefixPair D q).1.col ⟨q, hq⟩) = some p := by
        rw [hpre.1]; exact hpiv
      rw [reducePrefixPair_succ_of_lt D hq]
      refine ⟨?_, ?_⟩
      · rw [reduceStepPair_fst, col_reduceStep_self, reduceCol_def, reducePrefixPair_fst,
          ← reducePrefixPair_fst, reduceColFuel_succ_no_match _ _ _ _ hpiv' hnomatch, hpre.1]
      · rw [col_reduceStepPair_snd_self, reduceColPair_def,
          reduceColPairFuel_succ_no_match _ _ _ _ _ _ hpiv' hnomatch, hpre.2]

private lemma lowPivot?_e0_zmod2 :
    lowPivot? (fun i : Fin 3 ↦ if i = 0 then (1 : ZMod 2) else 0) = some 0 := by
  rw [lowPivot?_eq_some_iff]
  refine ⟨by simp, fun k hk ↦ ?_⟩
  fin_cases k <;> simp at hk ⊢

/-- Computed column-operations matrix `reduceMatrixV exampleBoundaryMatrix` for the $3 \times 3$
boundary matrix from `MatrixReduction`: column `2` adds column `1` to cancel `e₀`, leaving
`V 0 2 = 0` and `V 1 2 = 1`. -/
theorem reduceMatrixV_exampleBoundaryMatrix :
    reduceMatrixV exampleBoundaryMatrix =
      Matrix.of fun i j : Fin 3 ↦ if i = j ∨ (i = 1 ∧ j = 2) then 1 else 0 := by
  have hcol0_eq : exampleBoundaryMatrix.col 0 = 0 := by
    ext i; fin_cases i <;> decide
  have hcol1_eq :
      exampleBoundaryMatrix.col 1 = fun i : Fin 3 ↦ if i = 0 then (1 : ZMod 2) else 0 := by
    ext i; fin_cases i <;> decide
  have hcol2_eq :
      exampleBoundaryMatrix.col 2 = fun i : Fin 3 ↦ if i = 0 then (1 : ZMod 2) else 0 := by
    ext i; fin_cases i <;> decide
  have h1_pair0 :
      (reducePrefixPair exampleBoundaryMatrix 1).1.col 0 = 0 ∧
        (reducePrefixPair exampleBoundaryMatrix 1).2.col 0 =
          (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)).col 0 :=
    reducePrefixPair_step_of_col_eq_zero exampleBoundaryMatrix (q := 0) (by decide) hcol0_eq
  have h2_col0 : (reducePrefixPair exampleBoundaryMatrix 2).1.col 0 = 0 := by
    rw [(col_reducePrefixPair_stabilize exampleBoundaryMatrix 1 2 (by decide)
      (j := 0) (by decide)).1, h1_pair0.1]
  have h2_pair1 :
      (reducePrefixPair exampleBoundaryMatrix 2).1.col 1 =
          (fun i : Fin 3 ↦ if i = 0 then (1 : ZMod 2) else 0) ∧
        (reducePrefixPair exampleBoundaryMatrix 2).2.col 1 =
          (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)).col 1 := by
    have hnomatch : ∀ k : Fin 3, k < 1 →
        lowPivot? ((reducePrefixPair exampleBoundaryMatrix 1).1.col k) ≠ some 0 := by
      intro k hk
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk ⊢
      · rw [h1_pair0.1, lowPivot?_zero]; simp
      · exact absurd hk (by decide)
      · exact absurd hk (by decide)
    simpa [hcol1_eq] using reducePrefixPair_step_of_no_match exampleBoundaryMatrix
      (q := 1) (by decide) (hcol1_eq ▸ lowPivot?_e0_zmod2) hnomatch
  have h3_vcol2 :
      (reducePrefixPair exampleBoundaryMatrix 3).2.col 2 =
        fun i : Fin 3 ↦ if i = 1 ∨ i = 2 then (1 : ZMod 2) else 0 := by
    have hpre2 := col_reducePrefixPair_of_le exampleBoundaryMatrix 2 le_rfl (j := 2)
    have h2_rcol2 :
        (reducePrefixPair exampleBoundaryMatrix 2).1.col 2 =
          fun i : Fin 3 ↦ if i = 0 then (1 : ZMod 2) else 0 := hpre2.1.trans hcol2_eq
    have huniq : ∀ k : Fin 3, k < 2 →
        lowPivot? ((reducePrefixPair exampleBoundaryMatrix 2).1.col k) = some 0 → k = 1 := by
      intro k hk hkpiv
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk hkpiv ⊢
      · rw [h2_col0, lowPivot?_zero] at hkpiv; cases hkpiv
      · exact absurd hk (by decide)
    have h01 : (reducePrefixPair exampleBoundaryMatrix 2).1 0 1 = 1 := by
      simpa [Matrix.col_apply] using congrFun h2_pair1.1 0
    have hsub_zero :
        (fun i : Fin 3 ↦ if i = 0 then (1 : ZMod 2) else 0) -
          ((if (0 : Fin 3) = 0 then (1 : ZMod 2) else 0) /
            (reducePrefixPair exampleBoundaryMatrix 2).1 0 1) •
              (reducePrefixPair exampleBoundaryMatrix 2).1.col 1 = 0 := by
      rw [h2_pair1.1, h01]
      ext i; fin_cases i <;> simp
    rw [reducePrefixPair_succ_of_lt _ (by decide)]
    change (reduceStepPair (reducePrefixPair exampleBoundaryMatrix 2).1
      (reducePrefixPair exampleBoundaryMatrix 2).2 2).2.col 2 = _
    rw [col_reduceStepPair_snd_self, reduceColPair_def, h2_rcol2, hpre2.2,
      reduceColPairFuel_succ_unique _ _ 2 _ _ 2 lowPivot?_e0_zmod2 (by decide)
        (h2_pair1.1 ▸ lowPivot?_e0_zmod2) huniq,
      hsub_zero, reduceColPairFuel_succ, lowPivot?_zero, h2_pair1.2, h01]
    ext i; fin_cases i <;> simp [Matrix.col_apply]
  rw [reduceMatrixV_def, reduceMatrixPair_def]
  ext i j
  rw [Matrix.of_apply]
  change (reducePrefixPair exampleBoundaryMatrix 3).2.col j i = _
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [(col_reducePrefixPair_stabilize exampleBoundaryMatrix 1 3 (by decide)
      (j := 0) (by decide)).2, h1_pair0.2]
    fin_cases i <;> simp [Matrix.col_apply]
  · rw [(col_reducePrefixPair_stabilize exampleBoundaryMatrix 2 3 (by decide)
      (j := 1) (by decide)).2, h2_pair1.2]
    fin_cases i <;> simp [Matrix.col_apply]
  · rw [h3_vcol2]
    fin_cases i <;> simp

/-- `exampleBoundaryMatrix * reduceMatrixV exampleBoundaryMatrix` equals
`reduceMatrix exampleBoundaryMatrix`. -/
theorem exampleBoundaryMatrix_mul_reduceMatrixV :
    exampleBoundaryMatrix * reduceMatrixV exampleBoundaryMatrix =
      reduceMatrix exampleBoundaryMatrix :=
  mul_reduceMatrixV_eq exampleBoundaryMatrix

/-- Entry witness on `exampleBoundaryMatrix`: `V 0 2 = 0` (matching column `0` being zero in
`reduceMatrix exampleBoundaryMatrix`), `V 1 2 = 1 ≠ 0`, and `V ≠ 1`. -/
theorem reduceMatrixV_exampleBoundaryMatrix_entries :
    (reduceMatrixV exampleBoundaryMatrix) 0 2 = 0 ∧
      (reduceMatrixV exampleBoundaryMatrix) 1 2 = 1 ∧
      reduceMatrixV exampleBoundaryMatrix ≠ 1 := by
  rw [reduceMatrixV_exampleBoundaryMatrix]
  refine ⟨by simp, by simp, fun h ↦ ?_⟩
  have h12 := congrFun (congrFun h 1) 2
  simp at h12

/-- Concrete $4 \times 4$ strictly upper-triangular boundary matrix over `ZMod 2` with columns
`0, 0, e₀ + e₁, e₁`, exhibiting collision between columns `2` and `3` and nested persistence
pairs `(1, 2)` inside `(0, 3)`. -/
def exampleNestedBoundaryMatrix : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ (j = 2 ∨ j = 3)) then 1 else 0

/-- `exampleNestedBoundaryMatrix` is strictly upper-triangular. -/
theorem exampleNestedBoundaryMatrix_strictlyUpperTriangular :
    ∀ i j : Fin 4, exampleNestedBoundaryMatrix i j ≠ 0 → i < j := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [exampleNestedBoundaryMatrix] at hij ⊢

/-- `exampleNestedBoundaryMatrix` satisfies the boundary condition `D * D = 0`. -/
theorem exampleNestedBoundaryMatrix_sq :
    exampleNestedBoundaryMatrix * exampleNestedBoundaryMatrix = 0 := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [exampleNestedBoundaryMatrix, Matrix.mul_apply, Fin.sum_univ_four]

private lemma lowPivot?_e0_fin4 :
    lowPivot? (fun i : Fin 4 ↦ if i = 0 then (1 : ZMod 2) else 0) = some 0 := by
  rw [lowPivot?_eq_some_iff]
  refine ⟨by simp, fun k hk ↦ ?_⟩
  fin_cases k <;> simp at hk ⊢

private lemma lowPivot?_e01_fin4 :
    lowPivot? (fun i : Fin 4 ↦ if i = 0 ∨ i = 1 then (1 : ZMod 2) else 0) = some 1 := by
  rw [lowPivot?_eq_some_iff]
  refine ⟨by simp, fun k hk ↦ ?_⟩
  fin_cases k <;> simp at hk ⊢

private lemma lowPivot?_e1_fin4 :
    lowPivot? (fun i : Fin 4 ↦ if i = 1 then (1 : ZMod 2) else 0) = some 1 := by
  rw [lowPivot?_eq_some_iff]
  refine ⟨by simp, fun k hk ↦ ?_⟩
  fin_cases k <;> simp at hk ⊢

private lemma reducePrefixPair_exampleNestedBoundaryMatrix :
    (reduceMatrixPair exampleNestedBoundaryMatrix).1 =
        Matrix.of (fun i j : Fin 4 ↦
          if (i = 0 ∧ (j = 2 ∨ j = 3)) ∨ (i = 1 ∧ j = 2) then 1 else 0) ∧
      (reduceMatrixPair exampleNestedBoundaryMatrix).2 =
        Matrix.of (fun i j : Fin 4 ↦ if i = j ∨ (i = 2 ∧ j = 3) then 1 else 0) := by
  have hcol0_eq : exampleNestedBoundaryMatrix.col 0 = 0 := by
    ext i; fin_cases i <;> simp [exampleNestedBoundaryMatrix, Matrix.col_apply]
  have hcol1_eq : exampleNestedBoundaryMatrix.col 1 = 0 := by
    ext i; fin_cases i <;> simp [exampleNestedBoundaryMatrix, Matrix.col_apply]
  have hcol2_eq :
      exampleNestedBoundaryMatrix.col 2 =
        fun i : Fin 4 ↦ if i = 0 ∨ i = 1 then (1 : ZMod 2) else 0 := by
    ext i; fin_cases i <;> simp [exampleNestedBoundaryMatrix, Matrix.col_apply]
  have hcol3_eq :
      exampleNestedBoundaryMatrix.col 3 = fun i : Fin 4 ↦ if i = 1 then (1 : ZMod 2) else 0 := by
    ext i; fin_cases i <;> simp [exampleNestedBoundaryMatrix, Matrix.col_apply]
  -- Step 1: columns 0 and 1 are zero, so steps 0 and 1 leave R and V columns unchanged.
  have h1_pair0 :
      (reducePrefixPair exampleNestedBoundaryMatrix 1).1.col 0 = 0 ∧
        (reducePrefixPair exampleNestedBoundaryMatrix 1).2.col 0 =
          (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)).col 0 :=
    reducePrefixPair_step_of_col_eq_zero exampleNestedBoundaryMatrix (q := 0) (by decide) hcol0_eq
  have h2_col0 : (reducePrefixPair exampleNestedBoundaryMatrix 2).1.col 0 = 0 := by
    rw [(col_reducePrefixPair_stabilize exampleNestedBoundaryMatrix 1 2 (by decide) (by decide)).1,
      h1_pair0.1]
  have h2_pair1 :
      (reducePrefixPair exampleNestedBoundaryMatrix 2).1.col 1 = 0 ∧
        (reducePrefixPair exampleNestedBoundaryMatrix 2).2.col 1 =
          (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)).col 1 :=
    reducePrefixPair_step_of_col_eq_zero exampleNestedBoundaryMatrix (q := 1) (by decide) hcol1_eq
  have h3_col0 : (reducePrefixPair exampleNestedBoundaryMatrix 3).1.col 0 = 0 := by
    rw [(col_reducePrefixPair_stabilize exampleNestedBoundaryMatrix 2 3 (by decide)
      (j := 0) (by decide)).1, h2_col0]
  have h3_col1 : (reducePrefixPair exampleNestedBoundaryMatrix 3).1.col 1 = 0 := by
    rw [(col_reducePrefixPair_stabilize exampleNestedBoundaryMatrix 2 3 (by decide)
      (j := 1) (by decide)).1, h2_pair1.1]
  -- Step 2: column 2 has low pivot 1 with no earlier match.
  have h3_pair2 :
      (reducePrefixPair exampleNestedBoundaryMatrix 3).1.col 2 =
          (fun i : Fin 4 ↦ if i = 0 ∨ i = 1 then (1 : ZMod 2) else 0) ∧
        (reducePrefixPair exampleNestedBoundaryMatrix 3).2.col 2 =
          (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)).col 2 := by
    have hnomatch : ∀ k : Fin 4, k < 2 →
        lowPivot? ((reducePrefixPair exampleNestedBoundaryMatrix 2).1.col k) ≠ some 1 := by
      intro k hk
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk ⊢
      · rw [h2_col0, lowPivot?_zero]; simp
      · rw [h2_pair1.1, lowPivot?_zero]; simp
      · exact absurd hk (by decide)
      · exact absurd hk (by decide)
    simpa [hcol2_eq] using reducePrefixPair_step_of_no_match exampleNestedBoundaryMatrix
      (q := 2) (by decide) (hcol2_eq ▸ lowPivot?_e01_fin4) hnomatch
  -- Step 3: column 3 cancels pivot 1 against column 2, leaving low pivot 0 and V 2 3 = 1.
  have h4_pair3 :
      (reducePrefixPair exampleNestedBoundaryMatrix 4).1.col 3 =
          (fun i : Fin 4 ↦ if i = 0 then (1 : ZMod 2) else 0) ∧
        (reducePrefixPair exampleNestedBoundaryMatrix 4).2.col 3 =
          fun i : Fin 4 ↦ if i = 2 ∨ i = 3 then (1 : ZMod 2) else 0 := by
    have hpre3 := col_reducePrefixPair_of_le exampleNestedBoundaryMatrix 3 le_rfl (j := 3)
    have h3_rcol3 :
        (reducePrefixPair exampleNestedBoundaryMatrix 3).1.col 3 =
          fun i : Fin 4 ↦ if i = 1 then (1 : ZMod 2) else 0 := hpre3.1.trans hcol3_eq
    have huniq : ∀ k : Fin 4, k < 3 →
        lowPivot? ((reducePrefixPair exampleNestedBoundaryMatrix 3).1.col k) = some 1 → k = 2 := by
      intro k hk hkpiv
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk hkpiv ⊢
      · rw [h3_col0, lowPivot?_zero] at hkpiv; cases hkpiv
      · rw [h3_col1, lowPivot?_zero] at hkpiv; cases hkpiv
      · exact absurd hk (by decide)
    have h12 : (reducePrefixPair exampleNestedBoundaryMatrix 3).1 1 2 = 1 := by
      simpa [Matrix.col_apply] using congrFun h3_pair2.1 1
    have hsub_r :
        (fun i : Fin 4 ↦ if i = 1 then (1 : ZMod 2) else 0) -
          ((if (1 : Fin 4) = 1 then (1 : ZMod 2) else 0) /
            (reducePrefixPair exampleNestedBoundaryMatrix 3).1 1 2) •
              (reducePrefixPair exampleNestedBoundaryMatrix 3).1.col 2 =
          fun i : Fin 4 ↦ if i = 0 then (1 : ZMod 2) else 0 := by
      rw [h3_pair2.1, h12]; ext i; fin_cases i <;> simp
    have hsub_v :
        (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)).col 3 -
          ((if (1 : Fin 4) = 1 then (1 : ZMod 2) else 0) /
            (reducePrefixPair exampleNestedBoundaryMatrix 3).1 1 2) •
              (reducePrefixPair exampleNestedBoundaryMatrix 3).2.col 2 =
          fun i : Fin 4 ↦ if i = 2 ∨ i = 3 then (1 : ZMod 2) else 0 := by
      rw [h3_pair2.2, h12]; ext i; fin_cases i <;> simp [Matrix.col_apply]
    have hnomatch0 : ∀ k : Fin 4, k < 3 →
        lowPivot? ((reducePrefixPair exampleNestedBoundaryMatrix 3).1.col k) ≠ some 0 := by
      intro k hk hkpiv
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk hkpiv
      · rw [h3_col0, lowPivot?_zero] at hkpiv; cases hkpiv
      · rw [h3_col1, lowPivot?_zero] at hkpiv; cases hkpiv
      · rw [h3_pair2.1, lowPivot?_e01_fin4] at hkpiv; cases hkpiv
      · exact absurd hk (by decide)
    have hstep := reduceColPairFuel_succ_unique
      (reducePrefixPair exampleNestedBoundaryMatrix 3).1
      (reducePrefixPair exampleNestedBoundaryMatrix 3).2 3
      (fun i : Fin 4 ↦ if i = 1 then (1 : ZMod 2) else 0)
      ((1 : Matrix (Fin 4) (Fin 4) (ZMod 2)).col 3) 3 lowPivot?_e1_fin4
      (by decide) (h3_pair2.1 ▸ lowPivot?_e01_fin4) huniq
    rw [hsub_r, hsub_v, reduceColPairFuel_succ_no_match _ _ _ _ _ _ lowPivot?_e0_fin4 hnomatch0]
      at hstep
    rw [reducePrefixPair_succ_of_lt _ (q := 3) (by decide)]
    have hstep_fst :
        (reduceStepPair (reducePrefixPair exampleNestedBoundaryMatrix 3).1
          (reducePrefixPair exampleNestedBoundaryMatrix 3).2 ⟨3, by decide⟩).1.col 3 =
          fun i : Fin 4 ↦ if i = 0 then (1 : ZMod 2) else 0 := by
      rw [reduceStepPair_fst]
      change (reduceStep (reducePrefixPair exampleNestedBoundaryMatrix 3).1 3).col 3 = _
      rw [col_reduceStep_self,
        ← reduceColPair_fst (V := (reducePrefixPair exampleNestedBoundaryMatrix 3).2),
        reduceColPair_def, h3_rcol3, hpre3.2, hstep]
    have hstep_snd :
        (reduceStepPair (reducePrefixPair exampleNestedBoundaryMatrix 3).1
          (reducePrefixPair exampleNestedBoundaryMatrix 3).2 ⟨3, by decide⟩).2.col 3 =
          fun i : Fin 4 ↦ if i = 2 ∨ i = 3 then (1 : ZMod 2) else 0 := by
      change (reduceStepPair (reducePrefixPair exampleNestedBoundaryMatrix 3).1
        (reducePrefixPair exampleNestedBoundaryMatrix 3).2 3).2.col 3 = _
      rw [col_reduceStepPair_snd_self, reduceColPair_def, h3_rcol3, hpre3.2, hstep]
    exact ⟨hstep_fst, hstep_snd⟩
  rw [reduceMatrixPair_def]
  constructor <;> ext i j <;> rw [Matrix.of_apply]
  · change (reducePrefixPair exampleNestedBoundaryMatrix 4).1.col j i = _
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [(col_reducePrefixPair_stabilize exampleNestedBoundaryMatrix 1 4
        (by decide) (j := 0) (by decide)).1, h1_pair0.1]
      fin_cases i <;> simp
    · rw [(col_reducePrefixPair_stabilize exampleNestedBoundaryMatrix 2 4
        (by decide) (j := 1) (by decide)).1, h2_pair1.1]
      fin_cases i <;> simp
    · rw [(col_reducePrefixPair_stabilize exampleNestedBoundaryMatrix 3 4
        (by decide) (j := 2) (by decide)).1, h3_pair2.1]
      fin_cases i <;> simp
    · rw [h4_pair3.1]
      fin_cases i <;> simp
  · change (reducePrefixPair exampleNestedBoundaryMatrix 4).2.col j i = _
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [(col_reducePrefixPair_stabilize exampleNestedBoundaryMatrix 1 4
        (by decide) (j := 0) (by decide)).2, h1_pair0.2]
      fin_cases i <;> simp [Matrix.col_apply]
    · rw [(col_reducePrefixPair_stabilize exampleNestedBoundaryMatrix 2 4
        (by decide) (j := 1) (by decide)).2, h2_pair1.2]
      fin_cases i <;> simp [Matrix.col_apply]
    · rw [(col_reducePrefixPair_stabilize exampleNestedBoundaryMatrix 3 4
        (by decide) (j := 2) (by decide)).2, h3_pair2.2]
      fin_cases i <;> simp [Matrix.col_apply]
    · rw [h4_pair3.2]
      fin_cases i <;> simp

/-- Computed reduced matrix `reduceMatrix exampleNestedBoundaryMatrix`. -/
theorem reduceMatrix_exampleNestedBoundaryMatrix :
    reduceMatrix exampleNestedBoundaryMatrix =
      Matrix.of fun i j : Fin 4 ↦
        if (i = 0 ∧ (j = 2 ∨ j = 3)) ∨ (i = 1 ∧ j = 2) then 1 else 0 := by
  rw [← reduceMatrixPair_fst_eq_reduceMatrix]
  exact reducePrefixPair_exampleNestedBoundaryMatrix.1

/-- Computed column-operations matrix `reduceMatrixV exampleNestedBoundaryMatrix`. -/
theorem reduceMatrixV_exampleNestedBoundaryMatrix :
    reduceMatrixV exampleNestedBoundaryMatrix =
      Matrix.of fun i j : Fin 4 ↦ if i = j ∨ (i = 2 ∧ j = 3) then 1 else 0 := by
  rw [reduceMatrixV_def]
  exact reducePrefixPair_exampleNestedBoundaryMatrix.2

/-- Low pivots of columns `2` and `3` in `reduceMatrix exampleNestedBoundaryMatrix`, exhibiting
nested persistence pairs `(1, 2)` inside `(0, 3)`. -/
theorem reduceMatrix_exampleNestedBoundaryMatrix_pivots :
    lowPivot? ((reduceMatrix exampleNestedBoundaryMatrix).col 2) = some 1 ∧
      lowPivot? ((reduceMatrix exampleNestedBoundaryMatrix).col 3) = some 0 := by
  rw [reduceMatrix_exampleNestedBoundaryMatrix]
  have hc2 :
      (Matrix.of fun i j : Fin 4 ↦
          if (i = 0 ∧ (j = 2 ∨ j = 3)) ∨ (i = 1 ∧ j = 2) then (1 : ZMod 2) else 0).col 2 =
        fun i : Fin 4 ↦ if i = 0 ∨ i = 1 then (1 : ZMod 2) else 0 := by
    ext i
    fin_cases i <;> simp [Matrix.col_apply]
  have hc3 :
      (Matrix.of fun i j : Fin 4 ↦
          if (i = 0 ∧ (j = 2 ∨ j = 3)) ∨ (i = 1 ∧ j = 2) then (1 : ZMod 2) else 0).col 3 =
        fun i : Fin 4 ↦ if i = 0 then (1 : ZMod 2) else 0 := by
    ext i
    fin_cases i <;> simp [Matrix.col_apply]
  rw [hc2, hc3, lowPivot?_e01_fin4, lowPivot?_e0_fin4]
  exact ⟨rfl, rfl⟩

/-- Entry and factorization witness on `exampleNestedBoundaryMatrix`: `D * V = reduceMatrix D`,
`V` is upper-triangular with diagonal `1` and determinant `1`, `V 0 3 = 0`, `V 2 3 = 1 ≠ 0`,
and `V ≠ 1`. -/
theorem exampleNestedBoundaryMatrix_entries :
    exampleNestedBoundaryMatrix * reduceMatrixV exampleNestedBoundaryMatrix =
        reduceMatrix exampleNestedBoundaryMatrix ∧
      (reduceMatrixV exampleNestedBoundaryMatrix).IsUpperTriangular ∧
      (∀ i : Fin 4, (reduceMatrixV exampleNestedBoundaryMatrix) i i = 1) ∧
      (reduceMatrixV exampleNestedBoundaryMatrix).det = 1 ∧
      (reduceMatrixV exampleNestedBoundaryMatrix) 0 3 = 0 ∧
      (reduceMatrixV exampleNestedBoundaryMatrix) 2 3 = 1 ∧
      reduceMatrixV exampleNestedBoundaryMatrix ≠ 1 := by
  refine ⟨mul_reduceMatrixV_eq _, isUpperTriangular_reduceMatrixV _,
    diag_reduceMatrixV _, det_reduceMatrixV _, ?_, ?_, ?_⟩
  · rw [reduceMatrixV_exampleNestedBoundaryMatrix]
    simp
  · rw [reduceMatrixV_exampleNestedBoundaryMatrix]
    simp
  · intro h
    have h23 := congrFun (congrFun h 2) 3
    rw [reduceMatrixV_exampleNestedBoundaryMatrix] at h23
    simp at h23

end Witness

end AlgebraicTopology
