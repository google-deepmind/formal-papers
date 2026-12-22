module

public import PaperLib.NumericalAnalysis.LinearAlgebra.InPlaceLU
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian Elimination, Schur Complements, LU Factorization, and Growth Factor

Reusable numerical linear algebra infrastructure for unpivoted Gaussian elimination over arbitrary
fields and normed fields:

1. **Gaussian elimination steps and iterates**: `Matrix.geStep` and `Matrix.geIter` freezing rows
   and columns `≤ k`, entry freezing invariants (`Matrix.geIter_eq_self_of_le`,
   `Matrix.geIter_eq_min`), and equivariance under field homomorphisms, scaling, negation,
   transpose, and conjugate transpose.
2. **Schur complements, principal submatrices, and Schur lifting**: `Matrix.schurComplement0`,
   leading principal and trailing Schur-complement commutativity (`Matrix.geIter_submatrix_succ`,
   `Matrix.geIter_submatrix_castLE`), reverse one-step Schur lift `Matrix.geLift` with its
   determinant formula `Matrix.det_geLift`, and block-diagonal unit embedding
   `Matrix.geBlockDiagOne`.
3. **Nonzero pivots, unpivoted LU factorization, determinant, and uniqueness**:
   `Matrix.HasNonzeroPivots`, `Matrix.geLower` (`Matrix.IsUnitLowerTriangular`),
   `Matrix.geUpper` (`Matrix.IsUpperTriangular`), exact factorization
   `Matrix.geLower_mul_geUpper_eq`, pivot-product determinant `Matrix.det_eq_prod_pivots`,
   diagonal-scaling uniqueness `Matrix.exists_diagonal_mul_eq_of_lu_eq`, unit-lower LU uniqueness
   `Matrix.eq_of_lu_eq_lu`, and the full equivalence `Matrix.hasNonzeroPivots_iff_exists_lu`.
4. **Entrywise max norms and Gaussian elimination growth factor**: `Matrix.geMaxNorm`,
   `Matrix.geTraceMaxNorm`, `Matrix.growthFactor`, and `Matrix.growthFactorSup`, active-submatrix
   supremum reduction `Matrix.growthFactor_num_eq_sup_ge`, lower bound `1 ≤ growthFactor A`,
   invariance under scaling, isometric field homomorphisms, and transpose, block-diagonal embedding
   bounds, and concrete `[Nontrivial]` witnesses on `Fin 2` over `ℝ`.

## Main declarations

* `Matrix.geStep`, `Matrix.geStep_def`, `Matrix.geIter`, `Matrix.geIter_zero`,
  `Matrix.geIter_succ`, `Matrix.geIter_eq_self_of_le`, `Matrix.geIter_eq_min`, `Matrix.geIter_map`,
  `Matrix.geIter_smul`, `Matrix.geIter_neg`, `Matrix.geIter_transpose`,
  `Matrix.geIter_conjTranspose`.
* `Matrix.schurComplement0`, `Matrix.geIter_submatrix_succ`, `Matrix.geIter_submatrix_castLE`,
  `Matrix.geLift`, `Matrix.geIter_geLift_succ_submatrix`, `Matrix.det_geLift`,
  `Matrix.geBlockDiagOne`, `Matrix.geIter_geBlockDiagOne_succ`, `Matrix.det_geBlockDiagOne`,
  `Matrix.isUnit_geBlockDiagOne_iff`.
* `Matrix.HasNonzeroPivots`, `Matrix.geLower`, `Matrix.geUpper`,
  `Matrix.isUnitLowerTriangular_geLower`, `Matrix.isUpperTriangular_geUpper`,
  `Matrix.geLower_mul_geUpper_eq`, `Matrix.det_eq_prod_pivots`,
  `Matrix.isUnit_det_of_hasNonzeroPivots`, `Matrix.exists_diagonal_mul_eq_of_lu_eq`,
  `Matrix.eq_of_lu_eq_lu`, `Matrix.hasNonzeroPivots_of_lu_factorization`,
  `Matrix.hasNonzeroPivots_iff_exists_lu`.
* `Matrix.geMaxNorm`, `Matrix.geTraceMaxNorm`, `Matrix.growthFactor`, `Matrix.growthFactorSup`,
  `Matrix.growthFactor_num_eq_sup_ge`, `Matrix.le_growthFactor_of_entry`,
  `Matrix.one_le_growthFactor`, `Matrix.growthFactor_one`, `Matrix.growthFactor_smul`,
  `Matrix.growthFactor_map_isometry`, `Matrix.growthFactor_transpose`,
  `Matrix.growthFactor_geBlockDiagOne_le`, `Matrix.growthFactor_geBlockDiagOne`,
  `Matrix.growthFactor_submatrix_castLE_le`, `Matrix.le_growthFactorSup`,
  `Matrix.growthFactorSup_mono`.

## References

* Alan Edelman, John Urschel, *Some New Results on the Maximum Growth Factor in Gaussian
  Elimination*, arXiv:2303.04892 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### Section 1: Gaussian Elimination Steps and Iterates -/

section StepsAndIterates

variable {n : ℕ} {K : Type*} [Field K]

/-- Single step of 0-indexed unpivoted Gaussian elimination at pivot index `k`: when `k < n`,
entries `(i, j)` with `k < i.val` and `k < j.val` are updated by Schur subtraction
`M i j - M i ⟨k, hk⟩ * M ⟨k, hk⟩ j / M ⟨k, hk⟩ ⟨k, hk⟩`, while rows and columns `≤ k` are frozen;
when `n ≤ k`, `M` is returned unchanged. -/
def geStep (M : Matrix (Fin n) (Fin n) K) (k : ℕ) : Matrix (Fin n) (Fin n) K :=
  if hk : k < n then
    Matrix.of fun i j ↦
      if k < i.val ∧ k < j.val then
        M i j - M i ⟨k, hk⟩ * M ⟨k, hk⟩ j / M ⟨k, hk⟩ ⟨k, hk⟩
      else M i j
  else M

theorem geStep_def (M : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    geStep M k =
      if hk : k < n then
        Matrix.of fun i j ↦
          if k < i.val ∧ k < j.val then
            M i j - M i ⟨k, hk⟩ * M ⟨k, hk⟩ j / M ⟨k, hk⟩ ⟨k, hk⟩
          else M i j
      else M := rfl

theorem geStep_apply (M : Matrix (Fin n) (Fin n) K) (k : ℕ) (i j : Fin n) :
    geStep M k i j =
      if hk : k < n then
        if k < i.val ∧ k < j.val then
          M i j - M i ⟨k, hk⟩ * M ⟨k, hk⟩ j / M ⟨k, hk⟩ ⟨k, hk⟩
        else M i j
      else M i j := by
  by_cases hk : k < n
  · simp [geStep_def, hk]
  · simp [geStep_def, hk]

@[simp]
theorem geStep_of_le (M : Matrix (Fin n) (Fin n) K) {k : ℕ} (hk : n ≤ k) :
    geStep M k = M := by
  simp [geStep_def, not_lt.mpr hk]

theorem geStep_apply_of_lt (M : Matrix (Fin n) (Fin n) K) {k : ℕ} {hk : k < n}
    {i j : Fin n} (hi : k < i.val) (hj : k < j.val) :
    geStep M k i j = M i j - M i ⟨k, hk⟩ * M ⟨k, hk⟩ j / M ⟨k, hk⟩ ⟨k, hk⟩ := by
  simp [geStep_apply, hk, hi, hj]

theorem geStep_apply_of_le_left (M : Matrix (Fin n) (Fin n) K) {k : ℕ}
    {i : Fin n} (j : Fin n) (hi : i.val ≤ k) :
    geStep M k i j = M i j := by
  rw [geStep_apply]; split_ifs with hk hlt
  · exact (not_lt_of_ge hi hlt.1).elim
  all_goals rfl

theorem geStep_apply_of_le_right (M : Matrix (Fin n) (Fin n) K) {k : ℕ}
    (i : Fin n) {j : Fin n} (hj : j.val ≤ k) :
    geStep M k i j = M i j := by
  rw [geStep_apply]; split_ifs with hk hlt
  · exact (not_lt_of_ge hj hlt.2).elim
  all_goals rfl

@[simp]
theorem geStep_zero_matrix (k : ℕ) : geStep (0 : Matrix (Fin n) (Fin n) K) k = 0 := by
  ext i j; rw [geStep_apply]; split_ifs <;> simp

@[simp]
theorem geStep_one (k : ℕ) : geStep (1 : Matrix (Fin n) (Fin n) K) k = 1 := by
  ext i j; rw [geStep_apply]; split_ifs with hk hlt
  · have hi : i ≠ ⟨k, hk⟩ := fun h ↦ by simp [h] at hlt
    simp [Matrix.one_apply, hi]
  all_goals rfl

theorem geStep_map {L : Type*} [Field L] (f : K →+* L)
    (M : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    geStep (M.map f) k = (geStep M k).map f := by
  ext i j; simp only [geStep_apply, Matrix.map_apply]
  split_ifs <;> simp [map_sub, map_mul, map_div₀]

theorem geStep_smul (c : K) (M : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    geStep (c • M) k = c • geStep M k := by
  by_cases hc : c = 0
  · subst hc; simp
  · ext i j
    simp only [geStep_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs with hk hlt
    · by_cases hp : M ⟨k, hk⟩ ⟨k, hk⟩ = 0
      · simp [hp]
      · field_simp [hc, hp]
    · rfl
    · rfl

theorem geStep_neg (M : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    geStep (-M) k = -geStep M k := by
  simpa using geStep_smul (-1 : K) M k

theorem geStep_transpose (M : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    (geStep M k)ᵀ = geStep Mᵀ k := by
  ext i j
  by_cases hk : k < n
  · simp only [Matrix.transpose_apply, geStep_apply, hk, ↓reduceDIte]
    split_ifs with h1 h2 h2
    · rw [mul_comm (M j ⟨k, hk⟩)]
    · exact (h2 ⟨h1.2, h1.1⟩).elim
    · exact (h1 ⟨h2.2, h2.1⟩).elim
    · rfl
  · simp [geStep_apply, hk]

theorem geStep_conjTranspose [StarRing K] (M : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    (geStep M k)ᴴ = geStep Mᴴ k := by
  ext i j
  by_cases hk : k < n
  · simp only [Matrix.conjTranspose_apply, geStep_apply, hk, ↓reduceDIte]
    split_ifs with h1 h2 h2
    · simp only [star_sub, star_div₀, star_mul]
    · exact (h2 ⟨h1.2, h1.1⟩).elim
    · exact (h1 ⟨h2.2, h2.1⟩).elim
    · rfl
  · simp [geStep_apply, hk]

/-- Sequence of unpivoted Gaussian elimination iterates starting from `A`: `geIter A 0 = A` and
`geIter A (k + 1) = geStep (geIter A k) k`. -/
def geIter (A : Matrix (Fin n) (Fin n) K) : ℕ → Matrix (Fin n) (Fin n) K
  | 0 => A
  | k + 1 => geStep (geIter A k) k

theorem geIter_def (A : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    geIter A k = Nat.rec A (fun m M ↦ geStep M m) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change geStep (geIter A k) k = geStep (Nat.rec A (fun m M ↦ geStep M m) k) k
      rw [ih]

@[simp]
theorem geIter_zero (A : Matrix (Fin n) (Fin n) K) : geIter A 0 = A := rfl

theorem geIter_succ (A : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    geIter A (k + 1) = geStep (geIter A k) k := rfl

/-- Entries with `i.val ≤ k` or `j.val ≤ k` are frozen from iterate `k` onwards. -/
theorem geIter_eq_self_of_le (A : Matrix (Fin n) (Fin n) K) {k t : ℕ} (hkt : k ≤ t)
    {i j : Fin n} (hij : i.val ≤ k ∨ j.val ≤ k) :
    geIter A t i j = geIter A k i j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkt
  induction d with
  | zero => simp
  | succ d ih =>
      rw [← add_assoc, geIter_succ]
      rcases hij with hi | hj
      · rw [geStep_apply_of_le_left _ _ (le_trans hi (Nat.le_add_right k d)),
          ih (Nat.le_add_right k d)]
      · rw [geStep_apply_of_le_right _ _ (le_trans hj (Nat.le_add_right k d)),
          ih (Nat.le_add_right k d)]

/-- Once `min i.val j.val ≤ k`, entry `(i, j)` of `geIter A k` equals its stabilized value
`geIter A (min i.val j.val) i j`. -/
theorem geIter_eq_min (A : Matrix (Fin n) (Fin n) K) {k : ℕ} {i j : Fin n}
    (hk : min i.val j.val ≤ k) :
    geIter A k i j = geIter A (min i.val j.val) i j := by
  refine geIter_eq_self_of_le A hk ?_
  rcases le_total i.val j.val with hij | hji
  · exact Or.inl (by simp [hij])
  · exact Or.inr (by simp [hji])

theorem geIter_eq_of_le (A : Matrix (Fin n) (Fin n) K) {t : ℕ} (ht : n ≤ t) :
    geIter A t = geIter A n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero => simp
  | succ d ih =>
      rw [← add_assoc, geIter_succ, geStep_of_le _ (Nat.le_add_right n d),
        ih (Nat.le_add_right n d)]

theorem geIter_eq_of_pred_le (A : Matrix (Fin n) (Fin n) K) {t : ℕ} (ht : n - 1 ≤ t) :
    geIter A t = geIter A (n - 1) := by
  ext i j
  exact geIter_eq_self_of_le A ht (Or.inl (Nat.le_pred_of_lt i.isLt))

@[simp]
theorem geIter_zero_matrix (k : ℕ) : geIter (0 : Matrix (Fin n) (Fin n) K) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [geIter_succ, ih, geStep_zero_matrix]

@[simp]
theorem geIter_one (k : ℕ) : geIter (1 : Matrix (Fin n) (Fin n) K) k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [geIter_succ, ih, geStep_one]

theorem geIter_map {L : Type*} [Field L] (f : K →+* L)
    (A : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    geIter (A.map f) k = (geIter A k).map f := by
  induction k with
  | zero => rfl
  | succ k ih => rw [geIter_succ, geIter_succ, ih, geStep_map]

theorem geIter_smul (c : K) (A : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    geIter (c • A) k = c • geIter A k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [geIter_succ, geIter_succ, ih, geStep_smul]

@[simp]
theorem geIter_neg (A : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    geIter (-A) k = -geIter A k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [geIter_succ, geIter_succ, ih, geStep_neg]

theorem geIter_transpose (A : Matrix (Fin n) (Fin n) K) (t : ℕ) :
    (geIter A t)ᵀ = geIter Aᵀ t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [geIter_succ, geIter_succ, geStep_transpose, ih]

theorem geIter_conjTranspose [StarRing K] (A : Matrix (Fin n) (Fin n) K) (t : ℕ) :
    (geIter A t)ᴴ = geIter Aᴴ t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [geIter_succ, geIter_succ, geStep_conjTranspose, ih]

end StepsAndIterates

/-! ### Section 2: Schur Complements, Principal Submatrices, and Schur Lifting -/

section SchurAndLift

variable {n : ℕ} {K : Type*} [Field K]

/-- One-step Schur complement obtained by eliminating index `0` via `geStep A 0` and restricting
to trailing indices `Fin.succ`. -/
def schurComplement0 (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Matrix (Fin n) (Fin n) K :=
  (geStep A 0).submatrix Fin.succ Fin.succ

theorem schurComplement0_def (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    schurComplement0 A = (geStep A 0).submatrix Fin.succ Fin.succ := rfl

@[simp, grind =]
theorem schurComplement0_apply (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i j : Fin n) :
    schurComplement0 A i j = A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0 := by
  simp [schurComplement0_def, geStep_apply]

theorem schurComplement0_map {L : Type*} [Field L] (f : K →+* L)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    schurComplement0 (A.map f) = (schurComplement0 A).map f := by
  ext i j; simp [schurComplement0_apply, map_sub, map_mul, map_div₀]

theorem schurComplement0_smul (c : K) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    schurComplement0 (c • A) = c • schurComplement0 A := by
  ext i j
  rw [schurComplement0_def, Matrix.submatrix_apply, geStep_smul]
  simp [schurComplement0_def]

theorem schurComplement0_transpose (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    (schurComplement0 A)ᵀ = schurComplement0 Aᵀ := by
  ext i j; simp [schurComplement0_apply, mul_comm]

theorem geStep_submatrix_succ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (k : ℕ) :
    geStep (M.submatrix Fin.succ Fin.succ) k = (geStep M (k + 1)).submatrix Fin.succ Fin.succ := by
  ext i j
  simp only [Matrix.submatrix_apply, geStep_apply]
  by_cases hk : k < n
  · have hk1 : k + 1 < n + 1 := Nat.succ_lt_succ hk
    simp only [hk, hk1, ↓reduceDIte, Fin.val_succ, Nat.add_lt_add_iff_right]
    split_ifs <;> rfl
  · have hk1 : ¬ k + 1 < n + 1 := fun h ↦ hk (Nat.lt_of_succ_lt_succ h)
    simp [hk, hk1]

/-- Gaussian elimination on `schurComplement0 A` matches the trailing `n × n` submatrix of
`geIter A (k + 1)` at every iterate `k`. -/
theorem geIter_submatrix_succ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (k : ℕ) :
    geIter (schurComplement0 A) k = (geIter A (k + 1)).submatrix Fin.succ Fin.succ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [geIter_succ, ih, geStep_submatrix_succ]; rfl

theorem geStep_submatrix_castLE {m n : ℕ} (hm : m ≤ n)
    (M : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    geStep (M.submatrix (Fin.castLE hm) (Fin.castLE hm)) k =
      (geStep M k).submatrix (Fin.castLE hm) (Fin.castLE hm) := by
  ext i j
  simp only [Matrix.submatrix_apply, geStep_apply]
  by_cases hkm : k < m
  · have hkn : k < n := lt_of_lt_of_le hkm hm
    simp only [hkm, hkn, ↓reduceDIte, Fin.val_castLE]
    split_ifs <;> rfl
  · by_cases hkn : k < n
    · have hik : ¬ k < i.val := fun h ↦ hkm (lt_trans h i.isLt)
      simp [hkm, hkn, hik]
    · simp [hkm, hkn]

/-- Leading principal `m × m` submatrices (`m ≤ n`) commute with `geIter` at every iterate `k`. -/
theorem geIter_submatrix_castLE {m n : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    geIter (A.submatrix (Fin.castLE hm) (Fin.castLE hm)) k =
      (geIter A k).submatrix (Fin.castLE hm) (Fin.castLE hm) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [geIter_succ, geIter_succ, ih, geStep_submatrix_castLE]

/-- Reverse one-step Schur lift building an `(n + 1) × (n + 1)` matrix from top-left pivot `p`,
column `c`, row `r`, and trailing Schur complement `M`: entry `(0, 0)` is `p`, `(0, j.succ)` is
`r j`, `(i.succ, 0)` is `c i`, and `(i.succ, j.succ)` is `M i j + c i * r j / p`. -/
def geLift (p : K) (c r : Fin n → K) (M : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases p r j) (fun i' ↦ Fin.cases (c i') (fun j' ↦ M i' j' + c i' * r j' / p) j) i

theorem geLift_def (p : K) (c r : Fin n → K) (M : Matrix (Fin n) (Fin n) K) :
    geLift p c r M = Matrix.of fun (i j : Fin (n + 1)) ↦
      Fin.cases (Fin.cases p r j)
        (fun i' ↦ Fin.cases (c i') (fun j' ↦ M i' j' + c i' * r j' / p) j) i := rfl

@[simp, grind =]
theorem geLift_apply_zero_zero (p : K) (c r : Fin n → K) (M : Matrix (Fin n) (Fin n) K) :
    geLift p c r M 0 0 = p := rfl

@[simp, grind =]
theorem geLift_apply_zero_succ (p : K) (c r : Fin n → K) (M : Matrix (Fin n) (Fin n) K)
    (j : Fin n) :
    geLift p c r M 0 j.succ = r j := rfl

@[simp, grind =]
theorem geLift_apply_succ_zero (p : K) (c r : Fin n → K) (M : Matrix (Fin n) (Fin n) K)
    (i : Fin n) :
    geLift p c r M i.succ 0 = c i := rfl

@[simp, grind =]
theorem geLift_apply_succ_succ (p : K) (c r : Fin n → K) (M : Matrix (Fin n) (Fin n) K)
    (i j : Fin n) :
    geLift p c r M i.succ j.succ = M i j + c i * r j / p := rfl

@[simp]
theorem schurComplement0_geLift (p : K) (c r : Fin n → K) (M : Matrix (Fin n) (Fin n) K) :
    schurComplement0 (geLift p c r M) = M := by
  ext i j; simp [schurComplement0_apply]

theorem geIter_geLift_one_submatrix (p : K) (c r : Fin n → K) (M : Matrix (Fin n) (Fin n) K) :
    (geIter (geLift p c r M) 1).submatrix Fin.succ Fin.succ = M := by
  rw [← geIter_submatrix_succ, geIter_zero, schurComplement0_geLift]

theorem geIter_geLift_succ_submatrix (p : K) (c r : Fin n → K)
    (M : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    (geIter (geLift p c r M) (k + 1)).submatrix Fin.succ Fin.succ = geIter M k := by
  rw [← geIter_submatrix_succ, schurComplement0_geLift]

theorem geIter_geLift_apply_zero_zero (p : K) (c r : Fin n → K)
    (M : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    geIter (geLift p c r M) k 0 0 = p := by
  rw [geIter_eq_self_of_le _ (Nat.zero_le k) (Or.inl le_rfl), geIter_zero, geLift_apply_zero_zero]

theorem geIter_geLift_apply_zero_succ (p : K) (c r : Fin n → K)
    (M : Matrix (Fin n) (Fin n) K) (k : ℕ) (j : Fin n) :
    geIter (geLift p c r M) k 0 j.succ = r j := by
  rw [geIter_eq_self_of_le _ (Nat.zero_le k) (Or.inl le_rfl), geIter_zero, geLift_apply_zero_succ]

theorem geIter_geLift_apply_succ_zero (p : K) (c r : Fin n → K)
    (M : Matrix (Fin n) (Fin n) K) (k : ℕ) (i : Fin n) :
    geIter (geLift p c r M) k i.succ 0 = c i := by
  rw [geIter_eq_self_of_le _ (Nat.zero_le k) (Or.inr le_rfl), geIter_zero, geLift_apply_succ_zero]

/-- Determinant of `geLift p c r M` for nonzero pivot `p`: `(geLift p c r M).det = p * M.det`. -/
theorem det_geLift {p : K} (hp : p ≠ 0) (c r : Fin n → K) (M : Matrix (Fin n) (Fin n) K) :
    (geLift p c r M).det = p * M.det := by
  let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
    { toFun := Sum.elim (fun _ ↦ 0) Fin.succ
      invFun := Fin.cases (Sum.inl 0) Sum.inr
      left_inv := fun x ↦ by
        rcases x with i | i
        · simp [Fin.eq_zero i]
        · simp
      right_inv := fun i ↦ by cases i using Fin.cases <;> simp }
  let P : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ ↦ p
  let B : Matrix (Fin 1) (Fin n) K := Matrix.of fun _ j ↦ r j
  let C : Matrix (Fin n) (Fin 1) K := Matrix.of fun i _ ↦ c i
  let D : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ M i j + c i * r j / p
  have hblk : (geLift p c r M).submatrix e e = fromBlocks P B C D := by
    ext (i | i) (j | j) <;> simp [e, P, B, C, D]
  have hmulP : (Matrix.of fun _ _ : Fin 1 ↦ p⁻¹) * P = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [P, Matrix.mul_apply, hp]
  have hinvP : Invertible P := invertibleOfLeftInverse P (Matrix.of fun _ _ ↦ p⁻¹) hmulP
  have hPinv : ⅟P = Matrix.of fun _ _ ↦ p⁻¹ := invOf_eq_left_inv hmulP
  have hschur : D - C * ⅟P * B = M := by
    ext i j
    simp only [D, C, B, hPinv, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply,
      Fin.sum_univ_one, div_eq_mul_inv]
    ring
  rw [← Matrix.det_submatrix_equiv_self e (geLift p c r M), hblk,
    Matrix.det_fromBlocks₁₁ P B C D, hschur, Matrix.det_unique]
  simp [P]

/-- Block-diagonal unit lift `[[1, 0], [0, A]]` embedding `Matrix (Fin n) (Fin n) K` into
`Matrix (Fin (n + 1)) (Fin (n + 1)) K`. -/
def geBlockDiagOne (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  geLift 1 0 0 A

theorem geBlockDiagOne_def (A : Matrix (Fin n) (Fin n) K) :
    geBlockDiagOne A = geLift 1 0 0 A := rfl

@[simp, grind =]
theorem geBlockDiagOne_apply_zero_zero (A : Matrix (Fin n) (Fin n) K) :
    geBlockDiagOne A 0 0 = 1 := rfl

@[simp, grind =]
theorem geBlockDiagOne_apply_zero_succ (A : Matrix (Fin n) (Fin n) K) (j : Fin n) :
    geBlockDiagOne A 0 j.succ = 0 := rfl

@[simp, grind =]
theorem geBlockDiagOne_apply_succ_zero (A : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    geBlockDiagOne A i.succ 0 = 0 := rfl

@[simp, grind =]
theorem geBlockDiagOne_apply_succ_succ (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    geBlockDiagOne A i.succ j.succ = A i j := by
  simp [geBlockDiagOne_def]

@[simp]
theorem geBlockDiagOne_one :
    geBlockDiagOne (1 : Matrix (Fin n) (Fin n) K) = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.one_apply, Fin.succ_inj, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

theorem geBlockDiagOne_mul (A B : Matrix (Fin n) (Fin n) K) :
    geBlockDiagOne A * geBlockDiagOne B = geBlockDiagOne (A * B) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ]

theorem geIter_geBlockDiagOne_succ (A : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    geIter (geBlockDiagOne A) (k + 1) = geBlockDiagOne (geIter A k) := by
  ext i j
  cases i using Fin.cases with
  | zero =>
      cases j using Fin.cases with
      | zero => exact geIter_geLift_apply_zero_zero 1 0 0 A (k + 1)
      | succ j => exact geIter_geLift_apply_zero_succ 1 0 0 A (k + 1) j
  | succ i =>
      cases j using Fin.cases with
      | zero => exact geIter_geLift_apply_succ_zero 1 0 0 A (k + 1) i
      | succ j =>
          change ((geIter (geLift 1 0 0 A) (k + 1)).submatrix Fin.succ Fin.succ) i j =
            geBlockDiagOne (geIter A k) i.succ j.succ
          rw [geIter_geLift_succ_submatrix, geBlockDiagOne_apply_succ_succ]

@[simp]
theorem det_geBlockDiagOne (A : Matrix (Fin n) (Fin n) K) :
    (geBlockDiagOne A).det = A.det := by
  rw [geBlockDiagOne_def, det_geLift one_ne_zero, one_mul]

@[simp]
theorem isUnit_geBlockDiagOne_iff (A : Matrix (Fin n) (Fin n) K) :
    IsUnit (geBlockDiagOne A) ↔ IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, det_geBlockDiagOne, ← Matrix.isUnit_iff_isUnit_det]

end SchurAndLift

/-! ### Section 3: Nonzero Pivots, Unpivoted LU Factorization, Determinant, and Uniqueness -/

section LUFactorization

variable {n : ℕ} {K : Type*} [Field K]

/-- Predicate asserting that all unpivoted Gaussian elimination pivots `geIter A k k k`
(`k : Fin n`) are nonzero. -/
def HasNonzeroPivots (A : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ k : Fin n, geIter A k k k ≠ 0

theorem hasNonzeroPivots_def (A : Matrix (Fin n) (Fin n) K) :
    HasNonzeroPivots A ↔ ∀ k : Fin n, geIter A k k k ≠ 0 := Iff.rfl

theorem hasNonzeroPivots_iff (A : Matrix (Fin n) (Fin n) K) :
    HasNonzeroPivots A ↔ ∀ k : Fin n, geIter A k k k ≠ 0 := Iff.rfl

@[simp]
theorem hasNonzeroPivots_zero (A : Matrix (Fin 0) (Fin 0) K) : HasNonzeroPivots A :=
  fun k ↦ k.elim0

theorem hasNonzeroPivots_succ_iff (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    HasNonzeroPivots A ↔ A 0 0 ≠ 0 ∧ HasNonzeroPivots (schurComplement0 A) := by
  refine ⟨fun h ↦ ⟨h 0, fun k ↦ ?_⟩, fun ⟨h0, hs⟩ k ↦ ?_⟩
  · rw [geIter_submatrix_succ]
    exact h k.succ
  · cases k using Fin.cases with
    | zero => exact h0
    | succ k =>
        change geIter A (k.val + 1) k.succ k.succ ≠ 0
        have hk := hs k
        rwa [geIter_submatrix_succ] at hk

theorem hasNonzeroPivots_submatrix_succ {A : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (hA : HasNonzeroPivots A) : HasNonzeroPivots (schurComplement0 A) :=
  (hasNonzeroPivots_succ_iff A).mp hA |>.2

theorem hasNonzeroPivots_submatrix_castLE {m n : ℕ} (hm : m ≤ n)
    {A : Matrix (Fin n) (Fin n) K} (hA : HasNonzeroPivots A) :
    HasNonzeroPivots (A.submatrix (Fin.castLE hm) (Fin.castLE hm)) := fun k ↦ by
  rw [geIter_submatrix_castLE]
  exact hA (Fin.castLE hm k)

@[simp]
theorem hasNonzeroPivots_geLift (p : K) (c r : Fin n → K) (M : Matrix (Fin n) (Fin n) K) :
    HasNonzeroPivots (geLift p c r M) ↔ p ≠ 0 ∧ HasNonzeroPivots M := by
  rw [hasNonzeroPivots_succ_iff, geLift_apply_zero_zero, schurComplement0_geLift]

@[simp]
theorem hasNonzeroPivots_geBlockDiagOne (A : Matrix (Fin n) (Fin n) K) :
    HasNonzeroPivots (geBlockDiagOne A) ↔ HasNonzeroPivots A := by
  simp [geBlockDiagOne_def]

@[simp]
theorem hasNonzeroPivots_map {L : Type*} [Field L] (f : K →+* L)
    (A : Matrix (Fin n) (Fin n) K) :
    HasNonzeroPivots (A.map f) ↔ HasNonzeroPivots A := by
  simp [hasNonzeroPivots_def, geIter_map, map_ne_zero_iff f (RingHom.injective f)]

theorem hasNonzeroPivots_smul {c : K} (hc : c ≠ 0) (A : Matrix (Fin n) (Fin n) K) :
    HasNonzeroPivots (c • A) ↔ HasNonzeroPivots A := by
  simp [hasNonzeroPivots_def, geIter_smul, hc]

@[simp]
theorem hasNonzeroPivots_transpose (A : Matrix (Fin n) (Fin n) K) :
    HasNonzeroPivots Aᵀ ↔ HasNonzeroPivots A := by
  simp [hasNonzeroPivots_def, ← geIter_transpose]

@[simp]
theorem hasNonzeroPivots_one : HasNonzeroPivots (1 : Matrix (Fin n) (Fin n) K) := fun k ↦ by
  simp [geIter_one]

/-- Lower triangular factor `L` produced by unpivoted Gaussian elimination: `(geLower A) i j` is
`geIter A j i j / geIter A j j j` when `j ≤ i`, and `0` otherwise. -/
def geLower (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ if j ≤ i then geIter A j i j / geIter A j j j else 0

theorem geLower_def (A : Matrix (Fin n) (Fin n) K) :
    geLower A = Matrix.of fun (i j : Fin n) ↦
      if j ≤ i then geIter A j i j / geIter A j j j else 0 := rfl

@[simp, grind =]
theorem geLower_apply (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    geLower A i j = if j ≤ i then geIter A j i j / geIter A j j j else 0 := rfl

/-- Upper triangular factor `U` produced by unpivoted Gaussian elimination: `(geUpper A) i j` is
`geIter A i i j` when `i ≤ j`, and `0` otherwise. -/
def geUpper (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ if i ≤ j then geIter A i i j else 0

theorem geUpper_def (A : Matrix (Fin n) (Fin n) K) :
    geUpper A = Matrix.of fun (i j : Fin n) ↦
      if i ≤ j then geIter A i i j else 0 := rfl

@[simp, grind =]
theorem geUpper_apply (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    geUpper A i j = if i ≤ j then geIter A i i j else 0 := rfl

theorem isUnitLowerTriangular_geLower {A : Matrix (Fin n) (Fin n) K} (hA : HasNonzeroPivots A) :
    (geLower A).IsUnitLowerTriangular := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
    simp [geLower_apply, not_le.mpr hij']
  · simp [geLower_apply, div_self (hA i)]

theorem isUpperTriangular_geUpper (A : Matrix (Fin n) (Fin n) K) :
    (geUpper A).IsUpperTriangular := fun i j hij ↦ by
  change j < i at hij
  simp [geUpper_apply, not_le.mpr hij]

private lemma geLower_submatrix_succ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    (geLower A).submatrix Fin.succ Fin.succ = geLower (schurComplement0 A) := by
  ext i j
  simp only [Matrix.submatrix_apply, geLower_apply, Fin.succ_le_succ_iff]
  split_ifs with hij
  · rw [geIter_submatrix_succ]; rfl
  · rfl

private lemma geUpper_submatrix_succ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    (geUpper A).submatrix Fin.succ Fin.succ = geUpper (schurComplement0 A) := by
  ext i j
  simp only [Matrix.submatrix_apply, geUpper_apply, Fin.succ_le_succ_iff]
  split_ifs with hij
  · rw [geIter_submatrix_succ]; rfl
  · rfl

/-- Exact unpivoted LU factorization from Gaussian elimination: when `HasNonzeroPivots A`,
`geLower A * geUpper A = A`. -/
theorem geLower_mul_geUpper_eq : ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) K},
    HasNonzeroPivots A → geLower A * geUpper A = A
  | 0, _, _ => by ext i; exact i.elim0
  | n + 1, A, hA => by
      obtain ⟨h0, hS⟩ := (hasNonzeroPivots_succ_iff A).mp hA
      have ih : geLower (schurComplement0 A) * geUpper (schurComplement0 A) =
          schurComplement0 A := geLower_mul_geUpper_eq hS
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      cases i using Fin.cases with
      | zero =>
          cases j using Fin.cases <;> simp [geLower_apply, geUpper_apply, div_self h0]
      | succ i =>
          cases j using Fin.cases with
          | zero => simp [geLower_apply, geUpper_apply, div_mul_cancel₀ _ h0]
          | succ j =>
              have hsum :
                  (∑ k : Fin n, geLower A i.succ k.succ * geUpper A k.succ j.succ) =
                    schurComplement0 A i j := by
                have h := congrFun (congrFun ih i) j
                simpa [← geLower_submatrix_succ A, ← geUpper_submatrix_succ A,
                  Matrix.mul_apply] using h
              rw [hsum, schurComplement0_apply]
              simp only [geLower_apply, Fin.zero_le, ↓reduceIte, Fin.val_zero, geIter_zero,
                geUpper_apply]
              ring

/-- Determinant of a matrix with nonzero pivots equals the product of its Gaussian elimination
pivots `∏ k : Fin n, geIter A k k k`. -/
theorem det_eq_prod_pivots {A : Matrix (Fin n) (Fin n) K} (hA : HasNonzeroPivots A) :
    A.det = ∏ k : Fin n, geIter A k k k := by
  calc A.det = (geLower A * geUpper A).det := by rw [geLower_mul_geUpper_eq hA]
    _ = (geLower A).det * (geUpper A).det := Matrix.det_mul _ _
    _ = 1 * ∏ k : Fin n, geUpper A k k := by
          rw [det_of_isUnitLowerTriangular (isUnitLowerTriangular_geLower hA),
            Matrix.det_of_isUpperTriangular (isUpperTriangular_geUpper A)]
    _ = ∏ k : Fin n, geIter A k k k := by
          rw [one_mul]; exact Finset.prod_congr rfl fun k _ ↦ by simp [geUpper_apply]

theorem isUnit_det_of_hasNonzeroPivots {A : Matrix (Fin n) (Fin n) K} (hA : HasNonzeroPivots A) :
    IsUnit A.det := by
  rw [det_eq_prod_pivots hA]
  exact IsUnit.prod_iff.mpr fun k _ ↦ (hA k).isUnit

theorem isUnit_of_hasNonzeroPivots {A : Matrix (Fin n) (Fin n) K} (hA : HasNonzeroPivots A) :
    IsUnit A :=
  (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_det_of_hasNonzeroPivots hA)

/-- Uniqueness of nonsingular LU factorizations up to invertible diagonal scaling: if
`A = L₁ * U₁ = L₂ * U₂` with `L₁, L₂` lower triangular, `U₁, U₂` upper triangular, and
`IsUnit A.det`, then `L₂ = L₁ * diagonal d` and `U₂ = (diagonal d)⁻¹ * U₁` for an everywhere
nonzero vector `d`. -/
theorem exists_diagonal_mul_eq_of_lu_eq {m : Type*} [Fintype m] [LinearOrder m] [DecidableEq m]
    {A L₁ L₂ U₁ U₂ : Matrix m m K} (hA : IsUnit A.det) (h₁ : A = L₁ * U₁) (h₂ : A = L₂ * U₂)
    (hL₁ : L₁.IsLowerTriangular) (hU₁ : U₁.IsUpperTriangular)
    (hL₂ : L₂.IsLowerTriangular) (hU₂ : U₂.IsUpperTriangular) :
    ∃ d : m → K, (∀ i, d i ≠ 0) ∧ L₂ = L₁ * diagonal d ∧ U₂ = (diagonal d)⁻¹ * U₁ := by
  have hdet₁ : IsUnit L₁.det ∧ IsUnit U₁.det := by
    rw [h₁, Matrix.det_mul, IsUnit.mul_iff] at hA; exact hA
  have hdet₂ : IsUnit L₂.det ∧ IsUnit U₂.det := by
    rw [h₂, Matrix.det_mul, IsUnit.mul_iff] at hA; exact hA
  have huL₁ : IsUnit L₁ := (Matrix.isUnit_iff_isUnit_det L₁).mpr hdet₁.1
  have huU₂ : IsUnit U₂ := (Matrix.isUnit_iff_isUnit_det U₂).mpr hdet₂.2
  cases huL₁.nonempty_invertible
  cases huU₂.nonempty_invertible
  have hL₁_inv : L₁⁻¹.IsLowerTriangular := Matrix.blockTriangular_inv_of_blockTriangular hL₁
  have hU₂_inv : U₂⁻¹.IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular hU₂
  have heq : L₁⁻¹ * L₂ = U₁ * U₂⁻¹ := by
    have hmul : L₁ * U₁ = L₂ * U₂ := h₁.symm.trans h₂
    calc L₁⁻¹ * L₂ = L₁⁻¹ * (L₂ * U₂) * U₂⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet₂.2, Matrix.mul_one]
      _ = L₁⁻¹ * (L₁ * U₁) * U₂⁻¹ := by rw [hmul]
      _ = U₁ * U₂⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet₁.1, Matrix.one_mul]
  let d : m → K := fun i ↦ (L₁⁻¹ * L₂) i i
  have hdiag : L₁⁻¹ * L₂ = diagonal d := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [(hL₁_inv.mul hL₂) hij, diagonal_apply_ne _ hij.ne]
    · simp [d]
    · rw [heq, (hU₁.mul hU₂_inv) hij, diagonal_apply_ne _ hij.ne']
  have hd_unit : IsUnit (diagonal d).det := by
    rw [← hdiag, Matrix.det_mul, IsUnit.mul_iff]
    exact ⟨(Matrix.isUnit_iff_isUnit_det L₁⁻¹).mp (isUnit_nonsing_inv_iff.mpr huL₁), hdet₂.1⟩
  have hd_ne : ∀ i, d i ≠ 0 := by
    rw [Matrix.det_diagonal] at hd_unit
    exact fun i ↦ (IsUnit.prod_iff.mp hd_unit i (Finset.mem_univ i)).ne_zero
  have hL_eq : L₂ = L₁ * diagonal d := by
    rw [← hdiag, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet₁.1, Matrix.one_mul]
  have hU_eq : U₂ = (diagonal d)⁻¹ * U₁ := by
    have hmul : L₁ * U₁ = L₁ * (diagonal d * U₂) := by
      rw [← Matrix.mul_assoc, ← hL_eq]; exact h₁.symm.trans h₂
    have hmul' : U₁ = diagonal d * U₂ := by
      calc U₁ = (L₁⁻¹ * L₁) * U₁ := by rw [Matrix.nonsing_inv_mul _ hdet₁.1, Matrix.one_mul]
        _ = L₁⁻¹ * (L₁ * (diagonal d * U₂)) := by rw [Matrix.mul_assoc, hmul]
        _ = diagonal d * U₂ := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet₁.1, Matrix.one_mul]
    rw [hmul', ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd_unit, Matrix.one_mul]
  exact ⟨d, hd_ne, hL_eq, hU_eq⟩

/-- Uniqueness of nonsingular unit-lower LU factorizations: if `A = L₁ * U₁ = L₂ * U₂` with
`L₁, L₂` unit lower triangular, `U₁, U₂` upper triangular, and `IsUnit A.det`, then
`L₁ = L₂ ∧ U₁ = U₂`. -/
theorem eq_of_lu_eq_lu {m : Type*} [Fintype m] [LinearOrder m] [DecidableEq m]
    {A L₁ L₂ U₁ U₂ : Matrix m m K} (hA : IsUnit A.det) (h₁ : A = L₁ * U₁) (h₂ : A = L₂ * U₂)
    (hL₁ : L₁.IsUnitLowerTriangular) (hU₁ : U₁.IsUpperTriangular)
    (hL₂ : L₂.IsUnitLowerTriangular) (hU₂ : U₂.IsUpperTriangular) :
    L₁ = L₂ ∧ U₁ = U₂ := by
  obtain ⟨d, _, hL_eq, hU_eq⟩ :=
    exists_diagonal_mul_eq_of_lu_eq hA h₁ h₂ hL₁.isLowerTriangular hU₁ hL₂.isLowerTriangular hU₂
  have hd1 : diagonal d = 1 := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · have hdiag := congrFun (congrFun hL_eq i) i
      simp only [Matrix.mul_apply] at hdiag
      have hsum : (∑ k : m, L₁ i k * (diagonal d) k i) = d i := by
        rw [Finset.sum_eq_single i]
        · simp [hL₁.apply_diag i]
        · intro k _ hki; simp [diagonal_apply_ne _ hki]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [hL₂.apply_diag i, hsum] at hdiag
      simp [← hdiag]
    · simp [diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  refine ⟨?_, ?_⟩
  · rw [hL_eq, hd1, Matrix.mul_one]
  · rw [hU_eq, hd1, inv_one, Matrix.one_mul]

/-- Any nonsingular matrix admitting a unit-lower LU factorization `A = L * U` has nonzero pivots
under unpivoted Gaussian elimination. -/
theorem hasNonzeroPivots_of_lu_factorization :
    ∀ {n : ℕ} {A L U : Matrix (Fin n) (Fin n) K},
      IsUnit A.det → A = L * U → L.IsUnitLowerTriangular → U.IsUpperTriangular →
        HasNonzeroPivots A
  | 0, A, _, _, _, _, _, _ => hasNonzeroPivots_zero A
  | n + 1, A, L, U, hA, hfac, hL, hU => by
      have hdetU : IsUnit U.det := by
        rw [hfac, Matrix.det_mul, det_of_isUnitLowerTriangular hL, one_mul] at hA; exact hA
      have hUdiag : ∀ i : Fin (n + 1), U i i ≠ 0 := by
        rw [Matrix.det_of_isUpperTriangular hU] at hdetU
        exact fun i ↦ (IsUnit.prod_iff.mp hdetU i (Finset.mem_univ i)).ne_zero
      have hA00 : A 0 0 = U 0 0 := by
        rw [hfac, Matrix.mul_apply, Fin.sum_univ_succ]
        have hsum : (∑ k : Fin n, L 0 k.succ * U k.succ 0) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by rw [hL.apply_of_lt (Fin.succ_pos k), zero_mul]
        simp [hL.apply_diag 0, hsum]
      have h0 : A 0 0 ≠ 0 := hA00 ▸ hUdiag 0
      let L' : Matrix (Fin n) (Fin n) K := L.submatrix Fin.succ Fin.succ
      let U' : Matrix (Fin n) (Fin n) K := U.submatrix Fin.succ Fin.succ
      have hL' : L'.IsUnitLowerTriangular :=
        ⟨fun i j hij ↦
            hL.apply_of_lt (Fin.succ_lt_succ_iff.mpr (OrderDual.toDual_lt_toDual.mp hij)),
          fun i ↦ hL.apply_diag i.succ⟩
      have hU' : U'.IsUpperTriangular := fun i j hij ↦ hU (Fin.succ_lt_succ_iff.mpr hij)
      have hS_eq : schurComplement0 A = L' * U' := by
        ext i j
        have hAi0 : A i.succ 0 = L i.succ 0 * U 0 0 := by
          rw [hfac, Matrix.mul_apply, Fin.sum_univ_succ]
          have hsum : (∑ k : Fin n, L i.succ k.succ * U k.succ 0) = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by
              have hUk : U k.succ 0 = 0 := hU (Fin.succ_pos k)
              rw [hUk, mul_zero]
          simp [hsum]
        have hA0j : A 0 j.succ = U 0 j.succ := by
          rw [hfac, Matrix.mul_apply, Fin.sum_univ_succ]
          have hsum : (∑ k : Fin n, L 0 k.succ * U k.succ j.succ) = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by rw [hL.apply_of_lt (Fin.succ_pos k), zero_mul]
          simp [hL.apply_diag 0, hsum]
        have hAij : A i.succ j.succ = L i.succ 0 * U 0 j.succ + (L' * U') i j := by
          rw [hfac, Matrix.mul_apply, Fin.sum_univ_succ]; rfl
        rw [schurComplement0_apply, hAij, hAi0, hA0j, hA00]
        field_simp [hUdiag 0]
        ring
      have hdetS : IsUnit (schurComplement0 A).det := by
        rw [hS_eq, Matrix.det_mul, det_of_isUnitLowerTriangular hL', one_mul,
          Matrix.det_of_isUpperTriangular hU']
        exact IsUnit.prod_iff.mpr fun i _ ↦ (hUdiag i.succ).isUnit
      exact (hasNonzeroPivots_succ_iff A).mpr
        ⟨h0, hasNonzeroPivots_of_lu_factorization hdetS hS_eq hL' hU'⟩

/-- In a nonsingular unit-lower LU factorization `A = L * U`, the factors coincide with `geLower A`
and `geUpper A`. -/
theorem eq_geLower_and_geUpper_of_lu {A L U : Matrix (Fin n) (Fin n) K} (hA : IsUnit A.det)
    (hfac : A = L * U) (hL : L.IsUnitLowerTriangular) (hU : U.IsUpperTriangular) :
    L = geLower A ∧ U = geUpper A := by
  have hpiv : HasNonzeroPivots A := hasNonzeroPivots_of_lu_factorization hA hfac hL hU
  exact eq_of_lu_eq_lu hA hfac (geLower_mul_geUpper_eq hpiv).symm hL hU
    (isUnitLowerTriangular_geLower hpiv) (isUpperTriangular_geUpper A)

/-- Characterization of `HasNonzeroPivots`: `A` has nonzero pivots iff `A` is nonsingular and
admits a unit-lower LU factorization `A = L * U`. -/
theorem hasNonzeroPivots_iff_exists_lu (A : Matrix (Fin n) (Fin n) K) :
    HasNonzeroPivots A ↔
      IsUnit A.det ∧ ∃ L U : Matrix (Fin n) (Fin n) K,
        L.IsUnitLowerTriangular ∧ U.IsUpperTriangular ∧ A = L * U := by
  refine ⟨fun hA ↦ ⟨isUnit_det_of_hasNonzeroPivots hA, geLower A, geUpper A,
      isUnitLowerTriangular_geLower hA, isUpperTriangular_geUpper A,
      (geLower_mul_geUpper_eq hA).symm⟩,
    fun ⟨hdet, L, U, hL, hU, hfac⟩ ↦ hasNonzeroPivots_of_lu_factorization hdet hfac hL hU⟩

end LUFactorization

/-! ### Section 4: Entrywise Max Norms and Gaussian Elimination Growth Factor -/

section GrowthFactor

private lemma ciSup_nonneg_of_finite {α : Sort*} [Finite α] {f : α → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ ⨆ i, f i := by
  cases isEmpty_or_nonempty α with
  | inl h => simp
  | inr h =>
      obtain ⟨i⟩ := h
      exact le_trans (hf i) (le_ciSup (Set.finite_range f).bddAbove i)

private lemma ciSup_le_iff_of_nonneg {α : Sort*} [Finite α] {f : α → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    (⨆ i, f i) ≤ c ↔ ∀ i, f i ≤ c := by
  cases isEmpty_or_nonempty α with
  | inl h => simp [hc]
  | inr h => exact ciSup_le_iff (Set.finite_range f).bddAbove

private lemma le_ciSup_of_le_finite {α : Sort*} [Finite α] {f : α → ℝ} {c : ℝ} (i : α)
    (h : c ≤ f i) : c ≤ ⨆ j, f j :=
  le_trans h (le_ciSup (Set.finite_range f).bddAbove i)

private lemma ciSup_eq_sup'_of_nonempty {α : Type*} [Fintype α] (hne : Finset.univ.Nonempty)
    (f : α → ℝ) :
    (⨆ i, f i) = (Finset.univ : Finset α).sup' hne f := by
  have : Nonempty α := ⟨hne.choose⟩
  exact le_antisymm (ciSup_le fun i ↦ Finset.le_sup' f (Finset.mem_univ i))
    (Finset.sup'_le _ _ fun i _ ↦ le_ciSup (Set.finite_range f).bddAbove i)

section MaxNorm

variable {n : ℕ} {K : Type*} [NormedAddCommGroup K]

/-- Entrywise max norm `⨆ i j, ‖A i j‖` on `Matrix (Fin n) (Fin n) K` (`0` when `n = 0`). -/
noncomputable def geMaxNorm (A : Matrix (Fin n) (Fin n) K) : ℝ :=
  ⨆ (i : Fin n) (j : Fin n), ‖A i j‖

theorem geMaxNorm_def (A : Matrix (Fin n) (Fin n) K) :
    geMaxNorm A = ⨆ (i : Fin n) (j : Fin n), ‖A i j‖ := rfl

theorem geMaxNorm_nonneg (A : Matrix (Fin n) (Fin n) K) : 0 ≤ geMaxNorm A :=
  ciSup_nonneg_of_finite fun _ ↦ ciSup_nonneg_of_finite fun _ ↦ norm_nonneg _

theorem norm_apply_le_geMaxNorm (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    ‖A i j‖ ≤ geMaxNorm A :=
  le_ciSup_of_le_finite i (le_ciSup_of_le_finite j le_rfl)

theorem geMaxNorm_le_iff {A : Matrix (Fin n) (Fin n) K} {r : ℝ} (hr : 0 ≤ r) :
    geMaxNorm A ≤ r ↔ ∀ i j, ‖A i j‖ ≤ r := by
  simp only [geMaxNorm_def, ciSup_le_iff_of_nonneg hr]

@[simp]
theorem geMaxNorm_zero : geMaxNorm (0 : Matrix (Fin n) (Fin n) K) = 0 :=
  le_antisymm ((geMaxNorm_le_iff le_rfl).mpr fun _ _ ↦ by simp) (geMaxNorm_nonneg _)

@[simp]
theorem geMaxNorm_neg (A : Matrix (Fin n) (Fin n) K) : geMaxNorm (-A) = geMaxNorm A := by
  simp [geMaxNorm_def]

@[simp]
theorem geMaxNorm_transpose (A : Matrix (Fin n) (Fin n) K) : geMaxNorm Aᵀ = geMaxNorm A := by
  refine le_antisymm ?_ ?_ <;> rw [geMaxNorm_le_iff (geMaxNorm_nonneg _)] <;> intro i j
  · simpa using norm_apply_le_geMaxNorm A j i
  · simpa using norm_apply_le_geMaxNorm Aᵀ j i

@[simp]
theorem geMaxNorm_conjTranspose [StarAddMonoid K] [NormedStarGroup K]
    (A : Matrix (Fin n) (Fin n) K) :
    geMaxNorm Aᴴ = geMaxNorm A := by
  refine le_antisymm ?_ ?_ <;> rw [geMaxNorm_le_iff (geMaxNorm_nonneg _)] <;> intro i j
  · simpa [Matrix.conjTranspose_apply] using norm_apply_le_geMaxNorm A j i
  · simpa [Matrix.conjTranspose_apply] using norm_apply_le_geMaxNorm Aᴴ j i

@[simp]
theorem geMaxNorm_eq_zero_iff (A : Matrix (Fin n) (Fin n) K) : geMaxNorm A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ext fun i j ↦ ?_, by rintro rfl; exact geMaxNorm_zero⟩
  exact norm_eq_zero.mp (le_antisymm ((geMaxNorm_le_iff le_rfl).mp h.le i j) (norm_nonneg _))

theorem geMaxNorm_pos_iff (A : Matrix (Fin n) (Fin n) K) : 0 < geMaxNorm A ↔ A ≠ 0 := by
  simp [lt_iff_le_and_ne, geMaxNorm_nonneg, ne_comm]

theorem geMaxNorm_map_of_norm_eq {L : Type*} [NormedAddCommGroup L] (f : K → L)
    (hf : ∀ x : K, ‖f x‖ = ‖x‖) (A : Matrix (Fin n) (Fin n) K) :
    geMaxNorm (A.map f) = geMaxNorm A := by simp [geMaxNorm_def, hf]

theorem geMaxNorm_submatrix_castLE_le {m n : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) K) :
    geMaxNorm (A.submatrix (Fin.castLE hm) (Fin.castLE hm)) ≤ geMaxNorm A :=
  (geMaxNorm_le_iff (geMaxNorm_nonneg _)).mpr fun i j ↦
    norm_apply_le_geMaxNorm A (Fin.castLE hm i) (Fin.castLE hm j)

theorem geMaxNorm_eq_sup' (hn : 0 < n) (A : Matrix (Fin n) (Fin n) K) :
    let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    geMaxNorm A = Finset.univ.sup' hne fun i ↦ Finset.univ.sup' hne fun j ↦ ‖A i j‖ := by
  intro hne; simp only [geMaxNorm_def, ciSup_eq_sup'_of_nonempty hne]

end MaxNorm

section NormedFieldGE

variable {n : ℕ} {K : Type*} [NormedField K]

theorem geMaxNorm_smul (c : K) (A : Matrix (Fin n) (Fin n) K) :
    geMaxNorm (c • A) = ‖c‖ * geMaxNorm A := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    refine le_antisymm ?_ ?_
    · rw [geMaxNorm_le_iff (mul_nonneg (norm_nonneg c) (geMaxNorm_nonneg A))]
      intro i j; simpa [norm_mul] using
        mul_le_mul_of_nonneg_left (norm_apply_le_geMaxNorm A i j) hpos.le
    · rw [← le_div_iff₀' hpos, geMaxNorm_le_iff (div_nonneg (geMaxNorm_nonneg _) hpos.le)]
      intro i j; rw [le_div_iff₀' hpos]
      simpa [norm_mul] using norm_apply_le_geMaxNorm (c • A) i j

@[simp]
theorem geMaxNorm_one (hn : 0 < n) : geMaxNorm (1 : Matrix (Fin n) (Fin n) K) = 1 := by
  refine le_antisymm ?_
    (by simpa using norm_apply_le_geMaxNorm (1 : Matrix (Fin n) (Fin n) K) ⟨0, hn⟩ ⟨0, hn⟩)
  rw [geMaxNorm_le_iff zero_le_one]
  intro i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem geMaxNorm_geBlockDiagOne (A : Matrix (Fin n) (Fin n) K) :
    geMaxNorm (geBlockDiagOne A) = max 1 (geMaxNorm A) := by
  refine le_antisymm ?_ ?_
  · rw [geMaxNorm_le_iff (le_max_of_le_left zero_le_one)]; intro i j
    cases i using Fin.cases with
    | zero => cases j using Fin.cases <;> simp [le_max_of_le_left zero_le_one]
    | succ i =>
        cases j using Fin.cases with
        | zero => simp [le_max_of_le_left zero_le_one]
        | succ j => simpa using le_max_of_le_right (norm_apply_le_geMaxNorm A i j)
  · refine max_le (by simpa using norm_apply_le_geMaxNorm (geBlockDiagOne A) 0 0) ?_
    exact (geMaxNorm_le_iff (geMaxNorm_nonneg _)).mpr fun i j ↦
      by simpa using norm_apply_le_geMaxNorm (geBlockDiagOne A) i.succ j.succ

/-- Maximum entry norm `⨆ k i j, ‖geIter A k i j‖` across all Gaussian elimination iterates
`k : Fin n` (`0` when `n = 0`). -/
noncomputable def geTraceMaxNorm (A : Matrix (Fin n) (Fin n) K) : ℝ :=
  ⨆ (k : Fin n) (i : Fin n) (j : Fin n), ‖geIter A k i j‖

theorem geTraceMaxNorm_def (A : Matrix (Fin n) (Fin n) K) :
    geTraceMaxNorm A = ⨆ (k : Fin n) (i : Fin n) (j : Fin n), ‖geIter A k i j‖ := rfl

theorem geTraceMaxNorm_nonneg (A : Matrix (Fin n) (Fin n) K) : 0 ≤ geTraceMaxNorm A :=
  ciSup_nonneg_of_finite fun _ ↦ ciSup_nonneg_of_finite fun _ ↦
    ciSup_nonneg_of_finite fun _ ↦ norm_nonneg _

theorem norm_geIter_le_geTraceMaxNorm (A : Matrix (Fin n) (Fin n) K) (k i j : Fin n) :
    ‖geIter A k i j‖ ≤ geTraceMaxNorm A :=
  le_ciSup_of_le_finite k <| le_ciSup_of_le_finite i <| le_ciSup_of_le_finite j le_rfl

theorem norm_geIter_le_geTraceMaxNorm_nat (A : Matrix (Fin n) (Fin n) K) (k : ℕ) (i j : Fin n) :
    ‖geIter A k i j‖ ≤ geTraceMaxNorm A := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  by_cases hk : k < n
  · exact norm_geIter_le_geTraceMaxNorm A ⟨k, hk⟩ i j
  · rw [geIter_eq_of_pred_le A (le_trans (Nat.sub_le n 1) (not_lt.mp hk))]
    exact norm_geIter_le_geTraceMaxNorm A ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ i j

theorem geTraceMaxNorm_le_iff {A : Matrix (Fin n) (Fin n) K} {r : ℝ} (hr : 0 ≤ r) :
    geTraceMaxNorm A ≤ r ↔ ∀ k i j : Fin n, ‖geIter A k i j‖ ≤ r := by
  simp only [geTraceMaxNorm_def, ciSup_le_iff_of_nonneg hr]

theorem geMaxNorm_le_geTraceMaxNorm (hn : 0 < n) (A : Matrix (Fin n) (Fin n) K) :
    geMaxNorm A ≤ geTraceMaxNorm A :=
  (geMaxNorm_le_iff (geTraceMaxNorm_nonneg A)).mpr fun i j ↦
    by simpa using norm_geIter_le_geTraceMaxNorm A ⟨0, hn⟩ i j

@[simp]
theorem geTraceMaxNorm_zero : geTraceMaxNorm (0 : Matrix (Fin n) (Fin n) K) = 0 :=
  le_antisymm ((geTraceMaxNorm_le_iff le_rfl).mpr fun _ _ _ ↦ by simp) (geTraceMaxNorm_nonneg _)

@[simp]
theorem geTraceMaxNorm_one (hn : 0 < n) : geTraceMaxNorm (1 : Matrix (Fin n) (Fin n) K) = 1 := by
  refine le_antisymm ?_
    (by simpa [hn] using geMaxNorm_le_geTraceMaxNorm hn (1 : Matrix (Fin n) (Fin n) K))
  rw [geTraceMaxNorm_le_iff zero_le_one]
  intro k i j; rw [geIter_one]; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem geTraceMaxNorm_smul (c : K) (A : Matrix (Fin n) (Fin n) K) :
    geTraceMaxNorm (c • A) = ‖c‖ * geTraceMaxNorm A := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    refine le_antisymm ?_ ?_
    · rw [geTraceMaxNorm_le_iff (mul_nonneg (norm_nonneg c) (geTraceMaxNorm_nonneg A))]
      intro k i j; rw [geIter_smul]
      simpa [norm_mul] using
        mul_le_mul_of_nonneg_left (norm_geIter_le_geTraceMaxNorm A k i j) hpos.le
    · rw [← le_div_iff₀' hpos, geTraceMaxNorm_le_iff (div_nonneg (geTraceMaxNorm_nonneg _) hpos.le)]
      intro k i j; rw [le_div_iff₀' hpos]
      have hle := norm_geIter_le_geTraceMaxNorm (c • A) k i j
      rwa [geIter_smul, Matrix.smul_apply, smul_eq_mul, norm_mul] at hle

@[simp]
theorem geTraceMaxNorm_neg (A : Matrix (Fin n) (Fin n) K) :
    geTraceMaxNorm (-A) = geTraceMaxNorm A := by simp [geTraceMaxNorm_def, geIter_neg]

@[simp]
theorem geTraceMaxNorm_transpose (A : Matrix (Fin n) (Fin n) K) :
    geTraceMaxNorm Aᵀ = geTraceMaxNorm A := by
  refine le_antisymm ?_ ?_ <;> rw [geTraceMaxNorm_le_iff (geTraceMaxNorm_nonneg _)] <;> intro k i j
  · rw [← geIter_transpose]; simpa using norm_geIter_le_geTraceMaxNorm A k j i
  · have hle := norm_geIter_le_geTraceMaxNorm Aᵀ k j i
    rwa [← geIter_transpose, Matrix.transpose_apply] at hle

@[simp]
theorem geTraceMaxNorm_conjTranspose [StarRing K] [NormedStarGroup K]
    (A : Matrix (Fin n) (Fin n) K) :
    geTraceMaxNorm Aᴴ = geTraceMaxNorm A := by
  refine le_antisymm ?_ ?_ <;> rw [geTraceMaxNorm_le_iff (geTraceMaxNorm_nonneg _)] <;> intro k i j
  · rw [← geIter_conjTranspose, Matrix.conjTranspose_apply, norm_star]
    exact norm_geIter_le_geTraceMaxNorm A k j i
  · have hle := norm_geIter_le_geTraceMaxNorm Aᴴ k j i
    rwa [← geIter_conjTranspose, Matrix.conjTranspose_apply, norm_star] at hle

theorem geTraceMaxNorm_map_of_norm_eq {L : Type*} [NormedField L] (f : K →+* L)
    (hf : ∀ x : K, ‖f x‖ = ‖x‖) (A : Matrix (Fin n) (Fin n) K) :
    geTraceMaxNorm (A.map f) = geTraceMaxNorm A := by simp [geTraceMaxNorm_def, geIter_map, hf]

theorem geTraceMaxNorm_submatrix_castLE_le {m n : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) K) :
    geTraceMaxNorm (A.submatrix (Fin.castLE hm) (Fin.castLE hm)) ≤ geTraceMaxNorm A := by
  rw [geTraceMaxNorm_le_iff (geTraceMaxNorm_nonneg _)]
  intro k i j; rw [geIter_submatrix_castLE]
  exact norm_geIter_le_geTraceMaxNorm_nat A k.val (Fin.castLE hm i) (Fin.castLE hm j)

theorem geTraceMaxNorm_geBlockDiagOne (A : Matrix (Fin n) (Fin n) K) :
    geTraceMaxNorm (geBlockDiagOne A) = max 1 (geTraceMaxNorm A) := by
  refine le_antisymm ?_ ?_
  · rw [geTraceMaxNorm_le_iff (le_max_of_le_left zero_le_one)]
    intro k i j
    cases k using Fin.cases with
    | zero =>
        have h0 : geMaxNorm A ≤ geTraceMaxNorm A := by
          by_cases hn : 0 < n
          · exact geMaxNorm_le_geTraceMaxNorm hn A
          · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
            subst hn0; simp [geMaxNorm_def, geTraceMaxNorm_def]
        exact le_trans (norm_apply_le_geMaxNorm (geBlockDiagOne A) i j)
          (by rw [geMaxNorm_geBlockDiagOne]; exact max_le_max_left 1 h0)
    | succ k =>
        rw [Fin.val_succ, geIter_geBlockDiagOne_succ]
        cases i using Fin.cases with
        | zero => cases j using Fin.cases <;> simp [le_max_of_le_left zero_le_one]
        | succ i =>
            cases j using Fin.cases with
            | zero => simp [le_max_of_le_left zero_le_one]
            | succ j =>
                rw [geBlockDiagOne_apply_succ_succ]
                exact le_max_of_le_right (norm_geIter_le_geTraceMaxNorm A k i j)
  · refine max_le (by simpa using norm_geIter_le_geTraceMaxNorm (geBlockDiagOne A) 0 0 0) ?_
    rw [geTraceMaxNorm_le_iff (geTraceMaxNorm_nonneg _)]
    intro k i j
    simpa [geIter_geBlockDiagOne_succ] using
      norm_geIter_le_geTraceMaxNorm (geBlockDiagOne A) k.succ i.succ j.succ

/-- The Gaussian elimination growth factor
`ρ(A) = (⨆ k i j, ‖geIter A k i j‖) / (⨆ i j, ‖A i j‖)` (equal to `0` when `A = 0` or
`n = 0`). -/
noncomputable def growthFactor (A : Matrix (Fin n) (Fin n) K) : ℝ :=
  geTraceMaxNorm A / geMaxNorm A

theorem growthFactor_def (A : Matrix (Fin n) (Fin n) K) :
    growthFactor A =
      (⨆ (k : Fin n) (i : Fin n) (j : Fin n), ‖geIter A k i j‖) /
        (⨆ (i : Fin n) (j : Fin n), ‖A i j‖) := rfl

theorem growthFactor_eq_div (A : Matrix (Fin n) (Fin n) K) :
    growthFactor A = geTraceMaxNorm A / geMaxNorm A := rfl

theorem growthFactor_nonneg (A : Matrix (Fin n) (Fin n) K) : 0 ≤ growthFactor A :=
  div_nonneg (geTraceMaxNorm_nonneg A) (geMaxNorm_nonneg A)

/-- Active-submatrix reduction of the growth-factor numerator: frozen entries (`i < k` or `j < k`)
agree with their values at step `min i j`, so the triple supremum equals the supremum over active
entries `k ≤ i, k ≤ j`. -/
theorem growthFactor_num_eq_sup_ge (A : Matrix (Fin n) (Fin n) K) :
    (⨆ (k : Fin n) (i : Fin n) (j : Fin n), ‖geIter A k i j‖) =
      ⨆ (k : Fin n), ⨆ i ≥ k, ⨆ j ≥ k, ‖geIter A k i j‖ := by
  let R : ℝ := ⨆ (k : Fin n), ⨆ i ≥ k, ⨆ j ≥ k, ‖geIter A k i j‖
  have hR_nonneg : 0 ≤ R :=
    ciSup_nonneg_of_finite fun _ ↦ ciSup_nonneg_of_finite fun _ ↦
      ciSup_nonneg_of_finite fun _ ↦ ciSup_nonneg_of_finite fun _ ↦
        ciSup_nonneg_of_finite fun _ ↦ norm_nonneg _
  refine le_antisymm ?_ ?_
  · rw [← geTraceMaxNorm_def, geTraceMaxNorm_le_iff hR_nonneg]
    intro k i j
    let m : Fin n := min i j
    have hact : ∀ (k₀ i₀ j₀ : Fin n), k₀ ≤ i₀ → k₀ ≤ j₀ → ‖geIter A k₀ i₀ j₀‖ ≤ R :=
      fun k₀ i₀ j₀ hik hjk ↦
        le_ciSup_of_le_finite k₀ <| le_ciSup_of_le_finite i₀ <| le_ciSup_of_le_finite hik <|
          le_ciSup_of_le_finite j₀ <| le_ciSup_of_le_finite hjk le_rfl
    by_cases hkm : m ≤ k
    · have hmin : geIter A k.val i j = geIter A m.val i j := by
        simpa [m, Fin.val_min] using geIter_eq_min A (by simpa [m, Fin.val_min] using hkm)
      rw [hmin]
      exact hact m i j (min_le_left i j) (min_le_right i j)
    · have hkm' : k < m := lt_of_not_ge hkm
      exact hact k i j (le_trans hkm'.le (min_le_left i j)) (le_trans hkm'.le (min_le_right i j))
  · rw [← geTraceMaxNorm_def]
    refine (ciSup_le_iff_of_nonneg (geTraceMaxNorm_nonneg A)).mpr fun k ↦
      (ciSup_le_iff_of_nonneg (geTraceMaxNorm_nonneg A)).mpr fun i ↦
        (ciSup_le_iff_of_nonneg (geTraceMaxNorm_nonneg A)).mpr fun _ ↦
          (ciSup_le_iff_of_nonneg (geTraceMaxNorm_nonneg A)).mpr fun j ↦
            (ciSup_le_iff_of_nonneg (geTraceMaxNorm_nonneg A)).mpr fun _ ↦
              norm_geIter_le_geTraceMaxNorm A k i j

theorem growthFactor_num_eq_sup'_ge (hn : 0 < n) (A : Matrix (Fin n) (Fin n) K) :
    let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (⨆ (k : Fin n) (i : Fin n) (j : Fin n), ‖geIter A k i j‖) =
      Finset.univ.sup' hne fun k ↦
        (Finset.univ.filter (fun x ↦ k ≤ x)).sup'
          ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩⟩ fun i ↦
            (Finset.univ.filter (fun x ↦ k ≤ x)).sup'
              ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩⟩ fun j ↦
                ‖geIter A k i j‖ := by
  intro hne
  let g (k : Fin n) (i : Fin n) : ℝ :=
    (Finset.univ.filter (fun x : Fin n ↦ k ≤ x)).sup'
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩⟩ fun j ↦ ‖geIter A k i j‖
  let f (k : Fin n) : ℝ :=
    (Finset.univ.filter (fun x : Fin n ↦ k ≤ x)).sup'
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩⟩ fun i ↦ g k i
  let R : ℝ := Finset.univ.sup' hne f
  have hle : ∀ k i j : Fin n, k ≤ i → k ≤ j → ‖geIter A k i j‖ ≤ R := fun k i j hik hjk ↦
    le_trans (Finset.le_sup' (fun j ↦ ‖geIter A k i j‖)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk⟩)) <|
      le_trans (Finset.le_sup' (g k) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hik⟩))
        (Finset.le_sup' f (Finset.mem_univ k))
  have hR : 0 ≤ R :=
    le_trans (norm_nonneg _) (hle ⟨0, hn⟩ ⟨0, hn⟩ ⟨0, hn⟩ le_rfl le_rfl)
  refine le_antisymm ?_ ?_
  · rw [growthFactor_num_eq_sup_ge]
    refine (ciSup_le_iff_of_nonneg hR).mpr fun k ↦ (ciSup_le_iff_of_nonneg hR).mpr fun i ↦
      (ciSup_le_iff_of_nonneg hR).mpr fun hik ↦ (ciSup_le_iff_of_nonneg hR).mpr fun j ↦
        (ciSup_le_iff_of_nonneg hR).mpr fun hjk ↦ hle k i j hik hjk
  · rw [← geTraceMaxNorm_def]
    refine Finset.sup'_le _ _ fun k _ ↦ Finset.sup'_le _ _ fun i _ ↦ Finset.sup'_le _ _ fun j _ ↦ ?_
    exact norm_geIter_le_geTraceMaxNorm A k i j

theorem le_growthFactor_of_entry (A : Matrix (Fin n) (Fin n) K) (k : ℕ) (i j : Fin n) :
    ‖geIter A k i j‖ / (⨆ (r : Fin n) (s : Fin n), ‖A r s‖) ≤ growthFactor A := by
  rw [growthFactor_eq_div, ← geMaxNorm_def]
  exact div_le_div_of_nonneg_right (norm_geIter_le_geTraceMaxNorm_nat A k i j) (geMaxNorm_nonneg A)

theorem one_le_growthFactor {A : Matrix (Fin n) (Fin n) K} (hn : 0 < n) (hA : A ≠ 0) :
    1 ≤ growthFactor A := by
  have hpos : 0 < geMaxNorm A := (geMaxNorm_pos_iff A).mpr hA
  rw [growthFactor_eq_div, le_div_iff₀ hpos, one_mul]
  exact geMaxNorm_le_geTraceMaxNorm hn A

@[simp]
theorem growthFactor_zero : growthFactor (0 : Matrix (Fin n) (Fin n) K) = 0 := by
  simp [growthFactor_eq_div]

@[simp]
theorem growthFactor_one (hn : 0 < n) :
    growthFactor (1 : Matrix (Fin n) (Fin n) K) = 1 := by
  rw [growthFactor_eq_div, geTraceMaxNorm_one hn, geMaxNorm_one hn, div_one]

theorem growthFactor_smul {c : K} (hc : c ≠ 0) (A : Matrix (Fin n) (Fin n) K) :
    growthFactor (c • A) = growthFactor A := by
  rw [growthFactor_eq_div, geTraceMaxNorm_smul, geMaxNorm_smul,
    mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hc), ← growthFactor_eq_div]

@[simp]
theorem growthFactor_neg (A : Matrix (Fin n) (Fin n) K) :
    growthFactor (-A) = growthFactor A := by
  simp [growthFactor_eq_div]

theorem growthFactor_map_of_norm_eq {L : Type*} [NormedField L] (f : K →+* L)
    (hf : ∀ x : K, ‖f x‖ = ‖x‖) (A : Matrix (Fin n) (Fin n) K) :
    growthFactor (A.map f) = growthFactor A := by
  rw [growthFactor_eq_div, geTraceMaxNorm_map_of_norm_eq f hf, geMaxNorm_map_of_norm_eq f hf,
    ← growthFactor_eq_div]

theorem growthFactor_map_isometry {L : Type*} [NormedField L] (f : K →+* L)
    (hf : Isometry f) (A : Matrix (Fin n) (Fin n) K) :
    growthFactor (A.map f) = growthFactor A :=
  growthFactor_map_of_norm_eq f (fun x ↦ by simpa [dist_zero_right] using hf.dist_eq x 0) A

theorem growthFactor_map_complexOfReal (A : Matrix (Fin n) (Fin n) ℝ) :
    growthFactor (A.map Complex.ofReal) = growthFactor A :=
  growthFactor_map_isometry Complex.ofRealHom Complex.isometry_ofReal A

@[simp]
theorem growthFactor_transpose (A : Matrix (Fin n) (Fin n) K) :
    growthFactor Aᵀ = growthFactor A := by
  rw [growthFactor_eq_div, geTraceMaxNorm_transpose, geMaxNorm_transpose, ← growthFactor_eq_div]

@[simp]
theorem growthFactor_conjTranspose [StarRing K] [NormedStarGroup K]
    (A : Matrix (Fin n) (Fin n) K) :
    growthFactor Aᴴ = growthFactor A := by
  rw [growthFactor_eq_div, geTraceMaxNorm_conjTranspose, geMaxNorm_conjTranspose,
    ← growthFactor_eq_div]

theorem growthFactor_geBlockDiagOne_le {A : Matrix (Fin n) (Fin n) K}
    (hn : 0 < n) (hA : A ≠ 0) :
    growthFactor (geBlockDiagOne A) ≤ growthFactor A := by
  rw [growthFactor_eq_div, geTraceMaxNorm_geBlockDiagOne, geMaxNorm_geBlockDiagOne]
  have hpos : 0 < geMaxNorm A := (geMaxNorm_pos_iff A).mpr hA
  have h1 : 1 ≤ growthFactor A := one_le_growthFactor hn hA
  rw [div_le_iff₀ (lt_max_of_lt_left zero_lt_one)]
  refine max_le ?_ ?_
  · have hm := mul_le_mul h1 (le_max_left 1 (geMaxNorm A)) zero_le_one (growthFactor_nonneg A)
    simpa using hm
  · rw [growthFactor_eq_div]
    calc geTraceMaxNorm A = (geTraceMaxNorm A / geMaxNorm A) * geMaxNorm A :=
            (div_mul_cancel₀ _ hpos.ne').symm
      _ ≤ (geTraceMaxNorm A / geMaxNorm A) * max 1 (geMaxNorm A) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (growthFactor_nonneg A)

theorem growthFactor_geBlockDiagOne {A : Matrix (Fin n) (Fin n) K} (hmax : 1 ≤ geMaxNorm A) :
    growthFactor (geBlockDiagOne A) = growthFactor A := by
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    have hA0 : A = 0 := Subsingleton.elim _ _
    subst hA0
    exact absurd hmax (by simp)
  have htrace : 1 ≤ geTraceMaxNorm A := le_trans hmax (geMaxNorm_le_geTraceMaxNorm hn A)
  rw [growthFactor_eq_div, geTraceMaxNorm_geBlockDiagOne, geMaxNorm_geBlockDiagOne,
    max_eq_right htrace, max_eq_right hmax, ← growthFactor_eq_div]

theorem exists_smul_growthFactor_geBlockDiagOne {A : Matrix (Fin n) (Fin n) K} (hA : A ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ growthFactor (geBlockDiagOne (c • A)) = growthFactor A := by
  have hne : ∃ i j : Fin n, A i j ≠ 0 := by
    by_contra h; push Not at h; exact hA (Matrix.ext h)
  obtain ⟨i, j, hij⟩ := hne
  refine ⟨(A i j)⁻¹, inv_ne_zero hij, ?_⟩
  have hmax : 1 ≤ geMaxNorm ((A i j)⁻¹ • A) := by
    have h1 : ‖((A i j)⁻¹ • A) i j‖ = 1 := by simp [hij]
    exact h1 ▸ norm_apply_le_geMaxNorm ((A i j)⁻¹ • A) i j
  rw [growthFactor_geBlockDiagOne hmax, growthFactor_smul (inv_ne_zero hij)]

theorem growthFactor_submatrix_castLE_le {m n : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) K)
    (hmax : geMaxNorm A ≤ geMaxNorm (A.submatrix (Fin.castLE hm) (Fin.castLE hm))) :
    growthFactor (A.submatrix (Fin.castLE hm) (Fin.castLE hm)) ≤ growthFactor A := by
  have heq : geMaxNorm (A.submatrix (Fin.castLE hm) (Fin.castLE hm)) = geMaxNorm A :=
    le_antisymm (geMaxNorm_submatrix_castLE_le hm A) hmax
  rw [growthFactor_eq_div, growthFactor_eq_div, heq]
  exact div_le_div_of_nonneg_right (geTraceMaxNorm_submatrix_castLE_le hm A) (geMaxNorm_nonneg A)

theorem le_growthFactor_submatrix_castLE {m n : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) K)
    (hsub : A.submatrix (Fin.castLE hm) (Fin.castLE hm) ≠ 0)
    (htrace : geTraceMaxNorm A ≤ geTraceMaxNorm (A.submatrix (Fin.castLE hm) (Fin.castLE hm))) :
    growthFactor A ≤ growthFactor (A.submatrix (Fin.castLE hm) (Fin.castLE hm)) := by
  have hpos : 0 < geMaxNorm (A.submatrix (Fin.castLE hm) (Fin.castLE hm)) :=
    (geMaxNorm_pos_iff _).mpr hsub
  rw [growthFactor_eq_div, growthFactor_eq_div]
  exact div_le_div₀ (geTraceMaxNorm_nonneg _) htrace hpos (geMaxNorm_submatrix_castLE_le hm A)

/-- Worst-case growth factor over a set `X` of square matrices: `sSup (growthFactor '' X)`. -/
noncomputable def growthFactorSup (X : Set (Matrix (Fin n) (Fin n) K)) : ℝ :=
  sSup (growthFactor '' X)

theorem growthFactorSup_def (X : Set (Matrix (Fin n) (Fin n) K)) :
    growthFactorSup X = sSup (growthFactor '' X) := rfl

theorem growthFactorSup_nonneg (X : Set (Matrix (Fin n) (Fin n) K)) :
    0 ≤ growthFactorSup X :=
  Real.sSup_nonneg fun _ ⟨A, _, hA⟩ ↦ hA ▸ growthFactor_nonneg A

@[simp]
theorem growthFactorSup_empty :
    growthFactorSup (∅ : Set (Matrix (Fin n) (Fin n) K)) = 0 := by
  simp [growthFactorSup_def]

@[simp]
theorem growthFactorSup_singleton (A : Matrix (Fin n) (Fin n) K) :
    growthFactorSup {A} = growthFactor A := by
  simp [growthFactorSup_def]

theorem le_growthFactorSup {X : Set (Matrix (Fin n) (Fin n) K)}
    (hbdd : BddAbove (growthFactor '' X)) {A : Matrix (Fin n) (Fin n) K} (hA : A ∈ X) :
    growthFactor A ≤ growthFactorSup X :=
  le_csSup hbdd (Set.mem_image_of_mem growthFactor hA)

theorem growthFactorSup_le {X : Set (Matrix (Fin n) (Fin n) K)} {c : ℝ} (hc : 0 ≤ c)
    (hX : ∀ A ∈ X, growthFactor A ≤ c) :
    growthFactorSup X ≤ c :=
  Real.sSup_le (fun _ ⟨A, hA, eq⟩ ↦ eq ▸ hX A hA) hc

theorem growthFactorSup_mono {X Y : Set (Matrix (Fin n) (Fin n) K)} (hXY : X ⊆ Y)
    (hbdd : BddAbove (growthFactor '' Y)) :
    growthFactorSup X ≤ growthFactorSup Y := by
  by_cases hX : X.Nonempty
  · exact csSup_le_csSup hbdd (hX.image growthFactor) (Set.image_mono hXY)
  · rw [Set.not_nonempty_iff_eq_empty.mp hX, growthFactorSup_empty]
    exact growthFactorSup_nonneg Y

end NormedFieldGE

end GrowthFactor

/-! ### Section 5: Concrete `[Nontrivial]` Witnesses on `Fin 2` over `ℝ` -/

section Witnesses

/-- Positive `[Nontrivial]` witness on `Fin 2` over `ℝ`: `A = !![1, 1; -1, 1]` has nonzero pivots,
explicit unit-lower LU factorization `geLower A * geUpper A = A`, determinant `2`, and growth factor
`2 > 1`. -/
theorem exists_lu_and_growthFactor_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; -1, 1]
    HasNonzeroPivots A ∧
      (geLower A).IsUnitLowerTriangular ∧
      (geUpper A).IsUpperTriangular ∧
      geLower A = !![1, 0; -1, 1] ∧
      geUpper A = !![1, 1; 0, 2] ∧
      geLower A * geUpper A = A ∧
      A.det = 2 ∧
      IsUnit A.det ∧
      growthFactor A = 2 := by
  intro A
  have h1 : geIter A 1 = !![1, 1; -1, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, geIter_succ, geStep_apply]; norm_num
  have hpiv : HasNonzeroPivots A := by
    intro k; fin_cases k <;> simp [A, h1]
  have hL_eq : geLower A = !![1, 0; -1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [geLower_apply, A, h1]
  have hU_eq : geUpper A = !![1, 1; 0, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [geUpper_apply, A, h1]
  have hdet : A.det = 2 := by rw [det_eq_prod_pivots hpiv, Fin.prod_univ_two]; simp [A, h1]
  have hmax : geMaxNorm A = 1 := by
    rw [geMaxNorm_eq_sup' (by decide : 0 < 2)]; simp [Fin.univ_succ, A]
  have htrace : geTraceMaxNorm A = 2 := by
    refine le_antisymm ?_ (by simpa [h1] using norm_geIter_le_geTraceMaxNorm A 1 1 1)
    rw [geTraceMaxNorm_le_iff zero_le_two]
    intro k i j; fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [A, h1]
  have hgf : growthFactor A = 2 := by rw [growthFactor_eq_div, htrace, hmax, div_one]
  exact ⟨hpiv, isUnitLowerTriangular_geLower hpiv, isUpperTriangular_geUpper A,
    hL_eq, hU_eq, geLower_mul_geUpper_eq hpiv, hdet, isUnit_det_of_hasNonzeroPivots hpiv, hgf⟩

/-- Negative `[Nontrivial]` witness on `Fin 2` over `ℝ`: the swap matrix `!![0, 1; 1, 0]` is
invertible (`det = -1`) yet fails `HasNonzeroPivots` and admits no unit-lower LU factorization. -/
theorem not_hasNonzeroPivots_swap_fin_two :
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    IsUnit B.det ∧
      ¬ HasNonzeroPivots B ∧
      ¬ ∃ L U : Matrix (Fin 2) (Fin 2) ℝ,
        L.IsUnitLowerTriangular ∧ U.IsUpperTriangular ∧ B = L * U := by
  intro B
  have hdet : B.det = -1 := by simp [B, Matrix.det_fin_two]
  have hunit : IsUnit B.det := by rw [hdet]; exact isUnit_one.neg
  have hnpiv : ¬ HasNonzeroPivots B := fun h ↦ by have h0 := h 0; simp [B] at h0
  have hnlu : ¬ ∃ L U : Matrix (Fin 2) (Fin 2) ℝ,
      L.IsUnitLowerTriangular ∧ U.IsUpperTriangular ∧ B = L * U := fun ⟨L, U, hL, hU, hfac⟩ ↦
    hnpiv (hasNonzeroPivots_of_lu_factorization hunit hfac hL hU)
  exact ⟨hunit, hnpiv, hnlu⟩

/-- Sharpness witness for `geBlockDiagOne`: for `C = (1 / 2 : ℝ) • !![1, 1; -1, 1]` (which has
`geMaxNorm C = 1 / 2 < 1`), `growthFactor C = 2` whereas `growthFactor (geBlockDiagOne C) = 1`. -/
theorem growthFactor_geBlockDiagOne_lt_fin_two :
    let C : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • !![1, 1; -1, 1]
    C ≠ 0 ∧ HasNonzeroPivots C ∧ geMaxNorm C = 1 / 2 ∧
      growthFactor C = 2 ∧ growthFactor (geBlockDiagOne C) = 1 := by
  intro C
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; -1, 1]
  have hA := exists_lu_and_growthFactor_fin_two
  have hne : C ≠ 0 := fun h ↦ by have h00 := congrFun (congrFun h 0) 0; simp [C] at h00
  have hc : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hpiv : HasNonzeroPivots C := (hasNonzeroPivots_smul hc A).mpr hA.1
  have hgfA : growthFactor A = 2 := hA.2.2.2.2.2.2.2.2
  have hgfC : growthFactor C = 2 := by
    change growthFactor ((1 / 2 : ℝ) • A) = 2; rw [growthFactor_smul hc, hgfA]
  have hmaxA : geMaxNorm A = 1 := by
    rw [geMaxNorm_eq_sup' (by decide : 0 < 2)]; simp [Fin.univ_succ, A]
  have hmaxC : geMaxNorm C = 1 / 2 := by
    change geMaxNorm ((1 / 2 : ℝ) • A) = 1 / 2; rw [geMaxNorm_smul, hmaxA]; norm_num
  have htraceA : geTraceMaxNorm A = 2 := by
    have h := hgfA; rw [growthFactor_eq_div, hmaxA, div_one] at h; exact h
  have htraceC : geTraceMaxNorm C = 1 := by
    change geTraceMaxNorm ((1 / 2 : ℝ) • A) = 1; rw [geTraceMaxNorm_smul, htraceA]; norm_num
  have hgfBlock : growthFactor (geBlockDiagOne C) = 1 := by
    rw [growthFactor_eq_div, geTraceMaxNorm_geBlockDiagOne, geMaxNorm_geBlockDiagOne,
      htraceC, hmaxC]; norm_num
  exact ⟨hne, hpiv, hmaxC, hgfC, hgfBlock⟩

end Witnesses

end Matrix
