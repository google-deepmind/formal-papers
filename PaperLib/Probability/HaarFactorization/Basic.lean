module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.GaussianHouseholder
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.CornerBlock

import Mathlib.Tactic.Ring

/-!
# Generalized Householder Reflectors, Replacements, and Block Embeddings

Algebraic, unitary, suffix-zeroing, and measurability calculus for single-coordinate and suffix
elimination projections (`singleZeroProj`, `suffixProj`), row/column replacement (`rowReplace`,
`colReplace`), block-tail unitary embeddings (`blockTailMatrix`, `blockTailUnitary`), generalized
Householder reflectors (`genHouseholder`), and the Householder stabilizer decomposition on
`Matrix.unitaryGroup (Fin (m + 1)) 𝕜` over `RCLike 𝕜`.

## Main declarations

* `ProbabilityTheory.singleZeroProj`, `ProbabilityTheory.suffixProj`: coordinate and prefix
  elimination projections (`I - e_k e_kᴴ` and `diag(0_r, I_{n-r})`).
* `ProbabilityTheory.rowReplace`, `ProbabilityTheory.colReplace`: row and column replacement
  operators and their rank-one matrix decompositions (`rowReplace_eq_vecMulVec_add`,
  `colReplace_eq_vecMulVec_add`).
* `ProbabilityTheory.vecTail`, `ProbabilityTheory.blockTailMatrix`,
  `ProbabilityTheory.blockTailUnitary`: suffix vector slicing and block-diagonal unitary
  embeddings `diag(I_r, B)`.
* `ProbabilityTheory.genHouseholder`, `ProbabilityTheory.genHouseholderUnitary`: generalized
  Householder reflector `H_k(v) = diag(I_k, H(v[k:n]))` with suffix-zeroing, commutation,
  symmetry over `ℝ`, and measurability lemmas.
* `ProbabilityTheory.exists_cornerBlockSucc_eq_householderUnit_mul`: stabilizer factorization
  `U * (householderUnit g)ᴴ = (householderUnit (U *ᵥ g))ᴴ * cornerBlockSucc 1 R`.

## References

* Yue M. Lu, *Householder Dice: A Matrix-Free Algorithm for Simulating Dynamics on Gaussian and
  Random Orthogonal Ensembles*, arXiv:2101.07464 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Complex Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate Matrix

namespace ProbabilityTheory

/-! ### Single-coordinate and prefix elimination projections -/

section Projections

variable {𝕜 : Type*}

section Semiring

variable [Semiring 𝕜]

/-- `r`-prefix elimination projection `Z_{1:r} = diag(0_r, I_{n-r})`. -/
def suffixProj (n r : ℕ) : Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.diagonal fun i : Fin n ↦ if (i : ℕ) < r then 0 else 1

/-- Definitional expansion of `ProbabilityTheory.suffixProj`. -/
theorem suffixProj_def (n r : ℕ) :
    suffixProj (𝕜 := 𝕜) n r = Matrix.diagonal fun i : Fin n ↦ if (i : ℕ) < r then 0 else 1 :=
  (rfl)

/-- Entrywise evaluation of `suffixProj n r`. -/
@[simp]
theorem suffixProj_apply (n r : ℕ) (i j : Fin n) :
    suffixProj (𝕜 := 𝕜) n r i j = if i = j then (if (i : ℕ) < r then 0 else 1) else 0 := by
  rw [suffixProj_def, Matrix.diagonal_apply]

/-- `suffixProj n 0 = 1`. -/
@[simp]
theorem suffixProj_zero (n : ℕ) : suffixProj (𝕜 := 𝕜) n 0 = 1 := by
  ext i j; simp [Matrix.one_apply]

/-- `suffixProj n r = 0` whenever `n ≤ r`. -/
@[simp]
theorem suffixProj_of_le {n r : ℕ} (hr : n ≤ r) : suffixProj (𝕜 := 𝕜) n r = 0 := by
  ext i j
  rw [suffixProj_apply, Matrix.zero_apply]
  split_ifs with hij hlt
  · rfl
  · exfalso; exact hlt (lt_of_lt_of_le i.isLt hr)
  · rfl

/-- `suffixProj n r` is idempotent. -/
@[simp]
theorem suffixProj_mul_self (n r : ℕ) :
    suffixProj (𝕜 := 𝕜) n r * suffixProj (𝕜 := 𝕜) n r = suffixProj (𝕜 := 𝕜) n r := by
  rw [suffixProj_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; split_ifs <;> simp

/-- Multiplying `Pi.single k 1` on the right by `suffixProj n r` fixes `e_k` when `r ≤ k.1`. -/
theorem vecMul_single_suffixProj_of_le {n r : ℕ} {k : Fin n} (hrk : r ≤ k.val) :
    Pi.single k (1 : 𝕜) ᵥ* suffixProj (𝕜 := 𝕜) n r = Pi.single k 1 := by
  ext j
  rw [suffixProj_def, Matrix.vecMul_diagonal]
  by_cases hjk : j = k
  · subst hjk; simp [Nat.not_lt.mpr hrk]
  · simp [hjk]

/-- Multiplying `Pi.single k 1` on the right by `suffixProj n r` gives `0` when `k.1 < r`. -/
theorem vecMul_single_suffixProj_of_lt {n r : ℕ} {k : Fin n} (hkr : k.val < r) :
    Pi.single k (1 : 𝕜) ᵥ* suffixProj (𝕜 := 𝕜) n r = 0 := by
  ext j
  rw [suffixProj_def, Matrix.vecMul_diagonal, Pi.zero_apply]
  by_cases hjk : j = k
  · subst hjk; simp [hkr]
  · simp [hjk]

/-- Multiplying `suffixProj n r` on the right by `e_r` leaves `e_r` unchanged (when `r < n`). -/
theorem vecMul_single_suffixProj {n : ℕ} (k : Fin n) :
    Pi.single k (1 : 𝕜) ᵥ* suffixProj (𝕜 := 𝕜) n k.val = Pi.single k 1 :=
  vecMul_single_suffixProj_of_le le_rfl

/-- `suffixProj n r` fixes `e_k` whenever `r ≤ k.1`. -/
theorem suffixProj_mulVec_single_of_le {n r : ℕ} {k : Fin n} (hrk : r ≤ k.val) :
    suffixProj (𝕜 := 𝕜) n r *ᵥ Pi.single k 1 = Pi.single k 1 := by
  ext i
  rw [suffixProj_def, Matrix.mulVec_diagonal]
  by_cases hik : i = k
  · subst hik; simp [Nat.not_lt.mpr hrk]
  · simp [hik]

/-- `suffixProj n r` annihilates `e_k` whenever `k.1 < r`. -/
theorem suffixProj_mulVec_single_of_lt {n r : ℕ} {k : Fin n} (hkr : k.val < r) :
    suffixProj (𝕜 := 𝕜) n r *ᵥ Pi.single k 1 = 0 := by
  ext i
  rw [suffixProj_def, Matrix.mulVec_diagonal, Pi.zero_apply]
  by_cases hik : i = k
  · subst hik; simp [hkr]
  · simp [hik]

/-- `suffixProj n k` fixes `e_k`. -/
theorem suffixProj_mulVec_single {n : ℕ} (k : Fin n) :
    suffixProj (𝕜 := 𝕜) n k.val *ᵥ Pi.single k 1 = Pi.single k 1 :=
  suffixProj_mulVec_single_of_le le_rfl

/-- Coordinatewise action of `suffixProj n r *ᵥ v`. -/
theorem suffixProj_mulVec_apply (n r : ℕ) (v : Fin n → 𝕜) (i : Fin n) :
    (suffixProj (𝕜 := 𝕜) n r *ᵥ v) i = if (i : ℕ) < r then 0 else v i := by
  rw [suffixProj_def, Matrix.mulVec_diagonal]
  split_ifs <;> simp

/-- `suffixProj n r *ᵥ v = 0` iff all coordinates with index `≥ r` vanish. -/
theorem suffixProj_mulVec_eq_zero_iff (n r : ℕ) (v : Fin n → 𝕜) :
    suffixProj (𝕜 := 𝕜) n r *ᵥ v = 0 ↔ ∀ i : Fin n, r ≤ (i : ℕ) → v i = 0 := by
  constructor
  · intro h i hi
    have hi0 := congr_fun h i
    rw [suffixProj_mulVec_apply, ite_eq_right (Nat.not_lt.mpr hi)] at hi0
    exact hi0
  · intro h
    ext i
    rw [suffixProj_mulVec_apply, Pi.zero_apply]
    split_ifs with hlt
    · rfl
    · exact h i (Nat.not_lt.mp hlt)

end Semiring

section Ring

variable [Ring 𝕜]

/-- Single-coordinate elimination projection `Z_k = I - e_k e_kᵀ` zeroing coordinate `k`. -/
def singleZeroProj {n : ℕ} (k : Fin n) : Matrix (Fin n) (Fin n) 𝕜 :=
  1 - Matrix.vecMulVec (Pi.single k 1) (Pi.single k 1)

/-- Definitional expansion of `ProbabilityTheory.singleZeroProj`. -/
theorem singleZeroProj_def {n : ℕ} (k : Fin n) :
    singleZeroProj (𝕜 := 𝕜) k = 1 - Matrix.vecMulVec (Pi.single k 1) (Pi.single k 1) := (rfl)

/-- Diagonal representation of `singleZeroProj k`. -/
theorem singleZeroProj_eq_diagonal {n : ℕ} (k : Fin n) :
    singleZeroProj (𝕜 := 𝕜) k = Matrix.diagonal fun i ↦ if i = k then 0 else 1 := by
  ext i j
  rw [singleZeroProj_def, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hik : i = k <;> simp [hik]
  · simp only [hij, ↓reduceIte, zero_sub, neg_eq_zero]
    by_cases hik : i = k
    · subst hik; simp [Ne.symm hij]
    · simp [hik]

/-- Entrywise evaluation of `singleZeroProj k`. -/
@[simp]
theorem singleZeroProj_apply {n : ℕ} (k i j : Fin n) :
    singleZeroProj (𝕜 := 𝕜) k i j = if i = j then (if i = k then 0 else 1) else 0 := by
  rw [singleZeroProj_eq_diagonal, Matrix.diagonal_apply]

/-- `singleZeroProj k` fixes every basis vector `e_j` with `j ≠ k`. -/
theorem singleZeroProj_mulVec_single_of_ne {n : ℕ} {k j : Fin n} (h : j ≠ k) :
    singleZeroProj (𝕜 := 𝕜) k *ᵥ Pi.single j 1 = Pi.single j 1 := by
  ext i
  rw [singleZeroProj_eq_diagonal, Matrix.mulVec_diagonal]
  by_cases hij : i = j
  · subst hij; simp [h]
  · simp [hij]

/-- `singleZeroProj k` annihilates the basis vector `e_k`. -/
theorem singleZeroProj_mulVec_single_self {n : ℕ} (k : Fin n) :
    singleZeroProj (𝕜 := 𝕜) k *ᵥ Pi.single k 1 = 0 := by
  ext i
  rw [singleZeroProj_eq_diagonal, Matrix.mulVec_diagonal]
  by_cases hik : i = k <;> simp [hik]

/-- `singleZeroProj k` is idempotent. -/
@[simp]
theorem singleZeroProj_mul_self {n : ℕ} (k : Fin n) :
    singleZeroProj (𝕜 := 𝕜) k * singleZeroProj (𝕜 := 𝕜) k = singleZeroProj (𝕜 := 𝕜) k := by
  rw [singleZeroProj_eq_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; split_ifs <;> simp

/-- Telescoping `Z_k * Z_{1:k} = Z_{1:(k+1)}`. -/
theorem singleZeroProj_mul_suffixProj {n : ℕ} (k : Fin n) :
    singleZeroProj (𝕜 := 𝕜) k * suffixProj (𝕜 := 𝕜) n k.val = suffixProj (𝕜 :=
      𝕜) n (k.val + 1) := by
  rw [singleZeroProj_eq_diagonal, suffixProj_def, suffixProj_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext i
  by_cases hik : i = k
  · subst hik; simp
  · have hne : i.val ≠ k.val := fun h ↦ hik (Fin.ext h)
    by_cases hlt : i.val < k.val
    · have hlt1 : i.val < k.val + 1 := Nat.lt_succ_of_lt hlt
      simp [hik, hlt, hlt1]
    · have hgt1 : ¬ i.val < k.val + 1 := by omega
      simp [hik, hlt, hgt1]

/-- Symmetric telescoping `Z_{1:k} * Z_k = Z_{1:(k+1)}`. -/
theorem suffixProj_mul_singleZeroProj {n : ℕ} (k : Fin n) :
    suffixProj (𝕜 := 𝕜) n k.val * singleZeroProj (𝕜 := 𝕜) k = suffixProj (𝕜 :=
      𝕜) n (k.val + 1) := by
  rw [singleZeroProj_eq_diagonal, suffixProj_def, suffixProj_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext i
  by_cases hik : i = k
  · subst hik; simp
  · have hne : i.val ≠ k.val := fun h ↦ hik (Fin.ext h)
    by_cases hlt : i.val < k.val
    · have hlt1 : i.val < k.val + 1 := Nat.lt_succ_of_lt hlt
      simp [hik, hlt, hlt1]
    · have hgt1 : ¬ i.val < k.val + 1 := by omega
      simp [hik, hlt, hgt1]

end Ring

section StarRing

/-- `singleZeroProj k` is Hermitian. -/
@[simp]
theorem singleZeroProj_conjTranspose [Ring 𝕜] [StarRing 𝕜] {n : ℕ} (k : Fin n) :
    (singleZeroProj (𝕜 := 𝕜) k)ᴴ = singleZeroProj (𝕜 := 𝕜) k := by
  ext i j
  simp only [Matrix.conjTranspose_apply, singleZeroProj_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hik : i = k <;> simp [hik]
  · simp [hij, Ne.symm hij]

/-- `suffixProj n r` is Hermitian. -/
@[simp]
theorem suffixProj_conjTranspose [Semiring 𝕜] [StarRing 𝕜] (n r : ℕ) :
    (suffixProj (𝕜 := 𝕜) n r)ᴴ = suffixProj (𝕜 := 𝕜) n r := by
  ext i j
  simp only [Matrix.conjTranspose_apply, suffixProj_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hlt : i.val < r <;> simp [hlt]
  · simp [hij, Ne.symm hij]

end StarRing

end Projections

/-! ### Row and column replacement operators -/

section RowColReplace

variable {𝕜 : Type*}

/-- Replaces row `k` of `A : Matrix (Fin m) (Fin n) 𝕜` with `w : Fin n → 𝕜`. -/
def rowReplace {m n : ℕ} (k : Fin m) (A : Matrix (Fin m) (Fin n) 𝕜) (w : Fin n → 𝕜) :
    Matrix (Fin m) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦ if i = k then w j else A i j

/-- Definitional expansion of `ProbabilityTheory.rowReplace`. -/
theorem rowReplace_def {m n : ℕ} (k : Fin m) (A : Matrix (Fin m) (Fin n) 𝕜) (w : Fin n → 𝕜) :
    rowReplace k A w = Matrix.of fun i j ↦ if i = k then w j else A i j := (rfl)

/-- Entry evaluation on the replaced row `k`. -/
@[simp]
theorem rowReplace_apply_self {m n : ℕ} (k : Fin m) (A : Matrix (Fin m) (Fin n) 𝕜)
    (w : Fin n → 𝕜) (j : Fin n) : rowReplace k A w k j = w j := by
  simp [rowReplace_def]

/-- Entry evaluation off the replaced row `k`. -/
@[simp]
theorem rowReplace_apply_of_ne {m n : ℕ} {k i : Fin m} (hik : i ≠ k)
    (A : Matrix (Fin m) (Fin n) 𝕜) (w : Fin n → 𝕜) (j : Fin n) :
    rowReplace k A w i j = A i j := by
  simp [rowReplace_def, hik]

/-- Replaces column `k` of `A : Matrix (Fin m) (Fin n) 𝕜` with `u : Fin m → 𝕜`. -/
def colReplace {m n : ℕ} (k : Fin n) (A : Matrix (Fin m) (Fin n) 𝕜) (u : Fin m → 𝕜) :
    Matrix (Fin m) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦ if j = k then u i else A i j

/-- Definitional expansion of `ProbabilityTheory.colReplace`. -/
theorem colReplace_def {m n : ℕ} (k : Fin n) (A : Matrix (Fin m) (Fin n) 𝕜) (u : Fin m → 𝕜) :
    colReplace k A u = Matrix.of fun i j ↦ if j = k then u i else A i j := (rfl)

/-- Entry evaluation on the replaced column `k`. -/
@[simp]
theorem colReplace_apply_self {m n : ℕ} (k : Fin n) (A : Matrix (Fin m) (Fin n) 𝕜)
    (u : Fin m → 𝕜) (i : Fin m) : colReplace k A u i k = u i := by
  simp [colReplace_def]

/-- Entry evaluation off the replaced column `k`. -/
@[simp]
theorem colReplace_apply_of_ne {m n : ℕ} {k j : Fin n} (hjk : j ≠ k)
    (A : Matrix (Fin m) (Fin n) 𝕜) (u : Fin m → 𝕜) (i : Fin m) :
    colReplace k A u i j = A i j := by
  simp [colReplace_def, hjk]

/-- Transposing a row replacement yields the corresponding column replacement. -/
theorem rowReplace_transpose {m n : ℕ} (k : Fin m) (A : Matrix (Fin m) (Fin n) 𝕜)
    (w : Fin n → 𝕜) : (rowReplace k A w)ᵀ = colReplace k Aᵀ w := by
  ext j i
  by_cases hik : i = k
  · subst hik; simp
  · simp [hik]

/-- Transposing a column replacement yields the corresponding row replacement. -/
theorem colReplace_transpose {m n : ℕ} (k : Fin n) (A : Matrix (Fin m) (Fin n) 𝕜)
    (u : Fin m → 𝕜) : (colReplace k A u)ᵀ = rowReplace k Aᵀ u := by
  ext j i
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk]

section Ring

variable [Ring 𝕜]

/-- Algebraic decomposition `rowReplace k A w = e_k wᵀ + Z_k A`. -/
theorem rowReplace_eq_vecMulVec_add {m n : ℕ} (k : Fin m) (A : Matrix (Fin m) (Fin n) 𝕜)
    (w : Fin n → 𝕜) :
    rowReplace k A w = Matrix.vecMulVec (Pi.single k 1) w + singleZeroProj k * A := by
  ext i j
  rw [rowReplace_def, Matrix.of_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
    singleZeroProj_eq_diagonal, Matrix.diagonal_mul]
  by_cases hik : i = k
  · subst hik; simp
  · simp [hik]

/-- Algebraic decomposition `colReplace k A u = u e_kᵀ + A Z_k`. -/
theorem colReplace_eq_vecMulVec_add {m n : ℕ} (k : Fin n) (A : Matrix (Fin m) (Fin n) 𝕜)
    (u : Fin m → 𝕜) :
    colReplace k A u = Matrix.vecMulVec u (Pi.single k 1) + A * singleZeroProj k := by
  ext i j
  rw [colReplace_def, Matrix.of_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
    singleZeroProj_eq_diagonal, Matrix.mul_diagonal]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk]

end Ring

section Star

variable [Star 𝕜]

/-- Conjugate transpose turns `rowReplace` into `colReplace` with conjugated vector. -/
theorem rowReplace_conjTranspose {m n : ℕ} (k : Fin m) (A : Matrix (Fin m) (Fin n) 𝕜)
    (w : Fin n → 𝕜) : (rowReplace k A w)ᴴ = colReplace k Aᴴ (star w) := by
  ext j i
  rw [Matrix.conjTranspose_apply]
  by_cases hik : i = k
  · subst hik; simp
  · simp [hik]

/-- Conjugate transpose turns `colReplace` into `rowReplace` with conjugated vector. -/
theorem colReplace_conjTranspose {m n : ℕ} (k : Fin n) (A : Matrix (Fin m) (Fin n) 𝕜)
    (u : Fin m → 𝕜) : (colReplace k A u)ᴴ = rowReplace k Aᴴ (star u) := by
  ext j i
  rw [Matrix.conjTranspose_apply]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk]

end Star

section Measurable

variable [MeasurableSpace 𝕜]

/-- `rowReplace k` is jointly measurable in `(A, w)`. -/
theorem measurable_rowReplace {m n : ℕ} (k : Fin m) :
    Measurable fun p : Matrix (Fin m) (Fin n) 𝕜 × (Fin n → 𝕜) ↦ rowReplace k p.1 p.2 := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  by_cases hik : i = k
  · subst hik
    simp_rw [rowReplace_apply_self]
    exact (measurable_pi_apply j).comp measurable_snd
  · simp_rw [rowReplace_apply_of_ne hik]
    exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)

/-- `colReplace k` is jointly measurable in `(A, u)`. -/
theorem measurable_colReplace {m n : ℕ} (k : Fin n) :
    Measurable fun p : Matrix (Fin m) (Fin n) 𝕜 × (Fin m → 𝕜) ↦ colReplace k p.1 p.2 := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  by_cases hjk : j = k
  · subst hjk
    simp_rw [colReplace_apply_self]
    exact (measurable_pi_apply i).comp measurable_snd
  · simp_rw [colReplace_apply_of_ne hjk]
    exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)

end Measurable

end RowColReplace

/-! ### Vector suffix slicing and block-tail embeddings -/

section BlockTail

variable {𝕜 : Type*}

/-- Suffix subvector `v[r : n]` consisting of coordinates `r, r + 1, ..., n - 1`. -/
def vecTail {n : ℕ} (r : ℕ) (v : Fin n → 𝕜) : Fin (n - r) → 𝕜 :=
  fun i ↦ v ⟨r + i.val, by omega⟩

/-- Definitional expansion of `ProbabilityTheory.vecTail`. -/
theorem vecTail_def {n : ℕ} (r : ℕ) (v : Fin n → 𝕜) :
    vecTail r v = fun i : Fin (n - r) ↦ v ⟨r + i.val, by omega⟩ := (rfl)

/-- Entrywise evaluation of `vecTail`. -/
@[simp]
theorem vecTail_apply {n : ℕ} (r : ℕ) (v : Fin n → 𝕜) (i : Fin (n - r)) :
    vecTail r v i = v ⟨r + i.val, by omega⟩ := (rfl)

/-- `vecTail 0 v` agrees with `v` under `Fin.cast`. -/
theorem vecTail_zero {n : ℕ} (v : Fin n → 𝕜) (i : Fin (n - 0)) :
    vecTail 0 v i = v (i.cast (Nat.sub_zero n)) := by
  simp

/-- `vecTail` is measurable. -/
theorem measurable_vecTail [MeasurableSpace 𝕜] {n : ℕ} (r : ℕ) :
    Measurable (vecTail (𝕜 := 𝕜) (n := n) r) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨r + i.val, by omega⟩ : Fin n)

section ZeroOne

variable [Zero 𝕜] [One 𝕜]

/-- Block-diagonal matrix `diag(I_{min r n}, B)` embedding an `(n - r) × (n - r)` matrix `B` into
the bottom-right coordinates `{r, ..., n - 1}` of `Matrix (Fin n) (Fin n) 𝕜`. -/
def blockTailMatrix {n : ℕ} (r : ℕ) (B : Matrix (Fin (n - r)) (Fin (n - r)) 𝕜) :
    Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦
    if hi : r ≤ (i : ℕ) then
      if hj : r ≤ (j : ℕ) then B ⟨i.val - r, by omega⟩ ⟨j.val - r, by omega⟩ else 0
    else if i = j then 1 else 0

/-- Definitional expansion of `ProbabilityTheory.blockTailMatrix`. -/
theorem blockTailMatrix_def {n : ℕ} (r : ℕ) (B : Matrix (Fin (n - r)) (Fin (n - r)) 𝕜) :
    blockTailMatrix r B = Matrix.of fun (i j : Fin n) ↦
      if hi : r ≤ (i : ℕ) then
        if hj : r ≤ (j : ℕ) then B ⟨i.val - r, by omega⟩ ⟨j.val - r, by omega⟩ else 0
      else if i = j then 1 else 0 := (rfl)

/-- Bottom-right block entry of `blockTailMatrix r B`. -/
@[simp]
theorem blockTailMatrix_apply_of_le {n : ℕ} (r : ℕ)
    (B : Matrix (Fin (n - r)) (Fin (n - r)) 𝕜) {i j : Fin n} (hi : r ≤ i.val) (hj : r ≤ j.val) :
    blockTailMatrix r B i j = B ⟨i.val - r, by omega⟩ ⟨j.val - r, by omega⟩ := by
  rw [blockTailMatrix_def, Matrix.of_apply, dite_eq_left hi, dite_eq_left hj]

/-- Top-right off-diagonal block of `blockTailMatrix r B` vanishes. -/
@[simp]
theorem blockTailMatrix_apply_of_lt_left {n : ℕ} (r : ℕ)
    (B : Matrix (Fin (n - r)) (Fin (n - r)) 𝕜) {i j : Fin n} (hi : i.val < r) :
    blockTailMatrix r B i j = if i = j then 1 else 0 := by
  rw [blockTailMatrix_def, Matrix.of_apply, dite_eq_right (Nat.not_le.mpr hi)]

/-- Bottom-left off-diagonal block of `blockTailMatrix r B` vanishes. -/
@[simp]
theorem blockTailMatrix_apply_of_lt_right {n : ℕ} (r : ℕ)
    (B : Matrix (Fin (n - r)) (Fin (n - r)) 𝕜) {i j : Fin n} (hi : r ≤ i.val) (hj : j.val < r) :
    blockTailMatrix r B i j = 0 := by
  rw [blockTailMatrix_def, Matrix.of_apply, dite_eq_left hi, dite_eq_right (Nat.not_le.mpr hj)]

/-- `blockTailMatrix 1 B` on `Fin (m + 1)` equals `Matrix.cornerBlockSucc 1 B` up to `finCongr`. -/
theorem blockTailMatrix_one_eq_cornerBlockSucc {m : ℕ}
    (B : Matrix (Fin ((m + 1) - 1)) (Fin ((m + 1) - 1)) 𝕜) :
    blockTailMatrix 1 B =
      Matrix.cornerBlockSucc (1 : 𝕜) (Matrix.reindex (finCongr (Nat.add_sub_cancel m 1))
        (finCongr (Nat.add_sub_cancel m 1)) B) := by
  have h0 : ((0 : Fin (m + 1)) : ℕ) < 1 := by simp
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [blockTailMatrix_apply_of_lt_left 1 B h0]
  · simp [blockTailMatrix_apply_of_lt_left 1 B h0, (Fin.succ_ne_zero j').symm]
  · simp [blockTailMatrix_apply_of_lt_right 1 B (by simp : 1 ≤ (i'.succ : ℕ)) h0]
  · have hi : 1 ≤ (i'.succ : ℕ) := by simp
    have hj : 1 ≤ (j'.succ : ℕ) := by simp
    rw [blockTailMatrix_apply_of_le 1 B hi hj, Matrix.cornerBlockSucc_succ_succ,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    rfl

end ZeroOne

/-- `blockTailMatrix r` is measurable. -/
theorem measurable_blockTailMatrix [Zero 𝕜] [One 𝕜] [MeasurableSpace 𝕜] {n : ℕ} (r : ℕ) :
    Measurable (blockTailMatrix (𝕜 := 𝕜) (n := n) r) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  by_cases hi : r ≤ (i : ℕ)
  · by_cases hj : r ≤ (j : ℕ)
    · simp_rw [blockTailMatrix_apply_of_le r _ hi hj]
      exact measurable_matrix_entry ⟨i.val - r, by omega⟩ ⟨j.val - r, by omega⟩
    · simp_rw [blockTailMatrix_apply_of_lt_right r _ hi (Nat.not_le.mp hj)]
      exact measurable_const
  · simp_rw [blockTailMatrix_apply_of_lt_left r _ (Nat.not_le.mp hi)]
    exact measurable_const

section Semiring

variable [Semiring 𝕜]

/-- `blockTailMatrix r 1 = 1`. -/
@[simp]
theorem blockTailMatrix_one {n : ℕ} (r : ℕ) :
    blockTailMatrix r (1 : Matrix (Fin (n - r)) (Fin (n - r)) 𝕜) = 1 := by
  ext i j
  rw [Matrix.one_apply]
  by_cases hi : r ≤ (i : ℕ)
  · by_cases hj : r ≤ (j : ℕ)
    · rw [blockTailMatrix_apply_of_le r 1 hi hj, Matrix.one_apply]
      have hiff : (⟨i.val - r, by omega⟩ : Fin (n - r)) = ⟨j.val - r, by omega⟩ ↔ i = j := by
        simp only [Fin.ext_iff]; omega
      simp [hiff]
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      rw [blockTailMatrix_apply_of_lt_right r 1 hi (Nat.not_le.mp hj), ite_eq_right hij]
  · rw [blockTailMatrix_apply_of_lt_left r 1 (Nat.not_le.mp hi)]

private lemma sum_ite_le_eq_sum_tail {α : Type*} [AddCommMonoid α] {n : ℕ} (r : ℕ)
    (f : Fin n → α) :
    (∑ k : Fin n, if r ≤ k.val then f k else 0) =
      ∑ t : Fin (n - r), f ⟨r + t.val, by have := t.isLt; omega⟩ := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun k hk ↦ ⟨k.val - r, by have := (Finset.mem_filter.mp hk).2; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro a₁ ha₁ a₂ ha₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
    exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  · intro t _
    exact ⟨⟨r + t.val, by have := t.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Nat.le_add_right r t.val⟩, Fin.ext (by simp)⟩
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact congrArg f (Fin.ext (by simp; omega))

/-- Multiplicativity of `blockTailMatrix r`. -/
@[simp]
theorem blockTailMatrix_mul {n : ℕ} (r : ℕ)
    (A B : Matrix (Fin (n - r)) (Fin (n - r)) 𝕜) :
    blockTailMatrix r A * blockTailMatrix r B = blockTailMatrix r (A * B) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : r ≤ (i : ℕ)
  · by_cases hj : r ≤ (j : ℕ)
    · rw [blockTailMatrix_apply_of_le r (A * B) hi hj, Matrix.mul_apply]
      have hlt : ∀ k : Fin n, k.val - r < n - r := fun k ↦ by omega
      have hterm : ∀ k : Fin n, blockTailMatrix r A i k * blockTailMatrix r B k j =
          if r ≤ k.val
            then A ⟨i.val - r, hlt i⟩ ⟨k.val - r, hlt k⟩ * B ⟨k.val - r, hlt k⟩ ⟨j.val - r, hlt j⟩
            else 0 := by
        intro k
        by_cases hk : r ≤ k.val
        · simp [hi, hj, hk]
        · simp [blockTailMatrix_apply_of_lt_right r A hi (Nat.not_le.mp hk), hk]
      simp_rw [hterm]
      rw [sum_ite_le_eq_sum_tail r
        (fun k ↦ A ⟨i.val - r, hlt i⟩ ⟨k.val - r, hlt k⟩ * B ⟨k.val - r, hlt k⟩ ⟨j.val - r, hlt j⟩)]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have ht : (⟨(⟨r + t.val, by have := t.isLt; omega⟩ : Fin n).val - r,
          hlt ⟨r + t.val, by have := t.isLt; omega⟩⟩ : Fin (n - r)) = t :=
        Fin.ext (by simp)
      simp only [ht]
    · rw [blockTailMatrix_apply_of_lt_right r (A * B) hi (Nat.not_le.mp hj)]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : r ≤ k.val
      · rw [blockTailMatrix_apply_of_lt_right r B hk (Nat.not_le.mp hj), mul_zero]
      · rw [blockTailMatrix_apply_of_lt_right r A hi (Nat.not_le.mp hk), zero_mul]
  · rw [blockTailMatrix_apply_of_lt_left r (A * B) (Nat.not_le.mp hi)]
    rw [Finset.sum_eq_single i]
    · simp only [Nat.not_le.mp hi, ↓reduceIte, blockTailMatrix_apply_of_lt_left, one_mul]
    · intro k _ hki
      rw [blockTailMatrix_apply_of_lt_left r A (Nat.not_le.mp hi), ite_eq_right hki.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h

/-- `blockTailMatrix r` commutes with `suffixProj n j` whenever `j ≤ r`. -/
theorem commute_suffixProj_blockTailMatrix {n r j : ℕ} (hjr : j ≤ r)
    (B : Matrix (Fin (n - r)) (Fin (n - r)) 𝕜) :
    suffixProj (𝕜 := 𝕜) n j * blockTailMatrix r B =
      blockTailMatrix r B * suffixProj (𝕜 := 𝕜) n j := by
  ext a b
  rw [suffixProj_def, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases ha : r ≤ a.val
  · by_cases hb : r ≤ b.val
    · have haj : ¬ a.val < j := by omega
      have hbj : ¬ b.val < j := by omega
      simp [haj, hbj]
    · simp [blockTailMatrix_apply_of_lt_right r B ha (Nat.not_le.mp hb)]
  · have har : a.val < r := Nat.not_le.mp ha
    by_cases hab : a = b
    · subst hab; simp [blockTailMatrix_apply_of_lt_left r B har]
    · simp [blockTailMatrix_apply_of_lt_left r B har, hab]

/-- Star / conjugate-transpose commutes with `blockTailMatrix r`. -/
@[simp]
theorem blockTailMatrix_conjTranspose [StarRing 𝕜] {n : ℕ} (r : ℕ)
    (B : Matrix (Fin (n - r)) (Fin (n - r)) 𝕜) :
    (blockTailMatrix r B)ᴴ = blockTailMatrix r Bᴴ := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  by_cases hi : r ≤ (i : ℕ) <;> by_cases hj : r ≤ (j : ℕ)
  · rw [blockTailMatrix_apply_of_le r B hj hi, blockTailMatrix_apply_of_le r Bᴴ hi hj,
      Matrix.conjTranspose_apply]
  · have hji : j ≠ i := fun h ↦ absurd (h ▸ hi) hj
    rw [blockTailMatrix_apply_of_lt_left r B (Nat.not_le.mp hj), ite_eq_right hji,
      blockTailMatrix_apply_of_lt_right r Bᴴ hi (Nat.not_le.mp hj), star_zero]
  · have hij : i ≠ j := fun h ↦ absurd (h ▸ hj) hi
    rw [blockTailMatrix_apply_of_lt_right r B hj (Nat.not_le.mp hi),
      blockTailMatrix_apply_of_lt_left r Bᴴ (Nat.not_le.mp hi), ite_eq_right hij, star_zero]
  · rw [blockTailMatrix_apply_of_lt_left r B (Nat.not_le.mp hj),
      blockTailMatrix_apply_of_lt_left r Bᴴ (Nat.not_le.mp hi)]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]

end Semiring

section UnitaryGroup

variable [CommRing 𝕜] [StarRing 𝕜]

/-- For unitary `B`, `blockTailMatrix r B` belongs to `Matrix.unitaryGroup (Fin n) 𝕜`. -/
theorem blockTailMatrix_mem_unitaryGroup {n : ℕ} (r : ℕ)
    {B : Matrix (Fin (n - r)) (Fin (n - r)) 𝕜} (hB : B ∈ Matrix.unitaryGroup (Fin (n - r)) 𝕜) :
    blockTailMatrix r B ∈ Matrix.unitaryGroup (Fin n) 𝕜 := by
  rw [Matrix.mem_unitaryGroup_iff'] at hB ⊢
  rw [Matrix.star_eq_conjTranspose, blockTailMatrix_conjTranspose, blockTailMatrix_mul,
    ← Matrix.star_eq_conjTranspose, hB, blockTailMatrix_one]

/-- Block-diagonal group homomorphism `U(n - r) →* U(n)`. -/
def blockTailUnitary (n r : ℕ) :
    Matrix.unitaryGroup (Fin (n - r)) 𝕜 →* Matrix.unitaryGroup (Fin n) 𝕜 where
  toFun B := ⟨blockTailMatrix r B.val, blockTailMatrix_mem_unitaryGroup r B.property⟩
  map_one' := Subtype.ext (blockTailMatrix_one r)
  map_mul' A B := Subtype.ext (blockTailMatrix_mul r A.val B.val).symm

/-- Underlying matrix of `blockTailUnitary n r B`. -/
@[simp]
theorem coe_blockTailUnitary (n r : ℕ) (B : Matrix.unitaryGroup (Fin (n - r)) 𝕜) :
    (blockTailUnitary (𝕜 := 𝕜) n r B : Matrix (Fin n) (Fin n) 𝕜) = blockTailMatrix r B.val :=
  (rfl)

/-- `blockTailUnitary` is measurable. -/
theorem measurable_blockTailUnitary [MeasurableSpace 𝕜] (n r : ℕ) :
    Measurable (blockTailUnitary (𝕜 := 𝕜) n r) :=
  Measurable.subtype_mk ((measurable_blockTailMatrix r).comp measurable_subtypeVal)

/-- Embedding `U(m) →* U(m + 1)` placing `1` in the `(0, 0)` corner and `B` in the bottom-right
`m × m` block. -/
def cornerBlockOneUnitary (m : ℕ) :
    Matrix.unitaryGroup (Fin m) 𝕜 →* Matrix.unitaryGroup (Fin (m + 1)) 𝕜 where
  toFun B := Matrix.UnitaryGroup.prodBlockSucc 𝕜 m (1, B)
  map_one' := by
    change Matrix.UnitaryGroup.prodBlockSucc 𝕜 m 1 = 1
    exact MonoidHom.map_one _
  map_mul' A B := by
    rw [← MonoidHom.map_mul]; congr 1; simp

/-- Underlying matrix of `cornerBlockOneUnitary m B` is `Matrix.cornerBlockSucc 1 B.1`. -/
@[simp]
theorem coe_cornerBlockOneUnitary (m : ℕ) (B : Matrix.unitaryGroup (Fin m) 𝕜) :
    (cornerBlockOneUnitary (𝕜 := 𝕜) m B : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) =
      Matrix.cornerBlockSucc 1 B.val := by
  change (Matrix.UnitaryGroup.prodBlockSucc 𝕜 m (1, B) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) = Matrix.cornerBlockSucc 1 B.val
  ext p q
  refine Fin.cases ?_ (fun i ↦ ?_) p <;> refine Fin.cases ?_ (fun j ↦ ?_) q <;> simp

/-- `cornerBlockOneUnitary` is continuous. -/
theorem continuous_cornerBlockOneUnitary [TopologicalSpace 𝕜] (m : ℕ) :
    Continuous (cornerBlockOneUnitary (𝕜 := 𝕜) m) := by
  refine continuous_induced_rng.mpr ?_
  have hval : (Subtype.val ∘ ⇑(cornerBlockOneUnitary (𝕜 := 𝕜) m) :
        Matrix.unitaryGroup (Fin m) 𝕜 → Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) =
      fun B ↦ Matrix.cornerBlockSucc 1 B.val :=
    funext (coe_cornerBlockOneUnitary m)
  rw [hval]
  refine continuous_pi fun p ↦ continuous_pi fun q ↦ ?_
  refine Fin.cases ?_ (fun i ↦ ?_) p <;> refine Fin.cases ?_ (fun j ↦ ?_) q
  · simp only [Matrix.cornerBlockSucc_zero_zero]; exact continuous_const
  · simp only [Matrix.cornerBlockSucc_zero_succ]; exact continuous_const
  · simp only [Matrix.cornerBlockSucc_succ_zero]; exact continuous_const
  · simp only [Matrix.cornerBlockSucc_succ_succ]
    have hsub : Continuous (fun B : Matrix.unitaryGroup (Fin m) 𝕜 ↦ B.val) :=
      continuous_subtypeVal
    exact (continuous_apply j).comp ((continuous_apply i).comp hsub)

/-- `cornerBlockOneUnitary` is measurable. -/
theorem measurable_cornerBlockOneUnitary [MeasurableSpace 𝕜] (m : ℕ) :
    Measurable (cornerBlockOneUnitary (𝕜 := 𝕜) m) := by
  refine Measurable.subtype_mk ?_
  change Measurable fun B : Matrix.unitaryGroup (Fin m) 𝕜 ↦
    (cornerBlockOneUnitary (𝕜 := 𝕜) m B : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜)
  have hval : (fun B : Matrix.unitaryGroup (Fin m) 𝕜 ↦
        (cornerBlockOneUnitary (𝕜 := 𝕜) m B : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜)) =
      fun B ↦ Matrix.cornerBlockSucc 1 B.val :=
    funext (coe_cornerBlockOneUnitary m)
  rw [hval]
  refine measurable_pi_iff.mpr fun p ↦ measurable_pi_iff.mpr fun q ↦ ?_
  refine Fin.cases ?_ (fun i ↦ ?_) p <;> refine Fin.cases ?_ (fun j ↦ ?_) q
  · simp only [Matrix.cornerBlockSucc_zero_zero]; exact measurable_const
  · simp only [Matrix.cornerBlockSucc_zero_succ]; exact measurable_const
  · simp only [Matrix.cornerBlockSucc_succ_zero]; exact measurable_const
  · simp only [Matrix.cornerBlockSucc_succ_succ]
    have hsub : Measurable (fun B : Matrix.unitaryGroup (Fin m) 𝕜 ↦ B.val) :=
      measurable_subtypeVal
    exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hsub)

end UnitaryGroup

end BlockTail

/-! ### Generalized Householder reflectors and stabilizer factorization -/

section GeneralizedHouseholder

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Generalized Householder reflector `H_k(v) = diag(I_k, H(v[k:n]))` on `Fin n → 𝕜` sending the
suffix `v[k:n]` to `‖v[k:n]‖₂ e₀` and fixing coordinates `< k`. -/
def genHouseholder {n : ℕ} (k : Fin n) (v : Fin n → 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  let e : Fin (n - k.val) ≃ Fin ((n - k.val - 1) + 1) := finCongr (by have := k.isLt; omega)
  blockTailMatrix k.val (Matrix.reindex e.symm e.symm (householderUnit (vecTail k.val v ∘ e.symm)))

/-- Definitional expansion of `ProbabilityTheory.genHouseholder`. -/
theorem genHouseholder_def {n : ℕ} (k : Fin n) (v : Fin n → 𝕜) :
    genHouseholder k v =
      let e : Fin (n - k.val) ≃ Fin ((n - k.val - 1) + 1) := finCongr (by have := k.isLt; omega)
      blockTailMatrix k.val
        (Matrix.reindex e.symm e.symm (householderUnit (vecTail k.val v ∘ e.symm))) := (rfl)

/-- If the suffix `v[k:n]` vanishes, then `genHouseholder k v = 1`. -/
theorem genHouseholder_eq_one_of_vecTail_eq_zero {n : ℕ} {k : Fin n} {v : Fin n → 𝕜}
    (hv : vecTail k.val v = 0) : genHouseholder k v = 1 := by
  rw [genHouseholder_def]
  dsimp only
  set e : Fin (n - k.val) ≃ Fin ((n - k.val - 1) + 1) := finCongr (by have := k.isLt; omega)
  have hzero : vecTail k.val v ∘ e.symm = 0 := by
    ext i; simp [hv]
  simp [hzero, householderUnit_def]

/-- `genHouseholder 0 v` on `Fin (m + 1)` coincides with `householderUnit v`. -/
theorem genHouseholder_zero_eq_householderUnit {m : ℕ} (v : Fin (m + 1) → 𝕜) :
    genHouseholder (0 : Fin (m + 1)) v = householderUnit v := by
  rw [genHouseholder_def]
  dsimp only
  ext i j
  have hi0 : ((0 : Fin (m + 1)) : ℕ) ≤ i.val := Nat.zero_le _
  have hj0 : ((0 : Fin (m + 1)) : ℕ) ≤ j.val := Nat.zero_le _
  rw [blockTailMatrix_apply_of_le (0 : Fin (m + 1)).val _ hi0 hj0, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  have hfn : vecTail (0 : Fin (m + 1)).val v ∘
      (finCongr (by simp : (m + 1) - (0 : Fin (m + 1)).val =
        (m + 1) - (0 : Fin (m + 1)).val - 1 + 1)).symm = v := by
    ext p
    exact congrArg v (Fin.ext (by simp; rfl))
  rw [hfn]
  congr

omit [RCLike 𝕜] in
private lemma reindex_conjTranspose {α β γ δ : Type*} [Star 𝕜] (e₁ : α ≃ γ) (e₂ : β ≃ δ)
    (A : Matrix α β 𝕜) :
    (Matrix.reindex e₁ e₂ A)ᴴ = Matrix.reindex e₂ e₁ Aᴴ := by
  ext i j; simp

/-- `(genHouseholder k v)ᴴ * genHouseholder k v = 1`. -/
@[simp]
theorem genHouseholder_conjTranspose_mul {n : ℕ} (k : Fin n) (v : Fin n → 𝕜) :
    (genHouseholder k v)ᴴ * genHouseholder k v = 1 := by
  rw [genHouseholder_def]
  dsimp only
  rw [blockTailMatrix_conjTranspose, blockTailMatrix_mul, reindex_conjTranspose,
    Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    conjTranspose_mul_householderUnit, Matrix.submatrix_one_equiv, blockTailMatrix_one]

/-- `genHouseholder k v * (genHouseholder k v)ᴴ = 1`. -/
@[simp]
theorem genHouseholder_mul_conjTranspose {n : ℕ} (k : Fin n) (v : Fin n → 𝕜) :
    genHouseholder k v * (genHouseholder k v)ᴴ = 1 := by
  rw [genHouseholder_def]
  dsimp only
  rw [blockTailMatrix_conjTranspose, blockTailMatrix_mul, reindex_conjTranspose,
    Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    householderUnit_mul_conjTranspose, Matrix.submatrix_one_equiv, blockTailMatrix_one]

/-- `genHouseholder k v` lies in `Matrix.unitaryGroup (Fin n) 𝕜`. -/
theorem genHouseholder_mem_unitaryGroup {n : ℕ} (k : Fin n) (v : Fin n → 𝕜) :
    genHouseholder k v ∈ Matrix.unitaryGroup (Fin n) 𝕜 := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  exact genHouseholder_mul_conjTranspose k v

/-- Bundled unitary generalized Householder reflector in `Matrix.unitaryGroup (Fin n) 𝕜`. -/
def genHouseholderUnitary {n : ℕ} (k : Fin n) (v : Fin n → 𝕜) : Matrix.unitaryGroup (Fin n) 𝕜 :=
  ⟨genHouseholder k v, genHouseholder_mem_unitaryGroup k v⟩

/-- Coercion of `genHouseholderUnitary k v` to a matrix is `genHouseholder k v`. -/
@[simp]
theorem coe_genHouseholderUnitary {n : ℕ} (k : Fin n) (v : Fin n → 𝕜) :
    (genHouseholderUnitary k v : Matrix (Fin n) (Fin n) 𝕜) = genHouseholder k v := (rfl)

/-- For `i < k`, `(genHouseholder k v *ᵥ v) i = v i`. -/
theorem genHouseholder_mulVec_of_lt {n : ℕ} {k i : Fin n} (hik : i < k) (v : Fin n → 𝕜) :
    (genHouseholder k v *ᵥ v) i = v i := by
  rw [genHouseholder_def, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i]
  · simp [blockTailMatrix_apply_of_lt_left, hik]
  · intro j _ hji
    rw [blockTailMatrix_apply_of_lt_left _ _ hik, ite_eq_right hji.symm, zero_mul]
  · intro h; exact absurd (Finset.mem_univ i) h

private theorem genHouseholder_mulVec_of_le {n : ℕ} {k i : Fin n} (hki : k ≤ i)
    (v : Fin n → 𝕜) :
    (genHouseholder k v *ᵥ v) i = if i = k then (vecL2Norm (vecTail k.val v) : 𝕜) else 0 := by
  rw [genHouseholder_def]
  set e : Fin (n - k.val) ≃ Fin ((n - k.val - 1) + 1) := finCongr (by have := k.isLt; omega)
  let w : Fin ((n - k.val - 1) + 1) → 𝕜 := vecTail k.val v ∘ e.symm
  have hlt : ∀ j : Fin n, j.val - k.val < n - k.val := fun j ↦ by omega
  let idx : Fin ((n - k.val - 1) + 1) := e ⟨i.val - k.val, hlt i⟩
  have hmul : (blockTailMatrix k.val (Matrix.reindex e.symm e.symm (householderUnit w)) *ᵥ v) i =
      (householderUnit w *ᵥ w) idx := by
    rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
    have hterm : ∀ j : Fin n, blockTailMatrix k.val
          (Matrix.reindex e.symm e.symm (householderUnit w)) i j * v j =
        if k.val ≤ j.val
          then householderUnit w idx (e ⟨j.val - k.val, hlt j⟩) * w (e ⟨j.val - k.val, hlt j⟩)
          else 0 := by
      intro j
      by_cases hj : k.val ≤ j.val
      · simp only [hj, ↓reduceIte, blockTailMatrix_apply_of_le k.val _ hki hj,
          Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, idx, w,
          Function.comp_apply, Equiv.symm_apply_apply]
        congr 2; ext; simp; omega
      · simp [hj, blockTailMatrix_apply_of_lt_right k.val _ hki (Nat.not_le.mp hj)]
    simp_rw [hterm]
    rw [sum_ite_le_eq_sum_tail k.val
      (fun j ↦ householderUnit w idx (e ⟨j.val - k.val, hlt j⟩) * w (e ⟨j.val - k.val, hlt j⟩))]
    have hsub (t : Fin (n - k.val)) :
        (⟨(⟨k.val + t.val, by have := t.isLt; omega⟩ : Fin n).val - k.val,
          hlt ⟨k.val + t.val, by have := t.isLt; omega⟩⟩ : Fin (n - k.val)) = t :=
      Fin.ext (by simp)
    simp_rw [hsub]
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  rw [hmul, householderUnit_mulVec]
  have hnorm : vecL2Norm w = vecL2Norm (vecTail k.val v) := by
    have hsq : vecL2Norm w ^ 2 = vecL2Norm (vecTail k.val v) ^ 2 := by
      rw [vecL2Norm_sq, vecL2Norm_sq]
      exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
    nlinarith [vecL2Norm_nonneg w, vecL2Norm_nonneg (vecTail k.val v)]
  rw [hnorm, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  have hidx0 : idx = 0 ↔ i = k := by
    constructor
    · intro h
      have h0 := congrArg Fin.val h
      dsimp [idx, e, finCongr] at h0
      exact Fin.ext (by omega)
    · intro h; subst h; apply Fin.ext; dsimp [idx, e, finCongr]; simp
  simp [hidx0]

/-- `(genHouseholder k v *ᵥ v) k = vecL2Norm (vecTail k.1 v)`. -/
@[simp]
theorem genHouseholder_mulVec_self {n : ℕ} (k : Fin n) (v : Fin n → 𝕜) :
    (genHouseholder k v *ᵥ v) k = (vecL2Norm (vecTail k.val v) : 𝕜) := by
  simp [genHouseholder_mulVec_of_le le_rfl v]

/-- For `k < i`, `(genHouseholder k v *ᵥ v) i = 0`. -/
theorem genHouseholder_mulVec_of_gt {n : ℕ} {k i : Fin n} (hki : k < i) (v : Fin n → 𝕜) :
    (genHouseholder k v *ᵥ v) i = 0 := by
  rw [genHouseholder_mulVec_of_le hki.le v, ite_eq_right hki.ne']

/-- Generalized Householder zeroing identity `Z_{1:(k+1)} H_k(v) v = 0`. -/
theorem suffixProj_succ_mulVec_genHouseholder {n : ℕ} (k : Fin n) (v : Fin n → 𝕜) :
    suffixProj (𝕜 := 𝕜) n (k.val + 1) *ᵥ (genHouseholder k v *ᵥ v) = 0 := by
  rw [suffixProj_mulVec_eq_zero_iff]
  intro i hi
  exact genHouseholder_mulVec_of_gt (Fin.lt_def.mpr (by omega)) v

/-- For `r ≤ k.1`, `suffixProj n r` commutes with `genHouseholder k v`. -/
theorem commute_suffixProj_genHouseholder {n r : ℕ} {k : Fin n} (hrk : r ≤ k.val)
    (v : Fin n → 𝕜) :
    suffixProj (𝕜 := 𝕜) n r * genHouseholder k v =
      genHouseholder k v * suffixProj (𝕜 := 𝕜) n r := by
  rw [genHouseholder_def]
  exact commute_suffixProj_blockTailMatrix hrk _

/-- For `r ≤ k.1`, `suffixProj n r` commutes with `(genHouseholder k v)ᴴ`. -/
theorem commute_suffixProj_genHouseholder_conjTranspose {n r : ℕ} {k : Fin n} (hrk : r ≤ k.val)
    (v : Fin n → 𝕜) :
    suffixProj (𝕜 := 𝕜) n r * (genHouseholder k v)ᴴ =
      (genHouseholder k v)ᴴ * suffixProj (𝕜 := 𝕜) n r := by
  have h := congrArg Matrix.conjTranspose (commute_suffixProj_genHouseholder hrk v)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, suffixProj_conjTranspose] at h
  exact h.symm

omit [RCLike 𝕜] in
private lemma measurable_reindex {α β γ : Type*} [MeasurableSpace 𝕜] (e₁ : α ≃ γ)
    (e₂ : β ≃ γ) :
    Measurable (Matrix.reindex e₁ e₂ : Matrix α β 𝕜 → Matrix γ γ 𝕜) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  exact (measurable_pi_apply (e₂.symm j)).comp (measurable_pi_apply (e₁.symm i))

/-- Entrywise measurability of `genHouseholder k`. -/
theorem measurable_genHouseholder [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n : ℕ} (k : Fin n) :
    Measurable (genHouseholder (𝕜 := 𝕜) k) := by
  let e : Fin (n - k.val) ≃ Fin ((n - k.val - 1) + 1) := finCongr (by have := k.isLt; omega)
  have h1 : Measurable fun v : Fin n → 𝕜 ↦ vecTail k.val v ∘ e.symm :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e.symm i)).comp (measurable_vecTail k.val)
  have h2 : Measurable fun v : Fin n → 𝕜 ↦ householderUnit (vecTail k.val v ∘ e.symm) :=
    measurable_householderUnit.comp h1
  have h3 : Measurable fun v : Fin n → 𝕜 ↦
      Matrix.reindex e.symm e.symm (householderUnit (vecTail k.val v ∘ e.symm)) :=
    (measurable_reindex e.symm e.symm).comp h2
  exact (measurable_blockTailMatrix k.val).comp h3

/-- Measurability of `genHouseholderUnitary k`. -/
theorem measurable_genHouseholderUnitary [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n : ℕ} (k : Fin n) :
    Measurable (genHouseholderUnitary (𝕜 := 𝕜) k) :=
  Measurable.subtype_mk (measurable_genHouseholder k)

/-- Real Householder matrices `householderUnit v` are symmetric (`(householderUnit v)ᴴ = ...`). -/
theorem householderUnit_conjTranspose_eq_self_real {m : ℕ} (v : Fin (m + 1) → ℝ) :
    (householderUnit v)ᴴ = householderUnit v := by
  rw [householderUnit_def]
  split_ifs with hv
  · simp
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, star_trivial, eq_comm]
    ring

/-- Real Householder matrices `householderUnit v` are symmetric (`(householderUnit v)ᵀ = ...`). -/
@[simp]
theorem householderUnit_transpose_eq_self_real {m : ℕ} (v : Fin (m + 1) → ℝ) :
    (householderUnit v)ᵀ = householderUnit v := by
  simpa using householderUnit_conjTranspose_eq_self_real v

/-- Real generalized Householder matrices are symmetric (`(genHouseholder k v)ᴴ = ...`). -/
theorem genHouseholder_conjTranspose_eq_self_real {n : ℕ} (k : Fin n) (v : Fin n → ℝ) :
    (genHouseholder k v)ᴴ = genHouseholder k v := by
  rw [genHouseholder_def, blockTailMatrix_conjTranspose, reindex_conjTranspose,
    householderUnit_conjTranspose_eq_self_real]

/-- Real generalized Householder matrices are symmetric (`(genHouseholder k v)ᵀ = ...`). -/
@[simp]
theorem genHouseholder_transpose_eq_self_real {n : ℕ} (k : Fin n) (v : Fin n → ℝ) :
    (genHouseholder k v)ᵀ = genHouseholder k v := by
  simpa using genHouseholder_conjTranspose_eq_self_real k v

/-- Left multiplication by a unitary matrix preserves `vecL2Norm`. -/
theorem vecL2Norm_unitary_mulVec {n : ℕ} {U : Matrix (Fin n) (Fin n) 𝕜} (hU : Uᴴ * U = 1)
    (v : Fin n → 𝕜) : vecL2Norm (U *ᵥ v) = vecL2Norm v := by
  have hsq : vecL2Norm (U *ᵥ v) ^ 2 = vecL2Norm v ^ 2 := by
    have h1 : ((vecL2Norm (U *ᵥ v) ^ 2 : ℝ) : 𝕜) = star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) := by
      rw [vecL2Norm_sq, dotProduct]; push_cast
      exact Finset.sum_congr rfl fun i _ ↦ (RCLike.conj_mul ((U *ᵥ v) i)).symm
    have h2 : ((vecL2Norm v ^ 2 : ℝ) : 𝕜) = star v ⬝ᵥ v := by
      rw [vecL2Norm_sq, dotProduct]; push_cast
      exact Finset.sum_congr rfl fun i _ ↦ (RCLike.conj_mul (v i)).symm
    have hstar : star (U *ᵥ v) = star v ᵥ* Uᴴ := by
      ext j
      simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, mul_comm]
    have hdot : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
      rw [hstar, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]
    exact RCLike.ofReal_injective (h1.trans (hdot.trans h2.symm))
  nlinarith [vecL2Norm_nonneg (U *ᵥ v), vecL2Norm_nonneg v]

/-- For nonzero `v : Fin (m + 1) → 𝕜`, `(householderUnit v)ᴴ *ᵥ e₀ = ‖v‖₂⁻¹ • v`. -/
theorem conjTranspose_householderUnit_mulVec_single_zero {m : ℕ} {v : Fin (m + 1) → 𝕜}
    (hv : v ≠ 0) :
    (householderUnit v)ᴴ *ᵥ Pi.single (0 : Fin (m + 1)) (1 : 𝕜) =
      ((vecL2Norm v : ℝ)⁻¹ : 𝕜) • v := by
  have hnorm_ne : (vecL2Norm v : 𝕜) ≠ 0 := by
    exact_mod_cast (mt vecL2Norm_eq_zero.mp hv)
  have hmul : (householderUnit v)ᴴ *ᵥ (householderUnit v *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, conjTranspose_mul_householderUnit, Matrix.one_mulVec]
  rw [householderUnit_mulVec, Matrix.mulVec_smul] at hmul
  calc (householderUnit v)ᴴ *ᵥ Pi.single 0 (1 : 𝕜)
      = ((vecL2Norm v : 𝕜)⁻¹ * (vecL2Norm v : 𝕜)) •
          ((householderUnit v)ᴴ *ᵥ Pi.single 0 (1 : 𝕜)) := by
          rw [inv_mul_cancel₀ hnorm_ne, one_smul]
    _ = ((vecL2Norm v : 𝕜)⁻¹) •
          ((vecL2Norm v : 𝕜) • ((householderUnit v)ᴴ *ᵥ Pi.single 0 (1 : 𝕜))) :=
          (smul_smul _ _ _).symm
    _ = ((vecL2Norm v : 𝕜)⁻¹) • v := by rw [hmul]

/-- **Householder stabilizer decomposition**: for any `U ∈ U(m + 1)` and nonzero
`g : Fin (m + 1) → 𝕜`, `householderUnit (U *ᵥ g) * U * (householderUnit g)ᴴ` stabilizes `e₀` and
hence equals `cornerBlockSucc 1 R` for a unique `R ∈ U(m)`. Equivalently,
`U * (householderUnit g)ᴴ = (householderUnit (U *ᵥ g))ᴴ * cornerBlockSucc 1 R`. -/
theorem exists_cornerBlockSucc_eq_householderUnit_mul {m : ℕ}
    (U : Matrix.unitaryGroup (Fin (m + 1)) 𝕜) {g : Fin (m + 1) → 𝕜} (hg : g ≠ 0) :
    ∃ R : Matrix.unitaryGroup (Fin m) 𝕜,
      householderUnit (U.val *ᵥ g) * U.val * (householderUnit g)ᴴ =
        Matrix.cornerBlockSucc 1 R.val ∧
      U.val * (householderUnit g)ᴴ =
        (householderUnit (U.val *ᵥ g))ᴴ * Matrix.cornerBlockSucc 1 R.val := by
  let hU₁ : Matrix.unitaryGroup (Fin (m + 1)) 𝕜 :=
    ⟨householderUnit (U.val *ᵥ g), by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      exact householderUnit_mul_conjTranspose _⟩
  let hU₂ : Matrix.unitaryGroup (Fin (m + 1)) 𝕜 :=
    ⟨(householderUnit g)ᴴ, by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_conjTranspose]
      exact conjTranspose_mul_householderUnit _⟩
  let W : Matrix.unitaryGroup (Fin (m + 1)) 𝕜 := hU₁ * U * hU₂
  have hW_e0 : W.val *ᵥ Pi.single (0 : Fin (m + 1)) (1 : 𝕜) = Pi.single 0 1 := by
    change (householderUnit (U.val *ᵥ g) * U.val * (householderUnit g)ᴴ) *ᵥ Pi.single 0 1 = _
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      conjTranspose_householderUnit_mulVec_single_zero hg, Matrix.mulVec_smul,
      Matrix.mulVec_smul, householderUnit_mulVec, smul_smul]
    have hUU : U.valᴴ * U.val = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.1 U.property)
    rw [vecL2Norm_unitary_mulVec hUU]
    have hne : (vecL2Norm g : 𝕜) ≠ 0 := by exact_mod_cast (mt vecL2Norm_eq_zero.mp hg)
    rw [inv_mul_cancel₀ hne, one_smul]
  have hW_e0_entry :
      ∀ p : Fin (m + 1), W.val p 0 = (Pi.single 0 (1 : 𝕜) : Fin (m + 1) → 𝕜) p := by
    intro p
    have hp := congr_fun hW_e0 p
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (0 : Fin (m + 1))] at hp
    · simpa using hp
    · intro q _ hq
      simp [hq]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hcol0 : ∀ i : Fin m, W.val i.succ 0 = 0 := fun i ↦ by
    simpa [Fin.succ_ne_zero] using hW_e0_entry i.succ
  obtain ⟨⟨c, R⟩, hcR⟩ := Matrix.UnitaryGroup.mem_range_prodBlockSucc_iff.mpr hcol0
  have hc1 : (c : 𝕜) = 1 := by
    have h00 := congr_fun (congr_fun (congrArg Subtype.val hcR) 0) 0
    simp only [Matrix.UnitaryGroup.prodBlockSucc_apply_zero_zero] at h00
    have hW00' : W.val 0 0 = 1 := by simpa using hW_e0_entry 0
    exact h00.trans hW00'
  have hW_eq : W.val = Matrix.cornerBlockSucc (1 : 𝕜) R.val := by
    rw [← congrArg Subtype.val hcR]
    ext p q
    refine Fin.cases ?_ (fun i ↦ ?_) p <;> refine Fin.cases ?_ (fun j ↦ ?_) q <;>
      simp [hc1]
  refine ⟨R, hW_eq, ?_⟩
  calc U.val * (householderUnit g)ᴴ
      = 1 * (U.val * (householderUnit g)ᴴ) := (Matrix.one_mul _).symm
    _ = ((householderUnit (U.val *ᵥ g))ᴴ * householderUnit (U.val *ᵥ g)) *
          (U.val * (householderUnit g)ᴴ) := by rw [conjTranspose_mul_householderUnit]
    _ = (householderUnit (U.val *ᵥ g))ᴴ *
          (householderUnit (U.val *ᵥ g) * U.val * (householderUnit g)ᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = (householderUnit (U.val *ᵥ g))ᴴ * Matrix.cornerBlockSucc 1 R.val := by
          change (householderUnit (U.val *ᵥ g))ᴴ * W.val = _
          rw [hW_eq]

end GeneralizedHouseholder

end ProbabilityTheory
