module

public import PaperLib.NumericalAnalysis.LinearAlgebra.HankelSingularValues.Quadrature
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Vec
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative
public import TauCeti.LinearAlgebra.Matrix.Vec

import Mathlib.Order.Interval.Finset.Nat

/-!
# Vectorization, Structure Matrix, and Kronecker Action for Hankel Matrices

This module develops column-major linear vectorization, the binary Hankel structure matrix
`S ∈ {0, 1}^{n² × (2n - 1)}`, its positive definite diagonal Gram matrix `Sᵀ * S`,
Kronecker-vectorization identities for the Hankel action matrix `C(x) = (I_n ⊗ xᵀ) S`, and
nonnegative eigenpair incompatibility:

1. **Column-major linear vectorization** (`Matrix.vecFin`, `Matrix.unvecFin`,
   `Matrix.vecFinLinearEquiv`, `Matrix.inner_toLp_vecFin`, `Matrix.norm_toLp_vecFin`,
   `Matrix.norm_unvecFin`, `Matrix.vecFin_dotProduct_vecFin`,
   `Matrix.star_vecFin_dotProduct_vecFin`): linear equivalence between `Matrix (Fin m) (Fin n) R`
   and `Fin (n * m) → R` via `finProdFinEquiv`, preserving the Frobenius inner product, Frobenius
   norm, and trace pairings `(Aᵀ * B).trace` and `(Aᴴ * B).trace`.
2. **Anti-diagonal parametrization and Hankel subspace dimension** (`Matrix.hankelOfVec`,
   `Matrix.vecOfHankel`, `Matrix.hankelSubmodule`, `Matrix.hankelLinearEquiv`,
   `Matrix.finrank_hankelSubmodule`): canonical linear isomorphism between `Fin (2 * n - 1) → R`
   and the `R`-submodule of `n × n` Hankel matrices, proving
   `Module.finrank F (hankelSubmodule n F) = 2 * n - 1` for every field `F` and every `n : ℕ`
   (including `n = 0`).
3. **Binary Hankel structure matrix and Gram positive definiteness**
   (`Matrix.hankelStructureMatrix`, `Matrix.hankelStructureMatrix_mulVec`,
   `Matrix.isHankelMatrix_iff_exists_vecFin_eq`, `Matrix.entrywiseNonneg_add_unvecFin_iff`,
   `Matrix.antiDiagCount`, `Matrix.transpose_hankelStructureMatrix_mul_self`,
   `Matrix.posDef_transpose_hankelStructureMatrix_mul_self`,
   `Matrix.mulVec_injective_hankelStructureMatrix`, `Matrix.norm_sq_hankelStructureMatrix_mulVec`,
   `Matrix.frobenius_norm_sq_unvecFin_hankelStructureMatrix_mulVec`): parametrization
   `vecFin (hankelOfVec n c) = S *ᵥ c` and exact diagonal Gram factorization
   `Sᵀ * S = diagonal (fun k ↦ min (k + 1) (2 * n - 1 - k))`, which is strictly positive definite
   over `ℝ` for every `n : ℕ`.
4. **Kronecker-vectorization identities and Hankel action matrix**
   (`Matrix.kronecker_row_one_mulVec_vec`, `Matrix.kronecker_one_row_mulVec_vec`,
   `Matrix.IsSymm.kronecker_one_row_mulVec_vec`, `Matrix.hankelActionMatrix`,
   `Matrix.hankelActionMatrix_mulVec_eq_unvecFin_mulVec`,
   `Matrix.hankelActionMatrix_map_mulVec_eq`): action of `(xᵀ ⊗ I_m)` and `(I_n ⊗ xᵀ)` on
   vectorized matrices and the identity `C(x) *ᵥ z = unvecFin n n (S *ᵥ z) *ᵥ x`, including its
   complexified real-perturbation form.
5. **Nonnegative eigenpair incompatibility and low-dimensional witnesses**
   (`Matrix.not_mulVec_eq_smul_of_nonneg_of_neg`,
   `Matrix.exists_spectralRadius_mulVec_eq_smul_of_nonneg_hankel`,
   `Matrix.exists_hankelStructureMatrix_witness_fin2`,
   `Matrix.exists_not_mem_range_hankelStructureMatrix_fin2`,
   `Matrix.exists_hankelActionMatrix_witness_fin2`,
   `Matrix.exists_hankelActionMatrix_kernel_witness_fin3`,
   `Matrix.exists_not_mulVec_eq_smul_hankel_fin3`): incompatibility of negative eigenvalues with
   nonzero entrywise nonnegative eigenvectors for nonnegative matrices and explicit `Fin 2` and
   `Fin 3` witnesses.

## Main declarations

- `Matrix.vecFin`, `Matrix.unvecFin`, `Matrix.vecFinLinearEquiv`, `Matrix.inner_toLp_vecFin`,
  `Matrix.norm_toLp_vecFin`, `Matrix.norm_unvecFin`, `Matrix.vecFin_dotProduct_vecFin`,
  `Matrix.star_vecFin_dotProduct_vecFin`.
- `Matrix.hankelOfVec`, `Matrix.vecOfHankel`, `Matrix.hankelSubmodule`, `Matrix.hankelLinearEquiv`,
  `Matrix.finrank_hankelSubmodule`.
- `Matrix.hankelStructureMatrix`, `Matrix.hankelStructureMatrix_mulVec`,
  `Matrix.unvecFin_hankelStructureMatrix_mulVec`, `Matrix.isHankelMatrix_iff_exists_vecFin_eq`,
  `Matrix.entrywiseNonneg_add_unvecFin_iff`, `Matrix.antiDiagCount`,
  `Matrix.transpose_hankelStructureMatrix_mul_self`,
  `Matrix.posDef_transpose_hankelStructureMatrix_mul_self`,
  `Matrix.mulVec_injective_hankelStructureMatrix`, `Matrix.norm_sq_hankelStructureMatrix_mulVec`,
  `Matrix.frobenius_norm_sq_unvecFin_hankelStructureMatrix_mulVec`.
- `Matrix.kronecker_row_one_mulVec_vec`, `Matrix.kronecker_one_row_mulVec_vec`,
  `Matrix.IsSymm.kronecker_one_row_mulVec_vec`, `Matrix.vecFin_dotProduct_kronecker_mulVec_vecFin`,
  `Matrix.hankelActionMatrix`, `Matrix.hankelActionMatrix_mulVec_eq_unvecFin_mulVec`,
  `Matrix.hankelActionMatrix_map_mulVec_eq`.
- `Matrix.not_mulVec_eq_smul_of_nonneg_of_neg`,
  `Matrix.exists_spectralRadius_mulVec_eq_smul_of_nonneg_hankel`,
  `Matrix.exists_hankelStructureMatrix_witness_fin2`,
  `Matrix.exists_not_mem_range_hankelStructureMatrix_fin2`,
  `Matrix.exists_hankelActionMatrix_witness_fin2`,
  `Matrix.exists_hankelActionMatrix_kernel_witness_fin3`,
  `Matrix.exists_not_mulVec_eq_smul_hankel_fin3`.

## References

* Prince Kanhya, Udit Raj, *Construction of the Nearest Nonnegative Hankel Matrix for a
  Prescribed Eigenpair*, arXiv:2512.04812 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. Column-major linear vectorization `vecFin` and `unvecFin` -/

section Vectorization

variable {R : Type*}

/-- Column-major linear vectorization of an `m × n` matrix `A` into `Fin (n * m) → R`,
placing entry `(i, j)` at `finProdFinEquiv (j, i)`. -/
def vecFin {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) : Fin (n * m) → R :=
  A.vec ∘ finProdFinEquiv.symm

/-- Definitional formula for `Matrix.vecFin`. -/
theorem vecFin_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    vecFin A = A.vec ∘ finProdFinEquiv.symm := rfl

@[simp, grind =]
theorem vecFin_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (p : Fin (n * m)) :
    vecFin A p = A (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm p).1 := rfl

/-- Evaluates `Matrix.vecFin` at the linear index `finProdFinEquiv (j, i)`. -/
theorem vecFin_finProdFinEquiv {m n : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (j : Fin n) (i : Fin m) :
    vecFin A (finProdFinEquiv (j, i)) = A i j := by
  rw [vecFin_apply, finProdFinEquiv.symm_apply_apply]

/-- Column-major matricization of a vector `v : Fin (n * m) → R` into an `m × n` matrix,
placing `v (finProdFinEquiv (j, i))` at entry `(i, j)`. -/
def unvecFin (m n : ℕ) (v : Fin (n * m) → R) : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j ↦ v (finProdFinEquiv (j, i))

/-- Definitional formula for `Matrix.unvecFin`. -/
theorem unvecFin_def (m n : ℕ) (v : Fin (n * m) → R) :
    unvecFin m n v = Matrix.of fun i j ↦ v (finProdFinEquiv (j, i)) := rfl

@[simp, grind =]
theorem unvecFin_apply (m n : ℕ) (v : Fin (n * m) → R) (i : Fin m) (j : Fin n) :
    unvecFin m n v i j = v (finProdFinEquiv (j, i)) := rfl

@[simp]
theorem unvecFin_vecFin {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    unvecFin m n (vecFin A) = A := by
  ext i j
  rw [unvecFin_apply, vecFin_apply, finProdFinEquiv.symm_apply_apply]

@[simp]
theorem vecFin_unvecFin (m n : ℕ) (v : Fin (n * m) → R) :
    vecFin (unvecFin m n v) = v := by
  ext p
  rw [vecFin_apply, unvecFin_apply, finProdFinEquiv.apply_symm_apply]

@[simp]
theorem vecFin_zero [Zero R] (m n : ℕ) :
    vecFin (0 : Matrix (Fin m) (Fin n) R) = 0 := rfl

@[simp]
theorem vecFin_add [Add R] {m n : ℕ} (A B : Matrix (Fin m) (Fin n) R) :
    vecFin (A + B) = vecFin A + vecFin B := rfl

@[simp]
theorem vecFin_sub [Sub R] {m n : ℕ} (A B : Matrix (Fin m) (Fin n) R) :
    vecFin (A - B) = vecFin A - vecFin B := rfl

@[simp]
theorem vecFin_neg [Neg R] {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    vecFin (-A) = -vecFin A := rfl

@[simp]
theorem vecFin_smul {S : Type*} [SMul S R] {m n : ℕ} (c : S) (A : Matrix (Fin m) (Fin n) R) :
    vecFin (c • A) = c • vecFin A := rfl

@[simp]
theorem unvecFin_zero [Zero R] (m n : ℕ) :
    unvecFin m n (0 : Fin (n * m) → R) = 0 := rfl

@[simp]
theorem unvecFin_add [Add R] (m n : ℕ) (u v : Fin (n * m) → R) :
    unvecFin m n (u + v) = unvecFin m n u + unvecFin m n v := rfl

@[simp]
theorem unvecFin_sub [Sub R] (m n : ℕ) (u v : Fin (n * m) → R) :
    unvecFin m n (u - v) = unvecFin m n u - unvecFin m n v := rfl

@[simp]
theorem unvecFin_neg [Neg R] (m n : ℕ) (v : Fin (n * m) → R) :
    unvecFin m n (-v) = -unvecFin m n v := rfl

@[simp]
theorem unvecFin_smul {S : Type*} [SMul S R] (m n : ℕ) (c : S) (v : Fin (n * m) → R) :
    unvecFin m n (c • v) = c • unvecFin m n v := rfl

/-- `Matrix.vecFin` is injective. -/
theorem vecFin_inj {m n : ℕ} {A B : Matrix (Fin m) (Fin n) R} :
    vecFin A = vecFin B ↔ A = B :=
  ⟨fun h ↦ by simpa using congrArg (unvecFin m n) h, fun h ↦ h ▸ rfl⟩

/-- `Matrix.unvecFin` is injective. -/
theorem unvecFin_inj {m n : ℕ} {u v : Fin (n * m) → R} :
    unvecFin m n u = unvecFin m n v ↔ u = v :=
  ⟨fun h ↦ by simpa using congrArg vecFin h, fun h ↦ h ▸ rfl⟩

/-- Entrywise map commutes with `Matrix.vecFin`. -/
theorem vecFin_map {S : Type*} {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (f : R → S) :
    vecFin (A.map f) = f ∘ vecFin A := rfl

/-- Entrywise map commutes with `Matrix.unvecFin`. -/
theorem unvecFin_map {S : Type*} (m n : ℕ) (v : Fin (n * m) → R) (f : R → S) :
    (unvecFin m n v).map f = unvecFin m n (f ∘ v) := rfl

/-- Linear equivalence between `m × n` matrices over `R` and column-major vectors in
`Fin (n * m) → R`. -/
def vecFinLinearEquiv (R : Type*) (m n : ℕ) [Semiring R] :
    Matrix (Fin m) (Fin n) R ≃ₗ[R] (Fin (n * m) → R) where
  toFun := vecFin
  invFun := unvecFin m n
  left_inv := unvecFin_vecFin
  right_inv := vecFin_unvecFin m n
  map_add' := vecFin_add
  map_smul' := vecFin_smul

/-- Definitional formula for `Matrix.vecFinLinearEquiv`. -/
theorem vecFinLinearEquiv_def (R : Type*) (m n : ℕ) [Semiring R] :
    vecFinLinearEquiv R m n =
      { toFun := vecFin
        invFun := unvecFin m n
        left_inv := unvecFin_vecFin
        right_inv := vecFin_unvecFin m n
        map_add' := vecFin_add
        map_smul' := vecFin_smul } := rfl

@[simp, grind =]
theorem vecFinLinearEquiv_apply (R : Type*) (m n : ℕ) [Semiring R]
    (A : Matrix (Fin m) (Fin n) R) :
    vecFinLinearEquiv R m n A = vecFin A := rfl

@[simp, grind =]
theorem vecFinLinearEquiv_symm_apply (R : Type*) (m n : ℕ) [Semiring R]
    (v : Fin (n * m) → R) :
    (vecFinLinearEquiv R m n).symm v = unvecFin m n v := rfl

section FrobeniusBridges

open scoped Matrix.Norms.Frobenius

/-- Column-major vectorization preserves the Frobenius inner product against the `ℓ²` inner product
on `EuclideanSpace 𝕜 (Fin (n * m))`. -/
theorem inner_toLp_vecFin {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) 𝕜) :
    inner 𝕜 (WithLp.toLp 2 (vecFin A)) (WithLp.toLp 2 (vecFin B)) = inner 𝕜 A B := by
  rw [EuclideanSpace.inner_toLp_toLp, frobenius_inner_eq_sum_conj_mul]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, vecFin_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_comm]
  simp [mul_comm]

/-- Column-major vectorization `vecFin` is an isometry from the Frobenius norm on `m × n`
matrices to the Euclidean `ℓ²` norm on `Fin (n * m) → 𝕜`. -/
theorem norm_toLp_vecFin {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) :
    ‖WithLp.toLp 2 (vecFin A)‖ = ‖A‖ := by
  rw [EuclideanSpace.norm_eq, frobenius_norm_def, Real.sqrt_eq_rpow]
  simp only [vecFin_apply, Real.rpow_two]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_comm]
  simp

/-- Matricization `unvecFin` preserves the Euclidean `ℓ²` norm into the Frobenius norm. -/
theorem norm_unvecFin {𝕜 : Type*} [RCLike 𝕜] (m n : ℕ) (v : Fin (n * m) → 𝕜) :
    ‖unvecFin m n v‖ = ‖WithLp.toLp 2 v‖ := by
  rw [← norm_toLp_vecFin (unvecFin m n v), vecFin_unvecFin]

/-- The dot product of `vecFin A` and `vecFin B` equals `(Aᵀ * B).trace`. -/
theorem vecFin_dotProduct_vecFin [AddCommMonoid R] [Mul R] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) R) :
    vecFin A ⬝ᵥ vecFin B = (Aᵀ * B).trace := by
  rw [← Matrix.vec_dotProduct_vec A B, dotProduct, dotProduct]
  exact Equiv.sum_comp finProdFinEquiv.symm fun q ↦ A.vec q * B.vec q

/-- The Hermitian dot product `star (vecFin A) ⬝ᵥ vecFin B` equals `(Aᴴ * B).trace`. -/
theorem star_vecFin_dotProduct_vecFin [AddCommMonoid R] [Mul R] [Star R] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) R) :
    star (vecFin A) ⬝ᵥ vecFin B = (Aᴴ * B).trace := by
  rw [← Matrix.star_vec_dotProduct_vec A B, dotProduct, dotProduct]
  exact Equiv.sum_comp finProdFinEquiv.symm fun q ↦ star (A.vec q) * B.vec q

end FrobeniusBridges

end Vectorization

/-! ### 2. Anti-diagonal parametrization, Hankel submodule, and dimension `2n - 1` -/

section HankelParametrization

variable {R : Type*}

/-- Constructs the `n × n` Hankel matrix whose `(i, j)`-entry is `c (i + j)` for a
parameter vector `c : Fin (2 * n - 1) → R`. -/
def hankelOfVec (n : ℕ) (c : Fin (2 * n - 1) → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ c ⟨i.val + j.val, by omega⟩

/-- Definitional formula for `Matrix.hankelOfVec`. -/
theorem hankelOfVec_def (n : ℕ) (c : Fin (2 * n - 1) → R) :
    hankelOfVec n c = Matrix.of fun i j ↦ c ⟨i.val + j.val, by omega⟩ := rfl

@[simp, grind =]
theorem hankelOfVec_apply (n : ℕ) (c : Fin (2 * n - 1) → R) (i j : Fin n) :
    hankelOfVec n c i j = c ⟨i.val + j.val, by omega⟩ := rfl

/-- Extracts the `2 * n - 1` anti-diagonal parameters from an `n × n` matrix `H` along the
first column and last row. -/
def vecOfHankel {n : ℕ} (H : Matrix (Fin n) (Fin n) R) : Fin (2 * n - 1) → R :=
  fun k ↦
    if hk : k.val < n then H ⟨k.val, hk⟩ ⟨0, by omega⟩
    else H ⟨n - 1, by omega⟩ ⟨k.val - (n - 1), by omega⟩

/-- Definitional formula for `Matrix.vecOfHankel`. -/
theorem vecOfHankel_def {n : ℕ} (H : Matrix (Fin n) (Fin n) R) :
    vecOfHankel H = fun k ↦
      if hk : k.val < n then H ⟨k.val, hk⟩ ⟨0, by omega⟩
      else H ⟨n - 1, by omega⟩ ⟨k.val - (n - 1), by omega⟩ := rfl

@[simp, grind =]
theorem vecOfHankel_apply {n : ℕ} (H : Matrix (Fin n) (Fin n) R) (k : Fin (2 * n - 1)) :
    vecOfHankel H k =
      if hk : k.val < n then H ⟨k.val, hk⟩ ⟨0, by omega⟩
      else H ⟨n - 1, by omega⟩ ⟨k.val - (n - 1), by omega⟩ := rfl

@[simp]
theorem isHankelMatrix_hankelOfVec (n : ℕ) (c : Fin (2 * n - 1) → R) :
    (hankelOfVec n c).IsHankelMatrix := by
  rw [isHankelMatrix_iff]
  intro i₁ i₂ j₁ j₂ h
  simp only [hankelOfVec_apply]
  congr 1
  exact Fin.ext h

/-- Every `hankelOfVec` matrix is symmetric. -/
theorem isSymm_hankelOfVec (n : ℕ) (c : Fin (2 * n - 1) → R) :
    (hankelOfVec n c).IsSymm :=
  (isHankelMatrix_hankelOfVec n c).isSymm

@[simp]
theorem hankelOfVec_zero [Zero R] (n : ℕ) :
    hankelOfVec n (0 : Fin (2 * n - 1) → R) = 0 := rfl

@[simp]
theorem hankelOfVec_add [Add R] (n : ℕ) (c d : Fin (2 * n - 1) → R) :
    hankelOfVec n (c + d) = hankelOfVec n c + hankelOfVec n d := rfl

@[simp]
theorem hankelOfVec_sub [Sub R] (n : ℕ) (c d : Fin (2 * n - 1) → R) :
    hankelOfVec n (c - d) = hankelOfVec n c - hankelOfVec n d := rfl

@[simp]
theorem hankelOfVec_neg [Neg R] (n : ℕ) (c : Fin (2 * n - 1) → R) :
    hankelOfVec n (-c) = -hankelOfVec n c := rfl

@[simp]
theorem hankelOfVec_smul {S : Type*} [SMul S R] (n : ℕ) (a : S)
    (c : Fin (2 * n - 1) → R) :
    hankelOfVec n (a • c) = a • hankelOfVec n c := rfl

@[simp]
theorem vecOfHankel_hankelOfVec (n : ℕ) (c : Fin (2 * n - 1) → R) :
    vecOfHankel (hankelOfVec n c) = c := by
  ext k
  simp only [vecOfHankel_apply]
  split_ifs
  · simp [hankelOfVec_apply]
  · simp only [hankelOfVec_apply]
    congr 1
    exact Fin.ext (by dsimp; omega)

/-- Reconstructs any `n × n` Hankel matrix from its `2 * n - 1` anti-diagonal parameters. -/
theorem IsHankelMatrix.hankelOfVec_vecOfHankel {n : ℕ} {H : Matrix (Fin n) (Fin n) R}
    (hH : H.IsHankelMatrix) :
    hankelOfVec n (vecOfHankel H) = H := by
  ext i j
  simp only [hankelOfVec_apply, vecOfHankel_apply]
  split_ifs with hk
  · exact hH ⟨i.val + j.val, hk⟩ i ⟨0, by omega⟩ j (by simp)
  · exact hH ⟨n - 1, by omega⟩ i ⟨i.val + j.val - (n - 1), by omega⟩ j (by dsimp; omega)

/-- An `n × n` matrix is Hankel if and only if it equals `hankelOfVec n c` for some
parameter vector `c : Fin (2 * n - 1) → R`. -/
theorem isHankelMatrix_iff_exists_hankelOfVec {n : ℕ} (H : Matrix (Fin n) (Fin n) R) :
    H.IsHankelMatrix ↔ ∃ c : Fin (2 * n - 1) → R, H = hankelOfVec n c :=
  ⟨fun hH ↦ ⟨vecOfHankel H, hH.hankelOfVec_vecOfHankel.symm⟩,
   by rintro ⟨c, rfl⟩; exact isHankelMatrix_hankelOfVec n c⟩

/-- The `R`-submodule of `n × n` Hankel matrices over a semiring `R`. -/
def hankelSubmodule (n : ℕ) (R : Type*) [Semiring R] :
    Submodule R (Matrix (Fin n) (Fin n) R) where
  carrier := {H | H.IsHankelMatrix}
  zero_mem' := isHankelMatrix_zero
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ h := h.smul c

/-- Definitional formula for `Matrix.hankelSubmodule`. -/
theorem hankelSubmodule_def (n : ℕ) (R : Type*) [Semiring R] :
    (hankelSubmodule n R : Set (Matrix (Fin n) (Fin n) R)) = {H | H.IsHankelMatrix} := rfl

@[simp, grind =]
theorem mem_hankelSubmodule_iff {n : ℕ} {R : Type*} [Semiring R]
    (H : Matrix (Fin n) (Fin n) R) :
    H ∈ hankelSubmodule n R ↔ H.IsHankelMatrix := Iff.rfl

/-- Linear equivalence between parameter vectors `Fin (2 * n - 1) → R` and the `R`-submodule
of `n × n` Hankel matrices. -/
def hankelLinearEquiv (n : ℕ) (R : Type*) [Semiring R] :
    (Fin (2 * n - 1) → R) ≃ₗ[R] hankelSubmodule n R where
  toFun c := ⟨hankelOfVec n c, isHankelMatrix_hankelOfVec n c⟩
  invFun H := vecOfHankel H.val
  left_inv := vecOfHankel_hankelOfVec n
  right_inv H := Subtype.ext H.property.hankelOfVec_vecOfHankel
  map_add' c d := Subtype.ext (hankelOfVec_add n c d)
  map_smul' a c := Subtype.ext (hankelOfVec_smul n a c)

/-- Definitional formula for `Matrix.hankelLinearEquiv`. -/
theorem hankelLinearEquiv_def (n : ℕ) (R : Type*) [Semiring R] :
    hankelLinearEquiv n R =
      { toFun := fun c ↦ ⟨hankelOfVec n c, isHankelMatrix_hankelOfVec n c⟩
        invFun := fun H ↦ vecOfHankel H.val
        left_inv := vecOfHankel_hankelOfVec n
        right_inv := fun H ↦ Subtype.ext H.property.hankelOfVec_vecOfHankel
        map_add' := fun c d ↦ Subtype.ext (hankelOfVec_add n c d)
        map_smul' := fun a c ↦ Subtype.ext (hankelOfVec_smul n a c) } := rfl

@[simp, grind =]
theorem hankelLinearEquiv_apply (n : ℕ) (R : Type*) [Semiring R]
    (c : Fin (2 * n - 1) → R) :
    (hankelLinearEquiv n R c : Matrix (Fin n) (Fin n) R) = hankelOfVec n c := rfl

@[simp, grind =]
theorem hankelLinearEquiv_symm_apply (n : ℕ) (R : Type*) [Semiring R]
    (H : hankelSubmodule n R) :
    (hankelLinearEquiv n R).symm H = vecOfHankel H.val := rfl

/-- Over any field `F` and for every `n : ℕ` (including `n = 0`), the subspace of `n × n`
Hankel matrices has dimension `2 * n - 1`. -/
theorem finrank_hankelSubmodule (n : ℕ) (F : Type*) [Field F] :
    Module.finrank F (hankelSubmodule n F) = 2 * n - 1 := by
  rw [← (hankelLinearEquiv n F).finrank_eq]
  exact Module.finrank_fin_fun F

end HankelParametrization

/-! ### 3. The Hankel structure matrix and Gram positive definiteness -/

section StructureMatrix

/-- The `n² × (2n - 1)` binary Hankel structure matrix `S` over `R` whose `(p, k)`-entry is `1`
if the column-major index `p = finProdFinEquiv (j, i)` satisfies `i + j = k`, and `0`
otherwise. -/
def hankelStructureMatrix (n : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (Fin (n * n)) (Fin (2 * n - 1)) R :=
  Matrix.of fun p k ↦
    if (finProdFinEquiv.symm p).2.val + (finProdFinEquiv.symm p).1.val = k.val then 1 else 0

/-- Definitional formula for `Matrix.hankelStructureMatrix`. -/
theorem hankelStructureMatrix_def (n : ℕ) (R : Type*) [Zero R] [One R] :
    hankelStructureMatrix n R =
      Matrix.of fun p k ↦
        if (finProdFinEquiv.symm p).2.val + (finProdFinEquiv.symm p).1.val = k.val
        then 1 else 0 := rfl

/-- Entrywise formula for `Matrix.hankelStructureMatrix` at linear index `p`. -/
theorem hankelStructureMatrix_apply (n : ℕ) (R : Type*) [Zero R] [One R]
    (p : Fin (n * n)) (k : Fin (2 * n - 1)) :
    hankelStructureMatrix n R p k =
      if (finProdFinEquiv.symm p).2.val + (finProdFinEquiv.symm p).1.val = k.val
      then 1 else 0 := rfl

@[simp, grind =]
theorem hankelStructureMatrix_apply_finProdFinEquiv (n : ℕ) (R : Type*) [Zero R] [One R]
    (i j : Fin n) (k : Fin (2 * n - 1)) :
    hankelStructureMatrix n R (finProdFinEquiv (j, i)) k =
      if i.val + j.val = k.val then 1 else 0 := by
  rw [hankelStructureMatrix_apply, finProdFinEquiv.symm_apply_apply]

/-- Every entry of `Matrix.hankelStructureMatrix` is `0` or `1`. -/
theorem hankelStructureMatrix_eq_zero_or_one (n : ℕ) (R : Type*) [Zero R] [One R]
    (p : Fin (n * n)) (k : Fin (2 * n - 1)) :
    hankelStructureMatrix n R p k = 0 ∨ hankelStructureMatrix n R p k = 1 := by
  rw [hankelStructureMatrix_apply]
  split_ifs <;> simp

/-- Every entry of `Matrix.hankelStructureMatrix` is nonnegative. -/
theorem hankelStructureMatrix_nonneg (n : ℕ) (R : Type*) [Zero R] [One R] [Preorder R]
    [ZeroLEOneClass R] (p : Fin (n * n)) (k : Fin (2 * n - 1)) :
    0 ≤ hankelStructureMatrix n R p k := by
  rw [hankelStructureMatrix_apply]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

/-- Mapping a zero- and one-preserving function over `Matrix.hankelStructureMatrix` yields the
structure matrix over the target type. -/
theorem hankelStructureMatrix_map (n : ℕ) {R S : Type*} [Zero R] [One R] [Zero S] [One S]
    (f : R → S) (hf0 : f 0 = 0) (hf1 : f 1 = 1) :
    (hankelStructureMatrix n R).map f = hankelStructureMatrix n S := by
  ext p k
  rw [Matrix.map_apply, hankelStructureMatrix_apply, hankelStructureMatrix_apply]
  split_ifs <;> simp [hf0, hf1]

/-- Multiplying the Hankel structure matrix by `c` produces `vecFin (hankelOfVec n c)`. -/
theorem hankelStructureMatrix_mulVec {R : Type*} [Semiring R] (n : ℕ)
    (c : Fin (2 * n - 1) → R) :
    hankelStructureMatrix n R *ᵥ c = vecFin (hankelOfVec n c) := by
  ext p
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective p
  rw [vecFin_apply, finProdFinEquiv.symm_apply_apply, hankelOfVec_apply, mulVec, dotProduct]
  simp only [hankelStructureMatrix_apply_finProdFinEquiv, ite_mul, one_mul, zero_mul]
  have hsum :
      (∑ k : Fin (2 * n - 1), if i.val + j.val = k.val then c k else 0) =
        ∑ k : Fin (2 * n - 1), if (⟨i.val + j.val, by omega⟩ : Fin (2 * n - 1)) = k
        then c k else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Fin.ext_iff]
  rw [hsum, Finset.sum_ite_eq]
  simp

/-- Matricizing `hankelStructureMatrix n R *ᵥ c` recovers `hankelOfVec n c`. -/
theorem unvecFin_hankelStructureMatrix_mulVec {R : Type*} [Semiring R] (n : ℕ)
    (c : Fin (2 * n - 1) → R) :
    unvecFin n n (hankelStructureMatrix n R *ᵥ c) = hankelOfVec n c := by
  rw [hankelStructureMatrix_mulVec, unvecFin_vecFin]

@[simp]
theorem isHankelMatrix_unvecFin_hankelStructureMatrix_mulVec {R : Type*} [Semiring R] (n : ℕ)
    (c : Fin (2 * n - 1) → R) :
    (unvecFin n n (hankelStructureMatrix n R *ᵥ c)).IsHankelMatrix := by
  rw [unvecFin_hankelStructureMatrix_mulVec]
  exact isHankelMatrix_hankelOfVec n c

/-- An `n × n` matrix `H` is Hankel if and only if `vecFin H` lies in the column space of
`hankelStructureMatrix n R`. -/
theorem isHankelMatrix_iff_exists_vecFin_eq {R : Type*} [Semiring R] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) R) :
    H.IsHankelMatrix ↔
      ∃ c : Fin (2 * n - 1) → R, vecFin H = hankelStructureMatrix n R *ᵥ c := by
  rw [isHankelMatrix_iff_exists_hankelOfVec]
  refine exists_congr fun c ↦ ?_
  rw [hankelStructureMatrix_mulVec, vecFin_inj]

/-- Expresses `vecFin H` as `hankelStructureMatrix n R *ᵥ vecOfHankel H` for any Hankel matrix
`H`. -/
theorem IsHankelMatrix.vecFin_eq_hankelStructureMatrix_mulVec {R : Type*} [Semiring R] {n : ℕ}
    {H : Matrix (Fin n) (Fin n) R} (hH : H.IsHankelMatrix) :
    vecFin H = hankelStructureMatrix n R *ᵥ vecOfHankel H := by
  rw [hankelStructureMatrix_mulVec, hH.hankelOfVec_vecOfHankel]

/-- Entrywise nonnegativity of `H + unvecFin n n (hankelStructureMatrix n ℝ *ᵥ z)` is equivalent
to the linear inequality `-(vecFin H) ≤ hankelStructureMatrix n ℝ *ᵥ z`. -/
theorem entrywiseNonneg_add_unvecFin_iff {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (z : Fin (2 * n - 1) → ℝ) :
    (∀ i j, 0 ≤ (H + unvecFin n n (hankelStructureMatrix n ℝ *ᵥ z)) i j) ↔
      -(vecFin H) ≤ hankelStructureMatrix n ℝ *ᵥ z := by
  rw [Pi.le_def]
  refine ⟨fun h p ↦ ?_, fun h i j ↦ ?_⟩
  · obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective p
    simpa [neg_le_iff_add_nonneg'] using h i j
  · simpa [neg_le_iff_add_nonneg'] using h (finProdFinEquiv (j, i))

/-- Number of pairs `(i, j) ∈ Fin n × Fin n` on the `k`-th anti-diagonal `i + j = k`, equal to
`min (k + 1) (2 * n - 1 - k)`. -/
def antiDiagCount (n k : ℕ) : ℕ :=
  min (k + 1) (2 * n - 1 - k)

/-- Definitional formula for `Matrix.antiDiagCount`. -/
theorem antiDiagCount_def (n k : ℕ) :
    antiDiagCount n k = min (k + 1) (2 * n - 1 - k) := rfl

@[simp, grind =]
theorem antiDiagCount_eq (n k : ℕ) :
    antiDiagCount n k = min (k + 1) (2 * n - 1 - k) := rfl

/-- Every anti-diagonal index `k < 2 * n - 1` has strictly positive entry multiplicity. -/
theorem antiDiagCount_pos {n k : ℕ} (hk : k < 2 * n - 1) : 0 < antiDiagCount n k := by
  rw [antiDiagCount_def]
  omega

private lemma card_antiDiag_eq (n : ℕ) (k : Fin (2 * n - 1)) :
    (Finset.univ.filter fun q : Fin n × Fin n ↦ q.2.val + q.1.val = k.val).card =
      antiDiagCount n k.val := by
  have hk := k.isLt
  have hbij :
      (Finset.univ.filter fun q : Fin n × Fin n ↦ q.2.val + q.1.val = k.val).card =
        (Finset.Ico (k.val + 1 - n) (min n (k.val + 1))).card := by
    refine Finset.card_bij (fun q _ ↦ q.2.val) ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      simp only [Finset.mem_Ico]
      omega
    · intro q₁ hq₁ q₂ hq₂ hval
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
      ext <;> omega
    · intro i hi
      simp only [Finset.mem_Ico] at hi
      refine ⟨(⟨k.val - i, by omega⟩, ⟨i, by omega⟩), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  rw [hbij, Nat.card_Ico, antiDiagCount_def]
  omega

/-- The Gram matrix `Sᵀ * S` of the Hankel structure matrix is the diagonal matrix of
anti-diagonal multiplicities `antiDiagCount n k`. -/
theorem transpose_hankelStructureMatrix_mul_self {R : Type*} [Semiring R] (n : ℕ)
    [DecidableEq (Fin (2 * n - 1))] :
    (hankelStructureMatrix n R)ᵀ * hankelStructureMatrix n R =
      Matrix.diagonal fun k : Fin (2 * n - 1) ↦ (antiDiagCount n k.val : R) := by
  ext k₁ k₂
  rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv]
  simp only [Matrix.transpose_apply, Matrix.diagonal_apply]
  by_cases h : k₁ = k₂
  · subst h
    simp only [↓reduceIte]
    have hsum :
        (∑ q : Fin n × Fin n,
          hankelStructureMatrix n R (finProdFinEquiv q) k₁ *
            hankelStructureMatrix n R (finProdFinEquiv q) k₁) =
          ∑ q : Fin n × Fin n, if q.2.val + q.1.val = k₁.val then (1 : R) else 0 := by
      refine Finset.sum_congr rfl fun ⟨j, i⟩ _ ↦ ?_
      rw [hankelStructureMatrix_apply_finProdFinEquiv]
      split_ifs <;> simp
    rw [hsum, Finset.sum_boole, card_antiDiag_eq]
  · have hval : k₁.val ≠ k₂.val := Fin.val_injective.ne h
    simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun ⟨j, i⟩ _ ↦ ?_
    rw [hankelStructureMatrix_apply_finProdFinEquiv, hankelStructureMatrix_apply_finProdFinEquiv]
    split_ifs <;> simp_all

/-- The Gram matrix `Sᵀ * S` of the real Hankel structure matrix is strictly positive definite
for all `n : ℕ`. -/
theorem posDef_transpose_hankelStructureMatrix_mul_self (n : ℕ) :
    ((hankelStructureMatrix n ℝ)ᵀ * hankelStructureMatrix n ℝ).PosDef := by
  rw [transpose_hankelStructureMatrix_mul_self]
  exact PosDef.diagonal fun k ↦ Nat.cast_pos.mpr (antiDiagCount_pos k.isLt)

/-- Multiplication by the real Hankel structure matrix is injective. -/
theorem mulVec_injective_hankelStructureMatrix (n : ℕ) :
    Function.Injective (hankelStructureMatrix n ℝ).mulVec := by
  intro z₁ z₂ h
  apply (posDef_transpose_hankelStructureMatrix_mul_self n).mulVec_injective
  rw [← mulVec_mulVec, ← mulVec_mulVec, h]

/-- The squared Euclidean norm of `hankelStructureMatrix n ℝ *ᵥ z` equals the Gram quadratic
form `z ⬝ᵥ ((Sᵀ * S) *ᵥ z)`. -/
theorem norm_sq_hankelStructureMatrix_mulVec (n : ℕ) (z : Fin (2 * n - 1) → ℝ) :
    ‖WithLp.toLp 2 (hankelStructureMatrix n ℝ *ᵥ z)‖ ^ 2 =
      z ⬝ᵥ (((hankelStructureMatrix n ℝ)ᵀ * hankelStructureMatrix n ℝ) *ᵥ z) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hdot :
      (∑ p, (hankelStructureMatrix n ℝ *ᵥ z) p ^ 2) =
        (hankelStructureMatrix n ℝ *ᵥ z) ⬝ᵥ (hankelStructureMatrix n ℝ *ᵥ z) := by
    simp [dotProduct, sq]
  rw [hdot, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, dotProduct_comm]

section FrobeniusNormSq

open scoped Matrix.Norms.Frobenius

/-- The squared Frobenius norm of `unvecFin n n (hankelStructureMatrix n ℝ *ᵥ z)` equals
`‖WithLp.toLp 2 (hankelStructureMatrix n ℝ *ᵥ z)‖ ^ 2`. -/
theorem frobenius_norm_sq_unvecFin_hankelStructureMatrix_mulVec (n : ℕ)
    (z : Fin (2 * n - 1) → ℝ) :
    ‖unvecFin n n (hankelStructureMatrix n ℝ *ᵥ z)‖ ^ 2 =
      ‖WithLp.toLp 2 (hankelStructureMatrix n ℝ *ᵥ z)‖ ^ 2 := by
  rw [norm_unvecFin]

end FrobeniusNormSq

end StructureMatrix

/-! ### 4. Kronecker-vectorization identities and Hankel action matrix -/

section KroneckerAction

open scoped Kronecker

variable {R : Type*}

/-- Left Kronecker product with a row vector `(xᵀ ⊗ I_m) *ᵥ A.vec` computes `(A *ᵥ x) p.2`. -/
theorem kronecker_row_one_mulVec_vec [CommSemiring R] {m n : ℕ} [DecidableEq (Fin m)]
    (A : Matrix (Fin m) (Fin n) R) (x : Fin n → R) (p : Fin 1 × Fin m) :
    ((Matrix.of (fun (_ : Fin 1) j ↦ x j) ⊗ₖ (1 : Matrix (Fin m) (Fin m) R)) *ᵥ A.vec) p =
      (A *ᵥ x) p.2 := by
  rw [Matrix.kronecker_mulVec_vec, Matrix.one_mul]
  simp [Matrix.vec, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Right Kronecker product with a row vector `(I_n ⊗ xᵀ) *ᵥ A.vec` computes `(Aᵀ *ᵥ x) p.1`. -/
theorem kronecker_one_row_mulVec_vec [CommSemiring R] {m n : ℕ} [DecidableEq (Fin n)]
    (A : Matrix (Fin m) (Fin n) R) (x : Fin m → R) (p : Fin n × Fin 1) :
    (((1 : Matrix (Fin n) (Fin n) R) ⊗ₖ Matrix.of (fun (_ : Fin 1) i ↦ x i)) *ᵥ A.vec) p =
      (Aᵀ *ᵥ x) p.1 := by
  rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_one, Matrix.mul_one]
  simp [Matrix.vec, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- For a symmetric `n × n` matrix `A`, `(I_n ⊗ xᵀ) *ᵥ A.vec` computes `(A *ᵥ x) p.1`. -/
theorem IsSymm.kronecker_one_row_mulVec_vec [CommSemiring R] {n : ℕ} [DecidableEq (Fin n)]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsSymm) (x : Fin n → R) (p : Fin n × Fin 1) :
    (((1 : Matrix (Fin n) (Fin n) R) ⊗ₖ Matrix.of (fun (_ : Fin 1) i ↦ x i)) *ᵥ A.vec) p =
      (A *ᵥ x) p.1 := by
  rw [Matrix.kronecker_one_row_mulVec_vec, hA.eq]

/-- The quadratic form of a reindexed Kronecker product `V ⊗ₖ U` on column-major vectorized
matrices `vecFin A` and `vecFin B` equals `(Aᵀ * U * B * Vᵀ).trace`. -/
theorem vecFin_dotProduct_kronecker_mulVec_vecFin [NonUnitalCommSemiring R] {l m n p : ℕ}
    (A : Matrix (Fin l) (Fin p) R) (U : Matrix (Fin l) (Fin m) R)
    (B : Matrix (Fin m) (Fin n) R) (V : Matrix (Fin p) (Fin n) R) :
    vecFin A ⬝ᵥ ((V ⊗ₖ U).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) *ᵥ vecFin B =
      (Aᵀ * U * B * Vᵀ).trace := by
  rw [← Matrix.vec_dotProduct_kronecker_mulVec_vec A U B V, dotProduct, dotProduct,
    ← Equiv.sum_comp finProdFinEquiv]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [vecFin_apply, mulVec, dotProduct, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    finProdFinEquiv.symm_apply_apply]
  congr 1
  rw [← Equiv.sum_comp finProdFinEquiv]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [finProdFinEquiv.symm_apply_apply]
  rfl

/-- The `n × (2n - 1)` Hankel action matrix `C(x) = (I_n ⊗ xᵀ) S` associated with a vector
`x : Fin n → R`, satisfying `C(x) *ᵥ z = hankelOfVec n z *ᵥ x`. -/
def hankelActionMatrix [CommSemiring R] {n : ℕ} (x : Fin n → R) :
    Matrix (Fin n) (Fin (2 * n - 1)) R :=
  ((1 : Matrix (Fin n) (Fin n) R) ⊗ₖ Matrix.of (fun (_ : Fin 1) j ↦ x j)).submatrix
    (fun i ↦ (i, 0)) finProdFinEquiv.symm * hankelStructureMatrix n R

/-- Definitional formula for `Matrix.hankelActionMatrix`. -/
theorem hankelActionMatrix_def [CommSemiring R] {n : ℕ} (x : Fin n → R) :
    hankelActionMatrix x =
      ((1 : Matrix (Fin n) (Fin n) R) ⊗ₖ Matrix.of (fun (_ : Fin 1) j ↦ x j)).submatrix
        (fun i ↦ (i, 0)) finProdFinEquiv.symm * hankelStructureMatrix n R := rfl

@[simp, grind =]
theorem hankelActionMatrix_apply [CommSemiring R] {n : ℕ} (x : Fin n → R)
    (i : Fin n) (k : Fin (2 * n - 1)) :
    hankelActionMatrix x i k = ∑ j : Fin n, if i.val + j.val = k.val then x j else 0 := by
  rw [hankelActionMatrix_def, Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv,
    Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.of_apply,
    finProdFinEquiv.symm_apply_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hankelStructureMatrix_apply_finProdFinEquiv, add_comm j.val i.val]
  split_ifs <;> simp

/-- Action of `hankelActionMatrix x` on `z : Fin (2 * n - 1) → R` equals multiplication of
the matricized Hankel matrix `unvecFin n n (hankelStructureMatrix n R *ᵥ z)` on `x`. -/
theorem hankelActionMatrix_mulVec_eq_unvecFin_mulVec [CommSemiring R] {n : ℕ}
    (x : Fin n → R) (z : Fin (2 * n - 1) → R) :
    hankelActionMatrix x *ᵥ z = unvecFin n n (hankelStructureMatrix n R *ᵥ z) *ᵥ x := by
  rw [unvecFin_hankelStructureMatrix_mulVec]
  ext i
  have hkr := (isSymm_hankelOfVec n z).kronecker_one_row_mulVec_vec x (i, 0)
  rw [← hkr]
  have hlhs :
      (∑ k : Fin (2 * n - 1), (∑ j : Fin n, if i.val + j.val = k.val then x j else 0) * z k) =
        ∑ j : Fin n, x j * z ⟨i.val + j.val, by omega⟩ := by
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsum :
        (∑ k : Fin (2 * n - 1), if i.val + j.val = k.val then x j * z k else 0) =
          ∑ k : Fin (2 * n - 1),
            if (⟨i.val + j.val, by omega⟩ : Fin (2 * n - 1)) = k then x j * z k else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Fin.ext_iff]
    rw [hsum, Finset.sum_ite_eq]
    simp
  have hrhs :
      (∑ q : Fin n × Fin n,
        ((1 : Matrix (Fin n) (Fin n) R) i q.1 * x q.2) * (hankelOfVec n z).vec q) =
        ∑ j : Fin n, x j * z ⟨i.val + j.val, by omega⟩ := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Matrix.vec, hankelOfVec_apply]
    refine (Finset.sum_eq_single i (fun q _ hq ↦ ite_eq_right hq.symm) (by simp)).trans ?_
    simp [add_comm]
  simp only [mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.of_apply,
    hankelActionMatrix_apply]
  exact hlhs.trans hrhs.symm

/-- Action of `hankelActionMatrix x` on `z : Fin (2 * n - 1) → R` equals `hankelOfVec n z *ᵥ x`. -/
theorem hankelActionMatrix_mulVec_eq_hankelOfVec_mulVec [CommSemiring R] {n : ℕ}
    (x : Fin n → R) (z : Fin (2 * n - 1) → R) :
    hankelActionMatrix x *ᵥ z = hankelOfVec n z *ᵥ x := by
  rw [hankelActionMatrix_mulVec_eq_unvecFin_mulVec, unvecFin_hankelStructureMatrix_mulVec]

/-- Applying a ring homomorphism entrywise to `hankelActionMatrix x` yields
`hankelActionMatrix (f ∘ x)`. -/
theorem hankelActionMatrix_map {S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    {n : ℕ} (x : Fin n → R) :
    (hankelActionMatrix x).map f = hankelActionMatrix (f ∘ x) := by
  ext i k
  simp [hankelActionMatrix_apply, map_sum, apply_ite]

/-- Complex Hankel action of a real parameter vector `z : Fin (2 * n - 1) → ℝ` on
`x : Fin n → ℂ` agrees with multiplication by the complexified Hankel matrix
`(unvecFin n n (hankelStructureMatrix n ℝ *ᵥ z)).map Complex.ofReal`. -/
theorem hankelActionMatrix_map_mulVec_eq {n : ℕ} (x : Fin n → ℂ) (z : Fin (2 * n - 1) → ℝ) :
    hankelActionMatrix x *ᵥ (Complex.ofReal ∘ z) =
      (unvecFin n n (hankelStructureMatrix n ℝ *ᵥ z)).map Complex.ofReal *ᵥ x := by
  rw [hankelActionMatrix_mulVec_eq_unvecFin_mulVec, unvecFin_map]
  congr 2
  rw [← hankelStructureMatrix_map n Complex.ofReal Complex.ofReal_zero Complex.ofReal_one]
  ext p
  simp [mulVec, dotProduct]

end KroneckerAction

/-! ### 5. Nonnegative matrix eigenpair incompatibility and low-dimensional witnesses -/

section NonnegativeEigenpairAndWitnesses

/-- An entrywise nonnegative real matrix cannot have a nonzero entrywise nonnegative eigenvector
associated with a strictly negative eigenvalue. -/
theorem not_mulVec_eq_smul_of_nonneg_of_neg {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {x : n → ℝ} (hx : ∀ i, 0 ≤ x i) (hx0 : x ≠ 0)
    {lam : ℝ} (hlam : lam < 0) :
    A *ᵥ x ≠ lam • x := by
  intro h
  obtain ⟨i, hxi⟩ := Function.ne_iff.mp hx0
  have hxi_pos : 0 < x i := lt_of_le_of_ne (hx i) (Ne.symm hxi)
  have hneg : (lam • x) i < 0 := mul_neg_of_neg_of_pos hlam hxi_pos
  have hnonneg : 0 ≤ (A *ᵥ x) i := by
    rw [mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hx j)
  have heq : (A *ᵥ x) i = (lam • x) i := congrArg (fun v ↦ v i) h
  linarith

/-- Every `n × n` (`1 ≤ n`) entrywise nonnegative real Hankel matrix admits a nonnegative
eigenvalue equal to its spectral radius with a nonzero entrywise nonnegative eigenvector. -/
theorem exists_spectralRadius_mulVec_eq_smul_of_nonneg_hankel {n : ℕ} (hn : 1 ≤ n)
    {c : Fin (2 * n - 1) → ℝ} (hc : ∀ k, 0 ≤ c k) :
    ∃ r : ℝ, 0 ≤ r ∧
      spectralRadius ℂ ((hankelOfVec n c).map Complex.ofReal) = ENNReal.ofReal r ∧
      ∃ v : Fin n → ℝ, 0 ≤ v ∧ v ≠ 0 ∧ hankelOfVec n c *ᵥ v = r • v := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine exists_mulVec_eq_smul_of_nonneg fun i j ↦ ?_
  rw [hankelOfVec_apply]
  exact hc _

/-- Concrete `Fin 2` positive witness for `Matrix.hankelStructureMatrix`: the parameter vector
`![1, 2, 3]` maps to a nonzero vector whose matricization is Hankel. -/
theorem exists_hankelStructureMatrix_witness_fin2 :
    ∃ c : Fin (2 * 2 - 1) → ℝ,
      hankelStructureMatrix 2 ℝ *ᵥ c ≠ 0 ∧
        (unvecFin 2 2 (hankelStructureMatrix 2 ℝ *ᵥ c)).IsHankelMatrix := by
  let c : Fin (2 * 2 - 1) → ℝ := ![1, 2, 3]
  refine ⟨c, ?_, isHankelMatrix_unvecFin_hankelStructureMatrix_mulVec 2 c⟩
  intro h
  have h0 : (hankelStructureMatrix 2 ℝ *ᵥ c) (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))) = 0 := by
    rw [h]
    rfl
  rw [mulVec, dotProduct, Fin.sum_univ_three] at h0
  simp only [Fin.isValue, hankelStructureMatrix_apply_finProdFinEquiv, Fin.coe_ofNat_eq_mod,
    Nat.zero_mod, add_zero, ↓reduceIte, c, Matrix.cons_val_zero, one_mul, Nat.one_mod,
    zero_ne_one] at h0
  norm_num at h0

/-- Concrete `Fin 2` negative witness separating the range of `Matrix.hankelStructureMatrix`
from `Fin (2 * 2) → ℝ`: the vectorization of `!![0, 1; 0, 0]` is not in the range. -/
theorem exists_not_mem_range_hankelStructureMatrix_fin2 :
    ∃ v : Fin (2 * 2) → ℝ, v ∉ Set.range (hankelStructureMatrix 2 ℝ).mulVec := by
  let v : Fin (2 * 2) → ℝ := ![0, 0, 1, 0]
  refine ⟨v, ?_⟩
  rintro ⟨c, hc⟩
  have hH : (unvecFin 2 2 v).IsHankelMatrix := by
    rw [← hc]
    exact isHankelMatrix_unvecFin_hankelStructureMatrix_mulVec 2 c
  have heq := hH 0 1 1 0 (by decide)
  have hp1 : (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)) : Fin (2 * 2)) = 2 :=
    Fin.ext (by decide)
  have hp2 : (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) : Fin (2 * 2)) = 1 :=
    Fin.ext (by decide)
  rw [unvecFin_apply, unvecFin_apply, hp1, hp2] at heq
  norm_num [v] at heq

/-- Concrete `Fin 2` witness for `Matrix.hankelActionMatrix`: nontrivial action on `x = ![1, 2]`
and `z = ![1, 0, -1]` matching `unvecFin 2 2 (hankelStructureMatrix 2 ℝ *ᵥ z) *ᵥ x`. -/
theorem exists_hankelActionMatrix_witness_fin2 :
    ∃ (x : Fin 2 → ℝ) (z : Fin (2 * 2 - 1) → ℝ),
      hankelActionMatrix x *ᵥ z ≠ 0 ∧
        hankelActionMatrix x *ᵥ z = unvecFin 2 2 (hankelStructureMatrix 2 ℝ *ᵥ z) *ᵥ x := by
  let x : Fin 2 → ℝ := ![1, 2]
  let z : Fin (2 * 2 - 1) → ℝ := ![1, 0, -1]
  refine ⟨x, z, ?_, hankelActionMatrix_mulVec_eq_unvecFin_mulVec x z⟩
  intro h
  have h0 : (hankelActionMatrix x *ᵥ z) 0 = 0 := by
    rw [h]
    rfl
  rw [mulVec, dotProduct] at h0
  simp only [hankelActionMatrix_apply, Fin.sum_univ_two, x] at h0
  rw [Fin.sum_univ_three] at h0
  norm_num [z] at h0

/-- Concrete `Fin 3` witness showing `Matrix.hankelActionMatrix x` can have a nontrivial
kernel for nonzero `x = ![1, 0, 1]` and `z = ![0, 1, 0, -1, 0]`. -/
theorem exists_hankelActionMatrix_kernel_witness_fin3 :
    ∃ (x : Fin 3 → ℝ) (z : Fin (2 * 3 - 1) → ℝ),
      x ≠ 0 ∧ z ≠ 0 ∧ hankelActionMatrix x *ᵥ z = 0 := by
  let x : Fin 3 → ℝ := ![1, 0, 1]
  let z : Fin (2 * 3 - 1) → ℝ := ![0, 1, 0, -1, 0]
  refine ⟨x, z, ?_, ?_, ?_⟩
  · intro h
    have h0 : x 0 = 0 := by rw [h]; rfl
    norm_num [x] at h0
  · intro h
    have h1 : z 1 = 0 := by rw [h]; rfl
    norm_num [z] at h1
  · ext i
    rw [Pi.zero_apply, mulVec, dotProduct]
    simp only [hankelActionMatrix_apply, Fin.sum_univ_three, x]
    rw [Fin.sum_univ_five]
    fin_cases i <;> norm_num [z]

/-- Concrete `Fin 3` witness applying `not_mulVec_eq_smul_of_nonneg_of_neg` to an entrywise
nonnegative `3 × 3` Hankel matrix. -/
theorem exists_not_mulVec_eq_smul_hankel_fin3 :
    ∃ (c : Fin (2 * 3 - 1) → ℝ) (x : Fin 3 → ℝ) (lam : ℝ),
      (∀ k, 0 ≤ c k) ∧ (∀ i, 0 ≤ x i) ∧ x ≠ 0 ∧ lam < 0 ∧
        hankelOfVec 3 c *ᵥ x ≠ lam • x := by
  let c : Fin (2 * 3 - 1) → ℝ := ![1, 2, 3, 4, 5]
  let x : Fin 3 → ℝ := ![1, 0, 1]
  have hc : ∀ k, 0 ≤ c k := by
    intro k
    fin_cases k <;> norm_num [c]
  have hx : ∀ i, 0 ≤ x i := by
    intro i
    fin_cases i <;> norm_num [x]
  have hx0 : x ≠ 0 := by
    intro h
    have h0 : x 0 = 0 := by rw [h]; rfl
    norm_num [x] at h0
  have hlam : (-1 : ℝ) < 0 := by norm_num
  refine ⟨c, x, (-1 : ℝ), hc, hx, hx0, hlam, ?_⟩
  exact not_mulVec_eq_smul_of_nonneg_of_neg
    (fun i j ↦ hc ⟨i.val + j.val, by omega⟩) hx hx0 hlam

end NonnegativeEigenpairAndWitnesses

end Matrix
