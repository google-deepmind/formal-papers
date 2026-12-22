module

public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import PaperLib.LinearAlgebra.TensorProduct.TuckerOperator

/-!
# Face-Splitting Products, Iterated Khatri–Rao Duality, and Little-Endian Vectorization

This module develops the row-wise Khatri–Rao (face-splitting) matrix product `Matrix.faceSplit`,
its iterated (`Matrix.piFaceSplit`) and little-endian recursive (`Matrix.faceSplitFin`,
`Matrix.kroneckerFin`) variants, transpose/conjugate-transpose duality with `Matrix.khatriRao` and
`Matrix.piKhatriRao`, mixed-product identities with Kronecker products (`⊗ₖ`, `Matrix.modeKronOp`,
and `Matrix.kroneckerFin`), vectorization-Kronecker identities (`Matrix.vec_mul_mul`,
`Matrix.vecLinearEquiv_mul_mul`), and little-endian column-major reshape/flatten operations
(`Matrix.reshapeVec`, `Matrix.flattenMat`) inside `namespace Matrix`.

## Main declarations

* `Matrix.faceSplit`, `Matrix.faceSplit_def`, `Matrix.faceSplit_apply`,
  `Matrix.faceSplit_zero_left`, `Matrix.faceSplit_zero_right`, `Matrix.faceSplit_add_left`,
  `Matrix.faceSplit_add_right`, `Matrix.faceSplit_smul_left`, `Matrix.faceSplit_smul_right`,
  `Matrix.submatrix_swap_faceSplit`, `Matrix.submatrix_swap_khatriRao`,
  `Matrix.transpose_faceSplit`, `Matrix.transpose_khatriRao`, `Matrix.conjTranspose_faceSplit`,
  `Matrix.conjTranspose_khatriRao`, `Matrix.faceSplit_mul_kronecker`,
  `Matrix.faceSplit_mul_transpose_faceSplit`, `Matrix.faceSplit_mul_conjTranspose_faceSplit`:
  binary face-splitting product, bilinearity, Khatri–Rao transpose duality, and Kronecker/Gram
  mixed-product laws.
* `Matrix.piFaceSplit`, `Matrix.piFaceSplit_def`, `Matrix.piFaceSplit_apply`,
  `Matrix.transpose_piFaceSplit`, `Matrix.transpose_piKhatriRao`,
  `Matrix.conjTranspose_piFaceSplit`, `Matrix.conjTranspose_piKhatriRao`,
  `Matrix.piFaceSplit_mul_modeKronOp`, `Matrix.modeKronOp_mul_piKhatriRao`:
  iterated face-splitting product over arbitrary finite index types `[Fintype ι]`, duality with
  `Matrix.piKhatriRao`, and mixed-product laws with `Matrix.modeKronOp`.
* `Matrix.faceSplitFin`, `Matrix.kroneckerFin`, `Matrix.faceSplitFin_zero`,
  `Matrix.faceSplitFin_succ`, `Matrix.kroneckerFin_zero`, `Matrix.kroneckerFin_succ`,
  `Matrix.faceSplitFin_eq_piFaceSplit`, `Matrix.kroneckerFin_eq_modeKronOp`,
  `Matrix.faceSplitFin_mul_kroneckerFin`, `Matrix.kroneckerFin_mul`,
  `Matrix.transpose_kroneckerFin`, `Matrix.conjTranspose_kroneckerFin`, `Matrix.kroneckerFin_one`:
  little-endian `Fin d` recursive face-splitting and Kronecker products with mode `Fin.last d`
  as the outer/left factor matching `finProdFinEquiv` and `Matrix.colMajorEquiv`.
* `Matrix.vec_mul_mul`, `Matrix.vec_mul_right`, `Matrix.vecLinearEquiv_mul_mul`,
  `Matrix.vecLinearEquiv_mul_left`, `Matrix.vecLinearEquiv_mul_right`, `Matrix.reshapeVec`,
  `Matrix.flattenMat`, `Matrix.reshapeVec_flattenMat`, `Matrix.flattenMat_reshapeVec`,
  `Matrix.flattenMat_mul_mul`, `Matrix.flattenMat_mul_left`, `Matrix.flattenMat_mul_right`:
  two-sided vectorization and little-endian reshape/flatten Kronecker identities.
* `Matrix.exists_faceSplit_submatrix_swap_ne_fin_two`, `Matrix.exists_faceSplit_ne_swap_fin_two`:
  nontrivial `Fin 2` non-commutativity and asymmetry sharpness witnesses.

## References

* Abraham Khan, Chao Chen, Vishwas Rao, Arvind K. Saibaba, *Parametric Hierarchical Matrix
  Approximations to Kernel Matrices*, arXiv:2511.03109 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open scoped Kronecker

/-! ### 1. Binary face-splitting product and Khatri–Rao duality -/

section BinaryFaceSplit

/-- The **face-splitting (row-wise Khatri–Rao) product** `A.faceSplit B : Matrix m (n × p) R` of
two matrices `A : Matrix m n R` and `B : Matrix m p R` sharing the row index type `m`, defined
entrywise by `(A.faceSplit B) i (j, k) = A i j * B i k`. -/
@[expose] def faceSplit {m n p R : Type*} [Mul R] (A : Matrix m n R) (B : Matrix m p R) :
    Matrix m (n × p) R :=
  Matrix.of fun i jk ↦ A i jk.1 * B i jk.2

/-- Definitional expansion of `Matrix.faceSplit`. -/
theorem faceSplit_def {m n p R : Type*} [Mul R] (A : Matrix m n R) (B : Matrix m p R) :
    A.faceSplit B = Matrix.of fun i jk ↦ A i jk.1 * B i jk.2 := rfl

/-- Entrywise evaluation of `Matrix.faceSplit`. -/
@[simp, grind =] theorem faceSplit_apply {m n p R : Type*} [Mul R]
    (A : Matrix m n R) (B : Matrix m p R) (i : m) (jk : n × p) :
    A.faceSplit B i jk = A i jk.1 * B i jk.2 := rfl

/-- Zero on the left annihilates `Matrix.faceSplit`. -/
@[simp, grind =] theorem faceSplit_zero_left {m n p R : Type*} [MulZeroClass R]
    (B : Matrix m p R) : (0 : Matrix m n R).faceSplit B = 0 := by
  ext i jk; simp

/-- Zero on the right annihilates `Matrix.faceSplit`. -/
@[simp, grind =] theorem faceSplit_zero_right {m n p R : Type*} [MulZeroClass R]
    (A : Matrix m n R) : A.faceSplit (0 : Matrix m p R) = 0 := by
  ext i jk; simp

/-- Left additivity of `Matrix.faceSplit`. -/
theorem faceSplit_add_left {m n p R : Type*} [Distrib R]
    (A₁ A₂ : Matrix m n R) (B : Matrix m p R) :
    (A₁ + A₂).faceSplit B = A₁.faceSplit B + A₂.faceSplit B := by
  ext i jk; simp [add_mul]

/-- Right additivity of `Matrix.faceSplit`. -/
theorem faceSplit_add_right {m n p R : Type*} [Distrib R]
    (A : Matrix m n R) (B₁ B₂ : Matrix m p R) :
    A.faceSplit (B₁ + B₂) = A.faceSplit B₁ + A.faceSplit B₂ := by
  ext i jk; simp [mul_add]

/-- Left scalar homogeneity of `Matrix.faceSplit`. -/
theorem faceSplit_smul_left {m n p R S : Type*} [Mul R] [SMul S R] [IsScalarTower S R R]
    (s : S) (A : Matrix m n R) (B : Matrix m p R) :
    (s • A).faceSplit B = s • (A.faceSplit B) := by
  ext i jk; simp [smul_mul_assoc]

/-- Right scalar homogeneity of `Matrix.faceSplit`. -/
theorem faceSplit_smul_right {m n p R S : Type*} [Mul R] [SMul S R] [SMulCommClass S R R]
    (s : S) (A : Matrix m n R) (B : Matrix m p R) :
    A.faceSplit (s • B) = s • (A.faceSplit B) := by
  ext i jk; simp [mul_smul_comm]

/-- Over a commutative magma, swapping column product factors in `A.faceSplit B` via `Prod.swap`
yields `B.faceSplit A`. -/
@[simp, grind =] theorem submatrix_swap_faceSplit {m n p R : Type*} [CommMagma R]
    (A : Matrix m n R) (B : Matrix m p R) :
    (A.faceSplit B).submatrix id Prod.swap = B.faceSplit A := by
  ext i ⟨k, j⟩; simp [mul_comm]

/-- Over a commutative magma, swapping row product factors in `A.khatriRao B` via `Prod.swap`
yields `B.khatriRao A`. -/
@[simp, grind =] theorem submatrix_swap_khatriRao {m n k R : Type*} [CommMagma R]
    (A : Matrix m k R) (B : Matrix n k R) :
    (A.khatriRao B).submatrix Prod.swap id = B.khatriRao A := by
  ext ⟨j, i⟩ c; simp [mul_comm]

/-- Transpose duality: `(A.faceSplit B)ᵀ = Aᵀ.khatriRao Bᵀ`. -/
@[simp, grind =] theorem transpose_faceSplit {m n p R : Type*} [Mul R]
    (A : Matrix m n R) (B : Matrix m p R) :
    (A.faceSplit B)ᵀ = Aᵀ.khatriRao Bᵀ := by
  ext ⟨j, k⟩ i; simp

/-- Transpose duality: `(A.khatriRao B)ᵀ = Aᵀ.faceSplit Bᵀ`. -/
@[simp, grind =] theorem transpose_khatriRao {m n k R : Type*} [Mul R]
    (A : Matrix m k R) (B : Matrix n k R) :
    (A.khatriRao B)ᵀ = Aᵀ.faceSplit Bᵀ := by
  ext c ⟨i, j⟩; simp

/-- Conjugate-transpose duality over a commutative star-mul magma:
`(A.faceSplit B)ᴴ = Aᴴ.khatriRao Bᴴ`. -/
@[simp, grind =] theorem conjTranspose_faceSplit {m n p R : Type*} [CommMagma R] [StarMul R]
    (A : Matrix m n R) (B : Matrix m p R) :
    (A.faceSplit B)ᴴ = Aᴴ.khatriRao Bᴴ := by
  ext ⟨j, k⟩ i; simp [star_mul, mul_comm]

/-- Conjugate-transpose duality over a commutative star-mul magma:
`(A.khatriRao B)ᴴ = Aᴴ.faceSplit Bᴴ`. -/
@[simp, grind =] theorem conjTranspose_khatriRao {m n k R : Type*} [CommMagma R] [StarMul R]
    (A : Matrix m k R) (B : Matrix n k R) :
    (A.khatriRao B)ᴴ = Aᴴ.faceSplit Bᴴ := by
  ext c ⟨i, j⟩; simp [star_mul, mul_comm]

/-- **Face-splitting–Kronecker mixed-product law**: over a commutative semiring `R`,
`(A.faceSplit B) * (C ⊗ₖ D) = (A * C).faceSplit (B * D)`. -/
theorem faceSplit_mul_kronecker {m n p q r R : Type*} [CommSemiring R]
    [Fintype n] [Fintype p] (A : Matrix m n R) (B : Matrix m p R)
    (C : Matrix n q R) (D : Matrix p r R) :
    A.faceSplit B * (C ⊗ₖ D) = (A * C).faceSplit (B * D) := by
  ext i ⟨j, k⟩
  simp only [Matrix.mul_apply, faceSplit_apply, kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- **Row-Gram–Hadamard identity for `Matrix.faceSplit`**: over a commutative semiring `R`,
`(A₁.faceSplit B₁) * (A₂.faceSplit B₂)ᵀ` equals the Hadamard product of `A₁ * A₂ᵀ` and
`B₁ * B₂ᵀ`. -/
theorem faceSplit_mul_transpose_faceSplit {m₁ m₂ n p R : Type*} [CommSemiring R]
    [Fintype n] [Fintype p] (A₁ : Matrix m₁ n R) (B₁ : Matrix m₁ p R)
    (A₂ : Matrix m₂ n R) (B₂ : Matrix m₂ p R) :
    A₁.faceSplit B₁ * (A₂.faceSplit B₂)ᵀ =
      Matrix.of fun i j ↦ (A₁ * A₂ᵀ) i j * (B₁ * B₂ᵀ) i j := by
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, faceSplit_apply, of_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- **Hermitian row-Gram–Hadamard identity for `Matrix.faceSplit`**: over a commutative
star-semiring `R`, `(A₁.faceSplit B₁) * (A₂.faceSplit B₂)ᴴ` equals the Hadamard product of
`A₁ * A₂ᴴ` and `B₁ * B₂ᴴ`. -/
theorem faceSplit_mul_conjTranspose_faceSplit {m₁ m₂ n p R : Type*} [CommSemiring R] [StarRing R]
    [Fintype n] [Fintype p] (A₁ : Matrix m₁ n R) (B₁ : Matrix m₁ p R)
    (A₂ : Matrix m₂ n R) (B₂ : Matrix m₂ p R) :
    A₁.faceSplit B₁ * (A₂.faceSplit B₂)ᴴ =
      Matrix.of fun i j ↦ (A₁ * A₂ᴴ) i j * (B₁ * B₂ᴴ) i j := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, faceSplit_apply, of_apply,
    Fintype.sum_prod_type, Finset.sum_mul_sum, star_mul']
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

end BinaryFaceSplit

/-! ### 2. Iterated face-splitting and little-endian `Fin d` recursive products -/

section IteratedFaceSplit

/-- The **iterated face-splitting (row-wise Khatri–Rao) product** of a finite family of matrices
`F : (j : ι) → Matrix m (α j) R` sharing row index type `m`, defined entrywise by
`piFaceSplit F i idx = ∏ j, F j i (idx j)`. -/
@[expose] def piFaceSplit {ι : Type*} [Fintype ι] {m : Type*} {α : ι → Type*} {R : Type*}
    [CommMonoid R] (F : (j : ι) → Matrix m (α j) R) :
    Matrix m ((j : ι) → α j) R :=
  Matrix.of fun i idx ↦ ∏ j, F j i (idx j)

/-- Definitional expansion of `Matrix.piFaceSplit`. -/
theorem piFaceSplit_def {ι : Type*} [Fintype ι] {m : Type*} {α : ι → Type*} {R : Type*}
    [CommMonoid R] (F : (j : ι) → Matrix m (α j) R) :
    piFaceSplit F = Matrix.of fun i idx ↦ ∏ j, F j i (idx j) := rfl

/-- Entrywise evaluation of `Matrix.piFaceSplit`. -/
@[simp, grind =] theorem piFaceSplit_apply {ι : Type*} [Fintype ι] {m : Type*} {α : ι → Type*}
    {R : Type*} [CommMonoid R] (F : (j : ι) → Matrix m (α j) R)
    (i : m) (idx : (j : ι) → α j) :
    piFaceSplit F i idx = ∏ j, F j i (idx j) := rfl

/-- Updating a single factor of `Matrix.piFaceSplit` to `0` annihilates the product. -/
@[simp, grind =] theorem piFaceSplit_update_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : Type*} {α : ι → Type*} {R : Type*} [CommMonoidWithZero R]
    (F : (j : ι) → Matrix m (α j) R) (k : ι) :
    piFaceSplit (Function.update F k 0) = 0 := by
  ext i idx
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

/-- Modewise additivity of `Matrix.piFaceSplit` under updating factor `k`. -/
theorem piFaceSplit_update_add {ι : Type*} [Fintype ι] [DecidableEq ι] {m : Type*}
    {α : ι → Type*} {R : Type*} [CommSemiring R] (F : (j : ι) → Matrix m (α j) R)
    (k : ι) (A B : Matrix m (α k) R) :
    piFaceSplit (Function.update F k (A + B)) =
      piFaceSplit (Function.update F k A) + piFaceSplit (Function.update F k B) := by
  ext i idx
  simp only [piFaceSplit_apply, Matrix.add_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [Function.update_self, Matrix.add_apply, add_mul]
  have hrest : ∀ M : Matrix m (α k) R,
      (∏ j ∈ Finset.univ.erase k, Function.update F k M j i (idx j)) =
        ∏ j ∈ Finset.univ.erase k, F j i (idx j) := fun M ↦
    Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest, hrest, hrest]

/-- Modewise scalar homogeneity of `Matrix.piFaceSplit` under updating factor `k`. -/
theorem piFaceSplit_update_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {m : Type*}
    {α : ι → Type*} {R S : Type*} [CommMonoid R] [SMul S R] [IsScalarTower S R R]
    (F : (j : ι) → Matrix m (α j) R) (k : ι) (s : S) (A : Matrix m (α k) R) :
    piFaceSplit (Function.update F k (s • A)) = s • piFaceSplit (Function.update F k A) := by
  ext i idx
  simp only [piFaceSplit_apply, Matrix.smul_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [Function.update_self, Matrix.smul_apply, smul_mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
      Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Transpose duality for iterated products:
`(piFaceSplit F)ᵀ = piKhatriRao (fun j ↦ (F j)ᵀ)`. -/
@[simp, grind =] theorem transpose_piFaceSplit {ι : Type*} [Fintype ι] {m : Type*}
    {α : ι → Type*} {R : Type*} [CommMonoid R] (F : (j : ι) → Matrix m (α j) R) :
    (piFaceSplit F)ᵀ = piKhatriRao (fun j ↦ (F j)ᵀ) := by
  ext idx i; simp

/-- Transpose duality for iterated products:
`(piKhatriRao F)ᵀ = piFaceSplit (fun j ↦ (F j)ᵀ)`. -/
@[simp, grind =] theorem transpose_piKhatriRao {ι : Type*} [Fintype ι] {k : Type*}
    {α : ι → Type*} {R : Type*} [CommMonoid R] (F : (j : ι) → Matrix (α j) k R) :
    (piKhatriRao F)ᵀ = piFaceSplit (fun j ↦ (F j)ᵀ) := by
  ext c idx; simp

/-- Conjugate-transpose duality for iterated products:
`(piFaceSplit F)ᴴ = piKhatriRao (fun j ↦ (F j)ᴴ)`. -/
@[simp, grind =] theorem conjTranspose_piFaceSplit {ι : Type*} [Fintype ι] {m : Type*}
    {α : ι → Type*} {R : Type*} [CommMonoid R] [StarMul R]
    (F : (j : ι) → Matrix m (α j) R) :
    (piFaceSplit F)ᴴ = piKhatriRao (fun j ↦ (F j)ᴴ) := by
  ext idx i; simp [star_prod]

/-- Conjugate-transpose duality for iterated products:
`(piKhatriRao F)ᴴ = piFaceSplit (fun j ↦ (F j)ᴴ)`. -/
@[simp, grind =] theorem conjTranspose_piKhatriRao {ι : Type*} [Fintype ι] {k : Type*}
    {α : ι → Type*} {R : Type*} [CommMonoid R] [StarMul R]
    (F : (j : ι) → Matrix (α j) k R) :
    (piKhatriRao F)ᴴ = piFaceSplit (fun j ↦ (F j)ᴴ) := by
  ext c idx; simp [star_prod]

/-- **Iterated face-splitting–Kronecker mixed-product identity** reusing `Matrix.modeKronOp`:
`piFaceSplit F * modeKronOp G = piFaceSplit (fun j ↦ F j * G j)`. -/
theorem piFaceSplit_mul_modeKronOp {ι : Type*} [Fintype ι] [DecidableEq ι] {m : Type*}
    {α β : ι → Type*} [∀ j, Fintype (α j)] {R : Type*} [CommSemiring R]
    (F : (j : ι) → Matrix m (α j) R) (G : (j : ι) → Matrix (α j) (β j) R) :
    piFaceSplit F * modeKronOp G = piFaceSplit (fun j ↦ F j * G j) := by
  ext i idx'
  simp only [Matrix.mul_apply, piFaceSplit_apply, modeKronOp_apply]
  have hprod : (∏ j : ι, ∑ a : α j, F j i a * G j a (idx' j)) =
      ∑ idx : (j : ι) → α j, ∏ j : ι, F j i (idx j) * G j (idx j) (idx' j) :=
    Fintype.prod_sum (fun j a ↦ F j i a * G j a (idx' j))
  rw [hprod]
  exact Finset.sum_congr rfl fun idx _ ↦ Finset.prod_mul_distrib.symm

/-- **Iterated Kronecker–Khatri–Rao mixed-product identity** reusing `Matrix.modeKronOp`:
`modeKronOp G * piKhatriRao F = piKhatriRao (fun j ↦ G j * F j)`. -/
theorem modeKronOp_mul_piKhatriRao {ι : Type*} [Fintype ι] [DecidableEq ι] {k : Type*}
    {α β : ι → Type*} [∀ j, Fintype (β j)] {R : Type*} [CommSemiring R]
    (G : (j : ι) → Matrix (α j) (β j) R) (F : (j : ι) → Matrix (β j) k R) :
    modeKronOp G * piKhatriRao F = piKhatriRao (fun j ↦ G j * F j) := by
  ext idx c
  simp only [Matrix.mul_apply, modeKronOp_apply, piKhatriRao_apply]
  have hprod : (∏ j : ι, ∑ b : β j, G j (idx j) b * F j b c) =
      ∑ idx' : (j : ι) → β j, ∏ j : ι, G j (idx j) (idx' j) * F j (idx' j) c :=
    Fintype.prod_sum (fun j b ↦ G j (idx j) b * F j b c)
  rw [hprod]
  exact Finset.sum_congr rfl fun idx' _ ↦ Finset.prod_mul_distrib.symm

/-- Little-endian `Fin d` recursive face-splitting product `F (d - 1) ∙ ⋯ ∙ F 0` with mode
`Fin.last d` as the outer/left factor, matching `finProdFinEquiv` and `Matrix.colMajorEquiv`. -/
@[expose] def faceSplitFin {m R : Type*} [MulOneClass R] :
    {d : ℕ} → {n : Fin d → ℕ} → ((j : Fin d) → Matrix m (Fin (n j)) R) →
      Matrix m (Fin (∏ j, n j)) R
  | 0, _, _ => Matrix.of fun _ _ ↦ 1
  | d + 1, n, F =>
      ((F (Fin.last d)).faceSplit (faceSplitFin (fun j : Fin d ↦ F j.castSucc))).submatrix id
        (finProdFinEquiv.symm ∘ Fin.cast ((Fin.prod_univ_castSucc n).trans (mul_comm _ _)))

/-- Base case `d = 0` of `Matrix.faceSplitFin`, constantly equal to `1`. -/
@[simp, grind =] theorem faceSplitFin_zero {m R : Type*} [MulOneClass R] {n : Fin 0 → ℕ}
    (F : (j : Fin 0) → Matrix m (Fin (n j)) R) :
    faceSplitFin F = Matrix.of fun _ _ ↦ 1 := rfl

/-- Step equation `d + 1` of `Matrix.faceSplitFin` splitting off mode `Fin.last d` on the left. -/
@[simp, grind =] theorem faceSplitFin_succ {m R : Type*} [MulOneClass R] {d : ℕ}
    {n : Fin (d + 1) → ℕ} (F : (j : Fin (d + 1)) → Matrix m (Fin (n j)) R) :
    faceSplitFin F =
      ((F (Fin.last d)).faceSplit (faceSplitFin (fun j : Fin d ↦ F j.castSucc))).submatrix id
        (finProdFinEquiv.symm ∘ Fin.cast ((Fin.prod_univ_castSucc n).trans (mul_comm _ _))) :=
  rfl

/-- Little-endian `Fin d` recursive Kronecker product `G (d - 1) ⊗ₖ ⋯ ⊗ₖ G 0` with mode
`Fin.last d` as the outer/left factor, matching `finProdFinEquiv` and `Matrix.colMajorEquiv`. -/
@[expose] def kroneckerFin {R : Type*} [MulOneClass R] :
    {d : ℕ} → {m n : Fin d → ℕ} → ((j : Fin d) → Matrix (Fin (m j)) (Fin (n j)) R) →
      Matrix (Fin (∏ j, m j)) (Fin (∏ j, n j)) R
  | 0, _, _, _ => Matrix.of fun _ _ ↦ 1
  | d + 1, m, n, G =>
      ((G (Fin.last d)) ⊗ₖ (kroneckerFin (fun j : Fin d ↦ G j.castSucc))).submatrix
        (finProdFinEquiv.symm ∘ Fin.cast ((Fin.prod_univ_castSucc m).trans (mul_comm _ _)))
        (finProdFinEquiv.symm ∘ Fin.cast ((Fin.prod_univ_castSucc n).trans (mul_comm _ _)))

/-- Base case `d = 0` of `Matrix.kroneckerFin`, constantly equal to `1`. -/
@[simp, grind =] theorem kroneckerFin_zero {R : Type*} [MulOneClass R] {m n : Fin 0 → ℕ}
    (G : (j : Fin 0) → Matrix (Fin (m j)) (Fin (n j)) R) :
    kroneckerFin G = Matrix.of fun _ _ ↦ 1 := rfl

/-- Step equation `d + 1` of `Matrix.kroneckerFin` splitting off mode `Fin.last d` on the left. -/
@[simp, grind =] theorem kroneckerFin_succ {R : Type*} [MulOneClass R] {d : ℕ}
    {m n : Fin (d + 1) → ℕ} (G : (j : Fin (d + 1)) → Matrix (Fin (m j)) (Fin (n j)) R) :
    kroneckerFin G =
      ((G (Fin.last d)) ⊗ₖ (kroneckerFin (fun j : Fin d ↦ G j.castSucc))).submatrix
        (finProdFinEquiv.symm ∘ Fin.cast ((Fin.prod_univ_castSucc m).trans (mul_comm _ _)))
        (finProdFinEquiv.symm ∘ Fin.cast ((Fin.prod_univ_castSucc n).trans (mul_comm _ _))) :=
  rfl

private lemma colMajorEquiv_cast_eq_finProdFinEquiv {d : ℕ} (n : Fin (d + 1) → ℕ)
    (i : (k : Fin (d + 1)) → Fin (n k)) :
    Fin.cast ((Fin.prod_univ_castSucc n).trans (mul_comm _ _)) (colMajorEquiv n i) =
      finProdFinEquiv (i (Fin.last d), colMajorEquiv (fun k : Fin d ↦ n k.castSucc)
        (fun k : Fin d ↦ i k.castSucc)) := by
  ext
  simp only [Fin.val_cast, finProdFinEquiv_apply_val, val_colMajorEquiv, Fin.sum_univ_castSucc]
  have hcast : ∀ k : Fin d,
      (∏ j : Fin k.castSucc, n (Fin.castLE k.castSucc.is_lt.le j)) =
        ∏ j : Fin k, n (Fin.castSucc (Fin.castLE k.is_lt.le j)) := fun _ ↦ rfl
  have hlast :
      (∏ j : Fin (Fin.last d), n (Fin.castLE (Fin.last d).is_lt.le j)) =
        ∏ j : Fin d, n j.castSucc :=
    Fintype.prod_equiv (finCongr (Fin.val_last d)) _ _ fun _ ↦ rfl
  simp_rw [hcast, hlast]
  ring

private lemma finProdFinEquiv_symm_colMajorEquiv_cast {d : ℕ} (n : Fin (d + 1) → ℕ)
    (i : (k : Fin (d + 1)) → Fin (n k)) :
    finProdFinEquiv.symm (Fin.cast ((Fin.prod_univ_castSucc n).trans (mul_comm _ _))
      (colMajorEquiv n i)) =
      (i (Fin.last d), colMajorEquiv (fun k : Fin d ↦ n k.castSucc)
        (fun k : Fin d ↦ i k.castSucc)) := by
  rw [colMajorEquiv_cast_eq_finProdFinEquiv, Equiv.symm_apply_apply]

/-- Evaluating `Matrix.faceSplitFin F` at `Matrix.colMajorEquiv n idx` yields
`Matrix.piFaceSplit F i idx`. -/
@[grind =] theorem faceSplitFin_apply_colMajorEquiv {m R : Type*} [CommMonoid R] {d : ℕ}
    {n : Fin d → ℕ} (F : (j : Fin d) → Matrix m (Fin (n j)) R)
    (i : m) (idx : (j : Fin d) → Fin (n j)) :
    faceSplitFin F i (colMajorEquiv n idx) = piFaceSplit F i idx := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [faceSplitFin_succ, submatrix_apply, id_eq, Function.comp_apply,
      finProdFinEquiv_symm_colMajorEquiv_cast, faceSplit_apply, ih, piFaceSplit_apply,
      piFaceSplit_apply, Fin.prod_univ_castSucc, mul_comm]

/-- Little-endian recursive `Matrix.faceSplitFin` agrees with `Matrix.piFaceSplit` reindexed
along `Matrix.colMajorEquiv`. -/
theorem faceSplitFin_eq_piFaceSplit {m R : Type*} [CommMonoid R] {d : ℕ} {n : Fin d → ℕ}
    (F : (j : Fin d) → Matrix m (Fin (n j)) R) :
    faceSplitFin F = (piFaceSplit F).submatrix id (colMajorEquiv n).symm := by
  ext i p
  obtain ⟨idx, rfl⟩ := (colMajorEquiv n).surjective p
  simp [faceSplitFin_apply_colMajorEquiv]

/-- Evaluating `Matrix.kroneckerFin G` at `Matrix.colMajorEquiv` multi-indices yields
`Matrix.modeKronOp G`. -/
@[grind =] theorem kroneckerFin_apply_colMajorEquiv {R : Type*} [CommSemiring R] {d : ℕ}
    {m n : Fin d → ℕ} (G : (j : Fin d) → Matrix (Fin (m j)) (Fin (n j)) R)
    (i : (j : Fin d) → Fin (m j)) (j : (j : Fin d) → Fin (n j)) :
    kroneckerFin G (colMajorEquiv m i) (colMajorEquiv n j) = modeKronOp G i j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [kroneckerFin_succ, submatrix_apply, Function.comp_apply, Function.comp_apply,
      finProdFinEquiv_symm_colMajorEquiv_cast, finProdFinEquiv_symm_colMajorEquiv_cast,
      kronecker_apply, ih, modeKronOp_apply, modeKronOp_apply, Fin.prod_univ_castSucc, mul_comm]

/-- Little-endian recursive `Matrix.kroneckerFin` agrees with `Matrix.modeKronOp` reindexed
along `Matrix.colMajorEquiv`. -/
theorem kroneckerFin_eq_modeKronOp {R : Type*} [CommSemiring R] {d : ℕ} {m n : Fin d → ℕ}
    (G : (j : Fin d) → Matrix (Fin (m j)) (Fin (n j)) R) :
    kroneckerFin G = (modeKronOp G).submatrix (colMajorEquiv m).symm (colMajorEquiv n).symm := by
  ext p q
  obtain ⟨i, rfl⟩ := (colMajorEquiv m).surjective p
  obtain ⟨j, rfl⟩ := (colMajorEquiv n).surjective q
  simp [kroneckerFin_apply_colMajorEquiv]

/-- **Little-endian recursive face-splitting–Kronecker mixed-product identity**:
`faceSplitFin F * kroneckerFin G = faceSplitFin (fun j ↦ F j * G j)`. -/
theorem faceSplitFin_mul_kroneckerFin {m R : Type*} [CommSemiring R] {d : ℕ}
    {n p : Fin d → ℕ} (F : (j : Fin d) → Matrix m (Fin (n j)) R)
    (G : (j : Fin d) → Matrix (Fin (n j)) (Fin (p j)) R) :
    faceSplitFin F * kroneckerFin G = faceSplitFin (fun j ↦ F j * G j) := by
  rw [faceSplitFin_eq_piFaceSplit, kroneckerFin_eq_modeKronOp, faceSplitFin_eq_piFaceSplit]
  change (piFaceSplit F).submatrix id (colMajorEquiv n).symm *
      (modeKronOp G).submatrix (colMajorEquiv n).symm (colMajorEquiv p).symm = _
  rw [Matrix.submatrix_mul_equiv (piFaceSplit F) (modeKronOp G) id (colMajorEquiv n).symm
    (colMajorEquiv p).symm, piFaceSplit_mul_modeKronOp]

/-- Mixed-product property for `Matrix.kroneckerFin`:
`kroneckerFin G * kroneckerFin H = kroneckerFin (fun j ↦ G j * H j)`. -/
theorem kroneckerFin_mul {R : Type*} [CommSemiring R] {d : ℕ} {m n p : Fin d → ℕ}
    (G : (j : Fin d) → Matrix (Fin (m j)) (Fin (n j)) R)
    (H : (j : Fin d) → Matrix (Fin (n j)) (Fin (p j)) R) :
    kroneckerFin G * kroneckerFin H = kroneckerFin (fun j ↦ G j * H j) := by
  rw [kroneckerFin_eq_modeKronOp, kroneckerFin_eq_modeKronOp, kroneckerFin_eq_modeKronOp,
    Matrix.submatrix_mul_equiv (modeKronOp G) (modeKronOp H) (colMajorEquiv m).symm
      (colMajorEquiv n).symm (colMajorEquiv p).symm, modeKronOp_mul]

/-- Transposing `Matrix.kroneckerFin` transposes every mode factor. -/
@[simp, grind =] theorem transpose_kroneckerFin {R : Type*} [MulOneClass R] {d : ℕ}
    {m n : Fin d → ℕ} (G : (j : Fin d) → Matrix (Fin (m j)) (Fin (n j)) R) :
    (kroneckerFin G)ᵀ = kroneckerFin (fun j ↦ (G j)ᵀ) := by
  induction d with
  | zero => ext p q; simp
  | succ d ih =>
    ext p q
    simp only [transpose_apply, kroneckerFin_succ, submatrix_apply, Function.comp_apply,
      kroneckerMap_apply]
    rw [← ih]
    rfl

/-- Conjugate-transposing `Matrix.kroneckerFin` over a commutative star-monoid
conjugate-transposes every mode factor. -/
@[simp, grind =] theorem conjTranspose_kroneckerFin {R : Type*} [CommMonoid R] [StarMul R] {d : ℕ}
    {m n : Fin d → ℕ} (G : (j : Fin d) → Matrix (Fin (m j)) (Fin (n j)) R) :
    (kroneckerFin G)ᴴ = kroneckerFin (fun j ↦ (G j)ᴴ) := by
  induction d with
  | zero => ext p q; simp
  | succ d ih =>
    ext p q
    simp only [conjTranspose_apply, kroneckerFin_succ, submatrix_apply, Function.comp_apply,
      kroneckerMap_apply, star_mul]
    rw [mul_comm]
    change (G (Fin.last d))ᴴ _ _ * (kroneckerFin (fun j ↦ G j.castSucc))ᴴ _ _ =
      (G (Fin.last d))ᴴ _ _ * (kroneckerFin (fun j ↦ (G j.castSucc)ᴴ)) _ _
    rw [ih]

/-- `Matrix.kroneckerFin` of identity matrices equals `1`. -/
@[simp, grind =] theorem kroneckerFin_one {R : Type*} [CommSemiring R] {d : ℕ} {m : Fin d → ℕ} :
    kroneckerFin (fun j : Fin d ↦ (1 : Matrix (Fin (m j)) (Fin (m j)) R)) = 1 := by
  rw [kroneckerFin_eq_modeKronOp, modeKronOp_one, Matrix.submatrix_one_equiv]

end IteratedFaceSplit

/-! ### 3. Vec-Kronecker and little-endian reshape identities -/

section VecAndReshape

/-- **Two-sided matrix-product vectorization identity**: over any non-unital commutative semiring
`R`, `(A * X * B).vec = (Bᵀ ⊗ₖ A) *ᵥ X.vec`. -/
private theorem vec_mul_mul {R l m n p : Type*} [NonUnitalCommSemiring R] [Fintype m] [Fintype n]
    (A : Matrix l m R) (X : Matrix m n R) (B : Matrix n p R) :
    (A * X * B).vec = (Bᵀ ⊗ₖ A) *ᵥ X.vec := by
  rw [kronecker_mulVec_vec A X Bᵀ, transpose_transpose]

/-- Right matrix multiplication vectorizes as `(X * B).vec = (Bᵀ ⊗ₖ 1) *ᵥ X.vec`. -/
theorem vec_mul_right {R m n p : Type*} [CommSemiring R] [Fintype m] [Fintype n] [DecidableEq m]
    (X : Matrix m n R) (B : Matrix n p R) :
    (X * B).vec = (Bᵀ ⊗ₖ (1 : Matrix m m R)) *ᵥ X.vec := by
  simpa using vec_mul_mul (1 : Matrix m m R) X B

/-- Bundled `Matrix.vecLinearEquiv` version of the two-sided vectorization identity:
`vecLinearEquiv R (A * X * B) = (Bᵀ ⊗ₖ A) *ᵥ vecLinearEquiv R X`. -/
theorem vecLinearEquiv_mul_mul {R l m n p : Type*} [CommSemiring R] [Fintype m] [Fintype n]
    (A : Matrix l m R) (X : Matrix m n R) (B : Matrix n p R) :
    vecLinearEquiv R (A * X * B) = (Bᵀ ⊗ₖ A) *ᵥ vecLinearEquiv R X := by
  rw [vecLinearEquiv_apply, vecLinearEquiv_apply, vec_mul_mul]

/-- Bundled `Matrix.vecLinearEquiv` identity for left multiplication:
`vecLinearEquiv R (A * X) = (1 ⊗ₖ A) *ᵥ vecLinearEquiv R X`. -/
theorem vecLinearEquiv_mul_left {R l m n : Type*} [CommSemiring R] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix l m R) (X : Matrix m n R) :
    vecLinearEquiv R (A * X) = ((1 : Matrix n n R) ⊗ₖ A) *ᵥ vecLinearEquiv R X := by
  rw [vecLinearEquiv_apply, vecLinearEquiv_apply, vec_mul_eq_mulVec]

/-- Bundled `Matrix.vecLinearEquiv` identity for right multiplication:
`vecLinearEquiv R (X * B) = (Bᵀ ⊗ₖ 1) *ᵥ vecLinearEquiv R X`. -/
theorem vecLinearEquiv_mul_right {R m n p : Type*} [CommSemiring R] [Fintype m] [Fintype n]
    [DecidableEq m] (X : Matrix m n R) (B : Matrix n p R) :
    vecLinearEquiv R (X * B) = (Bᵀ ⊗ₖ (1 : Matrix m m R)) *ᵥ vecLinearEquiv R X := by
  rw [vecLinearEquiv_apply, vecLinearEquiv_apply, vec_mul_right]

/-- Little-endian (column-major) reshape of a flat vector `v : Fin (n * m) → R` into an `m × n`
matrix via `finProdFinEquiv (j, i)`. -/
@[expose] def reshapeVec {m n : ℕ} {R : Type*} (v : Fin (n * m) → R) :
    Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j ↦ v (finProdFinEquiv (j, i))

/-- Definitional expansion of `Matrix.reshapeVec`. -/
theorem reshapeVec_def {m n : ℕ} {R : Type*} (v : Fin (n * m) → R) :
    reshapeVec (m := m) (n := n) v = Matrix.of fun i j ↦ v (finProdFinEquiv (j, i)) := rfl

/-- Entrywise evaluation of `Matrix.reshapeVec`. -/
@[simp, grind =] theorem reshapeVec_apply {m n : ℕ} {R : Type*} (v : Fin (n * m) → R)
    (i : Fin m) (j : Fin n) :
    reshapeVec (m := m) (n := n) v i j = v (finProdFinEquiv (j, i)) := rfl

/-- Little-endian (column-major) flattening of an `m × n` matrix `M` into `Fin (n * m) → R`
via `M.vec ∘ finProdFinEquiv.symm`. -/
@[expose] def flattenMat {m n : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin n) R) :
    Fin (n * m) → R :=
  M.vec ∘ finProdFinEquiv.symm

/-- Definitional expansion of `Matrix.flattenMat`. -/
theorem flattenMat_def {m n : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin n) R) :
    flattenMat M = M.vec ∘ finProdFinEquiv.symm := rfl

/-- Coordinate evaluation of `Matrix.flattenMat` at `k : Fin (n * m)`. -/
@[simp, grind =] theorem flattenMat_apply {m n : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin n) R)
    (k : Fin (n * m)) :
    flattenMat M k = M (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1 := rfl

/-- Evaluating `Matrix.flattenMat M` at `finProdFinEquiv (j, i)` recovers `M i j`. -/
@[grind =] theorem flattenMat_finProdFinEquiv {m n : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin n) R)
    (j : Fin n) (i : Fin m) :
    flattenMat M (finProdFinEquiv (j, i)) = M i j := by
  simp

/-- Roundtrip identity `reshapeVec (flattenMat M) = M`. -/
@[simp, grind =] theorem reshapeVec_flattenMat {m n : ℕ} {R : Type*}
    (M : Matrix (Fin m) (Fin n) R) :
    reshapeVec (flattenMat M) = M := by
  ext i j; simp

/-- Roundtrip identity `flattenMat (reshapeVec v) = v`. -/
@[simp, grind =] theorem flattenMat_reshapeVec {m n : ℕ} {R : Type*} (v : Fin (n * m) → R) :
    flattenMat (reshapeVec (m := m) (n := n) v) = v := by
  ext k
  rw [flattenMat_apply, reshapeVec_apply, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Bridge identifying `Matrix.flattenMat M` with `Matrix.vecLinearEquiv R M ∘
finProdFinEquiv.symm`. -/
theorem flattenMat_eq_vecLinearEquiv {m n : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin m) (Fin n) R) :
    flattenMat M = vecLinearEquiv R M ∘ finProdFinEquiv.symm := by
  rw [flattenMat_def, vecLinearEquiv_apply]

/-- Bridge identifying `Matrix.reshapeVec v` with `(Matrix.vecLinearEquiv R).symm
(v ∘ finProdFinEquiv)`. -/
theorem reshapeVec_eq_vecLinearEquiv_symm {m n : ℕ} {R : Type*} [Semiring R]
    (v : Fin (n * m) → R) :
    reshapeVec (m := m) (n := n) v =
      (vecLinearEquiv R).symm (v ∘ finProdFinEquiv) := by
  ext i j; simp

/-- **Little-endian reshape–Kronecker identity**:
`flattenMat (A * reshapeVec v * B)` equals
`((Bᵀ ⊗ₖ A).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) *ᵥ v`. -/
theorem flattenMat_mul_mul {R : Type*} [NonUnitalCommSemiring R] {p m n q : ℕ}
    (A : Matrix (Fin p) (Fin m) R) (B : Matrix (Fin n) (Fin q) R) (v : Fin (n * m) → R) :
    flattenMat (A * reshapeVec v * B) =
      ((Bᵀ ⊗ₖ A).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) *ᵥ v := by
  have hv : (reshapeVec (m := m) (n := n) v).vec = v ∘ finProdFinEquiv := by
    ext ⟨j, i⟩; simp
  rw [flattenMat_def, vec_mul_mul, hv]
  exact (Matrix.submatrix_mulVec_equiv (Bᵀ ⊗ₖ A) v finProdFinEquiv.symm
    finProdFinEquiv.symm).symm

/-- Matrix-input form of `Matrix.flattenMat_mul_mul`. -/
theorem flattenMat_mul_mul_mat {R : Type*} [NonUnitalCommSemiring R] {p m n q : ℕ}
    (A : Matrix (Fin p) (Fin m) R) (X : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin q) R) :
    flattenMat (A * X * B) =
      ((Bᵀ ⊗ₖ A).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) *ᵥ flattenMat X := by
  simpa using flattenMat_mul_mul A B (flattenMat X)

/-- Specialization of `Matrix.flattenMat_mul_mul` for left multiplication (`B = 1`). -/
theorem flattenMat_mul_left {R : Type*} [CommSemiring R] {p m n : ℕ}
    (A : Matrix (Fin p) (Fin m) R) (v : Fin (n * m) → R) :
    flattenMat (A * reshapeVec v) =
      (((1 : Matrix (Fin n) (Fin n) R) ⊗ₖ A).submatrix finProdFinEquiv.symm
        finProdFinEquiv.symm) *ᵥ v := by
  simpa using flattenMat_mul_mul A (1 : Matrix (Fin n) (Fin n) R) v

/-- Specialization of `Matrix.flattenMat_mul_mul` for right multiplication (`A = 1`). -/
theorem flattenMat_mul_right {R : Type*} [CommSemiring R] {m n q : ℕ}
    (v : Fin (n * m) → R) (B : Matrix (Fin n) (Fin q) R) :
    flattenMat (reshapeVec v * B) =
      ((Bᵀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) R)).submatrix finProdFinEquiv.symm
        finProdFinEquiv.symm) *ᵥ v := by
  simpa using flattenMat_mul_mul (1 : Matrix (Fin m) (Fin m) R) B v

end VecAndReshape

/-! ### 4. Concrete `Fin 2` positive and negative witnesses -/

section Witnesses

-- Positive non-diagonal `2 × 2` witness over `ℤ` for `Matrix.faceSplit_mul_kronecker`, with
-- nonzero off-diagonal entries on all four factors and a nonzero product entry.
example :
    let A : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 2) else (if j = 0 then 3 else 4)
    let B : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 2 else 1) else (if j = 0 then 1 else 3)
    let C : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 1) else (if j = 0 then 2 else 1)
    let D : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 2 else 0) else (if j = 0 then 1 else 2)
    A 0 1 ≠ 0 ∧ B 0 1 ≠ 0 ∧ C 0 1 ≠ 0 ∧ D 1 0 ≠ 0 ∧
      A.faceSplit B * (C ⊗ₖ D) = (A * C).faceSplit (B * D) ∧
      (A.faceSplit B * (C ⊗ₖ D)) 0 (0, 1) = 10 := by
  intro A B C D
  refine ⟨by simp [A], by simp [B], by simp [C], by simp [D],
    faceSplit_mul_kronecker A B C D, ?_⟩
  rw [faceSplit_mul_kronecker]
  simp [A, B, C, D, Matrix.mul_apply, Fin.sum_univ_two]

-- Positive non-diagonal `2 × 2` witness over `ℤ` for `Matrix.faceSplitFin_mul_kroneckerFin`.
example :
    let F : (j : Fin 2) → Matrix (Fin 2) (Fin 2) ℤ := fun j ↦
      if j = 0 then
        Matrix.of fun r c ↦ if r = 0 then (if c = 0 then 1 else 2) else (if c = 0 then 3 else 4)
      else
        Matrix.of fun r c ↦ if r = 0 then (if c = 0 then 2 else 1) else (if c = 0 then 1 else 3)
    let G : (j : Fin 2) → Matrix (Fin 2) (Fin 2) ℤ := fun j ↦
      if j = 0 then
        Matrix.of fun r c ↦ if r = 0 then (if c = 0 then 1 else 1) else (if c = 0 then 2 else 1)
      else
        Matrix.of fun r c ↦ if r = 0 then (if c = 0 then 2 else 0) else (if c = 0 then 1 else 2)
    F 0 0 1 ≠ 0 ∧ G 1 1 0 ≠ 0 ∧
      faceSplitFin F * kroneckerFin G = faceSplitFin (fun j ↦ F j * G j) ∧
      (faceSplitFin F * kroneckerFin G) 0
        (colMajorEquiv (fun _ : Fin 2 ↦ 2) ![0, 1]) = 10 := by
  intro F G
  refine ⟨by simp [F], by simp [G], faceSplitFin_mul_kroneckerFin F G, ?_⟩
  rw [faceSplitFin_mul_kroneckerFin, faceSplitFin_apply_colMajorEquiv, piFaceSplit_apply,
    Fin.prod_univ_two]
  simp [F, G, Matrix.mul_apply, Fin.sum_univ_two]

-- Positive non-diagonal `2 × 2` witness over `ℤ` for `Matrix.flattenMat_mul_mul`.
example :
    let A : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 2) else (if j = 0 then 3 else 1)
    let B : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 2 else 1) else (if j = 0 then 1 else 2)
    let v : Fin (2 * 2) → ℤ := ![1, 2, 3, 4]
    A 0 1 ≠ 0 ∧ B 1 0 ≠ 0 ∧
      flattenMat (A * reshapeVec v * B) =
        ((Bᵀ ⊗ₖ A).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) *ᵥ v ∧
      flattenMat (A * reshapeVec v * B) 3 = 31 := by
  intro A B v
  refine ⟨by simp [A], by simp [B], flattenMat_mul_mul A B v, ?_⟩
  have h3 : (3 : Fin (2 * 2)) = finProdFinEquiv (1, 1) := by ext; decide
  rw [h3, flattenMat_finProdFinEquiv]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, reshapeVec_apply,
    A, B, v, of_apply, ↓reduceIte, one_ne_zero]
  decide

/-- Negative non-commutative `Fin 2` witness showing that `(A.faceSplit B).submatrix id Prod.swap`
need not equal `B.faceSplit A` when the scalar ring is non-commutative (`Matrix (Fin 2) (Fin 2) ℤ`),
establishing sharpness of the `[CommMagma R]` hypothesis in `Matrix.submatrix_swap_faceSplit`. -/
theorem exists_faceSplit_submatrix_swap_ne_fin_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ),
      (A.faceSplit B).submatrix id Prod.swap ≠ B.faceSplit A := by
  let E01 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 0 1 1
  let E10 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 1 0 1
  let A : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) := Matrix.single 0 0 E01
  let B : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) := Matrix.single 0 1 E10
  refine ⟨A, B, fun h ↦ ?_⟩
  have h010 := congrArg
    (fun M : Matrix (Fin 2) (Fin 2 × Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) ↦ M 0 (1, 0) 0 0) h
  simp only [submatrix_apply, id_eq, Prod.swap_prod_mk, faceSplit_apply, A, B,
    Matrix.single_apply, Fin.isValue, true_and, ↓reduceIte, E01, E10, Matrix.mul_apply,
    Fin.sum_univ_two] at h010
  norm_num at h010

/-- Negative `Fin 2` witness over `ℤ` showing that `Matrix.faceSplit` is not symmetric in its two
matrix arguments (`A.faceSplit B ≠ B.faceSplit A`) and not invariant under column swapping
(`(A.faceSplit B).submatrix id Prod.swap ≠ A.faceSplit B`). -/
theorem exists_faceSplit_ne_swap_fin_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ,
      A.faceSplit B ≠ B.faceSplit A ∧
      (A.faceSplit B).submatrix id Prod.swap ≠ A.faceSplit B := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 0 0 1
  let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 0 1 1
  refine ⟨A, B, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2 × Fin 2) ℤ ↦ M 0 (0, 1)) h
    simp [A, B] at h0
  · have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2 × Fin 2) ℤ ↦ M 0 (0, 1)) h
    simp [A, B] at h0

end Witnesses

end Matrix
