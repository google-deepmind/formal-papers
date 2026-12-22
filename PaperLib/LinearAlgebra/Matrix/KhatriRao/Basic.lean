module

public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import PaperLib.LinearAlgebra.SemiTensorProduct.Basic
public import PaperLib.LinearAlgebra.SemiTensorProduct.LexUnfolding

import Mathlib.Tactic.Ring

/-!
# Khatri–Rao Products and Power-Reduced Matrices

Column-wise Khatri–Rao products (`PaperLib.Matrix.khatriRaoReindex`,
`PaperLib.Matrix.iteratedKhatriRao`, complementing `Matrix.khatriRao` and `Matrix.piKhatriRao`
from `PaperLib.LinearAlgebra.Matrix.CrossApproximation`) and Cheng's power-reduced matrices
(`PaperLib.Matrix.stpPowerReduced`, `PaperLib.Matrix.stpPowerReducedPow`) inside
`namespace PaperLib.Matrix`. See `PaperLib.LinearAlgebra.Matrix.KhatriRao.Factorization` for
logical and column-stochastic closure, `Convexity.StdSimplex` preservation, and the STP–Khatri–Rao
consistency factorization. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Matrix.khatriRaoReindex`: row-major reindexed column-wise Khatri–Rao product
  `A ⊙ B : Matrix (Fin (p * q)) (Fin n) R`.
* `PaperLib.Matrix.iteratedKhatriRao`: iterated row-major `d`-fold Khatri–Rao product.
* `PaperLib.Matrix.stpPowerReduced`: Cheng's binary power-reducing matrix `R_k`.
* `PaperLib.Matrix.stpPowerReducedPow`: higher-order power-reducing matrices `R_k^m`.

## Main results

* **Khatri–Rao products**: `PaperLib.Matrix.khatriRao_mulVec_single`,
  `PaperLib.Matrix.khatriRaoReindex_mulVec_single`,
  `PaperLib.Matrix.kroneckerReindex_mul_khatriRaoReindex`,
  `PaperLib.Matrix.transpose_khatriRaoReindex_mul_khatriRaoReindex_of`,
  `PaperLib.Matrix.iteratedKhatriRao_eq_reindex_piKhatriRao`,
  `PaperLib.Matrix.iteratedKhatriRao_mulVec_single`,
  `PaperLib.Matrix.iteratedKhatriRao_fin_two`,
  `PaperLib.Matrix.iteratedKhatriRao_update_zero`,
  `PaperLib.Matrix.iteratedKhatriRao_update_add`,
  `PaperLib.Matrix.iteratedKhatriRao_update_smul`,
  `PaperLib.Matrix.iteratedLexKronecker_mul_iteratedKhatriRao`.
* **Power-reduced matrices**: `PaperLib.Matrix.stpPowerReduced_mulVec_single`,
  `PaperLib.Matrix.transpose_stpPowerReduced_mul_self`,
  `PaperLib.Matrix.stpPowerReducedPow_mulVec_single`,
  `PaperLib.Matrix.stpPowerReducedPow_succ_eq_semiTensor`,
  `PaperLib.Matrix.transpose_stpPowerReducedPow_mul_self`.

## References

* D. Cheng, *Semi-tensor product of matrices and its application to Morgen's problem*,
  Science in China Series F: Information Sciences (2001), DOI: `10.1007/bf02714570`.
* D. Cheng, H. Qi, and Z. Li, *Analysis and Control of Boolean Networks: A Semi-Tensor Product
  Approach*, Springer, 2010, Chapter 2, DOI: `10.1007/978-0-85729-097-7_2`.
* D. Cheng, H.-S. Qi, and Y. Zhao, *An Introduction to Semi-Tensor Product of Matrices and Its
  Applications*, World Scientific, 2011, DOI: `10.1142/8323`.
* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991,
  DOI: `10.1017/cbo9780511840371`.
* S. Liu, *Matrix results on the Khatri-Rao and Tracy-Singh products*, Linear Algebra and its
  Applications (1999), DOI: `10.1016/s0024-3795(98)10209-4`.
* S. Liu and G. Trenkler, *Hadamard, Khatri-Rao, Kronecker and Other Matrix Products*,
  International Journal of Information and Systems Sciences (2008).
* Changxi Li, Jun-e Feng, Daizhan Cheng, Xiao Zhang, *A Remark on Evolution Equation of
  Stochastic Logical Dynamic Systems*, arXiv:2203.01722 (2022) (source licensed under CC BY
  4.0).
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

open scoped Kronecker

/-! ### 1. Private helpers -/

section Helpers

private lemma fin_cast_lexMultiIndex_const_succ {m k : ℕ} (c : Fin k)
    (h₁ : (∏ _ : Fin (m + 1), k) = k ^ (m + 1))
    (h₂ : (∏ _ : Fin (m + 2), k) = k ^ (m + 2)) :
    Fin.cast (pow_succ k (m + 1))
      (Fin.cast h₂ (lexMultiIndexEquiv (fun _ : Fin (m + 2) ↦ k) (fun _ ↦ c))) =
      finProdFinEquiv
        (Fin.cast h₁ (lexMultiIndexEquiv (fun _ : Fin (m + 1) ↦ k) (fun _ ↦ c)), c) := by
  ext
  have hv := congrArg Fin.val (lexMultiIndexEquiv_castSucc (fun _ : Fin (m + 2) ↦ k) (fun _ ↦ c))
  simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val] at hv ⊢
  exact hv

private lemma divNat_finProdFinEquiv {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i, j)).divNat = i := by
  exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, j))

private lemma modNat_finProdFinEquiv {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i, j)).modNat = j := by
  exact congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, j))

private lemma finProdFinEquiv_divNat_modNat {m n : ℕ} (r : Fin (m * n)) :
    finProdFinEquiv (r.divNat, r.modNat) = r := by
  exact finProdFinEquiv.apply_symm_apply r

end Helpers

/-! ### 2. Khatri–Rao product (`khatriRao`, `khatriRaoReindex`, `iteratedKhatriRao`) -/

section KhatriRaoComplement

/-- Right action of `Matrix.khatriRao A B` on a standard basis vector `Pi.single c 1` equals
`PaperLib.Matrix.kroneckerVec` of the `c`-th columns of `A` and `B`. -/
theorem khatriRao_mulVec_single {l m p R : Type*} [Fintype m] [DecidableEq m] [Semiring R]
    (A : Matrix l m R) (B : Matrix p m R) (c : m) :
    khatriRao A B *ᵥ Pi.single c (1 : R) = kroneckerVec (fun i ↦ A i c) (fun j ↦ B j c) := by
  ext ⟨i, j⟩
  simp [mulVec, dotProduct, khatriRao_apply, kroneckerVec_apply, Pi.single_apply]

end KhatriRaoComplement

section KhatriRaoReindex

variable {p q n : ℕ}

/-- Flattened column-wise Khatri–Rao product `A ⊙ B : Matrix (Fin (p * q)) (Fin n) R`, obtained
by reindexing `Matrix.khatriRao A B` along `finProdFinEquiv` on rows. -/
def khatriRaoReindex {R : Type*} [Mul R]
    (A : Matrix (Fin p) (Fin n) R) (B : Matrix (Fin q) (Fin n) R) :
    Matrix (Fin (p * q)) (Fin n) R :=
  Matrix.reindex finProdFinEquiv (Equiv.refl _) (khatriRao A B)

/-- Definitional expansion of `PaperLib.Matrix.khatriRaoReindex`. -/
theorem khatriRaoReindex_def {R : Type*} [Mul R]
    (A : Matrix (Fin p) (Fin n) R) (B : Matrix (Fin q) (Fin n) R) :
    khatriRaoReindex A B = Matrix.reindex finProdFinEquiv (Equiv.refl _) (khatriRao A B) := by
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.khatriRaoReindex A B` via `Fin.divNat` and
`Fin.modNat`. -/
@[simp, grind =]
theorem khatriRaoReindex_apply {R : Type*} [Mul R]
    (A : Matrix (Fin p) (Fin n) R) (B : Matrix (Fin q) (Fin n) R)
    (r : Fin (p * q)) (c : Fin n) :
    khatriRaoReindex A B r c = A r.divNat c * B r.modNat c := by rfl

/-- Evaluating `PaperLib.Matrix.khatriRaoReindex A B` at a `finProdFinEquiv` row pair `(i, j)`. -/
@[grind =]
theorem khatriRaoReindex_apply_finProdFinEquiv {R : Type*} [Mul R]
    (A : Matrix (Fin p) (Fin n) R) (B : Matrix (Fin q) (Fin n) R)
    (i : Fin p) (j : Fin q) (c : Fin n) :
    khatriRaoReindex A B (finProdFinEquiv (i, j)) c = A i c * B j c := by
  rw [khatriRaoReindex_apply, divNat_finProdFinEquiv, modNat_finProdFinEquiv]

/-- Column extraction: `khatriRaoReindex A B *ᵥ Pi.single c 1` equals `vecKronecker` of the
`c`-th columns of `A` and `B`. -/
theorem khatriRaoReindex_mulVec_single {R : Type*} [Semiring R]
    (A : Matrix (Fin p) (Fin n) R) (B : Matrix (Fin q) (Fin n) R) (c : Fin n) :
    khatriRaoReindex A B *ᵥ Pi.single c (1 : R) =
      vecKronecker (fun i ↦ A i c) (fun j ↦ B j c) := by
  ext r
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective r
  rw [mulVec, dotProduct, vecKronecker_finProdFinEquiv, Finset.sum_eq_single c]
  · rw [khatriRaoReindex_apply_finProdFinEquiv]
    simp
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

@[simp, grind =]
theorem khatriRaoReindex_zero_left {R : Type*} [MulZeroClass R]
    (B : Matrix (Fin q) (Fin n) R) :
    khatriRaoReindex (0 : Matrix (Fin p) (Fin n) R) B = 0 := by
  ext r c; simp

@[simp, grind =]
theorem khatriRaoReindex_zero_right {R : Type*} [MulZeroClass R]
    (A : Matrix (Fin p) (Fin n) R) :
    khatriRaoReindex A (0 : Matrix (Fin q) (Fin n) R) = 0 := by
  ext r c; simp

/-- Left additivity of `PaperLib.Matrix.khatriRaoReindex`. -/
theorem khatriRaoReindex_add_left {R : Type*} [Distrib R]
    (A₁ A₂ : Matrix (Fin p) (Fin n) R) (B : Matrix (Fin q) (Fin n) R) :
    khatriRaoReindex (A₁ + A₂) B = khatriRaoReindex A₁ B + khatriRaoReindex A₂ B := by
  ext r c; simp [add_mul]

/-- Right additivity of `PaperLib.Matrix.khatriRaoReindex`. -/
theorem khatriRaoReindex_add_right {R : Type*} [Distrib R]
    (A : Matrix (Fin p) (Fin n) R) (B₁ B₂ : Matrix (Fin q) (Fin n) R) :
    khatriRaoReindex A (B₁ + B₂) = khatriRaoReindex A B₁ + khatriRaoReindex A B₂ := by
  ext r c; simp [mul_add]

/-- Left scalar homogeneity of `PaperLib.Matrix.khatriRaoReindex`. -/
theorem khatriRaoReindex_smul_left {S R : Type*} [Mul R] [SMul S R] [IsScalarTower S R R]
    (s : S) (A : Matrix (Fin p) (Fin n) R) (B : Matrix (Fin q) (Fin n) R) :
    khatriRaoReindex (s • A) B = s • khatriRaoReindex A B := by
  ext r c; simp [smul_mul_assoc]

/-- Right scalar homogeneity of `PaperLib.Matrix.khatriRaoReindex`. -/
theorem khatriRaoReindex_smul_right {S R : Type*} [Mul R] [SMul S R] [SMulCommClass S R R]
    (s : S) (A : Matrix (Fin p) (Fin n) R) (B : Matrix (Fin q) (Fin n) R) :
    khatriRaoReindex A (s • B) = s • khatriRaoReindex A B := by
  ext r c; simp [mul_smul_comm]

/-- Reindexed Kronecker–Khatri–Rao mixed-product law:
`(M₁ ⊗ₗ M₂) * (A ⊙ B) = (M₁ * A) ⊙ (M₂ * B)` over any commutative semiring `R`. -/
theorem kroneckerReindex_mul_khatriRaoReindex {m₁ m₂ k : ℕ} {R : Type*} [CommSemiring R]
    (M₁ : Matrix (Fin m₁) (Fin p) R) (M₂ : Matrix (Fin m₂) (Fin q) R)
    (A : Matrix (Fin p) (Fin k) R) (B : Matrix (Fin q) (Fin k) R) :
    kroneckerReindex M₁ M₂ * khatriRaoReindex A B = khatriRaoReindex (M₁ * A) (M₂ * B) := by
  ext r c
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective r
  rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, khatriRaoReindex_apply_finProdFinEquiv]
  simp only [kroneckerReindex_apply_finProdFinEquiv, khatriRaoReindex_apply_finProdFinEquiv,
    Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ mul_mul_mul_comm ..

/-- Bilinear Gram–Hadamard identity for `PaperLib.Matrix.khatriRaoReindex`:
`(A₁ ⊙ B₁)ᵀ * (A₂ ⊙ B₂)` equals the entrywise product of `A₁ᵀ * A₂` and `B₁ᵀ * B₂`. -/
theorem transpose_khatriRaoReindex_mul_khatriRaoReindex_of {l : ℕ} {R : Type*} [CommSemiring R]
    (A₁ : Matrix (Fin p) (Fin n) R) (B₁ : Matrix (Fin q) (Fin n) R)
    (A₂ : Matrix (Fin p) (Fin l) R) (B₂ : Matrix (Fin q) (Fin l) R) :
    (khatriRaoReindex A₁ B₁)ᵀ * khatriRaoReindex A₂ B₂ =
      Matrix.of fun i j ↦ (A₁ᵀ * A₂) i j * (B₁ᵀ * B₂) i j := by
  ext i j
  rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv]
  simp only [transpose_apply, khatriRaoReindex_apply_finProdFinEquiv, of_apply,
    Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ mul_mul_mul_comm ..

/-- Khatri–Rao product of two column matrices `stpColMat x` and `stpColMat y` equals
`stpColMat (vecKronecker x y)`. -/
theorem khatriRaoReindex_stpColMat {R : Type*} [Mul R] (x : Fin p → R) (y : Fin q → R) :
    khatriRaoReindex (stpColMat x) (stpColMat y) = stpColMat (vecKronecker x y) := by
  ext r c
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective r
  rw [khatriRaoReindex_apply_finProdFinEquiv, stpColMat_apply, stpColMat_apply, stpColMat_apply,
    vecKronecker_finProdFinEquiv]

end KhatriRaoReindex

section IteratedKhatriRao

variable {d n : ℕ} {p : Fin d → ℕ} {R : Type*} [CommSemiring R]

/-- Iterated row-major Khatri–Rao product of `A : (s : Fin d) → Matrix (Fin (p s)) (Fin n) R`,
whose `c`-th column is `iteratedSemiTensorVec (fun s i ↦ A s i c)`. -/
def iteratedKhatriRao (A : (s : Fin d) → Matrix (Fin (p s)) (Fin n) R) :
    Matrix (Fin (∏ s, p s)) (Fin n) R :=
  Matrix.of fun r c ↦ iteratedSemiTensorVec (fun s i ↦ A s i c) r

/-- Definitional expansion of `PaperLib.Matrix.iteratedKhatriRao`. -/
theorem iteratedKhatriRao_def (A : (s : Fin d) → Matrix (Fin (p s)) (Fin n) R) :
    iteratedKhatriRao A =
      Matrix.of fun r c ↦ iteratedSemiTensorVec (fun s i ↦ A s i c) r := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.iteratedKhatriRao A` via
`(lexMultiIndexEquiv p).symm`. -/
@[simp, grind =]
theorem iteratedKhatriRao_apply (A : (s : Fin d) → Matrix (Fin (p s)) (Fin n) R)
    (r : Fin (∏ s, p s)) (c : Fin n) :
    iteratedKhatriRao A r c = ∏ s : Fin d, A s ((lexMultiIndexEquiv p).symm r s) c := by
  rw [iteratedKhatriRao_def, of_apply, iteratedSemiTensorVec_apply]

/-- Evaluating `PaperLib.Matrix.iteratedKhatriRao A` at a lexicographically encoded row index. -/
@[grind =]
theorem iteratedKhatriRao_apply_lex (A : (s : Fin d) → Matrix (Fin (p s)) (Fin n) R)
    (i : (s : Fin d) → Fin (p s)) (c : Fin n) :
    iteratedKhatriRao A (lexMultiIndexEquiv p i) c = ∏ s : Fin d, A s (i s) c := by simp

/-- Column `c` of `PaperLib.Matrix.iteratedKhatriRao A` equals
`iteratedSemiTensorVec (fun s i ↦ A s i c)`. -/
theorem iteratedKhatriRao_col_eq (A : (s : Fin d) → Matrix (Fin (p s)) (Fin n) R) (c : Fin n) :
    (fun r ↦ iteratedKhatriRao A r c) = iteratedSemiTensorVec (fun s i ↦ A s i c) := by
  ext r; simp

/-- Bridge identifying `PaperLib.Matrix.iteratedKhatriRao A` as a row reindexing of
`Matrix.piKhatriRao A` along `PaperLib.Matrix.lexMultiIndexEquiv p`. -/
theorem iteratedKhatriRao_eq_reindex_piKhatriRao
    (A : (s : Fin d) → Matrix (Fin (p s)) (Fin n) R) :
    iteratedKhatriRao A = Matrix.reindex (lexMultiIndexEquiv p) (Equiv.refl _) (piKhatriRao A) := by
  ext r c
  rw [iteratedKhatriRao_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rfl

/-- Right action of `PaperLib.Matrix.iteratedKhatriRao A` on `Pi.single c 1` extracts the `c`-th
iterated Kronecker column `iteratedSemiTensorVec (fun s i ↦ A s i c)`. -/
theorem iteratedKhatriRao_mulVec_single (A : (s : Fin d) → Matrix (Fin (p s)) (Fin n) R)
    (c : Fin n) :
    iteratedKhatriRao A *ᵥ Pi.single c (1 : R) =
      iteratedSemiTensorVec (fun s i ↦ A s i c) := by
  ext r
  simp [mulVec, dotProduct, Pi.single_apply]

/-- Modewise zero annihilation for `PaperLib.Matrix.iteratedKhatriRao`. -/
@[simp, grind =]
theorem iteratedKhatriRao_update_zero (A : (s : Fin d) → Matrix (Fin (p s)) (Fin n) R)
    (k : Fin d) :
    iteratedKhatriRao (Function.update A k 0) = 0 := by
  ext r c
  rw [iteratedKhatriRao_apply, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

/-- Modewise additivity for `PaperLib.Matrix.iteratedKhatriRao`. -/
theorem iteratedKhatriRao_update_add (A : (s : Fin d) → Matrix (Fin (p s)) (Fin n) R)
    (k : Fin d) (B C : Matrix (Fin (p k)) (Fin n) R) :
    iteratedKhatriRao (Function.update A k (B + C)) =
      iteratedKhatriRao (Function.update A k B) + iteratedKhatriRao (Function.update A k C) := by
  ext r c
  have hfn : ∀ M : Matrix (Fin (p k)) (Fin n) R,
      (fun s i ↦ Function.update A k M s i c) =
        Function.update (fun s i ↦ A s i c) k (fun i ↦ M i c) := by
    intro M; funext s i
    by_cases hs : s = k
    · subst hs; simp
    · simp [Function.update_of_ne hs]
  simp only [Matrix.add_apply, iteratedKhatriRao_def, of_apply, hfn]
  exact congrFun (iteratedSemiTensorVec_update_add (fun s i ↦ A s i c) k
    (fun i ↦ B i c) (fun i ↦ C i c)) r

/-- Modewise scalar homogeneity for `PaperLib.Matrix.iteratedKhatriRao`. -/
theorem iteratedKhatriRao_update_smul (A : (s : Fin d) → Matrix (Fin (p s)) (Fin n) R)
    (k : Fin d) (s₀ : R) (B : Matrix (Fin (p k)) (Fin n) R) :
    iteratedKhatriRao (Function.update A k (s₀ • B)) =
      s₀ • iteratedKhatriRao (Function.update A k B) := by
  ext r c
  have hfn : ∀ M : Matrix (Fin (p k)) (Fin n) R,
      (fun s i ↦ Function.update A k M s i c) =
        Function.update (fun s i ↦ A s i c) k (fun i ↦ M i c) := by
    intro M; funext s i
    by_cases hs : s = k
    · subst hs; simp
    · simp [Function.update_of_ne hs]
  simp only [Matrix.smul_apply, smul_eq_mul, iteratedKhatriRao_def, of_apply, hfn]
  exact congrFun (iteratedSemiTensorVec_update_smul (fun s i ↦ A s i c) k s₀ (fun i ↦ B i c)) r

/-- Mixed-product law: `iteratedLexKronecker M * iteratedKhatriRao A =
iteratedKhatriRao (fun s ↦ M s * A s)`. -/
theorem iteratedLexKronecker_mul_iteratedKhatriRao {m : Fin d → ℕ}
    (M : (s : Fin d) → Matrix (Fin (m s)) (Fin (p s)) R)
    (A : (s : Fin d) → Matrix (Fin (p s)) (Fin n) R) :
    iteratedLexKronecker M * iteratedKhatriRao A = iteratedKhatriRao (fun s ↦ M s * A s) := by
  ext r c
  have hmv := congrFun (iteratedLexKronecker_mulVec_iteratedSemiTensorVec M
    (fun s i ↦ A s i c)) r
  rw [Matrix.mul_apply]
  trans (iteratedLexKronecker M *ᵥ iteratedSemiTensorVec (fun s i ↦ A s i c)) r
  · rw [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← iteratedKhatriRao_col_eq A c]
  · rw [hmv, iteratedSemiTensorVec_apply, iteratedKhatriRao_apply]
    rfl

end IteratedKhatriRao

section IteratedKhatriRaoSpecial

variable {R : Type*} [CommSemiring R]

/-- At order `d = 0`, every entry of `PaperLib.Matrix.iteratedKhatriRao A` equals `1`. -/
theorem iteratedKhatriRao_zero_dim {n : ℕ} {p : Fin 0 → ℕ}
    (A : (s : Fin 0) → Matrix (Fin (p s)) (Fin n) R) (r : Fin (∏ s, p s)) (c : Fin n) :
    iteratedKhatriRao A r c = 1 := by simp

/-- Two-mode specialization of `PaperLib.Matrix.iteratedKhatriRao`, matching
`PaperLib.Matrix.khatriRaoReindex`. -/
theorem iteratedKhatriRao_fin_two {n : ℕ} {p : Fin 2 → ℕ}
    (A : (s : Fin 2) → Matrix (Fin (p s)) (Fin n) R) (r : Fin (∏ s, p s)) (c : Fin n) :
    iteratedKhatriRao A r c =
      khatriRaoReindex (A 0) (A 1) (finCongr (Fin.prod_univ_two p) r) c := by
  rw [iteratedKhatriRao_def, of_apply, iteratedSemiTensorVec_fin_two, vecKronecker_apply,
    khatriRaoReindex_apply]
  rfl

/-- Matrix-level reindexing identifying two-mode `PaperLib.Matrix.iteratedKhatriRao` with
`PaperLib.Matrix.khatriRaoReindex (A 0) (A 1)`. -/
theorem reindex_iteratedKhatriRao_fin_two {n : ℕ} {p : Fin 2 → ℕ}
    (A : (s : Fin 2) → Matrix (Fin (p s)) (Fin n) R) :
    Matrix.reindex (finCongr (Fin.prod_univ_two p)) (Equiv.refl _) (iteratedKhatriRao A) =
      khatriRaoReindex (A 0) (A 1) := by
  ext r c
  obtain ⟨r₀, rfl⟩ := (finCongr (Fin.prod_univ_two p)).surjective r
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  exact iteratedKhatriRao_fin_two A r₀ c

end IteratedKhatriRaoSpecial

/-! ### 3. Power-reduced matrices (`stpPowerReduced`, `stpPowerReducedPow`) -/

section StpPowerReduced

/-- Cheng's binary power-reducing matrix `R_k : Matrix (Fin (k * k)) (Fin k) R`, mapping each
basis vector `δ_k^c` to `δ_k^c ⊗ₗ δ_k^c`. -/
def stpPowerReduced (k : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin (k * k)) (Fin k) R :=
  Matrix.of fun r c ↦ if r = finProdFinEquiv (c, c) then 1 else 0

/-- Definitional expansion of `Matrix.stpPowerReduced`. -/
theorem stpPowerReduced_def (k : ℕ) (R : Type*) [Zero R] [One R] :
    stpPowerReduced k R = Matrix.of fun r c ↦ if r = finProdFinEquiv (c, c) then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `Matrix.stpPowerReduced k R`. -/
@[simp, grind =]
theorem stpPowerReduced_apply (k : ℕ) (R : Type*) [Zero R] [One R]
    (r : Fin (k * k)) (c : Fin k) :
    stpPowerReduced k R r c = if r = finProdFinEquiv (c, c) then 1 else 0 := by rfl

/-- Evaluating `Matrix.stpPowerReduced k R` at a `finProdFinEquiv` row pair `(i, j)`. -/
@[grind =]
theorem stpPowerReduced_apply_finProdFinEquiv (k : ℕ) (R : Type*) [Zero R] [One R]
    (i j c : Fin k) :
    stpPowerReduced k R (finProdFinEquiv (i, j)) c = if i = c ∧ j = c then 1 else 0 := by
  rw [stpPowerReduced_apply]
  by_cases hi : i = c <;> by_cases hj : j = c
  · subst hi hj; simp
  · have h1 : finProdFinEquiv (i, j) ≠ finProdFinEquiv (c, c) := fun h ↦
      hj (congrArg Prod.snd (finProdFinEquiv.injective h))
    have h2 : ¬(i = c ∧ j = c) := fun h ↦ hj h.2
    simp [h1, h2]
  · have h1 : finProdFinEquiv (i, j) ≠ finProdFinEquiv (c, c) := fun h ↦
      hi (congrArg Prod.fst (finProdFinEquiv.injective h))
    have h2 : ¬(i = c ∧ j = c) := fun h ↦ hi h.1
    simp [h1, h2]
  · have h1 : finProdFinEquiv (i, j) ≠ finProdFinEquiv (c, c) := fun h ↦
      hi (congrArg Prod.fst (finProdFinEquiv.injective h))
    have h2 : ¬(i = c ∧ j = c) := fun h ↦ hi h.1
    simp [h1, h2]

/-- Identity `R_k = I_k ⊙ I_k` expressing `Matrix.stpPowerReduced` via `Matrix.khatriRaoReindex`.
-/
theorem stpPowerReduced_eq_khatriRaoReindex_one (k : ℕ) (R : Type*) [MulZeroOneClass R] :
    stpPowerReduced k R = khatriRaoReindex (1 : Matrix (Fin k) (Fin k) R) 1 := by
  ext r c
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective r
  rw [stpPowerReduced_apply_finProdFinEquiv, khatriRaoReindex_apply_finProdFinEquiv,
    Matrix.one_apply, Matrix.one_apply]
  by_cases hi : i = c <;> by_cases hj : j = c <;> simp [hi, hj]

/-- Coordinate action of `Matrix.stpPowerReduced k R` on an arbitrary vector `x : Fin k → R`:
it embeds `x` onto the diagonal `(c, c)` and vanishes off-diagonal. -/
theorem stpPowerReduced_mulVec_apply {k : ℕ} {R : Type*} [Semiring R]
    (x : Fin k → R) (i j : Fin k) :
    (stpPowerReduced k R *ᵥ x) (finProdFinEquiv (i, j)) = if i = j then x i else 0 := by
  simp only [mulVec, dotProduct, stpPowerReduced_apply_finProdFinEquiv]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp
    · intro c _ hci; simp [hci.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · simp only [hij, ↓reduceIte]
    exact Finset.sum_eq_zero fun c _ ↦ by
      by_cases hic : i = c <;> by_cases hjc : j = c <;> simp [hic, hjc, hij] at *

/-- Characteristic basis action `R_k *ᵥ δ_k^c = δ_k^c ⊗ₗ δ_k^c`. -/
theorem stpPowerReduced_mulVec_single {k : ℕ} {R : Type*} [Semiring R] (c : Fin k) :
    stpPowerReduced k R *ᵥ Pi.single c (1 : R) =
      vecKronecker (Pi.single c (1 : R)) (Pi.single c (1 : R)) := by
  ext r
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective r
  rw [stpPowerReduced_mulVec_apply, vecKronecker_finProdFinEquiv, Pi.single_apply, Pi.single_apply]
  by_cases hij : i = j <;> by_cases hic : i = c
  · subst hij hic; simp
  · subst hij; simp [hic]
  · subst hic; simp [hij, Ne.symm hij]
  · simp [hij, hic]

/-- Left orthogonality `(R_k)ᵀ * R_k = 1` over any semiring `R`. -/
@[simp, grind =]
theorem transpose_stpPowerReduced_mul_self (k : ℕ) (R : Type*) [Semiring R] :
    (stpPowerReduced k R)ᵀ * stpPowerReduced k R = 1 := by
  ext c₁ c₂
  simp only [Matrix.mul_apply, transpose_apply, stpPowerReduced_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (finProdFinEquiv (c₁, c₁))]
  · simp [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  · intro r _ hr
    simp [hr]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Higher-order power-reducing matrices `R_k^m : Matrix (Fin (k ^ (m + 1))) (Fin k) R`, defined
recursively by `R_k^0 = I_k` and `R_k^{m+1} = (R_k^m ⊗ₗ I_k) * R_k`. -/
def stpPowerReducedPow (k : ℕ) (R : Type*) [Semiring R] :
    (m : ℕ) → Matrix (Fin (k ^ (m + 1))) (Fin k) R
  | 0 => Matrix.reindex (finCongr (pow_one k).symm) (Equiv.refl _)
      (1 : Matrix (Fin k) (Fin k) R)
  | m + 1 => Matrix.reindex (finCongr (pow_succ k (m + 1)).symm) (Equiv.refl _)
      (kroneckerReindex (stpPowerReducedPow k R m) (1 : Matrix (Fin k) (Fin k) R) *
        stpPowerReduced k R)

/-- Base case `m = 0` of `Matrix.stpPowerReducedPow`. -/
@[simp, grind =]
theorem stpPowerReducedPow_zero (k : ℕ) (R : Type*) [Semiring R] :
    stpPowerReducedPow k R 0 =
      Matrix.reindex (finCongr (pow_one k).symm) (Equiv.refl _) (1 : Matrix (Fin k) (Fin k) R) := by
  rfl

/-- Recursive step `m + 1` of `Matrix.stpPowerReducedPow`. -/
@[simp, grind =]
theorem stpPowerReducedPow_succ (k : ℕ) (R : Type*) [Semiring R] (m : ℕ) :
    stpPowerReducedPow k R (m + 1) =
      Matrix.reindex (finCongr (pow_succ k (m + 1)).symm) (Equiv.refl _)
        (kroneckerReindex (stpPowerReducedPow k R m) (1 : Matrix (Fin k) (Fin k) R) *
          stpPowerReduced k R) := by rfl

/-- Closed-form entrywise formula for `Matrix.stpPowerReducedPow k R m`: entry `(r, c)` is `1` if
`r` is the `(m + 1)`-fold constant diagonal index `(c, …, c)` under `lexMultiIndexEquiv`, and `0`
otherwise. -/
@[simp, grind =]
theorem stpPowerReducedPow_apply (k : ℕ) (R : Type*) [Semiring R] (m : ℕ)
    (r : Fin (k ^ (m + 1))) (c : Fin k) :
    stpPowerReducedPow k R m r c =
      if r = Fin.cast ((Finset.prod_const k).trans (by rw [Finset.card_fin]))
        (lexMultiIndexEquiv (fun _ : Fin (m + 1) ↦ k) (fun _ ↦ c)) then 1 else 0 := by
  induction m with
  | zero =>
    rw [stpPowerReducedPow_zero, Matrix.reindex_apply, Matrix.submatrix_apply]
    change (1 : Matrix (Fin k) (Fin k) R) (Fin.cast (pow_one k) r) c = _
    rw [Matrix.one_apply]
    have hlex : (lexMultiIndexEquiv (fun _ : Fin 1 ↦ k) (fun _ ↦ c)).val = c.val := by
      rw [lexMultiIndexEquiv_val, Fin.sum_univ_one]
      have h0 : lexStride (fun _ : Fin 1 ↦ k) 0 = 1 := lexStride_last _
      simp [h0]
    by_cases hrc : Fin.cast (pow_one k) r = c
    · have h1 : r = Fin.cast ((Finset.prod_const k).trans (by rw [Finset.card_fin]))
          (lexMultiIndexEquiv (fun _ : Fin 1 ↦ k) (fun _ ↦ c)) := by
        ext; simpa [Fin.val_cast, hlex] using congrArg Fin.val hrc
      subst h1
      have hcast : Fin.cast (pow_one k)
          (Fin.cast ((Finset.prod_const k).trans (by rw [Finset.card_fin]))
            (lexMultiIndexEquiv (fun _ : Fin 1 ↦ k) (fun _ ↦ c))) = c :=
        Fin.ext (by simpa [Fin.val_cast] using hlex)
      simp [hcast]
    · have h1 : r ≠ Fin.cast ((Finset.prod_const k).trans (by rw [Finset.card_fin]))
          (lexMultiIndexEquiv (fun _ : Fin 1 ↦ k) (fun _ ↦ c)) := fun h ↦ hrc <| by
        ext; simpa [Fin.val_cast, hlex] using congrArg Fin.val h
      simp [hrc, h1]
  | succ m ih =>
    rw [stpPowerReducedPow_succ, Matrix.reindex_apply, Matrix.submatrix_apply]
    change (kroneckerReindex (stpPowerReducedPow k R m) (1 : Matrix (Fin k) (Fin k) R) *
        stpPowerReduced k R) (Fin.cast (pow_succ k (m + 1)) r) c = _
    rw [Matrix.mul_apply, Finset.sum_eq_single (finProdFinEquiv (c, c))]
    · rw [kroneckerReindex_apply, stpPowerReduced_apply_finProdFinEquiv]
      simp only [and_self, ↓reduceIte, mul_one, divNat_finProdFinEquiv, modNat_finProdFinEquiv,
        ih, Matrix.one_apply]
      set r' : Fin (k ^ (m + 1) * k) := Fin.cast (pow_succ k (m + 1)) r
      have hcast := fin_cast_lexMultiIndex_const_succ (m := m) c
        ((Finset.prod_const k).trans (by rw [Finset.card_fin]))
        ((Finset.prod_const k).trans (by rw [Finset.card_fin]))
      by_cases hmod : r'.modNat = c
      · simp only [hmod, ↓reduceIte, mul_one]
        by_cases hdiv : r'.divNat = Fin.cast ((Finset.prod_const k).trans (by rw [Finset.card_fin]))
            (lexMultiIndexEquiv (fun _ : Fin (m + 1) ↦ k) (fun _ ↦ c))
        · have hr : r = Fin.cast ((Finset.prod_const k).trans (by rw [Finset.card_fin]))
              (lexMultiIndexEquiv (fun _ : Fin (m + 2) ↦ k) (fun _ ↦ c)) := by
            apply Fin.cast_injective (pow_succ k (m + 1))
            rw [hcast]
            change r' = _
            rw [← hdiv, ← hmod, finProdFinEquiv_divNat_modNat]
          simp [hdiv, hr]
        · have hr : r ≠ Fin.cast ((Finset.prod_const k).trans (by rw [Finset.card_fin]))
              (lexMultiIndexEquiv (fun _ : Fin (m + 2) ↦ k) (fun _ ↦ c)) := by
            intro h
            apply hdiv
            have hr' : r' = finProdFinEquiv
                (Fin.cast ((Finset.prod_const k).trans (by rw [Finset.card_fin]))
                  (lexMultiIndexEquiv (fun _ : Fin (m + 1) ↦ k) (fun _ ↦ c)), c) := by
              dsimp [r']; rw [h, hcast]
            simpa [divNat_finProdFinEquiv] using congrArg Fin.divNat hr'
          simp [hdiv, hr]
      · simp only [hmod, ↓reduceIte, mul_zero]
        have hr : r ≠ Fin.cast ((Finset.prod_const k).trans (by rw [Finset.card_fin]))
            (lexMultiIndexEquiv (fun _ : Fin (m + 2) ↦ k) (fun _ ↦ c)) := by
          intro h
          apply hmod
          have hr' : r' = finProdFinEquiv
              (Fin.cast ((Finset.prod_const k).trans (by rw [Finset.card_fin]))
                (lexMultiIndexEquiv (fun _ : Fin (m + 1) ↦ k) (fun _ ↦ c)), c) := by
            dsimp [r']; rw [h, hcast]
          simpa [modNat_finProdFinEquiv] using congrArg Fin.modNat hr'
        simp [hr]
    · intro x _ hx
      rw [stpPowerReduced_apply]
      have hne : x ≠ finProdFinEquiv (c, c) := hx
      simp [hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Evaluation of `Matrix.stpPowerReducedPow k R m` at a lexicographically encoded multi-index.
-/
@[grind =]
theorem stpPowerReducedPow_apply_lex (k : ℕ) (R : Type*) [Semiring R] (m : ℕ)
    (i : Fin (m + 1) → Fin k) (c : Fin k) :
    stpPowerReducedPow k R m (Fin.cast ((Finset.prod_const k).trans (by rw [Finset.card_fin]))
      (lexMultiIndexEquiv (fun _ : Fin (m + 1) ↦ k) i)) c =
      if i = fun _ ↦ c then 1 else 0 := by
  rw [stpPowerReducedPow_apply]
  by_cases hi : i = fun _ ↦ c
  · subst hi; simp
  · have hne : Fin.cast ((Finset.prod_const k).trans (by rw [Finset.card_fin]))
        (lexMultiIndexEquiv (fun _ : Fin (m + 1) ↦ k) i) ≠
        Fin.cast ((Finset.prod_const k).trans (by rw [Finset.card_fin]))
          (lexMultiIndexEquiv (fun _ : Fin (m + 1) ↦ k) (fun _ ↦ c)) := fun h ↦
      hi ((lexMultiIndexEquiv _).injective (Fin.cast_injective _ h))
    simp [hi, hne]

/-- First-step reduction: `stpPowerReducedPow k R 1` equals `stpPowerReduced k R` reindexed along
`k * k = k ^ 2`. -/
theorem stpPowerReducedPow_one (k : ℕ) (R : Type*) [Semiring R] :
    stpPowerReducedPow k R 1 =
      Matrix.reindex (finCongr (by ring : k * k = k ^ 2)) (Equiv.refl _)
        (stpPowerReduced k R) := by
  ext r c
  rw [stpPowerReducedPow_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  change (if r = _ then 1 else 0) = stpPowerReduced k R (Fin.cast (by ring : k ^ 2 = k * k) r) c
  rw [stpPowerReduced_apply]
  have hlex : lexMultiIndexEquiv (fun _ : Fin 2 ↦ k) (fun _ ↦ c) =
      finCongr (Fin.prod_univ_two (fun _ : Fin 2 ↦ k)).symm (finProdFinEquiv (c, c)) :=
    lexMultiIndexEquiv_fin_two _ _
  by_cases hr : Fin.cast (by ring : k ^ 2 = k * k) r = finProdFinEquiv (c, c)
  · have hr' : r = Fin.cast ((Finset.prod_const k).trans (by rw [Finset.card_fin]))
        (lexMultiIndexEquiv (fun _ : Fin 2 ↦ k) (fun _ ↦ c)) := by
      ext; simpa [Fin.val_cast, hlex] using congrArg Fin.val hr
    subst hr'
    have hcast : Fin.cast (by ring : k ^ 2 = k * k)
        (Fin.cast ((Finset.prod_const k).trans (by rw [Finset.card_fin]))
          (lexMultiIndexEquiv (fun _ : Fin 2 ↦ k) (fun _ ↦ c))) = finProdFinEquiv (c, c) :=
      Fin.ext (by simpa [Fin.val_cast] using congrArg Fin.val hlex)
    simp [hcast]
  · have hr' : r ≠ Fin.cast ((Finset.prod_const k).trans (by rw [Finset.card_fin]))
        (lexMultiIndexEquiv (fun _ : Fin 2 ↦ k) (fun _ ↦ c)) := fun h ↦ hr <| by
      ext; simpa [Fin.val_cast, hlex] using congrArg Fin.val h
    simp [hr, hr']

/-- Basis action of `Matrix.stpPowerReducedPow k R m` on `Pi.single c 1` produces the
basis vector at the constant multi-index `(c, …, c)`. -/
theorem stpPowerReducedPow_mulVec_single_eq_single {k : ℕ} {R : Type*} [Semiring R]
    (m : ℕ) (c : Fin k) :
    stpPowerReducedPow k R m *ᵥ Pi.single c (1 : R) =
      Pi.single (Fin.cast ((Finset.prod_const k).trans (by rw [Finset.card_fin]))
        (lexMultiIndexEquiv (fun _ : Fin (m + 1) ↦ k) (fun _ ↦ c))) (1 : R) := by
  ext r
  simp [mulVec, dotProduct, Pi.single_apply, eq_comm]

/-- Characteristic `(m + 1)`-fold STP power action over any commutative semiring `R`:
`R_k^m *ᵥ δ_k^c = (δ_k^c)^{⊗ (m + 1)}`. -/
theorem stpPowerReducedPow_mulVec_single {k : ℕ} {R : Type*} [CommSemiring R]
    (m : ℕ) (c : Fin k) :
    stpPowerReducedPow k R m *ᵥ Pi.single c (1 : R) =
      iteratedSemiTensorVec (fun _ : Fin (m + 1) ↦ Pi.single c (1 : R)) ∘
        Fin.cast ((Finset.prod_const k).trans (by rw [Finset.card_fin])).symm := by
  rw [stpPowerReducedPow_mulVec_single_eq_single]
  ext r
  rw [Function.comp_apply, iteratedSemiTensorVec_apply, Pi.single_apply]
  by_cases hrc : r = Fin.cast ((Finset.prod_const k).trans (by rw [Finset.card_fin]))
      (lexMultiIndexEquiv (fun _ : Fin (m + 1) ↦ k) (fun _ ↦ c))
  · subst hrc
    simp
  · have hne : (lexMultiIndexEquiv (fun _ : Fin (m + 1) ↦ k)).symm
        (Fin.cast ((Finset.prod_const k).trans (by rw [Finset.card_fin])).symm r) ≠
        fun _ ↦ c := by
      intro heq
      apply hrc
      have heq' := congrArg (lexMultiIndexEquiv (fun _ : Fin (m + 1) ↦ k)) heq
      rw [Equiv.apply_symm_apply] at heq'
      exact Fin.ext (by simpa [Fin.val_cast] using congrArg Fin.val heq')
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hne
    have hzero : (Pi.single c (1 : R) : Fin k → R)
        ((lexMultiIndexEquiv (fun _ : Fin (m + 1) ↦ k)).symm
          (Fin.cast ((Finset.prod_const k).trans (by rw [Finset.card_fin])).symm r) s) = 0 := by
      simp [hs]
    have hprod : ∏ t : Fin (m + 1),
        (Pi.single c (1 : R) : Fin k → R) ((lexMultiIndexEquiv (fun _ : Fin (m + 1) ↦ k)).symm
          (Fin.cast ((Finset.prod_const k).trans (by rw [Finset.card_fin])).symm r) t) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ s) hzero
    simp [hrc, hprod]

/-- Left orthogonality `(R_k^m)ᵀ * R_k^m = 1` over any semiring `R`. -/
@[simp, grind =]
theorem transpose_stpPowerReducedPow_mul_self (k : ℕ) (R : Type*) [Semiring R] (m : ℕ) :
    (stpPowerReducedPow k R m)ᵀ * stpPowerReducedPow k R m = 1 := by
  ext c₁ c₂
  simp only [Matrix.mul_apply, transpose_apply, stpPowerReducedPow_apply, Matrix.one_apply]
  let idx : Fin k → Fin (k ^ (m + 1)) := fun c ↦
    Fin.cast ((Finset.prod_const k).trans (by rw [Finset.card_fin]))
      (lexMultiIndexEquiv (fun _ : Fin (m + 1) ↦ k) (fun _ ↦ c))
  rw [Finset.sum_eq_single (idx c₁)]
  · have hinj : idx c₁ = idx c₂ ↔ c₁ = c₂ := by
      refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
      have h' := (lexMultiIndexEquiv (fun _ : Fin (m + 1) ↦ k)).injective (Fin.cast_injective _ h)
      exact congrFun h' 0
    by_cases hc : c₁ = c₂
    · subst hc; simp [idx]
    · have hne : idx c₁ ≠ idx c₂ := fun h ↦ hc (hinj.mp h)
      simp [idx, hc, hne]
  · intro r _ hr
    simp [idx, hr]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Semi-tensor bridge (`k ≠ 0`): `R_k^{m+1}` equals the left semi-tensor product
`(R_k^m ⊗ₗ I_k) ⋉ R_k`. -/
theorem stpPowerReducedPow_succ_eq_semiTensor {k : ℕ} (hk : k ≠ 0) (R : Type*) [Semiring R]
    (m : ℕ) :
    stpPowerReducedPow k R (m + 1) =
      Matrix.reindex
        (finCongr (by rw [Nat.lcm_self, Nat.div_self (Nat.pos_of_ne_zero (mul_ne_zero hk hk)),
          mul_one, ← pow_succ]))
        (finCongr (by rw [Nat.lcm_self, Nat.div_self (Nat.pos_of_ne_zero (mul_ne_zero hk hk)),
          mul_one]))
        (semiTensor (kroneckerReindex (stpPowerReducedPow k R m) (1 : Matrix (Fin k) (Fin k) R))
          (stpPowerReduced k R)) := by
  have hk2 : k * k ≠ 0 := mul_ne_zero hk hk
  have h := semiTensor_eq_mul hk2
    (kroneckerReindex (stpPowerReducedPow k R m) (1 : Matrix (Fin k) (Fin k) R))
    (stpPowerReduced k R)
  rw [stpPowerReducedPow_succ]
  ext r c
  have h1 := congrFun (congrFun h (Fin.cast (pow_succ k (m + 1)) r)) c
  rw [Matrix.reindex_apply, Matrix.submatrix_apply] at h1
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  change (kroneckerReindex (stpPowerReducedPow k R m) (1 : Matrix (Fin k) (Fin k) R) *
      stpPowerReduced k R) (Fin.cast (pow_succ k (m + 1)) r) c =
    semiTensor (kroneckerReindex (stpPowerReducedPow k R m) (1 : Matrix (Fin k) (Fin k) R))
      (stpPowerReduced k R) ((finCongr _).symm r) ((finCongr _).symm c)
  rw [← h1]
  rfl

end StpPowerReduced

end PaperLib.Matrix
