module

public import PaperLib.Analysis.OperatorSpace.Defs
public import Mathlib.Algebra.Polynomial.Degree.Units
public import Mathlib.Data.Matrix.Composition

/-!
# Matrix Polynomials, Linear Pencils, and Block Spectral Operator Norm Bounds

This module develops the foundational algebraic calculus for grade-$d$ matrix polynomials
$P(\lambda) = \sum_{k=0}^d \lambda^k P_k$ and $dn \times dn$ linear matrix pencils
$L(\lambda) = \lambda X + Y$, together with a block spectral operator norm (`Matrix.l2OpNorm`)
toolkit on `Fin d × Fin n` over `RCLike` fields (`ℝ` and `ℂ`):

1. **Grade-$d$ matrix polynomials and linear pencils**: evaluation `MatrixPolynomial.eval`,
   polynomial-matrix embedding `MatrixPolynomial.toPolyMatrix`, grade-$d$ reversal
   `MatrixPolynomial.rev`, simultaneous scalar/variable scaling `MatrixPolynomial.scale`, and
   linear pencil evaluation/embedding `MatrixPolynomial.pencilEval` and
   `MatrixPolynomial.pencilToPolyMatrix`.
2. **Block `Matrix.l2OpNorm` toolkit on `Fin d × Fin n`**: Euclidean block extraction
   `MatrixPolynomial.blockVec`, canonical block column/row selectors
   `MatrixPolynomial.blockColSelector` and `MatrixPolynomial.blockRowSelector`, block-row and
   block-column operator norm bounds (`MatrixPolynomial.l2OpNorm_rowBlocks_le`,
   `MatrixPolynomial.l2OpNorm_colBlocks_le`), partial-bijection block matrix bounds
   (`MatrixPolynomial.l2OpNorm_comp_le_of_unique_block_per_row_col`), and single-block-row bounds
   (`MatrixPolynomial.l2OpNorm_comp_singleRow_le`).

## Main declarations

- `MatrixPolynomial.eval`, `MatrixPolynomial.toPolyMatrix`,
  `MatrixPolynomial.toPolyMatrix_map_eval`, `MatrixPolynomial.rev`, `MatrixPolynomial.rev_rev`,
  `MatrixPolynomial.eval_rev`, `MatrixPolynomial.scale`, `MatrixPolynomial.eval_scale`,
  `MatrixPolynomial.pencilEval`, `MatrixPolynomial.pencilToPolyMatrix`,
  `MatrixPolynomial.pencilToPolyMatrix_map_eval`.
- `MatrixPolynomial.blockVec`, `MatrixPolynomial.norm_sq_eq_sum_blockVec`,
  `MatrixPolynomial.norm_blockVec_le`, `MatrixPolynomial.blockColSelector`,
  `MatrixPolynomial.blockRowSelector`,
  `MatrixPolynomial.blockRowSelector_mul_blockColSelector_self`,
  `MatrixPolynomial.toEuclideanRectCLM_blockRowSelector`,
  `MatrixPolynomial.l2OpNorm_blockColSelector_le_one`,
  `MatrixPolynomial.l2OpNorm_blockRowSelector_le_one`, `MatrixPolynomial.norm_toEuclideanLin_le`,
  `MatrixPolynomial.l2OpNorm_rowBlocks_le`, `MatrixPolynomial.l2OpNorm_colBlocks_le`,
  `MatrixPolynomial.l2OpNorm_comp_le_of_unique_block_per_row_col`,
  `MatrixPolynomial.l2OpNorm_comp_singleRow_le`.

## References

* Javier Pérez, *Scaled Companion Linearizations for Coefficientwise Backward Stability*,
  arXiv:2610.20285 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial Matrix

namespace MatrixPolynomial

/-! ### Grade-$d$ matrix polynomials and linear pencils -/

section PolyRev
variable {R : Type*} {d n : ℕ}

/-- Grade-`d` reversal $(\mathrm{rev}_d P)_k = P_{d - k}$ of a matrix polynomial `P`. -/
def rev (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R) :
    Fin (d + 1) → Matrix (Fin n) (Fin n) R :=
  fun k ↦ P k.rev

/-- Definitional expansion of `MatrixPolynomial.rev`. -/
theorem rev_def (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R) :
    rev P = fun k ↦ P k.rev := rfl

@[simp] theorem rev_apply (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R) (k : Fin (d + 1)) :
    rev P k = P k.rev := rfl

/-- Reversal is an involution: `rev (rev P) = P`. -/
@[simp] theorem rev_rev (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R) :
    rev (rev P) = P := by
  funext k; simp [rev]

end PolyRev

section PolyAlgebra
variable {R : Type*} [CommRing R] {d n : ℕ}

/-- Evaluate a grade-`d` matrix polynomial `P : Fin (d + 1) → Matrix (Fin n) (Fin n) R` at
`z : R`, yielding $\sum_{k=0}^d z^k P_k$. -/
def eval (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R) (z : R) : Matrix (Fin n) (Fin n) R :=
  ∑ k : Fin (d + 1), z ^ k.val • P k

/-- Definitional expansion of `MatrixPolynomial.eval`. -/
theorem eval_def (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R) (z : R) :
    eval P z = ∑ k : Fin (d + 1), z ^ k.val • P k := rfl

@[simp] theorem eval_zero (z : R) :
    eval (0 : Fin (d + 1) → Matrix (Fin n) (Fin n) R) z = 0 := by
  simp [eval]

@[simp] theorem eval_add (P Q : Fin (d + 1) → Matrix (Fin n) (Fin n) R) (z : R) :
    eval (P + Q) z = eval P z + eval Q z := by
  simp [eval, Finset.sum_add_distrib]

@[simp] theorem eval_smul (c : R) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R) (z : R) :
    eval (c • P) z = c • eval P z := by
  ext i j
  simp only [eval, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Polynomial matrix $\sum_{k=0}^d X^k P_k \in M_n(R[X])$ associated to a grade-`d` matrix
polynomial `P`. -/
noncomputable def toPolyMatrix (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R[X] :=
  ∑ k : Fin (d + 1), (Polynomial.X : R[X]) ^ k.val • (P k).map Polynomial.C

/-- Definitional expansion of `MatrixPolynomial.toPolyMatrix`. -/
theorem toPolyMatrix_def (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R) :
    toPolyMatrix P =
        ∑ k : Fin (d + 1), (Polynomial.X : R[X]) ^ k.val • (P k).map Polynomial.C := rfl

/-- Entrywise polynomial evaluation of `toPolyMatrix P` at `z` recovers `eval P z`. -/
@[simp] theorem toPolyMatrix_map_eval (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R) (z : R) :
    (toPolyMatrix P).map (Polynomial.eval z) = eval P z := by
  ext i j
  change Polynomial.evalRingHom z (toPolyMatrix P i j) = eval P z i j
  simp only [toPolyMatrix, eval, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X,
    Polynomial.eval_C]

/-- Simultaneous scalar and variable scaling $(S_{\delta, \gamma} P)_k = \delta \gamma^k P_k$
representing $\delta P(\gamma \lambda)$. -/
def scale (δ γ : R) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R) :
    Fin (d + 1) → Matrix (Fin n) (Fin n) R :=
  fun k ↦ (δ * γ ^ k.val) • P k

/-- Definitional expansion of `MatrixPolynomial.scale`. -/
theorem scale_def (δ γ : R) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R) :
    scale δ γ P = fun k ↦ (δ * γ ^ k.val) • P k := rfl

@[simp] theorem scale_apply (δ γ : R) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R)
    (k : Fin (d + 1)) :
    scale δ γ P k = (δ * γ ^ k.val) • P k := rfl

/-- Evaluation of `scale δ γ P` at `z` equals `δ • eval P (γ * z)`. -/
@[simp] theorem eval_scale (δ γ : R) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R) (z : R) :
    eval (scale δ γ P) z = δ • eval P (γ * z) := by
  ext i j
  simp only [eval, scale, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_pow]; ring

/-- Evaluate a linear matrix pencil `L(z) = z • X + Y`. -/
def pencilEval {m : Type*} (X Y : Matrix m m R) (z : R) : Matrix m m R :=
  z • X + Y

/-- Definitional expansion of `MatrixPolynomial.pencilEval`. -/
theorem pencilEval_def {m : Type*} (X Y : Matrix m m R) (z : R) :
    pencilEval X Y z = z • X + Y := rfl

/-- Polynomial matrix $X \cdot \lambda + Y \in M_m(R[\lambda])$ associated to a linear pencil. -/
noncomputable def pencilToPolyMatrix {m : Type*} (X Y : Matrix m m R) : Matrix m m R[X] :=
  (Polynomial.X : R[X]) • X.map Polynomial.C + Y.map Polynomial.C

/-- Definitional expansion of `MatrixPolynomial.pencilToPolyMatrix`. -/
theorem pencilToPolyMatrix_def {m : Type*} (X Y : Matrix m m R) :
    pencilToPolyMatrix X Y = (Polynomial.X : R[X]) • X.map Polynomial.C + Y.map Polynomial.C := rfl

/-- Entrywise evaluation of `pencilToPolyMatrix X Y` at `z` equals `pencilEval X Y z`. -/
@[simp] theorem pencilToPolyMatrix_map_eval {m : Type*} (X Y : Matrix m m R) (z : R) :
    (pencilToPolyMatrix X Y).map (Polynomial.eval z) = pencilEval X Y z := by
  ext i j
  simp only [pencilToPolyMatrix, pencilEval, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]

end PolyAlgebra

section PolyField
variable {K : Type*} [Field K] {d n : ℕ}

/-- Over a field `K`, for `z ≠ 0`, `eval (rev P) z = z ^ d • eval P z⁻¹`. -/
theorem eval_rev (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) {z : K} (hz : z ≠ 0) :
    eval (rev P) z = z ^ d • eval P z⁻¹ := by
  ext i j
  simp only [eval, rev, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine (Equiv.sum_comp Fin.revPerm fun k : Fin (d + 1) ↦ z ^ k.val * P k.rev i j).symm.trans ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
  have hk : k.val ≤ d := Nat.lt_succ_iff.mp k.isLt
  have hsub : d + 1 - (k.val + 1) = d - k.val := by omega
  rw [hsub]
  have hpow : z ^ (d - k.val) = z ^ d * (z⁻¹) ^ k.val := by
    rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero k.val hz), ← pow_add, Nat.sub_add_cancel hk]
  rw [hpow]; ring

end PolyField

/-! ### Block `Matrix.l2OpNorm` toolkit on `Fin d × Fin n` -/

section BlockVecBasic
variable {𝕜 : Type*} {d n : ℕ}

/-- The `a`-th length-`n` Euclidean block slice of `z : EuclideanSpace 𝕜 (Fin d × Fin n)`. -/
def blockVec (z : EuclideanSpace 𝕜 (Fin d × Fin n)) (a : Fin d) : EuclideanSpace 𝕜 (Fin n) :=
  WithLp.toLp 2 (fun i ↦ z.ofLp (a, i))

/-- Definitional expansion of `MatrixPolynomial.blockVec`. -/
theorem blockVec_def (z : EuclideanSpace 𝕜 (Fin d × Fin n)) (a : Fin d) :
    blockVec z a = WithLp.toLp 2 (fun i ↦ z.ofLp (a, i)) := rfl

@[simp] theorem blockVec_ofLp (z : EuclideanSpace 𝕜 (Fin d × Fin n)) (a : Fin d) (i : Fin n) :
    (blockVec z a).ofLp i = z.ofLp (a, i) := rfl

end BlockVecBasic

section BlockL2OpNorm
variable {𝕜 : Type*} [RCLike 𝕜] {d n : ℕ}

/-- Pythagorean decomposition `‖z‖ ^ 2 = ∑ a, ‖blockVec z a‖ ^ 2`. -/
theorem norm_sq_eq_sum_blockVec (z : EuclideanSpace 𝕜 (Fin d × Fin n)) :
    ‖z‖ ^ 2 = ∑ a : Fin d, ‖blockVec z a‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, blockVec_ofLp]

/-- Each block slice has Euclidean norm at most `‖z‖`. -/
theorem norm_blockVec_le (z : EuclideanSpace 𝕜 (Fin d × Fin n)) (a : Fin d) :
    ‖blockVec z a‖ ≤ ‖z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_sum_blockVec]
  exact Finset.single_le_sum (fun b _ ↦ sq_nonneg ‖blockVec z b‖) (Finset.mem_univ a)

/-- Canonical block column selector $e_a \otimes I_n \in M_{dn \times n}(\mathbb{K})$. -/
def blockColSelector (a : Fin d) : Matrix (Fin d × Fin n) (Fin n) 𝕜 :=
  Matrix.of fun p j ↦ if p.1 = a ∧ p.2 = j then 1 else 0

/-- Definitional expansion of `MatrixPolynomial.blockColSelector`. -/
theorem blockColSelector_def (a : Fin d) :
    blockColSelector (𝕜 := 𝕜) (n := n) a =
      Matrix.of fun p j ↦ if p.1 = a ∧ p.2 = j then 1 else 0 := rfl

@[simp] theorem blockColSelector_apply (a : Fin d) (p : Fin d × Fin n) (j : Fin n) :
    blockColSelector (𝕜 := 𝕜) a p j = if p.1 = a ∧ p.2 = j then 1 else 0 := rfl

/-- Canonical block row selector $e_a^* \otimes I_n \in M_{n \times dn}(\mathbb{K})$. -/
def blockRowSelector (a : Fin d) : Matrix (Fin n) (Fin d × Fin n) 𝕜 :=
  (blockColSelector a)ᴴ

/-- Definitional expansion of `MatrixPolynomial.blockRowSelector`. -/
theorem blockRowSelector_def (a : Fin d) :
    blockRowSelector (𝕜 := 𝕜) (n := n) a = (blockColSelector a)ᴴ := rfl

@[simp] theorem blockRowSelector_apply (a : Fin d) (i : Fin n) (p : Fin d × Fin n) :
    blockRowSelector (𝕜 := 𝕜) a i p = if p.1 = a ∧ p.2 = i then 1 else 0 := by
  simp only [blockRowSelector, Matrix.conjTranspose_apply, blockColSelector_apply]
  split_ifs <;> simp

/-- Orthogonality of block selectors: `(blockRowSelector a) * (blockColSelector a) = 1`. -/
@[simp] theorem blockRowSelector_mul_blockColSelector_self (a : Fin d) :
    blockRowSelector (𝕜 := 𝕜) (n := n) a * blockColSelector (𝕜 := 𝕜) (n := n) a =
      (1 : Matrix (Fin n) (Fin n) 𝕜) := by
  ext i j
  simp only [Matrix.mul_apply, blockRowSelector_apply, blockColSelector_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single i]
    · by_cases hij : i = j <;> simp [hij]
    · intro k _ hki; simp [hki]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · intro b _ hba; simp [hba]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

/-- `blockRowSelector a` acts on `EuclideanSpace 𝕜 (Fin d × Fin n)` by extracting `blockVec z a`. -/
@[simp] theorem toEuclideanRectCLM_blockRowSelector (a : Fin d)
    (z : EuclideanSpace 𝕜 (Fin d × Fin n)) :
    (blockRowSelector a).toEuclideanLin z = blockVec z a := by
  apply WithLp.ofLp_injective 2
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, blockRowSelector_apply,
    Fintype.sum_prod_type, blockVec_ofLp, WithLp.ofLp_toLp]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · intro b _ hba; simp [hba]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

/-- Every block column selector is a contraction (`l2OpNorm ≤ 1`). -/
theorem l2OpNorm_blockColSelector_le_one (a : Fin d) :
    Matrix.l2OpNorm (blockColSelector (𝕜 := 𝕜) (n := n) a) ≤ 1 :=
  Matrix.l2OpNorm_le_one_of_conjTranspose_mul_self
    (blockRowSelector_mul_blockColSelector_self (𝕜 := 𝕜) (n := n) a)

/-- Every block row selector is a contraction (`l2OpNorm ≤ 1`). -/
theorem l2OpNorm_blockRowSelector_le_one (a : Fin d) :
    Matrix.l2OpNorm (blockRowSelector (𝕜 := 𝕜) (n := n) a) ≤ 1 := by
  rw [blockRowSelector_def, Matrix.l2OpNorm_conjTranspose]
  exact l2OpNorm_blockColSelector_le_one a

/-- Operator-norm bound on `Matrix.toEuclideanLin` using `Matrix.l2OpNorm`. -/
theorem norm_toEuclideanLin_le {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (A : Matrix p q 𝕜) (x : EuclideanSpace 𝕜 q) :
    ‖A.toEuclideanLin x‖ ≤ Matrix.l2OpNorm A * ‖x‖ := by
  rw [Matrix.l2OpNorm_def]
  exact (Matrix.toEuclideanRectCLM A).le_opNorm x

/-- Block-row spectral operator norm bound: for $G = [G_0 \mid \cdots \mid G_{d-1}]$,
$\|G\|_2 \le \bigl(\sum_{a=0}^{d-1} \|G_a\|_2^2\bigr)^{1/2}$. -/
theorem l2OpNorm_rowBlocks_le (G : Matrix (Fin n) (Fin d × Fin n) 𝕜) :
    Matrix.l2OpNorm G ≤
      Real.sqrt (∑ a : Fin d, (Matrix.l2OpNorm (G.submatrix id (fun j ↦ (a, j)))) ^ 2) := by
  rw [Matrix.l2OpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound (Matrix.toEuclideanRectCLM G)
    (Real.sqrt_nonneg _) fun z ↦ ?_
  have hsum : (Matrix.toEuclideanRectCLM G) z =
      ∑ a : Fin d, (G.submatrix id (fun j ↦ (a, j))).toEuclideanLin (blockVec z a) := by
    apply WithLp.ofLp_injective 2
    ext i
    change (G *ᵥ z.ofLp) i = (∑ a : Fin d,
      (G.submatrix id (fun j ↦ (a, j))).toEuclideanLin (blockVec z a)).ofLp i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, WithLp.ofLp_sum,
      Finset.sum_apply, Matrix.toLpLin_apply, Matrix.submatrix_apply, id_eq, blockVec_ofLp]
  rw [hsum]
  have htri : ‖∑ a : Fin d, (G.submatrix id (fun j ↦ (a, j))).toEuclideanLin (blockVec z a)‖ ≤
      ∑ a : Fin d, Matrix.l2OpNorm (G.submatrix id (fun j ↦ (a, j))) * ‖blockVec z a‖ :=
    (norm_sum_le _ _).trans <|
      Finset.sum_le_sum fun a _ ↦ norm_toEuclideanLin_le _ _
  have hcs : (∑ a : Fin d, Matrix.l2OpNorm (G.submatrix id (fun j ↦ (a, j))) * ‖blockVec z a‖) ^ 2 ≤
      (∑ a : Fin d, (Matrix.l2OpNorm (G.submatrix id (fun j ↦ (a, j)))) ^ 2) *
        (∑ a : Fin d, ‖blockVec z a‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hnonneg : 0 ≤ ∑ a : Fin d,
      Matrix.l2OpNorm (G.submatrix id (fun j ↦ (a, j))) * ‖blockVec z a‖ :=
    Finset.sum_nonneg fun a _ ↦ mul_nonneg (Matrix.l2OpNorm_nonneg _) (norm_nonneg _)
  have hsqrt : ∑ a : Fin d, Matrix.l2OpNorm (G.submatrix id (fun j ↦ (a, j))) * ‖blockVec z a‖ ≤
      Real.sqrt (∑ a : Fin d, (Matrix.l2OpNorm (G.submatrix id (fun j ↦ (a, j)))) ^ 2) * ‖z‖ := by
    refine (sq_le_sq₀ hnonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg z))).mp ?_
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), norm_sq_eq_sum_blockVec]
    exact hcs
  exact htri.trans hsqrt

/-- Block-column spectral operator norm bound: for $F = [F_0^{\top}, \dots, F_{d-1}^{\top}]^{\top}$,
$\|F\|_2 \le \bigl(\sum_{a=0}^{d-1} \|F_a\|_2^2\bigr)^{1/2}$. -/
theorem l2OpNorm_colBlocks_le (F : Matrix (Fin d × Fin n) (Fin n) 𝕜) :
    Matrix.l2OpNorm F ≤
      Real.sqrt (∑ a : Fin d, (Matrix.l2OpNorm (F.submatrix (fun i ↦ (a, i)) id)) ^ 2) := by
  have hG := l2OpNorm_rowBlocks_le Fᴴ
  rw [Matrix.l2OpNorm_conjTranspose] at hG
  refine hG.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hsub : Fᴴ.submatrix id (fun j ↦ (a, j)) = (F.submatrix (fun i ↦ (a, i)) id)ᴴ := by
    ext i j; rfl
  rw [hsub, Matrix.l2OpNorm_conjTranspose]

/-- Spectral operator norm bound for a $d \times d$ block matrix with at most one nonzero block in
each block row and each block column (e.g., block-diagonal, subdiagonal, or superdiagonal
matrices): if each nonzero block has `l2OpNorm ≤ c`, then the full block matrix has
`l2OpNorm ≤ c`. -/
theorem l2OpNorm_comp_le_of_unique_block_per_row_col
    (M : Matrix (Fin d) (Fin d) (Matrix (Fin n) (Fin n) 𝕜))
    (φ : Fin d → Option (Fin d))
    (hφ_inj : ∀ a₁ a₂ b, φ a₁ = some b → φ a₂ = some b → a₁ = a₂)
    (hsupp : ∀ a b, φ a ≠ some b → M a b = 0)
    {c : ℝ} (hc : 0 ≤ c) (hbound : ∀ a b, Matrix.l2OpNorm (M a b) ≤ c) :
    Matrix.l2OpNorm (Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) 𝕜 M) ≤ c := by
  set A := Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) 𝕜 M
  rw [Matrix.l2OpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound (Matrix.toEuclideanRectCLM A) hc fun z ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg z))).mp ?_
  rw [norm_sq_eq_sum_blockVec, mul_pow, norm_sq_eq_sum_blockVec, Finset.mul_sum]
  have hslice (a : Fin d) :
      ‖blockVec ((Matrix.toEuclideanRectCLM A) z) a‖ ^ 2 ≤
        match φ a with
        | none => 0
        | some b => c ^ 2 * ‖blockVec z b‖ ^ 2 := by
    cases hφa : φ a with
    | none =>
      have hzero : blockVec ((Matrix.toEuclideanRectCLM A) z) a = 0 := by
        apply WithLp.ofLp_injective 2
        ext i
        change (A *ᵥ z.ofLp) (a, i) = 0
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, A, Matrix.comp_apply]
        refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        have hM0 : M a b = 0 := hsupp a b (by simp [hφa])
        simp [hM0]
      rw [hzero]; simp
    | some b =>
      have heq : blockVec ((Matrix.toEuclideanRectCLM A) z) a =
          (M a b).toEuclideanLin (blockVec z b) := by
        apply WithLp.ofLp_injective 2
        ext i
        change (A *ᵥ z.ofLp) (a, i) = (M a b *ᵥ (blockVec z b).ofLp) i
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, A, Matrix.comp_apply,
          blockVec_ofLp]
        rw [Finset.sum_eq_single b]
        · intro b' _ hb'
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hM0 : M a b' = 0 := hsupp a b' (by simp [hφa, hb'.symm])
          simp [hM0]
        · intro hb; exact False.elim (hb (Finset.mem_univ b))
      rw [heq]
      have hle : ‖(M a b).toEuclideanLin (blockVec z b)‖ ≤ c * ‖blockVec z b‖ :=
        (norm_toEuclideanLin_le (M a b) (blockVec z b)).trans
          (mul_le_mul_of_nonneg_right (hbound a b) (norm_nonneg _))
      exact ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mpr hle).trans_eq
        (mul_pow c _ 2)
  calc
    ∑ a : Fin d, ‖blockVec ((Matrix.toEuclideanRectCLM A) z) a‖ ^ 2
        ≤ ∑ a : Fin d, match φ a with
            | none => 0
            | some b => c ^ 2 * ‖blockVec z b‖ ^ 2 :=
          Finset.sum_le_sum fun a _ ↦ hslice a
    _ = ∑ a ∈ Finset.univ.filter (fun a : Fin d ↦ (φ a).isSome),
          match φ a with
          | none => 0
          | some b => c ^ 2 * ‖blockVec z b‖ ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        cases hφa : φ a with
        | none => rfl
        | some b => simp [hφa] at ha
    _ ≤ ∑ b : Fin d, c ^ 2 * ‖blockVec z b‖ ^ 2 := by
        let S := Finset.univ.filter (fun a : Fin d ↦ (φ a).isSome)
        let f : Fin d → Fin d := fun a ↦
          match φ a with
          | none => a
          | some b => b
        have hf_inj : Set.InjOn f (S : Set (Fin d)) := by
          intro a₁ ha₁ a₂ ha₂ heq
          simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
          cases h1 : φ a₁ with
          | none => simp [h1] at ha₁
          | some b₁ =>
            cases h2 : φ a₂ with
            | none => simp [h2] at ha₂
            | some b₂ =>
              have hb : b₁ = b₂ := by simpa [f, h1, h2] using heq
              exact hφ_inj a₁ a₂ b₁ h1 (hb ▸ h2)
        have hsum_eq :
            ∑ a ∈ S, (match φ a with
                | none => 0
                | some b => c ^ 2 * ‖blockVec z b‖ ^ 2) =
              ∑ a ∈ S, c ^ 2 * ‖blockVec z (f a)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha
          cases hφa : φ a with
          | none => simp [hφa] at ha
          | some b => simp [f, hφa]
        rw [hsum_eq, ← Finset.sum_image (f := fun b ↦ c ^ 2 * ‖blockVec z b‖ ^ 2) hf_inj]
        exact Finset.sum_le_univ_sum_of_nonneg fun b ↦ mul_nonneg (sq_nonneg c) (sq_nonneg _)

/-- Spectral operator norm bound for a $d \times d$ block matrix supported on a single block row
`a₀`: `l2OpNorm (Matrix.comp M) ≤ √(∑ b, (l2OpNorm (M a₀ b)) ^ 2)`. -/
theorem l2OpNorm_comp_singleRow_le
    (M : Matrix (Fin d) (Fin d) (Matrix (Fin n) (Fin n) 𝕜)) (a₀ : Fin d)
    (hsupp : ∀ a b, a ≠ a₀ → M a b = 0) :
    Matrix.l2OpNorm (Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) 𝕜 M) ≤
      Real.sqrt (∑ b : Fin d, (Matrix.l2OpNorm (M a₀ b)) ^ 2) := by
  let G : Matrix (Fin n) (Fin d × Fin n) 𝕜 := Matrix.of fun i p ↦ M a₀ p.1 i p.2
  have hfac : Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) 𝕜 M = blockColSelector a₀ * G := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Matrix.comp_apply, Matrix.mul_apply, blockColSelector_apply, G, Matrix.of_apply]
    by_cases ha : a = a₀
    · subst ha
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki.symm]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    · rw [hsupp a b ha, Matrix.zero_apply]
      symm
      exact Finset.sum_eq_zero fun k _ ↦ by simp [ha]
  rw [hfac]
  have hmul := (Matrix.l2OpNorm_mul_le (blockColSelector a₀) G).trans
    (mul_le_of_le_one_left (Matrix.l2OpNorm_nonneg G) (l2OpNorm_blockColSelector_le_one a₀))
  refine hmul.trans ((l2OpNorm_rowBlocks_le G).trans_eq ?_)
  congr 1

end BlockL2OpNorm

end MatrixPolynomial
