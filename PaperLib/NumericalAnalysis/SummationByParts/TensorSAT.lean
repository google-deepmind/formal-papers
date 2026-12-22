module

public import PaperLib.LinearAlgebra.SemiTensorProduct.LexUnfolding
public import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Kronecker
public import PaperLib.NumericalAnalysis.SummationByParts.FiniteDiffSBP
public import PaperLib.NumericalAnalysis.SummationByParts.Operator

/-!
# Multidimensional Tensor-Product SBP Operators, SAT Regularization, and Spatial Integration

Reusable infrastructure for row-major (`Matrix.lexMultiIndexEquiv`) multidimensional
tensor-product summation-by-parts (SBP) operators, slice extraction/lifting, simultaneous
approximation term (SAT) boundary regularization in linear and affine block form, discrete Dirac
deltas, and spatial slice integration $\mathbf{H}_\sigma$ in
`namespace NumericalAnalysis.SummationByParts`:

1. **Grid geometry and tensor quadrature**:
   `totVol`, `multiQuadWeights`, `multiQuadMatrix`, `axisDiffMatrix`, positivity/invertibility,
   algebraic laws (`axisDiffMatrix_one`, `axisDiffMatrix_mul`, `axisDiffMatrix_transpose`,
   `axisDiffMatrix_map`, `axisDiffMatrix_commute`, `axisDiffMatrix_mulVec_one`), and the
   $(1+1)$-dimensional `PaperLib.Matrix.kroneckerReindex` bridge (`reindex_axisDiffMatrix_zero`,
   `reindex_axisDiffMatrix_one`, `reindex_multiQuadMatrix`).
2. **Slice projections, SBP IBP, and SAT regularization** (
  ):
   `sliceExtract`, `sliceLift`, `axisBoundaryAt`, `axisDiffMatrix_discrete_ibp`,
   `axisSatPenalty` (built on `satPenaltyMatrix`), `axisSatDiffLinear` (bridged to
   `satDiffLinear`), `axisSatOp`, `axisSatAffineBlockMatrix`,
   `axisSatAffineBlockMatrix_mulVec_snoc`, boundary cancellation/positivity theorems
   (`transpose_axisSatDiffLinear_mul_multiQuadMatrix_add`,
   `transpose_axisSatDiffLinear_mul_multiQuadMatrix`,
   `transpose_axisSatDiffLinear_half_mul_multiQuadMatrix`), and eigenvector lifting
   (`axisDiffMatrix_mulVec_lift`, `axisSatDiffLinear_mulVec_lift`).
3. **Discrete Dirac delta and spatial integration ($\mathbf{H}_\sigma$)**
:
   `discreteDelta1D`, `discreteDelta`, `dotProduct_multiQuadMatrix_discreteDelta`, `spatialWeights`,
   `spatialIntegrateMatrix`, `spatialIntegrate`, `spatialIntegrate_axisDiffMatrix_zero`,
   `sliceTimeLift`, `dotProduct_sliceTimeLift_transpose_axisDiff_spatial`, and
   `sliceTimeLift_dotProduct_transpose_axisSatDiffLinear_zero`.
4. **Non-vacuity and sharpness witnesses**:
   concrete 2D witness proving `(multiQuadMatrix p)⁻¹ * axisBoundaryAt N 0 0 ≠ axisSatPenalty 1 p 0`
   and a positive $(1+1)$-dimensional Kronecker/IBP/SAT/spatial-integration witness.

## Main declarations

- `NumericalAnalysis.SummationByParts`: `totVol`, `multiQuadWeights`, `multiQuadWeights_pos`,
  `multiQuadMatrix`, `multiQuadMatrix_eq_iteratedLexKronecker`, `multiQuadMatrix_inv`,
  `multiQuadMatrix_mul_inv`, `axisDiffMatrix`, `axisDiffMatrix_one`, `axisDiffMatrix_mul`,
  `axisDiffMatrix_transpose`, `axisDiffMatrix_map`, `axisDiffMatrix_commute`,
  `axisDiffMatrix_mulVec_one`, `reindex_axisDiffMatrix_zero`, `reindex_axisDiffMatrix_one`,
  `reindex_multiQuadMatrix`, `sliceExtract`, `sliceLift`, `axisBoundaryAt`,
  `axisBoundaryAt_eq_sliceLift_mul_sliceExtract`,
  `transpose_axisDiffMatrix_mul_multiQuadMatrix_add`, `axisDiffMatrix_discrete_ibp`,
  `axisSatPenalty`, `axisSatDiffLinear`, `axisSatDiffLinear_eq_axisDiffMatrix`,
  `axisSatDiffLinear_map_complex`, `axisSatOp`, `axisSatAffineBlockMatrix`,
  `axisSatAffineBlockMatrix_mulVec_snoc`, `transpose_axisSatDiffLinear_mul_multiQuadMatrix_add`,
  `transpose_axisSatDiffLinear_mul_multiQuadMatrix`,
  `transpose_axisSatDiffLinear_half_mul_multiQuadMatrix`, `axisDiffMatrix_mulVec_lift`,
  `axisSatDiffLinear_mulVec_lift`, `discreteDelta1D`, `discreteDelta`,
  `dotProduct_multiQuadMatrix_discreteDelta`, `spatialWeights`, `spatialIntegrateMatrix`,
  `spatialIntegrate`, `spatialIntegrate_axisDiffMatrix_zero`, `sliceTimeLift`,
  `dotProduct_sliceTimeLift_transpose_axisDiff_spatial`,
  `sliceTimeLift_dotProduct_transpose_axisSatDiffLinear_zero`,
  `sat_inv_multiQuadMatrix_ne_axisSatPenalty_witness`, `tensorSAT_1p1D_positive_witness`.

## References

* A. Rothkopf, W. A. Horowitz, J. Nordström, *Exact symmetry conservation and automatic mesh
  refinement in discrete initial boundary value problems*, arXiv:2404.18676 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace NumericalAnalysis.SummationByParts

open scoped Matrix Kronecker

/-! ### 1. Multidimensional Row-Major Grid Geometry and Tensor Quadrature -/

section TensorGeometry

/-- Total grid node count `∏ a, N a` on an `m`-dimensional tensor-product grid of shape `N`. -/
abbrev totVol {m : ℕ} (N : Fin m → ℕ) : ℕ := ∏ a, N a

theorem totVol_def {m : ℕ} (N : Fin m → ℕ) : totVol N = ∏ a, N a := rfl

/-- Row-major tensor-product quadrature weights `∏ a, p a (idx a)` flattened along
`Matrix.lexMultiIndexEquiv N`. -/
def multiQuadWeights {m : ℕ} {N : Fin m → ℕ} (p : ∀ a : Fin m, Fin (N a) → ℝ) :
    Fin (totVol N) → ℝ :=
  Matrix.iteratedSemiTensorVec p

theorem multiQuadWeights_def {m : ℕ} {N : Fin m → ℕ} (p : ∀ a : Fin m, Fin (N a) → ℝ) :
    multiQuadWeights p = Matrix.iteratedSemiTensorVec p := rfl

@[simp, grind =]
theorem multiQuadWeights_apply {m : ℕ} {N : Fin m → ℕ} (p : ∀ a : Fin m, Fin (N a) → ℝ)
    (k : Fin (totVol N)) :
    multiQuadWeights p k = ∏ a : Fin m, p a ((Matrix.lexMultiIndexEquiv N).symm k a) :=
  Matrix.iteratedSemiTensorVec_apply p k

@[grind =]
theorem multiQuadWeights_lex {m : ℕ} {N : Fin m → ℕ} (p : ∀ a : Fin m, Fin (N a) → ℝ)
    (idx : ∀ a : Fin m, Fin (N a)) :
    multiQuadWeights p (Matrix.lexMultiIndexEquiv N idx) = ∏ a : Fin m, p a (idx a) :=
  Matrix.iteratedSemiTensorVec_lexMultiIndexEquiv p idx

/-- Strict positivity of every 1D weight family implies strict positivity of `multiQuadWeights p`.
-/
theorem multiQuadWeights_pos {m : ℕ} {N : Fin m → ℕ} {p : ∀ a : Fin m, Fin (N a) → ℝ}
    (hp : ∀ a i, 0 < p a i) (k : Fin (totVol N)) : 0 < multiQuadWeights p k := by
  rw [multiQuadWeights_apply]; exact Finset.prod_pos fun a _ ↦ hp a _

/-- Nonnegativity of every 1D weight family implies nonnegativity of `multiQuadWeights p`. -/
theorem multiQuadWeights_nonneg {m : ℕ} {N : Fin m → ℕ} {p : ∀ a : Fin m, Fin (N a) → ℝ}
    (hp : ∀ a i, 0 ≤ p a i) (k : Fin (totVol N)) : 0 ≤ multiQuadWeights p k := by
  rw [multiQuadWeights_apply]; exact Finset.prod_nonneg fun a _ ↦ hp a _

/-- Nonvanishing of every 1D weight implies nonvanishing of every tensor quadrature weight. -/
theorem multiQuadWeights_ne_zero {m : ℕ} {N : Fin m → ℕ} {p : ∀ a : Fin m, Fin (N a) → ℝ}
    (hp : ∀ a i, p a i ≠ 0) (k : Fin (totVol N)) : multiQuadWeights p k ≠ 0 := by
  rw [multiQuadWeights_apply, Finset.prod_ne_zero_iff]; exact fun a _ ↦ hp a _

/-- Diagonal multidimensional quadrature matrix
$\mathds{H} = \mathrm{diag}(\mathrm{multiQuadWeights}\ p)$. -/
def multiQuadMatrix {m : ℕ} {N : Fin m → ℕ} (p : ∀ a : Fin m, Fin (N a) → ℝ) :
    Matrix (Fin (totVol N)) (Fin (totVol N)) ℝ :=
  Matrix.diagonal (multiQuadWeights p)

theorem multiQuadMatrix_def {m : ℕ} {N : Fin m → ℕ} (p : ∀ a : Fin m, Fin (N a) → ℝ) :
    multiQuadMatrix p = Matrix.diagonal (multiQuadWeights p) := rfl

@[simp, grind =]
theorem multiQuadMatrix_apply {m : ℕ} {N : Fin m → ℕ} (p : ∀ a : Fin m, Fin (N a) → ℝ)
    (r c : Fin (totVol N)) :
    multiQuadMatrix p r c = if r = c then multiQuadWeights p r else 0 := by
  rw [multiQuadMatrix_def, Matrix.diagonal_apply]

@[simp]
theorem multiQuadMatrix_transpose {m : ℕ} {N : Fin m → ℕ} (p : ∀ a : Fin m, Fin (N a) → ℝ) :
    (multiQuadMatrix p)ᵀ = multiQuadMatrix p := by
  rw [multiQuadMatrix_def, Matrix.diagonal_transpose]

/-- Kronecker product representation $\mathds{H} = \bigotimes_{a=0}^{m-1} \mathrm{diag}(p_a)$. -/
theorem multiQuadMatrix_eq_iteratedLexKronecker {m : ℕ} {N : Fin m → ℕ}
    (p : ∀ a : Fin m, Fin (N a) → ℝ) :
    multiQuadMatrix p = Matrix.iteratedLexKronecker (fun a ↦ Matrix.diagonal (p a)) := by
  ext r c
  obtain ⟨i, rfl⟩ := (Matrix.lexMultiIndexEquiv N).surjective r
  obtain ⟨j, rfl⟩ := (Matrix.lexMultiIndexEquiv N).surjective c
  rw [multiQuadMatrix_apply, Matrix.iteratedLexKronecker_apply_lex]
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd ((Matrix.lexMultiIndexEquiv N).injective h) hij]
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hij
    exact (Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])).symm

/-- Applying `multiQuadMatrix p` to the all-ones vector recovers `multiQuadWeights p`. -/
theorem multiQuadMatrix_mulVec_one {m : ℕ} {N : Fin m → ℕ} (p : ∀ a : Fin m, Fin (N a) → ℝ) :
    multiQuadMatrix p *ᵥ (fun _ ↦ 1) = multiQuadWeights p := by
  rw [multiQuadMatrix_def]; ext k; rw [Matrix.mulVec_diagonal]; simp

/-- Explicit diagonal formula for `(multiQuadMatrix p)⁻¹` when all 1D weights are nonzero. -/
theorem multiQuadMatrix_inv {m : ℕ} {N : Fin m → ℕ} {p : ∀ a : Fin m, Fin (N a) → ℝ}
    (hp : ∀ a i, p a i ≠ 0) :
    (multiQuadMatrix p)⁻¹ = Matrix.diagonal (fun k ↦ (multiQuadWeights p k)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [multiQuadMatrix_def, Matrix.diagonal_mul_diagonal]; ext r c
  by_cases h : r = c
  · subst h; rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    exact mul_inv_cancel₀ (multiQuadWeights_ne_zero hp r)
  · simp [h]

/-- Right inverse property `multiQuadMatrix p * (multiQuadMatrix p)⁻¹ = 1` for nonzero weights. -/
theorem multiQuadMatrix_mul_inv {m : ℕ} {N : Fin m → ℕ} {p : ∀ a : Fin m, Fin (N a) → ℝ}
    (hp : ∀ a i, p a i ≠ 0) :
    multiQuadMatrix p * (multiQuadMatrix p)⁻¹ = 1 := by
  rw [multiQuadMatrix_inv hp, multiQuadMatrix_def, Matrix.diagonal_mul_diagonal]; ext r c
  by_cases h : r = c
  · subst h; rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    exact mul_inv_cancel₀ (multiQuadWeights_ne_zero hp r)
  · simp [h]

/-- Multidimensional axis operator $\mathds{D}_a$ acting by `A` along coordinate `a` and the
identity along all transverse coordinates, flattened in row-major order. -/
def axisDiffMatrix {m : ℕ} (N : Fin m → ℕ) (a : Fin m) {R : Type*} [CommSemiring R]
    (A : Matrix (Fin (N a)) (Fin (N a)) R) :
    Matrix (Fin (totVol N)) (Fin (totVol N)) R :=
  Matrix.iteratedLexKronecker
    (Function.update (fun b ↦ (1 : Matrix (Fin (N b)) (Fin (N b)) R)) a A)

theorem axisDiffMatrix_def {m : ℕ} (N : Fin m → ℕ) (a : Fin m) {R : Type*} [CommSemiring R]
    (A : Matrix (Fin (N a)) (Fin (N a)) R) :
    axisDiffMatrix N a A = Matrix.iteratedLexKronecker
      (Function.update (fun b ↦ (1 : Matrix (Fin (N b)) (Fin (N b)) R)) a A) := rfl

@[simp, grind =]
theorem axisDiffMatrix_apply {m : ℕ} (N : Fin m → ℕ) (a : Fin m) {R : Type*} [CommSemiring R]
    (A : Matrix (Fin (N a)) (Fin (N a)) R) (r c : Fin (totVol N)) :
    axisDiffMatrix N a A r c =
      if ∀ b : Fin m, b ≠ a →
          (Matrix.lexMultiIndexEquiv N).symm r b = (Matrix.lexMultiIndexEquiv N).symm c b
      then A ((Matrix.lexMultiIndexEquiv N).symm r a) ((Matrix.lexMultiIndexEquiv N).symm c a)
      else 0 := by
  rw [axisDiffMatrix_def, Matrix.iteratedLexKronecker_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a), Function.update_self]
  have hrest :
      (∏ b ∈ Finset.univ.erase a,
        Function.update (fun b ↦ (1 : Matrix (Fin (N b)) (Fin (N b)) R)) a A b
          ((Matrix.lexMultiIndexEquiv N).symm r b) ((Matrix.lexMultiIndexEquiv N).symm c b)) =
        if ∀ b : Fin m, b ≠ a →
            (Matrix.lexMultiIndexEquiv N).symm r b = (Matrix.lexMultiIndexEquiv N).symm c b
        then 1 else 0 := by
    split_ifs with h
    · refine Finset.prod_eq_one fun b hb ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hb), h b (Finset.ne_of_mem_erase hb),
        Matrix.one_apply_eq]
    · push Not at h; obtain ⟨b, hba, hne⟩ := h
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩) ?_
      rw [Function.update_of_ne hba, Matrix.one_apply_ne hne]
  rw [hrest]; split_ifs <;> simp

@[grind =]
theorem axisDiffMatrix_lex {m : ℕ} (N : Fin m → ℕ) (a : Fin m) {R : Type*} [CommSemiring R]
    (A : Matrix (Fin (N a)) (Fin (N a)) R) (i j : ∀ b : Fin m, Fin (N b)) :
    axisDiffMatrix N a A (Matrix.lexMultiIndexEquiv N i) (Matrix.lexMultiIndexEquiv N j) =
      if ∀ b : Fin m, b ≠ a → i b = j b then A (i a) (j a) else 0 := by simp

private lemma axisDiffMatrix_diagonal_apply {m : ℕ} (N : Fin m → ℕ) (a : Fin m)
    {R : Type*} [CommSemiring R] (d : Fin (N a) → R) (r c : Fin (totVol N)) :
    axisDiffMatrix N a (Matrix.diagonal d) r c =
      if r = c then d ((Matrix.lexMultiIndexEquiv N).symm r a) else 0 := by
  rw [axisDiffMatrix_apply]
  by_cases hrc : r = c
  · subst hrc; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrc)]
    split_ifs with htrans
    · have hne : (Matrix.lexMultiIndexEquiv N).symm r ≠ (Matrix.lexMultiIndexEquiv N).symm c :=
        fun h ↦ hrc ((Matrix.lexMultiIndexEquiv N).symm.injective h)
      have ha : (Matrix.lexMultiIndexEquiv N).symm r a ≠ (Matrix.lexMultiIndexEquiv N).symm c a :=
        fun heq ↦ hne (funext fun b ↦ if hb : b = a then hb ▸ heq else htrans b hb)
      exact Matrix.diagonal_apply_ne _ ha
    · rfl

@[simp, grind =]
theorem axisDiffMatrix_one {m : ℕ} (N : Fin m → ℕ) (a : Fin m) {R : Type*} [CommSemiring R] :
    axisDiffMatrix N a (1 : Matrix (Fin (N a)) (Fin (N a)) R) = 1 := by
  rw [axisDiffMatrix_def]
  have hupd : Function.update (fun b ↦ (1 : Matrix (Fin (N b)) (Fin (N b)) R)) a 1 = fun _ ↦ 1 := by
    ext b i j; by_cases hba : b = a
    · subst hba; simp
    · simp [hba]
  rw [hupd, Matrix.iteratedLexKronecker_one]

@[simp]
theorem axisDiffMatrix_zero {m : ℕ} (N : Fin m → ℕ) (a : Fin m) {R : Type*} [CommSemiring R] :
    axisDiffMatrix N a (0 : Matrix (Fin (N a)) (Fin (N a)) R) = 0 := by
  rw [axisDiffMatrix_def, Matrix.iteratedLexKronecker_update_zero]

/-- Axis lifting respects matrix addition along axis `a`. -/
theorem axisDiffMatrix_add {m : ℕ} (N : Fin m → ℕ) (a : Fin m) {R : Type*} [CommSemiring R]
    (A B : Matrix (Fin (N a)) (Fin (N a)) R) :
    axisDiffMatrix N a (A + B) = axisDiffMatrix N a A + axisDiffMatrix N a B := by
  rw [axisDiffMatrix_def, Matrix.iteratedLexKronecker_update_add]; rfl

/-- Axis lifting respects scalar multiplication along axis `a`. -/
theorem axisDiffMatrix_smul {m : ℕ} (N : Fin m → ℕ) (a : Fin m) {R : Type*} [CommSemiring R]
    (c : R) (A : Matrix (Fin (N a)) (Fin (N a)) R) :
    axisDiffMatrix N a (c • A) = c • axisDiffMatrix N a A := by
  rw [axisDiffMatrix_def, Matrix.iteratedLexKronecker_update_smul]; rfl

/-- Axis lifting is multiplicative along a fixed axis `a`. -/
theorem axisDiffMatrix_mul {m : ℕ} (N : Fin m → ℕ) (a : Fin m) {R : Type*} [CommSemiring R]
    (A B : Matrix (Fin (N a)) (Fin (N a)) R) :
    axisDiffMatrix N a A * axisDiffMatrix N a B = axisDiffMatrix N a (A * B) := by
  rw [axisDiffMatrix_def, axisDiffMatrix_def, Matrix.iteratedLexKronecker_mul]
  congr 1; ext b i j; by_cases hba : b = a
  · subst hba; simp
  · simp [hba]

/-- Transposing `axisDiffMatrix N a A` transposes the 1D factor `A`. -/
@[simp, grind =]
theorem axisDiffMatrix_transpose {m : ℕ} (N : Fin m → ℕ) (a : Fin m) {R : Type*} [CommSemiring R]
    (A : Matrix (Fin (N a)) (Fin (N a)) R) :
    (axisDiffMatrix N a A)ᵀ = axisDiffMatrix N a Aᵀ := by
  rw [axisDiffMatrix_def, Matrix.transpose_iteratedLexKronecker]
  congr 1; ext b i j; by_cases hba : b = a
  · subst hba; simp
  · simp [hba, Matrix.one_apply, eq_comm]

/-- Applying a ring homomorphism entrywise commutes with `axisDiffMatrix`. -/
@[simp]
theorem axisDiffMatrix_map {m : ℕ} (N : Fin m → ℕ) (a : Fin m) {R S : Type*}
    [CommSemiring R] [CommSemiring S] (f : R →+* S) (A : Matrix (Fin (N a)) (Fin (N a)) R) :
    (axisDiffMatrix N a A).map f = axisDiffMatrix N a (A.map f) := by
  ext r c; rw [Matrix.map_apply, axisDiffMatrix_apply, axisDiffMatrix_apply]
  split_ifs <;> simp

/-- Axis operators acting along distinct axes `a ≠ b` commute. -/
theorem axisDiffMatrix_commute {m : ℕ} (N : Fin m → ℕ) {a b : Fin m} (hab : a ≠ b)
    {R : Type*} [CommSemiring R]
    (A : Matrix (Fin (N a)) (Fin (N a)) R) (B : Matrix (Fin (N b)) (Fin (N b)) R) :
    Commute (axisDiffMatrix N a A) (axisDiffMatrix N b B) := by
  rw [Commute, SemiconjBy, axisDiffMatrix_def, axisDiffMatrix_def,
    Matrix.iteratedLexKronecker_mul, Matrix.iteratedLexKronecker_mul]
  congr 1; funext c
  by_cases hca : c = a
  · subst hca; rw [Function.update_self, Function.update_of_ne hab, Matrix.mul_one, Matrix.one_mul]
  · by_cases hcb : c = b
    · subst hcb
      rw [Function.update_of_ne hca, Function.update_self, Matrix.one_mul, Matrix.mul_one]
    · rw [Function.update_of_ne hca, Function.update_of_ne hcb]

/-- Action of `axisDiffMatrix N a A` on a rank-one tensor vector
`Matrix.iteratedSemiTensorVec x`. -/
theorem axisDiffMatrix_mulVec_iteratedSemiTensorVec {m : ℕ} {N : Fin m → ℕ} (a : Fin m)
    {R : Type*} [CommSemiring R] (A : Matrix (Fin (N a)) (Fin (N a)) R)
    (x : ∀ b : Fin m, Fin (N b) → R) :
    axisDiffMatrix N a A *ᵥ Matrix.iteratedSemiTensorVec x =
      Matrix.iteratedSemiTensorVec (Function.update x a (A *ᵥ x a)) := by
  rw [axisDiffMatrix_def, Matrix.iteratedLexKronecker_mulVec_iteratedSemiTensorVec]
  congr 1; funext b; by_cases hba : b = a
  · subst hba; simp
  · simp [hba]

private lemma axisDiffMatrix_mulVec_const {m : ℕ} (N : Fin m → ℕ) (a : Fin m)
    {R : Type*} [CommSemiring R] {A : Matrix (Fin (N a)) (Fin (N a)) R}
    (hA : A *ᵥ (fun _ ↦ 1) = 0) (c : R) :
    axisDiffMatrix N a A *ᵥ (fun _ ↦ c) = 0 := by
  have hone : (fun _ : Fin (totVol N) ↦ (1 : R)) =
      Matrix.iteratedSemiTensorVec (fun b (_ : Fin (N b)) ↦ (1 : R)) := by ext k; simp
  have hsmul : (fun _ : Fin (totVol N) ↦ c) = c • (fun _ ↦ (1 : R)) := by ext k; simp
  rw [hsmul, Matrix.mulVec_smul, hone, axisDiffMatrix_mulVec_iteratedSemiTensorVec, hA,
    Matrix.iteratedSemiTensorVec_update_zero, smul_zero]

/-- Whenever `A` annihilates the 1D all-ones vector, `axisDiffMatrix N a A` annihilates the
multidimensional all-ones vector. -/
theorem axisDiffMatrix_mulVec_one {m : ℕ} (N : Fin m → ℕ) (a : Fin m)
    {R : Type*} [CommSemiring R] {A : Matrix (Fin (N a)) (Fin (N a)) R}
    (hA : A *ᵥ (fun _ ↦ 1) = 0) :
    axisDiffMatrix N a A *ᵥ (fun _ ↦ 1) = 0 :=
  axisDiffMatrix_mulVec_const N a hA 1

private lemma reindex_iteratedLexKronecker_fin_two (N : Fin 2 → ℕ)
    (F : ∀ b : Fin 2, Matrix (Fin (N b)) (Fin (N b)) ℝ) :
    Matrix.reindex (finCongr (Fin.prod_univ_two N)) (finCongr (Fin.prod_univ_two N))
        (Matrix.iteratedLexKronecker F) =
      PaperLib.Matrix.kroneckerReindex (F 0) (F 1) := by
  ext r c
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.iteratedLexKronecker_fin_two,
    PaperLib.Matrix.kroneckerReindex_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Exact $(1+1)$-dimensional Kronecker bridge for axis `0`. -/
theorem reindex_axisDiffMatrix_zero (N : Fin 2 → ℕ) (A : Matrix (Fin (N 0)) (Fin (N 0)) ℝ) :
    Matrix.reindex (finCongr (Fin.prod_univ_two N)) (finCongr (Fin.prod_univ_two N))
        (axisDiffMatrix N 0 A) =
      PaperLib.Matrix.kroneckerReindex A (1 : Matrix (Fin (N 1)) (Fin (N 1)) ℝ) := by
  rw [axisDiffMatrix_def, reindex_iteratedLexKronecker_fin_two]; simp

/-- Exact $(1+1)$-dimensional Kronecker bridge for axis `1`. -/
theorem reindex_axisDiffMatrix_one (N : Fin 2 → ℕ) (B : Matrix (Fin (N 1)) (Fin (N 1)) ℝ) :
    Matrix.reindex (finCongr (Fin.prod_univ_two N)) (finCongr (Fin.prod_univ_two N))
        (axisDiffMatrix N 1 B) =
      PaperLib.Matrix.kroneckerReindex (1 : Matrix (Fin (N 0)) (Fin (N 0)) ℝ) B := by
  rw [axisDiffMatrix_def, reindex_iteratedLexKronecker_fin_two]; simp

/-- Exact $(1+1)$-dimensional Kronecker bridge for `multiQuadMatrix p`. -/
theorem reindex_multiQuadMatrix (N : Fin 2 → ℕ) (p : ∀ a : Fin 2, Fin (N a) → ℝ) :
    Matrix.reindex (finCongr (Fin.prod_univ_two N)) (finCongr (Fin.prod_univ_two N))
        (multiQuadMatrix p) =
      PaperLib.Matrix.kroneckerReindex (Matrix.diagonal (p 0)) (Matrix.diagonal (p 1)) := by
  rw [multiQuadMatrix_eq_iteratedLexKronecker, reindex_iteratedLexKronecker_fin_two]

end TensorGeometry

/-! ### 2. Slice Projections, Multidimensional SBP IBP, and SAT Regularization -/

section SliceAndSAT

/-- Slice extraction matrix $\mathds{P}_a^j$ selecting the $j$-th hyperplane along axis `a` in
row-major multi-index order. -/
def sliceExtract {d : ℕ} (N : Fin (d + 1) → ℕ) (a : Fin (d + 1)) (j : Fin (N a)) :
    Matrix (Fin (totVol (fun b : Fin d ↦ N (a.succAbove b)))) (Fin (totVol N)) ℝ :=
  Matrix.of fun r c ↦
    if Matrix.lexMultiIndexEquiv N
        (a.insertNth (α := fun x ↦ Fin (N x)) j
          ((Matrix.lexMultiIndexEquiv (fun b : Fin d ↦ N (a.succAbove b))).symm r)) = c
    then 1 else 0

theorem sliceExtract_def {d : ℕ} (N : Fin (d + 1) → ℕ) (a : Fin (d + 1)) (j : Fin (N a)) :
    sliceExtract N a j = Matrix.of fun r c ↦
      if Matrix.lexMultiIndexEquiv N
          (a.insertNth (α := fun x ↦ Fin (N x)) j
            ((Matrix.lexMultiIndexEquiv (fun b : Fin d ↦ N (a.succAbove b))).symm r)) = c
      then 1 else 0 := rfl

@[simp, grind =]
theorem sliceExtract_apply {d : ℕ} (N : Fin (d + 1) → ℕ) (a : Fin (d + 1)) (j : Fin (N a))
    (r : Fin (totVol (fun b : Fin d ↦ N (a.succAbove b)))) (c : Fin (totVol N)) :
    sliceExtract N a j r c =
      if Matrix.lexMultiIndexEquiv N
          (a.insertNth (α := fun x ↦ Fin (N x)) j
            ((Matrix.lexMultiIndexEquiv (fun b : Fin d ↦ N (a.succAbove b))).symm r)) = c
      then 1 else 0 := rfl

/-- Applying `sliceExtract N a j` extracts the nodal values on slice `a = j`. -/
theorem sliceExtract_mulVec_apply {d : ℕ} (N : Fin (d + 1) → ℕ) (a : Fin (d + 1)) (j : Fin (N a))
    (u : Fin (totVol N) → ℝ) (r : Fin (totVol (fun b : Fin d ↦ N (a.succAbove b)))) :
    (sliceExtract N a j *ᵥ u) r =
      u (Matrix.lexMultiIndexEquiv N
        (a.insertNth (α := fun x ↦ Fin (N x)) j
          ((Matrix.lexMultiIndexEquiv (fun b : Fin d ↦ N (a.succAbove b))).symm r))) := by
  simp [Matrix.mulVec, dotProduct]

/-- Transpose slice lifting matrix `(sliceExtract N a j)ᵀ` embedding a slice vector back onto the
hyperplane `a = j` (and zero off the slice). -/
def sliceLift {d : ℕ} (N : Fin (d + 1) → ℕ) (a : Fin (d + 1)) (j : Fin (N a)) :
    Matrix (Fin (totVol N)) (Fin (totVol (fun b : Fin d ↦ N (a.succAbove b)))) ℝ :=
  (sliceExtract N a j)ᵀ

theorem sliceLift_def {d : ℕ} (N : Fin (d + 1) → ℕ) (a : Fin (d + 1)) (j : Fin (N a)) :
    sliceLift N a j = (sliceExtract N a j)ᵀ := rfl

@[simp, grind =]
theorem sliceLift_apply {d : ℕ} (N : Fin (d + 1) → ℕ) (a : Fin (d + 1)) (j : Fin (N a))
    (c : Fin (totVol N)) (r : Fin (totVol (fun b : Fin d ↦ N (a.succAbove b)))) :
    sliceLift N a j c r =
      if Matrix.lexMultiIndexEquiv N
          (a.insertNth (α := fun x ↦ Fin (N x)) j
            ((Matrix.lexMultiIndexEquiv (fun b : Fin d ↦ N (a.succAbove b))).symm r)) = c
      then 1 else 0 := rfl

private lemma sliceEmbed_injective {d : ℕ} (N : Fin (d + 1) → ℕ) (a : Fin (d + 1)) (j : Fin (N a)) :
    Function.Injective fun r : Fin (totVol (fun b : Fin d ↦ N (a.succAbove b))) ↦
      Matrix.lexMultiIndexEquiv N
        (a.insertNth (α := fun x ↦ Fin (N x)) j
          ((Matrix.lexMultiIndexEquiv (fun b : Fin d ↦ N (a.succAbove b))).symm r)) := by
  intro x y hxy
  have h1 := (Fin.insertNth_eq_iff.mp ((Matrix.lexMultiIndexEquiv N).injective hxy)).2
  exact (Matrix.lexMultiIndexEquiv _).symm.injective (by simpa using h1)

private lemma sliceEmbed_ne_of_ne_removeNth {d : ℕ} (N : Fin (d + 1) → ℕ) (a : Fin (d + 1))
    (j : Fin (N a)) (idx : ∀ c : Fin (d + 1), Fin (N c))
    {s : Fin (totVol (fun b : Fin d ↦ N (a.succAbove b)))}
    (hs : s ≠ Matrix.lexMultiIndexEquiv (fun b : Fin d ↦ N (a.succAbove b)) (a.removeNth idx)) :
    Matrix.lexMultiIndexEquiv N (a.insertNth (α := fun x ↦ Fin (N x)) j
        ((Matrix.lexMultiIndexEquiv (fun b : Fin d ↦ N (a.succAbove b))).symm s)) ≠
      Matrix.lexMultiIndexEquiv N idx := fun heq ↦
  hs ((Matrix.lexMultiIndexEquiv _).symm_apply_eq.mp
    (Fin.insertNth_eq_iff.mp ((Matrix.lexMultiIndexEquiv N).injective heq)).2)

/-- Applying `sliceLift N a j` places `w` on the hyperplane `a = j` and zero elsewhere. -/
theorem sliceLift_mulVec_apply {d : ℕ} (N : Fin (d + 1) → ℕ) (a : Fin (d + 1)) (j : Fin (N a))
    (w : Fin (totVol (fun b : Fin d ↦ N (a.succAbove b))) → ℝ) (c : Fin (totVol N)) :
    (sliceLift N a j *ᵥ w) c =
      if (Matrix.lexMultiIndexEquiv N).symm c a = j then
        w (Matrix.lexMultiIndexEquiv (fun b : Fin d ↦ N (a.succAbove b))
          (a.removeNth ((Matrix.lexMultiIndexEquiv N).symm c)))
      else 0 := by
  obtain ⟨idx, rfl⟩ := (Matrix.lexMultiIndexEquiv N).surjective c
  simp only [Matrix.mulVec, dotProduct, sliceLift_apply, Equiv.symm_apply_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single
      (Matrix.lexMultiIndexEquiv (fun b : Fin d ↦ N (a.succAbove b)) (a.removeNth idx))]
    · have hins : a.insertNth (α := fun x ↦ Fin (N x)) j (a.removeNth idx) = idx :=
        Fin.insertNth_eq_iff.mpr ⟨h.symm, rfl⟩
      simp [hins]
    · intro r _ hr; simp [sliceEmbed_ne_of_ne_removeNth N a j idx hr]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hne : Matrix.lexMultiIndexEquiv N (a.insertNth (α := fun x ↦ Fin (N x)) j
        ((Matrix.lexMultiIndexEquiv _).symm r)) ≠ Matrix.lexMultiIndexEquiv N idx := fun heq ↦
      h (Fin.insertNth_eq_iff.mp ((Matrix.lexMultiIndexEquiv N).injective heq)).1.symm
    simp [hne]

/-- `sliceExtract N a j * sliceLift N a j = 1` (each slice projection has a right inverse). -/
theorem sliceExtract_mul_sliceLift {d : ℕ} (N : Fin (d + 1) → ℕ) (a : Fin (d + 1)) (j : Fin (N a)) :
    sliceExtract N a j * sliceLift N a j = 1 := by
  ext r₁ r₂
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single
    (Matrix.lexMultiIndexEquiv N (a.insertNth (α := fun x ↦ Fin (N x)) j
      ((Matrix.lexMultiIndexEquiv (fun b : Fin d ↦ N (a.succAbove b))).symm r₁)))]
  · simp only [sliceExtract_apply, sliceLift_apply, ↓reduceIte, one_mul]
    by_cases h : r₁ = r₂
    · subst h; simp
    · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h]
      split_ifs with heq
      · exact absurd (sliceEmbed_injective N a j heq).symm h
      · rfl
  · intro c _ hc; simp [hc.symm]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Distinct slices along the same axis are orthogonal: `sliceExtract N a j * sliceLift N a k = 0`
for `j ≠ k`. -/
theorem sliceExtract_mul_sliceLift_of_ne {d : ℕ} (N : Fin (d + 1) → ℕ) (a : Fin (d + 1))
    {j k : Fin (N a)} (hjk : j ≠ k) :
    sliceExtract N a j * sliceLift N a k = 0 := by
  ext r₁ r₂
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  by_cases hc :
      Matrix.lexMultiIndexEquiv N (a.insertNth (α := fun x ↦ Fin (N x)) j
        ((Matrix.lexMultiIndexEquiv (fun b : Fin d ↦ N (a.succAbove b))).symm r₁)) = c
  · have hne :
        Matrix.lexMultiIndexEquiv N (a.insertNth (α := fun x ↦ Fin (N x)) k
          ((Matrix.lexMultiIndexEquiv (fun b : Fin d ↦ N (a.succAbove b))).symm r₂)) ≠ c := by
      intro heq
      have h1 := (Fin.insertNth_eq_iff.mp
        ((Matrix.lexMultiIndexEquiv N).injective (hc.trans heq.symm))).1
      rw [Fin.insertNth_apply_same] at h1
      exact hjk h1
    simp [sliceExtract_apply, sliceLift_apply, hc, hne]
  · simp [sliceExtract_apply, hc]

/-- Multidimensional axis boundary projector $\mathds{E}_a^j$ selecting nodes with $i_a = j$. -/
def axisBoundaryAt {m : ℕ} (N : Fin m → ℕ) (a : Fin m) (j : Fin (N a)) :
    Matrix (Fin (totVol N)) (Fin (totVol N)) ℝ :=
  axisDiffMatrix N a (Matrix.diagonal (Pi.single j 1))

theorem axisBoundaryAt_def {m : ℕ} (N : Fin m → ℕ) (a : Fin m) (j : Fin (N a)) :
    axisBoundaryAt N a j = axisDiffMatrix N a (Matrix.diagonal (Pi.single j 1)) := rfl

@[simp, grind =]
theorem axisBoundaryAt_apply {m : ℕ} (N : Fin m → ℕ) (a : Fin m) (j : Fin (N a))
    (r c : Fin (totVol N)) :
    axisBoundaryAt N a j r c =
      if r = c ∧ (Matrix.lexMultiIndexEquiv N).symm r a = j then 1 else 0 := by
  rw [axisBoundaryAt_def, axisDiffMatrix_diagonal_apply]
  by_cases hrc : r = c <;> simp [hrc, Pi.single_apply, eq_comm]

@[simp]
theorem axisBoundaryAt_transpose {m : ℕ} (N : Fin m → ℕ) (a : Fin m) (j : Fin (N a)) :
    (axisBoundaryAt N a j)ᵀ = axisBoundaryAt N a j := by
  rw [axisBoundaryAt_def, axisDiffMatrix_transpose, Matrix.diagonal_transpose]

/-- Rank-lifting factorization $\mathds{E}_a^j = (\mathds{P}_a^j)^T \mathds{P}_a^j$. -/
theorem axisBoundaryAt_eq_sliceLift_mul_sliceExtract {d : ℕ} (N : Fin (d + 1) → ℕ)
    (a : Fin (d + 1)) (j : Fin (N a)) :
    sliceLift N a j * sliceExtract N a j = axisBoundaryAt N a j := by
  ext r c
  rw [Matrix.mul_apply, axisBoundaryAt_apply]
  obtain ⟨idx, rfl⟩ := (Matrix.lexMultiIndexEquiv N).surjective r
  by_cases hcond : Matrix.lexMultiIndexEquiv N idx = c ∧ idx a = j
  · rcases hcond with ⟨rfl, rfl⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, by simp⟩ h), Finset.sum_eq_single
      (Matrix.lexMultiIndexEquiv (fun b : Fin d ↦ N (a.succAbove b)) (a.removeNth idx))]
    · have hins : a.insertNth (α := fun x ↦ Fin (N x)) (idx a) (a.removeNth idx) = idx :=
        Fin.insertNth_eq_iff.mpr ⟨rfl, rfl⟩
      simp [sliceLift_apply, sliceExtract_apply, hins]
    · intro s _ hs; simp [sliceLift_apply, sliceEmbed_ne_of_ne_removeNth N a (idx a) idx hs]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [Equiv.symm_apply_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hr : Matrix.lexMultiIndexEquiv N (a.insertNth (α := fun x ↦ Fin (N x)) j
        ((Matrix.lexMultiIndexEquiv _).symm s)) = Matrix.lexMultiIndexEquiv N idx
    · have h1 := Fin.insertNth_eq_iff.mp ((Matrix.lexMultiIndexEquiv N).injective hr)
      have hc : Matrix.lexMultiIndexEquiv N (a.insertNth (α := fun x ↦ Fin (N x)) j
          ((Matrix.lexMultiIndexEquiv _).symm s)) ≠ c :=
        fun hce ↦ hcond ⟨hr.symm.trans hce, h1.1.symm⟩
      simp [sliceExtract_apply, hc]
    · simp [sliceLift_apply, hr]

/-- Left multiplication of `axisDiffMatrix N a A` by `multiQuadMatrix p` places the 1D stiffness
matrix `stiffnessMatrix (p a) A` along axis `a`. -/
theorem multiQuadMatrix_mul_axisDiffMatrix {m : ℕ} {N : Fin m → ℕ}
    (p : ∀ a : Fin m, Fin (N a) → ℝ) (a : Fin m) (A : Matrix (Fin (N a)) (Fin (N a)) ℝ) :
    multiQuadMatrix p * axisDiffMatrix N a A =
      Matrix.iteratedLexKronecker
        (Function.update (fun b ↦ Matrix.diagonal (p b)) a (stiffnessMatrix (p a) A)) := by
  rw [multiQuadMatrix_eq_iteratedLexKronecker, axisDiffMatrix_def, Matrix.iteratedLexKronecker_mul]
  congr 1; funext b
  by_cases hba : b = a
  · subst hba; rw [Function.update_self, Function.update_self, stiffnessMatrix_def]
  · rw [Function.update_of_ne hba, Function.update_of_ne hba, Matrix.mul_one]

private lemma transpose_axisDiffMatrix_mul_multiQuadMatrix_add_aux {m : ℕ} {N : Fin m → ℕ}
    {p : ∀ a : Fin m, Fin (N a) → ℝ} (a : Fin m) (M : Matrix (Fin (N a)) (Fin (N a)) ℝ) :
    (axisDiffMatrix N a M)ᵀ * multiQuadMatrix p + multiQuadMatrix p * axisDiffMatrix N a M =
      Matrix.iteratedLexKronecker (Function.update (fun b ↦ Matrix.diagonal (p b)) a
        (stiffnessMatrix (p a) M + (stiffnessMatrix (p a) M)ᵀ)) := by
  have h1 :
      (axisDiffMatrix N a M)ᵀ * multiQuadMatrix p =
        Matrix.iteratedLexKronecker (Function.update (fun b ↦ Matrix.diagonal (p b)) a
          (stiffnessMatrix (p a) M)ᵀ) := by
    rw [← multiQuadMatrix_transpose p, ← Matrix.transpose_mul, multiQuadMatrix_mul_axisDiffMatrix,
      Matrix.transpose_iteratedLexKronecker]
    congr 1; funext b; by_cases hba : b = a
    · subst hba; simp
    · simp [hba]
  rw [h1, multiQuadMatrix_mul_axisDiffMatrix, ← Matrix.iteratedLexKronecker_update_add, add_comm]

private lemma iteratedLexKronecker_update_diagonal_mul_axisBoundaryAt {m : ℕ} {N : Fin m → ℕ}
    (p : ∀ a : Fin m, Fin (N a) → ℝ) (a : Fin m) (j : Fin (N a)) :
    multiQuadMatrix (Function.update p a (fun _ ↦ 1)) * axisBoundaryAt N a j =
      Matrix.iteratedLexKronecker (Function.update (fun b ↦ Matrix.diagonal (p b)) a
        (Matrix.diagonal (Pi.single j 1))) := by
  rw [multiQuadMatrix_eq_iteratedLexKronecker, axisBoundaryAt_def, axisDiffMatrix_def,
    Matrix.iteratedLexKronecker_mul]
  congr 1; funext b
  by_cases hba : b = a
  · subst hba
    rw [Function.update_self, Function.update_self, Function.update_self, Matrix.diagonal_one,
      Matrix.one_mul]
  · simp [hba]

private lemma sbpBoundaryOp_eq_single_sub {n : ℕ} (hn : 2 ≤ n) :
    sbpBoundaryOp n =
      Matrix.diagonal (Pi.single ⟨n - 1, by omega⟩ 1) +
        (-1 : ℝ) • Matrix.diagonal (Pi.single ⟨0, by omega⟩ 1) := by
  rw [sbpBoundaryOp_eq_diagonal hn]
  have h0n : (0 : ℕ) ≠ n - 1 := by omega
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi0 : i.val = 0
    · simp [Pi.single_apply, Fin.ext_iff, hi0, h0n.symm]
    · by_cases hin : i.val = n - 1
      · simp [Pi.single_apply, Fin.ext_iff, hin, h0n.symm]
      · simp [Fin.ext_iff, hi0, hin]
  · simp [hij]

/-- Matrix-level multidimensional SBP identity along axis `a`:
`mathds{D}_a^T mathds{H} + mathds{H} mathds{D}_a` reduces to the transverse-weighted difference of
boundary projectors at `N a - 1` and `0`. -/
theorem transpose_axisDiffMatrix_mul_multiQuadMatrix_add {m : ℕ} {N : Fin m → ℕ}
    {p : ∀ a : Fin m, Fin (N a) → ℝ} (a : Fin m) {D : Matrix (Fin (N a)) (Fin (N a)) ℝ}
    (hN : 2 ≤ N a)
    (hsbp : stiffnessMatrix (p a) D + (stiffnessMatrix (p a) D)ᵀ = sbpBoundaryOp (N a)) :
    (axisDiffMatrix N a D)ᵀ * multiQuadMatrix p + multiQuadMatrix p * axisDiffMatrix N a D =
      multiQuadMatrix (Function.update p a (fun _ ↦ 1)) *
        (axisBoundaryAt N a ⟨N a - 1, by omega⟩ - axisBoundaryAt N a ⟨0, by omega⟩) := by
  rw [transpose_axisDiffMatrix_mul_multiQuadMatrix_add_aux, hsbp, sbpBoundaryOp_eq_single_sub hN,
    Matrix.iteratedLexKronecker_update_add, Matrix.iteratedLexKronecker_update_smul,
    neg_one_smul, ← sub_eq_add_neg, Matrix.mul_sub,
    iteratedLexKronecker_update_diagonal_mul_axisBoundaryAt,
    iteratedLexKronecker_update_diagonal_mul_axisBoundaryAt]

private lemma multiQuadMatrix_transverse_mul_sliceExtract {d : ℕ} {N : Fin (d + 1) → ℕ}
    (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ) (a : Fin (d + 1)) (j : Fin (N a)) :
    multiQuadMatrix (fun b : Fin d ↦ p (a.succAbove b)) * sliceExtract N a j =
      sliceExtract N a j * multiQuadMatrix (Function.update p a (fun _ ↦ 1)) := by
  ext r c
  rw [multiQuadMatrix_def, multiQuadMatrix_def, Matrix.diagonal_mul, Matrix.mul_diagonal,
    sliceExtract_apply]
  split_ifs with h
  · subst h
    rw [multiQuadWeights_apply, multiQuadWeights_lex, mul_one, one_mul,
      Fin.prod_univ_succAbove _ a, Function.update_self, one_mul]
    exact Finset.prod_congr rfl fun b _ ↦ by
      rw [Function.update_of_ne (Fin.succAbove_ne a b), Fin.insertNth_apply_succAbove]
  · simp

/-- Conjugating the transverse quadrature matrix by `sliceExtract` and `sliceLift` recovers the
face-weighted boundary projector. -/
theorem sliceLift_mul_transverseQuad_mul_sliceExtract {d : ℕ} {N : Fin (d + 1) → ℕ}
    (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ) (a : Fin (d + 1)) (j : Fin (N a)) :
    sliceLift N a j * multiQuadMatrix (fun b : Fin d ↦ p (a.succAbove b)) * sliceExtract N a j =
      multiQuadMatrix (Function.update p a (fun _ ↦ 1)) * axisBoundaryAt N a j := by
  rw [Matrix.mul_assoc, multiQuadMatrix_transverse_mul_sliceExtract, ← Matrix.mul_assoc,
    axisBoundaryAt_eq_sliceLift_mul_sliceExtract]
  ext r c
  rw [multiQuadMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hrc : r = c
  · subst hrc; simp [mul_comm]
  · simp [axisBoundaryAt_apply, hrc]

/-- **Multidimensional discrete SBP integration by parts** along axis `a`:
$u^T \mathds{H} \mathds{D}_a v + u^T \mathds{D}_a^T \mathds{H} v$ reduces to the transverse
quadrature pairing of the extracted boundary slices at $i_a = N_a - 1$ and $i_a = 0$. -/
theorem axisDiffMatrix_discrete_ibp {d : ℕ} {N : Fin (d + 1) → ℕ}
    {p : ∀ a : Fin (d + 1), Fin (N a) → ℝ} (a : Fin (d + 1))
    {D : Matrix (Fin (N a)) (Fin (N a)) ℝ} (hN : 2 ≤ N a)
    (hsbp : stiffnessMatrix (p a) D + (stiffnessMatrix (p a) D)ᵀ = sbpBoundaryOp (N a))
    (u v : Fin (totVol N) → ℝ) :
    u ⬝ᵥ (multiQuadMatrix p *ᵥ (axisDiffMatrix N a D *ᵥ v)) +
        u ⬝ᵥ ((axisDiffMatrix N a D)ᵀ *ᵥ (multiQuadMatrix p *ᵥ v)) =
      (sliceExtract N a ⟨N a - 1, by omega⟩ *ᵥ u) ⬝ᵥ
          (multiQuadMatrix (fun b : Fin d ↦ p (a.succAbove b)) *ᵥ
            (sliceExtract N a ⟨N a - 1, by omega⟩ *ᵥ v)) -
        (sliceExtract N a ⟨0, by omega⟩ *ᵥ u) ⬝ᵥ
          (multiQuadMatrix (fun b : Fin d ↦ p (a.succAbove b)) *ᵥ
            (sliceExtract N a ⟨0, by omega⟩ *ᵥ v)) := by
  have hibp := transpose_axisDiffMatrix_mul_multiQuadMatrix_add a hN hsbp
  rw [Matrix.mul_sub, ← sliceLift_mul_transverseQuad_mul_sliceExtract p a ⟨N a - 1, by omega⟩,
    ← sliceLift_mul_transverseQuad_mul_sliceExtract p a ⟨0, by omega⟩] at hibp
  have hLHS :
      u ⬝ᵥ (multiQuadMatrix p *ᵥ (axisDiffMatrix N a D *ᵥ v)) +
          u ⬝ᵥ ((axisDiffMatrix N a D)ᵀ *ᵥ (multiQuadMatrix p *ᵥ v)) =
        u ⬝ᵥ (((axisDiffMatrix N a D)ᵀ * multiQuadMatrix p +
          multiQuadMatrix p * axisDiffMatrix N a D) *ᵥ v) := by
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_add, add_comm]
  have hterm : ∀ j : Fin (N a),
      u ⬝ᵥ ((sliceLift N a j * multiQuadMatrix (fun b : Fin d ↦ p (a.succAbove b)) *
          sliceExtract N a j) *ᵥ v) =
        (sliceExtract N a j *ᵥ u) ⬝ᵥ
          (multiQuadMatrix (fun b : Fin d ↦ p (a.succAbove b)) *ᵥ (sliceExtract N a j *ᵥ v)) := by
    intro j
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sliceLift_def,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hLHS, hibp, Matrix.sub_mulVec, dotProduct_sub, hterm _, hterm _]

private lemma satPenaltyMatrix_eq_diagonal {n : ℕ} (σ₀ : ℝ) (p : Fin n → ℝ) :
    satPenaltyMatrix σ₀ p =
      Matrix.diagonal fun i : Fin n ↦ if i.val = 0 then σ₀ * (p i)⁻¹ else 0 := by
  ext i j; rw [satPenaltyMatrix_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp [div_eq_mul_inv]
  · simp [hij, show ¬(i.val = 0 ∧ j.val = 0) from fun ⟨hi, hj⟩ ↦ hij (Fin.ext (hi.trans hj.symm))]

/-- Multidimensional SAT penalty operator $\mathds{S}_a = \mathbb{i} \otimes \cdots \otimes
(\sigma_0 \mathbb{h}_a^{-1} \mathbb{e}_a^0) \otimes \cdots \otimes \mathbb{i}$, built from the
1D penalty matrix `satPenaltyMatrix`. -/
noncomputable def axisSatPenalty {m : ℕ} {N : Fin m → ℕ} (σ₀ : ℝ)
    (p : ∀ a : Fin m, Fin (N a) → ℝ) (a : Fin m) :
    Matrix (Fin (totVol N)) (Fin (totVol N)) ℝ :=
  axisDiffMatrix N a (satPenaltyMatrix σ₀ (p a))

theorem axisSatPenalty_def {m : ℕ} {N : Fin m → ℕ} (σ₀ : ℝ) (p : ∀ a : Fin m, Fin (N a) → ℝ)
    (a : Fin m) :
    axisSatPenalty σ₀ p a = axisDiffMatrix N a (satPenaltyMatrix σ₀ (p a)) := rfl

@[simp, grind =]
theorem axisSatPenalty_apply {m : ℕ} {N : Fin m → ℕ} (σ₀ : ℝ) (p : ∀ a : Fin m, Fin (N a) → ℝ)
    (a : Fin m) (r c : Fin (totVol N)) :
    axisSatPenalty σ₀ p a r c =
      if r = c ∧ ((Matrix.lexMultiIndexEquiv N).symm r a).val = 0 then
        σ₀ * (p a ((Matrix.lexMultiIndexEquiv N).symm r a))⁻¹
      else 0 := by
  rw [axisSatPenalty_def, satPenaltyMatrix_eq_diagonal, axisDiffMatrix_diagonal_apply]
  by_cases hrc : r = c <;> simp [hrc]

@[simp]
theorem axisSatPenalty_transpose {m : ℕ} {N : Fin m → ℕ} (σ₀ : ℝ)
    (p : ∀ a : Fin m, Fin (N a) → ℝ) (a : Fin m) :
    (axisSatPenalty σ₀ p a)ᵀ = axisSatPenalty σ₀ p a := by
  rw [axisSatPenalty_def, axisDiffMatrix_transpose, satPenaltyMatrix_eq_diagonal,
    Matrix.diagonal_transpose]

/-- Linear part $\mathds{D}_a + \mathds{S}_a$ of the SAT-regularized derivative along axis `a`. -/
noncomputable def axisSatDiffLinear {m : ℕ} {N : Fin m → ℕ} (σ₀ : ℝ)
    (p : ∀ a : Fin m, Fin (N a) → ℝ) (a : Fin m) (D : Matrix (Fin (N a)) (Fin (N a)) ℝ) :
    Matrix (Fin (totVol N)) (Fin (totVol N)) ℝ :=
  axisDiffMatrix N a D + axisSatPenalty σ₀ p a

theorem axisSatDiffLinear_def {m : ℕ} {N : Fin m → ℕ} (σ₀ : ℝ) (p : ∀ a : Fin m, Fin (N a) → ℝ)
    (a : Fin m) (D : Matrix (Fin (N a)) (Fin (N a)) ℝ) :
    axisSatDiffLinear σ₀ p a D = axisDiffMatrix N a D + axisSatPenalty σ₀ p a := rfl

/-- Reduction of `axisSatDiffLinear` to `axisDiffMatrix` applied to `satDiffLinear`. -/
theorem axisSatDiffLinear_eq_axisDiffMatrix {m : ℕ} {N : Fin m → ℕ} (σ₀ : ℝ)
    (p : ∀ a : Fin m, Fin (N a) → ℝ) (a : Fin m) (D : Matrix (Fin (N a)) (Fin (N a)) ℝ) :
    axisSatDiffLinear σ₀ p a D = axisDiffMatrix N a (satDiffLinear σ₀ (p a) D) := by
  rw [axisSatDiffLinear_def, axisSatPenalty_def, satDiffLinear_def, axisDiffMatrix_add]

/-- Complex embedding `(axisSatDiffLinear σ₀ p a D).map Complex.ofReal` reduces to `axisDiffMatrix`
of `(satDiffLinear σ₀ (p a) D).map Complex.ofReal`. -/
@[simp]
theorem axisSatDiffLinear_map_complex {m : ℕ} {N : Fin m → ℕ} (σ₀ : ℝ)
    (p : ∀ a : Fin m, Fin (N a) → ℝ) (a : Fin m) (D : Matrix (Fin (N a)) (Fin (N a)) ℝ) :
    (axisSatDiffLinear σ₀ p a D).map Complex.ofReal =
      axisDiffMatrix N a ((satDiffLinear σ₀ (p a) D).map Complex.ofReal) := by
  rw [axisSatDiffLinear_eq_axisDiffMatrix]
  exact axisDiffMatrix_map N a Complex.ofRealHom (satDiffLinear σ₀ (p a) D)

/-- Affine SAT-regularized derivative operator
$\bar{\mathds{D}}_a^f \bm{f} = (\mathds{D}_a + \mathds{S}_a)\bm{f} -
\mathds{S}_a \bm{f}_{\mathrm{bnd}}$. -/
noncomputable def axisSatOp {m : ℕ} {N : Fin m → ℕ} (σ₀ : ℝ) (p : ∀ a : Fin m, Fin (N a) → ℝ)
    (a : Fin m) (D : Matrix (Fin (N a)) (Fin (N a)) ℝ) (fBnd f : Fin (totVol N) → ℝ) :
    Fin (totVol N) → ℝ :=
  axisSatDiffLinear σ₀ p a D *ᵥ f - axisSatPenalty σ₀ p a *ᵥ fBnd

theorem axisSatOp_def {m : ℕ} {N : Fin m → ℕ} (σ₀ : ℝ) (p : ∀ a : Fin m, Fin (N a) → ℝ)
    (a : Fin m) (D : Matrix (Fin (N a)) (Fin (N a)) ℝ) (fBnd f : Fin (totVol N) → ℝ) :
    axisSatOp σ₀ p a D fBnd f = axisSatDiffLinear σ₀ p a D *ᵥ f - axisSatPenalty σ₀ p a *ᵥ fBnd :=
  rfl

/-- Penalty-difference form $\bar{\mathds{D}}_a^f \bm{f} = \mathds{D}_a \bm{f} +
\mathds{S}_a (\bm{f} - \bm{f}_{\mathrm{bnd}})$. -/
theorem axisSatOp_eq_add {m : ℕ} {N : Fin m → ℕ} (σ₀ : ℝ) (p : ∀ a : Fin m, Fin (N a) → ℝ)
    (a : Fin m) (D : Matrix (Fin (N a)) (Fin (N a)) ℝ) (fBnd f : Fin (totVol N) → ℝ) :
    axisSatOp σ₀ p a D fBnd f =
      axisDiffMatrix N a D *ᵥ f + axisSatPenalty σ₀ p a *ᵥ (f - fBnd) := by
  rw [axisSatOp_def, axisSatDiffLinear_def, Matrix.add_mulVec, Matrix.mulVec_sub]; abel

/-- Shifting both `f` and `fBnd` by a global constant leaves `axisSatOp` invariant whenever
`D *ᵥ 1 = 0`. -/
theorem axisSatOp_add_const {m : ℕ} {N : Fin m → ℕ} (σ₀ : ℝ) (p : ∀ a : Fin m, Fin (N a) → ℝ)
    (a : Fin m) {D : Matrix (Fin (N a)) (Fin (N a)) ℝ} (hD : D *ᵥ (fun _ ↦ 1) = 0)
    (fBnd f : Fin (totVol N) → ℝ) (c : ℝ) :
    axisSatOp σ₀ p a D (fBnd + fun _ ↦ c) (f + fun _ ↦ c) = axisSatOp σ₀ p a D fBnd f := by
  rw [axisSatOp_eq_add, axisSatOp_eq_add, Matrix.mulVec_add,
    axisDiffMatrix_mulVec_const N a hD c, add_zero,
    show (f + fun _ ↦ c) - (fBnd + fun _ ↦ c) = f - fBnd by
      ext k; simp only [Pi.sub_apply, Pi.add_apply]; ring]

/-- When `f` and `fBnd` equal the same constant `c`, `axisSatOp` vanishes if `D *ᵥ 1 = 0`. -/
theorem axisSatOp_const {m : ℕ} {N : Fin m → ℕ} (σ₀ : ℝ) (p : ∀ a : Fin m, Fin (N a) → ℝ)
    (a : Fin m) {D : Matrix (Fin (N a)) (Fin (N a)) ℝ} (hD : D *ᵥ (fun _ ↦ 1) = 0) (c : ℝ) :
    axisSatOp σ₀ p a D (fun _ ↦ c) (fun _ ↦ c) = 0 := by
  rw [axisSatOp_eq_add, sub_self, Matrix.mulVec_zero, add_zero,
    axisDiffMatrix_mulVec_const N a hD c]

/-- Block matrix representation of `axisSatOp` in `(totVol N + 1)`-dimensional affine coordinates:
`[[D_a + S_a, -S_a f_bnd], [0, 1]]`. -/
noncomputable def axisSatAffineBlockMatrix {m : ℕ} {N : Fin m → ℕ} (σ₀ : ℝ)
    (p : ∀ a : Fin m, Fin (N a) → ℝ) (a : Fin m) (D : Matrix (Fin (N a)) (Fin (N a)) ℝ)
    (fBnd : Fin (totVol N) → ℝ) :
    Matrix (Fin (totVol N + 1)) (Fin (totVol N + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases 1 (fun _ ↦ 0) j)
      (fun i₀ ↦ Fin.lastCases (-(axisSatPenalty σ₀ p a *ᵥ fBnd) i₀)
        (fun j₀ ↦ axisSatDiffLinear σ₀ p a D i₀ j₀) j)
      i

theorem axisSatAffineBlockMatrix_def {m : ℕ} {N : Fin m → ℕ} (σ₀ : ℝ)
    (p : ∀ a : Fin m, Fin (N a) → ℝ) (a : Fin m) (D : Matrix (Fin (N a)) (Fin (N a)) ℝ)
    (fBnd : Fin (totVol N) → ℝ) :
    axisSatAffineBlockMatrix σ₀ p a D fBnd = Matrix.of fun i j ↦
      Fin.lastCases
        (Fin.lastCases 1 (fun _ ↦ 0) j)
        (fun i₀ ↦ Fin.lastCases (-(axisSatPenalty σ₀ p a *ᵥ fBnd) i₀)
          (fun j₀ ↦ axisSatDiffLinear σ₀ p a D i₀ j₀) j)
        i := rfl

/-- Applying `axisSatAffineBlockMatrix` to `Fin.snoc f 1` computes
`Fin.snoc (axisSatOp σ₀ p a D fBnd f) 1`. -/
theorem axisSatAffineBlockMatrix_mulVec_snoc {m : ℕ} {N : Fin m → ℕ} (σ₀ : ℝ)
    (p : ∀ a : Fin m, Fin (N a) → ℝ) (a : Fin m) (D : Matrix (Fin (N a)) (Fin (N a)) ℝ)
    (fBnd f : Fin (totVol N) → ℝ) :
    axisSatAffineBlockMatrix σ₀ p a D fBnd *ᵥ Fin.snoc f 1 =
      Fin.snoc (axisSatOp σ₀ p a D fBnd f) 1 := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [axisSatAffineBlockMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  · intro i₀
    simp [axisSatAffineBlockMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
      axisSatOp_def, sub_eq_add_neg]

private lemma stiffnessMatrix_satPenaltyMatrix {n : ℕ} (σ₀ : ℝ) {p : Fin n → ℝ}
    (hp : ∀ i, p i ≠ 0) :
    stiffnessMatrix p (satPenaltyMatrix σ₀ p) =
      Matrix.diagonal fun i : Fin n ↦ if i.val = 0 then σ₀ else 0 := by
  ext i j; rw [stiffnessMatrix_apply, satPenaltyMatrix_eq_diagonal, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; by_cases hi0 : i.val = 0 <;> simp [hi0, mul_left_comm, mul_inv_cancel₀ (hp i)]
  · simp [hij]

/-- General SAT boundary-energy identity for arbitrary penalty parameter `σ₀`:
adding the SAT penalty shifts the `0`-boundary diagonal coefficient from `-1` to `2 * σ₀ - 1`. -/
theorem transpose_axisSatDiffLinear_mul_multiQuadMatrix_add {m : ℕ} {N : Fin m → ℕ} (σ₀ : ℝ)
    {p : ∀ a : Fin m, Fin (N a) → ℝ} (a : Fin m) {D : Matrix (Fin (N a)) (Fin (N a)) ℝ}
    (hN : 2 ≤ N a) (hp : ∀ i, p a i ≠ 0)
    (hsbp : stiffnessMatrix (p a) D + (stiffnessMatrix (p a) D)ᵀ = sbpBoundaryOp (N a)) :
    (axisSatDiffLinear σ₀ p a D)ᵀ * multiQuadMatrix p +
        multiQuadMatrix p * axisSatDiffLinear σ₀ p a D =
      multiQuadMatrix (Function.update p a (fun _ ↦ 1)) *
        (axisBoundaryAt N a ⟨N a - 1, by omega⟩ +
          (2 * σ₀ - 1) • axisBoundaryAt N a ⟨0, by omega⟩) := by
  rw [axisSatDiffLinear_eq_axisDiffMatrix, transpose_axisDiffMatrix_mul_multiQuadMatrix_add_aux]
  have hstiff :
      stiffnessMatrix (p a) (satDiffLinear σ₀ (p a) D) +
          (stiffnessMatrix (p a) (satDiffLinear σ₀ (p a) D))ᵀ =
        Matrix.diagonal (Pi.single ⟨N a - 1, by omega⟩ 1) +
          (2 * σ₀ - 1) • Matrix.diagonal (Pi.single ⟨0, by omega⟩ 1) := by
    have hadd : stiffnessMatrix (p a) (satDiffLinear σ₀ (p a) D) =
        stiffnessMatrix (p a) D + stiffnessMatrix (p a) (satPenaltyMatrix σ₀ (p a)) := by
      rw [satDiffLinear_def, stiffnessMatrix_def, stiffnessMatrix_def, stiffnessMatrix_def,
        Matrix.mul_add]
    rw [hadd, Matrix.transpose_add, add_add_add_comm, hsbp, sbpBoundaryOp_eq_single_sub hN,
      stiffnessMatrix_satPenaltyMatrix σ₀ hp, Matrix.diagonal_transpose]
    have h0N : (0 : ℕ) ≠ N a - 1 := by omega
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi0 : i.val = 0
      · simp [Pi.single_apply, Fin.ext_iff, hi0, h0N]; ring
      · by_cases hiN : i.val = N a - 1
        · simp [Pi.single_apply, Fin.ext_iff, hiN, h0N.symm]
        · simp [Pi.single_apply, Fin.ext_iff, hi0, hiN]
    · simp [hij]
  rw [hstiff, Matrix.iteratedLexKronecker_update_add, Matrix.iteratedLexKronecker_update_smul,
    Matrix.mul_add, Matrix.mul_smul,
    iteratedLexKronecker_update_diagonal_mul_axisBoundaryAt,
    iteratedLexKronecker_update_diagonal_mul_axisBoundaryAt]

/-- **SAT Boundary-Cancellation Theorem** (`σ₀ = 1`): adding `axisSatPenalty 1 p a` cancels the
negative `-1` boundary term at `i_a = 0` in `sbpBoundaryOp (N a)`, replacing `-1` with `+1` so
$\bar{\mathds{D}}_a^T \mathds{H} + \mathds{H} \bar{\mathds{D}}_a$ equals the positive-semidefinite
sum of the `N a - 1` and `0` face operators. -/
theorem transpose_axisSatDiffLinear_mul_multiQuadMatrix {m : ℕ} {N : Fin m → ℕ}
    {p : ∀ a : Fin m, Fin (N a) → ℝ} (a : Fin m) {D : Matrix (Fin (N a)) (Fin (N a)) ℝ}
    (hN : 2 ≤ N a) (hp : ∀ i, p a i ≠ 0)
    (hsbp : stiffnessMatrix (p a) D + (stiffnessMatrix (p a) D)ᵀ = sbpBoundaryOp (N a)) :
    (axisSatDiffLinear 1 p a D)ᵀ * multiQuadMatrix p +
        multiQuadMatrix p * axisSatDiffLinear 1 p a D =
      multiQuadMatrix (Function.update p a (fun _ ↦ 1)) *
        (axisBoundaryAt N a ⟨N a - 1, by omega⟩ + axisBoundaryAt N a ⟨0, by omega⟩) := by
  have h := transpose_axisSatDiffLinear_mul_multiQuadMatrix_add 1 a hN hp hsbp
  norm_num at h; exact h

/-- Positive semidefiniteness of the bilinear form
$u^T \mathds{H} \bar{\mathds{D}}_a u \ge 0$ for `σ₀ = 1` when weights are nonnegative. -/
theorem dotProduct_multiQuadMatrix_axisSatDiffLinear_nonneg {d : ℕ} {N : Fin (d + 1) → ℕ}
    {p : ∀ a : Fin (d + 1), Fin (N a) → ℝ} (a : Fin (d + 1))
    {D : Matrix (Fin (N a)) (Fin (N a)) ℝ} (hN : 2 ≤ N a) (hp_nonneg : ∀ b i, 0 ≤ p b i)
    (hp : ∀ i, p a i ≠ 0)
    (hsbp : stiffnessMatrix (p a) D + (stiffnessMatrix (p a) D)ᵀ = sbpBoundaryOp (N a))
    (u : Fin (totVol N) → ℝ) :
    0 ≤ u ⬝ᵥ (multiQuadMatrix p *ᵥ (axisSatDiffLinear 1 p a D *ᵥ u)) := by
  have h1 : u ⬝ᵥ ((axisSatDiffLinear 1 p a D)ᵀ *ᵥ (multiQuadMatrix p *ᵥ u)) =
      u ⬝ᵥ (multiQuadMatrix p *ᵥ (axisSatDiffLinear 1 p a D *ᵥ u)) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    conv_lhs => arg 1; rw [← Matrix.vecMul_transpose, multiQuadMatrix_transpose]
    rw [← Matrix.dotProduct_mulVec]
  have hsum : 2 * (u ⬝ᵥ (multiQuadMatrix p *ᵥ (axisSatDiffLinear 1 p a D *ᵥ u))) =
      u ⬝ᵥ ((multiQuadMatrix (Function.update p a (fun _ ↦ 1)) *
        (axisBoundaryAt N a ⟨N a - 1, by omega⟩ + axisBoundaryAt N a ⟨0, by omega⟩)) *ᵥ u) := by
    rw [← transpose_axisSatDiffLinear_mul_multiQuadMatrix a hN hp hsbp, Matrix.add_mulVec,
      dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, two_mul]
  rw [Matrix.mul_add, ← sliceLift_mul_transverseQuad_mul_sliceExtract p a ⟨N a - 1, by omega⟩,
    ← sliceLift_mul_transverseQuad_mul_sliceExtract p a ⟨0, by omega⟩, Matrix.add_mulVec,
    dotProduct_add] at hsum
  have hface : ∀ j : Fin (N a),
      0 ≤ u ⬝ᵥ ((sliceLift N a j * multiQuadMatrix (fun b : Fin d ↦ p (a.succAbove b)) *
        sliceExtract N a j) *ᵥ u) := fun j ↦ by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sliceLift_def,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct, multiQuadMatrix_def]
    simp_rw [Matrix.mulVec_diagonal]
    refine Finset.sum_nonneg fun s _ ↦ ?_
    have hw : 0 ≤ multiQuadWeights (fun b : Fin d ↦ p (a.succAbove b)) s :=
      multiQuadWeights_nonneg (fun b i ↦ hp_nonneg _ i) s
    nlinarith [mul_self_nonneg ((sliceExtract N a j *ᵥ u) s)]
  linarith [hface ⟨N a - 1, by omega⟩, hface ⟨0, by omega⟩]

/-- Exact `0`-boundary annihilation at penalty weight `σ₀ = 1 / 2`: the `0`-boundary term cancels
to `0` identically, leaving solely the `N a - 1` boundary face. -/
theorem transpose_axisSatDiffLinear_half_mul_multiQuadMatrix {m : ℕ} {N : Fin m → ℕ}
    {p : ∀ a : Fin m, Fin (N a) → ℝ} (a : Fin m) {D : Matrix (Fin (N a)) (Fin (N a)) ℝ}
    (hN : 2 ≤ N a) (hp : ∀ i, p a i ≠ 0)
    (hsbp : stiffnessMatrix (p a) D + (stiffnessMatrix (p a) D)ᵀ = sbpBoundaryOp (N a)) :
    (axisSatDiffLinear (1 / 2) p a D)ᵀ * multiQuadMatrix p +
        multiQuadMatrix p * axisSatDiffLinear (1 / 2) p a D =
      multiQuadMatrix (Function.update p a (fun _ ↦ 1)) *
        axisBoundaryAt N a ⟨N a - 1, by omega⟩ := by
  have h := transpose_axisSatDiffLinear_mul_multiQuadMatrix_add (1 / 2) a hN hp hsbp
  norm_num at h; exact h

/-- **Eigenvalue lift** over any commutative semiring `R`: if `v` is an eigenvector of `A` with
eigenvalue `μ`, then `Matrix.iteratedSemiTensorVec (Function.update x a v)` is an eigenvector of
`axisDiffMatrix N a A` with eigenvalue `μ`. -/
theorem axisDiffMatrix_mulVec_lift {m : ℕ} {N : Fin m → ℕ} (a : Fin m)
    {R : Type*} [CommSemiring R] (A : Matrix (Fin (N a)) (Fin (N a)) R)
    (v : Fin (N a) → R) (μ : R) (hv : A *ᵥ v = μ • v) (x : ∀ b : Fin m, Fin (N b) → R) :
    axisDiffMatrix N a A *ᵥ Matrix.iteratedSemiTensorVec (Function.update x a v) =
      μ • Matrix.iteratedSemiTensorVec (Function.update x a v) := by
  rw [axisDiffMatrix_mulVec_iteratedSemiTensorVec, Function.update_self, hv,
    Function.update_idem, Matrix.iteratedSemiTensorVec_update_smul]

/-- **Complex eigenvalue lift for SAT-regularized operators**: any complex eigenvector `(v, μ)` of
`(satDiffLinear σ₀ (p a) D).map Complex.ofReal` lifts via rank-one tensor products to an eigenvector
of `(axisSatDiffLinear σ₀ p a D).map Complex.ofReal`. -/
theorem axisSatDiffLinear_mulVec_lift {m : ℕ} {N : Fin m → ℕ} (σ₀ : ℝ)
    (p : ∀ a : Fin m, Fin (N a) → ℝ) (a : Fin m) (D : Matrix (Fin (N a)) (Fin (N a)) ℝ)
    (v : Fin (N a) → ℂ) (μ : ℂ)
    (hv : (satDiffLinear σ₀ (p a) D).map Complex.ofReal *ᵥ v = μ • v)
    (x : ∀ b : Fin m, Fin (N b) → ℂ) :
    (axisSatDiffLinear σ₀ p a D).map Complex.ofReal *ᵥ
        Matrix.iteratedSemiTensorVec (Function.update x a v) =
      μ • Matrix.iteratedSemiTensorVec (Function.update x a v) := by
  rw [axisSatDiffLinear_map_complex]
  exact axisDiffMatrix_mulVec_lift a ((satDiffLinear σ₀ (p a) D).map Complex.ofReal) v μ hv x

end SliceAndSAT

/-! ### 3. Discrete Dirac Delta and Spatial Integration ($\mathds{H}_\sigma$) -/

section DiscreteDeltaAndSpatialIntegration

/-- One-dimensional discrete Dirac delta $\mathfrak{d}^a[j] = \mathbb{h}_a^{-1} \mathbf{e}_j^a$
dual to the quadrature weights `p`. -/
noncomputable def discreteDelta1D {n : ℕ} (p : Fin n → ℝ) (j : Fin n) : Fin n → ℝ :=
  fun i ↦ if i = j then (p j)⁻¹ else 0

theorem discreteDelta1D_def {n : ℕ} (p : Fin n → ℝ) (j : Fin n) :
    discreteDelta1D p j = fun i ↦ if i = j then (p j)⁻¹ else 0 := rfl

@[simp, grind =]
theorem discreteDelta1D_apply {n : ℕ} (p : Fin n → ℝ) (j i : Fin n) :
    discreteDelta1D p j i = if i = j then (p j)⁻¹ else 0 := rfl

/-- Recovery $\mathfrak{d}^a[j] = \mathrm{diag}(p)^{-1} \mathbf{e}_j$ for nonzero weights. -/
theorem discreteDelta1D_eq_inv_diagonal_mulVec {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, p i ≠ 0)
    (j : Fin n) :
    (Matrix.diagonal p)⁻¹ *ᵥ Pi.single j 1 = discreteDelta1D p j := by
  have hinv : (Matrix.diagonal p)⁻¹ = Matrix.diagonal (fun i ↦ (p i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]; ext r c
    by_cases h : r = c
    · subst h; rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_inv_cancel₀ (hp r)]
    · simp [h]
  rw [hinv]; ext i
  rw [Matrix.mulVec_diagonal, Pi.single_apply, discreteDelta1D_apply]
  by_cases h : i = j <;> simp [h]

/-- Exact Dirac action $\mathrm{diag}(p)\,\mathfrak{d}^a[j] = \mathbf{e}_j$ for nonzero weights. -/
theorem diagonal_mulVec_discreteDelta1D {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, p i ≠ 0) (j : Fin n) :
    Matrix.diagonal p *ᵥ discreteDelta1D p j = Pi.single j 1 := by
  ext i; rw [Matrix.mulVec_diagonal, discreteDelta1D_apply, Pi.single_apply]
  by_cases h : i = j
  · subst h; simp [mul_inv_cancel₀ (hp i)]
  · simp [h]

/-- Multidimensional discrete Dirac delta $\mathfrak{d}[k] = \mathds{H}^{-1} \mathbf{e}_k$
dual to `multiQuadMatrix p`. -/
noncomputable def discreteDelta {m : ℕ} {N : Fin m → ℕ} (p : ∀ a : Fin m, Fin (N a) → ℝ)
    (k : Fin (totVol N)) : Fin (totVol N) → ℝ :=
  fun i ↦ if i = k then (multiQuadWeights p k)⁻¹ else 0

theorem discreteDelta_def {m : ℕ} {N : Fin m → ℕ} (p : ∀ a : Fin m, Fin (N a) → ℝ)
    (k : Fin (totVol N)) :
    discreteDelta p k = fun i ↦ if i = k then (multiQuadWeights p k)⁻¹ else 0 := rfl

@[simp, grind =]
theorem discreteDelta_apply {m : ℕ} {N : Fin m → ℕ} (p : ∀ a : Fin m, Fin (N a) → ℝ)
    (k i : Fin (totVol N)) :
    discreteDelta p k i = if i = k then (multiQuadWeights p k)⁻¹ else 0 := rfl

/-- Kronecker tensor factorization of `discreteDelta p k` into 1D discrete deltas. -/
theorem discreteDelta_eq_iteratedSemiTensorVec {m : ℕ} {N : Fin m → ℕ}
    (p : ∀ a : Fin m, Fin (N a) → ℝ) (k : Fin (totVol N)) :
    discreteDelta p k =
      Matrix.iteratedSemiTensorVec
        (fun a ↦ discreteDelta1D (p a) ((Matrix.lexMultiIndexEquiv N).symm k a)) := by
  ext i
  rw [discreteDelta_apply, Matrix.iteratedSemiTensorVec_apply]
  by_cases hik : i = k
  · subst hik; simp [multiQuadWeights_apply, Finset.prod_inv_distrib]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hik]
    have hne : (Matrix.lexMultiIndexEquiv N).symm i ≠ (Matrix.lexMultiIndexEquiv N).symm k :=
      fun h ↦ hik ((Matrix.lexMultiIndexEquiv N).symm.injective h)
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hne
    exact (Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])).symm

/-- Reproducing property of the multidimensional discrete Dirac delta:
$\bm{u}^T \mathds{H} \mathfrak{d}[k] = u_k$ whenever all 1D weights are nonzero. -/
theorem dotProduct_multiQuadMatrix_discreteDelta {m : ℕ} {N : Fin m → ℕ}
    {p : ∀ a : Fin m, Fin (N a) → ℝ} (hp : ∀ a i, p a i ≠ 0) (u : Fin (totVol N) → ℝ)
    (k : Fin (totVol N)) :
    u ⬝ᵥ (multiQuadMatrix p *ᵥ discreteDelta p k) = u k := by
  simp only [dotProduct, multiQuadMatrix_def, Matrix.mulVec_diagonal, discreteDelta_apply]
  rw [Finset.sum_eq_single k]
  · simp only [↓reduceIte]
    rw [mul_inv_cancel₀ (multiQuadWeights_ne_zero hp k), mul_one]
  · intro i _ hi; simp [hi]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Spatial quadrature weights $\bm{h}_\sigma$ formed over all spatial axes `a.succ`
(`a : Fin d`) of a `(d + 1)`-dimensional grid. -/
def spatialWeights {d : ℕ} {N : Fin (d + 1) → ℕ} (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ) :
    Fin (totVol (fun a : Fin d ↦ N a.succ)) → ℝ :=
  multiQuadWeights (fun a : Fin d ↦ p a.succ)

theorem spatialWeights_def {d : ℕ} {N : Fin (d + 1) → ℕ}
    (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ) :
    spatialWeights p = multiQuadWeights (fun a : Fin d ↦ p a.succ) := rfl

@[simp, grind =]
theorem spatialWeights_apply {d : ℕ} {N : Fin (d + 1) → ℕ}
    (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ) (s : Fin (totVol (fun a : Fin d ↦ N a.succ))) :
    spatialWeights p s =
      ∏ a : Fin d, p a.succ ((Matrix.lexMultiIndexEquiv (fun a : Fin d ↦ N a.succ)).symm s a) :=
  multiQuadWeights_apply (fun a : Fin d ↦ p a.succ) s

/-- Strict positivity of spatial quadrature weights whenever all spatial 1D weights are positive. -/
theorem spatialWeights_pos {d : ℕ} {N : Fin (d + 1) → ℕ} {p : ∀ a : Fin (d + 1), Fin (N a) → ℝ}
    (hp : ∀ (a : Fin d) i, 0 < p a.succ i) (s : Fin (totVol (fun a : Fin d ↦ N a.succ))) :
    0 < spatialWeights p s :=
  multiQuadWeights_pos hp s

/-- Spatial integration matrix $\mathds{H}_\sigma \in \mathbb{R}^{N_0 \times \mathtt{TotVol}}$
integrating out the $d$ spatial axes `1, ..., d` at each temporal slice `t : Fin (N 0)`. -/
def spatialIntegrateMatrix {d : ℕ} {N : Fin (d + 1) → ℕ}
    (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ) :
    Matrix (Fin (N 0)) (Fin (totVol N)) ℝ :=
  Matrix.of fun t k ↦
    if (Matrix.lexMultiIndexEquiv N).symm k 0 = t then
      spatialWeights p
        (Matrix.lexMultiIndexEquiv (fun a : Fin d ↦ N a.succ)
          (fun a ↦ (Matrix.lexMultiIndexEquiv N).symm k a.succ))
    else 0

theorem spatialIntegrateMatrix_def {d : ℕ} {N : Fin (d + 1) → ℕ}
    (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ) :
    spatialIntegrateMatrix p = Matrix.of fun t k ↦
      if (Matrix.lexMultiIndexEquiv N).symm k 0 = t then
        spatialWeights p
          (Matrix.lexMultiIndexEquiv (fun a : Fin d ↦ N a.succ)
            (fun a ↦ (Matrix.lexMultiIndexEquiv N).symm k a.succ))
      else 0 := rfl

@[simp, grind =]
theorem spatialIntegrateMatrix_apply {d : ℕ} {N : Fin (d + 1) → ℕ}
    (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ) (t : Fin (N 0)) (k : Fin (totVol N)) :
    spatialIntegrateMatrix p t k =
      if (Matrix.lexMultiIndexEquiv N).symm k 0 = t then
        spatialWeights p
          (Matrix.lexMultiIndexEquiv (fun a : Fin d ↦ N a.succ)
            (fun a ↦ (Matrix.lexMultiIndexEquiv N).symm k a.succ))
      else 0 := rfl

/-- Spatial slice integral $\mathds{H}_\sigma \bm{u} \in \mathbb{R}^{N_0}$ evaluating the
spatial quadrature sum on each temporal slice `t : Fin (N 0)`. -/
def spatialIntegrate {d : ℕ} {N : Fin (d + 1) → ℕ} (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ)
    (u : Fin (totVol N) → ℝ) : Fin (N 0) → ℝ :=
  spatialIntegrateMatrix p *ᵥ u

theorem spatialIntegrate_def {d : ℕ} {N : Fin (d + 1) → ℕ}
    (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ) (u : Fin (totVol N) → ℝ) :
    spatialIntegrate p u = spatialIntegrateMatrix p *ᵥ u := rfl

/-- Explicit multi-index sum evaluation of `spatialIntegrate p u t`. -/
theorem spatialIntegrate_apply {d : ℕ} {N : Fin (d + 1) → ℕ}
    (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ) (u : Fin (totVol N) → ℝ) (t : Fin (N 0)) :
    spatialIntegrate p u t =
      ∑ idx' : (∀ a : Fin d, Fin (N a.succ)),
        (∏ a : Fin d, p a.succ (idx' a)) * u (Matrix.lexMultiIndexEquiv N (Fin.cons t idx')) := by
  rw [spatialIntegrate_def, Matrix.mulVec, dotProduct, ← (Matrix.lexMultiIndexEquiv N).sum_comp]
  have hsplit : ∀ idx : (∀ a : Fin (d + 1), Fin (N a)),
      idx = Fin.cons (idx 0) (fun a : Fin d ↦ idx a.succ) := fun idx ↦ by
    ext a; refine Fin.cases rfl (fun _ ↦ rfl) a
  let e : (∀ a : Fin (d + 1), Fin (N a)) ≃ Fin (N 0) × (∀ a : Fin d, Fin (N a.succ)) :=
    { toFun idx := (idx 0, fun a ↦ idx a.succ), invFun q := Fin.cons q.1 q.2,
      left_inv idx := (hsplit idx).symm, right_inv _ := Prod.ext rfl rfl }
  have hbij :
      (∑ idx : (∀ a : Fin (d + 1), Fin (N a)),
        spatialIntegrateMatrix p t (Matrix.lexMultiIndexEquiv N idx) *
          u (Matrix.lexMultiIndexEquiv N idx)) =
        ∑ t' : Fin (N 0), ∑ idx' : (∀ a : Fin d, Fin (N a.succ)),
          spatialIntegrateMatrix p t (Matrix.lexMultiIndexEquiv N (Fin.cons t' idx')) *
            u (Matrix.lexMultiIndexEquiv N (Fin.cons t' idx')) := by
    have h1 := Fintype.sum_equiv e
      (fun idx ↦ spatialIntegrateMatrix p t (Matrix.lexMultiIndexEquiv N idx) *
        u (Matrix.lexMultiIndexEquiv N idx))
      (fun q ↦ spatialIntegrateMatrix p t (Matrix.lexMultiIndexEquiv N (Fin.cons q.1 q.2)) *
        u (Matrix.lexMultiIndexEquiv N (Fin.cons q.1 q.2)))
      fun idx ↦ by dsimp only [e]; congr 3 <;> exact hsplit idx
    exact h1.trans (Fintype.sum_prod_type _)
  rw [hbij, Finset.sum_eq_single t]
  · refine Finset.sum_congr rfl fun idx' _ ↦ ?_
    simp [spatialIntegrateMatrix_apply]
  · intro t' _ ht'
    exact Finset.sum_eq_zero fun idx' _ ↦ by simp [spatialIntegrateMatrix_apply, ht']
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma succAbove_zero_apply {d : ℕ} (b : Fin d) :
    (0 : Fin (d + 1)).succAbove b = b.succ :=
  congrFun Fin.succAbove_zero b

/-- Reindexing equality between `(0 : Fin (d + 1)).succAbove`-indexed and `.succ`-indexed total
spatial grid sizes. -/
theorem totVol_succAbove_zero {d : ℕ} (N : Fin (d + 1) → ℕ) :
    totVol (fun b : Fin d ↦ N ((0 : Fin (d + 1)).succAbove b)) =
      totVol (fun a : Fin d ↦ N a.succ) :=
  Finset.prod_congr rfl fun b _ ↦ congrArg N (succAbove_zero_apply b)

/-- Slice-extraction formula for `spatialIntegrate p u t`: contracting `spatialWeights p` against
`sliceExtract N 0 t *ᵥ u`. -/
theorem spatialIntegrate_mulVec_sliceExtract {d : ℕ} {N : Fin (d + 1) → ℕ}
    (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ) (u : Fin (totVol N) → ℝ) (t : Fin (N 0)) :
    spatialIntegrate p u t =
      spatialWeights p ⬝ᵥ
        ((sliceExtract N 0 t *ᵥ u) ∘ finCongr (totVol_succAbove_zero N).symm) := by
  rw [spatialIntegrate_apply, dotProduct,
    ← (Matrix.lexMultiIndexEquiv (fun a : Fin d ↦ N a.succ)).sum_comp]
  refine Finset.sum_congr rfl fun idx' _ ↦ ?_
  rw [spatialWeights_def, multiQuadWeights_lex, Function.comp_apply, sliceExtract_mulVec_apply]
  congr 2
  let idx'_cast : ∀ b : Fin d, Fin (N ((0 : Fin (d + 1)).succAbove b)) :=
    fun b ↦ Fin.cast (congrArg N (succAbove_zero_apply b).symm) (idx' b)
  have hcast :
      finCongr (totVol_succAbove_zero N).symm
          (Matrix.lexMultiIndexEquiv (fun a : Fin d ↦ N a.succ) idx') =
        Matrix.lexMultiIndexEquiv (fun b : Fin d ↦ N ((0 : Fin (d + 1)).succAbove b))
          idx'_cast := by
    ext
    simp only [finCongr_apply, Fin.val_cast, Matrix.lexMultiIndexEquiv_val, Matrix.lexStride_def]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [idx'_cast, Fin.val_cast]; congr 1
  rw [hcast, Equiv.symm_apply_apply]
  congr 1
  ext c
  cases c using Fin.cases with
  | zero => simp
  | succ a =>
    have hcs : Fin.cons (α := fun x ↦ Fin (N x)) t idx' a.succ = idx' a :=
      Fin.cons_succ (α := fun x ↦ Fin (N x)) t idx' a
    rw [hcs]
    calc (idx' a).val = (idx'_cast a).val := rfl
      _ = ((0 : Fin (d + 1)).insertNth (α := fun x ↦ Fin (N x)) t idx'_cast
            ((0 : Fin (d + 1)).succAbove a)).val := by rw [Fin.insertNth_apply_succAbove]
      _ = ((0 : Fin (d + 1)).insertNth (α := fun x ↦ Fin (N x)) t idx'_cast a.succ).val :=
            congrArg (fun x ↦ ((0 : Fin (d + 1)).insertNth (α := fun x ↦ Fin (N x)) t
              idx'_cast x).val) (succAbove_zero_apply a)

/-- Matrix commutation $\mathds{H}_\sigma \mathds{D}_0 = D_0 \mathds{H}_\sigma$ between spatial
integration and any axis-`0` temporal operator. -/
theorem spatialIntegrateMatrix_mul_axisDiffMatrix_zero {d : ℕ} {N : Fin (d + 1) → ℕ}
    (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ) (D : Matrix (Fin (N 0)) (Fin (N 0)) ℝ) :
    spatialIntegrateMatrix p * axisDiffMatrix N 0 D = D * spatialIntegrateMatrix p := by
  ext t k
  obtain ⟨idx, rfl⟩ := (Matrix.lexMultiIndexEquiv N).surjective k
  rw [Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_single (Matrix.lexMultiIndexEquiv N (Fin.cons t (fun a ↦ idx a.succ)))]
  · rw [Finset.sum_eq_single (idx 0)]
    · simp only [spatialIntegrateMatrix_apply, axisDiffMatrix_lex, Equiv.symm_apply_apply,
        Fin.cons_zero, Fin.cons_succ, ↓reduceIte]
      have htrans : ∀ b : Fin (d + 1), b ≠ 0 →
          Fin.cons (α := fun x ↦ Fin (N x)) t (fun a : Fin d ↦ idx a.succ) b = idx b :=
        fun b hb ↦ by
          cases b using Fin.cases with
          | zero => exact absurd rfl hb
          | succ a => rfl
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd htrans h), mul_comm]
    · intro s _ hs; simp [spatialIntegrateMatrix_apply, hs.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro r _ hr
    obtain ⟨idx_r, rfl⟩ := (Matrix.lexMultiIndexEquiv N).surjective r
    by_cases hr0 : idx_r 0 = t
    · have hne : ¬ ∀ b : Fin (d + 1), b ≠ 0 → idx_r b = idx b := fun htrans ↦ hr (congrArg
        (Matrix.lexMultiIndexEquiv N)
        (funext (Fin.cases (motive := fun b ↦
            idx_r b = Fin.cons (α := fun x ↦ Fin (N x)) t (fun a ↦ idx a.succ) b)
          hr0 fun a ↦ htrans a.succ (Fin.succ_ne_zero a))))
      simp [hne]
    · simp [spatialIntegrateMatrix_apply, hr0]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **Temporal commutation of spatial integration**:
$\mathds{H}_\sigma (\mathds{D}_0 \bm{u}) = D_0 (\mathds{H}_\sigma \bm{u})$ for every `D` and `u`.
-/
theorem spatialIntegrate_axisDiffMatrix_zero {d : ℕ} {N : Fin (d + 1) → ℕ}
    (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ) (D : Matrix (Fin (N 0)) (Fin (N 0)) ℝ)
    (u : Fin (totVol N) → ℝ) :
    spatialIntegrate p (axisDiffMatrix N 0 D *ᵥ u) = D *ᵥ spatialIntegrate p u := by
  rw [spatialIntegrate_def, spatialIntegrate_def, Matrix.mulVec_mulVec,
    spatialIntegrateMatrix_mul_axisDiffMatrix_zero, ← Matrix.mulVec_mulVec]

/-- Indicator vector of time slice `t : Fin (N 0)`, equal to `1` when coordinate `0` is `t` and `0`
otherwise (constant across all spatial coordinates). -/
def sliceTimeLift {d : ℕ} (N : Fin (d + 1) → ℕ) (t : Fin (N 0)) : Fin (totVol N) → ℝ :=
  fun k ↦ if (Matrix.lexMultiIndexEquiv N).symm k 0 = t then 1 else 0

theorem sliceTimeLift_def {d : ℕ} (N : Fin (d + 1) → ℕ) (t : Fin (N 0)) :
    sliceTimeLift N t = fun k ↦ if (Matrix.lexMultiIndexEquiv N).symm k 0 = t then 1 else 0 := rfl

@[simp, grind =]
theorem sliceTimeLift_apply {d : ℕ} (N : Fin (d + 1) → ℕ) (t : Fin (N 0)) (k : Fin (totVol N)) :
    sliceTimeLift N t k = if (Matrix.lexMultiIndexEquiv N).symm k 0 = t then 1 else 0 := rfl

/-- Tensor-product factorization of `sliceTimeLift N t` separating time slice `t` from spatial
constants `1`. -/
theorem sliceTimeLift_eq_iteratedSemiTensorVec {d : ℕ} (N : Fin (d + 1) → ℕ) (t : Fin (N 0)) :
    sliceTimeLift N t =
      Matrix.iteratedSemiTensorVec
        (Function.update (β := fun a : Fin (d + 1) ↦ Fin (N a) → ℝ) (fun _ _ ↦ 1) 0
          (Pi.single t 1)) := by
  ext k
  rw [sliceTimeLift_apply, Matrix.iteratedSemiTensorVec_apply]
  conv_rhs => rw [Fin.prod_univ_succ]
  rw [Function.update_self, Pi.single_apply]
  have h1 : (∏ a : Fin d,
      Function.update (β := fun a : Fin (d + 1) ↦ Fin (N a) → ℝ) (fun _ _ ↦ 1) 0
        (Pi.single t 1) a.succ ((Matrix.lexMultiIndexEquiv N).symm k a.succ)) = 1 :=
    Finset.prod_eq_one fun a _ ↦ by rw [Function.update_of_ne (Fin.succ_ne_zero a)]
  rw [h1, mul_one, eq_comm]

/-- Pairing `sliceTimeLift N t` with `multiQuadMatrix p *ᵥ u` gives
`p 0 t * spatialIntegrate p u t`. -/
theorem dotProduct_sliceTimeLift_multiQuadMatrix {d : ℕ} {N : Fin (d + 1) → ℕ}
    (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ) (t : Fin (N 0)) (u : Fin (totVol N) → ℝ) :
    sliceTimeLift N t ⬝ᵥ (multiQuadMatrix p *ᵥ u) = p 0 t * spatialIntegrate p u t := by
  rw [dotProduct, multiQuadMatrix_def]; simp_rw [Matrix.mulVec_diagonal]
  rw [spatialIntegrate_def, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sliceTimeLift_apply, spatialIntegrateMatrix_apply]
  split_ifs with hk
  · rw [multiQuadWeights_apply, Fin.prod_univ_succ, hk, spatialWeights_def, multiQuadWeights_lex]
    ring
  · ring

/-- Whenever `D` annihilates constants along a spatial axis `a.succ`, `axisDiffMatrix N a.succ D`
annihilates `sliceTimeLift N t`. -/
theorem axisDiffMatrix_spatial_mulVec_sliceTimeLift {d : ℕ} (N : Fin (d + 1) → ℕ) (a : Fin d)
    {D : Matrix (Fin (N a.succ)) (Fin (N a.succ)) ℝ} (hD : D *ᵥ (fun _ ↦ 1) = 0)
    (t : Fin (N 0)) :
    axisDiffMatrix N a.succ D *ᵥ sliceTimeLift N t = 0 := by
  rw [sliceTimeLift_eq_iteratedSemiTensorVec, axisDiffMatrix_mulVec_iteratedSemiTensorVec,
    Function.update_of_ne (Fin.succ_ne_zero a), hD, Matrix.iteratedSemiTensorVec_update_zero]

/-- **Spatial annihilation on every time slice**: for any spatial axis `a.succ` with
`D *ᵥ 1 = 0`, pairing `sliceTimeLift N t` with `(axisDiffMatrix N a.succ D)ᵀ *ᵥ w` vanishes for
every vector `w`. -/
theorem dotProduct_sliceTimeLift_transpose_axisDiff_spatial {d : ℕ} (N : Fin (d + 1) → ℕ)
    (a : Fin d) {D : Matrix (Fin (N a.succ)) (Fin (N a.succ)) ℝ} (hD : D *ᵥ (fun _ ↦ 1) = 0)
    (t : Fin (N 0)) (w : Fin (totVol N) → ℝ) :
    sliceTimeLift N t ⬝ᵥ ((axisDiffMatrix N a.succ D)ᵀ *ᵥ w) = 0 := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    axisDiffMatrix_spatial_mulVec_sliceTimeLift N a hD t, zero_dotProduct]

/-- **Spatial SAT annihilation on a time slice**: for a SAT-regularized spatial operator
`axisSatDiffLinear σ₀ p a.succ D` with `D *ᵥ 1 = 0`, the time-slice dot product against
`(axisSatDiffLinear σ₀ p a.succ D)ᵀ *ᵥ w` vanishes whenever `w` vanishes on the `0`-face of
axis `a.succ` on time slice `t`. -/
theorem sliceTimeLift_dotProduct_transpose_axisSatDiffLinear_zero {d : ℕ}
    {N : Fin (d + 1) → ℕ} (σ₀ : ℝ) (p : ∀ b : Fin (d + 1), Fin (N b) → ℝ) (a : Fin d)
    {D : Matrix (Fin (N a.succ)) (Fin (N a.succ)) ℝ} (hD : D *ᵥ (fun _ ↦ 1) = 0)
    (t : Fin (N 0)) {w : Fin (totVol N) → ℝ}
    (hw : ∀ k : Fin (totVol N), (Matrix.lexMultiIndexEquiv N).symm k 0 = t →
      ((Matrix.lexMultiIndexEquiv N).symm k a.succ).val = 0 → w k = 0) :
    sliceTimeLift N t ⬝ᵥ ((axisSatDiffLinear σ₀ p a.succ D)ᵀ *ᵥ w) = 0 := by
  rw [axisSatDiffLinear_def, Matrix.transpose_add, Matrix.add_mulVec, dotProduct_add,
    dotProduct_sliceTimeLift_transpose_axisDiff_spatial N a hD t w, zero_add,
    axisSatPenalty_transpose, dotProduct]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [sliceTimeLift_apply]
  split_ifs with hkt
  · simp only [Matrix.mulVec, dotProduct, axisSatPenalty_apply]
    rw [one_mul, Finset.sum_eq_single k]
    · split_ifs with hk0
      · rw [hw k hkt hk0.2, mul_zero]
      · rw [zero_mul]
    · intro j _ hjk; simp [hjk.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [zero_mul]

end DiscreteDeltaAndSpatialIntegration

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete 2D sharpness witness (`N = ![2, 2]`, `p 0 = ![1, 1]`, `p 1 = ![1/2, 1/2]`) proving
$\mathds{H}^{-1}\mathds{E}_0^0 \ne \mathds{S}_0$ in $d \ge 1$ (`2 ≠ 1` at entry `(0, 0)`). -/
theorem sat_inv_multiQuadMatrix_ne_axisSatPenalty_witness :
    let N : Fin 2 → ℕ := ![2, 2]
    let p : ∀ a : Fin 2, Fin (N a) → ℝ := fun a ↦
      match a with
      | 0 => ![1, 1]
      | 1 => ![2⁻¹, 2⁻¹]
    (multiQuadMatrix p)⁻¹ * axisBoundaryAt N 0 ⟨0, by decide⟩ ≠ axisSatPenalty 1 p 0 := by
  intro N p heq
  have hp : ∀ a i, p a i ≠ 0 := fun a i ↦ by fin_cases a <;> fin_cases i <;> simp [p, N]
  have h00 := congrFun (congrFun heq ⟨0, by decide⟩) ⟨0, by decide⟩
  rw [multiQuadMatrix_inv hp, Matrix.diagonal_mul] at h00
  have hlex0 : (Matrix.lexMultiIndexEquiv N).symm ⟨0, by decide⟩ =
      fun a : Fin 2 ↦ ⟨0, by fin_cases a <;> decide⟩ := by
    apply (Matrix.lexMultiIndexEquiv N).symm_apply_eq.mpr
    ext; simp [Matrix.lexMultiIndexEquiv_val]
  have hw0 : multiQuadWeights p ⟨0, by decide⟩ = 2⁻¹ := by
    rw [multiQuadWeights_apply, Fin.prod_univ_two, hlex0]; simp [p, N]
  rw [axisBoundaryAt_apply, axisSatPenalty_apply, hw0] at h00
  simp only [hlex0] at h00
  simp [p, N] at h00

/-- Positive $(1+1)$-dimensional witness exercising the `PaperLib.Matrix.kroneckerReindex` bridge,
2D discrete SBP integration by parts (`axisDiffMatrix_discrete_ibp`), SAT boundary cancellation
(`transpose_axisSatDiffLinear_mul_multiQuadMatrix`), temporal commutation of spatial integration
(`spatialIntegrate_axisDiffMatrix_zero`), discrete Dirac delta reproduction
(`dotProduct_multiQuadMatrix_discreteDelta`), and spatial annihilation
(`dotProduct_sliceTimeLift_transpose_axisDiff_spatial`,
`sliceTimeLift_dotProduct_transpose_axisSatDiffLinear_zero`). -/
theorem tensorSAT_1p1D_positive_witness :
    let N : Fin 2 → ℕ := ![2, 2]
    let p : ∀ a : Fin 2, Fin (N a) → ℝ := fun a ↦
      match a with
      | 0 => trapezoidalWeights
      | 1 => ![1, 1]
    let D₀ : Matrix (Fin (N 0)) (Fin (N 0)) ℝ := trapezoidalDiff
    let D₁ : Matrix (Fin (N 1)) (Fin (N 1)) ℝ := (2⁻¹ : ℝ) • trapezoidalDiff
    let u : Fin (totVol N) → ℝ := ![1, 2, 3, 5]
    let v : Fin (totVol N) → ℝ := ![2, 1, 4, 3]
    Matrix.reindex (finCongr (Fin.prod_univ_two N)) (finCongr (Fin.prod_univ_two N))
        (axisDiffMatrix N 0 D₀) = PaperLib.Matrix.kroneckerReindex D₀ 1 ∧
      u ⬝ᵥ (multiQuadMatrix p *ᵥ (axisDiffMatrix N 0 D₀ *ᵥ v)) +
          u ⬝ᵥ ((axisDiffMatrix N 0 D₀)ᵀ *ᵥ (multiQuadMatrix p *ᵥ v)) =
        (sliceExtract N 0 ⟨1, by decide⟩ *ᵥ u) ⬝ᵥ
            (multiQuadMatrix (fun b : Fin 1 ↦ p ((0 : Fin 2).succAbove b)) *ᵥ
              (sliceExtract N 0 ⟨1, by decide⟩ *ᵥ v)) -
          (sliceExtract N 0 ⟨0, by decide⟩ *ᵥ u) ⬝ᵥ
            (multiQuadMatrix (fun b : Fin 1 ↦ p ((0 : Fin 2).succAbove b)) *ᵥ
              (sliceExtract N 0 ⟨0, by decide⟩ *ᵥ v)) ∧
      (axisSatDiffLinear 1 p 1 D₁)ᵀ * multiQuadMatrix p +
          multiQuadMatrix p * axisSatDiffLinear 1 p 1 D₁ =
        multiQuadMatrix (Function.update p 1 (fun _ ↦ 1)) *
          (axisBoundaryAt N 1 ⟨1, by decide⟩ + axisBoundaryAt N 1 ⟨0, by decide⟩) ∧
      spatialIntegrate p (axisDiffMatrix N 0 D₀ *ᵥ u) = D₀ *ᵥ spatialIntegrate p u ∧
      u ⬝ᵥ (multiQuadMatrix p *ᵥ discreteDelta p ⟨2, by decide⟩) = 3 ∧
      sliceTimeLift N ⟨0, by decide⟩ ⬝ᵥ ((axisDiffMatrix N 1 D₁)ᵀ *ᵥ v) = 0 ∧
      sliceTimeLift N ⟨1, by decide⟩ ⬝ᵥ ((axisSatDiffLinear 1 p 1 D₁)ᵀ *ᵥ ![1, 2, 0, 7]) = 0 := by
  intro N p D₀ D₁ u v
  have hp_ne : ∀ (a : Fin 2) (i : Fin (N a)), p a i ≠ 0 := fun a i ↦ by
    fin_cases a <;> fin_cases i <;> simp [p, N, trapezoidalWeights_def]
  have hsbp0 : stiffnessMatrix (p 0) D₀ + (stiffnessMatrix (p 0) D₀)ᵀ = sbpBoundaryOp (N 0) :=
    isFSBPOperator_trapezoidal.sbp_eq
  have hsbp1 : stiffnessMatrix (p 1) D₁ + (stiffnessMatrix (p 1) D₁)ᵀ = sbpBoundaryOp (N 1) := by
    have hp1 : p 1 = fun _ ↦ 1 := by ext i; fin_cases i <;> simp [p, N]
    rw [hp1]
    change stiffnessMatrix (fun _ : Fin 2 ↦ (1 : ℝ)) ((2⁻¹ : ℝ) • trapezoidalDiff) +
        (stiffnessMatrix (fun _ : Fin 2 ↦ (1 : ℝ)) ((2⁻¹ : ℝ) • trapezoidalDiff))ᵀ =
      sbpBoundaryOp 2
    ext i j
    rw [Matrix.add_apply, Matrix.transpose_apply, stiffnessMatrix_apply, stiffnessMatrix_apply,
      Matrix.smul_apply, Matrix.smul_apply, trapezoidalDiff_def,
      sbpBoundaryOp_apply_of_two_le (N := 2) le_rfl]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hD1_one : D₁ *ᵥ (fun _ ↦ 1) = 0 := by
    change ((2⁻¹ : ℝ) • trapezoidalDiff) *ᵥ (fun _ : Fin 2 ↦ 1) = 0
    rw [Matrix.smul_mulVec]
    have htr : trapezoidalDiff *ᵥ (fun _ ↦ 1) = 0 := by
      ext i; fin_cases i <;>
        simp [trapezoidalDiff_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [htr, smul_zero]
  have hw_bnd : ∀ k : Fin (totVol N), (Matrix.lexMultiIndexEquiv N).symm k 0 = ⟨1, by decide⟩ →
      ((Matrix.lexMultiIndexEquiv N).symm k 1).val = 0 →
      (![1, 2, 0, 7] : Fin (totVol N) → ℝ) k = 0 := by
    intro k hk0 hk1
    have hval : (k : ℕ) = 2 := by
      have hk := congrArg Fin.val ((Matrix.lexMultiIndexEquiv N).apply_symm_apply k)
      rw [Matrix.lexMultiIndexEquiv_val, Fin.sum_univ_two] at hk
      have hs0 : Matrix.lexStride N 0 = 2 := by
        rw [Matrix.lexStride_zero, Fin.prod_univ_one]; rfl
      have hs1 : Matrix.lexStride N 1 = 1 := Matrix.lexStride_last N
      rw [hk0, hk1, hs0, hs1] at hk; simpa using hk.symm
    obtain rfl : k = ⟨2, by decide⟩ := Fin.ext hval
    rfl
  refine ⟨reindex_axisDiffMatrix_zero N D₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [N] using axisDiffMatrix_discrete_ibp (N := N) (p := p) 0 le_rfl hsbp0 u v
  · simpa [N] using transpose_axisSatDiffLinear_mul_multiQuadMatrix 1 le_rfl (hp_ne 1) hsbp1
  · exact spatialIntegrate_axisDiffMatrix_zero p D₀ u
  · exact (dotProduct_multiQuadMatrix_discreteDelta hp_ne u ⟨2, by decide⟩).trans rfl
  · exact dotProduct_sliceTimeLift_transpose_axisDiff_spatial N 0 hD1_one ⟨0, by decide⟩ v
  · exact sliceTimeLift_dotProduct_transpose_axisSatDiffLinear_zero 1 p 0 hD1_one
      ⟨1, by decide⟩ hw_bnd

end Witnesses

end NumericalAnalysis.SummationByParts
