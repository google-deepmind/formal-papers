module

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Reduced-Basis Projections, Residual Optimality, Conditioning, and Greedy Sampling

This module develops the matrix-theoretic, variational, spectral-conditioning, and greedy
parameter-sampling foundations of projection-based reduced-basis (RB) methods for linear systems
`G *ᵥ v = b` over `ℝ`:

1. **Galerkin and minimum-residual Petrov–Galerkin reduced systems**: `galerkinMatrix`,
   `galerkinRhs`, `IsGalerkinReducedSol`, `petrovGalerkinMatrix`, `petrovGalerkinRhs`, and
   `IsPetrovGalerkinReducedSol`, with residual orthogonality, symmetry/definiteness preservation,
   and unique solvability under full column rank.
2. **Relative Euclidean residual error indicator and variational optimality**:
   `relResidualIndicator`, Euclidean-space residual form, equivalence of Petrov–Galerkin
   reduction with `Matrix.IsLeastSquaresSol`, residual minimization, nested-subspace monotonicity,
   basis invariance, and an indefinite saddle-point witness where Galerkin residuals strictly
   increase under subspace enrichment.
3. **Normal-equation spectral condition-number squaring**: exact identity
   `hPos.spectralCond = C.l2CondNumber ^ 2` for square nonsingular matrices `C`, and the bound
   `(posDef_petrovGalerkinMatrix_of_orthonormal hG hQ).spectralCond ≤ G.l2CondNumber ^ 2` for
   column-orthonormal reduced bases `Qᵀ * Q = 1`.
4. **Exact snapshot reproduction and greedy parameter sampling**: exact reproduction of snapshots in
   `LinearMap.range Q.mulVecLin` for Galerkin and Petrov–Galerkin projections, iterative greedy
   parameter selection (`greedyArgmax`, `greedyMaxIndicator`, `greedyStep`, `greedyIter`) on finite
   nonempty training sets, unconditional convergence in at most `T.card` steps, and a `Fin 3`
   witness exhibiting strict early termination on a low-rank snapshot manifold.

## Main declarations

* `PaperLib.ReducedBasis.galerkinMatrix`, `PaperLib.ReducedBasis.galerkinRhs`,
  `PaperLib.ReducedBasis.IsGalerkinReducedSol`, `PaperLib.ReducedBasis.petrovGalerkinMatrix`,
  `PaperLib.ReducedBasis.petrovGalerkinRhs`, `PaperLib.ReducedBasis.IsPetrovGalerkinReducedSol`.
* `PaperLib.ReducedBasis.posDef_petrovGalerkinMatrix_of_injective`,
  `PaperLib.ReducedBasis.posDef_petrovGalerkinMatrix`,
  `PaperLib.ReducedBasis.existsUnique_isPetrovGalerkinReducedSol`.
* `PaperLib.ReducedBasis.relResidualIndicator`,
  `PaperLib.ReducedBasis.isPetrovGalerkinReducedSol_iff_isLeastSquaresSol`,
  `PaperLib.ReducedBasis.relResidualIndicator_le_of_isPetrovGalerkinReducedSol`,
  `PaperLib.ReducedBasis.relResidualIndicator_mono_of_range_le`,
  `PaperLib.ReducedBasis.exists_saddle_galerkin_relResidualIndicator_strict_increase`.
* `PaperLib.ReducedBasis.spectralCond_transpose_mul_self_eq_sq`,
  `PaperLib.ReducedBasis.spectralCond_petrovGalerkinMatrix_le_sq_of_orthonormal`.
* `PaperLib.ReducedBasis.eq_snapshot_of_isGalerkinReducedSol`,
  `PaperLib.ReducedBasis.eq_snapshot_of_isPetrovGalerkinReducedSol`,
  `PaperLib.ReducedBasis.greedyArgmax`, `PaperLib.ReducedBasis.greedyMaxIndicator`,
  `PaperLib.ReducedBasis.greedyStep`, `PaperLib.ReducedBasis.greedyIter`,
  `PaperLib.ReducedBasis.greedyIter_converges_at_card`,
  `PaperLib.ReducedBasis.exists_greedyIter_fin_three_early_termination`.
-/

public section

open Matrix

namespace PaperLib.ReducedBasis

/-! ### 1. Galerkin and Minimum-Residual Petrov–Galerkin Reduced Systems -/

section ReducedOperators

variable {m r : Type*} [Fintype m]

/-- The **Galerkin reduced matrix** `Qᵀ * G * Q : Matrix r r ℝ` associated with a full-order
matrix `G : Matrix m m ℝ` and a reduced-basis matrix `Q : Matrix m r ℝ`. -/
def galerkinMatrix (G : Matrix m m ℝ) (Q : Matrix m r ℝ) : Matrix r r ℝ :=
  Qᵀ * G * Q

/-- Definitional unfolding of `PaperLib.ReducedBasis.galerkinMatrix`. -/
theorem galerkinMatrix_def (G : Matrix m m ℝ) (Q : Matrix m r ℝ) :
    galerkinMatrix G Q = Qᵀ * G * Q := by rfl

@[simp, grind =]
theorem galerkinMatrix_apply (G : Matrix m m ℝ) (Q : Matrix m r ℝ) (i j : r) :
    galerkinMatrix G Q i j = Q.col i ⬝ᵥ (G *ᵥ Q.col j) := by
  rw [galerkinMatrix_def, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, transpose_apply, mulVec, dotProduct, col_apply]

@[simp, grind =]
theorem galerkinMatrix_zero_left (Q : Matrix m r ℝ) :
    galerkinMatrix (0 : Matrix m m ℝ) Q = 0 := by simp [galerkinMatrix_def]

@[simp, grind =]
theorem galerkinMatrix_zero_right (G : Matrix m m ℝ) :
    galerkinMatrix G (0 : Matrix m r ℝ) = 0 := by simp [galerkinMatrix_def]

/-- Additivity of `galerkinMatrix` in the full-order system matrix. -/
theorem galerkinMatrix_add_left (G₁ G₂ : Matrix m m ℝ) (Q : Matrix m r ℝ) :
    galerkinMatrix (G₁ + G₂) Q = galerkinMatrix G₁ Q + galerkinMatrix G₂ Q := by
  rw [galerkinMatrix_def, galerkinMatrix_def, galerkinMatrix_def, Matrix.mul_add, Matrix.add_mul]

/-- Scalar homogeneity of `galerkinMatrix` in the full-order system matrix. -/
theorem galerkinMatrix_smul_left (c : ℝ) (G : Matrix m m ℝ) (Q : Matrix m r ℝ) :
    galerkinMatrix (c • G) Q = c • galerkinMatrix G Q := by
  rw [galerkinMatrix_def, galerkinMatrix_def, Matrix.mul_smul, Matrix.smul_mul]

@[simp, grind =]
theorem galerkinMatrix_one_right [DecidableEq m] (G : Matrix m m ℝ) :
    galerkinMatrix G (1 : Matrix m m ℝ) = G := by simp [galerkinMatrix_def]

/-- Galerkin projection preserves symmetry: if `G.IsSymm`, then `(galerkinMatrix G Q).IsSymm`. -/
theorem isSymm_galerkinMatrix {G : Matrix m m ℝ} (hG : G.IsSymm) (Q : Matrix m r ℝ) :
    (galerkinMatrix G Q).IsSymm := by
  change (Qᵀ * G * Q)ᵀ = Qᵀ * G * Q
  rw [transpose_mul, transpose_mul, transpose_transpose, hG.eq, Matrix.mul_assoc]

/-- Galerkin projection preserves positive semidefiniteness. -/
theorem posSemidef_galerkinMatrix [Finite r] {G : Matrix m m ℝ} (hG : G.PosSemidef)
    (Q : Matrix m r ℝ) : (galerkinMatrix G Q).PosSemidef := by
  have := Fintype.ofFinite r
  simpa only [galerkinMatrix_def, conjTranspose_eq_transpose_of_trivial] using
    hG.conjTranspose_mul_mul_same Q

/-- The **Galerkin reduced right-hand side** `Qᵀ *ᵥ b : r → ℝ` for `b : m → ℝ` and `Q`. -/
def galerkinRhs (b : m → ℝ) (Q : Matrix m r ℝ) : r → ℝ :=
  Qᵀ *ᵥ b

/-- Definitional unfolding of `PaperLib.ReducedBasis.galerkinRhs`. -/
theorem galerkinRhs_def (b : m → ℝ) (Q : Matrix m r ℝ) :
    galerkinRhs b Q = Qᵀ *ᵥ b := by rfl

@[simp, grind =]
theorem galerkinRhs_apply (b : m → ℝ) (Q : Matrix m r ℝ) (i : r) :
    galerkinRhs b Q i = Q.col i ⬝ᵥ b := by rfl

@[simp, grind =]
theorem galerkinRhs_zero_left (Q : Matrix m r ℝ) :
    galerkinRhs (0 : m → ℝ) Q = 0 := by simp [galerkinRhs_def]

@[simp, grind =]
theorem galerkinRhs_zero_right (b : m → ℝ) :
    galerkinRhs b (0 : Matrix m r ℝ) = 0 := by simp [galerkinRhs_def]

/-- Additivity of `galerkinRhs` in the right-hand side vector. -/
theorem galerkinRhs_add_left (b₁ b₂ : m → ℝ) (Q : Matrix m r ℝ) :
    galerkinRhs (b₁ + b₂) Q = galerkinRhs b₁ Q + galerkinRhs b₂ Q := by
  rw [galerkinRhs_def, galerkinRhs_def, galerkinRhs_def, mulVec_add]

/-- Scalar homogeneity of `galerkinRhs` in the right-hand side vector. -/
theorem galerkinRhs_smul_left (c : ℝ) (b : m → ℝ) (Q : Matrix m r ℝ) :
    galerkinRhs (c • b) Q = c • galerkinRhs b Q := by
  rw [galerkinRhs_def, galerkinRhs_def, mulVec_smul]

/-- The **minimum-residual Petrov–Galerkin reduced matrix** `(G * Q)ᵀ * (G * Q) : Matrix r r ℝ`. -/
def petrovGalerkinMatrix (G : Matrix m m ℝ) (Q : Matrix m r ℝ) : Matrix r r ℝ :=
  (G * Q)ᵀ * (G * Q)

/-- Definitional unfolding of `PaperLib.ReducedBasis.petrovGalerkinMatrix`. -/
theorem petrovGalerkinMatrix_def (G : Matrix m m ℝ) (Q : Matrix m r ℝ) :
    petrovGalerkinMatrix G Q = (G * Q)ᵀ * (G * Q) := by rfl

@[simp, grind =]
theorem petrovGalerkinMatrix_apply (G : Matrix m m ℝ) (Q : Matrix m r ℝ) (i j : r) :
    petrovGalerkinMatrix G Q i j = (G *ᵥ Q.col i) ⬝ᵥ (G *ᵥ Q.col j) := by
  simp only [petrovGalerkinMatrix_def, Matrix.mul_apply, transpose_apply, mulVec, dotProduct,
    col_apply]

/-- `petrovGalerkinMatrix G Q` coincides with the Galerkin projection of `Gᵀ * G` onto `Q`. -/
theorem petrovGalerkinMatrix_eq_galerkinMatrix (G : Matrix m m ℝ) (Q : Matrix m r ℝ) :
    petrovGalerkinMatrix G Q = galerkinMatrix (Gᵀ * G) Q := by
  rw [petrovGalerkinMatrix_def, galerkinMatrix_def, transpose_mul]
  simp only [Matrix.mul_assoc]

@[simp, grind =]
theorem petrovGalerkinMatrix_zero_left (Q : Matrix m r ℝ) :
    petrovGalerkinMatrix (0 : Matrix m m ℝ) Q = 0 := by simp [petrovGalerkinMatrix_def]

@[simp, grind =]
theorem petrovGalerkinMatrix_zero_right (G : Matrix m m ℝ) :
    petrovGalerkinMatrix G (0 : Matrix m r ℝ) = 0 := by simp [petrovGalerkinMatrix_def]

/-- Scaling `G` by `c : ℝ` scales `petrovGalerkinMatrix G Q` by `c ^ 2`. -/
theorem petrovGalerkinMatrix_smul_left (c : ℝ) (G : Matrix m m ℝ) (Q : Matrix m r ℝ) :
    petrovGalerkinMatrix (c • G) Q = (c ^ 2) • petrovGalerkinMatrix G Q := by
  rw [petrovGalerkinMatrix_def, petrovGalerkinMatrix_def, Matrix.smul_mul, transpose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]

/-- Every Petrov–Galerkin reduced matrix `(G * Q)ᵀ * (G * Q)` is symmetric. -/
theorem isSymm_petrovGalerkinMatrix (G : Matrix m m ℝ) (Q : Matrix m r ℝ) :
    (petrovGalerkinMatrix G Q).IsSymm := by
  change ((G * Q)ᵀ * (G * Q))ᵀ = (G * Q)ᵀ * (G * Q)
  rw [transpose_mul, transpose_transpose]

/-- Every minimum-residual Petrov–Galerkin matrix `(G * Q)ᵀ * (G * Q)` is positive semidefinite. -/
theorem posSemidef_petrovGalerkinMatrix [Finite r] (G : Matrix m m ℝ) (Q : Matrix m r ℝ) :
    (petrovGalerkinMatrix G Q).PosSemidef := by
  have := Fintype.ofFinite r
  simpa only [petrovGalerkinMatrix_def, conjTranspose_eq_transpose_of_trivial] using
    posSemidef_conjTranspose_mul_self (G * Q)

/-- The **minimum-residual Petrov–Galerkin reduced right-hand side** `(G * Q)ᵀ *ᵥ b : r → ℝ`. -/
def petrovGalerkinRhs (G : Matrix m m ℝ) (b : m → ℝ) (Q : Matrix m r ℝ) : r → ℝ :=
  (G * Q)ᵀ *ᵥ b

/-- Definitional unfolding of `PaperLib.ReducedBasis.petrovGalerkinRhs`. -/
theorem petrovGalerkinRhs_def (G : Matrix m m ℝ) (b : m → ℝ) (Q : Matrix m r ℝ) :
    petrovGalerkinRhs G b Q = (G * Q)ᵀ *ᵥ b := by rfl

@[simp, grind =]
theorem petrovGalerkinRhs_apply (G : Matrix m m ℝ) (b : m → ℝ) (Q : Matrix m r ℝ) (i : r) :
    petrovGalerkinRhs G b Q i = (G *ᵥ Q.col i) ⬝ᵥ b := by
  simp only [petrovGalerkinRhs_def, mulVec, dotProduct, transpose_apply, Matrix.mul_apply,
    col_apply]

@[simp, grind =]
theorem petrovGalerkinRhs_zero_left (b : m → ℝ) (Q : Matrix m r ℝ) :
    petrovGalerkinRhs (0 : Matrix m m ℝ) b Q = 0 := by simp [petrovGalerkinRhs_def]

@[simp, grind =]
theorem petrovGalerkinRhs_zero_mid (G : Matrix m m ℝ) (Q : Matrix m r ℝ) :
    petrovGalerkinRhs G (0 : m → ℝ) Q = 0 := by simp [petrovGalerkinRhs_def]

@[simp, grind =]
theorem petrovGalerkinRhs_zero_right (G : Matrix m m ℝ) (b : m → ℝ) :
    petrovGalerkinRhs G b (0 : Matrix m r ℝ) = 0 := by simp [petrovGalerkinRhs_def]

/-- Additivity of `petrovGalerkinRhs` in the right-hand side vector `b`. -/
theorem petrovGalerkinRhs_add_mid (G : Matrix m m ℝ) (b₁ b₂ : m → ℝ) (Q : Matrix m r ℝ) :
    petrovGalerkinRhs G (b₁ + b₂) Q = petrovGalerkinRhs G b₁ Q + petrovGalerkinRhs G b₂ Q := by
  rw [petrovGalerkinRhs_def, petrovGalerkinRhs_def, petrovGalerkinRhs_def, mulVec_add]

/-- Scalar homogeneity of `petrovGalerkinRhs` in the right-hand side vector `b`. -/
theorem petrovGalerkinRhs_smul_mid (c : ℝ) (G : Matrix m m ℝ) (b : m → ℝ) (Q : Matrix m r ℝ) :
    petrovGalerkinRhs G (c • b) Q = c • petrovGalerkinRhs G b Q := by
  rw [petrovGalerkinRhs_def, petrovGalerkinRhs_def, mulVec_smul]

end ReducedOperators

section ReducedSystems

variable {m r : Type*} [Fintype m] [Fintype r]

/-- Bilinear form identity `w ⬝ᵥ (galerkinMatrix G Q *ᵥ v) = (Q *ᵥ w) ⬝ᵥ (G *ᵥ (Q *ᵥ v))`. -/
theorem dotProduct_mulVec_galerkinMatrix (G : Matrix m m ℝ) (Q : Matrix m r ℝ) (w v : r → ℝ) :
    w ⬝ᵥ (galerkinMatrix G Q *ᵥ v) = (Q *ᵥ w) ⬝ᵥ (G *ᵥ (Q *ᵥ v)) := by
  rw [galerkinMatrix_def, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    mulVec_mulVec]

/-- Linear functional identity `w ⬝ᵥ galerkinRhs b Q = (Q *ᵥ w) ⬝ᵥ b`. -/
theorem dotProduct_galerkinRhs (b : m → ℝ) (Q : Matrix m r ℝ) (w : r → ℝ) :
    w ⬝ᵥ galerkinRhs b Q = (Q *ᵥ w) ⬝ᵥ b := by
  rw [galerkinRhs_def, dotProduct_mulVec, vecMul_transpose]

/-- If `G` is positive definite and `Q.mulVec` is injective, `galerkinMatrix G Q` is SPD. -/
theorem posDef_galerkinMatrix {G : Matrix m m ℝ} (hG : G.PosDef) {Q : Matrix m r ℝ}
    (hQ : Function.Injective Q.mulVec) : (galerkinMatrix G Q).PosDef := by
  simpa only [galerkinMatrix_def, conjTranspose_eq_transpose_of_trivial] using
    hG.conjTranspose_mul_mul_same hQ

/-- If `G` is positive definite and `Q.mulVec` is injective, `galerkinMatrix G Q` is nonsingular. -/
theorem isUnit_galerkinMatrix [DecidableEq r] {G : Matrix m m ℝ} (hG : G.PosDef) {Q : Matrix m r ℝ}
    (hQ : Function.Injective Q.mulVec) : IsUnit (galerkinMatrix G Q) :=
  (posDef_galerkinMatrix hG hQ).isUnit

/-- A reduced vector `v : r → ℝ` is a **Galerkin reduced solution** for `(G, b, Q)` if
`(Qᵀ * G * Q) *ᵥ v = Qᵀ *ᵥ b`. -/
def IsGalerkinReducedSol (G : Matrix m m ℝ) (b : m → ℝ) (Q : Matrix m r ℝ) (v : r → ℝ) : Prop :=
  galerkinMatrix G Q *ᵥ v = galerkinRhs b Q

/-- Definitional unfolding of `PaperLib.ReducedBasis.IsGalerkinReducedSol`. -/
theorem isGalerkinReducedSol_def (G : Matrix m m ℝ) (b : m → ℝ) (Q : Matrix m r ℝ) (v : r → ℝ) :
    IsGalerkinReducedSol G b Q v ↔ galerkinMatrix G Q *ᵥ v = galerkinRhs b Q := Iff.rfl

@[simp, grind =]
theorem isGalerkinReducedSol_iff {G : Matrix m m ℝ} {b : m → ℝ} {Q : Matrix m r ℝ} {v : r → ℝ} :
    IsGalerkinReducedSol G b Q v ↔ galerkinMatrix G Q *ᵥ v = galerkinRhs b Q := Iff.rfl

/-- Bubnov–Galerkin residual orthogonality characterization against `Q *ᵥ w`. -/
theorem isGalerkinReducedSol_iff_forall_dotProduct {G : Matrix m m ℝ} {b : m → ℝ}
    {Q : Matrix m r ℝ} {v : r → ℝ} :
    IsGalerkinReducedSol G b Q v ↔ ∀ w : r → ℝ, (Q *ᵥ w) ⬝ᵥ (G *ᵥ (Q *ᵥ v) - b) = 0 := by
  classical
  refine ⟨fun hv w ↦ ?_, fun horth ↦ ?_⟩
  · rw [dotProduct_sub, ← dotProduct_mulVec_galerkinMatrix, ← dotProduct_galerkinRhs, hv, sub_self]
  · ext i
    have hi := horth (Pi.single i 1)
    rw [dotProduct_sub, ← dotProduct_mulVec_galerkinMatrix, ← dotProduct_galerkinRhs,
      single_dotProduct, single_dotProduct, one_mul, one_mul, sub_eq_zero] at hi
    exact hi

/-- Whenever `galerkinMatrix G Q` is nonsingular, there exists a unique Galerkin solution. -/
theorem existsUnique_isGalerkinReducedSol_of_isUnit [DecidableEq r] {G : Matrix m m ℝ} {b : m → ℝ}
    {Q : Matrix m r ℝ} (hG : IsUnit (galerkinMatrix G Q)) :
    ∃! v : r → ℝ, IsGalerkinReducedSol G b Q v := by
  have hdet : IsUnit (galerkinMatrix G Q).det := (galerkinMatrix G Q).isUnit_iff_isUnit_det.mp hG
  refine ⟨(galerkinMatrix G Q)⁻¹ *ᵥ galerkinRhs b Q, ?_, fun w hw ↦ ?_⟩
  · dsimp only; rw [isGalerkinReducedSol_iff, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  · dsimp only at hw; rw [isGalerkinReducedSol_iff] at hw
    calc w = (galerkinMatrix G Q)⁻¹ *ᵥ (galerkinMatrix G Q *ᵥ w) := by
            rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
      _ = (galerkinMatrix G Q)⁻¹ *ᵥ galerkinRhs b Q := by rw [hw]

/-- Whenever `G` is SPD and `Q.mulVec` is injective, there exists a unique Galerkin solution. -/
theorem existsUnique_isGalerkinReducedSol {G : Matrix m m ℝ} (hG : G.PosDef) (b : m → ℝ)
    {Q : Matrix m r ℝ} (hQ : Function.Injective Q.mulVec) :
    ∃! v : r → ℝ, IsGalerkinReducedSol G b Q v := by
  classical
  exact existsUnique_isGalerkinReducedSol_of_isUnit (isUnit_galerkinMatrix hG hQ)

/-- Bilinear form identity
`w ⬝ᵥ (petrovGalerkinMatrix G Q *ᵥ v) = ((G * Q) *ᵥ w) ⬝ᵥ ((G * Q) *ᵥ v)`. -/
theorem dotProduct_mulVec_petrovGalerkinMatrix (G : Matrix m m ℝ) (Q : Matrix m r ℝ)
    (w v : r → ℝ) :
    w ⬝ᵥ (petrovGalerkinMatrix G Q *ᵥ v) = ((G * Q) *ᵥ w) ⬝ᵥ ((G * Q) *ᵥ v) := by
  rw [petrovGalerkinMatrix_def, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- Quadratic-form Euclidean norm identity
`v ⬝ᵥ (petrovGalerkinMatrix G Q *ᵥ v) = ‖WithLp.toLp 2 ((G * Q) *ᵥ v)‖ ^ 2`. -/
theorem dotProduct_mulVec_petrovGalerkinMatrix_self (G : Matrix m m ℝ) (Q : Matrix m r ℝ)
    (v : r → ℝ) :
    v ⬝ᵥ (petrovGalerkinMatrix G Q *ᵥ v) = ‖WithLp.toLp 2 ((G * Q) *ᵥ v)‖ ^ 2 := by
  rw [dotProduct_mulVec_petrovGalerkinMatrix, EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

/-- A reduced vector `v : r → ℝ` is a **minimum-residual Petrov–Galerkin reduced solution** for
`(G, b, Q)` if `((G * Q)ᵀ * (G * Q)) *ᵥ v = (G * Q)ᵀ *ᵥ b`. -/
def IsPetrovGalerkinReducedSol (G : Matrix m m ℝ) (b : m → ℝ) (Q : Matrix m r ℝ) (v : r → ℝ) :
    Prop :=
  petrovGalerkinMatrix G Q *ᵥ v = petrovGalerkinRhs G b Q

/-- Definitional unfolding of `PaperLib.ReducedBasis.IsPetrovGalerkinReducedSol`. -/
theorem isPetrovGalerkinReducedSol_def (G : Matrix m m ℝ) (b : m → ℝ) (Q : Matrix m r ℝ)
    (v : r → ℝ) :
    IsPetrovGalerkinReducedSol G b Q v ↔
      petrovGalerkinMatrix G Q *ᵥ v = petrovGalerkinRhs G b Q := Iff.rfl

@[simp, grind =]
theorem isPetrovGalerkinReducedSol_iff {G : Matrix m m ℝ} {b : m → ℝ} {Q : Matrix m r ℝ}
    {v : r → ℝ} :
    IsPetrovGalerkinReducedSol G b Q v ↔
      petrovGalerkinMatrix G Q *ᵥ v = petrovGalerkinRhs G b Q := Iff.rfl

/-- Petrov–Galerkin residual orthogonality characterization against `(G * Q) *ᵥ w`. -/
theorem isPetrovGalerkinReducedSol_iff_forall_dotProduct {G : Matrix m m ℝ} {b : m → ℝ}
    {Q : Matrix m r ℝ} {v : r → ℝ} :
    IsPetrovGalerkinReducedSol G b Q v ↔
      ∀ w : r → ℝ, ((G * Q) *ᵥ w) ⬝ᵥ (G *ᵥ (Q *ᵥ v) - b) = 0 := by
  classical
  have hrhs (w : r → ℝ) : w ⬝ᵥ petrovGalerkinRhs G b Q = ((G * Q) *ᵥ w) ⬝ᵥ b := by
    rw [petrovGalerkinRhs_def, dotProduct_mulVec, vecMul_transpose]
  refine ⟨fun hv w ↦ ?_, fun horth ↦ ?_⟩
  · rw [dotProduct_sub, mulVec_mulVec, ← dotProduct_mulVec_petrovGalerkinMatrix, ← hrhs, hv,
      sub_self]
  · ext i
    have hi := horth (Pi.single i 1)
    rw [dotProduct_sub, mulVec_mulVec, ← dotProduct_mulVec_petrovGalerkinMatrix, ← hrhs,
      single_dotProduct, single_dotProduct, one_mul, one_mul, sub_eq_zero] at hi
    exact hi

/-- If `(G * Q).mulVec` is injective, then `petrovGalerkinMatrix G Q` is symmetric positive
definite. -/
theorem posDef_petrovGalerkinMatrix_of_injective {G : Matrix m m ℝ} {Q : Matrix m r ℝ}
    (hGQ : Function.Injective (G * Q).mulVec) : (petrovGalerkinMatrix G Q).PosDef := by
  simpa only [petrovGalerkinMatrix_def, conjTranspose_eq_transpose_of_trivial] using
    PosDef.conjTranspose_mul_self (G * Q) hGQ

/-- If `(G * Q).mulVec` is injective, then `petrovGalerkinMatrix G Q` is nonsingular. -/
theorem isUnit_petrovGalerkinMatrix_of_injective [DecidableEq r] {G : Matrix m m ℝ}
    {Q : Matrix m r ℝ} (hGQ : Function.Injective (G * Q).mulVec) :
    IsUnit (petrovGalerkinMatrix G Q) :=
  (posDef_petrovGalerkinMatrix_of_injective hGQ).isUnit

/-- If `(G * Q).mulVec` is injective, there exists a unique Petrov–Galerkin reduced solution. -/
theorem existsUnique_isPetrovGalerkinReducedSol_of_injective {G : Matrix m m ℝ} (b : m → ℝ)
    {Q : Matrix m r ℝ} (hGQ : Function.Injective (G * Q).mulVec) :
    ∃! v : r → ℝ, IsPetrovGalerkinReducedSol G b Q v := by
  classical
  have hdet := (petrovGalerkinMatrix G Q).isUnit_iff_isUnit_det.mp
    (isUnit_petrovGalerkinMatrix_of_injective hGQ)
  refine ⟨(petrovGalerkinMatrix G Q)⁻¹ *ᵥ petrovGalerkinRhs G b Q, ?_, fun w hw ↦ ?_⟩
  · dsimp only; rw [isPetrovGalerkinReducedSol_iff, mulVec_mulVec, mul_nonsing_inv _ hdet,
      one_mulVec]
  · dsimp only at hw; rw [isPetrovGalerkinReducedSol_iff] at hw
    calc w = (petrovGalerkinMatrix G Q)⁻¹ *ᵥ (petrovGalerkinMatrix G Q *ᵥ w) := by
            rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
      _ = (petrovGalerkinMatrix G Q)⁻¹ *ᵥ petrovGalerkinRhs G b Q := by rw [hw]

private lemma injective_mul_mulVec_of_isUnit [DecidableEq m] {G : Matrix m m ℝ} (hG : IsUnit G)
    {Q : Matrix m r ℝ} (hQ : Function.Injective Q.mulVec) :
    Function.Injective (G * Q).mulVec := fun _ _ h ↦ by
  rw [← mulVec_mulVec, ← mulVec_mulVec] at h
  exact hQ ((mulVec_injective_iff_isUnit.mpr hG) h)

/-- If `IsUnit G` and `Function.Injective Q.mulVec`, `petrovGalerkinMatrix G Q` is SPD. -/
theorem posDef_petrovGalerkinMatrix [DecidableEq m] {G : Matrix m m ℝ} (hG : IsUnit G)
    {Q : Matrix m r ℝ} (hQ : Function.Injective Q.mulVec) : (petrovGalerkinMatrix G Q).PosDef :=
  posDef_petrovGalerkinMatrix_of_injective (injective_mul_mulVec_of_isUnit hG hQ)

/-- If `IsUnit G` and `Function.Injective Q.mulVec`, `petrovGalerkinMatrix G Q` is nonsingular. -/
theorem isUnit_petrovGalerkinMatrix [DecidableEq m] [DecidableEq r] {G : Matrix m m ℝ}
    (hG : IsUnit G) {Q : Matrix m r ℝ} (hQ : Function.Injective Q.mulVec) :
    IsUnit (petrovGalerkinMatrix G Q) :=
  (posDef_petrovGalerkinMatrix hG hQ).isUnit

/-- If `IsUnit G` and `Function.Injective Q.mulVec`, there exists a unique Petrov–Galerkin
reduced solution `v : r → ℝ` for every `b : m → ℝ`. -/
theorem existsUnique_isPetrovGalerkinReducedSol [DecidableEq m] {G : Matrix m m ℝ} (hG : IsUnit G)
    (b : m → ℝ) {Q : Matrix m r ℝ} (hQ : Function.Injective Q.mulVec) :
    ∃! v : r → ℝ, IsPetrovGalerkinReducedSol G b Q v :=
  existsUnique_isPetrovGalerkinReducedSol_of_injective b (injective_mul_mulVec_of_isUnit hG hQ)

end ReducedSystems

/-! ### 2. Relative Euclidean Residual Error Indicator and Variational Optimality -/

section ResidualIndicatorAndOptimality

variable {m r r₁ r₂ : Type*} [Fintype m]

/-- The **relative Euclidean residual error indicator**
`η(G, b, v) = ‖G *ᵥ v - b‖₂ / ‖b‖₂` of an approximate solution `v : m → ℝ` to `G *ᵥ v = b`. -/
noncomputable def relResidualIndicator (G : Matrix m m ℝ) (b v : m → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (G *ᵥ v - b)‖ / ‖WithLp.toLp 2 b‖

/-- Definitional unfolding of `PaperLib.ReducedBasis.relResidualIndicator`. -/
theorem relResidualIndicator_def (G : Matrix m m ℝ) (b v : m → ℝ) :
    relResidualIndicator G b v = ‖WithLp.toLp 2 (G *ᵥ v - b)‖ / ‖WithLp.toLp 2 b‖ := by rfl

/-- `relResidualIndicator` is unconditionally nonnegative. -/
theorem relResidualIndicator_nonneg (G : Matrix m m ℝ) (b v : m → ℝ) :
    0 ≤ relResidualIndicator G b v :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

@[simp, grind =]
theorem relResidualIndicator_zero_mid (G : Matrix m m ℝ) (v : m → ℝ) :
    relResidualIndicator G 0 v = 0 := by simp [relResidualIndicator_def]

/-- At `v = 0` with `b ≠ 0`, `relResidualIndicator G b 0 = 1`. -/
theorem relResidualIndicator_at_zero (G : Matrix m m ℝ) {b : m → ℝ} (hb : b ≠ 0) :
    relResidualIndicator G b 0 = 1 := by
  have hb_lp : WithLp.toLp 2 b ≠ 0 := fun h ↦ hb (congrArg WithLp.ofLp h)
  rw [relResidualIndicator_def, mulVec_zero, zero_sub, WithLp.toLp_neg, norm_neg,
    div_self (norm_ne_zero_iff.mpr hb_lp)]

/-- Any exact full-order solution `G *ᵥ v = b` has zero relative residual indicator. -/
theorem relResidualIndicator_eq_zero_of_mulVec_eq {G : Matrix m m ℝ} {b v : m → ℝ}
    (hv : G *ᵥ v = b) : relResidualIndicator G b v = 0 := by
  rw [relResidualIndicator_def, hv, sub_self, WithLp.toLp_zero, norm_zero, zero_div]

/-- For `b ≠ 0`, `relResidualIndicator G b v = 0` holds if and only if `G *ᵥ v = b`. -/
theorem relResidualIndicator_eq_zero_iff {G : Matrix m m ℝ} {b v : m → ℝ} (hb : b ≠ 0) :
    relResidualIndicator G b v = 0 ↔ G *ᵥ v = b := by
  have hb_lp : WithLp.toLp 2 b ≠ 0 := fun h ↦ hb (congrArg WithLp.ofLp h)
  rw [relResidualIndicator_def, div_eq_zero_iff, norm_eq_zero, norm_eq_zero]
  refine ⟨fun h ↦ sub_eq_zero.mp (congrArg WithLp.ofLp (h.resolve_right hb_lp)),
    fun h ↦ Or.inl (by rw [h, sub_self, WithLp.toLp_zero])⟩

/-- Euclidean-space residual form of `PaperLib.ReducedBasis.relResidualIndicator`. -/
theorem relResidualIndicator_eq_div_sub_toEuclideanLin [DecidableEq m] (G : Matrix m m ℝ)
    (b v : m → ℝ) :
    relResidualIndicator G b v =
      ‖WithLp.toLp 2 b - G.toEuclideanLin (WithLp.toLp 2 v)‖ / ‖WithLp.toLp 2 b‖ := by
  have hneg : WithLp.toLp 2 (G *ᵥ v - b) =
      -(WithLp.toLp 2 b - G.toEuclideanLin (WithLp.toLp 2 v)) := by
    ext i; change (G *ᵥ v - b) i = -(b - G *ᵥ v) i; simp
  rw [relResidualIndicator_def, hneg, norm_neg]

section LeastSquaresAndMonotonicity

variable [Fintype r]

/-- **Least-squares characterization of Petrov–Galerkin reduced solutions**: `v` solves the
Petrov–Galerkin normal system if and only if `WithLp.toLp 2 v` is a Euclidean least-squares
minimizer for `(G * Q)` and `WithLp.toLp 2 b`. -/
theorem isPetrovGalerkinReducedSol_iff_isLeastSquaresSol [DecidableEq r] {G : Matrix m m ℝ}
    {b : m → ℝ} {Q : Matrix m r ℝ} {v : r → ℝ} :
    IsPetrovGalerkinReducedSol G b Q v ↔
      (G * Q).IsLeastSquaresSol (WithLp.toLp 2 b) (WithLp.toLp 2 v) := by
  rw [isPetrovGalerkinReducedSol_iff, petrovGalerkinMatrix_def, petrovGalerkinRhs_def,
    (G * Q).isLeastSquaresSol_iff_normal_mulVec, conjTranspose_eq_transpose_of_trivial]

/-- **Euclidean residual norm minimization**: if `IsPetrovGalerkinReducedSol G b Q v`, then
`Q *ᵥ v` minimizes `‖G *ᵥ (Q *ᵥ w) - b‖₂` over all `w : r → ℝ`. -/
theorem norm_residual_le_of_isPetrovGalerkinReducedSol {G : Matrix m m ℝ} {b : m → ℝ}
    {Q : Matrix m r ℝ} {v : r → ℝ} (hv : IsPetrovGalerkinReducedSol G b Q v) (w : r → ℝ) :
    ‖WithLp.toLp 2 (G *ᵥ (Q *ᵥ v) - b)‖ ≤ ‖WithLp.toLp 2 (G *ᵥ (Q *ᵥ w) - b)‖ := by
  classical
  have hle := Matrix.isLeastSquaresSol_iff.mp
    (isPetrovGalerkinReducedSol_iff_isLeastSquaresSol.mp hv) (WithLp.toLp 2 w)
  have heq (u : r → ℝ) :
      (G * Q).toEuclideanLin (WithLp.toLp 2 u) - WithLp.toLp 2 b =
        WithLp.toLp 2 (G *ᵥ (Q *ᵥ u) - b) := by
    ext i; change ((G * Q) *ᵥ u - b) i = (G *ᵥ (Q *ᵥ u) - b) i; rw [mulVec_mulVec]
  rwa [heq v, heq w] at hle

/-- **Residual indicator minimization**: if `IsPetrovGalerkinReducedSol G b Q v`, then
`relResidualIndicator G b (Q *ᵥ v) ≤ relResidualIndicator G b (Q *ᵥ w)` for every `w : r → ℝ`. -/
theorem relResidualIndicator_le_of_isPetrovGalerkinReducedSol {G : Matrix m m ℝ} {b : m → ℝ}
    {Q : Matrix m r ℝ} {v : r → ℝ} (hv : IsPetrovGalerkinReducedSol G b Q v) (w : r → ℝ) :
    relResidualIndicator G b (Q *ᵥ v) ≤ relResidualIndicator G b (Q *ᵥ w) :=
  div_le_div_of_nonneg_right (norm_residual_le_of_isPetrovGalerkinReducedSol hv w) (norm_nonneg _)

end LeastSquaresAndMonotonicity

section NestedSubspaces

variable [Fintype r₁] [Fintype r₂]

/-- **Nested-subspace monotonicity of Petrov–Galerkin**: if
`LinearMap.range Q₁.mulVecLin ≤ LinearMap.range Q₂.mulVecLin` and
`IsPetrovGalerkinReducedSol G b Q₂ v₂`, then for every `y₁ : r₁ → ℝ` (including any Petrov–Galerkin
or Galerkin reduced solution on `Q₁`),
`relResidualIndicator G b (Q₂ *ᵥ v₂) ≤ relResidualIndicator G b (Q₁ *ᵥ y₁)`. -/
theorem relResidualIndicator_mono_of_range_le {G : Matrix m m ℝ} {b : m → ℝ}
    {Q₁ : Matrix m r₁ ℝ} {Q₂ : Matrix m r₂ ℝ} {v₂ : r₂ → ℝ}
    (hrange : LinearMap.range Q₁.mulVecLin ≤ LinearMap.range Q₂.mulVecLin)
    (hv₂ : IsPetrovGalerkinReducedSol G b Q₂ v₂) (y₁ : r₁ → ℝ) :
    relResidualIndicator G b (Q₂ *ᵥ v₂) ≤ relResidualIndicator G b (Q₁ *ᵥ y₁) := by
  obtain ⟨w₂, hw₂⟩ := hrange ⟨y₁, rfl⟩
  change Q₂ *ᵥ w₂ = Q₁ *ᵥ y₁ at hw₂
  rw [← hw₂]
  exact relResidualIndicator_le_of_isPetrovGalerkinReducedSol hv₂ w₂

/-- **Subspace-basis invariance of Petrov–Galerkin residual indicators**: if `Q₁` and `Q₂` span
the same trial subspace, any Petrov–Galerkin reduced solutions `v₁` and `v₂` achieve equal
relative residual indicators. -/
theorem relResidualIndicator_eq_of_range_eq {G : Matrix m m ℝ} {b : m → ℝ}
    {Q₁ : Matrix m r₁ ℝ} {Q₂ : Matrix m r₂ ℝ} {v₁ : r₁ → ℝ} {v₂ : r₂ → ℝ}
    (hrange : LinearMap.range Q₁.mulVecLin = LinearMap.range Q₂.mulVecLin)
    (hv₁ : IsPetrovGalerkinReducedSol G b Q₁ v₁)
    (hv₂ : IsPetrovGalerkinReducedSol G b Q₂ v₂) :
    relResidualIndicator G b (Q₁ *ᵥ v₁) = relResidualIndicator G b (Q₂ *ᵥ v₂) :=
  le_antisymm
    (relResidualIndicator_mono_of_range_le hrange.ge hv₁ v₂)
    (relResidualIndicator_mono_of_range_le hrange.le hv₂ v₁)

/-- Appending enrichment columns `R` via `Matrix.fromCols Q₁ R` monotonically decreases the
Petrov–Galerkin relative residual error indicator. -/
theorem relResidualIndicator_fromCols_le {G : Matrix m m ℝ} {b : m → ℝ}
    (Q₁ : Matrix m r₁ ℝ) (R : Matrix m r₂ ℝ) {v₂ : r₁ ⊕ r₂ → ℝ}
    (hv₂ : IsPetrovGalerkinReducedSol G b (Matrix.fromCols Q₁ R) v₂) (y₁ : r₁ → ℝ) :
    relResidualIndicator G b (Matrix.fromCols Q₁ R *ᵥ v₂) ≤
      relResidualIndicator G b (Q₁ *ᵥ y₁) := by
  refine relResidualIndicator_mono_of_range_le ?_ hv₂ y₁
  rintro _ ⟨u, rfl⟩
  refine ⟨Sum.elim u 0, ?_⟩
  change Matrix.fromCols Q₁ R *ᵥ Sum.elim u 0 = Q₁ *ᵥ u
  rw [fromCols_mulVec_sumElim, mulVec_zero, add_zero]

end NestedSubspaces

end ResidualIndicatorAndOptimality

section SaddlePointGalerkinNonMonotonicity

/-- **Galerkin residual non-monotonicity on an indefinite saddle-point system**: there exist a
symmetric nonsingular saddle-point matrix `G = Matrix.fromBlocks A Bᵀ B 0` on `Fin 2 ⊕ Fin 1` with
`A.PosDef` and `B.HasFullRowRank`, nonzero `b`, and full-column-rank nested bases `Q₁` and `Q₂`
(`LinearMap.range Q₁.mulVecLin ≤ LinearMap.range Q₂.mulVecLin`) such that both
`galerkinMatrix G Q₁` and `galerkinMatrix G Q₂` are nonsingular with unique Galerkin solutions
`v₁` and `v₂`, yet `relResidualIndicator G b (Q₁ *ᵥ v₁) < relResidualIndicator G b (Q₂ *ᵥ v₂)`. -/
theorem exists_saddle_galerkin_relResidualIndicator_strict_increase :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ)
      (b : Fin 2 ⊕ Fin 1 → ℝ)
      (Q₁ : Matrix (Fin 2 ⊕ Fin 1) (Fin 1) ℝ)
      (Q₂ : Matrix (Fin 2 ⊕ Fin 1) (Fin 2) ℝ)
      (v₁ : Fin 1 → ℝ) (v₂ : Fin 2 → ℝ),
      let G := Matrix.fromBlocks A Bᵀ B 0
      A.PosDef ∧ B.HasFullRowRank ∧ G.IsSymm ∧ IsUnit G ∧ b ≠ 0 ∧
      Function.Injective Q₁.mulVec ∧ Function.Injective Q₂.mulVec ∧
      LinearMap.range Q₁.mulVecLin ≤ LinearMap.range Q₂.mulVecLin ∧
      IsUnit (galerkinMatrix G Q₁) ∧ IsUnit (galerkinMatrix G Q₂) ∧
      IsGalerkinReducedSol G b Q₁ v₁ ∧ (∀ w₁, IsGalerkinReducedSol G b Q₁ w₁ → w₁ = v₁) ∧
      IsGalerkinReducedSol G b Q₂ v₂ ∧ (∀ w₂, IsGalerkinReducedSol G b Q₂ w₂ → w₂ = v₂) ∧
      relResidualIndicator G b (Q₁ *ᵥ v₁) < relResidualIndicator G b (Q₂ *ᵥ v₂) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let G : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ := Matrix.fromBlocks A Bᵀ B 0
  let b : Fin 2 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 3)
  let q₁ : Fin 2 ⊕ Fin 1 → ℝ := Sum.elim (fun i ↦ if i = 0 then 1 else 0) (fun _ ↦ 0)
  let q₂ : Fin 2 ⊕ Fin 1 → ℝ := Sum.elim (fun i ↦ if i = 0 then 0 else 2) (fun _ ↦ 1)
  let Q₁ : Matrix (Fin 2 ⊕ Fin 1) (Fin 1) ℝ := Matrix.of fun i _ ↦ q₁ i
  let Q₂ : Matrix (Fin 2 ⊕ Fin 1) (Fin 2) ℝ := Matrix.of fun i j ↦ if j = 0 then q₁ i else q₂ i
  let v₁ : Fin 1 → ℝ := fun _ ↦ 0
  let v₂ : Fin 2 → ℝ := fun j ↦ if j = 0 then -1 else 1
  have hA : A.PosDef := PosDef.one
  have hB : B.HasFullRowRank := hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦
    ⟨fun j ↦ if j = 0 then y 0 else 0, by
      ext i; fin_cases i; simp [B, mulVec, dotProduct]⟩
  have hG_symm : G.IsSymm := by change Gᵀ = G; simp [G, A, fromBlocks_transpose]
  have hG_unit : IsUnit G := by
    let Ginv : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks (Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0) Bᵀ B
        (Matrix.of fun _ _ ↦ -1)
    refine isUnit_iff_exists_inv.mpr ⟨Ginv, ?_⟩
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [G, Ginv, A, B, Matrix.mul_apply, Fintype.sum_sum_type]
  have hb_ne : b ≠ 0 := fun h0 ↦ by simpa [b] using congrFun h0 (Sum.inr 0)
  have hQ₁_inj : Function.Injective Q₁.mulVec := fun u w huw ↦ by
    ext j; fin_cases j; simpa [Q₁, q₁, mulVec, dotProduct] using congrFun huw (Sum.inl 0)
  have hQ₂_inj : Function.Injective Q₂.mulVec := fun u w huw ↦ by
    have h0 : u 0 = w 0 := by
      simpa [Q₂, q₁, q₂, mulVec, dotProduct, Fin.sum_univ_two] using congrFun huw (Sum.inl 0)
    have h1 : u 1 = w 1 := by
      simpa [Q₂, q₁, q₂, mulVec, dotProduct, Fin.sum_univ_two] using congrFun huw (Sum.inr 0)
    ext j; fin_cases j <;> assumption
  have hrange : LinearMap.range Q₁.mulVecLin ≤ LinearMap.range Q₂.mulVecLin := by
    rintro _ ⟨u, rfl⟩
    refine ⟨fun j ↦ if j = 0 then u 0 else 0, ?_⟩
    ext (i | i) <;> fin_cases i <;> simp [Q₁, Q₂, q₁, q₂, mulVec, dotProduct]
  have hG₁_eq : galerkinMatrix G Q₁ = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [G, A, B, Q₁, q₁, mulVec, dotProduct, Fintype.sum_sum_type]
  have hG₁_unit : IsUnit (galerkinMatrix G Q₁) := hG₁_eq ▸ isUnit_one
  have hG₂_eq : galerkinMatrix G Q₂ = Matrix.of
      (fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 4 else 1) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [G, A, B, Q₂, q₁, q₂, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fin.sum_univ_one, Function.swap]
  have hG₂_unit : IsUnit (galerkinMatrix G Q₂) := by
    rw [isUnit_iff_isUnit_det, hG₂_eq, det_fin_two]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hv₁_sol : IsGalerkinReducedSol G b Q₁ v₁ := by
    rw [isGalerkinReducedSol_iff, hG₁_eq, one_mulVec]
    ext i; fin_cases i; simp [b, Q₁, q₁, v₁, dotProduct, Fintype.sum_sum_type]
  have hv₁_uniq : ∀ w₁, IsGalerkinReducedSol G b Q₁ w₁ → w₁ = v₁ := fun _ hw₁ ↦
    (mulVec_injective_iff_isUnit.mpr hG₁_unit) (hw₁.trans hv₁_sol.symm)
  have hv₂_sol : IsGalerkinReducedSol G b Q₂ v₂ := by
    rw [isGalerkinReducedSol_iff, hG₂_eq]
    ext i; fin_cases i <;>
      norm_num [b, Q₂, q₁, q₂, v₂, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fin.sum_univ_one]
  have hv₂_uniq : ∀ w₂, IsGalerkinReducedSol G b Q₂ w₂ → w₂ = v₂ := fun _ hw₂ ↦
    (mulVec_injective_iff_isUnit.mpr hG₂_unit) (hw₂.trans hv₂_sol.symm)
  have hb_norm_sq : ‖WithLp.toLp 2 b‖ ^ 2 = 9 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [b, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
  have hb_pos : 0 < ‖WithLp.toLp 2 b‖ := by nlinarith [norm_nonneg (WithLp.toLp 2 b)]
  have hr₁_sq : ‖WithLp.toLp 2 (G *ᵥ (Q₁ *ᵥ v₁) - b)‖ ^ 2 = 9 := by
    rw [show v₁ = 0 from rfl, mulVec_zero, mulVec_zero, zero_sub, WithLp.toLp_neg, norm_neg,
      hb_norm_sq]
  have hQ₂v₂ : Q₂ *ᵥ v₂ = Sum.elim (fun i ↦ if i = 0 then -1 else 2) (fun _ ↦ 1) := by
    ext (i | i) <;> fin_cases i <;> simp [Q₂, q₁, q₂, v₂, mulVec, dotProduct, Fin.sum_univ_two]
  have hr₂_eq : G *ᵥ (Q₂ *ᵥ v₂) - b =
      Sum.elim (fun i ↦ if i = 0 then 0 else 2) (fun _ ↦ -4) := by
    rw [hQ₂v₂]
    ext (i | i) <;> fin_cases i <;>
      norm_num [G, A, B, b, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fin.sum_univ_one]
  have hr₂_sq : ‖WithLp.toLp 2 (G *ᵥ (Q₂ *ᵥ v₂) - b)‖ ^ 2 = 20 := by
    rw [hr₂_eq, EuclideanSpace.real_norm_sq_eq]
    norm_num [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
  have hr_lt : ‖WithLp.toLp 2 (G *ᵥ (Q₁ *ᵥ v₁) - b)‖ <
      ‖WithLp.toLp 2 (G *ᵥ (Q₂ *ᵥ v₂) - b)‖ := by
    by_contra! hle
    linarith [pow_le_pow_left₀ (norm_nonneg _) hle 2, hr₁_sq, hr₂_sq]
  refine ⟨A, B, b, Q₁, Q₂, v₁, v₂, hA, hB, hG_symm, hG_unit, hb_ne, hQ₁_inj, hQ₂_inj, hrange,
    hG₁_unit, hG₂_unit, hv₁_sol, hv₁_uniq, hv₂_sol, hv₂_uniq, ?_⟩
  exact div_lt_div_of_pos_right hr_lt hb_pos

end SaddlePointGalerkinNonMonotonicity

/-! ### 3. Normal-Equation Spectral Condition-Number Squaring -/

section NormalEquationConditioning

open scoped Matrix.Norms.L2Operator

private lemma dotProduct_transpose_mul_self_eq_norm_sq {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq r] (M : Matrix m r ℝ) (v : r → ℝ) :
    v ⬝ᵥ ((Mᵀ * M) *ᵥ v) = ‖M.toEuclideanLin (WithLp.toLp 2 v)‖ ^ 2 := by
  have heq : M.toEuclideanLin (WithLp.toLp 2 v) = WithLp.toLp 2 (M *ᵥ v) := rfl
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, heq, EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

private lemma norm_toEuclideanLin_le_mul {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (M : Matrix m r ℝ) (x : EuclideanSpace ℝ r) :
    ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ :=
  M.l2_opNorm_mulVec x.ofLp

/-- On a nonempty finite column index type `r`, the largest eigenvalue of `Mᵀ * M` equals the
squared Euclidean operator norm `‖M‖ ^ 2`. -/
theorem maxEigenvalue_transpose_mul_self_eq_sq {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq r] [Nonempty r] (M : Matrix m r ℝ) (hSymm : (Mᵀ * M).IsSymm) :
    hSymm.maxEigenvalue = ‖M‖ ^ 2 := by
  refine le_antisymm ?_ ?_
  · refine hSymm.maxEigenvalue_le_of_forall_le_dotProduct fun v ↦ ?_
    rw [dotProduct_transpose_mul_self_eq_norm_sq]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le_mul M (WithLp.toLp 2 v)) 2
    have hv_sq : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
    rwa [mul_pow, hv_sq] at hsq
  · obtain ⟨u, hu1, -, hu_att⟩ := exists_unit_eigenvector_conjTranspose_mul_self M
    have hray := hSymm.dotProduct_mulVec_le_maxEigenvalue_mul u.ofLp
    have hu_dot : u.ofLp ⬝ᵥ u.ofLp = 1 := by
      have h := EuclideanSpace.real_norm_sq_eq u; rw [hu1, one_pow] at h
      simpa [dotProduct, sq] using h.symm
    have hquad : u.ofLp ⬝ᵥ ((Mᵀ * M) *ᵥ u.ofLp) = ‖M‖ ^ 2 := by
      rw [dotProduct_transpose_mul_self_eq_norm_sq, WithLp.toLp_ofLp, hu_att]
    rwa [hquad, hu_dot, mul_one] at hray

/-- For a square nonsingular matrix `C : Matrix r r ℝ` on `[Nonempty r]`, the smallest eigenvalue
of `Cᵀ * C` equals `(‖C⁻¹‖ ^ 2)⁻¹`. -/
theorem minEigenvalue_transpose_mul_self_eq_inv_sq {r : Type*} [Fintype r] [DecidableEq r]
    [Nonempty r] {C : Matrix r r ℝ} (hC : IsUnit C) (hSymm : (Cᵀ * C).IsSymm) :
    hSymm.minEigenvalue = (‖C⁻¹‖ ^ 2)⁻¹ := by
  have hdet : IsUnit C.det := C.isUnit_iff_isUnit_det.mp hC
  have h1le : 1 ≤ ‖C‖ * ‖C⁻¹‖ := by simpa only [C.l2CondNumber_def] using one_le_l2CondNumber hC
  have hCinv_pos : 0 < ‖C⁻¹‖ := by
    by_contra hle; rw [le_antisymm (not_lt.mp hle) (norm_nonneg C⁻¹), mul_zero] at h1le; linarith
  have hCinv_sq_pos : 0 < ‖C⁻¹‖ ^ 2 := sq_pos_of_pos hCinv_pos
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hu1, -, hu_att⟩ := exists_unit_eigenvector_conjTranspose_mul_self C⁻¹
    let y : EuclideanSpace ℝ r := C⁻¹.toEuclideanLin u
    have hy_dot : y.ofLp ⬝ᵥ y.ofLp = ‖C⁻¹‖ ^ 2 := by
      have h := EuclideanSpace.real_norm_sq_eq y; rw [hu_att] at h
      simpa [dotProduct, sq] using h.symm
    have hCy : C.toEuclideanLin y = u := by
      ext i; change (C *ᵥ (C⁻¹ *ᵥ u.ofLp)) i = u.ofLp i
      rw [mulVec_mulVec, mul_nonsing_inv C hdet, one_mulVec]
    have hquad : y.ofLp ⬝ᵥ ((Cᵀ * C) *ᵥ y.ofLp) = 1 := by
      rw [dotProduct_transpose_mul_self_eq_norm_sq, WithLp.toLp_ofLp, hCy, hu1, one_pow]
    have hray := hSymm.minEigenvalue_mul_dotProduct_le y.ofLp
    rw [hy_dot, hquad] at hray
    simpa only [one_div] using (le_div_iff₀ hCinv_sq_pos).mpr hray
  · refine hSymm.le_minEigenvalue_of_forall_dotProduct_le fun v ↦ ?_
    let x : EuclideanSpace ℝ r := WithLp.toLp 2 v
    have hinv_x : C⁻¹.toEuclideanLin (C.toEuclideanLin x) = x := by
      ext i; change (C⁻¹ *ᵥ (C *ᵥ v)) i = v i
      rw [mulVec_mulVec, nonsing_inv_mul C hdet, one_mulVec]
    have hle : ‖x‖ ≤ ‖C⁻¹‖ * ‖C.toEuclideanLin x‖ := by
      conv_lhs => rw [← hinv_x]
      exact norm_toEuclideanLin_le_mul C⁻¹ (C.toEuclideanLin x)
    have hsq : ‖x‖ ^ 2 ≤ ‖C⁻¹‖ ^ 2 * ‖C.toEuclideanLin x‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hx_sq : ‖x‖ ^ 2 = v ⬝ᵥ v := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [x, dotProduct, sq]
    rw [dotProduct_transpose_mul_self_eq_norm_sq, ← hx_sq]
    exact (inv_mul_le_iff₀ hCinv_sq_pos).mpr hsq

/-- For every square nonsingular matrix `C : Matrix r r ℝ`, `Cᵀ * C` is symmetric positive
definite. -/
theorem posDef_transpose_mul_self_of_isUnit {r : Type*} [Fintype r] [DecidableEq r]
    {C : Matrix r r ℝ} (hC : IsUnit C) : (Cᵀ * C).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    PosDef.conjTranspose_mul_self C (mulVec_injective_iff_isUnit.mpr hC)

/-- **Normal-equation spectral condition-number squaring**: for every square nonsingular matrix
`C : Matrix r r ℝ` on `[Nonempty r]` and `hPos : (Cᵀ * C).PosDef`,
`hPos.spectralCond = C.l2CondNumber ^ 2`. -/
theorem spectralCond_transpose_mul_self_eq_sq {r : Type*} [Fintype r] [DecidableEq r] [Nonempty r]
    {C : Matrix r r ℝ} (hC : IsUnit C) (hPos : (Cᵀ * C).PosDef) :
    hPos.spectralCond = C.l2CondNumber ^ 2 := by
  rw [PosDef.spectralCond_def, maxEigenvalue_transpose_mul_self_eq_sq C hPos.isHermitian.isSymm,
    minEigenvalue_transpose_mul_self_eq_inv_sq hC hPos.isHermitian.isSymm, div_inv_eq_mul,
    C.l2CondNumber_def, mul_pow]

/-- Column orthonormality `Qᵀ * Q = 1` implies injectivity of `Q.mulVec`. -/
theorem injective_mulVec_of_transpose_mul_eq_one {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq r] {Q : Matrix m r ℝ} (hQ : Qᵀ * Q = 1) :
    Function.Injective Q.mulVec := fun v₁ v₂ hv ↦ by
  calc v₁ = 1 *ᵥ v₁ := (one_mulVec v₁).symm
    _ = (Qᵀ * Q) *ᵥ v₁ := by rw [hQ]
    _ = Qᵀ *ᵥ (Q *ᵥ v₁) := (mulVec_mulVec v₁ Qᵀ Q).symm
    _ = Qᵀ *ᵥ (Q *ᵥ v₂) := by rw [hv]
    _ = (Qᵀ * Q) *ᵥ v₂ := mulVec_mulVec v₂ Qᵀ Q
    _ = 1 *ᵥ v₂ := by rw [hQ]
    _ = v₂ := one_mulVec v₂

/-- For nonsingular `G` and column-orthonormal `Q` (`Qᵀ * Q = 1`), `petrovGalerkinMatrix G Q` is
symmetric positive definite. -/
theorem posDef_petrovGalerkinMatrix_of_orthonormal {m r : Type*} [Fintype m] [DecidableEq m]
    [Finite r] [DecidableEq r] {G : Matrix m m ℝ} (hG : IsUnit G) {Q : Matrix m r ℝ}
    (hQ : Qᵀ * Q = 1) : (petrovGalerkinMatrix G Q).PosDef := by
  have := Fintype.ofFinite r
  exact posDef_petrovGalerkinMatrix hG (injective_mulVec_of_transpose_mul_eq_one hQ)

/-- **Column-orthonormal Petrov–Galerkin spectral conditioning bound**: if `G : Matrix m m ℝ` is
nonsingular and `Q : Matrix m r ℝ` (`[Nonempty r]`) satisfies `Qᵀ * Q = 1`, then
`(posDef_petrovGalerkinMatrix_of_orthonormal hG hQ).spectralCond ≤ G.l2CondNumber ^ 2`. -/
theorem spectralCond_petrovGalerkinMatrix_le_sq_of_orthonormal {m r : Type*} [Fintype m]
    [DecidableEq m] [Fintype r] [DecidableEq r] [Nonempty r] {G : Matrix m m ℝ} (hG : IsUnit G)
    {Q : Matrix m r ℝ} (hQ : Qᵀ * Q = 1) :
    (posDef_petrovGalerkinMatrix_of_orthonormal hG hQ).spectralCond ≤ G.l2CondNumber ^ 2 := by
  have hinjQ : Function.Injective Q.mulVec := injective_mulVec_of_transpose_mul_eq_one hQ
  have hm : Nonempty m := by
    by_contra! hm_empty
    have h01 : (0 : r → ℝ) = fun _ ↦ 1 := hinjQ (Subsingleton.elim _ _)
    obtain ⟨i₀⟩ := ‹Nonempty r›
    exact zero_ne_one (congrFun h01 i₀)
  have hdetG : IsUnit G.det := G.isUnit_iff_isUnit_det.mp hG
  have h1le : 1 ≤ ‖G‖ * ‖G⁻¹‖ := by simpa only [G.l2CondNumber_def] using one_le_l2CondNumber hG
  have hGinv_pos : 0 < ‖G⁻¹‖ := by
    by_contra hle; rw [le_antisymm (not_lt.mp hle) (norm_nonneg G⁻¹), mul_zero] at h1le; linarith
  have hQ_iso (v : r → ℝ) : ‖WithLp.toLp 2 (Q *ᵥ v)‖ ^ 2 = v ⬝ᵥ v := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hdot : (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ v := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQ, one_mulVec]
    simpa [dotProduct, sq] using hdot
  have hquad_eq (v : r → ℝ) :
      v ⬝ᵥ (petrovGalerkinMatrix G Q *ᵥ v) =
        ‖G.toEuclideanLin (WithLp.toLp 2 (Q *ᵥ v))‖ ^ 2 := by
    rw [dotProduct_mulVec_petrovGalerkinMatrix_self, ← mulVec_mulVec]; rfl
  have hcond :=
    (posDef_petrovGalerkinMatrix_of_orthonormal hG hQ).spectralCond_le_of_rayleigh_bounds
    (inv_pos.mpr (sq_pos_of_pos hGinv_pos))
    (fun v ↦ by
      let y : EuclideanSpace ℝ m := WithLp.toLp 2 (Q *ᵥ v)
      have hinv_y : G⁻¹.toEuclideanLin (G.toEuclideanLin y) = y := by
        ext i; change (G⁻¹ *ᵥ (G *ᵥ (Q *ᵥ v))) i = (Q *ᵥ v) i
        rw [mulVec_mulVec, nonsing_inv_mul G hdetG, one_mulVec]
      have hle : ‖y‖ ≤ ‖G⁻¹‖ * ‖G.toEuclideanLin y‖ := by
        conv_lhs => rw [← hinv_y]
        exact norm_toEuclideanLin_le_mul G⁻¹ (G.toEuclideanLin y)
      have hsq : ‖y‖ ^ 2 ≤ ‖G⁻¹‖ ^ 2 * ‖G.toEuclideanLin y‖ ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2
      rw [hquad_eq, ← hQ_iso v]
      exact (inv_mul_le_iff₀ (sq_pos_of_pos hGinv_pos)).mpr hsq)
    (fun v ↦ by
      let y : EuclideanSpace ℝ m := WithLp.toLp 2 (Q *ᵥ v)
      have hsq : ‖G.toEuclideanLin y‖ ^ 2 ≤ ‖G‖ ^ 2 * ‖y‖ ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
          (norm_toEuclideanLin_le_mul G y) 2
      rw [hquad_eq, ← hQ_iso v]; exact hsq)
  rwa [div_inv_eq_mul, ← mul_pow, ← G.l2CondNumber_def] at hcond

end NormalEquationConditioning

/-! ### 4. Snapshot Reproduction and Greedy Sampling Finite-Step Convergence -/

section SnapshotReproduction

variable {m r : Type*} [Fintype m] [Fintype r]

/-- **Exact snapshot reproduction for Galerkin projection**: if `G *ᵥ v_full = b`,
`v_full ∈ LinearMap.range Q.mulVecLin`, `(galerkinMatrix G Q).mulVec` is injective, and
`IsGalerkinReducedSol G b Q v_tilde`, then `Q *ᵥ v_tilde = v_full` and
`relResidualIndicator G b (Q *ᵥ v_tilde) = 0`. -/
theorem eq_snapshot_of_isGalerkinReducedSol {G : Matrix m m ℝ} {b v_full : m → ℝ}
    {Q : Matrix m r ℝ} {v_tilde : r → ℝ} (hfull : G *ᵥ v_full = b)
    (hrange : v_full ∈ LinearMap.range Q.mulVecLin)
    (hinj : Function.Injective (galerkinMatrix G Q).mulVec)
    (hred : IsGalerkinReducedSol G b Q v_tilde) :
    Q *ᵥ v_tilde = v_full ∧ relResidualIndicator G b (Q *ᵥ v_tilde) = 0 := by
  obtain ⟨w, hw⟩ := hrange
  change Q *ᵥ w = v_full at hw
  have hw_sol : galerkinMatrix G Q *ᵥ w = galerkinRhs b Q := by
    rw [galerkinMatrix_def, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hw, hfull,
      galerkinRhs_def]
  have hQv : Q *ᵥ v_tilde = v_full := by rw [hinj (hred.trans hw_sol.symm), hw]
  exact ⟨hQv, relResidualIndicator_eq_zero_of_mulVec_eq (hQv.symm ▸ hfull)⟩

/-- **Exact snapshot reproduction for Petrov–Galerkin projection**: if `G *ᵥ v_full = b`,
`v_full ∈ LinearMap.range Q.mulVecLin`, `(G * Q).mulVec` is injective, and
`IsPetrovGalerkinReducedSol G b Q v_tilde`, then `Q *ᵥ v_tilde = v_full` and
`relResidualIndicator G b (Q *ᵥ v_tilde) = 0`. -/
theorem eq_snapshot_of_isPetrovGalerkinReducedSol {G : Matrix m m ℝ} {b v_full : m → ℝ}
    {Q : Matrix m r ℝ} {v_tilde : r → ℝ} (hfull : G *ᵥ v_full = b)
    (hrange : v_full ∈ LinearMap.range Q.mulVecLin)
    (hinj : Function.Injective (G * Q).mulVec)
    (hred : IsPetrovGalerkinReducedSol G b Q v_tilde) :
    Q *ᵥ v_tilde = v_full ∧ relResidualIndicator G b (Q *ᵥ v_tilde) = 0 := by
  obtain ⟨w, hw⟩ := hrange
  change Q *ᵥ w = v_full at hw
  have hw_sol : petrovGalerkinMatrix G Q *ᵥ w = petrovGalerkinRhs G b Q := by
    rw [petrovGalerkinMatrix_def, ← mulVec_mulVec, ← mulVec_mulVec, hw, hfull,
      petrovGalerkinRhs_def]
  have hsub : petrovGalerkinMatrix G Q *ᵥ (v_tilde - w) = 0 := by
    rw [mulVec_sub, hred, hw_sol, sub_self]
  have hnorm0 : ‖WithLp.toLp 2 ((G * Q) *ᵥ (v_tilde - w))‖ ^ 2 = 0 := by
    rw [← dotProduct_mulVec_petrovGalerkinMatrix_self, hsub, dotProduct_zero]
  have hGQ_eq : (G * Q) *ᵥ v_tilde = (G * Q) *ᵥ w := by
    have h0 : (G * Q) *ᵥ (v_tilde - w) = 0 :=
      congrArg WithLp.ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
    exact sub_eq_zero.mp (by simpa only [mulVec_sub] using h0)
  have hQv : Q *ᵥ v_tilde = v_full := by rw [hinj hGQ_eq, hw]
  exact ⟨hQv, relResidualIndicator_eq_zero_of_mulVec_eq (hQv.symm ▸ hfull)⟩

end SnapshotReproduction

section GreedySampling

variable {P : Type*}

/-- Empirical maximizer `argmax_{μ ∈ T} f μ` over a finite nonempty training set `T : Finset P`. -/
noncomputable def greedyArgmax (T : Finset P) (hT : T.Nonempty) (f : P → ℝ) : P :=
  (Finset.exists_max_image T f hT).choose

/-- Definitional unfolding of `PaperLib.ReducedBasis.greedyArgmax`. -/
theorem greedyArgmax_def (T : Finset P) (hT : T.Nonempty) (f : P → ℝ) :
    greedyArgmax T hT f = (Finset.exists_max_image T f hT).choose := by rfl

/-- Combined membership and maximality specification of `PaperLib.ReducedBasis.greedyArgmax`. -/
theorem greedyArgmax_spec (T : Finset P) (hT : T.Nonempty) (f : P → ℝ) :
    greedyArgmax T hT f ∈ T ∧ ∀ μ ∈ T, f μ ≤ f (greedyArgmax T hT f) :=
  (Finset.exists_max_image T f hT).choose_spec

/-- The selected maximizer `greedyArgmax T hT f` belongs to `T`. -/
theorem greedyArgmax_mem (T : Finset P) (hT : T.Nonempty) (f : P → ℝ) :
    greedyArgmax T hT f ∈ T :=
  (greedyArgmax_spec T hT f).1

/-- Every training parameter `μ ∈ T` satisfies `f μ ≤ f (greedyArgmax T hT f)`. -/
theorem le_apply_greedyArgmax {T : Finset P} (hT : T.Nonempty) (f : P → ℝ) {μ : P}
    (hμ : μ ∈ T) : f μ ≤ f (greedyArgmax T hT f) :=
  (greedyArgmax_spec T hT f).2 μ hμ

/-- If `μ₀ ∈ T` strictly dominates all other parameters in `T`, `greedyArgmax T hT f = μ₀`. -/
theorem greedyArgmax_eq_of_forall_lt {T : Finset P} (hT : T.Nonempty) {f : P → ℝ} {μ₀ : P}
    (hμ₀ : μ₀ ∈ T) (hlt : ∀ μ ∈ T, μ ≠ μ₀ → f μ < f μ₀) :
    greedyArgmax T hT f = μ₀ := by
  by_contra hne
  exact (hlt _ (greedyArgmax_mem T hT f) hne).not_ge (le_apply_greedyArgmax hT f hμ₀)

/-- The **maximum error indicator** `max_{μ ∈ T} η S μ` over `T` at parameter list `S : List P`. -/
noncomputable def greedyMaxIndicator (T : Finset P) (hT : T.Nonempty) (η : List P → P → ℝ)
    (S : List P) : ℝ :=
  η S (greedyArgmax T hT (η S))

/-- Definitional unfolding of `PaperLib.ReducedBasis.greedyMaxIndicator`. -/
theorem greedyMaxIndicator_def (T : Finset P) (hT : T.Nonempty) (η : List P → P → ℝ)
    (S : List P) : greedyMaxIndicator T hT η S = η S (greedyArgmax T hT (η S)) := by rfl

/-- Every training parameter `μ ∈ T` satisfies `η S μ ≤ greedyMaxIndicator T hT η S`. -/
theorem le_greedyMaxIndicator {T : Finset P} (hT : T.Nonempty) (η : List P → P → ℝ) (S : List P)
    {μ : P} (hμ : μ ∈ T) : η S μ ≤ greedyMaxIndicator T hT η S :=
  le_apply_greedyArgmax hT (η S) hμ

/-- `greedyMaxIndicator T hT η S ≤ tol` holds if and only if `η S μ ≤ tol` for all `μ ∈ T`. -/
theorem greedyMaxIndicator_le_iff {T : Finset P} (hT : T.Nonempty) {η : List P → P → ℝ}
    {S : List P} {tol : ℝ} :
    greedyMaxIndicator T hT η S ≤ tol ↔ ∀ μ ∈ T, η S μ ≤ tol :=
  ⟨fun h _ hμ ↦ (le_greedyMaxIndicator hT η S hμ).trans h,
    fun h ↦ h _ (greedyArgmax_mem T hT (η S))⟩

/-- One **greedy enrichment step**: appends `greedyArgmax T hT (η S)` to `S` if
`tol < greedyMaxIndicator T hT η S`, and leaves `S` unchanged otherwise. -/
noncomputable def greedyStep (T : Finset P) (hT : T.Nonempty) (η : List P → P → ℝ) (tol : ℝ)
    (S : List P) : List P :=
  if tol < greedyMaxIndicator T hT η S then S ++ [greedyArgmax T hT (η S)] else S

/-- Definitional unfolding of `PaperLib.ReducedBasis.greedyStep`. -/
theorem greedyStep_def (T : Finset P) (hT : T.Nonempty) (η : List P → P → ℝ) (tol : ℝ)
    (S : List P) :
    greedyStep T hT η tol S =
      if tol < greedyMaxIndicator T hT η S then S ++ [greedyArgmax T hT (η S)] else S := by rfl

/-- Active enrichment branch of `greedyStep` when `tol < greedyMaxIndicator T hT η S`. -/
theorem greedyStep_of_lt {T : Finset P} (hT : T.Nonempty) {η : List P → P → ℝ} {tol : ℝ}
    {S : List P} (hlt : tol < greedyMaxIndicator T hT η S) :
    greedyStep T hT η tol S = S ++ [greedyArgmax T hT (η S)] := by
  rw [greedyStep_def]; split_ifs; rfl

/-- Stopping branch of `greedyStep` when `greedyMaxIndicator T hT η S ≤ tol`. -/
theorem greedyStep_of_le {T : Finset P} (hT : T.Nonempty) {η : List P → P → ℝ} {tol : ℝ}
    {S : List P} (hle : greedyMaxIndicator T hT η S ≤ tol) :
    greedyStep T hT η tol S = S := by
  rw [greedyStep_def]; split_ifs with hlt
  · exact False.elim (hlt.not_ge hle)
  · rfl

/-- `greedyStep T hT η tol S = S` holds if and only if `η S μ ≤ tol` for every `μ ∈ T`. -/
theorem greedyStep_eq_self_iff {T : Finset P} (hT : T.Nonempty) {η : List P → P → ℝ} {tol : ℝ}
    {S : List P} : greedyStep T hT η tol S = S ↔ ∀ μ ∈ T, η S μ ≤ tol := by
  rw [greedyStep_def]
  split_ifs with hlt
  · refine ⟨fun heq ↦ ?_,
      fun hle ↦ False.elim (hlt.not_ge ((greedyMaxIndicator_le_iff hT).mpr hle))⟩
    have hlen := congrArg List.length heq; simp at hlen
  · exact ⟨fun _ ↦ (greedyMaxIndicator_le_iff hT).mp (not_lt.mp hlt), fun _ ↦ rfl⟩

/-- The `k`-th **greedy parameter-selection iterate** starting from `[μ₁]`. -/
noncomputable def greedyIter (T : Finset P) (hT : T.Nonempty) (η : List P → P → ℝ) (tol : ℝ)
    (μ₁ : P) (k : ℕ) : List P :=
  (greedyStep T hT η tol)^[k] [μ₁]

/-- Definitional unfolding of `PaperLib.ReducedBasis.greedyIter`. -/
theorem greedyIter_def (T : Finset P) (hT : T.Nonempty) (η : List P → P → ℝ) (tol : ℝ) (μ₁ : P)
    (k : ℕ) : greedyIter T hT η tol μ₁ k = (greedyStep T hT η tol)^[k] [μ₁] := by rfl

@[simp, grind =]
theorem greedyIter_zero (T : Finset P) (hT : T.Nonempty) (η : List P → P → ℝ) (tol : ℝ)
    (μ₁ : P) : greedyIter T hT η tol μ₁ 0 = [μ₁] := by rfl

/-- One-step recurrence `greedyIter ... (k + 1) = greedyStep ... (greedyIter ... k)`. -/
theorem greedyIter_succ (T : Finset P) (hT : T.Nonempty) (η : List P → P → ℝ) (tol : ℝ)
    (μ₁ : P) (k : ℕ) :
    greedyIter T hT η tol μ₁ (k + 1) = greedyStep T hT η tol (greedyIter T hT η tol μ₁ k) :=
  Function.iterate_succ_apply' (greedyStep T hT η tol) k [μ₁]

private lemma greedyStep_invariants {T : Finset P} (hT : T.Nonempty) {η : List P → P → ℝ}
    {tol : ℝ} (htol : 0 ≤ tol) (hreprod : ∀ S : List P, ∀ μ ∈ S, η S μ ≤ 0) {S : List P}
    (hnodup : S.Nodup) (hsub : ∀ μ ∈ S, μ ∈ T) :
    (greedyStep T hT η tol S).Nodup ∧ (∀ μ ∈ greedyStep T hT η tol S, μ ∈ T) ∧
      S.length ≤ (greedyStep T hT η tol S).length := by
  rw [greedyStep_def]
  split_ifs with hlt
  · have hnot_mem : greedyArgmax T hT (η S) ∉ S := fun hmem ↦
      hlt.not_ge ((hreprod S _ hmem).trans htol)
    refine ⟨List.Nodup.append hnodup (List.nodup_singleton _)
      (List.disjoint_singleton.mpr hnot_mem), ?_, by simp⟩
    intro μ hμ
    rcases List.mem_append.mp hμ with hS | hsing
    · exact hsub μ hS
    · rw [List.mem_singleton] at hsing; exact hsing ▸ greedyArgmax_mem T hT (η S)
  · exact ⟨hnodup, hsub, le_rfl⟩

/-- Under `0 ≤ tol` and `∀ S, ∀ μ ∈ S, η S μ ≤ 0`, every greedy iterate is duplicate-free. -/
theorem nodup_greedyIter {T : Finset P} (hT : T.Nonempty) {η : List P → P → ℝ} {tol : ℝ}
    (htol : 0 ≤ tol) (hreprod : ∀ S : List P, ∀ μ ∈ S, η S μ ≤ 0) {μ₁ : P} (hμ₁ : μ₁ ∈ T)
    (k : ℕ) : (greedyIter T hT η tol μ₁ k).Nodup := by
  suffices h : (greedyIter T hT η tol μ₁ k).Nodup ∧
      ∀ μ ∈ greedyIter T hT η tol μ₁ k, μ ∈ T from h.1
  induction k with
  | zero =>
    rw [greedyIter_zero]
    exact ⟨List.nodup_singleton μ₁, fun _ hμ ↦ (List.mem_singleton.mp hμ) ▸ hμ₁⟩
  | succ k ih =>
    rw [greedyIter_succ]
    have hstep := greedyStep_invariants hT htol hreprod ih.1 ih.2
    exact ⟨hstep.1, hstep.2.1⟩

/-- Every parameter in `greedyIter T hT η tol μ₁ k` (`μ₁ ∈ T`) belongs to `T`. -/
theorem mem_of_mem_greedyIter {T : Finset P} (hT : T.Nonempty) {η : List P → P → ℝ} {tol : ℝ}
    {μ₁ : P} (hμ₁ : μ₁ ∈ T) {k : ℕ} {μ : P} (hμ : μ ∈ greedyIter T hT η tol μ₁ k) : μ ∈ T := by
  induction k generalizing μ with
  | zero => rw [greedyIter_zero, List.mem_singleton] at hμ; exact hμ ▸ hμ₁
  | succ k ih =>
    rw [greedyIter_succ, greedyStep_def] at hμ
    split_ifs at hμ with hlt
    · rcases List.mem_append.mp hμ with hprev | hnew
      · exact ih hprev
      · rw [List.mem_singleton] at hnew; exact hnew ▸ greedyArgmax_mem T hT _
    · exact ih hμ

/-- Under `0 ≤ tol` and `∀ S, ∀ μ ∈ S, η S μ ≤ 0`, every greedy iterate satisfies
`1 ≤ (greedyIter T hT η tol μ₁ k).length ≤ T.card`. -/
theorem length_greedyIter_bounds {T : Finset P} (hT : T.Nonempty) {η : List P → P → ℝ} {tol : ℝ}
    (htol : 0 ≤ tol) (hreprod : ∀ S : List P, ∀ μ ∈ S, η S μ ≤ 0) {μ₁ : P} (hμ₁ : μ₁ ∈ T)
    (k : ℕ) :
    1 ≤ (greedyIter T hT η tol μ₁ k).length ∧ (greedyIter T hT η tol μ₁ k).length ≤ T.card := by
  classical
  have hge1 : 1 ≤ (greedyIter T hT η tol μ₁ k).length := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [greedyIter_succ]
      exact ih.trans (greedyStep_invariants hT htol hreprod
        (nodup_greedyIter hT htol hreprod hμ₁ k)
        (fun _ hμ ↦ mem_of_mem_greedyIter hT hμ₁ hμ)).2.2
  have hnodup := nodup_greedyIter hT htol hreprod hμ₁ k
  have hsub : (greedyIter T hT η tol μ₁ k).toFinset ⊆ T := fun _ hμ ↦
    mem_of_mem_greedyIter hT hμ₁ (List.mem_toFinset.mp hμ)
  exact ⟨hge1, List.toFinset_card_of_nodup hnodup ▸ Finset.card_le_card hsub⟩

private lemma greedyIter_eq_of_fixed {T : Finset P} (hT : T.Nonempty) {η : List P → P → ℝ}
    {tol : ℝ} {μ₁ : P} {j k : ℕ}
    (hfix : greedyStep T hT η tol (greedyIter T hT η tol μ₁ j) = greedyIter T hT η tol μ₁ j)
    (hjk : j ≤ k) : greedyIter T hT η tol μ₁ k = greedyIter T hT η tol μ₁ j := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ _ _ ih => rw [greedyIter_succ, ih, hfix]

private lemma length_greedyIter_succ_of_ne {T : Finset P} (hT : T.Nonempty) {η : List P → P → ℝ}
    {tol : ℝ} {μ₁ : P} {k : ℕ}
    (hne : greedyStep T hT η tol (greedyIter T hT η tol μ₁ k) ≠ greedyIter T hT η tol μ₁ k) :
    (greedyIter T hT η tol μ₁ (k + 1)).length = k + 2 := by
  induction k with
  | zero =>
    rw [greedyIter_succ, greedyIter_zero, greedyStep_def]
    rw [greedyIter_zero, greedyStep_def] at hne
    split_ifs with hlt
    · rfl
    · exact False.elim (hne (by split_ifs; rfl))
  | succ k ih =>
    have hne_prev :
        greedyStep T hT η tol (greedyIter T hT η tol μ₁ k) ≠ greedyIter T hT η tol μ₁ k :=
      fun hfix ↦ hne (by rw [greedyIter_eq_of_fixed hT hfix (Nat.le_succ k), hfix])
    have hlen_prev := ih hne_prev
    rw [greedyIter_succ, greedyStep_def]
    split_ifs with hlt
    · rw [List.length_append, hlen_prev, List.length_singleton]
    · exact False.elim (hne (by rw [greedyStep_def]; split_ifs; rfl))

/-- **Finite-step convergence for all `k` with `T.card ≤ k + 1`**: `greedyIter T hT η tol μ₁ k` is
a fixed point of `greedyStep` satisfying `∀ μ ∈ T, η (greedyIter T hT η tol μ₁ k) μ ≤ tol`. -/
theorem greedyIter_converges_of_card_le_succ {T : Finset P} (hT : T.Nonempty)
    {η : List P → P → ℝ} {tol : ℝ} (htol : 0 ≤ tol)
    (hreprod : ∀ S : List P, ∀ μ ∈ S, η S μ ≤ 0) {μ₁ : P} (hμ₁ : μ₁ ∈ T) {k : ℕ}
    (hk : T.card ≤ k + 1) :
    greedyStep T hT η tol (greedyIter T hT η tol μ₁ k) = greedyIter T hT η tol μ₁ k ∧
      ∀ μ ∈ T, η (greedyIter T hT η tol μ₁ k) μ ≤ tol := by
  have hfix : greedyStep T hT η tol (greedyIter T hT η tol μ₁ k) =
      greedyIter T hT η tol μ₁ k := by
    by_contra hne
    have hlen_eq := length_greedyIter_succ_of_ne hT hne
    have hlen_le := (length_greedyIter_bounds hT htol hreprod hμ₁ (k + 1)).2
    omega
  exact ⟨hfix, (greedyStep_eq_self_iff hT).mp hfix⟩

/-- **Unconditional finite-step convergence of greedy reduced-basis sampling (`k = T.card`)**:
under `0 ≤ tol`, `μ₁ ∈ T`, and `∀ S, ∀ μ ∈ S, η S μ ≤ 0`, `S_final := greedyIter T hT η tol μ₁
T.card` is a duplicate-free fixed point in `T` of length `1 ≤ S_final.length ≤ T.card` achieving
`η S_final μ ≤ tol` for every `μ ∈ T`. -/
theorem greedyIter_converges_at_card {T : Finset P} (hT : T.Nonempty) {η : List P → P → ℝ}
    {tol : ℝ} (htol : 0 ≤ tol) (hreprod : ∀ S : List P, ∀ μ ∈ S, η S μ ≤ 0) {μ₁ : P}
    (hμ₁ : μ₁ ∈ T) :
    let S_final := greedyIter T hT η tol μ₁ T.card
    greedyStep T hT η tol S_final = S_final ∧
      S_final.Nodup ∧
      (∀ μ ∈ S_final, μ ∈ T) ∧
      (1 ≤ S_final.length ∧ S_final.length ≤ T.card) ∧
      (∀ μ ∈ T, η S_final μ ≤ tol) := by
  have hconv := greedyIter_converges_of_card_le_succ hT htol hreprod hμ₁ (Nat.le_succ T.card)
  exact ⟨hconv.1, nodup_greedyIter hT htol hreprod hμ₁ T.card,
    fun _ hμ ↦ mem_of_mem_greedyIter hT hμ₁ hμ,
    length_greedyIter_bounds hT htol hreprod hμ₁ T.card, hconv.2⟩

end GreedySampling

section GreedySamplingWitness

/-- **Concrete `Fin 3` greedy reduced-basis witness with strict early termination**: on
`T = Finset.univ : Finset (Fin 3)` (`T.card = 3`), the parametric linear systems `1 *ᵥ v(μ) = b(μ)`
on `ℝ²` with `b(0) = ![1, 0]`, `b(1) = ![0, 1]`, and `b(2) = ![1, 1]` have a two-dimensional
solution manifold; starting at `μ₁ = 0` with `tol = 1 / 4`, minimum-residual Petrov–Galerkin greedy
sampling enriches `[0]` to `[0, 1]` at step `1` and terminates in `N = 2 < 3 = T.card` snapshots
with zero relative residual across all `μ ∈ T`. -/
theorem exists_greedyIter_fin_three_early_termination :
    ∃ (η : List (Fin 3) → Fin 3 → ℝ),
      let T : Finset (Fin 3) := Finset.univ
      let hT : T.Nonempty := ⟨0, Finset.mem_univ 0⟩
      let tol : ℝ := 1 / 4
      let S_final := greedyIter T hT η tol 0 T.card
      (∀ S : List (Fin 3), ∀ μ ∈ S, η S μ = 0) ∧
      tol < greedyMaxIndicator T hT η [0] ∧
      S_final = [0, 1] ∧
      S_final.length = 2 ∧
      S_final.length < T.card ∧
      greedyStep T hT η tol S_final = S_final ∧
      (∀ μ ∈ T, η S_final μ = 0) ∧
      (∀ μ ∈ T, η S_final μ ≤ tol) := by
  let b : Fin 3 → Fin 2 → ℝ := fun μ i ↦
    if μ = 0 then (if i = 0 then 1 else 0)
    else if μ = 1 then (if i = 0 then 0 else 1)
    else 1
  let snapMat (S : List (Fin 3)) : Matrix (Fin 2) (Fin S.length) ℝ :=
    Matrix.of fun i j ↦ b (S.get j) i
  have hv_exists : ∃ v_pg : (S : List (Fin 3)) → Fin 3 → Fin S.length → ℝ,
      ∀ S μ, IsPetrovGalerkinReducedSol 1 (b μ) (snapMat S) (v_pg S μ) :=
    ⟨fun S μ ↦ ((snapMat S).pinv.toEuclideanLin (WithLp.toLp 2 (b μ))).ofLp, fun S μ ↦ by
      rw [isPetrovGalerkinReducedSol_iff_isLeastSquaresSol, Matrix.one_mul, WithLp.toLp_ofLp]
      exact (snapMat S).isLeastSquaresSol_pinv (WithLp.toLp 2 (b μ))⟩
  obtain ⟨v_pg, hpg⟩ := hv_exists
  let η (S : List (Fin 3)) (μ : Fin 3) : ℝ :=
    relResidualIndicator 1 (b μ) (snapMat S *ᵥ v_pg S μ)
  have hzero_of_col {S : List (Fin 3)} {μ : Fin 3} (w : Fin S.length → ℝ)
      (hw : snapMat S *ᵥ w = b μ) : η S μ = 0 := by
    have hle : η S μ ≤ 0 := calc
      η S μ ≤ relResidualIndicator 1 (b μ) (snapMat S *ᵥ w) :=
        relResidualIndicator_le_of_isPetrovGalerkinReducedSol (hpg S μ) w
      _ = relResidualIndicator 1 (b μ) (b μ) := by rw [hw]
      _ = 0 := relResidualIndicator_eq_zero_of_mulVec_eq (one_mulVec (b μ))
    exact le_antisymm hle (relResidualIndicator_nonneg _ _ _)
  have hreprod_eq (S : List (Fin 3)) (μ : Fin 3) (hμ : μ ∈ S) : η S μ = 0 := by
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hμ
    refine hzero_of_col (Pi.single idx 1) ?_
    ext i
    rw [← hidx]
    simp [snapMat, mulVec, dotProduct, Pi.single_apply]
  have hη0_0 : η [0] 0 = 0 := hreprod_eq [0] 0 (by simp)
  have hη0_1 : η [0] 1 = 1 := by
    refine le_antisymm ?_ ?_
    · have hle := relResidualIndicator_le_of_isPetrovGalerkinReducedSol (hpg [0] 1) 0
      have hb1_ne : b 1 ≠ 0 := fun h ↦ by simpa [b] using congrFun h 1
      rwa [mulVec_zero, relResidualIndicator_at_zero 1 hb1_ne] at hle
    · dsimp only [η]
      rw [relResidualIndicator_def, one_mulVec]
      have hb1_norm : ‖WithLp.toLp 2 (b 1)‖ = 1 := by
        have hsq : ‖WithLp.toLp 2 (b 1)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.real_norm_sq_eq]; simp [b]
        nlinarith [norm_nonneg (WithLp.toLp 2 (b 1))]
      rw [hb1_norm, div_one]
      have hres1 : (snapMat [0] *ᵥ v_pg [0] 1 - b 1) 1 = -1 := by
        simp [snapMat, b, mulVec, dotProduct]
      have hsq : 1 ≤ ‖WithLp.toLp 2 (snapMat [0] *ᵥ v_pg [0] 1 - b 1)‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        change 1 ≤ (snapMat [0] *ᵥ v_pg [0] 1 - b 1) 0 ^ 2 +
          (snapMat [0] *ᵥ v_pg [0] 1 - b 1) 1 ^ 2
        rw [hres1]
        nlinarith [sq_nonneg ((snapMat [0] *ᵥ v_pg [0] 1 - b 1) 0)]
      by_contra! hlt
      linarith [pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero, hsq]
  have hη0_2 : η [0] 2 < 1 := by
    let w₀ : Fin [0].length → ℝ := fun _ ↦ 1
    have hle := relResidualIndicator_le_of_isPetrovGalerkinReducedSol (hpg [0] 2) w₀
    have hw0_eq : (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (snapMat [0] *ᵥ w₀) - b 2 =
        fun i ↦ if i = 0 then 0 else -1 := by
      rw [one_mulVec]; ext i; fin_cases i <;> simp [snapMat, b, w₀, mulVec, dotProduct]
    have hnum_sq : ‖WithLp.toLp 2 ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
        (snapMat [0] *ᵥ w₀) - b 2)‖ ^ 2 = 1 := by
      rw [hw0_eq, EuclideanSpace.real_norm_sq_eq]; simp
    have hden_sq : ‖WithLp.toLp 2 (b 2)‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [b]
    have hden_gt1 : 1 < ‖WithLp.toLp 2 (b 2)‖ := by
      by_contra! hle1
      linarith [pow_le_pow_left₀ (norm_nonneg _) hle1 2, hden_sq]
    have hnum_eq1 : ‖WithLp.toLp 2 ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
        (snapMat [0] *ᵥ w₀) - b 2)‖ = 1 := by
      nlinarith [norm_nonneg (WithLp.toLp 2 ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
        (snapMat [0] *ᵥ w₀) - b 2)), hnum_sq]
    exact lt_of_le_of_lt hle (by
      rw [relResidualIndicator_def, hnum_eq1, div_lt_one (by linarith)]; exact hden_gt1)
  let T : Finset (Fin 3) := Finset.univ
  let hT : T.Nonempty := ⟨0, Finset.mem_univ 0⟩
  let tol : ℝ := 1 / 4
  have hargmax0 : greedyArgmax T hT (η [0]) = 1 := by
    refine greedyArgmax_eq_of_forall_lt hT (Finset.mem_univ 1) fun μ _ hne ↦ ?_
    rw [hη0_1]
    fin_cases μ
    · change η [0] 0 < 1; linarith [hη0_0]
    · exact False.elim (hne rfl)
    · exact hη0_2
  have hmax0 : greedyMaxIndicator T hT η [0] = 1 := by
    rw [greedyMaxIndicator_def, hargmax0, hη0_1]
  have hstep0 : greedyIter T hT η tol 0 1 = [0, 1] := by
    rw [greedyIter_succ, greedyIter_zero, greedyStep_of_lt hT (by rw [hmax0]; norm_num [tol]),
      hargmax0]
    rfl
  have hη01_all : ∀ μ : Fin 3, η [0, 1] μ = 0 := fun μ ↦ by
    fin_cases μ
    · exact hreprod_eq [0, 1] 0 (by simp)
    · exact hreprod_eq [0, 1] 1 (by simp)
    · refine hzero_of_col (fun _ ↦ 1) ?_
      ext i; fin_cases i <;> simp [snapMat, b, mulVec, dotProduct, Fin.sum_univ_two]
  have hstep01_fix : greedyStep T hT η tol [0, 1] = [0, 1] :=
    (greedyStep_eq_self_iff hT).mpr fun μ _ ↦ by rw [hη01_all μ]; norm_num [tol]
  have hcard : T.card = 3 := Fintype.card_fin 3
  have hstep1 : greedyIter T hT η tol 0 2 = [0, 1] := by
    rw [greedyIter_succ, hstep0, hstep01_fix]
  have hfinal_eq : greedyIter T hT η tol 0 T.card = [0, 1] := by
    rw [hcard, greedyIter_succ, hstep1, hstep01_fix]
  refine ⟨η, hreprod_eq, by rw [hmax0]; norm_num [tol], hfinal_eq, by rw [hfinal_eq]; rfl,
    by rw [hfinal_eq, hcard]; decide, by rw [hfinal_eq]; exact hstep01_fix,
    fun μ _ ↦ by rw [hfinal_eq]; exact hη01_all μ,
    fun μ _ ↦ by rw [hfinal_eq, hη01_all μ]; norm_num [tol]⟩

end GreedySamplingWitness

end PaperLib.ReducedBasis

