module

public import PaperLib.Analysis.InnerProductSpace.GeneralTikhonov
public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

import Mathlib.Algebra.Order.Star.Real

/-!
# Generalized Cross-Validation and Linear Regularizing Operators

This module develops the algebraic, variational, and spectral theory of Golub–Heath–Wahba
Generalized Cross-Validation (GCV), linear regularizing influence and residual operators, and
general-form Tikhonov regularizing matrices over `ℝ`:

1. **Influence matrix, residual operator, effective residual DoF, and GCV score**:
   `Matrix.influenceMatrix`, `Matrix.residualMatrix`, `Matrix.residualDoF`, and `Matrix.gcvScore`,
   together with entrywise, matrix-vector, trace, nonnegativity, and homogeneity identities.
2. **Orthogonal conjugation invariance and constant-diagonal leave-one-out reduction**:
   conjugation covariance of `Matrix.influenceMatrix` and `Matrix.residualMatrix`, orthogonal
   invariance of `Matrix.residualDoF` and `Matrix.gcvScore`, and reduction of the sum of squared
   diagonal-weighted leave-one-out residuals to `(Fintype.card m : ℝ) ^ 2 * gcvScore K KSharp g`
   whenever `Matrix.residualMatrix` has constant nonzero diagonal.
3. **General-form Tikhonov regularizing operator, Loewner positivity, and residual-DoF kernel
   characterization**: `Matrix.genTikhonovRegMatrix`, variational equivalence with
   `Matrix.genTikhonovSol` and unique global minimization of
   `vecL2NormSq (K *ᵥ x - g) + α * vecL2NormSq (Ω *ᵥ x)`, specialization to
   `Matrix.tikhonovMatrix` at `Ω = 1`, symmetry and positive semidefiniteness of the influence and
   residual matrices, trace bounds `0 ≤ residualDoF ≤ Fintype.card m`, and exact kernel and
   dimension characterizations of strict residual-DoF positivity.
4. **Compact SVD spectral formula and dimension-`2` witnesses**:
   compact singular-value spectral filter representation of `genTikhonovRegMatrix` and
   `residualDoF` at `Ω = 1`, together with concrete `Fin 2` positive and sharpness witnesses.

## Main declarations

- `Matrix.influenceMatrix`, `Matrix.residualMatrix`, `Matrix.residualDoF`, `Matrix.gcvScore`:
  linear regularizing influence/hat operator, residual operator, effective residual degrees of
  freedom, and GCV score functional.
- `Matrix.influenceMatrix_orthogonal_conj`, `Matrix.residualMatrix_orthogonal_conj`,
  `Matrix.residualDoF_orthogonal_conj`, `Matrix.gcvScore_orthogonal_conj`,
  `Matrix.sum_div_diag_residualMatrix_sq_eq_card_sq_mul_gcvScore`: orthogonal conjugation
  invariance and constant-diagonal leave-one-out identity.
- `Matrix.genTikhonovRegMatrix`, `Matrix.genTikhonovRegMatrix_mulVec_eq_genTikhonovSol`,
  `Matrix.isMinOn_tikhonovPenalty_iff_eq_genTikhonovRegMatrix_mulVec`,
  `Matrix.existsUnique_isMinOn_tikhonovPenalty`, `Matrix.hasJointTrivialKernel_one_right`,
  `Matrix.genTikhonovRegMatrix_one_right_eq_tikhonovMatrix`: general-form Tikhonov regularizing
  matrix, variational minimization, and standard Tikhonov bridge.
- `Matrix.isSymm_influenceMatrix_genTikhonovRegMatrix`,
  `Matrix.isSymm_residualMatrix_genTikhonovRegMatrix`,
  `Matrix.dotProduct_influenceMatrix_genTikhonovRegMatrix_mulVec`,
  `Matrix.dotProduct_residualMatrix_genTikhonovRegMatrix_mulVec`,
  `Matrix.posSemidef_influenceMatrix_genTikhonovRegMatrix`,
  `Matrix.posSemidef_residualMatrix_genTikhonovRegMatrix`,
  `Matrix.residualDoF_genTikhonovRegMatrix_nonneg`,
  `Matrix.residualDoF_genTikhonovRegMatrix_le_card`: symmetry, quadratic form identities, positive
  semidefiniteness, and residual trace bounds.
- `Matrix.residualMatrix_genTikhonovRegMatrix_mulVec_eq_zero_iff`,
  `Matrix.residualDoF_genTikhonovRegMatrix_pos_iff`,
  `Matrix.residualDoF_genTikhonovRegMatrix_one_pos`,
  `Matrix.residualDoF_genTikhonovRegMatrix_pos_of_finrank_ker_lt`: exact kernel and dimension
  criteria for strict residual-DoF positivity.
- `Matrix.CompactSVD.IsCompactSVD.genTikhonovRegMatrix_one_eq`,
  `Matrix.CompactSVD.IsCompactSVD.influenceMatrix_genTikhonovRegMatrix_one_eq`,
  `Matrix.CompactSVD.IsCompactSVD.residualDoF_genTikhonovRegMatrix_one`,
  `Matrix.residualDoF_eval_genTikhonovRegMatrix_one`,
  `Matrix.exists_gcvScore_pos_fin_two`,
  `Matrix.residualDoF_genTikhonovRegMatrix_zero_omega_eq_zero_fin_two`: compact SVD spectral
  filter formulas and `Fin 2` witnesses.

## References

* Vladimir V Kryzhniy, *Exponential relaxation data analysis by parametrized regularization of
  severely ill-posed Fredholm integral equations of the first kind*, arXiv:2307.05878 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

open PaperLib.Matrix

/-! ### 1. Influence Matrix, Residual Operator, Effective Residual DoF, and GCV Score -/

section InfluenceMatrix

variable {m n : Type*} [Fintype n]

/-- The linear regularizing *influence matrix* (or *hat matrix*) `K * KSharp : Matrix m m ℝ`
mapping observation data `g : m → ℝ` to the reconstructed data `K *ᵥ (KSharp *ᵥ g)`. -/
def influenceMatrix (K : Matrix m n ℝ) (KSharp : Matrix n m ℝ) : Matrix m m ℝ :=
  K * KSharp

/-- Definitional formula for `Matrix.influenceMatrix`. -/
theorem influenceMatrix_def (K : Matrix m n ℝ) (KSharp : Matrix n m ℝ) :
    influenceMatrix K KSharp = K * KSharp := rfl

/-- Entrywise expansion of `Matrix.influenceMatrix`. -/
@[simp, grind =]
theorem influenceMatrix_apply (K : Matrix m n ℝ) (KSharp : Matrix n m ℝ) (i j : m) :
    influenceMatrix K KSharp i j = ∑ l : n, K i l * KSharp l j := rfl

/-- The influence matrix of the zero forward operator is zero. -/
@[simp, grind =]
theorem influenceMatrix_zero_left (KSharp : Matrix n m ℝ) :
    influenceMatrix (0 : Matrix m n ℝ) KSharp = 0 := by
  simp [influenceMatrix]

/-- The influence matrix of the zero regularizing operator is zero. -/
@[simp, grind =]
theorem influenceMatrix_zero_right (K : Matrix m n ℝ) :
    influenceMatrix K (0 : Matrix n m ℝ) = 0 := by
  simp [influenceMatrix]

/-- Matrix-vector action of `Matrix.influenceMatrix`. -/
theorem influenceMatrix_mulVec [Fintype m] (K : Matrix m n ℝ) (KSharp : Matrix n m ℝ)
    (g : m → ℝ) :
    influenceMatrix K KSharp *ᵥ g = K *ᵥ (KSharp *ᵥ g) := by
  rw [influenceMatrix_def, Matrix.mulVec_mulVec]

end InfluenceMatrix

section ResidualMatrix

variable {m n : Type*} [Fintype n] [DecidableEq m]

/-- The linear regularizing *residual matrix* `1 - K * KSharp : Matrix m m ℝ` mapping observation
data `g : m → ℝ` to the residual `g - K *ᵥ (KSharp *ᵥ g)`. -/
def residualMatrix (K : Matrix m n ℝ) (KSharp : Matrix n m ℝ) : Matrix m m ℝ :=
  1 - K * KSharp

/-- Definitional formula for `Matrix.residualMatrix`. -/
theorem residualMatrix_def (K : Matrix m n ℝ) (KSharp : Matrix n m ℝ) :
    residualMatrix K KSharp = 1 - K * KSharp := rfl

/-- `Matrix.residualMatrix` equals `1 - Matrix.influenceMatrix`. -/
theorem residualMatrix_eq_one_sub_influenceMatrix (K : Matrix m n ℝ) (KSharp : Matrix n m ℝ) :
    residualMatrix K KSharp = 1 - influenceMatrix K KSharp := rfl

/-- Entrywise expansion of `Matrix.residualMatrix`. -/
@[simp, grind =]
theorem residualMatrix_apply (K : Matrix m n ℝ) (KSharp : Matrix n m ℝ) (i j : m) :
    residualMatrix K KSharp i j = (1 : Matrix m m ℝ) i j - ∑ l : n, K i l * KSharp l j := rfl

/-- For the zero forward operator, `Matrix.residualMatrix` is the identity matrix. -/
@[simp, grind =]
theorem residualMatrix_zero_left (KSharp : Matrix n m ℝ) :
    residualMatrix (0 : Matrix m n ℝ) KSharp = 1 := by
  simp [residualMatrix]

/-- For the zero regularizing operator, `Matrix.residualMatrix` is the identity matrix. -/
@[simp, grind =]
theorem residualMatrix_zero_right (K : Matrix m n ℝ) :
    residualMatrix K (0 : Matrix n m ℝ) = 1 := by
  simp [residualMatrix]

/-- Matrix-vector action of `Matrix.residualMatrix`:
`(1 - K * KSharp) *ᵥ g = g - K *ᵥ (KSharp *ᵥ g)`. -/
theorem residualMatrix_mulVec [Fintype m] (K : Matrix m n ℝ) (KSharp : Matrix n m ℝ)
    (g : m → ℝ) :
    residualMatrix K KSharp *ᵥ g = g - K *ᵥ (KSharp *ᵥ g) := by
  rw [residualMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]

end ResidualMatrix

section GCVFunctional

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]

/-- The *effective residual degrees of freedom* `(1 - K * KSharp).trace` of a forward operator `K`
paired with a linear regularizing operator `KSharp`. -/
def residualDoF (K : Matrix m n ℝ) (KSharp : Matrix n m ℝ) : ℝ :=
  (residualMatrix K KSharp).trace

/-- Definitional formula for `Matrix.residualDoF`. -/
theorem residualDoF_def (K : Matrix m n ℝ) (KSharp : Matrix n m ℝ) :
    residualDoF K KSharp = (residualMatrix K KSharp).trace := rfl

/-- Decomposition of `Matrix.residualDoF` as `(Fintype.card m : ℝ) - (K * KSharp).trace`. -/
theorem residualDoF_eq_card_sub_trace (K : Matrix m n ℝ) (KSharp : Matrix n m ℝ) :
    residualDoF K KSharp = (Fintype.card m : ℝ) - (K * KSharp).trace := by
  rw [residualDoF_def, residualMatrix_def, Matrix.trace_sub, Matrix.trace_one]

/-- For the zero forward operator, the effective residual degrees of freedom equals
`Fintype.card m`. -/
@[simp, grind =]
theorem residualDoF_zero_left (KSharp : Matrix n m ℝ) :
    residualDoF (0 : Matrix m n ℝ) KSharp = Fintype.card m := by
  rw [residualDoF_eq_card_sub_trace, Matrix.zero_mul, Matrix.trace_zero, sub_zero]

/-- For the zero regularizing operator, the effective residual degrees of freedom equals
`Fintype.card m`. -/
@[simp, grind =]
theorem residualDoF_zero_right (K : Matrix m n ℝ) :
    residualDoF K (0 : Matrix n m ℝ) = Fintype.card m := by
  rw [residualDoF_eq_card_sub_trace, Matrix.mul_zero, Matrix.trace_zero, sub_zero]

/-- The Golub–Heath–Wahba *generalized cross-validation (GCV) score*
`vecL2NormSq (K *ᵥ (KSharp *ᵥ g) - g) / (residualDoF K KSharp) ^ 2` for forward operator `K`,
linear regularizing operator `KSharp`, and observation vector `g` (using Mathlib's `x / 0 = 0`
convention when `residualDoF K KSharp = 0`). -/
noncomputable def gcvScore (K : Matrix m n ℝ) (KSharp : Matrix n m ℝ) (g : m → ℝ) : ℝ :=
  vecL2NormSq (K *ᵥ (KSharp *ᵥ g) - g) / (residualDoF K KSharp) ^ 2

/-- Definitional formula for `Matrix.gcvScore`. -/
theorem gcvScore_def (K : Matrix m n ℝ) (KSharp : Matrix n m ℝ) (g : m → ℝ) :
    gcvScore K KSharp g = vecL2NormSq (K *ᵥ (KSharp *ᵥ g) - g) / (residualDoF K KSharp) ^ 2 := rfl

/-- Representation of `Matrix.gcvScore` via `Matrix.residualMatrix`. -/
theorem gcvScore_eq_vecL2NormSq_residualMatrix_div (K : Matrix m n ℝ) (KSharp : Matrix n m ℝ)
    (g : m → ℝ) :
    gcvScore K KSharp g =
      vecL2NormSq (residualMatrix K KSharp *ᵥ g) / (residualDoF K KSharp) ^ 2 := by
  rw [gcvScore_def, residualMatrix_mulVec, ← neg_sub (K *ᵥ (KSharp *ᵥ g)) g, vecL2NormSq_neg]

/-- The GCV score is always nonnegative. -/
theorem gcvScore_nonneg (K : Matrix m n ℝ) (KSharp : Matrix n m ℝ) (g : m → ℝ) :
    0 ≤ gcvScore K KSharp g :=
  div_nonneg (vecL2NormSq_nonneg _) (sq_nonneg _)

/-- At zero observation data `g = 0`, the GCV score vanishes. -/
@[simp, grind =]
theorem gcvScore_zero_data (K : Matrix m n ℝ) (KSharp : Matrix n m ℝ) :
    gcvScore K KSharp 0 = 0 := by
  simp [gcvScore]

/-- Evenness of `Matrix.gcvScore` in the observation vector `g`. -/
@[simp, grind =]
theorem gcvScore_neg_data (K : Matrix m n ℝ) (KSharp : Matrix n m ℝ) (g : m → ℝ) :
    gcvScore K KSharp (-g) = gcvScore K KSharp g := by
  rw [gcvScore_eq_vecL2NormSq_residualMatrix_div, gcvScore_eq_vecL2NormSq_residualMatrix_div,
    Matrix.mulVec_neg, vecL2NormSq_neg]

/-- Quadratic homogeneity of `Matrix.gcvScore` under scalar multiplication of the data `g`. -/
@[simp, grind =]
theorem gcvScore_smul_data (K : Matrix m n ℝ) (KSharp : Matrix n m ℝ) (c : ℝ) (g : m → ℝ) :
    gcvScore K KSharp (c • g) = c ^ 2 * gcvScore K KSharp g := by
  rw [gcvScore_eq_vecL2NormSq_residualMatrix_div, gcvScore_eq_vecL2NormSq_residualMatrix_div,
    Matrix.mulVec_smul, vecL2NormSq_smul, mul_div_assoc]

end GCVFunctional

/-! ### 2. Orthogonal Invariance and Constant-Diagonal Leave-One-Out Reduction -/

section OrthogonalInvariance

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma vecL2NormSq_orthogonal_mulVec (U : Matrix.orthogonalGroup m ℝ) (v : m → ℝ) :
    vecL2NormSq (U.val *ᵥ v) = vecL2NormSq v := by
  have hU : U.valᵀ * U.val = 1 := (Matrix.mem_orthogonalGroup_iff' m ℝ).mp U.property
  rw [vecL2NormSq_eq_dotProduct, vecL2NormSq_eq_dotProduct, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

/-- Under orthogonal coordinate transformations `U ∈ O(m)` and `V ∈ O(n)`, the influence matrix of
`(U * K * Vᵀ, V * KSharp * Uᵀ)` conjugates by `U`. -/
theorem influenceMatrix_orthogonal_conj (U : Matrix.orthogonalGroup m ℝ)
    (V : Matrix.orthogonalGroup n ℝ) (K : Matrix m n ℝ) (KSharp : Matrix n m ℝ) :
    influenceMatrix (U.val * K * V.valᵀ) (V.val * KSharp * U.valᵀ) =
      U.val * influenceMatrix K KSharp * U.valᵀ := by
  have hV : V.valᵀ * V.val = 1 := (Matrix.mem_orthogonalGroup_iff' n ℝ).mp V.property
  calc influenceMatrix (U.val * K * V.valᵀ) (V.val * KSharp * U.valᵀ)
      = U.val * K * (V.valᵀ * V.val) * KSharp * U.valᵀ := by
          simp only [influenceMatrix_def, Matrix.mul_assoc]
    _ = U.val * influenceMatrix K KSharp * U.valᵀ := by
          rw [hV, Matrix.mul_one, influenceMatrix_def]
          simp only [Matrix.mul_assoc]

/-- Under orthogonal coordinate transformations `U ∈ O(m)` and `V ∈ O(n)`, the residual matrix of
`(U * K * Vᵀ, V * KSharp * Uᵀ)` conjugates by `U`. -/
theorem residualMatrix_orthogonal_conj (U : Matrix.orthogonalGroup m ℝ)
    (V : Matrix.orthogonalGroup n ℝ) (K : Matrix m n ℝ) (KSharp : Matrix n m ℝ) :
    residualMatrix (U.val * K * V.valᵀ) (V.val * KSharp * U.valᵀ) =
      U.val * residualMatrix K KSharp * U.valᵀ := by
  have hU : U.val * U.valᵀ = 1 := (Matrix.mem_orthogonalGroup_iff m ℝ).mp U.property
  rw [residualMatrix_eq_one_sub_influenceMatrix, influenceMatrix_orthogonal_conj,
    residualMatrix_eq_one_sub_influenceMatrix, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU]

/-- **Orthogonal invariance of effective residual degrees of freedom.** Transforming
`(K, KSharp)` to `(U * K * Vᵀ, V * KSharp * Uᵀ)` for `U ∈ O(m)` and `V ∈ O(n)` preserves
`Matrix.residualDoF`. -/
theorem residualDoF_orthogonal_conj (U : Matrix.orthogonalGroup m ℝ)
    (V : Matrix.orthogonalGroup n ℝ) (K : Matrix m n ℝ) (KSharp : Matrix n m ℝ) :
    residualDoF (U.val * K * V.valᵀ) (V.val * KSharp * U.valᵀ) = residualDoF K KSharp := by
  have hU : U.valᵀ * U.val = 1 := (Matrix.mem_orthogonalGroup_iff' m ℝ).mp U.property
  rw [residualDoF_def, residualMatrix_orthogonal_conj, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    hU, Matrix.one_mul, residualDoF_def]

/-- **Orthogonal invariance of the GCV score.** Transforming `(K, KSharp, g)` to
`(U * K * Vᵀ, V * KSharp * Uᵀ, U *ᵥ g)` for `U ∈ O(m)` and `V ∈ O(n)` preserves
`Matrix.gcvScore`. -/
theorem gcvScore_orthogonal_conj (U : Matrix.orthogonalGroup m ℝ)
    (V : Matrix.orthogonalGroup n ℝ) (K : Matrix m n ℝ) (KSharp : Matrix n m ℝ) (g : m → ℝ) :
    gcvScore (U.val * K * V.valᵀ) (V.val * KSharp * U.valᵀ) (U.val *ᵥ g) = gcvScore K KSharp g := by
  have hU : U.valᵀ * U.val = 1 := (Matrix.mem_orthogonalGroup_iff' m ℝ).mp U.property
  have hres : residualMatrix (U.val * K * V.valᵀ) (V.val * KSharp * U.valᵀ) *ᵥ (U.val *ᵥ g) =
      U.val *ᵥ (residualMatrix K KSharp *ᵥ g) := by
    rw [residualMatrix_orthogonal_conj, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      hU, Matrix.mul_one, Matrix.mulVec_mulVec]
  rw [gcvScore_eq_vecL2NormSq_residualMatrix_div, hres, vecL2NormSq_orthogonal_mulVec,
    residualDoF_orthogonal_conj, ← gcvScore_eq_vecL2NormSq_residualMatrix_div]

end OrthogonalInvariance

section LeaveOneOutConstantDiag

/-- **Constant-diagonal leave-one-out reduction.** If `m` is nonempty and every diagonal entry of
`residualMatrix K KSharp` equals a nonzero scalar `c`, then the sum of squared diagonal-weighted
residuals equals `(Fintype.card m : ℝ) ^ 2 * gcvScore K KSharp g`. -/
theorem sum_div_diag_residualMatrix_sq_eq_card_sq_mul_gcvScore {m n : Type*} [Fintype m]
    [Nonempty m] [Fintype n] [DecidableEq m] {K : Matrix m n ℝ} {KSharp : Matrix n m ℝ} {c : ℝ}
    (hdiag : ∀ i : m, residualMatrix K KSharp i i = c) (hc : c ≠ 0) (g : m → ℝ) :
    ∑ i : m, ((K *ᵥ (KSharp *ᵥ g) - g) i / residualMatrix K KSharp i i) ^ 2 =
      (Fintype.card m : ℝ) ^ 2 * gcvScore K KSharp g := by
  have hdof : residualDoF K KSharp = (Fintype.card m : ℝ) * c := by
    rw [residualDoF_def, Matrix.trace]
    simp only [Matrix.diag_apply, hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ i : m, ((K *ᵥ (KSharp *ᵥ g) - g) i / residualMatrix K KSharp i i) ^ 2 =
      vecL2NormSq (K *ᵥ (KSharp *ᵥ g) - g) / c ^ 2 := by
    rw [vecL2NormSq_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hdiag i, div_pow]
  rw [hsum, gcvScore_def, hdof]
  field_simp [hc, hcard]

end LeaveOneOutConstantDiag

/-! ### 3. General-Form Tikhonov Regularizing Operator, Positivity, and Effective DoF -/

section GenTikhonovRegMatrix

variable {m p n : Type*} [Fintype m] [Fintype p] [Fintype n]

/-- The *general-form Tikhonov regularizing matrix* `(Kᵀ * K + α • (Ωᵀ * Ω))⁻¹ * Kᵀ` for forward
operator `K : Matrix m n ℝ`, penalty operator `Ω : Matrix p n ℝ`, and parameter `α : ℝ` (with
Mathlib's nonsingular inverse convention). -/
noncomputable def genTikhonovRegMatrix [DecidableEq n] (K : Matrix m n ℝ) (Ω : Matrix p n ℝ)
    (α : ℝ) : Matrix n m ℝ :=
  (Kᵀ * K + α • (Ωᵀ * Ω))⁻¹ * Kᵀ

/-- Definitional formula for `Matrix.genTikhonovRegMatrix`. -/
theorem genTikhonovRegMatrix_def [DecidableEq n] (K : Matrix m n ℝ) (Ω : Matrix p n ℝ) (α : ℝ) :
    genTikhonovRegMatrix K Ω α = (Kᵀ * K + α • (Ωᵀ * Ω))⁻¹ * Kᵀ := rfl

/-- For the zero forward operator, `Matrix.genTikhonovRegMatrix` is zero. -/
@[simp, grind =]
theorem genTikhonovRegMatrix_zero_left [DecidableEq n] (Ω : Matrix p n ℝ) (α : ℝ) :
    genTikhonovRegMatrix (0 : Matrix m n ℝ) Ω α = 0 := by
  simp [genTikhonovRegMatrix]

/-- At zero regularization parameter `α = 0`, `Matrix.genTikhonovRegMatrix` reduces to
`(Kᵀ * K)⁻¹ * Kᵀ`. -/
@[simp, grind =]
theorem genTikhonovRegMatrix_zero_param [DecidableEq n] (K : Matrix m n ℝ) (Ω : Matrix p n ℝ) :
    genTikhonovRegMatrix K Ω 0 = (Kᵀ * K)⁻¹ * Kᵀ := by
  simp [genTikhonovRegMatrix]

/-- Applying `Matrix.genTikhonovRegMatrix K Ω α` to `g` recovers the general-form Tikhonov
normal-equation solution `Matrix.genTikhonovSol Ω K 0 g α`. -/
theorem genTikhonovRegMatrix_mulVec_eq_genTikhonovSol [DecidableEq n] (K : Matrix m n ℝ)
    (Ω : Matrix p n ℝ) (α : ℝ) (g : m → ℝ) :
    genTikhonovRegMatrix K Ω α *ᵥ g = genTikhonovSol Ω K 0 g α := by
  rw [genTikhonovRegMatrix_def, genTikhonovSol_def, genTikhonovNormal_def, genTikhonovRHS_def,
    Matrix.mulVec_zero, smul_zero, zero_add, add_comm, Matrix.mulVec_mulVec]

/-- Under `HasJointTrivialKernel K Ω` and `0 < α`, the normal matrix `Kᵀ * K + α • (Ωᵀ * Ω)` is
symmetric positive definite. -/
theorem posDef_transpose_mul_self_add_smul {K : Matrix m n ℝ} {Ω : Matrix p n ℝ} {α : ℝ}
    (hker : HasJointTrivialKernel K Ω) (hα : 0 < α) :
    (Kᵀ * K + α • (Ωᵀ * Ω)).PosDef := by
  rw [add_comm, ← genTikhonovNormal_def]
  exact genTikhonovNormal_posDef ((hasJointTrivialKernel_comm K Ω).mp hker) hα

/-- Under `HasJointTrivialKernel K Ω` and `0 < α`, the normal matrix `Kᵀ * K + α • (Ωᵀ * Ω)` is
invertible (`IsUnit`). -/
theorem isUnit_transpose_mul_self_add_smul [DecidableEq n] {K : Matrix m n ℝ} {Ω : Matrix p n ℝ}
    {α : ℝ} (hker : HasJointTrivialKernel K Ω) (hα : 0 < α) :
    IsUnit (Kᵀ * K + α • (Ωᵀ * Ω)) :=
  (posDef_transpose_mul_self_add_smul hker hα).isUnit

/-- **Unique variational characterization of `genTikhonovRegMatrix`.** Under
`HasJointTrivialKernel K Ω` and `0 < α`, a vector `f : n → ℝ` minimizes
`x ↦ vecL2NormSq (K *ᵥ x - g) + α * vecL2NormSq (Ω *ᵥ x)` on `Set.univ` if and only if
`f = genTikhonovRegMatrix K Ω α *ᵥ g`. -/
theorem isMinOn_tikhonovPenalty_iff_eq_genTikhonovRegMatrix_mulVec [DecidableEq n]
    {K : Matrix m n ℝ} {Ω : Matrix p n ℝ} {α : ℝ} (hker : HasJointTrivialKernel K Ω) (hα : 0 < α)
    (g : m → ℝ) (f : n → ℝ) :
    IsMinOn (fun x : n → ℝ ↦ vecL2NormSq (K *ᵥ x - g) + α * vecL2NormSq (Ω *ᵥ x)) Set.univ f ↔
      f = genTikhonovRegMatrix K Ω α *ᵥ g := by
  have hobj : ∀ x : n → ℝ,
      vecL2NormSq (K *ᵥ x - g) + α * vecL2NormSq (Ω *ᵥ x) = 2 * genTikhonovObj Ω K 0 g α x := by
    intro x
    rw [genTikhonovObj_def, sub_zero]
    ring
  have hmin_iff :
      IsMinOn (fun x : n → ℝ ↦ vecL2NormSq (K *ᵥ x - g) + α * vecL2NormSq (Ω *ᵥ x)) Set.univ f ↔
        IsMinOn (genTikhonovObj Ω K 0 g α) Set.univ f := by
    simp only [isMinOn_univ_iff, hobj]
    exact ⟨fun h x ↦ by linarith [h x], fun h x ↦ by linarith [h x]⟩
  rw [hmin_iff,
    isMinOn_genTikhonovObj_iff_eq_sol ((hasJointTrivialKernel_comm K Ω).mp hker) hα 0 g f,
    genTikhonovRegMatrix_mulVec_eq_genTikhonovSol]

/-- **Existence and uniqueness of the global general-form Tikhonov minimizer.** Under
`HasJointTrivialKernel K Ω` and `0 < α`, the penalized objective
`x ↦ vecL2NormSq (K *ᵥ x - g) + α * vecL2NormSq (Ω *ᵥ x)` admits a unique global minimizer. -/
theorem existsUnique_isMinOn_tikhonovPenalty {K : Matrix m n ℝ} {Ω : Matrix p n ℝ} {α : ℝ}
    (hker : HasJointTrivialKernel K Ω) (hα : 0 < α) (g : m → ℝ) :
    ∃! f : n → ℝ,
      IsMinOn (fun x : n → ℝ ↦ vecL2NormSq (K *ᵥ x - g) + α * vecL2NormSq (Ω *ᵥ x)) Set.univ f := by
  classical
  exact ⟨genTikhonovRegMatrix K Ω α *ᵥ g,
    (isMinOn_tikhonovPenalty_iff_eq_genTikhonovRegMatrix_mulVec hker hα g _).mpr rfl,
    fun _ hf ↦ (isMinOn_tikhonovPenalty_iff_eq_genTikhonovRegMatrix_mulVec hker hα g _).mp hf⟩

end GenTikhonovRegMatrix

section StandardTikhonovBridge

variable {m n : Type*} [Fintype n] [DecidableEq n]

/-- Pairing any forward matrix `K` with the identity regularizer `1 : Matrix n n ℝ` satisfies
`Matrix.HasJointTrivialKernel`. -/
theorem hasJointTrivialKernel_one_right (K : Matrix m n ℝ) :
    HasJointTrivialKernel K (1 : Matrix n n ℝ) := by
  rw [hasJointTrivialKernel_iff]
  intro x _ hx
  simpa only [Matrix.one_mulVec] using hx

/-- Specializing `Matrix.genTikhonovRegMatrix` to `Ω = 1` recovers `Matrix.tikhonovMatrix`. -/
theorem genTikhonovRegMatrix_one_right_eq_tikhonovMatrix [Fintype m] (K : Matrix m n ℝ) (α : ℝ) :
    genTikhonovRegMatrix K (1 : Matrix n n ℝ) α = K.tikhonovMatrix α := by
  rw [genTikhonovRegMatrix_def, tikhonovMatrix_def]
  simp only [Matrix.transpose_one, Matrix.mul_one, conjTranspose_eq_transpose_of_trivial,
    RCLike.ofReal_real_eq_id, id_eq]

end StandardTikhonovBridge

section GenTikhonovPositivityAndKernel

variable {m p n : Type*} [Fintype m] [Fintype p] [Fintype n] [DecidableEq n]

private lemma normal_mulVec_genTikhonovRegMatrix_mulVec {K : Matrix m n ℝ} {Ω : Matrix p n ℝ}
    {α : ℝ} (hker : HasJointTrivialKernel K Ω) (hα : 0 < α) (y : m → ℝ) :
    (Kᵀ * K + α • (Ωᵀ * Ω)) *ᵥ (genTikhonovRegMatrix K Ω α *ᵥ y) = Kᵀ *ᵥ y := by
  have hdet : IsUnit (Kᵀ * K + α • (Ωᵀ * Ω)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self_add_smul hker hα)
  rw [genTikhonovRegMatrix_def, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- The influence matrix `influenceMatrix K (genTikhonovRegMatrix K Ω α)` is symmetric for all
`K`, `Ω`, and `α`. -/
theorem isSymm_influenceMatrix_genTikhonovRegMatrix (K : Matrix m n ℝ) (Ω : Matrix p n ℝ)
    (α : ℝ) :
    (influenceMatrix K (genTikhonovRegMatrix K Ω α)).IsSymm := by
  have hM : (Kᵀ * K + α • (Ωᵀ * Ω))ᵀ = Kᵀ * K + α • (Ωᵀ * Ω) := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [Matrix.IsSymm, influenceMatrix_def, genTikhonovRegMatrix_def, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hM,
    Matrix.mul_assoc]

/-- The residual matrix `residualMatrix K (genTikhonovRegMatrix K Ω α)` is symmetric for all
`K`, `Ω`, and `α`. -/
theorem isSymm_residualMatrix_genTikhonovRegMatrix [DecidableEq m] (K : Matrix m n ℝ)
    (Ω : Matrix p n ℝ) (α : ℝ) :
    (residualMatrix K (genTikhonovRegMatrix K Ω α)).IsSymm := by
  rw [Matrix.IsSymm, residualMatrix_eq_one_sub_influenceMatrix, Matrix.transpose_sub,
    Matrix.transpose_one, (isSymm_influenceMatrix_genTikhonovRegMatrix K Ω α).eq]

/-- **Influence quadratic form identity.** Under `HasJointTrivialKernel K Ω` and `0 < α`, for
every `y : m → ℝ` with `x = genTikhonovRegMatrix K Ω α *ᵥ y`,
`dotProduct y (influenceMatrix K (genTikhonovRegMatrix K Ω α) *ᵥ y) =
  vecL2NormSq (K *ᵥ x) + α * vecL2NormSq (Ω *ᵥ x)`. -/
theorem dotProduct_influenceMatrix_genTikhonovRegMatrix_mulVec {K : Matrix m n ℝ}
    {Ω : Matrix p n ℝ} {α : ℝ} (hker : HasJointTrivialKernel K Ω) (hα : 0 < α) (y : m → ℝ) :
    dotProduct y (influenceMatrix K (genTikhonovRegMatrix K Ω α) *ᵥ y) =
      vecL2NormSq (K *ᵥ (genTikhonovRegMatrix K Ω α *ᵥ y)) +
        α * vecL2NormSq (Ω *ᵥ (genTikhonovRegMatrix K Ω α *ᵥ y)) := by
  set x := genTikhonovRegMatrix K Ω α *ᵥ y
  have hnorm : (Kᵀ * K + α • (Ωᵀ * Ω)) *ᵥ x = Kᵀ *ᵥ y :=
    normal_mulVec_genTikhonovRegMatrix_mulVec hker hα y
  calc dotProduct y (influenceMatrix K (genTikhonovRegMatrix K Ω α) *ᵥ y)
      = dotProduct y (K *ᵥ x) := by rw [influenceMatrix_mulVec]
    _ = dotProduct (Kᵀ *ᵥ y) x := by
          rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    _ = dotProduct x ((Kᵀ * K + α • (Ωᵀ * Ω)) *ᵥ x) := by rw [← hnorm, dotProduct_comm]
    _ = vecL2NormSq (K *ᵥ x) + α * vecL2NormSq (Ω *ᵥ x) := by
          rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
            dotProduct_transpose_mul_self_mulVec, dotProduct_transpose_mul_self_mulVec]

/-- **Residual quadratic form identity.** Under `HasJointTrivialKernel K Ω` and `0 < α`, for every
`y : m → ℝ`, `dotProduct y (residualMatrix K (genTikhonovRegMatrix K Ω α) *ᵥ y)` equals the minimum
Tikhonov objective value
`vecL2NormSq (K *ᵥ (genTikhonovRegMatrix K Ω α *ᵥ y) - y) +
  α * vecL2NormSq (Ω *ᵥ (genTikhonovRegMatrix K Ω α *ᵥ y))`. -/
theorem dotProduct_residualMatrix_genTikhonovRegMatrix_mulVec [DecidableEq m] {K : Matrix m n ℝ}
    {Ω : Matrix p n ℝ} {α : ℝ} (hker : HasJointTrivialKernel K Ω) (hα : 0 < α) (y : m → ℝ) :
    dotProduct y (residualMatrix K (genTikhonovRegMatrix K Ω α) *ᵥ y) =
      vecL2NormSq (K *ᵥ (genTikhonovRegMatrix K Ω α *ᵥ y) - y) +
        α * vecL2NormSq (Ω *ᵥ (genTikhonovRegMatrix K Ω α *ᵥ y)) := by
  set x := genTikhonovRegMatrix K Ω α *ᵥ y
  have hinf := dotProduct_influenceMatrix_genTikhonovRegMatrix_mulVec hker hα y
  rw [influenceMatrix_mulVec] at hinf
  have hexp : vecL2NormSq (K *ᵥ x - y) =
      vecL2NormSq (K *ᵥ x) - 2 * dotProduct y (K *ᵥ x) + vecL2NormSq y := by
    rw [sub_eq_add_neg, vecL2NormSq_add, dotProduct_neg, vecL2NormSq_neg, dotProduct_comm]
    ring
  rw [residualMatrix_mulVec, dotProduct_sub, ← vecL2NormSq_eq_dotProduct y, hexp, hinf]
  ring

/-- Under `HasJointTrivialKernel K Ω` and `0 < α`, the influence matrix
`influenceMatrix K (genTikhonovRegMatrix K Ω α)` is symmetric positive semidefinite. -/
theorem posSemidef_influenceMatrix_genTikhonovRegMatrix {K : Matrix m n ℝ} {Ω : Matrix p n ℝ}
    {α : ℝ} (hker : HasJointTrivialKernel K Ω) (hα : 0 < α) :
    (influenceMatrix K (genTikhonovRegMatrix K Ω α)).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun y ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_influenceMatrix_genTikhonovRegMatrix K Ω α
  · rw [star_trivial, dotProduct_influenceMatrix_genTikhonovRegMatrix_mulVec hker hα y]
    exact add_nonneg (vecL2NormSq_nonneg _) (mul_nonneg hα.le (vecL2NormSq_nonneg _))

/-- Under `HasJointTrivialKernel K Ω` and `0 < α`, the residual matrix
`residualMatrix K (genTikhonovRegMatrix K Ω α)` is symmetric positive semidefinite. -/
theorem posSemidef_residualMatrix_genTikhonovRegMatrix [DecidableEq m] {K : Matrix m n ℝ}
    {Ω : Matrix p n ℝ} {α : ℝ} (hker : HasJointTrivialKernel K Ω) (hα : 0 < α) :
    (residualMatrix K (genTikhonovRegMatrix K Ω α)).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun y ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_residualMatrix_genTikhonovRegMatrix K Ω α
  · rw [star_trivial, dotProduct_residualMatrix_genTikhonovRegMatrix_mulVec hker hα y]
    exact add_nonneg (vecL2NormSq_nonneg _) (mul_nonneg hα.le (vecL2NormSq_nonneg _))

/-- Under `HasJointTrivialKernel K Ω` and `0 < α`, the effective residual degrees of freedom is
nonnegative: `0 ≤ residualDoF K (genTikhonovRegMatrix K Ω α)`. -/
theorem residualDoF_genTikhonovRegMatrix_nonneg [DecidableEq m] {K : Matrix m n ℝ}
    {Ω : Matrix p n ℝ} {α : ℝ} (hker : HasJointTrivialKernel K Ω) (hα : 0 < α) :
    0 ≤ residualDoF K (genTikhonovRegMatrix K Ω α) :=
  (posSemidef_residualMatrix_genTikhonovRegMatrix hker hα).trace_nonneg

/-- Under `HasJointTrivialKernel K Ω` and `0 < α`, the effective residual degrees of freedom is at
most `Fintype.card m`. -/
theorem residualDoF_genTikhonovRegMatrix_le_card [DecidableEq m] {K : Matrix m n ℝ}
    {Ω : Matrix p n ℝ} {α : ℝ} (hker : HasJointTrivialKernel K Ω) (hα : 0 < α) :
    residualDoF K (genTikhonovRegMatrix K Ω α) ≤ Fintype.card m := by
  have htr : 0 ≤ (influenceMatrix K (genTikhonovRegMatrix K Ω α)).trace :=
    (posSemidef_influenceMatrix_genTikhonovRegMatrix hker hα).trace_nonneg
  rw [residualDoF_eq_card_sub_trace, ← influenceMatrix_def]
  linarith

/-- **Exact kernel characterization of the general-form Tikhonov residual operator.** Under
`HasJointTrivialKernel K Ω` and `0 < α`, `residualMatrix K (genTikhonovRegMatrix K Ω α) *ᵥ y = 0`
holds if and only if `y` is the `K`-image of a vector in `ker Ω`. -/
theorem residualMatrix_genTikhonovRegMatrix_mulVec_eq_zero_iff [DecidableEq m] {K : Matrix m n ℝ}
    {Ω : Matrix p n ℝ} {α : ℝ} (hker : HasJointTrivialKernel K Ω) (hα : 0 < α) (y : m → ℝ) :
    residualMatrix K (genTikhonovRegMatrix K Ω α) *ᵥ y = 0 ↔
      ∃ x : n → ℝ, Ω *ᵥ x = 0 ∧ K *ᵥ x = y := by
  refine ⟨fun hy ↦ ?_, ?_⟩
  · set x := genTikhonovRegMatrix K Ω α *ᵥ y
    have hKx : K *ᵥ x = y := (sub_eq_zero.mp ((residualMatrix_mulVec K _ y).symm.trans hy)).symm
    have hquad := dotProduct_residualMatrix_genTikhonovRegMatrix_mulVec hker hα y
    rw [hy, dotProduct_zero, hKx, sub_self, vecL2NormSq_zero, zero_add] at hquad
    have hΩ0 : vecL2NormSq (Ω *ᵥ x) = 0 :=
      (mul_eq_zero.mp hquad.symm).resolve_left hα.ne'
    exact ⟨x, vecL2NormSq_eq_zero_iff.mp hΩ0, hKx⟩
  · rintro ⟨x, hΩx, hKx⟩
    have hnorm_x : (Kᵀ * K + α • (Ωᵀ * Ω)) *ᵥ x = Kᵀ *ᵥ y := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hKx, hΩx, Matrix.mulVec_zero, smul_zero, add_zero]
    have hdet : IsUnit (Kᵀ * K + α • (Ωᵀ * Ω)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self_add_smul hker hα)
    have hxy : genTikhonovRegMatrix K Ω α *ᵥ y = x := by
      calc genTikhonovRegMatrix K Ω α *ᵥ y
          = (Kᵀ * K + α • (Ωᵀ * Ω))⁻¹ *ᵥ (Kᵀ *ᵥ y) := by
              rw [genTikhonovRegMatrix_def, Matrix.mulVec_mulVec]
        _ = ((Kᵀ * K + α • (Ωᵀ * Ω))⁻¹ * (Kᵀ * K + α • (Ωᵀ * Ω))) *ᵥ x := by
              rw [← hnorm_x, Matrix.mulVec_mulVec]
        _ = x := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    rw [residualMatrix_mulVec, hxy, hKx, sub_self]

private lemma posSemidef_trace_eq_zero_iff_forall_mulVec_eq_zero
    {R : Matrix m m ℝ} (hR : R.PosSemidef) :
    R.trace = 0 ↔ ∀ y : m → ℝ, R *ᵥ y = 0 := by
  classical
  have hcol : ∀ j i : m, (R *ᵥ Pi.single j 1) i = R i j := fun j i ↦ by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j
      (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk]) (fun h ↦ absurd (Finset.mem_univ _) h),
      Pi.single_eq_same, mul_one]
  refine ⟨fun htr y ↦ ?_, fun hall ↦ ?_⟩
  · have hdiag : ∀ i : m, R i i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hR.diag_nonneg).mp htr i (Finset.mem_univ i)
    have hbasis : ∀ j : m, R *ᵥ Pi.single j 1 = 0 := fun j ↦ by
      refine (hR.dotProduct_mulVec_zero_iff (x := Pi.single j 1)).mp ?_
      rw [star_trivial, dotProduct, Finset.sum_eq_single j
        (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk]) (fun h ↦ absurd (Finset.mem_univ _) h),
        Pi.single_eq_same, one_mul, hcol j j, hdiag j]
    have hR0 : R = 0 := by
      ext i j
      rw [Matrix.zero_apply, ← hcol j i, hbasis j, Pi.zero_apply]
    rw [hR0, Matrix.zero_mulVec]
  · rw [Matrix.trace]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Matrix.diag_apply, ← hcol i i, hall (Pi.single i 1), Pi.zero_apply]

/-- **Strict effective-DoF positivity characterization.** Under `HasJointTrivialKernel K Ω` and
`0 < α`, `0 < residualDoF K (genTikhonovRegMatrix K Ω α)` holds if and only if some `y : m → ℝ`
lies outside the `K`-image of `ker Ω`. -/
theorem residualDoF_genTikhonovRegMatrix_pos_iff [DecidableEq m] {K : Matrix m n ℝ}
    {Ω : Matrix p n ℝ} {α : ℝ} (hker : HasJointTrivialKernel K Ω) (hα : 0 < α) :
    0 < residualDoF K (genTikhonovRegMatrix K Ω α) ↔
      ∃ y : m → ℝ, ∀ x : n → ℝ, Ω *ᵥ x = 0 → K *ᵥ x ≠ y := by
  have hpsd := posSemidef_residualMatrix_genTikhonovRegMatrix hker hα
  rw [residualDoF_def, lt_iff_le_and_ne, and_iff_right hpsd.trace_nonneg, ne_comm, ne_eq,
    posSemidef_trace_eq_zero_iff_forall_mulVec_eq_zero hpsd]
  simp only [not_forall, ← ne_eq]
  refine exists_congr fun y ↦ ?_
  rw [ne_eq, residualMatrix_genTikhonovRegMatrix_mulVec_eq_zero_iff hker hα y]
  push Not
  rfl

/-- For standard Tikhonov regularization (`Ω = 1`), nonempty observation index type `m`, and
`0 < α`, the effective residual degrees of freedom is strictly positive. -/
theorem residualDoF_genTikhonovRegMatrix_one_pos [Nonempty m] [DecidableEq m] (K : Matrix m n ℝ)
    {α : ℝ} (hα : 0 < α) :
    0 < residualDoF K (genTikhonovRegMatrix K (1 : Matrix n n ℝ) α) := by
  rw [residualDoF_genTikhonovRegMatrix_pos_iff (hasJointTrivialKernel_one_right K) hα]
  obtain ⟨i₀⟩ := ‹Nonempty m›
  refine ⟨fun _ ↦ 1, fun x hx hKx ↦ ?_⟩
  have hx0 : x = 0 := by simpa only [Matrix.one_mulVec] using hx
  rw [hx0, Matrix.mulVec_zero] at hKx
  exact zero_ne_one (congrFun hKx i₀)

/-- If `HasJointTrivialKernel K Ω`, `0 < α`, and `Module.finrank ℝ (LinearMap.ker Ω.mulVecLin) <
Fintype.card m`, then `0 < residualDoF K (genTikhonovRegMatrix K Ω α)`. -/
theorem residualDoF_genTikhonovRegMatrix_pos_of_finrank_ker_lt [DecidableEq m] {K : Matrix m n ℝ}
    {Ω : Matrix p n ℝ} {α : ℝ} (hker : HasJointTrivialKernel K Ω) (hα : 0 < α)
    (hrank : Module.finrank ℝ (LinearMap.ker Ω.mulVecLin) < Fintype.card m) :
    0 < residualDoF K (genTikhonovRegMatrix K Ω α) := by
  rw [residualDoF_genTikhonovRegMatrix_pos_iff hker hα]
  by_contra hsurj
  push Not at hsurj
  let S := LinearMap.ker Ω.mulVecLin
  let φ : S →ₗ[ℝ] (m → ℝ) := K.mulVecLin.domRestrict S
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    obtain ⟨x, hΩx, hKx⟩ := hsurj y
    exact ⟨⟨x, LinearMap.mem_ker.mpr hΩx⟩, hKx⟩
  have hle : Fintype.card m ≤ Module.finrank ℝ S := by
    calc Fintype.card m
        = Module.finrank ℝ (m → ℝ) := (Module.finrank_pi ℝ).symm
      _ ≤ Module.finrank ℝ S := LinearMap.finrank_le_finrank_of_surjective hφ_surj
  exact not_lt_of_ge hle hrank

end GenTikhonovPositivityAndKernel

/-! ### 4. Compact SVD Spectral Formula and Dimension-`2` Witnesses -/

section CompactSVDSpectralFormula

/-- **Compact SVD spectral filter formula for `genTikhonovRegMatrix` (`Ω = 1`).** If
`S : CompactSVD m n r` is a compact SVD of `A : Matrix (Fin m) (Fin n) ℝ` and `0 < α`, then
`genTikhonovRegMatrix A 1 α = S.V * diagonal (fun k ↦ S.s k / ((S.s k) ^ 2 + α)) * S.Uᵀ`. -/
theorem CompactSVD.IsCompactSVD.genTikhonovRegMatrix_one_eq {m n r : ℕ} {S : CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (hS : S.IsCompactSVD A) {α : ℝ} (hα : 0 < α) :
    genTikhonovRegMatrix A (1 : Matrix (Fin n) (Fin n) ℝ) α =
      S.V * Matrix.diagonal (fun k ↦ S.s k / ((S.s k) ^ 2 + α)) * S.Uᵀ := by
  obtain ⟨hU, hV, _, hA⟩ := (CompactSVD.isCompactSVD_iff S A).mp hS
  let M : Matrix (Fin n) (Fin n) ℝ := Aᵀ * A + α • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hdetM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp <| by
    simpa only [M, Matrix.transpose_one, Matrix.mul_one] using
      isUnit_transpose_mul_self_add_smul (hasJointTrivialKernel_one_right A) hα
  have hgram : Aᵀ * A = S.V * Matrix.diagonal (fun k ↦ (S.s k) ^ 2) * S.Vᵀ := by
    rw [hA, CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose]
    calc S.V * (Matrix.diagonal S.s * S.Uᵀ) * (S.U * Matrix.diagonal S.s * S.Vᵀ)
        = S.V * Matrix.diagonal S.s * (S.Uᵀ * S.U) * Matrix.diagonal S.s * S.Vᵀ := by
            simp only [Matrix.mul_assoc]
      _ = S.V * (Matrix.diagonal S.s * Matrix.diagonal S.s) * S.Vᵀ := by
            rw [hU, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = S.V * Matrix.diagonal (fun k ↦ (S.s k) ^ 2) * S.Vᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 3
            funext k
            exact (sq (S.s k)).symm
  have hinter : M * S.V = S.V * Matrix.diagonal (fun k ↦ (S.s k) ^ 2 + α) := by
    calc M * S.V
        = S.V * Matrix.diagonal (fun k ↦ (S.s k) ^ 2) * (S.Vᵀ * S.V) + α • S.V := by
            dsimp only [M]
            rw [hgram, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
            simp only [Matrix.mul_assoc]
      _ = S.V * Matrix.diagonal (fun k ↦ (S.s k) ^ 2) + S.V * Matrix.diagonal (fun _ ↦ α) := by
            rw [hV, Matrix.mul_one]
            congr 1
            ext i k
            simp [Matrix.mul_diagonal, mul_comm]
      _ = S.V * Matrix.diagonal (fun k ↦ (S.s k) ^ 2 + α) := by
            rw [← Matrix.mul_add, ← Matrix.diagonal_add]
  have hne : ∀ k : Fin r, (S.s k) ^ 2 + α ≠ 0 := fun k ↦
    (add_pos_of_nonneg_of_pos (sq_nonneg _) hα).ne'
  have hinvV : M⁻¹ * S.V = S.V * Matrix.diagonal (fun k ↦ ((S.s k) ^ 2 + α)⁻¹) := by
    have hdiag_inv : Matrix.diagonal (fun k : Fin r ↦ (S.s k) ^ 2 + α) *
        Matrix.diagonal (fun k : Fin r ↦ ((S.s k) ^ 2 + α)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      exact congrArg Matrix.diagonal (funext fun k ↦ mul_inv_cancel₀ (hne k))
    calc M⁻¹ * S.V
        = M⁻¹ * S.V * (Matrix.diagonal (fun k ↦ (S.s k) ^ 2 + α) *
            Matrix.diagonal (fun k ↦ ((S.s k) ^ 2 + α)⁻¹)) := by
            rw [hdiag_inv, Matrix.mul_one]
      _ = M⁻¹ * (S.V * Matrix.diagonal (fun k ↦ (S.s k) ^ 2 + α)) *
            Matrix.diagonal (fun k ↦ ((S.s k) ^ 2 + α)⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = (M⁻¹ * M) * S.V * Matrix.diagonal (fun k ↦ ((S.s k) ^ 2 + α)⁻¹) := by
            rw [← hinter]
            simp only [Matrix.mul_assoc]
      _ = S.V * Matrix.diagonal (fun k ↦ ((S.s k) ^ 2 + α)⁻¹) := by
            rw [Matrix.nonsing_inv_mul _ hdetM, Matrix.one_mul]
  have hAT : Aᵀ = S.V * Matrix.diagonal S.s * S.Uᵀ := by
    rw [hA, CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  calc genTikhonovRegMatrix A (1 : Matrix (Fin n) (Fin n) ℝ) α
      = M⁻¹ * Aᵀ := by
          simp only [genTikhonovRegMatrix_def, Matrix.transpose_one, Matrix.mul_one, M]
    _ = (M⁻¹ * S.V) * Matrix.diagonal S.s * S.Uᵀ := by
          rw [hAT]
          simp only [Matrix.mul_assoc]
    _ = S.V * (Matrix.diagonal (fun k ↦ ((S.s k) ^ 2 + α)⁻¹) * Matrix.diagonal S.s) * S.Uᵀ := by
          rw [hinvV]
          simp only [Matrix.mul_assoc]
    _ = S.V * Matrix.diagonal (fun k ↦ S.s k / ((S.s k) ^ 2 + α)) * S.Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 3
          funext k
          exact (div_eq_inv_mul (S.s k) ((S.s k) ^ 2 + α)).symm

/-- **Compact SVD spectral filter formula for `influenceMatrix` (`Ω = 1`).** If
`S : CompactSVD m n r` is a compact SVD of `A` and `0 < α`, then
`influenceMatrix A (genTikhonovRegMatrix A 1 α) =
  S.U * diagonal (fun k ↦ (S.s k) ^ 2 / ((S.s k) ^ 2 + α)) * S.Uᵀ`. -/
theorem CompactSVD.IsCompactSVD.influenceMatrix_genTikhonovRegMatrix_one_eq {m n r : ℕ}
    {S : CompactSVD m n r} {A : Matrix (Fin m) (Fin n) ℝ} (hS : S.IsCompactSVD A) {α : ℝ}
    (hα : 0 < α) :
    influenceMatrix A (genTikhonovRegMatrix A (1 : Matrix (Fin n) (Fin n) ℝ) α) =
      S.U * Matrix.diagonal (fun k ↦ (S.s k) ^ 2 / ((S.s k) ^ 2 + α)) * S.Uᵀ := by
  obtain ⟨_, hV, _, hA⟩ := (CompactSVD.isCompactSVD_iff S A).mp hS
  rw [influenceMatrix_def, hS.genTikhonovRegMatrix_one_eq hα, hA, CompactSVD.eval_def]
  calc S.U * Matrix.diagonal S.s * S.Vᵀ *
        (S.V * Matrix.diagonal (fun k ↦ S.s k / ((S.s k) ^ 2 + α)) * S.Uᵀ)
      = S.U * Matrix.diagonal S.s * (S.Vᵀ * S.V) *
          Matrix.diagonal (fun k ↦ S.s k / ((S.s k) ^ 2 + α)) * S.Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = S.U * (Matrix.diagonal S.s *
          Matrix.diagonal (fun k ↦ S.s k / ((S.s k) ^ 2 + α))) * S.Uᵀ := by
          rw [hV, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = S.U * Matrix.diagonal (fun k ↦ (S.s k) ^ 2 / ((S.s k) ^ 2 + α)) * S.Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 3
          funext k
          rw [mul_div_assoc', sq]

/-- **Compact SVD spectral formula for `residualDoF` (`Ω = 1`).** If `S : CompactSVD m n r` is a
compact SVD of `A : Matrix (Fin m) (Fin n) ℝ` and `0 < α`, then `residualDoF A
(genTikhonovRegMatrix A 1 α) = (m : ℝ) - ∑ k : Fin r, (S.s k) ^ 2 / ((S.s k) ^ 2 + α)`. -/
theorem CompactSVD.IsCompactSVD.residualDoF_genTikhonovRegMatrix_one {m n r : ℕ}
    {S : CompactSVD m n r} {A : Matrix (Fin m) (Fin n) ℝ} (hS : S.IsCompactSVD A) {α : ℝ}
    (hα : 0 < α) :
    residualDoF A (genTikhonovRegMatrix A (1 : Matrix (Fin n) (Fin n) ℝ) α) =
      (m : ℝ) - ∑ k : Fin r, (S.s k) ^ 2 / ((S.s k) ^ 2 + α) := by
  have hU : S.Uᵀ * S.U = 1 := ((CompactSVD.isCompactSVD_iff S A).mp hS).1
  have htr : (A * genTikhonovRegMatrix A (1 : Matrix (Fin n) (Fin n) ℝ) α).trace =
      ∑ k : Fin r, (S.s k) ^ 2 / ((S.s k) ^ 2 + α) := by
    rw [← influenceMatrix_def, hS.influenceMatrix_genTikhonovRegMatrix_one_eq hα,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.trace_diagonal]
  rw [residualDoF_eq_card_sub_trace, Fintype.card_fin, htr]

/-- Specialization of `CompactSVD.IsCompactSVD.residualDoF_genTikhonovRegMatrix_one` directly to
`S.eval` when `S.IsCompactSVD S.eval` and `0 < α`. -/
theorem residualDoF_eval_genTikhonovRegMatrix_one {m n r : ℕ} {S : CompactSVD m n r}
    (hS : S.IsCompactSVD S.eval) {α : ℝ} (hα : 0 < α) :
    residualDoF S.eval (genTikhonovRegMatrix S.eval (1 : Matrix (Fin n) (Fin n) ℝ) α) =
      (m : ℝ) - ∑ k : Fin r, (S.s k) ^ 2 / ((S.s k) ^ 2 + α) :=
  hS.residualDoF_genTikhonovRegMatrix_one hα

end CompactSVDSpectralFormula

section FinTwoWitnesses

/-- **Dimension-`2` positive GCV witness.** On `Fin 2`, taking `K = 1`, `Ω = 1`, `α = 1`, and
`g = ![1, 0]` yields `HasJointTrivialKernel K Ω`, `0 < residualDoF K (genTikhonovRegMatrix K Ω 1)`,
and `0 < gcvScore K (genTikhonovRegMatrix K Ω 1) g`. -/
theorem exists_gcvScore_pos_fin_two :
    ∃ (K Ω : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ),
      HasJointTrivialKernel K Ω ∧
        0 < residualDoF K (genTikhonovRegMatrix K Ω 1) ∧
        0 < gcvScore K (genTikhonovRegMatrix K Ω 1) g := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Ω : Matrix (Fin 2) (Fin 2) ℝ := 1
  let g : Fin 2 → ℝ := ![1, 0]
  have htwo_inv : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  have hreg : genTikhonovRegMatrix K Ω 1 = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [genTikhonovRegMatrix_def]
    simp only [K, Ω, Matrix.transpose_one, Matrix.mul_one, one_smul]
    rwa [← two_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ)]
  have hdof : residualDoF K (genTikhonovRegMatrix K Ω 1) = 1 := by
    rw [residualDoF_eq_card_sub_trace, hreg, Fintype.card_fin]
    simp only [K, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    norm_num
  have hgcv : gcvScore K (genTikhonovRegMatrix K Ω 1) g = 1 / 4 := by
    rw [gcvScore_def, hdof, hreg]
    simp only [K, Matrix.one_mulVec, Matrix.smul_mulVec, vecL2NormSq_def, Fin.sum_univ_two,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, g, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  exact ⟨K, Ω, g, hasJointTrivialKernel_one_right K, by linarith, by linarith⟩

/-- **Dimension-`2` sharpness witness (`Ω = 0`, `K = 1`).** On `Fin 2`, `K = 1` and `Ω = 0` satisfy
`HasJointTrivialKernel K Ω` (with `finrank (ker Ω) = 2 = Fintype.card (Fin 2)`), yet
`residualDoF K (genTikhonovRegMatrix K Ω α) = 0` for every `α : ℝ`, demonstrating sharpness of the
strict dimension inequality `finrank (ker Ω) < Fintype.card m`. -/
theorem residualDoF_genTikhonovRegMatrix_zero_omega_eq_zero_fin_two (α : ℝ) :
    HasJointTrivialKernel (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      residualDoF (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (genTikhonovRegMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (0 : Matrix (Fin 2) (Fin 2) ℝ) α) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [hasJointTrivialKernel_iff]
    intro x hx _
    simpa only [Matrix.one_mulVec] using hx
  · have hreg : genTikhonovRegMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (0 : Matrix (Fin 2) (Fin 2) ℝ) α = 1 := by
      rw [genTikhonovRegMatrix_def]
      simp only [Matrix.transpose_one, Matrix.mul_one, Matrix.transpose_zero, Matrix.mul_zero,
        smul_zero, add_zero, inv_one]
    rw [hreg, residualDoF_def, residualMatrix_def, Matrix.mul_one, sub_self, Matrix.trace_zero]

end FinTwoWitnesses

end Matrix
