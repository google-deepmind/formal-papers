module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces
public import TauCeti.Analysis.Matrix.Frobenius

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.Dual
import TauCeti.Analysis.Normed.Lp.PiLp.Lipschitz
import TauCeti.Analysis.Normed.Lp.PiLp.ModuleTopology
import TauCeti.Analysis.Normed.Lp.PiLp.Sign
import TauCeti.Analysis.Normed.Lp.PiLp.Submodule
import TauCeti.Analysis.Normed.Lp.PiLp.Topology

/-!
# Frobenius Projections, Preconditioner Residual Sandwiches, and Submatrix Norms

This module develops Euclidean and Frobenius geometry for standard matrix subspaces over `RCLike`
scalar fields (`ℝ` and `ℂ`), including:

1. **Frobenius orthogonal projection and Pythagorean best approximation**: columnwise Frobenius norm
   decomposition, Frobenius orthogonality of `Matrix.sparsityProj` and `Matrix.sparsityComplProj`,
   orthogonal-projection characterization of `Matrix.sparsityProj` onto
   `Matrix.sparsitySubmodule 𝕜 S`, Pythagorean distance formula, unique best approximation, and
   monotonicity/antitonicity in the sparsity pattern.
2. **Two-sided preconditioner residual sandwiches**: lower and upper inequalities relating
   `‖A * W - V‖` and `‖A * W * V⁻¹ - 1‖` in both the Frobenius norm (`Matrix.Norms.Frobenius`) and
   the Euclidean spectral operator norm (`Matrix.Norms.L2Operator`).
3. **Rectangular submatrix norm contractions, unitary-column invariance, and sharp cardinality
   Frobenius–spectral bounds**: Frobenius and spectral norm contraction under injective submatrix
   extraction, Euclidean isometry, orthogonal-projection Pythagorean identity, singular-value,
   `Matrix.minSingularValue`, and spectral norm invariance under left multiplication by
   `Matrix.IsUnitaryCols`, and the rectangular bound
   `‖M‖_F / √(max |k| |l|) ≤ ‖M‖_{2 → 2}`.

## Main declarations

- `Matrix.frobenius_inner_sparsityProj_sparsityComplProj`,
  `Matrix.frobenius_norm_sq_add_sparsityComplProj`,
  `Matrix.sparsityProj_eq_iff_mem_and_inner_sub_eq_zero`,
  `Matrix.frobenius_norm_sq_sub_eq_add_of_mem_sparsitySubmodule`,
  `Matrix.frobenius_norm_sparsityComplProj_le_of_mem_sparsitySubmodule`,
  `Matrix.frobenius_norm_sub_eq_sparsityComplProj_iff`, `Matrix.frobenius_norm_sparsityProj_le`,
  `Matrix.frobenius_norm_sparsityComplProj_le`, `Matrix.frobenius_norm_sparsityComplProj_anti`,
  `Matrix.frobenius_norm_sparsityProj_mono`.
- `Matrix.frobenius_norm_mul_sub_le_mul_frobenius_norm`,
  `Matrix.frobenius_norm_mul_inv_sub_one_le_mul_frobenius_norm`,
  `Matrix.div_frobenius_norm_inv_le_frobenius_norm_mul_sub`,
  `Matrix.l2_opNorm_mul_sub_le_mul_l2_opNorm`,
  `Matrix.l2_opNorm_mul_inv_sub_one_le_mul_l2_opNorm`,
  `Matrix.div_l2_opNorm_inv_le_l2_opNorm_mul_sub`.
- `Matrix.frobenius_norm_submatrix_le`,
  `Matrix.IsUnitaryCols.norm_toEuclideanLin`,
  `Matrix.IsUnitaryCols.norm_sq_eq_add_norm_sq_sub_proj`,
  `Matrix.IsUnitaryCols.singularValues_mul`, `Matrix.IsUnitaryCols.minSingularValue_mul`,
  `Matrix.IsUnitaryCols.l2_opNorm_mul`,
  `Matrix.div_sqrt_max_card_frobenius_norm_le_opNorm_toEuclideanLin`.
-/

@[expose] public section

namespace Matrix

/-! ### 1. Frobenius orthogonal projection and Pythagorean best approximation -/

section FrobeniusSparsityProj

open scoped Matrix.Norms.Frobenius InnerProductSpace

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- `sparsityProj S A` and `sparsityComplProj S B` are orthogonal in the Frobenius inner product. -/
theorem frobenius_inner_sparsityProj_sparsityComplProj (S : Set (m × n)) [DecidablePred (· ∈ S)]
    (A B : Matrix m n 𝕜) :
    ⟪sparsityProj S A, sparsityComplProj S B⟫_𝕜 = 0 := by
  rw [frobenius_inner_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases h : (i, j) ∈ S <;> simp [h]

/-- Pythagorean decomposition of the squared Frobenius norm along a sparsity pattern `S`:
`‖A‖_F^2 = ‖P_S A‖_F^2 + ‖(I - P_S) A‖_F^2`. -/
theorem frobenius_norm_sq_add_sparsityComplProj (S : Set (m × n)) [DecidablePred (· ∈ S)]
    (A : Matrix m n 𝕜) :
    ‖A‖ ^ 2 = ‖sparsityProj S A‖ ^ 2 + ‖sparsityComplProj S A‖ ^ 2 := by
  have hsum : sparsityProj S A + sparsityComplProj S A = A :=
    sparsityProj_add_sparsityComplProj S A
  have horth : ⟪sparsityProj S A, sparsityComplProj S A⟫_𝕜 = 0 :=
    frobenius_inner_sparsityProj_sparsityComplProj S A A
  calc
    ‖A‖ ^ 2 = ‖sparsityProj S A + sparsityComplProj S A‖ ^ 2 := by rw [hsum]
    _ = ‖sparsityProj S A‖ ^ 2 + ‖sparsityComplProj S A‖ ^ 2 := by
      rw [norm_add_sq (𝕜 := 𝕜), horth, map_zero, mul_zero, add_zero]

/-- **Orthogonal-projection characterization of `sparsityProj`**: `sparsityProj S A` is the unique
element `V ∈ sparsitySubmodule 𝕜 S` such that `A - V` is Frobenius-orthogonal to every
`W ∈ sparsitySubmodule 𝕜 S`. -/
theorem sparsityProj_eq_iff_mem_and_inner_sub_eq_zero (S : Set (m × n)) [DecidablePred (· ∈ S)]
    (A V : Matrix m n 𝕜) :
    V = sparsityProj S A ↔
      V ∈ sparsitySubmodule 𝕜 S ∧ ∀ W ∈ sparsitySubmodule 𝕜 S, ⟪W, A - V⟫_𝕜 = 0 := by
  constructor
  · rintro rfl
    refine ⟨sparsityProj_mem_sparsitySubmodule S A, fun W hW ↦ ?_⟩
    rw [sub_sparsityProj_eq_sparsityComplProj,
      ← (sparsityProj_eq_self_iff (R := 𝕜) (S := S)).mpr hW]
    exact frobenius_inner_sparsityProj_sparsityComplProj S W A
  · rintro ⟨hV, horth⟩
    have hdiff_mem : sparsityProj S A - V ∈ sparsitySubmodule 𝕜 S :=
      Submodule.sub_mem _ (sparsityProj_mem_sparsitySubmodule S A) hV
    have h1 : ⟪sparsityProj S A - V, A - V⟫_𝕜 = 0 := horth _ hdiff_mem
    have h2 : ⟪sparsityProj S A - V, A - sparsityProj S A⟫_𝕜 = 0 := by
      rw [sub_sparsityProj_eq_sparsityComplProj,
        ← (sparsityProj_eq_self_iff (R := 𝕜) (S := S)).mpr hdiff_mem]
      exact frobenius_inner_sparsityProj_sparsityComplProj S _ A
    have hself : ⟪sparsityProj S A - V, sparsityProj S A - V⟫_𝕜 = 0 := by
      have hsub : sparsityProj S A - V = (A - V) - (A - sparsityProj S A) := by abel
      calc
        ⟪sparsityProj S A - V, sparsityProj S A - V⟫_𝕜
          = ⟪sparsityProj S A - V, (A - V) - (A - sparsityProj S A)⟫_𝕜 := by rw [← hsub]
        _ = ⟪sparsityProj S A - V, A - V⟫_𝕜 - ⟪sparsityProj S A - V, A - sparsityProj S A⟫_𝕜 :=
          inner_sub_right _ _ _
        _ = 0 := by rw [h1, h2, sub_zero]
    exact (sub_eq_zero.mp (inner_self_eq_zero.mp hself)).symm

/-- **Pythagorean best-approximation identity in the Frobenius norm**: for every
`V ∈ sparsitySubmodule 𝕜 S`,
`‖A - V‖_F^2 = ‖(I - P_S) A‖_F^2 + ‖P_S A - V‖_F^2`. -/
theorem frobenius_norm_sq_sub_eq_add_of_mem_sparsitySubmodule (S : Set (m × n))
    [DecidablePred (· ∈ S)] (A : Matrix m n 𝕜) {V : Matrix m n 𝕜}
    (hV : V ∈ sparsitySubmodule 𝕜 S) :
    ‖A - V‖ ^ 2 = ‖sparsityComplProj S A‖ ^ 2 + ‖sparsityProj S A - V‖ ^ 2 := by
  have hsplit : A - V = sparsityComplProj S A + (sparsityProj S A - V) := by
    rw [← sub_sparsityProj_eq_sparsityComplProj]; abel
  have hmem : sparsityProj S A - V ∈ sparsitySubmodule 𝕜 S :=
    Submodule.sub_mem _ (sparsityProj_mem_sparsitySubmodule S A) hV
  have horth : ⟪sparsityComplProj S A, sparsityProj S A - V⟫_𝕜 = 0 := by
    rw [← inner_conj_symm, ← (sparsityProj_eq_self_iff (R := 𝕜) (S := S)).mpr hmem,
      frobenius_inner_sparsityProj_sparsityComplProj, map_zero]
  rw [hsplit, norm_add_sq (𝕜 := 𝕜), horth, map_zero, mul_zero, add_zero]

/-- **Frobenius optimality of `sparsityProj`**: for every `V ∈ sparsitySubmodule 𝕜 S`,
`‖(I - P_S) A‖_F ≤ ‖A - V‖_F`. -/
theorem frobenius_norm_sparsityComplProj_le_of_mem_sparsitySubmodule (S : Set (m × n))
    [DecidablePred (· ∈ S)] (A : Matrix m n 𝕜) {V : Matrix m n 𝕜}
    (hV : V ∈ sparsitySubmodule 𝕜 S) :
    ‖sparsityComplProj S A‖ ≤ ‖A - V‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_sub_eq_add_of_mem_sparsitySubmodule S A hV]
  linarith [sq_nonneg ‖sparsityProj S A - V‖]

/-- **Uniqueness of Frobenius best approximation**: for `V ∈ sparsitySubmodule 𝕜 S`,
`‖A - V‖_F = ‖(I - P_S) A‖_F` if and only if `V = P_S A`. -/
theorem frobenius_norm_sub_eq_sparsityComplProj_iff (S : Set (m × n)) [DecidablePred (· ∈ S)]
    (A : Matrix m n 𝕜) {V : Matrix m n 𝕜} (hV : V ∈ sparsitySubmodule 𝕜 S) :
    ‖A - V‖ = ‖sparsityComplProj S A‖ ↔ V = sparsityProj S A := by
  constructor
  · intro heq
    have hsq := frobenius_norm_sq_sub_eq_add_of_mem_sparsitySubmodule S A hV
    rw [heq] at hsq
    have hzero : ‖sparsityProj S A - V‖ = 0 := by nlinarith [norm_nonneg (sparsityProj S A - V)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm
  · rintro rfl
    rw [sub_sparsityProj_eq_sparsityComplProj]

/-- Coordinate projection `sparsityProj S` is a Frobenius contraction: `‖P_S A‖_F ≤ ‖A‖_F`. -/
theorem frobenius_norm_sparsityProj_le (S : Set (m × n)) [DecidablePred (· ∈ S)]
    (A : Matrix m n 𝕜) :
    ‖sparsityProj S A‖ ≤ ‖A‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_add_sparsityComplProj S A]
  linarith [sq_nonneg ‖sparsityComplProj S A‖]

/-- Complementary projection `sparsityComplProj S` is a Frobenius contraction:
`‖(I - P_S) A‖_F ≤ ‖A‖_F`. -/
theorem frobenius_norm_sparsityComplProj_le (S : Set (m × n)) [DecidablePred (· ∈ S)]
    (A : Matrix m n 𝕜) :
    ‖sparsityComplProj S A‖ ≤ ‖A‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_add_sparsityComplProj S A]
  linarith [sq_nonneg ‖sparsityProj S A‖]

/-- Enlarging the sparsity pattern `S₁ ⊆ S₂` monotonically decreases `‖(I - P_S) A‖_F`. -/
theorem frobenius_norm_sparsityComplProj_anti {S₁ S₂ : Set (m × n)} [DecidablePred (· ∈ S₁)]
    [DecidablePred (· ∈ S₂)] (hS : S₁ ⊆ S₂) (A : Matrix m n 𝕜) :
    ‖sparsityComplProj S₂ A‖ ≤ ‖sparsityComplProj S₁ A‖ := by
  have hmem : sparsityProj S₁ A ∈ sparsitySubmodule 𝕜 S₂ :=
    sparsitySubmodule_mono 𝕜 hS (sparsityProj_mem_sparsitySubmodule S₁ A)
  simpa only [sub_sparsityProj_eq_sparsityComplProj] using
    frobenius_norm_sparsityComplProj_le_of_mem_sparsitySubmodule S₂ A hmem

/-- Enlarging the sparsity pattern `S₁ ⊆ S₂` monotonically increases `‖P_S A‖_F`. -/
theorem frobenius_norm_sparsityProj_mono {S₁ S₂ : Set (m × n)} [DecidablePred (· ∈ S₁)]
    [DecidablePred (· ∈ S₂)] (hS : S₁ ⊆ S₂) (A : Matrix m n 𝕜) :
    ‖sparsityProj S₁ A‖ ≤ ‖sparsityProj S₂ A‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have h1 := frobenius_norm_sq_add_sparsityComplProj S₁ A
  have h2 := frobenius_norm_sq_add_sparsityComplProj S₂ A
  have hanti : ‖sparsityComplProj S₂ A‖ ^ 2 ≤ ‖sparsityComplProj S₁ A‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (frobenius_norm_sparsityComplProj_anti hS A) 2
  linarith

end FrobeniusSparsityProj

/-! ### 2. Two-sided preconditioner residual sandwiches (Frobenius and spectral norms) -/

section FrobeniusPreconditionerBounds

open scoped Matrix.Norms.Frobenius

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Upper Frobenius residual bridge**: for invertible `V`,
`‖A * W - V‖_F ≤ ‖A * W * V⁻¹ - 1‖_F * ‖V‖_F`. -/
theorem frobenius_norm_mul_sub_le_mul_frobenius_norm (A W : Matrix n n 𝕜) {V : Matrix n n 𝕜}
    (hV : IsUnit V) :
    ‖A * W - V‖ ≤ ‖A * W * V⁻¹ - 1‖ * ‖V‖ := by
  have hdet : IsUnit V.det := (isUnit_iff_isUnit_det V).mp hV
  have hEq : A * W - V = (A * W * V⁻¹ - 1) * V := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc (A * W), nonsing_inv_mul V hdet,
      Matrix.mul_one]
  rw [hEq]
  exact frobenius_norm_mul (A * W * V⁻¹ - 1) V

/-- **Lower Frobenius residual bridge (cleared form)**: for invertible `V`,
`‖A * W * V⁻¹ - 1‖_F ≤ ‖A * W - V‖_F * ‖V⁻¹‖_F`. -/
theorem frobenius_norm_mul_inv_sub_one_le_mul_frobenius_norm (A W : Matrix n n 𝕜)
    {V : Matrix n n 𝕜} (hV : IsUnit V) :
    ‖A * W * V⁻¹ - 1‖ ≤ ‖A * W - V‖ * ‖V⁻¹‖ := by
  have hdet : IsUnit V.det := (isUnit_iff_isUnit_det V).mp hV
  have hEq : A * W * V⁻¹ - 1 = (A * W - V) * V⁻¹ := by
    rw [Matrix.sub_mul, mul_nonsing_inv V hdet]
  rw [hEq]
  exact frobenius_norm_mul (A * W - V) V⁻¹

/-- **Lower Frobenius residual bridge (quotient form)**: for invertible `V`,
`‖A * W * V⁻¹ - 1‖_F / ‖V⁻¹‖_F ≤ ‖A * W - V‖_F`. -/
theorem div_frobenius_norm_inv_le_frobenius_norm_mul_sub (A W : Matrix n n 𝕜)
    {V : Matrix n n 𝕜} (hV : IsUnit V) :
    ‖A * W * V⁻¹ - 1‖ / ‖V⁻¹‖ ≤ ‖A * W - V‖ := by
  rcases eq_or_lt_of_le (norm_nonneg (V⁻¹)) with h0 | hpos
  · rw [← h0, div_zero]
    exact norm_nonneg _
  · exact (div_le_iff₀ hpos).mpr
      (frobenius_norm_mul_inv_sub_one_le_mul_frobenius_norm A W hV)

end FrobeniusPreconditionerBounds

section L2PreconditionerBounds

open scoped Matrix.Norms.L2Operator

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Upper spectral residual bridge**: for invertible `V`,
`‖A * W - V‖_{2 → 2} ≤ ‖A * W * V⁻¹ - 1‖_{2 → 2} * ‖V‖_{2 → 2}`. -/
theorem l2_opNorm_mul_sub_le_mul_l2_opNorm (A W : Matrix n n 𝕜) {V : Matrix n n 𝕜}
    (hV : IsUnit V) :
    ‖A * W - V‖ ≤ ‖A * W * V⁻¹ - 1‖ * ‖V‖ := by
  have hdet : IsUnit V.det := (isUnit_iff_isUnit_det V).mp hV
  have hEq : A * W - V = (A * W * V⁻¹ - 1) * V := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc (A * W), nonsing_inv_mul V hdet,
      Matrix.mul_one]
  rw [hEq]
  exact norm_mul_le (A * W * V⁻¹ - 1) V

/-- **Lower spectral residual bridge (cleared form)**: for invertible `V`,
`‖A * W * V⁻¹ - 1‖_{2 → 2} ≤ ‖A * W - V‖_{2 → 2} * ‖V⁻¹‖_{2 → 2}`. -/
theorem l2_opNorm_mul_inv_sub_one_le_mul_l2_opNorm (A W : Matrix n n 𝕜) {V : Matrix n n 𝕜}
    (hV : IsUnit V) :
    ‖A * W * V⁻¹ - 1‖ ≤ ‖A * W - V‖ * ‖V⁻¹‖ := by
  have hdet : IsUnit V.det := (isUnit_iff_isUnit_det V).mp hV
  have hEq : A * W * V⁻¹ - 1 = (A * W - V) * V⁻¹ := by
    rw [Matrix.sub_mul, mul_nonsing_inv V hdet]
  rw [hEq]
  exact norm_mul_le (A * W - V) V⁻¹

/-- **Lower spectral residual bridge (quotient form)**: for invertible `V`,
`‖A * W * V⁻¹ - 1‖_{2 → 2} / ‖V⁻¹‖_{2 → 2} ≤ ‖A * W - V‖_{2 → 2}`. -/
theorem div_l2_opNorm_inv_le_l2_opNorm_mul_sub (A W : Matrix n n 𝕜) {V : Matrix n n 𝕜}
    (hV : IsUnit V) :
    ‖A * W * V⁻¹ - 1‖ / ‖V⁻¹‖ ≤ ‖A * W - V‖ := by
  rcases eq_or_lt_of_le (norm_nonneg (V⁻¹)) with h0 | hpos
  · rw [← h0, div_zero]
    exact norm_nonneg _
  · exact (div_le_iff₀ hpos).mpr (l2_opNorm_mul_inv_sub_one_le_mul_l2_opNorm A W hV)

end L2PreconditionerBounds

/-! ### 3. Submatrix norm contractions, unitary-column invariance, and Frobenius–spectral bounds -/

section SubmatrixAndUnitaryCols

variable {m n m' n' k l 𝕜 : Type*} [RCLike 𝕜]

/-- **Frobenius submatrix contraction**: extracting a submatrix along injective index maps
`e₁ : m' → m` and `e₂ : n' → n` never increases the Frobenius norm. -/
theorem frobenius_norm_submatrix_le [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (A : Matrix m n 𝕜) {e₁ : m' → m} {e₂ : n' → n}
    (he₁ : Function.Injective e₁) (he₂ : Function.Injective e₂) :
    open scoped Matrix.Norms.Frobenius in
    ‖A.submatrix e₁ e₂‖ ≤ ‖A‖ := by
  classical
  open scoped Matrix.Norms.Frobenius in
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_sum_norm_sq, frobenius_norm_sq_eq_sum_norm_sq]
  have h1 : (∑ i' : m', ∑ j' : n', ‖(A.submatrix e₁ e₂) i' j'‖ ^ 2) =
      ∑ i ∈ Finset.univ.image e₁, ∑ j ∈ Finset.univ.image e₂, ‖A i j‖ ^ 2 := by
    rw [Finset.sum_image (fun a _ b _ h ↦ he₁ h)]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [Finset.sum_image (fun a _ b _ h ↦ he₂ h)]
    rfl
  rw [h1]
  have hrow :
      (∑ i ∈ Finset.univ.image e₁, ∑ j ∈ Finset.univ.image e₂, ‖A i j‖ ^ 2) ≤
        ∑ i ∈ Finset.univ.image e₁, ∑ j : n, ‖A i j‖ ^ 2 :=
    Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
  exact hrow.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- **Euclidean isometry of unitary-column matrices**: if `Q.IsUnitaryCols` (`Qᴴ * Q = 1`), then
`‖Q.toEuclideanLin x‖ = ‖x‖` for every `x : EuclideanSpace 𝕜 k`. -/
theorem IsUnitaryCols.norm_toEuclideanLin [Fintype n] [Fintype k] [DecidableEq k]
    {Q : Matrix n k 𝕜} (hQ : Q.IsUnitaryCols) (x : EuclideanSpace 𝕜 k) :
    ‖Q.toEuclideanLin x‖ = ‖x‖ := by
  classical
  open scoped InnerProductSpace in
  have hsq : ‖Q.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    have hinner : ⟪Q.toEuclideanLin x, Q.toEuclideanLin x⟫_𝕜 = ⟪x, x⟫_𝕜 := by
      rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint]
      change ⟪x, (toLpLin 2 2 Qᴴ ∘ₗ toLpLin 2 2 Q) x⟫_𝕜 = ⟪x, x⟫_𝕜
      rw [← toLpLin_mul_same, isUnitaryCols_iff.mp hQ, toLpLin_one, LinearMap.id_apply]
    have hre := congrArg RCLike.re hinner
    simpa only [inner_self_eq_norm_sq] using hre
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Pythagorean orthogonal-projection identity for unitary-column matrices**: if
`Q.IsUnitaryCols`, then
`‖v‖^2 = ‖Qᴴ v‖^2 + ‖v - Q (Qᴴ v)‖^2` for every `v : EuclideanSpace 𝕜 n`. -/
theorem IsUnitaryCols.norm_sq_eq_add_norm_sq_sub_proj [Fintype n] [Fintype k] [DecidableEq n]
    [DecidableEq k] {Q : Matrix n k 𝕜} (hQ : Q.IsUnitaryCols) (v : EuclideanSpace 𝕜 n) :
    ‖v‖ ^ 2 = ‖Qᴴ.toEuclideanLin v‖ ^ 2 + ‖v - Q.toEuclideanLin (Qᴴ.toEuclideanLin v)‖ ^ 2 := by
  open scoped InnerProductSpace in
  let p : EuclideanSpace 𝕜 n := Q.toEuclideanLin (Qᴴ.toEuclideanLin v)
  have hsplit : v = p + (v - p) := (add_sub_cancel p v).symm
  have hp_norm : ‖p‖ = ‖Qᴴ.toEuclideanLin v‖ := hQ.norm_toEuclideanLin (Qᴴ.toEuclideanLin v)
  have horth : ⟪p, v - p⟫_𝕜 = 0 := by
    have hQp : Qᴴ.toEuclideanLin (v - p) = 0 := by
      rw [map_sub]
      have hQHp : Qᴴ.toEuclideanLin p = Qᴴ.toEuclideanLin v := by
        change (toLpLin 2 2 Qᴴ ∘ₗ toLpLin 2 2 Q) (Qᴴ.toEuclideanLin v) = Qᴴ.toEuclideanLin v
        rw [← toLpLin_mul_same, isUnitaryCols_iff.mp hQ, toLpLin_one, LinearMap.id_apply]
      rw [hQHp, sub_self]
    change ⟪Q.toEuclideanLin (Qᴴ.toEuclideanLin v), v - p⟫_𝕜 = 0
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      hQp, inner_zero_right]
  calc
    ‖v‖ ^ 2 = ‖p + (v - p)‖ ^ 2 := by rw [← hsplit]
    _ = ‖p‖ ^ 2 + ‖v - p‖ ^ 2 := by rw [norm_add_sq (𝕜 := 𝕜), horth, map_zero, mul_zero, add_zero]
    _ = ‖Qᴴ.toEuclideanLin v‖ ^ 2 + ‖v - p‖ ^ 2 := by rw [hp_norm]

/-- **Singular-value invariance under unitary-column left multiplication**: if `Q.IsUnitaryCols`,
then `(Q * R).toEuclideanLin` and `R.toEuclideanLin` have identical singular values. -/
theorem IsUnitaryCols.singularValues_mul [Fintype m] [Fintype k] [Fintype l]
    [DecidableEq k] [DecidableEq l] {Q : Matrix m k 𝕜} (hQ : Q.IsUnitaryCols)
    (R : Matrix k l 𝕜) :
    (Q * R).toEuclideanLin.singularValues = R.toEuclideanLin.singularValues := by
  refine LinearMap.singularValues_eq_of_norm_apply_eq fun x ↦ ?_
  have hcomp : (Q * R).toEuclideanLin x = Q.toEuclideanLin (R.toEuclideanLin x) := by
    simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  rw [hcomp, hQ.norm_toEuclideanLin]

/-- **Minimum singular value invariance under unitary-column left multiplication**: if
`Q.IsUnitaryCols`, then `(Q * R).minSingularValue = R.minSingularValue`. -/
theorem IsUnitaryCols.minSingularValue_mul [Fintype m] [Fintype k] [Fintype l]
    [DecidableEq k] [DecidableEq l] {Q : Matrix m k 𝕜} (hQ : Q.IsUnitaryCols)
    (R : Matrix k l 𝕜) :
    (Q * R).minSingularValue = R.minSingularValue := by
  rw [minSingularValue_def, minSingularValue_def, hQ.singularValues_mul]

/-- **Spectral operator norm invariance under unitary-column left multiplication**: if
`Q.IsUnitaryCols`, then `‖Q * R‖_{2 → 2} = ‖R‖_{2 → 2}`. -/
theorem IsUnitaryCols.l2_opNorm_mul [Fintype m] [Fintype k] [Fintype l]
    [DecidableEq k] [DecidableEq l] {Q : Matrix m k 𝕜} (hQ : Q.IsUnitaryCols)
    (R : Matrix k l 𝕜) :
    open scoped Matrix.Norms.L2Operator in
    ‖Q * R‖ = ‖R‖ := by
  open scoped Matrix.Norms.L2Operator in
  rw [l2_opNorm_eq_singularValues_zero, l2_opNorm_eq_singularValues_zero, hQ.singularValues_mul]

/-- **Rectangular Frobenius-to-spectral cardinality lower bound (`Matrix.Norms.Frobenius` scope)**:
for every rectangular `M : Matrix k l 𝕜`,
`‖M‖_F / √(max |k| |l|) ≤ ‖M‖_{2 → 2}`. -/
theorem div_sqrt_max_card_frobenius_norm_le_opNorm_toEuclideanLin [Fintype k] [Fintype l]
    [DecidableEq l] (M : Matrix k l 𝕜) :
    open scoped Matrix.Norms.Frobenius in
    ‖M‖ / Real.sqrt (max (Fintype.card k) (Fintype.card l) : ℝ) ≤
      ‖(toEuclideanLin (𝕜 := 𝕜) (m := k) (n := l)).trans LinearMap.toContinuousLinearMap M‖ := by
  open scoped Matrix.Norms.Frobenius in
  have hmax_nn : (0 : ℝ) ≤ (max (Fintype.card k) (Fintype.card l) : ℝ) := by positivity
  rcases eq_or_lt_of_le hmax_nn with h0 | hpos
  · rw [← h0, Real.sqrt_zero, div_zero]
    exact norm_nonneg _
  · have hsqrt_pos : 0 < Real.sqrt (max (Fintype.card k) (Fintype.card l) : ℝ) :=
      Real.sqrt_pos.mpr hpos
    rw [div_le_iff₀ hsqrt_pos, mul_comm]
    have hrank_le : (M.rank : ℝ) ≤ (max (Fintype.card k) (Fintype.card l) : ℝ) := by
      exact_mod_cast (M.rank_le_card_width).trans (le_max_right (Fintype.card k) (Fintype.card l))
    exact (frobenius_norm_le_sqrt_rank_mul_opNorm_toEuclideanLin M).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hrank_le) (norm_nonneg _))

end SubmatrixAndUnitaryCols

end Matrix
