module

public import PaperLib.Analysis.Matrix.StiefelCanonicalGrad
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Riemannian Optimization on the Orthogonal Group

Riemannian geometry and first- and second-order optimization theory on `Matrix.orthogonalGroup n ℝ`
identified with the square Stiefel manifold `Matrix.stiefelMatrixSet n n` under the Frobenius inner
product inside `namespace Matrix`.

## Main declarations

* Square Stiefel–orthogonal equivalence and skew/symmetric pullback splitting:
  `Matrix.mem_stiefelMatrixSet_square_iff_mem_orthogonalGroup`,
  `Matrix.stiefelMatrixSet_square_eq_orthogonalGroup`,
  `Matrix.mul_transpose_self_of_mem_stiefelMatrixSet_square`,
  `Matrix.mem_stiefelTangentSubspace_iff_transpose_mul_skew`,
  `Matrix.mem_stiefelTangentSubspace_iff_exists_skew`,
  `Matrix.mem_stiefelNormalSubspace_iff_isSymm_transpose_mul`,
  `Matrix.orthogonalSkewPart`, `Matrix.orthogonalSymmPart`,
  `Matrix.transpose_orthogonalSkewPart`, `Matrix.isSymm_orthogonalSymmPart`,
  `Matrix.transpose_mul_eq_orthogonalSkewPart_add_orthogonalSymmPart`,
  `Matrix.eq_mul_orthogonalSkewPart_add_mul_orthogonalSymmPart`.
* Riemannian gradient on `Matrix.orthogonalGroup n ℝ`:
  `Matrix.orthogonalRiemannianGrad`, `Matrix.orthogonalRiemannianGrad_eq_stiefelTangentProj`,
  `Matrix.stiefelCanonicalGrad_eq_two_smul_orthogonalRiemannianGrad`,
  `Matrix.orthogonalRiemannianGrad_mem_stiefelTangentSubspace`,
  `Matrix.inner_orthogonalRiemannianGrad_left`, `Matrix.inner_self_orthogonalRiemannianGrad`,
  `Matrix.norm_orthogonalRiemannianGrad_le`.
* Exponential retraction on `Matrix.orthogonalGroup n ℝ`:
  `Matrix.orthogonalExpRetr`, `Matrix.exp_mem_orthogonalGroup_of_skew`,
  `Matrix.orthogonalExpRetr_mem_orthogonalGroup`, `Matrix.orthogonalExpRetr_mem_stiefelMatrixSet`,
  `Matrix.contDiff_uncurry_orthogonalExpRetr`, `Matrix.isStiefelRetraction_orthogonalExpRetr`,
  `Matrix.exists_hasStiefelRetractionBounds_orthogonalExpRetr`.
* Riemannian Hessian, Lipschitz transfer, and `C^2` neighborhood extension:
  `Matrix.FrobeniusEnd`, `Matrix.orthogonalRiemannianHessBilin`,
  `Matrix.orthogonalRiemannianHessBilin_symm`, `Matrix.abs_orthogonalRiemannianHessBilin_le`,
  `Matrix.norm_orthogonalRiemannianGrad_sub_le`,
  `Matrix.norm_orthogonalRiemannianGrad_sub_le_of_lipschitz`,
  `Matrix.norm_orthogonalRiemannianGrad_sub_le_add_two_mul_of_lipschitz`,
  `Matrix.exists_hasLipschitzGrad_extension_of_contDiffOn_orthogonalGroup`,
  `Matrix.exists_lipschitz_orthogonalRiemannianGrad_of_contDiffOn`.
* Global `O(1 / ε ^ 2)` convergence of fixed-step and Armijo Riemannian gradient descent:
  `Matrix.orthogonalExpRGDSteps`, `Matrix.IsOrthogonalSufficientDecreaseSeq`,
  `Matrix.IsOrthogonalSufficientDecreaseSeq.exists_lt_norm_orthogonalRiemannianGrad_le`,
  `Matrix.IsOrthogonalArmijoAccepted`, `Matrix.orthogonalArmijoStep`,
  `Matrix.orthogonalArmijoRGDSteps`,
  `Matrix.exists_step_bound_orthogonalExpRGDSteps_of_contDiffOn`,
  `Matrix.exists_armijo_convergence_orthogonalArmijoRGDSteps_of_contDiffOn`,
  `Matrix.orthogonalRiemannian_witness_fin2`, `Matrix.orthogonalRGD_witness_fin2`.

## References

* Elizabeth Newman, Katherine Keegan, *Optimal Matrix-Mimetic Tensor Algebras via Variable
  Projection*, arXiv:2406.06942 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix.Norms.Frobenius InnerProductSpace

namespace Matrix

private lemma real_frobenius_inner_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  simpa [conjTranspose_eq_transpose_of_trivial] using
    frobenius_inner_eq_trace_conjTranspose_mul A B

private lemma frobenius_norm_mul_left_of_mem_orthogonalGroup {n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq n] {M : Matrix n n ℝ} (hM : M ∈ Matrix.orthogonalGroup n ℝ)
    (A : Matrix n p ℝ) : ‖M * A‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    real_frobenius_inner_eq_trace, real_frobenius_inner_eq_trace, transpose_mul,
    Matrix.mul_assoc Aᵀ Mᵀ (M * A), ← Matrix.mul_assoc Mᵀ M A,
    (mem_orthogonalGroup_iff' n ℝ).mp hM, Matrix.one_mul]

private lemma transpose_mem_orthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M ∈ Matrix.orthogonalGroup n ℝ) :
    Mᵀ ∈ Matrix.orthogonalGroup n ℝ := by
  rw [mem_orthogonalGroup_iff', transpose_transpose]; exact (mem_orthogonalGroup_iff n ℝ).mp hM

private lemma frobenius_norm_mul_right_of_mem_orthogonalGroup {n p : Type*} [Fintype n]
    [Fintype p] [DecidableEq n] {M : Matrix n n ℝ} (hM : M ∈ Matrix.orthogonalGroup n ℝ)
    (A : Matrix p n ℝ) : ‖A * M‖ = ‖A‖ := by
  rw [← frobenius_norm_transpose (A * M), transpose_mul,
    frobenius_norm_mul_left_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hM),
    frobenius_norm_transpose]

/-! ### 1. Square orthogonal group and skew-symmetric tangent space -/

section PullbackParts

variable {m n : Type*} [Fintype m]

/-- Pullback skew-symmetric part `(1 / 2) • (Mᵀ * G - Gᵀ * M)` at base matrix `M`. -/
noncomputable def orthogonalSkewPart (M G : Matrix m n ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (Mᵀ * G - Gᵀ * M)

/-- Definitional expansion of `Matrix.orthogonalSkewPart`. -/
theorem orthogonalSkewPart_def (M G : Matrix m n ℝ) :
    orthogonalSkewPart M G = (1 / 2 : ℝ) • (Mᵀ * G - Gᵀ * M) := rfl

/-- `Matrix.orthogonalSkewPart M G` is skew-symmetric. -/
@[simp]
theorem transpose_orthogonalSkewPart (M G : Matrix m n ℝ) :
    (orthogonalSkewPart M G)ᵀ = -orthogonalSkewPart M G := by
  rw [orthogonalSkewPart_def, transpose_smul, transpose_sub, transpose_mul, transpose_mul,
    transpose_transpose, transpose_transpose, ← smul_neg, neg_sub]

/-- Pullback symmetric part `(1 / 2) • (Mᵀ * G + Gᵀ * M)` at base matrix `M`. -/
noncomputable def orthogonalSymmPart (M G : Matrix m n ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (Mᵀ * G + Gᵀ * M)

/-- Definitional expansion of `Matrix.orthogonalSymmPart`. -/
theorem orthogonalSymmPart_def (M G : Matrix m n ℝ) :
    orthogonalSymmPart M G = (1 / 2 : ℝ) • (Mᵀ * G + Gᵀ * M) := rfl

/-- `Matrix.orthogonalSymmPart M G` is symmetric. -/
@[simp]
theorem isSymm_orthogonalSymmPart (M G : Matrix m n ℝ) : (orthogonalSymmPart M G).IsSymm := by
  rw [IsSymm, orthogonalSymmPart_def, transpose_smul, transpose_add, transpose_mul, transpose_mul,
    transpose_transpose, transpose_transpose, add_comm]

/-- Pullback decomposition `Mᵀ * G = orthogonalSkewPart M G + orthogonalSymmPart M G`. -/
theorem transpose_mul_eq_orthogonalSkewPart_add_orthogonalSymmPart (M G : Matrix m n ℝ) :
    Mᵀ * G = orthogonalSkewPart M G + orthogonalSymmPart M G := by
  rw [orthogonalSkewPart_def, orthogonalSymmPart_def, ← smul_add]
  ext i j
  change (Mᵀ * G) i j =
    (1 / 2 : ℝ) * (((Mᵀ * G) i j - (Gᵀ * M) i j) + ((Mᵀ * G) i j + (Gᵀ * M) i j))
  ring

/-- `V ∈ stiefelTangentSubspace M` iff `Mᵀ * V` is skew-symmetric (`(Mᵀ * V)ᵀ = -(Mᵀ * V)`). -/
theorem mem_stiefelTangentSubspace_iff_transpose_mul_skew [Fintype n] {M V : Matrix m n ℝ} :
    V ∈ stiefelTangentSubspace M ↔ (Mᵀ * V)ᵀ = -(Mᵀ * V) := by
  rw [mem_stiefelTangentSubspace_iff, transpose_mul, transpose_transpose]
  exact ⟨eq_neg_of_add_eq_zero_left, add_eq_zero_iff_eq_neg.mpr⟩

end PullbackParts

section OrthogonalTangent

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A square real matrix belongs to `stiefelMatrixSet n n` iff it belongs to
`Matrix.orthogonalGroup n ℝ`. -/
theorem mem_stiefelMatrixSet_square_iff_mem_orthogonalGroup {M : Matrix n n ℝ} :
    M ∈ stiefelMatrixSet n n ↔ M ∈ Matrix.orthogonalGroup n ℝ :=
  (mem_stiefelMatrixSet_iff.trans isOrthonormalCols_iff).trans (mem_orthogonalGroup_iff' n ℝ).symm

variable (n) in
/-- `Matrix.stiefelMatrixSet n n` coincides with `Matrix.orthogonalGroup n ℝ`. -/
theorem stiefelMatrixSet_square_eq_orthogonalGroup :
    stiefelMatrixSet n n = (Matrix.orthogonalGroup n ℝ : Set (Matrix n n ℝ)) :=
  Set.ext fun _ ↦ mem_stiefelMatrixSet_square_iff_mem_orthogonalGroup

/-- Every `M ∈ Matrix.stiefelMatrixSet n n` satisfies `M * Mᵀ = 1`. -/
theorem mul_transpose_self_of_mem_stiefelMatrixSet_square {M : Matrix n n ℝ}
    (hM : M ∈ stiefelMatrixSet n n) : M * Mᵀ = 1 :=
  mul_eq_one_comm.mp (isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hM))

/-- For `M ∈ Matrix.orthogonalGroup n ℝ`, `V ∈ stiefelTangentSubspace M` iff `V = M * Ω` for some
skew-symmetric `Ω : Matrix n n ℝ`. -/
theorem mem_stiefelTangentSubspace_iff_exists_skew {M V : Matrix n n ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n ℝ) :
    V ∈ stiefelTangentSubspace M ↔ ∃ Ω : Matrix n n ℝ, Ωᵀ = -Ω ∧ V = M * Ω := by
  have hMMt := (mem_orthogonalGroup_iff n ℝ).mp hM
  have hMtM := (mem_orthogonalGroup_iff' n ℝ).mp hM
  rw [mem_stiefelTangentSubspace_iff_transpose_mul_skew]
  refine ⟨fun hskew ↦ ⟨Mᵀ * V, hskew, by rw [← Matrix.mul_assoc, hMMt, Matrix.one_mul]⟩, ?_⟩
  rintro ⟨Ω, hΩ, rfl⟩; rwa [← Matrix.mul_assoc, hMtM, Matrix.one_mul]

/-- For `M ∈ Matrix.orthogonalGroup n ℝ`, `N ∈ stiefelNormalSubspace M` iff `Mᵀ * N` is symmetric.
-/
theorem mem_stiefelNormalSubspace_iff_isSymm_transpose_mul {M N : Matrix n n ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n ℝ) :
    N ∈ stiefelNormalSubspace M ↔ (Mᵀ * N).IsSymm := by
  have hMMt := (mem_orthogonalGroup_iff n ℝ).mp hM
  have hMtM := (mem_orthogonalGroup_iff' n ℝ).mp hM
  rw [mem_stiefelNormalSubspace_iff]
  refine ⟨?_, fun hsymm ↦ ⟨Mᵀ * N, hsymm, by rw [← Matrix.mul_assoc, hMMt, Matrix.one_mul]⟩⟩
  rintro ⟨S, hS, rfl⟩; rwa [← Matrix.mul_assoc, hMtM, Matrix.one_mul]

/-- Ambient tangent–normal splitting `G = M * orthogonalSkewPart M G + M * orthogonalSymmPart M G`
for `M ∈ Matrix.orthogonalGroup n ℝ`. -/
theorem eq_mul_orthogonalSkewPart_add_mul_orthogonalSymmPart {M : Matrix n n ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n ℝ) (G : Matrix n n ℝ) :
    G = M * orthogonalSkewPart M G + M * orthogonalSymmPart M G := by
  rw [← Matrix.mul_add, ← transpose_mul_eq_orthogonalSkewPart_add_orthogonalSymmPart,
    ← Matrix.mul_assoc, (mem_orthogonalGroup_iff n ℝ).mp hM, Matrix.one_mul]

/-- Frobenius contraction `‖orthogonalSymmPart M G‖ ≤ ‖G‖` for `M ∈ Matrix.orthogonalGroup n ℝ`. -/
theorem norm_orthogonalSymmPart_le {M : Matrix n n ℝ} (hM : M ∈ Matrix.orthogonalGroup n ℝ)
    (G : Matrix n n ℝ) : ‖orthogonalSymmPart M G‖ ≤ ‖G‖ := by
  rw [orthogonalSymmPart_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h1 : ‖Mᵀ * G‖ = ‖G‖ :=
    frobenius_norm_mul_left_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hM) G
  have h2 : ‖Gᵀ * M‖ = ‖G‖ := by
    rw [frobenius_norm_mul_right_of_mem_orthogonalGroup hM Gᵀ, frobenius_norm_transpose]
  linarith [norm_add_le (Mᵀ * G) (Gᵀ * M)]

end OrthogonalTangent

/-! ### 2. Riemannian gradient on the orthogonal group -/

section RiemannianGradAlg

variable {n : Type*} [Fintype n]

/-- Riemannian gradient map `M * ((1 / 2) • (Mᵀ * G - Gᵀ * M))` on `Matrix.orthogonalGroup n ℝ`. -/
noncomputable def orthogonalRiemannianGrad (M G : Matrix n n ℝ) : Matrix n n ℝ :=
  M * ((1 / 2 : ℝ) • (Mᵀ * G - Gᵀ * M))

/-- Definitional expansion of `Matrix.orthogonalRiemannianGrad`. -/
theorem orthogonalRiemannianGrad_def (M G : Matrix n n ℝ) :
    orthogonalRiemannianGrad M G = M * ((1 / 2 : ℝ) • (Mᵀ * G - Gᵀ * M)) := rfl

/-- `Matrix.orthogonalRiemannianGrad M G` equals `M * orthogonalSkewPart M G`. -/
theorem orthogonalRiemannianGrad_eq_mul_orthogonalSkewPart (M G : Matrix n n ℝ) :
    orthogonalRiemannianGrad M G = M * orthogonalSkewPart M G := rfl

@[simp]
theorem orthogonalRiemannianGrad_zero_right (M : Matrix n n ℝ) :
    orthogonalRiemannianGrad M 0 = 0 := by simp [orthogonalRiemannianGrad_def]

@[simp]
theorem orthogonalRiemannianGrad_zero_left (G : Matrix n n ℝ) :
    orthogonalRiemannianGrad 0 G = 0 := by simp [orthogonalRiemannianGrad_def]

@[simp]
theorem orthogonalRiemannianGrad_neg_right (M G : Matrix n n ℝ) :
    orthogonalRiemannianGrad M (-G) = -orthogonalRiemannianGrad M G := by
  have h : Mᵀ * (-G) - (-G)ᵀ * M = -(Mᵀ * G - Gᵀ * M) := by
    rw [Matrix.mul_neg, transpose_neg, Matrix.neg_mul]; abel
  rw [orthogonalRiemannianGrad_def, orthogonalRiemannianGrad_def, h, smul_neg, Matrix.mul_neg]

@[simp]
theorem orthogonalRiemannianGrad_add_right (M G₁ G₂ : Matrix n n ℝ) :
    orthogonalRiemannianGrad M (G₁ + G₂) =
      orthogonalRiemannianGrad M G₁ + orthogonalRiemannianGrad M G₂ := by
  have h : Mᵀ * (G₁ + G₂) - (G₁ + G₂)ᵀ * M = (Mᵀ * G₁ - G₁ᵀ * M) + (Mᵀ * G₂ - G₂ᵀ * M) := by
    rw [Matrix.mul_add, transpose_add, Matrix.add_mul]; abel
  rw [orthogonalRiemannianGrad_def, orthogonalRiemannianGrad_def, orthogonalRiemannianGrad_def, h,
    smul_add, Matrix.mul_add]

@[simp]
theorem orthogonalRiemannianGrad_sub_right (M G₁ G₂ : Matrix n n ℝ) :
    orthogonalRiemannianGrad M (G₁ - G₂) =
      orthogonalRiemannianGrad M G₁ - orthogonalRiemannianGrad M G₂ := by
  rw [sub_eq_add_neg, orthogonalRiemannianGrad_add_right, orthogonalRiemannianGrad_neg_right,
    ← sub_eq_add_neg]

@[simp]
theorem orthogonalRiemannianGrad_smul_right (M : Matrix n n ℝ) (c : ℝ) (G : Matrix n n ℝ) :
    orthogonalRiemannianGrad M (c • G) = c • orthogonalRiemannianGrad M G := by
  have h : Mᵀ * (c • G) - (c • G)ᵀ * M = c • (Mᵀ * G - Gᵀ * M) := by
    rw [Matrix.mul_smul, transpose_smul, Matrix.smul_mul, smul_sub]
  rw [orthogonalRiemannianGrad_def, orthogonalRiemannianGrad_def, h, smul_comm, Matrix.mul_smul]

end RiemannianGradAlg

section RiemannianGradMetric

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- On `Matrix.orthogonalGroup n ℝ`, `orthogonalRiemannianGrad` equals `stiefelTangentProj`. -/
theorem orthogonalRiemannianGrad_eq_stiefelTangentProj {M : Matrix n n ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n ℝ) (G : Matrix n n ℝ) :
    orthogonalRiemannianGrad M G = stiefelTangentProj M G := by
  rw [stiefelTangentProj_def, (mem_orthogonalGroup_iff n ℝ).mp hM, sub_self, Matrix.zero_mul,
    zero_add, orthogonalRiemannianGrad_def, Matrix.mul_smul]

/-- On `Matrix.orthogonalGroup n ℝ`, `stiefelCanonicalGrad M G = 2 • orthogonalRiemannianGrad M G`.
-/
theorem stiefelCanonicalGrad_eq_two_smul_orthogonalRiemannianGrad {M : Matrix n n ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n ℝ) (G : Matrix n n ℝ) :
    stiefelCanonicalGrad M G = (2 : ℝ) • orthogonalRiemannianGrad M G := by
  rw [stiefelCanonicalGrad_eq_complProj_add, (mem_orthogonalGroup_iff n ℝ).mp hM, sub_self,
    Matrix.zero_mul, zero_add, orthogonalRiemannianGrad_def, Matrix.mul_smul, smul_smul]
  norm_num

/-- On `Matrix.orthogonalGroup n ℝ`, `orthogonalRiemannianGrad M G = (1 / 2) • stiefelCanonicalGrad`
at `(M, G)`. -/
theorem orthogonalRiemannianGrad_eq_half_smul_stiefelCanonicalGrad {M : Matrix n n ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n ℝ) (G : Matrix n n ℝ) :
    orthogonalRiemannianGrad M G = (1 / 2 : ℝ) • stiefelCanonicalGrad M G := by
  rw [stiefelCanonicalGrad_eq_two_smul_orthogonalRiemannianGrad hM G, smul_smul]; norm_num

/-- For `M ∈ Matrix.orthogonalGroup n ℝ`, `orthogonalRiemannianGrad M G ∈ stiefelTangentSubspace M`.
-/
theorem orthogonalRiemannianGrad_mem_stiefelTangentSubspace {M : Matrix n n ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n ℝ) (G : Matrix n n ℝ) :
    orthogonalRiemannianGrad M G ∈ stiefelTangentSubspace M := by
  rw [orthogonalRiemannianGrad_eq_stiefelTangentProj hM]
  exact stiefelTangentProj_mem_stiefelTangentSubspace
    (mem_stiefelMatrixSet_square_iff_mem_orthogonalGroup.mpr hM) G

/-- Riemannian metric pairing: for `M ∈ Matrix.orthogonalGroup n ℝ` and
`V ∈ stiefelTangentSubspace M`, `⟪orthogonalRiemannianGrad M G, V⟫_ℝ = ⟪G, V⟫_ℝ`. -/
theorem inner_orthogonalRiemannianGrad_left {M G V : Matrix n n ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n ℝ) (hV : V ∈ stiefelTangentSubspace M) :
    ⟪orthogonalRiemannianGrad M G, V⟫_ℝ = ⟪G, V⟫_ℝ := by
  have horth : ⟪V, G - stiefelTangentProj M G⟫_ℝ = 0 :=
    inner_eq_zero_of_mem_stiefelTangentSubspace_of_mem_stiefelNormalSubspace hV
      (sub_stiefelTangentProj_mem_stiefelNormalSubspace M G)
  rw [orthogonalRiemannianGrad_eq_stiefelTangentProj hM, real_inner_comm, real_inner_comm V G]
  rw [inner_sub_right] at horth; linarith

/-- Symmetric Riemannian metric pairing `⟪V, orthogonalRiemannianGrad M G⟫_ℝ = ⟪V, G⟫_ℝ`. -/
theorem inner_orthogonalRiemannianGrad_right {M G V : Matrix n n ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n ℝ) (hV : V ∈ stiefelTangentSubspace M) :
    ⟪V, orthogonalRiemannianGrad M G⟫_ℝ = ⟪V, G⟫_ℝ := by
  rw [real_inner_comm, inner_orthogonalRiemannianGrad_left hM hV, real_inner_comm]

/-- Self-pairing identity `⟪G, orthogonalRiemannianGrad M G⟫_ℝ = ‖orthogonalRiemannianGrad M G‖ ^ 2`
on `Matrix.orthogonalGroup n ℝ`. -/
theorem inner_self_orthogonalRiemannianGrad {M : Matrix n n ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n ℝ) (G : Matrix n n ℝ) :
    ⟪G, orthogonalRiemannianGrad M G⟫_ℝ = ‖orthogonalRiemannianGrad M G‖ ^ 2 := by
  rw [← inner_orthogonalRiemannianGrad_left hM
    (orthogonalRiemannianGrad_mem_stiefelTangentSubspace hM G), real_inner_self_eq_norm_sq]

/-- Frobenius contraction `‖orthogonalRiemannianGrad M G‖ ≤ ‖G‖` on `Matrix.orthogonalGroup n ℝ`. -/
theorem norm_orthogonalRiemannianGrad_le {M : Matrix n n ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n ℝ) (G : Matrix n n ℝ) :
    ‖orthogonalRiemannianGrad M G‖ ≤ ‖G‖ := by
  set Q := orthogonalRiemannianGrad M G
  by_cases hQ : ‖Q‖ = 0
  · rw [hQ]; exact norm_nonneg G
  · refine le_of_mul_le_mul_right ?_ (lt_of_le_of_ne (norm_nonneg Q) (Ne.symm hQ))
    calc ‖Q‖ * ‖Q‖ = ⟪G, Q⟫_ℝ := by rw [← sq, inner_self_orthogonalRiemannianGrad hM G]
      _ ≤ ‖G‖ * ‖Q‖ := real_inner_le_norm G Q

/-- On `Matrix.orthogonalGroup n ℝ`, `orthogonalRiemannianGrad M G = 0 ↔ (Mᵀ * G).IsSymm`. -/
theorem orthogonalRiemannianGrad_eq_zero_iff_isSymm_transpose_mul {M : Matrix n n ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n ℝ) (G : Matrix n n ℝ) :
    orthogonalRiemannianGrad M G = 0 ↔ (Mᵀ * G).IsSymm := by
  rw [orthogonalRiemannianGrad_eq_stiefelTangentProj hM,
    stiefelTangentProj_eq_zero_iff_mem_stiefelNormalSubspace
      (mem_stiefelMatrixSet_square_iff_mem_orthogonalGroup.mpr hM),
    mem_stiefelNormalSubspace_iff_isSymm_transpose_mul hM]

end RiemannianGradMetric

/-! ### 3. Exponential retraction on the orthogonal group -/

section ExponentialRetraction

private theorem frobeniusCompleteSpace (m n : Type*) : CompleteSpace (Matrix m n ℝ) :=
  inferInstanceAs (CompleteSpace (m → n → ℝ))

attribute [local instance] frobeniusCompleteSpace

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Matrix-exponential retraction `M * NormedSpace.exp (Mᵀ * Δ)` on `Matrix.orthogonalGroup n ℝ`. -/
noncomputable def orthogonalExpRetr (M Δ : Matrix n n ℝ) : Matrix n n ℝ :=
  M * NormedSpace.exp (Mᵀ * Δ)

/-- Definitional expansion of `Matrix.orthogonalExpRetr`. -/
theorem orthogonalExpRetr_def (M Δ : Matrix n n ℝ) :
    orthogonalExpRetr M Δ = M * NormedSpace.exp (Mᵀ * Δ) := rfl

@[simp]
theorem orthogonalExpRetr_zero_right (M : Matrix n n ℝ) : orthogonalExpRetr M 0 = M := by
  rw [orthogonalExpRetr_def, Matrix.mul_zero, NormedSpace.exp_zero, Matrix.mul_one]

@[simp]
theorem orthogonalExpRetr_zero_left (Δ : Matrix n n ℝ) : orthogonalExpRetr 0 Δ = 0 := by
  rw [orthogonalExpRetr_def, Matrix.zero_mul]

/-- For `M ∈ Matrix.orthogonalGroup n ℝ`, `orthogonalExpRetr M (M * Ω) = M * NormedSpace.exp Ω`. -/
theorem orthogonalExpRetr_mul_of_mem_orthogonalGroup {M : Matrix n n ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n ℝ) (Ω : Matrix n n ℝ) :
    orthogonalExpRetr M (M * Ω) = M * NormedSpace.exp Ω := by
  rw [orthogonalExpRetr_def, ← Matrix.mul_assoc, (mem_orthogonalGroup_iff' n ℝ).mp hM,
    Matrix.one_mul]

/-- The matrix exponential of any real skew-symmetric matrix lies in `Matrix.orthogonalGroup n ℝ`.
-/
theorem exp_mem_orthogonalGroup_of_skew {Ω : Matrix n n ℝ} (hΩ : Ωᵀ = -Ω) :
    NormedSpace.exp Ω ∈ Matrix.orthogonalGroup n ℝ := by
  rw [mem_orthogonalGroup_iff, ← exp_transpose, hΩ, exp_mul_exp_neg]

/-- Feasibility of `orthogonalExpRetr` in `Matrix.orthogonalGroup n ℝ` along tangent vectors. -/
theorem orthogonalExpRetr_mem_orthogonalGroup {M Δ : Matrix n n ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n ℝ) (hΔ : Δ ∈ stiefelTangentSubspace M) :
    orthogonalExpRetr M Δ ∈ Matrix.orthogonalGroup n ℝ :=
  Submonoid.mul_mem _ hM
    (exp_mem_orthogonalGroup_of_skew (mem_stiefelTangentSubspace_iff_transpose_mul_skew.mp hΔ))

/-- Feasibility of `orthogonalExpRetr` in `Matrix.stiefelMatrixSet n n` along tangent vectors. -/
theorem orthogonalExpRetr_mem_stiefelMatrixSet {M Δ : Matrix n n ℝ}
    (hM : M ∈ stiefelMatrixSet n n) (hΔ : Δ ∈ stiefelTangentSubspace M) :
    orthogonalExpRetr M Δ ∈ stiefelMatrixSet n n :=
  mem_stiefelMatrixSet_square_iff_mem_orthogonalGroup.mpr
    (orthogonalExpRetr_mem_orthogonalGroup
      (mem_stiefelMatrixSet_square_iff_mem_orthogonalGroup.mp hM) hΔ)

/-- Under the Frobenius norm, `Function.uncurry orthogonalExpRetr` is smooth of every order `k`
(including `⊤` / analytic). -/
theorem contDiff_uncurry_orthogonalExpRetr {k : WithTop ℕ∞} :
    ContDiff ℝ k (Function.uncurry (orthogonalExpRetr (n := n))) := by
  have hmul : ContDiff ℝ k (fun p : Matrix n n ℝ × Matrix n n ℝ ↦ p.1 * p.2) :=
    isBoundedBilinearMap_mul.contDiff
  let trCLM : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    LinearMap.mkContinuous (Matrix.transposeLinearEquiv n n ℝ ℝ).toLinearMap 1
      fun A ↦ by simp [one_mul]
  exact hmul.comp (contDiff_fst.prodMk
    ((NormedSpace.contDiff_exp ℝ).comp
      (hmul.comp ((trCLM.contDiff.comp contDiff_fst).prodMk contDiff_snd))))

/-- `Matrix.orthogonalExpRetr` is a Stiefel retraction on `Matrix.stiefelMatrixSet n n`. -/
theorem isStiefelRetraction_orthogonalExpRetr :
    IsStiefelRetraction (orthogonalExpRetr (n := n)) := by
  refine ⟨fun _ hX _ hΔ ↦ orthogonalExpRetr_mem_stiefelMatrixSet hX hΔ,
    fun X _ ↦ orthogonalExpRetr_zero_right X, fun X hX ↦ ?_⟩
  have hX_orth := mem_stiefelMatrixSet_square_iff_mem_orthogonalGroup.mp hX
  have hXXt : X * Xᵀ = 1 := (mem_orthogonalGroup_iff n ℝ).mp hX_orth
  obtain ⟨C, hC_ev⟩ := Asymptotics.isBigO_iff.mp
    (NormedSpace.isBigO_exp_sub_quadratic ℝ (A := Matrix n n ℝ))
  obtain ⟨ε₀, hε₀_pos, hε₀_bound⟩ := Metric.eventually_nhds_iff.mp hC_ev
  set δ : ℝ := min ε₀ 1
  set K : ℝ := |C| + (1 / 2 : ℝ)
  have hlim : Filter.Tendsto (fun Δ : stiefelTangentSubspace X ↦ K * ‖(Δ : Matrix n n ℝ)‖)
      (nhdsWithin 0 {(0 : stiefelTangentSubspace X)}ᶜ) (nhds 0) := by
    have hcont : Continuous (fun Δ : stiefelTangentSubspace X ↦ K * ‖(Δ : Matrix n n ℝ)‖) :=
      continuous_const.mul (continuous_norm.comp continuous_subtypeVal)
    have h0 : K * ‖((0 : stiefelTangentSubspace X) : Matrix n n ℝ)‖ = 0 := by
      change K * ‖(0 : Matrix n n ℝ)‖ = 0; rw [norm_zero, mul_zero]
    rw [← h0]
    exact (hcont.continuousWithinAt (s := {(0 : stiefelTangentSubspace X)}ᶜ) (x := 0)).tendsto
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦
    div_nonneg (norm_nonneg _) (norm_nonneg _)) ?_ hlim
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (Metric.ball_mem_nhds (0 : stiefelTangentSubspace X) (lt_min hε₀_pos one_pos))] with Δ hΔ_ne hb
  have hnorm_pos : 0 < ‖(Δ : Matrix n n ℝ)‖ := norm_pos_iff.mpr fun h0 ↦ hΔ_ne (Subtype.ext h0)
  have hnorm_lt : ‖(Δ : Matrix n n ℝ)‖ < δ := by
    simpa only [dist_zero_right] using (Metric.mem_ball.mp hb : dist (Δ : Matrix n n ℝ) 0 < δ)
  set Ω : Matrix n n ℝ := Xᵀ * (Δ : Matrix n n ℝ)
  have hΩ_norm : ‖Ω‖ = ‖(Δ : Matrix n n ℝ)‖ :=
    frobenius_norm_mul_left_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hX_orth) _
  have hΩ_le_one : ‖Ω‖ ≤ 1 := by rw [hΩ_norm]; exact hnorm_lt.le.trans (min_le_right _ _)
  have hrem3 := hε₀_bound (by
    rw [dist_zero_right, hΩ_norm]; exact hnorm_lt.trans_le (min_le_left _ _))
  simp only [Real.norm_eq_abs, abs_pow, abs_norm] at hrem3
  have hrem3' : ‖NormedSpace.exp Ω - (1 + Ω + (2⁻¹ : ℝ) • Ω ^ 2)‖ ≤ |C| * ‖Ω‖ ^ 2 := by
    have hp : ‖Ω‖ ^ 3 ≤ ‖Ω‖ ^ 2 := by nlinarith [sq_nonneg ‖Ω‖]
    exact (hrem3.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))).trans
      (mul_le_mul_of_nonneg_left hp (abs_nonneg C))
  have hsq_term : ‖(2⁻¹ : ℝ) • Ω ^ 2‖ ≤ (1 / 2 : ℝ) * ‖Ω‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), sq]; linarith [frobenius_norm_mul Ω Ω]
  have hexp_sub : ‖NormedSpace.exp Ω - 1 - Ω‖ ≤ K * ‖Ω‖ ^ 2 := by
    rw [show NormedSpace.exp Ω - 1 - Ω =
      (NormedSpace.exp Ω - (1 + Ω + (2⁻¹ : ℝ) • Ω ^ 2)) + (2⁻¹ : ℝ) • Ω ^ 2 by abel]
    have htri := norm_add_le (NormedSpace.exp Ω - (1 + Ω + (2⁻¹ : ℝ) • Ω ^ 2)) ((2⁻¹ : ℝ) • Ω ^ 2)
    dsimp only [K]; linarith
  have hretr_eq : orthogonalExpRetr X (Δ : Matrix n n ℝ) - X - (Δ : Matrix n n ℝ) =
      X * (NormedSpace.exp Ω - 1 - Ω) := by
    rw [orthogonalExpRetr_def, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc X,
      hXXt, Matrix.one_mul]
  rw [div_le_iff₀ hnorm_pos, hretr_eq, frobenius_norm_mul_left_of_mem_orthogonalGroup hX_orth]
  rw [hΩ_norm] at hexp_sub; nlinarith

/-- `Matrix.orthogonalExpRetr` admits global Boumal-type retraction bounds `k₁, k₂ > 0`. -/
theorem exists_hasStiefelRetractionBounds_orthogonalExpRetr :
    ∃ k₁ k₂ : ℝ, HasStiefelRetractionBounds (orthogonalExpRetr (n := n)) k₁ k₂ :=
  isStiefelRetraction_orthogonalExpRetr.exists_hasStiefelRetractionBounds_of_contDiff
    contDiff_uncurry_orthogonalExpRetr

end ExponentialRetraction

/-! ### 4. Riemannian Hessian, Lipschitz transfer, and `C^2` smooth extension -/

section HessianBilin

variable {n : Type*} [Fintype n]

variable (n) in
/-- Continuous linear endomorphisms of `Matrix n n ℝ` equipped with the Frobenius normed-space
structure (so `‖H‖` is the Frobenius-to-Frobenius operator norm). -/
abbrev FrobeniusEnd : Type _ :=
  @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Matrix n n ℝ)
    frobeniusSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    frobeniusSeminormedAddCommGroup.toAddCommMonoid (Matrix n n ℝ)
    frobeniusSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    frobeniusSeminormedAddCommGroup.toAddCommMonoid
    frobeniusNormedSpace.toModule frobeniusNormedSpace.toModule

/-- Riemannian Hessian bilinear form
`⟪H Δ₁, Δ₂⟫_ℝ - ⟪Δ₁ * orthogonalSymmPart M G, Δ₂⟫_ℝ` associated with ambient gradient `G` and
ambient Hessian `H : FrobeniusEnd n`. -/
noncomputable def orthogonalRiemannianHessBilin
    (M G : Matrix n n ℝ) (H : FrobeniusEnd n) (Δ₁ Δ₂ : Matrix n n ℝ) : ℝ :=
  ⟪H Δ₁, Δ₂⟫_ℝ - ⟪Δ₁ * orthogonalSymmPart M G, Δ₂⟫_ℝ

/-- Definitional expansion of `Matrix.orthogonalRiemannianHessBilin`. -/
theorem orthogonalRiemannianHessBilin_def
    (M G : Matrix n n ℝ) (H : FrobeniusEnd n) (Δ₁ Δ₂ : Matrix n n ℝ) :
    orthogonalRiemannianHessBilin M G H Δ₁ Δ₂ =
      ⟪H Δ₁, Δ₂⟫_ℝ - ⟪Δ₁ * orthogonalSymmPart M G, Δ₂⟫_ℝ := rfl

/-- Symmetry of `orthogonalRiemannianHessBilin` when `H` is Frobenius self-adjoint. -/
theorem orthogonalRiemannianHessBilin_symm (M G : Matrix n n ℝ) {H : FrobeniusEnd n}
    (hH : ∀ A B : Matrix n n ℝ, ⟪H A, B⟫_ℝ = ⟪A, H B⟫_ℝ) (Δ₁ Δ₂ : Matrix n n ℝ) :
    orthogonalRiemannianHessBilin M G H Δ₁ Δ₂ = orthogonalRiemannianHessBilin M G H Δ₂ Δ₁ := by
  rw [orthogonalRiemannianHessBilin_def, orthogonalRiemannianHessBilin_def, hH Δ₁ Δ₂,
    real_inner_comm Δ₁ (H Δ₂)]
  congr 1
  rw [real_frobenius_inner_eq_trace, real_frobenius_inner_eq_trace, transpose_mul, transpose_mul,
    (isSymm_orthogonalSymmPart M G).eq]
  calc (orthogonalSymmPart M G * Δ₁ᵀ * Δ₂).trace
      = ((orthogonalSymmPart M G * Δ₁ᵀ * Δ₂)ᵀ).trace := (trace_transpose _).symm
    _ = (Δ₂ᵀ * (Δ₁ * orthogonalSymmPart M G)).trace := by
        rw [transpose_mul, transpose_mul, transpose_transpose, (isSymm_orthogonalSymmPart M G).eq]
    _ = (orthogonalSymmPart M G * Δ₂ᵀ * Δ₁).trace := by
        rw [← Matrix.mul_assoc, trace_mul_comm (Δ₂ᵀ * Δ₁) (orthogonalSymmPart M G),
          ← Matrix.mul_assoc]

end HessianBilin

section HessianAndLipschitz

attribute [local instance] frobeniusCompleteSpace

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Operator-norm bound `|orthogonalRiemannianHessBilin M G H Δ₁ Δ₂| ≤ (‖H‖ + ‖G‖) * ‖Δ₁‖ * ‖Δ₂‖`
for `M ∈ Matrix.orthogonalGroup n ℝ`. -/
theorem abs_orthogonalRiemannianHessBilin_le {M : Matrix n n ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n ℝ) (G : Matrix n n ℝ)
    (H : FrobeniusEnd n) (Δ₁ Δ₂ : Matrix n n ℝ) :
    |orthogonalRiemannianHessBilin M G H Δ₁ Δ₂| ≤ (‖H‖ + ‖G‖) * ‖Δ₁‖ * ‖Δ₂‖ := by
  rw [orthogonalRiemannianHessBilin_def]
  have h1 : |⟪H Δ₁, Δ₂⟫_ℝ| ≤ ‖H‖ * ‖Δ₁‖ * ‖Δ₂‖ :=
    (abs_real_inner_le_norm (H Δ₁) Δ₂).trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (H.le_opNorm Δ₁) (norm_nonneg Δ₂))
  have hprod : ‖Δ₁ * orthogonalSymmPart M G‖ ≤ ‖Δ₁‖ * ‖G‖ :=
    (frobenius_norm_mul Δ₁ (orthogonalSymmPart M G)).trans
      (mul_le_mul_of_nonneg_left (norm_orthogonalSymmPart_le hM G) (norm_nonneg Δ₁))
  have h2 : |⟪Δ₁ * orthogonalSymmPart M G, Δ₂⟫_ℝ| ≤ ‖G‖ * ‖Δ₁‖ * ‖Δ₂‖ :=
    (abs_real_inner_le_norm _ Δ₂).trans
      ((mul_le_mul_of_nonneg_right hprod (norm_nonneg Δ₂)).trans_eq (by ring))
  linarith [abs_sub ⟪H Δ₁, Δ₂⟫_ℝ ⟪Δ₁ * orthogonalSymmPart M G, Δ₂⟫_ℝ]

/-- Two-point perturbation inequality for `Matrix.orthogonalRiemannianGrad` on
`Matrix.orthogonalGroup n ℝ`. -/
theorem norm_orthogonalRiemannianGrad_sub_le {M₁ M₂ : Matrix n n ℝ}
    (hM₁ : M₁ ∈ Matrix.orthogonalGroup n ℝ) (hM₂ : M₂ ∈ Matrix.orthogonalGroup n ℝ)
    (G₁ G₂ : Matrix n n ℝ) :
    ‖orthogonalRiemannianGrad M₁ G₁ - orthogonalRiemannianGrad M₂ G₂‖ ≤
      ‖G₁ - G₂‖ + ((‖G₁‖ + ‖G₂‖) / 2) * ‖M₁ - M₂‖ := by
  rw [orthogonalRiemannianGrad_eq_half_smul_stiefelCanonicalGrad hM₁ G₁,
    orthogonalRiemannianGrad_eq_half_smul_stiefelCanonicalGrad hM₂ G₂,
    ← smul_sub, stiefelCanonicalGrad_def, stiefelCanonicalGrad_def]
  have hsplit : (G₁ - M₁ * G₁ᵀ * M₁) - (G₂ - M₂ * G₂ᵀ * M₂) =
      (G₁ - G₂) - (((M₁ - M₂) * G₁ᵀ) * M₁ + (M₂ * (G₁ - G₂)ᵀ) * M₁ +
        M₂ * (G₂ᵀ * (M₁ - M₂))) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, transpose_sub, Matrix.mul_assoc]; abel
  rw [hsplit, norm_smul, Real.norm_of_nonneg (by positivity)]
  have ht1 : ‖((M₁ - M₂) * G₁ᵀ) * M₁‖ ≤ ‖G₁‖ * ‖M₁ - M₂‖ := by
    rw [frobenius_norm_mul_right_of_mem_orthogonalGroup hM₁]
    simpa only [frobenius_norm_transpose, mul_comm] using frobenius_norm_mul (M₁ - M₂) G₁ᵀ
  have ht2 : ‖(M₂ * (G₁ - G₂)ᵀ) * M₁‖ = ‖G₁ - G₂‖ := by
    rw [frobenius_norm_mul_right_of_mem_orthogonalGroup hM₁,
      frobenius_norm_mul_left_of_mem_orthogonalGroup hM₂, frobenius_norm_transpose]
  have ht3 : ‖M₂ * (G₂ᵀ * (M₁ - M₂))‖ ≤ ‖G₂‖ * ‖M₁ - M₂‖ := by
    rw [frobenius_norm_mul_left_of_mem_orthogonalGroup hM₂]
    simpa only [frobenius_norm_transpose] using frobenius_norm_mul G₂ᵀ (M₁ - M₂)
  linarith [norm_sub_le (G₁ - G₂) (((M₁ - M₂) * G₁ᵀ) * M₁ + (M₂ * (G₁ - G₂)ᵀ) * M₁ +
      M₂ * (G₂ᵀ * (M₁ - M₂))),
    norm_add_le (((M₁ - M₂) * G₁ᵀ) * M₁ + (M₂ * (G₁ - G₂)ᵀ) * M₁) (M₂ * (G₂ᵀ * (M₁ - M₂))),
    norm_add_le (((M₁ - M₂) * G₁ᵀ) * M₁) ((M₂ * (G₁ - G₂)ᵀ) * M₁)]

/-- Sharp `(L_G + C_G)` Lipschitz-transfer inequality for `orthogonalRiemannianGrad` on
`Matrix.orthogonalGroup n ℝ`. -/
theorem norm_orthogonalRiemannianGrad_sub_le_of_lipschitz {G : Matrix n n ℝ → Matrix n n ℝ}
    {C_G L_G : ℝ} (hC : ∀ M ∈ Matrix.orthogonalGroup n ℝ, ‖G M‖ ≤ C_G)
    (hL : ∀ M₁ ∈ Matrix.orthogonalGroup n ℝ, ∀ M₂ ∈ Matrix.orthogonalGroup n ℝ,
      ‖G M₁ - G M₂‖ ≤ L_G * ‖M₁ - M₂‖)
    {M₁ M₂ : Matrix n n ℝ} (hM₁ : M₁ ∈ Matrix.orthogonalGroup n ℝ)
    (hM₂ : M₂ ∈ Matrix.orthogonalGroup n ℝ) :
    ‖orthogonalRiemannianGrad M₁ (G M₁) - orthogonalRiemannianGrad M₂ (G M₂)‖ ≤
      (L_G + C_G) * ‖M₁ - M₂‖ := by
  have hbase := norm_orthogonalRiemannianGrad_sub_le hM₁ hM₂ (G M₁) (G M₂)
  have havg : (‖G M₁‖ + ‖G M₂‖) / 2 ≤ C_G := by linarith [hC M₁ hM₁, hC M₂ hM₂]
  linarith [hL M₁ hM₁ M₂ hM₂, mul_le_mul_of_nonneg_right havg (norm_nonneg (M₁ - M₂))]

/-- `(L_G + 2 * C_G)` Lipschitz-transfer corollary on `Matrix.orthogonalGroup n ℝ`. -/
theorem norm_orthogonalRiemannianGrad_sub_le_add_two_mul_of_lipschitz
    {G : Matrix n n ℝ → Matrix n n ℝ} {C_G L_G : ℝ}
    (hC : ∀ M ∈ Matrix.orthogonalGroup n ℝ, ‖G M‖ ≤ C_G)
    (hL : ∀ M₁ ∈ Matrix.orthogonalGroup n ℝ, ∀ M₂ ∈ Matrix.orthogonalGroup n ℝ,
      ‖G M₁ - G M₂‖ ≤ L_G * ‖M₁ - M₂‖)
    {M₁ M₂ : Matrix n n ℝ} (hM₁ : M₁ ∈ Matrix.orthogonalGroup n ℝ)
    (hM₂ : M₂ ∈ Matrix.orthogonalGroup n ℝ) :
    ‖orthogonalRiemannianGrad M₁ (G M₁) - orthogonalRiemannianGrad M₂ (G M₂)‖ ≤
      (L_G + 2 * C_G) * ‖M₁ - M₂‖ := by
  have hCG : 0 ≤ C_G := (norm_nonneg (G M₁)).trans (hC M₁ hM₁)
  exact (norm_orthogonalRiemannianGrad_sub_le_of_lipschitz hC hL hM₁ hM₂).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

private noncomputable def matrixFrobEquiv (p q : Type*) [Fintype p] [Fintype q] :
    Matrix p q ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (p × q) where
  toLinearEquiv :=
    { toFun := fun A ↦ (EuclideanSpace.equiv (p × q) ℝ).symm (fun x ↦ A x.1 x.2)
      invFun := fun v ↦ Matrix.of fun i j ↦ v (i, j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  norm_map' A := by
    rw [EuclideanSpace.norm_eq, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    congr 1; change (∑ x : p × q, ‖A x.1 x.2‖ ^ 2) = ∑ i, ∑ j, ‖A i j‖ ^ (2 : ℝ)
    rw [Fintype.sum_prod_type]
    exact Fintype.sum_congr _ _ fun i ↦ Fintype.sum_congr _ _ fun j ↦
      (Real.rpow_natCast ‖A i j‖ 2).symm

private lemma matrixFrobEquiv_inner {p q : Type*} [Fintype p] [Fintype q] (A B : Matrix p q ℝ) :
    ⟪matrixFrobEquiv p q A, matrixFrobEquiv p q B⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [PiLp.inner_apply, frobenius_real_inner_eq_sum_mul, Fintype.sum_prod_type]
  exact Fintype.sum_congr _ _ fun i ↦ Fintype.sum_congr _ _ fun j ↦ mul_comm (B i j) (A i j)

private lemma hasLipschitzGrad_of_isLittleO {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {L : ℝ} {f : F → ℝ} {g : F → F} (hL : 0 ≤ L)
    (hlo : ∀ x : F, (fun y ↦ f y - f x - ⟪g x, y - x⟫_ℝ) =o[nhds x] (fun y ↦ y - x))
    (hlip : ∀ x y : F, ‖g x - g y‖ ≤ L * ‖x - y‖) : TauCeti.HasLipschitzGrad L f g :=
  ⟨hL, fun x ↦ hasFDerivAt_iff_isLittleO.mpr (hlo x), hlip⟩

private lemma exists_smooth_cutoff_compact_subset_open {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {K U' : Set E} (hK : IsCompact K) (hU' : IsOpen U')
    (hKU' : K ⊆ U') :
    ∃ (χ : E → ℝ) (W K_supp : Set E), ContDiff ℝ 2 χ ∧ IsOpen W ∧ K ⊆ W ∧
      (∀ x ∈ W, χ x = 1) ∧ IsCompact K_supp ∧ K_supp ⊆ U' ∧ ∀ x ∉ K_supp, χ x = 0 := by
  classical
  obtain ⟨δ, hδ_pos, hthick⟩ := hK.exists_thickening_subset_open hU' hKU'
  obtain ⟨F, hF_cov⟩ := hK.elim_finite_subcover (fun c : K ↦ Metric.ball (c : E) (δ / 3))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (by positivity)⟩)
  let b : ∀ c : K, ContDiffBump (c : E) := fun c ↦ ⟨δ / 2, 2 * δ / 3, by linarith, by linarith⟩
  let χ : E → ℝ := fun x ↦ 1 - ∏ c ∈ F, (1 - b c x)
  have hprod_cd : ∀ S : Finset K, ContDiff ℝ 2 (fun x : E ↦ ∏ c ∈ S, (1 - b c x)) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty =>
      simpa only [Finset.prod_empty] using (contDiff_const : ContDiff ℝ 2 fun _ : E ↦ (1 : ℝ))
    | @insert a s ha ih =>
      rw [show (fun x : E ↦ ∏ c ∈ insert a s, (1 - b c x)) =
        fun x : E ↦ (1 - b a x) * ∏ c ∈ s, (1 - b c x) from funext fun _ ↦ Finset.prod_insert ha]
      exact (contDiff_const.sub (b a).contDiff).mul ih
  refine ⟨χ, ⋃ c ∈ F, Metric.ball (c : E) (δ / 2), ⋃ c ∈ F, Metric.closedBall (c : E) (2 * δ / 3),
    contDiff_const.sub (hprod_cd F), isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball, ?_, ?_,
    F.finite_toSet.isCompact_biUnion fun c _ ↦ isCompact_closedBall (c : E) (2 * δ / 3), ?_, ?_⟩
  · intro x hx
    rcases Set.mem_iUnion₂.mp (hF_cov hx) with ⟨c, hcF, hb⟩
    exact Set.mem_iUnion₂.mpr ⟨c, hcF, Metric.ball_subset_ball (by linarith) hb⟩
  · intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨c, hcF, hball⟩
    have hbc1 : b c x = 1 := (b c).one_of_mem_closedBall (Metric.ball_subset_closedBall hball)
    have hp0 : ∏ c' ∈ F, (1 - b c' x) = 0 := Finset.prod_eq_zero hcF (by rw [hbc1, sub_self])
    dsimp only [χ]; rw [hp0, sub_zero]
  · intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨c, _, hcb⟩
    exact hthick (Metric.mem_thickening_iff.mpr
      ⟨(c : E), c.property, (Metric.mem_closedBall.mp hcb).trans_lt (by linarith)⟩)
  · intro x hx
    have hp1 : ∏ c ∈ F, (1 - b c x) = 1 := Finset.prod_eq_one fun c hcF ↦ by
      have hnot : x ∉ Metric.closedBall (c : E) (2 * δ / 3) := fun hmem ↦
        hx (Set.mem_iUnion₂.mpr ⟨c, hcF, hmem⟩)
      rw [(b c).zero_of_le_dist (le_of_lt (not_le.mp (hnot ∘ Metric.mem_closedBall.mpr))), sub_zero]
    dsimp only [χ]; rw [hp1, sub_self]

/-- **Global `C^2` smooth extension and `HasLipschitzGrad` transfer from an open neighborhood of
`Matrix.orthogonalGroup n ℝ`**. -/
theorem exists_hasLipschitzGrad_extension_of_contDiffOn_orthogonalGroup
    {U : Set (Matrix n n ℝ)} (hU : IsOpen U)
    (hsub : (Matrix.orthogonalGroup n ℝ : Set (Matrix n n ℝ)) ⊆ U)
    {f : Matrix n n ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U)
    {G : Matrix n n ℝ → Matrix n n ℝ} (hG : ∀ M ∈ U, HasGradientAt f (G M) M) :
    ∃ (f_ext : Matrix n n ℝ → ℝ) (G_ext : Matrix n n ℝ → Matrix n n ℝ) (L_ext C_ext : ℝ),
      0 ≤ C_ext ∧ TauCeti.HasLipschitzGrad L_ext f_ext G_ext ∧
        ∀ M ∈ Matrix.orthogonalGroup n ℝ,
          f_ext M = f M ∧ G_ext M = G M ∧ ‖G_ext M‖ ≤ C_ext := by
  let e := matrixFrobEquiv n n
  let E := EuclideanSpace ℝ (n × n)
  have hS_compact : IsCompact (Matrix.orthogonalGroup n ℝ : Set (Matrix n n ℝ)) := by
    rw [← stiefelMatrixSet_square_eq_orthogonalGroup n]; exact isCompact_stiefelMatrixSet n n
  have he_cont : Continuous e := (EuclideanSpace.equiv (n × n) ℝ).symm.continuous.comp
    (continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1))
  have he_symm_cont : Continuous e.symm := continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply (i, j)).comp (EuclideanSpace.equiv (n × n) ℝ).continuous
  obtain ⟨χ, W, K_supp, hχ_cd, hW_open, hKW, hχ_one, hK_supp, hK_sub, hχ_zero⟩ :=
    exists_smooth_cutoff_compact_subset_open (hS_compact.image he_cont)
      (hU.preimage he_symm_cont) (by
        rintro _ ⟨M, hM, rfl⟩; change e.symm (e M) ∈ U
        rw [LinearIsometryEquiv.symm_apply_apply]; exact hsub hM)
  let g_ext : E → ℝ := fun x ↦ χ x * f (e.symm x)
  have hg_zero_nhds : ∀ x ∉ K_supp, g_ext =ᶠ[nhds x] (fun _ ↦ (0 : ℝ)) := fun x hx ↦
    Filter.eventually_of_mem (hK_supp.isClosed.isOpen_compl.mem_nhds hx) fun y hy ↦ by
      simp only [g_ext, hχ_zero y hy, zero_mul]
  have hg_cd : ContDiff ℝ 2 g_ext := contDiff_iff_contDiffAt.mpr fun x ↦ by
    by_cases hxU : x ∈ e.symm ⁻¹' U
    · exact hχ_cd.contDiffAt.mul ((hf.contDiffAt (hU.mem_nhds hxU)).comp x
        e.symm.contDiff.contDiffAt)
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (hg_zero_nhds x fun h ↦ hxU (hK_sub h))
  have hdg1 : ContDiff ℝ 1 (fderiv ℝ g_ext) :=
    contDiff_iff_contDiffAt.mpr fun x ↦ hg_cd.contDiffAt.fderiv_right (m := 1) (by decide)
  have hddg_cont : Continuous (fderiv ℝ (fderiv ℝ g_ext)) := contDiff_zero.mp
    (contDiff_iff_contDiffAt.mpr fun x ↦ hdg1.contDiffAt.fderiv_right (m := 0) (by decide))
  obtain ⟨L₀, hL₀⟩ := hK_supp.exists_bound_of_continuousOn hddg_cont.norm.continuousOn
  set L_ext : ℝ := max L₀ 0
  have hddg_bound : ∀ x : E, ‖fderiv ℝ (fderiv ℝ g_ext) x‖ ≤ L_ext := fun x ↦ by
    by_cases hxK : x ∈ K_supp
    · have hb := hL₀ x hxK; rw [Real.norm_eq_abs] at hb
      exact (le_abs_self _).trans (hb.trans (le_max_left L₀ 0))
    · have hfg0 : fderiv ℝ g_ext =ᶠ[nhds x] (fun _ ↦ (0 : E →L[ℝ] ℝ)) :=
        Filter.eventually_of_mem (hK_supp.isClosed.isOpen_compl.mem_nhds hxK) fun y hy ↦
          ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq (hg_zero_nhds y hy)).fderiv
      rw [((hasFDerivAt_const (0 : E →L[ℝ] ℝ) x).congr_of_eventuallyEq hfg0).fderiv, norm_zero]
      exact le_max_right L₀ 0
  have hdg_lip : ∀ x y : E, ‖fderiv ℝ g_ext x - fderiv ℝ g_ext y‖ ≤ L_ext * ‖x - y‖ :=
    fun x y ↦ convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun _ _ ↦ hdg1.contDiffAt.differentiableAt one_ne_zero)
      (fun z _ ↦ hddg_bound z) (Set.mem_univ y) (Set.mem_univ x)
  let f_ext : Matrix n n ℝ → ℝ := fun M ↦ g_ext (e M)
  let G_ext : Matrix n n ℝ → Matrix n n ℝ :=
    fun M ↦ e.symm ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ g_ext (e M)))
  have hf_lo : ∀ M : Matrix n n ℝ,
      (fun M' ↦ f_ext M' - f_ext M - ⟪G_ext M, M' - M⟫_ℝ) =o[nhds M] (fun M' ↦ M' - M) :=
    fun M ↦ by
      have hg_lo := hasFDerivAt_iff_isLittleO.mp
        (hg_cd.contDiffAt.differentiableAt (by decide) : DifferentiableAt ℝ g_ext (e M)).hasFDerivAt
      have hcomp_lo := hg_lo.comp_tendsto he_cont.continuousAt.tendsto
      rw [← Asymptotics.isLittleO_norm_right] at hcomp_lo ⊢
      refine (hcomp_lo.congr_left fun M' ↦ ?_).congr_right fun M' ↦ by
        dsimp only [Function.comp_apply]; rw [← map_sub, e.norm_map]
      dsimp only [Function.comp_apply, f_ext]; congr 1
      rw [← map_sub, ← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)]
      dsimp only [G_ext]; rw [← matrixFrobEquiv_inner, LinearIsometryEquiv.apply_symm_apply]
  have hG_lip : ∀ M₁ M₂ : Matrix n n ℝ, ‖G_ext M₁ - G_ext M₂‖ ≤ L_ext * ‖M₁ - M₂‖ := fun M₁ M₂ ↦ by
    dsimp only [G_ext]
    rw [← map_sub, ← map_sub, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    exact (hdg_lip (e M₁) (e M₂)).trans_eq (by rw [← map_sub, e.norm_map])
  have hsmooth := hasLipschitzGrad_of_isLittleO (le_max_right L₀ 0) hf_lo hG_lip
  obtain ⟨C₀, hC₀⟩ :=
    hS_compact.exists_bound_of_continuousOn hsmooth.continuous_grad.norm.continuousOn
  refine ⟨f_ext, G_ext, L_ext, max C₀ 0, le_max_right C₀ 0, hsmooth, fun M hM ↦ ?_⟩
  have hev_eq : f_ext =ᶠ[nhds M] f := Filter.eventually_of_mem
    ((hW_open.preimage he_cont).mem_nhds (hKW ⟨M, hM, rfl⟩)) fun M' hM' ↦ by
      simp only [f_ext, g_ext, hχ_one (e M') hM', one_mul, LinearIsometryEquiv.symm_apply_apply]
  have hgrad_ext : HasGradientAt f (G_ext M) M := hasGradientAt_iff_isLittleO.mpr <|
    (hf_lo M).congr' (by filter_upwards [hev_eq] with M' hM'; rw [hM', hev_eq.eq_of_nhds])
      Filter.EventuallyEq.rfl
  have hb := hC₀ M hM; rw [Real.norm_eq_abs] at hb
  exact ⟨hev_eq.eq_of_nhds, hgrad_ext.unique (hG M (hsub hM)),
    (le_abs_self _).trans (hb.trans (le_max_left C₀ 0))⟩

/-- **Lipschitz continuity of the Riemannian gradient on `Matrix.orthogonalGroup n ℝ`** under `C^2`
smoothness on an open neighborhood `U` containing `Matrix.orthogonalGroup n ℝ`. -/
theorem exists_lipschitz_orthogonalRiemannianGrad_of_contDiffOn
    {U : Set (Matrix n n ℝ)} (hU : IsOpen U)
    (hsub : (Matrix.orthogonalGroup n ℝ : Set (Matrix n n ℝ)) ⊆ U)
    {f : Matrix n n ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U)
    {G : Matrix n n ℝ → Matrix n n ℝ} (hG : ∀ M ∈ U, HasGradientAt f (G M) M) :
    ∃ L > 0, ∀ M₁ ∈ Matrix.orthogonalGroup n ℝ, ∀ M₂ ∈ Matrix.orthogonalGroup n ℝ,
      ‖orthogonalRiemannianGrad M₁ (G M₁) - orthogonalRiemannianGrad M₂ (G M₂)‖ ≤
        L * ‖M₁ - M₂‖ := by
  obtain ⟨_, G_ext, L_ext, C_ext, hC_nn, hsmooth, hagree⟩ :=
    exists_hasLipschitzGrad_extension_of_contDiffOn_orthogonalGroup hU hsub hf hG
  refine ⟨L_ext + C_ext + 1, by linarith [hsmooth.nonneg], fun M₁ hM₁ M₂ hM₂ ↦ ?_⟩
  rw [← (hagree M₁ hM₁).2.1, ← (hagree M₂ hM₂).2.1]
  exact (norm_orthogonalRiemannianGrad_sub_le_of_lipschitz
    (fun M hM ↦ (hagree M hM).2.2) (fun A _ B _ ↦ hsmooth.lipschitz A B) hM₁ hM₂).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

end HessianAndLipschitz

/-! ### 5. Global `O(1 / ε ^ 2)` convergence of Riemannian gradient descent -/

section Convergence

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Fixed-step exponential-retraction Riemannian gradient descent iterates on
`Matrix.orthogonalGroup n ℝ`. -/
noncomputable def orthogonalExpRGDSteps
    (G : Matrix n n ℝ → Matrix n n ℝ) (α : ℝ) (M₀ : Matrix n n ℝ) : ℕ → Matrix n n ℝ
  | 0 => M₀
  | k + 1 =>
    let Mk := orthogonalExpRGDSteps G α M₀ k
    orthogonalExpRetr Mk (-(α • orthogonalRiemannianGrad Mk (G Mk)))

/-- Definitional recursion formula for `Matrix.orthogonalExpRGDSteps`. -/
theorem orthogonalExpRGDSteps_def
    (G : Matrix n n ℝ → Matrix n n ℝ) (α : ℝ) (M₀ : Matrix n n ℝ) (k : ℕ) :
    orthogonalExpRGDSteps G α M₀ k =
      match k with
      | 0 => M₀
      | m + 1 =>
        let Mm := orthogonalExpRGDSteps G α M₀ m
        orthogonalExpRetr Mm (-(α • orthogonalRiemannianGrad Mm (G Mm))) := by
  cases k <;> rfl

@[simp, grind =]
theorem orthogonalExpRGDSteps_zero
    (G : Matrix n n ℝ → Matrix n n ℝ) (α : ℝ) (M₀ : Matrix n n ℝ) :
    orthogonalExpRGDSteps G α M₀ 0 = M₀ := rfl

@[simp, grind =]
theorem orthogonalExpRGDSteps_succ
    (G : Matrix n n ℝ → Matrix n n ℝ) (α : ℝ) (M₀ : Matrix n n ℝ) (k : ℕ) :
    orthogonalExpRGDSteps G α M₀ (k + 1) =
      orthogonalExpRetr (orthogonalExpRGDSteps G α M₀ k)
        (-(α • orthogonalRiemannianGrad (orthogonalExpRGDSteps G α M₀ k)
          (G (orthogonalExpRGDSteps G α M₀ k)))) := rfl

/-- Feasibility of `Matrix.orthogonalExpRGDSteps` in `Matrix.orthogonalGroup n ℝ`. -/
theorem orthogonalExpRGDSteps_mem_orthogonalGroup (G : Matrix n n ℝ → Matrix n n ℝ) (α : ℝ)
    {M₀ : Matrix n n ℝ} (hM₀ : M₀ ∈ Matrix.orthogonalGroup n ℝ) (k : ℕ) :
    orthogonalExpRGDSteps G α M₀ k ∈ Matrix.orthogonalGroup n ℝ := by
  induction k with
  | zero => exact hM₀
  | succ m ih =>
    rw [orthogonalExpRGDSteps_succ, ← orthogonalRiemannianGrad_smul_right,
      ← orthogonalRiemannianGrad_neg_right]
    exact orthogonalExpRetr_mem_orthogonalGroup ih
      (orthogonalRiemannianGrad_mem_stiefelTangentSubspace ih _)

/-- Sufficient Riemannian decrease sequence predicate on `Matrix.orthogonalGroup n ℝ`. -/
def IsOrthogonalSufficientDecreaseSeq
    (f : Matrix n n ℝ → ℝ) (G : Matrix n n ℝ → Matrix n n ℝ) (c : ℝ)
    (M_seq : ℕ → Matrix n n ℝ) : Prop :=
  0 < c ∧ (∀ k : ℕ, M_seq k ∈ Matrix.orthogonalGroup n ℝ) ∧
    ∀ k : ℕ, f (M_seq (k + 1)) - f (M_seq k) ≤
      -c * ‖orthogonalRiemannianGrad (M_seq k) (G (M_seq k))‖ ^ 2

/-- Definitional expansion of `Matrix.IsOrthogonalSufficientDecreaseSeq`. -/
theorem isOrthogonalSufficientDecreaseSeq_def
    (f : Matrix n n ℝ → ℝ) (G : Matrix n n ℝ → Matrix n n ℝ) (c : ℝ)
    (M_seq : ℕ → Matrix n n ℝ) :
    IsOrthogonalSufficientDecreaseSeq f G c M_seq =
      (0 < c ∧ (∀ k : ℕ, M_seq k ∈ Matrix.orthogonalGroup n ℝ) ∧
        ∀ k : ℕ, f (M_seq (k + 1)) - f (M_seq k) ≤
          -c * ‖orthogonalRiemannianGrad (M_seq k) (G (M_seq k))‖ ^ 2) := rfl

@[simp, grind =]
theorem isOrthogonalSufficientDecreaseSeq_iff
    {f : Matrix n n ℝ → ℝ} {G : Matrix n n ℝ → Matrix n n ℝ} {c : ℝ}
    {M_seq : ℕ → Matrix n n ℝ} :
    IsOrthogonalSufficientDecreaseSeq f G c M_seq ↔
      0 < c ∧ (∀ k : ℕ, M_seq k ∈ Matrix.orthogonalGroup n ℝ) ∧
        ∀ k : ℕ, f (M_seq (k + 1)) - f (M_seq k) ≤
          -c * ‖orthogonalRiemannianGrad (M_seq k) (G (M_seq k))‖ ^ 2 := Iff.rfl

/-- Objective monotonicity of any `IsOrthogonalSufficientDecreaseSeq`. -/
theorem IsOrthogonalSufficientDecreaseSeq.antitone
    {f : Matrix n n ℝ → ℝ} {G : Matrix n n ℝ → Matrix n n ℝ} {c : ℝ}
    {M_seq : ℕ → Matrix n n ℝ} (hseq : IsOrthogonalSufficientDecreaseSeq f G c M_seq) :
    Antitone (fun k ↦ f (M_seq k)) :=
  antitone_nat_of_succ_le fun k ↦ by
    nlinarith [hseq.2.2 k, hseq.1, sq_nonneg ‖orthogonalRiemannianGrad (M_seq k) (G (M_seq k))‖]

/-- Telescoping squared-gradient sum bound for `IsOrthogonalSufficientDecreaseSeq`. -/
theorem IsOrthogonalSufficientDecreaseSeq.mul_sum_norm_sq_le
    {f : Matrix n n ℝ → ℝ} {G : Matrix n n ℝ → Matrix n n ℝ} {c : ℝ}
    {M_seq : ℕ → Matrix n n ℝ} (hseq : IsOrthogonalSufficientDecreaseSeq f G c M_seq) (T : ℕ) :
    c * ∑ k ∈ Finset.range T, ‖orthogonalRiemannianGrad (M_seq k) (G (M_seq k))‖ ^ 2 ≤
      f (M_seq 0) - f (M_seq T) := by
  induction T with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add]; linarith [hseq.2.2 m]

/-- **Quantitative `O(1 / ε ^ 2)` stationarity bound** for any `IsOrthogonalSufficientDecreaseSeq`.
-/
theorem IsOrthogonalSufficientDecreaseSeq.exists_lt_norm_orthogonalRiemannianGrad_le
    {f : Matrix n n ℝ → ℝ} {G : Matrix n n ℝ → Matrix n n ℝ} {c f_low : ℝ}
    {M_seq : ℕ → Matrix n n ℝ} (hseq : IsOrthogonalSufficientDecreaseSeq f G c M_seq)
    (hlow : ∀ M ∈ Matrix.orthogonalGroup n ℝ, f_low ≤ f M) {ε : ℝ} (hε : 0 < ε) {T : ℕ}
    (hT : ⌈(f (M_seq 0) - f_low) / (c * ε ^ 2)⌉₊ + 1 ≤ T) :
    ∃ k < T, ‖orthogonalRiemannianGrad (M_seq k) (G (M_seq k))‖ ≤ ε := by
  by_contra h_all; push Not at h_all
  have hT_pos : 0 < T := Nat.lt_of_lt_of_le (Nat.succ_pos _) hT
  have hcε_pos : 0 < c * ε ^ 2 := mul_pos hseq.1 (sq_pos_of_pos hε)
  have hsum_lt : (T : ℝ) * (c * ε ^ 2) <
      c * ∑ k ∈ Finset.range T, ‖orthogonalRiemannianGrad (M_seq k) (G (M_seq k))‖ ^ 2 := by
    have hs := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hT_pos.ne')
      fun k hk ↦ mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ (h_all k (Finset.mem_range.mp hk)) hε.le two_ne_zero) hseq.1
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] using hs
  have htele := (hseq.mul_sum_norm_sq_le T).trans (sub_le_sub_left (hlow _ (hseq.2.1 T)) _)
  have hdiv : (T : ℝ) < (f (M_seq 0) - f_low) / (c * ε ^ 2) :=
    (lt_div_iff₀ hcε_pos).mpr (hsum_lt.trans_le htele)
  have hT_ge : (⌈(f (M_seq 0) - f_low) / (c * ε ^ 2)⌉₊ : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast hT
  linarith [Nat.le_ceil ((f (M_seq 0) - f_low) / (c * ε ^ 2))]

private lemma step_descent_of_extension
    {L_ext C_ext k₁ k₂ : ℝ} {f f_ext : Matrix n n ℝ → ℝ}
    {G G_ext : Matrix n n ℝ → Matrix n n ℝ}
    {R : Matrix n n ℝ → Matrix n n ℝ → Matrix n n ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L_ext f_ext G_ext)
    (hagree : ∀ M ∈ Matrix.orthogonalGroup n ℝ,
      f_ext M = f M ∧ G_ext M = G M ∧ ‖G_ext M‖ ≤ C_ext)
    (hR : HasStiefelRetractionBounds R k₁ k₂)
    {M : Matrix n n ℝ} (hM : M ∈ Matrix.orthogonalGroup n ℝ) {α : ℝ} (hα : 0 ≤ α) :
    let Q := orthogonalRiemannianGrad M (G M)
    f (R M (-(α • Q))) - f M ≤
      ((C_ext * k₂ + k₁ ^ 2 * L_ext) / 2) * α ^ 2 * ‖Q‖ ^ 2 - α * ‖Q‖ ^ 2 := by
  intro Q
  have hM_st := mem_stiefelMatrixSet_square_iff_mem_orthogonalGroup.mpr hM
  have hΔ_tan : -(α • Q) ∈ stiefelTangentSubspace M := by
    dsimp only [Q]; rw [← orthogonalRiemannianGrad_smul_right, ← orthogonalRiemannianGrad_neg_right]
    exact orthogonalRiemannianGrad_mem_stiefelTangentSubspace hM _
  have hRM_orth := mem_stiefelMatrixSet_square_iff_mem_orthogonalGroup.mp
    (hR.mem_stiefelMatrixSet hM_st hΔ_tan)
  have hstep := sub_le_of_hasLipschitzGrad_retraction hsmooth (hagree M hM).2.2 hR hM_st hΔ_tan
  rw [(hagree _ hRM_orth).1, (hagree M hM).1, (hagree M hM).2.1] at hstep
  have hnorm_Δ : ‖-(α • Q)‖ ^ 2 = α ^ 2 * ‖Q‖ ^ 2 := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hα, mul_pow]
  have hinner_Δ : ⟪-(α • Q), G M⟫_ℝ = -(α * ‖Q‖ ^ 2) := by
    rw [inner_neg_left, frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm (G M) Q,
      inner_self_orthogonalRiemannianGrad hM (G M)]
  rw [hnorm_Δ, hinner_Δ] at hstep; linarith

/-- **Global fixed-step `O(1 / ε ^ 2)` convergence of `Matrix.orthogonalExpRGDSteps`** under `C^2`
smoothness on an open neighborhood `U` of `Matrix.orthogonalGroup n ℝ`. -/
theorem exists_step_bound_orthogonalExpRGDSteps_of_contDiffOn
    {U : Set (Matrix n n ℝ)} (hU : IsOpen U)
    (hsub : (Matrix.orthogonalGroup n ℝ : Set (Matrix n n ℝ)) ⊆ U)
    {f : Matrix n n ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U)
    {G : Matrix n n ℝ → Matrix n n ℝ} (hG : ∀ M ∈ U, HasGradientAt f (G M) M) :
    ∃ α_max > 0, ∀ α ∈ Set.Ioo 0 α_max, ∃ c > 0,
      ∀ M₀ ∈ Matrix.orthogonalGroup n ℝ,
        IsOrthogonalSufficientDecreaseSeq f G c (orthogonalExpRGDSteps G α M₀) ∧
          ∀ {f_low : ℝ}, (∀ M ∈ Matrix.orthogonalGroup n ℝ, f_low ≤ f M) →
            ∀ {ε : ℝ}, 0 < ε → ∀ {T : ℕ}, ⌈(f M₀ - f_low) / (c * ε ^ 2)⌉₊ + 1 ≤ T →
              ∃ k < T, ‖orthogonalRiemannianGrad (orthogonalExpRGDSteps G α M₀ k)
                (G (orthogonalExpRGDSteps G α M₀ k))‖ ≤ ε := by
  obtain ⟨_, _, L_ext, C_ext, hC_nn, hsmooth, hagree⟩ :=
    exists_hasLipschitzGrad_extension_of_contDiffOn_orthogonalGroup hU hsub hf hG
  obtain ⟨k₁, k₂, hR⟩ := exists_hasStiefelRetractionBounds_orthogonalExpRetr (n := n)
  set M_curv : ℝ := C_ext * k₂ + k₁ ^ 2 * L_ext + 1
  have hM_curv_pos : 0 < M_curv := by
    nlinarith [mul_nonneg hC_nn hR.k₂_pos.le, mul_nonneg (sq_nonneg k₁) hsmooth.nonneg]
  refine ⟨2 / M_curv, div_pos two_pos hM_curv_pos, fun α hα ↦ ?_⟩
  have hfac_pos : 0 < 1 - (M_curv / 2) * α := by linarith [(lt_div_iff₀' hM_curv_pos).mp hα.2]
  set c : ℝ := α * (1 - (M_curv / 2) * α)
  refine ⟨c, mul_pos hα.1 hfac_pos, fun M₀ hM₀ ↦ ?_⟩
  have hseq : IsOrthogonalSufficientDecreaseSeq f G c (orthogonalExpRGDSteps G α M₀) := by
    refine ⟨mul_pos hα.1 hfac_pos, orthogonalExpRGDSteps_mem_orthogonalGroup G α hM₀, fun k ↦ ?_⟩
    set Mk := orthogonalExpRGDSteps G α M₀ k
    have hdesc := step_descent_of_extension hsmooth hagree hR
      (orthogonalExpRGDSteps_mem_orthogonalGroup G α hM₀ k) hα.1.le
    set Qk := orthogonalRiemannianGrad Mk (G Mk)
    rw [orthogonalExpRGDSteps_succ]
    have hcurv : ((C_ext * k₂ + k₁ ^ 2 * L_ext) / 2) * α ^ 2 * ‖Qk‖ ^ 2 ≤
        (M_curv / 2) * α ^ 2 * ‖Qk‖ ^ 2 := by dsimp only [M_curv]; nlinarith [sq_nonneg (α * ‖Qk‖)]
    have hring : (M_curv / 2) * α ^ 2 * ‖Qk‖ ^ 2 - α * ‖Qk‖ ^ 2 = -c * ‖Qk‖ ^ 2 := by
      dsimp only [c]; ring
    linarith
  exact ⟨hseq, fun hlow _ hε _ hT ↦
    hseq.exists_lt_norm_orthogonalRiemannianGrad_le hlow hε hT⟩

/-- Armijo sufficient-decrease acceptance condition at `M` under `orthogonalExpRetr`. -/
def IsOrthogonalArmijoAccepted
    (f : Matrix n n ℝ → ℝ) (G : Matrix n n ℝ → Matrix n n ℝ) (σ α : ℝ)
    (M : Matrix n n ℝ) : Prop :=
  f (orthogonalExpRetr M (-(α • orthogonalRiemannianGrad M (G M)))) - f M ≤
    -σ * α * ‖orthogonalRiemannianGrad M (G M)‖ ^ 2

/-- Definitional expansion of `Matrix.IsOrthogonalArmijoAccepted`. -/
theorem isOrthogonalArmijoAccepted_def
    (f : Matrix n n ℝ → ℝ) (G : Matrix n n ℝ → Matrix n n ℝ) (σ α : ℝ) (M : Matrix n n ℝ) :
    IsOrthogonalArmijoAccepted f G σ α M =
      (f (orthogonalExpRetr M (-(α • orthogonalRiemannianGrad M (G M)))) - f M ≤
        -σ * α * ‖orthogonalRiemannianGrad M (G M)‖ ^ 2) := rfl

@[simp, grind =]
theorem isOrthogonalArmijoAccepted_iff
    {f : Matrix n n ℝ → ℝ} {G : Matrix n n ℝ → Matrix n n ℝ} {σ α : ℝ} {M : Matrix n n ℝ} :
    IsOrthogonalArmijoAccepted f G σ α M ↔
      f (orthogonalExpRetr M (-(α • orthogonalRiemannianGrad M (G M)))) - f M ≤
        -σ * α * ‖orthogonalRiemannianGrad M (G M)‖ ^ 2 := Iff.rfl

/-- Canonical Armijo backtracking step size `α₀ * β ^ m` with least accepted `m : ℕ`. -/
noncomputable def orthogonalArmijoStep
    (f : Matrix n n ℝ → ℝ) (G : Matrix n n ℝ → Matrix n n ℝ)
    (α₀ β σ : ℝ) (M : Matrix n n ℝ) : ℝ :=
  α₀ * β ^ sInf {m : ℕ | IsOrthogonalArmijoAccepted f G σ (α₀ * β ^ m) M}

/-- Definitional expansion of `Matrix.orthogonalArmijoStep`. -/
theorem orthogonalArmijoStep_def
    (f : Matrix n n ℝ → ℝ) (G : Matrix n n ℝ → Matrix n n ℝ) (α₀ β σ : ℝ) (M : Matrix n n ℝ) :
    orthogonalArmijoStep f G α₀ β σ M =
      α₀ * β ^ sInf {m : ℕ | IsOrthogonalArmijoAccepted f G σ (α₀ * β ^ m) M} := rfl

/-- Armijo backtracking Riemannian gradient descent iterates on `Matrix.orthogonalGroup n ℝ`. -/
noncomputable def orthogonalArmijoRGDSteps
    (f : Matrix n n ℝ → ℝ) (G : Matrix n n ℝ → Matrix n n ℝ)
    (α₀ β σ : ℝ) (M₀ : Matrix n n ℝ) : ℕ → Matrix n n ℝ
  | 0 => M₀
  | k + 1 =>
    let Mk := orthogonalArmijoRGDSteps f G α₀ β σ M₀ k
    let αk := orthogonalArmijoStep f G α₀ β σ Mk
    orthogonalExpRetr Mk (-(αk • orthogonalRiemannianGrad Mk (G Mk)))

/-- Definitional recursion formula for `Matrix.orthogonalArmijoRGDSteps`. -/
theorem orthogonalArmijoRGDSteps_def
    (f : Matrix n n ℝ → ℝ) (G : Matrix n n ℝ → Matrix n n ℝ)
    (α₀ β σ : ℝ) (M₀ : Matrix n n ℝ) (k : ℕ) :
    orthogonalArmijoRGDSteps f G α₀ β σ M₀ k =
      match k with
      | 0 => M₀
      | m + 1 =>
        let Mm := orthogonalArmijoRGDSteps f G α₀ β σ M₀ m
        let αm := orthogonalArmijoStep f G α₀ β σ Mm
        orthogonalExpRetr Mm (-(αm • orthogonalRiemannianGrad Mm (G Mm))) := by
  cases k <;> rfl

@[simp, grind =]
theorem orthogonalArmijoRGDSteps_zero
    (f : Matrix n n ℝ → ℝ) (G : Matrix n n ℝ → Matrix n n ℝ) (α₀ β σ : ℝ) (M₀ : Matrix n n ℝ) :
    orthogonalArmijoRGDSteps f G α₀ β σ M₀ 0 = M₀ := rfl

@[simp, grind =]
theorem orthogonalArmijoRGDSteps_succ
    (f : Matrix n n ℝ → ℝ) (G : Matrix n n ℝ → Matrix n n ℝ)
    (α₀ β σ : ℝ) (M₀ : Matrix n n ℝ) (k : ℕ) :
    orthogonalArmijoRGDSteps f G α₀ β σ M₀ (k + 1) =
      let Mk := orthogonalArmijoRGDSteps f G α₀ β σ M₀ k
      let αk := orthogonalArmijoStep f G α₀ β σ Mk
      orthogonalExpRetr Mk (-(αk • orthogonalRiemannianGrad Mk (G Mk))) := rfl

/-- Feasibility of `Matrix.orthogonalArmijoRGDSteps` in `Matrix.orthogonalGroup n ℝ`. -/
theorem orthogonalArmijoRGDSteps_mem_orthogonalGroup
    (f : Matrix n n ℝ → ℝ) (G : Matrix n n ℝ → Matrix n n ℝ)
    (α₀ β σ : ℝ) {M₀ : Matrix n n ℝ} (hM₀ : M₀ ∈ Matrix.orthogonalGroup n ℝ) (k : ℕ) :
    orthogonalArmijoRGDSteps f G α₀ β σ M₀ k ∈ Matrix.orthogonalGroup n ℝ := by
  induction k with
  | zero => exact hM₀
  | succ m ih =>
    rw [orthogonalArmijoRGDSteps_succ]; dsimp only
    rw [← orthogonalRiemannianGrad_smul_right, ← orthogonalRiemannianGrad_neg_right]
    exact orthogonalExpRetr_mem_orthogonalGroup ih
      (orthogonalRiemannianGrad_mem_stiefelTangentSubspace ih _)

/-- **Finite termination, uniform lower step bound, and `O(1 / ε ^ 2)` convergence of Armijo
backtracking RGD on `Matrix.orthogonalGroup n ℝ`**. -/
theorem exists_armijo_convergence_orthogonalArmijoRGDSteps_of_contDiffOn
    {U : Set (Matrix n n ℝ)} (hU : IsOpen U)
    (hsub : (Matrix.orthogonalGroup n ℝ : Set (Matrix n n ℝ)) ⊆ U)
    {f : Matrix n n ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U)
    {G : Matrix n n ℝ → Matrix n n ℝ} (hG : ∀ M ∈ U, HasGradientAt f (G M) M)
    {α₀ β σ : ℝ} (hα₀ : 0 < α₀) (hβ : β ∈ Set.Ioo 0 1) (hσ : σ ∈ Set.Ioo 0 1) :
    ∃ α_min > 0,
      (∀ M ∈ Matrix.orthogonalGroup n ℝ,
        (∃ m : ℕ, IsOrthogonalArmijoAccepted f G σ (α₀ * β ^ m) M) ∧
          α_min ≤ orthogonalArmijoStep f G α₀ β σ M ∧
          IsOrthogonalArmijoAccepted f G σ (orthogonalArmijoStep f G α₀ β σ M) M) ∧
      ∀ M₀ ∈ Matrix.orthogonalGroup n ℝ,
        IsOrthogonalSufficientDecreaseSeq f G (σ * α_min)
          (orthogonalArmijoRGDSteps f G α₀ β σ M₀) ∧
          ∀ {f_low : ℝ}, (∀ M ∈ Matrix.orthogonalGroup n ℝ, f_low ≤ f M) →
            ∀ {ε : ℝ}, 0 < ε → ∀ {T : ℕ}, ⌈(f M₀ - f_low) / ((σ * α_min) * ε ^ 2)⌉₊ + 1 ≤ T →
              ∃ k < T, ‖orthogonalRiemannianGrad (orthogonalArmijoRGDSteps f G α₀ β σ M₀ k)
                (G (orthogonalArmijoRGDSteps f G α₀ β σ M₀ k))‖ ≤ ε := by
  obtain ⟨_, _, L_ext, C_ext, hC_nn, hsmooth, hagree⟩ :=
    exists_hasLipschitzGrad_extension_of_contDiffOn_orthogonalGroup hU hsub hf hG
  obtain ⟨k₁, k₂, hR⟩ := exists_hasStiefelRetractionBounds_orthogonalExpRetr (n := n)
  set M_curv : ℝ := C_ext * k₂ + k₁ ^ 2 * L_ext + 1
  have hM_curv_pos : 0 < M_curv := by
    nlinarith [mul_nonneg hC_nn hR.k₂_pos.le, mul_nonneg (sq_nonneg k₁) hsmooth.nonneg]
  set α_bar : ℝ := 2 * (1 - σ) / M_curv
  have hα_bar_pos : 0 < α_bar := div_pos (by linarith [hσ.2]) hM_curv_pos
  have haccept_of_le : ∀ M ∈ Matrix.orthogonalGroup n ℝ, ∀ {α : ℝ},
      0 ≤ α → α ≤ α_bar → IsOrthogonalArmijoAccepted f G σ α M := fun M hM {α} hα_nn hα_le ↦ by
    rw [isOrthogonalArmijoAccepted_iff]
    set Q := orthogonalRiemannianGrad M (G M)
    have hdesc := step_descent_of_extension hsmooth hagree hR hM hα_nn
    have hcurv : ((C_ext * k₂ + k₁ ^ 2 * L_ext) / 2) * α ^ 2 * ‖Q‖ ^ 2 ≤
        (M_curv / 2) * α ^ 2 * ‖Q‖ ^ 2 := by dsimp only [M_curv]; nlinarith [sq_nonneg (α * ‖Q‖)]
    have hmul_bar : M_curv * α ≤ 2 * (1 - σ) := (le_div_iff₀' hM_curv_pos).mp hα_le
    have hslope : (M_curv / 2) * α ^ 2 - α ≤ -σ * α := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hslope (sq_nonneg ‖Q‖)]
  have htend : Filter.Tendsto (fun m : ℕ ↦ α₀ * β ^ m) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.1.le hβ.2).const_mul α₀
  obtain ⟨m_univ, hm_univ⟩ := (htend.eventually (gt_mem_nhds hα_bar_pos)).exists
  set α_min : ℝ := min α₀ (β * α_bar)
  have hα_min_pos : 0 < α_min := lt_min hα₀ (mul_pos hβ.1 hα_bar_pos)
  have hpointwise : ∀ M ∈ Matrix.orthogonalGroup n ℝ,
      (∃ m : ℕ, IsOrthogonalArmijoAccepted f G σ (α₀ * β ^ m) M) ∧
        α_min ≤ orthogonalArmijoStep f G α₀ β σ M ∧
        IsOrthogonalArmijoAccepted f G σ (orthogonalArmijoStep f G α₀ β σ M) M := fun M hM ↦ by
    let S : Set ℕ := {m : ℕ | IsOrthogonalArmijoAccepted f G σ (α₀ * β ^ m) M}
    have hexS : S.Nonempty :=
      ⟨m_univ, haccept_of_le M hM (mul_nonneg hα₀.le (pow_nonneg hβ.1.le m_univ)) hm_univ.le⟩
    have hacc : IsOrthogonalArmijoAccepted f G σ (orthogonalArmijoStep f G α₀ β σ M) M := by
      rw [orthogonalArmijoStep_def]; exact Nat.sInf_mem hexS
    refine ⟨hexS, ?_, hacc⟩; rw [orthogonalArmijoStep_def]
    cases hm : sInf S with
    | zero => rw [pow_zero, mul_one]; exact min_le_left _ _
    | succ m' =>
      have hnot : ¬ IsOrthogonalArmijoAccepted f G σ (α₀ * β ^ m') M := fun hm' ↦ by
        have hle : sInf S ≤ m' := Nat.sInf_le hm'; omega
      have hgt_bar : α_bar < α₀ * β ^ m' := by
        by_contra hle
        exact hnot (haccept_of_le M hM (mul_nonneg hα₀.le (pow_nonneg hβ.1.le m')) (not_lt.mp hle))
      have hmul_β : β * α_bar < α₀ * β ^ (m' + 1) := by
        calc β * α_bar < β * (α₀ * β ^ m') := mul_lt_mul_of_pos_left hgt_bar hβ.1
          _ = α₀ * β ^ (m' + 1) := by rw [pow_succ]; ring
      exact (min_le_right _ _).trans hmul_β.le
  refine ⟨α_min, hα_min_pos, hpointwise, fun M₀ hM₀ ↦ ?_⟩
  have hseq : IsOrthogonalSufficientDecreaseSeq f G (σ * α_min)
      (orthogonalArmijoRGDSteps f G α₀ β σ M₀) := by
    refine ⟨mul_pos hσ.1 hα_min_pos,
      orthogonalArmijoRGDSteps_mem_orthogonalGroup f G α₀ β σ hM₀, fun k ↦ ?_⟩
    set Mk := orthogonalArmijoRGDSteps f G α₀ β σ M₀ k
    obtain ⟨_, hα_ge, hacc⟩ :=
      hpointwise Mk (orthogonalArmijoRGDSteps_mem_orthogonalGroup f G α₀ β σ hM₀ k)
    rw [isOrthogonalArmijoAccepted_iff] at hacc
    rw [orthogonalArmijoRGDSteps_succ]; dsimp only
    have h1 : σ * α_min ≤ σ * orthogonalArmijoStep f G α₀ β σ Mk :=
      mul_le_mul_of_nonneg_left hα_ge hσ.1.le
    nlinarith [sq_nonneg ‖orthogonalRiemannianGrad Mk (G Mk)‖]
  exact ⟨hseq, fun hlow _ hε _ hT ↦
    hseq.exists_lt_norm_orthogonalRiemannianGrad_le hlow hε hT⟩

end Convergence

/-! ### 6. Nontrivial positive and negative witnesses on `Fin 2 × Fin 2` -/

section Witnesses

attribute [local instance] frobeniusCompleteSpace

/-- Concrete geometric witness on `Matrix (Fin 2) (Fin 2) ℝ` at `M = 1` and `90°` rotation
`J = [[0, 1], [-1, 0]]`. -/
theorem orthogonalRiemannian_witness_fin2 :
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    M ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧ J ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      J ≠ 0 ∧ J ∈ stiefelTangentSubspace M ∧ M ∉ stiefelTangentSubspace M ∧
      orthogonalSkewPart M (M + J) = J ∧ orthogonalSymmPart M (M + J) = M ∧
      orthogonalRiemannianGrad M (M + J) = J ∧ stiefelCanonicalGrad M (M + J) = (2 : ℝ) • J ∧
      orthogonalExpRetr M J ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  intro M J
  have hM : M ∈ Matrix.orthogonalGroup (Fin 2) ℝ := Submonoid.one_mem _
  have hJt : Jᵀ = -J := by ext i j; fin_cases i <;> fin_cases j <;> simp [J]
  have hJ_orth : J ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply]
  have hJ_ne : J ≠ 0 := fun h0 ↦ by have h01 := congr_fun (congr_fun h0 0) 1; simp [J] at h01
  have hJ_tan : J ∈ stiefelTangentSubspace M := by
    rw [mem_stiefelTangentSubspace_iff_transpose_mul_skew]; simp [M, hJt]
  have hM_not_tan : M ∉ stiefelTangentSubspace M := fun hmem ↦ by
    have h00 := congr_fun (congr_fun (mem_stiefelTangentSubspace_iff.mp hmem) 0) 0; simp [M] at h00
  have hskew : orthogonalSkewPart M (M + J) = J := by
    rw [orthogonalSkewPart_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, J, Function.swap] <;> norm_num
  have hsymm : orthogonalSymmPart M (M + J) = M := by
    rw [orthogonalSymmPart_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, J, Function.swap] <;> norm_num
  have hgrad : orthogonalRiemannianGrad M (M + J) = J := by
    rw [orthogonalRiemannianGrad_eq_mul_orthogonalSkewPart, hskew]; exact Matrix.one_mul J
  have hcanon : stiefelCanonicalGrad M (M + J) = (2 : ℝ) • J := by
    rw [stiefelCanonicalGrad_eq_two_smul_orthogonalRiemannianGrad hM, hgrad]
  exact ⟨hM, hJ_orth, hJ_ne, hJ_tan, hM_not_tan, hskew, hsymm, hgrad, hcanon,
    orthogonalExpRetr_mem_orthogonalGroup hM hJ_tan⟩

/-- Positive and negative RGD and Armijo witnesses on `Matrix (Fin 2) (Fin 2) ℝ` for `-A.trace`
initialized at the non-stationary rotation `J = [[0, 1], [-1, 0]]`. -/
theorem orthogonalRGD_witness_fin2 :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    let f : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun A ↦ -A.trace
    let G : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ -1
    orthogonalRiemannianGrad J (G J) = -1 ∧ orthogonalRiemannianGrad J (G J) ≠ 0 ∧
      (∃ α > 0, ∃ c > 0,
        IsOrthogonalSufficientDecreaseSeq f G c (orthogonalExpRGDSteps G α J)) ∧
      (∃ α > 0, IsOrthogonalArmijoAccepted f G (1 / 2) α J) ∧
      ¬ IsOrthogonalArmijoAccepted f G (1 / 2) 4 J ∧
      (∀ c : ℝ, ¬ IsOrthogonalSufficientDecreaseSeq f G c (fun _ ↦ J)) := by
  intro J f G
  have hJ_orth : J ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply]
  have hgradJ : orthogonalRiemannianGrad J (G J) = -1 := by
    rw [orthogonalRiemannianGrad_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, G, Matrix.mul_apply] <;> norm_num
  have hgradJ_ne : orthogonalRiemannianGrad J (G J) ≠ 0 := by
    rw [hgradJ]; intro h0; have h00 := congr_fun (congr_fun h0 0) 0; simp at h00
  have hf_inner : ∀ A : Matrix (Fin 2) (Fin 2) ℝ,
      f A = ⟪(-1 : Matrix (Fin 2) (Fin 2) ℝ), A⟫_ℝ := fun A ↦ by
    dsimp only [f]; rw [real_frobenius_inner_eq_trace, transpose_neg, transpose_one, Matrix.neg_mul,
      Matrix.one_mul, trace_neg]
  have hf_cd : ContDiffOn ℝ 2 f Set.univ := by
    let negTrCLM : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
      LinearMap.mkContinuous (-Matrix.traceLinearMap (Fin 2) ℝ ℝ) 2 fun A ↦ by
        simp only [LinearMap.neg_apply, Matrix.traceLinearMap_apply, Matrix.trace,
          Fin.sum_univ_two, Matrix.diag_apply, norm_neg]
        linarith [norm_apply_le_frobenius_norm A 0 0, norm_apply_le_frobenius_norm A 1 1,
          norm_add_le (A 0 0) (A 1 1)]
    rw [show f = negTrCLM from funext fun _ ↦ rfl]; exact negTrCLM.contDiff.contDiffOn
  have hf_grad : ∀ M ∈ (Set.univ : Set (Matrix (Fin 2) (Fin 2) ℝ)), HasGradientAt f (G M) M := by
    intro M _; rw [hasGradientAt_iff_isLittleO]
    refine (Asymptotics.isLittleO_zero _ _).congr_left fun M' ↦ ?_
    rw [hf_inner M', hf_inner M, ← inner_sub_right]; dsimp only [G]; ring
  obtain ⟨α_max, hα_max_pos, hrgd⟩ :=
    exists_step_bound_orthogonalExpRGDSteps_of_contDiffOn isOpen_univ (Set.subset_univ _)
      hf_cd hf_grad
  obtain ⟨c, hc_pos, hseq_fn⟩ := hrgd (α_max / 2) ⟨half_pos hα_max_pos, half_lt_self hα_max_pos⟩
  obtain ⟨α_min, hα_min_pos, harmijo, _⟩ :=
    exists_armijo_convergence_orthogonalArmijoRGDSteps_of_contDiffOn isOpen_univ
      (Set.subset_univ _) hf_cd hf_grad (α₀ := 1) (β := 1 / 2) (σ := 1 / 2)
      one_pos ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hnorm_m1_sq : ‖(-1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 = 2 := by
    rw [norm_neg, frobenius_norm_sq_of_mem_stiefelMatrixSet isOrthonormalCols_one]; norm_num
  have hneg_armijo : ¬ IsOrthogonalArmijoAccepted f G (1 / 2) 4 J := by
    rw [isOrthogonalArmijoAccepted_iff, hgradJ, hnorm_m1_sq]
    have hfJ : f J = 0 := by simp [f, J, Matrix.trace, Fin.sum_univ_two]
    set M_new := orthogonalExpRetr J (-((4 : ℝ) • (-1 : Matrix (Fin 2) (Fin 2) ℝ)))
    have htan : -((4 : ℝ) • (-1 : Matrix (Fin 2) (Fin 2) ℝ)) ∈ stiefelTangentSubspace J := by
      rw [← hgradJ, ← orthogonalRiemannianGrad_smul_right, ← orthogonalRiemannianGrad_neg_right]
      exact orthogonalRiemannianGrad_mem_stiefelTangentSubspace hJ_orth _
    have hM_new_st := mem_stiefelMatrixSet_square_iff_mem_orthogonalGroup.mpr
      (orthogonalExpRetr_mem_orthogonalGroup hJ_orth htan)
    have hM_new_norm : ‖M_new‖ = Real.sqrt 2 :=
      (frobenius_norm_of_mem_stiefelMatrixSet hM_new_st).trans (by simp)
    have h1_norm : ‖(-1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = Real.sqrt 2 := by
      rw [norm_neg]
      exact (frobenius_norm_of_mem_stiefelMatrixSet
        (isOrthonormalCols_one : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈
          stiefelMatrixSet (Fin 2) (Fin 2))).trans (by simp)
    have hcs := abs_real_inner_le_norm (-1 : Matrix (Fin 2) (Fin 2) ℝ) M_new
    rw [h1_norm, hM_new_norm, Real.mul_self_sqrt (by norm_num)] at hcs
    rw [hfJ, hf_inner M_new]; linarith [(abs_le.mp hcs).1]
  have hneg_seq : ∀ c : ℝ, ¬ IsOrthogonalSufficientDecreaseSeq f G c (fun _ ↦ J) := fun c hc ↦ by
    have hstep := hc.2.2 0; rw [sub_self, hgradJ, hnorm_m1_sq] at hstep; linarith [hc.1]
  exact ⟨hgradJ, hgradJ_ne, ⟨α_max / 2, half_pos hα_max_pos, c, hc_pos, (hseq_fn J hJ_orth).1⟩,
    ⟨orthogonalArmijoStep f G 1 (1 / 2) (1 / 2) J,
      hα_min_pos.trans_le (harmijo J hJ_orth).2.1, (harmijo J hJ_orth).2.2⟩,
    hneg_armijo, hneg_seq⟩

end Witnesses

end Matrix
