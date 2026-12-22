module

public import PaperLib.Analysis.Matrix.NuclearNorm
public import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup

/-!
# Nuclear-Norm Matrix Completion: Polar Invariants, Ensembles, and Dual Certificates

Standard Lean axioms for low-rank matrix completion via nuclear-norm convex relaxation
(`Matrix.IsNuclearCompletionMinimizer`): positive compact SVDs (`Matrix.IsPosCompactSVD`),
uniqueness of row/column projectors and the polar partial isometry `U * Vᵀ`, Candès–Recht subspace
and joint coherence (`HasSubspaceCoherence`, `HasJointCoherence`) with sharp universal bounds and
Cauchy–Schwarz reduction, uniform fixed-size entry sampling (`uniformSampleMeasure`),
`O(N)`-invariant Stiefel Haar probability measures (`stiefelHaarProb`), Borel measurability of
unique recovery, deterministic dual-certificate optimality and strict uniqueness, and unconditional
base-case and hypothesis-sharpness counterexamples.

## Main declarations

- **Completion & polar factor**: `AgreesOnMask`, `IsNuclearCompletionMinimizer`, `IsPosCompactSVD`,
  `isPosCompactSVD_iff_sum_vecMulVec`, `exists_isPosCompactSVD`, `IsPosCompactSVD.rank_eq`,
  `IsPosCompactSVD.inner_dim_eq`, `IsPosCompactSVD.col_proj_eq`, `IsPosCompactSVD.row_proj_eq`,
  `IsPosCompactSVD.polar_eq`, `IsPosCompactSVD.sum_sq_polar_eq`,
  `IsPosCompactSVD.opNorm_polar_le_one`, `IsPosCompactSVD.opNorm_polar_eq_one`.
- **Coherence (A0) & (A1)**: `HasSubspaceCoherence`, `HasJointCoherence`,
  `IsPosCompactSVD.hasSubspaceCoherence_iff`, `IsPosCompactSVD.hasJointCoherence_iff`,
  `HasSubspaceCoherence.hasJointCoherence_mul_sqrt`, `HasSubspaceCoherence.one_le`,
  `HasJointCoherence.one_le`, `hasSubspaceCoherence_max_div_rank`,
  `hasJointCoherence_sqrt_mul_div_rank`, `hasSubspaceCoherence_single_one_iff`,
  `hasJointCoherence_single_one_iff`.
- **Ensembles & measurability**: `uniformSampleSet`, `uniformSampleMeasure`,
  `uniformSampleMeasure_real_mem`, `uniformSampleMeasure_real_notMem`, `orthogonalHaarProb`,
  `stiefelProj`, `stiefelHaarProb`, `stiefelHaarProb_orthonormalCols`,
  `map_mul_left_stiefelHaarProb`, `randomOrthogonalMeasure`, `stiefelHaarProb_prod_rank_eq`,
  `measurableSet_uniqueNuclearCompletionMinimizer`, `measurableSet_randomOrthogonalRecoveryEvent`.
- **Dual certificates**: `IsCompletionDualCert`, `isNuclearCompletionMinimizer_of_dualCert`,
  `nuclearNorm_lt_of_strictDualCert`, `isNuclearCompletionMinimizer_iff_eq_of_strictDualCert`.
- **Base cases & sharpness**: `isNuclearCompletionMinimizer_zero_iff`,
  `uniformSampleMeasure_real_unique_zero`, `randomOrthogonalMeasure_real_unique_zero`,
  `uniformSampleMeasure_real_unique_full`, `rank_single_one`,
  `isNuclearCompletionMinimizer_single_one_iff_of_notMem`,
  `isNuclearCompletionMinimizer_single_one_iff_of_mem`,
  `uniformSampleMeasure_real_minimizer_single_one`, `uniformSampleMeasure_real_unique_single_one`,
  `not_exists_coherence_free_completion_bound`,
  `uniformSampleMeasure_real_minimizer_zero_samples_of_ne_zero`,
  `uniformSampleMeasure_real_unique_zero_of_zero_samples`, `hadamardRankOneCoherence_fin_two`.
-/

@[expose] public section

namespace Matrix

open MeasureTheory
open scoped Matrix ENNReal

/-! ### 1. Nuclear-Norm Completion, Polar Partial Isometry, and Coherence -/

section MaskAndMinimizer

/-- Entrywise agreement of matrices `X` and `M` on an observation mask `Ω ⊆ I × J`. -/
def AgreesOnMask {I J α : Type*} (Ω : Set (I × J)) (X M : Matrix I J α) : Prop :=
  ∀ i j, (i, j) ∈ Ω → X i j = M i j

theorem agreesOnMask_def {I J α : Type*} (Ω : Set (I × J)) (X M : Matrix I J α) :
    AgreesOnMask Ω X M ↔ ∀ i j, (i, j) ∈ Ω → X i j = M i j := Iff.rfl

@[simp, grind =] theorem agreesOnMask_iff {I J α : Type*} (Ω : Set (I × J)) (X M : Matrix I J α) :
    AgreesOnMask Ω X M ↔ ∀ i j, (i, j) ∈ Ω → X i j = M i j := Iff.rfl

/-- Reflexivity of `Matrix.AgreesOnMask`. -/
theorem agreesOnMask_refl {I J α : Type*} (Ω : Set (I × J)) (M : Matrix I J α) :
    AgreesOnMask Ω M M := fun _ _ _ ↦ rfl

/-- Symmetry of `Matrix.AgreesOnMask`. -/
theorem agreesOnMask_symm {I J α : Type*} {Ω : Set (I × J)} {X M : Matrix I J α}
    (h : AgreesOnMask Ω X M) : AgreesOnMask Ω M X := fun i j hij ↦ (h i j hij).symm

/-- Transitivity of `Matrix.AgreesOnMask`. -/
theorem agreesOnMask_trans {I J α : Type*} {Ω : Set (I × J)} {X Y Z : Matrix I J α}
    (h₁ : AgreesOnMask Ω X Y) (h₂ : AgreesOnMask Ω Y Z) : AgreesOnMask Ω X Z :=
  fun i j hij ↦ (h₁ i j hij).trans (h₂ i j hij)

/-- A real matrix `X` is a nuclear-norm completion minimizer for `(M, Ω)` if `X` agrees with `M`
on `Ω` and minimizes `Matrix.nuclearNorm` over all matrices agreeing with `M` on `Ω`. -/
def IsNuclearCompletionMinimizer {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (Ω : Set (I × J)) (M X : Matrix I J ℝ) : Prop :=
  AgreesOnMask Ω X M ∧ ∀ Y, AgreesOnMask Ω Y M → Matrix.nuclearNorm X ≤ Matrix.nuclearNorm Y

theorem isNuclearCompletionMinimizer_def {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (Ω : Set (I × J)) (M X : Matrix I J ℝ) : IsNuclearCompletionMinimizer Ω M X ↔
      AgreesOnMask Ω X M ∧ ∀ Y, AgreesOnMask Ω Y M → Matrix.nuclearNorm X ≤ Matrix.nuclearNorm Y :=
  Iff.rfl

@[simp, grind =] theorem isNuclearCompletionMinimizer_iff {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] (Ω : Set (I × J)) (M X : Matrix I J ℝ) : IsNuclearCompletionMinimizer Ω M X ↔
      AgreesOnMask Ω X M ∧ ∀ Y, AgreesOnMask Ω Y M → Matrix.nuclearNorm X ≤ Matrix.nuclearNorm Y :=
  Iff.rfl

end MaskAndMinimizer

section PosCompactSVD

variable {n₁ n₂ r r' : ℕ} {U : Matrix (Fin n₁) (Fin r) ℝ} {σ : Fin r → ℝ}
  {V : Matrix (Fin n₂) (Fin r) ℝ} {U' : Matrix (Fin n₁) (Fin r') ℝ} {σ' : Fin r' → ℝ}
  {V' : Matrix (Fin n₂) (Fin r') ℝ} {M : Matrix (Fin n₁) (Fin n₂) ℝ}

/-- Strictly positive compact singular value decomposition of `M` of inner dimension `r`. -/
def IsPosCompactSVD (U : Matrix (Fin n₁) (Fin r) ℝ) (σ : Fin r → ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ) (M : Matrix (Fin n₁) (Fin n₂) ℝ) : Prop :=
  Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ k, 0 < σ k) ∧ M = U * Matrix.diagonal σ * Vᵀ

theorem isPosCompactSVD_def (U : Matrix (Fin n₁) (Fin r) ℝ) (σ : Fin r → ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ) (M : Matrix (Fin n₁) (Fin n₂) ℝ) : IsPosCompactSVD U σ V M ↔
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ k, 0 < σ k) ∧ M = U * Matrix.diagonal σ * Vᵀ := Iff.rfl

@[simp, grind =] theorem isPosCompactSVD_iff (U : Matrix (Fin n₁) (Fin r) ℝ) (σ : Fin r → ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ) (M : Matrix (Fin n₁) (Fin n₂) ℝ) : IsPosCompactSVD U σ V M ↔
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ k, 0 < σ k) ∧ M = U * Matrix.diagonal σ * Vᵀ := Iff.rfl

/-- Transposing a positive compact SVD of `M` gives a positive compact SVD of `Mᵀ`. -/
theorem IsPosCompactSVD.transpose (h : IsPosCompactSVD U σ V M) : IsPosCompactSVD V σ U Mᵀ := by
  rcases h with ⟨hU, hV, hσ, rfl⟩
  exact ⟨hV, hU, hσ, by simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]⟩

/-- Rank-one outer-product characterization of `Matrix.IsPosCompactSVD`. -/
theorem isPosCompactSVD_iff_sum_vecMulVec (U : Matrix (Fin n₁) (Fin r) ℝ) (σ : Fin r → ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ) (M : Matrix (Fin n₁) (Fin n₂) ℝ) :
    IsPosCompactSVD U σ V M ↔ Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ k, 0 < σ k) ∧
      M = ∑ k : Fin r, σ k • Matrix.vecMulVec (fun i ↦ U i k) (fun j ↦ V j k) := by
  rw [isPosCompactSVD_def,
    (CompactSVD.eval_def ⟨U, σ, V⟩).symm.trans (CompactSVD.eval_eq_sum_vecMulVec ⟨U, σ, V⟩)]

/-- Every real `n₁ × n₂` matrix `M` admits a positive compact SVD of inner dimension `M.rank`. -/
theorem exists_isPosCompactSVD (M : Matrix (Fin n₁) (Fin n₂) ℝ) :
    ∃ (U : Matrix (Fin n₁) (Fin M.rank) ℝ) (σ : Fin M.rank → ℝ)
      (V : Matrix (Fin n₂) (Fin M.rank) ℝ), IsPosCompactSVD U σ V M := by
  obtain ⟨U, V, σ, hU, hV, hσ, hM⟩ := Matrix.exists_compactSVD_pos M
  exact ⟨U, σ, V, hU, hV, hσ, hM⟩

private lemma diagonal_mul_inv_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ι → ℝ} (hs : ∀ k, 0 < s k) :
    Matrix.diagonal s * Matrix.diagonal (fun k ↦ (s k)⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := ι) (α := ℝ) with k; exact mul_inv_cancel₀ (hs k).ne'

/-- The inner dimension `r` of any positive compact SVD of `M` equals `M.rank`. -/
theorem IsPosCompactSVD.rank_eq (h : IsPosCompactSVD U σ V M) : M.rank = r := by
  rcases h with ⟨hU, hV, hσ, hM⟩
  have hle : M.rank ≤ r := by
    rw [hM, Matrix.mul_assoc]
    exact (Matrix.rank_mul_le_left U _).trans (by simpa using U.rank_le_card_width)
  have hid : Uᵀ * M * (V * Matrix.diagonal (fun k ↦ (σ k)⁻¹)) = 1 := by
    rw [hM]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul, ← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul,
      diagonal_mul_inv_eq_one hσ]
  refine le_antisymm hle ?_
  rw [← show (1 : Matrix (Fin r) (Fin r) ℝ).rank = r by simp, ← hid]
  exact (Matrix.rank_mul_le_left (Uᵀ * M) _).trans (Matrix.rank_mul_le_right Uᵀ M)

/-- Any two positive compact SVDs of `M` have equal inner dimensions. -/
theorem IsPosCompactSVD.inner_dim_eq (h : IsPosCompactSVD U σ V M)
    (h' : IsPosCompactSVD U' σ' V' M) : r = r' := h.rank_eq.symm.trans h'.rank_eq

private lemma col_proj_mul_col_proj (h : IsPosCompactSVD U σ V M)
    (h' : IsPosCompactSVD U' σ' V' M) : (U' * U'ᵀ) * (U * Uᵀ) = U * Uᵀ := by
  rcases h with ⟨_, hV, hσ, hM⟩; rcases h' with ⟨hU', _, _, hM'⟩
  have hU_rec : M * (V * Matrix.diagonal (fun k ↦ (σ k)⁻¹)) = U := by
    rw [hM]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul, diagonal_mul_inv_eq_one hσ, Matrix.mul_one]
  have hproj : U' * U'ᵀ * M = M := by
    rw [hM']; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U'ᵀ, hU', Matrix.one_mul]
  calc (U' * U'ᵀ) * (U * Uᵀ) = (U' * U'ᵀ * M) * (V * Matrix.diagonal (fun k ↦ (σ k)⁻¹)) * Uᵀ := by
          rw [← hU_rec]; simp only [Matrix.mul_assoc]
    _ = U * Uᵀ := by rw [hproj, hU_rec]

/-- Uniqueness of the column-space projector `U * Uᵀ` across all positive compact SVDs of `M`. -/
theorem IsPosCompactSVD.col_proj_eq (h : IsPosCompactSVD U σ V M)
    (h' : IsPosCompactSVD U' σ' V' M) : U * Uᵀ = U' * U'ᵀ := by
  calc U * Uᵀ = ((U' * U'ᵀ) * (U * Uᵀ))ᵀ := by
          rw [col_proj_mul_col_proj h h', Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = (U * Uᵀ) * (U' * U'ᵀ) := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = U' * U'ᵀ := col_proj_mul_col_proj h' h

/-- Uniqueness of the row-space projector `V * Vᵀ` across all positive compact SVDs of `M`. -/
theorem IsPosCompactSVD.row_proj_eq (h : IsPosCompactSVD U σ V M)
    (h' : IsPosCompactSVD U' σ' V' M) : V * Vᵀ = V' * V'ᵀ := h.transpose.col_proj_eq h'.transpose

private lemma cross_gram_diag_eq (h : IsPosCompactSVD U σ V M) (h' : IsPosCompactSVD U' σ' V' M) :
    Matrix.diagonal σ * (Vᵀ * V') = (Uᵀ * U') * Matrix.diagonal σ' := by
  rcases h with ⟨hU, _, _, hM⟩; rcases h' with ⟨_, hV', _, hM'⟩
  calc Matrix.diagonal σ * (Vᵀ * V') = (Uᵀ * U) * Matrix.diagonal σ * (Vᵀ * V') := by
          rw [hU, Matrix.one_mul]
    _ = Uᵀ * (U * Matrix.diagonal σ * Vᵀ) * V' := by simp only [Matrix.mul_assoc]
    _ = (Uᵀ * U') * Matrix.diagonal σ' := by
          rw [← hM, hM']; simp only [Matrix.mul_assoc]; rw [hV', Matrix.mul_one]

/-- Uniqueness of the polar partial isometry `U * Vᵀ` across all positive compact SVDs of `M`. -/
theorem IsPosCompactSVD.polar_eq (h : IsPosCompactSVD U σ V M)
    (h' : IsPosCompactSVD U' σ' V' M) : U * Vᵀ = U' * V'ᵀ := by
  have h1 := cross_gram_diag_eq h h'; have h2 := cross_gram_diag_eq h.transpose h'.transpose
  have hCD : Uᵀ * U' = Vᵀ * V' := by
    ext i j; have hij1 := congrFun (congrFun h1 i) j; have hij2 := congrFun (congrFun h2 i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij1 hij2
    nlinarith [h.2.2.1 i, h'.2.2.1 j, hij1, hij2]
  calc U * Vᵀ = U * (Vᵀ * V) * Vᵀ := by rw [h.2.1, Matrix.mul_one]
    _ = U * Vᵀ * (V' * V'ᵀ) := by rw [← h.row_proj_eq h']; simp only [Matrix.mul_assoc]
    _ = (U * Uᵀ) * U' * V'ᵀ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Vᵀ, ← hCD]
          simp only [Matrix.mul_assoc]
    _ = U' * V'ᵀ := by
          rw [h.col_proj_eq h']; simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc U'ᵀ, h'.1, Matrix.one_mul]

/-- Squared Frobenius norm of the polar partial isometry `U * Vᵀ` equals `r`. -/
theorem IsPosCompactSVD.sum_sq_polar_eq (h : IsPosCompactSVD U σ V M) :
    ∑ i : Fin n₁, ∑ j : Fin n₂, ((U * Vᵀ) i j) ^ 2 = (r : ℝ) := by
  simpa using ((CompactSVD.isCompactSVD_iff (CompactSVD.mk U (fun _ ↦ (1 : ℝ)) V) (U * Vᵀ)).mpr
    ⟨h.1, h.2.1, fun _ ↦ zero_le_one, by simp [CompactSVD.eval_def]⟩).sum_sq_eq_sum_sq_entries.symm

open scoped Matrix.Norms.L2Operator in
/-- Spectral operator norm of the polar partial isometry `U * Vᵀ` is at most `1`. -/
theorem IsPosCompactSVD.opNorm_polar_le_one (h : IsPosCompactSVD U σ V M) : ‖U * Vᵀ‖ ≤ 1 :=
  Matrix.l2_opNorm_mul_transpose_le_one_of_transpose_mul_self h.1 h.2.1

open scoped Matrix.Norms.L2Operator in
/-- Spectral operator norm of the polar partial isometry `U * Vᵀ` equals `1` when `1 ≤ r`. -/
theorem IsPosCompactSVD.opNorm_polar_eq_one (h : IsPosCompactSVD U σ V M) (hr : 1 ≤ r) :
    ‖U * Vᵀ‖ = 1 := by
  let _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  simpa using Matrix.opNorm_add_eq_one_of_isNuclearSubgradWitness h.1 h.2.1
    ((Matrix.isNuclearSubgradWitness_iff U V (0 : Matrix (Fin n₁) (Fin n₂) ℝ)).mpr (by simp))

end PosCompactSVD

section Coherence

variable {n₁ n₂ r : ℕ} {U : Matrix (Fin n₁) (Fin r) ℝ} {σ : Fin r → ℝ}
  {V : Matrix (Fin n₂) (Fin r) ℝ} {M : Matrix (Fin n₁) (Fin n₂) ℝ}

/-- Candès–Recht subspace coherence condition (A0) of rank `r` with parameter `μ₀`. -/
def HasSubspaceCoherence (M : Matrix (Fin n₁) (Fin n₂) ℝ) (r : ℕ) (μ₀ : ℝ) : Prop :=
  0 ≤ μ₀ ∧ ∃ (U : Matrix (Fin n₁) (Fin r) ℝ) (σ : Fin r → ℝ) (V : Matrix (Fin n₂) (Fin r) ℝ),
    IsPosCompactSVD U σ V M ∧ (∀ i : Fin n₁, (n₁ : ℝ) * (U * Uᵀ) i i ≤ μ₀ * (r : ℝ)) ∧
      (∀ j : Fin n₂, (n₂ : ℝ) * (V * Vᵀ) j j ≤ μ₀ * (r : ℝ))

theorem hasSubspaceCoherence_def (M : Matrix (Fin n₁) (Fin n₂) ℝ) (r : ℕ) (μ₀ : ℝ) :
    M.HasSubspaceCoherence r μ₀ ↔ 0 ≤ μ₀ ∧
      ∃ (U : Matrix (Fin n₁) (Fin r) ℝ) (σ : Fin r → ℝ) (V : Matrix (Fin n₂) (Fin r) ℝ),
        IsPosCompactSVD U σ V M ∧ (∀ i : Fin n₁, (n₁ : ℝ) * (U * Uᵀ) i i ≤ μ₀ * (r : ℝ)) ∧
          (∀ j : Fin n₂, (n₂ : ℝ) * (V * Vᵀ) j j ≤ μ₀ * (r : ℝ)) := Iff.rfl

@[simp, grind =] theorem hasSubspaceCoherence_iff (M : Matrix (Fin n₁) (Fin n₂) ℝ) (r : ℕ)
    (μ₀ : ℝ) : M.HasSubspaceCoherence r μ₀ ↔ 0 ≤ μ₀ ∧
      ∃ (U : Matrix (Fin n₁) (Fin r) ℝ) (σ : Fin r → ℝ) (V : Matrix (Fin n₂) (Fin r) ℝ),
        IsPosCompactSVD U σ V M ∧ (∀ i : Fin n₁, (n₁ : ℝ) * (U * Uᵀ) i i ≤ μ₀ * (r : ℝ)) ∧
          (∀ j : Fin n₂, (n₂ : ℝ) * (V * Vᵀ) j j ≤ μ₀ * (r : ℝ)) := Iff.rfl

/-- Candès–Recht joint coherence condition (A1) of rank `r` with parameter `μ₁`. -/
def HasJointCoherence (M : Matrix (Fin n₁) (Fin n₂) ℝ) (r : ℕ) (μ₁ : ℝ) : Prop :=
  0 ≤ μ₁ ∧ ∃ (U : Matrix (Fin n₁) (Fin r) ℝ) (σ : Fin r → ℝ) (V : Matrix (Fin n₂) (Fin r) ℝ),
    IsPosCompactSVD U σ V M ∧ ∀ (i : Fin n₁) (j : Fin n₂),
      |(U * Vᵀ) i j| ≤ μ₁ * Real.sqrt ((r : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ)))

theorem hasJointCoherence_def (M : Matrix (Fin n₁) (Fin n₂) ℝ) (r : ℕ) (μ₁ : ℝ) :
    M.HasJointCoherence r μ₁ ↔ 0 ≤ μ₁ ∧
      ∃ (U : Matrix (Fin n₁) (Fin r) ℝ) (σ : Fin r → ℝ) (V : Matrix (Fin n₂) (Fin r) ℝ),
        IsPosCompactSVD U σ V M ∧ ∀ (i : Fin n₁) (j : Fin n₂),
          |(U * Vᵀ) i j| ≤ μ₁ * Real.sqrt ((r : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) := Iff.rfl

@[simp, grind =] theorem hasJointCoherence_iff (M : Matrix (Fin n₁) (Fin n₂) ℝ) (r : ℕ) (μ₁ : ℝ) :
    M.HasJointCoherence r μ₁ ↔ 0 ≤ μ₁ ∧
      ∃ (U : Matrix (Fin n₁) (Fin r) ℝ) (σ : Fin r → ℝ) (V : Matrix (Fin n₂) (Fin r) ℝ),
        IsPosCompactSVD U σ V M ∧ ∀ (i : Fin n₁) (j : Fin n₂),
          |(U * Vᵀ) i j| ≤ μ₁ * Real.sqrt ((r : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) := Iff.rfl

/-- Any matrix satisfying `HasSubspaceCoherence r μ₀` has rank `r`. -/
theorem HasSubspaceCoherence.rank_eq {μ₀ : ℝ} (h : M.HasSubspaceCoherence r μ₀) : M.rank = r := by
  rcases h with ⟨_, _, _, _, hsvd, _, _⟩; exact hsvd.rank_eq

/-- Any matrix satisfying `HasJointCoherence r μ₁` has rank `r`. -/
theorem HasJointCoherence.rank_eq {μ₁ : ℝ} (h : M.HasJointCoherence r μ₁) : M.rank = r := by
  rcases h with ⟨_, _, _, _, hsvd, _⟩; exact hsvd.rank_eq

/-- Monotonicity of `HasSubspaceCoherence` in `μ₀`. -/
theorem HasSubspaceCoherence.mono {μ₀ μ₀' : ℝ} (h : M.HasSubspaceCoherence r μ₀)
    (hle : μ₀ ≤ μ₀') : M.HasSubspaceCoherence r μ₀' := by
  rcases h with ⟨hμ₀, U, σ, V, hsvd, hU, hV⟩
  exact ⟨hμ₀.trans hle, U, σ, V, hsvd,
    fun i ↦ (hU i).trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg r)),
    fun j ↦ (hV j).trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg r))⟩

/-- Monotonicity of `HasJointCoherence` in `μ₁`. -/
theorem HasJointCoherence.mono {μ₁ μ₁' : ℝ} (h : M.HasJointCoherence r μ₁) (hle : μ₁ ≤ μ₁') :
    M.HasJointCoherence r μ₁' := by
  rcases h with ⟨hμ₁, U, σ, V, hsvd, hUV⟩
  exact ⟨hμ₁.trans hle, U, σ, V, hsvd,
    fun i j ↦ (hUV i j).trans (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))⟩

/-- Subspace coherence is independent of the choice of positive compact SVD of `M`. -/
theorem IsPosCompactSVD.hasSubspaceCoherence_iff (h : IsPosCompactSVD U σ V M) {μ₀ : ℝ} :
    M.HasSubspaceCoherence r μ₀ ↔ 0 ≤ μ₀ ∧
      (∀ i : Fin n₁, (n₁ : ℝ) * (U * Uᵀ) i i ≤ μ₀ * (r : ℝ)) ∧
      (∀ j : Fin n₂, (n₂ : ℝ) * (V * Vᵀ) j j ≤ μ₀ * (r : ℝ)) :=
  ⟨fun ⟨hμ₀, _, _, _, h', hU', hV'⟩ ↦
    ⟨hμ₀, by rwa [h.col_proj_eq h'], by rwa [h.row_proj_eq h']⟩,
   fun ⟨hμ₀, hU, hV⟩ ↦ ⟨hμ₀, U, σ, V, h, hU, hV⟩⟩

/-- Joint coherence is independent of the choice of positive compact SVD of `M`. -/
theorem IsPosCompactSVD.hasJointCoherence_iff (h : IsPosCompactSVD U σ V M) {μ₁ : ℝ} :
    M.HasJointCoherence r μ₁ ↔ 0 ≤ μ₁ ∧ ∀ (i : Fin n₁) (j : Fin n₂),
      |(U * Vᵀ) i j| ≤ μ₁ * Real.sqrt ((r : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) :=
  ⟨fun ⟨hμ₁, _, _, _, h', hUV'⟩ ↦ ⟨hμ₁, by rwa [h.polar_eq h']⟩,
   fun ⟨hμ₁, hUV⟩ ↦ ⟨hμ₁, U, σ, V, h, hUV⟩⟩

/-- Cauchy–Schwarz coherence reduction: `HasSubspaceCoherence r μ₀` implies
`HasJointCoherence r (μ₀ * √r)`. -/
theorem HasSubspaceCoherence.hasJointCoherence_mul_sqrt {μ₀ : ℝ}
    (h : M.HasSubspaceCoherence r μ₀) : M.HasJointCoherence r (μ₀ * Real.sqrt (r : ℝ)) := by
  rcases h with ⟨hμ₀, U, σ, V, hsvd, hU, hV⟩
  refine ⟨by positivity, U, σ, V, hsvd, fun i j ↦ ?_⟩
  have hn₁ : (0 : ℝ) < n₁ := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hn₂ : (0 : ℝ) < n₂ := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  have hcs : ((U * Vᵀ) i j) ^ 2 ≤ (U * Uᵀ) i i * (V * Vᵀ) j j := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, sq] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ U i k) (fun k ↦ V j k)
  have hU_nn : 0 ≤ (n₁ : ℝ) * (U * Uᵀ) i i := mul_nonneg hn₁.le
    (by rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (U i k))
  have hV_nn : 0 ≤ (n₂ : ℝ) * (V * Vᵀ) j j := mul_nonneg hn₂.le
    (by rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (V j k))
  have hmul : ((n₁ : ℝ) * (n₂ : ℝ)) * ((U * Vᵀ) i j) ^ 2 ≤ (μ₀ * (r : ℝ)) ^ 2 := by
    calc ((n₁ : ℝ) * (n₂ : ℝ)) * ((U * Vᵀ) i j) ^ 2
        ≤ ((n₁ : ℝ) * (n₂ : ℝ)) * ((U * Uᵀ) i i * (V * Vᵀ) j j) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = ((n₁ : ℝ) * (U * Uᵀ) i i) * ((n₂ : ℝ) * (V * Vᵀ) j j) := by ring
      _ ≤ (μ₀ * (r : ℝ)) * (μ₀ * (r : ℝ)) := mul_le_mul (hU i) (hV j) hV_nn (by positivity)
      _ = (μ₀ * (r : ℝ)) ^ 2 := by ring
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg r), Real.sq_sqrt (by positivity)]
  exact ((le_div_iff₀' (mul_pos hn₁ hn₂)).mpr hmul).trans_eq (by ring)

/-- Universal lower bound `1 ≤ μ₀` for subspace coherence when `1 ≤ n₁` and `1 ≤ r`. -/
theorem HasSubspaceCoherence.one_le {μ₀ : ℝ} (hn₁ : 1 ≤ n₁) (hr : 1 ≤ r)
    (h : M.HasSubspaceCoherence r μ₀) : 1 ≤ μ₀ := by
  rcases h with ⟨_, U, _, _, hsvd, hU, _⟩
  have htr : ∑ i : Fin n₁, (U * Uᵀ) i i = (r : ℝ) := by
    change (U * Uᵀ).trace = (r : ℝ); rw [Matrix.trace_mul_comm U Uᵀ, hsvd.1]; simp
  have hsum : (n₁ : ℝ) * (r : ℝ) ≤ (n₁ : ℝ) * (μ₀ * (r : ℝ)) := by
    calc (n₁ : ℝ) * (r : ℝ) = ∑ i : Fin n₁, (n₁ : ℝ) * (U * Uᵀ) i i := by
            rw [← Finset.mul_sum, htr]
      _ ≤ ∑ _i : Fin n₁, μ₀ * (r : ℝ) := Finset.sum_le_sum fun i _ ↦ hU i
      _ = (n₁ : ℝ) * (μ₀ * (r : ℝ)) := by simp
  exact le_of_mul_le_mul_right
    (by simpa only [one_mul] using le_of_mul_le_mul_left hsum (Nat.cast_pos.mpr hn₁))
    (Nat.cast_pos.mpr hr)

/-- Universal lower bound `1 ≤ μ₁` for joint coherence when `1 ≤ n₁`, `1 ≤ n₂`, and `1 ≤ r`. -/
theorem HasJointCoherence.one_le {μ₁ : ℝ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hr : 1 ≤ r)
    (h : M.HasJointCoherence r μ₁) : 1 ≤ μ₁ := by
  rcases h with ⟨hμ₁, U, σ, V, hsvd, hUV⟩
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
  have hn₂_pos : (0 : ℝ) < n₂ := Nat.cast_pos.mpr hn₂
  have hsq (i : Fin n₁) (j : Fin n₂) :
      ((U * Vᵀ) i j) ^ 2 ≤ μ₁ ^ 2 * ((r : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) := by
    have hij := pow_le_pow_left₀ (abs_nonneg _) (hUV i j) 2
    rwa [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at hij
  have hsum : (r : ℝ) ≤ μ₁ ^ 2 * (r : ℝ) := by
    calc (r : ℝ) = ∑ i : Fin n₁, ∑ j : Fin n₂, ((U * Vᵀ) i j) ^ 2 := hsvd.sum_sq_polar_eq.symm
      _ ≤ ∑ _i : Fin n₁, ∑ _j : Fin n₂, μ₁ ^ 2 * ((r : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hsq i j
      _ = μ₁ ^ 2 * (r : ℝ) := by simp; field_simp
  have h1 : 1 ≤ μ₁ ^ 2 :=
    le_of_mul_le_mul_right (by simpa only [one_mul] using hsum) (Nat.cast_pos.mpr hr)
  nlinarith

open scoped Matrix.Norms.L2Operator in
private lemma abs_apply_le_l2_opNorm {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (A : Matrix p q ℝ) (i : p) (j : q) : |A i j| ≤ ‖A‖ := by
  let e : EuclideanSpace ℝ q := EuclideanSpace.single j 1
  calc |A i j| = ‖(A.toEuclideanLin e).ofLp i‖ := by
          simp [e, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Real.norm_eq_abs]
    _ ≤ ‖A.toEuclideanLin e‖ := PiLp.norm_apply_le (A.toEuclideanLin e) i
    _ ≤ ‖A‖ * ‖e‖ := ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A).le_opNorm e
    _ = ‖A‖ := by simp [e]

/-- Universal upper bound on subspace coherence: every rank-`r` (`r ≥ 1`) matrix `M` satisfies
`M.HasSubspaceCoherence r ((max n₁ n₂ : ℝ) / (r : ℝ))`. -/
theorem hasSubspaceCoherence_max_div_rank (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    (hr : 1 ≤ r) (hrank : M.rank = r) :
    M.HasSubspaceCoherence r ((max n₁ n₂ : ℝ) / (r : ℝ)) := by
  subst hrank; obtain ⟨U, σ, V, hsvd⟩ := exists_isPosCompactSVD M
  have hr_pos : (0 : ℝ) < M.rank := Nat.cast_pos.mpr hr
  refine ⟨by positivity, U, σ, V, hsvd, fun i ↦ ?_, fun j ↦ ?_⟩
  · open scoped Matrix.Norms.L2Operator in
    have hd : (U * Uᵀ) i i ≤ 1 := (le_abs_self _).trans ((abs_apply_le_l2_opNorm _ i i).trans
      (Matrix.l2_opNorm_mul_transpose_le_one_of_transpose_mul_self hsvd.1 hsvd.1))
    exact (by nlinarith [le_max_left (n₁ : ℝ) (n₂ : ℝ)] : (n₁ : ℝ) * (U * Uᵀ) i i ≤
      max (n₁ : ℝ) (n₂ : ℝ)).trans_eq (div_mul_cancel₀ _ hr_pos.ne').symm
  · open scoped Matrix.Norms.L2Operator in
    have hd : (V * Vᵀ) j j ≤ 1 := (le_abs_self _).trans ((abs_apply_le_l2_opNorm _ j j).trans
      (Matrix.l2_opNorm_mul_transpose_le_one_of_transpose_mul_self hsvd.2.1 hsvd.2.1))
    exact (by nlinarith [le_max_right (n₁ : ℝ) (n₂ : ℝ)] : (n₂ : ℝ) * (V * Vᵀ) j j ≤
      max (n₁ : ℝ) (n₂ : ℝ)).trans_eq (div_mul_cancel₀ _ hr_pos.ne').symm

/-- Universal upper bound on joint coherence: every rank-`r` (`r ≥ 1`, `1 ≤ n₁`, `1 ≤ n₂`) matrix
`M` satisfies `M.HasJointCoherence r (Real.sqrt (((n₁ : ℝ) * (n₂ : ℝ)) / (r : ℝ)))`. -/
theorem hasJointCoherence_sqrt_mul_div_rank (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hr : 1 ≤ r) (hrank : M.rank = r) :
    M.HasJointCoherence r (Real.sqrt (((n₁ : ℝ) * (n₂ : ℝ)) / (r : ℝ))) := by
  subst hrank; obtain ⟨U, σ, V, hsvd⟩ := exists_isPosCompactSVD M
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
  have hn₂_pos : (0 : ℝ) < n₂ := Nat.cast_pos.mpr hn₂
  have hr_pos : (0 : ℝ) < M.rank := Nat.cast_pos.mpr hr
  refine ⟨Real.sqrt_nonneg _, U, σ, V, hsvd, fun i j ↦ ?_⟩
  open scoped Matrix.Norms.L2Operator in
  refine ((abs_apply_le_l2_opNorm _ i j).trans hsvd.opNorm_polar_le_one).trans_eq ?_
  rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ hr_pos.ne',
    div_self (mul_pos hn₁_pos hn₂_pos).ne', Real.sqrt_one]

private lemma isPosCompactSVD_single_one (i₀ : Fin n₁) (j₀ : Fin n₂) :
    IsPosCompactSVD (Matrix.of fun i (_ : Fin 1) ↦ if i = i₀ then (1 : ℝ) else 0)
      (fun _ : Fin 1 ↦ (1 : ℝ)) (Matrix.of fun j (_ : Fin 1) ↦ if j = j₀ then (1 : ℝ) else 0)
      (Matrix.single i₀ j₀ (1 : ℝ)) :=
  ⟨by ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply],
   by ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply], fun _ ↦ zero_lt_one, by
    ext i j; by_cases hi : i₀ = i <;> by_cases hj : j₀ = j
    · subst hi; subst hj; simp [Matrix.mul_apply, Matrix.single]
    · subst hi; simp [Matrix.mul_apply, Matrix.single, hj, Ne.symm hj]
    · simp [Matrix.mul_apply, Matrix.single, hi, Ne.symm hi]
    · simp [Matrix.mul_apply, Matrix.single, hi, Ne.symm hi]⟩

/-- Exact subspace-coherence threshold on `Matrix.single i₀ j₀ 1`, attaining `max n₁ n₂`. -/
theorem hasSubspaceCoherence_single_one_iff (i₀ : Fin n₁) (j₀ : Fin n₂) (μ₀ : ℝ) :
    (Matrix.single i₀ j₀ (1 : ℝ)).HasSubspaceCoherence 1 μ₀ ↔ (max n₁ n₂ : ℝ) ≤ μ₀ := by
  rw [(isPosCompactSVD_single_one i₀ j₀).hasSubspaceCoherence_iff]
  refine ⟨fun ⟨_, hU, hV⟩ ↦ ?_, fun hle ↦ ?_⟩
  · have h1 := hU i₀; have h2 := hV j₀
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.univ_unique,
      Finset.sum_singleton, ↓reduceIte, mul_one, Nat.cast_one] at h1 h2
    exact max_le_iff.mpr ⟨h1, h2⟩
  · have hμ₀ : 0 ≤ μ₀ := (le_max_of_le_left (Nat.cast_nonneg n₁)).trans hle
    exact ⟨hμ₀, fun i ↦ by by_cases hi : i = i₀ <;>
        simp [hi, Matrix.mul_apply, (le_max_left (n₁ : ℝ) (n₂ : ℝ)).trans hle, hμ₀],
      fun j ↦ by by_cases hj : j = j₀ <;>
        simp [hj, Matrix.mul_apply, (le_max_right (n₁ : ℝ) (n₂ : ℝ)).trans hle, hμ₀]⟩

/-- Exact joint-coherence threshold on `Matrix.single i₀ j₀ 1`, attaining `√(n₁ * n₂)`. -/
theorem hasJointCoherence_single_one_iff (i₀ : Fin n₁) (j₀ : Fin n₂) (μ₁ : ℝ) :
    (Matrix.single i₀ j₀ (1 : ℝ)).HasJointCoherence 1 μ₁ ↔
      Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)) ≤ μ₁ := by
  have hpos : 0 < Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)) := Real.sqrt_pos.mpr
    (mul_pos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt i₀.isLt))
      (Nat.cast_pos.mpr (Nat.zero_lt_of_lt j₀.isLt)))
  rw [(isPosCompactSVD_single_one i₀ j₀).hasJointCoherence_iff]
  refine ⟨fun ⟨_, hUV⟩ ↦ ?_, fun hle ↦ ⟨hpos.le.trans hle, fun i j ↦ ?_⟩⟩
  · have h0 := hUV i₀ j₀
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.univ_unique,
      Finset.sum_singleton, ↓reduceIte, mul_one, abs_one, Nat.cast_one, one_div,
      Real.sqrt_inv] at h0
    simpa only [one_mul] using (le_mul_inv_iff₀ hpos).mp h0
  · by_cases h : i = i₀ ∧ j = j₀
    · rcases h with ⟨rfl, rfl⟩
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.univ_unique,
        Finset.sum_singleton, ↓reduceIte, mul_one, abs_one, Nat.cast_one, one_div, Real.sqrt_inv]
      exact (le_mul_inv_iff₀ hpos).mpr (by simpa only [one_mul] using hle)
    · have hzero : (if i = i₀ then (1 : ℝ) else 0) * (if j = j₀ then 1 else 0) = 0 := by
        by_cases hi : i = i₀
        · subst hi; simp [show j ≠ j₀ from fun hj ↦ h ⟨rfl, hj⟩]
        · simp [hi]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.univ_unique,
        Finset.sum_singleton, hzero, abs_zero]
      exact mul_nonneg (hpos.le.trans hle) (Real.sqrt_nonneg _)

end Coherence

/-! ### 2. Uniform Entry Sampling, Stiefel Haar Probability Measure, and Measurability -/

section Ensembles

/-- The set of observation masks `Ω : Finset (Fin n₁ × Fin n₂)` of fixed cardinality `m`. -/
def uniformSampleSet (n₁ n₂ m : ℕ) : Set (Finset (Fin n₁ × Fin n₂)) := {Ω | Ω.card = m}

theorem uniformSampleSet_def (n₁ n₂ m : ℕ) : uniformSampleSet n₁ n₂ m = {Ω | Ω.card = m} := rfl

@[simp, grind =] theorem mem_uniformSampleSet_iff {n₁ n₂ m : ℕ} {Ω : Finset (Fin n₁ × Fin n₂)} :
    Ω ∈ uniformSampleSet n₁ n₂ m ↔ Ω.card = m := Iff.rfl

/-- Coercion of `Finset.univ.powersetCard m` equals `Matrix.uniformSampleSet n₁ n₂ m`. -/
@[simp, grind =] theorem coe_powersetCard_univ_eq_uniformSampleSet (n₁ n₂ m : ℕ) :
    ((Finset.univ.powersetCard m : Finset (Finset (Fin n₁ × Fin n₂))) :
      Set (Finset (Fin n₁ × Fin n₂))) = uniformSampleSet n₁ n₂ m := by
  ext Ω; simp [uniformSampleSet]

/-- Uniform probability measure on subsets of `Fin n₁ × Fin n₂` of fixed cardinality `m`. -/
noncomputable def uniformSampleMeasure (n₁ n₂ m : ℕ) : Measure (Finset (Fin n₁ × Fin n₂)) :=
  ProbabilityTheory.uniformOn (uniformSampleSet n₁ n₂ m)

theorem uniformSampleMeasure_def (n₁ n₂ m : ℕ) :
    uniformSampleMeasure n₁ n₂ m = ProbabilityTheory.uniformOn (uniformSampleSet n₁ n₂ m) := rfl

private lemma uniformSampleSet_nonempty {n₁ n₂ m : ℕ} (hm : m ≤ n₁ * n₂) :
    (uniformSampleSet n₁ n₂ m).Nonempty := by
  rw [← coe_powersetCard_univ_eq_uniformSampleSet, Finset.coe_nonempty, ← Finset.card_pos,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  exact Nat.choose_pos hm

/-- Whenever `m ≤ n₁ * n₂`, `Matrix.uniformSampleMeasure n₁ n₂ m` is a probability measure. -/
theorem isProbabilityMeasure_uniformSampleMeasure {n₁ n₂ m : ℕ} (hm : m ≤ n₁ * n₂) :
    IsProbabilityMeasure (uniformSampleMeasure n₁ n₂ m) :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _) (uniformSampleSet_nonempty hm)

/-- Whenever `m ≤ n₁ * n₂`, `Matrix.uniformSampleMeasure n₁ n₂ m` assigns mass `1` to
`Matrix.uniformSampleSet n₁ n₂ m`. -/
theorem uniformSampleMeasure_self {n₁ n₂ m : ℕ} (hm : m ≤ n₁ * n₂) :
    uniformSampleMeasure n₁ n₂ m (uniformSampleSet n₁ n₂ m) = 1 :=
  ProbabilityTheory.uniformOn_self (Set.toFinite _) (uniformSampleSet_nonempty hm)

private lemma card_powersetCard_filter_mem {n₁ n₂ k : ℕ} (p : Fin n₁ × Fin n₂) :
    ((Finset.univ.powersetCard (k + 1)).filter (fun Ω : Finset (Fin n₁ × Fin n₂) ↦ p ∈ Ω)).card =
      (n₁ * n₂ - 1).choose k := by
  have hbij : ((Finset.univ.powersetCard (k + 1)).filter (fun Ω ↦ p ∈ Ω)).card =
      ((Finset.univ.erase p).powersetCard k).card := by
    refine Finset.card_bij (fun Ω _ ↦ Ω.erase p) ?_ ?_ ?_
    · intro Ω hΩ; rcases Finset.mem_filter.mp hΩ with ⟨hpow, hp⟩
      rw [Finset.mem_powersetCard] at hpow ⊢
      exact ⟨fun q hq ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq).1, Finset.mem_univ q⟩,
        by rw [Finset.card_erase_of_mem hp, hpow.2]; omega⟩
    · intro Ω₁ h₁ Ω₂ h₂ heq
      rw [← Finset.insert_erase (Finset.mem_filter.mp h₁).2, heq,
        Finset.insert_erase (Finset.mem_filter.mp h₂).2]
    · intro Δ hΔ; rcases Finset.mem_powersetCard.mp hΔ with ⟨hsub, hcard⟩
      have hpΔ : p ∉ Δ := fun hp ↦ (Finset.mem_erase.mp (hsub hp)).1 rfl
      exact ⟨insert p Δ, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hpΔ, hcard]⟩,
        Finset.mem_insert_self p Δ⟩, Finset.erase_insert hpΔ⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ p),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Exact single-entry inclusion marginal under uniform fixed-size sampling (`m ≤ n₁ * n₂`). -/
theorem uniformSampleMeasure_real_mem {n₁ n₂ m : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hm : m ≤ n₁ * n₂) (p : Fin n₁ × Fin n₂) :
    (uniformSampleMeasure n₁ n₂ m).real {Ω | p ∈ Ω} = (m : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ)) := by
  let S : Finset (Finset (Fin n₁ × Fin n₂)) := Finset.univ.powersetCard m
  let T : Finset (Finset (Fin n₁ × Fin n₂)) := Finset.univ.filter fun Ω ↦ p ∈ Ω
  have hS_card : S.card = (n₁ * n₂).choose m := by simp [S, Finset.card_powersetCard]
  have hchoose_pos : 0 < ((n₁ * n₂).choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hmeas : uniformSampleMeasure n₁ n₂ m {Ω | p ∈ Ω} =
      ((S ∩ T).card : ℝ≥0∞) / (S.card : ℝ≥0∞) := by
    rw [uniformSampleMeasure_def, ← coe_powersetCard_univ_eq_uniformSampleSet,
      ← show (T : Set (Finset (Fin n₁ × Fin n₂))) = {Ω | p ∈ Ω} by ext Ω; simp [T]]
    exact ProbabilityTheory.uniformOn_apply_finset (s := S) (t := T)
  rw [Measure.real, hmeas, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    hS_card, show S ∩ T = S.filter (fun Ω ↦ p ∈ Ω) by ext Ω; simp [S, T]]
  rcases m with _ | k
  · rw [show S.filter (fun Ω ↦ p ∈ Ω) = ∅ by
      ext Ω; simp only [S, Finset.mem_filter, Finset.mem_powersetCard, Finset.card_eq_zero,
        Finset.notMem_empty, iff_false, not_and]
      rintro ⟨_, rfl⟩ hp; exact Finset.notMem_empty p hp]
    simp
  · rw [card_powersetCard_filter_mem p]
    have hident : (n₁ * n₂) * (n₁ * n₂ - 1).choose k = (n₁ * n₂).choose (k + 1) * (k + 1) := by
      simpa [Nat.sub_add_cancel (Nat.mul_le_mul hn₁ hn₂)] using
        Nat.add_one_mul_choose_eq (n₁ * n₂ - 1) k
    have hreal : ((n₁ : ℝ) * (n₂ : ℝ)) * (((n₁ * n₂ - 1).choose k : ℕ) : ℝ) =
        (((n₁ * n₂).choose (k + 1) : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hident
    rw [div_eq_div_iff hchoose_pos.ne'
      (mul_pos (Nat.cast_pos.mpr hn₁) (Nat.cast_pos.mpr hn₂)).ne']; linarith

/-- Exact single-entry non-inclusion marginal under uniform fixed-size sampling (`m ≤ n₁ * n₂`). -/
theorem uniformSampleMeasure_real_notMem {n₁ n₂ m : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hm : m ≤ n₁ * n₂) (p : Fin n₁ × Fin n₂) :
    (uniformSampleMeasure n₁ n₂ m).real {Ω | p ∉ Ω} = 1 - (m : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ)) := by
  let _ := isProbabilityMeasure_uniformSampleMeasure hm
  change (uniformSampleMeasure n₁ n₂ m).real {Ω | p ∈ Ω}ᶜ = _
  rw [Measure.real, measure_compl (measurableSet_mem_finset p) (measure_ne_top _ _), measure_univ,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one, ← Measure.real,
    uniformSampleMeasure_real_mem hn₁ hn₂ hm p]

/-- Normalized Haar probability measure on the compact real orthogonal group `O(N)`. -/
noncomputable def orthogonalHaarProb (N : ℕ) : Measure (Matrix.orthogonalGroup (Fin N) ℝ) :=
  (TauCeti.orthogonalGroupMeasure N Set.univ)⁻¹ • TauCeti.orthogonalGroupMeasure N

theorem orthogonalHaarProb_def (N : ℕ) : orthogonalHaarProb N =
    (TauCeti.orthogonalGroupMeasure N Set.univ)⁻¹ • TauCeti.orthogonalGroupMeasure N := rfl

@[simp, grind =] theorem orthogonalHaarProb_apply (N : ℕ)
    (S : Set (Matrix.orthogonalGroup (Fin N) ℝ)) : orthogonalHaarProb N S =
      (TauCeti.orthogonalGroupMeasure N Set.univ)⁻¹ * TauCeti.orthogonalGroupMeasure N S := rfl

/-- `Matrix.orthogonalHaarProb N` is a probability measure for every `N : ℕ`. -/
instance instIsProbabilityMeasureOrthogonalHaarProb (N : ℕ) :
    IsProbabilityMeasure (orthogonalHaarProb N) where
  measure_univ := by
    rw [orthogonalHaarProb_apply]; refine ENNReal.inv_mul_cancel (fun h0 ↦ ?_) (measure_ne_top _ _)
    have hpos := TauCeti.orthogonalGroupVolume_pos N
    rw [TauCeti.orthogonalGroupVolume_def, Measure.real, h0, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos

/-- `Matrix.orthogonalHaarProb N` is left-multiplication invariant on `O(N)` for every `N : ℕ`. -/
instance instIsMulLeftInvariantOrthogonalHaarProb (N : ℕ) :
    (orthogonalHaarProb N).IsMulLeftInvariant := by rw [orthogonalHaarProb_def]; infer_instance

/-- Restriction map extracting the leading `r` columns of an orthogonal matrix in `O(N)`. -/
def stiefelProj {N r : ℕ} (hr : r ≤ N) (g : Matrix.orthogonalGroup (Fin N) ℝ) :
    Matrix (Fin N) (Fin r) ℝ :=
  Matrix.of fun i k ↦ (g : Matrix (Fin N) (Fin N) ℝ) i (Fin.castLE hr k)

theorem stiefelProj_def {N r : ℕ} (hr : r ≤ N) (g : Matrix.orthogonalGroup (Fin N) ℝ) :
    stiefelProj hr g = Matrix.of fun i k ↦ (g : Matrix (Fin N) (Fin N) ℝ) i (Fin.castLE hr k) := rfl

@[simp, grind =] theorem stiefelProj_apply {N r : ℕ} (hr : r ≤ N)
    (g : Matrix.orthogonalGroup (Fin N) ℝ) (i : Fin N) (k : Fin r) :
    stiefelProj hr g i k = (g : Matrix (Fin N) (Fin N) ℝ) i (Fin.castLE hr k) := rfl

/-- Continuity of `Matrix.stiefelProj`. -/
@[fun_prop] theorem continuous_stiefelProj {N r : ℕ} (hr : r ≤ N) : Continuous (stiefelProj hr) :=
  continuous_matrix fun i k ↦
    (continuous_apply (Fin.castLE hr k)).comp ((continuous_apply i).comp continuous_subtypeVal)

/-- Borel measurability of `Matrix.stiefelProj`. -/
@[fun_prop] theorem measurable_stiefelProj {N r : ℕ} (hr : r ≤ N) : Measurable (stiefelProj hr) :=
  (continuous_stiefelProj hr).measurable

/-- Every projected frame `stiefelProj hr g` has orthonormal columns (`Uᵀ * U = 1`). -/
@[simp, grind =] theorem transpose_stiefelProj_mul_self {N r : ℕ} (hr : r ≤ N)
    (g : Matrix.orthogonalGroup (Fin N) ℝ) : (stiefelProj hr g)ᵀ * stiefelProj hr g = 1 := by
  have hg := (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp g.property
  ext k₁ k₂; have h12 := congrFun (congrFun hg (Fin.castLE hr k₁)) (Fin.castLE hr k₂)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, stiefelProj_apply, Matrix.one_apply]
    at h12 ⊢
  simpa only [(Fin.castLE_injective hr).eq_iff] using h12

/-- Left `O(N)`-equivariance of `Matrix.stiefelProj`. -/
@[simp, grind =] theorem stiefelProj_mul {N r : ℕ} (hr : r ≤ N)
    (Q g : Matrix.orthogonalGroup (Fin N) ℝ) :
    stiefelProj hr (Q * g) = (Q : Matrix (Fin N) (Fin N) ℝ) * stiefelProj hr g := by
  ext i k; simp [Matrix.mul_apply]

/-- Stiefel Haar probability measure on `Matrix (Fin N) (Fin r) ℝ` (`r ≤ N`). -/
noncomputable def stiefelHaarProb (N r : ℕ) (hr : r ≤ N) : Measure (Matrix (Fin N) (Fin r) ℝ) :=
  (orthogonalHaarProb N).map (stiefelProj hr)

theorem stiefelHaarProb_def (N r : ℕ) (hr : r ≤ N) :
    stiefelHaarProb N r hr = (orthogonalHaarProb N).map (stiefelProj hr) := rfl

/-- `Matrix.stiefelHaarProb N r hr` is a Borel probability measure on `Matrix (Fin N) (Fin r) ℝ`. -/
instance instIsProbabilityMeasureStiefelHaarProb (N r : ℕ) (hr : r ≤ N) :
    IsProbabilityMeasure (stiefelHaarProb N r hr) where
  measure_univ := by
    rw [stiefelHaarProb_def, Measure.map_apply (measurable_stiefelProj hr) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

/-- `Matrix.stiefelHaarProb N r hr` is supported on the Stiefel manifold `{U | Uᵀ * U = 1}`. -/
theorem stiefelHaarProb_orthonormalCols (N r : ℕ) (hr : r ≤ N) :
    stiefelHaarProb N r hr {U | Uᵀ * U = 1} = 1 := by
  have hm : MeasurableSet {U : Matrix (Fin N) (Fin r) ℝ | Uᵀ * U = 1} :=
    (isClosed_eq ((Continuous.matrix_transpose continuous_id).matrix_mul continuous_id)
      continuous_const).measurableSet
  rw [stiefelHaarProb_def, Measure.map_apply (measurable_stiefelProj hr) hm,
    show stiefelProj hr ⁻¹' {U : Matrix (Fin N) (Fin r) ℝ | Uᵀ * U = 1} = Set.univ by ext g; simp,
    measure_univ]

/-- Left `O(N)`-invariance of `Matrix.stiefelHaarProb N r hr`. -/
theorem map_mul_left_stiefelHaarProb {N r : ℕ} (hr : r ≤ N)
    (Q : Matrix.orthogonalGroup (Fin N) ℝ) :
    (stiefelHaarProb N r hr).map (fun U ↦ (Q : Matrix (Fin N) (Fin N) ℝ) * U) =
      stiefelHaarProb N r hr := by
  have hmeas_mul : Measurable (fun U : Matrix (Fin N) (Fin r) ℝ ↦
      (Q : Matrix (Fin N) (Fin N) ℝ) * U) := (continuous_const.matrix_mul continuous_id).measurable
  rw [stiefelHaarProb_def, Measure.map_map hmeas_mul (measurable_stiefelProj hr),
    show (fun U ↦ (Q : Matrix (Fin N) (Fin N) ℝ) * U) ∘ stiefelProj hr =
      stiefelProj hr ∘ (fun g ↦ Q * g) from funext fun g ↦ (stiefelProj_mul hr Q g).symm,
    ← Measure.map_map (measurable_stiefelProj hr) (measurable_const_mul Q),
    map_mul_left_eq_self (orthogonalHaarProb N) Q]

/-- Joint product law on `(U, V, Ω)` for the Candès–Recht Random Orthogonal Model. -/
noncomputable def randomOrthogonalMeasure (n₁ n₂ r m : ℕ) (hr₁ : r ≤ n₁) (hr₂ : r ≤ n₂) :
    Measure (Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ × Finset (Fin n₁ × Fin n₂)) :=
  (stiefelHaarProb n₁ r hr₁).prod ((stiefelHaarProb n₂ r hr₂).prod (uniformSampleMeasure n₁ n₂ m))

theorem randomOrthogonalMeasure_def (n₁ n₂ r m : ℕ) (hr₁ : r ≤ n₁) (hr₂ : r ≤ n₂) :
    randomOrthogonalMeasure n₁ n₂ r m hr₁ hr₂ = (stiefelHaarProb n₁ r hr₁).prod
      ((stiefelHaarProb n₂ r hr₂).prod (uniformSampleMeasure n₁ n₂ m)) := rfl

/-- Whenever `m ≤ n₁ * n₂`, `Matrix.randomOrthogonalMeasure` is a probability measure. -/
theorem isProbabilityMeasure_randomOrthogonalMeasure {n₁ n₂ r m : ℕ}
    (hr₁ : r ≤ n₁) (hr₂ : r ≤ n₂) (hm : m ≤ n₁ * n₂) :
    IsProbabilityMeasure (randomOrthogonalMeasure n₁ n₂ r m hr₁ hr₂) := by
  let _ := isProbabilityMeasure_uniformSampleMeasure hm
  rw [randomOrthogonalMeasure_def]; infer_instance

/-- Under independent Stiefel Haar frames `(U, V)` and `∀ k, 0 < σ k`, `U * diagonal σ * Vᵀ` has
rank `r` with probability `1`. -/
theorem stiefelHaarProb_prod_rank_eq {n₁ n₂ r : ℕ} (hr₁ : r ≤ n₁) (hr₂ : r ≤ n₂)
    {σ : Fin r → ℝ} (hσ : ∀ k, 0 < σ k) :
    ((stiefelHaarProb n₁ r hr₁).prod (stiefelHaarProb n₂ r hr₂))
      {p : Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ |
        (p.1 * Matrix.diagonal σ * p.2ᵀ).rank = r} = 1 := by
  refine le_antisymm prob_le_one ?_
  calc 1 = ((stiefelHaarProb n₁ r hr₁).prod (stiefelHaarProb n₂ r hr₂))
          ({U | Uᵀ * U = 1} ×ˢ {V | Vᵀ * V = 1}) := by
          rw [Measure.prod_prod, stiefelHaarProb_orthonormalCols, stiefelHaarProb_orthonormalCols,
            mul_one]
    _ ≤ _ := measure_mono fun p ⟨hU, hV⟩ ↦ IsPosCompactSVD.rank_eq ⟨hU, hV, hσ, rfl⟩

open scoped Matrix.Norms.Frobenius in
private lemma uniqueNuclearCompletionMinimizer_iff_forall_nat {n₁ n₂ : ℕ}
    (Ω : Set (Fin n₁ × Fin n₂)) (M : Matrix (Fin n₁) (Fin n₂) ℝ) :
    (∀ X, IsNuclearCompletionMinimizer Ω M X ↔ X = M) ↔
      ∀ k : ℕ, ∀ H : Matrix (Fin n₁) (Fin n₂) ℝ,
        ((∀ i j, (i, j) ∈ Ω → H i j = 0) ∧ ‖H‖ = ((k : ℝ) + 1)⁻¹) →
          Matrix.nuclearNorm M < Matrix.nuclearNorm (M + H) := by
  refine ⟨fun huniq k H ⟨hHΩ, hHnorm⟩ ↦ ?_, fun hsphere ↦ ?_⟩
  · have hH_ne : H ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hHnorm
      exact (inv_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 1)).ne hHnorm
    have hM_min : IsNuclearCompletionMinimizer Ω M M := (huniq M).mpr rfl
    have hMH_agree : AgreesOnMask Ω (M + H) M := fun i j hij ↦ by simp [hHΩ i j hij]
    refine lt_of_le_of_ne (hM_min.2 (M + H) hMH_agree) fun heq ↦ hH_ne ?_
    simpa using (huniq (M + H)).mp ⟨hMH_agree, fun Y hY ↦ heq.symm.trans_le (hM_min.2 Y hY)⟩
  · have hstrict (H : Matrix (Fin n₁) (Fin n₂) ℝ) (hHΩ : ∀ i j, (i, j) ∈ Ω → H i j = 0)
        (hH_ne : H ≠ 0) : Matrix.nuclearNorm M < Matrix.nuclearNorm (M + H) := by
      have hR : 0 < ‖H‖ := norm_pos_iff.mpr hH_ne
      let k : ℕ := ⌈‖H‖⁻¹⌉₊; have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      let t : ℝ := ((k : ℝ) + 1)⁻¹ / ‖H‖
      have ht_pos : 0 < t := div_pos (inv_pos.mpr hk_pos) hR
      have ht_le : t ≤ 1 := (div_le_one hR).mpr
        ((inv_le_comm₀ hk_pos hR).mpr ((Nat.le_ceil ‖H‖⁻¹).trans (by linarith)))
      have hHk : Matrix.nuclearNorm M < Matrix.nuclearNorm (M + t • H) :=
        hsphere k (t • H) ⟨fun i j hij ↦ by simp [hHΩ i j hij],
          by rw [norm_smul, Real.norm_of_nonneg ht_pos.le, div_mul_cancel₀ _ hR.ne']⟩
      have hconv : Matrix.nuclearNorm (M + t • H) ≤
          (1 - t) * Matrix.nuclearNorm M + t * Matrix.nuclearNorm (M + H) := by
        rw [show M + t • H = (1 - t) • M + t • (M + H) by module]
        refine (Matrix.nuclearNorm_add_le _ _).trans_eq ?_
        rw [Matrix.nuclearNorm_smul, Matrix.nuclearNorm_smul,
          abs_of_nonneg (sub_nonneg.mpr ht_le), abs_of_pos ht_pos]
      linarith [(mul_pos_iff_of_pos_left ht_pos).mp
        (by linarith : 0 < t * (Matrix.nuclearNorm (M + H) - Matrix.nuclearNorm M))]
    have hM_min : IsNuclearCompletionMinimizer Ω M M := ⟨agreesOnMask_refl Ω M, fun Y hY ↦ by
      by_cases hYM : Y - M = 0
      · rw [sub_eq_zero.mp hYM]
      · have hlt := hstrict (Y - M) (fun i j hij ↦ sub_eq_zero.mpr (hY i j hij)) hYM
        rw [add_sub_cancel] at hlt; exact hlt.le⟩
    intro X; refine ⟨fun hX ↦ ?_, fun hEq ↦ hEq ▸ hM_min⟩; by_contra hne
    have hlt := hstrict (X - M) (fun i j hij ↦ sub_eq_zero.mpr (hX.1 i j hij))
      (sub_ne_zero.mpr hne)
    rw [add_sub_cancel] at hlt; exact not_lt_of_ge (hX.2 M (agreesOnMask_refl Ω M)) hlt

open scoped Matrix.Norms.Frobenius in
/-- For any observation mask `Ω : Set (Fin n₁ × Fin n₂)`, the locus of matrices `M` uniquely
recovered by nuclear-norm minimization on `Ω` is Borel measurable (`G_δ`). -/
theorem measurableSet_uniqueNuclearCompletionMinimizer {n₁ n₂ : ℕ}
    (Ω : Set (Fin n₁ × Fin n₂)) :
    MeasurableSet {M : Matrix (Fin n₁) (Fin n₂) ℝ |
      ∀ X, IsNuclearCompletionMinimizer Ω M X ↔ X = M} := by
  have heq : {M : Matrix (Fin n₁) (Fin n₂) ℝ | ∀ X, IsNuclearCompletionMinimizer Ω M X ↔ X = M} =
      ⋂ k : ℕ, {M | ∀ H : Matrix (Fin n₁) (Fin n₂) ℝ,
        ((∀ i j, (i, j) ∈ Ω → H i j = 0) ∧ ‖H‖ = ((k : ℝ) + 1)⁻¹) →
          Matrix.nuclearNorm M < Matrix.nuclearNorm (M + H)} := by
    ext M; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact uniqueNuclearCompletionMinimizer_iff_forall_nat Ω M
  rw [heq]; refine MeasurableSet.iInter fun k ↦ IsOpen.measurableSet ?_
  let Ck : Set (Matrix (Fin n₁) (Fin n₂) ℝ) :=
    Metric.sphere 0 (((k : ℝ) + 1)⁻¹) ∩ {H | ∀ i j, (i, j) ∈ Ω → H i j = 0}
  have hCk_compact : IsCompact Ck := (isCompact_sphere 0 _).inter_right (by
    rw [show {H : Matrix (Fin n₁) (Fin n₂) ℝ | ∀ i j, (i, j) ∈ Ω → H i j = 0} =
      ⋂ i : Fin n₁, ⋂ j : Fin n₂, ⋂ (_ : (i, j) ∈ Ω), {H | H i j = 0} by ext H; simp]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_eq ((continuous_apply j).comp (continuous_apply i)) continuous_const)
  refine isOpen_iff_mem_nhds.mpr fun M₀ hM₀ ↦ ?_
  rcases Ck.eq_empty_or_nonempty with hCk_empty | hCk_ne
  · refine Filter.univ_mem' fun M H hH ↦ False.elim ?_
    have hmem : H ∈ Ck := ⟨by simp [hH.2], hH.1⟩
    rwa [hCk_empty] at hmem
  · obtain ⟨H₀, hH₀_mem, hH₀_min⟩ := hCk_compact.exists_isMinOn hCk_ne
      (f := fun H ↦ Matrix.nuclearNorm (M₀ + H) - Matrix.nuclearNorm M₀)
      (((Matrix.continuous_nuclearNorm.comp (continuous_const.add continuous_id)).sub
        continuous_const).continuousOn)
    let δ : ℝ := Matrix.nuclearNorm (M₀ + H₀) - Matrix.nuclearNorm M₀
    have hδ_pos : 0 < δ := sub_pos.mpr (hM₀ H₀ ⟨hH₀_mem.2, by simpa using hH₀_mem.1⟩)
    have hopen : IsOpen {M : Matrix (Fin n₁) (Fin n₂) ℝ | Matrix.nuclearNorm (M - M₀) < δ / 2} :=
      isOpen_lt (Matrix.continuous_nuclearNorm.comp (continuous_id.sub continuous_const))
        continuous_const
    refine Filter.mem_of_superset (hopen.mem_nhds (by simp [hδ_pos])) fun M hM H hH ↦ ?_
    have h1 := (abs_le.mp (Matrix.abs_nuclearNorm_sub_nuclearNorm_le M M₀)).2
    have h2 := (abs_le.mp (Matrix.abs_nuclearNorm_sub_nuclearNorm_le (M + H) (M₀ + H))).1
    rw [show M + H - (M₀ + H) = M - M₀ by abel] at h2
    linarith [show Matrix.nuclearNorm (M - M₀) < δ / 2 from hM,
      show δ ≤ Matrix.nuclearNorm (M₀ + H) - Matrix.nuclearNorm M₀ from
        hH₀_min ⟨by simp [hH.2], hH.1⟩]

/-- Borel measurability of the unique nuclear-norm completion recovery event on the Random
Orthogonal Model product space. -/
theorem measurableSet_randomOrthogonalRecoveryEvent {n₁ n₂ r : ℕ} (σ : Fin r → ℝ) :
    MeasurableSet
      {p : Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ × Finset (Fin n₁ × Fin n₂) |
        ∀ X, IsNuclearCompletionMinimizer (p.2.2 : Set (Fin n₁ × Fin n₂))
          (p.1 * Matrix.diagonal σ * p.2.1ᵀ) X ↔ X = p.1 * Matrix.diagonal σ * p.2.1ᵀ} := by
  let f : Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ × Finset (Fin n₁ × Fin n₂) →
      Matrix (Fin n₁) (Fin n₂) ℝ := fun p ↦ p.1 * Matrix.diagonal σ * p.2.1ᵀ
  have hmeas : Measurable f := Measurable.of_eval_matrix _ fun i j ↦ by
    simp only [f, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.measurable_sum _ fun k₁ _ ↦
      (Finset.measurable_sum _ fun k₂ _ ↦
        measurable_fst.eval_matrix.mul measurable_const).mul
          (measurable_fst.comp measurable_snd).eval_matrix
  rw [show {p | ∀ X, IsNuclearCompletionMinimizer (p.2.2 : Set _) (f p) X ↔ X = f p} =
      ⋃ Ω₀ : Finset (Fin n₁ × Fin n₂), ((fun p ↦ p.2.2) ⁻¹' {Ω₀}) ∩
        (f ⁻¹' {M | ∀ X, IsNuclearCompletionMinimizer (Ω₀ : Set _) M X ↔ X = M}) by ext p; simp]
  exact MeasurableSet.iUnion fun Ω₀ ↦
    ((measurable_snd.comp measurable_snd) (measurableSet_singleton Ω₀)).inter
      (hmeas (measurableSet_uniqueNuclearCompletionMinimizer _))

end Ensembles

/-! ### 3. Deterministic Dual-Certificate Optimality and Strict Uniqueness -/

section DualCertificate

open scoped Matrix.Norms.L2Operator

/-- A dual certificate for nuclear-norm matrix completion of `(M, Ω)`: a subgradient
`G ∈ Matrix.nuclearNormSubdiff M` vanishing outside `Ω`. -/
def IsCompletionDualCert {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (Ω : Set (I × J)) (M G : Matrix I J ℝ) : Prop :=
  G ∈ Matrix.nuclearNormSubdiff M ∧ ∀ i j, (i, j) ∉ Ω → G i j = 0

theorem isCompletionDualCert_def {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (Ω : Set (I × J)) (M G : Matrix I J ℝ) : IsCompletionDualCert Ω M G ↔
      G ∈ Matrix.nuclearNormSubdiff M ∧ ∀ i j, (i, j) ∉ Ω → G i j = 0 := Iff.rfl

@[simp, grind =] theorem isCompletionDualCert_iff {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] (Ω : Set (I × J)) (M G : Matrix I J ℝ) : IsCompletionDualCert Ω M G ↔
      G ∈ Matrix.nuclearNormSubdiff M ∧ ∀ i j, (i, j) ∉ Ω → G i j = 0 := Iff.rfl

private lemma trace_transpose_mul_eq_zero_of_supp_of_vanish {I J : Type*} [Fintype I] [Fintype J]
    {Ω : Set (I × J)} {G H : Matrix I J ℝ}
    (hG : ∀ i j, (i, j) ∉ Ω → G i j = 0) (hH : ∀ i j, (i, j) ∈ Ω → H i j = 0) :
    (Gᵀ * H).trace = 0 := by
  rw [← Matrix.frobeniusBilin_eq_trace_transpose_mul, Matrix.frobeniusBilin_apply]
  exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
    by_cases hij : (i, j) ∈ Ω <;> simp [hij, hH, hG]

/-- Existence of a dual certificate `G` supported on `Ω` certifies global optimality of `M` for
nuclear-norm matrix completion on `(M, Ω)`. -/
theorem isNuclearCompletionMinimizer_of_dualCert
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    {Ω : Set (I × J)} {M G : Matrix I J ℝ} (hG : IsCompletionDualCert Ω M G) :
    IsNuclearCompletionMinimizer Ω M M :=
  ⟨agreesOnMask_refl Ω M, fun Y hY ↦ by
    linarith [Matrix.mem_nuclearNormSubdiff_iff.mp hG.1 Y,
      trace_transpose_mul_eq_zero_of_supp_of_vanish (H := Y - M) hG.2
        (fun i j hij ↦ sub_eq_zero.mpr (hY i j hij))]⟩

private lemma toEuclideanLin_mul_apply' {p q r : Type*} [Fintype q] [DecidableEq q]
    [Fintype r] [DecidableEq r] (A : Matrix p q ℝ) (B : Matrix q r ℝ) (x : EuclideanSpace ℝ r) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul (q := 2) (r := 2), LinearMap.comp_apply]

private lemma norm_orth_proj_compl_le {P R : Type*} [Fintype P] [DecidableEq P]
    [Fintype R] [DecidableEq R] {U : Matrix P R ℝ} (hU : Uᵀ * U = 1)
    (x : EuclideanSpace ℝ P) : ‖((1 : Matrix P P ℝ) - U * Uᵀ).toEuclideanLin x‖ ≤ ‖x‖ := by
  let Q : Matrix P P ℝ := 1 - U * Uᵀ; let y := Q.toEuclideanLin x
  have hQ_symm : Qᵀ = Q := by simp [Q, Matrix.transpose_sub, Matrix.transpose_mul]
  have hQ_idem : Q * Q = Q := by
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul, sub_self, sub_zero]
  have hsq : ‖y‖ ^ 2 = inner ℝ x y := by
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, hQ_symm, ← toEuclideanLin_mul_apply' Q Q x,
      hQ_idem]
  nlinarith [real_inner_le_norm x y, norm_nonneg x, norm_nonneg y]

section StrictDual

variable {I J R : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype R] [DecidableEq R]

/-- Strict dual-certificate optimality: if `M = U * diagonal σ * Vᵀ` (`Uᵀ * U = 1`, `Vᵀ * V = 1`,
`∀ k, 0 < σ k`) admits `W` orthogonal to `U` and `V` with `‖W‖ < 1` such that `U * Vᵀ + W` is
supported on `Ω`, and sampling on `Ω` is injective on `T(M)`, then every feasible `X ≠ M` satisfies
`nuclearNorm M < nuclearNorm X`. -/
theorem nuclearNorm_lt_of_strictDualCert {Ω : Set (I × J)} {M X W : Matrix I J ℝ}
    {U : Matrix I R ℝ} {V : Matrix J R ℝ} {σ : R → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ k, 0 < σ k)
    (hM : M = U * Matrix.diagonal σ * Vᵀ)
    (hUW : Uᵀ * W = 0) (hWV : W * V = 0) (hW_norm : ‖W‖ < 1)
    (hsupp : ∀ i j, (i, j) ∉ Ω → (U * Vᵀ + W) i j = 0)
    (hinj : ∀ H : Matrix I J ℝ,
      (∀ i j, (i, j) ∈ Ω → H i j = 0) → (1 - U * Uᵀ) * H * (1 - V * Vᵀ) = 0 → H = 0)
    (hX : AgreesOnMask Ω X M) (hne : X ≠ M) : Matrix.nuclearNorm M < Matrix.nuclearNorm X := by
  let H : Matrix I J ℝ := X - M
  let QU : Matrix I I ℝ := 1 - U * Uᵀ; let QV : Matrix J J ℝ := 1 - V * Vᵀ
  let Hperp : Matrix I J ℝ := QU * H * QV
  have hH_vanish : ∀ i j, (i, j) ∈ Ω → H i j = 0 := fun i j hij ↦ sub_eq_zero.mpr (hX i j hij)
  have hHperp_pos : 0 < Matrix.nuclearNorm Hperp :=
    lt_of_le_of_ne (Matrix.nuclearNorm_nonneg Hperp) (Ne.symm (mt Matrix.nuclearNorm_eq_zero_iff.mp
      fun h0 ↦ sub_ne_zero.mpr hne (hinj H hH_vanish h0)))
  obtain ⟨W₀, hW₀_norm, hW₀_tr⟩ := Matrix.exists_polar_factor_trace_eq Hperp
  let W₁ : Matrix I J ℝ := QU * W₀ * QV
  have hQU_symm : QUᵀ = QU := by simp [QU, Matrix.transpose_sub, Matrix.transpose_mul]
  have hQV_symm : QVᵀ = QV := by simp [QV, Matrix.transpose_sub, Matrix.transpose_mul]
  have hUtQU : Uᵀ * QU = 0 := by
    simp only [QU, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hU, Matrix.one_mul, sub_self]
  have hQVV : QV * V = 0 := by
    simp only [QV, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hV, Matrix.mul_one, sub_self]
  have hWit₁ : Matrix.IsNuclearSubgradWitness U V W₁ := by
    rw [Matrix.isNuclearSubgradWitness_iff]
    refine ⟨by simp only [W₁, ← Matrix.mul_assoc, hUtQU, Matrix.zero_mul],
      by simp only [W₁, Matrix.mul_assoc, hQVV, Matrix.mul_zero], ?_⟩
    rw [Matrix.l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
    rw [one_mul, LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
      toEuclideanLin_mul_apply' (QU * W₀) QV y, toEuclideanLin_mul_apply' QU W₀]
    exact (norm_orth_proj_compl_le hU _).trans
      ((((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) W₀).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_right hW₀_norm (norm_nonneg _)).trans
          (by rw [one_mul]; exact norm_orth_proj_compl_le hV y)))
  have htr_proj (A : Matrix I J ℝ) : ((QU * A * QV)ᵀ * H).trace = (Aᵀ * Hperp).trace := by
    calc ((QU * A * QV)ᵀ * H).trace = (QV * (Aᵀ * QU * H)).trace := by
            simp only [Matrix.transpose_mul, hQU_symm, hQV_symm, Matrix.mul_assoc]
      _ = ((Aᵀ * QU * H) * QV).trace := Matrix.trace_mul_comm _ _
      _ = (Aᵀ * Hperp).trace := by simp only [Hperp, Matrix.mul_assoc]
  have hineq := Matrix.mem_nuclearNormSubdiff_iff.mp
    ((Matrix.mem_nuclearNormSubdiff_iff_exists_witness hU hV hσ hM).mpr ⟨W₁, rfl, hWit₁⟩) X
  have horth_tr : (((U * Vᵀ + W)ᵀ) * H).trace = 0 :=
    trace_transpose_mul_eq_zero_of_supp_of_vanish hsupp hH_vanish
  have hW_proj : QU * W * QV = W := by
    have h1 : QU * W = W := by
      simp only [QU, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hUW, Matrix.mul_zero,
        sub_zero]
    rw [h1]; simp only [QV, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hWV,
      Matrix.zero_mul, sub_zero]
  rw [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add] at hineq horth_tr
  rw [htr_proj W₀, hW₀_tr] at hineq; rw [← hW_proj, htr_proj W] at horth_tr
  linarith [mul_pos (sub_pos.mpr hW_norm) hHperp_pos,
    (le_abs_self (Wᵀ * Hperp).trace).trans
      (Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm W Hperp)]

/-- Strict dual-certificate uniqueness: under the hypotheses of `nuclearNorm_lt_of_strictDualCert`,
`M` is the unique nuclear-norm completion minimizer for `(M, Ω)`. -/
theorem isNuclearCompletionMinimizer_iff_eq_of_strictDualCert {Ω : Set (I × J)}
    {M X W : Matrix I J ℝ} {U : Matrix I R ℝ} {V : Matrix J R ℝ} {σ : R → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ k, 0 < σ k)
    (hM : M = U * Matrix.diagonal σ * Vᵀ)
    (hUW : Uᵀ * W = 0) (hWV : W * V = 0) (hW_norm : ‖W‖ < 1)
    (hsupp : ∀ i j, (i, j) ∉ Ω → (U * Vᵀ + W) i j = 0)
    (hinj : ∀ H : Matrix I J ℝ,
      (∀ i j, (i, j) ∈ Ω → H i j = 0) → (1 - U * Uᵀ) * H * (1 - V * Vᵀ) = 0 → H = 0) :
    IsNuclearCompletionMinimizer Ω M X ↔ X = M :=
  ⟨fun hmin ↦ by
    by_contra hne; exact not_lt_of_ge (hmin.2 M (agreesOnMask_refl Ω M))
      (nuclearNorm_lt_of_strictDualCert hU hV hσ hM hUW hWV hW_norm hsupp hinj hmin.1 hne),
   by rintro rfl; exact isNuclearCompletionMinimizer_of_dualCert
        ⟨(Matrix.mem_nuclearNormSubdiff_iff_exists_witness hU hV hσ hM).mpr
          ⟨W, rfl, (Matrix.isNuclearSubgradWitness_iff U V W).mpr ⟨hUW, hWV, hW_norm.le⟩⟩, hsupp⟩⟩

end StrictDual

end DualCertificate

/-! ### 4. Base Cases (under standard Lean axioms), Hypothesis-Sharpness Counterexamples, and
  Witnesses -/

section BaseCasesAndSharpness

/-- Rank-zero base case: for every observation mask `Ω`, `0` is the unique nuclear-norm
completion minimizer for `(0, Ω)`. -/
theorem isNuclearCompletionMinimizer_zero_iff
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] {Ω : Set (I × J)} {X : Matrix I J ℝ} :
    IsNuclearCompletionMinimizer Ω 0 X ↔ X = 0 :=
  ⟨fun h ↦ Matrix.nuclearNorm_eq_zero_iff.mp (le_antisymm
    (by simpa using h.2 0 (agreesOnMask_refl Ω 0)) (Matrix.nuclearNorm_nonneg X)),
   by rintro rfl; exact ⟨agreesOnMask_refl Ω 0, fun Y _ ↦ by
        rw [Matrix.nuclearNorm_zero]; exact Matrix.nuclearNorm_nonneg Y⟩⟩

/-- Under `uniformSampleMeasure n₁ n₂ m` (`m ≤ n₁ * n₂`), unique nuclear-norm completion of `0`
holds with probability `1`. -/
theorem uniformSampleMeasure_real_unique_zero {n₁ n₂ m : ℕ} (hm : m ≤ n₁ * n₂) :
    (uniformSampleMeasure n₁ n₂ m).real
      {Ω : Finset (Fin n₁ × Fin n₂) |
        ∀ X, IsNuclearCompletionMinimizer (Ω : Set (Fin n₁ × Fin n₂)) 0 X ↔ X = 0} = 1 := by
  let _ := isProbabilityMeasure_uniformSampleMeasure hm
  rw [Set.eq_univ_of_forall (s := {Ω : Finset (Fin n₁ × Fin n₂) |
      ∀ X, IsNuclearCompletionMinimizer (Ω : Set (Fin n₁ × Fin n₂)) 0 X ↔ X = 0})
      fun _ _ ↦ isNuclearCompletionMinimizer_zero_iff,
    Measure.real, measure_univ, ENNReal.toReal_one]

/-- In the Random Orthogonal Model at rank `r = 0` (`m ≤ n₁ * n₂`), unique nuclear-norm completion
holds with probability `1`. -/
theorem randomOrthogonalMeasure_real_unique_zero {n₁ n₂ m : ℕ} (hm : m ≤ n₁ * n₂)
    (σ : Fin 0 → ℝ) :
    (randomOrthogonalMeasure n₁ n₂ 0 m (Nat.zero_le n₁) (Nat.zero_le n₂)).real
      {p | ∀ X, IsNuclearCompletionMinimizer (p.2.2 : Set (Fin n₁ × Fin n₂))
        (p.1 * Matrix.diagonal σ * p.2.1ᵀ) X ↔ X = p.1 * Matrix.diagonal σ * p.2.1ᵀ} = 1 := by
  let _ := isProbabilityMeasure_randomOrthogonalMeasure (Nat.zero_le n₁) (Nat.zero_le n₂) hm
  have hzero (U : Matrix (Fin n₁) (Fin 0) ℝ) (V : Matrix (Fin n₂) (Fin 0) ℝ) :
      U * Matrix.diagonal σ * Vᵀ = 0 := by ext i j; simp [Matrix.mul_apply]
  have huniv : {p : Matrix (Fin n₁) (Fin 0) ℝ × Matrix (Fin n₂) (Fin 0) ℝ ×
      Finset (Fin n₁ × Fin n₂) | ∀ X, IsNuclearCompletionMinimizer (p.2.2 : Set _)
        (p.1 * Matrix.diagonal σ * p.2.1ᵀ) X ↔ X = p.1 * Matrix.diagonal σ * p.2.1ᵀ} = Set.univ :=
    Set.eq_univ_of_forall fun p X ↦ by rw [hzero]; exact isNuclearCompletionMinimizer_zero_iff
  rw [huniv, Measure.real, measure_univ, ENNReal.toReal_one]

/-- Full-observation base case (`m = n₁ * n₂`): for every matrix `M : Matrix (Fin n₁) (Fin n₂) ℝ`,
unique nuclear-norm recovery holds with probability `1` under
`uniformSampleMeasure n₁ n₂ (n₁ * n₂)`. -/
theorem uniformSampleMeasure_real_unique_full {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ) :
    (uniformSampleMeasure n₁ n₂ (n₁ * n₂)).real
      {Ω : Finset (Fin n₁ × Fin n₂) |
        ∀ X, IsNuclearCompletionMinimizer (Ω : Set (Fin n₁ × Fin n₂)) M X ↔ X = M} = 1 := by
  have hsub : uniformSampleSet n₁ n₂ (n₁ * n₂) ⊆
      {Ω : Finset (Fin n₁ × Fin n₂) |
        ∀ X, IsNuclearCompletionMinimizer (Ω : Set (Fin n₁ × Fin n₂)) M X ↔ X = M} := by
    intro Ω hΩ X
    obtain rfl : Ω = Finset.univ := Finset.eq_univ_of_card Ω (by simpa [Fintype.card_prod] using hΩ)
    exact ⟨fun h ↦ by ext i j; exact h.1 i j (by simp),
      by rintro rfl; exact ⟨agreesOnMask_refl _ X, fun Y hY ↦ by
          rw [show Y = X by ext i j; exact hY i j (by simp)]⟩⟩
  rw [Measure.real, uniformSampleMeasure_def, ProbabilityTheory.uniformOn_eq_one_of
    (Set.toFinite _) (uniformSampleSet_nonempty le_rfl) hsub, ENNReal.toReal_one]

/-- Every coordinate unit matrix `Matrix.single i₀ j₀ (1 : ℝ)` has rank `1`. -/
theorem rank_single_one {n₁ n₂ : ℕ} (i₀ : Fin n₁) (j₀ : Fin n₂) :
    (Matrix.single i₀ j₀ (1 : ℝ)).rank = 1 := (isPosCompactSVD_single_one i₀ j₀).rank_eq

/-- If `(i₀, j₀) ∉ Ω`, the unique nuclear-norm completion minimizer for
`(Matrix.single i₀ j₀ 1, Ω)` is `0`. -/
theorem isNuclearCompletionMinimizer_single_one_iff_of_notMem {n₁ n₂ : ℕ}
    {Ω : Set (Fin n₁ × Fin n₂)} {i₀ : Fin n₁} {j₀ : Fin n₂} (hnot : (i₀, j₀) ∉ Ω)
    {X : Matrix (Fin n₁) (Fin n₂) ℝ} :
    IsNuclearCompletionMinimizer Ω (Matrix.single i₀ j₀ (1 : ℝ)) X ↔ X = 0 := by
  have hagree (Y : Matrix (Fin n₁) (Fin n₂) ℝ) :
      AgreesOnMask Ω Y (Matrix.single i₀ j₀ (1 : ℝ)) ↔ AgreesOnMask Ω Y 0 := by
    refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ ?_⟩ <;>
      have hne : ¬ (i₀ = i ∧ j₀ = j) := fun ⟨rfl, rfl⟩ ↦ hnot hij <;>
      simpa [Matrix.single, hne] using h i j hij
  simp_rw [isNuclearCompletionMinimizer_def, hagree, ← isNuclearCompletionMinimizer_def,
    isNuclearCompletionMinimizer_zero_iff]

/-- If `(i₀, j₀) ∈ Ω`, the unique nuclear-norm completion minimizer for
`(Matrix.single i₀ j₀ 1, Ω)` is `Matrix.single i₀ j₀ 1`. -/
theorem isNuclearCompletionMinimizer_single_one_iff_of_mem {n₁ n₂ : ℕ}
    {Ω : Set (Fin n₁ × Fin n₂)} {i₀ : Fin n₁} {j₀ : Fin n₂} (hmem : (i₀, j₀) ∈ Ω)
    {X : Matrix (Fin n₁) (Fin n₂) ℝ} :
    IsNuclearCompletionMinimizer Ω (Matrix.single i₀ j₀ (1 : ℝ)) X ↔
      X = Matrix.single i₀ j₀ (1 : ℝ) := by
  let E : Matrix (Fin n₁) (Fin n₂) ℝ := Matrix.single i₀ j₀ (1 : ℝ)
  have hsvd := isPosCompactSVD_single_one i₀ j₀
  have hnnE : Matrix.nuclearNorm E = 1 := by
    rw [show E = _ from hsvd.2.2.2,
      Matrix.nuclearNorm_of_svd hsvd.1 hsvd.2.1 (fun _ ↦ zero_le_one)]; simp
  open scoped Matrix.Norms.Frobenius in
  have hsum_sq (Y : Matrix (Fin n₁) (Fin n₂) ℝ) :
      ∑ p : Fin n₁ × Fin n₂, Y p.1 p.2 ^ 2 = ‖Y‖ ^ 2 := by
    rw [← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_apply, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ sq _
  open scoped Matrix.Norms.Frobenius in
  refine ⟨fun ⟨hX_agree, hX_min⟩ ↦ ?_, by
    rintro rfl; refine ⟨agreesOnMask_refl Ω E, fun Y hY ↦ hnnE.trans_le ?_⟩
    have hY0 : Y i₀ j₀ = 1 := by simpa [E] using hY i₀ j₀ hmem
    have h1 : (1 : ℝ) ≤ ‖Y‖ ^ 2 := by
      rw [← hsum_sq Y, ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ (i₀, j₀)), hY0]
      nlinarith [Finset.sum_nonneg (s := Finset.univ.erase (i₀, j₀))
        (f := fun p : Fin n₁ × Fin n₂ ↦ Y p.1 p.2 ^ 2) fun _ _ ↦ sq_nonneg _]
    nlinarith [pow_le_pow_left₀ (norm_nonneg Y) (Matrix.frobenius_norm_le_nuclearNorm Y) 2,
      Matrix.nuclearNorm_nonneg Y]⟩
  open scoped Matrix.Norms.Frobenius in
  have hX0 : X i₀ j₀ = 1 := by simpa [E] using hX_agree i₀ j₀ hmem
  have hnnX : Matrix.nuclearNorm X ≤ 1 := hnnE ▸ hX_min E (agreesOnMask_refl Ω E)
  have hnorm_sq : ∑ p : Fin n₁ × Fin n₂, X p.1 p.2 ^ 2 ≤ 1 := by
    rw [hsum_sq X]; nlinarith [(Matrix.frobenius_norm_le_nuclearNorm X).trans hnnX, norm_nonneg X]
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ (i₀, j₀)), hX0, one_pow] at hnorm_sq
  have herase : ∑ p ∈ Finset.univ.erase (i₀, j₀), X p.1 p.2 ^ 2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  ext i j; by_cases hij : (i, j) = (i₀, j₀)
  · rcases Prod.mk.inj hij with ⟨rfl, rfl⟩; simpa [E] using hX0
  · have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp herase (i, j)
      (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩)
    simp [Matrix.single, show ¬ (i₀ = i ∧ j₀ = j) from fun ⟨rfl, rfl⟩ ↦ hij rfl,
      sq_eq_zero_iff.mp hsq0]

/-- For `E₀₀ = Matrix.single ⟨0, hn₁⟩ ⟨0, hn₂⟩ 1` and `m ≤ n₁ * n₂`, the probability that `E₀₀`
is a nuclear-norm completion minimizer under `uniformSampleMeasure n₁ n₂ m` equals
`m / (n₁ * n₂)`. -/
theorem uniformSampleMeasure_real_minimizer_single_one {n₁ n₂ m : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hm : m ≤ n₁ * n₂) :
    let E00 : Matrix (Fin n₁) (Fin n₂) ℝ := Matrix.single ⟨0, hn₁⟩ ⟨0, hn₂⟩ 1
    (uniformSampleMeasure n₁ n₂ m).real
      {Ω : Finset (Fin n₁ × Fin n₂) |
        IsNuclearCompletionMinimizer (Ω : Set (Fin n₁ × Fin n₂)) E00 E00} =
      (m : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ)) := by
  intro E00; let i₀ : Fin n₁ := ⟨0, hn₁⟩; let j₀ : Fin n₂ := ⟨0, hn₂⟩
  have hE_ne : E00 ≠ 0 := fun h0 ↦ by
    have := congrFun (congrFun h0 i₀) j₀; simp [E00, i₀, j₀] at this
  rw [show {Ω : Finset (Fin n₁ × Fin n₂) |
      IsNuclearCompletionMinimizer (Ω : Set _) E00 E00} = {Ω | (i₀, j₀) ∈ Ω} by
    ext Ω; simp only [Set.mem_ofPred_eq]; by_cases hmem : (i₀, j₀) ∈ Ω
    · exact iff_of_true ((isNuclearCompletionMinimizer_single_one_iff_of_mem
        (Ω := (Ω : Set _)) (i₀ := i₀) (j₀ := j₀) hmem).mpr rfl) hmem
    · exact iff_of_false (fun h ↦ hE_ne ((isNuclearCompletionMinimizer_single_one_iff_of_notMem
        (Ω := (Ω : Set _)) (i₀ := i₀) (j₀ := j₀) hmem).mp h)) hmem]
  exact uniformSampleMeasure_real_mem hn₁ hn₂ hm (i₀, j₀)

/-- For `E₀₀ = Matrix.single ⟨0, hn₁⟩ ⟨0, hn₂⟩ 1` and `m ≤ n₁ * n₂`, the probability of unique
nuclear-norm completion recovery under `uniformSampleMeasure n₁ n₂ m` equals `m / (n₁ * n₂)`. -/
theorem uniformSampleMeasure_real_unique_single_one {n₁ n₂ m : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hm : m ≤ n₁ * n₂) :
    let E00 : Matrix (Fin n₁) (Fin n₂) ℝ := Matrix.single ⟨0, hn₁⟩ ⟨0, hn₂⟩ 1
    (uniformSampleMeasure n₁ n₂ m).real
      {Ω : Finset (Fin n₁ × Fin n₂) |
        ∀ X, IsNuclearCompletionMinimizer (Ω : Set (Fin n₁ × Fin n₂)) E00 X ↔ X = E00} =
      (m : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ)) := by
  intro E00; let i₀ : Fin n₁ := ⟨0, hn₁⟩; let j₀ : Fin n₂ := ⟨0, hn₂⟩
  have hE_ne : E00 ≠ 0 := fun h0 ↦ by
    have := congrFun (congrFun h0 i₀) j₀; simp [E00, i₀, j₀] at this
  rw [show {Ω : Finset (Fin n₁ × Fin n₂) |
      ∀ X, IsNuclearCompletionMinimizer (Ω : Set _) E00 X ↔ X = E00} = {Ω | (i₀, j₀) ∈ Ω} by
    ext Ω; simp only [Set.mem_ofPred_eq]; by_cases hmem : (i₀, j₀) ∈ Ω
    · exact iff_of_true (fun _ ↦ isNuclearCompletionMinimizer_single_one_iff_of_mem
        (Ω := (Ω : Set _)) (i₀ := i₀) (j₀ := j₀) hmem) hmem
    · exact iff_of_false (fun h ↦ hE_ne ((isNuclearCompletionMinimizer_single_one_iff_of_notMem
        (Ω := (Ω : Set _)) (i₀ := i₀) (j₀ := j₀) hmem).mp ((h E00).mpr rfl))) hmem]
  exact uniformSampleMeasure_real_mem hn₁ hn₂ hm (i₀, j₀)

/-- Coherence necessity refutation: no universal constants `C, c > 0` can guarantee polynomial
high-probability nuclear-norm completion for arbitrary rank-`1` matrices on `C * n * (log n)^2`
uniform samples without coherence bounds. -/
theorem not_exists_coherence_free_completion_bound :
    ¬ ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ (M : Matrix (Fin n) (Fin n) ℝ), M.rank = 1 → ∀ m ≤ n * n,
        C * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (m : ℝ) →
          1 - c * (n : ℝ) ^ (-3 : ℤ) ≤
            (uniformSampleMeasure n n m).real
              {Ω | IsNuclearCompletionMinimizer (Ω : Set _) M M} := by
  rintro ⟨C, c, hC, hc, hbound⟩
  let k : ℕ := ⌈32 * C + 4 * c + 4⌉₊
  have hk_real : 32 * C + 4 * c + 4 ≤ (k : ℝ) := Nat.le_ceil _
  have hk_ge_four : 4 ≤ k := by exact_mod_cast (by linarith : (4 : ℝ) ≤ (k : ℝ))
  let n : ℕ := k ^ 4
  have hn_ge_two : 2 ≤ n := (by decide : 2 ≤ 4 ^ 4).trans (Nat.pow_le_pow_left hk_ge_four 4)
  have hn_ge_one : 1 ≤ n := by omega
  have hn_cast : (n : ℝ) = (k : ℝ) ^ 4 := by exact_mod_cast rfl
  have hlog_k_nonneg : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
  have hlog_k_le : Real.log (k : ℝ) ≤ (k : ℝ) :=
    (Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < k)).trans (by linarith)
  have hlog_n_sq : (Real.log (n : ℝ)) ^ 2 ≤ 16 * (k : ℝ) ^ 2 := by
    rw [hn_cast, Real.log_pow, Nat.cast_ofNat]
    exact (pow_le_pow_left₀ (by positivity) (by linarith : 4 * Real.log (k : ℝ) ≤ 4 * (k : ℝ))
      2).trans_eq (by ring)
  let B : ℝ := C * (n : ℝ) * (Real.log (n : ℝ)) ^ 2
  have hB_le : B ≤ 16 * C * (k : ℝ) ^ 6 :=
    (mul_le_mul_of_nonneg_left hlog_n_sq (by positivity : 0 ≤ C * (n : ℝ))).trans_eq
      (by rw [hn_cast]; ring)
  let m : ℕ := ⌈B⌉₊
  have hm_lt : (m : ℝ) < 16 * C * (k : ℝ) ^ 6 + 1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ B)).trans_le (by linarith)
  have htwo_m : 2 * (m : ℝ) < (n : ℝ) * (n : ℝ) := by
    have hk_pow6 : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ (by linarith)
    rw [hn_cast]
    calc 2 * (m : ℝ) < (32 * C + 2) * (k : ℝ) ^ 6 := by nlinarith
      _ ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ 6 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = (k : ℝ) ^ 4 * (k : ℝ) ^ 4 := by ring
  have hm_le_nn : m ≤ n * n := (Nat.cast_lt.mp (show (m : ℝ) < ((n * n : ℕ) : ℝ) by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) m])).le
  have hprob := hbound n hn_ge_two (Matrix.single ⟨0, hn_ge_one⟩ ⟨0, hn_ge_one⟩ 1)
    (rank_single_one _ _) m hm_le_nn (Nat.le_ceil B)
  rw [uniformSampleMeasure_real_minimizer_single_one hn_ge_one hn_ge_one hm_le_nn] at hprob
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_ge_one
  have hn3_ge : 4 * c ≤ (n : ℝ) ^ 3 := by
    have hk1 : (k : ℝ) ≤ (n : ℝ) := by rw [hn_cast]; exact le_self_pow₀ (by linarith) (by decide)
    linarith [le_self_pow₀ (Nat.one_le_cast.mpr hn_ge_one : (1 : ℝ) ≤ n) (by decide : 3 ≠ 0)]
  have hczpow : c * (n : ℝ) ^ (-3 : ℤ) ≤ 1 / 4 := by
    rw [show (n : ℝ) ^ (-3 : ℤ) = ((n : ℝ) ^ 3)⁻¹ by simp, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  linarith [show (m : ℝ) / ((n : ℝ) * (n : ℝ)) < 1 / 2 by
    rw [div_lt_div_iff₀ (mul_pos hn_pos hn_pos) (by positivity)]; linarith]

/-- Positive sample count necessity (`m = 0`): for any `M ≠ 0`, exact recovery has probability `0`
under `uniformSampleMeasure n₁ n₂ 0`. -/
theorem uniformSampleMeasure_real_minimizer_zero_samples_of_ne_zero {n₁ n₂ : ℕ}
    {M : Matrix (Fin n₁) (Fin n₂) ℝ} (hM : M ≠ 0) :
    (uniformSampleMeasure n₁ n₂ 0).real
      {Ω : Finset (Fin n₁ × Fin n₂) |
        IsNuclearCompletionMinimizer (Ω : Set (Fin n₁ × Fin n₂)) M M} = 0 := by
  have hdisj : uniformSampleSet n₁ n₂ 0 ∩
      {Ω : Finset (Fin n₁ × Fin n₂) |
        IsNuclearCompletionMinimizer (Ω : Set (Fin n₁ × Fin n₂)) M M} = ∅ := by
    ext Ω; simp only [Set.mem_inter_iff, mem_uniformSampleSet_iff, Finset.card_eq_zero,
      Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]; rintro rfl hmin
    have h0 := hmin.2 0 (fun _ _ h ↦ False.elim (by simp at h))
    rw [Matrix.nuclearNorm_zero] at h0
    exact hM (Matrix.nuclearNorm_eq_zero_iff.mp (le_antisymm h0 (Matrix.nuclearNorm_nonneg M)))
  rw [Measure.real, uniformSampleMeasure_def,
    (ProbabilityTheory.uniformOn_eq_zero_iff (Set.toFinite _)).mpr hdisj, ENNReal.toReal_zero]

/-- At `m = 0`, for every `M : Matrix (Fin n₁) (Fin n₂) ℝ`, `0` is the unique nuclear-norm
completion minimizer with probability `1` under `uniformSampleMeasure n₁ n₂ 0`. -/
theorem uniformSampleMeasure_real_unique_zero_of_zero_samples (n₁ n₂ : ℕ)
    (M : Matrix (Fin n₁) (Fin n₂) ℝ) :
    (uniformSampleMeasure n₁ n₂ 0).real
      {Ω : Finset (Fin n₁ × Fin n₂) |
        ∀ X, IsNuclearCompletionMinimizer (Ω : Set (Fin n₁ × Fin n₂)) M X ↔ X = 0} = 1 := by
  have hsub : uniformSampleSet n₁ n₂ 0 ⊆
      {Ω : Finset (Fin n₁ × Fin n₂) |
        ∀ X, IsNuclearCompletionMinimizer (Ω : Set (Fin n₁ × Fin n₂)) M X ↔ X = 0} := by
    intro Ω hΩ X; obtain rfl := Finset.card_eq_zero.mp hΩ
    have hagree (Y : Matrix (Fin n₁) (Fin n₂) ℝ) :
        AgreesOnMask ((∅ : Finset (Fin n₁ × Fin n₂)) : Set (Fin n₁ × Fin n₂)) Y M ↔
          AgreesOnMask (∅ : Set (Fin n₁ × Fin n₂)) Y 0 := by simp
    simp_rw [isNuclearCompletionMinimizer_def, hagree, ← isNuclearCompletionMinimizer_def,
      isNuclearCompletionMinimizer_zero_iff]
  rw [Measure.real, uniformSampleMeasure_def, ProbabilityTheory.uniformOn_eq_one_of
    (Set.toFinite _) (uniformSampleSet_nonempty (Nat.zero_le _)) hsub, ENNReal.toReal_one]

/-- Optimal-coherence Hadamard rank-`1` witness on `Fin 2 × Fin 2`: the outer product of
`u = ![1 / √2, 1 / √2]` and `v = ![1 / √2, -1 / √2]` has rank `1`, nuclear norm `1`, optimal
subspace coherence `μ₀ = 1`, and optimal joint coherence `μ₁ = 1`. -/
theorem hadamardRankOneCoherence_fin_two :
    let u : Fin 2 → ℝ := ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
    let v : Fin 2 → ℝ := ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)]
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec u v
    H.rank = 1 ∧ Matrix.nuclearNorm H = 1 ∧
      H.HasSubspaceCoherence 1 1 ∧ H.HasJointCoherence 1 1 := by
  intro u v H
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ u i
  let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun j _ ↦ v j
  have hinv : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  have hsvd : IsPosCompactSVD U (fun _ : Fin 1 ↦ (1 : ℝ)) V H :=
    ⟨by ext a b; fin_cases a; fin_cases b
        simp only [U, u, one_div, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hinv,
          Matrix.one_apply_eq]; norm_num,
     by ext a b; fin_cases a; fin_cases b
        simp only [V, v, one_div, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul_neg,
          hinv, Matrix.one_apply_eq]; norm_num,
     fun _ ↦ zero_lt_one, by ext i j; simp [H, U, V, Matrix.mul_apply, Matrix.vecMulVec_apply]⟩
  refine ⟨hsvd.rank_eq, ?_, ?_, ?_⟩
  · rw [hsvd.2.2.2, Matrix.nuclearNorm_of_svd hsvd.1 hsvd.2.1 (fun _ ↦ zero_le_one)]; simp
  · rw [hsvd.hasSubspaceCoherence_iff]
    exact ⟨zero_le_one, fun i ↦ by fin_cases i <;> simp [U, u, Matrix.mul_apply, Function.swap,
        hinv],
      fun j ↦ by fin_cases j <;> simp [V, v, Matrix.mul_apply, Function.swap, hinv]⟩
  · rw [hsvd.hasJointCoherence_iff]
    have hrhs : (1 : ℝ) * Real.sqrt ((1 : ℝ) / ((2 : ℝ) * (2 : ℝ))) = 2⁻¹ := by
      rw [one_mul, show (1 : ℝ) / ((2 : ℝ) * (2 : ℝ)) = (2⁻¹ : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    refine ⟨zero_le_one, fun i j ↦ ?_⟩; rw [Nat.cast_one, Nat.cast_ofNat, hrhs]
    fin_cases i <;> fin_cases j <;> simp [U, V, u, v, Matrix.mul_apply, Function.swap, hinv]

end BaseCasesAndSharpness

end Matrix
