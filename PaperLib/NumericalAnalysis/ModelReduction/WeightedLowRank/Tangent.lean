module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.ModelReduction.WeightedLowRank.Frobenius

import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Weighted Outer Projectors, Low-Rank Tangent Spaces, WDLRA, and Diagonal GQR/GSVD

Weighted symmetric outer projectors, low-rank tangent spaces with unique gauge decomposition, the
four-way equivalence (`List.TFAE`) of weighted dynamical low-rank approximation (WDLRA),
generalized QR (GQR) and generalized SVD (GSVD) optimal low-rank approximation for diagonal
weights, and concrete `Fin 2` witnesses.

## Main declarations

- `Matrix.weightedOuterProj`, `Matrix.weightedOuterProjCompl`,
  `Matrix.weightedOuterProj_mul_eq_qOrthProj`,
  `Matrix.weightedOuterProjCompl_mul_eq_one_sub_qOrthProj`:
  symmetric outer projectors and bridges to `Matrix.qOrthProj`.
- `Matrix.weightedLowRankTangent`, `Matrix.weightedLowRankTangent_decomp`, `Matrix.wdlra_tfae`:
  weighted low-rank tangent space, unique gauge decomposition, and four-way WDLRA equivalence.
- `Matrix.exists_gqr_factorization`, `Matrix.weightedFrobeniusNorm_diagonal_eq_frobenius`,
  `Matrix.isQOrthonormal_diagonal_inv_sqrt_mul`, `Matrix.gsvd_backtransform_of_isUnitaryCols`,
  `Matrix.weightedTruncatedSVD`, `Matrix.rank_weightedTruncatedSVD_le`,
  `Matrix.weightedFrobeniusNorm_sub_weightedTruncatedSVD_le`: diagonal-weight GQR and optimal GSVD
  low-rank truncation.
- `Matrix.weightedLowRank_witness_fin_two`,
  `Matrix.not_mem_weightedLowRankTangent_witness_fin_two`: concrete `Fin 2` witnesses.

## References

* Joy Saha, Jun Yang, Peimeng Yin, *Low-cost non-iterative Sylvester solvers for dynamical
  low-rank approximation of reaction-diffusion equations*, arXiv:2610.18419 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix InnerProductSpace RealInnerProductSpace

namespace Matrix

private lemma isSymm_of_posSemidef {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    M.IsSymm := by
  change Mᵀ = M
  simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hM.1

/-! ### 2. Weighted Projectors, Low-Rank Tangent Space, and WDLRA Equivalence -/

section WeightedOuterProjBasic

variable {m r : Type*} [Fintype r]

/-- The symmetric outer projector factor $P_U = U U^{\mathsf{T}} \in M_{m \times m}(\mathbb{R})$. -/
def weightedOuterProj (U : Matrix m r ℝ) : Matrix m m ℝ := U * Uᵀ

/-- Unfolded definition of `Matrix.weightedOuterProj`. -/
theorem weightedOuterProj_def (U : Matrix m r ℝ) : weightedOuterProj U = U * Uᵀ := rfl

/-- Symmetry of `weightedOuterProj U`. -/
theorem isSymm_weightedOuterProj (U : Matrix m r ℝ) : (weightedOuterProj U).IsSymm := by
  rw [weightedOuterProj_def, IsSymm, transpose_mul, transpose_transpose]

end WeightedOuterProjBasic

section WeightedProjectors

variable {m r : Type*} [Fintype m] [Fintype r]

/-- The complementary symmetric projector factor
$P_U^{\perp} = M^{-1} - U U^{\mathsf{T}} \in M_{m \times m}(\mathbb{R})$. -/
noncomputable def weightedOuterProjCompl [DecidableEq m] (M : Matrix m m ℝ)
    (U : Matrix m r ℝ) : Matrix m m ℝ :=
  M⁻¹ - U * Uᵀ

/-- Unfolded definition of `Matrix.weightedOuterProjCompl`. -/
theorem weightedOuterProjCompl_def [DecidableEq m] (M : Matrix m m ℝ) (U : Matrix m r ℝ) :
    weightedOuterProjCompl M U = M⁻¹ - U * Uᵀ := rfl

/-- Symmetry of `weightedOuterProjCompl M U` when `M.IsSymm`. -/
theorem isSymm_weightedOuterProjCompl [DecidableEq m] {M : Matrix m m ℝ} (hM : M.IsSymm)
    (U : Matrix m r ℝ) : (weightedOuterProjCompl M U).IsSymm := by
  rw [weightedOuterProjCompl_def, IsSymm, transpose_sub, transpose_mul, transpose_transpose]
  congr 1
  calc (M⁻¹)ᵀ = (Mᵀ)⁻¹ := transpose_nonsing_inv M
    _ = M⁻¹ := by rw [hM.eq]

/-- Bridge to `WeightedProj.qOrthProj`: `weightedOuterProj U * M = qOrthProj M U`. -/
theorem weightedOuterProj_mul_eq_qOrthProj (M : Matrix m m ℝ) (U : Matrix m r ℝ) :
    weightedOuterProj U * M = qOrthProj M U := by
  rw [weightedOuterProj_def, qOrthProj_def]

/-- Bridge to `WeightedProj.qOrthProj`: when `IsUnit M`,
`weightedOuterProjCompl M U * M = 1 - qOrthProj M U`. -/
theorem weightedOuterProjCompl_mul_eq_one_sub_qOrthProj [DecidableEq m] {M : Matrix m m ℝ}
    (hM : IsUnit M) (U : Matrix m r ℝ) :
    weightedOuterProjCompl M U * M = 1 - qOrthProj M U := by
  rw [weightedOuterProjCompl_def, Matrix.sub_mul,
    nonsing_inv_mul M ((isUnit_iff_isUnit_det M).mp hM), qOrthProj_def]

/-- Partition of $M^{-1}$: `weightedOuterProj U + weightedOuterProjCompl M U = M⁻¹`. -/
theorem weightedOuterProj_add_weightedOuterProjCompl [DecidableEq m] (M : Matrix m m ℝ)
    (U : Matrix m r ℝ) : weightedOuterProj U + weightedOuterProjCompl M U = M⁻¹ := by
  rw [weightedOuterProj_def, weightedOuterProjCompl_def, add_sub_cancel]

/-- Action of `weightedOuterProj U * M` on `U`: `P_U * M * U = U` when `IsQOrthonormal M U`. -/
theorem IsQOrthonormal.weightedOuterProj_mul_mul [DecidableEq r] {M : Matrix m m ℝ}
    {U : Matrix m r ℝ} (hU : IsQOrthonormal M U) :
    weightedOuterProj U * M * U = U := by
  rw [weightedOuterProj_def, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ M U,
    (isQOrthonormal_def M U).mp hU, Matrix.mul_one]

/-- Annihilation on the right: `P_U^⊥ * M * U = 0` when `IsUnit M` and `IsQOrthonormal M U`. -/
theorem IsQOrthonormal.weightedOuterProjCompl_mul_mul [DecidableEq m] [DecidableEq r]
    {M : Matrix m m ℝ} (hM : IsUnit M) {U : Matrix m r ℝ} (hU : IsQOrthonormal M U) :
    weightedOuterProjCompl M U * M * U = 0 := by
  rw [weightedOuterProjCompl_mul_eq_one_sub_qOrthProj hM, Matrix.sub_mul, Matrix.one_mul,
    ← weightedOuterProj_mul_eq_qOrthProj, hU.weightedOuterProj_mul_mul, sub_self]

/-- Annihilation on the left: `Uᵀ * M * P_U^⊥ = 0` when `IsUnit M` and `IsQOrthonormal M U`. -/
theorem IsQOrthonormal.transpose_mul_mul_weightedOuterProjCompl [DecidableEq m] [DecidableEq r]
    {M : Matrix m m ℝ} (hM : IsUnit M) {U : Matrix m r ℝ} (hU : IsQOrthonormal M U) :
    Uᵀ * M * weightedOuterProjCompl M U = 0 := by
  rw [weightedOuterProjCompl_def, Matrix.mul_sub,
    Matrix.mul_assoc Uᵀ M M⁻¹, mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hM),
    Matrix.mul_one, ← Matrix.mul_assoc (Uᵀ * M) U Uᵀ, (isQOrthonormal_def M U).mp hU,
    Matrix.one_mul, sub_self]

/-- Orthogonality of complementary factors: `P_U * M * P_U^⊥ = 0`. -/
theorem IsQOrthonormal.weightedOuterProj_mul_mul_compl [DecidableEq m] [DecidableEq r]
    {M : Matrix m m ℝ} (hM : IsUnit M) {U : Matrix m r ℝ} (hU : IsQOrthonormal M U) :
    weightedOuterProj U * M * weightedOuterProjCompl M U = 0 := by
  rw [weightedOuterProj_def, Matrix.mul_assoc U Uᵀ M, Matrix.mul_assoc U (Uᵀ * M),
    hU.transpose_mul_mul_weightedOuterProjCompl hM, Matrix.mul_zero]

/-- Orthogonality of complementary factors: `P_U^⊥ * M * P_U = 0`. -/
theorem IsQOrthonormal.weightedOuterProjCompl_mul_mul_proj [DecidableEq m] [DecidableEq r]
    {M : Matrix m m ℝ} (hM : IsUnit M) {U : Matrix m r ℝ} (hU : IsQOrthonormal M U) :
    weightedOuterProjCompl M U * M * weightedOuterProj U = 0 := by
  rw [weightedOuterProj_def, ← Matrix.mul_assoc (weightedOuterProjCompl M U * M) U Uᵀ,
    hU.weightedOuterProjCompl_mul_mul hM, Matrix.zero_mul]

/-- Gauge-orthogonal invariance: if `Uᵀ * M * dU = 0` and `IsUnit M`, then
`P_U^⊥ * M * dU = dU`. -/
theorem weightedOuterProjCompl_mul_mul_eq_self [DecidableEq m] {p : Type*}
    {M : Matrix m m ℝ} (hM : IsUnit M) {U : Matrix m r ℝ} {dU : Matrix m p ℝ}
    (hgauge : Uᵀ * M * dU = 0) :
    weightedOuterProjCompl M U * M * dU = dU := by
  rw [weightedOuterProjCompl_mul_eq_one_sub_qOrthProj hM, Matrix.sub_mul, Matrix.one_mul,
    qOrthProj_def, Matrix.mul_assoc U Uᵀ M, Matrix.mul_assoc U (Uᵀ * M) dU, hgauge,
    Matrix.mul_zero, sub_zero]

end WeightedProjectors

section WeightedTangentAndWDLRA

variable {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]

/-- The weighted low-rank tangent space $T_{U S V^{\mathsf{T}}} \mathcal{M}_r$ as a real submodule
of `Matrix m n ℝ`, consisting of all matrices $dU S V^{\mathsf{T}} + U dS V^{\mathsf{T}} +
U S dV^{\mathsf{T}}$ satisfying the gauge orthogonality conditions
$U^{\mathsf{T}} M_x dU = 0$ and $V^{\mathsf{T}} M_y dV = 0$. -/
def weightedLowRankTangent (Mx : Matrix m m ℝ) (My : Matrix n n ℝ)
    (U : Matrix m r ℝ) (S : Matrix r r ℝ) (V : Matrix n r ℝ) : Submodule ℝ (Matrix m n ℝ) where
  carrier := {W | ∃ (dU : Matrix m r ℝ) (dS : Matrix r r ℝ) (dV : Matrix n r ℝ),
    Uᵀ * Mx * dU = 0 ∧ Vᵀ * My * dV = 0 ∧ W = dU * S * Vᵀ + U * dS * Vᵀ + U * S * dVᵀ}
  zero_mem' := ⟨0, 0, 0, by simp, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨dU₁, dS₁, dV₁, hU₁, hV₁, rfl⟩ ⟨dU₂, dS₂, dV₂, hU₂, hV₂, rfl⟩
    refine ⟨dU₁ + dU₂, dS₁ + dS₂, dV₁ + dV₂, ?_, ?_, ?_⟩
    · rw [Matrix.mul_add, hU₁, hU₂, add_zero]
    · rw [Matrix.mul_add, hV₁, hV₂, add_zero]
    · simp only [transpose_add, Matrix.add_mul, Matrix.mul_add]; abel
  smul_mem' := by
    rintro c _ ⟨dU, dS, dV, hU, hV, rfl⟩
    refine ⟨c • dU, c • dS, c • dV, ?_, ?_, ?_⟩
    · rw [Matrix.mul_smul, hU, smul_zero]
    · rw [Matrix.mul_smul, hV, smul_zero]
    · simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_add]

/-- Membership characterization of `Matrix.weightedLowRankTangent`. -/
@[simp, grind =] theorem mem_weightedLowRankTangent_iff {Mx : Matrix m m ℝ} {My : Matrix n n ℝ}
    {U : Matrix m r ℝ} {S : Matrix r r ℝ} {V : Matrix n r ℝ} {W : Matrix m n ℝ} :
    W ∈ weightedLowRankTangent Mx My U S V ↔
      ∃ (dU : Matrix m r ℝ) (dS : Matrix r r ℝ) (dV : Matrix n r ℝ),
        Uᵀ * Mx * dU = 0 ∧ Vᵀ * My * dV = 0 ∧ W = dU * S * Vᵀ + U * dS * Vᵀ + U * S * dVᵀ :=
  Iff.rfl

/-- **Unique gauge decomposition** of any tangent vector
`dZ = dU * S * Vᵀ + U * dS * Vᵀ + U * S * dVᵀ` with `Uᵀ * Mx * dU = 0` and `Vᵀ * My * dV = 0`,
together with the tangent-projector splitting
`dZ = P_U^⊥ Mx dZ My P_V + P_U Mx dZ My P_V + P_U Mx dZ My P_V^⊥`. -/
theorem weightedLowRankTangent_decomp [DecidableEq m] [DecidableEq n] [DecidableEq r]
    {Mx : Matrix m m ℝ} {My : Matrix n n ℝ} (hMxS : Mx.IsSymm) (hMyS : My.IsSymm)
    (hMxU : IsUnit Mx) (hMyU : IsUnit My)
    {U : Matrix m r ℝ} {S : Matrix r r ℝ} {V : Matrix n r ℝ}
    (hU : IsQOrthonormal Mx U) (hV : IsQOrthonormal My V) (hS : IsUnit S)
    {dU : Matrix m r ℝ} {dS : Matrix r r ℝ} {dV : Matrix n r ℝ}
    (hdU : Uᵀ * Mx * dU = 0) (hdV : Vᵀ * My * dV = 0) :
    let dZ : Matrix m n ℝ := dU * S * Vᵀ + U * dS * Vᵀ + U * S * dVᵀ
    dU = weightedOuterProjCompl Mx U * Mx * dZ * My * V * S⁻¹ ∧
      dS = Uᵀ * Mx * dZ * My * V ∧
      dV = weightedOuterProjCompl My V * My * dZᵀ * Mx * U * (Sᵀ)⁻¹ ∧
      dZ = weightedOuterProjCompl Mx U * Mx * dZ * My * weightedOuterProj V +
        weightedOuterProj U * Mx * dZ * My * weightedOuterProj V +
        weightedOuterProj U * Mx * dZ * My * weightedOuterProjCompl My V := by
  dsimp only
  set dZ : Matrix m n ℝ := dU * S * Vᵀ + U * dS * Vᵀ + U * S * dVᵀ
  have hSdet : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS
  have hSTdet : IsUnit Sᵀ.det := by simpa only [det_transpose] using hSdet
  have hUeq : Uᵀ * Mx * U = 1 := (isQOrthonormal_def Mx U).mp hU
  have hVeq : Vᵀ * My * V = 1 := (isQOrthonormal_def My V).mp hV
  have hdVT : dVᵀ * My * V = 0 := by
    have h := congrArg transpose hdV
    simpa only [transpose_mul, transpose_transpose, transpose_zero, hMyS.eq,
      Matrix.mul_assoc] using h
  have hdUT : dUᵀ * Mx * U = 0 := by
    have h := congrArg transpose hdU
    simpa only [transpose_mul, transpose_transpose, transpose_zero, hMxS.eq,
      Matrix.mul_assoc] using h
  have hdZ_My_V : dZ * My * V = dU * S + U * dS := by
    simp only [dZ, Matrix.add_mul]
    have h1 : dU * S * Vᵀ * My * V = dU * S := by
      calc dU * S * Vᵀ * My * V = dU * S * (Vᵀ * My * V) := by simp only [Matrix.mul_assoc]
        _ = dU * S := by rw [hVeq, Matrix.mul_one]
    have h2 : U * dS * Vᵀ * My * V = U * dS := by
      calc U * dS * Vᵀ * My * V = U * dS * (Vᵀ * My * V) := by simp only [Matrix.mul_assoc]
        _ = U * dS := by rw [hVeq, Matrix.mul_one]
    have h3 : U * S * dVᵀ * My * V = 0 := by
      calc U * S * dVᵀ * My * V = U * S * (dVᵀ * My * V) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hdVT, Matrix.mul_zero]
    rw [h1, h2, h3, add_zero]
  have hdZT_Mx_U : dZᵀ * Mx * U = dV * Sᵀ + V * dSᵀ := by
    have hdZT : dZᵀ = V * Sᵀ * dUᵀ + V * dSᵀ * Uᵀ + dV * Sᵀ * Uᵀ := by
      simp only [dZ, transpose_add, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [hdZT]; simp only [Matrix.add_mul]
    have h1 : V * Sᵀ * dUᵀ * Mx * U = 0 := by
      calc V * Sᵀ * dUᵀ * Mx * U = V * Sᵀ * (dUᵀ * Mx * U) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hdUT, Matrix.mul_zero]
    have h2 : V * dSᵀ * Uᵀ * Mx * U = V * dSᵀ := by
      calc V * dSᵀ * Uᵀ * Mx * U = V * dSᵀ * (Uᵀ * Mx * U) := by simp only [Matrix.mul_assoc]
        _ = V * dSᵀ := by rw [hUeq, Matrix.mul_one]
    have h3 : dV * Sᵀ * Uᵀ * Mx * U = dV * Sᵀ := by
      calc dV * Sᵀ * Uᵀ * Mx * U = dV * Sᵀ * (Uᵀ * Mx * U) := by simp only [Matrix.mul_assoc]
        _ = dV * Sᵀ := by rw [hUeq, Matrix.mul_one]
    rw [h1, h2, h3, zero_add, add_comm]
  have hS_rec : dS = Uᵀ * Mx * dZ * My * V := by
    symm
    calc Uᵀ * Mx * dZ * My * V
        = (Uᵀ * Mx) * (dZ * My * V) := by simp only [Matrix.mul_assoc]
      _ = (Uᵀ * Mx) * (dU * S + U * dS) := by rw [hdZ_My_V]
      _ = (Uᵀ * Mx * dU) * S + (Uᵀ * Mx * U) * dS := by
          rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
      _ = dS := by rw [hdU, Matrix.zero_mul, zero_add, hUeq, Matrix.one_mul]
  have hU_rec : dU = weightedOuterProjCompl Mx U * Mx * dZ * My * V * S⁻¹ := by
    have h1 : weightedOuterProjCompl Mx U * Mx * dZ * My * V = dU * S := by
      calc weightedOuterProjCompl Mx U * Mx * dZ * My * V
          = (weightedOuterProjCompl Mx U * Mx) * (dZ * My * V) := by simp only [Matrix.mul_assoc]
        _ = (weightedOuterProjCompl Mx U * Mx) * (dU * S + U * dS) := by rw [hdZ_My_V]
        _ = (weightedOuterProjCompl Mx U * Mx * dU) * S +
            (weightedOuterProjCompl Mx U * Mx * U) * dS := by
            rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
        _ = dU * S := by
            rw [weightedOuterProjCompl_mul_mul_eq_self hMxU hdU,
              hU.weightedOuterProjCompl_mul_mul hMxU, Matrix.zero_mul, add_zero]
    rw [h1, Matrix.mul_assoc, mul_nonsing_inv S hSdet, Matrix.mul_one]
  have hV_rec : dV = weightedOuterProjCompl My V * My * dZᵀ * Mx * U * (Sᵀ)⁻¹ := by
    have h1 : weightedOuterProjCompl My V * My * dZᵀ * Mx * U = dV * Sᵀ := by
      calc weightedOuterProjCompl My V * My * dZᵀ * Mx * U
          = (weightedOuterProjCompl My V * My) * (dZᵀ * Mx * U) := by simp only [Matrix.mul_assoc]
        _ = (weightedOuterProjCompl My V * My) * (dV * Sᵀ + V * dSᵀ) := by rw [hdZT_Mx_U]
        _ = (weightedOuterProjCompl My V * My * dV) * Sᵀ +
            (weightedOuterProjCompl My V * My * V) * dSᵀ := by
            rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
        _ = dV * Sᵀ := by
            rw [weightedOuterProjCompl_mul_mul_eq_self hMyU hdV,
              hV.weightedOuterProjCompl_mul_mul hMyU, Matrix.zero_mul, add_zero]
    rw [h1, Matrix.mul_assoc, mul_nonsing_inv Sᵀ hSTdet, Matrix.mul_one]
  have hsplit : dZ = weightedOuterProjCompl Mx U * Mx * dZ * My * weightedOuterProj V +
      weightedOuterProj U * Mx * dZ * My * weightedOuterProj V +
      weightedOuterProj U * Mx * dZ * My * weightedOuterProjCompl My V := by
    have ht1 : weightedOuterProjCompl Mx U * Mx * dZ * My * weightedOuterProj V = dU * S * Vᵀ := by
      rw [weightedOuterProj_def]
      calc weightedOuterProjCompl Mx U * Mx * dZ * My * (V * Vᵀ)
          = (weightedOuterProjCompl Mx U * Mx * dZ * My * V * S⁻¹) * S * Vᵀ := by
              calc weightedOuterProjCompl Mx U * Mx * dZ * My * (V * Vᵀ)
                  = weightedOuterProjCompl Mx U * Mx * dZ * My * V * (S⁻¹ * S) * Vᵀ := by
                      rw [nonsing_inv_mul S hSdet, Matrix.mul_one]; simp only [Matrix.mul_assoc]
                _ = (weightedOuterProjCompl Mx U * Mx * dZ * My * V * S⁻¹) * S * Vᵀ := by
                      simp only [Matrix.mul_assoc]
        _ = dU * S * Vᵀ := by rw [← hU_rec]
    have ht2 : weightedOuterProj U * Mx * dZ * My * weightedOuterProj V = U * dS * Vᵀ := by
      rw [weightedOuterProj_def, weightedOuterProj_def]
      calc U * Uᵀ * Mx * dZ * My * (V * Vᵀ)
          = U * (Uᵀ * Mx * dZ * My * V) * Vᵀ := by simp only [Matrix.mul_assoc]
        _ = U * dS * Vᵀ := by rw [← hS_rec]
    have ht3 : weightedOuterProj U * Mx * dZ * My * weightedOuterProjCompl My V = U * S * dVᵀ := by
      have hdVT_eq : dVᵀ = S⁻¹ * Uᵀ * Mx * dZ * My * weightedOuterProjCompl My V := by
        have h := congrArg transpose hV_rec
        rw [transpose_mul, transpose_mul, transpose_mul, transpose_mul, transpose_mul,
          transpose_transpose, ← transpose_nonsing_inv, transpose_transpose, hMxS.eq, hMyS.eq,
          (isSymm_weightedOuterProjCompl hMyS V).eq] at h
        simpa only [Matrix.mul_assoc] using h
      rw [weightedOuterProj_def]
      calc U * Uᵀ * Mx * dZ * My * weightedOuterProjCompl My V
          = U * (S * S⁻¹) * Uᵀ * Mx * dZ * My * weightedOuterProjCompl My V := by
              rw [mul_nonsing_inv S hSdet, Matrix.mul_one]
        _ = U * S * (S⁻¹ * Uᵀ * Mx * dZ * My * weightedOuterProjCompl My V) := by
              simp only [Matrix.mul_assoc]
        _ = U * S * dVᵀ := by rw [← hdVT_eq]
    rw [ht1, ht2, ht3]
  exact ⟨hU_rec, hS_rec, hV_rec, hsplit⟩

private lemma wdlra_min_imp_galerkin
    {Mx : Matrix m m ℝ} {My : Matrix n n ℝ} (hMx : Mx.PosDef) (hMy : My.PosDef)
    {U : Matrix m r ℝ} {S : Matrix r r ℝ} {V : Matrix n r ℝ}
    (F : Matrix m n ℝ) {dZ : Matrix m n ℝ} (hdZ_mem : dZ ∈ weightedLowRankTangent Mx My U S V)
    (hmin : ∀ W ∈ weightedLowRankTangent Mx My U S V,
      weightedFrobeniusNorm Mx My (dZ - F) ≤ weightedFrobeniusNorm Mx My (W - F)) :
    ∀ W ∈ weightedLowRankTangent Mx My U S V, weightedFrobeniusInner Mx My (dZ - F) W = 0 := by
  intro W hW
  have hMxS : Mx.IsSymm := isSymm_of_posSemidef hMx.posSemidef
  have hMyS : My.IsSymm := isSymm_of_posSemidef hMy.posSemidef
  by_contra hne
  let t : ℝ := -weightedFrobeniusInner Mx My (dZ - F) W / weightedFrobeniusNormSq Mx My W
  have hW0 : W ≠ 0 := fun h0 ↦ hne (by rw [h0, weightedFrobeniusInner_zero_right])
  have hWpos : 0 < weightedFrobeniusNormSq Mx My W :=
    weightedFrobeniusInner_self_pos hMx hMy hW0
  have hWt_mem : dZ + t • W ∈ weightedLowRankTangent Mx My U S V :=
    (weightedLowRankTangent Mx My U S V).add_mem hdZ_mem
      ((weightedLowRankTangent Mx My U S V).smul_mem t hW)
  have hsq := (sq_le_sq₀ (weightedFrobeniusNorm_nonneg Mx My _)
    (weightedFrobeniusNorm_nonneg Mx My _)).mpr (hmin (dZ + t • W) hWt_mem)
  rw [weightedFrobeniusNorm_sq hMx.posSemidef hMy.posSemidef,
    weightedFrobeniusNorm_sq hMx.posSemidef hMy.posSemidef,
    show dZ + t • W - F = (dZ - F) + t • W by abel,
    weightedFrobeniusNormSq_add hMxS hMyS, weightedFrobeniusInner_smul_right,
    weightedFrobeniusNormSq_smul] at hsq
  have hval : 2 * (t * weightedFrobeniusInner Mx My (dZ - F) W) +
      t ^ 2 * weightedFrobeniusNormSq Mx My W =
      -(weightedFrobeniusInner Mx My (dZ - F) W ^ 2 / weightedFrobeniusNormSq Mx My W) := by
    dsimp only [t]; field_simp [hWpos.ne']; ring
  have hpos : 0 < weightedFrobeniusInner Mx My (dZ - F) W ^ 2 /
      weightedFrobeniusNormSq Mx My W := div_pos (sq_pos_of_ne_zero hne) hWpos
  linarith

private lemma wdlra_galerkin_residual_eq_zero [DecidableEq m] [DecidableEq n] [DecidableEq r]
    {Mx : Matrix m m ℝ} {My : Matrix n n ℝ} (hMx : Mx.PosDef) (hMy : My.PosDef)
    {U : Matrix m r ℝ} {S : Matrix r r ℝ} {V : Matrix n r ℝ}
    (hU : IsQOrthonormal Mx U) (hV : IsQOrthonormal My V) (hS : IsUnit S)
    {R : Matrix m n ℝ}
    (hgal : ∀ W ∈ weightedLowRankTangent Mx My U S V, weightedFrobeniusInner Mx My R W = 0) :
    Uᵀ * Mx * R * My * V = 0 ∧
      weightedOuterProjCompl Mx U * Mx * R * My * V = 0 ∧
      weightedOuterProjCompl My V * My * Rᵀ * Mx * U = 0 := by
  have hMxS : Mx.IsSymm := isSymm_of_posSemidef hMx.posSemidef
  have hMyS : My.IsSymm := isSymm_of_posSemidef hMy.posSemidef
  have hMxU : IsUnit Mx := hMx.isUnit
  have hMyU : IsUnit My := hMy.isUnit
  have hSdet : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS
  have hS0 : Uᵀ * Mx * R * My * V = 0 := by
    set A : Matrix r r ℝ := Uᵀ * Mx * R * My * V
    have h0 := hgal (U * A * Vᵀ) ⟨0, A, 0, by simp, by simp, by simp⟩
    rw [weightedFrobeniusInner_eq_trace_symm hMxS hMyS] at h0
    have htr : (Aᵀ * A).trace = 0 := by
      calc (Aᵀ * A).trace
          = ((Uᵀ * Mx * R * My * V)ᵀ * A).trace := rfl
        _ = (Vᵀ * My * Rᵀ * Mx * U * A).trace := by
            simp only [transpose_mul, transpose_transpose, hMxS.eq, hMyS.eq, Matrix.mul_assoc]
        _ = (Rᵀ * Mx * U * A * (Vᵀ * My)).trace := by
            rw [show Vᵀ * My * Rᵀ * Mx * U * A = (Vᵀ * My) * (Rᵀ * Mx * U * A) by
              simp only [Matrix.mul_assoc], trace_mul_comm]
        _ = (Rᵀ * Mx * (U * A * Vᵀ) * My).trace := by simp only [Matrix.mul_assoc]
        _ = 0 := h0
    have hzero : weightedFrobeniusInner (1 : Matrix r r ℝ) (1 : Matrix r r ℝ) A A = 0 := by
      rw [weightedFrobeniusInner_eq_trace, Matrix.one_mul, Matrix.mul_one]; exact htr
    exact (weightedFrobeniusInner_self_eq_zero_iff PosDef.one PosDef.one).mp hzero
  have hU0 : weightedOuterProjCompl Mx U * Mx * R * My * V = 0 := by
    set B : Matrix m r ℝ := weightedOuterProjCompl Mx U * Mx * R * My * V
    have hBgauge : Uᵀ * Mx * B = 0 := by
      calc Uᵀ * Mx * (weightedOuterProjCompl Mx U * Mx * R * My * V)
          = (Uᵀ * Mx * weightedOuterProjCompl Mx U) * (Mx * R * My * V) := by
              simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hU.transpose_mul_mul_weightedOuterProjCompl hMxU, Matrix.zero_mul]
    have hB0 := hgal ((B * S⁻¹) * S * Vᵀ) ⟨B * S⁻¹, 0, 0, by
      rw [← Matrix.mul_assoc, hBgauge, Matrix.zero_mul], by simp, by simp⟩
    rw [Matrix.mul_assoc B S⁻¹ S, nonsing_inv_mul S hSdet, Matrix.mul_one,
      weightedFrobeniusInner_eq_trace_symm hMxS hMyS] at hB0
    have hnorm0 : weightedFrobeniusInner Mx (1 : Matrix r r ℝ) B B = 0 := by
      rw [weightedFrobeniusInner_eq_trace_symm hMxS isSymm_one, Matrix.mul_one]
      have hBT : Bᵀ = Vᵀ * My * Rᵀ * Mx * weightedOuterProjCompl Mx U := by
        dsimp only [B]
        simp only [transpose_mul, hMxS.eq, hMyS.eq, (isSymm_weightedOuterProjCompl hMxS U).eq,
          Matrix.mul_assoc]
      calc (Bᵀ * Mx * B).trace
          = (Vᵀ * My * Rᵀ * Mx * (weightedOuterProjCompl Mx U * Mx * B)).trace := by
              rw [hBT]; simp only [Matrix.mul_assoc]
        _ = (Vᵀ * My * Rᵀ * Mx * B).trace := by
              rw [weightedOuterProjCompl_mul_mul_eq_self hMxU hBgauge]
        _ = (Rᵀ * Mx * (B * Vᵀ) * My).trace := by
              rw [show Vᵀ * My * Rᵀ * Mx * B = Vᵀ * (My * (Rᵀ * Mx * B)) by
                simp only [Matrix.mul_assoc], trace_mul_comm]
              rw [show My * (Rᵀ * Mx * B) * Vᵀ = My * (Rᵀ * Mx * (B * Vᵀ)) by
                simp only [Matrix.mul_assoc], trace_mul_comm]
        _ = 0 := hB0
    exact (weightedFrobeniusInner_self_eq_zero_iff hMx PosDef.one).mp hnorm0
  have hV0 : weightedOuterProjCompl My V * My * Rᵀ * Mx * U = 0 := by
    set C : Matrix n r ℝ := weightedOuterProjCompl My V * My * Rᵀ * Mx * U
    have hCgauge : Vᵀ * My * C = 0 := by
      calc Vᵀ * My * (weightedOuterProjCompl My V * My * Rᵀ * Mx * U)
          = (Vᵀ * My * weightedOuterProjCompl My V) * (My * Rᵀ * Mx * U) := by
              simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hV.transpose_mul_mul_weightedOuterProjCompl hMyU, Matrix.zero_mul]
    have hC0 := hgal (U * S * (C * (Sᵀ)⁻¹)ᵀ) ⟨0, 0, C * (Sᵀ)⁻¹, by simp, by
      rw [← Matrix.mul_assoc, hCgauge, Matrix.zero_mul], by simp⟩
    have hCS : U * S * (C * (Sᵀ)⁻¹)ᵀ = U * Cᵀ := by
      rw [transpose_mul, ← transpose_nonsing_inv, transpose_transpose,
        Matrix.mul_assoc U S, ← Matrix.mul_assoc S S⁻¹, mul_nonsing_inv S hSdet, Matrix.one_mul]
    rw [hCS, weightedFrobeniusInner_eq_trace_symm hMxS hMyS] at hC0
    have hnorm0 : weightedFrobeniusInner My (1 : Matrix r r ℝ) C C = 0 := by
      rw [weightedFrobeniusInner_eq_trace_symm hMyS isSymm_one, Matrix.mul_one]
      have hCT : Cᵀ = Uᵀ * Mx * R * My * weightedOuterProjCompl My V := by
        dsimp only [C]
        simp only [transpose_mul, transpose_transpose, hMxS.eq, hMyS.eq,
          (isSymm_weightedOuterProjCompl hMyS V).eq, Matrix.mul_assoc]
      calc (Cᵀ * My * C).trace
          = (Uᵀ * Mx * R * My * (weightedOuterProjCompl My V * My * C)).trace := by
              rw [hCT]; simp only [Matrix.mul_assoc]
        _ = (Uᵀ * Mx * R * My * C).trace := by
              rw [weightedOuterProjCompl_mul_mul_eq_self hMyU hCgauge]
        _ = (Cᵀ * My * Rᵀ * Mx * U).trace := by
              rw [← trace_transpose (Uᵀ * Mx * R * My * C)]
              simp only [transpose_mul, transpose_transpose, hMxS.eq, hMyS.eq, Matrix.mul_assoc]
        _ = (Rᵀ * Mx * (U * Cᵀ) * My).trace := by
              rw [show Cᵀ * My * Rᵀ * Mx * U = (Cᵀ * My) * (Rᵀ * Mx * U) by
                simp only [Matrix.mul_assoc], trace_mul_comm]
              simp only [Matrix.mul_assoc]
        _ = 0 := hC0
    exact (weightedFrobeniusInner_self_eq_zero_iff hMy PosDef.one).mp hnorm0
  exact ⟨hS0, hU0, hV0⟩

/-- **Four-way equivalence of weighted dynamical low-rank approximation (WDLRA)**:
for `Mx.PosDef`, `My.PosDef`, `IsQOrthonormal Mx U`, `IsQOrthonormal My V`, `IsUnit S`, a vector
field `F`, and a gauge-orthogonal tangent triple `(dU, dS, dV)` with
`dZ = dU * S * Vᵀ + U * dS * Vᵀ + U * S * dVᵀ`, `dK = dU * S + U * dS`, and
`dL = dV * Sᵀ + V * dSᵀ`, the following are equivalent:
1. Variational minimization of `‖dZ - F‖_{Mx, My}` over `weightedLowRankTangent Mx My U S V`;
2. Galerkin orthogonality `⟨dZ - F, W⟩_{Mx, My} = 0` for all `W ∈ weightedLowRankTangent`;
3. The WDLRA equations of motion for `(dU, dS, dV)`;
4. The KLS (projector-splitting / factor) system for `(dK, dL, dS)`. -/
theorem wdlra_tfae [DecidableEq m] [DecidableEq n] [DecidableEq r]
    {Mx : Matrix m m ℝ} {My : Matrix n n ℝ} (hMx : Mx.PosDef) (hMy : My.PosDef)
    {U : Matrix m r ℝ} {S : Matrix r r ℝ} {V : Matrix n r ℝ}
    (hU : IsQOrthonormal Mx U) (hV : IsQOrthonormal My V) (hS : IsUnit S)
    (F : Matrix m n ℝ) {dU : Matrix m r ℝ} {dS : Matrix r r ℝ} {dV : Matrix n r ℝ}
    (hdU : Uᵀ * Mx * dU = 0) (hdV : Vᵀ * My * dV = 0) :
    let dZ : Matrix m n ℝ := dU * S * Vᵀ + U * dS * Vᵀ + U * S * dVᵀ
    let dK : Matrix m r ℝ := dU * S + U * dS
    let dL : Matrix n r ℝ := dV * Sᵀ + V * dSᵀ
    List.TFAE [
      ∀ W ∈ weightedLowRankTangent Mx My U S V,
        weightedFrobeniusNorm Mx My (dZ - F) ≤ weightedFrobeniusNorm Mx My (W - F),
      ∀ W ∈ weightedLowRankTangent Mx My U S V,
        weightedFrobeniusInner Mx My (dZ - F) W = 0,
      dU = weightedOuterProjCompl Mx U * Mx * F * My * V * S⁻¹ ∧
        dS = Uᵀ * Mx * F * My * V ∧
        dV = weightedOuterProjCompl My V * My * Fᵀ * Mx * U * (Sᵀ)⁻¹,
      dK = F * My * V ∧ dL = Fᵀ * Mx * U ∧ dS = Uᵀ * Mx * F * My * V
    ] := by
  dsimp only
  set dZ : Matrix m n ℝ := dU * S * Vᵀ + U * dS * Vᵀ + U * S * dVᵀ
  set dK : Matrix m r ℝ := dU * S + U * dS
  set dL : Matrix n r ℝ := dV * Sᵀ + V * dSᵀ
  have hMxS : Mx.IsSymm := isSymm_of_posSemidef hMx.posSemidef
  have hMyS : My.IsSymm := isSymm_of_posSemidef hMy.posSemidef
  have hMxU : IsUnit Mx := hMx.isUnit
  have hMyU : IsUnit My := hMy.isUnit
  have hMxDet : IsUnit Mx.det := (isUnit_iff_isUnit_det Mx).mp hMxU
  have hMyDet : IsUnit My.det := (isUnit_iff_isUnit_det My).mp hMyU
  have hSdet : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS
  have hSTdet : IsUnit Sᵀ.det := by simpa only [det_transpose] using hSdet
  have hdZ_mem : dZ ∈ weightedLowRankTangent Mx My U S V := ⟨dU, dS, dV, hdU, hdV, rfl⟩
  have hdecomp :=
    weightedLowRankTangent_decomp hMxS hMyS hMxU hMyU hU hV hS (dS := dS) hdU hdV
  dsimp only at hdecomp
  obtain ⟨hdU_rec, hdS_rec, hdV_rec, _⟩ := hdecomp
  have h23 : (∀ W ∈ weightedLowRankTangent Mx My U S V,
      weightedFrobeniusInner Mx My (dZ - F) W = 0) →
      dU = weightedOuterProjCompl Mx U * Mx * F * My * V * S⁻¹ ∧
        dS = Uᵀ * Mx * F * My * V ∧
        dV = weightedOuterProjCompl My V * My * Fᵀ * Mx * U * (Sᵀ)⁻¹ := by
    intro hgal
    obtain ⟨hS0, hU0, hV0⟩ := wdlra_galerkin_residual_eq_zero hMx hMy hU hV hS hgal
    have hUeq' : weightedOuterProjCompl Mx U * Mx * dZ * My * V =
        weightedOuterProjCompl Mx U * Mx * F * My * V :=
      sub_eq_zero.mp (by simpa only [Matrix.mul_sub, Matrix.sub_mul] using hU0)
    have hSeq' : Uᵀ * Mx * dZ * My * V = Uᵀ * Mx * F * My * V :=
      sub_eq_zero.mp (by simpa only [Matrix.mul_sub, Matrix.sub_mul] using hS0)
    have hVeq' : weightedOuterProjCompl My V * My * dZᵀ * Mx * U =
        weightedOuterProjCompl My V * My * Fᵀ * Mx * U :=
      sub_eq_zero.mp (by simpa only [transpose_sub, Matrix.mul_sub, Matrix.sub_mul] using hV0)
    exact ⟨by rw [hdU_rec, hUeq'], by rw [hdS_rec, hSeq'], by rw [hdV_rec, hVeq']⟩
  have h34 : (dU = weightedOuterProjCompl Mx U * Mx * F * My * V * S⁻¹ ∧
      dS = Uᵀ * Mx * F * My * V ∧
      dV = weightedOuterProjCompl My V * My * Fᵀ * Mx * U * (Sᵀ)⁻¹) →
      dK = F * My * V ∧ dL = Fᵀ * Mx * U ∧ dS = Uᵀ * Mx * F * My * V := by
    rintro ⟨hU_eq, hS_eq, hV_eq⟩
    refine ⟨?_, ?_, hS_eq⟩
    · dsimp only [dK]
      rw [hU_eq, hS_eq, Matrix.mul_assoc _ S⁻¹ S, nonsing_inv_mul S hSdet, Matrix.mul_one]
      calc weightedOuterProjCompl Mx U * Mx * F * My * V + U * (Uᵀ * Mx * F * My * V)
          = (weightedOuterProjCompl Mx U + weightedOuterProj U) * Mx * F * My * V := by
              rw [weightedOuterProj_def, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
                Matrix.add_mul]; simp only [Matrix.mul_assoc]
        _ = (Mx⁻¹ * Mx) * F * My * V := by
              rw [add_comm, weightedOuterProj_add_weightedOuterProjCompl]
        _ = F * My * V := by rw [nonsing_inv_mul Mx hMxDet, Matrix.one_mul]
    · dsimp only [dL]
      have hST_eq : dSᵀ = Vᵀ * My * Fᵀ * Mx * U := by
        rw [hS_eq]
        simp only [transpose_mul, transpose_transpose, hMxS.eq, hMyS.eq, Matrix.mul_assoc]
      rw [hV_eq, hST_eq, Matrix.mul_assoc _ (Sᵀ)⁻¹ Sᵀ, nonsing_inv_mul Sᵀ hSTdet, Matrix.mul_one]
      calc weightedOuterProjCompl My V * My * Fᵀ * Mx * U + V * (Vᵀ * My * Fᵀ * Mx * U)
          = (weightedOuterProjCompl My V + weightedOuterProj V) * My * Fᵀ * Mx * U := by
              rw [weightedOuterProj_def, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
                Matrix.add_mul]; simp only [Matrix.mul_assoc]
        _ = (My⁻¹ * My) * Fᵀ * Mx * U := by
              rw [add_comm, weightedOuterProj_add_weightedOuterProjCompl]
        _ = Fᵀ * Mx * U := by rw [nonsing_inv_mul My hMyDet, Matrix.one_mul]
  have h42 : (dK = F * My * V ∧ dL = Fᵀ * Mx * U ∧ dS = Uᵀ * Mx * F * My * V) →
      ∀ W ∈ weightedLowRankTangent Mx My U S V, weightedFrobeniusInner Mx My (dZ - F) W = 0 := by
    rintro ⟨hK_eq, hL_eq, _⟩ W ⟨wU, wS, wV, _, _, rfl⟩
    have hUeq : Uᵀ * Mx * U = 1 := (isQOrthonormal_def Mx U).mp hU
    have hVeq : Vᵀ * My * V = 1 := (isQOrthonormal_def My V).mp hV
    have hdVT : dVᵀ * My * V = 0 := by
      simpa only [transpose_mul, transpose_transpose, transpose_zero, hMyS.eq, Matrix.mul_assoc]
        using congrArg transpose hdV
    have hdUT : dUᵀ * Mx * U = 0 := by
      simpa only [transpose_mul, transpose_transpose, transpose_zero, hMxS.eq, Matrix.mul_assoc]
        using congrArg transpose hdU
    have hdZ_V : (dZ - F) * My * V = 0 := by
      rw [Matrix.sub_mul, Matrix.sub_mul]
      have hdZ_My_V : dZ * My * V = dK := by
        simp only [dZ, dK, Matrix.add_mul]
        calc dU * S * Vᵀ * My * V + U * dS * Vᵀ * My * V + U * S * dVᵀ * My * V
            = dU * S * (Vᵀ * My * V) + U * dS * (Vᵀ * My * V) + U * S * (dVᵀ * My * V) := by
                simp only [Matrix.mul_assoc]
          _ = dU * S + U * dS := by
                rw [hVeq, hdVT, Matrix.mul_one, Matrix.mul_one, Matrix.mul_zero, add_zero]
      rw [hdZ_My_V, hK_eq, sub_self]
    have hdZT_U : (dZ - F)ᵀ * Mx * U = 0 := by
      rw [transpose_sub, Matrix.sub_mul, Matrix.sub_mul]
      have hdZT_Mx_U : dZᵀ * Mx * U = dL := by
        have hdZT : dZᵀ = V * Sᵀ * dUᵀ + V * dSᵀ * Uᵀ + dV * Sᵀ * Uᵀ := by
          simp only [dZ, transpose_add, transpose_mul, transpose_transpose, Matrix.mul_assoc]
        rw [hdZT]; simp only [dL, Matrix.add_mul]
        calc V * Sᵀ * dUᵀ * Mx * U + V * dSᵀ * Uᵀ * Mx * U + dV * Sᵀ * Uᵀ * Mx * U
            = V * Sᵀ * (dUᵀ * Mx * U) + V * dSᵀ * (Uᵀ * Mx * U) + dV * Sᵀ * (Uᵀ * Mx * U) := by
                simp only [Matrix.mul_assoc]
          _ = dV * Sᵀ + V * dSᵀ := by
                rw [hdUT, hUeq, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_one, zero_add, add_comm]
      rw [hdZT_Mx_U, hL_eq, sub_self]
    have hterm1 : weightedFrobeniusInner Mx My (dZ - F) (wU * S * Vᵀ + U * wS * Vᵀ) = 0 := by
      rw [weightedFrobeniusInner_eq_trace_symm hMxS hMyS, ← Matrix.add_mul,
        ← trace_transpose ((dZ - F)ᵀ * Mx * ((wU * S + U * wS) * Vᵀ) * My)]
      simp only [transpose_mul, transpose_transpose, hMxS.eq, hMyS.eq, Matrix.mul_assoc]
      calc (My * (V * ((wU * S + U * wS)ᵀ * (Mx * (dZ - F))))).trace
          = ((wU * S + U * wS)ᵀ * (Mx * ((dZ - F) * My * V))).trace := by
              rw [← Matrix.mul_assoc My V, trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hdZ_V, Matrix.mul_zero, Matrix.mul_zero, trace_zero]
    have hterm2 : weightedFrobeniusInner Mx My (dZ - F) (U * S * wVᵀ) = 0 := by
      rw [weightedFrobeniusInner_eq_trace_symm hMxS hMyS]
      calc ((dZ - F)ᵀ * Mx * (U * S * wVᵀ) * My).trace
          = (((dZ - F)ᵀ * Mx * U) * S * wVᵀ * My).trace := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hdZT_U, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, trace_zero]
    rw [weightedFrobeniusInner_add_right, hterm1, hterm2, add_zero]
  have h21 : (∀ W ∈ weightedLowRankTangent Mx My U S V,
      weightedFrobeniusInner Mx My (dZ - F) W = 0) →
      ∀ W ∈ weightedLowRankTangent Mx My U S V,
        weightedFrobeniusNorm Mx My (dZ - F) ≤ weightedFrobeniusNorm Mx My (W - F) := by
    intro hgal W hW
    have horth := hgal (W - dZ) ((weightedLowRankTangent Mx My U S V).sub_mem hW hdZ_mem)
    refine Real.sqrt_le_sqrt ?_
    rw [show W - F = (dZ - F) + (W - dZ) by abel, weightedFrobeniusNormSq_add hMxS hMyS,
      horth, mul_zero, add_zero]
    exact le_add_of_nonneg_right
      (weightedFrobeniusInner_self_nonneg hMx.posSemidef hMy.posSemidef _)
  tfae_have 1 → 2 := wdlra_min_imp_galerkin hMx hMy F hdZ_mem
  tfae_have 2 → 3 := h23
  tfae_have 3 → 4 := h34
  tfae_have 4 → 2 := h42
  tfae_have 2 → 1 := h21
  tfae_finish

end WeightedTangentAndWDLRA

/-! ### 3. Generalized QR (GQR) and Generalized SVD (GSVD) for Diagonal Weights -/

section GeneralizedQRAndSVD

/-- **Generalized QR (GQR) existence** for diagonal positive-definite weights: when `r ≤ m` and
`∀ i, 0 < d i`, every `K : Matrix (Fin m) (Fin r) ℝ` factors as `K = U * R` with
`IsQOrthonormal (diagonal d) U`, `R` upper triangular, and nonnegative diagonal entries of `R`. -/
theorem exists_gqr_factorization {m r : ℕ} (hrm : r ≤ m) {d : Fin m → ℝ} (hd : ∀ i, 0 < d i)
    (K : Matrix (Fin m) (Fin r) ℝ) :
    ∃ (U : Matrix (Fin m) (Fin r) ℝ) (R : Matrix (Fin r) (Fin r) ℝ),
      IsQOrthonormal (diagonal d) U ∧ R.IsUpperTriangular ∧ (∀ j, 0 ≤ R j j) ∧ U * R = K := by
  let D : Matrix (Fin m) (Fin m) ℝ := diagonal (fun i ↦ Real.sqrt (d i))
  let Dinv : Matrix (Fin m) (Fin m) ℝ := diagonal (fun i ↦ (Real.sqrt (d i))⁻¹)
  have hDDinv : D * Dinv = 1 := by
    rw [diagonal_mul_diagonal]
    convert diagonal_one (n := Fin m) (α := ℝ) with i
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hd i)).ne'
  have hDinvD : Dinv * D = 1 := by
    rw [diagonal_mul_diagonal]
    convert diagonal_one (n := Fin m) (α := ℝ) with i
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hd i)).ne'
  have hDsq : D * D = diagonal d := by
    rw [diagonal_mul_diagonal]
    congr 1; ext i; exact Real.mul_self_sqrt (hd i).le
  obtain ⟨Uhat, R, hUhat, hR_tri, hR_nn, hQR, _⟩ := exists_thin_qr_factorization hrm (D * K)
  refine ⟨Dinv * Uhat, R, ?_, hR_tri, hR_nn, ?_⟩
  · rw [isQOrthonormal_def, transpose_mul, diagonal_transpose, ← hDsq]
    have hDinvD_eq : Dinv * (D * D) * Dinv = 1 := by
      calc Dinv * (D * D) * Dinv = (Dinv * D) * (D * Dinv) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hDinvD, hDDinv, Matrix.mul_one]
    calc Uhatᵀ * Dinv * (D * D) * (Dinv * Uhat)
        = Uhatᵀ * (Dinv * (D * D) * Dinv) * Uhat := by simp only [Matrix.mul_assoc]
      _ = Uhatᵀ * Uhat := by rw [hDinvD_eq, Matrix.mul_one]
      _ = 1 := by simpa only [isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial] using hUhat
  · calc Dinv * Uhat * R = Dinv * (Uhat * R) := by rw [Matrix.mul_assoc]
      _ = Dinv * (D * K) := by rw [← hQR]
      _ = (Dinv * D) * K := by rw [Matrix.mul_assoc]
      _ = K := by rw [hDinvD, Matrix.one_mul]

open scoped Matrix.Norms.Frobenius in
/-- **GSVD isometric correspondence**: for positive diagonal weights `dx, dy`, the weighted
Frobenius norm of `Z` equals the standard Frobenius norm of
`diagonal (Real.sqrt ∘ dx) * Z * diagonal (Real.sqrt ∘ dy)`. -/
theorem weightedFrobeniusNorm_diagonal_eq_frobenius {m n : ℕ}
    {dx : Fin m → ℝ} {dy : Fin n → ℝ} (hdx : ∀ i, 0 < dx i) (hdy : ∀ j, 0 < dy j)
    (Z : Matrix (Fin m) (Fin n) ℝ) :
    weightedFrobeniusNorm (diagonal dx) (diagonal dy) Z =
      ‖diagonal (Real.sqrt ∘ dx) * Z * diagonal (Real.sqrt ∘ dy)‖ := by
  let Dx : Matrix (Fin m) (Fin m) ℝ := diagonal (Real.sqrt ∘ dx)
  let Dy : Matrix (Fin n) (Fin n) ℝ := diagonal (Real.sqrt ∘ dy)
  have hDx : Dxᵀ * Dx = diagonal dx := by
    rw [diagonal_transpose, diagonal_mul_diagonal]
    congr 1; ext i; exact Real.mul_self_sqrt (hdx i).le
  have hDy : Dyᵀ * Dy = diagonal dy := by
    rw [diagonal_transpose, diagonal_mul_diagonal]
    congr 1; ext j; exact Real.mul_self_sqrt (hdy j).le
  have hnorm_sq : weightedFrobeniusNormSq (diagonal dx) (diagonal dy) Z = ‖Dx * Z * Dy‖ ^ 2 := by
    rw [weightedFrobeniusNormSq_def, weightedFrobeniusInner_eq_sum_of_transpose_mul_self hDx hDy,
      diagonal_transpose, ← frobenius_real_inner_eq_sum_mul, real_inner_self_eq_norm_sq]
  rw [weightedFrobeniusNorm_def, hnorm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Back-transformation of a unitary-column matrix `Uhat` by `diagonal (inv ∘ sqrt ∘ d)` produces
a `(diagonal d)`-orthonormal matrix. -/
theorem isQOrthonormal_diagonal_inv_sqrt_mul {m r : ℕ} {d : Fin m → ℝ} (hd : ∀ i, 0 < d i)
    {Uhat : Matrix (Fin m) (Fin r) ℝ} (hUhat : Uhat.IsUnitaryCols) :
    IsQOrthonormal (diagonal d) (diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) * Uhat) := by
  rw [isQOrthonormal_def, transpose_mul, diagonal_transpose]
  have hmid : diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) * diagonal d *
      diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    convert diagonal_one (n := Fin m) (α := ℝ) with i
    have hpos : 0 < Real.sqrt (d i) := Real.sqrt_pos.mpr (hd i)
    calc (Real.sqrt (d i))⁻¹ * d i * (Real.sqrt (d i))⁻¹
        = (Real.sqrt (d i))⁻¹ * (Real.sqrt (d i) * Real.sqrt (d i)) * (Real.sqrt (d i))⁻¹ := by
            rw [Real.mul_self_sqrt (hd i).le]
      _ = 1 := by field_simp [hpos.ne']
  calc Uhatᵀ * diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) * diagonal d *
        (diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) * Uhat)
      = Uhatᵀ * (diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) * diagonal d *
          diagonal (fun i ↦ (Real.sqrt (d i))⁻¹)) * Uhat := by simp only [Matrix.mul_assoc]
    _ = Uhatᵀ * Uhat := by rw [hmid, Matrix.mul_one]
    _ = 1 := by simpa only [isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial] using hUhat

/-- **GSVD back-transformation**: for positive diagonal weights `dx, dy` and unitary-column factors
`Uhat, Vhat`, the back-transformed factors `U = diagonal (inv ∘ sqrt ∘ dx) * Uhat` and
`V = diagonal (inv ∘ sqrt ∘ dy) * Vhat` satisfy `IsQOrthonormal (diagonal dx) U`,
`IsQOrthonormal (diagonal dy) V`, and
`U * S * Vᵀ = diagonal (inv ∘ sqrt ∘ dx) * (Uhat * S * Vhatᵀ) * diagonal (inv ∘ sqrt ∘ dy)`. -/
theorem gsvd_backtransform_of_isUnitaryCols {m n r : ℕ} {dx : Fin m → ℝ} {dy : Fin n → ℝ}
    (hdx : ∀ i, 0 < dx i) (hdy : ∀ j, 0 < dy j)
    {Uhat : Matrix (Fin m) (Fin r) ℝ} {Vhat : Matrix (Fin n) (Fin r) ℝ}
    (hUhat : Uhat.IsUnitaryCols) (hVhat : Vhat.IsUnitaryCols) (S : Matrix (Fin r) (Fin r) ℝ) :
    let U := diagonal (fun i ↦ (Real.sqrt (dx i))⁻¹) * Uhat
    let V := diagonal (fun j ↦ (Real.sqrt (dy j))⁻¹) * Vhat
    IsQOrthonormal (diagonal dx) U ∧ IsQOrthonormal (diagonal dy) V ∧
      U * S * Vᵀ = diagonal (fun i ↦ (Real.sqrt (dx i))⁻¹) * (Uhat * S * Vhatᵀ) *
        diagonal (fun j ↦ (Real.sqrt (dy j))⁻¹) := by
  dsimp only
  refine ⟨isQOrthonormal_diagonal_inv_sqrt_mul hdx hUhat,
    isQOrthonormal_diagonal_inv_sqrt_mul hdy hVhat, ?_⟩
  rw [transpose_mul, diagonal_transpose]; simp only [Matrix.mul_assoc]

/-- The rank-`r` weighted truncated SVD approximant for diagonal weights `dx, dy`:
$Z_r = D_x^{-1/2} \cdot \mathrm{truncatedSVD}_r(D_x^{1/2} W D_y^{1/2}) \cdot D_y^{-1/2}$. -/
noncomputable def weightedTruncatedSVD {m n : ℕ} (dx : Fin m → ℝ) (dy : Fin n → ℝ)
    (W : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  diagonal (fun i ↦ (Real.sqrt (dx i))⁻¹) *
    (diagonal (Real.sqrt ∘ dx) * W * diagonal (Real.sqrt ∘ dy)).truncatedSVD r *
    diagonal (fun j ↦ (Real.sqrt (dy j))⁻¹)

/-- Unfolded definition of `Matrix.weightedTruncatedSVD`. -/
theorem weightedTruncatedSVD_def {m n : ℕ} (dx : Fin m → ℝ) (dy : Fin n → ℝ)
    (W : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) :
    weightedTruncatedSVD dx dy W r =
      diagonal (fun i ↦ (Real.sqrt (dx i))⁻¹) *
        (diagonal (Real.sqrt ∘ dx) * W * diagonal (Real.sqrt ∘ dy)).truncatedSVD r *
        diagonal (fun j ↦ (Real.sqrt (dy j))⁻¹) := rfl

/-- The rank of `weightedTruncatedSVD dx dy W r` is at most `r`. -/
theorem rank_weightedTruncatedSVD_le {m n : ℕ} (dx : Fin m → ℝ) (dy : Fin n → ℝ)
    (W : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) :
    (weightedTruncatedSVD dx dy W r).rank ≤ r := by
  rw [weightedTruncatedSVD_def]
  calc (diagonal (fun i ↦ (Real.sqrt (dx i))⁻¹) *
          (diagonal (Real.sqrt ∘ dx) * W * diagonal (Real.sqrt ∘ dy)).truncatedSVD r *
          diagonal (fun j ↦ (Real.sqrt (dy j))⁻¹)).rank
      ≤ (diagonal (fun i ↦ (Real.sqrt (dx i))⁻¹) *
          (diagonal (Real.sqrt ∘ dx) * W * diagonal (Real.sqrt ∘ dy)).truncatedSVD r).rank :=
          rank_mul_le_left _ _
    _ ≤ ((diagonal (Real.sqrt ∘ dx) * W * diagonal (Real.sqrt ∘ dy)).truncatedSVD r).rank :=
          rank_mul_le_right _ _
    _ ≤ r := rank_truncatedSVD_le _ r

/-- **Optimal weighted low-rank approximation (Eckart–Young–Mirsky for diagonal weights)**:
for positive diagonal weights `dx, dy`, `weightedTruncatedSVD dx dy W r` minimizes
`weightedFrobeniusNorm (diagonal dx) (diagonal dy) (W - Z)` over all `Z` with `Z.rank ≤ r`. -/
theorem weightedFrobeniusNorm_sub_weightedTruncatedSVD_le {m n : ℕ}
    {dx : Fin m → ℝ} {dy : Fin n → ℝ} (hdx : ∀ i, 0 < dx i) (hdy : ∀ j, 0 < dy j)
    (W : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) {Z : Matrix (Fin m) (Fin n) ℝ} (hZ : Z.rank ≤ r) :
    weightedFrobeniusNorm (diagonal dx) (diagonal dy) (W - weightedTruncatedSVD dx dy W r) ≤
      weightedFrobeniusNorm (diagonal dx) (diagonal dy) (W - Z) := by
  open scoped Matrix.Norms.Frobenius in
  let Dx : Matrix (Fin m) (Fin m) ℝ := diagonal (Real.sqrt ∘ dx)
  let Dy : Matrix (Fin n) (Fin n) ℝ := diagonal (Real.sqrt ∘ dy)
  let DxInv : Matrix (Fin m) (Fin m) ℝ := diagonal (fun i ↦ (Real.sqrt (dx i))⁻¹)
  let DyInv : Matrix (Fin n) (Fin n) ℝ := diagonal (fun j ↦ (Real.sqrt (dy j))⁻¹)
  have hDxCancel : Dx * DxInv = 1 := by
    rw [diagonal_mul_diagonal]
    convert diagonal_one (n := Fin m) (α := ℝ) with i
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hdx i)).ne'
  have hDyCancel : DyInv * Dy = 1 := by
    rw [diagonal_mul_diagonal]
    convert diagonal_one (n := Fin n) (α := ℝ) with j
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hdy j)).ne'
  rw [weightedFrobeniusNorm_diagonal_eq_frobenius hdx hdy,
    weightedFrobeniusNorm_diagonal_eq_frobenius hdx hdy]
  have htr : Dx * (W - weightedTruncatedSVD dx dy W r) * Dy =
      (Dx * W * Dy) - (Dx * W * Dy).truncatedSVD r := by
    rw [weightedTruncatedSVD_def, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    calc Dx * (DxInv * (Dx * W * Dy).truncatedSVD r * DyInv) * Dy
        = (Dx * DxInv) * (Dx * W * Dy).truncatedSVD r * (DyInv * Dy) := by
            simp only [Matrix.mul_assoc]
      _ = (Dx * W * Dy).truncatedSVD r := by
          rw [hDxCancel, hDyCancel, Matrix.one_mul, Matrix.mul_one]
  have hZtr : Dx * (W - Z) * Dy = (Dx * W * Dy) - (Dx * Z * Dy) := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  have hZrank : (Dx * Z * Dy).rank ≤ r :=
    (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hZ)
  rw [htr, hZtr]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sub_truncatedSVD_sq (Dx * W * Dy) r]
  exact sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le (Dx * W * Dy) hZrank

end GeneralizedQRAndSVD

/-! ### 4. Concrete `[Nontrivial]` Witnesses on `Fin 2` -/

section Witnesses

/-- **Positive `[Nontrivial]` witness on `Fin 2`**: with non-identity diagonal weights
`M = diagonal ![2, 3]` and rank-1 factor `U = V = [1/√2, 0]ᵀ`, `S = 1`, we have
`IsQOrthonormal M U`, nontrivial weighted Frobenius inner product, and a nonzero matrix belonging
to `weightedLowRankTangent M M U S U`. -/
theorem weightedLowRank_witness_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 3]
    let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (Real.sqrt 2)⁻¹ else 0
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    Nontrivial (Fin 2) ∧ M.PosDef ∧ M ≠ 1 ∧ IsQOrthonormal M U ∧
      weightedFrobeniusInner M M W W = 4 ∧ W ≠ 0 ∧ W ∈ weightedLowRankTangent M M U S U := by
  dsimp only
  let M : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 3]
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (Real.sqrt 2)⁻¹ else 0
  let S : Matrix (Fin 1) (Fin 1) ℝ := 1
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  have hMpd : M.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hMne : M ≠ 1 := fun h ↦ by
    have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) h; simp [M] at h00
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hU : IsQOrthonormal M U := by
    rw [isQOrthonormal_def]; ext i j; fin_cases i; fin_cases j
    have hval : (Uᵀ * M * U) 0 0 = (Real.sqrt 2)⁻¹ * 2 * (Real.sqrt 2)⁻¹ := by
      simp [M, U, Matrix.mul_apply]
    rw [Fin.zero_eta, Matrix.one_apply_eq, hval]
    field_simp [h2]; linarith
  have hWne : W ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) h; simp [W] at h00
  have hinner : weightedFrobeniusInner M M W W = 4 := by
    simp only [weightedFrobeniusInner_def, M, W, Matrix.mul_apply, diagonal_apply, of_apply,
      Fin.sum_univ_two, Fin.isValue]
    norm_num
  have hmem : W ∈ weightedLowRankTangent M M U S U := by
    let dS₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
    refine ⟨0, dS₀, 0, by simp, by simp, ?_⟩
    ext i j; fin_cases i <;> fin_cases j
    · have hval : ((0 : Matrix (Fin 2) (Fin 1) ℝ) * S * Uᵀ + U * dS₀ * Uᵀ +
          U * S * (0 : Matrix (Fin 2) (Fin 1) ℝ)ᵀ) 0 0 =
          (Real.sqrt 2)⁻¹ * 2 * (Real.sqrt 2)⁻¹ := by
        simp [U, dS₀, Matrix.mul_apply]
      rw [Fin.zero_eta, hval]
      simp only [W, of_apply, and_self, ite_true]
      field_simp [h2]; linarith
    · simp [W, U, dS₀, Matrix.mul_apply]
    · simp [W, U, dS₀, Matrix.mul_apply]
    · simp [W, U, dS₀, Matrix.mul_apply]
  exact ⟨inferInstance, hMpd, hMne, hU, hinner, hWne, hmem⟩

/-- **Negative `[Nontrivial]` witness on `Fin 2`**: with `M = diagonal ![2, 3]` and
`U = [1/√2, 0]ᵀ`, `S = 1`, the matrix `e₁ e₁ᵀ` does not lie in
`weightedLowRankTangent M M U S U`. -/
theorem not_mem_weightedLowRankTangent_witness_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 3]
    let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (Real.sqrt 2)⁻¹ else 0
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let E₁₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
    E₁₁ ∉ weightedLowRankTangent M M U S U := by
  dsimp only
  rintro ⟨dU, dS, dV, _, _, hEq⟩
  have h11 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 1 1) hEq
  simp [Matrix.mul_apply, transpose_apply] at h11

end Witnesses

end Matrix
