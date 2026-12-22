module

public import PaperLib.Statistics.Whitening.RotationalFreedom
public import TauCeti.Analysis.Matrix.LDL
public import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Canonical Whitening Procedures and Cholesky Triangular Uniqueness

Definitions and structural identities for the five canonical whitening procedures: ZCA-Mahalanobis,
PCA, Cholesky, ZCA-cor, and PCA-cor whitening.

## Main declarations

- `Matrix.zcaWhiten`: ZCA-Mahalanobis whitening matrix $W^{\mathrm{ZCA}} = \Sigma^{-1/2}$ with its
  cross-moment and orthogonal-factor identities (`Matrix.PosDef.zcaWhiten_spec`).
- `Matrix.IsSortedEigenDecomp` and `Matrix.pcaWhiten`: sorted orthogonal eigendecomposition
  $\Sigma = U \Lambda U^T$ ($\Lambda_{ii}$ antitone) and PCA whitening
  $W^{\mathrm{PCA}} = \Lambda^{-1/2} U^T$, including canonical existence on `Fin d`, the rotation
  link $W^{\mathrm{ZCA}} = U W^{\mathrm{PCA}}$, and cross-moment formulas
  (`Matrix.PosDef.pcaWhiten_spec`).
- `Matrix.choleskyPrecFactor` and `Matrix.choleskyWhiten`: the unique lower-triangular
  positive-diagonal Cholesky factor $L$ of $\Sigma^{-1}$ ($L L^T = \Sigma^{-1}$) and Cholesky
  whitening matrix $W^{\mathrm{Chol}} = L^T$, together with QR factorization of
  $W^{\mathrm{ZCA}}$, scale invariance, exact characterization by lower-triangular
  positive-diagonal $\Phi$ or $\Psi$, and unit top-coordinate cross-correlation
  $\Psi_{\top, \top} = 1$.
- `Matrix.zcaCorrWhiten` and `Matrix.pcaCorrWhiten`: ZCA-cor whitening
  $W^{\mathrm{ZCA\text{-}cor}} = P^{-1/2} V^{-1/2}$ and PCA-cor whitening
  $W^{\mathrm{PCA\text{-}cor}} = \Theta^{-1/2} G^T V^{-1/2}$, with
  $W^{\mathrm{ZCA\text{-}cor}} = G W^{\mathrm{PCA\text{-}cor}}$ and cross-moment identities.
-/

@[expose] public section

open scoped Matrix MatrixOrder

namespace Matrix

/-! ### 1. ZCA-Mahalanobis whitening -/

/-- The ZCA-Mahalanobis whitening matrix `W^{ZCA} = S^{-1/2}`. -/
noncomputable def zcaWhiten {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  posDefInvSqrt S

theorem zcaWhiten_def {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) :
    zcaWhiten S = posDefInvSqrt S :=
  rfl

/-- For positive-definite `S`, `zcaWhiten S` is a whitening matrix of `S`. -/
theorem PosDef.isWhiteningMatrix_zcaWhiten {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    IsWhiteningMatrix S (zcaWhiten S) :=
  (hS.isWhiteningMatrix_and_posDef_iff.mpr rfl).1

/-- ZCA sphering matrix, cross-covariance, cross-correlation, and orthogonal rotation factors. -/
theorem PosDef.zcaWhiten_spec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    IsWhiteningMatrix S (zcaWhiten S) ∧
    (zcaWhiten S).PosDef ∧
    whitenCrossCov S (zcaWhiten S) = covSqrt S ∧
    whitenCrossCorr S (zcaWhiten S) = covSqrt S * varDiagInvSqrt S ∧
    whitenRotCov S (zcaWhiten S) = 1 ∧
    whitenRotCorr S (zcaWhiten S) = (whitenLinkOrth S)ᵀ := by
  have hQ₁ : whitenRotCov S (zcaWhiten S) = 1 := by
    simpa [zcaWhiten] using hS.whitenRotCov_mul_posDefInvSqrt_cancel 1
  have hΦ : whitenCrossCov S (zcaWhiten S) = covSqrt S := by
    rw [hS.whitenCrossCov_eq_whitenRotCov_mul_sqrt, hQ₁, one_mul]
  have hΨ : whitenCrossCorr S (zcaWhiten S) = covSqrt S * varDiagInvSqrt S := by
    rw [whitenCrossCorr_eq_whitenCrossCov_mul_varDiagInvSqrt, hΦ]
  have hQ₂ : whitenRotCorr S (zcaWhiten S) = (whitenLinkOrth S)ᵀ := by
    rw [hS.whitenRotCorr_eq_whitenRotCov_mul_transpose_whitenLinkOrth, hQ₁, one_mul]
  exact ⟨hS.isWhiteningMatrix_zcaWhiten, hS.posDef_posDefInvSqrt, hΦ, hΨ, hQ₁, hQ₂⟩

/-! ### 2. Sorted eigendecompositions and PCA whitening -/

/-- `IsSortedEigenDecomp S lam U` states that `U` is an orthogonal matrix of eigenvectors and `lam`
is an antitone (monotonically decreasing) eigenvalue profile satisfying `S = U * diag(lam) * Uᵀ`. -/
def IsSortedEigenDecomp {ι : Type*} [Fintype ι] [DecidableEq ι] [Preorder ι]
    (S : Matrix ι ι ℝ) (lam : ι → ℝ) (U : Matrix ι ι ℝ) : Prop :=
  U ∈ orthogonalGroup ι ℝ ∧ Antitone lam ∧ S = U * Matrix.diagonal lam * Uᵀ

theorem isSortedEigenDecomp_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Preorder ι]
    (S : Matrix ι ι ℝ) (lam : ι → ℝ) (U : Matrix ι ι ℝ) :
    IsSortedEigenDecomp S lam U ↔
      U ∈ orthogonalGroup ι ℝ ∧ Antitone lam ∧ S = U * Matrix.diagonal lam * Uᵀ :=
  Iff.rfl

@[simp, grind =]
theorem isSortedEigenDecomp_iff {ι : Type*} [Fintype ι] [DecidableEq ι] [Preorder ι]
    {S : Matrix ι ι ℝ} {lam : ι → ℝ} {U : Matrix ι ι ℝ} :
    IsSortedEigenDecomp S lam U ↔
      U ∈ orthogonalGroup ι ℝ ∧ Antitone lam ∧ S = U * Matrix.diagonal lam * Uᵀ :=
  Iff.rfl

/-- Every Hermitian (in particular, every positive-definite) `d × d` real matrix admits a sorted
orthogonal eigendecomposition `S = U * diag(lam) * Uᵀ` with `Antitone lam`. -/
theorem IsHermitian.exists_isSortedEigenDecomp {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) :
    ∃ (lam : Fin d → ℝ) (U : Matrix (Fin d) (Fin d) ℝ), IsSortedEigenDecomp S lam U := by
  let eCard : Fin d ≃ Fin (Fintype.card (Fin d)) := finCongr (Fintype.card_fin d).symm
  let σ : Fin d ≃ Fin (Fintype.card (Fin d)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))).symm
  let τ : Fin d ≃ Fin d := σ.trans eCard.symm
  let lam : Fin d → ℝ := fun i ↦ hS.eigenvalues₀ (eCard i)
  let U₀ : Matrix (Fin d) (Fin d) ℝ := (hS.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let U : Matrix (Fin d) (Fin d) ℝ := U₀.submatrix id τ.symm
  have hanti : Antitone lam := fun i j hij ↦
    hS.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hij)
  have hU₀ : U₀ ∈ orthogonalGroup (Fin d) ℝ := hS.eigenvectorUnitary.property
  have hU : U ∈ orthogonalGroup (Fin d) ℝ := by
    rw [mem_orthogonalGroup_iff]
    ext i j
    have hU₀t : U₀ * U₀ᵀ = 1 := by rwa [mem_orthogonalGroup_iff] at hU₀
    have h := congrArg (fun M ↦ M i j) hU₀t
    simp only [U, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq] at h ⊢
    rw [← Equiv.sum_comp τ.symm] at h
    exact h
  have heig : ∀ k : Fin d, lam (τ k) = hS.eigenvalues k := by
    intro k
    simp [lam, τ, σ, IsHermitian.eigenvalues]
  have hdecomp : S = U * Matrix.diagonal lam * Uᵀ := by
    have hspec : S = U₀ * Matrix.diagonal hS.eigenvalues * U₀ᵀ := by
      simpa [U₀, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial] using hS.spectral_theorem
    rw [hspec]
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [U, Matrix.mul_diagonal, transpose_apply, submatrix_apply, id_eq]
    rw [← Equiv.sum_comp τ.symm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact congrArg (fun x ↦ U₀ i (τ.symm k) * x * U₀ j (τ.symm k))
      (by rw [← heig, τ.apply_symm_apply])
  exact ⟨lam, U, hU, hanti, hdecomp⟩

/-- Every positive-definite `d × d` real matrix admits a sorted orthogonal eigendecomposition
`S = U * diag(lam) * Uᵀ` with `Antitone lam`. -/
theorem PosDef.exists_isSortedEigenDecomp {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) :
    ∃ (lam : Fin d → ℝ) (U : Matrix (Fin d) (Fin d) ℝ), IsSortedEigenDecomp S lam U :=
  hS.isHermitian.exists_isSortedEigenDecomp

/-- Every eigenvalue in a sorted eigendecomposition of positive-definite `S` is positive. -/
theorem IsSortedEigenDecomp.eigenvalues_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Preorder ι]
    {S : Matrix ι ι ℝ} {lam : ι → ℝ} {U : Matrix ι ι ℝ}
    (hS : S.PosDef) (heig : IsSortedEigenDecomp S lam U) (i : ι) :
    0 < lam i := by
  rcases heig with ⟨hU, _, hdecomp⟩
  have hUtU : Uᵀ * U = 1 := by rwa [mem_orthogonalGroup_iff'] at hU
  have hdiag_eq : Uᵀ * S * U = Matrix.diagonal lam := by
    rw [hdecomp]
    calc Uᵀ * (U * Matrix.diagonal lam * Uᵀ) * U
      _ = (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * U) := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal lam := by rw [hUtU, one_mul, mul_one]
  have hu : IsUnit U := by
    rw [isUnit_iff_isUnit_det]
    have hdet : U.det * U.det = 1 := by
      simpa [det_mul, det_transpose] using congrArg Matrix.det hUtU
    exact IsUnit.of_mul_eq_one U.det hdet
  have hpd : (Matrix.diagonal lam).PosDef := by
    rw [← hdiag_eq]
    have hform : Uᵀ * S * U = star U * S * U := by
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    rw [hform]
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hu (x := S)).mpr hS
  simpa using hpd.diag_pos (i := i)

/-- Spectral formula `covSqrt S = U * diag(√lam) * Uᵀ` for a sorted eigendecomposition. -/
theorem IsSortedEigenDecomp.covSqrt_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Preorder ι]
    {S : Matrix ι ι ℝ} {lam : ι → ℝ} {U : Matrix ι ι ℝ}
    (hS : S.PosDef) (heig : IsSortedEigenDecomp S lam U) :
    covSqrt S = U * Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) * Uᵀ := by
  have hpos : ∀ i, 0 < lam i := heig.eigenvalues_pos hS
  rcases heig with ⟨hU, _, hdecomp⟩
  let B := U * Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) * Uᵀ
  have hBpsd : B.PosSemidef := by
    have hd : (Matrix.diagonal fun i ↦ Real.sqrt (lam i)).PosSemidef :=
      PosSemidef.diagonal fun _ ↦ Real.sqrt_nonneg _
    simpa [B, conjTranspose_eq_transpose_of_trivial] using hd.mul_mul_conjTranspose_same U
  have hUtU : Uᵀ * U = 1 := by rwa [mem_orthogonalGroup_iff'] at hU
  have hBsq : B * B = S := by
    have hd2 : Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) *
        Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) = Matrix.diagonal lam := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Real.mul_self_sqrt (hpos i).le]
      · simp [hij]
    calc B * B
      _ = U * (Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) * (Uᵀ * U) *
            Matrix.diagonal (fun i ↦ Real.sqrt (lam i))) * Uᵀ := by simp [B, Matrix.mul_assoc]
      _ = S := by rw [hUtU, mul_one, hd2, ← hdecomp]
  exact ((hS.posSemidef.eq_covSqrt_iff hBpsd).mpr hBsq).symm

/-- Spectral formula `posDefInvSqrt S = U * diag((√lam)⁻¹) * Uᵀ` for positive-definite `S`. -/
theorem IsSortedEigenDecomp.posDefInvSqrt_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Preorder ι]
    {S : Matrix ι ι ℝ} {lam : ι → ℝ} {U : Matrix ι ι ℝ}
    (hS : S.PosDef) (heig : IsSortedEigenDecomp S lam U) :
    posDefInvSqrt S = U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ := by
  have hpos : ∀ i, 0 < lam i := heig.eigenvalues_pos hS
  have hsqrt := heig.covSqrt_eq hS
  rcases heig with ⟨hU, _, _⟩
  have hUtU : Uᵀ * U = 1 := by rwa [mem_orthogonalGroup_iff'] at hU
  have hUUt : U * Uᵀ = 1 := by rwa [mem_orthogonalGroup_iff] at hU
  have hdd : Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) *
      Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [(Real.sqrt_pos.mpr (hpos i)).ne']
    · simp [hij]
  have hmul : covSqrt S * (U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ) = 1 := by
    rw [hsqrt]
    calc (U * Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) * Uᵀ) *
          (U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ)
      _ = U * (Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) * (Uᵀ * U) *
            Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹)) * Uᵀ := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hUtU, mul_one, hdd, mul_one, hUUt]
  exact inv_eq_right_inv hmul

/-- The PCA whitening matrix `W^{PCA} = Λ^{-1/2} * Uᵀ`. -/
noncomputable def pcaWhiten {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℝ) (U : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ

theorem pcaWhiten_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℝ) (U : Matrix ι ι ℝ) :
    pcaWhiten lam U = Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ :=
  rfl

@[simp, grind =]
theorem pcaWhiten_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℝ) (U : Matrix ι ι ℝ) (i j : ι) :
    pcaWhiten lam U i j = (Real.sqrt (lam i))⁻¹ * U j i := by
  simp [pcaWhiten]

/-- PCA whitening identities and the rotation relation `W^{ZCA} = U * W^{PCA}`. -/
theorem PosDef.pcaWhiten_spec {ι : Type*} [Fintype ι] [DecidableEq ι] [Preorder ι]
    {S : Matrix ι ι ℝ} {lam : ι → ℝ} {U : Matrix ι ι ℝ}
    (hS : S.PosDef) (heig : IsSortedEigenDecomp S lam U) :
    IsWhiteningMatrix S (pcaWhiten lam U) ∧
    zcaWhiten S = U * pcaWhiten lam U ∧
    whitenCrossCov S (pcaWhiten lam U) =
      Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) * Uᵀ ∧
    whitenCrossCorr S (pcaWhiten lam U) =
      Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) * Uᵀ * varDiagInvSqrt S ∧
    whitenRotCov S (pcaWhiten lam U) = Uᵀ ∧
    whitenRotCorr S (pcaWhiten lam U) = Uᵀ * (whitenLinkOrth S)ᵀ := by
  have hpos : ∀ i, 0 < lam i := heig.eigenvalues_pos hS
  have hinv := heig.posDefInvSqrt_eq hS
  have hsqrt := heig.covSqrt_eq hS
  have hU : U ∈ orthogonalGroup ι ℝ := heig.1
  have hUt : Uᵀ ∈ orthogonalGroup ι ℝ := by
    have hUtU : Uᵀ * U = 1 := by rwa [mem_orthogonalGroup_iff'] at hU
    rwa [mem_orthogonalGroup_iff, transpose_transpose]
  have hUtU : Uᵀ * U = 1 := by rwa [mem_orthogonalGroup_iff'] at hU
  have hzca_rel : zcaWhiten S = U * pcaWhiten lam U := by
    rw [zcaWhiten, hinv, pcaWhiten, Matrix.mul_assoc]
  have hUt_zca : pcaWhiten lam U = Uᵀ * posDefInvSqrt S := by
    rw [hinv, pcaWhiten]
    calc Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ
      _ = (Uᵀ * U) * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ := by
        rw [hUtU, one_mul]
      _ = Uᵀ * (U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ) := by
        simp [Matrix.mul_assoc]
  have hW : IsWhiteningMatrix S (pcaWhiten lam U) := by
    rw [hUt_zca]
    exact hS.isWhiteningMatrix_of_mem_orthogonalGroup_cov hUt
  have hQ₁ : whitenRotCov S (pcaWhiten lam U) = Uᵀ := by
    rw [hUt_zca]
    exact hS.whitenRotCov_mul_posDefInvSqrt_cancel Uᵀ
  have hΦ : whitenCrossCov S (pcaWhiten lam U) =
      Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) * Uᵀ := by
    rw [hS.whitenCrossCov_eq_whitenRotCov_mul_sqrt, hQ₁, hsqrt]
    calc Uᵀ * (U * Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) * Uᵀ)
      _ = (Uᵀ * U) * Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) * Uᵀ := by
        simp [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) * Uᵀ := by rw [hUtU, one_mul]
  have hΨ : whitenCrossCorr S (pcaWhiten lam U) =
      Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) * Uᵀ * varDiagInvSqrt S := by
    rw [whitenCrossCorr_eq_whitenCrossCov_mul_varDiagInvSqrt, hΦ]
  have hQ₂ : whitenRotCorr S (pcaWhiten lam U) = Uᵀ * (whitenLinkOrth S)ᵀ := by
    rw [hS.whitenRotCorr_eq_whitenRotCov_mul_transpose_whitenLinkOrth, hQ₁]
  exact ⟨hW, hzca_rel, hΦ, hΨ, hQ₁, hQ₂⟩

/-! ### 3. Cholesky whitening, scale invariance, and triangular uniqueness -/

section Cholesky

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]

/-- The unique lower-triangular positive-diagonal Cholesky factor `L` of the precision matrix `S⁻¹`
satisfying `L * Lᵀ = S⁻¹`. -/
noncomputable def choleskyPrecFactor {S : Matrix ι ι ℝ} (hS : S.PosDef) : Matrix ι ι ℝ :=
  LDL.lower hS.inv * Matrix.diagonal fun i ↦ Real.sqrt (LDL.diagEntries hS.inv i)

theorem choleskyPrecFactor_def {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    choleskyPrecFactor hS =
      LDL.lower hS.inv * Matrix.diagonal fun i ↦ Real.sqrt (LDL.diagEntries hS.inv i) :=
  rfl

/-- The precision Cholesky factor `choleskyPrecFactor hS` is lower triangular. -/
theorem isLowerTriangular_choleskyPrecFactor {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (choleskyPrecFactor hS).IsLowerTriangular :=
  (LDL.isLowerTriangular_lower hS.inv).mul (blockTriangular_diagonal _)

/-- The precision Cholesky factor `choleskyPrecFactor hS` has strictly positive diagonal. -/
theorem choleskyPrecFactor_diag_pos {S : Matrix ι ι ℝ} (hS : S.PosDef) (i : ι) :
    0 < choleskyPrecFactor hS i i := by
  rw [choleskyPrecFactor, Matrix.mul_diagonal]
  simpa [LDL.lower_apply_diag hS.inv i] using Real.sqrt_pos.mpr (LDL.diagEntries_pos hS.inv i)

/-- Precision Cholesky factorization `choleskyPrecFactor hS * (choleskyPrecFactor hS)ᵀ = S⁻¹`. -/
theorem choleskyPrecFactor_mul_transpose {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    choleskyPrecFactor hS * (choleskyPrecFactor hS)ᵀ = S⁻¹ := by
  have hdsq : Matrix.diagonal (fun i ↦ Real.sqrt (LDL.diagEntries hS.inv i)) *
      Matrix.diagonal (fun i ↦ Real.sqrt (LDL.diagEntries hS.inv i)) = LDL.diag hS.inv := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [LDL.diag, Real.mul_self_sqrt (LDL.diagEntries_pos hS.inv i).le]
    · simp [LDL.diag, hij]
  calc choleskyPrecFactor hS * (choleskyPrecFactor hS)ᵀ
    _ = LDL.lower hS.inv *
        (Matrix.diagonal (fun i ↦ Real.sqrt (LDL.diagEntries hS.inv i)) *
          Matrix.diagonal (fun i ↦ Real.sqrt (LDL.diagEntries hS.inv i))) *
        (LDL.lower hS.inv)ᵀ := by
      simp only [choleskyPrecFactor, transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
    _ = S⁻¹ := by
      rw [hdsq]
      simpa [conjTranspose_eq_transpose_of_trivial] using LDL.lower_conj_diag hS.inv

theorem eq_choleskyPrecFactor_iff {S L : Matrix ι ι ℝ} (hS : S.PosDef) :
    L = choleskyPrecFactor hS ↔
      L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ L * Lᵀ = S⁻¹ := by
  constructor
  · rintro rfl
    exact ⟨isLowerTriangular_choleskyPrecFactor hS, choleskyPrecFactor_diag_pos hS,
      choleskyPrecFactor_mul_transpose hS⟩
  · rintro ⟨hLtri, hLpos, hLL⟩
    exact hLtri.eq_of_mul_transpose_self_eq (isLowerTriangular_choleskyPrecFactor hS)
      hLpos (choleskyPrecFactor_diag_pos hS)
      (hLL.trans (choleskyPrecFactor_mul_transpose hS).symm)

/-- The Cholesky whitening matrix `W^{Chol} = Lᵀ`, where `L * Lᵀ = S⁻¹` is the precision Cholesky
factor. -/
noncomputable def choleskyWhiten {S : Matrix ι ι ℝ} (hS : S.PosDef) : Matrix ι ι ℝ :=
  (choleskyPrecFactor hS)ᵀ

theorem choleskyWhiten_def {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    choleskyWhiten hS = (choleskyPrecFactor hS)ᵀ :=
  rfl

private lemma isUnit_det_choleskyPrecFactor {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    IsUnit (choleskyPrecFactor hS).det := by
  rw [det_of_isLowerTriangular (choleskyPrecFactor hS) (isLowerTriangular_choleskyPrecFactor hS),
    isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (choleskyPrecFactor_diag_pos hS i).ne'

/-- Cholesky whitening identities and inverse-factor cross-covariance formula `Φ = Lᵀ S = L⁻¹`. -/
theorem PosDef.choleskyWhiten_spec {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    IsWhiteningMatrix S (choleskyWhiten hS) ∧
    (choleskyWhiten hS).IsUpperTriangular ∧
    whitenCrossCov S (choleskyWhiten hS) = (choleskyPrecFactor hS)ᵀ * S ∧
    whitenCrossCov S (choleskyWhiten hS) = (choleskyPrecFactor hS)⁻¹ ∧
    (whitenCrossCov S (choleskyWhiten hS)).IsLowerTriangular ∧
    (∀ i, 0 < whitenCrossCov S (choleskyWhiten hS) i i) ∧
    whitenCrossCorr S (choleskyWhiten hS) = (choleskyPrecFactor hS)ᵀ * S * varDiagInvSqrt S ∧
    whitenRotCov S (choleskyWhiten hS) = (choleskyPrecFactor hS)ᵀ * covSqrt S ∧
    whitenRotCorr S (choleskyWhiten hS) =
      (choleskyPrecFactor hS)ᵀ * varDiagSqrt S * covSqrt (covToCorr S) ∧
    whitenCrossCorr S (choleskyWhiten hS) =
      (choleskyPrecFactor hS)⁻¹ * varDiagInvSqrt S := by
  let L := choleskyPrecFactor hS
  have hW : IsWhiteningMatrix S (choleskyWhiten hS) := by
    rw [hS.isWhiteningMatrix_iff_transpose_mul_self_eq_inv, choleskyWhiten, transpose_transpose]
    exact choleskyPrecFactor_mul_transpose hS
  have hup : (choleskyWhiten hS).IsUpperTriangular :=
    (isLowerTriangular_choleskyPrecFactor hS).transpose
  have hLdet : IsUnit L.det := isUnit_det_choleskyPrecFactor hS
  have hΦeq : Lᵀ * S = L⁻¹ := by
    have hmul : (Lᵀ * S) * L = 1 := by
      have h1 : S * (L * Lᵀ) = 1 := by
        rw [choleskyPrecFactor_mul_transpose hS,
          mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne')]
      have hLtdet : IsUnit Lᵀ.det := by simpa [det_transpose] using hLdet
      calc (Lᵀ * S) * L
        _ = (Lᵀ * S * L) * (Lᵀ * (Lᵀ)⁻¹) := by rw [mul_nonsing_inv _ hLtdet, mul_one]
        _ = Lᵀ * (S * (L * Lᵀ)) * (Lᵀ)⁻¹ := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [h1, mul_one, mul_nonsing_inv _ hLtdet]
    exact (inv_eq_left_inv hmul).symm
  let _ : Invertible L := invertibleOfRightInverse L L⁻¹ (mul_nonsing_inv L hLdet)
  have hLinv_tri : (L⁻¹).IsLowerTriangular :=
    blockTriangular_inv_of_blockTriangular (isLowerTriangular_choleskyPrecFactor hS)
  have hLinv_pos : ∀ i, 0 < (L⁻¹) i i := by
    intro i
    have hdiag_prod : (L⁻¹ * L) i i = (L⁻¹) i i * L i i :=
      mul_apply_diag_of_isLowerTriangular hLinv_tri (isLowerTriangular_choleskyPrecFactor hS) i
    rw [nonsing_inv_mul _ hLdet, one_apply_eq] at hdiag_prod
    nlinarith [choleskyPrecFactor_diag_pos hS i]
  refine ⟨hW, hup, rfl, hΦeq, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · rw [whitenCrossCov_def, choleskyWhiten, hΦeq]
    exact hLinv_tri
  · intro i
    rw [whitenCrossCov_def, choleskyWhiten, hΦeq]
    exact hLinv_pos i
  · rw [whitenCrossCorr_eq_whitenCrossCov_mul_varDiagInvSqrt, choleskyWhiten, whitenCrossCov_def,
      hΦeq]

/-- QR factorization of `zcaWhiten S`: `W^{ZCA} = (S^{1/2} * L) * W^{Chol}` with `S^{1/2} * L`
orthogonal and `W^{Chol} = Lᵀ` upper-triangular with positive diagonal. -/
theorem PosDef.zcaWhiten_qr_cholesky {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    covSqrt S * choleskyPrecFactor hS ∈ orthogonalGroup ι ℝ ∧
    (choleskyWhiten hS).IsUpperTriangular ∧
    (∀ i, 0 < choleskyWhiten hS i i) ∧
    zcaWhiten S = (covSqrt S * choleskyPrecFactor hS) * choleskyWhiten hS := by
  have hQ : covSqrt S * choleskyPrecFactor hS ∈ orthogonalGroup ι ℝ := by
    rw [mem_orthogonalGroup_iff]
    calc (covSqrt S * choleskyPrecFactor hS) * (covSqrt S * choleskyPrecFactor hS)ᵀ
      _ = covSqrt S * (choleskyPrecFactor hS * (choleskyPrecFactor hS)ᵀ) * covSqrt S := by
        simp [transpose_mul, (isSymm_covSqrt S).eq, Matrix.mul_assoc]
      _ = covSqrt S * (posDefInvSqrt S * posDefInvSqrt S) * covSqrt S := by
        rw [choleskyPrecFactor_mul_transpose hS, hS.posDefInvSqrt_mul_self]
      _ = 1 := by
        calc covSqrt S * (posDefInvSqrt S * posDefInvSqrt S) * covSqrt S
          _ = (covSqrt S * posDefInvSqrt S) * (posDefInvSqrt S * covSqrt S) := by
            simp [Matrix.mul_assoc]
          _ = 1 := by rw [hS.covSqrt_mul_posDefInvSqrt, one_mul, hS.posDefInvSqrt_mul_covSqrt]
  have hfac : zcaWhiten S = (covSqrt S * choleskyPrecFactor hS) * choleskyWhiten hS := by
    calc zcaWhiten S
      _ = (covSqrt S * posDefInvSqrt S) * posDefInvSqrt S := by
        rw [zcaWhiten, hS.covSqrt_mul_posDefInvSqrt, one_mul]
      _ = covSqrt S * S⁻¹ := by rw [Matrix.mul_assoc, hS.posDefInvSqrt_mul_self]
      _ = (covSqrt S * choleskyPrecFactor hS) * choleskyWhiten hS := by
        rw [← choleskyPrecFactor_mul_transpose hS, choleskyWhiten, Matrix.mul_assoc]
  exact ⟨hQ, (isLowerTriangular_choleskyPrecFactor hS).transpose,
    fun i ↦ choleskyPrecFactor_diag_pos hS i, hfac⟩

/-- Scale invariance of Cholesky whitening: the precision Cholesky factor of `covToCorr S` is
`varDiagSqrt S * choleskyPrecFactor hS`, so Cholesky whitening applied to standardized variables
coincides identically with `choleskyWhiten hS`. -/
theorem PosDef.choleskyWhiten_scale_invariant {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    choleskyPrecFactor hS.posDef_covToCorr = varDiagSqrt S * choleskyPrecFactor hS ∧
    choleskyWhiten hS.posDef_covToCorr * varDiagInvSqrt S = choleskyWhiten hS := by
  have htri : (varDiagSqrt S * choleskyPrecFactor hS).IsLowerTriangular :=
    (blockTriangular_diagonal _).mul (isLowerTriangular_choleskyPrecFactor hS)
  have hpos : ∀ i, 0 < (varDiagSqrt S * choleskyPrecFactor hS) i i := by
    intro i
    rw [varDiagSqrt_def, Matrix.diagonal_mul]
    exact mul_pos (Real.sqrt_pos.mpr hS.diag_pos) (choleskyPrecFactor_diag_pos hS i)
  have hgram : (varDiagSqrt S * choleskyPrecFactor hS) *
      (varDiagSqrt S * choleskyPrecFactor hS)ᵀ = (covToCorr S)⁻¹ := by
    calc (varDiagSqrt S * choleskyPrecFactor hS) * (varDiagSqrt S * choleskyPrecFactor hS)ᵀ
      _ = varDiagSqrt S * (choleskyPrecFactor hS * (choleskyPrecFactor hS)ᵀ) * varDiagSqrt S := by
        simp [transpose_mul, (isSymm_varDiagSqrt S).eq, Matrix.mul_assoc]
      _ = (covToCorr S)⁻¹ := by rw [choleskyPrecFactor_mul_transpose hS, hS.inv_covToCorr]
  have hfac : choleskyPrecFactor hS.posDef_covToCorr = varDiagSqrt S * choleskyPrecFactor hS :=
    ((eq_choleskyPrecFactor_iff hS.posDef_covToCorr).mpr ⟨htri, hpos, hgram⟩).symm
  refine ⟨hfac, ?_⟩
  rw [choleskyWhiten, hfac, transpose_mul, (isSymm_varDiagSqrt S).eq, Matrix.mul_assoc,
    hS.varDiagSqrt_mul_varDiagInvSqrt, mul_one, ← choleskyWhiten_def]

/-- Exact structural characterization of Cholesky whitening via lower-triangular positive-diagonal
cross-covariance `Φ = W * S`. -/
theorem PosDef.eq_choleskyWhiten_iff_lowerTriangular_whitenCrossCov
    {S W : Matrix ι ι ℝ} (hS : S.PosDef) (hW : IsWhiteningMatrix S W) :
    W = choleskyWhiten hS ↔
      (whitenCrossCov S W).IsLowerTriangular ∧ ∀ i, 0 < whitenCrossCov S W i i := by
  constructor
  · rintro rfl
    exact ⟨(hS.choleskyWhiten_spec).2.2.2.2.1, (hS.choleskyWhiten_spec).2.2.2.2.2.1⟩
  · rintro ⟨htri, hpos⟩
    have hΦdet : IsUnit (whitenCrossCov S W).det := by
      rw [det_of_isLowerTriangular _ htri, isUnit_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hpos i).ne'
    let _ : Invertible (whitenCrossCov S W) :=
      invertibleOfRightInverse _ _ (mul_nonsing_inv _ hΦdet)
    let L : Matrix ι ι ℝ := (whitenCrossCov S W)⁻¹
    have hLtri : L.IsLowerTriangular := blockTriangular_inv_of_blockTriangular htri
    have hLpos : ∀ i, 0 < L i i := by
      intro i
      have hp : (L * whitenCrossCov S W) i i = L i i * whitenCrossCov S W i i :=
        mul_apply_diag_of_isLowerTriangular hLtri htri i
      rw [nonsing_inv_mul _ hΦdet, one_apply_eq] at hp
      nlinarith [hpos i]
    have hLW : L = Wᵀ := by
      have hmul : Wᵀ * whitenCrossCov S W = 1 := by
        rw [whitenCrossCov_def, ← Matrix.mul_assoc,
          (hS.isWhiteningMatrix_iff_transpose_mul_self_eq_inv).mp hW,
          nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne')]
      exact inv_eq_left_inv hmul
    have hLL : L * Lᵀ = S⁻¹ := by
      rw [hLW, transpose_transpose]
      exact (hS.isWhiteningMatrix_iff_transpose_mul_self_eq_inv).mp hW
    have hLeq : L = choleskyPrecFactor hS :=
      (eq_choleskyPrecFactor_iff hS).mpr ⟨hLtri, hLpos, hLL⟩
    calc W
      _ = (Wᵀ)ᵀ := (transpose_transpose W).symm
      _ = Lᵀ := by rw [← hLW]
      _ = choleskyWhiten hS := by rw [hLeq, choleskyWhiten]

/-- Exact structural characterization of Cholesky whitening via lower-triangular positive-diagonal
cross-correlation `Ψ = W * S * V^{-1/2}`. -/
theorem PosDef.eq_choleskyWhiten_iff_lowerTriangular_whitenCrossCorr
    {S W : Matrix ι ι ℝ} (hS : S.PosDef) (hW : IsWhiteningMatrix S W) :
    W = choleskyWhiten hS ↔
      (whitenCrossCorr S W).IsLowerTriangular ∧ ∀ i, 0 < whitenCrossCorr S W i i := by
  rw [hS.eq_choleskyWhiten_iff_lowerTriangular_whitenCrossCov hW]
  constructor
  · rintro ⟨htri, hpos⟩
    have htri' : (whitenCrossCorr S W).IsLowerTriangular := by
      rw [whitenCrossCorr_eq_whitenCrossCov_mul_varDiagInvSqrt]
      exact htri.mul (blockTriangular_diagonal _)
    refine ⟨htri', fun i ↦ ?_⟩
    rw [whitenCrossCorr_eq_whitenCrossCov_mul_varDiagInvSqrt, varDiagInvSqrt_def,
      Matrix.mul_diagonal]
    exact mul_pos (hpos i) (inv_pos.mpr (Real.sqrt_pos.mpr hS.diag_pos))
  · rintro ⟨htri, hpos⟩
    have heq : whitenCrossCov S W = whitenCrossCorr S W * varDiagSqrt S := by
      rw [whitenCrossCorr_eq_whitenCrossCov_mul_varDiagInvSqrt, Matrix.mul_assoc,
        hS.varDiagInvSqrt_mul_varDiagSqrt, mul_one]
    have htri' : (whitenCrossCov S W).IsLowerTriangular := by
      rw [heq]
      exact htri.mul (blockTriangular_diagonal _)
    refine ⟨htri', fun i ↦ ?_⟩
    rw [heq, varDiagSqrt_def, Matrix.mul_diagonal]
    exact mul_pos (hpos i) (Real.sqrt_pos.mpr hS.diag_pos)

/-- For Cholesky whitening on any index set with a top element `⊤` (such as `Fin (d + 1)`), the
last whitened coordinate has correlation `1` with the last original coordinate (`Ψ ⊤ ⊤ = 1`). -/
theorem PosDef.whitenCrossCorr_choleskyWhiten_top [OrderTop ι] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    whitenCrossCorr S (choleskyWhiten hS) ⊤ ⊤ = 1 := by
  have hW : IsWhiteningMatrix S (choleskyWhiten hS) := (hS.choleskyWhiten_spec).1
  have hΨ := (hS.eq_choleskyWhiten_iff_lowerTriangular_whitenCrossCorr hW).mp rfl
  have hcol : ∑ i, (whitenCrossCorr S (choleskyWhiten hS) i ⊤) ^ 2 = 1 :=
    hS.sum_sq_col_whitenCrossCorr hW ⊤
  rw [Finset.sum_eq_single ⊤] at hcol
  · have hpos : 0 < whitenCrossCorr S (choleskyWhiten hS) ⊤ ⊤ := hΨ.2 ⊤
    nlinarith
  · intro i _ hi
    have hitop : i < ⊤ := lt_top_iff_ne_top.mpr hi
    have hz : whitenCrossCorr S (choleskyWhiten hS) i ⊤ = 0 := hΨ.1 hitop
    rw [hz, sq, zero_mul]
  · simp

end Cholesky

/-! ### 4. ZCA-cor and PCA-cor whitening -/

/-- The ZCA-cor whitening matrix `W^{ZCA-cor} = P^{-1/2} * V^{-1/2}`. -/
noncomputable def zcaCorrWhiten {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  posDefInvSqrt (covToCorr S) * varDiagInvSqrt S

theorem zcaCorrWhiten_def {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) :
    zcaCorrWhiten S = posDefInvSqrt (covToCorr S) * varDiagInvSqrt S :=
  rfl

/-- ZCA-cor sphering matrix, cross-covariance, cross-correlation, and orthogonal rotation factors.
-/
theorem PosDef.zcaCorrWhiten_spec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    IsWhiteningMatrix S (zcaCorrWhiten S) ∧
    whitenCrossCov S (zcaCorrWhiten S) = covSqrt (covToCorr S) * varDiagSqrt S ∧
    whitenCrossCorr S (zcaCorrWhiten S) = covSqrt (covToCorr S) ∧
    whitenRotCov S (zcaCorrWhiten S) = whitenLinkOrth S ∧
    whitenRotCorr S (zcaCorrWhiten S) = 1 ∧
    (whitenCrossCorr S (zcaCorrWhiten S)).PosDef := by
  have hW : IsWhiteningMatrix S (zcaCorrWhiten S) :=
    (hS.isWhiteningMatrix_and_posDef_whitenCrossCorr_iff.mpr rfl).1
  have hQ₂ : whitenRotCorr S (zcaCorrWhiten S) = 1 := by
    simpa [zcaCorrWhiten] using hS.whitenRotCorr_cancel 1
  have hQ₁ : whitenRotCov S (zcaCorrWhiten S) = whitenLinkOrth S := by
    rw [hS.whitenRotCov_eq_whitenRotCorr_mul_whitenLinkOrth, hQ₂, one_mul]
  have hΨ : whitenCrossCorr S (zcaCorrWhiten S) = covSqrt (covToCorr S) := by
    rw [hS.whitenCrossCorr_eq_whitenRotCorr_mul_sqrt_covToCorr, hQ₂, one_mul]
  have hΦ : whitenCrossCov S (zcaCorrWhiten S) = covSqrt (covToCorr S) * varDiagSqrt S := by
    calc whitenCrossCov S (zcaCorrWhiten S)
      _ = whitenCrossCov S (zcaCorrWhiten S) * (varDiagInvSqrt S * varDiagSqrt S) := by
        rw [hS.varDiagInvSqrt_mul_varDiagSqrt, mul_one]
      _ = whitenCrossCorr S (zcaCorrWhiten S) * varDiagSqrt S := by
        rw [← Matrix.mul_assoc, ← whitenCrossCorr_eq_whitenCrossCov_mul_varDiagInvSqrt]
      _ = covSqrt (covToCorr S) * varDiagSqrt S := by rw [hΨ]
  exact ⟨hW, hΦ, hΨ, hQ₁, hQ₂, hΨ ▸ hS.posDef_covToCorr.posDef_covSqrt⟩

/-- The PCA-cor whitening matrix `W^{PCA-cor} = Θ^{-1/2} * Gᵀ * V^{-1/2}`. -/
noncomputable def pcaCorrWhiten {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (theta : ι → ℝ) (G : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  pcaWhiten theta G * varDiagInvSqrt S

theorem pcaCorrWhiten_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (theta : ι → ℝ) (G : Matrix ι ι ℝ) :
    pcaCorrWhiten S theta G = pcaWhiten theta G * varDiagInvSqrt S :=
  rfl

/-- PCA-cor whitening identities and the rotation relation `W^{ZCA-cor} = G * W^{PCA-cor}`. -/
theorem PosDef.pcaCorrWhiten_spec {ι : Type*} [Fintype ι] [DecidableEq ι] [Preorder ι]
    {S : Matrix ι ι ℝ} {theta : ι → ℝ} {G : Matrix ι ι ℝ}
    (hS : S.PosDef) (heig : IsSortedEigenDecomp (covToCorr S) theta G) :
    IsWhiteningMatrix S (pcaCorrWhiten S theta G) ∧
    zcaCorrWhiten S = G * pcaCorrWhiten S theta G ∧
    whitenCrossCov S (pcaCorrWhiten S theta G) =
      Matrix.diagonal (fun i ↦ Real.sqrt (theta i)) * Gᵀ * varDiagSqrt S ∧
    whitenCrossCorr S (pcaCorrWhiten S theta G) =
      Matrix.diagonal (fun i ↦ Real.sqrt (theta i)) * Gᵀ ∧
    whitenRotCov S (pcaCorrWhiten S theta G) = Gᵀ * whitenLinkOrth S ∧
    whitenRotCorr S (pcaCorrWhiten S theta G) = Gᵀ := by
  have hP : (covToCorr S).PosDef := hS.posDef_covToCorr
  have hpcaP := hP.pcaWhiten_spec heig
  have hGtG : Gᵀ * G = 1 := by have h := heig.1; rwa [mem_orthogonalGroup_iff'] at h
  have hGt : Gᵀ ∈ orthogonalGroup ι ℝ := by rwa [mem_orthogonalGroup_iff, transpose_transpose]
  have hGt_inv : pcaWhiten theta G = Gᵀ * posDefInvSqrt (covToCorr S) := by
    rw [heig.posDefInvSqrt_eq hP, pcaWhiten]
    calc Matrix.diagonal (fun i ↦ (Real.sqrt (theta i))⁻¹) * Gᵀ
      _ = (Gᵀ * G) * Matrix.diagonal (fun i ↦ (Real.sqrt (theta i))⁻¹) * Gᵀ := by
        rw [hGtG, one_mul]
      _ = Gᵀ * (G * Matrix.diagonal (fun i ↦ (Real.sqrt (theta i))⁻¹) * Gᵀ) := by
        simp [Matrix.mul_assoc]
  have hform : pcaCorrWhiten S theta G = Gᵀ * posDefInvSqrt (covToCorr S) * varDiagInvSqrt S := by
    rw [pcaCorrWhiten, hGt_inv]
  have hW : IsWhiteningMatrix S (pcaCorrWhiten S theta G) := by
    rw [hform]
    exact hS.isWhiteningMatrix_of_mem_orthogonalGroup_corr hGt
  have hrel : zcaCorrWhiten S = G * pcaCorrWhiten S theta G := by
    rw [zcaCorrWhiten, ← zcaWhiten_def, hpcaP.2.1, pcaCorrWhiten, Matrix.mul_assoc]
  have hQ₂ : whitenRotCorr S (pcaCorrWhiten S theta G) = Gᵀ := by
    rw [hform]
    exact hS.whitenRotCorr_cancel Gᵀ
  have hQ₁ : whitenRotCov S (pcaCorrWhiten S theta G) = Gᵀ * whitenLinkOrth S := by
    rw [hS.whitenRotCov_eq_whitenRotCorr_mul_whitenLinkOrth, hQ₂]
  have hΨ : whitenCrossCorr S (pcaCorrWhiten S theta G) =
      Matrix.diagonal (fun i ↦ Real.sqrt (theta i)) * Gᵀ := by
    rw [hS.whitenCrossCorr_eq_whitenRotCorr_mul_sqrt_covToCorr, hQ₂, heig.covSqrt_eq hP]
    calc Gᵀ * (G * Matrix.diagonal (fun i ↦ Real.sqrt (theta i)) * Gᵀ)
      _ = (Gᵀ * G) * Matrix.diagonal (fun i ↦ Real.sqrt (theta i)) * Gᵀ := by
        simp [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ Real.sqrt (theta i)) * Gᵀ := by rw [hGtG, one_mul]
  have hΦ : whitenCrossCov S (pcaCorrWhiten S theta G) =
      Matrix.diagonal (fun i ↦ Real.sqrt (theta i)) * Gᵀ * varDiagSqrt S := by
    calc whitenCrossCov S (pcaCorrWhiten S theta G)
      _ = whitenCrossCov S (pcaCorrWhiten S theta G) * (varDiagInvSqrt S * varDiagSqrt S) := by
        rw [hS.varDiagInvSqrt_mul_varDiagSqrt, mul_one]
      _ = whitenCrossCorr S (pcaCorrWhiten S theta G) * varDiagSqrt S := by
        rw [← Matrix.mul_assoc, ← whitenCrossCorr_eq_whitenCrossCov_mul_varDiagInvSqrt]
      _ = Matrix.diagonal (fun i ↦ Real.sqrt (theta i)) * Gᵀ * varDiagSqrt S := by rw [hΨ]
  exact ⟨hW, hrel, hΦ, hΨ, hQ₁, hQ₂⟩

end Matrix
