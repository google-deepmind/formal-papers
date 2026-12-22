module

public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge

import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Regularized Gaussian Process Posteriors, RKHS Push-Through, and Information Gain

Kernel Gram matrices, regularized Gaussian process (GP) posterior mean, variance, and standard
deviation, ridge noise quadratic forms, empirical and maximal kernel information gain, the RKHS
operator push-through and resolvent variance identities on `RKHS ℝ H Z ℝ`, the deterministic
RKHS posterior error decomposition, the one-step Schur determinant factorization, telescoping
information gain, and the Sherman--Morrison quadratic update.

## Main declarations

- `ProbabilityTheory.kernelSampleGram`, `ProbabilityTheory.kernelCrossVec`,
  `ProbabilityTheory.isSymm_kernelSampleGram`, `ProbabilityTheory.kernelRidgeMean`,
  `ProbabilityTheory.kernelRidgeVar`, `ProbabilityTheory.kernelRidgeStd`,
  `ProbabilityTheory.kernelNoiseQuad`, `ProbabilityTheory.kernelInfoGain`,
  `ProbabilityTheory.maxKernelInfoGain`: kernel matrix, GP posterior predictors, noise quadratic
  form, and information gain with continuity and specialization APIs.
- `ProbabilityTheory.posSemidef_kernelSampleGram_of_posSemidef`,
  `ProbabilityTheory.posDef_kernelSampleGram_add_smul`,
  `ProbabilityTheory.posDef_one_add_inv_smul_kernelSampleGram`,
  `ProbabilityTheory.one_le_det_one_add_inv_smul_kernelSampleGram`,
  `ProbabilityTheory.kernelInfoGain_nonneg`, `ProbabilityTheory.kernelNoiseQuad_nonneg`,
  `ProbabilityTheory.kernelRidgeVar_le_diag`, `ProbabilityTheory.kernelRidgeVar_nonneg`,
  `ProbabilityTheory.sq_kernelRidgeStd`: positive-semidefinite kernel matrix properties.
- `ProbabilityTheory.kernelFeatureMap`, `ProbabilityTheory.adjoint_kernelFeatureMap_apply`,
  `ProbabilityTheory.kernelCovResolvent`, `ProbabilityTheory.kernelCovResolvent_apply`,
  `ProbabilityTheory.posSemidef_kernelSampleGram`,
  `ProbabilityTheory.kernelCovResolvent_symm_kernelFeatureMap`,
  `ProbabilityTheory.kernelRidgeVar_eq_mul_inner_kerFun`,
  `ProbabilityTheory.abs_sub_kernelRidgeMean_le`: RKHS feature map, covariance resolvent,
  push-through identity, resolvent variance identity, and deterministic RKHS posterior error bound.
- `ProbabilityTheory.det_one_add_inv_smul_kernelSampleGram_snoc`,
  `ProbabilityTheory.kernelInfoGain_eq_sum_log`, `ProbabilityTheory.kernelInfoGain_le_of_diag_le`,
  `ProbabilityTheory.bddAbove_kernelInfoGain`,
  `ProbabilityTheory.kernelInfoGain_le_maxKernelInfoGain`,
  `ProbabilityTheory.maxKernelInfoGain_nonneg`, `ProbabilityTheory.kernelNoiseQuad_snoc`:
  Schur determinant factorization, telescoping log-determinant information gain, and
  Sherman--Morrison quadratic update.

## References

* Dinesh Krishnamoorthy, Francis J. Doyle III, *Personalized Dose Guidance using Safe Bayesian
  Optimization*, arXiv:2210.16944 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Matrix Set Topology
open scoped BigOperators InnerProductSpace Matrix Real

namespace ProbabilityTheory

/-! ### Regularized GP posterior and kernel information gain definitions -/

section KernelMatrixDefs
variable {Z : Type*} (K : Z → Z → ℝ)

/-- Kernel Gram matrix `G(z)_{i, j} = K(z_i, z_j)` for a finite sample `z : Fin n → Z`. -/
def kernelSampleGram {n : ℕ} (z : Fin n → Z) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ K (z i) (z j)

/-- Unfolding formula for `kernelSampleGram`. -/
lemma kernelSampleGram_def {n : ℕ} (z : Fin n → Z) :
    kernelSampleGram K z = Matrix.of fun i j ↦ K (z i) (z j) := rfl

/-- Entrywise evaluation of `kernelSampleGram`. -/
@[simp, grind =] lemma kernelSampleGram_apply {n : ℕ} (z : Fin n → Z) (i j : Fin n) :
    kernelSampleGram K z i j = K (z i) (z j) := rfl

/-- Symmetry of `kernelSampleGram K z` when `K` is symmetric. -/
theorem isSymm_kernelSampleGram {K : Z → Z → ℝ} (hK : ∀ a b, K a b = K b a) {n : ℕ}
    (z : Fin n → Z) : (kernelSampleGram K z).IsSymm := by
  ext i j
  simp [hK]

/-- Kernel cross-covariance vector `k_z(x)_i = K(z_i, x)`. -/
def kernelCrossVec {n : ℕ} (z : Fin n → Z) (x : Z) : Fin n → ℝ := fun i ↦ K (z i) x

/-- Unfolding formula for `kernelCrossVec`. -/
lemma kernelCrossVec_def {n : ℕ} (z : Fin n → Z) (x : Z) :
    kernelCrossVec K z x = fun i ↦ K (z i) x := rfl

/-- Coordinate evaluation of `kernelCrossVec`. -/
@[simp, grind =] lemma kernelCrossVec_apply {n : ℕ} (z : Fin n → Z) (x : Z) (i : Fin n) :
    kernelCrossVec K z x i = K (z i) x := rfl

end KernelMatrixDefs

section GPPosteriorDefs
variable {Z : Type*} (K : Z → Z → ℝ) (lam : ℝ)

/-- Regularized GP posterior mean `μ_n(x) = k_z(x)ᵀ (K_z + λ I)⁻¹ y`. -/
noncomputable def kernelRidgeMean {n : ℕ} (z : Fin n → Z) (y : Fin n → ℝ) (x : Z) : ℝ :=
  dotProduct (kernelCrossVec K z x) ((kernelSampleGram K z + lam • 1)⁻¹ *ᵥ y)

/-- Unfolding formula for `kernelRidgeMean`. -/
lemma kernelRidgeMean_def {n : ℕ} (z : Fin n → Z) (y : Fin n → ℝ) (x : Z) :
    kernelRidgeMean K lam z y x =
      dotProduct (kernelCrossVec K z x) ((kernelSampleGram K z + lam • 1)⁻¹ *ᵥ y) := rfl

@[simp, grind =] lemma kernelRidgeMean_zero_samples (z : Fin 0 → Z) (y : Fin 0 → ℝ) (x : Z) :
    kernelRidgeMean K lam z y x = 0 := by simp [kernelRidgeMean_def]

@[simp, grind =] lemma kernelRidgeMean_zero_obs {n : ℕ} (z : Fin n → Z) (x : Z) :
    kernelRidgeMean K lam z 0 x = 0 := by simp [kernelRidgeMean_def]

/-- Additivity of `kernelRidgeMean` in the observation vector `y`. -/
lemma kernelRidgeMean_add_obs {n : ℕ} (z : Fin n → Z) (y₁ y₂ : Fin n → ℝ) (x : Z) :
    kernelRidgeMean K lam z (y₁ + y₂) x =
      kernelRidgeMean K lam z y₁ x + kernelRidgeMean K lam z y₂ x := by
  simp [kernelRidgeMean_def, mulVec_add, dotProduct_add]

/-- Scalar homogeneity of `kernelRidgeMean` in the observation vector `y`. -/
lemma kernelRidgeMean_smul_obs {n : ℕ} (z : Fin n → Z) (c : ℝ) (y : Fin n → ℝ) (x : Z) :
    kernelRidgeMean K lam z (c • y) x = c * kernelRidgeMean K lam z y x := by
  simp [kernelRidgeMean_def, mulVec_smul, dotProduct_smul]

/-- Continuity of `kernelRidgeMean` on `s` when each `x ↦ K (z i) x` is continuous on `s`. -/
theorem continuousOn_kernelRidgeMean [TopologicalSpace Z] {n : ℕ} (z : Fin n → Z) (y : Fin n → ℝ)
    {s : Set Z} (hK : ∀ i, ContinuousOn (fun x ↦ K (z i) x) s) :
    ContinuousOn (kernelRidgeMean K lam z y) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_finsetSum Finset.univ fun i _ ↦ (hK i).domRestrict.mul continuous_const

/-- Global continuity of `kernelRidgeMean` when each `x ↦ K (z i) x` is continuous. -/
theorem continuous_kernelRidgeMean [TopologicalSpace Z] {n : ℕ} (z : Fin n → Z) (y : Fin n → ℝ)
    (hK : ∀ i, Continuous (fun x ↦ K (z i) x)) : Continuous (kernelRidgeMean K lam z y) :=
  continuousOn_univ.mp (continuousOn_kernelRidgeMean K lam z y fun i ↦ (hK i).continuousOn)

/-- Regularized GP posterior variance `σ_n^2(x) = K(x, x) - k_z(x)ᵀ (K_z + λ I)⁻¹ k_z(x)`. -/
noncomputable def kernelRidgeVar {n : ℕ} (z : Fin n → Z) (x : Z) : ℝ :=
  K x x - dotProduct (kernelCrossVec K z x)
    ((kernelSampleGram K z + lam • 1)⁻¹ *ᵥ kernelCrossVec K z x)

/-- Unfolding formula for `kernelRidgeVar`. -/
lemma kernelRidgeVar_def {n : ℕ} (z : Fin n → Z) (x : Z) :
    kernelRidgeVar K lam z x = K x x - dotProduct (kernelCrossVec K z x)
      ((kernelSampleGram K z + lam • 1)⁻¹ *ᵥ kernelCrossVec K z x) := rfl

@[simp, grind =] lemma kernelRidgeVar_zero_samples (z : Fin 0 → Z) (x : Z) :
    kernelRidgeVar K lam z x = K x x := by simp [kernelRidgeVar_def]

/-- Continuity of `kernelRidgeVar` on `s` when `K x x` and `K (z i) x` are continuous on `s`. -/
theorem continuousOn_kernelRidgeVar [TopologicalSpace Z] {n : ℕ} (z : Fin n → Z) {s : Set Z}
    (hdiag : ContinuousOn (fun x ↦ K x x) s) (hcross : ∀ i, ContinuousOn (fun x ↦ K (z i) x) s) :
    ContinuousOn (kernelRidgeVar K lam z) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact hdiag.domRestrict.sub (continuous_finsetSum Finset.univ fun i _ ↦ (hcross i).domRestrict.mul
    (continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (hcross j).domRestrict))

/-- Global continuity of `kernelRidgeVar` when `K x x` and `K (z i) x` are continuous. -/
theorem continuous_kernelRidgeVar [TopologicalSpace Z] {n : ℕ} (z : Fin n → Z)
    (hdiag : Continuous (fun x ↦ K x x)) (hcross : ∀ i, Continuous (fun x ↦ K (z i) x)) :
    Continuous (kernelRidgeVar K lam z) :=
  continuousOn_univ.mp
    (continuousOn_kernelRidgeVar K lam z hdiag.continuousOn fun i ↦ (hcross i).continuousOn)

/-- Regularized GP posterior standard deviation `σ_n(x) = √(kernelRidgeVar K lam z x)`. -/
noncomputable def kernelRidgeStd {n : ℕ} (z : Fin n → Z) (x : Z) : ℝ :=
  Real.sqrt (kernelRidgeVar K lam z x)

/-- Unfolding formula for `kernelRidgeStd`. -/
lemma kernelRidgeStd_def {n : ℕ} (z : Fin n → Z) (x : Z) :
    kernelRidgeStd K lam z x = Real.sqrt (kernelRidgeVar K lam z x) := rfl

@[simp] lemma kernelRidgeStd_nonneg {n : ℕ} (z : Fin n → Z) (x : Z) :
    0 ≤ kernelRidgeStd K lam z x := Real.sqrt_nonneg _

@[simp, grind =] lemma kernelRidgeStd_zero_samples (z : Fin 0 → Z) (x : Z) :
    kernelRidgeStd K lam z x = Real.sqrt (K x x) := by simp [kernelRidgeStd_def]

/-- Continuity of `kernelRidgeStd` on `s` when `K x x` and `K (z i) x` are continuous on `s`. -/
theorem continuousOn_kernelRidgeStd [TopologicalSpace Z] {n : ℕ} (z : Fin n → Z) {s : Set Z}
    (hdiag : ContinuousOn (fun x ↦ K x x) s) (hcross : ∀ i, ContinuousOn (fun x ↦ K (z i) x) s) :
    ContinuousOn (kernelRidgeStd K lam z) s :=
  (continuousOn_kernelRidgeVar K lam z hdiag hcross).sqrt

/-- Global continuity of `kernelRidgeStd` when `K x x` and `K (z i) x` are continuous. -/
theorem continuous_kernelRidgeStd [TopologicalSpace Z] {n : ℕ} (z : Fin n → Z)
    (hdiag : Continuous (fun x ↦ K x x)) (hcross : ∀ i, Continuous (fun x ↦ K (z i) x)) :
    Continuous (kernelRidgeStd K lam z) :=
  (continuous_kernelRidgeVar K lam z hdiag hcross).sqrt

/-- Regularized kernel noise quadratic form `εᵀ K_z (K_z + λ I)⁻¹ ε`. -/
noncomputable def kernelNoiseQuad {n : ℕ} (z : Fin n → Z) (ε : Fin n → ℝ) : ℝ :=
  dotProduct ε (kernelSampleGram K z *ᵥ ((kernelSampleGram K z + lam • 1)⁻¹ *ᵥ ε))

/-- Unfolding formula for `kernelNoiseQuad`. -/
lemma kernelNoiseQuad_def {n : ℕ} (z : Fin n → Z) (ε : Fin n → ℝ) :
    kernelNoiseQuad K lam z ε =
      dotProduct ε (kernelSampleGram K z *ᵥ ((kernelSampleGram K z + lam • 1)⁻¹ *ᵥ ε)) := rfl

@[simp, grind =] lemma kernelNoiseQuad_zero_samples (z : Fin 0 → Z) (ε : Fin 0 → ℝ) :
    kernelNoiseQuad K lam z ε = 0 := by simp [kernelNoiseQuad_def]

@[simp, grind =] lemma kernelNoiseQuad_zero_noise {n : ℕ} (z : Fin n → Z) :
    kernelNoiseQuad K lam z 0 = 0 := by simp [kernelNoiseQuad_def]

/-- Empirical kernel information gain `γ_n(z) = (1 / 2) * log det(I + λ⁻¹ K_z)`. -/
noncomputable def kernelInfoGain {n : ℕ} (z : Fin n → Z) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + lam⁻¹ • kernelSampleGram K z).det

/-- Unfolding formula for `kernelInfoGain`. -/
lemma kernelInfoGain_def {n : ℕ} (z : Fin n → Z) :
    kernelInfoGain K lam z = (1 / 2 : ℝ) * Real.log (1 + lam⁻¹ • kernelSampleGram K z).det := rfl

@[simp, grind =] lemma kernelInfoGain_zero_samples (z : Fin 0 → Z) :
    kernelInfoGain K lam z = 0 := by simp [kernelInfoGain_def]

/-- Maximal kernel information gain over `s ⊆ Z` at sample size `n` and regularization `lam`. -/
noncomputable def maxKernelInfoGain (s : Set Z) (n : ℕ) : ℝ :=
  sSup { v : ℝ | ∃ z : Fin n → Z, (∀ i, z i ∈ s) ∧ kernelInfoGain K lam z = v }

/-- Unfolding formula for `maxKernelInfoGain`. -/
lemma maxKernelInfoGain_def (s : Set Z) (n : ℕ) :
    maxKernelInfoGain K lam s n =
      sSup { v : ℝ | ∃ z : Fin n → Z, (∀ i, z i ∈ s) ∧ kernelInfoGain K lam z = v } := rfl

@[simp, grind =] lemma maxKernelInfoGain_zero (s : Set Z) :
    maxKernelInfoGain K lam s 0 = 0 := by
  have hset : { v : ℝ | ∃ z : Fin 0 → Z, (∀ i, z i ∈ s) ∧ kernelInfoGain K lam z = v } = {0} := by
    ext v
    simp
  rw [maxKernelInfoGain_def, hset, csSup_singleton]

end GPPosteriorDefs

/-! ### Positive definiteness, RKHS operator push-through, and telescoping bounds -/

section PosSemidefProperties
private lemma smul_inv_matrix {n : Type*} [Fintype n] [DecidableEq n] {c : ℝ} (hc : c ≠ 0)
    {A : Matrix n n ℝ} (hA : IsUnit A) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := Matrix.inv_eq_right_inv <| by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det A |>.mp hA)]

variable {Z : Type*} {K : Z → Z → ℝ} (hK : Matrix.PosSemidef K)
include hK

/-- Positive semidefiniteness of `kernelSampleGram K z` from `Matrix.PosSemidef K`. -/
theorem posSemidef_kernelSampleGram_of_posSemidef {n : ℕ} (z : Fin n → Z) :
    (kernelSampleGram K z).PosSemidef := hK.submatrix z

section WithReg
variable {lam : ℝ} (hlam : 0 < lam)
include hlam

/-- Positive definiteness of `kernelSampleGram K z + lam • 1` for `0 < lam`. -/
theorem posDef_kernelSampleGram_add_smul {n : ℕ} (z : Fin n → Z) :
    (kernelSampleGram K z + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
  ((Matrix.PosDef.one (R := ℝ)).smul hlam).posSemidef_add
    (posSemidef_kernelSampleGram_of_posSemidef hK z)

private lemma mulVec_kernelSampleGram_add_inv {n : ℕ} (z : Fin n → Z) (w : Fin n → ℝ) :
    (kernelSampleGram K z + lam • 1) *ᵥ ((kernelSampleGram K z + lam • 1)⁻¹ *ᵥ w) = w := by
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (posDef_kernelSampleGram_add_smul hK hlam z).det_pos.ne'.isUnit,
    Matrix.one_mulVec]

private lemma isSymm_kernelSampleGram_add_inv {n : ℕ} (z : Fin n → Z) :
    (kernelSampleGram K z + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.IsSymm :=
  (posDef_kernelSampleGram_add_smul hK hlam z).inv.isHermitian.isSymm

/-- Positive definiteness of `1 + lam⁻¹ • kernelSampleGram K z` for `0 < lam`. -/
theorem posDef_one_add_inv_smul_kernelSampleGram {n : ℕ} (z : Fin n → Z) :
    (1 + lam⁻¹ • kernelSampleGram K z).PosDef :=
  (Matrix.PosDef.one (R := ℝ)).add_posSemidef
    ((posSemidef_kernelSampleGram_of_posSemidef hK z).smul (inv_nonneg.mpr hlam.le))

/-- Determinant lower bound `1 ≤ (1 + lam⁻¹ • kernelSampleGram K z).det`. -/
theorem one_le_det_one_add_inv_smul_kernelSampleGram {n : ℕ} (z : Fin n → Z) :
    1 ≤ (1 + lam⁻¹ • kernelSampleGram K z).det :=
  ((posSemidef_kernelSampleGram_of_posSemidef hK z).smul
    (inv_nonneg.mpr hlam.le)).one_le_det_one_add

/-- Nonnegativity of empirical kernel information gain `kernelInfoGain K lam z`. -/
theorem kernelInfoGain_nonneg {n : ℕ} (z : Fin n → Z) : 0 ≤ kernelInfoGain K lam z :=
  mul_nonneg (by positivity)
    (Real.log_nonneg (one_le_det_one_add_inv_smul_kernelSampleGram hK hlam z))

private lemma kernelNoiseQuad_eq_sub {n : ℕ} (z : Fin n → Z) (ε : Fin n → ℝ) :
    kernelNoiseQuad K lam z ε =
      dotProduct ε ε - lam * dotProduct ε ((kernelSampleGram K z + lam • 1)⁻¹ *ᵥ ε) := by
  have h1 := mulVec_kernelSampleGram_add_inv hK hlam z ε
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  rw [kernelNoiseQuad_def]
  change dotProduct ε (kernelSampleGram K z *ᵥ ((kernelSampleGram K z + lam • 1)⁻¹ *ᵥ ε)) = _
  rw [eq_sub_of_add_eq h1, dotProduct_sub, dotProduct_smul, smul_eq_mul]

/-- Nonnegativity of the ridge noise quadratic form `kernelNoiseQuad K lam z ε`. -/
theorem kernelNoiseQuad_nonneg {n : ℕ} (z : Fin n → Z) (ε : Fin n → ℝ) :
    0 ≤ kernelNoiseQuad K lam z ε := by
  set u := (kernelSampleGram K z + lam • 1)⁻¹ *ᵥ ε
  have h1 := mulVec_kernelSampleGram_add_inv hK hlam z ε
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  rw [kernelNoiseQuad_def]
  change 0 ≤ dotProduct ε (kernelSampleGram K z *ᵥ u)
  rw [← h1, add_dotProduct, smul_dotProduct, smul_eq_mul]
  have hq2 : 0 ≤ u ⬝ᵥ (kernelSampleGram K z *ᵥ u) := by
    simpa using (posSemidef_kernelSampleGram_of_posSemidef hK z).dotProduct_mulVec_nonneg u
  linarith [show 0 ≤ dotProduct (kernelSampleGram K z *ᵥ u) (kernelSampleGram K z *ᵥ u) from
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _, mul_nonneg hlam.le hq2]

/-- Prior-diagonal upper bound `kernelRidgeVar K lam z x ≤ K x x`. -/
theorem kernelRidgeVar_le_diag {n : ℕ} (z : Fin n → Z) (x : Z) :
    kernelRidgeVar K lam z x ≤ K x x := by
  have hnn : 0 ≤ dotProduct (kernelCrossVec K z x)
      ((kernelSampleGram K z + lam • 1)⁻¹ *ᵥ kernelCrossVec K z x) := by
    simpa using
      (posDef_kernelSampleGram_add_smul hK hlam z).inv.posSemidef.dotProduct_mulVec_nonneg _
  rw [kernelRidgeVar_def]
  linarith

/-- Nonnegativity of `kernelRidgeVar K lam z x`. -/
theorem kernelRidgeVar_nonneg {n : ℕ} (z : Fin n → Z) (x : Z) :
    0 ≤ kernelRidgeVar K lam z x := by
  set v := kernelCrossVec K z x
  set u := (kernelSampleGram K z + lam • 1)⁻¹ *ᵥ v
  have hsym : ∀ a b, K a b = K b a := fun a b ↦ by simpa using (hK.isHermitian.apply b a)
  have hquad : 0 ≤ (Fin.snoc (-u) 1) ⬝ᵥ (kernelSampleGram K (Fin.snoc z x) *ᵥ Fin.snoc (-u) 1) := by
    simpa using
      (posSemidef_kernelSampleGram_of_posSemidef hK (Fin.snoc z x)).dotProduct_mulVec_nonneg _
  have htop (i : Fin n) : (kernelSampleGram K (Fin.snoc z x) *ᵥ Fin.snoc (-u) 1) i.castSucc =
      -(kernelSampleGram K z *ᵥ u) i + v i := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Finset.sum_neg_distrib, v,
      kernelCrossVec_apply]
  have hbot : (kernelSampleGram K (Fin.snoc z x) *ᵥ Fin.snoc (-u) 1) (Fin.last n) =
      -(v ⬝ᵥ u) + K x x := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hsym x, Finset.sum_neg_distrib, v,
      kernelCrossVec_apply]
  have hdot : (Fin.snoc (-u) 1) ⬝ᵥ (kernelSampleGram K (Fin.snoc z x) *ᵥ Fin.snoc (-u) 1) =
      u ⬝ᵥ (kernelSampleGram K z *ᵥ u) - 2 * (v ⬝ᵥ u) + K x x := by
    rw [dotProduct, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, htop, hbot,
      Pi.neg_apply, one_mul, neg_mul, mul_add, mul_neg, neg_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, mul_comm (u _) (v _)]
    change (u ⬝ᵥ (kernelSampleGram K z *ᵥ u) + -(v ⬝ᵥ u)) + (-(v ⬝ᵥ u) + K x x) = _
    ring
  have hAu_eq : u ⬝ᵥ (kernelSampleGram K z *ᵥ u) + lam * (u ⬝ᵥ u) = v ⬝ᵥ u := by
    have h1 := congrArg (dotProduct u) (mulVec_kernelSampleGram_add_inv hK hlam z v)
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, dotProduct_comm u v] at h1
    exact h1
  have huu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  rw [kernelRidgeVar_def]
  change 0 ≤ K x x - v ⬝ᵥ u
  nlinarith [mul_nonneg hlam.le huu]

/-- Squared `kernelRidgeStd` equals `kernelRidgeVar`. -/
theorem sq_kernelRidgeStd {n : ℕ} (z : Fin n → Z) (x : Z) :
    kernelRidgeStd K lam z x ^ 2 = kernelRidgeVar K lam z x :=
  Real.sq_sqrt (kernelRidgeVar_nonneg hK hlam z x)

end WithReg
end PosSemidefProperties

section RKHSOperatorPushThrough
variable {Z H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H Z ℝ]

variable (H) in
/-- Finite-sample RKHS feature map `Φ_n : EuclideanSpace ℝ (Fin n) →L[ℝ] H`. -/
noncomputable def kernelFeatureMap {n : ℕ} (z : Fin n → Z) : EuclideanSpace ℝ (Fin n) →L[ℝ] H :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ ∑ i : Fin n, w i • RKHS.kerFun H (z i) 1
      map_add' := fun u v ↦ by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_smul, Finset.smul_sum] }

variable (H) in
/-- Unfolding formula for `kernelFeatureMap`. -/
lemma kernelFeatureMap_def {n : ℕ} (z : Fin n → Z) (w : EuclideanSpace ℝ (Fin n)) :
    kernelFeatureMap H z w = ∑ i : Fin n, w i • RKHS.kerFun H (z i) 1 := rfl

@[simp, grind =] lemma kernelFeatureMap_apply {n : ℕ} (z : Fin n → Z)
    (w : EuclideanSpace ℝ (Fin n)) :
    kernelFeatureMap H z w = ∑ i : Fin n, w i • RKHS.kerFun H (z i) 1 := rfl

/-- Coordinate evaluation of `(kernelFeatureMap H z).adjoint f i = f (z i)`. -/
@[simp, grind =] theorem adjoint_kernelFeatureMap_apply {n : ℕ} (z : Fin n → Z) (f : H)
    (i : Fin n) : (kernelFeatureMap H z).adjoint f i = f (z i) := by
  rw [show (kernelFeatureMap H z).adjoint f i =
      ⟪EuclideanSpace.single i (1 : ℝ), (kernelFeatureMap H z).adjoint f⟫_ℝ by
    simp [EuclideanSpace.inner_single_left],
    ContinuousLinearMap.adjoint_inner_right, kernelFeatureMap_apply,
    show (∑ j : Fin n, (EuclideanSpace.single i (1 : ℝ)) j • RKHS.kerFun H (z j) 1) =
      RKHS.kerFun H (z i) 1 by simp [PiLp.single_apply],
    RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]

variable (H) in
/-- Regularized RKHS covariance resolvent `V_n = Φ_n ∘L Φ_n† + λ I : H ≃L[ℝ] H`. -/
noncomputable def kernelCovResolvent {n : ℕ} (z : Fin n → Z) {lam : ℝ} (hlam : 0 < lam) :
    H ≃L[ℝ] H :=
  ContinuousLinearMap.posAddSmulEquiv ((kernelFeatureMap H z).comp (kernelFeatureMap H z).adjoint)
    (ContinuousLinearMap.isPositive_self_comp_adjoint (kernelFeatureMap H z)) hlam

variable (H) in
/-- Unfolding formula for `kernelCovResolvent`. -/
lemma kernelCovResolvent_def {n : ℕ} (z : Fin n → Z) {lam : ℝ} (hlam : 0 < lam) :
    kernelCovResolvent H z hlam = ContinuousLinearMap.posAddSmulEquiv
      ((kernelFeatureMap H z).comp (kernelFeatureMap H z).adjoint)
      (ContinuousLinearMap.isPositive_self_comp_adjoint (kernelFeatureMap H z)) hlam := rfl

/-- Forward application of `kernelCovResolvent`. -/
@[simp, grind =] theorem kernelCovResolvent_apply {n : ℕ} (z : Fin n → Z) {lam : ℝ}
    (hlam : 0 < lam) (v : H) :
    kernelCovResolvent H z hlam v =
      kernelFeatureMap H z ((kernelFeatureMap H z).adjoint v) + lam • v :=
  ContinuousLinearMap.posAddSmulEquiv_apply _ _ hlam v

private lemma kernelCovResolvent_symm_comp_adjoint {n : ℕ} (z : Fin n → Z) {lam : ℝ}
    (hlam : 0 < lam) (g : H) :
    (kernelCovResolvent H z hlam).symm (kernelFeatureMap H z ((kernelFeatureMap H z).adjoint g)) =
      g - lam • (kernelCovResolvent H z hlam).symm g := by
  set V := kernelCovResolvent H z hlam
  apply V.injective
  rw [V.apply_symm_apply, map_sub, map_smul, V.apply_symm_apply, kernelCovResolvent_apply]
  abel

private lemma isSymm_kernelCovResolvent_symm {n : ℕ} (z : Fin n → Z) {lam : ℝ} (hlam : 0 < lam)
    (u v : H) : ⟪(kernelCovResolvent H z hlam).symm.toContinuousLinearMap u, v⟫_ℝ =
      ⟪u, (kernelCovResolvent H z hlam).symm.toContinuousLinearMap v⟫_ℝ :=
  (ContinuousLinearMap.isSelfAdjoint_posAddSmulEquiv_symm _ _ hlam).isSymmetric u v

private lemma inner_kernelCovResolvent_symm_nonneg {n : ℕ} (z : Fin n → Z) {lam : ℝ}
    (hlam : 0 < lam) (u : H) :
    0 ≤ ⟪u, (kernelCovResolvent H z hlam).symm.toContinuousLinearMap u⟫_ℝ := by
  set V := kernelCovResolvent H z hlam
  change 0 ≤ ⟪u, V.symm u⟫_ℝ
  nth_rw 1 [(V.apply_symm_apply u).symm]
  rw [kernelCovResolvent_apply, inner_add_left, real_inner_smul_left,
    ← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  positivity

omit [CompleteSpace H] in
private lemma inner_pos_symm_sq_le {T : H →L[ℝ] H}
    (hsym : ∀ a b, ⟪T a, b⟫_ℝ = ⟪a, T b⟫_ℝ) (hnn : ∀ a, 0 ≤ ⟪a, T a⟫_ℝ) (u v : H) :
    ⟪u, T v⟫_ℝ ^ 2 ≤ ⟪u, T u⟫_ℝ * ⟪v, T v⟫_ℝ := by
  have huv_sym : ⟪v, T u⟫_ℝ = ⟪u, T v⟫_ℝ := by
    rw [real_inner_comm]
    exact hsym u v
  have hpoly (t : ℝ) : 0 ≤ ⟪u, T u⟫_ℝ + 2 * t * ⟪u, T v⟫_ℝ + t ^ 2 * ⟪v, T v⟫_ℝ := by
    have h0 := hnn (u + t • v)
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_left, huv_sym] at h0
    linarith
  by_cases hv : ⟪v, T v⟫_ℝ = 0
  · have huv : ⟪u, T v⟫_ℝ = 0 := by_contra fun hne ↦ by
      have ht := hpoly (-(⟪u, T u⟫_ℝ + 1) / (2 * ⟪u, T v⟫_ℝ))
      rw [hv, mul_zero, add_zero] at ht
      have h2 : 2 * (-(⟪u, T u⟫_ℝ + 1) / (2 * ⟪u, T v⟫_ℝ)) * ⟪u, T v⟫_ℝ = -(⟪u, T u⟫_ℝ + 1) := by
        field_simp [hne]
      linarith
    rw [huv, hv, mul_zero]
    norm_num
  · have hv_pos : 0 < ⟪v, T v⟫_ℝ := lt_of_le_of_ne (hnn v) (Ne.symm hv)
    have ht := hpoly (-⟪u, T v⟫_ℝ / ⟪v, T v⟫_ℝ)
    have hsimp : ⟪u, T u⟫_ℝ + 2 * (-⟪u, T v⟫_ℝ / ⟪v, T v⟫_ℝ) * ⟪u, T v⟫_ℝ +
        (-⟪u, T v⟫_ℝ / ⟪v, T v⟫_ℝ) ^ 2 * ⟪v, T v⟫_ℝ =
        ⟪u, T u⟫_ℝ - ⟪u, T v⟫_ℝ ^ 2 / ⟪v, T v⟫_ℝ := by
      field_simp [hv_pos.ne']
      ring
    rw [hsimp, sub_nonneg, div_le_iff₀ hv_pos] at ht
    exact ht

section WithKernel
variable {K : Z → Z → ℝ} (hK : ∀ a b, RKHS.kernel H a b 1 = K a b)
include hK

/-- For a scalar RKHS realizing `K`, `kernelSampleGram K z` is positive semidefinite. -/
theorem posSemidef_kernelSampleGram {n : ℕ} (z : Fin n → Z) : (kernelSampleGram K z).PosSemidef :=
  posSemidef_kernelSampleGram_of_posSemidef (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hK).1 z

private lemma adjoint_kernelFeatureMap_comp_self {n : ℕ} (z : Fin n → Z) (w : Fin n → ℝ) :
    (kernelFeatureMap H z).adjoint (kernelFeatureMap H z (WithLp.toLp 2 w)) =
      WithLp.toLp 2 (kernelSampleGram K z *ᵥ w) := by
  ext i
  rw [adjoint_kernelFeatureMap_apply, kernelFeatureMap_apply]
  have hev : (∑ j : Fin n, (WithLp.toLp 2 w) j • RKHS.kerFun H (z j) 1) (z i) =
      ∑ j : Fin n, w j * K (z i) (z j) := by
    rw [← RKHS.eval_apply (H := H) (z i), map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RKHS.eval_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, RKHS.kerFun_apply,
      hK (z i) (z j), PiLp.toLp_apply]
  rw [hev]
  simp only [Matrix.mulVec, dotProduct, kernelSampleGram_apply, mul_comm]

private lemma adjoint_kerFun_one {n : ℕ} (z : Fin n → Z) (x : Z) :
    (kernelFeatureMap H z).adjoint (RKHS.kerFun H x 1) = WithLp.toLp 2 (kernelCrossVec K z x) := by
  ext i
  rw [adjoint_kernelFeatureMap_apply, PiLp.toLp_apply, kernelCrossVec_apply,
    RKHS.kerFun_apply, hK (z i) x]

variable {lam : ℝ} (hlam : 0 < lam)
include hlam

/-- **Operator push-through identity**: `V_n⁻¹ (Φ_n w) = Φ_n ((K_z + λ I)⁻¹ w)`. -/
theorem kernelCovResolvent_symm_kernelFeatureMap {n : ℕ} (z : Fin n → Z) (w : Fin n → ℝ) :
    (kernelCovResolvent H z hlam).symm (kernelFeatureMap H z (WithLp.toLp 2 w)) =
      kernelFeatureMap H z (WithLp.toLp 2 ((kernelSampleGram K z + lam • 1)⁻¹ *ᵥ w)) := by
  have hK_psd := (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hK).1
  set V := kernelCovResolvent H z hlam
  set u := (kernelSampleGram K z + lam • 1)⁻¹ *ᵥ w
  apply V.injective
  rw [V.apply_symm_apply, kernelCovResolvent_apply,
    adjoint_kernelFeatureMap_comp_self hK]
  have hvec : kernelSampleGram K z *ᵥ u + lam • u = w := by
    have h1 : kernelSampleGram K z *ᵥ u + lam • u = (kernelSampleGram K z + lam • 1) *ᵥ u := by
      simp [Matrix.add_mulVec, Matrix.smul_mulVec]
    rw [h1, mulVec_kernelSampleGram_add_inv hK_psd hlam z w]
  rw [← map_smul, ← map_add]
  congr 1
  ext i
  exact (congrFun hvec i).symm

/-- **Operator-resolvent variance identity**. -/
theorem kernelRidgeVar_eq_mul_inner_kerFun {n : ℕ} (z : Fin n → Z) (x : Z) :
    kernelRidgeVar K lam z x =
      lam * ⟪RKHS.kerFun H x 1, (kernelCovResolvent H z hlam).symm (RKHS.kerFun H x 1)⟫_ℝ := by
  set V := kernelCovResolvent H z hlam
  set Φ := kernelFeatureMap H z
  set kx := RKHS.kerFun H x 1
  have hkx_adj := adjoint_kerFun_one hK z x
  have hdot : dotProduct (kernelCrossVec K z x)
      ((kernelSampleGram K z + lam • 1)⁻¹ *ᵥ kernelCrossVec K z x) =
      ⟪kx, V.symm (Φ (Φ.adjoint kx))⟫_ℝ := by
    rw [hkx_adj, kernelCovResolvent_symm_kernelFeatureMap hK hlam z,
      ← ContinuousLinearMap.adjoint_inner_left, hkx_adj, PiLp.inner_apply]
    simp [dotProduct, RCLike.inner_apply, mul_comm]
  rw [kernelRidgeVar_def, hdot, kernelCovResolvent_symm_comp_adjoint, inner_sub_right,
    real_inner_smul_right, (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hK).2 x x]
  ring

/-- **Deterministic RKHS posterior error bound**:
`|f x - kernelRidgeMean K lam z (fun i ↦ f (z i) + ε i) x| ≤
  (‖f‖ + √(kernelNoiseQuad K lam z ε / lam)) * kernelRidgeStd K lam z x`. -/
theorem abs_sub_kernelRidgeMean_le (f : H) {n : ℕ} (z : Fin n → Z) (ε : Fin n → ℝ) (x : Z) :
    |f x - kernelRidgeMean K lam z (fun i ↦ f (z i) + ε i) x| ≤
      (‖f‖ + Real.sqrt (kernelNoiseQuad K lam z ε / lam)) * kernelRidgeStd K lam z x := by
  have hK_psd := (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hK).1
  set V := kernelCovResolvent H z hlam
  set Φ := kernelFeatureMap H z
  set kx := RKHS.kerFun H x 1
  have hkx_adj := adjoint_kerFun_one hK z x
  have hmean_eq (w : Fin n → ℝ) : kernelRidgeMean K lam z w x =
      ⟪kx, V.symm (Φ (WithLp.toLp 2 w))⟫_ℝ := by
    rw [kernelRidgeMean_def, kernelCovResolvent_symm_kernelFeatureMap hK hlam z w,
      ← ContinuousLinearMap.adjoint_inner_left, hkx_adj, PiLp.inner_apply]
    simp [dotProduct, RCLike.inner_apply, mul_comm]
  have hdiff : f x - kernelRidgeMean K lam z (fun i ↦ f (z i) + ε i) x =
      lam * ⟪kx, V.symm f⟫_ℝ - kernelRidgeMean K lam z ε x := by
    have hf_adj : Φ.adjoint f = WithLp.toLp 2 (fun i ↦ f (z i)) := by
      ext i
      rw [adjoint_kernelFeatureMap_apply, PiLp.toLp_apply]
    have hmf : kernelRidgeMean K lam z (fun i ↦ f (z i)) x = f x - lam * ⟪kx, V.symm f⟫_ℝ := by
      rw [hmean_eq, ← hf_adj, kernelCovResolvent_symm_comp_adjoint, inner_sub_right,
        real_inner_smul_right, show ⟪kx, f⟫_ℝ = f x by simp [kx]]
    rw [show (fun i ↦ f (z i) + ε i) = (fun i ↦ f (z i)) + ε from rfl,
      kernelRidgeMean_add_obs, hmf]
    ring
  have hcs := inner_pos_symm_sq_le (isSymm_kernelCovResolvent_symm (H := H) z hlam)
    (inner_kernelCovResolvent_symm_nonneg (H := H) z hlam)
  simp only [ContinuousLinearEquiv.coe_coe] at hcs
  have hstd_sq : kernelRidgeStd K lam z x ^ 2 = lam * ⟪kx, V.symm kx⟫_ℝ := by
    rw [sq_kernelRidgeStd hK_psd hlam, kernelRidgeVar_eq_mul_inner_kerFun hK hlam z x]
  have hstd_nn : 0 ≤ lam * ⟪kx, V.symm kx⟫_ℝ := by
    rw [← hstd_sq]
    positivity
  have hf_bound : |lam * ⟪kx, V.symm f⟫_ℝ| ≤ ‖f‖ * kernelRidgeStd K lam z x := by
    refine (sq_le_sq₀ (abs_nonneg _)
      (mul_nonneg (norm_nonneg f) (kernelRidgeStd_nonneg _ _ _ _))).mp ?_
    rw [sq_abs, mul_pow, mul_pow, hstd_sq]
    have hfV : lam * ⟪f, V.symm f⟫_ℝ ≤ ‖f‖ ^ 2 := by
      have h1 := (real_inner_le_norm f (V.symm f)).trans (mul_le_mul_of_nonneg_left
        ((V.symm.toContinuousLinearMap.le_opNorm f).trans (mul_le_mul_of_nonneg_right
          (ContinuousLinearMap.opNorm_posAddSmulEquiv_symm_le _ _ hlam) (norm_nonneg f)))
        (norm_nonneg f))
      exact (mul_le_mul_of_nonneg_left h1 hlam.le).trans_eq (by field_simp [hlam.ne'])
    calc lam ^ 2 * ⟪kx, V.symm f⟫_ℝ ^ 2 ≤ lam ^ 2 * (⟪kx, V.symm kx⟫_ℝ * ⟪f, V.symm f⟫_ℝ) :=
          mul_le_mul_of_nonneg_left (hcs kx f) (sq_nonneg _)
      _ = (lam * ⟪kx, V.symm kx⟫_ℝ) * (lam * ⟪f, V.symm f⟫_ℝ) := by ring
      _ ≤ ‖f‖ ^ 2 * (lam * ⟪kx, V.symm kx⟫_ℝ) := by
          nlinarith [mul_le_mul_of_nonneg_left hfV hstd_nn]
  have hε_bound : |kernelRidgeMean K lam z ε x| ≤
      Real.sqrt (kernelNoiseQuad K lam z ε / lam) * kernelRidgeStd K lam z x := by
    have hquad_eq : ⟪Φ (WithLp.toLp 2 ε), V.symm (Φ (WithLp.toLp 2 ε))⟫_ℝ =
        kernelNoiseQuad K lam z ε := by
      rw [kernelCovResolvent_symm_kernelFeatureMap hK hlam z ε,
        ← ContinuousLinearMap.adjoint_inner_left, adjoint_kernelFeatureMap_comp_self hK,
        PiLp.inner_apply, kernelNoiseQuad_def]
      simp only [RCLike.inner_apply, conj_trivial]
      have hsym : ∀ a b, K a b = K b a := fun a b ↦ by simpa using (hK_psd.isHermitian.apply b a)
      change ((kernelSampleGram K z + lam • 1)⁻¹ *ᵥ ε) ⬝ᵥ (kernelSampleGram K z *ᵥ ε) =
        ε ⬝ᵥ kernelSampleGram K z *ᵥ ((kernelSampleGram K z + lam • 1)⁻¹ *ᵥ ε)
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_kernelSampleGram hsym z).eq,
        dotProduct_comm]
    refine (sq_le_sq₀ (abs_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (kernelRidgeStd_nonneg _ _ _ _))).mp ?_
    rw [sq_abs, mul_pow, Real.sq_sqrt (div_nonneg (kernelNoiseQuad_nonneg hK_psd hlam z ε) hlam.le),
      hstd_sq, hmean_eq ε]
    calc ⟪kx, V.symm (Φ (WithLp.toLp 2 ε))⟫_ℝ ^ 2
        ≤ ⟪kx, V.symm kx⟫_ℝ * ⟪Φ (WithLp.toLp 2 ε), V.symm (Φ (WithLp.toLp 2 ε))⟫_ℝ :=
          hcs kx (Φ (WithLp.toLp 2 ε))
      _ = (kernelNoiseQuad K lam z ε / lam) * (lam * ⟪kx, V.symm kx⟫_ℝ) := by
          rw [hquad_eq]
          field_simp [hlam.ne']
  rw [hdiff]
  exact (abs_sub _ _).trans (by linarith [add_le_add hf_bound hε_bound])

end WithKernel
end RKHSOperatorPushThrough

/-! ### Telescoping log-determinant information gain and Sherman--Morrison quadratic update -/

section TelescopingShermanMorrison
private lemma submatrix_one_add_inv_smul_snoc {Z : Type*} {K : Z → Z → ℝ}
    (hK_sym : ∀ a b, K a b = K b a) (lam : ℝ) {n : ℕ} (z : Fin n → Z) (x : Z) :
    (1 + lam⁻¹ • kernelSampleGram K (Fin.snoc z x)).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (1 + lam⁻¹ • kernelSampleGram K z)
        (Matrix.of fun i (_ : Fin 1) ↦ lam⁻¹ * kernelCrossVec K z x i)
        (Matrix.of fun (_ : Fin 1) j ↦ lam⁻¹ * kernelCrossVec K z x j)
        (Matrix.of fun (_ _ : Fin 1) ↦ 1 + lam⁻¹ * K x x) := by
  have hinl (i : Fin n) : finSumFinEquiv (Sum.inl i) = i.castSucc := rfl
  have hinr (i : Fin 1) : finSumFinEquiv (Sum.inr i) = Fin.last n := by
    apply Fin.ext
    fin_cases i
    simp [finSumFinEquiv]
  ext (i | i) (j | j)
  · rw [Matrix.submatrix_apply, hinl, hinl]
    simp [Matrix.one_apply]
  · rw [Matrix.submatrix_apply, hinl, hinr]
    simp [Fin.ext_iff, Nat.ne_of_lt i.isLt]
  · rw [Matrix.submatrix_apply, hinr, hinl]
    simp [Fin.ext_iff, Nat.ne_of_gt j.isLt, hK_sym]
  · rw [Matrix.submatrix_apply, hinr, hinr]
    fin_cases i
    fin_cases j
    simp

variable {Z : Type*} {K : Z → Z → ℝ} (hK : Matrix.PosSemidef K) {lam : ℝ} (hlam : 0 < lam)
include hK hlam

/-- **One-step Schur determinant identity**. -/
theorem det_one_add_inv_smul_kernelSampleGram_snoc {n : ℕ} (z : Fin n → Z) (x : Z) :
    (1 + lam⁻¹ • kernelSampleGram K (Fin.snoc z x)).det =
      (1 + lam⁻¹ • kernelSampleGram K z).det * (1 + lam⁻¹ * kernelRidgeVar K lam z x) := by
  have hK_sym : ∀ a b, K a b = K b a := fun a b ↦ by simpa using (hK.isHermitian.apply b a)
  set A : Matrix (Fin n) (Fin n) ℝ := 1 + lam⁻¹ • kernelSampleGram K z
  set B : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ ↦ lam⁻¹ * kernelCrossVec K z x i
  set C : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ j ↦ lam⁻¹ * kernelCrossVec K z x j
  set D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 + lam⁻¹ * K x x
  let : Invertible A := Matrix.invertibleOfIsUnitDet A
    (posDef_one_add_inv_smul_kernelSampleGram hK hlam z).det_pos.ne'.isUnit
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv,
    submatrix_one_add_inv_smul_snoc hK_sym lam z x, Matrix.det_fromBlocks₁₁ A B C D]
  congr 1
  rw [Matrix.det_unique]
  have hA_eq : A = lam⁻¹ • (kernelSampleGram K z + lam • 1) := by
    ext i j
    simp only [A, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · simp only [hij, ite_true]
      field_simp [hlam.ne']
      ring
    · simp [hij]
  have hAinv : A⁻¹ = lam • (kernelSampleGram K z + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ := by
    rw [hA_eq, smul_inv_matrix (inv_ne_zero hlam.ne')
      (posDef_kernelSampleGram_add_smul hK hlam z).isUnit, inv_inv]
  have hquad : (∑ k : Fin n, (∑ j : Fin n, lam⁻¹ * kernelCrossVec K z x j * A⁻¹ j k) *
      (lam⁻¹ * kernelCrossVec K z x k)) = lam⁻¹ * dotProduct (kernelCrossVec K z x)
      ((kernelSampleGram K z + lam • 1)⁻¹ *ᵥ kernelCrossVec K z x) := by
    simp_rw [hAinv, Matrix.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec, dotProduct,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(isSymm_kernelSampleGram_add_inv hK hlam z).apply j k]
    field_simp [hlam.ne']
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.invOf_eq_nonsing_inv, D, C, B,
    Matrix.of_apply]
  rw [hquad, kernelRidgeVar_def]
  ring

/-- **Telescoping information gain identity**. -/
theorem kernelInfoGain_eq_sum_log {n : ℕ} (z : Fin n → Z) :
    kernelInfoGain K lam z = (1 / 2 : ℝ) * ∑ t : Fin n,
      Real.log (1 + lam⁻¹ *
        kernelRidgeVar K lam (fun i : Fin t.val ↦ z (i.castLT (i.isLt.trans t.isLt))) (z t)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hdet := det_one_add_inv_smul_kernelSampleGram_snoc hK hlam (Fin.init z) (z (Fin.last m))
    rw [Fin.snoc_init_self] at hdet
    have h1 : 0 < (1 + lam⁻¹ • kernelSampleGram K (Fin.init z)).det :=
      lt_of_lt_of_le zero_lt_one (one_le_det_one_add_inv_smul_kernelSampleGram hK hlam (Fin.init z))
    have h2 : 0 < 1 + lam⁻¹ * kernelRidgeVar K lam (Fin.init z) (z (Fin.last m)) := by
      have hv := kernelRidgeVar_nonneg hK hlam (Fin.init z) (z (Fin.last m))
      positivity
    rw [kernelInfoGain_def, hdet, Real.log_mul h1.ne' h2.ne', mul_add, ← kernelInfoGain_def,
      ih (Fin.init z), Fin.sum_univ_castSucc, mul_add]
    rfl

/-- Diagonal-bounded upper bound on empirical kernel information gain `kernelInfoGain K lam z`. -/
theorem kernelInfoGain_le_of_diag_le {M : ℝ} (hM_nn : 0 ≤ M) {n : ℕ} (z : Fin n → Z)
    (hM : ∀ i, K (z i) (z i) ≤ M) :
    kernelInfoGain K lam z ≤ (n : ℝ) / 2 * Real.log (1 + lam⁻¹ * M) := by
  rw [kernelInfoGain_eq_sum_log hK hlam z]
  have hM_prod : 0 ≤ lam⁻¹ * M := mul_nonneg (inv_nonneg.mpr hlam.le) hM_nn
  have hterm (t : Fin n) : Real.log (1 + lam⁻¹ *
      kernelRidgeVar K lam (fun i : Fin t.val ↦ z (i.castLT (i.isLt.trans t.isLt))) (z t)) ≤
      Real.log (1 + lam⁻¹ * M) := by
    refine Real.log_le_log (by
      have hv := kernelRidgeVar_nonneg hK hlam
        (fun i : Fin t.val ↦ z (i.castLT (i.isLt.trans t.isLt))) (z t)
      positivity) ?_
    have hv_le := (kernelRidgeVar_le_diag hK hlam
      (fun i : Fin t.val ↦ z (i.castLT (i.isLt.trans t.isLt))) (z t)).trans (hM t)
    linarith [mul_le_mul_of_nonneg_left hv_le (inv_nonneg.mpr hlam.le), hM_prod]
  calc (1 / 2 : ℝ) * ∑ t : Fin n, _
      ≤ (1 / 2 : ℝ) * ∑ _t : Fin n, Real.log (1 + lam⁻¹ * M) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hterm t) (by positivity)
    _ = (n : ℝ) / 2 * Real.log (1 + lam⁻¹ * M) := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Boundedness above of the information-gain set defining `maxKernelInfoGain K lam s n`. -/
theorem bddAbove_kernelInfoGain {s : Set Z} (n : ℕ) (hK_bdd : ∃ M, ∀ x ∈ s, K x x ≤ M) :
    BddAbove { v : ℝ | ∃ z : Fin n → Z, (∀ i, z i ∈ s) ∧ kernelInfoGain K lam z = v } := by
  obtain ⟨M, hM⟩ := hK_bdd
  refine ⟨(n : ℝ) / 2 * Real.log (1 + lam⁻¹ * max M 0), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact kernelInfoGain_le_of_diag_le hK hlam (le_max_right M 0) z
    fun i ↦ (hM (z i) (hz i)).trans (le_max_left M 0)

/-- Domination of empirical information gain by maximal information gain `maxKernelInfoGain`. -/
theorem kernelInfoGain_le_maxKernelInfoGain {s : Set Z} {n : ℕ}
    (hK_bdd : ∃ M, ∀ x ∈ s, K x x ≤ M) (z : Fin n → Z) (hz : ∀ i, z i ∈ s) :
    kernelInfoGain K lam z ≤ maxKernelInfoGain K lam s n :=
  le_csSup (bddAbove_kernelInfoGain hK hlam n hK_bdd) ⟨z, hz, rfl⟩

/-- Nonnegativity of maximal kernel information gain `maxKernelInfoGain K lam s n`. -/
theorem maxKernelInfoGain_nonneg (s : Set Z) (n : ℕ) : 0 ≤ maxKernelInfoGain K lam s n :=
  Real.sSup_nonneg fun _ ⟨z, _, hz⟩ ↦ hz ▸ kernelInfoGain_nonneg hK hlam z

/-- **One-step Sherman--Morrison quadratic identity**. -/
theorem kernelNoiseQuad_snoc {n : ℕ} (z : Fin n → Z) (ε : Fin n → ℝ) (x : Z) (η : ℝ) :
    kernelNoiseQuad K lam (Fin.snoc z x) (Fin.snoc ε η) =
      kernelNoiseQuad K lam z ε +
        (2 * η * kernelRidgeMean K lam z ε x + η ^ 2 * (kernelRidgeVar K lam z x / lam) -
          (kernelRidgeMean K lam z ε x) ^ 2) / (1 + kernelRidgeVar K lam z x / lam) := by
  have hK_sym : ∀ a b, K a b = K b a := fun a b ↦ by simpa using (hK.isHermitian.apply b a)
  set A := kernelSampleGram K z + lam • (1 : Matrix (Fin n) (Fin n) ℝ)
  set A' := kernelSampleGram K (Fin.snoc z x) + lam • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
  set v := kernelCrossVec K z x
  set s_x := kernelRidgeVar K lam z x
  set μ_x := kernelRidgeMean K lam z ε x
  set denom := lam + s_x
  have hsx_nn : 0 ≤ s_x := kernelRidgeVar_nonneg hK hlam z x
  have hdenom_pos : 0 < denom := by linarith
  set u := A⁻¹ *ᵥ ε
  set q := A⁻¹ *ᵥ v
  set c := (η - μ_x) / denom
  set w : Fin (n + 1) → ℝ := Fin.snoc (u - c • q) c
  have hA'w : A' *ᵥ w = Fin.snoc ε η := by
    ext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · have hne (j : Fin n) : Fin.last n ≠ j.castSucc :=
        fun h ↦ Nat.ne_of_gt j.isLt (congrArg Fin.val h)
      have hite (j : Fin n) : (if Fin.last n = j.castSucc then (1 : ℝ) else 0) = 0 := by
        simp [hne j]
      have hrow : (A' *ᵥ w) (Fin.last n) = v ⬝ᵥ (u - c • q) + (K x x + lam) * c := by
        simp only [A', Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Matrix.add_apply,
          kernelSampleGram_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          Fin.snoc_castSucc,
          Fin.snoc_last, w, Pi.sub_apply, Pi.smul_apply, v, kernelCrossVec_apply]
        simp [hite, hK_sym x]
      have hvu : v ⬝ᵥ (u - c • q) = μ_x - c * (v ⬝ᵥ q) := by
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
        rfl
      have hK_eq : -(v ⬝ᵥ q) + (K x x + lam) = denom := by
        dsimp only [denom, s_x]
        rw [kernelRidgeVar_def]
        ring
      rw [hrow, hvu, Fin.snoc_last]
      calc μ_x - c * (v ⬝ᵥ q) + (K x x + lam) * c = μ_x + c * (-(v ⬝ᵥ q) + (K x x + lam)) := by
            ring
        _ = η := by
            rw [hK_eq]
            dsimp only [c]
            field_simp [hdenom_pos.ne']
            ring
    · have hne : i.castSucc ≠ Fin.last n := fun h ↦ Nat.ne_of_lt i.isLt (congrArg Fin.val h)
      have hcast (j : Fin n) : (i.castSucc = j.castSucc) ↔ i = j := Fin.castSucc_inj
      have hrow : (A' *ᵥ w) i.castSucc = (A *ᵥ (u - c • q)) i + c * v i := by
        simp only [A', A, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Matrix.add_apply,
          kernelSampleGram_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          Fin.snoc_castSucc,
          Fin.snoc_last, w, Pi.sub_apply, Pi.smul_apply, v, kernelCrossVec_apply]
        simp [hne, hcast, mul_comm _ c]
      rw [hrow, Matrix.mulVec_sub, Matrix.mulVec_smul, mulVec_kernelSampleGram_add_inv hK hlam z ε,
        mulVec_kernelSampleGram_add_inv hK hlam z v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Fin.snoc_castSucc]
      ring
  have hA'inv : A'⁻¹ *ᵥ Fin.snoc ε η = w := by
    have hpd := (posDef_kernelSampleGram_add_smul hK hlam (Fin.snoc z x)).det_pos.ne'.isUnit
    rw [← hA'w, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hpd, Matrix.one_mulVec]
  have hdot_w : Fin.snoc ε η ⬝ᵥ w = ε ⬝ᵥ u + (η - μ_x) ^ 2 / denom := by
    rw [dotProduct, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have heq : ε ⬝ᵥ q = μ_x := by
      have hcomm : ε ⬝ᵥ q = v ⬝ᵥ u := by
        simp only [q, u, dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [(isSymm_kernelSampleGram_add_inv hK hlam z).apply i j]
        ring
      exact hcomm
    calc (∑ i : Fin n, ε i * (u i - c * q i)) + η * c = (ε ⬝ᵥ u - c * (ε ⬝ᵥ q)) + η * c := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, mul_comm (ε _) c, mul_assoc,
            ← Finset.mul_sum]
          rfl
      _ = ε ⬝ᵥ u + (η - μ_x) ^ 2 / denom := by
          rw [heq]
          dsimp only [c]
          ring
  have hsnoc_sq : Fin.snoc ε η ⬝ᵥ Fin.snoc ε η = ε ⬝ᵥ ε + η ^ 2 := by
    rw [dotProduct, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, sq]
    rfl
  rw [kernelNoiseQuad_eq_sub hK hlam (Fin.snoc z x) (Fin.snoc ε η),
    kernelNoiseQuad_eq_sub hK hlam z ε, hA'inv, hdot_w, hsnoc_sq]
  have hden1 : 1 + s_x / lam ≠ 0 := by
    have := hsx_nn
    positivity
  have hden_sum : lam + kernelRidgeVar K lam z x ≠ 0 := hdenom_pos.ne'
  dsimp only [A, u, denom, s_x, μ_x]
  field_simp [hlam.ne', hden_sum, hden1]
  ring

end TelescopingShermanMorrison
end ProbabilityTheory
