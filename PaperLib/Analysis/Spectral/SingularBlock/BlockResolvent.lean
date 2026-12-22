module

public import PaperLib.Analysis.Spectral.HolomorphicProjection
public import PaperLib.Analysis.Spectral.SingularBlock.Spectrum
public import PaperLib.Analysis.InnerProductSpace.RiccatiSubspace

public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Integral.Circle.Integral

/-!
# Block Resolvent and Cauchy-Integral Estimates for Singular Block Families

Block-space embeddings (`inlCLM`, `inrCLM`, `fstCLM`, `sndCLM`, `rectCLM`), operator-norm bounds,
Schur-complement resolvent formulas, radius-scaling invariance of the Dunford–Riesz circle
projection (`circleRieszProjection_smul_radius`, `circleIntegrable_comp_clm`,
`circleIntegral_comp_clm`), and spectral complement characterizations for
`Matrix.SingularBlockFamily`.

## Main declarations

* `Matrix.SingularBlockFamily.inlCLM`, `inrCLM`, `fstCLM`, `sndCLM`, `rectCLM` and norm bounds
* `Matrix.SingularBlockFamily.det_scalar_sub_ne_zero_of_norm_le`,
  `Matrix.SingularBlockFamily.resolvent_toEuclideanCLM_block`
* `Matrix.SingularBlockFamily.circleRieszProjection_smul_radius`,
  `Matrix.SingularBlockFamily.circleIntegral_comp_clm`,
  `Matrix.SingularBlockFamily.circleIntegrable_comp_clm`
* `Matrix.SingularBlockFamily.continuousOn_toEuclideanCLM_inv`,
  `Matrix.SingularBlockFamily.differentiableAt_toEuclideanCLM_inv`
* `Matrix.SingularBlockFamily.spectral_complement_of_circleRieszProjection`,
  `Matrix.SingularBlockFamily.exists_roots_ofFn`,
  `Matrix.SingularBlockFamily.tendsto_rpow_neg_nhdsGT_zero`

## References

* Justo E. Karell, *Spectral Analysis and Redistribution Thresholds for Cut-Cell Finite-Volume
  Methods*, arXiv:2607.28808 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped Topology Matrix.Norms.L2Operator InnerProductSpace Real

namespace Matrix

namespace SingularBlockFamily

section InternalSubspaceHelpers

/-- Isometric injection of the cut-cell block `ℂ^m` into `ℂ^{m + n}`. -/
def inlCLM (m n : ℕ) :
    EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m ⊕ Fin n) :=
  (LinearIsometry.piLpExtendByZero 2 ℂ ℂ ⟨Sum.inl, Sum.inl_injective⟩).toContinuousLinearMap

/-- Isometric injection of the regular-cell block `ℂ^n` into `ℂ^{m + n}`. -/
def inrCLM (m n : ℕ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m ⊕ Fin n) :=
  (LinearIsometry.piLpExtendByZero 2 ℂ ℂ ⟨Sum.inr, Sum.inr_injective⟩).toContinuousLinearMap

/-- Orthogonal projection of `ℂ^{m + n}` onto its first `m` cut-cell coordinates. -/
def fstCLM (m n : ℕ) :
    EuclideanSpace ℂ (Fin m ⊕ Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ x (Sum.inl i))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Orthogonal projection of `ℂ^{m + n}` onto its last `n` regular-cell coordinates. -/
def sndCLM (m n : ℕ) :
    EuclideanSpace ℂ (Fin m ⊕ Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun j ↦ x (Sum.inr j))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Operator norm bound `‖inlCLM m n‖ ≤ 1`. -/
lemma norm_inlCLM_le (m n : ℕ) : ‖inlCLM m n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]
    exact (LinearIsometry.piLpExtendByZero 2 ℂ ℂ ⟨Sum.inl, Sum.inl_injective⟩).norm_map x |>.le

/-- Operator norm bound `‖inrCLM m n‖ ≤ 1`. -/
lemma norm_inrCLM_le (m n : ℕ) : ‖inrCLM m n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]
    exact (LinearIsometry.piLpExtendByZero 2 ℂ ℂ ⟨Sum.inr, Sum.inr_injective⟩).norm_map x |>.le

/-- Operator norm bound `‖fstCLM m n‖ ≤ 1`. -/
lemma norm_fstCLM_le (m n : ℕ) : ‖fstCLM m n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, fstCLM,
      LinearMap.coe_toContinuousLinearMap']
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Operator norm bound `‖sndCLM m n‖ ≤ 1`. -/
lemma norm_sndCLM_le (m n : ℕ) : ‖sndCLM m n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, sndCLM,
      LinearMap.coe_toContinuousLinearMap']
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp]
lemma fstCLM_inlCLM (m n : ℕ) (u : EuclideanSpace ℂ (Fin m)) :
    fstCLM m n (inlCLM m n u) = u := by
  ext i
  exact LinearIsometry.piLpExtendByZero_apply_apply ⟨Sum.inl, Sum.inl_injective⟩ u i

@[simp]
lemma sndCLM_inlCLM (m n : ℕ) (u : EuclideanSpace ℂ (Fin m)) :
    sndCLM m n (inlCLM m n u) = 0 := by
  ext j
  exact LinearIsometry.piLpExtendByZero_apply_eq_zero (by simp) u

@[simp]
lemma fstCLM_inrCLM (m n : ℕ) (v : EuclideanSpace ℂ (Fin n)) :
    fstCLM m n (inrCLM m n v) = 0 := by
  ext i
  exact LinearIsometry.piLpExtendByZero_apply_eq_zero (by simp) v

@[simp]
lemma sndCLM_inrCLM (m n : ℕ) (v : EuclideanSpace ℂ (Fin n)) :
    sndCLM m n (inrCLM m n v) = v := by
  ext j
  exact LinearIsometry.piLpExtendByZero_apply_apply ⟨Sum.inr, Sum.inr_injective⟩ v j

/-- Direct-sum decomposition `inlCLM (fstCLM x) + inrCLM (sndCLM x) = x`. -/
lemma inlCLM_fstCLM_add_inrCLM_sndCLM (m n : ℕ)
    (x : EuclideanSpace ℂ (Fin m ⊕ Fin n)) :
    inlCLM m n (fstCLM m n x) + inrCLM m n (sndCLM m n x) = x := by
  ext (i | j)
  · change Function.extend Sum.inl (fun a ↦ x (Sum.inl a)) 0 (Sum.inl i) +
        Function.extend Sum.inr (fun b ↦ x (Sum.inr b)) 0 (Sum.inl i) = x (Sum.inl i)
    rw [Sum.inl_injective.extend_apply,
      Function.extend_apply' _ _ _ (by simp : Sum.inl i ∉ Set.range Sum.inr)]
    simp
  · change Function.extend Sum.inl (fun a ↦ x (Sum.inl a)) 0 (Sum.inr j) +
        Function.extend Sum.inr (fun b ↦ x (Sum.inr b)) 0 (Sum.inr j) = x (Sum.inr j)
    rw [Function.extend_apply' _ _ _ (by simp : Sum.inr j ∉ Set.range Sum.inl),
      Sum.inr_injective.extend_apply]
    simp

/-- Continuous linear map induced by a rectangular complex matrix `A : Matrix ι κ ℂ`. -/
def rectCLM {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℂ) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ ι :=
  (Matrix.toEuclideanLin (𝕜 := ℂ) A).toContinuousLinearMap

private lemma rectCLM_eq_toEuclideanCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    rectCLM A = Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A := by
  ext x i
  rfl

private lemma fstCLM_toEuclideanCLM {m n : ℕ}
    (M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ) (x : EuclideanSpace ℂ (Fin m ⊕ Fin n)) :
    fstCLM m n (Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ) M x) =
      rectCLM M.toBlocks₁₁ (fstCLM m n x) + rectCLM M.toBlocks₁₂ (sndCLM m n x) := by
  ext i
  rw [← rectCLM_eq_toEuclideanCLM]
  change (M *ᵥ x.ofLp) (Sum.inl i) =
    (M.toBlocks₁₁ *ᵥ (fstCLM m n x).ofLp) i + (M.toBlocks₁₂ *ᵥ (sndCLM m n x).ofLp) i
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rfl

private lemma sndCLM_toEuclideanCLM {m n : ℕ}
    (M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ) (x : EuclideanSpace ℂ (Fin m ⊕ Fin n)) :
    sndCLM m n (Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ) M x) =
      rectCLM M.toBlocks₂₁ (fstCLM m n x) + rectCLM M.toBlocks₂₂ (sndCLM m n x) := by
  ext j
  rw [← rectCLM_eq_toEuclideanCLM]
  change (M *ᵥ x.ofLp) (Sum.inr j) =
    (M.toBlocks₂₁ *ᵥ (fstCLM m n x).ofLp) j + (M.toBlocks₂₂ *ᵥ (sndCLM m n x).ofLp) j
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rfl

private lemma rectCLM_apply_comp {ι κ μ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    (A : Matrix ι κ ℂ) (B : Matrix κ μ ℂ) (x : EuclideanSpace ℂ μ) :
    rectCLM (A * B) x = rectCLM A (rectCLM B x) := by
  ext i
  change ((A * B) *ᵥ x.ofLp) i = (A *ᵥ (B *ᵥ x.ofLp)) i
  rw [Matrix.mulVec_mulVec]

private lemma rectCLM_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℂ ι) :
    rectCLM (1 : Matrix ι ι ℂ) x = x := by
  ext i
  change ((1 : Matrix ι ι ℂ) *ᵥ x.ofLp) i = x.ofLp i
  rw [Matrix.one_mulVec]

private lemma rectCLM_zero {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] (x : EuclideanSpace ℂ κ) :
    rectCLM (0 : Matrix ι κ ℂ) x = 0 := by
  ext i
  change ((0 : Matrix ι κ ℂ) *ᵥ x.ofLp) i = 0
  rw [Matrix.zero_mulVec, Pi.zero_apply]

private lemma rectCLM_scalar_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ℂ) (x : EuclideanSpace ℂ ι) :
    rectCLM (Matrix.scalar ι z) x = z • x := by
  ext i
  change (Matrix.scalar ι z *ᵥ x.ofLp) i = z * x.ofLp i
  rw [Matrix.scalar_apply, Matrix.mulVec_diagonal]

private lemma rectCLM_sub_apply {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] (A B : Matrix ι κ ℂ) (x : EuclideanSpace ℂ κ) :
    rectCLM (A - B) x = rectCLM A x - rectCLM B x := by
  ext i
  change ((A - B) *ᵥ x.ofLp) i = (A *ᵥ x.ofLp) i - (B *ᵥ x.ofLp) i
  rw [Matrix.sub_mulVec, Pi.sub_apply]

private lemma rectCLM_add_apply {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] (A B : Matrix ι κ ℂ) (x : EuclideanSpace ℂ κ) :
    rectCLM (A + B) x = rectCLM A x + rectCLM B x := by
  ext i
  change ((A + B) *ᵥ x.ofLp) i = (A *ᵥ x.ofLp) i + (B *ᵥ x.ofLp) i
  rw [Matrix.add_mulVec, Pi.add_apply]

private lemma rectCLM_neg_apply {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℂ) (x : EuclideanSpace ℂ κ) :
    rectCLM (-A) x = -rectCLM A x := by
  ext i
  change ((-A) *ᵥ x.ofLp) i = -(A *ᵥ x.ofLp) i
  rw [Matrix.neg_mulVec, Pi.neg_apply]

/-- Subtraction distributes over `Matrix.toEuclideanCLM` applied to a vector. -/
lemma toEuclideanCLM_sub_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (A - B) x =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A x -
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B x := by
  simp_rw [← rectCLM_eq_toEuclideanCLM, rectCLM_sub_apply]

/-- Operator norm of `rectCLM A` is bounded by the `ℓ²` matrix norm `‖A‖`. -/
lemma norm_rectCLM_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℂ) :
    ‖rectCLM A‖ ≤ ‖A‖ := by
  classical
  rw [ContinuousLinearMap.opNorm_le_iff (norm_nonneg _)]
  intro x
  exact Matrix.l2_opNorm_mulVec A x

/-- Invertibility and `‖(z I - Q)⁻¹‖ ≤ 2 / ‖z‖` whenever `z ≠ 0` and `‖Q‖ ≤ ‖z‖ / 2`. -/
lemma det_scalar_sub_ne_zero_of_norm_le {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ)
    {z : ℂ} (hz : z ≠ 0) (hQ : ‖Q‖ ≤ ‖z‖ / 2) :
    (Matrix.scalar (Fin n) z - Q).det ≠ 0 ∧ ‖(Matrix.scalar (Fin n) z - Q)⁻¹‖ ≤ 2 / ‖z‖ := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.scalar (Fin n) z
  have hD_det : D.det ≠ 0 := by simp [D, hz]
  have hD_inv : D⁻¹ = Matrix.scalar (Fin n) z⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D, mul_inv_cancel₀ hz]
    · simp [D, hij]
  have hD_inv_norm : ‖D⁻¹‖ ≤ ‖z‖⁻¹ := by
    have hsmul : Matrix.scalar (Fin n) z⁻¹ = z⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hD_inv, hsmul, norm_smul, norm_inv]
    exact mul_le_of_le_one_right (by positivity) Matrix.l2_opNorm_one_le
  have hDQ : ‖D⁻¹‖ * ‖-Q‖ ≤ 1 / 2 := by
    calc ‖D⁻¹‖ * ‖-Q‖ = ‖D⁻¹‖ * ‖Q‖ := by rw [norm_neg]
      _ ≤ ‖z‖⁻¹ * (‖z‖ / 2) := mul_le_mul hD_inv_norm hQ (norm_nonneg _) (by positivity)
      _ = 1 / 2 := by field_simp [hz_pos.ne']
  have hsum_eq : D + (-Q) = Matrix.scalar (Fin n) z - Q := sub_eq_add_neg _ _
  obtain ⟨hdet, hnorm_sum⟩ := det_add_ne_zero_and_norm_inv_le D (-Q) hD_det hDQ
  rw [hsum_eq] at hdet hnorm_sum
  refine ⟨hdet, ?_⟩
  calc ‖(Matrix.scalar (Fin n) z - Q)⁻¹‖ ≤ 2 * ‖D⁻¹‖ := hnorm_sum
    _ ≤ 2 * ‖z‖⁻¹ := mul_le_mul_of_nonneg_left hD_inv_norm (by norm_num)
    _ = 2 / ‖z‖ := by ring

/-- Block Schur-complement resolvent formulas for `Matrix.toEuclideanCLM M` at `z`. -/
lemma resolvent_toEuclideanCLM_block {m n : ℕ}
    (M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ) (z : ℂ)
    (h22 : (Matrix.scalar (Fin n) z - M.toBlocks₂₂).det ≠ 0)
    (h11 : ((Matrix.scalar (Fin m) z - M.toBlocks₁₁) -
      M.toBlocks₁₂ * (Matrix.scalar (Fin n) z - M.toBlocks₂₂)⁻¹ * M.toBlocks₂₁).det ≠ 0) :
    let M₂₂ := Matrix.scalar (Fin n) z - M.toBlocks₂₂
    let S₁₁ := (Matrix.scalar (Fin m) z - M.toBlocks₁₁) - M.toBlocks₁₂ * M₂₂⁻¹ * M.toBlocks₂₁
    let T := Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ) M
    z ∈ _root_.resolventSet ℂ T ∧
      (∀ u : EuclideanSpace ℂ (Fin m),
        fstCLM m n (_root_.resolvent T z (inlCLM m n u)) =
          Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) S₁₁⁻¹ u) ∧
      (∀ u : EuclideanSpace ℂ (Fin m),
        sndCLM m n (_root_.resolvent T z (inlCLM m n u)) =
          rectCLM (M₂₂⁻¹ * M.toBlocks₂₁ * S₁₁⁻¹) u) ∧
      (∀ v : EuclideanSpace ℂ (Fin n),
        sndCLM m n (_root_.resolvent T z (inrCLM m n v)) =
          Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
            (M₂₂⁻¹ + M₂₂⁻¹ * M.toBlocks₂₁ * S₁₁⁻¹ * M.toBlocks₁₂ * M₂₂⁻¹) v) := by
  intro M₂₂ S₁₁ T
  have hM₂₂_mul : M₂₂ * M₂₂⁻¹ = 1 := Matrix.mul_nonsing_inv M₂₂ (isUnit_iff_ne_zero.mpr h22)
  have hS₁₁_mul : S₁₁ * S₁₁⁻¹ = 1 := Matrix.mul_nonsing_inv S₁₁ (isUnit_iff_ne_zero.mpr h11)
  let _ : Invertible M₂₂ := invertibleOfIsUnitDet M₂₂ (isUnit_iff_ne_zero.mpr h22)
  have hblk : Matrix.scalar (Fin m ⊕ Fin n) z - M =
      Matrix.fromBlocks (Matrix.scalar (Fin m) z - M.toBlocks₁₁)
        (-M.toBlocks₁₂) (-M.toBlocks₂₁) M₂₂ := by
    ext (i | i) (j | j)
    · by_cases hij : i = j <;> simp [M₂₂, hij, sub_eq_add_neg] <;> rfl
    · simp [M₂₂, sub_eq_add_neg]; rfl
    · simp [M₂₂, sub_eq_add_neg]; rfl
    · by_cases hij : i = j <;> simp [M₂₂, hij, sub_eq_add_neg] <;> rfl
  have hdet_M : (Matrix.scalar (Fin m ⊕ Fin n) z - M).det ≠ 0 := by
    rw [hblk, Matrix.det_fromBlocks₂₂, invOf_eq_nonsing_inv]
    have hschur : Matrix.scalar (Fin m) z - M.toBlocks₁₁ -
        (-M.toBlocks₁₂) * M₂₂⁻¹ * (-M.toBlocks₂₁) = S₁₁ := by
      simp [S₁₁, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [hschur]
    exact mul_ne_zero h22 h11
  let A : EuclideanSpace ℂ (Fin m ⊕ Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m ⊕ Fin n) :=
    algebraMap ℂ (EuclideanSpace ℂ (Fin m ⊕ Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m ⊕ Fin n)) z - T
  have hA_unit : IsUnit A := by
    have h1 : IsUnit (Matrix.scalar (Fin m ⊕ Fin n) z - M) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_M)
    have h2 : IsUnit (Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ)
        (Matrix.scalar (Fin m ⊕ Fin n) z - M)) :=
      (MulEquiv.isUnit_map
        (Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ)).toMulEquiv).mpr h1
    rw [map_sub, show Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ)
        (Matrix.scalar (Fin m ⊕ Fin n) z) =
      algebraMap ℂ (EuclideanSpace ℂ (Fin m ⊕ Fin n) →L[ℂ]
        EuclideanSpace ℂ (Fin m ⊕ Fin n)) z from
      (Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ)).toAlgEquiv.commutes z] at h2
    exact h2
  have hres_z : z ∈ _root_.resolventSet ℂ T := hA_unit
  have hA_fst : ∀ w : EuclideanSpace ℂ (Fin m ⊕ Fin n),
      fstCLM m n (A w) =
        rectCLM (Matrix.scalar (Fin m) z - M.toBlocks₁₁) (fstCLM m n w) -
          rectCLM M.toBlocks₁₂ (sndCLM m n w) := fun w ↦ by
    simp only [A, T, sub_apply, Algebra.algebraMap_eq_smul_one,
      smul_apply, one_apply_eq_self, map_sub, map_smul,
      fstCLM_toEuclideanCLM, rectCLM_sub_apply, rectCLM_scalar_apply]
    abel
  have hA_snd : ∀ w : EuclideanSpace ℂ (Fin m ⊕ Fin n),
      sndCLM m n (A w) =
        -rectCLM M.toBlocks₂₁ (fstCLM m n w) + rectCLM M₂₂ (sndCLM m n w) := fun w ↦ by
    simp only [A, T, M₂₂, sub_apply, Algebra.algebraMap_eq_smul_one,
      smul_apply, one_apply_eq_self, map_sub, map_smul,
      sndCLM_toEuclideanCLM, rectCLM_sub_apply, rectCLM_scalar_apply]
    abel
  have h_apply_eq : ∀ {w y : EuclideanSpace ℂ (Fin m ⊕ Fin n)},
      A w = y → _root_.resolvent T z y = w := fun {w y} hwy ↦ by
    have hres_def : _root_.resolvent T z = ((hA_unit.unit⁻¹ : (_ →L[ℂ] _)ˣ) : _ →L[ℂ] _) := by
      rw [_root_.resolvent, show algebraMap ℂ _ z - T = (hA_unit.unit : _ →L[ℂ] _) from
        hA_unit.unit_spec.symm, Ring.inverse_unit]
    have hinv_mul : ((hA_unit.unit⁻¹ : (_ →L[ℂ] _)ˣ) : _ →L[ℂ] _) * A = 1 := by
      simpa only [IsUnit.unit_spec] using hA_unit.unit.inv_mul
    rw [hres_def, ← hwy, ← mul_apply_eq_comp, hinv_mul, one_apply_eq_self]
  have hinl_sol : ∀ u : EuclideanSpace ℂ (Fin m),
      A (inlCLM m n (rectCLM S₁₁⁻¹ u) +
        inrCLM m n (rectCLM (M₂₂⁻¹ * M.toBlocks₂₁ * S₁₁⁻¹) u)) = inlCLM m n u := fun u ↦ by
    let w₁ := rectCLM S₁₁⁻¹ u
    let w₂ := rectCLM (M₂₂⁻¹ * M.toBlocks₂₁ * S₁₁⁻¹) u
    let w := inlCLM m n w₁ + inrCLM m n w₂
    change A w = inlCLM m n u
    rw [← inlCLM_fstCLM_add_inrCLM_sndCLM m n (A w), ← inlCLM_fstCLM_add_inrCLM_sndCLM m n
      (inlCLM m n u), fstCLM_inlCLM, sndCLM_inlCLM]
    congr 1
    · congr 1
      rw [hA_fst]
      simp only [w, map_add, fstCLM_inlCLM, fstCLM_inrCLM, add_zero, sndCLM_inlCLM,
        sndCLM_inrCLM, zero_add, w₁, w₂, ← rectCLM_apply_comp, ← rectCLM_sub_apply]
      have hS : (Matrix.scalar (Fin m) z - M.toBlocks₁₁) * S₁₁⁻¹ -
          M.toBlocks₁₂ * (M₂₂⁻¹ * M.toBlocks₂₁ * S₁₁⁻¹) = 1 := by
        calc (Matrix.scalar (Fin m) z - M.toBlocks₁₁) * S₁₁⁻¹ -
              M.toBlocks₁₂ * (M₂₂⁻¹ * M.toBlocks₂₁ * S₁₁⁻¹)
            = ((Matrix.scalar (Fin m) z - M.toBlocks₁₁) -
                M.toBlocks₁₂ * M₂₂⁻¹ * M.toBlocks₂₁) * S₁₁⁻¹ := by
              simp only [Matrix.mul_assoc, sub_mul]
          _ = S₁₁ * S₁₁⁻¹ := rfl
          _ = 1 := hS₁₁_mul
      rw [hS, rectCLM_one_apply]
    · congr 1
      rw [hA_snd]
      simp only [w, map_add, fstCLM_inlCLM, fstCLM_inrCLM, add_zero, sndCLM_inlCLM,
        sndCLM_inrCLM, zero_add, w₁, w₂, ← rectCLM_apply_comp, ← rectCLM_neg_apply,
        ← rectCLM_add_apply]
      have h0 : -(M.toBlocks₂₁ * S₁₁⁻¹) + M₂₂ * (M₂₂⁻¹ * M.toBlocks₂₁ * S₁₁⁻¹) = 0 := by
        calc -(M.toBlocks₂₁ * S₁₁⁻¹) + M₂₂ * (M₂₂⁻¹ * M.toBlocks₂₁ * S₁₁⁻¹)
            = -M.toBlocks₂₁ * S₁₁⁻¹ + ((M₂₂ * M₂₂⁻¹) * M.toBlocks₂₁) * S₁₁⁻¹ := by
              simp only [Matrix.mul_assoc, Matrix.neg_mul]
          _ = -M.toBlocks₂₁ * S₁₁⁻¹ + M.toBlocks₂₁ * S₁₁⁻¹ := by
              rw [hM₂₂_mul, Matrix.one_mul]
          _ = 0 := by simp [Matrix.neg_mul]
      rw [h0, rectCLM_zero]
  refine ⟨hres_z, fun u ↦ ?_, fun u ↦ ?_, fun v ↦ ?_⟩
  · rw [h_apply_eq (hinl_sol u), ← rectCLM_eq_toEuclideanCLM]
    simp [fstCLM_inlCLM, fstCLM_inrCLM]
  · rw [h_apply_eq (hinl_sol u)]
    simp [sndCLM_inlCLM, sndCLM_inrCLM]
  · let w₁ := rectCLM (S₁₁⁻¹ * M.toBlocks₁₂ * M₂₂⁻¹) v
    let w₂ := rectCLM (M₂₂⁻¹ + M₂₂⁻¹ * M.toBlocks₂₁ * S₁₁⁻¹ * M.toBlocks₁₂ * M₂₂⁻¹) v
    let w := inlCLM m n w₁ + inrCLM m n w₂
    have hw_eq : A w = inrCLM m n v := by
      rw [← inlCLM_fstCLM_add_inrCLM_sndCLM m n (A w), ← inlCLM_fstCLM_add_inrCLM_sndCLM m n
        (inrCLM m n v), fstCLM_inrCLM, sndCLM_inrCLM]
      congr 1
      · congr 1
        rw [hA_fst]
        simp only [w, map_add, fstCLM_inlCLM, fstCLM_inrCLM, add_zero, sndCLM_inlCLM,
          sndCLM_inrCLM, zero_add, w₁, w₂, ← rectCLM_apply_comp, ← rectCLM_sub_apply]
        have h0 : (Matrix.scalar (Fin m) z - M.toBlocks₁₁) * (S₁₁⁻¹ * M.toBlocks₁₂ * M₂₂⁻¹) -
            M.toBlocks₁₂ * (M₂₂⁻¹ + M₂₂⁻¹ * M.toBlocks₂₁ * S₁₁⁻¹ * M.toBlocks₁₂ * M₂₂⁻¹) = 0 := by
          calc (Matrix.scalar (Fin m) z - M.toBlocks₁₁) * (S₁₁⁻¹ * M.toBlocks₁₂ * M₂₂⁻¹) -
                M.toBlocks₁₂ * (M₂₂⁻¹ + M₂₂⁻¹ * M.toBlocks₂₁ * S₁₁⁻¹ * M.toBlocks₁₂ * M₂₂⁻¹)
              = (((Matrix.scalar (Fin m) z - M.toBlocks₁₁) -
                  M.toBlocks₁₂ * M₂₂⁻¹ * M.toBlocks₂₁) * S₁₁⁻¹) * (M.toBlocks₁₂ * M₂₂⁻¹) -
                  M.toBlocks₁₂ * M₂₂⁻¹ := by
                simp only [Matrix.mul_add, Matrix.mul_assoc, Matrix.sub_mul]
                abel_nf
            _ = (S₁₁ * S₁₁⁻¹) * (M.toBlocks₁₂ * M₂₂⁻¹) - M.toBlocks₁₂ * M₂₂⁻¹ := rfl
            _ = 0 := by rw [hS₁₁_mul, Matrix.one_mul, sub_self]
        rw [h0, rectCLM_zero]
      · congr 1
        rw [hA_snd]
        simp only [w, map_add, fstCLM_inlCLM, fstCLM_inrCLM, add_zero, sndCLM_inlCLM,
          sndCLM_inrCLM, zero_add, w₁, w₂, ← rectCLM_apply_comp, ← rectCLM_neg_apply,
          ← rectCLM_add_apply]
        have h1 : -(M.toBlocks₂₁ * (S₁₁⁻¹ * M.toBlocks₁₂ * M₂₂⁻¹)) +
            M₂₂ * (M₂₂⁻¹ + M₂₂⁻¹ * M.toBlocks₂₁ * S₁₁⁻¹ * M.toBlocks₁₂ * M₂₂⁻¹) = 1 := by
          calc -(M.toBlocks₂₁ * (S₁₁⁻¹ * M.toBlocks₁₂ * M₂₂⁻¹)) +
                M₂₂ * (M₂₂⁻¹ + M₂₂⁻¹ * M.toBlocks₂₁ * S₁₁⁻¹ * M.toBlocks₁₂ * M₂₂⁻¹)
              = M₂₂ * M₂₂⁻¹ + (-M.toBlocks₂₁ + (M₂₂ * M₂₂⁻¹) * M.toBlocks₂₁) *
                  (S₁₁⁻¹ * M.toBlocks₁₂ * M₂₂⁻¹) := by
                simp only [Matrix.mul_add, Matrix.mul_assoc, Matrix.add_mul, Matrix.neg_mul]
                abel
            _ = 1 + (0 : Matrix (Fin n) (Fin m) ℂ) * (S₁₁⁻¹ * M.toBlocks₁₂ * M₂₂⁻¹) := by
                rw [hM₂₂_mul, Matrix.one_mul, neg_add_cancel]
            _ = 1 := by simp
        rw [h1, rectCLM_one_apply]
    rw [h_apply_eq hw_eq, ← rectCLM_eq_toEuclideanCLM]
    simp [w, w₂]

/-- Scaling the circle radius by `a⁻¹` matches scaling the operator by `a > 0` in the
circle Riesz projection. -/
lemma circleRieszProjection_smul_radius {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (T : E →L[ℂ] E) {a r : ℝ} (ha : 0 < a) :
    ContinuousLinearMap.circleRieszProjection T 0 (a⁻¹ * r) =
      ContinuousLinearMap.circleRieszProjection ((a : ℂ) • T) 0 r := by
  let ca : ℂ := (a : ℂ)
  have hca : ca ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  let uca : ℂˣ := Units.mk0 ca hca
  let uca_inv : ℂˣ := Units.mk0 ca⁻¹ (inv_ne_zero hca)
  have hres_eq : ∀ w : ℂ, _root_.resolvent T (ca⁻¹ * w) = ca • _root_.resolvent (ca • T) w := by
    intro w
    let A : E →L[ℂ] E := algebraMap ℂ (E →L[ℂ] E) w - ca • T
    have hA_eq : algebraMap ℂ (E →L[ℂ] E) (ca⁻¹ * w) - T = ca⁻¹ • A := by
      simp only [A, Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, mul_comm ca⁻¹ w,
        inv_mul_cancel₀ hca, one_smul]
    rw [_root_.resolvent, _root_.resolvent, hA_eq]
    by_cases hu : IsUnit A
    · have hu' : IsUnit (ca⁻¹ • A) := hu.smul uca_inv
      have hinv1 : Ring.inverse (ca⁻¹ • A) = ((hu'.unit⁻¹ : (_ →L[ℂ] _)ˣ) : E →L[ℂ] E) := by
        conv_lhs => rw [← hu'.unit_spec]
        exact Ring.inverse_unit hu'.unit
      have hinv2 : Ring.inverse A = ((hu.unit⁻¹ : (_ →L[ℂ] _)ˣ) : E →L[ℂ] E) := by
        conv_lhs => rw [← hu.unit_spec]
        exact Ring.inverse_unit hu.unit
      rw [hinv1, hinv2]
      let ui : E →L[ℂ] E := ((hu.unit⁻¹ : (_ →L[ℂ] _)ˣ) : E →L[ℂ] E)
      let ui' : E →L[ℂ] E := ((hu'.unit⁻¹ : (_ →L[ℂ] _)ˣ) : E →L[ℂ] E)
      have h1 : (hu.unit : E →L[ℂ] E) * ui' = ca • 1 := by
        have hmul := hu'.unit.mul_inv
        have hcoe : (hu'.unit : E →L[ℂ] E) = ca⁻¹ • (hu.unit : E →L[ℂ] E) := by
          rw [hu'.unit_spec, hu.unit_spec]
        rw [hcoe, smul_mul_assoc] at hmul
        simpa [ca, smul_smul, mul_inv_cancel₀ hca] using congrArg (ca • ·) hmul
      have h2 := congrArg (ui * ·) h1
      rw [← mul_assoc, hu.unit.inv_mul, one_mul, mul_smul_comm, mul_one] at h2
      exact h2
    · have hca_eq : ca • (ca⁻¹ • A) = A := by rw [smul_smul, mul_inv_cancel₀ hca, one_smul]
      have hu' : ¬ IsUnit (ca⁻¹ • A) := fun h ↦ hu (hca_eq ▸ h.smul uca)
      rw [Ring.inverse_non_unit _ hu', Ring.inverse_non_unit _ hu, smul_zero]
  rw [ContinuousLinearMap.circleRieszProjection_def,
    ContinuousLinearMap.circleRieszProjection_def]
  simp only [circleIntegral]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hcm : circleMap 0 (a⁻¹ * r) θ = ca⁻¹ * circleMap 0 r θ := by
    simp only [circleMap, zero_add, Complex.ofReal_mul, Complex.ofReal_inv, ca, mul_assoc]
  have hderiv : deriv (circleMap 0 (a⁻¹ * r)) θ = ca⁻¹ * deriv (circleMap 0 r) θ := by
    simp only [deriv_circleMap, hcm, mul_assoc]
  rw [hcm, hderiv, hres_eq, smul_smul]
  congr 1
  field_simp [hca]

/-- Commutation of a continuous `ℂ`-linear map with a circle integral. -/
lemma circleIntegral_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] F) {f : ℂ → E} {c : ℂ} {R : ℝ} (hf : CircleIntegrable f c R) :
    L (∮ z in C(c, R), f z) = ∮ z in C(c, R), L (f z) :=
  (L.circleIntegral_comp_comm hf).symm

/-- Postcomposition with a continuous `ℂ`-linear map preserves `CircleIntegrable`. -/
lemma circleIntegrable_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : E →L[ℂ] F) {f : ℂ → E} {c : ℂ} {R : ℝ} (hf : CircleIntegrable f c R) :
    CircleIntegrable (fun z ↦ L (f z)) c R :=
  ⟨(L.restrictScalars ℝ).integrable_comp hf.1, (L.restrictScalars ℝ).integrable_comp hf.2⟩

private lemma matrix_inv_eq_sum_single {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    M⁻¹ = ∑ i : Fin m, ∑ j : Fin m,
      ((M.det⁻¹ * M.adjugate i j : ℂ) • Matrix.single i j (1 : ℂ)) := by
  ext a b
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single a (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi]) (by simp),
    Finset.sum_eq_single b (fun j _ hj ↦ by simp [hj]) (by simp)]
  simp

private lemma continuousOn_sum_finset {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (Ω : Set ℂ) (hf : ∀ i ∈ s, ContinuousOn (f i) Ω) :
    ContinuousOn (fun z ↦ ∑ i ∈ s, f i z) Ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    have heq : (fun z ↦ ∑ i ∈ insert a s, f i z) = fun z ↦ f a z + ∑ i ∈ s, f i z := by
      ext z; rw [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_prod_finset {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (Ω : Set ℂ) (hf : ∀ i ∈ s, ContinuousOn (f i) Ω) :
    ContinuousOn (fun z ↦ ∏ i ∈ s, f i z) Ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    have heq : (fun z ↦ ∏ i ∈ insert a s, f i z) = fun z ↦ f a z * ∏ i ∈ s, f i z := by
      ext z; rw [Finset.prod_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `z ↦ Matrix.toEuclideanCLM (B z)⁻¹` on a set `Ω` where `B` is continuous and
pointwise nonsingular. -/
lemma continuousOn_toEuclideanCLM_inv {m : ℕ} (B : ℂ → Matrix (Fin m) (Fin m) ℂ)
    (Ω : Set ℂ) (hcont : ContinuousOn B Ω) (hdet : ∀ z ∈ Ω, (B z).det ≠ 0) :
    ContinuousOn (fun z ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (B z)⁻¹) Ω := by
  have hentry : ∀ i j : Fin m, ContinuousOn (fun z ↦ B z i j) Ω := fun i j ↦
    (continuousOn_pi.mp (continuousOn_pi.mp hcont i) j)
  have hdet_cont : ContinuousOn (fun z ↦ (B z).det) Ω := by
    have hdet_eq : (fun z ↦ (B z).det) = fun z ↦
        ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin m, B z (σ i) i := by
      ext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul]
    rw [hdet_eq]
    exact continuousOn_sum_finset Finset.univ
      (fun (σ : Equiv.Perm (Fin m)) z ↦ (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin m, B z (σ i) i)
      Ω fun σ _ ↦ continuousOn_const.mul
        (continuousOn_prod_finset Finset.univ (fun i z ↦ B z (σ i) i) Ω fun i _ ↦ hentry (σ i) i)
  have hdet_inv_cont : ContinuousOn (fun z ↦ ((B z).det)⁻¹) Ω := hdet_cont.inv₀ hdet
  have hadj_cont : ∀ i j : Fin m, ContinuousOn (fun z ↦ (B z).adjugate i j) Ω := fun i j ↦ by
    let g : Equiv.Perm (Fin m) → Fin m → ℂ → ℂ := fun σ k z ↦
      if σ k = j then (if k = i then 1 else 0) else B z (σ k) k
    have hadj_eq : (fun z ↦ (B z).adjugate i j) = fun z ↦
        ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℂ) * ∏ k : Fin m, g σ k z := by
      ext z
      rw [Matrix.adjugate_apply, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul]
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp [g, Matrix.updateRow_apply, Pi.single_apply]
    rw [hadj_eq]
    refine continuousOn_sum_finset Finset.univ
      (fun (σ : Equiv.Perm (Fin m)) z ↦ (Equiv.Perm.sign σ : ℂ) * ∏ k : Fin m, g σ k z)
      Ω fun σ _ ↦ continuousOn_const.mul (continuousOn_prod_finset Finset.univ (g σ) Ω fun k _ ↦ ?_)
    by_cases hk : σ k = j
    · simp [g, hk, continuousOn_const]
    · simp [g, hk, hentry (σ k) k]
  have hsum_mat : ∀ (s : Finset (Fin m)) (f : Fin m → ℂ → Matrix (Fin m) (Fin m) ℂ),
      (∀ i ∈ s, ContinuousOn (f i) Ω) → ContinuousOn (fun z ↦ ∑ i ∈ s, f i z) Ω := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp [continuousOn_const]
    | insert a s ha ih =>
      have heq : (fun z ↦ ∑ i ∈ insert a s, f i z) = fun z ↦ f a z + ∑ i ∈ s, f i z := by
        ext z; rw [Finset.sum_insert ha]
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hinv_cont : ContinuousOn (fun z ↦ (B z)⁻¹) Ω := by
    have hsum_eq : ∀ w : ℂ, (B w)⁻¹ = ∑ i : Fin m, ∑ j : Fin m,
        ((((B w).det)⁻¹ * (B w).adjugate i j : ℂ) • Matrix.single i j (1 : ℂ)) :=
      fun w ↦ matrix_inv_eq_sum_single (B w)
    simp_rw [hsum_eq]
    exact hsum_mat Finset.univ
      (fun i w ↦ ∑ j : Fin m,
        ((((B w).det)⁻¹ * (B w).adjugate i j : ℂ) • Matrix.single i j (1 : ℂ)))
      fun i _ ↦ hsum_mat Finset.univ
        (fun j w ↦ ((((B w).det)⁻¹ * (B w).adjugate i j : ℂ) • Matrix.single i j (1 : ℂ)))
        fun j _ ↦ (hdet_inv_cont.mul (hadj_cont i j)).smul continuousOn_const
  let φ : Matrix (Fin m) (Fin m) ℂ →L[ℂ]
      (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)) :=
    (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ)).toAlgEquiv.toLinearMap.toContinuousLinearMap
  exact φ.continuous.comp_continuousOn hinv_cont

private lemma differentiableAt_prod_finset {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (z : ℂ) (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) z) :
    DifferentiableAt ℂ (fun w ↦ ∏ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | insert a s ha ih =>
    have heq : (fun w ↦ ∏ i ∈ insert a s, f i w) = fun w ↦ f a w * ∏ i ∈ s, f i w := by
      ext w; rw [Finset.prod_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Complex differentiability of `w ↦ Matrix.toEuclideanCLM (B w)⁻¹` at `z ∈ Ω` when `B` is
holomorphic and nonsingular on open `Ω`. -/
lemma differentiableAt_toEuclideanCLM_inv {m : ℕ} (B : ℂ → Matrix (Fin m) (Fin m) ℂ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hdiff : DifferentiableOn ℂ B Ω)
    (hdet : ∀ z ∈ Ω, (B z).det ≠ 0) {z : ℂ} (hz : z ∈ Ω) :
    DifferentiableAt ℂ (fun w ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (B w)⁻¹) z := by
  have hentry : ∀ i j : Fin m, DifferentiableAt ℂ (fun w ↦ B w i j) z := fun i j ↦
    (Matrix.differentiableOn_iff_entrywise.mp hdiff i j z hz).differentiableAt (hΩ.mem_nhds hz)
  have hdet_diff : DifferentiableAt ℂ (fun w ↦ (B w).det) z := by
    have hdet_eq : (fun w ↦ (B w).det) = fun w ↦
        ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin m, B w (σ i) i := by
      ext w
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul]
    rw [hdet_eq]
    exact DifferentiableAt.fun_sum fun σ _ ↦
      (differentiableAt_const _).mul
        (differentiableAt_prod_finset Finset.univ (fun i w ↦ B w (σ i) i) z fun i _ ↦
          hentry (σ i) i)
  have hdet_inv_diff : DifferentiableAt ℂ (fun w ↦ ((B w).det)⁻¹) z :=
    hdet_diff.inv (hdet z hz)
  have hadj_diff : ∀ i j : Fin m, DifferentiableAt ℂ (fun w ↦ (B w).adjugate i j) z := fun i j ↦ by
    let g : Equiv.Perm (Fin m) → Fin m → ℂ → ℂ := fun σ k w ↦
      if σ k = j then (if k = i then 1 else 0) else B w (σ k) k
    have hadj_eq : (fun w ↦ (B w).adjugate i j) = fun w ↦
        ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℂ) * ∏ k : Fin m, g σ k w := by
      ext w
      rw [Matrix.adjugate_apply, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul]
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp [g, Matrix.updateRow_apply, Pi.single_apply]
    rw [hadj_eq]
    refine DifferentiableAt.fun_sum fun σ _ ↦
      (differentiableAt_const _).mul
        (differentiableAt_prod_finset Finset.univ (g σ) z fun k _ ↦ ?_)
    by_cases hk : σ k = j
    · simp [g, hk, differentiableAt_const]
    · simp [g, hk, hentry (σ k) k]
  have hinv_diff : DifferentiableAt ℂ (fun w ↦ (B w)⁻¹) z := by
    have hsum_eq : ∀ w : ℂ, (B w)⁻¹ = ∑ i : Fin m, ∑ j : Fin m,
        ((((B w).det)⁻¹ * (B w).adjugate i j : ℂ) • Matrix.single i j (1 : ℂ)) :=
      fun w ↦ matrix_inv_eq_sum_single (B w)
    simp_rw [hsum_eq]
    exact DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
      (hdet_inv_diff.mul (hadj_diff i j)).smul_const _
  let φ : Matrix (Fin m) (Fin m) ℂ →L[ℂ]
      (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)) :=
    (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ)).toAlgEquiv.toLinearMap.toContinuousLinearMap
  exact φ.differentiable.differentiableAt.comp z hinv_diff

private lemma isSpectralCycle_toPMap_circleCycle {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hres : Metric.sphere c R ⊆ _root_.resolventSet ℂ T) :
    (T.toLinearMap.toPMap ⊤).IsSpectralCycle
      (_root_.spectrum ℂ T ∩ Metric.ball c R) (TauCeti.Contour.circleCycle c R) := by
  have hcl : Metric.closedBall c R ∩ _root_.spectrum ℂ T =
      _root_.spectrum ℂ T ∩ Metric.ball c R := by
    ext z; refine ⟨fun ⟨hcb, hsp⟩ ↦ ⟨hsp, Metric.mem_ball.mpr
      (lt_of_le_of_ne (Metric.mem_closedBall.mp hcb) fun heq ↦
        (_root_.spectrum.mem_iff.mp hsp) (hres (Metric.mem_sphere.mpr heq)))⟩,
      fun ⟨hsp, hb⟩ ↦ ⟨Metric.ball_subset_closedBall hb, hsp⟩⟩
  have hspec_closed : IsClosed (_root_.spectrum ℂ T) := _root_.spectrum.isClosed ℂ T
  have hsdiff : _root_.spectrum ℂ T \ (_root_.spectrum ℂ T ∩ Metric.ball c R) =
      _root_.spectrum ℂ T ∩ (Metric.ball c R)ᶜ := by ext z; simp [and_comm]
  refine ⟨?_, ?_, hcl ▸ (isCompact_closedBall c R).inter_right hspec_closed, ?_,
    fun w hw ↦ TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
      (Metric.mem_ball.mp hw.2), ?_⟩
  · rw [TauCeti.Contour.Cycle.isIn_iff, TauCeti.Contour.Cycle.trace_circleCycle, abs_of_pos hR]
    exact fun z hz ↦
      (ContinuousLinearMap.mem_continuousResolventSet_toPMap_top_iff _ _).mpr (hres hz)
  · rw [ContinuousLinearMap.spectrum_toPMap_top]; exact Set.inter_subset_left
  · rw [ContinuousLinearMap.spectrum_toPMap_top, hsdiff]
    exact hspec_closed.inter Metric.isOpen_ball.isClosed_compl
  · intro w hw
    rw [ContinuousLinearMap.spectrum_toPMap_top] at hw
    have hnot : w ∉ Metric.closedBall c R := fun hcb ↦ hw.2 (hcl ▸ ⟨hcb, hw.1⟩)
    exact TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hR.le
      (not_le.mp (by simpa [Metric.mem_closedBall] using hnot))

/-- Complementary spectral subspace `range (1 - P_R)` of the circle Riesz projection `P_R`
coincides with `ker P_R`, is `A`-invariant, has dimension equal to the number of characteristic
roots outside the open disk `‖z‖ < R`, and equals the span of the corresponding generalized
eigenspaces. -/
lemma spectral_complement_of_circleRieszProjection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {R : ℝ} (hR : 0 < R)
    (hres : Metric.sphere (0 : ℂ) R ⊆
      _root_.resolventSet ℂ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A)) :
    let T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A
    let P := ContinuousLinearMap.circleRieszProjection T 0 R
    let U := LinearMap.range (1 - P).toLinearMap
    U = LinearMap.ker P.toLinearMap ∧
      (∀ x ∈ U, T x ∈ U) ∧
      Module.finrank ℂ U =
        Fintype.card ι - (A.charpoly.roots.filter (fun z : ℂ ↦ ‖z‖ < R)).card ∧
      U = ⨆ z : ℂ, ⨆ (_ : R ≤ ‖z‖), Module.End.maxGenEigenspace T.toLinearMap z := by
  classical
  intro T P U
  have hP_idem : P * P = P := ContinuousLinearMap.circleRieszProjection_mul_self hR hres
  have hPT : P * T = T * P := ContinuousLinearMap.circleRieszProjection_mul_comm hR hres
  have hPT_apply : ∀ x, P (T x) = T (P x) := fun x ↦ by
    simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hPT x
  have hC := isSpectralCycle_toPMap_circleCycle hR hres
  have hP_eq : P = (T.toLinearMap.toPMap ⊤).rieszProjection (TauCeti.Contour.circleCycle 0 R) :=
    ContinuousLinearMap.circleRieszProjection_eq_rieszProjection hR.le hres
  have hcompl : IsCompl (LinearMap.range P.toLinearMap) (LinearMap.ker P.toLinearMap) := by
    simpa only [hP_eq] using LinearPMap.isCompl_range_ker_rieszProjection hC
  have hU_ker : U = LinearMap.ker P.toLinearMap := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      change P ((1 - P) y) = 0
      change P (y - P y) = 0
      rw [map_sub, show P (P y) = P y from by
          simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply] using
            DFunLike.congr_fun hP_idem y,
        sub_self]
    · intro hx
      refine ⟨x, ?_⟩
      change x - P x = x
      rw [show P x = 0 from hx, sub_zero]
  have hU_inv : ∀ x ∈ U, T x ∈ U := fun x hx ↦ by
    rw [hU_ker] at hx ⊢
    change P (T x) = 0
    rw [hPT_apply x, show P x = 0 from hx, map_zero]
  have hfin : Module.finrank ℂ U =
      Fintype.card ι - (A.charpoly.roots.filter (fun z : ℂ ↦ ‖z‖ < R)).card := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hcompl
    have hcard_eq : (A.charpoly.roots.filter (· ∈ Metric.ball (0 : ℂ) R)).card =
        (A.charpoly.roots.filter (fun z : ℂ ↦ ‖z‖ < R)).card := by
      congr 1
      ext z
      simp [Metric.mem_ball, dist_zero_right]
    rw [finrank_euclideanSpace, Matrix.finrank_range_circleRieszProjection_eq_card_roots A hR
      hres, hcard_eq, ← hU_ker] at hadd
    omega
  let M := LinearMap.range P.toLinearMap
  let N := LinearMap.ker P.toLinearMap
  have hM_inv : ∀ x ∈ M, T.toLinearMap x ∈ M := by
    rintro _ ⟨y, rfl⟩; exact ⟨T y, hPT_apply y⟩
  have hN_inv : ∀ x ∈ N, T.toLinearMap x ∈ N := fun x hx ↦ by
    change x ∈ LinearMap.ker P.toLinearMap at hx
    change T x ∈ LinearMap.ker P.toLinearMap
    rw [← hU_ker] at hx ⊢
    exact hU_inv x hx
  let TM : Module.End ℂ M := T.toLinearMap.restrict hM_inv
  let TN : Module.End ℂ N := T.toLinearMap.restrict hN_inv
  have hM_ball : ∀ z : ℂ, ∀ v ∈ Module.End.maxGenEigenspace T.toLinearMap z,
      z ∉ Metric.ball (0 : ℂ) R → P v = 0 := fun z v hv hz_out ↦ by
    by_contra hPv
    have hPv_gen : (⟨P v, ⟨v, rfl⟩⟩ : M) ∈ Module.End.maxGenEigenspace TM z := by
      rw [Module.End.mem_maxGenEigenspace] at hv ⊢
      obtain ⟨k, hk⟩ := hv
      refine ⟨k, Subtype.ext ?_⟩
      let S_op : Module.End ℂ (EuclideanSpace ℂ ι) := T.toLinearMap - z • 1
      let SM_op : Module.End ℂ M := TM - z • 1
      change ((SM_op ^ k) ⟨P v, ⟨v, rfl⟩⟩).val = 0
      have hcomm : ∀ l : ℕ, ((SM_op ^ l) ⟨P v, ⟨v, rfl⟩⟩).val =
          P ((S_op ^ l) v) := fun l ↦ by
        induction l with
        | zero => rfl
        | succ l ih =>
          rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
          set u := (S_op ^ l) v
          change T ((SM_op ^ l) ⟨P v, ⟨v, rfl⟩⟩).val -
            z • ((SM_op ^ l) ⟨P v, ⟨v, rfl⟩⟩).val = P (T u - z • u)
          rw [ih, map_sub, map_smul, hPT_apply u]
      rw [hcomm k, show (S_op ^ k) v = 0 from hk, map_zero]
    obtain ⟨k, hk_gen⟩ := (Module.End.mem_maxGenEigenspace TM z _).mp hPv_gen
    have hk_mem : (⟨P v, ⟨v, rfl⟩⟩ : M) ∈ TM.genEigenspace z k :=
      Module.End.mem_genEigenspace.mpr ⟨k, le_rfl, hk_gen⟩
    have hTM_eig : TM.HasEigenvalue z :=
      Module.End.hasEigenvalue_of_hasGenEigenvalue (k := k) (by
        intro hbot
        have hmem_bot : (⟨P v, ⟨v, rfl⟩⟩ : M) ∈ (⊥ : Submodule ℂ M) := hbot ▸ hk_mem
        exact hPv (congrArg Subtype.val ((Submodule.mem_bot (R := ℂ)).mp hmem_bot)))
    obtain ⟨w, hw_eig⟩ := hTM_eig.exists_hasEigenvector
    have hTw : T w.val = z • w.val := by simpa [TM] using congrArg Subtype.val hw_eig.apply_eq_smul
    let w' : LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection
        (TauCeti.Contour.circleCycle 0 R)).toLinearMap := ⟨w.val, hP_eq ▸ w.property⟩
    have hspecM : z ∈ _root_.spectrum ℂ (LinearPMap.spectralPartOnRange hC) := by
      rw [_root_.spectrum.mem_iff]; intro hu
      have h0 : (algebraMap ℂ _ z - LinearPMap.spectralPartOnRange hC) w' = 0 := Subtype.ext <| by
        change z • w.val - (LinearPMap.spectralPartOnRange hC w' : EuclideanSpace ℂ ι) = 0
        rw [LinearPMap.coe_spectralPartOnRange_apply]
        change z • w.val - T w.val = 0; rw [hTw, sub_self]
      let ui : LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection
            (TauCeti.Contour.circleCycle 0 R)).toLinearMap →L[ℂ]
          LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection
            (TauCeti.Contour.circleCycle 0 R)).toLinearMap :=
        ((hu.unit⁻¹ : (_ →L[ℂ] _)ˣ) : _ →L[ℂ] _)
      have h1 := congrArg ui h0; rw [map_zero, ← mul_apply_eq_comp] at h1
      have h2 : ui * (algebraMap ℂ _ z - LinearPMap.spectralPartOnRange hC) = 1 := by
        simpa only [ui, IsUnit.unit_spec] using hu.unit.inv_mul
      rw [h2, one_apply_eq_self] at h1; exact hw_eig.2 (Subtype.ext (congrArg (·.val) h1))
    exact hz_out (LinearPMap.spectrum_spectralPartOnRange hC ▸ hspecM).2
  have hN_ball : ∀ z : ℂ, z ∈ Metric.ball (0 : ℂ) R →
      ∀ v ∈ Module.End.maxGenEigenspace T.toLinearMap z, v ∈ N → v = 0 := fun z hz v hv hvN ↦ by
    by_contra hv0
    have hv_gen : (⟨v, hvN⟩ : N) ∈ Module.End.maxGenEigenspace TN z := by
      rw [Module.End.mem_maxGenEigenspace] at hv ⊢
      obtain ⟨k, hk⟩ := hv
      refine ⟨k, Subtype.ext ?_⟩
      let S_op : Module.End ℂ (EuclideanSpace ℂ ι) := T.toLinearMap - z • 1
      let SN_op : Module.End ℂ N := TN - z • 1
      change ((SN_op ^ k) ⟨v, hvN⟩).val = 0
      have hcomm : ∀ l : ℕ, ((SN_op ^ l) ⟨v, hvN⟩).val =
          (S_op ^ l) v := fun l ↦ by
        induction l with
        | zero => rfl
        | succ l ih =>
          rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
          change T ((SN_op ^ l) ⟨v, hvN⟩).val - z • ((SN_op ^ l) ⟨v, hvN⟩).val =
            T ((S_op ^ l) v) - z • (S_op ^ l) v
          rw [ih]
      rw [hcomm k, show (S_op ^ k) v = 0 from hk]
    obtain ⟨k, hk_gen⟩ := (Module.End.mem_maxGenEigenspace TN z _).mp hv_gen
    have hk_mem : (⟨v, hvN⟩ : N) ∈ TN.genEigenspace z k :=
      Module.End.mem_genEigenspace.mpr ⟨k, le_rfl, hk_gen⟩
    have hTN_eig : TN.HasEigenvalue z :=
      Module.End.hasEigenvalue_of_hasGenEigenvalue (k := k) (by
        intro hbot
        have hmem_bot : (⟨v, hvN⟩ : N) ∈ (⊥ : Submodule ℂ N) := hbot ▸ hk_mem
        exact hv0 (congrArg Subtype.val ((Submodule.mem_bot (R := ℂ)).mp hmem_bot)))
    obtain ⟨w, hw_eig⟩ := hTN_eig.exists_hasEigenvector
    let y : (LinearPMap.spectralPartOnKer hC.isIn_resolventSet).domain :=
      ⟨⟨w.val, hP_eq ▸ w.property⟩,
        (LinearPMap.mem_spectralPartOnKer_domain hC.isIn_resolventSet).2 trivial⟩
    have hAy : LinearPMap.spectralPartOnKer hC.isIn_resolventSet y = z • (y : _) := by
      apply Subtype.ext; rw [LinearPMap.coe_spectralPartOnKer_apply]
      exact (by simpa [TN] using congrArg Subtype.val hw_eig.apply_eq_smul : T w.val = z • w.val)
    have hz_spec : z ∈ _root_.spectrum ℂ T := by
      rw [_root_.spectrum.mem_iff]; intro hu
      have h0 : (algebraMap ℂ _ z - T) w.val = 0 := by
        change z • w.val - T w.val = 0
        rw [show T w.val = z • w.val by simpa [TN] using congrArg Subtype.val hw_eig.apply_eq_smul,
          sub_self]
      let ui : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
        ((hu.unit⁻¹ : (_ →L[ℂ] _)ˣ) : _ →L[ℂ] _)
      have h1 := congrArg ui h0; rw [map_zero, ← mul_apply_eq_comp] at h1
      have h2 : ui * (algebraMap ℂ _ z - T) = 1 := by
        simpa only [ui, IsUnit.unit_spec] using hu.unit.inv_mul
      rw [h2, one_apply_eq_self] at h1; exact hw_eig.2 (Subtype.ext h1)
    have hz_res :
        z ∈ (LinearPMap.spectralPartOnKer hC.isIn_resolventSet).continuousResolventSet := by
      by_contra hnot
      have hsp := (LinearPMap.mem_spectrum_iff _ _).mpr hnot
      rw [LinearPMap.spectrum_spectralPartOnKer hC] at hsp; exact hsp.2 ⟨hz_spec, hz⟩
    exact hw_eig.2 (Subtype.ext (congrArg (fun u ↦ (u.val : EuclideanSpace ℂ ι))
      (LinearPMap.eq_zero_of_apply_eq_smul hz_res y hAy)))
  have hU_eq : U = ⨆ z : ℂ, ⨆ (_ : R ≤ ‖z‖), Module.End.maxGenEigenspace T.toLinearMap z := by
    apply le_antisymm
    · intro x hx
      rw [hU_ker] at hx
      have htop_eq : (⨆ z : ℂ, Module.End.maxGenEigenspace T.toLinearMap z) = ⊤ :=
        Module.End.iSup_maxGenEigenspace_eq_top T.toLinearMap
      have htop : x ∈ ⨆ z : ℂ, Module.End.maxGenEigenspace T.toLinearMap z :=
        htop_eq.symm ▸ Submodule.mem_top
      rw [Submodule.mem_iSup_iff_exists_finsupp] at htop
      obtain ⟨f, hf_mem, rfl⟩ := htop
      let S_ge := f.support.filter (fun z ↦ R ≤ ‖z‖)
      let S_lt := f.support.filter (fun z ↦ ‖z‖ < R)
      have hsplit_f : f.sum (fun _ v ↦ v) = (∑ z ∈ S_ge, f z) + ∑ z ∈ S_lt, f z := by
        rw [Finsupp.sum_of_support_subset f Finset.Subset.rfl _ (fun _ _ ↦ rfl)]
        simpa [S_ge, S_lt, not_le] using (Finset.sum_filter_add_sum_filter_not f.support
          (fun z ↦ R ≤ ‖z‖) f).symm
      have hlt_zero : (∑ z ∈ S_lt, f z) = 0 := by
        have hP_lt : ∀ z ∈ S_lt, P (f z) = f z := fun z hz ↦ by
          have hz_ball : z ∈ Metric.ball (0 : ℂ) R := by
            simpa [Metric.mem_ball, dist_zero_right] using (Finset.mem_filter.mp hz).2
          have h1P_mem : (1 - P) (f z) ∈ Module.End.maxGenEigenspace T.toLinearMap z := by
            rw [Module.End.mem_maxGenEigenspace]
            obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp (hf_mem z)
            refine ⟨k, ?_⟩
            let S_op : Module.End ℂ (EuclideanSpace ℂ ι) := T.toLinearMap - z • 1
            change (S_op ^ k) ((1 - P) (f z)) = 0
            have hcomm : ∀ l : ℕ, (S_op ^ l) ((1 - P) (f z)) =
                (1 - P) ((S_op ^ l) (f z)) := fun l ↦ by
              induction l with
              | zero => rfl
              | succ l ih =>
                rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
                set u := (S_op ^ l) (f z)
                change T (u - P u) - z • (u - P u) = (T u - z • u) - P (T u - z • u)
                rw [map_sub, map_sub, smul_sub, map_smul, hPT_apply u]
                abel
            rw [hcomm k, show (S_op ^ k) (f z) = 0 from hk, map_zero]
          have h1P_ker : (1 - P) (f z) ∈ N := by
            change P ((1 - P) (f z)) = 0
            change P (f z - P (f z)) = 0
            rw [map_sub, show P (P (f z)) = P (f z) from by
                simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply] using
                  DFunLike.congr_fun hP_idem (f z),
              sub_self]
          have hsub0 := hN_ball z hz_ball ((1 - P) (f z)) h1P_mem h1P_ker
          change f z - P (f z) = 0 at hsub0
          exact (sub_eq_zero.mp hsub0).symm
        have hP_ge : ∀ z ∈ S_ge, P (f z) = 0 := fun z hz ↦
          hM_ball z (f z) (hf_mem z) (by
            simpa [Metric.mem_ball, dist_zero_right, not_lt] using (Finset.mem_filter.mp hz).2)
        have hPx0 : P (f.sum fun _ v ↦ v) = 0 := hx
        rw [hsplit_f, map_add, map_sum, map_sum, Finset.sum_congr rfl hP_ge,
          Finset.sum_congr rfl hP_lt, Finset.sum_const_zero, zero_add] at hPx0
        exact hPx0
      rw [hsplit_f, hlt_zero, add_zero]
      refine Submodule.sum_mem _ fun z hz ↦ ?_
      have hge : R ≤ ‖z‖ := (Finset.mem_filter.mp hz).2
      exact Submodule.mem_iSup_of_mem z (Submodule.mem_iSup_of_mem hge (hf_mem z))
    · refine iSup₂_le fun z hz v hv ↦ ?_
      rw [hU_ker]
      exact hM_ball z v hv (by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hz)
  exact ⟨hU_ker, hU_inv, hfin, hU_eq⟩

/-- Choose an enumeration `Fin m → ℂ` of the characteristic polynomial roots of an `m × m` complex
matrix. -/
lemma exists_roots_ofFn {m : ℕ} (Gamma : Matrix (Fin m) (Fin m) ℂ) :
    ∃ γ : Fin m → ℂ, Multiset.ofList (List.ofFn γ) = Gamma.charpoly.roots := by
  have hcard : Gamma.charpoly.roots.card = m := by
    rw [(IsAlgClosed.splits Gamma.charpoly).natDegree_eq_card_roots.symm,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  let l : List ℂ := Quotient.out Gamma.charpoly.roots
  have hl : Multiset.ofList l = Gamma.charpoly.roots := Quotient.out_eq Gamma.charpoly.roots
  have hl_len : l.length = m := by rw [← Multiset.coe_card, hl, hcard]
  refine ⟨fun k ↦ l[k.val]'(k.isLt.trans_eq hl_len.symm), ?_⟩
  rw [← hl]
  congr 1
  apply List.ext_getElem (by simp [hl_len]) fun i hi₁ hi₂ ↦ by simp

/-- Real power divergence `α ^ (-p) → +∞` as `α → 0⁺` for `p > 0`. -/
lemma tendsto_rpow_neg_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Filter.Tendsto (fun α : ℝ ↦ α ^ (-p)) (𝓝[>] 0) Filter.atTop :=
  _root_.tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hp)

end InternalSubspaceHelpers

end SingularBlockFamily

end Matrix
