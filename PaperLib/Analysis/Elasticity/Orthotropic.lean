module

public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import PaperLib.Analysis.Matrix.ContinuumStrain
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orthotropic Linear Elasticity, Voigt Isomorphism, and Sylvester Positive Definiteness

Three-dimensional Voigt representation of symmetric second-order and fourth-order elasticity
tensors, dimension-generic Hooke stored-energy calculus and Saint-Venant compatibility,
cylindrical-to-Cartesian frame rotations with quantitative thin-wedge bounds, orthotropic symmetry
reduction via $180^\circ$ principal-axis rotations, twelve-parameter engineering compliance and
stiffness inversion, and the $3 \times 3$ Sylvester positive-definiteness criterion for
orthotropic block-diagonal Voigt matrices.

## Main declarations

- `Elasticity.SymmMatrix3`, `Elasticity.mem_symmMatrix3_iff`, `Elasticity.voigtIdx`,
  `Elasticity.voigtMult`, `Elasticity.voigtVec`, `Elasticity.voigtToMatrix`,
  `Elasticity.isSymm_voigtToMatrix`, `Elasticity.voigtVec_voigtToMatrix`,
  `Elasticity.voigtToMatrix_voigtVec`, `Elasticity.voigtLinearEquiv`,
  `Elasticity.frobenius_inner_eq_voigt_sum`.
- `Elasticity.IsHookeTensor`, `Elasticity.hookeStoredEnergy`,
  `Elasticity.frobenius_inner_applyMatrix_comm`, `Elasticity.applyMatrix_isSymm`,
  `Elasticity.hookeStoredEnergy_smul`, `Elasticity.hasDerivAt_hookeStoredEnergy`,
  `Elasticity.voigtMatrixOfTensor`, `Elasticity.voigtMatrixOfTensor_isSymm`,
  `Elasticity.voigtVec_applyMatrix`, `Elasticity.hookeStoredEnergy_eq_voigt_quad`.
- `Elasticity.saintVenantCompatibility`,
  `Elasticity.saintVenantCompatibility_eq_zero_of_symm_hessian`,
  `Elasticity.metricCauchyStrain`,
  `Elasticity.metricCauchyStrain_rightCauchyGreen_eq_greenStVenant`.
- `Elasticity.cylToCartMatrix`, `Elasticity.cylToCartMatrix_zero`,
  `Elasticity.cylToCartMatrix_mul_transpose`, `Elasticity.cylToCartMatrix_transpose_mul`,
  `Elasticity.det_cylToCartMatrix`, `Elasticity.abs_cos_sub_one_le`,
  `Elasticity.frobenius_norm_sq_cylToCartMatrix_sub_one`,
  `Elasticity.frobenius_norm_cylToCartMatrix_sub_one_le`,
  `Elasticity.rotateFourthOrderTensor`, `Elasticity.isHookeTensor_rotateFourthOrderTensor`,
  `Elasticity.rotateFourthOrderTensor_one`.
- `Elasticity.rot180Axis`, `Elasticity.det_rot180Axis`, `Elasticity.rot180Axis_mul_self`,
  `Elasticity.orthotropicBlockMatrix`, `Elasticity.IsOrthotropicVoigtMatrix`,
  `Elasticity.isOrthotropicVoigtMatrix_iff_exists_block`,
  `Elasticity.isOrthotropicVoigtMatrix_voigtMatrixOfTensor_of_rot180`.
- `Elasticity.OrthotropicModuli`, `Elasticity.OrthotropicModuli.SatisfiesCompatibility`,
  `Elasticity.OrthotropicModuli.normalComplianceBlock`,
  `Elasticity.OrthotropicModuli.complianceMatrix`,
  `Elasticity.OrthotropicModuli.normalComplianceBlock_isSymm_iff`,
  `Elasticity.OrthotropicModuli.complianceMatrix_mulVec_uniaxialR`,
  `Elasticity.OrthotropicModuli.complianceMatrix_mulVec_pureShearRTheta`,
  `Elasticity.OrthotropicModuli.normalComplianceDet`,
  `Elasticity.OrthotropicModuli.normalComplianceDet_eq`,
  `Elasticity.OrthotropicModuli.normalStiffnessBlock`,
  `Elasticity.OrthotropicModuli.stiffnessMatrix`,
  `Elasticity.OrthotropicModuli.complianceMatrix_mul_stiffnessMatrix`,
  `Elasticity.OrthotropicModuli.stiffnessMatrix_mul_complianceMatrix`.
- `Elasticity.IsSylvesterPosDef3`, `Elasticity.IsSylvesterPosDef3.posDef`,
  `Elasticity.posDef_iff_isSylvesterPosDef3`, `Elasticity.posDef_orthotropicBlockMatrix_iff`,
  and nontrivial non-vacuity and sharpness witnesses.
-/

public section

namespace Elasticity

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

private lemma sum_comm_2_2_orth {ι : Type*} [Fintype ι] (f : ι → ι → ι → ι → ℝ) :
    ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, f a b c d =
      ∑ c : ι, ∑ d : ι, ∑ a : ι, ∑ b : ι, f a b c d := by
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private lemma sum_diagonal_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ)
    (i : ι) (f : ι → ℝ) : ∑ a : ι, Matrix.diagonal d i a * f a = d i * f i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro a _ hai; simp [Matrix.diagonal_apply_ne _ (Ne.symm hai)]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-! ### Symmetric `3 × 3` Matrices and Voigt Isomorphism -/

section VoigtIsomorphism

/-- The submodule of symmetric `3 × 3` real matrices. -/
def SymmMatrix3 : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ) where
  carrier := {A | A.IsSymm}
  zero_mem' := isSymm_zero
  add_mem' hA hB := hA.add hB
  smul_mem' c _ hA := hA.smul c

@[simp, grind =]
theorem mem_symmMatrix3_iff {A : Matrix (Fin 3) (Fin 3) ℝ} : A ∈ SymmMatrix3 ↔ A.IsSymm := Iff.rfl

/-- Canonical 6-component Voigt index table `(0,0), (1,1), (2,2), (1,2), (0,2), (0,1)` matching
`(rr, θθ, zz, θz, rz, rθ)`. -/
def voigtIdx : Fin 6 → Fin 3 × Fin 3 := ![(0, 0), (1, 1), (2, 2), (1, 2), (0, 2), (0, 1)]

theorem voigtIdx_def : voigtIdx = ![(0, 0), (1, 1), (2, 2), (1, 2), (0, 2), (0, 1)] := by rfl

@[simp, grind =] theorem voigtIdx_zero : voigtIdx 0 = (0, 0) := by rfl

@[simp, grind =] theorem voigtIdx_one : voigtIdx 1 = (1, 1) := by rfl

@[simp, grind =] theorem voigtIdx_two : voigtIdx 2 = (2, 2) := by rfl

@[simp, grind =] theorem voigtIdx_three : voigtIdx 3 = (1, 2) := by rfl

@[simp, grind =] theorem voigtIdx_four : voigtIdx 4 = (0, 2) := by rfl

@[simp, grind =] theorem voigtIdx_five : voigtIdx 5 = (0, 1) := by rfl

/-- Voigt multiplicity weights `![1, 1, 1, 2, 2, 2]` accounting for off-diagonal shear pairs. -/
def voigtMult : Fin 6 → ℝ := ![1, 1, 1, 2, 2, 2]

theorem voigtMult_def : voigtMult = ![1, 1, 1, 2, 2, 2] := by rfl

@[simp, grind =] theorem voigtMult_zero : voigtMult 0 = 1 := by rfl

@[simp, grind =] theorem voigtMult_one : voigtMult 1 = 1 := by rfl

@[simp, grind =] theorem voigtMult_two : voigtMult 2 = 1 := by rfl

@[simp, grind =] theorem voigtMult_three : voigtMult 3 = 2 := by rfl

@[simp, grind =] theorem voigtMult_four : voigtMult 4 = 2 := by rfl

@[simp, grind =] theorem voigtMult_five : voigtMult 5 = 2 := by rfl

/-- Extracts the 6-component Voigt vector `(A₀₀, A₁₁, A₂₂, A₁₂, A₀₂, A₀₁)` of a `3 × 3` matrix. -/
def voigtVec (A : Matrix (Fin 3) (Fin 3) ℝ) : Fin 6 → ℝ :=
  ![A 0 0, A 1 1, A 2 2, A 1 2, A 0 2, A 0 1]

theorem voigtVec_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    voigtVec A = ![A 0 0, A 1 1, A 2 2, A 1 2, A 0 2, A 0 1] := by rfl

@[simp, grind =] theorem voigtVec_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 6) :
    voigtVec A k = A (voigtIdx k).1 (voigtIdx k).2 := by fin_cases k <;> rfl

@[simp, grind =] theorem voigtVec_zero : voigtVec (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  ext k; simp

theorem voigtVec_add (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    voigtVec (A + B) = voigtVec A + voigtVec B := by ext k; simp

theorem voigtVec_smul (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    voigtVec (c • A) = c • voigtVec A := by ext k; simp

/-- Reconstructs a symmetric `3 × 3` matrix from its 6-component Voigt vector. -/
def voigtToMatrix (v : Fin 6 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => v 0 | 0, 1 => v 5 | 0, 2 => v 4
    | 1, 0 => v 5 | 1, 1 => v 1 | 1, 2 => v 3
    | 2, 0 => v 4 | 2, 1 => v 3 | 2, 2 => v 2

theorem voigtToMatrix_def (v : Fin 6 → ℝ) :
    voigtToMatrix v = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => v 0 | 0, 1 => v 5 | 0, 2 => v 4
      | 1, 0 => v 5 | 1, 1 => v 1 | 1, 2 => v 3
      | 2, 0 => v 4 | 2, 1 => v 3 | 2, 2 => v 2 := by rfl

/-- Every matrix reconstructed by `voigtToMatrix` is symmetric. -/
theorem isSymm_voigtToMatrix (v : Fin 6 → ℝ) : (voigtToMatrix v).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp, grind =] theorem voigtVec_voigtToMatrix (v : Fin 6 → ℝ) :
    voigtVec (voigtToMatrix v) = v := by ext k; fin_cases k <;> rfl

@[simp, grind =] theorem voigtToMatrix_voigtVec {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    voigtToMatrix (voigtVec A) = A := by
  ext i j; fin_cases i <;> fin_cases j <;> first | rfl | exact (hA.apply _ _).symm

/-- Linear isomorphism between symmetric `3 × 3` real matrices and `Fin 6 → ℝ`. -/
def voigtLinearEquiv : SymmMatrix3 ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun A := voigtVec A.val
  map_add' A B := voigtVec_add A.val B.val
  map_smul' c A := voigtVec_smul c A.val
  invFun v := ⟨voigtToMatrix v, isSymm_voigtToMatrix v⟩
  left_inv A := Subtype.ext (voigtToMatrix_voigtVec A.property)
  right_inv v := voigtVec_voigtToMatrix v

@[simp, grind =] theorem voigtLinearEquiv_apply (A : SymmMatrix3) :
    voigtLinearEquiv A = voigtVec A.val := by rfl

@[simp, grind =] theorem voigtLinearEquiv_symm_apply (v : Fin 6 → ℝ) :
    (voigtLinearEquiv.symm v : Matrix (Fin 3) (Fin 3) ℝ) = voigtToMatrix v := by rfl

/-- Frobenius inner product of symmetric `3 × 3` matrices in Voigt coordinates. -/
theorem frobenius_inner_eq_voigt_sum {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm)
    (hB : B.IsSymm) :
    ⟪A, B⟫_ℝ = ∑ k : Fin 6, voigtMult k * voigtVec A k * voigtVec B k := by
  rw [frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_three, Fin.sum_univ_six, voigtMult_zero, voigtMult_one, voigtMult_two,
    voigtMult_three, voigtMult_four, voigtMult_five, voigtVec_apply, voigtIdx_zero, voigtIdx_one,
    voigtIdx_two, voigtIdx_three, voigtIdx_four, voigtIdx_five]
  rw [hA.apply 0 1, hA.apply 0 2, hA.apply 1 2, hB.apply 0 1, hB.apply 0 2, hB.apply 1 2]; ring

end VoigtIsomorphism

/-! ### Hooke Elasticity Tensors, Stored Energy, and 3D Voigt Matrix -/

section HookeElasticity

/-- Predicate that a fourth-order tensor has both minor and major symmetries (a Hooke tensor). -/
def IsHookeTensor {ι : Type*} (W : FourthOrderTensor ι) : Prop := HasMinorSymm W ∧ HasMajorSymm W

theorem isHookeTensor_def {ι : Type*} (W : FourthOrderTensor ι) :
    IsHookeTensor W = (HasMinorSymm W ∧ HasMajorSymm W) := by rfl

@[simp, grind =] theorem isHookeTensor_iff {ι : Type*} {W : FourthOrderTensor ι} :
    IsHookeTensor W ↔ HasMinorSymm W ∧ HasMajorSymm W := Iff.rfl

/-- Quadratic elastic stored-energy density `(1 / 2) * ⟪W : e, e⟫_ℝ` of a fourth-order tensor. -/
noncomputable def hookeStoredEnergy {ι : Type*} [Fintype ι] (W : FourthOrderTensor ι)
    (e : Matrix ι ι ℝ) : ℝ := (1 / 2 : ℝ) * ⟪applyMatrix W e, e⟫_ℝ

theorem hookeStoredEnergy_def {ι : Type*} [Fintype ι] (W : FourthOrderTensor ι)
    (e : Matrix ι ι ℝ) : hookeStoredEnergy W e = (1 / 2 : ℝ) * ⟪applyMatrix W e, e⟫_ℝ := by rfl

/-- Major symmetry makes `⟪applyMatrix W ·, ·⟫_ℝ` symmetric in its two matrix arguments. -/
theorem frobenius_inner_applyMatrix_comm {ι : Type*} [Fintype ι] {W : FourthOrderTensor ι}
    (hW : HasMajorSymm W) (A B : Matrix ι ι ℝ) :
    ⟪applyMatrix W A, B⟫_ℝ = ⟪applyMatrix W B, A⟫_ℝ := by
  rw [← frobenius_inner_applyMatrix_of_hasMajorSymm hW, real_inner_comm]

/-- A minor-symmetric fourth-order tensor maps every matrix to a symmetric matrix. -/
theorem applyMatrix_isSymm {ι : Type*} [Fintype ι] {W : FourthOrderTensor ι}
    (hW : HasMinorSymm W) (e : Matrix ι ι ℝ) : (applyMatrix W e).IsSymm :=
  isSymm_applyMatrix_of_hasMinorSymm hW e

/-- Quadratic 2-homogeneity of the Hooke stored energy. -/
theorem hookeStoredEnergy_smul {ι : Type*} [Fintype ι] (W : FourthOrderTensor ι) (c : ℝ)
    (e : Matrix ι ι ℝ) : hookeStoredEnergy W (c • e) = c ^ 2 * hookeStoredEnergy W e := by
  rw [hookeStoredEnergy_def, hookeStoredEnergy_def, applyMatrix_smul_right,
    frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm, frobenius_inner_smul_left,
    RCLike.conj_to_real, real_inner_comm]; ring

/-- Exact directional derivative of `hookeStoredEnergy W` along `v` at `e`:
`d/ds|_{s=0} hookeStoredEnergy W (e + s • v) = ⟪W : e, v⟫_ℝ`. -/
theorem hasDerivAt_hookeStoredEnergy {ι : Type*} [Fintype ι] {W : FourthOrderTensor ι}
    (hW : HasMajorSymm W) (e v : Matrix ι ι ℝ) :
    HasDerivAt (fun s : ℝ ↦ hookeStoredEnergy W (e + s • v)) ⟪applyMatrix W e, v⟫_ℝ 0 := by
  have heq : (fun s : ℝ ↦ hookeStoredEnergy W (e + s • v)) =
      fun s : ℝ ↦ hookeStoredEnergy W e + s * ⟪applyMatrix W e, v⟫_ℝ +
        s ^ 2 * hookeStoredEnergy W v := funext fun s ↦ by
    have hsr : ∀ (A B : Matrix ι ι ℝ), ⟪A, s • B⟫_ℝ = s * ⟪A, B⟫_ℝ := fun A B ↦ by
      rw [real_inner_comm, frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm]
    rw [hookeStoredEnergy_def, hookeStoredEnergy_def, hookeStoredEnergy_def, applyMatrix_add_right,
      applyMatrix_smul_right, inner_add_left, inner_add_right, inner_add_right,
      hsr, hsr, frobenius_inner_smul_left, RCLike.conj_to_real,
      frobenius_inner_smul_left, RCLike.conj_to_real,
      frobenius_inner_applyMatrix_comm hW v e]; ring
  rw [heq]
  have hd := ((hasDerivAt_const (0 : ℝ) (hookeStoredEnergy W e)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const ⟪applyMatrix W e, v⟫_ℝ)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (hookeStoredEnergy W v))
  have hval : 0 + 1 * ⟪applyMatrix W e, v⟫_ℝ +
      (((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1) * hookeStoredEnergy W v) = ⟪applyMatrix W e, v⟫_ℝ := by
    norm_num
  rwa [hval] at hd

/-- The `6 × 6` Voigt stiffness/compliance matrix of a 3D fourth-order tensor. -/
def voigtMatrixOfTensor (W : FourthOrderTensor (Fin 3)) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun a b ↦ W (voigtIdx a).1 (voigtIdx a).2 (voigtIdx b).1 (voigtIdx b).2

theorem voigtMatrixOfTensor_def (W : FourthOrderTensor (Fin 3)) :
    voigtMatrixOfTensor W =
      Matrix.of fun a b ↦ W (voigtIdx a).1 (voigtIdx a).2 (voigtIdx b).1 (voigtIdx b).2 := by rfl

@[simp, grind =] theorem voigtMatrixOfTensor_apply (W : FourthOrderTensor (Fin 3))
    (a b : Fin 6) :
    voigtMatrixOfTensor W a b =
      W (voigtIdx a).1 (voigtIdx a).2 (voigtIdx b).1 (voigtIdx b).2 := by rfl

/-- Major symmetry of a 3D fourth-order tensor implies symmetry of its `6 × 6` Voigt matrix. -/
theorem voigtMatrixOfTensor_isSymm {W : FourthOrderTensor (Fin 3)} (hW : HasMajorSymm W) :
    (voigtMatrixOfTensor W).IsSymm := by
  ext a b; simp only [transpose_apply, voigtMatrixOfTensor_apply]
  exact hasMajorSymm_iff.mp hW _ _ _ _

/-- Action of a minor-symmetric 3D fourth-order tensor on a symmetric matrix in Voigt form. -/
theorem voigtVec_applyMatrix {W : FourthOrderTensor (Fin 3)} (hW : HasMinorSymm W)
    {e : Matrix (Fin 3) (Fin 3) ℝ} (he : e.IsSymm) (a : Fin 6) :
    voigtVec (applyMatrix W e) a =
      ∑ b : Fin 6, voigtMatrixOfTensor W a b * (voigtMult b * voigtVec e b) := by
  rw [voigtVec_apply, applyMatrix_apply]
  set i := (voigtIdx a).1; set j := (voigtIdx a).2
  simp only [Fin.sum_univ_three, Fin.sum_univ_six, voigtMatrixOfTensor_apply, voigtMult_zero,
    voigtMult_one, voigtMult_two, voigtMult_three, voigtMult_four, voigtMult_five, voigtVec_apply,
    voigtIdx_zero, voigtIdx_one, voigtIdx_two, voigtIdx_three, voigtIdx_four, voigtIdx_five]
  rw [(hasMinorSymm_iff.mp hW i j 0 1).2, (hasMinorSymm_iff.mp hW i j 0 2).2,
    (hasMinorSymm_iff.mp hW i j 1 2).2, he.apply 0 1, he.apply 0 2, he.apply 1 2]; ring

/-- Voigt quadratic-form expression for the Hooke stored energy on symmetric `3 × 3` strains. -/
theorem hookeStoredEnergy_eq_voigt_quad {W : FourthOrderTensor (Fin 3)} (hW : HasMinorSymm W)
    {e : Matrix (Fin 3) (Fin 3) ℝ} (he : e.IsSymm) :
    hookeStoredEnergy W e =
      (1 / 2 : ℝ) * ∑ a : Fin 6, ∑ b : Fin 6,
        (voigtMult a * voigtVec e a) * voigtMatrixOfTensor W a b *
          (voigtMult b * voigtVec e b) := by
  rw [hookeStoredEnergy_def, frobenius_inner_eq_voigt_sum (applyMatrix_isSymm hW e) he]
  congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [voigtVec_applyMatrix hW he a, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

end HookeElasticity

/-! ### Saint-Venant Compatibility and Metric Cauchy Strain -/

section SaintVenantAndMetricStrain

/-- Dimension-generic Saint-Venant compatibility tensor
`e'' i j k l + e'' k l i j - e'' i k j l - e'' j l i k` for a strain second-derivative array. -/
def saintVenantCompatibility {ι : Type*} (e'' : ι → ι → ι → ι → ℝ) (i j k l : ι) : ℝ :=
  e'' i j k l + e'' k l i j - e'' i k j l - e'' j l i k

theorem saintVenantCompatibility_def {ι : Type*} (e'' : ι → ι → ι → ι → ℝ) (i j k l : ι) :
    saintVenantCompatibility e'' i j k l =
      e'' i j k l + e'' k l i j - e'' i k j l - e'' j l i k := by rfl

/-- The linearized strain second derivative `(u''' i j k l + u''' j i k l) / 2` derived from any
displacement third-derivative array symmetric in its three derivative indices satisfies the
Saint-Venant compatibility equations identically. -/
theorem saintVenantCompatibility_eq_zero_of_symm_hessian {ι : Type*}
    (u''' : ι → ι → ι → ι → ℝ)
    (h23 : ∀ a b c d, u''' a b c d = u''' a c b d)
    (h34 : ∀ a b c d, u''' a b c d = u''' a b d c) (i j k l : ι) :
    saintVenantCompatibility (fun a b c d ↦ (u''' a b c d + u''' b a c d) / 2) i j k l = 0 := by
  simp only [saintVenantCompatibility_def]
  have h1 : u''' i j k l = u''' i k j l := h23 i j k l
  have h2 : u''' j i k l = u''' j l i k := by rw [h34 j i k l, h23 j i l k]
  have h3 : u''' k l i j = u''' k i j l := by rw [h23 k l i j, h34 k i l j]
  have h4 : u''' l k i j = u''' l j i k := by rw [h23 l k i j, h34 l i k j, h23 l i j k]
  rw [h1, h2, h3, h4]; ring

/-- Cauchy metric strain tensor `(1 / 2) • (g - g₀)` comparing deformed and reference metrics. -/
noncomputable def metricCauchyStrain {ι : Type*} (g g₀ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (g - g₀)

theorem metricCauchyStrain_def {ι : Type*} (g g₀ : Matrix ι ι ℝ) :
    metricCauchyStrain g g₀ = (1 / 2 : ℝ) • (g - g₀) := by rfl

@[simp, grind =] theorem metricCauchyStrain_apply {ι : Type*} (g g₀ : Matrix ι ι ℝ) (i j : ι) :
    metricCauchyStrain g g₀ i j = (1 / 2 : ℝ) * (g i j - g₀ i j) := by simp [metricCauchyStrain_def]

/-- Metric strain of symmetric metrics is symmetric. -/
theorem isSymm_metricCauchyStrain {ι : Type*} {g g₀ : Matrix ι ι ℝ} (hg : g.IsSymm)
    (hg₀ : g₀.IsSymm) : (metricCauchyStrain g g₀).IsSymm := (hg.sub hg₀).smul (1 / 2 : ℝ)

/-- For the Euclidean reference metric `1`, the metric Cauchy strain of the right Cauchy–Green
tensor `Fᵀ * F` coincides with the Green–Saint-Venant finite strain tensor. -/
theorem metricCauchyStrain_rightCauchyGreen_eq_greenStVenant {ι : Type*} [Fintype ι]
    [DecidableEq ι] (F : Matrix ι ι ℝ) :
    metricCauchyStrain (Matrix.rightCauchyGreen F) 1 = Matrix.greenStVenant F := by
  rw [metricCauchyStrain_def, Matrix.rightCauchyGreen_def, Matrix.greenStVenant_def]

end SaintVenantAndMetricStrain

/-! ### Cylindrical-to-Cartesian Rotation, Thin-Wedge Bounds, and Tensor Rotation -/

section FrameRotation

/-- Orthogonal rotation matrix mapping cylindrical `(r, θ, z)` basis components at angle `θ` to
Cartesian `(x, y, z)` basis components. -/
noncomputable def cylToCartMatrix (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Real.cos θ | 0, 1 => -Real.sin θ | 0, 2 => 0
    | 1, 0 => Real.sin θ | 1, 1 => Real.cos θ | 1, 2 => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1

theorem cylToCartMatrix_def (θ : ℝ) :
    cylToCartMatrix θ = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => Real.cos θ | 0, 1 => -Real.sin θ | 0, 2 => 0
      | 1, 0 => Real.sin θ | 1, 1 => Real.cos θ | 1, 2 => 0
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 := by rfl

@[simp, grind =] theorem cylToCartMatrix_zero : cylToCartMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cylToCartMatrix_def]

theorem cylToCartMatrix_transpose (θ : ℝ) : (cylToCartMatrix θ)ᵀ = cylToCartMatrix (-θ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cylToCartMatrix_def]

theorem cylToCartMatrix_mul (θ₁ θ₂ : ℝ) :
    cylToCartMatrix θ₁ * cylToCartMatrix θ₂ = cylToCartMatrix (θ₁ + θ₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_three]
  · change Real.cos θ₁ * Real.cos θ₂ + (-Real.sin θ₁) * Real.sin θ₂ + 0 * 0 =
      Real.cos (θ₁ + θ₂); rw [Real.cos_add]; ring
  · change Real.cos θ₁ * (-Real.sin θ₂) + (-Real.sin θ₁) * Real.cos θ₂ + 0 * 0 =
      -Real.sin (θ₁ + θ₂); rw [Real.sin_add]; ring
  · change Real.cos θ₁ * 0 + (-Real.sin θ₁) * 0 + 0 * 1 = 0; ring
  · change Real.sin θ₁ * Real.cos θ₂ + Real.cos θ₁ * Real.sin θ₂ + 0 * 0 =
      Real.sin (θ₁ + θ₂); rw [Real.sin_add]; ring
  · change Real.sin θ₁ * (-Real.sin θ₂) + Real.cos θ₁ * Real.cos θ₂ + 0 * 0 =
      Real.cos (θ₁ + θ₂); rw [Real.cos_add]; ring
  · change Real.sin θ₁ * 0 + Real.cos θ₁ * 0 + 0 * 1 = 0; ring
  · change 0 * Real.cos θ₂ + 0 * Real.sin θ₂ + 1 * 0 = 0; ring
  · change 0 * (-Real.sin θ₂) + 0 * Real.cos θ₂ + 1 * 0 = 0; ring
  · change 0 * 0 + 0 * 0 + 1 * 1 = 1; ring

/-- Right orthogonality `Q(θ) Q(θ)ᵀ = 1` of the cylindrical-to-Cartesian frame matrix. -/
theorem cylToCartMatrix_mul_transpose (θ : ℝ) :
    cylToCartMatrix θ * (cylToCartMatrix θ)ᵀ = 1 := by
  rw [cylToCartMatrix_transpose, cylToCartMatrix_mul, add_neg_cancel, cylToCartMatrix_zero]

/-- Left orthogonality `Q(θ)ᵀ Q(θ) = 1` of the cylindrical-to-Cartesian frame matrix. -/
theorem cylToCartMatrix_transpose_mul (θ : ℝ) :
    (cylToCartMatrix θ)ᵀ * cylToCartMatrix θ = 1 := by
  rw [cylToCartMatrix_transpose, cylToCartMatrix_mul, neg_add_cancel, cylToCartMatrix_zero]

/-- Proper rotation property `det Q(θ) = 1`. -/
theorem det_cylToCartMatrix (θ : ℝ) : (cylToCartMatrix θ).det = 1 := by
  rw [Matrix.det_fin_three]
  change Real.cos θ * Real.cos θ * 1 - Real.cos θ * 0 * 0 - (-Real.sin θ) * Real.sin θ * 1 +
    (-Real.sin θ) * 0 * 0 + 0 * Real.sin θ * 0 - 0 * Real.cos θ * 0 = 1
  linarith [Real.cos_sq_add_sin_sq θ]

/-- Quadratic small-angle cosine bound `|cos θ - 1| ≤ θ ^ 2 / 2`. -/
theorem abs_cos_sub_one_le (θ : ℝ) : |Real.cos θ - 1| ≤ θ ^ 2 / 2 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one θ))]
  linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]

/-- Exact squared Frobenius distance between `cylToCartMatrix θ` and the identity matrix. -/
theorem frobenius_norm_sq_cylToCartMatrix_sub_one (θ : ℝ) :
    ‖cylToCartMatrix θ - 1‖ ^ 2 = 4 * (1 - Real.cos θ) := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_three, Matrix.sub_apply, cylToCartMatrix_def, Matrix.of_apply,
    Matrix.one_apply]
  norm_num
  linarith [Real.cos_sq_add_sin_sq θ]

/-- Thin-wedge Frobenius approximation bound `‖cylToCartMatrix θ - 1‖ ≤ √2 * |θ|`. -/
theorem frobenius_norm_cylToCartMatrix_sub_one_le (θ : ℝ) :
    ‖cylToCartMatrix θ - 1‖ ≤ Real.sqrt 2 * |θ| := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [frobenius_norm_sq_cylToCartMatrix_sub_one, mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
  linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]

/-- Pushforward of a fourth-order tensor under a basis-change matrix `Q`. -/
def rotateFourthOrderTensor {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ)
    (W : FourthOrderTensor ι) : FourthOrderTensor ι :=
  fun i j k l ↦ ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, Q i a * Q j b * Q k c * Q l d * W a b c d

theorem rotateFourthOrderTensor_def {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ)
    (W : FourthOrderTensor ι) :
    rotateFourthOrderTensor Q W =
      fun i j k l ↦ ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
        Q i a * Q j b * Q k c * Q l d * W a b c d := by rfl

@[simp, grind =] theorem rotateFourthOrderTensor_apply {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ)
    (W : FourthOrderTensor ι) (i j k l : ι) :
    rotateFourthOrderTensor Q W i j k l =
      ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, Q i a * Q j b * Q k c * Q l d * W a b c d := by rfl

/-- Tensor rotation preserves the Hooke symmetry class (`HasMinorSymm ∧ HasMajorSymm`). -/
theorem isHookeTensor_rotateFourthOrderTensor {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ)
    {W : FourthOrderTensor ι} (hW : IsHookeTensor W) :
    IsHookeTensor (rotateFourthOrderTensor Q W) := by
  refine ⟨hasMinorSymm_iff.mpr fun i j k l ↦ ⟨?_, ?_⟩, hasMajorSymm_iff.mpr fun i j k l ↦ ?_⟩
  · simp only [rotateFourthOrderTensor_apply]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    rw [(hasMinorSymm_iff.mp hW.1 a b c d).1]; ring
  · simp only [rotateFourthOrderTensor_apply]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    rw [(hasMinorSymm_iff.mp hW.1 a b c d).2]; ring
  · simp only [rotateFourthOrderTensor_apply]; rw [sum_comm_2_2_orth]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    rw [hasMajorSymm_iff.mp hW.2 a b c d]; ring

/-- Rotating a fourth-order tensor by a diagonal matrix scales each component by the product of
the four corresponding diagonal entries. -/
theorem rotateFourthOrderTensor_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ)
    (W : FourthOrderTensor ι) (i j k l : ι) :
    rotateFourthOrderTensor (Matrix.diagonal d) W i j k l =
      d i * d j * d k * d l * W i j k l := by
  rw [rotateFourthOrderTensor_apply]
  have hfac : ∀ a b c r : ι,
      Matrix.diagonal d i a * Matrix.diagonal d j b * Matrix.diagonal d k c *
        Matrix.diagonal d l r * W a b c r =
      Matrix.diagonal d i a * (Matrix.diagonal d j b * (Matrix.diagonal d k c *
        (Matrix.diagonal d l r * W a b c r))) := fun _ _ _ _ ↦ by ring
  simp only [hfac, ← Finset.mul_sum, sum_diagonal_mul]; ring

/-- Rotating a fourth-order tensor by the identity matrix leaves it unchanged. -/
@[simp, grind =] theorem rotateFourthOrderTensor_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : FourthOrderTensor ι) : rotateFourthOrderTensor (1 : Matrix ι ι ℝ) W = W := by
  funext i j k l
  have h1 : (1 : Matrix ι ι ℝ) = Matrix.diagonal (fun _ : ι ↦ (1 : ℝ)) := by
    ext a b; simp [Matrix.one_apply, Matrix.diagonal]
  rw [h1, rotateFourthOrderTensor_diagonal]; ring

end FrameRotation

/-! ### Orthotropic Symmetry, Twelve Engineering Moduli, and Compliance/Stiffness Inversion -/

section OrthotropicSymmetry

/-- Half-turn (`180°` rotation) about coordinate axis `a : Fin 3`, represented by the diagonal
matrix with `+1` at `(a, a)` and `-1` on the other two diagonal entries. -/
def rot180Axis (a : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun i ↦ if i = a then 1 else -1

theorem rot180Axis_def (a : Fin 3) :
    rot180Axis a = Matrix.diagonal fun i ↦ if i = a then 1 else -1 := by rfl

/-- Each half-turn `rot180Axis a` is an involution. -/
theorem rot180Axis_mul_self (a : Fin 3) : rot180Axis a * rot180Axis a = 1 := by
  rw [rot180Axis_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; by_cases hi : i = a <;> simp [hi]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Each half-turn `rot180Axis a` has determinant `1`. -/
theorem det_rot180Axis (a : Fin 3) : (rot180Axis a).det = 1 := by
  rw [rot180Axis_def, Matrix.det_diagonal]; fin_cases a <;> simp [Fin.prod_univ_three]

/-- Block-diagonal `6 × 6` orthotropic Voigt matrix with `3 × 3` normal block `A` and diagonal
shear entries `d0, d1, d2`. -/
def orthotropicBlockMatrix (A : Matrix (Fin 3) (Fin 3) ℝ) (d0 d1 d2 : ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.val < 3 then if hj : j.val < 3 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if i = j then if i = 3 then d0 else if i = 4 then d1 else d2 else 0

theorem orthotropicBlockMatrix_def (A : Matrix (Fin 3) (Fin 3) ℝ) (d0 d1 d2 : ℝ) :
    orthotropicBlockMatrix A d0 d1 d2 = Matrix.of fun i j ↦
      if hi : i.val < 3 then if hj : j.val < 3 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else if i = j then if i = 3 then d0 else if i = 4 then d1 else d2 else 0 := by rfl

@[simp, grind =] theorem orthotropicBlockMatrix_apply_normal (A : Matrix (Fin 3) (Fin 3) ℝ)
    (d0 d1 d2 : ℝ) (i j : Fin 3) :
    orthotropicBlockMatrix A d0 d1 d2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = A i j := by
  simp [orthotropicBlockMatrix_def, i.isLt, j.isLt]

@[simp, grind =] theorem orthotropicBlockMatrix_apply_33 (A : Matrix (Fin 3) (Fin 3) ℝ)
    (d0 d1 d2 : ℝ) : orthotropicBlockMatrix A d0 d1 d2 3 3 = d0 := by
  simp [orthotropicBlockMatrix_def]

@[simp, grind =] theorem orthotropicBlockMatrix_apply_44 (A : Matrix (Fin 3) (Fin 3) ℝ)
    (d0 d1 d2 : ℝ) : orthotropicBlockMatrix A d0 d1 d2 4 4 = d1 := by
  simp [orthotropicBlockMatrix_def]

@[simp, grind =] theorem orthotropicBlockMatrix_apply_55 (A : Matrix (Fin 3) (Fin 3) ℝ)
    (d0 d1 d2 : ℝ) : orthotropicBlockMatrix A d0 d1 d2 5 5 = d2 := by
  simp [orthotropicBlockMatrix_def]

@[simp, grind =] theorem orthotropicBlockMatrix_one :
    orthotropicBlockMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 1 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [orthotropicBlockMatrix_def]

theorem orthotropicBlockMatrix_isSymm_iff {A : Matrix (Fin 3) (Fin 3) ℝ} {d0 d1 d2 : ℝ} :
    (orthotropicBlockMatrix A d0 d1 d2).IsSymm ↔ A.IsSymm := by
  constructor
  · intro h; ext i j
    simpa [orthotropicBlockMatrix_apply_normal] using
      congrFun (congrFun h.eq ⟨i.val, by omega⟩) ⟨j.val, by omega⟩
  · intro h; ext i j
    simp only [transpose_apply, orthotropicBlockMatrix_def, Matrix.of_apply]
    by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3
    · simp only [hi, hj, ↓reduceDIte]; exact h.apply ⟨i.val, hi⟩ ⟨j.val, hj⟩
    · simp only [hi, hj, ↓reduceDIte, show j ≠ i from fun e ↦ hj (e ▸ hi), ↓reduceIte]
    · simp only [hi, hj, ↓reduceDIte, show i ≠ j from fun e ↦ hi (e ▸ hj), ↓reduceIte]
    · simp only [hi, hj, ↓reduceDIte]
      by_cases hij : j = i
      · subst hij; rfl
      · simp [hij, Ne.symm hij]

/-- Block multiplication rule for `6 × 6` orthotropic block-diagonal Voigt matrices. -/
theorem orthotropicBlockMatrix_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) (d0 d1 d2 e0 e1 e2 : ℝ) :
    orthotropicBlockMatrix A d0 d1 d2 * orthotropicBlockMatrix B e0 e1 e2 =
      orthotropicBlockMatrix (A * B) (d0 * e0) (d1 * e1) (d2 * e2) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_three, orthotropicBlockMatrix_def]

/-- Predicate that a `6 × 6` Voigt matrix has the orthotropic block-diagonal sparsity pattern:
zero normal-shear couplings and zero off-diagonal shear-shear couplings. -/
def IsOrthotropicVoigtMatrix (M : Matrix (Fin 6) (Fin 6) ℝ) : Prop :=
  ∀ i j : Fin 6, (i.val < 3 ∧ 3 ≤ j.val) ∨ (3 ≤ i.val ∧ j.val < 3) ∨
    (3 ≤ i.val ∧ 3 ≤ j.val ∧ i ≠ j) → M i j = 0

theorem isOrthotropicVoigtMatrix_def (M : Matrix (Fin 6) (Fin 6) ℝ) :
    IsOrthotropicVoigtMatrix M =
      ∀ i j : Fin 6, (i.val < 3 ∧ 3 ≤ j.val) ∨ (3 ≤ i.val ∧ j.val < 3) ∨
        (3 ≤ i.val ∧ 3 ≤ j.val ∧ i ≠ j) → M i j = 0 := by rfl

@[simp, grind =] theorem isOrthotropicVoigtMatrix_iff {M : Matrix (Fin 6) (Fin 6) ℝ} :
    IsOrthotropicVoigtMatrix M ↔
      ∀ i j : Fin 6, (i.val < 3 ∧ 3 ≤ j.val) ∨ (3 ≤ i.val ∧ j.val < 3) ∨
        (3 ≤ i.val ∧ 3 ≤ j.val ∧ i ≠ j) → M i j = 0 := Iff.rfl

theorem isOrthotropicVoigtMatrix_orthotropicBlockMatrix (A : Matrix (Fin 3) (Fin 3) ℝ)
    (d0 d1 d2 : ℝ) : IsOrthotropicVoigtMatrix (orthotropicBlockMatrix A d0 d1 d2) := by
  intro i j h; rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, _, hij⟩
  · simp [orthotropicBlockMatrix_def, hi, Nat.not_lt.mpr hj]
  · simp [orthotropicBlockMatrix_def, Nat.not_lt.mpr hi, show i ≠ j from fun e ↦ by subst e; omega]
  · simp [orthotropicBlockMatrix_def, Nat.not_lt.mpr hi, hij]

/-- A `6 × 6` matrix is an orthotropic Voigt matrix iff it has the block-diagonal form
`orthotropicBlockMatrix A d0 d1 d2`. -/
theorem isOrthotropicVoigtMatrix_iff_exists_block {M : Matrix (Fin 6) (Fin 6) ℝ} :
    IsOrthotropicVoigtMatrix M ↔
      ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (d0 d1 d2 : ℝ), M = orthotropicBlockMatrix A d0 d1 d2 := by
  refine ⟨fun hM ↦ ⟨Matrix.of fun i j : Fin 3 ↦ M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩,
    M 3 3, M 4 4, M 5 5, ?_⟩, fun ⟨A, d0, d1, d2, h⟩ ↦
      h ▸ isOrthotropicVoigtMatrix_orthotropicBlockMatrix A d0 d1 d2⟩
  ext i j; by_cases hi : i.val < 3
  · by_cases hj : j.val < 3
    · simp [orthotropicBlockMatrix_def, hi, hj]
    · simp [orthotropicBlockMatrix_def, hi, hj, hM i j (Or.inl ⟨hi, Nat.le_of_not_lt hj⟩)]
  · by_cases hij : i = j
    · subst hij; fin_cases i <;> simp_all
    · by_cases hj : j.val < 3
      · simp [orthotropicBlockMatrix_def, hi, hij,
          hM i j (Or.inr (Or.inl ⟨Nat.le_of_not_lt hi, hj⟩))]
      · simp [orthotropicBlockMatrix_def, hi, hij,
          hM i j (Or.inr (Or.inr ⟨Nat.le_of_not_lt hi, Nat.le_of_not_lt hj, hij⟩))]

/-- Invariance of a 3D fourth-order tensor under `180°` rotations about all three principal
coordinate axes forces its `6 × 6` Voigt matrix to be block-diagonal orthotropic. -/
theorem isOrthotropicVoigtMatrix_voigtMatrixOfTensor_of_rot180 {W : FourthOrderTensor (Fin 3)}
    (hW : ∀ a : Fin 3, rotateFourthOrderTensor (rot180Axis a) W = W) :
    IsOrthotropicVoigtMatrix (voigtMatrixOfTensor W) := by
  let sgn : Fin 3 → Fin 3 → ℤ := fun m i ↦ if i = m then 1 else -1
  have hzero : ∀ (m : Fin 3) (a b : Fin 6),
      sgn m (voigtIdx a).1 * sgn m (voigtIdx a).2 *
        sgn m (voigtIdx b).1 * sgn m (voigtIdx b).2 = -1 →
      voigtMatrixOfTensor W a b = 0 := fun m a b hneg ↦ by
    have h := congrFun (congrFun (congrFun (congrFun (hW m)
      (voigtIdx a).1) (voigtIdx a).2) (voigtIdx b).1) (voigtIdx b).2
    rw [rot180Axis_def, rotateFourthOrderTensor_diagonal] at h
    have hcast : (((sgn m (voigtIdx a).1 * sgn m (voigtIdx a).2 *
        sgn m (voigtIdx b).1 * sgn m (voigtIdx b).2 : ℤ) : ℝ)) = -1 := by exact_mod_cast hneg
    have h' : (-1 : ℝ) * voigtMatrixOfTensor W a b = voigtMatrixOfTensor W a b := by
      rw [← hcast]; push_cast [sgn]; exact h
    linarith
  intro a b hab
  fin_cases a <;> fin_cases b
  all_goals first
    | exact absurd hab (by decide)
    | exact hzero 0 _ _ (by decide)
    | exact hzero 1 _ _ (by decide)

/-- Engineering moduli of a 3D cylindrical-orthotropic elastic material: three Young's moduli,
three shear moduli, and six directional Poisson's ratios. -/
@[ext]
structure OrthotropicModuli where
  /-- Radial Young's modulus $E_r$. -/
  eR : ℝ
  /-- Circumferential Young's modulus $E_\theta$. -/
  eTheta : ℝ
  /-- Axial Young's modulus $E_z$. -/
  eZ : ℝ
  /-- Shear modulus $G_{\theta z}$ in the $(\theta, z)$ plane. -/
  gThetaZ : ℝ
  /-- Shear modulus $G_{rz}$ in the $(r, z)$ plane. -/
  gRZ : ℝ
  /-- Shear modulus $G_{r\theta}$ in the $(r, \theta)$ plane. -/
  gRTheta : ℝ
  /-- Poisson's ratio $\mu_{r\theta}$ ($\theta$-contraction per $r$-extension). -/
  muRTheta : ℝ
  /-- Poisson's ratio $\mu_{\theta r}$ ($r$-contraction per $\theta$-extension). -/
  muThetaR : ℝ
  /-- Poisson's ratio $\mu_{rz}$ ($z$-contraction per $r$-extension). -/
  muRZ : ℝ
  /-- Poisson's ratio $\mu_{zr}$ ($r$-contraction per $z$-extension). -/
  muZR : ℝ
  /-- Poisson's ratio $\mu_{\theta z}$ ($z$-contraction per $\theta$-extension). -/
  muThetaZ : ℝ
  /-- Poisson's ratio $\mu_{z\theta}$ ($\theta$-contraction per $z$-extension). -/
  muZTheta : ℝ

namespace OrthotropicModuli

/-- Reciprocity (Maxwell–Betti compatibility) equations among Young's moduli and Poisson's
ratios of an orthotropic material. -/
def SatisfiesCompatibility (m : OrthotropicModuli) : Prop :=
  m.muRTheta / m.eR = m.muThetaR / m.eTheta ∧
    m.muRZ / m.eR = m.muZR / m.eZ ∧ m.muThetaZ / m.eTheta = m.muZTheta / m.eZ

theorem satisfiesCompatibility_def (m : OrthotropicModuli) :
    m.SatisfiesCompatibility = (m.muRTheta / m.eR = m.muThetaR / m.eTheta ∧
      m.muRZ / m.eR = m.muZR / m.eZ ∧ m.muThetaZ / m.eTheta = m.muZTheta / m.eZ) := by rfl

@[simp, grind =] theorem satisfiesCompatibility_iff (m : OrthotropicModuli) :
    m.SatisfiesCompatibility ↔ m.muRTheta / m.eR = m.muThetaR / m.eTheta ∧
      m.muRZ / m.eR = m.muZR / m.eZ ∧ m.muThetaZ / m.eTheta = m.muZTheta / m.eZ := Iff.rfl

/-- The `3 × 3` normal compliance block `S_N` mapping `(σ_rr, σ_θθ, σ_zz)` to
`(e_rr, e_θθ, e_zz)`. -/
noncomputable def normalComplianceBlock (m : OrthotropicModuli) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 / m.eR | 0, 1 => -m.muThetaR / m.eTheta | 0, 2 => -m.muZR / m.eZ
    | 1, 0 => -m.muRTheta / m.eR | 1, 1 => 1 / m.eTheta | 1, 2 => -m.muZTheta / m.eZ
    | 2, 0 => -m.muRZ / m.eR | 2, 1 => -m.muThetaZ / m.eTheta | 2, 2 => 1 / m.eZ

theorem normalComplianceBlock_def (m : OrthotropicModuli) :
    m.normalComplianceBlock = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1 / m.eR | 0, 1 => -m.muThetaR / m.eTheta | 0, 2 => -m.muZR / m.eZ
      | 1, 0 => -m.muRTheta / m.eR | 1, 1 => 1 / m.eTheta | 1, 2 => -m.muZTheta / m.eZ
      | 2, 0 => -m.muRZ / m.eR | 2, 1 => -m.muThetaZ / m.eTheta | 2, 2 => 1 / m.eZ := by rfl

/-- The `6 × 6` orthotropic Voigt compliance matrix mapping stress Voigt vectors to engineering
strain Voigt vectors `(e_rr, e_θθ, e_zz, γ_θz, γ_rz, γ_rθ)`. -/
noncomputable def complianceMatrix (m : OrthotropicModuli) : Matrix (Fin 6) (Fin 6) ℝ :=
  orthotropicBlockMatrix m.normalComplianceBlock (1 / m.gThetaZ) (1 / m.gRZ) (1 / m.gRTheta)

theorem complianceMatrix_def (m : OrthotropicModuli) :
    m.complianceMatrix = orthotropicBlockMatrix m.normalComplianceBlock (1 / m.gThetaZ)
      (1 / m.gRZ) (1 / m.gRTheta) := by rfl

/-- The `3 × 3` normal compliance block is symmetric iff the orthotropic reciprocity equations
hold. -/
theorem normalComplianceBlock_isSymm_iff (m : OrthotropicModuli) :
    m.normalComplianceBlock.IsSymm ↔ m.SatisfiesCompatibility := by
  constructor
  · intro h
    have h01 : -m.muRTheta / m.eR = -m.muThetaR / m.eTheta := h.apply 0 1
    have h02 : -m.muRZ / m.eR = -m.muZR / m.eZ := h.apply 0 2
    have h12 : -m.muThetaZ / m.eTheta = -m.muZTheta / m.eZ := h.apply 1 2
    exact ⟨by linarith [neg_div m.eR m.muRTheta, neg_div m.eTheta m.muThetaR],
      by linarith [neg_div m.eR m.muRZ, neg_div m.eZ m.muZR],
      by linarith [neg_div m.eTheta m.muThetaZ, neg_div m.eZ m.muZTheta]⟩
  · rintro ⟨h1, h2, h3⟩; ext i j; fin_cases i <;> fin_cases j
    · rfl
    · change -m.muRTheta / m.eR = -m.muThetaR / m.eTheta; rw [neg_div, neg_div, h1]
    · change -m.muRZ / m.eR = -m.muZR / m.eZ; rw [neg_div, neg_div, h2]
    · change -m.muThetaR / m.eTheta = -m.muRTheta / m.eR; rw [neg_div, neg_div, h1]
    · rfl
    · change -m.muThetaZ / m.eTheta = -m.muZTheta / m.eZ; rw [neg_div, neg_div, h3]
    · change -m.muZR / m.eZ = -m.muRZ / m.eR; rw [neg_div, neg_div, h2]
    · change -m.muZTheta / m.eZ = -m.muThetaZ / m.eTheta; rw [neg_div, neg_div, h3]
    · rfl

/-- Uniaxial radial tension response: applying `σ = ![σrr, 0, 0, 0, 0, 0]` produces
`e_rr = σrr / E_r`, `e_θθ = -μ_{rθ} * (σrr / E_r)`, `e_zz = -μ_{rz} * (σrr / E_r)`, and zero
shear strains. -/
theorem complianceMatrix_mulVec_uniaxialR (m : OrthotropicModuli) (σrr : ℝ) :
    m.complianceMatrix *ᵥ ![σrr, 0, 0, 0, 0, 0] =
      ![σrr / m.eR, -m.muRTheta * (σrr / m.eR), -m.muRZ * (σrr / m.eR), 0, 0, 0] := by
  ext i; fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, complianceMatrix_def,
      orthotropicBlockMatrix_def, normalComplianceBlock_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one, Fin.val_two,
      Fin.isValue] <;>
    norm_num <;> ring

/-- Pure `rθ`-shear response: applying `σ = ![0, 0, 0, 0, 0, σrθ]` produces engineering shear
strain `γ_rθ = σrθ / G_{rθ}` and zero other components. -/
theorem complianceMatrix_mulVec_pureShearRTheta (m : OrthotropicModuli) (σrθ : ℝ) :
    m.complianceMatrix *ᵥ ![0, 0, 0, 0, 0, σrθ] = ![0, 0, 0, 0, 0, σrθ / m.gRTheta] := by
  ext i; fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, complianceMatrix_def,
      orthotropicBlockMatrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue] <;>
    norm_num
  ring

/-- Determinant `det S_N` of the `3 × 3` normal compliance block. -/
noncomputable def normalComplianceDet (m : OrthotropicModuli) : ℝ := m.normalComplianceBlock.det

theorem normalComplianceDet_def (m : OrthotropicModuli) :
    m.normalComplianceDet = m.normalComplianceBlock.det := by rfl

/-- Explicit rational formula for `det S_N` in terms of Young's moduli and Poisson's ratios. -/
theorem normalComplianceDet_eq (m : OrthotropicModuli) (heR : m.eR ≠ 0) (heTheta : m.eTheta ≠ 0)
    (heZ : m.eZ ≠ 0) :
    m.normalComplianceDet =
      (1 - m.muRTheta * m.muThetaR - m.muRZ * m.muZR - m.muThetaZ * m.muZTheta -
          m.muRTheta * m.muThetaZ * m.muZR - m.muThetaR * m.muRZ * m.muZTheta) /
        (m.eR * m.eTheta * m.eZ) := by
  rw [normalComplianceDet_def, Matrix.det_fin_three]
  change (1 / m.eR) * (1 / m.eTheta) * (1 / m.eZ) -
      (1 / m.eR) * (-m.muZTheta / m.eZ) * (-m.muThetaZ / m.eTheta) -
      (-m.muThetaR / m.eTheta) * (-m.muRTheta / m.eR) * (1 / m.eZ) +
      (-m.muThetaR / m.eTheta) * (-m.muZTheta / m.eZ) * (-m.muRZ / m.eR) +
      (-m.muZR / m.eZ) * (-m.muRTheta / m.eR) * (-m.muThetaZ / m.eTheta) -
      (-m.muZR / m.eZ) * (1 / m.eTheta) * (-m.muRZ / m.eR) = _
  field_simp [heR, heTheta, heZ]; ring

/-- Explicit `3 × 3` normal stiffness block `(det S_N)⁻¹ • adj(S_N)`. -/
noncomputable def normalStiffnessBlock (m : OrthotropicModuli) : Matrix (Fin 3) (Fin 3) ℝ :=
  m.normalComplianceDet⁻¹ • m.normalComplianceBlock.adjugate

theorem normalStiffnessBlock_def (m : OrthotropicModuli) :
    m.normalStiffnessBlock = m.normalComplianceDet⁻¹ • m.normalComplianceBlock.adjugate := by rfl

/-- Explicit `6 × 6` orthotropic Voigt stiffness matrix inverting `complianceMatrix`. -/
noncomputable def stiffnessMatrix (m : OrthotropicModuli) : Matrix (Fin 6) (Fin 6) ℝ :=
  orthotropicBlockMatrix m.normalStiffnessBlock m.gThetaZ m.gRZ m.gRTheta

theorem stiffnessMatrix_def (m : OrthotropicModuli) :
    m.stiffnessMatrix =
      orthotropicBlockMatrix m.normalStiffnessBlock m.gThetaZ m.gRZ m.gRTheta := by rfl

theorem normalComplianceBlock_mul_normalStiffnessBlock (m : OrthotropicModuli)
    (hdet : m.normalComplianceDet ≠ 0) : m.normalComplianceBlock * m.normalStiffnessBlock = 1 := by
  rw [normalStiffnessBlock_def, Matrix.mul_smul, Matrix.mul_adjugate, ← normalComplianceDet_def,
    smul_smul, inv_mul_cancel₀ hdet, one_smul]

theorem normalStiffnessBlock_mul_normalComplianceBlock (m : OrthotropicModuli)
    (hdet : m.normalComplianceDet ≠ 0) : m.normalStiffnessBlock * m.normalComplianceBlock = 1 := by
  rw [normalStiffnessBlock_def, Matrix.smul_mul, Matrix.adjugate_mul, ← normalComplianceDet_def,
    smul_smul, inv_mul_cancel₀ hdet, one_smul]

/-- Right inverse identity `S * C = 1` for the orthotropic compliance and stiffness matrices. -/
theorem complianceMatrix_mul_stiffnessMatrix (m : OrthotropicModuli)
    (hdet : m.normalComplianceDet ≠ 0) (hgTZ : m.gThetaZ ≠ 0) (hgRZ : m.gRZ ≠ 0)
    (hgRT : m.gRTheta ≠ 0) : m.complianceMatrix * m.stiffnessMatrix = 1 := by
  rw [complianceMatrix_def, stiffnessMatrix_def, orthotropicBlockMatrix_mul,
    normalComplianceBlock_mul_normalStiffnessBlock m hdet, one_div_mul_cancel hgTZ,
    one_div_mul_cancel hgRZ, one_div_mul_cancel hgRT, orthotropicBlockMatrix_one]

/-- Left inverse identity `C * S = 1` for the orthotropic stiffness and compliance matrices. -/
theorem stiffnessMatrix_mul_complianceMatrix (m : OrthotropicModuli)
    (hdet : m.normalComplianceDet ≠ 0) (hgTZ : m.gThetaZ ≠ 0) (hgRZ : m.gRZ ≠ 0)
    (hgRT : m.gRTheta ≠ 0) : m.stiffnessMatrix * m.complianceMatrix = 1 := by
  rw [stiffnessMatrix_def, complianceMatrix_def, orthotropicBlockMatrix_mul,
    normalStiffnessBlock_mul_normalComplianceBlock m hdet, mul_one_div_cancel hgTZ,
    mul_one_div_cancel hgRZ, mul_one_div_cancel hgRT, orthotropicBlockMatrix_one]

/-- Symmetry of the stiffness matrix under orthotropic reciprocity compatibility. -/
theorem stiffnessMatrix_isSymm (m : OrthotropicModuli) (hcompat : m.SatisfiesCompatibility) :
    m.stiffnessMatrix.IsSymm := by
  rw [stiffnessMatrix_def, orthotropicBlockMatrix_isSymm_iff, normalStiffnessBlock_def, IsSymm,
    transpose_smul, Matrix.adjugate_transpose,
    ((normalComplianceBlock_isSymm_iff m).mpr hcompat).eq]

end OrthotropicModuli

end OrthotropicSymmetry

/-! ### `3 × 3` Sylvester Criterion and Orthotropic Block Positive Definiteness -/

section SylvesterCriterion

/-- Sylvester's leading principal minor criterion for a symmetric `3 × 3` real matrix. -/
def IsSylvesterPosDef3 (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  A.IsSymm ∧ 0 < A 0 0 ∧ 0 < A 0 0 * A 1 1 - A 0 1 * A 1 0 ∧ 0 < A.det

theorem isSylvesterPosDef3_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    IsSylvesterPosDef3 A =
      (A.IsSymm ∧ 0 < A 0 0 ∧ 0 < A 0 0 * A 1 1 - A 0 1 * A 1 0 ∧ 0 < A.det) := by rfl

@[simp, grind =] theorem isSylvesterPosDef3_iff {A : Matrix (Fin 3) (Fin 3) ℝ} :
    IsSylvesterPosDef3 A ↔
      A.IsSymm ∧ 0 < A 0 0 ∧ 0 < A 0 0 * A 1 1 - A 0 1 * A 1 0 ∧ 0 < A.det := Iff.rfl

/-- Sufficiency of Sylvester's criterion on `3 × 3` symmetric real matrices, proved by explicit
completing-the-square factorization. -/
theorem IsSylvesterPosDef3.posDef {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsSylvesterPosDef3 A) :
    A.PosDef := by
  rcases hA with ⟨hsym, hΔ1, hΔ2, hΔ3⟩
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hsym) fun x hx ↦
    ?_
  set a := A 0 0; set b := A 1 1; set c := A 2 2
  set d := A 0 1; set e := A 0 2; set f := A 1 2; set Δ2 := a * b - d * d
  have h10 : A 1 0 = d := hsym.apply 0 1
  have h20 : A 2 0 = e := hsym.apply 0 2
  have h21 : A 2 1 = f := hsym.apply 1 2
  have hΔ2' : 0 < Δ2 := by simpa [Δ2, a, b, d, h10] using hΔ2
  have hdet : A.det = a * (b * c - f * f) - d * (d * c - f * e) + e * (d * f - b * e) := by
    rw [Matrix.det_fin_three, h10, h20, h21]; ring
  have hquad : a * Δ2 * (star x ⬝ᵥ (A *ᵥ x)) =
      Δ2 * (a * x 0 + d * x 1 + e * x 2) ^ 2 +
        (Δ2 * x 1 + (a * f - d * e) * x 2) ^ 2 + a * A.det * x 2 ^ 2 := by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_three, h10, h20, h21, hdet, Δ2]; ring
  have hnn1 : 0 ≤ Δ2 * (a * x 0 + d * x 1 + e * x 2) ^ 2 := by positivity
  have hnn2 : 0 ≤ (Δ2 * x 1 + (a * f - d * e) * x 2) ^ 2 := sq_nonneg _
  have hnn3 : 0 ≤ a * A.det * x 2 ^ 2 := by positivity
  have hpos_rhs : 0 < Δ2 * (a * x 0 + d * x 1 + e * x 2) ^ 2 +
      (Δ2 * x 1 + (a * f - d * e) * x 2) ^ 2 + a * A.det * x 2 ^ 2 := by
    by_cases hx2 : x 2 ≠ 0
    · linarith [show 0 < a * A.det * x 2 ^ 2 by positivity]
    · push Not at hx2; by_cases hx1 : x 1 ≠ 0
      · linarith [show 0 < (Δ2 * x 1 + (a * f - d * e) * x 2) ^ 2 by
          rw [hx2, mul_zero, add_zero]; positivity]
      · push Not at hx1
        have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> assumption)
        linarith [show 0 < Δ2 * (a * x 0 + d * x 1 + e * x 2) ^ 2 by
          rw [hx1, hx2, mul_zero, mul_zero, add_zero, add_zero]; positivity]
  nlinarith [mul_pos hΔ1 hΔ2']

/-- Full Sylvester characterization of positive definiteness for `3 × 3` real matrices. -/
theorem posDef_iff_isSylvesterPosDef3 {A : Matrix (Fin 3) (Fin 3) ℝ} :
    A.PosDef ↔ IsSylvesterPosDef3 A := by
  refine ⟨fun hA ↦ ⟨Matrix.isHermitian_iff_isSymm.mp hA.isHermitian, hA.diag_pos, ?_, hA.det_pos⟩,
    IsSylvesterPosDef3.posDef⟩
  simpa [Matrix.det_fin_two] using (hA.submatrix (Fin.castSucc_injective 2)).det_pos

/-- An orthotropic block-diagonal `6 × 6` Voigt matrix is positive definite iff its `3 × 3`
normal block is positive definite and all three shear diagonal entries are strictly positive. -/
theorem posDef_orthotropicBlockMatrix_iff {A : Matrix (Fin 3) (Fin 3) ℝ} {d0 d1 d2 : ℝ} :
    (orthotropicBlockMatrix A d0 d1 d2).PosDef ↔ A.PosDef ∧ 0 < d0 ∧ 0 < d1 ∧ 0 < d2 := by
  let emb : Fin 3 → Fin 6 := fun i ↦ ⟨i.val, by omega⟩
  have hemb : Function.Injective emb := fun i j hij ↦ Fin.ext (by simpa [emb] using hij)
  have hquad : ∀ x : Fin 6 → ℝ,
      star x ⬝ᵥ (orthotropicBlockMatrix A d0 d1 d2 *ᵥ x) =
        star (x ∘ emb) ⬝ᵥ (A *ᵥ (x ∘ emb)) + d0 * x 3 ^ 2 + d1 * x 4 ^ 2 + d2 * x 5 ^ 2 := by
    intro x
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_six, Fin.sum_univ_three,
      Function.comp_apply, emb, orthotropicBlockMatrix_def, Matrix.of_apply, Fin.val_zero,
      Fin.val_one, Fin.val_two, Fin.isValue]
    norm_num; ring
  constructor
  · intro hM
    refine ⟨?_, by simpa using hM.diag_pos (i := 3), by simpa using hM.diag_pos (i := 4),
      by simpa using hM.diag_pos (i := 5)⟩
    have hsub : (orthotropicBlockMatrix A d0 d1 d2).submatrix emb emb = A := by
      ext i j; exact orthotropicBlockMatrix_apply_normal A d0 d1 d2 i j
    rw [← hsub]; exact hM.submatrix hemb
  · rintro ⟨hA, hd0, hd1, hd2⟩
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr
        (orthotropicBlockMatrix_isSymm_iff.mpr (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian)))
      fun x hx ↦ ?_
    rw [hquad]
    have h3n : 0 ≤ d0 * x 3 ^ 2 := by positivity
    have h4n : 0 ≤ d1 * x 4 ^ 2 := by positivity
    have h5n : 0 ≤ d2 * x 5 ^ 2 := by positivity
    by_cases hx0 : x ∘ emb ≠ 0
    · linarith [hA.dotProduct_mulVec_pos hx0]
    · push Not at hx0
      have hzero : star (x ∘ emb) ⬝ᵥ (A *ᵥ (x ∘ emb)) = 0 := by simp [hx0]
      have h345 : x 3 ≠ 0 ∨ x 4 ≠ 0 ∨ x 5 ≠ 0 := by
        by_contra hnot; push Not at hnot; apply hx; ext i
        fin_cases i
        · exact congrFun hx0 0
        · exact congrFun hx0 1
        · exact congrFun hx0 2
        · exact hnot.1
        · exact hnot.2.1
        · exact hnot.2.2
      rcases h345 with h3 | h4 | h5
      · linarith [show 0 < d0 * x 3 ^ 2 by positivity]
      · linarith [show 0 < d1 * x 4 ^ 2 by positivity]
      · linarith [show 0 < d2 * x 5 ^ 2 by positivity]

end SylvesterCriterion

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness: `symmIdentity` on `Fin 3` is a Hooke elasticity tensor. -/
theorem isHookeTensor_symmIdentity_fin_three :
    IsHookeTensor (symmIdentity : FourthOrderTensor (Fin 3)) :=
  ⟨hasMinorSymm_symmIdentity, hasMajorSymm_symmIdentity⟩

/-- Non-tautology witness: there exists a `Fin 3` fourth-order tensor failing `IsHookeTensor`. -/
theorem exists_not_isHookeTensor_fin_three :
    ∃ W : FourthOrderTensor (Fin 3), ¬ IsHookeTensor W := by
  refine ⟨fun i j k l ↦ if i = 0 ∧ j = 1 ∧ k = 0 ∧ l = 0 then 1 else 0, fun h ↦ ?_⟩
  have h10 := (hasMinorSymm_iff.mp h.1 0 1 0 0).1; norm_num at h10

/-- Non-vacuity witness: the `6 × 6` identity matrix is an orthotropic Voigt matrix. -/
theorem isOrthotropicVoigtMatrix_one :
    IsOrthotropicVoigtMatrix (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
  rw [← orthotropicBlockMatrix_one]; exact isOrthotropicVoigtMatrix_orthotropicBlockMatrix 1 1 1 1

/-- Non-tautology witness: a `6 × 6` matrix with normal-shear coupling `(0, 3)` is not
orthotropic. -/
theorem exists_not_isOrthotropicVoigtMatrix :
    ∃ M : Matrix (Fin 6) (Fin 6) ℝ, ¬ IsOrthotropicVoigtMatrix M := by
  refine ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 3 then 1 else 0, fun h ↦ ?_⟩
  have h03 := h 0 3 (Or.inl ⟨by decide, by decide⟩); norm_num at h03

/-- Non-vacuity witness: the `3 × 3` identity matrix satisfies Sylvester's criterion. -/
theorem isSylvesterPosDef3_one : IsSylvesterPosDef3 (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  refine ⟨isSymm_one, ?_, ?_, ?_⟩ <;> norm_num

/-- Sharpness witness: `diag(1, 1, -1)` is symmetric with positive first two leading principal
minors but negative determinant, hence fails `IsSylvesterPosDef3` and `Matrix.PosDef`. -/
theorem exists_not_isSylvesterPosDef3_of_det_neg :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A.IsSymm ∧ 0 < A 0 0 ∧ 0 < A 0 0 * A 1 1 - A 0 1 * A 1 0 ∧
        ¬ IsSylvesterPosDef3 A ∧ ¬ A.PosDef := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, -1]
  have hdet : A.det = -1 := by simp [A, Matrix.det_diagonal, Fin.prod_univ_three]
  have hnotSyl : ¬ IsSylvesterPosDef3 A := fun h ↦ by linarith [h.2.2.2, hdet]
  refine ⟨A, Matrix.isSymm_diagonal _, by simp [A], by simp [A], hnotSyl,
    fun hpos ↦ hnotSyl (posDef_iff_isSylvesterPosDef3.mp hpos)⟩

/-- Non-vacuity witness: an anisotropic orthotropic material with distinct Young's and shear
moduli satisfying compatibility and positive-definite compliance. -/
theorem exists_orthotropicModuli_compatible_posDef :
    ∃ m : OrthotropicModuli, m.SatisfiesCompatibility ∧ m.complianceMatrix.PosDef := by
  let m : OrthotropicModuli :=
    { eR := 2, eTheta := 4, eZ := 6, gThetaZ := 1, gRZ := 2, gRTheta := 3,
      muRTheta := 1 / 4, muThetaR := 1 / 2, muRZ := 1 / 6, muZR := 1 / 2,
      muThetaZ := 1 / 3, muZTheta := 1 / 2 }
  have hcompat : m.SatisfiesCompatibility := by
    simp [OrthotropicModuli.satisfiesCompatibility_iff, m]; norm_num
  have hdet : 0 < m.normalComplianceBlock.det := by
    rw [← OrthotropicModuli.normalComplianceDet_def,
      OrthotropicModuli.normalComplianceDet_eq m (by norm_num [m]) (by norm_num [m])
        (by norm_num [m])]
    norm_num [m]
  have hA : m.normalComplianceBlock.PosDef := by
    refine posDef_iff_isSylvesterPosDef3.mpr
      ⟨(OrthotropicModuli.normalComplianceBlock_isSymm_iff m).mpr hcompat, ?_, ?_, hdet⟩ <;>
      norm_num [OrthotropicModuli.normalComplianceBlock_def, m]
  refine ⟨m, hcompat, ?_⟩
  rw [OrthotropicModuli.complianceMatrix_def, posDef_orthotropicBlockMatrix_iff]
  exact ⟨hA, by norm_num [m], by norm_num [m], by norm_num [m]⟩

/-- Non-tautology witness: violating `muRTheta / eR = muThetaR / eTheta` breaks orthotropic
compatibility and symmetry of the compliance block. -/
theorem exists_not_satisfiesCompatibility :
    ∃ m : OrthotropicModuli, ¬ m.SatisfiesCompatibility ∧ ¬ m.normalComplianceBlock.IsSymm := by
  let m : OrthotropicModuli :=
    { eR := 1, eTheta := 1, eZ := 1, gThetaZ := 1, gRZ := 1, gRTheta := 1,
      muRTheta := 1 / 4, muThetaR := 1 / 2, muRZ := 0, muZR := 0, muThetaZ := 0, muZTheta := 0 }
  have hnot : ¬ m.SatisfiesCompatibility := by
    simp [OrthotropicModuli.satisfiesCompatibility_iff, m]
  exact ⟨m, hnot, fun h ↦ hnot ((OrthotropicModuli.normalComplianceBlock_isSymm_iff m).mp h)⟩

end Witnesses

end Elasticity
