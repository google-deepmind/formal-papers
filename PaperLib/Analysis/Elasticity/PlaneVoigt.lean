module

public import Mathlib.Analysis.Matrix.PosDef

/-!
# Two-Dimensional Voigt Elasticity, Frame Rotations, and Plane-Stress Isotropy

Two-dimensional Voigt representation of symmetric `2 × 2` stress and strain tensors in planar
linear elasticity, exact Reuter conjugation and transpose-negation duality between the stress and
engineering-strain rotation matrices $T_\sigma(\theta)$ and $T_\varepsilon(\theta)$, stiffness and
compliance frame-rotation actions preserving symmetry, positive (semi)definiteness, and
determinant, orthotropic Voigt positive (semi)definiteness criteria, exact rotational-invariance
characterizations of orthotropic stiffness and compliance tensors, and isotropic plane-stress
elasticity tensors with non-vacuity and sharpness witnesses.

## Main declarations

- `Elasticity.SymmMatrix2`, `Elasticity.mem_symmMatrix2_iff`, `Elasticity.voigtStress2`,
  `Elasticity.voigtStrain2`, `Elasticity.ofVoigtStress2`, `Elasticity.ofVoigtStrain2`,
  `Elasticity.voigtStress2LinearEquiv`, `Elasticity.voigtStrain2LinearEquiv`,
  `Elasticity.frobenius_inner_eq_voigt2_dotProduct`.
- `Elasticity.rot2D`, `Elasticity.rot2D_zero`, `Elasticity.rot2D_mul`,
  `Elasticity.rot2D_transpose`, `Elasticity.rot2D_mul_transpose`,
  `Elasticity.rot2D_transpose_mul`, `Elasticity.det_rot2D`.
- `Elasticity.reuterMatrix2D`, `Elasticity.reuterMatrix2DInv`,
  `Elasticity.reuterMatrix2D_mul_inv`, `Elasticity.reuterMatrix2DInv_mul`,
  `Elasticity.voigtStressRot2D`, `Elasticity.voigtStrainRot2D`,
  `Elasticity.voigtStrainRot2D_eq_reuter_conj`,
  `Elasticity.voigtStrainRot2D_eq_transpose_neg`,
  `Elasticity.voigtStressRot2D_eq_transpose_neg`,
  `Elasticity.voigtStressRot2D_mul`, `Elasticity.voigtStrainRot2D_mul`,
  `Elasticity.det_voigtStressRot2D`, `Elasticity.det_voigtStrainRot2D`,
  `Elasticity.isUnit_voigtStressRot2D`, `Elasticity.isUnit_voigtStrainRot2D`,
  `Elasticity.voigtStress2_rot2D_conj`, `Elasticity.voigtStrain2_rot2D_conj`.
- `Elasticity.rotateStiffness2D`, `Elasticity.rotateCompliance2D`,
  `Elasticity.rotateStiffness2D_eq_stressRot`, `Elasticity.rotateStiffness2D_add`,
  `Elasticity.rotateCompliance2D_add`, `Elasticity.rotateStiffness2D_mul_rotateCompliance2D`,
  and preservation of symmetry, positive semidefiniteness, positive definiteness, and determinant.
- `Elasticity.orthotropicVoigt2D`, `Elasticity.posDef_orthotropicVoigt2D_iff`,
  `Elasticity.posSemidef_orthotropicVoigt2D_iff`,
  `Elasticity.rotateStiffness2D_orthotropicVoigt2D_pi_div_two`,
  `Elasticity.rotateCompliance2D_orthotropicVoigt2D_pi_div_two`,
  `Elasticity.forall_rotateStiffness2D_orthotropicVoigt2D_iff`,
  `Elasticity.forall_rotateCompliance2D_orthotropicVoigt2D_iff`.
- `Elasticity.planeStressStiffness2D`, `Elasticity.planeStressCompliance2D`,
  `Elasticity.planeStressStiffness2D_mul_compliance`,
  `Elasticity.posDef_planeStressStiffness2D_iff`,
  `Elasticity.rotateStiffness2D_planeStressStiffness2D`,
  `Elasticity.rotateCompliance2D_planeStressCompliance2D`,
  and concrete isotropy, anisotropy, and stiffness-vs-compliance rotation sharpness witnesses.
-/

public section

namespace Elasticity

open Matrix

/-! ### Two-Dimensional Voigt Representation of Symmetric Matrices -/

section Voigt2D

/-- The submodule of symmetric `2 × 2` real matrices. -/
def SymmMatrix2 : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) where
  carrier := {A | A.IsSymm}
  zero_mem' := isSymm_zero
  add_mem' hA hB := hA.add hB
  smul_mem' c _ hA := hA.smul c

@[simp, grind =]
theorem mem_symmMatrix2_iff {A : Matrix (Fin 2) (Fin 2) ℝ} : A ∈ SymmMatrix2 ↔ A.IsSymm := Iff.rfl

/-- Extracts the 3-component Voigt stress vector `(σ₀₀, σ₁₁, σ₀₁)` of a `2 × 2` matrix. -/
def voigtStress2 (σ : Matrix (Fin 2) (Fin 2) ℝ) : Fin 3 → ℝ :=
  ![σ 0 0, σ 1 1, σ 0 1]

theorem voigtStress2_def (σ : Matrix (Fin 2) (Fin 2) ℝ) :
    voigtStress2 σ = ![σ 0 0, σ 1 1, σ 0 1] := by rfl

@[simp, grind =] theorem voigtStress2_zero_apply (σ : Matrix (Fin 2) (Fin 2) ℝ) :
    voigtStress2 σ 0 = σ 0 0 := by rfl

@[simp, grind =] theorem voigtStress2_one_apply (σ : Matrix (Fin 2) (Fin 2) ℝ) :
    voigtStress2 σ 1 = σ 1 1 := by rfl

@[simp, grind =] theorem voigtStress2_two_apply (σ : Matrix (Fin 2) (Fin 2) ℝ) :
    voigtStress2 σ 2 = σ 0 1 := by rfl

@[simp, grind =] theorem voigtStress2_zero :
    voigtStress2 (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by ext i; fin_cases i <;> rfl

theorem voigtStress2_add (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    voigtStress2 (A + B) = voigtStress2 A + voigtStress2 B := by ext i; fin_cases i <;> rfl

theorem voigtStress2_smul (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    voigtStress2 (c • A) = c • voigtStress2 A := by ext i; fin_cases i <;> rfl

/-- Extracts the 3-component engineering Voigt strain vector `(ε₀₀, ε₁₁, 2 ε₀₁)` of a
`2 × 2` matrix. -/
def voigtStrain2 (ε : Matrix (Fin 2) (Fin 2) ℝ) : Fin 3 → ℝ :=
  ![ε 0 0, ε 1 1, 2 * ε 0 1]

theorem voigtStrain2_def (ε : Matrix (Fin 2) (Fin 2) ℝ) :
    voigtStrain2 ε = ![ε 0 0, ε 1 1, 2 * ε 0 1] := by rfl

@[simp, grind =] theorem voigtStrain2_zero_apply (ε : Matrix (Fin 2) (Fin 2) ℝ) :
    voigtStrain2 ε 0 = ε 0 0 := by rfl

@[simp, grind =] theorem voigtStrain2_one_apply (ε : Matrix (Fin 2) (Fin 2) ℝ) :
    voigtStrain2 ε 1 = ε 1 1 := by rfl

@[simp, grind =] theorem voigtStrain2_two_apply (ε : Matrix (Fin 2) (Fin 2) ℝ) :
    voigtStrain2 ε 2 = 2 * ε 0 1 := by rfl

@[simp, grind =] theorem voigtStrain2_zero :
    voigtStrain2 (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by ext i; fin_cases i <;> simp

theorem voigtStrain2_add (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    voigtStrain2 (A + B) = voigtStrain2 A + voigtStrain2 B := by
  ext i; fin_cases i <;> simp [voigtStrain2_def, mul_add]

theorem voigtStrain2_smul (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    voigtStrain2 (c • A) = c • voigtStrain2 A := by
  ext i; fin_cases i <;> simp [voigtStrain2_def]; ring

/-- Reconstructs a symmetric `2 × 2` stress matrix from its 3-component Voigt vector. -/
def ofVoigtStress2 (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![v 0, v 2], ![v 2, v 1]]

theorem ofVoigtStress2_def (v : Fin 3 → ℝ) :
    ofVoigtStress2 v = Matrix.of ![![v 0, v 2], ![v 2, v 1]] := by rfl

@[simp, grind =] theorem ofVoigtStress2_apply_00 (v : Fin 3 → ℝ) :
    ofVoigtStress2 v 0 0 = v 0 := by rfl

@[simp, grind =] theorem ofVoigtStress2_apply_01 (v : Fin 3 → ℝ) :
    ofVoigtStress2 v 0 1 = v 2 := by rfl

@[simp, grind =] theorem ofVoigtStress2_apply_10 (v : Fin 3 → ℝ) :
    ofVoigtStress2 v 1 0 = v 2 := by rfl

@[simp, grind =] theorem ofVoigtStress2_apply_11 (v : Fin 3 → ℝ) :
    ofVoigtStress2 v 1 1 = v 1 := by rfl

/-- Every matrix reconstructed by `ofVoigtStress2` is symmetric. -/
theorem isSymm_ofVoigtStress2 (v : Fin 3 → ℝ) : (ofVoigtStress2 v).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Reconstructs a symmetric `2 × 2` strain matrix from its 3-component engineering Voigt vector. -/
noncomputable def ofVoigtStrain2 (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![v 0, v 2 / 2], ![v 2 / 2, v 1]]

theorem ofVoigtStrain2_def (v : Fin 3 → ℝ) :
    ofVoigtStrain2 v = Matrix.of ![![v 0, v 2 / 2], ![v 2 / 2, v 1]] := by rfl

@[simp, grind =] theorem ofVoigtStrain2_apply_00 (v : Fin 3 → ℝ) :
    ofVoigtStrain2 v 0 0 = v 0 := by rfl

@[simp, grind =] theorem ofVoigtStrain2_apply_01 (v : Fin 3 → ℝ) :
    ofVoigtStrain2 v 0 1 = v 2 / 2 := by rfl

@[simp, grind =] theorem ofVoigtStrain2_apply_10 (v : Fin 3 → ℝ) :
    ofVoigtStrain2 v 1 0 = v 2 / 2 := by rfl

@[simp, grind =] theorem ofVoigtStrain2_apply_11 (v : Fin 3 → ℝ) :
    ofVoigtStrain2 v 1 1 = v 1 := by rfl

/-- Every matrix reconstructed by `ofVoigtStrain2` is symmetric. -/
theorem isSymm_ofVoigtStrain2 (v : Fin 3 → ℝ) : (ofVoigtStrain2 v).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp, grind =] theorem voigtStress2_ofVoigtStress2 (v : Fin 3 → ℝ) :
    voigtStress2 (ofVoigtStress2 v) = v := by ext i; fin_cases i <;> rfl

@[simp, grind =] theorem ofVoigtStress2_voigtStress2 {σ : Matrix (Fin 2) (Fin 2) ℝ}
    (hσ : σ.IsSymm) : ofVoigtStress2 (voigtStress2 σ) = σ := by
  ext i j; fin_cases i <;> fin_cases j <;> first | rfl | exact (hσ.apply 0 1).symm

@[simp, grind =] theorem voigtStrain2_ofVoigtStrain2 (v : Fin 3 → ℝ) :
    voigtStrain2 (ofVoigtStrain2 v) = v := by
  ext i; fin_cases i
  · rfl
  · rfl
  · change 2 * (v 2 / 2) = v 2; ring

@[simp, grind =] theorem ofVoigtStrain2_voigtStrain2 {ε : Matrix (Fin 2) (Fin 2) ℝ}
    (hε : ε.IsSymm) : ofVoigtStrain2 (voigtStrain2 ε) = ε := by
  ext i j; fin_cases i <;> fin_cases j
  · rfl
  · change 2 * ε 0 1 / 2 = ε 0 1; ring
  · change 2 * ε 0 1 / 2 = ε 1 0; rw [← hε.apply 0 1]; ring
  · rfl

/-- Linear isomorphism between symmetric `2 × 2` real matrices and stress Voigt vectors
`Fin 3 → ℝ`. -/
def voigtStress2LinearEquiv : SymmMatrix2 ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun σ := voigtStress2 σ.val
  map_add' A B := voigtStress2_add A.val B.val
  map_smul' c A := voigtStress2_smul c A.val
  invFun v := ⟨ofVoigtStress2 v, isSymm_ofVoigtStress2 v⟩
  left_inv σ := Subtype.ext (ofVoigtStress2_voigtStress2 σ.property)
  right_inv v := voigtStress2_ofVoigtStress2 v

@[simp, grind =] theorem voigtStress2LinearEquiv_apply (σ : SymmMatrix2) :
    voigtStress2LinearEquiv σ = voigtStress2 σ.val := by rfl

@[simp, grind =] theorem voigtStress2LinearEquiv_symm_apply (v : Fin 3 → ℝ) :
    (voigtStress2LinearEquiv.symm v : Matrix (Fin 2) (Fin 2) ℝ) = ofVoigtStress2 v := by rfl

/-- Linear isomorphism between symmetric `2 × 2` real matrices and engineering-strain Voigt vectors
`Fin 3 → ℝ`. -/
noncomputable def voigtStrain2LinearEquiv : SymmMatrix2 ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun ε := voigtStrain2 ε.val
  map_add' A B := voigtStrain2_add A.val B.val
  map_smul' c A := voigtStrain2_smul c A.val
  invFun v := ⟨ofVoigtStrain2 v, isSymm_ofVoigtStrain2 v⟩
  left_inv ε := Subtype.ext (ofVoigtStrain2_voigtStrain2 ε.property)
  right_inv v := voigtStrain2_ofVoigtStrain2 v

@[simp, grind =] theorem voigtStrain2LinearEquiv_apply (ε : SymmMatrix2) :
    voigtStrain2LinearEquiv ε = voigtStrain2 ε.val := by rfl

@[simp, grind =] theorem voigtStrain2LinearEquiv_symm_apply (v : Fin 3 → ℝ) :
    (voigtStrain2LinearEquiv.symm v : Matrix (Fin 2) (Fin 2) ℝ) = ofVoigtStrain2 v := by rfl

/-- Exact work / Frobenius inner-product identity in 2D Voigt coordinates: for symmetric
`2 × 2` matrices `σ` and `ε`, `∑ i, ∑ j, σ i j * ε i j = voigtStress2 σ ⬝ᵥ voigtStrain2 ε`. -/
theorem frobenius_inner_eq_voigt2_dotProduct {σ ε : Matrix (Fin 2) (Fin 2) ℝ} (hσ : σ.IsSymm)
    (hε : ε.IsSymm) :
    ∑ i : Fin 2, ∑ j : Fin 2, σ i j * ε i j = dotProduct (voigtStress2 σ) (voigtStrain2 ε) := by
  simp only [Fin.sum_univ_two, dotProduct, Fin.sum_univ_three, voigtStress2_zero_apply,
    voigtStress2_one_apply, voigtStress2_two_apply, voigtStrain2_zero_apply,
    voigtStrain2_one_apply, voigtStrain2_two_apply]
  rw [hσ.apply 0 1, hε.apply 0 1]
  ring

end Voigt2D

/-! ### Planar Rotation, Reuter's Matrix, and 2D Voigt Transformation Matrices -/

section Rotations2D

/-- Planar coordinate-frame rotation matrix `R(θ) = [[cos θ, sin θ], [-sin θ, cos θ]]` transforming
reference coordinates into a frame rotated counterclockwise by `θ`. -/
noncomputable def rot2D (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, Real.sin θ], ![-Real.sin θ, Real.cos θ]]

theorem rot2D_def (θ : ℝ) :
    rot2D θ = Matrix.of ![![Real.cos θ, Real.sin θ], ![-Real.sin θ, Real.cos θ]] := by rfl

@[simp, grind =] theorem rot2D_apply_00 (θ : ℝ) : rot2D θ 0 0 = Real.cos θ := by rfl

@[simp, grind =] theorem rot2D_apply_01 (θ : ℝ) : rot2D θ 0 1 = Real.sin θ := by rfl

@[simp, grind =] theorem rot2D_apply_10 (θ : ℝ) : rot2D θ 1 0 = -Real.sin θ := by rfl

@[simp, grind =] theorem rot2D_apply_11 (θ : ℝ) : rot2D θ 1 1 = Real.cos θ := by rfl

@[simp, grind =] theorem rot2D_zero : rot2D 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Homomorphism law `R(θ₁) R(θ₂) = R(θ₁ + θ₂)` for planar frame rotations. -/
theorem rot2D_mul (θ₁ θ₂ : ℝ) : rot2D θ₁ * rot2D θ₂ = rot2D (θ₁ + θ₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two]
  · change Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * (-Real.sin θ₂) = Real.cos (θ₁ + θ₂)
    rw [Real.cos_add]; ring
  · change Real.cos θ₁ * Real.sin θ₂ + Real.sin θ₁ * Real.cos θ₂ = Real.sin (θ₁ + θ₂)
    rw [Real.sin_add]; ring
  · change (-Real.sin θ₁) * Real.cos θ₂ + Real.cos θ₁ * (-Real.sin θ₂) = -Real.sin (θ₁ + θ₂)
    rw [Real.sin_add]; ring
  · change (-Real.sin θ₁) * Real.sin θ₂ + Real.cos θ₁ * Real.cos θ₂ = Real.cos (θ₁ + θ₂)
    rw [Real.cos_add]; ring

/-- Transpose-negation identity `R(θ)ᵀ = R(-θ)` for planar frame rotations. -/
theorem rot2D_transpose (θ : ℝ) : (rot2D θ)ᵀ = rot2D (-θ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot2D_def]

/-- Right orthogonality `R(θ) R(θ)ᵀ = 1`. -/
theorem rot2D_mul_transpose (θ : ℝ) : rot2D θ * (rot2D θ)ᵀ = 1 := by
  rw [rot2D_transpose, rot2D_mul, add_neg_cancel, rot2D_zero]

/-- Left orthogonality `R(θ)ᵀ R(θ) = 1`. -/
theorem rot2D_transpose_mul (θ : ℝ) : (rot2D θ)ᵀ * rot2D θ = 1 := by
  rw [rot2D_transpose, rot2D_mul, neg_add_cancel, rot2D_zero]

/-- Proper rotation property `det R(θ) = 1`. -/
theorem det_rot2D (θ : ℝ) : (rot2D θ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [rot2D_apply_00, rot2D_apply_01, rot2D_apply_10, rot2D_apply_11]
  linarith [Real.cos_sq_add_sin_sq θ]

/-- Reuter's diagonal weight matrix `diag(1, 1, 2)` converting 2D tensor shear Voigt components
to engineering shear Voigt components. -/
def reuterMatrix2D : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, 1, 2]

theorem reuterMatrix2D_def : reuterMatrix2D = Matrix.diagonal ![1, 1, 2] := by rfl

/-- Inverse Reuter matrix `diag(1, 1, 1/2)`. -/
noncomputable def reuterMatrix2DInv : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, 1, (2 : ℝ)⁻¹]

theorem reuterMatrix2DInv_def : reuterMatrix2DInv = Matrix.diagonal ![1, 1, (2 : ℝ)⁻¹] := by rfl

/-- Right inverse identity `reuterMatrix2D * reuterMatrix2DInv = 1`. -/
theorem reuterMatrix2D_mul_inv : reuterMatrix2D * reuterMatrix2DInv = 1 := by
  rw [reuterMatrix2D_def, reuterMatrix2DInv_def, Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Left inverse identity `reuterMatrix2DInv * reuterMatrix2D = 1`. -/
theorem reuterMatrix2DInv_mul : reuterMatrix2DInv * reuterMatrix2D = 1 := by
  rw [reuterMatrix2D_def, reuterMatrix2DInv_def, Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Reuter's matrix maps the stress Voigt vector to the engineering-strain Voigt vector on every
`2 × 2` matrix. -/
theorem reuterMatrix2D_mulVec_voigtStress2 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    reuterMatrix2D *ᵥ voigtStress2 A = voigtStrain2 A := by
  ext i; fin_cases i <;>
    simp [reuterMatrix2D_def, Matrix.mulVec_diagonal]

/-- The inverse Reuter matrix maps the engineering-strain Voigt vector back to the stress Voigt
vector on every `2 × 2` matrix. -/
theorem reuterMatrix2DInv_mulVec_voigtStrain2 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    reuterMatrix2DInv *ᵥ voigtStrain2 A = voigtStress2 A := by
  ext i; fin_cases i <;>
    simp [reuterMatrix2DInv_def, Matrix.mulVec_diagonal]

/-- The `3 × 3` 2D Voigt stress transformation matrix $T_\sigma(\theta)$ mapping global Voigt
stress vectors to frame-rotated Voigt stress vectors under `rot2D θ`. -/
noncomputable def voigtStressRot2D (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![Real.cos θ ^ 2, Real.sin θ ^ 2, 2 * Real.sin θ * Real.cos θ],
      ![Real.sin θ ^ 2, Real.cos θ ^ 2, -(2 * Real.sin θ * Real.cos θ)],
      ![-(Real.sin θ * Real.cos θ), Real.sin θ * Real.cos θ, Real.cos θ ^ 2 - Real.sin θ ^ 2]]

theorem voigtStressRot2D_def (θ : ℝ) :
    voigtStressRot2D θ =
      Matrix.of
        ![![Real.cos θ ^ 2, Real.sin θ ^ 2, 2 * Real.sin θ * Real.cos θ],
          ![Real.sin θ ^ 2, Real.cos θ ^ 2, -(2 * Real.sin θ * Real.cos θ)],
          ![-(Real.sin θ * Real.cos θ), Real.sin θ * Real.cos θ,
            Real.cos θ ^ 2 - Real.sin θ ^ 2]] := by rfl

/-- The `3 × 3` 2D Voigt engineering-strain transformation matrix $T_\varepsilon(\theta)$ mapping
global engineering-strain Voigt vectors to frame-rotated engineering-strain Voigt vectors under
`rot2D θ`. -/
noncomputable def voigtStrainRot2D (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![Real.cos θ ^ 2, Real.sin θ ^ 2, Real.sin θ * Real.cos θ],
      ![Real.sin θ ^ 2, Real.cos θ ^ 2, -(Real.sin θ * Real.cos θ)],
      ![-(2 * Real.sin θ * Real.cos θ), 2 * Real.sin θ * Real.cos θ,
        Real.cos θ ^ 2 - Real.sin θ ^ 2]]

theorem voigtStrainRot2D_def (θ : ℝ) :
    voigtStrainRot2D θ =
      Matrix.of
        ![![Real.cos θ ^ 2, Real.sin θ ^ 2, Real.sin θ * Real.cos θ],
          ![Real.sin θ ^ 2, Real.cos θ ^ 2, -(Real.sin θ * Real.cos θ)],
          ![-(2 * Real.sin θ * Real.cos θ), 2 * Real.sin θ * Real.cos θ,
            Real.cos θ ^ 2 - Real.sin θ ^ 2]] := by rfl

/-- Exact Reuter conjugation relating the strain and stress Voigt rotation matrices:
`T_ε(θ) = R * T_σ(θ) * R⁻¹`. -/
theorem voigtStrainRot2D_eq_reuter_conj (θ : ℝ) :
    voigtStrainRot2D θ = reuterMatrix2D * voigtStressRot2D θ * reuterMatrix2DInv := by
  ext i j
  rw [Matrix.mul_assoc, reuterMatrix2D_def, reuterMatrix2DInv_def, Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    simp [voigtStrainRot2D_def, voigtStressRot2D_def] <;> ring

/-- Exact transpose-negation duality `T_ε(θ) = T_σ(-θ)ᵀ`. -/
theorem voigtStrainRot2D_eq_transpose_neg (θ : ℝ) :
    voigtStrainRot2D θ = (voigtStressRot2D (-θ))ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [voigtStrainRot2D_def, voigtStressRot2D_def]

/-- Exact transpose-negation duality `T_σ(θ) = T_ε(-θ)ᵀ`. -/
theorem voigtStressRot2D_eq_transpose_neg (θ : ℝ) :
    voigtStressRot2D θ = (voigtStrainRot2D (-θ))ᵀ := by
  rw [voigtStrainRot2D_eq_transpose_neg, neg_neg, Matrix.transpose_transpose]

@[simp, grind =] theorem voigtStressRot2D_zero : voigtStressRot2D 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [voigtStressRot2D_def]

@[simp, grind =] theorem voigtStrainRot2D_zero : voigtStrainRot2D 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [voigtStrainRot2D_def]

/-- `π`-periodicity of the 2D Voigt stress rotation matrix. -/
theorem voigtStressRot2D_add_pi (θ : ℝ) : voigtStressRot2D (θ + Real.pi) = voigtStressRot2D θ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [voigtStressRot2D_def, Real.cos_add_pi, Real.sin_add_pi]

/-- `π`-periodicity of the 2D Voigt engineering-strain rotation matrix. -/
theorem voigtStrainRot2D_add_pi (θ : ℝ) : voigtStrainRot2D (θ + Real.pi) = voigtStrainRot2D θ := by
  rw [voigtStrainRot2D_eq_reuter_conj, voigtStressRot2D_add_pi, ← voigtStrainRot2D_eq_reuter_conj]

/-- Exact equivariance of `voigtStress2` under planar orthogonal conjugation `R(θ) σ R(θ)ᵀ`. -/
theorem voigtStress2_rot2D_conj {σ : Matrix (Fin 2) (Fin 2) ℝ} (hσ : σ.IsSymm) (θ : ℝ) :
    voigtStress2 (rot2D θ * σ * (rot2D θ)ᵀ) = (voigtStressRot2D θ).mulVec (voigtStress2 σ) := by
  have h10 : σ 1 0 = σ 0 1 := hσ.apply 0 1
  ext i
  fin_cases i <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · change (rot2D θ * σ * (rot2D θ)ᵀ) 0 0 =
        Real.cos θ ^ 2 * σ 0 0 + Real.sin θ ^ 2 * σ 1 1 + 2 * Real.sin θ * Real.cos θ * σ 0 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, rot2D_apply_00,
      rot2D_apply_01, h10]
    ring
  · change (rot2D θ * σ * (rot2D θ)ᵀ) 1 1 =
        Real.sin θ ^ 2 * σ 0 0 + Real.cos θ ^ 2 * σ 1 1 + -(2 * Real.sin θ * Real.cos θ) * σ 0 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, rot2D_apply_10,
      rot2D_apply_11, h10]
    ring
  · change (rot2D θ * σ * (rot2D θ)ᵀ) 0 1 =
        -(Real.sin θ * Real.cos θ) * σ 0 0 + Real.sin θ * Real.cos θ * σ 1 1 +
          (Real.cos θ ^ 2 - Real.sin θ ^ 2) * σ 0 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, rot2D_apply_00,
      rot2D_apply_01, rot2D_apply_10, rot2D_apply_11, h10]
    ring

/-- Exact equivariance of `voigtStrain2` under planar orthogonal conjugation `R(θ) ε R(θ)ᵀ`. -/
theorem voigtStrain2_rot2D_conj {ε : Matrix (Fin 2) (Fin 2) ℝ} (hε : ε.IsSymm) (θ : ℝ) :
    voigtStrain2 (rot2D θ * ε * (rot2D θ)ᵀ) = (voigtStrainRot2D θ).mulVec (voigtStrain2 ε) := by
  rw [← reuterMatrix2D_mulVec_voigtStress2, voigtStress2_rot2D_conj hε,
    ← reuterMatrix2DInv_mulVec_voigtStrain2 ε, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← voigtStrainRot2D_eq_reuter_conj]

/-- Group multiplication law `T_σ(θ₁) T_σ(θ₂) = T_σ(θ₁ + θ₂)` for 2D Voigt stress rotations. -/
theorem voigtStressRot2D_mul (θ₁ θ₂ : ℝ) :
    voigtStressRot2D θ₁ * voigtStressRot2D θ₂ = voigtStressRot2D (θ₁ + θ₂) := by
  apply Matrix.ext_of_mulVec_single
  intro k
  set v : Fin 3 → ℝ := Pi.single k 1
  have hv : voigtStress2 (ofVoigtStress2 v) = v := voigtStress2_ofVoigtStress2 v
  have hsym1 : (ofVoigtStress2 v).IsSymm := isSymm_ofVoigtStress2 v
  have hsym2 : (rot2D θ₂ * ofVoigtStress2 v * (rot2D θ₂)ᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hsym1.eq, Matrix.mul_assoc]
  rw [← Matrix.mulVec_mulVec, ← hv, ← voigtStress2_rot2D_conj hsym1 θ₂,
    ← voigtStress2_rot2D_conj hsym2 θ₁]
  have hconj :
      rot2D θ₁ * (rot2D θ₂ * ofVoigtStress2 v * (rot2D θ₂)ᵀ) * (rot2D θ₁)ᵀ =
        rot2D (θ₁ + θ₂) * ofVoigtStress2 v * (rot2D (θ₁ + θ₂))ᵀ := by
    rw [← rot2D_mul, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [hconj, voigtStress2_rot2D_conj hsym1 (θ₁ + θ₂)]

/-- Group multiplication law `T_ε(θ₁) T_ε(θ₂) = T_ε(θ₁ + θ₂)` for 2D Voigt strain rotations. -/
theorem voigtStrainRot2D_mul (θ₁ θ₂ : ℝ) :
    voigtStrainRot2D θ₁ * voigtStrainRot2D θ₂ = voigtStrainRot2D (θ₁ + θ₂) := by
  rw [voigtStrainRot2D_eq_reuter_conj θ₁, voigtStrainRot2D_eq_reuter_conj θ₂,
    voigtStrainRot2D_eq_reuter_conj (θ₁ + θ₂)]
  calc
    reuterMatrix2D * voigtStressRot2D θ₁ * reuterMatrix2DInv *
        (reuterMatrix2D * voigtStressRot2D θ₂ * reuterMatrix2DInv)
      = reuterMatrix2D * voigtStressRot2D θ₁ * (reuterMatrix2DInv * reuterMatrix2D) *
          voigtStressRot2D θ₂ * reuterMatrix2DInv := by simp only [Matrix.mul_assoc]
    _ = reuterMatrix2D * (voigtStressRot2D θ₁ * voigtStressRot2D θ₂) * reuterMatrix2DInv := by
          rw [reuterMatrix2DInv_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = reuterMatrix2D * voigtStressRot2D (θ₁ + θ₂) * reuterMatrix2DInv := by
          rw [voigtStressRot2D_mul]

/-- Right inverse law `T_σ(θ) T_σ(-θ) = 1`. -/
theorem voigtStressRot2D_mul_neg (θ : ℝ) : voigtStressRot2D θ * voigtStressRot2D (-θ) = 1 := by
  rw [voigtStressRot2D_mul, add_neg_cancel, voigtStressRot2D_zero]

/-- Left inverse law `T_σ(-θ) T_σ(θ) = 1`. -/
theorem voigtStressRot2D_neg_mul (θ : ℝ) : voigtStressRot2D (-θ) * voigtStressRot2D θ = 1 := by
  rw [voigtStressRot2D_mul, neg_add_cancel, voigtStressRot2D_zero]

/-- Right inverse law `T_ε(θ) T_ε(-θ) = 1`. -/
theorem voigtStrainRot2D_mul_neg (θ : ℝ) : voigtStrainRot2D θ * voigtStrainRot2D (-θ) = 1 := by
  rw [voigtStrainRot2D_mul, add_neg_cancel, voigtStrainRot2D_zero]

/-- Left inverse law `T_ε(-θ) T_ε(θ) = 1`. -/
theorem voigtStrainRot2D_neg_mul (θ : ℝ) : voigtStrainRot2D (-θ) * voigtStrainRot2D θ = 1 := by
  rw [voigtStrainRot2D_mul, neg_add_cancel, voigtStrainRot2D_zero]

/-- Invertibility of the 2D Voigt stress rotation matrix. -/
theorem isUnit_voigtStressRot2D (θ : ℝ) : IsUnit (voigtStressRot2D θ) :=
  ⟨⟨voigtStressRot2D θ, voigtStressRot2D (-θ), voigtStressRot2D_mul_neg θ,
    voigtStressRot2D_neg_mul θ⟩, rfl⟩

/-- Invertibility of the 2D Voigt engineering-strain rotation matrix. -/
theorem isUnit_voigtStrainRot2D (θ : ℝ) : IsUnit (voigtStrainRot2D θ) :=
  ⟨⟨voigtStrainRot2D θ, voigtStrainRot2D (-θ), voigtStrainRot2D_mul_neg θ,
    voigtStrainRot2D_neg_mul θ⟩, rfl⟩

/-- Unimodularity `det T_σ(θ) = 1` of the 2D Voigt stress rotation matrix. -/
theorem det_voigtStressRot2D (θ : ℝ) : (voigtStressRot2D θ).det = 1 := by
  rw [Matrix.det_fin_three]
  simp only [voigtStressRot2D_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Fin.isValue]
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  calc
    Real.cos θ ^ 2 * Real.cos θ ^ 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2) -
        Real.cos θ ^ 2 * -(2 * Real.sin θ * Real.cos θ) * (Real.sin θ * Real.cos θ) -
        Real.sin θ ^ 2 * Real.sin θ ^ 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2) +
        Real.sin θ ^ 2 * -(2 * Real.sin θ * Real.cos θ) * -(Real.sin θ * Real.cos θ) +
        2 * Real.sin θ * Real.cos θ * Real.sin θ ^ 2 * (Real.sin θ * Real.cos θ) -
        2 * Real.sin θ * Real.cos θ * Real.cos θ ^ 2 * -(Real.sin θ * Real.cos θ)
      = (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 3 := by ring
    _ = 1 := by rw [hsc]; norm_num

/-- Unimodularity `det T_ε(θ) = 1` of the 2D Voigt engineering-strain rotation matrix. -/
theorem det_voigtStrainRot2D (θ : ℝ) : (voigtStrainRot2D θ).det = 1 := by
  rw [voigtStrainRot2D_eq_transpose_neg, Matrix.det_transpose, det_voigtStressRot2D]

end Rotations2D

/-! ### Stiffness and Compliance Rotation Actions -/

section StiffnessComplianceRotation

/-- Rotated 2D Voigt stiffness matrix `T_ε(θ)ᵀ C T_ε(θ)` under an in-plane frame rotation by `θ`. -/
noncomputable def rotateStiffness2D (C : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (voigtStrainRot2D θ)ᵀ * C * voigtStrainRot2D θ

theorem rotateStiffness2D_def (C : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ) :
    rotateStiffness2D C θ = (voigtStrainRot2D θ)ᵀ * C * voigtStrainRot2D θ := by rfl

/-- Rotated 2D Voigt compliance matrix `T_σ(θ)ᵀ S T_σ(θ)` under an in-plane frame rotation by
`θ`. -/
noncomputable def rotateCompliance2D (S : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (voigtStressRot2D θ)ᵀ * S * voigtStressRot2D θ

theorem rotateCompliance2D_def (S : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ) :
    rotateCompliance2D S θ = (voigtStressRot2D θ)ᵀ * S * voigtStressRot2D θ := by rfl

/-- Equivalent stress-rotation congruence form `T_σ(-θ) C T_σ(-θ)ᵀ` of `rotateStiffness2D C θ`. -/
theorem rotateStiffness2D_eq_stressRot (C : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ) :
    rotateStiffness2D C θ = voigtStressRot2D (-θ) * C * (voigtStressRot2D (-θ))ᵀ := by
  rw [rotateStiffness2D_def, voigtStrainRot2D_eq_transpose_neg, Matrix.transpose_transpose]

/-- Equivalent strain-rotation congruence form `T_ε(-θ) S T_ε(-θ)ᵀ` of `rotateCompliance2D S θ`. -/
theorem rotateCompliance2D_eq_strainRot (S : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ) :
    rotateCompliance2D S θ = voigtStrainRot2D (-θ) * S * (voigtStrainRot2D (-θ))ᵀ := by
  rw [rotateCompliance2D_def, voigtStressRot2D_eq_transpose_neg, Matrix.transpose_transpose]

@[simp, grind =] theorem rotateStiffness2D_zero (C : Matrix (Fin 3) (Fin 3) ℝ) :
    rotateStiffness2D C 0 = C := by
  simp [rotateStiffness2D_def]

@[simp, grind =] theorem rotateCompliance2D_zero (S : Matrix (Fin 3) (Fin 3) ℝ) :
    rotateCompliance2D S 0 = S := by
  simp [rotateCompliance2D_def]

/-- Action law `rotateStiffness2D (rotateStiffness2D C θ₁) θ₂ = rotateStiffness2D C (θ₁ + θ₂)`. -/
theorem rotateStiffness2D_add (C : Matrix (Fin 3) (Fin 3) ℝ) (θ₁ θ₂ : ℝ) :
    rotateStiffness2D (rotateStiffness2D C θ₁) θ₂ = rotateStiffness2D C (θ₁ + θ₂) := by
  rw [rotateStiffness2D_def, rotateStiffness2D_def, rotateStiffness2D_def,
    ← voigtStrainRot2D_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Action law
`rotateCompliance2D (rotateCompliance2D S θ₁) θ₂ = rotateCompliance2D S (θ₁ + θ₂)`. -/
theorem rotateCompliance2D_add (S : Matrix (Fin 3) (Fin 3) ℝ) (θ₁ θ₂ : ℝ) :
    rotateCompliance2D (rotateCompliance2D S θ₁) θ₂ = rotateCompliance2D S (θ₁ + θ₂) := by
  rw [rotateCompliance2D_def, rotateCompliance2D_def, rotateCompliance2D_def,
    ← voigtStressRot2D_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- `π`-periodicity of `rotateStiffness2D`. -/
theorem rotateStiffness2D_add_pi (C : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ) :
    rotateStiffness2D C (θ + Real.pi) = rotateStiffness2D C θ := by
  rw [rotateStiffness2D_def, voigtStrainRot2D_add_pi, ← rotateStiffness2D_def]

/-- `π`-periodicity of `rotateCompliance2D`. -/
theorem rotateCompliance2D_add_pi (S : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ) :
    rotateCompliance2D S (θ + Real.pi) = rotateCompliance2D S θ := by
  rw [rotateCompliance2D_def, voigtStressRot2D_add_pi, ← rotateCompliance2D_def]

/-- Stiffness rotation preserves matrix symmetry. -/
theorem isSymm_rotateStiffness2D {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : C.IsSymm) (θ : ℝ) :
    (rotateStiffness2D C θ).IsSymm := by
  rw [rotateStiffness2D_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hC.eq, Matrix.mul_assoc]

/-- Compliance rotation preserves matrix symmetry. -/
theorem isSymm_rotateCompliance2D {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.IsSymm) (θ : ℝ) :
    (rotateCompliance2D S θ).IsSymm := by
  rw [rotateCompliance2D_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hS.eq, Matrix.mul_assoc]

/-- Stiffness rotation preserves positive semidefiniteness (as an equivalence). -/
theorem posSemidef_rotateStiffness2D_iff (C : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ) :
    (rotateStiffness2D C θ).PosSemidef ↔ C.PosSemidef := by
  simpa [rotateStiffness2D_def, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
    (isUnit_voigtStrainRot2D θ).posSemidef_star_left_conjugate_iff (x := C)

/-- Compliance rotation preserves positive semidefiniteness (as an equivalence). -/
theorem posSemidef_rotateCompliance2D_iff (S : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ) :
    (rotateCompliance2D S θ).PosSemidef ↔ S.PosSemidef := by
  simpa [rotateCompliance2D_def, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
    (isUnit_voigtStressRot2D θ).posSemidef_star_left_conjugate_iff (x := S)

/-- Stiffness rotation preserves positive definiteness (as an equivalence). -/
theorem posDef_rotateStiffness2D_iff (C : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ) :
    (rotateStiffness2D C θ).PosDef ↔ C.PosDef := by
  simpa [rotateStiffness2D_def, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
    (isUnit_voigtStrainRot2D θ).posDef_star_left_conjugate_iff (x := C)

/-- Compliance rotation preserves positive definiteness (as an equivalence). -/
theorem posDef_rotateCompliance2D_iff (S : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ) :
    (rotateCompliance2D S θ).PosDef ↔ S.PosDef := by
  simpa [rotateCompliance2D_def, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
    (isUnit_voigtStressRot2D θ).posDef_star_left_conjugate_iff (x := S)

/-- Stiffness rotation preserves the determinant. -/
theorem det_rotateStiffness2D (C : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ) :
    (rotateStiffness2D C θ).det = C.det := by
  rw [rotateStiffness2D_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_voigtStrainRot2D, one_mul, mul_one]

/-- Compliance rotation preserves the determinant. -/
theorem det_rotateCompliance2D (S : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ) :
    (rotateCompliance2D S θ).det = S.det := by
  rw [rotateCompliance2D_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_voigtStressRot2D, one_mul, mul_one]

/-- Exact stiffness–compliance duality under frame rotations: if `C * S = 1`, then
`rotateStiffness2D C θ * rotateCompliance2D S θ = 1`. -/
theorem rotateStiffness2D_mul_rotateCompliance2D {C S : Matrix (Fin 3) (Fin 3) ℝ} (hCS : C * S = 1)
    (θ : ℝ) : rotateStiffness2D C θ * rotateCompliance2D S θ = 1 := by
  rw [rotateStiffness2D_eq_stressRot, rotateCompliance2D_def]
  calc
    voigtStressRot2D (-θ) * C * (voigtStressRot2D (-θ))ᵀ *
        ((voigtStressRot2D θ)ᵀ * S * voigtStressRot2D θ)
      = voigtStressRot2D (-θ) * C * ((voigtStressRot2D (-θ))ᵀ * (voigtStressRot2D θ)ᵀ) *
          S * voigtStressRot2D θ := by simp only [Matrix.mul_assoc]
    _ = voigtStressRot2D (-θ) * (C * S) * voigtStressRot2D θ := by
          rw [← Matrix.transpose_mul, voigtStressRot2D_mul_neg, Matrix.transpose_one,
            Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hCS, Matrix.mul_one, voigtStressRot2D_neg_mul]

/-- Reverse-order stiffness–compliance duality under frame rotations: if `S * C = 1`, then
`rotateCompliance2D S θ * rotateStiffness2D C θ = 1`. -/
theorem rotateCompliance2D_mul_rotateStiffness2D {C S : Matrix (Fin 3) (Fin 3) ℝ} (hSC : S * C = 1)
    (θ : ℝ) : rotateCompliance2D S θ * rotateStiffness2D C θ = 1 := by
  rw [rotateCompliance2D_eq_strainRot, rotateStiffness2D_def]
  calc
    voigtStrainRot2D (-θ) * S * (voigtStrainRot2D (-θ))ᵀ *
        ((voigtStrainRot2D θ)ᵀ * C * voigtStrainRot2D θ)
      = voigtStrainRot2D (-θ) * S * ((voigtStrainRot2D (-θ))ᵀ * (voigtStrainRot2D θ)ᵀ) *
          C * voigtStrainRot2D θ := by simp only [Matrix.mul_assoc]
    _ = voigtStrainRot2D (-θ) * (S * C) * voigtStrainRot2D θ := by
          rw [← Matrix.transpose_mul, voigtStrainRot2D_mul_neg, Matrix.transpose_one,
            Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hSC, Matrix.mul_one, voigtStrainRot2D_neg_mul]

end StiffnessComplianceRotation

/-! ### 2D Orthotropic and Plane-Stress Isotropic Elasticity Tensors -/

section OrthotropicAndPlaneStress

/-- Principal-axis 2D orthotropic Voigt matrix `[[c11, c12, 0], [c12, c22, 0], [0, 0, c33]]`. -/
def orthotropicVoigt2D (c11 c22 c12 c33 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![c11, c12, 0], ![c12, c22, 0], ![0, 0, c33]]

theorem orthotropicVoigt2D_def (c11 c22 c12 c33 : ℝ) :
    orthotropicVoigt2D c11 c22 c12 c33 =
      Matrix.of ![![c11, c12, 0], ![c12, c22, 0], ![0, 0, c33]] := by rfl

@[simp, grind =] theorem orthotropicVoigt2D_apply_00 (c11 c22 c12 c33 : ℝ) :
    orthotropicVoigt2D c11 c22 c12 c33 0 0 = c11 := by rfl

@[simp, grind =] theorem orthotropicVoigt2D_apply_01 (c11 c22 c12 c33 : ℝ) :
    orthotropicVoigt2D c11 c22 c12 c33 0 1 = c12 := by rfl

@[simp, grind =] theorem orthotropicVoigt2D_apply_02 (c11 c22 c12 c33 : ℝ) :
    orthotropicVoigt2D c11 c22 c12 c33 0 2 = 0 := by rfl

@[simp, grind =] theorem orthotropicVoigt2D_apply_10 (c11 c22 c12 c33 : ℝ) :
    orthotropicVoigt2D c11 c22 c12 c33 1 0 = c12 := by rfl

@[simp, grind =] theorem orthotropicVoigt2D_apply_11 (c11 c22 c12 c33 : ℝ) :
    orthotropicVoigt2D c11 c22 c12 c33 1 1 = c22 := by rfl

@[simp, grind =] theorem orthotropicVoigt2D_apply_12 (c11 c22 c12 c33 : ℝ) :
    orthotropicVoigt2D c11 c22 c12 c33 1 2 = 0 := by rfl

@[simp, grind =] theorem orthotropicVoigt2D_apply_20 (c11 c22 c12 c33 : ℝ) :
    orthotropicVoigt2D c11 c22 c12 c33 2 0 = 0 := by rfl

@[simp, grind =] theorem orthotropicVoigt2D_apply_21 (c11 c22 c12 c33 : ℝ) :
    orthotropicVoigt2D c11 c22 c12 c33 2 1 = 0 := by rfl

@[simp, grind =] theorem orthotropicVoigt2D_apply_22 (c11 c22 c12 c33 : ℝ) :
    orthotropicVoigt2D c11 c22 c12 c33 2 2 = c33 := by rfl

/-- Every 2D orthotropic Voigt matrix is symmetric. -/
theorem isSymm_orthotropicVoigt2D (c11 c22 c12 c33 : ℝ) :
    (orthotropicVoigt2D c11 c22 c12 c33).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Exact determinant formula `det(orthotropicVoigt2D c11 c22 c12 c33) = (c11 c22 - c12^2) c33`. -/
theorem det_orthotropicVoigt2D (c11 c22 c12 c33 : ℝ) :
    (orthotropicVoigt2D c11 c22 c12 c33).det = (c11 * c22 - c12 ^ 2) * c33 := by
  rw [Matrix.det_fin_three]
  simp only [orthotropicVoigt2D_apply_00, orthotropicVoigt2D_apply_01, orthotropicVoigt2D_apply_02,
    orthotropicVoigt2D_apply_10, orthotropicVoigt2D_apply_11, orthotropicVoigt2D_apply_12,
    orthotropicVoigt2D_apply_20, orthotropicVoigt2D_apply_21, orthotropicVoigt2D_apply_22]
  ring

private lemma orthotropicVoigt2D_quad (c11 c22 c12 c33 : ℝ) (x : Fin 3 → ℝ) :
    star x ⬝ᵥ (orthotropicVoigt2D c11 c22 c12 c33 *ᵥ x) =
      c11 * x 0 ^ 2 + 2 * c12 * x 0 * x 1 + c22 * x 1 ^ 2 + c33 * x 2 ^ 2 := by
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_three, orthotropicVoigt2D_apply_00,
    orthotropicVoigt2D_apply_01, orthotropicVoigt2D_apply_02, orthotropicVoigt2D_apply_10,
    orthotropicVoigt2D_apply_11, orthotropicVoigt2D_apply_12, orthotropicVoigt2D_apply_20,
    orthotropicVoigt2D_apply_21, orthotropicVoigt2D_apply_22]
  ring

/-- Exact positive-definiteness criterion for a 2D orthotropic Voigt matrix. -/
theorem posDef_orthotropicVoigt2D_iff (c11 c22 c12 c33 : ℝ) :
    (orthotropicVoigt2D c11 c22 c12 c33).PosDef ↔
      0 < c11 ∧ 0 < c11 * c22 - c12 ^ 2 ∧ 0 < c33 := by
  constructor
  · intro h
    have hc11 : 0 < c11 := by simpa using h.diag_pos (i := 0)
    have hc33 : 0 < c33 := by simpa using h.diag_pos (i := 2)
    have hdet : 0 < (c11 * c22 - c12 ^ 2) * c33 := by
      rw [← det_orthotropicVoigt2D]; exact h.det_pos
    exact ⟨hc11, pos_of_mul_pos_left hdet hc33.le, hc33⟩
  · rintro ⟨hc11, hΔ, hc33⟩
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_orthotropicVoigt2D c11 c22 c12 c33)) fun x hx ↦ ?_
    rw [orthotropicVoigt2D_quad]
    have hfac :
        c11 * (c11 * x 0 ^ 2 + 2 * c12 * x 0 * x 1 + c22 * x 1 ^ 2 + c33 * x 2 ^ 2) =
          (c11 * x 0 + c12 * x 1) ^ 2 + (c11 * c22 - c12 ^ 2) * x 1 ^ 2 +
            c11 * c33 * x 2 ^ 2 := by ring
    have hpos_rhs :
        0 < (c11 * x 0 + c12 * x 1) ^ 2 + (c11 * c22 - c12 ^ 2) * x 1 ^ 2 +
          c11 * c33 * x 2 ^ 2 := by
      have h1 : 0 ≤ (c11 * x 0 + c12 * x 1) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (c11 * c22 - c12 ^ 2) * x 1 ^ 2 := by positivity
      have h3 : 0 ≤ c11 * c33 * x 2 ^ 2 := by positivity
      by_cases hx2 : x 2 ≠ 0
      · linarith [show 0 < c11 * c33 * x 2 ^ 2 by positivity]
      · push Not at hx2
        by_cases hx1 : x 1 ≠ 0
        · linarith [show 0 < (c11 * c22 - c12 ^ 2) * x 1 ^ 2 by positivity]
        · push Not at hx1
          have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> assumption)
          linarith [show 0 < (c11 * x 0 + c12 * x 1) ^ 2 by
            rw [hx1, mul_zero, add_zero]; positivity]
    nlinarith

/-- Exact positive-semidefiniteness criterion for a 2D orthotropic Voigt matrix. -/
theorem posSemidef_orthotropicVoigt2D_iff (c11 c22 c12 c33 : ℝ) :
    (orthotropicVoigt2D c11 c22 c12 c33).PosSemidef ↔
      0 ≤ c11 ∧ 0 ≤ c22 ∧ 0 ≤ c11 * c22 - c12 ^ 2 ∧ 0 ≤ c33 := by
  constructor
  · intro h
    have hc11 : 0 ≤ c11 := by simpa using h.diag_nonneg (i := 0)
    have hc22 : 0 ≤ c22 := by simpa using h.diag_nonneg (i := 1)
    have hc33 : 0 ≤ c33 := by simpa using h.diag_nonneg (i := 2)
    have hΔ : 0 ≤ c11 * c22 - c12 ^ 2 := by
      have hsub := h.submatrix (Fin.castSucc : Fin 2 → Fin 3)
      have hdet :
          0 ≤ ((orthotropicVoigt2D c11 c22 c12 c33).submatrix Fin.castSucc Fin.castSucc).det :=
        hsub.det_nonneg
      rw [Matrix.det_fin_two] at hdet
      simpa [Matrix.submatrix_apply, pow_two] using hdet
    exact ⟨hc11, hc22, hΔ, hc33⟩
  · rintro ⟨hc11, hc22, hΔ, hc33⟩
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_orthotropicVoigt2D c11 c22 c12 c33)) fun x ↦ ?_
    rw [orthotropicVoigt2D_quad]
    have h3 : 0 ≤ c33 * x 2 ^ 2 := by positivity
    rcases eq_or_lt_of_le hc11 with rfl | hc11_pos
    · have hc12 : c12 = 0 := by nlinarith [sq_nonneg c12]
      subst hc12
      nlinarith [sq_nonneg (x 1)]
    · have hfac :
          c11 * (c11 * x 0 ^ 2 + 2 * c12 * x 0 * x 1 + c22 * x 1 ^ 2 + c33 * x 2 ^ 2) =
            (c11 * x 0 + c12 * x 1) ^ 2 + (c11 * c22 - c12 ^ 2) * x 1 ^ 2 +
              c11 * c33 * x 2 ^ 2 := by ring
      have hnn :
          0 ≤ (c11 * x 0 + c12 * x 1) ^ 2 + (c11 * c22 - c12 ^ 2) * x 1 ^ 2 +
            c11 * c33 * x 2 ^ 2 := by positivity
      nlinarith

/-- Rotating a 2D orthotropic stiffness matrix by `π / 2` swaps the two principal normal moduli
and fixes `c12` and `c33`. -/
theorem rotateStiffness2D_orthotropicVoigt2D_pi_div_two (c11 c22 c12 c33 : ℝ) :
    rotateStiffness2D (orthotropicVoigt2D c11 c22 c12 c33) (Real.pi / 2) =
      orthotropicVoigt2D c22 c11 c12 c33 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotateStiffness2D_def, voigtStrainRot2D_def, orthotropicVoigt2D_def,
      Matrix.mul_apply, Fin.sum_univ_three, Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- Rotating a 2D orthotropic compliance matrix by `π / 2` swaps the two principal normal
compliances and fixes `s12` and `s33`. -/
theorem rotateCompliance2D_orthotropicVoigt2D_pi_div_two (s11 s22 s12 s33 : ℝ) :
    rotateCompliance2D (orthotropicVoigt2D s11 s22 s12 s33) (Real.pi / 2) =
      orthotropicVoigt2D s22 s11 s12 s33 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotateCompliance2D_def, voigtStressRot2D_def, orthotropicVoigt2D_def,
      Matrix.mul_apply, Fin.sum_univ_three, Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma rotateStiffness2D_orthotropicVoigt2D_00 (c11 c22 c12 c33 θ : ℝ) :
    rotateStiffness2D (orthotropicVoigt2D c11 c22 c12 c33) θ 0 0 =
      Real.cos θ ^ 4 * c11 + Real.sin θ ^ 4 * c22 +
        2 * Real.sin θ ^ 2 * Real.cos θ ^ 2 * (c12 + 2 * c33) := by
  simp only [rotateStiffness2D_def, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  change (Real.cos θ ^ 2 * c11 + Real.sin θ ^ 2 * c12 + -(2 * Real.sin θ * Real.cos θ) * 0) *
        Real.cos θ ^ 2 +
      (Real.cos θ ^ 2 * c12 + Real.sin θ ^ 2 * c22 + -(2 * Real.sin θ * Real.cos θ) * 0) *
        Real.sin θ ^ 2 +
      (Real.cos θ ^ 2 * 0 + Real.sin θ ^ 2 * 0 + -(2 * Real.sin θ * Real.cos θ) * c33) *
        -(2 * Real.sin θ * Real.cos θ) = _
  ring

private lemma rotateCompliance2D_orthotropicVoigt2D_00 (s11 s22 s12 s33 θ : ℝ) :
    rotateCompliance2D (orthotropicVoigt2D s11 s22 s12 s33) θ 0 0 =
      Real.cos θ ^ 4 * s11 + Real.sin θ ^ 4 * s22 +
        Real.sin θ ^ 2 * Real.cos θ ^ 2 * (2 * s12 + s33) := by
  simp only [rotateCompliance2D_def, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  change (Real.cos θ ^ 2 * s11 + Real.sin θ ^ 2 * s12 + -(Real.sin θ * Real.cos θ) * 0) *
        Real.cos θ ^ 2 +
      (Real.cos θ ^ 2 * s12 + Real.sin θ ^ 2 * s22 + -(Real.sin θ * Real.cos θ) * 0) *
        Real.sin θ ^ 2 +
      (Real.cos θ ^ 2 * 0 + Real.sin θ ^ 2 * 0 + -(Real.sin θ * Real.cos θ) * s33) *
        -(Real.sin θ * Real.cos θ) = _
  ring

private lemma rotateStiffness2D_orthotropicVoigt2D_pi_div_four_00 (c11 c22 c12 c33 : ℝ) :
    rotateStiffness2D (orthotropicVoigt2D c11 c22 c12 c33) (Real.pi / 4) 0 0 =
      (c11 + c22 + 2 * c12 + 4 * c33) / 4 := by
  rw [rotateStiffness2D_orthotropicVoigt2D_00]
  have hc : Real.cos (Real.pi / 4) ^ 2 = (1 / 2 : ℝ) := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs : Real.sin (Real.pi / 4) ^ 2 = (1 / 2 : ℝ) := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hc4 : Real.cos (Real.pi / 4) ^ 4 = (1 / 4 : ℝ) := by
    rw [show Real.cos (Real.pi / 4) ^ 4 = (Real.cos (Real.pi / 4) ^ 2) ^ 2 by ring, hc]; norm_num
  have hs4 : Real.sin (Real.pi / 4) ^ 4 = (1 / 4 : ℝ) := by
    rw [show Real.sin (Real.pi / 4) ^ 4 = (Real.sin (Real.pi / 4) ^ 2) ^ 2 by ring, hs]; norm_num
  rw [hc4, hs4, hc, hs]; ring

private lemma rotateCompliance2D_orthotropicVoigt2D_pi_div_four_00 (s11 s22 s12 s33 : ℝ) :
    rotateCompliance2D (orthotropicVoigt2D s11 s22 s12 s33) (Real.pi / 4) 0 0 =
      (s11 + s22 + 2 * s12 + s33) / 4 := by
  rw [rotateCompliance2D_orthotropicVoigt2D_00]
  have hc : Real.cos (Real.pi / 4) ^ 2 = (1 / 2 : ℝ) := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs : Real.sin (Real.pi / 4) ^ 2 = (1 / 2 : ℝ) := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hc4 : Real.cos (Real.pi / 4) ^ 4 = (1 / 4 : ℝ) := by
    rw [show Real.cos (Real.pi / 4) ^ 4 = (Real.cos (Real.pi / 4) ^ 2) ^ 2 by ring, hc]; norm_num
  have hs4 : Real.sin (Real.pi / 4) ^ 4 = (1 / 4 : ℝ) := by
    rw [show Real.sin (Real.pi / 4) ^ 4 = (Real.sin (Real.pi / 4) ^ 2) ^ 2 by ring, hs]; norm_num
  rw [hc4, hs4, hc, hs]; ring

/-- Exact rotational-invariance characterization for 2D orthotropic stiffness matrices:
`rotateStiffness2D (orthotropicVoigt2D c11 c22 c12 c33) θ` is independent of `θ` iff
`c11 = c22` and `2 * c33 = c11 - c12`. -/
theorem forall_rotateStiffness2D_orthotropicVoigt2D_iff (c11 c22 c12 c33 : ℝ) :
    (∀ θ, rotateStiffness2D (orthotropicVoigt2D c11 c22 c12 c33) θ =
        orthotropicVoigt2D c11 c22 c12 c33) ↔
      c11 = c22 ∧ 2 * c33 = c11 - c12 := by
  constructor
  · intro h
    have h90 := h (Real.pi / 2)
    rw [rotateStiffness2D_orthotropicVoigt2D_pi_div_two] at h90
    have h12 : c22 = c11 := by simpa using congrFun (congrFun h90 0) 0
    have h45 := congrFun (congrFun (h (Real.pi / 4)) 0) 0
    rw [rotateStiffness2D_orthotropicVoigt2D_pi_div_four_00, orthotropicVoigt2D_apply_00,
      h12] at h45
    exact ⟨h12.symm, by linarith⟩
  · rintro ⟨hc12, hc33⟩ θ
    have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hs33 : c33 = (c11 - c12) / 2 := by linarith
    rw [← hc12, hs33]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [rotateStiffness2D_def, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_three]
    · change (Real.cos θ ^ 2 * c11 + Real.sin θ ^ 2 * c12 + -(2 * Real.sin θ * Real.cos θ) * 0) *
            Real.cos θ ^ 2 +
          (Real.cos θ ^ 2 * c12 + Real.sin θ ^ 2 * c11 + -(2 * Real.sin θ * Real.cos θ) * 0) *
            Real.sin θ ^ 2 +
          (Real.cos θ ^ 2 * 0 + Real.sin θ ^ 2 * 0 +
              -(2 * Real.sin θ * Real.cos θ) * ((c11 - c12) / 2)) *
            -(2 * Real.sin θ * Real.cos θ) = c11
      have h := congrArg (fun t ↦ c11 * t ^ 2) hsc; linarith
    · change (Real.cos θ ^ 2 * c11 + Real.sin θ ^ 2 * c12 + -(2 * Real.sin θ * Real.cos θ) * 0) *
            Real.sin θ ^ 2 +
          (Real.cos θ ^ 2 * c12 + Real.sin θ ^ 2 * c11 + -(2 * Real.sin θ * Real.cos θ) * 0) *
            Real.cos θ ^ 2 +
          (Real.cos θ ^ 2 * 0 + Real.sin θ ^ 2 * 0 +
              -(2 * Real.sin θ * Real.cos θ) * ((c11 - c12) / 2)) *
            (2 * Real.sin θ * Real.cos θ) = c12
      have h := congrArg (fun t ↦ c12 * t ^ 2) hsc; linarith
    · change (Real.cos θ ^ 2 * c11 + Real.sin θ ^ 2 * c12 + -(2 * Real.sin θ * Real.cos θ) * 0) *
            (Real.sin θ * Real.cos θ) +
          (Real.cos θ ^ 2 * c12 + Real.sin θ ^ 2 * c11 + -(2 * Real.sin θ * Real.cos θ) * 0) *
            -(Real.sin θ * Real.cos θ) +
          (Real.cos θ ^ 2 * 0 + Real.sin θ ^ 2 * 0 +
              -(2 * Real.sin θ * Real.cos θ) * ((c11 - c12) / 2)) *
            (Real.cos θ ^ 2 - Real.sin θ ^ 2) = 0
      ring
    · change (Real.sin θ ^ 2 * c11 + Real.cos θ ^ 2 * c12 + 2 * Real.sin θ * Real.cos θ * 0) *
            Real.cos θ ^ 2 +
          (Real.sin θ ^ 2 * c12 + Real.cos θ ^ 2 * c11 + 2 * Real.sin θ * Real.cos θ * 0) *
            Real.sin θ ^ 2 +
          (Real.sin θ ^ 2 * 0 + Real.cos θ ^ 2 * 0 +
              2 * Real.sin θ * Real.cos θ * ((c11 - c12) / 2)) *
            -(2 * Real.sin θ * Real.cos θ) = c12
      have h := congrArg (fun t ↦ c12 * t ^ 2) hsc; linarith
    · change (Real.sin θ ^ 2 * c11 + Real.cos θ ^ 2 * c12 + 2 * Real.sin θ * Real.cos θ * 0) *
            Real.sin θ ^ 2 +
          (Real.sin θ ^ 2 * c12 + Real.cos θ ^ 2 * c11 + 2 * Real.sin θ * Real.cos θ * 0) *
            Real.cos θ ^ 2 +
          (Real.sin θ ^ 2 * 0 + Real.cos θ ^ 2 * 0 +
              2 * Real.sin θ * Real.cos θ * ((c11 - c12) / 2)) *
            (2 * Real.sin θ * Real.cos θ) = c11
      have h := congrArg (fun t ↦ c11 * t ^ 2) hsc; linarith
    · change (Real.sin θ ^ 2 * c11 + Real.cos θ ^ 2 * c12 + 2 * Real.sin θ * Real.cos θ * 0) *
            (Real.sin θ * Real.cos θ) +
          (Real.sin θ ^ 2 * c12 + Real.cos θ ^ 2 * c11 + 2 * Real.sin θ * Real.cos θ * 0) *
            -(Real.sin θ * Real.cos θ) +
          (Real.sin θ ^ 2 * 0 + Real.cos θ ^ 2 * 0 +
              2 * Real.sin θ * Real.cos θ * ((c11 - c12) / 2)) *
            (Real.cos θ ^ 2 - Real.sin θ ^ 2) = 0
      ring
    · change (Real.sin θ * Real.cos θ * c11 + -(Real.sin θ * Real.cos θ) * c12 +
              (Real.cos θ ^ 2 - Real.sin θ ^ 2) * 0) * Real.cos θ ^ 2 +
          (Real.sin θ * Real.cos θ * c12 + -(Real.sin θ * Real.cos θ) * c11 +
              (Real.cos θ ^ 2 - Real.sin θ ^ 2) * 0) * Real.sin θ ^ 2 +
          (Real.sin θ * Real.cos θ * 0 + -(Real.sin θ * Real.cos θ) * 0 +
              (Real.cos θ ^ 2 - Real.sin θ ^ 2) * ((c11 - c12) / 2)) *
            -(2 * Real.sin θ * Real.cos θ) = 0
      ring
    · change (Real.sin θ * Real.cos θ * c11 + -(Real.sin θ * Real.cos θ) * c12 +
              (Real.cos θ ^ 2 - Real.sin θ ^ 2) * 0) * Real.sin θ ^ 2 +
          (Real.sin θ * Real.cos θ * c12 + -(Real.sin θ * Real.cos θ) * c11 +
              (Real.cos θ ^ 2 - Real.sin θ ^ 2) * 0) * Real.cos θ ^ 2 +
          (Real.sin θ * Real.cos θ * 0 + -(Real.sin θ * Real.cos θ) * 0 +
              (Real.cos θ ^ 2 - Real.sin θ ^ 2) * ((c11 - c12) / 2)) *
            (2 * Real.sin θ * Real.cos θ) = 0
      ring
    · change (Real.sin θ * Real.cos θ * c11 + -(Real.sin θ * Real.cos θ) * c12 +
              (Real.cos θ ^ 2 - Real.sin θ ^ 2) * 0) * (Real.sin θ * Real.cos θ) +
          (Real.sin θ * Real.cos θ * c12 + -(Real.sin θ * Real.cos θ) * c11 +
              (Real.cos θ ^ 2 - Real.sin θ ^ 2) * 0) * -(Real.sin θ * Real.cos θ) +
          (Real.sin θ * Real.cos θ * 0 + -(Real.sin θ * Real.cos θ) * 0 +
              (Real.cos θ ^ 2 - Real.sin θ ^ 2) * ((c11 - c12) / 2)) *
            (Real.cos θ ^ 2 - Real.sin θ ^ 2) = (c11 - c12) / 2
      have h := congrArg (fun t ↦ ((c11 - c12) / 2) * t ^ 2) hsc; linarith

/-- Exact rotational-invariance characterization for 2D orthotropic compliance matrices:
`rotateCompliance2D (orthotropicVoigt2D s11 s22 s12 s33) θ` is independent of `θ` iff
`s11 = s22` and `s33 = 2 * (s11 - s12)`. -/
theorem forall_rotateCompliance2D_orthotropicVoigt2D_iff (s11 s22 s12 s33 : ℝ) :
    (∀ θ, rotateCompliance2D (orthotropicVoigt2D s11 s22 s12 s33) θ =
        orthotropicVoigt2D s11 s22 s12 s33) ↔
      s11 = s22 ∧ s33 = 2 * (s11 - s12) := by
  constructor
  · intro h
    have h90 := h (Real.pi / 2)
    rw [rotateCompliance2D_orthotropicVoigt2D_pi_div_two] at h90
    have h12 : s22 = s11 := by simpa using congrFun (congrFun h90 0) 0
    have h45 := congrFun (congrFun (h (Real.pi / 4)) 0) 0
    rw [rotateCompliance2D_orthotropicVoigt2D_pi_div_four_00, orthotropicVoigt2D_apply_00,
      h12] at h45
    exact ⟨h12.symm, by linarith⟩
  · rintro ⟨hs12, hs33⟩ θ
    have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    rw [← hs12, hs33]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [rotateCompliance2D_def, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_three]
    · change (Real.cos θ ^ 2 * s11 + Real.sin θ ^ 2 * s12 + -(Real.sin θ * Real.cos θ) * 0) *
            Real.cos θ ^ 2 +
          (Real.cos θ ^ 2 * s12 + Real.sin θ ^ 2 * s11 + -(Real.sin θ * Real.cos θ) * 0) *
            Real.sin θ ^ 2 +
          (Real.cos θ ^ 2 * 0 + Real.sin θ ^ 2 * 0 +
              -(Real.sin θ * Real.cos θ) * (2 * (s11 - s12))) *
            -(Real.sin θ * Real.cos θ) = s11
      have h := congrArg (fun t ↦ s11 * t ^ 2) hsc; linarith
    · change (Real.cos θ ^ 2 * s11 + Real.sin θ ^ 2 * s12 + -(Real.sin θ * Real.cos θ) * 0) *
            Real.sin θ ^ 2 +
          (Real.cos θ ^ 2 * s12 + Real.sin θ ^ 2 * s11 + -(Real.sin θ * Real.cos θ) * 0) *
            Real.cos θ ^ 2 +
          (Real.cos θ ^ 2 * 0 + Real.sin θ ^ 2 * 0 +
              -(Real.sin θ * Real.cos θ) * (2 * (s11 - s12))) *
            (Real.sin θ * Real.cos θ) = s12
      have h := congrArg (fun t ↦ s12 * t ^ 2) hsc; linarith
    · change (Real.cos θ ^ 2 * s11 + Real.sin θ ^ 2 * s12 + -(Real.sin θ * Real.cos θ) * 0) *
            (2 * Real.sin θ * Real.cos θ) +
          (Real.cos θ ^ 2 * s12 + Real.sin θ ^ 2 * s11 + -(Real.sin θ * Real.cos θ) * 0) *
            -(2 * Real.sin θ * Real.cos θ) +
          (Real.cos θ ^ 2 * 0 + Real.sin θ ^ 2 * 0 +
              -(Real.sin θ * Real.cos θ) * (2 * (s11 - s12))) *
            (Real.cos θ ^ 2 - Real.sin θ ^ 2) = 0
      ring
    · change (Real.sin θ ^ 2 * s11 + Real.cos θ ^ 2 * s12 + Real.sin θ * Real.cos θ * 0) *
            Real.cos θ ^ 2 +
          (Real.sin θ ^ 2 * s12 + Real.cos θ ^ 2 * s11 + Real.sin θ * Real.cos θ * 0) *
            Real.sin θ ^ 2 +
          (Real.sin θ ^ 2 * 0 + Real.cos θ ^ 2 * 0 +
              Real.sin θ * Real.cos θ * (2 * (s11 - s12))) *
            -(Real.sin θ * Real.cos θ) = s12
      have h := congrArg (fun t ↦ s12 * t ^ 2) hsc; linarith
    · change (Real.sin θ ^ 2 * s11 + Real.cos θ ^ 2 * s12 + Real.sin θ * Real.cos θ * 0) *
            Real.sin θ ^ 2 +
          (Real.sin θ ^ 2 * s12 + Real.cos θ ^ 2 * s11 + Real.sin θ * Real.cos θ * 0) *
            Real.cos θ ^ 2 +
          (Real.sin θ ^ 2 * 0 + Real.cos θ ^ 2 * 0 +
              Real.sin θ * Real.cos θ * (2 * (s11 - s12))) *
            (Real.sin θ * Real.cos θ) = s11
      have h := congrArg (fun t ↦ s11 * t ^ 2) hsc; linarith
    · change (Real.sin θ ^ 2 * s11 + Real.cos θ ^ 2 * s12 + Real.sin θ * Real.cos θ * 0) *
            (2 * Real.sin θ * Real.cos θ) +
          (Real.sin θ ^ 2 * s12 + Real.cos θ ^ 2 * s11 + Real.sin θ * Real.cos θ * 0) *
            -(2 * Real.sin θ * Real.cos θ) +
          (Real.sin θ ^ 2 * 0 + Real.cos θ ^ 2 * 0 +
              Real.sin θ * Real.cos θ * (2 * (s11 - s12))) *
            (Real.cos θ ^ 2 - Real.sin θ ^ 2) = 0
      ring
    · change (2 * Real.sin θ * Real.cos θ * s11 + -(2 * Real.sin θ * Real.cos θ) * s12 +
              (Real.cos θ ^ 2 - Real.sin θ ^ 2) * 0) * Real.cos θ ^ 2 +
          (2 * Real.sin θ * Real.cos θ * s12 + -(2 * Real.sin θ * Real.cos θ) * s11 +
              (Real.cos θ ^ 2 - Real.sin θ ^ 2) * 0) * Real.sin θ ^ 2 +
          (2 * Real.sin θ * Real.cos θ * 0 + -(2 * Real.sin θ * Real.cos θ) * 0 +
              (Real.cos θ ^ 2 - Real.sin θ ^ 2) * (2 * (s11 - s12))) *
            -(Real.sin θ * Real.cos θ) = 0
      ring
    · change (2 * Real.sin θ * Real.cos θ * s11 + -(2 * Real.sin θ * Real.cos θ) * s12 +
              (Real.cos θ ^ 2 - Real.sin θ ^ 2) * 0) * Real.sin θ ^ 2 +
          (2 * Real.sin θ * Real.cos θ * s12 + -(2 * Real.sin θ * Real.cos θ) * s11 +
              (Real.cos θ ^ 2 - Real.sin θ ^ 2) * 0) * Real.cos θ ^ 2 +
          (2 * Real.sin θ * Real.cos θ * 0 + -(2 * Real.sin θ * Real.cos θ) * 0 +
              (Real.cos θ ^ 2 - Real.sin θ ^ 2) * (2 * (s11 - s12))) *
            (Real.sin θ * Real.cos θ) = 0
      ring
    · change (2 * Real.sin θ * Real.cos θ * s11 + -(2 * Real.sin θ * Real.cos θ) * s12 +
              (Real.cos θ ^ 2 - Real.sin θ ^ 2) * 0) * (2 * Real.sin θ * Real.cos θ) +
          (2 * Real.sin θ * Real.cos θ * s12 + -(2 * Real.sin θ * Real.cos θ) * s11 +
              (Real.cos θ ^ 2 - Real.sin θ ^ 2) * 0) * -(2 * Real.sin θ * Real.cos θ) +
          (2 * Real.sin θ * Real.cos θ * 0 + -(2 * Real.sin θ * Real.cos θ) * 0 +
              (Real.cos θ ^ 2 - Real.sin θ ^ 2) * (2 * (s11 - s12))) *
            (Real.cos θ ^ 2 - Real.sin θ ^ 2) = 2 * (s11 - s12)
      have h := congrArg (fun t ↦ 2 * (s11 - s12) * t ^ 2) hsc; linarith

/-- Isotropic plane-stress Voigt stiffness matrix for Young's modulus `E` and Poisson's ratio
`ν`. -/
noncomputable def planeStressStiffness2D (E ν : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  orthotropicVoigt2D (E / (1 - ν ^ 2)) (E / (1 - ν ^ 2)) (E * ν / (1 - ν ^ 2))
    (E / (2 * (1 + ν)))

theorem planeStressStiffness2D_def (E ν : ℝ) :
    planeStressStiffness2D E ν =
      orthotropicVoigt2D (E / (1 - ν ^ 2)) (E / (1 - ν ^ 2)) (E * ν / (1 - ν ^ 2))
        (E / (2 * (1 + ν))) := by rfl

/-- Isotropic plane-stress Voigt compliance matrix for Young's modulus `E` and Poisson's ratio
`ν`. -/
noncomputable def planeStressCompliance2D (E ν : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  orthotropicVoigt2D (1 / E) (1 / E) (-ν / E) (2 * (1 + ν) / E)

theorem planeStressCompliance2D_def (E ν : ℝ) :
    planeStressCompliance2D E ν =
      orthotropicVoigt2D (1 / E) (1 / E) (-ν / E) (2 * (1 + ν) / E) := by rfl

/-- Exact inverse identity `C(E, ν) * S(E, ν) = 1` for plane-stress isotropic stiffness and
compliance matrices. -/
theorem planeStressStiffness2D_mul_compliance {E ν : ℝ} (hE : E ≠ 0) (h1 : ν ≠ 1) (hm1 : ν ≠ -1) :
    planeStressStiffness2D E ν * planeStressCompliance2D E ν = 1 := by
  have h1ν : 1 + ν ≠ 0 := by intro h; exact hm1 (by linarith)
  have h1sq : 1 - ν ^ 2 ≠ 0 := by
    have : 1 - ν ^ 2 = (1 - ν) * (1 + ν) := by ring
    rw [this]; exact mul_ne_zero (sub_ne_zero.mpr h1.symm) h1ν
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_three]
  · change E / (1 - ν ^ 2) * (1 / E) + E * ν / (1 - ν ^ 2) * (-ν / E) + 0 * 0 = 1
    field_simp [hE, h1sq]; ring
  · change E / (1 - ν ^ 2) * (-ν / E) + E * ν / (1 - ν ^ 2) * (1 / E) + 0 * 0 = 0
    field_simp [hE, h1sq]; ring
  · change E / (1 - ν ^ 2) * 0 + E * ν / (1 - ν ^ 2) * 0 + 0 * (2 * (1 + ν) / E) = 0
    ring
  · change E * ν / (1 - ν ^ 2) * (1 / E) + E / (1 - ν ^ 2) * (-ν / E) + 0 * 0 = 0
    field_simp [hE, h1sq]; ring
  · change E * ν / (1 - ν ^ 2) * (-ν / E) + E / (1 - ν ^ 2) * (1 / E) + 0 * 0 = 1
    field_simp [hE, h1sq]; ring
  · change E * ν / (1 - ν ^ 2) * 0 + E / (1 - ν ^ 2) * 0 + 0 * (2 * (1 + ν) / E) = 0
    ring
  · change 0 * (1 / E) + 0 * (-ν / E) + E / (2 * (1 + ν)) * 0 = 0
    ring
  · change 0 * (-ν / E) + 0 * (1 / E) + E / (2 * (1 + ν)) * 0 = 0
    ring
  · change 0 * 0 + 0 * 0 + E / (2 * (1 + ν)) * (2 * (1 + ν) / E) = 1
    field_simp [hE, h1ν]; ring

/-- Exact positive-definiteness characterization of the isotropic plane-stress stiffness matrix:
`planeStressStiffness2D E ν` is positive definite iff `E > 0` and `-1 < ν < 1`. -/
theorem posDef_planeStressStiffness2D_iff (E ν : ℝ) :
    (planeStressStiffness2D E ν).PosDef ↔ 0 < E ∧ -1 < ν ∧ ν < 1 := by
  rw [planeStressStiffness2D_def, posDef_orthotropicVoigt2D_iff]
  constructor
  · rintro ⟨hc11, hΔ, hc33⟩
    have h1sq_ne : 1 - ν ^ 2 ≠ 0 := by
      intro h0; rw [h0, div_zero] at hc11; exact lt_irrefl 0 hc11
    have hΔ_eq :
        E / (1 - ν ^ 2) * (E / (1 - ν ^ 2)) - (E * ν / (1 - ν ^ 2)) ^ 2 =
          E ^ 2 / (1 - ν ^ 2) := by
      field_simp [h1sq_ne]
    rw [hΔ_eq] at hΔ
    have hE_ne : E ≠ 0 := by
      intro h0; rw [h0, zero_div] at hc11; exact lt_irrefl 0 hc11
    have h1sq_pos : 0 < 1 - ν ^ 2 := by
      have hEsq : 0 < E ^ 2 := sq_pos_of_ne_zero hE_ne
      exact (div_pos_iff_of_pos_left hEsq).mp hΔ
    have hE_pos : 0 < E := (div_pos_iff_of_pos_right h1sq_pos).mp hc11
    have hν_sq : ν ^ 2 < 1 := by linarith
    have habs : |ν| < 1 := by nlinarith [sq_abs ν, abs_nonneg ν]
    exact ⟨hE_pos, (abs_lt.mp habs).1, (abs_lt.mp habs).2⟩
  · rintro ⟨hE, hν_lo, hν_hi⟩
    have h1ν : 0 < 1 + ν := by linarith
    have h1mν : 0 < 1 - ν := by linarith
    have h1sq : 0 < 1 - ν ^ 2 := by nlinarith
    have hΔ_eq :
        E / (1 - ν ^ 2) * (E / (1 - ν ^ 2)) - (E * ν / (1 - ν ^ 2)) ^ 2 =
          E ^ 2 / (1 - ν ^ 2) := by
      field_simp [h1sq.ne']
    refine ⟨div_pos hE h1sq, ?_, div_pos hE (by positivity)⟩
    rw [hΔ_eq]; positivity

/-- Rotational invariance of the isotropic plane-stress stiffness matrix for all angles `θ`. -/
theorem rotateStiffness2D_planeStressStiffness2D {E ν : ℝ} (h1 : ν ≠ 1) (hm1 : ν ≠ -1) (θ : ℝ) :
    rotateStiffness2D (planeStressStiffness2D E ν) θ = planeStressStiffness2D E ν := by
  have h1ν : 1 + ν ≠ 0 := by intro h; exact hm1 (by linarith)
  have h1sq : 1 - ν ^ 2 ≠ 0 := by
    have : 1 - ν ^ 2 = (1 - ν) * (1 + ν) := by ring
    rw [this]; exact mul_ne_zero (sub_ne_zero.mpr h1.symm) h1ν
  rw [planeStressStiffness2D_def]
  refine (forall_rotateStiffness2D_orthotropicVoigt2D_iff _ _ _ _).mpr ⟨rfl, ?_⟩ θ
  field_simp [h1ν, h1sq]; ring

/-- Rotational invariance of the isotropic plane-stress compliance matrix for all angles `θ`. -/
theorem rotateCompliance2D_planeStressCompliance2D {E : ℝ} (hE : E ≠ 0) (ν θ : ℝ) :
    rotateCompliance2D (planeStressCompliance2D E ν) θ = planeStressCompliance2D E ν := by
  rw [planeStressCompliance2D_def]
  refine (forall_rotateCompliance2D_orthotropicVoigt2D_iff _ _ _ _).mpr ⟨rfl, ?_⟩ θ
  field_simp [hE]; ring

end OrthotropicAndPlaneStress

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete isotropic witness (`E = 1`, `ν = 3/10`): the plane-stress stiffness matrix is
positive definite and invariant under all in-plane frame rotations. -/
theorem planeStressStiffness2D_witness_posDef_and_invariant :
    (planeStressStiffness2D 1 (3 / 10)).PosDef ∧
      ∀ θ, rotateStiffness2D (planeStressStiffness2D 1 (3 / 10)) θ =
        planeStressStiffness2D 1 (3 / 10) :=
  ⟨(posDef_planeStressStiffness2D_iff 1 (3 / 10)).mpr (by norm_num),
    rotateStiffness2D_planeStressStiffness2D (by norm_num) (by norm_num)⟩

/-- Anisotropic orthotropic witness: `orthotropicVoigt2D 4 1 0 1` is positive definite yet not
invariant under stiffness rotations. -/
theorem orthotropicVoigt2D_anisotropic_witness :
    (orthotropicVoigt2D 4 1 0 1).PosDef ∧
      ¬ ∀ θ, rotateStiffness2D (orthotropicVoigt2D 4 1 0 1) θ = orthotropicVoigt2D 4 1 0 1 := by
  refine ⟨(posDef_orthotropicVoigt2D_iff 4 1 0 1).mpr (by norm_num), ?_⟩
  rw [forall_rotateStiffness2D_orthotropicVoigt2D_iff]
  norm_num

/-- Sharpness witness distinguishing stiffness and compliance rotation actions: applying the
compliance rotation action `rotateCompliance2D` at `θ = π / 4` to the isotropic plane-stress
stiffness matrix `planeStressStiffness2D 1 (3/10)` fails to leave it invariant. -/
theorem rotateCompliance2D_planeStressStiffness2D_pi_div_four_ne :
    rotateCompliance2D (planeStressStiffness2D 1 (3 / 10)) (Real.pi / 4) ≠
      planeStressStiffness2D 1 (3 / 10) := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  rw [planeStressStiffness2D_def, rotateCompliance2D_orthotropicVoigt2D_pi_div_four_00,
    orthotropicVoigt2D_apply_00] at h00
  norm_num at h00

end Witnesses

end Elasticity
