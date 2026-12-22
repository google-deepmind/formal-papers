module

public import PaperLib.Analysis.Elasticity.Orthotropic
public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Planar Verchery Polar Representation for Second- and Fourth-Order Elasticity Tensors

Paper-independent two-dimensional polar (Verchery–Vannucci) parametrization for symmetric
second-rank planar tensors (`Matrix (Fin 2) (Fin 2) ℝ`) and planar fourth-order Hooke tensors
(`Elasticity.FourthOrderTensor (Fin 2)`): Mohr-circle components, polar tensor invariants,
frame-rotation equivariance under planar rotations (`Real.cos`/`Real.sin`), closed-form elastic
symmetries (ordinary orthotropy, $R_0$-orthotropy, square symmetry, isotropy), and exact double
contraction identities.

## Main declarations

- `Elasticity.polarRotMatrix2`: planar frame-rotation matrix $Q(\theta)$ on `Fin 2`.
- `Elasticity.polarSymmMatrix2`: Mohr-circle representation of a symmetric `2 × 2` real tensor
  from polar parameters $(T, R, \Phi)$ at frame angle $\theta$.
- `Elasticity.polarSymmMatrix2_isSymm`, `Elasticity.polarSymmMatrix2_rotate`,
  `Elasticity.exists_polarSymmMatrix2`: symmetry, rotation equivariance, and surjectivity onto
  symmetric `2 × 2` real matrices.
- `Elasticity.polarFourthOrder`: Verchery polar representation of a planar fourth-order elasticity
  tensor from $(T_0, T_1, R_0, R_1, \Phi_0, \Phi_1)$ at frame angle $\theta$.
- `Elasticity.polarFourthOrder_isHookeTensor`, `Elasticity.eq_of_isHookeTensor_fin2`,
  `Elasticity.polarFourthOrder_rotate`, `Elasticity.exists_polarFourthOrder`,
  `Elasticity.polarFourthOrder_eq_isotropicElasticity_of_R_zero`: Hooke symmetry, equivariance,
  surjectivity onto planar Hooke tensors, and bridge to `Elasticity.isotropicElasticity`.
- `Elasticity.IsOrdinaryOrthotropic`, `Elasticity.IsR0Orthotropic`,
  `Elasticity.IsSquareSymmetric`, `Elasticity.IsPlanarIsotropic`: polar elastic symmetry classes.
- `Elasticity.frobenius_inner_polarSymmMatrix2_applyMatrix_polarFourthOrder`,
  `Elasticity.hookeStoredEnergy_polarFourthOrder`: exact closed-form contraction `L₁ : T : L₂` and
  stored energy in polar parameters, plus non-vacuity and sharpness witnesses.

## References

* P. Vannucci, *Elastic bounds of the coupling tensor of anisotropic composite laminates: a
  polar approach*, arXiv:2309.17312 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Elasticity

open Matrix Real
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Planar Frame Rotation and Polar Representation of Symmetric `2 × 2` Tensors -/

section PlanarRotAndSymm2

/-- Planar frame-rotation matrix `Q(θ) = [[cos θ, sin θ], [-sin θ, cos θ]]` transforming vector
and tensor components from the reference frame to the frame rotated by `θ`. -/
noncomputable def polarRotMatrix2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos θ
    | 0, 1 => Real.sin θ
    | 1, 0 => -Real.sin θ
    | 1, 1 => Real.cos θ

theorem polarRotMatrix2_def (θ : ℝ) :
    polarRotMatrix2 θ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => Real.cos θ
      | 0, 1 => Real.sin θ
      | 1, 0 => -Real.sin θ
      | 1, 1 => Real.cos θ := by rfl

@[simp, grind =]
theorem polarRotMatrix2_zero_zero (θ : ℝ) : polarRotMatrix2 θ 0 0 = Real.cos θ := by rfl

@[simp, grind =]
theorem polarRotMatrix2_zero_one (θ : ℝ) : polarRotMatrix2 θ 0 1 = Real.sin θ := by rfl

@[simp, grind =]
theorem polarRotMatrix2_one_zero (θ : ℝ) : polarRotMatrix2 θ 1 0 = -Real.sin θ := by rfl

@[simp, grind =]
theorem polarRotMatrix2_one_one (θ : ℝ) : polarRotMatrix2 θ 1 1 = Real.cos θ := by rfl

/-- At `θ = 0`, `polarRotMatrix2 0` is the `2 × 2` identity matrix. -/
@[simp]
theorem polarRotMatrix2_zero : polarRotMatrix2 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Transpose of `polarRotMatrix2 θ` equals `polarRotMatrix2 (-θ)`. -/
theorem polarRotMatrix2_transpose (θ : ℝ) : (polarRotMatrix2 θ)ᵀ = polarRotMatrix2 (-θ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Composition law for planar frame rotations. -/
theorem polarRotMatrix2_mul (θ₁ θ₂ : ℝ) :
    polarRotMatrix2 θ₁ * polarRotMatrix2 θ₂ = polarRotMatrix2 (θ₁ + θ₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
      polarRotMatrix2_zero_zero, polarRotMatrix2_zero_one, polarRotMatrix2_one_zero,
      polarRotMatrix2_one_one, Real.cos_add, Real.sin_add] <;>
    ring

/-- Orthogonality `Q(θ) * Q(θ)ᵀ = 1`. -/
@[simp]
theorem polarRotMatrix2_mul_transpose (θ : ℝ) :
    polarRotMatrix2 θ * (polarRotMatrix2 θ)ᵀ = 1 := by
  rw [polarRotMatrix2_transpose, polarRotMatrix2_mul, add_neg_cancel, polarRotMatrix2_zero]

/-- Orthogonality `Q(θ)ᵀ * Q(θ) = 1`. -/
@[simp]
theorem polarRotMatrix2_transpose_mul (θ : ℝ) :
    (polarRotMatrix2 θ)ᵀ * polarRotMatrix2 θ = 1 := by
  rw [polarRotMatrix2_transpose, polarRotMatrix2_mul, neg_add_cancel, polarRotMatrix2_zero]

/-- Determinant `det Q(θ) = 1`. -/
@[simp]
theorem det_polarRotMatrix2 (θ : ℝ) : (polarRotMatrix2 θ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [polarRotMatrix2_zero_zero, polarRotMatrix2_zero_one, polarRotMatrix2_one_zero,
    polarRotMatrix2_one_one]
  linarith [Real.cos_sq_add_sin_sq θ]

/-- Mohr-circle polar representation of a symmetric `2 × 2` real tensor with isotropic part `T`,
deviatoric radius `R`, and orientation angle `Φ`, evaluated at frame angle `θ`. -/
noncomputable def polarSymmMatrix2 (T R Φ θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => T + R * Real.cos (2 * (Φ - θ))
    | 0, 1 => R * Real.sin (2 * (Φ - θ))
    | 1, 0 => R * Real.sin (2 * (Φ - θ))
    | 1, 1 => T - R * Real.cos (2 * (Φ - θ))

theorem polarSymmMatrix2_def (T R Φ θ : ℝ) :
    polarSymmMatrix2 T R Φ θ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => T + R * Real.cos (2 * (Φ - θ))
      | 0, 1 => R * Real.sin (2 * (Φ - θ))
      | 1, 0 => R * Real.sin (2 * (Φ - θ))
      | 1, 1 => T - R * Real.cos (2 * (Φ - θ)) := by rfl

@[simp, grind =]
theorem polarSymmMatrix2_zero_zero (T R Φ θ : ℝ) :
    polarSymmMatrix2 T R Φ θ 0 0 = T + R * Real.cos (2 * (Φ - θ)) := by rfl

@[simp, grind =]
theorem polarSymmMatrix2_zero_one (T R Φ θ : ℝ) :
    polarSymmMatrix2 T R Φ θ 0 1 = R * Real.sin (2 * (Φ - θ)) := by rfl

@[simp, grind =]
theorem polarSymmMatrix2_one_zero (T R Φ θ : ℝ) :
    polarSymmMatrix2 T R Φ θ 1 0 = R * Real.sin (2 * (Φ - θ)) := by rfl

@[simp, grind =]
theorem polarSymmMatrix2_one_one (T R Φ θ : ℝ) :
    polarSymmMatrix2 T R Φ θ 1 1 = T - R * Real.cos (2 * (Φ - θ)) := by rfl

/-- `polarSymmMatrix2` is always symmetric. -/
theorem polarSymmMatrix2_isSymm (T R Φ θ : ℝ) : (polarSymmMatrix2 T R Φ θ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Trace of `polarSymmMatrix2 T R Φ θ` equals `2 * T`, invariant under rotation. -/
@[simp]
theorem trace_polarSymmMatrix2 (T R Φ θ : ℝ) : (polarSymmMatrix2 T R Φ θ).trace = 2 * T := by
  simp [Matrix.trace, Fin.sum_univ_two]; ring

/-- Determinant of `polarSymmMatrix2 T R Φ θ` equals `T ^ 2 - R ^ 2`. -/
@[simp]
theorem det_polarSymmMatrix2 (T R Φ θ : ℝ) :
    (polarSymmMatrix2 T R Φ θ).det = T ^ 2 - R ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [polarSymmMatrix2_zero_zero, polarSymmMatrix2_zero_one, polarSymmMatrix2_one_zero,
    polarSymmMatrix2_one_one]
  nlinarith [Real.cos_sq_add_sin_sq (2 * (Φ - θ))]

/-- Frame rotation of `polarSymmMatrix2 T R Φ 0` by `Q(θ)` subtracts `θ` from the polar angle
`Φ`. -/
theorem polarSymmMatrix2_rotate (T R Φ θ : ℝ) :
    polarRotMatrix2 θ * polarSymmMatrix2 T R Φ 0 * (polarRotMatrix2 θ)ᵀ =
      polarSymmMatrix2 T R Φ θ := by
  ext i j
  have hcos : Real.cos (2 * (Φ - θ)) =
      Real.cos (2 * Φ) * (Real.cos θ ^ 2 - Real.sin θ ^ 2) +
        2 * Real.sin (2 * Φ) * Real.sin θ * Real.cos θ := by
    rw [show 2 * (Φ - θ) = 2 * Φ - 2 * θ by ring, Real.cos_sub, Real.cos_two_mul' θ,
      Real.sin_two_mul θ]
    ring
  have hsin : Real.sin (2 * (Φ - θ)) =
      Real.sin (2 * Φ) * (Real.cos θ ^ 2 - Real.sin θ ^ 2) -
        2 * Real.cos (2 * Φ) * Real.sin θ * Real.cos θ := by
    rw [show 2 * (Φ - θ) = 2 * Φ - 2 * θ by ring, Real.sin_sub, Real.cos_two_mul' θ,
      Real.sin_two_mul θ]
    ring
  have h1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hT : T = T * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by rw [h1, mul_one]
  have htwo : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by fin_cases a <;> simp
  rcases htwo i with rfl | rfl <;> rcases htwo j with rfl | rfl <;>
    (simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      polarRotMatrix2_zero_zero, polarRotMatrix2_zero_one, polarRotMatrix2_one_zero,
      polarRotMatrix2_one_one, polarSymmMatrix2_zero_zero, polarSymmMatrix2_zero_one,
      polarSymmMatrix2_one_zero, polarSymmMatrix2_one_one, sub_zero, hcos, hsin]
     conv_rhs => try rw [hT]
     ring)

private lemma exists_radius_angle_of_pair (a b : ℝ) :
    ∃ R ψ : ℝ, 0 ≤ R ∧ R * Real.cos ψ = a ∧ R * Real.sin ψ = b := by
  let R : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  by_cases hzero : R = 0
  · refine ⟨0, 0, le_rfl, ?_, ?_⟩
    · have hsq : a ^ 2 + b ^ 2 = 0 := by
        have hr2 : R ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
        rw [hzero] at hr2; linarith
      simp; nlinarith [sq_nonneg a, sq_nonneg b]
    · have hsq : a ^ 2 + b ^ 2 = 0 := by
        have hr2 : R ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
        rw [hzero] at hr2; linarith
      simp; nlinarith [sq_nonneg a, sq_nonneg b]
  · have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hzero)
    have hsq : (a / R) ^ 2 + (b / R) ^ 2 = 1 := by
      have hR2 : R ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [hRpos.ne']; linarith [hR2]
    have hcos_le : |a / R| ≤ 1 := by
      rw [abs_le]
      have : (a / R) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (b / R), hsq]
      constructor <;> nlinarith [this]
    let ψ : ℝ := if 0 ≤ b / R then Real.arccos (a / R) else -Real.arccos (a / R)
    have hcos_eq : Real.cos ψ = a / R := by
      by_cases hb : 0 ≤ b / R
      · simp [ψ, hb, Real.cos_arccos (abs_le.mp hcos_le).1 (abs_le.mp hcos_le).2]
      · simp [ψ, hb, Real.cos_neg,
          Real.cos_arccos (abs_le.mp hcos_le).1 (abs_le.mp hcos_le).2]
    have hsin_eq : Real.sin ψ = b / R := by
      have hsin_abs : Real.sin (Real.arccos (a / R)) = |b / R| := by
        rw [Real.sin_arccos]
        have h1sub : 1 - (a / R) ^ 2 = (b / R) ^ 2 := by linarith [hsq]
        rw [h1sub, Real.sqrt_sq_eq_abs]
      by_cases hb : 0 ≤ b / R
      · simp [ψ, hb, hsin_abs, abs_of_nonneg hb]
      · push Not at hb
        simp [ψ, not_le.mpr hb, Real.sin_neg, hsin_abs, abs_of_neg hb]
    refine ⟨R, ψ, hR, ?_, ?_⟩
    · rw [hcos_eq, mul_div_cancel₀ _ hRpos.ne']
    · rw [hsin_eq, mul_div_cancel₀ _ hRpos.ne']

/-- Every symmetric `2 × 2` real matrix admits a polar representation `polarSymmMatrix2 T R Φ 0`
with `0 ≤ R`. -/
theorem exists_polarSymmMatrix2 {L : Matrix (Fin 2) (Fin 2) ℝ} (hL : L.IsSymm) :
    ∃ T R Φ : ℝ, 0 ≤ R ∧ L = polarSymmMatrix2 T R Φ 0 := by
  let a : ℝ := (L 0 0 - L 1 1) / 2
  let b : ℝ := L 0 1
  let T : ℝ := (L 0 0 + L 1 1) / 2
  rcases exists_radius_angle_of_pair a b with ⟨R, ψ, hR, hcos, hsin⟩
  refine ⟨T, R, ψ / 2, hR, ?_⟩
  ext i j
  have h2 : 2 * (ψ / 2 - 0) = ψ := by ring
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, polarSymmMatrix2_zero_zero, polarSymmMatrix2_zero_one,
      polarSymmMatrix2_one_zero, polarSymmMatrix2_one_one, h2, hcos, hsin]
  · simp [T, a]; ring
  · rfl
  · exact hL.apply 0 1
  · simp [T, a]; ring

/-- Negating the deviatoric radius `R` shifts the polar angle by `π / 2`. -/
theorem polarSymmMatrix2_neg_radius (T R Φ θ : ℝ) :
    polarSymmMatrix2 T (-R) Φ θ = polarSymmMatrix2 T R (Φ + Real.pi / 2) θ := by
  ext i j
  have hcos : Real.cos (2 * (Φ + Real.pi / 2 - θ)) = -Real.cos (2 * (Φ - θ)) := by
    rw [show 2 * (Φ + Real.pi / 2 - θ) = 2 * (Φ - θ) + Real.pi by ring, Real.cos_add_pi]
  have hsin : Real.sin (2 * (Φ + Real.pi / 2 - θ)) = -Real.sin (2 * (Φ - θ)) := by
    rw [show 2 * (Φ + Real.pi / 2 - θ) = 2 * (Φ - θ) + Real.pi by ring, Real.sin_add_pi]
  fin_cases i <;> fin_cases j <;> simp [hcos, hsin]

end PlanarRotAndSymm2

/-! ### 2. Verchery Polar Representation of Planar Fourth-Order Elasticity Tensors -/

section PlanarFourthOrder

/-- Verchery polar representation of a planar fourth-order elasticity tensor on `Fin 2`,
determined by isotropic moduli `T₀, T₁`, anisotropic moduli `R₀, R₁`, and polar angles
`Φ₀, Φ₁` at frame direction `θ`. -/
noncomputable def polarFourthOrder (T₀ T₁ R₀ R₁ Φ₀ Φ₁ θ : ℝ) : FourthOrderTensor (Fin 2) :=
  fun i j k l ↦
    let c4 := R₀ * Real.cos (4 * (Φ₀ - θ))
    let s4 := R₀ * Real.sin (4 * (Φ₀ - θ))
    let c2 := R₁ * Real.cos (2 * (Φ₁ - θ))
    let s2 := R₁ * Real.sin (2 * (Φ₁ - θ))
    match i, j, k, l with
    | 0, 0, 0, 0 => T₀ + 2 * T₁ + c4 + 4 * c2
    | 0, 0, 0, 1 | 0, 0, 1, 0 | 0, 1, 0, 0 | 1, 0, 0, 0 => s4 + 2 * s2
    | 0, 0, 1, 1 | 1, 1, 0, 0 => -T₀ + 2 * T₁ - c4
    | 0, 1, 0, 1 | 0, 1, 1, 0 | 1, 0, 0, 1 | 1, 0, 1, 0 => T₀ - c4
    | 0, 1, 1, 1 | 1, 0, 1, 1 | 1, 1, 0, 1 | 1, 1, 1, 0 => -s4 + 2 * s2
    | 1, 1, 1, 1 => T₀ + 2 * T₁ + c4 - 4 * c2

theorem polarFourthOrder_def (T₀ T₁ R₀ R₁ Φ₀ Φ₁ θ : ℝ) :
    polarFourthOrder T₀ T₁ R₀ R₁ Φ₀ Φ₁ θ = fun i j k l ↦
      let c4 := R₀ * Real.cos (4 * (Φ₀ - θ))
      let s4 := R₀ * Real.sin (4 * (Φ₀ - θ))
      let c2 := R₁ * Real.cos (2 * (Φ₁ - θ))
      let s2 := R₁ * Real.sin (2 * (Φ₁ - θ))
      match i, j, k, l with
      | 0, 0, 0, 0 => T₀ + 2 * T₁ + c4 + 4 * c2
      | 0, 0, 0, 1 | 0, 0, 1, 0 | 0, 1, 0, 0 | 1, 0, 0, 0 => s4 + 2 * s2
      | 0, 0, 1, 1 | 1, 1, 0, 0 => -T₀ + 2 * T₁ - c4
      | 0, 1, 0, 1 | 0, 1, 1, 0 | 1, 0, 0, 1 | 1, 0, 1, 0 => T₀ - c4
      | 0, 1, 1, 1 | 1, 0, 1, 1 | 1, 1, 0, 1 | 1, 1, 1, 0 => -s4 + 2 * s2
      | 1, 1, 1, 1 => T₀ + 2 * T₁ + c4 - 4 * c2 := by rfl

@[simp, grind =]
theorem polarFourthOrder_0000 (T₀ T₁ R₀ R₁ Φ₀ Φ₁ θ : ℝ) :
    polarFourthOrder T₀ T₁ R₀ R₁ Φ₀ Φ₁ θ 0 0 0 0 =
      T₀ + 2 * T₁ + R₀ * Real.cos (4 * (Φ₀ - θ)) + 4 * R₁ * Real.cos (2 * (Φ₁ - θ)) := by
  dsimp [polarFourthOrder]; ring

@[simp, grind =]
theorem polarFourthOrder_0001 (T₀ T₁ R₀ R₁ Φ₀ Φ₁ θ : ℝ) :
    polarFourthOrder T₀ T₁ R₀ R₁ Φ₀ Φ₁ θ 0 0 0 1 =
      R₀ * Real.sin (4 * (Φ₀ - θ)) + 2 * R₁ * Real.sin (2 * (Φ₁ - θ)) := by
  dsimp [polarFourthOrder]; ring

@[simp, grind =]
theorem polarFourthOrder_0011 (T₀ T₁ R₀ R₁ Φ₀ Φ₁ θ : ℝ) :
    polarFourthOrder T₀ T₁ R₀ R₁ Φ₀ Φ₁ θ 0 0 1 1 =
      -T₀ + 2 * T₁ - R₀ * Real.cos (4 * (Φ₀ - θ)) := by rfl

@[simp, grind =]
theorem polarFourthOrder_0101 (T₀ T₁ R₀ R₁ Φ₀ Φ₁ θ : ℝ) :
    polarFourthOrder T₀ T₁ R₀ R₁ Φ₀ Φ₁ θ 0 1 0 1 =
      T₀ - R₀ * Real.cos (4 * (Φ₀ - θ)) := by rfl

@[simp, grind =]
theorem polarFourthOrder_0111 (T₀ T₁ R₀ R₁ Φ₀ Φ₁ θ : ℝ) :
    polarFourthOrder T₀ T₁ R₀ R₁ Φ₀ Φ₁ θ 0 1 1 1 =
      -R₀ * Real.sin (4 * (Φ₀ - θ)) + 2 * R₁ * Real.sin (2 * (Φ₁ - θ)) := by
  dsimp [polarFourthOrder]; ring

@[simp, grind =]
theorem polarFourthOrder_1111 (T₀ T₁ R₀ R₁ Φ₀ Φ₁ θ : ℝ) :
    polarFourthOrder T₀ T₁ R₀ R₁ Φ₀ Φ₁ θ 1 1 1 1 =
      T₀ + 2 * T₁ + R₀ * Real.cos (4 * (Φ₀ - θ)) - 4 * R₁ * Real.cos (2 * (Φ₁ - θ)) := by
  dsimp [polarFourthOrder]; ring

/-- Every Verchery polar tensor satisfies both minor and major elastic symmetries. -/
theorem polarFourthOrder_isHookeTensor (T₀ T₁ R₀ R₁ Φ₀ Φ₁ θ : ℝ) :
    IsHookeTensor (polarFourthOrder T₀ T₁ R₀ R₁ Φ₀ Φ₁ θ) := by
  have htwo : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by fin_cases a <;> simp
  rw [isHookeTensor_iff]
  refine ⟨hasMinorSymm_iff.mpr fun i j k l ↦ ?_, hasMajorSymm_iff.mpr fun i j k l ↦ ?_⟩
  · rcases htwo i with rfl | rfl <;> rcases htwo j with rfl | rfl <;>
      rcases htwo k with rfl | rfl <;> rcases htwo l with rfl | rfl <;> exact ⟨rfl, rfl⟩
  · rcases htwo i with rfl | rfl <;> rcases htwo j with rfl | rfl <;>
      rcases htwo k with rfl | rfl <;> rcases htwo l with rfl | rfl <;> rfl

/-- Two planar Hooke tensors on `Fin 2` coincide if they agree on the six canonical index
tuples `(0,0,0,0)`, `(0,0,0,1)`, `(0,0,1,1)`, `(0,1,0,1)`, `(0,1,1,1)`, and `(1,1,1,1)`. -/
theorem eq_of_isHookeTensor_fin2 {W₁ W₂ : FourthOrderTensor (Fin 2)}
    (h₁ : IsHookeTensor W₁) (h₂ : IsHookeTensor W₂)
    (h0000 : W₁ 0 0 0 0 = W₂ 0 0 0 0) (h0001 : W₁ 0 0 0 1 = W₂ 0 0 0 1)
    (h0011 : W₁ 0 0 1 1 = W₂ 0 0 1 1) (h0101 : W₁ 0 1 0 1 = W₂ 0 1 0 1)
    (h0111 : W₁ 0 1 1 1 = W₂ 0 1 1 1) (h1111 : W₁ 1 1 1 1 = W₂ 1 1 1 1) :
    W₁ = W₂ := by
  have hk₁ := isHookeTensor_iff.mp h₁
  have hk₂ := isHookeTensor_iff.mp h₂
  have hm₁ := hasMinorSymm_iff.mp hk₁.1
  have hm₂ := hasMinorSymm_iff.mp hk₂.1
  have hM₁ := hasMajorSymm_iff.mp hk₁.2
  have hM₂ := hasMajorSymm_iff.mp hk₂.2
  funext i j k l
  have htwo : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by fin_cases a <;> simp
  rcases htwo i with rfl | rfl <;> rcases htwo j with rfl | rfl <;>
    rcases htwo k with rfl | rfl <;> rcases htwo l with rfl | rfl
  · exact h0000
  · exact h0001
  · rw [(hm₁ 0 0 0 1).2, (hm₂ 0 0 0 1).2]; exact h0001
  · exact h0011
  · rw [hM₁ 0 0 0 1, hM₂ 0 0 0 1]; exact h0001
  · exact h0101
  · rw [(hm₁ 0 1 0 1).2, (hm₂ 0 1 0 1).2]; exact h0101
  · exact h0111
  · rw [hM₁ 0 0 1 0, (hm₁ 0 0 0 1).2, hM₂ 0 0 1 0, (hm₂ 0 0 0 1).2]; exact h0001
  · rw [(hm₁ 0 1 0 1).1, (hm₂ 0 1 0 1).1]; exact h0101
  · rw [(hm₁ 0 1 1 0).1, (hm₁ 0 1 0 1).2, (hm₂ 0 1 1 0).1, (hm₂ 0 1 0 1).2]; exact h0101
  · rw [(hm₁ 0 1 1 1).1, (hm₂ 0 1 1 1).1]; exact h0111
  · rw [hM₁ 0 0 1 1, hM₂ 0 0 1 1]; exact h0011
  · rw [hM₁ 0 1 1 1, hM₂ 0 1 1 1]; exact h0111
  · rw [hM₁ 1 0 1 1, (hm₁ 0 1 1 1).1, hM₂ 1 0 1 1, (hm₂ 0 1 1 1).1]; exact h0111
  · exact h1111

/-- When `R₀ = R₁ = 0`, `polarFourthOrder` equals the isotropic stiffness tensor
`isotropicElasticity (2 * T₁) T₀` on `Fin 2`. -/
theorem polarFourthOrder_eq_isotropicElasticity_of_R_zero (T₀ T₁ Φ₀ Φ₁ θ : ℝ) :
    polarFourthOrder T₀ T₁ 0 0 Φ₀ Φ₁ θ = isotropicElasticity (2 * T₁) T₀ := by
  have hiso : IsHookeTensor (isotropicElasticity (2 * T₁) T₀ : FourthOrderTensor (Fin 2)) := by
    rw [isotropicElasticity_def, isHookeTensor_iff]
    exact ⟨hasMinorSymm_isotropicTensor _ _, hasMajorSymm_isotropicTensor _ _⟩
  refine eq_of_isHookeTensor_fin2 (polarFourthOrder_isHookeTensor _ _ _ _ _ _ _) hiso
    ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [polarFourthOrder_0000, polarFourthOrder_0001, polarFourthOrder_0011,
      polarFourthOrder_0101, polarFourthOrder_0111, polarFourthOrder_1111,
      isotropicElasticity_def, isotropicTensor_apply, sphericalProjector_apply,
      deviatoricProjector_apply, symmIdentity_apply, Fintype.card_fin] <;>
    norm_num <;> ring

/-- Frame rotation of `polarFourthOrder` by `polarRotMatrix2 θ` shifts both polar angles by
`-θ`. -/
theorem polarFourthOrder_rotate (T₀ T₁ R₀ R₁ Φ₀ Φ₁ θ : ℝ) :
    rotateFourthOrderTensor (polarRotMatrix2 θ) (polarFourthOrder T₀ T₁ R₀ R₁ Φ₀ Φ₁ 0) =
      polarFourthOrder T₀ T₁ R₀ R₁ Φ₀ Φ₁ θ := by
  have h1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hsq : (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 = 1 := by rw [h1]; norm_num
  have h2c : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
  have h2s : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  have hc4 : Real.cos (4 * (Φ₀ - θ)) =
      Real.cos (4 * Φ₀) * (Real.cos θ ^ 4 - 6 * Real.cos θ ^ 2 * Real.sin θ ^ 2 +
        Real.sin θ ^ 4) +
      Real.sin (4 * Φ₀) * (4 * Real.cos θ ^ 3 * Real.sin θ -
        4 * Real.cos θ * Real.sin θ ^ 3) := by
    rw [show 4 * (Φ₀ - θ) = 4 * Φ₀ - 2 * (2 * θ) by ring, Real.cos_sub,
      Real.cos_two_mul' (2 * θ), Real.sin_two_mul (2 * θ), h2c, h2s]
    ring
  have hs4 : Real.sin (4 * (Φ₀ - θ)) =
      Real.sin (4 * Φ₀) * (Real.cos θ ^ 4 - 6 * Real.cos θ ^ 2 * Real.sin θ ^ 2 +
        Real.sin θ ^ 4) -
      Real.cos (4 * Φ₀) * (4 * Real.cos θ ^ 3 * Real.sin θ -
        4 * Real.cos θ * Real.sin θ ^ 3) := by
    rw [show 4 * (Φ₀ - θ) = 4 * Φ₀ - 2 * (2 * θ) by ring, Real.sin_sub,
      Real.cos_two_mul' (2 * θ), Real.sin_two_mul (2 * θ), h2c, h2s]
    ring
  have hc2 : Real.cos (2 * (Φ₁ - θ)) =
      (Real.cos (2 * Φ₁) * (Real.cos θ ^ 2 - Real.sin θ ^ 2) +
        2 * Real.sin (2 * Φ₁) * Real.sin θ * Real.cos θ) *
        (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
    rw [h1, mul_one, show 2 * (Φ₁ - θ) = 2 * Φ₁ - 2 * θ by ring, Real.cos_sub, h2c, h2s]
    ring
  have hs2 : Real.sin (2 * (Φ₁ - θ)) =
      (Real.sin (2 * Φ₁) * (Real.cos θ ^ 2 - Real.sin θ ^ 2) -
        2 * Real.cos (2 * Φ₁) * Real.sin θ * Real.cos θ) *
        (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
    rw [h1, mul_one, show 2 * (Φ₁ - θ) = 2 * Φ₁ - 2 * θ by ring, Real.sin_sub, h2c, h2s]
    ring
  have hT0 : T₀ = T₀ * (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 := by rw [hsq, mul_one]
  have hT1 : T₁ = T₁ * (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 := by rw [hsq, mul_one]
  refine eq_of_isHookeTensor_fin2
    (isHookeTensor_rotateFourthOrderTensor _ (polarFourthOrder_isHookeTensor _ _ _ _ _ _ _))
    (polarFourthOrder_isHookeTensor _ _ _ _ _ _ _) ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [rotateFourthOrderTensor_apply, Fin.sum_univ_two, polarRotMatrix2_zero_zero,
      polarRotMatrix2_zero_one, polarRotMatrix2_one_zero, polarRotMatrix2_one_one,
      polarFourthOrder, sub_zero, hc4, hs4, hc2, hs2]
     conv_rhs => try rw [hT0]
     conv_rhs => try rw [hT1]
     ring)

/-- Every planar fourth-order Hooke tensor `W` admits a Verchery polar representation
`polarFourthOrder T₀ T₁ R₀ R₁ Φ₀ Φ₁ 0` with `0 ≤ R₀` and `0 ≤ R₁`. -/
theorem exists_polarFourthOrder {W : FourthOrderTensor (Fin 2)} (hW : IsHookeTensor W) :
    ∃ T₀ T₁ R₀ R₁ Φ₀ Φ₁ : ℝ, 0 ≤ R₀ ∧ 0 ≤ R₁ ∧
      W = polarFourthOrder T₀ T₁ R₀ R₁ Φ₀ Φ₁ 0 := by
  let T₁ : ℝ := (W 0 0 0 0 + 2 * W 0 0 1 1 + W 1 1 1 1) / 8
  let T₀ : ℝ := (W 0 0 0 0 - 2 * W 0 0 1 1 + W 1 1 1 1 + 4 * W 0 1 0 1) / 8
  let a₄ : ℝ := (W 0 0 0 0 - 2 * W 0 0 1 1 + W 1 1 1 1 - 4 * W 0 1 0 1) / 8
  let b₄ : ℝ := (W 0 0 0 1 - W 0 1 1 1) / 2
  let a₂ : ℝ := (W 0 0 0 0 - W 1 1 1 1) / 8
  let b₂ : ℝ := (W 0 0 0 1 + W 0 1 1 1) / 4
  rcases exists_radius_angle_of_pair a₄ b₄ with ⟨R₀, ψ₀, hR₀, hc₄, hs₄⟩
  rcases exists_radius_angle_of_pair a₂ b₂ with ⟨R₁, ψ₁, hR₁, hc₂, hs₂⟩
  refine ⟨T₀, T₁, R₀, R₁, ψ₀ / 4, ψ₁ / 2, hR₀, hR₁, ?_⟩
  refine eq_of_isHookeTensor_fin2 hW (polarFourthOrder_isHookeTensor _ _ _ _ _ _ _)
    ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [polarFourthOrder_0000, polarFourthOrder_0001, polarFourthOrder_0011,
      polarFourthOrder_0101, polarFourthOrder_0111, polarFourthOrder_1111, sub_zero,
      show 4 * (ψ₀ / 4) = ψ₀ by ring, show 2 * (ψ₁ / 2) = ψ₁ by ring, hc₄]
  · rw [mul_assoc 4 R₁, hc₂]; simp only [T₀, T₁, a₄, a₂]; ring
  · rw [hs₄, mul_assoc 2 R₁, hs₂]; simp only [b₄, b₂]; ring
  · simp only [T₀, T₁, a₄]; ring
  · simp only [T₀, a₄]; ring
  · rw [show -R₀ * Real.sin ψ₀ = -(R₀ * Real.sin ψ₀) by ring, hs₄, mul_assoc 2 R₁, hs₂]
    simp only [b₄, b₂]; ring
  · rw [mul_assoc 4 R₁, hc₂]; simp only [T₀, T₁, a₄, a₂]; ring

/-- The polar angle shift invariant `Φ₀ - Φ₁`. -/
def polarAngleShift (Φ₀ Φ₁ : ℝ) : ℝ := Φ₀ - Φ₁

theorem polarAngleShift_def (Φ₀ Φ₁ : ℝ) : polarAngleShift Φ₀ Φ₁ = Φ₀ - Φ₁ := by rfl

@[simp, grind =]
theorem polarAngleShift_sub_theta (Φ₀ Φ₁ θ : ℝ) :
    polarAngleShift (Φ₀ - θ) (Φ₁ - θ) = polarAngleShift Φ₀ Φ₁ := by
  dsimp [polarAngleShift]; ring

/-- Ordinary orthotropy condition in polar invariants: `sin (4 * (Φ₀ - Φ₁)) = 0`
(equivalently `Φ₀ - Φ₁ = k * (π / 4)` for some `k : ℤ`). -/
def IsOrdinaryOrthotropic (Φ₀ Φ₁ : ℝ) : Prop :=
  Real.sin (4 * (Φ₀ - Φ₁)) = 0

theorem isOrdinaryOrthotropic_def (Φ₀ Φ₁ : ℝ) :
    IsOrdinaryOrthotropic Φ₀ Φ₁ = (Real.sin (4 * (Φ₀ - Φ₁)) = 0) := by rfl

@[simp, grind =]
theorem isOrdinaryOrthotropic_iff {Φ₀ Φ₁ : ℝ} :
    IsOrdinaryOrthotropic Φ₀ Φ₁ ↔ Real.sin (4 * (Φ₀ - Φ₁)) = 0 := Iff.rfl

/-- `$R_0$-orthotropy` symmetry class: `R₀ = 0`. -/
def IsR0Orthotropic (R₀ : ℝ) : Prop := R₀ = 0

theorem isR0Orthotropic_def (R₀ : ℝ) : IsR0Orthotropic R₀ = (R₀ = 0) := by rfl

@[simp, grind =]
theorem isR0Orthotropic_iff {R₀ : ℝ} : IsR0Orthotropic R₀ ↔ R₀ = 0 := Iff.rfl

/-- Square symmetry class (2D cubic syngony): `R₁ = 0`. -/
def IsSquareSymmetric (R₁ : ℝ) : Prop := R₁ = 0

theorem isSquareSymmetric_def (R₁ : ℝ) : IsSquareSymmetric R₁ = (R₁ = 0) := by rfl

@[simp, grind =]
theorem isSquareSymmetric_iff {R₁ : ℝ} : IsSquareSymmetric R₁ ↔ R₁ = 0 := Iff.rfl

/-- Planar isotropy class: `R₀ = 0 ∧ R₁ = 0`. -/
def IsPlanarIsotropic (R₀ R₁ : ℝ) : Prop := R₀ = 0 ∧ R₁ = 0

theorem isPlanarIsotropic_def (R₀ R₁ : ℝ) :
    IsPlanarIsotropic R₀ R₁ = (R₀ = 0 ∧ R₁ = 0) := by rfl

@[simp, grind =]
theorem isPlanarIsotropic_iff {R₀ R₁ : ℝ} :
    IsPlanarIsotropic R₀ R₁ ↔ R₀ = 0 ∧ R₁ = 0 := Iff.rfl

/-- Whenever the polar angle shift `Φ₀ - Φ₁` is an integer multiple of `π / 4`, the tensor
satisfies `IsOrdinaryOrthotropic Φ₀ Φ₁`. -/
theorem isOrdinaryOrthotropic_of_eq_mul_pi_div_four (k : ℤ) {Φ₀ Φ₁ : ℝ}
    (h : Φ₀ - Φ₁ = k * (Real.pi / 4)) : IsOrdinaryOrthotropic Φ₀ Φ₁ := by
  rw [isOrdinaryOrthotropic_iff, h]
  have : 4 * ((k : ℝ) * (Real.pi / 4)) = k * Real.pi := by ring
  rw [this, Real.sin_int_mul_pi]

/-- Exact polar bilinear double-contraction identity `⟪L₁, T : L₂⟫_ℝ` in `Fin 2`, where `L₁` and
`L₂` are given in Mohr-circle polar form and `T` in Verchery polar form at `θ = 0`. -/
theorem frobenius_inner_polarSymmMatrix2_applyMatrix_polarFourthOrder
    (t₁ r₁ φ₁ t₂ r₂ φ₂ T₀ T₁ R₀ R₁ Φ₀ Φ₁ : ℝ) :
    ⟪polarSymmMatrix2 t₁ r₁ φ₁ 0,
      applyMatrix (polarFourthOrder T₀ T₁ R₀ R₁ Φ₀ Φ₁ 0) (polarSymmMatrix2 t₂ r₂ φ₂ 0)⟫_ℝ =
      8 * T₁ * t₁ * t₂ +
      4 * T₀ * r₁ * r₂ * Real.cos (2 * (φ₁ - φ₂)) +
      4 * R₀ * r₁ * r₂ * Real.cos (2 * (2 * Φ₀ - φ₁ - φ₂)) +
      8 * R₁ * t₁ * r₂ * Real.cos (2 * (Φ₁ - φ₂)) +
      8 * R₁ * t₂ * r₁ * Real.cos (2 * (Φ₁ - φ₁)) := by
  rw [frobenius_real_inner_eq_sum_mul]
  have hc_diff : Real.cos (2 * (φ₁ - φ₂)) =
      Real.cos (2 * φ₁) * Real.cos (2 * φ₂) + Real.sin (2 * φ₁) * Real.sin (2 * φ₂) := by
    rw [show 2 * (φ₁ - φ₂) = 2 * φ₁ - 2 * φ₂ by ring, Real.cos_sub]
  have hc_mix : Real.cos (2 * (2 * Φ₀ - φ₁ - φ₂)) =
      Real.cos (4 * Φ₀) * (Real.cos (2 * φ₁) * Real.cos (2 * φ₂) -
        Real.sin (2 * φ₁) * Real.sin (2 * φ₂)) +
      Real.sin (4 * Φ₀) * (Real.sin (2 * φ₁) * Real.cos (2 * φ₂) +
        Real.cos (2 * φ₁) * Real.sin (2 * φ₂)) := by
    have h1 : 2 * (2 * Φ₀ - φ₁ - φ₂) = 4 * Φ₀ - (2 * φ₁ + 2 * φ₂) := by ring
    rw [h1, Real.cos_sub, Real.cos_add, Real.sin_add]
  have hc_p1 : Real.cos (2 * (Φ₁ - φ₁)) =
      Real.cos (2 * Φ₁) * Real.cos (2 * φ₁) + Real.sin (2 * Φ₁) * Real.sin (2 * φ₁) := by
    rw [show 2 * (Φ₁ - φ₁) = 2 * Φ₁ - 2 * φ₁ by ring, Real.cos_sub]
  have hc_p2 : Real.cos (2 * (Φ₁ - φ₂)) =
      Real.cos (2 * Φ₁) * Real.cos (2 * φ₂) + Real.sin (2 * Φ₁) * Real.sin (2 * φ₂) := by
    rw [show 2 * (Φ₁ - φ₂) = 2 * Φ₁ - 2 * φ₂ by ring, Real.cos_sub]
  simp only [Fin.sum_univ_two, applyMatrix_apply, polarSymmMatrix2_zero_zero,
    polarSymmMatrix2_zero_one, polarSymmMatrix2_one_zero, polarSymmMatrix2_one_one,
    polarFourthOrder, sub_zero, hc_diff, hc_mix, hc_p1, hc_p2]
  ring

/-- Quadratic stored energy `⟪L, T : L⟫_ℝ` of a symmetric `2 × 2` tensor `L` under a Verchery
polar fourth-order tensor `T` at `θ = 0`. -/
theorem frobenius_inner_polarSymmMatrix2_self_polarFourthOrder
    (t r φ T₀ T₁ R₀ R₁ Φ₀ Φ₁ : ℝ) :
    ⟪polarSymmMatrix2 t r φ 0,
      applyMatrix (polarFourthOrder T₀ T₁ R₀ R₁ Φ₀ Φ₁ 0) (polarSymmMatrix2 t r φ 0)⟫_ℝ =
      4 * (2 * T₁ * t ^ 2 + (T₀ + R₀ * Real.cos (4 * (Φ₀ - φ))) * r ^ 2 +
        4 * R₁ * t * r * Real.cos (2 * (Φ₁ - φ))) := by
  rw [frobenius_inner_polarSymmMatrix2_applyMatrix_polarFourthOrder]
  have h0 : 2 * (φ - φ) = 0 := by ring
  have h4 : 2 * (2 * Φ₀ - φ - φ) = 4 * (Φ₀ - φ) := by ring
  rw [h0, Real.cos_zero, h4]
  ring

/-- Exact Hooke stored energy `hookeStoredEnergy` of a symmetric `2 × 2` matrix in polar
coordinates under a Verchery fourth-order tensor at `θ = 0`. -/
theorem hookeStoredEnergy_polarFourthOrder (t r φ T₀ T₁ R₀ R₁ Φ₀ Φ₁ : ℝ) :
    hookeStoredEnergy (polarFourthOrder T₀ T₁ R₀ R₁ Φ₀ Φ₁ 0) (polarSymmMatrix2 t r φ 0) =
      2 * (2 * T₁ * t ^ 2 + (T₀ + R₀ * Real.cos (4 * (Φ₀ - φ))) * r ^ 2 +
        4 * R₁ * t * r * Real.cos (2 * (Φ₁ - φ))) := by
  rw [hookeStoredEnergy_def, real_inner_comm,
    frobenius_inner_polarSymmMatrix2_self_polarFourthOrder]
  ring

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity witness: a completely anisotropic (`R₀ ≠ 0`, `R₁ ≠ 0`, `sin(4(Φ₀ - Φ₁)) ≠ 0`)
Hooke tensor and a nontrivial symmetric `2 × 2` matrix with polar representations. -/
theorem exists_anisotropic_polarFourthOrder_witness :
    ∃ (T₀ T₁ R₀ R₁ Φ₀ Φ₁ : ℝ),
      0 < T₀ ∧ 0 < T₁ ∧ 0 < R₀ ∧ 0 < R₁ ∧
      ¬ IsOrdinaryOrthotropic Φ₀ Φ₁ ∧
      ¬ IsR0Orthotropic R₀ ∧ ¬ IsSquareSymmetric R₁ ∧ ¬ IsPlanarIsotropic R₀ R₁ ∧
      IsHookeTensor (polarFourthOrder T₀ T₁ R₀ R₁ Φ₀ Φ₁ 0) := by
  refine ⟨90, 85, 45, 40, Real.pi / 3, Real.pi / 20, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, by simp, by simp, by simp, polarFourthOrder_isHookeTensor _ _ _ _ _ _ _⟩
  rw [isOrdinaryOrthotropic_iff]
  have harg : 4 * (Real.pi / 3 - Real.pi / 20) = 2 * Real.pi / 15 + Real.pi := by ring
  rw [harg, Real.sin_add_pi]
  intro hneg
  have hpos : 0 < Real.sin (2 * Real.pi / 15) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith

/-- Sharpness witness: ordinary orthotropy holds at `Φ₀ - Φ₁ = π / 4` (`k = 1`) and fails at
`Φ₀ - Φ₁ = π / 8`. -/
theorem ordinaryOrthotropic_pi_div_four_and_not_pi_div_eight :
    IsOrdinaryOrthotropic (Real.pi / 4) 0 ∧ ¬ IsOrdinaryOrthotropic (Real.pi / 8) 0 := by
  constructor
  · exact isOrdinaryOrthotropic_of_eq_mul_pi_div_four 1 (by ring)
  · rw [isOrdinaryOrthotropic_iff, show 4 * (Real.pi / 8 - 0) = Real.pi / 2 by ring,
      Real.sin_pi_div_two]
    norm_num

end PlanarFourthOrder

end Elasticity
