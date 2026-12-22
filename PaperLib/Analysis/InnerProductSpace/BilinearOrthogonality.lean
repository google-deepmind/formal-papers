/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.NormAttainmentSet
public import PaperLib.Analysis.NormedSpace.ContinuousMapOrthogonality
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Sphere-Product Restrictions and Isometric Riesz Representation of Bilinear Forms

This module provides unit-sphere product restrictions, bilinear norm-attainment sets, and
isometric Fréchet--Riesz representations for bounded bilinear maps `Φ : X →L[𝕜] Y →L[𝕜] Z` and
real Hilbert-space bilinear forms. All results are proved unconditionally under standard Lean
axioms.

Restricting `Φ` to the product of unit spheres
`Metric.sphere (0 : X) 1 × Metric.sphere (0 : Y) 1` defines
`ContinuousLinearMap.restrictSphereProd`, which preserves norms on proper normed spaces
(`ContinuousLinearMap.norm_restrictSphereProd`) and matches the bilinear norm-attainment set
`ContinuousLinearMap.bilinNormAttainmentSet`. Over `ℝ`, Mathlib's `ContinuousLinearMap.toSesqForm`
defines an unconditional linear isometry
`ContinuousLinearMap.toSesqFormₗᵢ : (E₂ →L[ℝ] E₁) →ₗᵢ[ℝ] (E₁ →L[ℝ] E₂ →L[ℝ] ℝ)` on seminormed
inner product spaces, upgrading via Fréchet--Riesz duality to a linear isometric equivalence
`ContinuousLinearMap.toSesqFormₗᵢEquiv` when `E₁` is complete, while Cauchy--Schwarz rigidity
characterizes `(toSesqForm A).bilinNormAttainmentSet` in terms of `A.normAttainmentSet`
(`ContinuousLinearMap.mem_bilinNormAttainmentSet_toSesqForm_iff`).

## Main definitions

* `ContinuousLinearMap.restrictSphereProd`: restriction of a continuous bilinear map
  `Φ : X →L[𝕜] Y →L[𝕜] Z` to the product of unit spheres
  `Metric.sphere (0 : X) 1 × Metric.sphere (0 : Y) 1`.
* `ContinuousLinearMap.bilinNormAttainmentSet`: the set of unit-vector pairs `(x, y)` attaining
  `‖Φ x y‖ = ‖Φ‖`.
* `ContinuousLinearMap.toSesqFormₗᵢ`: `ContinuousLinearMap.toSesqForm` over `ℝ` bundled as a
  linear isometry `(E₂ →L[ℝ] E₁) →ₗᵢ[ℝ] (E₁ →L[ℝ] E₂ →L[ℝ] ℝ)`.
* `ContinuousLinearMap.toSesqFormₗᵢEquiv`: Fréchet--Riesz linear isometric equivalence
  `(E₂ →L[ℝ] E₁) ≃ₗᵢ[ℝ] (E₁ →L[ℝ] E₂ →L[ℝ] ℝ)` when `E₁` is a complete real Hilbert space.

## Main results

* `ContinuousLinearMap.norm_restrictSphereProd`,
  `ContinuousLinearMap.mem_normAttainmentSet_restrictSphereProd_iff`,
  `ContinuousLinearMap.bilinNormAttainmentSet_nonempty`: uniform-norm preservation and existence
  of bilinear norm-attaining pairs on proper nontrivial spaces.
* `ContinuousLinearMap.toSesqForm_apply_apply`, `ContinuousLinearMap.norm_toSesqForm_real`,
  `ContinuousLinearMap.inner_toSesqFormₗᵢEquiv_symm_right`,
  `ContinuousLinearMap.norm_toSesqFormₗᵢEquiv_symm`: isometric Fréchet--Riesz representation of
  bounded real bilinear forms.
* `ContinuousLinearMap.mem_bilinNormAttainmentSet_toSesqForm_iff`,
  `ContinuousLinearMap.bilinNormAttainmentSet_toSesqForm_eq`: Cauchy--Schwarz rigidity
  characterizing `(toSesqForm A).bilinNormAttainmentSet` via `A.normAttainmentSet` for `A ≠ 0`.
* `ContinuousLinearMap.norm_toSesqForm_id_l2Nat`,
  `ContinuousLinearMap.not_mem_bilinNormAttainmentSet_zero_id_real`: infinite-dimensional
  `ℓ²(ℕ, ℝ)` Riesz witness and `A = 0` sharpness witness.

## References

* R. A. Ryan, *Introduction to Tensor Products of Banach Spaces*, Springer, London, 2002,
  `doi:10.1007/978-1-4471-3903-4`.
* J. B. Conway, *A Course in Functional Analysis*, Springer, New York, 1985,
  `doi:10.1007/978-1-4757-3828-5`.
* S. Lang, *Real and Functional Analysis*, Springer, New York, 1993,
  `doi:10.1007/978-1-4612-0897-6`.
* W. Schachermayer, *Norm attaining operators on some classical Banach spaces*, Pacific J. Math.
  **105** (1983), no. 2, 427–438, `doi:10.2140/pjm.1983.105.427`.
* J. Johnson and J. Wolfe, *Norm attaining operators*, Studia Math. **65** (1979), no. 1, 7–19,
  `doi:10.4064/sm-65-1-7-19`.
* M. Jiménez Sevilla and R. Payá, *Norm attaining multilinear forms and polynomials on preduals of
  Lorentz sequence spaces*, Studia Math. **127** (1998), no. 2, 99–112,
  `doi:10.4064/sm-127-2-99-112`.
* Saikat Roy, Tanusri Senapati, Debmalya Sain, *Orthogonality of bilinear forms and application
  to matrices*, arXiv:2407.13713 (2024) (source licensed under CC BY 4.0).

## Tags

bilinear form, norm attainment, unit sphere, Fréchet--Riesz representation, inner product space,
Cauchy--Schwarz rigidity
-/

public section

noncomputable section

open scoped RealInnerProductSpace InnerProductSpace

namespace ContinuousLinearMap

/-! ### Section 1: Bounded bilinear maps on unit-sphere products -/

section RestrictSphereProd

variable {𝕜 X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- Restrict a continuous bilinear map `Φ : X →L[𝕜] Y →L[𝕜] Z` to the product of the unit
spheres `Metric.sphere (0 : X) 1 × Metric.sphere (0 : Y) 1` as a continuous map. -/
@[expose] def restrictSphereProd (Φ : X →L[𝕜] Y →L[𝕜] Z) :
    C(Metric.sphere (0 : X) 1 × Metric.sphere (0 : Y) 1, Z) :=
  ⟨fun p ↦ Φ p.1.val p.2.val,
    Φ.continuous₂.comp (continuous_subtypeVal.prodMap continuous_subtypeVal)⟩

/-- Definitional equality for `ContinuousLinearMap.restrictSphereProd`. -/
theorem restrictSphereProd_def (Φ : X →L[𝕜] Y →L[𝕜] Z) :
    Φ.restrictSphereProd =
      ⟨fun p ↦ Φ p.1.val p.2.val,
        Φ.continuous₂.comp (continuous_subtypeVal.prodMap continuous_subtypeVal)⟩ :=
  rfl

/-- Evaluation of `ContinuousLinearMap.restrictSphereProd` on a pair of unit vectors. -/
@[simp, grind =]
theorem restrictSphereProd_apply (Φ : X →L[𝕜] Y →L[𝕜] Z)
    (p : Metric.sphere (0 : X) 1 × Metric.sphere (0 : Y) 1) :
    Φ.restrictSphereProd p = Φ p.1.val p.2.val :=
  rfl

/-- Restriction to the unit-sphere product distributes over addition. -/
@[simp]
theorem restrictSphereProd_add (Φ Ψ : X →L[𝕜] Y →L[𝕜] Z) :
    (Φ + Ψ).restrictSphereProd = Φ.restrictSphereProd + Ψ.restrictSphereProd := by
  ext p
  simp

/-- Restriction to the unit-sphere product commutes with negation. -/
@[simp]
theorem restrictSphereProd_neg (Φ : X →L[𝕜] Y →L[𝕜] Z) :
    (-Φ).restrictSphereProd = -Φ.restrictSphereProd := by
  ext p
  simp

/-- Restriction to the unit-sphere product commutes with scalar multiplication. -/
@[simp]
theorem restrictSphereProd_smul {R : Type*} [Monoid R] [DistribMulAction R Z]
    [SMulCommClass 𝕜 R Z] [ContinuousConstSMul R Z] (c : R) (Φ : X →L[𝕜] Y →L[𝕜] Z) :
    (c • Φ).restrictSphereProd = c • Φ.restrictSphereProd := by
  ext p
  simp

end RestrictSphereProd

section BilinNormAttainment

variable {𝕜 X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- The **bilinear norm-attainment set** of a continuous bilinear map `Φ : X →L[𝕜] Y →L[𝕜] Z`,
consisting of all pairs `(x, y)` of unit vectors achieving `‖Φ x y‖ = ‖Φ‖`. -/
@[expose] def bilinNormAttainmentSet (Φ : X →L[𝕜] Y →L[𝕜] Z) : Set (X × Y) :=
  {p : X × Y | p.1 ∈ Metric.sphere (0 : X) 1 ∧ p.2 ∈ Metric.sphere (0 : Y) 1 ∧ ‖Φ p.1 p.2‖ = ‖Φ‖}

/-- Definitional equality for `ContinuousLinearMap.bilinNormAttainmentSet`. -/
theorem bilinNormAttainmentSet_def (Φ : X →L[𝕜] Y →L[𝕜] Z) :
    Φ.bilinNormAttainmentSet =
      {p : X × Y | p.1 ∈ Metric.sphere (0 : X) 1 ∧ p.2 ∈ Metric.sphere (0 : Y) 1 ∧
        ‖Φ p.1 p.2‖ = ‖Φ‖} :=
  rfl

/-- Membership characterization for `ContinuousLinearMap.bilinNormAttainmentSet` in terms of
norms. -/
@[simp, grind =]
theorem mem_bilinNormAttainmentSet_iff (Φ : X →L[𝕜] Y →L[𝕜] Z) {p : X × Y} :
    p ∈ Φ.bilinNormAttainmentSet ↔ ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ‖Φ p.1 p.2‖ = ‖Φ‖ := by
  simp [bilinNormAttainmentSet]

/-- Membership characterization for `ContinuousLinearMap.bilinNormAttainmentSet` via unit
spheres. -/
theorem mem_bilinNormAttainmentSet_iff_mem_sphere (Φ : X →L[𝕜] Y →L[𝕜] Z) {p : X × Y} :
    p ∈ Φ.bilinNormAttainmentSet ↔
      p.1 ∈ Metric.sphere (0 : X) 1 ∧ p.2 ∈ Metric.sphere (0 : Y) 1 ∧ ‖Φ p.1 p.2‖ = ‖Φ‖ :=
  Iff.rfl

/-- Negating the first argument preserves membership in `bilinNormAttainmentSet`. -/
theorem neg_left_mem_bilinNormAttainmentSet_iff (Φ : X →L[𝕜] Y →L[𝕜] Z) {x : X} {y : Y} :
    (-x, y) ∈ Φ.bilinNormAttainmentSet ↔ (x, y) ∈ Φ.bilinNormAttainmentSet := by
  simp

/-- Negating the second argument preserves membership in `bilinNormAttainmentSet`. -/
theorem neg_right_mem_bilinNormAttainmentSet_iff (Φ : X →L[𝕜] Y →L[𝕜] Z) {x : X} {y : Y} :
    (x, -y) ∈ Φ.bilinNormAttainmentSet ↔ (x, y) ∈ Φ.bilinNormAttainmentSet := by
  simp

/-- Negating a continuous bilinear map leaves its bilinear norm-attainment set unchanged. -/
theorem bilinNormAttainmentSet_neg (Φ : X →L[𝕜] Y →L[𝕜] Z) :
    (-Φ).bilinNormAttainmentSet = Φ.bilinNormAttainmentSet := by
  ext p
  rw [mem_bilinNormAttainmentSet_iff, mem_bilinNormAttainmentSet_iff, neg_apply, neg_apply,
    norm_neg, opNorm_neg]

end BilinNormAttainment

private lemma inv_norm_smul_mem_sphere {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {x : X} (hx : x ≠ 0) :
    ((‖x‖⁻¹ : ℝ) : 𝕜) • x ∈ Metric.sphere (0 : X) 1 := by
  have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [mem_sphere_zero_iff_norm, norm_smul, RCLike.norm_ofReal,
    abs_of_pos (inv_pos.mpr hxp), inv_mul_cancel₀ hxp.ne']

section ProperNormBridge

variable {𝕜 X Y Z : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [ProperSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [ProperSpace Y]
  [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- On proper normed spaces `X` and `Y`, restricting `Φ : X →L[𝕜] Y →L[𝕜] Z` to the unit-sphere
product preserves its norm. -/
theorem norm_restrictSphereProd (Φ : X →L[𝕜] Y →L[𝕜] Z) : ‖Φ.restrictSphereProd‖ = ‖Φ‖ := by
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le Φ.restrictSphereProd (norm_nonneg Φ)).mpr fun p ↦ ?_
    have hp1 : ‖p.1.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.1.property
    have hp2 : ‖p.2.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.2.property
    simpa [hp1, hp2] using Φ.le_opNorm₂ p.1.val p.2.val
  · refine Φ.opNorm_le_bound₂ (norm_nonneg Φ.restrictSphereProd) fun x y ↦ ?_
    by_cases hx : x = 0
    · simp [hx]
    · by_cases hy : y = 0
      · simp [hy]
      · have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have hyp : 0 < ‖y‖ := norm_pos_iff.mpr hy
        let ux : Metric.sphere (0 : X) 1 := ⟨((‖x‖⁻¹ : ℝ) : 𝕜) • x, inv_norm_smul_mem_sphere hx⟩
        let uy : Metric.sphere (0 : Y) 1 := ⟨((‖y‖⁻¹ : ℝ) : 𝕜) • y, inv_norm_smul_mem_sphere hy⟩
        have hbound : ‖Φ ux.val uy.val‖ ≤ ‖Φ.restrictSphereProd‖ :=
          Φ.restrictSphereProd.norm_coe_le_norm (ux, uy)
        have hnorm_uv : ‖Φ ux.val uy.val‖ = ‖x‖⁻¹ * (‖y‖⁻¹ * ‖Φ x y‖) := by
          simp only [ux, uy, map_smul, smul_apply, norm_smul, RCLike.norm_ofReal,
            abs_of_pos (inv_pos.mpr hxp), abs_of_pos (inv_pos.mpr hyp)]
          ring
        calc
          ‖Φ x y‖ = ‖Φ ux.val uy.val‖ * ‖x‖ * ‖y‖ := by
            rw [hnorm_uv]
            field_simp [hxp.ne', hyp.ne']
          _ ≤ ‖Φ.restrictSphereProd‖ * ‖x‖ * ‖y‖ := by gcongr

/-- A pair of sphere elements attains the uniform norm of `Φ.restrictSphereProd` if and only if
the underlying vectors belong to `Φ.bilinNormAttainmentSet`. -/
theorem mem_normAttainmentSet_restrictSphereProd_iff (Φ : X →L[𝕜] Y →L[𝕜] Z)
    {p : Metric.sphere (0 : X) 1 × Metric.sphere (0 : Y) 1} :
    p ∈ Φ.restrictSphereProd.normAttainmentSet ↔
      (p.1.val, p.2.val) ∈ Φ.bilinNormAttainmentSet := by
  rw [ContinuousMap.mem_normAttainmentSet_iff, norm_restrictSphereProd,
    mem_bilinNormAttainmentSet_iff, restrictSphereProd_apply]
  exact ⟨fun h ↦ ⟨mem_sphere_zero_iff_norm.mp p.1.property,
      mem_sphere_zero_iff_norm.mp p.2.property, h⟩,
    fun h ↦ h.2.2⟩

/-- On proper nontrivial normed spaces `X` and `Y`, every continuous bilinear map
`Φ : X →L[𝕜] Y →L[𝕜] Z` attains its operator norm on the unit-sphere product. -/
theorem bilinNormAttainmentSet_nonempty [Nontrivial X] [Nontrivial Y] (Φ : X →L[𝕜] Y →L[𝕜] Z) :
    Φ.bilinNormAttainmentSet.Nonempty := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : Y)
  have : Nonempty (Metric.sphere (0 : X) 1) := ⟨⟨_, inv_norm_smul_mem_sphere (𝕜 := 𝕜) hx₀⟩⟩
  have : Nonempty (Metric.sphere (0 : Y) 1) := ⟨⟨_, inv_norm_smul_mem_sphere (𝕜 := 𝕜) hy₀⟩⟩
  obtain ⟨p, hp⟩ := ContinuousMap.normAttainmentSet_nonempty Φ.restrictSphereProd
  exact ⟨(p.1.val, p.2.val), (mem_normAttainmentSet_restrictSphereProd_iff Φ).mp hp⟩

end ProperNormBridge

/-! ### Section 2: Real inner-product `toSesqForm` isometric equivalence & norm attainment -/

section ToSesqFormIsometry

variable {E₁ E₂ : Type*}
  [SeminormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [SeminormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- Pointwise evaluation of the real bilinear form associated with `A : E₂ →L[ℝ] E₁` via
`ContinuousLinearMap.toSesqForm`. -/
theorem toSesqForm_apply_apply (A : E₂ →L[ℝ] E₁) (x : E₁) (y : E₂) :
    (ContinuousLinearMap.toSesqForm A : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) x y = ⟪x, A y⟫_ℝ :=
  rfl

/-- Over `ℝ`, `ContinuousLinearMap.toSesqForm` preserves operator norms unconditionally on
seminormed inner product spaces. -/
theorem norm_toSesqForm_real (A : E₂ →L[ℝ] E₁) :
    ‖(ContinuousLinearMap.toSesqForm A : E₁ →L[ℝ] E₂ →L[ℝ] ℝ)‖ = ‖A‖ := by
  let Φ : E₁ →L[ℝ] E₂ →L[ℝ] ℝ := ContinuousLinearMap.toSesqForm A
  refine le_antisymm ?_ ?_
  · refine Φ.opNorm_le_bound₂ (norm_nonneg A) fun x y ↦ ?_
    rw [Real.norm_eq_abs, toSesqForm_apply_apply]
    calc
      |⟪x, A y⟫_ℝ| ≤ ‖x‖ * ‖A y‖ := abs_real_inner_le_norm x (A y)
      _ ≤ ‖x‖ * (‖A‖ * ‖y‖) := mul_le_mul_of_nonneg_left (A.le_opNorm y) (norm_nonneg x)
      _ = ‖A‖ * ‖x‖ * ‖y‖ := by ring
  · refine A.opNorm_le_bound (norm_nonneg Φ) fun y ↦ ?_
    by_cases hAy : ‖A y‖ = 0
    · rw [hAy]
      exact mul_nonneg (norm_nonneg Φ) (norm_nonneg y)
    · have hAy_pos : 0 < ‖A y‖ := lt_of_le_of_ne (norm_nonneg (A y)) (Ne.symm hAy)
      have hle := Φ.le_opNorm₂ (A y) y
      have hsq : ‖Φ (A y) y‖ = ‖A y‖ * ‖A y‖ := by
        rw [toSesqForm_apply_apply, real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _),
          sq]
      rw [hsq] at hle
      have hmul : ‖A y‖ * ‖A y‖ ≤ (‖Φ‖ * ‖y‖) * ‖A y‖ := by linarith
      exact le_of_mul_le_mul_right hmul hAy_pos

/-- `ContinuousLinearMap.toSesqForm` over `ℝ` bundled as a linear isometry
`(E₂ →L[ℝ] E₁) →ₗᵢ[ℝ] (E₁ →L[ℝ] E₂ →L[ℝ] ℝ)`. -/
@[expose] def toSesqFormₗᵢ : (E₂ →L[ℝ] E₁) →ₗᵢ[ℝ] (E₁ →L[ℝ] E₂ →L[ℝ] ℝ) :=
  { (ContinuousLinearMap.toSesqForm :
      (E₂ →L[ℝ] E₁) →L[ℝ] (E₁ →L[ℝ] E₂ →L[ℝ] ℝ)).toLinearMap with
    norm_map' := norm_toSesqForm_real }

/-- Evaluation of `ContinuousLinearMap.toSesqFormₗᵢ`. -/
@[simp]
theorem toSesqFormₗᵢ_apply (A : E₂ →L[ℝ] E₁) :
    (toSesqFormₗᵢ (E₁ := E₁) (E₂ := E₂) A) =
      (ContinuousLinearMap.toSesqForm A : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) :=
  rfl

end ToSesqFormIsometry

section ToSesqFormEquiv

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [SeminormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- **Fréchet--Riesz isometric equivalence for bounded real bilinear forms**: when `E₁` is a
complete real Hilbert space, `ContinuousLinearMap.toSesqForm` is a linear isometric equivalence
`(E₂ →L[ℝ] E₁) ≃ₗᵢ[ℝ] (E₁ →L[ℝ] E₂ →L[ℝ] ℝ)`. -/
@[expose] def toSesqFormₗᵢEquiv : (E₂ →L[ℝ] E₁) ≃ₗᵢ[ℝ] (E₁ →L[ℝ] E₂ →L[ℝ] ℝ) where
  toLinearMap := (toSesqFormₗᵢ (E₁ := E₁) (E₂ := E₂)).toLinearMap
  invFun Φ := (InnerProductSpace.toDual ℝ E₁).symm.toLinearIsometry.toContinuousLinearMap.comp
    Φ.flip
  left_inv A := by
    ext y
    refine ext_inner_right ℝ fun x ↦ ?_
    dsimp [toSesqFormₗᵢ]
    rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.flip_apply,
      toSesqForm_apply_apply, real_inner_comm]
  right_inv Φ := by
    ext x y
    change ⟪x, (InnerProductSpace.toDual ℝ E₁).symm (Φ.flip y)⟫_ℝ = Φ x y
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.flip_apply]
  norm_map' := norm_toSesqForm_real

/-- Forward application of `ContinuousLinearMap.toSesqFormₗᵢEquiv`. -/
@[simp]
theorem toSesqFormₗᵢEquiv_apply (A : E₂ →L[ℝ] E₁) :
    toSesqFormₗᵢEquiv (E₁ := E₁) (E₂ := E₂) A =
      (ContinuousLinearMap.toSesqForm A : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) :=
  rfl

/-- Applying `ContinuousLinearMap.toSesqForm` to `toSesqFormₗᵢEquiv.symm Φ` recovers `Φ`. -/
@[simp]
theorem toSesqForm_toSesqFormₗᵢEquiv_symm (Φ : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) :
    (ContinuousLinearMap.toSesqForm (toSesqFormₗᵢEquiv.symm Φ) : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) = Φ :=
  toSesqFormₗᵢEquiv.apply_symm_apply Φ

/-- Inner-product representation of a bounded real bilinear form via `toSesqFormₗᵢEquiv.symm`. -/
theorem inner_toSesqFormₗᵢEquiv_symm_right (Φ : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) (x : E₁) (y : E₂) :
    ⟪x, toSesqFormₗᵢEquiv.symm Φ y⟫_ℝ = Φ x y := by
  rw [← toSesqForm_apply_apply, toSesqForm_toSesqFormₗᵢEquiv_symm]

/-- The Riesz operator `toSesqFormₗᵢEquiv.symm Φ` has the same operator norm as `Φ`. -/
theorem norm_toSesqFormₗᵢEquiv_symm (Φ : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) :
    ‖toSesqFormₗᵢEquiv.symm Φ‖ = ‖Φ‖ :=
  toSesqFormₗᵢEquiv.symm.norm_map Φ

end ToSesqFormEquiv

section BilinNormAttainmentToSesqForm

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- **Cauchy--Schwarz rigidity for the bilinear norm-attainment set of `toSesqForm A`**: for a
nonzero bounded operator `A : E₂ →L[ℝ] E₁`, a pair `p = (x, y)` lies in
`(toSesqForm A).bilinNormAttainmentSet` if and only if `y ∈ A.normAttainmentSet` and
`x = ± ‖A‖⁻¹ • A y`. -/
theorem mem_bilinNormAttainmentSet_toSesqForm_iff {A : E₂ →L[ℝ] E₁} (hA : A ≠ 0) {p : E₁ × E₂} :
    p ∈ (ContinuousLinearMap.toSesqForm A : E₁ →L[ℝ] E₂ →L[ℝ] ℝ).bilinNormAttainmentSet ↔
      p.2 ∈ A.normAttainmentSet ∧ (p.1 = ‖A‖⁻¹ • A p.2 ∨ p.1 = -(‖A‖⁻¹ • A p.2)) := by
  rw [mem_bilinNormAttainmentSet_iff_mem_sphere, toSesqForm_apply_apply, norm_toSesqForm_real,
    Real.norm_eq_abs]
  exact A.mem_sphere_and_abs_inner_eq_opNorm_iff hA

/-- Set-equality form of `mem_bilinNormAttainmentSet_toSesqForm_iff`. -/
theorem bilinNormAttainmentSet_toSesqForm_eq {A : E₂ →L[ℝ] E₁} (hA : A ≠ 0) :
    (ContinuousLinearMap.toSesqForm A : E₁ →L[ℝ] E₂ →L[ℝ] ℝ).bilinNormAttainmentSet =
      {(x, y) : E₁ × E₂ |
        y ∈ A.normAttainmentSet ∧ (x = ‖A‖⁻¹ • A y ∨ x = -(‖A‖⁻¹ • A y))} := by
  ext ⟨x, y⟩
  exact mem_bilinNormAttainmentSet_toSesqForm_iff hA

end BilinNormAttainmentToSesqForm

/-! ### Section 3: Nontrivial Hilbert-space and sharpness witnesses -/

section Witnesses

/-- Infinite-dimensional isometric norm equality, Fréchet--Riesz recovery, and bilinear norm
attainment witness on the Hilbert sequence space `lp (fun _ : ℕ ↦ ℝ) 2`: `toSesqForm (id ℝ H)`
has norm `1`, `toSesqFormₗᵢEquiv.symm (innerSL ℝ) = id ℝ H`, and `(e₁, e₁)` attains the norm of
`toSesqForm (id ℝ H)` while annihilating the `0`-coordinate rank-one form `toSesqForm B`. -/
theorem norm_toSesqForm_id_l2Nat :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let e₀ : H := lp.single 2 0 (1 : ℝ)
    let e₁ : H := lp.single 2 1 (1 : ℝ)
    let B : H →L[ℝ] H := (innerSL ℝ e₀).smulRight e₀
    ‖(ContinuousLinearMap.toSesqForm (ContinuousLinearMap.id ℝ H) : H →L[ℝ] H →L[ℝ] ℝ)‖ = 1 ∧
      toSesqFormₗᵢEquiv.symm (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ) = ContinuousLinearMap.id ℝ H ∧
      (e₁, e₁) ∈ (ContinuousLinearMap.toSesqForm (ContinuousLinearMap.id ℝ H) :
        H →L[ℝ] H →L[ℝ] ℝ).bilinNormAttainmentSet ∧
      (ContinuousLinearMap.toSesqForm B : H →L[ℝ] H →L[ℝ] ℝ) e₁ e₁ = 0 := by
  intro H e₀ e₁ B
  have hnorm_single : ∀ n : ℕ, ‖(lp.single 2 n (1 : ℝ) : H)‖ = 1 := fun n ↦ by
    rw [lp.norm_single (by norm_num)]
    norm_num
  have he₀_norm : ‖e₀‖ = 1 := hnorm_single 0
  have he₁_norm : ‖e₁‖ = 1 := hnorm_single 1
  have : Nontrivial H := ⟨⟨e₀, 0, fun h ↦ by
    rw [h, norm_zero] at he₀_norm
    norm_num at he₀_norm⟩⟩
  have hnorm_id : ‖ContinuousLinearMap.id ℝ H‖ = 1 := ContinuousLinearMap.norm_id
  have hnorm_sesq : ‖(ContinuousLinearMap.toSesqForm (ContinuousLinearMap.id ℝ H) :
      H →L[ℝ] H →L[ℝ] ℝ)‖ = 1 := by
    rw [norm_toSesqForm_real, hnorm_id]
  have hsymm : toSesqFormₗᵢEquiv.symm (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ) =
      ContinuousLinearMap.id ℝ H := by
    refine toSesqFormₗᵢEquiv.injective ?_
    rw [toSesqFormₗᵢEquiv.apply_symm_apply, toSesqFormₗᵢEquiv_apply]
    ext x y
    rfl
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by
    dsimp [e₀, e₁]
    rw [lp.inner_single_left, lp.coeFn_single, Pi.single_eq_of_ne (by decide), inner_zero_right]
  have hBe₁ : B e₁ = 0 := by
    simp [B, he₀₁]
  have hp_mem : (e₁, e₁) ∈ (ContinuousLinearMap.toSesqForm (ContinuousLinearMap.id ℝ H) :
      H →L[ℝ] H →L[ℝ] ℝ).bilinNormAttainmentSet := by
    rw [mem_bilinNormAttainmentSet_iff, toSesqForm_apply_apply, norm_toSesqForm_real, hnorm_id]
    refine ⟨he₁_norm, he₁_norm, ?_⟩
    simp [he₁_norm]
  exact ⟨hnorm_sesq, hsymm, hp_mem, by simp [hBe₁]⟩

/-- **Sharpness witness (`A = 0`)**: on `ℝ × ℝ`, the zero bilinear form `Φ₀ = 0` has
`Φ₀.bilinNormAttainmentSet = {1, -1} ×ˢ {1, -1}`, showing that the `A ≠ 0` formula
`{(± ‖A‖⁻¹ • A y, y) | y ∈ M_A}` cannot apply at `A = 0` (where
`(toSesqForm 0).bilinNormAttainmentSet` contains pairs `(x, y)` with `x ≠ 0`), and
`Ψ₁ = toSesqForm (id ℝ ℝ)` vanishes nowhere on `Φ₀.bilinNormAttainmentSet`. -/
theorem not_mem_bilinNormAttainmentSet_zero_id_real :
    let Φ₀ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := 0
    let Ψ₁ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
      ContinuousLinearMap.toSesqForm (ContinuousLinearMap.id ℝ ℝ)
    Φ₀.bilinNormAttainmentSet = ({1, -1} : Set ℝ) ×ˢ ({1, -1} : Set ℝ) ∧
      ∀ p ∈ Φ₀.bilinNormAttainmentSet, Ψ₁ p.1 p.2 ≠ 0 := by
  intro Φ₀ Ψ₁
  have hM : Φ₀.bilinNormAttainmentSet = ({1, -1} : Set ℝ) ×ˢ ({1, -1} : Set ℝ) := by
    ext ⟨x, y⟩
    simp [Φ₀, Real.norm_eq_abs, abs_eq zero_le_one]
  refine ⟨hM, fun p hp ↦ ?_⟩
  rw [hM] at hp
  rcases hp with ⟨hx, hy⟩
  have hx0 : p.1 ≠ 0 := by
    rcases hx with h | h <;> rw [h] <;> norm_num
  have hy0 : p.2 ≠ 0 := by
    rcases hy with h | h <;> rw [h] <;> norm_num
  rw [toSesqForm_apply_apply, ContinuousLinearMap.id_apply, Real.inner_apply]
  exact mul_ne_zero hx0 hy0

end Witnesses

end ContinuousLinearMap
