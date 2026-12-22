/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PaperLib.LinearAlgebra.Matrix.Woodbury

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multidimensional Complex Quadratic Fractional Transform and MMSE–SINR Variational Identities

This module develops the multidimensional complex quadratic fractional transform, the linear
minimum mean-square error (MMSE) quadratic form, the Sherman–Morrison MMSE–SINR identity, and the
companion scalar variational transforms over `ℝ` and `ℂ` (`[RCLike 𝕜]`):

1. **Multidimensional complex quadratic fractional transform (`Matrix.quadFracTransform`)**:
   for `a χ : n → 𝕜` and `B : Matrix n n 𝕜` positive definite, completing the square in the
   energy norm yields the exact residual identity
   `quadFracTransform a χ B + Re((χ - B⁻¹ a)ᴴ B (χ - B⁻¹ a)) = Re(aᴴ B⁻¹ a)` and the unique
   global maximizer `χ = B⁻¹ *ᵥ a`.
2. **MMSE quadratic form & Sherman–Morrison MMSE–SINR identity (`Matrix.mseQuadForm`)**:
   for `B.PosDef` and `C := B + a aᴴ`, `mseQuadForm a u B = 1 - quadFracTransform a u C`, so its
   unique global minimizer is `u = C⁻¹ *ᵥ a` with minimum value
   `1 - Re(aᴴ C⁻¹ a) = (1 + Re(aᴴ B⁻¹ a))⁻¹ > 0` (via `Matrix.PosDef.inv_add_vecMulVec_self_star`
   from `PaperLib.LinearAlgebra.Matrix.Woodbury`).
3. **Scalar variational transforms (`Optimization`)**:
   weighted MMSE log-barrier duality (`Optimization.wmseScalar`), scalar quadratic fractional
   transform (`Optimization.scalarQuadFrac`), and log-ratio Lagrangian transform
   (`Optimization.scalarLogFrac`) with sharp attainment and global extremum characterizations.

## Main declarations

- **Complex quadratic fractional transform**: `Matrix.quadFracTransform`,
  `Matrix.quadFracTransform_def`, `Matrix.quadFracTransform_apply`,
  `Matrix.re_star_dotProduct_inv_mulVec_nonneg`, `Matrix.quadFracTransform_add_residual_eq`,
  `Matrix.quadFracTransform_le`, `Matrix.quadFracTransform_eq_iff`,
  `Matrix.isGreatest_quadFracTransform`.
- **MMSE quadratic form & MMSE–SINR identity**: `Matrix.mseQuadForm`, `Matrix.mseQuadForm_def`,
  `Matrix.mseQuadForm_apply`, `Matrix.mseQuadForm_nonneg`,
  `Matrix.mseQuadForm_eq_one_sub_quadFracTransform`, `Matrix.mseQuadForm_eq_add_residual`,
  `Matrix.le_mseQuadForm`, `Matrix.mseQuadForm_eq_iff`, `Matrix.isLeast_mseQuadForm`,
  `Matrix.one_sub_re_star_dotProduct_inv_add_vecMulVec`,
  `Matrix.one_sub_re_star_dotProduct_inv_add_vecMulVec_pos`,
  `Matrix.isLeast_mseQuadForm_inv_one_add`.
- **Scalar variational transforms**: `Optimization.wmseScalar`, `Optimization.wmseScalar_def`,
  `Optimization.wmseScalar_apply`, `Optimization.log_le_wmseScalar`,
  `Optimization.wmseScalar_eq_log_iff`, `Optimization.isLeast_wmseScalar`,
  `Optimization.isLeast_wmseScalar_inv_one_add`, `Optimization.scalarQuadFrac`,
  `Optimization.scalarQuadFrac_def`, `Optimization.scalarQuadFrac_apply`,
  `Optimization.scalarQuadFrac_le`, `Optimization.scalarQuadFrac_eq_iff`,
  `Optimization.isGreatest_scalarQuadFrac`, `Optimization.scalarLogFrac`,
  `Optimization.scalarLogFrac_def`, `Optimization.scalarLogFrac_apply`,
  `Optimization.scalarLogFrac_le`, `Optimization.scalarLogFrac_eq_iff`,
  `Optimization.isGreatest_scalarLogFrac`.

## References

* Ahmad Ali Khan, Raviraj Adve, *Percentile Optimization in Wireless Networks- Part II:
  Beamforming for Cell-Edge Throughput Maximization*, arXiv:2403.16343 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

namespace Matrix

/-! ### 1. Multidimensional Complex Quadratic Fractional Transform -/

section QuadFrac

/-- **Multidimensional complex quadratic fractional transform**:
`2 * Re(χᴴ a) - Re(χᴴ B χ)` for vectors `a χ : n → 𝕜` and matrix `B : Matrix n n 𝕜`. -/
def quadFracTransform {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]
    (a χ : n → 𝕜) (B : Matrix n n 𝕜) : ℝ :=
  2 * RCLike.re (star χ ⬝ᵥ a) - RCLike.re (star χ ⬝ᵥ (B *ᵥ χ))

/-- Definitional unfolding of `quadFracTransform`. -/
theorem quadFracTransform_def {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]
    (a χ : n → 𝕜) (B : Matrix n n 𝕜) :
    quadFracTransform a χ B =
      2 * RCLike.re (star χ ⬝ᵥ a) - RCLike.re (star χ ⬝ᵥ (B *ᵥ χ)) := by
  rw [quadFracTransform]

/-- Unfolding lemma for `quadFracTransform`. -/
theorem quadFracTransform_apply {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]
    (a χ : n → 𝕜) (B : Matrix n n 𝕜) :
    quadFracTransform a χ B =
      2 * RCLike.re (star χ ⬝ᵥ a) - RCLike.re (star χ ⬝ᵥ (B *ᵥ χ)) := by
  rw [quadFracTransform_def]

section QuadFracPosDef

open scoped ComplexOrder

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- For a positive-definite matrix `B`, the inverse quadratic form `Re(aᴴ B⁻¹ a)` is
nonnegative. -/
theorem re_star_dotProduct_inv_mulVec_nonneg {B : Matrix n n 𝕜} (hB : B.PosDef) (a : n → 𝕜) :
    0 ≤ RCLike.re (star a ⬝ᵥ (B⁻¹ *ᵥ a)) :=
  hB.inv.posSemidef.re_dotProduct_nonneg a

/-- **Completion-of-the-square residual identity** for the multidimensional complex quadratic
fractional transform when `B.PosDef`. -/
theorem quadFracTransform_add_residual_eq {B : Matrix n n 𝕜} (hB : B.PosDef) (a χ : n → 𝕜) :
    quadFracTransform a χ B +
      RCLike.re (star (χ - B⁻¹ *ᵥ a) ⬝ᵥ (B *ᵥ (χ - B⁻¹ *ᵥ a))) =
        RCLike.re (star a ⬝ᵥ (B⁻¹ *ᵥ a)) := by
  set χ₀ : n → 𝕜 := B⁻¹ *ᵥ a
  have hBχ₀ : B *ᵥ χ₀ = a := by
    simp only [χ₀, mulVec_mulVec]
    rw [Matrix.mul_nonsing_inv _ (B.isUnit_iff_isUnit_det.mp hB.isUnit), one_mulVec]
  have hcross : RCLike.re (star χ₀ ⬝ᵥ (B *ᵥ χ)) = RCLike.re (star χ ⬝ᵥ a) := by
    have hcomm := hB.isHermitian.star_dotProduct_mulVec_comm χ χ₀
    rw [hBχ₀] at hcomm
    rw [← hcomm, RCLike.star_def, RCLike.conj_re]
  have hself : RCLike.re (star χ₀ ⬝ᵥ a) = RCLike.re (star a ⬝ᵥ χ₀) := by
    rw [Matrix.star_dotProduct, RCLike.star_def, RCLike.conj_re]
  have hexp :
      star (χ - χ₀) ⬝ᵥ (B *ᵥ (χ - χ₀)) =
        star χ ⬝ᵥ (B *ᵥ χ) - star χ ⬝ᵥ a - star χ₀ ⬝ᵥ (B *ᵥ χ) + star χ₀ ⬝ᵥ a := by
    rw [star_sub, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hBχ₀]
    ring
  rw [quadFracTransform_def, hexp]
  simp only [map_add, map_sub, hcross, hself]
  ring

/-- Global upper bound for `quadFracTransform a χ B` when `B.PosDef`. -/
theorem quadFracTransform_le {B : Matrix n n 𝕜} (hB : B.PosDef) (a χ : n → 𝕜) :
    quadFracTransform a χ B ≤ RCLike.re (star a ⬝ᵥ (B⁻¹ *ᵥ a)) := by
  have hres := quadFracTransform_add_residual_eq hB a χ
  have hnonneg : 0 ≤ RCLike.re (star (χ - B⁻¹ *ᵥ a) ⬝ᵥ (B *ᵥ (χ - B⁻¹ *ᵥ a))) :=
    hB.posSemidef.re_dotProduct_nonneg _
  linarith

/-- Unique maximizer characterization: `quadFracTransform a χ B = Re(aᴴ B⁻¹ a)` if and only if
`χ = B⁻¹ *ᵥ a`. -/
theorem quadFracTransform_eq_iff {B : Matrix n n 𝕜} (hB : B.PosDef) (a χ : n → 𝕜) :
    quadFracTransform a χ B = RCLike.re (star a ⬝ᵥ (B⁻¹ *ᵥ a)) ↔ χ = B⁻¹ *ᵥ a := by
  constructor
  · intro heq
    by_contra hne
    have hpos := hB.re_dotProduct_pos (sub_ne_zero.mpr hne)
    have hres := quadFracTransform_add_residual_eq hB a χ
    linarith
  · rintro rfl
    have hres := quadFracTransform_add_residual_eq hB a (B⁻¹ *ᵥ a)
    simpa [sub_self, mulVec_zero, dotProduct_zero, map_zero] using hres

/-- Global maximum attainment for `quadFracTransform a · B` on `n → 𝕜`. -/
theorem isGreatest_quadFracTransform {B : Matrix n n 𝕜} (hB : B.PosDef) (a : n → 𝕜) :
    IsGreatest (Set.range fun χ : n → 𝕜 ↦ quadFracTransform a χ B)
      (RCLike.re (star a ⬝ᵥ (B⁻¹ *ᵥ a))) := by
  refine ⟨⟨B⁻¹ *ᵥ a, (quadFracTransform_eq_iff hB a (B⁻¹ *ᵥ a)).mpr rfl⟩, ?_⟩
  rintro y ⟨χ, rfl⟩
  exact quadFracTransform_le hB a χ

end QuadFracPosDef

end QuadFrac

/-! ### 2. MMSE Quadratic Form and Sherman–Morrison MMSE–SINR Identity -/

section MMSE

/-- **MMSE quadratic form**: `‖1 - uᴴ a‖ ^ 2 + Re(uᴴ B u)` for filter vector `u`, signal vector
`a`, and interference-plus-noise covariance matrix `B`. -/
def mseQuadForm {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]
    (a u : n → 𝕜) (B : Matrix n n 𝕜) : ℝ :=
  ‖1 - star u ⬝ᵥ a‖ ^ 2 + RCLike.re (star u ⬝ᵥ (B *ᵥ u))

/-- Definitional unfolding of `mseQuadForm`. -/
theorem mseQuadForm_def {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]
    (a u : n → 𝕜) (B : Matrix n n 𝕜) :
    mseQuadForm a u B = ‖1 - star u ⬝ᵥ a‖ ^ 2 + RCLike.re (star u ⬝ᵥ (B *ᵥ u)) := by
  rw [mseQuadForm]

/-- Unfolding lemma for `mseQuadForm`. -/
theorem mseQuadForm_apply {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]
    (a u : n → 𝕜) (B : Matrix n n 𝕜) :
    mseQuadForm a u B = ‖1 - star u ⬝ᵥ a‖ ^ 2 + RCLike.re (star u ⬝ᵥ (B *ᵥ u)) := by
  rw [mseQuadForm_def]

section MMSESemidef

open scoped ComplexOrder

/-- Nonnegativity of `mseQuadForm` when `B.PosSemidef`. -/
theorem mseQuadForm_nonneg {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]
    {B : Matrix n n 𝕜} (hB : B.PosSemidef) (a u : n → 𝕜) :
    0 ≤ mseQuadForm a u B := by
  rw [mseQuadForm_def]
  exact add_nonneg (sq_nonneg _) (hB.re_dotProduct_nonneg u)

end MMSESemidef

private lemma re_norm_one_sub_sq {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    ‖1 - z‖ ^ 2 = 1 - 2 * RCLike.re z + ‖z‖ ^ 2 := by
  have h1 : ((‖1 - z‖ ^ 2 : ℝ) : 𝕜) = (1 - z) * star (1 - z) := by
    rw [RCLike.ofReal_pow, RCLike.star_def, RCLike.mul_conj]
  have h2 : (1 - z) * star (1 - z) = 1 - z - star z + ((‖z‖ ^ 2 : ℝ) : 𝕜) := by
    rw [star_sub, star_one]
    have hz : z * star z = ((‖z‖ ^ 2 : ℝ) : 𝕜) := by
      rw [RCLike.ofReal_pow, RCLike.star_def, RCLike.mul_conj]
    calc
      (1 - z) * (1 - star z) = 1 - z - star z + z * star z := by ring
      _ = 1 - z - star z + ((‖z‖ ^ 2 : ℝ) : 𝕜) := by rw [hz]
  have hre := congrArg RCLike.re (h1.trans h2)
  simp only [RCLike.ofReal_re, map_add, map_sub, RCLike.one_re, RCLike.star_def,
    RCLike.conj_re] at hre
  linarith

/-- Exact bridge between the MMSE quadratic form and the rank-one augmented quadratic fractional
transform: `mseQuadForm a u B = 1 - quadFracTransform a u (B + vecMulVec a (star a))`. -/
theorem mseQuadForm_eq_one_sub_quadFracTransform {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]
    (a u : n → 𝕜) (B : Matrix n n 𝕜) :
    mseQuadForm a u B = 1 - quadFracTransform a u (B + vecMulVec a (star a)) := by
  set z : 𝕜 := star u ⬝ᵥ a
  have hvec : (B + vecMulVec a (star a)) *ᵥ u = B *ᵥ u + (star z) • a := by
    rw [add_mulVec, vecMulVec_mulVec, op_smul_eq_smul, Matrix.star_dotProduct]
  have hquad : RCLike.re (star u ⬝ᵥ ((B + vecMulVec a (star a)) *ᵥ u)) =
      RCLike.re (star u ⬝ᵥ (B *ᵥ u)) + ‖z‖ ^ 2 := by
    rw [hvec, dotProduct_add, dotProduct_smul, smul_eq_mul, map_add]
    have hzz : star z * z = ((‖z‖ ^ 2 : ℝ) : 𝕜) := by
      rw [RCLike.ofReal_pow, RCLike.star_def, RCLike.conj_mul]
    rw [hzz, RCLike.ofReal_re]
  rw [mseQuadForm_def, quadFracTransform_def, hquad, re_norm_one_sub_sq z]
  ring

section MMSEPosDef

open scoped ComplexOrder

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- **MMSE completion-of-the-square identity** relative to `C := B + vecMulVec a (star a)` when
`B.PosDef`. -/
theorem mseQuadForm_eq_add_residual {B : Matrix n n 𝕜} (hB : B.PosDef) (a u : n → 𝕜) :
    mseQuadForm a u B =
      (1 - RCLike.re (star a ⬝ᵥ ((B + vecMulVec a (star a))⁻¹ *ᵥ a))) +
        RCLike.re (star (u - (B + vecMulVec a (star a))⁻¹ *ᵥ a) ⬝ᵥ
          ((B + vecMulVec a (star a)) *ᵥ (u - (B + vecMulVec a (star a))⁻¹ *ᵥ a))) := by
  have hC : (B + vecMulVec a (star a)).PosDef := hB.add_vecMulVec_self_star a
  have hq := quadFracTransform_add_residual_eq hC a u
  rw [mseQuadForm_eq_one_sub_quadFracTransform]
  linarith

/-- Global lower bound on `mseQuadForm a u B` when `B.PosDef`. -/
theorem le_mseQuadForm {B : Matrix n n 𝕜} (hB : B.PosDef) (a u : n → 𝕜) :
    1 - RCLike.re (star a ⬝ᵥ ((B + vecMulVec a (star a))⁻¹ *ᵥ a)) ≤ mseQuadForm a u B := by
  have hC : (B + vecMulVec a (star a)).PosDef := hB.add_vecMulVec_self_star a
  rw [mseQuadForm_eq_one_sub_quadFracTransform]
  linarith [quadFracTransform_le hC a u]

/-- Unique minimizer characterization for `mseQuadForm a u B` when `B.PosDef`. -/
theorem mseQuadForm_eq_iff {B : Matrix n n 𝕜} (hB : B.PosDef) (a u : n → 𝕜) :
    mseQuadForm a u B = 1 - RCLike.re (star a ⬝ᵥ ((B + vecMulVec a (star a))⁻¹ *ᵥ a)) ↔
      u = (B + vecMulVec a (star a))⁻¹ *ᵥ a := by
  have hC : (B + vecMulVec a (star a)).PosDef := hB.add_vecMulVec_self_star a
  rw [mseQuadForm_eq_one_sub_quadFracTransform, ← quadFracTransform_eq_iff hC a u]
  constructor <;> intro h <;> linarith

/-- Global minimum attainment for `mseQuadForm a · B` on `n → 𝕜`. -/
theorem isLeast_mseQuadForm {B : Matrix n n 𝕜} (hB : B.PosDef) (a : n → 𝕜) :
    IsLeast (Set.range fun u : n → 𝕜 ↦ mseQuadForm a u B)
      (1 - RCLike.re (star a ⬝ᵥ ((B + vecMulVec a (star a))⁻¹ *ᵥ a))) := by
  refine ⟨⟨(B + vecMulVec a (star a))⁻¹ *ᵥ a, (mseQuadForm_eq_iff hB a _).mpr rfl⟩, ?_⟩
  rintro y ⟨u, rfl⟩
  exact le_mseQuadForm hB a u

/-- **Sherman–Morrison MMSE–SINR identity**: for `B.PosDef` and `a : n → 𝕜`,
`1 - Re(aᴴ (B + a aᴴ)⁻¹ a) = (1 + Re(aᴴ B⁻¹ a))⁻¹`. -/
theorem one_sub_re_star_dotProduct_inv_add_vecMulVec {B : Matrix n n 𝕜} (hB : B.PosDef)
    (a : n → 𝕜) :
    1 - RCLike.re (star a ⬝ᵥ ((B + vecMulVec a (star a))⁻¹ *ᵥ a)) =
      (1 + RCLike.re (star a ⬝ᵥ (B⁻¹ *ᵥ a)))⁻¹ := by
  have hSM := hB.inv_add_vecMulVec_self_star a
  set q : 𝕜 := star a ⬝ᵥ (B⁻¹ *ᵥ a)
  set r : ℝ := RCLike.re q
  have him : RCLike.im q = 0 := hB.inv.isHermitian.im_star_dotProduct_mulVec_self a
  have hqr : q = (r : 𝕜) := by
    rw [← RCLike.re_add_im q, him, RCLike.ofReal_zero, zero_mul, add_zero]
  have hr_nonneg : 0 ≤ r := re_star_dotProduct_inv_mulVec_nonneg hB a
  have h1r_pos : 0 < 1 + r := by linarith
  have h1q_ne : (1 + q : 𝕜) ≠ 0 := by
    rw [hqr, ← RCLike.ofReal_one, ← RCLike.ofReal_add, RCLike.ofReal_ne_zero]
    exact h1r_pos.ne'
  have hdot_left : (star a ᵥ* B⁻¹) ⬝ᵥ a = q := by
    rw [← Matrix.dotProduct_mulVec]
  have hvec : (B + vecMulVec a (star a))⁻¹ *ᵥ a =
      B⁻¹ *ᵥ a - (1 + q)⁻¹ • (q • (B⁻¹ *ᵥ a)) := by
    rw [hSM, sub_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, hdot_left]
  have hquad : star a ⬝ᵥ ((B + vecMulVec a (star a))⁻¹ *ᵥ a) = q - (1 + q)⁻¹ * (q * q) := by
    rw [hvec, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hid : 1 - (q - (1 + q)⁻¹ * (q * q)) = (1 + q)⁻¹ := by
    field_simp [h1q_ne]
    ring
  have hre_inv : RCLike.re ((1 + q)⁻¹) = (1 + r)⁻¹ := by
    rw [hqr, ← RCLike.ofReal_one, ← RCLike.ofReal_add, ← map_inv₀ (algebraMap ℝ 𝕜),
      RCLike.algebraMap_eq_ofReal, RCLike.ofReal_re]
  calc
    1 - RCLike.re (star a ⬝ᵥ ((B + vecMulVec a (star a))⁻¹ *ᵥ a))
        = RCLike.re (1 - star a ⬝ᵥ ((B + vecMulVec a (star a))⁻¹ *ᵥ a)) := by
          rw [map_sub, RCLike.one_re]
    _ = RCLike.re (1 - (q - (1 + q)⁻¹ * (q * q))) := by rw [hquad]
    _ = RCLike.re ((1 + q)⁻¹) := by rw [hid]
    _ = (1 + r)⁻¹ := hre_inv

/-- Strict positivity of the MMSE value `1 - Re(aᴴ (B + a aᴴ)⁻¹ a)`. -/
theorem one_sub_re_star_dotProduct_inv_add_vecMulVec_pos {B : Matrix n n 𝕜} (hB : B.PosDef)
    (a : n → 𝕜) :
    0 < 1 - RCLike.re (star a ⬝ᵥ ((B + vecMulVec a (star a))⁻¹ *ᵥ a)) := by
  rw [one_sub_re_star_dotProduct_inv_add_vecMulVec hB a]
  have hr := re_star_dotProduct_inv_mulVec_nonneg hB a
  positivity

/-- MMSE–SINR form of global minimum attainment for `mseQuadForm a · B` when `B.PosDef`. -/
theorem isLeast_mseQuadForm_inv_one_add {B : Matrix n n 𝕜} (hB : B.PosDef) (a : n → 𝕜) :
    IsLeast (Set.range fun u : n → 𝕜 ↦ mseQuadForm a u B)
      (1 + RCLike.re (star a ⬝ᵥ (B⁻¹ *ᵥ a)))⁻¹ := by
  rw [← one_sub_re_star_dotProduct_inv_add_vecMulVec hB a]
  exact isLeast_mseQuadForm hB a

end MMSEPosDef

end MMSE

end Matrix

namespace Optimization

/-! ### 3. Scalar Variational Transforms -/

section ScalarVariational

/-- **Weighted MMSE scalar surrogate**: `w * e - Real.log w - 1` for weight `w > 0` and error
`e > 0`, minimized at `w = e⁻¹` with value `Real.log e`. -/
def wmseScalar (w e : ℝ) : ℝ :=
  w * e - Real.log w - 1

/-- Definitional unfolding of `wmseScalar`. -/
theorem wmseScalar_def (w e : ℝ) : wmseScalar w e = w * e - Real.log w - 1 := by
  rw [wmseScalar]

/-- Unfolding lemma for `wmseScalar`. -/
theorem wmseScalar_apply (w e : ℝ) : wmseScalar w e = w * e - Real.log w - 1 := by
  rw [wmseScalar_def]

/-- Lower bound `Real.log e ≤ wmseScalar w e` for `0 < e` and `0 < w`. -/
theorem log_le_wmseScalar {w e : ℝ} (he : 0 < e) (hw : 0 < w) :
    Real.log e ≤ wmseScalar w e := by
  have h := Real.log_le_sub_one_of_pos (mul_pos hw he)
  rw [Real.log_mul hw.ne' he.ne'] at h
  rw [wmseScalar_def]
  linarith

/-- Unique minimizer characterization for `wmseScalar`: for `0 < e` and `0 < w`,
`wmseScalar w e = Real.log e ↔ w = e⁻¹`. -/
theorem wmseScalar_eq_log_iff {w e : ℝ} (he : 0 < e) (hw : 0 < w) :
    wmseScalar w e = Real.log e ↔ w = e⁻¹ := by
  constructor
  · intro h
    rw [wmseScalar_def] at h
    by_contra hne
    have hmul_ne : w * e ≠ 1 := fun h1 ↦ hne (eq_inv_of_mul_eq_one_left h1)
    have hlt := Real.log_lt_sub_one_of_pos (mul_pos hw he) hmul_ne
    rw [Real.log_mul hw.ne' he.ne'] at hlt
    linarith
  · rintro rfl
    rw [wmseScalar_def, inv_mul_cancel₀ he.ne', Real.log_inv]
    ring

/-- Global minimum attainment for `w ↦ wmseScalar w e` on `(0, +∞)`. -/
theorem isLeast_wmseScalar {e : ℝ} (he : 0 < e) :
    IsLeast ((fun w ↦ wmseScalar w e) '' Set.Ioi 0) (Real.log e) := by
  refine ⟨⟨e⁻¹, inv_pos.mpr he, (wmseScalar_eq_log_iff he (inv_pos.mpr he)).mpr rfl⟩, ?_⟩
  rintro y ⟨w, hw, rfl⟩
  exact log_le_wmseScalar he hw

/-- Weighted MMSE variational representation of `-Real.log (1 + s)` for `0 ≤ s`. -/
theorem isLeast_wmseScalar_inv_one_add {s : ℝ} (hs : 0 ≤ s) :
    IsLeast ((fun w ↦ wmseScalar w (1 + s)⁻¹) '' Set.Ioi 0) (-Real.log (1 + s)) := by
  have he : 0 < (1 + s)⁻¹ := inv_pos.mpr (by linarith)
  simpa only [Real.log_inv] using isLeast_wmseScalar he

/-- **Scalar quadratic fractional transform**: `2 * x * Real.sqrt a - x ^ 2 * b`, whose global
maximum over `x : ℝ` for `0 ≤ a` and `0 < b` equals `a / b`. -/
def scalarQuadFrac (a b x : ℝ) : ℝ :=
  2 * x * Real.sqrt a - x ^ 2 * b

/-- Definitional unfolding of `scalarQuadFrac`. -/
theorem scalarQuadFrac_def (a b x : ℝ) :
    scalarQuadFrac a b x = 2 * x * Real.sqrt a - x ^ 2 * b := by
  rw [scalarQuadFrac]

/-- Unfolding lemma for `scalarQuadFrac`. -/
theorem scalarQuadFrac_apply (a b x : ℝ) :
    scalarQuadFrac a b x = 2 * x * Real.sqrt a - x ^ 2 * b := by
  rw [scalarQuadFrac_def]

/-- Upper bound `scalarQuadFrac a b x ≤ a / b` for `0 ≤ a` and `0 < b`. -/
theorem scalarQuadFrac_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (x : ℝ) :
    scalarQuadFrac a b x ≤ a / b := by
  have hres : b * (x - Real.sqrt a / b) ^ 2 = a / b - scalarQuadFrac a b x := by
    rw [scalarQuadFrac_def]
    field_simp [hb.ne']
    nlinarith [Real.sq_sqrt ha]
  have hnonneg : 0 ≤ b * (x - Real.sqrt a / b) ^ 2 := mul_nonneg hb.le (sq_nonneg _)
  linarith

/-- Unique maximizer characterization for `scalarQuadFrac`: for `0 ≤ a` and `0 < b`,
`scalarQuadFrac a b x = a / b ↔ x = Real.sqrt a / b`. -/
theorem scalarQuadFrac_eq_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (x : ℝ) :
    scalarQuadFrac a b x = a / b ↔ x = Real.sqrt a / b := by
  have hres : b * (x - Real.sqrt a / b) ^ 2 = a / b - scalarQuadFrac a b x := by
    rw [scalarQuadFrac_def]
    field_simp [hb.ne']
    nlinarith [Real.sq_sqrt ha]
  constructor
  · intro h
    have hzero : (x - Real.sqrt a / b) ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  · rintro rfl
    rw [sub_self, sq, mul_zero, mul_zero] at hres
    linarith

/-- Global maximum attainment for `x ↦ scalarQuadFrac a b x` on `ℝ`. -/
theorem isGreatest_scalarQuadFrac {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    IsGreatest (Set.range (scalarQuadFrac a b)) (a / b) := by
  refine ⟨⟨Real.sqrt a / b, (scalarQuadFrac_eq_iff ha hb _).mpr rfl⟩, ?_⟩
  rintro y ⟨x, rfl⟩
  exact scalarQuadFrac_le ha hb x

/-- **Scalar log-fractional transform**: `-x * b + Real.log (x * (a + b)) + 1`, whose global
maximum over `x > 0` for `0 ≤ a` and `0 < b` equals `Real.log (1 + a / b)`. -/
def scalarLogFrac (a b x : ℝ) : ℝ :=
  -x * b + Real.log (x * (a + b)) + 1

/-- Definitional unfolding of `scalarLogFrac`. -/
theorem scalarLogFrac_def (a b x : ℝ) :
    scalarLogFrac a b x = -x * b + Real.log (x * (a + b)) + 1 := by
  rw [scalarLogFrac]

/-- Unfolding lemma for `scalarLogFrac`. -/
theorem scalarLogFrac_apply (a b x : ℝ) :
    scalarLogFrac a b x = -x * b + Real.log (x * (a + b)) + 1 := by
  rw [scalarLogFrac_def]

/-- Upper bound `scalarLogFrac a b x ≤ Real.log (1 + a / b)` for `0 ≤ a`, `0 < b`, and `0 < x`. -/
theorem scalarLogFrac_le {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hx : 0 < x) :
    scalarLogFrac a b x ≤ Real.log (1 + a / b) := by
  have h1 : 0 < 1 + a / b := by positivity
  have hmul : x * (a + b) = (x * b) * (1 + a / b) := by
    field_simp [hb.ne']
    ring
  have hlog : Real.log (x * (a + b)) = Real.log (x * b) + Real.log (1 + a / b) := by
    rw [hmul, Real.log_mul (mul_pos hx hb).ne' h1.ne']
  have hineq := Real.log_le_sub_one_of_pos (mul_pos hx hb)
  rw [scalarLogFrac_def, hlog]
  linarith

/-- Unique maximizer characterization for `scalarLogFrac`: for `0 ≤ a`, `0 < b`, and `0 < x`,
`scalarLogFrac a b x = Real.log (1 + a / b) ↔ x = b⁻¹`. -/
theorem scalarLogFrac_eq_iff {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hx : 0 < x) :
    scalarLogFrac a b x = Real.log (1 + a / b) ↔ x = b⁻¹ := by
  have h1 : 0 < 1 + a / b := by positivity
  have hmul : x * (a + b) = (x * b) * (1 + a / b) := by
    field_simp [hb.ne']
    ring
  have hlog : Real.log (x * (a + b)) = Real.log (x * b) + Real.log (1 + a / b) := by
    rw [hmul, Real.log_mul (mul_pos hx hb).ne' h1.ne']
  constructor
  · intro h
    rw [scalarLogFrac_def, hlog] at h
    by_contra hne
    have hmul_ne : x * b ≠ 1 := fun h1' ↦ hne (eq_inv_of_mul_eq_one_left h1')
    have hlt := Real.log_lt_sub_one_of_pos (mul_pos hx hb) hmul_ne
    linarith
  · rintro rfl
    rw [scalarLogFrac_def, hlog, neg_mul, inv_mul_cancel₀ hb.ne', Real.log_one]
    ring

/-- Global maximum attainment for `x ↦ scalarLogFrac a b x` on `(0, +∞)`. -/
theorem isGreatest_scalarLogFrac {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    IsGreatest ((fun x ↦ scalarLogFrac a b x) '' Set.Ioi 0) (Real.log (1 + a / b)) := by
  refine ⟨⟨b⁻¹, inv_pos.mpr hb, (scalarLogFrac_eq_iff ha hb (inv_pos.mpr hb)).mpr rfl⟩, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  exact scalarLogFrac_le ha hb hx

end ScalarVariational

end Optimization
