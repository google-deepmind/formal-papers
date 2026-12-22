module

public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.LinearAlgebra.Complex.Module
public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded

import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.TietzeExtension

/-!
# Kato's Inequality, Polar CFC Intertwining, and Kittaneh Numerical Radius Bounds

Hilbert-space operator inequalities built canonically on `ContinuousLinearMap.modulus`,
`ContinuousLinearMap.polarFactor`, `CFC.rpow`, `ContinuousLinearMap.numericalRadius`, and
`realPart`.

## Main declarations

- `InnerProductSpace.orthoDistSq` (with `_def`, `_nonneg`, `_le_norm_sq`, `_zero_left`,
  `_zero_right`, `_self`, `_eq_iInf_norm_sq`, `sqrt_orthoDistSq`),
  `InnerProductSpace.norm_sq_mul_norm_sq_sub_norm_inner_sq_eq`,
  `InnerProductSpace.orthoDistSq_eq_norm_sub_proj_sq`,
  `InnerProductSpace.norm_sq_mul_norm_sq_sub_norm_inner_sq_eq_orthoDistSq`,
  `InnerProductSpace.norm_inner_eq_norm_mul_norm_iff_orthoDistSq_eq_zero`,
  `InnerProductSpace.norm_inner_le_sub_orthoDistSq_div`,
  `InnerProductSpace.sub_orthoDistSq_div_mul_le_norm_mul_norm`.
- `InnerProductSpace.norm_inner_map_map_le_half_norm_sq_mul`,
  `ContinuousLinearMap.norm_inner_le_half_norm_mul_of_nonneg`.
- `ContinuousLinearMap.cfc_comp_eq_comp_cfc`, `ContinuousLinearMap.norm_polarFactor_le_one`,
  `ContinuousLinearMap.polarFactor_comp_cfc_modulus`,
  `ContinuousLinearMap.cfc_modulus_comp_adjoint_polarFactor`,
  `ContinuousLinearMap.polarFactor_comp_cfc_modulus_comp_adjoint_polarFactor`,
  `ContinuousLinearMap.norm_cfc_modulus_adjoint_polarFactor_apply`,
  `ContinuousLinearMap.polarFactor_comp_rpow_modulus`,
  `ContinuousLinearMap.rpow_modulus_comp_adjoint_polarFactor`,
  `ContinuousLinearMap.norm_rpow_modulus_adjoint_polarFactor_apply_le`,
  `ContinuousLinearMap.norm_rpow_modulus_adjoint_polarFactor_apply_of_pos`,
  `ContinuousLinearMap.polarFactor_comp_rpow_modulus_comp_adjoint_polarFactor_of_pos`,
  `ContinuousLinearMap.norm_rpow_apply_sq`,
  `ContinuousLinearMap.norm_rpow_le`, `ContinuousLinearMap.rpow_modulus_apply_eq_zero_iff`,
  `ContinuousLinearMap.rpow_add_of_nonneg`, `ContinuousLinearMap.modulus_one`,
  `ContinuousLinearMap.polarFactor_one`.
- `ContinuousLinearMap.norm_inner_le_norm_cfc_modulus_mul`,
  `ContinuousLinearMap.norm_inner_le_sqrt_re_inner_cfc_modulus`,
  `ContinuousLinearMap.norm_inner_le_norm_rpow_modulus_mul`,
  `ContinuousLinearMap.norm_inner_sq_le_re_inner_rpow_modulus_mul`.
- `ContinuousLinearMap.exists_norm_eq_one_tendsto_numericalRadius`,
  `ContinuousLinearMap.numericalRadius_eq_sSup_norm_realPart`,
  `ContinuousLinearMap.numericalRadius_le_half_norm_rpow_modulus_add`,
  `ContinuousLinearMap.numericalRadius_le_half_norm_modulus_add`,
  `ContinuousLinearMap.numericalRadius_le_sqrt_norm_smul_modulus_sq_add`,
  `ContinuousLinearMap.numericalRadius_le_sqrt_half_norm_modulus_sq_add`, and `Fin 2` witnesses.
-/

@[expose] public section

open Filter Topology
open scoped InnerProduct InnerProductSpace ComplexConjugate ComplexStarModule NNReal

/-! ### Orthogonal Distance to a Span and Kittaneh's Cauchy–Schwarz Refinement -/

namespace InnerProductSpace

section OrthoDist

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The squared distance from `x` to the one-dimensional span `𝕜 • y`, defined as
`⨅ c : 𝕜, ‖x - c • y‖ ^ 2`. -/
noncomputable def orthoDistSq (x y : E) : ℝ := ⨅ c : 𝕜, ‖x - c • y‖ ^ 2

lemma orthoDistSq_def (x y : E) : orthoDistSq (𝕜 := 𝕜) x y = ⨅ c : 𝕜, ‖x - c • y‖ ^ 2 := rfl

lemma orthoDistSq_eq_iInf_norm_sq (x y : E) :
    orthoDistSq (𝕜 := 𝕜) x y = ⨅ c : 𝕜, ‖x - c • y‖ ^ 2 := rfl

lemma orthoDistSq_nonneg (x y : E) : 0 ≤ orthoDistSq (𝕜 := 𝕜) x y :=
  Real.iInf_nonneg fun _ ↦ sq_nonneg _

lemma orthoDistSq_le_norm_sub_smul_sq (x y : E) (c : 𝕜) :
    orthoDistSq (𝕜 := 𝕜) x y ≤ ‖x - c • y‖ ^ 2 :=
  ciInf_le ⟨0, by rintro _ ⟨d, rfl⟩; exact sq_nonneg _⟩ c

lemma orthoDistSq_le_norm_sq (x y : E) : orthoDistSq (𝕜 := 𝕜) x y ≤ ‖x‖ ^ 2 := by
  simpa using orthoDistSq_le_norm_sub_smul_sq (𝕜 := 𝕜) x y 0

@[simp] lemma orthoDistSq_zero_left (y : E) : orthoDistSq (𝕜 := 𝕜) (0 : E) y = 0 :=
  le_antisymm (by simpa using orthoDistSq_le_norm_sq (𝕜 := 𝕜) (0 : E) y) (orthoDistSq_nonneg _ _)

@[simp] lemma orthoDistSq_zero_right (x : E) : orthoDistSq (𝕜 := 𝕜) x (0 : E) = ‖x‖ ^ 2 := by
  simp [orthoDistSq_def]

@[simp] lemma orthoDistSq_self (x : E) : orthoDistSq (𝕜 := 𝕜) x x = 0 :=
  le_antisymm (by simpa using orthoDistSq_le_norm_sub_smul_sq (𝕜 := 𝕜) x x 1)
    (orthoDistSq_nonneg _ _)

/-- The square root of `orthoDistSq x y` equals the infimum of distances `‖x - c • y‖`. -/
lemma sqrt_orthoDistSq (x y : E) : √(orthoDistSq (𝕜 := 𝕜) x y) = ⨅ c : 𝕜, ‖x - c • y‖ := by
  have hbdd : BddBelow (Set.range fun c : 𝕜 ↦ ‖x - c • y‖) :=
    ⟨0, by rintro _ ⟨c, rfl⟩; exact norm_nonneg _⟩
  set m : ℝ := ⨅ c : 𝕜, ‖x - c • y‖
  have hinf_nn : 0 ≤ m := Real.iInf_nonneg fun _ ↦ norm_nonneg _
  refine (Real.sqrt_eq_iff_eq_sq (orthoDistSq_nonneg (𝕜 := 𝕜) x y) hinf_nn).mpr <|
    le_antisymm ?_ (le_ciInf fun c ↦ pow_le_pow_left₀ hinf_nn (ciInf_le hbdd c) 2)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set d : ℝ := min 1 (ε / (2 * m + 1))
  have hd_pos : 0 < d := lt_min one_pos (div_pos hε (by linarith))
  have hd1 : d ≤ 1 := min_le_left _ _
  have hd_mul : d * (2 * m + 1) ≤ ε := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right m hd_pos)
  exact (orthoDistSq_le_norm_sub_smul_sq (𝕜 := 𝕜) x y c).trans <|
    (pow_le_pow_left₀ (norm_nonneg _) hc.le 2).trans (by nlinarith)

/-- **Algebraic translation invariance of the Cauchy–Schwarz deficit**: for all `x, y : E` and
`c : 𝕜`,
`‖x‖ ^ 2 * ‖y‖ ^ 2 - ‖⟪x, y⟫_𝕜‖ ^ 2 = ‖y‖ ^ 2 * ‖x - c • y‖ ^ 2 - ‖⟪y, x - c • y⟫_𝕜‖ ^ 2`. -/
theorem norm_sq_mul_norm_sq_sub_norm_inner_sq_eq (x y : E) (c : 𝕜) :
    ‖x‖ ^ 2 * ‖y‖ ^ 2 - ‖⟪x, y⟫_𝕜‖ ^ 2 =
      ‖y‖ ^ 2 * ‖x - c • y‖ ^ 2 - ‖⟪y, x - c • y⟫_𝕜‖ ^ 2 := by
  have h1 : ‖x - c • y‖ ^ 2 =
      ‖x‖ ^ 2 - 2 * RCLike.re (c * ⟪x, y⟫_𝕜) + ‖c‖ ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := 𝕜), inner_smul_right, norm_smul, mul_pow]
  have h2 : ‖⟪y, x - c • y⟫_𝕜‖ ^ 2 =
      ‖⟪x, y⟫_𝕜‖ ^ 2 - 2 * ‖y‖ ^ 2 * RCLike.re (c * ⟪x, y⟫_𝕜) + ‖c‖ ^ 2 * ‖y‖ ^ 4 := by
    have hinner : ⟪y, x - c • y⟫_𝕜 = ⟪y, x⟫_𝕜 - c * ((‖y‖ ^ 2 : ℝ) : 𝕜) := by
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
    rw [hinner, norm_sub_sq (𝕜 := 𝕜), norm_inner_symm y x, norm_mul, RCLike.norm_ofReal,
      abs_of_nonneg (sq_nonneg ‖y‖), mul_pow]
    have hre : RCLike.re ⟪⟪y, x⟫_𝕜, c * ((‖y‖ ^ 2 : ℝ) : 𝕜)⟫_𝕜 =
        ‖y‖ ^ 2 * RCLike.re (c * ⟪x, y⟫_𝕜) := by
      rw [RCLike.inner_apply, inner_conj_symm,
        show c * ((‖y‖ ^ 2 : ℝ) : 𝕜) * ⟪x, y⟫_𝕜 = ((‖y‖ ^ 2 : ℝ) : 𝕜) * (c * ⟪x, y⟫_𝕜) by ring,
        RCLike.re_ofReal_mul]
    rw [hre]; ring
  rw [h1, h2]; ring

private lemma inner_sub_proj_eq_zero {x y : E} (hy : y ≠ 0) :
    ⟪y, x - (⟪y, x⟫_𝕜 / ((‖y‖ ^ 2 : ℝ) : 𝕜)) • y⟫_𝕜 = 0 := by
  have hy2_ne : ((‖y‖ ^ 2 : ℝ) : 𝕜) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)
  rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
    div_mul_cancel₀ _ hy2_ne, sub_self]

/-- The infimum defining `orthoDistSq x y` is attained at the orthogonal projection coefficient
`c = ⟪y, x⟫_𝕜 / (‖y‖ ^ 2 : 𝕜)`. -/
theorem orthoDistSq_eq_norm_sub_proj_sq (x y : E) :
    orthoDistSq (𝕜 := 𝕜) x y = ‖x - (⟪y, x⟫_𝕜 / ((‖y‖ ^ 2 : ℝ) : 𝕜)) • y‖ ^ 2 := by
  by_cases hy : y = 0
  · simp [hy]
  · set c₀ : 𝕜 := ⟪y, x⟫_𝕜 / ((‖y‖ ^ 2 : ℝ) : 𝕜)
    have horth := inner_sub_proj_eq_zero (𝕜 := 𝕜) (x := x) hy
    refine le_antisymm (orthoDistSq_le_norm_sub_smul_sq (𝕜 := 𝕜) x y c₀) (le_ciInf fun c ↦ ?_)
    have hdiff : x - c • y = (x - c₀ • y) + (c₀ - c) • y := by rw [sub_smul]; abel
    have hcross : ⟪x - c₀ • y, (c₀ - c) • y⟫_𝕜 = 0 := by
      rw [inner_smul_right, ← inner_conj_symm, horth, map_zero, mul_zero]
    rw [hdiff, norm_add_sq (𝕜 := 𝕜), hcross, map_zero, mul_zero, add_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- Exact Cauchy–Schwarz deficit formula:
`‖x‖ ^ 2 * ‖y‖ ^ 2 - ‖⟪x, y⟫_𝕜‖ ^ 2 = ‖y‖ ^ 2 * orthoDistSq x y`. -/
theorem norm_sq_mul_norm_sq_sub_norm_inner_sq_eq_orthoDistSq (x y : E) :
    ‖x‖ ^ 2 * ‖y‖ ^ 2 - ‖⟪x, y⟫_𝕜‖ ^ 2 = ‖y‖ ^ 2 * orthoDistSq (𝕜 := 𝕜) x y := by
  by_cases hy : y = 0
  · simp [hy]
  · rw [orthoDistSq_eq_norm_sub_proj_sq (𝕜 := 𝕜) x y,
      norm_sq_mul_norm_sq_sub_norm_inner_sq_eq (𝕜 := 𝕜) x y (⟪y, x⟫_𝕜 / ((‖y‖ ^ 2 : ℝ) : 𝕜)),
      inner_sub_proj_eq_zero (𝕜 := 𝕜) hy, norm_zero, zero_pow two_ne_zero, sub_zero]

/-- For `y ≠ 0`, equality holds in Cauchy–Schwarz iff `orthoDistSq x y = 0`. -/
theorem norm_inner_eq_norm_mul_norm_iff_orthoDistSq_eq_zero {x y : E} (hy : y ≠ 0) :
    ‖⟪x, y⟫_𝕜‖ = ‖x‖ * ‖y‖ ↔ orthoDistSq (𝕜 := 𝕜) x y = 0 := by
  have hy_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
  have hdef := norm_sq_mul_norm_sq_sub_norm_inner_sq_eq_orthoDistSq (𝕜 := 𝕜) x y
  constructor
  · intro h
    exact (mul_eq_zero.mp (by rw [← hdef, h, mul_pow, sub_self])).resolve_left hy_pos.ne'
  · intro h
    rw [h, mul_zero, sub_eq_zero] at hdef
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
      (by rw [mul_pow, ← hdef])

/-- **Kittaneh's Cauchy–Schwarz refinement**: for `x ≠ 0` and every `y : E`,
`‖⟪x, y⟫_𝕜‖ ≤ (‖x‖ - orthoDistSq x y / (2 * ‖x‖)) * ‖y‖`. -/
theorem norm_inner_le_sub_orthoDistSq_div {x : E} (hx : x ≠ 0) (y : E) :
    ‖⟪x, y⟫_𝕜‖ ≤ (‖x‖ - orthoDistSq (𝕜 := 𝕜) x y / (2 * ‖x‖)) * ‖y‖ := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hd_le : orthoDistSq (𝕜 := 𝕜) x y ≤ ‖x‖ ^ 2 := orthoDistSq_le_norm_sq (𝕜 := 𝕜) x y
  have hrhs_nn : 0 ≤ ‖x‖ - orthoDistSq (𝕜 := 𝕜) x y / (2 * ‖x‖) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]; nlinarith
  have hsq : ‖⟪x, y⟫_𝕜‖ ^ 2 ≤ ((‖x‖ - orthoDistSq (𝕜 := 𝕜) x y / (2 * ‖x‖)) * ‖y‖) ^ 2 := by
    have hdef := norm_sq_mul_norm_sq_sub_norm_inner_sq_eq_orthoDistSq (𝕜 := 𝕜) x y
    have hsub : (‖x‖ - orthoDistSq (𝕜 := 𝕜) x y / (2 * ‖x‖)) ^ 2 =
        ‖x‖ ^ 2 - orthoDistSq (𝕜 := 𝕜) x y + (orthoDistSq (𝕜 := 𝕜) x y / (2 * ‖x‖)) ^ 2 := by
      field_simp; ring
    have hnn : 0 ≤ (orthoDistSq (𝕜 := 𝕜) x y / (2 * ‖x‖)) ^ 2 * ‖y‖ ^ 2 := by positivity
    rw [mul_pow, hsub]; linarith
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hrhs_nn (norm_nonneg _))).mp hsq

/-- The Kittaneh upper bound `(‖x‖ - orthoDistSq x y / (2 * ‖x‖)) * ‖y‖` never exceeds
`‖x‖ * ‖y‖`. -/
theorem sub_orthoDistSq_div_mul_le_norm_mul_norm (x y : E) :
    (‖x‖ - orthoDistSq (𝕜 := 𝕜) x y / (2 * ‖x‖)) * ‖y‖ ≤ ‖x‖ * ‖y‖ := by
  have hdiv_nn : 0 ≤ orthoDistSq (𝕜 := 𝕜) x y / (2 * ‖x‖) :=
    div_nonneg (orthoDistSq_nonneg (𝕜 := 𝕜) x y) (by positivity)
  nlinarith [norm_nonneg y]

end OrthoDist

/-! ### Dragomir's Inequality -/

section Dragomir

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- **Dragomir's inequality**: for every bounded linear operator `T : E →L[𝕜] F` and all
`x, y : E`, `‖⟪T x, T y⟫_𝕜‖ ≤ (‖T‖ ^ 2 / 2) * (‖⟪x, y⟫_𝕜‖ + ‖x‖ * ‖y‖)`. -/
theorem norm_inner_map_map_le_half_norm_sq_mul (T : E →L[𝕜] F) (x y : E) :
    ‖⟪T x, T y⟫_𝕜‖ ≤ (‖T‖ ^ 2 / 2) * (‖⟪x, y⟫_𝕜‖ + ‖x‖ * ‖y‖) := by
  by_cases hx : x = 0; · simp [hx]
  by_cases hy : y = 0; · simp [hy]
  set u : E := ((‖x‖ : 𝕜)⁻¹) • x
  set v : E := ((‖y‖ : 𝕜)⁻¹) • y
  have hnorm_unit : ∀ {z : E}, z ≠ 0 → ‖((‖z‖ : 𝕜)⁻¹) • z‖ = 1 := fun hz ↦ by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hu : ‖u‖ = 1 := hnorm_unit hx
  have hv : ‖v‖ = 1 := hnorm_unit hy
  obtain ⟨ω, hω_norm, hω_mul⟩ := RCLike.exists_norm_eq_mul_self ⟪T u, T v⟫_𝕜
  set w : E := ω • v
  have hw : ‖w‖ = 1 := by rw [norm_smul, hω_norm, hv, mul_one]
  have hre : RCLike.re ⟪T u, T w⟫_𝕜 = ‖⟪T u, T v⟫_𝕜‖ := by
    rw [show T w = ω • T v from T.map_smul ω v, inner_smul_right, ← hω_mul, RCLike.ofReal_re]
  have hpol : 4 * RCLike.re ⟪T u, T w⟫_𝕜 = ‖T (u + w)‖ ^ 2 - ‖T (u - w)‖ ^ 2 := by
    rw [map_add, map_sub, norm_add_sq (𝕜 := 𝕜), norm_sub_sq (𝕜 := 𝕜)]; ring
  have hT_add : ‖T (u + w)‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖u + w‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
  have huw : ‖u + w‖ ^ 2 ≤ 2 * (1 + ‖⟪u, v⟫_𝕜‖) := by
    rw [norm_add_sq (𝕜 := 𝕜), hu, hw, one_pow]
    have hre_le : RCLike.re ⟪u, w⟫_𝕜 ≤ ‖⟪u, v⟫_𝕜‖ :=
      (RCLike.re_le_norm _).trans_eq (by rw [inner_smul_right, norm_mul, hω_norm, one_mul])
    linarith
  have hunit : ‖⟪T u, T v⟫_𝕜‖ ≤ (‖T‖ ^ 2 / 2) * (‖⟪u, v⟫_𝕜‖ + 1) := by
    have hmul : ‖T‖ ^ 2 * ‖u + w‖ ^ 2 ≤ ‖T‖ ^ 2 * (2 * (1 + ‖⟪u, v⟫_𝕜‖)) :=
      mul_le_mul_of_nonneg_left huw (sq_nonneg _)
    linarith [sq_nonneg ‖T (u - w)‖]
  have hx_eq : x = (‖x‖ : 𝕜) • u := by
    rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast norm_ne_zero_iff.mpr hx : (‖x‖ : 𝕜) ≠ 0),
      one_smul]
  have hy_eq : y = (‖y‖ : 𝕜) • v := by
    rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast norm_ne_zero_iff.mpr hy : (‖y‖ : 𝕜) ≠ 0),
      one_smul]
  have hLHS : ‖⟪T x, T y⟫_𝕜‖ = ‖x‖ * ‖y‖ * ‖⟪T u, T v⟫_𝕜‖ := by
    rw [show T x = (‖x‖ : 𝕜) • T u by conv_lhs => rw [hx_eq]; exact T.map_smul _ _,
      show T y = (‖y‖ : 𝕜) • T v by conv_lhs => rw [hy_eq]; exact T.map_smul _ _,
      inner_smul_left, inner_smul_right, RCLike.conj_ofReal, ← mul_assoc, norm_mul, norm_mul,
      RCLike.norm_ofReal, RCLike.norm_ofReal, abs_norm, abs_norm]
  have hinner_uv : ‖⟪x, y⟫_𝕜‖ = ‖x‖ * ‖y‖ * ‖⟪u, v⟫_𝕜‖ := by
    conv_lhs => rw [hx_eq, hy_eq]
    rw [inner_smul_left, inner_smul_right, RCLike.conj_ofReal, ← mul_assoc, norm_mul, norm_mul,
      RCLike.norm_ofReal, RCLike.norm_ofReal, abs_norm, abs_norm]
  rw [hLHS, hinner_uv]
  linarith [mul_le_mul_of_nonneg_left hunit (mul_nonneg (norm_nonneg x) (norm_nonneg y))]

end Dragomir

end InnerProductSpace

namespace ContinuousLinearMap

section PositiveDragomir

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

attribute [local instance] realAlgebra realIsScalarTower

/-- **Positive-operator Dragomir–Sababheh inequality**: for any positive operator `X : E →L[𝕜] E`
on a complete Hilbert space and all `x, y : E`,
`‖⟪X x, y⟫_𝕜‖ ≤ (‖X‖ / 2) * (‖⟪x, y⟫_𝕜‖ + ‖x‖ * ‖y‖)`. -/
theorem norm_inner_le_half_norm_mul_of_nonneg {X : E →L[𝕜] E} (hX : 0 ≤ X) (x y : E) :
    ‖⟪X x, y⟫_𝕜‖ ≤ (‖X‖ / 2) * (‖⟪x, y⟫_𝕜‖ + ‖x‖ * ‖y‖) := by
  set S : E →L[𝕜] E := CFC.sqrt X
  have hS_sa : IsSelfAdjoint S := (CFC.sqrt_nonneg X).isSelfAdjoint
  have hS_sq : S ∘L S = X := CFC.sqrt_mul_sqrt_self X hX
  have hinner : ⟪X x, y⟫_𝕜 = ⟪S x, S y⟫_𝕜 := by
    rw [← hS_sq, comp_apply, hS_sa.isSymmetric.apply_clm (S x) y]
  have hS_norm_sq : ‖S‖ ^ 2 = ‖X‖ := by
    rw [sq, ← norm_adjoint_comp_self S, hS_sa.adjoint_eq, hS_sq]
  rw [hinner, ← hS_norm_sq]
  exact InnerProductSpace.norm_inner_map_map_le_half_norm_sq_mul S x y

end PositiveDragomir

/-! ### Functional-Calculus Intertwining and `CFC.rpow` Calculus -/

section PolarCFC

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private lemma continuousOn_rpow_Ici {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun r : ℝ ↦ r ^ t) (Set.Ici 0) :=
  continuousOn_id.rpow_const fun r hr ↦ by
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hr) with rfl | hpos
    · exact Or.inr ht
    · exact Or.inl hpos.ne'

omit [CompleteSpace E] [CompleteSpace F] in
private lemma aeval_comp_eq_comp_aeval {A : E →L[ℂ] E} {B : F →L[ℂ] F} {V : E →L[ℂ] F}
    (hV : V ∘L A = B ∘L V) (p : Polynomial ℝ) :
    V ∘L Polynomial.aeval A p = Polynomial.aeval B p ∘L V := by
  induction p using Polynomial.induction_on with
  | C r => ext x; simp [Algebra.algebraMap_eq_smul_one]
  | add p q hp hq => simp only [map_add, comp_add, add_comp, hp, hq]
  | monomial n r _ =>
    have hpow : ∀ k : ℕ, V ∘L (A ^ k) = (B ^ k) ∘L V := by
      intro k
      induction k with
      | zero => rw [pow_zero, pow_zero, one_def, comp_id, one_def, id_comp]
      | succ k ih =>
        calc V ∘L (A ^ (k + 1)) = (V ∘L (A ^ k)) ∘L A := by rw [pow_succ, mul_def, comp_assoc]
          _ = ((B ^ k) ∘L V) ∘L A := by rw [ih]
          _ = (B ^ k) ∘L (V ∘L A) := comp_assoc _ _ _
          _ = (B ^ k) ∘L (B ∘L V) := by rw [hV]
          _ = (B ^ (k + 1)) ∘L V := by rw [pow_succ, mul_def, comp_assoc]
    ext x
    simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, comp_apply, mul_def, smul_apply, one_apply_eq_self]
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
    exact congrArg (r • ·) (congrFun (congrArg DFunLike.coe (hpow (n + 1))) x)

private lemma spectrum_subset_Icc_of_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {M : ℝ} (hM : ‖A‖ ≤ M) : spectrum ℝ A ⊆ Set.Icc (-M) M := fun r hr ↦
  abs_le.mp <| (by simpa [Real.norm_eq_abs] using
    IsometricContinuousFunctionalCalculus.norm_spectrum_le (𝕜 := ℝ) A hr hA : |r| ≤ ‖A‖).trans hM

private lemma norm_cfc_sub_aeval_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    {g : C(ℝ, ℝ)} {p : Polynomial ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hp : ∀ r ∈ spectrum ℝ A, |p.eval r - g r| ≤ δ) :
    ‖cfc g A - Polynomial.aeval A p‖ ≤ δ := by
  rw [← cfc_polynomial p A hA, ← cfc_sub (fun r ↦ g r) (fun r ↦ p.eval r) A
    g.continuous.continuousOn p.continuous.continuousOn]
  exact norm_cfc_le hδ fun r hr ↦ by simpa [Real.norm_eq_abs, abs_sub_comm] using hp r hr

private lemma norm_cfc_apply_sq_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} {h : ℝ → ℝ} (hh : ContinuousOn h (spectrum ℝ A)) (z : H) :
    ‖cfc h A z‖ ^ 2 = RCLike.re ⟪cfc (fun t ↦ h t ^ 2) A z, z⟫_ℂ := by
  have hsa : IsSelfAdjoint (cfc h A) := cfc_predicate h A
  have hmul : cfc h A ∘L cfc h A = cfc (fun t ↦ h t ^ 2) A := by
    rw [← mul_def, ← cfc_mul h h A hh hh]
    exact cfc_congr fun r _ ↦ (sq (h r)).symm
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← hsa.isSymmetric.apply_clm _ _,
    ← comp_apply (f := cfc h A), hmul]

private lemma cfc_apply_eq_zero_of_apply_eq_zero {A : E →L[ℂ] E} (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} (hf : ContinuousOn f (spectrum ℝ A)) (hf0 : f 0 = 0)
    {x : E} (hx : A x = 0) : cfc f A x = 0 := by
  by_cases hx0 : x = 0; · simp [hx0]
  have h0_spec : (0 : ℝ) ∈ spectrum ℝ A := by
    rw [spectrum.zero_mem_iff]
    rintro ⟨u, rfl⟩
    have hid : u.inv (u.val x) = x := by rw [← comp_apply, ← mul_def, u.inv_val, one_apply_eq_self]
    exact hx0 (hid.symm.trans (by rw [hx, map_zero]))
  have hpoly : ∀ p : Polynomial ℝ, p.eval 0 = 0 → Polynomial.aeval A p x = 0 := fun p hp0 ↦ by
    have hconst : p.coeff 0 = 0 := (Polynomial.coeff_zero_eq_eval_zero p).trans hp0
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, sum_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk
    · simp [hconst]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      simp [Algebra.algebraMap_eq_smul_one, pow_succ, mul_def, comp_apply, hx]
  let fS : C((spectrum ℝ A : Set ℝ), ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hf⟩
  obtain ⟨g, hg⟩ := fS.exists_restrict_eq (spectrum.isClosed ℝ A)
  have hg_eq : ∀ r ∈ spectrum ℝ A, g r = f r := fun r hr ↦
    congrFun (congrArg DFunLike.coe hg) ⟨r, hr⟩
  have hg0 : g 0 = 0 := (hg_eq 0 h0_spec).trans hf0
  rw [cfc_congr (g := g) fun r hr ↦ (hg_eq r hr).symm]
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  rw [zero_add]
  have hsub := spectrum_subset_Icc_of_le hA (le_add_of_nonneg_right zero_le_one)
  set δ : ℝ := ε / (2 * (‖x‖ + 1))
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-(‖A‖ + 1)) (‖A‖ + 1) g
    g.continuous.continuousOn δ (div_pos hε (by positivity))
  set q : Polynomial ℝ := p - Polynomial.C (p.eval 0)
  have hnorm_diff : ‖cfc g A - Polynomial.aeval A q‖ ≤ 2 * δ :=
    norm_cfc_sub_aeval_le hA (by positivity) fun r hr ↦ by
      have hp0 : |p.eval 0| < δ := by simpa [hg0] using hp 0 (hsub h0_spec)
      rw [show q.eval r - g r = (p.eval r - g r) - p.eval 0 by simp [q]; ring]
      exact (abs_sub _ _).trans (by linarith [hp r (hsub hr)])
  calc ‖cfc g A x‖
      = ‖(cfc g A - Polynomial.aeval A q) x‖ := by rw [sub_apply, hpoly q (by simp [q]), sub_zero]
    _ ≤ ‖cfc g A - Polynomial.aeval A q‖ * ‖x‖ := le_opNorm _ _
    _ ≤ 2 * δ * ‖x‖ := mul_le_mul_of_nonneg_right hnorm_diff (norm_nonneg x)
    _ ≤ 2 * (‖x‖ + 1) * δ := by nlinarith [div_pos hε (show 0 < 2 * (‖x‖ + 1) by positivity)]
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- **Continuous functional calculus intertwining**: if `A` and `B` are self-adjoint bounded
operators, `V ∘L A = B ∘L V`, and `f : ℝ → ℝ` is continuous on `spectrum ℝ A ∪ spectrum ℝ B`,
then `V ∘L cfc f A = cfc f B ∘L V`. -/
theorem cfc_comp_eq_comp_cfc {A : E →L[ℂ] E} {B : F →L[ℂ] F} {V : E →L[ℂ] F}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hV : V ∘L A = B ∘L V)
    {f : ℝ → ℝ} (hf : ContinuousOn f (spectrum ℝ A ∪ spectrum ℝ B)) :
    V ∘L cfc f A = cfc f B ∘L V := by
  let fK : C((spectrum ℝ A ∪ spectrum ℝ B : Set ℝ), ℝ) :=
    ⟨_, continuousOn_iff_continuous_domRestrict.mp hf⟩
  obtain ⟨g, hg⟩ := fK.exists_restrict_eq ((spectrum.isClosed ℝ A).union (spectrum.isClosed ℝ B))
  have hg_eq : ∀ x ∈ spectrum ℝ A ∪ spectrum ℝ B, g x = f x := fun x hx ↦
    congrFun (congrArg DFunLike.coe hg) ⟨x, hx⟩
  rw [cfc_congr (g := g) fun x hx ↦ (hg_eq x (Or.inl hx)).symm,
    cfc_congr (g := g) fun x hx ↦ (hg_eq x (Or.inr hx)).symm]
  set M : ℝ := max ‖A‖ ‖B‖ + 1
  have hA_sub := spectrum_subset_Icc_of_le hA (by linarith [le_max_left ‖A‖ ‖B‖] : ‖A‖ ≤ M)
  have hB_sub := spectrum_subset_Icc_of_le hB (by linarith [le_max_right ‖A‖ ‖B‖] : ‖B‖ ≤ M)
  refine sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_))
  rw [zero_add]
  set δ : ℝ := ε / (2 * (‖V‖ + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-M) M g g.continuous.continuousOn δ hδ
  have hpA := norm_cfc_sub_aeval_le hA hδ.le fun x hx ↦ (hp x (hA_sub hx)).le
  have hpB := norm_cfc_sub_aeval_le hB hδ.le fun x hx ↦ (hp x (hB_sub hx)).le
  have hsplit : V ∘L cfc g A - cfc g B ∘L V =
      V ∘L (cfc g A - Polynomial.aeval A p) - (cfc g B - Polynomial.aeval B p) ∘L V := by
    rw [comp_sub, sub_comp, aeval_comp_eq_comp_aeval hV p]; abel
  calc ‖V ∘L cfc g A - cfc g B ∘L V‖
      = ‖V ∘L (cfc g A - Polynomial.aeval A p) - (cfc g B - Polynomial.aeval B p) ∘L V‖ := by
        rw [hsplit]
    _ ≤ ‖V‖ * ‖cfc g A - Polynomial.aeval A p‖ + ‖cfc g B - Polynomial.aeval B p‖ * ‖V‖ :=
        (norm_sub_le _ _).trans (add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _))
    _ ≤ ‖V‖ * δ + δ * ‖V‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hpA (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hpB (norm_nonneg _))
    _ ≤ 2 * (‖V‖ + 1) * δ := by nlinarith
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma spectrum_modulus_union_subset_Ici (T : E →L[ℂ] F) :
    spectrum ℝ T.modulus ∪ spectrum ℝ (T†).modulus ⊆ Set.Ici 0 :=
  Set.union_subset (fun _ hr ↦ spectrum_nonneg_of_nonneg T.modulus_nonneg hr)
    (fun _ hr ↦ spectrum_nonneg_of_nonneg (T†).modulus_nonneg hr)

/-- The polar factor of any bounded operator is a contraction: `‖T.polarFactor‖ ≤ 1`. -/
theorem norm_polarFactor_le_one (T : E →L[ℂ] F) : ‖T.polarFactor‖ ≤ 1 :=
  T.isPartialIsometry_polarFactor.opNorm_le_one

/-- Polar-factor intertwining of the continuous functional calculus:
`T.polarFactor ∘L cfc f T.modulus = cfc f (T†).modulus ∘L T.polarFactor`. -/
theorem polarFactor_comp_cfc_modulus (T : E →L[ℂ] F) {f : ℝ → ℝ}
    (hf : ContinuousOn f (spectrum ℝ T.modulus ∪ spectrum ℝ (T†).modulus)) :
    T.polarFactor ∘L cfc f T.modulus = cfc f (T†).modulus ∘L T.polarFactor :=
  cfc_comp_eq_comp_cfc T.isSelfAdjoint_modulus (T†).isSelfAdjoint_modulus
    (by rw [polarFactor_comp_modulus, modulus_adjoint_comp_polarFactor]) hf

/-- Adjoint polar-factor intertwining of the continuous functional calculus:
`cfc f T.modulus ∘L T.polarFactor† = T.polarFactor† ∘L cfc f (T†).modulus`. -/
theorem cfc_modulus_comp_adjoint_polarFactor (T : E →L[ℂ] F) {f : ℝ → ℝ}
    (hf : ContinuousOn f (spectrum ℝ T.modulus ∪ spectrum ℝ (T†).modulus)) :
    cfc f T.modulus ∘L T.polarFactor† = T.polarFactor† ∘L cfc f (T†).modulus := by
  have h := (T†).polarFactor_comp_cfc_modulus (f := f) (by
    rw [adjoint_adjoint, Set.union_comm]; exact hf)
  rw [polarFactor_adjoint, adjoint_adjoint] at h
  exact h.symm

/-- For `f` continuous on `spectrum ℝ T.modulus ∪ spectrum ℝ (T†).modulus` with `f 0 = 0`,
conjugating `cfc f T.modulus` by `T.polarFactor` recovers `cfc f (T†).modulus`. -/
theorem polarFactor_comp_cfc_modulus_comp_adjoint_polarFactor (T : E →L[ℂ] F) {f : ℝ → ℝ}
    (hf : ContinuousOn f (spectrum ℝ T.modulus ∪ spectrum ℝ (T†).modulus)) (hf0 : f 0 = 0) :
    T.polarFactor ∘L cfc f T.modulus ∘L T.polarFactor† = cfc f (T†).modulus := by
  rw [← comp_assoc, polarFactor_comp_cfc_modulus T hf, comp_assoc,
    polarFactor_comp_adjoint_polarFactor]
  have hzero : ∀ y ∈ (T.range.topologicalClosure)ᗮ, cfc f (T†).modulus y = 0 := fun y hy ↦ by
    rw [Submodule.orthogonal_closure, orthogonal_range] at hy
    exact cfc_apply_eq_zero_of_apply_eq_zero (T†).isSelfAdjoint_modulus
      (hf.mono Set.subset_union_right) hf0 (by have : y ∈ (T†).modulus.ker := by rwa [ker_modulus]
                                               exact this)
  ext y
  obtain ⟨u, hu, v, hv, rfl⟩ := T.range.topologicalClosure.exists_add_mem_mem_orthogonal y
  have hproj_v : T.range.topologicalClosure.starProjection v = 0 := by
    rw [Submodule.starProjection_apply,
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hv, Submodule.coe_zero]
  rw [comp_apply, map_add, Submodule.starProjection_eq_self_iff.mpr hu, hproj_v, add_zero,
    map_add, hzero v hv, add_zero]

/-- For `f` continuous on `spectrum ℝ T.modulus ∪ spectrum ℝ (T†).modulus` with `f 0 = 0`,
`‖cfc f T.modulus (T.polarFactor† y)‖ = ‖cfc f (T†).modulus y‖`. -/
theorem norm_cfc_modulus_adjoint_polarFactor_apply (T : E →L[ℂ] F) {f : ℝ → ℝ}
    (hf : ContinuousOn f (spectrum ℝ T.modulus ∪ spectrum ℝ (T†).modulus)) (hf0 : f 0 = 0)
    (y : F) :
    ‖cfc f T.modulus ((T.polarFactor†) y)‖ = ‖cfc f (T†).modulus y‖ := by
  have hconj := polarFactor_comp_cfc_modulus_comp_adjoint_polarFactor T (f := fun t ↦ f t ^ 2)
    (hf.pow 2) (by simp [hf0])
  have hstep : T.polarFactor (cfc (fun t ↦ f t ^ 2) T.modulus ((T.polarFactor†) y)) =
      cfc (fun t ↦ f t ^ 2) (T†).modulus y := by
    simpa only [comp_apply] using congrFun (congrArg DFunLike.coe hconj) y
  have hsq : ‖cfc f T.modulus ((T.polarFactor†) y)‖ ^ 2 = ‖cfc f (T†).modulus y‖ ^ 2 := by
    rw [norm_cfc_apply_sq_eq (hf.mono Set.subset_union_left),
      norm_cfc_apply_sq_eq (hf.mono Set.subset_union_right),
      adjoint_inner_right T.polarFactor, hstep]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Polar-factor intertwining for `CFC.rpow` at nonnegative exponents `0 ≤ t`:
`T.polarFactor ∘L (T.modulus ^ t) = ((T†).modulus ^ t) ∘L T.polarFactor`. -/
theorem polarFactor_comp_rpow_modulus (T : E →L[ℂ] F) {t : ℝ} (ht : 0 ≤ t) :
    T.polarFactor ∘L (T.modulus ^ t) = ((T†).modulus ^ t) ∘L T.polarFactor := by
  rw [CFC.rpow_eq_cfc_real T.modulus_nonneg, CFC.rpow_eq_cfc_real (T†).modulus_nonneg]
  exact polarFactor_comp_cfc_modulus T <|
    (continuousOn_rpow_Ici ht).mono (spectrum_modulus_union_subset_Ici T)

/-- Adjoint polar-factor intertwining for `CFC.rpow` at nonnegative exponents `0 ≤ t`:
`(T.modulus ^ t) ∘L T.polarFactor† = T.polarFactor† ∘L ((T†).modulus ^ t)`. -/
theorem rpow_modulus_comp_adjoint_polarFactor (T : E →L[ℂ] F) {t : ℝ} (ht : 0 ≤ t) :
    (T.modulus ^ t) ∘L T.polarFactor† = T.polarFactor† ∘L ((T†).modulus ^ t) := by
  have h := (T†).polarFactor_comp_rpow_modulus ht
  rw [polarFactor_adjoint, adjoint_adjoint] at h
  exact h.symm

/-- For `0 < t`, conjugating `T.modulus ^ t` by `T.polarFactor` recovers `(T†).modulus ^ t`. -/
theorem polarFactor_comp_rpow_modulus_comp_adjoint_polarFactor_of_pos (T : E →L[ℂ] F) {t : ℝ}
    (ht : 0 < t) :
    T.polarFactor ∘L (T.modulus ^ t) ∘L T.polarFactor† = (T†).modulus ^ t := by
  rw [CFC.rpow_eq_cfc_real T.modulus_nonneg, CFC.rpow_eq_cfc_real (T†).modulus_nonneg]
  exact polarFactor_comp_cfc_modulus_comp_adjoint_polarFactor T
    ((continuousOn_rpow_Ici ht.le).mono (spectrum_modulus_union_subset_Ici T))
    (Real.zero_rpow ht.ne')

/-- For `0 < t` and all `y : F`, `‖(T.modulus ^ t) (T.polarFactor† y)‖ = ‖((T†).modulus ^ t) y‖`. -/
theorem norm_rpow_modulus_adjoint_polarFactor_apply_of_pos (T : E →L[ℂ] F) {t : ℝ}
    (ht : 0 < t) (y : F) :
    ‖(T.modulus ^ t) ((T.polarFactor†) y)‖ = ‖((T†).modulus ^ t) y‖ := by
  rw [CFC.rpow_eq_cfc_real T.modulus_nonneg, CFC.rpow_eq_cfc_real (T†).modulus_nonneg]
  exact norm_cfc_modulus_adjoint_polarFactor_apply T
    ((continuousOn_rpow_Ici ht.le).mono (spectrum_modulus_union_subset_Ici T))
    (Real.zero_rpow ht.ne') y

/-- For `0 ≤ t` and all `y : F`, `‖(T.modulus ^ t) (T.polarFactor† y)‖ ≤ ‖((T†).modulus ^ t) y‖`. -/
theorem norm_rpow_modulus_adjoint_polarFactor_apply_le (T : E →L[ℂ] F) {t : ℝ}
    (ht : 0 ≤ t) (y : F) :
    ‖(T.modulus ^ t) ((T.polarFactor†) y)‖ ≤ ‖((T†).modulus ^ t) y‖ := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [CFC.rpow_zero _ T.modulus_nonneg, CFC.rpow_zero _ (T†).modulus_nonneg,
      one_apply_eq_self, one_apply_eq_self]
    exact T.isPartialIsometry_polarFactor.adjoint.norm_apply_le y
  · exact (norm_rpow_modulus_adjoint_polarFactor_apply_of_pos T hpos y).le

/-- Exponent addition for `CFC.rpow` at nonnegative exponents `0 ≤ t`, `0 ≤ s` without requiring
invertibility: `A ^ (t + s) = (A ^ t) ∘L (A ^ s)`. -/
theorem rpow_add_of_nonneg {A : E →L[ℂ] E} (hA : 0 ≤ A) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    A ^ (t + s) = (A ^ t) ∘L (A ^ s) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [zero_add, CFC.rpow_zero A hA, one_def, id_comp]
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [add_zero, CFC.rpow_zero A hA, one_def, comp_id]
  lift t to ℝ≥0 using ht
  lift s to ℝ≥0 using hs
  have ht' : (0 : ℝ≥0) < t := by exact_mod_cast ht_pos
  have hs' : (0 : ℝ≥0) < s := by exact_mod_cast hs_pos
  rw [← NNReal.coe_add, ← CFC.nnrpow_eq_rpow (add_pos ht' hs'), ← CFC.nnrpow_eq_rpow ht',
    ← CFC.nnrpow_eq_rpow hs', CFC.nnrpow_add ht' hs', mul_def]

/-- Squared norm of `(A ^ t) x` as a quadratic form:
`‖(A ^ t) x‖ ^ 2 = RCLike.re ⟪(A ^ (2 * t)) x, x⟫_ℂ` for `0 ≤ A` and `0 ≤ t`. -/
theorem norm_rpow_apply_sq {A : E →L[ℂ] E} (hA : 0 ≤ A) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    ‖(A ^ t) x‖ ^ 2 = RCLike.re ⟪(A ^ (2 * t)) x, x⟫_ℂ := by
  have hsa : IsSelfAdjoint (A ^ t) := (CFC.rpow_nonneg (a := A) (y := t)).isSelfAdjoint
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← hsa.isSymmetric.apply_clm _ _, ← comp_apply (f := A ^ t),
    ← rpow_add_of_nonneg hA ht ht, two_mul]

/-- Norm upper bound for nonnegative real powers: `‖A ^ t‖ ≤ ‖A‖ ^ t` for `0 ≤ A` and `0 ≤ t`. -/
theorem norm_rpow_le {A : E →L[ℂ] E} (hA : 0 ≤ A) {t : ℝ} (ht : 0 ≤ t) :
    ‖A ^ t‖ ≤ ‖A‖ ^ t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [CFC.rpow_zero A hA, Real.rpow_zero]
    exact opNorm_le_bound _ zero_le_one fun x ↦ by simp
  · exact (CFC.norm_rpow A hpos hA).le

/-- For `0 < t`, `(T.modulus ^ t) x = 0 ↔ T x = 0`. -/
theorem rpow_modulus_apply_eq_zero_iff (T : E →L[ℂ] F) {t : ℝ} (ht : 0 < t) (x : E) :
    (T.modulus ^ t) x = 0 ↔ T x = 0 := by
  constructor
  · intro hx
    obtain ⟨m, hm⟩ := exists_nat_gt t
    have hm_zero : (T.modulus ^ (m : ℝ)) x = 0 := by
      rw [show (m : ℝ) = ((m : ℝ) - t) + t by ring,
        rpow_add_of_nonneg T.modulus_nonneg (by linarith) ht.le, comp_apply, hx, map_zero]
    rw [CFC.rpow_natCast T.modulus m T.modulus_nonneg] at hm_zero
    have hpow_le : ∀ n : ℕ, (T.modulus ^ (2 ^ n)) x = 0 → T.modulus x = 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro h
        apply ih
        have hsq : ‖(T.modulus ^ (2 ^ n)) x‖ ^ 2 = 0 := by
          have hsa_n : IsSelfAdjoint (T.modulus ^ (2 ^ n)) := T.isSelfAdjoint_modulus.pow (2 ^ n)
          rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← hsa_n.isSymmetric.apply_clm _ _,
            ← comp_apply (f := T.modulus ^ (2 ^ n)), ← mul_def, ← pow_add, ← two_mul, ← pow_succ',
            h, inner_zero_left, map_zero]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have h2m_zero : (T.modulus ^ (2 ^ m)) x = 0 := by
      rw [← Nat.sub_add_cancel (Nat.le_of_lt Nat.lt_two_pow_self : m ≤ 2 ^ m), pow_add, mul_def,
        comp_apply, hm_zero, map_zero]
    exact norm_eq_zero.mp (by rw [← T.norm_modulus_apply, hpow_le m h2m_zero, norm_zero])
  · intro hx
    have hmx : T.modulus x = 0 := by
      have hx' : x ∈ T.modulus.ker := by rwa [ker_modulus]
      exact hx'
    rw [CFC.rpow_eq_cfc_real T.modulus_nonneg]
    exact cfc_apply_eq_zero_of_apply_eq_zero T.isSelfAdjoint_modulus
      ((continuousOn_rpow_Ici ht.le).mono fun _ hr ↦ spectrum_nonneg_of_nonneg T.modulus_nonneg hr)
      (Real.zero_rpow ht.ne') hmx

/-- The modulus of the identity operator is the identity operator. -/
@[simp] theorem modulus_one : (1 : E →L[ℂ] E).modulus = 1 :=
  isPositive_one.modulus_eq

/-- The polar factor of the identity operator is the identity operator. -/
@[simp] theorem polarFactor_one : (1 : E →L[ℂ] E).polarFactor = 1 :=
  (eq_polarFactor (by rw [modulus_one, one_def, comp_id]) fun x hx ↦
    by simpa [LinearMap.mem_ker] using hx).symm

end PolarCFC

/-! ### Kato's Generalized and Mixed Cauchy–Schwarz Inequalities -/

section KatoMixedSchwarz

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **Kato's generalized mixed Cauchy–Schwarz inequality**: for continuous functions
`f, g : ℝ → ℝ` on `[0, ∞)` satisfying `f t * g t = t` for all `t ≥ 0`, every bounded operator
`T : E →L[ℂ] F` and all `x : E`, `y : F` satisfy
`‖⟪T x, y⟫_ℂ‖ ≤ ‖cfc f T.modulus x‖ * ‖cfc g (T†).modulus y‖`. -/
theorem norm_inner_le_norm_cfc_modulus_mul (T : E →L[ℂ] F) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hfg : ∀ t ≥ 0, f t * g t = t) (x : E) (y : F) :
    ‖⟪T x, y⟫_ℂ‖ ≤ ‖cfc f T.modulus x‖ * ‖cfc g (T†).modulus y‖ := by
  have hspec_T : spectrum ℝ T.modulus ⊆ Set.Ici 0 := fun _ hr ↦
    spectrum_nonneg_of_nonneg T.modulus_nonneg hr
  have hspec_union : spectrum ℝ T.modulus ∪ spectrum ℝ (T†).modulus ⊆ Set.Ici 0 :=
    Set.union_subset hspec_T fun _ hr ↦ spectrum_nonneg_of_nonneg (T†).modulus_nonneg hr
  have hfactor : cfc g T.modulus ∘L cfc f T.modulus = T.modulus := by
    rw [← mul_def, ← cfc_mul g f T.modulus (hg.mono hspec_T) (hf.mono hspec_T)]
    calc cfc (fun r ↦ g r * f r) T.modulus
        = cfc (fun r : ℝ ↦ r) T.modulus :=
          cfc_congr fun r hr ↦ by rw [mul_comm, hfg r (hspec_T hr)]
      _ = T.modulus := cfc_id' ℝ T.modulus T.isSelfAdjoint_modulus
  have hT_eq : T = cfc g (T†).modulus ∘L T.polarFactor ∘L cfc f T.modulus := by
    rw [← comp_assoc, ← polarFactor_comp_cfc_modulus T (hg.mono hspec_union), comp_assoc,
      hfactor, polarFactor_comp_modulus]
  have hsa_g : IsSelfAdjoint (cfc g (T†).modulus) := cfc_predicate g (T†).modulus
  have hinner : ⟪T x, y⟫_ℂ = ⟪T.polarFactor (cfc f T.modulus x), cfc g (T†).modulus y⟫_ℂ := by
    conv_lhs => rw [hT_eq]
    rw [comp_apply, comp_apply, hsa_g.isSymmetric.apply_clm]
  rw [hinner]
  calc ‖⟪T.polarFactor (cfc f T.modulus x), cfc g (T†).modulus y⟫_ℂ‖
      ≤ ‖T.polarFactor (cfc f T.modulus x)‖ * ‖cfc g (T†).modulus y‖ := norm_inner_le_norm _ _
    _ ≤ ‖cfc f T.modulus x‖ * ‖cfc g (T†).modulus y‖ :=
        mul_le_mul_of_nonneg_right (T.isPartialIsometry_polarFactor.norm_apply_le _) (norm_nonneg _)

/-- Square-root quadratic-form version of Kato's generalized Cauchy–Schwarz inequality. -/
theorem norm_inner_le_sqrt_re_inner_cfc_modulus (T : E →L[ℂ] F) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hfg : ∀ t ≥ 0, f t * g t = t) (x : E) (y : F) :
    ‖⟪T x, y⟫_ℂ‖ ≤
      √(RCLike.re ⟪cfc (fun t ↦ f t ^ 2) T.modulus x, x⟫_ℂ *
        RCLike.re ⟪cfc (fun t ↦ g t ^ 2) (T†).modulus y, y⟫_ℂ) := by
  rw [← norm_cfc_apply_sq_eq (hf.mono fun _ hr ↦ spectrum_nonneg_of_nonneg T.modulus_nonneg hr) x,
    ← norm_cfc_apply_sq_eq (hg.mono fun _ hr ↦ spectrum_nonneg_of_nonneg (T†).modulus_nonneg hr) y,
    ← mul_pow, Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact norm_inner_le_norm_cfc_modulus_mul T hf hg hfg x y

/-- **Kato's mixed Cauchy–Schwarz inequality**: for `t ∈ [0, 1]`, every bounded operator
`T : E →L[ℂ] F` and all `x : E`, `y : F` satisfy
`‖⟪T x, y⟫_ℂ‖ ≤ ‖(T.modulus ^ t) x‖ * ‖((T†).modulus ^ (1 - t)) y‖`. -/
theorem norm_inner_le_norm_rpow_modulus_mul (T : E →L[ℂ] F) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (x : E) (y : F) :
    ‖⟪T x, y⟫_ℂ‖ ≤ ‖(T.modulus ^ t) x‖ * ‖((T†).modulus ^ (1 - t)) y‖ := by
  rw [CFC.rpow_eq_cfc_real T.modulus_nonneg, CFC.rpow_eq_cfc_real (T†).modulus_nonneg]
  refine norm_inner_le_norm_cfc_modulus_mul T (continuousOn_rpow_Ici ht.1)
    (continuousOn_rpow_Ici (sub_nonneg.mpr ht.2)) (fun r hr ↦ ?_) x y
  rcases eq_or_lt_of_le hr with rfl | hpos
  · by_cases ht0 : t = 0
    · simp [ht0]
    · rw [Real.zero_rpow ht0, zero_mul]
  · rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]

/-- Squared quadratic-form version of Kato's mixed Cauchy–Schwarz inequality for `t ∈ [0, 1]`. -/
theorem norm_inner_sq_le_re_inner_rpow_modulus_mul (T : E →L[ℂ] F) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : E) (y : F) :
    ‖⟪T x, y⟫_ℂ‖ ^ 2 ≤
      RCLike.re ⟪(T.modulus ^ (2 * t)) x, x⟫_ℂ *
        RCLike.re ⟪((T†).modulus ^ (2 * (1 - t))) y, y⟫_ℂ := by
  rw [← norm_rpow_apply_sq T.modulus_nonneg ht.1 x,
    ← norm_rpow_apply_sq (T†).modulus_nonneg (sub_nonneg.mpr ht.2) y, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm_rpow_modulus_mul T ht x y) 2

end KatoMixedSchwarz

/-! ### Numerical Radius Attainment, Cartesian Formula, and Kittaneh / Bhunia–Paul Bounds -/

section NumericalRadiusBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- On a nontrivial complex inner product space, there exists a sequence of unit vectors `x : ℕ → E`
whose quadratic-form moduli `‖⟪T (x n), x n⟫_ℂ‖` converge to `T.numericalRadius`. -/
theorem exists_norm_eq_one_tendsto_numericalRadius [Nontrivial E] (T : E →L[ℂ] E) :
    ∃ x : ℕ → E, (∀ n, ‖x n‖ = 1) ∧
      Tendsto (fun n ↦ ‖⟪T (x n), x n⟫_ℂ‖) atTop (nhds T.numericalRadius) := by
  obtain ⟨a, _, ha_tend, ha_mem⟩ := exists_seq_tendsto_sSup
    (T.numericalRange_nonempty.image norm) T.bddAbove_norm_image_numericalRange
  have hpick : ∀ n, ∃ u : E, ‖u‖ = 1 ∧ ‖⟪T u, u⟫_ℂ‖ = a n := fun n ↦ by
    obtain ⟨z, hz, hza⟩ := ha_mem n
    obtain ⟨u, hu, rfl⟩ := mem_numericalRange_iff.mp hz
    exact ⟨u, hu, by rwa [norm_inner_symm]⟩
  choose x hx_norm hx_val using hpick
  exact ⟨x, hx_norm, by simpa only [hx_val, ← numericalRadius_def] using ha_tend⟩

variable [CompleteSpace E]

/-- **Cartesian real-part representation of the numerical radius**: for every bounded operator
`T : E →L[ℂ] E` on a complete complex Hilbert space,
`T.numericalRadius = sSup {‖(ℜ (c • T) : E →L[ℂ] E)‖ | (c : ℂ) (_ : ‖c‖ = 1)}`. -/
theorem numericalRadius_eq_sSup_norm_realPart (T : E →L[ℂ] E) :
    T.numericalRadius = sSup {‖(ℜ (c • T) : E →L[ℂ] E)‖ | (c : ℂ) (_ : ‖c‖ = 1)} := by
  set S : Set ℝ := {‖(ℜ (c • T) : E →L[ℂ] E)‖ | (c : ℂ) (_ : ‖c‖ = 1)}
  have hre_inner : ∀ (c : ℂ) (x : E),
      ⟪x, (ℜ (c • T) : E →L[ℂ] E) x⟫_ℂ = ((RCLike.re (c * ⟪x, T x⟫_ℂ) : ℝ) : ℂ) := by
    intro c x
    rw [realPart_apply_coe, smul_apply, add_apply, smul_apply, star_eq_adjoint,
      ← Complex.coe_smul, inner_smul_right, inner_add_right, inner_smul_right,
      adjoint_inner_right, smul_apply, inner_smul_left, ← inner_conj_symm (T x) x, ← map_mul,
      Complex.add_conj (c * ⟪x, T x⟫_ℂ), RCLike.re_to_complex]
    push_cast; ring
  have hle_w : ∀ c : ℂ, ‖c‖ = 1 → ‖(ℜ (c • T) : E →L[ℂ] E)‖ ≤ T.numericalRadius := by
    intro c hc
    have hsa : IsSelfAdjoint (ℜ (c • T) : E →L[ℂ] E) := (ℜ (c • T)).property
    rw [← hsa.numericalRadius_eq_opNorm, numericalRadius_le_iff T.numericalRadius_nonneg]
    intro x hx
    rw [hre_inner c x, Complex.norm_real, Real.norm_eq_abs]
    calc |RCLike.re (c * ⟪x, T x⟫_ℂ)|
        ≤ ‖c * ⟪x, T x⟫_ℂ‖ := RCLike.abs_re_le_norm _
      _ = ‖⟪x, T x⟫_ℂ‖ := by rw [norm_mul, hc, one_mul]
      _ ≤ T.numericalRadius := by simpa [hx] using T.norm_inner_apply_self_le_numericalRadius x
  have hbdd : BddAbove S := ⟨T.numericalRadius, by rintro _ ⟨c, hc, rfl⟩; exact hle_w c hc⟩
  refine le_antisymm ?_ (Real.sSup_le (by rintro _ ⟨c, hc, rfl⟩; exact hle_w c hc)
    T.numericalRadius_nonneg)
  rw [numericalRadius_le_iff (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _))]
  intro x hx
  obtain ⟨c, hc_norm, hc_mul⟩ := RCLike.exists_norm_eq_mul_self ⟪x, T x⟫_ℂ
  have hinner_eq : ‖⟪x, (ℜ (c • T) : E →L[ℂ] E) x⟫_ℂ‖ = ‖⟪x, T x⟫_ℂ‖ := by
    rw [hre_inner c x, ← hc_mul, RCLike.ofReal_re, Complex.norm_real, Real.norm_eq_abs, abs_norm]
  calc ‖⟪x, T x⟫_ℂ‖
      = ‖⟪x, (ℜ (c • T) : E →L[ℂ] E) x⟫_ℂ‖ := hinner_eq.symm
    _ ≤ ‖(ℜ (c • T) : E →L[ℂ] E)‖ := by
        simpa [hx] using (norm_inner_le_norm x _).trans
          (mul_le_mul_of_nonneg_left ((ℜ (c • T) : E →L[ℂ] E).le_opNorm x) (norm_nonneg x))
    _ ≤ sSup S := le_csSup hbdd ⟨c, hc_norm, rfl⟩

/-- **El-Haddad–Kittaneh numerical radius bound**: for every `t ∈ [0, 1]`,
`T.numericalRadius ≤ (1 / 2) * ‖T.modulus ^ (2 * t) + (T†).modulus ^ (2 * (1 - t))‖`. -/
theorem numericalRadius_le_half_norm_rpow_modulus_add (T : E →L[ℂ] E) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    T.numericalRadius ≤ (1 / 2) * ‖T.modulus ^ (2 * t) + (T†).modulus ^ (2 * (1 - t))‖ := by
  rw [numericalRadius_le_iff (by positivity)]
  intro x hx
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hkato := norm_inner_le_norm_rpow_modulus_mul T ht x x
  have ham : ‖(T.modulus ^ t) x‖ * ‖((T†).modulus ^ (1 - t)) x‖ ≤
      (1 / 2) * (‖(T.modulus ^ t) x‖ ^ 2 + ‖((T†).modulus ^ (1 - t)) x‖ ^ 2) := by
    nlinarith [sq_nonneg (‖(T.modulus ^ t) x‖ - ‖((T†).modulus ^ (1 - t)) x‖)]
  set B : E →L[ℂ] E := T.modulus ^ (2 * t) + (T†).modulus ^ (2 * (1 - t))
  have hsum : ‖(T.modulus ^ t) x‖ ^ 2 + ‖((T†).modulus ^ (1 - t)) x‖ ^ 2 =
      RCLike.re ⟪B x, x⟫_ℂ := by
    rw [norm_rpow_apply_sq T.modulus_nonneg ht.1 x,
      norm_rpow_apply_sq (T†).modulus_nonneg h1t x, add_apply, inner_add_left, map_add]
  have hle : RCLike.re ⟪B x, x⟫_ℂ ≤ ‖B‖ := by
    refine (RCLike.re_le_norm _).trans <| (norm_inner_le_norm _ _).trans ?_
    simpa [hx] using mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg x)
  rw [norm_inner_symm]; linarith

/-- **Kittaneh's numerical radius bound**:
`T.numericalRadius ≤ (1 / 2) * ‖T.modulus + (T†).modulus‖`. -/
theorem numericalRadius_le_half_norm_modulus_add (T : E →L[ℂ] E) :
    T.numericalRadius ≤ (1 / 2) * ‖T.modulus + (T†).modulus‖ := by
  have h := numericalRadius_le_half_norm_rpow_modulus_add T (t := (1 / 2 : ℝ)) (by norm_num)
  norm_num [CFC.rpow_one T.modulus T.modulus_nonneg,
    CFC.rpow_one (T†).modulus (T†).modulus_nonneg] at h
  exact h

/-- **Bhunia–Paul convex-weight numerical radius bound**: for every `α ∈ [0, 1]`,
`T.numericalRadius ≤ √‖α • (T† ∘L T) + (1 - α) • (T ∘L T†)‖`. -/
theorem numericalRadius_le_sqrt_norm_smul_modulus_sq_add (T : E →L[ℂ] E) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    T.numericalRadius ≤ √‖α • (T† ∘L T) + (1 - α) • (T ∘L T†)‖ := by
  rw [numericalRadius_le_iff (Real.sqrt_nonneg _)]
  intro x hx
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  refine Real.le_sqrt_of_sq_le ?_
  have hT : ‖⟪x, T x⟫_ℂ‖ ^ 2 ≤ ‖T x‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by simpa [hx] using norm_inner_le_norm x (T x)) 2
  have hTadj : ‖⟪x, T x⟫_ℂ‖ ^ 2 ≤ ‖(T†) x‖ ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [← adjoint_inner_left]; simpa [hx] using norm_inner_le_norm ((T†) x) x
  have hconv : ‖⟪x, T x⟫_ℂ‖ ^ 2 ≤ α * ‖T x‖ ^ 2 + (1 - α) * ‖(T†) x‖ ^ 2 := by
    nlinarith [hα.1, h1α]
  set B : E →L[ℂ] E := α • (T† ∘L T) + (1 - α) • (T ∘L T†)
  have hquad : α * ‖T x‖ ^ 2 + (1 - α) * ‖(T†) x‖ ^ 2 = RCLike.re ⟪B x, x⟫_ℂ := by
    have h1 : ‖T x‖ ^ 2 = RCLike.re ⟪(T† ∘L T) x, x⟫_ℂ := by
      rw [comp_apply, adjoint_inner_left, norm_sq_eq_re_inner (𝕜 := ℂ)]
    have h2 : ‖(T†) x‖ ^ 2 = RCLike.re ⟪(T ∘L T†) x, x⟫_ℂ := by
      rw [comp_apply, ← adjoint_inner_right, norm_sq_eq_re_inner (𝕜 := ℂ)]
    rw [h1, h2, add_apply, smul_apply, smul_apply, inner_add_left, map_add,
      ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_left,
      Complex.conj_ofReal, Complex.conj_ofReal, RCLike.re_to_complex, RCLike.re_to_complex,
      RCLike.re_to_complex, RCLike.re_to_complex, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have hle : RCLike.re ⟪B x, x⟫_ℂ ≤ ‖B‖ := by
    refine (RCLike.re_le_norm _).trans <| (norm_inner_le_norm _ _).trans ?_
    simpa [hx] using mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg x)
  linarith

/-- Symmetric `α = 1 / 2` Kittaneh–Bhunia–Paul bound:
`T.numericalRadius ≤ √‖(1 / 2 : ℝ) • (T† ∘L T) + (1 / 2 : ℝ) • (T ∘L T†)‖`. -/
theorem numericalRadius_le_sqrt_half_norm_modulus_sq_add (T : E →L[ℂ] E) :
    T.numericalRadius ≤ √‖(1 / 2 : ℝ) • (T† ∘L T) + (1 / 2 : ℝ) • (T ∘L T†)‖ := by
  have h := numericalRadius_le_sqrt_norm_smul_modulus_sq_add T (α := (1 / 2 : ℝ)) (by norm_num)
  norm_num at h
  exact h

end NumericalRadiusBounds

/-! ### Non-Vacuity and Strict-Separation Witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

/-- Positive equality witness for `numericalRadius_le_half_norm_modulus_add` on
`EuclideanSpace ℂ (Fin 2)`: the identity operator satisfies `T ≠ 0` and
`T.numericalRadius = (1 / 2) * ‖T.modulus + (T†).modulus‖`. -/
theorem exists_numericalRadius_eq_half_norm_modulus_add :
    ∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      T ≠ 0 ∧ T.numericalRadius = (1 / 2) * ‖T.modulus + (T†).modulus‖ := by
  refine ⟨1, one_ne_zero, ?_⟩
  rw [numericalRadius_one, adjoint_one, modulus_one, ← two_smul ℝ (1 : _ →L[ℂ] _), norm_smul,
    Real.norm_ofNat, norm_one]
  norm_num

/-- Strict-separation witness for `numericalRadius_le_half_norm_modulus_add` on
`EuclideanSpace ℂ (Fin 2)`: the `2 × 2` Jordan block `I + e₀ ⊗ e₁^*` satisfies `T ≠ 0` and
`T.numericalRadius ≤ 3 / 2 < 7 / (2 √5) ≤ (1 / 2) * ‖T.modulus + (T†).modulus‖`. -/
theorem exists_numericalRadius_lt_half_norm_modulus_add :
    ∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      T ≠ 0 ∧ T.numericalRadius < (1 / 2) * ‖T.modulus + (T†).modulus‖ := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let v : EuclideanSpace ℂ (Fin 2) := e₀ + e₁
  let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1 + jordanShiftFinTwo
  have h00 : e₀.ofLp 0 = 1 := by simp [e₀]
  have h01 : e₀.ofLp 1 = 0 := by simp [e₀]
  have h10 : e₁.ofLp 0 = 0 := by simp [e₁]
  have h11 : e₁.ofLp 1 = 1 := by simp [e₁]
  have he₀ : ∀ x : EuclideanSpace ℂ (Fin 2), ⟪e₀, x⟫_ℂ = x.ofLp 0 := fun x ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [e₀]
  have he₁ : ∀ x : EuclideanSpace ℂ (Fin 2), ⟪e₁, x⟫_ℂ = x.ofLp 1 := fun x ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [e₁]
  have hv_in : ∀ x : EuclideanSpace ℂ (Fin 2), ⟪v, x⟫_ℂ = x.ofLp 0 + x.ofLp 1 := fun x ↦ by
    rw [inner_add_left, he₀, he₁]
  have hT_coord : ∀ x : EuclideanSpace ℂ (Fin 2),
      (T x).ofLp 0 = x.ofLp 0 + x.ofLp 1 ∧ (T x).ofLp 1 = x.ofLp 1 := fun x ↦ by
    change (x + ⟪e₁, x⟫_ℂ • e₀).ofLp 0 = _ ∧ (x + ⟪e₁, x⟫_ℂ • e₀).ofLp 1 = _; simp [he₁, h00, h01]
  have hTa_coord : ∀ x : EuclideanSpace ℂ (Fin 2),
      ((T†) x).ofLp 0 = x.ofLp 0 ∧ ((T†) x).ofLp 1 = x.ofLp 0 + x.ofLp 1 := fun x ↦ by
    have hJadj : (jordanShiftFinTwo†) = InnerProductSpace.rankOne ℂ e₁ e₀ := by
      rw [jordanShiftFinTwo_def, InnerProductSpace.adjoint_rankOne]
    simp [T, map_add, adjoint_one, hJadj, he₀, h10, h11, add_comm]
  have hT_ne : T ≠ 0 := fun h ↦ by
    have hv := congrArg (fun S : _ →L[ℂ] _ ↦ (S e₀).ofLp 0) h
    rw [(hT_coord e₀).1, h00, h01] at hv; simp at hv
  have hw_le : T.numericalRadius ≤ 3 / 2 := (numericalRadius_add_le _ _).trans_eq <| by
    rw [numericalRadius_one, numericalRadius_jordanShiftFinTwo]; norm_num
  have h5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  let c : ℝ := (Real.sqrt 5)⁻¹
  have hc_sq : (c : ℂ) ^ 2 = (5 : ℂ)⁻¹ := by
    simp only [c, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    push_cast; rfl
  let mkM (u : EuclideanSpace ℂ (Fin 2)) :
      EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (c : ℂ) • (1 + InnerProductSpace.rankOne ℂ u u + InnerProductSpace.rankOne ℂ v v)
  have hmk_pos : ∀ u, (mkM u).IsPositive := fun u ↦
    ((isPositive_one.add (InnerProductSpace.isPositive_rankOne_self u)).add
      (InnerProductSpace.isPositive_rankOne_self v)).smul_of_nonneg
        (RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr h5_pos.le))
  have hM₁_coord : ∀ x : EuclideanSpace ℂ (Fin 2),
      (mkM e₁ x).ofLp 0 = (c : ℂ) * (2 * x.ofLp 0 + x.ofLp 1) ∧
      (mkM e₁ x).ofLp 1 = (c : ℂ) * (x.ofLp 0 + 3 * x.ofLp 1) := fun x ↦ by
    constructor <;>
      · simp only [mkM, smul_apply, add_apply, one_apply_eq_self, InnerProductSpace.rankOne_apply,
          PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, he₁, hv_in, v, h00, h01, h10, h11]; ring
  have hM₂_coord : ∀ x : EuclideanSpace ℂ (Fin 2),
      (mkM e₀ x).ofLp 0 = (c : ℂ) * (3 * x.ofLp 0 + x.ofLp 1) ∧
      (mkM e₀ x).ofLp 1 = (c : ℂ) * (x.ofLp 0 + 2 * x.ofLp 1) := fun x ↦ by
    constructor <;>
      · simp only [mkM, smul_apply, add_apply, one_apply_eq_self, InnerProductSpace.rankOne_apply,
          PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, he₀, hv_in, v, h00, h01, h10, h11]; ring
  have hM₁_eq : mkM e₁ = T.modulus := eq_modulus_iff.mpr ⟨hmk_pos e₁, by
    ext x i; fin_cases i
    · change (mkM e₁ (mkM e₁ x)).ofLp 0 = ((T†) (T x)).ofLp 0
      rw [(hM₁_coord _).1, (hM₁_coord x).1, (hM₁_coord x).2, (hTa_coord _).1, (hT_coord x).1]
      linear_combination (5 * x.ofLp 0 + 5 * x.ofLp 1) * hc_sq
    · change (mkM e₁ (mkM e₁ x)).ofLp 1 = ((T†) (T x)).ofLp 1
      rw [(hM₁_coord _).2, (hM₁_coord x).1, (hM₁_coord x).2, (hTa_coord _).2, (hT_coord x).1,
        (hT_coord x).2]
      linear_combination (5 * x.ofLp 0 + 10 * x.ofLp 1) * hc_sq⟩
  have hM₂_eq : mkM e₀ = (T†).modulus := eq_modulus_iff.mpr ⟨hmk_pos e₀, by
    rw [adjoint_adjoint]; ext x i; fin_cases i
    · change (mkM e₀ (mkM e₀ x)).ofLp 0 = (T ((T†) x)).ofLp 0
      rw [(hM₂_coord _).1, (hM₂_coord x).1, (hM₂_coord x).2, (hT_coord _).1, (hTa_coord x).1,
        (hTa_coord x).2]
      linear_combination (10 * x.ofLp 0 + 5 * x.ofLp 1) * hc_sq
    · change (mkM e₀ (mkM e₀ x)).ofLp 1 = (T ((T†) x)).ofLp 1
      rw [(hM₂_coord _).2, (hM₂_coord x).1, (hM₂_coord x).2, (hT_coord _).2, (hTa_coord x).2]
      linear_combination (5 * x.ofLp 0 + 5 * x.ofLp 1) * hc_sq⟩
  have hMv : (T.modulus + (T†).modulus) v = ((7 / Real.sqrt 5 : ℝ) : ℂ) • v := by
    rw [← hM₁_eq, ← hM₂_eq]
    have hv0 : v.ofLp 0 = 1 := by simp [v, h00, h10]
    have hv1 : v.ofLp 1 = 1 := by simp [v, h01, h11]
    ext i; fin_cases i
    · change (mkM e₁ v).ofLp 0 + (mkM e₀ v).ofLp 0 = ((7 / Real.sqrt 5 : ℝ) : ℂ) * v.ofLp 0
      rw [(hM₁_coord v).1, (hM₂_coord v).1, hv0, hv1]
      simp only [c, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_inv]; ring
    · change (mkM e₁ v).ofLp 1 + (mkM e₀ v).ofLp 1 = ((7 / Real.sqrt 5 : ℝ) : ℂ) * v.ofLp 1
      rw [(hM₁_coord v).2, (hM₂_coord v).2, hv0, hv1]
      simp only [c, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_inv]; ring
  have hv_ne : v ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z.ofLp 0) h; simp [v, h00, h10] at h0
  have hnorm_ge : 7 / Real.sqrt 5 ≤ ‖T.modulus + (T†).modulus‖ := by
    have hle := (T.modulus + (T†).modulus).le_opNorm v
    rw [hMv, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
    exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hv_ne)
  have hstrict : (3 / 2 : ℝ) < (1 / 2) * (7 / Real.sqrt 5) := by
    rw [show (1 / 2 : ℝ) * (7 / Real.sqrt 5) = 7 / (2 * Real.sqrt 5) by ring,
      lt_div_iff₀ (by positivity)]
    have hsq : (3 / 2 * (2 * Real.sqrt 5)) ^ 2 < 7 ^ 2 := by
      rw [show (3 / 2 * (2 * Real.sqrt 5)) ^ 2 = 9 * (Real.sqrt 5) ^ 2 by ring,
        Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [sq_nonneg (7 - 3 / 2 * (2 * Real.sqrt 5))]
  exact ⟨T, hT_ne, by linarith⟩

/-- Positive and vanishing witnesses for `InnerProductSpace.orthoDistSq` on
`EuclideanSpace ℂ (Fin 2)`. -/
theorem exists_orthoDistSq_pos_and_zero :
    (∃ x y : EuclideanSpace ℂ (Fin 2), 0 < InnerProductSpace.orthoDistSq (𝕜 := ℂ) x y) ∧
      (∃ x y : EuclideanSpace ℂ (Fin 2), x ≠ 0 ∧ y ≠ 0 ∧
        InnerProductSpace.orthoDistSq (𝕜 := ℂ) x y = 0) := by
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have h0_ne : (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) ≠ 0 := by
    intro h
    have hn : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℂ)‖ = 1 := horth.1 0
    rw [h, norm_zero] at hn; norm_num at hn
  refine ⟨⟨EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, ?_⟩,
    ⟨EuclideanSpace.single 0 1, EuclideanSpace.single 0 1, h0_ne, h0_ne,
      InnerProductSpace.orthoDistSq_self _⟩⟩
  rw [InnerProductSpace.orthoDistSq_eq_norm_sub_proj_sq, horth.2 (by decide), zero_div,
    zero_smul, sub_zero, horth.1 0]
  norm_num

end Witnesses

end ContinuousLinearMap
