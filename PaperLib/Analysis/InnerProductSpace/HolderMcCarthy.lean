module

public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import Mathlib.Analysis.MeanInequalities
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RealAlgebra

/-!
# The Hölder–McCarthy Inequality and Berger's Numerical Radius Power Inequality

This module establishes two classical nonlinear power inequalities for bounded linear operators on
inner product spaces, together with concrete two-dimensional strict-inequality witnesses:

1. **Convex and concave Hölder–McCarthy inequalities** (`ContinuousLinearMap.re_inner_rpow_le`,
   `ContinuousLinearMap.re_inner_rpow_mul_norm_le`, `ContinuousLinearMap.re_inner_pow_le`,
   `ContinuousLinearMap.re_inner_le_rpow`, `ContinuousLinearMap.re_inner_le_rpow_mul_norm`): for
   every positive operator `P ≥ 0` on a complete Hilbert space over `ℝ` or `ℂ` (`RCLike 𝕜`), Young's
   scalar supporting-line bounds lift through order-monotonicity of the real continuous functional
   calculus to give `(re ⟪x, P x⟫) ^ r ≤ re ⟪x, P ^ r x⟫` for `1 ≤ r` and
   `re ⟪x, P ^ r x⟫ ≤ (re ⟪x, P x⟫) ^ r` for `0 < r ≤ 1` on unit vectors `‖x‖ = 1`, along with
   their homogeneous extensions to arbitrary vectors and the natural-number power specialization.
2. **Berger's numerical radius power inequality** (`ContinuousLinearMap.numericalRadius_pow_le`):
   for every bounded linear operator `T : E →L[ℂ] E` on a complex normed inner product space and
   every `n : ℕ`, `(T ^ n).numericalRadius ≤ T.numericalRadius ^ n`, proved without completeness or
   spectral theory via Pearcy's root-of-unity geometric telescoping identity.
3. **Strict-inequality witnesses on `EuclideanSpace ℂ (Fin 2)`**
   (`ContinuousLinearMap.exists_re_inner_rpow_lt_finTwo`,
   `ContinuousLinearMap.exists_numericalRadius_pow_lt_finTwo`): an orthogonal rank-one projection at
   `45°` separating `(re ⟪x, P x⟫) ^ 2` from `re ⟪x, (P ^ (2 : ℝ)) x⟫`, and the nilpotent Jordan
   shift separating `w(T ^ 2)` from `w(T) ^ 2`.

## Main declarations

- `ContinuousLinearMap.re_inner_rpow_le`, `ContinuousLinearMap.re_inner_rpow_mul_norm_le`,
  `ContinuousLinearMap.re_inner_pow_le`: convex (`1 ≤ r`) and integer-power (`1 ≤ n`)
  Hölder–McCarthy quadratic-form inequalities for positive operators `0 ≤ P`.
- `ContinuousLinearMap.re_inner_le_rpow`, `ContinuousLinearMap.re_inner_le_rpow_mul_norm`: concave
  (`0 < r ≤ 1`) Hölder–McCarthy quadratic-form inequalities for positive operators `0 ≤ P`.
- `ContinuousLinearMap.numericalRadius_pow_le`: Berger's power inequality
  `(T ^ n).numericalRadius ≤ T.numericalRadius ^ n` over `ℂ`.
- `ContinuousLinearMap.exists_re_inner_rpow_lt_finTwo`,
  `ContinuousLinearMap.exists_numericalRadius_pow_lt_finTwo`: two-dimensional strict-inequality
  witnesses on `EuclideanSpace ℂ (Fin 2)`.

## References

* M. H. M. Rashid, *Certain Upper Bounds on the $A$-Numerical Radius of Operators in
  Semi-Hilbertian Spaces and Their Applications*, arXiv:2507.05398 (2025) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace ContinuousLinearMap

/-! ### Scalar Supporting-Line Bounds and Hölder–McCarthy Inequalities -/

section ScalarTangent

private lemma rpow_tangent_le {c : ℝ} (hc : 0 < c) {r : ℝ} (hr : 1 ≤ r) {t : ℝ} (ht : 0 ≤ t) :
    (1 - r) * c ^ r + r * c ^ (r - 1) * t ≤ t ^ r := by
  rcases hr.eq_or_lt with rfl | hlt
  · simp
  · have hr_pos : 0 < r := zero_lt_one.trans hlt
    have hw₁ : 0 ≤ 1 / r := by positivity
    have hw₂ : 0 ≤ (r - 1) / r := div_nonneg (sub_nonneg.mpr hlt.le) hr_pos.le
    have hw_sum : 1 / r + (r - 1) / r = 1 := by field_simp; ring
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂
      (Real.rpow_nonneg ht r) (Real.rpow_nonneg hc.le r) hw_sum
    have ht_eq : (t ^ r) ^ (1 / r) = t := by
      rw [← Real.rpow_mul ht, mul_one_div_cancel hr_pos.ne', Real.rpow_one]
    have hc_eq : (c ^ r) ^ ((r - 1) / r) = c ^ (r - 1) := by
      rw [← Real.rpow_mul hc.le, mul_div_cancel₀ _ hr_pos.ne']
    rw [ht_eq, hc_eq] at hamgm
    have hmul := mul_le_mul_of_nonneg_left hamgm hr_pos.le
    have hrhs : r * (1 / r * t ^ r + (r - 1) / r * c ^ r) = t ^ r + (r - 1) * c ^ r := by
      field_simp
    linarith

private lemma le_rpow_tangent {c : ℝ} (hc : 0 < c) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    t ^ r ≤ (1 - r) * c ^ r + r * c ^ (r - 1) * t := by
  have hs : 1 ≤ 1 / r := one_le_one_div hr₀ hr₁
  have hcr_pos : 0 < c ^ r := Real.rpow_pos_of_pos hc r
  have hbase := rpow_tangent_le hcr_pos hs (Real.rpow_nonneg ht r)
  have hc1 : (c ^ r) ^ (1 / r) = c := by
    rw [← Real.rpow_mul hc.le, mul_one_div_cancel hr₀.ne', Real.rpow_one]
  have ht1 : (t ^ r) ^ (1 / r) = t := by
    rw [← Real.rpow_mul ht, mul_one_div_cancel hr₀.ne', Real.rpow_one]
  have hc2 : (c ^ r) ^ (1 / r - 1) = c ^ (1 - r) := by
    rw [← Real.rpow_mul hc.le, show r * (1 / r - 1) = 1 - r by field_simp]
  rw [hc1, ht1, hc2] at hbase
  have hfac_pos : 0 < r * c ^ (r - 1) := mul_pos hr₀ (Real.rpow_pos_of_pos hc _)
  have hmul := mul_le_mul_of_nonneg_left hbase hfac_pos.le
  have hc_prod1 : c ^ (r - 1) * c = c ^ r := by
    rw [← Real.rpow_add_one hc.ne', sub_add_cancel]
  have hc_prod2 : c ^ (r - 1) * c ^ (1 - r) = 1 := by
    rw [← Real.rpow_add hc, show r - 1 + (1 - r) = 0 by ring, Real.rpow_zero]
  have hlhs :
      r * c ^ (r - 1) * ((1 - 1 / r) * c + 1 / r * c ^ (1 - r) * t ^ r) =
        (r - 1) * c ^ r + t ^ r := by
    calc r * c ^ (r - 1) * ((1 - 1 / r) * c + 1 / r * c ^ (1 - r) * t ^ r)
        = (r * (1 - 1 / r)) * (c ^ (r - 1) * c) +
            (r * (1 / r)) * (c ^ (r - 1) * c ^ (1 - r)) * t ^ r := by ring
      _ = (r - 1) * c ^ r + t ^ r := by
        rw [hc_prod1, hc_prod2, show r * (1 - 1 / r) = r - 1 by field_simp,
          mul_one_div_cancel hr₀.ne']
        ring
  linarith

end ScalarTangent

section InnerHelpers

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private lemma re_inner_le_of_le {A B : E →L[𝕜] E} (hab : A ≤ B) (x : E) :
    RCLike.re ⟪x, A x⟫_𝕜 ≤ RCLike.re ⟪x, B x⟫_𝕜 := by
  have h := (le_def.mp hab).re_inner_nonneg_right x
  rw [sub_apply, inner_sub_right, map_sub] at h
  linarith

private lemma re_inner_unit_normalize (A : E →L[𝕜] E) {x : E} (hx : x ≠ 0) :
    RCLike.re ⟪x, A x⟫_𝕜 =
      ‖x‖ ^ 2 * RCLike.re ⟪((‖x‖ : 𝕜)⁻¹) • x, A (((‖x‖ : 𝕜)⁻¹) • x)⟫_𝕜 := by
  have hne : (‖x‖ : 𝕜) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
  have hxu : (‖x‖ : 𝕜) • (((‖x‖ : 𝕜)⁻¹) • x) = x := by
    rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
  conv_lhs => rw [← hxu]
  rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, ← mul_assoc,
    ← RCLike.ofReal_mul, ← sq, RCLike.re_ofReal_mul]

private lemma re_inner_real_smul_right [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]
    (a : ℝ) (T : E →L[𝕜] E) (x : E) :
    RCLike.re ⟪x, (a • T) x⟫_𝕜 = a * RCLike.re ⟪x, T x⟫_𝕜 := by
  rw [← IsScalarTower.algebraMap_smul 𝕜 a T, RCLike.algebraMap_eq_ofReal, smul_apply,
    inner_smul_right, RCLike.re_ofReal_mul]

end InnerHelpers

section HolderMcCarthy

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

private lemma cfc_affine_eq {P : E →L[𝕜] E} (hP : 0 ≤ P) (a b : ℝ) :
    cfc (fun t : ℝ ↦ a + b * t) P = a • (1 : E →L[𝕜] E) + b • P := by
  have hPsa : IsSelfAdjoint P := (nonneg_iff_isPositive.mp hP).isSelfAdjoint
  rw [cfc_const_add a (fun t : ℝ ↦ b * t) P (by fun_prop) hPsa, cfc_const_mul_id b P hPsa,
    Algebra.algebraMap_eq_smul_one]

private lemma tangent_loewner_le_rpow {P : E →L[𝕜] E} (hP : 0 ≤ P) {c : ℝ} (hc : 0 < c)
    {r : ℝ} (hr : 1 ≤ r) :
    ((1 - r) * c ^ r) • (1 : E →L[𝕜] E) + (r * c ^ (r - 1)) • P ≤ P ^ r := by
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have hspec : ∀ t ∈ spectrum ℝ P, 0 ≤ t :=
    (StarOrderedRing.nonneg_iff_spectrum_nonneg P
      (nonneg_iff_isPositive.mp hP).isSelfAdjoint).mp hP
  rw [CFC.rpow_eq_cfc_real hP, ← cfc_affine_eq hP]
  exact cfc_mono (fun t ht ↦ rpow_tangent_le hc hr (hspec t ht))
    (by fun_prop) (Real.continuous_rpow_const hr₀).continuousOn

private lemma rpow_le_tangent_loewner {P : E →L[𝕜] E} (hP : 0 ≤ P) {c : ℝ} (hc : 0 < c)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    P ^ r ≤ ((1 - r) * c ^ r) • (1 : E →L[𝕜] E) + (r * c ^ (r - 1)) • P := by
  have hspec : ∀ t ∈ spectrum ℝ P, 0 ≤ t :=
    (StarOrderedRing.nonneg_iff_spectrum_nonneg P
      (nonneg_iff_isPositive.mp hP).isSelfAdjoint).mp hP
  rw [CFC.rpow_eq_cfc_real hP, ← cfc_affine_eq hP]
  exact cfc_mono (fun t ht ↦ le_rpow_tangent hc hr₀ hr₁ (hspec t ht))
    (Real.continuous_rpow_const hr₀.le).continuousOn (by fun_prop)

/-- **Convex Hölder–McCarthy inequality**: for a positive bounded operator `P ≥ 0` on a complete
Hilbert space, real exponent `1 ≤ r`, and unit vector `‖x‖ = 1`,
`(RCLike.re ⟪x, P x⟫_𝕜) ^ r ≤ RCLike.re ⟪x, (P ^ r) x⟫_𝕜`. -/
theorem re_inner_rpow_le {P : E →L[𝕜] E} (hP : 0 ≤ P) {r : ℝ} (hr : 1 ≤ r) {x : E}
    (hx : ‖x‖ = 1) :
    (RCLike.re ⟪x, P x⟫_𝕜) ^ r ≤ RCLike.re ⟪x, (P ^ r) x⟫_𝕜 := by
  set c : ℝ := RCLike.re ⟪x, P x⟫_𝕜
  have hc_nonneg : 0 ≤ c := (nonneg_iff_isPositive.mp hP).re_inner_nonneg_right x
  rcases hc_nonneg.eq_or_lt with h0 | hc_pos
  · rw [← h0, Real.zero_rpow (zero_lt_one.trans_le hr).ne']
    exact (nonneg_iff_isPositive.mp (CFC.rpow_nonneg (a := P) (y := r))).re_inner_nonneg_right x
  · have hloew := re_inner_le_of_le (tangent_loewner_le_rpow hP hc_pos hr) x
    rw [add_apply, inner_add_right, map_add, re_inner_real_smul_right, re_inner_real_smul_right,
      one_def, id_apply, inner_self_eq_norm_sq, hx, one_pow, mul_one] at hloew
    have hcollapse : (1 - r) * c ^ r + r * c ^ (r - 1) * c = c ^ r := by
      have hmul : c ^ (r - 1) * c = c ^ r := by
        rw [← Real.rpow_add_one hc_pos.ne', sub_add_cancel]
      calc (1 - r) * c ^ r + r * c ^ (r - 1) * c
          = (1 - r) * c ^ r + r * (c ^ (r - 1) * c) := by ring
        _ = (1 - r) * c ^ r + r * c ^ r := by rw [hmul]
        _ = c ^ r := by ring
    linarith

/-- Homogeneous **convex Hölder–McCarthy inequality**: for `0 ≤ P`, `1 ≤ r`, and any `x : E`,
`(RCLike.re ⟪x, P x⟫_𝕜) ^ r ≤ RCLike.re ⟪x, (P ^ r) x⟫_𝕜 * ‖x‖ ^ (2 * (r - 1))`. -/
theorem re_inner_rpow_mul_norm_le {P : E →L[𝕜] E} (hP : 0 ≤ P) {r : ℝ} (hr : 1 ≤ r)
    (x : E) :
    (RCLike.re ⟪x, P x⟫_𝕜) ^ r ≤ RCLike.re ⟪x, (P ^ r) x⟫_𝕜 * ‖x‖ ^ (2 * (r - 1)) := by
  by_cases hx : x = 0
  · simp [hx, Real.zero_rpow (zero_lt_one.trans_le hr).ne']
  · set u : E := ((‖x‖ : 𝕜)⁻¹) • x
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ hx_pos.ne']
    have hu_nonneg : 0 ≤ RCLike.re ⟪u, P u⟫_𝕜 :=
      (nonneg_iff_isPositive.mp hP).re_inner_nonneg_right u
    have hunit := re_inner_rpow_le hP hr hu
    have hpow_norm : (‖x‖ ^ 2) ^ r = ‖x‖ ^ 2 * ‖x‖ ^ (2 * (r - 1)) := by
      calc (‖x‖ ^ 2) ^ r
          = (‖x‖ ^ (2 : ℝ)) ^ r := by rw [Real.rpow_two]
        _ = ‖x‖ ^ ((2 : ℝ) * r) := (Real.rpow_mul hx_pos.le 2 r).symm
        _ = ‖x‖ ^ ((2 : ℝ) + 2 * (r - 1)) := by congr 1; ring
        _ = ‖x‖ ^ (2 : ℝ) * ‖x‖ ^ (2 * (r - 1)) := Real.rpow_add hx_pos 2 (2 * (r - 1))
        _ = ‖x‖ ^ 2 * ‖x‖ ^ (2 * (r - 1)) := by rw [Real.rpow_two]
    rw [re_inner_unit_normalize P hx, re_inner_unit_normalize (P ^ r) hx,
      Real.mul_rpow (sq_nonneg ‖x‖) hu_nonneg, hpow_norm]
    calc (‖x‖ ^ 2 * ‖x‖ ^ (2 * (r - 1))) * (RCLike.re ⟪u, P u⟫_𝕜) ^ r
        ≤ (‖x‖ ^ 2 * ‖x‖ ^ (2 * (r - 1))) * RCLike.re ⟪u, (P ^ r) u⟫_𝕜 :=
          mul_le_mul_of_nonneg_left hunit (by positivity)
      _ = ‖x‖ ^ 2 * RCLike.re ⟪u, (P ^ r) u⟫_𝕜 * ‖x‖ ^ (2 * (r - 1)) := by ring

/-- **Concave Hölder–McCarthy inequality**: for a positive bounded operator `P ≥ 0` on a complete
Hilbert space, real exponent `0 < r ≤ 1`, and unit vector `‖x‖ = 1`,
`RCLike.re ⟪x, (P ^ r) x⟫_𝕜 ≤ (RCLike.re ⟪x, P x⟫_𝕜) ^ r`. -/
theorem re_inner_le_rpow {P : E →L[𝕜] E} (hP : 0 ≤ P) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1)
    {x : E} (hx : ‖x‖ = 1) :
    RCLike.re ⟪x, (P ^ r) x⟫_𝕜 ≤ (RCLike.re ⟪x, P x⟫_𝕜) ^ r := by
  set c : ℝ := RCLike.re ⟪x, P x⟫_𝕜
  have hc_nonneg : 0 ≤ c := (nonneg_iff_isPositive.mp hP).re_inner_nonneg_right x
  rcases hc_nonneg.eq_or_lt with h0 | hc_pos
  · rcases hr₁.eq_or_lt with rfl | hlt
    · rw [CFC.rpow_one P hP, Real.rpow_one]
    · rw [← h0, Real.zero_rpow hr₀.ne']
      by_contra! hy_pos
      set y : ℝ := RCLike.re ⟪x, (P ^ r) x⟫_𝕜
      have h1r : 0 < 1 - r := sub_pos.mpr hlt
      set d : ℝ := y / (2 * (1 - r))
      have hd_pos : 0 < d := by positivity
      set ε : ℝ := d ^ (1 / r)
      have hε_pos : 0 < ε := Real.rpow_pos_of_pos hd_pos _
      have hloew := re_inner_le_of_le (rpow_le_tangent_loewner hP hε_pos hr₀ hr₁) x
      rw [add_apply, inner_add_right, map_add, re_inner_real_smul_right, re_inner_real_smul_right,
        one_def, id_apply, inner_self_eq_norm_sq, hx, one_pow, mul_one] at hloew
      have hεr : (1 - r) * ε ^ r = y / 2 := by
        have hpow : ε ^ r = d := by
          rw [← Real.rpow_mul hd_pos.le, one_div_mul_cancel hr₀.ne', Real.rpow_one]
        rw [hpow]
        dsimp only [d]
        field_simp
      have hcz : r * ε ^ (r - 1) * RCLike.re ⟪x, P x⟫_𝕜 = 0 := by
        rw [show RCLike.re ⟪x, P x⟫_𝕜 = 0 from h0.symm, mul_zero]
      linarith
  · have hloew := re_inner_le_of_le (rpow_le_tangent_loewner hP hc_pos hr₀ hr₁) x
    rw [add_apply, inner_add_right, map_add, re_inner_real_smul_right, re_inner_real_smul_right,
      one_def, id_apply, inner_self_eq_norm_sq, hx, one_pow, mul_one] at hloew
    have hcollapse : (1 - r) * c ^ r + r * c ^ (r - 1) * c = c ^ r := by
      have hmul : c ^ (r - 1) * c = c ^ r := by
        rw [← Real.rpow_add_one hc_pos.ne', sub_add_cancel]
      calc (1 - r) * c ^ r + r * c ^ (r - 1) * c
          = (1 - r) * c ^ r + r * (c ^ (r - 1) * c) := by ring
        _ = (1 - r) * c ^ r + r * c ^ r := by rw [hmul]
        _ = c ^ r := by ring
    linarith

/-- Homogeneous **concave Hölder–McCarthy inequality**: for `0 ≤ P`, `0 < r ≤ 1`, and any `x : E`,
`RCLike.re ⟪x, (P ^ r) x⟫_𝕜 ≤ (RCLike.re ⟪x, P x⟫_𝕜) ^ r * ‖x‖ ^ (2 * (1 - r))`. -/
theorem re_inner_le_rpow_mul_norm {P : E →L[𝕜] E} (hP : 0 ≤ P) {r : ℝ} (hr₀ : 0 < r)
    (hr₁ : r ≤ 1) (x : E) :
    RCLike.re ⟪x, (P ^ r) x⟫_𝕜 ≤ (RCLike.re ⟪x, P x⟫_𝕜) ^ r * ‖x‖ ^ (2 * (1 - r)) := by
  by_cases hx : x = 0
  · simp [hx, Real.zero_rpow hr₀.ne']
  · set u : E := ((‖x‖ : 𝕜)⁻¹) • x
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ hx_pos.ne']
    have hu_nonneg : 0 ≤ RCLike.re ⟪u, P u⟫_𝕜 :=
      (nonneg_iff_isPositive.mp hP).re_inner_nonneg_right u
    have hunit := re_inner_le_rpow hP hr₀ hr₁ hu
    have hpow_norm : ‖x‖ ^ 2 = (‖x‖ ^ 2) ^ r * ‖x‖ ^ (2 * (1 - r)) := by
      calc ‖x‖ ^ 2
          = ‖x‖ ^ (2 : ℝ) := (Real.rpow_two ‖x‖).symm
        _ = ‖x‖ ^ ((2 : ℝ) * r + 2 * (1 - r)) := by congr 1; ring
        _ = ‖x‖ ^ ((2 : ℝ) * r) * ‖x‖ ^ (2 * (1 - r)) :=
            Real.rpow_add hx_pos (2 * r) (2 * (1 - r))
        _ = (‖x‖ ^ (2 : ℝ)) ^ r * ‖x‖ ^ (2 * (1 - r)) := by rw [Real.rpow_mul hx_pos.le]
        _ = (‖x‖ ^ 2) ^ r * ‖x‖ ^ (2 * (1 - r)) := by rw [Real.rpow_two]
    rw [re_inner_unit_normalize (P ^ r) hx, re_inner_unit_normalize P hx,
      Real.mul_rpow (sq_nonneg ‖x‖) hu_nonneg]
    calc ‖x‖ ^ 2 * RCLike.re ⟪u, (P ^ r) u⟫_𝕜
        ≤ ‖x‖ ^ 2 * (RCLike.re ⟪u, P u⟫_𝕜) ^ r :=
          mul_le_mul_of_nonneg_left hunit (sq_nonneg ‖x‖)
      _ = ((‖x‖ ^ 2) ^ r * ‖x‖ ^ (2 * (1 - r))) * (RCLike.re ⟪u, P u⟫_𝕜) ^ r := by
          rw [← hpow_norm]
      _ = (‖x‖ ^ 2) ^ r * (RCLike.re ⟪u, P u⟫_𝕜) ^ r * ‖x‖ ^ (2 * (1 - r)) := by ring

end HolderMcCarthy

section IntegerPower

attribute [local instance] ContinuousLinearMap.realAlgebra ContinuousLinearMap.realIsScalarTower

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- **Integer-power Hölder–McCarthy inequality**: for a positive bounded operator `P ≥ 0` on a
complete Hilbert space, integer exponent `1 ≤ n`, and unit vector `‖x‖ = 1`,
`(RCLike.re ⟪x, P x⟫_𝕜) ^ n ≤ RCLike.re ⟪x, (P ^ n) x⟫_𝕜`. -/
theorem re_inner_pow_le {P : E →L[𝕜] E} (hP : 0 ≤ P) {n : ℕ} (hn : 1 ≤ n) {x : E}
    (hx : ‖x‖ = 1) :
    (RCLike.re ⟪x, P x⟫_𝕜) ^ n ≤ RCLike.re ⟪x, (P ^ n) x⟫_𝕜 := by
  have hr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h := re_inner_rpow_le hP hr hx
  rwa [Real.rpow_natCast, CFC.rpow_natCast P n hP] at h

end IntegerPower

/-! ### Berger's Numerical Radius Power Inequality -/

section Berger

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma re_inner_pow_le_one_of_numericalRadius_le_one {S : E →L[ℂ] E}
    (hS : S.numericalRadius ≤ 1) {n : ℕ} (hn : 1 ≤ n) {x : E} (hx : ‖x‖ = 1) :
    (⟪x, (S ^ n) x⟫_ℂ).re ≤ 1 := by
  have hn_ne : n ≠ 0 := Nat.ne_zero_of_lt hn
  set ζ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hprim : IsPrimitiveRoot ζ₀ n := Complex.isPrimitiveRoot_exp n hn_ne
  have hζ₀_norm : ‖ζ₀‖ = 1 := by
    have hexp : (2 * Real.pi * Complex.I / (n : ℂ)) = ((2 * Real.pi / n : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [show ζ₀ = Complex.exp (2 * Real.pi * Complex.I / n) from rfl, hexp]
    exact Complex.norm_exp_ofReal_mul_I _
  set ω : ℕ → ℂ := fun k ↦ ζ₀ ^ k
  set P : ℕ → E →L[ℂ] E := fun k ↦ ∑ m ∈ Finset.range n, (ω k • S) ^ m
  have htel : ∀ k : ℕ, (1 - ω k • S) * P k = 1 - S ^ n := fun k ↦ by
    have h1 : (1 - ω k • S) * P k = 1 - (ω k • S) ^ n := mul_neg_geom_sum (ω k • S) n
    have hωn : (ω k) ^ n = 1 := by
      dsimp only [ω]
      rw [pow_right_comm, hprim.pow_eq_one, one_pow]
    rw [h1, smul_pow, hωn, one_smul]
  have hsum_ω : ∀ m ∈ Finset.range n,
      (∑ k ∈ Finset.range n, (ω k) ^ m) = if m = 0 then (n : ℂ) else 0 := by
    intro m hm
    by_cases hm0 : m = 0
    · simp [hm0]
    · simp only [hm0, ↓reduceIte]
      have hmn : m < n := Finset.mem_range.mp hm
      have hne1 : ζ₀ ^ m ≠ 1 := hprim.pow_ne_one_of_pos_of_lt hm0 hmn
      have hsub_ne : ζ₀ ^ m - 1 ≠ 0 := sub_ne_zero.mpr hne1
      have hmul0 : (ζ₀ ^ m - 1) * ∑ k ∈ Finset.range n, (ζ₀ ^ m) ^ k = 0 := by
        rw [mul_geom_sum, pow_right_comm, hprim.pow_eq_one, one_pow, sub_self]
      have hzero : ∑ k ∈ Finset.range n, (ζ₀ ^ m) ^ k = 0 :=
        (mul_eq_zero.mp hmul0).resolve_left hsub_ne
      simpa only [ω, pow_right_comm] using hzero
  have hsum_P : ∑ k ∈ Finset.range n, P k = (n : ℂ) • (1 : E →L[ℂ] E) := by
    calc ∑ k ∈ Finset.range n, P k
        = ∑ k ∈ Finset.range n, ∑ m ∈ Finset.range n, ((ω k) ^ m) • (S ^ m) := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ smul_pow _ _ _
      _ = ∑ m ∈ Finset.range n, (∑ k ∈ Finset.range n, (ω k) ^ m) • (S ^ m) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ ↦ (Finset.sum_smul).symm
      _ = ∑ m ∈ Finset.range n, (if m = 0 then (n : ℂ) else 0) • (S ^ m) := by
          refine Finset.sum_congr rfl fun m hm ↦ by rw [hsum_ω m hm]
      _ = (n : ℂ) • (1 : E →L[ℂ] E) := by
          simp [Finset.mem_range.mpr hn]
  set z : ℕ → E := fun k ↦ P k x
  have hz_sum : ∑ k ∈ Finset.range n, z k = (n : ℂ) • x := by
    have h := congrArg (fun A : E →L[ℂ] E ↦ A x) hsum_P
    simpa only [sum_apply, smul_apply, one_def, id_apply, z] using h
  have hz_tel : ∀ k : ℕ, (1 - ω k • S) (z k) = (1 - S ^ n) x := fun k ↦ by
    change ((1 - ω k • S) * P k) x = (1 - S ^ n) x
    exact congrArg (fun A : E →L[ℂ] E ↦ A x) (htel k)
  have hidentity :
      ⟪(n : ℂ) • x, (1 - S ^ n) x⟫_ℂ = ∑ k ∈ Finset.range n, ⟪z k, (1 - ω k • S) (z k)⟫_ℂ := by
    rw [← hz_sum, sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [hz_tel k]
  have hterm_nonneg : ∀ k ∈ Finset.range n, 0 ≤ (⟪z k, (1 - ω k • S) (z k)⟫_ℂ).re := by
    intro k _
    have hω_norm : ‖ω k‖ = 1 := by simp [ω, hζ₀_norm]
    have hquad : (⟪z k, (ω k • S) (z k)⟫_ℂ).re ≤ ‖z k‖ ^ 2 := by
      calc (⟪z k, (ω k • S) (z k)⟫_ℂ).re
          ≤ ‖⟪z k, (ω k • S) (z k)⟫_ℂ‖ := Complex.re_le_norm _
        _ = ‖ω k‖ * ‖⟪z k, S (z k)⟫_ℂ‖ := by rw [smul_apply, inner_smul_right, norm_mul]
        _ ≤ 1 * (S.numericalRadius * ‖z k‖ ^ 2) := by
          rw [hω_norm]
          exact mul_le_mul_of_nonneg_left (S.norm_inner_apply_self_le_numericalRadius (z k))
            zero_le_one
        _ ≤ ‖z k‖ ^ 2 := by nlinarith [sq_nonneg ‖z k‖]
    have hzz : (⟪z k, z k⟫_ℂ).re = ‖z k‖ ^ 2 := by
      simpa only [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (z k)
    rw [sub_apply, one_def, id_apply, inner_sub_right, Complex.sub_re, hzz]
    linarith
  have hsum_nonneg : 0 ≤ (⟪(n : ℂ) • x, (1 - S ^ n) x⟫_ℂ).re := by
    rw [hidentity, Complex.re_sum]
    exact Finset.sum_nonneg hterm_nonneg
  have hlhs_re : (⟪(n : ℂ) • x, (1 - S ^ n) x⟫_ℂ).re = (n : ℝ) * (1 - (⟪x, (S ^ n) x⟫_ℂ).re) := by
    rw [inner_smul_left, Complex.conj_natCast, sub_apply, one_def, id_apply, inner_sub_right,
      inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow]
    have hcast : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
    rw [hcast, Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re]
  rw [hlhs_re] at hsum_nonneg
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  nlinarith

private lemma numericalRadius_pow_le_one_of_le_one {S : E →L[ℂ] E} (hS : S.numericalRadius ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) : (S ^ n).numericalRadius ≤ 1 := by
  rw [numericalRadius_le_iff zero_le_one]
  intro x hx
  set w : ℂ := ⟪x, (S ^ n) x⟫_ℂ
  set θ : ℝ := Complex.arg w
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hn)
  set η : ℂ := Complex.exp (((-θ / n : ℝ) : ℂ) * Complex.I)
  have hη_norm : ‖η‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hη_pow : η ^ n = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    dsimp only [η]
    rw [← Complex.exp_natCast_mul]
    congr 1
    have hdiv : (n : ℂ) * ((-θ / n : ℝ) : ℂ) = ((-θ : ℝ) : ℂ) := by
      exact_mod_cast mul_div_cancel₀ (-θ) hn_ne
    rw [← mul_assoc, hdiv]
  have hηS : (η • S).numericalRadius ≤ 1 := by
    rw [numericalRadius_smul, hη_norm, one_mul]; exact hS
  have hre := re_inner_pow_le_one_of_numericalRadius_le_one hηS hn hx
  have hpolar : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * w = (‖w‖ : ℂ) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
    rw [show Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) *
          ((‖w‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        (‖w‖ : ℂ) * (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((θ : ℂ) * Complex.I)) by ring,
      ← Complex.exp_add]
    have hadd : ((-θ : ℝ) : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by push_cast; ring
    rw [hadd, Complex.exp_zero, mul_one]
  have hre_eq : (⟪x, ((η • S) ^ n) x⟫_ℂ).re = ‖w‖ := by
    rw [smul_pow, smul_apply, inner_smul_right, hη_pow,
      show ⟪x, (S ^ n) x⟫_ℂ = w from rfl, hpolar, Complex.ofReal_re]
  rwa [hre_eq] at hre

/-- **Berger's numerical radius power inequality**: for every bounded linear operator
`T : E →L[ℂ] E` on a complex normed inner product space and every natural number `n : ℕ`,
`(T ^ n).numericalRadius ≤ T.numericalRadius ^ n`. -/
theorem numericalRadius_pow_le (T : E →L[ℂ] E) (n : ℕ) :
    (T ^ n).numericalRadius ≤ T.numericalRadius ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, pow_zero]
    by_cases hE : Subsingleton E
    · rw [numericalRadius_eq_zero_of_subsingleton]; exact zero_le_one
    · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hE
      rw [numericalRadius_one]
  · rcases T.numericalRadius_nonneg.eq_or_lt with hw0 | hw_pos
    · have hT0 : T = 0 := T.numericalRadius_eq_zero_iff.mp hw0.symm
      rw [hT0, zero_pow hn.ne', numericalRadius_zero, zero_pow hn.ne']
    · set S : E →L[ℂ] E := ((T.numericalRadius⁻¹ : ℝ) : ℂ) • T
      have hS : S.numericalRadius ≤ 1 := by
        rw [numericalRadius_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
      have hSn := numericalRadius_pow_le_one_of_le_one hS hn
      rw [smul_pow, numericalRadius_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hw_pos), inv_pow] at hSn
      simpa only [mul_one] using (inv_mul_le_iff₀ (pow_pos hw_pos n)).mp hSn

end Berger

/-! ### Two-Dimensional Strict-Inequality Witnesses -/

/-- Strict-inequality witness for `re_inner_rpow_le` on `EuclideanSpace ℂ (Fin 2)`: the rank-one
orthogonal projection `P = e₀ ⊗ e₀^*` and unit vector `x = (e₀ + e₁) / √2` satisfy `0 ≤ P`,
`‖x‖ = 1`, and `(RCLike.re ⟪x, P x⟫_ℂ) ^ (2 : ℝ) < RCLike.re ⟪x, (P ^ (2 : ℝ)) x⟫_ℂ`. -/
theorem exists_re_inner_rpow_lt_finTwo :
    ∃ (P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (x : EuclideanSpace ℂ (Fin 2)),
      0 ≤ P ∧ ‖x‖ = 1 ∧
        (RCLike.re ⟪x, P x⟫_ℂ) ^ (2 : ℝ) < RCLike.re ⟪x, (P ^ (2 : ℝ)) x⟫_ℂ := by
  set e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  set e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have he₀ : ‖e₀‖ = 1 := horth.1 0
  have he₁ : ‖e₁‖ = 1 := horth.1 1
  have he₀₀ : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₀, RCLike.ofReal_one, one_pow]
  have he₁₁ : ⟪e₁, e₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₁, RCLike.ofReal_one, one_pow]
  have he₀₁ : ⟪e₀, e₁⟫_ℂ = 0 := horth.2 (by decide)
  have he₁₀ : ⟪e₁, e₀⟫_ℂ = 0 := horth.2 (by decide)
  set P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ e₀ e₀
  have hP : 0 ≤ P := nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self e₀)
  have hP_sq : P ^ (2 : ℝ) = P := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, CFC.rpow_natCast P 2 hP, sq]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change P (P v) = P v
    simp only [P, InnerProductSpace.rankOne_apply, inner_smul_right, he₀₀, mul_one]
  set s : ℝ := (Real.sqrt 2)⁻¹
  have hs_pos : 0 < s := by positivity
  have hs_sq : s ^ 2 = 1 / 2 := by
    dsimp only [s]
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  set x : EuclideanSpace ℂ (Fin 2) := (s : ℂ) • (e₀ + e₁)
  have hx_norm : ‖x‖ = 1 := by
    have hsum_sq : ‖e₀ + e₁‖ ^ 2 = 2 := by
      have hinner : ⟪e₀ + e₁, e₀ + e₁⟫_ℂ = 2 := by
        simp only [inner_add_left, inner_add_right, he₀₀, he₁₁, he₀₁, he₁₀]
        norm_num
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hinner]
      norm_num
    have hsum_norm : ‖e₀ + e₁‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg (e₀ + e₁)), hsum_sq]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos, hsum_norm]
    exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hxPx : RCLike.re ⟪x, P x⟫_ℂ = 1 / 2 := by
    have hPx : P x = (s : ℂ) • e₀ := by
      simp only [P, x, InnerProductSpace.rankOne_apply, inner_smul_right, inner_add_right,
        he₀₀, he₀₁, add_zero, mul_one]
    have hinner : ⟪x, P x⟫_ℂ = ((s ^ 2 : ℝ) : ℂ) := by
      rw [hPx, show x = (s : ℂ) • (e₀ + e₁) from rfl, inner_smul_left, inner_smul_right,
        inner_add_left, Complex.conj_ofReal, he₀₀, he₁₀, add_zero, mul_one, ← Complex.ofReal_mul,
        ← sq]
    rw [hinner, RCLike.re_to_complex, Complex.ofReal_re, hs_sq]
  refine ⟨P, x, hP, hx_norm, ?_⟩
  rw [hP_sq, hxPx, Real.rpow_two]
  norm_num

/-- Strict-inequality witness for `numericalRadius_pow_le` on `EuclideanSpace ℂ (Fin 2)`: the
nilpotent Jordan shift `jordanShiftFinTwo` satisfies
`(jordanShiftFinTwo ^ 2).numericalRadius = 0 < 1 / 4 = jordanShiftFinTwo.numericalRadius ^ 2`. -/
theorem exists_numericalRadius_pow_lt_finTwo :
    ∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      (T ^ 2).numericalRadius < T.numericalRadius ^ 2 := by
  refine ⟨jordanShiftFinTwo, ?_⟩
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have h10 : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℂ), EuclideanSpace.single 0 1⟫_ℂ = 0 :=
    horth.2 (by decide)
  have hsq : jordanShiftFinTwo ^ 2 = 0 := by
    rw [sq]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change jordanShiftFinTwo (jordanShiftFinTwo v) = 0
    rw [jordanShiftFinTwo_def]
    simp only [InnerProductSpace.rankOne_apply, inner_smul_right, h10, mul_zero, zero_smul]
  rw [hsq, numericalRadius_zero, numericalRadius_jordanShiftFinTwo]
  norm_num

end ContinuousLinearMap
