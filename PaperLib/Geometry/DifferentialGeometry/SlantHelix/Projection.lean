module

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import PaperLib.Geometry.DifferentialGeometry.Lancret

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Orthogonal Projections of Space Curves onto Planes Normal to a Unit Axis

This module defines the orthogonal projection `curveProjOrth γ u t = γ t - ⟪γ t, u⟫ • u` onto
$u^\perp$ in `EuclideanSpace ℝ (Fin 3)` ($\mathbb{R}^3$) and establishes its $C^n$ regularity,
first and second derivatives, speed, cross product, signed curvature, Frenet curvature, and
vanishing torsion.

## Main declarations

- `InnerProductGeometry.curveProjOrth`, `InnerProductGeometry.inner_curveProjOrth_eq_zero`,
  `InnerProductGeometry.contDiffAt_curveProjOrth`, `InnerProductGeometry.contDiffOn_curveProjOrth`,
  `InnerProductGeometry.hasDerivAt_curveProjOrth`, `InnerProductGeometry.deriv_curveProjOrth`,
  `InnerProductGeometry.deriv_deriv_curveProjOrth`.
- `InnerProductGeometry.norm_deriv_curveProjOrth`,
  `InnerProductGeometry.cross3_deriv_curveProjOrth`,
  `InnerProductGeometry.signedCurvature_curveProjOrth`,
  `InnerProductGeometry.signedCurvature_curveProjOrth_eq_div_sqrt`,
  `InnerProductGeometry.frenetCurvature_curveProjOrth`,
  `InnerProductGeometry.frenetCurvature_curveProjOrth_eq_div_sqrt`,
  `InnerProductGeometry.frenetTorsion_curveProjOrth`.

## References

* Cetin Camci, Levent Kula, Mesut Altinok, *On Spherical Slant Helices in Euclidean 3-Space*,
  arXiv:1308.5532 (2013) (source licensed under CC BY 3.0).
-/

public section

open Filter Set Topology
open scoped ContDiff RealInnerProductSpace

namespace InnerProductGeometry

section SlantHelixProjection

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma rpow_three_halves_eq_mul_sqrt_proj {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * √x := by
  rcases hx.eq_or_lt with rfl | hxpos
  · norm_num
  · rw [show (3 : ℝ) / 2 = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hxpos, Real.rpow_one,
      Real.sqrt_eq_rpow, one_div]

/-- Orthogonal projection $\pi_u(\gamma)(t) = \gamma(t) - \langle \gamma(t), u \rangle u$
onto $u^\perp$. -/
noncomputable def curveProjOrth (γ : ℝ → ℝ³) (u : ℝ³) (t : ℝ) : ℝ³ := γ t - ⟪γ t, u⟫ • u

/-- Definitional unfolding of `InnerProductGeometry.curveProjOrth`. -/
lemma curveProjOrth_def (γ : ℝ → ℝ³) (u : ℝ³) (t : ℝ) :
    curveProjOrth γ u t = γ t - ⟪γ t, u⟫ • u := by rfl

/-- Evaluation of `InnerProductGeometry.curveProjOrth`. -/
@[simp, grind =] lemma curveProjOrth_apply (γ : ℝ → ℝ³) (u : ℝ³) (t : ℝ) :
    curveProjOrth γ u t = γ t - ⟪γ t, u⟫ • u := by rfl

/-- When $\|u\| = 1$, `InnerProductGeometry.curveProjOrth γ u t` is orthogonal to $u$. -/
theorem inner_curveProjOrth_eq_zero {γ : ℝ → ℝ³} {u : ℝ³} (hu : ‖u‖ = 1) (t : ℝ) :
    ⟪curveProjOrth γ u t, u⟫ = 0 := by
  rw [curveProjOrth_def, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]; ring

/-- Left-argument form of orthogonality of `curveProjOrth γ u t` to unit $u$. -/
theorem inner_left_curveProjOrth_eq_zero {γ : ℝ → ℝ³} {u : ℝ³} (hu : ‖u‖ = 1) (t : ℝ) :
    ⟪u, curveProjOrth γ u t⟫ = 0 := by rw [real_inner_comm, inner_curveProjOrth_eq_zero hu t]

private noncomputable def projOrthCLM (u : ℝ³) : ℝ³ →L[ℝ] ℝ³ :=
  ContinuousLinearMap.id ℝ ℝ³ - (innerSL ℝ u).smulRight u

private lemma curveProjOrth_eq_comp (γ : ℝ → ℝ³) (u : ℝ³) :
    curveProjOrth γ u = fun t ↦ projOrthCLM u (γ t) := by
  ext t i; simp [projOrthCLM, real_inner_comm]

/-- `InnerProductGeometry.curveProjOrth γ u` inherits `ContDiffAt` regularity from $\gamma$. -/
theorem contDiffAt_curveProjOrth {n : WithTop ℕ∞} {γ : ℝ → ℝ³} {u : ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ n γ t) : ContDiffAt ℝ n (curveProjOrth γ u) t := by
  rw [curveProjOrth_eq_comp]; exact (projOrthCLM u).contDiff.contDiffAt.comp t hγ

/-- `InnerProductGeometry.curveProjOrth γ u` inherits `ContDiffOn` regularity from $\gamma$. -/
theorem contDiffOn_curveProjOrth {n : WithTop ℕ∞} {γ : ℝ → ℝ³} {u : ℝ³} {s : Set ℝ}
    (hγ : ContDiffOn ℝ n γ s) : ContDiffOn ℝ n (curveProjOrth γ u) s := by
  rw [curveProjOrth_eq_comp]; exact (projOrthCLM u).contDiff.comp_contDiffOn hγ

/-- `HasDerivAt` formula for `InnerProductGeometry.curveProjOrth`. -/
theorem hasDerivAt_curveProjOrth {γ : ℝ → ℝ³} {u γ' : ℝ³} {t : ℝ} (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (curveProjOrth γ u) (γ' - ⟪γ', u⟫ • u) t := by
  have h := hγ.inner ℝ (hasDerivAt_const t u); rw [inner_zero_right, zero_add] at h
  exact hγ.sub (h.smul_const u)

/-- First derivative of `InnerProductGeometry.curveProjOrth`. -/
theorem deriv_curveProjOrth {γ : ℝ → ℝ³} {u : ℝ³} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) :
    deriv (curveProjOrth γ u) t = deriv γ t - ⟪deriv γ t, u⟫ • u :=
  (hasDerivAt_curveProjOrth hγ.hasDerivAt).deriv

/-- Second derivative of `InnerProductGeometry.curveProjOrth`. -/
theorem deriv_deriv_curveProjOrth {γ : ℝ → ℝ³} {u : ℝ³} {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t) :
    deriv (deriv (curveProjOrth γ u)) t = deriv (deriv γ) t - ⟪deriv (deriv γ) t, u⟫ • u := by
  have hev : deriv (curveProjOrth γ u) =ᶠ[nhds t] fun s ↦ deriv γ s - ⟪deriv γ s, u⟫ • u := by
    filter_upwards [hγ.eventually (by simp)] with s hs
    exact deriv_curveProjOrth (hs.differentiableAt (by norm_num))
  rw [hev.deriv_eq]
  exact (hasDerivAt_curveProjOrth ((hγ.derivWithin (m := 1)
    (by norm_num)).differentiableAt one_ne_zero).hasDerivAt).deriv

private lemma deriv3_curveProjOrth {γ : ℝ → ℝ³} {u : ℝ³} {t : ℝ} (hγ : ContDiffAt ℝ 3 γ t) :
    deriv (deriv (deriv (curveProjOrth γ u))) t =
      deriv (deriv (deriv γ)) t - ⟪deriv (deriv (deriv γ)) t, u⟫ • u := by
  have hev : deriv (deriv (curveProjOrth γ u)) =ᶠ[nhds t]
      fun s ↦ deriv (deriv γ) s - ⟪deriv (deriv γ) s, u⟫ • u := by
    filter_upwards [hγ.eventually (by simp)] with s hs
    exact deriv_deriv_curveProjOrth (hs.of_le (by norm_num))
  rw [hev.deriv_eq]
  exact (hasDerivAt_curveProjOrth (((hγ.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1)
    (by norm_num)).differentiableAt one_ne_zero).hasDerivAt).deriv

private lemma inner_u_sub_proj {u v : ℝ³} (hu : ‖u‖ = 1) : ⟪u, v - ⟪v, u⟫ • u⟫ = 0 := by
  rw [real_inner_comm, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]; ring

/-- Speed formula for the orthogonal projection $\pi_u(\gamma)$ onto $u^\perp$. -/
theorem norm_deriv_curveProjOrth {γ : ℝ → ℝ³} {u : ℝ³} {t a₀ θ : ℝ}
    (hu : ‖u‖ = 1) (hγ : DifferentiableAt ℝ γ t)
    (hT : ⟪curveTangent γ t, u⟫ = -Real.cos θ / √(1 + a₀ ^ 2)) :
    ‖deriv (curveProjOrth γ u) t‖ =
      ‖deriv γ t‖ * √(a₀ ^ 2 + Real.sin θ ^ 2) / √(1 + a₀ ^ 2) := by
  by_cases hreg : deriv γ t = 0
  · rw [deriv_curveProjOrth hγ, hreg, inner_zero_left, zero_smul, sub_zero, norm_zero, zero_mul,
      zero_div]
  · have hds : deriv γ t = ‖deriv γ t‖ • curveTangent γ t := by
      rw [curveTangent_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hreg), one_smul]
    have hproj : deriv (curveProjOrth γ u) t =
        ‖deriv γ t‖ • (curveTangent γ t - ⟪curveTangent γ t, u⟫ • u) := by
      rw [deriv_curveProjOrth hγ]; conv_lhs => rw [hds]
      rw [real_inner_smul_left, smul_sub, smul_smul]
    have hsq : ‖curveTangent γ t - ⟪curveTangent γ t, u⟫ • u‖ ^ 2 =
        (a₀ ^ 2 + Real.sin θ ^ 2) / (1 + a₀ ^ 2) := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      have hTu : ⟪u, curveTangent γ t⟫ = ⟪curveTangent γ t, u⟫ := real_inner_comm _ _
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_curveTangent hreg, hu,
        hTu, hT]
      have h1a : 0 < 1 + a₀ ^ 2 := by positivity
      have hsq_rt : √(1 + a₀ ^ 2) ^ 2 = 1 + a₀ ^ 2 := Real.sq_sqrt h1a.le
      have htrig := Real.sin_sq_add_cos_sq θ
      field_simp [h1a.ne']; nlinarith [hsq_rt, htrig]
    have hnorm : ‖curveTangent γ t - ⟪curveTangent γ t, u⟫ • u‖ =
        √(a₀ ^ 2 + Real.sin θ ^ 2) / √(1 + a₀ ^ 2) := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [hsq, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    rw [hproj, norm_smul, Real.norm_eq_abs, abs_norm, hnorm, mul_div_assoc']

private lemma cross3_eq_inner_smul_of_cross3_eq_zero {u z : ℝ³} (hu : ‖u‖ = 1)
    (hz : cross3 u z = 0) : z = ⟪z, u⟫ • u := by
  have h1 := cross3_cross3_right u u z
  rw [hz, cross3_zero_right, real_inner_self_eq_norm_sq, hu, one_pow, one_smul,
    real_inner_comm] at h1
  exact (sub_eq_zero.mp h1.symm).symm

/-- Cross-product formula for the orthogonal projection $\pi_u(\gamma)$ onto $u^\perp$. -/
theorem cross3_deriv_curveProjOrth {γ : ℝ → ℝ³} {u : ℝ³} {t a₀ θ : ℝ}
    (hu : ‖u‖ = 1) (hγ : ContDiffAt ℝ 2 γ t) (hreg : deriv γ t ≠ 0)
    (hacc : curveNormalAccel γ t ≠ 0)
    (hB : ⟪curveBinormal γ t, u⟫ = Real.sin θ / √(1 + a₀ ^ 2)) :
    cross3 (deriv (curveProjOrth γ u) t) (deriv (deriv (curveProjOrth γ u)) t) =
      (‖deriv γ t‖ ^ 3 * frenetCurvature γ t * (Real.sin θ / √(1 + a₀ ^ 2))) • u := by
  have hd1 := deriv_curveProjOrth (u := u) (hγ.differentiableAt (by norm_num))
  have hd2 := deriv_deriv_curveProjOrth (u := u) hγ
  have huxz : cross3 u
      (cross3 (deriv (curveProjOrth γ u) t) (deriv (deriv (curveProjOrth γ u)) t)) = 0 := by
    rw [cross3_cross3_right, hd1, hd2, inner_u_sub_proj hu, inner_u_sub_proj hu,
      zero_smul, zero_smul, sub_zero]
  rw [cross3_eq_inner_smul_of_cross3_eq_zero hu huxz]; congr 1
  rw [← tripleProduct3_eq_inner_cross3_left, hd1, hd2, sub_eq_add_neg, sub_eq_add_neg]
  simp only [tripleProduct3_add_left, tripleProduct3_add_mid, ← neg_smul,
    tripleProduct3_smul_left, tripleProduct3_smul_mid, tripleProduct3_self_outer,
    tripleProduct3_self_right, mul_zero, add_zero]
  rw [tripleProduct3_eq_inner_cross3_left]
  have hcr : cross3 (deriv γ t) (deriv (deriv γ) t) =
      (‖deriv γ t‖ ^ 3 * frenetCurvature γ t) • curveBinormal γ t := by
    have hnorm := norm_crossProduct_deriv_eq_mul_norm_curveNormalAccel γ t
    rw [curveBinormal_eq_crossProduct_deriv γ t, ← cross3_def, frenetCurvature_def, smul_smul,
      cross3_def, hnorm]
    have hnv : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
    have ha0 : ‖curveNormalAccel γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hacc
    rw [show ‖deriv γ t‖ ^ 3 * ((‖deriv γ t‖ ^ 2)⁻¹ * ‖curveNormalAccel γ t‖) *
        (‖deriv γ t‖ * ‖curveNormalAccel γ t‖)⁻¹ = 1 by field_simp [hnv, ha0], one_smul]
  rw [hcr, real_inner_smul_left, hB, mul_assoc]

private lemma projOrth_curv_ratio {v κ a₀ θ s : ℝ} (hv0 : v ≠ 0)
    (hden : a₀ ^ 2 + Real.sin θ ^ 2 ≠ 0) :
    v ^ 3 * κ * (s / √(1 + a₀ ^ 2)) / (v * √(a₀ ^ 2 + Real.sin θ ^ 2) / √(1 + a₀ ^ 2)) ^ 3 =
      (1 + a₀ ^ 2) * s / ((a₀ ^ 2 + Real.sin θ ^ 2) ^ ((3 : ℝ) / 2)) * κ := by
  have ha2 : 0 < a₀ ^ 2 + Real.sin θ ^ 2 := lt_of_le_of_ne (by positivity) hden.symm
  have h1a : 0 < 1 + a₀ ^ 2 := by positivity
  rw [rpow_three_halves_eq_mul_sqrt_proj ha2.le, div_pow, mul_pow,
    pow_succ √(a₀ ^ 2 + Real.sin θ ^ 2), Real.sq_sqrt ha2.le,
    pow_succ √(1 + a₀ ^ 2), Real.sq_sqrt h1a.le]
  field_simp [hv0, (Real.sqrt_pos.mpr ha2).ne', (Real.sqrt_pos.mpr h1a).ne', ha2.ne', h1a.ne']

/-- Signed curvature formula (real-power `3 / 2` form) for $\pi_u(\gamma)$. -/
theorem signedCurvature_curveProjOrth {γ : ℝ → ℝ³} {u : ℝ³} {t a₀ θ : ℝ}
    (hu : ‖u‖ = 1) (hden : a₀ ^ 2 + Real.sin θ ^ 2 ≠ 0) (hγ : ContDiffAt ℝ 2 γ t)
    (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0)
    (hT : ⟪curveTangent γ t, u⟫ = -Real.cos θ / √(1 + a₀ ^ 2))
    (hB : ⟪curveBinormal γ t, u⟫ = Real.sin θ / √(1 + a₀ ^ 2)) :
    tripleProduct3 (deriv (curveProjOrth γ u) t) (deriv (deriv (curveProjOrth γ u)) t) u /
        ‖deriv (curveProjOrth γ u) t‖ ^ 3 =
      (1 + a₀ ^ 2) * Real.sin θ / (a₀ ^ 2 + Real.sin θ ^ 2) ^ ((3 : ℝ) / 2) *
        frenetCurvature γ t := by
  rw [tripleProduct3_eq_inner_cross3_left, cross3_deriv_curveProjOrth hu hγ hreg hacc hB,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
    norm_deriv_curveProjOrth hu (hγ.differentiableAt (by norm_num)) hT]
  exact projOrth_curv_ratio (norm_ne_zero_iff.mpr hreg) hden

/-- Square-root denominator form of `InnerProductGeometry.signedCurvature_curveProjOrth`. -/
theorem signedCurvature_curveProjOrth_eq_div_sqrt {γ : ℝ → ℝ³} {u : ℝ³} {t a₀ θ : ℝ}
    (hu : ‖u‖ = 1) (hden : a₀ ^ 2 + Real.sin θ ^ 2 ≠ 0) (hγ : ContDiffAt ℝ 2 γ t)
    (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0)
    (hT : ⟪curveTangent γ t, u⟫ = -Real.cos θ / √(1 + a₀ ^ 2))
    (hB : ⟪curveBinormal γ t, u⟫ = Real.sin θ / √(1 + a₀ ^ 2)) :
    tripleProduct3 (deriv (curveProjOrth γ u) t) (deriv (deriv (curveProjOrth γ u)) t) u /
        ‖deriv (curveProjOrth γ u) t‖ ^ 3 = (1 + a₀ ^ 2) * Real.sin θ /
          ((a₀ ^ 2 + Real.sin θ ^ 2) * √(a₀ ^ 2 + Real.sin θ ^ 2)) * frenetCurvature γ t := by
  rw [signedCurvature_curveProjOrth hu hden hγ hreg hacc hT hB,
    rpow_three_halves_eq_mul_sqrt_proj (by positivity)]

/-- Frenet curvature formula (real-power `3 / 2` form) for $\pi_u(\gamma)$. -/
theorem frenetCurvature_curveProjOrth {γ : ℝ → ℝ³} {u : ℝ³} {t a₀ θ : ℝ}
    (hu : ‖u‖ = 1) (hden : a₀ ^ 2 + Real.sin θ ^ 2 ≠ 0) (hγ : ContDiffAt ℝ 2 γ t)
    (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0)
    (hT : ⟪curveTangent γ t, u⟫ = -Real.cos θ / √(1 + a₀ ^ 2))
    (hB : ⟪curveBinormal γ t, u⟫ = Real.sin θ / √(1 + a₀ ^ 2)) :
    frenetCurvature (curveProjOrth γ u) t =
      (1 + a₀ ^ 2) * |Real.sin θ| / (a₀ ^ 2 + Real.sin θ ^ 2) ^ ((3 : ℝ) / 2) *
        frenetCurvature γ t := by
  have hκ_pos : 0 < frenetCurvature γ t := frenetCurvature_pos_iff.mpr ⟨hreg, hacc⟩
  rw [frenetCurvature_eq_norm_crossProduct_div, ← cross3_def,
    cross3_deriv_curveProjOrth hu hγ hreg hacc hB, norm_smul, hu, mul_one, Real.norm_eq_abs,
    abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg _) 3), abs_of_pos hκ_pos, abs_div,
    abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
    norm_deriv_curveProjOrth hu (hγ.differentiableAt (by norm_num)) hT]
  exact projOrth_curv_ratio (norm_ne_zero_iff.mpr hreg) hden

/-- Square-root denominator form of `InnerProductGeometry.frenetCurvature_curveProjOrth`. -/
theorem frenetCurvature_curveProjOrth_eq_div_sqrt {γ : ℝ → ℝ³} {u : ℝ³} {t a₀ θ : ℝ}
    (hu : ‖u‖ = 1) (hden : a₀ ^ 2 + Real.sin θ ^ 2 ≠ 0) (hγ : ContDiffAt ℝ 2 γ t)
    (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0)
    (hT : ⟪curveTangent γ t, u⟫ = -Real.cos θ / √(1 + a₀ ^ 2))
    (hB : ⟪curveBinormal γ t, u⟫ = Real.sin θ / √(1 + a₀ ^ 2)) :
    frenetCurvature (curveProjOrth γ u) t = (1 + a₀ ^ 2) * |Real.sin θ| /
          ((a₀ ^ 2 + Real.sin θ ^ 2) * √(a₀ ^ 2 + Real.sin θ ^ 2)) * frenetCurvature γ t := by
  rw [frenetCurvature_curveProjOrth hu hden hγ hreg hacc hT hB,
    rpow_three_halves_eq_mul_sqrt_proj (by positivity)]

/-- The orthogonal projection $\pi_u(\gamma)$ onto $u^\perp$ ($\|u\| = 1$) has vanishing Frenet
torsion at every $C^3$ point. -/
theorem frenetTorsion_curveProjOrth {γ : ℝ → ℝ³} {u : ℝ³} {t : ℝ}
    (hu : ‖u‖ = 1) (hγ : ContDiffAt ℝ 3 γ t) : frenetTorsion (curveProjOrth γ u) t = 0 := by
  by_cases hreg : deriv (curveProjOrth γ u) t = 0
  · simp [frenetTorsion_def, hreg]
  · by_cases hacc : curveNormalAccel (curveProjOrth γ u) t = 0
    · simp [frenetTorsion_def, principalNormal_def, hacc]
    · have huxz : cross3 u
          (cross3 (deriv (curveProjOrth γ u) t) (deriv (deriv (curveProjOrth γ u)) t)) = 0 := by
        rw [cross3_cross3_right, deriv_curveProjOrth (hγ.differentiableAt (by norm_num)),
          deriv_deriv_curveProjOrth (hγ.of_le (by norm_num)), inner_u_sub_proj hu,
          inner_u_sub_proj hu, zero_smul, zero_smul, sub_zero]
      have hz := cross3_eq_inner_smul_of_cross3_eq_zero hu huxz
      have hd3 : ⟪u, deriv (deriv (deriv (curveProjOrth γ u))) t⟫ = 0 := by
        rw [deriv3_curveProjOrth hγ]; exact inner_u_sub_proj hu
      rw [frenetTorsion_eq_inner_crossProduct_div (contDiffAt_curveProjOrth hγ) hreg hacc,
        ← cross3_def, hz, real_inner_smul_left, hd3, mul_zero, zero_div]

end SlantHelixProjection

end InnerProductGeometry
