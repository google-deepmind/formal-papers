/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.HopfLemma

/-!
# Boundary Hessian Rank-One Structure and Monotonicity on Euclidean Balls

For a function `u : E → ℝ` on a closed ball `Metric.closedBall c R` (`R > 0`) in a real inner
product space that is strictly positive in `Metric.ball c R` and vanishes on `Metric.sphere c R`,
this module establishes:

1. Boundary first-derivative sign, tangential vanishing, and full-gradient vanishing criteria
   (`PaperLib.MovingPlanes.fderivWithin_closedBall_nonpos_of_inner_pos`,
   `PaperLib.MovingPlanes.fderivWithin_closedBall_apply_orthog_eq_zero`,
   `PaperLib.MovingPlanes.fderivWithin_closedBall_eq_zero_of_apply_eq_zero`).
2. The rank-one structure of the boundary Hessian at a critical boundary point
   (`PaperLib.MovingPlanes.fderivWithin_fderivWithin_closedBall_eq_traceL_mul_inner`): whenever the
   boundary first derivative vanishes at `x₀ ∈ Metric.sphere c R`, the second Fréchet derivative
   within `Metric.closedBall c R` equals `TauCeti.traceL H` times the tensor square of `⟪·, ν⟫_ℝ`
   along the unit outward normal `ν = R⁻¹ • (x₀ - c)`.
3. Strict outward boundary monotonicity for semilinear elliptic equations with locally Lipschitz
   plus monotone nonlinearity
   (`PaperLib.MovingPlanes.exists_ball_fderiv_neg_of_mem_sphere_inner_pos`, Gidas–Ni–Nirenberg
   1979): if `-Δ u = f₁(u) + f₂(u)` on `Metric.ball c R` with `f₁` locally Lipschitz and `f₂`
   monotone, then for every `x₀ ∈ Metric.sphere c R` and every outward-pointing direction `e`
   (`0 < ⟪x₀ - c, e⟫_ℝ`), `fderiv ℝ u z e < 0` throughout the intersection of a ball around `x₀`
   with `Metric.ball c R`.

## Main declarations

* `PaperLib.MovingPlanes.fderivWithin_closedBall_nonpos_of_inner_pos`: outward directional
  derivatives on the boundary sphere are nonpositive.
* `PaperLib.MovingPlanes.fderivWithin_closedBall_apply_orthog_eq_zero`: tangential directional
  derivatives on the boundary sphere vanish.
* `PaperLib.MovingPlanes.fderivWithin_closedBall_eq_zero_of_apply_eq_zero`: if a single outward
  directional derivative vanishes at a boundary point, the entire first derivative vanishes there.
* `PaperLib.MovingPlanes.fderivWithin_fderivWithin_closedBall_eq_traceL_mul_inner`: rank-one normal
  formula `H v w = TauCeti.traceL H * ⟪v, ν⟫_ℝ * ⟪w, ν⟫_ℝ` at a boundary critical point.
* `PaperLib.MovingPlanes.exists_ball_fderiv_neg_of_mem_sphere_inner_pos`: local strict negativity
  of outward directional derivatives near the boundary sphere for `-Δ u = f₁(u) + f₂(u)`.

## References

* B. Gidas, W.-M. Ni, and L. Nirenberg, *Symmetry and related properties via the maximum
  principle*, Comm. Math. Phys. **68** (1979), no. 3, 209–243 (`doi:10.1007/bf01221125`).
* H. Berestycki and L. Nirenberg, *On the method of moving planes and the sliding method*, Bol.
  Soc. Brasil. Mat. (N.S.) **22** (1991), no. 1, 1–37 (`doi:10.1007/bf01244896`).
* L. E. Fraenkel, *An Introduction to Maximum Principles and Symmetry in Elliptic Problems*,
  Cambridge University Press, 2000 (`doi:10.1017/cbo9780511569203`).
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001 (`doi:10.1007/978-3-642-61798-0`).
* Antonio Celentano, Alba Lia Masiello, Gloria Paoli, *A remark on solutions to semilinear
  equations with Robin boundary conditions*, arXiv:2304.00806 (2023) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.MovingPlanes

open Filter InnerProductSpace Laplacian Metric Set TauCeti Topology
open scoped ContDiff InnerProductSpace NNReal

/-! ### Geometric ray and sphere-curve helpers -/

section GeomHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma exists_sub_smul_mem_ball_of_mem_sphere_of_inner_pos {c : E} {R : ℝ} (hR : 0 < R)
    {x₀ v : E} (hx₀ : x₀ ∈ Metric.sphere c R) (hinner : 0 < ⟪x₀ - c, v⟫_ℝ) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ, x₀ - t • v ∈ Metric.ball c R := by
  have hnorm : ‖x₀ - c‖ = R := mem_sphere_iff_norm.mp hx₀
  let δ : ℝ := 2 * ⟪x₀ - c, v⟫_ℝ / (‖v‖ ^ 2 + 1)
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  rw [mem_ball, dist_eq_norm]
  have ht_pos : 0 < t := ht.1
  have ht_lt : t * (‖v‖ ^ 2 + 1) < 2 * ⟪x₀ - c, v⟫_ℝ := (lt_div_iff₀ (by positivity)).mp ht.2
  have ht_v : t * ‖v‖ ^ 2 < 2 * ⟪x₀ - c, v⟫_ℝ := by nlinarith [sq_nonneg ‖v‖]
  have hsq : ‖x₀ - t • v - c‖ ^ 2 < R ^ 2 := by
    have hrew : x₀ - t • v - c = (x₀ - c) - t • v := by abel
    rw [hrew, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht_pos, hnorm]
    nlinarith [ht_v]
  nlinarith [norm_nonneg (x₀ - t • v - c)]

private def sphereCurve (c x₀ τ : E) (R : ℝ) (t : ℝ) : E :=
  c + (R * (Real.sqrt (R ^ 2 + t ^ 2 * ‖τ‖ ^ 2))⁻¹) • ((x₀ - c) + t • τ)

private lemma sphereCurve_zero {c x₀ τ : E} {R : ℝ} (hR : 0 < R) :
    sphereCurve c x₀ τ R 0 = x₀ := by
  simp [sphereCurve, Real.sqrt_sq hR.le, mul_inv_cancel₀ hR.ne']

private lemma sphereCurve_mem_sphere {c x₀ τ : E} {R : ℝ} (hR : 0 < R)
    (hx₀ : x₀ ∈ Metric.sphere c R) (horth : ⟪x₀ - c, τ⟫_ℝ = 0) (t : ℝ) :
    sphereCurve c x₀ τ R t ∈ Metric.sphere c R := by
  have hnorm : ‖x₀ - c‖ = R := mem_sphere_iff_norm.mp hx₀
  have hq_sq : ‖(x₀ - c) + t • τ‖ ^ 2 = R ^ 2 + t ^ 2 * ‖τ‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, horth, mul_zero, mul_zero, add_zero,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnorm]
  have hpos : 0 < R ^ 2 + t ^ 2 * ‖τ‖ ^ 2 := by positivity
  have hq_norm : ‖(x₀ - c) + t • τ‖ = Real.sqrt (R ^ 2 + t ^ 2 * ‖τ‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hq_sq]
  rw [mem_sphere_iff_norm]
  simp only [sphereCurve, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hq_norm]
  have hsqrt_pos : 0 < Real.sqrt (R ^ 2 + t ^ 2 * ‖τ‖ ^ 2) := Real.sqrt_pos.mpr hpos
  rw [abs_of_pos (mul_pos hR (inv_pos.mpr hsqrt_pos)), mul_assoc,
    inv_mul_cancel₀ hsqrt_pos.ne', mul_one]

private lemma hasDerivAt_sphereCurve_zero {c x₀ τ : E} {R : ℝ} (hR : 0 < R) :
    HasDerivAt (sphereCurve c x₀ τ R) τ 0 := by
  have hpoly : HasDerivAt (fun t : ℝ ↦ R ^ 2 + t ^ 2 * ‖τ‖ ^ 2) 0 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) 0 :=
      hasDerivAt_pow 2 (0 : ℝ)
    simpa using (h1.mul_const (‖τ‖ ^ 2)).const_add (R ^ 2)
  have hR2_ne : R ^ 2 + (0 : ℝ) ^ 2 * ‖τ‖ ^ 2 ≠ 0 := by positivity
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (R ^ 2 + t ^ 2 * ‖τ‖ ^ 2)) 0 0 := by
    simpa using hpoly.sqrt hR2_ne
  have hsqrt0 : Real.sqrt (R ^ 2 + (0 : ℝ) ^ 2 * ‖τ‖ ^ 2) ≠ 0 := by
    simp [Real.sqrt_sq hR.le, hR.ne']
  have hs : HasDerivAt (fun t : ℝ ↦ R * (Real.sqrt (R ^ 2 + t ^ 2 * ‖τ‖ ^ 2))⁻¹) 0 0 := by
    simpa using (hsqrt.inv hsqrt0).const_mul R
  have hq : HasDerivAt (fun t : ℝ ↦ (x₀ - c) + t • τ) τ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const τ).const_add (x₀ - c)
  have hsmul := hs.smul hq
  have hd_eq :
      (R * (Real.sqrt (R ^ 2 + (0 : ℝ) ^ 2 * ‖τ‖ ^ 2))⁻¹) • τ +
        (0 : ℝ) • ((x₀ - c) + (0 : ℝ) • τ) = τ := by
    simp [Real.sqrt_sq hR.le, mul_inv_cancel₀ hR.ne']
  rw [hd_eq] at hsmul
  exact hsmul.const_add c

private def rayExitTime (c e : E) (R : ℝ) (z : E) : ℝ :=
  (-⟪z - c, e⟫_ℝ + Real.sqrt (⟪z - c, e⟫_ℝ ^ 2 + ‖e‖ ^ 2 * (R ^ 2 - ‖z - c‖ ^ 2))) / ‖e‖ ^ 2

private lemma continuous_rayExitTime (c e : E) (R : ℝ) : Continuous (rayExitTime c e R) := by
  unfold rayExitTime
  fun_prop

private lemma rayExitTime_eq_zero_of_mem_sphere {c e x₀ : E} {R : ℝ}
    (hx₀ : x₀ ∈ Metric.sphere c R) (hinner : 0 < ⟪x₀ - c, e⟫_ℝ) :
    rayExitTime c e R x₀ = 0 := by
  simp [rayExitTime, mem_sphere_iff_norm.mp hx₀, Real.sqrt_sq hinner.le]

private lemma rayExitTime_pos_and_mem {c e z : E} {R : ℝ} (hR : 0 < R) (he : e ≠ 0)
    (hz : z ∈ Metric.ball c R) :
    0 < rayExitTime c e R z ∧
      z + rayExitTime c e R z • e ∈ Metric.sphere c R ∧
      ∀ t ∈ Set.Ico 0 (rayExitTime c e R z), z + t • e ∈ Metric.ball c R := by
  let a : ℝ := ‖e‖ ^ 2
  let b : ℝ := ⟪z - c, e⟫_ℝ
  let q : ℝ := R ^ 2 - ‖z - c‖ ^ 2
  have ha : 0 < a := pow_pos (norm_pos_iff.mpr he) 2
  have hz_norm : ‖z - c‖ < R := mem_ball_iff_norm.mp hz
  have hq : 0 < q := by nlinarith [norm_nonneg (z - c)]
  have hdisc_gt : b ^ 2 < b ^ 2 + a * q := lt_add_of_pos_right (b ^ 2) (mul_pos ha hq)
  have hdisc_nonneg : 0 ≤ b ^ 2 + a * q := (sq_nonneg b).trans hdisc_gt.le
  have hsqrt_gt : |b| < Real.sqrt (b ^ 2 + a * q) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg b) hdisc_gt
  have hnum_pos : 0 < -b + Real.sqrt (b ^ 2 + a * q) := by linarith [le_abs_self b]
  let tz : ℝ := rayExitTime c e R z
  have htz_pos : 0 < tz := div_pos hnum_pos ha
  have htz_quad : a * tz ^ 2 + 2 * b * tz - q = 0 := by
    have hatz : a * tz + b = Real.sqrt (b ^ 2 + a * q) := by
      simp only [tz, rayExitTime, a, b, q]
      field_simp [ha.ne']
      ring
    have hsq : (a * tz + b) ^ 2 = b ^ 2 + a * q := by
      rw [hatz, Real.sq_sqrt hdisc_nonneg]
    have hlin : a * (a * tz ^ 2 + 2 * b * tz - q) = 0 := by linarith
    exact (mul_eq_zero.mp hlin).resolve_left ha.ne'
  have hnorm_formula :
      ∀ t : ℝ, 0 ≤ t → ‖z + t • e - c‖ ^ 2 - R ^ 2 = a * t ^ 2 + 2 * b * t - q := by
    intro t ht
    have hrew : z + t • e - c = (z - c) + t • e := by abel
    rw [hrew, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    simp only [a, b, q]
    ring
  have hsph : z + tz • e ∈ Metric.sphere c R := by
    rw [mem_sphere_iff_norm]
    have hsq : ‖z + tz • e - c‖ ^ 2 = R ^ 2 := by
      have h1 := hnorm_formula tz htz_pos.le
      linarith
    nlinarith [norm_nonneg (z + tz • e - c)]
  refine ⟨htz_pos, hsph, fun t ht ↦ ?_⟩
  rw [mem_ball_iff_norm]
  let θ : ℝ := t / tz
  have hθ0 : 0 ≤ θ := div_nonneg ht.1 htz_pos.le
  have hθ1 : θ < 1 := (div_lt_one htz_pos).mpr ht.2
  have ht_eq : t = θ * tz := (div_mul_cancel₀ t htz_pos.ne').symm
  have hquad_lt : a * t ^ 2 + 2 * b * t - q < 0 := by
    rw [ht_eq]
    have hθsq : θ ^ 2 ≤ θ := by nlinarith
    have hatz2 : 0 ≤ a * tz ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hθsq hatz2]
  have hsq : ‖z + t • e - c‖ ^ 2 < R ^ 2 := by
    have h1 := hnorm_formula t ht.1
    linarith
  nlinarith [norm_nonneg (z + t • e - c)]

end GeomHelpers

/-! ### Unique differentiability and boundary first derivatives -/

section FirstDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]

/-- At a boundary point `x₀ ∈ Metric.sphere c R` of a `C¹` function `u` that is positive on
`Metric.ball c R` and vanishes on `Metric.sphere c R`, every outward directional derivative
(`0 < ⟪x₀ - c, v⟫_ℝ`) is nonpositive. -/
theorem fderivWithin_closedBall_nonpos_of_inner_pos {c : E} {R : ℝ} (hR : 0 < R) {u : E → ℝ}
    (hu_c1 : ContDiffOn ℝ 1 u (Metric.closedBall c R))
    (hu_pos : ∀ x ∈ Metric.ball c R, 0 < u x)
    (hu_bdry : ∀ x ∈ Metric.sphere c R, u x = 0)
    {x₀ v : E} (hx₀ : x₀ ∈ Metric.sphere c R) (hinner : 0 < ⟪x₀ - c, v⟫_ℝ) :
    fderivWithin ℝ u (Metric.closedBall c R) x₀ v ≤ 0 := by
  have hx₀_cb : x₀ ∈ Metric.closedBall c R := sphere_subset_closedBall hx₀
  have hfd : HasFDerivWithinAt u (fderivWithin ℝ u (Metric.closedBall c R) x₀)
      (Metric.closedBall c R) x₀ :=
    (hu_c1 x₀ hx₀_cb).differentiableWithinAt one_ne_zero |>.hasFDerivWithinAt
  obtain ⟨δ, hδ, hmem⟩ := exists_sub_smul_mem_ball_of_mem_sphere_of_inner_pos hR hx₀ hinner
  have hray_deriv : HasDerivWithinAt (fun t : ℝ ↦ x₀ - t • v) (-v) (Set.Ico 0 δ) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ x₀ - t • v) (-v) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_sub x₀
    exact h1.hasDerivWithinAt
  have hmaps : MapsTo (fun t : ℝ ↦ x₀ - t • v) (Set.Ico 0 δ) (Metric.closedBall c R) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa using hx₀_cb
    · exact interior_subset ((interior_closedBall' c R).symm ▸ hmem t ⟨ht_pos, ht.2⟩)
  have hcomp : HasDerivWithinAt (fun t : ℝ ↦ u (x₀ - t • v))
      (fderivWithin ℝ u (Metric.closedBall c R) x₀ (-v)) (Set.Ico 0 δ) 0 :=
    hfd.comp_hasDerivWithinAt_of_eq 0 hray_deriv hmaps (by simp)
  have hcomp' : HasDerivWithinAt (fun t : ℝ ↦ u (x₀ - t • v))
      (fderivWithin ℝ u (Metric.closedBall c R) x₀ (-v)) (Set.Ioi 0) 0 :=
    hcomp.mono_of_mem_nhdsWithin (Ico_mem_nhdsGT hδ)
  rw [hasDerivWithinAt_iff_tendsto_slope] at hcomp'
  have h0 : (Set.Ioi (0 : ℝ) \ {(0 : ℝ)}) = Set.Ioi (0 : ℝ) := by
    ext t
    simp only [Set.mem_sdiff, mem_Ioi, mem_singleton_iff, and_iff_left_iff_imp]
    exact ne_of_gt
  rw [h0] at hcomp'
  have hnonneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ slope (fun s : ℝ ↦ u (x₀ - s • v)) 0 t := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    rw [slope_def_field, zero_smul, sub_zero, hu_bdry x₀ hx₀, sub_zero, sub_zero]
    exact div_nonneg (hu_pos _ (hmem t ht)).le ht.1.le
  have hlim : 0 ≤ fderivWithin ℝ u (Metric.closedBall c R) x₀ (-v) :=
    ge_of_tendsto hcomp' hnonneg
  rw [map_neg] at hlim
  linarith

/-- At a boundary point `x₀ ∈ Metric.sphere c R` of a `C¹` function `u` that is positive on
`Metric.ball c R` and vanishes on `Metric.sphere c R`, every tangential directional derivative
(`⟪x₀ - c, τ⟫_ℝ = 0`) vanishes. -/
theorem fderivWithin_closedBall_apply_orthog_eq_zero {c : E} {R : ℝ} (hR : 0 < R) {u : E → ℝ}
    (hu_c1 : ContDiffOn ℝ 1 u (Metric.closedBall c R))
    (hu_pos : ∀ x ∈ Metric.ball c R, 0 < u x)
    (hu_bdry : ∀ x ∈ Metric.sphere c R, u x = 0)
    {x₀ τ : E} (hx₀ : x₀ ∈ Metric.sphere c R) (horth : ⟪x₀ - c, τ⟫_ℝ = 0) :
    fderivWithin ℝ u (Metric.closedBall c R) x₀ τ = 0 := by
  have hnorm_sq : 0 < ⟪x₀ - c, x₀ - c⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_iff_norm.mp hx₀]
    positivity
  let D₁ := fderivWithin ℝ u (Metric.closedBall c R) x₀
  have hle : ∀ {w : E}, ⟪x₀ - c, w⟫_ℝ = 0 → D₁ w ≤ 0 := by
    intro w hw
    have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0, D₁ w + ε * D₁ (x₀ - c) ≤ 0 := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hpos : 0 < ⟪x₀ - c, w + ε • (x₀ - c)⟫_ℝ := by
        rw [inner_add_right, inner_smul_right, hw, zero_add]
        exact mul_pos hε hnorm_sq
      have h1 := fderivWithin_closedBall_nonpos_of_inner_pos hR hu_c1 hu_pos hu_bdry hx₀ hpos
      simpa [D₁, map_add, map_smul, smul_eq_mul] using h1
    have htend : Tendsto (fun ε : ℝ ↦ D₁ w + ε * D₁ (x₀ - c)) (𝓝[>] 0) (𝓝 (D₁ w)) := by
      have hc : Continuous (fun ε : ℝ ↦ D₁ w + ε * D₁ (x₀ - c)) := by fun_prop
      have hcw : ContinuousWithinAt (fun ε : ℝ ↦ D₁ w + ε * D₁ (x₀ - c)) (Set.Ioi 0) 0 :=
        hc.continuousWithinAt
      simpa using hcw.tendsto
    exact le_of_tendsto htend hbound
  have h1 : D₁ τ ≤ 0 := hle horth
  have h2 : D₁ (-τ) ≤ 0 := hle (by rw [inner_neg_right, horth, neg_zero])
  rw [map_neg] at h2
  linarith

/-- If a `C¹` function `u` on `Metric.closedBall c R` is positive on `Metric.ball c R`, vanishes on
`Metric.sphere c R`, and has zero directional derivative along one outward-pointing vector `e`
(`0 < ⟪x₀ - c, e⟫_ℝ`) at `x₀ ∈ Metric.sphere c R`, then its full Fréchet derivative within
`Metric.closedBall c R` vanishes at `x₀`. -/
theorem fderivWithin_closedBall_eq_zero_of_apply_eq_zero {c : E} {R : ℝ} (hR : 0 < R) {u : E → ℝ}
    (hu_c1 : ContDiffOn ℝ 1 u (Metric.closedBall c R))
    (hu_pos : ∀ x ∈ Metric.ball c R, 0 < u x)
    (hu_bdry : ∀ x ∈ Metric.sphere c R, u x = 0)
    {x₀ e : E} (hx₀ : x₀ ∈ Metric.sphere c R) (hinner : 0 < ⟪x₀ - c, e⟫_ℝ)
    (hfe : fderivWithin ℝ u (Metric.closedBall c R) x₀ e = 0) :
    fderivWithin ℝ u (Metric.closedBall c R) x₀ = 0 := by
  ext v
  let α : ℝ := ⟪x₀ - c, v⟫_ℝ / ⟪x₀ - c, e⟫_ℝ
  let τ : E := v - α • e
  have hτ : ⟪x₀ - c, τ⟫_ℝ = 0 := by
    simp only [τ, α, inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hinner.ne', sub_self]
  have hDτ : fderivWithin ℝ u (Metric.closedBall c R) x₀ τ = 0 :=
    fderivWithin_closedBall_apply_orthog_eq_zero hR hu_c1 hu_pos hu_bdry hx₀ hτ
  have hv : v = τ + α • e := (sub_add_cancel v (α • e)).symm
  rw [hv, map_add, map_smul, hDτ, hfe, smul_zero, add_zero, zero_apply]

end FirstDeriv

/-! ### Boundary Hessian rank-one identity and Gidas–Ni–Nirenberg monotonicity -/

section BoundaryMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

/-- **Boundary Hessian rank-one identity.** Let `u` be `C²` on `Metric.closedBall c R` (`0 < R`),
positive on `Metric.ball c R`, and zero on `Metric.sphere c R`. If `x₀ ∈ Metric.sphere c R` is a
critical point of `u` (`fderivWithin ℝ u (Metric.closedBall c R) x₀ = 0`), then the second Fréchet
derivative `H` of `u` within `Metric.closedBall c R` at `x₀` satisfies
`H v w = TauCeti.traceL H * ⟪v, ν⟫_ℝ * ⟪w, ν⟫_ℝ` for all `v, w : E`, where `ν = R⁻¹ • (x₀ - c)` is
the outward unit normal. -/
theorem fderivWithin_fderivWithin_closedBall_eq_traceL_mul_inner
    {c : E} {R : ℝ} (hR : 0 < R) {u : E → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u (Metric.closedBall c R))
    (hu_pos : ∀ x ∈ Metric.ball c R, 0 < u x)
    (hu_bdry : ∀ x ∈ Metric.sphere c R, u x = 0)
    {x₀ : E} (hx₀ : x₀ ∈ Metric.sphere c R)
    (hgrad0 : fderivWithin ℝ u (Metric.closedBall c R) x₀ = 0) (v w : E) :
    fderivWithin ℝ (fderivWithin ℝ u (Metric.closedBall c R)) (Metric.closedBall c R) x₀ v w =
      TauCeti.traceL
        (fderivWithin ℝ (fderivWithin ℝ u (Metric.closedBall c R)) (Metric.closedBall c R) x₀) *
      ⟪v, R⁻¹ • (x₀ - c)⟫_ℝ * ⟪w, R⁻¹ • (x₀ - c)⟫_ℝ := by
  let cball := Metric.closedBall c R
  let D₁ := fderivWithin ℝ u cball
  let H := fderivWithin ℝ D₁ cball x₀
  let ν : E := R⁻¹ • (x₀ - c)
  have hD₁0 : D₁ x₀ = 0 := hgrad0
  have hU : UniqueDiffOn ℝ cball := TauCeti.uniqueDiffOn_closedBall c hR
  have hx₀_cb : x₀ ∈ cball := sphere_subset_closedBall hx₀
  have hu_c1 : ContDiffOn ℝ 1 u cball := hu_c2.of_le one_le_two
  have hD₁_c1 : ContDiffOn ℝ 1 D₁ cball := hu_c2.fderivWithin hU (m := 1) le_rfl
  have hH_fd : HasFDerivWithinAt D₁ H cball x₀ :=
    (hD₁_c1 x₀ hx₀_cb).differentiableWithinAt one_ne_zero |>.hasFDerivWithinAt
  have hsymm : IsSymmSndFDerivWithinAt ℝ u cball x₀ := by
    refine (hu_c2 x₀ hx₀_cb).isSymmSndFDerivWithinAt (by simp) hU ?_ hx₀_cb
    rw [interior_closedBall c hR.ne', closure_ball c hR.ne']
    exact hx₀_cb
  have hν_norm : ‖ν‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR,
      mem_sphere_iff_norm.mp hx₀, inv_mul_cancel₀ hR.ne']
  have hν_self : ⟪ν, ν⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hν_norm, one_pow]
  have hx₀_eq : x₀ - c = R • ν := by
    simp [ν, smul_smul, mul_inv_cancel₀ hR.ne']
  have hD₁_curve : ∀ {τ : E}, ⟪x₀ - c, τ⟫_ℝ = 0 →
      HasDerivAt (fun t ↦ D₁ (sphereCurve c x₀ τ R t)) (H τ) 0 := by
    intro τ hτ
    have hmaps : MapsTo (sphereCurve c x₀ τ R) Set.univ cball := fun t _ ↦
      sphere_subset_closedBall (sphereCurve_mem_sphere hR hx₀ hτ t)
    have h1 := hH_fd.comp_hasDerivWithinAt_of_eq 0
      (hasDerivAt_sphereCurve_zero hR).hasDerivWithinAt hmaps (sphereCurve_zero hR).symm
    exact hasDerivWithinAt_univ.mp h1
  have hH_orth_ν : ∀ {τ : E}, ⟪x₀ - c, τ⟫_ℝ = 0 → H τ ν = 0 := by
    intro τ hτ
    let γ := sphereCurve c x₀ τ R
    have hγ0 : γ 0 = x₀ := sphereCurve_zero hR
    have hγ_der : HasDerivAt (fun t ↦ γ t - c) τ 0 := (hasDerivAt_sphereCurve_zero hR).sub_const c
    have hψ_der : HasDerivAt (fun t ↦ D₁ (γ t) (γ t - c))
        (H τ (γ 0 - c) + D₁ (γ 0) τ) 0 := (hD₁_curve hτ).clm_apply hγ_der
    rw [hγ0, hD₁0, zero_apply, add_zero] at hψ_der
    have hψ_nonpos : ∀ t : ℝ, D₁ (γ t) (γ t - c) ≤ 0 := by
      intro t
      have hsph := sphereCurve_mem_sphere hR hx₀ hτ t
      have hpos : 0 < ⟪γ t - c, γ t - c⟫_ℝ := by
        rw [real_inner_self_eq_norm_sq, mem_sphere_iff_norm.mp hsph]
        positivity
      exact fderivWithin_closedBall_nonpos_of_inner_pos hR hu_c1 hu_pos hu_bdry hsph hpos
    have hψ0 : D₁ (γ 0) (γ 0 - c) = 0 := by
      rw [hγ0, hD₁0, zero_apply]
    have hmax : IsLocalMax (fun t ↦ D₁ (γ t) (γ t - c)) 0 :=
      Filter.Eventually.of_forall fun t ↦ (hψ_nonpos t).trans_eq hψ0.symm
    have hzero : H τ (x₀ - c) = 0 := hmax.hasDerivAt_eq_zero hψ_der
    rw [hx₀_eq, map_smul, smul_eq_mul, mul_eq_zero] at hzero
    exact hzero.resolve_left hR.ne'
  have hH_orth_orth : ∀ {τ₁ τ₂ : E}, ⟪x₀ - c, τ₁⟫_ℝ = 0 → ⟪x₀ - c, τ₂⟫_ℝ = 0 → H τ₁ τ₂ = 0 := by
    intro τ₁ τ₂ hτ₁ hτ₂
    let γ := sphereCurve c x₀ τ₁ R
    have hγ0 : γ 0 = x₀ := sphereCurve_zero hR
    let P : ℝ → E := fun t ↦ τ₂ - ((R ^ 2)⁻¹ * ⟪γ t - c, τ₂⟫_ℝ) • (γ t - c)
    have hγ_diff : DifferentiableAt ℝ (fun t ↦ γ t - c) 0 :=
      ((hasDerivAt_sphereCurve_zero hR).sub_const c).differentiableAt
    have hP_diff : DifferentiableAt ℝ P 0 := by
      refine DifferentiableAt.sub (differentiableAt_const τ₂) ?_
      exact ((differentiableAt_const _).mul (hγ_diff.inner ℝ (differentiableAt_const τ₂))).smul
        hγ_diff
    have hP0 : P 0 = τ₂ := by
      simp [P, hγ0, hτ₂]
    have hφ_der : HasDerivAt (fun t ↦ D₁ (γ t) (P t))
        (H τ₁ (P 0) + D₁ (γ 0) (deriv P 0)) 0 :=
      (hD₁_curve hτ₁).clm_apply hP_diff.hasDerivAt
    rw [hP0, hγ0, hD₁0, zero_apply, add_zero] at hφ_der
    have hφ_eq : ∀ t : ℝ, D₁ (γ t) (P t) = 0 := by
      intro t
      have hsph := sphereCurve_mem_sphere hR hx₀ hτ₁ t
      have horth_t : ⟪γ t - c, P t⟫_ℝ = 0 := by
        have hnorm_t : ‖γ t - c‖ = R := mem_sphere_iff_norm.mp hsph
        dsimp only [P]
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hnorm_t]
        have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
        field_simp [hR2]
        ring
      exact fderivWithin_closedBall_apply_orthog_eq_zero hR hu_c1 hu_pos hu_bdry hsph horth_t
    have hφ_const : HasDerivAt (fun t ↦ D₁ (γ t) (P t)) 0 0 := by
      simpa [funext hφ_eq] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    exact hφ_der.unique hφ_const
  have hH_rank1 : ∀ a b : E, H a b = H ν ν * ⟪a, ν⟫_ℝ * ⟪b, ν⟫_ℝ := by
    intro a b
    let τa : E := a - ⟪a, ν⟫_ℝ • ν
    let τb : E := b - ⟪b, ν⟫_ℝ • ν
    have hτa : ⟪x₀ - c, τa⟫_ℝ = 0 := by
      rw [hx₀_eq, inner_smul_left, RCLike.conj_to_real, inner_sub_right, inner_smul_right,
        hν_self, mul_one, real_inner_comm ν a, sub_self, mul_zero]
    have hτb : ⟪x₀ - c, τb⟫_ℝ = 0 := by
      rw [hx₀_eq, inner_smul_left, RCLike.conj_to_real, inner_sub_right, inner_smul_right,
        hν_self, mul_one, real_inner_comm ν b, sub_self, mul_zero]
    have ha : a = ⟪a, ν⟫_ℝ • ν + τa := (add_sub_cancel _ _).symm
    have hb : b = ⟪b, ν⟫_ℝ • ν + τb := (add_sub_cancel _ _).symm
    have hν_τb : H ν τb = 0 := (hsymm ν τb).trans (hH_orth_ν hτb)
    calc H a b = H (⟪a, ν⟫_ℝ • ν + τa) (⟪b, ν⟫_ℝ • ν + τb) := by rw [← ha, ← hb]
      _ = H ν ν * ⟪a, ν⟫_ℝ * ⟪b, ν⟫_ℝ := by
          simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
            hν_τb, hH_orth_ν hτa, hH_orth_orth hτa hτb]
          ring
  have htrace : TauCeti.traceL H = H ν ν := by
    let b := stdOrthonormalBasis ℝ E
    have hterm : ∀ i, H (b i) (b i) = H ν ν * ⟪ν, b i⟫_ℝ ^ 2 := by
      intro i
      rw [hH_rank1 (b i) (b i), real_inner_comm (b i) ν]
      ring
    rw [ContinuousLinearMap.traceL_apply, Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum,
      b.sum_sq_inner_left ν, hν_norm, one_pow, mul_one]
  rw [htrace]
  exact hH_rank1 v w

omit [Nontrivial E] in
private lemma hopf_contradiction_of_super_zero_ext
    {c : E} {R : ℝ} (hR : 0 < R) (K : ℝ) (hK : 0 ≤ K) {u : E → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u (Metric.closedBall c R))
    (hu_pos : ∀ x ∈ Metric.ball c R, 0 < u x)
    (hu_bdry : ∀ x ∈ Metric.sphere c R, u x = 0)
    (hsuper_u : ∀ x ∈ Metric.ball c R, Δ u x ≤ K * u x)
    {x₀ : E} (hx₀ : x₀ ∈ Metric.sphere c R)
    (hgrad0 : fderivWithin ℝ u (Metric.closedBall c R) x₀ = 0) : False := by
  classical
  let oball := Metric.ball c R
  let cball := Metric.closedBall c R
  have hx₀_cb : x₀ ∈ cball := sphere_subset_closedBall hx₀
  let u₀ : E → ℝ := fun x ↦ if x ∈ cball then u x else 0
  have hu₀_eq : EqOn u₀ u cball := fun x hx ↦ by simp [u₀, hx]
  have hu₀_x₀ : u₀ x₀ = 0 := by rw [hu₀_eq hx₀_cb, hu_bdry x₀ hx₀]
  have hu_fd : HasFDerivWithinAt u (0 : E →L[ℝ] ℝ) cball x₀ := by
    have h1 := ((hu_c2.of_le one_le_two) x₀ hx₀_cb).differentiableWithinAt one_ne_zero
      |>.hasFDerivWithinAt
    rwa [hgrad0] at h1
  have hfd_in : HasFDerivWithinAt u₀ (0 : E →L[ℝ] ℝ) cball x₀ :=
    hu_fd.congr hu₀_eq (hu₀_eq hx₀_cb)
  have hfd_out : HasFDerivWithinAt u₀ (0 : E →L[ℝ] ℝ) cballᶜ x₀ :=
    (hasFDerivWithinAt_const (0 : ℝ) x₀ cballᶜ).congr
      (fun x (hx : x ∉ cball) ↦ by simp [u₀, hx]) hu₀_x₀
  have hfd_all : HasFDerivAt u₀ (0 : E →L[ℝ] ℝ) x₀ := by
    have hu_union := hfd_in.union hfd_out
    rw [Set.union_compl_self] at hu_union
    exact hasFDerivWithinAt_univ.mp hu_union
  let ν : E := R⁻¹ • (x₀ - c)
  have hν_norm : ‖ν‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR,
      mem_sphere_iff_norm.mp hx₀, inv_mul_cancel₀ hR.ne']
  have hcRν : c + R • ν = x₀ := by simp [ν, smul_smul, mul_inv_cancel₀ hR.ne']
  have hu₀_cont : ContinuousOn u₀ cball := hu_c2.continuousOn.congr hu₀_eq
  have hu₀_ev : ∀ x ∈ oball, u₀ =ᶠ[𝓝 x] u := fun x hx ↦
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun z hz ↦ hu₀_eq (ball_subset_closedBall hz)
  have hu₀_int : ∀ x ∈ oball, ContDiffAt ℝ 2 u₀ x := fun x hx ↦
    (hu_c2.contDiffAt (Filter.mem_of_superset (isOpen_ball.mem_nhds hx)
      ball_subset_closedBall)).congr_of_eventuallyEq (hu₀_ev x hx)
  have hu₀_super : ∀ x ∈ oball, Δ u₀ x + fderiv ℝ u₀ x 0 ≤ K * u₀ x := by
    intro x hx
    have hlap : Δ u₀ x = Δ u x := (laplacian_congr_nhds (hu₀_ev x hx)).eq_of_nhds
    rw [hlap, map_zero, add_zero, hu₀_eq (ball_subset_closedBall hx)]
    exact hsuper_u x hx
  have hhopf := TauCeti.fderiv_neg_of_laplacian_add_fderiv_le_mul_of_gt_ball_of_ge_sphere
    (u := u₀) (c := fun _ ↦ K) (b := 0) (y := c) (e := ν) (R := R) (β := 0) (γ := K)
    hR hν_norm hu₀_cont hu₀_int (hcRν.symm ▸ hfd_all.differentiableAt)
    (fun _ _ ↦ hK) (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp) hu₀_super
    (by rw [hcRν, hu₀_x₀])
    (fun x hx ↦ by rw [hcRν, hu₀_x₀, hu₀_eq (ball_subset_closedBall hx)]; exact hu_pos x hx)
    (fun x hx ↦ by rw [hcRν, hu₀_x₀, hu₀_eq (sphere_subset_closedBall hx), hu_bdry x hx])
  rw [hcRν, hfd_all.fderiv, zero_apply] at hhopf
  exact lt_irrefl 0 hhopf

omit [Nontrivial E] in
private lemma traceL_fderivWithin_fderivWithin_pos_of_fderivWithin_eq_zero
    {c : E} {R : ℝ} (hR : 0 < R)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : LocallyLipschitz f₁) (hf₂ : Monotone f₂)
    {u : E → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u (Metric.closedBall c R))
    (hu_pos : ∀ x ∈ Metric.ball c R, 0 < u x)
    (hu_bdry : ∀ x ∈ Metric.sphere c R, u x = 0)
    (hu_pde : ∀ x ∈ Metric.ball c R, -Δ u x = f₁ (u x) + f₂ (u x))
    {x₀ : E} (hx₀ : x₀ ∈ Metric.sphere c R)
    (hgrad0 : fderivWithin ℝ u (Metric.closedBall c R) x₀ = 0) :
    0 < TauCeti.traceL
      (fderivWithin ℝ (fderivWithin ℝ u (Metric.closedBall c R)) (Metric.closedBall c R) x₀) := by
  classical
  let oball := Metric.ball c R
  let cball := Metric.closedBall c R
  let D₁ := fderivWithin ℝ u cball
  let D₂ := fderivWithin ℝ D₁ cball
  have hU : UniqueDiffOn ℝ cball := TauCeti.uniqueDiffOn_closedBall c hR
  have hx₀_cb : x₀ ∈ cball := sphere_subset_closedBall hx₀
  by_contra! htrace_le
  -- Step 1: Identify `-traceL (D₂ x₀) = f₁ 0 + sInf (f₂ '' Ioi 0)` along an inward radial sequence.
  let Spos : Set ℝ := f₂ '' Set.Ioi 0
  have hSpos_ne : Spos.Nonempty := ⟨f₂ 1, 1, zero_lt_one, rfl⟩
  have hSpos_bdd : BddBelow Spos := ⟨f₂ 0, by rintro _ ⟨s, hs, rfl⟩; exact hf₂ hs.le⟩
  let μ : ℝ := sInf Spos
  have hμ_le : ∀ x ∈ oball, μ ≤ f₂ (u x) := fun x hx ↦
    csInf_le hSpos_bdd ⟨u x, hu_pos x hx, rfl⟩
  let y : ℕ → E := fun k ↦ c + (1 - ((k : ℝ) + 2)⁻¹) • (x₀ - c)
  have hy_ball : ∀ k : ℕ, y k ∈ oball := by
    intro k
    have hinv_lt : ((k : ℝ) + 2)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    rw [mem_ball, dist_eq_norm]
    simp only [y, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hinv_lt), mem_sphere_iff_norm.mp hx₀]
    have hinv_pos : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
    nlinarith
  have hy_tendsto : Tendsto y atTop (𝓝 x₀) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    have hcoef : Tendsto (fun k : ℕ ↦ 1 - ((k : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    simpa [y] using (tendsto_const_nhds (x := c)).add (hcoef.smul_const (x₀ - c))
  have hy_nhdsW : Tendsto y atTop (𝓝[cball] x₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hy_tendsto,
      Filter.Eventually.of_forall fun k ↦ ball_subset_closedBall (hy_ball k)⟩
  have hu_y_tendsto : Tendsto (fun k ↦ u (y k)) atTop (𝓝 0) := by
    have hcomp : Tendsto (u ∘ y) atTop (𝓝 (u x₀)) :=
      (hu_c2.continuousOn x₀ hx₀_cb).tendsto.comp hy_nhdsW
    rwa [hu_bdry x₀ hx₀] at hcomp
  have hf₁_tendsto : Tendsto (fun k ↦ f₁ (u (y k))) atTop (𝓝 (f₁ 0)) :=
    hf₁.continuous.continuousAt.tendsto.comp hu_y_tendsto
  have hf₂_tendsto : Tendsto (fun k ↦ f₂ (u (y k))) atTop (𝓝 μ) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨_, ⟨s, hs, rfl⟩, hs_lt⟩ := exists_lt_of_csInf_lt hSpos_ne (lt_add_of_pos_right μ hε)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hu_y_tendsto.eventually (Iio_mem_nhds hs))
    refine ⟨N, fun k hk ↦ ?_⟩
    have hlow : μ ≤ f₂ (u (y k)) := hμ_le (y k) (hy_ball k)
    have hhigh : f₂ (u (y k)) < μ + ε := (hf₂ (hN k hk).le).trans_lt hs_lt
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hD₂_cont : ContinuousOn D₂ cball :=
    ((hu_c2.fderivWithin hU (m := 1) le_rfl).fderivWithin hU (m := 0) le_rfl).continuousOn
  have hlap_eq : ∀ k : ℕ, -Δ u (y k) = -TauCeti.traceL (D₂ (y k)) := by
    intro k
    have hmem : cball ∈ 𝓝 (y k) :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds (hy_ball k)) ball_subset_closedBall
    rw [TauCeti.laplacian_eq_traceL, ← fderivWithin_fderivWithin_eq_of_mem_nhds hmem]
  have hlap_tendsto : Tendsto (fun k ↦ -Δ u (y k)) atTop (𝓝 (-TauCeti.traceL (D₂ x₀))) := by
    simp_rw [hlap_eq]
    exact (((TauCeti.traceL.continuous.comp_continuousOn hD₂_cont) x₀ hx₀_cb).tendsto.comp
      hy_nhdsW).neg
  have hrhs_tendsto : Tendsto (fun k ↦ -Δ u (y k)) atTop (𝓝 (f₁ 0 + μ)) := by
    have hcongr : (fun k ↦ -Δ u (y k)) = fun k ↦ f₁ (u (y k)) + f₂ (u (y k)) :=
      funext fun k ↦ hu_pde (y k) (hy_ball k)
    rw [hcongr]
    exact hf₁_tendsto.add hf₂_tendsto
  have hlim_eq : -TauCeti.traceL (D₂ x₀) = f₁ 0 + μ :=
    tendsto_nhds_unique hlap_tendsto hrhs_tendsto
  have hf0_nonneg : 0 ≤ f₁ 0 + μ := by linarith
  -- Step 2: Obtain `Δ u ≤ K * u` on `ball c R` using local Lipschitzness of `f₁` on `[0, M]`.
  have hu_nonneg_cb : ∀ x ∈ cball, 0 ≤ u x := fun x hx ↦ by
    rcases (mem_closedBall.mp hx).lt_or_eq with hlt | heq
    · exact (hu_pos x hlt).le
    · rw [hu_bdry x heq]
  obtain ⟨xmax, hxmax_mem, hxmax⟩ :=
    (isCompact_closedBall c R).exists_isMaxOn ⟨c, mem_closedBall_self hR.le⟩ hu_c2.continuousOn
  let M : ℝ := u xmax
  have h0M : (0 : ℝ) ∈ Set.Icc 0 M := ⟨le_rfl, hu_nonneg_cb xmax hxmax_mem⟩
  obtain ⟨K, hK⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc hf₁.locallyLipschitzOn
  have hsuper_u : ∀ x ∈ oball, Δ u x ≤ (K : ℝ) * u x := by
    intro x hx
    have hx_Icc : u x ∈ Set.Icc 0 M := ⟨(hu_pos x hx).le, hxmax (ball_subset_closedBall hx)⟩
    have hlip : |f₁ 0 - f₁ (u x)| ≤ (K : ℝ) * |0 - u x| := by
      simpa [Real.dist_eq] using hK.dist_le_mul 0 h0M (u x) hx_Icc
    have hf₁_diff : f₁ 0 - f₁ (u x) ≤ (K : ℝ) * u x := by
      have h1 : f₁ 0 - f₁ (u x) ≤ |f₁ 0 - f₁ (u x)| := le_abs_self _
      have h2 : |0 - u x| = u x := by rw [zero_sub, abs_neg, abs_of_pos (hu_pos x hx)]
      rw [h2] at hlip
      linarith
    have hf₂_diff : μ ≤ f₂ (u x) := hμ_le x hx
    have hpde := hu_pde x hx
    linarith [hf0_nonneg]
  exact hopf_contradiction_of_super_zero_ext hR (K : ℝ) (NNReal.coe_nonneg K)
    hu_c2 hu_pos hu_bdry hsuper_u hx₀ hgrad0

/-- **Gidas–Ni–Nirenberg boundary monotonicity on balls.** Let `u` be `C²` on
`Metric.closedBall c R` (`0 < R`), strictly positive on `Metric.ball c R`, and zero on
`Metric.sphere c R`, solving `-Δ u = f₁(u) + f₂(u)` on `Metric.ball c R` with `f₁` locally
Lipschitz and `f₂` monotone. For every `x₀ ∈ Metric.sphere c R` and every outward-pointing vector
`e` (`0 < ⟪x₀ - c, e⟫_ℝ`), there exists `δ > 0` such that `fderiv ℝ u z e < 0` for all
`z ∈ Metric.ball x₀ δ ∩ Metric.ball c R`. -/
theorem exists_ball_fderiv_neg_of_mem_sphere_inner_pos
    {c : E} {R : ℝ} (hR : 0 < R)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : LocallyLipschitz f₁) (hf₂ : Monotone f₂)
    {u : E → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u (Metric.closedBall c R))
    (hu_pos : ∀ x ∈ Metric.ball c R, 0 < u x)
    (hu_bdry : ∀ x ∈ Metric.sphere c R, u x = 0)
    (hu_pde : ∀ x ∈ Metric.ball c R, -Δ u x = f₁ (u x) + f₂ (u x))
    {x₀ e : E} (hx₀ : x₀ ∈ Metric.sphere c R) (hinner : 0 < ⟪x₀ - c, e⟫_ℝ) :
    ∃ δ > 0, ∀ z ∈ Metric.ball x₀ δ ∩ Metric.ball c R, fderiv ℝ u z e < 0 := by
  let oball := Metric.ball c R
  let cball := Metric.closedBall c R
  let D₁ := fderivWithin ℝ u cball
  let D₂ := fderivWithin ℝ D₁ cball
  have hU : UniqueDiffOn ℝ cball := TauCeti.uniqueDiffOn_closedBall c hR
  have hx₀_cb : x₀ ∈ cball := sphere_subset_closedBall hx₀
  have hu_c1 : ContDiffOn ℝ 1 u cball := hu_c2.of_le one_le_two
  have hD₁_c1 : ContDiffOn ℝ 1 D₁ cball := hu_c2.fderivWithin hU (m := 1) le_rfl
  have hD₁_cont : ContinuousOn (fun z ↦ D₁ z e) cball :=
    (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp_continuousOn hD₁_c1.continuousOn
  have hD₁_eq_fderiv : ∀ {z : E}, z ∈ oball → D₁ z = fderiv ℝ u z := fun {z} hz ↦
    fderivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_ball.mem_nhds hz)
      ball_subset_closedBall)
  have hDe_le : D₁ x₀ e ≤ 0 :=
    fderivWithin_closedBall_nonpos_of_inner_pos hR hu_c1 hu_pos hu_bdry hx₀ hinner
  rcases hDe_le.lt_or_eq with hDe_lt | hDe_eq
  · -- Case 1: `D₁ x₀ e < 0` propagates to a relative neighborhood by continuity of `D₁`.
    have hev : {z : E | D₁ z e < 0} ∈ 𝓝[cball] x₀ :=
      (hD₁_cont x₀ hx₀_cb).eventually (Iio_mem_nhds hDe_lt)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
    refine ⟨δ, hδ, fun z hz ↦ ?_⟩
    rw [← hD₁_eq_fderiv hz.2]
    exact hball ⟨hz.1, ball_subset_closedBall hz.2⟩
  · -- Case 2: `D₁ x₀ e = 0` forces `D₁ x₀ = 0`, `traceL (D₂ x₀) > 0`, and `D₂ x₀ e e > 0`.
    have hgrad0 : D₁ x₀ = 0 :=
      fderivWithin_closedBall_eq_zero_of_apply_eq_zero hR hu_c1 hu_pos hu_bdry hx₀ hinner hDe_eq
    have htrace_pos : 0 < TauCeti.traceL (D₂ x₀) :=
      traceL_fderivWithin_fderivWithin_pos_of_fderivWithin_eq_zero
        hR hf₁ hf₂ hu_c2 hu_pos hu_bdry hu_pde hx₀ hgrad0
    have hHee_eq :=
      fderivWithin_fderivWithin_closedBall_eq_traceL_mul_inner
        hR hu_c2 hu_pos hu_bdry hx₀ hgrad0 e e
    have heν_pos : 0 < ⟪e, R⁻¹ • (x₀ - c)⟫_ℝ := by
      rw [inner_smul_right, real_inner_comm]
      exact mul_pos (inv_pos.mpr hR) hinner
    have hHee_pos : 0 < D₂ x₀ e e := by
      change 0 < fderivWithin ℝ D₁ cball x₀ e e
      rw [hHee_eq]
      exact mul_pos (mul_pos htrace_pos heν_pos) heν_pos
    have he_ne : e ≠ 0 := by
      rintro rfl
      simp at hinner
    have he_norm_pos : 0 < ‖e‖ := norm_pos_iff.mpr he_ne
    -- Choose `r₁ > 0` where `D₂ y e e > 0` on `cball` and `0 < ⟪y - c, e⟫_ℝ`.
    have hD₂_cont : ContinuousOn (fun y ↦ D₂ y e e) cball := by
      have hc : Continuous (fun H : E →L[ℝ] E →L[ℝ] ℝ ↦ H e e) := by fun_prop
      exact hc.comp_continuousOn ((hD₁_c1.fderivWithin hU (m := 0) le_rfl).continuousOn)
    obtain ⟨r_hess, hr_hess, hball_hess⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hD₂_cont x₀ hx₀_cb).eventually (Ioi_mem_nhds hHee_pos))
    have hinner_cont : Continuous (fun y : E ↦ ⟪y - c, e⟫_ℝ) := by fun_prop
    obtain ⟨r_in, hr_in, hball_in⟩ := Metric.mem_nhds_iff.mp
      (hinner_cont.continuousAt.eventually (Ioi_mem_nhds hinner))
    let r₁ : ℝ := min r_hess r_in
    have hr₁ : 0 < r₁ := lt_min hr_hess hr_in
    -- Choose `δ > 0` so the ray segment `[z, z + rayExitTime z • e]` stays inside `ball x₀ r₁`.
    have hT_cont : ContinuousAt (rayExitTime c e R) x₀ :=
      (continuous_rayExitTime c e R).continuousAt
    have hT0 : rayExitTime c e R x₀ = 0 := rayExitTime_eq_zero_of_mem_sphere hx₀ hinner
    have hT_bound_pos : 0 < r₁ / (2 * ‖e‖) := div_pos hr₁ (by positivity)
    obtain ⟨δ₁, hδ₁, hT_lt⟩ := Metric.mem_nhds_iff.mp
      (hT_cont.eventually (by rw [hT0]; exact Iio_mem_nhds hT_bound_pos))
    let δ : ℝ := min (r₁ / 2) δ₁
    have hδ : 0 < δ := lt_min (half_pos hr₁) hδ₁
    refine ⟨δ, hδ, fun z hz ↦ ?_⟩
    obtain ⟨htz_pos, hsph_exit, hseg_ball⟩ := rayExitTime_pos_and_mem hR he_ne hz.2
    let tz : ℝ := rayExitTime c e R z
    have htz_lt : tz < r₁ / (2 * ‖e‖) :=
      hT_lt (Metric.ball_subset_ball (min_le_right _ _) hz.1)
    have hz_lt : dist z x₀ < r₁ / 2 :=
      Metric.ball_subset_ball (min_le_left _ _) hz.1
    have hseg_r₁ : ∀ t ∈ Set.Icc 0 tz, z + t • e ∈ Metric.ball x₀ r₁ := by
      intro t ht
      rw [mem_ball, dist_eq_norm]
      have htri : ‖z + t • e - x₀‖ ≤ ‖z - x₀‖ + t * ‖e‖ := by
        calc ‖z + t • e - x₀‖ = ‖(z - x₀) + t • e‖ := by congr 1; abel
          _ ≤ ‖z - x₀‖ + ‖t • e‖ := norm_add_le _ _
          _ = ‖z - x₀‖ + t * ‖e‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      have hte : t * ‖e‖ < r₁ / 2 := by
        have h1 : t * ‖e‖ ≤ tz * ‖e‖ := mul_le_mul_of_nonneg_right ht.2 he_norm_pos.le
        have h2 : tz * ‖e‖ < r₁ / 2 := by
          have hmul := mul_lt_mul_of_pos_right htz_lt he_norm_pos
          field_simp [he_norm_pos.ne'] at hmul ⊢
          linarith
        exact h1.trans_lt h2
      rw [dist_eq_norm] at hz_lt
      linarith
    have hseg_cb : ∀ t ∈ Set.Icc 0 tz, z + t • e ∈ cball := by
      intro t ht
      rcases ht.2.lt_or_eq with hlt | rfl
      · exact ball_subset_closedBall (hseg_ball t ⟨ht.1, hlt⟩)
      · exact sphere_subset_closedBall hsph_exit
    let φ : ℝ → ℝ := fun t ↦ D₁ (z + t • e) e
    have hφ_cont : ContinuousOn φ (Set.Icc 0 tz) :=
      hD₁_cont.comp (by fun_prop) hseg_cb
    have hφ_deriv_pos : ∀ t ∈ interior (Set.Icc 0 tz), 0 < deriv φ t := by
      rw [interior_Icc]
      intro t ht
      let y := z + t • e
      have hy_ball : y ∈ oball := hseg_ball t ⟨ht.1.le, ht.2⟩
      have hy_nhds : cball ∈ 𝓝 y :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds hy_ball) ball_subset_closedBall
      have hD₁_diff : DifferentiableAt ℝ D₁ y :=
        (hD₁_c1.contDiffAt hy_nhds).differentiableAt one_ne_zero
      have hD₂_eq : fderiv ℝ D₁ y = D₂ y := (fderivWithin_of_mem_nhds hy_nhds).symm
      have hD₁_fd : HasFDerivAt D₁ (D₂ y) y := hD₂_eq ▸ hD₁_diff.hasFDerivAt
      have hray_d : HasDerivAt (fun s : ℝ ↦ z + s • e) e t := by
        simpa using ((hasDerivAt_id t).smul_const e).const_add z
      have hcomp_d : HasDerivAt (fun s : ℝ ↦ D₁ (z + s • e)) (D₂ y e) t :=
        hD₁_fd.comp_hasDerivAt t hray_d
      have hφ_d : HasDerivAt φ (D₂ y e e) t := by
        simpa [φ] using hcomp_d.clm_apply (hasDerivAt_const t e)
      rw [hφ_d.deriv]
      have hy_r₁ : y ∈ Metric.ball x₀ r₁ := hseg_r₁ t ⟨ht.1.le, ht.2.le⟩
      exact hball_hess ⟨Metric.ball_subset_ball (min_le_left _ _) hy_r₁,
        ball_subset_closedBall hy_ball⟩
    have hmono : StrictMonoOn φ (Set.Icc 0 tz) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 tz) hφ_cont hφ_deriv_pos
    have hφ_lt : φ 0 < φ tz :=
      hmono (left_mem_Icc.mpr htz_pos.le) (right_mem_Icc.mpr htz_pos.le) htz_pos
    have hexit_inner : 0 < ⟪(z + tz • e) - c, e⟫_ℝ :=
      hball_in (Metric.ball_subset_ball (min_le_right _ _)
        (hseg_r₁ tz (right_mem_Icc.mpr htz_pos.le)))
    have hφ_exit_le : φ tz ≤ 0 :=
      fderivWithin_closedBall_nonpos_of_inner_pos hR hu_c1 hu_pos hu_bdry hsph_exit hexit_inner
    have hφ0_eq : φ 0 = fderiv ℝ u z e := by
      simp [φ, hD₁_eq_fderiv hz.2]
    linarith

end BoundaryMonotonicity

end PaperLib.MovingPlanes

end

end
