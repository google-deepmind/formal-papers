/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.SemiConcave

import PaperLib.Analysis.Convex.HessianTaylor
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Pointwise Gradient Interpolation for Semi-Concave Functions

Hörmander's Lemma 7.7.2 and the Nirenberg–Treves pointwise gradient interpolation inequality for
nonnegative semi-concave, concave, and `C²` Hessian-bounded functions on open balls and whole real
inner product spaces:

1. **Paraboloid touching slopes and step-size difference quotients**: uniqueness of touching
   paraboloid slopes at differentiability points (`TauCeti.eq_gradient_of_isSemiConcaveOn`) and the
   open-ball paraboloid slope bound (`TauCeti.norm_le_div_add_half_mul_of_isSemiConcaveOn_ball`).
2. **Hörmander–Nirenberg–Treves pointwise interpolation**: optimal step-length interpolation on open
   balls (`TauCeti.norm_sq_le_div_sq_add_two_mul_of_isSemiConcaveOn_ball`), the unit-ball
   `1 - ‖x₀‖ ^ 2` quadratic-weight form
   (`TauCeti.norm_sq_le_four_mul_div_eta_sq_add_of_isSemiConcaveOn_unitBall`), and the whole-space
   inequality (`TauCeti.norm_sq_le_two_mul_of_isSemiConcaveOn_univ`).
3. **Concave specialization (`K = 0`)**: zero semi-concavity of differentiable concave functions
   (`TauCeti.isSemiConcaveOn_zero_of_concaveOn`) and interior gradient bounds on balls and the unit
   ball (`TauCeti.norm_le_div_of_concaveOn_ball`,
   `TauCeti.norm_le_two_mul_div_eta_of_concaveOn_unitBall`).
4. **`C²` Hessian upper-bound bridges**: semi-concavity from quadratic upper bounds on
   `fderiv ℝ (fderiv ℝ φ)` (`TauCeti.isSemiConcaveOn_of_fderiv_fderiv_le`) and operator-norm bounds
   on `iteratedFDeriv ℝ 2 φ` (`TauCeti.isSemiConcaveOn_of_norm_iteratedFDeriv_two_le`), together
   with `gradient` and `fderiv` interpolation inequalities on balls and the unit ball
   (`TauCeti.norm_gradient_sq_le_of_contDiffOn_two_ball`,
   `TauCeti.norm_gradient_sq_le_of_contDiffOn_two_unitBall`,
   `TauCeti.norm_fderiv_sq_le_of_contDiffOn_two_ball`,
   `TauCeti.norm_fderiv_sq_le_of_contDiffOn_two_unitBall`).
5. **Sharpness and non-vacuity witnesses**: exact positive equality on `[Nontrivial E]` for the
   whole-space inequality (`TauCeti.exists_norm_sq_eq_two_mul_of_isSemiConcaveOn_univ`) and for the
   concave ball inequality (`TauCeti.exists_norm_eq_div_of_concaveOn_ball`).

## Main declarations

* `TauCeti.eq_gradient_of_isSemiConcaveOn`, `TauCeti.le_add_inner_add_half_mul_of_isSemiConcaveOn`,
  `TauCeti.norm_le_div_add_half_mul_of_isSemiConcaveOn_ball`: touching slopes and ball step bound.
* `TauCeti.norm_sq_le_div_sq_add_two_mul_of_isSemiConcaveOn_ball`,
  `TauCeti.norm_sq_le_four_mul_div_eta_sq_add_of_isSemiConcaveOn_unitBall`,
  `TauCeti.norm_sq_le_two_mul_of_isSemiConcaveOn_univ`: Hörmander–Nirenberg–Treves interpolation.
* `TauCeti.isSemiConcaveOn_zero_of_concaveOn`, `TauCeti.norm_le_div_of_concaveOn_ball`,
  `TauCeti.norm_le_two_mul_div_eta_of_concaveOn_unitBall`: concave (`K = 0`) specializations.
* `TauCeti.isSemiConcaveOn_of_fderiv_fderiv_le`,
  `TauCeti.isSemiConcaveOn_of_norm_iteratedFDeriv_two_le`,
  `TauCeti.norm_gradient_sq_le_of_contDiffOn_two_ball`,
  `TauCeti.norm_gradient_sq_le_of_contDiffOn_two_unitBall`,
  `TauCeti.norm_fderiv_sq_le_of_contDiffOn_two_ball`,
  `TauCeti.norm_fderiv_sq_le_of_contDiffOn_two_unitBall`: `C²` Hessian upper-bound bridges.
* `TauCeti.norm_sq_eq_two_mul_half_mul_norm_sq`,
  `TauCeti.exists_norm_sq_eq_two_mul_of_isSemiConcaveOn_univ`,
  `TauCeti.norm_eq_div_of_affine_ball_center`, `TauCeti.exists_norm_eq_div_of_concaveOn_ball`:
  sharpness and non-vacuity witnesses on `[Nontrivial E]`.

## References

* Arunima Bhattacharya, Connor Mooney, Ravi Shankar, *Gradient estimates for the Lagrangian mean
  curvature equation with critical and supercritical phase*, arXiv:2205.13096 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Asymptotics Filter Metric Set
open scoped Gradient RealInnerProductSpace Topology

namespace TauCeti

/-! ### Real algebraic optimization helpers -/

section RealStepOptimization

private lemma mem_ball_sub_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c x₀ u : E} {r t : ℝ} (hu : ‖u‖ = 1) (ht₀ : 0 < t) (htr : t < r - ‖x₀ - c‖) :
    x₀ - t • u ∈ ball c r := by
  rw [mem_ball, dist_eq_norm]
  calc ‖x₀ - t • u - c‖ = ‖(x₀ - c) - t • u‖ := by congr 1; abel
    _ ≤ ‖x₀ - c‖ + ‖t • u‖ := norm_sub_le _ _
    _ = ‖x₀ - c‖ + t := by rw [norm_smul, Real.norm_of_nonneg ht₀.le, hu, mul_one]
    _ < r := by linarith

/-- Optimizing a nonnegative scalar `a` bounded by `φ₀ / t + (K / 2) * t` for all `t ∈ (0, δ)`
yields `a ^ 2 ≤ (φ₀ / δ) ^ 2 + 2 * K * φ₀`. -/
private lemma sq_le_div_sq_add_two_mul_of_forall_Ioo {a K φ₀ δ : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K)
    (hφ₀ : 0 ≤ φ₀) (hδ : 0 < δ) (hstep : ∀ t ∈ Ioo 0 δ, a ≤ φ₀ / t + (K / 2) * t) :
    a ^ 2 ≤ (φ₀ / δ) ^ 2 + 2 * K * φ₀ := by
  have hlim_δ : Tendsto (fun t : ℝ ↦ φ₀ / t + (K / 2) * t) (𝓝[<] δ) (𝓝 (φ₀ / δ + (K / 2) * δ)) :=
    ((continuousAt_const.div continuousAt_id hδ.ne').add
      (continuousAt_const.mul continuousAt_id)).tendsto.mono_left nhdsWithin_le_nhds
  have ha_δ : a ≤ φ₀ / δ + (K / 2) * δ :=
    ge_of_tendsto hlim_δ (eventually_of_mem (Ioo_mem_nhdsLT hδ) hstep)
  rcases eq_or_lt_of_le hK with rfl | hK_pos
  · simp only [zero_div, zero_mul, add_zero, mul_zero] at ha_δ ⊢
    exact pow_le_pow_left₀ ha ha_δ 2
  rcases eq_or_lt_of_le hφ₀ with hφ₀_zero | hφ₀_pos
  · subst hφ₀_zero
    have hlim_0 : Tendsto (fun t : ℝ ↦ (K / 2) * t) (𝓝[>] 0) (𝓝 0) :=
      (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    have ha0 : a ≤ 0 := ge_of_tendsto hlim_0
      (eventually_of_mem (Ioo_mem_nhdsGT hδ) fun t ht ↦ by simpa using hstep t ht)
    simp [le_antisymm ha0 ha]
  set t₀ : ℝ := √(2 * φ₀ / K)
  have ht₀_pos : 0 < t₀ := Real.sqrt_pos.2 (by positivity)
  have ht₀_sq : t₀ ^ 2 = 2 * φ₀ / K := Real.sq_sqrt (by positivity)
  rcases lt_or_ge t₀ δ with ht₀_lt | hδ_le
  · have hat₀ : a ≤ φ₀ / t₀ + (K / 2) * t₀ := hstep t₀ ⟨ht₀_pos, ht₀_lt⟩
    have hsum_sq : (φ₀ / t₀ + (K / 2) * t₀) ^ 2 = 2 * K * φ₀ := by
      have ht₀_ne : t₀ ≠ 0 := ht₀_pos.ne'
      have hK_ne : K ≠ 0 := hK_pos.ne'
      calc (φ₀ / t₀ + (K / 2) * t₀) ^ 2
          = (2 * φ₀ + K * t₀ ^ 2) ^ 2 / (4 * t₀ ^ 2) := by field_simp; ring
        _ = (2 * φ₀ + K * (2 * φ₀ / K)) ^ 2 / (4 * (2 * φ₀ / K)) := by rw [ht₀_sq]
        _ = 2 * K * φ₀ := by field_simp; ring
    have ha_sq : a ^ 2 ≤ 2 * K * φ₀ := (pow_le_pow_left₀ ha hat₀ 2).trans_eq hsum_sq
    linarith [sq_nonneg (φ₀ / δ)]
  · have hKδ : K * δ ^ 2 ≤ 2 * φ₀ := by
      have := mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hδ.le hδ_le 2).trans_eq ht₀_sq) hK_pos.le
      rwa [mul_div_cancel₀ _ hK_pos.ne'] at this
    calc a ^ 2
        ≤ (φ₀ / δ + (K / 2) * δ) ^ 2 := pow_le_pow_left₀ ha ha_δ 2
      _ = (φ₀ / δ) ^ 2 + K * φ₀ + (K / 2) * ((K * δ ^ 2) / 2) := by
          have hδ_ne : δ ≠ 0 := hδ.ne'; field_simp; ring
      _ ≤ (φ₀ / δ) ^ 2 + K * φ₀ + (K / 2) * φ₀ := by gcongr; linarith
      _ ≤ (φ₀ / δ) ^ 2 + 2 * K * φ₀ := by nlinarith

private lemma div_one_sub_le_two_mul_div_one_sub_sq {φ₀ r : ℝ} (hφ₀ : 0 ≤ φ₀) (hr0 : 0 ≤ r)
    (hr1 : r < 1) : φ₀ / (1 - r) ≤ 2 * (φ₀ / (1 - r ^ 2)) := by
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  rw [show 2 * (φ₀ / (1 - r ^ 2)) = (2 * φ₀) / (1 - r ^ 2) by ring, div_le_div_iff₀ h1r h1r2,
    show 1 - r ^ 2 = (1 - r) * (1 + r) by ring]
  nlinarith [mul_nonneg hφ₀ h1r.le]

private lemma div_one_sub_sq_le_four_mul_div_one_sub_sq {φ₀ r : ℝ} (hφ₀ : 0 ≤ φ₀) (hr0 : 0 ≤ r)
    (hr1 : r < 1) : (φ₀ / (1 - r)) ^ 2 ≤ 4 * (φ₀ / (1 - r ^ 2)) ^ 2 := by
  calc (φ₀ / (1 - r)) ^ 2
      ≤ (2 * (φ₀ / (1 - r ^ 2))) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg hφ₀ (sub_nonneg.2 hr1.le))
          (div_one_sub_le_two_mul_div_one_sub_sq hφ₀ hr0 hr1) 2
    _ = 4 * (φ₀ / (1 - r ^ 2)) ^ 2 := by ring

end RealStepOptimization

/-! ### Touching paraboloid slopes and ball step-length bound -/

section ParaboloidSlope

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On a Hilbert space `E` (with no finite-dimensionality assumption), if `φ` admits gradient `g`
at `x₀` and is locally bounded above near `x₀` by a paraboloid of slope `p`, then `p = g`. -/
theorem eq_gradient_of_isSemiConcaveOn {φ : E → ℝ} {x₀ p g : E} {K : ℝ}
    (hg : HasGradientAt φ g x₀)
    (hpar : ∀ᶠ y in 𝓝 x₀, φ y ≤ φ x₀ + ⟪p, y - x₀⟫ + (K / 2) * ‖y - x₀‖ ^ 2) : p = g := by
  by_contra hne
  set d := p - g
  have hd_norm : 0 < ‖d‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos hd_norm
  have hlim : Tendsto (fun t : ℝ ↦ x₀ - t • d) (𝓝[>] 0) (𝓝 x₀) :=
    (Continuous.tendsto' (by fun_prop) 0 x₀ (by simp)).mono_left nhdsWithin_le_nhds
  have hgrad := (hasGradientAt_iff_isLittleO.1 hg).bound (half_pos hd_norm)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖d‖ ^ 2 / 2 ≤ (K / 2) * t * ‖d‖ ^ 2 := by
    filter_upwards [hlim.eventually (hpar.and hgrad), self_mem_nhdsWithin] with t ⟨hp, hgt⟩ ht
    have ht_pos : 0 < t := ht
    rw [sub_sub_cancel_left] at hp hgt
    have hg1 := (abs_le.1 (Real.norm_eq_abs _ ▸ hgt)).1
    simp only [norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le, inner_neg_right,
      real_inner_smul_right] at hp hg1
    have hdiff : ⟪g, d⟫ - ⟪p, d⟫ = -‖d‖ ^ 2 := by
      rw [← inner_sub_left, ← neg_sub p, inner_neg_left, real_inner_self_eq_norm_sq]
    exact le_of_mul_le_mul_left (by nlinarith) ht_pos
  have hlim0 : Tendsto (fun t : ℝ ↦ (K / 2) * t * ‖d‖ ^ 2) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  linarith [ge_of_tendsto hlim0 hev]

/-- If `φ` is `K`-semi-concave on an open set `Ω` and has gradient `g` at `x₀ ∈ Ω`, then the upper
paraboloid inequality holds globally on `Ω` with slope `g`. -/
theorem le_add_inner_add_half_mul_of_isSemiConcaveOn {Ω : Set E} {φ : E → ℝ} {x₀ g : E} {K : ℝ}
    (hΩ : IsOpen Ω) (hsemi : IsSemiConcaveOn K Ω φ) (hx₀ : x₀ ∈ Ω) (hg : HasGradientAt φ g x₀) :
    ∀ y ∈ Ω, φ y ≤ φ x₀ + ⟪g, y - x₀⟫ + (K / 2) * ‖y - x₀‖ ^ 2 := by
  obtain ⟨p, hp⟩ := hsemi x₀ hx₀
  rwa [← eq_gradient_of_isSemiConcaveOn hg (eventually_of_mem (hΩ.mem_nhds hx₀) hp)]

/-- **Paraboloid slope-bound lemma on an open ball**: if `0 ≤ K`, `φ` is `K`-semi-concave and
nonnegative on `Metric.ball c r`, `x₀ ∈ Metric.ball c r`, `HasGradientAt φ g x₀`, and
`0 < t < r - ‖x₀ - c‖`, then `‖g‖ ≤ φ x₀ / t + (K / 2) * t`. -/
theorem norm_le_div_add_half_mul_of_isSemiConcaveOn_ball {c x₀ g : E} {r K t : ℝ} {φ : E → ℝ}
    (hK : 0 ≤ K) (hsemi : IsSemiConcaveOn K (ball c r) φ) (hφ : ∀ y ∈ ball c r, 0 ≤ φ y)
    (hx₀ : x₀ ∈ ball c r) (hg : HasGradientAt φ g x₀) (ht₀ : 0 < t)
    (htr : t < r - ‖x₀ - c‖) : ‖g‖ ≤ φ x₀ / t + (K / 2) * t := by
  have hφ₀ : 0 ≤ φ x₀ := hφ x₀ hx₀
  rcases eq_or_ne g 0 with rfl | hg_ne
  · rw [norm_zero]; positivity
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.2 hg_ne
  set u : E := ‖g‖⁻¹ • g
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hg_pos.le), inv_mul_cancel₀ hg_pos.ne']
  have hy_ball := mem_ball_sub_smul hu_norm ht₀ htr
  have hpar := le_add_inner_add_half_mul_of_isSemiConcaveOn isOpen_ball hsemi hx₀ hg _ hy_ball
  have hinner : ⟪g, -(t • u)⟫ = -t * ‖g‖ := by
    rw [inner_neg_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp
  have hnorm_yx : ‖-(t • u)‖ ^ 2 = t ^ 2 := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg ht₀.le, hu_norm, mul_one]
  rw [sub_sub_cancel_left, hinner, hnorm_yx] at hpar
  have hmul : t * ‖g‖ ≤ φ x₀ + (K / 2) * t ^ 2 := by linarith [hφ _ hy_ball]
  calc ‖g‖ = (t * ‖g‖) / t := by field_simp
    _ ≤ (φ x₀ + (K / 2) * t ^ 2) / t := div_le_div_of_nonneg_right hmul ht₀.le
    _ = φ x₀ / t + (K / 2) * t := by field_simp

/-! ### Hörmander–Nirenberg–Treves interpolation on balls and whole space -/

/-- **Hörmander's pointwise gradient interpolation on a ball**: if `0 ≤ K`, `φ` is `K`-semi-concave
and nonnegative on `Metric.ball c r`, `x₀ ∈ Metric.ball c r`, and `HasGradientAt φ g x₀`, then
`‖g‖ ^ 2 ≤ (φ x₀ / (r - ‖x₀ - c‖)) ^ 2 + 2 * K * φ x₀`. -/
theorem norm_sq_le_div_sq_add_two_mul_of_isSemiConcaveOn_ball {c x₀ g : E} {r K : ℝ} {φ : E → ℝ}
    (hK : 0 ≤ K) (hx₀ : x₀ ∈ ball c r) (hsemi : IsSemiConcaveOn K (ball c r) φ)
    (hφ : ∀ y ∈ ball c r, 0 ≤ φ y) (hg : HasGradientAt φ g x₀) :
    ‖g‖ ^ 2 ≤ (φ x₀ / (r - ‖x₀ - c‖)) ^ 2 + 2 * K * φ x₀ := by
  have hδ : 0 < r - ‖x₀ - c‖ := sub_pos.2 (by simpa [mem_ball, dist_eq_norm] using hx₀)
  exact sq_le_div_sq_add_two_mul_of_forall_Ioo (norm_nonneg g) hK (hφ x₀ hx₀) hδ
    fun t ht ↦ norm_le_div_add_half_mul_of_isSemiConcaveOn_ball hK hsemi hφ hx₀ hg ht.1 ht.2

/-- **Unit-ball `η = 1 - ‖x₀‖ ^ 2` form of Hörmander's pointwise interpolation inequality**: on
`Metric.ball 0 1`, `‖g‖ ^ 2 ≤ 4 * (φ x₀ / (1 - ‖x₀‖ ^ 2)) ^ 2 + 2 * K * φ x₀`. -/
theorem norm_sq_le_four_mul_div_eta_sq_add_of_isSemiConcaveOn_unitBall {x₀ g : E} {K : ℝ}
    {φ : E → ℝ} (hK : 0 ≤ K) (hx₀ : x₀ ∈ ball (0 : E) 1)
    (hsemi : IsSemiConcaveOn K (ball (0 : E) 1) φ) (hφ : ∀ y ∈ ball (0 : E) 1, 0 ≤ φ y)
    (hg : HasGradientAt φ g x₀) :
    ‖g‖ ^ 2 ≤ 4 * (φ x₀ / (1 - ‖x₀‖ ^ 2)) ^ 2 + 2 * K * φ x₀ := by
  have hball := norm_sq_le_div_sq_add_two_mul_of_isSemiConcaveOn_ball hK hx₀ hsemi hφ hg
  rw [sub_zero] at hball
  have hx₀_lt : ‖x₀‖ < 1 := by simpa [mem_ball, dist_zero_right] using hx₀
  linarith [div_one_sub_sq_le_four_mul_div_one_sub_sq (hφ x₀ hx₀) (norm_nonneg x₀) hx₀_lt]

/-- **Whole-space Hörmander / Nirenberg–Treves gradient inequality**: if `0 ≤ K`, `φ` is
`K`-semi-concave and nonnegative on `Set.univ`, and `HasGradientAt φ g x₀`, then
`‖g‖ ^ 2 ≤ 2 * K * φ x₀`. -/
theorem norm_sq_le_two_mul_of_isSemiConcaveOn_univ {x₀ g : E} {K : ℝ} {φ : E → ℝ}
    (hK : 0 ≤ K) (hsemi : IsSemiConcaveOn K univ φ) (hφ : ∀ y, 0 ≤ φ y)
    (hg : HasGradientAt φ g x₀) : ‖g‖ ^ 2 ≤ 2 * K * φ x₀ := by
  have hev : ∀ᶠ R : ℝ in atTop, ‖g‖ ^ 2 ≤ (φ x₀ / (R - ‖x₀‖)) ^ 2 + 2 * K * φ x₀ := by
    filter_upwards [eventually_gt_atTop ‖x₀‖] with R hR
    have hx₀_ball : x₀ ∈ ball (0 : E) R := by simpa [mem_ball, dist_zero_right] using hR
    have hball := norm_sq_le_div_sq_add_two_mul_of_isSemiConcaveOn_ball hK hx₀_ball
      (hsemi.subset (subset_univ _)) (fun y _ ↦ hφ y) hg
    rwa [sub_zero] at hball
  have hlim_sub : Tendsto (fun R : ℝ ↦ R - ‖x₀‖) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hlim_rhs : Tendsto (fun R : ℝ ↦ (φ x₀ / (R - ‖x₀‖)) ^ 2 + 2 * K * φ x₀) atTop
      (𝓝 (2 * K * φ x₀)) := by
    simpa using ((tendsto_const_nhds.div_atTop hlim_sub).pow 2).add tendsto_const_nhds
  exact ge_of_tendsto hlim_rhs hev

end ParaboloidSlope

/-! ### Concave specialization (`K = 0`) -/

section ConcaveSpecialization

private lemma concaveOn_le_add_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {φ : E → ℝ} {x : E} {f' : E →L[ℝ] ℝ} (hconc : ConcaveOn ℝ Ω φ) (hx : x ∈ Ω)
    (hf' : HasFDerivAt φ f' x) {y : E} (hy : y ∈ Ω) : φ y ≤ φ x + f' (y - x) := by
  have hseg : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t : ℝ ↦ φ (AffineMap.lineMap x y t)) :=
    (hconc.comp_affineMap (AffineMap.lineMap x y)).subset
      (fun t ht ↦ hconc.1.lineMap_mem hx hy ht) (convex_Icc 0 1)
  have hderiv : HasDerivAt (fun t : ℝ ↦ φ (AffineMap.lineMap x y t)) (f' (y - x)) 0 := by
    have hf0 : HasFDerivAt φ f' (AffineMap.lineMap x y (0 : ℝ)) := by
      simpa only [AffineMap.lineMap_apply_zero] using hf'
    exact hf0.comp_hasDerivAt (0 : ℝ) AffineMap.hasDerivAt_lineMap
  have hslope := hseg.slope_le_of_hasDerivAt (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) zero_lt_one hderiv
  rw [slope_def_field, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, sub_zero,
    div_one] at hslope
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A concave function on `Ω` that is Fréchet differentiable at every point of `Ω` is
`0`-semi-concave on `Ω`. -/
theorem isSemiConcaveOn_zero_of_concaveOn {Ω : Set E} {φ : E → ℝ} (hconc : ConcaveOn ℝ Ω φ)
    (hdiff : ∀ x ∈ Ω, DifferentiableAt ℝ φ x) : IsSemiConcaveOn 0 Ω φ := by
  intro x hx
  refine ⟨∇ φ x, fun y hy ↦ ?_⟩
  have htan := concaveOn_le_add_fderiv hconc hx (hdiff x hx).hasGradientAt.hasFDerivAt hy
  rw [InnerProductSpace.toDual_apply_apply] at htan
  simpa using htan

/-- **Interior gradient bound for nonnegative concave functions on a ball**: if `φ` is concave and
nonnegative on `Metric.ball c r`, `x₀ ∈ Metric.ball c r`, and `HasGradientAt φ g x₀` (requiring
differentiability only at `x₀`), then `‖g‖ ≤ φ x₀ / (r - ‖x₀ - c‖)`. -/
theorem norm_le_div_of_concaveOn_ball {c x₀ g : E} {r : ℝ} {φ : E → ℝ}
    (hconc : ConcaveOn ℝ (ball c r) φ) (hφ : ∀ y ∈ ball c r, 0 ≤ φ y)
    (hx₀ : x₀ ∈ ball c r) (hg : HasGradientAt φ g x₀) :
    ‖g‖ ≤ φ x₀ / (r - ‖x₀ - c‖) := by
  set δ : ℝ := r - ‖x₀ - c‖
  have hδ : 0 < δ := sub_pos.2 (by simpa [mem_ball, dist_eq_norm] using hx₀)
  have hφ₀ : 0 ≤ φ x₀ := hφ x₀ hx₀
  rcases eq_or_ne g 0 with rfl | hg_ne
  · rw [norm_zero]; exact div_nonneg hφ₀ hδ.le
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.2 hg_ne
  set u : E := ‖g‖⁻¹ • g
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hg_pos.le), inv_mul_cancel₀ hg_pos.ne']
  have hstep : ∀ t ∈ Ioo 0 δ, ‖g‖ ≤ φ x₀ / t := fun t ⟨ht₀, htr⟩ ↦ by
    have hy_ball := mem_ball_sub_smul hu_norm ht₀ htr
    have htan := concaveOn_le_add_fderiv hconc hx₀ hg.hasFDerivAt hy_ball
    rw [InnerProductSpace.toDual_apply_apply, sub_sub_cancel_left, inner_neg_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at htan
    have hinner : t * (‖g‖⁻¹ * ‖g‖ ^ 2) = t * ‖g‖ := by field_simp
    exact (le_div_iff₀' ht₀).2 (by linarith [hφ _ hy_ball])
  have hlim : Tendsto (fun t : ℝ ↦ φ x₀ / t) (𝓝[<] δ) (𝓝 (φ x₀ / δ)) :=
    (continuousAt_const.div continuousAt_id hδ.ne').tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsLT hδ) hstep)

/-- **Unit-ball gradient bound for nonnegative concave functions**: on `Metric.ball 0 1`,
`‖g‖ ≤ 2 * φ x₀ / (1 - ‖x₀‖ ^ 2)`. -/
theorem norm_le_two_mul_div_eta_of_concaveOn_unitBall {x₀ g : E} {φ : E → ℝ}
    (hconc : ConcaveOn ℝ (ball (0 : E) 1) φ) (hφ : ∀ y ∈ ball (0 : E) 1, 0 ≤ φ y)
    (hx₀ : x₀ ∈ ball (0 : E) 1) (hg : HasGradientAt φ g x₀) :
    ‖g‖ ≤ 2 * φ x₀ / (1 - ‖x₀‖ ^ 2) := by
  have hball := norm_le_div_of_concaveOn_ball hconc hφ hx₀ hg
  rw [sub_zero] at hball
  have hx₀_lt : ‖x₀‖ < 1 := by simpa [mem_ball, dist_zero_right] using hx₀
  exact (hball.trans (div_one_sub_le_two_mul_div_one_sub_sq (hφ x₀ hx₀) (norm_nonneg x₀)
    hx₀_lt)).trans_eq (by ring)

end ConcaveSpecialization

/-! ### `C²` Hessian upper-bound bridges -/

section C2HessianBridge

/-- Coordinate-free upper quadratic Taylor bound on an open convex set (without completeness of
`E`). -/
private lemma le_add_fderiv_add_half_mul_of_fderiv_fderiv_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set E} {φ : E → ℝ} {K : ℝ} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hφ : ContDiffOn ℝ 2 φ Ω) (hhess : ∀ x ∈ Ω, ∀ v : E, fderiv ℝ (fderiv ℝ φ) x v v ≤ K * ‖v‖ ^ 2)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    φ y ≤ φ x + fderiv ℝ φ x (y - x) + (K / 2) * ‖y - x‖ ^ 2 := by
  have hlow := Convex.quadratic_le_taylorRemainder_of_convex (η := -φ) (U := Ω) (K₁ := Ω) (c := -K)
    hΩo hφ.neg hΩc Subset.rfl
    (fun z hz v ↦ by
      have hf1 : fderiv ℝ (-φ) =ᶠ[𝓝 z] -fderiv ℝ φ :=
        Eventually.of_forall fun _ ↦ fderiv_neg
      rw [hf1.fderiv_eq, fderiv_neg]
      simp only [neg_apply]
      linarith [hhess z hz v])
    hy hx
  rw [Convex.taylorRemainder_def, fderiv_neg] at hlow
  simp only [Pi.neg_apply, neg_apply] at hlow
  linarith

/-- Pointwise operator-norm bound `‖fderiv ℝ φ x₀‖ ^ 2 ≤ (φ x₀ / (r - ‖x₀ - c‖)) ^ 2 + 2 * K * φ x₀`
for a nonnegative `C²` function on `Metric.ball c r` with quadratic Hessian upper bound `K`, valid
without `[CompleteSpace E]`. -/
theorem norm_fderiv_sq_le_of_contDiffOn_two_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c x₀ : E} {r K : ℝ} {φ : E → ℝ} (hK : 0 ≤ K)
    (hx₀ : x₀ ∈ ball c r) (hφ_cd : ContDiffOn ℝ 2 φ (ball c r))
    (hφ : ∀ y ∈ ball c r, 0 ≤ φ y)
    (hhess : ∀ x ∈ ball c r, ∀ v : E, fderiv ℝ (fderiv ℝ φ) x v v ≤ K * ‖v‖ ^ 2) :
    ‖fderiv ℝ φ x₀‖ ^ 2 ≤ (φ x₀ / (r - ‖x₀ - c‖)) ^ 2 + 2 * K * φ x₀ := by
  set δ : ℝ := r - ‖x₀ - c‖
  have hδ : 0 < δ := sub_pos.2 (by simpa [mem_ball, dist_eq_norm] using hx₀)
  have hφ₀ : 0 ≤ φ x₀ := hφ x₀ hx₀
  set B : ℝ := (φ x₀ / δ) ^ 2 + 2 * K * φ x₀
  have hB_nonneg : 0 ≤ B := by positivity
  have hop : ‖fderiv ℝ φ x₀‖ ≤ √B := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg B) fun v ↦ ?_
    rcases eq_or_ne v 0 with rfl | hv_ne
    · simp
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv_ne
    set u : E := ‖v‖⁻¹ • v
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    have hu_bound : ∀ w : E, ‖w‖ = 1 → fderiv ℝ φ x₀ w ≤ √B := fun w hw ↦ by
      set L : ℝ := fderiv ℝ φ x₀ w
      by_cases hL : L ≤ 0
      · exact hL.trans (Real.sqrt_nonneg B)
      push Not at hL
      have hstep : ∀ t ∈ Ioo 0 δ, L ≤ φ x₀ / t + (K / 2) * t := fun t ⟨ht₀, htr⟩ ↦ by
        have hy_ball := mem_ball_sub_smul hw ht₀ htr
        have hT := le_add_fderiv_add_half_mul_of_fderiv_fderiv_le isOpen_ball (convex_ball c r)
          hφ_cd hhess hx₀ hy_ball
        rw [sub_sub_cancel_left, map_neg, map_smul, smul_eq_mul, norm_neg, norm_smul,
          Real.norm_of_nonneg ht₀.le, hw, mul_one] at hT
        have hmul : t * L ≤ φ x₀ + (K / 2) * t ^ 2 := by linarith [hφ _ hy_ball]
        calc L = (t * L) / t := by field_simp
          _ ≤ (φ x₀ + (K / 2) * t ^ 2) / t := div_le_div_of_nonneg_right hmul ht₀.le
          _ = φ x₀ / t + (K / 2) * t := by field_simp
      exact Real.le_sqrt_of_sq_le (sq_le_div_sq_add_two_mul_of_forall_Ioo hL.le hK hφ₀ hδ hstep)
    have h1 : fderiv ℝ φ x₀ u ≤ √B := hu_bound u hu_norm
    have h2 : -fderiv ℝ φ x₀ u ≤ √B := by
      simpa [map_neg] using hu_bound (-u) (by rw [norm_neg, hu_norm])
    have habs : |fderiv ℝ φ x₀ u| ≤ √B := abs_le.2 ⟨by linarith, h1⟩
    have hv_eq : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hv_pos.ne']
    calc ‖fderiv ℝ φ x₀ v‖
        = |fderiv ℝ φ x₀ (‖v‖ • u)| := by rw [Real.norm_eq_abs, ← hv_eq]
      _ = |fderiv ℝ φ x₀ u| * ‖v‖ := by
          rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos hv_pos, mul_comm]
      _ ≤ √B * ‖v‖ := mul_le_mul_of_nonneg_right habs hv_pos.le
  exact (pow_le_pow_left₀ (norm_nonneg _) hop 2).trans_eq (Real.sq_sqrt hB_nonneg)

/-- **Unit-ball `fderiv` interpolation inequality for `C²` Hessian-bounded functions** (valid
without `[CompleteSpace E]`). -/
theorem norm_fderiv_sq_le_of_contDiffOn_two_unitBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x₀ : E} {K : ℝ} {φ : E → ℝ} (hK : 0 ≤ K)
    (hx₀ : x₀ ∈ ball (0 : E) 1) (hφ_cd : ContDiffOn ℝ 2 φ (ball (0 : E) 1))
    (hφ : ∀ y ∈ ball (0 : E) 1, 0 ≤ φ y)
    (hhess : ∀ x ∈ ball (0 : E) 1, ∀ v : E, fderiv ℝ (fderiv ℝ φ) x v v ≤ K * ‖v‖ ^ 2) :
    ‖fderiv ℝ φ x₀‖ ^ 2 ≤ 4 * (φ x₀ / (1 - ‖x₀‖ ^ 2)) ^ 2 + 2 * K * φ x₀ := by
  have hball := norm_fderiv_sq_le_of_contDiffOn_two_ball hK hx₀ hφ_cd hφ hhess
  rw [sub_zero] at hball
  have hx₀_lt : ‖x₀‖ < 1 := by simpa [mem_ball, dist_zero_right] using hx₀
  linarith [div_one_sub_sq_le_four_mul_div_one_sub_sq (hφ x₀ hx₀) (norm_nonneg x₀) hx₀_lt]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A `C²` function on an open convex set `Ω` whose second Fréchet derivative satisfies the
quadratic upper bound `fderiv ℝ (fderiv ℝ φ) x v v ≤ K * ‖v‖ ^ 2` is `K`-semi-concave on `Ω`. -/
theorem isSemiConcaveOn_of_fderiv_fderiv_le {Ω : Set E} {φ : E → ℝ} {K : ℝ}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hφ : ContDiffOn ℝ 2 φ Ω)
    (hhess : ∀ x ∈ Ω, ∀ v : E, fderiv ℝ (fderiv ℝ φ) x v v ≤ K * ‖v‖ ^ 2) :
    IsSemiConcaveOn K Ω φ := by
  intro x hx
  refine ⟨∇ φ x, fun y hy ↦ ?_⟩
  have hT := le_add_fderiv_add_half_mul_of_fderiv_fderiv_le hΩo hΩc hφ hhess hx hy
  rwa [← toDual_gradient, InnerProductSpace.toDual_apply_apply] at hT

/-- A `C²` function on an open convex set `Ω` with `‖iteratedFDeriv ℝ 2 φ x‖ ≤ K` on `Ω` is
`K`-semi-concave on `Ω`. -/
theorem isSemiConcaveOn_of_norm_iteratedFDeriv_two_le {Ω : Set E} {φ : E → ℝ} {K : ℝ}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hφ : ContDiffOn ℝ 2 φ Ω)
    (hhess : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 φ x‖ ≤ K) : IsSemiConcaveOn K Ω φ := by
  refine isSemiConcaveOn_of_fderiv_fderiv_le hΩo hΩc hφ fun x hx v ↦ ?_
  rw [← iteratedFDeriv_two_apply φ x (fun _ ↦ v)]
  calc iteratedFDeriv ℝ 2 φ x (fun _ ↦ v)
      ≤ ‖iteratedFDeriv ℝ 2 φ x (fun _ ↦ v)‖ := le_abs_self _
    _ ≤ ‖iteratedFDeriv ℝ 2 φ x‖ * ∏ _ : Fin 2, ‖v‖ :=
        ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 2 φ x) (fun _ ↦ v)
    _ = ‖iteratedFDeriv ℝ 2 φ x‖ * ‖v‖ ^ 2 := by simp [sq]
    _ ≤ K * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (hhess x hx) (sq_nonneg ‖v‖)

/-- **Ball `gradient` interpolation inequality for `C²` Hessian-bounded functions**. -/
theorem norm_gradient_sq_le_of_contDiffOn_two_ball {c x₀ : E} {r K : ℝ} {φ : E → ℝ}
    (hK : 0 ≤ K) (hx₀ : x₀ ∈ ball c r) (hφ_cd : ContDiffOn ℝ 2 φ (ball c r))
    (hφ : ∀ y ∈ ball c r, 0 ≤ φ y)
    (hhess : ∀ x ∈ ball c r, ∀ v : E, fderiv ℝ (fderiv ℝ φ) x v v ≤ K * ‖v‖ ^ 2) :
    ‖∇ φ x₀‖ ^ 2 ≤ (φ x₀ / (r - ‖x₀ - c‖)) ^ 2 + 2 * K * φ x₀ := by
  have hd : DifferentiableAt ℝ φ x₀ :=
    (hφ_cd.contDiffAt (isOpen_ball.mem_nhds hx₀)).differentiableAt (by norm_num)
  exact norm_sq_le_div_sq_add_two_mul_of_isSemiConcaveOn_ball hK hx₀
    (isSemiConcaveOn_of_fderiv_fderiv_le isOpen_ball (convex_ball c r) hφ_cd hhess) hφ
    hd.hasGradientAt

/-- **Unit-ball `gradient` interpolation inequality for `C²` Hessian-bounded functions**. -/
theorem norm_gradient_sq_le_of_contDiffOn_two_unitBall {x₀ : E} {K : ℝ} {φ : E → ℝ}
    (hK : 0 ≤ K) (hx₀ : x₀ ∈ ball (0 : E) 1) (hφ_cd : ContDiffOn ℝ 2 φ (ball (0 : E) 1))
    (hφ : ∀ y ∈ ball (0 : E) 1, 0 ≤ φ y)
    (hhess : ∀ x ∈ ball (0 : E) 1, ∀ v : E, fderiv ℝ (fderiv ℝ φ) x v v ≤ K * ‖v‖ ^ 2) :
    ‖∇ φ x₀‖ ^ 2 ≤ 4 * (φ x₀ / (1 - ‖x₀‖ ^ 2)) ^ 2 + 2 * K * φ x₀ := by
  have hd : DifferentiableAt ℝ φ x₀ :=
    (hφ_cd.contDiffAt (isOpen_ball.mem_nhds hx₀)).differentiableAt (by norm_num)
  exact norm_sq_le_four_mul_div_eta_sq_add_of_isSemiConcaveOn_unitBall hK hx₀
    (isSemiConcaveOn_of_fderiv_fderiv_le isOpen_ball (convex_ball 0 1) hφ_cd hhess) hφ
    hd.hasGradientAt

end C2HessianBridge

/-! ### Sharpness and non-vacuity witnesses on `[Nontrivial E]` -/

section SharpnessWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- For `φ(x) = (K / 2) * ‖x‖ ^ 2` with `0 ≤ K`, `φ` is nonnegative and `K`-semi-concave on
`Set.univ`, admits gradient `K • x₀` at every `x₀`, and satisfies exact equality
`‖K • x₀‖ ^ 2 = 2 * K * φ x₀` in the whole-space Hörmander–Nirenberg–Treves inequality. -/
theorem norm_sq_eq_two_mul_half_mul_norm_sq {K : ℝ} (hK : 0 ≤ K) (x₀ : E) :
    IsSemiConcaveOn K univ (fun x : E ↦ (K / 2) * ‖x‖ ^ 2) ∧
      (∀ y : E, 0 ≤ (K / 2) * ‖y‖ ^ 2) ∧
      HasGradientAt (fun x : E ↦ (K / 2) * ‖x‖ ^ 2) (K • x₀) x₀ ∧
      ‖K • x₀‖ ^ 2 = 2 * K * ((K / 2) * ‖x₀‖ ^ 2) := by
  refine ⟨?_, fun y ↦ by positivity, ?_, ?_⟩
  · simpa [mul_div_cancel₀ K (two_ne_zero' ℝ)] using
      (isSemiConcaveOn_norm_sq (E := E) univ).smul (div_nonneg hK zero_le_two)
  · rw [hasGradientAt_iff_hasFDerivAt]
    refine ((HasFDerivAt.norm_sq (hasFDerivAt_id x₀)).const_mul (K / 2)).congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat, id_eq]
    ring
  · rw [norm_smul, Real.norm_of_nonneg hK, mul_pow]
    ring

/-- **Sharpness / non-vacuity witness for the whole-space inequality**: on any nontrivial Hilbert
space `E` and for every `K > 0`, `φ(x) = (K / 2) * ‖x‖ ^ 2` attains strict positive equality
`0 < ‖g‖ ^ 2 = 2 * K * φ x₀` at a point `x₀ : E`. -/
theorem exists_norm_sq_eq_two_mul_of_isSemiConcaveOn_univ [Nontrivial E] {K : ℝ} (hK : 0 < K) :
    ∃ (φ : E → ℝ) (x₀ g : E), IsSemiConcaveOn K univ φ ∧ (∀ y, 0 ≤ φ y) ∧
      HasGradientAt φ g x₀ ∧ 0 < ‖g‖ ^ 2 ∧ ‖g‖ ^ 2 = 2 * K * φ x₀ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨hsemi, hnonneg, hgrad, heq⟩ := norm_sq_eq_two_mul_half_mul_norm_sq hK.le v
  refine ⟨fun x ↦ (K / 2) * ‖x‖ ^ 2, v, K • v, hsemi, hnonneg, hgrad, ?_, heq⟩
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [norm_smul, Real.norm_of_nonneg hK.le]
  positivity

/-- For any `c : E`, `r > 0`, and unit vector `e : E` (`‖e‖ = 1`), the affine function
`φ(x) = r - ⟪e, x - c⟫` is concave and nonnegative on `Metric.ball c r`, has gradient `-e` at
`x₀ = c`, and attains exact equality `‖-e‖ = φ c / (r - ‖c - c‖) = 1`. -/
theorem norm_eq_div_of_affine_ball_center (c : E) {r : ℝ} (hr : 0 < r) {e : E} (he : ‖e‖ = 1) :
    ConcaveOn ℝ (ball c r) (fun x : E ↦ r - ⟪e, x - c⟫) ∧
      (∀ y ∈ ball c r, 0 ≤ r - ⟪e, y - c⟫) ∧
      c ∈ ball c r ∧
      HasGradientAt (fun x : E ↦ r - ⟪e, x - c⟫) (-e) c ∧
      ‖-e‖ = (r - ⟪e, c - c⟫) / (r - ‖c - c‖) := by
  refine ⟨?_, ?_, mem_ball_self hr, ?_, ?_⟩
  · refine ⟨convex_ball c r, fun x _ y _ a b _ _ hab ↦ ?_⟩
    dsimp only
    have hcomb : a • x + b • y - c = a • (x - c) + b • (y - c) := by
      calc a • x + b • y - c = a • x + b • y - (a + b) • c := by rw [hab, one_smul]
        _ = a • (x - c) + b • (y - c) := by module
    rw [hcomb, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    simp only [smul_eq_mul]
    linarith [show (a + b) * r = r by rw [hab, one_mul]]
  · intro y hy
    have hy_lt : ‖y - c‖ < r := by simpa [mem_ball, dist_eq_norm] using hy
    have hcs : ⟪e, y - c⟫ ≤ ‖y - c‖ := by
      simpa [he, one_mul] using real_inner_le_norm e (y - c)
    linarith
  · rw [hasGradientAt_iff_hasFDerivAt]
    have hlin : HasFDerivAt (fun x : E ↦ ⟪e, x - c⟫) (innerSL ℝ e) c := by
      simpa [Function.comp_def] using
        (innerSL ℝ e).hasFDerivAt.comp c ((hasFDerivAt_id c).sub_const c)
    refine (hlin.const_sub r).congr_fderiv ?_
    ext v
    simp
  · simp [he, div_self hr.ne']

/-- **Sharpness / non-vacuity witness for the concave ball inequality**: on any nontrivial Hilbert
space `E`, for every center `c : E` and radius `r > 0`, there exist a unit vector `e : E` and the
concave nonnegative function `φ(x) = r - ⟪e, x - c⟫` attaining positive equality
`‖g‖ = φ c / (r - ‖c - c‖) = 1` at `x₀ = c`. -/
theorem exists_norm_eq_div_of_concaveOn_ball [Nontrivial E] (c : E) {r : ℝ} (hr : 0 < r) :
    ∃ (e : E) (φ : E → ℝ), ‖e‖ = 1 ∧ ConcaveOn ℝ (ball c r) φ ∧
      (∀ y ∈ ball c r, 0 ≤ φ y) ∧ HasGradientAt φ (-e) c ∧
      ‖-e‖ = 1 ∧ ‖-e‖ = φ c / (r - ‖c - c‖) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  set e : E := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  obtain ⟨hconc, hnonneg, -, hgrad, heq⟩ := norm_eq_div_of_affine_ball_center c hr he
  exact ⟨e, fun x ↦ r - ⟪e, x - c⟫, he, hconc, hnonneg, hgrad, by rw [norm_neg, he], heq⟩

end SharpnessWitnesses

end TauCeti
