/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.SemiConcave

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Quantitative Gradient-to-`L²` Bounds for Semiconvex Functions

Quantitative first-order growth, `C²` second-derivative criteria, two-ball oscillation estimates,
gradient-to-`L²` lower bounds, and scaling sharpness witnesses for semiconvex functions on real
inner product spaces.

## Main declarations

* `TauCeti.eq_of_forall_mem_open_paraboloid_le_of_hasGradientAt`,
  `TauCeti.le_of_isSemiConvexOn_of_hasGradientAt`,
  `TauCeti.le_of_isSemiConvexOn_of_differentiableAt`, `TauCeti.isSemiConvexOn_of_fderiv_two_ge`,
  `TauCeti.sub_le_of_isSemiConvexOn_ball_small`, `TauCeti.sub_le_of_isSemiConvexOn_ball_large`
* `TauCeti.lipschitzOnWith_ball_of_norm_fderiv_le`,
  `TauCeti.lipschitzOnWith_ball_of_norm_gradient_le`,
  `TauCeti.two_ball_abs_ge_of_isSemiConvexOn_small`,
  `TauCeti.exists_ball_abs_ge_of_isSemiConvexOn_small`,
  `TauCeti.two_ball_abs_ge_of_isSemiConvexOn_large`,
  `TauCeti.exists_ball_abs_ge_of_isSemiConvexOn_large`
* `TauCeti.semiconvexBallThreshold`, `TauCeti.semiconvexBallThreshold_def`,
  `TauCeti.semiconvexBallThreshold_pos`, `TauCeti.semiconvexBallGradConst`,
  `TauCeti.semiconvexBallGradConst_def`, `TauCeti.semiconvexBallGradConst_pos`
* `TauCeti.le_setLIntegral_sq_of_isSemiConvexOn_small`,
  `TauCeti.le_setIntegral_sq_of_isSemiConvexOn_small`,
  `TauCeti.le_setLIntegral_sq_of_isSemiConvexOn_large`,
  `TauCeti.le_setIntegral_sq_of_isSemiConvexOn_large`,
  `TauCeti.norm_grad_pow_le_mul_setIntegral_sq_of_isSemiConvexOn`,
  `TauCeti.norm_grad_pow_le_mul_setIntegral_sq_of_norm_fderiv_le`,
  `TauCeti.semiconvex_ball_gradient_sq_squeeze`,
  `TauCeti.norm_grad_pow_le_mul_setIntegral_sq_unitBall`
* `TauCeti.semiconvexCutoff`, `TauCeti.semiconvexBump`, `TauCeti.semiconvexScalingWitness`,
  `TauCeti.contDiff_semiconvexCutoff`, `TauCeti.contDiff_semiconvexBump`,
  `TauCeti.contDiff_semiconvexScalingWitness`, `TauCeti.isSemiConvexOn_semiconvexScalingWitness`,
  `TauCeti.exists_semiconvex_scaling_sharpness_witness`

## References

* Micah Warren, *A quantitative stability result for regularity of optimal transport on compact
  manifolds*, arXiv:2507.09035 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Asymptotics Filter MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal Gradient NNReal RealInnerProductSpace Topology ContDiff

namespace TauCeti

/-! ### Directional growth and `C²` second-derivative bridge for semiconvexity -/

section DirectionalGrowth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- At an interior point `x₀` of an open set `Ω` where `u` has gradient `g₀`, any lower paraboloid
slope `p` touching `u` from below on `Ω` coincides with `g₀` (without convexity of `Ω`). -/
theorem eq_of_forall_mem_open_paraboloid_le_of_hasGradientAt {Ω : Set E} {u : E → ℝ} {x₀ p g₀ : E}
    {A : ℝ} (hΩ : IsOpen Ω) (hx₀ : x₀ ∈ Ω) (hg₀ : HasGradientAt u g₀ x₀)
    (hpar : ∀ y ∈ Ω, u x₀ + ⟪p, y - x₀⟫ - (A / 2) * ‖y - x₀‖ ^ 2 ≤ u y) : p = g₀ := by
  by_contra hne
  set d := p - g₀
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hd_sq : 0 < ‖d‖ ^ 2 := sq_pos_of_pos hd_pos
  have hlim : Tendsto (fun t : ℝ ↦ x₀ + t • d) (𝓝[>] 0) (𝓝 x₀) :=
    (Continuous.tendsto' (by fun_prop) 0 x₀ (by simp)).mono_left nhdsWithin_le_nhds
  have hgrad := (hasGradientAt_iff_isLittleO.1 hg₀).bound (half_pos hd_pos)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖d‖ ^ 2 / 2 ≤ (A / 2) * t * ‖d‖ ^ 2 := by
    filter_upwards [hlim.eventually ((hΩ.eventually_mem hx₀).and hgrad),
      self_mem_nhdsWithin] with t ⟨htΩ, hg⟩ (ht : 0 < t)
    have hp := hpar (x₀ + t • d) htΩ
    rw [add_sub_cancel_left] at hp hg
    have hg2 := (abs_le.1 (Real.norm_eq_abs _ ▸ hg)).2
    simp only [norm_smul, Real.norm_of_nonneg ht.le, real_inner_smul_right, mul_pow] at hp hg2
    have hdiff : ⟪p, d⟫ - ⟪g₀, d⟫ = ‖d‖ ^ 2 := by
      rw [← inner_sub_left, real_inner_self_eq_norm_sq]
    exact le_of_mul_le_mul_left (by nlinarith) ht
  have hlim0 : Tendsto (fun t : ℝ ↦ (A / 2) * t * ‖d‖ ^ 2) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  linarith [ge_of_tendsto hlim0 hev]

/-- **Global lower paraboloid bound at a gradient point.** If `Ω ⊆ E` is open, `u` is
`A`-semiconvex on `Ω`, and `u` has gradient `g₀` at `x₀ ∈ Ω`, then
`u x₀ + ⟪g₀, y - x₀⟫ - (A / 2) * ‖y - x₀‖ ^ 2 ≤ u y` holds for every `y ∈ Ω`. -/
theorem le_of_isSemiConvexOn_of_hasGradientAt {Ω : Set E} {u : E → ℝ} {x₀ g₀ : E} {A : ℝ}
    (hΩ : IsOpen Ω) (hx₀ : x₀ ∈ Ω) (hu : IsSemiConvexOn A Ω u) (hg₀ : HasGradientAt u g₀ x₀)
    {y : E} (hy : y ∈ Ω) :
    u x₀ + ⟪g₀, y - x₀⟫ - (A / 2) * ‖y - x₀‖ ^ 2 ≤ u y := by
  obtain ⟨p, hp⟩ := isSemiConvexOn_iff_exists.1 hu x₀ hx₀
  exact eq_of_forall_mem_open_paraboloid_le_of_hasGradientAt hΩ hx₀ hg₀ hp ▸ hp y hy

/-- Variant of `le_of_isSemiConvexOn_of_hasGradientAt` phrased with `DifferentiableAt` and `∇ u`. -/
theorem le_of_isSemiConvexOn_of_differentiableAt {Ω : Set E} {u : E → ℝ} {x₀ : E} {A : ℝ}
    (hΩ : IsOpen Ω) (hx₀ : x₀ ∈ Ω) (hu : IsSemiConvexOn A Ω u) (hd : DifferentiableAt ℝ u x₀)
    {y : E} (hy : y ∈ Ω) :
    u x₀ + ⟪∇ u x₀, y - x₀⟫ - (A / 2) * ‖y - x₀‖ ^ 2 ≤ u y :=
  le_of_isSemiConvexOn_of_hasGradientAt hΩ hx₀ hu hd.hasGradientAt hy

/-- **Directional step lower bound in the small-gradient regime (`0 ≤ b < A * R`).** -/
theorem sub_le_of_isSemiConvexOn_ball_small {x₀ g₀ e : E} {u : E → ℝ} {A R b : ℝ}
    (hA : 0 < A) (hR : 0 < R) (hb0 : 0 ≤ b) (hbAR : b < A * R) (he : ‖e‖ = 1)
    (hge : b ≤ ⟪g₀, e⟫) (hu : IsSemiConvexOn A (ball x₀ R) u) (hg₀ : HasGradientAt u g₀ x₀) :
    x₀ + (b / (2 * A)) • e ∈ ball x₀ R ∧
      3 * b ^ 2 / (8 * A) ≤ u (x₀ + (b / (2 * A)) • e) - u x₀ := by
  set s : ℝ := b / (2 * A)
  have hs0 : 0 ≤ s := div_nonneg hb0 (by positivity)
  have hsR : s < R / 2 := by
    have : b / (2 * A) < (A * R) / (2 * A) := (div_lt_div_iff_of_pos_right (by positivity)).2 hbAR
    have hsimp : (A * R) / (2 * A) = R / 2 := by field_simp
    linarith
  have hmem : x₀ + s • e ∈ ball x₀ R := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0, he,
      mul_one]; linarith
  refine ⟨hmem, ?_⟩
  have hpar := le_of_isSemiConvexOn_of_hasGradientAt isOpen_ball (mem_ball_self hR) hu hg₀ hmem
  rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hs0, he,
    mul_one] at hpar
  have hstep : s * b - (A / 2) * s ^ 2 = 3 * b ^ 2 / (8 * A) := by simp only [s]; field_simp; ring
  nlinarith

/-- **Directional step lower bound in the large-gradient regime (`A * R ≤ b`).** -/
theorem sub_le_of_isSemiConvexOn_ball_large {x₀ g₀ e : E} {u : E → ℝ} {A R b : ℝ}
    (hR : 0 < R) (hbAR : A * R ≤ b) (he : ‖e‖ = 1) (hge : b ≤ ⟪g₀, e⟫)
    (hu : IsSemiConvexOn A (ball x₀ R) u) (hg₀ : HasGradientAt u g₀ x₀) :
    x₀ + (R / 2) • e ∈ ball x₀ R ∧
      3 * b * R / 8 ≤ u (x₀ + (R / 2) • e) - u x₀ := by
  have hs0 : 0 ≤ R / 2 := by positivity
  have hmem : x₀ + (R / 2) • e ∈ ball x₀ R := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0, he,
      mul_one]; linarith
  refine ⟨hmem, ?_⟩
  have hpar := le_of_isSemiConvexOn_of_hasGradientAt isOpen_ball (mem_ball_self hR) hu hg₀ hmem
  rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hs0, he,
    mul_one] at hpar
  nlinarith

end DirectionalGrowth

section HessianCriterion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`C²` second-derivative criterion for semiconvexity.** On an open convex subset `Ω` of a
finite-dimensional real inner product space `E`, if `u` is `C²` on `Ω` and
`-A * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ u) x v v` for all `x ∈ Ω` and `v : E`, then
`IsSemiConvexOn A Ω u`. -/
theorem isSemiConvexOn_of_fderiv_two_ge {Ω : Set E} {u : E → ℝ} {A : ℝ}
    (hΩc : Convex ℝ Ω) (hΩo : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hH : ∀ x ∈ Ω, ∀ v : E, -A * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ u) x v v) :
    IsSemiConvexOn A Ω u := by
  rw [isSemiConvexOn_iff_convexOn hΩo hΩc]
  set F : E → ℝ := fun x ↦ u x + (A / 2) * ‖x‖ ^ 2
  set L : (E →L[ℝ] ℝ) →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hFu_diff : ∀ x ∈ Ω, DifferentiableAt ℝ u x := fun x hx ↦
    (hu x hx).differentiableWithinAt (by norm_num) |>.differentiableAt (hΩo.mem_nhds hx)
  have hF_diff : ∀ x ∈ Ω, DifferentiableAt ℝ F x := fun x hx ↦
    (hFu_diff x hx).add
      ((hasGradientAt_mul_norm_sq_add A 0 x).differentiableAt.congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by simp))
  have hgrad_F : ∀ x ∈ Ω, ∇ F x = L (fderiv ℝ u x) + A • x := fun x hx ↦ by
    have hq : HasGradientAt (fun z : E ↦ (A / 2) * ‖z‖ ^ 2) (A • x) x := by
      simpa using hasGradientAt_mul_norm_sq_add A 0 x
    have hsum : HasGradientAt F (∇ u x + A • x) x := by
      rw [hasGradientAt_iff_hasFDerivAt, map_add]
      exact (hFu_diff x hx).hasGradientAt.hasFDerivAt.add hq.hasFDerivAt
    rw [hsum.gradient]; rfl
  have hfd_diff : ∀ x ∈ Ω, DifferentiableAt ℝ (fderiv ℝ u) x := fun x hx ↦
    ((hu x hx).contDiffAt (hΩo.mem_nhds hx) |>.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  set H : E → E →L[ℝ] E := fun x ↦
    L.comp (fderiv ℝ (fderiv ℝ u) x) + A • ContinuousLinearMap.id ℝ E
  have hHF : ∀ x ∈ Ω, HasFDerivAt (∇ F) (H x) x := fun x hx ↦
    ((L.hasFDerivAt.comp x (hfd_diff x hx).hasFDerivAt).add
      ((hasFDerivAt_id x).const_smul A)).congr_of_eventuallyEq
      (eventually_of_mem (hΩo.mem_nhds hx) hgrad_F)
  refine convexOn_of_hasFDerivAt_gradient hΩc hΩo hF_diff hHF fun x hx v ↦ ?_
  have hLv : ∀ φ : E →L[ℝ] ℝ, ⟪L φ, v⟫ = φ v := fun φ ↦ by simp [L]
  have hquad : ⟪H x v, v⟫ = fderiv ℝ (fderiv ℝ u) x v v + A * ‖v‖ ^ 2 := by
    simp only [H, _root_.add_apply, ContinuousLinearMap.comp_apply, _root_.smul_apply,
      ContinuousLinearMap.id_apply, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hLv]
  linarith [hH x hx v]

end HessianCriterion

/-! ### Two-ball oscillation and quantitative `L²` lower bounds on balls -/

section BallGradientBound

section NormedLipschitz

private lemma two_ball_abs_lower_bound {X : Type*} [PseudoMetricSpace X] {x₀ y₀ : X} {u : X → ℝ}
    {L r Δ : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ r) (hlip1 : LipschitzOnWith L.toNNReal u (ball x₀ r))
    (hlip2 : LipschitzOnWith L.toNNReal u (ball y₀ r)) (hinc : Δ ≤ u y₀ - u x₀) :
    (∀ z ∈ ball x₀ r, Δ / 2 - L * r ≤ |u z|) ∨ (∀ z ∈ ball y₀ r, Δ / 2 - L * r ≤ |u z|) := by
  have h1 : ∀ z ∈ ball x₀ r, u z ≤ u x₀ + L * r := fun z hz ↦ by
    have hd := hlip1.dist_le_mul z hz x₀ (hr.eq_or_lt.elim (fun h ↦ absurd hz (by simp [← h]))
      mem_ball_self)
    rw [Real.coe_toNNReal L hL, Real.dist_eq] at hd
    linarith [(abs_le.1 hd).2, mul_le_mul_of_nonneg_left (mem_ball.1 hz).le hL]
  have h2 : ∀ z ∈ ball y₀ r, u y₀ - L * r ≤ u z := fun z hz ↦ by
    have hd := hlip2.dist_le_mul z hz y₀ (hr.eq_or_lt.elim (fun h ↦ absurd hz (by simp [← h]))
      mem_ball_self)
    rw [Real.coe_toNNReal L hL, Real.dist_eq] at hd
    linarith [(abs_le.1 hd).1, mul_le_mul_of_nonneg_left (mem_ball.1 hz).le hL]
  rcases le_total (u x₀ + u y₀) 0 with hsum | hsum
  · exact Or.inl fun z hz ↦ (le_neg.1 (by linarith [h1 z hz])).trans (neg_le_abs (u z))
  · exact Or.inr fun z hz ↦ (by linarith [h2 z hz] : Δ / 2 - L * r ≤ u z).trans (le_abs_self (u z))

/-- Mean-value helper converting a uniform operator-norm bound `‖fderiv ℝ u x‖ ≤ L` on `ball x₀ R`
into `LipschitzOnWith L.toNNReal u (ball x₀ R)`. -/
theorem lipschitzOnWith_ball_of_norm_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ : E} {R L : ℝ} {u : E → ℝ} (hdiff : ∀ x ∈ ball x₀ R, DifferentiableAt ℝ u x)
    (hbound : ∀ x ∈ ball x₀ R, ‖fderiv ℝ u x‖ ≤ L) :
    LipschitzOnWith L.toNNReal u (ball x₀ R) :=
  (convex_ball x₀ R).lipschitzOnWith_of_nnNorm_fderiv_le hdiff fun x hx ↦
    (Real.le_toNNReal_iff_coe_le ((norm_nonneg _).trans (hbound x hx))).2 (hbound x hx)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Gradient-norm variant of `lipschitzOnWith_ball_of_norm_fderiv_le`. -/
theorem lipschitzOnWith_ball_of_norm_gradient_le {x₀ : E} {R L : ℝ} {u : E → ℝ}
    (hdiff : ∀ x ∈ ball x₀ R, DifferentiableAt ℝ u x)
    (hbound : ∀ x ∈ ball x₀ R, ‖∇ u x‖ ≤ L) :
    LipschitzOnWith L.toNNReal u (ball x₀ R) :=
  lipschitzOnWith_ball_of_norm_fderiv_le hdiff fun x hx ↦
    (norm_gradient_eq_norm_fderiv u x).symm.trans_le (hbound x hx)

/-- **Explicit two-ball oscillation lower bound in the small-gradient regime (`0 ≤ b < A * R`).**
Along a unit vector `e` with `b ≤ ⟪g₀, e⟫`, both `ball x₀ r` and
`ball (x₀ + (b / (2 * A)) • e) r` (`r = b / (10 * κ * A)`) lie in `ball x₀ R`, and on at least one
of them `7 * b ^ 2 / (80 * A) ≤ |u z|` holds everywhere. -/
theorem two_ball_abs_ge_of_isSemiConvexOn_small {x₀ g₀ e : E} {u : E → ℝ} {A R κ b : ℝ}
    (hR : 0 < R) (hA : 0 < A) (hκ : 1 ≤ κ) (hb0 : 0 ≤ b) (hbAR : b < A * R)
    (he : ‖e‖ = 1) (hge : b ≤ ⟪g₀, e⟫) (hlip : LipschitzOnWith (κ * b).toNNReal u (ball x₀ R))
    (hu : IsSemiConvexOn A (ball x₀ R) u) (hg₀ : HasGradientAt u g₀ x₀) :
    let r := b / (10 * κ * A)
    let y₀ := x₀ + (b / (2 * A)) • e
    ball x₀ r ⊆ ball x₀ R ∧ ball y₀ r ⊆ ball x₀ R ∧
      ((∀ z ∈ ball x₀ r, 7 * b ^ 2 / (80 * A) ≤ |u z|) ∨
        (∀ z ∈ ball y₀ r, 7 * b ^ 2 / (80 * A) ≤ |u z|)) := by
  set r := b / (10 * κ * A)
  set s := b / (2 * A)
  set y₀ := x₀ + s • e
  have hr0 : 0 ≤ r := by positivity
  have hs_lt : s < R / 2 := by
    have h2 : b / (2 * A) < (A * R) / (2 * A) :=
      (div_lt_div_iff_of_pos_right (by positivity)).2 hbAR
    have h3 : (A * R) / (2 * A) = R / 2 := by field_simp
    linarith
  have hr_le_s : r ≤ s := div_le_div_of_nonneg_left hb0 (by positivity) (by nlinarith)
  have hQ1 : ball x₀ r ⊆ ball x₀ R := ball_subset_ball (by linarith)
  have hQ2 : ball y₀ r ⊆ ball x₀ R := fun z hz ↦ by
    rw [mem_ball] at hz ⊢
    have hyx : dist y₀ x₀ = s := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
        he, mul_one]
    linarith [dist_triangle z y₀ x₀]
  obtain ⟨_, hstep⟩ := sub_le_of_isSemiConvexOn_ball_small hA hR hb0 hbAR he hge hu hg₀
  have hcalc : (3 * b ^ 2 / (8 * A)) / 2 - (κ * b) * r = 7 * b ^ 2 / (80 * A) := by
    have hκ0 : κ ≠ 0 := by positivity
    simp only [r]; field_simp; ring
  refine ⟨hQ1, hQ2, (two_ball_abs_lower_bound (by positivity) hr0 (hlip.mono hQ1) (hlip.mono hQ2)
    hstep).imp (fun h1 z hz ↦ hcalc ▸ h1 z hz) (fun h2 z hz ↦ hcalc ▸ h2 z hz)⟩

/-- **Existential subball oscillation lower bound in the small-gradient regime (`‖g₀‖ < A * R`).**
Works unconditionally (including `g₀ = 0` and `Module.finrank ℝ E = 0`). -/
theorem exists_ball_abs_ge_of_isSemiConvexOn_small {x₀ g₀ : E} {u : E → ℝ} {A R κ : ℝ}
    (hR : 0 < R) (hA : 0 < A) (hκ : 1 ≤ κ)
    (hlip : LipschitzOnWith (κ * ‖g₀‖).toNNReal u (ball x₀ R))
    (hu : IsSemiConvexOn A (ball x₀ R) u) (hg₀ : HasGradientAt u g₀ x₀) (hbAR : ‖g₀‖ < A * R) :
    ∃ c : E, ball c (‖g₀‖ / (10 * κ * A)) ⊆ ball x₀ R ∧
      ∀ z ∈ ball c (‖g₀‖ / (10 * κ * A)), 7 * ‖g₀‖ ^ 2 / (80 * A) ≤ |u z| := by
  rcases eq_or_ne g₀ 0 with rfl | hg0
  · exact ⟨x₀, by simp, fun _ _ ↦ by simp⟩
  have hb_pos : 0 < ‖g₀‖ := norm_pos_iff.2 hg0
  set e : E := ‖g₀‖⁻¹ • g₀
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hb_pos.le), inv_mul_cancel₀ hb_pos.ne']
  have hge : ‖g₀‖ ≤ ⟪g₀, e⟫ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; exact le_of_eq (by field_simp)
  obtain ⟨hQ1, hQ2, h1 | h2⟩ :=
    two_ball_abs_ge_of_isSemiConvexOn_small hR hA hκ hb_pos.le hbAR he hge hlip hu hg₀
  · exact ⟨x₀, hQ1, h1⟩
  · exact ⟨x₀ + (‖g₀‖ / (2 * A)) • e, hQ2, h2⟩

/-- **Explicit two-ball oscillation lower bound in the large-gradient regime (`A * R ≤ b`).**
Along a unit vector `e` with `b ≤ ⟪g₀, e⟫`, both `ball x₀ r` and `ball (x₀ + (R / 2) • e) r`
(`r = R / (10 * κ)`) lie in `ball x₀ R`, and on at least one of them `7 * b * R / 80 ≤ |u z|`. -/
theorem two_ball_abs_ge_of_isSemiConvexOn_large {x₀ g₀ e : E} {u : E → ℝ} {A R κ b : ℝ}
    (hR : 0 < R) (hA : 0 < A) (hκ : 1 ≤ κ) (hbAR : A * R ≤ b)
    (he : ‖e‖ = 1) (hge : b ≤ ⟪g₀, e⟫) (hlip : LipschitzOnWith (κ * b).toNNReal u (ball x₀ R))
    (hu : IsSemiConvexOn A (ball x₀ R) u) (hg₀ : HasGradientAt u g₀ x₀) :
    let r := R / (10 * κ)
    let y₀ := x₀ + (R / 2) • e
    ball x₀ r ⊆ ball x₀ R ∧ ball y₀ r ⊆ ball x₀ R ∧
      ((∀ z ∈ ball x₀ r, 7 * b * R / 80 ≤ |u z|) ∨
        (∀ z ∈ ball y₀ r, 7 * b * R / 80 ≤ |u z|)) := by
  have hb_pos : 0 < b := lt_of_lt_of_le (mul_pos hA hR) hbAR
  set r := R / (10 * κ)
  set y₀ := x₀ + (R / 2) • e
  have hr0 : 0 ≤ r := by positivity
  have hr_lt_R2 : r < R / 2 := by
    have h1 : R / (10 * κ) ≤ R / 10 :=
      div_le_div_of_nonneg_left hR.le (by positivity) (by linarith)
    linarith
  have hQ1 : ball x₀ r ⊆ ball x₀ R := ball_subset_ball (by linarith)
  have hQ2 : ball y₀ r ⊆ ball x₀ R := fun z hz ↦ by
    rw [mem_ball] at hz ⊢
    have hyx : dist y₀ x₀ = R / 2 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
        he, mul_one]
    linarith [dist_triangle z y₀ x₀]
  obtain ⟨_, hstep⟩ := sub_le_of_isSemiConvexOn_ball_large hR hbAR he hge hu hg₀
  have hcalc : (3 * b * R / 8) / 2 - (κ * b) * r = 7 * b * R / 80 := by
    have hκ0 : κ ≠ 0 := by positivity
    simp only [r]; field_simp; ring
  refine ⟨hQ1, hQ2, (two_ball_abs_lower_bound (by positivity) hr0 (hlip.mono hQ1) (hlip.mono hQ2)
    hstep).imp (fun h1 z hz ↦ hcalc ▸ h1 z hz) (fun h2 z hz ↦ hcalc ▸ h2 z hz)⟩

/-- **Existential subball oscillation lower bound in the large-gradient regime
(`A * R ≤ ‖g₀‖`).** -/
theorem exists_ball_abs_ge_of_isSemiConvexOn_large {x₀ g₀ : E} {u : E → ℝ} {A R κ : ℝ}
    (hR : 0 < R) (hA : 0 < A) (hκ : 1 ≤ κ)
    (hlip : LipschitzOnWith (κ * ‖g₀‖).toNNReal u (ball x₀ R))
    (hu : IsSemiConvexOn A (ball x₀ R) u) (hg₀ : HasGradientAt u g₀ x₀) (hbAR : A * R ≤ ‖g₀‖) :
    ∃ c : E, ball c (R / (10 * κ)) ⊆ ball x₀ R ∧
      ∀ z ∈ ball c (R / (10 * κ)), 7 * ‖g₀‖ * R / 80 ≤ |u z| := by
  have hb_pos : 0 < ‖g₀‖ := lt_of_lt_of_le (mul_pos hA hR) hbAR
  set e : E := ‖g₀‖⁻¹ • g₀
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hb_pos.le), inv_mul_cancel₀ hb_pos.ne']
  have hge : ‖g₀‖ ≤ ⟪g₀, e⟫ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; exact le_of_eq (by field_simp)
  obtain ⟨hQ1, hQ2, h1 | h2⟩ :=
    two_ball_abs_ge_of_isSemiConvexOn_large hR hA hκ hbAR he hge hlip hu hg₀
  · exact ⟨x₀, hQ1, h1⟩
  · exact ⟨x₀ + (R / 2) • e, hQ2, h2⟩

end NormedLipschitz

section ThresholdConstants

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Explicit `L²` threshold excluding the large-gradient regime `‖g₀‖ ≥ A * R` on `ball x₀ R`. -/
def semiconvexBallThreshold (ν : Measure E) (R A κ m₀ : ℝ) : ℝ :=
  2⁻¹ * (m₀ * ν.real (ball (0 : E) 1) * (R / (10 * κ)) ^ Module.finrank ℝ E *
    (7 * A * R ^ 2 / 80) ^ 2)

/-- Definitional unfolding of `semiconvexBallThreshold`. -/
theorem semiconvexBallThreshold_def (ν : Measure E) (R A κ m₀ : ℝ) :
    semiconvexBallThreshold ν R A κ m₀ = 2⁻¹ * (m₀ * ν.real (ball (0 : E) 1) *
      (R / (10 * κ)) ^ Module.finrank ℝ E * (7 * A * R ^ 2 / 80) ^ 2) := rfl

@[simp, grind =]
theorem semiconvexBallThreshold_zero_right (ν : Measure E) (R A κ : ℝ) :
    semiconvexBallThreshold ν R A κ 0 = 0 := by simp [semiconvexBallThreshold_def]

/-- Explicit constant bounding `‖g₀‖ ^ (n + 4)` by `C_grad * ∫_{ball x₀ R} u² dμ`. -/
def semiconvexBallGradConst (ν : Measure E) (A κ m₀ : ℝ) : ℝ :=
  (m₀ * ν.real (ball (0 : E) 1) * (10 * κ * A)⁻¹ ^ Module.finrank ℝ E * (7 / (80 * A)) ^ 2)⁻¹

/-- Definitional unfolding of `semiconvexBallGradConst`. -/
theorem semiconvexBallGradConst_def (ν : Measure E) (A κ m₀ : ℝ) :
    semiconvexBallGradConst ν A κ m₀ = (m₀ * ν.real (ball (0 : E) 1) *
      (10 * κ * A)⁻¹ ^ Module.finrank ℝ E * (7 / (80 * A)) ^ 2)⁻¹ := rfl

@[simp, grind =]
theorem semiconvexBallGradConst_zero_right (ν : Measure E) (A κ : ℝ) :
    semiconvexBallGradConst ν A κ 0 = 0 := by simp [semiconvexBallGradConst_def]

section Pos

variable [FiniteDimensional ℝ E]

private lemma measureReal_unitBall_pos (ν : Measure E) [ν.IsAddHaarMeasure] :
    0 < ν.real (ball (0 : E) 1) :=
  ENNReal.toReal_pos (isOpen_ball.measure_ne_zero ν ⟨0, mem_ball_self zero_lt_one⟩)
    measure_ball_lt_top.ne

/-- Positivity of `semiconvexBallThreshold` under `0 < R`, `0 < A`, `0 < κ`, `0 < m₀`. -/
theorem semiconvexBallThreshold_pos (ν : Measure E) [ν.IsAddHaarMeasure] {R A κ m₀ : ℝ}
    (hR : 0 < R) (hA : 0 < A) (hκ : 0 < κ) (hm₀ : 0 < m₀) :
    0 < semiconvexBallThreshold ν R A κ m₀ := by
  rw [semiconvexBallThreshold_def]; have := measureReal_unitBall_pos ν; positivity

/-- Positivity of `semiconvexBallGradConst` under `0 < A`, `0 < κ`, `0 < m₀`. -/
theorem semiconvexBallGradConst_pos (ν : Measure E) [ν.IsAddHaarMeasure] {A κ m₀ : ℝ}
    (hA : 0 < A) (hκ : 0 < κ) (hm₀ : 0 < m₀) : 0 < semiconvexBallGradConst ν A κ m₀ := by
  rw [semiconvexBallGradConst_def]; have := measureReal_unitBall_pos ν; positivity

end Pos

end ThresholdConstants

private lemma le_setIntegral_of_le_setLIntegral_sq {α : Type*} [MeasurableSpace α]
    {s : Set α} {u : α → ℝ} {μ : Measure α} {C : ℝ} (hint : IntegrableOn (fun x ↦ (u x) ^ 2) s μ)
    (h : ENNReal.ofReal C ≤ ∫⁻ x in s, ENNReal.ofReal ((u x) ^ 2) ∂μ) :
    C ≤ ∫ x in s, (u x) ^ 2 ∂μ := by
  have h0 : 0 ≤ ∫ x in s, (u x) ^ 2 ∂μ :=
    setIntegral_nonneg_of_ae_restrict (Eventually.of_forall fun x ↦ sq_nonneg (u x))
  rwa [← ENNReal.ofReal_le_ofReal_iff h0,
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x ↦ sq_nonneg (u x))]

section MeasureLowerBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma ofReal_ball_measure_mul_sq_le_setLIntegral {x₀ c : E} {R r γ m₀ : ℝ} {u : E → ℝ}
    {μ ν : Measure E} [ν.IsAddHaarMeasure] (hr : 0 < r) (hm₀ : 0 ≤ m₀) (hγ : 0 ≤ γ)
    (hQ : ball c r ⊆ ball x₀ R)
    (hμν : ∀ s, MeasurableSet s → s ⊆ ball x₀ R → ENNReal.ofReal m₀ * ν s ≤ μ s)
    (hval : ∀ z ∈ ball c r, γ ≤ |u z|) :
    ENNReal.ofReal (m₀ * ν.real (ball (0 : E) 1) * r ^ Module.finrank ℝ E * γ ^ 2) ≤
      ∫⁻ x in ball x₀ R, ENNReal.ofReal ((u x) ^ 2) ∂μ := by
  have hsq : ∀ z ∈ ball c r, ENNReal.ofReal (γ ^ 2) ≤ ENNReal.ofReal ((u z) ^ 2) := fun z hz ↦
    ENNReal.ofReal_le_ofReal (sq_abs (u z) ▸ pow_le_pow_left₀ hγ (hval z hz) 2)
  have h1 : ENNReal.ofReal (γ ^ 2) * μ (ball c r) ≤
      ∫⁻ x in ball c r, ENNReal.ofReal ((u x) ^ 2) ∂μ := by
    simpa using setLIntegral_mono' measurableSet_ball hsq
  have h2 : ∫⁻ x in ball c r, ENNReal.ofReal ((u x) ^ 2) ∂μ ≤
      ∫⁻ x in ball x₀ R, ENNReal.ofReal ((u x) ^ 2) ∂μ :=
    lintegral_mono' (Measure.restrict_mono hQ le_rfl) le_rfl
  have h3 : ENNReal.ofReal m₀ * (ENNReal.ofReal (r ^ Module.finrank ℝ E) * ν (ball (0 : E) 1)) ≤
      μ (ball c r) := by
    rw [← addHaar_ball_of_pos ν c hr]; exact hμν (ball c r) measurableSet_ball hQ
  have hν_eq : ν (ball (0 : E) 1) = ENNReal.ofReal (ν.real (ball (0 : E) 1)) :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hprod : ENNReal.ofReal (m₀ * ν.real (ball (0 : E) 1) * r ^ Module.finrank ℝ E * γ ^ 2) =
      ENNReal.ofReal (γ ^ 2) *
        (ENNReal.ofReal m₀ * (ENNReal.ofReal (r ^ Module.finrank ℝ E) * ν (ball (0 : E) 1))) := by
    rw [hν_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hm₀,
      ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  exact hprod ▸ (mul_le_mul_of_nonneg_left h3 bot_le).trans (h1.trans h2)

/-- **Unconditional `lintegral` lower bound in the small-gradient regime (`‖g₀‖ < A * R`).**
Works in every finite dimension `n = Module.finrank ℝ E ≥ 0` (including `n = 0`, where `g₀ = 0`)
and requires no integrability assumption on `u`. -/
theorem le_setLIntegral_sq_of_isSemiConvexOn_small {x₀ g₀ : E} {u : E → ℝ} {A R κ m₀ : ℝ}
    {μ : Measure E} (ν : Measure E) [ν.IsAddHaarMeasure] (hR : 0 < R) (hA : 0 < A) (hκ : 1 ≤ κ)
    (hm₀ : 0 ≤ m₀) (hμν : ∀ s, MeasurableSet s → s ⊆ ball x₀ R → ENNReal.ofReal m₀ * ν s ≤ μ s)
    (hlip : LipschitzOnWith (κ * ‖g₀‖).toNNReal u (ball x₀ R))
    (hu : IsSemiConvexOn A (ball x₀ R) u) (hg₀ : HasGradientAt u g₀ x₀) (hbAR : ‖g₀‖ < A * R) :
    ENNReal.ofReal (m₀ * ν.real (ball (0 : E) 1) * (10 * κ * A)⁻¹ ^ Module.finrank ℝ E *
        (7 / (80 * A)) ^ 2 * ‖g₀‖ ^ (Module.finrank ℝ E + 4)) ≤
      ∫⁻ x in ball x₀ R, ENNReal.ofReal ((u x) ^ 2) ∂μ := by
  rcases eq_or_ne g₀ 0 with rfl | hg0
  · simp
  have hb_pos : 0 < ‖g₀‖ := norm_pos_iff.2 hg0
  obtain ⟨c, hQ, hval⟩ := exists_ball_abs_ge_of_isSemiConvexOn_small hR hA hκ hlip hu hg₀ hbAR
  refine le_trans (le_of_eq ?_)
    (ofReal_ball_measure_mul_sq_le_setLIntegral (by positivity) hm₀ (by positivity) hQ hμν hval)
  congr 1; rw [div_eq_mul_inv ‖g₀‖ (10 * κ * A), mul_pow, pow_add]; ring

/-- **Bochner `L²` lower bound in the small-gradient regime (`‖g₀‖ < A * R`).** -/
theorem le_setIntegral_sq_of_isSemiConvexOn_small {x₀ g₀ : E} {u : E → ℝ} {A R κ m₀ : ℝ}
    {μ : Measure E} (ν : Measure E) [ν.IsAddHaarMeasure] (hR : 0 < R) (hA : 0 < A) (hκ : 1 ≤ κ)
    (hm₀ : 0 ≤ m₀) (hμν : ∀ s, MeasurableSet s → s ⊆ ball x₀ R → ENNReal.ofReal m₀ * ν s ≤ μ s)
    (hlip : LipschitzOnWith (κ * ‖g₀‖).toNNReal u (ball x₀ R))
    (hu : IsSemiConvexOn A (ball x₀ R) u) (hg₀ : HasGradientAt u g₀ x₀)
    (hint : IntegrableOn (fun x ↦ (u x) ^ 2) (ball x₀ R) μ) (hbAR : ‖g₀‖ < A * R) :
    m₀ * ν.real (ball (0 : E) 1) * (10 * κ * A)⁻¹ ^ Module.finrank ℝ E *
        (7 / (80 * A)) ^ 2 * ‖g₀‖ ^ (Module.finrank ℝ E + 4) ≤
      ∫ x in ball x₀ R, (u x) ^ 2 ∂μ :=
  le_setIntegral_of_le_setLIntegral_sq hint
    (le_setLIntegral_sq_of_isSemiConvexOn_small ν hR hA hκ hm₀ hμν hlip hu hg₀ hbAR)

/-- **Unconditional `lintegral` lower bound in the large-gradient regime (`A * R ≤ ‖g₀‖`).** -/
theorem le_setLIntegral_sq_of_isSemiConvexOn_large {x₀ g₀ : E} {u : E → ℝ} {A R κ m₀ : ℝ}
    {μ : Measure E} (ν : Measure E) [ν.IsAddHaarMeasure] (hR : 0 < R) (hA : 0 < A) (hκ : 1 ≤ κ)
    (hm₀ : 0 ≤ m₀) (hμν : ∀ s, MeasurableSet s → s ⊆ ball x₀ R → ENNReal.ofReal m₀ * ν s ≤ μ s)
    (hlip : LipschitzOnWith (κ * ‖g₀‖).toNNReal u (ball x₀ R))
    (hu : IsSemiConvexOn A (ball x₀ R) u) (hg₀ : HasGradientAt u g₀ x₀) (hbAR : A * R ≤ ‖g₀‖) :
    ENNReal.ofReal (m₀ * ν.real (ball (0 : E) 1) * (R / (10 * κ)) ^ Module.finrank ℝ E *
        (7 * ‖g₀‖ * R / 80) ^ 2) ≤
      ∫⁻ x in ball x₀ R, ENNReal.ofReal ((u x) ^ 2) ∂μ := by
  obtain ⟨c, hQ, hval⟩ := exists_ball_abs_ge_of_isSemiConvexOn_large hR hA hκ hlip hu hg₀ hbAR
  exact ofReal_ball_measure_mul_sq_le_setLIntegral (by positivity) hm₀ (by positivity) hQ hμν hval

/-- **Bochner `L²` lower bound in the large-gradient regime (`A * R ≤ ‖g₀‖`).** -/
theorem le_setIntegral_sq_of_isSemiConvexOn_large {x₀ g₀ : E} {u : E → ℝ} {A R κ m₀ : ℝ}
    {μ : Measure E} (ν : Measure E) [ν.IsAddHaarMeasure] (hR : 0 < R) (hA : 0 < A) (hκ : 1 ≤ κ)
    (hm₀ : 0 ≤ m₀) (hμν : ∀ s, MeasurableSet s → s ⊆ ball x₀ R → ENNReal.ofReal m₀ * ν s ≤ μ s)
    (hlip : LipschitzOnWith (κ * ‖g₀‖).toNNReal u (ball x₀ R))
    (hu : IsSemiConvexOn A (ball x₀ R) u) (hg₀ : HasGradientAt u g₀ x₀)
    (hint : IntegrableOn (fun x ↦ (u x) ^ 2) (ball x₀ R) μ) (hbAR : A * R ≤ ‖g₀‖) :
    m₀ * ν.real (ball (0 : E) 1) * (R / (10 * κ)) ^ Module.finrank ℝ E *
        (7 * A * R ^ 2 / 80) ^ 2 ≤
      m₀ * ν.real (ball (0 : E) 1) * (R / (10 * κ)) ^ Module.finrank ℝ E *
        (7 * ‖g₀‖ * R / 80) ^ 2 ∧
      m₀ * ν.real (ball (0 : E) 1) * (R / (10 * κ)) ^ Module.finrank ℝ E *
        (7 * ‖g₀‖ * R / 80) ^ 2 ≤ ∫ x in ball x₀ R, (u x) ^ 2 ∂μ := by
  refine ⟨?_, le_setIntegral_of_le_setLIntegral_sq hint
    (le_setLIntegral_sq_of_isSemiConvexOn_large ν hR hA hκ hm₀ hμν hlip hu hg₀ hbAR)⟩
  have hprod : 7 * A * R ^ 2 / 80 ≤ 7 * ‖g₀‖ * R / 80 := by
    linarith [mul_le_mul_of_nonneg_right hbAR hR.le]
  gcongr

/-- **Combined Semiconvex Gradient Squeeze Theorem (explicit constants).**
If `∫_{ball x₀ R} u² dμ ≤ semiconvexBallThreshold ν R A κ m₀`, then automatically `‖g₀‖ < A * R`
and `‖g₀‖ ^ (Module.finrank ℝ E + 4) ≤ semiconvexBallGradConst ν A κ m₀ * ∫_{ball x₀ R} u² dμ`. -/
theorem norm_grad_pow_le_mul_setIntegral_sq_of_isSemiConvexOn {x₀ g₀ : E} {u : E → ℝ}
    {A R κ m₀ : ℝ} {μ : Measure E} (ν : Measure E) [ν.IsAddHaarMeasure]
    (hR : 0 < R) (hA : 0 < A) (hκ : 1 ≤ κ) (hm₀ : 0 < m₀)
    (hμν : ∀ s, MeasurableSet s → s ⊆ ball x₀ R → ENNReal.ofReal m₀ * ν s ≤ μ s)
    (hlip : LipschitzOnWith (κ * ‖g₀‖).toNNReal u (ball x₀ R))
    (hu : IsSemiConvexOn A (ball x₀ R) u) (hg₀ : HasGradientAt u g₀ x₀)
    (hint : IntegrableOn (fun x ↦ (u x) ^ 2) (ball x₀ R) μ)
    (hsmall : ∫ x in ball x₀ R, (u x) ^ 2 ∂μ ≤ semiconvexBallThreshold ν R A κ m₀) :
    ‖g₀‖ < A * R ∧ ‖g₀‖ ^ (Module.finrank ℝ E + 4) ≤
      semiconvexBallGradConst ν A κ m₀ * ∫ x in ball x₀ R, (u x) ^ 2 ∂μ := by
  have hκ_pos : 0 < κ := by positivity
  have hbAR : ‖g₀‖ < A * R := by
    by_contra hge
    obtain ⟨hl1, hl2⟩ := le_setIntegral_sq_of_isSemiConvexOn_large ν hR hA hκ hm₀.le hμν hlip hu
      hg₀ hint (le_of_not_gt hge)
    have hpos := semiconvexBallThreshold_pos ν hR hA hκ_pos hm₀
    rw [semiconvexBallThreshold_def] at hpos hsmall; linarith
  refine ⟨hbAR, ?_⟩
  have hlow := le_setIntegral_sq_of_isSemiConvexOn_small ν hR hA hκ hm₀.le hμν hlip hu hg₀ hint hbAR
  have hC_pos : 0 < m₀ * ν.real (ball (0 : E) 1) * (10 * κ * A)⁻¹ ^ Module.finrank ℝ E *
      (7 / (80 * A)) ^ 2 := by have := measureReal_unitBall_pos ν; positivity
  rw [semiconvexBallGradConst_def]; exact (le_inv_mul_iff₀ hC_pos).2 (by linarith)

/-- Differentiable `fderiv`-norm wrapper for
`norm_grad_pow_le_mul_setIntegral_sq_of_isSemiConvexOn`. -/
theorem norm_grad_pow_le_mul_setIntegral_sq_of_norm_fderiv_le {x₀ g₀ : E} {u : E → ℝ}
    {A R κ m₀ : ℝ} {μ : Measure E} (ν : Measure E) [ν.IsAddHaarMeasure]
    (hR : 0 < R) (hA : 0 < A) (hκ : 1 ≤ κ) (hm₀ : 0 < m₀)
    (hμν : ∀ s, MeasurableSet s → s ⊆ ball x₀ R → ENNReal.ofReal m₀ * ν s ≤ μ s)
    (hdiff : ∀ x ∈ ball x₀ R, DifferentiableAt ℝ u x)
    (hfderiv : ∀ x ∈ ball x₀ R, ‖fderiv ℝ u x‖ ≤ κ * ‖g₀‖)
    (hu : IsSemiConvexOn A (ball x₀ R) u) (hg₀ : HasGradientAt u g₀ x₀)
    (hint : IntegrableOn (fun x ↦ (u x) ^ 2) (ball x₀ R) μ)
    (hsmall : ∫ x in ball x₀ R, (u x) ^ 2 ∂μ ≤ semiconvexBallThreshold ν R A κ m₀) :
    ‖g₀‖ < A * R ∧
      ‖g₀‖ ^ (Module.finrank ℝ E + 4) ≤
        semiconvexBallGradConst ν A κ m₀ * ∫ x in ball x₀ R, (u x) ^ 2 ∂μ :=
  norm_grad_pow_le_mul_setIntegral_sq_of_isSemiConvexOn ν hR hA hκ hm₀ hμν
    (lipschitzOnWith_ball_of_norm_fderiv_le hdiff hfderiv) hu hg₀ hint hsmall

/-- **Combined Semiconvex Gradient Squeeze Theorem (existential constants form).** -/
theorem semiconvex_ball_gradient_sq_squeeze (ν : Measure E) [ν.IsAddHaarMeasure]
    {R A κ m₀ : ℝ} (hR : 0 < R) (hA : 0 < A) (hκ : 1 ≤ κ) (hm₀ : 0 < m₀) :
    ∃ c_thresh > 0, ∃ C_grad > 0,
      ∀ {x₀ g₀ : E} {u : E → ℝ} {μ : Measure E},
        (∀ s, MeasurableSet s → s ⊆ ball x₀ R → ENNReal.ofReal m₀ * ν s ≤ μ s) →
        LipschitzOnWith (κ * ‖g₀‖).toNNReal u (ball x₀ R) →
        IsSemiConvexOn A (ball x₀ R) u → HasGradientAt u g₀ x₀ →
        IntegrableOn (fun x ↦ (u x) ^ 2) (ball x₀ R) μ →
        ∫ x in ball x₀ R, (u x) ^ 2 ∂μ ≤ c_thresh →
        ‖g₀‖ < A * R ∧
          ‖g₀‖ ^ (Module.finrank ℝ E + 4) ≤ C_grad * ∫ x in ball x₀ R, (u x) ^ 2 ∂μ :=
  ⟨semiconvexBallThreshold ν R A κ m₀, semiconvexBallThreshold_pos ν hR hA (by positivity) hm₀,
    semiconvexBallGradConst ν A κ m₀, semiconvexBallGradConst_pos ν hA (by positivity) hm₀,
    fun hμν hlip hu hg₀ hint hsmall ↦
      norm_grad_pow_le_mul_setIntegral_sq_of_isSemiConvexOn ν hR hA hκ hm₀ hμν hlip hu hg₀ hint
        hsmall⟩

/-- **Unit-ball normal-coordinate specialization (`R = 1`, `κ = 11 / 10`).** -/
theorem norm_grad_pow_le_mul_setIntegral_sq_unitBall {x₀ g₀ : E} {u : E → ℝ}
    {A m₀ : ℝ} {μ : Measure E} (ν : Measure E) [ν.IsAddHaarMeasure] (hA : 0 < A) (hm₀ : 0 < m₀)
    (hμν : ∀ s, MeasurableSet s → s ⊆ ball x₀ 1 → ENNReal.ofReal m₀ * ν s ≤ μ s)
    (hlip : LipschitzOnWith ((11 / 10 : ℝ) * ‖g₀‖).toNNReal u (ball x₀ 1))
    (hu : IsSemiConvexOn A (ball x₀ 1) u) (hg₀ : HasGradientAt u g₀ x₀)
    (hint : IntegrableOn (fun x ↦ (u x) ^ 2) (ball x₀ 1) μ)
    (hsmall : ∫ x in ball x₀ 1, (u x) ^ 2 ∂μ ≤ semiconvexBallThreshold ν 1 A (11 / 10) m₀) :
    ‖g₀‖ < A ∧
      ‖g₀‖ ^ (Module.finrank ℝ E + 4) ≤
        semiconvexBallGradConst ν A (11 / 10) m₀ * ∫ x in ball x₀ 1, (u x) ^ 2 ∂μ := by
  simpa only [mul_one] using norm_grad_pow_le_mul_setIntegral_sq_of_isSemiConvexOn ν zero_lt_one hA
    (by norm_num) hm₀ hμν hlip hu hg₀ hint hsmall

end MeasureLowerBounds

end BallGradientBound

/-! ### Explicit `C²` bump scaling family and sharpness of the exponent `n + 4` -/

section ScalingWitness

/-- Cubic cutoff `χ(t) = (max 0 (1 - t)) ^ 3` on `ℝ`, globally `C²` and vanishing for `t ≥ 1`. -/
def semiconvexCutoff (t : ℝ) : ℝ := (max 0 (1 - t)) ^ 3

/-- Definitional unfolding of `semiconvexCutoff`. -/
theorem semiconvexCutoff_def (t : ℝ) : semiconvexCutoff t = (max 0 (1 - t)) ^ 3 := rfl

@[simp, grind =]
theorem semiconvexCutoff_zero : semiconvexCutoff 0 = 1 := by simp [semiconvexCutoff_def]

theorem semiconvexCutoff_of_le_one {t : ℝ} (ht : t ≤ 1) : semiconvexCutoff t = (1 - t) ^ 3 := by
  rw [semiconvexCutoff_def, max_eq_right (sub_nonneg.2 ht)]

theorem semiconvexCutoff_of_one_le {t : ℝ} (ht : 1 ≤ t) : semiconvexCutoff t = 0 := by
  rw [semiconvexCutoff_def, max_eq_left (sub_nonpos.2 ht), zero_pow (by norm_num)]

private def semiconvexCutoffDeriv1 (t : ℝ) : ℝ := -3 * (max 0 (1 - t)) ^ 2

private def semiconvexCutoffDeriv2 (t : ℝ) : ℝ := 6 * max 0 (1 - t)

private lemma hasDerivAt_one_sub_cube (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 3) (-3 * (1 - t) ^ 2) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
  exact (h1.pow 3).congr_deriv (by push_cast; ring)

private lemma hasDerivAt_neg_three_one_sub_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -3 * (1 - s) ^ 2) (6 * (1 - t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
  exact ((h1.pow 2).const_mul (-3)).congr_deriv (by push_cast; ring)

private lemma hasDerivAt_piecewise_one {f p f' g : ℝ → ℝ}
    (hp : ∀ t, HasDerivAt p (f' t) t) (h1 : f' 1 = 0)
    (hle : ∀ {s}, s ≤ 1 → f s = p s) (hge : ∀ {s}, 1 ≤ s → f s = 0)
    (hgl : ∀ {s}, s ≤ 1 → g s = f' s) (hgr : ∀ {s}, 1 ≤ s → g s = 0) (t : ℝ) :
    HasDerivAt f (g t) t := by
  rcases lt_trichotomy t 1 with hlt | rfl | hgt
  · rw [hgl hlt.le]
    exact (hp t).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun _ hs ↦ hle (mem_Iio.1 hs).le)
  · rw [hgr le_rfl, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (1 : ℝ))]
    have hL : HasDerivWithinAt f 0 (Iic 1) 1 :=
      (h1 ▸ (hp 1).hasDerivWithinAt).congr (fun _ hs ↦ hle hs) (hle le_rfl)
    have hR : HasDerivWithinAt f 0 (Ici 1) 1 :=
      (hasDerivAt_const (1 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr (fun _ hs ↦ hge hs) (hge le_rfl)
    exact hL.union hR
  · rw [hgr hgt.le]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun _ hs ↦ hge (mem_Ioi.1 hs).le)

private lemma hasDerivAt_semiconvexCutoff (t : ℝ) :
    HasDerivAt semiconvexCutoff (semiconvexCutoffDeriv1 t) t :=
  hasDerivAt_piecewise_one hasDerivAt_one_sub_cube (by ring)
    semiconvexCutoff_of_le_one semiconvexCutoff_of_one_le
    (fun hs ↦ by simp [semiconvexCutoffDeriv1, max_eq_right (sub_nonneg.2 hs)])
    (fun hs ↦ by simp [semiconvexCutoffDeriv1, max_eq_left (sub_nonpos.2 hs)]) t

private lemma hasDerivAt_semiconvexCutoffDeriv1 (t : ℝ) :
    HasDerivAt semiconvexCutoffDeriv1 (semiconvexCutoffDeriv2 t) t :=
  hasDerivAt_piecewise_one hasDerivAt_neg_three_one_sub_sq (by ring)
    (fun hs ↦ by simp [semiconvexCutoffDeriv1, max_eq_right (sub_nonneg.2 hs)])
    (fun hs ↦ by simp [semiconvexCutoffDeriv1, max_eq_left (sub_nonpos.2 hs)])
    (fun hs ↦ by simp [semiconvexCutoffDeriv2, max_eq_right (sub_nonneg.2 hs)])
    (fun hs ↦ by simp [semiconvexCutoffDeriv2, max_eq_left (sub_nonpos.2 hs)]) t

/-- The cubic cutoff `semiconvexCutoff` is globally `C²` on `ℝ`. -/
theorem contDiff_semiconvexCutoff : ContDiff ℝ 2 semiconvexCutoff := by
  have hd1 : deriv semiconvexCutoff = semiconvexCutoffDeriv1 :=
    funext fun t ↦ (hasDerivAt_semiconvexCutoff t).deriv
  have hd2 : deriv semiconvexCutoffDeriv1 = semiconvexCutoffDeriv2 :=
    funext fun t ↦ (hasDerivAt_semiconvexCutoffDeriv1 t).deriv
  have hc1 : ContDiff ℝ 1 semiconvexCutoffDeriv1 := by
    rw [contDiff_one_iff_deriv, hd2]
    exact ⟨fun t ↦ (hasDerivAt_semiconvexCutoffDeriv1 t).differentiableAt,
      by unfold semiconvexCutoffDeriv2; fun_prop⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv, hd1]
  exact ⟨fun t ↦ (hasDerivAt_semiconvexCutoff t).differentiableAt, by simp, hc1⟩

section BumpAndScaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Explicit compactly supported `C²` directional bump `φ_e(y) = (max 0 (1 - ‖y‖²))³ * ⟪e, y⟫`
supported in `ball 0 1`. -/
def semiconvexBump (e y : E) : ℝ := semiconvexCutoff (‖y‖ ^ 2) * ⟪e, y⟫

/-- Definitional unfolding of `semiconvexBump`. -/
theorem semiconvexBump_def (e y : E) :
    semiconvexBump e y = semiconvexCutoff (‖y‖ ^ 2) * ⟪e, y⟫ := rfl

@[simp, grind =]
theorem semiconvexBump_zero (e : E) : semiconvexBump e 0 = 0 := by simp [semiconvexBump_def]

@[simp, grind =]
theorem semiconvexBump_zero_left (y : E) : semiconvexBump 0 y = 0 := by simp [semiconvexBump_def]

theorem semiconvexBump_eq_zero_of_one_le_norm {e y : E} (hy : 1 ≤ ‖y‖) :
    semiconvexBump e y = 0 := by
  rw [semiconvexBump_def, semiconvexCutoff_of_one_le (by nlinarith), zero_mul]

/-- The directional bump `semiconvexBump e` is globally `C²` on `E`. -/
theorem contDiff_semiconvexBump (e : E) : ContDiff ℝ 2 (semiconvexBump e) :=
  (contDiff_semiconvexCutoff.comp ((contDiff_id.norm_sq ℝ).of_le le_top)).mul
    ((innerSL ℝ e).contDiff.of_le le_top)

/-- Rescaled witness family `u_{e, A, b}(x) = (b ^ 2 / A) * φ_e((A / b) • x)` achieving the sharp
`b ^ (n + 4)` scaling between `‖∇ u 0‖` and `∫ u²`. -/
def semiconvexScalingWitness (e : E) (A b : ℝ) (x : E) : ℝ :=
  (b ^ 2 / A) * semiconvexBump e ((A / b) • x)

/-- Definitional unfolding of `semiconvexScalingWitness`. -/
theorem semiconvexScalingWitness_def (e : E) (A b : ℝ) (x : E) :
    semiconvexScalingWitness e A b x = (b ^ 2 / A) * semiconvexBump e ((A / b) • x) := rfl

@[simp, grind =]
theorem semiconvexScalingWitness_zero (e : E) (A b : ℝ) :
    semiconvexScalingWitness e A b 0 = 0 := by simp [semiconvexScalingWitness_def]

/-- Global `C²` regularity of `semiconvexScalingWitness e A b`. -/
theorem contDiff_semiconvexScalingWitness (e : E) (A b : ℝ) :
    ContDiff ℝ 2 (semiconvexScalingWitness e A b) :=
  contDiff_const.mul ((contDiff_semiconvexBump e).comp (contDiff_const.smul contDiff_id))

theorem semiconvexScalingWitness_eq_zero_of_le_norm {e : E} {A b : ℝ} {x : E}
    (hA : 0 < A) (hb : 0 < b) (hx : b / A ≤ ‖x‖) :
    semiconvexScalingWitness e A b x = 0 := by
  have hnorm : 1 ≤ ‖(A / b) • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, one_le_div hb]
    linarith [(div_le_iff₀ hA).1 hx]
  rw [semiconvexScalingWitness_def, semiconvexBump_eq_zero_of_one_le_norm hnorm, mul_zero]

private lemma pow_three_one_sub_sq_le_one (r : ℝ) (hr : r ^ 2 ≤ 1) : (1 - r ^ 2) ^ 3 ≤ 1 :=
  pow_le_one₀ (sub_nonneg.2 hr) (by linarith [sq_nonneg r])

private lemma abs_inner_le_of_le_one {u : E} (hu : ‖u‖ ≤ 1) (v : E) : |⟪u, v⟫| ≤ ‖v‖ :=
  (abs_real_inner_le_norm u v).trans
    ((mul_le_mul_of_nonneg_right hu (norm_nonneg v)).trans_eq (one_mul _))

private lemma abs_semiconvexBump_le {e : E} (he : ‖e‖ ≤ 1) (y : E) :
    |semiconvexBump e y| ≤ 1 := by
  rcases le_total 1 ‖y‖ with hy | hy
  · rw [semiconvexBump_eq_zero_of_one_le_norm hy, abs_zero]; exact zero_le_one
  have hy_sq : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
  have hprof : |semiconvexCutoff (‖y‖ ^ 2)| ≤ 1 := by
    rw [semiconvexCutoff_of_le_one hy_sq, abs_of_nonneg (by positivity)]
    exact pow_three_one_sub_sq_le_one ‖y‖ hy_sq
  rw [semiconvexBump_def, abs_mul]
  exact (mul_le_mul hprof ((abs_inner_le_of_le_one he y).trans hy) (abs_nonneg _)
    zero_le_one).trans_eq (one_mul 1)

private lemma hasFDerivAt_norm_sq_two (y : E) :
    HasFDerivAt (fun z : E ↦ ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y :=
  (hasFDerivAt_id y).norm_sq.congr_fderiv (by ext v; simp [nsmul_eq_mul])

private def semiconvexBumpDerivMap (e y : E) : E →L[ℝ] ℝ :=
  (semiconvexCutoffDeriv1 (‖y‖ ^ 2) * (2 * ⟪e, y⟫)) • innerSL ℝ y +
    semiconvexCutoff (‖y‖ ^ 2) • innerSL ℝ e

private lemma hasFDerivAt_semiconvexBump (e y : E) :
    HasFDerivAt (semiconvexBump e) (semiconvexBumpDerivMap e y) y := by
  have h1 := (hasDerivAt_semiconvexCutoff (‖y‖ ^ 2)).hasFDerivAt.comp y (hasFDerivAt_norm_sq_two y)
  refine (h1.mul (innerSL ℝ e).hasFDerivAt).congr_fderiv ?_
  ext v
  simp only [semiconvexBumpDerivMap, _root_.add_apply, _root_.smul_apply, Function.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    innerSL_apply_apply, smul_eq_mul]; ring

private lemma abs_semiconvexCutoffDeriv1_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |semiconvexCutoffDeriv1 t| ≤ 3 := by
  simp only [semiconvexCutoffDeriv1, max_eq_right (sub_nonneg.2 ht1), abs_mul]
  have hsq : |(1 - t) ^ 2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
  norm_num at *; linarith

private lemma norm_fderiv_semiconvexBump_le {e : E} (he : ‖e‖ ≤ 1) (y : E) :
    ‖fderiv ℝ (semiconvexBump e) y‖ ≤ 7 := by
  rw [(hasFDerivAt_semiconvexBump e y).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [semiconvexBumpDerivMap, _root_.add_apply, _root_.smul_apply, innerSL_apply_apply,
    smul_eq_mul, Real.norm_eq_abs]
  rcases lt_or_ge (‖y‖ ^ 2) 1 with hy | hy
  · have hy1 : ‖y‖ ≤ 1 := by nlinarith [norm_nonneg y]
    have hd1 := abs_semiconvexCutoffDeriv1_le (sq_nonneg ‖y‖) hy.le
    have hp0 : |semiconvexCutoff (‖y‖ ^ 2)| ≤ 1 := by
      rw [semiconvexCutoff_of_le_one hy.le, abs_of_nonneg (by positivity)]
      exact pow_three_one_sub_sq_le_one ‖y‖ hy.le
    have hey : |⟪e, y⟫| ≤ 1 := (abs_inner_le_of_le_one he y).trans hy1
    have ht1 : |semiconvexCutoffDeriv1 (‖y‖ ^ 2) * (2 * ⟪e, y⟫) * ⟪y, v⟫| ≤ 6 * ‖v‖ := by
      have habs : |semiconvexCutoffDeriv1 (‖y‖ ^ 2) * (2 * ⟪e, y⟫) * ⟪y, v⟫| =
          (|semiconvexCutoffDeriv1 (‖y‖ ^ 2)| * (2 * |⟪e, y⟫|)) * |⟪y, v⟫| := by
        simp only [abs_mul]; norm_num
      have h2 : 2 * |⟪e, y⟫| ≤ 2 := by linarith
      have h6 : |semiconvexCutoffDeriv1 (‖y‖ ^ 2)| * (2 * |⟪e, y⟫|) ≤ 6 := by
        linarith [mul_le_mul hd1 h2 (by positivity) (by positivity)]
      exact habs ▸ mul_le_mul h6 (abs_inner_le_of_le_one hy1 v) (abs_nonneg _) (by positivity)
    have ht2 : |semiconvexCutoff (‖y‖ ^ 2) * ⟪e, v⟫| ≤ 1 * ‖v‖ := by
      rw [abs_mul]
      exact mul_le_mul hp0 (abs_inner_le_of_le_one he v) (abs_nonneg _) zero_le_one
    linarith [abs_add_le (semiconvexCutoffDeriv1 (‖y‖ ^ 2) * (2 * ⟪e, y⟫) * ⟪y, v⟫)
      (semiconvexCutoff (‖y‖ ^ 2) * ⟪e, v⟫)]
  · have hd1 : semiconvexCutoffDeriv1 (‖y‖ ^ 2) = 0 := by
      simp [semiconvexCutoffDeriv1, max_eq_left (sub_nonpos.2 hy)]
    simp only [hd1, semiconvexCutoff_of_one_le hy, zero_mul, add_zero, abs_zero]; positivity

private def innerBilinCLM : E →L[ℝ] E →L[ℝ] ℝ :=
  { toLinearMap := (innerSL ℝ (E := E)).toLinearMap, cont := (innerSL ℝ (E := E)).continuous }

private lemma innerBilinCLM_apply (y v : E) : innerBilinCLM y v = ⟪y, v⟫ := rfl

private def semiconvexBumpHessianMap (e y : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (4 * semiconvexCutoffDeriv2 (‖y‖ ^ 2) * ⟪e, y⟫) • (innerSL ℝ y).smulRight (innerSL ℝ y) +
    (2 * semiconvexCutoffDeriv1 (‖y‖ ^ 2)) •
      ((innerSL ℝ e).smulRight (innerSL ℝ y) + (innerSL ℝ y).smulRight (innerSL ℝ e) +
        ⟪e, y⟫ • innerBilinCLM)

private lemma hasFDerivAt_semiconvexBumpDerivMap (e y : E) :
    HasFDerivAt (semiconvexBumpDerivMap e) (semiconvexBumpHessianMap e y) y := by
  have hnsq := hasFDerivAt_norm_sq_two y
  have hd1 := (hasDerivAt_semiconvexCutoffDeriv1 (‖y‖ ^ 2)).hasFDerivAt.comp y hnsq
  have hp0 := (hasDerivAt_semiconvexCutoff (‖y‖ ^ 2)).hasFDerivAt.comp y hnsq
  have hpart1 := (hd1.mul ((innerSL ℝ e).hasFDerivAt.const_mul 2)).smul innerBilinCLM.hasFDerivAt
  refine (hpart1.add (hp0.smul_const (innerSL ℝ e))).congr_fderiv ?_
  ext v w
  simp only [semiconvexBumpHessianMap, _root_.add_apply, _root_.smul_apply, Pi.mul_apply,
    Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, innerBilinCLM_apply, smul_eq_mul]
  ring

private lemma abs_fderiv_two_semiconvexBump_le {e : E} (he : ‖e‖ ≤ 1) (y v : E) :
    |fderiv ℝ (fderiv ℝ (semiconvexBump e)) y v v| ≤ 42 * ‖v‖ ^ 2 := by
  have hfd1 : fderiv ℝ (semiconvexBump e) = semiconvexBumpDerivMap e :=
    funext fun z ↦ (hasFDerivAt_semiconvexBump e z).fderiv
  rw [hfd1, (hasFDerivAt_semiconvexBumpDerivMap e y).fderiv]
  simp only [semiconvexBumpHessianMap, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, innerBilinCLM_apply, smul_eq_mul]
  rcases lt_or_ge (‖y‖ ^ 2) 1 with hy | hy
  · have hy1 : ‖y‖ ≤ 1 := by nlinarith [norm_nonneg y]
    have hd2 : |semiconvexCutoffDeriv2 (‖y‖ ^ 2)| ≤ 6 := by
      simp only [semiconvexCutoffDeriv2, max_eq_right (sub_nonneg.2 hy.le), abs_mul]
      have h1 : |1 - ‖y‖ ^ 2| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.2 hy.le)]; linarith [sq_nonneg ‖y‖]
      norm_num at *; linarith
    have hd1 := abs_semiconvexCutoffDeriv1_le (sq_nonneg ‖y‖) hy.le
    have hey : |⟪e, y⟫| ≤ 1 := (abs_inner_le_of_le_one he y).trans hy1
    have hyv := abs_inner_le_of_le_one hy1 v
    have hev := abs_inner_le_of_le_one he v
    have hyvv : ⟪y, v⟫ * ⟪y, v⟫ ≤ ‖v‖ ^ 2 := by
      have hsq : |⟪y, v⟫| ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hyv 2
      rwa [sq_abs, sq] at hsq
    have ht1 : |4 * semiconvexCutoffDeriv2 (‖y‖ ^ 2) * ⟪e, y⟫ * (⟪y, v⟫ * ⟪y, v⟫)| ≤
        24 * ‖v‖ ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_nonneg (mul_self_nonneg ⟪y, v⟫)]
      have h24 : 4 * |semiconvexCutoffDeriv2 (‖y‖ ^ 2)| * |⟪e, y⟫| ≤ 24 := by
        linarith [mul_le_mul (show 4 * |semiconvexCutoffDeriv2 (‖y‖ ^ 2)| ≤ 24 by linarith) hey
          (abs_nonneg _) (by positivity)]
      exact mul_le_mul h24 hyvv (mul_self_nonneg _) (by positivity)
    have hp : |⟪e, v⟫ * ⟪y, v⟫| ≤ ‖v‖ ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul hev hyv (abs_nonneg _) (norm_nonneg v)
    have hvsq : |⟪e, y⟫ * ⟪v, v⟫| ≤ ‖v‖ ^ 2 := by
      rw [real_inner_self_eq_norm_sq, abs_mul, abs_of_nonneg (sq_nonneg ‖v‖)]
      exact (mul_le_mul_of_nonneg_right hey (sq_nonneg ‖v‖)).trans_eq (one_mul _)
    have hsum : |⟪e, v⟫ * ⟪y, v⟫ + ⟪y, v⟫ * ⟪e, v⟫ + ⟪e, y⟫ * ⟪v, v⟫| ≤ 3 * ‖v‖ ^ 2 := by
      linarith [abs_add_three (⟪e, v⟫ * ⟪y, v⟫) (⟪y, v⟫ * ⟪e, v⟫) (⟪e, y⟫ * ⟪v, v⟫),
        (mul_comm ⟪y, v⟫ ⟪e, v⟫ ▸ hp : |⟪y, v⟫ * ⟪e, v⟫| ≤ ‖v‖ ^ 2)]
    have ht2 : |2 * semiconvexCutoffDeriv1 (‖y‖ ^ 2) *
        (⟪e, v⟫ * ⟪y, v⟫ + ⟪y, v⟫ * ⟪e, v⟫ + ⟪e, y⟫ * ⟪v, v⟫)| ≤ 18 * ‖v‖ ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
      exact (mul_le_mul (by linarith : 2 * |semiconvexCutoffDeriv1 (‖y‖ ^ 2)| ≤ 6) hsum
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    linarith [abs_add_le (4 * semiconvexCutoffDeriv2 (‖y‖ ^ 2) * ⟪e, y⟫ * (⟪y, v⟫ * ⟪y, v⟫))
      (2 * semiconvexCutoffDeriv1 (‖y‖ ^ 2) *
        (⟪e, v⟫ * ⟪y, v⟫ + ⟪y, v⟫ * ⟪e, v⟫ + ⟪e, y⟫ * ⟪v, v⟫))]
  · have hd2 : semiconvexCutoffDeriv2 (‖y‖ ^ 2) = 0 := by
      simp [semiconvexCutoffDeriv2, max_eq_left (sub_nonpos.2 hy)]
    have hd1 : semiconvexCutoffDeriv1 (‖y‖ ^ 2) = 0 := by
      simp [semiconvexCutoffDeriv1, max_eq_left (sub_nonpos.2 hy)]
    simp only [hd2, hd1, mul_zero, zero_mul, add_zero, abs_zero]; positivity

private lemma hasFDerivAt_semiconvexScalingWitness (e : E) {A b : ℝ} (hA : A ≠ 0) (hb : b ≠ 0)
    (x : E) : HasFDerivAt (semiconvexScalingWitness e A b)
      (b • semiconvexBumpDerivMap e ((A / b) • x)) x := by
  refine (((hasFDerivAt_semiconvexBump e ((A / b) • x)).comp x
    ((hasFDerivAt_id x).const_smul (A / b))).const_mul (b ^ 2 / A)).congr_fderiv ?_
  ext v; simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]; field_simp

/-- At the origin, `semiconvexScalingWitness e A b` has gradient `b • e` (`A ≠ 0`, `b ≠ 0`). -/
theorem hasGradientAt_semiconvexScalingWitness_zero [CompleteSpace E] (e : E) {A b : ℝ}
    (hA : A ≠ 0) (hb : b ≠ 0) : HasGradientAt (semiconvexScalingWitness e A b) (b • e) 0 := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_semiconvexScalingWitness e hA hb 0).congr_fderiv ?_
  ext v; simp only [smul_zero, semiconvexBumpDerivMap, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, inner_zero_right, mul_zero, zero_smul, zero_add,
    semiconvexCutoff_zero, one_smul, _root_.smul_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_eq_mul]

/-- Uniform global derivative bound `‖fderiv ℝ (semiconvexScalingWitness e A b) x‖ ≤ 7 * b`. -/
theorem norm_fderiv_semiconvexScalingWitness_le {e : E} (he : ‖e‖ ≤ 1) {A b : ℝ} (hA : A ≠ 0)
    (hb : 0 < b) (x : E) : ‖fderiv ℝ (semiconvexScalingWitness e A b) x‖ ≤ 7 * b := by
  rw [(hasFDerivAt_semiconvexScalingWitness e hA hb.ne' x).fderiv, norm_smul,
    Real.norm_of_nonneg hb.le]
  have h := norm_fderiv_semiconvexBump_le he ((A / b) • x)
  rw [(hasFDerivAt_semiconvexBump e ((A / b) • x)).fderiv] at h; nlinarith

private lemma abs_fderiv_two_semiconvexScalingWitness_le {e : E} (he : ‖e‖ ≤ 1) {A b : ℝ}
    (hA : 0 < A) (hb : 0 < b) (x v : E) :
    |fderiv ℝ (fderiv ℝ (semiconvexScalingWitness e A b)) x v v| ≤ 42 * A * ‖v‖ ^ 2 := by
  have hfd1 : fderiv ℝ (semiconvexScalingWitness e A b) =
      b • (semiconvexBumpDerivMap e ∘ fun z ↦ (A / b) • z) :=
    funext fun z ↦ (hasFDerivAt_semiconvexScalingWitness e hA.ne' hb.ne' z).fderiv
  have hfd2 := ((hasFDerivAt_semiconvexBumpDerivMap e ((A / b) • x)).comp x
    ((hasFDerivAt_id x).const_smul (A / b))).const_smul b
  have hval : ((b • (semiconvexBumpHessianMap e ((A / b) • x)).comp
      ((A / b) • ContinuousLinearMap.id ℝ E)) v) v =
      (b ^ 2 / A) * (semiconvexBumpHessianMap e ((A / b) • x) ((A / b) • v) ((A / b) • v)) := by
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      map_smul, smul_eq_mul]; field_simp
  rw [hfd1, hfd2.fderiv, hval, abs_mul, abs_of_pos (by positivity : 0 < b ^ 2 / A)]
  have hbump := abs_fderiv_two_semiconvexBump_le he ((A / b) • x) ((A / b) • v)
  have hf1 : fderiv ℝ (semiconvexBump e) = semiconvexBumpDerivMap e :=
    funext fun z ↦ (hasFDerivAt_semiconvexBump e z).fderiv
  rw [hf1, (hasFDerivAt_semiconvexBumpDerivMap e ((A / b) • x)).fderiv, norm_smul,
    Real.norm_of_nonneg (by positivity)] at hbump
  exact (mul_le_mul_of_nonneg_left hbump (by positivity)).trans_eq (by field_simp)

end BumpAndScaling

section SharpnessTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Global `(42 * A)`-semiconvexity of `semiconvexScalingWitness e A b` on any open convex `Ω`. -/
theorem isSemiConvexOn_semiconvexScalingWitness {e : E} (he : ‖e‖ ≤ 1) {A b : ℝ} (hA : 0 < A)
    (hb : 0 < b) {Ω : Set E} (hΩc : Convex ℝ Ω) (hΩo : IsOpen Ω) :
    IsSemiConvexOn (42 * A) Ω (semiconvexScalingWitness e A b) :=
  isSemiConvexOn_of_fderiv_two_ge hΩc hΩo (contDiff_semiconvexScalingWitness e A b).contDiffOn
    fun x _ v ↦ by linarith [(abs_le.1 (abs_fderiv_two_semiconvexScalingWitness_le he hA hb x v)).1]

variable [MeasurableSpace E] [BorelSpace E]

/-- **Sharpness of the exponent `n + 4` in every dimension `n = Module.finrank ℝ E ≥ 1`.**
On any `[Nontrivial E]` with Haar measure `ν` and `0 < A`, for every `R : ℝ` there exists a unit
vector `e : E` such that for every `0 < b`, `u = semiconvexScalingWitness e A b` is `C²`,
`(42 * A)`-semiconvex on `ball 0 R`, satisfies `‖∇ u 0‖ = b`, `∀ x, ‖∇ u x‖ ≤ 7 * ‖∇ u 0‖`, and
`∫ x in ball 0 R, (u x) ^ 2 ∂ν ≤ C * b ^ (Module.finrank ℝ E + 4)`. -/
theorem exists_semiconvex_scaling_sharpness_witness [Nontrivial E] (ν : Measure E)
    [ν.IsAddHaarMeasure] {A : ℝ} (hA : 0 < A) (R : ℝ) :
    ∃ e : E, ‖e‖ = 1 ∧ ∀ ⦃b : ℝ⦄, 0 < b →
      let u := semiconvexScalingWitness e A b
      ContDiff ℝ 2 u ∧ IsSemiConvexOn (42 * A) (ball (0 : E) R) u ∧
      HasGradientAt u (b • e) 0 ∧ ‖∇ u 0‖ = b ∧ (∀ x : E, ‖∇ u x‖ ≤ 7 * ‖∇ u 0‖) ∧
      LipschitzOnWith (7 * ‖∇ u 0‖).toNNReal u (ball (0 : E) R) ∧
      IntegrableOn (fun x ↦ (u x) ^ 2) (ball (0 : E) R) ν ∧
      ∫ x in ball (0 : E) R, (u x) ^ 2 ∂ν ≤
        ν.real (ball (0 : E) 1) * (A⁻¹ ^ Module.finrank ℝ E * A⁻¹ ^ 2) *
          b ^ (Module.finrank ℝ E + 4) := by
  obtain ⟨e, he⟩ := exists_norm_eq (E := E) one_pos.le
  refine ⟨e, he, fun b hb ↦ ?_⟩
  set u := semiconvexScalingWitness e A b
  have hc2 := contDiff_semiconvexScalingWitness e A b
  have hgrad0 := hasGradientAt_semiconvexScalingWitness_zero e hA.ne' hb.ne'
  have hnorm0 : ‖∇ u 0‖ = b := by
    rw [hgrad0.gradient, norm_smul, Real.norm_of_nonneg hb.le, he, mul_one]
  have hgrad_le : ∀ x : E, ‖∇ u x‖ ≤ 7 * ‖∇ u 0‖ := fun x ↦ by
    rw [norm_gradient_eq_norm_fderiv, hnorm0]
    exact norm_fderiv_semiconvexScalingWitness_le he.le hA.ne' hb x
  have hsupp : Function.support (fun x ↦ (u x) ^ 2) ⊆ closedBall 0 (b / A) := fun x hx ↦ by
    rw [Function.mem_support] at hx; by_contra hnot
    rw [mem_closedBall, dist_zero_right, not_le] at hnot
    exact hx (by simp [u, semiconvexScalingWitness_eq_zero_of_le_norm hA hb hnot.le])
  have hint_all : Integrable (fun x ↦ (u x) ^ 2) ν :=
    (hc2.continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (b / A)) hsupp)
  refine ⟨hc2, isSemiConvexOn_semiconvexScalingWitness he.le hA hb (convex_ball 0 R) isOpen_ball,
    hgrad0, hnorm0, hgrad_le, lipschitzOnWith_ball_of_norm_gradient_le
      (fun x _ ↦ hc2.contDiffAt.differentiableAt (by norm_num)) (fun x _ ↦ hgrad_le x),
    hint_all.integrableOn, ?_⟩
  have hub_pt : ∀ x : E, (u x) ^ 2 ≤ (b ^ 2 / A) ^ 2 := fun x ↦ by
    have hc0 : 0 < b ^ 2 / A := by positivity
    have habs : |u x| ≤ b ^ 2 / A := by
      simp only [u, semiconvexScalingWitness_def, abs_mul, abs_of_pos hc0]
      exact (mul_le_mul_of_nonneg_left (abs_semiconvexBump_le he.le _) hc0.le).trans_eq (mul_one _)
    exact sq_abs (u x) ▸ pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hsub_int : ∫ x in ball (0 : E) R, (u x) ^ 2 ∂ν ≤
      ∫ x in closedBall (0 : E) (b / A), (u x) ^ 2 ∂ν :=
    (setIntegral_le_integral hint_all (Eventually.of_forall fun x ↦ sq_nonneg _)).trans_eq
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        by_contra hne; exact hx (hsupp hne)).symm
  calc ∫ x in ball (0 : E) R, (u x) ^ 2 ∂ν
      ≤ ν.real (closedBall (0 : E) (b / A)) * (b ^ 2 / A) ^ 2 :=
        hsub_int.trans ((setIntegral_mono_on hint_all.integrableOn
          (integrableOn_const measure_closedBall_lt_top.ne) measurableSet_closedBall
          fun x _ ↦ hub_pt x).trans_eq (by rw [setIntegral_const, smul_eq_mul]))
    _ = ν.real (ball (0 : E) 1) * (A⁻¹ ^ Module.finrank ℝ E * A⁻¹ ^ 2) *
          b ^ (Module.finrank ℝ E + 4) := by
        rw [addHaar_real_closedBall ν 0 (by positivity), div_eq_mul_inv b A,
          div_eq_mul_inv (b ^ 2) A, mul_pow, mul_pow, pow_add]; ring

end SharpnessTheorem
end ScalingWitness
end TauCeti
