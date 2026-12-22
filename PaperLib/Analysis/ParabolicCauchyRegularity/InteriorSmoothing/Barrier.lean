module

public import PaperLib.Analysis.ParabolicCauchyRegularity.SchauderEstimate

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.NonDivergence

/-!
# Parabolic Hölder Value Interpolation and Cylinder Barrier Bounds

This module provides the two quantitative local estimates powering positive-time interior
parabolic Schauder smoothing on closed space-time slabs `ℝⁿ × [t₀, t₁]`:

1. parabolic `α`-Hölder value interpolation (`nnHolderNorm_valueHolderL_le_interpolate`),
   interpolating the uniform oscillation bound `2 * ‖valueL u‖` against the short-distance
   parabolic Lipschitz bound `2 * ‖u‖ * dist p q` on arbitrary real normed spaces;
2. the parabolic cylinder barrier bound (`rpow_neg_mul_norm_euclideanParabolicOperatorL_le`),
   comparing `±exp (-K * (t - t_*)) * u` against a quadratic barrier on
   `closedBall x₀ √σ × [t_*, t_* + σ]` via
   `TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.NonDivergence`.

## Main declarations

* `TauCeti.ParabolicC2HolderSpace.nnHolderNorm_valueHolderL_le_interpolate`: parabolic
  `α`-Hölder interpolation bound `[u]_{α, par} ≤ 2 * ‖valueL u‖ ^ (1 - α) * ‖u‖ ^ α` on arbitrary
  real normed spaces (`α ≤ 1`).
* `TauCeti.ParabolicC2HolderSpace.IsUniformlyParabolic.card_mul_Lam_nonneg`: nonnegativity of
  `(Fintype.card ι : ℝ) * Lam` for uniformly parabolic Euclidean coefficients on nonempty slabs.
* `TauCeti.ParabolicC2HolderSpace.rpow_neg_mul_norm_euclideanParabolicOperatorL_le`: parabolic
  cylinder barrier bound controlling `σ ^ (-α / 2) * ‖(P u).toBoundedContinuousFunction‖` by
  `3 * [P u]_{α, par} + exp K * (C_a + 2 * C_b) * σ ^ (-(1 + α / 2)) * ‖valueL u‖`.
-/

public section
noncomputable section

open Metric Set
open scoped BoundedContinuousFunction ContDiff NNReal RealInnerProductSpace

namespace TauCeti.ParabolicC2HolderSpace

open ParabolicSpaceTime

/-! ### Parabolic Hölder value interpolation and cylinder oscillation -/

section ValueHolderInterpolation

private lemma min_le_rpow_mul_rpow {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    min a b ≤ a ^ (1 - θ) * b ^ θ := by
  rcases hθ₀.eq_or_lt with rfl | hθ_pos
  · simp
  · rcases hθ₁.eq_or_lt with rfl | _
    · simp
    · rcases ha.eq_or_lt with rfl | ha_pos
      · rw [min_eq_left hb, Real.zero_rpow (by linarith), zero_mul]
      · rcases hb.eq_or_lt with rfl | hb_pos
        · rw [min_eq_right ha, Real.zero_rpow hθ_pos.ne', mul_zero]
        · have hm : 0 < min a b := lt_min ha_pos hb_pos
          calc min a b = (min a b) ^ ((1 - θ) + θ) := by rw [sub_add_cancel, Real.rpow_one]
            _ = (min a b) ^ (1 - θ) * (min a b) ^ θ := Real.rpow_add hm _ _
            _ ≤ a ^ (1 - θ) * b ^ θ := mul_le_mul
                (Real.rpow_le_rpow hm.le (min_le_left a b) (by linarith))
                (Real.rpow_le_rpow hm.le (min_le_right a b) hθ_pos.le)
                (by positivity) (by positivity)

/-- **Parabolic `α`-Hölder interpolation of the value field.** For `α ≤ 1` and any
`u ∈ ParabolicC2HolderSpace α E F hst₁` on `E × [s, t₁]`, combining the uniform oscillation bound
`dist (u p) (u q) ≤ 2 * ‖valueL u‖` with the short-distance Lipschitz bound
`dist (u p) (u q) ≤ 2 * ‖u‖ * dist p q` yields
`(nnHolderNorm α (valueHolderL hα u : slab s t₁ → F) : ℝ) ≤ 2 * ‖valueL u‖ ^ (1 - α) * ‖u‖ ^ α`. -/
theorem nnHolderNorm_valueHolderL_le_interpolate {α : ℝ≥0} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s t₁ : ℝ} {hst₁ : s < t₁} (hα : α ≤ 1) (u : ParabolicC2HolderSpace α E F hst₁) :
    (nnHolderNorm α (valueHolderL hα u : slab (E := E) s t₁ → F) : ℝ) ≤
      2 * ‖valueL u‖ ^ (1 - (α : ℝ)) * ‖u‖ ^ (α : ℝ) := by
  have hα_le : (α : ℝ) ≤ 1 := by exact_mod_cast hα
  have hα_nn : (0 : ℝ) ≤ α := α.coe_nonneg
  set M₀ := ‖valueL u‖
  set U := ‖u‖
  have hM₀ : 0 ≤ M₀ := norm_nonneg _
  have hU : 0 ≤ U := norm_nonneg _
  have hC_nn : 0 ≤ 2 * M₀ ^ (1 - (α : ℝ)) * U ^ (α : ℝ) := by positivity
  have hH : HolderWith (Real.toNNReal (2 * M₀ ^ (1 - (α : ℝ)) * U ^ (α : ℝ))) α
      (valueHolderL hα u : slab (E := E) s t₁ → F) := by
    rw [← holderOnWith_univ]
    refine HolderOnWith.of_dist_le fun p _ q _ ↦ ?_
    rw [Real.coe_toNNReal _ hC_nn, valueHolderL_apply, valueHolderL_apply]
    have hosc : dist (u p) (u q) ≤ 2 * M₀ := by simpa [M₀] using (valueL u).dist_le_two_norm p q
    have hlip : dist (u p) (u q) ≤ 2 * U * dist p q := by
      rcases le_or_gt (dist p q) 1 with hd | hd
      · obtain ⟨x₁, τ₁, rfl⟩ : ∃ x τ, slabMk x τ = p := ⟨_, _, slabMk_space_slabTime p⟩
        obtain ⟨x₂, τ₂, rfl⟩ : ∃ x τ, slabMk x τ = q := ⟨_, _, slabMk_space_slabTime q⟩
        have hsp_lip : LipschitzWith ‖spatialFDerivL u‖₊ (fun y : E ↦ u (slabMk y τ₁)) :=
          lipschitzWith_of_nnNorm_fderiv_le (fun y ↦ (u.hasSpatialFDerivAt τ₁ y).differentiableAt)
            fun y ↦ by rw [u.fderiv_eq]; exact (spatialFDerivL u).nnNorm_coe_le_nnNorm _
        have hsp : dist (u (slabMk x₁ τ₁)) (u (slabMk x₂ τ₁)) ≤
            ‖spatialFDerivL u‖ * dist x₁ x₂ := by simpa using hsp_lip.dist_le_mul x₁ x₂
        have htm : dist (u (slabMk x₂ τ₁)) (u (slabMk x₂ τ₂)) ≤
            ‖(timeDerivL u).toBoundedContinuousFunction‖ * |(τ₁ : ℝ) - τ₂| := by
          have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := timeExtension hst₁.le u x₂)
            (f' := fun r ↦ timeExtension hst₁.le (timeDerivL u) x₂ r)
            (C := ‖(timeDerivL u).toBoundedContinuousFunction‖) (s := Icc s t₁)
            (fun r hr ↦ by
              simpa [timeExtension_def, projIcc_of_mem hst₁.le hr] using
                u.hasTimeDerivWithinAt x₂ ⟨r, hr⟩)
            (fun r _ ↦ by
              simpa only [timeExtension_def, HolderSpace.toBoundedContinuousFunction_apply] using
                (timeDerivL u).toBoundedContinuousFunction.norm_coe_le_norm
                  (slabMk x₂ (projIcc s t₁ hst₁.le r)))
            (convex_Icc s t₁) τ₂.property τ₁.property
          simpa [timeExtension_of_mem, dist_eq_norm, Real.norm_eq_abs] using hmvt
        have hdx : dist x₁ x₂ ≤ dist (slabMk x₁ τ₁) (slabMk x₂ τ₂) := by
          simpa [Subtype.dist_eq] using
            dist_space_le (slabMk x₁ τ₁ : ParabolicSpaceTime E) (slabMk x₂ τ₂)
        have hdt : |(τ₁ : ℝ) - τ₂| ≤ dist (slabMk x₁ τ₁) (slabMk x₂ τ₂) := by
          have hsq : |(τ₁ : ℝ) - τ₂| ≤ dist (slabMk x₁ τ₁) (slabMk x₂ τ₂) ^ 2 := by
            simpa [Subtype.dist_eq] using
              abs_time_sub_le_dist_sq (slabMk x₁ τ₁ : ParabolicSpaceTime E) (slabMk x₂ τ₂)
          nlinarith [dist_nonneg (x := slabMk x₁ τ₁) (y := slabMk x₂ τ₂)]
        have hU_parts : ‖spatialFDerivL u‖ + ‖(timeDerivL u).toBoundedContinuousFunction‖ ≤ U := by
          linarith [(timeDerivL u).norm_toBoundedContinuousFunction_le, norm_eq u,
            norm_nonneg (valueL u), norm_nonneg (spatialSecondFDerivL u)]
        calc dist (u (slabMk x₁ τ₁)) (u (slabMk x₂ τ₂))
            ≤ dist (u (slabMk x₁ τ₁)) (u (slabMk x₂ τ₁)) +
                dist (u (slabMk x₂ τ₁)) (u (slabMk x₂ τ₂)) := dist_triangle _ _ _
          _ ≤ ‖spatialFDerivL u‖ * dist x₁ x₂ +
                ‖(timeDerivL u).toBoundedContinuousFunction‖ * |(τ₁ : ℝ) - τ₂| :=
              add_le_add hsp htm
          _ ≤ (‖spatialFDerivL u‖ + ‖(timeDerivL u).toBoundedContinuousFunction‖) *
                dist (slabMk x₁ τ₁) (slabMk x₂ τ₂) := by
              rw [add_mul]; gcongr
          _ ≤ 2 * U * dist (slabMk x₁ τ₁) (slabMk x₂ τ₂) :=
              mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      · nlinarith [norm_valueL_le u]
    calc dist (u p) (u q)
        ≤ min (2 * M₀) (2 * U * dist p q) := le_min hosc hlip
      _ ≤ (2 * M₀) ^ (1 - (α : ℝ)) * (2 * U * dist p q) ^ (α : ℝ) :=
          min_le_rpow_mul_rpow (by positivity) (by positivity) hα_nn hα_le
      _ = 2 ^ ((1 - (α : ℝ)) + (α : ℝ)) * M₀ ^ (1 - (α : ℝ)) * U ^ (α : ℝ) *
            dist p q ^ (α : ℝ) := by
          rw [Real.mul_rpow zero_le_two hM₀, Real.mul_rpow (by positivity) dist_nonneg,
            Real.mul_rpow zero_le_two hU, Real.rpow_add two_pos]; ring
      _ = 2 * M₀ ^ (1 - (α : ℝ)) * U ^ (α : ℝ) * dist p q ^ (α : ℝ) := by
          rw [sub_add_cancel, Real.rpow_one]
  exact (NNReal.coe_le_coe.2 hH.nnholderNorm_le).trans_eq (Real.coe_toNNReal _ hC_nn)

private lemma cylinder_osc_lower_bound {α : ℝ≥0} {E : Type*} [NormedAddCommGroup E]
    {t₀ t₁ σ H_f : ℝ} (hα : α ≤ 1) (hσ₀ : 0 < σ) (hHf0 : 0 ≤ H_f)
    (f_w : HolderSpace α (slab (E := E) t₀ t₁) ℝ)
    (hwH : (nnHolderNorm α (f_w : slab (E := E) t₀ t₁ → ℝ) : ℝ) ≤ H_f)
    (p : slab (E := E) t₀ t₁)
    {s : ℝ} (hs : s ∈ Ioo 0 σ) {x : E}
    (hx : x ∈ closedBall (p : ParabolicSpaceTime E).space √σ)
    (ht_l : t₀ ≤ min (p : ParabolicSpaceTime E).time (t₁ - σ))
    (ht_u : min (p : ParabolicSpaceTime E).time (t₁ - σ) + σ ≤ t₁) :
    f_w p - 3 * σ ^ ((α : ℝ) / 2) * H_f ≤
      f_w (slabMk x ⟨s + min (p : ParabolicSpaceTime E).time (t₁ - σ),
        ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩) := by
  set x₀ := (p : ParabolicSpaceTime E).space
  set t_sharp := (p : ParabolicSpaceTime E).time
  have ht_sharp_u : t_sharp ≤ t₁ := (mem_Icc.1 (mem_slab.1 p.property)).2
  set t_star := min t_sharp (t₁ - σ)
  let q : slab (E := E) t₀ t₁ := slabMk x ⟨s + t_star, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  have hdx : dist x x₀ ≤ √σ := mem_closedBall.1 hx
  have hdt : |(s + t_star) - t_sharp| ≤ 2 * σ := by
    dsimp [t_star]
    rcases le_total t_sharp (t₁ - σ) with hmin | hmin
    · rw [min_eq_left hmin]; exact abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · rw [min_eq_right hmin]; exact abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hdp : dist q p ≤ 3 * √σ := by
    rw [Subtype.dist_eq, ParabolicSpaceTime.dist_eq]
    have hq_sp : (q : ParabolicSpaceTime E).space = x := space_slabMk _ _
    have hq_tm : (q : ParabolicSpaceTime E).time = s + t_star := time_slabMk _ _
    rw [hq_sp, hq_tm]
    have hsq2 : √|(s + t_star) - t_sharp| ≤ √2 * √σ :=
      (Real.sqrt_le_sqrt hdt).trans_eq (Real.sqrt_mul zero_le_two σ)
    have hsqrt2_le : √2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
    have htime_part := hsq2.trans (mul_le_mul_of_nonneg_right hsqrt2_le (Real.sqrt_nonneg σ))
    dsimp [x₀, t_sharp] at hdx htime_part; linarith
  have hdp_pow : dist q p ^ (α : ℝ) ≤ 3 * σ ^ ((α : ℝ) / 2) := by
    have hα_le1 : (α : ℝ) ≤ 1 := by exact_mod_cast hα
    have hpow1 := Real.rpow_le_rpow dist_nonneg hdp α.coe_nonneg
    rw [Real.mul_rpow (by positivity) (Real.sqrt_nonneg σ), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hσ₀.le, show (1 / 2 : ℝ) * (α : ℝ) = (α : ℝ) / 2 by ring] at hpow1
    have h3pow : (3 : ℝ) ^ (α : ℝ) ≤ 3 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hα_le1
    exact hpow1.trans (mul_le_mul_of_nonneg_right h3pow (by positivity))
  have hf_osc' : |f_w q - f_w p| ≤ 3 * σ ^ ((α : ℝ) / 2) * H_f := by
    have hd := Real.dist_eq (f_w q) (f_w p) ▸ f_w.holderWith.dist_le q p
    exact (hd.trans (mul_le_mul_of_nonneg_right hwH (by positivity))).trans
      (by linarith [mul_le_mul_of_nonneg_left hdp_pow hHf0])
  linarith [(abs_le.1 hf_osc').1]

end ValueHolderInterpolation

/-! ### Parabolic cylinder barrier bound -/

section CylinderBarrier

variable {α : ℝ≥0} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For any uniformly parabolic Euclidean principal coefficient matrix on a nonempty closed slab
`t₀ ≤ t₁`, the product `(Fintype.card ι : ℝ) * Lam` is nonnegative. -/
theorem IsUniformlyParabolic.card_mul_Lam_nonneg {t₀ t₁ lam Lam : ℝ}
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    (ha : IsUniformlyParabolic a lam Lam) (ht : t₀ ≤ t₁) :
    0 ≤ (Fintype.card ι : ℝ) * Lam := by
  by_cases hι : Nonempty ι
  · obtain ⟨i⟩ := hι
    let p₀ : slab (E := EuclideanSpace ℝ ι) t₀ t₁ := slabMk 0 ⟨t₀, left_mem_Icc.2 ht⟩
    have h1 : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by simp
    have hlow := ha.lower_bound p₀ (EuclideanSpace.single i 1)
    have hupp := ha.upper_bound p₀ (EuclideanSpace.single i 1)
    rw [h1, mul_one] at hlow hupp
    exact mul_nonneg (Nat.cast_nonneg _) (ha.lam_pos.le.trans (hlow.trans hupp))
  · rw [not_nonempty_iff] at hι; simp

private lemma trace_matrix_le_card_mul_Lam {t₀ t₁ lam Lam : ℝ}
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    (ha : IsUniformlyParabolic a lam Lam)
    (p : slab (E := EuclideanSpace ℝ ι) t₀ t₁) :
    (Matrix.of fun i j ↦ a i j p).trace ≤ (Fintype.card ι : ℝ) * Lam := by
  rw [Matrix.trace]
  calc ∑ i : ι, (Matrix.of fun i j ↦ a i j p).diag i
      ≤ ∑ _ : ι, Lam := Finset.sum_le_sum fun i _ ↦ by
        have hupp := ha.upper_bound p (EuclideanSpace.single i 1)
        have hq : (Matrix.of fun i j ↦ a i j p).toQuadraticForm' (EuclideanSpace.single i 1) =
            a i i p := by
          simp [Matrix.toQuadraticForm'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
        have hn : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by simp
        rw [hq, hn, mul_one] at hupp
        simpa using hupp
    _ = (Fintype.card ι : ℝ) * Lam := by simp

private lemma norm_drift_vec_le {t₀ t₁ K : ℝ} (hK : 0 ≤ K)
    {b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    (hbK : ∀ i, ‖b i‖ ≤ K) (p : slab (E := EuclideanSpace ℝ ι) t₀ t₁) :
    ‖∑ i : ι, b i p • EuclideanSpace.single i (1 : ℝ)‖ ≤ √(Fintype.card ι : ℝ) * K := by
  set v : EuclideanSpace ℝ ι := ∑ i : ι, b i p • EuclideanSpace.single i (1 : ℝ)
  have hsq : ‖v‖ ^ 2 ≤ (√(Fintype.card ι : ℝ) * K) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ i : ι, ‖v i‖ ^ 2
        ≤ ∑ _ : ι, K ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hc : v i = b i p := by simp [v, Pi.single_apply]
          exact hc ▸ pow_le_pow_left₀ (norm_nonneg _)
            ((HolderSpace.norm_apply_le (b i) p).trans (hbK i)) 2
      _ = (Fintype.card ι : ℝ) * K ^ 2 := by simp
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by linarith)

private lemma sum_mul_fderiv_fderiv_add_fderiv_norm_sub_sq
    (A : Matrix ι ι ℝ) (x₀ x v : EuclideanSpace ℝ ι) :
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ fun y : EuclideanSpace ℝ ι ↦ ‖y - x₀‖ ^ 2) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ ‖y - x₀‖ ^ 2) x v =
    2 * A.trace + 2 * ⟪x - x₀, v⟫ := by
  have h1 : fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ ‖y - x₀‖ ^ 2) x v = 2 * ⟪x - x₀, v⟫ := by
    rw [fderiv_norm_sq_sub_comp (i := fun y : EuclideanSpace ℝ ι ↦ y) differentiableAt_id]
    simp [inner_sub_left]
  have h2 (i j : ι) :
      fderiv ℝ (fderiv ℝ fun y : EuclideanSpace ℝ ι ↦ ‖y - x₀‖ ^ 2) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      2 * ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫ := by
    rw [fderiv_fderiv_norm_sq_sub_comp_apply (i := fun y : EuclideanSpace ℝ ι ↦ y) contDiffAt_id]
    have hD2 : fderiv ℝ (fderiv ℝ fun y : EuclideanSpace ℝ ι ↦ y) x = 0 := by
      have hid : (fderiv ℝ fun y : EuclideanSpace ℝ ι ↦ y) =
          fun _ ↦ ContinuousLinearMap.id ℝ _ := funext fun _ ↦ fderiv_fun_id
      rw [hid, fderiv_fun_const]
    simp [hD2]
  simp only [h1, h2]
  simp [EuclideanSpace.inner_single_left, Matrix.trace, Finset.mul_sum, mul_comm]

private lemma shifted_neg_exp_subsolution {t₀ t₁ σ K t_star m₀ : ℝ} {ht : t₀ < t₁}
    (hα : α ≤ 1) (hK : 0 ≤ K) (hσ₁ : σ ≤ 1) (ht_l : t₀ ≤ t_star) (ht_u : t_star + σ ≤ t₁)
    (hm₀ : 0 ≤ m₀)
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    {b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    {c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht)
    {s : ℝ} (hs : s ∈ Ioo 0 σ) {x : EuclideanSpace ℝ ι}
    (hfw : m₀ ≤ euclideanParabolicOperatorL hα a b c w
      (slabMk x ⟨s + t_star, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩)) :
    let q := slabMk x ⟨s + t_star, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
    let v_tilde : ℝ → EuclideanSpace ℝ ι → ℝ :=
      fun r y ↦ -Real.exp (-(K * r)) * w (slabMk y (projIcc t₀ t₁ ht.le (r + t_star)))
    deriv (fun r ↦ v_tilde r x) s -
      (∑ i, ∑ j, a i j q * fderiv ℝ (fderiv ℝ (v_tilde s)) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) +
        fderiv ℝ (v_tilde s) x (∑ i, b i q • EuclideanSpace.single i 1) +
        (c q - K) * v_tilde s x) ≤ -Real.exp (-K) * m₀ := by
  intro q v_tilde
  have hs_t₀ : t₀ < s + t_star := by linarith [hs.1]
  have hs_t₁ : s + t_star < t₁ := by linarith [hs.2]
  have hproj_s : projIcc t₀ t₁ ht.le (s + t_star) = ⟨s + t_star, ⟨hs_t₀.le, hs_t₁.le⟩⟩ :=
    projIcc_of_mem ht.le ⟨hs_t₀.le, hs_t₁.le⟩
  have hhd_w : HasDerivAt (fun r ↦ w (slabMk x (projIcc t₀ t₁ ht.le (r + t_star))))
      (timeDerivL w q) s := by
    have hd_at := (w.hasTimeDerivWithinAt x ⟨s + t_star, ⟨hs_t₀.le, hs_t₁.le⟩⟩).hasDerivAt
      (Icc_mem_nhds hs_t₀ hs_t₁)
    rw [timeExtension_def] at hd_at
    exact hd_at.comp_add_const s t_star
  have hhd_exp : HasDerivAt (fun r ↦ -Real.exp (-(K * r))) (K * Real.exp (-(K * s))) s := by
    convert (((hasDerivAt_id' s).const_mul K).fun_neg).exp.fun_neg using 1; ring
  have hderiv : deriv (fun r ↦ v_tilde r x) s =
      K * Real.exp (-(K * s)) * w q - Real.exp (-(K * s)) * timeDerivL w q := by
    have hm := hhd_exp.fun_mul hhd_w
    rw [hproj_s] at hm
    convert hm.deriv using 1; ring
  have hsp : ∑ i, ∑ j, a i j q * fderiv ℝ (fderiv ℝ (v_tilde s)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) +
      fderiv ℝ (v_tilde s) x (∑ i, b i q • EuclideanSpace.single i 1) =
      (-Real.exp (-(K * s))) *
        (∑ i, ∑ j, a i j q * spatialSecondFDerivL w q (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) +
        ∑ i, b i q * spatialFDerivL w q (EuclideanSpace.single i 1)) := by
    have hw_cd : ContDiffAt ℝ 2 (fun y ↦ w (slabMk y ⟨s + t_star, ⟨hs_t₀.le, hs_t₁.le⟩⟩)) x :=
      (w.contDiff_spatialSlice _).contDiffAt
    have hlin := PDE.sum_mul_fderiv_fderiv_add_fderiv_add_smul
      (A := Matrix.of fun i j ↦ a i j q) (f := fun _ ↦ (0 : ℝ)) (x := x) contDiffAt_const hw_cd
      (-Real.exp (-(K * s))) (∑ i, b i q • EuclideanSpace.single i 1)
    have h0add : (fun _ : EuclideanSpace ℝ ι ↦ (0 : ℝ)) +
        (-Real.exp (-(K * s))) • (fun y ↦ w (slabMk y ⟨s + t_star, ⟨hs_t₀.le, hs_t₁.le⟩⟩)) =
        v_tilde s := by funext y; simp [v_tilde, hproj_s]
    rw [h0add] at hlin
    have hq_eq : slabMk x ⟨s + t_star, ⟨hs_t₀.le, hs_t₁.le⟩⟩ = q := rfl
    simpa [Matrix.of_apply, fderiv_fun_const, w.fderiv_fderiv_eq, w.fderiv_eq, hq_eq] using hlin
  have hv_at : v_tilde s x = -Real.exp (-(K * s)) * w q := by simp [v_tilde, hproj_s, q]
  have lhs_eq : deriv (fun r ↦ v_tilde r x) s -
      (∑ i, ∑ j, a i j q * fderiv ℝ (fderiv ℝ (v_tilde s)) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) +
        fderiv ℝ (v_tilde s) x (∑ i, b i q • EuclideanSpace.single i 1) +
        (c q - K) * v_tilde s x) =
      -Real.exp (-(K * s)) * euclideanParabolicOperatorL hα a b c w q := by
    rw [hderiv, hsp, hv_at, euclideanParabolicOperatorL_apply]; ring
  rw [lhs_eq]
  have hexp_ge : Real.exp (-K) ≤ Real.exp (-(K * s)) :=
    Real.exp_le_exp.2 (by nlinarith [hs.2.le.trans hσ₁])
  linarith [mul_le_mul_of_nonneg_right hexp_ge hm₀,
    mul_le_mul_of_nonneg_left hfw (Real.exp_pos (-(K * s))).le]

private lemma cylinder_barrier_supersolution {t₀ t₁ σ lam Lam K t_star M₀ μ₀ : ℝ}
    (ht : t₀ < t₁) (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) (hK : 0 ≤ K) (hM₀ : 0 ≤ M₀) (hμ₀ : 0 ≤ μ₀)
    (ht_l : t₀ ≤ t_star) (ht_u : t_star + σ ≤ t₁)
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    {b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    {c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    (ha : IsUniformlyParabolic a lam Lam) (hbK : ∀ i, ‖b i‖ ≤ K) (hcK : ‖c‖ ≤ K)
    (x₀ : EuclideanSpace ℝ ι) {s : ℝ} (hs : s ∈ Ioo 0 σ)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ interior (closedBall x₀ √σ)) :
    let n : ℝ := Fintype.card ι
    let C_a : ℝ := 4 * n * Lam + 4 * √n * K
    let C_b : ℝ := 1 + 2 * n * Lam + 2 * √n * K + 2 * K
    let Φ : ℝ → EuclideanSpace ℝ ι → ℝ :=
      fun r y ↦ M₀ + 2 * M₀ * σ⁻¹ * ‖y - x₀‖ ^ 2 - μ₀ * r * (1 - σ⁻¹ * ‖y - x₀‖ ^ 2);
    -(C_a * σ⁻¹ * M₀ + μ₀ * C_b) ≤
      deriv (fun r ↦ Φ r x) s -
        (∑ i, ∑ j, a i j (slabMk x ⟨s + t_star, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩) *
            fderiv ℝ (fderiv ℝ (Φ s)) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ (Φ s) x (∑ i,
            b i (slabMk x ⟨s + t_star, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩) •
              EuclideanSpace.single i 1) +
          (c (slabMk x ⟨s + t_star, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩) - K) * Φ s x) := by
  intro n C_a C_b Φ
  set q : slab (E := EuclideanSpace ℝ ι) t₀ t₁ :=
    slabMk x ⟨s + t_star, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  have hnLam : 0 ≤ n * Lam := ha.card_mul_Lam_nonneg ht.le
  have hx_ball : ‖x - x₀‖ < √σ := by
    rw [interior_closedBall x₀ (Real.sqrt_pos.2 hσ₀).ne'] at hx
    simpa [dist_eq_norm] using mem_ball.1 hx
  have hx_sq_le : ‖x - x₀‖ ^ 2 ≤ σ :=
    (pow_le_pow_left₀ (norm_nonneg _) hx_ball.le 2).trans_eq (Real.sq_sqrt hσ₀.le)
  have h1_sub_nn : 0 ≤ 1 - σ⁻¹ * ‖x - x₀‖ ^ 2 := by
    have hle := mul_le_mul_of_nonneg_left hx_sq_le (inv_nonneg.2 hσ₀.le)
    rw [inv_mul_cancel₀ hσ₀.ne'] at hle; linarith
  have h1_sub_le1 : 1 - σ⁻¹ * ‖x - x₀‖ ^ 2 ≤ 1 := by
    linarith [mul_nonneg (inv_nonneg.2 hσ₀.le) (sq_nonneg ‖x - x₀‖)]
  have hderiv_Φ : deriv (fun r ↦ Φ r x) s = -μ₀ * (1 - σ⁻¹ * ‖x - x₀‖ ^ 2) := by
    have hlin : HasDerivAt (fun r : ℝ ↦ μ₀ * r * (1 - σ⁻¹ * ‖x - x₀‖ ^ 2))
        (μ₀ * (1 - σ⁻¹ * ‖x - x₀‖ ^ 2)) s := by
      have h1 := ((hasDerivAt_id' s).const_mul μ₀).mul_const (1 - σ⁻¹ * ‖x - x₀‖ ^ 2)
      convert h1 using 1
      ring
    have hd := (hasDerivAt_const s (M₀ + 2 * M₀ * σ⁻¹ * ‖x - x₀‖ ^ 2)).fun_sub hlin
    convert hd.deriv using 1
    ring
  set coef_sq : ℝ := (2 * M₀ + μ₀ * s) * σ⁻¹
  have hcoef_nn : 0 ≤ coef_sq :=
    mul_nonneg (add_nonneg (by positivity) (mul_nonneg hμ₀ hs.1.le)) (inv_nonneg.2 hσ₀.le)
  set v_q : EuclideanSpace ℝ ι := ∑ i, b i q • EuclideanSpace.single i 1
  have hsp_Φ : ∑ i, ∑ j, a i j q * fderiv ℝ (fderiv ℝ (Φ s)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (Φ s) x v_q =
      coef_sq * (2 * (Matrix.of fun i j ↦ a i j q).trace + 2 * ⟪x - x₀, v_q⟫) := by
    have hΦ_slice : Φ s = (fun _ ↦ M₀ - μ₀ * s) + coef_sq • (fun y ↦ ‖y - x₀‖ ^ 2) := by
      funext y
      simp only [Φ, coef_sq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hsq_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ ι ↦ ‖y - x₀‖ ^ 2) x :=
      ((contDiff_id.sub contDiff_const).norm_sq ℝ).contDiffAt
    have hlin := PDE.sum_mul_fderiv_fderiv_add_fderiv_add_smul
      (A := Matrix.of fun i j ↦ a i j q) (f := fun _ ↦ M₀ - μ₀ * s) (x := x) contDiffAt_const
      hsq_cd coef_sq v_q
    rw [← hΦ_slice] at hlin
    simp only [Matrix.of_apply, fderiv_fun_const, _root_.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero, zero_add] at hlin
    rw [hlin]
    congr 1
    simpa [Matrix.of_apply] using sum_mul_fderiv_fderiv_add_fderiv_norm_sub_sq
      (Matrix.of fun i j ↦ a i j q) x₀ x v_q
  have htr_le := trace_matrix_le_card_mul_Lam ha q
  have hinner_le' : ⟪x - x₀, v_q⟫ ≤ √n * K :=
    ((real_inner_le_norm _ _).trans (mul_le_mul hx_ball.le (norm_drift_vec_le hK hbK q)
      (norm_nonneg _) (Real.sqrt_nonneg _))).trans
      (mul_le_of_le_one_left (by positivity) (by simpa using Real.sqrt_le_sqrt hσ₁))
  have hsp_bound : coef_sq * (2 * (Matrix.of fun i j ↦ a i j q).trace + 2 * ⟪x - x₀, v_q⟫) ≤
      C_a * σ⁻¹ * M₀ + μ₀ * (2 * n * Lam + 2 * √n * K) := by
    have hprod_le := mul_le_mul_of_nonneg_left
      (by linarith : 2 * (Matrix.of fun i j ↦ a i j q).trace + 2 * ⟪x - x₀, v_q⟫ ≤
        2 * n * Lam + 2 * √n * K) hcoef_nn
    have hs_σ : s * σ⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hσ₀]; exact hs.2.le
    have hμs_le : μ₀ * s * σ⁻¹ ≤ μ₀ := by
      calc μ₀ * s * σ⁻¹ = μ₀ * (s * σ⁻¹) := by ring
        _ ≤ μ₀ * 1 := mul_le_mul_of_nonneg_left hs_σ hμ₀
        _ = μ₀ := mul_one _
    calc coef_sq * (2 * (Matrix.of fun i j ↦ a i j q).trace + 2 * ⟪x - x₀, v_q⟫)
        ≤ (2 * M₀ * σ⁻¹ + μ₀ * s * σ⁻¹) * (2 * n * Lam + 2 * √n * K) := by
          dsimp [coef_sq] at hprod_le; linarith
      _ ≤ (2 * M₀ * σ⁻¹ + μ₀) * (2 * n * Lam + 2 * √n * K) :=
          mul_le_mul_of_nonneg_right (by linarith)
            (by linarith [mul_nonneg (Real.sqrt_nonneg n) hK])
      _ = C_a * σ⁻¹ * M₀ + μ₀ * (2 * n * Lam + 2 * √n * K) := by dsimp [C_a]; ring
  have hc_abs : |c q| ≤ K := by
    simpa [Real.norm_eq_abs] using (HolderSpace.norm_apply_le c q).trans hcK
  have hc_sub_np : c q - K ≤ 0 := by linarith [(abs_le.1 hc_abs).2]
  have hc_sub_ge : -2 * K ≤ c q - K := by linarith [(abs_le.1 hc_abs).1]
  have hΦ_ge : -μ₀ ≤ Φ s x := by
    have hμ_term : μ₀ * s * (1 - σ⁻¹ * ‖x - x₀‖ ^ 2) ≤ μ₀ := by
      calc μ₀ * s * (1 - σ⁻¹ * ‖x - x₀‖ ^ 2)
          ≤ μ₀ * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left (hs.2.le.trans hσ₁) hμ₀) h1_sub_le1
            h1_sub_nn (by positivity)
        _ = μ₀ := by ring
    dsimp [Φ]; linarith [show 0 ≤ M₀ + 2 * M₀ * σ⁻¹ * ‖x - x₀‖ ^ 2 by positivity]
  have hzero_term : (c q - K) * Φ s x ≤ 2 * K * μ₀ := by
    rcases le_or_gt 0 (Φ s x) with hΦ_nn | hΦ_neg
    · linarith [mul_nonpos_of_nonpos_of_nonneg hc_sub_np hΦ_nn, mul_nonneg hK hμ₀]
    · calc (c q - K) * Φ s x = (K - c q) * (-Φ s x) := by ring
        _ ≤ (2 * K) * μ₀ := mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
        _ = 2 * K * μ₀ := by ring
  have hdt_ge : -μ₀ ≤ deriv (fun r ↦ Φ r x) s := by rw [hderiv_Φ]; nlinarith
  rw [hsp_Φ]; dsimp [C_b]; linarith

private lemma point_euclideanParabolicOperatorL_le_cylinder_barrier
    {t₀ t₁ σ lam Lam K M₀ H_f : ℝ} {ht : t₀ < t₁} (hα₁ : α < 1)
    (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) (hσt : σ ≤ t₁ - t₀) (hK : 0 ≤ K) (hM₀ : 0 ≤ M₀) (hHf0 : 0 ≤ H_f)
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    {b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    {c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    (ha : IsUniformlyParabolic a lam Lam) (hbK : ∀ i, ‖b i‖ ≤ K) (hcK : ‖c‖ ≤ K)
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht)
    (hwM : ‖valueL w‖ ≤ M₀)
    (hwH : (nnHolderNorm α (euclideanParabolicOperatorL hα₁.le a b c w :
      slab (E := EuclideanSpace ℝ ι) t₀ t₁ → ℝ) : ℝ) ≤ H_f)
    (p : slab (E := EuclideanSpace ℝ ι) t₀ t₁) :
    let n : ℝ := Fintype.card ι
    let C_a : ℝ := 4 * n * Lam + 4 * √n * K
    let C_b : ℝ := 1 + 2 * n * Lam + 2 * √n * K + 2 * K
    euclideanParabolicOperatorL hα₁.le a b c w p ≤
      3 * σ ^ ((α : ℝ) / 2) * H_f + Real.exp K * (C_a + 2 * C_b) * σ⁻¹ * M₀ := by
  intro n C_a C_b
  have hnLam : 0 ≤ n * Lam := ha.card_mul_Lam_nonneg ht.le
  have hCa0 : 0 ≤ C_a := by dsimp [C_a]; linarith [mul_nonneg (Real.sqrt_nonneg n) hK]
  have hCb1 : 1 ≤ C_b := by dsimp [C_b]; linarith [mul_nonneg (Real.sqrt_nonneg n) hK]
  have hCb0 : 0 < C_b := zero_lt_one.trans_le hCb1
  set f_w := euclideanParabolicOperatorL hα₁.le a b c w
  set m₀ := f_w p - 3 * σ ^ ((α : ℝ) / 2) * H_f
  rcases le_or_gt m₀ 0 with hm₀_np | hm₀_pos
  · exact (by dsimp [m₀] at hm₀_np; linarith : f_w p ≤ 3 * σ ^ ((α : ℝ) / 2) * H_f).trans
      (le_add_of_nonneg_right (by positivity))
  · set x₀ := (p : ParabolicSpaceTime (EuclideanSpace ℝ ι)).space
    set t_sharp := (p : ParabolicSpaceTime (EuclideanSpace ℝ ι)).time
    obtain ⟨ht_sharp_l, _⟩ := mem_Icc.1 (mem_slab.1 p.property)
    set t_star := min t_sharp (t₁ - σ)
    have ht_star_l : t₀ ≤ t_star := le_min ht_sharp_l (by linarith)
    have ht_star_u : t_star + σ ≤ t₁ := by linarith [min_le_right t_sharp (t₁ - σ)]
    set B_set : Set (EuclideanSpace ℝ ι) := closedBall x₀ √σ
    have h_fw_cyl : ∀ ⦃s : ℝ⦄ (hs : s ∈ Ioo 0 σ) ⦃x : EuclideanSpace ℝ ι⦄, x ∈ B_set →
        m₀ ≤ f_w (slabMk x ⟨s + t_star, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩) :=
      fun _ hs _ hx ↦ cylinder_osc_lower_bound hα₁.le hσ₀ hHf0 f_w hwH p hs hx ht_star_l ht_star_u
    set μ₀ : ℝ := (Real.exp (-K) * m₀ - C_a * σ⁻¹ * M₀) / C_b
    by_cases hμ₀_le : μ₀ ≤ 2 * σ⁻¹ * M₀
    · have h1 := (div_le_iff₀ hCb0).1 hμ₀_le
      have hmul := mul_le_mul_of_nonneg_left
        (by linarith : Real.exp (-K) * m₀ ≤ (C_a + 2 * C_b) * σ⁻¹ * M₀) (Real.exp_pos K).le
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
      dsimp [m₀] at hmul; linarith
    · push Not at hμ₀_le
      have hμ₀_pos : 0 < μ₀ := lt_of_le_of_lt (by positivity) hμ₀_le
      set v_tilde : ℝ → EuclideanSpace ℝ ι → ℝ :=
        fun r y ↦ -Real.exp (-(K * r)) * w (slabMk y (projIcc t₀ t₁ ht.le (r + t_star)))
      set Φ : ℝ → EuclideanSpace ℝ ι → ℝ :=
        fun r y ↦ M₀ + 2 * M₀ * σ⁻¹ * ‖y - x₀‖ ^ 2 - μ₀ * r * (1 - σ⁻¹ * ‖y - x₀‖ ^ 2)
      have hv_abs : ∀ r y, 0 ≤ r → |v_tilde r y| ≤ M₀ := fun r y hr ↦ by
        dsimp [v_tilde]; rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul (Real.exp_le_one_iff.2 (by nlinarith))
          (by simpa [Real.norm_eq_abs] using ((valueL w).norm_coe_le_norm _).trans hwM)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hv_cont : Continuous (Function.uncurry v_tilde) := by
        have hw_cont : Continuous fun z : ℝ × EuclideanSpace ℝ ι ↦
            w (slabMk z.2 (projIcc t₀ t₁ ht.le (z.1 + t_star))) :=
          (valueL w).continuous.comp (continuous_slabMk.comp (continuous_snd.prodMk
            ((continuous_projIcc (h := ht.le)).comp (continuous_fst.add continuous_const))))
        exact (((Real.continuous_exp.comp (continuous_fst.const_mul K).neg).neg).mul hw_cont).congr
          fun ⟨r, y⟩ ↦ rfl
      have hΦ_cont : Continuous (Function.uncurry Φ) := by
        dsimp [Function.uncurry, Φ]
        have hns : Continuous fun z : ℝ × EuclideanSpace ℝ ι ↦ ‖z.2 - x₀‖ ^ 2 :=
          ((continuous_snd.sub continuous_const).norm).pow 2
        fun_prop
      have hcomp :=
        PDE.le_of_deriv_sub_sum_mul_fderiv_fderiv_add_fderiv_add_mul_le_of_le_parabolicBoundary
          (K := B_set) (T := σ)
          (a := fun r y ↦ Matrix.of fun i j ↦ a i j (slabMk y (projIcc t₀ t₁ ht.le (r + t_star))))
          (b := fun r y ↦ ∑ i, b i (slabMk y (projIcc t₀ t₁ ht.le (r + t_star))) •
            EuclideanSpace.single i 1)
          (c := fun r y ↦ c (slabMk y (projIcc t₀ t₁ ht.le (r + t_star))) - K)
          (γ := 0) (u := v_tilde) (v := Φ)
          (isCompact_closedBall x₀ √σ)
          (fun r _ y _ ξ ↦ ha.nonneg_quadraticForm _ ξ)
          (fun r _ y _ ↦ by
            let q_ry := slabMk y (projIcc t₀ t₁ ht.le (r + t_star))
            have hc_q : c q_ry ≤ K := (le_abs_self (c q_ry)).trans
              ((Real.norm_eq_abs _ ▸ HolderSpace.norm_apply_le c q_ry).trans hcK)
            linarith)
          hv_cont.continuousOn hΦ_cont.continuousOn
          (fun r _ y _ ↦ (((w.contDiff_spatialSlice _).const_smul
            (-Real.exp (-(K * r)))).contDiffAt))
          (fun r _ y _ ↦ by
            have hΦ_cd : ContDiff ℝ 2 (Φ r) := by
              have hΦ_eq : Φ r = fun z ↦ (M₀ - μ₀ * r) +
                  ((2 * M₀ + μ₀ * r) * σ⁻¹) * ‖z - x₀‖ ^ 2 := by funext z; dsimp [Φ]; ring
              rw [hΦ_eq]
              exact contDiff_const.add
                (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))
            exact hΦ_cd.contDiffAt)
          (fun r hr y _ ↦ by
            have hr_t₀ : t₀ < r + t_star := by linarith [hr.1]
            have hr_t₁ : r + t_star < t₁ := by linarith [hr.2]
            have hd_w := ((w.hasTimeDerivWithinAt y
              ⟨r + t_star, ⟨hr_t₀.le, hr_t₁.le⟩⟩).hasDerivAt (Icc_mem_nhds hr_t₀ hr_t₁))
            rw [timeExtension_def] at hd_w
            exact (((((hasDerivAt_id' r).const_mul K).fun_neg).exp.fun_neg).fun_mul
              (hd_w.comp_add_const r t_star)).differentiableAt)
          (fun r _ y _ ↦ by dsimp [Φ]; fun_prop)
          (fun s hs x hx ↦ by
            have hs_t₀ : t₀ < s + t_star := by linarith [hs.1]
            have hs_t₁ : s + t_star < t₁ := by linarith [hs.2]
            have hproj_s : projIcc t₀ t₁ ht.le (s + t_star) =
                ⟨s + t_star, ⟨hs_t₀.le, hs_t₁.le⟩⟩ := projIcc_of_mem ht.le ⟨hs_t₀.le, hs_t₁.le⟩
            have hsub := shifted_neg_exp_subsolution hα₁.le hK hσ₁ ht_star_l ht_star_u
              hm₀_pos.le w hs (h_fw_cyl hs (interior_subset hx))
            have hsup := cylinder_barrier_supersolution ht hσ₀ hσ₁ hK hM₀ hμ₀_pos.le
              ht_star_l ht_star_u ha hbK hcK x₀ hs hx
            dsimp only at hsub hsup
            have hμ_eq : -(C_a * σ⁻¹ * M₀ + μ₀ * C_b) = -Real.exp (-K) * m₀ := by
              dsimp [μ₀]; rw [div_mul_cancel₀ _ hCb0.ne']; ring
            simp only [hproj_s, Matrix.of_apply]
            exact hsub.trans (hμ_eq ▸ hsup))
          (fun x _ ↦ (le_abs_self _).trans ((hv_abs 0 x le_rfl).trans (by
            dsimp [Φ]; rw [mul_zero, zero_mul, sub_zero]
            linarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * M₀) (inv_nonneg.2 hσ₀.le))
              (sq_nonneg ‖x - x₀‖)])))
          (fun r hr x hx_fr ↦ by
            rw [frontier_closedBall x₀ (Real.sqrt_pos.2 hσ₀).ne'] at hx_fr
            have hx_sq : ‖x - x₀‖ ^ 2 = σ := by
              have hxm : ‖x - x₀‖ = √σ := by simpa [dist_eq_norm] using mem_sphere.1 hx_fr
              rw [hxm, Real.sq_sqrt hσ₀.le]
            have hΦ_fr : Φ r x = 3 * M₀ := by
              dsimp [Φ]
              rw [hx_sq, inv_mul_cancel₀ hσ₀.ne', sub_self, mul_zero, sub_zero,
                show 2 * M₀ * σ⁻¹ * σ = 2 * M₀ * (σ⁻¹ * σ) by ring,
                inv_mul_cancel₀ hσ₀.ne', mul_one]
              ring
            rw [hΦ_fr]; linarith [(le_abs_self _).trans (hv_abs r x hr.1)])
      have htop := hcomp ⟨hσ₀.le, le_rfl⟩ (mem_closedBall_self (Real.sqrt_nonneg σ))
      have hΦ_top : Φ σ x₀ = M₀ - μ₀ * σ := by dsimp [Φ]; rw [sub_self, norm_zero]; ring
      rw [hΦ_top] at htop
      have hcontra : μ₀ * σ ≤ 2 * M₀ := by linarith [neg_le_of_abs_le (hv_abs σ x₀ hσ₀.le)]
      have hm := mul_le_mul_of_nonneg_left hcontra (inv_nonneg.2 hσ₀.le)
      rw [show σ⁻¹ * (μ₀ * σ) = μ₀ * (σ⁻¹ * σ) by ring, inv_mul_cancel₀ hσ₀.ne', mul_one,
        show σ⁻¹ * (2 * M₀) = 2 * σ⁻¹ * M₀ by ring] at hm
      linarith

/-- **Parabolic cylinder barrier bound on `‖(P u).toBoundedContinuousFunction‖`.** On
`ℝⁿ × [t₀, t₁]` at any scale `0 < σ ≤ min 1 (t₁ - t₀)`, comparing `±exp (-K * (t - t_*)) * u` on
parabolic cylinders `closedBall x₀ √σ × [t_*, t_* + σ]` against the quadratic barrier
`M₀ + 2 * M₀ * σ⁻¹ * ‖x - x₀‖ ^ 2 - μ₀ * (t - t_*) * (1 - σ⁻¹ * ‖x - x₀‖ ^ 2)` via the bounded
cylinder comparison principle controls `σ ^ (-α / 2) * ‖(P u).toBoundedContinuousFunction‖` by
`3 * [P u]_{α, par} + exp K * (C_a + 2 * C_b) * σ ^ (-(1 + α / 2)) * ‖valueL u‖`. -/
theorem rpow_neg_mul_norm_euclideanParabolicOperatorL_le
    {t₀ t₁ σ lam Lam K : ℝ} {ht : t₀ < t₁} (hα₁ : α < 1)
    (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) (hσt : σ ≤ t₁ - t₀) (hK : 0 ≤ K)
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    {b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    {c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    (ha : IsUniformlyParabolic a lam Lam) (hbK : ∀ i, ‖b i‖ ≤ K) (hcK : ‖c‖ ≤ K)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht) :
    let n : ℝ := Fintype.card ι
    let C_a : ℝ := 4 * n * Lam + 4 * √n * K
    let C_b : ℝ := 1 + 2 * n * Lam + 2 * √n * K + 2 * K
    σ ^ (-(α : ℝ) / 2) *
        ‖(euclideanParabolicOperatorL hα₁.le a b c u).toBoundedContinuousFunction‖ ≤
      3 * (nnHolderNorm α (euclideanParabolicOperatorL hα₁.le a b c u :
        slab (E := EuclideanSpace ℝ ι) t₀ t₁ → ℝ) : ℝ) +
      Real.exp K * (C_a + 2 * C_b) * σ ^ (-(1 + (α : ℝ) / 2)) * ‖valueL u‖ := by
  intro n C_a C_b
  have hnLam : 0 ≤ n * Lam := ha.card_mul_Lam_nonneg ht.le
  have hCa0 : 0 ≤ C_a := by dsimp [C_a]; linarith [mul_nonneg (Real.sqrt_nonneg n) hK]
  have hCb1 : 1 ≤ C_b := by dsimp [C_b]; linarith [mul_nonneg (Real.sqrt_nonneg n) hK]
  set M₀ := ‖valueL u‖
  have hM₀ : 0 ≤ M₀ := norm_nonneg _
  set H_f : ℝ := (nnHolderNorm α (euclideanParabolicOperatorL hα₁.le a b c u :
    slab (E := EuclideanSpace ℝ ι) t₀ t₁ → ℝ) : ℝ)
  have hHf0 : 0 ≤ H_f := NNReal.coe_nonneg _
  have hH_neg : (nnHolderNorm α (euclideanParabolicOperatorL hα₁.le a b c (-u) :
      slab (E := EuclideanSpace ℝ ι) t₀ t₁ → ℝ) : ℝ) ≤ H_f := by
    set f_u := euclideanParabolicOperatorL hα₁.le a b c u
    have hH : HolderWith (nnHolderNorm α (f_u : slab (E := EuclideanSpace ℝ ι) t₀ t₁ → ℝ)) α
        (euclideanParabolicOperatorL hα₁.le a b c (-u) :
          slab (E := EuclideanSpace ℝ ι) t₀ t₁ → ℝ) := fun q₁ q₂ ↦ by
      rw [map_neg, HolderSpace.neg_apply, HolderSpace.neg_apply, edist_neg_neg]
      exact f_u.holderWith q₁ q₂
    exact NNReal.coe_le_coe.2 hH.nnholderNorm_le
  have hsup_f : ‖(euclideanParabolicOperatorL hα₁.le a b c u).toBoundedContinuousFunction‖ ≤
      3 * σ ^ ((α : ℝ) / 2) * H_f + Real.exp K * (C_a + 2 * C_b) * σ⁻¹ * M₀ := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun p ↦ ?_
    rw [HolderSpace.toBoundedContinuousFunction_apply, Real.norm_eq_abs]
    have h_pos := point_euclideanParabolicOperatorL_le_cylinder_barrier hα₁ hσ₀ hσ₁ hσt hK hM₀
      hHf0 ha hbK hcK u le_rfl le_rfl p
    have h_neg := point_euclideanParabolicOperatorL_le_cylinder_barrier hα₁ hσ₀ hσ₁ hσt hK hM₀
      hHf0 ha hbK hcK (-u) (by rw [map_neg, norm_neg]) hH_neg p
    dsimp only at h_pos h_neg
    rw [map_neg, HolderSpace.neg_apply] at h_neg
    exact abs_le.2 ⟨by linarith, h_pos⟩
  have hmul := mul_le_mul_of_nonneg_left hsup_f (Real.rpow_nonneg hσ₀.le (-(α : ℝ) / 2))
  have hcancel1 : σ ^ (-(α : ℝ) / 2) * (3 * σ ^ ((α : ℝ) / 2) * H_f) = 3 * H_f := by
    rw [show σ ^ (-(α : ℝ) / 2) * (3 * σ ^ ((α : ℝ) / 2) * H_f) =
      3 * (σ ^ (-(α : ℝ) / 2) * σ ^ ((α : ℝ) / 2)) * H_f by ring,
      ← Real.rpow_add hσ₀, show -(α : ℝ) / 2 + (α : ℝ) / 2 = 0 by ring, Real.rpow_zero, mul_one]
  have hcancel2 : σ ^ (-(α : ℝ) / 2) * (Real.exp K * (C_a + 2 * C_b) * σ⁻¹ * M₀) =
      Real.exp K * (C_a + 2 * C_b) * σ ^ (-(1 + (α : ℝ) / 2)) * M₀ := by
    have hpow : σ ^ (-(α : ℝ) / 2) * σ⁻¹ = σ ^ (-(1 + (α : ℝ) / 2)) := by
      rw [← Real.rpow_neg_one σ, ← Real.rpow_add hσ₀]; congr 1; ring
    calc σ ^ (-(α : ℝ) / 2) * (Real.exp K * (C_a + 2 * C_b) * σ⁻¹ * M₀)
        = Real.exp K * (C_a + 2 * C_b) * (σ ^ (-(α : ℝ) / 2) * σ⁻¹) * M₀ := by ring
      _ = Real.exp K * (C_a + 2 * C_b) * σ ^ (-(1 + (α : ℝ) / 2)) * M₀ := by rw [hpow]
  linarith

end CylinderBarrier

end TauCeti.ParabolicC2HolderSpace
