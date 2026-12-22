/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.Harnack.Basic
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Interior gradient and higher-derivative bounds for harmonic functions

Let `E` be a finite-dimensional real inner product space of dimension `n = Module.finrank ℝ E`.
This module establishes interior gradient and higher-order Fréchet derivative bounds for
harmonic functions on balls in `E`, together with an upper half-space estimate for the gradient
of the Laplacian of the logarithm of a positive harmonic function:

* `InnerProductSpace.HarmonicOnNhd.norm_fderiv_le_of_abs_le`: if `u : E → ℝ` is harmonic on a
  neighbourhood of `Metric.closedBall z₀ r` (`0 < r`) and satisfies `|u z| ≤ M` on
  `Metric.closedBall z₀ r`, then
  `‖fderiv ℝ u z₀‖ ≤ 4 * (Module.finrank ℝ E + 1) * M / r`.
* `InnerProductSpace.HarmonicOnNhd.norm_fderiv_le_div_mul`,
  `InnerProductSpace.HarmonicOnNhd.norm_fderiv_fderiv_le_div_mul`, and
  `InnerProductSpace.HarmonicOnNhd.norm_iteratedFDeriv_three_le_div_mul`: combining the bounded
  gradient estimate with Harnack's inequality on shrinking balls yields interior bounds of order
  `v z₀ / r`, `v z₀ / r ^ 2`, and `v z₀ / r ^ 3` for positive harmonic functions `v` on
  `Metric.closedBall z₀ r`.
* `InnerProductSpace.HarmonicOnNhd.laplacian_log_eq` and
  `InnerProductSpace.HarmonicOnNhd.norm_fderiv_laplacian_log_le`: for a positive harmonic function
  `v` on the upper half-space `{z : EuclideanSpace ℝ (Fin (d + 1)) | 0 < z (Fin.last d)}`,
  `Δ (fun w ↦ Real.log (v w)) z = - ‖fderiv ℝ v z‖ ^ 2 / v z ^ 2` and
  `z (Fin.last d) ^ 3 * ‖fderiv ℝ (Δ (fun w ↦ Real.log (v w))) z‖ ≤ C` for a positive constant
  `C` depending only on `d`.

## Main declarations

* `InnerProductSpace.HarmonicOnNhd.norm_fderiv_le_of_abs_le`
* `InnerProductSpace.HarmonicOnNhd.norm_fderiv_le_div_mul`
* `InnerProductSpace.HarmonicOnNhd.norm_fderiv_fderiv_le_div_mul`
* `InnerProductSpace.HarmonicOnNhd.norm_iteratedFDeriv_three_le_div_mul`
* `InnerProductSpace.HarmonicOnNhd.laplacian_log_eq`
* `InnerProductSpace.HarmonicOnNhd.norm_fderiv_laplacian_log_le`

## References

* José G. Llorente, Artur Nicolau, *The Law of the iterated logaritm for smooth functions*,
  arXiv:2605.20018 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace InnerProductSpace

open Filter MeasureTheory Metric Module Topology
open scoped InnerProductSpace Gradient Laplacian

section BallBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Symmetric-difference bound for averages of a bounded harmonic function on two balls of
radius `r / 2` inside `closedBall z₀ r`. -/
private lemma abs_sub_le_of_harmonicOnNhd_closedBall {u : E → ℝ} {z₀ z₁ z₂ : E} {r M : ℝ}
    (hu : HarmonicOnNhd u (closedBall z₀ r)) (hr : 0 < r)
    (hM : ∀ z ∈ closedBall z₀ r, |u z| ≤ M)
    (hz₁ : z₁ ∈ ball z₀ (r / 4)) (hz₂ : z₂ ∈ ball z₀ (r / 4))
    (hd : 0 < dist z₁ z₂) :
    |u z₂ - u z₁| ≤
      M * ((r / 2 + dist z₁ z₂) ^ finrank ℝ E - (r / 2 - dist z₁ z₂) ^ finrank ℝ E) /
        (r / 2) ^ finrank ℝ E := by
  borelize E
  set μ : Measure E := Measure.addHaar
  set ρ : ℝ := r / 2
  set d : ℝ := dist z₁ z₂
  have hρ : 0 < ρ := by positivity
  have hdρ : d < ρ := by
    have h₁ : dist z₁ z₀ < r / 4 := mem_ball.mp hz₁
    have h₂ : dist z₂ z₀ < r / 4 := mem_ball.mp hz₂
    have htri : d ≤ dist z₁ z₀ + dist z₂ z₀ := dist_triangle_right z₁ z₂ z₀
    dsimp only [d, ρ]
    linarith
  have hsub₁ : closedBall z₁ ρ ⊆ closedBall z₀ r := by
    refine closedBall_subset_closedBall' ?_
    have : dist z₁ z₀ < r / 4 := mem_ball.mp hz₁
    dsimp only [ρ]
    linarith
  have hsub₂ : closedBall z₂ ρ ⊆ closedBall z₀ r := by
    refine closedBall_subset_closedBall' ?_
    have : dist z₂ z₀ < r / 4 := mem_ball.mp hz₂
    dsimp only [ρ]
    linarith
  have hint_all : IntegrableOn u (closedBall z₀ r) μ :=
    hu.contDiffOn.continuousOn.integrableOn_compact (isCompact_closedBall z₀ r)
  have hint₁ : IntegrableOn u (ball z₁ ρ) μ :=
    hint_all.mono_set (ball_subset_closedBall.trans hsub₁)
  have hint₂ : IntegrableOn u (ball z₂ ρ) μ :=
    hint_all.mono_set (ball_subset_closedBall.trans hsub₂)
  have hm₁ : ∫ x in ball z₁ ρ, u x ∂μ = μ.real (ball 0 ρ) * u z₁ := by
    simpa [smul_eq_mul, Measure.addHaar_real_ball_center] using
      (hu.mono hsub₁).setIntegral_ball_eq (μ := μ)
  have hm₂ : ∫ x in ball z₂ ρ, u x ∂μ = μ.real (ball 0 ρ) * u z₂ := by
    simpa [smul_eq_mul, Measure.addHaar_real_ball_center] using
      (hu.mono hsub₂).setIntegral_ball_eq (μ := μ)
  have hVρ : 0 < μ.real (ball (0 : E) ρ) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos μ 0 hρ).ne' measure_ball_lt_top.ne
  have hV1 : 0 < μ.real (ball (0 : E) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  have hdiff_int :
      ∫ x in ball z₂ ρ, u x ∂μ - ∫ x in ball z₁ ρ, u x ∂μ =
        ∫ x in ball z₂ ρ \ ball z₁ ρ, u x ∂μ - ∫ x in ball z₁ ρ \ ball z₂ ρ, u x ∂μ := by
    have hsplit₂ :
        ∫ x in ball z₂ ρ, u x ∂μ =
          ∫ x in ball z₂ ρ ∩ ball z₁ ρ, u x ∂μ + ∫ x in ball z₂ ρ \ ball z₁ ρ, u x ∂μ := by
      rw [← setIntegral_union disjoint_inf_sdiff (measurableSet_ball.diff measurableSet_ball)
        (hint₂.mono_set Set.inter_subset_left) (hint₂.mono_set Set.sdiff_subset),
        Set.inter_union_sdiff]
    have hsplit₁ :
        ∫ x in ball z₁ ρ, u x ∂μ =
          ∫ x in ball z₁ ρ ∩ ball z₂ ρ, u x ∂μ + ∫ x in ball z₁ ρ \ ball z₂ ρ, u x ∂μ := by
      rw [← setIntegral_union disjoint_inf_sdiff (measurableSet_ball.diff measurableSet_ball)
        (hint₁.mono_set Set.inter_subset_left) (hint₁.mono_set Set.sdiff_subset),
        Set.inter_union_sdiff]
    rw [hsplit₂, hsplit₁, Set.inter_comm (ball z₁ ρ) (ball z₂ ρ)]
    ring
  have hsub_diff₂ : ball z₂ ρ \ ball z₁ ρ ⊆ ball z₁ (ρ + d) \ ball z₁ ρ := by
    intro x hx
    rw [Set.mem_sdiff, mem_ball, mem_ball] at hx ⊢
    refine ⟨?_, hx.2⟩
    have : dist x z₁ ≤ dist x z₂ + dist z₂ z₁ := dist_triangle x z₂ z₁
    rw [dist_comm z₂ z₁] at this
    linarith [hx.1]
  have hsub_diff₁ : ball z₁ ρ \ ball z₂ ρ ⊆ ball z₁ ρ \ ball z₁ (ρ - d) := by
    intro x hx
    rw [Set.mem_sdiff, mem_ball, mem_ball] at hx ⊢
    refine ⟨hx.1, ?_⟩
    have : dist x z₂ ≤ dist x z₁ + dist z₁ z₂ := dist_triangle x z₁ z₂
    linarith [hx.2]
  have hM0 : 0 ≤ M := (abs_nonneg (u z₀)).trans (hM z₀ (mem_closedBall_self hr.le))
  have hbnd₂ :
      ‖∫ x in ball z₂ ρ \ ball z₁ ρ, u x ∂μ‖ ≤
        M * (μ.real (ball 0 1) * ((ρ + d) ^ finrank ℝ E - ρ ^ finrank ℝ E)) := by
    have hfin₂ : μ (ball z₁ (ρ + d) \ ball z₁ ρ) ≠ ⊤ :=
      ((measure_ball_lt_top (μ := μ)).trans_le' (measure_mono Set.sdiff_subset)).ne
    calc
      ‖∫ x in ball z₂ ρ \ ball z₁ ρ, u x ∂μ‖ ≤
          ∫ x in ball z₂ ρ \ ball z₁ ρ, ‖u x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in ball z₂ ρ \ ball z₁ ρ, M ∂μ := by
        refine setIntegral_mono_on (hint₂.mono_set Set.sdiff_subset).norm
          (integrableOn_const (hs := ((measure_ball_lt_top (μ := μ)).trans_le'
            (measure_mono Set.sdiff_subset)).ne))
          (measurableSet_ball.diff measurableSet_ball) fun x hx ↦ ?_
        simpa [Real.norm_eq_abs] using hM x (hsub₂ (ball_subset_closedBall hx.1))
      _ = M * μ.real (ball z₂ ρ \ ball z₁ ρ) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ M * μ.real (ball z₁ (ρ + d) \ ball z₁ ρ) :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsub_diff₂ hfin₂) hM0
      _ = M * (μ.real (ball 0 1) * ((ρ + d) ^ finrank ℝ E - ρ ^ finrank ℝ E)) := by
        rw [measureReal_sdiff (μ := μ) (ball_subset_ball (by linarith))
          measurableSet_ball (measure_ball_lt_top (μ := μ)).ne,
          μ.addHaar_real_ball_of_pos z₁ (by linarith),
          μ.addHaar_real_ball_of_pos z₁ hρ]
        ring
  have hbnd₁ :
      ‖∫ x in ball z₁ ρ \ ball z₂ ρ, u x ∂μ‖ ≤
        M * (μ.real (ball 0 1) * (ρ ^ finrank ℝ E - (ρ - d) ^ finrank ℝ E)) := by
    have hfin₁ : μ (ball z₁ ρ \ ball z₁ (ρ - d)) ≠ ⊤ :=
      ((measure_ball_lt_top (μ := μ)).trans_le' (measure_mono Set.sdiff_subset)).ne
    calc
      ‖∫ x in ball z₁ ρ \ ball z₂ ρ, u x ∂μ‖ ≤
          ∫ x in ball z₁ ρ \ ball z₂ ρ, ‖u x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in ball z₁ ρ \ ball z₂ ρ, M ∂μ := by
        refine setIntegral_mono_on (hint₁.mono_set Set.sdiff_subset).norm
          (integrableOn_const (hs := ((measure_ball_lt_top (μ := μ)).trans_le'
            (measure_mono Set.sdiff_subset)).ne))
          (measurableSet_ball.diff measurableSet_ball) fun x hx ↦ ?_
        simpa [Real.norm_eq_abs] using hM x (hsub₁ (ball_subset_closedBall hx.1))
      _ = M * μ.real (ball z₁ ρ \ ball z₂ ρ) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ M * μ.real (ball z₁ ρ \ ball z₁ (ρ - d)) :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsub_diff₁ hfin₁) hM0
      _ = M * (μ.real (ball 0 1) * (ρ ^ finrank ℝ E - (ρ - d) ^ finrank ℝ E)) := by
        rw [measureReal_sdiff (μ := μ) (ball_subset_ball (by linarith))
          measurableSet_ball (measure_ball_lt_top (μ := μ)).ne,
          μ.addHaar_real_ball_of_pos z₁ hρ,
          μ.addHaar_real_ball_of_pos z₁ (by linarith)]
        ring
  have htotal :
      μ.real (ball 0 ρ) * |u z₂ - u z₁| ≤
        M * μ.real (ball 0 1) * ((ρ + d) ^ finrank ℝ E - (ρ - d) ^ finrank ℝ E) := by
    have h1 : μ.real (ball 0 ρ) * |u z₂ - u z₁| =
        ‖∫ x in ball z₂ ρ, u x ∂μ - ∫ x in ball z₁ ρ, u x ∂μ‖ := by
      rw [hm₂, hm₁, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos hVρ]
    rw [h1, hdiff_int]
    calc
      ‖∫ x in ball z₂ ρ \ ball z₁ ρ, u x ∂μ - ∫ x in ball z₁ ρ \ ball z₂ ρ, u x ∂μ‖ ≤
          ‖∫ x in ball z₂ ρ \ ball z₁ ρ, u x ∂μ‖ +
            ‖∫ x in ball z₁ ρ \ ball z₂ ρ, u x ∂μ‖ := norm_sub_le _ _
      _ ≤ M * (μ.real (ball 0 1) * ((ρ + d) ^ finrank ℝ E - ρ ^ finrank ℝ E)) +
            M * (μ.real (ball 0 1) * (ρ ^ finrank ℝ E - (ρ - d) ^ finrank ℝ E)) :=
          add_le_add hbnd₂ hbnd₁
      _ = M * μ.real (ball 0 1) * ((ρ + d) ^ finrank ℝ E - (ρ - d) ^ finrank ℝ E) := by ring
  rw [μ.addHaar_real_ball_of_pos 0 hρ] at htotal
  rw [le_div_iff₀ (by positivity)]
  have hmul :
      μ.real (ball 0 1) * (|u z₂ - u z₁| * ρ ^ finrank ℝ E) ≤
        μ.real (ball 0 1) * (M * ((ρ + d) ^ finrank ℝ E - (ρ - d) ^ finrank ℝ E)) := by
    linarith [htotal]
  exact le_of_mul_le_mul_left hmul hV1

/-- **Interior first-derivative bound for bounded harmonic functions.** If `u : E → ℝ` is
harmonic on a neighbourhood of `closedBall z₀ r` (`0 < r`) and satisfies `|u z| ≤ M` on
`closedBall z₀ r`, then `‖fderiv ℝ u z₀‖ ≤ 4 * (Module.finrank ℝ E + 1) * M / r`. -/
theorem HarmonicOnNhd.norm_fderiv_le_of_abs_le {u : E → ℝ} {z₀ : E} {r M : ℝ}
    (hu : HarmonicOnNhd u (closedBall z₀ r)) (hr : 0 < r)
    (hM : ∀ z ∈ closedBall z₀ r, |u z| ≤ M) :
    ‖fderiv ℝ u z₀‖ ≤ 4 * (finrank ℝ E + 1) * M / r := by
  have hM0 : 0 ≤ M := (abs_nonneg (u z₀)).trans (hM z₀ (mem_closedBall_self hr.le))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  set e : E := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    simp [e, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  suffices hunit : |fderiv ℝ u z₀ e| ≤ 4 * (finrank ℝ E + 1) * M / r by
    have hv_eq : v = ‖v‖ • e := by
      simp [e, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv)]
    conv_lhs => rw [hv_eq]
    rw [map_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg v), mul_comm]
    exact mul_le_mul_of_nonneg_right hunit (norm_nonneg v)
  set ρ : ℝ := r / 2
  set n : ℕ := finrank ℝ E
  have hρ : 0 < ρ := by positivity
  have hline : HasDerivAt (fun t : ℝ ↦ z₀ + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z₀
  have hu_diff : HasFDerivAt u (fderiv ℝ u z₀) (z₀ + (0 : ℝ) • e) := by
    simpa using ((hu z₀ (mem_closedBall_self hr.le)).1.differentiableAt (by decide)).hasFDerivAt
  have hg : HasDerivAt (fun t : ℝ ↦ u (z₀ + t • e)) (fderiv ℝ u z₀ e) 0 :=
    hu_diff.comp_hasDerivAt 0 hline
  have hg_slope :
      Tendsto (fun t : ℝ ↦ |u (z₀ + t • e) - u z₀| / t) (𝓝[>] 0) (𝓝 |fderiv ℝ u z₀ e|) := by
    have h0 := hg.tendsto_slope_zero.abs
    simp only [smul_eq_mul, zero_smul, add_zero, zero_add] at h0
    have h1 : Tendsto (fun t : ℝ ↦ |t⁻¹ * (u (z₀ + t • e) - u z₀)|) (𝓝[>] 0)
        (𝓝 |fderiv ℝ u z₀ e|) :=
      h0.mono_left (nhdsWithin_mono _ fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦ (Set.mem_Ioi.mp ht).ne')
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [abs_mul, abs_inv, abs_of_pos ht, inv_mul_eq_div]
  set φ : ℝ → ℝ := fun t ↦ (ρ + t) ^ n - (ρ - t) ^ n
  have hφ1 : HasDerivAt (fun t : ℝ ↦ (ρ + t) ^ n) ((n : ℝ) * ρ ^ (n - 1)) 0 := by
    have h := (hasDerivAt_pow n (ρ + 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add ρ)
    rw [add_zero, mul_one] at h
    exact h
  have hφ2 : HasDerivAt (fun t : ℝ ↦ (ρ - t) ^ n) (-((n : ℝ) * ρ ^ (n - 1))) 0 := by
    have h := (hasDerivAt_pow n (ρ - 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_sub ρ)
    rw [sub_zero, mul_neg, mul_one] at h
    exact h
  have hφ : HasDerivAt φ (2 * (n : ℝ) * ρ ^ (n - 1)) 0 := by
    convert hφ1.sub hφ2 using 1
    ring
  have hφ_slope :
      Tendsto (fun t : ℝ ↦ M * φ t / (ρ ^ n * t)) (𝓝[>] 0)
        (𝓝 (M / ρ ^ n * (2 * (n : ℝ) * ρ ^ (n - 1)))) := by
    have h0 := hφ.tendsto_slope_zero
    simp only [φ, add_zero, sub_zero, sub_self, smul_eq_mul, zero_add] at h0
    have h1 : Tendsto (fun t : ℝ ↦ M / ρ ^ n * (t⁻¹ * ((ρ + t) ^ n - (ρ - t) ^ n))) (𝓝[>] 0)
        (𝓝 (M / ρ ^ n * (2 * (n : ℝ) * ρ ^ (n - 1)))) :=
      (h0.mono_left (nhdsWithin_mono _ fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦
        (Set.mem_Ioi.mp ht).ne')).const_mul (M / ρ ^ n)
    refine h1.congr fun t ↦ ?_
    dsimp only [φ]
    ring
  have hle_lim : |fderiv ℝ u z₀ e| ≤ M / ρ ^ n * (2 * (n : ℝ) * ρ ^ (n - 1)) := by
    refine le_of_tendsto_of_tendsto hg_slope hφ_slope ?_
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < r / 4)] with t ht
    have hz₁ : z₀ ∈ ball z₀ (r / 4) := mem_ball_self (by positivity)
    have hdist : dist z₀ (z₀ + t • e) = t := by
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht.1, he, mul_one]
    have hz₂ : z₀ + t • e ∈ ball z₀ (r / 4) := by
      rw [mem_ball, dist_comm, hdist]
      exact ht.2
    have hsub := abs_sub_le_of_harmonicOnNhd_closedBall hu hr hM hz₁ hz₂ (hdist.symm ▸ ht.1)
    rw [hdist] at hsub
    calc
      |u (z₀ + t • e) - u z₀| / t ≤ (M * φ t / ρ ^ n) / t :=
        div_le_div_of_nonneg_right hsub ht.1.le
      _ = M * φ t / (ρ ^ n * t) := div_div _ _ _
  refine hle_lim.trans ?_
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp only [hn, Nat.cast_zero, mul_zero, zero_mul]
    positivity
  · have hρn : ρ ^ n = ρ ^ (n - 1) * ρ := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    have heq : M / ρ ^ n * (2 * (n : ℝ) * ρ ^ (n - 1)) = 4 * (n : ℝ) * M / r := by
      rw [hρn]
      dsimp only [ρ]
      field_simp
      ring
    rw [heq]
    gcongr
    linarith

/-- **Interior first-derivative bound for nonnegative harmonic functions.** If `v : E → ℝ` is
harmonic on a neighbourhood of `closedBall z₀ r` (`0 < r`) and nonnegative on `ball z₀ r`, then
`‖fderiv ℝ v z₀‖ ≤ 8 * (Module.finrank ℝ E + 1) * 2 ^ Module.finrank ℝ E * v z₀ / r`. -/
theorem HarmonicOnNhd.norm_fderiv_le_div_mul {v : E → ℝ} {z₀ : E} {r : ℝ}
    (hv : HarmonicOnNhd v (closedBall z₀ r)) (hr : 0 < r)
    (hnonneg : ∀ z ∈ ball z₀ r, 0 ≤ v z) :
    ‖fderiv ℝ v z₀‖ ≤ 8 * (finrank ℝ E + 1) * 2 ^ finrank ℝ E * v z₀ / r := by
  have hv_le : ∀ z ∈ closedBall z₀ (r / 2), |v z| ≤ 2 ^ finrank ℝ E * v z₀ := by
    intro z hz
    have hz_dist : dist z z₀ ≤ r / 2 := mem_closedBall.mp hz
    have hz_ball : z ∈ ball z₀ r := mem_ball.mpr (by linarith)
    rw [abs_of_nonneg (hnonneg z hz_ball)]
    have hhar := hv.le_div_pow_mul_of_nonneg hnonneg (by positivity : 0 < r / 2)
      (by linarith : r / 2 + dist z z₀ ≤ r)
    have htwo : r / (r / 2) = 2 := by field_simp
    rwa [htwo] at hhar
  have h1 := (hv.mono (closedBall_subset_closedBall (by linarith))).norm_fderiv_le_of_abs_le
    (by positivity : 0 < r / 2) hv_le
  refine h1.trans_eq ?_
  ring

/-- **Interior second-derivative bound for nonnegative harmonic functions.** If `v : E → ℝ` is
harmonic on a neighbourhood of `closedBall z₀ r` (`0 < r`) and nonnegative on `ball z₀ r`, then
`‖fderiv ℝ (fderiv ℝ v) z₀‖ ≤
  128 * (Module.finrank ℝ E + 1) ^ 2 * 4 ^ Module.finrank ℝ E * v z₀ / r ^ 2`. -/
theorem HarmonicOnNhd.norm_fderiv_fderiv_le_div_mul {v : E → ℝ} {z₀ : E} {r : ℝ}
    (hv : HarmonicOnNhd v (closedBall z₀ r)) (hr : 0 < r)
    (hnonneg : ∀ z ∈ ball z₀ r, 0 ≤ v z) :
    ‖fderiv ℝ (fderiv ℝ v) z₀‖ ≤
      128 * (finrank ℝ E + 1) ^ 2 * 4 ^ finrank ℝ E * v z₀ / r ^ 2 := by
  have hv0 : 0 ≤ v z₀ := hnonneg z₀ (mem_ball_self hr)
  set n : ℕ := finrank ℝ E
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e₁ ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e₂ ↦ ?_
  set w : E → ℝ := fun y ↦ fderiv ℝ v y e₂
  have hw_harm : HarmonicOnNhd w (closedBall z₀ (r / 2)) :=
    (hv.mono (closedBall_subset_closedBall (by linarith))).fderiv_apply e₂
  have hw_bnd : ∀ z ∈ closedBall z₀ (r / 2),
      |w z| ≤ 16 * (n + 1) * 4 ^ n * v z₀ / r * ‖e₂‖ := by
    intro z hz
    have hz_dist : dist z z₀ ≤ r / 2 := mem_closedBall.mp hz
    have hsub_z : closedBall z (r / 2) ⊆ closedBall z₀ r :=
      closedBall_subset_closedBall' (by linarith)
    have hnonneg_z : ∀ y ∈ ball z (r / 2), 0 ≤ v y :=
      fun y hy ↦ hnonneg y (ball_subset_ball' (by linarith) hy)
    have hgrad_z := (hv.mono hsub_z).norm_fderiv_le_div_mul (by positivity : 0 < r / 2) hnonneg_z
    have hhar := hv.le_div_pow_mul_of_nonneg hnonneg (by positivity : 0 < r / 2)
      (by linarith : r / 2 + dist z z₀ ≤ r)
    have htwo : r / (r / 2) = 2 := by field_simp
    rw [htwo] at hhar
    have hw_le : |w z| ≤ ‖fderiv ℝ v z‖ * ‖e₂‖ := by
      simpa [w, Real.norm_eq_abs] using (fderiv ℝ v z).le_opNorm e₂
    have h4 : (2 : ℝ) ^ n * 2 ^ n = 4 ^ n := by
      rw [← mul_pow]
      norm_num
    calc
      |w z| ≤ ‖fderiv ℝ v z‖ * ‖e₂‖ := hw_le
      _ ≤ (8 * (n + 1) * 2 ^ n * v z / (r / 2)) * ‖e₂‖ := by gcongr
      _ ≤ (8 * (n + 1) * 2 ^ n * (2 ^ n * v z₀) / (r / 2)) * ‖e₂‖ := by gcongr
      _ = 16 * (n + 1) * (2 ^ n * 2 ^ n) * v z₀ / r * ‖e₂‖ := by ring
      _ = 16 * (n + 1) * 4 ^ n * v z₀ / r * ‖e₂‖ := by rw [h4]
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ v) z₀ :=
    ((hv z₀ (mem_closedBall_self hr.le)).1.fderiv_right (m := 1) (by decide)).differentiableAt
      one_ne_zero
  have hw_fderiv : fderiv ℝ w z₀ e₁ = fderiv ℝ (fderiv ℝ v) z₀ e₁ e₂ := by
    have hcomp : HasFDerivAt w
        ((ContinuousLinearMap.apply ℝ ℝ e₂).comp (fderiv ℝ (fderiv ℝ v) z₀)) z₀ :=
      (ContinuousLinearMap.apply ℝ ℝ e₂).hasFDerivAt.comp z₀ hdiff_fd.hasFDerivAt
    simpa using DFunLike.congr_fun hcomp.fderiv e₁
  have h1 := hw_harm.norm_fderiv_le_of_abs_le (by positivity : 0 < r / 2) hw_bnd
  have h2 : |fderiv ℝ w z₀ e₁| ≤ ‖fderiv ℝ w z₀‖ * ‖e₁‖ := by
    simpa [Real.norm_eq_abs] using (fderiv ℝ w z₀).le_opNorm e₁
  rw [← hw_fderiv]
  calc
    |fderiv ℝ w z₀ e₁| ≤ ‖fderiv ℝ w z₀‖ * ‖e₁‖ := h2
    _ ≤ (4 * (n + 1) * (16 * (n + 1) * 4 ^ n * v z₀ / r * ‖e₂‖) / (r / 2)) * ‖e₁‖ := by gcongr
    _ = 128 * (n + 1) ^ 2 * 4 ^ n * v z₀ / r ^ 2 * ‖e₁‖ * ‖e₂‖ := by ring

/-- **Interior third-derivative bound for nonnegative harmonic functions.** If `v : E → ℝ` is
harmonic on a neighbourhood of `closedBall z₀ r` (`0 < r`) and nonnegative on `ball z₀ r`, then
`‖iteratedFDeriv ℝ 3 v z₀‖ ≤
  4096 * (Module.finrank ℝ E + 1) ^ 3 * 8 ^ Module.finrank ℝ E * v z₀ / r ^ 3`. -/
theorem HarmonicOnNhd.norm_iteratedFDeriv_three_le_div_mul {v : E → ℝ} {z₀ : E} {r : ℝ}
    (hv : HarmonicOnNhd v (closedBall z₀ r)) (hr : 0 < r)
    (hnonneg : ∀ z ∈ ball z₀ r, 0 ≤ v z) :
    ‖iteratedFDeriv ℝ 3 v z₀‖ ≤
      4096 * (finrank ℝ E + 1) ^ 3 * 8 ^ finrank ℝ E * v z₀ / r ^ 3 := by
  have hv0 : 0 ≤ v z₀ := hnonneg z₀ (mem_ball_self hr)
  set n : ℕ := finrank ℝ E
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
  set e₀ : E := m 0
  set e₁ : E := m 1
  set e₂ : E := m 2
  set w : E → ℝ := fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ v z e₂) y e₁
  have hw_harm : HarmonicOnNhd w (closedBall z₀ (r / 2)) :=
    ((hv.mono (closedBall_subset_closedBall (by linarith))).fderiv_apply e₂).fderiv_apply e₁
  have hw_bnd : ∀ z ∈ closedBall z₀ (r / 2),
      |w z| ≤ 512 * (n + 1) ^ 2 * 8 ^ n * v z₀ / r ^ 2 * ‖e₁‖ * ‖e₂‖ := by
    intro z hz
    have hz_dist : dist z z₀ ≤ r / 2 := mem_closedBall.mp hz
    have hsub_z : closedBall z (r / 2) ⊆ closedBall z₀ r :=
      closedBall_subset_closedBall' (by linarith)
    have hnonneg_z : ∀ y ∈ ball z (r / 2), 0 ≤ v y :=
      fun y hy ↦ hnonneg y (ball_subset_ball' (by linarith) hy)
    have hhess_z :=
      (hv.mono hsub_z).norm_fderiv_fderiv_le_div_mul (by positivity : 0 < r / 2) hnonneg_z
    have hhar := hv.le_div_pow_mul_of_nonneg hnonneg (by positivity : 0 < r / 2)
      (by linarith : r / 2 + dist z z₀ ≤ r)
    have htwo : r / (r / 2) = 2 := by field_simp
    rw [htwo] at hhar
    have hdiff_fd_z : DifferentiableAt ℝ (fderiv ℝ v) z :=
      ((hv z (hsub_z (mem_closedBall_self (by positivity)))).1.fderiv_right
        (m := 1) (by decide)).differentiableAt one_ne_zero
    have hw_eq_z : w z = fderiv ℝ (fderiv ℝ v) z e₁ e₂ := by
      have hcomp : HasFDerivAt (fun y ↦ fderiv ℝ v y e₂)
          ((ContinuousLinearMap.apply ℝ ℝ e₂).comp (fderiv ℝ (fderiv ℝ v) z)) z :=
        (ContinuousLinearMap.apply ℝ ℝ e₂).hasFDerivAt.comp z hdiff_fd_z.hasFDerivAt
      simpa [w] using DFunLike.congr_fun hcomp.fderiv e₁
    have hw_le : |w z| ≤ ‖fderiv ℝ (fderiv ℝ v) z‖ * ‖e₁‖ * ‖e₂‖ := by
      rw [hw_eq_z, ← Real.norm_eq_abs]
      exact (fderiv ℝ (fderiv ℝ v) z).le_opNorm₂ e₁ e₂
    have h8 : (4 : ℝ) ^ n * 2 ^ n = 8 ^ n := by
      rw [← mul_pow]
      norm_num
    calc
      |w z| ≤ ‖fderiv ℝ (fderiv ℝ v) z‖ * ‖e₁‖ * ‖e₂‖ := hw_le
      _ ≤ (128 * (n + 1) ^ 2 * 4 ^ n * v z / (r / 2) ^ 2) * ‖e₁‖ * ‖e₂‖ := by gcongr
      _ ≤ (128 * (n + 1) ^ 2 * 4 ^ n * (2 ^ n * v z₀) / (r / 2) ^ 2) * ‖e₁‖ * ‖e₂‖ := by gcongr
      _ = 512 * (n + 1) ^ 2 * (4 ^ n * 2 ^ n) * v z₀ / r ^ 2 * ‖e₁‖ * ‖e₂‖ := by ring
      _ = 512 * (n + 1) ^ 2 * 8 ^ n * v z₀ / r ^ 2 * ‖e₁‖ * ‖e₂‖ := by rw [h8]
  have hfd_c2 : ContDiffAt ℝ 2 (fderiv ℝ v) z₀ := by
    let b := stdOrthonormalBasis ℝ E
    have hsum : (fderiv ℝ v) =
        fun y ↦ ∑ i, ContinuousLinearMap.smulRight (toDual ℝ E (b i) : E →L[ℝ] ℝ)
          (fderiv ℝ v y (b i)) := by
      ext y x
      simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
        toDual_apply_apply, smul_eq_mul]
      conv_lhs => rw [← b.sum_repr' x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [hsum]
    refine ContDiffAt.sum fun i _ ↦ ?_
    have hi : ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ v y (b i)) z₀ :=
      ((hv.fderiv_apply (b i)) z₀ (mem_closedBall_self hr.le)).1
    exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E ℝ
      (toDual ℝ E (b i) : E →L[ℝ] ℝ)).contDiff.contDiffAt).comp z₀ hi
  have hdiff2 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 v) z₀ := by
    have hv_c3 : ContDiffAt ℝ (2 + 1 : ℕ) v z₀ :=
      contDiffAt_succ_iff_hasFDerivAt.mpr ⟨fderiv ℝ v,
        ⟨ball z₀ r, ball_mem_nhds z₀ hr, fun y hy ↦
          ((hv y (ball_subset_closedBall hy)).1.differentiableAt (by decide)).hasFDerivAt⟩,
        hfd_c2⟩
    exact (hv_c3.iteratedFDeriv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hw_eventually : (fun y ↦ iteratedFDeriv ℝ 2 v y (Fin.tail m)) =ᶠ[𝓝 z₀] w := by
    filter_upwards [ball_mem_nhds z₀ hr] with y hy
    have hdiff_fd_y : DifferentiableAt ℝ (fderiv ℝ v) y :=
      ((hv y (ball_subset_closedBall hy)).1.fderiv_right (m := 1) (by decide)).differentiableAt
        one_ne_zero
    have hcomp : HasFDerivAt (fun z ↦ fderiv ℝ v z e₂)
        ((ContinuousLinearMap.apply ℝ ℝ e₂).comp (fderiv ℝ (fderiv ℝ v) y)) y :=
      (ContinuousLinearMap.apply ℝ ℝ e₂).hasFDerivAt.comp y hdiff_fd_y.hasFDerivAt
    rw [iteratedFDeriv_two_apply]
    have htail0 : Fin.tail m 0 = e₁ := rfl
    have htail1 : Fin.tail m 1 = e₂ := rfl
    rw [htail0, htail1]
    exact (DFunLike.congr_fun hcomp.fderiv e₁).symm
  have hm_eq : iteratedFDeriv ℝ 3 v z₀ m = fderiv ℝ w z₀ e₀ := by
    have hsucc : iteratedFDeriv ℝ (2 + 1) v z₀ m =
        fderiv ℝ (fun y ↦ iteratedFDeriv ℝ 2 v y (Fin.tail m)) z₀ (m 0) :=
      hdiff2.iteratedFDeriv_succ_apply_left'
    have hf_eq := hw_eventually.fderiv_eq (𝕜 := ℝ)
    simpa [e₀, hf_eq] using hsucc
  have h1 := hw_harm.norm_fderiv_le_of_abs_le (by positivity : 0 < r / 2) hw_bnd
  have h2 : |fderiv ℝ w z₀ e₀| ≤ ‖fderiv ℝ w z₀‖ * ‖e₀‖ := by
    simpa [Real.norm_eq_abs] using (fderiv ℝ w z₀).le_opNorm e₀
  rw [hm_eq, Fin.prod_univ_three]
  calc
    |fderiv ℝ w z₀ e₀| ≤ ‖fderiv ℝ w z₀‖ * ‖e₀‖ := h2
    _ ≤ (4 * (n + 1) * (512 * (n + 1) ^ 2 * 8 ^ n * v z₀ / r ^ 2 * ‖e₁‖ * ‖e₂‖) /
          (r / 2)) * ‖e₀‖ := by gcongr
    _ = 4096 * (n + 1) ^ 3 * 8 ^ n * v z₀ / r ^ 3 * (‖e₀‖ * ‖e₁‖ * ‖e₂‖) := by ring

/-- **Laplacian of the logarithm of a positive harmonic function.** If `v : E → ℝ` is harmonic at
`z` and `0 < v z`, then `Δ (fun w ↦ Real.log (v w)) z = - ‖fderiv ℝ v z‖ ^ 2 / v z ^ 2`. -/
theorem HarmonicOnNhd.laplacian_log_eq {v : E → ℝ} {z : E}
    (hv : HarmonicAt v z) (hv_pos : 0 < v z) :
    Δ (fun w ↦ Real.log (v w)) z = - ‖fderiv ℝ v z‖ ^ 2 / v z ^ 2 := by
  have hlog : ContDiffAt ℝ 2 Real.log (v z) := (Real.contDiffAt_log (n := 2)).mpr hv_pos.ne'
  have hcomp := hlog.laplacian_comp hv.1
  have hΔv : Δ v z = 0 := hv.2.self_of_nhds
  have hgrad_norm : ‖∇ v z‖ = ‖fderiv ℝ v z‖ := by
    rw [← toDual_gradient (𝕜 := ℝ)]
    exact ((toDual ℝ E).norm_map (∇ v z)).symm
  have hderiv2 : deriv (deriv Real.log) (v z) = -(v z ^ 2)⁻¹ := by
    have hev : deriv Real.log =ᶠ[𝓝 (v z)] fun t : ℝ ↦ t⁻¹ :=
      (eventually_ne_nhds hv_pos.ne').mono fun t ht ↦ (Real.hasDerivAt_log ht).deriv
    rw [hev.deriv_eq, (hasDerivAt_inv hv_pos.ne').deriv]
  change Δ (Real.log ∘ v) z = _
  rw [hcomp, hΔv, hgrad_norm, hderiv2]
  ring

end BallBounds

section HalfSpace

/-- **Upper half-space third-order bound for positive harmonic functions.** For every `d : ℕ`,
there exists `C > 0` depending only on `d` such that any positive harmonic function `v` on the
upper half-space `{z : EuclideanSpace ℝ (Fin (d + 1)) | 0 < z (Fin.last d)}` satisfies
`z (Fin.last d) ^ 3 * ‖fderiv ℝ (Δ (fun w ↦ Real.log (v w))) z‖ ≤ C`. -/
theorem HarmonicOnNhd.norm_fderiv_laplacian_log_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ (Fin (d + 1)) → ℝ),
        HarmonicOnNhd v {z | 0 < z (Fin.last d)} →
        (∀ z, 0 < z (Fin.last d) → 0 < v z) →
        ∀ z : EuclideanSpace ℝ (Fin (d + 1)), 0 < z (Fin.last d) →
          z (Fin.last d) ^ 3 * ‖fderiv ℝ (Δ (fun w ↦ Real.log (v w))) z‖ ≤ C := by
  set n : ℕ := finrank ℝ (EuclideanSpace ℝ (Fin (d + 1)))
  refine ⟨24576 * ((n : ℝ) + 1) ^ 3 * 8 ^ n, by positivity, fun v hv hv_pos z hz ↦ ?_⟩
  set y : ℝ := z (Fin.last d)
  have hy : 0 < y := hz
  have hsub_half :
      closedBall z (y / 2) ⊆ {w : EuclideanSpace ℝ (Fin (d + 1)) | 0 < w (Fin.last d)} := by
    intro w hw
    have hdist : dist w z ≤ y / 2 := mem_closedBall.mp hw
    have hcoord : |w (Fin.last d) - z (Fin.last d)| ≤ dist w z := by
      simpa [dist_eq_norm, Real.norm_eq_abs] using
        PiLp.norm_apply_le (p := 2) (w - z) (Fin.last d)
    have h1 := (abs_le.mp (hcoord.trans hdist)).1
    change 0 < w (Fin.last d)
    dsimp only [y] at h1 hy
    linarith
  have hv_ball : HarmonicOnNhd v (closedBall z (y / 2)) := hv.mono hsub_half
  have hv_nonneg : ∀ w ∈ ball z (y / 2), 0 ≤ v w :=
    fun w hw ↦ (hv_pos w (hsub_half (ball_subset_closedBall hw))).le
  have hvy : 0 < v z := hv_pos z hz
  have hev_lap :
      Δ (fun w ↦ Real.log (v w)) =ᶠ[𝓝 z]
        fun w ↦ (-⟪∇ v w, ∇ v w⟫_ℝ) * (v w ^ 2)⁻¹ := by
    filter_upwards [ball_mem_nhds z (by positivity : 0 < y / 2)] with w hw
    have hw_half : 0 < w (Fin.last d) := hsub_half (ball_subset_closedBall hw)
    rw [HarmonicOnNhd.laplacian_log_eq (hv w hw_half) (hv_pos w hw_half),
      real_inner_self_eq_norm_sq, ← toDual_gradient (𝕜 := ℝ),
      (toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).norm_map]
    ring
  rw [hev_lap.fderiv_eq]
  have hv_c2 : ContDiffAt ℝ 2 v z := (hv z hz).1
  have hv_diff : DifferentiableAt ℝ v z := hv_c2.differentiableAt (by decide)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ v) z :=
    (hv_c2.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  let dualSymmCLM :
      StrongDual ℝ (EuclideanSpace ℝ (Fin (d + 1))) →L[ℝ]
        EuclideanSpace ℝ (Fin (d + 1)) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm.toLinearIsometry.toContinuousLinearMap
  have hgrad_eq : ∇ v = fun w ↦ dualSymmCLM (fderiv ℝ v w) := by
    funext w
    rw [← toDual_gradient (𝕜 := ℝ) (f := v) (x := w)]
    exact ((toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm_apply_apply (∇ v w)).symm
  have hgrad_fderiv : HasFDerivAt (∇ v) (dualSymmCLM.comp (fderiv ℝ (fderiv ℝ v) z)) z := by
    rw [hgrad_eq]
    exact dualSymmCLM.hasFDerivAt.comp z hfd_diff.hasFDerivAt
  have hgrad_norm : ‖∇ v z‖ = ‖fderiv ℝ v z‖ := by
    rw [← toDual_gradient (𝕜 := ℝ)]
    exact ((toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).norm_map (∇ v z)).symm
  have hgrad_fderiv_norm : ‖fderiv ℝ (∇ v) z‖ ≤ ‖fderiv ℝ (fderiv ℝ v) z‖ := by
    rw [hgrad_fderiv.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, dualSymmCLM,
      LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.norm_map]
    exact (fderiv ℝ (fderiv ℝ v) z).le_opNorm h
  have hnum_diff : DifferentiableAt ℝ (fun w ↦ -⟪∇ v w, ∇ v w⟫_ℝ) z :=
    (hgrad_fderiv.differentiableAt.inner ℝ hgrad_fderiv.differentiableAt).neg
  have hnum_norm :
      ‖fderiv ℝ (fun w ↦ -⟪∇ v w, ∇ v w⟫_ℝ) z‖ ≤
        2 * ‖fderiv ℝ v z‖ * ‖fderiv ℝ (fderiv ℝ v) z‖ := by
    have hinner := hgrad_fderiv.differentiableAt.hasFDerivAt.inner ℝ
      hgrad_fderiv.differentiableAt.hasFDerivAt
    have hneg_eq : (fun w ↦ -⟪∇ v w, ∇ v w⟫_ℝ) = -(fun w ↦ ⟪∇ v w, ∇ v w⟫_ℝ) := rfl
    rw [hneg_eq, hinner.neg.fderiv, norm_neg]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply]
    rw [real_inner_comm (fderiv ℝ (∇ v) z h) (∇ v z), ← two_mul, Real.norm_eq_abs, abs_mul,
      abs_of_pos two_pos]
    calc
      2 * |⟪fderiv ℝ (∇ v) z h, ∇ v z⟫_ℝ| ≤ 2 * (‖fderiv ℝ (∇ v) z h‖ * ‖∇ v z‖) := by
        gcongr
        exact abs_real_inner_le_norm _ _
      _ ≤ 2 * ((‖fderiv ℝ (fderiv ℝ v) z‖ * ‖h‖) * ‖fderiv ℝ v z‖) := by
        rw [hgrad_norm]
        gcongr
        exact ((fderiv ℝ (∇ v) z).le_opNorm h).trans
          (mul_le_mul_of_nonneg_right hgrad_fderiv_norm (norm_nonneg h))
      _ = 2 * ‖fderiv ℝ v z‖ * ‖fderiv ℝ (fderiv ℝ v) z‖ * ‖h‖ := by ring
  have hsq_deriv : HasFDerivAt (fun w ↦ v w ^ 2) ((2 * v z) • fderiv ℝ v z) z := by
    convert hv_diff.hasFDerivAt.mul hv_diff.hasFDerivAt using 1
    · funext w; exact sq (v w)
    · rw [two_mul, add_smul]
  have hden_deriv :
      HasFDerivAt (fun w ↦ (v w ^ 2)⁻¹)
        ((-( (v z ^ 2) ^ 2)⁻¹) • ((2 * v z) • fderiv ℝ v z)) z :=
    (hasDerivAt_inv (pow_ne_zero 2 hvy.ne')).comp_hasFDerivAt z hsq_deriv
  have hden_norm : ‖fderiv ℝ (fun w ↦ (v w ^ 2)⁻¹) z‖ ≤ 2 * ‖fderiv ℝ v z‖ / v z ^ 3 := by
    rw [hden_deriv.fderiv, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
      abs_inv, abs_of_pos (by positivity : 0 < (v z ^ 2) ^ 2),
      abs_of_pos (by positivity : 0 < 2 * v z)]
    have heq : ((v z ^ 2) ^ 2)⁻¹ * (2 * v z * ‖fderiv ℝ v z‖) = 2 * ‖fderiv ℝ v z‖ / v z ^ 3 := by
      field_simp
    linarith [heq.le]
  have hprod := hnum_diff.hasFDerivAt.mul hden_deriv.differentiableAt.hasFDerivAt
  have hquot_norm :
      ‖fderiv ℝ (fun w ↦ (-⟪∇ v w, ∇ v w⟫_ℝ) * (v w ^ 2)⁻¹) z‖ ≤
        2 * ‖fderiv ℝ v z‖ * ‖fderiv ℝ (fderiv ℝ v) z‖ / v z ^ 2 +
          2 * ‖fderiv ℝ v z‖ ^ 3 / v z ^ 3 := by
    have hprod_eq : (fun w ↦ (-⟪∇ v w, ∇ v w⟫_ℝ) * (v w ^ 2)⁻¹) =
        (fun w ↦ -⟪∇ v w, ∇ v w⟫_ℝ) * (fun w ↦ (v w ^ 2)⁻¹) := rfl
    rw [hprod_eq, hprod.fderiv]
    have htri := norm_add_le
      ((-⟪∇ v z, ∇ v z⟫_ℝ) • fderiv ℝ (fun w ↦ (v w ^ 2)⁻¹) z)
      ((v z ^ 2)⁻¹ • fderiv ℝ (fun w ↦ -⟪∇ v w, ∇ v w⟫_ℝ) z)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (real_inner_self_nonneg), real_inner_self_eq_norm_sq, hgrad_norm,
      abs_of_pos (inv_pos.mpr (pow_pos hvy 2))] at htri
    have hstep1 : ‖fderiv ℝ v z‖ ^ 2 * ‖fderiv ℝ (fun w ↦ (v w ^ 2)⁻¹) z‖ ≤
        ‖fderiv ℝ v z‖ ^ 2 * (2 * ‖fderiv ℝ v z‖ / v z ^ 3) :=
      mul_le_mul_of_nonneg_left hden_norm (sq_nonneg _)
    have hstep2 : (v z ^ 2)⁻¹ * ‖fderiv ℝ (fun w ↦ -⟪∇ v w, ∇ v w⟫_ℝ) z‖ ≤
        (v z ^ 2)⁻¹ * (2 * ‖fderiv ℝ v z‖ * ‖fderiv ℝ (fderiv ℝ v) z‖) :=
      mul_le_mul_of_nonneg_left hnum_norm (inv_nonneg.mpr (sq_nonneg _))
    have h_alg :
        ‖fderiv ℝ v z‖ ^ 2 * (2 * ‖fderiv ℝ v z‖ / v z ^ 3) +
          (v z ^ 2)⁻¹ * (2 * ‖fderiv ℝ v z‖ * ‖fderiv ℝ (fderiv ℝ v) z‖) =
        2 * ‖fderiv ℝ v z‖ * ‖fderiv ℝ (fderiv ℝ v) z‖ / v z ^ 2 +
          2 * ‖fderiv ℝ v z‖ ^ 3 / v z ^ 3 := by ring
    rw [real_inner_self_eq_norm_sq, hgrad_norm]
    linarith [htri, hstep1, hstep2, h_alg]
  have hb1 : ‖fderiv ℝ v z‖ / v z ≤ 16 * ((n : ℝ) + 1) * 2 ^ n / y := by
    have h := hv_ball.norm_fderiv_le_div_mul (by positivity : 0 < y / 2) hv_nonneg
    rw [div_le_iff₀ hvy]
    calc
      ‖fderiv ℝ v z‖ ≤ 8 * ((n : ℝ) + 1) * 2 ^ n * v z / (y / 2) := h
      _ = 16 * ((n : ℝ) + 1) * 2 ^ n / y * v z := by ring
  have hb2 : ‖fderiv ℝ (fderiv ℝ v) z‖ / v z ≤ 512 * ((n : ℝ) + 1) ^ 2 * 4 ^ n / y ^ 2 := by
    have h := hv_ball.norm_fderiv_fderiv_le_div_mul (by positivity : 0 < y / 2) hv_nonneg
    rw [div_le_iff₀ hvy]
    calc
      ‖fderiv ℝ (fderiv ℝ v) z‖ ≤
          128 * ((n : ℝ) + 1) ^ 2 * 4 ^ n * v z / (y / 2) ^ 2 := h
      _ = 512 * ((n : ℝ) + 1) ^ 2 * 4 ^ n / y ^ 2 * v z := by ring
  have h8 : (2 : ℝ) ^ n * 4 ^ n = 8 ^ n := by
    rw [← mul_pow]
    norm_num
  have h8' : ((2 : ℝ) ^ n) ^ 3 = 8 ^ n := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hfinal :
      ‖fderiv ℝ (fun w ↦ (-⟪∇ v w, ∇ v w⟫_ℝ) * (v w ^ 2)⁻¹) z‖ ≤
        24576 * ((n : ℝ) + 1) ^ 3 * 8 ^ n / y ^ 3 := by
    calc
      ‖fderiv ℝ (fun w ↦ (-⟪∇ v w, ∇ v w⟫_ℝ) * (v w ^ 2)⁻¹) z‖ ≤
          2 * (‖fderiv ℝ v z‖ / v z) * (‖fderiv ℝ (fderiv ℝ v) z‖ / v z) +
            2 * (‖fderiv ℝ v z‖ / v z) ^ 3 := by
        convert hquot_norm using 1
        ring
      _ ≤ 2 * (16 * ((n : ℝ) + 1) * 2 ^ n / y) *
            (512 * ((n : ℝ) + 1) ^ 2 * 4 ^ n / y ^ 2) +
          2 * (16 * ((n : ℝ) + 1) * 2 ^ n / y) ^ 3 := by
        gcongr
      _ = 16384 * ((n : ℝ) + 1) ^ 3 * (2 ^ n * 4 ^ n) / y ^ 3 +
            8192 * ((n : ℝ) + 1) ^ 3 * ((2 : ℝ) ^ n) ^ 3 / y ^ 3 := by ring
      _ = 24576 * ((n : ℝ) + 1) ^ 3 * 8 ^ n / y ^ 3 := by
        rw [h8, h8']
        ring
  change y ^ 3 * ‖fderiv ℝ (fun w ↦ (-⟪∇ v w, ∇ v w⟫_ℝ) * (v w ^ 2)⁻¹) z‖ ≤ _
  calc
    y ^ 3 * ‖fderiv ℝ (fun w ↦ (-⟪∇ v w, ∇ v w⟫_ℝ) * (v w ^ 2)⁻¹) z‖ ≤
        y ^ 3 * (24576 * ((n : ℝ) + 1) ^ 3 * 8 ^ n / y ^ 3) := by gcongr
    _ = 24576 * ((n : ℝ) + 1) ^ 3 * 8 ^ n := by field_simp

end HalfSpace

end InnerProductSpace
