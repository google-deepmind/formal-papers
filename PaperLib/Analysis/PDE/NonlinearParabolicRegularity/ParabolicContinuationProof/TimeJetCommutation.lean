/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import TauCeti.Analysis.PDE.Parabolic.Holder.Two

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Time-Space Jet Commutation and Time-Hölder Bounds for Parabolic `C^{2, α}` Spaces

Provides, under standard Lean axioms, arbitrary-exponent `α ∈ (0, 1]` parabolic `C^{2, α}`
helpers for clamped time extensions `timeExtension` and spatial 2-jets
`(w (slabMk x t), ∇w (x, t), D²w (x, t))` (definitionally equal to `TauCeti.PDE.jet4Of w x t`):

* `PaperLib.Analysis.PDE.hasDerivWithinAt_timeExtension_shift_of_holder`: time derivative of a
  shifted clamped time extension `s ↦ timeExtension hτ₁.le w x (s + h)`.
* `PaperLib.Analysis.PDE.timeExtension_sub_eq_integral_of_holder`: fundamental theorem of calculus
  for `timeExtension hτ.le w x`.
* `PaperLib.Analysis.PDE.norm_jet4Of_le_of_holder`: pointwise norm bound
  `‖(w(x, t), ∇w(x, t), D²w(x, t))‖ ≤ (n + 2) * ‖w‖`.
* `PaperLib.Analysis.PDE.holder_jet4Of_time_le_of_holder`: time-increment bound
  `‖(w, ∇w, D²w)(y, t₁) - (w, ∇w, D²w)(y, t₂)‖ ≤ (n + 6) * ‖w‖ * |t₁ - t₂| ^ (α / 2)` for `α ≤ 1`.
* `PaperLib.Analysis.PDE.hasDerivWithinAt_jet4Of_of_timeDerivL_eq`: spatial-derivative /
  time-derivative commutation on `closure Q × [0, τ]` for `0 < α`.

## References

* A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*, Springer, 1995,
  DOI `10.1007/978-3-0348-0557-5`.
* L. Wang, *On the regularity theory of fully nonlinear parabolic equations: I*, Comm. Pure Appl.
  Math. **45** (1992), 27–76, DOI `10.1002/cpa.3160450103`.
-/

noncomputable section

namespace PaperLib.Analysis.PDE

open Filter Function Matrix Metric Set Topology TauCeti TauCeti.PDE ParabolicSpaceTime
open ParabolicC2HolderSpace
open scoped ContDiff Matrix.Norms.Elementwise NNReal ENNReal BoundedContinuousFunction

variable {n : ℕ}

private def gradOfCLM : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap

private lemma norm_gradOfCLM_le (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    ‖gradOfCLM L‖ ≤ ‖L‖ := by
  simp [gradOfCLM]

private lemma gradOfCLM_fderiv (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradOfCLM (fderiv ℝ f x) = gradient f x := rfl

private def hessOfCLM :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
      Matrix (Fin n) (Fin n) ℝ :=
  { toFun := fun B ↦ Matrix.of fun i j ↦
      B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    map_add' := fun B₁ B₂ ↦ by ext i j; simp
    map_smul' := fun c B ↦ by ext i j; simp
    cont := by
      refine continuous_iff_continuousAt.mpr fun B₀ ↦ ?_
      change Filter.Tendsto (fun B ↦ Matrix.of fun i j ↦
        B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (𝓝 B₀) _
      exact continuous_pi (fun i ↦ continuous_pi (fun j ↦
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
          (ContinuousLinearMap.apply ℝ _
            (EuclideanSpace.single i (1 : ℝ))).continuous)) |>.continuousAt }

private lemma hessOfCLM_apply
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (i j : Fin n) :
    hessOfCLM B i j = B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl

private lemma dist_slab_eq_parabolicDist {a b : ℝ}
    (p q : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    dist p q = parabolicDist (p.val.space, p.val.time) (q.val.space, q.val.time) := by
  rw [Subtype.dist_eq, ParabolicSpaceTime.dist_eq, parabolicDist_def, dist_eq_norm]

private lemma holderSpace_norm_sub_le {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : HolderSpace α X Y) (p q : X) :
    ‖f p - f q‖ ≤ ‖f‖ * dist p q ^ (α : ℝ) := by
  have h := f.holderWith_nnnorm p q
  rw [edist_dist, edist_dist, dist_eq_norm] at h
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α),
    ← ENNReal.ofReal_mul (norm_nonneg f)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

/-- Time derivative of the shifted clamped extension `s ↦ timeExtension hτ₁.le w x (s + h)`
on `[0, τ']` when `τ' + h ≤ τ₁`. -/
public lemma hasDerivWithinAt_timeExtension_shift_of_holder {α : ℝ≥0}
    {τ₁ τ' h : ℝ} (hτ₁ : 0 < τ₁) (hh : 0 ≤ h) (hτ' : τ' + h ≤ τ₁)
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ₁)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t ∈ Icc 0 τ') :
    HasDerivWithinAt (fun s ↦ timeExtension hτ₁.le w x (s + h))
      (timeDerivL w (slabMk x ⟨t + h, by linarith [ht.1, hh], by linarith [ht.2, hτ']⟩))
      (Icc 0 τ') t := by
  have ht_h : t + h ∈ Icc 0 τ₁ := ⟨by linarith [ht.1, hh], by linarith [ht.2, hτ']⟩
  have hd_w := w.hasTimeDerivWithinAt x ⟨t + h, ht_h⟩
  have hd_sh : HasDerivWithinAt (fun s : ℝ ↦ s + h) 1 (Icc 0 τ') t :=
    (hasDerivWithinAt_id t (Icc 0 τ')).add_const h
  have hmaps : MapsTo (fun s : ℝ ↦ s + h) (Icc 0 τ') (Icc 0 τ₁) := fun s hs ↦
    ⟨by linarith [hs.1, hh], by linarith [hs.2, hτ']⟩
  simpa only [Function.comp_def, mul_one] using hd_w.comp t hd_sh hmaps

/-- Fundamental theorem of calculus for `timeExtension hτ.le w x s - timeExtension hτ.le w x 0`
for arbitrary Hölder exponent `α : ℝ≥0`. -/
public lemma timeExtension_sub_eq_integral_of_holder {α : ℝ≥0}
    {τ : ℝ} (hτ : 0 < τ)
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (x : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : s ∈ Icc 0 τ) :
    timeExtension hτ.le w x s - timeExtension hτ.le w x 0 =
      ∫ r in (0 : ℝ)..s, timeExtension hτ.le (timeDerivL w) x r := by
  have hcont : ContinuousOn (timeExtension hτ.le w x) (Icc 0 s) :=
    ((continuous_timeExtension hτ.le (valueL w).continuous).comp
      (continuous_id.prodMk continuous_const)).continuousOn
  have hderiv : ∀ r ∈ Ioo 0 s, HasDerivWithinAt (timeExtension hτ.le w x)
      (timeExtension hτ.le (timeDerivL w) x r) (Ioi r) r := fun r hr ↦ by
    have hr_Icc : r ∈ Icc 0 τ := ⟨hr.1.le, hr.2.le.trans hs.2⟩
    have hd := ((w.hasTimeDerivWithinAt x ⟨r, hr_Icc⟩).hasDerivAt
      (Icc_mem_nhds hr.1 (hr.2.trans_le hs.2))).hasDerivWithinAt (s := Ioi r)
    rwa [← timeExtension_of_mem hτ.le (timeDerivL w) x ⟨r, hr_Icc⟩] at hd
  have hint_r :
      IntervalIntegrable (timeExtension hτ.le (timeDerivL w) x) MeasureTheory.volume 0 s :=
    ((continuous_timeExtension hτ.le (timeDerivL w).continuous).comp
      (continuous_id.prodMk continuous_const)).intervalIntegrable 0 s
  exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.1 hcont hderiv hint_r).symm

/-- Pointwise bound `‖(w(x, t), ∇w(x, t), D²w(x, t))‖ ≤ (n + 2) * ‖w‖` for
`w ∈ ParabolicC2HolderSpace α`. -/
public lemma norm_jet4Of_le_of_holder {α : ℝ≥0} {τ : ℝ} {hτ : 0 < τ}
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (x : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ) :
    ‖(w (slabMk x t), gradient (fun y ↦ w (slabMk y t)) x,
      hessianMatrix (fun y ↦ w (slabMk y t)) x)‖ ≤ ((n : ℝ) + 2) * ‖w‖ := by
  have hval : |w (slabMk x t)| ≤ ‖w‖ :=
    ((valueL w).norm_coe_le_norm (slabMk x t)).trans (norm_valueL_le w)
  have hnorm_dx : ‖spatialFDerivL w‖ ≤ ‖w‖ := by
    rw [ParabolicC2HolderSpace.norm_eq]
    linarith [norm_nonneg (valueL w), norm_nonneg (spatialSecondFDerivL w),
      norm_nonneg (timeDerivL w)]
  have hgrad : ‖gradient (fun y ↦ w (slabMk y t)) x‖ ≤ ‖w‖ := by
    rw [← gradOfCLM_fderiv, (w.hasSpatialFDerivAt t x).fderiv]
    exact (norm_gradOfCLM_le _).trans
      (((spatialFDerivL w).norm_coe_le_norm (slabMk x t)).trans hnorm_dx)
  have hdxx_norm : ‖fderiv ℝ (fderiv ℝ (fun y ↦ w (slabMk y t))) x‖ ≤ ‖w‖ := by
    have hfd_eq : fderiv ℝ (fun y ↦ w (slabMk y t)) = fun y ↦ spatialFDerivL w (slabMk y t) :=
      funext fun y ↦ (w.hasSpatialFDerivAt t y).fderiv
    rw [hfd_eq, (w.hasSpatialSecondFDerivAt t x).fderiv]
    exact ((spatialSecondFDerivL w).norm_apply_le (slabMk x t)).trans
      (norm_spatialSecondFDerivL_le w)
  have hhess : ‖hessianMatrix (fun y ↦ w (slabMk y t)) x‖ ≤ (n : ℝ) * ‖w‖ := by
    refine Matrix.norm_le_iff (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) |>.mpr fun i j ↦ ?_
    rw [Real.norm_eq_abs, hessianMatrix_apply, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ (fderiv ℝ (fun y ↦ w (slabMk y t))) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)‖
        ≤ ‖fderiv ℝ (fderiv ℝ (fun y ↦ w (slabMk y t))) x‖ *
            ‖EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ)‖ *
            ‖EuclideanSpace.single (𝕜 := ℝ) j (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ ‖w‖ * 1 * 1 := by gcongr <;> simp
      _ = ‖w‖ := by ring
      _ ≤ (n : ℝ) * ‖w‖ := by
          by_cases hn0 : n = 0
          · subst hn0; exact Fin.elim0 i
          · exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast Nat.pos_of_ne_zero hn0)
  rw [Prod.norm_def, Prod.norm_def]
  exact max_le (by simpa [Real.norm_eq_abs] using hval.trans (by nlinarith [norm_nonneg w]))
    (max_le (hgrad.trans (by nlinarith [norm_nonneg w]))
      (hhess.trans (by nlinarith [norm_nonneg w])))

/-- Time-increment bound for the spatial 2-jet `(w, ∇w, D²w)` of `w ∈ ParabolicC2HolderSpace α`
with `α ≤ 1`. -/
public lemma holder_jet4Of_time_le_of_holder {α : ℝ≥0} (hα1 : α ≤ 1) {τ : ℝ} {hτ : 0 < τ}
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (y : EuclideanSpace ℝ (Fin n)) (t₁ t₂ : Icc (0 : ℝ) τ) :
    ‖(w (slabMk y t₁), gradient (fun z ↦ w (slabMk z t₁)) y,
        hessianMatrix (fun z ↦ w (slabMk z t₁)) y) -
      (w (slabMk y t₂), gradient (fun z ↦ w (slabMk z t₂)) y,
        hessianMatrix (fun z ↦ w (slabMk z t₂)) y)‖ ≤
      ((n : ℝ) + 6) * ‖w‖ * |t₁.val - t₂.val| ^ ((α : ℝ) / 2) := by
  have hnorm_v : ‖valueL w‖ ≤ ‖w‖ := norm_valueL_le w
  have hnorm_dx : ‖spatialFDerivL w‖ ≤ ‖w‖ := by
    rw [ParabolicC2HolderSpace.norm_eq]
    linarith [norm_nonneg (valueL w), norm_nonneg (spatialSecondFDerivL w),
      norm_nonneg (timeDerivL w)]
  have hnorm_dt : ‖(timeDerivL w).toBoundedContinuousFunction‖ ≤ ‖w‖ := by
    rw [ParabolicC2HolderSpace.norm_def]
    linarith [norm_nonneg (valueL w), norm_nonneg (spatialFDerivL w),
      norm_nonneg (spatialSecondFDerivL w).toBoundedContinuousFunction,
      NNReal.coe_nonneg
        (nnHolderNorm α ((spatialSecondFDerivL w).toBoundedContinuousFunction : _ → _)),
      NNReal.coe_nonneg
        (nnHolderNorm α ((timeDerivL w).toBoundedContinuousFunction : _ → _))]
  have hhess : ‖hessianMatrix (fun z ↦ w (slabMk z t₁)) y -
      hessianMatrix (fun z ↦ w (slabMk z t₂)) y‖ ≤
      ‖w‖ * |t₁.val - t₂.val| ^ ((α : ℝ) / 2) := by
    have h1 := holderSpace_norm_sub_le (spatialSecondFDerivL w) (slabMk y t₁) (slabMk y t₂)
    have hdist : dist (slabMk y t₁) (slabMk y t₂) ^ (α : ℝ) =
        |t₁.val - t₂.val| ^ ((α : ℝ) / 2) := by
      simp only [dist_slab_eq_parabolicDist, parabolicDist_def, space_slabMk, time_slabMk,
        sub_self, norm_zero, zero_add, Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; ring
    rw [hdist] at h1
    refine Matrix.norm_le_iff (mul_nonneg (norm_nonneg w)
      (Real.rpow_nonneg (abs_nonneg _) _)) |>.mpr fun i j ↦ ?_
    have hfd_eq : ∀ t, fderiv ℝ (fun z ↦ w (slabMk z t)) = fun z ↦ spatialFDerivL w (slabMk z t) :=
      fun t ↦ funext fun z ↦ (w.hasSpatialFDerivAt t z).fderiv
    rw [Real.norm_eq_abs, Matrix.sub_apply, hessianMatrix_apply, hessianMatrix_apply,
      hfd_eq t₁, hfd_eq t₂, (w.hasSpatialSecondFDerivAt t₁ y).fderiv,
      (w.hasSpatialSecondFDerivAt t₂ y).fderiv]
    have hsub : |(spatialSecondFDerivL w (slabMk y t₁) -
        spatialSecondFDerivL w (slabMk y t₂))
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
        ‖spatialSecondFDerivL w (slabMk y t₁) - spatialSecondFDerivL w (slabMk y t₂)‖ *
          ‖EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ)‖ *
          ‖EuclideanSpace.single (𝕜 := ℝ) j (1 : ℝ)‖ := by
      rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm₂ _ _ _
    have hi : ‖EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ)‖ = 1 := by simp
    have hj : ‖EuclideanSpace.single (𝕜 := ℝ) j (1 : ℝ)‖ = 1 := by simp
    rw [hi, hj, mul_one, mul_one] at hsub
    exact hsub.trans (h1.trans (mul_le_mul_of_nonneg_right (norm_spatialSecondFDerivL_le w)
      (Real.rpow_nonneg (abs_nonneg _) _)))
  have hval : |w (slabMk y t₁) - w (slabMk y t₂)| ≤
      2 * ‖w‖ * |t₁.val - t₂.val| ^ ((α : ℝ) / 2) := by
    by_cases h1 : 1 ≤ |t₁.val - t₂.val|
    · have htr : |w (slabMk y t₁) - w (slabMk y t₂)| ≤ 2 * ‖w‖ := by
        have h1' : |w (slabMk y t₁)| ≤ ‖w‖ :=
          ((valueL w).norm_coe_le_norm (slabMk y t₁)).trans hnorm_v
        have h2' : |w (slabMk y t₂)| ≤ ‖w‖ :=
          ((valueL w).norm_coe_le_norm (slabMk y t₂)).trans hnorm_v
        exact (abs_sub _ _).trans (by linarith)
      exact htr.trans (le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow h1 (by positivity)))
    · push Not at h1
      have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := timeExtension hτ.le w y) (f' := timeExtension hτ.le (timeDerivL w) y)
        (s := Icc 0 τ) (C := ‖(timeDerivL w).toBoundedContinuousFunction‖)
        (fun s hs ↦ by
          simpa [timeExtension_def, projIcc_of_mem hτ.le hs] using w.hasTimeDerivWithinAt y ⟨s, hs⟩)
        (fun s _ ↦ by
          simpa [timeExtension_def, HolderSpace.toBoundedContinuousFunction_apply] using
            (timeDerivL w).toBoundedContinuousFunction.norm_coe_le_norm _)
        (convex_Icc 0 τ) t₂.property t₁.property
      simp only [timeExtension_def, projIcc_of_mem hτ.le t₁.property,
        projIcc_of_mem hτ.le t₂.property, Real.norm_eq_abs] at hm
      have hα_half : (α : ℝ) / 2 ≤ 1 := by linarith [show (α : ℝ) ≤ 1 from hα1]
      have hdr : |t₁.val - t₂.val| ≤ |t₁.val - t₂.val| ^ ((α : ℝ) / 2) := by
        calc |t₁.val - t₂.val| = |t₁.val - t₂.val| ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ |t₁.val - t₂.val| ^ ((α : ℝ) / 2) :=
              Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) h1.le (by positivity) hα_half
      exact (hm.trans (mul_le_mul hnorm_dt hdr (abs_nonneg _) (norm_nonneg _))).trans
        (by
          nlinarith [norm_nonneg w,
            Real.rpow_nonneg (abs_nonneg (t₁.val - t₂.val)) ((α : ℝ) / 2)])
  have hgrad : ‖gradient (fun z ↦ w (slabMk z t₁)) y -
      gradient (fun z ↦ w (slabMk z t₂)) y‖ ≤
      2 * ‖w‖ * |t₁.val - t₂.val| ^ ((α : ℝ) / 2) := by
    rw [← gradOfCLM_fderiv, ← gradOfCLM_fderiv, ← map_sub,
      (w.hasSpatialFDerivAt t₁ y).fderiv, (w.hasSpatialFDerivAt t₂ y).fderiv]
    refine (norm_gradOfCLM_le _).trans ?_
    by_cases h1 : 1 ≤ |t₁.val - t₂.val|
    · have htr : ‖spatialFDerivL w (slabMk y t₁) - spatialFDerivL w (slabMk y t₂)‖ ≤ 2 * ‖w‖ :=
        (norm_sub_le _ _).trans (by
          linarith [((spatialFDerivL w).norm_coe_le_norm (slabMk y t₁)).trans hnorm_dx,
            ((spatialFDerivL w).norm_coe_le_norm (slabMk y t₂)).trans hnorm_dx])
      exact htr.trans (le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow h1 (by positivity)))
    · push Not at h1
      let H₂ := nnHolderNorm α ((spatialSecondFDerivL w).toBoundedContinuousFunction : _ → _)
      let Hₜ := nnHolderNorm α ((timeDerivL w).toBoundedContinuousFunction : _ → _)
      have hK_time : timeEHolderNorm (((1 : ℝ≥0) + α) / 2)
          (fun p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ ↦
            timeExtension hτ.le (spatialFDerivL w) p.val.space (slabTime p)) ≤
          ((H₂ + Hₜ : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_add]
        refine (timeEHolderNorm_le_eHolderNorm_add_eHolderNorm α (a := 0) (b := τ)
          (u := fun z s ↦ timeExtension hτ.le w z s)
          (u' := fun z s ↦ timeExtension hτ.le (spatialFDerivL w) z s)
          (u'' := fun z s ↦ timeExtension hτ.le (spatialSecondFDerivL w) z s)
          (uₜ := fun z s ↦ timeExtension hτ.le (timeDerivL w) z s)
          (fun t ht z ↦ by
            simpa [timeExtension_def, projIcc_of_mem hτ.le ht] using w.hasSpatialFDerivAt ⟨t, ht⟩ z)
          (fun t ht z ↦ by
            simpa [timeExtension_def, projIcc_of_mem hτ.le ht] using
              w.hasSpatialSecondFDerivAt ⟨t, ht⟩ z)
          (fun z t ht ↦ by
            simpa [timeExtension_def, projIcc_of_mem hτ.le ht] using
              w.hasTimeDerivWithinAt z ⟨t, ht⟩)).trans (add_le_add ?_ ?_)
        · rw [timeExtension_space_slabTime, ← HolderSpace.coe_toBoundedContinuousFunction,
            (spatialSecondFDerivL w).memHolder.coe_nnHolderNorm_eq_eHolderNorm]
        · rw [timeExtension_space_slabTime, ← HolderSpace.coe_toBoundedContinuousFunction,
            (timeDerivL w).memHolder.coe_nnHolderNorm_eq_eHolderNorm]
      have h_est := timeEHolderNorm_le_iff.mp hK_time y t₁ t₂
      simp only [timeExtension_of_mem, space_slabMk, slabTime_slabMk] at h_est
      rw [edist_dist, dist_eq_norm, Subtype.edist_eq, edist_dist, Real.dist_eq] at h_est
      have hexp_eq : ((((1 : ℝ≥0) + α) / 2 : ℝ≥0) : ℝ) = (1 + (α : ℝ)) / 2 := by push_cast; rfl
      rw [hexp_eq, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
        ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at h_est
      have htm := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_est
      have hH_le : ((H₂ + Hₜ : ℝ≥0) : ℝ) ≤ ‖w‖ := by
        rw [ParabolicC2HolderSpace.norm_def]
        push_cast
        linarith [norm_nonneg (valueL w), norm_nonneg (spatialFDerivL w),
          norm_nonneg (spatialSecondFDerivL w).toBoundedContinuousFunction,
          norm_nonneg (timeDerivL w).toBoundedContinuousFunction]
      have hdr : |t₁.val - t₂.val| ^ ((1 + (α : ℝ)) / 2) ≤
          |t₁.val - t₂.val| ^ ((α : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) h1.le (by positivity) (by linarith)
      exact (htm.trans (mul_le_mul hH_le hdr (Real.rpow_nonneg (abs_nonneg _) _)
        (norm_nonneg _))).trans (by
          nlinarith [norm_nonneg w,
            Real.rpow_nonneg (abs_nonneg (t₁.val - t₂.val)) ((α : ℝ) / 2)])
  rw [Prod.norm_def, Prod.norm_def]
  have hrp_nn : 0 ≤ |t₁.val - t₂.val| ^ ((α : ℝ) / 2) := Real.rpow_nonneg (abs_nonneg _) _
  have h2_le : 2 * ‖w‖ * |t₁.val - t₂.val| ^ ((α : ℝ) / 2) ≤
      ((n : ℝ) + 6) * ‖w‖ * |t₁.val - t₂.val| ^ ((α : ℝ) / 2) :=
    mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg w]) hrp_nn
  have h1_le : ‖w‖ * |t₁.val - t₂.val| ^ ((α : ℝ) / 2) ≤
      ((n : ℝ) + 6) * ‖w‖ * |t₁.val - t₂.val| ^ ((α : ℝ) / 2) :=
    mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg w]) hrp_nn
  exact max_le (by simpa [Real.norm_eq_abs] using hval.trans h2_le)
    (max_le (hgrad.trans h2_le) (hhess.trans h1_le))

private lemma hasFDerivAt_intervalIntegral_of_rpow_err
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : EuclideanSpace ℝ (Fin n) → ℝ → Y}
    {G' : EuclideanSpace ℝ (Fin n) → ℝ → (EuclideanSpace ℝ (Fin n) →L[ℝ] Y)}
    {t₁ t₂ C p : ℝ} (ht : t₁ ≤ t₂) (hp : 1 < p)
    (hcont : ∀ y, ContinuousOn (G y) (Icc t₁ t₂))
    (hcont' : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ G' q.1 q.2)
      (Set.univ ×ˢ Icc t₁ t₂))
    (herr : ∀ y x, ∀ s ∈ Icc t₁ t₂, ‖G y s - G x s - G' x s (y - x)‖ ≤ C * ‖y - x‖ ^ p)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y ↦ ∫ s in t₁..t₂, G y s) (∫ s in t₁..t₂, G' x s) x := by
  have hint_G : ∀ y, IntervalIntegrable (G y) MeasureTheory.volume t₁ t₂ := fun y ↦
    ((hcont y).mono (by rw [uIcc_of_le ht])).intervalIntegrable
  have hint_G' : IntervalIntegrable (G' x) MeasureTheory.volume t₁ t₂ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    exact hcont'.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨Set.mem_univ _, hs⟩
  have hint_G'v : ∀ v, IntervalIntegrable (fun s ↦ G' x s v) MeasureTheory.volume t₁ t₂ :=
    fun v ↦ by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht]
      exact (ContinuousLinearMap.apply ℝ Y v).continuous.comp_continuousOn
        (hcont'.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨Set.mem_univ _, hs⟩)
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
  have hle : ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
      ‖(∫ s in t₁..t₂, G (x + h) s) - (∫ s in t₁..t₂, G x s) -
        (∫ s in t₁..t₂, G' x s) h‖ ≤ ((t₂ - t₁) * C) * ‖h‖ ^ p := by
    refine Filter.Eventually.of_forall fun h ↦ ?_
    have hdiff : (∫ s in t₁..t₂, G (x + h) s) - (∫ s in t₁..t₂, G x s) -
        (∫ s in t₁..t₂, G' x s) h =
        ∫ s in t₁..t₂, (G (x + h) s - G x s - G' x s h) := by
      rw [ContinuousLinearMap.intervalIntegral_apply hint_G' h,
        ← intervalIntegral.integral_sub (hint_G (x + h)) (hint_G x),
        ← intervalIntegral.integral_sub ((hint_G (x + h)).sub (hint_G x)) (hint_G'v h)]
    rw [hdiff]
    have hint_h : IntervalIntegrable (fun s ↦ ‖G (x + h) s - G x s - G' x s h‖)
        MeasureTheory.volume t₁ t₂ :=
      (((hint_G (x + h)).sub (hint_G x)).sub (hint_G'v h)).norm
    calc ‖∫ s in t₁..t₂, (G (x + h) s - G x s - G' x s h)‖
        ≤ ∫ s in t₁..t₂, ‖G (x + h) s - G x s - G' x s h‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ _s in t₁..t₂, C * ‖h‖ ^ p := by
          refine intervalIntegral.integral_mono_on ht hint_h intervalIntegrable_const fun s hs ↦ ?_
          simpa [add_sub_cancel_left] using herr (x + h) x s hs
      _ = ((t₂ - t₁) * C) * ‖h‖ ^ p := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hbigO : (fun h : EuclideanSpace ℝ (Fin n) ↦
      (∫ s in t₁..t₂, G (x + h) s) - (∫ s in t₁..t₂, G x s) - (∫ s in t₁..t₂, G' x s) h) =O[𝓝 0]
      fun h ↦ ‖h‖ ^ p := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨(t₂ - t₁) * C, ?_⟩
    filter_upwards [hle] with h hh
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)] using hh
  have hlittle : (fun h : EuclideanSpace ℝ (Fin n) ↦ ‖h‖ ^ p) =o[𝓝 (0 : EuclideanSpace ℝ (Fin n))]
      fun h ↦ h := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n))
      (Real.rpow_pos_of_pos hc (p - 1)⁻¹)] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hpow : ‖h‖ ^ p = ‖h‖ ^ (p - 1) * ‖h‖ := by
      by_cases h0 : ‖h‖ = 0
      · simp [h0, (zero_lt_one.trans hp).ne']
      · have hpos : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        calc ‖h‖ ^ p = ‖h‖ ^ ((p - 1) + 1) := by ring_nf
          _ = ‖h‖ ^ (p - 1) * ‖h‖ ^ (1 : ℝ) := Real.rpow_add hpos (p - 1) 1
          _ = ‖h‖ ^ (p - 1) * ‖h‖ := by rw [Real.rpow_one]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _), hpow]
    have hle_c : ‖h‖ ^ (p - 1) ≤ c := by
      have h1 := Real.rpow_le_rpow (norm_nonneg _) hh.le hp1.le
      rwa [Real.rpow_inv_rpow hc.le hp1.ne'] at h1
    exact mul_le_mul_of_nonneg_right hle_c (norm_nonneg h)
  exact hbigO.trans_isLittleO hlittle

private lemma timeExtension_slice_sub_eq_integral
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ_open : IsOpen Q) {τ : ℝ} (hτ : 0 < τ)
    {C p : ℝ} (hp : 1 < p) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) τ)
    (F F₁ : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ → Y)
    (F' F₁' : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ → (EuclideanSpace ℝ (Fin n) →L[ℝ] Y))
    (hF₁_c : Continuous F₁) (hF'_c : Continuous F') (hF₁'_c : Continuous F₁')
    (h_sub : ∀ x ∈ closure Q,
      timeExtension hτ.le F x s - timeExtension hτ.le F x 0 =
        ∫ r in (0 : ℝ)..s, timeExtension hτ.le F₁ x r)
    (h_fd : ∀ t : Icc (0 : ℝ) τ, ∀ x, HasFDerivAt (fun y ↦ F (slabMk y t)) (F' (slabMk x t)) x)
    (h_err : ∀ y x₀, ∀ r ∈ Icc 0 s,
      ‖timeExtension hτ.le F₁ y r - timeExtension hτ.le F₁ x₀ r -
          timeExtension hτ.le F₁' x₀ r (y - x₀)‖ ≤
        C * ‖y - x₀‖ ^ p) :
    ∀ x ∈ closure Q,
      timeExtension hτ.le F' x s - timeExtension hτ.le F' x 0 =
        ∫ r in (0 : ℝ)..s, timeExtension hτ.le F₁' x r := by
  have h_diff_fd : ∀ x ∈ Q,
      HasFDerivAt (fun y ↦ ∫ r in (0 : ℝ)..s, timeExtension hτ.le F₁ y r)
        (∫ r in (0 : ℝ)..s, timeExtension hτ.le F₁' x r) x := fun x _ ↦
    hasFDerivAt_intervalIntegral_of_rpow_err (C := C) hs.1 hp
      (fun y ↦ ((continuous_timeExtension hτ.le hF₁_c).comp
        (continuous_id.prodMk continuous_const)).continuousOn)
      ((continuous_timeExtension hτ.le hF₁'_c).comp
        (continuous_snd.prodMk continuous_fst)).continuousOn h_err x
  have hQ_int : ∀ x ∈ Q,
      timeExtension hτ.le F' x s - timeExtension hτ.le F' x 0 =
        ∫ r in (0 : ℝ)..s, timeExtension hτ.le F₁' x r := fun x hx ↦ by
    have hev : (fun y ↦ timeExtension hτ.le F y s - timeExtension hτ.le F y 0) =ᶠ[𝓝 x]
        fun y ↦ ∫ r in (0 : ℝ)..s, timeExtension hτ.le F₁ y r :=
      Filter.mem_of_superset (hQ_open.mem_nhds hx) fun y hy ↦ h_sub y (subset_closure hy)
    have hfd_L : HasFDerivAt (fun y ↦ timeExtension hτ.le F y s - timeExtension hτ.le F y 0)
        (timeExtension hτ.le F' x s - timeExtension hτ.le F' x 0) x := by
      have hsub_fn : (fun y ↦ timeExtension hτ.le F y s - timeExtension hτ.le F y 0) =
          (fun y ↦ F (slabMk y ⟨s, hs⟩)) - (fun y ↦ F (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩)) := by
        ext y; simp [timeExtension_def, projIcc_of_mem hτ.le hs]
      rw [hsub_fn, timeExtension_of_mem hτ.le F' x ⟨s, hs⟩,
        timeExtension_of_mem hτ.le F' x ⟨0, left_mem_Icc.mpr hτ.le⟩]
      exact (h_fd ⟨s, hs⟩ x).sub (h_fd ⟨0, left_mem_Icc.mpr hτ.le⟩ x)
    exact (hfd_L.congr_of_eventuallyEq hev.symm).unique (h_diff_fd x hx)
  have hcL : ContinuousOn (fun x ↦ timeExtension hτ.le F' x s -
      timeExtension hτ.le F' x 0) (closure Q) :=
    ((continuous_timeExtension hτ.le hF'_c).comp
      (continuous_const.prodMk continuous_id)).continuousOn.sub
      ((continuous_timeExtension hτ.le hF'_c).comp
        (continuous_const.prodMk continuous_id)).continuousOn
  have hcR : ContinuousOn (fun x ↦ ∫ r in (0 : ℝ)..s, timeExtension hτ.le F₁' x r) (closure Q) := by
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    change Continuous (fun x : closure Q ↦ ∫ r in (0 : ℝ)..s, timeExtension hτ.le F₁' x.val r)
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x : closure Q) r ↦ timeExtension hτ.le F₁' x.val r) ?_ 0 s
    exact (continuous_timeExtension hτ.le hF₁'_c).comp
      (continuous_snd.prodMk (continuous_subtypeVal.comp continuous_fst))
  exact EqOn.of_subset_closure hQ_int hcL hcR subset_closure subset_rfl

private lemma hasDerivWithinAt_of_timeExtension_integral
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {τ : ℝ} (hτ : 0 < τ) (F F₁ : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ → Y)
    (hF₁_c : Continuous F₁) (x : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ)
    (hsub : ∀ s ∈ Icc (0 : ℝ) τ,
      timeExtension hτ.le F x s - timeExtension hτ.le F x 0 =
        ∫ r in (0 : ℝ)..s, timeExtension hτ.le F₁ x r) :
    HasDerivWithinAt (timeExtension hτ.le F x) (F₁ (slabMk x t)) (Icc 0 τ) t.val := by
  have hcont := (continuous_timeExtension hτ.le hF₁_c).comp
    (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ x))
  have ht_fact : Fact (t.val ∈ Icc 0 τ) := ⟨t.property⟩
  have hd_int := intervalIntegral.integral_hasDerivWithinAt_right (a := 0) (b := t.val)
    (s := Icc 0 τ) (t := Icc 0 τ) (hcont.intervalIntegrable 0 t.val)
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousWithinAt
  have hd_add := hd_int.const_add (timeExtension hτ.le F x 0)
  have hcongr : EqOn (fun s ↦ timeExtension hτ.le F x 0 +
        ∫ r in (0 : ℝ)..s, timeExtension hτ.le F₁ x r)
      (timeExtension hτ.le F x) (Icc 0 τ) := by
    intro s hs; dsimp only; rw [← hsub s hs]; abel
  have hd' :=
    hd_add.congr_of_eventuallyEq hcongr.symm.eventuallyEq_nhdsWithin (hcongr t.property).symm
  simpa only [Function.comp_apply, id_eq, timeExtension_of_mem hτ.le F₁ x t] using hd'

private lemma timeExtension_spatialFDerivL_sub_eq_integral {α : ℝ≥0}
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : IsSmoothBoundedDomain Q)
    {τ : ℝ} (hτ : 0 < τ)
    {w w₁ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ}
    (hw₁ : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ, w₁ (slabMk x t) = timeDerivL w (slabMk x t))
    {s : ℝ} (hs : s ∈ Icc 0 τ) :
    ∀ x ∈ closure Q,
      timeExtension hτ.le (spatialFDerivL w) x s - timeExtension hτ.le (spatialFDerivL w) x 0 =
        ∫ r in (0 : ℝ)..s, timeExtension hτ.le (spatialFDerivL w₁) x r := by
  have hsub_val : ∀ x ∈ closure Q,
      timeExtension hτ.le w x s - timeExtension hτ.le w x 0 =
        ∫ r in (0 : ℝ)..s, timeExtension hτ.le w₁ x r := fun x hx ↦ by
    have h0 := timeExtension_sub_eq_integral_of_holder hτ w x hs
    refine h0.trans (intervalIntegral.integral_congr_ae ?_)
    refine Filter.Eventually.of_forall fun r hr ↦ ?_
    rw [uIoc_of_le hs.1] at hr
    have hr_Icc : r ∈ Icc 0 τ := ⟨hr.1.le, hr.2.trans hs.2⟩
    rw [timeExtension_of_mem hτ.le (timeDerivL w) x ⟨r, hr_Icc⟩,
      timeExtension_of_mem hτ.le w₁ x ⟨r, hr_Icc⟩, hw₁ x hx ⟨r, hr_Icc⟩]
  exact timeExtension_slice_sub_eq_integral hQ.isOpen hτ
    (C := ‖(spatialSecondFDerivL w₁).toBoundedContinuousFunction‖) one_lt_two hs
    w w₁ (spatialFDerivL w) (spatialFDerivL w₁)
    (valueL w₁).continuous (spatialFDerivL w).continuous (spatialFDerivL w₁).continuous
    hsub_val (fun t x ↦ w.hasSpatialFDerivAt t x)
    (fun y x₀ r hr ↦ by
      have hr_Icc : r ∈ Icc 0 τ := ⟨hr.1, hr.2.trans hs.2⟩
      let rt : Icc (0 : ℝ) τ := ⟨r, hr_Icc⟩
      let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
        timeExtension hτ.le w₁ z r - timeExtension hτ.le (spatialFDerivL w₁) x₀ r (z - x₀)
      have hfd : ∀ z ∈ closedBall x₀ ‖y - x₀‖, HasFDerivWithinAt φ
          (timeExtension hτ.le (spatialFDerivL w₁) z r -
            timeExtension hτ.le (spatialFDerivL w₁) x₀ r) (closedBall x₀ ‖y - x₀‖) z :=
        fun z _ ↦ by
          have h1 : HasFDerivAt (fun z' ↦ timeExtension hτ.le w₁ z' r)
              (timeExtension hτ.le (spatialFDerivL w₁) z r) z := by
            have heq : (fun z' ↦ timeExtension hτ.le w₁ z' r) = fun z' ↦ w₁ (slabMk z' rt) :=
              funext fun z' ↦ timeExtension_of_mem hτ.le w₁ z' rt
            rw [heq, timeExtension_of_mem hτ.le (spatialFDerivL w₁) z rt]
            exact w₁.hasSpatialFDerivAt rt z
          have hid : HasFDerivAt (fun z' : EuclideanSpace ℝ (Fin n) ↦ z' - x₀)
              (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) z :=
            (hasFDerivAt_id z).sub_const x₀
          have h2 : HasFDerivAt (fun z' ↦ timeExtension hτ.le (spatialFDerivL w₁) x₀ r (z' - x₀))
              (timeExtension hτ.le (spatialFDerivL w₁) x₀ r) z :=
            ((timeExtension hτ.le (spatialFDerivL w₁) x₀ r).hasFDerivAt.comp z hid).congr_fderiv
              (ContinuousLinearMap.comp_id _)
          exact (h1.sub h2).hasFDerivWithinAt
      have hbd : ∀ z ∈ closedBall x₀ ‖y - x₀‖,
          ‖timeExtension hτ.le (spatialFDerivL w₁) z r -
            timeExtension hτ.le (spatialFDerivL w₁) x₀ r‖ ≤
            ‖(spatialSecondFDerivL w₁).toBoundedContinuousFunction‖ * ‖y - x₀‖ := fun z hz ↦ by
        rw [timeExtension_of_mem hτ.le (spatialFDerivL w₁) z rt,
          timeExtension_of_mem hτ.le (spatialFDerivL w₁) x₀ rt]
        have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (f := fun z' ↦ spatialFDerivL w₁ (slabMk z' rt))
          (f' := fun z' ↦ spatialSecondFDerivL w₁ (slabMk z' rt))
          (s := univ) (C := ‖(spatialSecondFDerivL w₁).toBoundedContinuousFunction‖)
          (fun z' _ ↦ (w₁.hasSpatialSecondFDerivAt rt z').hasFDerivWithinAt)
          (fun z' _ ↦ by
            rw [← HolderSpace.toBoundedContinuousFunction_apply]
            exact (spatialSecondFDerivL w₁).toBoundedContinuousFunction.norm_coe_le_norm _)
          convex_univ (mem_univ x₀) (mem_univ z)
        rw [mem_closedBall, dist_eq_norm] at hz
        exact hmv.trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
      have hm := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hfd hbd
        (convex_closedBall x₀ ‖y - x₀‖) (mem_closedBall_self (norm_nonneg _))
        (by rw [mem_closedBall, dist_eq_norm])
      have hsub : φ y - φ x₀ = timeExtension hτ.le w₁ y r - timeExtension hτ.le w₁ x₀ r -
          timeExtension hτ.le (spatialFDerivL w₁) x₀ r (y - x₀) := by
        simp only [φ, sub_self, map_zero, sub_zero]; ring
      rw [← hsub]
      refine hm.trans (le_of_eq ?_)
      rw [Real.rpow_two, sq, mul_assoc])

private lemma timeExtension_spatialSecondFDerivL_sub_eq_integral {α : ℝ≥0} (hα : 0 < α)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : IsSmoothBoundedDomain Q)
    {τ : ℝ} (hτ : 0 < τ)
    {w w₁ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ}
    (hw₁ : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ, w₁ (slabMk x t) = timeDerivL w (slabMk x t))
    {s : ℝ} (hs : s ∈ Icc 0 τ) :
    ∀ x ∈ closure Q,
      timeExtension hτ.le (spatialSecondFDerivL w) x s -
          timeExtension hτ.le (spatialSecondFDerivL w) x 0 =
        ∫ r in (0 : ℝ)..s, timeExtension hτ.le (spatialSecondFDerivL w₁) x r :=
  timeExtension_slice_sub_eq_integral hQ.isOpen hτ (C := ‖spatialSecondFDerivL w₁‖)
    (by have : (0 : ℝ) < α := hα; linarith : (1 : ℝ) < 1 + (α : ℝ)) hs
    (spatialFDerivL w) (spatialFDerivL w₁) (spatialSecondFDerivL w) (spatialSecondFDerivL w₁)
    (spatialFDerivL w₁).continuous (spatialSecondFDerivL w).continuous
    (spatialSecondFDerivL w₁).continuous
    (timeExtension_spatialFDerivL_sub_eq_integral hQ hτ hw₁ hs)
    (fun t x ↦ w.hasSpatialSecondFDerivAt t x)
    (fun y x₀ r hr ↦ by
      have hr_Icc : r ∈ Icc 0 τ := ⟨hr.1, hr.2.trans hs.2⟩
      let rt : Icc (0 : ℝ) τ := ⟨r, hr_Icc⟩
      let ψ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun z ↦
        timeExtension hτ.le (spatialFDerivL w₁) z r -
          timeExtension hτ.le (spatialSecondFDerivL w₁) x₀ r (z - x₀)
      have hfd : ∀ z ∈ closedBall x₀ ‖y - x₀‖, HasFDerivWithinAt ψ
          (timeExtension hτ.le (spatialSecondFDerivL w₁) z r -
            timeExtension hτ.le (spatialSecondFDerivL w₁) x₀ r) (closedBall x₀ ‖y - x₀‖) z :=
        fun z _ ↦ by
          have h1 : HasFDerivAt (fun z' ↦ timeExtension hτ.le (spatialFDerivL w₁) z' r)
              (timeExtension hτ.le (spatialSecondFDerivL w₁) z r) z := by
            have heq : (fun z' ↦ timeExtension hτ.le (spatialFDerivL w₁) z' r) =
                fun z' ↦ spatialFDerivL w₁ (slabMk z' rt) := by
              ext z' v
              exact congrArg (· v) (timeExtension_of_mem hτ.le (spatialFDerivL w₁) z' rt)
            rw [heq, timeExtension_of_mem hτ.le (spatialSecondFDerivL w₁) z rt]
            exact w₁.hasSpatialSecondFDerivAt rt z
          have hid : HasFDerivAt (fun z' : EuclideanSpace ℝ (Fin n) ↦ z' - x₀)
              (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) z :=
            (hasFDerivAt_id z).sub_const x₀
          have h2 : HasFDerivAt
              (fun z' ↦ timeExtension hτ.le (spatialSecondFDerivL w₁) x₀ r (z' - x₀))
              (timeExtension hτ.le (spatialSecondFDerivL w₁) x₀ r) z :=
            ((timeExtension hτ.le (spatialSecondFDerivL w₁) x₀ r).hasFDerivAt.comp z
              hid).congr_fderiv (ContinuousLinearMap.comp_id _)
          exact (h1.sub h2).hasFDerivWithinAt
      have hbd : ∀ z ∈ closedBall x₀ ‖y - x₀‖,
          ‖timeExtension hτ.le (spatialSecondFDerivL w₁) z r -
            timeExtension hτ.le (spatialSecondFDerivL w₁) x₀ r‖ ≤
            ‖spatialSecondFDerivL w₁‖ * ‖y - x₀‖ ^ (α : ℝ) := fun z hz ↦ by
        have hhold := holderWith_timeExtension_holderSpace hτ.le (spatialSecondFDerivL w₁) r z x₀
        rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm] at hhold
        rw [← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (NNReal.coe_nonneg α),
          ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at hhold
        have h1 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg _)
          (Real.rpow_nonneg (norm_nonneg _) _))).mp hhold
        rw [mem_closedBall, dist_eq_norm] at hz
        exact h1.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hz (NNReal.coe_nonneg α)) (norm_nonneg _))
      have hm := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hfd hbd
        (convex_closedBall x₀ ‖y - x₀‖) (mem_closedBall_self (norm_nonneg _))
        (by rw [mem_closedBall, dist_eq_norm])
      have hpow : ‖y - x₀‖ ^ (α : ℝ) * ‖y - x₀‖ = ‖y - x₀‖ ^ (1 + (α : ℝ)) := by
        by_cases h0 : ‖y - x₀‖ = 0
        · have hne : (1 + (α : ℝ)) ≠ 0 := by positivity
          simp [h0, hne]
        · have hpos : 0 < ‖y - x₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
          calc ‖y - x₀‖ ^ (α : ℝ) * ‖y - x₀‖
              = ‖y - x₀‖ ^ (α : ℝ) * ‖y - x₀‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = ‖y - x₀‖ ^ ((α : ℝ) + 1) := (Real.rpow_add hpos _ _).symm
            _ = ‖y - x₀‖ ^ (1 + (α : ℝ)) := by ring_nf
      have hsub : ψ y - ψ x₀ = timeExtension hτ.le (spatialFDerivL w₁) y r -
          timeExtension hτ.le (spatialFDerivL w₁) x₀ r -
          timeExtension hτ.le (spatialSecondFDerivL w₁) x₀ r (y - x₀) := by
        simp only [ψ, sub_self, map_zero, sub_zero]; abel
      rw [← hsub]
      refine hm.trans (le_of_eq ?_)
      rw [mul_assoc, hpow])

/-- Commutation of time and spatial derivatives on `closure Q × [0, τ]` for
`w₁ = timeDerivL w` in `ParabolicC2HolderSpace α` with `0 < α`. -/
public lemma hasDerivWithinAt_jet4Of_of_timeDerivL_eq {α : ℝ≥0} (hα : 0 < α)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : IsSmoothBoundedDomain Q)
    {τ : ℝ} (hτ : 0 < τ)
    {w w₁ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ}
    (hw₁ : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ, w₁ (slabMk x t) = timeDerivL w (slabMk x t))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Q) (s : ℝ) (hs : s ∈ Icc 0 τ) :
    HasDerivWithinAt
      (fun r : ℝ ↦
        (w (slabMk x (projIcc 0 τ hτ.le r)),
         gradient (fun y ↦ w (slabMk y (projIcc 0 τ hτ.le r))) x,
         hessianMatrix (fun y ↦ w (slabMk y (projIcc 0 τ hτ.le r))) x))
      (w₁ (slabMk x ⟨s, hs⟩),
       gradient (fun y ↦ w₁ (slabMk y ⟨s, hs⟩)) x,
       hessianMatrix (fun y ↦ w₁ (slabMk y ⟨s, hs⟩)) x)
      (Icc 0 τ) s := by
  have hd_v : HasDerivWithinAt (timeExtension hτ.le w x) (w₁ (slabMk x ⟨s, hs⟩)) (Icc 0 τ) s := by
    have hd := w.hasTimeDerivWithinAt x ⟨s, hs⟩
    rwa [← hw₁ x hx ⟨s, hs⟩] at hd
  have hd_dx := hasDerivWithinAt_of_timeExtension_integral hτ (spatialFDerivL w)
    (spatialFDerivL w₁) (spatialFDerivL w₁).continuous x ⟨s, hs⟩
    (fun r hr ↦ timeExtension_spatialFDerivL_sub_eq_integral hQ hτ hw₁ hr x hx)
  have hd_dxx := hasDerivWithinAt_of_timeExtension_integral hτ (spatialSecondFDerivL w)
    (spatialSecondFDerivL w₁) (spatialSecondFDerivL w₁).continuous x ⟨s, hs⟩
    (fun r hr ↦ timeExtension_spatialSecondFDerivL_sub_eq_integral hα hQ hτ hw₁ hr x hx)
  have h1 : HasDerivWithinAt
      (fun r : ℝ ↦ w (slabMk x (projIcc 0 τ hτ.le r)))
      (w₁ (slabMk x ⟨s, hs⟩)) (Icc 0 τ) s := by
    simpa only [timeExtension_def] using hd_v
  have h2 : HasDerivWithinAt
      (fun r : ℝ ↦ gradient (fun y ↦ w (slabMk y (projIcc 0 τ hτ.le r))) x)
      (gradient (fun y ↦ w₁ (slabMk y ⟨s, hs⟩)) x) (Icc 0 τ) s := by
    have heq : (fun r : ℝ ↦
          gradient (fun y ↦ w (slabMk y (projIcc 0 τ hτ.le r))) x) =
        fun r ↦ gradOfCLM (timeExtension hτ.le (spatialFDerivL w) x r) := by
      ext r k
      rw [← gradOfCLM_fderiv, timeExtension_def, (w.hasSpatialFDerivAt _ x).fderiv]
    rw [heq, ← gradOfCLM_fderiv, (w₁.hasSpatialFDerivAt ⟨s, hs⟩ x).fderiv]
    exact (gradOfCLM (n := n)).hasFDerivAt.comp_hasDerivWithinAt s hd_dx
  have h3 : HasDerivWithinAt
      (fun r : ℝ ↦ hessianMatrix
        (fun y ↦ w (slabMk y (projIcc 0 τ hτ.le r))) x)
      (hessianMatrix (fun y ↦ w₁ (slabMk y ⟨s, hs⟩)) x) (Icc 0 τ) s := by
    have heq : (fun r : ℝ ↦ hessianMatrix
          (fun y ↦ w (slabMk y (projIcc 0 τ hτ.le r))) x) =
        fun r ↦ hessOfCLM (timeExtension hτ.le (spatialSecondFDerivL w) x r) := by
      ext r i j
      rw [hessOfCLM_apply, hessianMatrix_apply, w.fderiv_fderiv_eq, timeExtension_def]
    have hrhs : hessianMatrix (fun y ↦ w₁ (slabMk y ⟨s, hs⟩)) x =
        hessOfCLM (spatialSecondFDerivL w₁ (slabMk x ⟨s, hs⟩)) := by
      ext i j
      rw [hessOfCLM_apply, hessianMatrix_apply, w₁.fderiv_fderiv_eq]
    have hcomp := (hessOfCLM (n := n)).hasFDerivAt.comp_hasDerivWithinAt s hd_dxx
    change HasDerivWithinAt (fun r ↦ hessOfCLM (timeExtension hτ.le (spatialSecondFDerivL w) x r))
      (hessOfCLM (spatialSecondFDerivL w₁ (slabMk x ⟨s, hs⟩))) (Icc 0 τ) s at hcomp
    rwa [← heq, ← hrhs] at hcomp
  exact h1.prodMk (h2.prodMk h3)

end PaperLib.Analysis.PDE

end
