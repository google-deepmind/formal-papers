/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.BoundaryTangentialGrid
public import Mathlib.Analysis.Matrix.Normed

import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.HolderNemytskii
import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.InteriorBaseStep
import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicLocalization
import PaperLib.Analysis.PDE.NonlinearParabolicRegularity.DiffQuotLinearization
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Holder.Algebra
import TauCeti.Analysis.PDE.Parabolic.Holder.Bilinear
import TauCeti.Analysis.PDE.Parabolic.Holder.Smooth

/-!
# First-Order Half-Space Tangential Difference-Quotient Bootstrap

Under standard Lean axioms, provides the first-order half-space tangential difference-quotient
regularity bootstrap `boundary_tangential_diffQuot_base` and its localized extension bound
`base_U_bounds` for `ParabolicC2HolderSpace α` solutions (`0 < α ≤ 1`) of smooth fully nonlinear
uniformly parabolic equations on a flat boundary cylinder
`{y ∈ ball 0 r_hi | 0 ≤ y (lastIdx hn)} × [0, τ]`, building on the general linearization,
parabolicity, and compactness results in
`PaperLib.Analysis.PDE.NonlinearParabolicRegularity.DiffQuotLinearization`.

## Main declarations

* `PaperLib.Analysis.PDE.base_U_bounds`
* `PaperLib.Analysis.PDE.boundary_tangential_diffQuot_base`
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE

open Filter Function Matrix Metric Set Topology TauCeti TauCeti.PDE ParabolicSpaceTime
  ParabolicC2HolderSpace
open scoped ContDiff Matrix.Norms.Elementwise NNReal ENNReal BoundedContinuousFunction Interval

variable {n : ℕ}

/-! ### Half-space tangential difference-quotient localization and bootstrap -/

section BoundaryTangentialBase

private lemma base_hrhs_supp {α : ℝ≥0} {τ r_out : ℝ} (hτ : 0 < τ)
    (χ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hχ_supp : tsupport χ ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out)
    (w_χ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hwχ_eq : ∀ p, w_χ p = χ p.val.space)
    (χ_hs : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hχhs_eq : ∀ p, χ_hs p = χ p.val.space)
    (dχ_hs : Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hdχ_hs : ∀ i p, dχ_hs i p = spatialFDerivL w_χ p (EuclideanSpace.single i 1))
    (ddχ_hs : Fin n → Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hddχ_hs : ∀ i j p, ddχ_hs i j p =
      spatialSecondFDerivL w_χ p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (B₀ B₁ : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (B₂ : Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (dw_val : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (dw_dx : Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (a_h : Fin n → Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ) :
    ∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out, ∀ t : Icc (0 : ℝ) τ,
      (χ_hs * (B₀ + B₁ * dw_val + ∑ i : Fin n, B₂ i * dw_dx i) -
        ∑ i : Fin n, ∑ j : Fin n, a_h i j *
          (dχ_hs i * dw_dx j + dχ_hs j * dw_dx i + ddχ_hs i j * dw_val))
        (slabMk x t) = 0 := fun x hx t ↦ by
  have hopen : IsOpen (closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out)ᶜ :=
    isClosed_closedBall.isOpen_compl
  have hev_χ : χ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (hopen.mem_nhds hx) fun z hz ↦
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hz (hχ_supp hmem)
  have hχ0 : χ x = 0 := hev_χ.self_of_nhds
  have hdχ0 : ∀ i, dχ_hs i (slabMk x t) = 0 := fun i ↦ by
    rw [hdχ_hs]
    have hev : (fun y ↦ w_χ (slabMk y t)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      hev_χ.mono fun y hy ↦ by dsimp only; rw [hwχ_eq, space_slabMk]; exact hy
    rw [← (w_χ.hasSpatialFDerivAt t x).fderiv, hev.fderiv_eq, fderiv_const_apply]; simp
  have hddχ0 : ∀ i j, ddχ_hs i j (slabMk x t) = 0 := fun i j ↦ by
    rw [hddχ_hs]
    have hev : (fun y ↦ spatialFDerivL w_χ (slabMk y t)) =ᶠ[𝓝 x]
        fun _ ↦ (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy ↦ by
        have hevy : (fun z ↦ w_χ (slabMk z t)) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (hopen.mem_nhds hy) fun z hz ↦ by
            dsimp only; rw [hwχ_eq, space_slabMk]
            exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hz (hχ_supp hmem)
        dsimp only
        rw [← (w_χ.hasSpatialFDerivAt t y).fderiv, hevy.fderiv_eq, fderiv_const_apply]
    rw [← (w_χ.hasSpatialSecondFDerivAt t x).fderiv, hev.fderiv_eq, fderiv_const_apply]; simp
  have hcomm0 : ∀ i j, (dχ_hs i * dw_dx j + dχ_hs j * dw_dx i + ddχ_hs i j * dw_val)
      (slabMk x t) = 0 := fun i j ↦ by
    simp only [HolderSpace.add_apply, HolderSpace.mul_apply, hdχ0, hddχ0, zero_mul, add_zero]
  simp only [HolderSpace.sub_apply, HolderSpace.mul_apply, HolderSpace.sum_apply,
    hχhs_eq, space_slabMk, hχ0, hcomm0, zero_mul, mul_zero, Finset.sum_const_zero, sub_self]

private lemma base_huxx {α : ℝ≥0} (hα1 : α ≤ 1) {τ : ℝ} (hτ : 0 < τ)
    (χ : EuclideanSpace ℝ (Fin n) → ℝ)
    (w_χ dw u_h : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hwχ_eq : ∀ p, w_χ p = χ p.val.space)
    (hu_def : u_h = ContinuousLinearMap.compParabolicC2Holder₂
      (ContinuousLinearMap.mul ℝ ℝ) hα1 w_χ dw)
    (dχ_hs : Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hdχ_hs : ∀ i p, dχ_hs i p = spatialFDerivL w_χ p (EuclideanSpace.single i 1))
    (ddχ_hs : Fin n → Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hddχ_hs : ∀ i j p, ddχ_hs i j p =
      spatialSecondFDerivL w_χ p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (dw_val : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hdw_val : dw_val = valueHolderL hα1 dw)
    (dw_dx : Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hdw_dx : ∀ i, dw_dx i =
      HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1))
        (spatialFDerivHolderL hα1 dw))
    (y : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ) (i j : Fin n) :
    spatialSecondFDerivL u_h (slabMk y t)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      χ y * spatialSecondFDerivL dw (slabMk y t)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        (dχ_hs i * dw_dx j + dχ_hs j * dw_dx i + ddχ_hs i j * dw_val) (slabMk y t) := by
  rw [hu_def, ContinuousLinearMap.spatialSecondFDerivL_compParabolicC2Holder₂]
  simp only [ContinuousLinearMap.mul_apply', HolderSpace.add_apply, HolderSpace.mul_apply,
    hwχ_eq, space_slabMk, hdχ_hs, hddχ_hs, hdw_dx, hdw_val,
    HolderSpace.compLeftL_apply, ContinuousLinearMap.apply_apply,
    spatialFDerivHolderL_apply, valueHolderL_apply]
  ring

private lemma symm_doubleSum_eq {n : ℕ} (A S : Fin n → Fin n → ℝ)
    (hS : ∀ i j, S j i = S i j) :
    ∑ i : Fin n, ∑ j : Fin n, ((1 / 2 : ℝ) * (A i j + A j i)) * S i j =
      ∑ i : Fin n, ∑ j : Fin n, A i j * S i j := by
  have h1 : ∑ i : Fin n, ∑ j : Fin n, ((1 / 2 : ℝ) * (A i j + A j i)) * S i j =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, A i j * S i j +
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, A j i * S i j := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ i : Fin n, ∑ j : Fin n, A j i * S i j =
      ∑ i : Fin n, ∑ j : Fin n, A i j * S i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hS i j]
  rw [h1, h2]; ring

private lemma shift_mem_ball_of_closedBall {r_out r_cut r_mid r_hi h₀ h : ℝ}
    (hrc1 : r_out < r_cut) (hrc3 : r_mid < r_hi)
    (hh₀_3 : h₀ ≤ r_mid - r_cut) (hh_le : |h| ≤ h₀)
    {y e_s : EuclideanSpace ℝ (Fin n)} (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out)
    (he : ‖e_s‖ = 1) :
    y + h • e_s ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi := by
  rw [mem_ball, dist_zero_right]
  rw [mem_closedBall, dist_zero_right] at hy
  calc ‖y + h • e_s‖ ≤ ‖y‖ + ‖h • e_s‖ := norm_add_le _ _
    _ ≤ r_out + |h| := by rw [norm_smul, Real.norm_eq_abs, he, mul_one]; linarith only [hy]
    _ < r_hi := by linarith only [hrc1, hrc3, hh₀_3, hh_le]

private lemma base_hpde_eq (hn : 0 < n) {α : ℝ≥0} (hα1 : α ≤ 1)
    {F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ} (hF_cd : ContDiff ℝ ∞ F_ext)
    (hcont_fdv : ∀ v : EuclideanSpace ℝ (Fin n) × BootJet4 n,
      Continuous (fun q ↦ fderiv ℝ F_ext q v))
    {τ : ℝ} (hτ : 0 < τ)
    {r_out r_cut r_mid r_hi h₀ : ℝ}
    (hrc1 : r_out < r_cut) (hrc2 : r_cut < r_mid) (hrc3 : r_mid < r_hi)
    (hh₀_3 : h₀ ≤ r_mid - r_cut)
    (w w_succ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hw_dt : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi, 0 ≤ y (lastIdx hn) →
      ∀ t : Icc (0 : ℝ) τ, w_succ (slabMk y t) = timeDerivL w (slabMk y t))
    (hw_pde : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi, 0 ≤ y (lastIdx hn) →
      ∀ t : Icc (0 : ℝ) τ, w_succ (slabMk y t) = F_ext (bootJetOf w y t))
    (s : Fin n) (hs : s ≠ lastIdx hn) {h : ℝ} (hh_ne : h ≠ 0) (hh_le : |h| ≤ h₀)
    (χ : EuclideanSpace ℝ (Fin n) → ℝ)
    (w_χ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hwχ_eq : ∀ p, w_χ p = χ p.val.space) (hwχ_dt : timeDerivL w_χ = 0)
    (χ_hs : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hχhs_eq : ∀ p, χ_hs p = χ p.val.space)
    (dχ_hs : Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hdχ_hs : ∀ i p, dχ_hs i p = spatialFDerivL w_χ p (EuclideanSpace.single i 1))
    (ddχ_hs : Fin n → Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hddχ_hs : ∀ i j p, ddχ_hs i j p =
      spatialSecondFDerivL w_χ p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (B₀ B₁ : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (B₂ : Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (A_hs : Fin n → Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hB₀_eq : ∀ p, B₀ p = ∫ θ in (0 : ℝ)..1,
      fderiv ℝ F_ext
        ((1 - θ) • bootJetOf w p.val.space (slabTime p) +
          θ • bootJetOf w (p.val.space + h • EuclideanSpace.single s 1) (slabTime p))
        (EuclideanSpace.single s 1, 0, 0, 0))
    (hB₁_eq : ∀ p, B₁ p = ∫ θ in (0 : ℝ)..1,
      fderiv ℝ F_ext
        ((1 - θ) • bootJetOf w p.val.space (slabTime p) +
          θ • bootJetOf w (p.val.space + h • EuclideanSpace.single s 1) (slabTime p))
        (0, 1, 0, 0))
    (hB₂_eq : ∀ i p, B₂ i p = ∫ θ in (0 : ℝ)..1,
      fderiv ℝ F_ext
        ((1 - θ) • bootJetOf w p.val.space (slabTime p) +
          θ • bootJetOf w (p.val.space + h • EuclideanSpace.single s 1) (slabTime p))
        (0, 0, EuclideanSpace.single i 1, 0))
    (hA_eq : ∀ i j p, A_hs i j p = ∫ θ in (0 : ℝ)..1,
      fderiv ℝ F_ext
        ((1 - θ) • bootJetOf w p.val.space (slabTime p) +
          θ • bootJetOf w (p.val.space + h • EuclideanSpace.single s 1) (slabTime p))
        (0, 0, 0, Matrix.single i j 1))
    (a_h : Fin n → Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (ha_def : ∀ i j, a_h i j = (1 / 2 : ℝ) • (A_hs i j + A_hs j i))
    (dw : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hdw_def : dw = h⁻¹ • (translateLIE α ℝ hτ (h • EuclideanSpace.single s 1) w - w))
    (dw_val : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hdw_val : dw_val = valueHolderL hα1 dw)
    (dw_dx : Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hdw_dx : ∀ i, dw_dx i =
      HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1))
        (spatialFDerivHolderL hα1 dw))
    (u_h : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hu_def : u_h = ContinuousLinearMap.compParabolicC2Holder₂
      (ContinuousLinearMap.mul ℝ ℝ) hα1 w_χ dw) :
    ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out,
      0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
        timeDerivL u_h (slabMk y t) -
          ∑ i : Fin n, ∑ j : Fin n, a_h i j (slabMk y t) *
            spatialSecondFDerivL u_h (slabMk y t)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          (χ_hs * (B₀ + B₁ * dw_val + ∑ i : Fin n, B₂ i * dw_dx i) -
            ∑ i : Fin n, ∑ j : Fin n, a_h i j *
              (dχ_hs i * dw_dx j + dχ_hs j * dw_dx i + ddχ_hs i j * dw_val))
            (slabMk y t) := by
  intro y hy_in hy_last t
  let e_s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
  have hy_hi : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi :=
    closedBall_subset_ball (hrc1.trans (hrc2.trans hrc3)) hy_in
  have hy_shift : y + h • e_s ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi :=
    shift_mem_ball_of_closedBall hrc1 hrc3 hh₀_3 hh_le hy_in (by simp [e_s])
  have hy_sh_last : 0 ≤ (y + h • e_s) (lastIdx hn) := by simp [hy_last, e_s, hs.symm]
  let p := slabMk y t
  let A_v : Fin n → Fin n → ℝ := fun i j ↦ A_hs i j p
  let U_v : Fin n → Fin n → ℝ := fun i j ↦
    spatialSecondFDerivL u_h p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  let D_v : Fin n → Fin n → ℝ := fun i j ↦
    spatialSecondFDerivL dw p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  let commTerm : Fin n → Fin n → HolderSpace α
      (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ := fun i j ↦
    dχ_hs i * dw_dx j + dχ_hs j * dw_dx i + ddχ_hs i j * dw_val
  let C_v : Fin n → Fin n → ℝ := fun i j ↦ commTerm i j p
  have ha_ev : ∀ i j, a_h i j p = (1 / 2 : ℝ) * (A_v i j + A_v j i) := fun i j ↦ by
    simp only [ha_def, HolderSpace.smul_apply, HolderSpace.add_apply, smul_eq_mul, A_v]
  have hut : timeDerivL u_h p = χ y * timeDerivL dw p := by
    rw [hu_def, ContinuousLinearMap.timeDerivL_compParabolicC2Holder₂,
      ContinuousLinearMap.mul_apply', ContinuousLinearMap.mul_apply',
      hwχ_eq, space_slabMk, hwχ_dt, HolderSpace.zero_apply, zero_mul, add_zero]
  have huxx : ∀ i j, U_v i j = χ y * D_v i j + C_v i j := fun i j ↦
    base_huxx hα1 hτ χ w_χ dw u_h hwχ_eq hu_def dχ_hs hdχ_hs ddχ_hs hddχ_hs
      dw_val hdw_val dw_dx hdw_dx y t i j
  have hsymm_U : ∀ i j, U_v j i = U_v i j := fun i j ↦ by
    simpa [U_v, p, u_h.fderiv_fderiv_eq t y] using
      ((u_h.contDiff_spatialSlice t).contDiffAt (x := y)).isSymmSndFDerivAt (by simp)
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  have hsymm_C : ∀ i j, C_v j i = C_v i j := fun i j ↦ by
    have hsymm_wχ : spatialSecondFDerivL w_χ p
          (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) =
        spatialSecondFDerivL w_χ p
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      simpa [p, w_χ.fderiv_fderiv_eq t y] using
        ((w_χ.contDiff_spatialSlice t).contDiffAt (x := y)).isSymmSndFDerivAt (by simp)
          (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
    simp only [C_v, commTerm, HolderSpace.add_apply, HolderSpace.mul_apply, hddχ_hs, hsymm_wχ]
    ring
  have ha_U : ∑ i : Fin n, ∑ j : Fin n, a_h i j p * U_v i j =
      ∑ i : Fin n, ∑ j : Fin n, A_v i j * U_v i j := by
    simp_rw [ha_ev]; exact symm_doubleSum_eq A_v U_v hsymm_U
  have ha_C : ∑ i : Fin n, ∑ j : Fin n, a_h i j p * C_v i j =
      ∑ i : Fin n, ∑ j : Fin n, A_v i j * C_v i j := by
    simp_rw [ha_ev]; exact symm_doubleSum_eq A_v C_v hsymm_C
  have hdt_dw : timeDerivL dw p =
      h⁻¹ * (F_ext (bootJetOf w (y + h • e_s) t) - F_ext (bootJetOf w y t)) := by
    have hdt : timeDerivL dw p =
        h⁻¹ * (timeDerivL w (slabMk (y + h • e_s) t) - timeDerivL w (slabMk y t)) := by
      simp [hdw_def, p, e_s, HolderSpace.smul_apply, HolderSpace.sub_apply,
        timeDerivL_translateLIE, slabSpaceMap_slabMk, smul_eq_mul]
    rw [hdt, ← hw_dt _ hy_shift hy_sh_last t, ← hw_dt _ hy_hi hy_last t,
      hw_pde _ hy_shift hy_sh_last t, hw_pde _ hy_hi hy_last t]
  have hftc : h⁻¹ * (F_ext (bootJetOf w (y + h • e_s) t) - F_ext (bootJetOf w y t)) =
      B₀ p + B₁ p * dw_val p + ∑ i : Fin n, B₂ i p * dw_dx i p +
      ∑ i : Fin n, ∑ j : Fin n, A_v i j * D_v i j := by
    have h0 := parabolic_diffQuot_linearization_ftc hα1 hF_cd hcont_fdv hτ w s hh_ne
      B₀ B₁ B₂ A_hs hB₀_eq hB₁_eq hB₂_eq hA_eq y t
    simpa only [p, A_v, D_v, hdw_val, hdw_dx, hdw_def, HolderSpace.compLeftL_apply,
      ContinuousLinearMap.apply_apply, spatialFDerivHolderL_apply] using h0
  have hsum_U : ∑ i : Fin n, ∑ j : Fin n, A_v i j * U_v i j =
      χ y * (∑ i : Fin n, ∑ j : Fin n, A_v i j * D_v i j) +
        ∑ i : Fin n, ∑ j : Fin n, A_v i j * C_v i j := by
    have h1 : ∑ i : Fin n, ∑ j : Fin n, A_v i j * U_v i j =
        ∑ i : Fin n, ∑ j : Fin n, (χ y * (A_v i j * D_v i j) + A_v i j * C_v i j) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [huxx i j]; ring
    rw [h1]; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hrhs_ev : (χ_hs * (B₀ + B₁ * dw_val + ∑ i : Fin n, B₂ i * dw_dx i) -
        ∑ i : Fin n, ∑ j : Fin n, a_h i j * commTerm i j) p =
      χ y * (B₀ p + B₁ p * dw_val p + ∑ i : Fin n, B₂ i p * dw_dx i p) -
        ∑ i : Fin n, ∑ j : Fin n, A_v i j * C_v i j := by
    simp only [HolderSpace.sub_apply, HolderSpace.mul_apply, HolderSpace.sum_apply,
      HolderSpace.add_apply, hχhs_eq, p, space_slabMk]
    rw [show (∑ i : Fin n, ∑ j : Fin n, a_h i j (slabMk y t) * commTerm i j (slabMk y t)) =
      ∑ i : Fin n, ∑ j : Fin n, a_h i j p * C_v i j from rfl, ha_C]
  change timeDerivL u_h p - ∑ i : Fin n, ∑ j : Fin n, a_h i j p * U_v i j =
    (χ_hs * (B₀ + B₁ * dw_val + ∑ i : Fin n, B₂ i * dw_dx i) -
      ∑ i : Fin n, ∑ j : Fin n, a_h i j * commTerm i j) p
  rw [hut, ha_U, hsum_U, hdt_dw, hftc, hrhs_ev]
  ring

/-- Constructs a compactly supported `C^{2, α}` (`α ≤ 1`) tangential difference-quotient extension
`U_h` agreeing with `dw` on `closedBall 0 r_in ∩ {y | 0 ≤ y (lastIdx hn)}` and satisfying the
uniform a priori norm bound. -/
lemma base_U_bounds (hn : 0 < n) {α : ℝ≥0} (hα1 : α ≤ 1) {τ : ℝ} (hτ : 0 < τ)
    (w_χ w_χout v_h w₀_h u_h dw :
      ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (χ χ_out : EuclideanSpace ℝ (Fin n) → ℝ)
    {r_in r_out r_supp : ℝ} (hr2 : r_in < r_out)
    (hχ_1 : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_in, χ x = 1)
    (hχout_1 : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out, χ_out x = 1)
    (hχout_supp : tsupport χ_out ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_supp)
    (hwχ_eq : ∀ p, w_χ p = χ p.val.space)
    (hwχout_eq : ∀ p, w_χout p = χ_out p.val.space)
    (hu_eq : u_h = ContinuousLinearMap.compParabolicC2Holder₂ (ContinuousLinearMap.mul ℝ ℝ)
      hα1 w_χ dw)
    {C_hs M_rhs M_a C_init : ℝ} (hChs : 0 < C_hs) (hMa_nn : 0 ≤ M_a)
    (rhs_h : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hv_eq : ∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
      (v_h + w₀_h) (slabMk y t) = u_h (slabMk y t))
    (hv_bd : ‖v_h‖ ≤ 2 * C_hs * (‖rhs_h‖ + (n : ℝ) ^ 2 * M_a * ‖w₀_h‖))
    (hrhs_bd : ‖rhs_h‖ ≤ M_rhs) (hw0_bd : ‖w₀_h‖ ≤ C_init) :
    ∃ U_h : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ,
      ‖U_h‖ ≤ 1200 * ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖w_χout‖ *
        (2 * C_hs * (M_rhs + (n : ℝ) ^ 2 * M_a * C_init) + C_init) + 1 ∧
      (∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_supp, ∀ t : Icc (0 : ℝ) τ,
        U_h (slabMk x t) = 0) ∧
      (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_in, 0 ≤ y (lastIdx hn) →
        ∀ t : Icc (0 : ℝ) τ, U_h (slabMk y t) = dw (slabMk y t)) := by
  refine ⟨ContinuousLinearMap.compParabolicC2Holder₂ (ContinuousLinearMap.mul ℝ ℝ) hα1
      w_χout (v_h + w₀_h), ?_, ?_, ?_⟩
  · have h1 := ContinuousLinearMap.norm_compParabolicC2Holder₂_apply_le
      (B := ContinuousLinearMap.mul ℝ ℝ) (hα := hα1) w_χout (v_h + w₀_h)
    have hstep : ‖rhs_h‖ + (n : ℝ) ^ 2 * M_a * ‖w₀_h‖ ≤
        M_rhs + (n : ℝ) ^ 2 * M_a * C_init :=
      add_le_add hrhs_bd (mul_le_mul_of_nonneg_left hw0_bd (mul_nonneg (sq_nonneg _) hMa_nn))
    have hv1 : ‖v_h‖ ≤ 2 * C_hs * (M_rhs + (n : ℝ) ^ 2 * M_a * C_init) :=
      le_trans hv_bd (mul_le_mul_of_nonneg_left hstep (mul_nonneg (by norm_num) hChs.le))
    have hvw : ‖v_h + w₀_h‖ ≤ 2 * C_hs * (M_rhs + (n : ℝ) ^ 2 * M_a * C_init) + C_init := by
      have htri : ‖v_h + w₀_h‖ ≤ ‖v_h‖ + ‖w₀_h‖ := by
        rw [ParabolicC2HolderSpace.norm_eq (v_h + w₀_h), ParabolicC2HolderSpace.norm_eq v_h,
          ParabolicC2HolderSpace.norm_eq w₀_h, map_add, map_add, map_add, map_add]
        linarith only [norm_add_le (valueL v_h) (valueL w₀_h),
          norm_add_le (spatialFDerivL v_h) (spatialFDerivL w₀_h),
          norm_add_le (spatialSecondFDerivL v_h) (spatialSecondFDerivL w₀_h),
          norm_add_le (timeDerivL v_h) (timeDerivL w₀_h)]
      exact le_trans htri (add_le_add hv1 hw0_bd)
    have hcoef_nn : 0 ≤ 1200 * ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖w_χout‖ := by positivity
    exact le_trans (le_trans h1 (mul_le_mul_of_nonneg_left hvw hcoef_nn))
      (le_add_of_nonneg_right zero_le_one)
  · intro x hx t
    rw [ContinuousLinearMap.compParabolicC2Holder₂_apply, ContinuousLinearMap.mul_apply',
      hwχout_eq, space_slabMk,
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hχout_supp hmem), zero_mul]
  · intro y hy hy_last t
    have hy_out : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out :=
      closedBall_subset_closedBall hr2.le hy
    rw [ContinuousLinearMap.compParabolicC2Holder₂_apply, ContinuousLinearMap.mul_apply',
      hwχout_eq, space_slabMk, hχout_1 y hy_out, one_mul, hv_eq y hy_last t, hu_eq,
      ContinuousLinearMap.compParabolicC2Holder₂_apply, ContinuousLinearMap.mul_apply',
      hwχ_eq, space_slabMk, hχ_1 y hy, one_mul]

/-- First-order half-space tangential difference-quotient bootstrap step for a `C^{2, α}`
(`0 < α ≤ 1`) solution `w` of a smooth fully nonlinear uniformly parabolic equation on the flat
boundary cylinder `{y ∈ ball 0 r_hi | 0 ≤ y (lastIdx hn)} × [0, τ]` with homogeneous Dirichlet
boundary condition on `{y (lastIdx hn) = 0}` and smooth initial slice. Constructs
`w_new ∈ ParabolicC2HolderSpace α` agreeing with the tangential derivative
`spatialFDerivL w · (EuclideanSpace.single s 1)` on
`{y ∈ closedBall 0 r_in | 0 ≤ y (lastIdx hn)} × [0, τ]` for any tangential index `s ≠ lastIdx hn`.
-/
private lemma base_hfv_ex {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ}
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hF_bd_dir : ∀ v q : EuclideanSpace ℝ (Fin n) × BootJet4 n, |fderiv ℝ F_ext q v| ≤ M₁ * ‖v‖)
    (hF_lip_dir : ∀ v q₁ q₂ : EuclideanSpace ℝ (Fin n) × BootJet4 n,
      |fderiv ℝ F_ext q₁ v - fderiv ℝ F_ext q₂ v| ≤ M₂ * ‖v‖ * dist q₁ q₂)
    (hcont_fdv : ∀ v : EuclideanSpace ℝ (Fin n) × BootJet4 n,
      Continuous (fun q ↦ fderiv ℝ F_ext q v))
    {τ : ℝ} (hτ : 0 < τ)
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    {s : Fin n} (v : EuclideanSpace ℝ (Fin n) × BootJet4 n) (h : ℝ) :
    ∃ fv : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      (∀ p, fv p = ∫ θ in (0 : ℝ)..1, fderiv ℝ F_ext
        ((1 - θ) • bootJetOf w p.val.space (slabTime p) +
          θ • bootJetOf w (p.val.space + h • EuclideanSpace.single s 1) (slabTime p)) v) ∧
      ‖fv‖ ≤ M₁ * ‖v‖ + max (2 * (M₁ * ‖v‖)) (M₂ * ‖v‖ * (2 + 2 * (((n : ℝ) + 6) * ‖w‖))) := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.mpr hα
  have hα_le1 : (α : ℝ) ≤ 1 := by exact_mod_cast hα1
  let e_s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
  let K_w : ℝ := ((n : ℝ) + 6) * ‖w‖
  have hKw_nn : 0 ≤ K_w := by positivity
  let seg_of : ℝ → slab (E := EuclideanSpace ℝ (Fin n)) 0 τ →
      EuclideanSpace ℝ (Fin n) × BootJet4 n :=
    fun θ p ↦ (1 - θ) • bootJetOf w p.val.space (slabTime p) +
      θ • bootJetOf w (p.val.space + h • e_s) (slabTime p)
  have hseg_hold : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ p q,
      dist (seg_of θ p) (seg_of θ q) ≤
        (1 + K_w) * dist p q + (1 + K_w) * dist p q ^ (α : ℝ) := fun θ hθ p q ↦ by
    have hdx : ‖p.val.space - q.val.space‖ ≤ dist p q := by
      rw [Subtype.dist_eq, ParabolicSpaceTime.dist_eq, dist_eq_norm]
      exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
    have hj_hold : ∀ u : EuclideanSpace ℝ (Fin n),
        ‖jet4Of w (p.val.space + u) (slabTime p) - jet4Of w (q.val.space + u) (slabTime q)‖ ≤
          K_w * dist p q ^ (α : ℝ) := fun u ↦ by
      have h1 := norm_jet4Of_sub_le_of_parabolicC2 hα hα1 w
        (p.val.space + u) (q.val.space + u) (slabTime p) (slabTime q)
      have hpd : parabolicDist (p.val.space + u, (slabTime p).val)
          (q.val.space + u, (slabTime q).val) = dist p q := by
        rw [Subtype.dist_eq, ParabolicSpaceTime.dist_eq, parabolicDist_def,
          coe_slabTime, coe_slabTime]
        congr 1
        rw [dist_eq_norm,
          show (p.val.space + u) - (q.val.space + u) = p.val.space - q.val.space by abel]
      rwa [hpd] at h1
    have hdiff : seg_of θ p - seg_of θ q =
        (1 - θ) • (bootJetOf w p.val.space (slabTime p) - bootJetOf w q.val.space (slabTime q)) +
        θ • (bootJetOf w (p.val.space + h • e_s) (slabTime p) -
          bootJetOf w (q.val.space + h • e_s) (slabTime q)) := by
      dsimp only [seg_of]; module
    have hb_le : ∀ u : EuclideanSpace ℝ (Fin n),
        ‖bootJetOf w (p.val.space + u) (slabTime p) - bootJetOf w (q.val.space + u) (slabTime q)‖ ≤
          dist p q + K_w * dist p q ^ (α : ℝ) := fun u ↦ by
      rw [bootJetOf_apply, bootJetOf_apply, Prod.norm_def]
      refine max_le ?_ ((hj_hold u).trans (le_add_of_nonneg_left dist_nonneg))
      change ‖(p.val.space + u) - (q.val.space + u)‖ ≤ dist p q + K_w * dist p q ^ (α : ℝ)
      rw [show (p.val.space + u) - (q.val.space + u) = p.val.space - q.val.space by abel]
      exact hdx.trans (le_add_of_nonneg_right (by positivity))
    rw [dist_eq_norm, hdiff]
    calc ‖(1 - θ) • (bootJetOf w p.val.space (slabTime p) - bootJetOf w q.val.space (slabTime q)) +
            θ • (bootJetOf w (p.val.space + h • e_s) (slabTime p) -
              bootJetOf w (q.val.space + h • e_s) (slabTime q))‖
        ≤ (1 - θ) * ‖bootJetOf w p.val.space (slabTime p) - bootJetOf w q.val.space (slabTime q)‖ +
          θ * ‖bootJetOf w (p.val.space + h • e_s) (slabTime p) -
            bootJetOf w (q.val.space + h • e_s) (slabTime q)‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith only [hθ.2]),
            Real.norm_of_nonneg hθ.1]
      _ ≤ (1 - θ) * (dist p q + K_w * dist p q ^ (α : ℝ)) +
          θ * (dist p q + K_w * dist p q ^ (α : ℝ)) := by
          gcongr
          · linarith only [hθ.2]
          · simpa using hb_le 0
          · exact hθ.1
          · exact hb_le (h • e_s)
      _ = dist p q + K_w * dist p q ^ (α : ℝ) := by ring
      _ ≤ (1 + K_w) * dist p q + (1 + K_w) * dist p q ^ (α : ℝ) := by
          nlinarith only [hKw_nn, dist_nonneg (x := p) (y := q),
            Real.rpow_nonneg (dist_nonneg (x := p) (y := q)) (α : ℝ)]
  let M_v := M₁ * ‖v‖
  let H_v := max (2 * M_v) (M₂ * ‖v‖ * (2 + 2 * K_w))
  have hg_bd : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ p, |fderiv ℝ F_ext (seg_of θ p) v| ≤ M_v :=
    fun θ _ p ↦ hF_bd_dir v (seg_of θ p)
  have hg_hold : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ p q,
      |fderiv ℝ F_ext (seg_of θ p) v - fderiv ℝ F_ext (seg_of θ q) v| ≤
        H_v * dist p q ^ (α : ℝ) := fun θ hθ p q ↦ by
    by_cases h1 : 1 ≤ dist p q
    · calc |fderiv ℝ F_ext (seg_of θ p) v - fderiv ℝ F_ext (seg_of θ q) v|
          ≤ |fderiv ℝ F_ext (seg_of θ p) v| + |fderiv ℝ F_ext (seg_of θ q) v| := abs_sub _ _
        _ ≤ 2 * M_v := by linarith only [hg_bd θ hθ p, hg_bd θ hθ q]
        _ ≤ H_v * dist p q ^ (α : ℝ) := by
            calc 2 * M_v = (2 * M_v) * 1 := (mul_one _).symm
              _ ≤ H_v * dist p q ^ (α : ℝ) :=
                  mul_le_mul (le_max_left _ _) (Real.one_le_rpow h1 hα_pos.le)
                    zero_le_one (by positivity)
    · push Not at h1
      have hle_d : dist p q ≤ dist p q ^ (α : ℝ) := by
        calc dist p q = dist p q ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ dist p q ^ (α : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge' dist_nonneg h1.le hα_pos.le hα_le1
      have hd_s := (hseg_hold θ hθ p q).trans (by
        calc (1 + K_w) * dist p q + (1 + K_w) * dist p q ^ (α : ℝ)
            ≤ (1 + K_w) * dist p q ^ (α : ℝ) + (1 + K_w) * dist p q ^ (α : ℝ) := by gcongr
          _ = (2 + 2 * K_w) * dist p q ^ (α : ℝ) := by ring)
      calc |fderiv ℝ F_ext (seg_of θ p) v - fderiv ℝ F_ext (seg_of θ q) v|
          ≤ M₂ * ‖v‖ * dist (seg_of θ p) (seg_of θ q) := hF_lip_dir v (seg_of θ p) (seg_of θ q)
        _ ≤ M₂ * ‖v‖ * ((2 + 2 * K_w) * dist p q ^ (α : ℝ)) :=
            mul_le_mul_of_nonneg_left hd_s (by positivity)
        _ ≤ H_v * dist p q ^ (α : ℝ) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (le_max_right _ _)
              (Real.rpow_nonneg dist_nonneg _)
  have hg_cont : ∀ p, ContinuousOn (fun θ ↦ fderiv ℝ F_ext (seg_of θ p) v) (Icc 0 1) := by
    intro p
    have hc_seg : Continuous (fun θ : ℝ ↦ seg_of θ p) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    exact ((hcont_fdv v).comp hc_seg).continuousOn
  exact holderSpace_intervalIntegral hα (by positivity) (by positivity) hg_cont hg_bd hg_hold

private lemma base_hU_bd (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ} (hF_cd : ContDiff ℝ ∞ F_ext)
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hF_bd_dir : ∀ v q : EuclideanSpace ℝ (Fin n) × BootJet4 n, |fderiv ℝ F_ext q v| ≤ M₁ * ‖v‖)
    (hF_lip_dir : ∀ v q₁ q₂ : EuclideanSpace ℝ (Fin n) × BootJet4 n,
      |fderiv ℝ F_ext q₁ v - fderiv ℝ F_ext q₂ v| ≤ M₂ * ‖v‖ * dist q₁ q₂)
    (hcont_fdv : ∀ v : EuclideanSpace ℝ (Fin n) × BootJet4 n,
      Continuous (fun q ↦ fderiv ℝ F_ext q v))
    {lam₁ Lam₁ δ_par : ℝ} (hlam₁ : 0 < lam₁) (hLam₁ : lam₁ ≤ Lam₁)
    {K_tube : Set (EuclideanSpace ℝ (Fin n) × BootJet4 n)}
    (hpar_thick : ∀ q₀ ∈ K_tube, ∀ q : EuclideanSpace ℝ (Fin n) × BootJet4 n, dist q q₀ ≤ δ_par →
      ∀ ξ : EuclideanSpace ℝ (Fin n),
        (lam₁ / 2) * ‖ξ‖ ^ 2 ≤
          (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R))
            q.2.2.2).toQuadraticForm' ξ ∧
        (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R))
            q.2.2.2).toQuadraticForm' ξ ≤
          (2 * Lam₁) * ‖ξ‖ ^ 2)
    {C_hs : ℝ} (hChs : 0 < C_hs)
    (hsolve : ∀ {τ' : ℝ} (hτ' : 0 < τ'), τ' ≤ 1 →
      ∀ (A : Matrix (Fin n) (Fin n) ℝ), IsUniformlyParabolicMatrix (lam₁ / 2) (2 * Lam₁) A →
        ∀ (f : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ') ℝ),
          (∀ y, y (lastIdx hn) = 0 → f (slabMk y ⟨0, left_mem_Icc.mpr hτ'.le⟩) = 0) →
          ∃ v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ',
            (∀ y, v (slabMk y ⟨0, left_mem_Icc.mpr hτ'.le⟩) = 0) ∧
            (∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) τ', v (slabMk y t) = 0) ∧
            (∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ',
              timeDerivL v (slabMk y t) -
                ∑ i, ∑ j, A i j * spatialSecondFDerivL v (slabMk y t)
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = f (slabMk y t)) ∧
            ‖v‖ ≤ C_hs * ‖f‖)
    {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {r_bdy δ_fr r_in r_out r_cut r_mid r_hi h₀ : ℝ} (hδ_fr : 0 ≤ δ_fr)
    (hr1 : 0 < r_in) (hr2 : r_in < r_out) (hrc1 : r_out < r_cut) (hrc2 : r_cut < r_mid)
    (hrc3 : r_mid < r_hi) (hr4 : r_hi ≤ r_bdy)
    (ζ₀ : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hζ_le : ∀ p, ‖ζ₀ p‖ ≤ 1)
    (hζ_supp : ∀ p, p.val.space ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * r_bdy) → ζ₀ p = 0)
    (hζ_one : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_bdy,
      ∀ t : Icc (0 : ℝ) τ, ζ₀ (slabMk x t) = 1)
    (w w_succ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hh₀_1 : h₀ ≤ (r_hi - r_mid) / 2)
    (hh₀_2 : h₀ + ((n : ℝ) + 6) * ‖w‖ * h₀ ^ (α : ℝ) ≤ δ_par)
    (hh₀_3 : h₀ ≤ r_mid - r_cut)
    {M_a : ℝ} (hMa_bd : M₁ + max (2 * M₁) (M₂ * (2 + 2 * (((n : ℝ) + 6) * ‖w‖))) ≤ M_a)
    (hsmall : C_hs * (n : ℝ) ^ 2 *
      (δ_fr * (1 + (nnHolderNorm α (ζ₀ : _ → _) : ℝ) * τ ^ ((α : ℝ) / 2)) +
        M_a * τ ^ ((α : ℝ) / 2)) ≤ 1 / 2)
    (ha_osc : ∀ (a : Fin n → Fin n → HolderSpace α
        (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ),
      (∀ i j, ‖a i j‖ ≤ M_a) →
      ∀ i j (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ),
        p.val.space ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * r_bdy) →
        ‖a i j p - a i j (slabMk 0 ⟨0, left_mem_Icc.mpr hτ.le⟩)‖ ≤ δ_fr)
    (hw_dt : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi, 0 ≤ y (lastIdx hn) →
      ∀ t : Icc (0 : ℝ) τ, w_succ (slabMk y t) = timeDerivL w (slabMk y t))
    (hw_pde : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi, 0 ≤ y (lastIdx hn) →
      ∀ t : Icc (0 : ℝ) τ, w_succ (slabMk y t) = F_ext (bootJetOf w y t))
    (hw_mem : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi, 0 ≤ y (lastIdx hn) →
      ∀ t : Icc (0 : ℝ) τ, bootJetOf w y t ∈ K_tube)
    (hw_bdy : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi, y (lastIdx hn) = 0 →
      ∀ t : Icc (0 : ℝ) τ, w (slabMk y t) = 0)
    {φ_init : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_init : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi, 0 ≤ y (lastIdx hn) →
      w (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩) = φ_init y)
    {s : Fin n} (hs : s ≠ lastIdx hn)
    (χ χ_out : EuclideanSpace ℝ (Fin n) → ℝ)
    (hχ_supp : tsupport χ ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out)
    (hχ_1 : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_in, χ x = 1)
    (hχout_supp : tsupport χ_out ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_cut)
    (hχout_1 : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out, χ_out x = 1)
    (w_χ w_χout : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hwχ_eq : ∀ p, w_χ p = χ p.val.space) (hwχ_dt : timeDerivL w_χ = 0)
    (hwχout_eq : ∀ p, w_χout p = χ_out p.val.space)
    (χ_hs : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hχhs_eq : ∀ p, χ_hs p = χ p.val.space)
    (dχ_hs : Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hdχ_hs : ∀ i p, dχ_hs i p = spatialFDerivL w_χ p (EuclideanSpace.single i 1))
    (ddχ_hs : Fin n → Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hddχ_hs : ∀ i j p, ddχ_hs i j p =
      spatialSecondFDerivL w_χ p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    {C_init : ℝ} (hCinit_nn : 0 ≤ C_init)
    (hCinit : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ (r_hi - r_mid) / 2 →
      ∃ w₀ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ,
        (∀ y (t : Icc (0 : ℝ) τ),
          w₀ (slabMk y t) = χ y * (h⁻¹ * (φ_init (y + h • EuclideanSpace.single s 1) - φ_init y))) ∧
        (∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out, ∀ t : Icc (0 : ℝ) τ,
          w₀ (slabMk x t) = 0) ∧
        timeDerivL w₀ = 0 ∧ ‖w₀‖ ≤ C_init) :
    ∃ M_U ≥ 0, ∀ {h : ℝ}, 0 < |h| → |h| ≤ h₀ →
      ∃ U_h : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ,
        ‖U_h‖ ≤ M_U ∧
        (∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_cut, ∀ t : Icc (0 : ℝ) τ,
          U_h (slabMk x t) = 0) ∧
        (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_in, 0 ≤ y (lastIdx hn) →
          ∀ t : Icc (0 : ℝ) τ, U_h (slabMk y t) =
            (h⁻¹ • (translateLIE α ℝ hτ (h • EuclideanSpace.single s 1) w - w)) (slabMk y t)) := by
  let t0 : Icc (0 : ℝ) τ := ⟨0, left_mem_Icc.mpr hτ.le⟩
  let e_s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
  have he_norm : ‖e_s‖ = 1 := by simp [e_s]
  let K_w : ℝ := ((n : ℝ) + 6) * ‖w‖
  let C_v : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ := fun v ↦
    M₁ * ‖v‖ + max (2 * (M₁ * ‖v‖)) (M₂ * ‖v‖ * (2 + 2 * K_w))
  have hCv_nn : ∀ v, 0 ≤ C_v v := fun v ↦ by dsimp only [C_v]; positivity
  let v_R : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × BootJet4 n :=
    fun i j ↦ (0, 0, 0, Matrix.single i j 1)
  have hvR_norm : ∀ i j, ‖v_R i j‖ = 1 := fun i j ↦ by
    dsimp only [v_R]
    have hms : ‖Matrix.single i j (1 : ℝ)‖ = 1 := by
      rw [Matrix.norm_def]
      refine le_antisymm ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro a; rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro b; by_cases h : i = a ∧ j = b <;> simp [h]
      · calc (1 : ℝ) = ‖Matrix.single i j (1 : ℝ) i j‖ := by simp
          _ ≤ ‖fun a b ↦ Matrix.single i j (1 : ℝ) a b‖ :=
              (norm_le_pi_norm _ j).trans
                (norm_le_pi_norm (fun a b ↦ Matrix.single i j (1 : ℝ) a b) i)
    simp [Prod.norm_def, hms]
  have hMa_nn : 0 ≤ M_a := by
    have h0 : 0 ≤ M₁ + max (2 * M₁) (M₂ * (2 + 2 * (((n : ℝ) + 6) * ‖w‖))) := by positivity
    exact h0.trans hMa_bd
  have hCv_vR : ∀ i j, C_v (v_R i j) ≤ M_a := fun i j ↦ by
    dsimp only [C_v, K_w]
    simp only [hvR_norm, mul_one]
    exact hMa_bd
  let B₀_v : EuclideanSpace ℝ (Fin n) × BootJet4 n := (e_s, 0, 0, 0)
  let B₁_v : EuclideanSpace ℝ (Fin n) × BootJet4 n := (0, 1, 0, 0)
  let B₂_v : Fin n → EuclideanSpace ℝ (Fin n) × BootJet4 n :=
    fun i ↦ (0, 0, EuclideanSpace.single i 1, 0)
  let M_rhs : ℝ := ‖χ_hs‖ * (C_v B₀_v + C_v B₁_v * (25 * ‖w‖ + 1) +
      ∑ i : Fin n, C_v (B₂_v i) * (25 * ‖w‖ + 1)) +
    ∑ i : Fin n, ∑ j : Fin n,
      M_a * (‖dχ_hs i‖ * (25 * ‖w‖ + 1) + ‖dχ_hs j‖ * (25 * ‖w‖ + 1) +
        ‖ddχ_hs i j‖ * (25 * ‖w‖ + 1))
  have hMrhs_nn : 0 ≤ M_rhs := by
    have h0 := hCv_nn B₀_v
    have h1 := hCv_nn B₁_v
    have h2 : 0 ≤ ∑ i : Fin n, C_v (B₂_v i) * (25 * ‖w‖ + 1) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hCv_nn (B₂_v i)) (by positivity)
    have h3 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
        M_a * (‖dχ_hs i‖ * (25 * ‖w‖ + 1) + ‖dχ_hs j‖ * (25 * ‖w‖ + 1) +
          ‖ddχ_hs i j‖ * (25 * ‖w‖ + 1)) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
    positivity
  let M_U : ℝ := 1200 * ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖w_χout‖ *
    (2 * C_hs * (M_rhs + (n : ℝ) ^ 2 * M_a * C_init) + C_init) + 1
  refine ⟨M_U, by positivity, fun {h} hh hh_le ↦ ?_⟩
  have hh_ne : h ≠ 0 := abs_pos.mp hh
  have hfv_ex : ∀ v : EuclideanSpace ℝ (Fin n) × BootJet4 n,
      ∃ fv : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
        (∀ p, fv p = ∫ θ in (0 : ℝ)..1, fderiv ℝ F_ext
          ((1 - θ) • bootJetOf w p.val.space (slabTime p) +
            θ • bootJetOf w (p.val.space + h • e_s) (slabTime p)) v) ∧
        ‖fv‖ ≤ C_v v :=
    fun v ↦ base_hfv_ex hα hα1 hM₁ hM₂ hF_bd_dir hF_lip_dir hcont_fdv hτ w v h
  have hA_ex : ∀ i j, ∃ fv : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      (∀ p, fv p = ∫ θ in (0 : ℝ)..1, fderiv ℝ F_ext
        ((1 - θ) • bootJetOf w p.val.space (slabTime p) +
          θ • bootJetOf w (p.val.space + h • e_s) (slabTime p)) (v_R i j)) ∧
      ‖fv‖ ≤ M_a := fun i j ↦ by
    obtain ⟨fv, hfv_eq, hfv_norm⟩ := hfv_ex (v_R i j)
    exact ⟨fv, hfv_eq, hfv_norm.trans (hCv_vR i j)⟩
  choose A_hs hA_eq hA_norm using hA_ex
  let a_h : Fin n → Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
    fun i j ↦ (1 / 2 : ℝ) • (A_hs i j + A_hs j i)
  have ha_norm : ∀ i j, ‖a_h i j‖ ≤ M_a := fun i j ↦ by
    dsimp only [a_h]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hsum := (norm_add_le (A_hs i j) (A_hs j i)).trans
      (add_le_add (hA_norm i j) (hA_norm j i))
    linarith only [hsum]
  let A₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ a_h i j (slabMk 0 t0)
  have hA₀_par : IsUniformlyParabolicMatrix (lam₁ / 2) (2 * Lam₁) A₀ :=
    symm_integral_isUniformlyParabolicMatrix hα hα1 hF_cd hcont_fdv hlam₁ hLam₁ hpar_thick hτ w
      0 t0 (hw_mem 0 (mem_ball_self (hr1.trans (hr2.trans (hrc1.trans (hrc2.trans hrc3)))))
        (le_refl 0) t0)
      hh₀_2 hh_le e_s he_norm A_hs a_h hA_eq (fun _ _ ↦ rfl)
  obtain ⟨B₀, hB₀_eq, hB₀_norm⟩ := hfv_ex B₀_v
  obtain ⟨B₁, hB₁_eq, hB₁_norm⟩ := hfv_ex B₁_v
  have hB₂_all : ∀ i, ∃ fv : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      (∀ p, fv p = ∫ θ in (0 : ℝ)..1, fderiv ℝ F_ext
        ((1 - θ) • bootJetOf w p.val.space (slabTime p) +
          θ • bootJetOf w (p.val.space + h • e_s) (slabTime p)) (B₂_v i)) ∧
      ‖fv‖ ≤ C_v (B₂_v i) := fun i ↦ hfv_ex (B₂_v i)
  choose B₂ hB₂_eq hB₂_norm using hB₂_all
  let dw := h⁻¹ • (translateLIE α ℝ hτ (h • EuclideanSpace.single s 1) w - w)
  let dw_val : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ := valueHolderL hα1 dw
  let dw_dx : Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ := fun i ↦
    HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1))
      (spatialFDerivHolderL hα1 dw)
  have hdw_val_bd : ‖dw_val‖ ≤ 25 * ‖w‖ + 1 :=
    (diffQuotSpatial_val_norm_le hα1 hτ s hh_ne w).trans (by linarith)
  have hdw_dx_bd : ∀ i, ‖dw_dx i‖ ≤ 25 * ‖w‖ + 1 := fun i ↦
    (diffQuotSpatial_dx_norm_le hα1 hτ s hh_ne w i).trans (by linarith [norm_nonneg w])
  let commTerm : Fin n → Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
    fun i j ↦ dχ_hs i * dw_dx j + dχ_hs j * dw_dx i + ddχ_hs i j * dw_val
  let rhs_h : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
    χ_hs * (B₀ + B₁ * dw_val + ∑ i : Fin n, B₂ i * dw_dx i) -
      ∑ i : Fin n, ∑ j : Fin n, a_h i j * commTerm i j
  let u_h := ContinuousLinearMap.compParabolicC2Holder₂ (ContinuousLinearMap.mul ℝ ℝ) hα1 w_χ dw
  obtain ⟨w₀_h, hw0_eq, hw0_supp, hw0_dt, hw0_bd⟩ := hCinit hh_ne (hh_le.trans hh₀_1)
  have hrhs_supp : ∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out,
      ∀ t : Icc (0 : ℝ) τ, rhs_h (slabMk x t) = 0 :=
    base_hrhs_supp hτ χ hχ_supp w_χ (fun p ↦ hwχ_eq p) χ_hs (fun p ↦ hχhs_eq p)
      dχ_hs hdχ_hs ddχ_hs hddχ_hs B₀ B₁ B₂ dw_val dw_dx a_h
  have hu_bdy : ∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) τ, u_h (slabMk y t) = 0 := by
    intro y hy t
    dsimp only [u_h]
    rw [ContinuousLinearMap.compParabolicC2Holder₂_apply, ContinuousLinearMap.mul_apply',
      hwχ_eq, space_slabMk]
    by_cases hy_in : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out
    · have hy_hi : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi :=
        closedBall_subset_ball (hrc1.trans (hrc2.trans hrc3)) hy_in
      have hy_sh_hi := shift_mem_ball_of_closedBall hrc1 hrc3 hh₀_3 hh_le hy_in he_norm
      have hy_sh_last : (y + h • e_s) (lastIdx hn) = 0 := by simp [hy, e_s, hs.symm]
      simp [dw, e_s, translateLIE_apply, slabSpaceMap_slabMk, hw_bdy y hy_hi hy t,
        hw_bdy (y + h • e_s) hy_sh_hi hy_sh_last t]
    · rw [image_eq_zero_of_notMem_tsupport fun hmem ↦ hy_in (hχ_supp hmem), zero_mul]
  have hu_supp : ∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out,
      ∀ t : Icc (0 : ℝ) τ, u_h (slabMk x t) = 0 := fun x hx t ↦ by
    dsimp only [u_h]
    rw [ContinuousLinearMap.compParabolicC2Holder₂_apply, ContinuousLinearMap.mul_apply',
      hwχ_eq, space_slabMk,
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hχ_supp hmem), zero_mul]
  have hw0_u : ∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
      w₀_h (slabMk y t) = u_h (slabMk y t0) := fun y hy t ↦ by
    rw [hw0_eq y t]
    dsimp only [u_h]
    rw [ContinuousLinearMap.compParabolicC2Holder₂_apply, ContinuousLinearMap.mul_apply',
      hwχ_eq, space_slabMk]
    by_cases hy_in : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out
    · have hy_hi : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi :=
        closedBall_subset_ball (hrc1.trans (hrc2.trans hrc3)) hy_in
      have hy_sh_hi := shift_mem_ball_of_closedBall hrc1 hrc3 hh₀_3 hh_le hy_in he_norm
      have hy_sh_last : 0 ≤ (y + h • e_s) (lastIdx hn) := by simp [hy, e_s, hs.symm]
      dsimp only [dw, t0]
      simp only [ParabolicC2HolderSpace.smul_apply, ParabolicC2HolderSpace.sub_apply,
        translateLIE_apply, slabSpaceMap_slabMk, smul_eq_mul]
      change χ y * (h⁻¹ * (φ_init (y + h • e_s) - φ_init y)) =
        χ y * (h⁻¹ * (w (slabMk (y + h • e_s) _) - w (slabMk y _)))
      rw [hw_init y hy_hi hy, hw_init (y + h • e_s) hy_sh_hi hy_sh_last]
    · simp [image_eq_zero_of_notMem_tsupport fun hmem ↦ hy_in (hχ_supp hmem)]
  have hpde : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out,
      0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
        timeDerivL u_h (slabMk y t) -
          ∑ i : Fin n, ∑ j : Fin n, a_h i j (slabMk y t) *
            spatialSecondFDerivL u_h (slabMk y t)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          rhs_h (slabMk y t) :=
    base_hpde_eq hn hα1 hF_cd hcont_fdv hτ hrc1 hrc2 hrc3 hh₀_3 w w_succ hw_dt hw_pde s hs
      hh_ne hh_le χ w_χ (fun p ↦ hwχ_eq p) hwχ_dt χ_hs (fun p ↦ hχhs_eq p)
      dχ_hs hdχ_hs ddχ_hs hddχ_hs B₀ B₁ B₂ A_hs hB₀_eq hB₁_eq hB₂_eq hA_eq
      a_h (fun _ _ ↦ rfl) dw rfl dw_val rfl dw_dx (fun _ ↦ rfl) u_h rfl
  have hrhs_bd : ‖rhs_h‖ ≤ M_rhs := by
    have h1 : ‖χ_hs * (B₀ + B₁ * dw_val + ∑ i : Fin n, B₂ i * dw_dx i)‖ ≤
        ‖χ_hs‖ * (C_v B₀_v + C_v B₁_v * (25 * ‖w‖ + 1) +
          ∑ i : Fin n, C_v (B₂_v i) * (25 * ‖w‖ + 1)) := by
      refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hB₀_norm
        ((norm_mul_le _ _).trans (mul_le_mul hB₁_norm hdw_val_bd (norm_nonneg _)
          (hCv_nn B₁_v))))) ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      exact (norm_mul_le _ _).trans (mul_le_mul (hB₂_norm i) (hdw_dx_bd i) (norm_nonneg _)
        (hCv_nn (B₂_v i)))
    have h2 : ‖∑ i : Fin n, ∑ j : Fin n, a_h i j * commTerm i j‖ ≤
        ∑ i : Fin n, ∑ j : Fin n,
          M_a * (‖dχ_hs i‖ * (25 * ‖w‖ + 1) + ‖dχ_hs j‖ * (25 * ‖w‖ + 1) +
            ‖ddχ_hs i j‖ * (25 * ‖w‖ + 1)) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul_le _ _).trans ?_))
      have hcomm_ij : ‖commTerm i j‖ ≤
          ‖dχ_hs i‖ * (25 * ‖w‖ + 1) + ‖dχ_hs j‖ * (25 * ‖w‖ + 1) +
            ‖ddχ_hs i j‖ * (25 * ‖w‖ + 1) := by
        dsimp only [commTerm]
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hdw_dx_bd j) (norm_nonneg _)))
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hdw_dx_bd i) (norm_nonneg _)))))
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hdw_val_bd (norm_nonneg _))))
      exact mul_le_mul (ha_norm i j) hcomm_ij (norm_nonneg _) hMa_nn
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  have hζ_one' : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out,
      ∀ t : Icc (0 : ℝ) τ, ζ₀ (slabMk x t) = 1 := fun x hx t ↦
    hζ_one x (closedBall_subset_closedBall ((hrc1.trans (hrc2.trans hrc3)).le.trans hr4) hx) t
  obtain ⟨v_h, hv_eq, hv_bd⟩ := halfSpace_frozen_absorption_estimate hn hτ hτ1
    hA₀_par hChs hsolve ζ₀ hζ_le hζ_supp hζ_one' a_h hδ_fr hMa_nn ha_norm
    (fun i j p hp _ ↦ ha_osc a_h ha_norm i j p hp) hsmall
    u_h w₀_h rhs_h hu_bdy hu_supp hw0_u hw0_supp hw0_dt hrhs_supp hpde
  exact base_U_bounds hn hα1 hτ w_χ w_χout v_h w₀_h u_h dw χ χ_out hr2 hχ_1 hχout_1
    hχout_supp (fun p ↦ hwχ_eq p) (fun p ↦ hwχout_eq p) rfl hChs hMa_nn rhs_h
    (fun y hy_last t ↦ by rw [ParabolicC2HolderSpace.add_apply, ← hv_eq y hy_last t])
    hv_bd hrhs_bd hw0_bd

private lemma liftConstTimeSmooth {α : ℝ≥0} (hα1 : α ≤ 1) {τ : ℝ} (hτ : 0 < τ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_cd : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ) :
    ∃ w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ,
      (∀ p, w p = φ p.val.space) ∧ timeDerivL w = 0 := by
  obtain ⟨η, hη_cd, _, hη_one, hη_cs, _⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := τ)).exists_contDiff_cutoff isOpen_univ (subset_univ _)
  have hφη_cd : ContDiff ℝ 3 (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ φ z.1 * η z.2) :=
    ((hφ_cd.comp contDiff_fst).mul (hη_cd.comp contDiff_snd)).of_le (by simp)
  obtain ⟨_, _, hw_ex⟩ := exists_norm_le_comp_coords (E := EuclideanSpace ℝ (Fin n)) (F := ℝ)
    hα1 hφη_cd
    (HasCompactSupport.of_support_subset_isCompact (hφ_cs.isCompact.prod hη_cs.isCompact)
      fun z hz ↦ by
        rw [mem_support, ne_eq, mul_eq_zero, not_or] at hz
        exact ⟨subset_tsupport φ hz.1, subset_tsupport η hz.2⟩)
  obtain ⟨w, hw_eq'⟩ :
      ∃ w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ,
        ∀ p, valueL w p = φ (p.val.space - 0) * η (p.val.time - 0) :=
    let ⟨g, hg, _⟩ := hw_ex (0, 0) 0 τ hτ; ⟨g, hg⟩
  have hw_eq : ∀ p, w p = φ p.val.space := fun p ↦ by
    rw [← valueL_apply, hw_eq' p]
    simp only [sub_zero, ← coe_slabTime,
      show η (slabTime p).val = 1 from interior_subset (hη_one (slabTime p).property), mul_one]
  refine ⟨w, hw_eq, ?_⟩
  ext p
  have hd1 := w.hasTimeDerivWithinAt p.val.space (slabTime p)
  rw [show timeExtension hτ.le (⇑(valueL w)) p.val.space = fun _ ↦ φ p.val.space from
    funext fun t ↦ by simp [timeExtension_def, hw_eq], slabMk_space_slabTime] at hd1
  simpa using UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc hτ _ (slabTime p).property) hd1
    (hasDerivWithinAt_const _ _ _)

/-- First-order half-space tangential difference-quotient bootstrap step for a `C^{2, α}`
(`0 < α ≤ 1`) solution `w` of a smooth fully nonlinear uniformly parabolic equation on the flat
boundary cylinder `{y ∈ ball 0 r_hi | 0 ≤ y (lastIdx hn)} × [0, τ]` with homogeneous Dirichlet
boundary condition on `{y (lastIdx hn) = 0}` and smooth initial slice. Constructs
`w_new ∈ ParabolicC2HolderSpace α` agreeing with the tangential derivative
`spatialFDerivL w · (EuclideanSpace.single s 1)` on
`{y ∈ closedBall 0 r_in | 0 ≤ y (lastIdx hn)} × [0, τ]` for any tangential index `s ≠ lastIdx hn`.
-/
theorem boundary_tangential_diffQuot_base (hn : 0 < n)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ} (hF_cd : ContDiff ℝ ∞ F_ext)
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hF_bd_dir : ∀ v q : EuclideanSpace ℝ (Fin n) × BootJet4 n, |fderiv ℝ F_ext q v| ≤ M₁ * ‖v‖)
    (hF_lip_dir : ∀ v q₁ q₂ : EuclideanSpace ℝ (Fin n) × BootJet4 n,
      |fderiv ℝ F_ext q₁ v - fderiv ℝ F_ext q₂ v| ≤ M₂ * ‖v‖ * dist q₁ q₂)
    {lam₁ Lam₁ δ_par : ℝ} (hlam₁ : 0 < lam₁) (hLam₁ : lam₁ ≤ Lam₁) (hδ_par : 0 < δ_par)
    {K_tube : Set (EuclideanSpace ℝ (Fin n) × BootJet4 n)}
    (hpar_thick : ∀ q₀ ∈ K_tube, ∀ q : EuclideanSpace ℝ (Fin n) × BootJet4 n, dist q q₀ ≤ δ_par →
      ∀ ξ : EuclideanSpace ℝ (Fin n),
        (lam₁ / 2) * ‖ξ‖ ^ 2 ≤
          (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R))
            q.2.2.2).toQuadraticForm' ξ ∧
        (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R))
            q.2.2.2).toQuadraticForm' ξ ≤
          (2 * Lam₁) * ‖ξ‖ ^ 2)
    {C_hs : ℝ} (hChs : 0 < C_hs)
    (hsolve : ∀ {τ' : ℝ} (hτ' : 0 < τ'), τ' ≤ 1 →
      ∀ (A : Matrix (Fin n) (Fin n) ℝ), IsUniformlyParabolicMatrix (lam₁ / 2) (2 * Lam₁) A →
        ∀ (f : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ') ℝ),
          (∀ y, y (lastIdx hn) = 0 → f (slabMk y ⟨0, left_mem_Icc.mpr hτ'.le⟩) = 0) →
          ∃ v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ',
            (∀ y, v (slabMk y ⟨0, left_mem_Icc.mpr hτ'.le⟩) = 0) ∧
            (∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) τ', v (slabMk y t) = 0) ∧
            (∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ',
              timeDerivL v (slabMk y t) -
                ∑ i, ∑ j, A i j * spatialSecondFDerivL v (slabMk y t)
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = f (slabMk y t)) ∧
            ‖v‖ ≤ C_hs * ‖f‖)
    {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {r_bdy δ_fr r_in r_out r_hi : ℝ} (hδ_fr : 0 ≤ δ_fr)
    (hr1 : 0 < r_in) (hr2 : r_in < r_out) (hr3 : r_out < r_hi) (hr4 : r_hi ≤ r_bdy)
    (ζ₀ : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hζ_le : ∀ p, ‖ζ₀ p‖ ≤ 1)
    (hζ_supp : ∀ p, p.val.space ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * r_bdy) → ζ₀ p = 0)
    (hζ_one : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_bdy,
      ∀ t : Icc (0 : ℝ) τ, ζ₀ (slabMk x t) = 1)
    (w w_succ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    {M_a : ℝ} (hMa_bd : M₁ + max (2 * M₁) (M₂ * (2 + 2 * (((n : ℝ) + 6) * ‖w‖))) ≤ M_a)
    (hsmall : C_hs * (n : ℝ) ^ 2 *
      (δ_fr * (1 + (nnHolderNorm α (ζ₀ : _ → _) : ℝ) * τ ^ ((α : ℝ) / 2)) +
        M_a * τ ^ ((α : ℝ) / 2)) ≤ 1 / 2)
    (ha_osc : ∀ (a : Fin n → Fin n → HolderSpace α
        (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ),
      (∀ i j, ‖a i j‖ ≤ M_a) →
      ∀ i j (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ),
        p.val.space ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * r_bdy) →
        ‖a i j p - a i j (slabMk 0 ⟨0, left_mem_Icc.mpr hτ.le⟩)‖ ≤ δ_fr)
    (hw_dt : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi, 0 ≤ y (lastIdx hn) →
      ∀ t : Icc (0 : ℝ) τ, w_succ (slabMk y t) = timeDerivL w (slabMk y t))
    (hw_pde : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi, 0 ≤ y (lastIdx hn) →
      ∀ t : Icc (0 : ℝ) τ, w_succ (slabMk y t) = F_ext (bootJetOf w y t))
    (hw_mem : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi, 0 ≤ y (lastIdx hn) →
      ∀ t : Icc (0 : ℝ) τ, bootJetOf w y t ∈ K_tube)
    (hw_bdy : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi, y (lastIdx hn) = 0 →
      ∀ t : Icc (0 : ℝ) τ, w (slabMk y t) = 0)
    {φ_init : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_cd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi, ContDiffAt ℝ ∞ φ_init y)
    (hw_init : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_hi, 0 ≤ y (lastIdx hn) →
      w (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩) = φ_init y)
    {s : Fin n} (hs : s ≠ lastIdx hn) :
    ∃ w_new : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ,
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_in, 0 ≤ y (lastIdx hn) →
        ∀ t : Icc (0 : ℝ) τ,
          w_new (slabMk y t) = spatialFDerivL w (slabMk y t) (EuclideanSpace.single s 1) := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.mpr hα
  let r_cut : ℝ := (2 * r_out + r_hi) / 3
  let r_mid : ℝ := (r_out + 2 * r_hi) / 3
  have hrc1 : r_out < r_cut := by dsimp only [r_cut]; linarith only [hr3]
  have hrc2 : r_cut < r_mid := by dsimp only [r_cut, r_mid]; linarith only [hr3]
  have hrc3 : r_mid < r_hi := by dsimp only [r_mid]; linarith only [hr3]
  obtain ⟨χ, hχ_cd, hχ_cs, hχ_supp, _, hχ_1, _⟩ :=
    exists_smooth_radial_cutoff (0 : EuclideanSpace ℝ (Fin n)) hr1.le hr2
  obtain ⟨χ_out, hχout_cd, hχout_cs, hχout_supp, _, hχout_1, _⟩ :=
    exists_smooth_radial_cutoff (0 : EuclideanSpace ℝ (Fin n)) (hr1.trans hr2).le hrc1
  obtain ⟨w_χ, hwχ_eq, hwχ_dt⟩ := liftConstTimeSmooth hα1 hτ hχ_cd hχ_cs
  obtain ⟨w_χout, hwχout_eq, _⟩ := liftConstTimeSmooth hα1 hτ hχout_cd hχout_cs
  obtain ⟨χ_hs, hχhs_eq⟩ := exists_holderSpace_of_smooth_compactSupport hα hα1 hτ hχ_cd hχ_cs
  let dχ_hs : Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ := fun i ↦
    HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1))
      (spatialFDerivHolderL hα1 w_χ)
  have hdχ_hs : ∀ i p, dχ_hs i p = spatialFDerivL w_χ p (EuclideanSpace.single i 1) :=
    fun i p ↦ by simp [dχ_hs, spatialFDerivHolderL_apply]
  let ddχ_hs : Fin n → Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
    fun i j ↦
      HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1))
        (HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1))
          (spatialSecondFDerivL w_χ))
  have hddχ_hs : ∀ i j p, ddχ_hs i j p =
      spatialSecondFDerivL w_χ p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
    fun i j p ↦ by simp [ddχ_hs]
  obtain ⟨C_init, hCinit_nn, hCinit⟩ := uniform_constTimeSmoothParabolicC2_diffQuot_le
    hα hα1 hτ (hr1.trans hr2) (hrc1.trans hrc2) hrc3 hχ_cd hχ_supp hφ_cd s
  have hcont_fdv : ∀ v : EuclideanSpace ℝ (Fin n) × BootJet4 n,
      Continuous (fun q ↦ fderiv ℝ F_ext q v) := fun v ↦
    Metric.continuous_iff.mpr fun q ε hε ↦
      ⟨ε / (M₂ * ‖v‖ + 1), by positivity, fun q' hqq' ↦ by
        rw [Real.dist_eq]
        calc |fderiv ℝ F_ext q' v - fderiv ℝ F_ext q v|
            ≤ M₂ * ‖v‖ * dist q' q := hF_lip_dir v q' q
          _ < (M₂ * ‖v‖ + 1) * (ε / (M₂ * ‖v‖ + 1)) := by
              nlinarith only [hqq', dist_nonneg (x := q') (y := q), mul_nonneg hM₂ (norm_nonneg v)]
          _ = ε := mul_div_cancel₀ ε (by positivity)⟩
  let K_w : ℝ := ((n : ℝ) + 6) * ‖w‖
  have hKw_nn : 0 ≤ K_w := by positivity
  have hh₀_ex : ∃ h₀ > 0, h₀ ≤ (r_hi - r_mid) / 2 ∧ h₀ + K_w * h₀ ^ (α : ℝ) ≤ δ_par ∧
      h₀ ≤ r_mid - r_cut := by
    let δ₁ := min ((r_hi - r_mid) / 2) (r_mid - r_cut)
    have hδ₁ : 0 < δ₁ := lt_min (by linarith only [hrc3]) (by linarith only [hrc2])
    let δ₂ := min (δ_par / 2) ((δ_par / (2 * (K_w + 1))) ^ ((α : ℝ)⁻¹))
    have hδ₂ : 0 < δ₂ := by positivity
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, (min_le_left _ _).trans (min_le_left _ _), ?_,
      (min_le_left _ _).trans (min_le_right _ _)⟩
    have hle2 : min δ₁ δ₂ ≤ (δ_par / (2 * (K_w + 1))) ^ ((α : ℝ)⁻¹) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hrp : (min δ₁ δ₂) ^ (α : ℝ) ≤ δ_par / (2 * (K_w + 1)) := by
      calc (min δ₁ δ₂) ^ (α : ℝ)
          ≤ ((δ_par / (2 * (K_w + 1))) ^ ((α : ℝ)⁻¹)) ^ (α : ℝ) :=
            Real.rpow_le_rpow (lt_min hδ₁ hδ₂).le hle2 hα_pos.le
        _ = δ_par / (2 * (K_w + 1)) := by
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα_pos.ne', Real.rpow_one]
    have hle1 : min δ₁ δ₂ ≤ δ_par / 2 := (min_le_right _ _).trans (min_le_left _ _)
    calc min δ₁ δ₂ + K_w * (min δ₁ δ₂) ^ (α : ℝ)
        ≤ δ_par / 2 + (K_w + 1) * (δ_par / (2 * (K_w + 1))) := by gcongr; linarith only [hKw_nn]
      _ = δ_par := by field_simp; ring
  obtain ⟨h₀, hh₀_pos, hh₀_1, hh₀_2, hh₀_3⟩ := hh₀_ex
  obtain ⟨M_U, hMU_nn, hU_bd⟩ := base_hU_bd hn hα hα1 hF_cd hM₁ hM₂ hF_bd_dir hF_lip_dir hcont_fdv
    hlam₁ hLam₁ hpar_thick hChs hsolve hτ hτ1 hδ_fr hr1 hr2 hrc1 hrc2 hrc3 hr4
    ζ₀ hζ_le hζ_supp hζ_one w w_succ hh₀_1 hh₀_2 hh₀_3 hMa_bd hsmall ha_osc
    hw_dt hw_pde hw_mem hw_bdy hw_init hs χ χ_out hχ_supp hχ_1 hχout_supp hχout_1
    w_χ w_χout hwχ_eq hwχ_dt hwχout_eq χ_hs hχhs_eq dχ_hs hdχ_hs ddχ_hs hddχ_hs
    hCinit_nn hCinit
  let h_seq : ℕ → ℝ := fun m ↦ h₀ / (m + 1)
  have hh_pos : ∀ m, 0 < h_seq m := fun m ↦ by positivity
  have hh_le : ∀ m, h_seq m ≤ h₀ :=
    fun m ↦ div_le_self hh₀_pos.le (by exact_mod_cast Nat.succ_pos m)
  choose W_seq hW_bd hW_supp hW_eq using
    fun m ↦ hU_bd (by rw [abs_of_pos (hh_pos m)]; exact hh_pos m)
      (by rw [abs_of_pos (hh_pos m)]; exact hh_le m)
  obtain ⟨ψ, w_new, hψ_sm, hw_lim⟩ :=
    exists_parabolicC2_subseq_limit_compactSupport hα hα1 hτ hMU_nn W_seq hW_bd hW_supp
  refine ⟨w_new, fun y hy hy_last t ↦ ?_⟩
  have hdiff : Tendsto (fun m ↦ ((h_seq (ψ m))⁻¹ •
        (translateLIE α ℝ hτ (h_seq (ψ m) • EuclideanSpace.single s 1) w - w)) (slabMk y t)) atTop
      (𝓝 (spatialFDerivL w (slabMk y t) (EuclideanSpace.single s 1))) := by
    have h1 : Tendsto (fun m ↦ h_seq (ψ m)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp hψ_sm.tendsto_atTop)
        (Eventually.of_forall fun m ↦ hh_pos (ψ m))
    have hl : HasDerivAt (fun r : ℝ ↦ y + r • EuclideanSpace.single s (1 : ℝ))
        (EuclideanSpace.single s 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single s (1 : ℝ))).const_add y
    have hf : HasFDerivAt (fun z ↦ w (slabMk z t)) (spatialFDerivL w (slabMk y t))
        (y + (0 : ℝ) • EuclideanSpace.single s (1 : ℝ)) := by
      simpa using w.hasSpatialFDerivAt t y
    have hd : HasDerivAt (fun r : ℝ ↦ w (slabMk (y + r • EuclideanSpace.single s 1) t))
        (spatialFDerivL w (slabMk y t) (EuclideanSpace.single s 1)) 0 := by
      simpa [Function.comp_def] using hf.comp_hasDerivAt 0 hl
    exact (hd.tendsto_slope_zero_right.comp h1).congr fun m ↦ by
      simp [translateLIE_apply, slabSpaceMap_slabMk, smul_eq_mul]
  have hw_eq_lim : Tendsto (fun m ↦ W_seq (ψ m) (slabMk y t)) atTop (𝓝 (w_new (slabMk y t))) :=
    hw_lim y t
  have hdiff_eq : Tendsto (fun m ↦ W_seq (ψ m) (slabMk y t)) atTop
      (𝓝 (spatialFDerivL w (slabMk y t) (EuclideanSpace.single s 1))) :=
    hdiff.congr fun m ↦ (hW_eq (ψ m) y hy hy_last t).symm
  exact tendsto_nhds_unique hw_eq_lim hdiff_eq

end BoundaryTangentialBase

end PaperLib.Analysis.PDE

end
