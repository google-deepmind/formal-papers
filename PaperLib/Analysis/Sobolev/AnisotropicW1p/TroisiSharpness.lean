/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.AnisotropicW1p.Basic

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Analysis.Sobolev.FiniteMeasure

/-!
# Sharpness and Non-Uniformity of the Critical-Borderline Troisi Embedding

This module formalizes the sharpness and non-uniformity of the critical-borderline Troisi
anisotropic Sobolev embedding in dimension `N = 2` with exponents `p = (2, 2)`:

1. **Test-function non-uniformity (`Sobolev.not_exists_uniform_troisi_const_ofTestFunctionₗ`,
   `Sobolev.not_exists_uniform_troisi_const`)**: for any nonempty bounded open set
   `E ⊆ EuclideanSpace ℝ (Fin 2)`, no constant `c : ℝ` independent of `q > 1` satisfies
   `‖u‖_{L^q(E)} ≤ c * |E|^{1 / q} * ‖∂_0 u‖_{L^2(E)}^{1 / 2} * ‖∂_1 u‖_{L^2(E)}^{1 / 2}`
   for all `q > 1` and all test functions `u` (or all `u ∈ W^{1,(2,2)}_0(E)`). In fact, the
   optimal constant grows at least like `c₁ * √q` as `q → ∞`.
2. **Single-function divergence (`Sobolev.exists_anisotropicW1p0_tendsto_atTop`)**: there exists
   a single function `u_∞ ∈ W^{1,(2,2)}_0(E)` (built as a converging `W^{1,2}_0` series of
   dyadic radial annulus bumps) such that `|E|^{-1 / q} ‖u_∞‖_{L^q(E)} → +∞` as `q → ∞`.

## Main declarations

* `Sobolev.not_exists_uniform_troisi_const_ofTestFunctionₗ`: test-function disproof of a
  `q`-independent Troisi constant for `N = 2`, `p = (2, 2)` on any nonempty bounded open `E ⊆ ℝ²`.
* `Sobolev.not_exists_uniform_troisi_const`: `W^{1,(2,2)}_0(E)` disproof of a `q`-independent
  Troisi constant.
* `Sobolev.exists_anisotropicW1p0_tendsto_atTop`: existence of a single `u_∞ ∈ W^{1,(2,2)}_0(E)`
  whose normalized `L^q` norms diverge to `+∞` as `q → ∞`.

## References

* Mariia O. Savchenko, Igor I. Skrypnik, Yevgeniia A. Yevgenieva, *On the continuity of
  solutions to the anisotropic $N$-Laplacian with $L^1$ lower order term*, arXiv:2505.03381
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace Sobolev

open TauCeti

section TroisiSharpness

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

private def unitDisk : Opens E₂ := ⟨Metric.ball (0 : E₂) 1, Metric.isOpen_ball⟩

private def radialBump1D : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1, by norm_num, by norm_num⟩

private def radialAnnulusBump (x : E₂) : ℝ := radialBump1D (‖x‖ ^ 2)

private lemma radialAnnulusBump_contDiff : ContDiff ℝ ∞ radialAnnulusBump :=
  radialBump1D.contDiff.comp (contDiff_norm_sq ℝ)

private lemma radialAnnulusBump_nonneg (x : E₂) : 0 ≤ radialAnnulusBump x :=
  radialBump1D.nonneg' _

private lemma radialAnnulusBump_eq_one_of_norm_le {x : E₂} (hx : ‖x‖ ≤ 1 / 2) :
    radialAnnulusBump x = 1 := by
  refine radialBump1D.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
  calc ‖x‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
    _ = radialBump1D.rIn := by norm_num [radialBump1D]

private lemma radialAnnulusBump_eq_zero_of_one_le_norm {x : E₂} (hx : 1 ≤ ‖x‖) :
    radialAnnulusBump x = 0 := by
  refine radialBump1D.zero_of_le_dist ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
  calc radialBump1D.rOut = (1 : ℝ) ^ 2 := by norm_num [radialBump1D]
    _ ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ zero_le_one hx 2

private lemma radialAnnulusBump_tsupport_subset :
    tsupport radialAnnulusBump ⊆ Metric.closedBall (0 : E₂) 1 := by
  refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push Not at hlt
  exact hx (radialAnnulusBump_eq_zero_of_one_le_norm hlt.le)

private lemma radialAnnulusBump_hasCompactSupport : HasCompactSupport radialAnnulusBump :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E₂) 1)
    (subset_closure.trans radialAnnulusBump_tsupport_subset)

private def dyadicBumpFun (k : ℕ) (x : E₂) : ℝ :=
  radialAnnulusBump ((2 : ℝ) ^ k • x)

private lemma dyadicBumpFun_contDiff (k : ℕ) : ContDiff ℝ ∞ (dyadicBumpFun k) :=
  radialAnnulusBump_contDiff.comp (contDiff_id.const_smul ((2 : ℝ) ^ k))

private lemma dyadicBumpFun_tsupport_subset (k : ℕ) :
    tsupport (dyadicBumpFun k) ⊆ Metric.closedBall (0 : E₂) ((2 : ℝ)⁻¹ ^ k) := by
  refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
  rw [Function.mem_support, dyadicBumpFun] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push Not at hlt
  have h1 : 1 ≤ ‖(2 : ℝ) ^ k • x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc (1 : ℝ) = ((2 : ℝ) * (2 : ℝ)⁻¹) ^ k := by norm_num
      _ = (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ k * ‖x‖ := mul_le_mul_of_nonneg_left hlt.le (by positivity)
  exact hx (radialAnnulusBump_eq_zero_of_one_le_norm h1)

private lemma dyadicBumpFun_hasCompactSupport (k : ℕ) :
    HasCompactSupport (dyadicBumpFun k) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E₂) ((2 : ℝ)⁻¹ ^ k))
    (subset_closure.trans (dyadicBumpFun_tsupport_subset k))

private lemma dyadicBumpFun_tsupport_subset_unitDisk (k : ℕ) (hk : 1 ≤ k) :
    tsupport (dyadicBumpFun k) ⊆ (unitDisk : Set E₂) := by
  refine (dyadicBumpFun_tsupport_subset k).trans ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  rw [unitDisk, Opens.coe_mk, Metric.mem_ball, dist_zero_right]
  have hpow : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ 1 :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hk
  linarith

private lemma dyadicBumpFun_eq_one_of_norm_le (k : ℕ) {x : E₂}
    (hx : ‖x‖ ≤ (2 : ℝ)⁻¹ ^ (k + 1)) : dyadicBumpFun k x = 1 := by
  refine radialAnnulusBump_eq_one_of_norm_le ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc (2 : ℝ) ^ k * ‖x‖ ≤ (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ (k + 1) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
    _ = ((2 : ℝ) * (2 : ℝ)⁻¹) ^ k * (2 : ℝ)⁻¹ := by rw [pow_succ, ← mul_assoc, mul_pow]
    _ = 1 / 2 := by norm_num

private lemma dyadicBumpFun_nonneg (k : ℕ) (x : E₂) : 0 ≤ dyadicBumpFun k x :=
  radialAnnulusBump_nonneg _

private lemma dyadicBumpFun_eq_zero_of_norm_lt (k : ℕ) {x : E₂}
    (hx : ‖x‖ < (2 : ℝ)⁻¹ ^ (k + 1)) :
    fderiv ℝ (dyadicBumpFun k) x = 0 := by
  have hev : dyadicBumpFun k =ᶠ[𝓝 x] (fun _ ↦ (1 : ℝ)) := by
    have hmem_nhds :=
      (Metric.isOpen_ball : IsOpen (Metric.ball (0 : E₂) ((2 : ℝ)⁻¹ ^ (k + 1)))).mem_nhds
        (by simpa [Metric.mem_ball, dist_zero_right] using hx)
    filter_upwards [hmem_nhds] with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    exact dyadicBumpFun_eq_one_of_norm_le k hy.le
  rw [hev.fderiv_eq]
  exact fderiv_const_apply (1 : ℝ)

private lemma dyadicBumpFun_eq_zero_of_lt_norm (k : ℕ) {x : E₂}
    (hx : (2 : ℝ)⁻¹ ^ k < ‖x‖) :
    fderiv ℝ (dyadicBumpFun k) x = 0 := by
  have hev : dyadicBumpFun k =ᶠ[𝓝 x] 0 := by
    have hnot : x ∉ tsupport (dyadicBumpFun k) := by
      intro hmem
      have hx' := dyadicBumpFun_tsupport_subset k hmem
      rw [Metric.mem_closedBall, dist_zero_right] at hx'
      linarith
    exact notMem_tsupport_iff_eventuallyEq.1 hnot
  rw [hev.fderiv_eq]
  simp

private lemma fderiv_dyadicBumpFun_apply (k : ℕ) (x v : E₂) :
    fderiv ℝ (dyadicBumpFun k) x v =
      (2 : ℝ) ^ k * fderiv ℝ radialAnnulusBump ((2 : ℝ) ^ k • x) v := by
  have h1 : HasFDerivAt radialAnnulusBump
      (fderiv ℝ radialAnnulusBump ((2 : ℝ) ^ k • x)) ((2 : ℝ) ^ k • x) :=
    ((radialAnnulusBump_contDiff.of_le (by simp)).differentiable one_ne_zero _).hasFDerivAt
  have h2 : HasFDerivAt (fun y : E₂ ↦ (2 : ℝ) ^ k • y)
      ((2 : ℝ) ^ k • ContinuousLinearMap.id ℝ E₂) x :=
    (hasFDerivAt_id x).const_smul ((2 : ℝ) ^ k)
  change fderiv ℝ (radialAnnulusBump ∘ fun y : E₂ ↦ (2 : ℝ) ^ k • y) x v = _
  rw [(h1.comp x h2).fderiv]
  simp

private def dyadicTestFun (k : ℕ) : 𝓓(unitDisk, ℝ) :=
  if hk : 1 ≤ k then
    ⟨dyadicBumpFun k, dyadicBumpFun_contDiff k, dyadicBumpFun_hasCompactSupport k,
      dyadicBumpFun_tsupport_subset_unitDisk k hk⟩
  else 0

private lemma dyadicTestFun_coe {k : ℕ} (hk : 1 ≤ k) :
    (dyadicTestFun k : E₂ → ℝ) = dyadicBumpFun k := by
  simp [dyadicTestFun, hk]

private lemma eLpNorm_restrict_eq_of_eq_zero_off {f : E₂ → ℝ} {U : Opens E₂} {p : ℝ≥0∞}
    (hsupp : ∀ x ∉ (U : Set E₂), f x = 0) :
    eLpNorm f p (volume.restrict U) = eLpNorm f p volume := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict U.isOpen.measurableSet.nullMeasurableSet]
  congr 1; ext x; by_cases hx : x ∈ (U : Set E₂) <;> simp [hx, hsupp]

private lemma eLpNorm_two_eq_of_integral_sq {f : E₂ → ℝ} {A : ℝ}
    (hcont : Continuous f) (hcpt : HasCompactSupport f) (hA : 0 ≤ A)
    (hint_eq : ∫ x : E₂, (f x) ^ 2 = A) :
    eLpNorm f 2 volume = ENNReal.ofReal (Real.sqrt A) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hcont.aestronglyMeasurable,
    ENNReal.toReal_ofNat]
  have hint : Integrable fun x : E₂ ↦ (f x) ^ 2 :=
    (hcont.pow 2).integrable_of_hasCompactSupport (hcpt.comp_left (zero_pow two_ne_zero))
  have hnn : ∀ x : E₂, ‖f x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((f x) ^ 2) := fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      Real.rpow_two, sq_abs]
  simp_rw [hnn]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
    hint_eq, ENNReal.ofReal_rpow_of_nonneg hA (by norm_num), Real.sqrt_eq_rpow]

private lemma baseBump_grad_sq_pos :
    0 < ∫ x : E₂, ‖fderiv ℝ radialAnnulusBump x‖ ^ 2 := by
  have hcont : Continuous fun x : E₂ ↦ ‖fderiv ℝ radialAnnulusBump x‖ ^ 2 :=
    (((radialAnnulusBump_contDiff.of_le (by simp)).continuous_fderiv one_ne_zero).norm).pow 2
  have hcpt : HasCompactSupport fun x : E₂ ↦ ‖fderiv ℝ radialAnnulusBump x‖ ^ 2 :=
    (radialAnnulusBump_hasCompactSupport.fderiv ℝ).norm.comp_left (zero_pow two_ne_zero)
  have hint : Integrable fun x : E₂ ↦ ‖fderiv ℝ radialAnnulusBump x‖ ^ 2 :=
    hcont.integrable_of_hasCompactSupport hcpt
  by_contra hle
  push Not at hle
  have h0 : ∫ x : E₂, ‖fderiv ℝ radialAnnulusBump x‖ ^ 2 = 0 :=
    le_antisymm hle (integral_nonneg fun _ ↦ sq_nonneg _)
  have hae : ∀ᵐ x : E₂ ∂volume, ‖fderiv ℝ radialAnnulusBump x‖ ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).1 h0
  have hzero : ∀ x : E₂, fderiv ℝ radialAnnulusBump x = 0 := fun x ↦ by
    by_contra hne
    let U : Set E₂ := (fun y : E₂ ↦ ‖fderiv ℝ radialAnnulusBump y‖ ^ 2) ⁻¹' {0}ᶜ
    have hU_open : IsOpen U := hcont.isOpen_preimage _ isOpen_compl_singleton
    have hxU : x ∈ U := by
      simp only [U, mem_preimage, mem_compl_iff, mem_singleton_iff, sq_eq_zero_iff, norm_eq_zero]
      exact hne
    exact (hU_open.measure_pos volume ⟨x, hxU⟩).ne' (ae_iff.1 hae)
  let e₀ : E₂ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let g : ℝ → ℝ := fun t ↦ radialAnnulusBump (t • e₀)
  have hg0 : g 0 = 1 := by
    dsimp [g]; rw [zero_smul]; exact radialAnnulusBump_eq_one_of_norm_le (by simp)
  have hg1 : g 1 = 0 := by
    dsimp [g]; rw [one_smul]
    exact radialAnnulusBump_eq_zero_of_one_le_norm (by simp [e₀, EuclideanSpace.single])
  have hgd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g 0 t := fun t _ ↦ by
    have h1 : HasFDerivAt radialAnnulusBump (fderiv ℝ radialAnnulusBump (t • e₀)) (t • e₀) :=
      ((radialAnnulusBump_contDiff.of_le (by simp)).differentiable one_ne_zero _).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ ↦ s • e₀) e₀ t := by
      simpa using (hasDerivAt_id t).smul_const e₀
    have hcomp := h1.comp_hasDerivAt t h2
    rw [hzero (t • e₀), zero_apply] at hcomp
    exact hcomp
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ (0 : ℝ)) zero_lt_one
    (radialAnnulusBump_contDiff.continuous.comp (continuous_id.smul continuous_const)).continuousOn
    hgd
  norm_num [hg0, hg1] at hc

private lemma baseBump_grad_sq_eq_two_mul_partial :
    ∫ x : E₂, ‖fderiv ℝ radialAnnulusBump x‖ ^ 2 =
      2 * ∫ x : E₂, (fderiv ℝ radialAnnulusBump x (EuclideanSpace.single 0 1)) ^ 2 ∧
    ∫ x : E₂, (fderiv ℝ radialAnnulusBump x (EuclideanSpace.single 0 1)) ^ 2 =
      ∫ x : E₂, (fderiv ℝ radialAnnulusBump x (EuclideanSpace.single 1 1)) ^ 2 := by
  let S : E₂ ≃ₗᵢ[ℝ] E₂ :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)
  have hS_mp : MeasurePreserving S volume volume := S.measurePreserving
  have hS_bump : ∀ x : E₂, radialAnnulusBump (S x) = radialAnnulusBump x := fun x ↦ by
    simp only [radialAnnulusBump, S.norm_map]
  have hS_single : S (EuclideanSpace.single 0 (1 : ℝ)) = EuclideanSpace.single 1 (1 : ℝ) := by
    ext i; fin_cases i <;> simp [S, EuclideanSpace.single]
  have hderiv_swap : ∀ x : E₂,
      fderiv ℝ radialAnnulusBump (S x) (EuclideanSpace.single 1 1) =
        fderiv ℝ radialAnnulusBump x (EuclideanSpace.single 0 1) := fun x ↦ by
    have h1 : HasFDerivAt radialAnnulusBump (fderiv ℝ radialAnnulusBump (S x)) (S x) :=
      ((radialAnnulusBump_contDiff.of_le (by simp)).differentiable one_ne_zero _).hasFDerivAt
    have hcomp : HasFDerivAt radialAnnulusBump
        ((fderiv ℝ radialAnnulusBump (S x)).comp (S : E₂ →L[ℝ] E₂)) x :=
      (h1.comp x S.hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ (hS_bump y).symm)
    rw [← hS_single]
    exact (DFunLike.congr_fun hcomp.fderiv (EuclideanSpace.single 0 1)).symm
  have hsymm :
      ∫ x : E₂, (fderiv ℝ radialAnnulusBump x (EuclideanSpace.single 1 1)) ^ 2 =
        ∫ x : E₂, (fderiv ℝ radialAnnulusBump x (EuclideanSpace.single 0 1)) ^ 2 := by
    rw [← hS_mp.integral_comp S.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun y ↦ (fderiv ℝ radialAnnulusBump y (EuclideanSpace.single 1 1)) ^ 2)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hderiv_swap x]
  have hnorm_sq : ∀ x : E₂,
      ‖fderiv ℝ radialAnnulusBump x‖ ^ 2 =
        (fderiv ℝ radialAnnulusBump x (EuclideanSpace.single 0 1)) ^ 2 +
          (fderiv ℝ radialAnnulusBump x (EuclideanSpace.single 1 1)) ^ 2 := fun x ↦ by
    let g := (InnerProductSpace.toDual ℝ E₂).symm (fderiv ℝ radialAnnulusBump x)
    have hgn : ‖fderiv ℝ radialAnnulusBump x‖ = ‖g‖ := by simp [g]
    have hg_coord : ∀ i : Fin 2,
        g i = fderiv ℝ radialAnnulusBump x (EuclideanSpace.single i 1) := fun i ↦ by
      have hi : ⟪g, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
          fderiv ℝ radialAnnulusBump x (EuclideanSpace.single i 1) := by simp [g]
      rw [← hi, EuclideanSpace.inner_eq_star_dotProduct]
      fin_cases i <;> simp [dotProduct, EuclideanSpace.single]
    rw [hgn, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, hg_coord 0, hg_coord 1]
  have hi_part : ∀ i : Fin 2, Integrable fun x : E₂ ↦
      (fderiv ℝ radialAnnulusBump x (EuclideanSpace.single i 1)) ^ 2 := fun i ↦
    ((((radialAnnulusBump_contDiff.of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).pow 2).integrable_of_hasCompactSupport
      ((radialAnnulusBump_hasCompactSupport.fderiv_apply (𝕜 := ℝ)
        (EuclideanSpace.single i (1 : ℝ))).comp_left (zero_pow two_ne_zero))
  refine ⟨?_, hsymm.symm⟩
  calc ∫ x : E₂, ‖fderiv ℝ radialAnnulusBump x‖ ^ 2
      = ∫ x : E₂,
          (fderiv ℝ radialAnnulusBump x (EuclideanSpace.single 0 1)) ^ 2 +
            (fderiv ℝ radialAnnulusBump x (EuclideanSpace.single 1 1)) ^ 2 :=
        integral_congr_ae (Filter.Eventually.of_forall hnorm_sq)
    _ = (∫ x : E₂, (fderiv ℝ radialAnnulusBump x (EuclideanSpace.single 0 1)) ^ 2) +
          (∫ x : E₂, (fderiv ℝ radialAnnulusBump x (EuclideanSpace.single 1 1)) ^ 2) :=
        integral_add (hi_part 0) (hi_part 1)
    _ = 2 * ∫ x : E₂, (fderiv ℝ radialAnnulusBump x (EuclideanSpace.single 0 1)) ^ 2 := by
        rw [hsymm]; ring

private lemma dyadicBumpFun_partial_integral_eq (k : ℕ) (i : Fin 2) :
    ∫ x : E₂, (fderiv ℝ (dyadicBumpFun k) x (EuclideanSpace.single i 1)) ^ 2 =
      ∫ x : E₂, (fderiv ℝ radialAnnulusBump x (EuclideanSpace.single i 1)) ^ 2 := by
  have h1 : ∀ x : E₂, (fderiv ℝ (dyadicBumpFun k) x (EuclideanSpace.single i 1)) ^ 2 =
      ((2 : ℝ) ^ k) ^ 2 *
        (fderiv ℝ radialAnnulusBump ((2 : ℝ) ^ k • x) (EuclideanSpace.single i 1)) ^ 2 :=
    fun x ↦ by rw [fderiv_dyadicBumpFun_apply, mul_pow]
  simp_rw [h1, integral_const_mul]
  let φ : E₂ → E₂ := fun x ↦ (2 : ℝ) ^ k • x
  have hmp : AEStronglyMeasurable
      (fun y : E₂ ↦ (fderiv ℝ radialAnnulusBump y (EuclideanSpace.single i 1)) ^ 2)
      (Measure.map φ volume) :=
    ((((radialAnnulusBump_contDiff.of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).pow 2).aestronglyMeasurable
  rw [← integral_map (continuous_const_smul ((2 : ℝ) ^ k)).aemeasurable hmp,
    Measure.map_addHaar_smul _ (by positivity : (2 : ℝ) ^ k ≠ 0), finrank_euclideanSpace_fin,
    abs_of_pos (by positivity), integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, ← pow_mul, mul_comm k 2, pow_mul]
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ k) ^ 2 := by positivity
  field_simp [hpos.ne']

private lemma dyadicBumpFun_l2_sq_integral (k : ℕ) :
    ∫ x : E₂, (dyadicBumpFun k x) ^ 2 =
      ((2 : ℝ)⁻¹ ^ k) ^ 2 * ∫ x : E₂, (radialAnnulusBump x) ^ 2 := by
  have hmp : AEStronglyMeasurable (fun y : E₂ ↦ (radialAnnulusBump y) ^ 2)
      (Measure.map (fun x : E₂ ↦ (2 : ℝ) ^ k • x) volume) :=
    (radialAnnulusBump_contDiff.continuous.pow 2).aestronglyMeasurable
  have heq : ∫ x : E₂, (radialAnnulusBump ((2 : ℝ) ^ k • x)) ^ 2 =
      ∫ y : E₂, (radialAnnulusBump y) ^ 2 ∂(Measure.map (fun x : E₂ ↦ (2 : ℝ) ^ k • x) volume) :=
    (integral_map (continuous_const_smul ((2 : ℝ) ^ k)).aemeasurable hmp).symm
  dsimp [dyadicBumpFun]
  rw [heq, Measure.map_addHaar_smul _ (by positivity : (2 : ℝ) ^ k ≠ 0), finrank_euclideanSpace_fin,
    abs_of_pos (by positivity), integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul]
  congr 1
  rw [inv_pow, inv_pow, ← pow_mul, mul_comm k 2, pow_mul]

private lemma dyadicBumpFun_partial_ae_disjoint {j k : ℕ} (hjk : j ≠ k) (i : Fin 2) :
    ∀ᵐ x : E₂ ∂volume,
      fderiv ℝ (dyadicBumpFun j) x (EuclideanSpace.single i 1) *
        fderiv ℝ (dyadicBumpFun k) x (EuclideanSpace.single i 1) = 0 := by
  wlog hlt : j < k generalizing j k
  · have hlt' : k < j := lt_of_le_of_ne (not_lt.1 hlt) hjk.symm
    filter_upwards [this hjk.symm hlt'] with x hx
    rwa [mul_comm]
  have hsphere : (volume : Measure E₂) (Metric.sphere (0 : E₂) ((2 : ℝ)⁻¹ ^ (j + 1))) = 0 :=
    Measure.addHaar_sphere volume 0 ((2 : ℝ)⁻¹ ^ (j + 1))
  filter_upwards [compl_mem_ae_iff.2 hsphere] with x hx
  rcases lt_trichotomy ‖x‖ ((2 : ℝ)⁻¹ ^ (j + 1)) with h1 | h1 | h1
  · rw [dyadicBumpFun_eq_zero_of_norm_lt j h1, zero_apply, zero_mul]
  · exfalso; apply hx; simpa [Metric.mem_sphere, dist_zero_right] using h1
  · have hk_le : j + 1 ≤ k := hlt
    have hpow : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ (j + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hk_le
    rw [dyadicBumpFun_eq_zero_of_lt_norm k (hpow.trans_lt h1), zero_apply, mul_zero]

private lemma dyadicBumpFun_sum_partial_integral_sq (c : ℕ → ℝ) (s : Finset ℕ) (i : Fin 2) :
    ∫ x : E₂, (∑ k ∈ s,
        c k * fderiv ℝ (dyadicBumpFun k) x (EuclideanSpace.single i 1)) ^ 2 =
      (∑ k ∈ s, c k ^ 2) *
        ∫ x : E₂, (fderiv ℝ radialAnnulusBump x (EuclideanSpace.single i 1)) ^ 2 := by
  have hint_single : ∀ j : ℕ, Integrable fun x : E₂ ↦
      (c j * fderiv ℝ (dyadicBumpFun j) x (EuclideanSpace.single i 1)) ^ 2 := fun j ↦ by
    have hcont : Continuous fun x : E₂ ↦
        c j * fderiv ℝ (dyadicBumpFun j) x (EuclideanSpace.single i 1) :=
      ((((dyadicBumpFun_contDiff j).of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).const_mul (c j)
    have hcpt_f : HasCompactSupport fun x : E₂ ↦
        fderiv ℝ (dyadicBumpFun j) x (EuclideanSpace.single i 1) :=
      (dyadicBumpFun_hasCompactSupport j).fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i (1 : ℝ))
    have hcpt : HasCompactSupport
        ((fun z : ℝ ↦ (c j * z) ^ 2) ∘ fun x : E₂ ↦
          fderiv ℝ (dyadicBumpFun j) x (EuclideanSpace.single i 1)) :=
      hcpt_f.comp_left (by norm_num)
    exact (hcont.pow 2).integrable_of_hasCompactSupport hcpt
  suffices h : Integrable (fun x : E₂ ↦
        (∑ k ∈ s, c k * fderiv ℝ (dyadicBumpFun k) x (EuclideanSpace.single i 1)) ^ 2) ∧
      ∫ x : E₂, (∑ k ∈ s,
          c k * fderiv ℝ (dyadicBumpFun k) x (EuclideanSpace.single i 1)) ^ 2 =
        (∑ k ∈ s, c k ^ 2) *
          ∫ x : E₂, (fderiv ℝ radialAnnulusBump x (EuclideanSpace.single i 1)) ^ 2 from h.2
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert j t hj ih =>
      have hae_orth : ∀ᵐ x : E₂ ∂volume,
          (∑ k ∈ insert j t, c k * fderiv ℝ (dyadicBumpFun k) x (EuclideanSpace.single i 1)) ^ 2 =
            (c j * fderiv ℝ (dyadicBumpFun j) x (EuclideanSpace.single i 1)) ^ 2 +
              (∑ k ∈ t, c k * fderiv ℝ (dyadicBumpFun k) x (EuclideanSpace.single i 1)) ^ 2 := by
        have hall : ∀ᵐ x : E₂ ∂volume, ∀ k ∈ t,
            fderiv ℝ (dyadicBumpFun j) x (EuclideanSpace.single i 1) *
              fderiv ℝ (dyadicBumpFun k) x (EuclideanSpace.single i 1) = 0 :=
          (ae_ball_iff t.countable_toSet).2 fun k hk ↦
            dyadicBumpFun_partial_ae_disjoint (by rintro rfl; exact hj hk) i
        filter_upwards [hall] with x hx
        rw [Finset.sum_insert hj]
        have hcross : (c j * fderiv ℝ (dyadicBumpFun j) x (EuclideanSpace.single i 1)) *
            (∑ k ∈ t, c k * fderiv ℝ (dyadicBumpFun k) x (EuclideanSpace.single i 1)) = 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          calc (c j * fderiv ℝ (dyadicBumpFun j) x (EuclideanSpace.single i 1)) *
                (c k * fderiv ℝ (dyadicBumpFun k) x (EuclideanSpace.single i 1))
              = (c j * c k) * (fderiv ℝ (dyadicBumpFun j) x (EuclideanSpace.single i 1) *
                  fderiv ℝ (dyadicBumpFun k) x (EuclideanSpace.single i 1)) := by ring
            _ = 0 := by rw [hx k hk, mul_zero]
        nlinarith [hcross]
      refine ⟨((hint_single j).add ih.1).congr
        (by filter_upwards [hae_orth] with x hx; exact hx.symm), ?_⟩
      rw [integral_congr_ae hae_orth, integral_add (hint_single j) ih.1, ih.2,
        Finset.sum_insert hj, add_mul]
      congr 1
      simp_rw [mul_pow, integral_const_mul, dyadicBumpFun_partial_integral_eq]

private lemma unitDisk_sharpness_testFun :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ M : ℕ, 1 ≤ M →
        ∃ φ : 𝓓(unitDisk, ℝ),
          let u : W1p (volume : Measure E₂) unitDisk 1 := W1p.ofTestFunctionₗ volume unitDisk 1 φ
          eLpNorm (partialDeriv 0 u) (ENNReal.ofReal 2) (volume.restrict unitDisk) =
            ENNReal.ofReal (Real.sqrt (C₀ / 2 * (M : ℝ))) ∧
          eLpNorm (partialDeriv 1 u) (ENNReal.ofReal 2) (volume.restrict unitDisk) =
            ENNReal.ofReal (Real.sqrt (C₀ / 2 * (M : ℝ))) ∧
          ∀ q : ℝ, 1 ≤ q →
            ENNReal.ofReal ((M : ℝ) * (Real.pi ^ (1 / q) * ((2 : ℝ)⁻¹ ^ (M + 1)) ^ (2 / q))) ≤
              eLpNorm (W1p.value u) (ENNReal.ofReal q) (volume.restrict unitDisk) := by
  let C₀ : ℝ := ∫ x : E₂, ‖fderiv ℝ radialAnnulusBump x‖ ^ 2
  have hC₀_pos : 0 < C₀ := baseBump_grad_sq_pos
  refine ⟨C₀, hC₀_pos, fun M hM ↦ ?_⟩
  let φ : 𝓓(unitDisk, ℝ) := ∑ k ∈ Finset.Icc 1 M, dyadicTestFun k
  let u : W1p (volume : Measure E₂) unitDisk 1 := W1p.ofTestFunctionₗ volume unitDisk 1 φ
  have hφ_eq : (φ : E₂ → ℝ) = fun x ↦ ∑ k ∈ Finset.Icc 1 M, dyadicBumpFun k x := by
    ext x
    simp only [φ, FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [dyadicTestFun_coe (Finset.mem_Icc.1 hk).1]
  have hfderiv_eq : ∀ x : E₂, ∀ i : Fin 2,
      fderiv ℝ (φ : E₂ → ℝ) x (EuclideanSpace.single i 1) =
        ∑ k ∈ Finset.Icc 1 M,
          fderiv ℝ (dyadicBumpFun k) x (EuclideanSpace.single i 1) := fun x i ↦ by
    rw [hφ_eq]
    have hd : ∀ k ∈ Finset.Icc 1 M, DifferentiableAt ℝ (dyadicBumpFun k) x := fun k _ ↦
      ((dyadicBumpFun_contDiff k).of_le (by simp)).differentiable one_ne_zero x
    rw [fderiv_fun_sum hd, FunLike.coe_sum, Finset.sum_apply]
  have hpd_norm : ∀ i : Fin 2,
      eLpNorm (partialDeriv i u) (ENNReal.ofReal 2) (volume.restrict unitDisk) =
        ENNReal.ofReal (Real.sqrt (C₀ / 2 * (M : ℝ))) := fun i ↦ by
    have hsupp : ∀ x ∉ (unitDisk : Set E₂),
        fderiv ℝ (φ : E₂ → ℝ) x (EuclideanSpace.single i 1) = 0 := fun x hx ↦ by
      have hev : (φ : E₂ → ℝ) =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hx (φ.tsupport_subset h)
      simp [hev.fderiv_eq]
    rw [eLpNorm_congr_ae (ofTestFunctionₗ_partialDeriv_ae φ i),
      eLpNorm_restrict_eq_of_eq_zero_off hsupp, show ENNReal.ofReal 2 = (2 : ℝ≥0∞) from by norm_num]
    refine eLpNorm_two_eq_of_integral_sq
      (((φ.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i (1 : ℝ)))
      (by positivity) ?_
    have hfun : (fun x : E₂ ↦ (fderiv ℝ (φ : E₂ → ℝ) x (EuclideanSpace.single i 1)) ^ 2) =
        fun x ↦ (∑ k ∈ Finset.Icc 1 M,
          (1 : ℝ) * fderiv ℝ (dyadicBumpFun k) x (EuclideanSpace.single i 1)) ^ 2 := by
      ext x; simp [hfderiv_eq x i]
    rw [hfun, dyadicBumpFun_sum_partial_integral_sq (fun _ ↦ (1 : ℝ)) (Finset.Icc 1 M) i]
    simp only [one_pow, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
      Nat.add_sub_cancel M 1]
    have hhalf :
        ∫ x : E₂, (fderiv ℝ radialAnnulusBump x (EuclideanSpace.single i 1)) ^ 2 = C₀ / 2 := by
      fin_cases i
      · dsimp [C₀]; rw [baseBump_grad_sq_eq_two_mul_partial.1]; ring
      · dsimp [C₀]; rw [baseBump_grad_sq_eq_two_mul_partial.1,
          ← baseBump_grad_sq_eq_two_mul_partial.2]; ring
    rw [hhalf, mul_comm]
  refine ⟨φ, hpd_norm 0, hpd_norm 1, fun q hq ↦ ?_⟩
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  let r : ℝ := (2 : ℝ)⁻¹ ^ (M + 1)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_lt1 : r < 1 := pow_lt_one₀ (by positivity) (by norm_num) (by omega)
  have hball_sub : Metric.ball (0 : E₂) r ⊆ (unitDisk : Set E₂) :=
    Metric.ball_subset_ball hr_lt1.le
  have hval_ge : ∀ x ∈ Metric.ball (0 : E₂) r, (M : ℝ) ≤ (φ : E₂ → ℝ) x := fun x hx ↦ by
    rw [hφ_eq]; dsimp only
    have hx_norm : ‖x‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hterm : ∀ k ∈ Finset.Icc 1 M, dyadicBumpFun k x = 1 := fun k hk ↦ by
      refine dyadicBumpFun_eq_one_of_norm_le k (hx_norm.le.trans ?_)
      exact pow_le_pow_of_le_one (by positivity) (by norm_num)
        (Nat.add_le_add_right (Finset.mem_Icc.1 hk).2 1)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
      Nat.add_sub_cancel M 1]
  have hvol_r : volume (Metric.ball (0 : E₂) r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
    rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow hr_pos.le,
      ← ENNReal.ofReal_mul (by positivity), mul_comm]
  rw [eLpNorm_congr_ae (W1p.value_ofTestFunctionₗ_ae φ)]
  calc ENNReal.ofReal ((M : ℝ) * (Real.pi ^ (1 / q) * r ^ (2 / q)))
      = ENNReal.ofReal (M : ℝ) * ENNReal.ofReal (Real.pi * r ^ 2) ^ (1 / q) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg M),
            ENNReal.ofReal_rpow_of_pos (mul_pos Real.pi_pos (pow_pos hr_pos 2)),
            Real.mul_rpow Real.pi_pos.le (pow_nonneg hr_pos.le 2),
            ← Real.rpow_natCast r 2, Nat.cast_ofNat, ← Real.rpow_mul hr_pos.le]
          have hexp2 : (2 : ℝ) * (1 / q) = 2 / q := by ring
          rw [hexp2]
    _ = ENNReal.ofReal (M : ℝ) * volume (Metric.ball (0 : E₂) r) ^ (1 / q) := by rw [hvol_r]
    _ = eLpNorm (fun _ : E₂ ↦ (M : ℝ)) (ENNReal.ofReal q)
          (volume.restrict (Metric.ball (0 : E₂) r)) := by
          rw [eLpNorm_const' (M : ℝ) (ENNReal.ofReal_pos.2 hq_pos).ne' ENNReal.ofReal_ne_top,
            Measure.restrict_apply_univ, ENNReal.toReal_ofReal hq_pos.le,
            Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Nat.cast_nonneg M)]
    _ ≤ eLpNorm (φ : E₂ → ℝ) (ENNReal.ofReal q) (volume.restrict (Metric.ball (0 : E₂) r)) := by
          refine eLpNorm_mono_ae aestronglyMeasurable_const ?_
          filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg M),
            abs_of_nonneg ((Nat.cast_nonneg M).trans (hval_ge x hx))]
          exact hval_ge x hx
    _ ≤ eLpNorm (φ : E₂ → ℝ) (ENNReal.ofReal q) (volume.restrict unitDisk) :=
          eLpNorm_mono_measure _ (Measure.restrict_mono hball_sub le_rfl)

private lemma exists_ball_subset_open {E : Opens E₂} (hEne : (E : Set E₂).Nonempty) :
    ∃ x₀ : E₂, ∃ r : ℝ, 0 < r ∧ Metric.ball x₀ r ⊆ (E : Set E₂) := by
  obtain ⟨x₀, hx₀⟩ := hEne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 E.isOpen x₀ hx₀
  exact ⟨x₀, r, hr, hball⟩

private def scaleFromUnitDisk (x₀ : E₂) (r : ℝ) : E₂ → E₂ :=
  fun x ↦ x₀ + diagScale (fun _ ↦ r) x

private def scaleToUnitDisk (x₀ : E₂) (r : ℝ) : E₂ → E₂ :=
  fun y ↦ diagScale (fun _ ↦ r⁻¹) (y - x₀)

private lemma scale_ball_mapsTo (x₀ : E₂) {r : ℝ} (hr : 0 < r) :
    MapsTo (scaleFromUnitDisk x₀ r) (unitDisk : Set E₂) (Metric.ball x₀ r) ∧
    MapsTo (scaleToUnitDisk x₀ r) (Metric.ball x₀ r) (unitDisk : Set E₂) := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rw [unitDisk, Opens.coe_mk, Metric.mem_ball, dist_zero_right] at hx
    rw [Metric.mem_ball, dist_eq_norm, scaleFromUnitDisk, add_sub_cancel_left]
    have hnorm : ‖diagScale (fun _ : Fin 2 ↦ r) x‖ = r * ‖x‖ := by
      have : diagScale (fun _ : Fin 2 ↦ r) x = r • x := by ext i; simp
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    rw [hnorm]
    calc r * ‖x‖ < r * 1 := mul_lt_mul_of_pos_left hx hr
      _ = r := mul_one r
  · rw [Metric.mem_ball, dist_eq_norm] at hy
    rw [unitDisk, Opens.coe_mk, Metric.mem_ball, dist_zero_right, scaleToUnitDisk]
    have hnorm : ‖diagScale (fun _ : Fin 2 ↦ r⁻¹) (y - x₀)‖ = r⁻¹ * ‖y - x₀‖ := by
      have : diagScale (fun _ : Fin 2 ↦ r⁻¹) (y - x₀) = r⁻¹ • (y - x₀) := by ext i; simp; ring
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
    rw [hnorm]
    calc r⁻¹ * ‖y - x₀‖ < r⁻¹ * r := mul_lt_mul_of_pos_left hy (inv_pos.2 hr)
      _ = 1 := inv_mul_cancel₀ hr.ne'

private def scaleHomeomorph (x₀ : E₂) {r : ℝ} (hr : 0 < r) : E₂ ≃ₜ E₂ where
  toFun := scaleFromUnitDisk x₀ r
  invFun := scaleToUnitDisk x₀ r
  left_inv x := by ext i; simp [scaleFromUnitDisk, scaleToUnitDisk, hr.ne']
  right_inv y := by ext i; simp [scaleFromUnitDisk, scaleToUnitDisk, hr.ne']
  continuous_toFun := continuous_const.add (diagScale _).continuous
  continuous_invFun := (diagScale _).continuous.comp (continuous_id.sub continuous_const)

private def pushTestFunToOpen {E : Opens E₂} (x₀ : E₂) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x₀ r ⊆ (E : Set E₂)) (φ : 𝓓(unitDisk, ℝ)) : 𝓓(E, ℝ) where
  toFun y := φ (scaleToUnitDisk x₀ r y)
  contDiff' :=
    φ.contDiff.comp ((diagScale _).contDiff.comp (contDiff_id.sub contDiff_const))
  hasCompactSupport' := by
    let hhomeo : E₂ ≃ₜ E₂ := scaleHomeomorph x₀ hr
    have hcomp : (fun y ↦ (φ : E₂ → ℝ) (scaleToUnitDisk x₀ r y)) = (φ : E₂ → ℝ) ∘ hhomeo.symm := by
      ext y; rfl
    rw [hcomp]
    exact φ.hasCompactSupport.comp_homeomorph hhomeo.symm
  tsupport_subset' := by
    let hhomeo : E₂ ≃ₜ E₂ := scaleHomeomorph x₀ hr
    have hcont : Continuous (scaleToUnitDisk x₀ r) := hhomeo.continuous_invFun
    intro y hy
    have hy' : scaleToUnitDisk x₀ r y ∈ tsupport (φ : E₂ → ℝ) :=
      tsupport_comp_subset_preimage (φ : E₂ → ℝ) hcont hy
    have hy_ball : scaleFromUnitDisk x₀ r (scaleToUnitDisk x₀ r y) ∈ Metric.ball x₀ r :=
      (scale_ball_mapsTo x₀ hr).1 (φ.tsupport_subset hy')
    have hid : scaleFromUnitDisk x₀ r (scaleToUnitDisk x₀ r y) = y := hhomeo.right_inv y
    rw [hid] at hy_ball
    exact hball hy_ball

private lemma pushTestFunToOpen_norms {E : Opens E₂} (x₀ : E₂) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x₀ r ⊆ (E : Set E₂)) (φ : 𝓓(unitDisk, ℝ)) :
    let ψ := pushTestFunToOpen x₀ hr hball φ
    (∀ i : Fin 2,
      eLpNorm (partialDeriv i (W1p.ofTestFunctionₗ volume E 1 ψ)) (ENNReal.ofReal 2)
          (volume.restrict E) =
        eLpNorm (partialDeriv i (W1p.ofTestFunctionₗ volume unitDisk 1 φ)) (ENNReal.ofReal 2)
          (volume.restrict unitDisk)) ∧
    ∀ q : ℝ, 1 ≤ q →
      eLpNorm (W1p.value (W1p.ofTestFunctionₗ volume E 1 ψ)) (ENNReal.ofReal q)
          (volume.restrict E) =
        ENNReal.ofReal (r ^ (2 / q)) *
          eLpNorm (W1p.value (W1p.ofTestFunctionₗ volume unitDisk 1 φ)) (ENNReal.ofReal q)
            (volume.restrict unitDisk) := by
  intro ψ
  let hhomeo : E₂ ≃ₜ E₂ := scaleHomeomorph x₀ hr
  have hleft : Function.LeftInverse (scaleToUnitDisk x₀ r) (scaleFromUnitDisk x₀ r) :=
    hhomeo.left_inv
  have hemb : MeasurableEmbedding (scaleFromUnitDisk x₀ r) :=
    hhomeo.toMeasurableEquiv.measurableEmbedding
  have hmap_scale : Measure.map (scaleFromUnitDisk x₀ r) (volume : Measure E₂) =
      ENNReal.ofReal (r ^ 2)⁻¹ • (volume : Measure E₂) := by
    have hadd : MeasurePreserving (fun z : E₂ ↦ x₀ + z) volume volume :=
      measurePreserving_add_left volume x₀
    have hcomp : scaleFromUnitDisk x₀ r = (fun z : E₂ ↦ x₀ + z) ∘ (fun x : E₂ ↦ r • x) := by
      ext x i; simp [scaleFromUnitDisk]
    have hm_add : Measurable fun z : E₂ ↦ x₀ + z :=
      (continuous_const.add continuous_id).measurable
    rw [hcomp, ← Measure.map_map hm_add
      (continuous_const_smul r).measurable, Measure.map_addHaar_smul _ hr.ne',
      finrank_euclideanSpace_fin, abs_of_pos (inv_pos.2 (pow_pos hr 2)),
      Measure.map_smul _ hm_add.aemeasurable, hadd.map_eq]
  have hpush_val : ∀ q : ℝ, 1 ≤ q →
      eLpNorm (ψ : E₂ → ℝ) (ENNReal.ofReal q) (volume.restrict E) =
        ENNReal.ofReal (r ^ (2 / q)) *
          eLpNorm (φ : E₂ → ℝ) (ENNReal.ofReal q) (volume.restrict unitDisk) := fun q hq ↦ by
    have hq_pos : 0 < q := zero_lt_one.trans_le hq
    rw [eLpNorm_restrict_eq_of_eq_zero_off (f := (ψ : E₂ → ℝ)) (fun y hy ↦
        image_eq_zero_of_notMem_tsupport fun h ↦ hy (ψ.tsupport_subset h)),
      eLpNorm_restrict_eq_of_eq_zero_off (f := (φ : E₂ → ℝ)) (fun x hx ↦
        image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h))]
    have hφ_comp : (fun x : E₂ ↦ (ψ : E₂ → ℝ) (scaleFromUnitDisk x₀ r x)) = (φ : E₂ → ℝ) := by
      ext x
      change (φ : E₂ → ℝ) (scaleToUnitDisk x₀ r (scaleFromUnitDisk x₀ r x)) = φ x
      rw [hleft x]
    have hm1 : eLpNorm (ψ : E₂ → ℝ) (ENNReal.ofReal q)
          (Measure.map (scaleFromUnitDisk x₀ r) volume) =
        eLpNorm (φ : E₂ → ℝ) (ENNReal.ofReal q) volume := by
      rw [hemb.eLpNorm_map_measure]; congr 1
    rw [hmap_scale, eLpNorm_smul_measure_of_ne_zero (by simp [pow_pos hr 2]),
      one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal hq_pos.le,
      ENNReal.ofReal_rpow_of_pos (inv_pos.2 (pow_pos hr 2)), smul_eq_mul] at hm1
    have hinv : ENNReal.ofReal (((r ^ 2)⁻¹) ^ q⁻¹) * ENNReal.ofReal (r ^ (2 / q)) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      have heq : ((r ^ 2)⁻¹) ^ q⁻¹ * r ^ (2 / q) = 1 := by
        rw [Real.inv_rpow (pow_nonneg hr.le 2), ← Real.rpow_natCast r 2, Nat.cast_ofNat,
          ← Real.rpow_mul hr.le]
        have : (2 : ℝ) * q⁻¹ = 2 / q := by ring
        rw [this, inv_mul_cancel₀ (Real.rpow_pos_of_pos hr _).ne']
      rw [heq, ENNReal.ofReal_one]
    have := congrArg (ENNReal.ofReal (r ^ (2 / q)) * ·) hm1
    rw [← mul_assoc, mul_comm (ENNReal.ofReal (r ^ (2 / q))), hinv, one_mul] at this
    exact this
  refine ⟨fun i ↦ ?_, fun q hq ↦ ?_⟩
  · rw [eLpNorm_congr_ae (ofTestFunctionₗ_partialDeriv_ae ψ i),
      eLpNorm_congr_ae (ofTestFunctionₗ_partialDeriv_ae φ i),
      eLpNorm_restrict_eq_of_eq_zero_off (fun y hy ↦ by
        have hev : (ψ : E₂ → ℝ) =ᶠ[𝓝 y] 0 :=
          notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hy (ψ.tsupport_subset h)
        simp [hev.fderiv_eq]),
      eLpNorm_restrict_eq_of_eq_zero_off (fun x hx ↦ by
        have hev : (φ : E₂ → ℝ) =ᶠ[𝓝 x] 0 :=
          notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hx (φ.tsupport_subset h)
        simp [hev.fderiv_eq])]
    have hder_comp : ∀ x : E₂,
        fderiv ℝ (ψ : E₂ → ℝ) (scaleFromUnitDisk x₀ r x) (EuclideanSpace.single i 1) =
          r⁻¹ * fderiv ℝ (φ : E₂ → ℝ) x (EuclideanSpace.single i 1) := fun x ↦ by
      have h1 : HasFDerivAt (φ : E₂ → ℝ)
          (fderiv ℝ (φ : E₂ → ℝ) x) (scaleToUnitDisk x₀ r (scaleFromUnitDisk x₀ r x)) := by
        rw [hleft x]
        exact ((φ.contDiff.of_le (by simp)).differentiable one_ne_zero x).hasFDerivAt
      have h2 : HasFDerivAt (scaleToUnitDisk x₀ r) (diagScale (fun _ : Fin 2 ↦ r⁻¹))
          (scaleFromUnitDisk x₀ r x) := by
        change HasFDerivAt ((diagScale (fun _ : Fin 2 ↦ r⁻¹)) ∘ fun y : E₂ ↦ y - x₀) _ _
        simpa using (diagScale (fun _ : Fin 2 ↦ r⁻¹)).hasFDerivAt.comp (scaleFromUnitDisk x₀ r x)
          ((hasFDerivAt_id (scaleFromUnitDisk x₀ r x)).sub_const x₀)
      have hfd := (h1.comp (scaleFromUnitDisk x₀ r x) h2).fderiv
      change fderiv ℝ ((φ : E₂ → ℝ) ∘ scaleToUnitDisk x₀ r) (scaleFromUnitDisk x₀ r x)
          (EuclideanSpace.single i 1) = _
      rw [hfd, ContinuousLinearMap.comp_apply]
      have hdiag : (diagScale fun _ : Fin 2 ↦ r⁻¹) (EuclideanSpace.single i 1) =
          r⁻¹ • EuclideanSpace.single i 1 := by ext j; simp [EuclideanSpace.single]
      rw [hdiag, map_smul, smul_eq_mul]
    have hm2 : eLpNorm (fun y ↦ fderiv ℝ (ψ : E₂ → ℝ) y (EuclideanSpace.single i 1))
          (ENNReal.ofReal 2) (Measure.map (scaleFromUnitDisk x₀ r) volume) =
        eLpNorm (r⁻¹ • fun x ↦ fderiv ℝ (φ : E₂ → ℝ) x (EuclideanSpace.single i 1))
          (ENNReal.ofReal 2) volume := by
      rw [hemb.eLpNorm_map_measure]
      congr 1; ext x; exact hder_comp x
    rw [hmap_scale, eLpNorm_smul_measure_of_ne_zero (by simp [pow_pos hr 2]),
      one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_rpow_of_pos (inv_pos.2 (pow_pos hr 2)), smul_eq_mul,
      eLpNorm_const_smul] at hm2
    have hcoef_r : ((r ^ 2)⁻¹) ^ (2 : ℝ)⁻¹ = r⁻¹ := by
      rw [Real.inv_rpow (pow_nonneg hr.le 2), ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
      norm_num
    have hnorm_r : ‖r⁻¹‖ₑ = ENNReal.ofReal r⁻¹ := by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.2 hr)]
    rw [hcoef_r, hnorm_r] at hm2
    have hnz : ENNReal.ofReal r⁻¹ ≠ 0 ∧ ENNReal.ofReal r⁻¹ ≠ ⊤ :=
      ⟨(ENNReal.ofReal_pos.2 (inv_pos.2 hr)).ne', ENNReal.ofReal_ne_top⟩
    exact (ENNReal.mul_right_inj hnz.1 hnz.2).1 hm2
  · rw [eLpNorm_congr_ae (W1p.value_ofTestFunctionₗ_ae ψ),
      eLpNorm_congr_ae (W1p.value_ofTestFunctionₗ_ae φ)]
    exact hpush_val q hq

/-- **Disproof of a `q`-uniform Troisi embedding constant on test functions** (`N = 2`,
`p = (2, 2)`): on any nonempty bounded open set `E ⊆ EuclideanSpace ℝ (Fin 2)`, no constant
`c : ℝ` independent of `q > 1` satisfies
`‖u‖_{L^q(E)} ≤ c * |E|^{1 / q} * ‖∂_0 u‖_{L^2(E)}^{1 / 2} * ‖∂_1 u‖_{L^2(E)}^{1 / 2}`
for all `q > 1` and all test functions `u = W1p.ofTestFunctionₗ volume E 1 φ`. -/
theorem not_exists_uniform_troisi_const_ofTestFunctionₗ
    {E : Opens (EuclideanSpace ℝ (Fin 2))}
    (hEne : (E : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hEb : Bornology.IsBounded (E : Set (EuclideanSpace ℝ (Fin 2)))) :
    ¬ ∃ c : ℝ, ∀ (q : ℝ), 1 < q → ∀ φ : 𝓓(E, ℝ),
      let u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) E 1 :=
        W1p.ofTestFunctionₗ volume E 1 φ
      eLpNorm (W1p.value u) (ENNReal.ofReal q) (volume.restrict E) ≤
        ENNReal.ofReal c *
          (volume (E : Set (EuclideanSpace ℝ (Fin 2)))) ^ (1 / q) *
          (eLpNorm (partialDeriv 0 u) (ENNReal.ofReal 2) (volume.restrict E) ^ ((2 : ℝ)⁻¹) *
            eLpNorm (partialDeriv 1 u) (ENNReal.ofReal 2) (volume.restrict E) ^
              ((2 : ℝ)⁻¹)) := by
  rintro ⟨c, hc⟩
  obtain ⟨x₀, r, hr, hball⟩ := exists_ball_subset_open hEne
  obtain ⟨C₀, hC₀_pos, hunit⟩ := unitDisk_sharpness_testFun
  have hvol_E_pos : 0 < volume (E : Set E₂) := E.isOpen.measure_pos volume hEne
  have hvol_E_top : volume (E : Set E₂) ≠ ⊤ := hEb.measure_lt_top.ne
  have hvol_pos_real : 0 < (volume (E : Set E₂)).toReal :=
    ENNReal.toReal_pos hvol_E_pos.ne' hvol_E_top
  have hratio_pos : 0 < r ^ 2 * Real.pi / (volume (E : Set E₂)).toReal := by positivity
  have htend_q : Tendsto (fun q : ℝ ↦ (r ^ 2 * Real.pi / (volume (E : Set E₂)).toReal) ^ (1 / q))
      atTop (𝓝 1) := by
    have hexp : Tendsto (fun q : ℝ ↦ 1 / q) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hcont := (Real.continuousAt_const_rpow
      (a := r ^ 2 * Real.pi / (volume (E : Set E₂)).toReal) (b := 0) hratio_pos.ne').tendsto
    rw [Real.rpow_zero] at hcont
    exact hcont.comp hexp
  obtain ⟨Q₀, hQ₀⟩ := Filter.eventually_atTop.1
    (htend_q.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  have hM_tendsto : Tendsto (fun M : ℕ ↦ (M : ℝ) / Real.sqrt (C₀ / 2 * (M : ℝ))) atTop atTop := by
    have heq : (fun M : ℕ ↦ Real.sqrt (2 / C₀) * ((M : ℝ) ^ (1 / 2 : ℝ))) =ᶠ[atTop]
        fun M : ℕ ↦ (M : ℝ) / Real.sqrt (C₀ / 2 * (M : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with M _
      rw [← Real.sqrt_eq_rpow, mul_comm (C₀ / 2), Real.sqrt_mul (Nat.cast_nonneg M),
        ← div_div, Real.div_sqrt, div_eq_mul_inv (Real.sqrt (M : ℝ)), ← Real.sqrt_inv,
        inv_div, mul_comm]
    exact Tendsto.congr' heq
      (((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop (Real.sqrt_pos.2 (by positivity)))
  obtain ⟨M, hM_ge1, hM_big⟩ :
      ∃ M : ℕ, 1 ≤ M ∧ max 1 (4 * max c 0) < (M : ℝ) / Real.sqrt (C₀ / 2 * (M : ℝ)) := by
    obtain ⟨M, h1, h2⟩ := ((Filter.eventually_ge_atTop 1).and
      (hM_tendsto.eventually_gt_atTop (max 1 (4 * max c 0)))).exists
    exact ⟨M, h1, h2⟩
  let q : ℝ := max (2 * ((M + 1 : ℕ) : ℝ)) (max Q₀ 2)
  have hq_gt1 : 1 < q := by
    dsimp [q]
    linarith [le_max_right Q₀ (2 : ℝ), le_max_right (2 * ((M + 1 : ℕ) : ℝ)) (max Q₀ 2)]
  have hq_geQ₀ : Q₀ ≤ q := (le_max_left Q₀ 2).trans (le_max_right _ _)
  have hq_ge2M : 2 * ((M + 1 : ℕ) : ℝ) ≤ q := le_max_left _ _
  have hq_pos : 0 < q := zero_lt_one.trans hq_gt1
  obtain ⟨φ₀, hpd0, hpd1, hval⟩ := hunit M hM_ge1
  let φ := pushTestFunToOpen x₀ hr hball φ₀
  obtain ⟨hpd_push, hval_push⟩ := pushTestFunToOpen_norms x₀ hr hball φ₀
  have hc_bound := hc q hq_gt1 φ
  have hpd_val : ∀ i : Fin 2,
      eLpNorm (partialDeriv i (W1p.ofTestFunctionₗ volume E 1 φ)) (ENNReal.ofReal 2)
          (volume.restrict E) =
        ENNReal.ofReal (Real.sqrt (C₀ / 2 * (M : ℝ))) := fun i ↦ by
    rw [hpd_push i]; fin_cases i <;> assumption
  have hpd_prod :
      eLpNorm (partialDeriv 0 (W1p.ofTestFunctionₗ volume E 1 φ)) (ENNReal.ofReal 2)
          (volume.restrict E) ^ ((2 : ℝ)⁻¹) *
        eLpNorm (partialDeriv 1 (W1p.ofTestFunctionₗ volume E 1 φ)) (ENNReal.ofReal 2)
          (volume.restrict E) ^ ((2 : ℝ)⁻¹) =
        ENNReal.ofReal (Real.sqrt (C₀ / 2 * (M : ℝ))) := by
    rw [hpd_val 0, hpd_val 1, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have hval_lower :
      ENNReal.ofReal
          ((M : ℝ) * (r ^ (2 / q) * Real.pi ^ (1 / q) * ((2 : ℝ)⁻¹ ^ (M + 1)) ^ (2 / q))) ≤
        eLpNorm (W1p.value (W1p.ofTestFunctionₗ volume E 1 φ)) (ENNReal.ofReal q)
          (volume.restrict E) := by
    rw [hval_push q hq_gt1.le]
    calc ENNReal.ofReal
          ((M : ℝ) * (r ^ (2 / q) * Real.pi ^ (1 / q) * ((2 : ℝ)⁻¹ ^ (M + 1)) ^ (2 / q)))
        = ENNReal.ofReal (r ^ (2 / q)) *
            ENNReal.ofReal ((M : ℝ) * (Real.pi ^ (1 / q) * ((2 : ℝ)⁻¹ ^ (M + 1)) ^ (2 / q))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal (r ^ (2 / q)) *
            eLpNorm (W1p.value (W1p.ofTestFunctionₗ volume unitDisk 1 φ₀)) (ENNReal.ofReal q)
              (volume.restrict unitDisk) := by
          gcongr; exact hval q hq_gt1.le
  have hvol_q : (volume (E : Set E₂)) ^ (1 / q) =
      ENNReal.ofReal ((volume (E : Set E₂)).toReal ^ (1 / q)) := by
    rw [← ENNReal.ofReal_rpow_of_pos hvol_pos_real, ENNReal.ofReal_toReal hvol_E_top]
  have hrhs_real :
      ENNReal.ofReal c * (volume (E : Set E₂)) ^ (1 / q) *
          ENNReal.ofReal (Real.sqrt (C₀ / 2 * (M : ℝ))) ≤
        ENNReal.ofReal (max c 0 * (volume (E : Set E₂)).toReal ^ (1 / q) *
          Real.sqrt (C₀ / 2 * (M : ℝ))) := by
    have hc_le : ENNReal.ofReal c ≤ ENNReal.ofReal (max c 0) :=
      ENNReal.ofReal_le_ofReal (le_max_left c 0)
    calc ENNReal.ofReal c * (volume (E : Set E₂)) ^ (1 / q) *
            ENNReal.ofReal (Real.sqrt (C₀ / 2 * (M : ℝ)))
        ≤ ENNReal.ofReal (max c 0) * ENNReal.ofReal ((volume (E : Set E₂)).toReal ^ (1 / q)) *
            ENNReal.ofReal (Real.sqrt (C₀ / 2 * (M : ℝ))) := by rw [hvol_q]; gcongr
      _ = ENNReal.ofReal (max c 0 * (volume (E : Set E₂)).toReal ^ (1 / q) *
            Real.sqrt (C₀ / 2 * (M : ℝ))) := by
          rw [← ENNReal.ofReal_mul (le_max_right c 0), ← ENNReal.ofReal_mul (by positivity)]
  have hc_bound' :
      eLpNorm (W1p.value (W1p.ofTestFunctionₗ volume E 1 φ)) (ENNReal.ofReal q)
          (volume.restrict E) ≤
        ENNReal.ofReal c * (volume (E : Set E₂)) ^ (1 / q) *
          ENNReal.ofReal (Real.sqrt (C₀ / 2 * (M : ℝ))) := by
    simpa only [hpd_prod] using hc_bound
  have hcomb_real :
      (M : ℝ) * (r ^ (2 / q) * Real.pi ^ (1 / q) * ((2 : ℝ)⁻¹ ^ (M + 1)) ^ (2 / q)) ≤
        max c 0 * (volume (E : Set E₂)).toReal ^ (1 / q) * Real.sqrt (C₀ / 2 * (M : ℝ)) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hval_lower.trans (hc_bound'.trans hrhs_real))
  have h2pow_half : (1 / 2 : ℝ) ≤ ((2 : ℝ)⁻¹ ^ (M + 1)) ^ (2 / q) := by
    have hexp_le : (2 * ((M + 1 : ℕ) : ℝ)) / q ≤ 1 := (div_le_one hq_pos).2 hq_ge2M
    calc (1 / 2 : ℝ) = (2 : ℝ)⁻¹ ^ (1 : ℝ) := by norm_num
      _ ≤ (2 : ℝ)⁻¹ ^ (2 * ((M + 1 : ℕ) : ℝ) / q) :=
          Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) hexp_le
      _ = ((2 : ℝ)⁻¹ ^ (M + 1)) ^ (2 / q) := by
          rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) (M + 1), ← Real.rpow_mul (by positivity)]
          congr 1; ring
  have hratio_eq :
      r ^ (2 / q) * Real.pi ^ (1 / q) / (volume (E : Set E₂)).toReal ^ (1 / q) =
        (r ^ 2 * Real.pi / (volume (E : Set E₂)).toReal) ^ (1 / q) := by
    rw [Real.div_rpow (by positivity) hvol_pos_real.le,
      Real.mul_rpow (pow_nonneg hr.le 2) Real.pi_pos.le,
      ← Real.rpow_natCast r 2, Nat.cast_ofNat, ← Real.rpow_mul hr.le]
    have hexp2 : (2 : ℝ) * (1 / q) = 2 / q := by ring
    rw [hexp2]
  have hvol_pow_pos : 0 < (volume (E : Set E₂)).toReal ^ (1 / q) :=
    Real.rpow_pos_of_pos hvol_pos_real _
  have hsqrt_pos : 0 < Real.sqrt (C₀ / 2 * (M : ℝ)) :=
    Real.sqrt_pos.2 (mul_pos (half_pos hC₀_pos) (Nat.cast_pos.2 hM_ge1))
  have hdiv := div_le_div_of_nonneg_right hcomb_real (mul_pos hvol_pow_pos hsqrt_pos).le
  have hcontr : (M : ℝ) / Real.sqrt (C₀ / 2 * (M : ℝ)) * (1 / 4) ≤ max c 0 := by
    calc (M : ℝ) / Real.sqrt (C₀ / 2 * (M : ℝ)) * (1 / 4)
        ≤ (M : ℝ) / Real.sqrt (C₀ / 2 * (M : ℝ)) *
            ((r ^ 2 * Real.pi / (volume (E : Set E₂)).toReal) ^ (1 / q) *
              ((2 : ℝ)⁻¹ ^ (M + 1)) ^ (2 / q)) := by
          gcongr
          calc (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
            _ ≤ (r ^ 2 * Real.pi / (volume (E : Set E₂)).toReal) ^ (1 / q) *
                  ((2 : ℝ)⁻¹ ^ (M + 1)) ^ (2 / q) :=
                mul_le_mul (hQ₀ q hq_geQ₀) h2pow_half (by norm_num) (by positivity)
      _ = (M : ℝ) * (r ^ (2 / q) * Real.pi ^ (1 / q) * ((2 : ℝ)⁻¹ ^ (M + 1)) ^ (2 / q)) /
            ((volume (E : Set E₂)).toReal ^ (1 / q) * Real.sqrt (C₀ / 2 * (M : ℝ))) := by
          rw [← hratio_eq]; field_simp [hvol_pow_pos.ne', hsqrt_pos.ne']
      _ ≤ max c 0 * (volume (E : Set E₂)).toReal ^ (1 / q) * Real.sqrt (C₀ / 2 * (M : ℝ)) /
            ((volume (E : Set E₂)).toReal ^ (1 / q) * Real.sqrt (C₀ / 2 * (M : ℝ))) := hdiv
      _ = max c 0 := by field_simp [hvol_pow_pos.ne', hsqrt_pos.ne']
  linarith [le_max_right (1 : ℝ) (4 * max c 0)]

/-- **Disproof of a `q`-uniform Troisi embedding constant on `W^{1,(2,2)}_0(E)`** (`N = 2`,
`p = (2, 2)`): corollary of `Sobolev.not_exists_uniform_troisi_const_ofTestFunctionₗ`. -/
theorem not_exists_uniform_troisi_const
    {E : Opens (EuclideanSpace ℝ (Fin 2))}
    (hEne : (E : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hEb : Bornology.IsBounded (E : Set (EuclideanSpace ℝ (Fin 2)))) :
    ¬ ∃ c : ℝ, ∀ (q : ℝ), 1 < q →
      ∀ u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) E 1,
        MemAnisotropicW1p0 E (fun _ ↦ (2 : ℝ)) u →
          eLpNorm (W1p.value u) (ENNReal.ofReal q) (volume.restrict E) ≤
            ENNReal.ofReal c *
              (volume (E : Set (EuclideanSpace ℝ (Fin 2)))) ^ (1 / q) *
              (eLpNorm (partialDeriv 0 u) (ENNReal.ofReal 2) (volume.restrict E) ^ ((2 : ℝ)⁻¹) *
                eLpNorm (partialDeriv 1 u) (ENNReal.ofReal 2) (volume.restrict E) ^
                  ((2 : ℝ)⁻¹)) := by
  rintro ⟨c, hc⟩
  apply not_exists_uniform_troisi_const_ofTestFunctionₗ hEne hEb
  refine ⟨c, fun q hq φ ↦ hc q hq (W1p.ofTestFunctionₗ volume E 1 φ)
    (MemAnisotropicW1p0.ofTestFunctionₗ (fun _ ↦ by norm_num) φ)⟩

/-! ### Auxiliary Constructions for Single-Function Divergence -/

private def harmonicCoeff (k : ℕ) : ℝ :=
  if 1 ≤ k then (k : ℝ)⁻¹ else 0

private lemma harmonicCoeff_nonneg (k : ℕ) : 0 ≤ harmonicCoeff k := by
  dsimp [harmonicCoeff]; split_ifs <;> positivity

private lemma harmonicCoeff_le_one (k : ℕ) : harmonicCoeff k ≤ 1 := by
  dsimp [harmonicCoeff]; split_ifs with hk
  · exact inv_le_one_of_one_le₀ (Nat.one_le_cast.2 hk)
  · norm_num

private lemma summable_harmonicCoeff_sq : Summable fun k : ℕ ↦ harmonicCoeff k ^ 2 := by
  have hpow2 : Summable fun k : ℕ ↦ ((k : ℝ) ^ (2 : ℝ))⁻¹ :=
    Real.summable_nat_rpow_inv.2 (by norm_num)
  refine hpow2.congr fun k ↦ ?_
  dsimp [harmonicCoeff]
  split_ifs with hk
  · rw [Real.rpow_two, inv_pow]
  · have hk0 : k = 0 := by omega
    subst hk0; norm_num

private lemma harmonicCoeff_dyadic_coe (k : ℕ) :
    ((harmonicCoeff k • dyadicTestFun k : 𝓓(unitDisk, ℝ)) : E₂ → ℝ) =
      fun x ↦ harmonicCoeff k * dyadicBumpFun k x := by
  by_cases hk : 1 ≤ k
  · ext x; simp [dyadicTestFun_coe hk]
  · have hk0 : k = 0 := by omega
    subst hk0; ext x; simp [harmonicCoeff]

private def pushTestFunLinear {E : Opens E₂} (x₀ : E₂) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x₀ r ⊆ (E : Set E₂)) : 𝓓(unitDisk, ℝ) →ₗ[ℝ] 𝓓(E, ℝ) where
  toFun := pushTestFunToOpen x₀ hr hball
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

private lemma pushTestFun_dyadic_val_norm {E : Opens E₂} (x₀ : E₂) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x₀ r ⊆ (E : Set E₂)) {k : ℕ} (hk : 1 ≤ k) :
    ‖W1p.value (W1p.ofTestFunctionₗ volume E 2
        (pushTestFunToOpen x₀ hr hball (dyadicTestFun k)))‖ =
      r * (2 : ℝ)⁻¹ ^ k * Real.sqrt (∫ x : E₂, (radialAnnulusBump x) ^ 2) := by
  let ψk := pushTestFunToOpen x₀ hr hball (dyadicTestFun k)
  let Cval : ℝ := ∫ x : E₂, (radialAnnulusBump x) ^ 2
  have hCval_nonneg : 0 ≤ Cval := integral_nonneg fun _ ↦ sq_nonneg _
  rw [Lp.norm_def, eLpNorm_congr_ae (W1p.value_ofTestFunctionₗ_ae ψk)]
  have hp := (pushTestFunToOpen_norms x₀ hr hball (dyadicTestFun k)).2 2 (by norm_num)
  rw [eLpNorm_congr_ae (W1p.value_ofTestFunctionₗ_ae ψk),
    eLpNorm_congr_ae (W1p.value_ofTestFunctionₗ_ae (dyadicTestFun k)),
    show ENNReal.ofReal 2 = (2 : ℝ≥0∞) from by norm_num] at hp
  rw [hp]
  have hD_norm : eLpNorm (dyadicTestFun k : E₂ → ℝ) 2 (volume.restrict unitDisk) =
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k * Real.sqrt Cval) := by
    rw [eLpNorm_restrict_eq_of_eq_zero_off (fun x hx ↦
        image_eq_zero_of_notMem_tsupport fun h ↦ hx ((dyadicTestFun k).tsupport_subset h)),
      dyadicTestFun_coe hk,
      eLpNorm_two_eq_of_integral_sq (dyadicBumpFun_contDiff k).continuous
        (dyadicBumpFun_hasCompactSupport k) (by positivity) (dyadicBumpFun_l2_sq_integral k)]
    congr 1
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k)]
  rw [hD_norm, ← ENNReal.ofReal_mul (by positivity)]
  have hr2 : r ^ (2 / (2 : ℝ)) * ((2 : ℝ)⁻¹ ^ k * Real.sqrt Cval) =
      r * (2 : ℝ)⁻¹ ^ k * Real.sqrt Cval := by
    have : r ^ (2 / (2 : ℝ)) = r := by norm_num
    rw [this, mul_assoc]
  rw [hr2, ENNReal.toReal_ofReal (by positivity)]

private lemma pushTestFun_harmonic_grad_sq {E : Opens E₂} (x₀ : E₂) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x₀ r ⊆ (E : Set E₂)) (s : Finset ℕ) :
    ‖W1p.gradient (W1p.ofTestFunctionₗ volume E 2 (pushTestFunToOpen x₀ hr hball
        (∑ k ∈ s, harmonicCoeff k • dyadicTestFun k)))‖ ^ 2 =
      (∑ k ∈ s, harmonicCoeff k ^ 2) * ∫ x : E₂, ‖fderiv ℝ radialAnnulusBump x‖ ^ 2 := by
  let φs : 𝓓(unitDisk, ℝ) := ∑ k ∈ s, harmonicCoeff k • dyadicTestFun k
  let ψs : 𝓓(E, ℝ) := pushTestFunToOpen x₀ hr hball φs
  let Cgrad : ℝ := ∫ x : E₂, ‖fderiv ℝ radialAnnulusBump x‖ ^ 2
  have hCgrad_pos : 0 < Cgrad := baseBump_grad_sq_pos
  have hsum_nonneg : 0 ≤ (∑ k ∈ s, harmonicCoeff k ^ 2) * (Cgrad / 2) :=
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  have hφs_coe : (φs : E₂ → ℝ) = fun y ↦ ∑ k ∈ s, harmonicCoeff k * dyadicBumpFun k y := by
    ext y
    simp only [φs, FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ congrFun (harmonicCoeff_dyadic_coe k) y
  have hpd01 : ∀ i : Fin 2,
      eLpNorm (partialDeriv i (W1p.ofTestFunctionₗ volume E 2 ψs)) 2 (volume.restrict E) =
        ENNReal.ofReal (Real.sqrt ((∑ k ∈ s, harmonicCoeff k ^ 2) * (Cgrad / 2))) := fun i ↦ by
    have hp := (pushTestFunToOpen_norms x₀ hr hball φs).1 i
    rw [eLpNorm_congr_ae (ofTestFunctionₗ_partialDeriv_ae (q := 1) ψs i),
      eLpNorm_congr_ae (ofTestFunctionₗ_partialDeriv_ae (q := 1) φs i),
      show ENNReal.ofReal 2 = (2 : ℝ≥0∞) from by norm_num] at hp
    rw [eLpNorm_congr_ae (ofTestFunctionₗ_partialDeriv_ae (q := 2) ψs i), hp,
      eLpNorm_restrict_eq_of_eq_zero_off (fun x hx ↦ by
        have hev : (φs : E₂ → ℝ) =ᶠ[𝓝 x] 0 :=
          notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hx (φs.tsupport_subset h)
        simp [hev.fderiv_eq])]
    refine eLpNorm_two_eq_of_integral_sq
      (((φs.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (φs.hasCompactSupport.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i (1 : ℝ)))
      hsum_nonneg ?_
    have hfderiv_s : ∀ x : E₂,
        fderiv ℝ (φs : E₂ → ℝ) x (EuclideanSpace.single i 1) =
          ∑ k ∈ s, harmonicCoeff k * fderiv ℝ (dyadicBumpFun k) x (EuclideanSpace.single i 1) :=
      fun x ↦ by
        rw [hφs_coe]
        have hd : ∀ k ∈ s, DifferentiableAt ℝ (fun y ↦ harmonicCoeff k * dyadicBumpFun k y) x :=
          fun k _ ↦
            (((dyadicBumpFun_contDiff k).of_le (by simp)).differentiable one_ne_zero x).const_mul _
        rw [fderiv_fun_sum hd, FunLike.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [fderiv_const_mul (((dyadicBumpFun_contDiff k).of_le (by simp)).differentiable
          one_ne_zero x), smul_apply, smul_eq_mul]
    simp_rw [hfderiv_s]
    rw [dyadicBumpFun_sum_partial_integral_sq harmonicCoeff s i]
    congr 1
    fin_cases i
    · dsimp [Cgrad]; rw [baseBump_grad_sq_eq_two_mul_partial.1]; ring
    · dsimp [Cgrad]; rw [baseBump_grad_sq_eq_two_mul_partial.1,
        ← baseBump_grad_sq_eq_two_mul_partial.2]; ring
  rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
    integral_congr_ae (norm_gradient_sq_eq_sum_sq_partialDeriv_ae _)]
  simp_rw [Fin.sum_univ_two]
  have hint_pd : ∀ i : Fin 2, Integrable
      (fun x : E₂ ↦ (partialDeriv i (W1p.ofTestFunctionₗ volume E 2 ψs) x) ^ 2)
      (volume.restrict E) := fun i ↦ by
    simpa [Real.norm_eq_abs, sq_abs] using
      (Lp.memLp (partialDeriv i (W1p.ofTestFunctionₗ volume E 2 ψs))).norm.integrable_sq
  rw [integral_add (hint_pd 0) (hint_pd 1)]
  have hsq_p : ∀ i : Fin 2,
      ∫ x in (E : Set E₂), (partialDeriv i (W1p.ofTestFunctionₗ volume E 2 ψs) x) ^ 2 =
        (∑ k ∈ s, harmonicCoeff k ^ 2) * (Cgrad / 2) := fun i ↦ by
    let g := partialDeriv i (W1p.ofTestFunctionₗ volume E 2 ψs)
    have hlp : ∫ x in (E : Set E₂), (g x) ^ 2 = ‖g‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq g, L2.inner_def]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [sq])
    have hnorm : ‖g‖ = Real.sqrt ((∑ k ∈ s, harmonicCoeff k ^ 2) * (Cgrad / 2)) := by
      rw [Lp.norm_def, hpd01 i, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    rw [hlp, hnorm, Real.sq_sqrt hsum_nonneg]
  rw [hsq_p 0, hsq_p 1]
  ring

private lemma w1p_ofExponentLE12_mem_anisotropicW1p0 {E : Opens E₂}
    [IsFiniteMeasure ((volume : Measure E₂).restrict E)]
    (u2 : W1p0 (volume : Measure E₂) E 2) :
    MemAnisotropicW1p0 E (fun _ ↦ (2 : ℝ))
      (W1p.ofExponentLE (by norm_num : (1 : ℝ≥0∞) ≤ 2) (u2 : W1p (volume : Measure E₂) E 2)) := by
  have h12 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  let ofExp12L : W1p (volume : Measure E₂) E 2 →L[ℝ] W1p (volume : Measure E₂) E 1 :=
    W1p.ofExponentLEL h12
  have hu_mem0 : W1p.ofExponentLE h12 (u2 : W1p volume E 2) ∈
      w1p0Submodule (volume : Measure E₂) E 1 := by
    have hsub : (w1p0Submodule (volume : Measure E₂) E 2 : Set (W1p volume E 2)) ⊆
        ofExp12L ⁻¹' (w1p0Submodule (volume : Measure E₂) E 1 : Set (W1p volume E 1)) := by
      refine w1p0Submodule_subset_of_isClosed
        ((w1p0Submodule volume E 1).isClosed.preimage ofExp12L.continuous) fun φ ↦ ?_
      have heq : ofExp12L (W1p.ofTestFunctionₗ volume E 2 φ) =
          W1p.ofTestFunctionₗ volume E 1 φ := by
        refine W1p.ext_value (Lp.ext ?_)
        rw [W1p.value_ofExponentLEL, Lp.coeFn_ofExponentLEL]
        exact (W1p.value_ofTestFunctionₗ_ae φ).trans (W1p.value_ofTestFunctionₗ_ae φ).symm
      change ofExp12L (W1p.ofTestFunctionₗ volume E 2 φ) ∈ w1p0Submodule volume E 1
      rw [heq]
      exact W1p.ofTestFunctionₗ_mem_w1p0Submodule φ
    rw [← W1p.ofExponentLEL_apply]; exact hsub u2.property
  refine memAnisotropicW1p0_iff.2 ⟨hu_mem0, memAnisotropicW1p_iff.2 ⟨fun _ ↦ by norm_num, ?_⟩⟩
  intro i
  have hmem2 : MemLp (partialDeriv i (u2 : W1p volume E 2)) (ENNReal.ofReal 2)
      (volume.restrict E) := by
    rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) from by norm_num]
    exact Lp.memLp _
  exact hmem2.ae_eq (partialDeriv_ofExponentLE_ae h12 i (u2 : W1p volume E 2)).symm

private def dyadicHarmonicTerm {E : Opens E₂} (x₀ : E₂) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x₀ r ⊆ (E : Set E₂)) (k : ℕ) :
    W1p0 (volume : Measure E₂) E 2 :=
  harmonicCoeff k •
    (W1p.ofTestFunctionₗ volume E 2).codRestrict (w1p0Submodule volume E 2).toSubmodule
      W1p.ofTestFunctionₗ_mem_w1p0Submodule (pushTestFunToOpen x₀ hr hball (dyadicTestFun k))

private lemma dyadicHarmonicTerm_coe_sum {E : Opens E₂} (x₀ : E₂) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x₀ r ⊆ (E : Set E₂)) (s : Finset ℕ) :
    ((∑ k ∈ s, dyadicHarmonicTerm x₀ hr hball k : W1p0 (volume : Measure E₂) E 2) :
        W1p (volume : Measure E₂) E 2) =
      W1p.ofTestFunctionₗ volume E 2 (pushTestFunToOpen x₀ hr hball
        (∑ k ∈ s, harmonicCoeff k • dyadicTestFun k)) := by
  let pushₗ := pushTestFunLinear x₀ hr hball
  let lift0 : 𝓓(E, ℝ) →ₗ[ℝ] W1p0 (volume : Measure E₂) E 2 :=
    (W1p.ofTestFunctionₗ volume E 2).codRestrict (w1p0Submodule volume E 2).toSubmodule
      W1p.ofTestFunctionₗ_mem_w1p0Submodule
  have hsum : ∑ k ∈ s, dyadicHarmonicTerm x₀ hr hball k =
      lift0 (pushₗ (∑ k ∈ s, harmonicCoeff k • dyadicTestFun k)) := by
    simp [dyadicHarmonicTerm, pushₗ, pushTestFunLinear, lift0, map_sum, map_smul]
  rw [hsum]
  rfl

private lemma dyadicHarmonicTerm_val_norm_le {E : Opens E₂} (x₀ : E₂) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x₀ r ⊆ (E : Set E₂)) (k : ℕ) :
    ‖W1p0.valueL (dyadicHarmonicTerm x₀ hr hball k)‖ ≤
      r * (2 : ℝ)⁻¹ ^ k * Real.sqrt (∫ x : E₂, (radialAnnulusBump x) ^ 2) := by
  have ha_nonneg : 0 ≤ r * (2 : ℝ)⁻¹ ^ k * Real.sqrt (∫ x : E₂, (radialAnnulusBump x) ^ 2) := by
    positivity
  by_cases hk : 1 ≤ k
  · rw [W1p0.valueL_apply]
    have hw_coe : (dyadicHarmonicTerm x₀ hr hball k : W1p (volume : Measure E₂) E 2) =
        harmonicCoeff k • W1p.ofTestFunctionₗ volume E 2
          (pushTestFunToOpen x₀ hr hball (dyadicTestFun k)) := rfl
    rw [hw_coe, map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (harmonicCoeff_nonneg k), pushTestFun_dyadic_val_norm x₀ hr hball hk]
    exact mul_le_of_le_one_left ha_nonneg (harmonicCoeff_le_one k)
  · have hk0 : k = 0 := by omega
    subst hk0
    have hw0 : dyadicHarmonicTerm x₀ hr hball 0 = 0 := by simp [dyadicHarmonicTerm, harmonicCoeff]
    rw [hw0, map_zero, norm_zero]
    exact ha_nonneg

private def dyadicHarmonicPartialSum {E : Opens E₂} (x₀ : E₂) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x₀ r ⊆ (E : Set E₂)) (n : ℕ) :
    W1p0 (volume : Measure E₂) E 2 :=
  ∑ k ∈ Finset.range n, dyadicHarmonicTerm x₀ hr hball k

private lemma dyadicHarmonicPartialSum_sub_of_le {E : Opens E₂} (x₀ : E₂) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x₀ r ⊆ (E : Set E₂)) {n m : ℕ} (hnm : n ≤ m) :
    dyadicHarmonicPartialSum x₀ hr hball m - dyadicHarmonicPartialSum x₀ hr hball n =
      ∑ k ∈ Finset.Ico n m, dyadicHarmonicTerm x₀ hr hball k :=
  (Finset.sum_Ico_eq_sub _ hnm).symm

private lemma dyadicHarmonicPartialSum_coe {E : Opens E₂} (x₀ : E₂) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x₀ r ⊆ (E : Set E₂)) (n : ℕ) :
    ((dyadicHarmonicPartialSum x₀ hr hball n : W1p0 (volume : Measure E₂) E 2) :
        W1p (volume : Measure E₂) E 2) =
      W1p.ofTestFunctionₗ volume E 2 (pushTestFunToOpen x₀ hr hball
        (∑ k ∈ Finset.range n, harmonicCoeff k • dyadicTestFun k)) :=
  dyadicHarmonicTerm_coe_sum x₀ hr hball (Finset.range n)

private lemma exists_dyadicHarmonic_w1p0 {E : Opens E₂} (x₀ : E₂) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x₀ r ⊆ (E : Set E₂)) :
    ∃ u2 : W1p0 (volume : Measure E₂) E 2,
      Tendsto (dyadicHarmonicPartialSum x₀ hr hball) atTop (𝓝 u2) := by
  let Cval : ℝ := ∫ x : E₂, (radialAnnulusBump x) ^ 2
  let Cgrad : ℝ := ∫ x : E₂, ‖fderiv ℝ radialAnnulusBump x‖ ^ 2
  let a_val : ℕ → ℝ := fun k ↦ r * (2 : ℝ)⁻¹ ^ k * Real.sqrt Cval
  let a_grad : ℕ → ℝ := fun k ↦ harmonicCoeff k ^ 2 * Cgrad
  have ha_val_nonneg : ∀ k : ℕ, 0 ≤ a_val k := fun k ↦ by dsimp [a_val]; positivity
  have ha_grad_nonneg : ∀ k : ℕ, 0 ≤ a_grad k := fun k ↦
    mul_nonneg (sq_nonneg _) baseBump_grad_sq_pos.le
  have hs_val : Summable a_val :=
    ((summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)).mul_left
      (r * Real.sqrt Cval)).congr fun k ↦ by dsimp [a_val]; ring
  have hs_grad : Summable a_grad := summable_harmonicCoeff_sq.mul_right Cgrad
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_)
  obtain ⟨N₁, hN₁⟩ :=
    Metric.cauchySeq_iff'.1 hs_val.hasSum.tendsto_sum_nat.cauchySeq (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ :=
    Metric.cauchySeq_iff'.1 hs_grad.hasSum.tendsto_sum_nat.cauchySeq (ε ^ 2 / 2) (by positivity)
  refine ⟨max N₁ N₂, fun m hm ↦ ?_⟩
  have hm1 : N₁ ≤ m := (le_max_left N₁ N₂).trans hm
  have hm2 : N₂ ≤ m := (le_max_right N₁ N₂).trans hm
  let d : W1p0 (volume : Measure E₂) E 2 :=
    dyadicHarmonicPartialSum x₀ hr hball m - dyadicHarmonicPartialSum x₀ hr hball (max N₁ N₂)
  have hdiff : d = ∑ k ∈ Finset.Ico (max N₁ N₂) m, dyadicHarmonicTerm x₀ hr hball k :=
    dyadicHarmonicPartialSum_sub_of_le x₀ hr hball hm
  have hval_diff : ‖W1p.value (d : W1p (volume : Measure E₂) E 2)‖ < ε / 2 := by
    let valL := W1p0.valueL (mu := (volume : Measure E₂)) (Omega := E) (p := 2)
    have hv_eq : valL d =
        ∑ k ∈ Finset.Ico (max N₁ N₂) m, valL (dyadicHarmonicTerm x₀ hr hball k) :=
      (congrArg valL hdiff).trans (map_sum valL _ _)
    rw [← W1p0.valueL_apply d, hv_eq]
    calc ‖∑ k ∈ Finset.Ico (max N₁ N₂) m, W1p0.valueL (dyadicHarmonicTerm x₀ hr hball k)‖
        ≤ ∑ k ∈ Finset.Ico (max N₁ N₂) m, ‖W1p0.valueL (dyadicHarmonicTerm x₀ hr hball k)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ico (max N₁ N₂) m, a_val k :=
          Finset.sum_le_sum fun k _ ↦ dyadicHarmonicTerm_val_norm_le x₀ hr hball k
      _ ≤ ∑ k ∈ Finset.Ico N₁ m, a_val k :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Ico_subset_Ico_left (le_max_left N₁ N₂)) fun k _ _ ↦ ha_val_nonneg k
      _ < ε / 2 := by
          have hd := hN₁ m hm1
          rw [Real.dist_eq, ← Finset.sum_Ico_eq_sub a_val hm1,
            abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ ha_val_nonneg k)] at hd
          exact hd
  have hgrad_diff : ‖W1p.gradient (d : W1p (volume : Measure E₂) E 2)‖ ^ 2 < ε ^ 2 / 2 := by
    have hcoe_eq : (d : W1p (volume : Measure E₂) E 2) =
        W1p.ofTestFunctionₗ volume E 2 (pushTestFunToOpen x₀ hr hball
          (∑ k ∈ Finset.Ico (max N₁ N₂) m, harmonicCoeff k • dyadicTestFun k)) :=
      (congrArg Subtype.val hdiff).trans
        (dyadicHarmonicTerm_coe_sum x₀ hr hball (Finset.Ico (max N₁ N₂) m))
    rw [hcoe_eq, pushTestFun_harmonic_grad_sq x₀ hr hball (Finset.Ico (max N₁ N₂) m),
      Finset.sum_mul]
    calc ∑ k ∈ Finset.Ico (max N₁ N₂) m, a_grad k
        ≤ ∑ k ∈ Finset.Ico N₂ m, a_grad k :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Ico_subset_Ico_left (le_max_right N₁ N₂)) fun k _ _ ↦ ha_grad_nonneg k
      _ < ε ^ 2 / 2 := by
          have hd := hN₂ m hm2
          rw [Real.dist_eq, ← Finset.sum_Ico_eq_sub a_grad hm2,
            abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ ha_grad_nonneg k)] at hd
          exact hd
  rw [dist_eq_norm]
  change ‖d‖ < ε
  have hsq : ‖d‖ ^ 2 =
      ‖W1p.value (d : W1p (volume : Measure E₂) E 2)‖ ^ 2 +
        ‖W1p.gradient (d : W1p (volume : Measure E₂) E 2)‖ ^ 2 :=
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq _
  have hv_sq : ‖W1p.value (d : W1p (volume : Measure E₂) E 2)‖ ^ 2 < (ε / 2) ^ 2 :=
    pow_lt_pow_left₀ hval_diff (norm_nonneg _) two_ne_zero
  nlinarith [norm_nonneg d]

/-- **Single-function $L^q$-divergence in $W^{1,(2,2)}_0(E)$** (`N = 2`, `p = (2, 2)`):
on every nonempty bounded open set `E ⊆ EuclideanSpace ℝ (Fin 2)`, there exists a single
function `u_∞ ∈ W^{1,(2,2)}_0(E)` with finite gradient norms
`‖∂_0 u_∞‖_{L^2(E)}, ‖∂_1 u_∞‖_{L^2(E)} < ∞` such that
`|E|^{-1 / q} ‖u_∞‖_{L^q(E)} → +∞` as `q → ∞`. -/
theorem exists_anisotropicW1p0_tendsto_atTop
    {E : Opens (EuclideanSpace ℝ (Fin 2))}
    (hEne : (E : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hEb : Bornology.IsBounded (E : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) E 1,
      MemAnisotropicW1p0 E (fun _ ↦ (2 : ℝ)) u ∧
      Tendsto (fun q : ℝ ↦
        ((volume (E : Set (EuclideanSpace ℝ (Fin 2)))) ^ (-(1 / q)) *
          eLpNorm (W1p.value u) (ENNReal.ofReal q) (volume.restrict E)).toReal)
        atTop atTop := by
  obtain ⟨x₀, r, hr, hball⟩ := exists_ball_subset_open hEne
  have hvol_E_pos : 0 < volume (E : Set E₂) := E.isOpen.measure_pos volume hEne
  have hvol_E_top : volume (E : Set E₂) ≠ ⊤ := hEb.measure_lt_top.ne
  have hvol_pos_real : 0 < (volume (E : Set E₂)).toReal :=
    ENNReal.toReal_pos hvol_E_pos.ne' hvol_E_top
  have : IsFiniteMeasure ((volume : Measure E₂).restrict E) :=
    isFiniteMeasure_restrict.2 hvol_E_top
  obtain ⟨u2, hu2⟩ := exists_dyadicHarmonic_w1p0 x₀ hr hball
  have h12 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  let u : W1p (volume : Measure E₂) E 1 := W1p.ofExponentLE h12 (u2 : W1p (volume : Measure E₂) E 2)
  refine ⟨u, w1p_ofExponentLE12_mem_anisotropicW1p0 u2, ?_⟩
  have hS_val_ae : ∀ n : ℕ,
      (W1p.value (dyadicHarmonicPartialSum x₀ hr hball n : W1p volume E 2) : E₂ → ℝ) =ᵐ[
          volume.restrict E]
        fun y ↦ ∑ k ∈ Finset.range n,
          harmonicCoeff k * dyadicBumpFun k (scaleToUnitDisk x₀ r y) := fun n ↦ by
    rw [dyadicHarmonicPartialSum_coe x₀ hr hball n]
    refine (W1p.value_ofTestFunctionₗ_ae _).trans (Filter.Eventually.of_forall fun y ↦ ?_)
    change (∑ k ∈ Finset.range n, harmonicCoeff k • dyadicTestFun k : 𝓓(unitDisk, ℝ))
        (scaleToUnitDisk x₀ r y) = _
    simp only [FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦
      congrFun (harmonicCoeff_dyadic_coe k) (scaleToUnitDisk x₀ r y)
  obtain ⟨ns, hns, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp
      ((W1p0.valueL.continuous.tendsto u2).comp hu2)).exists_seq_tendsto_ae
  have hu_val : ⇑(W1p.value u) = ⇑(W1p.value (u2 : W1p volume E 2)) := by
    dsimp [u]; rw [← W1p.ofExponentLEL_apply, W1p.value_ofExponentLEL, Lp.coeFn_ofExponentLEL]
  have hu_ge_sum : ∀ N : ℕ, ∀ᵐ y ∂volume.restrict E,
      ∑ k ∈ Finset.range N, harmonicCoeff k * dyadicBumpFun k (scaleToUnitDisk x₀ r y) ≤
        W1p.value u y := fun N ↦ by
    filter_upwards [ae_all_iff.2 hS_val_ae, hns_ae] with y hy_S hy_lim
    rw [hu_val, ← W1p0.valueL_apply u2]
    refine ge_of_tendsto hy_lim ?_
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    rw [Function.comp_apply, W1p0.valueL_apply, hy_S (ns m)]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (hm.trans (hns.id_le m))) fun k _ _ ↦ ?_
    exact mul_nonneg (harmonicCoeff_nonneg k) (dyadicBumpFun_nonneg k _)
  have hu_q_ne_top : ∀ q : ℝ, 3 ≤ q →
      eLpNorm (W1p.value u) (ENNReal.ofReal q) (volume.restrict E) ≠ ⊤ := fun q hq ↦ by
    let q_nn : ℝ≥0 := Real.toNNReal q
    have hq_coe : (q_nn : ℝ) = q := Real.coe_toNNReal q (by linarith)
    have hq_enn : (q_nn : ℝ≥0∞) = ENNReal.ofReal q := rfl
    have hpq : (2 : ℝ≥0∞) ≤ q_nn := by
      rw [hq_enn, ← ENNReal.ofReal_ofNat]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    let δ : ℝ := (2 : ℝ≥0∞).toReal⁻¹ - (q_nn : ℝ)⁻¹
    have hδn : δ < (Module.finrank ℝ E₂ : ℝ)⁻¹ := by
      rw [finrank_euclideanSpace_fin, Nat.cast_ofNat]
      dsimp [δ]
      rw [ENNReal.toReal_ofNat, hq_coe]
      have hq_inv : 0 < q⁻¹ := inv_pos.2 (by linarith)
      linarith
    have hbound := W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt
      (p := 2) hvol_E_top hpq rfl hδn u2.property
    rw [hu_val, ← hq_enn]
    refine (hbound.trans_lt ?_).ne
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_) eNorm_lt_top
    exact ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.2 hδn.le) hvol_E_top
  rw [Filter.tendsto_atTop_atTop]
  intro B
  let M : ℕ := Nat.ceil (Real.exp (2 * max B 1)) + 1
  have hharm_ge : 2 * max B 1 ≤ (harmonic M : ℝ) := by
    have hexp : Real.exp (2 * max B 1) ≤ ↑(M + 1) := by
      dsimp [M]; push_cast; linarith [Nat.le_ceil (Real.exp (2 * max B 1))]
    calc 2 * max B 1 = Real.log (Real.exp (2 * max B 1)) := (Real.log_exp _).symm
      _ ≤ Real.log ↑(M + 1) := Real.log_le_log (Real.exp_pos _) hexp
      _ ≤ (harmonic M : ℝ) := log_add_one_le_harmonic M
  have hharm_nonneg : 0 ≤ (harmonic M : ℝ) := by linarith [le_max_right B 1]
  let ρ : ℝ := r * (2 : ℝ)⁻¹ ^ (M + 1)
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hρ_lt : ρ < r := by
    dsimp [ρ]
    calc r * (2 : ℝ)⁻¹ ^ (M + 1) < r * 1 :=
          mul_lt_mul_of_pos_left (pow_lt_one₀ (by positivity) (by norm_num) (by omega)) hr
      _ = r := mul_one r
  have hball_ρ : Metric.ball x₀ ρ ⊆ (E : Set E₂) :=
    (Metric.ball_subset_ball hρ_lt.le).trans hball
  have hvol_ρ : volume (Metric.ball x₀ ρ) = ENNReal.ofReal (Real.pi * ρ ^ 2) := by
    rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow hρ_pos.le,
      ← ENNReal.ofReal_mul (by positivity), mul_comm]
  have hratio_pos : 0 < Real.pi * ρ ^ 2 / (volume (E : Set E₂)).toReal := by positivity
  have htend_q :
      Tendsto (fun q : ℝ ↦ (Real.pi * ρ ^ 2 / (volume (E : Set E₂)).toReal) ^ (1 / q))
        atTop (𝓝 1) := by
    have hexp : Tendsto (fun q : ℝ ↦ 1 / q) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hcont := (Real.continuousAt_const_rpow
      (a := Real.pi * ρ ^ 2 / (volume (E : Set E₂)).toReal) (b := 0) hratio_pos.ne').tendsto
    rw [Real.rpow_zero] at hcont
    exact hcont.comp hexp
  obtain ⟨Q₀, hQ₀⟩ := Filter.eventually_atTop.1
    (htend_q.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  refine ⟨max Q₀ 3, fun q hq ↦ ?_⟩
  have hq_geQ₀ : Q₀ ≤ q := (le_max_left Q₀ 3).trans hq
  have hq_ge3 : 3 ≤ q := (le_max_right Q₀ 3).trans hq
  have hq_pos : 0 < q := by linarith
  have hu_ge_ball : ∀ᵐ y ∂volume.restrict (Metric.ball x₀ ρ),
      (harmonic M : ℝ) ≤ W1p.value u y := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hball_ρ (hu_ge_sum (M + 1)),
      ae_restrict_mem measurableSet_ball] with y hy_sum hy_ball
    refine le_trans ?_ hy_sum
    have hnorm_scale : ‖scaleToUnitDisk x₀ r y‖ < (2 : ℝ)⁻¹ ^ (M + 1) := by
      have hsc : scaleToUnitDisk x₀ r y = r⁻¹ • (y - x₀) := by
        ext i; simp [scaleToUnitDisk]; ring
      rw [hsc, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
      rw [Metric.mem_ball, dist_eq_norm] at hy_ball
      calc r⁻¹ * ‖y - x₀‖ < r⁻¹ * (r * (2 : ℝ)⁻¹ ^ (M + 1)) :=
            mul_lt_mul_of_pos_left hy_ball (inv_pos.2 hr)
        _ = (2 : ℝ)⁻¹ ^ (M + 1) := inv_mul_cancel_left₀ hr.ne' _
    have hterm : ∀ k ∈ Finset.Icc 1 M,
        harmonicCoeff k * dyadicBumpFun k (scaleToUnitDisk x₀ r y) = (k : ℝ)⁻¹ := fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
      have hkM : k + 1 ≤ M + 1 := Nat.add_le_add_right (Finset.mem_Icc.1 hk).2 1
      have hpow : (2 : ℝ)⁻¹ ^ (M + 1) ≤ (2 : ℝ)⁻¹ ^ (k + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hkM
      rw [show harmonicCoeff k = (k : ℝ)⁻¹ by simp [harmonicCoeff, hk1],
        dyadicBumpFun_eq_one_of_norm_le k (hnorm_scale.le.trans hpow), mul_one]
    have hsub : Finset.Icc 1 M ⊆ Finset.range (M + 1) := fun k hk ↦
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_Icc.1 hk).2)
    calc (harmonic M : ℝ) = ∑ k ∈ Finset.Icc 1 M, (k : ℝ)⁻¹ := by
          simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      _ = ∑ k ∈ Finset.Icc 1 M, harmonicCoeff k * dyadicBumpFun k (scaleToUnitDisk x₀ r y) :=
          (Finset.sum_congr rfl hterm).symm
      _ ≤ ∑ k ∈ Finset.range (M + 1),
            harmonicCoeff k * dyadicBumpFun k (scaleToUnitDisk x₀ r y) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
            mul_nonneg (harmonicCoeff_nonneg k) (dyadicBumpFun_nonneg k _)
  have hnorm_lower :
      ENNReal.ofReal (harmonic M : ℝ) * volume (Metric.ball x₀ ρ) ^ (1 / q) ≤
        eLpNorm (W1p.value u) (ENNReal.ofReal q) (volume.restrict E) := by
    calc ENNReal.ofReal (harmonic M : ℝ) * volume (Metric.ball x₀ ρ) ^ (1 / q)
        = eLpNorm (fun _ : E₂ ↦ (harmonic M : ℝ)) (ENNReal.ofReal q)
            (volume.restrict (Metric.ball x₀ ρ)) := by
          rw [eLpNorm_const' (harmonic M : ℝ) (ENNReal.ofReal_pos.2 hq_pos).ne'
            ENNReal.ofReal_ne_top, Measure.restrict_apply_univ, ENNReal.toReal_ofReal hq_pos.le,
            Real.eNorm_eq_ofReal_abs, abs_of_nonneg hharm_nonneg]
      _ ≤ eLpNorm (W1p.value u) (ENNReal.ofReal q) (volume.restrict (Metric.ball x₀ ρ)) := by
          refine eLpNorm_mono_ae aestronglyMeasurable_const ?_
          filter_upwards [hu_ge_ball] with y hy
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hharm_nonneg,
            abs_of_nonneg (hharm_nonneg.trans hy)]
          exact hy
      _ ≤ eLpNorm (W1p.value u) (ENNReal.ofReal q) (volume.restrict E) :=
          eLpNorm_mono_measure _ (Measure.restrict_mono hball_ρ le_rfl)
  have hvol_neg_eq : (volume (E : Set E₂)) ^ (-(1 / q)) =
      ENNReal.ofReal ((volume (E : Set E₂)).toReal ^ (-(1 / q))) := by
    rw [← ENNReal.ofReal_rpow_of_pos hvol_pos_real, ENNReal.ofReal_toReal hvol_E_top]
  have hlhs_top :
      (volume (E : Set E₂)) ^ (-(1 / q)) *
          eLpNorm (W1p.value u) (ENNReal.ofReal q) (volume.restrict E) ≠ ⊤ := by
    refine ENNReal.mul_ne_top ?_ (hu_q_ne_top q hq_ge3)
    rw [hvol_neg_eq]
    exact ENNReal.ofReal_ne_top
  have hprod_lower :
      ENNReal.ofReal
          ((harmonic M : ℝ) * (Real.pi * ρ ^ 2 / (volume (E : Set E₂)).toReal) ^ (1 / q)) ≤
        (volume (E : Set E₂)) ^ (-(1 / q)) *
          eLpNorm (W1p.value u) (ENNReal.ofReal q) (volume.restrict E) := by
    calc ENNReal.ofReal
          ((harmonic M : ℝ) * (Real.pi * ρ ^ 2 / (volume (E : Set E₂)).toReal) ^ (1 / q))
        = (volume (E : Set E₂)) ^ (-(1 / q)) *
            (ENNReal.ofReal (harmonic M : ℝ) * volume (Metric.ball x₀ ρ) ^ (1 / q)) := by
          rw [hvol_neg_eq, hvol_ρ,
            ENNReal.ofReal_rpow_of_pos (mul_pos Real.pi_pos (pow_pos hρ_pos 2)),
            ← ENNReal.ofReal_mul hharm_nonneg, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.div_rpow (by positivity) hvol_pos_real.le, Real.rpow_neg hvol_pos_real.le,
            div_eq_mul_inv]
          ring
      _ ≤ (volume (E : Set E₂)) ^ (-(1 / q)) *
            eLpNorm (W1p.value u) (ENNReal.ofReal q) (volume.restrict E) := by
          gcongr
  have hreal_lower :
      (harmonic M : ℝ) * (Real.pi * ρ ^ 2 / (volume (E : Set E₂)).toReal) ^ (1 / q) ≤
        ((volume (E : Set E₂)) ^ (-(1 / q)) *
          eLpNorm (W1p.value u) (ENNReal.ofReal q) (volume.restrict E)).toReal := by
    have h := ENNReal.toReal_mono hlhs_top hprod_lower
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  calc B ≤ max B 1 := le_max_left B 1
    _ = (2 * max B 1) * (1 / 2) := by ring
    _ ≤ (harmonic M : ℝ) * (Real.pi * ρ ^ 2 / (volume (E : Set E₂)).toReal) ^ (1 / q) :=
        mul_le_mul hharm_ge (hQ₀ q hq_geQ₀) (by norm_num) hharm_nonneg
    _ ≤ ((volume (E : Set E₂)) ^ (-(1 / q)) *
          eLpNorm (W1p.value u) (ENNReal.ofReal q) (volume.restrict E)).toReal := hreal_lower

end TroisiSharpness

end Sobolev

end
