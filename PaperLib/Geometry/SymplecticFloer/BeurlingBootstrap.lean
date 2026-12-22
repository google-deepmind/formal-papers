/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Sobolev.Local.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.BumpFunction.HolderApproximation
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Complex.Pompeiu.Holder.Beurling
import TauCeti.Analysis.Complex.Pompeiu.Weak
import TauCeti.Analysis.Complex.Wirtinger.Beurling.Cauchy
import TauCeti.Analysis.Holder.Inclusion
import TauCeti.Analysis.Holder.Product
import TauCeti.Analysis.Holder.Rescaling
import TauCeti.Analysis.Sobolev.Local.ChangeOfVariables
import TauCeti.Analysis.Sobolev.Local.Morrey
import TauCeti.Analysis.Sobolev.Local.SmoothCoefficients
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear

/-!
# Complex Beurling elliptic bootstrap for `W^{1,p}_loc` pseudoholomorphic curves

This module proves the core interior `W^{1,p}_loc → C^∞` (`2 < p < ∞`) elliptic bootstrap on
`EuclideanSpace ℂ (Fin n)` at any point where the smooth almost complex structure `J` agrees with
multiplication by `i`. The bootstrap proceeds inductively from `C^{k,α}` to `C^{k+1,α}` via the
matrix Beltrami formulation, `C^{k,α}` Schauder contraction using the cutoff Beurling operator,
`L^p` uniqueness via the Calderón–Zygmund Beurling identity, and the distributional Cauchy
representation.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Convolution ENNReal NNReal BoundedContinuousFunction SchwartzMap

namespace TauCeti

/-! ### Section 1: Beurling identities for weak derivatives and Hölder sources -/

section BeurlingIdentities

/-- Multiplication by `I` as a real continuous linear map on a complex normed space. -/
private def iCLM (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] : F →L[ℝ] F :=
  ((I : ℂ) • ContinuousLinearMap.id ℂ F).restrictScalars ℝ

@[simp]
private theorem iCLM_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] (v : F) : iCLM F v = I • v := rfl

/-- Multiplication by `2⁻¹ : ℂ` as a real continuous linear map on a complex normed space. -/
private def halfCLM (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] : F →L[ℝ] F :=
  (((2 : ℂ)⁻¹ : ℂ) • ContinuousLinearMap.id ℂ F).restrictScalars ℝ

@[simp]
private theorem halfCLM_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] (v : F) : halfCLM F v = (2 : ℂ)⁻¹ • v := rfl

/-- The real continuous linear map `L ↦ (2 : ℂ)⁻¹ • (L 1 + I • L I)` extracting `\bar∂`. -/
private def conjWirtingerOne (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] : (ℂ →L[ℝ] F) →L[ℝ] F :=
  (halfCLM F).comp (ContinuousLinearMap.apply ℝ F (1 : ℂ) +
    (iCLM F).comp (ContinuousLinearMap.apply ℝ F I))

@[simp]
private theorem conjWirtingerOne_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] (L : ℂ →L[ℝ] F) :
    conjWirtingerOne F L = (2 : ℂ)⁻¹ • (L 1 + I • L I) := rfl

private theorem conjWirtingerOne_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] (f : ℂ → F) (z : ℂ) :
    conjWirtingerOne F (fderiv ℝ f z) = conjWirtingerDeriv f z 1 := by
  cases NormedSpace.restrictScalars_eq (𝕜 := ℝ) (𝕜' := ℂ) (E := F)
  rw [conjWirtingerOne_apply, conjWirtingerDeriv_apply]
  simp only [smul_eq_mul, mul_one]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F]

/-- For a compactly supported function `v : ℂ → F` with global weak derivative `D ∈ L^p(ℂ)`
(`1 < p < ∞`), the `L^p` Beurling operator sends `\bar∂ D` to `∂ D`. -/
private theorem beurlingLp_conjWirtinger_eq_wirtinger_of_hasWeakFDerivOn
    {v : ℂ → F} {D : ℂ → ℂ →L[ℝ] F} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (hvc : HasCompactSupport v)
    (hvD : HasWeakFDerivOn volume ⊤ v D) (hDp : MemLp D p volume) :
    beurlingLp p hp hp_top
        (((conjWirtingerOne F).comp_memLp' hDp).toLp fun z ↦ conjWirtingerOne F (D z)) =
      ((wirtingerOne.comp_memLp' hDp).toLp fun z ↦ wirtingerOne (D z)) := by
  cases NormedSpace.restrictScalars_eq (𝕜 := ℝ) (𝕜' := ℂ) (E := F)
  have hv_loc : LocallyIntegrable v volume := by
    simpa [locallyIntegrableOn_univ] using hvD.locallyIntegrableOn
  have hD_loc : LocallyIntegrable D volume := by
    simpa [locallyIntegrableOn_univ] using hvD.locallyIntegrableOn_deriv
  let ρ : ℕ → ContDiffBump (0 : ℂ) := fun n ↦ ContDiffBump.shrinking zero_lt_one n
  have hρ_tendsto : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking zero_lt_one
  let vn : ℕ → ℂ → F := fun n ↦
    v ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (ρ n).normed volume
  have hvn_eq (n : ℕ) : vn n = (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v :=
    convolution_flip (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
  have hvn_smooth (n : ℕ) : ContDiff ℝ ∞ (vn n) := by
    rw [hvn_eq n]
    exact (ρ n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (ρ n).contDiff_normed hv_loc
  have hvn_cpt (n : ℕ) : HasCompactSupport (vn n) := by
    rw [hvn_eq n]
    exact (ρ n).hasCompactSupport_normed.convolution _ hvc
  let Φ : ℕ → 𝓢(ℂ, F) := fun n ↦ (hvn_cpt n).toSchwartzMap (hvn_smooth n)
  have hΦ_coe (n : ℕ) : ⇑(Φ n) = vn n := funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  have hDvn (n : ℕ) (z : ℂ) :
      fderiv ℝ (vn n) z =
        ((ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] D) z := by
    rw [hvD.fderiv_convolution_right hv_loc hD_loc ((ρ n).normed volume)
      (ρ n).contDiff_normed (ρ n).hasCompactSupport_normed z (fun _ _ ↦ trivial)]
    exact congrFun (convolution_flip (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)) z
  have hconv_clm (L : (ℂ →L[ℝ] F) →L[ℝ] F) (n : ℕ) (z : ℂ) :
      L (((ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] D) z) =
        ((ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun w ↦ L (D w))) z := by
    have hint : Integrable (fun t ↦ (ρ n).normed volume t • D (z - t)) volume := by
      simpa only [ContinuousLinearMap.lsmul_apply] using
        (((ρ n).hasCompactSupport_normed (μ := volume)).convolutionExists_left (μ := volume)
          (ContinuousLinearMap.lsmul ℝ ℝ) (ρ n).continuous_normed hD_loc z).integrable
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
    rw [← L.integral_comp_comm hint]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp
  have hbar_fn (n : ℕ) :
      ⇑(SchwartzMap.conjWirtingerDerivCLM F (Φ n)) =
        ((ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun w ↦ conjWirtingerOne F (D w))) := by
    funext z
    rw [SchwartzMap.conjWirtingerDerivCLM_apply, hΦ_coe, ← conjWirtingerOne_fderiv, hDvn n z,
      hconv_clm]
  have hwir_fn (n : ℕ) :
      ⇑(SchwartzMap.wirtingerDerivCLM F (Φ n)) =
        ((ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun w ↦ wirtingerOne (D w))) := by
    funext z
    rw [SchwartzMap.wirtingerDerivCLM_apply, hΦ_coe,
      congrFun (wirtingerDeriv_one_eq_comp (vn n)) z, Function.comp_apply, hDvn n z, hconv_clm]
  have h_bar_memLp : MemLp (fun w ↦ conjWirtingerOne F (D w)) p volume :=
    (conjWirtingerOne F).comp_memLp' hDp
  have h_wir_memLp : MemLp (fun w ↦ wirtingerOne (D w)) p volume :=
    (wirtingerOne (F := F)).comp_memLp' hDp
  have h_tendsto_bar :
      Tendsto (fun n ↦ (SchwartzMap.conjWirtingerDerivCLM F (Φ n)).toLp p volume)
        atTop (𝓝 (h_bar_memLp.toLp _)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have h := tendsto_eLpNorm_normed_convolution_sub (E := ℂ) (F := F) (mu := volume)
      hp_top hρ_tendsto h_bar_memLp
    refine h.congr fun n ↦ eLpNorm_congr_ae ?_
    filter_upwards [(SchwartzMap.conjWirtingerDerivCLM F (Φ n)).coeFn_toLp (p := p)
        (zero_lt_one.trans hp).ne' volume,
      h_bar_memLp.coeFn_toLp] with z hz₁ hz₂
    rw [Pi.sub_apply, Pi.sub_apply, hz₁, hz₂, hbar_fn n]
  have h_tendsto_wir :
      Tendsto (fun n ↦ (SchwartzMap.wirtingerDerivCLM F (Φ n)).toLp p volume)
        atTop (𝓝 (h_wir_memLp.toLp _)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have h := tendsto_eLpNorm_normed_convolution_sub (E := ℂ) (F := F) (mu := volume)
      hp_top hρ_tendsto h_wir_memLp
    refine h.congr fun n ↦ eLpNorm_congr_ae ?_
    filter_upwards [(SchwartzMap.wirtingerDerivCLM F (Φ n)).coeFn_toLp (p := p)
        (zero_lt_one.trans hp).ne' volume,
      h_wir_memLp.coeFn_toLp] with z hz₁ hz₂
    rw [Pi.sub_apply, Pi.sub_apply, hz₁, hz₂, hwir_fn n]
  have h_tendsto_B := ((beurlingLp (F := F) p hp hp_top).continuous.tendsto _).comp h_tendsto_bar
  have h_eq (n : ℕ) :
      beurlingLp p hp hp_top ((SchwartzMap.conjWirtingerDerivCLM F (Φ n)).toLp p volume) =
        (SchwartzMap.wirtingerDerivCLM F (Φ n)).toLp p volume :=
    beurlingLp_toLp_conjWirtingerDerivCLM hp hp_top (Φ n)
  exact tendsto_nhds_unique (h_tendsto_B.congr fun n ↦ h_eq n) h_tendsto_wir

/-- For a compactly supported `α`-Hölder source `f : ℂ → F` (`0 < α < 1`) with finite-dimensional
complex Hilbert target `F`, the classical Wirtinger derivative `∂ (T f) (·) 1` agrees a.e. with
`beurlingLp p f` for every `1 < p < ∞`. -/
private theorem wirtingerDeriv_cauchyTransform_ae_eq_beurlingLp_of_holderWith
    [FiniteDimensional ℂ F] {f : ℂ → F} {H α : ℝ≥0} {r : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hr : 0 ≤ r) (hfH : HolderWith H α f)
    (hs : Function.support f ⊆ closedBall 0 r) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (hfp : MemLp f p volume) :
    (fun w ↦ wirtingerDeriv (cauchyTransform f) w 1) =ᵐ[volume]
      beurlingLp p hp hp_top (hfp.toLp f) := by
  cases NormedSpace.restrictScalars_eq (𝕜 := ℝ) (𝕜' := ℂ) (E := F)
  have hfc : Continuous f := hfH.continuous hα
  have hfcpt : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r) hs
  obtain ⟨M₀, hM₀⟩ := hfc.norm.bddAbove_range_of_hasCompactSupport hfcpt.norm
  let M : ℝ≥0 := (max M₀ 0).toNNReal
  have hM (x : ℂ) : ‖f x‖ ≤ M := by
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    exact (hM₀ ⟨x, rfl⟩).trans (le_max_left _ _)
  obtain ⟨g, hgs, hgsupp, hgH, hgM, hgunif⟩ :=
    exists_contDiff_support_subset_holderWith_tendstoUniformly hα hfH hM hs
  have hgcpt (n : ℕ) : HasCompactSupport (g n) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (r + 1)) (hgsupp n)
  have hgp (n : ℕ) : MemLp (g n) p volume :=
    (hgs n).continuous.memLp_of_hasCompactSupport (hgcpt n)
  have h_sup : Tendsto (fun n ↦ ⨆ x : ℂ, ‖g n x - f x‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Metric.tendstoUniformly_iff.mp hgunif (ε / 2) (half_pos hε))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _)]
    refine (ciSup_le fun x ↦ ?_).trans_lt (half_lt_self hε)
    simpa [dist_eq_norm'] using (hN n hn x).le
  have h_bdd (n : ℕ) : BddAbove (range fun x : ℂ ↦ ‖g n x - f x‖) :=
    ⟨2 * (M : ℝ), by rintro _ ⟨y, rfl⟩; exact (norm_sub_le _ _).trans (by
      have := hgM n y; have := hM y; linarith)⟩
  -- `g n → f` in `L^p(ℂ)`.
  have h_tendsto_Lp : Tendsto (fun n ↦ (hgp n).toLp (g n)) atTop (𝓝 (hfp.toLp f)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hvol : volume (closedBall (0 : ℂ) (r + 1)) < (∞ : ℝ≥0∞) := measure_closedBall_lt_top
    have h_le (n : ℕ) : eLpNorm (⇑((hgp n).toLp (g n)) - ⇑(hfp.toLp f)) p volume ≤
        ENNReal.ofReal (⨆ x : ℂ, ‖g n x - f x‖) *
          volume (closedBall (0 : ℂ) (r + 1)) ^ (1 / p.toReal) := by
      have hae : ⇑((hgp n).toLp (g n)) - ⇑(hfp.toLp f) =ᵐ[volume]
          (closedBall (0 : ℂ) (r + 1)).indicator (fun x ↦ g n x - f x) := by
        filter_upwards [(hgp n).coeFn_toLp, hfp.coeFn_toLp] with x hx₁ hx₂
        rw [Pi.sub_apply, hx₁, hx₂]
        by_cases hx : x ∈ closedBall (0 : ℂ) (r + 1)
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx]
          have h1 : g n x = 0 := Function.notMem_support.mp fun h ↦ hx (hgsupp n h)
          have h2 : f x = 0 := Function.notMem_support.mp fun h ↦
            hx (closedBall_subset_closedBall (by linarith) (hs h))
          simp [h1, h2]
      rw [eLpNorm_congr_ae hae,
        eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_closedBall.nullMeasurableSet]
      have hbd := eLpNorm_le_of_ae_bound (μ := volume.restrict (closedBall (0 : ℂ) (r + 1)))
        (p := p) (f := fun x ↦ g n x - f x) (C := ⨆ x : ℂ, ‖g n x - f x‖)
        ((hgs n).continuous.sub hfc).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ le_ciSup (h_bdd n) x)
      simpa [Measure.restrict_apply_univ, mul_comm, one_div] using hbd
    have h_rhs : Tendsto (fun n ↦ ENNReal.ofReal (⨆ x : ℂ, ‖g n x - f x‖) *
        volume (closedBall (0 : ℂ) (r + 1)) ^ (1 / p.toReal)) atTop (𝓝 0) := by
      have hfin : volume (closedBall (0 : ℂ) (r + 1)) ^ (1 / p.toReal) ≠ (∞ : ℝ≥0∞) :=
        ENNReal.rpow_ne_top_of_nonneg (by positivity) hvol.ne
      simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h_sup) (Or.inr hfin)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_rhs
      (fun _ ↦ zero_le) h_le
  -- `g n → f` in `supportedHolderSubmodule (α / 2) (closedBall 0 (r + 1))` by interpolation.
  let β : ℝ≥0 := α / 2
  have hβ0 : 0 < β := half_pos hα
  have hβα : β ≤ α := div_le_self zero_le (by norm_num)
  have hβ1 : β < 1 := hβα.trans_lt hα1
  have hneg_f : HolderWith H α (fun x ↦ -f x) := fun x y ↦ by
    simpa only [edist_neg_neg] using hfH x y
  have hdiff_holder (n : ℕ) : HolderWith (H + H) α (fun x ↦ g n x - f x) := by
    have h : HolderWith (H + H) α (g n + fun x ↦ -f x) := (hgH n).add hneg_f
    simpa only [Pi.add_def, ← sub_eq_add_neg] using h
  have hdiff_mem (n : ℕ) :
      ∃ d : supportedHolderSubmodule (Y := F) β (closedBall 0 (r + 1)),
        (∀ x, d.val x = g n x - f x) ∧
        ‖d‖ ≤ (⨆ x : ℂ, ‖g n x - f x‖) +
          ((H + H : ℝ≥0) : ℝ) ^ ((β / α : ℝ≥0) : ℝ) *
            (2 * ⨆ x : ℂ, ‖g n x - f x‖) ^ ((1 - β / α : ℝ≥0) : ℝ) := by
    let bcf : ℂ →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ g n x - f x)
      ((hgs n).continuous.sub hfc) (2 * M) (fun x ↦ (norm_sub_le _ _).trans (by
        have := hgM n x; have := hM x; linarith))
    have hbcf_coe : (bcf : ℂ → F) = fun x ↦ g n x - f x :=
      BoundedContinuousFunction.coe_ofNormedAddCommGroup _ _ _ _
    have hbcf_norm : ‖bcf‖ ≤ ⨆ x : ℂ, ‖g n x - f x‖ := by
      refine (BoundedContinuousFunction.norm_le (Real.iSup_nonneg fun _ ↦ norm_nonneg _)).2
        fun x ↦ ?_
      rw [congrFun hbcf_coe x]
      exact le_ciSup (h_bdd n) x
    let ha : HolderSpace α ℂ F := HolderSpace.ofBoundedContinuousFunction bcf
      (by rw [hbcf_coe]; exact (hdiff_holder n).memHolder)
    have hha_apply (x : ℂ) : ha x = g n x - f x := by
      rw [HolderSpace.ofBoundedContinuousFunction_apply, congrFun hbcf_coe x]
    have hinterp := HolderSpace.nnHolderNorm_le_interpolate hβα hα.ne' ha
    have hβ_holder : MemHolder β (bcf : ℂ → F) := by
      have h0 : HolderWith (2 * ‖bcf‖₊) 0 (bcf : ℂ → F) :=
        holderWith_zero_of_nnnorm_le fun x ↦ bcf.nnNorm_coe_le_nnNorm x
      have hθ : β / α + (1 - β / α) = 1 :=
        add_tsub_cancel_of_le (div_le_one_of_le₀ hβα α.coe_nonneg)
      have hexp : α * (β / α) + 0 * (1 - β / α) = β := by
        rw [zero_mul, add_zero, mul_div_cancel₀ _ hα.ne']
      have h0' : HolderWith (H + H) α (bcf : ℂ → F) := by
        rw [hbcf_coe]; exact hdiff_holder n
      have h := h0'.interpolate h0 hθ
      rw [hexp] at h
      exact h.memHolder
    let hb : HolderSpace β ℂ F := HolderSpace.ofBoundedContinuousFunction bcf hβ_holder
    have hhb_apply (x : ℂ) : hb x = g n x - f x := by
      rw [HolderSpace.ofBoundedContinuousFunction_apply, congrFun hbcf_coe x]
    have hsupp_d : hb ∈ supportedHolderSubmodule (Y := F) β (closedBall 0 (r + 1)) := by
      rw [mem_supportedHolderSubmodule_iff]
      intro x hx
      rw [hhb_apply]
      have h1 : g n x = 0 := Function.notMem_support.mp fun h ↦ hx (hgsupp n h)
      have h2 : f x = 0 := Function.notMem_support.mp fun h ↦
        hx (closedBall_subset_closedBall (by linarith) (hs h))
      simp [h1, h2]
    refine ⟨⟨hb, hsupp_d⟩, hhb_apply, ?_⟩
    change ‖hb‖ ≤ _
    rw [HolderSpace.norm_def,
      HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
    have h_nn : (nnHolderNorm β (bcf : ℂ → F) : ℝ) ≤
        ((H + H : ℝ≥0) : ℝ) ^ ((β / α : ℝ≥0) : ℝ) *
          (2 * ⨆ x : ℂ, ‖g n x - f x‖) ^ ((1 - β / α : ℝ≥0) : ℝ) := by
      have heq_fn : (bcf : ℂ → F) = (ha : ℂ → F) :=
        funext fun x ↦ by rw [congrFun hbcf_coe x, hha_apply]
      rw [heq_fn]
      have h1 : (nnHolderNorm β (ha : ℂ → F) : ℝ) ≤
          (nnHolderNorm α (ha : ℂ → F) : ℝ) ^ ((β / α : ℝ≥0) : ℝ) *
            (2 * ‖bcf‖) ^ ((1 - β / α : ℝ≥0) : ℝ) := by
        have hcoe := NNReal.coe_le_coe.2 hinterp
        simpa only [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_ofNat, coe_nnNorm, ha,
          HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction] using hcoe
      have h2 : (nnHolderNorm α (ha : ℂ → F) : ℝ) ≤ (H + H : ℝ≥0) := by
        exact_mod_cast (show HolderWith (H + H) α (ha : ℂ → F) by
          simpa only [funext hha_apply] using hdiff_holder n).nnholderNorm_le
      refine h1.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
      · exact Real.rpow_le_rpow (NNReal.coe_nonneg _) h2 (NNReal.coe_nonneg _)
      · exact Real.rpow_le_rpow (by positivity) (by linarith) (NNReal.coe_nonneg _)
    linarith
  choose d hd_apply hd_norm using hdiff_mem
  have hd_tendsto : Tendsto (fun n ↦ ‖d n‖) atTop (𝓝 0) := by
    have hexp_pos : (0 : ℝ) < ((1 - β / α : ℝ≥0) : ℝ) := by
      have hlt : β / α < 1 := (div_lt_one hα).2 (half_lt_self hα)
      exact NNReal.coe_pos.2 (tsub_pos_of_lt hlt)
    have h_rpow : Tendsto (fun n ↦ (2 * ⨆ x : ℂ, ‖g n x - f x‖) ^ ((1 - β / α : ℝ≥0) : ℝ))
        atTop (𝓝 0) := by
      simpa [Real.zero_rpow hexp_pos.ne'] using
        ((tendsto_const_nhds.mul h_sup).rpow_const (Or.inr hexp_pos.le))
    have h_rhs : Tendsto (fun n ↦ (⨆ x : ℂ, ‖g n x - f x‖) +
        ((H + H : ℝ≥0) : ℝ) ^ ((β / α : ℝ≥0) : ℝ) *
          (2 * ⨆ x : ℂ, ‖g n x - f x‖) ^ ((1 - β / α : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
      simpa using h_sup.add (tendsto_const_nhds.mul h_rpow)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_rhs
      (fun _ ↦ norm_nonneg _) hd_norm
  -- Prove a.e. equality on every `closedBall 0 (N : ℝ)` and take countable union.
  suffices hball : ∀ N : ℕ,
      (fun w ↦ wirtingerDeriv (cauchyTransform f) w 1) =ᵐ[volume.restrict (closedBall 0 (N : ℝ))]
        beurlingLp p hp hp_top (hfp.toLp f) by
    have hcov : (⋃ N : ℕ, closedBall (0 : ℂ) (N : ℝ)) = Set.univ := by
      ext z
      simp only [mem_iUnion, mem_closedBall, dist_zero_right, mem_univ, iff_true]
      exact exists_nat_ge ‖z‖
    have hu : (fun w ↦ wirtingerDeriv (cauchyTransform f) w 1) =ᵐ[
        volume.restrict (⋃ N : ℕ, closedBall (0 : ℂ) (N : ℝ))]
        beurlingLp p hp hp_top (hfp.toLp f) :=
      (ae_restrict_iUnion_iff (μ := volume) (fun N : ℕ ↦ closedBall (0 : ℂ) (N : ℝ)) _).2 hball
    rwa [hcov, Measure.restrict_univ] at hu
  intro N
  have hr1 : 0 ≤ r + 1 := by linarith
  let op := cauchyDerivativeCLM (F := F) (c := 0) hβ0 hβ1 hr1 (Nat.cast_nonneg N)
  have hH_g0 (n : ℕ) : HolderWith H α (iteratedFDeriv ℝ 0 (g n)) := by
    rw [← holderOnWith_univ, holderOnWith_iteratedFDeriv_zero_iff, holderOnWith_univ]
    exact hgH n
  have hH_f0 : HolderWith H α (iteratedFDeriv ℝ 0 f) := by
    rw [← holderOnWith_univ, holderOnWith_iteratedFDeriv_zero_iff, holderOnWith_univ]
    exact hfH
  have h_unif_deriv :
      Tendsto (fun n ↦ ⨆ w : closedBall (0 : ℂ) (N : ℝ),
        ‖wirtingerDeriv (cauchyTransform (g n)) w 1 -
          wirtingerDeriv (cauchyTransform f) w 1‖) atTop (𝓝 0) := by
    have h_op_le (n : ℕ) (w : closedBall (0 : ℂ) (N : ℝ)) :
        ‖wirtingerDeriv (cauchyTransform (g n)) w 1 -
          wirtingerDeriv (cauchyTransform f) w 1‖ ≤ ‖op‖ * ‖d n‖ := by
      have h_sub : cauchyTransform ((d n).val : ℂ → F) =
          fun z ↦ cauchyTransform (g n) z - cauchyTransform f z := by
        funext z
        have h1 : ((d n).val : ℂ → F) = g n + (-f) :=
          funext fun x ↦ by rw [hd_apply n x, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
        have hneg : cauchyTransform (-f) z = -cauchyTransform f z := by
          simp only [cauchyTransform_apply, Pi.neg_apply, smul_neg, integral_neg]
        rw [h1, congrFun (cauchyTransform_add (hgs n).continuous (hgcpt n) hfc.neg hfcpt.neg) z,
          Pi.add_apply, hneg, sub_eq_add_neg]
      have hdg : DifferentiableAt ℝ (cauchyTransform (g n)) (w : ℂ) :=
        ((hgcpt n).contDiff_cauchyTransform_of_holderWith_iteratedFDeriv hα hα1
          (contDiff_zero.2 (hgs n).continuous) (hH_g0 n)).differentiable (by simp) w
      have hdf : DifferentiableAt ℝ (cauchyTransform f) (w : ℂ) :=
        (hfcpt.contDiff_cauchyTransform_of_holderWith_iteratedFDeriv hα hα1
          (contDiff_zero.2 hfc) hH_f0).differentiable (by simp) w
      have hfd_sub : fderiv ℝ (cauchyTransform ((d n).val : ℂ → F)) (w : ℂ) =
          fderiv ℝ (cauchyTransform (g n)) (w : ℂ) - fderiv ℝ (cauchyTransform f) (w : ℂ) := by
        rw [h_sub]
        exact (hdg.hasFDerivAt.sub hdf.hasFDerivAt).fderiv
      have hwir_sub : wirtingerDeriv (cauchyTransform (g n)) (w : ℂ) 1 -
          wirtingerDeriv (cauchyTransform f) (w : ℂ) 1 =
          wirtingerOne (fderiv ℝ (cauchyTransform ((d n).val : ℂ → F)) (w : ℂ)) := by
        rw [hfd_sub, map_sub, congrFun (wirtingerDeriv_one_eq_comp _) w,
          congrFun (wirtingerDeriv_one_eq_comp _) w, Function.comp_apply, Function.comp_apply]
      rw [hwir_sub]
      have hop_eq : op (d n) w = fderiv ℝ (cauchyTransform ((d n).val : ℂ → F)) (w : ℂ) := by
        rw [cauchyDerivativeCLM_apply]
        exact congrArg (fun φ ↦ fderiv ℝ φ (w : ℂ)) (funext (cauchyTransform_apply _)).symm
      calc ‖wirtingerOne (fderiv ℝ (cauchyTransform ((d n).val : ℂ → F)) (w : ℂ))‖
          ≤ ‖(wirtingerOne : (ℂ →L[ℝ] F) →L[ℝ] F)‖ *
              ‖fderiv ℝ (cauchyTransform ((d n).val : ℂ → F)) (w : ℂ)‖ :=
            (wirtingerOne (F := F)).le_opNorm _
        _ ≤ 1 * ‖op (d n) w‖ := by
            rw [hop_eq]
            exact mul_le_mul_of_nonneg_right norm_wirtingerOne_le (norm_nonneg _)
        _ = ‖op (d n) w‖ := one_mul _
        _ ≤ ‖op (d n)‖ := (op (d n)).norm_apply_le w
        _ ≤ ‖op‖ * ‖d n‖ := op.le_opNorm (d n)
    have h_rhs : Tendsto (fun n ↦ ‖op‖ * ‖d n‖) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hd_tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_rhs
      (fun n ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    have : Nonempty (closedBall (0 : ℂ) (N : ℝ)) := ⟨⟨0, mem_closedBall_self (Nat.cast_nonneg N)⟩⟩
    exact ciSup_le (h_op_le n)
  -- Compare limits in `L^p(closedBall 0 N)` to conclude a.e. equality on `closedBall 0 N`.
  let μN : Measure ℂ := volume.restrict (closedBall 0 (N : ℝ))
  have hB_tendsto :
      Tendsto (fun n ↦ eLpNorm (fun w ↦
        beurlingLp p hp hp_top ((hgp n).toLp (g n)) w -
          beurlingLp p hp hp_top (hfp.toLp f) w) p μN) atTop (𝓝 0) := by
    have hfull : Tendsto (fun n ↦ eLpNorm (⇑(beurlingLp p hp hp_top ((hgp n).toLp (g n))) -
        ⇑(beurlingLp p hp hp_top (hfp.toLp f))) p volume) atTop (𝓝 0) :=
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1
        (((beurlingLp (F := F) p hp hp_top).continuous.tendsto _).comp h_tendsto_Lp)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfull
      (fun _ ↦ zero_le) (fun n ↦ eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hW_tendsto :
      Tendsto (fun n ↦ eLpNorm (fun w ↦
        wirtingerDeriv (cauchyTransform (g n)) w 1 -
          wirtingerDeriv (cauchyTransform f) w 1) p μN) atTop (𝓝 0) := by
    have hfin : volume (closedBall (0 : ℂ) (N : ℝ)) ^ (1 / p.toReal) ≠ (∞ : ℝ≥0∞) :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_closedBall_lt_top.ne
    have h_rhs : Tendsto (fun n ↦ ENNReal.ofReal
        (⨆ w : closedBall (0 : ℂ) (N : ℝ),
          ‖wirtingerDeriv (cauchyTransform (g n)) w 1 -
            wirtingerDeriv (cauchyTransform f) w 1‖) *
        volume (closedBall (0 : ℂ) (N : ℝ)) ^ (1 / p.toReal)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h_unif_deriv) (Or.inr hfin)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_rhs
      (fun _ ↦ zero_le) (fun n ↦ ?_)
    have h1 := ((hgcpt n).contDiff_wirtingerDeriv_cauchyTransform_of_holderWith hα hα1
      (contDiff_zero.2 (hgs n).continuous) (hH_g0 n)).continuous
    have h2 := (hfcpt.contDiff_wirtingerDeriv_cauchyTransform_of_holderWith hα hα1
      (contDiff_zero.2 hfc) hH_f0).continuous
    have h_ae : ∀ᵐ w ∂μN,
        ‖wirtingerDeriv (cauchyTransform (g n)) w 1 -
          wirtingerDeriv (cauchyTransform f) w 1‖ ≤
        ⨆ u : closedBall (0 : ℂ) (N : ℝ),
          ‖wirtingerDeriv (cauchyTransform (g n)) u 1 -
            wirtingerDeriv (cauchyTransform f) u 1‖ := by
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with w hw
      refine le_ciSup (f := fun u : closedBall (0 : ℂ) (N : ℝ) ↦
        ‖wirtingerDeriv (cauchyTransform (g n)) u 1 -
          wirtingerDeriv (cauchyTransform f) u 1‖) ?_ ⟨w, hw⟩
      obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (N : ℝ)).exists_bound_of_continuousOn
        (h1.sub h2).norm.continuousOn
      exact ⟨C, by rintro _ ⟨u, rfl⟩; simpa using hC u u.property⟩
    have hbd := eLpNorm_le_of_ae_bound (μ := μN) (p := p)
      (f := fun w ↦ wirtingerDeriv (cauchyTransform (g n)) w 1 -
        wirtingerDeriv (cauchyTransform f) w 1)
      (h1.sub h2).aestronglyMeasurable h_ae
    simpa [μN, Measure.restrict_apply_univ, mul_comm, one_div] using hbd
  have h_eLp_zero : eLpNorm (fun w ↦
      wirtingerDeriv (cauchyTransform f) w 1 -
        beurlingLp p hp hp_top (hfp.toLp f) w) p μN = 0 := by
    refine le_antisymm ?_ zero_le
    have hle (n : ℕ) :
        eLpNorm (fun w ↦ wirtingerDeriv (cauchyTransform f) w 1 -
          beurlingLp p hp hp_top (hfp.toLp f) w) p μN ≤
        eLpNorm (fun w ↦ wirtingerDeriv (cauchyTransform (g n)) w 1 -
          wirtingerDeriv (cauchyTransform f) w 1) p μN +
        eLpNorm (fun w ↦ beurlingLp p hp hp_top ((hgp n).toLp (g n)) w -
          beurlingLp p hp hp_top (hfp.toLp f) w) p μN := by
      have hae : (fun w ↦ wirtingerDeriv (cauchyTransform f) w 1 -
            beurlingLp p hp hp_top (hfp.toLp f) w) =ᵐ[μN]
          -(fun w ↦ wirtingerDeriv (cauchyTransform (g n)) w 1 -
            wirtingerDeriv (cauchyTransform f) w 1) +
          (fun w ↦ beurlingLp p hp hp_top ((hgp n).toLp (g n)) w -
            beurlingLp p hp hp_top (hfp.toLp f) w) := by
        have hgn := (hgcpt n).wirtingerDeriv_cauchyTransform_ae_eq_beurlingLp (hgs n) hp hp_top
        filter_upwards [ae_restrict_of_ae hgn] with w hw
        simp only [Pi.add_apply, Pi.neg_apply]
        rw [← hw]
        abel
      rw [eLpNorm_congr_ae hae]
      refine (eLpNorm_add_le hp.le).trans_eq ?_
      rw [eLpNorm_neg]
    exact ge_of_tendsto (by simpa using hW_tendsto.add hB_tendsto) (.of_forall hle)
  have hzero := (eLpNorm_eq_zero_iff (zero_lt_one.trans hp).ne').1 h_eLp_zero
  filter_upwards [hzero] with w hw
  exact sub_eq_zero.1 hw

end BeurlingIdentities

/-! ### Section 2: `C^{k,α}` composition and complex Hilbert-space elliptic bootstrap -/

section ComplexBootstrap

private theorem ckHolder_sub_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {α : ℝ≥0}
    (f g : CkHolderSpace k α E F) (x : E) : (f - g) x = f x - g x := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g, CkHolderSpace.coe_add, Pi.add_apply,
    CkHolderSpace.coe_smul, Pi.smul_apply, neg_one_smul, ← sub_eq_add_neg]

private theorem exists_bound_iteratedFDeriv_ball {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {k : ℕ} {z₀ : E} {r₁ r₂ : ℝ} (h12 : r₁ < r₂)
    {f : E → W} (hf : ContDiffOn ℝ k f (ball z₀ r₂)) :
    ∃ M : ℝ≥0, ∀ i ≤ k, ∀ x ∈ ball z₀ r₁, ‖iteratedFDeriv ℝ i f x‖ ≤ M := by
  have hbi (i : Fin (k + 1)) : ∃ c : ℝ, ∀ x ∈ closedBall z₀ r₁,
      ‖iteratedFDeriv ℝ i f x‖ ≤ c := by
    have hc := ((hf.continuousOn_iteratedFDerivWithin (m := i)
      (by exact_mod_cast Nat.le_of_lt_succ i.isLt) isOpen_ball.uniqueDiffOn).mono
      (closedBall_subset_ball h12)).congr fun x hx ↦
      (iteratedFDerivWithin_of_isOpen i isOpen_ball (closedBall_subset_ball h12 hx)).symm
    exact (isCompact_closedBall z₀ r₁).exists_bound_of_continuousOn hc
  choose c hc using hbi
  refine ⟨∑ i : Fin (k + 1), (max (c i) 0).toNNReal, fun i hi x hx ↦ ?_⟩
  let idx : Fin (k + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
  have h1 : ‖iteratedFDeriv ℝ i f x‖ ≤ ((max (c idx) 0).toNNReal : ℝ) := by
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    exact (hc idx x (ball_subset_closedBall hx)).trans (le_max_left _ _)
  have h2 : (max (c idx) 0).toNNReal ≤ ∑ j : Fin (k + 1), (max (c j) 0).toNNReal :=
    Finset.single_le_sum (f := fun j : Fin (k + 1) ↦ (max (c j) 0).toNNReal)
      (fun _ _ ↦ zero_le) (Finset.mem_univ idx)
  exact h1.trans (by exact_mod_cast h2)

/-- Local composition of a `C^∞` map with a `C^{k,α}` map on a ball is `C^{k,α}` on a smaller
ball. -/
private theorem exists_ball_contDiffOn_holderOnWith_comp.{u₁, u₂}
    {E : Type u₁} {F G : Type u₂}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {α H : ℝ≥0} (hα : α ≤ 1)
    {Φ : F → G} {u : E → F} {z₀ : E} {r : ℝ} (hr : 0 < r)
    (hΦ : ContDiffAt ℝ ∞ Φ (u z₀))
    (hu : ContDiffOn ℝ k u (ball z₀ r))
    (huH : HolderOnWith H α (iteratedFDeriv ℝ k u) (ball z₀ r)) :
    ∃ r' > 0, r' ≤ r ∧ ContDiffOn ℝ k (Φ ∘ u) (ball z₀ r') ∧
      ∃ H' : ℝ≥0, HolderOnWith H' α (iteratedFDeriv ℝ k (Φ ∘ u)) (ball z₀ r') := by
  induction k generalizing G Φ r H with
  | zero =>
    obtain ⟨U, hU_nhds, hΦU⟩ := hΦ.contDiffOn (m := (1 : ℕ)) (by simp) (by simp)
    obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.mp hU_nhds
    have hΦ1 : ContDiffOn ℝ 1 Φ (ball (u z₀) ρ) := hΦU.mono hρU
    have hΦ_fderiv_cont : ContinuousOn (fderiv ℝ Φ) (ball (u z₀) ρ) :=
      hΦ1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
    obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall (u z₀) (ρ / 2)).exists_bound_of_continuousOn
      (hΦ_fderiv_cont.mono (closedBall_subset_ball (half_lt_self hρ)))
    let L : ℝ≥0 := (max L₀ 0).toNNReal
    have hΦ_lip : LipschitzOnWith L Φ (ball (u z₀) (ρ / 2)) := by
      refine (convex_ball (u z₀) (ρ / 2)).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ) ?_ ?_
      · intro x hx
        exact (hΦ1.differentiableOn one_ne_zero).differentiableAt
          (isOpen_ball.mem_nhds (ball_subset_ball (half_lt_self hρ).le hx))
      · intro x hx
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right _ _)]
        exact (hL₀ x (ball_subset_closedBall hx)).trans (le_max_left _ _)
    have hu_cont : ContinuousAt u z₀ :=
      hu.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))
    obtain ⟨δ, hδ, hδ_maps⟩ := Metric.mem_nhds_iff.mp
      (hu_cont.preimage_mem_nhds (ball_mem_nhds (u z₀) (half_pos hρ)))
    let r' := min r δ
    have hr' : 0 < r' := lt_min hr hδ
    have hmaps : MapsTo u (ball z₀ r') (ball (u z₀) (ρ / 2)) :=
      fun z hz ↦ hδ_maps (ball_subset_ball (min_le_right _ _) hz)
    have huH0 : HolderOnWith H α u (ball z₀ r') :=
      (holderOnWith_iteratedFDeriv_zero_iff.mp huH).mono (ball_subset_ball (min_le_left _ _))
    have hcomp_H : HolderOnWith (L * H) α (Φ ∘ u) (ball z₀ r') := fun x hx y hy ↦ by
      calc edist (Φ (u x)) (Φ (u y))
          ≤ L * edist (u x) (u y) := hΦ_lip (hmaps hx) (hmaps hy)
        _ ≤ L * (H * edist x y ^ (α : ℝ)) := by gcongr; exact huH0 x hx y hy
        _ = ↑(L * H) * edist x y ^ (α : ℝ) := by rw [ENNReal.coe_mul, mul_assoc]
    refine ⟨r', hr', min_le_left _ _,
      (hΦ1.of_le zero_le).comp (hu.mono (ball_subset_ball (min_le_left _ _)))
        (hmaps.mono_right (ball_subset_ball (half_lt_self hρ).le)),
      L * H, holderOnWith_iteratedFDeriv_zero_iff.mpr hcomp_H⟩
  | succ k ih =>
    let r₁ := r / 2
    have hr₁ : 0 < r₁ := half_pos hr
    have hr₁_lt : r₁ < r := half_lt_self hr
    have hu_le : ContDiffOn ℝ k u (ball z₀ r) := hu.of_le (by exact_mod_cast Nat.le_succ k)
    have hcont_it (m : ℕ) (hm : m ≤ k + 1) :
        ContinuousOn (iteratedFDeriv ℝ m u) (closedBall z₀ r₁) := by
      have hc := (hu.continuousOn_iteratedFDerivWithin (m := m) (by exact_mod_cast hm)
        isOpen_ball.uniqueDiffOn).mono (closedBall_subset_ball hr₁_lt)
      exact hc.congr fun x hx ↦
        (iteratedFDerivWithin_of_isOpen m isOpen_ball (closedBall_subset_ball hr₁_lt hx)).symm
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall z₀ r₁).exists_bound_of_continuousOn
      (hcont_it k (Nat.le_succ k))
    obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall z₀ r₁).exists_bound_of_continuousOn
      (hcont_it (k + 1) le_rfl)
    have huH_k : HolderOnWith ((max L₀ 0).toNNReal + 2 * (max M₀ 0).toNNReal) α
        (iteratedFDeriv ℝ k u) (ball z₀ r₁) :=
      (hu.mono (ball_subset_ball hr₁_lt.le)).holderOnWith_iteratedFDeriv_of_lt
        isOpen_ball (convex_ball z₀ r₁) (Nat.lt_succ_self k) hα
        (fun x hx ↦ by
          rw [Real.coe_toNNReal _ (le_max_right _ _)]
          exact (hM₀ x (ball_subset_closedBall hx)).trans (le_max_left _ _))
        (fun x hx ↦ by
          rw [Real.coe_toNNReal _ (le_max_right _ _)]
          exact (hL₀ x (ball_subset_closedBall hx)).trans (le_max_left _ _))
    obtain ⟨r₂, hr₂, hr₂_le, hg1_cd, H₁, hg1_H⟩ := ih (Φ := fderiv ℝ Φ) hr₁
      (hΦ.fderiv_right (m := ∞) (by simp)) (hu_le.mono (ball_subset_ball hr₁_lt.le)) huH_k
    obtain ⟨U, hU_nhds, hΦU⟩ := hΦ.contDiffOn (m := (k + 1 : ℕ)) (by simp) (by simp)
    obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.mp hU_nhds
    have hΦ_ball : ContDiffOn ℝ (k + 1 : ℕ) Φ (ball (u z₀) ρ) := hΦU.mono hρU
    have hu_cont : ContinuousAt u z₀ :=
      hu.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))
    obtain ⟨δ, hδ, hδ_maps⟩ := Metric.mem_nhds_iff.mp
      (hu_cont.preimage_mem_nhds (ball_mem_nhds (u z₀) hρ))
    let r₃ := min r₂ δ / 2
    have hr₃ : 0 < r₃ := half_pos (lt_min hr₂ hδ)
    have hr₃_lt_r₂ : r₃ < r₂ := (half_lt_self (lt_min hr₂ hδ)).trans_le (min_le_left _ _)
    have hr₃_lt_δ : r₃ < δ := (half_lt_self (lt_min hr₂ hδ)).trans_le (min_le_right _ _)
    have hr₃_lt_r : r₃ < r := hr₃_lt_r₂.trans_le (hr₂_le.trans hr₁_lt.le)
    let g₁ : E → F →L[ℝ] G := fderiv ℝ Φ ∘ u
    let g₂ : E → E →L[ℝ] F := fderiv ℝ u
    have hg₂_cd : ContDiffOn ℝ k g₂ (ball z₀ r₂) :=
      (hu.mono (ball_subset_ball (hr₂_le.trans hr₁_lt.le))).fderiv_of_isOpen isOpen_ball
        (by exact_mod_cast le_rfl)
    have hg₂_H : HolderOnWith H α (iteratedFDeriv ℝ k g₂) (ball z₀ r₂) :=
      (holderOnWith_iteratedFDeriv_succ_iff.mp huH).mono
        (ball_subset_ball (hr₂_le.trans hr₁_lt.le))
    obtain ⟨χ, hχ_smooth, _, hχ_one, hχ_cpt, hχ_supp⟩ :=
      (isCompact_closedBall z₀ (r₃ / 2)).exists_contDiff_cutoff_eventuallyEq_one
        isOpen_ball (closedBall_subset_ball (half_lt_self hr₃))
    obtain ⟨Nχ₀, hNχ₀_nn, hNχ₀⟩ :=
      hχ_cpt.exists_bound_iteratedFDeriv_of_contDiff (n := k + 1)
        (hχ_smooth.of_le (by simp))
    let Nχ : ℝ≥0 := Nχ₀.toNNReal
    have hNχ : ∀ i ≤ k + 1, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ Nχ := fun i hi x ↦ by
      rw [Real.coe_toNNReal _ hNχ₀_nn]
      exact hNχ₀ i hi x
    obtain ⟨M₁, hM₁⟩ := exists_bound_iteratedFDeriv_ball hr₃_lt_r₂ hg1_cd
    obtain ⟨M₂, hM₂⟩ := exists_bound_iteratedFDeriv_ball hr₃_lt_r₂ hg₂_cd
    let G₁ : CkHolderSpace k α E (F →L[ℝ] G) :=
      CkHolderSpace.cutoff (hg1_cd.mono (ball_subset_ball hr₃_lt_r₂.le))
        (hχ_smooth.of_le (by simp)) isOpen_ball (convex_ball z₀ r₃) hχ_supp hα hM₁ hNχ
        (hg1_H.mono (ball_subset_ball hr₃_lt_r₂.le))
    let G₂ : CkHolderSpace k α E (E →L[ℝ] F) :=
      CkHolderSpace.cutoff (hg₂_cd.mono (ball_subset_ball hr₃_lt_r₂.le))
        (hχ_smooth.of_le (by simp)) isOpen_ball (convex_ball z₀ r₃) hχ_supp hα hM₂ hNχ
        (hg₂_H.mono (ball_subset_ball hr₃_lt_r₂.le))
    let P : CkHolderSpace k α E (E →L[ℝ] G) :=
      (ContinuousLinearMap.compL ℝ E F G).compCkHolder₂ hα G₁ G₂
    let r' := r₃ / 2
    have hr' : 0 < r' := half_pos hr₃
    have hcomp_cd : ContDiffOn ℝ (k + 1 : ℕ) (Φ ∘ u) (ball z₀ r') :=
      hΦ_ball.comp (hu.mono (ball_subset_ball ((half_lt_self hr₃).trans hr₃_lt_r).le))
        (fun z hz ↦ hδ_maps (ball_subset_ball ((half_lt_self hr₃).trans hr₃_lt_δ).le hz))
    have hP_eq : EqOn (fderiv ℝ (Φ ∘ u)) P (ball z₀ r') := by
      intro z hz
      have hz_closed : z ∈ closedBall z₀ r' := ball_subset_closedBall hz
      have hχz : χ z = 1 := (hχ_one z hz_closed).self_of_nhds
      have hdu : DifferentiableAt ℝ u z :=
        (hu.differentiableOn (by simp)).differentiableAt
          (isOpen_ball.mem_nhds (ball_subset_ball ((half_lt_self hr₃).trans hr₃_lt_r).le hz))
      have hΦ_diff : DifferentiableAt ℝ Φ (u z) :=
        (hΦ_ball.differentiableOn (by simp)).differentiableAt
          (isOpen_ball.mem_nhds
            (hδ_maps (ball_subset_ball ((half_lt_self hr₃).trans hr₃_lt_δ).le hz)))
      rw [fderiv_comp z hΦ_diff hdu]
      simp [P, G₁, G₂, g₂, hχz]
    refine ⟨r', hr', ((half_lt_self hr₃).trans hr₃_lt_r).le, hcomp_cd, ?_⟩
    have h_it_eq : EqOn (iteratedFDeriv ℝ k (fderiv ℝ (Φ ∘ u))) (iteratedFDeriv ℝ k P)
        (ball z₀ r') := fun z hz ↦ by
      have hev : fderiv ℝ (Φ ∘ u) =ᶠ[𝓝 z] P :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball z₀ r', isOpen_ball.mem_nhds hz, hP_eq⟩
      exact (hev.iteratedFDeriv ℝ k).self_of_nhds
    obtain ⟨H_P, hH_P⟩ := P.memHolder_iteratedFDeriv
    refine ⟨H_P, holderOnWith_iteratedFDeriv_succ_iff.mpr fun x hx y hy ↦ ?_⟩
    rw [h_it_eq hx, h_it_eq hy]
    exact hH_P x y

private theorem beurlingCutoff_contDiffOn {n k : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (f : supportedCkHolderSubmodule (E := ℂ) (F := EuclideanSpace ℂ (Fin n)) k α (closedBall 0 2)) :
    ContDiffOn ℝ k
      (fun w ↦ wirtingerDeriv (cauchyTransform (f.val : ℂ → EuclideanSpace ℂ (Fin n))) w 1)
      (ball 0 3) := by
  have hc : HasCompactSupport (f.val : ℂ → EuclideanSpace ℂ (Fin n)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2)
      (support_subset_of_mem_supportedCkHolderSubmodule f.property)
  exact (hc.contDiff_wirtingerDeriv_cauchyTransform_of_holderWith hα hα1 f.val.contDiff
    f.val.memHolder_iteratedFDeriv.holderWith).contDiffOn

private theorem beurlingCutoff_deriv_bound {n k : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (f : supportedCkHolderSubmodule (E := ℂ) (F := EuclideanSpace ℂ (Fin n)) k α (closedBall 0 2))
    (i : ℕ) (hi : i ≤ k) (x : ℂ) (hx : x ∈ ball (0 : ℂ) 3) :
    ‖iteratedFDeriv ℝ i
        (fun w ↦ wirtingerDeriv (cauchyTransform (f.val : ℂ → EuclideanSpace ℂ (Fin n))) w 1) x‖ ≤
      ‖beurlingCkCLM (F := EuclideanSpace ℂ (Fin n)) (c := 0) k hα hα1 (r := 2) (R := 3)
        (by norm_num) (by norm_num) f‖₊ := by
  let idx : Fin (k + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
  have hx' : x ∈ closedBall (0 : ℂ) 3 := ball_subset_closedBall hx
  have heq := beurlingCkCLM_apply_fst k hα hα1 (by norm_num) (by norm_num) f idx ⟨x, hx'⟩
  rw [← heq]
  exact (((beurlingCkCLM k hα hα1 (by norm_num) (by norm_num) f).1 idx).norm_coe_le_norm
    ⟨x, hx'⟩).trans ((norm_le_pi_norm _ idx).trans (le_max_left _ _))

private theorem beurlingCutoff_holderOnWith {n k : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (f : supportedCkHolderSubmodule (E := ℂ) (F := EuclideanSpace ℂ (Fin n)) k α (closedBall 0 2)) :
    HolderOnWith
      ‖beurlingCkCLM (F := EuclideanSpace ℂ (Fin n)) (c := 0) k hα hα1 (r := 2) (R := 3)
        (by norm_num) (by norm_num) f‖₊ α
      (iteratedFDeriv ℝ k
        (fun w ↦ wirtingerDeriv (cauchyTransform (f.val : ℂ → EuclideanSpace ℂ (Fin n))) w 1))
      (ball 0 3) := by
  let Bop := beurlingCkCLM (F := EuclideanSpace ℂ (Fin n)) (c := 0) k hα hα1
    (r := 2) (R := 3) (by norm_num) (by norm_num)
  intro x hx y hy
  have hx' : x ∈ closedBall (0 : ℂ) 3 := ball_subset_closedBall hx
  have hy' : y ∈ closedBall (0 : ℂ) 3 := ball_subset_closedBall hy
  have heq_x : (Bop f).2 ⟨x, hx'⟩ =
      iteratedFDeriv ℝ k
        (fun w ↦ wirtingerDeriv (cauchyTransform (f.val : ℂ → EuclideanSpace ℂ (Fin n))) w 1) x :=
    beurlingCkCLM_apply_snd k hα hα1 (by norm_num) (by norm_num) f ⟨x, hx'⟩
  have heq_y : (Bop f).2 ⟨y, hy'⟩ =
      iteratedFDeriv ℝ k
        (fun w ↦ wirtingerDeriv (cauchyTransform (f.val : ℂ → EuclideanSpace ℂ (Fin n))) w 1) y :=
    beurlingCkCLM_apply_snd k hα hα1 (by norm_num) (by norm_num) f ⟨y, hy'⟩
  rw [← heq_x, ← heq_y]
  have hle : ‖(Bop f).2‖₊ ≤ ‖Bop f‖₊ := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
    exact norm_snd_le (Bop f)
  exact ((Bop f).2.holderWith_nnnorm.mono hle) ⟨x, hx'⟩ ⟨y, hy'⟩

/-- The cutoff Beurling operator `f ↦ η • ∂ (T f) (·) 1` as a bounded real-linear map from
`C^{k,α}` sources supported in `closedBall 0 2` to global `C^{k,α}` functions. -/
private def beurlingCutoffCLM {n k : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {η : ℂ → ℝ} (hη : ContDiff ℝ (k + 1) η) (hη_supp : tsupport η ⊆ ball 0 3)
    {Nη : ℝ≥0} (hNη : ∀ i ≤ k + 1, ∀ x, ‖iteratedFDeriv ℝ i η x‖ ≤ Nη) :
    supportedCkHolderSubmodule (E := ℂ) (F := EuclideanSpace ℂ (Fin n)) k α (closedBall 0 2) →L[ℝ]
      CkHolderSpace k α ℂ (EuclideanSpace ℂ (Fin n)) :=
  let Bop := beurlingCkCLM (F := EuclideanSpace ℂ (Fin n)) (c := 0) k hα hα1
    (r := 2) (R := 3) (by norm_num) (by norm_num)
  let toFun (f : supportedCkHolderSubmodule (E := ℂ) (F := EuclideanSpace ℂ (Fin n)) k α
      (closedBall 0 2)) : CkHolderSpace k α ℂ (EuclideanSpace ℂ (Fin n)) :=
    CkHolderSpace.cutoff (beurlingCutoff_contDiffOn hα hα1 f) hη isOpen_ball (convex_ball 0 3)
      hη_supp hα1.le (beurlingCutoff_deriv_bound hα hα1 f) hNη
      (beurlingCutoff_holderOnWith hα hα1 f)
  let hlin : supportedCkHolderSubmodule (E := ℂ) (F := EuclideanSpace ℂ (Fin n)) k α
      (closedBall 0 2) →ₗ[ℝ] CkHolderSpace k α ℂ (EuclideanSpace ℂ (Fin n)) :=
    { toFun := toFun
      map_add' := fun f g ↦ by
        refine CkHolderSpace.ext fun z ↦ ?_
        simp only [toFun, CkHolderSpace.cutoff_apply, CkHolderSpace.coe_add, Pi.add_apply]
        have hcf : HasCompactSupport (f.val : ℂ → EuclideanSpace ℂ (Fin n)) :=
          HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2)
            (support_subset_of_mem_supportedCkHolderSubmodule f.property)
        have hcg : HasCompactSupport (g.val : ℂ → EuclideanSpace ℂ (Fin n)) :=
          HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2)
            (support_subset_of_mem_supportedCkHolderSubmodule g.property)
        have hfg : ((f + g).val : ℂ → EuclideanSpace ℂ (Fin n)) =
            (f.val : ℂ → EuclideanSpace ℂ (Fin n)) + (g.val : ℂ → EuclideanSpace ℂ (Fin n)) := by
          rw [Submodule.coe_add, CkHolderSpace.coe_add]
        have hTadd : cauchyTransform ((f + g).val : ℂ → EuclideanSpace ℂ (Fin n)) =
            fun w ↦ cauchyTransform (f.val : ℂ → EuclideanSpace ℂ (Fin n)) w +
              cauchyTransform (g.val : ℂ → EuclideanSpace ℂ (Fin n)) w := by
          rw [hfg]
          exact cauchyTransform_add f.val.contDiff.continuous hcf g.val.contDiff.continuous hcg
        have hdf : DifferentiableAt ℝ (cauchyTransform (f.val : ℂ → EuclideanSpace ℂ (Fin n))) z :=
          (hcf.contDiff_cauchyTransform_of_holderWith_iteratedFDeriv hα hα1 f.val.contDiff
            f.val.memHolder_iteratedFDeriv.holderWith).differentiable (by simp) z
        have hdg : DifferentiableAt ℝ (cauchyTransform (g.val : ℂ → EuclideanSpace ℂ (Fin n))) z :=
          (hcg.contDiff_cauchyTransform_of_holderWith_iteratedFDeriv hα hα1 g.val.contDiff
            g.val.memHolder_iteratedFDeriv.holderWith).differentiable (by simp) z
        have hfd : fderiv ℝ (cauchyTransform ((f + g).val : ℂ → EuclideanSpace ℂ (Fin n))) z =
            fderiv ℝ (cauchyTransform (f.val : ℂ → EuclideanSpace ℂ (Fin n))) z +
              fderiv ℝ (cauchyTransform (g.val : ℂ → EuclideanSpace ℂ (Fin n))) z := by
          rw [hTadd]
          exact (hdf.hasFDerivAt.add hdg.hasFDerivAt).fderiv
        rw [congrFun (wirtingerDeriv_one_eq_comp _) z, congrFun (wirtingerDeriv_one_eq_comp _) z,
          congrFun (wirtingerDeriv_one_eq_comp _) z, Function.comp_apply, Function.comp_apply,
          Function.comp_apply, hfd, map_add, smul_add]
      map_smul' := fun c f ↦ by
        refine CkHolderSpace.ext fun z ↦ ?_
        simp only [toFun, CkHolderSpace.cutoff_apply, CkHolderSpace.coe_smul, Pi.smul_apply,
          RingHom.id_apply]
        have hcf : HasCompactSupport (f.val : ℂ → EuclideanSpace ℂ (Fin n)) :=
          HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2)
            (support_subset_of_mem_supportedCkHolderSubmodule f.property)
        have hTsmul : cauchyTransform ((c • f).val : ℂ → EuclideanSpace ℂ (Fin n)) =
            fun w ↦ c • cauchyTransform (f.val : ℂ → EuclideanSpace ℂ (Fin n)) w := by
          funext w
          simp only [cauchyTransform_apply, Submodule.coe_smul, CkHolderSpace.coe_smul,
            Pi.smul_apply, ← smul_comm c, integral_smul]
        have hdf : DifferentiableAt ℝ (cauchyTransform (f.val : ℂ → EuclideanSpace ℂ (Fin n))) z :=
          (hcf.contDiff_cauchyTransform_of_holderWith_iteratedFDeriv hα hα1 f.val.contDiff
            f.val.memHolder_iteratedFDeriv.holderWith).differentiable (by simp) z
        have hfd : fderiv ℝ (cauchyTransform ((c • f).val : ℂ → EuclideanSpace ℂ (Fin n))) z =
            c • fderiv ℝ (cauchyTransform (f.val : ℂ → EuclideanSpace ℂ (Fin n))) z := by
          rw [hTsmul]
          exact (hdf.hasFDerivAt.const_smul c).fderiv
        rw [congrFun (wirtingerDeriv_one_eq_comp _) z, congrFun (wirtingerDeriv_one_eq_comp _) z,
          Function.comp_apply, Function.comp_apply, hfd, map_smul, smul_comm] }
  hlin.mkContinuous ((2 : ℝ) ^ k * Nη * (k + 8) * ‖Bop‖) fun f ↦ by
    have h1 := CkHolderSpace.norm_cutoff_le (beurlingCutoff_contDiffOn hα hα1 f) hη isOpen_ball
      (convex_ball 0 3) hη_supp hα1.le (beurlingCutoff_deriv_bound hα hα1 f) hNη
      (beurlingCutoff_holderOnWith hα hα1 f)
    have h2 : ‖Bop f‖ ≤ ‖Bop‖ * ‖f‖ := Bop.le_opNorm f
    have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ k * Nη * (k + 8) := by positivity
    calc ‖hlin f‖ ≤ (2 : ℝ) ^ k * Nη * (‖Bop f‖ + (k + 7) * ‖Bop f‖) := by
          simpa only [hlin, LinearMap.coe_mk, AddHom.coe_mk, toFun, coe_nnNorm] using h1
      _ = (2 : ℝ) ^ k * Nη * (k + 8) * ‖Bop f‖ := by ring
      _ ≤ (2 : ℝ) ^ k * Nη * (k + 8) * (‖Bop‖ * ‖f‖) := mul_le_mul_of_nonneg_left h2 hnn
      _ = (2 : ℝ) ^ k * Nη * (k + 8) * ‖Bop‖ * ‖f‖ := by ring

private theorem beurlingCutoffCLM_apply {n k : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {η : ℂ → ℝ} (hη : ContDiff ℝ (k + 1) η) (hη_supp : tsupport η ⊆ ball 0 3)
    {Nη : ℝ≥0} (hNη : ∀ i ≤ k + 1, ∀ x, ‖iteratedFDeriv ℝ i η x‖ ≤ Nη)
    (f : supportedCkHolderSubmodule (E := ℂ) (F := EuclideanSpace ℂ (Fin n)) k α (closedBall 0 2))
    (z : ℂ) :
    beurlingCutoffCLM hα hα1 hη hη_supp hNη f z =
      η z • wirtingerDeriv (cauchyTransform (f.val : ℂ → EuclideanSpace ℂ (Fin n))) z 1 :=
  CkHolderSpace.cutoff_apply _ _ _ _ _ _ _ _ _ z

/-- Fixed-point and `L^p`-uniqueness core of one `C^{k,α} → C^{k+1,α}` bootstrap step. -/
private theorem bootstrap_step_solve_beltrami
    {n k : ℕ} {p : ℝ≥0∞} {α : ℝ≥0}
    (hp : 2 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hα_pos : 0 < α) (hα_lt1 : α < 1)
    {η₀ : ℂ → ℝ} (hη₀_sm : ContDiff ℝ (k + 1) η₀)
    (hη₀_one : ∀ x ∈ closedBall (0 : ℂ) 2, ∀ᶠ y in 𝓝 x, η₀ y = 1)
    (hη₀_supp : tsupport η₀ ⊆ ball 0 3) {Nη : ℝ≥0}
    (hNη : ∀ i ≤ k + 1, ∀ x, ‖iteratedFDeriv ℝ i η₀ x‖ ≤ Nη)
    {M_ε : CkHolderSpace k α ℂ (EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n))}
    (hM_ε_supp2 : M_ε ∈ supportedCkHolderSubmodule k α (closedBall 0 2))
    {δ : ℝ} (hδ : 0 < δ) (hM_ε_norm : ‖M_ε‖ < δ)
    (hδ_prod : δ * ((k + 7 : ℝ) * 2 ^ k *
      ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n))‖ *
      ‖beurlingCutoffCLM (n := n) (k := k) hα_pos hα_lt1 hη₀_sm hη₀_supp hNη‖) ≤ 1 / 2)
    (hδ_Lp : δ * ‖@beurlingLp (EuclideanSpace ℂ (Fin n)) _ _ _ p
      ⟨((by norm_num : (1 : ℝ≥0∞) < 2).trans hp).le⟩
      ((by norm_num : (1 : ℝ≥0∞) < 2).trans hp) hp_top‖ ≤ 1 / 2)
    {v : ℂ → EuclideanSpace ℂ (Fin n)} {D_v : ℂ → ℂ →L[ℝ] EuclideanSpace ℂ (Fin n)}
    (hv_cont : Continuous v) (hv_cpt : HasCompactSupport v)
    (hv_weak : HasWeakFDerivOn volume ⊤ v D_v) (hDv_memLp : MemLp D_v p volume)
    (g_ck : supportedCkHolderSubmodule (E := ℂ) (F := EuclideanSpace ℂ (Fin n)) k α
      (closedBall 0 2))
    (hDv_eq_g : (fun z ↦ conjWirtingerOne (EuclideanSpace ℂ (Fin n)) (D_v z) -
      M_ε z (wirtingerOne (D_v z))) =ᵐ[volume] fun z ↦ g_ck.val z) :
    ContDiffOn ℝ (k + 1 : ℕ) v (ball 0 (1 / 2)) ∧
      ∃ H_v : ℝ≥0, HolderOnWith H_v α (iteratedFDeriv ℝ (k + 1) v) (ball 0 (1 / 2)) := by
  let T_B := beurlingCutoffCLM (n := n) (k := k) hα_pos hα_lt1 hη₀_sm hη₀_supp hNη
  let ev : (EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)) →L[ℝ]
      EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n))
  have hp1 : (1 : ℝ≥0∞) < p := (by norm_num : (1 : ℝ≥0∞) < 2).trans hp
  let hfact : Fact (1 ≤ p) := ⟨hp1.le⟩
  let B_Lp := @beurlingLp (EuclideanSpace ℂ (Fin n)) _ _ _ p hfact hp1 hp_top
  let S := supportedCkHolderSubmodule (E := ℂ) (F := EuclideanSpace ℂ (Fin n)) k α
    (closedBall 0 2)
  have hS_comp : CompleteSpace S :=
    (isClosed_supportedCkHolderSubmodule (E := ℂ) (F := EuclideanSpace ℂ (Fin n)) k α
      (closedBall 0 2)).completeSpace_coe
  have hck_sub (a b : CkHolderSpace k α ℂ (EuclideanSpace ℂ (Fin n))) (z : ℂ) :
      (a - b) z = a z - b z := ckHolder_sub_apply a b z
  let Φ_map (f : S) : S :=
    ⟨g_ck.val + ev.compCkHolder₂ hα_lt1.le M_ε (T_B f), by
      rw [mem_supportedCkHolderSubmodule_iff]
      intro z hz
      have h1 := (mem_supportedCkHolderSubmodule_iff.1 g_ck.property) z hz
      have h2 := (mem_supportedCkHolderSubmodule_iff.1 hM_ε_supp2) z hz
      simp only [CkHolderSpace.coe_add, Pi.add_apply, ContinuousLinearMap.compCkHolder₂_apply,
        ev, ContinuousLinearMap.id_apply, h1, h2, zero_apply, add_zero]⟩
  have hΦ_contr : ContractingWith (1 / 2 : ℝ≥0) Φ_map := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f₁ f₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : (Φ_map f₁ - Φ_map f₂).val =
        ev.compCkHolder₂ hα_lt1.le M_ε (T_B (f₁ - f₂)) := by
      refine CkHolderSpace.ext fun z ↦ ?_
      simp only [Submodule.coe_sub, Φ_map, hck_sub, CkHolderSpace.coe_add, Pi.add_apply,
        ContinuousLinearMap.compCkHolder₂_apply, ev, ContinuousLinearMap.id_apply, map_sub]
      abel_nf
    change ‖(Φ_map f₁ - Φ_map f₂).val‖ ≤ (1 / 2 : ℝ) * ‖f₁ - f₂‖
    rw [hsub]
    calc ‖ev.compCkHolder₂ hα_lt1.le M_ε (T_B (f₁ - f₂))‖
        ≤ (k + 7 : ℝ) * 2 ^ k * ‖ev‖ * ‖M_ε‖ * ‖T_B (f₁ - f₂)‖ :=
          ev.norm_compCkHolder₂_apply_le hα_lt1.le M_ε (T_B (f₁ - f₂))
      _ ≤ (k + 7 : ℝ) * 2 ^ k * ‖ev‖ * ‖M_ε‖ * (‖T_B‖ * ‖f₁ - f₂‖) := by
          gcongr; exact T_B.le_opNorm _
      _ = ‖M_ε‖ * ((k + 7 : ℝ) * 2 ^ k * ‖ev‖ * ‖T_B‖) * ‖f₁ - f₂‖ := by ring
      _ ≤ δ * ((k + 7 : ℝ) * 2 ^ k * ‖ev‖ * ‖T_B‖) * ‖f₁ - f₂‖ := by gcongr
      _ ≤ (1 / 2 : ℝ) * ‖f₁ - f₂‖ := by gcongr
  let h_star : S := @ContractingWith.fixedPoint S _ (1 / 2) Φ_map hΦ_contr ⟨0⟩ hS_comp
  have hh_fix : Φ_map h_star = h_star :=
    @ContractingWith.fixedPoint_isFixedPt S _ (1 / 2) Φ_map hΦ_contr ⟨0⟩ hS_comp
  have hh_eq_pt (z : ℂ) :
      h_star.val z - M_ε z (wirtingerDeriv (cauchyTransform
          (h_star.val : ℂ → EuclideanSpace ℂ (Fin n))) z 1) = g_ck.val z := by
    have h1 : (Φ_map h_star).val z = h_star.val z := congrArg (fun f : S ↦ f.val z) hh_fix
    simp only [Φ_map, CkHolderSpace.coe_add, Pi.add_apply,
      ContinuousLinearMap.compCkHolder₂_apply, ev, ContinuousLinearMap.id_apply,
      T_B, beurlingCutoffCLM_apply] at h1
    by_cases hz2 : z ∈ closedBall (0 : ℂ) 2
    · have hηz : η₀ z = 1 := (hη₀_one z hz2).self_of_nhds
      rw [hηz, one_smul] at h1
      rw [← h1]; abel
    · have hMz : M_ε z = 0 := (mem_supportedCkHolderSubmodule_iff.1 hM_ε_supp2) z hz2
      rw [hMz, zero_apply, add_zero] at h1
      rw [hMz, zero_apply, sub_zero, ← h1]
  have hh_cpt : HasCompactSupport (h_star.val : ℂ → EuclideanSpace ℂ (Fin n)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2)
      (support_subset_of_mem_supportedCkHolderSubmodule h_star.property)
  have hh_memLp : MemLp (h_star.val : ℂ → EuclideanSpace ℂ (Fin n)) p volume :=
    h_star.val.contDiff.continuous.memLp_of_hasCompactSupport hh_cpt
  have hbar_memLp :
      MemLp (fun z ↦ conjWirtingerOne (EuclideanSpace ℂ (Fin n)) (D_v z)) p volume :=
    (conjWirtingerOne (EuclideanSpace ℂ (Fin n))).comp_memLp' hDv_memLp
  have hwir_memLp : MemLp (fun z ↦ wirtingerOne (D_v z)) p volume :=
    (wirtingerOne (F := EuclideanSpace ℂ (Fin n))).comp_memLp' hDv_memLp
  have h_B_Dv : B_Lp (hbar_memLp.toLp _) = hwir_memLp.toLp _ :=
    @beurlingLp_conjWirtinger_eq_wirtinger_of_hasWeakFDerivOn (EuclideanSpace ℂ (Fin n))
      _ _ _ _ _ v D_v p hfact hp1 hp_top hv_cpt hv_weak hDv_memLp
  have h_B_hstar : (fun z ↦ wirtingerDeriv (cauchyTransform
      (h_star.val : ℂ → EuclideanSpace ℂ (Fin n))) z 1) =ᵐ[volume] B_Lp (hh_memLp.toLp _) := by
    have hH0 : HolderWith (3 * ‖h_star.val‖₊) α
        (h_star.val : ℂ → EuclideanSpace ℂ (Fin n)) := by
      have := h_star.val.holderWith_iteratedFDeriv_of_le hα_lt1.le (Nat.zero_le k)
      rwa [← holderOnWith_univ, holderOnWith_iteratedFDeriv_zero_iff, holderOnWith_univ] at this
    exact @wirtingerDeriv_cauchyTransform_ae_eq_beurlingLp_of_holderWith
      (EuclideanSpace ℂ (Fin n)) _ _ _ _ _ _
      (h_star.val : ℂ → EuclideanSpace ℂ (Fin n)) (3 * ‖h_star.val‖₊) α 2 hα_pos hα_lt1
      (by norm_num) hH0 (support_subset_of_mem_supportedCkHolderSubmodule h_star.property)
      p hfact hp1 hp_top hh_memLp
  let Δ : Lp (EuclideanSpace ℂ (Fin n)) p volume := hbar_memLp.toLp _ - hh_memLp.toLp _
  have hΔ_ae : ∀ᵐ z ∂volume, Δ z = M_ε z ((B_Lp Δ) z) := by
    have hB_sub : B_Lp Δ = hwir_memLp.toLp _ - B_Lp (hh_memLp.toLp _) := by
      simp only [Δ, map_sub, h_B_Dv]
    filter_upwards [Lp.coeFn_sub (hbar_memLp.toLp _) (hh_memLp.toLp _),
      hbar_memLp.coeFn_toLp, hh_memLp.coeFn_toLp,
      Lp.coeFn_sub (hwir_memLp.toLp _) (B_Lp (hh_memLp.toLp _)),
      hwir_memLp.coeFn_toLp, h_B_hstar, hDv_eq_g] with z hΔz hbz hhz hBsub hwz hBh hDg
    rw [hΔz, Pi.sub_apply, hbz, hhz, hB_sub, hBsub, Pi.sub_apply, hwz, ← hBh, map_sub]
    exact sub_eq_sub_iff_sub_eq_sub.1 (hDg.trans (hh_eq_pt z).symm)
  have hΔ_zero : Δ = 0 := by
    have hnorm_le : ‖Δ‖ ≤ (1 / 2 : ℝ) * ‖Δ‖ := by
      have heLp : eLpNorm Δ p volume ≤ ENNReal.ofReal δ * eLpNorm (B_Lp Δ) p volume := by
        have hpt : ∀ᵐ z ∂volume,
            ‖Δ z‖ ≤ ‖(δ • (B_Lp Δ : ℂ → EuclideanSpace ℂ (Fin n))) z‖ := by
          filter_upwards [hΔ_ae] with z hz
          rw [hz, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hδ.le]
          have hMz_le : ‖M_ε z‖ ≤ δ := by
            have h0 := M_ε.norm_iteratedFDeriv_apply_le (Nat.zero_le k) z
            rw [norm_iteratedFDeriv_zero] at h0
            exact h0.trans hM_ε_norm.le
          exact ((M_ε z).le_opNorm _).trans (mul_le_mul_of_nonneg_right hMz_le (norm_nonneg _))
        have h1 := eLpNorm_mono_ae (p := p) (Lp.aestronglyMeasurable Δ) hpt
        rwa [eLpNorm_const_smul, Real.eNorm_eq_ofReal hδ.le] at h1
      have hreal : ‖Δ‖ ≤ δ * ‖B_Lp Δ‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        have := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top (B_Lp Δ))) heLp
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le] at this
      calc ‖Δ‖ ≤ δ * ‖B_Lp Δ‖ := hreal
        _ ≤ δ * (‖B_Lp‖ * ‖Δ‖) := mul_le_mul_of_nonneg_left (B_Lp.le_opNorm Δ) hδ.le
        _ = δ * ‖B_Lp‖ * ‖Δ‖ := by ring
        _ ≤ (1 / 2 : ℝ) * ‖Δ‖ := mul_le_mul_of_nonneg_right hδ_Lp (norm_nonneg _)
    exact norm_eq_zero.mp (by linarith [norm_nonneg Δ])
  have hbar_ae_hstar :
      (fun z ↦ conjWirtingerOne (EuclideanSpace ℂ (Fin n)) (D_v z)) =ᵐ[volume]
        (h_star.val : ℂ → EuclideanSpace ℂ (Fin n)) := by
    have hEqLp : hbar_memLp.toLp _ = hh_memLp.toLp _ := sub_eq_zero.mp hΔ_zero
    filter_upwards [hbar_memLp.coeFn_toLp, hh_memLp.coeFn_toLp] with z h1 h2
    rw [← h1, hEqLp, h2]
  have hv_bar :
      HasWeakConjWirtingerDerivOn volume ⊤ v (h_star.val : ℂ → EuclideanSpace ℂ (Fin n)) :=
    hv_weak.hasWeakConjWirtingerDerivOn.congr_ae_deriv
      (by rw [Opens.coe_top, Measure.restrict_univ]; exact hbar_ae_hstar)
  have hh_int : Integrable (h_star.val : ℂ → EuclideanSpace ℂ (Fin n)) volume :=
    h_star.val.contDiff.continuous.integrable_of_hasCompactSupport hh_cpt
  obtain ⟨φ, hφ_hol, hv_ae⟩ := hv_bar.exists_differentiableOn_ae_eq_cauchyTransform_add hh_int
  have hφ_diff : Differentiable ℂ φ := differentiableOn_univ.mp (by rwa [Opens.coe_top] at hφ_hol)
  have hφ_sm : ContDiff ℝ ∞ φ := (Differentiable.contDiff (n := ∞) hφ_diff).restrict_scalars ℝ
  have hT_cd :
      ContDiff ℝ (k + 1 : ℕ) (cauchyTransform (h_star.val : ℂ → EuclideanSpace ℂ (Fin n))) :=
    hh_cpt.contDiff_cauchyTransform_of_holderWith_iteratedFDeriv hα_pos hα_lt1
      h_star.val.contDiff h_star.val.memHolder_iteratedFDeriv.holderWith
  have hv_eq_all : v = cauchyTransform (h_star.val : ℂ → EuclideanSpace ℂ (Fin n)) + φ := by
    rw [Opens.coe_top, Measure.restrict_univ] at hv_ae
    exact MeasureTheory.Measure.eq_of_ae_eq hv_ae hv_cont (hT_cd.continuous.add hφ_sm.continuous)
  let Top := cauchyTransformCkCLM (F := EuclideanSpace ℂ (Fin n)) (c := 0) k hα_pos hα_lt1
    (r := 2) (R := 1) (by norm_num) (by norm_num)
  have hH_T : HolderOnWith ‖(Top h_star).2‖₊ α
      (iteratedFDeriv ℝ (k + 1) (cauchyTransform (h_star.val : ℂ → EuclideanSpace ℂ (Fin n))))
      (ball 0 (1 / 2)) := by
    intro x hx y hy
    have hx' : x ∈ closedBall (0 : ℂ) 1 :=
      ball_subset_closedBall (ball_subset_ball (by norm_num) hx)
    have hy' : y ∈ closedBall (0 : ℂ) 1 :=
      ball_subset_closedBall (ball_subset_ball (by norm_num) hy)
    have h1 := cauchyTransformCkCLM_apply_snd k hα_pos hα_lt1 (by norm_num) (by norm_num)
      h_star ⟨x, hx'⟩
    have h2 := cauchyTransformCkCLM_apply_snd k hα_pos hα_lt1 (by norm_num) (by norm_num)
      h_star ⟨y, hy'⟩
    rw [← h1, ← h2]
    exact (Top h_star).2.holderWith_nnnorm ⟨x, hx'⟩ ⟨y, hy'⟩
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    (hφ_sm.continuous_iteratedFDeriv (m := k + 1) (by simp)).continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    (hφ_sm.continuous_iteratedFDeriv (m := k + 2) (by simp)).continuousOn
  have hφ_k2 : ContDiff ℝ (k + 2 : ℕ) φ := hφ_sm.of_le (by simp)
  have hH_φ := hφ_k2.contDiffOn.holderOnWith_iteratedFDeriv_of_lt isOpen_ball
    (convex_ball 0 (1 / 2)) (Nat.lt_succ_self (k + 1)) hα_lt1.le
    (M := (max M₁ 0).toNNReal) (L := (max M₂ 0).toNNReal)
    (fun x hx ↦ by
      rw [Real.coe_toNNReal _ (le_max_right _ _)]
      exact (hM₁ x (ball_subset_closedBall hx)).trans (le_max_left _ _))
    (fun x hx ↦ by
      rw [Real.coe_toNNReal _ (le_max_right _ _)]
      exact (hM₂ x (ball_subset_closedBall hx)).trans (le_max_left _ _))
  refine ⟨by rw [hv_eq_all]; exact (hT_cd.add (hφ_sm.of_le (by simp))).contDiffOn,
    ‖(Top h_star).2‖₊ + ((max M₂ 0).toNNReal + 2 * (max M₁ 0).toNNReal), fun x hx y hy ↦ ?_⟩
  have h_add (z : ℂ) : iteratedFDeriv ℝ (k + 1) v z =
      iteratedFDeriv ℝ (k + 1) (cauchyTransform (h_star.val : ℂ → EuclideanSpace ℂ (Fin n))) z +
        iteratedFDeriv ℝ (k + 1) φ z := by
    rw [hv_eq_all]
    exact iteratedFDeriv_add_apply hT_cd.contDiffAt (hφ_sm.of_le (by simp)).contDiffAt
  calc edist (iteratedFDeriv ℝ (k + 1) v x) (iteratedFDeriv ℝ (k + 1) v y)
      ≤ edist (iteratedFDeriv ℝ (k + 1)
            (cauchyTransform (h_star.val : ℂ → EuclideanSpace ℂ (Fin n))) x)
          (iteratedFDeriv ℝ (k + 1)
            (cauchyTransform (h_star.val : ℂ → EuclideanSpace ℂ (Fin n))) y) +
        edist (iteratedFDeriv ℝ (k + 1) φ x) (iteratedFDeriv ℝ (k + 1) φ y) := by
        rw [h_add x, h_add y]; exact edist_add_add_le _ _ _ _
    _ ≤ (‖(Top h_star).2‖₊ : ℝ≥0∞) * edist x y ^ (α : ℝ) +
        (((max M₂ 0).toNNReal + 2 * (max M₁ 0).toNNReal : ℝ≥0) : ℝ≥0∞) *
          edist x y ^ (α : ℝ) := add_le_add (hH_T x hx y hy) (hH_φ x hx y hy)
    _ = ((‖(Top h_star).2‖₊ + ((max M₂ 0).toNNReal + 2 * (max M₁ 0).toNNReal) : ℝ≥0) : ℝ≥0∞) *
        edist x y ^ (α : ℝ) := by simp only [ENNReal.coe_add, add_mul]

/-- Single `C^{k,α} → C^{k+1,α}` bootstrap step for a `W^{1,p}_loc` weak solution of the
localized Beltrami equation `∂̄ u = M(u) ∂ u` with `M(u z₀) = 0`. -/
public theorem bootstrap_step_euclid
    {n k : ℕ} {Ω : Opens ℂ}
    {M : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)}
    {u : ℂ → EuclideanSpace ℂ (Fin n)} {D : ℂ → ℂ →L[ℝ] EuclideanSpace ℂ (Fin n)}
    {p : ℝ≥0∞} {α H : ℝ≥0} {z₀ : ℂ} {ρ₀ r : ℝ}
    (hp : 2 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hα_pos : 0 < α) (hα_lt1 : α < 1)
    (hu_cont : ContinuousOn u Ω) (hu_wkp : MemWkpLoc p (Ω : Set ℂ) 1 u)
    (huD : HasWeakFDerivOn volume Ω u D) (hM_at : ContDiffAt ℝ ∞ M (u z₀))
    (hMx₀ : M (u z₀) = 0)
    (hBeltrami_ae : ∀ᵐ z ∂(volume.restrict Ω), u z ∈ ball (u z₀) ρ₀ →
      (2 : ℂ)⁻¹ • (D z 1 + I • D z I) = M (u z) ((2 : ℂ)⁻¹ • (D z 1 - I • D z I)))
    (hr : 0 < r) (hrΩ : ball z₀ r ⊆ Ω) (hr_maps : MapsTo u (ball z₀ r) (ball (u z₀) ρ₀))
    (hu_cd : ContDiffOn ℝ k u (ball z₀ r))
    (hu_H : HolderOnWith H α (iteratedFDeriv ℝ k u) (ball z₀ r)) :
    ∃ r' > 0, ball z₀ r' ⊆ Ω ∧ MapsTo u (ball z₀ r') (ball (u z₀) ρ₀) ∧
      ContDiffOn ℝ (k + 1 : ℕ) u (ball z₀ r') ∧
      ∃ H' : ℝ≥0, HolderOnWith H' α (iteratedFDeriv ℝ (k + 1) u) (ball z₀ r') := by
  let u_s : ℂ → EuclideanSpace ℂ (Fin n) := fun z ↦ u (z + z₀)
  have hu_s_cd : ContDiffOn ℝ k u_s (ball 0 r) :=
    hu_cd.comp (contDiff_id.add contDiff_const).contDiffOn fun z hz ↦ by
      simpa [dist_eq_norm] using hz
  have hu_s_H : HolderOnWith H α (iteratedFDeriv ℝ k u_s) (ball 0 r) := fun z hz w hw ↦ by
    rw [iteratedFDeriv_comp_add_right k z₀ z, iteratedFDeriv_comp_add_right k z₀ w]
    have hz' : z + z₀ ∈ ball z₀ r := by simpa [dist_eq_norm] using hz
    have hw' : w + z₀ ∈ ball z₀ r := by simpa [dist_eq_norm] using hw
    simpa [edist_dist, dist_eq_norm] using hu_H (z + z₀) hz' (w + z₀) hw'
  have hM_at' : ContDiffAt ℝ ∞ M (u_s 0) := by simpa [u_s] using hM_at
  obtain ⟨r_M, hr_M, hr_M_le, hMu_cd, H_M, hMu_H⟩ :=
    exists_ball_contDiffOn_holderOnWith_comp hα_lt1.le hr hM_at' hu_s_cd hu_s_H
  obtain ⟨χ₀, hχ₀_sm, _, hχ₀_one, hχ₀_cpt, hχ₀_supp⟩ :=
    (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_contDiff_cutoff_eventuallyEq_one
      isOpen_ball (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨ζ₀, hζ₀_sm, _, hζ₀_one, hζ₀_cpt, hζ₀_supp⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_contDiff_cutoff_eventuallyEq_one
      isOpen_ball (closedBall_subset_ball (by norm_num : (1 : ℝ) < 2))
  obtain ⟨η₀, hη₀_sm, _, hη₀_one, hη₀_cpt, hη₀_supp⟩ :=
    (isCompact_closedBall (0 : ℂ) 2).exists_contDiff_cutoff_eventuallyEq_one
      isOpen_ball (closedBall_subset_ball (by norm_num : (2 : ℝ) < 3))
  obtain ⟨Nη₀, hNη₀_nn, hNη₀⟩ :=
    hη₀_cpt.exists_bound_iteratedFDeriv_of_contDiff (n := k + 1) (hη₀_sm.of_le (by simp))
  let Nη : ℝ≥0 := Nη₀.toNNReal
  have hNη : ∀ i ≤ k + 1, ∀ x, ‖iteratedFDeriv ℝ i η₀ x‖ ≤ Nη := fun i hi x ↦ by
    rw [Real.coe_toNNReal _ hNη₀_nn]; exact hNη₀ i hi x
  let T_B := beurlingCutoffCLM (n := n) (k := k) hα_pos hα_lt1 (hη₀_sm.of_le (by simp))
    hη₀_supp hNη
  let ev : (EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)) →L[ℝ]
      EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n))
  have hp1 : (1 : ℝ≥0∞) < p := (by norm_num : (1 : ℝ≥0∞) < 2).trans hp
  let hfact : Fact (1 ≤ p) := ⟨hp1.le⟩
  let B_Lp := @beurlingLp (EuclideanSpace ℂ (Fin n)) _ _ _ p hfact hp1 hp_top
  let C_prod : ℝ := (k + 7 : ℝ) * 2 ^ k * ‖ev‖ * ‖T_B‖
  let δ : ℝ := (2 * (max C_prod ‖B_Lp‖ + 1))⁻¹
  have hC_nn : 0 ≤ C_prod := by positivity
  have hmax_nn : 0 ≤ max C_prod ‖B_Lp‖ := hC_nn.trans (le_max_left _ _)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ_prod : δ * C_prod ≤ 1 / 2 := by
    have h2 : C_prod ≤ max C_prod ‖B_Lp‖ + 1 := (le_max_left _ _).trans (by linarith)
    dsimp only [δ]
    rw [inv_mul_eq_div, div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]; linarith
  have hδ_Lp : δ * ‖B_Lp‖ ≤ 1 / 2 := by
    have h2 : ‖B_Lp‖ ≤ max C_prod ‖B_Lp‖ + 1 := (le_max_right _ _).trans (by linarith)
    dsimp only [δ]
    rw [inv_mul_eq_div, div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]; linarith
  have hresc := eventually_exists_ckHolderSpace_cutoff_rescale hα_pos hα_lt1.le hr_M
    hMu_cd hMu_H (by simpa [u_s] using hMx₀) (hζ₀_sm.of_le (by simp)) hζ₀_cpt hδ
  have hev_ε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (0 < ε ∧ ε < r_M / 2) ∧
      ∃ f ∈ supportedCkHolderSubmodule (E := ℂ)
          (F := EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)) k α (tsupport ζ₀),
        (∀ z, f z = ζ₀ z • (M ∘ u_s) (ε • z)) ∧ ‖f‖ < δ :=
    (eventually_mem_nhdsWithin.and ((eventually_lt_nhds (half_pos hr_M)).filter_mono
      nhdsWithin_le_nhds)).and (hresc.filter_mono nhdsWithin_le_nhds)
  obtain ⟨ε, ⟨hε, hε_lt⟩, M_ε, hM_ε_supp, hM_ε_eq, hM_ε_norm⟩ := hev_ε.exists
  have hM_ε_supp2 : M_ε ∈ supportedCkHolderSubmodule k α (closedBall 0 2) := by
    rw [mem_supportedCkHolderSubmodule_iff]
    intro z hz
    exact (mem_supportedCkHolderSubmodule_iff.1 hM_ε_supp) z fun h ↦
      hz (ball_subset_closedBall (hζ₀_supp h))
  let A_ε : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.smulOfNeZero ℝ ℂ ε hε.ne').toContinuousLinearEquiv
  have hA_ε_apply (z : ℂ) : A_ε z = ε • z := rfl
  have hA_ε_clm (z : ℂ) : (A_ε : ℂ →L[ℝ] ℂ) z = ε • z := rfl
  have hmaps_2 : MapsTo (fun z : ℂ ↦ A_ε z + z₀) (ball 0 2) (ball z₀ r_M) := fun z hz ↦ by
    simp only [mem_ball, dist_eq_norm, sub_zero, hA_ε_apply, add_sub_cancel_right,
      norm_smul, Real.norm_of_nonneg hε.le] at hz ⊢
    nlinarith
  have hmaps_Ω : MapsTo (fun z : ℂ ↦ A_ε z + z₀) (ball 0 2) Ω :=
    hmaps_2.mono_right ((ball_subset_ball hr_M_le).trans hrΩ)
  let w : ℂ → EuclideanSpace ℂ (Fin n) := fun z ↦ u (A_ε z + z₀)
  let D_w : ℂ → ℂ →L[ℝ] EuclideanSpace ℂ (Fin n) :=
    fun z ↦ (D (A_ε z + z₀)).comp (A_ε : ℂ →L[ℝ] ℂ)
  let v : ℂ → EuclideanSpace ℂ (Fin n) := fun z ↦ χ₀ z • w z
  let D_v : ℂ → ℂ →L[ℝ] EuclideanSpace ℂ (Fin n) :=
    fun z ↦ χ₀ z • D_w z + (fderiv ℝ χ₀ z).smulRight (w z)
  have hsr0 (x : EuclideanSpace ℂ (Fin n)) : (0 : ℂ →L[ℝ] ℝ).smulRight x = 0 := by
    ext; simp
  have hw_wkp : MemWkpLoc p (ball 0 2) 1 w :=
    hu_wkp.comp_continuousLinearEquiv_add A_ε z₀ hmaps_Ω
  have hw_weak : HasWeakFDerivOn volume ⟨ball 0 2, isOpen_ball⟩ w D_w :=
    huD.comp_continuousLinearEquiv_add (U := ⟨ball 0 2, isOpen_ball⟩) A_ε z₀ hmaps_Ω
  have hDw_loc : MemLpLoc p (ball 0 2) D_w := hw_wkp.memLpLoc_of_hasWeakFDerivOn hw_weak
  have hv_weak : HasWeakFDerivOn volume ⊤ v D_v := by
    let Vc : Opens ℂ := ⟨(tsupport χ₀)ᶜ, (isClosed_tsupport χ₀).isOpen_compl⟩
    have h1 : HasWeakFDerivOn volume ⟨ball 0 2, isOpen_ball⟩ v D_v :=
      hw_weak.contDiffOn_smul_of_ne_zero hχ₀_sm.contDiffOn (by simp)
    have h2 : HasWeakFDerivOn volume Vc v D_v := by
      refine ((hasWeakFDerivOn_zero (μ := volume) (Ω := Vc)
        (F := EuclideanSpace ℂ (Fin n))).congr_ae ?_).congr_ae_deriv ?_ <;>
      · filter_upwards [ae_restrict_mem Vc.isOpen.measurableSet] with z hz
        simp only [v, D_v, Pi.zero_apply, image_eq_zero_of_notMem_tsupport hz,
          fderiv_of_notMem_tsupport ℝ hz, zero_smul, hsr0, add_zero]
    refine (h1.sup h2).mono fun z _ ↦ ?_
    by_cases hz : z ∈ tsupport χ₀
    · exact Or.inl (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) (hχ₀_supp hz))
    · exact Or.inr hz
  have hDv_memLp : MemLp D_v p volume := by
    have hsupp_Dv : Function.support D_v ⊆ closedBall 0 1 := fun z hz ↦ by
      by_contra h
      have hnt : z ∉ tsupport χ₀ := fun ht ↦ h (ball_subset_closedBall (hχ₀_supp ht))
      exact hz (by simp only [D_v, image_eq_zero_of_notMem_tsupport hnt,
        fderiv_of_notMem_tsupport ℝ hnt, zero_smul, hsr0, add_zero])
    have hcl_sub : closedBall (0 : ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball (by norm_num)
    have hDw_cl : MemLp D_w p (volume.restrict (closedBall 0 1)) :=
      (memLpLoc_iff.1 hDw_loc) _ hcl_sub (isCompact_closedBall 0 1)
    have hχ_Dv1 : MemLp (fun z ↦ χ₀ z • D_w z) p (volume.restrict (closedBall 0 1)) := by
      obtain ⟨Cχ, hCχ⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
        hχ₀_sm.continuous.continuousOn
      refine (hDw_cl.norm.const_mul (max Cχ 0)).mono'
        (hχ₀_sm.continuous.aestronglyMeasurable.smul hDw_cl.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right ((hCχ z hz).trans (le_max_left _ _)) (norm_nonneg _)
    have hχ_Dv2 : MemLp (fun z ↦ (fderiv ℝ χ₀ z).smulRight (w z)) p
        (volume.restrict (closedBall 0 1)) := by
      have hw_cont : ContinuousOn w (closedBall 0 1) :=
        hu_cont.comp (A_ε.continuous.add continuous_const).continuousOn
          (hmaps_Ω.mono_left hcl_sub)
      have hterm_cont :
          ContinuousOn (fun z ↦ (fderiv ℝ χ₀ z).smulRight (w z)) (closedBall 0 1) :=
        (StrongDual.smulRightL ℝ ℂ
          (EuclideanSpace ℂ (Fin n))).isBoundedBilinearMap.continuous.comp_continuousOn
          ((hχ₀_sm.continuous_fderiv (by simp)).continuousOn.prodMk hw_cont)
      obtain ⟨C₂, hC₂⟩ :=
        (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hterm_cont
      have hmeas := hterm_cont.aestronglyMeasurable (μ := volume) measurableSet_closedBall
      have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) 1)) :=
        ⟨by simpa [Measure.restrict_apply_univ] using
          measure_closedBall_lt_top (x := (0 : ℂ)) (r := 1)⟩
      exact MemLp.of_bound hmeas C₂
        (by filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz; exact hC₂ z hz)
    have hDv_cl : MemLp D_v p (volume.restrict (closedBall 0 1)) := hχ_Dv1.add hχ_Dv2
    have hind : D_v = (closedBall 0 1).indicator D_v := (indicator_eq_self.2 hsupp_Dv).symm
    rw [hind, memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet]
    exact hDv_cl
  have hDw_beltrami : ∀ᵐ z ∂(volume.restrict (ball 0 2)),
      conjWirtingerOne (EuclideanSpace ℂ (Fin n)) (D_w z) = M (w z) (wirtingerOne (D_w z)) := by
    let Φ_aff : ℂ → ℂ := fun z ↦ A_ε z + z₀
    have hA_eq : (⇑A_ε : ℂ → ℂ) = fun x ↦ ε • x := funext hA_ε_apply
    have hqmp : QuasiMeasurePreserving Φ_aff volume volume :=
      (measurePreserving_add_right volume z₀).quasiMeasurePreserving.comp
        ⟨A_ε.continuous.measurable.aemeasurable, by
          rw [hA_eq, Measure.map_addHaar_smul volume hε.ne']
          exact Measure.AbsolutelyContinuous.rfl.smul_left _⟩
    have hB_all : ∀ᵐ y ∂volume, y ∈ Ω → u y ∈ ball (u z₀) ρ₀ →
        conjWirtingerOne (EuclideanSpace ℂ (Fin n)) (D y) = M (u y) (wirtingerOne (D y)) := by
      filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hBeltrami_ae] with y hy hyΩ huB
      simpa only [conjWirtingerOne_apply, wirtingerOne_apply, smul_eq_mul, mul_one] using
        hy hyΩ huB
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [hqmp.ae hB_all] with z hz hz2
    have h1 := hz (hmaps_Ω hz2) (hr_maps (ball_subset_ball hr_M_le (hmaps_2 hz2)))
    have hbar_sc : conjWirtingerOne (EuclideanSpace ℂ (Fin n)) (D_w z) =
        ε • conjWirtingerOne (EuclideanSpace ℂ (Fin n)) (D (Φ_aff z)) := by
      simp only [conjWirtingerOne_apply, D_w, Φ_aff, ContinuousLinearMap.comp_apply, hA_ε_clm,
        map_smul, ← smul_add, smul_comm (2⁻¹ : ℂ), smul_comm Complex.I]
    have hwir_sc : wirtingerOne (D_w z) = ε • wirtingerOne (D (Φ_aff z)) := by
      simp only [wirtingerOne_apply, D_w, Φ_aff, ContinuousLinearMap.comp_apply, hA_ε_clm,
        map_smul, ← smul_sub, smul_comm (2⁻¹ : ℂ), smul_comm Complex.I]
    rw [hbar_sc, hwir_sc, map_smul, h1]
  have hw_cd : ContDiffOn ℝ k w (ball 0 2) :=
    (hu_cd.mono (ball_subset_ball hr_M_le)).comp
      (A_ε.contDiff.add contDiff_const).contDiffOn hmaps_2
  have hmaps_s : MapsTo (fun z : ℂ ↦ ε • z) (ball 0 2) (ball 0 r) := fun z hz ↦ by
    have h1 := hmaps_2 hz
    simp only [mem_ball, dist_eq_norm, sub_zero, hA_ε_apply, add_sub_cancel_right] at h1 ⊢
    exact h1.trans_le hr_M_le
  have hw_eq_us : w = fun z ↦ u_s (ε • z) := funext fun z ↦ by
    simp only [w, u_s, hA_ε_apply]
  have hw_H : HolderOnWith (‖ε‖₊ ^ k * (H * ‖ε‖₊ ^ (α : ℝ))) α
      (iteratedFDeriv ℝ k w) (ball 0 2) := by
    rw [hw_eq_us]
    exact hu_s_H.iteratedFDeriv_comp_const_smul ε hmaps_s
  obtain ⟨Mw, hMw⟩ :=
    exists_bound_iteratedFDeriv_ball (r₁ := (3 / 2 : ℝ)) (by norm_num) hw_cd
  have hcut_w (d : ℂ) : ∃ f : CkHolderSpace k α ℂ (EuclideanSpace ℂ (Fin n)),
      (∀ z, f z = fderiv ℝ χ₀ z d • w z) ∧
        f ∈ supportedCkHolderSubmodule k α (closedBall 0 2) := by
    let ψ : ℂ → ℝ := fun z ↦ fderiv ℝ χ₀ z d
    have hψ_sm : ContDiff ℝ ∞ ψ :=
      (hχ₀_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hψ_supp : tsupport ψ ⊆ ball (0 : ℂ) (3 / 2) :=
      ((tsupport_fderiv_apply_subset ℝ d).trans hχ₀_supp).trans
        (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 3 / 2))
    have hψ_cpt : HasCompactSupport ψ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (3 / 2))
        ((subset_tsupport ψ).trans (hψ_supp.trans ball_subset_closedBall))
    obtain ⟨Nψ₀, hNψ₀_nn, hNψ₀⟩ :=
      hψ_cpt.exists_bound_iteratedFDeriv_of_contDiff (n := k + 1) (hψ_sm.of_le (by simp))
    let Nψ : ℝ≥0 := Nψ₀.toNNReal
    have hNψ : ∀ i ≤ k + 1, ∀ z, ‖iteratedFDeriv ℝ i ψ z‖ ≤ Nψ := fun i hi z ↦ by
      rw [Real.coe_toNNReal _ hNψ₀_nn]; exact hNψ₀ i hi z
    let f := CkHolderSpace.cutoff (hw_cd.mono (ball_subset_ball (by norm_num)))
      (hψ_sm.of_le (by simp)) isOpen_ball (convex_ball 0 (3 / 2)) hψ_supp hα_lt1.le
      hMw hNψ (hw_H.mono (ball_subset_ball (by norm_num)))
    refine ⟨f, fun z ↦ CkHolderSpace.cutoff_apply _ _ _ _ _ _ _ _ _ z, ?_⟩
    rw [mem_supportedCkHolderSubmodule_iff]
    intro z hz
    dsimp only [f]
    rw [CkHolderSpace.cutoff_apply]
    have hnt : z ∉ tsupport ψ := fun h ↦ hz (ball_subset_closedBall
      (ball_subset_ball (by norm_num : (3 / 2 : ℝ) ≤ 2) (hψ_supp h)))
    simp only [image_eq_zero_of_notMem_tsupport hnt, zero_smul]
  obtain ⟨w₁, hw₁_eq, hw₁_supp⟩ := hcut_w 1
  obtain ⟨wI, hwI_eq, hwI_supp⟩ := hcut_w I
  let mk_lin (L : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n))
      (f : CkHolderSpace k α ℂ (EuclideanSpace ℂ (Fin n))) :
      CkHolderSpace k α ℂ (EuclideanSpace ℂ (Fin n)) :=
    ev.compCkHolder₂ hα_lt1.le
      (CkHolderSpace.ofContDiff (fun _ ↦ L) contDiff_const
        (fun j _ ↦ ⟨‖L‖, fun z ↦ by
          rcases eq_or_ne j 0 with rfl | hj0
          · simp [norm_iteratedFDeriv_zero]
          · rw [iteratedFDeriv_const_of_ne hj0]; simp⟩)
        (by
          have : HolderWith 0 α (iteratedFDeriv ℝ k (fun _ : ℂ ↦ L)) := fun x y ↦ by
            rcases eq_or_ne k 0 with rfl | hk0
            · simp [iteratedFDeriv_zero_eq_comp]
            · simp [iteratedFDeriv_const_of_ne hk0]
          exact this.memHolder)) f
  have hmk_lin_apply (L : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n))
      (f : CkHolderSpace k α ℂ (EuclideanSpace ℂ (Fin n))) (z : ℂ) :
      mk_lin L f z = L (f z) := by
    simp [mk_lin, ev]
  have hck_sub (a b : CkHolderSpace k α ℂ (EuclideanSpace ℂ (Fin n))) (z : ℂ) :
      (a - b) z = a z - b z := ckHolder_sub_apply a b z
  let g_bar := mk_lin (halfCLM (EuclideanSpace ℂ (Fin n)))
    (w₁ + mk_lin (iCLM (EuclideanSpace ℂ (Fin n))) wI)
  let g_wir := mk_lin (halfCLM (EuclideanSpace ℂ (Fin n)))
    (w₁ - mk_lin (iCLM (EuclideanSpace ℂ (Fin n))) wI)
  let g_ck_val := g_bar - ev.compCkHolder₂ hα_lt1.le M_ε g_wir
  have hg_ck_supp : g_ck_val ∈ supportedCkHolderSubmodule k α (closedBall 0 2) := by
    rw [mem_supportedCkHolderSubmodule_iff]
    intro z hz
    have h1 := (mem_supportedCkHolderSubmodule_iff.1 hw₁_supp) z hz
    have h2 := (mem_supportedCkHolderSubmodule_iff.1 hwI_supp) z hz
    have h3 := (mem_supportedCkHolderSubmodule_iff.1 hM_ε_supp2) z hz
    simp only [g_ck_val, g_bar, g_wir, hck_sub, CkHolderSpace.coe_add, Pi.add_apply,
      ContinuousLinearMap.compCkHolder₂_apply, hmk_lin_apply, ev,
      h1, h2, h3, map_zero, add_zero, sub_zero]
  let g_ck : supportedCkHolderSubmodule (E := ℂ) (F := EuclideanSpace ℂ (Fin n)) k α
      (closedBall 0 2) := ⟨g_ck_val, hg_ck_supp⟩
  have hg_ck_apply (z : ℂ) :
      g_ck.val z =
        conjWirtingerOne (EuclideanSpace ℂ (Fin n)) ((fderiv ℝ χ₀ z).smulRight (w z)) -
        M_ε z (wirtingerOne ((fderiv ℝ χ₀ z).smulRight (w z))) := by
    simp only [g_ck, g_ck_val, g_bar, g_wir, hck_sub, CkHolderSpace.coe_add, Pi.add_apply,
      ContinuousLinearMap.compCkHolder₂_apply, hmk_lin_apply, ev, ContinuousLinearMap.id_apply,
      hw₁_eq, hwI_eq, conjWirtingerOne_apply, wirtingerOne_apply, halfCLM_apply, iCLM_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_one]
  have hDv_eq_g : (fun z ↦ conjWirtingerOne (EuclideanSpace ℂ (Fin n)) (D_v z) -
      M_ε z (wirtingerOne (D_v z))) =ᵐ[volume] fun z ↦ g_ck.val z := by
    have hDw_all : ∀ᵐ z ∂volume, z ∈ ball (0 : ℂ) 2 →
        conjWirtingerOne (EuclideanSpace ℂ (Fin n)) (D_w z) = M (w z) (wirtingerOne (D_w z)) :=
      (ae_restrict_iff' measurableSet_ball).1 hDw_beltrami
    filter_upwards [hDw_all] with z hz
    rw [hg_ck_apply z]
    by_cases hz1 : z ∈ ball (0 : ℂ) 1
    · have hz2 : z ∈ ball (0 : ℂ) 2 := ball_subset_ball (by norm_num) hz1
      have hζz : ζ₀ z = 1 := (hζ₀_one z (ball_subset_closedBall hz1)).self_of_nhds
      have hMz : M_ε z = M (w z) := by rw [hM_ε_eq z, hζz, one_smul]; rfl
      rw [hMz]
      simp only [D_v, map_add, map_smul]
      rw [hz hz2]; abel
    · have hnt : z ∉ tsupport χ₀ := fun h ↦ hz1 (hχ₀_supp h)
      have h0 : χ₀ z = 0 := image_eq_zero_of_notMem_tsupport hnt
      have hd0 : fderiv ℝ χ₀ z = 0 := fderiv_of_notMem_tsupport ℝ hnt
      simp only [D_v, h0, hd0, zero_smul, hsr0, add_zero, map_zero, sub_self]
  have hv_cont : Continuous v := by
    have hv_on : ContinuousOn v (ball 0 2) :=
      hχ₀_sm.continuous.continuousOn.smul (hu_cont.comp
        (A_ε.continuous.add continuous_const).continuousOn hmaps_Ω)
    exact hv_on.continuous_of_tsupport_subset isOpen_ball
      ((tsupport_smul_subset_left _ _).trans (hχ₀_supp.trans (ball_subset_ball (by norm_num))))
  have hv_cpt : HasCompactSupport v :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
      (fun z hz ↦ ball_subset_closedBall (hχ₀_supp (subset_tsupport χ₀
        fun h0 ↦ hz (by simp only [v, h0, zero_smul]))))
  obtain ⟨hv_cd, H_v, hv_H⟩ := bootstrap_step_solve_beltrami hp hp_top hα_pos hα_lt1
    (hη₀_sm.of_le (by simp)) hη₀_one hη₀_supp hNη hM_ε_supp2 hδ hM_ε_norm hδ_prod hδ_Lp
    hv_cont hv_cpt hv_weak hDv_memLp g_ck hDv_eq_g
  let r' := ε / 2
  have hr' : 0 < r' := half_pos hε
  have hmaps_inv :
      MapsTo (fun y : ℂ ↦ ε⁻¹ • (y - z₀)) (ball z₀ r') (ball 0 (1 / 2)) := fun y hy ↦ by
    simp only [mem_ball, dist_eq_norm, sub_zero, norm_smul, norm_inv,
      Real.norm_of_nonneg hε.le] at hy ⊢
    rw [inv_mul_lt_iff₀ hε]
    linarith [show r' = ε / 2 from rfl]
  have hu_eq_v : EqOn u (fun y ↦ v (ε⁻¹ • (y - z₀))) (ball z₀ r') := fun y hy ↦ by
    have hχ1 : χ₀ (ε⁻¹ • (y - z₀)) = 1 :=
      (hχ₀_one _ (ball_subset_closedBall (hmaps_inv hy))).self_of_nhds
    simp only [v, w, hχ1, one_smul, hA_ε_apply, smul_smul, mul_inv_cancel₀ hε.ne', one_smul,
      sub_add_cancel]
  have hr'_le : r' ≤ r := by linarith [show r' = ε / 2 from rfl]
  have hu_cd_next : ContDiffOn ℝ (k + 1 : ℕ) u (ball z₀ r') :=
    (hv_cd.comp ((contDiff_id.sub contDiff_const).const_smul ε⁻¹).contDiffOn
      hmaps_inv).congr hu_eq_v
  have hu_H_next :
      ∃ H' : ℝ≥0, HolderOnWith H' α (iteratedFDeriv ℝ (k + 1) u) (ball z₀ r') := by
    have h_it_eq : EqOn (iteratedFDeriv ℝ (k + 1) u)
        (iteratedFDeriv ℝ (k + 1) (fun y : ℂ ↦ v (ε⁻¹ • (y - z₀))))
        (ball z₀ r') := fun y hy ↦ by
      have hev : u =ᶠ[𝓝 y] fun z ↦ v (ε⁻¹ • (z - z₀)) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball z₀ r', isOpen_ball.mem_nhds hy, hu_eq_v⟩
      exact (hev.iteratedFDeriv ℝ (k + 1)).self_of_nhds
    have h1 := hv_H.iteratedFDeriv_comp_const_smul ε⁻¹
      (s := ball 0 r') (t := ball 0 (1 / 2)) (fun y hy ↦ by
        simp only [mem_ball, dist_eq_norm, sub_zero, norm_smul, norm_inv,
          Real.norm_of_nonneg hε.le] at hy ⊢
        rw [inv_mul_lt_iff₀ hε]
        linarith [show r' = ε / 2 from rfl])
    refine ⟨‖ε⁻¹‖₊ ^ (k + 1) * (H_v * ‖ε⁻¹‖₊ ^ (α : ℝ)), fun x hx y hy ↦ ?_⟩
    have hx' : x - z₀ ∈ ball (0 : ℂ) r' := by simpa [dist_eq_norm] using hx
    have hy' : y - z₀ ∈ ball (0 : ℂ) r' := by simpa [dist_eq_norm] using hy
    rw [h_it_eq hx, h_it_eq hy]
    let g : ℂ → EuclideanSpace ℂ (Fin n) := fun t ↦ v (ε⁻¹ • t)
    have heq_f : (fun z : ℂ ↦ v (ε⁻¹ • (z - z₀))) = fun z ↦ g (z + (-z₀)) :=
      funext fun z ↦ by simp only [g, sub_eq_add_neg]
    rw [heq_f, iteratedFDeriv_comp_add_right (f := g) (k + 1) (-z₀) x,
      iteratedFDeriv_comp_add_right (f := g) (k + 1) (-z₀) y]
    simpa [g, sub_eq_add_neg, edist_dist, dist_eq_norm] using h1 (x - z₀) hx' (y - z₀) hy'
  exact ⟨r', hr', (ball_subset_ball hr'_le).trans hrΩ,
    hr_maps.mono_left (ball_subset_ball hr'_le), hu_cd_next, hu_H_next⟩

end ComplexBootstrap

end TauCeti
