/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.SymplecticFloer.BeurlingBootstrap
public import TauCeti.Analysis.Sobolev.Local.Basic
public import TauCeti.Geometry.Symplectic.AlmostComplex
public import TauCeti.Geometry.Symplectic.JHolomorphic.WeakDerivative
public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.HigherIntegrability

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Sobolev.Local.Morrey
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Geometry.Symplectic.Complex.Module.Conjugacy
import TauCeti.Geometry.Symplectic.JHolomorphic.InteriorEstimate

/-!
# Elliptic regularity, smooth removal of singularities, and `L²` derivative convergence

Building on the complex Beurling bootstrap (`TauCeti.bootstrap_step_euclid`), this module
establishes:

* `TauCeti.contDiffOn_and_fderiv_I_eq_of_memWkpLoc`: interior `W^{1,p}_loc → C^∞`
  (`2 < p < ∞`)
  elliptic regularity for weak pseudoholomorphic curves into a finite-dimensional real normed
  space with a smooth varying almost complex structure `J`.
* `TauCeti.contDiffOn_of_contDiffOn_one_jHolomorphic` and
  `TauCeti.contDiffOn_and_fderiv_I_eq_of_locallyLipschitzOn_ae`: specializations to `C¹` and
  locally Lipschitz almost-everywhere solutions.
* `TauCeti.SymplecticForm.exists_contDiffOn_extend_of_finite_energy`: smooth removal of an
  isolated finite-energy puncture for a `J`-holomorphic curve.
* `TauCeti.tendsto_setIntegral_norm_fderiv_sub_sq_zero_of_tendstoLocallyUniformlyOn`: `L²_loc`
  convergence of full derivatives along locally uniform limits of `C²` `J`-holomorphic curves.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set Topology TopologicalSpace TauCeti.MeasureTheory
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace TauCeti

section ComplexBootstrap

private lemma eqOn_of_ae_eq_restrict_of_continuousOn {E : Type*} [TopologicalSpace E] [T2Space E]
    {s : Set ℂ} (hs : IsOpen s) {f g : ℂ → E} (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hae : f =ᵐ[volume.restrict s] g) : EqOn f g s := by
  intro x hx
  by_contra hne
  have hopen : IsOpen (s ∩ {z | f z ≠ g z}) := by
    refine isOpen_iff_mem_nhds.mpr fun z hz ↦ ?_
    obtain ⟨U, V, hU, hV, hfU, hgV, hdisj⟩ := t2_separation hz.2
    have hU' := (hf.continuousAt (hs.mem_nhds hz.1)).preimage_mem_nhds (hU.mem_nhds hfU)
    have hV' := (hg.continuousAt (hs.mem_nhds hz.1)).preimage_mem_nhds (hV.mem_nhds hgV)
    filter_upwards [hs.mem_nhds hz.1, hU', hV'] with w hws hwU hwV
    exact ⟨hws, fun hfg ↦ hdisj.le_bot ⟨hwU, hfg ▸ hwV⟩⟩
  have hpos : 0 < volume (s ∩ {z | f z ≠ g z}) := hopen.measure_pos volume ⟨x, hx, hne⟩
  have hzero : volume (s ∩ {z | f z ≠ g z}) = 0 := by
    have h := (ae_restrict_iff' hs.measurableSet).mp hae
    rw [ae_iff] at h
    exact measure_mono_null (fun z hz ↦ by intro himp; exact hz.2 (himp hz.1)) h
  exact hpos.ne' hzero

private def iCLM (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] : F →L[ℝ] F :=
  ((Complex.I : ℂ) • ContinuousLinearMap.id ℂ F).restrictScalars ℝ

@[simp]
private lemma iCLM_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (v : F) :
    iCLM F v = Complex.I • v := rfl

/-- Local elliptic bootstrap on `EuclideanSpace ℂ (Fin n)` at `z₀` where `J (u z₀) = i`. -/
private theorem contDiffAt_and_fderiv_I_eq_of_memWkpLoc_euclid
    {n : ℕ} {Ω : Opens ℂ} {W : Set (EuclideanSpace ℂ (Fin n))} (hW : IsOpen W)
    {J : EuclideanSpace ℂ (Fin n) →
      EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)}
    (hJ : ContDiffOn ℝ ∞ J W)
    {u : ℂ → EuclideanSpace ℂ (Fin n)} (hu_cont : ContinuousOn u Ω) (huW : MapsTo u Ω W)
    {p : ℝ≥0∞} (hp : 2 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hu_wkp : MemWkpLoc p (Ω : Set ℂ) 1 u)
    {D : ℂ → ℂ →L[ℝ] EuclideanSpace ℂ (Fin n)} (huD : HasWeakFDerivOn volume Ω u D)
    (hCR_ae : ∀ᵐ z ∂(volume.restrict Ω), D z I = J (u z) (D z 1))
    {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) (hJz₀ : J (u z₀) = iCLM (EuclideanSpace ℂ (Fin n))) :
    ContDiffAt ℝ ∞ u z₀ ∧ fderiv ℝ u z₀ I = J (u z₀) (fderiv ℝ u z₀ 1) := by
  let F := EuclideanSpace ℂ (Fin n)
  let x₀ : F := u z₀
  have hx₀W : x₀ ∈ W := huW hz₀
  let A : F → F →L[ℝ] F := fun x ↦ ContinuousLinearMap.id ℝ F - (iCLM F).comp (J x)
  let B : F → F →L[ℝ] F := fun x ↦ ContinuousLinearMap.id ℝ F + (iCLM F).comp (J x)
  let M : F → F →L[ℝ] F := fun x ↦ (Ring.inverse (A x)).comp (B x)
  have hAx₀ : A x₀ = (2 : ℝ) • ContinuousLinearMap.id ℝ F := by
    apply ContinuousLinearMap.ext
    intro v
    change v - I • (J (u z₀) v) = (2 : ℝ) • v
    rw [hJz₀, iCLM_apply, smul_smul, I_mul_I, neg_one_smul, sub_neg_eq_add, two_smul]
  have hBx₀ : B x₀ = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    change v + I • (J (u z₀) v) = 0
    rw [hJz₀, iCLM_apply, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel]
  have hMx₀ : M x₀ = 0 := by simp [M, hBx₀]
  let uAx₀ : (F →L[ℝ] F)ˣ :=
    { val := A x₀
      inv := (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ F
      val_inv := by
        rw [hAx₀]; apply ContinuousLinearMap.ext; intro v
        change (2 : ℝ) • ((2 : ℝ)⁻¹ • v) = v
        rw [smul_smul]; norm_num
      inv_val := by
        rw [hAx₀]; apply ContinuousLinearMap.ext; intro v
        change (2 : ℝ)⁻¹ • ((2 : ℝ) • v) = v
        rw [smul_smul]; norm_num }
  have hJ_at : ContDiffAt ℝ ∞ J x₀ := hJ.contDiffAt (hW.mem_nhds hx₀W)
  have hA_at : ContDiffAt ℝ ∞ A x₀ :=
    contDiffAt_const.sub (((ContinuousLinearMap.compL ℝ F F F) (iCLM F)).contDiff.contDiffAt.comp
      x₀ hJ_at)
  have hB_at : ContDiffAt ℝ ∞ B x₀ :=
    contDiffAt_const.add (((ContinuousLinearMap.compL ℝ F F F) (iCLM F)).contDiff.contDiffAt.comp
      x₀ hJ_at)
  have hM_at : ContDiffAt ℝ ∞ M x₀ := by
    have hinv0 : ContDiffAt ℝ ∞ (Ring.inverse : (F →L[ℝ] F) → (F →L[ℝ] F)) (A x₀) :=
      contDiffAt_ringInverse ℝ uAx₀
    have hinv : ContDiffAt ℝ ∞ (fun x ↦ Ring.inverse (A x)) x₀ := hinv0.comp x₀ hA_at
    exact (ContinuousLinearMap.compL ℝ F F F).isBoundedBilinearMap.contDiff.contDiffAt.comp x₀
      (hinv.prodMk hB_at)
  have hunit_nhds : ∀ᶠ x in 𝓝 x₀, IsUnit (A x) :=
    hA_at.continuousAt.eventually (Units.isOpen.mem_nhds uAx₀.isUnit)
  obtain ⟨ρ₀, hρ₀, hρ₀_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hW.mem_nhds hx₀W) hunit_nhds)
  have hBeltrami_ae : ∀ᵐ z ∂(volume.restrict Ω), u z ∈ ball x₀ ρ₀ →
      (2 : ℂ)⁻¹ • (D z 1 + I • D z I) =
        M (u z) ((2 : ℂ)⁻¹ • (D z 1 - I • D z I)) := by
    filter_upwards [hCR_ae] with z hCRz huz
    have hux : IsUnit (A (u z)) := (hρ₀_sub huz).2
    let p_bar : F := (2 : ℂ)⁻¹ • (D z 1 + I • D z I)
    let p_wir : F := (2 : ℂ)⁻¹ • (D z 1 - I • D z I)
    have hsum : p_bar + p_wir = D z 1 := by
      simp only [p_bar, p_wir, ← smul_add]
      have : D z 1 + I • D z I + (D z 1 - I • D z I) = (2 : ℂ) • D z 1 := by
        rw [two_smul]; abel
      rw [this, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    have hdiff : p_bar - p_wir = I • D z I := by
      simp only [p_bar, p_wir, ← smul_sub]
      have : D z 1 + I • D z I - (D z 1 - I • D z I) = (2 : ℂ) • (I • D z I) := by
        rw [two_smul]; abel
      rw [this, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    have halg : A (u z) p_bar - B (u z) p_wir = I • (D z I - J (u z) (D z 1)) := by
      calc A (u z) p_bar - B (u z) p_wir
          = (p_bar - p_wir) - I • J (u z) (p_bar + p_wir) := by
            change (p_bar - I • J (u z) p_bar) - (p_wir + I • J (u z) p_wir) = _
            rw [map_add, smul_add]
            abel
        _ = I • D z I - I • J (u z) (D z 1) := by rw [hdiff, hsum]
        _ = I • (D z I - J (u z) (D z 1)) := (smul_sub _ _ _).symm
    have hAB : A (u z) p_bar = B (u z) p_wir := by
      rw [← sub_eq_zero, halg, hCRz, sub_self, smul_zero]
    let invA : F →L[ℝ] F := Ring.inverse (A (u z))
    have hinv : invA (A (u z) p_bar) = invA (B (u z) p_wir) := congrArg invA hAB
    have hleft : invA (A (u z) p_bar) = p_bar := by
      change (invA * A (u z)) p_bar = p_bar
      rw [Ring.inverse_mul_cancel _ hux]
      rfl
    rw [hleft] at hinv
    exact hinv
  let α : ℝ≥0 := ((1 : ℝ≥0∞) - 2 / p).toNNReal
  have h2p_lt1 : (2 : ℝ≥0∞) / p < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl (zero_lt_two.trans hp).ne') (Or.inl hp_top)]
    simpa using hp
  have h2p_pos : (0 : ℝ≥0∞) < 2 / p := ENNReal.div_pos two_ne_zero hp_top
  have hα_pos : 0 < α :=
    ENNReal.toNNReal_pos (tsub_pos_of_lt h2p_lt1).ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
  have hα_lt1 : α < 1 := by
    rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal
      (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self), ENNReal.coe_one]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero h2p_pos.ne'
  have hboot : ∀ k : ℕ, ∃ r > 0,
      ball z₀ r ⊆ Ω ∧ MapsTo u (ball z₀ r) (ball x₀ ρ₀) ∧
      ContDiffOn ℝ k u (ball z₀ r) ∧
      ∃ H : ℝ≥0, HolderOnWith H α (iteratedFDeriv ℝ k u) (ball z₀ r) := by
    intro k
    induction k with
    | zero =>
      have hu_at : ContinuousAt u z₀ := hu_cont.continuousAt (Ω.isOpen.mem_nhds hz₀)
      obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp
        (Filter.inter_mem (Ω.isOpen.mem_nhds hz₀)
          (hu_at.preimage_mem_nhds (ball_mem_nhds x₀ hρ₀)))
      let r := r₀ / 2
      have hr : 0 < r := half_pos hr₀
      have hcl_sub : closedBall z₀ r ⊆ Ω := fun z hz ↦
        (hr₀_sub (closedBall_subset_ball (half_lt_self hr₀) hz)).1
      obtain ⟨H₀, hH₀⟩ := hu_wkp.exists_holderOnWith_preciseRepresentative_of_isCompact hp
        (isCompact_closedBall z₀ r) hcl_sub
      have hpr_eq : EqOn (preciseRepresentative volume u) u Ω :=
        eqOn_of_ae_eq_restrict_of_continuousOn Ω.isOpen
          (hu_wkp.continuousOn_preciseRepresentative hp)
          hu_cont (hu_wkp.memLpLoc.ae_eq_preciseRepresentative (one_le_two.trans hp.le)).symm
      refine ⟨r, hr, ball_subset_closedBall.trans hcl_sub,
        fun z hz ↦ (hr₀_sub (ball_subset_ball (half_lt_self hr₀).le hz)).2,
        contDiffOn_zero.mpr (hu_cont.mono (ball_subset_closedBall.trans hcl_sub)),
        H₀, fun x hx y hy ↦ ?_⟩
      have hedist : edist (iteratedFDeriv ℝ 0 u x) (iteratedFDeriv ℝ 0 u y) =
          edist (u x) (u y) := by
        rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
        congr 1
        have h : iteratedFDeriv ℝ 0 u x - iteratedFDeriv ℝ 0 u y =
            (continuousMultilinearCurryFin0 ℝ ℂ F).symm (u x - u y) := by
          ext m; simp [iteratedFDeriv_zero_apply]
        rw [h, LinearIsometryEquiv.norm_map]
      rw [hedist, ← hpr_eq (hcl_sub (ball_subset_closedBall hx)),
        ← hpr_eq (hcl_sub (ball_subset_closedBall hy))]
      exact hH₀ x (ball_subset_closedBall hx) y (ball_subset_closedBall hy)
    | succ k ih =>
      obtain ⟨r, hr, hrΩ, hr_maps, hu_cd, H, hu_H⟩ := ih
      exact bootstrap_step_euclid hp hp_top hα_pos hα_lt1 hu_cont hu_wkp huD hM_at hMx₀
        hBeltrami_ae hr hrΩ hr_maps hu_cd hu_H
  have hsmooth_at : ContDiffAt ℝ ∞ u z₀ := by
    rw [contDiffAt_infty]
    intro k
    obtain ⟨r, hr, -, -, hcd, -⟩ := hboot k
    exact hcd.contDiffAt (ball_mem_nhds z₀ hr)
  refine ⟨hsmooth_at, ?_⟩
  obtain ⟨r₁, hr₁, hr₁Ω, -, hcd₁, -⟩ := hboot 1
  have hweak₁ : HasWeakFDerivOn volume ⟨ball z₀ r₁, isOpen_ball⟩ u (fderiv ℝ u) :=
    hasWeakFDerivOn_of_differentiableOn
      ((hcd₁.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).locallyIntegrableOn
        measurableSet_ball)
      fun z hz ↦ (hcd₁.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hz)
  have hD_eq : fderiv ℝ u =ᵐ[volume.restrict (ball z₀ r₁)] D :=
    hweak₁.ae_eq
      (huD.mono (show (⟨ball z₀ r₁, isOpen_ball⟩ : Opens ℂ) ≤ Ω from hr₁Ω))
  have hCR_ball : ∀ᵐ z ∂(volume.restrict (ball z₀ r₁)),
      fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1) := by
    have hCR_r := ae_restrict_of_ae_restrict_of_subset hr₁Ω hCR_ae
    filter_upwards [hD_eq, hCR_r] with z hDz hCRz
    rw [hDz, hCRz]
  have hcont_L : ContinuousOn (fun z ↦ fderiv ℝ u z I) (ball z₀ r₁) :=
    (hcd₁.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply continuousOn_const
  have hcont_R : ContinuousOn (fun z ↦ J (u z) (fderiv ℝ u z 1)) (ball z₀ r₁) :=
    (hJ.continuousOn.comp (hu_cont.mono hr₁Ω) (huW.mono_left hr₁Ω)).clm_apply
      ((hcd₁.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply continuousOn_const)
  have hEqOn : EqOn (fun z ↦ fderiv ℝ u z I)
      (fun z ↦ J (u z) (fderiv ℝ u z 1)) (ball z₀ r₁) :=
    eqOn_of_ae_eq_restrict_of_continuousOn isOpen_ball hcont_L hcont_R hCR_ball
  exact hEqOn (mem_ball_self hr₁)

end ComplexBootstrap

section GeneralRegularity

/-- **Interior elliptic regularity (`W^{1,p}_loc → C^∞`) for pseudoholomorphic curves.**
A continuous `W^{1,p}_loc` (`2 < p < ∞`) weak solution of `∂_t u = J(u) ∂_s u` on an open
`Ω ⊆ ℂ`, with values in an open `W ⊆ V` where `J` is smooth and squares to `-1`, is smooth
on `Ω` and solves `∂_t u = J(u) ∂_s u` everywhere on `Ω`. -/
public theorem contDiffOn_and_fderiv_I_eq_of_memWkpLoc
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {Ω : Opens ℂ} {W : Set V} (hW : IsOpen W)
    {J : V → V →L[ℝ] V} (hJ : ContDiffOn ℝ ∞ J W)
    (hJsq : ∀ x ∈ W, ∀ v, J x (J x v) = -v)
    {u : ℂ → V} (hu_cont : ContinuousOn u Ω) (huW : MapsTo u Ω W)
    {p : ℝ≥0∞} (hp : 2 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hu_wkp : MemWkpLoc p (Ω : Set ℂ) 1 u)
    {D : ℂ → ℂ →L[ℝ] V} (huD : HasWeakFDerivOn volume Ω u D)
    (hCR_ae : ∀ᵐ z ∂(volume.restrict Ω), D z I = J (u z) (D z 1)) :
    ContDiffOn ℝ ∞ u Ω ∧ ∀ z ∈ Ω, fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1) := by
  have hpt : ∀ z₀ ∈ Ω,
      ContDiffAt ℝ ∞ u z₀ ∧ fderiv ℝ u z₀ I = J (u z₀) (fderiv ℝ u z₀ 1) := by
    intro z₀ hz₀
    obtain ⟨n, Φ, hΦ⟩ :=
      (J (u z₀)).exists_continuousLinearEquiv_euclideanSpace_comp_eq_comp_I_smul
        (ContinuousLinearMap.ext fun v ↦ by simpa using hJsq (u z₀) (huW hz₀) v)
    let e : V ≃L[ℝ] EuclideanSpace ℂ (Fin n) := Φ.symm
    have heJ : ∀ v, e (J (u z₀) v) = I • e v := Φ.symm_apply_eq_I_smul_symm_of_comp_eq hΦ
    let F := EuclideanSpace ℂ (Fin n)
    let W_e : Set F := e.symm ⁻¹' W
    have hW_e : IsOpen W_e := hW.preimage e.symm.continuous
    let J_e : F → F →L[ℝ] F := fun x ↦
      e.toContinuousLinearMap.comp ((J (e.symm x)).comp e.symm.toContinuousLinearMap)
    have hJ_e : ContDiffOn ℝ ∞ J_e W_e := by
      have h1 : ContDiffOn ℝ ∞ (fun x : F ↦ J (e.symm x)) W_e :=
        hJ.comp e.symm.contDiff.contDiffOn (fun _ hx ↦ hx)
      have h2 : ContDiffOn ℝ ∞ (fun x : F ↦ (J (e.symm x)).comp e.symm.toContinuousLinearMap)
          W_e :=
        ((ContinuousLinearMap.compL ℝ F V V).flip
          e.symm.toContinuousLinearMap).contDiff.comp_contDiffOn h1
      exact ((ContinuousLinearMap.compL ℝ F V F)
        e.toContinuousLinearMap).contDiff.comp_contDiffOn h2
    let u_e : ℂ → F := fun z ↦ e (u z)
    have hu_e_cont : ContinuousOn u_e Ω := e.continuous.comp_continuousOn hu_cont
    have hu_e_W : MapsTo u_e Ω W_e := fun z hz ↦ by
      change e.symm (e (u z)) ∈ W
      rw [e.symm_apply_apply]
      exact huW hz
    have hu_e_wkp : MemWkpLoc p (Ω : Set ℂ) 1 u_e :=
      (e.comp_memWkpLoc_iff (p := p) (U := (Ω : Set ℂ)) (k := 1)).mpr hu_wkp
    let D_e : ℂ → ℂ →L[ℝ] F := fun z ↦ e.toContinuousLinearMap.comp (D z)
    have hu_e_D : HasWeakFDerivOn volume Ω u_e D_e := huD.clm_comp e.toContinuousLinearMap
    have hCR_e : ∀ᵐ z ∂(volume.restrict Ω), D_e z I = J_e (u_e z) (D_e z 1) := by
      filter_upwards [hCR_ae] with z hz
      simp only [D_e, J_e, u_e, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        e.symm_apply_apply, hz]
    have hJ_ez₀ : J_e (u_e z₀) = iCLM F := by
      ext w
      simp only [J_e, u_e, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        e.symm_apply_apply, iCLM_apply]
      rw [heJ (e.symm w), e.apply_symm_apply]
    obtain ⟨hcd_e, hcr_e⟩ := contDiffAt_and_fderiv_I_eq_of_memWkpLoc_euclid hW_e hJ_e hu_e_cont
      hu_e_W hp hp_top hu_e_wkp hu_e_D hCR_e hz₀ hJ_ez₀
    have hu_eq : u = fun z ↦ e.symm (u_e z) := funext fun z ↦ (e.symm_apply_apply (u z)).symm
    have hcd_u : ContDiffAt ℝ ∞ u z₀ := by
      rw [hu_eq]
      exact e.symm.contDiff.contDiffAt.comp z₀ hcd_e
    have hfd_e : fderiv ℝ u_e z₀ = e.toContinuousLinearMap.comp (fderiv ℝ u z₀) :=
      e.toContinuousLinearMap.hasFDerivAt.comp z₀
        (hcd_u.differentiableAt (by simp)).hasFDerivAt |>.fderiv
    refine ⟨hcd_u, ?_⟩
    apply e.injective
    have h1 : e (fderiv ℝ u z₀ I) = fderiv ℝ u_e z₀ I := by
      rw [hfd_e]; rfl
    rw [h1, hcr_e]
    simp only [J_e, u_e, hfd_e, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      e.symm_apply_apply]
  exact ⟨fun z hz ↦ (hpt z hz).1.contDiffWithinAt, fun z hz ↦ (hpt z hz).2⟩

/-- Every `C¹` pseudoholomorphic curve for a smooth almost complex structure is `C^∞`. -/
public theorem contDiffOn_of_contDiffOn_one_jHolomorphic
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {W : Set V} (hW : IsOpen W)
    {J : V → V →L[ℝ] V} (hJ : ContDiffOn ℝ ∞ J W)
    (hJsq : ∀ x ∈ W, ∀ v, J x (J x v) = -v)
    {u : ℂ → V} (hu : ContDiffOn ℝ 1 u Ω) (huW : MapsTo u Ω W)
    (hCR : ∀ z ∈ Ω, fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1)) :
    ContDiffOn ℝ ∞ u Ω := by
  let U : Opens ℂ := ⟨Ω, hΩ⟩
  have hu_wkp : MemWkpLoc (3 : ℝ≥0∞) (U : Set ℂ) 1 u := hu.memWkpLoc subset_rfl
  have huD : HasWeakFDerivOn volume U u (fderiv ℝ u) :=
    hasWeakFDerivOn_of_differentiableOn
      ((hu.continuousOn_fderiv_of_isOpen hΩ le_rfl).locallyIntegrableOn hΩ.measurableSet)
      fun z hz ↦ (hu.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hz)
  have hCR_ae : ∀ᵐ z ∂(volume.restrict U), fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1) := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    exact hCR z hz
  exact (contDiffOn_and_fderiv_I_eq_of_memWkpLoc hW hJ hJsq hu.continuousOn huW
    (by norm_num : (2 : ℝ≥0∞) < 3) (by simp) hu_wkp huD hCR_ae).1

/-- Every locally Lipschitz almost-everywhere `J`-holomorphic curve for a smooth `J` is `C^∞`
and solves the Cauchy–Riemann equation pointwise everywhere. -/
public theorem contDiffOn_and_fderiv_I_eq_of_locallyLipschitzOn_ae
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {W : Set V} (hW : IsOpen W)
    {J : V → V →L[ℝ] V} (hJ : ContDiffOn ℝ ∞ J W)
    (hJsq : ∀ x ∈ W, ∀ v, J x (J x v) = -v)
    {u : ℂ → V} (hu : LocallyLipschitzOn Ω u) (huW : MapsTo u Ω W)
    (hCR_ae : ∀ᵐ z ∂(volume.restrict Ω), fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1)) :
    ContDiffOn ℝ ∞ u Ω ∧ ∀ z ∈ Ω, fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1) := by
  classical
  let U : Opens ℂ := ⟨Ω, hΩ⟩
  have huD : HasWeakFDerivOn volume U u (fderiv ℝ u) := hu.hasWeakFDerivOn_fderiv
  have hDf_loc : MemLpLoc (3 : ℝ≥0∞) Ω (fderiv ℝ u) := by
    refine memLpLoc_iff.2 fun K hKΩ hK ↦ ?_
    have hball_open : ∀ x : ℂ, ∃ U_x : Set ℂ, IsOpen U_x ∧ (x ∈ K → x ∈ U_x) ∧
        ∃ L : ℝ≥0, x ∈ K → ∀ z ∈ U_x, ‖fderiv ℝ u z‖ ≤ L := by
      intro x
      by_cases hx : x ∈ K
      · obtain ⟨L, s, hs, hL⟩ := hu (hKΩ hx)
        rw [hΩ.nhdsWithin_eq (hKΩ hx)] at hs
        obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp
          (Filter.inter_mem (hΩ.mem_nhds (hKΩ hx)) hs)
        have hL_ball : LipschitzOnWith L u (ball x r) := hL.mono fun y hy ↦ (hr_sub hy).2
        refine ⟨ball x r, isOpen_ball, fun _ ↦ mem_ball_self hr, L, fun _ z hz ↦ ?_⟩
        exact norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hz) hL_ball
      · exact ⟨∅, isOpen_empty, fun h ↦ (hx h).elim, 0, fun h ↦ (hx h).elim⟩
    choose U_x hU_open hU_mem L_x hL_bd using hball_open
    obtain ⟨t, htK, htfin, htcov⟩ := hK.elim_finite_subcover_image (fun x _ ↦ hU_open x)
      (fun x hx ↦ mem_biUnion hx (hU_mem x hx))
    let s : Finset ℂ := htfin.toFinset
    let M : ℝ := ∑ x ∈ s, (L_x x : ℝ)
    have hbound : ∀ z ∈ K, ‖fderiv ℝ u z‖ ≤ M := by
      intro z hz
      obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.1 (htcov hz)
      have hxs : x ∈ s := htfin.mem_toFinset.2 hxt
      calc ‖fderiv ℝ u z‖ ≤ (L_x x : ℝ) := hL_bd x (htK hxt) z hzx
        _ ≤ M := Finset.single_le_sum (f := fun y ↦ (L_x y : ℝ))
            (fun y _ ↦ NNReal.coe_nonneg _) hxs
    have hfin : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    exact MemLp.of_bound (measurable_fderiv ℝ u).aestronglyMeasurable M
      (ae_restrict_of_forall_mem hK.measurableSet hbound)
  have hu_wkp : MemWkpLoc (3 : ℝ≥0∞) (U : Set ℂ) 1 u :=
    memWkpLoc_succ_iff_of_isOpen.2 ⟨hu.continuousOn.memLpLoc, fderiv ℝ u, huD,
      memWkpLoc_zero_iff.2 hDf_loc⟩
  exact contDiffOn_and_fderiv_I_eq_of_memWkpLoc hW hJ hJsq hu.continuousOn huW
    (by norm_num : (2 : ℝ≥0∞) < 3) (by simp) hu_wkp huD hCR_ae

end GeneralRegularity

section RemovableSingularity

/-- **Smooth removal of singularities for finite-energy `J`-holomorphic curves.**
A finite-energy `J`-holomorphic curve on a punctured disc `ball z₀ R \ {z₀}` with image in a
compact subset `K ⊆ W` extends smoothly across `z₀` to a `C^∞` `J`-holomorphic curve on
`ball z₀ R` taking values in `K`. -/
public theorem SymplecticForm.exists_contDiffOn_extend_of_finite_energy
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (om : SymplecticForm V) {J₀ : AlmostComplexStructure V}
    {u : ℂ → V} {J : V → V →L[ℝ] V} {z₀ : ℂ} {R c : ℝ} {W K : Set V}
    (hg : ∀ v w, om v (J₀ w) = ⟪v, w⟫) (hc : 0 < c) (hR : 0 < R)
    (hW : IsOpen W) (hJ : ContDiffOn ℝ ∞ J W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hJsq : ∀ x ∈ W, ∀ v, J x (J x v) = -v)
    (hu : ContDiffOn ℝ ∞ u (ball z₀ R \ {z₀}))
    (hCR : ∀ z ∈ ball z₀ R \ {z₀}, fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1))
    (huK : MapsTo u (ball z₀ R \ {z₀}) K)
    (htame : ∀ z ∈ ball z₀ R \ {z₀}, ∀ v, c * ‖v‖ ^ 2 ≤ om v (J (u z) v))
    (henergy : IntegrableOn (fun z ↦ ‖fderiv ℝ u z 1‖ ^ 2) (ball z₀ R)) :
    ∃ u' : ℂ → V, EqOn u' u (ball z₀ R \ {z₀}) ∧ ContDiffOn ℝ ∞ u' (ball z₀ R) ∧
      MapsTo u' (ball z₀ R) K ∧
      ∀ z ∈ ball z₀ R, fderiv ℝ u' z I = J (u' z) (fderiv ℝ u' z 1) := by
  classical
  have hJ2 : ContDiffOn ℝ 2 J W := hJ.of_le (by simp)
  have hJsqK : ∀ x ∈ K, ∀ v, J x (J x v) = -v := fun x hx ↦ hJsq x (hKW hx)
  have hu3 : ContDiffOn ℝ 3 u (ball z₀ R \ {z₀}) := hu.of_le (by simp)
  obtain ⟨q₁, hq₁K, hcont₁, hmaps₁, hweak₁⟩ :=
    om.exists_hasWeakFDerivOn_update_of_finite_energy hg hc hR hW hJ2 hK hKW hJsqK hu3 hCR huK
      htame henergy
  obtain ⟨q₂, -, hcont₂, -, ε, hε, hεR, p, hp, hmemLp⟩ :=
    om.exists_continuousOn_update_memLp_fderiv_of_finite_energy hg hc hR hW hJ2 hK hKW hJsqK hu3
      hCR huK htame henergy
  -- Both continuous fillings agree at `z₀` by uniqueness of limits on the punctured neighborhood.
  have hq_eq : q₁ = q₂ := by
    have ht1 : Tendsto u (𝓝[≠] z₀) (𝓝 q₁) := by
      have h1 : Tendsto (Function.update u z₀ q₁) (𝓝[≠] z₀) (𝓝 q₁) := by
        simpa [Function.update_self] using
          ((hcont₁.continuousAt (ball_mem_nhds z₀ hR)).tendsto).mono_left nhdsWithin_le_nhds
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact Function.update_of_ne hz _ _
    have ht2 : Tendsto u (𝓝[≠] z₀) (𝓝 q₂) := by
      have h2 : Tendsto (Function.update u z₀ q₂) (𝓝[≠] z₀) (𝓝 q₂) := by
        simpa [Function.update_self] using
          ((hcont₂.continuousAt (ball_mem_nhds z₀ hR)).tendsto).mono_left nhdsWithin_le_nhds
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact Function.update_of_ne hz _ _
    exact tendsto_nhds_unique ht1 ht2
  subst hq_eq
  let u' : ℂ → V := Function.update u z₀ q₁
  have hu'_eq : EqOn u' u (ball z₀ R \ {z₀}) := fun z hz ↦ Function.update_of_ne hz.2 _ _
  have hu'_weak_ε : HasWeakFDerivOn volume ⟨ball z₀ ε, isOpen_ball⟩ u' (fderiv ℝ u) :=
    hweak₁.mono (ball_subset_ball hεR.le)
  have hfd_ae : fderiv ℝ u =ᵐ[volume.restrict (ball z₀ ε)] fderiv ℝ u' := by
    filter_upwards [ae_restrict_of_ae (volume.ae_ne z₀)] with z hz
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [eventually_ne_nhds hz] with w hw
    exact (Function.update_of_ne hw _ _).symm
  have hDu_memLp : MemLp (fderiv ℝ u) (ENNReal.ofReal p) (volume.restrict (ball z₀ ε)) :=
    hmemLp.ae_eq hfd_ae.symm
  have hu'_wkp : MemWkpLoc (ENNReal.ofReal p) (ball z₀ ε) 1 u' := by
    refine memWkpLoc_succ_iff_of_isOpen.2 ⟨(hcont₁.mono (ball_subset_ball hεR.le)).memLpLoc,
      fderiv ℝ u, hu'_weak_ε, memWkpLoc_zero_iff.2 ?_⟩
    exact memLpLoc_iff.2 fun C hC _ ↦ hDu_memLp.mono_measure (Measure.restrict_mono hC le_rfl)
  have hp_en : (2 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr hp
  have hCR_ae : ∀ᵐ z ∂(volume.restrict (ball z₀ ε)),
      fderiv ℝ u z I = J (u' z) (fderiv ℝ u z 1) := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (volume.ae_ne z₀)] with z hz hzne
    have hzR : z ∈ ball z₀ R \ {z₀} := ⟨ball_subset_ball hεR.le hz, hzne⟩
    rw [hu'_eq hzR]
    exact hCR z hzR
  obtain ⟨hcd_ε, hcr_ε⟩ := contDiffOn_and_fderiv_I_eq_of_memWkpLoc
    (Ω := ⟨ball z₀ ε, isOpen_ball⟩) hW hJ hJsq (hcont₁.mono (ball_subset_ball hεR.le))
    (fun z hz ↦ hKW (hmaps₁ (ball_subset_ball hεR.le hz)))
    hp_en ENNReal.ofReal_ne_top hu'_wkp hu'_weak_ε hCR_ae
  refine ⟨u', hu'_eq, ?_, hmaps₁, ?_⟩
  · intro z hz
    by_cases hzz : z = z₀
    · rw [hzz]
      exact (hcd_ε.contDiffAt (ball_mem_nhds z₀ hε)).contDiffWithinAt
    · have hnhds : ball z₀ R \ {z₀} ∈ 𝓝 z :=
        (isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hz, hzz⟩
      have hev : u' =ᶠ[𝓝 z] u := Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hnhds, hu'_eq⟩
      exact ((hu.contDiffAt hnhds).congr_of_eventuallyEq hev).contDiffWithinAt
  · intro z hz
    by_cases hzz : z = z₀
    · rw [hzz]
      exact hcr_ε z₀ (mem_ball_self hε)
    · have hnhds : ball z₀ R \ {z₀} ∈ 𝓝 z :=
        (isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hz, hzz⟩
      have hev : u' =ᶠ[𝓝 z] u := Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hnhds, hu'_eq⟩
      rw [hev.fderiv_eq, hu'_eq ⟨hz, hzz⟩]
      exact hCR z ⟨hz, hzz⟩

end RemovableSingularity

section L2DerivativeConvergence

/-- Standard compatible complex structure on `EuclideanSpace ℝ (Fin n × Fin 2)` sending
`e_{(i, 0)} ↦ e_{(i, 1)}` and `e_{(i, 1)} ↦ -e_{(i, 0)}`. -/
private def stdProdJ (n : ℕ) : AlmostComplexStructure (EuclideanSpace ℝ (Fin n × Fin 2)) where
  toLinearMap :=
    { toFun := fun v ↦ WithLp.toLp 2 fun p ↦ if p.2 = 0 then -v (p.1, 1) else v (p.1, 0)
      map_add' := fun u v ↦ by
        ext p; by_cases h : p.2 = 0 <;> simp [h]; ring
      map_smul' := fun r v ↦ by
        ext p; by_cases h : p.2 = 0 <;> simp [h] }
  square_neg := LinearMap.ext fun v ↦ by
    ext ⟨i, a⟩
    fin_cases a <;> simp

private def stdProdOmegaBilin (n : ℕ) :
    LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin n × Fin 2)) :=
  LinearMap.mk₂ ℝ (fun v w ↦ ∑ i : Fin n, (v (i, 0) * w (i, 1) - v (i, 1) * w (i, 0)))
    (fun u v w ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; simp; ring)
    (fun r v w ↦ by
      simp only [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; simp; ring)
    (fun v u w ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; simp; ring)
    (fun r v w ↦ by
      simp only [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; simp; ring)

private lemma stdProdOmegaBilin_isAlt (n : ℕ) : (stdProdOmegaBilin n).IsAlt := fun v ↦ by
  change ∑ i : Fin n, (v (i, 0) * v (i, 1) - v (i, 1) * v (i, 0)) = 0
  refine Finset.sum_eq_zero fun i _ ↦ ?_; ring

/-- Standard symplectic form on `EuclideanSpace ℝ (Fin n × Fin 2)` compatible with `stdProdJ n`
and the Euclidean inner product. -/
private def stdProdOmega (n : ℕ) : SymplecticForm (EuclideanSpace ℝ (Fin n × Fin 2)) where
  toBilinForm := stdProdOmegaBilin n
  isAlt := stdProdOmegaBilin_isAlt n
  nondegenerate := by
    refine (LinearMap.IsAlt.isRefl (B := stdProdOmegaBilin n)
      (stdProdOmegaBilin_isAlt n)).nondegenerate_iff_separatingLeft.mpr fun v hv ↦ ?_
    have h0 := hv (stdProdJ n v)
    change ∑ i : Fin n, (v (i, 0) * (stdProdJ n v) (i, 1) -
      v (i, 1) * (stdProdJ n v) (i, 0)) = 0 at h0
    have hsum : ∑ i : Fin n, (v (i, 0) ^ 2 + v (i, 1) ^ 2) = 0 := by
      convert h0 using 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [stdProdJ]; ring
    ext ⟨i, a⟩
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ v (j, 0) ^ 2 + v (j, 1) ^ 2 :=
      fun j _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i (Finset.mem_univ _)
    fin_cases a
    · change v (i, 0) = 0; nlinarith [sq_nonneg (v (i, 0)), sq_nonneg (v (i, 1))]
    · change v (i, 1) = 0; nlinarith [sq_nonneg (v (i, 0)), sq_nonneg (v (i, 1))]

private lemma stdProdOmega_apply_stdProdJ (n : ℕ)
    (v w : EuclideanSpace ℝ (Fin n × Fin 2)) :
    stdProdOmega n v (stdProdJ n w) = ⟪v, w⟫ := by
  change ∑ i : Fin n, (v (i, 0) * (stdProdJ n w) (i, 1) - v (i, 1) * (stdProdJ n w) (i, 0)) = _
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp [stdProdJ, mul_comm]

/-- Any almost complex structure `J₀` on a finite-dimensional real normed space is conjugate by a
continuous linear equivalence to `stdProdJ n` on `EuclideanSpace ℝ (Fin n × Fin 2)`. -/
private theorem exists_cle_stdProdJ
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (J₀ : V →L[ℝ] V) (hJsq : ∀ v, J₀ (J₀ v) = -v) :
    ∃ (n : ℕ) (e : V ≃L[ℝ] EuclideanSpace ℝ (Fin n × Fin 2)),
      ∀ v, e (J₀ v) = stdProdJ n (e v) := by
  obtain ⟨n, Φ, hΦ⟩ := J₀.exists_continuousLinearEquiv_euclideanSpace_comp_eq_comp_I_smul
    (ContinuousLinearMap.ext fun v ↦ by simpa using hJsq v)
  let e₁ : V ≃L[ℝ] EuclideanSpace ℂ (Fin n) := Φ.symm
  have he₁ : ∀ v, e₁ (J₀ v) = I • e₁ v := Φ.symm_apply_eq_I_smul_symm_of_comp_eq hΦ
  let Φ_lin : EuclideanSpace ℂ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin 2) :=
    { toFun := fun w ↦ WithLp.toLp 2 fun p ↦ if p.2 = 0 then (w p.1).re else (w p.1).im
      map_add' := fun u v ↦ by
        ext p; by_cases h : p.2 = 0 <;> simp [h]
      map_smul' := fun r v ↦ by
        ext p; by_cases h : p.2 = 0 <;> simp [h] }
  let Ψ_lin : EuclideanSpace ℝ (Fin n × Fin 2) →ₗ[ℝ] EuclideanSpace ℂ (Fin n) :=
    { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ (v (i, 0) : ℂ) + (v (i, 1) : ℂ) * I
      map_add' := fun u v ↦ by
        ext i
        change ((u + v) (i, 0) : ℂ) + ((u + v) (i, 1) : ℂ) * I =
          ((u (i, 0) : ℂ) + (u (i, 1) : ℂ) * I) + ((v (i, 0) : ℂ) + (v (i, 1) : ℂ) * I)
        simp only [PiLp.add_apply, Complex.ofReal_add, add_mul]; ring
      map_smul' := fun r v ↦ by
        ext i
        change ((r • v) (i, 0) : ℂ) + ((r • v) (i, 1) : ℂ) * I =
          (r : ℂ) * ((v (i, 0) : ℂ) + (v (i, 1) : ℂ) * I)
        simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring }
  have hΦΨ : ∀ v, Φ_lin (Ψ_lin v) = v := fun v ↦ by
    ext ⟨i, a⟩
    fin_cases a <;> simp [Φ_lin, Ψ_lin]
  have hΨΦ : ∀ w, Ψ_lin (Φ_lin w) = w := fun w ↦ by
    ext i
    simp [Φ_lin, Ψ_lin, Complex.re_add_im]
  let e₂ : EuclideanSpace ℂ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n × Fin 2) :=
    (LinearEquiv.ofLinearMap Φ_lin Ψ_lin
      (LinearMap.ext hΦΨ) (LinearMap.ext hΨΦ)).toContinuousLinearEquiv
  refine ⟨n, e₁.trans e₂, fun v ↦ ?_⟩
  simp only [ContinuousLinearEquiv.trans_apply, he₁ v]
  ext ⟨i, a⟩
  fin_cases a <;> simp [e₂, Φ_lin, stdProdJ]

/-- Local `L²` convergence of coordinate partial derivatives around `z₀ ∈ Ω`. -/
private theorem exists_ball_tendsto_partial_deriv_sub_sq_zero
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {W : Set V} (hW : IsOpen W)
    {J : V → V →L[ℝ] V} (hJ : ContinuousOn J W) (hJsq : ∀ x ∈ W, ∀ v, J x (J x v) = -v)
    {u : ℕ → ℂ → V} {v : ℂ → V}
    (hu : ∀ k, ContDiffOn ℝ 2 (u k) Ω) (hv : ContDiffOn ℝ 2 v Ω)
    (hvW : MapsTo v Ω W)
    (hCRu : ∀ k, ∀ z ∈ Ω, fderiv ℝ (u k) z I = J (u k z) (fderiv ℝ (u k) z 1))
    (hCRv : ∀ z ∈ Ω, fderiv ℝ v z I = J (v z) (fderiv ℝ v z 1))
    (hlim : TendstoLocallyUniformlyOn u v atTop Ω) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) :
    ∃ (n : ℕ) (e : V ≃L[ℝ] EuclideanSpace ℝ (Fin n × Fin 2)) (r : ℝ),
      0 < r ∧ closedBall z₀ r ⊆ Ω ∧
      Tendsto (fun k ↦ ∫ z in ball z₀ r,
        (‖fderiv ℝ (fun w ↦ e (u k w)) z 1 - fderiv ℝ (fun w ↦ e (v w)) z 1‖ ^ 2 +
         ‖fderiv ℝ (fun w ↦ e (u k w)) z I - fderiv ℝ (fun w ↦ e (v w)) z I‖ ^ 2))
        atTop (𝓝 0) := by
  obtain ⟨n, e, heJ⟩ := exists_cle_stdProdJ (J (v z₀)) (hJsq (v z₀) (hvW hz₀))
  let F := EuclideanSpace ℝ (Fin n × Fin 2)
  let J₀ := stdProdJ n
  let W_e : Set F := e.symm ⁻¹' W
  have hW_e : IsOpen W_e := hW.preimage e.symm.continuous
  let J_e : F → F →L[ℝ] F := fun x ↦
    e.toContinuousLinearMap.comp ((J (e.symm x)).comp e.symm.toContinuousLinearMap)
  have hJ_e_cont : ContinuousOn J_e W_e := by
    have h1 : ContinuousOn (fun x : F ↦ J (e.symm x)) W_e :=
      hJ.comp e.symm.continuous.continuousOn (fun _ hx ↦ hx)
    have h2 : ContinuousOn (fun x : F ↦ (J (e.symm x)).comp e.symm.toContinuousLinearMap) W_e :=
      ((ContinuousLinearMap.compL ℝ F V V).flip
        e.symm.toContinuousLinearMap).continuous.comp_continuousOn h1
    exact ((ContinuousLinearMap.compL ℝ F V F)
      e.toContinuousLinearMap).continuous.comp_continuousOn h2
  have hJ_ez₀ : J_e (e (v z₀)) = J₀.toLinearMap.toContinuousLinearMap := by
    ext w
    simp only [J_e, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      e.symm_apply_apply, LinearMap.coe_toContinuousLinearMap']
    rw [heJ (e.symm w), e.apply_symm_apply]
  have hJ_e_sq : ∀ x ∈ W_e, ∀ w, J_e x (J_e x w) = -w := fun x hx w ↦ by
    simp only [J_e, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      e.symm_apply_apply, hJsq (e.symm x) hx, map_neg, e.apply_symm_apply]
  have hJ_e_at : ContinuousAt J_e (e (v z₀)) := hJ_e_cont.continuousAt (hW_e.mem_nhds (by
    change e.symm (e (v z₀)) ∈ W; rw [e.symm_apply_apply]; exact hvW hz₀))
  have hclose_nhds : ∀ᶠ x in 𝓝 (e (v z₀)),
      ‖J_e x - J₀.toLinearMap.toContinuousLinearMap‖ < 1 / 2 :=
    hJ_e_at.eventually (by
      have : J_e (e (v z₀)) ∈ ball (J₀.toLinearMap.toContinuousLinearMap) (1 / 2) := by
        rw [hJ_ez₀]; exact mem_ball_self (by norm_num)
      filter_upwards [isOpen_ball.mem_nhds this] with A hA
      simpa only [Metric.mem_ball, dist_eq_norm] using hA)
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hW_e.mem_nhds (by
      change e.symm (e (v z₀)) ∈ W; rw [e.symm_apply_apply]; exact hvW hz₀)) hclose_nhds)
  have hv_e_at : ContinuousAt (fun z ↦ e (v z)) z₀ :=
    (e.continuous.comp_continuousOn hv.continuousOn).continuousAt (hΩ.mem_nhds hz₀)
  obtain ⟨R, hR, hR_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hΩ.mem_nhds hz₀)
      (hv_e_at.preimage_mem_nhds (ball_mem_nhds (e (v z₀)) (half_pos hρ))))
  let r := R / 4
  have hr : 0 < r := by positivity
  have h2r_sub : closedBall z₀ (2 * r) ⊆ Ω := fun z hz ↦
    (hR_sub (closedBall_subset_ball (by linarith [show r = R / 4 from rfl]) hz)).1
  have h3r_sub : ball z₀ (3 * r) ⊆ Ω := fun z hz ↦
    (hR_sub (ball_subset_ball (by linarith [show r = R / 4 from rfl]) hz)).1
  -- Cutoffs `χ` (supported in `ball z₀ (2*r)`, `1` on `closedBall z₀ r`) and `ψ`
  -- (supported in `ball z₀ (3*r)`, `1` on `closedBall z₀ (2*r)`).
  obtain ⟨χ, hχ_sm, -, hχ_one, hχ_cpt, hχ_supp⟩ :=
    (isCompact_closedBall z₀ r).exists_contDiff_cutoff_eventuallyEq_one
      (isOpen_ball (x := z₀) (ε := 2 * r)) (closedBall_subset_ball (by linarith))
  obtain ⟨ψ, hψ_sm, -, hψ_one, -, hψ_supp⟩ :=
    (isCompact_closedBall z₀ (2 * r)).exists_contDiff_cutoff_eventuallyEq_one
      (isOpen_ball (x := z₀) (ε := 3 * r)) (closedBall_subset_ball (by linarith))
  let E_rp : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  let χ_p : ℝ × ℝ → ℝ := χ ∘ E_rp.symm
  have hχ_p_sm : ContDiff ℝ 2 χ_p := (hχ_sm.of_le (by simp)).comp E_rp.symm.contDiff
  have hχ_p_cpt : HasCompactSupport χ_p :=
    hχ_cpt.comp_homeomorph E_rp.symm.toHomeomorph
  have hχ_p_supp : ∀ p ∈ tsupport χ_p, E_rp.symm p ∈ ball z₀ (2 * r) := by
    intro p hp
    have hmem : E_rp.symm p ∈ tsupport χ := by
      have heq := tsupport_comp_eq_preimage (g := χ) E_rp.symm.toHomeomorph
      have : p ∈ E_rp.symm ⁻¹' tsupport χ := heq ▸ hp
      exact this
    exact hχ_supp hmem
  have hU_unif : TendstoUniformlyOn (fun k z ↦ e (u k z)) (fun z ↦ e (v z)) atTop
      (closedBall z₀ (2 * r)) := by
    have h0 := (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).1 hlim
      (closedBall z₀ (2 * r)) h2r_sub (isCompact_closedBall z₀ (2 * r))
    exact e.toContinuousLinearMap.uniformContinuous.comp_tendstoUniformlyOn h0
  have hball_ev :
      ∀ᶠ k in atTop, ∀ z ∈ closedBall z₀ (2 * r), e (u k z) ∈ ball (e (v z₀)) ρ := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hU_unif (ρ / 2) (half_pos hρ)] with k hk z hz
    have h1 : dist (e (v z)) (e (v z₀)) < ρ / 2 :=
      (hR_sub (closedBall_subset_ball (by linarith [show r = R / 4 from rfl]) hz)).2
    have h2 : dist (e (u k z)) (e (v z)) < ρ / 2 := by
      simpa only [dist_comm] using hk z hz
    calc dist (e (u k z)) (e (v z₀))
        ≤ dist (e (u k z)) (e (v z)) + dist (e (v z)) (e (v z₀)) := dist_triangle _ _ _
      _ < ρ / 2 + ρ / 2 := add_lt_add h2 h1
      _ = ρ := add_halves ρ
  -- Uniform convergence of `J_e (e (u k z)) - J_e (e (v z))` to `0` on `closedBall z₀ (2*r)`.
  have hJ_unif : TendstoUniformlyOn (fun k z ↦ J_e (e (u k z))) (fun z ↦ J_e (e (v z))) atTop
      (closedBall z₀ (2 * r)) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
    have hK_img : IsCompact (closedBall (e (v z₀)) (ρ / 2)) := isCompact_closedBall _ _
    -- Actually `closedBall (e (v z₀)) (3 * ρ / 4) ⊆ ball (e (v z₀)) ρ ⊆ W_e` is compact.
    have hK_sub : closedBall (e (v z₀)) (3 * ρ / 4) ⊆ W_e := fun x hx ↦
      (hρ_sub (closedBall_subset_ball (by linarith) hx)).1
    have huc : UniformContinuousOn J_e (closedBall (e (v z₀)) (3 * ρ / 4)) :=
      (isCompact_closedBall _ _).uniformContinuousOn_of_continuous (hJ_e_cont.mono hK_sub)
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hU_unif (min δ (ρ / 4))
      (lt_min hδ (by positivity))] with k hk z hz
    have hv_mem : e (v z) ∈ closedBall (e (v z₀)) (3 * ρ / 4) := by
      have h1 : dist (e (v z)) (e (v z₀)) < ρ / 2 :=
        (hR_sub (closedBall_subset_ball (by linarith [show r = R / 4 from rfl]) hz)).2
      exact Metric.mem_closedBall.mpr (by linarith)
    have hu_mem : e (u k z) ∈ closedBall (e (v z₀)) (3 * ρ / 4) := by
      have h1 : dist (e (v z)) (e (v z₀)) < ρ / 2 :=
        (hR_sub (closedBall_subset_ball (by linarith [show r = R / 4 from rfl]) hz)).2
      have h2 : dist (e (v z)) (e (u k z)) < ρ / 4 := (hk z hz).trans_le (min_le_right _ _)
      have htri : dist (e (u k z)) (e (v z₀)) ≤
          dist (e (v z)) (e (u k z)) + dist (e (v z)) (e (v z₀)) := by
        rw [dist_comm (e (v z)) (e (u k z))]
        exact dist_triangle _ _ _
      exact Metric.mem_closedBall.mpr (htri.trans (by linarith))
    exact hδ_uc _ hv_mem _ hu_mem ((hk z hz).trans_le (min_le_left _ _))
  -- Bounds on `‖∂_t (e ∘ v)‖`, `|χ|`, `‖fderiv χ‖` on `closedBall z₀ (2*r)`.
  obtain ⟨Mv, hMv⟩ := (isCompact_closedBall z₀ (2 * r)).exists_bound_of_continuousOn
    ((((e.contDiff.comp_contDiffOn hv).continuousOn_fderiv_of_isOpen hΩ (by norm_num)).clm_apply
      (continuousOn_const (c := (I : ℂ)))).mono h2r_sub)
  obtain ⟨Mχ, hMχ⟩ := (isCompact_closedBall z₀ (2 * r)).exists_bound_of_continuousOn
    hχ_sm.continuous.continuousOn
  obtain ⟨Mdχ, hMdχ⟩ := (isCompact_closedBall z₀ (2 * r)).exists_bound_of_continuousOn
    (hχ_sm.continuous_fderiv (by simp)).continuousOn
  have hMv_nn : 0 ≤ max Mv 0 := le_max_right _ _
  have hMχ_nn : 0 ≤ max Mχ 0 := le_max_right _ _
  have hMdχ_nn : 0 ≤ max Mdχ 0 := le_max_right _ _
  have hvol_lt : volume (closedBall z₀ (2 * r)) < ⊤ := measure_closedBall_lt_top
  let Vc : ℝ := (volume (closedBall z₀ (2 * r))).toReal
  have hVc_nn : 0 ≤ Vc := ENNReal.toReal_nonneg
  -- Step 1: Bound `∫_{ball z₀ r} (‖∂_s d_k‖² + ‖∂_t d_k‖²)` via `InteriorEstimate`.
  have h_part_tendsto : Tendsto (fun k ↦ ∫ z in ball z₀ r,
      (‖fderiv ℝ (fun w ↦ e (u k w)) z 1 - fderiv ℝ (fun w ↦ e (v w)) z 1‖ ^ 2 +
       ‖fderiv ℝ (fun w ↦ e (u k w)) z I - fderiv ℝ (fun w ↦ e (v w)) z I‖ ^ 2))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let C_est : ℝ := (16 * (max Mχ 0) ^ 2 * (max Mv 0) ^ 2 + 260 * (max Mdχ 0) ^ 2) * Vc + 1
    have hC_pos : 0 < C_est := by positivity
    let η : ℝ := Real.sqrt (ε / (2 * C_est))
    have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
    have hη_sq : η ^ 2 = ε / (2 * C_est) := Real.sq_sqrt (by positivity)
    have hev := Filter.eventually_atTop.1 (hball_ev.and
      ((Metric.tendstoUniformlyOn_iff.1 hU_unif η hη_pos).and
        (Metric.tendstoUniformlyOn_iff.1 hJ_unif η hη_pos)))
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun k hk ↦ ?_⟩
    obtain ⟨hk_ball, hk_U, hk_J⟩ := hN k hk
    -- Globally `C²` cutoff difference `d_k` on `ℝ × ℝ`.
    let d_c : ℂ → F := fun z ↦ ψ z • (e (u k z) - e (v z))
    have hd_c_cd : ContDiff ℝ 2 d_c := by
      rw [contDiff_iff_contDiffAt]
      intro z
      by_cases hz : z ∈ ball z₀ (3 * r)
      · have hnhds : ball z₀ (3 * r) ∈ 𝓝 z := isOpen_ball.mem_nhds hz
        have h1 : ContDiffOn ℝ 2 (fun w ↦ e (u k w) - e (v w)) (ball z₀ (3 * r)) :=
          ((e.contDiff.comp_contDiffOn (hu k)).sub (e.contDiff.comp_contDiffOn hv)).mono h3r_sub
        exact ((hψ_sm.of_le (by simp)).contDiffAt).smul (h1.contDiffAt hnhds)
      · have hnt : z ∉ tsupport ψ := fun ht ↦ hz (hψ_supp ht)
        have hev0 : d_c =ᶠ[𝓝 z] 0 := by
          filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnt] with w hw
          simp [d_c, image_eq_zero_of_notMem_tsupport hw]
        exact contDiffAt_const.congr_of_eventuallyEq hev0
    let d_p : ℝ × ℝ → F := d_c ∘ E_rp.symm
    have hd_p_cd : ContDiff ℝ 2 d_p := hd_c_cd.comp E_rp.symm.contDiff
    let A_p : ℝ × ℝ → F →L[ℝ] F := fun p ↦ J_e (e (u k (E_rp.symm p)))
    have hA_p_cont : ContinuousOn A_p (tsupport χ_p) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ e (u k (E_rp.symm p))) (tsupport χ_p) :=
        (e.continuous.comp_continuousOn (hu k).continuousOn).comp E_rp.symm.continuous.continuousOn
          fun p hp ↦ h2r_sub (ball_subset_closedBall (hχ_p_supp p hp))
      exact hJ_e_cont.comp h1 fun p hp ↦
        (hρ_sub (hk_ball (E_rp.symm p) (ball_subset_closedBall (hχ_p_supp p hp)))).1
    have hA_p_close :
        ∀ p ∈ tsupport χ_p, ∀ w : F, ‖A_p p w - J₀ w‖ ≤ (1 / 2 : ℝ) * ‖w‖ := by
      intro p hp w
      have h1 := (hρ_sub (hk_ball (E_rp.symm p) (ball_subset_closedBall (hχ_p_supp p hp)))).2
      have h2 : A_p p w - J₀ w = (A_p p - J₀.toLinearMap.toContinuousLinearMap) w := rfl
      rw [h2]
      exact ((A_p p - J₀.toLinearMap.toContinuousLinearMap).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right h1.le (norm_nonneg w))
    have hest := integral_cutoff_sq_mul_norm_partialDeriv_sq_le
      (u := d_p) (A := A_p) (χ := χ_p)
      (stdProdOmega_apply_stdProdJ n) hA_p_cont hd_p_cd hχ_p_sm hχ_p_cpt hA_p_close
    -- Identify `fderiv ℝ d_p` and `fderiv ℝ χ_p` with complex derivatives via `E_rp`.
    have hE1 : E_rp.symm stdComplexLineReal = 1 := by
      apply Complex.ext <;> simp [E_rp, stdComplexLineReal]
    have hEI : E_rp.symm stdComplexLineImag = I := by
      apply Complex.ext <;> simp [E_rp, stdComplexLineImag]
    have hd_p_deriv (p : ℝ × ℝ) (w : ℝ × ℝ) :
        fderiv ℝ d_p p w = fderiv ℝ d_c (E_rp.symm p) (E_rp.symm w) := by
      have h1 := (hd_c_cd.differentiable (by norm_num) (E_rp.symm p)).hasFDerivAt.comp p
        E_rp.symm.hasFDerivAt
      rw [h1.fderiv]; rfl
    have hχ_p_deriv (p : ℝ × ℝ) (w : ℝ × ℝ) :
        fderiv ℝ χ_p p w = fderiv ℝ χ (E_rp.symm p) (E_rp.symm w) := by
      have h1 := (hχ_sm.differentiable (by simp) (E_rp.symm p)).hasFDerivAt.comp p
        E_rp.symm.hasFDerivAt
      rw [h1.fderiv]; rfl
    -- Change of variables from `ℝ × ℝ` back to `ℂ`.
    have hmp := Complex.volume_preserving_equiv_real_prod.symm
    have hcv (g : ℂ → ℝ) : ∫ p : ℝ × ℝ, g (E_rp.symm p) = ∫ z : ℂ, g z :=
      hmp.integral_comp' (g := g)
    have hLHS_eq : ∫ p : ℝ × ℝ, χ_p p ^ 2 *
        (‖fderiv ℝ d_p p stdComplexLineReal‖ ^ 2 +
          ‖fderiv ℝ d_p p stdComplexLineImag‖ ^ 2) =
        ∫ z : ℂ, χ z ^ 2 * (‖fderiv ℝ d_c z 1‖ ^ 2 + ‖fderiv ℝ d_c z I‖ ^ 2) := by
      simp_rw [χ_p, Function.comp_apply, hd_p_deriv, hE1, hEI]
      exact hcv fun z ↦ χ z ^ 2 * (‖fderiv ℝ d_c z 1‖ ^ 2 + ‖fderiv ℝ d_c z I‖ ^ 2)
    have hRHS1_eq : ∫ p : ℝ × ℝ, χ_p p ^ 2 *
        ‖fderiv ℝ d_p p stdComplexLineReal +
          A_p p (fderiv ℝ d_p p stdComplexLineImag)‖ ^ 2 =
        ∫ z : ℂ, χ z ^ 2 *
          ‖fderiv ℝ d_c z 1 + J_e (e (u k z)) (fderiv ℝ d_c z I)‖ ^ 2 := by
      simp_rw [χ_p, A_p, Function.comp_apply, hd_p_deriv, hE1, hEI]
      exact hcv fun z ↦
        χ z ^ 2 * ‖fderiv ℝ d_c z 1 + J_e (e (u k z)) (fderiv ℝ d_c z I)‖ ^ 2
    have hRHS2_eq : ∫ p : ℝ × ℝ, (fderiv ℝ χ_p p stdComplexLineReal ^ 2 +
        fderiv ℝ χ_p p stdComplexLineImag ^ 2) * ‖d_p p‖ ^ 2 =
        ∫ z : ℂ, (fderiv ℝ χ z 1 ^ 2 + fderiv ℝ χ z I ^ 2) * ‖d_c z‖ ^ 2 := by
      simp_rw [d_p, Function.comp_apply, hχ_p_deriv, hE1, hEI]
      exact hcv fun z ↦ (fderiv ℝ χ z 1 ^ 2 + fderiv ℝ χ z I ^ 2) * ‖d_c z‖ ^ 2
    rw [hLHS_eq, hRHS1_eq, hRHS2_eq] at hest
    -- On `closedBall z₀ (2*r)`, `ψ =ᶠ 1` so `d_c =ᶠ e ∘ u k - e ∘ v`.
    have hd_c_eq_ball : ∀ z ∈ closedBall z₀ (2 * r),
        d_c z = e (u k z) - e (v z) ∧
        fderiv ℝ d_c z =
          fderiv ℝ (fun w ↦ e (u k w)) z - fderiv ℝ (fun w ↦ e (v w)) z := by
      intro z hz
      have hψ1 : ∀ᶠ w in 𝓝 z, ψ w = 1 := hψ_one z hz
      have hev_d : d_c =ᶠ[𝓝 z] fun w ↦ e (u k w) - e (v w) := by
        filter_upwards [hψ1] with w hw; simp [d_c, hw]
      have hdu : DifferentiableAt ℝ (fun w ↦ e (u k w)) z :=
        ((e.contDiff.comp_contDiffOn (hu k)).differentiableOn (by norm_num)).differentiableAt
          (hΩ.mem_nhds (h2r_sub hz))
      have hdv : DifferentiableAt ℝ (fun w ↦ e (v w)) z :=
        ((e.contDiff.comp_contDiffOn hv).differentiableOn (by norm_num)).differentiableAt
          (hΩ.mem_nhds (h2r_sub hz))
      exact ⟨hev_d.self_of_nhds, by
        rw [hev_d.fderiv_eq]
        exact (hdu.hasFDerivAt.sub hdv.hasFDerivAt).fderiv⟩
    -- Pointwise CR cancellation for `d_c` on `closedBall z₀ (2*r)`.
    have hdef_bd : ∀ z,
        χ z ^ 2 * ‖fderiv ℝ d_c z 1 + J_e (e (u k z)) (fderiv ℝ d_c z I)‖ ^ 2 ≤
        (closedBall z₀ (2 * r)).indicator
          (fun _ ↦ (max Mχ 0) ^ 2 * (max Mv 0) ^ 2 * η ^ 2) z := by
      intro z
      by_cases hz : z ∈ closedBall z₀ (2 * r)
      · rw [indicator_of_mem hz]
        have hzΩ : z ∈ Ω := h2r_sub hz
        have hdu_cr : fderiv ℝ (fun w ↦ e (u k w)) z I =
            J_e (e (u k z)) (fderiv ℝ (fun w ↦ e (u k w)) z 1) := by
          have hfd := e.toContinuousLinearMap.hasFDerivAt.comp z
            (((hu k).differentiableOn (by norm_num)).differentiableAt
              (hΩ.mem_nhds hzΩ)).hasFDerivAt
          have hfeq : fderiv ℝ (fun w ↦ e (u k w)) z =
              e.toContinuousLinearMap.comp (fderiv ℝ (u k) z) := hfd.fderiv
          rw [hfeq]
          simp only [J_e, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
            e.symm_apply_apply, hCRu k z hzΩ]
        have hdv_cr : fderiv ℝ (fun w ↦ e (v w)) z I =
            J_e (e (v z)) (fderiv ℝ (fun w ↦ e (v w)) z 1) := by
          have hfd := e.toContinuousLinearMap.hasFDerivAt.comp z
            ((hv.differentiableOn (by norm_num)).differentiableAt
              (hΩ.mem_nhds hzΩ)).hasFDerivAt
          have hfeq : fderiv ℝ (fun w ↦ e (v w)) z =
              e.toContinuousLinearMap.comp (fderiv ℝ v z) := hfd.fderiv
          rw [hfeq]
          simp only [J_e, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
            e.symm_apply_apply, hCRv z hzΩ]
        have h1 : fderiv ℝ d_c z 1 + J_e (e (u k z)) (fderiv ℝ d_c z I) =
            (J_e (e (v z)) - J_e (e (u k z))) (fderiv ℝ (fun w ↦ e (v w)) z I) := by
          rw [(hd_c_eq_ball z hz).2]
          simp only [sub_apply, map_sub]
          have hsq_u : J_e (e (u k z)) (fderiv ℝ (fun w ↦ e (u k w)) z I) =
              -fderiv ℝ (fun w ↦ e (u k w)) z 1 := by
            rw [hdu_cr, hJ_e_sq _ (hρ_sub (hk_ball z hz)).1]
          have hsq_v : J_e (e (v z)) (fderiv ℝ (fun w ↦ e (v w)) z I) =
              -fderiv ℝ (fun w ↦ e (v w)) z 1 := by
            have hvW_e : e (v z) ∈ W_e := by
              change e.symm (e (v z)) ∈ W; rw [e.symm_apply_apply]; exact hvW hzΩ
            rw [hdv_cr, hJ_e_sq _ hvW_e]
          rw [hsq_u, sub_eq_add_neg (fderiv ℝ (fun w ↦ e (u k w)) z 1), ← hsq_v]
          abel
        rw [h1]
        have hJ_le : ‖J_e (e (v z)) - J_e (e (u k z))‖ ≤ η := by
          simpa [dist_eq_norm] using (hk_J z hz).le
        have hdv_le : ‖fderiv ℝ (fun w ↦ e (v w)) z I‖ ≤ max Mv 0 :=
          (hMv z hz).trans (le_max_left _ _)
        have hχ_le : |χ z| ≤ max Mχ 0 := by
          rw [← Real.norm_eq_abs]; exact (hMχ z hz).trans (le_max_left _ _)
        have hnorm_le : ‖(J_e (e (v z)) - J_e (e (u k z)))
            (fderiv ℝ (fun w ↦ e (v w)) z I)‖ ≤ max Mv 0 * η := by
          calc _ ≤ ‖J_e (e (v z)) - J_e (e (u k z))‖ *
                ‖fderiv ℝ (fun w ↦ e (v w)) z I‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ η * max Mv 0 := mul_le_mul hJ_le hdv_le (norm_nonneg _) hη_pos.le
            _ = max Mv 0 * η := mul_comm _ _
        have hsq1 : χ z ^ 2 ≤ (max Mχ 0) ^ 2 := by
          rw [← sq_abs (χ z)]; exact pow_le_pow_left₀ (abs_nonneg _) hχ_le 2
        have hsq2 : ‖(J_e (e (v z)) - J_e (e (u k z)))
            (fderiv ℝ (fun w ↦ e (v w)) z I)‖ ^ 2 ≤ (max Mv 0) ^ 2 * η ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        calc χ z ^ 2 * _ ≤ (max Mχ 0) ^ 2 * ((max Mv 0) ^ 2 * η ^ 2) :=
              mul_le_mul hsq1 hsq2 (sq_nonneg _) (sq_nonneg _)
          _ = (max Mχ 0) ^ 2 * (max Mv 0) ^ 2 * η ^ 2 := by ring
      · rw [indicator_of_notMem hz]
        have hnt : z ∉ tsupport χ := fun ht ↦ hz (ball_subset_closedBall (hχ_supp ht))
        simp [image_eq_zero_of_notMem_tsupport hnt]
    have hval_bd : ∀ z, (fderiv ℝ χ z 1 ^ 2 + fderiv ℝ χ z I ^ 2) * ‖d_c z‖ ^ 2 ≤
        (closedBall z₀ (2 * r)).indicator (fun _ ↦ 2 * (max Mdχ 0) ^ 2 * η ^ 2) z := by
      intro z
      by_cases hz : z ∈ closedBall z₀ (2 * r)
      · rw [indicator_of_mem hz]
        have h1 : |fderiv ℝ χ z 1| ≤ max Mdχ 0 := by
          rw [← Real.norm_eq_abs]
          calc ‖fderiv ℝ χ z 1‖ ≤ ‖fderiv ℝ χ z‖ * ‖(1 : ℂ)‖ := (fderiv ℝ χ z).le_opNorm 1
            _ = ‖fderiv ℝ χ z‖ := by simp
            _ ≤ max Mdχ 0 := (hMdχ z hz).trans (le_max_left _ _)
        have h2 : |fderiv ℝ χ z I| ≤ max Mdχ 0 := by
          rw [← Real.norm_eq_abs]
          calc ‖fderiv ℝ χ z I‖ ≤ ‖fderiv ℝ χ z‖ * ‖(I : ℂ)‖ := (fderiv ℝ χ z).le_opNorm I
            _ = ‖fderiv ℝ χ z‖ := by simp
            _ ≤ max Mdχ 0 := (hMdχ z hz).trans (le_max_left _ _)
        have hd_le : ‖d_c z‖ ≤ η := by
          rw [(hd_c_eq_ball z hz).1]
          simpa [dist_eq_norm, norm_sub_rev] using (hk_U z hz).le
        have hsq1 : fderiv ℝ χ z 1 ^ 2 + fderiv ℝ χ z I ^ 2 ≤ 2 * (max Mdχ 0) ^ 2 := by
          have a1 : fderiv ℝ χ z 1 ^ 2 ≤ (max Mdχ 0) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
          have a2 : fderiv ℝ χ z I ^ 2 ≤ (max Mdχ 0) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
          linarith
        have hsq2 : ‖d_c z‖ ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd_le 2
        exact mul_le_mul hsq1 hsq2 (sq_nonneg _) (by positivity)
      · rw [indicator_of_notMem hz]
        have hnt : z ∉ tsupport χ := fun ht ↦ hz (ball_subset_closedBall (hχ_supp ht))
        simp [fderiv_of_notMem_tsupport ℝ hnt]
    -- Integrability of the three global integrands on `ℂ`.
    have hI_ind (c : ℝ) : Integrable
        ((closedBall z₀ (2 * r)).indicator (fun _ : ℂ ↦ c)) volume :=
      (integrableOn_const hvol_lt.ne).integrable_indicator measurableSet_closedBall
    have hI_lhs : Integrable (fun z : ℂ ↦ χ z ^ 2 *
        (‖fderiv ℝ d_c z 1‖ ^ 2 + ‖fderiv ℝ d_c z I‖ ^ 2)) volume := by
      have hcont : Continuous (fun z : ℂ ↦ χ z ^ 2 *
          (‖fderiv ℝ d_c z 1‖ ^ 2 + ‖fderiv ℝ d_c z I‖ ^ 2)) :=
        (hχ_sm.continuous.pow 2).mul
          ((((hd_c_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const).norm.pow 2).add
            (((hd_c_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const).norm.pow 2))
      have hsupp : Function.support (fun z : ℂ ↦ χ z ^ 2 *
          (‖fderiv ℝ d_c z 1‖ ^ 2 + ‖fderiv ℝ d_c z I‖ ^ 2)) ⊆
          closedBall z₀ (2 * r) := fun z hz ↦ by
        contrapose hz
        have hnt : z ∉ tsupport χ := fun ht ↦ hz (ball_subset_closedBall (hχ_supp ht))
        simp [image_eq_zero_of_notMem_tsupport hnt]
      exact hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z₀ (2 * r)) hsupp)
    have hI_rhs1 : Integrable (fun z : ℂ ↦ χ z ^ 2 *
        ‖fderiv ℝ d_c z 1 + J_e (e (u k z)) (fderiv ℝ d_c z I)‖ ^ 2) volume := by
      have hcont_on : ContinuousOn (fun z : ℂ ↦ χ z ^ 2 *
          ‖fderiv ℝ d_c z 1 + J_e (e (u k z)) (fderiv ℝ d_c z I)‖ ^ 2)
          (closedBall z₀ (2 * r)) := by
        have hJeu : ContinuousOn (fun z ↦ J_e (e (u k z))) (closedBall z₀ (2 * r)) :=
          hJ_e_cont.comp ((e.continuous.comp_continuousOn (hu k).continuousOn).mono h2r_sub)
            fun z hz ↦ (hρ_sub (hk_ball z hz)).1
        exact (hχ_sm.continuous.pow 2).continuousOn.mul
          ((((hd_c_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const).continuousOn.add
            (hJeu.clm_apply ((hd_c_cd.continuous_fderiv (by norm_num)).clm_apply
              continuous_const).continuousOn)).norm.pow 2)
      have hsupp : Function.support (fun z : ℂ ↦ χ z ^ 2 *
          ‖fderiv ℝ d_c z 1 + J_e (e (u k z)) (fderiv ℝ d_c z I)‖ ^ 2) ⊆
          closedBall z₀ (2 * r) := fun z hz ↦ by
        contrapose hz
        have hnt : z ∉ tsupport χ := fun ht ↦ hz (ball_subset_closedBall (hχ_supp ht))
        simp [Function.mem_support, image_eq_zero_of_notMem_tsupport hnt]
      exact (integrableOn_iff_integrable_of_support_subset hsupp).mp
        (hcont_on.integrableOn_compact (isCompact_closedBall _ _))
    have hI_rhs2 : Integrable (fun z : ℂ ↦ (fderiv ℝ χ z 1 ^ 2 + fderiv ℝ χ z I ^ 2) *
        ‖d_c z‖ ^ 2) volume := by
      have hcont : Continuous (fun z : ℂ ↦ (fderiv ℝ χ z 1 ^ 2 + fderiv ℝ χ z I ^ 2) *
          ‖d_c z‖ ^ 2) :=
        ((((hχ_sm.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2).add
          (((hχ_sm.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2)).mul
          (hd_c_cd.continuous.norm.pow 2)
      have hsupp : Function.support
          (fun z : ℂ ↦ (fderiv ℝ χ z 1 ^ 2 + fderiv ℝ χ z I ^ 2) *
          ‖d_c z‖ ^ 2) ⊆ closedBall z₀ (2 * r) := fun z hz ↦ by
        contrapose hz
        have hnt : z ∉ tsupport χ := fun ht ↦ hz (ball_subset_closedBall (hχ_supp ht))
        simp [Function.mem_support, fderiv_of_notMem_tsupport ℝ hnt]
      exact (integrableOn_iff_integrable_of_support_subset hsupp).mp
        (hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    have hbd1 :
        ∫ z : ℂ, χ z ^ 2 * ‖fderiv ℝ d_c z 1 + J_e (e (u k z)) (fderiv ℝ d_c z I)‖ ^ 2 ≤
        Vc * ((max Mχ 0) ^ 2 * (max Mv 0) ^ 2 * η ^ 2) := by
      have h := integral_mono hI_rhs1 (hI_ind _) hdef_bd
      rwa [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul,
        Measure.real_def] at h
    have hbd2 : ∫ z : ℂ, (fderiv ℝ χ z 1 ^ 2 + fderiv ℝ χ z I ^ 2) * ‖d_c z‖ ^ 2 ≤
        Vc * (2 * (max Mdχ 0) ^ 2 * η ^ 2) := by
      have h := integral_mono hI_rhs2 (hI_ind _) hval_bd
      rwa [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul,
        Measure.real_def] at h
    have hball_le : ∫ z in ball z₀ r,
        (‖fderiv ℝ (fun w ↦ e (u k w)) z 1 - fderiv ℝ (fun w ↦ e (v w)) z 1‖ ^ 2 +
         ‖fderiv ℝ (fun w ↦ e (u k w)) z I - fderiv ℝ (fun w ↦ e (v w)) z I‖ ^ 2) ≤
        ∫ z : ℂ, χ z ^ 2 * (‖fderiv ℝ d_c z 1‖ ^ 2 + ‖fderiv ℝ d_c z I‖ ^ 2) := by
      have heq_set : ∫ z in ball z₀ r,
          (‖fderiv ℝ (fun w ↦ e (u k w)) z 1 - fderiv ℝ (fun w ↦ e (v w)) z 1‖ ^ 2 +
           ‖fderiv ℝ (fun w ↦ e (u k w)) z I - fderiv ℝ (fun w ↦ e (v w)) z I‖ ^ 2) =
          ∫ z in ball z₀ r,
            χ z ^ 2 * (‖fderiv ℝ d_c z 1‖ ^ 2 + ‖fderiv ℝ d_c z I‖ ^ 2) := by
        refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
        have hχ1 : χ z = 1 := (hχ_one z (ball_subset_closedBall hz)).self_of_nhds
        have hfd := (hd_c_eq_ball z (ball_subset_closedBall (ball_subset_ball (by linarith) hz))).2
        simp [hχ1, hfd]
      rw [heq_set]
      exact setIntegral_le_integral hI_lhs (Eventually.of_forall fun z ↦ by positivity)
    have hnonneg : 0 ≤ ∫ z in ball z₀ r,
        (‖fderiv ℝ (fun w ↦ e (u k w)) z 1 - fderiv ℝ (fun w ↦ e (v w)) z 1‖ ^ 2 +
         ‖fderiv ℝ (fun w ↦ e (u k w)) z I - fderiv ℝ (fun w ↦ e (v w)) z I‖ ^ 2) :=
      setIntegral_nonneg measurableSet_ball fun _ _ ↦ by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    calc _ ≤ 16 * (Vc * ((max Mχ 0) ^ 2 * (max Mv 0) ^ 2 * η ^ 2)) +
              130 * (Vc * (2 * (max Mdχ 0) ^ 2 * η ^ 2)) := by linarith
      _ = ((16 * (max Mχ 0) ^ 2 * (max Mv 0) ^ 2 +
            260 * (max Mdχ 0) ^ 2) * Vc) * η ^ 2 := by ring
      _ ≤ C_est * η ^ 2 := by
        gcongr; dsimp [C_est]; linarith
      _ = ε / 2 := by
        rw [hη_sq]; field_simp
      _ < ε := half_lt_self hε
  exact ⟨n, e, r, hr, (closedBall_subset_closedBall (by linarith)).trans h2r_sub, h_part_tendsto⟩

/-- Local `L²` convergence of full Fréchet derivatives around `z₀ ∈ Ω`. -/
private theorem exists_ball_tendsto_setIntegral_norm_fderiv_sub_sq_zero
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {W : Set V} (hW : IsOpen W)
    {J : V → V →L[ℝ] V} (hJ : ContinuousOn J W) (hJsq : ∀ x ∈ W, ∀ v, J x (J x v) = -v)
    {u : ℕ → ℂ → V} {v : ℂ → V}
    (hu : ∀ k, ContDiffOn ℝ 2 (u k) Ω) (hv : ContDiffOn ℝ 2 v Ω)
    (hvW : MapsTo v Ω W)
    (hCRu : ∀ k, ∀ z ∈ Ω, fderiv ℝ (u k) z I = J (u k z) (fderiv ℝ (u k) z 1))
    (hCRv : ∀ z ∈ Ω, fderiv ℝ v z I = J (v z) (fderiv ℝ v z 1))
    (hlim : TendstoLocallyUniformlyOn u v atTop Ω) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) :
    ∃ r > 0, closedBall z₀ r ⊆ Ω ∧
      Tendsto (fun k ↦ ∫ z in ball z₀ r, ‖fderiv ℝ (u k) z - fderiv ℝ v z‖ ^ 2)
        atTop (𝓝 0) := by
  obtain ⟨n, e, r, hr, hcl_sub, h_part_tendsto⟩ :=
    exists_ball_tendsto_partial_deriv_sub_sq_zero hΩ hW hJ hJsq hu hv hvW hCRu hCRv hlim hz₀
  let F := EuclideanSpace ℝ (Fin n × Fin 2)
  refine ⟨r, hr, hcl_sub, ?_⟩
  have hdom (k : ℕ) (z : ℂ) (hz : z ∈ ball z₀ r) :
      ‖fderiv ℝ (u k) z - fderiv ℝ v z‖ ^ 2 ≤
      2 * ‖e.symm.toContinuousLinearMap‖ ^ 2 *
        (‖fderiv ℝ (fun w ↦ e (u k w)) z 1 - fderiv ℝ (fun w ↦ e (v w)) z 1‖ ^ 2 +
         ‖fderiv ℝ (fun w ↦ e (u k w)) z I - fderiv ℝ (fun w ↦ e (v w)) z I‖ ^ 2) := by
    have hzΩ : z ∈ Ω := hcl_sub (ball_subset_closedBall hz)
    have hfdu := e.toContinuousLinearMap.hasFDerivAt.comp z
      (((hu k).differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hzΩ)).hasFDerivAt
    have hfdv := e.toContinuousLinearMap.hasFDerivAt.comp z
      ((hv.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hzΩ)).hasFDerivAt
    let L : ℂ →L[ℝ] F := fderiv ℝ (fun w ↦ e (u k w)) z - fderiv ℝ (fun w ↦ e (v w)) z
    have hfu : fderiv ℝ (fun w ↦ e (u k w)) z =
        e.toContinuousLinearMap.comp (fderiv ℝ (u k) z) := hfdu.fderiv
    have hfv : fderiv ℝ (fun w ↦ e (v w)) z =
        e.toContinuousLinearMap.comp (fderiv ℝ v z) := hfdv.fderiv
    have hdiff_eq : fderiv ℝ (u k) z - fderiv ℝ v z = e.symm.toContinuousLinearMap.comp L := by
      apply ContinuousLinearMap.ext; intro w
      simp only [L, ContinuousLinearMap.comp_apply, sub_apply, hfu, hfv, map_sub,
        ContinuousLinearEquiv.coe_coe, e.symm_apply_apply]
    have hL_norm : ‖L‖ ≤ ‖L 1‖ + ‖L I‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      have hw : w = w.re • (1 : ℂ) + w.im • I := by simp [Complex.real_smul]
      calc ‖L w‖ = ‖L (w.re • (1 : ℂ) + w.im • I)‖ := congrArg (fun x ↦ ‖L x‖) hw
        _ = ‖w.re • L 1 + w.im • L I‖ := by rw [map_add, map_smul, map_smul]
        _ ≤ ‖w.re • L 1‖ + ‖w.im • L I‖ := norm_add_le _ _
        _ = |w.re| * ‖L 1‖ + |w.im| * ‖L I‖ := by simp [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖w‖ * ‖L 1‖ + ‖w‖ * ‖L I‖ := add_le_add
            (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm w) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm w) (norm_nonneg _))
        _ = (‖L 1‖ + ‖L I‖) * ‖w‖ := by ring
    have hop : ‖fderiv ℝ (u k) z - fderiv ℝ v z‖ ≤
        ‖e.symm.toContinuousLinearMap‖ * (‖L 1‖ + ‖L I‖) := by
      rw [hdiff_eq]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left hL_norm (norm_nonneg _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hop 2
    rw [mul_pow] at hsq
    have h2 : (‖L 1‖ + ‖L I‖) ^ 2 ≤ 2 * (‖L 1‖ ^ 2 + ‖L I‖ ^ 2) := by
      nlinarith [sq_nonneg (‖L 1‖ - ‖L I‖)]
    have h3 : ‖e.symm.toContinuousLinearMap‖ ^ 2 * (‖L 1‖ + ‖L I‖) ^ 2 ≤
        2 * ‖e.symm.toContinuousLinearMap‖ ^ 2 * (‖L 1‖ ^ 2 + ‖L I‖ ^ 2) := by
      nlinarith [sq_nonneg ‖e.symm.toContinuousLinearMap‖]
    exact hsq.trans h3
  refine squeeze_zero (fun k ↦ setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _)
    (fun k ↦ ?_)
    (by simpa using h_part_tendsto.const_mul (2 * ‖e.symm.toContinuousLinearMap‖ ^ 2))
  have hint_L :
      IntegrableOn (fun z ↦ ‖fderiv ℝ (u k) z - fderiv ℝ v z‖ ^ 2) (ball z₀ r) := by
    have hcont : ContinuousOn (fun z ↦ ‖fderiv ℝ (u k) z - fderiv ℝ v z‖ ^ 2) Ω :=
      (((hu k).continuousOn_fderiv_of_isOpen hΩ (by norm_num)).sub
        (hv.continuousOn_fderiv_of_isOpen hΩ (by norm_num))).norm.pow 2
    exact ((hcont.mono hcl_sub).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hint_R : IntegrableOn (fun z ↦ 2 * ‖e.symm.toContinuousLinearMap‖ ^ 2 *
      (‖fderiv ℝ (fun w ↦ e (u k w)) z 1 - fderiv ℝ (fun w ↦ e (v w)) z 1‖ ^ 2 +
       ‖fderiv ℝ (fun w ↦ e (u k w)) z I - fderiv ℝ (fun w ↦ e (v w)) z I‖ ^ 2))
      (ball z₀ r) := by
    have hdu_c : ContinuousOn (fderiv ℝ (fun w ↦ e (u k w))) Ω :=
      (e.contDiff.comp_contDiffOn (hu k)).continuousOn_fderiv_of_isOpen hΩ (by norm_num)
    have hdv_c : ContinuousOn (fderiv ℝ (fun w ↦ e (v w))) Ω :=
      (e.contDiff.comp_contDiffOn hv).continuousOn_fderiv_of_isOpen hΩ (by norm_num)
    have h1 : ContinuousOn (fun z ↦ ‖fderiv ℝ (fun w ↦ e (u k w)) z 1 -
        fderiv ℝ (fun w ↦ e (v w)) z 1‖ ^ 2) Ω :=
      ((hdu_c.clm_apply (continuousOn_const (c := (1 : ℂ)))).sub
        (hdv_c.clm_apply (continuousOn_const (c := (1 : ℂ))))).norm.pow 2
    have h2 : ContinuousOn (fun z ↦ ‖fderiv ℝ (fun w ↦ e (u k w)) z I -
        fderiv ℝ (fun w ↦ e (v w)) z I‖ ^ 2) Ω :=
      ((hdu_c.clm_apply (continuousOn_const (c := (I : ℂ)))).sub
        (hdv_c.clm_apply (continuousOn_const (c := (I : ℂ))))).norm.pow 2
    exact (((h1.add h2).mono hcl_sub).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall |>.const_mul _
  rw [← integral_const_mul]
  exact setIntegral_mono_on hint_L hint_R measurableSet_ball (hdom k)

/-- **`L²_loc` convergence of derivatives along locally uniform limits of `J`-holomorphic curves.**
If `C²` `J`-holomorphic curves `u k` converge locally uniformly on an open set `Ω ⊆ ℂ` to a
`C²` `J`-holomorphic `v`, then `fderiv ℝ (u k) → fderiv ℝ v` in `L²(K)` on every compact
subset `K ⊆ Ω`. -/
public theorem tendsto_setIntegral_norm_fderiv_sub_sq_zero_of_tendstoLocallyUniformlyOn
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {W : Set V} (hW : IsOpen W)
    {J : V → V →L[ℝ] V} (hJ : ContinuousOn J W) (hJsq : ∀ x ∈ W, ∀ v, J x (J x v) = -v)
    {u : ℕ → ℂ → V} {v : ℂ → V}
    (hu : ∀ k, ContDiffOn ℝ 2 (u k) Ω) (hv : ContDiffOn ℝ 2 v Ω)
    (hvW : MapsTo v Ω W)
    (hCRu : ∀ k, ∀ z ∈ Ω, fderiv ℝ (u k) z I = J (u k z) (fderiv ℝ (u k) z 1))
    (hCRv : ∀ z ∈ Ω, fderiv ℝ v z I = J (v z) (fderiv ℝ v z 1))
    (hlim : TendstoLocallyUniformlyOn u v atTop Ω)
    {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    Tendsto (fun k ↦ ∫ z in K, ‖fderiv ℝ (u k) z - fderiv ℝ v z‖ ^ 2)
      atTop (𝓝 0) := by
  classical
  have hloc : ∀ x : ℂ, ∃ r > 0, (x ∈ K → closedBall x r ⊆ Ω) ∧
      (x ∈ K → Tendsto (fun k ↦
        ∫ z in ball x r, ‖fderiv ℝ (u k) z - fderiv ℝ v z‖ ^ 2)
        atTop (𝓝 0)) := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨r, hr, hrΩ, hrt⟩ := exists_ball_tendsto_setIntegral_norm_fderiv_sub_sq_zero
        hΩ hW hJ hJsq hu hv hvW hCRu hCRv hlim (hKΩ hx)
      exact ⟨r, hr, fun _ ↦ hrΩ, fun _ ↦ hrt⟩
    · exact ⟨1, one_pos, fun h ↦ (hx h).elim, fun h ↦ (hx h).elim⟩
  choose r hr hrΩ hrt using hloc
  obtain ⟨t, htK, htfin, htcov⟩ := hK.elim_finite_subcover_image
    (fun x _ ↦ isOpen_ball (x := x) (ε := r x))
    (fun x hx ↦ mem_biUnion hx (mem_ball_self (hr x)))
  let s : Finset ℂ := htfin.toFinset
  have hsK : ∀ x ∈ s, x ∈ K := fun x hx ↦ htK (htfin.mem_toFinset.1 hx)
  have hscov : K ⊆ ⋃ x ∈ s, ball x (r x) := fun z hz ↦ by
    obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.1 (htcov hz)
    exact mem_biUnion (htfin.mem_toFinset.2 hxt) hzx
  have hsum_tendsto : Tendsto (fun k ↦ ∑ x ∈ s,
      ∫ z in ball x (r x), ‖fderiv ℝ (u k) z - fderiv ℝ v z‖ ^ 2) atTop (𝓝 0) := by
    have haux : ∀ s' : Finset ℂ, (∀ x ∈ s', x ∈ K) →
        Tendsto (fun k ↦
          ∑ x ∈ s', ∫ z in ball x (r x), ‖fderiv ℝ (u k) z - fderiv ℝ v z‖ ^ 2)
          atTop (𝓝 0) := by
      intro s'
      induction s' using Finset.cons_induction with
      | empty => intro _; simp
      | cons a s' ha ih =>
        intro hs'
        simp only [Finset.sum_cons]
        simpa using (hrt a (hs' a (Finset.mem_cons_self _ _))).add
          (ih fun x hx ↦ hs' x (Finset.mem_cons_of_mem hx))
    exact haux s hsK
  refine squeeze_zero (fun k ↦ setIntegral_nonneg hK.measurableSet fun _ _ ↦ sq_nonneg _)
    (fun k ↦ ?_) hsum_tendsto
  let f : ℂ → ℝ := fun z ↦ ‖fderiv ℝ (u k) z - fderiv ℝ v z‖ ^ 2
  have hcont : ContinuousOn f Ω :=
    (((hu k).continuousOn_fderiv_of_isOpen hΩ (by norm_num)).sub
      (hv.continuousOn_fderiv_of_isOpen hΩ (by norm_num))).norm.pow 2
  have hint_bi : ∀ x ∈ s, IntegrableOn f (ball x (r x)) := fun x hx ↦
    ((hcont.mono (hrΩ x (hsK x hx))).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hint_K : IntegrableOn f K := (hcont.mono hKΩ).integrableOn_compact hK
  have h_ind_int : ∀ x ∈ s, Integrable ((ball x (r x)).indicator f) volume := fun x hx ↦
    (hint_bi x hx).integrable_indicator measurableSet_ball
  have h_ind_le : ∀ z, K.indicator f z ≤ ∑ x ∈ s, (ball x (r x)).indicator f z := by
    intro z
    by_cases hz : z ∈ K
    · rw [indicator_of_mem hz]
      obtain ⟨x, hxs, hzx⟩ := mem_iUnion₂.1 (hscov hz)
      have hterm : f z = (ball x (r x)).indicator f z := (indicator_of_mem hzx f).symm
      rw [hterm]
      exact Finset.single_le_sum (f := fun y ↦ (ball y (r y)).indicator f z)
        (fun y _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _) hxs
    · rw [indicator_of_notMem hz]
      exact Finset.sum_nonneg fun y _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
  have hsum_int : ∀ s' : Finset ℂ, (∀ x ∈ s', Integrable ((ball x (r x)).indicator f) volume) →
      Integrable (fun z ↦ ∑ x ∈ s', (ball x (r x)).indicator f z) volume ∧
      ∫ z, (∑ x ∈ s', (ball x (r x)).indicator f z) =
        ∑ x ∈ s', ∫ z, (ball x (r x)).indicator f z := by
    intro s'
    induction s' using Finset.cons_induction with
    | empty => intro _; simp
    | cons a s' ha ih =>
      intro hs'
      have ha_int := hs' a (Finset.mem_cons_self _ _)
      obtain ⟨hs'_int, hs'_eq⟩ := ih fun x hx ↦ hs' x (Finset.mem_cons_of_mem hx)
      have h_add : (fun z ↦ ∑ x ∈ Finset.cons a s' ha, (ball x (r x)).indicator f z) =
          fun z ↦ (ball a (r a)).indicator f z + ∑ x ∈ s', (ball x (r x)).indicator f z := by
        ext z; exact Finset.sum_cons ha
      refine ⟨h_add ▸ ha_int.add hs'_int, ?_⟩
      rw [h_add, integral_add ha_int hs'_int, hs'_eq, Finset.sum_cons]
  obtain ⟨hsum_integrable, hsum_eq⟩ := hsum_int s h_ind_int
  calc ∫ z in K, f z
      = ∫ z, K.indicator f z := (integral_indicator hK.measurableSet).symm
    _ ≤ ∫ z, ∑ x ∈ s, (ball x (r x)).indicator f z :=
        integral_mono (hint_K.integrable_indicator hK.measurableSet) hsum_integrable h_ind_le
    _ = ∑ x ∈ s, ∫ z, (ball x (r x)).indicator f z := hsum_eq
    _ = ∑ x ∈ s, ∫ z in ball x (r x), f z :=
        Finset.sum_congr rfl fun x _ ↦ integral_indicator measurableSet_ball

/-- **Convergence of bilinear derivative integrals along locally uniform limits of `J`-holomorphic
curves.** For any constant continuous bilinear form `B` (such as a Darboux symplectic form) and
any compact `K ⊆ Ω`, `∫_K B(∂_s u_k, ∂_t u_k) → ∫_K B(∂_s v, ∂_t v)`. -/
public theorem tendsto_setIntegral_bilin_fderiv_of_tendstoLocallyUniformlyOn
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {W : Set V} (hW : IsOpen W)
    {J : V → V →L[ℝ] V} (hJ : ContinuousOn J W) (hJsq : ∀ x ∈ W, ∀ v, J x (J x v) = -v)
    {u : ℕ → ℂ → V} {v : ℂ → V}
    (hu : ∀ k, ContDiffOn ℝ 2 (u k) Ω) (hv : ContDiffOn ℝ 2 v Ω)
    (hvW : MapsTo v Ω W)
    (hCRu : ∀ k, ∀ z ∈ Ω, fderiv ℝ (u k) z I = J (u k z) (fderiv ℝ (u k) z 1))
    (hCRv : ∀ z ∈ Ω, fderiv ℝ v z I = J (v z) (fderiv ℝ v z 1))
    (hlim : TendstoLocallyUniformlyOn u v atTop Ω)
    {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (B : V →L[ℝ] V →L[ℝ] ℝ) :
    Tendsto (fun k ↦ ∫ z in K, B (fderiv ℝ (u k) z 1) (fderiv ℝ (u k) z I)) atTop
      (𝓝 (∫ z in K, B (fderiv ℝ v z 1) (fderiv ℝ v z I))) := by
  have hL2 := tendsto_setIntegral_norm_fderiv_sub_sq_zero_of_tendstoLocallyUniformlyOn
    hΩ hW hJ hJsq hu hv hvW hCRu hCRv hlim hK hKΩ
  let E : ℕ → ℝ := fun k ↦ ∫ z in K, ‖fderiv ℝ (u k) z - fderiv ℝ v z‖ ^ 2
  have hEnn (k : ℕ) : 0 ≤ E k := setIntegral_nonneg hK.measurableSet fun _ _ ↦ sq_nonneg _
  have hBcont_v : ContinuousOn (fun z ↦ B (fderiv ℝ v z 1) (fderiv ℝ v z I)) K :=
    (B.isBoundedBilinearMap.continuous.comp_continuousOn
      (((hv.continuousOn_fderiv_of_isOpen hΩ (by norm_num)).clm_apply continuousOn_const).prodMk
        ((hv.continuousOn_fderiv_of_isOpen hΩ (by norm_num)).clm_apply continuousOn_const))).mono
      hKΩ
  have hBcont_u (k : ℕ) :
      ContinuousOn (fun z ↦ B (fderiv ℝ (u k) z 1) (fderiv ℝ (u k) z I)) K :=
    (B.isBoundedBilinearMap.continuous.comp_continuousOn
      ((((hu k).continuousOn_fderiv_of_isOpen hΩ (by norm_num)).clm_apply
        continuousOn_const).prodMk
        (((hu k).continuousOn_fderiv_of_isOpen hΩ (by norm_num)).clm_apply
          continuousOn_const))).mono hKΩ
  obtain ⟨Mv, hMv⟩ := hK.exists_bound_of_continuousOn
    ((hv.continuousOn_fderiv_of_isOpen hΩ (by norm_num)).mono hKΩ)
  let M : ℝ := max Mv 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hvol_lt : volume K < ⊤ := hK.measure_lt_top
  let VK : ℝ := (volume K).toReal
  have hVK_nn : 0 ≤ VK := ENNReal.toReal_nonneg
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hC1 : 0 < ‖B‖ + 1 := by positivity
  let δ : ℝ := ε / (2 * (‖B‖ + 1) * (M ^ 2 * VK + 1))
  have hδ : 0 < δ := by positivity
  have hη : 0 < ε / (2 * (‖B‖ + 1) * (1 + δ⁻¹)) := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hL2 _ hη
  refine ⟨N, fun k hk ↦ ?_⟩
  have hEk : E k < ε / (2 * (‖B‖ + 1) * (1 + δ⁻¹)) := by
    have h1 := hN k hk
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hEnn k)] at h1
  have hsub_eq : (∫ z in K, B (fderiv ℝ (u k) z 1) (fderiv ℝ (u k) z I)) -
      (∫ z in K, B (fderiv ℝ v z 1) (fderiv ℝ v z I)) =
      ∫ z in K, (B (fderiv ℝ (u k) z 1) (fderiv ℝ (u k) z I) -
        B (fderiv ℝ v z 1) (fderiv ℝ v z I)) :=
    (integral_sub ((hBcont_u k).integrableOn_compact hK) (hBcont_v.integrableOn_compact hK)).symm
  have hpt : ∀ z ∈ K, ‖B (fderiv ℝ (u k) z 1) (fderiv ℝ (u k) z I) -
      B (fderiv ℝ v z 1) (fderiv ℝ v z I)‖ ≤
      ‖B‖ * ((1 + δ⁻¹) * ‖fderiv ℝ (u k) z - fderiv ℝ v z‖ ^ 2 + δ * M ^ 2) := by
    intro z hz
    set a_k := fderiv ℝ (u k) z 1
    set b_k := fderiv ℝ (u k) z I
    set a := fderiv ℝ v z 1
    set b := fderiv ℝ v z I
    set d := ‖fderiv ℝ (u k) z - fderiv ℝ v z‖
    have hda : ‖a_k - a‖ ≤ d := by
      simpa [a_k, a, d] using (fderiv ℝ (u k) z - fderiv ℝ v z).le_opNorm 1
    have hdb : ‖b_k - b‖ ≤ d := by
      simpa [b_k, b, d] using (fderiv ℝ (u k) z - fderiv ℝ v z).le_opNorm I
    have ha : ‖a‖ ≤ M := by
      have := (fderiv ℝ v z).le_opNorm 1
      simp only [norm_one, mul_one] at this
      exact this.trans ((hMv z hz).trans (le_max_left _ _))
    have hb : ‖b‖ ≤ M := by
      have := (fderiv ℝ v z).le_opNorm I
      simp only [Complex.norm_I, mul_one] at this
      exact this.trans ((hMv z hz).trans (le_max_left _ _))
    have hsplit : B a_k b_k - B a b =
        B (a_k - a) (b_k - b) + B (a_k - a) b + B a (b_k - b) := by
      simp only [map_sub, sub_apply]; ring
    have htri : ‖B a_k b_k - B a b‖ ≤ ‖B‖ * (d ^ 2 + 2 * M * d) := by
      rw [hsplit]
      have t1 : ‖B (a_k - a) (b_k - b)‖ ≤ ‖B‖ * (d * d) := by
        calc ‖B (a_k - a) (b_k - b)‖ ≤ ‖B‖ * ‖a_k - a‖ * ‖b_k - b‖ :=
              B.le_opNorm₂ _ _
          _ = ‖B‖ * (‖a_k - a‖ * ‖b_k - b‖) := mul_assoc _ _ _
          _ ≤ ‖B‖ * (d * d) := mul_le_mul_of_nonneg_left
              (mul_le_mul hda hdb (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      have t2 : ‖B (a_k - a) b‖ ≤ ‖B‖ * (d * M) := by
        calc ‖B (a_k - a) b‖ ≤ ‖B‖ * ‖a_k - a‖ * ‖b‖ := B.le_opNorm₂ _ _
          _ = ‖B‖ * (‖a_k - a‖ * ‖b‖) := mul_assoc _ _ _
          _ ≤ ‖B‖ * (d * M) := mul_le_mul_of_nonneg_left
              (mul_le_mul hda hb (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      have t3 : ‖B a (b_k - b)‖ ≤ ‖B‖ * (M * d) := by
        calc ‖B a (b_k - b)‖ ≤ ‖B‖ * ‖a‖ * ‖b_k - b‖ := B.le_opNorm₂ _ _
          _ = ‖B‖ * (‖a‖ * ‖b_k - b‖) := mul_assoc _ _ _
          _ ≤ ‖B‖ * (M * d) := mul_le_mul_of_nonneg_left
              (mul_le_mul ha hdb (norm_nonneg _) hM_nn) (norm_nonneg _)
      calc ‖B (a_k - a) (b_k - b) + B (a_k - a) b + B a (b_k - b)‖
          ≤ ‖B (a_k - a) (b_k - b)‖ + ‖B (a_k - a) b‖ + ‖B a (b_k - b)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ ‖B‖ * (d * d) + ‖B‖ * (d * M) + ‖B‖ * (M * d) := by linarith
        _ = ‖B‖ * (d ^ 2 + 2 * M * d) := by ring
    have ham : 2 * M * d ≤ δ⁻¹ * d ^ 2 + δ * M ^ 2 := by
      have hsq : 0 ≤ (Real.sqrt δ * M - (Real.sqrt δ)⁻¹ * d) ^ 2 := sq_nonneg _
      have hs : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
      have hsi : (Real.sqrt δ)⁻¹ ^ 2 = δ⁻¹ := by rw [inv_pow, hs]
      have hprod : Real.sqrt δ * (Real.sqrt δ)⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.sqrt_pos.mpr hδ).ne'
      have hexp : (Real.sqrt δ * M - (Real.sqrt δ)⁻¹ * d) ^ 2 =
          δ * M ^ 2 - 2 * M * d + δ⁻¹ * d ^ 2 := by
        calc (Real.sqrt δ * M - (Real.sqrt δ)⁻¹ * d) ^ 2
            = Real.sqrt δ ^ 2 * M ^ 2 - 2 * (Real.sqrt δ * (Real.sqrt δ)⁻¹) * M * d +
                (Real.sqrt δ)⁻¹ ^ 2 * d ^ 2 := by ring
          _ = δ * M ^ 2 - 2 * M * d + δ⁻¹ * d ^ 2 := by rw [hs, hsi, hprod]; ring
      linarith
    exact htri.trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
  have hint_diff : IntegrableOn (fun z ↦ ‖fderiv ℝ (u k) z - fderiv ℝ v z‖ ^ 2) K :=
    ((((hu k).continuousOn_fderiv_of_isOpen hΩ (by norm_num)).sub
      (hv.continuousOn_fderiv_of_isOpen hΩ (by norm_num))).norm.pow 2).mono hKΩ
      |>.integrableOn_compact hK
  have hint_rhs : IntegrableOn
      (fun z ↦ ‖B‖ * ((1 + δ⁻¹) * ‖fderiv ℝ (u k) z - fderiv ℝ v z‖ ^ 2 +
        δ * M ^ 2)) K :=
    ((hint_diff.const_mul (1 + δ⁻¹)).add (integrableOn_const hvol_lt.ne)).const_mul ‖B‖
  rw [dist_eq_norm, hsub_eq]
  have hnorm_le : ‖∫ z in K, (B (fderiv ℝ (u k) z 1) (fderiv ℝ (u k) z I) -
      B (fderiv ℝ v z 1) (fderiv ℝ v z I))‖ ≤
      ∫ z in K, ‖B‖ * ((1 + δ⁻¹) * ‖fderiv ℝ (u k) z - fderiv ℝ v z‖ ^ 2 +
        δ * M ^ 2) :=
    (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
      (((hBcont_u k).sub hBcont_v).norm.integrableOn_compact hK) hint_rhs hK.measurableSet hpt)
  have hrhs_eq : ∫ z in K,
      ‖B‖ * ((1 + δ⁻¹) * ‖fderiv ℝ (u k) z - fderiv ℝ v z‖ ^ 2 + δ * M ^ 2) =
      ‖B‖ * ((1 + δ⁻¹) * E k + δ * M ^ 2 * VK) := by
    rw [integral_const_mul, integral_add (hint_diff.const_mul _) (integrableOn_const hvol_lt.ne),
      integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real_def]
    ring
  rw [hrhs_eq] at hnorm_le
  have hterm1 : ‖B‖ * ((1 + δ⁻¹) * E k) < ε / 2 := by
    have h1 : ‖B‖ * ((1 + δ⁻¹) * E k) ≤ (‖B‖ + 1) * ((1 + δ⁻¹) * E k) := by
      have : 0 ≤ (1 + δ⁻¹) * E k := mul_nonneg (by positivity) (hEnn k)
      nlinarith
    have h2 : (‖B‖ + 1) * ((1 + δ⁻¹) * E k) < ε / 2 := by
      have hpos : 0 < (‖B‖ + 1) * (1 + δ⁻¹) := by positivity
      calc (‖B‖ + 1) * ((1 + δ⁻¹) * E k)
          = (‖B‖ + 1) * (1 + δ⁻¹) * E k := by ring
        _ < (‖B‖ + 1) * (1 + δ⁻¹) * (ε / (2 * (‖B‖ + 1) * (1 + δ⁻¹))) :=
            mul_lt_mul_of_pos_left hEk hpos
        _ = ε / 2 := by field_simp
    linarith
  have hterm2 : ‖B‖ * (δ * M ^ 2 * VK) < ε / 2 := by
    have hpos : 0 < δ * (M ^ 2 * VK + 1) := by positivity
    have hlt : ‖B‖ * (δ * M ^ 2 * VK) < (‖B‖ + 1) * (δ * (M ^ 2 * VK + 1)) := by
      nlinarith [norm_nonneg B, hδ, mul_nonneg (sq_nonneg M) hVK_nn]
    have heq : (‖B‖ + 1) * (δ * (M ^ 2 * VK + 1)) = ε / 2 := by
      dsimp [δ]; field_simp
    linarith
  have hfinal : ‖B‖ * ((1 + δ⁻¹) * E k + δ * M ^ 2 * VK) =
      ‖B‖ * ((1 + δ⁻¹) * E k) + ‖B‖ * (δ * M ^ 2 * VK) := by ring
  linarith

end L2DerivativeConvergence

end TauCeti
