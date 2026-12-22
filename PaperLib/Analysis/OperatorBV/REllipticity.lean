/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorBV.Hypersurface
public import PaperLib.Analysis.OperatorBV.Nullspace

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Distribution.TestFunction.Basic
import TauCeti.Analysis.Sobolev.Trace.Epigraph.Basic

/-!
# $\mathbb{R}$-Ellipticity and Unique Continuation on Lipschitz Hypersurfaces

This module develops the real-analytic nullspace predicate
`PaperLib.OperatorBV.HasAnalyticNullspace`, characterizes $\mathbb{R}$-ellipticity of a
constant-coefficient first-order symbol `A` via nonvanishing of globally real-analytic `A`-free
maps on nonempty Euclidean Lipschitz hypersurfaces
(`PaperLib.OperatorBV.isEllipticSymbol_iff_forall_isLipschitzHypersurface_analytic`), proves that
any symbol with real-analytic nullspace is $\mathbb{R}$-elliptic and satisfies unique continuation
on Lipschitz hypersurfaces, and specializes this result to $\mathbb{C}$-elliptic operators and
their polynomial nullspaces `aNullPolySpace A`.

## Main declarations

* `PaperLib.OperatorBV.HasAnalyticNullspace`, `PaperLib.OperatorBV.hasAnalyticNullspace_iff`,
  `PaperLib.OperatorBV.IsCEllipticSymbol.hasAnalyticNullspace`,
  `PaperLib.OperatorBV.HasAnalyticNullspace.isEllipticSymbol`.
* `PaperLib.OperatorBV.isEllipticSymbol_iff_forall_isLipschitzHypersurface_analytic`,
  `PaperLib.OperatorBV.HasAnalyticNullspace.eq_zero_of_eqOn_zero_isLipschitzHypersurface`.
* `PaperLib.OperatorBV.IsCEllipticSymbol.eq_zero_of_eqOn_zero_isLipschitzHypersurface`,
  `PaperLib.OperatorBV.IsCEllipticSymbol.eq_zero_of_ae_eq_zero_isLipschitzHypersurface`.
* `PaperLib.OperatorBV.hasAnalyticNullspace_fullGradSymbol`,
  `PaperLib.OperatorBV.hasAnalyticNullspace_symmGradSymbol`.

## References

* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti OperatorBV
open scoped ContDiff Distributions InnerProductSpace Topology

namespace PaperLib.OperatorBV

section REllipticity

/-- A symbol `A` has an analytic nullspace if every global distributional solution
`u ∈ aNullspace A` is represented by a globally real-analytic function `f : E → V`. -/
def HasAnalyticNullspace
    {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [MeasurableSpace E] [BorelSpace E] (A : E →L[ℝ] (V →L[ℝ] W)) : Prop :=
  ∀ u ∈ aNullspace A, ∃ f : E → V, AnalyticOnNhd ℝ f Set.univ ∧
    u = Distribution.ofFun (⊤ : Opens E) f volume ⊤

/-- Characterization of `HasAnalyticNullspace`. -/
theorem hasAnalyticNullspace_iff
    {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [MeasurableSpace E] [BorelSpace E] (A : E →L[ℝ] (V →L[ℝ] W)) :
    HasAnalyticNullspace A ↔ (∀ u ∈ aNullspace A, ∃ f : E → V, AnalyticOnNhd ℝ f Set.univ ∧
      u = Distribution.ofFun (⊤ : Opens E) f volume ⊤) := Iff.rfl

/-- Every $\mathbb{C}$-elliptic symbol between finite-dimensional spaces has an analytic
nullspace. -/
theorem IsCEllipticSymbol.hasAnalyticNullspace
    {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace E] [BorelSpace E] {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A) :
    HasAnalyticNullspace A := fun u hu ↦ by
  rw [aNullspace_def] at hu
  obtain ⟨_, hl⟩ := hA.exists_polyMap_of_mem_aNullspaceOn
  obtain ⟨P, hP_mem, hP_eq⟩ := hl volume ⊤ isConnected_univ u hu
  exact ⟨P, analyticOnNhd_of_mem_polyMapSubmodule hP_mem, hP_eq⟩

/-- Any symbol with a real-analytic distributional nullspace is $\mathbb{R}$-elliptic:
if `A ξ v = 0` for nonzero `ξ` and `v`, a plane wave with a smooth compactly supported profile
lies in `aNullspace A` without being real-analytic. -/
theorem HasAnalyticNullspace.isEllipticSymbol
    {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [MeasurableSpace E] [BorelSpace E]
    {A : E →L[ℝ] (V →L[ℝ] W)} (hA : HasAnalyticNullspace A) :
    IsEllipticSymbol A := by
  by_contra hEll
  rw [isEllipticSymbol_iff] at hEll
  push Not at hEll
  obtain ⟨ξ, hξ, hinj⟩ := hEll
  rw [injective_iff_map_eq_zero] at hinj
  push Not at hinj
  obtain ⟨v, hv_eq, hv_ne⟩ := hinj
  let φ : ℝ → ℝ := fun t ↦ Real.smoothTransition (1 - t ^ 2)
  have hφ_cd : ContDiff ℝ ∞ φ :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_const.sub (contDiff_id.pow 2))
  have hφ_0 : φ 0 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hφ_vanish : ∀ t : ℝ, 1 < t → φ t = 0 := fun t ht ↦
    Real.smoothTransition.zero_of_nonpos (by nlinarith)
  let g : E → V := fun x ↦ φ ⟪ξ, x⟫_ℝ • v
  have hg_cd : ContDiff ℝ ∞ g := (hφ_cd.comp (innerSL ℝ ξ).contDiff).smul contDiff_const
  have hg_sol : ∀ x, firstOrderApply A g x = 0 := fun x ↦ by
    simpa [g, hv_eq] using firstOrderApply_planeWave A (φ := φ) ξ v
      (hφ_cd.differentiable (by simp) _)
  have hg_null : Distribution.ofFun (⊤ : Opens E) g volume ⊤ ∈ aNullspace A := by
    have hg1 : ContDiffOn ℝ 1 g (⊤ : Opens E) :=
      (hg_cd.of_le (by simp)).contDiffOn
    rw [mem_aNullspace_iff, firstOrderDist_ofFun_contDiffOn A hg1,
      show firstOrderApply A g = 0 from funext hg_sol, Distribution.ofFun_zero]
  obtain ⟨f, hf_an, hf_eq⟩ := hA _ hg_null
  have hae := Distribution.ofFun_injective
    (hg_cd.continuous.continuousOn.locallyIntegrableOn (⊤ : Opens E).isOpen.measurableSet)
    (hf_an.continuous.continuousOn.locallyIntegrableOn (⊤ : Opens E).isOpen.measurableSet)
    hf_eq
  have hgf : g = f := Measure.eq_of_ae_eq (by simpa using hae) hg_cd.continuous hf_an.continuous
  have hg_an : AnalyticOnNhd ℝ g Set.univ := hgf ▸ hf_an
  let γ : ℝ →L[ℝ] E := ContinuousLinearMap.toSpanSingleton ℝ ξ
  have hcomp_an : AnalyticOnNhd ℝ (g ∘ γ) Set.univ :=
    hg_an.comp (γ.analyticOnNhd Set.univ) (Set.mapsTo_univ _ _)
  have hξ2_pos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hξ)
  let t₁ : ℝ := 2 / ‖ξ‖ ^ 2
  have ht₁_mem : t₁ ∈ Set.Ioi (1 / ‖ξ‖ ^ 2) := by
    change 1 / ‖ξ‖ ^ 2 < 2 / ‖ξ‖ ^ 2
    exact div_lt_div_of_pos_right (by norm_num) hξ2_pos
  have hev : (g ∘ γ) =ᶠ[𝓝 t₁] 0 := by
    filter_upwards [isOpen_Ioi.mem_nhds ht₁_mem] with t ht
    have hgt : 1 < t * ‖ξ‖ ^ 2 := (div_lt_iff₀ hξ2_pos).mp ht
    have hinner : ⟪ξ, γ t⟫_ℝ = t * ‖ξ‖ ^ 2 := by
      change ⟪ξ, t • ξ⟫_ℝ = t * ‖ξ‖ ^ 2
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    change φ ⟪ξ, γ t⟫_ℝ • v = 0
    rw [hinner, hφ_vanish _ hgt, zero_smul]
  have h0 : (g ∘ γ) = 0 := hcomp_an.eq_of_eventuallyEq analyticOnNhd_const hev
  have hval := congrFun h0 0
  change φ ⟪ξ, (0 : ℝ) • ξ⟫_ℝ • v = 0 at hval
  rw [zero_smul, inner_zero_right, hφ_0, one_smul] at hval
  exact hv_ne hval

private def cmmApply {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ} (m : Fin n → E) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) V →L[ℝ] V where
  toFun f := f m; map_add' _ _ := rfl; map_smul' _ _ := rfl; cont := continuous_eval_const m

private theorem firstOrderApply_fderiv_eq_zero_of_contDiff
    {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : E →L[ℝ] (V →L[ℝ] W)) {g : E → V} (hg : ContDiff ℝ ∞ g)
    (hsol : ∀ x : E, firstOrderApply A g x = 0) (v : E) (x : E) :
    firstOrderApply A (fun y ↦ fderiv ℝ g y v) x = 0 := by
  let bE := stdOrthonormalBasis ℝ E
  have hfd_eq (w : E) : fderiv ℝ (fun y ↦ fderiv ℝ g y v) x w =
      fderiv ℝ (fun y ↦ fderiv ℝ g y w) x v := by
    have hdf := (hg.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x
    have hL := congrArg (· w) ((ContinuousLinearMap.apply ℝ V v).hasFDerivAt.comp x
      hdf.hasFDerivAt).fderiv
    have hR := congrArg (· v) ((ContinuousLinearMap.apply ℝ V w).hasFDerivAt.comp x
      hdf.hasFDerivAt).fderiv
    change fderiv ℝ (fun y ↦ fderiv ℝ g y v) x w = fderiv ℝ (fderiv ℝ g) x w v at hL
    change fderiv ℝ (fun y ↦ fderiv ℝ g y w) x v = fderiv ℝ (fderiv ℝ g) x v w at hR
    rw [hL, hR]; exact ((hg.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq w v
  have hsum_diff (i : Fin (Module.finrank ℝ E)) :
      HasFDerivAt (fun y ↦ A (bE i) (fderiv ℝ g y (bE i)))
        ((A (bE i)).comp (fderiv ℝ (fun y ↦ fderiv ℝ g y (bE i)) x)) x :=
    (A (bE i)).hasFDerivAt.comp x (((hg.fderiv_right (m := 1) (by simp)).clm_apply
      contDiff_const).differentiable one_ne_zero x).hasFDerivAt
  have hzero_fd : fderiv ℝ (firstOrderApply A g) x v = 0 := by
    rw [show firstOrderApply A g = 0 from funext hsol]; simp
  rw [show firstOrderApply A g = fun y ↦ ∑ i, A (bE i) (fderiv ℝ g y (bE i)) from
    funext fun y ↦ firstOrderApply_def A g y, (HasFDerivAt.fun_sum fun i _ ↦ hsum_diff i).fderiv]
    at hzero_fd
  simp only [sum_apply, ContinuousLinearMap.comp_apply] at hzero_fd
  rw [firstOrderApply_def]; simpa only [← hfd_eq] using hzero_fd

private theorem firstOrderApply_iteratedFDeriv_eq_zero
    {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : E →L[ℝ] (V →L[ℝ] W)) {f : E → V} (hf : ContDiff ℝ ∞ f)
    (hsol : ∀ x : E, firstOrderApply A f x = 0) :
    ∀ (n : ℕ) (m : Fin n → E) (x : E),
      firstOrderApply A (fun y ↦ iteratedFDeriv ℝ n f y m) x = 0
  | 0, _, x => by simpa using hsol x
  | n + 1, m, x => by
    have hcd_all : ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) := hf.iteratedFDeriv_right (by simp)
    have heq : (fun y ↦ iteratedFDeriv ℝ (n + 1) f y m) =
        fun y ↦ fderiv ℝ (⇑(cmmApply (Fin.tail m)) ∘ iteratedFDeriv ℝ n f) y (m 0) := by
      ext y; rw [iteratedFDeriv_succ_apply_left]
      exact (congrArg (· (m 0)) ((cmmApply (Fin.tail m)).hasFDerivAt.comp y
        (hcd_all.differentiable (by simp) y).hasFDerivAt).fderiv).symm
    have hih : ∀ x, firstOrderApply A (⇑(cmmApply (Fin.tail m)) ∘ iteratedFDeriv ℝ n f) x = 0 :=
      firstOrderApply_iteratedFDeriv_eq_zero A hf hsol n (Fin.tail m)
    rw [heq]
    exact firstOrderApply_fderiv_eq_zero_of_contDiff A
      ((cmmApply (Fin.tail m)).contDiff.comp hcd_all) hih (m 0) x

private theorem fderiv_eq_zero_on_isLipschitzHypersurface
    {d : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsEllipticSymbol A)
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ)
    {g : EuclideanSpace ℝ (Fin d) → V} (hg : ContDiff ℝ ∞ g)
    (hsol : ∀ x, firstOrderApply A g x = 0) (hgΓ : Set.EqOn g 0 Γ) :
    ∀ x ∈ Γ, fderiv ℝ g x = 0 := by
  intro x hxΓ
  rcases isLipschitzHypersurface_iff.mp hΓ with ⟨_, _, hcharts⟩
  obtain ⟨e, h, r₀, L, φ, V₀, S₀, hh, hr₀, hφ, hex, hφ0, hV₀, h0V₀, hV₀S₀, _, _, heq⟩ :=
    hcharts x (subset_closure hxΓ)
  let E' := EuclideanSpace ℝ (Fin (d - 1))
  let toLpCLM := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E').symm.toContinuousLinearMap
  let Φ : E' → EuclideanSpace ℝ (Fin d) := fun y ↦ e.symm (toLpCLM (φ y, y))
  let W₀ : Set E' := (fun y ↦ toLpCLM (φ y, y)) ⁻¹' normalCylinder h r₀
  have hW₀ : IsOpen W₀ := (isOpen_normalCylinder h r₀).preimage
    (toLpCLM.continuous.comp (hφ.continuous.prodMk continuous_id))
  have h0g : toLpCLM (φ 0, 0) = (0 : WithLp 2 (ℝ × E')) := by
    rw [hφ0]; exact map_zero toLpCLM
  have h0W₀ : (0 : E') ∈ W₀ := by rw [mem_preimage, h0g]; exact zero_mem_normalCylinder hh hr₀
  have hΦ_mem : ∀ y ∈ V₀ ∩ W₀, Φ y ∈ Γ := fun y ⟨hyV, hyW⟩ ↦ by
    have hz : toLpCLM (φ y, y) ∈
        {z | z ∈ normalCylinder h r₀ ∧ z.fst = φ z.snd ∧ z.snd ∈ S₀} :=
      ⟨hyW, rfl, hV₀S₀ hyV⟩
    rw [← heq] at hz; rcases hz.1 with ⟨w, hwΓ, hwe⟩; rwa [show Φ y = w from by simp [Φ, ← hwe]]
  let U_diff : Set E' := { y | DifferentiableAt ℝ φ y }
  have hae_diff : volume U_diffᶜ = 0 := ae_iff.mp hφ.ae_differentiableAt
  have h0_cl : (0 : E') ∈ closure (V₀ ∩ W₀ ∩ U_diff) := by
    rw [Metric.mem_closure_iff]; intro ε hε
    have hopen : IsOpen (ball (0 : E') ε ∩ W₀ ∩ V₀) := (isOpen_ball.inter hW₀).inter hV₀
    obtain ⟨y₀, hy₀W, hy₀V⟩ := mem_closure_iff.mp h0V₀ (ball 0 ε ∩ W₀) (isOpen_ball.inter hW₀)
      ⟨mem_ball_self hε, h0W₀⟩
    have hpos : 0 < volume (ball (0 : E') ε ∩ W₀ ∩ V₀) := hopen.measure_pos volume ⟨y₀, hy₀W, hy₀V⟩
    obtain ⟨y, hy⟩ : (ball (0 : E') ε ∩ W₀ ∩ V₀ ∩ U_diff).Nonempty := by
      by_contra! hemp
      have hsub : ball (0 : E') ε ∩ W₀ ∩ V₀ ⊆ U_diffᶜ := fun z hz hzd ↦
        Set.eq_empty_iff_forall_notMem.mp hemp z ⟨hz, hzd⟩
      exact hpos.ne' (le_antisymm ((measure_mono hsub).trans hae_diff.le) (by simp))
    exact ⟨y, ⟨⟨hy.1.2, hy.1.1.2⟩, hy.2⟩, by simpa [dist_comm] using mem_ball_zero_iff.mp hy.1.1.1⟩
  have hfd_good : ∀ y ∈ V₀ ∩ W₀ ∩ U_diff, fderiv ℝ g (Φ y) = 0 := by
    rintro y ⟨⟨hyV, hyW⟩, hy_diff⟩
    let eL := e.symm.linearIsometryEquiv.toContinuousLinearMap
    have he_eq : (fun z ↦ e.symm z) = fun z ↦ e.symm 0 + eL z := funext fun z ↦ by
      have hv := e.symm.map_vadd 0 z
      simpa [eL, vadd_eq_add, add_comm] using hv
    have he_fd : HasFDerivAt (fun z ↦ e.symm z) eL (toLpCLM (φ y, y)) := by
      rw [he_eq]; exact HasFDerivAt.const_add (e.symm 0) eL.hasFDerivAt
    have hg_fd : HasFDerivAt (fun z ↦ toLpCLM (φ z, z))
        (toLpCLM.comp ((fderiv ℝ φ y).prod (ContinuousLinearMap.id ℝ E'))) y :=
      toLpCLM.hasFDerivAt.comp y (hy_diff.hasFDerivAt.prodMk (hasFDerivAt_id y))
    have hΦ_fd : HasFDerivAt Φ
        (eL.comp (toLpCLM.comp ((fderiv ℝ φ y).prod (ContinuousLinearMap.id ℝ E')))) y :=
      he_fd.comp y hg_fd
    have hcomp_zero : (g ∘ Φ) =ᶠ[𝓝 y] 0 := by
      filter_upwards [(hV₀.inter hW₀).mem_nhds ⟨hyV, hyW⟩] with z hz; exact hgΓ (hΦ_mem z hz)
    have hcomp_fd : fderiv ℝ g (Φ y) ∘L
        (eL.comp (toLpCLM.comp ((fderiv ℝ φ y).prod (ContinuousLinearMap.id ℝ E')))) = 0 := by
      have h0 := ((hg.differentiable (by simp) (Φ y)).hasFDerivAt.comp y hΦ_fd).fderiv
      rw [hcomp_zero.fderiv_eq, fderiv_zero] at h0; exact h0.symm
    let ν : EuclideanSpace ℝ (Fin d) := eL (WithLp.toLp 2 (1, 0))
    let α : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
      { toFun := fun w ↦ (e.linearIsometryEquiv w).fst - fderiv ℝ φ y (e.linearIsometryEquiv w).snd
        map_add' u₁ u₂ := by simp; ring
        map_smul' c u := by simp; ring
        cont := ((WithLp.prod_continuous_ofLp 2 ℝ E').fst.comp
            e.linearIsometryEquiv.continuous).sub
          ((fderiv ℝ φ y).continuous.comp
            ((WithLp.prod_continuous_ofLp 2 ℝ E').snd.comp e.linearIsometryEquiv.continuous)) }
    have hdecomp (w : EuclideanSpace ℝ (Fin d)) : w = α w • ν +
        eL (toLpCLM ((fderiv ℝ φ y).prod (ContinuousLinearMap.id ℝ E')
          (e.linearIsometryEquiv w).snd)) := by
      let z := e.linearIsometryEquiv w
      have hz_eq : z = (z.fst - fderiv ℝ φ y z.snd) • WithLp.toLp 2 (1, 0) +
          WithLp.toLp 2 (fderiv ℝ φ y z.snd, z.snd) :=
        (WithLp.ext_iff 2).mpr (Prod.ext (by simp [smul_eq_mul]) (by simp))
      have hw_eq : eL z = w := e.linearIsometryEquiv.symm_apply_apply w
      conv_lhs => rw [← hw_eq, hz_eq, map_add, map_smul]
      rfl
    have hrank1 (w : EuclideanSpace ℝ (Fin d)) :
        fderiv ℝ g (Φ y) w = α w • fderiv ℝ g (Φ y) ν := by
      conv_lhs => rw [hdecomp w]
      have hvan : fderiv ℝ g (Φ y) (eL (toLpCLM ((fderiv ℝ φ y).prod (ContinuousLinearMap.id ℝ E')
          (e.linearIsometryEquiv w).snd))) = 0 := by
        simpa [ContinuousLinearMap.comp_apply] using
          DFunLike.congr_fun hcomp_fd (e.linearIsometryEquiv w).snd
      rw [map_add, map_smul, hvan, add_zero]
    let bE := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
    let ξ : EuclideanSpace ℝ (Fin d) := ∑ i, α (bE i) • bE i
    have hξ_inner (j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) :
        ⟪ξ, bE j⟫_ℝ = α (bE j) := by
      dsimp only [ξ]; rw [sum_inner, Finset.sum_eq_single j]
      · rw [real_inner_smul_left, bE.inner_eq_one, mul_one]
      · intro i _ hij; rw [real_inner_smul_left, bE.inner_eq_zero hij, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hα_inner (w : EuclideanSpace ℝ (Fin d)) : α w = ⟪ξ, w⟫_ℝ := by
      conv_lhs => rw [← bE.sum_repr' w]
      conv_rhs => rw [← bE.sum_repr' w]
      simp only [map_sum, map_smul, inner_sum, real_inner_smul_right, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hξ_inner i]
    have hAξ : A ξ (fderiv ℝ g (Φ y) ν) = 0 := by
      have hs := hsol (Φ y); rw [firstOrderApply_def] at hs
      conv_lhs at hs => arg 2; ext i; rw [hrank1 (bE i), hα_inner (bE i)]
      have hlin : ∑ i, A (bE i) (⟪ξ, bE i⟫_ℝ • fderiv ℝ g (Φ y) ν) =
          A (∑ i, ⟪ξ, bE i⟫_ℝ • bE i) (fderiv ℝ g (Φ y) ν) := by simp [map_sum, map_smul]
      rw [hlin] at hs; simpa [ξ, hξ_inner] using hs
    rcases eq_or_ne ξ 0 with hξ0 | hξne
    · ext w; rw [hrank1, hα_inner, hξ0]; simp
    · have hv0 : fderiv ℝ g (Φ y) ν = 0 :=
        (injective_iff_map_eq_zero (A ξ)).mp ((isEllipticSymbol_iff A).mp hA ξ hξne) _ hAξ
      ext w; rw [hrank1, hv0]; simp
  have hclosed : IsClosed { y : E' | fderiv ℝ g (Φ y) = 0 } :=
    isClosed_eq ((hg.continuous_fderiv (by simp)).comp
      (e.symm.continuous.comp (toLpCLM.continuous.comp (hφ.continuous.prodMk continuous_id))))
      continuous_const
  have hΦ0 : Φ 0 = x := by dsimp only [Φ]; rw [h0g, ← hex, e.symm_apply_apply]
  simpa [hΦ0] using hclosed.closure_subset_iff.mpr hfd_good h0_cl

/-- Real-analytic characterization of $\mathbb{R}$-ellipticity: for any symbol `A` on `ℝ^d`, `A` is
$\mathbb{R}$-elliptic iff no nontrivial globally real-analytic `A`-free map vanishes on a nonempty
Lipschitz hypersurface. -/
theorem isEllipticSymbol_iff_forall_isLipschitzHypersurface_analytic
    {d : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)) :
    IsEllipticSymbol A ↔
      ∀ (Γ : Set (EuclideanSpace ℝ (Fin d))), IsLipschitzHypersurface Γ → Γ.Nonempty →
        ∀ f : EuclideanSpace ℝ (Fin d) → V, AnalyticOnNhd ℝ f Set.univ →
          Distribution.ofFun (⊤ : Opens (EuclideanSpace ℝ (Fin d))) f volume ⊤ ∈ aNullspace A →
          Set.EqOn f 0 Γ → f = 0 := by
  constructor
  · intro hA Γ hΓ hΓne f hf_an hf_null hfΓ
    have hf_cd : ContDiff ℝ ∞ f := hf_an.contDiff
    have hsol : ∀ x, firstOrderApply A f x = 0 := by
      have h0 : Distribution.ofFun (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
          (firstOrderApply A f) volume ⊤ = 0 := by
        rw [← firstOrderDist_ofFun_contDiffOn A (hf_cd.of_le (by simp)).contDiffOn]
        exact (mem_aNullspace_iff A _).mp hf_null
      have hae := Distribution.ofFun_injective
        ((contDiff_firstOrderApply A hf_cd).continuous.continuousOn.locallyIntegrableOn
          (⊤ : Opens (EuclideanSpace ℝ (Fin d))).isOpen.measurableSet)
        locallyIntegrableOn_zero (h0.trans Distribution.ofFun_zero.symm)
      exact congrFun (Measure.eq_of_ae_eq (by simpa using hae)
        (contDiff_firstOrderApply A hf_cd).continuous continuous_zero)
    have hall : ∀ (n : ℕ) (m : Fin n → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)),
        x ∈ Γ → iteratedFDeriv ℝ n f x m = 0 := by
      intro n; induction n with
      | zero => intro m x hx; simpa using hfΓ hx
      | succ n ih =>
        intro m x hx
        have hcd_all : ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) := hf_cd.iteratedFDeriv_right (by simp)
        let g : EuclideanSpace ℝ (Fin d) → V := ⇑(cmmApply (Fin.tail m)) ∘ iteratedFDeriv ℝ n f
        have hg_cd : ContDiff ℝ ∞ g := (cmmApply (Fin.tail m)).contDiff.comp hcd_all
        have hfd0 := fderiv_eq_zero_on_isLipschitzHypersurface hA hΓ hg_cd
          (firstOrderApply_iteratedFDeriv_eq_zero A hf_cd hsol n (Fin.tail m))
          (fun y hy ↦ ih (Fin.tail m) y hy) x hx
        rw [iteratedFDeriv_succ_apply_left]
        have hfd := ((cmmApply (Fin.tail m)).hasFDerivAt.comp x
          (hcd_all.differentiable (by simp) x).hasFDerivAt).fderiv
        have hfd_eq : fderiv ℝ g x (m 0) =
            (fderiv ℝ (iteratedFDeriv ℝ n f) x (m 0)) (Fin.tail m) := congrArg (· (m 0)) hfd
        rw [← hfd_eq, hfd0]; simp
    obtain ⟨x₀, hx₀⟩ := hΓne; obtain ⟨p, r, hp⟩ := hf_an x₀ (mem_univ x₀)
    have hev : f =ᶠ[𝓝 x₀] 0 := by
      filter_upwards [Metric.eball_mem_nhds x₀ hp.r_pos] with z hz
      have hy : z - x₀ ∈ Metric.eball (0 : EuclideanSpace ℝ (Fin d)) r := by
        simpa [Metric.mem_eball, eDist_eq_eNorm_sub] using hz
      have hsum := hp.hasSum_iteratedFDeriv hy
      have hterm0 :
          (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n f x₀ (fun _ ↦ z - x₀)) = 0 :=
        funext fun n ↦ by simp [hall n (fun _ ↦ z - x₀) x₀ hx₀]
      rw [hterm0, add_sub_cancel] at hsum
      change f z = 0
      exact HasSum.unique hsum hasSum_zero
    exact hf_an.eq_of_eventuallyEq analyticOnNhd_const hev
  · intro huc; by_contra hEll; rw [isEllipticSymbol_iff] at hEll; push Not at hEll
    obtain ⟨ξ, hξ, hinj⟩ := hEll; rw [injective_iff_map_eq_zero] at hinj; push Not at hinj
    obtain ⟨v, hv_eq, hv_ne⟩ := hinj
    let Γ : Set (EuclideanSpace ℝ (Fin d)) := { x | ⟪ξ, x⟫_ℝ = 0 }
    let f : EuclideanSpace ℝ (Fin d) → V := fun x ↦ ⟪ξ, x⟫_ℝ • v
    have hf_an : AnalyticOnNhd ℝ f Set.univ :=
      ((innerSL ℝ ξ).analyticOnNhd Set.univ).smul analyticOnNhd_const
    have hf_sol : ∀ x, firstOrderApply A f x = 0 := fun x ↦ by
      simpa [f, hv_eq] using firstOrderApply_planeWave A (φ := id) ξ v differentiableAt_id
    have hf_null : Distribution.ofFun (⊤ : Opens (EuclideanSpace ℝ (Fin d))) f volume ⊤ ∈
        aNullspace A := by
      have hf1 : ContDiffOn ℝ 1 f (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
        (hf_an.contDiff.of_le (le_top : (1 : WithTop ℕ∞) ≤ _)).contDiffOn
      rw [mem_aNullspace_iff, firstOrderDist_ofFun_contDiffOn A hf1,
        show firstOrderApply A f = 0 from funext hf_sol, Distribution.ofFun_zero]
    have hf0 := huc Γ (isLipschitzHypersurface_hyperplane hξ 0) ⟨0, by simp [Γ]⟩ f hf_an hf_null
      fun x hx ↦ by have hx0 : ⟪ξ, x⟫_ℝ = 0 := hx; simp [f, hx0]
    have hf0_xi : ⟪ξ, ξ⟫_ℝ • v = 0 := by simpa [f] using congrFun hf0 ξ
    rw [real_inner_self_eq_norm_sq] at hf0_xi
    exact hv_ne ((smul_eq_zero.mp hf0_xi).resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)))

/-- Unique continuation on Lipschitz hypersurfaces for symbols with real-analytic nullspace:
if `HasAnalyticNullspace A`, every continuous global `A`-free solution `f` vanishing pointwise on
a nonempty Lipschitz hypersurface `Γ` vanishes identically. -/
theorem HasAnalyticNullspace.eq_zero_of_eqOn_zero_isLipschitzHypersurface
    {d : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : HasAnalyticNullspace A)
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ) (hΓne : Γ.Nonempty)
    {f : EuclideanSpace ℝ (Fin d) → V} (hf_cont : Continuous f)
    (hf_null : Distribution.ofFun (⊤ : Opens (EuclideanSpace ℝ (Fin d))) f volume ⊤ ∈ aNullspace A)
    (hfΓ : Set.EqOn f 0 Γ) :
    f = 0 := by
  obtain ⟨g, hg_an, hg_eq⟩ := hA _ hf_null
  have hae := Distribution.ofFun_injective
    (hf_cont.continuousOn.locallyIntegrableOn
      (⊤ : Opens (EuclideanSpace ℝ (Fin d))).isOpen.measurableSet)
    (hg_an.continuous.continuousOn.locallyIntegrableOn
      (⊤ : Opens (EuclideanSpace ℝ (Fin d))).isOpen.measurableSet) hg_eq
  have hfg : f = g := Measure.eq_of_ae_eq (by simpa using hae) hf_cont hg_an.continuous
  exact hfg.trans (((isEllipticSymbol_iff_forall_isLipschitzHypersurface_analytic A).mp
    hA.isEllipticSymbol) Γ hΓ hΓne g hg_an (hg_eq ▸ hf_null) (hfg ▸ hfΓ))

/-- For a $\mathbb{C}$-elliptic symbol `A`, any polynomial solution `f ∈ aNullPolySpace A`
vanishing pointwise on a nonempty Lipschitz hypersurface `Γ` vanishes identically. -/
theorem IsCEllipticSymbol.eq_zero_of_eqOn_zero_isLipschitzHypersurface
    {d : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ) (hΓne : Γ.Nonempty)
    {f : EuclideanSpace ℝ (Fin d) → V} (hf : f ∈ aNullPolySpace A) (hfΓ : Set.EqOn f 0 Γ) :
    f = 0 :=
  ((isEllipticSymbol_iff_forall_isLipschitzHypersurface_analytic A).mp hA.isEllipticSymbol)
    Γ hΓ hΓne f (analyticOnNhd_of_mem_aNullPolySpace hf)
    (by rw [aNullspace_def]; exact ofFun_mem_aNullspaceOn_of_mem_aNullPolySpace volume A ⊤ hf) hfΓ

/-- For a $\mathbb{C}$-elliptic symbol `A`, any polynomial solution `f ∈ aNullPolySpace A`
vanishing $\mathcal{H}^{d-1}_{\mathrm{Euc}} \llcorner \Gamma$-a.e. on a nonempty Lipschitz
hypersurface `Γ` vanishes identically. -/
theorem IsCEllipticSymbol.eq_zero_of_ae_eq_zero_isLipschitzHypersurface
    {d : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ) (hΓne : Γ.Nonempty)
    {f : EuclideanSpace ℝ (Fin d) → V} (hf : f ∈ aNullPolySpace A)
    (hfΓ : f =ᵐ[(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ] 0) :
    f = 0 :=
  IsCEllipticSymbol.eq_zero_of_eqOn_zero_isLipschitzHypersurface hA hΓ hΓne hf
    (hΓ.eqOn_zero_of_ae_eq_zero (contDiff_of_mem_aNullPolySpace hf).continuous hfΓ)

/-- The full gradient symbol `fullGradSymbol E V` has a real-analytic nullspace. -/
theorem hasAnalyticNullspace_fullGradSymbol (E V : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace E] [BorelSpace E] : HasAnalyticNullspace (fullGradSymbol E V) :=
  IsCEllipticSymbol.hasAnalyticNullspace (isCEllipticSymbol_fullGradSymbol E V)

/-- The symmetric gradient symbol `symmGradSymbol E` has a real-analytic nullspace. -/
theorem hasAnalyticNullspace_symmGradSymbol (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] : HasAnalyticNullspace (symmGradSymbol E) :=
  IsCEllipticSymbol.hasAnalyticNullspace (isCEllipticSymbol_symmGradSymbol E)

end REllipticity

end PaperLib.OperatorBV

end
