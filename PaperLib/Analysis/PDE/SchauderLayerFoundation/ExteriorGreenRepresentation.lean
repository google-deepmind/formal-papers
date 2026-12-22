/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Holder.HarmonicC1Holder
public import PaperLib.Analysis.PDE.HarmonicLayerPotential.Defs

import PaperLib.Analysis.Holder.BoundaryTrace
import PaperLib.Analysis.Holder.CkDomainNormal
import PaperLib.Analysis.Holder.ClosureC1Holder
import PaperLib.Analysis.Holder.DomainOperations
import PaperLib.Analysis.PDE.SchauderLayerFoundation.CkHolderGreen
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartGeometry
import PaperLib.Analysis.PDE.SchauderLayerFoundation.GreenRepresentation
import PaperLib.Analysis.PDE.SchauderLayerFoundation.SingleLayerKernel
import PaperLib.Analysis.PDE.SchauderLayerFoundation.WeaklySingularKernels
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Topology.MetricSpace.Holder

/-!
# Exterior Green Representation Formula on `C^{1,α}` Domains

This module proves the exterior Green representation formula on unbounded complements `(closure Ω)ᶜ`
of bounded `C^{1,α}` domains `Ω ⊆ ℝⁿ` (`n ≥ 3`, `0 < α < 1`), together with boundary surface
integrability helpers and a three-dimensional unit-ball fundamental-solution witness, all under
standard Lean axioms.

## Main results

* `PaperLib.Analysis.PDE.SchauderLayerFoundation.integrable_extFrontierFun_of_continuous`: surface
  integrability of the zero-extension of a continuous boundary density on `frontier Ω`.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.frontier_subset_closure_sdiff_closure`:
  containment of
  `frontier Ω` inside the closure of any enclosing shell `ball 0 R₀ \ closure Ω`.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.green_representation_exterior_domain`:
  exterior, boundary
  half-jump, and interior vanishing representation identities for functions harmonic on
  `(closure Ω)ᶜ` and harmonic at infinity.

## References

* G. B. Folland, *Introduction to Partial Differential Equations*, 2nd ed., Princeton Univ. Press,
  1995, Chapters 2–3.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer-Verlag, Berlin, 1983, Chapters 2 and 4.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.SchauderLayerFoundation

open Metric Set Filter Topology MeasureTheory HolderPotential TauCeti.PDE
open scoped NNReal Pointwise

private lemma integrable_of_continuousOn_frontier {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : ContinuousOn F (frontier Ω)) :
    Integrable F (euclideanSurfaceMeasure Ω) := by
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain hΩ
  obtain ⟨M, hM⟩ :=
    (isC1Domain_of_isBoundedCkHolderDomain hΩ).isCompact_frontier.exists_bound_of_continuousOn hF
  exact Integrable.of_bound (by
      rw [euclideanSurfaceMeasure_def]
      exact hF.aestronglyMeasurable isClosed_frontier.measurableSet)
    M (ae_surface_of_frontier hM)

private lemma continuousOn_extFrontierFun {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {g : frontier Ω → ℝ} (hg : Continuous g) :
    ContinuousOn (extFrontierFun Ω g) (frontier Ω) :=
  continuousOn_iff_continuous_domRestrict.mpr
    (hg.congr fun z ↦ (extFrontierFun_of_mem g z.property).symm)

/-- Surface integrability of the zero-extension `extFrontierFun Ω g` of any continuous function
`g : frontier Ω → ℝ` on a bounded `C^{1,α}` domain `Ω`. -/
theorem integrable_extFrontierFun_of_continuous {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {g : frontier Ω → ℝ} (hg : Continuous g) :
    Integrable (HolderPotential.extFrontierFun Ω g) (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
  integrable_of_continuousOn_frontier hΩ (continuousOn_extFrontierFun hg)

/-- For a bounded `C^{1,α}` domain `Ω` with `closure Ω ⊆ ball 0 R₀`, `frontier Ω` lies in
`closure (ball 0 R₀ \ closure Ω)`. -/
theorem frontier_subset_closure_sdiff_closure {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {R₀ : ℝ} (hcl₀ : closure Ω ⊆ Metric.ball 0 R₀) :
    frontier Ω ⊆ closure (Metric.ball 0 R₀ \ closure Ω) := by
  intro z hz
  have hΩc1 := isC1Domain_of_isBoundedCkHolderDomain hΩ
  have hn : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
  have hR₀ : 0 < R₀ := by
    obtain ⟨x, hx⟩ := hΩ.nonempty
    exact lt_of_le_of_lt (norm_nonneg _)
      (by simpa [mem_ball_zero_iff] using hcl₀ (subset_closure hx))
  rw [closure_sdiff_closure_of_isC1Domain (isC1Domain_ball hn 0 hR₀) hΩc1 hcl₀]
  exact ⟨subset_closure (hcl₀ (frontier_subset_closure hz)),
    fun hzΩ ↦ hz.2 (by rwa [hΩ.isOpen.interior_eq])⟩

private lemma exists_ball_closure_subset_ball {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {R₀ : ℝ} (hcl₀ : closure Ω ⊆ ball 0 R₀) :
    ∃ a₁ b₂ : ℝ, 0 < a₁ ∧ a₁ < b₂ ∧ b₂ < R₀ ∧ closure Ω ⊆ ball 0 a₁ := by
  have hΩc1 := isC1Domain_of_isBoundedCkHolderDomain hΩ
  obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := hΩc1.isCompact_closure.exists_isMaxOn hΩ.nonempty.closure
    continuous_norm.continuousOn
  have hz₀_lt : ‖z₀‖ < R₀ := by simpa [mem_ball_zero_iff] using hcl₀ hz₀_mem
  refine ⟨(‖z₀‖ + R₀) / 2, ((‖z₀‖ + R₀) / 2 + R₀) / 2, by linarith [norm_nonneg z₀],
    by linarith, by linarith, fun x hx ↦ ?_⟩
  have hle : ‖x‖ ≤ ‖z₀‖ := hz₀_max hx; exact mem_ball_zero_iff.mpr (by linarith)

private lemma shell_agree_near_sphere {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {R₀ a₁ b₂ : ℝ} (hR₀ : 0 < R₀) (hb₂R₀ : b₂ < R₀) (hb₂_pos : 0 < b₂)
    (hcl₀ : closure Ω ⊆ ball 0 R₀) (hcl_a₁ : closure Ω ⊆ ball 0 a₁) (hab : a₁ < b₂)
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (uShell : HarmonicClosureC1Holder α (ball 0 R₀ \ closure Ω))
    (hu_harm : InnerProductSpace.HarmonicOnNhd u (closure Ω)ᶜ)
    (hu_eq : ∀ (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ ball 0 R₀ \ closure Ω),
      uShell ⟨x, subset_closure hx⟩ = u x) :
    ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀ \ ball 0 b₂,
      ∃ hx₀ : x ∈ closure (ball 0 R₀ \ closure Ω), x ∈ (closure Ω)ᶜ ∧
      uShell ⟨x, hx₀⟩ = u x ∧ uShell.gradHolder ⟨x, hx₀⟩ = fderiv ℝ u x := by
  have hΩc1 := isC1Domain_of_isBoundedCkHolderDomain hΩ
  have hn₀ : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
  let Ω₀ := ball (0 : EuclideanSpace ℝ (Fin n)) R₀ \ closure Ω
  have hcl_Ω₀ : closure Ω₀ = closedBall 0 R₀ \ Ω := by
    simpa [Ω₀, closure_ball (0 : EuclideanSpace ℝ (Fin n)) hR₀.ne'] using
      closure_sdiff_closure_of_isC1Domain (isC1Domain_ball hn₀ 0 hR₀) hΩc1 hcl₀
  have hΩ₀_open : IsOpen Ω₀ := isOpen_ball.sdiff isClosed_closure
  intro x hx
  have hx_ext : x ∈ (closure Ω)ᶜ := fun hcl ↦
    hx.2 (mem_ball_zero_iff.mpr (by have := mem_ball_zero_iff.mp (hcl_a₁ hcl); linarith))
  have hx₀ : x ∈ closure Ω₀ := hcl_Ω₀ ▸ ⟨hx.1, fun hxΩ ↦ hx_ext (subset_closure hxΩ)⟩
  refine ⟨hx₀, hx_ext, ?_⟩
  by_cases hx_lt : ‖x‖ < R₀
  · have hx_in : x ∈ Ω₀ := ⟨mem_ball_zero_iff.mpr hx_lt, hx_ext⟩
    rw [HarmonicClosureC1Holder.gradHolder_eq]
    exact ⟨hu_eq x hx_in, (uShell.toClosureC1Holder.hasFDerivAt_interior hΩ₀_open hx_in
      fun y hy ↦ (hu_eq y hy).symm).fderiv.symm⟩
  · have hx_eq_R₀ : ‖x‖ = R₀ := le_antisymm (mem_closedBall_zero_iff.mp hx.1) (not_lt.mp hx_lt)
    let c (k : ℕ) : ℝ := 1 - (1 - b₂ / R₀) / ((k : ℝ) + 2)
    let seq' (k : ℕ) : EuclideanSpace ℝ (Fin n) := c k • x
    have hseq_in (k : ℕ) : seq' k ∈ Ω₀ := by
      have hdiv := div_lt_self (sub_pos.mpr ((div_lt_one hR₀).mpr hb₂R₀))
        (by linarith : (1 : ℝ) < (k : ℝ) + 2)
      have hpos : 0 < (1 - b₂ / R₀) / ((k : ℝ) + 2) :=
        div_pos (sub_pos.mpr ((div_lt_one hR₀).mpr hb₂R₀)) (by positivity)
      have hc0 : 0 < c k := by have := div_pos hb₂_pos hR₀; dsimp [c]; linarith
      have hcb : b₂ < c k * R₀ := (div_lt_iff₀ hR₀).mp (by dsimp [c]; linarith)
      have hnorm : ‖seq' k‖ = c k * R₀ := by rw [norm_smul, Real.norm_of_nonneg hc0.le, hx_eq_R₀]
      exact ⟨mem_ball_zero_iff.mpr (by rw [hnorm]; nlinarith),
        fun hcl ↦ by linarith [mem_ball_zero_iff.mp (hcl_a₁ hcl)]⟩
    have hseq_tend : Tendsto seq' atTop (𝓝 x) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 - b₂ / R₀) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq', c] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).smul_const x
    have ht_sub : Tendsto (fun k : ℕ ↦ (⟨seq' k, subset_closure (hseq_in k)⟩ : closure Ω₀))
        atTop (𝓝 ⟨x, hx₀⟩) := tendsto_subtype_rng.mpr hseq_tend
    have hx_nhd := isClosed_closure.isOpen_compl.mem_nhds hx_ext
    have hv_lim : Tendsto (fun k ↦ uShell ⟨seq' k, subset_closure (hseq_in k)⟩) atTop
        (𝓝 (uShell ⟨x, hx₀⟩)) :=
      (uShell.toClosureC1Holder.valHolder.continuous.continuousAt (x := ⟨x, hx₀⟩)).tendsto.comp
        ht_sub
    have hu_lim : Tendsto (fun k ↦ uShell ⟨seq' k, subset_closure (hseq_in k)⟩) atTop (𝓝 (u x)) :=
      ((hu_harm.contDiffOn.continuousOn.continuousAt hx_nhd).tendsto.comp hseq_tend).congr'
        (Eventually.of_forall fun k ↦ (hu_eq _ (hseq_in k)).symm)
    have hg_lim : Tendsto (fun k ↦ uShell.gradHolder ⟨seq' k, subset_closure (hseq_in k)⟩) atTop
        (𝓝 (uShell.gradHolder ⟨x, hx₀⟩)) :=
      (uShell.gradHolder.continuous.continuousAt (x := ⟨x, hx₀⟩)).tendsto.comp ht_sub
    have hdu_lim : Tendsto (fun k ↦ uShell.gradHolder ⟨seq' k, subset_closure (hseq_in k)⟩) atTop
        (𝓝 (fderiv ℝ u x)) :=
      (((hu_harm.contDiffOn.continuousOn_fderiv_of_isOpen isClosed_closure.isOpen_compl
        (by norm_num)).continuousAt hx_nhd).tendsto.comp hseq_tend).congr'
        (Eventually.of_forall fun k ↦ by
          rw [HarmonicClosureC1Holder.gradHolder_eq]
          exact (uShell.toClosureC1Holder.hasFDerivAt_interior hΩ₀_open (hseq_in k)
            fun y hy ↦ (hu_eq y hy).symm).fderiv)
    exact ⟨tendsto_nhds_unique hv_lim hu_lim, tendsto_nhds_unique hg_lim hdu_lim⟩

private lemma holderSpace_of_holderOnWith {n : ℕ} {α : ℝ≥0}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_comp : IsCompact K)
    (hα₀ : 0 < (α : ℝ)) (h : EuclideanSpace ℝ (Fin n) → F)
    {C : ℝ≥0} (hC : HolderOnWith C α h K) :
    ∃ H : TauCeti.HolderSpace α K F, ∀ z : K, H z = h z.val := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  let hMap : C(K, F) := ⟨fun z ↦ h z.val,
    (hC.continuousOn (NNReal.coe_pos.mp hα₀)).comp_continuous continuous_subtypeVal fun z ↦
        z.property⟩
  refine ⟨TauCeti.HolderSpace.ofBoundedContinuousFunction
      (BoundedContinuousFunction.mkOfCompact hMap) ⟨C, fun z₁ z₂ ↦ ?_⟩, fun z ↦ ?_⟩
  · simp only [BoundedContinuousFunction.mkOfCompact_apply, hMap, ContinuousMap.coe_mk]
    rw [edist_dist, edist_dist]
    simpa [Subtype.dist_eq, ENNReal.coe_rpow_of_nonneg, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
      using ENNReal.ofReal_le_ofReal (hC.dist_le z₁.property z₂.property)
  · exact (TauCeti.HolderSpace.ofBoundedContinuousFunction_apply _ _ z).trans rfl

private lemma holderSpace_glue_of_annulus {n : ℕ} {α : ℝ≥0}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hα₀ : 0 < (α : ℝ)) {K K₁ K₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hK_comp : IsCompact K) (hK₁_comp : IsCompact K₁) (hK₂_comp : IsCompact K₂)
    (hcov : K ⊆ K₁ ∪ K₂) {δ : ℝ≥0} (hδ : 0 < δ)
    (hgap : ∀ x ∈ K, ∀ y ∈ K, dist x y < δ → (x ∈ K₁ ∧ y ∈ K₁) ∨ (x ∈ K₂ ∧ y ∈ K₂))
    (h : EuclideanSpace ℝ (Fin n) → F)
    {C₁ C₂ : ℝ≥0} (h1 : HolderOnWith C₁ α h K₁) (h2 : HolderOnWith C₂ α h K₂) :
    ∃ H : TauCeti.HolderSpace α K F, ∀ z : K, H z = h z.val := by
  obtain ⟨B₁, hB₁⟩ :=
    hK₁_comp.exists_bound_of_continuousOn (h1.continuousOn (NNReal.coe_pos.mp hα₀))
  obtain ⟨B₂, hB₂⟩ :=
    hK₂_comp.exists_bound_of_continuousOn (h2.continuousOn (NNReal.coe_pos.mp hα₀))
  have hbd (x) (hx : x ∈ K) : ‖h x‖ ≤ max B₁ B₂ := (hcov hx).elim
    (fun h₁ ↦ (hB₁ x h₁).trans (le_max_left _ _)) (fun h₂ ↦ (hB₂ x h₂).trans (le_max_right _ _))
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, HolderOnWith C α h K :=
    ⟨_, HolderOnWith.of_dist_lt_of_dist_le (K := max C₁ C₂) (D := (2 * max B₁ B₂).toNNReal) hδ
      (fun x hx y hy hxy ↦ (hgap x hx y hy hxy).elim
        (fun ⟨hx₁, hy₁⟩ ↦ (h1.mono_const (le_max_left _ _)).dist_le hx₁ hy₁)
        (fun ⟨hx₂, hy₂⟩ ↦ (h2.mono_const (le_max_right _ _)).dist_le hx₂ hy₂))
      fun x hx y hy ↦ calc
        dist (h x) (h y) ≤ ‖h x‖ + ‖h y‖ := dist_le_norm_add_norm _ _
        _ ≤ 2 * max B₁ B₂ := by linarith [hbd x hx, hbd y hy]
        _ ≤ ((2 * max B₁ B₂).toNNReal : ℝ) := Real.le_coe_toNNReal _⟩
  exact holderSpace_of_holderOnWith hK_comp hα₀ h hC

private lemma holderOnWith_of_contDiffOn {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U K : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ≥0} (hα₁ : (α : ℝ) ≤ 1)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {h g : EuclideanSpace ℝ (Fin n) → F}
    (hh : ContDiffOn ℝ 1 h U) (hEq : EqOn g h K) : ∃ C : ℝ≥0, HolderOnWith C α g K := by
  have hloc : LocallyLipschitzOn K h := fun _ hx ↦
    let ⟨L, t, ht, hLt⟩ := (hh.contDiffAt (hU.mem_nhds (hKU hx))).exists_lipschitzOnWith
    ⟨L, t, nhdsWithin_le_nhds ht, hLt⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact hK
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hh.continuousOn.mono hKU)
  exact ⟨_, (hL.holderOnWith_of_norm_le (M := M.toNNReal)
    (fun x hx ↦ (hM x hx).trans (Real.le_coe_toNNReal M)) hα₁).congr hEq.symm⟩

private lemma harmonicClosureC1Holder_extend_shell {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (_hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {R₀ R : ℝ} (hR₀ : 0 < R₀) (hRR₀ : R₀ + 1 ≤ R) (hcl₀ : closure Ω ⊆ ball 0 R₀)
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (uShell : HarmonicClosureC1Holder α (ball 0 R₀ \ closure Ω))
    (hu_harm : InnerProductSpace.HarmonicOnNhd u (closure Ω)ᶜ)
    (hu_eq : ∀ (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ ball 0 R₀ \ closure Ω),
      uShell ⟨x, subset_closure hx⟩ = u x) :
    ∃ uR : HarmonicClosureC1Holder α (ball 0 R \ closure Ω),
      (∀ (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ ball 0 R \ closure Ω),
        uR ⟨x, subset_closure hx⟩ = u x) ∧
      (∀ (z : frontier Ω), uR ⟨z.val, frontier_subset_closure_sdiff_closure hΩ
        (hcl₀.trans (ball_subset_ball (by linarith))) z.property⟩ =
        uShell ⟨z.val, frontier_subset_closure_sdiff_closure hΩ hcl₀ z.property⟩) ∧
      (∀ (z : frontier Ω), uR.gradHolder ⟨z.val, frontier_subset_closure_sdiff_closure hΩ
        (hcl₀.trans (ball_subset_ball (by linarith))) z.property⟩ =
        uShell.gradHolder ⟨z.val, frontier_subset_closure_sdiff_closure hΩ hcl₀ z.property⟩) ∧
      (∀ (z : frontier (ball (0 : EuclideanSpace ℝ (Fin n)) R)),
        ∃ hz : z.val ∈ closure (ball 0 R \ closure Ω),
          uR ⟨z.val, hz⟩ = u z.val ∧ uR.gradHolder ⟨z.val, hz⟩ = fderiv ℝ u z.val) := by
  classical
  have hΩc1 := isC1Domain_of_isBoundedCkHolderDomain hΩ
  have hn₀ : 0 < n := by omega
  have hR : 0 < R := by linarith
  have hclR : closure Ω ⊆ ball 0 R := hcl₀.trans (ball_subset_ball (by linarith))
  let Ω₀ := ball (0 : EuclideanSpace ℝ (Fin n)) R₀ \ closure Ω
  let ΩR := ball (0 : EuclideanSpace ℝ (Fin n)) R \ closure Ω
  have hcl_Ω₀ : closure Ω₀ = closedBall 0 R₀ \ Ω := by
    simpa [Ω₀, closure_ball (0 : EuclideanSpace ℝ (Fin n)) hR₀.ne'] using
      closure_sdiff_closure_of_isC1Domain (isC1Domain_ball hn₀ 0 hR₀) hΩc1 hcl₀
  have hcl_ΩR : closure ΩR = closedBall 0 R \ Ω := by
    simpa [ΩR, closure_ball (0 : EuclideanSpace ℝ (Fin n)) hR.ne'] using
      closure_sdiff_closure_of_isC1Domain (isC1Domain_ball hn₀ 0 hR) hΩc1 hclR
  obtain ⟨a₁, b₂, _, hab, hb₂R₀, hcl_a₁⟩ := exists_ball_closure_subset_ball hΩ hcl₀
  have hΩ₀_open : IsOpen Ω₀ := isOpen_ball.sdiff isClosed_closure
  have hΩR_open : IsOpen ΩR := isOpen_ball.sdiff isClosed_closure
  have hbd_vg := shell_agree_near_sphere hΩ hR₀ hb₂R₀ (by linarith) hcl₀ hcl_a₁ hab u
    uShell hu_harm hu_eq
  let f (x : EuclideanSpace ℝ (Fin n)) := if hx : x ∈ closure Ω₀ then uShell ⟨x, hx⟩ else u x
  let g (x : EuclideanSpace ℝ (Fin n)) :=
    if hx : x ∈ closure Ω₀ then uShell.gradHolder ⟨x, hx⟩ else fderiv ℝ u x
  have hf_mem (x) (hx : x ∈ closure Ω₀) : f x = uShell ⟨x, hx⟩ := by simp [f, hx]
  have hf_not (x) (hx : x ∉ closure Ω₀) : f x = u x := by simp [f, hx]
  have hg_mem (x) (hx : x ∈ closure Ω₀) : g x = uShell.gradHolder ⟨x, hx⟩ := by simp [g, hx]
  have hg_not (x) (hx : x ∉ closure Ω₀) : g x = fderiv ℝ u x := by simp [g, hx]
  let K₁ : Set (EuclideanSpace ℝ (Fin n)) := closure Ω₀
  let K₂ : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 R \ ball 0 b₂
  have hK2_sub : K₂ ⊆ (closure Ω)ᶜ := fun _ hx hcl ↦
    hx.2 (ball_subset_ball (by linarith) (hcl_a₁ hcl))
  have hK2_val : EqOn f u K₂ := fun x hx ↦ if hx₀ : x ∈ closure Ω₀ then
    (hf_mem x hx₀).trans (hbd_vg x ⟨(hcl_Ω₀ ▸ hx₀).1, hx.2⟩).2.2.1 else hf_not x hx₀
  have hK2_grad : EqOn g (fderiv ℝ u) K₂ := fun x hx ↦ if hx₀ : x ∈ closure Ω₀ then
    (hg_mem x hx₀).trans (hbd_vg x ⟨(hcl_Ω₀ ▸ hx₀).1, hx.2⟩).2.2.2 else hg_not x hx₀
  have hcov : closure ΩR ⊆ K₁ ∪ K₂ := fun x hx ↦ by
    rw [hcl_ΩR] at hx; by_cases hnorm : ‖x‖ ≤ R₀
    · exact Or.inl (show x ∈ closure Ω₀ by
        rw [hcl_Ω₀]; exact ⟨mem_closedBall_zero_iff.mpr hnorm, hx.2⟩)
    · exact Or.inr ⟨hx.1, fun hb ↦ by rw [mem_ball_zero_iff] at hb; linarith⟩
  have hgap : ∀ x ∈ closure ΩR, ∀ y ∈ closure ΩR, dist x y < R₀ - b₂ →
      (x ∈ K₁ ∧ y ∈ K₁) ∨ (x ∈ K₂ ∧ y ∈ K₂) := fun x hx y hy hxy ↦ by
    rw [hcl_ΩR] at hx hy
    have hside {a b} (ha : a ∈ closedBall 0 R \ Ω) (hb : b ∈ closedBall 0 R \ Ω) (ha1 : a ∉ K₁)
        (hab : dist a b < R₀ - b₂) : a ∈ K₂ ∧ b ∈ K₂ := by
      have : R₀ < ‖a‖ := by_contra fun hle ↦ ha1 (show a ∈ closure Ω₀ by
        rw [hcl_Ω₀]; exact ⟨mem_closedBall_zero_iff.mpr (not_lt.mp hle), ha.2⟩)
      have : ‖a‖ - ‖b‖ ≤ dist a b := by simpa [dist_eq_norm] using norm_sub_norm_le a b
      exact ⟨⟨ha.1, fun h ↦ by rw [mem_ball_zero_iff] at h; linarith⟩,
        ⟨hb.1, fun h ↦ by rw [mem_ball_zero_iff] at h; linarith⟩⟩
    by_cases hx1 : x ∈ K₁
    · exact (em (y ∈ K₁)).elim (fun hy1 ↦ Or.inl ⟨hx1, hy1⟩)
        (fun hy1 ↦ Or.inr (hside hy hx hy1 (dist_comm x y ▸ hxy)).symm)
    · exact Or.inr (hside hx hy hx1 hxy)
  have hcl_comp : IsCompact (closure ΩR) :=
    (isCompact_closedBall _ R).of_isClosed_subset isClosed_closure (hcl_ΩR ▸ sdiff_subset)
  have hK1_comp : IsCompact K₁ := (isCompact_closedBall _ R₀).of_isClosed_subset isClosed_closure
    (by change closure Ω₀ ⊆ closedBall 0 R₀; rw [hcl_Ω₀]; exact sdiff_subset)
  have hK2_comp : IsCompact K₂ := (isCompact_closedBall _ R).diff isOpen_ball
  obtain ⟨_, hCf2⟩ := holderOnWith_of_contDiffOn hα₁.le isClosed_closure.isOpen_compl hK2_comp
    hK2_sub (hu_harm.contDiffOn.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) hK2_val
  obtain ⟨_, hCg2⟩ := holderOnWith_of_contDiffOn hα₁.le isClosed_closure.isOpen_compl hK2_comp
    hK2_sub (hu_harm.contDiffOn.fderiv_of_isOpen isClosed_closure.isOpen_compl
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)) hK2_grad
  have hδ : (0 : ℝ≥0) < ⟨R₀ - b₂, sub_nonneg.mpr hb₂R₀.le⟩ :=
    NNReal.coe_pos.mp (sub_pos.mpr hb₂R₀)
  obtain ⟨valH, hvalH⟩ := holderSpace_glue_of_annulus hα₀ hcl_comp hK1_comp hK2_comp hcov hδ hgap f
    (HolderOnWith.of_dist_le fun x hx y hy ↦ by
      rw [hf_mem x hx, hf_mem y hy]
      simpa only [ClosureC1Holder.valHolder_apply, HarmonicClosureC1Holder.toClosureC1Holder_apply,
        Subtype.dist_eq] using uShell.toClosureC1Holder.valHolder.holderWith_nnnorm.dist_le
          (⟨x, hx⟩ : closure Ω₀) ⟨y, hy⟩) hCf2
  obtain ⟨gradH, hgradH⟩ :=
    holderSpace_glue_of_annulus hα₀ hcl_comp hK1_comp hK2_comp hcov hδ hgap g
    (HolderOnWith.of_dist_le fun x hx y hy ↦ by
      rw [hg_mem x hx, hg_mem y hy]; simpa only [Subtype.dist_eq] using
        uShell.gradHolder.holderWith_nnnorm.dist_le (⟨x, hx⟩ : closure Ω₀) ⟨y, hy⟩) hCg2
  have hf_ΩR (x) (hx : x ∈ ΩR) : f x = u x ∧ g x = fderiv ℝ u x := by
    by_cases hx₀ : x ∈ closure Ω₀
    · rw [hcl_Ω₀] at hx₀; by_cases hx_lt : ‖x‖ < R₀
      · have hx_in : x ∈ Ω₀ := ⟨mem_ball_zero_iff.mpr hx_lt, hx.2⟩
        rw [hg_mem x (subset_closure hx_in), HarmonicClosureC1Holder.gradHolder_eq]
        exact ⟨(hf_mem x (subset_closure hx_in)).trans (hu_eq x hx_in),
          (uShell.toClosureC1Holder.hasFDerivAt_interior hΩ₀_open hx_in
            fun y hy ↦ (hu_eq y hy).symm).fderiv.symm⟩
      · have hres := hbd_vg x
          ⟨hx₀.1, fun hb ↦ by rw [mem_ball_zero_iff] at hb; linarith [not_lt.mp hx_lt]⟩
        exact ⟨(hf_mem x hres.1).trans hres.2.2.1, (hg_mem x hres.1).trans hres.2.2.2⟩
    · exact ⟨hf_not x hx₀, hg_not x hx₀⟩
  let uC1 : ClosureC1Holder α ΩR ℝ := ClosureC1Holder.mkOfHolder f valH gradH hvalH (fun x hx ↦ by
    rw [hΩR_open.interior_eq] at hx; rw [hgradH, (hf_ΩR x hx).2]
    exact (((hu_harm.contDiffOn.contDiffAt (isClosed_closure.isOpen_compl.mem_nhds hx.2)).of_le
      (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt
      (by norm_num)).hasFDerivAt.congr_of_eventuallyEq
      (eventually_of_mem (hΩR_open.mem_nhds hx) fun y hy ↦ (hf_ΩR y hy).1))
    fun z hz ↦ by rw [hΩR_open.interior_eq] at hz; exact absurd z.property hz
  let uR := HarmonicClosureC1Holder.mkOfHarmonic uC1 (by
    rw [hΩR_open.interior_eq]
    refine fun x hx ↦ (InnerProductSpace.harmonicAt_congr_nhds
      (eventually_of_mem (hΩR_open.mem_nhds hx) fun y hy ↦ ?_)).mpr (hu_harm x hx.2)
    rw [ClosureC1Holder.extZero_of_mem _ (subset_closure hy), ← ClosureC1Holder.valHolder_apply,
      ClosureC1Holder.valHolder_mkOfHolder, hvalH]; exact (hf_ΩR y hy).1)
  have huR_val (z : closure ΩR) : uR z = f z.val := by
      rw [HarmonicClosureC1Holder.mkOfHarmonic_apply,
    ← ClosureC1Holder.valHolder_apply, ClosureC1Holder.valHolder_mkOfHolder, hvalH]
  have huR_grad (z : closure ΩR) : uR.gradHolder z = g z.val := by rw [
    HarmonicClosureC1Holder.gradHolder_mkOfHarmonic, ClosureC1Holder.gradHolder_mkOfHolder, hgradH]
  refine ⟨uR, fun x hx ↦ (huR_val ⟨x, subset_closure hx⟩).trans (hf_ΩR x hx).1,
    fun z ↦ (huR_val _).trans (hf_mem z.val
        (frontier_subset_closure_sdiff_closure hΩ hcl₀ z.property)),
    fun z ↦ (huR_grad _).trans (hg_mem z.val
        (frontier_subset_closure_sdiff_closure hΩ hcl₀ z.property)),
    fun z ↦ ?_⟩
  let p := z.val; have hp : p ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin n)) R) := z.property
  rw [frontier_ball (0 : EuclideanSpace ℝ (Fin n)) hR.ne', mem_sphere_zero_iff_norm] at hp
  have hp_cl : p ∈ closure ΩR := hcl_ΩR ▸ ⟨mem_closedBall_zero_iff.mpr hp.le,
    fun h ↦ by linarith [mem_ball_zero_iff.mp (hcl₀ (subset_closure h))]⟩
  have hp_not : p ∉ closure Ω₀ := fun h ↦ by
    rw [hcl_Ω₀] at h; linarith [mem_closedBall_zero_iff.mp h.1]
  exact ⟨hp_cl, (huR_val ⟨p, hp_cl⟩).trans (hf_not p hp_not),
    (huR_grad ⟨p, hp_cl⟩).trans (hg_not p hp_not)⟩

private lemma euclideanSurfaceMeasure_ball_eq_rpow {n : ℕ} {R : ℝ} (hR : 0 < R) :
    (euclideanSurfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin n)) R) univ).toReal =
      R ^ (n - 1) *
        (euclideanSurfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin n)) 1) univ).toReal := by
  rw [← show R • ball (0 : EuclideanSpace ℝ (Fin n)) 1 = ball 0 R from
      by rw [smul_ball hR.ne', smul_zero, Real.norm_of_nonneg hR.le, mul_one],
    euclideanSurfaceMeasure_smul hR]
  simp only [smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hR.le _)]
  rw [Measure.map_apply (measurable_const_smul R) MeasurableSet.univ, preimage_univ]

private lemma integrable_doubleLayerKernel_mul_any {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {g : frontier Ω → ℝ} (hg : Continuous g)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x - y)
      (c1OutwardNormal (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω y) *
        extFrontierFun Ω g y) (euclideanSurfaceMeasure Ω) := by
  have hΩc1 := isC1Domain_of_isBoundedCkHolderDomain hΩ
  have : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp hΩc1.isCompact_frontier
  let bcf := BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩
  by_cases hxf : x ∈ frontier Ω
  · exact integrable_doubleLayerKernel_mul hn hα₀ hΩ (M := ‖bcf‖)
      (aestronglyMeasurable_extFrontierFun_of_continuous hg) (ae_surface_of_frontier fun y hy ↦ by
        rw [extFrontierFun_of_mem _ hy]; exact bcf.norm_coe_le_norm ⟨y, hy⟩) hxf
  · exact integrable_of_continuousOn_frontier hΩ ((((analyticOnNhd_fderiv_laplaceFundamentalSolution
        n).continuousOn.comp (continuousOn_const.sub continuousOn_id) fun y hy hxy ↦ by
          have hxy0 : x - y = 0 := mem_singleton_iff.mp hxy
          rw [← sub_eq_zero.mp hxy0] at hy; exact hxf hy).clm_apply
        (continuousOn_c1OutwardNormal hΩc1)).mul (continuousOn_extFrontierFun hg))

private lemma integrable_singleLayerKernel_mul_cont {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n)
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {g : frontier Ω → ℝ} (hg : Continuous g)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ laplaceFundamentalSolution n (x - y) * extFrontierFun Ω g y)
      (euclideanSurfaceMeasure Ω) := by
  have : CompactSpace (frontier Ω) :=
    isCompact_iff_compactSpace.mp (isC1Domain_of_isBoundedCkHolderDomain hΩ).isCompact_frontier
  let bcf := BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩
  exact integrable_singleLayerKernel_mul hn hΩ
    (aestronglyMeasurable_extFrontierFun_of_continuous hg) (M := ‖bcf‖)
    (ae_surface_of_frontier fun y hy ↦ by
      rw [extFrontierFun_of_mem _ hy]; exact bcf.norm_coe_le_norm ⟨y, hy⟩) x

private lemma integral_sdiff_closure_eq_sub {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n) (hΩc1 : IsC1Domain hn Ω)
    {R : ℝ} (hR : 0 < R) (hclR : closure Ω ⊆ ball 0 R)
    (F G_B G_Ω : EuclideanSpace ℝ (Fin n) → ℝ)
    (hB_int : Integrable G_B (euclideanSurfaceMeasure (ball 0 R)))
    (hΩ_int : Integrable G_Ω (euclideanSurfaceMeasure Ω))
    (hB_ae : ∀ y ∈ frontier (ball 0 R), F y = G_B y)
    (hΩ_ae : ∀ y ∈ frontier Ω, F y = -G_Ω y) :
    ∫ y, F y ∂euclideanSurfaceMeasure (ball 0 R \ closure Ω) =
      ∫ y, G_B y ∂euclideanSurfaceMeasure (ball 0 R) -
        ∫ y, G_Ω y ∂euclideanSurfaceMeasure Ω := by
  rw [euclideanSurfaceMeasure_sdiff_closure (isC1Domain_ball hn 0 hR) hΩc1 hclR,
    integral_add_measure (hB_int.congr (ae_surface_of_frontier fun y hy ↦ (hB_ae y hy).symm))
      (hΩ_int.neg.congr (ae_surface_of_frontier fun y hy ↦ (hΩ_ae y hy).symm)),
    integral_congr_ae (ae_surface_of_frontier hB_ae),
    show ∫ y, F y ∂euclideanSurfaceMeasure Ω = -∫ y, G_Ω y ∂euclideanSurfaceMeasure Ω by
      rw [← integral_neg]; exact integral_congr_ae (ae_surface_of_frontier hΩ_ae)]
  ring

private lemma norm_integral_ball_frontier_mul_le {n : ℕ} {α : ℝ≥0} (hn : 1 ≤ n)
    {R a b c d : ℝ} (hR : 0 < R) (hc : 0 ≤ c) (_hd : 0 ≤ d)
    (hBR : IsBoundedCkHolderDomain 1 (α : ℝ) (ball (0 : EuclideanSpace ℝ (Fin n)) R))
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ y ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin n)) R), ‖f y‖ ≤ c * (R / 2) ^ a)
    (hg : ∀ y ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin n)) R), ‖g y‖ ≤ d * R ^ b) :
    ‖∫ y, f y * g y ∂euclideanSurfaceMeasure (ball 0 R)‖ ≤
      ((c * (2 : ℝ) ^ (-a)) * d *
        (euclideanSurfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin n)) 1) univ).toReal) *
        R ^ (a + b + ((n : ℝ) - 1)) := by
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain hBR
  let M := (c * (R / 2) ^ a) * (d * R ^ b)
  have h1 : ‖∫ y, f y * g y ∂euclideanSurfaceMeasure (ball 0 R)‖ ≤ M * (R ^ (n - 1) *
      (euclideanSurfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin n)) 1) univ).toReal) := calc
    _ ≤ ∫ y, ‖f y * g y‖ ∂euclideanSurfaceMeasure (ball 0 R) := norm_integral_le_integral_norm _
    _ ≤ ∫ _, M ∂euclideanSurfaceMeasure (ball 0 R) := integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const _)
        (ae_surface_of_frontier fun y hy ↦ by
          simpa only [norm_mul] using
            mul_le_mul (hf y hy) (hg y hy) (norm_nonneg _) (by positivity))
    _ = M * (R ^ (n - 1) * (euclideanSurfaceMeasure (ball 0 1) univ).toReal) := by
        rw [integral_const, smul_eq_mul, Measure.real_def,
          euclideanSurfaceMeasure_ball_eq_rpow hR, mul_comm]
  refine h1.trans_eq ?_
  have hhalf : (R / 2) ^ a = R ^ a * (2 : ℝ) ^ (-a) := by
    rw [div_eq_mul_inv, Real.mul_rpow hR.le (by positivity), Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num)]
  have hpow : R ^ a * R ^ b * R ^ (n - 1) = R ^ (a + b + ((n : ℝ) - 1)) := by
    rw [← Real.rpow_natCast R (n - 1), Nat.cast_sub hn, Nat.cast_one,
      ← Real.rpow_add hR, ← Real.rpow_add hR]
  dsimp [M]; rw [hhalf, ← hpow]; ring

/-- Exterior Green representation formula for a function `u` harmonic on `(closure Ω)ᶜ`
and harmonic at infinity, agreeing on `ball 0 R₀ \ closure Ω` with
`uShell : HarmonicClosureC1Holder α (ball 0 R₀ \ closure Ω)`. -/
theorem green_representation_exterior_domain {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hcl₀ : closure Ω ⊆ Metric.ball 0 R₀)
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (uShell : HolderPotential.HarmonicClosureC1Holder α (Metric.ball 0 R₀ \ closure Ω))
    (hu_harm : InnerProductSpace.HarmonicOnNhd u (closure Ω)ᶜ)
    (hu_inf : HolderPotential.IsHarmonicAtInfinity u)
    (hu_eq : ∀ (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.ball 0 R₀ \ closure Ω),
      uShell ⟨x, subset_closure hx⟩ = u x)
    (x : EuclideanSpace ℝ (Fin n)) :
    let hn₀ : 0 < n := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn
    let wv :=
      -HolderPotential.doubleLayerPotential hn₀ Ω
          (HolderPotential.extFrontierFun Ω fun z ↦
            uShell ⟨z.val, frontier_subset_closure_sdiff_closure hΩ hcl₀ z.property⟩) x +
        HolderPotential.singleLayerPotential Ω
          (HolderPotential.extFrontierFun Ω fun z ↦
            uShell.gradHolder ⟨z.val, frontier_subset_closure_sdiff_closure hΩ hcl₀ z.property⟩
              (TauCeti.PDE.c1OutwardNormal hn₀ Ω z.val)) x
    (x ∈ (closure Ω)ᶜ → wv = u x) ∧
      (∀ (hx : x ∈ frontier Ω),
        wv = 2⁻¹ * uShell ⟨x, frontier_subset_closure_sdiff_closure hΩ hcl₀ hx⟩) ∧
      (x ∈ Ω → wv = 0) := by
  intro hn₀ wv
  have hΩc1 := isC1Domain_of_isBoundedCkHolderDomain hΩ
  obtain ⟨C₁, R₁, hC₁, _, hdecay_u⟩ := hu_inf.exists_norm_le_rpow
  obtain ⟨C₂, R₂, hC₂, _, hdecay_du⟩ := hu_inf.exists_norm_fderiv_le_rpow
  let φΩ (z : frontier Ω) :=
      uShell ⟨z.val, frontier_subset_closure_sdiff_closure hΩ hcl₀ z.property⟩
  let ψΩ (z : frontier Ω) := uShell.gradHolder
    ⟨z.val, frontier_subset_closure_sdiff_closure hΩ hcl₀ z.property⟩ (c1OutwardNormal hn₀ Ω z.val)
  let C_sph := (euclideanSurfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin n)) 1) univ).toReal
  let c_grad := ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹
  let c_fund := ((|(2 - (n : ℝ)) * unitSphereArea n|))⁻¹
  have hc_grad : 0 ≤ c_grad := inv_nonneg.mpr (by positivity)
  have hc_fund : 0 ≤ c_fund := inv_nonneg.mpr (abs_nonneg _)
  let K := (c_grad * (2 : ℝ) ^ ((n : ℝ) - 1)) * C₁ * C_sph +
    (c_fund * (2 : ℝ) ^ ((n : ℝ) - 2)) * C₂ * C_sph
  have hK : 0 ≤ K := by have : 0 ≤ C_sph := ENNReal.toReal_nonneg; positivity
  have hφ_cont : Continuous φΩ := uShell.toClosureC1Holder.valHolder.continuous.comp
    (Continuous.subtype_mk continuous_subtypeVal _)
  have hψ_Ω_cont : Continuous ψΩ :=
    (uShell.gradHolder.continuous.comp (Continuous.subtype_mk continuous_subtypeVal _)).clm_apply
      (continuousOn_iff_continuous_domRestrict.mp (continuousOn_c1OutwardNormal hΩc1))
  have happrox : ∀ ε > 0, (x ∈ (closure Ω)ᶜ → ‖wv - u x‖ ≤ ε) ∧
      (∀ (hx : x ∈ frontier Ω), ‖wv - 2⁻¹ * φΩ ⟨x, hx⟩‖ ≤ ε) ∧ (x ∈ Ω → ‖wv - 0‖ ≤ ε) := by
    intro ε hε
    let R := max (max (R₀ + 1) (2 * ‖x‖ + 1)) (max (max R₁ R₂) ((K + 1) / ε))
    have hR_ge_2x : 2 * ‖x‖ + 1 ≤ R := (le_max_right _ _).trans (le_max_left _ _)
    have hR : 0 < R := by linarith [norm_nonneg x]
    have hx_in_ball : x ∈ ball 0 R := mem_ball_zero_iff.mpr (by linarith [norm_nonneg x])
    have hclR : closure Ω ⊆ ball 0 R := hcl₀.trans (ball_subset_ball (by linarith
      [((le_max_left _ _).trans (le_max_left _ _) : R₀ + 1 ≤ R)]))
    have hBR := isBoundedCkHolderDomain_ball (d := n) (k := 1) (by omega) le_rfl hα₀.le hα₁.le hR 0
    have hBRc1 := isC1Domain_ball hn₀ (0 : EuclideanSpace ℝ (Fin n)) hR
    have hΩsh := isBoundedCkHolderDomain_sdiff_closure hBR hΩ hclR
    obtain ⟨uR, huR_int, huR_bdry, huR_grad_bdry, huR_sph⟩ :=
      harmonicClosureC1Holder_extend_shell hn hα₀ hα₁ hΩ hR₀
        ((le_max_left _ _).trans (le_max_left _ _)) hcl₀ u uShell hu_harm hu_eq
    have hGR := green_representation_ckHolder hn hα₀ hα₁ hΩsh uR x
    let ΩR := ball (0 : EuclideanSpace ℝ (Fin n)) R \ closure Ω
    let φR (z : frontier ΩR) := (HarmonicClosureC1Holder.boundaryTraceCLM hΩsh uR) z
    let ψR (z : frontier ΩR) := (HarmonicClosureC1Holder.normalDerivCLM hΩsh uR) z
    let uB (z : frontier (ball (0 : EuclideanSpace ℝ (Fin n)) R)) : ℝ := u z.val
    let duB (z : frontier (ball (0 : EuclideanSpace ℝ (Fin n)) R)) : ℝ :=
      fderiv ℝ u z.val (c1OutwardNormal hn₀ (ball 0 R) z.val)
    let dl_R := doubleLayerPotential hn₀ (ball 0 R) (extFrontierFun (ball 0 R) uB) x
    let sl_R := singleLayerPotential (ball 0 R) (extFrontierFun (ball 0 R) duB) x
    let Kdl (A : Set (EuclideanSpace ℝ (Fin n))) (h : frontier A → ℝ) y := fderiv ℝ
      (laplaceFundamentalSolution n) (x - y) (c1OutwardNormal hn₀ A y) * extFrontierFun A h y
    let Ksl (A : Set (EuclideanSpace ℝ (Fin n))) (h : frontier A → ℝ) y :=
      laplaceFundamentalSolution n (x - y) * extFrontierFun A h y
    have hfr := (frontier_sdiff_closure_of_isC1Domain hBRc1 hΩc1 hclR).symm
    have hyR_out {y} (hy : y ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin n)) R)) :
        y ∈ frontier ΩR := hfr ▸ Or.inl hy
    have hyR_in {y} (hy : y ∈ frontier Ω) : y ∈ frontier ΩR := hfr ▸ Or.inr hy
    have hsph_norm {y} (hy : y ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin n)) R)) : ‖y‖ = R := by
      rwa [frontier_ball (0 : EuclideanSpace ℝ (Fin n)) hR.ne', mem_sphere_zero_iff_norm] at hy
    have hsph_not {y} (hy : y ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin n)) R)) :
        y ∉ closure Ω := fun hcl ↦ by linarith [hsph_norm hy, mem_ball_zero_iff.mp (hclR hcl)]
    have hdl_split : doubleLayerPotential hn₀ ΩR (extFrontierFun ΩR φR) x =
        dl_R - doubleLayerPotential hn₀ Ω (extFrontierFun Ω φΩ) x := by
      have hB_cont : ContinuousOn (Kdl (ball 0 R) uB) (frontier (ball 0 R)) :=
        (((analyticOnNhd_fderiv_laplaceFundamentalSolution n).continuousOn.comp
          (continuousOn_const.sub continuousOn_id) fun y hy hxy ↦ by
            have hxy0 : x - y = 0 := mem_singleton_iff.mp hxy; have hny := hsph_norm hy
            rw [← sub_eq_zero.mp hxy0] at hny; linarith [mem_ball_zero_iff.mp hx_in_ball]).clm_apply
          (continuousOn_c1OutwardNormal hBRc1)).mul ((hu_harm.contDiffOn.continuousOn.mono
            fun y hy ↦ hsph_not hy).congr fun _ hy ↦ extFrontierFun_of_mem _ hy)
      dsimp only [dl_R]; simp only [doubleLayerPotential_def]
      linarith [integral_sdiff_closure_eq_sub hn₀ hΩc1 hR hclR (Kdl ΩR φR) (Kdl (ball 0 R) uB)
        (Kdl Ω φΩ) (integrable_of_continuousOn_frontier hBR hB_cont)
        (integrable_doubleLayerKernel_mul_any hn hα₀ hΩ hφ_cont x) (fun y hy ↦ by
          simp only [Kdl, φR, HarmonicClosureC1Holder.boundaryTraceCLM_apply]
          rw [extFrontierFun_of_mem _ (hyR_out hy), extFrontierFun_of_mem _ hy,
            c1OutwardNormal_sdiff_closure_outer hBRc1 hΩc1 hclR hy, (huR_sph ⟨y, hy⟩).2.1])
        (fun y hy ↦ by
          simp only [Kdl, φR, HarmonicClosureC1Holder.boundaryTraceCLM_apply]
          rw [extFrontierFun_of_mem _ (hyR_in hy), extFrontierFun_of_mem _ hy,
            c1OutwardNormal_sdiff_closure_inner hBRc1 hΩc1 hclR hy, map_neg, neg_mul,
            huR_bdry ⟨y, hy⟩])]
    have hsl_split : singleLayerPotential ΩR (extFrontierFun ΩR ψR) x =
        sl_R - singleLayerPotential Ω (extFrontierFun Ω ψΩ) x := by
      have hψ_B_cont : Continuous duB := (continuousOn_iff_continuous_domRestrict.mp
        ((hu_harm.contDiffOn.continuousOn_fderiv_of_isOpen isClosed_closure.isOpen_compl
          (by norm_num)).mono fun y hy ↦ hsph_not hy)).clm_apply
        (continuousOn_iff_continuous_domRestrict.mp (continuousOn_c1OutwardNormal hBRc1))
      dsimp only [sl_R]; simp only [singleLayerPotential_def]
      exact integral_sdiff_closure_eq_sub hn₀ hΩc1 hR hclR (Ksl ΩR ψR) (Ksl (ball 0 R) duB)
        (Ksl Ω ψΩ) (integrable_singleLayerKernel_mul_cont hn hBR hψ_B_cont x)
        (integrable_singleLayerKernel_mul_cont hn hΩ hψ_Ω_cont x) (fun y hy ↦ by
          simp only [Ksl, ψR, HarmonicClosureC1Holder.normalDerivCLM_apply]
          rw [extFrontierFun_of_mem _ (hyR_out hy), extFrontierFun_of_mem _ hy,
            c1OutwardNormal_sdiff_closure_outer hBRc1 hΩc1 hclR hy, (huR_sph ⟨y, hy⟩).2.2])
        (fun y hy ↦ by
          simp only [Ksl, ψR, HarmonicClosureC1Holder.normalDerivCLM_apply]
          rw [extFrontierFun_of_mem _ (hyR_in hy), extFrontierFun_of_mem _ hy,
            c1OutwardNormal_sdiff_closure_inner hBRc1 hΩc1 hclR hy, map_neg,
            huR_grad_bdry ⟨y, hy⟩, mul_neg])
    have hxy_ge {y} (hy : y ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin n)) R)) :
        R / 2 ≤ ‖x - y‖ := by
      have := hsph_norm hy; have hsub := norm_sub_norm_le y x; rw [norm_sub_rev] at hsub; linarith
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hdl_R_bound : ‖dl_R‖ ≤ (c_grad * (2 : ℝ) ^ ((n : ℝ) - 1) * C₁ * C_sph) *
        R ^ (2 - (n : ℝ)) := by
      dsimp only [dl_R]; rw [doubleLayerPotential_def, norm_neg]
      simpa [C_sph, show (1 - (n : ℝ)) + (2 - (n : ℝ)) + ((n : ℝ) - 1) = 2 - (n : ℝ) by ring,
        show -(1 - (n : ℝ)) = (n : ℝ) - 1 by ring] using
        norm_integral_ball_frontier_mul_le (by omega) hR hc_grad hC₁ hBR (a := 1 - (n : ℝ))
          (b := 2 - (n : ℝ)) (f := fun y ↦
            fderiv ℝ (laplaceFundamentalSolution n) (x - y) (c1OutwardNormal hn₀ (ball 0 R) y))
          (g := extFrontierFun (ball 0 R) uB) (fun y hy ↦ by
            have hge := hxy_ge hy
            have hne : x - y ≠ 0 := fun h ↦ by rw [h, norm_zero] at hge; linarith
            refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
            rw [norm_c1OutwardNormal hBRc1 hy, mul_one,
              norm_fderiv_laplaceFundamentalSolution (by omega) hne]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (by linarith) hge (by linarith)) hc_grad)
          (fun y hy ↦ by
            have hR₁ : R₁ ≤ R :=
              ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
            rw [extFrontierFun_of_mem _ hy]
            simpa [hsph_norm hy] using hdecay_u y (by linarith [hsph_norm hy]))
    have hsl_R_bound : ‖sl_R‖ ≤ (c_fund * (2 : ℝ) ^ ((n : ℝ) - 2) * C₂ * C_sph) *
        R ^ (2 - (n : ℝ)) := by
      dsimp only [sl_R]; rw [singleLayerPotential_def]
      simpa [C_sph, show (2 - (n : ℝ)) + (1 - (n : ℝ)) + ((n : ℝ) - 1) = 2 - (n : ℝ) by ring,
        show -(2 - (n : ℝ)) = (n : ℝ) - 2 by ring] using
        norm_integral_ball_frontier_mul_le (by omega) hR hc_fund hC₂ hBR (a := 2 - (n : ℝ))
          (b := 1 - (n : ℝ)) (f := fun y ↦ laplaceFundamentalSolution n (x - y))
          (g := extFrontierFun (ball 0 R) duB) (fun y hy ↦ by
            rw [laplaceFundamentalSolution_eq_rpow_div, Real.norm_eq_abs, abs_div, div_eq_mul_inv,
              abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_comm]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (by linarith) (hxy_ge hy) (by linarith)) hc_fund)
          (fun y hy ↦ by
            have hR₂ : R₂ ≤ R :=
              ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
            rw [extFrontierFun_of_mem _ hy]; refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
            rw [norm_c1OutwardNormal hBRc1 hy, mul_one]
            simpa [hsph_norm hy] using hdecay_du y (by linarith [hsph_norm hy]))
    have hrem_le : ‖dl_R - sl_R‖ ≤ ε := calc
      _ ≤ ‖dl_R‖ + ‖sl_R‖ := norm_sub_le _ _
      _ ≤ K * R ^ (2 - (n : ℝ)) := by
        dsimp [K]; rw [add_mul]; exact add_le_add hdl_R_bound hsl_R_bound
      _ ≤ K * R⁻¹ := mul_le_mul_of_nonneg_left (by
          rw [← Real.rpow_neg_one R]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) (by linarith)) hK
      _ ≤ (K + 1) / R := by
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hR.le)
      _ ≤ ε := (div_le_iff₀ hR).mpr (by
          have := (div_le_iff₀ hε).mp
            ((le_max_right _ _).trans (le_max_right _ _) : (K + 1) / ε ≤ R); linarith)
    have hwv_diff : doubleLayerPotential hn₀ ΩR (extFrontierFun ΩR φR) x -
        singleLayerPotential ΩR (extFrontierFun ΩR ψR) x = (dl_R - sl_R) + wv := by
      rw [hdl_split, hsl_split]; dsimp [wv]; ring
    refine ⟨fun hx_ext ↦ ?_, fun hx_f ↦ ?_, fun hx_Ω ↦ ?_⟩
    · have h1 := hGR.1 ⟨hx_in_ball, hx_ext⟩; rw [hwv_diff, huR_int x ⟨hx_in_ball, hx_ext⟩] at h1
      rwa [show wv - u x = -(dl_R - sl_R) by linarith, norm_neg]
    · have h1 := hGR.2.1 (hyR_in hx_f); rw [hwv_diff, huR_bdry ⟨x, hx_f⟩] at h1
      rwa [show wv - 2⁻¹ * φΩ ⟨x, hx_f⟩ = -(dl_R - sl_R) by linarith, norm_neg]
    · have hcl_eq : closure ΩR = closedBall 0 R \ Ω := by
        simpa [ΩR, closure_ball (0 : EuclideanSpace ℝ (Fin n)) hR.ne'] using
          closure_sdiff_closure_of_isC1Domain hBRc1 hΩc1 hclR
      have h1 := hGR.2.2 fun hcl ↦ (hcl_eq ▸ hcl).2 hx_Ω
      rw [hwv_diff] at h1; rwa [show wv - 0 = -(dl_R - sl_R) by linarith, norm_neg]
  have hle {a b : ℝ} (h : ∀ ε > 0, ‖a - b‖ ≤ ε) : a = b := sub_eq_zero.mp
    (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ by simpa using h ε hε))
  exact ⟨fun hx ↦ hle fun ε hε ↦ (happrox ε hε).1 hx,
    fun hx ↦ hle fun ε hε ↦ (happrox ε hε).2.1 hx, fun hx ↦ hle fun ε hε ↦ (happrox ε hε).2.2 hx⟩

/-! ### Non-Vacuity Witness on the Unit Ball in `ℝ³` -/

example :
    let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1
    let α : ℝ≥0 := ⟨2⁻¹, by norm_num⟩
    let u := HolderPotential.laplaceFundamentalSolution 3
    let Sh := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2 \ closure B
    let p_ext : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (3 / 2 : ℝ)
    let p_bdry : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
    ∃ (hB : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) B)
      (hcl : closure B ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2)
      (uShell : HolderPotential.HarmonicClosureC1Holder α Sh),
      u p_ext ≠ 0 ∧
      (∀ (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ Sh), uShell ⟨x, subset_closure hx⟩ = u x) ∧
      (let wv (x : EuclideanSpace ℝ (Fin 3)) :=
        -HolderPotential.doubleLayerPotential (by norm_num : 0 < 3) B
            (HolderPotential.extFrontierFun B fun z ↦
              uShell ⟨z.val, frontier_subset_closure_sdiff_closure hB hcl z.property⟩) x +
          HolderPotential.singleLayerPotential B
            (HolderPotential.extFrontierFun B fun z ↦
              uShell.gradHolder ⟨z.val, frontier_subset_closure_sdiff_closure hB hcl z.property⟩
                (TauCeti.PDE.c1OutwardNormal (by norm_num : 0 < 3) B z.val)) x
      wv p_ext = u p_ext ∧
        (∃ hx : p_bdry ∈ frontier B,
          wv p_bdry = 2⁻¹ * uShell ⟨p_bdry, frontier_subset_closure_sdiff_closure hB hcl hx⟩) ∧
        wv 0 = 0) := by
  intro B α u Sh p_ext p_bdry
  have hα₀ : 0 < (α : ℝ) := by change (0 : ℝ) < 2⁻¹; norm_num
  have hα₁ : (α : ℝ) < 1 := by change (2⁻¹ : ℝ) < 1; norm_num
  have hB : IsBoundedCkHolderDomain 1 (α : ℝ) B :=
    isBoundedCkHolderDomain_ball (by norm_num) le_rfl hα₀.le hα₁.le one_pos 0
  have hcl : closure B ⊆ ball (0 : EuclideanSpace ℝ (Fin 3)) 2 := by
    rw [closure_ball _ one_ne_zero]; exact closedBall_subset_ball one_lt_two
  have hBc1 := isC1Domain_of_isBoundedCkHolderDomain hB
  have hcl_Sh : closure Sh = closedBall 0 2 \ B := by
    simpa [Sh, closure_ball (0 : EuclideanSpace ℝ (Fin 3)) two_ne_zero] using
      closure_sdiff_closure_of_isC1Domain (isC1Domain_ball (by norm_num) 0 two_pos) hBc1 hcl
  have hSh_open : IsOpen Sh := isOpen_ball.sdiff isClosed_closure
  have hSh_comp : IsCompact (closure Sh) :=
    (isCompact_closedBall _ 2).of_isClosed_subset isClosed_closure (hcl_Sh ▸ sdiff_subset)
  have hSh_ne : closure Sh ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := fun x hx h0 ↦ by
    rw [hcl_Sh] at hx; exact hx.2 (by rw [mem_singleton_iff.mp h0]; exact mem_ball_self one_pos)
  have hu_cd2 : ContDiffOn ℝ 2 u ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := by
    intro x hx
    exact (((analyticOnNhd_laplaceFundamentalSolution 3 x hx).contDiffAt).of_le
      le_top).contDiffWithinAt
  obtain ⟨_, hCv⟩ := holderOnWith_of_contDiffOn hα₁.le isOpen_compl_singleton hSh_comp hSh_ne
    (hu_cd2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) (fun _ _ ↦ rfl)
  obtain ⟨_, hCg⟩ := holderOnWith_of_contDiffOn hα₁.le isOpen_compl_singleton hSh_comp hSh_ne
    (hu_cd2.fderiv_of_isOpen isOpen_compl_singleton (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
    (fun _ _ ↦ rfl)
  obtain ⟨valH, hvalH⟩ := holderSpace_of_holderOnWith hSh_comp hα₀ u hCv
  obtain ⟨gradH, hgradH⟩ := holderSpace_of_holderOnWith hSh_comp hα₀ (fderiv ℝ u) hCg
  let uC1 : ClosureC1Holder α Sh ℝ := ClosureC1Holder.mkOfHolder u valH gradH hvalH
    (fun x hx ↦ by
      rw [hSh_open.interior_eq] at hx; rw [hgradH]
      exact (((hu_cd2.contDiffAt (isOpen_compl_singleton.mem_nhds
        (hSh_ne (subset_closure hx)))).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt
        (by norm_num)).hasFDerivAt)
    (fun z hz ↦ by rw [hSh_open.interior_eq] at hz; exact absurd z.property hz)
  have hu_harm : InnerProductSpace.HarmonicOnNhd u (closure B)ᶜ := fun x hx ↦
    harmonicAt_laplaceFundamentalSolution 3 fun h0 ↦
      hx (subset_closure (by rw [h0]; exact mem_ball_self one_pos))
  let uShell : HarmonicClosureC1Holder α Sh := HarmonicClosureC1Holder.mkOfHarmonic uC1 (by
    rw [hSh_open.interior_eq]
    refine fun x hx ↦ (InnerProductSpace.harmonicAt_congr_nhds
      (eventually_of_mem (hSh_open.mem_nhds hx) fun y hy ↦ ?_)).mpr (hu_harm x hx.2)
    rw [ClosureC1Holder.extZero_of_mem _ (subset_closure hy), ← ClosureC1Holder.valHolder_apply,
      ClosureC1Holder.valHolder_mkOfHolder, hvalH])
  have hu_eq : ∀ (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ Sh),
      uShell ⟨x, subset_closure hx⟩ = u x := fun x hx ↦ by
    dsimp only [uShell]
    rw [HarmonicClosureC1Holder.mkOfHarmonic_apply, ← ClosureC1Holder.valHolder_apply,
      ClosureC1Holder.valHolder_mkOfHolder, hvalH]
  have hp_ext_norm : ‖p_ext‖ = 3 / 2 := by simp [p_ext, PiLp.norm_single]
  have hp_ext_mem : p_ext ∈ (closure B)ᶜ := by
    rw [closure_ball _ one_ne_zero, mem_compl_iff, mem_closedBall_zero_iff, hp_ext_norm]; norm_num
  have hu_ne : u p_ext ≠ 0 := by
    dsimp only [u]; rw [laplaceFundamentalSolution_three, hp_ext_norm]
    have : 0 < (4 * Real.pi * (3 / 2))⁻¹ := by positivity
    linarith
  have hp_bdry_mem : p_bdry ∈ frontier B := by
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero, mem_sphere_zero_iff_norm]
    simp [p_bdry, PiLp.norm_single]
  have hrep_ext := green_representation_exterior_domain (le_refl 3) hα₀ hα₁ hB two_pos hcl u
    uShell hu_harm (isHarmonicAtInfinity_laplaceFundamentalSolution 3) hu_eq p_ext
  have hrep_bdry := green_representation_exterior_domain (le_refl 3) hα₀ hα₁ hB two_pos hcl u
    uShell hu_harm (isHarmonicAtInfinity_laplaceFundamentalSolution 3) hu_eq p_bdry
  have hrep_int := green_representation_exterior_domain (le_refl 3) hα₀ hα₁ hB two_pos hcl u
    uShell hu_harm (isHarmonicAtInfinity_laplaceFundamentalSolution 3) hu_eq 0
  exact ⟨hB, hcl, uShell, hu_ne, hu_eq, hrep_ext.1 hp_ext_mem,
    ⟨hp_bdry_mem, hrep_bdry.2.1 hp_bdry_mem⟩, hrep_int.2.2 (mem_ball_self one_pos)⟩

end PaperLib.Analysis.PDE.SchauderLayerFoundation

end
