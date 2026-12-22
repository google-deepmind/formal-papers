/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.HarmonicLayerPotential.Defs
public import PaperLib.Analysis.PDE.SchauderLayerFoundation.SingleLayerLimit
public import PaperLib.Analysis.Holder.DomainOperations
import PaperLib.Analysis.Holder.ClosureC1Holder
import PaperLib.Analysis.Holder.HarmonicC1Holder
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartGeometry
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartSurfaceIntegration
import PaperLib.Analysis.PDE.SchauderLayerFoundation.SingleLayerKernel
import PaperLib.Analysis.PDE.SchauderLayerFoundation.WeaklySingularKernels

/-!
# Schauder Regularity and Normal-Derivative Jump Relations for the Single-Layer Potential

Interior and exterior-shell `C^{1,α}` Schauder regularity, boundary gradient limits, and
normal-derivative jump identities on bounded `C^{1,α}` domains `Ω ⊆ ℝⁿ` (`n ≥ 3`, `0 < α < 1`),
proved strictly under standard Lean axioms.

## Main results

* `PaperLib.Analysis.PDE.SchauderLayerFoundation.singleLayerPotential_interior_schauder`:
  interior `C^{1,α}`
  Schauder regularity of `v_Ω[μ]` into `HarmonicClosureC1Holder α Ω`.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.singleLayerPotential_exteriorShell_schauder`:
  exterior-shell
  `C^{1,α}` Schauder regularity of `v_Ω[μ]` on `Metric.ball 0 R \ closure Ω`.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.gradHolder_of_eq_singleLayerPotential_mem`,
  `PaperLib.Analysis.PDE.SchauderLayerFoundation.gradHolder_of_eq_singleLayerPotential_interior`,
  `PaperLib.Analysis.PDE.SchauderLayerFoundation.gradHolder_of_eq_singleLayerPotential_shell`:
  interior and
  boundary gradient-limit identifications for single-layer operators.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.singleLayerPotential_normalDeriv_interior_jump`,
  `PaperLib.Analysis.PDE.SchauderLayerFoundation.singleLayerPotential_normalDeriv_shell_jump`:
  interior and
  exterior-shell normal-derivative jump identities for `v_Ω[μ]`.

## References

* C. Miranda, *Atti Accad. Naz. Lincei Mem.* (8) 7 (1965), 303–336.
* G. B. Folland, *Introduction to Partial Differential Equations*, 2nd ed., 1995, Ch. 3.
* M. Dalla Riva, M. Lanza de Cristoforis, and P. Musolino, *Singularly Perturbed Boundary Value
  Problems*, 2021.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.SchauderLayerFoundation

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open HolderPotential TauCeti.PDE
open TauCeti (HolderSpace)
open scoped BigOperators ContDiff ENNReal NNReal RealInnerProductSpace

private abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev surfM {n : ℕ} (Ω : Set (Rn n)) := euclideanSurfaceMeasure Ω

private abbrev HS {n : ℕ} (α : ℝ≥0) (Ω : Set (Rn n)) := HolderSpace α (frontier Ω) ℝ

private abbrev Ck1 {n : ℕ} (α : ℝ≥0) (Ω : Set (Rn n)) := IsBoundedCkHolderDomain 1 (α : ℝ) Ω

private lemma tri_nrm {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := norm_sub_le_norm_sub_add_norm_sub a b c

section UniformHolderAndClosure

private lemma ae_surf {n : ℕ} {Ω : Set (Rn n)} {P : Rn n → Prop} (hP : ∀ y ∈ frontier Ω, P y) :
    ∀ᵐ y ∂(surfM Ω), P y := ae_surface_of_frontier hP

private lemma ae_ne_surf {n : ℕ} {Ω : Set (Rn n)} (hn : 2 ≤ n) (hΩ : IsBoundedLipschitzDomain Ω)
    (p : Rn n) : ∀ᵐ y ∂(surfM Ω), y ≠ p := by
  rw [ae_iff]; simpa using surfaceMeasure_singleton_eq_zero hn hΩ p

private lemma abs_apply_le {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)} (μ : HS α Ω) (z : frontier Ω) :
    |μ z| ≤ ‖μ‖ := by
  simpa [Real.norm_eq_abs] using HolderSpace.norm_apply_le μ z

private lemma ae_extFrontier_bd {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)} (μ : HS α Ω) :
    AEStronglyMeasurable (extFrontierFun Ω fun w ↦ μ w) (surfM Ω) ∧
      ∀ᵐ y ∂(surfM Ω), |extFrontierFun Ω (fun w ↦ μ w) y| ≤ ‖μ‖ :=
  ⟨aestronglyMeasurable_extFrontierFun_of_continuous μ.continuous, ae_surf fun y hy ↦ by
    rw [extFrontierFun_of_mem _ hy]; exact abs_apply_le μ ⟨y, hy⟩⟩

private lemma exists_closest_frontier {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)} (hΩ : Ck1 α Ω)
    (x : Rn n) : ∃ z₀ : frontier Ω, ∀ y ∈ frontier Ω, ‖x - z₀.val‖ ≤ ‖x - y‖ := by
  have hcpt :=
    hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hne : (frontier Ω).Nonempty := by
    have hp := euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain
      hΩ.isBoundedLipschitzDomain hΩ.nonempty
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; simp [h] at hp
  obtain ⟨z₀, hz₀, hmin⟩ :=
    hcpt.exists_isMinOn hne (continuous_const.dist continuous_id).continuousOn
  exact ⟨⟨z₀, hz₀⟩, fun y hy ↦ by
    have h := hmin hy; change dist x z₀ ≤ dist x y at h; rwa [dist_eq_norm, dist_eq_norm] at h⟩

private def mkHolder {E F : Type*} [MetricSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} (hα₀ : 0 < (α : ℝ)) (f : E → F) {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hsup : ∀ z, ‖f z‖ ≤ M) (hhol : ∀ z₁ z₂, ‖f z₁ - f z₂‖ ≤ K * dist z₁ z₂ ^ (α : ℝ)) :
    { g : HolderSpace α E F // (∀ z, g z = f z) ∧ ‖g‖ ≤ M + K } := by
  let Knn : ℝ≥0 := ⟨K, hK⟩
  have hf : HolderWith Knn α f := fun z₁ z₂ ↦ by
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, show (Knn : ℝ) = K from rfl,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg, ← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal (by simpa only [dist_eq_norm] using hhol z₁ z₂)
  let g := HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup f (hf.continuous hα₀) M hsup)
    (by simpa only [BoundedContinuousFunction.coe_ofNormedAddCommGroup] using hf.memHolder)
  have hg : ∀ z, g z = f z := fun z ↦ by
    dsimp only [g]; rw [HolderSpace.ofBoundedContinuousFunction_apply]
    exact congrFun (BoundedContinuousFunction.coe_ofNormedAddCommGroup f _ M hsup) z
  refine ⟨g, hg, HolderSpace.norm_le_of_norm_le_of_holderWith (M := M) (K := Knn) hM
    (fun z ↦ by rw [hg]; exact hsup z) fun z₁ z₂ ↦ ?_⟩
  rw [hg, hg, edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, show (Knn : ℝ) = K from rfl,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg, ← ENNReal.ofReal_mul hK]
  exact ENNReal.ofReal_le_ofReal (by simpa only [dist_eq_norm] using hhol z₁ z₂)

section
variable {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}

private def slGradFun (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1) (hΩ : Ck1 α Ω)
    (cSide : ℝ) (μ : HS α Ω) (z : Rn n) : Rn n →L[ℝ] ℝ := by
  classical
  exact if hz : z ∈ frontier Ω then singleLayerGradLim hn hα₀ hα₁ hΩ cSide μ ⟨z, hz⟩
    else fderiv ℝ (singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w)) z

private lemma slGradFun_mem (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1) (hΩ : Ck1 α Ω)
    (cSide : ℝ) (μ : HS α Ω) {z : Rn n} (hz : z ∈ frontier Ω) :
    slGradFun hn hα₀ hα₁ hΩ cSide μ z = singleLayerGradLim hn hα₀ hα₁ hΩ cSide μ ⟨z, hz⟩ := by
  dsimp only [slGradFun]; split_ifs; rfl

private lemma slGradFun_notMem (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1) (hΩ : Ck1 α Ω)
    (cSide : ℝ) (μ : HS α Ω) {z : Rn n} (hz : z ∉ frontier Ω) :
    slGradFun hn hα₀ hα₁ hΩ cSide μ z =
      fderiv ℝ (singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w)) z := by
  dsimp only [slGradFun]; split_ifs; rfl

private lemma mem_closure_sdiff_frontier_side {U : Set (Rn n)} (hΩ : Ck1 α Ω) (cSide : ℝ)
    (hU_side : (U ⊆ Ω ∧ cSide = 1) ∨ (U ⊆ (closure Ω)ᶜ ∧ cSide = 0)) :
    (∀ x ∈ U, x ∉ frontier Ω) ∧
      ∀ z ∈ closure U \ frontier Ω, (z ∈ Ω ∧ cSide = 1) ∨ (z ∈ (closure Ω)ᶜ ∧ cSide = 0) := by
  refine ⟨fun x hx hfr ↦ ?_, fun z ⟨hz_cl, hz_fr⟩ ↦ ?_⟩
  · rcases hU_side with ⟨hUΩ, _⟩ | ⟨hUΩ, _⟩
    exacts [(hΩ.isOpen.frontier_eq.symm ▸ hfr).2 (hUΩ hx), hUΩ hx (frontier_subset_closure hfr)]
  · rcases hU_side with ⟨hUΩ, rfl⟩ | ⟨hUΩ, rfl⟩
    · have hc := closure_mono hUΩ hz_cl; rw [closure_eq_interior_union_frontier,
        hΩ.isOpen.interior_eq] at hc; exact Or.inl ⟨hc.resolve_right hz_fr, rfl⟩
    · refine Or.inr ⟨fun hc ↦ hz_fr ?_, rfl⟩
      rw [closure_eq_interior_union_frontier, hΩ.isOpen.interior_eq] at hc
      refine hc.resolve_left fun hzΩ ↦ ?_
      obtain ⟨y, hyΩ, hyU⟩ := _root_.mem_closure_iff.mp hz_cl Ω hΩ.isOpen hzΩ
      exact hUΩ hyU (subset_closure hyΩ)

private lemma slGradFun_tendsto {U : Set (Rn n)} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : Ck1 α Ω) (cSide : ℝ)
    (hU_side : (U ⊆ Ω ∧ cSide = 1) ∨ (U ⊆ (closure Ω)ᶜ ∧ cSide = 0)) (μ : HS α Ω)
    (z : closure U) :
    Tendsto (slGradFun hn hα₀ hα₁ hΩ cSide μ) (𝓝[U] z.val)
      (𝓝 (slGradFun hn hα₀ hα₁ hΩ cSide μ z.val)) := by
  obtain ⟨hU_fr, hsub_cl⟩ := mem_closure_sdiff_frontier_side hΩ cSide hU_side
  by_cases hz : z.val ∈ frontier Ω
  · obtain ⟨C₁, _, hstep1⟩ := exists_norm_fderiv_singleLayerPotential_sub_gradLim_le hn hα₀ hα₁ hΩ
    obtain ⟨C₂, _, hstep2⟩ := exists_norm_singleLayerGradLim_sub_le hn hα₀ hα₁ hΩ
    let K_lim := C₁ + (|cSide| + 1) * C₂ * (2 : ℝ) ^ (α : ℝ)
    rw [slGradFun_mem hn hα₀ hα₁ hΩ cSide μ hz, tendsto_iff_norm_sub_tendsto_zero]
    have hbd : ∀ᶠ x in 𝓝[U] z.val, ‖slGradFun hn hα₀ hα₁ hΩ cSide μ x -
        singleLayerGradLim hn hα₀ hα₁ hΩ cSide μ ⟨z.val, hz⟩‖ ≤
          K_lim * ‖μ‖ * ‖x - z.val‖ ^ (α : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with x hxU
      have hxfr := hU_fr x hxU; rw [slGradFun_notMem hn hα₀ hα₁ hΩ cSide μ hxfr]
      obtain ⟨z_x, hz_x⟩ := exists_closest_frontier hΩ x
      have hzz : ‖z_x.val - z.val‖ ≤ 2 * ‖x - z.val‖ := by
        have := tri_nrm z_x.val x z.val; rw [norm_sub_rev z_x.val x] at this; linarith [hz_x z.val
            hz]
      have hp1 := Real.rpow_le_rpow (norm_nonneg _) (hz_x z.val hz) α.coe_nonneg
      have hp2 := (Real.rpow_le_rpow (norm_nonneg _) hzz α.coe_nonneg).trans_eq
        (Real.mul_rpow two_pos.le (norm_nonneg _))
      exact ((tri_nrm _ (singleLayerGradLim hn hα₀ hα₁ hΩ cSide μ z_x) _).trans (add_le_add
        ((hstep1 cSide μ (hsub_cl x ⟨subset_closure hxU, hxfr⟩) z_x hz_x).trans
          (mul_le_mul_of_nonneg_left hp1 (by positivity))) ((hstep2 cSide μ z_x ⟨z.val, hz⟩).trans
            (mul_le_mul_of_nonneg_left hp2 (by positivity))))).trans_eq
        (by dsimp only [K_lim]; ring)
    have hc : ContinuousAt (fun x : Rn n ↦ K_lim * ‖μ‖ * ‖x - z.val‖ ^ (α : ℝ)) z.val :=
      continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).norm.rpow_const
        (Or.inr hα₀.le))
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd
      (by simpa [Real.zero_rpow hα₀.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds)
  · have hcont :=
      (harmonicOnNhd_singleLayerPotential hn hΩ μ z.val hz).1.continuousAt_fderiv (by norm_num)
    have hev : slGradFun hn hα₀ hα₁ hΩ cSide μ =ᶠ[𝓝 z.val]
        fderiv ℝ (singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w)) :=
      Eventually.mono (isClosed_frontier.isOpen_compl.mem_nhds hz) fun y hy ↦
        slGradFun_notMem hn hα₀ hα₁ hΩ cSide μ hy
    exact (hcont.congr hev.symm).tendsto.mono_left (nhdsWithin_le_nhds (s := U))

private lemma slGradFun_sup_and_holder {U : Set (Rn n)} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : Ck1 α Ω) (hU_bdd : Bornology.IsBounded U) (cSide : ℝ)
    (hU_side : (U ⊆ Ω ∧ cSide = 1) ∨ (U ⊆ (closure Ω)ᶜ ∧ cSide = 0)) :
    ∃ C_g C_U : ℝ, 0 < C_g ∧ 0 < C_U ∧
      (∀ μ (z : closure U), ‖slGradFun hn hα₀ hα₁ hΩ cSide μ z.val‖ ≤ C_g * ‖μ‖) ∧
      (∀ μ (z₁ z₂ : closure U),
        ‖slGradFun hn hα₀ hα₁ hΩ cSide μ z₁.val - slGradFun hn hα₀ hα₁ hΩ cSide μ z₂.val‖ ≤
          C_U * ‖μ‖ * dist z₁ z₂ ^ (α : ℝ)) := by
  obtain ⟨R₀, _, hU_ball⟩ := exists_ball_containing_closure hU_bdd
  obtain ⟨R_Ω, _, hΩ_ball⟩ := exists_ball_containing_closure hΩ.isBounded
  obtain ⟨C₁, _, hstep1⟩ := exists_norm_fderiv_singleLayerPotential_sub_gradLim_le hn hα₀ hα₁ hΩ
  obtain ⟨C_lim, _, hgrad_lim_bd⟩ := exists_norm_singleLayerGradLim_le hn hα₀ hα₁ hΩ
  obtain ⟨C_fH, _, hgrad_hol⟩ := exists_norm_fderiv_singleLayerPotential_sub_le hn hα₀ hα₁ hΩ
  obtain ⟨hU_fr, hsub_cl⟩ := mem_closure_sdiff_frontier_side hΩ cSide hU_side
  let C_g := C₁ * (R₀ + R_Ω) ^ (α : ℝ) + (|cSide| + C_lim); let C_U := (|cSide| + 1) * C_fH
  refine ⟨C_g, C_U, by positivity, by positivity, fun μ z ↦ ?_, fun μ z₁ z₂ ↦ ?_⟩
  · by_cases hz : z.val ∈ frontier Ω
    · rw [slGradFun_mem hn hα₀ hα₁ hΩ cSide μ hz]; exact (hgrad_lim_bd cSide μ ⟨z.val, hz⟩).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (norm_nonneg μ))
    · rw [slGradFun_notMem hn hα₀ hα₁ hΩ cSide μ hz]
      obtain ⟨z₀, hz₀⟩ := exists_closest_frontier hΩ z.val
      have hsub : ‖z.val - z₀.val‖ ≤ R₀ + R_Ω := (norm_sub_le _ _).trans (by
        linarith [mem_ball_zero_iff.mp (hU_ball z.property),
          mem_ball_zero_iff.mp (hΩ_ball (frontier_subset_closure z₀.property))])
      have h1 := (hstep1 cSide μ (hsub_cl z.val ⟨z.property, hz⟩) z₀ hz₀).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hsub α.coe_nonneg)
          (by positivity))
      exact ((norm_le_norm_sub_add (fderiv ℝ (singleLayerPotential Ω
        (extFrontierFun Ω fun w ↦ μ w)) z.val) (singleLayerGradLim hn hα₀ hα₁ hΩ cSide μ z₀)).trans
        (add_le_add h1 (hgrad_lim_bd cSide μ z₀))).trans_eq (by dsimp only [C_g]; ring)
  · obtain ⟨s₁, hs₁U, hs₁_lim⟩ := mem_closure_iff_seq_limit.mp z₁.property
    obtain ⟨s₂, hs₂U, hs₂_lim⟩ := mem_closure_iff_seq_limit.mp z₂.property
    have h1 := (slGradFun_tendsto hn hα₀ hα₁ hΩ cSide hU_side μ z₁).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hs₁_lim, Eventually.of_forall hs₁U⟩)
    have h2 := (slGradFun_tendsto hn hα₀ hα₁ hΩ cSide hU_side μ z₂).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hs₂_lim, Eventually.of_forall hs₂U⟩)
    have hR : Tendsto (fun k ↦ C_U * ‖μ‖ * ‖s₁ k - s₂ k‖ ^ (α : ℝ)) atTop
        (𝓝 (C_U * ‖μ‖ * dist z₁ z₂ ^ (α : ℝ))) := by
      rw [Subtype.dist_eq, dist_eq_norm]
      exact tendsto_const_nhds.mul ((hs₁_lim.sub hs₂_lim).norm.rpow_const (Or.inr hα₀.le))
    refine le_of_tendsto_of_tendsto (h1.sub h2).norm hR (Eventually.of_forall fun k ↦ ?_)
    simp only [Function.comp_apply]; rw [slGradFun_notMem hn hα₀ hα₁ hΩ cSide μ (hU_fr _ (hs₁U k)),
      slGradFun_notMem hn hα₀ hα₁ hΩ cSide μ (hU_fr _ (hs₂U k))]
    exact hgrad_hol U cSide hU_side μ _ _ (hs₁U k) (hs₂U k)

private lemma exists_sl_harmonicClosureC1Holder (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : Ck1 α Ω) {U : Set (Rn n)} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (cSide : ℝ) (hU_side : (U ⊆ Ω ∧ cSide = 1) ∨ (U ⊆ (closure Ω)ᶜ ∧ cSide = 0)) :
    ∃ L : HS α Ω →L[ℝ] HarmonicClosureC1Holder α U,
      ∀ μ (z : closure U), L μ z = singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w) z.val := by
  obtain ⟨R₀, hR₀, hU_ball⟩ := exists_ball_containing_closure hU_bdd
  obtain ⟨C₀, hC₀, hval_bd⟩ := exists_singleLayerPotential_holderOnWith_closedBall hn hα₀ hα₁ hΩ hR₀
  obtain ⟨C_g, C_U, hC_g, hC_U, hgrad_sup, hgrad_hol⟩ :=
    slGradFun_sup_and_holder hn hα₀ hα₁ hΩ hU_bdd cSide hU_side
  let hU_fr := (mem_closure_sdiff_frontier_side hΩ cSide hU_side).1
  have hval_sup (μ : HS α Ω) (z : closure U) :
      ‖singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w) z.val‖ ≤ C₀ * ‖μ‖ := by
    rw [Real.norm_eq_abs]; exact (hval_bd _ (ae_extFrontier_bd μ).1 (ae_extFrontier_bd μ).2).1 z.val
      (ball_subset_closedBall (hU_ball z.property))
  have hval_hol (μ : HS α Ω) (z₁ z₂ : closure U) :
      ‖singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w) z₁.val -
        singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w) z₂.val‖ ≤
        C₀ * ‖μ‖ * dist z₁ z₂ ^ (α : ℝ) := by
    rw [Real.norm_eq_abs, Subtype.dist_eq, dist_eq_norm]; exact (hval_bd _ (ae_extFrontier_bd μ).1
      (ae_extFrontier_bd μ).2).2 z₁.val (ball_subset_closedBall (hU_ball z₁.property)) z₂.val
      (ball_subset_closedBall (hU_ball z₂.property))
  let valP (μ : HS α Ω) := mkHolder hα₀
    (fun z : closure U ↦ singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w) z.val)
    (mul_nonneg hC₀.le (norm_nonneg μ)) (mul_nonneg hC₀.le (norm_nonneg μ))
    (hval_sup μ) (hval_hol μ)
  let gradP (μ : HS α Ω) := mkHolder hα₀ (fun z : closure U ↦ slGradFun hn hα₀ hα₁ hΩ cSide μ z.val)
    (mul_nonneg hC_g.le (norm_nonneg μ)) (mul_nonneg hC_U.le (norm_nonneg μ)) (hgrad_sup μ)
    (hgrad_hol μ)
  let u₀ (μ : HS α Ω) := ClosureC1Holder.mkOfHolder
    (singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w)) (valP μ).val (gradP μ).val
        (valP μ).property.1
    (fun x hx ↦ by
      have hxU : x ∈ U := hU_open.interior_eq ▸ hx
      rw [(gradP μ).property.1, slGradFun_notMem hn hα₀ hα₁ hΩ cSide μ (hU_fr x hxU)]
      exact ((harmonicOnNhd_singleLayerPotential hn hΩ μ x (hU_fr x hxU)).1.differentiableAt
        (by norm_num)).hasFDerivAt) (fun z hz ↦ False.elim (hz
            (hU_open.interior_eq.symm ▸ z.property)))
  have hu₀_harm : ∀ μ, HarmonicOnNhd (u₀ μ).extZero (interior U) := fun μ x hx ↦ by
    have hxU : x ∈ U := hU_open.interior_eq ▸ hx
    have hev : (u₀ μ).extZero =ᶠ[𝓝 x] singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w) := by
      filter_upwards [hU_open.mem_nhds hxU] with y hy
      rw [(u₀ μ).extZero_of_mem (subset_closure hy), ← ClosureC1Holder.valHolder_apply,
        ClosureC1Holder.valHolder_mkOfHolder, (valP μ).property.1]
    exact (harmonicAt_congr_nhds hev).mpr
      (harmonicOnNhd_singleLayerPotential hn hΩ μ x (hU_fr x hxU))
  let mkU (μ : HS α Ω) := HarmonicClosureC1Holder.mkOfHarmonic (u₀ μ) (hu₀_harm μ)
  have hmkU_apply : ∀ μ (z : closure U),
      mkU μ z = singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w) z.val := fun μ z ↦ by
    rw [HarmonicClosureC1Holder.mkOfHarmonic_apply, ← ClosureC1Holder.valHolder_apply,
      ClosureC1Holder.valHolder_mkOfHolder, (valP μ).property.1]
  refine ⟨LinearMap.mkContinuous
    { toFun := mkU
      map_add' := fun μ₁ μ₂ ↦ HarmonicClosureC1Holder.ext fun z ↦ by
        rw [HarmonicClosureC1Holder.add_apply, hmkU_apply, hmkU_apply, hmkU_apply]
        simp only [singleLayerPotential_def, show (extFrontierFun Ω fun w ↦ (μ₁ + μ₂) w) =
          extFrontierFun Ω (fun w ↦ μ₁ w) + extFrontierFun Ω (fun w ↦ μ₂ w) by
            rw [← extFrontierFun_add]; rfl, Pi.add_apply, mul_add]
        exact integral_add (integrable_singleLayerKernel_mul hn hΩ (ae_extFrontier_bd μ₁).1
          (ae_extFrontier_bd μ₁).2 z.val) (integrable_singleLayerKernel_mul hn hΩ
          (ae_extFrontier_bd μ₂).1 (ae_extFrontier_bd μ₂).2 z.val)
      map_smul' := fun c μ ↦ HarmonicClosureC1Holder.ext fun z ↦ by
        rw [RingHom.id_apply, HarmonicClosureC1Holder.smul_apply, smul_eq_mul, hmkU_apply,
          hmkU_apply]
        simp only [singleLayerPotential_def, show (extFrontierFun Ω fun w ↦ (c • μ) w) =
          c • extFrontierFun Ω (fun w ↦ μ w) by rw [← extFrontierFun_smul]; rfl, Pi.smul_apply,
          smul_eq_mul, mul_left_comm _ c, integral_const_mul] }
    (2 * C₀ + C_g + C_U) fun μ ↦ by
      change ‖mkU μ‖ ≤ _
      rw [HarmonicClosureC1Holder.norm_def, HarmonicClosureC1Holder.toClosureC1Holder_mkOfHarmonic,
        ClosureC1Holder.norm_def, ClosureC1Holder.valHolder_mkOfHolder,
        ClosureC1Holder.gradHolder_mkOfHolder]
      exact max_le ((valP μ).property.2.trans (by nlinarith [hC_g, hC_U, norm_nonneg μ]))
        ((gradP μ).property.2.trans (by nlinarith [hC₀, norm_nonneg μ])),
    fun μ z ↦ by rw [LinearMap.mkContinuous_apply]; exact hmkU_apply μ z⟩

end

/-- **Interior Schauder Regularity of the Single-Layer Potential** on bounded `C^{1,α}` domains
`Ω ⊆ ℝⁿ` (`n ≥ 3`, `0 < α < 1`), proved under standard Lean axioms. -/
theorem singleLayerPotential_interior_schauder {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ∃ vPlus : TauCeti.HolderSpace α (frontier Ω) ℝ →L[ℝ] HarmonicClosureC1Holder α Ω,
      (∀ μ (z : closure Ω),
        vPlus μ z = singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w) z.val) ∧
      ∀ μ : TauCeti.HolderSpace α (frontier Ω) ℝ,
        Continuous (singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w)) ∧
        HarmonicOnNhd (singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w)) (frontier Ω)ᶜ ∧
        IsHarmonicAtInfinity (singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w)) :=
  let ⟨vPlus, hv⟩ := exists_sl_harmonicClosureC1Holder hn hα₀ hα₁ hΩ hΩ.isOpen
    hΩ.isBounded 1 (Or.inl ⟨Subset.rfl, rfl⟩)
  ⟨vPlus, hv, fun μ ↦ ⟨singleLayerPotential_continuous hn hΩ μ,
    harmonicOnNhd_singleLayerPotential hn hΩ μ,
    isHarmonicAtInfinity_singleLayerPotential hn hΩ μ⟩⟩

/-- **Exterior-Shell Schauder Regularity of the Single-Layer Potential** on every enclosing shell
`closure Ω ⊆ ball 0 R` (`n ≥ 3`, `0 < α < 1`), proved under standard Lean axioms. -/
theorem singleLayerPotential_exteriorShell_schauder {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {R : ℝ} (_hR : 0 < R) (_hcl : closure Ω ⊆ Metric.ball 0 R) :
    ∃ vMinusShell : TauCeti.HolderSpace α (frontier Ω) ℝ →L[ℝ]
        HarmonicClosureC1Holder α (Metric.ball 0 R \ closure Ω),
      ∀ μ (z : closure (Metric.ball 0 R \ closure Ω)),
        vMinusShell μ z = singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w) z.val :=
  exists_sl_harmonicClosureC1Holder hn hα₀ hα₁ hΩ
    (isOpen_ball.sdiff isClosed_closure) (isBounded_ball.subset sdiff_subset) 0
    (Or.inr ⟨fun _ h ↦ h.2, rfl⟩)

end UniformHolderAndClosure

section BoundaryGradientsAndJumps

/-- Interior vector-gradient evaluation of a `HarmonicClosureC1Holder` single-layer potential
operator at any interior point `x ∈ U` (`U` open). -/
theorem gradHolder_of_eq_singleLayerPotential_mem {n : ℕ} {α : ℝ≥0}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (L : TauCeti.HolderSpace α (frontier Ω) ℝ →L[ℝ] HarmonicClosureC1Holder α U)
    (hL : ∀ μ (z : closure U),
      L μ z = singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w) z.val)
    (μ : TauCeti.HolderSpace α (frontier Ω) ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    (L μ).gradHolder ⟨x, subset_closure hx⟩ =
      fderiv ℝ (singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w)) x := by
  have hfd := (L μ).toClosureC1Holder.hasFDerivAt_interior hU hx fun y hy ↦
    (hL μ ⟨y, subset_closure hy⟩).symm
  change (L μ).gradHolder ⟨x, subset_closure hx⟩ = _
  rw [HarmonicClosureC1Holder.gradHolder_eq, hfd.fderiv]

private lemma gradHolder_of_eq_sl_aux {n : ℕ} {α : ℝ≥0} {Ω U : Set (Rn n)} (hn : 3 ≤ n)
    (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1) (hΩ : Ck1 α Ω) (hU_open : IsOpen U) (cSide : ℝ)
    (hU_side : (U ⊆ Ω ∧ cSide = 1) ∨ (U ⊆ (closure Ω)ᶜ ∧ cSide = 0))
    (L : HS α Ω →L[ℝ] HarmonicClosureC1Holder α U)
    (hL : ∀ μ (z : closure U), L μ z = singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w) z.val)
    (μ : HS α Ω) (z : frontier Ω) (hzcl : z.val ∈ closure U) :
    (L μ).gradHolder ⟨z.val, hzcl⟩ = singleLayerGradLim hn hα₀ hα₁ hΩ cSide μ z := by
  obtain ⟨s, hsU, hs_lim⟩ := mem_closure_iff_seq_limit.mp hzcl
  have hL_lim : Tendsto (fun k ↦ fderiv ℝ (singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w))
      (s k)) atTop (𝓝 ((L μ).gradHolder ⟨z.val, hzcl⟩)) := by
    have hs_cl : Tendsto (fun k ↦ (⟨s k, subset_closure (hsU k)⟩ : closure U)) atTop
        (𝓝 ⟨z.val, hzcl⟩) := tendsto_subtype_rng.mpr hs_lim
    refine ((L μ).gradHolder.continuous.tendsto ⟨z.val, hzcl⟩).comp hs_cl |>.congr fun k ↦ ?_
    exact gradHolder_of_eq_singleLayerPotential_mem hU_open L hL μ (hsU k)
  have hU_fr := (mem_closure_sdiff_frontier_side hΩ cSide hU_side).1
  have hG_lim : Tendsto (fun k ↦ fderiv ℝ (singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w))
      (s k)) atTop (𝓝 (singleLayerGradLim hn hα₀ hα₁ hΩ cSide μ z)) := by
    have ht := (slGradFun_tendsto hn hα₀ hα₁ hΩ cSide hU_side μ ⟨z.val, hzcl⟩).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hs_lim, Eventually.of_forall hsU⟩)
    rw [slGradFun_mem hn hα₀ hα₁ hΩ cSide μ z.property] at ht
    exact ht.congr fun k ↦ slGradFun_notMem hn hα₀ hα₁ hΩ cSide μ (hU_fr _ (hsU k))
  exact tendsto_nhds_unique hL_lim hG_lim

/-- Full vector-gradient boundary limit of the interior single-layer potential on `∂Ω`. -/
theorem gradHolder_of_eq_singleLayerPotential_interior {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (vPlus : TauCeti.HolderSpace α (frontier Ω) ℝ →L[ℝ] HarmonicClosureC1Holder α Ω)
    (hvPlus : ∀ μ (z : closure Ω),
      vPlus μ z = singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w) z.val)
    (μ : TauCeti.HolderSpace α (frontier Ω) ℝ) (z : frontier Ω) :
    (vPlus μ).gradHolder ⟨z.val, frontier_subset_closure z.property⟩ =
      singleLayerGradLim hn hα₀ hα₁ hΩ 1 μ z :=
  gradHolder_of_eq_sl_aux hn hα₀ hα₁ hΩ hΩ.isOpen 1 (Or.inl ⟨Subset.rfl, rfl⟩)
    vPlus hvPlus μ z (frontier_subset_closure z.property)

/-- **Interior Normal-Derivative Jump Formula for the Single-Layer Potential** on bounded
`C^{1,α}` domains (`n ≥ 3`, `0 < α < 1`), proved under standard Lean axioms. -/
theorem singleLayerPotential_normalDeriv_interior_jump {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (vPlus : TauCeti.HolderSpace α (frontier Ω) ℝ →L[ℝ] HarmonicClosureC1Holder α Ω)
    (hvPlus : ∀ μ (z : closure Ω),
      vPlus μ z = singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w) z.val)
    (μ : TauCeti.HolderSpace α (frontier Ω) ℝ) (z : frontier Ω) :
    HarmonicClosureC1Holder.normalDerivCLM hΩ (vPlus μ) z =
      -(2 : ℝ)⁻¹ * μ z +
        doubleLayerAdjointBoundaryOp (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
          (extFrontierFun Ω fun w ↦ μ w) z.val := by
  rw [HarmonicClosureC1Holder.normalDerivCLM_apply,
    gradHolder_of_eq_singleLayerPotential_interior hn hα₀ hα₁ hΩ vPlus hvPlus μ z]
  exact singleLayerGradLim_apply_normal_interior hn hα₀ hα₁ hΩ μ z

/-- Full vector-gradient boundary limit of the exterior-shell single-layer potential on `∂Ω`. -/
theorem gradHolder_of_eq_singleLayerPotential_shell {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {R : ℝ} (hR : 0 < R) (hcl : closure Ω ⊆ Metric.ball 0 R)
    (vMinusShell : TauCeti.HolderSpace α (frontier Ω) ℝ →L[ℝ]
      HarmonicClosureC1Holder α (Metric.ball 0 R \ closure Ω))
    (hvMinus : ∀ μ (z : closure (Metric.ball 0 R \ closure Ω)),
      vMinusShell μ z = singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w) z.val)
    (μ : TauCeti.HolderSpace α (frontier Ω) ℝ) (z : frontier Ω) :
    (vMinusShell μ).gradHolder ⟨z.val, frontier_subset_closure
      ((frontier_sdiff_closure_of_isC1Domain (isC1Domain_ball (by omega) 0 hR)
        (isC1Domain_of_isBoundedCkHolderDomain hΩ) hcl).symm ▸ Set.mem_union_right _ z.property)⟩ =
      singleLayerGradLim hn hα₀ hα₁ hΩ 0 μ z :=
  gradHolder_of_eq_sl_aux hn hα₀ hα₁ hΩ (isOpen_ball.sdiff isClosed_closure) 0
    (Or.inr ⟨fun _ h ↦ h.2, rfl⟩) vMinusShell hvMinus μ z _

/-- **Exterior-Shell Normal-Derivative Jump Formula for the Single-Layer Potential** on every
enclosing shell `closure Ω ⊆ ball 0 R` (`n ≥ 3`, `0 < α < 1`), under standard Lean axioms. -/
theorem singleLayerPotential_normalDeriv_shell_jump {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {R : ℝ} (hR : 0 < R) (hcl : closure Ω ⊆ Metric.ball 0 R)
    (hΩsh : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) (Metric.ball 0 R \ closure Ω))
    (vMinusShell : TauCeti.HolderSpace α (frontier Ω) ℝ →L[ℝ]
      HarmonicClosureC1Holder α (Metric.ball 0 R \ closure Ω))
    (hvMinus : ∀ μ (z : closure (Metric.ball 0 R \ closure Ω)),
      vMinusShell μ z = singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w) z.val)
    (μ : TauCeti.HolderSpace α (frontier Ω) ℝ) (z : frontier Ω) :
    HarmonicClosureC1Holder.normalDerivCLM hΩsh (vMinusShell μ)
        ⟨z.val, (frontier_sdiff_closure_of_isC1Domain
          (TauCeti.PDE.isC1Domain_ball (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) 0 hR)
          (isC1Domain_of_isBoundedCkHolderDomain hΩ) hcl).symm ▸ Set.mem_union_right _ z.property⟩ =
      -((2 : ℝ)⁻¹ * μ z +
        doubleLayerAdjointBoundaryOp (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
          (extFrontierFun Ω fun w ↦ μ w) z.val) := by
  rw [HarmonicClosureC1Holder.normalDerivCLM_apply,
    gradHolder_of_eq_singleLayerPotential_shell hn hα₀ hα₁ hΩ hR hcl vMinusShell hvMinus μ z,
    c1OutwardNormal_sdiff_closure_inner (isC1Domain_ball (by omega) 0 hR)
      (isC1Domain_of_isBoundedCkHolderDomain hΩ) hcl z.property]
  exact singleLayerGradLim_apply_negNormal_exterior hn hα₀ hα₁ hΩ μ z

end BoundaryGradientsAndJumps

section Ball3Witness

/- Non-degenerate 3D unit-ball witness (`B = ball 0 1 ⊆ ℝ³`, `R = 2`, `α = 1/2`, `μ(z) = z 0`):
verifies `μ ≠ 0`, `vPlus μ ≠ 0`, `vMinusShell μ ≠ 0`, and the jump sum identity. -/
example :
    let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let R : ℝ := 2
    let α : ℝ≥0 := 1 / 2
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
    0 < (α : ℝ) ∧ (α : ℝ) < 1 ∧ IsBoundedCkHolderDomain 1 (α : ℝ) B ∧
    closure B ⊆ Metric.ball 0 R ∧
    ∃ (hB : IsBoundedCkHolderDomain 1 (α : ℝ) B)
      (hBsh : IsBoundedCkHolderDomain 1 (α : ℝ) (Metric.ball 0 R \ closure B))
      (vPlus : HolderSpace α (frontier B) ℝ →L[ℝ] HarmonicClosureC1Holder α B)
      (vMinusShell : HolderSpace α (frontier B) ℝ →L[ℝ]
        HarmonicClosureC1Holder α (Metric.ball 0 R \ closure B))
      (μ : HolderSpace α (frontier B) ℝ) (he₀ : e₀ ∈ frontier B)
      (he₀' : e₀ ∈ frontier (Metric.ball 0 R \ closure B)),
      μ ≠ 0 ∧ vPlus μ ≠ 0 ∧ vMinusShell μ ≠ 0 ∧ (∀ z : frontier B, μ z = z.val 0) ∧
      HarmonicClosureC1Holder.normalDerivCLM hB (vPlus μ) ⟨e₀, he₀⟩ +
        HarmonicClosureC1Holder.normalDerivCLM hBsh (vMinusShell μ) ⟨e₀, he₀'⟩ = -μ ⟨e₀, he₀⟩ := by
  let B : Set (Rn 3) := ball 0 1; let R : ℝ := 2; let α : ℝ≥0 := 1 / 2
  let e₀ : Rn 3 := EuclideanSpace.single 0 (1 : ℝ)
  have hα₀ : 0 < (α : ℝ) := by norm_num
  have hα₁ : (α : ℝ) < 1 := by norm_num
  have hB : IsBoundedCkHolderDomain 1 (α : ℝ) B :=
    TauCeti.PDE.isBoundedCkHolderDomain_ball (by norm_num) (by norm_num) hα₀.le hα₁.le one_pos 0
  have hfr_iff (w : Rn 3) : w ∈ frontier B ↔ ‖w‖ = 1 := by
    simp [B, frontier_ball (0 : Rn 3) one_ne_zero]
  have he₀ : e₀ ∈ frontier B := (hfr_iff e₀).mpr (by simp [e₀, PiLp.norm_single])
  have hsup₀ : ∀ z : frontier B, ‖z.val 0‖ ≤ (1 : ℝ) := fun z ↦ by
    simpa [(hfr_iff z.val).mp z.property] using PiLp.norm_apply_le z.val 0
  have hhol₀ : ∀ z₁ z₂ : frontier B,
      ‖z₁.val 0 - z₂.val 0‖ ≤ (2 : ℝ) * dist z₁ z₂ ^ (α : ℝ) := fun z₁ z₂ ↦ by
    have hlin : ‖z₁.val 0 - z₂.val 0‖ ≤ dist z₁ z₂ := by
      rw [Subtype.dist_eq, dist_eq_norm, ← PiLp.sub_apply]
      exact PiLp.norm_apply_le (z₁.val - z₂.val) 0
    rcases le_or_gt (dist z₁ z₂) 1 with hle1 | hgt1
    · rcases eq_or_lt_of_le (dist_nonneg (x := z₁) (y := z₂)) with h0 | hpos
      · rw [← h0, Real.zero_rpow hα₀.ne', mul_zero]; exact hlin.trans (by linarith)
      · have hpow := Real.rpow_le_rpow_of_exponent_ge hpos hle1 hα₁.le
        rw [Real.rpow_one] at hpow
        linarith [Real.rpow_nonneg (dist_nonneg (x := z₁) (y := z₂)) (α : ℝ)]
    · have hdiam : dist z₁ z₂ ≤ 2 := by
        rw [Subtype.dist_eq, dist_eq_norm]
        exact (norm_sub_le z₁.val z₂.val).trans
          (by rw [(hfr_iff z₁.val).mp z₁.property, (hfr_iff z₂.val).mp z₂.property]; norm_num)
      have h1 : (1 : ℝ) ≤ dist z₁ z₂ ^ (α : ℝ) := Real.one_le_rpow hgt1.le hα₀.le
      linarith
  let μP := mkHolder hα₀ (fun z : frontier B ↦ z.val 0) zero_le_one (by norm_num : (0 : ℝ) ≤ 2)
    hsup₀ hhol₀
  let μ : HS α B := μP.val
  have hμ_apply : ∀ z : frontier B, μ z = z.val 0 := μP.property.1
  have hfd_eval : fderiv ℝ (singleLayerPotential B (extFrontierFun B fun w ↦ μ w)) 0 e₀ =
      -(1 / 3 : ℝ) := by
    change fderiv ℝ (singleLayerPotential (Metric.ball 0 1)
      (extFrontierFun (Metric.ball 0 1) fun w ↦ μ w)) 0 (EuclideanSpace.single 0 (1 : ℝ)) =
        -(1 / 3 : ℝ)
    exact fderiv_singleLayerPotential_ball3_coord_zero hα₁.le μ hμ_apply
  have hcl : closure B ⊆ ball 0 R :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num : (1 : ℝ) < R))
  have hBsh := isBoundedCkHolderDomain_sdiff_closure (TauCeti.PDE.isBoundedCkHolderDomain_ball
    (by norm_num) (by norm_num) hα₀.le hα₁.le (by norm_num : (0 : ℝ) < R) 0) hB hcl
  have he₀' : e₀ ∈ frontier (ball 0 R \ closure B) :=
    (frontier_sdiff_closure_of_isC1Domain (isC1Domain_ball (by norm_num : 0 < 3) 0 (by norm_num))
      (isC1Domain_of_isBoundedCkHolderDomain hB) hcl).symm ▸ Set.mem_union_right _ he₀
  obtain ⟨vPlus, hvPlus, _⟩ :=
    singleLayerPotential_interior_schauder (by norm_num : 3 ≤ 3) hα₀ hα₁ hB
  obtain ⟨vMinusShell, hvMinus⟩ := singleLayerPotential_exteriorShell_schauder
    (by norm_num : 3 ≤ 3) hα₀ hα₁ hB (by norm_num : (0 : ℝ) < R) hcl
  refine ⟨hα₀, hα₁, hB, hcl, hB, hBsh, vPlus, vMinusShell, μ, he₀, he₀', ?_, ?_, ?_,
    fun z ↦ hμ_apply z, ?_⟩
  · intro h0
    have h := congrArg (fun f : HS α B ↦ f ⟨e₀, he₀⟩) h0
    rw [hμ_apply, TauCeti.HolderSpace.zero_apply] at h
    simp [e₀] at h
  · intro h0
    have hfd := ((vPlus μ).toClosureC1Holder.hasFDerivAt_interior isOpen_ball
      (mem_ball_self one_pos) fun y hy ↦ (hvPlus μ ⟨y, subset_closure hy⟩).symm).fderiv
    have hg0 : (vPlus μ).toClosureC1Holder.gradHolder = 0 := by
      rw [h0, HarmonicClosureC1Holder.toClosureC1Holder_zero, ClosureC1Holder.gradHolder_zero]
    rw [hg0, TauCeti.HolderSpace.zero_apply] at hfd
    have := congrArg (fun L : Rn 3 →L[ℝ] ℝ ↦ L e₀) hfd; rw [hfd_eval, zero_apply] at this
    norm_num at this
  · intro h0
    have hval0 : singleLayerPotential B (extFrontierFun B fun w ↦ μ w) e₀ = 0 := by
      rw [← hvMinus μ ⟨e₀, frontier_subset_closure he₀'⟩, h0, HarmonicClosureC1Holder.zero_apply]
    have hnd0 : HarmonicClosureC1Holder.normalDerivCLM hBsh (vMinusShell μ) ⟨e₀, he₀'⟩ = 0 := by
      rw [h0, map_zero]; rfl
    have hj := singleLayerPotential_normalDeriv_shell_jump (by norm_num : 3 ≤ 3) hα₀ hα₁ hB
      (by norm_num : (0 : ℝ) < R) hcl hBsh vMinusShell hvMinus μ ⟨e₀, he₀⟩
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    have hadj_eq : doubleLayerAdjointBoundaryOp (by norm_num : 0 < 3) B
        (extFrontierFun B fun w ↦ μ w) e₀ = 0 := by
      rw [doubleLayerAdjointBoundaryOp_def, c1OutwardNormal_ball (by norm_num) 0 one_pos he₀,
        inv_one, one_smul, sub_zero]
      have hae : (fun y ↦ fderiv ℝ (laplaceFundamentalSolution 3) (e₀ - y) e₀ *
            extFrontierFun B (fun w ↦ μ w) y) =ᵐ[surfM B]
          fun y ↦ -(1 / 2 : ℝ) * (laplaceFundamentalSolution 3 (e₀ - y) *
            extFrontierFun B (fun w ↦ μ w) y) := by
        filter_upwards [ae_surf fun y hy ↦ hy,
          ae_ne_surf (by norm_num : 2 ≤ 3) hB.isBoundedLipschitzDomain e₀] with y hy hy_ne
        have hy_norm : ‖y‖ = 1 := (hfr_iff y).mp hy
        have hdot : ⟪e₀ - y, e₀⟫_ℝ = (1 / 2 : ℝ) * ‖e₀ - y‖ ^ 2 := by
          have h := norm_sub_sq_real e₀ y; rw [he₀_norm, hy_norm] at h
          rw [inner_sub_left, real_inner_self_eq_norm_sq, he₀_norm, real_inner_comm]; linarith
        have hpow : ‖e₀ - y‖ ^ (-(3 : ℝ)) * ‖e₀ - y‖ ^ 2 = ‖e₀ - y‖ ^ (-1 : ℝ) := by
          rw [← Real.rpow_natCast _ 2, Nat.cast_ofNat,
            ← Real.rpow_add (norm_pos_iff.mpr (sub_ne_zero.mpr hy_ne.symm)),
            show -(3 : ℝ) + 2 = -1 by norm_num]
        have hk : fderiv ℝ (laplaceFundamentalSolution 3) (e₀ - y) e₀ =
            -(1 / 2 : ℝ) * laplaceFundamentalSolution 3 (e₀ - y) := by
          rw [fderiv_laplaceFundamentalSolution_apply (by norm_num),
            laplaceFundamentalSolution_eq_rpow_div, unitSphereArea_eq_mul_volume_real (n := 3),
            hdot, show (2 : ℝ) - ((3 : ℕ) : ℝ) = -1 by norm_num]
          linear_combination ((3 * volume.real (ball (0 : Rn 3) 1))⁻¹ / 2) * hpow
        rw [hk]; ring
      rw [integral_congr_ae hae, integral_const_mul, ← singleLayerPotential_def, hval0, mul_zero]
    rw [hnd0, hadj_eq, add_zero] at hj
    have h1 : μ ⟨e₀, he₀⟩ = 1 := by simpa [e₀] using hμ_apply ⟨e₀, he₀⟩
    rw [h1] at hj; norm_num at hj
  · rw [singleLayerPotential_normalDeriv_interior_jump (by norm_num) hα₀ hα₁ hB vPlus hvPlus μ
        ⟨e₀, he₀⟩,
      singleLayerPotential_normalDeriv_shell_jump (by norm_num) hα₀ hα₁ hB (by norm_num) hcl hBsh
        vMinusShell hvMinus μ ⟨e₀, he₀⟩]; ring

end Ball3Witness

end PaperLib.Analysis.PDE.SchauderLayerFoundation

end
