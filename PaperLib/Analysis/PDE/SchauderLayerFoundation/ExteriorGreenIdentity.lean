/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Holder.BoundaryTrace
public import PaperLib.Analysis.Holder.DomainOperations
public import PaperLib.Analysis.Holder.HarmonicC1Holder
public import PaperLib.Analysis.PDE.HarmonicLayerPotential.Defs

import PaperLib.Analysis.Calculus.FullSpaceDivergence
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartGeometry
import PaperLib.Analysis.PDE.SchauderLayerFoundation.CkHolderGreen
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Exterior Green's First Identity on `C^{1,α}` Domains

This module proves the exterior Green's first identity on bounded `C^{1,α}` domains in `ℝⁿ`
(`n ≥ 3`, `0 < α < 1`) under standard Lean axioms.

## Main results

* `PaperLib.Analysis.PDE.SchauderLayerFoundation.greenFirstIdentity_exterior_shell`:
  exterior Green's first
  identity for functions harmonic on `(closure Ω)ᶜ` and harmonic at infinity, agreeing with a
  `HarmonicClosureC1Holder` representative on an outer annular shell `B(0, R) \ closure Ω`.

## References

* G. B. Folland, *Introduction to Partial Differential Equations*, 2nd ed., Princeton Univ. Press,
  1995, Chapters 2–3.
* M. Dalla Riva, M. Lanza de Cristoforis, and P. Musolino, *Singularly Perturbed Boundary Value
  Problems*, Springer, 2021, Chapter 4.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.SchauderLayerFoundation

open Filter HolderPotential InnerProductSpace MeasureTheory Metric Set TauCeti.PDE Topology
open scoped BigOperators ContDiff ENNReal NNReal RealInnerProductSpace

private abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

section SharedHelpers

private lemma ae_surf {n : ℕ} {Ω : Set (Rn n)} {P : Rn n → Prop} (hP : ∀ y ∈ frontier Ω, P y) :
    ∀ᵐ y ∂(euclideanSurfaceMeasure Ω), P y := by
  rw [euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
  exact Eventually.of_forall hP

private lemma rpow_add_eq {a b c x : ℝ} (hx : 0 < x) (h : a + b = c) : x ^ a * x ^ b = x ^ c := by
  rw [← Real.rpow_add hx, h]

private lemma rpow_mul_nat_sub_one {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) (a : ℝ) :
    x ^ a * x ^ (n - 1 : ℕ) = x ^ (a + n - 1) := by
  rw [← Real.rpow_natCast, Nat.cast_sub hn, ← Real.rpow_add hx]; congr 1; ring

private lemma surfaceMeasure_ball_real {n : ℕ} (c : Rn n) {R : ℝ} (hR : 0 < R) :
    (euclideanSurfaceMeasure (ball c R)).real univ =
      (n : ℝ) * volume.real (ball (0 : Rn n) 1) * R ^ (n - 1) := by
  have hs := TauCeti.euclideanHausdorffMeasure_sphere c hR
  rw [show Module.finrank ℝ (Rn n) = n by simp] at hs
  rw [Measure.real_def, euclideanSurfaceMeasure_def, Measure.restrict_apply_univ,
    frontier_ball _ hR.ne', hs, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le, ← Measure.real_def]

private lemma surfaceMeasure_integrable_of_continuousOn {n : ℕ} {Ω : Set (Rn n)}
    (_hFin : IsFiniteMeasure (euclideanSurfaceMeasure Ω)) (hK : IsCompact (frontier Ω))
    {f : Rn n → ℝ} (hf : ContinuousOn f (frontier Ω)) :
    Integrable f (euclideanSurfaceMeasure Ω) := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf
  refine Integrable.of_bound ?_ M (ae_surf fun y hy ↦ hM y hy)
  rw [euclideanSurfaceMeasure_def]; exact hf.aestronglyMeasurable isClosed_frontier.measurableSet

private lemma uExt_of_mem {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)}
    (u : HarmonicClosureC1Holder α Ω) {y : Rn n} (hy : y ∈ closure Ω) :
    u.toClosureC1Holder.extZero y = u ⟨y, hy⟩ := by
  rw [u.toClosureC1Holder.extZero_of_mem hy, HarmonicClosureC1Holder.toClosureC1Holder_apply]

private def uGrad {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)} (u : HarmonicClosureC1Holder α Ω)
    (y : Rn n) : Rn n :=
  by classical exact if hy : y ∈ closure Ω then toDualSymmL (u.gradHolder ⟨y, hy⟩) else 0

private lemma uGrad_mem {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)}
    (u : HarmonicClosureC1Holder α Ω) {y : Rn n} (hy : y ∈ closure Ω) :
    uGrad u y = toDualSymmL (u.gradHolder ⟨y, hy⟩) := by
  dsimp only [uGrad]; classical exact dite_eq_left hy

private lemma uGrad_cont {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)}
    (u : HarmonicClosureC1Holder α Ω) : ContinuousOn (uGrad u) (closure Ω) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (toDualSymmL.continuous.comp u.gradHolder.continuous).congr fun z ↦ by
    rw [Function.comp_apply, Set.domRestrict_apply, uGrad_mem u z.property]

private lemma uExt_cont {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)}
    (u : HarmonicClosureC1Holder α Ω) : ContinuousOn u.toClosureC1Holder.extZero (closure Ω) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact u.toClosureC1Holder.valHolder.continuous.congr fun z ↦ by
    rw [Set.domRestrict_apply, ClosureC1Holder.valHolder_apply,
      u.toClosureC1Holder.extZero_of_mem z.property]

private lemma holder_bl {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : Set E}
    (hU_cpt : IsCompact (closure U)) {α : ℝ≥0} (hα₁ : (α : ℝ) ≤ 1) {g : E → F}
    (hg_cont : ContinuousOn g (closure U)) {B K : ℝ≥0} (hB : ∀ x ∈ closure U, ‖g x‖ ≤ B)
    (hK : ∀ x ∈ closure U, ∀ y ∈ closure U, ‖g x - g y‖ ≤ K * ‖x - y‖) :
    ∃ gH : TauCeti.HolderSpace α (closure U) F, ∀ z : closure U, gH z = g z.val := by
  have : CompactSpace (closure U) := isCompact_iff_compactSpace.mp hU_cpt
  let gB := BoundedContinuousFunction.mkOfCompact (⟨(closure U).domRestrict g,
    continuousOn_iff_continuous_domRestrict.mp hg_cont⟩ : C(closure U, F))
  have h0 : MemHolder (0 : ℝ≥0) (gB : closure U → F) := ⟨2 * B, fun x y ↦ by
    rw [NNReal.coe_zero, ENNReal.rpow_zero, mul_one, edist_dist, dist_eq_norm,
      BoundedContinuousFunction.mkOfCompact_apply, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans <|
      (add_le_add (hB x.val x.property) (hB y.val y.property)).trans_eq (by push_cast; ring))⟩
  have h1 : MemHolder (1 : ℝ≥0) (gB : closure U → F) := (LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [gB, dist_eq_norm, Subtype.dist_eq, BoundedContinuousFunction.mkOfCompact_apply] using
      hK x.val x.property y.val y.property).holderWith.memHolder
  exact ⟨TauCeti.HolderSpace.ofBoundedContinuousFunction gB
    (h0.memHolder_of_le_of_le h1 α.coe_nonneg hα₁), fun z ↦ by simp [gB]⟩

end SharedHelpers

section ExteriorGreenFirstIdentity

private lemma uSh_grad_eq {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)} {R : ℝ} (u : Rn n → ℝ)
    (uShell : HarmonicClosureC1Holder α (ball 0 R \ closure Ω))
    (hu_harm : HarmonicOnNhd u (closure Ω)ᶜ)
    (hu_eq : ∀ z : closure (ball 0 R \ closure Ω), uShell z = u z.val) {y : Rn n}
    (hy_sh : y ∈ closure (ball 0 R \ closure Ω)) (hy_compl : y ∈ (closure Ω)ᶜ) :
    uShell.gradHolder ⟨y, hy_sh⟩ = fderiv ℝ u y := by
  obtain ⟨z, hz_mem, hz_tend⟩ := mem_closure_iff_seq_limit.mp hy_sh
  have hsh_open : IsOpen (ball (0 : Rn n) R \ closure Ω) := isOpen_ball.sdiff isClosed_closure
  have hz_eq : ∀ k : ℕ, uShell.gradHolder ⟨z k, subset_closure (hz_mem k)⟩ = fderiv ℝ u (z k) :=
    fun k ↦ by
      have hfd1 : HasFDerivAt uShell.toClosureC1Holder.extZero
          (uShell.gradHolder ⟨z k, subset_closure (hz_mem k)⟩) (z k) :=
        uShell.gradHolder_eq ▸ uShell.toClosureC1Holder.hasFDerivAt_extZero
          (hsh_open.interior_eq.symm ▸ hz_mem k)
      have hev : uShell.toClosureC1Holder.extZero =ᶠ[𝓝 (z k)] u := by
        filter_upwards [hsh_open.mem_nhds (hz_mem k)] with w hw
        rw [uExt_of_mem uShell (subset_closure hw)]; exact hu_eq ⟨w, subset_closure hw⟩
      exact (hfd1.congr_of_eventuallyEq hev.symm).fderiv.symm
  exact tendsto_nhds_unique
    (uShell.gradHolder.continuous.continuousAt.tendsto.comp (tendsto_subtype_rng.mpr hz_tend))
    (((hu_harm.contDiffOn.continuousOn_fderiv_of_isOpen isClosed_closure.isOpen_compl
      (by norm_num)).continuousAt (isClosed_closure.isOpen_compl.mem_nhds
        hy_compl)).tendsto.comp hz_tend |>.congr fun k ↦ (hz_eq k).symm)

/-- **Exterior Green First Identity on `(closure Ω)ᶜ`** (Folland, *Introduction to Partial
Differential Equations*, 2nd ed., Princeton Univ. Press, 1995, Ch. 2–3; Dalla Riva, Lanza de
Cristoforis, and Musolino, *Singularly Perturbed Boundary Value Problems*, Springer, 2021, Ch. 4):
for `u` harmonic on `(closure Ω)ᶜ` and at infinity agreeing with `uShell` on `B_R \ \overline{Ω}`,
`‖∇u‖²` is integrable on `(closure Ω)ᶜ` and equals the boundary energy integral on `∂Ω`. -/
theorem greenFirstIdentity_exterior_shell {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {R : ℝ} (hR : 0 < R)
    (hcl : closure Ω ⊆ Metric.ball 0 R)
    (hΩsh : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) (Metric.ball 0 R \ closure Ω))
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (uShell : HolderPotential.HarmonicClosureC1Holder α (Metric.ball 0 R \ closure Ω))
    (hu_harm : HarmonicOnNhd u (closure Ω)ᶜ) (hu_inf : HolderPotential.IsHarmonicAtInfinity u)
    (hu_eq : ∀ z : closure (Metric.ball 0 R \ closure Ω), uShell z = u z.val) :
    let hn₀ := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn
    MeasureTheory.IntegrableOn (fun x ↦ ‖fderiv ℝ u x‖ ^ 2) (closure Ω)ᶜ volume ∧
      (∫ x in (closure Ω)ᶜ, ‖fderiv ℝ u x‖ ^ 2) =
        ∫ x, HolderPotential.extFrontierFun Ω (fun w ↦ uShell ⟨w.val, frontier_subset_closure
            ((HolderPotential.frontier_sdiff_closure_of_isC1Domain
              (TauCeti.PDE.isC1Domain_ball hn₀ 0 hR)
              (HolderPotential.isC1Domain_of_isBoundedCkHolderDomain hΩ) hcl).symm ▸
                Set.mem_union_right _ w.property)⟩) x *
          HolderPotential.extFrontierFun Ω
            (fun w ↦ HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hΩsh uShell
              ⟨w.val, (HolderPotential.frontier_sdiff_closure_of_isC1Domain
                (TauCeti.PDE.isC1Domain_ball hn₀ 0 hR)
                (HolderPotential.isC1Domain_of_isBoundedCkHolderDomain hΩ) hcl).symm ▸
                  Set.mem_union_right _ w.property⟩) x
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  intro hn₀; classical
  have hΩc1 := isC1Domain_of_isBoundedCkHolderDomain hΩ; have hBRc1 := isC1Domain_ball hn₀ 0 hR
  have hsh_cl := closure_sdiff_closure_of_isC1Domain hBRc1 hΩc1 hcl
  let S₁ : Set (Rn n) := closure (ball 0 R \ closure Ω); let S₂ : Set (Rn n) := (ball 0 R)ᶜ
  have hS₂_sub : S₂ ⊆ (closure Ω)ᶜ := fun _ hy hclm ↦ hy (hcl hclm)
  let F : Rn n → Rn n := fun y ↦ if y ∈ S₁ then u y • uGrad uShell y else u y • gradient u y
  have hF_S₁ : ContinuousOn F S₁ := ((uExt_cont uShell).smul (uGrad_cont uShell)).congr
    fun y hy ↦ by
      dsimp only [F]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]
      change u y • uGrad uShell y = uShell.toClosureC1Holder.extZero y • uGrad uShell y
      rw [uExt_of_mem uShell hy, hu_eq ⟨y, hy⟩]
  have hF_compl : EqOn F (fun y ↦ u y • gradient u y) (closure Ω)ᶜ := fun y hy ↦ by
    dsimp only [F]; by_cases hy1 : y ∈ S₁
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy1 h, uGrad_mem uShell hy1,
        uSh_grad_eq u uShell hu_harm hu_eq hy1 hy, toDualSymmL_apply, ← gradient]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy1]
  have hF_union : ContinuousOn F (S₁ ∪ S₂) := hF_S₁.union_of_isClosed (by
    have hgrad_c : ContinuousOn (gradient u) (closure Ω)ᶜ :=
      TauCeti.gradient_eq_toDual_symm_comp_fderiv u ▸ (toDual ℝ _).symm.continuous.comp_continuousOn
        (hu_harm.contDiffOn.continuousOn_fderiv_of_isOpen isClosed_closure.isOpen_compl
          (by norm_num))
    exact ((hu_harm.contDiffOn.continuousOn.smul hgrad_c).mono hS₂_sub).congr fun _ hy ↦
      hF_compl (hS₂_sub hy)) isClosed_closure isOpen_ball.isClosed_compl
  have hcd_grad : ∀ y ∈ (closure Ω)ᶜ, ContDiffAt ℝ 1 (gradient u) y := fun y hy ↦
    (toDualSymmL.contDiff.contDiffAt.comp y ((hu_harm.contDiffOn.contDiffAt
      (isClosed_closure.isOpen_compl.mem_nhds hy)).fderiv_right (m := 1) (by norm_num))
        ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp [gradient, toDualSymmL_apply])
  let I_bdry : ℝ := ∫ x, extFrontierFun Ω (fun w ↦ uShell ⟨w.val, frontier_subset_closure
      ((frontier_sdiff_closure_of_isC1Domain hBRc1 hΩc1 hcl).symm ▸ Set.mem_union_right _
          w.property)⟩) x *
    extFrontierFun Ω (fun w ↦ HarmonicClosureC1Holder.normalDerivCLM hΩsh uShell ⟨w.val,
      (frontier_sdiff_closure_of_isC1Domain hBRc1 hΩc1 hcl).symm ▸ Set.mem_union_right _
          w.property⟩) x
    ∂(euclideanSurfaceMeasure Ω)
  have hshell_id : ∀ R' : ℝ, R < R' → IntegrableOn (fun y ↦ ‖fderiv ℝ u y‖ ^ 2)
      (ball 0 R' \ closure Ω) volume ∧ (∫ y in ball 0 R' \ closure Ω, ‖fderiv ℝ u y‖ ^ 2) = I_bdry +
        ∫ y, ⟪F y, c1OutwardNormal hn₀ (ball 0 R') y⟫_ℝ ∂(euclideanSurfaceMeasure (ball 0 R')) :=
    fun R' hR' ↦ by
      have hR'_pos : 0 < R' := hR.trans hR'
      have hBR' := isBoundedCkHolderDomain_ball (d := n) (by omega) le_rfl α.coe_nonneg
        (by linarith) hR'_pos (0 : Rn n)
      have hBR'c1 := isC1Domain_ball hn₀ (0 : Rn n) hR'_pos
      have hcl' : closure Ω ⊆ ball 0 R' := hcl.trans (ball_subset_ball hR'.le)
      have hΩ' := isBoundedCkHolderDomain_sdiff_closure hBR' hΩ hcl'
      have hΩ'c1 := isC1Domain_sdiff_closure hBR'c1 hΩc1 hcl'
      have hopen' : IsOpen (ball (0 : Rn n) R' \ closure Ω) := isOpen_ball.sdiff isClosed_closure
      have hsub_cl : closure (ball 0 R' \ closure Ω) ⊆ S₁ ∪ S₂ := by
        rw [closure_sdiff_closure_of_isC1Domain hBR'c1 hΩc1 hcl']
        refine fun y hy ↦ by_cases (fun (hyR : y ∈ ball 0 R) ↦ Or.inl ?_) Or.inr
        dsimp only [S₁]; rw [hsh_cl, closure_ball _ hR.ne']; exact ⟨ball_subset_closedBall hyR,
          hy.2⟩
      have hev : ∀ y ∈ ball 0 R' \ closure Ω, F =ᶠ[𝓝 y] fun z ↦ u z • gradient u z :=
        fun y hy ↦ by filter_upwards [hopen'.mem_nhds hy] with _ hz; exact hF_compl hz.2
      have hF_cd : ContDiffOn ℝ 1 F (ball 0 R' \ closure Ω) := fun y hy ↦
        (((hu_harm.contDiffOn.contDiffAt (isClosed_closure.isOpen_compl.mem_nhds hy.2)).of_le
          (by norm_num : (1 : ℕ∞ω) ≤ 2)).smul (hcd_grad y hy.2)
          |>.congr_of_eventuallyEq (hev y hy)).contDiffWithinAt
      have hdiv_eq : ∀ y ∈ ball 0 R' \ closure Ω,
        MeasureTheory.fderivDivergence F y = ‖fderiv ℝ u y‖ ^ 2 := fun y hy ↦ by
        have hcd_u := hu_harm.contDiffOn.contDiffAt (isClosed_closure.isOpen_compl.mem_nhds hy.2)
        have hcongr : MeasureTheory.fderivDivergence F y =
          MeasureTheory.fderivDivergence (fun z ↦ u z • gradient u z) y := by
          simp only [MeasureTheory.fderivDivergence_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hevj : (fun z ↦ (F z).ofLp j) =ᶠ[𝓝 y] fun z ↦ (u z • gradient u z).ofLp j :=
            (hev y hy).mono fun z hz ↦ congrArg (fun v : Rn n ↦ v.ofLp j) hz
          rw [hevj.fderiv_eq]
        rw [hcongr, MeasureTheory.fderivDivergence_smul (hcd_u.differentiableAt
          (by norm_num)) ((hcd_grad y hy.2).differentiableAt one_ne_zero),
          ← MeasureTheory.laplacian_eq_fderivDivergence_gradient hcd_u,
            (hu_harm y hy.2).2.eq_of_nhds, Pi.zero_apply,
          mul_zero, add_zero, real_inner_self_eq_norm_sq, TauCeti.norm_gradient_eq_norm_fderiv]
      obtain ⟨B₂, hB₂⟩ := ((isCompact_closedBall (0 : Rn n) R').diff
        isOpen_ball).exists_bound_of_continuousOn
        (((hu_harm.contDiffOn.continuousOn_fderiv_of_isOpen isClosed_closure.isOpen_compl
          (by norm_num)).mono fun _ (hy : _ ∈ closedBall 0 R' \ ball 0 R) ↦
            hS₂_sub hy.2).norm.pow 2)
      have hdiv_bd : ∀ y ∈ ball 0 R' \ closure Ω,
          |MeasureTheory.fderivDivergence F y| ≤ max (‖uShell.gradHolder‖ ^ 2) B₂ := fun y hy ↦ by
        rw [hdiv_eq y hy,
          abs_of_nonneg (sq_nonneg _)]; by_cases hy1 : y ∈ S₁
        · rw [← uSh_grad_eq u uShell hu_harm hu_eq hy1 hy.2]
          exact (pow_le_pow_left₀ (norm_nonneg _) (uShell.gradHolder.norm_apply_le ⟨y, hy1⟩)
            2).trans (le_max_left _ _)
        · simpa using (hB₂ y ⟨ball_subset_closedBall hy.1, fun h ↦ hy1 (subset_closure
            ⟨h, hy.2⟩)⟩).trans (le_max_right _ _)
      obtain ⟨hInt_div, _, hgg⟩ := gaussGreen_ckHolder hΩ' (hF_union.mono hsub_cl) hF_cd hdiv_bd
      have hfr_eq := frontier_sdiff_closure_of_isC1Domain hBR'c1 hΩc1 hcl'
      have hsurf_cont : ContinuousOn (fun y ↦ ⟪F y, c1OutwardNormal hn₀
          (ball 0 R' \ closure Ω) y⟫_ℝ) (frontier (ball 0 R' \ closure Ω)) :=
        (hF_union.mono (frontier_subset_closure.trans hsub_cl)).inner
          (continuousOn_c1OutwardNormal hΩ'c1)
      rw [euclideanSurfaceMeasure_sdiff_closure hBR'c1 hΩc1 hcl', integral_add_measure
        (surfaceMeasure_integrable_of_continuousOn
          (isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain hBR')
          ((isCompact_sphere 0 R').of_isClosed_subset isClosed_frontier (frontier_ball _
            hR'_pos.ne').subset) (hsurf_cont.mono (hfr_eq ▸ subset_union_left)))
        (surfaceMeasure_integrable_of_continuousOn
          (isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain hΩ)
          (hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier
            frontier_subset_closure) (hsurf_cont.mono (hfr_eq ▸ subset_union_right)))] at hgg
      have houter_eq : (∫ y, ⟪F y, c1OutwardNormal hn₀ (ball 0 R' \ closure Ω) y⟫_ℝ
            ∂(euclideanSurfaceMeasure (ball 0 R'))) =
          ∫ y, ⟪F y, c1OutwardNormal hn₀ (ball 0 R') y⟫_ℝ ∂(euclideanSurfaceMeasure (ball 0 R')) :=
        integral_congr_ae (ae_surf fun _ hy ↦ by
          dsimp only; rw [c1OutwardNormal_sdiff_closure_outer hBR'c1 hΩc1 hcl' hy])
      have hinner_eq : (∫ y, ⟪F y, c1OutwardNormal hn₀ (ball 0 R' \ closure Ω) y⟫_ℝ
            ∂(euclideanSurfaceMeasure Ω)) = I_bdry := integral_congr_ae (ae_surf fun y hy ↦ by
        have hy_cl_sh : y ∈ S₁ := frontier_subset_closure ((frontier_sdiff_closure_of_isC1Domain
          hBRc1 hΩc1 hcl).symm ▸ Set.mem_union_right _ hy)
        dsimp only; rw [c1OutwardNormal_sdiff_closure_inner hBR'c1 hΩc1 hcl' hy,
          ← c1OutwardNormal_sdiff_closure_inner hBRc1 hΩc1 hcl hy]; dsimp only [F]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hy_cl_sh h, real_inner_smul_left,
          uGrad_mem uShell hy_cl_sh, toDualSymmL_apply, toDual_symm_apply, ← hu_eq ⟨y, hy_cl_sh⟩,
          extFrontierFun_of_mem _ hy, extFrontierFun_of_mem _ hy,
          HarmonicClosureC1Holder.normalDerivCLM_apply])
      refine ⟨hInt_div.congr_fun hdiv_eq hopen'.measurableSet, ?_⟩
      rw [setIntegral_congr_fun hopen'.measurableSet fun y hy ↦ (hdiv_eq y hy).symm, hgg,
        houter_eq, hinner_eq, add_comm]
  obtain ⟨C₀, R₀, _, _, hbd₀⟩ := hu_inf.exists_norm_le_rpow
  obtain ⟨C₁, R₁, _, _, hbd₁⟩ := hu_inf.exists_norm_fderiv_le_rpow
  have houter_tend : Tendsto (fun k : ℕ ↦ ∫ y, ⟪F y, c1OutwardNormal hn₀ (ball 0 (R + k + 1)) y⟫_ℝ
      ∂(euclideanSurfaceMeasure (ball 0 (R + k + 1)))) atTop (𝓝 0) := by
    let C_tot : ℝ := C₀ * C₁ * ((n : ℝ) * volume.real (ball (0 : Rn n) 1))
    have hpow_tend : Tendsto (fun k : ℕ ↦ C_tot * (R + k + 1) ^ (2 - (n : ℝ))) atTop (𝓝 0) := by
      have h3n : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have h1 : Tendsto (fun k : ℕ ↦ R + (k : ℝ) + 1) atTop atTop := tendsto_atTop_atTop.mpr
        fun M ↦ ⟨Nat.ceil (max (M - R) 0) + 1, fun k hk ↦ by
          have hk' : (Nat.ceil (max (M - R) 0) + 1 : ℝ) ≤ k := by exact_mod_cast hk
          linarith [Nat.le_ceil (max (M - R) 0), le_max_left (M - R) 0]⟩
      have h2 : Tendsto (fun k : ℕ ↦ (R + (k : ℝ) + 1) ^ (2 - (n : ℝ))) atTop (𝓝 0) :=
        ((tendsto_rpow_neg_atTop (by linarith : 0 < (n : ℝ) - 2)).comp h1).congr
          fun k ↦ by simp only [Function.comp_apply, neg_sub]
      simpa only [mul_zero] using h2.const_mul C_tot
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hpow_tend)
    filter_upwards [eventually_ge_atTop (Nat.ceil (max R₀ R₁) + 1)] with k hk
    let R' : ℝ := R + k + 1; have hR'_pos : 0 < R' := by positivity
    have hk' : (Nat.ceil (max R₀ R₁) + 1 : ℝ) ≤ k := by exact_mod_cast hk
    have hR₀_le : R₀ ≤ R' := by linarith [Nat.le_ceil (max R₀ R₁), le_max_left R₀ R₁]
    have hR₁_le : R₁ ≤ R' := by linarith [Nat.le_ceil (max R₀ R₁), le_max_right R₀ R₁]
    have h_ae_bd : ∀ᵐ y ∂(euclideanSurfaceMeasure (ball 0 R')), ‖⟪F y, c1OutwardNormal hn₀
        (ball 0 R') y⟫_ℝ‖ ≤ (C₀ * R' ^ (2 - (n : ℝ))) * (C₁ * R' ^ (1 - (n : ℝ))) :=
      ae_surf fun y hy ↦ by
        have hy_s : ‖y‖ = R' := by
          rw [frontier_ball _ hR'_pos.ne', mem_sphere_zero_iff_norm] at hy; exact hy
        have hy_not_S₁ : y ∉ S₁ := fun hm ↦ by
          dsimp only [S₁] at hm; have := (hsh_cl ▸ hm).1
          rw [closure_ball _ hR.ne', mem_closedBall_zero_iff] at this; linarith
        rw [show F y = u y • gradient u y by simp [F, hy_not_S₁], real_inner_smul_left, norm_mul,
          Real.norm_eq_abs]
        have hinn := (abs_real_inner_le_norm (gradient u y) (c1OutwardNormal hn₀ (ball 0 R') y)
          ).trans_eq (by rw [norm_c1OutwardNormal (isC1Domain_ball hn₀ 0 hR'_pos) hy, mul_one,
            TauCeti.norm_gradient_eq_norm_fderiv])
        exact mul_le_mul (by simpa [Real.norm_eq_abs, hy_s] using hbd₀ y (by linarith))
          (by simpa [hy_s] using hinn.trans (hbd₁ y (by linarith))) (abs_nonneg _) (by positivity)
    have hfin' := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain
      (isBoundedCkHolderDomain_ball (d := n) (by omega) le_rfl α.coe_nonneg (by linarith) hR'_pos 0)
    have hint_le :=
      norm_integral_le_of_norm_le_const (by simpa only [Measure.real_def] using h_ae_bd)
    rw [surfaceMeasure_ball_real 0 hR'_pos] at hint_le
    rw [sub_zero]
    have hpow : R' ^ (2 - (n : ℝ)) * R' ^ (1 - (n : ℝ)) * R' ^ (n - 1) = R' ^ (2 - (n : ℝ)) := by
      rw [rpow_add_eq hR'_pos (by ring : (2 - (n : ℝ)) + (1 - (n : ℝ)) = 3 - 2 * n),
        rpow_mul_nat_sub_one (by omega : 1 ≤ n) hR'_pos]; congr 1; ring
    refine hint_le.trans_eq ?_
    calc C₀ * R' ^ (2 - (n : ℝ)) * (C₁ * R' ^ (1 - (n : ℝ))) *
          ((n : ℝ) * volume.real (ball (0 : Rn n) 1) * R' ^ (n - 1))
        = C_tot * (R' ^ (2 - (n : ℝ)) * R' ^ (1 - (n : ℝ)) * R' ^ (n - 1)) := by
            dsimp [C_tot]; ring
      _ = C_tot * (R + (k : ℝ) + 1) ^ (2 - (n : ℝ)) := by rw [hpow]
  let A : ℕ → Set (Rn n) := fun k ↦ ball 0 (R + k + 1) \ closure Ω
  have hA_meas : ∀ k, MeasurableSet (A k) :=
    fun _ ↦ (isOpen_ball.sdiff isClosed_closure).measurableSet
  have hA_mono : Monotone A := fun _ _ hij ↦ sdiff_subset_sdiff_left (ball_subset_ball (by gcongr))
  have hA_union : (⋃ k : ℕ, A k) = (closure Ω)ᶜ := by
    ext y; simp only [A, mem_iUnion, Set.mem_sdiff, mem_ball_zero_iff, mem_compl_iff]
    exact ⟨fun ⟨_, _, hy⟩ ↦ hy, fun hy ↦ let ⟨k, hk⟩ := exists_nat_gt ‖y‖; ⟨k, by linarith, hy⟩⟩
  let g : Rn n → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (‖fderiv ℝ u y‖ ^ 2)
  have hg_meas : Measurable g :=
    ENNReal.continuous_ofReal.measurable.comp (((measurable_fderiv ℝ u).norm).pow_const 2)
  let rhs_k : ℕ → ℝ := fun k ↦ I_bdry + ∫ y, ⟪F y, c1OutwardNormal hn₀ (ball 0 (R + k + 1)) y⟫_ℝ
    ∂(euclideanSurfaceMeasure (ball 0 (R + k + 1)))
  have hrhs_tend : Tendsto rhs_k atTop (𝓝 I_bdry) := by
    simpa only [add_zero] using tendsto_const_nhds.add houter_tend
  have hlin_eq : (∫⁻ y in (closure Ω)ᶜ, g y) = ENNReal.ofReal I_bdry := by
    have hsup_ind : (fun y ↦ ⨆ k, (A k).indicator g y) = (closure Ω)ᶜ.indicator g := by
      funext y; by_cases hy : y ∈ (closure Ω)ᶜ
      · obtain ⟨k, hk⟩ := mem_iUnion.mp (hA_union.symm ▸ hy)
        rw [le_antisymm (iSup_le fun _ ↦ indicator_le_self _ _ _) ((indicator_of_mem (f := g)
          hk).symm.trans_le (le_iSup (fun m ↦ (A m).indicator g y) k)), indicator_of_mem hy]
      · simp [indicator_of_notMem hy, fun m ↦ indicator_of_notMem (f := g)
          fun (hm : y ∈ A m) ↦ hy hm.2]
    have h1 : (∫⁻ y in (closure Ω)ᶜ, g y) = ⨆ k, ∫⁻ y in A k, g y := by
      rw [← lintegral_indicator isClosed_closure.isOpen_compl.measurableSet, ← hsup_ind,
        lintegral_iSup (fun k ↦ hg_meas.indicator (hA_meas k)) fun i j hij y ↦ by
          by_cases hy : y ∈ A i
          · rw [indicator_of_mem hy, indicator_of_mem (hA_mono hij hy)]
          · rw [indicator_of_notMem hy]; exact bot_le]
      simp_rw [lintegral_indicator (hA_meas _)]
    have htend_rhs : Tendsto (fun k : ℕ ↦ ∫⁻ y in A k, g y) atTop (𝓝 (ENNReal.ofReal I_bdry)) := by
      have hint_eq_k : ∀ k : ℕ, (∫⁻ y in A k, g y) = ENNReal.ofReal (rhs_k k) := fun k ↦ by
        obtain ⟨hInt_k, heq_k⟩ := hshell_id (R + k + 1) (by linarith)
        dsimp only [rhs_k]; rw [← heq_k, ofReal_integral_eq_lintegral_ofReal hInt_k.integrable
          (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      simp_rw [hint_eq_k]; exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hrhs_tend
    exact h1.trans (tendsto_nhds_unique (tendsto_atTop_iSup fun _ _ hij ↦
      lintegral_mono_set (hA_mono hij)) htend_rhs)
  have hInt_ext : IntegrableOn (fun x ↦ ‖fderiv ℝ u x‖ ^ 2) (closure Ω)ᶜ volume :=
    ⟨((hu_harm.contDiffOn.continuousOn_fderiv_of_isOpen isClosed_closure.isOpen_compl
      (by norm_num)).norm.pow 2).aestronglyMeasurable isClosed_closure.isOpen_compl.measurableSet,
      by rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _), hlin_eq]
         exact ENNReal.ofReal_lt_top⟩
  refine ⟨hInt_ext, ?_⟩
  have hI_nn : 0 ≤ I_bdry := by
    rw [show rhs_k = fun k : ℕ ↦ ∫ y in A k, ‖fderiv ℝ u y‖ ^ 2 from
      funext fun k ↦ (hshell_id (R + k + 1) (by linarith)).2.symm] at hrhs_tend
    exact ge_of_tendsto hrhs_tend (Eventually.of_forall fun _ ↦
      setIntegral_nonneg (hA_meas _) fun _ _ ↦ sq_nonneg _)
  have hof := ofReal_integral_eq_lintegral_ofReal hInt_ext.integrable
    (Eventually.of_forall fun _ ↦ sq_nonneg _)
  rw [hlin_eq] at hof; have := congrArg ENNReal.toReal hof
  rwa [ENNReal.toReal_ofReal (setIntegral_nonneg isClosed_closure.isOpen_compl.measurableSet
    fun _ _ ↦ sq_nonneg _), ENNReal.toReal_ofReal hI_nn] at this

end ExteriorGreenFirstIdentity

section Witness

/- Non-degenerate witness on `B(0, 1) ⊆ ℝ³`: `uOut = S₃` on `(closure B)ᶜ` and its shell
restriction `uShell` on `B(0, 2) \ closure B` verify `greenFirstIdentity_exterior_shell` with
`uShell ≠ 0` and strictly positive exterior Dirichlet energy. -/
example {α : ℝ≥0} (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1) :
    let B : Set (EuclideanSpace ℝ (Fin 3)) := ball 0 1
    let Sh : Set (EuclideanSpace ℝ (Fin 3)) := ball 0 2 \ closure B
    ∃ (hB : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) B)
      (hSh : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Sh)
      (uShell : HolderPotential.HarmonicClosureC1Holder α Sh),
      uShell ≠ 0 ∧
      0 < ∫ x in (closure B)ᶜ, ‖fderiv ℝ (HolderPotential.laplaceFundamentalSolution 3) x‖ ^ 2 ∧
      (MeasureTheory.IntegrableOn
          (fun x ↦ ‖fderiv ℝ (HolderPotential.laplaceFundamentalSolution 3) x‖ ^ 2)
          (closure B)ᶜ volume ∧
        (∫ x in (closure B)ᶜ, ‖fderiv ℝ (HolderPotential.laplaceFundamentalSolution 3) x‖ ^ 2) =
          ∫ x, HolderPotential.extFrontierFun B (fun w ↦ uShell ⟨w.val, frontier_subset_closure
              ((HolderPotential.frontier_sdiff_closure_of_isC1Domain
                (TauCeti.PDE.isC1Domain_ball (by omega : 0 < 3) 0 two_pos)
                (HolderPotential.isC1Domain_of_isBoundedCkHolderDomain hB)
                (by rw [closure_ball _ one_ne_zero]
                    exact closedBall_subset_ball one_lt_two)).symm ▸
                  Set.mem_union_right _ w.property)⟩) x *
            HolderPotential.extFrontierFun B (fun w ↦
              HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hSh uShell
                ⟨w.val, (HolderPotential.frontier_sdiff_closure_of_isC1Domain
                  (TauCeti.PDE.isC1Domain_ball (by omega : 0 < 3) 0 two_pos)
                  (HolderPotential.isC1Domain_of_isBoundedCkHolderDomain hB)
                  (by rw [closure_ball _ one_ne_zero]
                      exact closedBall_subset_ball one_lt_two)).symm ▸
                    Set.mem_union_right _ w.property⟩) x
          ∂(TauCeti.PDE.euclideanSurfaceMeasure B)) := by
  intro B Sh
  have hB : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) B :=
    TauCeti.PDE.isBoundedCkHolderDomain_ball (by omega) le_rfl α.coe_nonneg hα₁.le one_pos 0
  have hcl : closure B ⊆ ball (0 : Rn 3) 2 :=
    (closure_ball (0 : Rn 3) one_ne_zero).symm ▸ closedBall_subset_ball one_lt_two
  have hSh := isBoundedCkHolderDomain_sdiff_closure (isBoundedCkHolderDomain_ball (d := 3)
    (by omega) le_rfl α.coe_nonneg hα₁.le two_pos 0) hB hcl
  let uOut := laplaceFundamentalSolution 3
  have hSh_cpt : IsCompact (closure Sh) := ((isCompact_closedBall (0 : Rn 3) 2).isBounded.subset
    (sdiff_subset.trans ball_subset_closedBall)).isCompact_closure
  have hSh_norm : ∀ x ∈ closure Sh, 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 := fun x hx ↦ by
    have h1 := closure_sdiff_closure_of_isC1Domain (isC1Domain_ball (by omega : 0 < 3) 0 two_pos)
      (isC1Domain_of_isBoundedCkHolderDomain hB) hcl
    change x ∈ closure (ball 0 2 \ closure B) at hx; rw [h1, closure_ball _ two_ne_zero] at hx
    exact ⟨not_lt.mp fun hlt ↦ hx.2 (mem_ball_zero_iff.mpr hlt), mem_closedBall_zero_iff.mp hx.1⟩
  have hSh_ne : ∀ x ∈ closure Sh, x ≠ 0 := fun x hx h0 ↦ by
    have hnx : ‖x‖ = 0 := by simp [h0]
    linarith [(hSh_norm x hx).1]
  have hSh_open : IsOpen Sh := isOpen_ball.sdiff isClosed_closure
  let c₃ : ℝ := ((3 : ℝ) * volume.real (ball (0 : Rn 3) 1))⁻¹
  let b_val : ℝ≥0 := NNReal.mk (4 * Real.pi)⁻¹ (by positivity)
  obtain ⟨valH, hvalH⟩ := holder_bl hSh_cpt hα₁.le
    ((analyticOnNhd_laplaceFundamentalSolution 3).continuousOn.mono hSh_ne) (B := b_val)
    (fun x hx ↦ by
      dsimp only [uOut, b_val]; rw [NNReal.coe_mk, laplaceFundamentalSolution_three, norm_neg,
        norm_inv, Real.norm_eq_abs,
        abs_of_pos (by nlinarith [(hSh_norm x hx).1, Real.pi_pos] : 0 < 4 * Real.pi * ‖x‖),
        ← one_div, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith [(hSh_norm x hx).1,
        Real.pi_pos]))
    (K := b_val) (fun x hx y hy ↦ by
      have hx1 := (hSh_norm x hx).1; have hy1 := (hSh_norm y hy).1; dsimp only [uOut, b_val]
      rw [NNReal.coe_mk, laplaceFundamentalSolution_three, laplaceFundamentalSolution_three,
        Real.norm_eq_abs, show -(4 * Real.pi * ‖x‖)⁻¹ - -(4 * Real.pi * ‖y‖)⁻¹ =
          (4 * Real.pi)⁻¹ * ((‖x‖ - ‖y‖) / (‖x‖ * ‖y‖)) by field_simp [Real.pi_ne_zero,
            (zero_lt_one.trans_le hx1).ne', (zero_lt_one.trans_le hy1).ne']; ring,
        abs_mul, abs_of_pos (by positivity), abs_div, abs_of_pos (by positivity : 0 < ‖x‖ * ‖y‖)]
      exact mul_le_mul_of_nonneg_left ((div_le_self (abs_nonneg _) (by nlinarith)).trans
        (abs_norm_sub_norm_le x y)) (by positivity))
  obtain ⟨gradH, hgradH⟩ := holder_bl hSh_cpt hα₁.le
    ((analyticOnNhd_fderiv_laplaceFundamentalSolution 3).continuousOn.mono hSh_ne)
    (B := NNReal.mk |c₃| (abs_nonneg _)) (fun x hx ↦ by
      rw [NNReal.coe_mk, norm_fderiv_laplaceFundamentalSolution (by norm_num) (hSh_ne x hx),
        show (1 - ((3 : ℕ) : ℝ)) = -2 by norm_num]
      have hp : ‖x‖ ^ (-2 : ℝ) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_nonpos one_pos (hSh_norm x hx).1 (by norm_num : (-2 : ℝ) ≤
          0)
      exact (mul_le_of_le_one_right (by positivity) hp).trans (le_abs_self _))
    (K := NNReal.mk (25 * |c₃|) (by positivity)) (fun x hx y hy ↦ by
      have ⟨hx1, hx2⟩ := hSh_norm x hx; have ⟨hy1, hy2⟩ := hSh_norm y hy
      have hsub_fd : fderiv ℝ uOut x - fderiv ℝ uOut y = c₃ • ((‖x‖ ^ (-3 : ℝ) -
          ‖y‖ ^ (-3 : ℝ)) • innerSL ℝ x + ‖y‖ ^ (-3 : ℝ) • innerSL ℝ (x - y)) := by
        dsimp only [uOut]; rw [fderiv_laplaceFundamentalSolution (by norm_num : (3 : ℕ) ≠ 2) x,
          fderiv_laplaceFundamentalSolution (by norm_num : (3 : ℕ) ≠ 2) y]
        ext v; simp; dsimp only [c₃]; ring
      have hpow_diff : |‖x‖ ^ (-3 : ℝ) - ‖y‖ ^ (-3 : ℝ)| ≤ 12 * ‖x - y‖ := by
        have hpx : 0 < ‖x‖ := by linarith
        have hpy : 0 < ‖y‖ := by linarith
        rw [show ‖x‖ ^ (-3 : ℝ) - ‖y‖ ^ (-3 : ℝ) = (‖y‖ ^ 3 - ‖x‖ ^ 3) / (‖x‖ ^ 3 * ‖y‖ ^ 3) by
            rw [Real.rpow_neg hpx.le, Real.rpow_neg hpy.le]; norm_cast
            field_simp [(pow_pos hpx 3).ne', (pow_pos hpy 3).ne'],
          abs_div, abs_of_pos (mul_pos (pow_pos hpx 3) (pow_pos hpy 3)),
          show ‖y‖ ^ 3 - ‖x‖ ^ 3 = (‖y‖ - ‖x‖) * (‖y‖ ^ 2 + ‖y‖ * ‖x‖ + ‖x‖ ^ 2) by ring, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ ‖y‖ ^ 2 + ‖y‖ * ‖x‖ + ‖x‖ ^ 2)]
        exact (div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx1)
          (one_le_pow₀ hy1))).trans ((mul_le_mul (abs_norm_sub_norm_le y x) (by nlinarith :
            ‖y‖ ^ 2 + ‖y‖ * ‖x‖ + ‖x‖ ^ 2 ≤ 12) (by positivity) (norm_nonneg _)).trans_eq
          (by rw [norm_sub_rev, mul_comm]))
      have hinner_bd : ∀ z : Rn 3, ‖innerSL ℝ z‖ ≤ ‖z‖ := fun z ↦
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg z) fun v ↦ by
          simpa [innerSL_apply_apply] using abs_real_inner_le_norm z v
      have hy3 : ‖y‖ ^ (-3 : ℝ) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_nonpos one_pos hy1 (by norm_num : (-3 : ℝ) ≤ 0)
      rw [NNReal.coe_mk, hsub_fd, norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add (b := 24 * ‖x - y‖) (d := 1 * ‖x - y‖)
          (by rw [norm_smul,
            Real.norm_eq_abs]; exact (mul_le_mul hpow_diff ((hinner_bd x).trans hx2)
            (norm_nonneg _) (by positivity)).trans_eq (by ring))
          (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
              exact (mul_le_mul hy3 (hinner_bd (x - y)) (norm_nonneg _) zero_le_one).trans_eq
                (by ring)))) (abs_nonneg _)).trans_eq (by ring))
  let uShell_c1 := ClosureC1Holder.mkOfHolder uOut valH gradH hvalH (fun x hx ↦ by
    rw [hgradH ⟨x, subset_closure (interior_subset hx)⟩]
    exact (hasFDerivAt_laplaceFundamentalSolution (by norm_num) (hSh_ne x (subset_closure
      (interior_subset hx)))).congr_fderiv (fderiv_laplaceFundamentalSolution (by norm_num) x).symm)
    (fun z hz ↦ (hz ((hSh_open.interior_eq.symm ▸ z.property) : z.val ∈ closure
        (interior Sh))).elim)
  have huShell_ext_eq : ∀ z : closure Sh, uShell_c1 z = uOut z.val := fun z ↦ by
    rw [← ClosureC1Holder.valHolder_apply, ClosureC1Holder.valHolder_mkOfHolder, hvalH]
  have huShell_harm : HarmonicOnNhd uShell_c1.extZero (interior Sh) := fun x hx ↦ by
    have hx_sh : x ∈ Sh := hSh_open.interior_eq ▸ hx
    have hev : uShell_c1.extZero =ᶠ[𝓝 x] uOut := by
      filter_upwards [hSh_open.mem_nhds hx_sh] with y hy
      rw [uShell_c1.extZero_of_mem (subset_closure hy)]; exact huShell_ext_eq ⟨y, subset_closure hy⟩
    exact (harmonicAt_congr_nhds hev).mpr
      (harmonicAt_laplaceFundamentalSolution 3 (hSh_ne x (subset_closure hx_sh)))
  let uShell := HarmonicClosureC1Holder.mkOfHarmonic uShell_c1 huShell_harm
  have huShell_ne : uShell ≠ 0 := fun h0 ↦ by
    let q : Rn 3 := EuclideanSpace.single 0 (3 / 2 : ℝ)
    have hq_norm : ‖q‖ = 3 / 2 := by simp [q, PiLp.norm_single]
    have hq_cl : q ∈ closure Sh := subset_closure ⟨by rw [mem_ball_zero_iff, hq_norm]; norm_num,
      by rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, hq_norm]; norm_num⟩
    have hv : uShell ⟨q, hq_cl⟩ = 0 := by rw [h0, HarmonicClosureC1Holder.zero_apply]
    dsimp only [uShell] at hv
    rw [HarmonicClosureC1Holder.mkOfHarmonic_apply, huShell_ext_eq] at hv
    have huq : uOut q < 0 := by
      dsimp only [uOut]; rw [laplaceFundamentalSolution_three, hq_norm]
      have : 0 < (4 * Real.pi * (3 / 2))⁻¹ := by positivity
      linarith
    linarith
  have hExt := greenFirstIdentity_exterior_shell (by omega) hα₀ hα₁ hB two_pos hcl hSh uOut uShell
    (fun x hx ↦ harmonicAt_laplaceFundamentalSolution 3 fun h0 ↦
      hx (subset_closure (by rw [h0]; exact mem_ball_self one_pos)))
    (isHarmonicAtInfinity_laplaceFundamentalSolution 3) fun z ↦ by
      dsimp only [uShell]; rw [HarmonicClosureC1Holder.mkOfHarmonic_apply]; exact huShell_ext_eq z
  have hE_pos : 0 < ∫ x in (closure B)ᶜ, ‖fderiv ℝ uOut x‖ ^ 2 := by
    let p : Rn 3 := EuclideanSpace.single 0 2; let E := ball p (1 / 2 : ℝ)
    have hp_norm : ‖p‖ = 2 := by simp [p, PiLp.norm_single]
    have hE_sub : E ⊆ (closure B)ᶜ := fun x hx hclm ↦ by
      rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at hclm
      have h2 : ‖p - x‖ < 1 / 2 := by simpa [E, mem_ball, dist_eq_norm, norm_sub_rev] using hx
      linarith [norm_sub_norm_le p x]
    let c₀ : ℝ := c₃ * (5 / 2 : ℝ) ^ (-2 : ℝ)
    have hc₃_pos : 0 < c₃ := by
      have := TauCeti.volume_real_unitBall_pos 3; dsimp only [c₃]; positivity
    have hc₀_pos : 0 < c₀ := mul_pos hc₃_pos (Real.rpow_pos_of_pos (by norm_num) _)
    have hc₀_bd : ∀ x ∈ E, c₀ ^ 2 ≤ ‖fderiv ℝ uOut x‖ ^ 2 := fun x hx ↦ by
      have hdx' : ‖p - x‖ < 1 / 2 := by simpa [dist_eq_norm, norm_sub_rev] using mem_ball.mp hx
      have hx_pos : 0 < ‖x‖ := by linarith [norm_sub_norm_le p x]
      refine sq_le_sq' (by linarith [hc₀_pos, norm_nonneg (fderiv ℝ uOut x)]) ?_
      rw [norm_fderiv_laplaceFundamentalSolution (by norm_num) (norm_pos_iff.mp hx_pos),
        show (1 - ((3 : ℕ) : ℝ)) = -2 by norm_num]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx_pos (by
        linarith [show ‖x‖ ≤ ‖x - p‖ + ‖p‖ by simpa using norm_add_le (x - p) p,
          norm_sub_rev x p]) (by norm_num)) hc₃_pos.le
    calc 0 < c₀ ^ 2 * volume.real E := mul_pos (sq_pos_of_pos hc₀_pos) (ENNReal.toReal_pos
          (isOpen_ball.measure_pos volume ⟨p, mem_ball_self (by norm_num)⟩).ne'
          measure_ball_lt_top.ne)
      _ = ∫ _ in E, c₀ ^ 2 := by simp [mul_comm]
      _ ≤ ∫ x in E, ‖fderiv ℝ uOut x‖ ^ 2 := setIntegral_mono_on
          (integrableOn_const (hs := measure_ball_lt_top.ne)) (hExt.1.mono_set hE_sub)
          measurableSet_ball hc₀_bd
      _ ≤ ∫ x in (closure B)ᶜ, ‖fderiv ℝ uOut x‖ ^ 2 := setIntegral_mono_set hExt.1
          (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hE_sub)
  exact ⟨hB, hSh, uShell, huShell_ne, hE_pos, hExt⟩

end Witness

end PaperLib.Analysis.PDE.SchauderLayerFoundation

end
