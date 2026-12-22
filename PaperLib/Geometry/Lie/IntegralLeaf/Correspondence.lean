module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Geometry.Lie.Exponential.Circle
public import TauCeti.Geometry.Lie.InvariantVectorField.Foliation
public import TauCeti.Geometry.Lie.Prod
public import TauCeti.Geometry.Lie.Subgroup.Immersed.Existence
public import TauCeti.Geometry.Lie.Subgroup.Immersed.Uniqueness
public import TauCeti.Geometry.Lie.Subgroup.SpecialLinear

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Adjoint.Representation.Differential
import TauCeti.Geometry.Manifold.Boundary.Basic
import TauCeti.Geometry.Manifold.Distribution.FlatChart
import TauCeti.Geometry.Manifold.Distribution.IntegralManifold.Overlap
import TauCeti.Geometry.Manifold.Distribution.IntegralManifold.Topology
import TauCeti.Geometry.Manifold.Immersion.Interior
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Immersion.ModelChange
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Smooth Immersed Integral Leaves and Lie Subalgebra–Subgroup Correspondence

Gluing translated flat plaques of `𝔤.mulInvariantDistribution` equips `𝔤.integralLeafSubgroup` for
any Lie subalgebra `𝔤 ≤ LeftInvariantDerivation I G` with a connected Lie group manifold structure
(`LieSubalgebra.integralLeafImmersedData`, `LieSubalgebra.integralLeafImmersedDataOfNontrivial`)
whose Lie map has range `𝔤`. Combined with Grönwall ODE uniqueness along Maurer–Cartan curves, this
gives `Ad`-invariance, `𝔤.integralLeafSubgroup = Subgroup.closure (lieExp '' 𝔤)`, uniqueness,
closed-subgroup containment, and `C(ad_𝔤) = C(Ad_{G₀})`, plus witnesses on `Circle`,
`Circle × Circle`, and `GL (Fin 2) ℝ`.

## Main declarations

* `LieSubalgebra.Ad_mem_of_mem_integralLeafSubgroup`, `LieSubalgebra.Ad_image_integralLeafSubgroup`.
* `LieSubalgebra.integralLeafImmersedData`, `LieSubalgebra.integralLeafImmersedDataOfNontrivial`,
  `LieSubalgebra.range_integralLeafImmersedData`,
  `LieSubalgebra.range_lieMapToHom_integralLeafImmersedData`.
* `LieSubalgebra.integralLeafSubgroup_bot`, `LieSubalgebra.integralLeafSubgroup_eq_closure_lieExp`,
  `LieSubalgebra.integralLeafSubgroup_mono`,
  `LieSubalgebra.eq_integralLeafSubgroup_of_range_lieMapToHom_eq`,
  `LieSubalgebra.integralLeafSubgroup_le_of_le_lieSubalgebraOfSubgroup`,
  `LieSubalgebra.integralLeafSubgroup_top`, `LieSubalgebra.forall_comp_ad_eq_iff_forall_comp_Ad_eq`.
* `LieSubalgebra.circle_integralLeafSubgroup_top`,
  `LieSubalgebra.circleProd_irrational_integralLeafSubgroup`,
  `LieSubalgebra.gl2_sl2_leaf_and_centralizer_witness`.

## References

* Lorenzo Mattioli, Adam Sawicki, *On the universality and membership problems for quantum
  gates*, arXiv:2110.04210 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Set Topology
open scoped ContDiff Manifold Pointwise

/-! ### Part 1: Smooth Immersed Lie Subgroup Presentation of the Integral Leaf -/

namespace LieSubalgebra

open TauCeti TauCeti.Lie TauCeti.Manifold

universe u v w

section IntegralLeaf

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type w} [tG : TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] ImmersedLieSubgroupData.group
  ImmersedLieSubgroupData.topologicalSpace ImmersedLieSubgroupData.normedAddCommGroup
  ImmersedLieSubgroupData.normedSpace ImmersedLieSubgroupData.finiteDimensional
  ImmersedLieSubgroupData.modelTopology ImmersedLieSubgroupData.chartedSpace
  ImmersedLieSubgroupData.lieGroup ImmersedLieSubgroupData.connectedSpace

noncomputable local instance instCompleteSpaceIntegralLeafModel : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E

local instance instIsManifoldTwoIntegralLeaf : IsManifold I (1 + 1) G :=
  inferInstanceAs (IsManifold I 2 G)

private theorem shrink_Icc_around {s₀ δ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hδ : 0 < δ) :
    ∃ a b : ℝ, a < b ∧ s₀ ∈ Icc a b ∧ Icc a b ⊆ Icc 0 1 ∧
      Icc a b ⊆ Metric.ball s₀ δ ∧ Icc a b ∈ 𝓝[Icc 0 1] s₀ := by
  rcases hs₀ with ⟨hs0, hs1⟩
  refine ⟨max 0 (s₀ - δ / 2), min 1 (s₀ + δ / 2),
    max_lt (lt_min zero_lt_one (by linarith)) (lt_min (by linarith) (by linarith)),
    ⟨max_le hs0 (by linarith), le_min hs1 (by linarith)⟩,
    fun _ hs ↦ ⟨(le_max_left 0 _).trans hs.1, hs.2.trans (min_le_left 1 _)⟩,
    fun _ hs ↦ Metric.mem_ball.mpr (abs_sub_lt_iff.mpr
      ⟨by linarith [hs.2.trans (min_le_right 1 (s₀ + δ / 2))],
       by linarith [(le_max_right 0 (s₀ - δ / 2)).trans hs.1]⟩),
    mem_nhdsWithin.mpr ⟨Ioo (s₀ - δ / 2) (s₀ + δ / 2), isOpen_Ioo, ⟨by linarith, by linarith⟩,
      fun _ hs ↦ ⟨max_le hs.2.1 (le_of_lt hs.1.1), le_min hs.2.2 (le_of_lt hs.1.2)⟩⟩⟩

private abbrev UE (d : ℕ) := ULift.{u, 0} (EuclideanSpace ℝ (Fin d))

private abbrev UH (d : ℕ) := ULift.{v, 0} (EuclideanSpace ℝ (Fin d))

private noncomputable def uliftHomeo (d : ℕ) : UH.{v} d ≃ₜ UE.{u} d :=
  Homeomorph.ulift.trans
    (LinearIsometryEquiv.ulift (R := ℝ) (E := EuclideanSpace ℝ (Fin d))).toHomeomorph.symm

private noncomputable def uliftModel (d : ℕ) : ModelWithCorners ℝ (UE.{u} d) (UH.{v} d) :=
  ModelWithCorners.ofTargetUniv ℝ (uliftHomeo.{u, v} d).toPartialEquiv rfl rfl
    (uliftHomeo.{u, v} d).continuous (uliftHomeo.{u, v} d).symm.continuous

private theorem uliftModel_boundaryless (d : ℕ) : (uliftModel.{u, v} d).Boundaryless :=
  ⟨ModelWithCorners.range_eq_target (uliftModel.{u, v} d)⟩

private theorem uliftModel_contMDiff_symm (d : ℕ) :
    ContMDiff 𝓘(ℝ, UE.{u} d) (uliftModel.{u, v} d) ∞ (uliftModel.{u, v} d).symm := by
  rw [← contMDiffOn_univ]; have hr := ModelWithCorners.range_eq_target (uliftModel.{u, v} d)
  exact (uliftModel.{u, v} d).contMDiffOn_symm.mono fun _ _ ↦ hr ▸ Set.mem_univ _

private noncomputable def tangentSubalgebra (𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)) :
    LieSubalgebra ℝ (GroupLieAlgebra I G) :=
  𝔤.map (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint).toLieHom

private theorem finrank_tangentSubalgebra (𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)) :
    Module.finrank ℝ (tangentSubalgebra (I := I) 𝔤) = Module.finrank ℝ 𝔤 :=
  (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint).toLinearEquiv.finrank_map_eq 𝔤.toSubmodule

private theorem distribution_mulInvariantFoliation_eq
    (𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)) :
    (𝔤.mulInvariantFoliation (I := I)).distribution =
      mulInvariantDistribution (tangentSubalgebra (I := I) 𝔤).toSubmodule :=
  funext 𝔤.mulInvariantFoliation_distribution

private theorem isContMDiffDistribution_tangent
    (𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)) :
    IsContMDiffDistribution I (⊤ : ℕ∞) (Module.finrank ℝ 𝔤)
      (mulInvariantDistribution (tangentSubalgebra (I := I) 𝔤).toSubmodule) := by
  rw [← finrank_tangentSubalgebra (I := I) 𝔤]
  exact isContMDiffDistribution_mulInvariantDistribution (m := (⊤ : ℕ∞)) (n := ∞) le_rfl

private theorem isInvolutiveDistribution_tangent
    (𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)) :
    IsInvolutiveDistribution I
      (mulInvariantDistribution (tangentSubalgebra (I := I) 𝔤).toSubmodule) :=
  isInvolutiveDistribution_mulInvariantDistribution fun _ hv _ hw ↦
    (tangentSubalgebra (I := I) 𝔤).lie_mem hv hw

/-- Local plaque data centered at `1 : G` for `𝔤`. -/
private structure FlatPlaque (𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)) where
  (W : Submodule ℝ E) (Φ : OpenPartialHomeomorph G E) (r : ℝ) (hr : 0 < r)
  (U₀ : TopologicalSpace.Opens (UH.{v} (Module.finrank ℝ 𝔤))) (u₀ : U₀) (f₁ : U₀ → G)
  (h1Φ : (1 : G) ∈ Φ.source) (hΦ_toFun : ContMDiffOn I 𝓘(ℝ, E) ∞ Φ Φ.source)
  hΦ_flat : ∀ y ∈ Φ.source,
    (mulInvariantDistribution (tangentSubalgebra (I := I) 𝔤).toSubmodule y).map
      (mfderiv I 𝓘(ℝ, E) Φ y).toLinearMap = W
  (hf₁_one : f₁ u₀ = 1) (hf₁_emb : Topology.IsEmbedding f₁)
  hf₁_int : let _ := uliftModel_boundaryless.{u, v} (Module.finrank ℝ 𝔤)
    IsIntegralManifold (uliftModel.{u, v} (Module.finrank ℝ 𝔤)) (⊤ : ℕ∞)
      (mulInvariantDistribution (tangentSubalgebra (I := I) 𝔤).toSubmodule) f₁
  hslice : ∀ y ∈ Φ.source, Φ y - Φ 1 ∈ W → ‖Φ y - Φ 1‖ < r → y ∈ range f₁
  hf₁_mem_leaf : ∀ u : U₀, f₁ u ∈ 𝔤.integralLeafSubgroup (I := I)

private theorem buildFlatPlaque_immersion_aux (𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G))
    {W : Submodule ℝ E} {Φ : OpenPartialHomeomorph G E} {r : ℝ}
    (hcase : I.Boundaryless ∨ Nontrivial W) (hΦ_toFun : ContMDiffOn I 𝓘(ℝ, E) ∞ Φ Φ.source)
    (hΦ_invFun : ContMDiffOn 𝓘(ℝ, E) I ∞ Φ.symm Φ.target)
    (hΦ_flat : ∀ y ∈ Φ.source, (mulInvariantDistribution
      (tangentSubalgebra (I := I) 𝔤).toSubmodule y).map (mfderiv I 𝓘(ℝ, E) Φ y).toLinearMap = W)
    (hΦ_inj : ∀ y ∈ Φ.source, Function.Injective (mfderiv I 𝓘(ℝ, E) Φ y))
    (hball : ∀ w ∈ Metric.ball (0 : W) r, Φ 1 + (w : E) ∈ Φ.target) :
    let W_ball : TopologicalSpace.Opens W := ⟨Metric.ball (0 : W) r, Metric.isOpen_ball⟩
    let f_ball : W_ball → G := fun w ↦ Φ.symm (Φ 1 + (w.val : E))
    ContMDiff 𝓘(ℝ, W) I ∞ f_ball ∧ Manifold.IsImmersion 𝓘(ℝ, W) I ∞ f_ball ∧
      ∀ w : W_ball, LinearMap.range (mfderiv 𝓘(ℝ, W) I f_ball w).toLinearMap =
        mulInvariantDistribution (tangentSubalgebra (I := I) 𝔤).toSubmodule (f_ball w) := by
  intro W_ball f_ball; let p : W → E := fun w ↦ Φ 1 + (w : E)
  have hp_sm : ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, E) ∞ p :=
    (contDiff_const.add W.subtypeL.contDiff).contMDiff
  have hf_ball_contMDiff : ContMDiff 𝓘(ℝ, W) I ∞ f_ball :=
    hΦ_invFun.comp_contMDiff (hp_sm.comp contMDiff_subtypeVal) fun w ↦ hball w.val w.property
  have hdp (y : W) : fderiv ℝ p y = W.subtypeL := (W.subtypeL.hasFDerivAt.const_add (Φ 1)).fderiv
  have hdpm (y : W) (u : TangentSpace 𝓘(ℝ, W) y) :
      mfderiv 𝓘(ℝ, W) 𝓘(ℝ, E) p y u = W.subtypeL u := by
    have h := mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply (I := 𝓘(ℝ, W)) p y u
    rw [mvfderiv_eq_fderiv, hdp, NormedSpace.fromTangentSpace_apply] at h
    exact h.symm
  have hchain_ball (w : W_ball) :
      (mfderiv I 𝓘(ℝ, E) Φ (f_ball w)).comp (mfderiv 𝓘(ℝ, W) I f_ball w) = W.subtypeL := by
    have hfw : f_ball w ∈ Φ.source := Φ.map_target (hball w.val w.property)
    have hΦ_md := (hΦ_toFun.contMDiffAt (Φ.open_source.mem_nhds hfw)).mdifferentiableAt (by simp)
    rw [← mfderiv_comp w hΦ_md ((hf_ball_contMDiff w).mdifferentiableAt (by simp)),
      show (Φ ∘ f_ball : W_ball → E) = p ∘ Subtype.val from
        funext fun y ↦ Φ.right_inv (hball y.val y.property)]
    ext v; exact (TauCeti.Manifold.mfderiv_comp_subtype_val_apply v).trans (hdpm w.val v)
  have hf_ball_inj (w : W_ball) : Function.Injective (mfderiv 𝓘(ℝ, W) I f_ball w) :=
    fun a b hab ↦ by
      have h := congrArg (mfderiv I 𝓘(ℝ, E) Φ (f_ball w)) hab
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, hchain_ball w] at h
      exact Subtype.ext h
  have hf_ball_imm : Manifold.IsImmersion 𝓘(ℝ, W) I ∞ f_ball := by
    rcases hcase with hB | hNW
    · exact ContMDiff.isImmersion_of_injective_mfderiv hf_ball_contMDiff (by simp) hf_ball_inj
    · exact isImmersion_iff_forall_isImmersionAt.mpr fun w ↦
        ContMDiffOn.isImmersionAt_of_injective_mfderiv_of_isInteriorPoint
          hf_ball_contMDiff.contMDiffOn isOpen_univ (Set.mem_univ w) (by simp)
          BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint (hf_ball_inj w)
  refine ⟨hf_ball_contMDiff, hf_ball_imm, fun w ↦ ?_⟩
  have hfw : f_ball w ∈ Φ.source := Φ.map_target (hball w.val w.property)
  apply Submodule.map_injective_of_injective (hΦ_inj (f_ball w) hfw)
  rw [hΦ_flat _ hfw, ← LinearMap.range_comp, ← ContinuousLinearMap.toLinearMap_comp, hchain_ball w]
  exact Submodule.range_subtype W

private theorem buildFlatPlaque_mem_leaf_aux (𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G))
    {W : Submodule ℝ E} {Φ : OpenPartialHomeomorph G E} {r : ℝ}
    (h1Φ : (1 : G) ∈ Φ.source) (hΦ_invFun : ContMDiffOn 𝓘(ℝ, E) I ∞ Φ.symm Φ.target)
    (hball : ∀ w ∈ Metric.ball (0 : W) r, Φ 1 + (w : E) ∈ Φ.target)
    (hf_ball_range : ∀ w : (⟨Metric.ball (0 : W) r, Metric.isOpen_ball⟩ : TopologicalSpace.Opens W),
      LinearMap.range (mfderiv 𝓘(ℝ, W) I (fun y ↦ Φ.symm (Φ 1 + (y.val : E))) w).toLinearMap =
        mulInvariantDistribution (tangentSubalgebra (I := I) 𝔤).toSubmodule
          (Φ.symm (Φ 1 + (w.val : E))))
    {w : W} (hw_ball : w ∈ Metric.ball (0 : W) r) :
    Φ.symm (Φ 1 + (w : E)) ∈ 𝔤.integralLeafSubgroup (I := I) := by
  rw [mem_integralLeafSubgroup]; let p : W → E := fun y ↦ Φ 1 + (y : E)
  let W_ball : TopologicalSpace.Opens W := ⟨Metric.ball (0 : W) r, Metric.isOpen_ball⟩
  let γ : ℝ → G := fun s ↦ Φ.symm (p (s • w))
  have hseg_mem : ∀ s ∈ Icc (0 : ℝ) 1, s • w ∈ Metric.ball (0 : W) r := fun s hs ↦ by
    have habs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
    have hw0 : ‖w‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hw_ball
    nlinarith [norm_nonneg w]
  have hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1) :=
    (hΦ_invFun.of_le (by simp)).comp (((contDiff_const.add W.subtypeL.contDiff).contMDiff.comp
      (contDiff_id.smul contDiff_const).contMDiff).contMDiffOn) fun s hs ↦ hball _ (hseg_mem s hs)
  have hγ_tan : ∀ s ∈ Icc (0 : ℝ) 1, curveVelocityWithin I γ (Icc 0 1) s ∈
      (𝔤.mulInvariantFoliation (I := I)).distribution (γ s) := by
    intro s hs; rw [distribution_mulInvariantFoliation_eq]
    let g_line : ℝ → E := fun r' ↦ p (r' • w)
    have hg_deriv : HasDerivAt g_line (w : E) s := by
      have h1 : HasDerivAt (fun r' : ℝ ↦ Φ 1 + r' • (w : E)) ((1 : ℝ) • (w : E)) s :=
        ((hasDerivAt_id s).smul_const (w : E)).const_add (Φ 1)
      rw [one_smul] at h1; simpa only [g_line, p, Submodule.coe_smul] using h1
    have hΦ_diff : MDifferentiableAt 𝓘(ℝ, E) I Φ.symm (g_line s) :=
      (hΦ_invFun.contMDiffAt (Φ.open_target.mem_nhds (hball _ (hseg_mem s hs)))).mdifferentiableAt
        (by simp)
    have huniq := uniqueDiffOn_Icc zero_lt_one s hs
    have hvel :
        curveVelocityWithin I γ (Icc 0 1) s = mfderiv 𝓘(ℝ, E) I Φ.symm (g_line s) (w : E) := by
      rw [show γ = Φ.symm ∘ g_line from rfl, curveVelocityWithin_map hΦ_diff huniq
        hg_deriv.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt,
        curveVelocityWithin_eq_derivWithin, hg_deriv.hasDerivWithinAt.derivWithin huniq]
    rw [hvel]; let w₀ : W_ball := ⟨s • w, hseg_mem s hs⟩
    rw [show γ s = (fun y : W_ball ↦ Φ.symm (Φ 1 + (y.val : E))) w₀ from rfl, ← hf_ball_range w₀]
    have hp_c1 : ContDiff ℝ 1 p := contDiff_const.add W.subtypeL.contDiff
    have hp_diff : MDifferentiableAt 𝓘(ℝ, W) 𝓘(ℝ, E) p w₀.val :=
      (hp_c1.differentiable one_ne_zero w₀.val).mdifferentiableAt
    have hdp (y : W) : fderiv ℝ p y = W.subtypeL := (W.subtypeL.hasFDerivAt.const_add (Φ 1)).fderiv
    have hdpm (y : W) (u : TangentSpace 𝓘(ℝ, W) y) :
        mfderiv 𝓘(ℝ, W) 𝓘(ℝ, E) p y u = W.subtypeL u := by
      have h := mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply (I := 𝓘(ℝ, W)) p y u
      rw [mvfderiv_eq_fderiv, hdp, NormedSpace.fromTangentSpace_apply] at h
      exact h.symm
    refine ⟨(w : TangentSpace 𝓘(ℝ, W) w₀), ?_⟩
    exact (TauCeti.Manifold.mfderiv_comp_subtype_val_apply (U := W_ball) (f := Φ.symm ∘ p)
      (w : TangentSpace 𝓘(ℝ, W) w₀)).trans
      (by rw [mfderiv_comp_apply w₀.val hΦ_diff hp_diff w, hdpm w₀.val w]; rfl)
  refine TauCeti.Foliation.JoinedByTangentCurve.sameLeaf <|
    TauCeti.Foliation.joinedByTangentCurve_iff.mpr
      ⟨γ, TauCeti.Foliation.IsLeafwisePath.of_contMDiffOn hγ_smooth hγ_tan, ?_, ?_⟩
  · simp only [γ, zero_smul, p, ZeroMemClass.coe_zero, add_zero]; exact Φ.left_inv h1Φ
  · simp only [γ, one_smul, p]

private noncomputable def buildFlatPlaque (𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G))
    (hcase : I.Boundaryless ∨ Nontrivial 𝔤) : FlatPlaque (I := I) 𝔤 := by
  classical
  let d := Module.finrank ℝ 𝔤
  let D := mulInvariantDistribution (tangentSubalgebra (I := I) 𝔤).toSubmodule
  have h1_int : I.IsInteriorPoint (1 : G) := BoundarylessManifold.isInteriorPoint
  have hex := TauCeti.IsInvolutiveDistribution.exists_flatChart (m := (⊤ : ℕ∞)) (n := ∞)
    le_top le_rfl (isInvolutiveDistribution_tangent (I := I) 𝔤)
    (isContMDiffDistribution_tangent (I := I) 𝔤) h1_int
  let e := hex.choose; let W := hex.choose_spec.choose; have hspec := hex.choose_spec.choose_spec
  have he : e ∈ IsManifold.maximalAtlas I (⊤ : ℕ∞) G := hspec.1
  have h1e : (1 : G) ∈ e.source := hspec.2.1
  have hW : Module.finrank ℝ W = d := by simpa only [d] using hspec.2.2.1
  let Φ : OpenPartialHomeomorph G E := e.trans I.interiorChart
  have hΦ_coe : (Φ : G → E) = I ∘ e := funext fun z ↦
    congrFun (ModelWithCorners.interiorChart_coe (I := I)) (e z)
  have h1Φ : (1 : G) ∈ Φ.source := by
    have hr :=
      (TauCeti.ModelWithCorners.isInteriorPoint_iff_mem_interior_range (by simp) he h1e).mp h1_int
    simpa only [Φ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_symm,
      ModelWithCorners.interiorChart_source, Set.mem_inter_iff, Set.mem_preimage] using ⟨h1e, hr⟩
  have hΦ_toFun : ContMDiffOn I 𝓘(ℝ, E) ∞ Φ Φ.source :=
    ((I.contMDiff.contMDiffOn (s := univ)).comp ((contMDiffOn_of_mem_maximalAtlas he).mono
      (fun _ hy ↦ hy.1 : Φ.source ⊆ e.source)) fun _ _ ↦ Set.mem_univ _).congr
      fun z _ ↦ congrFun hΦ_coe z
  have hΦ_invFun : ContMDiffOn 𝓘(ℝ, E) I ∞ Φ.symm Φ.target := by
    have hΦ_inv_coe : (Φ.symm : E → G) = e.symm ∘ I.symm := funext fun z ↦ by
      change e.symm (I.interiorChart.symm z) = e.symm (I.symm z)
      rw [ModelWithCorners.interiorChart_coe_symm]
    have hΦ_tgt : Φ.target ⊆ interior (range I) ∩ I.symm ⁻¹' e.target := fun z hz ↦ by
      simpa only [Φ, OpenPartialHomeomorph.trans_target, ModelWithCorners.interiorChart_target,
        ModelWithCorners.interiorChart_coe_symm] using hz
    exact ((contMDiffOn_symm_of_mem_maximalAtlas he).comp
      (I.contMDiffOn_symm.mono fun z hz ↦ interior_subset (hΦ_tgt hz).1)
      fun z hz ↦ (hΦ_tgt hz).2).congr fun z _ ↦ congrFun hΦ_inv_coe z
  have hΦ_flat : ∀ y ∈ Φ.source, (D y).map (mfderiv I 𝓘(ℝ, E) Φ y).toLinearMap = W :=
    fun y hy ↦ by rw [hΦ_coe]; exact hspec.2.2.2 y hy.1
  have hΦ_inj : ∀ y ∈ Φ.source, Function.Injective (mfderiv I 𝓘(ℝ, E) Φ y) := fun y hy ↦ by
    have hext : Φ =ᶠ[𝓝 y] e.extend I := Filter.Eventually.of_forall fun z ↦ by
      rw [congrFun hΦ_coe z]; exact congrFun (e.extend_coe (I := I)).symm z
    rw [hext.mfderiv_eq]
    exact (isInvertible_mfderiv_extend
      (IsManifold.maximalAtlas_subset_of_le (by simp) he) hy.1).injective
  let p : W → E := fun w ↦ Φ 1 + (w : E)
  have h0_mem : (0 : W) ∈ p ⁻¹' Φ.target := by
    simpa only [Set.mem_preimage, p, ZeroMemClass.coe_zero, add_zero] using Φ.map_source h1Φ
  have hex_ball : ∃ r > 0, Metric.ball (0 : W) r ⊆ p ⁻¹' Φ.target :=
    Metric.isOpen_iff.mp (Φ.open_target.preimage (continuous_const.add continuous_subtypeVal))
      0 h0_mem
  let r := hex_ball.choose; have hr : 0 < r := hex_ball.choose_spec.1
  have hball : Metric.ball (0 : W) r ⊆ p ⁻¹' Φ.target := hex_ball.choose_spec.2
  have hdim_eq : Module.finrank ℝ (UE.{u} d) = Module.finrank ℝ W := by
    have hE := (LinearIsometryEquiv.ulift (R := ℝ) (E := EuclideanSpace ℝ (Fin d))).toLinearEquiv
    rw [hE.finrank_eq, finrank_euclideanSpace_fin]; exact hW.symm
  let A : UE.{u} d ≃L[ℝ] W := (LinearEquiv.ofFinrankEq _ W hdim_eq).toContinuousLinearEquiv
  let I' := uliftModel.{u, v} d; let B : UH.{v} d → W := A ∘ I'
  let U₀ : TopologicalSpace.Opens (UH.{v} d) :=
    ⟨B ⁻¹' Metric.ball (0 : W) r, Metric.isOpen_ball.preimage (A.continuous.comp I'.continuous)⟩
  have hI'r : ∀ z : UE.{u} d, I' (I'.symm z) = z := fun z ↦
    I'.right_inv ((uliftModel_boundaryless.{u, v} d).range_eq_univ ▸ Set.mem_univ z)
  let u₀ : U₀ := ⟨I'.symm 0, by simpa only [U₀, B, TopologicalSpace.Opens.mem_mk,
    Set.mem_preimage, Function.comp_apply, hI'r 0, map_zero, Metric.mem_ball, dist_self] using hr⟩
  let f₁ : U₀ → G := fun u ↦ Φ.symm (p (B u.val))
  have hf₁_one : f₁ u₀ = 1 := by
    simp only [f₁, u₀, B, p, Function.comp_apply, hI'r 0, map_zero, ZeroMemClass.coe_zero, add_zero]
    exact Φ.left_inv h1Φ
  have hf₁_emb : Topology.IsEmbedding f₁ := by
    let q : U₀ → Φ.symm.source := fun u ↦ ⟨p (B u.val), hball u.property⟩
    have hq : Topology.IsEmbedding q :=
      (((Homeomorph.addLeft (Φ 1)).isEmbedding.comp Topology.IsEmbedding.subtypeVal).comp
        (((uliftHomeo.{u, v} d).trans A.toHomeomorph).isEmbedding.comp
          Topology.IsEmbedding.subtypeVal)).codRestrict Φ.symm.source fun u ↦ hball u.property
    exact Φ.symm.toPartialHomeomorph.isEmbedding_restrict.comp hq
  have hcaseW : I.Boundaryless ∨ Nontrivial W := hcase.imp_right fun hN ↦ by
    let _ := hN; let _ : T2Space G := I.t2Space_of_lieGroup ∞
    have _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
      finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
    have _ : FiniteDimensional ℝ 𝔤 := FiniteDimensional.finiteDimensional_submodule _
    have hpos : 0 < Module.finrank ℝ W := by rw [hW]; exact Module.finrank_pos
    exact Module.nontrivial_of_finrank_pos hpos
  obtain ⟨hf_ball_contMDiff, hf_ball_imm, hf_ball_range⟩ := buildFlatPlaque_immersion_aux (I := I)
    𝔤 hcaseW hΦ_toFun hΦ_invFun hΦ_flat hΦ_inj fun _ hw ↦ hball hw
  let W_ball : TopologicalSpace.Opens W := ⟨Metric.ball (0 : W) r, Metric.isOpen_ball⟩
  let f_ball : W_ball → G := fun w ↦ Φ.symm (p w.val)
  have _ : I'.Boundaryless := uliftModel_boundaryless.{u, v} d
  let B_open : U₀ ≃ₘ^∞⟮I', 𝓘(ℝ, W)⟯ W_ball :=
    { toFun := fun u ↦ ⟨B u.val, u.property⟩
      invFun := fun w ↦ ⟨I'.symm (A.symm w.val), by
        have hw2 : w.val ∈ Metric.ball (0 : W) r := w.property
        simpa only [U₀, B, TopologicalSpace.Opens.mem_mk, Set.mem_preimage, Function.comp_apply,
          hI'r (A.symm w.val), ContinuousLinearEquiv.apply_symm_apply] using hw2⟩
      left_inv := fun u ↦ Subtype.ext (by
        simpa only [B, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
          using I'.left_inv u.val)
      right_inv := fun w ↦ Subtype.ext (by
        simp only [B, Function.comp_apply, hI'r (A.symm w.val),
          ContinuousLinearEquiv.apply_symm_apply])
      contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff W_ball _).1
        ((A.contDiff.contMDiff.comp I'.contMDiff).comp contMDiff_subtypeVal)
      contMDiff_invFun := (TauCeti.ContMDiff.subtypeVal_comp_iff U₀ _).1
        (((uliftModel_contMDiff_symm.{u, v} d).comp A.symm.contDiff.contMDiff).comp
          contMDiff_subtypeVal) }
  have hA_range : A '' range I' = range 𝓘(ℝ, W) := by
    rw [(uliftModel_boundaryless.{u, v} d).range_eq_univ, ModelWithCorners.range_eq_univ,
      Set.image_univ]; exact A.surjective.range_eq
  have hf₁_imm : Manifold.IsImmersion I' I ∞ f₁ := isImmersion_iff_forall_isImmersionAt.mpr
    fun u ↦ isImmersionAt_comp_diffeomorph_of_image_range_eq A hA_range B_open le_rfl
      (hf_ball_imm.isImmersionAt (B_open u))
  have hf₁_int : IsIntegralManifold I' (⊤ : ℕ∞) D f₁ := by
    rw [isIntegralManifold_iff]; refine ⟨⟨u₀⟩, hf₁_imm, fun u ↦ ?_⟩
    change LinearMap.range (mfderiv I' I (f_ball ∘ B_open) u).toLinearMap = D _
    have hrange := hf_ball_range (B_open u); dsimp only [D, f_ball, p]
    have hf_md := (hf_ball_contMDiff (B_open u)).mdifferentiableAt (by simp)
    have hB_md := (B_open.contMDiff u).mdifferentiableAt (by simp)
    have hB_surj := ((B_open.isLocalDiffeomorph u).isInvertible_mfderiv (by simp)).surjective
    rw [mfderiv_comp u hf_md hB_md, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hB_surj)]; exact hrange
  have hslice : ∀ y ∈ Φ.source, Φ y - Φ 1 ∈ W → ‖Φ y - Φ 1‖ < r → y ∈ range f₁ := by
    intro y hy hsub hnorm; let w : W := ⟨Φ y - Φ 1, hsub⟩
    have hw_mem : w ∈ W_ball :=
      Metric.mem_ball.mpr (by rw [dist_zero_right]; exact (hnorm : ‖w‖ < r))
    refine ⟨B_open.symm ⟨w, hw_mem⟩, ?_⟩
    have hBsymm : B (B_open.symm ⟨w, hw_mem⟩).val = w :=
      Subtype.ext_iff.mp (B_open.apply_symm_apply ⟨w, hw_mem⟩)
    simp only [f₁, hBsymm, p, w, add_sub_cancel]; exact Φ.left_inv hy
  exact ⟨W, Φ, r, hr, U₀, u₀, f₁, h1Φ, hΦ_toFun, hΦ_flat, hf₁_one, hf₁_emb, hf₁_int, hslice,
    fun u ↦ buildFlatPlaque_mem_leaf_aux (I := I) 𝔤 h1Φ hΦ_invFun
      (fun _ hw ↦ hball hw) hf_ball_range u.property⟩

/-! #### Glued leaf topology and connectedness -/

private noncomputable def plaqueFamily {𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)}
    (P : FlatPlaque (I := I) 𝔤) (g : G) (u : P.U₀) : G := g * P.f₁ u

@[instance_reducible]
private noncomputable def leafTopology {𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)}
    (P : FlatPlaque (I := I) 𝔤) : TopologicalSpace G :=
  ⨆ g : G, TopologicalSpace.coinduced (plaqueFamily P g) inferInstance

private theorem plaqueFamily_isEmbedding {𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)}
    (P : FlatPlaque (I := I) 𝔤) (g : G) : Topology.IsEmbedding (plaqueFamily P g) :=
  let _ : ContinuousMul G := continuousMul_of_contMDiffMul I ∞
  (Homeomorph.mulLeft g).isEmbedding.comp P.hf₁_emb

private theorem plaqueFamily_injective {𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)}
    (P : FlatPlaque (I := I) 𝔤) (g : G) : Function.Injective (plaqueFamily P g) :=
  (plaqueFamily_isEmbedding P g).injective

private theorem plaqueFamily_cover {𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)}
    (P : FlatPlaque (I := I) 𝔤) (x : G) : ∃ g u, plaqueFamily P g u = x :=
  ⟨x, P.u₀, by simp only [plaqueFamily, P.hf₁_one, mul_one]⟩

private theorem plaqueFamily_isIntegralManifold
    {𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)} (P : FlatPlaque (I := I) 𝔤) (g : G) :
    let _ := uliftModel_boundaryless.{u, v} (Module.finrank ℝ 𝔤)
    IsIntegralManifold (uliftModel.{u, v} (Module.finrank ℝ 𝔤)) (⊤ : ℕ∞)
      (mulInvariantDistribution (tangentSubalgebra (I := I) 𝔤).toSubmodule)
      (plaqueFamily P g) := by
  let _ := uliftModel_boundaryless.{u, v} (Module.finrank ℝ 𝔤)
  let L_g : G ≃ₘ^∞⟮I, I⟯ G :=
    { toEquiv := Equiv.mulLeft g, contMDiff_toFun := contMDiff_mul_left
      contMDiff_invFun := contMDiff_mul_left }
  rw [isIntegralManifold_iff]
  refine ⟨⟨P.u₀⟩, P.hf₁_int.isImmersion.comp_diffeomorph L_g, fun u ↦ ?_⟩
  rw [show plaqueFamily P g = (g * ·) ∘ P.f₁ from rfl,
    mfderiv_comp u (mdifferentiableAt_mul_left (I := I))
      ((P.hf₁_int.contMDiff u).mdifferentiableAt (by simp)),
    ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp, P.hf₁_int.range_mfderiv u]
  exact map_mfderiv_mul_left_mulInvariantDistribution g (P.f₁ u)

@[instance_reducible]
private noncomputable def leafChartedSpace {𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)}
    (P : FlatPlaque (I := I) 𝔤) :
    ChartedSpace (UH.{v} (Module.finrank ℝ 𝔤)) (WithTopology G (leafTopology P)) :=
  let _ := uliftModel_boundaryless.{u, v} (Module.finrank ℝ 𝔤)
  chartedSpaceOfIntegralManifolds (m := (⊤ : ℕ∞)) (r := ∞) (plaqueFamily_isIntegralManifold P)
    le_top le_rfl (isInvolutiveDistribution_tangent (I := I) 𝔤)
    (isContMDiffDistribution_tangent (I := I) 𝔤) (plaqueFamily_injective P) (plaqueFamily_cover P)

private theorem leafChartedSpace_isManifold {𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)}
    (P : FlatPlaque (I := I) 𝔤) : let _ := leafChartedSpace P
    IsManifold (uliftModel.{u, v} (Module.finrank ℝ 𝔤)) ∞ (WithTopology G (leafTopology P)) :=
  let _ := uliftModel_boundaryless.{u, v} (Module.finrank ℝ 𝔤)
  isManifold_chartedSpaceOfIntegralManifolds (m := (⊤ : ℕ∞)) (r := ∞)
    (plaqueFamily_isIntegralManifold P) le_top le_rfl
    (isInvolutiveDistribution_tangent (I := I) 𝔤) (isContMDiffDistribution_tangent (I := I) 𝔤)
    (plaqueFamily_injective P) (plaqueFamily_cover P)

private theorem leaf_isOpenEmbedding {𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)}
    (P : FlatPlaque (I := I) 𝔤) (g : G) :
    IsOpenEmbedding (WithTopology.toTopology (leafTopology P) ∘ plaqueFamily P g) :=
  let _ := uliftModel_boundaryless.{u, v} (Module.finrank ℝ 𝔤)
  isOpenEmbedding_integral_coinduced (m := (⊤ : ℕ∞)) (r := ∞)
    (plaqueFamily_isIntegralManifold P) le_top le_rfl
    (isInvolutiveDistribution_tangent (I := I) 𝔤) (isContMDiffDistribution_tangent (I := I) 𝔤)
    (plaqueFamily_injective P) g

private theorem leaf_isIntegralManifold {𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)}
    (P : FlatPlaque (I := I) 𝔤) : let _ := leafChartedSpace P
    IsIntegralManifold (I := I) (uliftModel.{u, v} (Module.finrank ℝ 𝔤)) (⊤ : ℕ∞)
      (mulInvariantDistribution (tangentSubalgebra (I := I) 𝔤).toSubmodule)
      (WithTopology.ofTopology (t := leafTopology P)) :=
  let _ := uliftModel_boundaryless.{u, v} (Module.finrank ℝ 𝔤)
  isIntegralManifold_ofTopology (m := (⊤ : ℕ∞)) (r := ∞) (plaqueFamily_isIntegralManifold P)
    le_top le_rfl (isInvolutiveDistribution_tangent (I := I) 𝔤)
    (isContMDiffDistribution_tangent (I := I) 𝔤) (plaqueFamily_injective P) (plaqueFamily_cover P)

private theorem isOpen_leafCarrier {𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)}
    (P : FlatPlaque (I := I) 𝔤) : IsOpen (WithTopology.toTopology (leafTopology P) ''
      (𝔤.integralLeafSubgroup (I := I) : Set G)) := by
  rw [WithTopology.isOpen_iff, Set.preimage_image_eq _ (WithTopology.toTopology_injective _)]
  change IsOpen[⨆ g : G, TopologicalSpace.coinduced (plaqueFamily P g) inferInstance]
    (𝔤.integralLeafSubgroup (I := I) : Set G)
  rw [isOpen_iSup_iff]; intro g; rw [isOpen_coinduced]
  by_cases hg : g ∈ 𝔤.integralLeafSubgroup (I := I)
  · convert isOpen_univ using 1; ext u; simp only [Set.mem_preimage, SetLike.mem_coe, Set.mem_univ,
      iff_true, plaqueFamily]; exact (𝔤.integralLeafSubgroup (I := I)).mul_mem hg (P.hf₁_mem_leaf u)
  · convert isOpen_empty using 1; ext u; simp only [Set.mem_preimage, SetLike.mem_coe,
      Set.mem_empty_iff_false, iff_false, plaqueFamily]; intro hmem
    have hmem' := (𝔤.integralLeafSubgroup (I := I)).mul_mem hmem
      ((𝔤.integralLeafSubgroup (I := I)).inv_mem (P.hf₁_mem_leaf u))
    rw [mul_inv_cancel_right] at hmem'; exact hg hmem'

private noncomputable def leafOpen {𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)}
    (P : FlatPlaque (I := I) 𝔤) : TopologicalSpace.Opens (WithTopology G (leafTopology P)) :=
  ⟨WithTopology.toTopology (leafTopology P) '' (𝔤.integralLeafSubgroup (I := I) : Set G),
    isOpen_leafCarrier P⟩

private theorem continuousOn_toTopology_of_tangent
    {𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)} (P : FlatPlaque (I := I) 𝔤)
    {γ : ℝ → G} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1))
    (htan : ∀ s ∈ Icc (0 : ℝ) 1, curveVelocityWithin I γ (Icc 0 1) s ∈
      mulInvariantDistribution (tangentSubalgebra (I := I) 𝔤).toSubmodule (γ s)) :
    ContinuousOn (WithTopology.toTopology (leafTopology P) ∘ γ) (Icc 0 1) := by
  have _ : Nonempty P.U₀ := ⟨P.u₀⟩; intro s₀ hs₀
  let g₀ := γ s₀; let η : ℝ → G := fun s ↦ g₀⁻¹ * γ s
  have hη : ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Icc 0 1) :=
    (contMDiff_mul_left (I := I) (n := 1)).comp_contMDiffOn hγ
  have hη_tan : ∀ s ∈ Icc (0 : ℝ) 1, curveVelocityWithin I η (Icc 0 1) s ∈
      mulInvariantDistribution (tangentSubalgebra (I := I) 𝔤).toSubmodule (η s) := fun s hs ↦ by
    rw [show η = (g₀⁻¹ * ·) ∘ γ from rfl, curveVelocityWithin_map (mdifferentiableAt_mul_left
      (I := I)) (uniqueDiffOn_Icc zero_lt_one s hs) ((hγ.mdifferentiableOn one_ne_zero) s hs)]
    dsimp only [Function.comp_apply]
    rw [← map_mfderiv_mul_left_mulInvariantDistribution g₀⁻¹ (γ s)]
    exact Submodule.mem_map_of_mem (htan s hs)
  have hηs₀ : η s₀ = 1 := inv_mul_cancel g₀
  have hη_cont : ContinuousWithinAt η (Icc 0 1) s₀ := hη.continuousOn s₀ hs₀
  have hΦ_at := P.Φ.continuousOn.continuousAt (P.Φ.open_source.mem_nhds (hηs₀ ▸ P.h1Φ))
  have hΦ_cont : ContinuousWithinAt (fun s ↦ P.Φ (η s) - P.Φ 1) (Icc 0 1) s₀ :=
    (hΦ_at.comp_continuousWithinAt hη_cont).sub continuousWithinAt_const
  have h0_ball : P.Φ (η s₀) - P.Φ 1 ∈ Metric.ball 0 P.r := by
    rw [hηs₀, sub_self, Metric.mem_ball, dist_self]; exact P.hr
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp (Filter.inter_mem
    (hη_cont.preimage_mem_nhdsWithin (P.Φ.open_source.mem_nhds (hηs₀ ▸ P.h1Φ)))
    (hΦ_cont.preimage_mem_nhdsWithin (Metric.isOpen_ball.mem_nhds h0_ball)))
  obtain ⟨a, b, hab, hs₀ab, hab01, hab_ball, hIcc_nhds⟩ := shrink_Icc_around hs₀ hδ
  have hη_src : ∀ s ∈ Icc a b, η s ∈ P.Φ.source := fun s hs ↦ (hδ_sub ⟨hab_ball hs, hab01 hs⟩).1
  let _ : IsClosed (P.W : Set E) := P.W.isClosed_of_finiteDimensional
  let q : E →L[ℝ] E ⧸ P.W := P.W.mkQL
  have hderiv : ∀ u ∈ Icc a b, HasDerivWithinAt (q ∘ P.Φ ∘ η) 0 (Icc a b) u := fun u hu ↦ by
    have hΦ_diff : MDifferentiableAt I 𝓘(ℝ, E) P.Φ (η u) :=
      (P.hΦ_toFun.contMDiffAt (P.Φ.open_source.mem_nhds (hη_src u hu))).mdifferentiableAt (by simp)
    have hmem' : (mfderiv I 𝓘(ℝ, E) P.Φ (η u) (curveVelocityWithin I η (Icc 0 1) u) : E) ∈ P.W := by
      rw [← P.hΦ_flat (η u) (hη_src u hu)]
      exact ⟨curveVelocityWithin I η (Icc 0 1) u, hη_tan u (hab01 hu), rfl⟩
    have hmem : mvfderiv I P.Φ (η u) (curveVelocityWithin I η (Icc 0 1) u) ∈ P.W := by
      rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
      exact hmem'
    have hq0 : q (mvfderiv I P.Φ (η u) (curveVelocityWithin I η (Icc 0 1) u)) = 0 := by
      rw [Submodule.mkQL_apply, Submodule.mkQ_apply]
      exact (Submodule.Quotient.mk_eq_zero P.W).mpr hmem
    have hc := (q.hasFDerivAt.comp_hasDerivWithinAt u (hasDerivWithinAt_comp_curve hΦ_diff
      (hasMFDerivWithinAt_curveVelocityWithin
        ((hη.mdifferentiableOn one_ne_zero) u (hab01 hu))))).mono hab01
    simpa only [Function.comp_def, hq0] using hc
  have hconst := constant_of_derivWithin_zero (fun u hu ↦ (hderiv u hu).differentiableWithinAt)
    (fun u hu ↦ (hderiv u (Ico_subset_Icc_self hu)).derivWithin
      (uniqueDiffOn_Icc hab u (Ico_subset_Icc_self hu)))
  have hrange : ∀ s ∈ Icc a b, γ s ∈ range (plaqueFamily P g₀) := fun s hs ↦ by
    have hW_mem : P.Φ (η s) - P.Φ 1 ∈ P.W := by
      rw [← Submodule.Quotient.mk_eq_zero P.W, ← Submodule.mkQ_apply, ← Submodule.mkQL_apply,
        map_sub, sub_eq_zero]
      simpa only [Function.comp_apply, hηs₀] using (hconst s hs).trans (hconst s₀ hs₀ab).symm
    have hnorm_lt : ‖P.Φ (η s) - P.Φ 1‖ < P.r := by
      simpa only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] using
        (hδ_sub ⟨hab_ball hs, hab01 hs⟩).2
    obtain ⟨u, hu⟩ := P.hslice (η s) (hη_src s hs) hW_mem hnorm_lt
    exact ⟨u, by simp only [plaqueFamily, hu, g₀, η, mul_inv_cancel_left]⟩
  let u_fn : ℝ → P.U₀ := fun s ↦ Function.invFun (plaqueFamily P g₀) (γ s)
  have hu_eq : ∀ s ∈ Icc a b, plaqueFamily P g₀ (u_fn s) = γ s :=
    fun s hs ↦ Function.invFun_eq (hrange s hs)
  have hu_cont : ContinuousWithinAt u_fn (Icc 0 1) s₀ := by
    rw [(plaqueFamily_isEmbedding P g₀).continuousWithinAt_iff]
    exact (hγ.continuousOn s₀ hs₀).congr_of_eventuallyEq
      (Filter.eventually_of_mem hIcc_nhds hu_eq) (hu_eq s₀ hs₀ab)
  exact ((leaf_isOpenEmbedding P g₀).continuous.continuousAt.comp_continuousWithinAt
    hu_cont).congr_of_eventuallyEq
    (Filter.eventually_of_mem hIcc_nhds fun s hs ↦ (congrArg _ (hu_eq s hs)).symm)
    (congrArg _ (hu_eq s₀ hs₀ab)).symm

private theorem connectedSpace_leafOpen
    {𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)} (P : FlatPlaque (I := I) 𝔤) :
    ConnectedSpace (leafOpen P) := by
  let _ := leafChartedSpace P; let toL := WithTopology.toTopology (leafTopology P)
  let x₁ : leafOpen P := ⟨toL 1, 1, (𝔤.integralLeafSubgroup (I := I)).one_mem, rfl⟩
  suffices hjoined : ∀ y : leafOpen P, Joined x₁ y from
    @PathConnectedSpace.connectedSpace _ _ ⟨⟨x₁⟩, fun x y ↦ (hjoined x).symm.trans (hjoined y)⟩
  have key : ∀ y z : G, (𝔤.mulInvariantFoliation (I := I)).SameLeaf y z →
      JoinedIn (toL '' (𝔤.mulInvariantFoliation (I := I)).leaf y) (toL y) (toL z) :=
    fun y z hyz ↦ by
      refine Foliation.SameLeaf.induction_on hyz (fun y z hrel ↦ ?_)
        (fun y ↦ JoinedIn.refl ⟨y, (𝔤.mulInvariantFoliation (I := I)).mem_leaf_self y, rfl⟩)
        (fun y z hyz' ih ↦ (Foliation.leaf_eq_of_mem (Foliation.mem_leaf.mpr hyz')) ▸ ih.symm)
        (fun y z w hyz' _ ihyz ihzw ↦
          ihyz.trans ((Foliation.leaf_eq_of_mem (Foliation.mem_leaf.mpr hyz')) ▸ ihzw))
      obtain ⟨γ, hγ_path, rfl, rfl⟩ := Foliation.joinedByTangentCurve_iff.mp hrel
      obtain ⟨hγ, htan⟩ := Foliation.isLeafwisePath_iff.mp hγ_path
      refine JoinedIn.ofLine (continuousOn_toTopology_of_tangent P hγ fun s hs ↦ by
        simpa only [← distribution_mulInvariantFoliation_eq] using htan s hs) rfl rfl ?_
      rintro _ ⟨t, ht, rfl⟩; exact ⟨γ t, Foliation.mem_leaf.mpr
        (Foliation.sameLeaf_of_contMDiffOn_of_tangent hγ htan (left_mem_Icc.mpr zero_le_one) ht),
        rfl⟩
  intro y; obtain ⟨g, hg, hy⟩ := y.property
  have hjoin : JoinedIn (leafOpen P : Set (WithTopology G (leafTopology P))) (toL 1) (toL g) := by
    have h := key 1 g ((mem_integralLeafSubgroup 𝔤 g).mp hg)
    rwa [← coe_integralLeafSubgroup 𝔤] at h
  convert hjoin.joined_subtype using 1; exact Subtype.ext hy.symm

/-! #### Adjoint invariance of `𝔤` along `𝔤.integralLeafSubgroup` via Grönwall ODE uniqueness -/

private noncomputable def adjointStabilizer [T2Space G]
    (𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)) : Subgroup G where
  carrier := {h : G | ∀ Y ∈ 𝔤, Ad (I := I) h Y ∈ 𝔤}
  one_mem' := fun Y hY ↦ by simpa [map_one] using hY
  mul_mem' := fun {a b} ha hb Y hY ↦ by
    rw [map_mul]; exact ha _ (hb Y hY)
  inv_mem' := fun {a} ha Y hY ↦ by
    have _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
      finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
    have _ : FiniteDimensional ℝ 𝔤 := FiniteDimensional.finiteDimensional_submodule _
    let L : 𝔤 →ₗ[ℝ] 𝔤 :=
      { toFun := fun Z ↦ ⟨Ad (I := I) a Z.val, ha Z.val Z.property⟩
        map_add' := fun Z₁ Z₂ ↦ Subtype.ext (map_add _ Z₁.val Z₂.val)
        map_smul' := fun c Z ↦ Subtype.ext (map_smul _ c Z.val) }
    have hLinj : Function.Injective L := fun _ _ hZ ↦
      Subtype.ext ((Ad (I := I) a).toLinearEquiv.injective (congrArg Subtype.val hZ))
    obtain ⟨Z, hZ⟩ := LinearMap.injective_iff_surjective.mp hLinj ⟨Y, hY⟩
    have hZa : Ad (I := I) a Z.val = Y := congrArg Subtype.val hZ
    simpa only [map_inv, LieEquiv.inv_eq_symm, ← hZa, (Ad (I := I) a).symm_apply_apply]
      using Z.property

private theorem continuousOn_leftMaurerCartanCurve [T2Space G] {η : ℝ → G}
    (hη : ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Icc 0 1)) :
    ContinuousOn (fun t ↦
      (leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := I) (G := G)).symm
        (mfderiv I I ((η t)⁻¹ * ·) (η t) (curveVelocityWithin I η (Icc 0 1) t))) (Icc 0 1) := by
  let eIso := leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := I) (G := G)
  have hV : ContinuousOn (curveVelocityLiftWithin I η (Icc 0 1)) (Icc 0 1) :=
    ContMDiffOn.continuousOn_curveVelocityLiftWithin hη (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn
  let liftInv : ℝ → TangentBundle I G := fun t ↦ TotalSpace.mk' E (η t)⁻¹ 0
  have hzero_sec :
      ContMDiff I I.tangent 0 (fun g : G ↦ (TotalSpace.mk' E g 0 : TangentBundle I G)) :=
    contMDiff_zeroSection ℝ (TangentSpace I : G → Type _)
  have hInv : ContinuousOn liftInv (Icc 0 1) :=
    hzero_sec.continuous.comp_continuousOn
      ((contMDiff_inv I ∞).continuous.comp_continuousOn hη.continuousOn)
  let F : ℝ → TangentBundle I G := fun t ↦ (tangentMap% (fun p : G × G ↦ p.1 * p.2))
    ((equivTangentBundleProd I G I G).symm (liftInv t, curveVelocityLiftWithin I η (Icc 0 1) t))
  have hF : ContinuousOn F (Icc 0 1) :=
    (contMDiff_tangentMap_mul_prod (I := I) (G := G) (m := 0) (n := ∞)
      (by simp)).continuous.comp_continuousOn (hInv.prodMk hV)
  have hmk_congr : ∀ (g₁ g₂ : G), g₁ = g₂ → ∀ (v : E),
      (TotalSpace.mk' E g₁ v : TangentBundle I G) = TotalSpace.mk' E g₂ v := by
    rintro _ _ rfl _; rfl
  have hF_eq : ∀ t, F t = TotalSpace.mk' E (1 : G)
      (mfderiv I I ((η t)⁻¹ * ·) (η t) (curveVelocityWithin I η (Icc 0 1) t)) := fun t ↦ by
    dsimp only [F, liftInv]; rw [curveVelocityLiftWithin_apply, tangentMap_mul_prod_apply]
    simp only [map_zero, zero_add]; exact hmk_congr _ _ (inv_mul_cancel (η t)) _
  let eTriv := trivializationAt E (TangentSpace I) (1 : G)
  have htriv_cont : ContinuousOn (fun t ↦ (eTriv (F t)).2) (Icc 0 1) := continuousOn_snd.comp
    (eTriv.continuousOn.comp hF fun t _ ↦ by
      rw [eTriv.mem_source, hF_eq t]; exact mem_baseSet_trivializationAt E _ (1 : G))
    (fun _ _ ↦ Set.mem_univ _)
  have htriv_eq : ∀ t, (eTriv (F t)).2 =
      mfderiv I I ((η t)⁻¹ * ·) (η t) (curveVelocityWithin I η (Icc 0 1) t) := fun t ↦ by
    rw [hF_eq t]
    have h := Trivialization.continuousLinearMapAt_apply_of_mem ℝ eTriv
      (mem_baseSet_trivializationAt E _ (1 : G))
      (mfderiv I I ((η t)⁻¹ * ·) (η t) (curveVelocityWithin I η (Icc 0 1) t))
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core
      (mem_chart_source H (1 : G))] at h
    exact h.symm.trans ((tangentBundleCore I G).coordChange_self
      (achart H (1 : G)) 1 (mem_chart_source H (1 : G)) _)
  exact eIso.symm.continuous.comp_continuousOn (htriv_cont.congr fun t _ ↦ (htriv_eq t).symm)

private theorem quotAdjointCurve_one_eq_zero [T2Space G]
    (𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G))
    {η : ℝ → G} (hη : ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Icc 0 1)) (hη0 : η 0 = 1)
    (hη_tan : ∀ s ∈ Icc (0 : ℝ) 1, curveVelocityWithin I η (Icc 0 1) s ∈
      mulInvariantDistribution (tangentSubalgebra (I := I) 𝔤).toSubmodule (η s)) :
    ∀ Y ∈ 𝔤, Ad (I := I) (η 1) Y ∈ 𝔤 := by
  let V := LeftInvariantDerivation I G
  let Ad_c := continuousAdjointRepresentation (I := I) (G := G)
  have _ : FiniteDimensional ℝ V :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : IsClosed (𝔤.toSubmodule : Set V) := 𝔤.toSubmodule.isClosed_of_finiteDimensional
  let q : V →L[ℝ] V ⧸ 𝔤.toSubmodule := 𝔤.toSubmodule.mkQL
  let Φ : ℝ → 𝔤 →L[ℝ] V ⧸ 𝔤.toSubmodule := fun t ↦ q.comp ((Ad_c (η t)).comp 𝔤.toSubmodule.subtypeL)
  let eIso := leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := I) (G := G)
  let eLie := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  let W_fn : ℝ → V := fun t ↦
    eIso.symm (mfderiv I I ((η t)⁻¹ * ·) (η t) (curveVelocityWithin I η (Icc 0 1) t))
  have hW_mem : ∀ t ∈ Icc (0 : ℝ) 1, W_fn t ∈ 𝔤 := fun t ht ↦ by
    have h1 := leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply_eq_lieEquiv_apply
      (I := I) (G := G) (W_fn t)
    dsimp only at h1
    have he_eq : (eLie (W_fn t) : GroupLieAlgebra I G) =
        mfderiv I I ((η t)⁻¹ * ·) (η t) (curveVelocityWithin I η (Icc 0 1) t) :=
      (congrArg (fun x : E ↦ (x : GroupLieAlgebra I G)) h1).symm.trans (eIso.apply_symm_apply _)
    have hmemS : eLie (W_fn t) ∈ tangentSubalgebra (I := I) 𝔤 := by
      change (eLie (W_fn t) : GroupLieAlgebra I G) ∈ (tangentSubalgebra (I := I) 𝔤).toSubmodule
      rw [he_eq]; exact mem_mulInvariantDistribution_iff.mp (hη_tan t ht)
    obtain ⟨Z, hZ, hZe⟩ := hmemS; exact (eLie.injective hZe.symm) ▸ hZ
  have hW_cmp := isCompact_Icc.image_of_continuousOn (continuousOn_leftMaurerCartanCurve hη)
  obtain ⟨M, hM_bound⟩ := hW_cmp.isBounded.exists_norm_le
  have hM_nonneg : 0 ≤ M :=
    (norm_nonneg (W_fn 0)).trans (hM_bound (W_fn 0) ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩)
  let ad_clm : V →L[ℝ] (V →L[ℝ] V) := LinearMap.toContinuousLinearMap
    { toFun := fun W ↦ LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ V W)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  let adSub (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 𝔤 →L[ℝ] 𝔤 := LinearMap.toContinuousLinearMap
    { toFun := fun Y ↦ ⟨⁅W_fn t, Y.val⁆, 𝔤.lie_mem (hW_mem t ht) Y.property⟩
      map_add' := fun _ _ ↦ Subtype.ext (lie_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (lie_smul _ _ _) }
  let C : ℝ := ‖ad_clm‖ * M
  let Φ' : ℝ → 𝔤 →L[ℝ] V ⧸ 𝔤.toSubmodule :=
    fun t ↦ if ht : t ∈ Icc (0 : ℝ) 1 then (Φ t).comp (adSub t ht) else 0
  have hΦ_cont : ContinuousOn Φ (Icc 0 1) :=
    (((ContinuousLinearMap.compL ℝ 𝔤 V (V ⧸ 𝔤.toSubmodule) q).comp
      ((ContinuousLinearMap.compL ℝ 𝔤 V V).flip
        𝔤.toSubmodule.subtypeL)).continuous).comp_continuousOn
      ((contMDiff_continuousAdjointRepresentation (I := I) (G := G)).continuous.comp_continuousOn
        hη.continuousOn)
  have hΦ0 : Φ 0 = 0 := by
    ext Y
    simp only [Φ, hη0, ContinuousLinearMap.comp_apply, map_one, one_apply_eq_self, zero_apply]
    exact (Submodule.Quotient.mk_eq_zero 𝔤.toSubmodule).mpr Y.property
  have hderiv : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt Φ (Φ' t) (Ici t) t := fun t ht ↦ by
    have ht01 : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht; simp only [Φ', ht01, ↓reduceDIte]
    let ξ : ℝ → G := fun s ↦ (η t)⁻¹ * η s
    have hξ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 ξ (Icc 0 1) :=
      (contMDiff_mul_left (I := I) (n := 1)).comp_contMDiffOn hη
    have hξ_t : ξ t = 1 := inv_mul_cancel (η t)
    have hξ_vel : (curveVelocityWithin I ξ (Icc 0 1) t : E) = (eLie (W_fn t) : E) := by
      rw [show ξ = ((η t)⁻¹ * ·) ∘ η from rfl, curveVelocityWithin_map
        (mdifferentiableAt_mul_left (I := I)) (uniqueDiffOn_Icc zero_lt_one t ht01)
        ((hη.mdifferentiableOn one_ne_zero) t ht01)]
      have h1 := leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply_eq_lieEquiv_apply
        (I := I) (G := G) (W_fn t)
      dsimp only at h1; rw [← h1]; exact (eIso.apply_symm_apply _).symm
    have hξ_mf : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I ξ (Icc 0 1) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (show TangentSpace I (ξ t) from (eLie (W_fn t) : E))) := by
      have hm := hasMFDerivWithinAt_curveVelocityWithin ((hξ.mdifferentiableOn one_ne_zero) t ht01)
      rwa [show curveVelocityWithin I ξ (Icc 0 1) t =
        (show TangentSpace I (ξ t) from (eLie (W_fn t) : E)) from hξ_vel] at hm
    have hAd_deriv : HasDerivWithinAt (fun s ↦ Ad_c (ξ s)) (ad_clm (W_fn t)) (Icc 0 1) t := by
      have hc := hasDerivWithinAt_comp_curve ((contMDiff_continuousAdjointRepresentation (I := I)
        (G := G)).mdifferentiable (by simp) (ξ t)) hξ_mf
      refine hc.congr_deriv ?_
      rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
      have h_one : ∀ g₀ : G, g₀ = 1 → mfderiv I 𝓘(ℝ, V →L[ℝ] V) Ad_c g₀
          (show TangentSpace I g₀ from (eLie (W_fn t) : E)) = ad_clm (W_fn t) := by
        rintro _ rfl
        have hmf := mfderiv_continuousAdjointRepresentation_one (I := I) (G := G) (W_fn t)
        dsimp only at hmf
        have hpt : (show TangentSpace I (1 : G) from (eLie (W_fn t) : E)) =
            pointDerivationEquivTangentSpace (I := I) 1 BoundarylessManifold.isInteriorPoint
              (LeftInvariantDerivation.evalAt 1 (W_fn t)) := by
          rw [← leftInvariantDerivationEquivGroupLieAlgebra_apply,
            ← leftInvariantDerivationLieEquivGroupLieAlgebra_apply]
        rw [hpt]; exact hmf
      exact h_one (ξ t) hξ_t
    let L_t : (V →L[ℝ] V) →L[ℝ] (𝔤 →L[ℝ] V ⧸ 𝔤.toSubmodule) :=
      ((ContinuousLinearMap.compL ℝ 𝔤 V (V ⧸ 𝔤.toSubmodule) q).comp
        ((ContinuousLinearMap.compL ℝ 𝔤 V V).flip 𝔤.toSubmodule.subtypeL)).comp
        ((ContinuousLinearMap.compL ℝ V V V) (Ad_c (η t)))
    have hΦ_eq : ∀ s, Φ s = L_t (Ad_c (ξ s)) := fun s ↦ by
      ext Y; change q (Ad_c (η s) Y.val) = q ((Ad_c (η t) * Ad_c (ξ s)) Y.val)
      rw [← map_mul Ad_c, mul_inv_cancel_left]
    have hL_eq : L_t (ad_clm (W_fn t)) = (Φ t).comp (adSub t ht01) := by
      apply ContinuousLinearMap.ext; intro Y
      change q (Ad_c (η t) ⁅W_fn t, Y.val⁆) = q (Ad_c (η t) ⁅W_fn t, Y.val⁆); rfl
    have hΦ_deriv :=
      (L_t.hasFDerivAt.comp_hasDerivWithinAt t hAd_deriv).congr (fun s _ ↦ hΦ_eq s) (hΦ_eq t)
    exact (hL_eq ▸ hΦ_deriv).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, ht.2, fun _ hs ↦ ⟨ht.1.trans hs.2, hs.1.le⟩⟩)
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖Φ' t‖ ≤ C * ‖Φ t‖ := fun t ht ↦ by
    have ht01 : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht; simp only [Φ', ht01, ↓reduceDIte]
    have had_bound : ‖adSub t ht01‖ ≤ C :=
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg ad_clm) hM_nonneg) fun Y ↦ by
        have hW_le : ‖W_fn t‖ ≤ M := hM_bound (W_fn t) ⟨t, ht01, rfl⟩
        calc ‖adSub t ht01 Y‖ = ‖ad_clm (W_fn t) Y.val‖ := rfl
          _ ≤ ‖ad_clm (W_fn t)‖ * ‖Y.val‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖ad_clm‖ * ‖W_fn t‖) * ‖Y.val‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖ad_clm‖ * M) * ‖Y‖ := by gcongr; exact le_rfl
    exact ((Φ t).opNorm_comp_le _).trans (by rw [mul_comm C]; gcongr)
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := Φ) (f' := Φ')
    hΦ_cont hderiv hΦ0 hbound 1 (right_mem_Icc.mpr zero_le_one)
  intro Y hY; have hqY : q (Ad (I := I) (η 1) Y) = 0 := by
    have h1 : q (Ad_c (η 1) Y) = 0 := ContinuousLinearMap.ext_iff.mp hzero ⟨Y, hY⟩
    simpa only [Ad_c, continuousAdjointRepresentation_apply] using h1
  exact (Submodule.Quotient.mk_eq_zero 𝔤.toSubmodule).mp hqY

/-- The adjoint action of any element of `𝔤.integralLeafSubgroup` preserves `𝔤`. -/
theorem Ad_mem_of_mem_integralLeafSubgroup (𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G))
    {g : G} (hg : g ∈ 𝔤.integralLeafSubgroup (I := I))
    {X : LeftInvariantDerivation I G} (hX : X ∈ 𝔤) : Ad (I := I) g X ∈ 𝔤 := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞; let H_stab := adjointStabilizer (I := I) 𝔤
  let R : G → G → Prop := fun x y ↦ x⁻¹ * y ∈ H_stab
  have hR_equiv : Equivalence R :=
    ⟨fun x ↦ by simp [R, H_stab.one_mem],
     fun {x y} h ↦ by simpa [R, mul_inv_rev] using H_stab.inv_mem h,
     fun {x y z} hxy hyz ↦ by simpa [R, mul_assoc] using H_stab.mul_mem hxy hyz⟩
  suffices hrel : ∀ x y, (𝔤.mulInvariantFoliation (I := I)).JoinedByTangentCurve x y → R x y by
    have hmem : 1⁻¹ * g ∈ H_stab :=
      Foliation.sameLeaf_le hR_equiv hrel 1 g ((mem_integralLeafSubgroup 𝔤 g).mp hg)
    rw [inv_one, one_mul] at hmem; exact hmem X hX
  intro x y hxy
  obtain ⟨γ, hγ_path, rfl, rfl⟩ := Foliation.joinedByTangentCurve_iff.mp hxy
  obtain ⟨hγ, htan⟩ := Foliation.isLeafwisePath_iff.mp hγ_path
  refine quotAdjointCurve_one_eq_zero 𝔤 ((contMDiff_mul_left (I := I) (n := 1)).comp_contMDiffOn hγ)
    (inv_mul_cancel (γ 0)) fun s hs ↦ ?_
  rw [curveVelocityWithin_map (mdifferentiableAt_mul_left (I := I))
    (uniqueDiffOn_Icc zero_lt_one s hs) ((hγ.mdifferentiableOn one_ne_zero) s hs)]
  dsimp only [Function.comp_apply]
  rw [← map_mfderiv_mul_left_mulInvariantDistribution (γ 0)⁻¹ (γ s)]
  exact Submodule.mem_map_of_mem
    (by simpa only [← distribution_mulInvariantFoliation_eq] using htan s hs)

/-- The adjoint action of any element of `𝔤.integralLeafSubgroup` maps `𝔤` onto `𝔤`. -/
theorem Ad_image_integralLeafSubgroup (𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G))
    {g : G} (hg : g ∈ 𝔤.integralLeafSubgroup (I := I)) :
    Ad (I := I) g '' (𝔤 : Set (LeftInvariantDerivation I G)) = 𝔤 := by
  ext X; constructor
  · rintro ⟨Y, hY, rfl⟩; exact 𝔤.Ad_mem_of_mem_integralLeafSubgroup hg hY
  · intro hX
    have hg_inv := (𝔤.integralLeafSubgroup (I := I)).inv_mem hg
    refine ⟨Ad (I := I) g⁻¹ X, 𝔤.Ad_mem_of_mem_integralLeafSubgroup hg_inv hX, ?_⟩
    rw [map_inv, LieEquiv.inv_eq_symm]; exact (Ad (I := I) g).apply_symm_apply X

private theorem tangentAd_mem_of_mem_integralLeafSubgroup
    {𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)}
    {g : G} (hg : g ∈ 𝔤.integralLeafSubgroup (I := I))
    {v : GroupLieAlgebra I G} (hv : v ∈ (tangentSubalgebra (I := I) 𝔤).toSubmodule) :
    tangentAd (I := I) g v ∈ (tangentSubalgebra (I := I) 𝔤).toSubmodule := by
  obtain ⟨X, hX, rfl⟩ := hv
  exact ⟨Ad (I := I) g X, 𝔤.Ad_mem_of_mem_integralLeafSubgroup hg hX,
    leftInvariantDerivationLieEquivGroupLieAlgebra_Ad g X⟩

/-! #### Horizontal lifting, smooth group operations, and `ImmersedLieSubgroupData` -/

private noncomputable def leafMap {𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)}
    (P : FlatPlaque (I := I) 𝔤) (x : leafOpen P) : G := WithTopology.ofTopology x.val

private theorem leafMap_injective {𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)}
    (P : FlatPlaque (I := I) 𝔤) : Function.Injective (leafMap P) :=
  (WithTopology.ofTopology_injective _).comp Subtype.val_injective

private theorem leafMap_mem {𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)}
    (P : FlatPlaque (I := I) 𝔤) (x : leafOpen P) :
    leafMap P x ∈ 𝔤.integralLeafSubgroup (I := I) := by
  obtain ⟨g, hg, hgx⟩ := x.property
  simpa only [leafMap, ← hgx, WithTopology.ofTopology_toTopology, SetLike.mem_coe] using hg

private theorem leafMap_isImmersion {𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)}
    (P : FlatPlaque (I := I) 𝔤) :
    let _ := leafChartedSpace P; let _ := leafChartedSpace_isManifold P
    Manifold.IsImmersion (uliftModel.{u, v} (Module.finrank ℝ 𝔤)) I ∞ (leafMap P) := by
  let _ := leafChartedSpace P; let _ := leafChartedSpace_isManifold P
  let I' := uliftModel.{u, v} (Module.finrank ℝ 𝔤)
  rw [isImmersion_iff_forall_isImmersionAt]; intro x
  exact TauCeti.isImmersionAt_comp_isLocalDiffeomorphAt (J := I)
    (M := WithTopology G (leafTopology P)) (N := G)
    (f := WithTopology.ofTopology (t := leafTopology P))
    (TauCeti.isLocalDiffeomorph_subtype_val (I := I') (n := ∞) (U := leafOpen P) x)
    ((leaf_isIntegralManifold P).isImmersion.isImmersionAt x.val)

private theorem leafMap_range_mfderiv {𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)}
    (P : FlatPlaque (I := I) 𝔤) (x : leafOpen P) :
    let _ := leafChartedSpace P; let _ := leafChartedSpace_isManifold P
    LinearMap.range (mfderiv (uliftModel.{u, v} (Module.finrank ℝ 𝔤)) I (leafMap P) x).toLinearMap =
      mulInvariantDistribution (tangentSubalgebra (I := I) 𝔤).toSubmodule (leafMap P x) := by
  let _ := leafChartedSpace P; let _ := leafChartedSpace_isManifold P
  let I' := uliftModel.{u, v} (Module.finrank ℝ 𝔤)
  exact ((TauCeti.isLocalDiffeomorph_subtype_val (I := I') (n := ∞)
    (U := leafOpen P) x).range_mfderiv_comp (g := WithTopology.ofTopology (t := leafTopology P))
    (by simp)).trans ((leaf_isIntegralManifold P).range_mfderiv x.val)

private theorem continuous_of_isHorizontalMap_comp
    {𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)} (P : FlatPlaque (I := I) 𝔤)
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
    {h : N → leafOpen P} (hdiff : MDifferentiable J I (leafMap P ∘ h))
    (hhor : IsHorizontalMap J
      (mulInvariantDistribution (tangentSubalgebra (I := I) 𝔤).toSubmodule) (leafMap P ∘ h)) :
    Continuous h := by
  let _ := leafChartedSpace P; have _ : Nonempty P.U₀ := ⟨P.u₀⟩
  rw [continuous_iff_continuousAt]; intro p₀
  let g₀ := leafMap P (h p₀); let ν : N → G := fun p ↦ g₀⁻¹ * leafMap P (h p)
  have hν_diff : MDifferentiable J I ν :=
    fun p ↦ (mdifferentiableAt_mul_left (I := I)).comp p (hdiff p)
  have hν_hor : IsHorizontalMap J
      (mulInvariantDistribution (tangentSubalgebra (I := I) 𝔤).toSubmodule) ν := by
    rw [isHorizontalMap_iff_range_mfderiv_le]; intro p
    rw [show ν = (g₀⁻¹ * ·) ∘ (leafMap P ∘ h) from rfl,
      mfderiv_comp p (mdifferentiableAt_mul_left (I := I)) (hdiff p),
      ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp]
    exact (Submodule.map_mono (isHorizontalMap_iff_range_mfderiv_le.mp hhor p)).trans
      (map_mfderiv_mul_left_mulInvariantDistribution g₀⁻¹ (leafMap P (h p))).le
  have hν0 : ν p₀ = 1 := inv_mul_cancel g₀
  have hDp : ∀ z ∈ P.Φ.source,
      (mulInvariantDistribution (tangentSubalgebra (I := I) 𝔤).toSubmodule z).map
        (mvfderiv I P.Φ z).toLinearMap ≤ P.W := fun z hz ↦ by
    rw [Submodule.map_mvfderiv, P.hΦ_flat z hz]
    rintro _ ⟨v, hv, rfl⟩
    change NormedSpace.fromTangentSpace (𝕜 := ℝ) (P.Φ z) v ∈ P.W
    rwa [NormedSpace.fromTangentSpace_apply]
  have hev_sub := hν_hor.eventually_sub_mem hν_diff.mdifferentiableOn isOpen_univ
    (P.hΦ_toFun.mdifferentiableOn (by simp)) P.Φ.open_source P.W.isClosed_of_finiteDimensional
    hDp (Set.mem_univ p₀) (hν0 ▸ P.h1Φ)
  have hev_src : ∀ᶠ p in 𝓝 p₀, ν p ∈ P.Φ.source :=
    (hν_diff p₀).continuousAt.preimage_mem_nhds (P.Φ.open_source.mem_nhds (hν0 ▸ P.h1Φ))
  have hΦν_cont : ContinuousAt (fun p ↦ P.Φ (ν p) - P.Φ 1) p₀ :=
    ((P.Φ.continuousOn.continuousAt (P.Φ.open_source.mem_nhds (hν0 ▸ P.h1Φ))).comp
      (hν_diff p₀).continuousAt).sub continuousAt_const
  have h0_ball : P.Φ (ν p₀) - P.Φ 1 ∈ Metric.ball 0 P.r := by
    rw [hν0, sub_self, Metric.mem_ball, dist_self]; exact P.hr
  have hev_norm : ∀ᶠ p in 𝓝 p₀, ‖P.Φ (ν p) - P.Φ 1‖ < P.r := by
    filter_upwards [hΦν_cont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds h0_ball)] with p hp
    simpa only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] using hp
  have hev_range : ∀ᶠ p in 𝓝 p₀, leafMap P (h p) ∈ range (plaqueFamily P g₀) := by
    filter_upwards [hev_sub, hev_src, hev_norm] with p hpW hpsrc hpnorm
    obtain ⟨u, hu⟩ := P.hslice (ν p) hpsrc (by simpa only [hν0] using hpW) hpnorm
    exact ⟨u, by simp only [plaqueFamily, hu, g₀, ν, mul_inv_cancel_left]⟩
  let u_fn : N → P.U₀ := fun p ↦ Function.invFun (plaqueFamily P g₀) (leafMap P (h p))
  have hu_eq : ∀ᶠ p in 𝓝 p₀, plaqueFamily P g₀ (u_fn p) = leafMap P (h p) :=
    hev_range.mono fun _ hp ↦ Function.invFun_eq hp
  have hu_cont : ContinuousAt u_fn p₀ := by
    rw [(plaqueFamily_isEmbedding P g₀).continuousAt_iff]
    exact (hdiff p₀).continuousAt.congr_of_eventuallyEq hu_eq
  have hval_cont : ContinuousAt (fun p ↦ (h p).val) p₀ :=
    ((leaf_isOpenEmbedding P g₀).continuous.continuousAt.comp hu_cont).congr_of_eventuallyEq (by
      filter_upwards [hu_eq] with p hp
      simp only [Function.comp_apply, hp, leafMap, WithTopology.toTopology_ofTopology])
  exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hval_cont

private theorem contMDiff_of_isHorizontalMap_comp
    {𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)} (P : FlatPlaque (I := I) 𝔤)
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ F' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    {h : N → leafOpen P} (hdiff : ContMDiff J I ∞ (leafMap P ∘ h))
    (hhor : IsHorizontalMap J
      (mulInvariantDistribution (tangentSubalgebra (I := I) 𝔤).toSubmodule) (leafMap P ∘ h)) :
    let _ := leafChartedSpace P; ContMDiff J (uliftModel.{u, v} (Module.finrank ℝ 𝔤)) ∞ h := by
  dsimp only; let _ := leafChartedSpace P; let _ := leafChartedSpace_isManifold P
  have _ : IsManifold J 1 N := IsManifold.of_le (show (1 : ℕ∞ω) ≤ ∞ by norm_num)
  have hcont := continuous_of_isHorizontalMap_comp P (hdiff.mdifferentiable (by simp)) hhor
  exact fun p ↦ (ContMDiffAt.iff_comp_isImmersionAt
    ((leafMap_isImmersion P).isImmersionAt (h p))).mpr ⟨hcont.continuousAt, hdiff p⟩

@[instance_reducible]
private noncomputable def leafGroup {𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)}
    (P : FlatPlaque (I := I) 𝔤) : Group (leafOpen P) where
  one := ⟨WithTopology.toTopology (leafTopology P) 1, 1,
    (𝔤.integralLeafSubgroup (I := I)).one_mem, rfl⟩
  mul x y := ⟨WithTopology.toTopology (leafTopology P) (leafMap P x * leafMap P y), _,
    SetLike.mem_coe.mpr
      ((𝔤.integralLeafSubgroup (I := I)).mul_mem (leafMap_mem P x) (leafMap_mem P y)), rfl⟩
  inv x := ⟨WithTopology.toTopology (leafTopology P) (leafMap P x)⁻¹, _,
    SetLike.mem_coe.mpr ((𝔤.integralLeafSubgroup (I := I)).inv_mem (leafMap_mem P x)), rfl⟩
  mul_assoc _ _ _ := leafMap_injective P (mul_assoc _ _ _)
  one_mul _ := leafMap_injective P (one_mul _)
  mul_one _ := leafMap_injective P (mul_one _)
  inv_mul_cancel _ := leafMap_injective P (inv_mul_cancel _)

private theorem leafOpen_lieGroup
    {𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)} (P : FlatPlaque (I := I) 𝔤) :
    let _ := leafChartedSpace P; let _ := leafGroup P
    LieGroup (uliftModel.{u, v} (Module.finrank ℝ 𝔤)) ∞ (leafOpen P) := by
  let _ := leafChartedSpace P; let _ := leafChartedSpace_isManifold P; let _ := leafGroup P
  let I' := uliftModel.{u, v} (Module.finrank ℝ 𝔤)
  let S_tan := (tangentSubalgebra (I := I) 𝔤).toSubmodule
  have hsm : ContMDiff I' I ∞ (leafMap P) := (leafMap_isImmersion P).contMDiff
  have hmd := hsm.mdifferentiable (by simp)
  have hmul : ContMDiff (I'.prod I') I' ∞ (fun p : leafOpen P × leafOpen P ↦ p.1 * p.2) := by
    refine contMDiff_of_isHorizontalMap_comp P
      ((hsm.comp contMDiff_fst).mul (hsm.comp contMDiff_snd)) ?_
    rw [isHorizontalMap_iff]; intro p v
    let g₁ := leafMap P p.1; let g₂ := leafMap P p.2
    let v₁ := mfderiv I' I (leafMap P) p.1 (v : UE _ × UE _).1
    let v₂ := mfderiv I' I (leafMap P) p.2 (v : UE _ × UE _).2
    change mfderiv (I'.prod I') I (fun q : leafOpen P × leafOpen P ↦ leafMap P q.1 * leafMap P q.2)
      p v ∈ mulInvariantDistribution S_tan (g₁ * g₂)
    have hp_md := ((hsm.comp contMDiff_fst).prodMk (hsm.comp contMDiff_snd)).mdifferentiable
      (by simp) p
    have hder : mfderiv (I'.prod I') I
        (fun q : leafOpen P × leafOpen P ↦ leafMap P q.1 * leafMap P q.2) p v =
        mfderiv (I.prod I) I (fun r : G × G ↦ r.1 * r.2) (g₁, g₂)
          (mfderiv (I'.prod I') (I.prod I) (Prod.map (leafMap P) (leafMap P)) p v) :=
      congrArg (· v) (mfderiv_comp (I' := I.prod I) p
        ((contMDiff_mul I ∞).mdifferentiable (by simp) (g₁, g₂)) hp_md)
    have hprod : mfderiv (I'.prod I') (I.prod I) (Prod.map (leafMap P) (leafMap P)) p v =
        (v₁, v₂) := by rw [mfderiv_prodMap (hmd p.1) (hmd p.2)]; rfl
    have hmul_der :
        mfderiv (I.prod I) I (fun r : G × G ↦ r.1 * r.2) (g₁, g₂) (v₁, v₂) =
          mfderiv I I (· * g₂) g₁ v₁ + mfderiv I I (g₁ * ·) g₂ v₂ :=
      congrArg (fun z : TangentBundle I G ↦ z.snd) (tangentMap_mul_prod_apply (I := I)
        (⟨g₁, v₁⟩ : TangentBundle I G) (⟨g₂, v₂⟩ : TangentBundle I G))
    rw [hder, hprod]
    change (mfderiv (I.prod I) I (fun r : G × G ↦ r.1 * r.2) (g₁, g₂)) (v₁, v₂) ∈ _
    rw [hmul_der]; refine Submodule.add_mem _ ?_ ?_
    · have hv1 : v₁ ∈ mulInvariantDistribution S_tan g₁ := by
        dsimp only [g₁, S_tan]; rw [← leafMap_range_mfderiv P p.1]; exact ⟨_, rfl⟩
      obtain ⟨w₁, hw₁, hw₁_eq⟩ := mem_mulInvariantDistribution.mp hv1
      rw [← hw₁_eq, mfderiv_mul_right_mulInvariantVectorField, ← tangentAd_apply]
      exact mulInvariantVectorField_mem_mulInvariantDistribution
        (tangentAd_mem_of_mem_integralLeafSubgroup
          ((𝔤.integralLeafSubgroup (I := I)).inv_mem (leafMap_mem P p.2)) hw₁) _
    · have hv2 : v₂ ∈ mulInvariantDistribution S_tan g₂ := by
        dsimp only [g₂, S_tan]; rw [← leafMap_range_mfderiv P p.2]; exact ⟨_, rfl⟩
      rw [← map_mfderiv_mul_left_mulInvariantDistribution g₁ g₂]
      exact Submodule.mem_map_of_mem hv2
  have hinv : ContMDiff I' I' ∞ (fun x : leafOpen P ↦ x⁻¹) := by
    refine contMDiff_of_isHorizontalMap_comp P hsm.inv ?_; rw [isHorizontalMap_iff]; intro x v
    let g := leafMap P x
    have hv' : mfderiv I' I (leafMap P) x v ∈ mulInvariantDistribution S_tan g := by
      dsimp only [g, S_tan]; rw [← leafMap_range_mfderiv P x]; exact ⟨v, rfl⟩
    obtain ⟨w, hw, hw_eq⟩ := mem_mulInvariantDistribution.mp hv'
    have hinv_md : MDiff (fun z : G ↦ z⁻¹) := (contMDiff_inv I ∞).mdifferentiable (by simp)
    have hcomp : mfderiv I' I (leafMap P ∘ fun y : leafOpen P ↦ y⁻¹) x v =
        mfderiv I I (fun z : G ↦ z⁻¹) g (mulInvariantVectorField w g) := by
      rw [show (leafMap P ∘ fun y : leafOpen P ↦ y⁻¹) = (fun z : G ↦ z⁻¹) ∘ leafMap P from rfl,
        mfderiv_comp x (hinv_md g) (hmd x), ContinuousLinearMap.comp_apply, hw_eq]
    change mfderiv I' I (leafMap P ∘ fun y : leafOpen P ↦ y⁻¹) x v ∈
      mulInvariantDistribution S_tan g⁻¹
    rw [hcomp]; let c_g := conjDiffeomorph (I := I) (n := 1) g
    have hfun : (fun z : G ↦ z⁻¹) ∘ (fun y : G ↦ g * y) =
        (fun y : G ↦ g⁻¹ * y) ∘ c_g ∘ (fun z : G ↦ z⁻¹) := funext fun y ↦ by simp [c_g, mul_assoc]
    have h1 : mfderiv I I (fun z : G ↦ z⁻¹) g (mulInvariantVectorField w g) =
        mfderiv I I (fun y : G ↦ g⁻¹ * y) 1 (tangentAd (I := I) g (-w)) := by
      have hL := mfderiv_comp_apply_of_eq (1 : G) (hinv_md g)
        (mdifferentiableAt_mul_left (I := I)) (mul_one g) w
      have hconj_at : MDiffAt c_g ((fun z : G ↦ z⁻¹) 1) := by
        simpa only [inv_one] using c_g.mdifferentiable (by simp) 1
      have hR1 := mfderiv_comp_apply_of_eq (1 : G)
        (mdifferentiableAt_mul_left (I := I) (a := g⁻¹) (b := 1)) (hconj_at.comp 1 (hinv_md 1))
        (by simp only [Function.comp_apply, inv_one, c_g, conjDiffeomorph_apply,
          mul_one, mul_inv_cancel]) w
      have hR2 := mfderiv_comp_apply_of_eq (1 : G) (c_g.mdifferentiable (by simp) 1)
        (hinv_md 1) inv_one w
      have hcongr := congrArg (fun φ : G → G ↦ mfderiv I I φ 1 w) hfun
      have hinv1 : mfderiv I I (fun z : G ↦ z⁻¹) 1 w = (-w : TangentSpace I (1 : G)⁻¹) :=
        GroupLieAlgebra.mfderiv_inv_one_apply w
      change mfderiv I I (fun z : G ↦ z⁻¹) g (mfderiv I I (g * ·) 1 w) = _
      rw [← hL, hcongr, hR1, hR2, hinv1, tangentAd_apply, adjointContinuousLinearMap_apply]
    rw [h1]; exact mulInvariantVectorField_mem_mulInvariantDistribution
      (tangentAd_mem_of_mem_integralLeafSubgroup (leafMap_mem P x) (Submodule.neg_mem _ hw)) _
  exact { contMDiff_mul := hmul, contMDiff_inv := hinv }

private noncomputable def buildImmersedData
    (𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)) (hcase : I.Boundaryless ∨ Nontrivial 𝔤) :
    TauCeti.Lie.ImmersedLieSubgroupData I (𝔤.integralLeafSubgroup (I := I)) :=
  let P := buildFlatPlaque (I := I) 𝔤 hcase
  let _ := leafChartedSpace P; let _ := leafChartedSpace_isManifold P
  let _ := leafGroup P; let _ := leafOpen_lieGroup P
  let _ : ConnectedSpace (leafOpen P) := connectedSpace_leafOpen P
  { X := leafOpen P, E' := UE.{u} (Module.finrank ℝ 𝔤), H' := UH.{v} (Module.finrank ℝ 𝔤)
    I' := uliftModel.{u, v} (Module.finrank ℝ 𝔤)
    toHom := { toFun := leafMap P, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    injective := leafMap_injective P
    range_eq := by
      ext g; refine ⟨?_, fun hg ↦ ⟨⟨WithTopology.toTopology (leafTopology P) g, g, hg, rfl⟩,
        WithTopology.ofTopology_toTopology (leafTopology P) g⟩⟩
      rintro ⟨x, rfl⟩; exact leafMap_mem P x
    isImmersion := leafMap_isImmersion P }

private theorem range_lieMapToHom_buildImmersedData
    (𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)) (hcase : I.Boundaryless ∨ Nontrivial 𝔤) :
    (buildImmersedData (I := I) 𝔤 hcase).lieMapToHom.range = 𝔤 := by
  let P := buildFlatPlaque (I := I) 𝔤 hcase
  let _ := leafChartedSpace P; let _ := leafChartedSpace_isManifold P
  let _ := leafGroup P; let _ := leafOpen_lieGroup P
  let d := buildImmersedData (I := I) 𝔤 hcase
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have _ : BoundarylessManifold d.I' d.X := ContMDiffMul.boundarylessManifold
  let _ : T2Space d.X := d.I'.t2Space_of_lieGroup ∞
  let eG := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  have hle : d.lieMapToHom.range ≤ 𝔤 := by
    rintro _ ⟨Y, rfl⟩
    have hcoe : (d.toContMDiffMonoidMorphism : d.X → G) = d.toHom :=
      funext d.toContMDiffMonoidMorphism_apply
    have hmap : eG (d.lieMapToHom Y) = mfderiv d.I' I d.toHom 1
        (leftInvariantDerivationLieEquivGroupLieAlgebra (I := d.I') (G := d.X)
          BoundarylessManifold.isInteriorPoint Y) := by
      rw [ImmersedLieSubgroupData.lieMapToHom_apply,
        leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap, hcoe]
    have hmem : eG (d.lieMapToHom Y) ∈ (tangentSubalgebra (I := I) 𝔤).toSubmodule := by
      rw [hmap]
      have hrange : LinearMap.range (mfderiv d.I' I d.toHom 1).toLinearMap =
          mulInvariantDistribution (tangentSubalgebra (I := I) 𝔤).toSubmodule 1 := by
        have hr := leafMap_range_mfderiv P (1 : leafOpen P)
        have h1 : leafMap P (1 : leafOpen P) = 1 := rfl; rw [h1] at hr; exact hr
      rw [← mulInvariantDistribution_one (S := (tangentSubalgebra (I := I) 𝔤).toSubmodule),
        ← hrange]
      exact ⟨_, rfl⟩
    obtain ⟨Z, hZ, hZe⟩ := hmem; exact (eG.injective hZe.symm) ▸ hZ
  have _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have _ : FiniteDimensional ℝ (LeftInvariantDerivation d.I' d.X) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have _ : FiniteDimensional ℝ 𝔤.toSubmodule := FiniteDimensional.finiteDimensional_submodule _
  have hfin :
      Module.finrank ℝ d.lieMapToHom.range.toSubmodule = Module.finrank ℝ 𝔤.toSubmodule := by
    change Module.finrank ℝ d.lieMapToHom.range = Module.finrank ℝ 𝔤
    rw [(d.lieMapToHom.equivRangeOfInjective d.injective_lieMapToHom).toLinearEquiv.symm.finrank_eq,
      finrank_leftInvariantDerivation_eq_modelVectorSpace (I := d.I') (G := d.X)
        BoundarylessManifold.isInteriorPoint]
    exact (LinearIsometryEquiv.ulift (R := ℝ)
      (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ 𝔤)))).toLinearEquiv.finrank_eq.trans
      (finrank_euclideanSpace_fin (𝕜 := ℝ))
  exact LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_eq hle hfin)

/-- The integral leaf subgroup `𝔤.integralLeafSubgroup` equipped with its canonical connected
immersed Lie subgroup presentation over a boundaryless model. -/
noncomputable def integralLeafImmersedData [I.Boundaryless]
    (𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)) :
    TauCeti.Lie.ImmersedLieSubgroupData I (𝔤.integralLeafSubgroup (I := I)) :=
  buildImmersedData (I := I) 𝔤 (Or.inl inferInstance)

/-- Canonical connected immersed Lie subgroup presentation of `𝔤.integralLeafSubgroup` when `𝔤` is
nontrivial, without boundaryless hypothesis on `I`. -/
noncomputable def integralLeafImmersedDataOfNontrivial
    (𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)) [Nontrivial 𝔤] :
    TauCeti.Lie.ImmersedLieSubgroupData I (𝔤.integralLeafSubgroup (I := I)) :=
  buildImmersedData (I := I) 𝔤 (Or.inr inferInstance)

/-- The presenting homomorphism of `LieSubalgebra.integralLeafImmersedData` has image
`𝔤.integralLeafSubgroup`. -/
@[simp] theorem range_integralLeafImmersedData [I.Boundaryless]
    (𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)) :
    MonoidHom.range (𝔤.integralLeafImmersedData (I := I)).toHom =
      𝔤.integralLeafSubgroup (I := I) := (𝔤.integralLeafImmersedData (I := I)).range_eq

/-- The differential of `LieSubalgebra.integralLeafImmersedData` has range equal to `𝔤`. -/
@[simp] theorem range_lieMapToHom_integralLeafImmersedData [I.Boundaryless]
    (𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)) :
    (𝔤.integralLeafImmersedData (I := I)).lieMapToHom.range = 𝔤 :=
  range_lieMapToHom_buildImmersedData (I := I) 𝔤 (Or.inl inferInstance)

/-! ### Part 2: Subalgebra–Subgroup Correspondence and Centralizer Correspondence -/

/-- The integral leaf of the trivial Lie subalgebra `⊥` is the trivial subgroup `⊥`. -/
theorem integralLeafSubgroup_bot :
    (⊥ : LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroup (I := I) = ⊥ := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞; rw [Subgroup.eq_bot_iff_forall]; intro g hg
  rw [mem_integralLeafSubgroup] at hg
  let F_bot := (⊥ : LieSubalgebra ℝ (LeftInvariantDerivation I G)).mulInvariantFoliation (I := I)
  suffices hrel : ∀ x y : G, F_bot.JoinedByTangentCurve x y → x = y from
    (Foliation.sameLeaf_le eq_equivalence hrel 1 g hg).symm
  intro x y hxy
  obtain ⟨γ, hγ_path, rfl, rfl⟩ := Foliation.joinedByTangentCurve_iff.mp hxy
  obtain ⟨hγ, htan⟩ := Foliation.isLeafwisePath_iff.mp hγ_path
  have hzero : ∀ s ∈ Icc (0 : ℝ) 1, curveVelocityWithin I γ (Icc 0 1) s = 0 := fun s hs ↦ by
    have hmem := htan s hs; rw [LieSubalgebra.mulInvariantFoliation_distribution] at hmem
    have hbot : ((⊥ : LieSubalgebra ℝ (LeftInvariantDerivation I G)).map
        (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint).toLieHom).toSubmodule = ⊥ := by
      ext v; simp [eq_comm]
    rw [hbot] at hmem
    obtain ⟨w, hw, hw_eq⟩ := TauCeti.mem_mulInvariantDistribution.mp
      (hmem : curveVelocityWithin I γ (Icc 0 1) s ∈
        mulInvariantDistribution (⊥ : Submodule ℝ (GroupLieAlgebra I G)) (γ s))
    rw [Submodule.mem_bot] at hw; rw [← hw_eq, hw, mulInvariantVectorField_zero]; rfl
  let S_eq : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | γ s = γ 0}
  have hS_open : IsOpen ((Subtype.val : Icc (0 : ℝ) 1 → ℝ) ⁻¹' S_eq) := by
    rw [isOpen_iff_mem_nhds]; rintro ⟨s₀, hs₀⟩ hs₀_eq
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hγ.continuousOn s₀ hs₀).preimage_mem_nhdsWithin
        ((isOpen_extChartAt_source (I := I) (γ s₀)).mem_nhds (mem_extChartAt_source (γ s₀))))
    obtain ⟨a, b, hab, hs₀ab, hab01, hab_ball, hIcc_nhds⟩ := shrink_Icc_around hs₀ hδ
    have hab_src : ∀ s ∈ Icc a b, γ s ∈ (extChartAt I (γ s₀)).source :=
      fun s hs ↦ hδ_sub ⟨hab_ball hs, hab01 hs⟩
    have hderiv : ∀ u ∈ Icc a b, HasDerivWithinAt (extChartAt I (γ s₀) ∘ γ) 0 (Icc a b) u :=
      fun u hu ↦ by
        have hc := hasDerivWithinAt_comp_curve
          (mdifferentiableAt_extChartAt (extChartAt_source I (γ s₀) ▸ hab_src u hu))
          (hasMFDerivWithinAt_curveVelocityWithin ((hγ.mdifferentiableOn one_ne_zero) u (hab01 hu)))
        rw [hzero u (hab01 hu), map_zero] at hc; exact hc.mono hab01
    have hconst := constant_of_derivWithin_zero (fun u hu ↦ (hderiv u hu).differentiableWithinAt)
      (fun u hu ↦ (hderiv u (Ico_subset_Icc_self hu)).derivWithin
        (uniqueDiffOn_Icc hab u (Ico_subset_Icc_self hu)))
    obtain ⟨u, hu_open, hs₀u, hu_sub⟩ := mem_nhdsWithin.mp hIcc_nhds
    filter_upwards [(hu_open.preimage continuous_subtypeVal).mem_nhds hs₀u] with ⟨s, hs⟩ hsu
    have hsab : s ∈ Icc a b := hu_sub ⟨hsu, hs⟩
    exact ⟨hs, ((extChartAt I (γ s₀)).injOn (hab_src s hsab) (hab_src s₀ hs₀ab)
      ((hconst s hsab).trans (hconst s₀ hs₀ab).symm)).trans hs₀_eq.2⟩
  have hS_closed : IsClosed ((Subtype.val : Icc (0 : ℝ) 1 → ℝ) ⁻¹' S_eq) := by
    have hpre : ((Subtype.val : Icc (0 : ℝ) 1 → ℝ) ⁻¹' S_eq) =
        (Icc (0 : ℝ) 1).domRestrict γ ⁻¹' {γ 0} := by
      ext ⟨s, hs⟩; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hs, h⟩⟩
    exact hpre ▸
      isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.mp hγ.continuousOn)
  have _ : ConnectedSpace (Icc (0 : ℝ) 1) := Subtype.connectedSpace
    ⟨(isConnected_Icc zero_le_one).nonempty, (isConnected_Icc zero_le_one).isPreconnected⟩
  have hS_univ : ((Subtype.val : Icc (0 : ℝ) 1 → ℝ) ⁻¹' S_eq) = univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩
      ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, left_mem_Icc.mpr zero_le_one, rfl⟩
  exact (Set.eq_univ_iff_forall.mp hS_univ ⟨1, right_mem_Icc.mpr zero_le_one⟩).2.symm

section Correspondence

variable [T2Space G]

/-- **Subalgebra–subgroup correspondence:**
the integral leaf subgroup of `𝔤` equals the subgroup algebraically generated by `lieExp '' 𝔤`. -/
theorem integralLeafSubgroup_eq_closure_lieExp (𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)) :
    𝔤.integralLeafSubgroup (I := I) =
      Subgroup.closure (lieExp (I := I) '' (𝔤 : Set (LeftInvariantDerivation I G))) := by
  by_cases hbot : 𝔤 = ⊥
  · subst hbot; rw [integralLeafSubgroup_bot, LieSubalgebra.bot_coe, Set.image_singleton,
      lieExp_zero, Subgroup.closure_singleton_one]
  · have _ : Nontrivial 𝔤 := by
      rw [nontrivial_iff]; obtain ⟨x, hx⟩ : ∃ x : LeftInvariantDerivation I G, x ∈ 𝔤 ∧ x ≠ 0 := by
        by_contra h; push Not at h
        exact hbot (by ext x; exact ⟨fun hx ↦ h x hx, fun hx ↦ hx ▸ 𝔤.zero_mem⟩)
      exact ⟨⟨x, hx.1⟩, 0, fun h0 ↦ hx.2 (congrArg Subtype.val h0)⟩
    let d := buildImmersedData (I := I) 𝔤 (Or.inr inferInstance)
    rw [d.eq_closure_lieExp_image, range_lieMapToHom_buildImmersedData]

/-- Inclusion of Lie subalgebras induces inclusion of their integral leaf subgroups. -/
theorem integralLeafSubgroup_mono {𝔤₁ 𝔤₂ : LieSubalgebra ℝ (LeftInvariantDerivation I G)}
    (h : 𝔤₁ ≤ 𝔤₂) : 𝔤₁.integralLeafSubgroup (I := I) ≤ 𝔤₂.integralLeafSubgroup (I := I) := by
  rw [𝔤₁.integralLeafSubgroup_eq_closure_lieExp, 𝔤₂.integralLeafSubgroup_eq_closure_lieExp]
  exact Subgroup.closure_mono (Set.image_mono h)

/-- Uniqueness of connected immersed Lie subgroups: any connected immersed Lie subgroup
presentation whose differential has range `𝔤` has underlying subgroup `𝔤.integralLeafSubgroup`. -/
theorem eq_integralLeafSubgroup_of_range_lieMapToHom_eq
    {𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)}
    {K : Subgroup G} (d : TauCeti.Lie.ImmersedLieSubgroupData I K) (hd : d.lieMapToHom.range = 𝔤) :
    K = 𝔤.integralLeafSubgroup (I := I) := by
  rw [d.eq_closure_lieExp_image, hd, 𝔤.integralLeafSubgroup_eq_closure_lieExp]

/-- Closed-subgroup containment: if a closed subgroup `S` has Lie algebra containing `𝔤`, then `S`
contains `𝔤.integralLeafSubgroup`. -/
theorem integralLeafSubgroup_le_of_le_lieSubalgebraOfSubgroup
    {𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G)} {S : Subgroup G}
    (hS : IsClosed (S : Set G)) (h : 𝔤 ≤ TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) S) :
    𝔤.integralLeafSubgroup (I := I) ≤ S := by
  rw [𝔤.integralLeafSubgroup_eq_closure_lieExp, Subgroup.closure_le]
  rintro _ ⟨X, hX, rfl⟩; exact TauCeti.Lie.lieExp_mem_of_mem_lieSubalgebraOfSubgroup hS (h hX)

/-- The integral leaf of `⊤` is the identity connected component of `G`. -/
theorem integralLeafSubgroup_top :
    let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    (⊤ : LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroup (I := I) =
      Subgroup.connectedComponentOfOne G := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  rw [integralLeafSubgroup_eq_closure_lieExp, LieSubalgebra.top_coe, Set.image_univ]
  exact TauCeti.closure_range_lieExp_eq_connectedComponentOfOne

/-- **Centralizer correspondence:**
a linear endomorphism `T` of `LeftInvariantDerivation I G` commutes with `ad x` for every `x ∈ 𝔤`
if and only if it commutes with `Ad g` for every `g ∈ 𝔤.integralLeafSubgroup`. -/
theorem forall_comp_ad_eq_iff_forall_comp_Ad_eq
    (𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation I G))
    (T : LeftInvariantDerivation I G →ₗ[ℝ] LeftInvariantDerivation I G) :
    (∀ x ∈ 𝔤, T ∘ₗ LieAlgebra.ad ℝ (LeftInvariantDerivation I G) x =
        LieAlgebra.ad ℝ (LeftInvariantDerivation I G) x ∘ₗ T) ↔
      (∀ g ∈ 𝔤.integralLeafSubgroup (I := I),
        T ∘ₗ (TauCeti.Lie.Ad (I := I) g).toLinearEquiv.toLinearMap =
          (TauCeti.Lie.Ad (I := I) g).toLinearEquiv.toLinearMap ∘ₗ T) := by
  let V := LeftInvariantDerivation I G
  have _ : FiniteDimensional ℝ V :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let T_c : V →L[ℝ] V := LinearMap.toContinuousLinearMap T
  constructor
  · intro hT
    let C_T : Subgroup G :=
      { carrier := {g : G | T ∘ₗ (Ad (I := I) g).toLinearEquiv.toLinearMap =
            (Ad (I := I) g).toLinearEquiv.toLinearMap ∘ₗ T}
        one_mem' := LinearMap.ext fun Y ↦ by
          change T (Ad (I := I) 1 Y) = Ad (I := I) 1 (T Y)
          rw [map_one]; rfl
        mul_mem' := fun {a b} ha hb ↦ LinearMap.ext fun Y ↦ by
          have h1 := DFunLike.congr_fun ha (Ad (I := I) b Y); have h2 := DFunLike.congr_fun hb Y
          change T (Ad (I := I) (a * b) Y) = Ad (I := I) (a * b) (T Y)
          change T (Ad (I := I) a (Ad (I := I) b Y)) = Ad (I := I) a (T (Ad (I := I) b Y)) at h1
          change T (Ad (I := I) b Y) = Ad (I := I) b (T Y) at h2
          rw [map_mul]
          change T (Ad (I := I) a (Ad (I := I) b Y)) = Ad (I := I) a (Ad (I := I) b (T Y))
          rw [h1, h2]
        inv_mem' := fun {a} ha ↦ LinearMap.ext fun Y ↦ (Ad (I := I) a).injective (by
          have h1 := DFunLike.congr_fun ha ((Ad (I := I) a).symm Y)
          change T (Ad (I := I) a ((Ad (I := I) a).symm Y)) =
            Ad (I := I) a (T ((Ad (I := I) a).symm Y)) at h1
          change (Ad (I := I) a) (T (Ad (I := I) a⁻¹ Y)) = (Ad (I := I) a) (Ad (I := I) a⁻¹ (T Y))
          rw [map_inv, LieEquiv.inv_eq_symm]
          exact (h1.symm.trans (congrArg T ((Ad (I := I) a).apply_symm_apply Y))).trans
            ((Ad (I := I) a).apply_symm_apply (T Y)).symm) }
    rw [𝔤.integralLeafSubgroup_eq_closure_lieExp]; refine (Subgroup.closure_le (K := C_T)).2 ?_
    rintro _ ⟨x, hx, rfl⟩
    let A : V →L[ℝ] V := LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ V x)
    have hcomm : Commute T_c A := ContinuousLinearMap.ext fun Y ↦ DFunLike.congr_fun (hT x hx) Y
    apply LinearMap.ext; intro Y
    have hAd_exp :
        (Ad (I := I) (lieExp x)).toLinearEquiv.toContinuousLinearEquiv.toContinuousLinearMap =
          NormedSpace.exp A := LeftInvariantDerivation.Ad_lieExp x
    have hexp_Y := DFunLike.congr_fun hcomm.exp_right Y
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ← hAd_exp,
      ContinuousLinearEquiv.coe_coe, LinearEquiv.coe_toContinuousLinearEquiv'] at hexp_Y
    exact hexp_Y
  · intro hG x hx; refine LinearMap.ext fun y ↦ ?_
    have hmem_exp (t : ℝ) : lieExp (I := I) (t • x) ∈ 𝔤.integralLeafSubgroup (I := I) := by
      rw [𝔤.integralLeafSubgroup_eq_closure_lieExp]
      exact Subgroup.subset_closure ⟨t • x, 𝔤.smul_mem t hx, rfl⟩
    have hfun : (⇑T_c ∘ fun t : ℝ ↦ Ad (I := I) (lieExp (t • x)) y) =
        fun t : ℝ ↦ Ad (I := I) (lieExp (t • x)) (T y) := funext fun t ↦
      DFunLike.congr_fun (hG _ (hmem_exp t)) y
    have hL : HasDerivAt (⇑T_c ∘ fun t : ℝ ↦ Ad (I := I) (lieExp (t • x)) y) (T ⁅x, y⁆) 0 :=
      T_c.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_Ad_lieExp_smul_apply_zero x y)
    rw [hfun] at hL; exact hL.unique (hasDerivAt_Ad_lieExp_smul_apply_zero x (T y))

end Correspondence

end IntegralLeaf

/-! ### Part 3: Correspondence and Centralizer Witnesses -/

section CorrespondenceWitnesses

private theorem circle_exp_eq_one_im {x : ℝ} (hx : Circle.exp x = 1) :
    ∃ k : ℤ, x = k * (2 * Real.pi) := by
  have hc : (Circle.exp x : ℂ) = 1 := by simpa only [Circle.coe_one] using congrArg Subtype.val hx
  rw [Circle.coe_exp, Complex.exp_eq_one_iff] at hc; obtain ⟨k, hk⟩ := hc; refine ⟨k, ?_⟩
  have him := congrArg Complex.im hk
  simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, add_zero, zero_mul, sub_zero, Complex.intCast_im, Complex.intCast_re,
    Complex.re_ofNat, Complex.im_ofNat, mul_assoc] using him

/-- Positive correspondence witness on `Circle`:
`(⊤ : LieSubalgebra ℝ _).integralLeafSubgroup = ⊤`. -/
theorem circle_integralLeafSubgroup_top :
    (⊤ : LieSubalgebra ℝ (LeftInvariantDerivation (𝓡 1) Circle)).integralLeafSubgroup (I := 𝓡 1) =
      ⊤ := by rw [LieSubalgebra.integralLeafSubgroup_top, Subgroup.connectedComponentOfOne_eq_top]

/-- Proper immersed non-trivial leaf witness on `Circle × Circle`: the irrational slope line
spanned by `(1, √2)` generates a strictly nontrivial proper subgroup of `Circle × Circle`. -/
theorem circleProd_irrational_integralLeafSubgroup :
    let X : LeftInvariantDerivation ((𝓡 1).prod (𝓡 1)) (Circle × Circle) :=
      TauCeti.Lie.prodLieEquiv.symm
        (circleLieAlgebraEquiv.symm 1, circleLieAlgebraEquiv.symm (Real.sqrt 2))
    let 𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) :=
      LieSubalgebra.lieSpan ℝ _ {X}
    (⊥ : Subgroup (Circle × Circle)) < 𝔤.integralLeafSubgroup (I := (𝓡 1).prod (𝓡 1)) ∧
      𝔤.integralLeafSubgroup (I := (𝓡 1).prod (𝓡 1)) < ⊤ := by
  intro X 𝔤; have hX_mem : X ∈ 𝔤 := LieSubalgebra.subset_lieSpan rfl
  have hexp_t (t : ℝ) : lieExp (I := (𝓡 1).prod (𝓡 1)) (t • X) =
      (Circle.exp t, Circle.exp (Real.sqrt 2 * t)) := by
    apply Prod.ext
    · have hf := map_lieExp
        (ContMDiffMonoidMorphism.fst (I := 𝓡 1) (I' := 𝓡 1) (G := Circle) (G' := Circle)) (t • X)
      simp only [ContMDiffMonoidMorphism.coe_fst, map_smul] at hf
      change (lieExp (t • X)).1 = _; rw [hf, TauCeti.Lie.lieMap_fst_prodLieEquiv_symm, ← map_smul,
        smul_eq_mul, mul_one, lieExp_circle]
    · have hs := map_lieExp
        (ContMDiffMonoidMorphism.snd (I := 𝓡 1) (I' := 𝓡 1) (G := Circle) (G' := Circle)) (t • X)
      simp only [ContMDiffMonoidMorphism.coe_snd, map_smul] at hs
      change (lieExp (t • X)).2 = _; rw [hs, TauCeti.Lie.lieMap_snd_prodLieEquiv_symm, ← map_smul,
        smul_eq_mul, mul_comm t (Real.sqrt 2), lieExp_circle]
  have hne_bot :
      (⊥ : Subgroup (Circle × Circle)) < 𝔤.integralLeafSubgroup (I := (𝓡 1).prod (𝓡 1)) := by
    refine bot_lt_iff_ne_bot.mpr fun heq ↦ ?_
    have hmem := heq ▸ LieSubalgebra.lieExp_mem_integralLeafSubgroup (I := (𝓡 1).prod (𝓡 1)) hX_mem
    rw [Subgroup.mem_bot] at hmem
    have h1 : Circle.exp 1 = 1 := by
      have hfst := congrArg Prod.fst hmem; rwa [← one_smul ℝ X, hexp_t 1] at hfst
    obtain ⟨k, hk⟩ := circle_exp_eq_one_im h1; have hpi_gt : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    rcases Int.lt_trichotomy k 0 with hk_neg | rfl | hk_pos
    · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
      nlinarith
    · norm_num at hk
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
      nlinarith
  have hne_top : 𝔤.integralLeafSubgroup (I := (𝓡 1).prod (𝓡 1)) < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun heq ↦ ?_
    let S_line : LieSubalgebra ℝ (LeftInvariantDerivation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) :=
      { (Submodule.span ℝ {X}) with
        lie_mem' := fun {a b} ha hb ↦ by
          obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp ha
          obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hb
          rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]; exact Submodule.zero_mem _ }
    have hsub_line : ∀ y ∈ 𝔤, ∃ t : ℝ, y = t • X := fun y hy ↦
      (Submodule.mem_span_singleton.mp
        ((LieSubalgebra.lieSpan_le.mpr fun _ h ↦ h ▸ Submodule.subset_span rfl : 𝔤 ≤ S_line)
          hy)).imp fun _ ht ↦ ht.symm
    let L_img : Subgroup (Circle × Circle) :=
      { carrier := Set.range fun t : ℝ ↦ (Circle.exp t, Circle.exp (Real.sqrt 2 * t))
        one_mem' := ⟨0, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩; exact ⟨s + t, by simp [mul_add, Circle.exp_add]⟩
        inv_mem' := by rintro _ ⟨s, rfl⟩; exact ⟨-s, by simp⟩ }
    have hcl_sub : 𝔤.integralLeafSubgroup (I := (𝓡 1).prod (𝓡 1)) ≤ L_img := by
      rw [𝔤.integralLeafSubgroup_eq_closure_lieExp]; refine (Subgroup.closure_le (K := L_img)).2 ?_
      rintro _ ⟨y, hy, rfl⟩; obtain ⟨t, rfl⟩ := hsub_line y hy; exact ⟨t, (hexp_t t).symm⟩
    obtain ⟨t, ht⟩ := hcl_sub (heq ▸ Subgroup.mem_top ((1 : Circle), (-1 : Circle)))
    obtain ⟨m, hm⟩ := circle_exp_eq_one_im (congrArg Prod.fst ht)
    have ht2 : Circle.exp (Real.sqrt 2 * t) = -1 := congrArg Prod.snd ht
    obtain ⟨k, hk⟩ := circle_exp_eq_one_im (x := 2 * (Real.sqrt 2 * t))
      (by rw [two_mul, Circle.exp_add, ht2]; norm_num)
    have hm0 : m ≠ 0 := fun h0 ↦ Circle.neg_ne_self 1 (by
      rw [h0] at hm; rw [hm] at ht2
      simpa only [Int.cast_zero, zero_mul, mul_zero, Circle.exp_zero] using ht2.symm)
    have hk' : 2 * Real.sqrt 2 * (m : ℝ) = k :=
      mul_right_cancel₀ Real.pi_ne_zero (by rw [hm] at hk; linarith)
    have hrat : Real.sqrt 2 = ((k : ℤ) / (2 * m : ℤ) : ℚ) := by
      push_cast; have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm0
      field_simp [hmR]; linarith [hk']
    exact irrational_sqrt_two ⟨_, hrat.symm⟩
  exact ⟨hne_bot, hne_top⟩

section GLWitness

open scoped Matrix.Norms.Operator
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- Non-abelian witness on `GL (Fin 2) ℝ`: `sl_2(ℝ)` integrates inside `SL_2(ℝ)`, and the
centralizer correspondence separates `id` from `ad X₀`. -/
theorem gl2_sl2_leaf_and_centralizer_witness :
    let e := TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin 2) (Fin 2) ℝ)
    let 𝔤 : LieSubalgebra ℝ (LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
        (Matrix (Fin 2) (Fin 2) ℝ)ˣ) := (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ).map e.symm.toLieHom
    let X₀_mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let X₀ : LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
      e.symm X₀_mat
    𝔤.integralLeafSubgroup (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)) ≤
        (Matrix.SpecialLinearGroup.toGL :
          Matrix.SpecialLinearGroup (Fin 2) ℝ →* GL (Fin 2) ℝ).range ∧
      (∀ g ∈ 𝔤.integralLeafSubgroup (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)),
        LinearMap.id ∘ₗ
          (TauCeti.Lie.Ad (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)) g).toLinearEquiv.toLinearMap =
            (TauCeti.Lie.Ad (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)) g).toLinearEquiv.toLinearMap ∘ₗ
              LinearMap.id) ∧
      (∃ g ∈ 𝔤.integralLeafSubgroup (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)),
        LieAlgebra.ad ℝ _ X₀ ∘ₗ
          (TauCeti.Lie.Ad (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)) g).toLinearEquiv.toLinearMap ≠
            (TauCeti.Lie.Ad (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)) g).toLinearEquiv.toLinearMap ∘ₗ
              LieAlgebra.ad ℝ _ X₀) := by
  intro e 𝔤 X₀_mat X₀; refine ⟨?_, fun _ _ ↦ rfl, ?_⟩
  · apply LieSubalgebra.integralLeafSubgroup_le_of_le_lieSubalgebraOfSubgroup
      (TauCeti.Lie.isClosed_range_toGL (n := Fin 2) (𝕂 := ℝ))
    rintro _ ⟨A, hA, rfl⟩
    exact (TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_sl A).mpr hA
  · by_contra hcontra; push Not at hcontra
    have hiff := (𝔤.forall_comp_ad_eq_iff_forall_comp_Ad_eq (LieAlgebra.ad ℝ _ X₀)).mpr hcontra
    let Y₀_mat : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0
    have hY₀_mem : e.symm Y₀_mat ∈ 𝔤 := ⟨Y₀_mat, by
      change Y₀_mat ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ
      rw [LieAlgebra.SpecialLinear.mem_sl_iff]
      simp [Matrix.trace, Matrix.diag, Y₀_mat, Fin.sum_univ_two], rfl⟩
    let Z₀_mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
    have hcomm := DFunLike.congr_fun (hiff (e.symm Y₀_mat) hY₀_mem) (e.symm Z₀_mat)
    simp only [LinearMap.comp_apply, LieAlgebra.ad_apply] at hcomm
    have hmat := congrArg (fun D ↦ e D) hcomm
    rw [show X₀ = e.symm X₀_mat from rfl, e.map_lie, e.map_lie, e.map_lie, e.map_lie,
      e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply] at hmat
    have h00 := congrFun (congrFun hmat 0) 0
    simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      X₀_mat, Y₀_mat, Z₀_mat, Matrix.of_apply] at h00
    norm_num at h00

end GLWitness

end CorrespondenceWitnesses

end LieSubalgebra
