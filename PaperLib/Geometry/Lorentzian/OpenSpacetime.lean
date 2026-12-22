/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.Chronology
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Restriction

import PaperLib.Geometry.Lorentzian.NullWickComparison
import PaperLib.Geometry.Lorentzian.ProductSpacetime
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.EVariationComparison
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

/-!
# Open Submanifolds as Time-Oriented Lorentzian Spacetimes

Restricts time orientations, Lorentzian signature, future causal and timelike vectors, locally
Lipschitz and piecewise-smooth causal curves, causal and chronological relations, time functions,
and the locally anti-Lipschitz condition to an open submanifold `U : Opens X`, under standard Lean
axioms.

## Main declarations

* `Manifold.restrictOpenTimeOrientation`, `Manifold.restrictOpenTimeOrientation_apply`,
  `Manifold.tangentSpaceOpenEquiv_restrictOpenTimeOrientation`,
  `Manifold.restrictOpenTimeOrientation_reverseTimeOrientation`: restriction of a time orientation
  to an open submanifold `U`.
* `Manifold.isLorentzianMetric_restrictOpenTangentSpace`: open submanifolds preserve Lorentzian
  signature `(n, 1)`.
* `Manifold.isFutureCausalVector_restrictOpen_iff`,
  `Manifold.isFutureTimelikeVector_restrictOpen_iff`: causal and timelike vector equivalence on `U`.
* `Manifold.isLocalLipschitzCurveOn_restrictOpen_iff`,
  `Manifold.mdifferentiableAt_restrictOpen_iff`,
  `Manifold.tangentSpaceOpenEquiv_curveVelocity_subtypeVal`,
  `Manifold.isLipFutureCausalCurveOn_restrictOpen_iff`,
  `Manifold.isLipPastCausalCurveOn_restrictOpen_iff`,
  `Manifold.isFutureTimelikeCurveOn_restrictOpen_iff`: curve equivalence along
  `Subtype.val : U → X`.
* `Manifold.lipCausalLe_subtypeVal`, `Manifold.chronoLt_subtypeVal`: monotonicity of causal and
  chronological relations under open-submanifold inclusion.
* `Manifold.isTimeFunction_restrictOpen_comp`,
  `Manifold.isLocallyAntiLipschitzTimeFunction_restrictOpen_comp`: restriction of time functions and
  the locally anti-Lipschitz property to connected open submanifolds.
* `Manifold.exists_open_timeOrientation_minkowski_witness`: non-vacuity witness on an open upper
  half-plane of `2`-dimensional Minkowski space.

## References

* Gregory J. Galloway, *A note on null distance and causality encoding*, arXiv:2306.17128 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Bundle FiberBundle Filter MeasureTheory Metric Set TopologicalSpace Topology
open PaperLib.Geometry.Lorentzian
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace Manifold

open TauCeti TauCeti.Manifold

/-! ### 1. Restricted Time Orientations, Signature, and Causal Vectors -/

section OpenTimeOrientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

/-- The restriction of a time orientation `τ_or` on `(X, g)` to an open submanifold `U : Opens X`,
transported through the canonical tangent-space identification `tangentSpaceOpenEquiv`. -/
def restrictOpenTimeOrientation (τ_or : TimeOrientation g) (U : Opens X) :
    TimeOrientation (g.restrictOpenTangentSpace U) where
  timeField :=
    { toFun := fun x : U ↦ (tangentSpaceOpenEquiv (I := I) x).symm (τ_or x)
      contMDiff_toFun := fun x₀ ↦ by
        rw [contMDiffAt_section_iff]
        have h := τ_or.contMDiff.comp (contMDiff_subtypeVal (I := I) (U := U)) x₀
        rw [contMDiffAt_totalSpace_iff] at h
        refine h.2.congr_of_eventuallyEq ?_
        let eU := trivializationAt E (TangentSpace I : U → Type _) x₀
        let eX := trivializationAt E (TangentSpace I : X → Type _) (x₀ : X)
        filter_upwards [
          eU.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ x₀),
          continuousAt_subtypeVal.eventually
            (eX.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ (x₀ : X))),
          eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I) x₀] with
          y hyU hyX hsymm
        change (eU ⟨y, (tangentSpaceOpenEquiv (I := I) y).symm (τ_or y)⟩).2 =
          (eX ⟨(y : X), τ_or y⟩).2
        let z₀ : E := (eU ⟨y, (tangentSpaceOpenEquiv (I := I) y).symm (τ_or y)⟩).2
        have hU_symm : eU.symmL ℝ y z₀ = (tangentSpaceOpenEquiv (I := I) y).symm (τ_or y) := by
          rw [Trivialization.symmL_apply eU hyU]
          exact (eU.continuousLinearEquivAt ℝ y hyU).symm_apply_apply _
        have hX_symm : eX.symmL ℝ (y : X) z₀ = τ_or y := by
          have := hsymm z₀
          rw [hU_symm, ContinuousLinearEquiv.apply_symm_apply] at this
          exact this.symm
        have happly := congrArg (eX.continuousLinearEquivAt ℝ (y : X) hyX) hX_symm
        rw [Trivialization.symmL_apply eX hyX] at happly
        have h1 : (eX.continuousLinearEquivAt ℝ (y : X) hyX) (eX.symm (y : X) z₀) = z₀ :=
          (eX.continuousLinearEquivAt ℝ (y : X) hyX).apply_symm_apply z₀
        rw [h1] at happly
        exact happly }
  timelike x := by
    change (g.restrictOpenTangentSpace U) x ((tangentSpaceOpenEquiv (I := I) x).symm (τ_or x))
      ((tangentSpaceOpenEquiv (I := I) x).symm (τ_or x)) < 0
    rw [ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    exact τ_or.timelike x

@[simp]
theorem restrictOpenTimeOrientation_apply (τ_or : TimeOrientation g) (U : Opens X) (x : U) :
    restrictOpenTimeOrientation τ_or U x = (tangentSpaceOpenEquiv (I := I) x).symm (τ_or x) := by
  simp [restrictOpenTimeOrientation]
  rfl

theorem tangentSpaceOpenEquiv_restrictOpenTimeOrientation (τ_or : TimeOrientation g) (U : Opens X)
    (x : U) :
    tangentSpaceOpenEquiv (I := I) x (restrictOpenTimeOrientation τ_or U x) = τ_or x := by
  rw [restrictOpenTimeOrientation_apply, ContinuousLinearEquiv.apply_symm_apply]

theorem restrictOpenTimeOrientation_reverseTimeOrientation (τ_or : TimeOrientation g)
    (U : Opens X) :
    restrictOpenTimeOrientation (Lorentzian.reverseTimeOrientation τ_or) U =
      Lorentzian.reverseTimeOrientation (restrictOpenTimeOrientation τ_or U) := by
  refine TimeOrientation.ext (ContMDiffSection.ext fun x ↦ ?_)
  change restrictOpenTimeOrientation (Lorentzian.reverseTimeOrientation τ_or) U x =
    (Lorentzian.reverseTimeOrientation (restrictOpenTimeOrientation τ_or U)) x
  rw [restrictOpenTimeOrientation_apply, Lorentzian.reverseTimeOrientation_apply,
    Lorentzian.reverseTimeOrientation_apply, restrictOpenTimeOrientation_apply, map_neg]

/-- Restricting a Lorentzian metric of signature `(n, 1)` to an open submanifold preserves signature
`(n, 1)`. -/
theorem isLorentzianMetric_restrictOpenTangentSpace {n : ℕ}
    (hg : IsLorentzianMetric n g) (U : Opens X) :
    IsLorentzianMetric n (g.restrictOpenTangentSpace U) := by
  rw [isLorentzianMetric_iff] at hg ⊢
  intro x
  let e : ((g.restrictOpenTangentSpace U x).toBilinForm.toQuadraticMap).IsometryEquiv
      ((g (x : X)).toBilinForm.toQuadraticMap) :=
    { toLinearEquiv := (tangentSpaceOpenEquiv (I := I) x).toLinearEquiv
      map_app' := fun v ↦ by
        rw [LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.BilinMap.toQuadraticMap_apply,
          ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
          ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply]
        rfl }
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst, QuadraticMap.Equivalent.sigPos_eq ⟨e⟩,
      ← ContMDiffNondegenerateMetric.signature_fst, hg x]
  · rw [ContMDiffNondegenerateMetric.signature_snd, QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩,
      ← ContMDiffNondegenerateMetric.signature_snd, hg x]

theorem isFutureCausalVector_restrictOpen_iff (τ_or : TimeOrientation g) (U : Opens X) (x : U)
    (v : TangentSpace I x) :
    IsFutureCausalVector (restrictOpenTimeOrientation τ_or U) x v ↔
      IsFutureCausalVector τ_or (x : X) (tangentSpaceOpenEquiv (I := I) x v) := by
  rw [isFutureCausalVector_iff, isFutureCausalVector_iff,
    ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
    ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
    tangentSpaceOpenEquiv_restrictOpenTimeOrientation]

theorem isFutureTimelikeVector_restrictOpen_iff (τ_or : TimeOrientation g) (U : Opens X) (x : U)
    (v : TangentSpace I x) :
    IsFutureTimelikeVector (restrictOpenTimeOrientation τ_or U) x v ↔
      IsFutureTimelikeVector τ_or (x : X) (tangentSpaceOpenEquiv (I := I) x v) := by
  rw [isFutureTimelikeVector_iff, isFutureTimelikeVector_iff,
    ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
    ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
    tangentSpaceOpenEquiv_restrictOpenTimeOrientation]

end OpenTimeOrientation

/-! ### 2. Curves, Causal Relations, and Time Functions on Open Submanifolds -/

section OpenCurvesAndRelations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

omit [IsManifold I ∞ X] in
private theorem extChartAt_open_apply {U : Opens X} (x : U) {y : U}
    (_ : y ∈ (extChartAt I x).source) :
    extChartAt I x y = extChartAt I (x : X) (y : X) := by
  simp only [extChartAt, OpenPartialHomeomorph.extend_coe, Function.comp_apply, Opens.chartAt_eq,
    OpenPartialHomeomorph.subtypeRestr_coe]
  rfl

omit [IsManifold I ∞ X] in
private theorem extChartAt_open_source_subset {U : Opens X} (x : U) :
    (extChartAt I x).source ⊆ Subtype.val ⁻¹' (extChartAt I (x : X)).source := by
  intro y hy
  have hy' : y ∈ (chartAt H x).source := by simpa [extChartAt_source] using hy
  rw [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source] at hy'
  simpa only [mem_preimage, extChartAt_source] using hy'

omit [IsManifold I ∞ X] in
/-- Local Lipschitzness of a curve `γ : ℝ → U` on `s ⊆ ℝ` agrees with local Lipschitzness of
`Subtype.val ∘ γ : ℝ → X`. -/
theorem isLocalLipschitzCurveOn_restrictOpen_iff {U : Opens X} (γ : ℝ → U) (s : Set ℝ) :
    IsLocalLipschitzCurveOn I γ s ↔ IsLocalLipschitzCurveOn I ((Subtype.val : U → X) ∘ γ) s := by
  simp only [isLocalLipschitzCurveOn_iff]
  constructor
  · rintro ⟨hcont, h⟩
    refine ⟨continuous_subtypeVal.comp_continuousOn hcont, fun t₀ ht₀ ↦ ?_⟩
    obtain ⟨u, C, hu, hmaps, hlip⟩ := h t₀ ht₀
    refine ⟨u, C, hu, fun t ht ↦ extChartAt_open_source_subset (γ t₀) (hmaps ht), ?_⟩
    intro t₁ ht₁ t₂ ht₂
    simpa only [Function.comp_apply, extChartAt_open_apply (γ t₀) (hmaps ht₁),
      extChartAt_open_apply (γ t₀) (hmaps ht₂)] using hlip ht₁ ht₂
  · rintro ⟨hcont_X, h⟩
    have hcont : ContinuousOn γ s := Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr hcont_X
    refine ⟨hcont, fun t₀ ht₀ ↦ ?_⟩
    obtain ⟨u, C, hu, _, hlip⟩ := h t₀ ht₀
    let u' : Set ℝ := u ∩ γ ⁻¹' (extChartAt I (γ t₀)).source
    have hu' : u' ∈ 𝓝[s] t₀ := inter_mem hu
      ((hcont t₀ ht₀).preimage_mem_nhdsWithin (extChartAt_source_mem_nhds (γ t₀)))
    refine ⟨u', C, hu', fun _ ht ↦ ht.2, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
    simpa only [Function.comp_apply, extChartAt_open_apply (γ t₀) ht₁.2,
      extChartAt_open_apply (γ t₀) ht₂.2] using hlip ht₁.1 ht₂.1

omit [IsManifold I ∞ X] in
/-- Manifold differentiability of a curve `γ : ℝ → U` at `t` agrees with that of
`Subtype.val ∘ γ`. -/
theorem mdifferentiableAt_restrictOpen_iff {U : Opens X} (γ : ℝ → U) (t : ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ↔
      MDifferentiableAt 𝓘(ℝ, ℝ) I ((Subtype.val : U → X) ∘ γ) t :=
  (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (H := ℝ) (M := ℝ) (H' := H) (M' := X)
    (U := U) γ Set.univ t).symm

omit [IsManifold I ∞ X] in
/-- Under `tangentSpaceOpenEquiv`, the velocity of `γ : ℝ → U` equals the velocity of
`Subtype.val ∘ γ : ℝ → X`. -/
theorem tangentSpaceOpenEquiv_curveVelocity_subtypeVal {U : Opens X} {γ : ℝ → U} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) :
    tangentSpaceOpenEquiv (I := I) (γ t) (curveVelocity I γ t) =
      curveVelocity I ((Subtype.val : U → X) ∘ γ) t := by
  have hv : MDifferentiableAt I I (Subtype.val : U → X) (γ t) :=
    (contMDiff_subtypeVal (I := I) (U := U) (γ t)).mdifferentiableAt one_ne_zero
  have hmap := curveVelocityWithin_map (s := Set.univ) hv uniqueDiffWithinAt_univ
    hγ.mdifferentiableWithinAt
  rw [curveVelocityWithin_univ, curveVelocityWithin_univ, mfderiv_subtype_val] at hmap
  exact hmap.symm

/-- A curve `γ : ℝ → U` is locally Lipschitz future-causal on `[a, b]` iff `Subtype.val ∘ γ` is
locally Lipschitz future-causal in `X`. -/
theorem isLipFutureCausalCurveOn_restrictOpen_iff (τ_or : TimeOrientation g) (U : Opens X)
    (γ : ℝ → U) (a b : ℝ) :
    IsLipFutureCausalCurveOn (restrictOpenTimeOrientation τ_or U) γ a b ↔
      IsLipFutureCausalCurveOn τ_or ((Subtype.val : U → X) ∘ γ) a b := by
  simp only [isLipFutureCausalCurveOn_iff, isLocalLipschitzCurveOn_restrictOpen_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
  · filter_upwards [h] with t ⟨hmd, hfc⟩
    refine ⟨(mdifferentiableAt_restrictOpen_iff γ t).mp hmd, ?_⟩
    rw [← tangentSpaceOpenEquiv_curveVelocity_subtypeVal hmd]
    exact (isFutureCausalVector_restrictOpen_iff τ_or U (γ t) _).mp hfc
  · filter_upwards [h] with t ⟨hmd_X, hfc⟩
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
      (mdifferentiableAt_restrictOpen_iff γ t).mpr hmd_X
    refine ⟨hmd, (isFutureCausalVector_restrictOpen_iff τ_or U (γ t) _).mpr ?_⟩
    rwa [tangentSpaceOpenEquiv_curveVelocity_subtypeVal hmd]

/-- A curve `γ : ℝ → U` is locally Lipschitz past-causal on `[a, b]` iff `Subtype.val ∘ γ` is
locally Lipschitz past-causal in `X`. -/
theorem isLipPastCausalCurveOn_restrictOpen_iff (τ_or : TimeOrientation g) (U : Opens X)
    (γ : ℝ → U) (a b : ℝ) :
    IsLipPastCausalCurveOn (restrictOpenTimeOrientation τ_or U) γ a b ↔
      IsLipPastCausalCurveOn τ_or ((Subtype.val : U → X) ∘ γ) a b := by
  rw [isLipPastCausalCurveOn_iff_reverseTimeOrientation,
    isLipPastCausalCurveOn_iff_reverseTimeOrientation]
  dsimp only [reverseTimeOrientation]
  rw [← restrictOpenTimeOrientation_reverseTimeOrientation,
    isLipFutureCausalCurveOn_restrictOpen_iff]

/-- A curve `γ : ℝ → U` is piecewise-smooth future-timelike on `[a, b]` iff `Subtype.val ∘ γ` is
piecewise-smooth future-timelike in `X`. -/
theorem isFutureTimelikeCurveOn_restrictOpen_iff (τ_or : TimeOrientation g) (U : Opens X)
    (γ : ℝ → U) (a b : ℝ) :
    Lorentzian.IsPiecewiseFutureTimelikeOn (restrictOpenTimeOrientation τ_or U) γ a b ↔
      Lorentzian.IsPiecewiseFutureTimelikeOn τ_or ((Subtype.val : U → X) ∘ γ) a b := by
  constructor
  · intro h
    refine h.induction_on
      (P := fun u v ↦
        Lorentzian.IsPiecewiseFutureTimelikeOn τ_or ((Subtype.val : U → X) ∘ γ) u v)
      (fun u v huv hsm hvel ↦
        .of_contMDiffOn huv (contMDiff_subtypeVal.comp_contMDiffOn hsm) fun t ht ↦ ?_)
      fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂
    have hv : MDifferentiableAt I I (Subtype.val : U → X) (γ t) :=
      (contMDiff_subtypeVal (I := I) (U := U) (γ t)).mdifferentiableAt one_ne_zero
    have hcv : curveVelocityWithin I ((Subtype.val : U → X) ∘ γ) (Icc u v) t =
        tangentSpaceOpenEquiv (I := I) (γ t) (curveVelocityWithin I γ (Icc u v) t) := by
      rw [curveVelocityWithin_map hv (uniqueDiffOn_Icc huv t ht)
        (hsm.mdifferentiableOn (by simp) t ht), mfderiv_subtype_val]
      rfl
    rw [hcv]
    exact (isFutureTimelikeVector_restrictOpen_iff τ_or U (γ t) _).mp (hvel t ht)
  · intro h
    refine h.induction_on
      (P := fun u v ↦
        Lorentzian.IsPiecewiseFutureTimelikeOn (restrictOpenTimeOrientation τ_or U) γ u v)
      (fun u v huv hsm hvel ↦ ?_) fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂
    have hsm_U : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc u v) := fun t ht ↦
      (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..).mp (hsm t ht)
    refine .of_contMDiffOn huv hsm_U fun t ht ↦ ?_
    have hv : MDifferentiableAt I I (Subtype.val : U → X) (γ t) :=
      (contMDiff_subtypeVal (I := I) (U := U) (γ t)).mdifferentiableAt one_ne_zero
    have hcv : curveVelocityWithin I ((Subtype.val : U → X) ∘ γ) (Icc u v) t =
        tangentSpaceOpenEquiv (I := I) (γ t) (curveVelocityWithin I γ (Icc u v) t) := by
      rw [curveVelocityWithin_map hv (uniqueDiffOn_Icc huv t ht)
        (hsm_U.mdifferentiableOn (by simp) t ht), mfderiv_subtype_val]
      rfl
    exact (isFutureTimelikeVector_restrictOpen_iff τ_or U (γ t) _).mpr (hcv ▸ hvel t ht)

/-- Causal precedence on an open submanifold `U` implies ambient causal precedence. -/
theorem lipCausalLe_subtypeVal {τ_or : TimeOrientation g} {U : Opens X} {p q : U}
    (hpq : LipCausalLe (restrictOpenTimeOrientation τ_or U) p q) :
    LipCausalLe τ_or (p : X) (q : X) := by
  rcases (lipCausalLe_iff _ p q).mp hpq with rfl | ⟨γ, a, b, hγ, rfl, rfl⟩
  · exact LipCausalLe.refl _ _
  · exact (lipCausalLe_iff τ_or _ _).mpr
      (Or.inr ⟨Subtype.val ∘ γ, a, b,
        (isLipFutureCausalCurveOn_restrictOpen_iff τ_or U γ a b).mp hγ, rfl, rfl⟩)

/-- Chronological precedence on an open submanifold `U` implies ambient chronological
precedence. -/
theorem chronoLt_subtypeVal {τ_or : TimeOrientation g} {U : Opens X} {p q : U}
    (hpq : Lorentzian.ChronoLt (restrictOpenTimeOrientation τ_or U) p q) :
    Lorentzian.ChronoLt τ_or (p : X) (q : X) := by
  obtain ⟨γ, a, b, hγ, ha, hb⟩ := (Lorentzian.chronoLt_iff _ p q).mp hpq
  exact (Lorentzian.chronoLt_iff τ_or _ _).mpr
    ⟨Subtype.val ∘ γ, a, b,
      (isFutureTimelikeCurveOn_restrictOpen_iff τ_or U γ a b).mp hγ,
      congrArg Subtype.val ha, congrArg Subtype.val hb⟩

/-- Any time function on `X` restricts to a time function on any open submanifold `U : Opens X`. -/
theorem isTimeFunction_restrictOpen_comp {τ_or : TimeOrientation g} {τ : X → ℝ}
    (hτ : IsTimeFunction τ_or τ) (U : Opens X) :
    IsTimeFunction (restrictOpenTimeOrientation τ_or U) (τ ∘ Subtype.val : U → ℝ) := by
  rw [isTimeFunction_iff]
  refine ⟨hτ.continuous.comp continuous_subtypeVal, fun p q hpq hpq_ne ↦ ?_⟩
  exact hτ.lt_of_lipCausalLe_ne (lipCausalLe_subtypeVal hpq) (fun h ↦ hpq_ne (Subtype.ext h))

/-- Local anti-Lipschitzness of a time function restricts to any preconnected open submanifold `U`
with its restricted Riemannian metric. -/
theorem isLocallyAntiLipschitzTimeFunction_restrictOpen_comp [FiniteDimensional ℝ E] [T2Space X]
    [PreconnectedSpace X] {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)} {τ : X → ℝ}
    (hτ : IsLocallyAntiLipschitzTimeFunction τ_or h τ)
    (U : Opens X) [PreconnectedSpace U] :
    IsLocallyAntiLipschitzTimeFunction (restrictOpenTimeOrientation τ_or U)
      (h.restrictOpenTangentSpace U) (τ ∘ Subtype.val : U → ℝ) := by
  rw [isLocallyAntiLipschitzTimeFunction_iff] at hτ ⊢
  let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
  let _ := MetricSpace.ofRiemannianMetric I (WithMetric (h.restrictOpenTangentSpace U))
  refine ⟨isTimeFunction_restrictOpen_comp hτ.1 U, fun x₀ ↦ ?_⟩
  obtain ⟨U₁, hU₁, C, hC, hU₁_bd⟩ := hτ.2 (x₀ : X)
  have hx₀_open :
      WithMetric.toWithMetric h '' (U : Set X) ∈ 𝓝 (WithMetric.toWithMetric h (x₀ : X)) := by
    simpa only [WithMetric.coe_homeomorph_symm] using
      (WithMetric.homeomorph h).symm.isOpen_image.mpr U.isOpen |>.mem_nhds
        (mem_image_of_mem _ x₀.property)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hx₀_open
  let W_X : Set X :=
    U₁ ∩ WithMetric.ofWithMetric '' ball (WithMetric.toWithMetric h (x₀ : X)) (r / 4)
  have hW_X : W_X ∈ 𝓝 (x₀ : X) := inter_mem hU₁ <| by
    rw [← WithMetric.coe_homeomorph h]
    exact (WithMetric.homeomorph h).isOpen_image.mpr isOpen_ball |>.mem_nhds
      ⟨WithMetric.toWithMetric h (x₀ : X), mem_ball_self (by positivity),
        by rw [WithMetric.coe_homeomorph]⟩
  refine ⟨Subtype.val ⁻¹' W_X, continuousAt_subtypeVal.preimage_mem_nhds hW_X, C, hC,
    fun p hp q hq hpq ↦ ?_⟩
  have hdist_le : dist (WithMetric.toWithMetric (h.restrictOpenTangentSpace U) p)
      (WithMetric.toWithMetric (h.restrictOpenTangentSpace U) q) ≤
      dist (WithMetric.toWithMetric h (p : X)) (WithMetric.toWithMetric h (q : X)) := by
    have hp_ball : dist (WithMetric.toWithMetric h (p : X)) (WithMetric.toWithMetric h (x₀ : X)) <
        r / 4 := by
      obtain ⟨p_w, hp_w, hp_eq⟩ := hp.2
      change WithMetric.ofWithMetric p_w = (p : X) at hp_eq
      rwa [← hp_eq, WithMetric.toWithMetric_ofWithMetric]
    have hq_ball : dist (WithMetric.toWithMetric h (q : X)) (WithMetric.toWithMetric h (x₀ : X)) <
        r / 4 := by
      obtain ⟨q_w, hq_w, hq_eq⟩ := hq.2
      change WithMetric.ofWithMetric q_w = (q : X) at hq_eq
      rwa [← hq_eq, WithMetric.toWithMetric_ofWithMetric]
    have hpq_lt : dist (WithMetric.toWithMetric h (p : X)) (WithMetric.toWithMetric h (q : X)) <
        r / 2 := by
      calc dist (WithMetric.toWithMetric h (p : X)) (WithMetric.toWithMetric h (q : X))
          ≤ dist (WithMetric.toWithMetric h (p : X)) (WithMetric.toWithMetric h (x₀ : X)) +
            dist (WithMetric.toWithMetric h (q : X)) (WithMetric.toWithMetric h (x₀ : X)) :=
          dist_triangle_right _ _ _
        _ < r / 4 + r / 4 := add_lt_add hp_ball hq_ball
        _ = r / 2 := by ring
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set δ : ℝ := min ε (r / 4)
    have hδ_pos : 0 < δ := lt_min hε (by positivity)
    have hed_lt : riemannianEDist I (WithMetric.toWithMetric h (p : X))
        (WithMetric.toWithMetric h (q : X)) <
        ENNReal.ofReal (dist (WithMetric.toWithMetric h (p : X))
          (WithMetric.toWithMetric h (q : X)) + δ) := by
      rw [← IsRiemannianManifold.out (I := I), edist_dist]
      exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)
    obtain ⟨γ, hγ0, hγ1, hγ, hγ_len⟩ := exists_lt_of_riemannianEDist_lt hed_lt
    have hγ_U : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).ofWithMetric ∈ U := fun t ht ↦ by
      have hlen_lt : pathELength I γ 0 1 < ENNReal.ofReal (3 * r / 4) :=
        hγ_len.trans (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr <| by
          have : δ ≤ r / 4 := min_le_right _ _; linarith)
      have hpt : edist (γ 0) (γ t) < ENNReal.ofReal (3 * r / 4) :=
        ((eVariationOn.edist_le γ (x := 0) (y := t) (s := Icc 0 1) (left_mem_Icc.mpr zero_le_one)
          ht).trans (TauCeti.Manifold.eVariationOn_le_pathELength hγ)).trans_lt hlen_lt
      rw [hγ0, edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hpt
      have hball : γ t ∈ ball (WithMetric.toWithMetric h (x₀ : X)) r := by
        rw [mem_ball]
        calc dist (γ t) (WithMetric.toWithMetric h (x₀ : X))
            ≤ dist (γ t) (WithMetric.toWithMetric h (p : X)) +
              dist (WithMetric.toWithMetric h (p : X)) (WithMetric.toWithMetric h (x₀ : X)) :=
            dist_triangle _ _ _
          _ = dist (WithMetric.toWithMetric h (p : X)) (γ t) +
              dist (WithMetric.toWithMetric h (p : X)) (WithMetric.toWithMetric h (x₀ : X)) := by
            rw [dist_comm]
          _ < 3 * r / 4 + r / 4 := add_lt_add hpt hp_ball
          _ = r := by ring
      obtain ⟨y, hyU, hy_eq⟩ := hr_sub hball
      exact (congrArg WithMetric.ofWithMetric hy_eq).symm ▸ hyU
    let η : ℝ → U := fun t ↦ if ht : t ∈ Icc (0 : ℝ) 1 then ⟨(γ t).ofWithMetric, hγ_U t ht⟩ else p
    let η_w : ℝ → WithMetric (h.restrictOpenTangentSpace U) :=
      WithMetric.toWithMetric (h.restrictOpenTangentSpace U) ∘ η
    have hη_sm : ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Icc 0 1) := by
      have hval_eq : EqOn ((Subtype.val : U → X) ∘ η) (WithMetric.ofWithMetric ∘ γ) (Icc 0 1) :=
        fun t ht ↦ by simp only [Function.comp_apply, η, ht, ↓reduceDIte]
      have hval_sm : ContMDiffOn 𝓘(ℝ, ℝ) I 1 ((Subtype.val : U → X) ∘ η) (Icc 0 1) :=
        (WithMetric.contMDiff_ofWithMetric.comp_contMDiffOn hγ).congr hval_eq
      intro t ht
      exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..).mp (hval_sm t ht)
    have hηw_sm : ContMDiffOn 𝓘(ℝ, ℝ) I 1 η_w (Icc 0 1) :=
      WithMetric.contMDiff_toWithMetric.comp_contMDiffOn hη_sm
    have hηw0 : η_w 0 = WithMetric.toWithMetric (h.restrictOpenTangentSpace U) p := by
      simp only [η_w, Function.comp_apply, η, left_mem_Icc.mpr zero_le_one, ↓reduceDIte]
      congr 1; exact Subtype.ext (by simp [hγ0])
    have hηw1 : η_w 1 = WithMetric.toWithMetric (h.restrictOpenTangentSpace U) q := by
      simp only [η_w, Function.comp_apply, η, right_mem_Icc.mpr zero_le_one, ↓reduceDIte]
      congr 1; exact Subtype.ext (by simp [hγ1])
    have hlen_eq : pathELength I η_w 0 1 = pathELength I γ 0 1 := by
      rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo]
      refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
        (hγ.mdifferentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).mdifferentiableAt hnhds
      have hη_md : MDifferentiableAt 𝓘(ℝ, ℝ) I η t :=
        (hη_sm.mdifferentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).mdifferentiableAt hnhds
      have hηw_md : MDifferentiableAt 𝓘(ℝ, ℝ) I η_w t :=
        (hηw_sm.mdifferentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).mdifferentiableAt hnhds
      have hval_ev : ((Subtype.val : U → X) ∘ η) =ᶠ[𝓝 t] (WithMetric.ofWithMetric ∘ γ) :=
        eventuallyEq_of_mem hnhds fun s hs ↦ by
          simp only [Function.comp_apply, η, hs, ↓reduceDIte]
      have hvel_η_X : tangentSpaceOpenEquiv (I := I) (η t) (curveVelocity I η t) =
          curveVelocity I (WithMetric.ofWithMetric ∘ γ) t := by
        rw [tangentSpaceOpenEquiv_curveVelocity_subtypeVal hη_md, hval_ev.curveVelocity_eq]
      have hvel_ηw : mfderiv I I WithMetric.ofWithMetric (η_w t) (curveVelocity I η_w t) =
          curveVelocity I η t := by
        have hcomp : (WithMetric.ofWithMetric : WithMetric (h.restrictOpenTangentSpace U) → U) ∘
            η_w = η := funext fun s ↦
          WithMetric.ofWithMetric_toWithMetric (g := h.restrictOpenTangentSpace U) (η s)
        have hof : MDifferentiableAt I I
            (WithMetric.ofWithMetric : WithMetric (h.restrictOpenTangentSpace U) → U) (η_w t) :=
          WithMetric.contMDiff_ofWithMetric.mdifferentiable one_ne_zero (η_w t)
        rw [← curveVelocityWithin_univ,
          ← curveVelocityWithin_map (s := Set.univ) hof uniqueDiffWithinAt_univ
            hηw_md.mdifferentiableWithinAt,
          hcomp, curveVelocityWithin_univ]
      have hvel_γ : mfderiv I I WithMetric.ofWithMetric (γ t) (curveVelocity I γ t) =
          curveVelocity I (WithMetric.ofWithMetric ∘ γ) t := by
        have hof : MDifferentiableAt I I (WithMetric.ofWithMetric : WithMetric h → X) (γ t) :=
          WithMetric.contMDiff_ofWithMetric.mdifferentiable one_ne_zero (γ t)
        rw [← curveVelocityWithin_univ,
          ← curveVelocityWithin_map (s := Set.univ) hof uniqueDiffWithinAt_univ
            hγ_md.mdifferentiableWithinAt,
          curveVelocityWithin_univ]
      have hnorm1_cv : ‖curveVelocity I η_w t‖ ^ 2 =
          h.inner (γ t).ofWithMetric (curveVelocity I (WithMetric.ofWithMetric ∘ γ) t)
            (curveVelocity I (WithMetric.ofWithMetric ∘ γ) t) := by
        rw [← real_inner_self_eq_norm_sq, WithMetric.inner_def, hvel_ηw]
        change (h.restrictOpenTangentSpace U).inner (η t) (curveVelocity I η t)
          (curveVelocity I η t) = _
        rw [Bundle.ContMDiffRiemannianMetric.restrictOpenTangentSpace_inner, hvel_η_X]
        have hpt_eq : ((η t : U) : X) = (γ t).ofWithMetric := by
          simp only [η, Ioo_subset_Icc_self ht, ↓reduceDIte]
        rw [hpt_eq]
      have hnorm2_cv : ‖curveVelocity I γ t‖ ^ 2 =
          h.inner (γ t).ofWithMetric (curveVelocity I (WithMetric.ofWithMetric ∘ γ) t)
            (curveVelocity I (WithMetric.ofWithMetric ∘ γ) t) := by
        rw [← real_inner_self_eq_norm_sq, WithMetric.inner_def, hvel_γ]
      have hmf1 : ‖mfderiv 𝓘(ℝ, ℝ) I η_w t 1‖ = ‖curveVelocity I η_w t‖ := by
        simp only [curveVelocity_apply]; rfl
      have hmf2 : ‖mfderiv 𝓘(ℝ, ℝ) I γ t 1‖ = ‖curveVelocity I γ t‖ := by
        simp only [curveVelocity_apply]; rfl
      have hnorm_eq : ‖mfderiv 𝓘(ℝ, ℝ) I η_w t 1‖ = ‖mfderiv 𝓘(ℝ, ℝ) I γ t 1‖ := by
        rw [hmf1, hmf2]
        exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp (hnorm1_cv.trans hnorm2_cv.symm)
      rw [← ofReal_norm, ← ofReal_norm, hnorm_eq]
    have hed_U : edist (WithMetric.toWithMetric (h.restrictOpenTangentSpace U) p)
        (WithMetric.toWithMetric (h.restrictOpenTangentSpace U) q) ≤
        ENNReal.ofReal (dist (WithMetric.toWithMetric h (p : X))
          (WithMetric.toWithMetric h (q : X)) + ε) := by
      calc edist (WithMetric.toWithMetric (h.restrictOpenTangentSpace U) p)
              (WithMetric.toWithMetric (h.restrictOpenTangentSpace U) q)
          = riemannianEDist I (WithMetric.toWithMetric (h.restrictOpenTangentSpace U) p)
              (WithMetric.toWithMetric (h.restrictOpenTangentSpace U) q) :=
            IsRiemannianManifold.out _ _
        _ ≤ pathELength I η_w 0 1 := riemannianEDist_le_pathELength hηw_sm hηw0 hηw1 zero_le_one
        _ = pathELength I γ 0 1 := hlen_eq
        _ ≤ ENNReal.ofReal (dist (WithMetric.toWithMetric h (p : X))
              (WithMetric.toWithMetric h (q : X)) + δ) := hγ_len.le
        _ ≤ ENNReal.ofReal (dist (WithMetric.toWithMetric h (p : X))
              (WithMetric.toWithMetric h (q : X)) + ε) := by
            gcongr; exact min_le_left _ _
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hed_U
    exact hed_U
  calc (1 / C) * dist (WithMetric.toWithMetric (h.restrictOpenTangentSpace U) p)
        (WithMetric.toWithMetric (h.restrictOpenTangentSpace U) q)
      ≤ (1 / C) * dist (WithMetric.toWithMetric h (p : X)) (WithMetric.toWithMetric h (q : X)) :=
        mul_le_mul_of_nonneg_left hdist_le (by positivity)
    _ ≤ τ (q : X) - τ (p : X) := hU₁_bd (p : X) hp.1 (q : X) hq.1 (lipCausalLe_subtypeVal hpq)

end OpenCurvesAndRelations

/-! ### 3. Non-Vacuity Minkowski Open-Submanifold Witness -/

section OpenWitness

/-- Non-vacuity witness on the open upper half-plane `U = {(x, t) | 0 < t}` of `2`-dimensional
Minkowski space: `U` carries the restricted Lorentzian metric of signature `(1, 1)` and restricted
time orientation, and `(x, t) ↦ t` restricts to a locally anti-Lipschitz time function on `U` with a
concrete causal pair `(0, 1) ≤ (1, 2)`. -/
theorem exists_open_timeOrientation_minkowski_witness :
    let U : Opens (ℝ × ℝ) := ⟨{p : ℝ × ℝ | 0 < p.2}, isOpen_lt continuous_const continuous_snd⟩
    let _ : PreconnectedSpace U :=
      Subtype.preconnectedSpace (Convex.isPreconnected (E := ℝ × ℝ)
        (s := {p : ℝ × ℝ | 0 < p.2}) fun x hx y hy a b ha hb hab ↦ by
          change 0 < (a • x + b • y).2
          change 0 < x.2 at hx
          change 0 < y.2 at hy
          simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · rw [zero_add] at hab; subst hab; simpa only [zero_mul, one_mul, zero_add] using hy
          · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hb hy.le))
    IsLorentzianMetric 1 (minkowskiMetric2.restrictOpenTangentSpace U) ∧
      (∃ h : ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ) ∞ (ℝ × ℝ)
          (fun x : ℝ × ℝ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) x),
        IsLocallyAntiLipschitzTimeFunction
          (restrictOpenTimeOrientation minkowskiTimeOrientation2 U)
          (h.restrictOpenTangentSpace U) (Prod.snd ∘ Subtype.val : U → ℝ)) ∧
      LipCausalLe (restrictOpenTimeOrientation minkowskiTimeOrientation2 U)
        ⟨((0 : ℝ), (1 : ℝ)), by change (0 : ℝ) < (1 : ℝ); norm_num⟩
        ⟨((1 : ℝ), (2 : ℝ)), by change (0 : ℝ) < (2 : ℝ); norm_num⟩ := by
  intro U _
  refine ⟨isLorentzianMetric_restrictOpenTangentSpace isLorentzianMetric_minkowskiMetric2 U, ?_, ?_⟩
  · obtain ⟨h, -, -⟩ := exists_complete_contMDiffRiemannianMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ)
    exact ⟨h, isLocallyAntiLipschitzTimeFunction_restrictOpen_comp
      ((isAdmissibleTimeFunction_iff _ _ _).mp (minkowski_snd_isAdmissibleTimeFunction h)).1 U⟩
  · let γ : ℝ → U := fun t ↦ if ht : (-1 / 2 : ℝ) < t then
        ⟨(t, 1 + t), by change (0 : ℝ) < 1 + t; linarith⟩
      else ⟨(0, 1), by change (0 : ℝ) < (1 : ℝ); norm_num⟩
    have heq : EqOn ((Subtype.val : U → ℝ × ℝ) ∘ γ) (fun t : ℝ ↦ (t, 1 + t)) (Icc 0 1) :=
      fun t ht ↦ by
        simp only [Function.comp_apply, γ, (by linarith [ht.1] : (-1 / 2 : ℝ) < t), ↓reduceDIte]
    have hsm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun t : ℝ ↦ (t, 1 + t)) (Icc 0 1) :=
      contMDiffOn_iff_contDiffOn.mpr
        (contDiff_id.prodMk (contDiff_const.add contDiff_id)).contDiffOn
    have hfc_X : IsFutureCausalCurveOn minkowskiTimeOrientation2 ((Subtype.val : U → ℝ × ℝ) ∘ γ)
        0 1 := by
      refine (IsFutureCausalCurveOn.of_contMDiffOn zero_lt_one hsm fun t ht ↦ ?_).congr heq
      have hd : derivWithin (fun y : ℝ ↦ (y, 1 + y)) (Icc 0 1) t = (1, 1) := by
        have heq' : (fun y : ℝ ↦ (0, 1) + id y • ((1 : ℝ), (1 : ℝ))) =
            fun y : ℝ ↦ (y, 1 + y) := funext fun y ↦ by ext <;> simp
        simpa only [heq', one_smul] using
          (((hasDerivWithinAt_id t (Icc 0 1)).smul_const ((1 : ℝ), (1 : ℝ))).const_add
            (0, 1)).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
      rw [isFutureCausalVector_iff, minkowskiMetric2_apply, minkowskiMetric2_apply,
        minkowskiTimeOrientation2_apply, curveVelocityWithin_eq_derivWithin, hd]
      norm_num
    refine (lipCausalLe_iff _ _ _).mpr (Or.inr ⟨γ, 0, 1,
      (isLipFutureCausalCurveOn_restrictOpen_iff minkowskiTimeOrientation2 U γ 0 1).mpr
        hfc_X.isLipFutureCausalCurveOn, ?_, ?_⟩)
    · have h0 : (-1 / 2 : ℝ) < 0 := by norm_num
      exact Subtype.ext (by simp [γ, h0])
    · have h1 : (-1 / 2 : ℝ) < 1 := by norm_num
      exact Subtype.ext (by simp [γ, h1, one_add_one_eq_two])

end OpenWitness

end Manifold

end
