/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.Topology.Compactness.SigmaCompact
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Manifold.Riemannian.PathELength
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.ProperAction.CompactlyGenerated
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.Geometry.Manifold.Algebra.SMul
import TauCeti.Geometry.Manifold.GroupAction.Cutoff
import TauCeti.Geometry.Manifold.PartitionOfUnity.Invariant
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Conformal
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Complete Invariant Riemannian Metrics for Proper Smooth Actions

This module establishes the existence of complete `G`-invariant smooth Riemannian metrics on
connected smooth manifolds equipped with proper, properly discontinuous smooth actions, following
Kankaanrinta's conformal rescaling method.

## Main declarations

* `Riemannian.t2Space_withMetric`, `Riemannian.preconnectedSpace_withMetric`,
  `Riemannian.locallyCompactSpace_withMetric`, `Riemannian.t3Space_withMetric`: topological
  transfer theorems for `TauCeti.WithMetric g`.
* `Riemannian.withMetricIsometry`, `Riemannian.withMetricSMulIsometry`,
  `Riemannian.withMetricSMulIsometry_dist`: smooth Riemannian isometries on `TauCeti.WithMetric g`
  induced by metric-preserving diffeomorphisms and invariant group actions.
* `Riemannian.exists_invariant_contMDiffRiemannianMetric`: existence of a `G`-invariant smooth
  Riemannian metric via smooth cutoff averaging.
* `Riemannian.exists_quotientProper_contMDiffMap_invariant`: existence of a smooth `G`-invariant
  function dominating a compact exhaustion of the orbit space `M / G`.
* `Riemannian.IsCompleteInvariantRiemannianMetric`,
  `Riemannian.exists_complete_invariant_contMDiffRiemannianMetric`,
  `Riemannian.exists_complete_invariant_contMDiffRiemannianMetric_of_discrete`: existence of a
  `G`-invariant smooth Riemannian metric whose induced metric space `TauCeti.WithMetric g` is both
  proper and complete.
* `Riemannian.realIntTranslationMulAction`,
  `Riemannian.exists_complete_invariant_contMDiffRiemannianMetric_real_int`: non-trivial
  intended-domain witness for integer translations on `ℝ`.

## References

* Suyoung Choi, Tao Gong, *On Sections of Quotient maps by Isometries*, arXiv:2609.26452 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter Manifold Metric Set Topology
open scoped ContDiff ENNReal Manifold Pointwise Topology

noncomputable section

namespace Riemannian

/-! ### 1. Topological Properties of `TauCeti.WithMetric` -/

section WithMetricTopology

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {n : ℕ∞ω} {g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)}

/-- `TauCeti.WithMetric g` inherits the Hausdorff property from `M` via
`TauCeti.WithMetric.homeomorph`. -/
theorem t2Space_withMetric [T2Space M] : T2Space (TauCeti.WithMetric g) :=
  (TauCeti.WithMetric.homeomorph g).symm.t2Space

/-- `TauCeti.WithMetric g` inherits preconnectedness from `M` via
`TauCeti.WithMetric.homeomorph`. -/
theorem preconnectedSpace_withMetric [PreconnectedSpace M] :
    PreconnectedSpace (TauCeti.WithMetric g) :=
  PreconnectedSpace.mk <| by
    rw [← (TauCeti.WithMetric.homeomorph g).symm.surjective.range_eq, ← image_univ]
    exact isPreconnected_univ.image _
      (TauCeti.WithMetric.homeomorph g).symm.continuous.continuousOn

/-- `TauCeti.WithMetric g` inherits local compactness from `M` via
`TauCeti.WithMetric.homeomorph`. -/
theorem locallyCompactSpace_withMetric [LocallyCompactSpace M] :
    LocallyCompactSpace (TauCeti.WithMetric g) :=
  (TauCeti.WithMetric.homeomorph g).locallyCompactSpace_iff.mpr inferInstance

/-- `TauCeti.WithMetric g` over a finite-dimensional Hausdorff manifold is `T3Space`. -/
theorem t3Space_withMetric [FiniteDimensional ℝ E] [T2Space M] :
    T3Space (TauCeti.WithMetric g) := by
  let _ : T2Space (TauCeti.WithMetric g) := t2Space_withMetric
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let _ : LocallyCompactSpace (TauCeti.WithMetric g) := locallyCompactSpace_withMetric
  infer_instance

end WithMetricTopology

/-! ### 2. Riemannian Isometries on `TauCeti.WithMetric` -/

section WithMetricIsometry

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {n : ℕ∞ω}

/-- A smooth self-diffeomorphism `Φ` of `M` preserving `g.inner` induces a smooth Riemannian
isometry of `TauCeti.WithMetric g`. -/
def withMetricIsometry
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (Φ : M ≃ₘ^∞⟮I, I⟯ M)
    (hΦ : ∀ (x : M) (v w : TangentSpace I x),
      g.inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) = g.inner x v w) :
    TauCeti.RiemannianIsometry I I (TauCeti.WithMetric g) (TauCeti.WithMetric g) where
  toDiffeomorph :=
    { toEquiv :=
        { toFun := fun x ↦ TauCeti.WithMetric.toWithMetric g (Φ x.ofWithMetric)
          invFun := fun x ↦ TauCeti.WithMetric.toWithMetric g (Φ.symm x.ofWithMetric)
          left_inv := fun x ↦ by simp
          right_inv := fun x ↦ by simp }
      contMDiff_toFun :=
        TauCeti.WithMetric.contMDiff_toWithMetric.comp
          (Φ.contMDiff.comp TauCeti.WithMetric.contMDiff_ofWithMetric)
      contMDiff_invFun :=
        TauCeti.WithMetric.contMDiff_toWithMetric.comp
          (Φ.symm.contMDiff.comp TauCeti.WithMetric.contMDiff_ofWithMetric) }
  inner_mfderiv' x v w := by
    let Ψ : TauCeti.WithMetric g ≃ₘ^∞⟮I, I⟯ TauCeti.WithMetric g :=
      { toEquiv :=
          { toFun := fun y ↦ TauCeti.WithMetric.toWithMetric g (Φ y.ofWithMetric)
            invFun := fun y ↦ TauCeti.WithMetric.toWithMetric g (Φ.symm y.ofWithMetric)
            left_inv := fun y ↦ by simp
            right_inv := fun y ↦ by simp }
        contMDiff_toFun :=
          TauCeti.WithMetric.contMDiff_toWithMetric.comp
            (Φ.contMDiff.comp TauCeti.WithMetric.contMDiff_ofWithMetric)
        contMDiff_invFun :=
          TauCeti.WithMetric.contMDiff_toWithMetric.comp
            (Φ.symm.contMDiff.comp TauCeti.WithMetric.contMDiff_ofWithMetric) }
    have hΦ_md : MDifferentiableAt I I Φ x.ofWithMetric :=
      (Φ.contMDiff.mdifferentiable (by simp)) x.ofWithMetric
    have hof_md : MDifferentiableAt I I (TauCeti.WithMetric.ofWithMetric (g := g)) x :=
      (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric x).mdifferentiableAt
    have hΨ_md : MDifferentiableAt I I Ψ x := (Ψ.contMDiff.mdifferentiable (by simp)) x
    have hofΨ_md : MDifferentiableAt I I (TauCeti.WithMetric.ofWithMetric (g := g)) (Ψ x) :=
      (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric (Ψ x)).mdifferentiableAt
    have hdiff : ∀ u : TangentSpace I x,
        mfderiv I I TauCeti.WithMetric.ofWithMetric (Ψ x) (mfderiv I I Ψ x u) =
          mfderiv I I Φ x.ofWithMetric (mfderiv I I TauCeti.WithMetric.ofWithMetric x u) := by
      intro u
      have h1 := mfderiv_comp x hofΨ_md hΨ_md
      have h2 := mfderiv_comp x hΦ_md hof_md
      have hEq : mfderiv I I
          (TauCeti.WithMetric.ofWithMetric ∘ (Ψ : TauCeti.WithMetric g → TauCeti.WithMetric g)) x =
            mfderiv I I (Φ ∘ TauCeti.WithMetric.ofWithMetric) x := rfl
      rw [h1, h2] at hEq
      exact DFunLike.congr_fun hEq u
    rw [TauCeti.WithMetric.inner_def, TauCeti.WithMetric.inner_def]
    change g.inner (Φ x.ofWithMetric)
        (mfderiv I I TauCeti.WithMetric.ofWithMetric (Ψ x) (mfderiv I I Ψ x v))
        (mfderiv I I TauCeti.WithMetric.ofWithMetric (Ψ x) (mfderiv I I Ψ x w)) =
      g.inner x.ofWithMetric (mfderiv I I TauCeti.WithMetric.ofWithMetric x v)
        (mfderiv I I TauCeti.WithMetric.ofWithMetric x w)
    rw [hdiff v, hdiff w]
    exact hΦ x.ofWithMetric _ _

/-- Evaluation of `Riemannian.withMetricIsometry` on a point of `TauCeti.WithMetric g`. -/
@[simp, grind =]
theorem withMetricIsometry_apply
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (Φ : M ≃ₘ^∞⟮I, I⟯ M)
    (hΦ : ∀ (x : M) (v w : TangentSpace I x),
      g.inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) = g.inner x v w)
    (x : TauCeti.WithMetric g) :
    withMetricIsometry g Φ hΦ x = TauCeti.WithMetric.toWithMetric g (Φ x.ofWithMetric) := by
  change (withMetricIsometry g Φ hΦ).toDiffeomorph x = _
  rfl

/-- Given a `G`-invariant metric `g` and a pointwise smooth action `[ContMDiffConstSMul I ∞ G M]`,
each group element `γ : G` acts on `TauCeti.WithMetric g` as a smooth Riemannian isometry. -/
def withMetricSMulIsometry {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (hg : ∀ (γ : G) (x : M) (v w : TangentSpace I x),
      g.inner (γ • x) (mfderiv I I (fun y ↦ γ • y) x v) (mfderiv I I (fun y ↦ γ • y) x w) =
        g.inner x v w)
    (γ : G) :
    TauCeti.RiemannianIsometry I I (TauCeti.WithMetric g) (TauCeti.WithMetric g) :=
  withMetricIsometry g (Diffeomorph.constSmul I ∞ γ) fun x v w ↦ by
    have hcoe : (⇑(Diffeomorph.constSmul I ∞ γ : M ≃ₘ^∞⟮I, I⟯ M)) = fun y : M ↦ γ • y :=
      funext (Diffeomorph.constSmul_apply γ)
    have h := congrArg (fun f : M → M ↦
      g.inner (f x) (mfderiv I I f x v) (mfderiv I I f x w)) hcoe
    exact h.trans (hg γ x v w)

/-- Evaluation of `Riemannian.withMetricSMulIsometry` on a point of `TauCeti.WithMetric g`. -/
@[simp, grind =]
theorem withMetricSMulIsometry_apply {G : Type*} [Group G] [MulAction G M]
    [ContMDiffConstSMul I ∞ G M]
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (hg : ∀ (γ : G) (x : M) (v w : TangentSpace I x),
      g.inner (γ • x) (mfderiv I I (fun y ↦ γ • y) x v) (mfderiv I I (fun y ↦ γ • y) x w) =
        g.inner x v w)
    (γ : G) (x : TauCeti.WithMetric g) :
    withMetricSMulIsometry g hg γ x = TauCeti.WithMetric.toWithMetric g (γ • x.ofWithMetric) := by
  simp [withMetricSMulIsometry, Diffeomorph.constSmul_apply]

/-- Every element `γ : G` preserves the Riemannian metric distance on `TauCeti.WithMetric g`
induced by `TauCeti.MetricSpace.ofRiemannianMetric`. -/
theorem withMetricSMulIsometry_dist [PreconnectedSpace M] [T2Space M]
    {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (hg : ∀ (γ : G) (x : M) (v w : TangentSpace I x),
      g.inner (γ • x) (mfderiv I I (fun y ↦ γ • y) x v) (mfderiv I I (fun y ↦ γ • y) x w) =
        g.inner x v w)
    (γ : G) (x y : TauCeti.WithMetric g) :
    let _ : T3Space (TauCeti.WithMetric g) := t3Space_withMetric
    let _ : PreconnectedSpace (TauCeti.WithMetric g) := preconnectedSpace_withMetric
    let _ : MetricSpace (TauCeti.WithMetric g) :=
      TauCeti.MetricSpace.ofRiemannianMetric I (TauCeti.WithMetric g)
    dist (withMetricSMulIsometry g hg γ x) (withMetricSMulIsometry g hg γ y) = dist x y := by
  let _ : T3Space (TauCeti.WithMetric g) := t3Space_withMetric
  let _ : PreconnectedSpace (TauCeti.WithMetric g) := preconnectedSpace_withMetric
  let _ : MetricSpace (TauCeti.WithMetric g) :=
    TauCeti.MetricSpace.ofRiemannianMetric I (TauCeti.WithMetric g)
  exact (IsometryClass.isometry (withMetricSMulIsometry g hg γ)).dist_eq x y

/-- The action of `γ : G` on `M` preserves the Riemannian metric distance on
`TauCeti.WithMetric g` under `TauCeti.WithMetric.toWithMetric`. -/
theorem dist_toWithMetric_smul [PreconnectedSpace M] [T2Space M]
    {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (hg : ∀ (γ : G) (x : M) (v w : TangentSpace I x),
      g.inner (γ • x) (mfderiv I I (fun y ↦ γ • y) x v) (mfderiv I I (fun y ↦ γ • y) x w) =
        g.inner x v w)
    (γ : G) (x y : M) :
    let _ : T3Space (TauCeti.WithMetric g) := t3Space_withMetric
    let _ : PreconnectedSpace (TauCeti.WithMetric g) := preconnectedSpace_withMetric
    let _ : MetricSpace (TauCeti.WithMetric g) :=
      TauCeti.MetricSpace.ofRiemannianMetric I (TauCeti.WithMetric g)
    dist (TauCeti.WithMetric.toWithMetric g (γ • x)) (TauCeti.WithMetric.toWithMetric g (γ • y)) =
      dist (TauCeti.WithMetric.toWithMetric g x) (TauCeti.WithMetric.toWithMetric g y) := by
  let _ : T3Space (TauCeti.WithMetric g) := t3Space_withMetric
  let _ : PreconnectedSpace (TauCeti.WithMetric g) := preconnectedSpace_withMetric
  let _ : MetricSpace (TauCeti.WithMetric g) :=
    TauCeti.MetricSpace.ofRiemannianMetric I (TauCeti.WithMetric g)
  simpa only [withMetricSMulIsometry_apply, TauCeti.WithMetric.ofWithMetric_toWithMetric] using
    withMetricSMulIsometry_dist g hg γ (TauCeti.WithMetric.toWithMetric g x)
      (TauCeti.WithMetric.toWithMetric g y)

end WithMetricIsometry

/-! ### 3. Existence of Smooth Invariant Riemannian Metrics -/

section InvariantMetric

/-- Pulling back a Riemannian metric along `a • ·` and then `b • ·` agrees with pulling back
along `(b * a) • ·`. -/
private theorem inner_mfderiv_smul_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {n : ℕ∞ω}
    {G : Type*} [Group G] [MulAction G M]
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    {a b : G} {x : M}
    (ha : MDifferentiableAt I I (a • ·) x) (hb : MDifferentiableAt I I (b • ·) (a • x))
    (v w : TangentSpace I x) :
    g.inner (b • a • x) (mfderiv I I (b • ·) (a • x) (mfderiv I I (a • ·) x v))
        (mfderiv I I (b • ·) (a • x) (mfderiv I I (a • ·) x w)) =
      g.inner ((b * a) • x) (mfderiv I I ((b * a) • ·) x v) (mfderiv I I ((b * a) • ·) x w) := by
  have hcomp : (fun y : M ↦ b • y) ∘ (a • ·) = ((b * a) • ·) :=
    funext fun y ↦ (mul_smul b a y).symm
  have hd := mfderiv_comp x hb ha
  have h := congrArg (fun f : M → M ↦
    g.inner (f x) (mfderiv I I f x v) (mfderiv I I f x w)) hcomp
  simp only [hd, ContinuousLinearMap.comp_apply, Function.comp_apply] at h
  convert! h using 1

/-- Every finite-dimensional second-countable Hausdorff smooth manifold carrying a smooth,
properly discontinuous group action admits a `G`-invariant smooth Riemannian metric. -/
theorem exists_invariant_contMDiffRiemannianMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    [SecondCountableTopology M] [IsManifold I ∞ M]
    {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    [ProperlyDiscontinuousSMul G M] :
    ∃ g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
      ∀ (γ : G) (x : M) (v w : TangentSpace I x),
        g.inner (γ • x) (mfderiv I I (fun y ↦ γ • y) x v)
            (mfderiv I I (fun y ↦ γ • y) x w) = g.inner x v w := by
  classical
  let _ : ContinuousConstSMul G M := ContMDiffConstSMul.continuousConstSMul (I := I) ∞
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let _ : SigmaCompactSpace M := inferInstance
  obtain ⟨g₀⟩ := TauCeti.nonempty_contMDiffRiemannianMetric (IB := I) (n := (⊤ : ℕ∞)) (B := M)
    (F := E) (E := fun x : M ↦ TangentSpace I x)
  obtain ⟨c, hc, hcs⟩ := TauCeti.MulAction.exists_isCutoff_contMDiff (I := I) (M := M) (n := ⊤) G
  let p (γ : G) : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
    g₀.pullback (Diffeomorph.constSmul I ∞ γ) (Diffeomorph.constSmul I ∞ γ).contMDiff
      fun _ ↦ ((Diffeomorph.constSmul I ∞ γ).isInvertible_mfderiv (by simp)).injective
  let B (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    ∑ᶠ γ : G, c (γ • x) • (p γ).inner x
  have hB_sum (x : M) :
      B x = ∑ γ ∈ (hc.hasFiniteSupport x).toFinset, c (γ • x) • (p γ).inner x :=
    finsum_eq_sum_of_support_subset _ fun γ hγ ↦
      Finset.mem_coe.mpr <| (hc.hasFiniteSupport x).mem_toFinset.mpr fun h0 ↦
        hγ (by simp [h0])
  have hc_sum (x : M) : ∑ γ ∈ (hc.hasFiniteSupport x).toFinset, c (γ • x) = 1 := by
    rw [← finsum_eq_sum_of_support_subset _ fun γ hγ ↦
      Finset.mem_coe.mpr ((hc.hasFiniteSupport x).mem_toFinset.mpr hγ)]
    exact hc.finsum_smul_eq_one x
  have hconv (x : M) : B x ∈ {q : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ |
      (∀ v w, q v w = q w v) ∧ (∀ v, v ≠ 0 → 0 < q v v) ∧
        Bornology.IsVonNBounded ℝ {v | q v v < 1}} := by
    have hcm := (TauCeti.convex_setOfPred_symm_pos_isVonNBounded
        (V := TangentSpace I x)).centerMass_mem
      (t := (hc.hasFiniteSupport x).toFinset) (w := fun γ ↦ c (γ • x))
      (z := fun γ ↦ (p γ).inner x) (fun γ _ ↦ hc.nonneg _)
      (by rw [hc_sum x]; exact zero_lt_one)
      (fun γ _ ↦ ⟨(p γ).symm x, (p γ).pos x, (p γ).isVonNBounded x⟩)
    simpa only [Finset.centerMass, hc_sum x, inv_one, one_smul, ← hB_sum x] using hcm
  have hsmooth : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (B x)) := by
    intro x₀
    obtain ⟨K, hK, hKx₀⟩ := exists_compact_mem_nhds x₀
    let F := (hc.finite_smul_inter_tsupport hK).toFinset
    have hF : ∀ x ∈ K, B x = ∑ γ ∈ F, c (γ • x) • (p γ).inner x := fun x hx ↦
      finsum_eq_sum_of_support_subset _ fun γ hγ ↦ by
        refine Finset.mem_coe.mpr ((hc.finite_smul_inter_tsupport hK).mem_toFinset.mpr ?_)
        refine ⟨γ • x, smul_mem_smul_set hx, subset_tsupport c fun h0 ↦ hγ (by simp [h0])⟩
    have hsec : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
          (∑ γ ∈ F, c (γ • x) • (p γ).inner x)) x₀ := by
      refine ContMDiffAt.sum_section fun γ _ ↦ ?_
      exact ((hcs.comp (contMDiff_const_smul γ)).contMDiffAt).smul_section ((p γ).contMDiff x₀)
    refine hsec.congr_of_eventuallyEq ?_
    filter_upwards [hKx₀] with x hx
    simp [hF x hx]
  let g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
    { inner := B
      symm := fun x ↦ (hconv x).1
      pos := fun x ↦ (hconv x).2.1
      isVonNBounded := fun x ↦ (hconv x).2.2
      contMDiff := hsmooth }
  refine ⟨g, fun h x v w ↦ ?_⟩
  have hB_apply (y : M) (u₁ u₂ : TangentSpace I y) :
      B y u₁ u₂ = ∑ᶠ γ : G, c (γ • y) * (p γ).inner y u₁ u₂ := by
    rw [hB_sum y]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [← finsum_eq_sum_of_support_subset _ fun γ hγ ↦ Finset.mem_coe.mpr <|
      (hc.hasFiniteSupport y).mem_toFinset.mpr fun h0 ↦ hγ (by simp [h0])]
  change B (h • x) (mfderiv I I (fun y ↦ h • y) x v) (mfderiv I I (fun y ↦ h • y) x w) = B x v w
  rw [hB_apply, hB_apply]
  have hterm : ∀ γ : G,
      c (γ • h • x) * (p γ).inner (h • x) (mfderiv I I (fun y ↦ h • y) x v)
          (mfderiv I I (fun y ↦ h • y) x w) =
        c ((γ * h) • x) * (p (γ * h)).inner x v w := fun γ ↦ by
    rw [mul_smul]
    congr 1
    simp only [p, ContMDiffRiemannianMetric.pullback_inner, Diffeomorph.coe_constSmul]
    exact inner_mfderiv_smul_comp g₀
      ((contMDiff_const_smul (I := I) (n := ∞) h).mdifferentiableAt (by simp))
      ((contMDiff_const_smul (I := I) (n := ∞) γ).mdifferentiableAt (by simp)) v w
  simp_rw [hterm]
  exact finsum_comp_equiv (Equiv.mulRight h) (f := fun γ ↦ c (γ • x) * (p γ).inner x v w)

end InvariantMetric

/-! ### 4. Invariant Quotient-Proper Smooth Functions -/

section QuotientProper

/-- On a finite-dimensional second-countable Hausdorff smooth manifold carrying a proper, properly
discontinuous smooth action of `G`, there exists a smooth `G`-invariant nonnegative function
`f : M → ℝ` and a compact exhaustion `L` of `M / G` such that `L.find (q x) ≤ f x` everywhere. -/
theorem exists_quotientProper_contMDiffMap_invariant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    [SecondCountableTopology M] [IsManifold I ∞ M]
    {G : Type*} [TopologicalSpace G] [Group G] [MulAction G M]
    [ContMDiffConstSMul I ∞ G M] [ProperlyDiscontinuousSMul G M] [ProperSMul G M] :
    ∃ (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (L : CompactExhaustion (MulAction.orbitRel.Quotient G M)),
      (∀ (γ : G) (x : M), f (γ • x) = f x) ∧ (∀ x : M, 0 ≤ f x) ∧
        ∀ x : M, (L.find (Quotient.mk (MulAction.orbitRel G M) x) : ℝ) ≤ f x := by
  classical
  let _ : ContinuousConstSMul G M := ContMDiffConstSMul.continuousConstSMul (I := I) ∞
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let _ : SigmaCompactSpace M := inferInstance
  let q : M → MulAction.orbitRel.Quotient G M := Quotient.mk (MulAction.orbitRel G M)
  have hq_open : IsOpenQuotientMap q := MulAction.isOpenQuotientMap_quotientMk
  let _ : T2Space (MulAction.orbitRel.Quotient G M) := t2Space_quotient_mulAction_of_properSMul
  let _ : LocallyCompactSpace (MulAction.orbitRel.Quotient G M) := hq_open.locallyCompactSpace
  let _ : SigmaCompactSpace (MulAction.orbitRel.Quotient G M) :=
    ⟨⟨fun n ↦ q '' compactCovering M n,
      fun n ↦ (isCompact_compactCovering M n).image hq_open.continuous, by
        rw [← image_iUnion, iUnion_compactCovering, image_univ, hq_open.surjective.range_eq]⟩⟩
  let L : CompactExhaustion (MulAction.orbitRel.Quotient G M) := CompactExhaustion.choice _
  let U : ℕ → Set M := fun n ↦ q ⁻¹' interior (L n)
  have hU_open : ∀ n, IsOpen (U n) := fun n ↦ isOpen_interior.preimage hq_open.continuous
  have hU_cov : (univ : Set M) ⊆ ⋃ n, U n := by
    intro x _
    obtain ⟨n, hn⟩ := L.exists_mem (q x)
    exact mem_iUnion.mpr ⟨n + 1, L.subset_interior_succ n hn⟩
  have hU_inv : ∀ (γ : G) (n : ℕ), ∀ x ∈ U n, γ • x ∈ U n := fun γ n x hx ↦ by
    change q (γ • x) ∈ interior (L n)
    rwa [show q (γ • x) = q x from Quotient.sound ⟨γ, rfl⟩]
  obtain ⟨ρ, hρ_sub, hρ_inv⟩ := SmoothPartitionOfUnity.exists_isSubordinate_smul_invariant
    (E := E) (H := H) (I := I) isClosed_univ (fun _ _ _ ↦ trivial) U hU_open hU_cov hU_inv
  have hlf : LocallyFinite fun n : ℕ ↦ Function.support (fun x : M ↦ (n : ℝ) * ρ n x) :=
    ρ.locallyFinite.subset fun _ _ hx ↦ right_ne_zero_of_mul hx
  have hf_sm : ContMDiff I 𝓘(ℝ) ∞ (fun x : M ↦ ∑ᶠ n : ℕ, (n : ℝ) * ρ n x) :=
    contMDiff_finsum (fun n ↦ contMDiff_const.mul (ρ n).contMDiff) hlf
  let f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ := ⟨fun x ↦ ∑ᶠ n : ℕ, (n : ℝ) * ρ n x, hf_sm⟩
  refine ⟨f, L, fun γ x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · change (∑ᶠ n : ℕ, (n : ℝ) * ρ n (γ • x)) = ∑ᶠ n : ℕ, (n : ℝ) * ρ n x
    exact finsum_congr fun n ↦ by rw [hρ_inv n γ x]
  · exact finsum_nonneg fun n ↦ mul_nonneg (Nat.cast_nonneg n) (ρ.nonneg n x)
  · let S := (ρ.locallyFinite.point_finite x).toFinset
    have hf_eq : f x = ∑ n ∈ S, (n : ℝ) * ρ n x := by
      refine finsum_eq_sum_of_support_subset _ fun n hn ↦ ?_
      exact Finset.mem_coe.mpr ((ρ.locallyFinite.point_finite x).mem_toFinset.mpr
        (right_ne_zero_of_mul hn))
    have hρ_sum : ∑ n ∈ S, ρ n x = 1 := by
      rw [← finsum_eq_sum_of_support_subset _ fun n hn ↦
        Finset.mem_coe.mpr ((ρ.locallyFinite.point_finite x).mem_toFinset.mpr hn)]
      exact ρ.sum_eq_one (mem_univ x)
    have hle : ∀ n ∈ S, (L.find (q x) : ℝ) * ρ n x ≤ (n : ℝ) * ρ n x := fun n hn ↦ by
      have hnz : ρ n x ≠ 0 := (ρ.locallyFinite.point_finite x).mem_toFinset.mp hn
      have hxU : x ∈ U n := hρ_sub n (subset_tsupport _ hnz)
      have hqn : L.find (q x) ≤ n := L.mem_iff_find_le.mp (interior_subset hxU)
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hqn) (ρ.nonneg n x)
    calc (L.find (q x) : ℝ) = (L.find (q x) : ℝ) * ∑ n ∈ S, ρ n x := by rw [hρ_sum, mul_one]
      _ = ∑ n ∈ S, (L.find (q x) : ℝ) * ρ n x := Finset.mul_sum ..
      _ ≤ ∑ n ∈ S, (n : ℝ) * ρ n x := Finset.sum_le_sum hle
      _ = f x := hf_eq.symm

end QuotientProper

/-! ### 5. Kankaanrinta's Complete Invariant Riemannian Metric Theorem -/

section CompleteInvariantMetric

/-- Conformal rescaling by `φ ≥ 1 + ‖∇_{g₁} f‖²` makes `f` 1-Lipschitz for `riemannianEDist`. -/
private theorem ofReal_abs_sub_le_riemannianEDist_rescale
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφ_pos : ∀ x, 0 < φ x)
    (hφ_ge : ∀ x, 1 + ‖TauCeti.Manifold.mgradient I (f ∘ TauCeti.WithMetric.ofWithMetric)
      (TauCeti.WithMetric.toWithMetric g₁ x)‖ ^ 2 ≤ φ x)
    (p q : M) :
    ENNReal.ofReal |f q - f p| ≤
      Manifold.riemannianEDist I (TauCeti.WithMetric.toWithMetric (g₁.rescale φ hφ hφ_pos) p)
        (TauCeti.WithMetric.toWithMetric (g₁.rescale φ hφ hφ_pos) q) := by
  let g := g₁.rescale φ hφ hφ_pos
  refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ hγ0 hγ1 hγ ↦ ?_
  let u : ℝ → ℝ := (f ∘ TauCeti.WithMetric.ofWithMetric) ∘ γ
  have hf_with :
      ContMDiff I 𝓘(ℝ) ∞ (f ∘ TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → ℝ) :=
    hf.comp TauCeti.WithMetric.contMDiff_ofWithMetric
  have hu_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 u (Icc 0 1) :=
    (hf_with.of_le (by simp)).comp_contMDiffOn hγ
  have hu_cd : ContDiffOn ℝ 1 u (Icc 0 1) := contMDiffOn_iff_contDiffOn.mp hu_sm
  have hu_cont : ContinuousOn u (Icc 0 1) := hu_cd.continuousOn
  have hderiv_at : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt u (mvfderiv I (f ∘ TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → ℝ)
        (γ t) (TauCeti.Manifold.curveVelocity I γ t)) t := by
    intro t ht
    have hγ_at : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t := hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)
    have hmd_γ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := hγ_at.mdifferentiableAt one_ne_zero
    have hhas : HasMFDerivAt 𝓘(ℝ, ℝ) I γ t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (TauCeti.Manifold.curveVelocity I γ t)) := by
      have heq : (1 : ℝ →L[ℝ] ℝ).smulRight (TauCeti.Manifold.curveVelocity I γ t) =
          mfderiv 𝓘(ℝ, ℝ) I γ t :=
        ContinuousLinearMap.ext_ring <| by
          change (1 : ℝ) • TauCeti.Manifold.curveVelocity I γ t =
            mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)
          rw [one_smul, TauCeti.Manifold.curveVelocity_apply]
      rw [heq]
      exact hmd_γ.hasMFDerivAt
    exact TauCeti.Manifold.hasDerivAt_comp_curve (hf_with.mdifferentiable (by simp) (γ t)) hhas
  have hbound : ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖mvfderiv I (f ∘ TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → ℝ) (γ t)
        (TauCeti.Manifold.curveVelocity I γ t)‖ ≤
        ‖TauCeti.Manifold.curveVelocity I γ t‖ := by
    intro t _
    set x : TauCeti.WithMetric g := γ t
    set v : TangentSpace I x := TauCeti.Manifold.curveVelocity I γ t
    have hmvf :
        mvfderiv I (f ∘ TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → ℝ) x v =
          inner ℝ (TauCeti.Manifold.mgradient I
            (f ∘ TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → ℝ) x) v :=
      (TauCeti.Manifold.inner_mgradient (I := I)
        (f := (f ∘ TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → ℝ)) v).symm
    rw [hmvf, Real.norm_eq_abs]
    have hcs := abs_real_inner_le_norm (TauCeti.Manifold.mgradient I
      (f ∘ TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → ℝ) x) v
    have hgrad_le : ‖TauCeti.Manifold.mgradient I
        (f ∘ TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → ℝ) x‖ ≤ 1 := by
      have hsq : ‖TauCeti.Manifold.mgradient I
          (f ∘ TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → ℝ) x‖ ^ 2 ≤ 1 := by
        rw [← real_inner_self_eq_norm_sq]
        have hx_eq : x = TauCeti.WithMetric.toWithMetric g x.ofWithMetric :=
          (TauCeti.WithMetric.toWithMetric_ofWithMetric g x).symm
        rw [hx_eq, TauCeti.WithMetric.inner_mgradient_rescale
          (g := g₁) (hf := hφ) (hf_pos := hφ_pos), real_inner_self_eq_norm_sq]
        have hpos : 0 < φ x.ofWithMetric := hφ_pos x.ofWithMetric
        have hge := hφ_ge x.ofWithMetric
        rw [inv_mul_le_iff₀ hpos, mul_one]
        linarith
      nlinarith [norm_nonneg (TauCeti.Manifold.mgradient I
        (f ∘ TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → ℝ) x)]
    calc |inner ℝ (TauCeti.Manifold.mgradient I
            (f ∘ TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → ℝ) x) v|
        ≤ ‖TauCeti.Manifold.mgradient I
            (f ∘ TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → ℝ) x‖ * ‖v‖ := hcs
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hgrad_le (norm_nonneg v)
      _ = ‖v‖ := one_mul _
  have hu'_cont : ContinuousOn (derivWithin u (Icc 0 1)) (Icc 0 1) :=
    hu_cd.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hint_u' : IntervalIntegrable (derivWithin u (Icc 0 1)) MeasureTheory.volume 0 1 :=
    hu'_cont.intervalIntegrable_of_Icc zero_le_one
  have hderiv_eq : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt u (derivWithin u (Icc 0 1) t) t := by
    intro t ht
    have h := hderiv_at t ht
    have heq : derivWithin u (Icc 0 1) t =
        mvfderiv I (f ∘ TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → ℝ) (γ t)
          (TauCeti.Manifold.curveVelocity I γ t) := by
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
      exact h.deriv
    rwa [heq]
  have hftc : ∫ t in (0 : ℝ)..1, derivWithin u (Icc 0 1) t = u 1 - u 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hu_cont hderiv_eq hint_u'
  have hu0 : u 0 = f p := by simp [u, hγ0]
  have hu1 : u 1 = f q := by simp [u, hγ1]
  have hdiff_le : |f q - f p| ≤ ∫ t in Ioo (0 : ℝ) 1, ‖derivWithin u (Icc 0 1) t‖ := by
    rw [← hu0, ← hu1, ← hftc, ← Real.norm_eq_abs]
    calc ‖∫ t in (0 : ℝ)..1, derivWithin u (Icc 0 1) t‖
        ≤ ∫ t in (0 : ℝ)..1, ‖derivWithin u (Icc 0 1) t‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ = ∫ t in Ioc (0 : ℝ) 1, ‖derivWithin u (Icc 0 1) t‖ :=
          intervalIntegral.integral_of_le zero_le_one
      _ = ∫ t in Ioo (0 : ℝ) 1, ‖derivWithin u (Icc 0 1) t‖ :=
          MeasureTheory.integral_Ioc_eq_integral_Ioo
  calc ENNReal.ofReal |f q - f p|
      ≤ ENNReal.ofReal (∫ t in Ioo (0 : ℝ) 1, ‖derivWithin u (Icc 0 1) t‖) :=
        ENNReal.ofReal_le_ofReal hdiff_le
    _ = ∫⁻ t in Ioo (0 : ℝ) 1, ‖derivWithin u (Icc 0 1) t‖ₑ := by
        rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm
          ((hu'_cont.integrableOn_Icc).mono_set Ioo_subset_Icc_self)]
    _ ≤ ∫⁻ t in Ioo (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)‖ₑ := by
        refine MeasureTheory.setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
        have h := hderiv_at t ht
        have heq : derivWithin u (Icc 0 1) t =
            mvfderiv I (f ∘ TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → ℝ) (γ t)
              (TauCeti.Manifold.curveVelocity I γ t) := by
          rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
          exact h.deriv
        rw [heq, ← TauCeti.Manifold.curveVelocity_apply, ← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hbound t ht)
    _ = Manifold.pathELength I γ 0 1 := Manifold.pathELength_eq_lintegral_mfderiv_Ioo.symm

/-- Ordered product `s 0 * s 1 * ⋯ * s (n - 1)` in a possibly non-commutative monoid. -/
private def stepProd {G : Type*} [One G] [Mul G] (s : ℕ → G) : ℕ → G
  | 0 => 1
  | m + 1 => stepProd s m * s m

/-- Shifting indices splits off the leftmost factor of `stepProd`. -/
private theorem stepProd_succ_left {G : Type*} [Monoid G] (s : ℕ → G) (n : ℕ) :
    stepProd s (n + 1) = s 0 * stepProd (fun j ↦ s (j + 1)) n := by
  induction n with
  | zero => simp [stepProd]
  | succ n ih =>
    change stepProd s (n + 1) * s (n + 1) = s 0 * (stepProd (fun j ↦ s (j + 1)) n * s (n + 1))
    rw [ih, mul_assoc]

/-- Inductive containment for a finite chain of small metric steps in `TauCeti.WithMetric g`:
iterating `F₁ = {k : G | (k • K₂ ∩ K₂).Nonempty}` captures ordered products of step multipliers. -/
private theorem stepProd_smul_mem_stepCompact
    {G M : Type*} [Group G] [MulAction G M] (F₁ : Set G) (K₂ : Set M)
    (B : ℕ → Set M) (hB0 : B 0 = K₂)
    (hBs : ∀ m, B (m + 1) = (fun p : G × M ↦ p.1 • p.2) '' (F₁ ×ˢ B m))
    (n : ℕ) :
    ∀ (s : ℕ → G), (∀ j < n, s j ∈ F₁) → ∀ u ∈ K₂,
      stepProd s n • u ∈ B n := by
  induction n with
  | zero =>
    intro s _ u hu
    simpa [stepProd, hB0] using hu
  | succ n ih =>
    intro s hs u hu
    rw [stepProd_succ_left, mul_smul, hBs n]
    refine ⟨(s 0, stepProd (fun j ↦ s (j + 1)) n • u), ⟨hs 0 (Nat.zero_lt_succ n), ?_⟩, rfl⟩
    exact ih (fun j ↦ s (j + 1)) (fun j hj ↦ hs (j + 1) (Nat.succ_lt_succ hj)) u hu

/-- Properness of `TauCeti.WithMetric g` for the conformally rescaled `G`-invariant metric. -/
private theorem properSpace_withMetric_of_quotientProper
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [PreconnectedSpace M] [T2Space M]
    [IsManifold I ∞ M]
    {G : Type*} [TopologicalSpace G] [Group G] [MulAction G M]
    [ContMDiffConstSMul I ∞ G M] [ProperSMul G M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg_inv : ∀ (γ : G) (x : M) (v w : TangentSpace I x),
      g.inner (γ • x) (mfderiv I I (fun y ↦ γ • y) x v) (mfderiv I I (fun y ↦ γ • y) x w) =
        g.inner x v w)
    (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (L : CompactExhaustion (MulAction.orbitRel.Quotient G M))
    (hf_dom : ∀ x : M, (L.find (Quotient.mk (MulAction.orbitRel G M) x) : ℝ) ≤ f x)
    (hflip : ∀ p q : M, ENNReal.ofReal |f q - f p| ≤
      Manifold.riemannianEDist I (TauCeti.WithMetric.toWithMetric g p)
        (TauCeti.WithMetric.toWithMetric g q)) :
    let _ : T3Space (TauCeti.WithMetric g) := t3Space_withMetric
    let _ : PreconnectedSpace (TauCeti.WithMetric g) := preconnectedSpace_withMetric
    let _ : MetricSpace (TauCeti.WithMetric g) :=
      TauCeti.MetricSpace.ofRiemannianMetric I (TauCeti.WithMetric g)
    ProperSpace (TauCeti.WithMetric g) := by
  classical
  let _ : T3Space (TauCeti.WithMetric g) := t3Space_withMetric
  let _ : PreconnectedSpace (TauCeti.WithMetric g) := preconnectedSpace_withMetric
  let _ : MetricSpace (TauCeti.WithMetric g) :=
    TauCeti.MetricSpace.ofRiemannianMetric I (TauCeti.WithMetric g)
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let _ : LocallyCompactSpace (TauCeti.WithMetric g) := locallyCompactSpace_withMetric
  let _ : ContinuousConstSMul G M := ContMDiffConstSMul.continuousConstSMul (I := I) ∞
  let q : M → MulAction.orbitRel.Quotient G M := Quotient.mk (MulAction.orbitRel G M)
  have hq_open : IsOpenQuotientMap q := MulAction.isOpenQuotientMap_quotientMk
  refine ⟨fun z₀ r ↦ ?_⟩
  rcases lt_or_ge r 0 with hr | hr
  · rw [Metric.closedBall_eq_empty.mpr hr]
    exact isCompact_empty
  set p₀ : M := z₀.ofWithMetric
  have hz₀_eq : z₀ = TauCeti.WithMetric.toWithMetric g p₀ :=
    (TauCeti.WithMetric.toWithMetric_ofWithMetric g z₀).symm
  have hlip : ∀ a b : TauCeti.WithMetric g, |f b.ofWithMetric - f a.ofWithMetric| ≤ dist a b := by
    intro a b
    have ha : a = TauCeti.WithMetric.toWithMetric g a.ofWithMetric :=
      (TauCeti.WithMetric.toWithMetric_ofWithMetric g a).symm
    have hb : b = TauCeti.WithMetric.toWithMetric g b.ofWithMetric :=
      (TauCeti.WithMetric.toWithMetric_ofWithMetric g b).symm
    have h1 := hflip a.ofWithMetric b.ofWithMetric
    rw [← ha, ← hb] at h1
    rw [TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist I a b]
    have h2 := ENNReal.toReal_mono (TauCeti.Manifold.riemannianEDist_ne_top I a b) h1
    rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at h2
  let R : ℝ := max (f p₀ + r + 1) 0
  let k : ℕ := Nat.floor R
  have hLk_mem : ∀ x : M, f x ≤ f p₀ + r + 1 → q x ∈ L k := fun x hx ↦ by
    have hfx_le_R : f x ≤ R := hx.trans (le_max_left _ _)
    have hfind : L.find (q x) ≤ k := Nat.le_floor ((hf_dom x).trans hfx_le_R)
    exact L.mem_iff_find_le.mpr hfind
  choose N hN_comp hN_mem using fun x : M ↦ exists_compact_mem_nhds x
  have hcov : L k ⊆ ⋃ x : M, q '' interior (N x) := fun u _ ↦ by
    obtain ⟨x, rfl⟩ := hq_open.surjective u
    exact mem_iUnion.mpr ⟨x, x, mem_interior_iff_mem_nhds.mpr (hN_mem x), rfl⟩
  obtain ⟨S₀, hS₀⟩ := (L.isCompact k).elim_finite_subcover
    (fun x : M ↦ q '' interior (N x))
    (fun x ↦ hq_open.isOpenMap _ isOpen_interior) hcov
  let K₀ : Set M := insert p₀ (⋃ x ∈ S₀, N x)
  have hK₀_comp : IsCompact K₀ :=
    (S₀.isCompact_biUnion fun x _ ↦ hN_comp x).insert p₀
  have hK₀_cov : L k ⊆ q '' K₀ := by
    intro u hu
    obtain ⟨x, hxS₀, hx_im⟩ := mem_iUnion₂.mp (hS₀ hu)
    rcases hx_im with ⟨y, hy_int, rfl⟩
    exact ⟨y, Or.inr (mem_biUnion hxS₀ (interior_subset hy_int)), rfl⟩
  choose rBall hrBall_pos hrBall_comp using
    fun z : TauCeti.WithMetric g ↦ Metric.exists_isCompact_closedBall z
  have hK₀_with : IsCompact (TauCeti.WithMetric.toWithMetric g '' K₀) :=
    hK₀_comp.image TauCeti.WithMetric.continuous_toWithMetric
  obtain ⟨T, hT⟩ := hK₀_with.elim_finite_subcover
    (fun z : TauCeti.WithMetric g ↦ Metric.ball z (rBall z / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun w _ ↦ mem_iUnion.mpr ⟨w, Metric.mem_ball_self (half_pos (hrBall_pos w))⟩)
  have hT_ne : T.Nonempty := by
    have hz₀_in : z₀ ∈ TauCeti.WithMetric.toWithMetric g '' K₀ :=
      ⟨p₀, mem_insert _ _, hz₀_eq.symm⟩
    obtain ⟨z, hzT, _⟩ := mem_iUnion₂.mp (hT hz₀_in)
    exact ⟨z, hzT⟩
  let δ : ℝ := T.inf' hT_ne (fun z ↦ rBall z / 2)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hT_ne).mpr fun z _ ↦ half_pos (hrBall_pos z)
  let K₂ : Set M := TauCeti.WithMetric.ofWithMetric '' (⋃ z ∈ T, Metric.closedBall z (rBall z))
  have hK₂_comp : IsCompact K₂ :=
    (T.isCompact_biUnion fun z _ ↦ hrBall_comp z).image
      TauCeti.WithMetric.continuous_ofWithMetric
  have hK₀_sub_K₂ : K₀ ⊆ K₂ := fun u hu ↦ by
    obtain ⟨z, hzT, hzu⟩ := mem_iUnion₂.mp (hT ⟨u, hu, rfl⟩)
    refine ⟨TauCeti.WithMetric.toWithMetric g u, mem_biUnion hzT (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (half_le_self (hrBall_pos z).le) hzu)), rfl⟩
  have hδ_capture : ∀ u ∈ K₀, ∀ v : TauCeti.WithMetric g,
      dist (TauCeti.WithMetric.toWithMetric g u) v < δ → v.ofWithMetric ∈ K₂ := by
    intro u hu v huv
    obtain ⟨z, hzT, hzu⟩ := mem_iUnion₂.mp (hT ⟨u, hu, rfl⟩)
    have hδ_le : δ ≤ rBall z / 2 := Finset.inf'_le (fun w ↦ rBall w / 2) hzT
    have hzv : dist v z ≤ rBall z := by
      rw [dist_comm]
      exact le_of_lt <|
        calc dist z v ≤ dist z (TauCeti.WithMetric.toWithMetric g u) +
                dist (TauCeti.WithMetric.toWithMetric g u) v := dist_triangle _ _ _
          _ < rBall z / 2 + δ := add_lt_add (Metric.mem_ball'.mp hzu) huv
          _ ≤ rBall z / 2 + rBall z / 2 := by gcongr
          _ = rBall z := add_halves _
    exact ⟨v, mem_biUnion hzT hzv, rfl⟩
  let F₁ : Set G := {γ : G | (γ • K₂ ∩ K₂).Nonempty}
  have hF₁_comp : IsCompact F₁ := ProperSMul.isCompact_setOfPred_inter_nonempty hK₂_comp hK₂_comp
  let B : ℕ → Set M := Nat.rec K₂ fun _ S ↦ (fun p : G × M ↦ p.1 • p.2) '' (F₁ ×ˢ S)
  have hB_comp : ∀ m, IsCompact (B m) := fun m ↦ by
    induction m with
    | zero => exact hK₂_comp
    | succ m ih => exact (hF₁_comp.prod ih).image continuous_smul
  let K : ℕ := Nat.floor ((r + 1) / (δ / 2)) + 1
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hstep_lt : (r + 1) / K < δ / 2 := by
    rw [div_lt_iff₀ hK_pos]
    have hlt : (r + 1) / (δ / 2) < K := by
      dsimp only [K]
      push_cast
      exact Nat.lt_floor_add_one _
    rwa [div_lt_iff₀ (half_pos hδ_pos), mul_comm] at hlt
  have hp₀_K₀ : p₀ ∈ K₀ := mem_insert _ _
  have hsub : Metric.closedBall z₀ r ⊆ TauCeti.WithMetric.toWithMetric g '' B K := by
    intro y hy
    have hdist_lt : Manifold.riemannianEDist I z₀ y < ENNReal.ofReal (r + 1) := by
      rw [← IsRiemannianManifold.out (I := I) z₀ y, edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
        ((Metric.mem_closedBall'.mp hy).trans_lt (lt_add_one r))
    obtain ⟨γ, hγ0, hγ1, hγ_sm, hγ_len, -, -⟩ :=
      Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hdist_lt zero_lt_one
    have hspeed_cont : Continuous fun s : ℝ ↦ ‖TauCeti.Manifold.curveVelocity I γ s‖ := by
      have hcon := hγ_sm.contMDiffOn.continuousOn_norm_curveVelocityWithin uniqueMDiffOn_univ
      rw [continuousOn_univ] at hcon
      simpa only [TauCeti.Manifold.curveVelocityWithin_univ] using hcon
    let ℓ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, ‖TauCeti.Manifold.curveVelocity I γ s‖
    have hℓ_cont : Continuous ℓ :=
      intervalIntegral.continuous_primitive (fun a b ↦ hspeed_cont.intervalIntegrable a b) 0
    have hℓ0 : ℓ 0 = 0 := intervalIntegral.integral_same
    have hℓ_mono : MonotoneOn ℓ (Icc 0 1) := fun a _ b _ hab ↦ by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hspeed_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 a)
        (hspeed_cont.intervalIntegrable (μ := MeasureTheory.volume) a b)
      have hnn : 0 ≤ ∫ s in a..b, ‖TauCeti.Manifold.curveVelocity I γ s‖ :=
        intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _
      dsimp only [ℓ]
      linarith
    have hlen_eq : Manifold.pathELength I γ 0 1 = ENNReal.ofReal (ℓ 1) := by
      have h := hγ_sm.contMDiffOn.pathELength_eq_ofReal_integral_norm_curveVelocityWithin
        (a := 0) (b := 1) (subset_univ _)
      simpa only [TauCeti.Manifold.curveVelocityWithin_univ] using h
    have hℓ1_nn : 0 ≤ ℓ 1 := hℓ0 ▸ hℓ_mono (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one) zero_le_one
    have hℓ1_lt : ℓ 1 < r + 1 := by
      rw [hlen_eq] at hγ_len
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hγ_len
    have hdist_diff : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
        dist (γ a) (γ b) ≤ |ℓ b - ℓ a| := by
      intro a ha b hb
      rcases le_total a b with hab | hba
      · have hle := TauCeti.IsRiemannianManifold.dist_le_toReal_pathELength I
          hγ_sm.contMDiffOn rfl rfl hab ?_
        · have hpath := hγ_sm.contMDiffOn.pathELength_eq_ofReal_integral_norm_curveVelocityWithin
            (a := a) (b := b) (subset_univ _)
          simp only [TauCeti.Manifold.curveVelocityWithin_univ] at hpath
          have hint_ab : 0 ≤ ∫ s in a..b, ‖TauCeti.Manifold.curveVelocity I γ s‖ :=
            intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _
          rw [hpath, ENNReal.toReal_ofReal hint_ab] at hle
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (hspeed_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 a)
            (hspeed_cont.intervalIntegrable (μ := MeasureTheory.volume) a b)
          have heq_sub : ∫ s in a..b, ‖TauCeti.Manifold.curveVelocity I γ s‖ = ℓ b - ℓ a := by
            dsimp only [ℓ]
            linarith
          rw [heq_sub] at hle
          exact hle.trans (le_abs_self _)
        · have hpath := hγ_sm.contMDiffOn.pathELength_eq_ofReal_integral_norm_curveVelocityWithin
            (a := a) (b := b) (subset_univ _)
          rw [hpath]
          exact ENNReal.ofReal_ne_top
      · rw [dist_comm]
        have hle := TauCeti.IsRiemannianManifold.dist_le_toReal_pathELength I
          hγ_sm.contMDiffOn rfl rfl hba ?_
        · have hpath := hγ_sm.contMDiffOn.pathELength_eq_ofReal_integral_norm_curveVelocityWithin
            (a := b) (b := a) (subset_univ _)
          simp only [TauCeti.Manifold.curveVelocityWithin_univ] at hpath
          have hint_ba : 0 ≤ ∫ s in b..a, ‖TauCeti.Manifold.curveVelocity I γ s‖ :=
            intervalIntegral.integral_nonneg hba fun _ _ ↦ norm_nonneg _
          rw [hpath, ENNReal.toReal_ofReal hint_ba] at hle
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (hspeed_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 b)
            (hspeed_cont.intervalIntegrable (μ := MeasureTheory.volume) b a)
          have heq_sub : ∫ s in b..a, ‖TauCeti.Manifold.curveVelocity I γ s‖ = ℓ a - ℓ b := by
            dsimp only [ℓ]
            linarith
          rw [heq_sub] at hle
          exact hle.trans (abs_sub_comm (ℓ b) (ℓ a) ▸ le_abs_self _)
        · have hpath := hγ_sm.contMDiffOn.pathELength_eq_ofReal_integral_norm_curveVelocityWithin
            (a := b) (b := a) (subset_univ _)
          rw [hpath]
          exact ENNReal.ofReal_ne_top
    have ht_ex : ∀ i : ℕ, ∃ t ∈ Icc (0 : ℝ) 1,
        i ≤ K → ℓ t = ((i : ℝ) / K) * ℓ 1 := fun i ↦ by
      by_cases hi : i ≤ K
      · have hmem : ((i : ℝ) / K) * ℓ 1 ∈ Icc (ℓ 0) (ℓ 1) := by
          rw [hℓ0]
          refine ⟨by positivity, ?_⟩
          calc ((i : ℝ) / K) * ℓ 1 ≤ 1 * ℓ 1 := by
                gcongr
                exact (div_le_one hK_pos).mpr (Nat.cast_le.mpr hi)
            _ = ℓ 1 := one_mul _
        obtain ⟨t, ht_mem, ht_val⟩ := intermediate_value_Icc zero_le_one hℓ_cont.continuousOn hmem
        exact ⟨t, ht_mem, fun _ ↦ ht_val⟩
      · exact ⟨0, left_mem_Icc.mpr zero_le_one, fun h ↦ absurd h hi⟩
    choose t0 ht0_mem ht0_val using ht_ex
    let t : ℕ → ℝ := fun i ↦ if i = 0 then 0 else if i = K then 1 else t0 i
    have ht_spec : ∀ i ≤ K, t i ∈ Icc (0 : ℝ) 1 ∧ ℓ (t i) = ((i : ℝ) / K) * ℓ 1 := fun i hi ↦ by
      by_cases h0 : i = 0
      · subst h0
        simp [t, hℓ0]
      · by_cases hK : i = K
        · subst hK
          simp only [t, h0, ↓reduceIte, right_mem_Icc.mpr zero_le_one, true_and]
          rw [div_self hK_pos.ne', one_mul]
        · simp only [t, h0, ↓reduceIte, hK]
          exact ⟨ht0_mem i, ht0_val i hi⟩
    have hstep_dist : ∀ i < K, dist (γ (t i)) (γ (t (i + 1))) < δ := fun i hi ↦ by
      have hti := (ht_spec i hi.le).1
      have hti1 := (ht_spec (i + 1) hi).1
      have hvi := (ht_spec i hi.le).2
      have hvi1 := (ht_spec (i + 1) hi).2
      calc dist (γ (t i)) (γ (t (i + 1)))
          ≤ |ℓ (t (i + 1)) - ℓ (t i)| := hdist_diff _ hti _ hti1
        _ = |((i + 1 : ℕ) : ℝ) / K * ℓ 1 - (i : ℝ) / K * ℓ 1| := by rw [hvi1, hvi]
        _ = ℓ 1 / K := by
            push_cast
            have heq : ((i : ℝ) + 1) / K * ℓ 1 - (i : ℝ) / K * ℓ 1 = ℓ 1 / K := by ring
            rw [heq, abs_of_nonneg (div_nonneg hℓ1_nn hK_pos.le)]
        _ < (r + 1) / K := by gcongr
        _ < δ / 2 := hstep_lt
        _ < δ := half_lt_self hδ_pos
    have h_quot : ∀ i : ℕ, ∃ (h : G) (u : M), u ∈ K₀ ∧
        (i ≤ K → (γ (t i)).ofWithMetric = h • u) := fun i ↦ by
      by_cases hi : i ≤ K
      · have hti := (ht_spec i hi).1
        have hvi := (ht_spec i hi).2
        have hdist_0 : dist z₀ (γ (t i)) ≤ r + 1 := by
          rw [← hγ0]
          calc dist (γ 0) (γ (t i)) ≤ |ℓ (t i) - ℓ 0| :=
                hdist_diff 0 (left_mem_Icc.mpr zero_le_one) (t i) hti
            _ = ((i : ℝ) / K) * ℓ 1 := by
                rw [hℓ0, sub_zero, hvi, abs_of_nonneg (by positivity)]
            _ ≤ 1 * ℓ 1 := by gcongr; exact (div_le_one hK_pos).mpr (Nat.cast_le.mpr hi)
            _ = ℓ 1 := one_mul _
            _ ≤ r + 1 := hℓ1_lt.le
        have hf_ti : f (γ (t i)).ofWithMetric ≤ f p₀ + r + 1 := by
          have h1 := hlip z₀ (γ (t i))
          rw [abs_le] at h1
          linarith [h1.2]
        obtain ⟨u, huK₀, huq⟩ := hK₀_cov (hLk_mem _ hf_ti)
        obtain ⟨h, hh⟩ := Quotient.exact huq
        exact ⟨h⁻¹, u, huK₀, fun _ ↦ by simpa [eq_comm] using inv_smul_eq_iff.mpr hh.symm⟩
      · exact ⟨1, p₀, hp₀_K₀, fun h ↦ absurd h hi⟩
    choose h0 u0 hu0K₀ hγ0_eq using h_quot
    let h : ℕ → G := fun i ↦ if i = 0 then 1 else h0 i
    let u : ℕ → M := fun i ↦ if i = 0 then p₀ else u0 i
    have hu_spec : ∀ i ≤ K, u i ∈ K₀ ∧ (γ (t i)).ofWithMetric = h i • u i := fun i hi ↦ by
      by_cases h0z : i = 0
      · subst h0z
        simp [h, u, t, hγ0, p₀, hp₀_K₀]
      · simp only [h, u, h0z, ↓reduceIte]
        exact ⟨hu0K₀ i, hγ0_eq i hi⟩
    let s : ℕ → G := fun j ↦ (h j)⁻¹ * h (j + 1)
    have hsF₁ : ∀ j < K, s j ∈ F₁ := fun j hj ↦ by
      have hj0 := hu_spec j hj.le
      have hj1 := hu_spec (j + 1) hj
      have hdist_shift : dist (TauCeti.WithMetric.toWithMetric g (u j))
          (TauCeti.WithMetric.toWithMetric g ((h j)⁻¹ • (γ (t (j + 1))).ofWithMetric)) < δ := by
        have h1 : TauCeti.WithMetric.toWithMetric g (u j) =
            TauCeti.WithMetric.toWithMetric g ((h j)⁻¹ • (γ (t j)).ofWithMetric) := by
          rw [hj0.2, inv_smul_smul]
        rw [h1, dist_toWithMetric_smul g hg_inv]
        simpa only [TauCeti.WithMetric.toWithMetric_ofWithMetric] using hstep_dist j hj
      have hmem_K₂ := hδ_capture (u j) hj0.1 _ hdist_shift
      rw [TauCeti.WithMetric.ofWithMetric_toWithMetric] at hmem_K₂
      exact ⟨(h j)⁻¹ • (γ (t (j + 1))).ofWithMetric, by
        rw [hj1.2, ← mul_smul]
        exact smul_mem_smul_set (hK₀_sub_K₂ hj1.1), hmem_K₂⟩
    have hprod : ∀ m ≤ K, stepProd s m = (h 0)⁻¹ * h m := fun m hm ↦ by
      induction m with
      | zero => simp [stepProd]
      | succ m ih =>
        rw [stepProd, ih (Nat.le_of_succ_le hm)]
        simp [s, mul_assoc]
    have hK_mem : (γ (t K)).ofWithMetric ∈ B K := by
      have hprod_mem := stepProd_smul_mem_stepCompact F₁ K₂ B rfl (fun _ ↦ rfl) K s hsF₁
        (u K) (hK₀_sub_K₂ (hu_spec K le_rfl).1)
      have hh0 : h 0 = 1 := by simp [h]
      rw [hprod K le_rfl, hh0, inv_one, one_mul, ← (hu_spec K le_rfl).2] at hprod_mem
      exact hprod_mem
    have htK_eq : t K = 1 := by simp [t]
    rw [htK_eq, hγ1] at hK_mem
    exact ⟨y.ofWithMetric, hK_mem, TauCeti.WithMetric.toWithMetric_ofWithMetric g y⟩
  exact (hB_comp K |>.image TauCeti.WithMetric.continuous_toWithMetric).of_isClosed_subset
    Metric.isClosed_closedBall hsub

/-- **Kankaanrinta's complete invariant Riemannian metric theorem.** Every preconnected
finite-dimensional second-countable Hausdorff smooth manifold carrying a proper, properly
discontinuous smooth action of `G` admits a `G`-invariant smooth Riemannian metric `g` such that
`TauCeti.WithMetric g` (equipped with `TauCeti.MetricSpace.ofRiemannianMetric`) is both proper
and complete. -/
theorem exists_complete_invariant_contMDiffRiemannianMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [PreconnectedSpace M] [T2Space M]
    [SecondCountableTopology M] [IsManifold I ∞ M]
    {G : Type*} [TopologicalSpace G] [Group G] [MulAction G M]
    [ContMDiffConstSMul I ∞ G M] [ProperSMul G M] [ProperlyDiscontinuousSMul G M] :
    ∃ g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
      (∀ (γ : G) (x : M) (v w : TangentSpace I x),
        g.inner (γ • x) (mfderiv I I (fun y ↦ γ • y) x v) (mfderiv I I (fun y ↦ γ • y) x w) =
          g.inner x v w) ∧
      let _ : T3Space (TauCeti.WithMetric g) := t3Space_withMetric
      let _ : PreconnectedSpace (TauCeti.WithMetric g) := preconnectedSpace_withMetric
      let _ : MetricSpace (TauCeti.WithMetric g) :=
        TauCeti.MetricSpace.ofRiemannianMetric I (TauCeti.WithMetric g)
      ProperSpace (TauCeti.WithMetric g) ∧ CompleteSpace (TauCeti.WithMetric g) := by
  obtain ⟨g₁, hg₁⟩ := exists_invariant_contMDiffRiemannianMetric (I := I) (M := M) (G := G)
  obtain ⟨f, L, hf_inv, -, hf_dom⟩ :=
    exists_quotientProper_contMDiffMap_invariant (I := I) (M := M) (G := G)
  let φ : M → ℝ := fun x ↦ 1 + ‖TauCeti.Manifold.mgradient I
    (f ∘ TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g₁ → ℝ)
    (TauCeti.WithMetric.toWithMetric g₁ x)‖ ^ 2
  have hφ : ContMDiff I 𝓘(ℝ) ∞ φ := by
    let _ : IsManifold I ((∞ : ℕ∞ω) + 1) (TauCeti.WithMetric g₁) := by
      simpa using (inferInstance : IsManifold I ∞ (TauCeti.WithMetric g₁))
    have h1 : ContMDiff I 𝓘(ℝ) ∞
        (fun y : TauCeti.WithMetric g₁ ↦ ‖TauCeti.Manifold.mgradient I
          (f ∘ TauCeti.WithMetric.ofWithMetric) y‖ ^ 2) :=
      TauCeti.Manifold.contMDiff_norm_sq_mgradient (I := I) (n := ∞)
        (by simpa using f.contMDiff.comp TauCeti.WithMetric.contMDiff_ofWithMetric)
    exact contMDiff_const.add (h1.comp TauCeti.WithMetric.contMDiff_toWithMetric)
  have hφ_pos : ∀ x : M, 0 < φ x := fun x ↦ by positivity
  have hφ_inv : ∀ (γ : G) (x : M), φ (γ • x) = φ x := fun γ x ↦ by
    let Ψ := withMetricSMulIsometry g₁ hg₁ γ
    have hΨ := Ψ.isLocalRiemannianIsometry
    have hcomp : (f ∘ TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g₁ → ℝ) ∘ Ψ =
        f ∘ TauCeti.WithMetric.ofWithMetric := funext fun y ↦ by
      simp [Ψ, hf_inv]
    have hmd : MDifferentiableAt I 𝓘(ℝ)
        (f ∘ TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g₁ → ℝ)
        (Ψ (TauCeti.WithMetric.toWithMetric g₁ x)) :=
      (f.contMDiff.comp TauCeti.WithMetric.contMDiff_ofWithMetric).mdifferentiable (by simp) _
    have hgrad := hΨ.mfderiv_mgradient_comp hmd
    rw [hcomp] at hgrad
    have hnorm : 1 + ‖mfderiv I I Ψ (TauCeti.WithMetric.toWithMetric g₁ x)
          (TauCeti.Manifold.mgradient I (f ∘ TauCeti.WithMetric.ofWithMetric)
            (TauCeti.WithMetric.toWithMetric g₁ x))‖ ^ 2 =
        1 + ‖TauCeti.Manifold.mgradient I (f ∘ TauCeti.WithMetric.ofWithMetric)
          (Ψ (TauCeti.WithMetric.toWithMetric g₁ x))‖ ^ 2 := by
      rw [hgrad]
    rw [Ψ.norm_mfderiv, withMetricSMulIsometry_apply,
      TauCeti.WithMetric.ofWithMetric_toWithMetric] at hnorm
    exact hnorm.symm
  let g := g₁.rescale φ hφ hφ_pos
  have hg_inv : ∀ (γ : G) (x : M) (v w : TangentSpace I x),
      g.inner (γ • x) (mfderiv I I (fun y ↦ γ • y) x v) (mfderiv I I (fun y ↦ γ • y) x w) =
        g.inner x v w := fun γ x v w ↦ by
    simp only [g, ContMDiffRiemannianMetric.rescale_inner, hφ_inv γ x, hg₁ γ x v w]
  refine ⟨g, hg_inv, ?_⟩
  let _ : T3Space (TauCeti.WithMetric g) := t3Space_withMetric
  let _ : PreconnectedSpace (TauCeti.WithMetric g) := preconnectedSpace_withMetric
  let _ : MetricSpace (TauCeti.WithMetric g) :=
    TauCeti.MetricSpace.ofRiemannianMetric I (TauCeti.WithMetric g)
  have hproper : ProperSpace (TauCeti.WithMetric g) :=
    properSpace_withMetric_of_quotientProper g hg_inv f L hf_dom
      (ofReal_abs_sub_le_riemannianEDist_rescale g₁ f f.contMDiff hφ hφ_pos (fun _ ↦ le_rfl))
  exact ⟨hproper, complete_of_proper⟩

/-- Predicate stating that `g` is a `G`-invariant smooth Riemannian metric on `M` whose induced
metric space `TauCeti.WithMetric g` is both proper and complete. -/
def IsCompleteInvariantRiemannianMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [PreconnectedSpace M] [T2Space M]
    [IsManifold I 1 M] {n : ℕ∞ω}
    (G : Type*) [Group G] [MulAction G M]
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) : Prop :=
  (∀ (γ : G) (x : M) (v w : TangentSpace I x),
    g.inner (γ • x) (mfderiv I I (fun y ↦ γ • y) x v) (mfderiv I I (fun y ↦ γ • y) x w) =
      g.inner x v w) ∧
  let _ : T3Space (TauCeti.WithMetric g) := t3Space_withMetric
  let _ : PreconnectedSpace (TauCeti.WithMetric g) := preconnectedSpace_withMetric
  let _ : MetricSpace (TauCeti.WithMetric g) :=
    TauCeti.MetricSpace.ofRiemannianMetric I (TauCeti.WithMetric g)
  ProperSpace (TauCeti.WithMetric g) ∧ CompleteSpace (TauCeti.WithMetric g)

/-- Unfolding characterization of `Riemannian.IsCompleteInvariantRiemannianMetric`. -/
@[simp, grind =]
theorem isCompleteInvariantRiemannianMetric_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [PreconnectedSpace M] [T2Space M]
    [IsManifold I 1 M] {n : ℕ∞ω}
    {G : Type*} [Group G] [MulAction G M]
    {g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)} :
    IsCompleteInvariantRiemannianMetric G g ↔
      (∀ (γ : G) (x : M) (v w : TangentSpace I x),
        g.inner (γ • x) (mfderiv I I (fun y ↦ γ • y) x v) (mfderiv I I (fun y ↦ γ • y) x w) =
          g.inner x v w) ∧
      let _ : T3Space (TauCeti.WithMetric g) := t3Space_withMetric
      let _ : PreconnectedSpace (TauCeti.WithMetric g) := preconnectedSpace_withMetric
      let _ : MetricSpace (TauCeti.WithMetric g) :=
        TauCeti.MetricSpace.ofRiemannianMetric I (TauCeti.WithMetric g)
      ProperSpace (TauCeti.WithMetric g) ∧ CompleteSpace (TauCeti.WithMetric g) :=
  Iff.rfl

/-- Corollary of `Riemannian.exists_complete_invariant_contMDiffRiemannianMetric` for discrete
groups acting properly discontinuously by smooth maps (replacing `[ProperSMul G M]` with
`[DiscreteTopology G]` via `properlyDiscontinuousSMul_iff_properSMul`). -/
theorem exists_complete_invariant_contMDiffRiemannianMetric_of_discrete
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [PreconnectedSpace M] [T2Space M]
    [SecondCountableTopology M] [IsManifold I ∞ M]
    {G : Type*} [TopologicalSpace G] [DiscreteTopology G] [Group G] [MulAction G M]
    [ContMDiffConstSMul I ∞ G M] [ProperlyDiscontinuousSMul G M] :
    ∃ g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
      IsCompleteInvariantRiemannianMetric G g := by
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let _ : ContinuousConstSMul G M := ContMDiffConstSMul.continuousConstSMul (I := I) ∞
  let _ : ProperSMul G M := properlyDiscontinuousSMul_iff_properSMul.mp inferInstance
  exact exists_complete_invariant_contMDiffRiemannianMetric

/-- Corollary of `Riemannian.exists_complete_invariant_contMDiffRiemannianMetric` for a discrete
group with a proper smooth action (`[DiscreteTopology G]` and `[ProperSMul G M]`). -/
theorem exists_complete_invariant_contMDiffRiemannianMetric_of_discrete_properSMul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [PreconnectedSpace M] [T2Space M]
    [SecondCountableTopology M] [IsManifold I ∞ M]
    {G : Type*} [TopologicalSpace G] [DiscreteTopology G] [Group G] [MulAction G M]
    [ContMDiffConstSMul I ∞ G M] [ProperSMul G M] :
    ∃ g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
      IsCompleteInvariantRiemannianMetric G g := by
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let _ : ContinuousConstSMul G M := ContMDiffConstSMul.continuousConstSMul (I := I) ∞
  let _ : ProperlyDiscontinuousSMul G M :=
    properlyDiscontinuousSMul_iff_properSMul.mpr inferInstance
  exact exists_complete_invariant_contMDiffRiemannianMetric

/-- Topology-free corollary of `Riemannian.exists_complete_invariant_contMDiffRiemannianMetric`:
any properly discontinuous smooth action admits a complete invariant smooth Riemannian metric. -/
theorem exists_complete_invariant_contMDiffRiemannianMetric_of_properlyDiscontinuousSMul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [PreconnectedSpace M] [T2Space M]
    [SecondCountableTopology M] [IsManifold I ∞ M]
    {G : Type*} [Group G] [MulAction G M]
    [ContMDiffConstSMul I ∞ G M] [ProperlyDiscontinuousSMul G M] :
    ∃ g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
      IsCompleteInvariantRiemannianMetric G g := by
  let _ : TopologicalSpace G := ⊥
  let _ : DiscreteTopology G := ⟨rfl⟩
  exact exists_complete_invariant_contMDiffRiemannianMetric_of_discrete

end CompleteInvariantMetric

/-! ### 6. Non-Trivial Intended-Domain Witness (`Multiplicative ℤ` Acting on `ℝ`) -/

section RealIntWitness

/-- The translation action of `Multiplicative ℤ` on `ℝ`, sending `(g, x)` to `toAdd g + x`. -/
@[expose, instance_reducible]
def realIntTranslationMulAction : MulAction (Multiplicative ℤ) ℝ where
  smul g x := ((Multiplicative.toAdd g : ℤ) : ℝ) + x
  one_smul x := by
    change ((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) : ℝ) + x = x
    simp
  mul_smul g h x := by
    change ((Multiplicative.toAdd (g * h) : ℤ) : ℝ) + x =
      ((Multiplicative.toAdd g : ℤ) : ℝ) + (((Multiplicative.toAdd h : ℤ) : ℝ) + x)
    simp only [toAdd_mul, Int.cast_add]
    ring

/-- Evaluation of `Riemannian.realIntTranslationMulAction`. -/
@[simp, grind =]
theorem realIntTranslationMulAction_smul (g : Multiplicative ℤ) (x : ℝ) :
    @HSMul.hSMul _ _ _ (@instHSMul _ _ realIntTranslationMulAction.toSMul) g x =
      ((Multiplicative.toAdd g : ℤ) : ℝ) + x :=
  rfl

/-- The integer translation action of `Multiplicative ℤ` on `ℝ` is properly discontinuous. -/
theorem properlyDiscontinuousSMul_realIntTranslation :
    @ProperlyDiscontinuousSMul (Multiplicative ℤ) ℝ _ realIntTranslationMulAction.toSMul := by
  let _ : MulAction (Multiplicative ℤ) ℝ := realIntTranslationMulAction
  refine ⟨fun {K L} hK hL ↦ ?_⟩
  obtain ⟨rK, hrK⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨rL, hrL⟩ := hL.isBounded.subset_closedBall (0 : ℝ)
  refine Set.Finite.subset
    ((Set.finite_Icc (⌈-(rK + rL)⌉ : ℤ) ⌊rK + rL⌋).preimage Multiplicative.toAdd.injective.injOn)
    fun g ⟨y, ⟨x, hxK, hgx⟩, hyL⟩ ↦ ?_
  have hx' : |x| ≤ rK := by simpa [Metric.mem_closedBall, Real.dist_eq] using hrK hxK
  have hy' : |y| ≤ rL := by simpa [Metric.mem_closedBall, Real.dist_eq] using hrL hyL
  have hxy : ((Multiplicative.toAdd g : ℤ) : ℝ) + x = y := hgx
  have hgn : |((Multiplicative.toAdd g : ℤ) : ℝ)| ≤ rK + rL := by
    rw [show ((Multiplicative.toAdd g : ℤ) : ℝ) = y - x by linarith]
    exact (abs_sub y x).trans (by linarith [abs_nonneg x, abs_nonneg y])
  have ⟨hlo, hhi⟩ := abs_le.mp hgn
  exact ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩

/-- Under the discrete topology, the integer translation action of `Multiplicative ℤ` on `ℝ` is
proper (`ProperSMul`). -/
theorem properSMul_realIntTranslation :
    let _ : TopologicalSpace (Multiplicative ℤ) := ⊥
    @ProperSMul (Multiplicative ℤ) ℝ _ _ _ realIntTranslationMulAction := by
  let _ : TopologicalSpace (Multiplicative ℤ) := ⊥
  let _ : DiscreteTopology (Multiplicative ℤ) := ⟨rfl⟩
  let _ : MulAction (Multiplicative ℤ) ℝ := realIntTranslationMulAction
  let _ : ContMDiffConstSMul 𝓘(ℝ, ℝ) ∞ (Multiplicative ℤ) ℝ :=
    ⟨fun g ↦ contMDiff_const.add contMDiff_id⟩
  let _ : ContinuousConstSMul (Multiplicative ℤ) ℝ :=
    ContMDiffConstSMul.continuousConstSMul (I := 𝓘(ℝ, ℝ)) ∞
  let _ : ProperlyDiscontinuousSMul (Multiplicative ℤ) ℝ :=
    properlyDiscontinuousSMul_realIntTranslation
  exact properlyDiscontinuousSMul_iff_properSMul.mp inferInstance

/-- Non-trivial intended-domain witness: `ℝ` (non-compact) carries a complete
`(Multiplicative ℤ)`-invariant smooth Riemannian metric for integer translations. -/
theorem exists_complete_invariant_contMDiffRiemannianMetric_real_int :
    let _ : TopologicalSpace (Multiplicative ℤ) := ⊥
    let _ : MulAction (Multiplicative ℤ) ℝ := realIntTranslationMulAction
    ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, ℝ) ∞ ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x),
      IsCompleteInvariantRiemannianMetric (Multiplicative ℤ) g := by
  let _ : TopologicalSpace (Multiplicative ℤ) := ⊥
  let _ : MulAction (Multiplicative ℤ) ℝ := realIntTranslationMulAction
  let _ : ContMDiffConstSMul 𝓘(ℝ, ℝ) ∞ (Multiplicative ℤ) ℝ :=
    ⟨fun g ↦ contMDiff_const.add contMDiff_id⟩
  let _ : ProperSMul (Multiplicative ℤ) ℝ := properSMul_realIntTranslation
  let _ : ProperlyDiscontinuousSMul (Multiplicative ℤ) ℝ :=
    properlyDiscontinuousSMul_realIntTranslation
  exact exists_complete_invariant_contMDiffRiemannianMetric

end RealIntWitness

end Riemannian

end
