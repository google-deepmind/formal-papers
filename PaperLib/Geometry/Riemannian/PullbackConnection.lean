/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.TensionField
public import PaperLib.Geometry.Riemannian.SecondFundamentalForm
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ConnectionForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Pullback Connections on Pullback Vector Bundles

Constructs the canonical pullback connection `f^* ∇` (`CovariantDerivative.pullback`) on the
pullback vector bundle `f *ᵖ V` over a manifold `M` for a smooth map `f : M → N` and a covariant
derivative `∇` on a finite-rank vector bundle `V → N`, together with its smoothness, metric
compatibility, pullback curvature formula, along-curve identification, and bridges to
`ambientCovDerivAlong`, `mapSecondFundamentalForm`, and `tensionField`.

## Main declarations

- `Bundle.Trivialization.memTrivializationAtlas_pullback'`,
  `Bundle.Pullback.isContMDiffRiemannianBundle`, `Bundle.Pullback.instIsContMDiffRiemannianBundle`:
  pullback atlas trivializations and `C^n` Riemannian bundle structures on `f *ᵖ V`.
- `CovariantDerivative.pullback`, `CovariantDerivative.pullback_def`,
  `CovariantDerivative.pullback_comp`, `CovariantDerivative.pullback_comp_apply`,
  `CovariantDerivative.pullback_eq_of_mem_baseSet`,
  `CovariantDerivative.continuousLinearMapAt_pullback_apply`,
  `CovariantDerivative.continuousLinearMapAt_pullback_tangentSpace_apply`,
  `CovariantDerivative.eq_pullback_of_comp_eq`, `CovariantDerivative.pullback_id_apply`,
  `CovariantDerivative.pullback_comp_map_apply`: construction, local formula, uniqueness, and
  functoriality of `f^* ∇`.
- `CovariantDerivative.pullback_apply_curveVelocity_eq_alongCurve`,
  `CovariantDerivative.pullback_curve_apply_one_eq_alongCurve`: agreement with `alongCurve`.
- `CovariantDerivative.contMDiffCovariantDerivativeOn_pullback`,
  `CovariantDerivative.contMDiffCovariantDerivative_pullback`,
  `CovariantDerivative.instContMDiffCovariantDerivativePullback`,
  `CovariantDerivative.instContMDiffCovariantDerivativePullbackLeviCivita`: `C^∞` regularity.
- `CovariantDerivative.IsMetricCompatible.pullback`,
  `CovariantDerivative.curvatureTensor_pullback_apply`: metric compatibility and pullback curvature.
- `TauCeti.Manifold.pullback_leviCivitaConnection_mfderiv_eq_ambientCovDerivAlong`,
  `TauCeti.Manifold.pullback_leviCivitaConnection_mfderiv_eq_add_mapSecondFundamentalForm`,
  `TauCeti.Manifold.contMDiff_tensionField`,
  `TauCeti.Manifold.exists_pullback_leviCivitaConnection_witness`: bridges and non-vacuity witness.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

/-! ### 1. Pullback atlas trivializations and `C^n` Riemannian bundle structures -/

/-- Pulling back an atlas trivialization along any bundled continuous map `f : K` gives an atlas
trivialization of `f *ᵖ V`. -/
instance Bundle.Trivialization.memTrivializationAtlas_pullback'
    {B B' F K : Type*} {V : B → Type*} [TopologicalSpace B] [TopologicalSpace B']
    [TopologicalSpace F] [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
    [∀ x, Nonempty (V x)] [FiberBundle F V] [FunLike K B' B] [ContinuousMapClass K B' B]
    (e : Trivialization F (π F V)) [MemTrivializationAtlas e] (f : K) :
    MemTrivializationAtlas (e.pullback f) := ⟨e, inferInstance, rfl⟩

namespace Bundle.Pullback

section NormedInstances

variable {B B' F K : Type*} [TopologicalSpace B] [TopologicalSpace B'] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ y, NormedAddCommGroup (V y)] [∀ y, InnerProductSpace ℝ (V y)] [FiberBundle F V]
  [VectorBundle ℝ F V] [FunLike K B' B] [ContinuousMapClass K B' B]

/-- Pullback `FiberBundle` instance aligned with the fiber topology induced by
`Bundle.Pullback.instNormedAddCommGroup`. -/
noncomputable instance instFiberBundleOfNormed (f : K) :
    @FiberBundle B' F _ _ ((f : B' → B) *ᵖ V) _ (fun x ↦
      (instNormedAddCommGroup (E := V) (f : B' → B) x).toPseudoMetricSpace
        |>.toUniformSpace.toTopologicalSpace) :=
  FiberBundle.pullback (F := F) (E := V) f

/-- Pullback `VectorBundle` instance aligned with `Bundle.Pullback.instNormedAddCommGroup` and
`Bundle.Pullback.instInnerProductSpace`. -/
instance instVectorBundleOfInnerProduct (f : K) :
    @VectorBundle ℝ B' F ((f : B' → B) *ᵖ V) _
      (fun x ↦ (instNormedAddCommGroup (E := V) (f : B' → B) x).toAddCommMonoid)
      (fun x ↦ (instInnerProductSpace (E := V) (f : B' → B) x).toModule) _ _ _ _
      (fun x ↦ (instNormedAddCommGroup (E := V) (f : B' → B) x).toPseudoMetricSpace
        |>.toUniformSpace.toTopologicalSpace) (instFiberBundleOfNormed f) :=
  VectorBundle.pullback (F := F) (E := V) ℝ f

/-- Pullback `ContMDiffVectorBundle` instance aligned with `Bundle.Pullback.instNormedAddCommGroup`
and `Bundle.Pullback.instInnerProductSpace`. -/
instance instContMDiffVectorBundleOfInnerProduct {EM HM : Type*} [NormedAddCommGroup EM]
    [NormedSpace ℝ EM] [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} [ChartedSpace HM B']
    {n : WithTop ℕ∞} (f : K) [h : ContMDiffVectorBundle n F ((f : B' → B) *ᵖ V) I] :
    @ContMDiffVectorBundle n ℝ B' F ((f : B' → B) *ᵖ V) _ EM _ _ HM _ I _ _
      (fun x ↦ (instNormedAddCommGroup (E := V) (f : B' → B) x).toAddCommMonoid)
      (fun x ↦ (instInnerProductSpace (E := V) (f : B' → B) x).toModule) _ _ _
      (fun x ↦ (instNormedAddCommGroup (E := V) (f : B' → B) x).toPseudoMetricSpace
        |>.toUniformSpace.toTopologicalSpace)
      (instFiberBundleOfNormed f) (instVectorBundleOfInnerProduct f) := h

end NormedInstances

private lemma pullback_symm_eq {B B' F K : Type*} [TopologicalSpace B] [TopologicalSpace B']
    [TopologicalSpace F] {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, Nonempty (V x)]
    [FunLike K B' B] [ContinuousMapClass K B' B] (e : Trivialization F (π F V)) (f : K) {y : B'}
    (hy : y ∈ (e.pullback f).baseSet) (v : F) :
    ((e.pullback f).symm y v : V (f y)) = e.symm (f y) v := by
  let w : V (f y) := (e.pullback f).symm y v
  change w = e.symm (f y) v
  rw [← e.symm_apply_apply_mk hy w,
    show (e ⟨f y, w⟩).2 = ((e.pullback f) ⟨y, (e.pullback f).symm y v⟩).2 from rfl,
    (e.pullback f).apply_mk_symm hy v]

section ContMDiffRiemannian

variable {EM HM M EN HN N F K : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : N → Type*} [TopologicalSpace (TotalSpace F V)] [∀ y, NormedAddCommGroup (V y)]
  [∀ y, InnerProductSpace ℝ (V y)] [FiberBundle F V] [VectorBundle ℝ F V]
  [FunLike K M N] [ContinuousMapClass K M N] {n : ℕ∞ω}

/-- Pulling back a `C^n` Riemannian bundle along a `C^n` map yields a `C^n` Riemannian bundle. -/
theorem isContMDiffRiemannianBundle [h : IsContMDiffRiemannianBundle J n F V]
    (f : K) (hf : ContMDiff I J n f) : IsContMDiffRiemannianBundle I n F ((f : M → N) *ᵖ V) := by
  obtain ⟨g, hg_smooth, hg_eq⟩ := h.exists_contMDiff
  refine ⟨fun x ↦ g (f x), fun x ↦ ?_, fun x v w ↦ hg_eq (f x) v w⟩
  let _ : ∀ y : M, TopologicalSpace (((f : M → N) *ᵖ V) y) := fun y ↦
    (instNormedAddCommGroup (E := V) (f : M → N) y).toPseudoMetricSpace
      |>.toUniformSpace.toTopologicalSpace
  let _ : ∀ y : M, AddCommGroup (((f : M → N) *ᵖ V) y) := fun y ↦
    (instNormedAddCommGroup (E := V) (f : M → N) y).toAddCommGroup
  let _ : ∀ y : M, Module ℝ (((f : M → N) *ᵖ V) y) := fun y ↦
    (instInnerProductSpace (E := V) (f : M → N) y).toModule
  have hgx := (contMDiffAt_hom_bundle _).mp ((hg_smooth.comp hf) x)
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, hgx.2.congr_of_eventuallyEq ?_⟩
  filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds
    ((trivializationAt F V (f x)).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt F V (f x)))] with y hy
  have hy' : y ∈ (trivializationAt F ((f : M → N) *ᵖ V) x).baseSet := hy
  ext v w
  erw [inCoordinates_apply_eq₂ (F₁ := F) (F₂ := F)
      (E₁ := (f : M → N) *ᵖ V) (E₂ := (f : M → N) *ᵖ V) hy' hy' (Set.mem_univ _),
    inCoordinates_apply_eq₂ (F₁ := F) (F₂ := F) (E₁ := V) (E₂ := V) hy hy (Set.mem_univ _)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq]
  exact congrArg₂ (fun a b : V (f y) ↦ g (f y) a b)
    (pullback_symm_eq (trivializationAt F V (f x)) f hy v)
    (pullback_symm_eq (trivializationAt F V (f x)) f hy w)

/-- Typeclass instance registering that the pullback of a `C^n` Riemannian bundle along a
bundled `C^n` map is a `C^n` Riemannian bundle. -/
instance instIsContMDiffRiemannianBundle [IsContMDiffRiemannianBundle J n F V]
    (f : C^n⟮I, M; J, N⟯) : IsContMDiffRiemannianBundle I n F ((f : M → N) *ᵖ V) :=
  isContMDiffRiemannianBundle f f.contMDiff

end ContMDiffRiemannian

end Bundle.Pullback

/-! ### 2. Pullback connection `CovariantDerivative.pullback` -/

namespace CovariantDerivative

section Construction

variable {𝕜 EM HM M EN HN N F K : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] [TopologicalSpace HM] {I : ModelWithCorners 𝕜 EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [NormedAddCommGroup EN] [NormedSpace 𝕜 EN]
  [TopologicalSpace HN] {J : ModelWithCorners 𝕜 EN HN} [TopologicalSpace N] [ChartedSpace HN N]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : N → Type*} [TopologicalSpace (TotalSpace F V)] [∀ y, AddCommGroup (V y)]
  [∀ y, Module 𝕜 (V y)] [∀ y, TopologicalSpace (V y)] [∀ y, IsTopologicalAddGroup (V y)]
  [∀ y, ContinuousSMul 𝕜 (V y)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle 1 F V J] [FunLike K M N] [ContinuousMapClass K M N]

private def pullbackLocal (cov : CovariantDerivative J F V) (f : K)
    (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    (s : Π x : M, ((f : M → N) *ᵖ V) x) (x : M) : TangentSpace I x →L[𝕜] ((f : M → N) *ᵖ V) x :=
  (e.symmL 𝕜 (f x)).comp (mvfderiv I (fun y ↦ e.continuousLinearMapAt 𝕜 (f y) (s y)) x) +
    (TauCeti.Manifold.christoffelForm (Module.finBasis 𝕜 F)
      (cov.isCovariantDerivativeOn (s := e.baseSet)) (f x) (s x)).comp (mfderiv I J f x)

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul 𝕜 (V y)] in
private lemma mdifferentiableAt_clmAt_trivializationAt_pullback
    {f : K} {s : Π x : M, ((f : M → N) *ᵖ V) x} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(𝕜, F)) (fun y ↦ TotalSpace.mk' F y (s y)) x) :
    MDifferentiableAt I 𝓘(𝕜, F)
      (fun y ↦ (trivializationAt F V (f x)).continuousLinearMapAt 𝕜 (f y) (s y)) x := by
  refine ((mdifferentiableAt_section_iff (IB := I) (F := F) (s := s)).mp hs).congr_of_eventuallyEq
    ?_
  filter_upwards [(map_continuous f).continuousAt.preimage_mem_nhds
    ((trivializationAt F V (f x)).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt F V (f x)))] with y hy
  exact (trivializationAt F V (f x)).continuousLinearMapAt_apply_of_mem 𝕜 hy (s y)

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul 𝕜 (V y)] in
private lemma mdifferentiableAt_continuousLinearMapAt_pullback
    {f : K} {e : Trivialization F (π F V)} [MemTrivializationAtlas e]
    {s : Π x : M, ((f : M → N) *ᵖ V) x} {x : M} (hx : f x ∈ e.baseSet)
    (hf : MDifferentiableAt I J f x)
    (hs : MDifferentiableAt I (I.prod 𝓘(𝕜, F)) (fun y ↦ TotalSpace.mk' F y (s y)) x) :
    MDifferentiableAt I 𝓘(𝕜, F) (fun y ↦ e.continuousLinearMapAt 𝕜 (f y) (s y)) x := by
  let e₀ := trivializationAt F V (f x)
  have hx₀ : f x ∈ e₀.baseSet := FiberBundle.mem_baseSet_trivializationAt F V (f x)
  have hg₀ := mdifferentiableAt_clmAt_trivializationAt_pullback hs
  have hcc : MDifferentiableAt J 𝓘(𝕜, F →L[𝕜] F)
      (fun z ↦ (e₀.coordChangeL 𝕜 e z : F →L[𝕜] F)) (f x) :=
    ((contMDiffOn_coordChangeL (IB := J) (n := 1) e₀ e).mdifferentiableOn
      one_ne_zero).mdifferentiableAt ((e₀.open_baseSet.inter e.open_baseSet).mem_nhds ⟨hx₀, hx⟩)
  refine ((hcc.comp x hf).clm_apply hg₀).congr_of_eventuallyEq ?_
  filter_upwards [(map_continuous f).continuousAt.preimage_mem_nhds
    ((e₀.open_baseSet.inter e.open_baseSet).mem_nhds ⟨hx₀, hx⟩)] with y hy
  change e.continuousLinearMapAt 𝕜 (f y) (s y : V (f y)) =
    (e₀.coordChangeL 𝕜 e (f y)) (e₀.continuousLinearMapAt 𝕜 (f y) (s y : V (f y)))
  rw [e₀.coordChangeL_apply e hy, e₀.continuousLinearMapAt_apply_of_mem 𝕜 hy.1 (s y : V (f y)),
    e.continuousLinearMapAt_apply_of_mem 𝕜 hy.2 (s y : V (f y))]
  exact (congrArg (fun v ↦ (e ⟨f y, v⟩).2) (e₀.symm_apply_apply_mk hy.1 (s y : V (f y)))).symm

private lemma isCovariantDerivativeOn_pullbackLocal_at (cov : CovariantDerivative J F V) (f : K)
    (x : M) :
    IsCovariantDerivativeOn F (pullbackLocal (I := I) (J := J) cov f (trivializationAt F V (f x)))
      {x} where
  add {s s' y} hs hs' hy := by
    rcases hy with rfl
    have hds := mdifferentiableAt_clmAt_trivializationAt_pullback (I := I) (F := F) hs
    have hds' := mdifferentiableAt_clmAt_trivializationAt_pullback (I := I) (F := F) hs'
    let e := trivializationAt F V (f y)
    let Γ := TauCeti.Manifold.christoffelForm (Module.finBasis 𝕜 F)
      (cov.isCovariantDerivativeOn (s := e.baseSet)) (f y)
    let v : V (f y) := s y; let w : V (f y) := s' y
    have hfun : (fun z ↦ e.continuousLinearMapAt 𝕜 (f z) ((s + s') z : V (f z))) =
        (fun z ↦ e.continuousLinearMapAt 𝕜 (f z) (s z : V (f z))) +
          fun z ↦ e.continuousLinearMapAt 𝕜 (f z) (s' z : V (f z)) :=
      funext fun z ↦ map_add (e.continuousLinearMapAt 𝕜 (f z)) (s z : V (f z)) (s' z : V (f z))
    ext u
    change (e.symmL 𝕜 (f y)
        (mvfderiv I (fun z ↦ e.continuousLinearMapAt 𝕜 (f z) ((s + s') z : V (f z))) y u) +
          Γ (v + w) (mfderiv I J f y u)) =
      (e.symmL 𝕜 (f y) (mvfderiv I (fun z ↦ e.continuousLinearMapAt 𝕜 (f z) (s z : V (f z))) y u) +
        Γ v (mfderiv I J f y u)) +
      (e.symmL 𝕜 (f y) (mvfderiv I (fun z ↦ e.continuousLinearMapAt 𝕜 (f z) (s' z : V (f z))) y u) +
        Γ w (mfderiv I J f y u))
    rw [hfun, mvfderiv_add hds hds', add_apply, map_add, map_add Γ v w, add_apply]; abel
  leibniz {s g y} hs hg hy := by
    rcases hy with rfl
    let e := trivializationAt F V (f y)
    let Γ := TauCeti.Manifold.christoffelForm (Module.finBasis 𝕜 F)
      (cov.isCovariantDerivativeOn (s := e.baseSet)) (f y)
    let v : V (f y) := s y
    have hx : f y ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F V (f y)
    have hds := mdifferentiableAt_clmAt_trivializationAt_pullback (I := I) (F := F) hs
    have hfun : (fun z ↦ e.continuousLinearMapAt 𝕜 (f z) ((g • s) z : V (f z))) =
        g • fun z ↦ e.continuousLinearMapAt 𝕜 (f z) (s z : V (f z)) :=
      funext fun z ↦ map_smul (e.continuousLinearMapAt 𝕜 (f z)) (g z) (s z : V (f z))
    ext u
    change (e.symmL 𝕜 (f y)
        (mvfderiv I (fun z ↦ e.continuousLinearMapAt 𝕜 (f z) ((g • s) z : V (f z))) y u) +
          Γ (g y • v) (mfderiv I J f y u)) =
      g y • (e.symmL 𝕜 (f y)
        (mvfderiv I (fun z ↦ e.continuousLinearMapAt 𝕜 (f z) (s z : V (f z))) y u) +
          Γ v (mfderiv I J f y u)) + mvfderiv I g y u • v
    rw [hfun, mvfderiv_smul hg hds]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
      smul_add]
    rw [e.symmL_continuousLinearMapAt (R := 𝕜) hx v]; abel

omit [ContinuousMapClass K M N] in
private lemma pullbackLocal_comp (cov : CovariantDerivative J F V) (f : K)
    (e : Trivialization F (π F V)) [MemTrivializationAtlas e] {σ : Π z : N, V z} {x : M}
    (hx : f x ∈ e.baseSet) (hf : MDifferentiableAt I J f x) (hσ : MDiffAt (T% σ) (f x)) :
    pullbackLocal (I := I) (J := J) cov f e (fun y ↦ σ (f y)) x =
      (cov σ (f x)).comp (mfderiv I J f x) := by
  let b := Module.finBasis 𝕜 F
  have hσ_coord : MDifferentiableAt J 𝓘(𝕜, F) (fun z ↦ e.continuousLinearMapAt 𝕜 z (σ z)) (f x) :=
    ((e.mdifferentiableAt_section_iff J σ hx).mp hσ).congr_of_eventuallyEq <| by
      filter_upwards [e.open_baseSet.mem_nhds hx] with z hz
      exact e.continuousLinearMapAt_apply_of_mem 𝕜 hz (σ z)
  have hcoeff (i : Fin (Module.finrank 𝕜 F)) :
      (fun z ↦ e.localFrameCoeff J b i z (σ z)) =ᶠ[𝓝 (f x)]
        fun z ↦ b.coord i (e.continuousLinearMapAt 𝕜 z (σ z)) := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with z hz
    rw [e.localFrameCoeff_eq_coeff (I := J) (b := b) (s := σ) hz,
      ← e.continuousLinearMapAt_apply_of_mem 𝕜 hz (σ z), Basis.coord_apply]
  ext u
  rw [TauCeti.Manifold.covariantDerivative_eq_add_christoffelForm (I := J) b
      (cov.isCovariantDerivativeOn (s := e.baseSet)) hx hσ,
    TauCeti.Manifold.frameCovariantDerivative_eq_symmL_comp (I := J) b
      hσ_coord.hasMFDerivAt hcoeff]
  exact congrArg (fun v ↦ e.symmL 𝕜 (f x) v + _) (mvfderiv_comp_apply x hσ_coord hf u)

variable (I) in
/-- The **pullback connection** `f^* ∇` on the pullback vector bundle `f *ᵖ V`, defined canonically
pointwise in the moving trivialization `trivializationAt F V (f x)` of `V`. At every point where
`f` is differentiable, it is independent of the chosen trivialization
(`CovariantDerivative.pullback_eq_of_mem_baseSet`) and is uniquely characterized on pulled-back
sections by `(f^* ∇)(σ ∘ f)_x(u) = ∇_{df_x(u)} σ` (`CovariantDerivative.pullback_comp_apply`). -/
def pullback (cov : CovariantDerivative J F V) (f : K) :
    CovariantDerivative I F ((f : M → N) *ᵖ V) where
  toFun s x := pullbackLocal (I := I) (J := J) cov f (trivializationAt F V (f x)) s x
  isCovariantDerivativeOnUniv :=
    { add := fun {_ _ x} hs hs' _ ↦
        (isCovariantDerivativeOn_pullbackLocal_at cov f x).add hs hs' rfl
      leibniz := fun {_ _ x} hs hg _ ↦
        (isCovariantDerivativeOn_pullbackLocal_at cov f x).leibniz hs hg rfl }

/-- Unfolding formula for `CovariantDerivative.pullback` at a section `s` and base point `x`. -/
theorem pullback_def (cov : CovariantDerivative J F V) (f : K)
    (s : Π x : M, ((f : M → N) *ᵖ V) x) (x : M) :
    cov.pullback I f s x =
      ((trivializationAt F V (f x)).symmL 𝕜 (f x)).comp
          (mvfderiv I (fun y ↦ (trivializationAt F V (f x)).continuousLinearMapAt 𝕜 (f y) (s y))
            x) +
        (TauCeti.Manifold.christoffelForm (Module.finBasis 𝕜 F)
          (cov.isCovariantDerivativeOn (s := (trivializationAt F V (f x)).baseSet))
          (f x) (s x)).comp (mfderiv I J f x) := by rfl

/-- **Characteristic property on pulled-back sections**: for a section `σ` of `V` differentiable at
`f x` and `f` differentiable at `x`, `(f^* ∇)(σ ∘ f)_x = (∇ σ)_{f x} ∘ df_x`. -/
theorem pullback_comp (cov : CovariantDerivative J F V) (f : K) {σ : Π z : N, V z} {x : M}
    (hf : MDifferentiableAt I J f x) (hσ : MDiffAt (T% σ) (f x)) :
    cov.pullback I f (fun y ↦ σ (f y)) x = (cov σ (f x)).comp (mfderiv I J f x) :=
  pullbackLocal_comp cov f (trivializationAt F V (f x))
    (FiberBundle.mem_baseSet_trivializationAt F V (f x)) hf hσ

/-- Pointwise characteristic property on pulled-back sections:
`(f^* ∇)(σ ∘ f)_x(u) = ∇_{df_x(u)} σ`. -/
theorem pullback_comp_apply (cov : CovariantDerivative J F V) (f : K) {σ : Π z : N, V z} {x : M}
    (hf : MDifferentiableAt I J f x) (hσ : MDiffAt (T% σ) (f x)) (u : TangentSpace I x) :
    cov.pullback I f (fun y ↦ σ (f y)) x u = cov σ (f x) (mfderiv I J f x u) :=
  congrArg (fun L ↦ L u) (pullback_comp cov f hf hσ)

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [∀ y, Module 𝕜 (V y)]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul 𝕜 (V y)]
  [VectorBundle 𝕜 F V] [ContMDiffVectorBundle 1 F V J] in
private lemma mdifferentiableAt_pullback_section (f : K) {σ : Π z : N, V z} {x : M}
    (hf : MDifferentiableAt I J f x) (hσ : MDiffAt (T% σ) (f x)) :
    MDifferentiableAt I (I.prod 𝓘(𝕜, F))
      (fun y ↦ TotalSpace.mk' F (E := (f : M → N) *ᵖ V) y (σ (f y))) x := by
  let s : Π y : M, ((f : M → N) *ᵖ V) y := fun y ↦ σ (f y)
  rw [mdifferentiableAt_section_iff (IB := I) (F := F) (E := (f : M → N) *ᵖ V) (s := s)]
  exact ((mdifferentiableAt_section_iff (IB := J) (F := F) (s := σ)).mp hσ).comp x hf

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul 𝕜 (V y)] in
private lemma localFrameCoeff_eq_coord_clmAt {ι : Type*} (e : Trivialization F (π F V))
    [MemTrivializationAtlas e] (b : Basis ι 𝕜 F) {z : N} (hz : z ∈ e.baseSet) (v : V z) (i : ι) :
    e.localFrameCoeff J b i z v = b.coord i (e.continuousLinearMapAt 𝕜 z v) := by
  have h := e.localFrameCoeff_eq_coeff (I := J) (b := b) (s := FiberBundle.extend F v) hz (i := i)
  dsimp only at h; rw [Basis.coord_apply]
  rwa [FiberBundle.extend_apply_self, ← e.continuousLinearMapAt_apply_of_mem 𝕜 hz v] at h

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul 𝕜 (V y)]
  [ContMDiffVectorBundle 1 F V J] in
private lemma pullback_localFrame_apply_eq {ι : Type*} (f : K) (e : Trivialization F (π F V))
    [MemTrivializationAtlas e] (b : Basis ι 𝕜 F) {y : M} (hy : y ∈ (e.pullback f).baseSet)
    (i : ι) : ((e.pullback f).localFrame b i y : V (f y)) = e.localFrame b i (f y) := by
  have hyN : f y ∈ e.baseSet := hy
  rw [(e.pullback f).localFrame_apply_of_mem_baseSet b hy, e.localFrame_apply_of_mem_baseSet b hyN,
    TauCeti.Manifold.basisAt_apply, TauCeti.Manifold.basisAt_apply,
    (e.pullback f).symmL_apply hy, e.symmL_apply hyN]
  exact Bundle.Pullback.pullback_symm_eq e f hy (b i)

private lemma cov_pullback_eq_sum_localFrame (f : K)
    (cov' : CovariantDerivative I F ((f : M → N) *ᵖ V)) (e : Trivialization F (π F V))
    [MemTrivializationAtlas e] {s : Π x : M, ((f : M → N) *ᵖ V) x} {x : M} (hx : f x ∈ e.baseSet)
    (hf : MDifferentiableAt I J f x)
    (hs : MDifferentiableAt I (I.prod 𝓘(𝕜, F)) (fun y ↦ TotalSpace.mk' F y (s y)) x) :
    let b := Module.finBasis 𝕜 F
    let c : Fin (Module.finrank 𝕜 F) → M → 𝕜 :=
      fun i y ↦ b.coord i (e.continuousLinearMapAt 𝕜 (f y) (s y))
    let fr : Fin (Module.finrank 𝕜 F) → Π y : M, ((f : M → N) *ᵖ V) y :=
      fun i y ↦ e.localFrame b i (f y)
    cov' s x = ∑ i, (c i x • cov' (fr i) x + (mvfderiv I (c i) x).smulRight (fr i x)) := by
  let b := Module.finBasis 𝕜 F
  let g₂ : M → F := fun y ↦ e.continuousLinearMapAt 𝕜 (f y) (s y)
  have hg₂ : MDifferentiableAt I 𝓘(𝕜, F) g₂ x :=
    mdifferentiableAt_continuousLinearMapAt_pullback hx hf hs
  let c : Fin (Module.finrank 𝕜 F) → M → 𝕜 := fun i y ↦ b.coord i (g₂ y)
  have hc (i : Fin (Module.finrank 𝕜 F)) : MDifferentiableAt I 𝓘(𝕜, 𝕜) (c i) x :=
    (LinearMap.toContinuousLinearMap (b.coord i)).mdifferentiableAt.comp x hg₂
  let fr : Fin (Module.finrank 𝕜 F) → Π y : M, ((f : M → N) *ᵖ V) y :=
    fun i y ↦ e.localFrame b i (f y)
  have hfr (i : Fin (Module.finrank 𝕜 F)) :
      MDifferentiableAt I (I.prod 𝓘(𝕜, F)) (fun y ↦ TotalSpace.mk' F y (fr i y)) x :=
    mdifferentiableAt_pullback_section f hf
      (((e.contMDiffOn_localFrame_baseSet 1 b i).mdifferentiableOn one_ne_zero).mdifferentiableAt
        (e.open_baseSet.mem_nhds hx))
  have hterm (i : Fin (Module.finrank 𝕜 F)) := (hc i).smul_section (hfr i)
  have hsum_mdiff : MDifferentiableAt I (I.prod 𝓘(𝕜, F))
      (fun y ↦ TotalSpace.mk' F y ((∑ i, c i • fr i) y)) x := by
    simpa [Finset.sum_apply] using MDifferentiableAt.sum_section
      (t := fun i ↦ c i • fr i) (s := Finset.univ) (fun i _ ↦ hterm i)
  have heq : ∀ᶠ y in 𝓝 x, s y = (∑ i, c i • fr i) y := by
    filter_upwards [(map_continuous f).continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds hx)] with y hy
    simp only [Finset.sum_apply]
    exact b.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e) hy (s y : V (f y))
  rw [cov'.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hs hsum_mdiff Filter.univ_mem heq,
    cov'.isCovariantDerivativeOnUniv.sum (fun i _ ↦ hterm i) (Set.mem_univ x)]
  exact Finset.sum_congr rfl fun i _ ↦ cov'.isCovariantDerivativeOnUniv.leibniz (hfr i) (hc i)

/-- **Trivialization independence**: at any point where `f` and `s` are differentiable, `f^* ∇`
can be computed in any atlas trivialization `e` of `V` whose base set contains `f x`. -/
theorem pullback_eq_of_mem_baseSet (cov : CovariantDerivative J F V) (f : K)
    (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    {s : Π x : M, ((f : M → N) *ᵖ V) x} {x : M} (hx : f x ∈ e.baseSet)
    (hf : MDifferentiableAt I J f x)
    (hs : MDifferentiableAt I (I.prod 𝓘(𝕜, F)) (fun y ↦ TotalSpace.mk' F y (s y)) x) :
    cov.pullback I f s x =
      (e.symmL 𝕜 (f x)).comp (mvfderiv I (fun y ↦ e.continuousLinearMapAt 𝕜 (f y) (s y)) x) +
        (TauCeti.Manifold.christoffelForm (Module.finBasis 𝕜 F)
          (cov.isCovariantDerivativeOn (s := e.baseSet)) (f x) (s x)).comp (mfderiv I J f x) := by
  let b := Module.finBasis 𝕜 F
  let g₂ : M → F := fun y ↦ e.continuousLinearMapAt 𝕜 (f y) (s y)
  have hg₂ : MDifferentiableAt I 𝓘(𝕜, F) g₂ x :=
    mdifferentiableAt_continuousLinearMapAt_pullback hx hf hs
  have hfr_N (i : Fin (Module.finrank 𝕜 F)) : MDiffAt (T% (e.localFrame b i)) (f x) :=
    ((e.contMDiffOn_localFrame_baseSet 1 b i).mdifferentiableOn one_ne_zero).mdifferentiableAt
      (e.open_baseSet.mem_nhds hx)
  rw [cov_pullback_eq_sum_localFrame f (cov.pullback I f) e hx hf hs]
  ext u
  let fr : Fin (Module.finrank 𝕜 F) → Π y : M, ((f : M → N) *ᵖ V) y :=
    fun i y ↦ e.localFrame b i (f y)
  let a (i : Fin (Module.finrank 𝕜 F)) : V (f x) := cov.pullback I f (fr i) x u
  have hlhs : ((∑ i, (b.coord i (g₂ x) • cov.pullback I f (fr i) x +
        (mvfderiv I (fun y ↦ b.coord i (g₂ y)) x).smulRight (fr i x))) u : V (f x)) =
      ∑ i, (b.coord i (g₂ x) • a i +
        mvfderiv I (fun y ↦ b.coord i (g₂ y)) x u • e.localFrame b i (f x)) := by
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply]; rfl
  change ((∑ i, (b.coord i (g₂ x) • cov.pullback I f (fr i) x +
      (mvfderiv I (fun y ↦ b.coord i (g₂ y)) x).smulRight (fr i x))) u : V (f x)) =
    e.symmL 𝕜 (f x) (mvfderiv I g₂ x u) +
      TauCeti.Manifold.christoffelForm b (cov.isCovariantDerivativeOn (s := e.baseSet))
        (f x) (s x : V (f x)) (mfderiv I J f x u)
  rw [hlhs, Finset.sum_add_distrib, add_comm]
  congr 1
  · conv_rhs => rw [← b.sum_repr (mvfderiv I g₂ x u), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcd : mvfderiv I (fun y ↦ b.coord i (g₂ y)) x u = b.coord i (mvfderiv I g₂ x u) :=
      (LinearMap.toContinuousLinearMap (b.coord i)).mvfderiv_comp_apply hg₂ u
    rw [hcd, map_smul, TauCeti.Manifold.symmL_basis_eq_localFrame b i, Basis.coord_apply]
  · rw [TauCeti.Manifold.christoffelForm_apply b
      (cov.isCovariantDerivativeOn (s := e.baseSet)) hx (s x : V (f x))]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have ha : a i = cov (e.localFrame b i) (f x) (mfderiv I J f x u) :=
      pullback_comp_apply cov f hf (hfr_N i) u
    have hc : b.coord i (g₂ x) = e.localFrameCoeff J b i (f x) (s x : V (f x)) :=
      (localFrameCoeff_eq_coord_clmAt e b hx (s x : V (f x)) i).symm
    rw [ha, hc]

/-- Reading `f^* ∇` in any atlas trivialization `e` of `V` with `f x ∈ e.baseSet`. -/
theorem continuousLinearMapAt_pullback_apply (cov : CovariantDerivative J F V) (f : K)
    (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    {s : Π x : M, ((f : M → N) *ᵖ V) x} {x : M} (hx : f x ∈ e.baseSet)
    (hf : MDifferentiableAt I J f x)
    (hs : MDifferentiableAt I (I.prod 𝓘(𝕜, F)) (fun y ↦ TotalSpace.mk' F y (s y)) x)
    (u : TangentSpace I x) :
    e.continuousLinearMapAt 𝕜 (f x) (cov.pullback I f s x u) =
      mvfderiv I (fun y ↦ e.continuousLinearMapAt 𝕜 (f y) (s y)) x u +
        e.continuousLinearMapAt 𝕜 (f x)
          (TauCeti.Manifold.christoffelForm (Module.finBasis 𝕜 F)
            (cov.isCovariantDerivativeOn (s := e.baseSet)) (f x) (s x) (mfderiv I J f x u)) := by
  rw [pullback_eq_of_mem_baseSet cov f e hx hf hs]
  change e.continuousLinearMapAt 𝕜 (f x)
      (e.symmL 𝕜 (f x) (mvfderiv I (fun y ↦ e.continuousLinearMapAt 𝕜 (f y) (s y)) x u) +
        TauCeti.Manifold.christoffelForm (Module.finBasis 𝕜 F)
          (cov.isCovariantDerivativeOn (s := e.baseSet)) (f x) (s x) (mfderiv I J f x u)) = _
  rw [map_add, e.continuousLinearMapAt_symmL (R := 𝕜) hx]

/-- Local Christoffel-map formula for the pullback of a tangent-bundle connection. -/
theorem continuousLinearMapAt_pullback_tangentSpace_apply [FiniteDimensional 𝕜 EN]
    [IsManifold J 1 N] [ContMDiffVectorBundle 1 EN (TangentSpace J : N → Type _) J]
    (cov : CovariantDerivative J EN (TangentSpace J : N → Type _)) (f : K)
    (e : Trivialization EN (TotalSpace.proj : TangentBundle J N → N)) [MemTrivializationAtlas e]
    {s : Π x : M, ((f : M → N) *ᵖ (TangentSpace J : N → Type _)) x} {x : M} (hx : f x ∈ e.baseSet)
    (hf : MDifferentiableAt I J f x)
    (hs : MDifferentiableAt I (I.prod 𝓘(𝕜, EN)) (fun y ↦ TotalSpace.mk' EN y (s y)) x)
    (u : TangentSpace I x) :
    e.continuousLinearMapAt 𝕜 (f x) (cov.pullback I f s x u) =
      mvfderiv I (fun y ↦ e.continuousLinearMapAt 𝕜 (f y) (s y)) x u +
        TauCeti.Manifold.christoffelMap (Module.finBasis 𝕜 EN)
          (cov.isCovariantDerivativeOn (s := e.baseSet)) (f x)
          (e.continuousLinearMapAt 𝕜 (f x) (s x))
          (e.continuousLinearMapAt 𝕜 (f x) (mfderiv I J f x u)) := by
  rw [continuousLinearMapAt_pullback_apply cov f e hx hf hs u,
    TauCeti.Manifold.christoffelMap_apply (Module.finBasis 𝕜 EN)
      (cov.isCovariantDerivativeOn (s := e.baseSet)),
    e.symmL_continuousLinearMapAt (R := 𝕜) hx (s x : TangentSpace J (f x)),
    e.symmL_continuousLinearMapAt (R := 𝕜) hx (mfderiv I J f x u)]

/-- **Uniqueness of the pullback connection**: any covariant derivative `cov'` on `f *ᵖ V` that
agrees with `∇ σ (f x) ∘ df_x` on pulled-back differentiable sections agrees with `cov.pullback I f`
on every differentiable section at `x`. -/
theorem eq_pullback_of_comp_eq (cov : CovariantDerivative J F V) (f : K)
    {cov' : CovariantDerivative I F ((f : M → N) *ᵖ V)} {x : M} (hf : MDifferentiableAt I J f x)
    (hcomp : ∀ σ : Π z : N, V z, MDiffAt (T% σ) (f x) →
      cov' (fun y ↦ σ (f y)) x = (cov σ (f x)).comp (mfderiv I J f x))
    {s : Π y : M, ((f : M → N) *ᵖ V) y}
    (hs : MDifferentiableAt I (I.prod 𝓘(𝕜, F)) (fun y ↦ TotalSpace.mk' F y (s y)) x) :
    cov' s x = cov.pullback I f s x := by
  let b := Module.finBasis 𝕜 F; let e := trivializationAt F V (f x)
  have hx : f x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F V (f x)
  have hfr_N (i : Fin (Module.finrank 𝕜 F)) : MDiffAt (T% (e.localFrame b i)) (f x) :=
    ((e.contMDiffOn_localFrame_baseSet 1 b i).mdifferentiableOn one_ne_zero).mdifferentiableAt
      (e.open_baseSet.mem_nhds hx)
  rw [cov_pullback_eq_sum_localFrame f cov' e hx hf hs,
    cov_pullback_eq_sum_localFrame f (cov.pullback I f) e hx hf hs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hcomp (e.localFrame b i) (hfr_N i), pullback_comp cov f hf (hfr_N i)]

/-- Pullback along the identity map reproduces the original connection on differentiable
sections. -/
theorem pullback_id_apply (cov : CovariantDerivative J F V) {s : Π y : N, V y} {y : N}
    (hs : MDiffAt (T% s) y) (u : TangentSpace J y) :
    cov.pullback J (ContinuousMap.id N) s y u = cov s y u := by
  have h := pullback_comp_apply (I := J) (J := J) cov (ContinuousMap.id N)
    (σ := s) mdifferentiableAt_id hs u
  have hmf : mfderiv J J (ContinuousMap.id N) y u = u := by
    rw [ContinuousMap.coe_id, mfderiv_id]; rfl
  rwa [hmf] at h

/-- Functoriality of pullback connections under composition of differentiable maps:
`f^* (g^* ∇)` agrees with `(g ∘ f)^* ∇` pointwise. -/
theorem pullback_comp_map_apply {EL HL L : Type*} [NormedAddCommGroup EL] [NormedSpace 𝕜 EL]
    [TopologicalSpace HL] {IL : ModelWithCorners 𝕜 EL HL} [TopologicalSpace L] [ChartedSpace HL L]
    (cov : CovariantDerivative J F V) (g : C^1⟮I, M; J, N⟯) (f : C^1⟮IL, L; I, M⟯)
    (s : Π z : L, ((g.comp f : L → N) *ᵖ V) z) (z : L) (u : TangentSpace IL z) :
    (cov.pullback I g).pullback IL f s z u = cov.pullback IL (g.comp f) s z u := by
  let b := Module.finBasis 𝕜 F
  let e := trivializationAt F V (g (f z))
  let eg := trivializationAt F ((g : M → N) *ᵖ V) (f z)
  have hxN : g (f z) ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F V (g (f z))
  have hxM : f z ∈ eg.baseSet := hxN
  have hf : MDifferentiableAt IL I f z := f.contMDiff.mdifferentiable one_ne_zero z
  have hg : MDifferentiableAt I J g (f z) := g.contMDiff.mdifferentiable one_ne_zero (f z)
  let s' : Π w : L, ((f : L → M) *ᵖ ((g : M → N) *ᵖ V)) w := fun w ↦ s w
  have hclm : (fun w ↦ eg.continuousLinearMapAt 𝕜 (f w) (s' w)) =ᶠ[𝓝 z]
      fun w ↦ e.continuousLinearMapAt 𝕜 (g (f w)) (s w) := by
    filter_upwards [(map_continuous f).continuousAt.preimage_mem_nhds
      (eg.open_baseSet.mem_nhds hxM)] with w hw
    rw [eg.continuousLinearMapAt_apply_of_mem 𝕜 hw (s' w),
      e.continuousLinearMapAt_apply_of_mem 𝕜 hw (s w : V (g (f w)))]; rfl
  change (eg.symmL 𝕜 (f z) (mvfderiv IL (fun w ↦ eg.continuousLinearMapAt 𝕜 (f w) (s' w)) z u) :
        V (g (f z))) +
      (TauCeti.Manifold.christoffelForm b
        ((cov.pullback I g).isCovariantDerivativeOn (s := eg.baseSet)) (f z) (s' z)
        (mfderiv IL I f z u) : V (g (f z))) =
    e.symmL 𝕜 (g (f z)) (mvfderiv IL (fun w ↦ e.continuousLinearMapAt 𝕜 (g (f w)) (s w)) z u) +
      TauCeti.Manifold.christoffelForm b (cov.isCovariantDerivativeOn (s := e.baseSet))
        (g (f z)) (s z : V (g (f z))) (mfderiv IL J (g.comp f) z u)
  congr 1
  · rw [hclm.mvfderiv_eq, eg.symmL_apply hxM, e.symmL_apply hxN]
    exact Bundle.Pullback.pullback_symm_eq e g hxM _
  · let szM : ((g : M → N) *ᵖ V) (f z) := s z
    let szN : V (g (f z)) := s z
    let wN : TangentSpace J (g (f z)) := mfderiv IL J (g.comp f) z u
    have hL : (TauCeti.Manifold.christoffelForm b
          ((cov.pullback I g).isCovariantDerivativeOn (s := eg.baseSet)) (f z) szM
          (mfderiv IL I f z u) : V (g (f z))) =
        ∑ i, eg.localFrameCoeff I b i (f z) szM •
          (cov.pullback I g (eg.localFrame b i) (f z) (mfderiv IL I f z u) : V (g (f z))) := by
      rw [TauCeti.Manifold.christoffelForm_apply b
        ((cov.pullback I g).isCovariantDerivativeOn (s := eg.baseSet)) hxM szM]
      simp only [sum_apply, smul_apply]
    have hR : TauCeti.Manifold.christoffelForm b (cov.isCovariantDerivativeOn (s := e.baseSet))
          (g (f z)) szN wN =
        ∑ i, e.localFrameCoeff J b i (g (f z)) szN • cov (e.localFrame b i) (g (f z)) wN := by
      rw [TauCeti.Manifold.christoffelForm_apply b
        (cov.isCovariantDerivativeOn (s := e.baseSet)) hxN szN]
      simp only [sum_apply, smul_apply]
    refine hL.trans ((Finset.sum_congr rfl fun i _ ↦ ?_).trans hR.symm)
    have hfrN : MDiffAt (T% (e.localFrame b i)) (g (f z)) :=
      ((e.contMDiffOn_localFrame_baseSet 1 b i).mdifferentiableOn one_ne_zero).mdifferentiableAt
        (e.open_baseSet.mem_nhds hxN)
    have hfrM : MDifferentiableAt I (I.prod 𝓘(𝕜, F))
        (fun y ↦ TotalSpace.mk' F y (eg.localFrame b i y)) (f z) :=
      ((eg.contMDiffOn_localFrame_baseSet 1 b i).mdifferentiableOn one_ne_zero).mdifferentiableAt
        (eg.open_baseSet.mem_nhds hxM)
    have hev : ∀ᶠ y in 𝓝 (f z), eg.localFrame b i y = e.localFrame b i (g y) :=
      Filter.eventually_of_mem (eg.open_baseSet.mem_nhds hxM) fun y hy ↦
        pullback_localFrame_apply_eq g e b hy i
    have hcongr := (cov.pullback I g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hfrM (mdifferentiableAt_pullback_section g hg hfrN) Filter.univ_mem hev
    have hcoeff : eg.localFrameCoeff I b i (f z) szM = e.localFrameCoeff J b i (g (f z)) szN := by
      rw [localFrameCoeff_eq_coord_clmAt eg b hxM szM i,
        localFrameCoeff_eq_coord_clmAt e b hxN szN i,
        eg.continuousLinearMapAt_apply_of_mem 𝕜 hxM szM,
        e.continuousLinearMapAt_apply_of_mem 𝕜 hxN szN]; rfl
    have hwN : mfderiv IL J (g ∘ f) z u = wN := rfl
    rw [hcoeff, hcongr, pullback_comp_apply cov g hg hfrN, ← mfderiv_comp_apply z hg hf u, hwN]
    rfl

end Construction

/-! ### 3. Agreement with `CovariantDerivative.alongCurve` -/

section AlongCurve

variable {𝕜 EM HM M EN HN N K : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] [TopologicalSpace HM] {I : ModelWithCorners 𝕜 EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [NormedAddCommGroup EN] [NormedSpace 𝕜 EN]
  [FiniteDimensional 𝕜 EN] [TopologicalSpace HN] {J : ModelWithCorners 𝕜 EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J 1 N]
  [ContMDiffVectorBundle 1 EN (TangentSpace J : N → Type _) J]
  [FunLike K M N] [ContinuousMapClass K M N]

/-- Along any differentiable curve `γ : 𝕜 → M`, differentiating a differentiable section `s` of
`f *ᵖ TangentSpace J` by `f^* ∇` in the direction `γ'(t)` agrees with the along-curve covariant
derivative of `s ∘ γ` along `f ∘ γ`. -/
theorem pullback_apply_curveVelocity_eq_alongCurve
    (cov : CovariantDerivative J EN (TangentSpace J : N → Type _)) (f : K) {γ : 𝕜 → M} {t : 𝕜}
    (hγ : MDifferentiableAt 𝓘(𝕜, 𝕜) I γ t) (hf : MDifferentiableAt I J f (γ t))
    {s : Π x : M, ((f : M → N) *ᵖ (TangentSpace J : N → Type _)) x}
    (hs : MDifferentiableAt I (I.prod 𝓘(𝕜, EN)) (fun y ↦ TotalSpace.mk' EN y (s y)) (γ t)) :
    cov.pullback I f s (γ t) (TauCeti.Manifold.curveVelocity I γ t) =
      alongCurve cov (f ∘ γ) (fun r ↦ s (γ r)) t := by
  set e := trivializationAt EN (TangentSpace J) (f (γ t))
  have hx : f (γ t) ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace J) (f (γ t))
  apply (e.continuousLinearEquivAt 𝕜 (f (γ t)) hx).injective
  rw [Bundle.Trivialization.coe_continuousLinearEquivAt_eq _ hx]
  let V : Π r : 𝕜, TangentSpace J ((f ∘ γ) r) := fun r ↦ s (γ r)
  have hRHS : e.continuousLinearMapAt 𝕜 (f (γ t)) (alongCurve cov (f ∘ γ) V t) =
      deriv (TauCeti.Manifold.sectionCoord 𝕜 (F := EN) (f ∘ γ) V (f (γ t))) t +
        TauCeti.Manifold.christoffelMap (Module.finBasis 𝕜 EN)
          (cov.isCovariantDerivativeOn (s := e.baseSet)) (f (γ t))
          (e.continuousLinearMapAt 𝕜 (f (γ t)) (V t))
          (deriv (extChartAt J (f (γ t)) ∘ (f ∘ γ)) t) := by
    rw [← alongCurveWithin_univ]
    have hC := continuousLinearMapAt_alongCurveWithin cov (γ := f ∘ γ) (s := Set.univ) (t := t) rfl
      V
    dsimp only [Function.comp_apply] at hC
    rwa [derivWithin_univ, derivWithin_univ] at hC
  change e.continuousLinearMapAt 𝕜 (f (γ t))
      (cov.pullback I f s (γ t) (TauCeti.Manifold.curveVelocity I γ t)) =
    e.continuousLinearMapAt 𝕜 (f (γ t)) (alongCurve cov (f ∘ γ) V t)
  rw [hRHS, continuousLinearMapAt_pullback_tangentSpace_apply cov f e hx hf hs]
  have hsec_eq : TauCeti.Manifold.sectionCoord 𝕜 (F := EN) (f ∘ γ) V (f (γ t)) =
      (fun y ↦ e.continuousLinearMapAt 𝕜 (f y) (s y)) ∘ γ :=
    funext fun r ↦ TauCeti.Manifold.sectionCoord_apply (f ∘ γ) V (f (γ t)) r
  have hderiv_sec : HasDerivAt (TauCeti.Manifold.sectionCoord 𝕜 (F := EN) (f ∘ γ) V (f (γ t)))
      (mvfderiv I (fun y ↦ e.continuousLinearMapAt 𝕜 (f y) (s y)) (γ t)
        (TauCeti.Manifold.curveVelocity I γ t)) t := by
    rw [hsec_eq]
    exact TauCeti.Manifold.hasDerivAt_comp_curve
      (mdifferentiableAt_clmAt_trivializationAt_pullback hs)
      (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ)
  have hfg : HasMFDerivAt 𝓘(𝕜, 𝕜) J (f ∘ γ) t
      ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (mfderiv I J f (γ t) (TauCeti.Manifold.curveVelocity I γ t))) :=
    (hf.hasMFDerivAt.comp t (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ)).congr_mfderiv
      (ContinuousLinearMap.ext_ring (by
        change (mfderiv I J f (γ t)) ((1 : 𝕜) • TauCeti.Manifold.curveVelocity I γ t) =
          (1 : 𝕜) • (mfderiv I J f (γ t)) (TauCeti.Manifold.curveVelocity I γ t)
        rw [one_smul, one_smul]))
  have hderiv_chart : deriv (extChartAt J (f (γ t)) ∘ (f ∘ γ)) t =
      e.continuousLinearMapAt 𝕜 (f (γ t))
        (mfderiv I J f (γ t) (TauCeti.Manifold.curveVelocity I γ t)) := by
    rw [← derivWithin_univ]
    exact TauCeti.Manifold.derivWithin_extChartAt_comp (f ∘ γ) hx uniqueDiffWithinAt_univ
      hfg.hasMFDerivWithinAt
  rw [hderiv_sec.deriv, hderiv_chart]

/-- Pulling back a tangent-bundle connection directly along a differentiable curve `γ : 𝕜 → N`
recovers `CovariantDerivative.alongCurve cov γ` when evaluated on the unit tangent vector `1`. -/
theorem pullback_curve_apply_one_eq_alongCurve
    {L : Type*} [FunLike L 𝕜 N] [ContinuousMapClass L 𝕜 N]
    (cov : CovariantDerivative J EN (TangentSpace J : N → Type _)) (γ : L) {t : 𝕜}
    (hγ : MDifferentiableAt 𝓘(𝕜, 𝕜) J γ t)
    {s : Π r : 𝕜, ((γ : 𝕜 → N) *ᵖ (TangentSpace J : N → Type _)) r}
    (hs : MDifferentiableAt 𝓘(𝕜, 𝕜) (𝓘(𝕜, 𝕜).prod 𝓘(𝕜, EN))
      (fun r ↦ TotalSpace.mk' EN r (s r)) t) :
    cov.pullback 𝓘(𝕜, 𝕜) γ s t (1 : 𝕜) = alongCurve cov γ s t := by
  have h := pullback_apply_curveVelocity_eq_alongCurve (I := 𝓘(𝕜, 𝕜)) cov γ
    (γ := id) (t := t) mdifferentiableAt_id hγ hs
  have hvel : TauCeti.Manifold.curveVelocity 𝓘(𝕜, 𝕜) id t = (1 : 𝕜) := by
    simp [TauCeti.Manifold.curveVelocity_apply]; rfl
  simpa only [Function.comp_id, id_eq, hvel] using h

end AlongCurve

/-! ### 4. Smoothness of the pullback connection -/

section Smoothness

variable {EM HM M EN HN N F K : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [FiniteDimensional ℝ EM] [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M] [NormedAddCommGroup EN]
  [NormedSpace ℝ EN] [FiniteDimensional ℝ EN] [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {V : N → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)] [∀ y, TopologicalSpace (V y)]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V J]
  [FunLike K M N] [ContinuousMapClass K M N]

omit [FiniteDimensional ℝ EM] [IsManifold I ∞ M] [FiniteDimensional ℝ EN] [IsManifold J ∞ N]
  [FiniteDimensional ℝ F] [∀ y, Module ℝ (V y)]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V J] in
private lemma contMDiffOn_mk_pullback {n : ℕ∞ω} (f : K) (hf : ContMDiff I J n f) {W : Set M}
    (hW : IsOpen W) {s : Π y : M, V (f y)}
    (hs : ContMDiffOn I (J.prod 𝓘(ℝ, F)) n (fun y ↦ TotalSpace.mk' F (E := V) (f y) (s y)) W) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) n
      (fun y ↦ TotalSpace.mk' F (E := (f : M → N) *ᵖ V) y (s y)) W := fun y hy ↦
  ((Bundle.Pullback.contMDiffAt_iff f hf.contMDiffAt).mpr
    ⟨contMDiffAt_id, (hs y hy).contMDiffAt (hW.mem_nhds hy)⟩).contMDiffWithinAt

omit [FiniteDimensional ℝ EN] in
/-- Local `C^n` (`n ≤ ∞`) regularity of `cov.pullback I f` on any open subset
`U ⊆ (e.pullback f).baseSet` whenever `cov` is `C^∞` on `e.baseSet`, with no Hausdorff assumption
on `N`. -/
theorem contMDiffCovariantDerivativeOn_pullback {n : ℕ∞ω} (hn : n ≤ ∞)
    (cov : CovariantDerivative J F V) (f : K) (hf : ContMDiff I J ∞ f)
    [ContMDiffVectorBundle ∞ F ((f : M → N) *ᵖ V) I] (e : Trivialization F (π F V))
    [MemTrivializationAtlas e] {U : Set M} (hU : IsOpen U) (hUe : U ⊆ (e.pullback f).baseSet)
    (hcov : ContMDiffCovariantDerivativeOn F ∞ cov.toFun e.baseSet) :
    ContMDiffCovariantDerivativeOn F n (cov.pullback I f).toFun U := by
  have hn1 : n + 1 ≤ ∞ := by simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using add_le_add_left hn 1
  have : IsManifold I (n + 1) M := IsManifold.of_le (n := ∞) hn1
  have : ContMDiffVectorBundle n EM (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle n F ((f : M → N) *ᵖ V) I := ContMDiffVectorBundle.of_le hn
  have : ContMDiffVectorBundle (n + 1) F ((f : M → N) *ᵖ V) I := ContMDiffVectorBundle.of_le hn1
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : IsManifold J (∞ + 1) N := by simpa using ‹IsManifold J ∞ N›
  have : ContMDiffVectorBundle (∞ + 1) F V J := ContMDiffVectorBundle.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle ∞ EM (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle ∞ EN (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  refine ⟨fun {s} hs ↦ ?_⟩
  let b := Module.finBasis ℝ F; let bT := Module.finBasis ℝ EM
  refine contMDiffOn_of_locally_contMDiffOn fun x₀ hx₀ ↦ ?_
  let eT := trivializationAt EM (TangentSpace I : M → Type _) x₀
  let W : Set M := U ∩ eT.baseSet
  have hW_open : IsOpen W := hU.inter eT.open_baseSet
  refine ⟨eT.baseSet, eT.open_baseSet, FiberBundle.mem_baseSet_trivializationAt' x₀, ?_⟩
  refine TauCeti.Manifold.contMDiffOn_hom_of_localFrame (b := bT) (e := eT)
    (e' := e.pullback f) (f := id) (u := W) contMDiffOn_id
    (fun y hy ↦ ⟨hy.2, hUe hy.1⟩) fun j ↦ ?_
  let Xj : Π y : M, TangentSpace I y := eT.localFrame bT j
  have hXj : CMDiff[W] n (T% Xj) :=
    (eT.contMDiffOn_localFrame_baseSet n bT j).mono inter_subset_right
  have hg : ContMDiffOn I 𝓘(ℝ, F) (n + 1) (fun y ↦ e.continuousLinearMapAt ℝ (f y) (s y)) W :=
    (((e.pullback f).contMDiffOn_iff (IB := I) (n := n + 1) (s := W)
      (fun y hy ↦ (e.pullback f).mem_source.mpr (hUe hy.1))).mp
        (hs.mono inter_subset_left)).2.congr
      fun y hy ↦ e.continuousLinearMapAt_apply_of_mem ℝ (hUe hy.1) (s y : V (f y))
  have hterm1 : ContMDiffOn I (I.prod 𝓘(ℝ, F)) n
      (fun y ↦ TotalSpace.mk' F (E := (f : M → N) *ᵖ V) y
        (e.symmL ℝ (f y) (mvfderiv I (fun z ↦ e.continuousLinearMapAt ℝ (f z) (s z)) y (Xj y))))
      W := by
    refine ((e.pullback f).contMDiffOn_iff (IB := I) (n := n) (s := W)
      (fun y hy ↦ (e.pullback f).mem_source.mpr (hUe hy.1))).mpr ⟨contMDiffOn_id, ?_⟩
    refine (hg.contMDiffOn_mvfderiv_apply hW_open hXj le_rfl).congr fun y hy ↦ ?_
    change (e ⟨f y, e.symmL ℝ (f y) _⟩).2 = _
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ (hUe hy.1),
      e.continuousLinearMapAt_symmL (R := ℝ) (hUe hy.1)]
  have hterm2_i (i : Fin (Module.finrank ℝ F)) : ContMDiffOn I (I.prod 𝓘(ℝ, F)) n
      (fun y ↦ TotalSpace.mk' F (E := (f : M → N) *ᵖ V) y
        (b.coord i (e.continuousLinearMapAt ℝ (f y) (s y)) •
          cov (e.localFrame b i) (f y) (mfderiv I J f y (Xj y)))) W := by
    have hci : ContMDiffOn I 𝓘(ℝ) n
        (fun y ↦ b.coord i (e.continuousLinearMapAt ℝ (f y) (s y))) W :=
      ((LinearMap.toContinuousLinearMap (b.coord i)).contMDiff.comp_contMDiffOn hg).of_le
        le_self_add
    have hcov_i := (hcov.contMDiff (e.contMDiffOn_localFrame_baseSet (∞ + 1) b i)).of_le hn
    have hcov_f := hcov_i.comp ((hf.of_le hn).contMDiffOn (s := W)) fun y hy ↦ hUe hy.1
    have htan := ((hf.contMDiff_tangentMap (m := ∞) (by simp)).of_le hn).comp_contMDiffOn hXj
    exact hci.smul_section
      (contMDiffOn_mk_pullback f (hf.of_le hn) hW_open (hcov_f.clm_bundle_apply htan))
  refine (hterm1.add_section
    (ContMDiffOn.sum_section (s := Finset.univ) fun i _ ↦ hterm2_i i)).congr fun y hy ↦ ?_
  have hsy : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun z ↦ TotalSpace.mk' F z (s z)) y :=
    ((hs y hy.1).contMDiffAt (hU.mem_nhds hy.1)).mdifferentiableAt (by simp)
  have hfy : MDifferentiableAt I J f y := hf.mdifferentiable (by simp) y
  have hfy_base : f y ∈ e.baseSet := hUe hy.1
  apply congrArg (TotalSpace.mk' F (E := (f : M → N) *ᵖ V) y)
  change cov.pullback I f s y (Xj y) =
    e.symmL ℝ (f y) (mvfderiv I (fun z ↦ e.continuousLinearMapAt ℝ (f z) (s z)) y (Xj y)) +
      ∑ i, b.coord i (e.continuousLinearMapAt ℝ (f y) (s y)) •
        cov (e.localFrame b i) (f y) (mfderiv I J f y (Xj y))
  rw [pullback_eq_of_mem_baseSet cov f e hfy_base hfy hsy]
  change e.symmL ℝ (f y) (mvfderiv I (fun z ↦ e.continuousLinearMapAt ℝ (f z) (s z)) y (Xj y)) +
      TauCeti.Manifold.christoffelForm b (cov.isCovariantDerivativeOn (s := e.baseSet))
        (f y) (s y : V (f y)) (mfderiv I J f y (Xj y)) = _
  congr 1
  rw [TauCeti.Manifold.christoffelForm_apply b (cov.isCovariantDerivativeOn (s := e.baseSet))
    hfy_base (s y : V (f y))]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [localFrameCoeff_eq_coord_clmAt e b hfy_base (s y : V (f y)) i]

private lemma contMDiffCovariantDerivativeOn_one_of_top (cov : CovariantDerivative J F V)
    (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    (hcov : ContMDiffCovariantDerivativeOn F ∞ cov.toFun e.baseSet) :
    ContMDiffCovariantDerivativeOn F 1 cov.toFun e.baseSet := by
  have : IsManifold J (1 + 1) N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J (∞ + 1) N := by simpa using ‹IsManifold J ∞ N›
  have : ContMDiffVectorBundle (1 + 1) F V J := ContMDiffVectorBundle.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle (∞ + 1) F V J := ContMDiffVectorBundle.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle ∞ EN (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  let b := Module.finBasis ℝ F
  have hfr : ContMDiffCovariantDerivativeOn F 1
      (TauCeti.Manifold.frameCovariantDerivative J b e) e.baseSet :=
    TauCeti.Manifold.contMDiffCovariantDerivativeOn_frameCovariantDerivative (I := J) (e := e)
      (m := ∞) (k := ∞) (n := 1) b (by simp) (by simp)
  refine ⟨fun {σ} hσ ↦ ?_⟩
  have h2 : ContMDiffOn J (J.prod 𝓘(ℝ, EN →L[ℝ] F)) 1
      (fun y ↦ TotalSpace.mk' (EN →L[ℝ] F) (E := fun z ↦ TangentSpace J z →L[ℝ] V z) y
        (∑ i, e.localFrameCoeff J b i y (σ y) • cov (e.localFrame b i) y)) e.baseSet :=
    ContMDiffOn.sum_section fun i _ ↦
      ((contMDiffOn_baseSet_localFrameCoeff b hσ i).of_le (by simp)).smul_section
        ((hcov.contMDiff (e.contMDiffOn_localFrame_baseSet (∞ + 1) b i)).of_le (by simp))
  refine ((hfr.contMDiff hσ).add_section h2).congr fun y hy ↦ ?_
  apply congrArg (TotalSpace.mk' (EN →L[ℝ] F) (E := fun z ↦ TangentSpace J z →L[ℝ] V z) y)
  have hσy : MDiffAt (T% σ) y :=
    ((hσ y hy).contMDiffAt (e.open_baseSet.mem_nhds hy)).mdifferentiableAt (by simp)
  rw [TauCeti.Manifold.covariantDerivative_eq_add_christoffelForm b
      (cov.isCovariantDerivativeOn (s := e.baseSet)) hy hσy,
    TauCeti.Manifold.christoffelForm_apply b (cov.isCovariantDerivativeOn (s := e.baseSet)) hy]
  rfl

omit [FiniteDimensional ℝ EN] in
/-- Global `C^∞` regularity of `cov.pullback I f` from local `C^∞` regularity of `cov` on
trivialization base sets. -/
theorem contMDiffCovariantDerivative_pullback_of_trivializationAt
    (cov : CovariantDerivative J F V) (f : K) (hf : ContMDiff I J ∞ f)
    [ContMDiffVectorBundle ∞ F ((f : M → N) *ᵖ V) I]
    (hloc : ∀ y : N,
      ContMDiffCovariantDerivativeOn F ∞ cov.toFun (trivializationAt F V y).baseSet) :
    ContMDiffCovariantDerivative (cov.pullback I f) ∞ := by
  refine ⟨⟨fun {s} hs ↦ contMDiffOn_univ.mpr fun x ↦ ?_⟩⟩
  let e := trivializationAt F V (f x)
  have hx : x ∈ (e.pullback f).baseSet := FiberBundle.mem_baseSet_trivializationAt F V (f x)
  exact ((contMDiffCovariantDerivativeOn_pullback (n := ∞) le_rfl cov f hf e
    (e.pullback f).open_baseSet Subset.rfl (hloc (f x))).contMDiff
      (hs.mono (Set.subset_univ _)) x hx).contMDiffAt ((e.pullback f).open_baseSet.mem_nhds hx)

/-- Pulling back a `C^∞` connection along a `C^∞` map into a Hausdorff manifold yields a `C^∞`
connection. -/
theorem contMDiffCovariantDerivative_pullback [T2Space N] (cov : CovariantDerivative J F V)
    [ContMDiffCovariantDerivative cov ∞] (f : K) (hf : ContMDiff I J ∞ f)
    [ContMDiffVectorBundle ∞ F ((f : M → N) *ᵖ V) I] :
    ContMDiffCovariantDerivative (cov.pullback I f) ∞ :=
  contMDiffCovariantDerivative_pullback_of_trivializationAt cov f hf fun y ↦
    cov.contMDiffCovariantDerivativeOn_of_isOpen (trivializationAt F V y).open_baseSet

/-- Typeclass instance registering that the pullback of a `C^∞` connection along a bundled `C^∞`
map into a Hausdorff manifold is `C^∞`, so `CovariantDerivative.roughLaplacian`,
`secondCovariantDerivative`, and `curvatureTensor` apply directly. -/
instance instContMDiffCovariantDerivativePullback [T2Space N] (cov : CovariantDerivative J F V)
    [ContMDiffCovariantDerivative cov ∞] (f : C^∞⟮I, M; J, N⟯) :
    ContMDiffCovariantDerivative (cov.pullback I f) ∞ :=
  contMDiffCovariantDerivative_pullback cov f f.contMDiff

/-- Typeclass instance registering that the pullback of the Levi-Civita connection along a bundled
`C^∞` map is `C^∞`, without requiring `T2Space N`. -/
instance instContMDiffCovariantDerivativePullbackLeviCivita
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ EN (fun y : N ↦ TangentSpace J y)] (f : C^∞⟮I, M; J, N⟯) :
    ContMDiffCovariantDerivative ((leviCivitaConnection J N).pullback I f) ∞ := by
  have : IsManifold J (∞ + 1) N := by simpa using ‹IsManifold J ∞ N›
  have : IsManifold J (∞ + 2) N := IsManifold.of_le (n := ∞) (by norm_cast)
  have : IsContMDiffRiemannianBundle J (∞ + 1) EN (fun y : N ↦ TangentSpace J y) := by
    simpa using ‹IsContMDiffRiemannianBundle J ∞ EN (fun y : N ↦ TangentSpace J y)›
  have : ContMDiffVectorBundle ∞ EN (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  exact contMDiffCovariantDerivative_pullback_of_trivializationAt (leviCivitaConnection J N) f
    f.contMDiff fun y ↦
      contMDiffCovariantDerivativeOn_leviCivitaConnection (I := J) (M := N) (m := ∞) (k := ∞)
        (trivializationAt EN (TangentSpace J) y).open_baseSet (by simp) (by simp)

end Smoothness

/-! ### 5. Metric compatibility and pullback curvature -/

section MetricCompatibility

variable {EM HM M EN HN N F K : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {V : N → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ y, NormedAddCommGroup (V y)] [∀ y, InnerProductSpace ℝ (V y)] [FiberBundle F V]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V J] [IsContMDiffRiemannianBundle J 1 F V]
  [FunLike K M N] [ContinuousMapClass K M N]

/-- **Metric compatibility of pullback connections**: if `∇` is compatible with the Riemannian
metric on `V → N`, then `f^* ∇` is compatible with the pullback Riemannian metric on `f *ᵖ V`. -/
theorem IsMetricCompatible.pullback {cov : CovariantDerivative J F V}
    (hcov : cov.IsMetricCompatible) (f : K) (hf : MDifferentiable I J f)
    [ContMDiffVectorBundle 1 F ((f : M → N) *ᵖ V) I]
    [IsContMDiffRiemannianBundle I 1 F ((f : M → N) *ᵖ V)] :
    (cov.pullback I f).IsMetricCompatible := by
  let _ : ∀ y : M, TopologicalSpace (((f : M → N) *ᵖ V) y) := fun y ↦
    (Bundle.Pullback.instNormedAddCommGroup (E := V) (f : M → N) y).toPseudoMetricSpace
      |>.toUniformSpace.toTopologicalSpace
  let _ : ∀ y : M, AddCommGroup (((f : M → N) *ᵖ V) y) := fun y ↦
    (Bundle.Pullback.instNormedAddCommGroup (E := V) (f : M → N) y).toAddCommGroup
  let _ : ∀ y : M, Module ℝ (((f : M → N) *ᵖ V) y) := fun y ↦
    (Bundle.Pullback.instInnerProductSpace (E := V) (f : M → N) y).toModule
  refine (isMetricCompatible_iff_derivMetricTensor_eq_zero (cov := cov.pullback I f)).mpr ?_
  funext x; ext v w u
  let vN : V (f x) := v; let wN : V (f x) := w
  let σ : Π z : N, V z := FiberBundle.extend F vN
  let τ : Π z : N, V z := FiberBundle.extend F wN
  have hσ := FiberBundle.mdifferentiableAt_extend J F vN
  have hτ := FiberBundle.mdifferentiableAt_extend J F wN
  let σf : Π y : M, ((f : M → N) *ᵖ V) y := fun y ↦ σ (f y)
  let τf : Π y : M, ((f : M → N) *ᵖ V) y := fun y ↦ τ (f y)
  have happly := derivMetricTensor_apply (cov := cov.pullback I f) (σ := σf) (τ := τf)
    (X := fun _ ↦ u) x (mdifferentiableAt_pullback_section f (hf x) hσ)
    (mdifferentiableAt_pullback_section f (hf x) hτ)
  have hσx : σf x = v := FiberBundle.extend_apply_self F vN
  have hτx : τf x = w := FiberBundle.extend_apply_self F wN
  rw [hσx, hτx] at happly
  refine happly.trans ?_
  have hinner : mvfderiv I (fun y ↦ inner ℝ (σf y) (τf y)) x u =
      mvfderiv J (fun z ↦ inner ℝ (σ z) (τ z)) (f x) (mfderiv I J f x u) :=
    mvfderiv_comp_apply x (hσ.inner_bundle hτ) (hf x) u
  have hcov_σ : (cov.pullback I f σf x u : V (f x)) = cov σ (f x) (mfderiv I J f x u) :=
    pullback_comp_apply cov f (hf x) hσ u
  have hcov_τ : (cov.pullback I f τf x u : V (f x)) = cov τ (f x) (mfderiv I J f x u) :=
    pullback_comp_apply cov f (hf x) hτ u
  change mvfderiv I (fun y ↦ inner ℝ (σf y) (τf y)) x u -
      inner ℝ (cov.pullback I f σf x u : V (f x)) (τ (f x)) -
      inner ℝ (σ (f x)) (cov.pullback I f τf x u : V (f x)) = 0
  have hin1 : inner ℝ (cov.pullback I f σf x u : V (f x)) (τ (f x)) =
      inner ℝ (cov σ (f x) (mfderiv I J f x u)) (τ (f x)) := congrArg (inner ℝ · (τ (f x))) hcov_σ
  have hin2 : inner ℝ (σ (f x)) (cov.pullback I f τf x u : V (f x)) =
      inner ℝ (σ (f x)) (cov τ (f x) (mfderiv I J f x u)) := congrArg (inner ℝ (σ (f x))) hcov_τ
  rw [hinner, hin1, hin2, hcov.mvfderiv_inner_eq (fun _ ↦ mfderiv I J f x u) hσ hτ]; ring

end MetricCompatibility

section Curvature

variable {EM HM M EN HN N F : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [FiniteDimensional ℝ EM] [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [IsManifold I ∞ M] [NormedAddCommGroup EN]
  [NormedSpace ℝ EN] [FiniteDimensional ℝ EN] [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold J ∞ N] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {V : N → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)] [∀ y, TopologicalSpace (V y)]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V J]

/-- **Pullback curvature formula**: the curvature tensor of `f^* ∇` at `x` is the pullback of the
curvature tensor of `∇` at `f x` along `df_x`:
$$R^{f^*\nabla}_x(u_1, u_2)v = R^\nabla_{f(x)}(df_x(u_1), df_x(u_2))v.$$ -/
theorem curvatureTensor_pullback_apply
    (cov : CovariantDerivative J F V) [ContMDiffCovariantDerivative cov ∞]
    (f : C^∞⟮I, M; J, N⟯) (x : M) (u₁ u₂ : TangentSpace I x) (v : ((f : M → N) *ᵖ V) x) :
    (cov.pullback I f).curvatureTensor x u₁ u₂ v =
      cov.curvatureTensor (f x) (mfderiv I J f x u₁) (mfderiv I J f x u₂) v := by
  let b := Module.finBasis ℝ F; let e := trivializationAt F V (f x)
  have hxN : f x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F V (f x)
  have hxM : x ∈ (e.pullback f).baseSet := hxN
  let hsN := e.isLocalFrameOn_localFrame_baseSet J 2 b
  let hsM := (e.pullback f).isLocalFrameOn_localFrame_baseSet I 2 b
  have hcovN_inf : ContMDiffCovariantDerivativeOn F ∞ cov.toFun e.baseSet :=
    cov.contMDiffCovariantDerivativeOn_of_isOpen e.open_baseSet
  have hcovN1 := contMDiffCovariantDerivativeOn_one_of_top cov e hcovN_inf
  have hcovM1 := contMDiffCovariantDerivativeOn_pullback (n := 1) (by simp) cov f f.contMDiff e
    (e.pullback f).open_baseSet Subset.rfl hcovN_inf
  have hcoeff_pt {y : M} (hy : y ∈ (e.pullback f).baseSet) (l : Fin (Module.finrank ℝ F))
      (a : V (f y)) : hsM.coeff l y a = hsN.coeff l (f y) a := by
    have hyN : f y ∈ e.baseSet := hy
    let aM : ((f : M → N) *ᵖ V) y := a
    let sM : Π w : M, ((f : M → N) *ᵖ V) w := FiberBundle.extend F aM
    let sN : Π z : N, V z := FiberBundle.extend F a
    have hbasM : hsM.toBasisAt hy = (e.pullback f).basisAt b hy := by
      ext j; rw [hsM.toBasisAt_coe hy j]; exact (e.pullback f).localFrame_apply_of_mem_baseSet b hy
    have hbasN : hsN.toBasisAt hyN = e.basisAt b hyN := by
      ext j; rw [hsN.toBasisAt_coe hyN j]; exact e.localFrame_apply_of_mem_baseSet b hyN
    have hM : hsM.coeff l y aM = (e.pullback f).localFrameCoeff I b l y (sM y) := by
      rw [← FiberBundle.extend_apply_self F aM, hsM.coeff_apply_of_mem hy sM l, hbasM,
        ← (e.pullback f).localFrameCoeff_apply_of_mem_baseSet (I := I) b hy sM l]
    have hN : hsN.coeff l (f y) a = e.localFrameCoeff J b l (f y) (sN (f y)) := by
      rw [← FiberBundle.extend_apply_self F a, hsN.coeff_apply_of_mem hyN sN l, hbasN,
        ← e.localFrameCoeff_apply_of_mem_baseSet (I := J) b hyN sN l]
    change hsM.coeff l y aM = hsN.coeff l (f y) a
    rw [hM, hN, localFrameCoeff_eq_coord_clmAt (e.pullback f) b hy (sM y) l,
      localFrameCoeff_eq_coord_clmAt e b hyN (sN (f y)) l,
      (e.pullback f).continuousLinearMapAt_apply_of_mem ℝ hy (sM y),
      e.continuousLinearMapAt_apply_of_mem ℝ hyN (sN (f y))]
    dsimp only [sM, sN]; rw [FiberBundle.extend_apply_self, FiberBundle.extend_apply_self]; rfl
  obtain ⟨X₁, hX₁, hX₁x⟩ := exists_contMDiff_section_eq I EM ∞ u₁
  obtain ⟨X₂, hX₂, hX₂x⟩ := exists_contMDiff_section_eq I EM ∞ u₂
  obtain ⟨Y₁, hY₁, hY₁x⟩ := exists_contMDiff_section_eq J EN ∞ (mfderiv I J f x u₁)
  obtain ⟨Y₂, hY₂, hY₂x⟩ := exists_contMDiff_section_eq J EN ∞ (mfderiv I J f x u₂)
  have hform_eq (j l : Fin (Module.finrank ℝ F)) :
      ∀ᶠ y in 𝓝 x, hsM.connectionForm (cov.pullback I f) j l y =
        TauCeti.mpullback I J f (hsN.connectionForm cov j l) y := by
    filter_upwards [(e.pullback f).open_baseSet.mem_nhds hxM] with y hy
    ext w; simp only [IsLocalFrameOn.connectionForm_apply, TauCeti.mpullback_apply]
    have hfrN : MDiffAt (T% (e.localFrame b j)) (f y) :=
      ((e.contMDiffOn_localFrame_baseSet 1 b j).mdifferentiableOn one_ne_zero).mdifferentiableAt
        (e.open_baseSet.mem_nhds hy)
    have hfr_ev : ∀ᶠ z in 𝓝 y, (e.pullback f).localFrame b j z = e.localFrame b j (f z) :=
      Filter.eventually_of_mem ((e.pullback f).open_baseSet.mem_nhds hy) fun z hz ↦
        pullback_localFrame_apply_eq f e b hz j
    have hfrM : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun z ↦ TotalSpace.mk' F z ((e.pullback f).localFrame b j z)) y :=
      (((e.pullback f).contMDiffOn_localFrame_baseSet 1 b j).mdifferentiableOn
        one_ne_zero).mdifferentiableAt ((e.pullback f).open_baseSet.mem_nhds hy)
    have hfy : MDifferentiableAt I J f y := f.contMDiff.mdifferentiable (by simp) y
    rw [(cov.pullback I f).isCovariantDerivativeOnUniv.congr_of_eventuallyEq hfrM
      (mdifferentiableAt_pullback_section f hfy hfrN) Filter.univ_mem hfr_ev,
      pullback_comp_apply cov f hfy hfrN]
    exact hcoeff_pt hy l _
  have hbasis_eq (j : Fin (Module.finrank ℝ F)) :
      (cov.pullback I f).curvatureTensor x u₁ u₂ ((e.pullback f).localFrame b j x) =
        cov.curvatureTensor (f x) (mfderiv I J f x u₁) (mfderiv I J f x u₂)
          (e.localFrame b j (f x)) := by
    let lhs : ((f : M → N) *ᵖ V) x :=
      (cov.pullback I f).curvatureTensor x u₁ u₂ ((e.pullback f).localFrame b j x)
    let rhs : V (f x) :=
      cov.curvatureTensor (f x) (mfderiv I J f x u₁) (mfderiv I J f x u₂) (e.localFrame b j (f x))
    have hM_op : lhs =
        (cov.pullback I f).curvatureOperator X₁ X₂ ((e.pullback f).localFrame b j) x := by
      simpa only [lhs, hX₁x, hX₂x] using (cov.pullback I f).curvatureTensor_apply_of_contMDiffOn x
        (e.pullback f).open_baseSet hxM hX₁.contMDiffOn hX₂.contMDiffOn
        ((e.pullback f).contMDiffOn_localFrame_baseSet ∞ b j)
    have hN_op : rhs = cov.curvatureOperator Y₁ Y₂ (e.localFrame b j) (f x) := by
      simpa only [rhs, hY₁x, hY₂x] using cov.curvatureTensor_apply_of_contMDiffOn (f x)
        e.open_baseSet hxN hY₁.contMDiffOn hY₂.contMDiffOn
        (e.contMDiffOn_localFrame_baseSet ∞ b j)
    apply (hsN.toBasisAt hxN).repr.injective; ext l
    have hrepr (a : V (f x)) : (hsN.toBasisAt hxN).repr a l = hsN.coeff l (f x) a := by
      have hN := hsN.coeff_apply_of_mem hxN (FiberBundle.extend F a) l
      rwa [FiberBundle.extend_apply_self, eq_comm] at hN
    change (hsN.toBasisAt hxN).repr (lhs : V (f x)) l = (hsN.toBasisAt hxN).repr rhs l
    rw [hrepr (lhs : V (f x)), hrepr rhs, ← hcoeff_pt hxM l (lhs : V (f x)),
      show (lhs : V (f x)) =
        (cov.pullback I f).curvatureOperator X₁ X₂ ((e.pullback f).localFrame b j) x from hM_op,
      hN_op, hsM.coeff_curvatureOperator_eq_mextDeriv_add_wedge (cov.pullback I f) le_rfl
        (e.pullback f).open_baseSet hxM (hX₁.of_le (by simp)).contMDiffOn
        (hX₂.of_le (by simp)).contMDiffOn j l,
      hsN.coeff_curvatureOperator_eq_mextDeriv_add_wedge cov le_rfl
        e.open_baseSet hxN (hY₁.of_le (by simp)).contMDiffOn
        (hY₂.of_le (by simp)).contMDiffOn j l, hX₁x, hX₂x, hY₁x, hY₂x]
    have hd_eq : TauCeti.mextDeriv (hsM.connectionForm (cov.pullback I f) j l) x ![u₁, u₂] =
        TauCeti.mextDeriv (hsN.connectionForm cov j l) (f x)
          ![mfderiv I J f x u₁, mfderiv I J f x u₂] := by
      rw [TauCeti.mextDeriv_congr_of_eventuallyEq (hform_eq j l),
        ← TauCeti.mpullback_mextDeriv_at (f.contMDiff.contMDiffAt.of_le (by simp))
          (hsN.contMDiffAt_connectionForm cov le_rfl e.open_baseSet hxN j l)]
      simp only [TauCeti.mpullback_apply]; congr 1; ext k; fin_cases k <;> rfl
    have h1 (u : TangentSpace I x) :
        (fun i : Fin 1 ↦ mfderiv I J f x (![u] i)) = ![mfderiv I J f x u] :=
      funext fun i ↦ by fin_cases i; rfl
    rw [hd_eq]; congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [TauCeti.RoughForm.wedge_apply_one_one, (hform_eq m l).self_of_nhds,
      (hform_eq j m).self_of_nhds, TauCeti.mpullback_apply, h1]
  let vN : V (f x) := v
  have hvN : vN = ∑ j, b.repr (e.continuousLinearMapAt ℝ (f x) vN) j • e.localFrame b j (f x) :=
    b.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e) hxN vN
  have hvM : v = ∑ j, b.repr (e.continuousLinearMapAt ℝ (f x) vN) j •
      (e.pullback f).localFrame b j x :=
    hvN.trans (Finset.sum_congr rfl fun j _ ↦
      congrArg (_ • ·) (pullback_localFrame_apply_eq f e b hxM j).symm)
  conv_lhs => rw [hvM, map_sum]
  conv_rhs => rw [show (v : V (f x)) = vN from rfl, hvN, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul]; exact congrArg (_ • ·) (hbasis_eq j)

end Curvature

end CovariantDerivative

/-! ### 6. Bridges to `ambientCovDerivAlong`, `mapSecondFundamentalForm`, and `tensionField` -/

namespace TauCeti.Manifold

section PushforwardHelper

variable {E H M F H' N K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J 2 N] [FunLike K M N] [ContinuousMapClass K M N]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma pushforward_section_coord_data (f : K) {x : M} (hf : ContMDiffAt I J 2 f x)
    {W : Π y : M, TangentSpace I y} (hW : MDiffAt (T% W) x) :
    let e_N := trivializationAt F (TangentSpace J) (f x)
    let ψ : M → F := extChartAt J (f x) ∘ f
    let s : Π y : M, ((f : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
      fun y ↦ mfderiv I J f y (W y)
    (∀ᶠ y in 𝓝 x, ∀ w : TangentSpace I y,
      e_N.continuousLinearMapAt ℝ (f y) (mfderiv I J f y w) = mvfderiv I ψ y w) ∧
    MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ mvfderiv I ψ y (W y)) x ∧
    MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (s y)) x := by
  have : IsManifold I 1 M := IsManifold.of_le (n := 2) one_le_two
  have : IsManifold J 1 N := IsManifold.of_le (n := 2) one_le_two
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := 2) (by simp)
  set e_N := trivializationAt F (TangentSpace J) (f x)
  have hmem_chart : f x ∈ (chartAt H' (f x)).source := mem_chart_source H' (f x)
  have hmem_base : f x ∈ e_N.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x)
  let ψ : M → F := extChartAt J (f x) ∘ f
  have hψ : ContMDiffAt I 𝓘(ℝ, F) 2 ψ x :=
    (contMDiffAt_extChartAt' (I := J) (n := 2) hmem_chart).comp x hf
  have hf_diff : ∀ᶠ y in 𝓝 x, MDifferentiableAt I J f y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1
      (hf.of_le one_le_two)).mono fun _ hy ↦ hy.mdifferentiableAt one_ne_zero
  have h_eq : ∀ᶠ y in 𝓝 x, ∀ w : TangentSpace I y,
      e_N.continuousLinearMapAt ℝ (f y) (mfderiv I J f y w) = mvfderiv I ψ y w := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds ((chartAt H' (f x)).open_source.mem_nhds
      hmem_chart), hf_diff] with y hy_chart hy_diff w
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hy_chart]
    exact (mfderiv_comp_apply y (mdifferentiableAt_extChartAt hy_chart) hy_diff w).symm
  have hψW_diff : MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ mvfderiv I ψ y (W y)) x :=
    TauCeti.mdifferentiableAt_mvfderiv_apply hψ (by simp) hW
  let s : Π y : M, ((f : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun y ↦ mfderiv I J f y (W y)
  have hs_diff : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (s y)) x := by
    rw [mdifferentiableAt_section_iff]; refine hψW_diff.congr_of_eventuallyEq ?_
    filter_upwards [h_eq, hf.continuousAt.preimage_mem_nhds
      (e_N.open_baseSet.mem_nhds hmem_base)] with y hy hyb
    change (e_N ⟨f y, mfderiv I J f y (W y)⟩).2 = mvfderiv I ψ y (W y)
    rw [← e_N.continuousLinearMapAt_apply_of_mem ℝ hyb, hy (W y)]
  exact ⟨h_eq, hψW_diff, hs_diff⟩

end PushforwardHelper

section AmbientBridge

variable {E_M H_M M E_N H_N N K : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M]
  [FiniteDimensional ℝ E_M] [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y)]
  [FunLike K M N] [ContinuousMapClass K M N]

/-- The pullback of the ambient Levi-Civita connection applied to the pushed-forward vector field
`y ↦ mfderiv I_M I_N f y (W y)` coincides with `ambientCovDerivAlong`. -/
theorem pullback_leviCivitaConnection_mfderiv_eq_ambientCovDerivAlong
    [I_M.Boundaryless] [T2Space M] (f : K) {x : M} (hf : ContMDiffAt I_M I_N 2 f x)
    {W : Π y : M, TangentSpace I_M y} (hW : MDiffAt (T% W) x) (u : TangentSpace I_M x) :
    (leviCivitaConnection I_N N).pullback I_M f (fun y ↦ mfderiv I_M I_N f y (W y)) x u =
      ambientCovDerivAlong I_M I_N f W x u := by
  have : IsManifold I_N (1 + 1) N := by simpa only [one_add_one_eq_two] using ‹IsManifold I_N 2 N›
  have : ContMDiffVectorBundle 1 E_N (TangentSpace I_N : N → Type _) I_N :=
    TangentBundle.contMDiffVectorBundle
  set e_N := trivializationAt E_N (TangentSpace I_N) (f x)
  have hmem_base : f x ∈ e_N.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) (f x)
  let s : Π y : M, ((f : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y :=
    fun y ↦ mfderiv I_M I_N f y (W y)
  obtain ⟨h_eq, -, hs_diff⟩ := pushforward_section_coord_data f hf hW
  have h_ev : (fun y ↦ e_N.continuousLinearMapAt ℝ (f y) (s y)) =ᶠ[𝓝 x]
      fun y ↦ mvfderiv I_M (extChartAt I_N (f x) ∘ f) y (W y) := h_eq.mono fun y hy ↦ hy (W y)
  apply (e_N.continuousLinearEquivAt ℝ (f x) hmem_base).injective
  rw [Bundle.Trivialization.coe_continuousLinearEquivAt_eq _ hmem_base]
  change e_N.continuousLinearMapAt ℝ (f x) ((leviCivitaConnection I_N N).pullback I_M f s x u) =
    e_N.continuousLinearMapAt ℝ (f x) (ambientCovDerivAlong I_M I_N f W x u)
  rw [continuousLinearMapAt_pullback_tangentSpace_apply (leviCivitaConnection I_N N) f e_N hmem_base
      (hf.mdifferentiableAt (by norm_num)) hs_diff u,
    continuousLinearMapAt_ambientCovDerivAlong hf hW u,
    h_ev.mvfderiv_eq, h_eq.self_of_nhds (W x), h_eq.self_of_nhds u]

end AmbientBridge

section SecondFundamentalFormBridge

variable {E H M F H' N K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  [FunLike K M N] [ContinuousMapClass K M N]

/-- The pullback Levi-Civita derivative of `df(W)` splits as `df_x(∇^M_u W)` plus the map second
fundamental form `(∇ df)_x(u, W x)`. -/
theorem pullback_leviCivitaConnection_mfderiv_eq_add_mapSecondFundamentalForm
    [J.Boundaryless] (f : K) {x : M} (hf : ContMDiffAt I J 2 f x)
    {W : Π y : M, TangentSpace I y} (hW : MDiffAt (T% W) x) (u : TangentSpace I x) :
    (leviCivitaConnection J N).pullback I f (fun y ↦ mfderiv I J f y (W y)) x u =
      mfderiv I J f x (leviCivitaConnection I M W x u) +
        mapSecondFundamentalForm I J f x u (W x) := by
  have : IsManifold J (1 + 1) N := by simpa only [one_add_one_eq_two] using ‹IsManifold J 2 N›
  have : IsManifold J (minSmoothness ℝ 2) N := IsManifold.of_le (n := 2) (by simp)
  have : ContMDiffVectorBundle 1 F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  set e_N := trivializationAt F (TangentSpace J) (f x); set bF := Module.finBasis ℝ F
  have hmem_chart : f x ∈ (chartAt H' (f x)).source := mem_chart_source H' (f x)
  have hmem_base : f x ∈ e_N.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x)
  let s : Π y : M, ((f : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun y ↦ mfderiv I J f y (W y)
  obtain ⟨h_eq, hψW_diff, hs_diff⟩ := pushforward_section_coord_data f hf hW
  apply (e_N.continuousLinearEquivAt ℝ (f x) hmem_base).injective
  refine bF.ext_elem fun α ↦ ?_
  rw [Bundle.Trivialization.coe_continuousLinearEquivAt_eq _ hmem_base]
  let g : N → ℝ := fun y ↦ bF.coord α (extChartAt J (f x) y - extChartAt J (f x) (f x))
  have hg2 : ContMDiffAt J 𝓘(ℝ) 2 g (f x) :=
    (bF.coord α).toContinuousLinearMap.contMDiff.contMDiffAt.comp (f x)
      (contMDiffAt_extChartAt.sub contMDiffAt_const)
  have hdg_at (y : N) (hy : y ∈ (chartAt H' (f x)).source) (v : TangentSpace J y) :
      mvfderiv J g y v = bF.coord α (e_N.continuousLinearMapAt ℝ y v) := by
    have hc := (bF.coord α).toContinuousLinearMap.mvfderiv_comp_apply
      ((mdifferentiableAt_extChartAt hy).sub
        (mdifferentiableAt_const (c := extChartAt J (f x) (f x)))) v
    have hsub : mvfderiv J (⇑(extChartAt J (f x)) - fun _ : N ↦ extChartAt J (f x) (f x)) y v =
        e_N.continuousLinearMapAt ℝ y v := by
      rw [mvfderiv_sub (mdifferentiableAt_extChartAt hy) mdifferentiableAt_const, mvfderiv_const,
        sub_zero, TangentBundle.continuousLinearMapAt_trivializationAt hy]; rfl
    exact hc.trans (congrArg (bF.coord α) hsub)
  let Z : Π y : N, TangentSpace J y := FiberBundle.extend F (mfderiv I J f x (W x))
  have hZ : MDiffAt (T% Z) (f x) := FiberBundle.mdifferentiableAt_extend J F (mfderiv I J f x (W x))
  have hvf := mvfderiv_mapSecondFundamentalForm_vectorField (I := I) (J := J) hf hg2
    (fun _ ↦ u) hW hZ (FiberBundle.extend_apply_self F _)
  rw [hdg_at (f x) hmem_chart] at hvf
  have hZ_const : (fun y ↦ mvfderiv J g y (Z y)) =ᶠ[𝓝 (f x)]
      fun _ ↦ bF.coord α (e_N.continuousLinearMapAt ℝ (f x) (mfderiv I J f x (W x))) := by
    filter_upwards [chart_source_mem_nhds H' (f x)] with y hy
    rw [hdg_at y hy (Z y)]; refine congrArg (bF.coord α) ?_
    have hyb : y ∈ e_N.baseSet := by simpa [e_N] using hy
    dsimp only [Z]; rw [extend_eq_trivializationAt_symm]
    exact (congrArg _ (e_N.symmL_apply (R := ℝ) hyb (mfderiv I J f x (W x))).symm).trans
      ((e_N.continuousLinearMapAt_symmL hyb _).trans
        (continuousLinearMapAt_trivializationAt_self (I := J) (f x) _).symm)
  have hdg_comp : (fun z ↦ mvfderiv J g (f z) (mfderiv I J f z (W z))) =ᶠ[𝓝 x]
      fun z ↦ bF.coord α (e_N.continuousLinearMapAt ℝ (f z) (mfderiv I J f z (W z))) :=
    Filter.eventually_of_mem (hf.continuousAt.preimage_mem_nhds (chart_source_mem_nhds H' (f x)))
      fun z hz ↦ hdg_at (f z) hz (mfderiv I J f z (W z))
  have hcoord_f : MDifferentiableAt I 𝓘(ℝ, F)
      (fun z ↦ e_N.continuousLinearMapAt ℝ (f z) (mfderiv I J f z (W z))) x :=
    hψW_diff.congr_of_eventuallyEq (h_eq.mono fun y hy ↦ hy (W y))
  have hcd : mvfderiv I (fun z ↦ bF.coord α (e_N.continuousLinearMapAt ℝ (f z)
        (mfderiv I J f z (W z)))) x u =
      bF.coord α (mvfderiv I (fun z ↦ e_N.continuousLinearMapAt ℝ (f z)
        (mfderiv I J f z (W z))) x u) :=
    (bF.coord α).toContinuousLinearMap.mvfderiv_comp_apply hcoord_f u
  have hΓ := TauCeti.Manifold.covariantDerivative_extend_eq_christoffelMap
    (cov := leviCivitaConnection J N) bF (mfderiv I J f x u) (mfderiv I J f x (W x))
  rw [hdg_comp.mvfderiv_eq, hcd,
    hdg_at (f x) hmem_chart (mfderiv I J f x (leviCivitaConnection I M W x u)),
    hZ_const.mvfderiv_eq, mvfderiv_const, zero_apply, zero_sub,
    hdg_at (f x) hmem_chart (leviCivitaConnection J N Z (f x) (mfderiv I J f x u)),
    hΓ, sub_neg_eq_add] at hvf
  change bF.coord α (e_N.continuousLinearMapAt ℝ (f x)
      ((leviCivitaConnection J N).pullback I f s x u)) =
    bF.coord α (e_N.continuousLinearMapAt ℝ (f x)
      (mfderiv I J f x (leviCivitaConnection I M W x u) +
        mapSecondFundamentalForm I J f x u (W x)))
  rw [map_add, map_add, hvf,
    continuousLinearMapAt_pullback_tangentSpace_apply (leviCivitaConnection J N) f e_N hmem_base
      (hf.mdifferentiableAt (by norm_num)) hs_diff u, map_add]
  have hcast_self (v : TangentSpace J (f x)) : e_N.continuousLinearMapAt ℝ (f x) v = v :=
    continuousLinearMapAt_trivializationAt_self (I := J) (f x) v
  rw [hcast_self, hcast_self, show e_N.continuousLinearMapAt ℝ (f x)
      (TauCeti.Manifold.christoffelMap bF
        ((leviCivitaConnection J N).isCovariantDerivativeOn (s := e_N.baseSet)) (f x)
        (mfderiv I J f x (W x)) (mfderiv I J f x u)) =
      TauCeti.Manifold.christoffelMap bF
        ((leviCivitaConnection J N).isCovariantDerivativeOn (s := e_N.baseSet)) (f x)
        (mfderiv I J f x (W x)) (mfderiv I J f x u) from hcast_self _]; ring

end SecondFundamentalFormBridge

section TensionFieldSmoothness

variable {E H M F H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- **Smoothness of the tension field**: for a `C^∞` map `f : M → N` between finite-dimensional
`C^∞` Riemannian manifolds with boundaryless target, `tensionField I J f` is a `C^∞` section of
the pullback tangent bundle `f *ᵖ TangentSpace J`. -/
theorem contMDiff_tensionField [J.Boundaryless]
    {K : Type*} [FunLike K M N] [ContinuousMapClass K M N] (f : K) (hf : ContMDiff I J ∞ f) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun x : M ↦ TotalSpace.mk' F (E := (f : M → N) *ᵖ (TangentSpace J : N → Type _)) x
        (tensionField I J f x)) := by
  classical
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : IsManifold I (∞ + 2) M := IsManifold.of_le (n := ∞) (by norm_cast)
  have : IsManifold J (∞ + 1) N := by simpa using ‹IsManifold J ∞ N›
  have : IsManifold J (∞ + 2) N := IsManifold.of_le (n := ∞) (by norm_cast)
  have : IsContMDiffRiemannianBundle I (∞ + 1) E (fun x : M ↦ TangentSpace I x) := by
    simpa using ‹IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)›
  have : IsContMDiffRiemannianBundle J (∞ + 1) F (fun y : N ↦ TangentSpace J y) := by
    simpa using ‹IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)›
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle (∞ + 1) E (TangentSpace I : M → Type _) I :=
    ContMDiffVectorBundle.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle ∞ F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  let fc : C^∞⟮I, M; J, N⟯ := ⟨f, hf⟩
  have : ContMDiffVectorBundle ∞ F ((f : M → N) *ᵖ (TangentSpace J : N → Type _)) I :=
    ContMDiffVectorBundle.pullback F (TangentSpace J : N → Type _) I fc
  have : ContMDiffVectorBundle (∞ + 1) F ((f : M → N) *ᵖ (TangentSpace J : N → Type _)) I :=
    ContMDiffVectorBundle.of_le (n := ∞) (by simp)
  intro x₀
  let eM := trivializationAt E (TangentSpace I : M → Type _) x₀
  let eN := trivializationAt F (TangentSpace J : N → Type _) (f x₀)
  let U : Set M := eM.baseSet ∩ (eN.pullback f).baseSet
  have hU_open : IsOpen U := eM.open_baseSet.inter (eN.pullback f).open_baseSet
  have hx₀U : x₀ ∈ U := ⟨FiberBundle.mem_baseSet_trivializationAt' x₀,
    FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x₀)⟩
  let bM := Module.finBasis ℝ E
  let E_frame : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y :=
    fun i y ↦ if hy : y ∈ eM.baseSet then eM.orthonormalBasis bM ⟨y, hy⟩ i else 0
  have hE_smooth (i : Fin (Module.finrank ℝ E)) : ContMDiffOn I (I.prod 𝓘(ℝ, E)) (∞ + 1)
      (fun y ↦ TotalSpace.mk' E (E := TangentSpace I) y (E_frame i y)) U := by
    simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using
      (eM.contMDiffOn_orthonormalBasis bM i).mono inter_subset_left
  have hcovM : ContMDiffCovariantDerivativeOn E ∞ (leviCivitaConnection I M).toFun U :=
    contMDiffCovariantDerivativeOn_leviCivitaConnection (m := ∞) (k := ∞) hU_open
      (by simp) (by simp)
  have hcovN : ContMDiffCovariantDerivativeOn F ∞ (leviCivitaConnection J N).toFun eN.baseSet :=
    contMDiffCovariantDerivativeOn_leviCivitaConnection (m := ∞) (k := ∞) eN.open_baseSet
      (by simp) (by simp)
  have hcovPb := contMDiffCovariantDerivativeOn_pullback (n := ∞) le_rfl (leviCivitaConnection J N)
    f hf eN hU_open inter_subset_right hcovN
  let s₁ (i : Fin (Module.finrank ℝ E)) :
      Π y : M, ((f : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun y ↦ (leviCivitaConnection J N).pullback I f (fun z ↦ mfderiv I J f z (E_frame i z)) y
      (E_frame i y)
  let s₂ (i : Fin (Module.finrank ℝ E)) :
      Π y : M, ((f : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun y ↦ mfderiv I J f y (leviCivitaConnection I M (E_frame i) y (E_frame i y))
  have hterm (i : Fin (Module.finrank ℝ E)) : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (f : M → N) *ᵖ (TangentSpace J : N → Type _)) y
        ((s₁ i - s₂ i) y)) U := by
    have hE_inf := (hE_smooth i).of_le le_self_add
    have hdfE_N := (hf.contMDiff_tangentMap (m := ∞) (by simp)).comp_contMDiffOn hE_inf
    have hdfE_M : ContMDiffOn I (I.prod 𝓘(ℝ, F)) (∞ + 1)
        (fun y ↦ TotalSpace.mk' F (E := (f : M → N) *ᵖ (TangentSpace J : N → Type _)) y
          (mfderiv I J f y (E_frame i y))) U := by
      simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using
        CovariantDerivative.contMDiffOn_mk_pullback f hf hU_open hdfE_N
    exact ((hcovPb.contMDiff hdfE_M).clm_bundle_apply hE_inf).sub_section
      (CovariantDerivative.contMDiffOn_mk_pullback f hf hU_open
        ((hf.contMDiff_tangentMap (m := ∞) (by simp)).comp_contMDiffOn
          ((hcovM.contMDiff (hE_smooth i)).clm_bundle_apply hE_inf)))
  refine ((ContMDiffOn.sum_section (s := Finset.univ) fun i _ ↦ hterm i).contMDiffAt
    (hU_open.mem_nhds hx₀U)).congr_of_eventuallyEq ?_
  filter_upwards [hU_open.mem_nhds hx₀U] with y hy
  apply congrArg (TotalSpace.mk' F (E := (f : M → N) *ᵖ (TangentSpace J : N → Type _)) y)
  rw [tensionField_eq_sum (eM.orthonormalBasis bM ⟨y, hy.1⟩)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hEi_y : E_frame i y = eM.orthonormalBasis bM ⟨y, hy.1⟩ i := by
    simp only [E_frame, hy.1, ↓reduceDIte]
  have hEi_diff : MDiffAt (T% (E_frame i)) y :=
    ((hE_smooth i y hy).contMDiffAt (hU_open.mem_nhds hy)).mdifferentiableAt (by simp)
  rw [← hEi_y]
  exact eq_sub_of_add_eq' (pullback_leviCivitaConnection_mfderiv_eq_add_mapSecondFundamentalForm f
    (hf.contMDiffAt.of_le (by simp)) hEi_diff (E_frame i y)).symm

end TensionFieldSmoothness

/-! ### 7. Non-vacuity witnesses on `ℝ` -/

section Witnesses

/-- Concrete non-vacuity witness: pulling back the Levi-Civita connection on `ℝ` along the
squaring map `x ↦ x ^ 2` gives a `C^∞`, metric-compatible, flat pullback connection, the tension
field `τ(x ↦ x ^ 2)` is a smooth nonzero section of the pullback tangent bundle with vanishing
rough Laplacian (proper biharmonicity), and `cov.roughLaplacian` is nontrivial on
`x ↦ x ^ 2 • τ x`. -/
theorem exists_pullback_leviCivitaConnection_witness :
    ∃ f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯,
      let cov := (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).pullback 𝓘(ℝ, ℝ) f
      ContMDiffCovariantDerivative cov ∞ ∧ cov.IsMetricCompatible ∧
        (∀ x u₁ u₂ v, cov.curvatureTensor x u₁ u₂ v = 0) ∧
        ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
          (fun x : ℝ ↦ TotalSpace.mk' ℝ
            (E := (f : ℝ → ℝ) *ᵖ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)) x
            (tensionField 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f x)) ∧
        tensionField 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f 0 ≠ 0 ∧
        cov.roughLaplacian (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ)
          (tensionField 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f) 0 = 0 ∧
        cov.roughLaplacian (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ)
          (fun x : ℝ ↦ (x ^ 2 : ℝ) •
            (tensionField 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f x :
              ((f : ℝ → ℝ) *ᵖ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)) x)) 0 ≠ 0 := by
  let f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨fun x ↦ x ^ 2, (contDiff_id.pow 2).contMDiff⟩
  let cov := (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).pullback 𝓘(ℝ, ℝ) f
  let τ : Π x : ℝ, ((f : ℝ → ℝ) *ᵖ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)) x :=
    tensionField 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f
  let C (a : ℝ) : Π y : ℝ, TangentSpace 𝓘(ℝ, ℝ) y := fun _ ↦ a
  have hC (a z : ℝ) : MDiffAt (T% (C a)) z :=
    ((contMDiffAt_vectorSpace_iff_contDiffAt (n := (1 : ℕ∞ω))
      (V := fun _ : ℝ ↦ a)).2 contDiffAt_const).mdifferentiableAt one_ne_zero
  have hsq : (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ ‖x‖ ^ 2 := funext fun x ↦ by simp
  have hlap (x : ℝ) : laplaceBeltrami 𝓘(ℝ, ℝ) f x = 2 := by simp [f, hsq, laplaceBeltrami_norm_sq]
  have hτ_eq : τ = fun y ↦ C 2 (f y) := funext fun x ↦ by
    have hsc := tensionField_scalar (I := 𝓘(ℝ, ℝ)) (f := (f : ℝ → ℝ)) (x := x)
      (f.contMDiff.contMDiffAt.of_le (by simp))
    rwa [hlap x] at hsc
  have hτ_smooth : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun x ↦ TotalSpace.mk' ℝ x (τ x)) :=
    contMDiff_tensionField f f.contMDiff
  have hcov_τ (x : ℝ) : cov τ x = 0 := by
    rw [hτ_eq]; refine ContinuousLinearMap.ext fun u ↦ ?_
    rw [pullback_comp_apply (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ) f
      (f.contMDiff.mdifferentiable (by simp) x) (hC 2 (f x)) u]
    simp [C, leviCivitaConnection_const_model_space]; rfl
  have hrl_τ (x : ℝ) : cov.roughLaplacian (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ) τ x = 0 := by
    have hsec : cov.secondCovariantDerivative (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ) τ x = 0 := by
      refine ((eq_secondCovariantDerivative_iff cov (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ) hτ_smooth x
        0).2 fun Y _ u ↦ ?_).symm
      simp only [hcov_τ, zero_apply, LinearMap.zero_apply, sub_zero]
      change 0 = cov (fun y ↦ C 0 (f y)) x u
      rw [pullback_comp_apply (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ) f
        (f.contMDiff.mdifferentiable (by simp) x) (hC 0 (f x)) u]
      simp [C, leviCivitaConnection_const_model_space]; rfl
    rw [cov.roughLaplacian_eq_sum _ _ _ (stdOrthonormalBasis ℝ _), hsec]; simp
  refine ⟨f, inferInstance, (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℝ)).pullback f
      (f.contMDiff.mdifferentiable (by simp)), fun x u₁ u₂ v ↦ ?_, hτ_smooth, ?_, hrl_τ 0, ?_⟩
  · rw [curvatureTensor_pullback_apply,
      curvatureTensor_eq_zero_of_finrank_le_one (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ) (f x)
        (by change Module.finrank ℝ ℝ ≤ 1; simp)]; rfl
  · intro h0; have h2 : (2 : ℝ) = 0 := (congrFun hτ_eq 0).symm.trans h0; norm_num at h2
  · change cov.roughLaplacian (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ) ((f : ℝ → ℝ) • τ) 0 ≠ 0
    rw [cov.roughLaplacian_smul f.contMDiff hτ_smooth 0, hrl_τ 0, hcov_τ 0, hlap 0]
    intro h0; have hval : τ 0 = C 2 (f 0) := congrFun hτ_eq 0
    simp only [smul_zero, zero_apply, sub_zero, zero_sub, neg_eq_zero, hval] at h0
    have h4 : (2 : ℝ) * (2 : ℝ) = 0 := h0; norm_num at h4

end Witnesses

end TauCeti.Manifold
