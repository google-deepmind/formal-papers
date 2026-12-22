module

public import PaperLib.Geometry.GeometricFlowsMinMax.TensorLaplacian
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity

import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Bounds
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Family
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.OperatorTrace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.RicciBounds
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Trace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Variation
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Parametric Curvature Variations and the Palatini Identity

This module provides the Ricci flow predicate, `WithMetric` curvature bridges, joint smoothness of
curvature along smooth 1-parameter metric families, and the Palatini identity (extended by
`CurvatureEvolution.lean` with Lichnerowicz's Ricci variation, general & 3D Ricci flow evolution
PDEs, and scalar curvature preservation):

1. **Smooth Ricci flow predicate** (`IsSmoothRicciFlowOn`) and `WithMetric` curvature bridges,
   together with `metricScalarCurvature` and its basis-free trace formula
   `metricScalarCurvature_eq_trace`.
2. **Joint smoothness of curvature**: `contMDiffOn_metricScalarCurvature_family`.
3. **Connection variation & Palatini identity**: `connVariation`,
   `two_mul_inner_deriv_connVariation`, `hasDerivAt_leviCivitaConnection_apply_family`, and
   `hasDerivAt_curvatureTensor_family`.
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace TauCeti.Manifold

/-! ### 1. Smooth Ricci Flow Predicate and `WithMetric` Curvature Bridges -/

section SmoothRicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem t2Space_withMetric
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    T2Space (WithMetric g) :=
  (WithMetric.homeomorph g).symm.t2Space

omit [T2Space M] in
/-- Smoothness of the Levi-Civita connection constructed from `g.toNondegenerateMetric`. -/
theorem contMDiffCovariantDerivative_toNondegenerateMetric
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    ContMDiffCovariantDerivative g.toNondegenerateMetric.leviCivitaConnection ∞ :=
  g.toNondegenerateMetric.isLeviCivitaConnection_leviCivitaConnection
    |>.contMDiffCovariantDerivative le_rfl

/-- A smooth 1-parameter family of Riemannian metrics `g` solves Hamilton's **Ricci flow PDE**
`∂_t g(t) = -2 Ric_{g(t)}` on `s : Set ℝ` if `(t, x) ↦ g(t)_x` is jointly `C^∞` on
`s ×ˢ univ` and `τ ↦ g(τ)_x(v, w)` has derivative `-2 Ric_{g(t)}(v, w)` at every `t ∈ s`. -/
structure IsSmoothRicciFlowOn
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (s : Set ℝ) : Prop where
  /-- Joint smoothness of `(t, x) ↦ g(t)_x` into the tangent bilinear-form bundle. -/
  smooth : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
      q.2 ((g q.1).inner q.2))
    (s ×ˢ Set.univ)
  /-- Pointwise Ricci flow PDE `∂_t g(t) = -2 Ric_{g(t)}` on `s`. -/
  flow : ∀ t ∈ s, ∀ (x : M) (v w : TangentSpace I x),
    let _ : T2Space (WithMetric (g t)) := (WithMetric.homeomorph (g t)).symm.t2Space
    HasDerivAt (fun τ ↦ (g τ).inner x v w)
      (-2 * (leviCivitaConnection I (WithMetric (g t))).ricciTensor
        (WithMetric.toWithMetric (g t) x)
        (mfderiv I I (WithMetric.toWithMetric (g t)) x v)
        (mfderiv I I (WithMetric.toWithMetric (g t)) x w)) t

/-- Restricting a smooth Ricci flow to a smaller time subset preserves `IsSmoothRicciFlowOn`. -/
theorem IsSmoothRicciFlowOn.mono
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {s s' : Set ℝ} (hg : IsSmoothRicciFlowOn g s) (hss' : s' ⊆ s) :
    IsSmoothRicciFlowOn g s' where
  smooth := hg.smooth.mono (Set.prod_mono hss' Subset.rfl)
  flow t ht := hg.flow t (hss' ht)

/-- On an open set `U`, a smooth Ricci flow is jointly `C^∞` at every `(t, x)` (`t ∈ U`). -/
theorem IsSmoothRicciFlowOn.contMDiffAt
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} {U : Set ℝ}
    (hg : IsSmoothRicciFlowOn g U) (hU : IsOpen U) {t : ℝ} (ht : t ∈ U) (x : M) :
    ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2))
      (t, x) :=
  hg.smooth.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)

/-- Two smooth connections agreeing on all smooth vector fields have the same curvature tensor. -/
private theorem curvatureTensor_eq_of_eq_on_contMDiff
    {cov₁ cov₂ : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov₁ ∞] [ContMDiffCovariantDerivative cov₂ ∞]
    (heq : ∀ (Y : Π x : M, TangentSpace I x), CMDiff ∞ (T% Y) →
      ∀ x v, cov₁ Y x v = cov₂ Y x v)
    (x : M) (u v w : TangentSpace I x) :
    cov₁.curvatureTensor x u v w = cov₂.curvatureTensor x u v w := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  rw [curvatureTensor_apply cov₁ x hX hY hZ, curvatureTensor_apply cov₂ x hX hY hZ,
    curvatureOperator_apply, curvatureOperator_apply]
  have hYZ : (fun y ↦ cov₁ Z y (Y y)) = fun y ↦ cov₂ Z y (Y y) :=
    funext fun y ↦ heq Z hZ y (Y y)
  have hXZ : (fun y ↦ cov₁ Z y (X y)) = fun y ↦ cov₂ Z y (X y) :=
    funext fun y ↦ heq Z hZ y (X y)
  rw [hYZ, hXZ, heq _ (cov₂.contMDiff_apply hY hZ),
    heq _ (cov₂.contMDiff_apply hX hZ), heq Z hZ]

/-- The Levi-Civita connection constructed from `g.toNondegenerateMetric` has the same curvature
tensor as `leviCivitaConnection I M` when `g` matches the installed `RiemannianBundle`. -/
theorem curvatureTensor_toNondegenerateMetric_eq_leviCivita
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : ∀ x (v w : TangentSpace I x), g.inner x v w = inner ℝ v w)
    (x : M) (u v w : TangentSpace I x) :
    let _ : ContMDiffCovariantDerivative g.toNondegenerateMetric.leviCivitaConnection ∞ :=
      contMDiffCovariantDerivative_toNondegenerateMetric g
    g.toNondegenerateMetric.leviCivitaConnection.curvatureTensor x u v w =
      (leviCivitaConnection I M).curvatureTensor x u v w := by
  dsimp only
  let _ : ContMDiffCovariantDerivative g.toNondegenerateMetric.leviCivitaConnection ∞ :=
    contMDiffCovariantDerivative_toNondegenerateMetric g
  exact curvatureTensor_eq_of_eq_on_contMDiff
    (fun Y hY y v' ↦ g.toNondegenerateMetric.leviCivitaConnection_apply_eq_of_apply_eq_inner
      (fun z a b ↦ (g.toNondegenerateMetric_apply z a b).trans (hg z a b))
      (hY.mdifferentiableAt (by simp)) v') x u v w

/-- The Ricci tensor of `g.toNondegenerateMetric.leviCivitaConnection` agrees with that of
`leviCivitaConnection I M` when `g` matches the installed `RiemannianBundle`. -/
theorem ricciTensor_toNondegenerateMetric_eq_leviCivita
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : ∀ x (v w : TangentSpace I x), g.inner x v w = inner ℝ v w)
    (x : M) (v w : TangentSpace I x) :
    let _ : ContMDiffCovariantDerivative g.toNondegenerateMetric.leviCivitaConnection ∞ :=
      contMDiffCovariantDerivative_toNondegenerateMetric g
    g.toNondegenerateMetric.leviCivitaConnection.ricciTensor x v w =
      (leviCivitaConnection I M).ricciTensor x v w := by
  dsimp only
  let _ : ContMDiffCovariantDerivative g.toNondegenerateMetric.leviCivitaConnection ∞ :=
    contMDiffCovariantDerivative_toNondegenerateMetric g
  simp only [ricciTensor_apply]
  congr 1
  ext u
  simpa only [LinearMap.flip_apply] using
    curvatureTensor_toNondegenerateMetric_eq_leviCivita g hg x u v w

/-- The Ricci tensor on `WithMetric g` agrees with that of
`g.toNondegenerateMetric.leviCivitaConnection` on `M`. -/
theorem ricciTensor_toNondegenerateMetric_eq_withMetric
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) (v w : TangentSpace I x) :
    let _ : ContMDiffCovariantDerivative g.toNondegenerateMetric.leviCivitaConnection ∞ :=
      contMDiffCovariantDerivative_toNondegenerateMetric g
    let _ : T2Space (WithMetric g) := (WithMetric.homeomorph g).symm.t2Space
    g.toNondegenerateMetric.leviCivitaConnection.ricciTensor x v w =
      (leviCivitaConnection I (WithMetric g)).ricciTensor
        (WithMetric.toWithMetric g x)
        (mfderiv I I (WithMetric.toWithMetric g) x v)
        (mfderiv I I (WithMetric.toWithMetric g) x w) := by
  dsimp only
  let _ : ContMDiffCovariantDerivative g.toNondegenerateMetric.leviCivitaConnection ∞ :=
    contMDiffCovariantDerivative_toNondegenerateMetric g
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let _ : T2Space (WithMetric g) := t2Space_withMetric g
  rw [ricciTensor_toNondegenerateMetric_eq_leviCivita g (fun _ _ _ ↦ rfl)]
  have hisom : IsLocalRiemannianIsometry I I (WithMetric.ofWithMetric : WithMetric g → M) :=
    ⟨WithMetric.contMDiff_ofWithMetric, fun y ↦
      ⟨ContinuousLinearEquiv.refl ℝ _, by rw [WithMetric.mfderiv_ofWithMetric]; rfl⟩,
      fun y u₁ u₂ ↦ by rw [WithMetric.inner_def]; rfl⟩
  have h := hisom.ricciTensor_mfderiv (WithMetric.toWithMetric g x)
    (mfderiv I I (WithMetric.toWithMetric g) x v)
    (mfderiv I I (WithMetric.toWithMetric g) x w)
  have hv := WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric (g := g) x v
  have hw := WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric (g := g) x w
  change (leviCivitaConnection I M).ricciTensor x
      (mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g x)
        (mfderiv I I (WithMetric.toWithMetric g) x v))
      (mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g x)
        (mfderiv I I (WithMetric.toWithMetric g) x w)) = _ at h
  rwa [hv, hw] at h

/-- Scalar curvature of a Riemannian metric `g` at `x : M`, defined intrinsically on `M` by
installing `g.toRiemannianMetric` on `M`. -/
def metricScalarCurvature
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) : ℝ :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  (leviCivitaConnection I M).scalarCurvature x

/-- Helper: express `metricScalarCurvature g x` as a sum over any `g`-orthonormal basis. -/
private theorem metricScalarCurvature_eq_sum_of_orthonormal {ι : Type*} [Fintype ι]
    [DecidableEq ι]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) (b : ι → TangentSpace I x)
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hspan : ⊤ ≤ Submodule.span ℝ (Set.range b)) :
    let _ : ContMDiffCovariantDerivative g.toNondegenerateMetric.leviCivitaConnection ∞ :=
      contMDiffCovariantDerivative_toNondegenerateMetric g
    metricScalarCurvature g x =
      ∑ i, g.toNondegenerateMetric.leviCivitaConnection.ricciTensor x (b i) (b i) := by
  dsimp only
  let _ : ContMDiffCovariantDerivative g.toNondegenerateMetric.leviCivitaConnection ∞ :=
    contMDiffCovariantDerivative_toNondegenerateMetric g
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let bg : OrthonormalBasis ι ℝ (TangentSpace I x) :=
    OrthonormalBasis.mk (orthonormal_iff_ite.mpr hb) hspan
  rw [metricScalarCurvature, (leviCivitaConnection I M).scalarCurvature_eq_sum x bg]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbi : bg i = b i := by simp [bg, OrthonormalBasis.coe_mk]
  rw [hbi]
  exact (ricciTensor_toNondegenerateMetric_eq_leviCivita g (fun _ _ _ ↦ rfl) x (b i) (b i)).symm

/-- `metricScalarCurvature g x` equals `(leviCivitaConnection I M).scalarCurvature x` when `g`
matches the installed `RiemannianBundle`. -/
theorem metricScalarCurvature_eq_scalarCurvature
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : ∀ y (v w : TangentSpace I y), g.inner y v w = inner ℝ v w) (x : M) :
    metricScalarCurvature g x = (leviCivitaConnection I M).scalarCurvature x := by
  let _ := contMDiffCovariantDerivative_toNondegenerateMetric g
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [metricScalarCurvature_eq_sum_of_orthonormal g x (fun i ↦ b i)
      (fun i j ↦ by rw [hg]; exact orthonormal_iff_ite.mp b.orthonormal i j) b.toBasis.span_eq.ge,
    (leviCivitaConnection I M).scalarCurvature_eq_sum x b]
  exact Finset.sum_congr rfl fun i _ ↦ ricciTensor_toNondegenerateMetric_eq_leviCivita g hg x _ _

/-- Intrinsic formula for `metricScalarCurvature g x` as the linear trace of
`g_x⁻¹ ∘L Ric_g(x)`, independent of any choice of orthonormal basis for `g`. -/
theorem metricScalarCurvature_eq_trace
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    let _ : ContMDiffCovariantDerivative g.toNondegenerateMetric.leviCivitaConnection ∞ :=
      contMDiffCovariantDerivative_toNondegenerateMetric g
    let G := (g.toNondegenerateMetric x).inverse
    let R := (g.toNondegenerateMetric.leviCivitaConnection.ricciTensor x).toContinuousBilinearMap
    metricScalarCurvature g x = LinearMap.trace ℝ (TangentSpace I x) (G.comp R).toLinearMap := by
  dsimp only
  let _ : ContMDiffCovariantDerivative g.toNondegenerateMetric.leviCivitaConnection ∞ :=
    contMDiffCovariantDerivative_toNondegenerateMetric g
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [metricScalarCurvature_eq_scalarCurvature g (fun _ _ _ ↦ rfl) x,
    (leviCivitaConnection I M).scalarCurvature_eq_sum x b,
    LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← ricciTensor_toNondegenerateMetric_eq_leviCivita g (fun _ _ _ ↦ rfl)]
  have hinv := (g.toNondegenerateMetric.isStrong.isInvertible x).self_apply_inverse
    ((g.toNondegenerateMetric.leviCivitaConnection.ricciTensor x).toContinuousBilinearMap (b i))
  have happ := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (b i)) hinv
  change (g.toNondegenerateMetric.leviCivitaConnection.ricciTensor x) (b i) (b i) =
    g.inner x (b i) (((g.toNondegenerateMetric x).inverse)
      ((g.toNondegenerateMetric.leviCivitaConnection.ricciTensor x).toContinuousBilinearMap (b i)))
  rw [← g.toNondegenerateMetric_apply, g.toNondegenerateMetric.apply_comm]
  exact happ.symm

/-- Along a smooth Ricci flow, the derivative of `τ ↦ g(τ)_x(v, w)` at `t` equals
`-2 Ric_{g(t)}(v, w)` computed directly on `M` with `g t` installed as the metric. -/
theorem IsSmoothRicciFlowOn.hasDerivAt_inner
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} {s : Set ℝ}
    (hg : IsSmoothRicciFlowOn g s) {t : ℝ} (ht : t ∈ s)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    (x : M) (v w : TangentSpace I x) :
    HasDerivAt (fun τ ↦ (g τ).inner x v w)
      (-2 * (leviCivitaConnection I M).ricciTensor x v w) t := by
  have hflow := hg.flow t ht x v w
  have heq := (ricciTensor_toNondegenerateMetric_eq_withMetric (g t) x v w).symm.trans
    (ricciTensor_toNondegenerateMetric_eq_leviCivita (g t) hgt x v w)
  simpa only [heq] using hflow

end SmoothRicciFlow

/-! ### 2. Parametric Connection Differentiation & Joint Smoothness of Curvature -/

section ParametricVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

omit [T2Space M] [FiniteDimensional ℝ E] in
private theorem toNondegenerateMetric_eq_inner
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (y : M) :
    g.toNondegenerateMetric y = g.inner y := by
  ext v w; exact g.toNondegenerateMetric_apply y v w

/-- Smooth local frame on `V' ⊆ e.baseSet` agreeing with `e.localFrame b`. -/
private theorem exists_smooth_localFrame_eq_trivialization (x : M) :
    let e := trivializationAt E (TangentSpace I) x
    let b := finBasis ℝ E
    ∃ (V' : Set M) (_ : IsOpen V') (_ : x ∈ V') (_ : V' ⊆ e.baseSet)
      (s : Fin (finrank ℝ E) → Π y : M, TangentSpace I y)
      (_ : ∀ i, CMDiff ∞ (T% (s i))) (_ : IsLocalFrameOn I E ∞ s V'),
      ∀ y ∈ V', ∀ i, s i y = e.localFrame b i y := by
  let e := trivializationAt E (TangentSpace I) x
  let b := finBasis ℝ E
  obtain ⟨s, hs_smooth, hs_eq⟩ :=
    e.exists_contMDiff_eventuallyEq_localFrame (I := I) (n := ∞) b le_rfl
      (mem_baseSet_trivializationAt _ _ x)
  obtain ⟨V, hVs, hV_open, hxV⟩ := eventually_nhds_iff.mp hs_eq
  let V' := V ∩ e.baseSet
  have hframe : IsLocalFrameOn I E ∞ s V' := by
    refine ⟨fun {y} hy ↦ ?_, fun {y} hy ↦ ?_, fun i ↦ (hs_smooth i).contMDiffOn⟩
    · have heq : (fun i ↦ s i y) = fun i ↦ e.basisAt b hy.2 i := by
        funext i; rw [hVs y hy.1 i, e.localFrame_apply_of_mem_baseSet b hy.2]
      rw [heq]; exact (e.basisAt b hy.2).linearIndependent
    · have heq : (fun i ↦ s i y) = fun i ↦ e.basisAt b hy.2 i := by
        funext i; rw [hVs y hy.1 i, e.localFrame_apply_of_mem_baseSet b hy.2]
      rw [heq]; exact (e.basisAt b hy.2).span_eq.ge
  exact ⟨V', hV_open.inter e.open_baseSet, ⟨hxV, mem_baseSet_trivializationAt _ _ x⟩,
    inter_subset_right, s, hs_smooth, hframe, fun y hy i ↦ hVs y hy.1 i⟩

omit [T2Space M] in
private theorem basisAt_repr_eq_coord {x y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) x).baseSet)
    (i : Fin (finrank ℝ E)) (v : TangentSpace I y) :
    let e := trivializationAt E (TangentSpace I) x
    let b := finBasis ℝ E
    (e.basisAt b hy).repr v i = (b.coord i).toContinuousLinearMap (e ⟨y, v⟩).2 := by
  let e := trivializationAt E (TangentSpace I) x
  let b := finBasis ℝ E
  change ((b.map (e.linearEquivAt ℝ y hy).symm).repr v) i = b.repr (e ⟨y, v⟩).2 i
  rw [Basis.map_repr, LinearEquiv.symm_symm, LinearEquiv.trans_apply]
  rfl

omit [T2Space M] [FiniteDimensional ℝ E] in
private theorem contMDiffAt_add_prod_section {t : ℝ} {x : M}
    {σ₁ σ₂ : Π q : ℝ × M, TangentSpace I q.2}
    (h₁ : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q ↦ TotalSpace.mk' E q.2 (σ₁ q)) (t, x))
    (h₂ : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q ↦ TotalSpace.mk' E q.2 (σ₂ q)) (t, x)) :
    ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q ↦ TotalSpace.mk' E q.2 (σ₁ q + σ₂ q)) (t, x) := by
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt _ _ x
  rw [e.contMDiffAt_iff (IB := I) (n := ∞) (e.mem_source.mpr hx)] at h₁ h₂ ⊢
  refine ⟨contMDiffAt_snd, (h₁.2.add h₂.2).congr_of_eventuallyEq ?_⟩
  filter_upwards [(isOpen_univ.prod e.open_baseSet).mem_nhds ⟨mem_univ t, hx⟩] with q hq
  exact (e.linear ℝ hq.2).map_add (σ₁ q) (σ₂ q)

omit [T2Space M] [FiniteDimensional ℝ E] in
private theorem contMDiffAt_smul_prod_section {t : ℝ} {x : M}
    {f : ℝ × M → ℝ} {σ : Π q : ℝ × M, TangentSpace I q.2}
    (hf : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ f (t, x))
    (hσ : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q ↦ TotalSpace.mk' E q.2 (σ q)) (t, x)) :
    ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q ↦ TotalSpace.mk' E q.2 (f q • σ q)) (t, x) := by
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt _ _ x
  rw [e.contMDiffAt_iff (IB := I) (n := ∞) (e.mem_source.mpr hx)] at hσ ⊢
  refine ⟨contMDiffAt_snd, (hf.smul hσ.2).congr_of_eventuallyEq ?_⟩
  filter_upwards [(isOpen_univ.prod e.open_baseSet).mem_nhds ⟨mem_univ t, hx⟩] with q hq
  exact (e.linear ℝ hq.2).map_smul (f q) (σ q)

omit [T2Space M] [FiniteDimensional ℝ E] in
private theorem contMDiffAt_sub_prod_section {t : ℝ} {x : M}
    {σ₁ σ₂ : Π q : ℝ × M, TangentSpace I q.2}
    (h₁ : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q ↦ TotalSpace.mk' E q.2 (σ₁ q)) (t, x))
    (h₂ : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q ↦ TotalSpace.mk' E q.2 (σ₂ q)) (t, x)) :
    ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q ↦ TotalSpace.mk' E q.2 (σ₁ q - σ₂ q)) (t, x) := by
  simpa only [neg_one_smul, ← sub_eq_add_neg] using contMDiffAt_add_prod_section h₁
    (contMDiffAt_smul_prod_section (f := fun _ ↦ (-1 : ℝ)) contMDiffAt_const h₂)

omit [T2Space M] [FiniteDimensional ℝ E] in
private theorem contMDiffAt_finset_sum_prod_section {ι : Type*} (s : Finset ι) {t : ℝ} {x : M}
    {σ : ι → Π q : ℝ × M, TangentSpace I q.2}
    (hσ : ∀ i ∈ s, ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q ↦ TotalSpace.mk' E q.2 (σ i q)) (t, x)) :
    ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q ↦ TotalSpace.mk' E q.2 (∑ i ∈ s, σ i q)) (t, x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let e := trivializationAt E (TangentSpace I) x
    have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt _ _ x
    rw [e.contMDiffAt_iff (IB := I) (n := ∞) (e.mem_source.mpr hx)]
    refine ⟨contMDiffAt_snd, (contMDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_⟩
    filter_upwards [(isOpen_univ.prod e.open_baseSet).mem_nhds ⟨mem_univ t, hx⟩] with q hq
    simp only [Finset.sum_empty]
    exact map_zero (e.linearEquivAt ℝ q.2 hq.2)
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using contMDiffAt_add_prod_section (σ₁ := σ i)
      (σ₂ := fun q ↦ ∑ j ∈ s, σ j q) (hσ i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hσ j (Finset.mem_insert_of_mem hj))

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The partial spatial differential `(r, y) ↦ d(f r)_y (X y)` of a jointly `C^∞` family
`f : ℝ × M → ℝ` along a smooth vector field `X` is jointly `C^∞` at `(t, x)`. -/
private theorem contMDiffAt_mvfderiv_snd_family
    {f : ℝ × M → ℝ} {X : Π y : M, TangentSpace I y} {t : ℝ} {x : M}
    (hf : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ f (t, x)) (hX : CMDiff ∞ (T% X)) :
    ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M ↦ mvfderiv I (fun y ↦ f (q.1, y)) q.2 (X q.2)) (t, x) := by
  let sec : ℝ × M → TangentBundle (𝓘(ℝ).prod I) (ℝ × M) :=
    fun q ↦ TotalSpace.mk' (ℝ × E) q ((0 : ℝ), X q.2)
  have hsec : ContMDiffAt (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞ sec (t, x) := by
    have h0 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ).tangent ∞
        (fun r : ℝ ↦ TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ)) r (0 : ℝ)) t :=
      contMDiff_zeroSection (𝕜 := ℝ) (F := ℝ) (E := TangentSpace 𝓘(ℝ)) (n := ∞) t
    have hsym := contMDiff_equivTangentBundleProd_symm
      (I := 𝓘(ℝ)) (M := ℝ) (I' := I) (M' := M) (n := ∞) (⟨t, (0 : ℝ)⟩, ⟨x, X x⟩)
    exact hsym.comp (t, x)
      ((h0.comp (t, x) contMDiffAt_fst).prodMk ((hX x).comp (t, x) contMDiffAt_snd))
  have hmv := (hf.contMDiffAt_mvfderiv_apply (m := ∞) (by simp)).comp (t, x) hsec
  have hf_nhds := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp (hf.of_le (by simp))
  refine hmv.congr_of_eventuallyEq ?_
  filter_upwards [hf_nhds] with q hfq
  have hcomp := mfderiv_comp q.2 (hfq.mdifferentiableAt one_ne_zero)
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have happ := congrArg (fun L : TangentSpace I q.2 →L[ℝ] ℝ ↦ L (X q.2)) hcomp
  have hpair :
      mfderiv I (𝓘(ℝ).prod I) (fun y : M ↦ (q.1, y)) q.2 (X q.2) = ((0 : ℝ), X q.2) := by
    have h12 : mfderiv I (𝓘(ℝ).prod I) (fun y : M ↦ (q.1, y)) q.2 =
        (0 : TangentSpace I q.2 →L[ℝ] TangentSpace 𝓘(ℝ) q.1).prod
          (ContinuousLinearMap.id ℝ (TangentSpace I q.2)) :=
      ((hasMFDerivAt_const (I := I) q.1 q.2).prodMk (hasMFDerivAt_id q.2)).mfderiv
    rw [h12]; rfl
  change mfderiv I 𝓘(ℝ) (fun y ↦ f (q.1, y)) q.2 (X q.2) =
    mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) f q
      ((mfderiv I (𝓘(ℝ).prod I) (fun y ↦ (q.1, y)) q.2) (X q.2)) at happ
  rw [hpair] at happ
  have hm1 := mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply
    (I := I) (f := fun y ↦ f (q.1, y)) (x := q.2) (v := X q.2)
  have hm2 := mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply
    (I := 𝓘(ℝ).prod I) (f := f) (x := q) (v := ((0 : ℝ), X q.2))
  change mvfderiv I (fun y ↦ f (q.1, y)) q.2 (X q.2) =
    mvfderiv (𝓘(ℝ).prod I) f q ((0 : ℝ), X q.2)
  exact hm1.trans ((congrArg (NormedSpace.fromTangentSpace (f q)) happ).trans hm2.symm)

omit [T2Space M] in
/-- Local frame coefficients of a jointly `C^∞` section family are jointly `C^∞` at `(t, x)`. -/
private theorem contMDiffAt_frame_coeff_family {t : ℝ} {x : M} {V' : Set M} (hV'_open : IsOpen V')
    (hxV' : x ∈ V') (hsub : V' ⊆ (trivializationAt E (TangentSpace I) x).baseSet)
    {s : Fin (finrank ℝ E) → Π y : M, TangentSpace I y} (hframe : IsLocalFrameOn I E ∞ s V')
    (hVs : ∀ y ∈ V', ∀ i,
      s i y = (trivializationAt E (TangentSpace I) x).localFrame (finBasis ℝ E) i y)
    {W : ℝ → Π y : M, TangentSpace I y}
    (hW : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' E q.2 (W q.1 q.2)) (t, x)) (i : Fin (finrank ℝ E)) :
    ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M ↦ hframe.coeff i q.2 (W q.1 q.2)) (t, x) := by
  let e := trivializationAt E (TangentSpace I) x
  let b := finBasis ℝ E
  have hWcoord : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, E) ∞
      (fun q : ℝ × M ↦ (e ⟨q.2, W q.1 q.2⟩).2) (t, x) :=
    ((e.contMDiffAt_iff (IB := I) (n := ∞)
      (e.mem_source.mpr (mem_baseSet_trivializationAt _ _ x))).mp hW).2
  refine ((b.coord i).toContinuousLinearMap.contMDiff.contMDiffAt.comp (t, x) hWcoord
    |>.congr_of_eventuallyEq ?_)
  filter_upwards [(isOpen_univ.prod hV'_open).mem_nhds ⟨mem_univ t, hxV'⟩] with q hq
  have hbasis_eq : hframe.toBasisAt hq.2 = e.basisAt b (hsub hq.2) := by
    ext j; rw [IsLocalFrameOn.toBasisAt_coe, hVs q.2 hq.2 j,
      e.localFrame_apply_of_mem_baseSet b (hsub hq.2)]
  simp only [IsLocalFrameOn.coeff, hq.2, ↓reduceDIte, hbasis_eq]
  exact basisAt_repr_eq_coord (hsub hq.2) i (W q.1 q.2)

omit [T2Space M] in
/-- For a jointly `C^∞` metric family on `U ×ˢ univ` (`IsOpen U`), the Levi-Civita connection
applied to any smooth vector field is jointly `C^∞` at `(t, x)`. -/
private theorem contMDiffAt_leviCivitaConnection_family
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2))
      (U ×ˢ Set.univ))
    {Y : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y))
    {t : ℝ} (ht : t ∈ U) (x : M) :
    ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
        q.2 ((g q.1).toNondegenerateMetric.leviCivitaConnection Y q.2))
      (t, x) := by
  classical
  let P : TopologicalSpace.Opens ℝ := ⟨U, hU⟩
  let gP : P → ContMDiffNondegenerateMetric (I := I) (M := M) :=
    fun p ↦ (g p.val).toNondegenerateMetric
  have hval : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (Subtype.val : P → ℝ) := contMDiff_subtypeVal
  have hgP : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ))
      (∞ + 1)
      (fun q : P × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 (gP q.1 q.2))
      (Set.univ ×ˢ Set.univ) := by
    have hcomp := hg.comp ((hval.prodMap contMDiff_id).contMDiffOn (s := Set.univ ×ˢ Set.univ))
      (fun q _ ↦ ⟨q.1.property, mem_univ q.2⟩)
    refine hcomp.congr fun q _ ↦ ?_
    exact congrArg (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) q.2)
      (toNondegenerateMetric_eq_inner (g q.1.val) q.2)
  have hcovP := contMDiffOn_covariantDerivative_of_isLeviCivitaConnection
    (g := gP) (cov := fun p ↦ (gP p).leviCivitaConnection)
    (fun p ↦ (gP p).isLeviCivitaConnection_leviCivitaConnection) (n := ∞) le_rfl isOpen_univ
    hgP (by simpa using hY.contMDiffOn)
  have hcovAt : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
        q.2 ((gP q.1).leviCivitaConnection Y q.2))
      (⟨t, ht⟩, x) :=
    hcovP.contMDiffAt (by simp)
  let ι : ℝ → P := fun r ↦ if hr : r ∈ U then ⟨r, hr⟩ else ⟨t, ht⟩
  have hι : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ ι t := by
    rw [← contMDiffWithinAt_univ, ← ContMDiffWithinAt.subtypeVal_comp_iff]
    refine contMDiffWithinAt_id.congr_of_eventuallyEq ?_ (by simp [ι, ht])
    filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds ht)] with r hr
    simp [ι, hr]
  have hcomp := hcovAt.comp_of_eq (hι.prodMap (contMDiffAt_id (x := x))) (by simp [ι, ht])
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [(hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩] with q hq
  simp [ι, hq.1, gP]

omit [T2Space M] in
/-- Joint `C^∞` smoothness of `(r, y) ↦ ∇^r_X Y(y)` at `(t, x)` for smooth `X, Y`. -/
private theorem contMDiffAt_leviCivitaConnection_apply_family
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2))
      (U ×ˢ Set.univ))
    {X Y : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    {t : ℝ} (ht : t ∈ U) (x : M) :
    ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' E q.2
        ((g q.1).toNondegenerateMetric.leviCivitaConnection Y q.2 (X q.2)))
      (t, x) :=
  (contMDiffAt_leviCivitaConnection_family hU hg hY ht x).clm_bundle_apply
    ((hX x).comp (t, x) contMDiffAt_snd)

/-- Joint `C^∞` smoothness of `(r, y) ↦ ∇^r_{X y} (W r) y` when `W` is jointly `C^∞`. -/
private theorem contMDiffAt_leviCivitaConnection_apply_family_section
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2))
      (U ×ˢ Set.univ))
    {X : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X))
    {W : ℝ → Π y : M, TangentSpace I y} {t : ℝ} {x : M}
    (hW : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' E q.2 (W q.1 q.2)) (t, x))
    (ht : t ∈ U) :
    ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' E q.2
        ((g q.1).toNondegenerateMetric.leviCivitaConnection (W q.1) q.2 (X q.2)))
      (t, x) := by
  obtain ⟨V', hV'_open, hxV', hsub, s, hs_smooth, hframe, hVs⟩ :=
    exists_smooth_localFrame_eq_trivialization (I := I) x
  have hf_smooth := fun i ↦ contMDiffAt_frame_coeff_family hV'_open hxV' hsub hframe hVs hW i
  have hsum : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' E q.2
        (∑ i, (hframe.coeff i q.2 (W q.1 q.2) •
            (g q.1).toNondegenerateMetric.leviCivitaConnection (s i) q.2 (X q.2) +
          mvfderiv I (fun y ↦ hframe.coeff i y (W q.1 y)) q.2 (X q.2) • s i q.2)))
      (t, x) :=
    contMDiffAt_finset_sum_prod_section Finset.univ
      (σ := fun i q ↦ hframe.coeff i q.2 (W q.1 q.2) •
          (g q.1).toNondegenerateMetric.leviCivitaConnection (s i) q.2 (X q.2) +
        mvfderiv I (fun z ↦ hframe.coeff i z (W q.1 z)) q.2 (X q.2) • s i q.2) fun i _ ↦
      contMDiffAt_add_prod_section
        (contMDiffAt_smul_prod_section (hf_smooth i)
          (contMDiffAt_leviCivitaConnection_apply_family hU hg hX (hs_smooth i) ht x))
        (contMDiffAt_smul_prod_section (contMDiffAt_mvfderiv_snd_family (hf_smooth i) hX)
          ((hs_smooth i x).comp (t, x) contMDiffAt_snd))
  refine hsum.congr_of_eventuallyEq ?_
  have hall_f : ∀ᶠ q in 𝓝 (t, x), ∀ i,
      ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1
        (fun p : ℝ × M ↦ hframe.coeff i p.2 (W p.1 p.2)) q :=
    Filter.eventually_all.mpr fun i ↦
      (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp ((hf_smooth i).of_le (by simp))
  filter_upwards [(isOpen_univ.prod hV'_open).mem_nhds ⟨mem_univ t, hxV'⟩, hall_f] with q hq hfq
  congr 1
  have hcov_eq := hframe.covariantDerivative_eq_sum (by simp) (hV'_open.mem_nhds hq.2)
    ((g q.1).toNondegenerateMetric.leviCivitaConnection.isCovariantDerivativeOn (s := V'))
    (σ := W q.1) fun i ↦
      ((hfq i).comp q.2 (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt one_ne_zero
  simpa only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply] using
      congrArg (fun L : TangentSpace I q.2 →L[ℝ] TangentSpace I q.2 ↦ L (X q.2)) hcov_eq

/-- Joint `C^∞` smoothness of `(r, y) ↦ Ric_{g r}(X y, Y y)` on `U ×ˢ univ` (`IsOpen U`). -/
private theorem contMDiffAt_ricciTensor_apply_family
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2))
      (U ×ˢ Set.univ))
    {X Y : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    {t : ℝ} (ht : t ∈ U) (x : M) :
    ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M ↦
        let _ := contMDiffCovariantDerivative_toNondegenerateMetric (g q.1)
        (g q.1).toNondegenerateMetric.leviCivitaConnection.ricciTensor q.2 (X q.2) (Y q.2))
      (t, x) := by
  let e := trivializationAt E (TangentSpace I) x
  let b := finBasis ℝ E
  obtain ⟨V', hV'_open, hxV', hsub, s, hs_smooth, _, hVs⟩ :=
    exists_smooth_localFrame_eq_trivialization (I := I) x
  have hcurv (i : Fin (finrank ℝ E)) :
      ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × M ↦ TotalSpace.mk' E q.2
          (let _ := contMDiffCovariantDerivative_toNondegenerateMetric (g q.1)
          (g q.1).toNondegenerateMetric.leviCivitaConnection.curvatureTensor
            q.2 (s i q.2) (X q.2) (Y q.2)))
        (t, x) := by
    have h1 := contMDiffAt_leviCivitaConnection_apply_family_section hU hg (hs_smooth i)
      (W := fun r y ↦ (g r).toNondegenerateMetric.leviCivitaConnection Y y (X y))
      (contMDiffAt_leviCivitaConnection_apply_family hU hg hX hY ht x) ht
    have h2 := contMDiffAt_leviCivitaConnection_apply_family_section hU hg hX
      (W := fun r y ↦ (g r).toNondegenerateMetric.leviCivitaConnection Y y (s i y))
      (contMDiffAt_leviCivitaConnection_apply_family hU hg (hs_smooth i) hY ht x) ht
    have hbr : CMDiff ∞ (T% (VectorField.mlieBracket I (s i) X)) :=
      VectorField.contMDiff_mlieBracket (hs_smooth i) hX
    have h3 := contMDiffAt_leviCivitaConnection_apply_family hU hg hbr hY ht x
    have h12 := contMDiffAt_sub_prod_section h1 h2
    refine (contMDiffAt_sub_prod_section h12 h3).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ ?_)
    dsimp only
    congr 1
    let _ := contMDiffCovariantDerivative_toNondegenerateMetric (g q.1)
    rw [curvatureTensor_apply _ q.2 (hs_smooth i) hX hY, curvatureOperator_apply]
  have hsum : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M ↦ ∑ i,
        (b.coord i).toContinuousLinearMap
          (e ⟨q.2, (let _ := contMDiffCovariantDerivative_toNondegenerateMetric (g q.1)
            (g q.1).toNondegenerateMetric.leviCivitaConnection.curvatureTensor
              q.2 (s i q.2) (X q.2) (Y q.2))⟩).2)
      (t, x) := by
    refine contMDiffAt_finsetSum fun i _ ↦ ?_
    have hc := ((e.contMDiffAt_iff (IB := I) (n := ∞)
      (e.mem_source.mpr (mem_baseSet_trivializationAt _ _ x))).mp (hcurv i)).2
    exact (b.coord i).toContinuousLinearMap.contMDiff.contMDiffAt.comp (t, x) hc
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [(hU.prod hV'_open).mem_nhds ⟨ht, hxV'⟩] with q hq
  let _ := contMDiffCovariantDerivative_toNondegenerateMetric (g q.1)
  rw [CovariantDerivative.ricciTensor_eq_sum _ q.2 (e.basisAt b (hsub hq.2))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsi : s i q.2 = e.basisAt b (hsub hq.2) i := by
    rw [hVs q.2 hq.2 i, e.localFrame_apply_of_mem_baseSet b (hsub hq.2)]
  rw [hsi]
  exact basisAt_repr_eq_coord (hsub hq.2) i _

/-- **Joint `C^∞` smoothness of scalar curvature** along any smooth 1-parameter family of
Riemannian metrics on `U ×ˢ univ` (`IsOpen U`). -/
theorem contMDiffOn_metricScalarCurvature_family
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2))
      (U ×ˢ Set.univ)) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M ↦ metricScalarCurvature (g q.1) q.2) (U ×ˢ Set.univ) := by
  rintro ⟨t, x⟩ ⟨ht, _⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  let e := trivializationAt E (TangentSpace I) x
  let b := finBasis ℝ E
  obtain ⟨V', hV'_open, hxV', hsub, s, hs_smooth, _, hVs⟩ :=
    exists_smooth_localFrame_eq_trivialization (I := I) x
  have hW_open : IsOpen (U ×ˢ V') := hU.prod hV'_open
  have htxW : (t, x) ∈ U ×ˢ V' := ⟨ht, hxV'⟩
  have hbase_triv : MapsTo Prod.snd (U ×ˢ V')
      (e.baseSet ∩ (trivializationAt ℝ (Trivial M ℝ) x).baseSet) :=
    fun _ hq ↦ ⟨hsub hq.2, by simp [Trivial.eq_trivialization]⟩
  have hRic_cov (i : Fin (finrank ℝ E)) :
      ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2
          ((let _ := contMDiffCovariantDerivative_toNondegenerateMetric (g q.1)
            (g q.1).toNondegenerateMetric.leviCivitaConnection.ricciTensor q.2
              |>.toContinuousBilinearMap) (s i q.2)))
        (U ×ˢ V') := by
    refine contMDiffOn_hom_of_localFrame (I := I) (e := e)
      (e' := trivializationAt ℝ (Trivial M ℝ) x) b contMDiffOn_snd hbase_triv fun j q hq ↦ ?_
    rw [contMDiffWithinAt_totalSpace_iff]
    refine ⟨contMDiffWithinAt_snd, ?_⟩
    have hrij := contMDiffAt_ricciTensor_apply_family hU hg (hs_smooth i) (hs_smooth j) hq.1 q.2
    refine (hrij.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hW_open.mem_nhds hq] with p hp
    have hsj : e.localFrame b j p.2 = s j p.2 := (hVs p.2 hp.2 j).symm
    simp [Trivial.eq_trivialization, hsj]
  have hgN : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).toNondegenerateMetric q.2))
      (U ×ˢ V') :=
    (hg.mono (prod_mono subset_rfl (subset_univ _))).congr fun q _ ↦
      congrArg (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) q.2)
        (toNondegenerateMetric_eq_inner (g q.1) q.2)
  have hinv := ContMDiffOn.clm_bundle_inverse (E₁ := TangentSpace I)
    (E₂ := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ)
    (ϕ := fun q : ℝ × M ↦ (g q.1).toNondegenerateMetric q.2) hgN
    fun q _ ↦ (g q.1).toNondegenerateMetric.isStrong.isInvertible q.2
  have hEnd (i : Fin (finrank ℝ E)) :
      ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × M ↦ TotalSpace.mk' E q.2
          (((g q.1).toNondegenerateMetric q.2).inverse
            ((let _ := contMDiffCovariantDerivative_toNondegenerateMetric (g q.1)
              (g q.1).toNondegenerateMetric.leviCivitaConnection.ricciTensor q.2
                |>.toContinuousBilinearMap) (s i q.2))))
        (t, x) :=
    (hinv.clm_bundle_apply (hRic_cov i)).contMDiffAt (hW_open.mem_nhds htxW)
  have hsum : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M ↦ ∑ i,
        (b.coord i).toContinuousLinearMap
          (e ⟨q.2, ((g q.1).toNondegenerateMetric q.2).inverse
            ((let _ := contMDiffCovariantDerivative_toNondegenerateMetric (g q.1)
              (g q.1).toNondegenerateMetric.leviCivitaConnection.ricciTensor q.2
                |>.toContinuousBilinearMap) (s i q.2))⟩).2)
      (t, x) := by
    refine contMDiffAt_finsetSum fun i _ ↦ ?_
    have hc := ((e.contMDiffAt_iff (IB := I) (n := ∞)
      (e.mem_source.mpr (mem_baseSet_trivializationAt _ _ x))).mp (hEnd i)).2
    exact (b.coord i).toContinuousLinearMap.contMDiff.contMDiffAt.comp (t, x) hc
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hW_open.mem_nhds htxW] with q hq
  rw [metricScalarCurvature_eq_trace (g q.1) q.2,
    LinearMap.trace_eq_matrix_trace ℝ (e.basisAt b (hsub hq.2))]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsi : s i q.2 = e.basisAt b (hsub hq.2) i := by
    rw [hVs q.2 hq.2 i, e.localFrame_apply_of_mem_baseSet b (hsub hq.2)]
  rw [hsi]
  exact basisAt_repr_eq_coord (hsub hq.2) i _

end ParametricVariation

/-! ### 3. Connection Variation, Parametric Product Rule, and Palatini Identity -/

section ConnectionVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Smoothness of `y ↦ bilinTensorConn I M h y` as a section of `T*M ⊗ T*M ⊗ T*M`. -/
theorem contMDiff_bilinTensorConn_section
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hh : CMDiff ∞ (bilinTensorSection I M h)) :
    CMDiff ∞ (fun y : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun z : M ↦
        TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
      y (bilinTensorConn I M h y)) :=
  contMDiffOn_univ.mp (ContMDiffCovariantDerivative.contMDiff.contMDiff hh.contMDiffOn)

/-- The **connection variation `(1, 2)`-tensor** `A_x(u, v) ∈ T_x M` associated to a
`(0, 2)`-tensor field `h` via Riesz representation:
`2 ⟪A_x(u, v), z⟫ = (∇_u h)(v, z) + (∇_v h)(u, z) - (∇_z h)(u, v)`. -/
def connVariation
    (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x : M) (u v : TangentSpace I x) : TangentSpace I x :=
  (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm
    ((1 / 2 : ℝ) •
      (bilinTensorConn I M h x u v + bilinTensorConn I M h x v u -
        ((bilinTensorConn I M h x).flip u).flip v))

omit [T2Space M] in
/-- Defining inner-product identity for `connVariation`:
`2 ⟪A_x(u, v), z⟫ = (∇_u h)(v, z) + (∇_v h)(u, z) - (∇_z h)(u, v)`. -/
theorem two_mul_inner_connVariation
    (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x : M) (u v z : TangentSpace I x) :
    2 * inner ℝ (connVariation h x u v) z =
      bilinTensorConn I M h x u v z + bilinTensorConn I M h x v u z -
        bilinTensorConn I M h x z u v := by
  rw [connVariation, InnerProductSpace.toDual_symm_apply]
  change 2 * ((1 / 2 : ℝ) *
    (bilinTensorConn I M h x u v z + bilinTensorConn I M h x v u z -
      bilinTensorConn I M h x z u v)) = _
  ring

omit [T2Space M] in
private theorem bilinTensorConn_comm_args
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hsymm : ∀ y (a b : TangentSpace I y), h y a b = h y b a)
    (hh : CMDiff ∞ (bilinTensorSection I M h)) (x : M) (w a b : TangentSpace I x) :
    bilinTensorConn I M h x w a b = bilinTensorConn I M h x w b a := by
  have h1 := bilinTensorConn_apply I M ((hh x).mdifferentiableAt (by simp))
    (mdifferentiableAt_extend I E a) (mdifferentiableAt_extend I E b) w
  have h2 := bilinTensorConn_apply I M ((hh x).mdifferentiableAt (by simp))
    (mdifferentiableAt_extend I E b) (mdifferentiableAt_extend I E a) w
  simp only [extend_apply_self] at h1 h2
  have hfun : (fun y ↦ h y (extend E a y) (extend E b y)) =
      fun y ↦ h y (extend E b y) (extend E a y) := funext fun y ↦ hsymm y _ _
  rw [h1, h2, hfun, hsymm x (leviCivitaConnection I M (extend E a) x w) b,
    hsymm x (leviCivitaConnection I M (extend E b) x w) a]; ring

omit [T2Space M] in
/-- `connVariation h x u v` is symmetric in `u, v` when `h` is symmetric. -/
theorem connVariation_comm
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hsymm : ∀ y (a b : TangentSpace I y), h y a b = h y b a)
    (hh : CMDiff ∞ (bilinTensorSection I M h)) (x : M) (u v : TangentSpace I x) :
    connVariation h x u v = connVariation h x v u := by
  refine ext_inner_right ℝ fun z ↦ ?_
  linarith [two_mul_inner_connVariation h x u v z, two_mul_inner_connVariation h x v u z,
    bilinTensorConn_comm_args hsymm hh x z u v]

omit [T2Space M] in
theorem connVariation_add_right
    (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x : M) (u v₁ v₂ : TangentSpace I x) :
    connVariation h x u (v₁ + v₂) = connVariation h x u v₁ + connVariation h x u v₂ := by
  refine ext_inner_right ℝ fun z ↦ ?_
  have h0 := two_mul_inner_connVariation h x u (v₁ + v₂) z
  simp only [map_add, add_apply] at h0; rw [inner_add_left]
  linarith [two_mul_inner_connVariation h x u v₁ z, two_mul_inner_connVariation h x u v₂ z]

omit [T2Space M] in
theorem connVariation_smul_right
    (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x : M) (u : TangentSpace I x) (c : ℝ) (v : TangentSpace I x) :
    connVariation h x u (c • v) = c • connVariation h x u v := by
  refine ext_inner_right ℝ fun z ↦ ?_
  have h0 := two_mul_inner_connVariation h x u (c • v) z
  have h1 := two_mul_inner_connVariation h x u v z
  simp only [map_smul, smul_apply, smul_eq_mul] at h0
  rw [inner_smul_left, RCLike.conj_to_real]
  have : 2 * inner ℝ (connVariation h x u (c • v)) z =
      2 * (c * inner ℝ (connVariation h x u v) z) := by
    rw [h0, ← mul_add, ← mul_sub, ← h1]; ring
  linarith

omit [T2Space M] in
theorem connVariation_sub_left
    (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x : M) (u₁ u₂ v : TangentSpace I x) :
    connVariation h x (u₁ - u₂) v = connVariation h x u₁ v - connVariation h x u₂ v := by
  refine ext_inner_right ℝ fun z ↦ ?_
  have h0 := two_mul_inner_connVariation h x (u₁ - u₂) v z
  simp only [map_sub, sub_apply] at h0; rw [inner_sub_left]
  linarith [two_mul_inner_connVariation h x u₁ v z, two_mul_inner_connVariation h x u₂ v z]

omit [T2Space M] in
@[simp] theorem connVariation_zero_right
    (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x : M) (u : TangentSpace I x) :
    connVariation h x u 0 = 0 := by simpa using connVariation_smul_right h x u 0 0

omit [T2Space M] in
theorem connVariation_sum_right {ι : Type*} (s : Finset ι)
    (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x : M) (u : TangentSpace I x) (v : ι → TangentSpace I x) :
    connVariation h x u (∑ i ∈ s, v i) = ∑ i ∈ s, connVariation h x u (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, connVariation_add_right, ih, Finset.sum_insert hi]

/-- For smooth vector fields `X, Y`, `y ↦ connVariation h y (X y) (Y y)` is smooth. -/
theorem contMDiff_connVariation
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hh : CMDiff ∞ (bilinTensorSection I M h))
    {X Y : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    CMDiff ∞ (T% (fun y ↦ connVariation h y (X y) (Y y))) := by
  intro x
  obtain ⟨U, hU, hxU, u, hu_frame, hu_ortho⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (F := E) (V := TangentSpace I) (n := ∞) x
  have hdh := contMDiff_bilinTensorConn_section hh
  have hcoeff (i : Fin (finrank ℝ E)) :
      ContMDiffAt I 𝓘(ℝ) ∞
        (fun y ↦ inner ℝ (connVariation h y (X y) (Y y)) (u i y)) x := by
    have hterm (A B C : Π y : M, TangentSpace I y)
        (hA : CMDiffAt ∞ (T% A) x) (hB : CMDiffAt ∞ (T% B) x) (hC : CMDiffAt ∞ (T% C) x) :
        ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ bilinTensorConn I M h y (A y) (B y) (C y)) x :=
      (contMDiffAt_totalSpace_iff.mp
        ((((hdh x).clm_bundle_apply hA).clm_bundle_apply hB).clm_bundle_apply
          (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ) hC)).2
    have hfu : CMDiffAt ∞ (T% (u i)) x := hu_frame.contMDiffAt hU hxU i
    have hlin := (contMDiffAt_const (c := (1 / 2 : ℝ))).mul
      (((hterm X Y (u i) (hX x) (hY x) hfu).add (hterm Y X (u i) (hY x) (hX x) hfu)).sub
        (hterm (u i) X Y hfu (hX x) (hY x)))
    refine hlin.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    have h2 := two_mul_inner_connVariation h y (X y) (Y y) (u i y)
    change inner ℝ (connVariation h y (X y) (Y y)) (u i y) =
      (1 / 2 : ℝ) * (bilinTensorConn I M h y (X y) (Y y) (u i y) +
        bilinTensorConn I M h y (Y y) (X y) (u i y) -
        bilinTensorConn I M h y (u i y) (X y) (Y y))
    linarith
  have hsum : CMDiffAt ∞
      (T% (fun y ↦ ∑ i, inner ℝ (connVariation h y (X y) (Y y)) (u i y) • u i y)) x :=
    ContMDiffAt.sum_section (s := Finset.univ) fun i _ ↦
      (hcoeff i).smul_section (hu_frame.contMDiffAt hU hxU i)
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hxU] with y hy
  congr 1
  let by_ : OrthonormalBasis (Fin (finrank ℝ E)) ℝ (TangentSpace I y) :=
    OrthonormalBasis.mk (hu_ortho y hy)
      ((hu_ortho y hy).linearIndependent.span_eq_top_of_card_eq_finrank'
        (by simp only [Fintype.card_fin]; rfl)).ge
  conv_lhs => rw [← by_.sum_repr' (connVariation h y (X y) (Y y))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbi : by_ i = u i y := by simp [by_, OrthonormalBasis.coe_mk]
  rw [hbi, real_inner_comm]

/-- Covariant derivative identity for `connVariation`:
`2 ⟪(∇_u A)(Y, Z), z⟫ =`
`(∇² h)(u, Y)(Z, z) + (∇² h)(u, Z)(Y, z) - (∇² h)(u, z)(Y, Z)`. -/
theorem two_mul_inner_deriv_connVariation
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hh : CMDiff ∞ (bilinTensorSection I M h))
    {Y Z : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z))
    (x : M) (u z : TangentSpace I x) :
    2 * inner ℝ (leviCivitaConnection I M (fun y ↦ connVariation h y (Y y) (Z y)) x u -
        connVariation h x (leviCivitaConnection I M Y x u) (Z x) -
        connVariation h x (Y x) (leviCivitaConnection I M Z x u)) z =
      (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x u (Y x)
          (Z x) z +
        (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x u (Z x)
          (Y x) z -
        (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x u z
          (Y x) (Z x) := by
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
  have hAYZ : CMDiff ∞ (T% (fun y ↦ connVariation h y (Y y) (Z y))) :=
    contMDiff_connVariation hh hY hZ
  have hdh := contMDiff_bilinTensorConn_section hh
  have hdiff_nabla (A B C : Π y : M, TangentSpace I y)
      (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) (hC : CMDiff ∞ (T% C)) :
      mvfderiv I (fun y ↦ bilinTensorConn I M h y (A y) (B y) (C y)) x u =
        (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x u (A x)
            (B x) (C x) +
          bilinTensorConn I M h x (leviCivitaConnection I M A x u) (B x) (C x) +
          bilinTensorConn I M h x (A x) (leviCivitaConnection I M B x u) (C x) +
          bilinTensorConn I M h x (A x) (B x) (leviCivitaConnection I M C x u) := by
    let β : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
      fun y ↦ bilinTensorConn I M h y (A y)
    have hβ : CMDiff ∞ (bilinTensorSection I M β) :=
      (bilinTensorConn I M).contMDiff_apply hA hh
    have h1 := bilinTensorConn_apply I M ((hβ x).mdifferentiableAt (by simp))
      (hB.mdifferentiableAt (by simp)) (hC.mdifferentiableAt (by simp)) u
    have h2 := congrArg
      (fun T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ T (B x) (C x))
      (CovariantDerivative.secondCovariantDerivative_apply (bilinTensorConn I M)
        (leviCivitaConnection I M) hh x hA u)
    simp only [FunLike.coe_sub, Pi.sub_apply] at h2
    change mvfderiv I (fun y ↦ β y (B y) (C y)) x u = _
    dsimp only [β] at h1 h2
    linarith
  have hident : (fun y ↦ 2 * inner ℝ (connVariation h y (Y y) (Z y)) (W y)) =
      fun y ↦ bilinTensorConn I M h y (Y y) (Z y) (W y) +
        bilinTensorConn I M h y (Z y) (Y y) (W y) -
        bilinTensorConn I M h y (W y) (Y y) (Z y) :=
    funext fun y ↦ two_mul_inner_connVariation h y (Y y) (Z y) (W y)
  have hmc := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq (x := x)
    (extend E u) (hAYZ.mdifferentiableAt (by simp)) (hW.mdifferentiableAt (by simp))
  simp only [extend_apply_self] at hmc
  have hdl : mvfderiv I (fun y ↦ 2 * inner ℝ (connVariation h y (Y y) (Z y)) (W y)) x u =
      2 * (inner ℝ (leviCivitaConnection I M
          (fun y ↦ connVariation h y (Y y) (Z y)) x u) (W x) +
        inner ℝ (connVariation h x (Y x) (Z x)) (leviCivitaConnection I M W x u)) := by
    have hsmul : (fun y ↦ 2 * inner ℝ (connVariation h y (Y y) (Z y)) (W y)) =
        (2 : ℝ) • fun y ↦ inner ℝ (connVariation h y (Y y) (Z y)) (W y) := by funext y; rfl
    rw [hsmul, mvfderiv_const_smul_field, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hmc]
  have hd_term (A B C : Π y : M, TangentSpace I y)
      (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) (hC : CMDiff ∞ (T% C)) :
      MDiffAt (fun y ↦ bilinTensorConn I M h y (A y) (B y) (C y)) x := by
    have hc := (((hdh x).clm_bundle_apply (hA x)).clm_bundle_apply (hB x)).clm_bundle_apply
      (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ) (hC x)
    exact (contMDiffAt_totalSpace_iff.mp hc).2.mdifferentiableAt (by simp)
  have hdr : mvfderiv I (fun y ↦ bilinTensorConn I M h y (Y y) (Z y) (W y) +
        bilinTensorConn I M h y (Z y) (Y y) (W y) -
        bilinTensorConn I M h y (W y) (Y y) (Z y)) x u =
      mvfderiv I (fun y ↦ bilinTensorConn I M h y (Y y) (Z y) (W y)) x u +
        mvfderiv I (fun y ↦ bilinTensorConn I M h y (Z y) (Y y) (W y)) x u -
        mvfderiv I (fun y ↦ bilinTensorConn I M h y (W y) (Y y) (Z y)) x u := by
    have hsub := mvfderiv_fun_sub
      ((hd_term Y Z W hY hZ hW).add (hd_term Z Y W hZ hY hW))
      (hd_term W Y Z hW hY hZ)
    have hadd := mvfderiv_add (hd_term Y Z W hY hZ hW) (hd_term Z Y W hZ hY hW)
    have happ := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L u)
      (hsub.trans (by rw [hadd]))
    simpa only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_add, Pi.add_apply] using happ
  rw [hident] at hdl
  have heq := hdl.symm.trans hdr
  rw [hdiff_nabla Y Z W hY hZ hW, hdiff_nabla Z Y W hZ hY hW, hdiff_nabla W Y Z hW hY hZ] at heq
  have hAW := two_mul_inner_connVariation h x (Y x) (Z x) (leviCivitaConnection I M W x u)
  have hAY := two_mul_inner_connVariation h x (leviCivitaConnection I M Y x u) (Z x) (W x)
  have hAZ := two_mul_inner_connVariation h x (Y x) (leviCivitaConnection I M Z x u) (W x)
  rw [inner_sub_left, inner_sub_left]
  linarith

/-- Symmetry of `(∇² h)(u, v)(a, b)` in `(a, b)` whenever `h` is symmetric. -/
theorem secondCovariantDerivative_bilinTensor_comm_args
    {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hsymm : ∀ y (a b : TangentSpace I y), h y a b = h y b a)
    (hh : CMDiff ∞ (bilinTensorSection I M h)) (x : M) (u v a b : TangentSpace I x) :
    (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x u v a b =
      (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x u v b a := by
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  let β : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ bilinTensorConn I M h y (V y)
  have hβ : CMDiff ∞ (bilinTensorSection I M β) := (bilinTensorConn I M).contMDiff_apply hV hh
  have happ := CovariantDerivative.secondCovariantDerivative_apply (bilinTensorConn I M)
    (leviCivitaConnection I M) hh x hV u
  have happ1 :=
    congrArg (fun T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ T a b) happ
  have happ2 :=
    congrArg (fun T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ T b a) happ
  simp only [FunLike.coe_sub, Pi.sub_apply] at happ1 happ2
  rw [happ1, happ2, bilinTensorConn_comm_args hsymm hh x _ a b]
  exact congrArg (· - _)
    (bilinTensorConn_comm_args (fun y c d ↦ bilinTensorConn_comm_args hsymm hh y (V y) c d)
      hβ x u a b)

omit [T2Space M] in
/-- For a smooth family of metrics `g` with `g t` matching the installed `RiemannianBundle` and
`∂_t g = h`, the time derivative of `r ↦ ∇^r_v Y` at `t` is `connVariation h x v (Y x)`. -/
theorem hasDerivAt_leviCivitaConnection_apply_family
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2))
      (U ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    {h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hh : CMDiff ∞ (bilinTensorSection I M h))
    (hderiv : ∀ y (v w : TangentSpace I y), HasDerivAt (fun r ↦ (g r).inner y v w) (h y v w) t)
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    HasDerivAt (fun r ↦ (g r).toNondegenerateMetric.leviCivitaConnection Y x v)
      (connVariation h x v (Y x)) t := by
  let gN : ℝ → ContMDiffNondegenerateMetric (I := I) (M := M) :=
    fun r ↦ (g r).toNondegenerateMetric
  let cov : ℝ → CovariantDerivative I E (fun y : M ↦ TangentSpace I y) :=
    fun r ↦ (gN r).leviCivitaConnection
  have hg2 : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 (gN q.1 q.2))
      (t, x) := by
    have h0 := (hg.contMDiffAt (x := (t, x))
      ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).of_le (m := 2) (by simp)
    refine h0.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)
    exact congrArg (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) q.2)
      (toNondegenerateMetric_eq_inner (g q.1) q.2)
  have hderivN : ∀ y (a b : TangentSpace I y), HasDerivAt (fun r ↦ gN r y a b) (h y a b) t :=
    fun y a b ↦ (hderiv y a b).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ (g r).toNondegenerateMetric_apply y a b)
  have hdiff : DifferentiableAt ℝ (fun r ↦ cov r Y x v) t :=
    differentiableAt_covariantDerivative_apply_of_isLeviCivitaConnection
      (Eventually.of_forall fun r ↦ (gN r).isLeviCivitaConnection_leviCivitaConnection) hg2 hY v
  have hvar := fun w ↦ two_mul_apply_deriv_eq_derivBilinearTensor_of_isLeviCivitaConnection
    (Eventually.of_forall fun r ↦ (gN r).isLeviCivitaConnection_leviCivitaConnection) hg2 hderivN
    hY v w
  have hdiff_h : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x → MDiffAt (fun y ↦ h y (σ y) (τ y)) x := by
    intro σ τ hσ hτ
    have hd := ((hh x).mdifferentiableAt (by simp)).clm_bundle_apply₂
      (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hσ hτ
    rw [mdifferentiableAt_totalSpace_iff] at hd; exact hd.2
  have hdb_eq (a b c : TangentSpace I x) :
      (cov t).derivBilinearTensor h x a b c = bilinTensorConn I M h x c a b := by
    have h1 := (cov t).derivBilinearTensor_apply hdiff_h
      (mdifferentiableAt_extend I E a) (mdifferentiableAt_extend I E b) c
    have h2 := bilinTensorConn_apply I M ((hh x).mdifferentiableAt (by simp))
      (mdifferentiableAt_extend I E a) (mdifferentiableAt_extend I E b) c
    have hcov_ext (d : TangentSpace I x) :
        cov t (extend E d) x c = leviCivitaConnection I M (extend E d) x c :=
      (gN t).leviCivitaConnection_apply_eq_of_apply_eq_inner
        (fun z a₁ a₂ ↦
          ((g t).toNondegenerateMetric_apply z a₁ a₂).trans (hgt z a₁ a₂))
        (mdifferentiableAt_extend I E d) c
    simp only [extend_apply_self, hcov_ext] at h1 h2; rw [h1, h2]
  have heq : deriv (fun r ↦ cov r Y x v) t = connVariation h x v (Y x) := by
    refine ext_inner_right ℝ fun w ↦ ?_
    have hvw := hvar w
    rw [((g t).toNondegenerateMetric_apply x _ _).trans (hgt x _ _), hdb_eq, hdb_eq, hdb_eq] at hvw
    linarith [two_mul_inner_connVariation h x v (Y x) w]
  rw [← heq]; exact hdiff.hasDerivAt

/-- **Parametric product rule for covariant derivatives**: for a jointly `C^∞` family of vector
fields `W r y` with time derivative `W' y` at `r = t`,
`∂_r|_{r=t} (∇^r_v (W r)) = A_x(v, W t x) + ∇^t_v W'`. -/
private theorem hasDerivAt_covariantDerivative_family_section
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2))
      (U ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    {h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hh : CMDiff ∞ (bilinTensorSection I M h))
    (hderiv : ∀ y (v w : TangentSpace I y), HasDerivAt (fun r ↦ (g r).inner y v w) (h y v w) t)
    {W : ℝ → Π y : M, TangentSpace I y} {W' : Π y : M, TangentSpace I y} {x : M}
    (hW : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' E q.2 (W q.1 q.2)) (t, x))
    (hW' : ∀ᶠ y in 𝓝 x, HasDerivAt (fun r ↦ W r y) (W' y) t)
    (v : TangentSpace I x) :
    HasDerivAt (fun r ↦ (g r).toNondegenerateMetric.leviCivitaConnection (W r) x v)
      (connVariation h x v (W t x) + leviCivitaConnection I M W' x v) t := by
  obtain ⟨V', hV'_open, hxV', hsub, s, hs_smooth, hframe, hVs⟩ :=
    exists_smooth_localFrame_eq_trivialization (I := I) x
  let f : Fin (finrank ℝ E) → ℝ → M → ℝ := fun i r y ↦ hframe.coeff i y (W r y)
  have hf_smooth (i : Fin (finrank ℝ E)) :
      ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry (f i)) (t, x) :=
    contMDiffAt_frame_coeff_family hV'_open hxV' hsub hframe hVs hW i
  have hf_deriv_near (i : Fin (finrank ℝ E)) :
      ∀ᶠ y in 𝓝 x, HasDerivAt (fun r ↦ f i r y) (hframe.coeff i y (W' y)) t :=
    hW'.mono fun y hy ↦ (hframe.coeff i y).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hy
  have hf_deriv_eq (i : Fin (finrank ℝ E)) :
      (fun y ↦ deriv (fun r ↦ f i r y) t) =ᶠ[𝓝 x] fun y ↦ hframe.coeff i y (W' y) :=
    (hf_deriv_near i).mono fun _ hy ↦ hy.deriv
  have hcoeff_W'_mdiff (i : Fin (finrank ℝ E)) : MDiffAt (fun y ↦ hframe.coeff i y (W' y)) x :=
    ((contMDiffAt_deriv_of_contMDiffAt_uncurry (hf_smooth i) (m := 1) (by simp)).mdifferentiableAt
      one_ne_zero).congr_of_eventuallyEq (hf_deriv_eq i).symm
  have hterm_deriv (i : Fin (finrank ℝ E)) :
      HasDerivAt
        (fun r ↦ f i r x • (g r).toNondegenerateMetric.leviCivitaConnection (s i) x v +
          mvfderiv I (f i r) x v • s i x)
        ((f i t x • connVariation h x v (s i x) +
            hframe.coeff i x (W' x) • leviCivitaConnection I M (s i) x v) +
          mvfderiv I (fun y ↦ hframe.coeff i y (W' y)) x v • s i x) t := by
    have h2 := hasDerivAt_leviCivitaConnection_apply_family hU hg ht hgt hh hderiv
      ((hs_smooth i x).mdifferentiableAt (by simp)) v
    have hs_eq_t : (g t).toNondegenerateMetric.leviCivitaConnection (s i) x v =
        leviCivitaConnection I M (s i) x v :=
      (g t).toNondegenerateMetric.leviCivitaConnection_apply_eq_of_apply_eq_inner
        (fun z a c ↦ ((g t).toNondegenerateMetric_apply z a c).trans (hgt z a c))
        ((hs_smooth i x).mdifferentiableAt (by simp)) v
    have hprod := (hf_deriv_near i).self_of_nhds.smul h2
    rw [hs_eq_t] at hprod
    have hmix := hasDerivAt_mvfderiv_apply ((hf_smooth i).of_le (by simp)) v
    rw [(hf_deriv_eq i).mvfderiv_eq] at hmix
    exact hprod.add (hmix.smul_const (s i x))
  have hsum_deriv :
      HasDerivAt
        (fun r ↦ ∑ i, (f i r x • (g r).toNondegenerateMetric.leviCivitaConnection (s i) x v +
          mvfderiv I (f i r) x v • s i x))
        (∑ i, ((f i t x • connVariation h x v (s i x) +
            hframe.coeff i x (W' x) • leviCivitaConnection I M (s i) x v) +
          mvfderiv I (fun y ↦ hframe.coeff i y (W' y)) x v • s i x)) t :=
    (HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hterm_deriv i).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by simp)
  have hnear : (fun r ↦ (g r).toNondegenerateMetric.leviCivitaConnection (W r) x v) =ᶠ[𝓝 t]
      fun r ↦ ∑ i, (f i r x • (g r).toNondegenerateMetric.leviCivitaConnection (s i) x v +
        mvfderiv I (f i r) x v • s i x) := by
    have hall : ∀ᶠ r in 𝓝 t, ∀ i,
        ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (f i)) (r, x) :=
      Filter.eventually_all.mpr fun i ↦
        (continuous_id.prodMk continuous_const).continuousAt.eventually
          ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp ((hf_smooth i).of_le (by simp)))
    filter_upwards [hall] with r hr
    have hcov_eq := hframe.covariantDerivative_eq_sum (by simp) (hV'_open.mem_nhds hxV')
      ((g r).toNondegenerateMetric.leviCivitaConnection.isCovariantDerivativeOn (s := V'))
      (σ := W r) fun i ↦
        ((hr i).comp x (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt one_ne_zero
    simpa only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply] using
        congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L v) hcov_eq
  have hval :
      (∑ i, ((f i t x • connVariation h x v (s i x) +
          hframe.coeff i x (W' x) • leviCivitaConnection I M (s i) x v) +
        mvfderiv I (fun y ↦ hframe.coeff i y (W' y)) x v • s i x)) =
      connVariation h x v (W t x) + leviCivitaConnection I M W' x v := by
    have hA_sum : ∑ i, f i t x • connVariation h x v (s i x) = connVariation h x v (W t x) := by
      conv_rhs =>
        rw [(hframe.eventually_eq_sum_coeff_smul (W t) (hV'_open.mem_nhds hxV')).self_of_nhds,
          connVariation_sum_right]
      exact Finset.sum_congr rfl fun i _ ↦ (connVariation_smul_right h x v (f i t x) (s i x)).symm
    have hW'_sum :
        ∑ i, (hframe.coeff i x (W' x) • leviCivitaConnection I M (s i) x v +
          mvfderiv I (fun y ↦ hframe.coeff i y (W' y)) x v • s i x) =
        leviCivitaConnection I M W' x v := by
      have hcov_eq := hframe.covariantDerivative_eq_sum (by simp) (hV'_open.mem_nhds hxV')
        ((leviCivitaConnection I M).isCovariantDerivativeOn (s := V')) hcoeff_W'_mdiff
      simpa only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_add, Pi.add_apply,
        FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply] using
          (congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L v) hcov_eq).symm
    rw [← hA_sum, ← hW'_sum]; simp_rw [Finset.sum_add_distrib]; abel
  rw [← hval]
  exact hsum_deriv.congr_of_eventuallyEq hnear

/-- **Palatini identity**: for a smooth 1-parameter family of metrics `g` with `g t` matching
the installed `RiemannianBundle` and `∂_t g = h`, the time derivative of the Riemann curvature
operator `R^r(u, v) w` at `t` is `(∇_u A)(v, w) - (∇_v A)(u, w)`. -/
theorem hasDerivAt_curvatureTensor_family
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2))
      (U ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    {h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hh : CMDiff ∞ (bilinTensorSection I M h))
    (hderiv : ∀ y (v w : TangentSpace I y), HasDerivAt (fun r ↦ (g r).inner y v w) (h y v w) t)
    {X Y Z : Π y : M, TangentSpace I y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    HasDerivAt
      (fun r ↦
        let _ := contMDiffCovariantDerivative_toNondegenerateMetric (g r)
        (g r).toNondegenerateMetric.leviCivitaConnection.curvatureTensor x (X x) (Y x) (Z x))
      ((leviCivitaConnection I M (fun y ↦ connVariation h y (Y y) (Z y)) x (X x) -
          connVariation h x (leviCivitaConnection I M Y x (X x)) (Z x) -
          connVariation h x (Y x) (leviCivitaConnection I M Z x (X x))) -
        (leviCivitaConnection I M (fun y ↦ connVariation h y (X y) (Z y)) x (Y x) -
          connVariation h x (leviCivitaConnection I M X x (Y x)) (Z x) -
          connVariation h x (X x) (leviCivitaConnection I M Z x (Y x)))) t := by
  have hd1 := hasDerivAt_covariantDerivative_family_section hU hg ht hgt hh hderiv
    (contMDiffAt_leviCivitaConnection_apply_family hU hg hY hZ ht x)
    (Eventually.of_forall fun y ↦ hasDerivAt_leviCivitaConnection_apply_family hU hg ht hgt hh
      hderiv ((hZ y).mdifferentiableAt (by simp)) (Y y)) (X x)
  have hd2 := hasDerivAt_covariantDerivative_family_section hU hg ht hgt hh hderiv
    (contMDiffAt_leviCivitaConnection_apply_family hU hg hX hZ ht x)
    (Eventually.of_forall fun y ↦ hasDerivAt_leviCivitaConnection_apply_family hU hg ht hgt hh
      hderiv ((hZ y).mdifferentiableAt (by simp)) (X y)) (Y x)
  have hd3 := hasDerivAt_leviCivitaConnection_apply_family hU hg ht hgt hh hderiv
    ((hZ x).mdifferentiableAt (by simp)) (VectorField.mlieBracket I X Y x)
  have hW_eq (u : TangentSpace I x) :
      (g t).toNondegenerateMetric.leviCivitaConnection Z x u = leviCivitaConnection I M Z x u :=
    (g t).toNondegenerateMetric.leviCivitaConnection_apply_eq_of_apply_eq_inner
      (fun z a b ↦ ((g t).toNondegenerateMetric_apply z a b).trans (hgt z a b))
      ((hZ x).mdifferentiableAt (by simp)) u
  have htors := congrArg
    (fun T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x ↦
      T (X x) (Y x))
    (congrFun (torsion_leviCivitaConnection_eq_zero (I := I) (M := M)) x)
  rw [torsion_apply (leviCivitaConnection I M)
      ((hX x).mdifferentiableAt (by simp)) ((hY x).mdifferentiableAt (by simp))] at htors
  simp only [Pi.zero_apply, zero_apply] at htors
  have hval :
      ((connVariation h x (X x) ((g t).toNondegenerateMetric.leviCivitaConnection Z x (Y x)) +
          leviCivitaConnection I M (fun y ↦ connVariation h y (Y y) (Z y)) x (X x)) -
        (connVariation h x (Y x) ((g t).toNondegenerateMetric.leviCivitaConnection Z x (X x)) +
          leviCivitaConnection I M (fun y ↦ connVariation h y (X y) (Z y)) x (Y x)) -
        connVariation h x (VectorField.mlieBracket I X Y x) (Z x)) =
      ((leviCivitaConnection I M (fun y ↦ connVariation h y (Y y) (Z y)) x (X x) -
          connVariation h x (leviCivitaConnection I M Y x (X x)) (Z x) -
          connVariation h x (Y x) (leviCivitaConnection I M Z x (X x))) -
        (leviCivitaConnection I M (fun y ↦ connVariation h y (X y) (Z y)) x (Y x) -
          connVariation h x (leviCivitaConnection I M X x (Y x)) (Z x) -
          connVariation h x (X x) (leviCivitaConnection I M Z x (Y x)))) := by
    rw [hW_eq (Y x), hW_eq (X x), (sub_eq_zero.mp htors).symm, connVariation_sub_left]; abel
  rw [← hval]
  refine ((hd1.sub hd2).sub hd3).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
  let _ := contMDiffCovariantDerivative_toNondegenerateMetric (g r)
  dsimp only
  rw [curvatureTensor_apply _ x hX hY hZ, curvatureOperator_apply]; rfl

end ConnectionVariation

end TauCeti.Manifold
