/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.PseudoRiemannian.Geodesic
public import PaperLib.Geometry.Riemannian.PullbackConnection
public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.Geometry.Manifold.Distribution
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.LocalIsometry
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.QuadraticForm.Real
import Mathlib.Tactic.LinearCombination
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.Distribution.FlatChart
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Chart
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.LinearAlgebra.QuadraticForm.Signature
import TauCeti.Topology.VectorBundle.Pullback

/-!
# Pseudo-Riemannian Immersions, Pullback Metrics, and Bundle Splittings

Linear-algebraic orthogonal splittings and smooth pseudo-Riemannian isometric immersions
`f : (M, g_M) → (N, g_N)` between finite-dimensional pseudo-Riemannian manifolds of arbitrary
signatures, proved in Lean with standard axioms without `[RiemannianBundle]`.

## Main declarations

- **Linear-algebraic orthogonal splittings**:
  `LinearMap.BilinForm.nondegenerate_restrict_orthogonal`, `LinearMap.BilinForm.projOfRestrict`,
  `LinearMap.BilinForm.orthProjOfRestrict`, orthogonal signature additivity
  (`sigPos_add_sigPos_orthogonal`, `sigNeg_add_sigNeg_orthogonal`), and
  `nondegenerate_restrict_range_of_isometry`.
- **Pseudo-Riemannian immersions & projections**:
  `PseudoRiemannianGeometry.IsPseudoRiemannianImmersion`,
  `PseudoRiemannianGeometry.IsPseudoRiemannianEmbedding`,
  `PseudoRiemannianGeometry.pullback`, `IsPseudoRiemannianImmersion.signature_eq_add_normal`,
  `PseudoRiemannianGeometry.tangentRetract`, `PseudoRiemannianGeometry.tangentProj`,
  `PseudoRiemannianGeometry.normalProj`, and smoothness on pullback sections.

## References

* Payel Karmakar, *CR-submanifolds of Some Lorentzian Manifolds and K-manifolds*,
  arXiv:2106.04946 (2021) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set VectorField
open scoped ContDiff Manifold Topology

noncomputable section

/-! ### 1. Linear-Algebraic Orthogonal Splittings and Signature Additivity -/

namespace LinearMap.BilinForm

section SubspaceSplitting

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {B : LinearMap.BilinForm ℝ V} (hBs : B.IsSymm) (hB : B.Nondegenerate)
  (W : Submodule ℝ V) (hW : (B.restrict W).Nondegenerate)

/-- The restriction of a symmetric nondegenerate bilinear form to the orthogonal complement of a
nondegenerate subspace is nondegenerate. -/
theorem nondegenerate_restrict_orthogonal {B : LinearMap.BilinForm ℝ V} (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (W : Submodule ℝ V) (hW : (B.restrict W).Nondegenerate) :
    (B.restrict (B.orthogonal W)).Nondegenerate := by
  have hc := B.isCompl_orthogonal_of_restrict_nondegenerate hBs.isRefl hW
  have hdisj : Disjoint (B.orthogonal W) (B.orthogonal (B.orthogonal W)) := by
    rw [B.orthogonal_orthogonal hB hBs.isRefl W]
    exact hc.symm.disjoint
  exact B.nondegenerate_restrict_of_disjoint_orthogonal hBs.isRefl hdisj

/-- Canonical orthogonal projection `V →ₗ[ℝ] V` onto a nondegenerate subspace `W` along
`B.orthogonal W`. -/
def projOfRestrict : V →ₗ[ℝ] V :=
  W.projection (B.orthogonal W) (B.isCompl_orthogonal_of_restrict_nondegenerate hBs.isRefl hW)

/-- Canonical orthogonal projection `V →ₗ[ℝ] W` onto a nondegenerate subspace `W` along
`B.orthogonal W`. -/
def projOntoOfRestrict : V →ₗ[ℝ] W :=
  W.projectionOnto (B.orthogonal W) (B.isCompl_orthogonal_of_restrict_nondegenerate hBs.isRefl hW)

/-- Canonical orthogonal projection `V →ₗ[ℝ] V` onto `B.orthogonal W` along `W`. -/
def orthProjOfRestrict : V →ₗ[ℝ] V :=
  (B.orthogonal W).projection W (B.isCompl_orthogonal_of_restrict_nondegenerate hBs.isRefl hW).symm

/-- Canonical orthogonal projection `V →ₗ[ℝ] B.orthogonal W` onto `B.orthogonal W` along `W`. -/
def orthProjOntoOfRestrict : V →ₗ[ℝ] B.orthogonal W :=
  (B.orthogonal W).projectionOnto W
    (B.isCompl_orthogonal_of_restrict_nondegenerate hBs.isRefl hW).symm

variable {hBs hB W hW}

theorem projOfRestrict_mem (v : V) : projOfRestrict hBs W hW v ∈ W :=
  Submodule.projection_apply_mem _ _

theorem orthProjOfRestrict_mem (v : V) : orthProjOfRestrict hBs W hW v ∈ B.orthogonal W :=
  Submodule.projection_apply_mem _ _

@[simp] theorem projOfRestrict_add_orthProjOfRestrict (v : V) :
    projOfRestrict hBs W hW v + orthProjOfRestrict hBs W hW v = v :=
  Submodule.projection_add_projection_eq_self
    (B.isCompl_orthogonal_of_restrict_nondegenerate hBs.isRefl hW) v

@[simp] theorem projOfRestrict_apply_of_mem {v : V} (hv : v ∈ W) :
    projOfRestrict hBs W hW v = v := Submodule.projection_apply_of_mem_left _ hv

@[simp] theorem projOfRestrict_apply_of_mem_orthogonal {v : V} (hv : v ∈ B.orthogonal W) :
    projOfRestrict hBs W hW v = 0 := Submodule.projection_apply_of_mem_right _ hv

@[simp] theorem orthProjOfRestrict_apply_of_mem_orthogonal {v : V}
    (hv : v ∈ B.orthogonal W) :
    orthProjOfRestrict hBs W hW v = v := Submodule.projection_apply_of_mem_left _ hv

@[simp] theorem orthProjOfRestrict_apply_of_mem {v : V} (hv : v ∈ W) :
    orthProjOfRestrict hBs W hW v = 0 := Submodule.projection_apply_of_mem_right _ hv

@[simp] theorem projOfRestrict_idem (v : V) :
    projOfRestrict hBs W hW (projOfRestrict hBs W hW v) = projOfRestrict hBs W hW v :=
  projOfRestrict_apply_of_mem (projOfRestrict_mem v)

@[simp] theorem orthProjOfRestrict_idem (v : V) :
    orthProjOfRestrict hBs W hW (orthProjOfRestrict hBs W hW v) =
      orthProjOfRestrict hBs W hW v :=
  orthProjOfRestrict_apply_of_mem_orthogonal (orthProjOfRestrict_mem v)

theorem apply_projOfRestrict_left (v : V) {w : V} (hw : w ∈ W) :
    B (projOfRestrict hBs W hW v) w = B v w := by
  have hzero : B (orthProjOfRestrict hBs W hW v) w = 0 :=
    hBs.isRefl.eq_zero (orthProjOfRestrict_mem v w hw)
  have hsum : v = projOfRestrict hBs W hW v + orthProjOfRestrict hBs W hW v :=
    (projOfRestrict_add_orthProjOfRestrict v).symm
  conv_rhs => rw [hsum, map_add, LinearMap.add_apply, hzero, add_zero]

theorem apply_projOfRestrict_right {w : V} (hw : w ∈ W) (v : V) :
    B w (projOfRestrict hBs W hW v) = B w v := by
  rw [hBs.eq w, apply_projOfRestrict_left v hw, hBs.eq]

theorem apply_orthProjOfRestrict_left (v : V) {ξ : V} (hξ : ξ ∈ B.orthogonal W) :
    B (orthProjOfRestrict hBs W hW v) ξ = B v ξ := by
  have hzero : B (projOfRestrict hBs W hW v) ξ = 0 := hξ _ (projOfRestrict_mem v)
  have hsum : v = projOfRestrict hBs W hW v + orthProjOfRestrict hBs W hW v :=
    (projOfRestrict_add_orthProjOfRestrict v).symm
  conv_rhs => rw [hsum, map_add, LinearMap.add_apply, hzero, zero_add]

theorem apply_orthProjOfRestrict_right {ξ : V} (hξ : ξ ∈ B.orthogonal W) (v : V) :
    B ξ (orthProjOfRestrict hBs W hW v) = B ξ v := by
  rw [hBs.eq ξ, apply_orthProjOfRestrict_left v hξ, hBs.eq]

theorem eq_projOfRestrict_and_orthProjOfRestrict_of_add_eq {v u η : V}
    (hu : u ∈ W) (hη : η ∈ B.orthogonal W) (hsum : u + η = v) :
    u = projOfRestrict hBs W hW v ∧ η = orthProjOfRestrict hBs W hW v := by
  have hp : projOfRestrict hBs W hW v = u := by
    rw [← hsum, map_add, projOfRestrict_apply_of_mem hu,
      projOfRestrict_apply_of_mem_orthogonal hη, add_zero]
  have hq : orthProjOfRestrict hBs W hW v = η := by
    rw [← hsum, map_add, orthProjOfRestrict_apply_of_mem hu,
      orthProjOfRestrict_apply_of_mem_orthogonal hη, zero_add]
  exact ⟨hp.symm, hq.symm⟩

theorem eq_projOfRestrict_iff {v u : V} :
    u = projOfRestrict hBs W hW v ↔ u ∈ W ∧ ∀ w ∈ W, B u w = B v w := by
  refine ⟨fun h ↦ ⟨h ▸ projOfRestrict_mem v, fun w hw ↦ h ▸ apply_projOfRestrict_left v hw⟩, ?_⟩
  rintro ⟨hu, hpair⟩
  have hzero : ∀ w : W, (B.restrict W) ⟨projOfRestrict hBs W hW v - u,
      W.sub_mem (projOfRestrict_mem v) hu⟩ w = 0 := fun ⟨w, hw⟩ ↦ by
    change B (projOfRestrict hBs W hW v - u) w = 0
    rw [map_sub, LinearMap.sub_apply, apply_projOfRestrict_left v hw, hpair w hw, sub_self]
  exact (sub_eq_zero.mp (congrArg Subtype.val (hW.1 _ hzero))).symm

theorem eq_orthProjOfRestrict_iff (hB : B.Nondegenerate) {v η : V} :
    η = orthProjOfRestrict hBs W hW v ↔
      η ∈ B.orthogonal W ∧ ∀ ξ ∈ B.orthogonal W, B η ξ = B v ξ := by
  refine ⟨fun h ↦ ⟨h ▸ orthProjOfRestrict_mem v, fun ξ hξ ↦ h ▸ apply_orthProjOfRestrict_left v hξ⟩,
    ?_⟩
  rintro ⟨hη, hpair⟩
  have hnd := nondegenerate_restrict_orthogonal hBs hB W hW
  have hzero : ∀ ξ : B.orthogonal W, (B.restrict (B.orthogonal W))
      ⟨orthProjOfRestrict hBs W hW v - η,
        (B.orthogonal W).sub_mem (orthProjOfRestrict_mem v) hη⟩ ξ = 0 := fun ⟨ξ, hξ⟩ ↦ by
    change B (orthProjOfRestrict hBs W hW v - η) ξ = 0
    rw [map_sub, LinearMap.sub_apply, apply_orthProjOfRestrict_left v hξ, hpair ξ hξ, sub_self]
  exact (sub_eq_zero.mp (congrArg Subtype.val (hnd.1 _ hzero))).symm

private lemma prod_restrict_orthogonal_equiv (hBs : B.IsSymm) (W : Submodule ℝ V)
    (hW : (B.restrict W).Nondegenerate) :
    QuadraticMap.Equivalent
      ((B.restrict W).toQuadraticMap.prod (B.restrict (B.orthogonal W)).toQuadraticMap)
      B.toQuadraticMap := by
  let hc := B.isCompl_orthogonal_of_restrict_nondegenerate hBs.isRefl hW
  refine ⟨⟨Submodule.prodEquivOfIsCompl W (B.orthogonal W) hc, fun p ↦ ?_⟩⟩
  change B (p.1 + p.2 : V) (p.1 + p.2 : V) = B p.1 p.1 + B p.2 p.2
  have h12 : B (p.1 : V) (p.2 : V) = 0 := p.2.property p.1 p.1.property
  have h21 : B (p.2 : V) (p.1 : V) = 0 := hBs.isRefl.eq_zero h12
  simp only [map_add, LinearMap.add_apply, h12, h21, add_zero, zero_add]

/-- Orthogonal signature additivity (positive inertia index). -/
theorem sigPos_add_sigPos_orthogonal (hBs : B.IsSymm) (W : Submodule ℝ V)
    (hW : (B.restrict W).Nondegenerate) :
    sigPos B.toQuadraticMap =
      sigPos (B.restrict W).toQuadraticMap +
        sigPos (B.restrict (B.orthogonal W)).toQuadraticMap := by
  rw [← (prod_restrict_orthogonal_equiv hBs W hW).sigPos_eq, QuadraticForm.sigPos_prod]

/-- Orthogonal signature additivity (negative inertia index). -/
theorem sigNeg_add_sigNeg_orthogonal (hBs : B.IsSymm) (W : Submodule ℝ V)
    (hW : (B.restrict W).Nondegenerate) :
    sigNeg B.toQuadraticMap =
      sigNeg (B.restrict W).toQuadraticMap +
        sigNeg (B.restrict (B.orthogonal W)).toQuadraticMap := by
  rw [← (prod_restrict_orthogonal_equiv hBs W hW).sigNeg_eq, QuadraticForm.sigNeg_prod]

omit [FiniteDimensional ℝ V] in
/-- An isometric linear map `L : U →ₗ[ℝ] V` into `(V, B_V)` from a nondegenerate `(U, B_U)` is
injective and `B_V` restricts to a nondegenerate form on `LinearMap.range L`. -/
theorem nondegenerate_restrict_range_of_isometry {U : Type*} [AddCommGroup U] [Module ℝ U]
    {B_U : LinearMap.BilinForm ℝ U} (hBU : B_U.Nondegenerate) {B_V : LinearMap.BilinForm ℝ V}
    (L : U →ₗ[ℝ] V) (hL : ∀ u₁ u₂, B_V (L u₁) (L u₂) = B_U u₁ u₂) :
    Injective L ∧ (B_V.restrict (LinearMap.range L)).Nondegenerate := by
  have hinj : Injective L := fun u₁ u₂ hu ↦ sub_eq_zero.mp <| hBU.1 _ fun w ↦ by
    rw [← hL, map_sub, sub_eq_zero.mpr hu, map_zero, LinearMap.zero_apply]
  refine ⟨hinj, ⟨?_, ?_⟩⟩
  · rintro ⟨_, u, rfl⟩ h
    apply Subtype.ext
    have hu0 : u = 0 := hBU.1 u fun w ↦ by
      have hw := h ⟨L w, w, rfl⟩; change B_V (L u) (L w) = 0 at hw; rwa [hL] at hw
    simp [hu0]
  · rintro ⟨_, u, rfl⟩ h
    apply Subtype.ext
    have hu0 : u = 0 := hBU.2 u fun w ↦ by
      have hw := h ⟨L w, w, rfl⟩; change B_V (L w) (L u) = 0 at hw; rwa [hL] at hw
    simp [hu0]

end SubspaceSplitting

end LinearMap.BilinForm

/-! ### 2. Pseudo-Riemannian Immersions, Pullback Metrics, and Bundle Splittings -/

namespace PseudoRiemannianGeometry

open TauCeti.Manifold

section ImmersionDefs

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]

/-- A smooth map `f : M → N` is a **pseudo-Riemannian isometric immersion** from `(M, g_M)` to
`(N, g_N)` if `f` is `C^∞` and `df_x` preserves the metric pairing at every point `x : M`. -/
structure IsPseudoRiemannianImmersion
    (g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M))
    (g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)) (f : M → N) : Prop where
  /-- The map is smooth. -/
  contMDiff : ContMDiff I_M I_N ∞ f
  /-- Its differential preserves the metric pairing at every point. -/
  apply_mfderiv (x : M) (u v : TangentSpace I_M x) :
    g_N (f x) (mfderiv I_M I_N f x u) (mfderiv I_M I_N f x v) = g_M x u v

/-- A smooth map `f : M → N` is a **pseudo-Riemannian isometric embedding** if it is a
pseudo-Riemannian isometric immersion and a topological embedding. -/
structure IsPseudoRiemannianEmbedding
    (g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M))
    (g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)) (f : M → N) : Prop where
  /-- The underlying map is a pseudo-Riemannian isometric immersion. -/
  isPseudoRiemannianImmersion : IsPseudoRiemannianImmersion g_M g_N f
  /-- The map is a topological embedding. -/
  isEmbedding : Topology.IsEmbedding f

variable {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
  {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {f : M → N}

theorem isPseudoRiemannianImmersion_def :
    IsPseudoRiemannianImmersion g_M g_N f ↔
      ContMDiff I_M I_N ∞ f ∧ ∀ (x : M) (u v : TangentSpace I_M x),
        g_N (f x) (mfderiv I_M I_N f x u) (mfderiv I_M I_N f x v) = g_M x u v :=
  ⟨fun h ↦ ⟨h.contMDiff, h.apply_mfderiv⟩, fun h ↦ ⟨h.1, h.2⟩⟩

@[grind =] theorem isPseudoRiemannianImmersion_iff :
    IsPseudoRiemannianImmersion g_M g_N f ↔
      ContMDiff I_M I_N ∞ f ∧ ∀ (x : M) (u v : TangentSpace I_M x),
        g_N (f x) (mfderiv I_M I_N f x u) (mfderiv I_M I_N f x v) = g_M x u v :=
  isPseudoRiemannianImmersion_def

theorem isPseudoRiemannianEmbedding_def :
    IsPseudoRiemannianEmbedding g_M g_N f ↔
      IsPseudoRiemannianImmersion g_M g_N f ∧ Topology.IsEmbedding f :=
  ⟨fun h ↦ ⟨h.isPseudoRiemannianImmersion, h.isEmbedding⟩, fun h ↦ ⟨h.1, h.2⟩⟩

@[grind =] theorem isPseudoRiemannianEmbedding_iff :
    IsPseudoRiemannianEmbedding g_M g_N f ↔
      IsPseudoRiemannianImmersion g_M g_N f ∧ Topology.IsEmbedding f :=
  isPseudoRiemannianEmbedding_def

namespace IsPseudoRiemannianImmersion

theorem mdifferentiable (hf : IsPseudoRiemannianImmersion g_M g_N f) :
    MDifferentiable I_M I_N f := hf.contMDiff.mdifferentiable (by simp)

theorem mdifferentiableAt (hf : IsPseudoRiemannianImmersion g_M g_N f) (x : M) :
    MDifferentiableAt I_M I_N f x := hf.mdifferentiable x

theorem mfderiv_injective (hf : IsPseudoRiemannianImmersion g_M g_N f) (x : M) :
    Injective (mfderiv I_M I_N f x) := fun u v huv ↦ sub_eq_zero.mp <|
  (g_M.nondegenerate x).1 (u - v) fun w ↦ by
    change g_M x (u - v) w = 0
    rw [← hf.apply_mfderiv x, map_sub, huv, sub_self, map_zero, zero_apply]

theorem nondegenerate_restrict_range
    (hf : IsPseudoRiemannianImmersion g_M g_N f) (x : M) :
    ((g_N (f x)).toBilinForm.restrict
      (LinearMap.range (mfderiv I_M I_N f x).toLinearMap)).Nondegenerate :=
  (LinearMap.BilinForm.nondegenerate_restrict_range_of_isometry (g_M.nondegenerate x)
    (mfderiv I_M I_N f x).toLinearMap (hf.apply_mfderiv x)).2

theorem isImmersion [FiniteDimensional ℝ E_N] [I_M.Boundaryless] [I_N.Boundaryless]
    (hf : IsPseudoRiemannianImmersion g_M g_N f) : Manifold.IsImmersion I_M I_N ∞ f :=
  _root_.ContMDiff.isImmersion_of_injective_mfderiv hf.contMDiff (by simp) hf.mfderiv_injective

theorem id (g : ContMDiffNondegenerateMetric (I := I_M) (M := M)) :
    IsPseudoRiemannianImmersion g g id where
  contMDiff := contMDiff_id
  apply_mfderiv x u v := by simp [mfderiv_id]

theorem comp {E_P H_P P : Type*} [NormedAddCommGroup E_P] [NormedSpace ℝ E_P]
    [TopologicalSpace H_P] {I_P : ModelWithCorners ℝ E_P H_P} [TopologicalSpace P]
    [ChartedSpace H_P P] [IsManifold I_P ∞ P]
    {g_P : ContMDiffNondegenerateMetric (I := I_P) (M := P)} {h : N → P}
    (hh : IsPseudoRiemannianImmersion g_N g_P h)
    (hf : IsPseudoRiemannianImmersion g_M g_N f) :
    IsPseudoRiemannianImmersion g_M g_P (h ∘ f) where
  contMDiff := hh.contMDiff.comp hf.contMDiff
  apply_mfderiv x u v := by
    rw [mfderiv_comp_apply x (hh.mdifferentiableAt (f x)) (hf.mdifferentiableAt x) u,
      mfderiv_comp_apply x (hh.mdifferentiableAt (f x)) (hf.mdifferentiableAt x) v,
      Function.comp_apply, hh.apply_mfderiv, hf.apply_mfderiv]

theorem signature_eq_add_normal [FiniteDimensional ℝ E_N]
    (hf : IsPseudoRiemannianImmersion g_M g_N f) (x : M) :
    let W := LinearMap.range (mfderiv I_M I_N f x).toLinearMap
    (g_N.signature (f x)).1 = (g_M.signature x).1 +
        sigPos ((g_N (f x)).toBilinForm.restrict
          ((g_N (f x)).toBilinForm.orthogonal W)).toQuadraticMap ∧
      (g_N.signature (f x)).2 = (g_M.signature x).2 +
        sigNeg ((g_N (f x)).toBilinForm.restrict
          ((g_N (f x)).toBilinForm.orthogonal W)).toQuadraticMap := by
  intro W
  have hndW := hf.nondegenerate_restrict_range x
  let e : TangentSpace I_M x ≃ₗ[ℝ] W :=
    LinearEquiv.ofInjective (mfderiv I_M I_N f x).toLinearMap (hf.mfderiv_injective x)
  have heq : QuadraticMap.Equivalent (g_M x).toBilinForm.toQuadraticMap
      ((g_N (f x)).toBilinForm.restrict W).toQuadraticMap :=
    ⟨⟨e, fun u ↦ by
      change (g_N (f x)) (mfderiv I_M I_N f x u) (mfderiv I_M I_N f x u) = g_M x u u
      exact hf.apply_mfderiv x u u⟩⟩
  have hp := LinearMap.BilinForm.sigPos_add_sigPos_orthogonal (g_N.symm (f x)) W hndW
  have hn := LinearMap.BilinForm.sigNeg_add_sigNeg_orthogonal (g_N.symm (f x)) W hndW
  rw [← heq.sigPos_eq] at hp; rw [← heq.sigNeg_eq] at hn
  rw [ContMDiffNondegenerateMetric.signature_fst, ContMDiffNondegenerateMetric.signature_fst,
    ContMDiffNondegenerateMetric.signature_snd, ContMDiffNondegenerateMetric.signature_snd]
  exact ⟨hp, hn⟩

theorem signature_le [FiniteDimensional ℝ E_N]
    (hf : IsPseudoRiemannianImmersion g_M g_N f) (x : M) :
    (g_M.signature x).1 ≤ (g_N.signature (f x)).1 ∧
      (g_M.signature x).2 ≤ (g_N.signature (f x)).2 := by
  obtain ⟨h1, h2⟩ := hf.signature_eq_add_normal x
  exact ⟨by omega, by omega⟩

end IsPseudoRiemannianImmersion

theorem isPseudoRiemannianImmersion_of_isLocalIsometry (hf : g_M.IsLocalIsometry g_N f) :
    IsPseudoRiemannianImmersion g_M g_N f := ⟨hf.contMDiff, hf.apply_mfderiv⟩

theorem IsPseudoRiemannianEmbedding.isSmoothEmbedding [FiniteDimensional ℝ E_N]
    [I_M.Boundaryless] [I_N.Boundaryless] (hf : IsPseudoRiemannianEmbedding g_M g_N f) :
    IsSmoothEmbedding I_M I_N ∞ f :=
  ⟨hf.isPseudoRiemannianImmersion.isImmersion, hf.isEmbedding⟩

theorem IsPseudoRiemannianEmbedding.id (g : ContMDiffNondegenerateMetric (I := I_M) (M := M)) :
    IsPseudoRiemannianEmbedding g g id :=
  ⟨IsPseudoRiemannianImmersion.id g, Topology.IsEmbedding.id⟩

theorem IsPseudoRiemannianEmbedding.comp {E_P H_P P : Type*} [NormedAddCommGroup E_P]
    [NormedSpace ℝ E_P] [TopologicalSpace H_P] {I_P : ModelWithCorners ℝ E_P H_P}
    [TopologicalSpace P] [ChartedSpace H_P P] [IsManifold I_P ∞ P]
    {g_P : ContMDiffNondegenerateMetric (I := I_P) (M := P)} {h : N → P}
    (hh : IsPseudoRiemannianEmbedding g_N g_P h)
    (hf : IsPseudoRiemannianEmbedding g_M g_N f) :
    IsPseudoRiemannianEmbedding g_M g_P (h ∘ f) :=
  ⟨hh.isPseudoRiemannianImmersion.comp hf.isPseudoRiemannianImmersion,
    hh.isEmbedding.comp hf.isEmbedding⟩

/-! ### 2a. Pullback Nondegenerate Metric and Bundle Projections -/

variable (I_M) in
/-- Pullback bilinear form `(f^* g_N)_x(u, v) = g_N(f x)(df_x u, df_x v)` at `x : M`. -/
def pullbackBilin
    (g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)) (f : M → N) (x : M) :
    TangentSpace I_M x →L[ℝ] TangentSpace I_M x →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (mfderiv I_M I_N f x)).comp
    ((g_N (f x)).comp (mfderiv I_M I_N f x))

omit [IsManifold I_M ∞ M] in
@[simp, grind =] theorem pullbackBilin_apply
    (g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N))
    (f : M → N) (x : M) (u v : TangentSpace I_M x) :
    pullbackBilin I_M g_N f x u v = g_N (f x) (mfderiv I_M I_N f x u) (mfderiv I_M I_N f x v) := by
  rfl

omit [IsManifold I_M ∞ M] in
theorem pullbackBilin_isSymm (g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N))
    (f : M → N) (x : M) : (pullbackBilin I_M g_N f x).toBilinForm.IsSymm :=
  ⟨fun u v ↦ g_N.apply_comm (f x) (mfderiv I_M I_N f x u) (mfderiv I_M I_N f x v)⟩

/-- Smoothness of `pullbackBilin I_M g_N f` as a section of `Hom(TM, T*M)`. -/
theorem contMDiff_pullbackBilin
    (g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)) {f : M → N}
    (hf : ContMDiff I_M I_N ∞ f) :
    ContMDiff I_M (I_M.prod 𝓘(ℝ, E_M →L[ℝ] E_M →L[ℝ] ℝ)) ∞
      (fun x : M ↦ TotalSpace.mk' (E_M →L[ℝ] E_M →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I_M y →L[ℝ] TangentSpace I_M y →L[ℝ] ℝ)
        x (pullbackBilin I_M g_N f x)) := fun x₀ ↦ by
  have : IsManifold I_M 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I_N 1 N := IsManifold.of_le (n := ∞) (by simp)
  exact Bundle.contMDiffAt_bilinearForm_pullback (I := I_M) (J := I_N)
    (g_N.contMDiff (f x₀)) (by simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using hf x₀)

variable (I_M) in
/-- **Pullback nondegenerate metric**: if `f : M → N` is smooth and `(f^* g_N)_x` is nondegenerate
at every `x : M`, then `f^* g_N` is a `ContMDiffNondegenerateMetric` on `M` making `f` a
pseudo-Riemannian isometric immersion. -/
@[expose] def pullback
    (g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)) (f : M → N)
    (hf : ContMDiff I_M I_N ∞ f)
    (hnd : ∀ x : M, (pullbackBilin I_M g_N f x).toBilinForm.Nondegenerate) :
    ContMDiffNondegenerateMetric (I := I_M) (M := M) where
  toContMDiffSection := ⟨pullbackBilin I_M g_N f, contMDiff_pullbackBilin g_N hf⟩
  symm x := pullbackBilin_isSymm g_N f x
  nondegenerate x := hnd x

@[simp] theorem pullback_apply
    (g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)) (f : M → N)
    (hf : ContMDiff I_M I_N ∞ f)
    (hnd : ∀ x : M, (pullbackBilin I_M g_N f x).toBilinForm.Nondegenerate)
    (x : M) (u v : TangentSpace I_M x) :
    pullback I_M g_N f hf hnd x u v =
      g_N (f x) (mfderiv I_M I_N f x u) (mfderiv I_M I_N f x v) := by rfl

theorem isPseudoRiemannianImmersion_pullback
    (g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)) (f : M → N)
    (hf : ContMDiff I_M I_N ∞ f)
    (hnd : ∀ x : M, (pullbackBilin I_M g_N f x).toBilinForm.Nondegenerate) :
    IsPseudoRiemannianImmersion (pullback I_M g_N f hf hnd) g_N f where
  contMDiff := hf
  apply_mfderiv _ _ _ := rfl

section BundleProjections

/-- The **tangential retraction** `P_x : T_{f(x)} N →L[ℝ] T_x M` characterized by
`g_M x (P_x w) u = g_N (f x) w (df_x u)`. -/
def tangentRetract
    (g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M))
    (g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)) (f : M → N) (x : M) :
    TangentSpace I_N (f x) →L[ℝ] TangentSpace I_M x :=
  (g_M x).inverse.comp ((ContinuousLinearMap.precomp ℝ (mfderiv I_M I_N f x)).comp (g_N (f x)))

/-- The **tangential projection** `π^⊤_x : T_{f(x)} N →L[ℝ] T_{f(x)} N` onto `df_x(T_x M)`. -/
def tangentProj
    (g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M))
    (g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)) (f : M → N) (x : M) :
    TangentSpace I_N (f x) →L[ℝ] TangentSpace I_N (f x) :=
  (mfderiv I_M I_N f x).comp (tangentRetract g_M g_N f x)

/-- The **normal projection** `π^⊥_x : T_{f(x)} N →L[ℝ] T_{f(x)} N` onto `(df_x(T_x M))^⊥`. -/
def normalProj
    (g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M))
    (g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)) (f : M → N) (x : M) :
    TangentSpace I_N (f x) →L[ℝ] TangentSpace I_N (f x) :=
  ContinuousLinearMap.id ℝ (TangentSpace I_N (f x)) - tangentProj g_M g_N f x

variable
  {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
  {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {f : M → N}

theorem tangentRetract_def (x : M) :
    tangentRetract g_M g_N f x =
      (g_M x).inverse.comp
        ((ContinuousLinearMap.precomp ℝ (mfderiv I_M I_N f x)).comp (g_N (f x))) := by rfl

theorem tangentProj_def (x : M) :
    tangentProj g_M g_N f x = (mfderiv I_M I_N f x).comp (tangentRetract g_M g_N f x) := by rfl

theorem normalProj_def (x : M) :
    normalProj g_M g_N f x =
      ContinuousLinearMap.id ℝ (TangentSpace I_N (f x)) - tangentProj g_M g_N f x := by rfl

theorem tangentProj_add_normalProj (x : M) (w : TangentSpace I_N (f x)) :
    tangentProj g_M g_N f x w + normalProj g_M g_N f x w = w := by
  rw [normalProj_def, sub_apply, ContinuousLinearMap.id_apply, add_sub_cancel]

theorem tangentProj_mem_range (x : M) (w : TangentSpace I_N (f x)) :
    tangentProj g_M g_N f x w ∈ LinearMap.range (mfderiv I_M I_N f x).toLinearMap :=
  ⟨tangentRetract g_M g_N f x w, by rw [tangentProj_def, ContinuousLinearMap.comp_apply]; rfl⟩

variable [FiniteDimensional ℝ E_M]

@[simp, grind =] theorem apply_tangentRetract (x : M) (w : TangentSpace I_N (f x))
    (u : TangentSpace I_M x) :
    g_M x (tangentRetract g_M g_N f x w) u = g_N (f x) w (mfderiv I_M I_N f x u) := by
  rw [tangentRetract_def, ContinuousLinearMap.comp_apply, g_M.inverse_apply, g_M.apply_sharp_apply]
  rfl

theorem apply_tangentRetract_right (x : M) (u : TangentSpace I_M x)
    (w : TangentSpace I_N (f x)) :
    g_M x u (tangentRetract g_M g_N f x w) = g_N (f x) (mfderiv I_M I_N f x u) w := by
  rw [g_M.apply_comm, apply_tangentRetract, g_N.apply_comm]

@[simp] theorem tangentRetract_mfderiv (hf : IsPseudoRiemannianImmersion g_M g_N f)
    (x : M) (v : TangentSpace I_M x) :
    tangentRetract g_M g_N f x (mfderiv I_M I_N f x v) = v := by
  refine sub_eq_zero.mp ((g_M.nondegenerate x).1 _ fun u ↦ ?_)
  change g_M x (tangentRetract g_M g_N f x (mfderiv I_M I_N f x v) - v) u = 0
  rw [map_sub, sub_apply, apply_tangentRetract, hf.apply_mfderiv, sub_self]

@[simp] theorem tangentProj_apply_mfderiv (hf : IsPseudoRiemannianImmersion g_M g_N f)
    (x : M) (v : TangentSpace I_M x) :
    tangentProj g_M g_N f x (mfderiv I_M I_N f x v) = mfderiv I_M I_N f x v := by
  rw [tangentProj_def, ContinuousLinearMap.comp_apply, tangentRetract_mfderiv hf]

@[simp] theorem normalProj_apply_mfderiv (hf : IsPseudoRiemannianImmersion g_M g_N f)
    (x : M) (v : TangentSpace I_M x) :
    normalProj g_M g_N f x (mfderiv I_M I_N f x v) = 0 := by
  rw [normalProj_def, sub_apply, ContinuousLinearMap.id_apply, tangentProj_apply_mfderiv hf,
    sub_self]

theorem tangentProj_apply_of_mem_range (hf : IsPseudoRiemannianImmersion g_M g_N f)
    {x : M} {w : TangentSpace I_N (f x)}
    (hw : w ∈ LinearMap.range (mfderiv I_M I_N f x).toLinearMap) :
    tangentProj g_M g_N f x w = w := by
  rcases hw with ⟨v, rfl⟩; exact tangentProj_apply_mfderiv hf x v

theorem normalProj_apply_of_mem_range (hf : IsPseudoRiemannianImmersion g_M g_N f)
    {x : M} {w : TangentSpace I_N (f x)}
    (hw : w ∈ LinearMap.range (mfderiv I_M I_N f x).toLinearMap) :
    normalProj g_M g_N f x w = 0 := by
  rcases hw with ⟨v, rfl⟩; exact normalProj_apply_mfderiv hf x v

@[simp] theorem tangentProj_idem (hf : IsPseudoRiemannianImmersion g_M g_N f)
    (x : M) (w : TangentSpace I_N (f x)) :
    tangentProj g_M g_N f x (tangentProj g_M g_N f x w) = tangentProj g_M g_N f x w :=
  tangentProj_apply_of_mem_range hf (tangentProj_mem_range x w)

theorem tangentRetract_apply_of_mem_orthogonal (x : M) {ξ : TangentSpace I_N (f x)}
    (hξ : ξ ∈ (g_N (f x)).toBilinForm.orthogonal
      (LinearMap.range (mfderiv I_M I_N f x).toLinearMap)) :
    tangentRetract g_M g_N f x ξ = 0 := by
  refine (g_M.nondegenerate x).1 _ fun u ↦ ?_
  change g_M x (tangentRetract g_M g_N f x ξ) u = 0
  rw [apply_tangentRetract, g_N.apply_comm]
  exact hξ (mfderiv I_M I_N f x u) ⟨u, rfl⟩

theorem tangentProj_apply_of_mem_orthogonal (x : M) {ξ : TangentSpace I_N (f x)}
    (hξ : ξ ∈ (g_N (f x)).toBilinForm.orthogonal
      (LinearMap.range (mfderiv I_M I_N f x).toLinearMap)) :
    tangentProj g_M g_N f x ξ = 0 := by
  rw [tangentProj_def, ContinuousLinearMap.comp_apply,
    tangentRetract_apply_of_mem_orthogonal x hξ, map_zero]

theorem normalProj_apply_of_mem_orthogonal (x : M) {ξ : TangentSpace I_N (f x)}
    (hξ : ξ ∈ (g_N (f x)).toBilinForm.orthogonal
      (LinearMap.range (mfderiv I_M I_N f x).toLinearMap)) :
    normalProj g_M g_N f x ξ = ξ := by
  rw [normalProj_def, sub_apply, ContinuousLinearMap.id_apply,
    tangentProj_apply_of_mem_orthogonal x hξ, sub_zero]

theorem apply_normalProj_mfderiv_eq_zero (hf : IsPseudoRiemannianImmersion g_M g_N f)
    (x : M) (w : TangentSpace I_N (f x)) (u : TangentSpace I_M x) :
    g_N (f x) (normalProj g_M g_N f x w) (mfderiv I_M I_N f x u) = 0 := by
  rw [normalProj_def, sub_apply, ContinuousLinearMap.id_apply, map_sub, sub_apply,
    tangentProj_def, ContinuousLinearMap.comp_apply, hf.apply_mfderiv, apply_tangentRetract,
    sub_self]

theorem apply_mfderiv_normalProj_eq_zero (hf : IsPseudoRiemannianImmersion g_M g_N f)
    (x : M) (u : TangentSpace I_M x) (w : TangentSpace I_N (f x)) :
    g_N (f x) (mfderiv I_M I_N f x u) (normalProj g_M g_N f x w) = 0 := by
  rw [g_N.apply_comm, apply_normalProj_mfderiv_eq_zero hf]

theorem normalProj_mem_orthogonal (hf : IsPseudoRiemannianImmersion g_M g_N f)
    (x : M) (w : TangentSpace I_N (f x)) :
    normalProj g_M g_N f x w ∈ (g_N (f x)).toBilinForm.orthogonal
      (LinearMap.range (mfderiv I_M I_N f x).toLinearMap) := by
  rintro _ ⟨u, rfl⟩; exact apply_mfderiv_normalProj_eq_zero hf x u w

@[simp] theorem normalProj_idem (hf : IsPseudoRiemannianImmersion g_M g_N f)
    (x : M) (w : TangentSpace I_N (f x)) :
    normalProj g_M g_N f x (normalProj g_M g_N f x w) = normalProj g_M g_N f x w :=
  normalProj_apply_of_mem_orthogonal x (normalProj_mem_orthogonal hf x w)

theorem apply_tangentProj_left (hf : IsPseudoRiemannianImmersion g_M g_N f)
    (x : M) (w : TangentSpace I_N (f x)) (u : TangentSpace I_M x) :
    g_N (f x) (tangentProj g_M g_N f x w) (mfderiv I_M I_N f x u) =
      g_N (f x) w (mfderiv I_M I_N f x u) := by
  rw [tangentProj_def, ContinuousLinearMap.comp_apply, hf.apply_mfderiv, apply_tangentRetract]

theorem apply_tangentProj_comm (x : M) (w₁ w₂ : TangentSpace I_N (f x)) :
    g_N (f x) (tangentProj g_M g_N f x w₁) w₂ = g_N (f x) w₁ (tangentProj g_M g_N f x w₂) := by
  have h1 : g_N (f x) (tangentProj g_M g_N f x w₁) w₂ =
      g_M x (tangentRetract g_M g_N f x w₁) (tangentRetract g_M g_N f x w₂) := by
    rw [tangentProj_def, ContinuousLinearMap.comp_apply, ← apply_tangentRetract_right]
  have h2 : g_N (f x) w₁ (tangentProj g_M g_N f x w₂) =
      g_M x (tangentRetract g_M g_N f x w₁) (tangentRetract g_M g_N f x w₂) := by
    rw [tangentProj_def, ContinuousLinearMap.comp_apply, ← apply_tangentRetract]
  exact h1.trans h2.symm

theorem apply_normalProj_comm (x : M) (w₁ w₂ : TangentSpace I_N (f x)) :
    g_N (f x) (normalProj g_M g_N f x w₁) w₂ = g_N (f x) w₁ (normalProj g_M g_N f x w₂) := by
  simp only [normalProj_def, sub_apply, ContinuousLinearMap.id_apply, map_sub,
    apply_tangentProj_comm]

theorem tangentProj_eq_projOfRestrict [FiniteDimensional ℝ E_N]
    (hf : IsPseudoRiemannianImmersion g_M g_N f) (x : M) (w : TangentSpace I_N (f x)) :
    tangentProj g_M g_N f x w =
      LinearMap.BilinForm.projOfRestrict (g_N.symm (f x))
        (LinearMap.range (mfderiv I_M I_N f x).toLinearMap)
        (hf.nondegenerate_restrict_range x) w := by
  refine (LinearMap.BilinForm.eq_projOfRestrict_iff).mpr ⟨tangentProj_mem_range x w, ?_⟩
  rintro _ ⟨u, rfl⟩; exact apply_tangentProj_left hf x w u

theorem normalProj_eq_orthProjOfRestrict [FiniteDimensional ℝ E_N]
    (hf : IsPseudoRiemannianImmersion g_M g_N f) (x : M) (w : TangentSpace I_N (f x)) :
    normalProj g_M g_N f x w =
      LinearMap.BilinForm.orthProjOfRestrict (g_N.symm (f x))
        (LinearMap.range (mfderiv I_M I_N f x).toLinearMap)
        (hf.nondegenerate_restrict_range x) w := by
  refine (LinearMap.BilinForm.eq_orthProjOfRestrict_iff (g_N.nondegenerate (f x))).mpr
    ⟨normalProj_mem_orthogonal hf x w, fun ξ hξ ↦ ?_⟩
  have hzero : (g_N (f x)).toBilinForm (tangentProj g_M g_N f x w) ξ = 0 :=
    hξ _ (tangentProj_mem_range x w)
  have hsum : w = tangentProj g_M g_N f x w + normalProj g_M g_N f x w :=
    (tangentProj_add_normalProj x w).symm
  change g_N (f x) (normalProj g_M g_N f x w) ξ = g_N (f x) w ξ
  conv_rhs => rw [hsum, map_add, add_apply, show g_N (f x) _ ξ = 0 from hzero, zero_add]

/-- Applying `tangentRetract g_M g_N fc` to any smooth section `s` of `fc *ᵖ TN` yields a
smooth tangent vector field on `M`. -/
theorem contMDiffOn_tangentRetract_apply
    (g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M))
    (g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N))
    (fc : C^∞⟮I_M, M; I_N, N⟯) {U : Set M} (hU : IsOpen U)
    {s : Π x : M, ((fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) x}
    (hs : ContMDiffOn I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
      (fun x ↦ TotalSpace.mk' E_N (E := (fc : M → N) *ᵖ (TangentSpace I_N : N → Type _))
        x (s x)) U) :
    CMDiff[U] ∞ (T% (fun x ↦ tangentRetract g_M g_N fc x (s x))) := by
  have : IsManifold I_M (∞ + 1) M := by simpa using ‹IsManifold I_M ∞ M›
  have : IsManifold I_N (∞ + 1) N := by simpa using ‹IsManifold I_N ∞ N›
  have : ContMDiffVectorBundle ∞ E_M (TangentSpace I_M : M → Type _) I_M :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle ∞ E_N (TangentSpace I_N : N → Type _) I_N :=
    TangentBundle.contMDiffVectorBundle
  have hcov : ContMDiffOn I_M (I_M.prod 𝓘(ℝ, E_M →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E_M →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I_M y →L[ℝ] ℝ) x
        ((g_N (fc x) (s x)).comp (mfderiv I_M I_N fc x))) U := by
    intro x₀ hx₀
    let heM := trivializationAt E_M (TangentSpace I_M : M → Type _) x₀
    let heR := trivializationAt ℝ (Trivial M ℝ) x₀
    let W := U ∩ heM.baseSet
    have hW_open : IsOpen W := hU.inter heM.open_baseSet
    have hx₀W : x₀ ∈ W := ⟨hx₀, FiberBundle.mem_baseSet_trivializationAt' x₀⟩
    let bM := Module.finBasis ℝ E_M
    let E_frame := heM.localFrame bM
    have hE (j) : CMDiff[W] ∞ (T% (E_frame j)) :=
      (heM.contMDiffOn_localFrame_baseSet ∞ bM j).mono inter_subset_right
    have hs_lift : ContMDiffOn I_M (I_N.prod 𝓘(ℝ, E_N)) ∞
        (fun x ↦ TotalSpace.mk' E_N (fc x) (s x)) U := fun y hy ↦
      ((Bundle.Pullback.contMDiffAt_iff fc (fc.contMDiff y)).1
        ((hs y hy).contMDiffAt (hU.mem_nhds hy))).2.contMDiffWithinAt
    have hpair (j) : ContMDiffOn I_M 𝓘(ℝ) ∞
        (fun y ↦ g_N (fc y) (s y) (mfderiv I_M I_N fc y (E_frame j y))) W := by
      have hgN_f : ContMDiffOn I_M (I_N.prod 𝓘(ℝ, E_N →L[ℝ] E_N →L[ℝ] ℝ)) ∞
          (fun y ↦ TotalSpace.mk' (E_N →L[ℝ] E_N →L[ℝ] ℝ)
            (E := fun z : N ↦ TangentSpace I_N z →L[ℝ] TangentSpace I_N z →L[ℝ] ℝ)
            (fc y) (g_N (fc y))) W :=
        g_N.contMDiff.comp_contMDiffOn fc.contMDiff.contMDiffOn
      have hres := hgN_f.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial N ℝ)
        (hs_lift.mono inter_subset_left)
        ((fc.contMDiff.contMDiff_tangentMap le_rfl).comp_contMDiffOn (hE j))
      intro y hy; exact (contMDiffWithinAt_totalSpace_iff.1 (hres y hy)).2
    have hloc := contMDiffOn_hom_of_localFrame (I := I_M) (e := heM) (e' := heR)
      (n := ∞) bM (f := id) (u := W) contMDiffOn_id (fun y hy ↦ ⟨hy.2, mem_univ _⟩)
      (A := fun y ↦ (g_N (fc y) (s y)).comp (mfderiv I_M I_N fc y)) fun j y hy ↦ by
        rw [Bundle.contMDiffWithinAt_totalSpace_iff]; exact ⟨contMDiffWithinAt_id, hpair j y hy⟩
    exact (hloc x₀ hx₀W).contMDiffAt (hW_open.mem_nhds hx₀W) |>.contMDiffWithinAt
  refine (g_M.contMDiffOn_sharp le_rfl hcov).congr fun x _ ↦ ?_
  apply congrArg (TotalSpace.mk' E_M (E := TangentSpace I_M) x)
  let sx : TangentSpace I_N (fc x) := s x
  change (g_M x).inverse ((g_N (fc x) sx).comp (mfderiv I_M I_N fc x)) =
    g_M.sharp x ((g_N (fc x) sx).comp (mfderiv I_M I_N fc x))
  exact g_M.inverse_apply x ((g_N (fc x) sx).comp (mfderiv I_M I_N fc x))

/-- Applying `tangentProj g_M g_N fc` to any smooth section `s` of `fc *ᵖ TN` yields a
smooth section of `fc *ᵖ TN`. -/
theorem contMDiffOn_tangentProj_apply
    (g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M))
    (g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N))
    (fc : C^∞⟮I_M, M; I_N, N⟯) {U : Set M} (hU : IsOpen U)
    {s : Π x : M, ((fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) x}
    (hs : ContMDiffOn I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
      (fun x ↦ TotalSpace.mk' E_N (E := (fc : M → N) *ᵖ (TangentSpace I_N : N → Type _))
        x (s x)) U) :
    ContMDiffOn I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
      (fun x ↦ TotalSpace.mk' E_N (E := (fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) x
        (tangentProj g_M g_N fc x (s x))) U := by
  have : IsManifold I_M (∞ + 1) M := by simpa using ‹IsManifold I_M ∞ M›
  have htan := (fc.contMDiff.contMDiff_tangentMap le_rfl).comp_contMDiffOn
    (contMDiffOn_tangentRetract_apply g_M g_N fc hU hs)
  intro x hx
  exact ((Bundle.Pullback.contMDiffAt_iff fc (fc.contMDiff x)).2
    ⟨contMDiffAt_id, (htan x hx).contMDiffAt (hU.mem_nhds hx)⟩).contMDiffWithinAt

/-- Applying `normalProj g_M g_N fc` to any smooth section `s` of `fc *ᵖ TN` yields a
smooth section of `fc *ᵖ TN`. -/
theorem contMDiffOn_normalProj_apply
    (g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M))
    (g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N))
    (fc : C^∞⟮I_M, M; I_N, N⟯) {U : Set M} (hU : IsOpen U)
    {s : Π x : M, ((fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) x}
    (hs : ContMDiffOn I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
      (fun x ↦ TotalSpace.mk' E_N (E := (fc : M → N) *ᵖ (TangentSpace I_N : N → Type _))
        x (s x)) U) :
    ContMDiffOn I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
      (fun x ↦ TotalSpace.mk' E_N (E := (fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) x
        (normalProj g_M g_N fc x (s x))) U := by
  have : ContMDiffVectorBundle ∞ E_N ((fc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) I_M :=
    ContMDiffVectorBundle.pullback E_N (TangentSpace I_N : N → Type _) I_M fc
  exact (hs.sub_section (contMDiffOn_tangentProj_apply g_M g_N fc hU hs)).congr fun x _ ↦ rfl

end BundleProjections

end ImmersionDefs

end PseudoRiemannianGeometry
