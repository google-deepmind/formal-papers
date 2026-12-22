module

public import PaperLib.Geometry.Contact.AlmostContactMetric
public import PaperLib.Geometry.Contact.FramedMetric
public import PaperLib.Geometry.Contact.SasakianSphere
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric

import PaperLib.Geometry.Contact.SasakianCurvature
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting

/-!
# Metric Framed `f.pk`-Structures and Generalized `f.pk`-Space Forms

Metric `f.pk`-structures built on the canonical pointwise and smooth `s`-framed `φ`-structure
carriers `ContactGeometry.FramedPhiStructure` and `ContactGeometry.FramedMetricPhiStructure`
from `PaperLib.Geometry.Contact.FramedMetric`, together with Euclidean product stabilization
`M × ℝᵏ` raising the number of structure vector fields from `s` to `s + k`, generalized
`f.pk`-space forms with curvature-tensor evaluation identities along `φ`-sections and Reeb
directions, and witnesses on `ℝ³`, odd round spheres `S²ⁿ⁺¹`, and `S³ × ℝ²`.

## Main declarations
- `FramedGeometry.PointwiseFramedStructure`: alias for the canonical
  `ContactGeometry.FramedPhiStructure s V` carrier, with `toAlmostContactStructure`,
  `ofAlmostContactStructure`, and kernel/complementarity compatibility lemmas.
- `FramedGeometry.PointwiseMetricFPKStructure`: bundled metric-compatible extension of
  `ContactGeometry.FramedPhiStructure s V` with Reeb duality, skew-adjointness of `φ`, and the
  fundamental `2`-form.
- `FramedGeometry.MetricFPKStructure`: alias for the canonical smooth carrier
  `ContactGeometry.FramedMetricPhiStructure s I M`, with `ofAlmostContactMetric` (`s = 1`) and
  Euclidean product stabilization `prodEuclidean`.
- `FramedGeometry.IsGeneralizedFPKSpaceForm`: generalized `f.pk`-space form curvature equation,
  sectional/Reeb evaluations (`curvatureTensor_φ_section`, `curvatureTensor_ξ_right`,
  `curvatureTensor_ξ_ξ`), `isGeneralizedFPKSpaceForm_prodEuclidean`,
  `isGeneralizedFPKSpaceForm_of_isConstantCurvature_one`, and
  `isGeneralizedFPKSpaceForm_of_isAlphaSasakian_one_of_isConstantCurvature`.
- Witnesses: `isGeneralizedFPKSpaceForm_standardCosymplecticR3`,
  `isGeneralizedFPKSpaceForm_stdSphereSasakianStructure`, and
  `isGeneralizedFPKSpaceForm_stdSphere3_prodEuclidean2`.

## References

* Punam Gupta, Sanjay Kumar Singh, *Second Order parallel tensor on generalized f.pk-space form
  and hypersurfaces of generalized f.pk-space form*, arXiv:2010.05548 (2020) (source licensed
  under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle
open scoped ContDiff Manifold

noncomputable section

namespace FramedGeometry

/-! ### Pointwise Framed `f`-Structures -/

section PointwiseFramed

/-- Alias for the canonical pointwise `s`-framed `φ`-structure
`ContactGeometry.FramedPhiStructure s V`. -/
abbrev PointwiseFramedStructure (V : Type*) (s : ℕ) [AddCommGroup V] [Module ℝ V] : Type _ :=
  ContactGeometry.FramedPhiStructure s V

namespace PointwiseFramedStructure

variable {V : Type*} {s : ℕ} [AddCommGroup V] [Module ℝ V]

/-- Two pointwise framed `f`-structures with the same `φ`, `ξ`, and `η` are equal. -/
theorem ext {P₁ P₂ : PointwiseFramedStructure V s}
    (hφ : ∀ v, P₁.φ v = P₂.φ v) (hξ : ∀ i, P₁.ξ i = P₂.ξ i)
    (hη : ∀ i v, P₁.η i v = P₂.η i v) : P₁ = P₂ :=
  ContactGeometry.FramedPhiStructure.ext hφ hξ hη

/-- Each `1`-form `η i` annihilates the image of `φ`: `η i (φ v) = 0`. -/
theorem η_φ (P : PointwiseFramedStructure V s) (i : Fin s) (v : V) :
    P.η i (P.φ v) = 0 :=
  ContactGeometry.FramedPhiStructure.η_φ P i v

/-- The `f`-structure polynomial identity `φ³ + φ = 0`. -/
theorem φ_cube_add_φ (P : PointwiseFramedStructure V s) (v : V) :
    P.φ (P.φ (P.φ v)) + P.φ v = 0 :=
  ContactGeometry.FramedPhiStructure.φ_φ_φ_add_φ P v

/-- The characteristic vectors `ξ : Fin s → V` are linearly independent over `ℝ`. -/
theorem linearIndependent_ξ (P : PointwiseFramedStructure V s) :
    LinearIndependent ℝ P.ξ :=
  ContactGeometry.FramedPhiStructure.linearIndependent_ξ P

/-- The kernel of `φ` equals the linear span of `{ξ i : i : Fin s}`. -/
theorem ker_φ_eq_span_ξ (P : PointwiseFramedStructure V s) :
    LinearMap.ker P.φ = Submodule.span ℝ (Set.range P.ξ) :=
  ContactGeometry.FramedPhiStructure.ker_φ P

/-- Direct-sum decomposition `V = span {ξ i} ⊕ ⋂ i, ker (η i)`. -/
theorem isCompl_span_ξ_iInf_ker_η (P : PointwiseFramedStructure V s) :
    IsCompl (Submodule.span ℝ (Set.range P.ξ)) (⨅ i : Fin s, LinearMap.ker (P.η i)) :=
  ContactGeometry.FramedPhiStructure.isCompl_span_ξ_iInf_ker_η P

/-- Convert a pointwise framed `f`-structure of rank `s = 1` to a
`TauCeti.AlmostContactStructure`. -/
@[expose] def toAlmostContactStructure (P : PointwiseFramedStructure V s) (h1 : s = 1) :
    TauCeti.AlmostContactStructure V :=
  (h1 ▸ P).toAlmostContact

/-- Unfolding formula for `(P.toAlmostContactStructure h1).φ`. -/
@[simp, grind =]
theorem toAlmostContactStructure_φ (P : PointwiseFramedStructure V s) (h1 : s = 1) :
    (P.toAlmostContactStructure h1).φ = P.φ := by
  subst h1; rfl

/-- Unfolding formula for `(P.toAlmostContactStructure h1).ξ`. -/
@[simp, grind =]
theorem toAlmostContactStructure_ξ (P : PointwiseFramedStructure V s) (h1 : s = 1) :
    (P.toAlmostContactStructure h1).ξ = P.ξ ⟨0, by omega⟩ := by
  subst h1; rfl

/-- Unfolding formula for `(P.toAlmostContactStructure h1).η`. -/
@[simp, grind =]
theorem toAlmostContactStructure_η (P : PointwiseFramedStructure V s) (h1 : s = 1) :
    (P.toAlmostContactStructure h1).η = P.η ⟨0, by omega⟩ := by
  subst h1; rfl

/-- Convert a pointwise `TauCeti.AlmostContactStructure` to a rank-`1` framed `f`-structure. -/
@[expose] def ofAlmostContactStructure (S : TauCeti.AlmostContactStructure V) :
    PointwiseFramedStructure V 1 :=
  ContactGeometry.FramedPhiStructure.ofAlmostContact S

/-- Unfolding formula for `(ofAlmostContactStructure S).φ`. -/
@[simp, grind =]
theorem ofAlmostContactStructure_φ (S : TauCeti.AlmostContactStructure V) :
    (ofAlmostContactStructure S).φ = S.φ := rfl

/-- Unfolding formula for `(ofAlmostContactStructure S).ξ`. -/
@[simp, grind =]
theorem ofAlmostContactStructure_ξ (S : TauCeti.AlmostContactStructure V) (i : Fin 1) :
    (ofAlmostContactStructure S).ξ i = S.ξ := rfl

/-- Unfolding formula for `(ofAlmostContactStructure S).η`. -/
@[simp, grind =]
theorem ofAlmostContactStructure_η (S : TauCeti.AlmostContactStructure V) (i : Fin 1) :
    (ofAlmostContactStructure S).η i = S.η := rfl

end PointwiseFramedStructure

end PointwiseFramed

/-! ### Pointwise Metric `f.pk`-Structures -/

section PointwiseMetric

/-- A pointwise metric `f.pk`-structure on a real inner product space `V` is a framed
`f`-structure `(φ, ξ, η)` of rank `s` compatible with the inner product:
`⟪φ u, φ v⟫ = ⟪u, v⟫ - ∑ i, ηᵢ(u) ηᵢ(v)`. -/
structure PointwiseMetricFPKStructure (V : Type*) (s : ℕ)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] extends
    PointwiseFramedStructure V s where
  /-- Metric compatibility `⟪φ u, φ v⟫ = ⟪u, v⟫ - ∑ i, η i u * η i v`. -/
  inner_φ_φ : ∀ u v : V,
    inner ℝ (φ u) (φ v) = inner ℝ u v - ∑ i : Fin s, η i u * η i v

namespace PointwiseMetricFPKStructure

variable {V : Type*} {s : ℕ} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Alias for the underlying `PointwiseFramedStructure`. -/
abbrev toPointwiseFramedStructure (P : PointwiseMetricFPKStructure V s) :
    PointwiseFramedStructure V s :=
  P.toFramedPhiStructure

/-- Two pointwise metric `f.pk`-structures with the same `φ`, `ξ`, and `η` are equal. -/
@[ext]
theorem ext {P₁ P₂ : PointwiseMetricFPKStructure V s}
    (hφ : ∀ v, P₁.φ v = P₂.φ v) (hξ : ∀ i, P₁.ξ i = P₂.ξ i)
    (hη : ∀ i v, P₁.η i v = P₂.η i v) : P₁ = P₂ := by
  cases P₁
  cases P₂
  simp only [mk.injEq]
  exact ContactGeometry.FramedPhiStructure.ext hφ hξ hη

/-- Metric duality `⟪u, ξ i⟫ = η i u`. -/
@[simp, grind =]
theorem inner_ξ_right (P : PointwiseMetricFPKStructure V s) (u : V) (i : Fin s) :
    inner ℝ u (P.ξ i) = P.η i u :=
  ContactGeometry.FramedPhiStructure.IsMetricCompatible.inner_ξ_right P.inner_φ_φ u i

/-- Metric duality `⟪ξ i, u⟫ = η i u`. -/
@[simp, grind =]
theorem inner_ξ_left (P : PointwiseMetricFPKStructure V s) (i : Fin s) (u : V) :
    inner ℝ (P.ξ i) u = P.η i u :=
  ContactGeometry.FramedPhiStructure.IsMetricCompatible.inner_ξ_left P.inner_φ_φ i u

/-- Orthonormality of the characteristic vectors: `⟪ξ i, ξ j⟫ = δᵢⱼ`. -/
@[grind =]
theorem inner_ξ_ξ (P : PointwiseMetricFPKStructure V s) (i j : Fin s) :
    inner ℝ (P.ξ i) (P.ξ j) = if i = j then 1 else 0 :=
  ContactGeometry.FramedPhiStructure.IsMetricCompatible.inner_ξ_ξ P.inner_φ_φ i j

/-- Each characteristic vector has unit norm: `‖ξ i‖ = 1`. -/
@[simp, grind =]
theorem norm_ξ (P : PointwiseMetricFPKStructure V s) (i : Fin s) : ‖P.ξ i‖ = 1 :=
  ContactGeometry.FramedPhiStructure.IsMetricCompatible.norm_ξ P.inner_φ_φ i

/-- Skew-adjointness of `φ`: `⟪φ u, v⟫ = -⟪u, φ v⟫`. -/
theorem inner_φ_left (P : PointwiseMetricFPKStructure V s) (u v : V) :
    inner ℝ (P.φ u) v = -inner ℝ u (P.φ v) :=
  ContactGeometry.FramedPhiStructure.IsMetricCompatible.inner_φ_left P.inner_φ_φ u v

/-- Skew-adjointness of `φ` in the right slot: `⟪u, φ v⟫ = -⟪φ u, v⟫`. -/
theorem inner_φ_right (P : PointwiseMetricFPKStructure V s) (u v : V) :
    inner ℝ u (P.φ v) = -inner ℝ (P.φ u) v :=
  ContactGeometry.FramedPhiStructure.IsMetricCompatible.inner_φ_right P.inner_φ_φ u v

/-- Every vector `u` is orthogonal to `φ u`. -/
@[simp, grind =]
theorem inner_φ_self (P : PointwiseMetricFPKStructure V s) (u : V) :
    inner ℝ (P.φ u) u = 0 :=
  ContactGeometry.FramedPhiStructure.IsMetricCompatible.inner_φ_self P.inner_φ_φ u

/-- The fundamental `2`-form `Φ(u, v) = ⟪u, φ v⟫` of a pointwise metric `f.pk`-structure. -/
@[expose] def fundamentalForm (P : PointwiseMetricFPKStructure V s) (u v : V) : ℝ :=
  inner ℝ u (P.φ v)

/-- Unfolding lemma for `PointwiseMetricFPKStructure.fundamentalForm`. -/
theorem fundamentalForm_def (P : PointwiseMetricFPKStructure V s) (u v : V) :
    P.fundamentalForm u v = inner ℝ u (P.φ v) := rfl

/-- Skew-symmetry of the fundamental `2`-form: `Φ(u, v) = -Φ(v, u)`. -/
theorem fundamentalForm_skew (P : PointwiseMetricFPKStructure V s) (u v : V) :
    P.fundamentalForm u v = -P.fundamentalForm v u := by
  rw [fundamentalForm_def, fundamentalForm_def, P.inner_φ_right, real_inner_comm]

end PointwiseMetricFPKStructure

end PointwiseMetric

/-! ### Smooth Metric `f.pk`-Manifolds -/

section SmoothMetricFPK

/-- Alias for the canonical smooth Riemannian `s`-framed metric `φ`-structure
`ContactGeometry.FramedMetricPhiStructure s I M`. -/
abbrev MetricFPKStructure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (s : ℕ) : Type _ :=
  ContactGeometry.FramedMetricPhiStructure s I M

namespace MetricFPKStructure

section API

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {s : ℕ}

/-- The pointwise metric `f.pk`-structure on each tangent space. -/
@[expose] def toPointwise (S : MetricFPKStructure I M s) (x : M) :
    PointwiseMetricFPKStructure (TangentSpace I x) s :=
  ⟨S.toFramedPhi x, ContactGeometry.FramedMetricPhiStructure.inner_φ_φ S x⟩

/-- The `(1, 1)`-tensor field `φ` of a metric `f.pk`-structure at `x : M`. -/
@[expose] def φ (S : MetricFPKStructure I M s) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (S.toFramedPhi x).φ

/-- The `i`-th characteristic vector field `ξ i` of a metric `f.pk`-structure. -/
@[expose] def ξ (S : MetricFPKStructure I M s) (i : Fin s) (x : M) : TangentSpace I x :=
  (S.toFramedPhi x).ξ i

/-- The `i`-th dual `1`-form `η i` of a metric `f.pk`-structure at `x : M`. -/
@[expose] def η (S : MetricFPKStructure I M s) (i : Fin s) (x : M) :
    Module.Dual ℝ (TangentSpace I x) :=
  (S.toFramedPhi x).η i

/-- Unfolding lemma for `MetricFPKStructure.φ`. -/
theorem φ_def (S : MetricFPKStructure I M s) (x : M) :
    S.φ x = (S.toPointwise x).φ := rfl

/-- Unfolding lemma for `MetricFPKStructure.ξ`. -/
theorem ξ_def (S : MetricFPKStructure I M s) (i : Fin s) (x : M) :
    S.ξ i x = (S.toPointwise x).ξ i := rfl

/-- Unfolding lemma for `MetricFPKStructure.η`. -/
theorem η_def (S : MetricFPKStructure I M s) (i : Fin s) (x : M) :
    S.η i x = (S.toPointwise x).η i := rfl

/-- Two metric `f.pk`-structures with the same `(φ, ξ, η)` are equal. -/
theorem ext {S₁ S₂ : MetricFPKStructure I M s}
    (hφ : ∀ x u, S₁.φ x u = S₂.φ x u) (hξ : ∀ i x, S₁.ξ i x = S₂.ξ i x)
    (hη : ∀ i x u, S₁.η i x u = S₂.η i x u) : S₁ = S₂ :=
  ContactGeometry.FramedMetricPhiStructure.ext fun x ↦
    ContactGeometry.FramedPhiStructure.ext (hφ x) (fun i ↦ hξ i x) (fun i ↦ hη i x)

/-- Defining identity `φ (φ u) = -u + ∑ i, ηᵢ(u) ξᵢ`. -/
@[simp, grind =]
theorem φ_apply_φ (S : MetricFPKStructure I M s) (x : M) (u : TangentSpace I x) :
    S.φ x (S.φ x u) = -u + ∑ i : Fin s, S.η i x u • S.ξ i x :=
  ContactGeometry.FramedMetricPhiStructure.φ_apply_φ S x u

/-- Duality normalization `ηᵢ(ξⱼ) = δᵢⱼ`. -/
@[simp, grind =]
theorem η_ξ (S : MetricFPKStructure I M s) (i j : Fin s) (x : M) :
    S.η i x (S.ξ j x) = if i = j then 1 else 0 :=
  ContactGeometry.FramedMetricPhiStructure.η_ξ S x i j

/-- `φ` annihilates each characteristic vector `ξ i`. -/
@[simp, grind =]
theorem φ_ξ (S : MetricFPKStructure I M s) (i : Fin s) (x : M) :
    S.φ x (S.ξ i x) = 0 :=
  ContactGeometry.FramedMetricPhiStructure.φ_ξ S x i

/-- Each `1`-form `η i` annihilates the image of `φ`. -/
@[simp, grind =]
theorem η_φ (S : MetricFPKStructure I M s) (i : Fin s) (x : M) (u : TangentSpace I x) :
    S.η i x (S.φ x u) = 0 :=
  ContactGeometry.FramedMetricPhiStructure.η_φ S x i u

/-- Metric compatibility `⟪φ u, φ v⟫ = ⟪u, v⟫ - ∑ i, ηᵢ(u) ηᵢ(v)`. -/
theorem inner_φ_φ (S : MetricFPKStructure I M s) (x : M) (u v : TangentSpace I x) :
    inner ℝ (S.φ x u) (S.φ x v) = inner ℝ u v - ∑ i : Fin s, S.η i x u * S.η i x v :=
  ContactGeometry.FramedMetricPhiStructure.inner_φ_φ S x u v

/-- Metric duality `⟪u, ξ i⟫ = η i u`. -/
@[simp, grind =]
theorem inner_ξ_right (S : MetricFPKStructure I M s) (x : M) (u : TangentSpace I x)
    (i : Fin s) : inner ℝ u (S.ξ i x) = S.η i x u :=
  ContactGeometry.FramedMetricPhiStructure.inner_ξ_right S x u i

/-- Metric duality `⟪ξ i, u⟫ = η i u`. -/
@[simp, grind =]
theorem inner_ξ_left (S : MetricFPKStructure I M s) (x : M) (i : Fin s)
    (u : TangentSpace I x) : inner ℝ (S.ξ i x) u = S.η i x u :=
  ContactGeometry.FramedMetricPhiStructure.inner_ξ_left S x i u

/-- Orthonormality of the characteristic vector fields: `⟪ξ i, ξ j⟫ = δᵢⱼ`. -/
@[grind =]
theorem inner_ξ_ξ (S : MetricFPKStructure I M s) (x : M) (i j : Fin s) :
    inner ℝ (S.ξ i x) (S.ξ j x) = if i = j then 1 else 0 :=
  ContactGeometry.FramedMetricPhiStructure.inner_ξ_ξ S x i j

/-- Each characteristic vector field has unit norm: `‖ξ i x‖ = 1`. -/
@[simp, grind =]
theorem norm_ξ (S : MetricFPKStructure I M s) (x : M) (i : Fin s) :
    ‖S.ξ i x‖ = 1 :=
  ContactGeometry.FramedMetricPhiStructure.norm_ξ S x i

/-- Skew-adjointness of `φ`: `⟪φ u, v⟫ = -⟪u, φ v⟫`. -/
theorem inner_φ_left (S : MetricFPKStructure I M s) (x : M) (u v : TangentSpace I x) :
    inner ℝ (S.φ x u) v = -inner ℝ u (S.φ x v) :=
  ContactGeometry.FramedMetricPhiStructure.inner_φ_left S x u v

/-- Skew-adjointness of `φ` in the right slot: `⟪u, φ v⟫ = -⟪φ u, v⟫`. -/
theorem inner_φ_right (S : MetricFPKStructure I M s) (x : M) (u v : TangentSpace I x) :
    inner ℝ u (S.φ x v) = -inner ℝ (S.φ x u) v :=
  ContactGeometry.FramedMetricPhiStructure.inner_φ_right S x u v

/-- Every tangent vector `u` is orthogonal to `φ u`. -/
@[simp, grind =]
theorem inner_φ_self (S : MetricFPKStructure I M s) (x : M) (u : TangentSpace I x) :
    inner ℝ (S.φ x u) u = 0 :=
  ContactGeometry.FramedMetricPhiStructure.inner_φ_self S x u

/-- The fundamental `2`-form `Φ(u, v) = ⟪u, φ v⟫` at `x : M`. -/
@[expose] def fundamentalForm (S : MetricFPKStructure I M s) (x : M)
    (u v : TangentSpace I x) : ℝ :=
  (S.toPointwise x).fundamentalForm u v

/-- Unfolding lemma for `MetricFPKStructure.fundamentalForm`. -/
theorem fundamentalForm_def (S : MetricFPKStructure I M s) (x : M)
    (u v : TangentSpace I x) : S.fundamentalForm x u v = inner ℝ u (S.φ x v) := rfl

/-- Skew-symmetry of the fundamental `2`-form: `Φ(u, v) = -Φ(v, u)`. -/
theorem fundamentalForm_skew (S : MetricFPKStructure I M s) (x : M)
    (u v : TangentSpace I x) : S.fundamentalForm x u v = -S.fundamentalForm x v u :=
  (S.toPointwise x).fundamentalForm_skew u v

/-- Smoothness of each characteristic vector field `S.ξ i`. -/
theorem contMDiff_ξ' (S : MetricFPKStructure I M s) (i : Fin s) :
    CMDiff ∞ (T% (S.ξ i)) :=
  S.contMDiff_ξ i

/-- Smoothness of `x ↦ S.φ x (X x)` for any smooth vector field `X`. -/
theorem contMDiff_φ_apply' (S : MetricFPKStructure I M s) {X : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) : CMDiff ∞ (T% fun x ↦ S.φ x (X x)) :=
  S.contMDiff_φ_apply hX

/-- Smoothness of `x ↦ S.η i x (X x)` for any smooth vector field `X`. -/
theorem contMDiff_η_apply [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : MetricFPKStructure I M s) (i : Fin s) {X : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ S.η i x (X x)) :=
  ContactGeometry.FramedMetricPhiStructure.contMDiff_η_apply S i hX

/-- Construct a rank-`1` smooth metric `f.pk`-structure from an almost contact metric
structure. -/
@[expose] def ofAlmostContactMetric (S : TauCeti.Manifold.AlmostContactMetricStructure I M) :
    MetricFPKStructure I M 1 :=
  ContactGeometry.FramedMetricPhiStructure.ofAlmostContactMetric S

/-- Evaluation of `(ofAlmostContactMetric S).φ`. -/
@[simp, grind =]
theorem ofAlmostContactMetric_φ (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (x : M) (u : TangentSpace I x) :
    (ofAlmostContactMetric S).φ x u = S.φ x u := rfl

/-- Evaluation of `(ofAlmostContactMetric S).ξ`. -/
@[simp, grind =]
theorem ofAlmostContactMetric_ξ (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (i : Fin 1) (x : M) :
    (ofAlmostContactMetric S).ξ i x = S.ξ x := rfl

/-- Evaluation of `(ofAlmostContactMetric S).η`. -/
@[simp, grind =]
theorem ofAlmostContactMetric_η (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (i : Fin 1) (x : M) (u : TangentSpace I x) :
    (ofAlmostContactMetric S).η i x u = S.η x u := rfl

end API

/-! ### Euclidean Product Stabilization `M × ℝᵏ` -/

private theorem sum_single_fin {k : ℕ} (z : EuclideanSpace ℝ (Fin k)) :
    ∑ j : Fin k, z j • EuclideanSpace.single j (1 : ℝ) = z := by
  ext r
  simp [Finset.sum_apply, Pi.single_apply]

section ProdEuclidean

open scoped TauCeti

section ProdAlgebra

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {s : ℕ}

private def prodPhi {k : ℕ} (S : MetricFPKStructure I M s)
    (p : M × EuclideanSpace ℝ (Fin k)) :
    TangentSpace (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) p →ₗ[ℝ]
      TangentSpace (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) p where
  toFun w := (TauCeti.Manifold.tangentSpaceProdEquiv p).symm
    (S.φ p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p w).1, 0)
  map_add' w₁ w₂ := by
    apply (TauCeti.Manifold.tangentSpaceProdEquiv p).injective
    simp only [ContinuousLinearEquiv.apply_symm_apply, map_add, Prod.fst_add,
      Prod.mk_add_mk, add_zero]
  map_smul' c w := by
    apply (TauCeti.Manifold.tangentSpaceProdEquiv p).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, RingHom.id_apply,
      map_smul (TauCeti.Manifold.tangentSpaceProdEquiv p),
      map_smul (TauCeti.Manifold.tangentSpaceProdEquiv p),
      ContinuousLinearEquiv.apply_symm_apply]
    exact Prod.ext (map_smul (S.φ p.1) c _) (smul_zero c).symm

private def prodXi {k : ℕ} (S : MetricFPKStructure I M s)
    (p : M × EuclideanSpace ℝ (Fin k)) :
    Fin (s + k) → TangentSpace (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) p :=
  Fin.addCases
    (fun i ↦ (TauCeti.Manifold.tangentSpaceProdEquiv p).symm (S.ξ i p.1, 0))
    (fun j ↦ (TauCeti.Manifold.tangentSpaceProdEquiv p).symm
      (0, (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) p.2).symm
        (EuclideanSpace.single j (1 : ℝ))))

private def prodEta {k : ℕ} (S : MetricFPKStructure I M s)
    (p : M × EuclideanSpace ℝ (Fin k)) :
    Fin (s + k) → Module.Dual ℝ (TangentSpace (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) p) :=
  Fin.addCases
    (fun i ↦ (S.η i p.1).comp
      ((LinearMap.fst ℝ (TangentSpace I p.1)
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) p.2)).comp
        (TauCeti.Manifold.tangentSpaceProdEquiv p).toLinearEquiv.toLinearMap))
    (fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).toLinearMap.comp
      ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) p.2).toLinearEquiv.toLinearMap.comp
        ((LinearMap.snd ℝ (TangentSpace I p.1)
            (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) p.2)).comp
          (TauCeti.Manifold.tangentSpaceProdEquiv p).toLinearEquiv.toLinearMap)))

private theorem prodPhi_apply {k : ℕ} (S : MetricFPKStructure I M s)
    (p : M × EuclideanSpace ℝ (Fin k))
    (w : TangentSpace (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) p) :
    TauCeti.Manifold.tangentSpaceProdEquiv p (prodPhi S p w) =
      (S.φ p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p w).1, 0) := by
  dsimp only [prodPhi]
  exact (TauCeti.Manifold.tangentSpaceProdEquiv p).apply_symm_apply _

private theorem prodXi_left {k : ℕ} (S : MetricFPKStructure I M s)
    (p : M × EuclideanSpace ℝ (Fin k)) (i : Fin s) :
    TauCeti.Manifold.tangentSpaceProdEquiv p (prodXi S p (Fin.castAdd k i)) =
      (S.ξ i p.1, 0) := by
  rw [prodXi, Fin.addCases_left]
  exact (TauCeti.Manifold.tangentSpaceProdEquiv p).apply_symm_apply _

private theorem prodXi_right {k : ℕ} (S : MetricFPKStructure I M s)
    (p : M × EuclideanSpace ℝ (Fin k)) (j : Fin k) :
    TauCeti.Manifold.tangentSpaceProdEquiv p (prodXi S p (Fin.natAdd s j)) =
      (0, (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) p.2).symm
        (EuclideanSpace.single j (1 : ℝ))) := by
  rw [prodXi, Fin.addCases_right]
  exact (TauCeti.Manifold.tangentSpaceProdEquiv p).apply_symm_apply _

private theorem prodEta_left {k : ℕ} (S : MetricFPKStructure I M s)
    (p : M × EuclideanSpace ℝ (Fin k)) (i : Fin s)
    (w : TangentSpace (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) p) :
    prodEta S p (Fin.castAdd k i) w =
      S.η i p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p w).1 := by
  simp only [prodEta, Fin.addCases_left, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ContinuousLinearEquiv.coe_toLinearEquiv, LinearMap.fst_apply]

private theorem prodEta_right {k : ℕ} (S : MetricFPKStructure I M s)
    (p : M × EuclideanSpace ℝ (Fin k)) (j : Fin k)
    (w : TangentSpace (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) p) :
    prodEta S p (Fin.natAdd s j) w =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) p.2
        (TauCeti.Manifold.tangentSpaceProdEquiv p w).2) j := by
  simp only [prodEta, Fin.addCases_right, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ContinuousLinearEquiv.coe_toLinearEquiv, LinearMap.snd_apply]
  rfl

end ProdAlgebra

section ProdSmooth

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {s : ℕ}

private theorem contMDiff_prodPhi_clm (S : MetricFPKStructure I M s) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E) x (S.φ x).toContinuousLinearMap) :=
  (TauCeti.Manifold.contMDiff_hom_iff
    (A := fun x : M ↦ (S.φ x).toContinuousLinearMap)).2 fun _ hX ↦ S.contMDiff_φ_apply hX

private theorem contMDiff_prodEuclidean_φ (S : MetricFPKStructure I M s) (k : ℕ)
    {X : Π p : M × EuclideanSpace ℝ (Fin k),
      TangentSpace (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) p}
    (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun p ↦ prodPhi S p (X p)) := by
  have hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E) x (S.φ x).toContinuousLinearMap) :=
    contMDiff_prodPhi_clm S
  have hX₁ : ContMDiff (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) I.tangent ∞
      (fun p : M × EuclideanSpace ℝ (Fin k) ↦
        TotalSpace.mk' E p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p (X p)).1) := by
    have hcomp := (contMDiff_equivTangentBundleProd (I := I) (M := M)
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) (M' := EuclideanSpace ℝ (Fin k))).comp hX
    exact (contMDiff_fst.comp hcomp).congr fun p ↦ by
      simp [equivTangentBundleProd_apply]
  have hφX₁ : ContMDiff (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) I.tangent ∞
      (fun p : M × EuclideanSpace ℝ (Fin k) ↦
        TotalSpace.mk' E p.1
          (S.φ p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p (X p)).1)) :=
    (hA.comp contMDiff_fst).clm_bundle_apply hX₁
  have hzero : ContMDiff (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin k)).tangent ∞
      (fun p : M × EuclideanSpace ℝ (Fin k) ↦
        TotalSpace.mk' (EuclideanSpace ℝ (Fin k)) p.2
          (0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) p.2)) :=
    contMDiff_tangentBundle_mk_zero contMDiff_snd
  have hprod : ContMDiff (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
      (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))).tangent ∞
      (fun p : M × EuclideanSpace ℝ (Fin k) ↦
        (equivTangentBundleProd I M 𝓘(ℝ, EuclideanSpace ℝ (Fin k))
          (EuclideanSpace ℝ (Fin k))).symm
          (TotalSpace.mk' E p.1
              (S.φ p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p (X p)).1),
            TotalSpace.mk' (EuclideanSpace ℝ (Fin k)) p.2
              (0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) p.2))) :=
    (contMDiff_equivTangentBundleProd_symm (I := I) (M := M)
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) (M' := EuclideanSpace ℝ (Fin k))).comp
      (hφX₁.prodMk hzero)
  refine hprod.congr fun p ↦ ?_
  cases p
  simp only [prodPhi, LinearMap.coe_mk, AddHom.coe_mk, equivTangentBundleProd,
    Equiv.coe_fn_symm_mk]
  rw [TauCeti.Manifold.tangentSpaceProdEquiv_symm_apply]
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem contMDiff_prodEuclidean_ξ (S : MetricFPKStructure I M s) (k : ℕ)
    (a : Fin (s + k)) :
    CMDiff ∞ (T% fun p : M × EuclideanSpace ℝ (Fin k) ↦ prodXi S p a) := by
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a
  · have h0 : CMDiff ∞
        (T% (0 : Π y : EuclideanSpace ℝ (Fin k),
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) y)) :=
      contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
    refine (TauCeti.Manifold.contMDiff_prodVectorField
      (S.contMDiff_ξ' i) h0).congr fun p ↦ ?_
    have hpt : prodXi S p (Fin.castAdd k i) =
        TauCeti.Manifold.prodVectorField (S.ξ i) 0 p := by
      apply (TauCeti.Manifold.tangentSpaceProdEquiv p).injective
      rw [prodXi_left, TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
      rfl
    exact congrArg (TotalSpace.mk' (E × EuclideanSpace ℝ (Fin k)) p) hpt
  · have hc : CMDiff ∞ (T% fun y : EuclideanSpace ℝ (Fin k) ↦
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) y).symm
          (EuclideanSpace.single j (1 : ℝ))) :=
      (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
    have h0 : CMDiff ∞ (T% (0 : Π x : M, TangentSpace I x)) :=
      contMDiff_zeroSection ℝ (TangentSpace I)
    refine (TauCeti.Manifold.contMDiff_prodVectorField h0 hc).congr fun p ↦ ?_
    have hpt : prodXi S p (Fin.natAdd s j) =
        TauCeti.Manifold.prodVectorField 0
          (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) y).symm
            (EuclideanSpace.single j (1 : ℝ))) p := by
      apply (TauCeti.Manifold.tangentSpaceProdEquiv p).injective
      rw [prodXi_right, TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
      rfl
    exact congrArg (TotalSpace.mk' (E × EuclideanSpace ℝ (Fin k)) p) hpt

private def prodFramedPhi (S : MetricFPKStructure I M s) (k : ℕ)
    (p : M × EuclideanSpace ℝ (Fin k)) :
    ContactGeometry.FramedPhiStructure (s + k)
      (TangentSpace (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) p) where
  φ := prodPhi S p
  ξ := prodXi S p
  η := prodEta S p
  η_ξ a b := by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a <;>
      refine Fin.addCases (fun i' ↦ ?_) (fun j' ↦ ?_) b
    · simp only [prodEta_left, prodXi_left, S.η_ξ, Fin.castAdd_inj]
    · have hne : Fin.castAdd k i ≠ Fin.natAdd s j' := fun h ↦ by
        have := congrArg Fin.val h
        simp at this
        omega
      simp only [prodEta_left, prodXi_right, map_zero, hne, ↓reduceIte]
    · have hne : Fin.natAdd s j ≠ Fin.castAdd k i' := fun h ↦ by
        have := congrArg Fin.val h
        simp at this
        omega
      simp only [prodEta_right, prodXi_left, map_zero, PiLp.zero_apply, hne, ↓reduceIte]
    · simp only [prodEta_right, prodXi_right, ContinuousLinearEquiv.apply_symm_apply,
        Fin.natAdd_inj]
      change (EuclideanSpace.single j' (1 : ℝ) : EuclideanSpace ℝ (Fin k)) j =
        if j = j' then 1 else 0
      simp
  φ_ξ a := by
    apply (TauCeti.Manifold.tangentSpaceProdEquiv p).injective
    rw [prodPhi_apply]
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a
    · rw [prodXi_left]
      simp only [S.φ_ξ, map_zero]
      rfl
    · rw [prodXi_right]
      simp only [map_zero]
      rfl
  φ_apply_φ w := by
    apply (TauCeti.Manifold.tangentSpaceProdEquiv p).injective
    rw [prodPhi_apply, prodPhi_apply, map_add, map_neg, map_sum,
      S.φ_apply_φ, Fin.sum_univ_add]
    simp only [prodEta_left, prodXi_left, prodEta_right, prodXi_right,
      map_smul, Prod.smul_mk, smul_zero]
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.fst_neg, Prod.fst_sum, Finset.sum_const_zero, add_zero]
    · simp only [Prod.snd_add, Prod.snd_neg, Prod.snd_sum, Finset.sum_const_zero, zero_add]
      simp_rw [← map_smul]
      rw [← map_sum, sum_single_fin, ContinuousLinearEquiv.symm_apply_apply, neg_add_cancel]

/-- Euclidean product stabilization: given a smooth metric `f.pk`-manifold `(M, S)` of rank `s`
and `k : ℕ`, the Riemannian product `M × EuclideanSpace ℝ (Fin k)` inherits a canonical smooth
metric `f.pk`-structure of rank `s + k`, extending `φ` by `0` on the Euclidean factor and
extending `ξ, η` by the standard orthonormal frame of `EuclideanSpace ℝ (Fin k)`. -/
def prodEuclidean (S : MetricFPKStructure I M s) (k : ℕ) :
    MetricFPKStructure (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
      (M × EuclideanSpace ℝ (Fin k)) (s + k) where
  toFramedPhi := prodFramedPhi S k
  contMDiff_ξ a := contMDiff_prodEuclidean_ξ S k a
  contMDiff_φ_apply _ hX := contMDiff_prodEuclidean_φ S k hX
  inner_φ_φ p w₁ w₂ := by
    change inner ℝ (prodPhi S p w₁) (prodPhi S p w₂) =
      inner ℝ w₁ w₂ - ∑ a : Fin (s + k), prodEta S p a w₁ * prodEta S p a w₂
    rw [TauCeti.Manifold.inner_tangentSpace_prod, prodPhi_apply, prodPhi_apply,
      inner_zero_right, add_zero, MetricFPKStructure.inner_φ_φ S,
      TauCeti.Manifold.inner_tangentSpace_prod, Fin.sum_univ_add]
    simp only [prodEta_left, prodEta_right]
    have hRk : inner ℝ (TauCeti.Manifold.tangentSpaceProdEquiv p w₁).2
        (TauCeti.Manifold.tangentSpaceProdEquiv p w₂).2 =
        ∑ j : Fin k,
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) p.2
            (TauCeti.Manifold.tangentSpaceProdEquiv p w₁).2) j *
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) p.2
            (TauCeti.Manifold.tangentSpaceProdEquiv p w₂).2) j := by
      rw [TauCeti.Manifold.inner_tangentSpace_vectorSpace]
      simp [NormedSpace.fromTangentSpace, PiLp.inner_apply, mul_comm]
    rw [hRk]
    ring

/-- Component formula for `(S.prodEuclidean k).φ`. -/
theorem prodEuclidean_φ (S : MetricFPKStructure I M s) (k : ℕ)
    (p : M × EuclideanSpace ℝ (Fin k))
    (w : TangentSpace (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) p) :
    TauCeti.Manifold.tangentSpaceProdEquiv p ((S.prodEuclidean k).φ p w) =
      (S.φ p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p w).1, 0) := by
  rw [φ_def]
  exact prodPhi_apply S p w

/-- Component formula for `(S.prodEuclidean k).ξ` on the `M`-frame indices. -/
theorem prodEuclidean_ξ_castAdd (S : MetricFPKStructure I M s) (k : ℕ)
    (p : M × EuclideanSpace ℝ (Fin k)) (i : Fin s) :
    TauCeti.Manifold.tangentSpaceProdEquiv p
        ((S.prodEuclidean k).ξ (Fin.castAdd k i) p) = (S.ξ i p.1, 0) := by
  rw [ξ_def]
  exact prodXi_left S p i

/-- Component formula for `(S.prodEuclidean k).ξ` on the Euclidean-frame indices. -/
theorem prodEuclidean_ξ_natAdd (S : MetricFPKStructure I M s) (k : ℕ)
    (p : M × EuclideanSpace ℝ (Fin k)) (j : Fin k) :
    TauCeti.Manifold.tangentSpaceProdEquiv p
        ((S.prodEuclidean k).ξ (Fin.natAdd s j) p) =
      (0, (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) p.2).symm
        (EuclideanSpace.single j (1 : ℝ))) := by
  rw [ξ_def]
  exact prodXi_right S p j

/-- Evaluation of `(S.prodEuclidean k).η` on the `M`-frame indices. -/
@[simp, grind =]
theorem prodEuclidean_η_castAdd (S : MetricFPKStructure I M s) (k : ℕ)
    (p : M × EuclideanSpace ℝ (Fin k)) (i : Fin s)
    (w : TangentSpace (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) p) :
    (S.prodEuclidean k).η (Fin.castAdd k i) p w =
      S.η i p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p w).1 := by
  rw [η_def]
  exact prodEta_left S p i w

/-- Evaluation of `(S.prodEuclidean k).η` on the Euclidean-frame indices. -/
@[simp, grind =]
theorem prodEuclidean_η_natAdd (S : MetricFPKStructure I M s) (k : ℕ)
    (p : M × EuclideanSpace ℝ (Fin k)) (j : Fin k)
    (w : TangentSpace (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) p) :
    (S.prodEuclidean k).η (Fin.natAdd s j) p w =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) p.2
        (TauCeti.Manifold.tangentSpaceProdEquiv p w).2) j := by
  rw [η_def]
  exact prodEta_right S p j w

end ProdSmooth

end ProdEuclidean

end MetricFPKStructure

end SmoothMetricFPK

/-! ### Generalized `f.pk`-Space Forms -/

section PadMatrix

variable {M : Type*} {s : ℕ}

/-- Zero-padded extension of a matrix-valued function `F : Fin s → Fin s → M → ℝ` to
`Fin (s + k) → Fin (s + k) → M × EuclideanSpace ℝ (Fin k) → ℝ` along `M × ℝᵏ`. -/
def padMatrixProd (F : Fin s → Fin s → M → ℝ) (k : ℕ) :
    Fin (s + k) → Fin (s + k) → M × EuclideanSpace ℝ (Fin k) → ℝ :=
  Fin.addCases
    (fun i ↦ Fin.addCases (fun j p ↦ F i j p.1) (fun _ _ ↦ 0))
    (fun _ _ _ ↦ 0)

/-- Evaluation of `padMatrixProd` on `M`-frame indices `(castAdd k i, castAdd k j)`. -/
@[simp, grind =]
theorem padMatrixProd_castAdd_castAdd (F : Fin s → Fin s → M → ℝ) (k : ℕ)
    (i j : Fin s) (p : M × EuclideanSpace ℝ (Fin k)) :
    padMatrixProd F k (Fin.castAdd k i) (Fin.castAdd k j) p = F i j p.1 := by
  simp [padMatrixProd]

/-- Evaluation of `padMatrixProd` when the second index lies in the Euclidean block. -/
@[simp, grind =]
theorem padMatrixProd_castAdd_natAdd (F : Fin s → Fin s → M → ℝ) (k : ℕ)
    (i : Fin s) (j : Fin k) (p : M × EuclideanSpace ℝ (Fin k)) :
    padMatrixProd F k (Fin.castAdd k i) (Fin.natAdd s j) p = 0 := by
  simp [padMatrixProd]

/-- Evaluation of `padMatrixProd` when the first index lies in the Euclidean block. -/
@[simp, grind =]
theorem padMatrixProd_natAdd (F : Fin s → Fin s → M → ℝ) (k : ℕ)
    (i : Fin k) (b : Fin (s + k)) (p : M × EuclideanSpace ℝ (Fin k)) :
    padMatrixProd F k (Fin.natAdd s i) b p = 0 := by
  simp [padMatrixProd]

end PadMatrix

section SpaceForm

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {s : ℕ}

/-- A smooth metric `f.pk`-manifold `(M, S)` is a *generalized `f.pk`-space form* with smooth
structure functions `F₁, F₂ : M → ℝ` and `F : Fin s → Fin s → M → ℝ` if its Levi-Civita
curvature tensor satisfies the generalized `f.pk`-space form curvature equation. -/
structure IsGeneralizedFPKSpaceForm (S : MetricFPKStructure I M s) (F₁ F₂ : M → ℝ)
    (F : Fin s → Fin s → M → ℝ) : Prop where
  /-- Smoothness of the first structure function `F₁`. -/
  contMDiff_F₁ : ContMDiff I 𝓘(ℝ) ∞ F₁
  /-- Smoothness of the second structure function `F₂`. -/
  contMDiff_F₂ : ContMDiff I 𝓘(ℝ) ∞ F₂
  /-- Smoothness of each matrix coefficient `F i j`. -/
  contMDiff_F : ∀ i j : Fin s, ContMDiff I 𝓘(ℝ) ∞ (F i j)
  /-- Defining curvature tensor identity for a generalized `f.pk`-space form. -/
  curvatureTensor_eq : ∀ (x : M) (u v w : TangentSpace I x),
    (leviCivitaConnection I M).curvatureTensor x u v w =
      F₁ x • (inner ℝ (S.φ x u) (S.φ x w) • S.φ x (S.φ x v) -
          inner ℝ (S.φ x v) (S.φ x w) • S.φ x (S.φ x u)) +
        F₂ x • (inner ℝ w (S.φ x v) • S.φ x u - inner ℝ w (S.φ x u) • S.φ x v +
          (2 * inner ℝ u (S.φ x v)) • S.φ x w) +
        ∑ i : Fin s, ∑ j : Fin s, F i j x •
          ((S.η i x u * S.η j x w) • S.φ x (S.φ x v) -
            (S.η i x v * S.η j x w) • S.φ x (S.φ x u) +
            (inner ℝ (S.φ x v) (S.φ x w) * S.η i x u -
              inner ℝ (S.φ x u) (S.φ x w) * S.η i x v) • S.ξ j x)

/-- Characterization of `IsGeneralizedFPKSpaceForm`. -/
theorem isGeneralizedFPKSpaceForm_iff {S : MetricFPKStructure I M s} {F₁ F₂ : M → ℝ}
    {F : Fin s → Fin s → M → ℝ} :
    IsGeneralizedFPKSpaceForm S F₁ F₂ F ↔
      ContMDiff I 𝓘(ℝ) ∞ F₁ ∧ ContMDiff I 𝓘(ℝ) ∞ F₂ ∧
        (∀ i j : Fin s, ContMDiff I 𝓘(ℝ) ∞ (F i j)) ∧
        ∀ (x : M) (u v w : TangentSpace I x),
          (leviCivitaConnection I M).curvatureTensor x u v w =
            F₁ x • (inner ℝ (S.φ x u) (S.φ x w) • S.φ x (S.φ x v) -
                inner ℝ (S.φ x v) (S.φ x w) • S.φ x (S.φ x u)) +
              F₂ x • (inner ℝ w (S.φ x v) • S.φ x u - inner ℝ w (S.φ x u) • S.φ x v +
                (2 * inner ℝ u (S.φ x v)) • S.φ x w) +
              ∑ i : Fin s, ∑ j : Fin s, F i j x •
                ((S.η i x u * S.η j x w) • S.φ x (S.φ x v) -
                  (S.η i x v * S.η j x w) • S.φ x (S.φ x u) +
                  (inner ℝ (S.φ x v) (S.φ x w) * S.η i x u -
                    inner ℝ (S.φ x u) (S.φ x w) * S.η i x v) • S.ξ j x) :=
  ⟨fun h ↦ ⟨h.contMDiff_F₁, h.contMDiff_F₂, h.contMDiff_F, h.curvatureTensor_eq⟩,
   fun ⟨h₁, h₂, hF, hR⟩ ↦ ⟨h₁, h₂, hF, hR⟩⟩

namespace IsGeneralizedFPKSpaceForm

variable {S : MetricFPKStructure I M s} {F₁ F₂ : M → ℝ} {F : Fin s → Fin s → M → ℝ}

/-- Sectional curvature of any `φ`-section spanned by a unit vector `u ∈ ⋂ i, ker (η i x)`:
`⟪R(u, φ u) (φ u), u⟫ = F₁ x + 3 * F₂ x`. -/
theorem curvatureTensor_φ_section (h : IsGeneralizedFPKSpaceForm S F₁ F₂ F) (x : M)
    {u : TangentSpace I x} (hu_norm : ‖u‖ = 1) (hu_ker : ∀ i : Fin s, S.η i x u = 0) :
    inner ℝ ((leviCivitaConnection I M).curvatureTensor x u (S.φ x u) (S.φ x u)) u =
      F₁ x + 3 * F₂ x := by
  have hu_sq : inner ℝ u u = 1 := by
    rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  have hφ2u : S.φ x (S.φ x u) = -u := by
    simp [S.φ_apply_φ, hu_ker]
  have hφu_sq : inner ℝ (S.φ x u) (S.φ x u) = 1 := by
    rw [S.inner_φ_φ]
    simp [hu_ker, hu_norm]
  have hφu_φ2u : inner ℝ (S.φ x u) (S.φ x (S.φ x u)) = 0 := by
    rw [hφ2u, inner_neg_right, S.inner_φ_self, neg_zero]
  have hu_φ2u : inner ℝ u (S.φ x (S.φ x u)) = -1 := by
    rw [hφ2u, inner_neg_right, hu_sq]
  have hφ2u_sq : inner ℝ (S.φ x (S.φ x u)) (S.φ x (S.φ x u)) = 1 := by
    rw [hφ2u, inner_neg_left, inner_neg_right, neg_neg, hu_sq]
  rw [h.curvatureTensor_eq x u (S.φ x u) (S.φ x u)]
  have hF_sum : (∑ i : Fin s, ∑ j : Fin s, F i j x •
      ((S.η i x u * S.η j x (S.φ x u)) • S.φ x (S.φ x (S.φ x u)) -
        (S.η i x (S.φ x u) * S.η j x (S.φ x u)) • S.φ x (S.φ x u) +
        (inner ℝ (S.φ x (S.φ x u)) (S.φ x (S.φ x u)) * S.η i x u -
          inner ℝ (S.φ x u) (S.φ x (S.φ x u)) * S.η i x (S.φ x u)) • S.ξ j x)) = 0 := by
    simp [hu_ker]
  rw [hF_sum, add_zero, hφu_φ2u, hφ2u_sq, hφu_sq, hu_φ2u, hφ2u]
  simp only [zero_smul, one_smul, zero_sub, neg_neg, inner_add_left,
    real_inner_smul_left, inner_neg_left, hu_sq]
  ring

/-- Curvature evaluation with a characteristic vector in the second slot:
`R(u, ξₖ) v = -∑ j, F k j x • (ηⱼ(v) φ² u + ⟪φ u, φ v⟫ ξⱼ)`. -/
theorem curvatureTensor_ξ_right (h : IsGeneralizedFPKSpaceForm S F₁ F₂ F) (x : M)
    (k : Fin s) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u (S.ξ k x) v =
      -∑ j : Fin s, F k j x • (S.η j x v • S.φ x (S.φ x u) +
        inner ℝ (S.φ x u) (S.φ x v) • S.ξ j x) := by
  rw [h.curvatureTensor_eq]
  have hF₁ : F₁ x • (inner ℝ (S.φ x u) (S.φ x v) • S.φ x (S.φ x (S.ξ k x)) -
      inner ℝ (S.φ x (S.ξ k x)) (S.φ x v) • S.φ x (S.φ x u)) = 0 := by
    simp
  have hF₂ : F₂ x • (inner ℝ v (S.φ x (S.ξ k x)) • S.φ x u -
      inner ℝ v (S.φ x u) • S.φ x (S.ξ k x) +
      (2 * inner ℝ u (S.φ x (S.ξ k x))) • S.φ x v) = 0 := by
    simp
  rw [hF₁, hF₂, zero_add, zero_add, Finset.sum_eq_single k]
  · simp only [S.φ_ξ, map_zero, inner_zero_left, smul_zero, S.η_ξ, ↓reduceIte, one_mul,
      zero_sub, zero_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    module
  · intro i _ hik
    simp [hik]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

/-- Curvature evaluation on two characteristic vectors:
`R(u, ξₖ) ξᵣ = -F k r x • φ² u`. -/
theorem curvatureTensor_ξ_ξ (h : IsGeneralizedFPKSpaceForm S F₁ F₂ F) (x : M)
    (k r : Fin s) (u : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u (S.ξ k x) (S.ξ r x) =
      -F k r x • S.φ x (S.φ x u) := by
  rw [h.curvatureTensor_ξ_right]
  have hsum : ∑ j : Fin s, F k j x • (S.η j x (S.ξ r x) • S.φ x (S.φ x u) +
      inner ℝ (S.φ x u) (S.φ x (S.ξ r x)) • S.ξ j x) =
      F k r x • S.φ x (S.φ x u) := by
    rw [Finset.sum_eq_single r]
    · simp only [S.η_ξ, ↓reduceIte, one_smul, S.φ_ξ, inner_zero_right, zero_smul, add_zero]
    · intro j _ hjr
      simp only [S.η_ξ, hjr, ↓reduceIte, zero_smul, S.φ_ξ, inner_zero_right, add_zero, smul_zero]
    · intro hr
      exact (hr (Finset.mem_univ r)).elim
  rw [hsum, neg_smul]

end IsGeneralizedFPKSpaceForm

section ProdSpaceForm

open scoped TauCeti

/-- Pointwise curvature tensor of the Riemannian product `M × EuclideanSpace ℝ (Fin k)`: the
Euclidean factor is flat and contributes zero to the curvature tensor. -/
theorem curvatureTensor_prodEuclidean (k : ℕ) (p : M × EuclideanSpace ℝ (Fin k))
    (u v w : TangentSpace (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) p) :
    (leviCivitaConnection (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
        (M × EuclideanSpace ℝ (Fin k))).curvatureTensor p u v w =
      (TauCeti.Manifold.tangentSpaceProdEquiv p).symm
        ((leviCivitaConnection I M).curvatureTensor p.1
            (TauCeti.Manifold.tangentSpaceProdEquiv p u).1
            (TauCeti.Manifold.tangentSpaceProdEquiv p v).1
            (TauCeti.Manifold.tangentSpaceProdEquiv p w).1,
          0) := by
  apply (TauCeti.Manifold.tangentSpaceProdEquiv p).injective
  rw [TauCeti.Manifold.tangentSpaceProdEquiv_curvatureTensor_leviCivitaConnection_prod,
    TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space
      (F := EuclideanSpace ℝ (Fin k)),
    ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- Euclidean product stabilization preserves the generalized `f.pk`-space form condition, keeping
`F₁` and `F₂` pulled back along `Prod.fst` and padding `F` with zeros on the new Euclidean Reeb
indices. -/
theorem isGeneralizedFPKSpaceForm_prodEuclidean {S : MetricFPKStructure I M s}
    {F₁ F₂ : M → ℝ} {F : Fin s → Fin s → M → ℝ} (k : ℕ)
    (h : IsGeneralizedFPKSpaceForm S F₁ F₂ F) :
    IsGeneralizedFPKSpaceForm (S.prodEuclidean k) (fun p ↦ F₁ p.1) (fun p ↦ F₂ p.1)
      (padMatrixProd F k) where
  contMDiff_F₁ := h.contMDiff_F₁.comp contMDiff_fst
  contMDiff_F₂ := h.contMDiff_F₂.comp contMDiff_fst
  contMDiff_F a b := by
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) a
    · refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) b
      · have hfun : padMatrixProd F k (Fin.castAdd k i) (Fin.castAdd k j) =
            (F i j) ∘ Prod.fst :=
          funext fun p ↦ padMatrixProd_castAdd_castAdd F k i j p
        rw [hfun]
        exact (h.contMDiff_F i j).comp contMDiff_fst
      · have hfun : padMatrixProd F k (Fin.castAdd k i) (Fin.natAdd s j) = fun _ ↦ 0 :=
          funext fun p ↦ padMatrixProd_castAdd_natAdd F k i j p
        rw [hfun]
        exact contMDiff_const
    · have hfun : padMatrixProd F k (Fin.natAdd s i) b = fun _ ↦ 0 :=
        funext fun p ↦ padMatrixProd_natAdd F k i b p
      rw [hfun]
      exact contMDiff_const
  curvatureTensor_eq p u v w := by
    apply (TauCeti.Manifold.tangentSpaceProdEquiv p).injective
    rw [curvatureTensor_prodEuclidean, ContinuousLinearEquiv.apply_symm_apply,
      h.curvatureTensor_eq p.1]
    have hφ (z : TangentSpace (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) p) :
        TauCeti.Manifold.tangentSpaceProdEquiv p ((S.prodEuclidean k).φ p z) =
          (S.φ p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p z).1, 0) :=
      MetricFPKStructure.prodEuclidean_φ S k p z
    have hξ (j : Fin s) :
        TauCeti.Manifold.tangentSpaceProdEquiv p
            ((S.prodEuclidean k).ξ (Fin.castAdd k j) p) = (S.ξ j p.1, 0) :=
      MetricFPKStructure.prodEuclidean_ξ_castAdd S k p j
    have hη (i : Fin s) (z : TangentSpace (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) p) :
        (S.prodEuclidean k).η (Fin.castAdd k i) p z =
          S.η i p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p z).1 :=
      MetricFPKStructure.prodEuclidean_η_castAdd S k p i z
    have hinner (x y : TangentSpace (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) p) :
        inner ℝ ((S.prodEuclidean k).φ p x) ((S.prodEuclidean k).φ p y) =
          inner ℝ (S.φ p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p x).1)
            (S.φ p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p y).1) := by
      rw [TauCeti.Manifold.inner_tangentSpace_prod, hφ, hφ, inner_zero_right, add_zero]
    have hinner' (x y : TangentSpace (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) p) :
        inner ℝ x ((S.prodEuclidean k).φ p y) =
          inner ℝ (TauCeti.Manifold.tangentSpaceProdEquiv p x).1
            (S.φ p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p y).1) := by
      rw [TauCeti.Manifold.inner_tangentSpace_prod, hφ, inner_zero_right, add_zero]
    have hsum : (∑ a : Fin (s + k), ∑ b : Fin (s + k), padMatrixProd F k a b p •
        (((S.prodEuclidean k).η a p u * (S.prodEuclidean k).η b p w) •
            (S.prodEuclidean k).φ p ((S.prodEuclidean k).φ p v) -
          ((S.prodEuclidean k).η a p v * (S.prodEuclidean k).η b p w) •
            (S.prodEuclidean k).φ p ((S.prodEuclidean k).φ p u) +
          (inner ℝ ((S.prodEuclidean k).φ p v) ((S.prodEuclidean k).φ p w) *
              (S.prodEuclidean k).η a p u -
            inner ℝ ((S.prodEuclidean k).φ p u) ((S.prodEuclidean k).φ p w) *
              (S.prodEuclidean k).η a p v) •
            (S.prodEuclidean k).ξ b p)) =
        ∑ i : Fin s, ∑ j : Fin s, F i j p.1 •
          ((S.η i p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p u).1 *
              S.η j p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p w).1) •
              (S.prodEuclidean k).φ p ((S.prodEuclidean k).φ p v) -
            (S.η i p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p v).1 *
              S.η j p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p w).1) •
              (S.prodEuclidean k).φ p ((S.prodEuclidean k).φ p u) +
            (inner ℝ ((S.prodEuclidean k).φ p v) ((S.prodEuclidean k).φ p w) *
                S.η i p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p u).1 -
              inner ℝ ((S.prodEuclidean k).φ p u) ((S.prodEuclidean k).φ p w) *
                S.η i p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p v).1) •
              (S.prodEuclidean k).ξ (Fin.castAdd k j) p) := by
      rw [Fin.sum_univ_add]
      simp only [padMatrixProd_natAdd, zero_smul, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_add]
      simp only [padMatrixProd_castAdd_natAdd, zero_smul, Finset.sum_const_zero, add_zero,
        padMatrixProd_castAdd_castAdd, hη]
    have hsum_mk (g : Fin s → TangentSpace I p.1) :
        (∑ i : Fin s, (g i, (0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) p.2))) =
          (∑ i : Fin s, g i, 0) :=
      Prod.ext (by simp only [Prod.fst_sum]) (by simp only [Prod.snd_sum, Finset.sum_const_zero])
    rw [hsum]
    simp only [map_add, map_sub, map_smul, map_sum, hφ, hξ, hinner, hinner',
      Prod.smul_mk, smul_zero, Prod.mk_sub_mk, sub_zero, Prod.mk_add_mk, add_zero, hsum_mk]

end ProdSpaceForm

section ConstantCurvatureConversion

/-- Any smooth almost contact metric manifold `(M, S)` whose Riemannian metric has constant
curvature tensor `1` forms a generalized `f.pk`-space form of rank `1` with `F₁ = 1`, `F₂ = 0`,
and `F 0 0 = 1`. -/
theorem isGeneralizedFPKSpaceForm_of_isConstantCurvature_one
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    (hκ : (RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)).IsConstantCurvatureTensor
      (leviCivitaConnection I M) inferInstance 1) :
    IsGeneralizedFPKSpaceForm (MetricFPKStructure.ofAlmostContactMetric S)
      (fun _ ↦ 1) (fun _ ↦ 0) (fun _ _ _ ↦ 1) where
  contMDiff_F₁ := contMDiff_const
  contMDiff_F₂ := contMDiff_const
  contMDiff_F _ _ := contMDiff_const
  curvatureTensor_eq x u v w := by
    rw [hκ.curvatureTensor_eq _ _ _ _ x u v w, one_smul]
    simp only [Fin.sum_univ_one, zero_smul, add_zero, one_smul,
      MetricFPKStructure.ofAlmostContactMetric_φ, MetricFPKStructure.ofAlmostContactMetric_η,
      MetricFPKStructure.ofAlmostContactMetric_ξ, S.φ_apply_φ, S.inner_φ_φ']
    module

/-- A `1`-Sasakian almost contact metric manifold of constant sectional curvature `1` is a
generalized `f.pk`-space form of rank `1` with `F₁ = 1`, `F₂ = 0`, and `F 0 0 = 1`. -/
theorem isGeneralizedFPKSpaceForm_of_isAlphaSasakian_one_of_isConstantCurvature
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    (hS : S.IsAlphaSasakian (fun _ ↦ 1))
    (hκ : (RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)).IsConstantCurvatureTensor
      (leviCivitaConnection I M) inferInstance 1) :
    IsGeneralizedFPKSpaceForm (MetricFPKStructure.ofAlmostContactMetric S)
      (fun _ ↦ 1) (fun _ ↦ 0) (fun _ _ _ ↦ 1) where
  contMDiff_F₁ := contMDiff_const
  contMDiff_F₂ := contMDiff_const
  contMDiff_F _ _ := contMDiff_const
  curvatureTensor_eq x u v w := by
    have hw : w = (w - S.η x w • S.ξ x) + S.η x w • S.ξ x := by abel
    have hR_ker : (leviCivitaConnection I M).curvatureTensor x u v (w - S.η x w • S.ξ x) =
        (inner ℝ v w - S.η x v * S.η x w) • u -
          (inner ℝ u w - S.η x u * S.η x w) • v := by
      rw [hκ.curvatureTensor_eq _ _ _ _ x, one_smul, inner_sub_right, inner_sub_right,
        real_inner_smul_right, real_inner_smul_right, S.inner_ξ_right, S.inner_ξ_right,
        mul_comm (S.η x w) (S.η x v), mul_comm (S.η x w) (S.η x u)]
    have hR_ξ : (leviCivitaConnection I M).curvatureTensor x u v (S.η x w • S.ξ x) =
        S.η x w • (S.η x v • u - S.η x u • v) := by
      rw [map_smul,
        TauCeti.Manifold.AlmostContactMetricStructure.IsAlphaSasakian.curvatureTensor_ξ_one
          hS x u v]
    conv_lhs => rw [hw, map_add, hR_ker, hR_ξ]
    simp only [Fin.sum_univ_one, zero_smul, add_zero, one_smul,
      MetricFPKStructure.ofAlmostContactMetric_φ, MetricFPKStructure.ofAlmostContactMetric_η,
      MetricFPKStructure.ofAlmostContactMetric_ξ, S.φ_apply_φ, S.inner_φ_φ']
    module

end ConstantCurvatureConversion

end SpaceForm

/-! ### Non-Degenerate Smooth Witnesses -/

section Witnesses

/-- The standard flat cosymplectic structure on `EuclideanSpace ℝ (Fin 3)` is a generalized
`f.pk`-space form of rank `1` with `F₁ = 0`, `F₂ = 0`, and `F = 0`. -/
theorem isGeneralizedFPKSpaceForm_standardCosymplecticR3 :
    IsGeneralizedFPKSpaceForm
      (MetricFPKStructure.ofAlmostContactMetric TauCeti.Manifold.standardCosymplecticR3)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ _ ↦ 0) where
  contMDiff_F₁ := contMDiff_const
  contMDiff_F₂ := contMDiff_const
  contMDiff_F _ _ := contMDiff_const
  curvatureTensor_eq x u v w := by
    rw [TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space]
    simp only [LinearMap.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- For every `n : ℕ`, the canonical Sasakian structure on the odd round sphere
`S²ⁿ⁺¹ ⊂ EuclideanSpace ℝ (Fin (2 * n + 2))` is a generalized `f.pk`-space form of rank `1` with
`F₁ = 1`, `F₂ = 0`, and `F 0 0 = 1`. -/
theorem isGeneralizedFPKSpaceForm_stdSphereSasakianStructure (n : ℕ) :
    IsGeneralizedFPKSpaceForm
      (MetricFPKStructure.ofAlmostContactMetric (TauCeti.Manifold.stdSphereSasakianStructure n))
      (fun _ ↦ 1) (fun _ ↦ 0) (fun _ _ _ ↦ 1) := by
  have hκ : (RiemannianBundle.g
      (E := fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1 ↦
        TangentSpace (𝓡 (2 * n + 1)) x)).IsConstantCurvatureTensor
      (leviCivitaConnection (𝓡 (2 * n + 1))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1))
      inferInstance 1 := by
    rw [Bundle.RiemannianMetric.isConstantCurvatureTensor_iff]
    intro x w u v
    rw [TauCeti.curvatureTensor_sphere, one_smul]
  exact isGeneralizedFPKSpaceForm_of_isAlphaSasakian_one_of_isConstantCurvature
    (TauCeti.Manifold.isAlphaSasakian_one_stdSphereSasakianStructure n) hκ

open scoped TauCeti in
/-- Non-degenerate rank-`3` generalized `f.pk`-space form witness on `S³ × ℝ²`: stabilizing the
canonical Sasakian `3`-sphere by `EuclideanSpace ℝ (Fin 2)` yields a generalized `f.pk`-space
form of rank `s = 3` with `F₁ = 1`, `F₂ = 0`, `F 0 0 = 1`, and remaining entries `0`. -/
theorem isGeneralizedFPKSpaceForm_stdSphere3_prodEuclidean2 :
    IsGeneralizedFPKSpaceForm
      ((MetricFPKStructure.ofAlmostContactMetric
        (TauCeti.Manifold.stdSphereSasakianStructure 1)).prodEuclidean 2)
      (fun _ ↦ 1) (fun _ ↦ 0) (padMatrixProd (fun (_ _ : Fin 1) _ ↦ 1) 2) :=
  isGeneralizedFPKSpaceForm_prodEuclidean 2
    (isGeneralizedFPKSpaceForm_stdSphereSasakianStructure 1)

end Witnesses

end FramedGeometry

end
