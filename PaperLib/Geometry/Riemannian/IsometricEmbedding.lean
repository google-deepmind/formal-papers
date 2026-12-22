module

public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-!
# Isometric Immersions, Isometric Embeddings, and Short Maps

Foundations (under standard Lean axioms) for `C^r` isometric immersions, isometric embeddings,
short and strictly short maps between Riemannian manifolds, metric and dimensional obstructions, and
round sphere and Euclidean coordinate inclusion base-case witnesses.

## Main definitions

- `PaperLib.Geometry.Riemannian.IsIsometricImmersion`: `C^r` immersion whose differential
  preserves Riemannian inner products.
- `PaperLib.Geometry.Riemannian.IsIsometricEmbedding`: `C^r` smooth embedding whose differential
  preserves Riemannian inner products.
- `PaperLib.Geometry.Riemannian.IsShortMap`, `PaperLib.Geometry.Riemannian.IsStrictlyShortMap`,
  `PaperLib.Geometry.Riemannian.IsStrictlyShortEmbedding`: `C^r` non-expanding and strictly
  contracting maps and embeddings.
- `PaperLib.Geometry.Riemannian.nashEmbeddingDim`: ambient dimension function
  `max 1 (n * (n + 1) * (3 * n + 11) / 2)`.
- `PaperLib.Geometry.Riemannian.euclideanSpaceIncl`: canonical zero-padded coordinate inclusion
  `ℝⁿ → ℝᴺ`.

## Main results

- `PaperLib.Geometry.Riemannian.IsIsometricEmbedding.isClosedEmbedding`,
  `PaperLib.Geometry.Riemannian.exists_pos_isStrictlyShortEmbedding_smul_of_compactSpace`.
- `PaperLib.Geometry.Riemannian.IsShortMap.edist_le_riemannianEDist`,
  `PaperLib.Geometry.Riemannian.IsIsometricImmersion.pathELength_comp`,
  `PaperLib.Geometry.Riemannian.IsIsometricImmersion.finrank_le`,
  `PaperLib.Geometry.Riemannian.not_exists_isIsometricImmersion_euclideanSpace_of_lt_finrank`,
  `PaperLib.Geometry.Riemannian.not_exists_isIsometricImmersion_euclideanSpace_of_compactSpace`.
- `PaperLib.Geometry.Riemannian.isIsometricEmbedding_coe_sphere`,
  `PaperLib.Geometry.Riemannian.isIsometricEmbedding_coe_sphere_euclideanSpace`,
  `PaperLib.Geometry.Riemannian.isIsometricEmbedding_euclideanSpaceIncl`.
- `PaperLib.Geometry.Riemannian.inner_mfderiv_eq_inner_mvfderiv`,
  `PaperLib.Geometry.Riemannian.norm_mfderiv_eq_norm_mvfderiv`,
  `PaperLib.Geometry.Riemannian.mvfderiv_comp_hasFDerivAt`.

## References

- J. Nash, *C¹ isometric imbeddings*, Ann. of Math. **60** (1954), 383–396,
  DOI `10.2307/1969840`.
- J. Nash, *The imbedding problem for Riemannian manifolds*, Ann. of Math. **63** (1956), 20–63,
  DOI `10.2307/1969989`.
* Punam Gupta, Sanjay Kumar Singh, *Second Order parallel tensor on generalized f.pk-space form
  and hypersurfaces of generalized f.pk-space form*, arXiv:2010.05548 (2020) (source licensed
  under CC BY 4.0).
-/

public section

open Bundle Filter Function Manifold Metric Set Topology
open scoped Bundle ContDiff ENNReal InnerProductSpace Manifold NNReal TauCeti Topology
noncomputable section

namespace PaperLib.Geometry.Riemannian

open TauCeti

/-! ### 1. Isometric immersions, isometric embeddings, and short maps -/

section CoreDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

variable (I J) in
/-- A `C^r` immersion whose manifold differential preserves Riemannian inner products. -/
def IsIsometricImmersion (r : ℕ∞ω) (f : M → N) : Prop :=
  IsImmersion I J r f ∧
    ∀ x (v w : TangentSpace I x), inner ℝ (mfderiv I J f x v) (mfderiv I J f x w) = inner ℝ v w

/-- Characterization of a `C^r` isometric immersion as an immersion whose differential preserves
tangent inner products. -/
@[grind =]
theorem isIsometricImmersion_iff {r : ℕ∞ω} {f : M → N} :
    IsIsometricImmersion I J r f ↔ IsImmersion I J r f ∧ ∀ x (v w : TangentSpace I x),
      inner ℝ (mfderiv I J f x v) (mfderiv I J f x w) = inner ℝ v w := by rfl

namespace IsIsometricImmersion

variable {r r' : ℕ∞ω} {f : M → N}

/-- Every `C^r` isometric immersion is a `C^r` immersion. -/
theorem isImmersion (hf : IsIsometricImmersion I J r f) : IsImmersion I J r f := hf.1

/-- Every `C^r` isometric immersion is `C^r`-smooth. -/
theorem contMDiff (hf : IsIsometricImmersion I J r f) : ContMDiff I J r f := hf.1.contMDiff

/-- Every `C^r` (`r ≠ 0`) isometric immersion is differentiable everywhere on `M`. -/
theorem mdifferentiable (hf : IsIsometricImmersion I J r f) (hr : r ≠ 0) :
    MDifferentiable I J f := hf.contMDiff.mdifferentiable hr

/-- Every `C^r` (`r ≠ 0`) isometric immersion is differentiable at every point `x : M`. -/
theorem mdifferentiableAt (hf : IsIsometricImmersion I J r f) (hr : r ≠ 0) (x : M) :
    MDifferentiableAt I J f x := hf.mdifferentiable hr x

/-- The differential of an isometric immersion preserves Riemannian inner products. -/
theorem inner_mfderiv (hf : IsIsometricImmersion I J r f) (x : M) (v w : TangentSpace I x) :
    inner ℝ (mfderiv I J f x v) (mfderiv I J f x w) = inner ℝ v w := hf.2 x v w

/-- The differential of an isometric immersion preserves tangent-vector norms. -/
theorem norm_mfderiv (hf : IsIsometricImmersion I J r f) (x : M) (v : TangentSpace I x) :
    ‖mfderiv I J f x v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hf.inner_mfderiv]

/-- The differential of an isometric immersion preserves extended tangent-vector norms. -/
theorem enorm_mfderiv (hf : IsIsometricImmersion I J r f) (x : M) (v : TangentSpace I x) :
    ‖mfderiv I J f x v‖ₑ = ‖v‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, hf.norm_mfderiv]

/-- The differential of an isometric immersion is injective at every point. -/
theorem mfderiv_injective (hf : IsIsometricImmersion I J r f) (x : M) :
    Injective (mfderiv I J f x) := fun v w hvw ↦ sub_eq_zero.mp <| norm_eq_zero.mp <| by
  rw [← hf.norm_mfderiv x (v - w), map_sub, hvw, sub_self, norm_zero]

/-- Monotonicity of `IsIsometricImmersion` under lowering regularity `r' ≤ r`. -/
theorem of_le (hf : IsIsometricImmersion I J r f) (h : r' ≤ r) :
    IsIsometricImmersion I J r' f := ⟨hf.1.of_le h, hf.2⟩

variable (I M r) in
/-- The identity map of a `C^r` Riemannian manifold is a `C^r` isometric immersion. -/
protected theorem id [IsManifold I r M] : IsIsometricImmersion I I r (id : M → M) :=
  ⟨IsImmersion.id, fun x v w ↦ by simp [mfderiv_id]⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {K : ModelWithCorners ℝ E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
  [RiemannianBundle (fun z : P ↦ TangentSpace K z)]

/-- Composition of `C^r` (`1 ≤ r`) isometric immersions into finite-dim boundaryless manifolds. -/
protected theorem comp [FiniteDimensional ℝ E'] [I.Boundaryless] [K.Boundaryless]
    [IsManifold I r M] [IsManifold K r P] {g : N → P}
    (hg : IsIsometricImmersion J K r g) (hf : IsIsometricImmersion I J r f) (hr : 1 ≤ r) :
    IsIsometricImmersion I K r (g ∘ f) := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  refine ⟨(hg.contMDiff.comp hf.contMDiff).isImmersion_of_injective_mfderiv hr fun x ↦ ?_,
    fun x v w ↦ ?_⟩
  · rw [mfderiv_comp x (hg.mdifferentiableAt hr0 (f x)) (hf.mdifferentiableAt hr0 x)]
    exact (hg.mfderiv_injective (f x)).comp (hf.mfderiv_injective x)
  · simp only [mfderiv_comp_apply x (hg.mdifferentiableAt hr0 (f x)) (hf.mdifferentiableAt hr0 x),
      hg.inner_mfderiv, hf.inner_mfderiv]

end IsIsometricImmersion

/-- Every local Riemannian isometry between finite-dimensional boundaryless smooth Riemannian
manifolds is a `C^∞` isometric immersion. -/
theorem IsLocalRiemannianIsometry.isIsometricImmersion [FiniteDimensional ℝ F]
    [I.Boundaryless] [J.Boundaryless] [IsManifold I ∞ M] [IsManifold J ∞ N] {f : M → N}
    (hf : IsLocalRiemannianIsometry I J f) : IsIsometricImmersion I J ∞ f :=
  ⟨hf.contMDiff.isImmersion_of_injective_mfderiv (by simp) hf.mfderiv_injective, hf.inner_mfderiv⟩

/-- Between finite-dim boundaryless `C^r` (`1 ≤ r`) Riemannian manifolds, a map is an isometric
immersion iff it is `C^r` and its differential preserves inner products. -/
theorem isIsometricImmersion_iff_contMDiff_inner_mfderiv {r : ℕ∞ω}
    [FiniteDimensional ℝ F] [I.Boundaryless] [J.Boundaryless]
    [IsManifold I r M] [IsManifold J r N] (hr : 1 ≤ r) {f : M → N} :
    IsIsometricImmersion I J r f ↔ ContMDiff I J r f ∧
      ∀ x (v w : TangentSpace I x),
        inner ℝ (mfderiv I J f x v) (mfderiv I J f x w) = inner ℝ v w :=
  ⟨fun hf ↦ ⟨hf.contMDiff, hf.inner_mfderiv⟩, fun ⟨hcmd, hinner⟩ ↦
    ⟨hcmd.isImmersion_of_injective_mfderiv hr fun x v w hvw ↦ sub_eq_zero.mp <|
      norm_eq_zero.mp <| by
        rw [norm_eq_sqrt_real_inner, ← hinner x (v - w) (v - w), map_sub, hvw, sub_self,
          inner_zero_left, Real.sqrt_zero], hinner⟩⟩

variable (I J) in
/-- A `C^r` smooth embedding whose manifold differential preserves Riemannian inner products. -/
def IsIsometricEmbedding (r : ℕ∞ω) (f : M → N) : Prop :=
  IsSmoothEmbedding I J r f ∧
    ∀ x (v w : TangentSpace I x), inner ℝ (mfderiv I J f x v) (mfderiv I J f x w) = inner ℝ v w

/-- Characterization of a `C^r` isometric embedding as a smooth embedding whose differential
preserves tangent inner products. -/
@[grind =]
theorem isIsometricEmbedding_iff {r : ℕ∞ω} {f : M → N} :
    IsIsometricEmbedding I J r f ↔ IsSmoothEmbedding I J r f ∧ ∀ x (v w : TangentSpace I x),
      inner ℝ (mfderiv I J f x v) (mfderiv I J f x w) = inner ℝ v w := by rfl

/-- A map is a `C^r` isometric embedding iff it is a `C^r` isometric immersion and a topological
embedding. -/
theorem isIsometricEmbedding_iff_isIsometricImmersion_and_isEmbedding {r : ℕ∞ω} {f : M → N} :
    IsIsometricEmbedding I J r f ↔ IsIsometricImmersion I J r f ∧ IsEmbedding f := by
  simp only [isIsometricEmbedding_iff, isIsometricImmersion_iff, isSmoothEmbedding_iff]
  tauto

namespace IsIsometricEmbedding

variable {r r' : ℕ∞ω} {f : M → N}

/-- Every `C^r` isometric embedding is a `C^r` smooth embedding. -/
theorem isSmoothEmbedding (hf : IsIsometricEmbedding I J r f) : IsSmoothEmbedding I J r f := hf.1

/-- Every `C^r` isometric embedding is a `C^r` isometric immersion. -/
theorem isIsometricImmersion (hf : IsIsometricEmbedding I J r f) : IsIsometricImmersion I J r f :=
  ⟨hf.1.isImmersion, hf.2⟩

/-- Every `C^r` isometric embedding is a `C^r` immersion. -/
theorem isImmersion (hf : IsIsometricEmbedding I J r f) : IsImmersion I J r f := hf.1.isImmersion

/-- Every `C^r` isometric embedding is a topological embedding. -/
theorem isEmbedding (hf : IsIsometricEmbedding I J r f) : IsEmbedding f := hf.1.isEmbedding

/-- Every `C^r` isometric embedding is injective. -/
theorem injective (hf : IsIsometricEmbedding I J r f) : Injective f := hf.1.isEmbedding.injective

/-- Every `C^r` isometric embedding is `C^r`-smooth. -/
theorem contMDiff (hf : IsIsometricEmbedding I J r f) : ContMDiff I J r f := hf.1.contMDiff

/-- The differential of an isometric embedding preserves Riemannian inner products. -/
theorem inner_mfderiv (hf : IsIsometricEmbedding I J r f) (x : M) (v w : TangentSpace I x) :
    inner ℝ (mfderiv I J f x v) (mfderiv I J f x w) = inner ℝ v w := hf.2 x v w

/-- The differential of an isometric embedding preserves tangent-vector norms. -/
theorem norm_mfderiv (hf : IsIsometricEmbedding I J r f) (x : M) (v : TangentSpace I x) :
    ‖mfderiv I J f x v‖ = ‖v‖ := hf.isIsometricImmersion.norm_mfderiv x v

/-- Monotonicity of `IsIsometricEmbedding` under lowering regularity `r' ≤ r`. -/
theorem of_le (hf : IsIsometricEmbedding I J r f) (h : r' ≤ r) : IsIsometricEmbedding I J r' f :=
  ⟨hf.1.of_le h, hf.2⟩

/-- Every `C^r` isometric embedding of a compact Riemannian manifold into a Hausdorff
Riemannian manifold is a closed topological embedding. -/
theorem isClosedEmbedding [CompactSpace M] [T2Space N] (hf : IsIsometricEmbedding I J r f) :
    IsClosedEmbedding f :=
  hf.contMDiff.continuous.isClosedEmbedding hf.injective

variable (I M r) in
/-- The identity map of a `C^r` Riemannian manifold is a `C^r` isometric embedding. -/
protected theorem id [IsManifold I r M] : IsIsometricEmbedding I I r (id : M → M) :=
  ⟨IsSmoothEmbedding.id, fun x v w ↦ by simp [mfderiv_id]⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [RiemannianBundle (fun x : M' ↦ TangentSpace I' x)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {G' : Type*} [TopologicalSpace G'] {J' : ModelWithCorners ℝ F' G'}
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace G' N']
  [RiemannianBundle (fun y : N' ↦ TangentSpace J' y)]

/-- Product of two `C^r` (`r ≠ 0`) isometric embeddings for product Riemannian metrics. -/
protected theorem prodMap [IsManifold I r M] [IsManifold J r N] [IsManifold I' r M']
    [IsManifold J' r N'] {g : M' → N'} (hf : IsIsometricEmbedding I J r f)
    (hg : IsIsometricEmbedding I' J' r g) (hr : r ≠ 0) :
    IsIsometricEmbedding (I.prod I') (J.prod J') r (Prod.map f g) := by
  refine ⟨hf.isSmoothEmbedding.prodMap hg.isSmoothEmbedding, fun p v w ↦ ?_⟩
  have heval (u : TangentSpace (I.prod I') p) :
      Manifold.tangentSpaceProdEquiv (Prod.map f g p)
        (mfderiv (I.prod I') (J.prod J') (Prod.map f g) p u) =
      (mfderiv I J f p.1 (Manifold.tangentSpaceProdEquiv p u).1,
        mfderiv I' J' g p.2 (Manifold.tangentSpaceProdEquiv p u).2) := by
    have hu := Manifold.mfderiv_prodMap_apply
      (hf.contMDiff.mdifferentiableAt hr (x := p.1)) (hg.contMDiff.mdifferentiableAt hr (x := p.2))
      (Manifold.tangentSpaceProdEquiv p u)
    simp only [ContinuousLinearEquiv.symm_apply_apply] at hu
    simpa [Prod.map] using congrArg (Manifold.tangentSpaceProdEquiv (f p.1, g p.2)) hu
  rw [Manifold.inner_tangentSpace_prod, Manifold.inner_tangentSpace_prod, heval v, heval w]
  simp only [hf.inner_mfderiv, hg.inner_mfderiv]

end IsIsometricEmbedding

/-- Every global Riemannian isometry between finite-dimensional boundaryless smooth Riemannian
manifolds is a `C^∞` isometric embedding. -/
theorem RiemannianIsometry.isIsometricEmbedding [FiniteDimensional ℝ F]
    [I.Boundaryless] [J.Boundaryless] [IsManifold I ∞ M] [IsManifold J ∞ N]
    (Φ : RiemannianIsometry I J M N) : IsIsometricEmbedding I J ∞ Φ :=
  ⟨by simpa [Function.comp_id] using
      Φ.toDiffeomorph.isSmoothEmbedding_comp (by simp) (IsSmoothEmbedding.id (I := I)),
    Φ.inner_mfderiv⟩

/-- An injective proper `C^r` isometric immersion is a `C^r` isometric embedding. -/
theorem isIsometricEmbedding_of_isIsometricImmersion_of_injective_of_isProperMap {r : ℕ∞ω}
    {f : M → N} (hf : IsIsometricImmersion I J r f) (hinj : Injective f) (hp : IsProperMap f) :
    IsIsometricEmbedding I J r f :=
  ⟨hf.isImmersion.isSmoothEmbedding_of_isProperMap hinj hp, hf.inner_mfderiv⟩

/-- An injective `C^r` isometric immersion from a compact manifold into a Hausdorff manifold is a
`C^r` isometric embedding. -/
theorem isIsometricEmbedding_of_isIsometricImmersion_of_injective [CompactSpace M] [T2Space N]
    {r : ℕ∞ω} {f : M → N} (hf : IsIsometricImmersion I J r f) (hinj : Injective f) :
    IsIsometricEmbedding I J r f :=
  isIsometricEmbedding_of_isIsometricImmersion_of_injective_of_isProperMap hf hinj
    hf.contMDiff.continuous.isProperMap

variable (I J) in
/-- A `C^r` map whose differential does not increase tangent-vector norms. -/
def IsShortMap (r : ℕ∞ω) (f : M → N) : Prop :=
  ContMDiff I J r f ∧ ∀ x (v : TangentSpace I x), ‖mfderiv I J f x v‖ ≤ ‖v‖

/-- Characterization of a `C^r` short map as a `C^r` map whose differential does not increase
tangent-vector norms. -/
@[grind =]
theorem isShortMap_iff {r : ℕ∞ω} {f : M → N} : IsShortMap I J r f ↔
    ContMDiff I J r f ∧ ∀ x (v : TangentSpace I x), ‖mfderiv I J f x v‖ ≤ ‖v‖ := by rfl

namespace IsShortMap

variable {r r' : ℕ∞ω} {f : M → N}

/-- Every `C^r` short map is `C^r`-smooth. -/
theorem contMDiff (hf : IsShortMap I J r f) : ContMDiff I J r f := hf.1

/-- The differential of a short map does not increase tangent-vector norms. -/
theorem norm_mfderiv_le (hf : IsShortMap I J r f) (x : M) (v : TangentSpace I x) :
    ‖mfderiv I J f x v‖ ≤ ‖v‖ := hf.2 x v

/-- Monotonicity of `IsShortMap` under lowering regularity `r' ≤ r`. -/
theorem of_le (hf : IsShortMap I J r f) (h : r' ≤ r) : IsShortMap I J r' f := ⟨hf.1.of_le h, hf.2⟩

end IsShortMap

/-- Every `C^r` isometric immersion is a `C^r` short map. -/
theorem IsIsometricImmersion.isShortMap {r : ℕ∞ω} {f : M → N}
    (hf : IsIsometricImmersion I J r f) : IsShortMap I J r f :=
  ⟨hf.contMDiff, fun x v ↦ (hf.norm_mfderiv x v).le⟩

variable (I J) in
/-- A `C^r` map whose differential strictly contracts every nonzero tangent vector. -/
def IsStrictlyShortMap (r : ℕ∞ω) (f : M → N) : Prop :=
  ContMDiff I J r f ∧ ∀ x (v : TangentSpace I x), v ≠ 0 → ‖mfderiv I J f x v‖ < ‖v‖

/-- Characterization of a `C^r` strictly short map as a `C^r` map whose differential strictly
contracts every nonzero tangent vector. -/
@[grind =]
theorem isStrictlyShortMap_iff {r : ℕ∞ω} {f : M → N} :
    IsStrictlyShortMap I J r f ↔
      ContMDiff I J r f ∧ ∀ x (v : TangentSpace I x), v ≠ 0 → ‖mfderiv I J f x v‖ < ‖v‖ := by rfl

namespace IsStrictlyShortMap

variable {r r' : ℕ∞ω} {f : M → N}

/-- Every `C^r` strictly short map is `C^r`-smooth. -/
theorem contMDiff (hf : IsStrictlyShortMap I J r f) : ContMDiff I J r f := hf.1

/-- The differential of a strictly short map strictly contracts every nonzero tangent vector. -/
theorem norm_mfderiv_lt (hf : IsStrictlyShortMap I J r f) (x : M) {v : TangentSpace I x}
    (hv : v ≠ 0) : ‖mfderiv I J f x v‖ < ‖v‖ := hf.2 x v hv

/-- Every `C^r` strictly short map is a `C^r` short map. -/
theorem isShortMap (hf : IsStrictlyShortMap I J r f) : IsShortMap I J r f :=
  ⟨hf.1, fun x v ↦ by
    by_cases hv : v = 0
    · simp [hv]
    · exact (hf.2 x v hv).le⟩

/-- Monotonicity of `IsStrictlyShortMap` under lowering regularity `r' ≤ r`. -/
theorem of_le (hf : IsStrictlyShortMap I J r f) (h : r' ≤ r) : IsStrictlyShortMap I J r' f :=
  ⟨hf.1.of_le h, hf.2⟩

end IsStrictlyShortMap

/-- On a nonempty positive-dimensional Riemannian manifold, no isometric immersion is strictly
short. -/
theorem IsIsometricImmersion.not_isStrictlyShortMap [Nonempty M] (hE : 0 < Module.finrank ℝ E)
    {r : ℕ∞ω} {f : M → N} (hf : IsIsometricImmersion I J r f) : ¬ IsStrictlyShortMap I J r f :=
  fun hss ↦ by
    obtain ⟨x⟩ := ‹Nonempty M›
    have : Nontrivial E := Module.nontrivial_of_finrank_pos hE
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    exact lt_irrefl _ (hf.norm_mfderiv x v ▸ hss.norm_mfderiv_lt x hv)

variable (I J) in
/-- A `C^r` smooth embedding whose differential strictly contracts every nonzero tangent vector. -/
def IsStrictlyShortEmbedding (r : ℕ∞ω) (f : M → N) : Prop :=
  IsSmoothEmbedding I J r f ∧ ∀ x (v : TangentSpace I x), v ≠ 0 → ‖mfderiv I J f x v‖ < ‖v‖

/-- Characterization of a `C^r` strictly short embedding as a smooth embedding whose differential
strictly contracts every nonzero tangent vector. -/
@[grind =]
theorem isStrictlyShortEmbedding_iff {r : ℕ∞ω} {f : M → N} :
    IsStrictlyShortEmbedding I J r f ↔ IsSmoothEmbedding I J r f ∧
      ∀ x (v : TangentSpace I x), v ≠ 0 → ‖mfderiv I J f x v‖ < ‖v‖ := by rfl

namespace IsStrictlyShortEmbedding

variable {r r' : ℕ∞ω} {f : M → N}

/-- Every `C^r` strictly short embedding is a `C^r` smooth embedding. -/
theorem isSmoothEmbedding (hf : IsStrictlyShortEmbedding I J r f) : IsSmoothEmbedding I J r f :=
  hf.1

/-- Every `C^r` strictly short embedding is a `C^r` strictly short map. -/
theorem isStrictlyShortMap (hf : IsStrictlyShortEmbedding I J r f) : IsStrictlyShortMap I J r f :=
  ⟨hf.1.contMDiff, hf.2⟩

/-- Every `C^r` strictly short embedding is a `C^r` short map. -/
theorem isShortMap (hf : IsStrictlyShortEmbedding I J r f) : IsShortMap I J r f :=
  hf.isStrictlyShortMap.isShortMap

/-- Monotonicity of `IsStrictlyShortEmbedding` under lowering regularity `r' ≤ r`. -/
theorem of_le (hf : IsStrictlyShortEmbedding I J r f) (h : r' ≤ r) :
    IsStrictlyShortEmbedding I J r' f := ⟨hf.1.of_le h, hf.2⟩

end IsStrictlyShortEmbedding

end CoreDefs

/-- For a map into a real inner product space, the inner product of two `mfderiv` images equals
the inner product of the corresponding `mvfderiv` images. -/
theorem inner_mfderiv_eq_inner_mvfderiv {E H M F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (f : M → F) (x : M) (v w : TangentSpace I x) :
    inner ℝ (mfderiv I 𝓘(ℝ, F) f x v) (mfderiv I 𝓘(ℝ, F) f x w) =
      inner ℝ (mvfderiv I f x v) (mvfderiv I f x w) := by
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply]
  rfl

/-- For a map into a real inner product space, the norm of an `mfderiv` image equals the norm of
the corresponding `mvfderiv` image. -/
theorem norm_mfderiv_eq_norm_mvfderiv {E H M F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (f : M → F) (x : M) (v : TangentSpace I x) :
    ‖mfderiv I 𝓘(ℝ, F) f x v‖ = ‖mvfderiv I f x v‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_mfderiv_eq_inner_mvfderiv]

/-- Chain rule for `mvfderiv` of a composition with a map between real normed spaces admitting a
Fréchet derivative `g'` at `f x`. -/
theorem mvfderiv_comp_hasFDerivAt {E H M F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : M → F} {g : F → G} {g' : F →L[ℝ] G} {x : M}
    (hg : HasFDerivAt g g' (f x)) (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) (v : TangentSpace I x) :
    mvfderiv I (g ∘ f) x v = g' (mvfderiv I f x v) := by
  rw [mvfderiv_comp_apply_of_differentiableAt hg.differentiableAt hf, hg.fderiv]

private lemma exists_local_mfderiv_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) 1 f) (x₀ : M) :
    ∃ U ∈ 𝓝 x₀, ∃ L : ℝ, 0 ≤ L ∧
      ∀ x ∈ U, ∀ v : TangentSpace I x, ‖mfderiv I 𝓘(ℝ, F) f x v‖ ≤ L * ‖v‖ := by
  by_cases hE0 : Subsingleton E
  · exact ⟨Set.univ, Filter.univ_mem, 0, le_rfl, fun _ _ v ↦ by
      have hv : v = 0 := Subsingleton.elim (α := E) v 0
      simp [hv]⟩
  have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hE0
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  let φ := extChartAt I x₀
  have hopen : IsOpen φ.target := isOpen_extChartAt_target x₀
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen (φ x₀) (mem_extChartAt_target x₀)
  let K : Set E := Metric.closedBall (φ x₀) (δ / 2)
  let S : Set E := Metric.sphere (0 : E) 1
  have hK_sub : K ⊆ φ.target := (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hKS_comp : IsCompact (K ×ˢ S) := (isCompact_closedBall _ _).prod (isCompact_sphere 0 1)
  have hKS_ne : (K ×ˢ S).Nonempty := Set.Nonempty.prod
    ⟨φ x₀, Metric.mem_closedBall_self (by linarith)⟩ (NormedSpace.sphere_nonempty.mpr zero_le_one)
  have hsymm_cmd : ContMDiffOn 𝓘(ℝ, E) I 1 φ.symm φ.target := contMDiffOn_extChartAt_symm x₀
  have hcomp_cd : ContDiffOn ℝ 1 (f ∘ φ.symm) φ.target :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn hsymm_cmd)
  obtain ⟨pmin, hpmin_mem, hpmin⟩ := hKS_comp.exists_isMinOn hKS_ne <|
    (hsymm_cmd.continuousOn_norm_mfderiv_apply le_rfl hopen).mono
      (Set.prod_mono hK_sub (subset_univ _))
  obtain ⟨pmax, _, hpmax⟩ := hKS_comp.exists_isMaxOn hKS_ne <|
    continuous_norm.comp_continuousOn <| (ContinuousLinearMap.id ℝ (E →L[ℝ] F)).continuous₂
      |>.comp_continuousOn <| ((hcomp_cd.continuousOn_fderiv_of_isOpen hopen le_rfl).comp
        continuousOn_fst fun (p : E × E) (hp : p ∈ K ×ˢ S) ↦ hK_sub hp.1).prodMk continuousOn_snd
  have hmin_pos : 0 < ‖mfderiv 𝓘(ℝ, E) I φ.symm pmin.1 pmin.2‖ := by
    rw [norm_pos_iff]
    intro hzero
    have hmem_t : pmin.1 ∈ φ.target := hK_sub hpmin_mem.1
    let v₀ : TangentSpace 𝓘(ℝ, E) pmin.1 := pmin.2
    have hcomp_eq := mfderiv_comp_apply pmin.1
      (mdifferentiableAt_extChartAt (by rw [← extChartAt_source I x₀]; exact φ.map_target hmem_t))
      ((hsymm_cmd.contMDiffAt (hopen.mem_nhds hmem_t)).mdifferentiableAt one_ne_zero) v₀
    have hid : (φ ∘ φ.symm) =ᶠ[𝓝 pmin.1] id :=
      Filter.eventually_of_mem (hopen.mem_nhds hmem_t) fun y hy ↦ φ.right_inv hy
    rw [hid.mfderiv_eq, mfderiv_id, hzero, map_zero] at hcomp_eq
    change tangentSpaceCast 𝓘(ℝ, E) pmin.1 ((φ ∘ φ.symm) pmin.1) v₀ = 0 at hcomp_eq
    have hcast : ∀ (y : E) (_ : y = pmin.1), tangentSpaceCast 𝓘(ℝ, E) pmin.1 y v₀ = v₀ := by
      rintro _ rfl; rfl
    have hfp : (φ ∘ φ.symm) pmin.1 = pmin.1 := φ.right_inv hmem_t
    rw [hcast _ hfp] at hcomp_eq
    have hpmin2 := hpmin_mem.2
    simp [S, show pmin.2 = 0 from hcomp_eq] at hpmin2
  let L : ℝ := ‖fderiv ℝ (f ∘ φ.symm) pmax.1 pmax.2‖ / ‖mfderiv 𝓘(ℝ, E) I φ.symm pmin.1 pmin.2‖
  have hL0 : 0 ≤ L := div_nonneg (norm_nonneg _) hmin_pos.le
  refine ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ x₀) (δ / 2),
    ((continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀)
      Metric.isOpen_ball).mem_nhds ⟨mem_extChartAt_source x₀, Metric.mem_ball_self (by linarith)⟩,
    L, hL0, fun x hx v ↦ ?_⟩
  have hmd_φ : MDifferentiableAt I 𝓘(ℝ, E) φ x :=
    mdifferentiableAt_extChartAt (by rw [← extChartAt_source I x₀]; exact hx.1)
  let w : E := mfderiv I 𝓘(ℝ, E) φ x v
  have hsymm_norm : ‖mfderiv 𝓘(ℝ, E) I φ.symm (φ x) w‖ = ‖v‖ := by
    have hid : (φ.symm ∘ φ) =ᶠ[𝓝 x] id := Filter.eventually_of_mem
      ((isOpen_extChartAt_source x₀).mem_nhds hx.1) fun y hy ↦ φ.left_inv hy
    have hcast : mfderiv I I (φ.symm ∘ φ) x v = tangentSpaceCast I x ((φ.symm ∘ φ) x) v := by
      simpa [mfderiv_id] using congrArg (fun T ↦ T v) (hid.mfderiv_eq (I := I) (I' := I))
    have hnc : ∀ (y : M) (_ : y = x), ‖tangentSpaceCast I x y v‖ = ‖v‖ := by rintro _ rfl; rfl
    rw [← mfderiv_comp_apply x
      ((hsymm_cmd.contMDiffAt (hopen.mem_nhds (φ.map_source hx.1))).mdifferentiableAt one_ne_zero)
      hmd_φ v, hcast]
    exact hnc _ (φ.left_inv hx.1)
  have hdf_eq : fderiv ℝ (f ∘ φ.symm) (φ x) w = mvfderiv I f x v := by
    have hce : (f ∘ φ.symm) ∘ φ =ᶠ[𝓝 x] f := Filter.eventually_of_mem
      ((isOpen_extChartAt_source x₀).mem_nhds hx.1) fun y hy ↦ by simp [φ.left_inv hy]
    have hc := mvfderiv_comp_hasFDerivAt ((hcomp_cd.contDiffAt
      (hopen.mem_nhds (φ.map_source hx.1))).differentiableAt one_ne_zero).hasFDerivAt hmd_φ v
    rw [hce.mvfderiv_eq] at hc
    exact hc.symm
  by_cases hw : w = 0
  · rw [norm_mfderiv_eq_norm_mvfderiv, ← hdf_eq, hw, map_zero, norm_zero]
    positivity
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let w₁ : E := ‖w‖⁻¹ • w
    have hpx : (φ x, w₁) ∈ K ×ˢ S :=
      ⟨Metric.ball_subset_closedBall hx.2, by simp [S, w₁, norm_smul, inv_mul_cancel₀ hw_pos.ne']⟩
    have hmin_le : ‖mfderiv 𝓘(ℝ, E) I φ.symm pmin.1 pmin.2‖ ≤ ‖w‖⁻¹ * ‖v‖ := by
      have h1 : ‖mfderiv 𝓘(ℝ, E) I φ.symm pmin.1 pmin.2‖ ≤
          ‖mfderiv 𝓘(ℝ, E) I φ.symm (φ x) w₁‖ := hpmin hpx
      rwa [show mfderiv 𝓘(ℝ, E) I φ.symm (φ x) w₁ = ‖w‖⁻¹ • mfderiv 𝓘(ℝ, E) I φ.symm (φ x) w from
          (mfderiv 𝓘(ℝ, E) I φ.symm (φ x)).map_smul _ _, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), hsymm_norm] at h1
    have hmax_le : ‖w‖⁻¹ * ‖mfderiv I 𝓘(ℝ, F) f x v‖ ≤ ‖fderiv ℝ (f ∘ φ.symm) pmax.1 pmax.2‖ := by
      have h1 : ‖fderiv ℝ (f ∘ φ.symm) (φ x) w₁‖ ≤
          ‖fderiv ℝ (f ∘ φ.symm) pmax.1 pmax.2‖ := hpmax hpx
      rwa [show w₁ = ‖w‖⁻¹ • w from rfl, map_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), hdf_eq,
        ← norm_mfderiv_eq_norm_mvfderiv] at h1
    have hmul : ‖w‖⁻¹ * ‖mfderiv I 𝓘(ℝ, F) f x v‖ ≤ L * (‖w‖⁻¹ * ‖v‖) :=
      hmax_le.trans <| (div_mul_cancel₀ _ hmin_pos.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left hmin_le hL0)
    nlinarith [inv_pos.mpr hw_pos]

/-- Rescaling any `C^r` (`1 ≤ r`) smooth embedding of a compact boundaryless Riemannian manifold
into a real inner product space yields a strictly short `C^r` embedding inside any prescribed open
ball around the origin. -/
theorem exists_pos_isStrictlyShortEmbedding_smul_of_compactSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {r : ℕ∞ω} (hr : 1 ≤ r) {f : M → F} (hf : Manifold.IsSmoothEmbedding I 𝓘(ℝ, F) r f)
    {R : ℝ} (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧
      IsStrictlyShortEmbedding I 𝓘(ℝ, F) r (fun x ↦ c • f x) ∧ ∀ x, ‖c • f x‖ < R := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : M, ‖f x‖ ≤ B := by
    by_cases hne : (Set.univ : Set M).Nonempty
    · obtain ⟨x₀, -, hx₀⟩ :=
        isCompact_univ.exists_isMaxOn hne hf.contMDiff.continuous.norm.continuousOn
      exact ⟨‖f x₀‖, norm_nonneg _, fun x ↦ hx₀ (mem_univ x)⟩
    · exact ⟨0, le_rfl, fun x ↦ False.elim (hne ⟨x, mem_univ x⟩)⟩
  choose U hU L hL0 hUL using fun x₀ : M ↦ exists_local_mfderiv_bound (hf.contMDiff.of_le hr) x₀
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ interior (U x))
    (fun _ ↦ isOpen_interior) (fun x _ ↦ mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hU x)⟩)
  let Lmax : ℝ := ∑ i ∈ t, L i
  have hLmax0 : 0 ≤ Lmax := Finset.sum_nonneg fun i _ ↦ hL0 i
  have hLmax (x : M) (v : TangentSpace I x) : ‖mfderiv I 𝓘(ℝ, F) f x v‖ ≤ Lmax * ‖v‖ := by
    obtain ⟨i, hit, hxi⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    exact (hUL i x (interior_subset hxi) v).trans <|
      mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ ↦ hL0 j) hit) (norm_nonneg v)
  let c : ℝ := min (1 / (Lmax + 1)) (R / (B + 1)) / 2
  have hc_pos : 0 < c := by positivity
  have hcL : c * Lmax < 1 := by
    have h1 : c ≤ (1 / (Lmax + 1)) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    have h2 : Lmax / (Lmax + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right h1 hLmax0,
      show (1 / (Lmax + 1)) / 2 * Lmax = (Lmax / (Lmax + 1)) / 2 by ring]
  have hcB : c * B < R := by
    have h1 : c ≤ (R / (B + 1)) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    have h2 : B / (B + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right h1 hB0,
      show (R / (B + 1)) / 2 * B = R * (B / (B + 1)) / 2 by ring]
  let e : F ≃L[ℝ] F := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc_pos.ne')
  let ediff : F ≃ₘ^r⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ F :=
    ⟨e.toEquiv, e.contDiff.contMDiff, e.symm.contDiff.contMDiff⟩
  have hcf : (fun x ↦ c • f x) = ediff ∘ f := funext fun x ↦ by
    change c • f x = e (f x)
    simp [e]
  refine ⟨c, hc_pos, ⟨hcf ▸ isSmoothEmbedding_diffeomorph_comp hf ediff, fun x v hv ↦ ?_⟩,
    fun x ↦ ?_⟩
  · have hmf : mvfderiv I (fun y ↦ c • f y) x v = c • mvfderiv I f x v :=
      mvfderiv_comp_hasFDerivAt e.toContinuousLinearMap.hasFDerivAt
        (hf.contMDiff.mdifferentiableAt hr0 (x := x)) v
    rw [norm_mfderiv_eq_norm_mvfderiv, hmf, norm_smul, Real.norm_of_nonneg hc_pos.le,
      ← norm_mfderiv_eq_norm_mvfderiv]
    nlinarith [hLmax x v, norm_pos_iff.mpr hv]
  · rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
    exact (mul_le_mul_of_nonneg_left (hB x) hc_pos.le).trans_lt hcB

/-- The Nash embedding dimension `max 1 (n * (n + 1) * (3 * n + 11) / 2)`. -/
def nashEmbeddingDim (n : ℕ) : ℕ := max 1 (n * (n + 1) * (3 * n + 11) / 2)

/-- Definitional formula for `nashEmbeddingDim n`. -/
theorem nashEmbeddingDim_def (n : ℕ) :
    nashEmbeddingDim n = max 1 (n * (n + 1) * (3 * n + 11) / 2) := by rfl

/-- The Nash embedding dimension is always strictly positive. -/
theorem nashEmbeddingDim_pos (n : ℕ) : 0 < nashEmbeddingDim n :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- In dimension `0`, the Nash embedding dimension equals `1`. -/
@[simp, grind =]
theorem nashEmbeddingDim_zero : nashEmbeddingDim 0 = 1 := by
  simp [nashEmbeddingDim_def]

/-- For every `n : ℕ`, the Nash embedding dimension is at least `n`. -/
theorem le_nashEmbeddingDim (n : ℕ) : n ≤ nashEmbeddingDim n := by
  rw [nashEmbeddingDim_def]
  rcases n with _ | n
  · simp
  · exact le_trans ((Nat.le_div_iff_mul_le zero_lt_two).mpr
      (by rw [mul_assoc]; exact Nat.mul_le_mul_left (n + 1) (by nlinarith))) (le_max_right _ _)

/-! ### 2. Metric, dimension, and compact codimension-0 obstructions -/

section Obstructions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A `C^r` (`1 ≤ r`) short map into a real inner product space does not increase distances. -/
theorem IsShortMap.edist_le_riemannianEDist {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {r : ℕ∞ω} (hr : 1 ≤ r) {f : M → F} (hf : IsShortMap I 𝓘(ℝ, F) r f)
    (x y : M) : edist (f x) (f y) ≤ riemannianEDist I x y := by
  simpa using Manifold.edist_le_mul_riemannianEDist (I := I) (C := 1)
    (hf.contMDiff.of_le hr) one_ne_zero (fun p v ↦ by
      rw [ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm, ← norm_mfderiv_eq_norm_mvfderiv]
      exact ENNReal.ofReal_le_ofReal (hf.norm_mfderiv_le p v)) x y

/-- A `C^r` (`1 ≤ r`) isometric immersion into a real inner product space does not increase
distances. -/
theorem IsIsometricImmersion.edist_le_riemannianEDist {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {r : ℕ∞ω} (hr : 1 ≤ r) {f : M → F}
    (hf : IsIsometricImmersion I 𝓘(ℝ, F) r f) (x y : M) :
    edist (f x) (f y) ≤ riemannianEDist I x y := hf.isShortMap.edist_le_riemannianEDist hr x y

/-- A `C^r` (`1 ≤ r`) isometric immersion preserves the Riemannian path length of curves. -/
theorem IsIsometricImmersion.pathELength_comp
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    {r : ℕ∞ω} (hr : 1 ≤ r) {f : M → N} (hf : IsIsometricImmersion I J r f)
    {γ : ℝ → M} {a b : ℝ} (hγ : MDifferentiableOn 𝓘(ℝ, ℝ) I γ (Set.Ioo a b)) :
    pathELength J (f ∘ γ) a b = pathELength I γ a b := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo]
  refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  change ‖mfderiv 𝓘(ℝ, ℝ) J (f ∘ γ) t (1 : TangentSpace 𝓘(ℝ, ℝ) t)‖ₑ =
    ‖mfderiv 𝓘(ℝ, ℝ) I γ t (1 : TangentSpace 𝓘(ℝ, ℝ) t)‖ₑ
  rw [mfderiv_comp_apply t (hf.mdifferentiableAt hr0 (γ t))
    ((hγ t ht).mdifferentiableAt (isOpen_Ioo.mem_nhds ht)), hf.enorm_mfderiv]

/-- An isometric immersion from a nonempty manifold forces `dim M ≤ dim N`. -/
theorem IsIsometricImmersion.finrank_le [Nonempty M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    {r : ℕ∞ω} {f : M → N} (hf : IsIsometricImmersion I J r f) :
    Module.finrank ℝ E ≤ Module.finrank ℝ F := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have hinj : Injective (mfderiv I J f x).toLinearMap := hf.mfderiv_injective x
  have : FiniteDimensional ℝ (TangentSpace I x) := FiniteDimensional.of_injective _ hinj
  exact LinearMap.finrank_le_finrank_of_injective hinj

/-- No nonempty Riemannian manifold admits a `C^r` isometric immersion into a Euclidean space of
strictly smaller dimension. -/
theorem not_exists_isIsometricImmersion_euclideanSpace_of_lt_finrank [Nonempty M]
    {N : ℕ} (hN : N < Module.finrank ℝ E) (r : ℕ∞ω) :
    ¬ ∃ f : M → EuclideanSpace ℝ (Fin N),
        IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f := by
  rintro ⟨f, hf⟩
  have hle := hf.finrank_le
  rw [finrank_euclideanSpace_fin] at hle
  omega

/-- **Codimension-0 obstruction.** No nonempty compact boundaryless positive-dimensional `C^1`
Riemannian manifold admits a `C^1` isometric immersion into Euclidean space of the same dim. -/
theorem not_exists_isIsometricImmersion_euclideanSpace_of_compactSpace
    [Nonempty M] [CompactSpace M]
    [BoundarylessManifold I M] [IsManifold I 1 M] (hE : 0 < Module.finrank ℝ E) :
    ¬ ∃ f : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
        IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1 f := by
  set n := Module.finrank ℝ E
  rintro ⟨f, hf⟩
  have hloc := hf.isImmersion.isLocalDiffeomorph (by rw [finrank_euclideanSpace_fin]) le_rfl
  have huniv : Set.range f = Set.univ := IsClopen.eq_univ
    ⟨(isCompact_range hf.contMDiff.continuous).isClosed,
      hloc.isLocalHomeomorph.isOpenMap.isOpen_range⟩ (Set.range_nonempty f)
  obtain ⟨r, hr⟩ := (huniv ▸ isCompact_range hf.contMDiff.continuous).isBounded.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin n))
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ : Fin n ↦ max r 0 + 1
  have hv_mem : ‖v‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hr (mem_univ v)
  have hv_sq : (max r 0 + 1) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hE
    simp only [v, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    nlinarith [sq_nonneg (max r 0 + 1)]
  nlinarith [norm_nonneg v, le_max_left r 0, le_max_right r 0]

end Obstructions

/-! ### 3. Sphere and Euclidean base-case witnesses -/

section SphereAndEuclidean

/-- **Base-case witness 1.** Inclusion of the round unit `n`-sphere into an `(n + 1)`-dim space. -/
theorem isIsometricEmbedding_coe_sphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] :
    IsIsometricEmbedding (𝓡 n) 𝓘(ℝ, E) ω ((↑) : Metric.sphere (0 : E) 1 → E) := by
  have hdim : Module.finrank ℝ E = n + 1 := Fact.out
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  refine ⟨⟨contMDiff_coe_sphere.isImmersion_of_injective_mfderiv le_top fun x v w hvw ↦ ?_,
    IsEmbedding.subtypeVal⟩, fun x v w ↦ by
      rw [inner_mfderiv_eq_inner_mvfderiv, ← inner_tangentSpace_sphere]⟩
  exact injective_mvfderiv_subtypeVal_sphere x <| by
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
      mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply]
    exact congrArg (NormedSpace.fromTangentSpace (x : E)) hvw

/-- The canonical inclusion of the round unit `n`-sphere into `ℝ^(n + 1)` is a `C^ω` isometric
embedding. -/
theorem isIsometricEmbedding_coe_sphere_euclideanSpace (n : ℕ) :
    IsIsometricEmbedding (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ω
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  isIsometricEmbedding_coe_sphere

/-- The canonical coordinate inclusion `ℝⁿ → ℝᴺ`, padding with zeros beyond `n`. -/
def euclideanSpaceIncl (n N : ℕ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i : Fin N ↦ if hi : i.val < n then x ⟨i.val, hi⟩ else 0

/-- Definitional formula for the canonical coordinate inclusion `euclideanSpaceIncl n N`. -/
theorem euclideanSpaceIncl_def (n N : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanSpaceIncl n N x =
      WithLp.toLp 2 fun i : Fin N ↦ if hi : i.val < n then x ⟨i.val, hi⟩ else 0 := by rfl

/-- Coordinate evaluation of the canonical inclusion `ℝⁿ → ℝᴺ`, padding with zeros beyond `n`. -/
@[simp, grind =]
theorem euclideanSpaceIncl_apply (n N : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin N) : euclideanSpaceIncl n N x i = if hi : i.val < n then x ⟨i.val, hi⟩ else 0 := by rfl

private def euclideanSpaceInclLinearIsometry {n N : ℕ} (h : n ≤ N) :
    EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun := euclideanSpaceIncl n N
  map_add' _ _ := by
    ext i
    simp only [euclideanSpaceIncl_apply, PiLp.add_apply]
    split_ifs <;> simp
  map_smul' _ _ := by
    ext i
    simp only [euclideanSpaceIncl_apply, PiLp.smul_apply, RingHom.id_apply]
    split_ifs <;> simp
  norm_map' x := by
    change ‖euclideanSpaceIncl n N x‖ = ‖x‖
    have hsq : ‖euclideanSpaceIncl n N x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simpa [euclideanSpaceIncl_apply] using show
          ∑ i : Fin N, ‖if hi : i.val < n then x ⟨i.val, hi⟩ else 0‖ ^ 2 = ∑ i : Fin n, ‖x i‖ ^ 2 by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N ↦ i.val < n),
          Finset.sum_eq_zero (s := Finset.filter (fun i : Fin N ↦ ¬i.val < n) Finset.univ)
            fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2], add_zero]
        exact Finset.sum_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h' ↦ Fin.ext (Fin.mk.inj h'))
          (fun j _ ↦ ⟨Fin.castLE h j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
            by ext; rfl⟩)
          (fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2])
    nlinarith [norm_nonneg (euclideanSpaceIncl n N x), norm_nonneg x]

/-- **Base-case witness 2.** Coordinate inclusion `ℝⁿ ↪ ℝᴺ` (`n ≤ N`) is `C^∞` isometric. -/
theorem isIsometricEmbedding_euclideanSpaceIncl {n N : ℕ} (h : n ≤ N) :
    IsIsometricEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞
      (euclideanSpaceIncl n N) := by
  let L := euclideanSpaceInclLinearIsometry h
  have hmf (x : EuclideanSpace ℝ (Fin n)) (v : TangentSpace (𝓡 n) x) :
      mvfderiv (𝓡 n) L x v = L (NormedSpace.fromTangentSpace x v) := by
    rw [show (L : _ → _) = L.toContinuousLinearMap ∘ id from rfl,
      mvfderiv_comp_hasFDerivAt L.toContinuousLinearMap.hasFDerivAt mdifferentiableAt_id v]
    simp only [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, mfderiv_id,
      ContinuousLinearMap.id_apply]
    rfl
  rw [show euclideanSpaceIncl n N = L from rfl,
    isIsometricEmbedding_iff_isIsometricImmersion_and_isEmbedding,
    isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
  refine ⟨⟨L.toContinuousLinearMap.contDiff.contMDiff, fun x v w ↦ ?_⟩, L.isometry.isEmbedding⟩
  rw [inner_mfderiv_eq_inner_mvfderiv, hmf, hmf, L.inner_map_map]
  rfl

end SphereAndEuclidean

end PaperLib.Geometry.Riemannian

end
