/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.GeneralizedComplex.Linear
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.AddCircle
public import TauCeti.Geometry.Manifold.Instances.OnePoint.FubiniStudy
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.AddCircle
public import TauCeti.Geometry.Symplectic.Manifold.Prod

import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Translate
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Prod
import TauCeti.Geometry.Symplectic.Manifold.Flat

/-!
# Almost Generalized Complex Structures on Smooth Manifolds

Manifold-level pointwise generalized complex geometry: smooth almost generalized complex
structures on finite-dimensional smooth manifolds, pointwise type, constant-type predicates,
minimum type, the type-change locus, canonical constructions (`ofSymplectic`, `ofAlmostComplex`,
`bFieldTransform`, `prod`), genuine smooth type-jumping constructions (`ofAlmostComplexVecPair`),
and explicit constant-type `0`, `1`, and `2` plus smooth non-constant-type structures on products
of smooth surfaces (including `S² × Σ` and closed four-manifolds
`OnePoint ℂ × (AddCircle p × AddCircle q)`).

## Main definitions

* `PaperLib.CotangentFiber`, `PaperLib.GeneralizedTangentFiber`,
  `PaperLib.LinearGeneralizedComplexStructure.toContinuousEndomorphism`.
* `PaperLib.AlmostGeneralizedComplexStructure` (`atPoint`, `contMDiff_toEndomorphism`,
  `toEndomorphism`, `neg`, `pointwiseType`, `IsConstantType`, `HasConstantType`, `minType`,
  `typeChangeLocus`).
* Canonical constructions on `PaperLib.AlmostGeneralizedComplexStructure`: `ofSymplectic`,
  `ofAlmostComplex`, `bFieldTransform`, `prod`, `bivectorAnchor`, `ofAlmostComplexVecPair`, and
  `PaperLib.LinearGeneralizedComplexStructure.ofAlmostComplexVecPair`.
* `PaperLib.addCircleProdAreaForm`: canonical area two-form on `AddCircle p × AddCircle q`.

## Main results

* Under `PaperLib.AlmostGeneralizedComplexStructure`:
  `typeChangeLocus_eq_empty_iff_isConstantType`, `typeChangeLocus_eq_empty_of_hasConstantType`,
  `pointwiseType_le_two_of_finrank_eq_four`, and
  `pointwiseType_eq_zero_or_one_or_two_of_finrank_eq_four`.
* Pointwise-type, constant-type, and type-change-locus theorems for `ofSymplectic`,
  `ofAlmostComplex`, `bFieldTransform`, `prod`, and `ofAlmostComplexVecPair`.
* `PaperLib.isSymplectic_addCircleProdAreaForm`,
  `exists_typeChangeLocus_nonempty_of_almostComplex`,
  `hasConstantType_one_prod_ofAlmostComplex_ofSymplectic`,
  `hasConstantType_two_prod_ofAlmostComplex`, `surface_prod_constant_types`,
  `riemannSphere_torus_constant_types`, `exists_nonConstantType_riemannSphere_torus`.

## References

* N. Hitchin, *Generalized Calabi-Yau manifolds*, Quart. J. Math. 54 (2003), 281--308,
  doi:10.1093/qmath/hag025.
* M. Abouzaid and M. Boyarchenko, *Local structure of generalized complex manifolds*,
  J. Symplectic Geom. 4 (2006), 43--62, doi:10.4310/jsg.2006.v4.n1.a2.
* H. Bursztyn, G. R. Cavalcanti, and M. Gualtieri, *Reduction of Courant algebroids and
  generalized complex structures*, Adv. Math. 211 (2007), 726--765,
  doi:10.1016/j.aim.2006.09.008.
* M. Gualtieri, *Generalized complex geometry*, Ann. of Math. (2) 174 (2011), 75--123,
  doi:10.4007/annals.2011.174.1.3.
* Rafael Torres, *An observation on the existence of stable generalized complex structures on
  ruled surfaces*, arXiv:2501.09325 (2025) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Bundle TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold Topology

namespace PaperLib

section Carrier

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

/-- The cotangent fiber `TangentSpace I x →L[ℝ] ℝ` at a point `x` of a manifold `M`. -/
abbrev CotangentFiber (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (x : M) : Type _ :=
  TangentSpace I x →L[ℝ] ℝ

/-- The generalized tangent fiber `TangentSpace I x × CotangentFiber I M x` at `x : M`. -/
abbrev GeneralizedTangentFiber (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] (x : M) : Type _ :=
  TangentSpace I x × CotangentFiber I M x

/-- The continuous linear endomorphism of `V × (V →L[ℝ] ℝ)` induced by a linear generalized
complex structure `𝓙` on a finite-dimensional real topological vector space `V`. -/
@[expose] def LinearGeneralizedComplexStructure.toContinuousEndomorphism
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    (𝓙 : LinearGeneralizedComplexStructure V) :
    (V × (V →L[ℝ] ℝ)) →L[ℝ] (V × (V →L[ℝ] ℝ)) :=
  let e : (V × Module.Dual ℝ V) ≃ₗ[ℝ] (V × (V →L[ℝ] ℝ)) :=
    LinearEquiv.prodCongr (LinearEquiv.refl ℝ V) LinearMap.toContinuousLinearMap
  (e.toLinearMap.comp (𝓙.toLinearMap.comp e.symm.toLinearMap)).toContinuousLinearMap

@[simp] lemma LinearGeneralizedComplexStructure.toContinuousEndomorphism_apply
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    (𝓙 : LinearGeneralizedComplexStructure V) (u : V × (V →L[ℝ] ℝ)) :
    𝓙.toContinuousEndomorphism u =
      ((𝓙 (u.1, u.2.toLinearMap)).1,
        (𝓙 (u.1, u.2.toLinearMap)).2.toContinuousLinearMap) := rfl

@[simp] lemma LinearGeneralizedComplexStructure.toContinuousEndomorphism_neg
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    (𝓙 : LinearGeneralizedComplexStructure V) :
    (-𝓙).toContinuousEndomorphism = -𝓙.toContinuousEndomorphism := by
  ext u v <;> simp

/-- An almost generalized complex structure on a finite-dimensional smooth manifold `M` assigns
to each point `x : M` a linear generalized complex structure on `TangentSpace I x`, smoothly as a
section of `End(TM ⊕ T*M)`. -/
structure AlmostGeneralizedComplexStructure (I : ModelWithCorners ℝ E H) (M : Type*)
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] where
  /-- The pointwise linear generalized complex structure on `TangentSpace I x`. -/
  atPoint (x : M) : LinearGeneralizedComplexStructure (TangentSpace I x)
  /-- Smoothness of the induced section of `End(TM ⊕ T*M)`. -/
  contMDiff_toEndomorphism :
    ContMDiff I (I.prod 𝓘(ℝ, (E × (E →L[ℝ] ℝ)) →L[ℝ] (E × (E →L[ℝ] ℝ)))) ∞
      (fun x : M ↦
        Bundle.TotalSpace.mk' ((E × (E →L[ℝ] ℝ)) →L[ℝ] (E × (E →L[ℝ] ℝ)))
          (E := fun y : M ↦
            GeneralizedTangentFiber I M y →L[ℝ] GeneralizedTangentFiber I M y)
          x (atPoint x).toContinuousEndomorphism)

end Carrier

namespace AlmostGeneralizedComplexStructure

section Basic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The smooth section of `End(TM ⊕ T*M)` associated with `𝓙`. -/
@[expose] def toEndomorphism (𝓙 : AlmostGeneralizedComplexStructure I M) :
    ContMDiffSection I ((E × (E →L[ℝ] ℝ)) →L[ℝ] (E × (E →L[ℝ] ℝ))) ∞
      (fun x : M ↦ GeneralizedTangentFiber I M x →L[ℝ] GeneralizedTangentFiber I M x) :=
  ⟨fun x ↦ (𝓙.atPoint x).toContinuousEndomorphism, 𝓙.contMDiff_toEndomorphism⟩

@[simp] lemma toEndomorphism_apply (𝓙 : AlmostGeneralizedComplexStructure I M) (x : M) :
    𝓙.toEndomorphism x = (𝓙.atPoint x).toContinuousEndomorphism := rfl

@[ext] lemma ext {𝓙₁ 𝓙₂ : AlmostGeneralizedComplexStructure I M}
    (h : ∀ x : M, 𝓙₁.atPoint x = 𝓙₂.atPoint x) : 𝓙₁ = 𝓙₂ := by
  cases 𝓙₁; cases 𝓙₂; congr; exact funext h

/-- Pointwise evaluation extensionality for almost generalized complex structures. -/
lemma ext_apply {𝓙₁ 𝓙₂ : AlmostGeneralizedComplexStructure I M}
    (h : ∀ (x : M) (u : TangentSpace I x × Module.Dual ℝ (TangentSpace I x)),
      𝓙₁.atPoint x u = 𝓙₂.atPoint x u) : 𝓙₁ = 𝓙₂ :=
  ext fun x ↦ LinearGeneralizedComplexStructure.ext (h x)

/-- Pointwise negation of an almost generalized complex structure. -/
@[expose] def neg (𝓙 : AlmostGeneralizedComplexStructure I M) :
    AlmostGeneralizedComplexStructure I M where
  atPoint x := -𝓙.atPoint x
  contMDiff_toEndomorphism := by
    simpa only [LinearGeneralizedComplexStructure.toContinuousEndomorphism_neg] using
      𝓙.contMDiff_toEndomorphism.clm_bundle_neg

/-- Negation instance on `AlmostGeneralizedComplexStructure I M`. -/
instance : Neg (AlmostGeneralizedComplexStructure I M) := ⟨neg⟩

@[simp] lemma neg_atPoint (𝓙 : AlmostGeneralizedComplexStructure I M) (x : M) :
    (-𝓙).atPoint x = -𝓙.atPoint x := rfl

@[simp] lemma neg_neg (𝓙 : AlmostGeneralizedComplexStructure I M) : -(-𝓙) = 𝓙 :=
  ext_apply fun x u ↦ by simp

/-- The pointwise type `x ↦ (𝓙.atPoint x).type` of an almost generalized complex structure. -/
@[expose] def pointwiseType (𝓙 : AlmostGeneralizedComplexStructure I M) (x : M) : ℕ :=
  (𝓙.atPoint x).type

lemma pointwiseType_def (𝓙 : AlmostGeneralizedComplexStructure I M) (x : M) :
    𝓙.pointwiseType x = (𝓙.atPoint x).type := rfl

@[simp] theorem pointwiseType_neg (𝓙 : AlmostGeneralizedComplexStructure I M) (x : M) :
    (-𝓙).pointwiseType x = 𝓙.pointwiseType x := by
  have hank : ((-𝓙).atPoint x).anchorCotangent = -(𝓙.atPoint x).anchorCotangent :=
    LinearMap.ext fun α ↦ by simp
  rw [pointwiseType_def, pointwiseType_def, LinearGeneralizedComplexStructure.type_def,
    LinearGeneralizedComplexStructure.type_def, hank, LinearMap.ker_neg]

/-- `𝓙` has constant type if its pointwise type agrees across all points of `M`. -/
@[expose] def IsConstantType (𝓙 : AlmostGeneralizedComplexStructure I M) : Prop :=
  ∀ x y : M, 𝓙.pointwiseType x = 𝓙.pointwiseType y

lemma isConstantType_def (𝓙 : AlmostGeneralizedComplexStructure I M) :
    𝓙.IsConstantType = ∀ x y : M, 𝓙.pointwiseType x = 𝓙.pointwiseType y := rfl

lemma isConstantType_iff (𝓙 : AlmostGeneralizedComplexStructure I M) :
    𝓙.IsConstantType ↔ ∀ x y : M, 𝓙.pointwiseType x = 𝓙.pointwiseType y := Iff.rfl

/-- `𝓙` has constant type `k` if `𝓙.pointwiseType x = k` at every point `x : M`. -/
@[expose] def HasConstantType (𝓙 : AlmostGeneralizedComplexStructure I M) (k : ℕ) : Prop :=
  ∀ x : M, 𝓙.pointwiseType x = k

lemma hasConstantType_def (𝓙 : AlmostGeneralizedComplexStructure I M) (k : ℕ) :
    𝓙.HasConstantType k = ∀ x : M, 𝓙.pointwiseType x = k := rfl

lemma hasConstantType_iff (𝓙 : AlmostGeneralizedComplexStructure I M) (k : ℕ) :
    𝓙.HasConstantType k ↔ ∀ x : M, 𝓙.pointwiseType x = k := Iff.rfl

/-- Having constant type `k` implies having constant type. -/
theorem HasConstantType.isConstantType {𝓙 : AlmostGeneralizedComplexStructure I M} {k : ℕ}
    (hk : 𝓙.HasConstantType k) : 𝓙.IsConstantType := fun x y ↦ (hk x).trans (hk y).symm

/-- On a nonempty manifold, the constant type of `𝓙` is unique when it exists. -/
theorem HasConstantType.eq [Nonempty M] {𝓙 : AlmostGeneralizedComplexStructure I M}
    {k₁ k₂ : ℕ} (h₁ : 𝓙.HasConstantType k₁) (h₂ : 𝓙.HasConstantType k₂) :
    k₁ = k₂ := by
  obtain ⟨x⟩ := ‹Nonempty M›; exact (h₁ x).symm.trans (h₂ x)

/-- `𝓙` has constant type if and only if it has constant type `k` for some `k : ℕ`. -/
theorem isConstantType_iff_exists_hasConstantType (𝓙 : AlmostGeneralizedComplexStructure I M) :
    𝓙.IsConstantType ↔ ∃ k : ℕ, 𝓙.HasConstantType k := by
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    exact ⟨fun h ↦ ⟨𝓙.pointwiseType x₀, fun x ↦ h x x₀⟩,
      fun ⟨_, hk⟩ ↦ hk.isConstantType⟩
  · rw [not_nonempty_iff] at hM
    exact ⟨fun _ ↦ ⟨0, fun x ↦ hM.elim x⟩, fun _ x ↦ hM.elim x⟩

/-- The minimum pointwise type `sInf (Set.range 𝓙.pointwiseType)` of `𝓙` on `M`
(defaulting to `0` if `M` is empty). -/
@[expose] def minType (𝓙 : AlmostGeneralizedComplexStructure I M) : ℕ :=
  sInf (Set.range 𝓙.pointwiseType)

lemma minType_def (𝓙 : AlmostGeneralizedComplexStructure I M) :
    𝓙.minType = sInf (Set.range 𝓙.pointwiseType) := rfl

/-- At every point `x : M`, `𝓙.minType ≤ 𝓙.pointwiseType x`. -/
theorem minType_le (𝓙 : AlmostGeneralizedComplexStructure I M) (x : M) :
    𝓙.minType ≤ 𝓙.pointwiseType x := Nat.sInf_le (Set.mem_range_self x)

/-- On a nonempty manifold, `𝓙.minType` is attained at some point of `M`. -/
theorem exists_pointwiseType_eq_minType [Nonempty M]
    (𝓙 : AlmostGeneralizedComplexStructure I M) :
    ∃ x : M, 𝓙.pointwiseType x = 𝓙.minType := by
  obtain ⟨x, hx⟩ := Nat.sInf_mem (Set.range_nonempty 𝓙.pointwiseType); exact ⟨x, hx⟩

/-- On a nonempty manifold, if `𝓙` has constant type `k`, then `𝓙.minType = k`. -/
theorem minType_eq_of_hasConstantType [Nonempty M]
    (𝓙 : AlmostGeneralizedComplexStructure I M) {k : ℕ} (hk : 𝓙.HasConstantType k) :
    𝓙.minType = k := by
  obtain ⟨x, hx⟩ := 𝓙.exists_pointwiseType_eq_minType; exact hx.symm.trans (hk x)

/-- The **type-change locus** `{x : M | 𝓙.minType < 𝓙.pointwiseType x}` of points where the
pointwise type strictly exceeds the minimum type on `M`. -/
@[expose] def typeChangeLocus (𝓙 : AlmostGeneralizedComplexStructure I M) : Set M :=
  {x : M | 𝓙.minType < 𝓙.pointwiseType x}

lemma typeChangeLocus_def (𝓙 : AlmostGeneralizedComplexStructure I M) :
    𝓙.typeChangeLocus = {x : M | 𝓙.minType < 𝓙.pointwiseType x} := rfl

@[simp, grind =] lemma mem_typeChangeLocus_iff (𝓙 : AlmostGeneralizedComplexStructure I M)
    (x : M) : x ∈ 𝓙.typeChangeLocus ↔ 𝓙.minType < 𝓙.pointwiseType x := Iff.rfl

/-- If `𝓙` has constant type `k`, then its type-change locus is empty. -/
theorem typeChangeLocus_eq_empty_of_hasConstantType
    (𝓙 : AlmostGeneralizedComplexStructure I M) {k : ℕ} (hk : 𝓙.HasConstantType k) :
    𝓙.typeChangeLocus = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  rw [mem_typeChangeLocus_iff] at hx
  have hle : k ≤ 𝓙.minType :=
    le_csInf ⟨𝓙.pointwiseType x, x, rfl⟩ fun _ ⟨y, hy⟩ ↦ by have := hk y; omega
  have := hk x; omega

/-- The type-change locus of `𝓙` is empty if and only if `𝓙` has constant type. -/
theorem typeChangeLocus_eq_empty_iff_isConstantType
    (𝓙 : AlmostGeneralizedComplexStructure I M) :
    𝓙.typeChangeLocus = ∅ ↔ 𝓙.IsConstantType := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ ?_⟩
  · have hx : x ∉ 𝓙.typeChangeLocus := by simp [h]
    have hy : y ∉ 𝓙.typeChangeLocus := by simp [h]
    rw [mem_typeChangeLocus_iff] at hx hy
    have := 𝓙.minType_le x; have := 𝓙.minType_le y; omega
  · obtain ⟨k, hk⟩ := 𝓙.isConstantType_iff_exists_hasConstantType.mp h
    exact 𝓙.typeChangeLocus_eq_empty_of_hasConstantType hk

/-- Twice the pointwise type is at most the real dimension of the model space `E`. -/
theorem two_mul_pointwiseType_le_finrank
    (𝓙 : AlmostGeneralizedComplexStructure I M) (x : M) :
    2 * 𝓙.pointwiseType x ≤ Module.finrank ℝ E := (𝓙.atPoint x).two_mul_type_le_finrank

/-- On a smooth four-manifold (`Module.finrank ℝ E = 4`), the pointwise type is at most `2`. -/
theorem pointwiseType_le_two_of_finrank_eq_four
    (hE : Module.finrank ℝ E = 4) (𝓙 : AlmostGeneralizedComplexStructure I M) (x : M) :
    𝓙.pointwiseType x ≤ 2 := (𝓙.atPoint x).type_le_two_of_finrank_eq_four hE

/-- On a smooth four-manifold (`Module.finrank ℝ E = 4`), the pointwise type is `0`, `1`, or
`2`. -/
theorem pointwiseType_eq_zero_or_one_or_two_of_finrank_eq_four
    (hE : Module.finrank ℝ E = 4) (𝓙 : AlmostGeneralizedComplexStructure I M) (x : M) :
    𝓙.pointwiseType x = 0 ∨ 𝓙.pointwiseType x = 1 ∨ 𝓙.pointwiseType x = 2 :=
  (𝓙.atPoint x).type_eq_zero_or_one_or_two_of_finrank_eq_four hE
end Basic

section BlockHelpers
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

private def blockEndomorphism
    (P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (Q : ∀ x : M, CotangentFiber I M x →L[ℝ] TangentSpace I x)
    (R : ∀ x : M, TangentSpace I x →L[ℝ] CotangentFiber I M x)
    (S : ∀ x : M, CotangentFiber I M x →L[ℝ] CotangentFiber I M x) (x : M) :
    GeneralizedTangentFiber I M x →L[ℝ] GeneralizedTangentFiber I M x :=
  ContinuousLinearMap.prod
    ((P x).comp (ContinuousLinearMap.fst ℝ _ _) + (Q x).comp (ContinuousLinearMap.snd ℝ _ _))
    ((R x).comp (ContinuousLinearMap.fst ℝ _ _) + (S x).comp (ContinuousLinearMap.snd ℝ _ _))

@[simp] private lemma blockEndomorphism_apply
    (P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (Q : ∀ x : M, CotangentFiber I M x →L[ℝ] TangentSpace I x)
    (R : ∀ x : M, TangentSpace I x →L[ℝ] CotangentFiber I M x)
    (S : ∀ x : M, CotangentFiber I M x →L[ℝ] CotangentFiber I M x)
    (x : M) (u : GeneralizedTangentFiber I M x) :
    blockEndomorphism P Q R S x u = (P x u.1 + Q x u.2, R x u.1 + S x u.2) := rfl

private theorem contMDiff_blockEndomorphism [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    {Q : ∀ x : M, CotangentFiber I M x →L[ℝ] TangentSpace I x}
    {R : ∀ x : M, TangentSpace I x →L[ℝ] CotangentFiber I M x}
    {S : ∀ x : M, CotangentFiber I M x →L[ℝ] CotangentFiber I M x}
    (hP : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (P x)))
    (hQ : ContMDiff I (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] E)
        (E := fun y : M ↦ CotangentFiber I M y →L[ℝ] TangentSpace I y) x (Q x)))
    (hR : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] (E →L[ℝ] ℝ))) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] (E →L[ℝ] ℝ))
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] CotangentFiber I M y) x (R x)))
    (hS : ContMDiff I (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))) ∞
      (fun x ↦ TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))
        (E := fun y : M ↦ CotangentFiber I M y →L[ℝ] CotangentFiber I M y) x (S x))) :
    ContMDiff I (I.prod 𝓘(ℝ, (E × (E →L[ℝ] ℝ)) →L[ℝ] (E × (E →L[ℝ] ℝ)))) ∞
      (fun x ↦ TotalSpace.mk' ((E × (E →L[ℝ] ℝ)) →L[ℝ] (E × (E →L[ℝ] ℝ)))
        (E := fun y : M ↦ GeneralizedTangentFiber I M y →L[ℝ] GeneralizedTangentFiber I M y)
        x (blockEndomorphism P Q R S x)) := by
  rw [TauCeti.contMDiff_hom_bundle_iff]
  intro q
  have hq : ContMDiffAt (I.prod 𝓘(ℝ, E × (E →L[ℝ] ℝ))) (I.prod 𝓘(ℝ, E)) ∞
      (fun r : TotalSpace (E × (E →L[ℝ] ℝ)) (GeneralizedTangentFiber I M) ↦
        TotalSpace.mk' E (E := TangentSpace I) r.proj r.snd.1) q ∧
      ContMDiffAt (I.prod 𝓘(ℝ, E × (E →L[ℝ] ℝ))) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun r : TotalSpace (E × (E →L[ℝ] ℝ)) (GeneralizedTangentFiber I M) ↦
        TotalSpace.mk' (E →L[ℝ] ℝ) (E := CotangentFiber I M) r.proj r.snd.2) q :=
    (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I)
      (E₂ := CotangentFiber I M)).mp contMDiffAt_id
  have hproj : ContMDiffAt (I.prod 𝓘(ℝ, E × (E →L[ℝ] ℝ))) I ∞
      (fun r : TotalSpace (E × (E →L[ℝ] ℝ)) (GeneralizedTangentFiber I M) ↦ r.proj) q :=
    (contMDiff_proj _).contMDiffAt
  have h1 : ContMDiffAt (I.prod 𝓘(ℝ, E × (E →L[ℝ] ℝ))) (I.prod 𝓘(ℝ, E)) ∞
      (fun r : TotalSpace (E × (E →L[ℝ] ℝ)) (GeneralizedTangentFiber I M) ↦
        TotalSpace.mk' E (E := TangentSpace I) r.proj (P r.proj r.snd.1 + Q r.proj r.snd.2)) q :=
    (((hP q.proj).comp q hproj).clm_bundle_apply hq.1).add_sectionAlong
      (((hQ q.proj).comp q hproj).clm_bundle_apply hq.2)
  have h2 : ContMDiffAt (I.prod 𝓘(ℝ, E × (E →L[ℝ] ℝ))) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun r : TotalSpace (E × (E →L[ℝ] ℝ)) (GeneralizedTangentFiber I M) ↦
        TotalSpace.mk' (E →L[ℝ] ℝ) (E := CotangentFiber I M) r.proj
          (R r.proj r.snd.1 + S r.proj r.snd.2)) q :=
    (((hR q.proj).comp q hproj).clm_bundle_apply hq.1).add_sectionAlong
      (((hS q.proj).comp q hproj).clm_bundle_apply hq.2)
  exact (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I)
    (E₂ := CotangentFiber I M)).mpr ⟨h1, h2⟩

private theorem contMDiff_zeroHomBundle
    {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {E₁ E₂ : M → Type*}
    [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℝ (E₁ x)] [∀ x, TopologicalSpace (E₁ x)]
    [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
    [∀ x, AddCommGroup (E₂ x)] [∀ x, Module ℝ (E₂ x)] [∀ x, TopologicalSpace (E₂ x)]
    [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul ℝ (E₂ x)]
    [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂] :
    ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) ∞
      (fun x : M ↦
        TotalSpace.mk' (F₁ →L[ℝ] F₂) (E := fun y ↦ E₁ y →L[ℝ] E₂ y) x 0) :=
  contMDiff_zeroSection ℝ (fun y ↦ E₁ y →L[ℝ] E₂ y)

private theorem contMDiff_idHomBundle
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E₁ : M → Type*}
    [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℝ (E₁ x)] [∀ x, TopologicalSpace (E₁ x)]
    [∀ x, IsTopologicalAddGroup (E₁ x)] [∀ x, ContinuousSMul ℝ (E₁ x)]
    [TopologicalSpace (TotalSpace F E₁)] [FiberBundle F E₁] [VectorBundle ℝ F E₁]
    [FiniteDimensional ℝ F] :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x : M ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ E₁ y →L[ℝ] E₁ y) x
        (ContinuousLinearMap.id ℝ (E₁ x))) :=
  (TauCeti.contMDiff_hom_bundle_iff (E₁ := E₁) (E₂ := E₁) _).mpr contMDiff_id

private theorem contMDiff_twoFormFlat [IsManifold I ∞ M] (B : SmoothTwoForm I M) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] (E →L[ℝ] ℝ))) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] (E →L[ℝ] ℝ))
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] CotangentFiber I M y) x (B.flat x)) :=
  B.contMDiff_flat

end BlockHelpers

section Constructions
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The almost generalized complex structure induced by a symplectic two-form `σ` on `M`. -/
@[expose] def ofSymplectic (σ : SmoothTwoForm I M) (hσ : σ.IsSymplectic) :
    AlmostGeneralizedComplexStructure I M where
  atPoint x :=
    LinearGeneralizedComplexStructure.ofSymplectic (hσ.isNondegenerate.symplecticFormAt x)
  contMDiff_toEndomorphism := by
    have hflat := contMDiff_twoFormFlat σ
    have hinv := (hflat.clm_bundle_inverse hσ.isNondegenerate.isInvertible_flat).clm_bundle_neg
    have hblk := contMDiff_blockEndomorphism
      (P := fun _ ↦ 0) (Q := fun x ↦ -(σ.flat x).inverse) (R := fun x ↦ σ.flat x)
      (S := fun _ ↦ 0) contMDiff_zeroHomBundle hinv hflat contMDiff_zeroHomBundle
    refine hblk.congr fun x ↦ TotalSpace.ext rfl (heq_of_eq ?_)
    refine ContinuousLinearMap.ext fun u ↦ Prod.ext ?_ (ContinuousLinearMap.ext fun v ↦ ?_)
    · have hsymm : ((hσ.isNondegenerate.symplecticFormAt x).toBilinForm.toDual
            (hσ.isNondegenerate.symplecticFormAt x).nondegenerate).symm u.2.toLinearMap =
          (σ.flat x).inverse u.2 := by
        apply (hσ.isNondegenerate.isInvertible_flat x).injective
        ext w
        calc (σ.flat x) (((hσ.isNondegenerate.symplecticFormAt x).toBilinForm.toDual
              (hσ.isNondegenerate.symplecticFormAt x).nondegenerate).symm u.2.toLinearMap) w
            = (hσ.isNondegenerate.symplecticFormAt x)
                (((hσ.isNondegenerate.symplecticFormAt x).toBilinForm.toDual
                  (hσ.isNondegenerate.symplecticFormAt x).nondegenerate).symm u.2.toLinearMap)
                w := by
              rw [SmoothTwoForm.flat_apply,
                ← SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
          _ = u.2 w := by
              have h1 := ((hσ.isNondegenerate.symplecticFormAt x).toBilinForm.toDual
                (hσ.isNondegenerate.symplecticFormAt x).nondegenerate).apply_symm_apply
                u.2.toLinearMap
              exact LinearMap.congr_fun h1 w
          _ = (σ.flat x) ((σ.flat x).inverse u.2) w := by
              rw [(hσ.isNondegenerate.isInvertible_flat x).self_apply_inverse]
      simp [hsymm]
    · simp

@[simp] lemma atPoint_ofSymplectic (σ : SmoothTwoForm I M)
    (hσ : σ.IsSymplectic) (x : M) : (ofSymplectic σ hσ).atPoint x =
      LinearGeneralizedComplexStructure.ofSymplectic (hσ.isNondegenerate.symplecticFormAt x) := rfl

@[simp] theorem pointwiseType_ofSymplectic (σ : SmoothTwoForm I M)
    (hσ : σ.IsSymplectic) (x : M) : (ofSymplectic σ hσ).pointwiseType x = 0 :=
  LinearGeneralizedComplexStructure.type_ofSymplectic (hσ.isNondegenerate.symplecticFormAt x)

/-- Every symplectic almost generalized complex structure has constant type `0`. -/
theorem hasConstantType_ofSymplectic (σ : SmoothTwoForm I M)
    (hσ : σ.IsSymplectic) : (ofSymplectic σ hσ).HasConstantType 0 :=
  pointwiseType_ofSymplectic σ hσ

/-- Every symplectic almost generalized complex structure has constant type. -/
@[simp] theorem isConstantType_ofSymplectic (σ : SmoothTwoForm I M)
    (hσ : σ.IsSymplectic) : (ofSymplectic σ hσ).IsConstantType :=
  (hasConstantType_ofSymplectic σ hσ).isConstantType

/-- Every symplectic almost generalized complex structure has empty type-change locus. -/
@[simp] theorem typeChangeLocus_ofSymplectic (σ : SmoothTwoForm I M)
    (hσ : σ.IsSymplectic) : (ofSymplectic σ hσ).typeChangeLocus = ∅ :=
  typeChangeLocus_eq_empty_of_hasConstantType _ (hasConstantType_ofSymplectic σ hσ)

/-- The almost generalized complex structure induced by a smooth almost complex structure `J`. -/
@[expose] def ofAlmostComplex (J : SmoothAlmostComplexStructure I M) :
    AlmostGeneralizedComplexStructure I M where
  atPoint x := LinearGeneralizedComplexStructure.ofAlmostComplex (J.almostComplexStructureAt x)
  contMDiff_toEndomorphism := by
    let S : ∀ x : M, CotangentFiber I M x →L[ℝ] CotangentFiber I M x := fun x ↦
      { toFun := fun α ↦ α.comp (J.toEndomorphism x)
        map_add' := fun α β ↦ by ext v; simp
        map_smul' := fun c α ↦ by ext v; simp }
    have hS : ContMDiff I (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))) ∞
        (fun x ↦ TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))
          (E := fun y : M ↦ CotangentFiber I M y →L[ℝ] CotangentFiber I M y) x (S x)) := by
      rw [TauCeti.contMDiff_hom_bundle_iff]
      exact (contMDiff_id :
        ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
          (fun q : TotalSpace (E →L[ℝ] ℝ) (CotangentFiber I M) ↦ q)).clm_bundle_comp
          (J.toEndomorphism.contMDiff.comp (contMDiff_proj _))
    have hblk := contMDiff_blockEndomorphism
      (P := fun x ↦ -J.toEndomorphism x) (Q := fun _ ↦ 0) (R := fun _ ↦ 0) (S := S)
      J.toEndomorphism.contMDiff.clm_bundle_neg contMDiff_zeroHomBundle contMDiff_zeroHomBundle hS
    refine hblk.congr fun x ↦ TotalSpace.ext rfl (heq_of_eq ?_)
    refine ContinuousLinearMap.ext fun u ↦ Prod.ext ?_ (ContinuousLinearMap.ext fun v ↦ ?_)
    · simp
    · simp only [blockEndomorphism_apply, zero_apply, zero_add]
      exact congrArg u.2 (J.almostComplexStructureAt_apply x v)

@[simp] lemma atPoint_ofAlmostComplex (J : SmoothAlmostComplexStructure I M) (x : M) :
    (ofAlmostComplex J).atPoint x =
      LinearGeneralizedComplexStructure.ofAlmostComplex (J.almostComplexStructureAt x) := rfl

@[simp] theorem pointwiseType_ofAlmostComplex (J : SmoothAlmostComplexStructure I M) (x : M) :
    (ofAlmostComplex J).pointwiseType x = Module.finrank ℝ E / 2 :=
  LinearGeneralizedComplexStructure.type_ofAlmostComplex (J.almostComplexStructureAt x)

/-- `ofAlmostComplex J` has constant type `Module.finrank ℝ E / 2`. -/
theorem hasConstantType_ofAlmostComplex (J : SmoothAlmostComplexStructure I M) :
    (ofAlmostComplex J).HasConstantType (Module.finrank ℝ E / 2) :=
  pointwiseType_ofAlmostComplex J

/-- On a smooth surface (`Module.finrank ℝ E = 2`), `ofAlmostComplex J` has constant type `1`. -/
theorem hasConstantType_ofAlmostComplex_of_finrank_eq_two (hE : Module.finrank ℝ E = 2)
    (J : SmoothAlmostComplexStructure I M) : (ofAlmostComplex J).HasConstantType 1 := by
  intro x; rw [pointwiseType_ofAlmostComplex, hE]

/-- On a smooth four-manifold (`Module.finrank ℝ E = 4`), `ofAlmostComplex J` has constant
type `2`. -/
theorem hasConstantType_ofAlmostComplex_of_finrank_eq_four (hE : Module.finrank ℝ E = 4)
    (J : SmoothAlmostComplexStructure I M) : (ofAlmostComplex J).HasConstantType 2 := by
  intro x; rw [pointwiseType_ofAlmostComplex, hE]

/-- `ofAlmostComplex J` has constant type. -/
@[simp] theorem isConstantType_ofAlmostComplex (J : SmoothAlmostComplexStructure I M) :
    (ofAlmostComplex J).IsConstantType := (hasConstantType_ofAlmostComplex J).isConstantType

/-- `ofAlmostComplex J` has empty type-change locus. -/
@[simp] theorem typeChangeLocus_ofAlmostComplex (J : SmoothAlmostComplexStructure I M) :
    (ofAlmostComplex J).typeChangeLocus = ∅ :=
  typeChangeLocus_eq_empty_of_hasConstantType _ (hasConstantType_ofAlmostComplex J)

/-- Pointwise `B`-field gauge transform `e^B ∘ 𝓙 ∘ e^{-B}` of `𝓙` by a smooth two-form
`B`. -/
@[expose] def bFieldTransform (B : SmoothTwoForm I M)
    (𝓙 : AlmostGeneralizedComplexStructure I M) : AlmostGeneralizedComplexStructure I M where
  atPoint x := (𝓙.atPoint x).bFieldTransform (B.bilinFormAt x) (SmoothForm.isAlt_bilinFormAt B x)
  contMDiff_toEndomorphism := by
    let eB (s : ℝ) (x : M) :
        GeneralizedTangentFiber I M x →L[ℝ] GeneralizedTangentFiber I M x :=
      blockEndomorphism (fun y ↦ ContinuousLinearMap.id ℝ (TangentSpace I y)) (fun _ ↦ 0)
        (fun y ↦ s • B.flat y) (fun y ↦ ContinuousLinearMap.id ℝ (CotangentFiber I M y)) x
    have heB (s : ℝ) :
        ContMDiff I (I.prod 𝓘(ℝ, (E × (E →L[ℝ] ℝ)) →L[ℝ] (E × (E →L[ℝ] ℝ)))) ∞
          (fun x ↦
            TotalSpace.mk' ((E × (E →L[ℝ] ℝ)) →L[ℝ] (E × (E →L[ℝ] ℝ)))
              (E := fun y : M ↦
                GeneralizedTangentFiber I M y →L[ℝ] GeneralizedTangentFiber I M y)
              x (eB s x)) := by
      refine contMDiff_blockEndomorphism contMDiff_idHomBundle contMDiff_zeroHomBundle ?_
        contMDiff_idHomBundle
      exact contMDiff_const.smul_section (contMDiff_twoFormFlat B)
    have hcomp := (heB 1).clm_bundle_comp (𝓙.contMDiff_toEndomorphism.clm_bundle_comp (heB (-1)))
    refine hcomp.congr fun x ↦ TotalSpace.ext rfl (heq_of_eq ?_)
    refine ContinuousLinearMap.ext fun u ↦ Prod.ext ?_ (ContinuousLinearMap.ext fun v ↦ ?_)
    · have hB : -(B.bilinFormAt x u.1) = (-1 : ℝ) • (B.flat x u.1).toLinearMap := by
        ext w; simp
      simp [eB, hB, add_comm]
    · have hB : -(B.bilinFormAt x u.1) = (-1 : ℝ) • (B.flat x u.1).toLinearMap := by
        ext w; simp
      simp [eB, hB, add_comm]

lemma bFieldTransform_def (B : SmoothTwoForm I M) (𝓙 : AlmostGeneralizedComplexStructure I M) :
    bFieldTransform B 𝓙 =
      ⟨fun x ↦
          (𝓙.atPoint x).bFieldTransform (B.bilinFormAt x) (SmoothForm.isAlt_bilinFormAt B x),
        (bFieldTransform B 𝓙).contMDiff_toEndomorphism⟩ := rfl

@[simp] lemma atPoint_bFieldTransform (B : SmoothTwoForm I M)
    (𝓙 : AlmostGeneralizedComplexStructure I M) (x : M) : (bFieldTransform B 𝓙).atPoint x =
      (𝓙.atPoint x).bFieldTransform (B.bilinFormAt x) (SmoothForm.isAlt_bilinFormAt B x) := rfl

@[simp] lemma bFieldTransform_zero (𝓙 : AlmostGeneralizedComplexStructure I M) :
    bFieldTransform 0 𝓙 = 𝓙 :=
  ext fun x ↦ by simp [(SmoothForm.bilinFormAt_eq_zero_iff (0 : SmoothTwoForm I M) x).mpr rfl]

@[simp] theorem pointwiseType_bFieldTransform (B : SmoothTwoForm I M)
    (𝓙 : AlmostGeneralizedComplexStructure I M) (x : M) :
    (bFieldTransform B 𝓙).pointwiseType x = 𝓙.pointwiseType x :=
  (𝓙.atPoint x).type_bFieldTransform (B.bilinFormAt x) (SmoothForm.isAlt_bilinFormAt B x)

@[simp] theorem minType_bFieldTransform (B : SmoothTwoForm I M)
    (𝓙 : AlmostGeneralizedComplexStructure I M) :
    (bFieldTransform B 𝓙).minType = 𝓙.minType := by
  have hr : Set.range (bFieldTransform B 𝓙).pointwiseType = Set.range 𝓙.pointwiseType := by
    ext n; simp
  rw [minType_def, minType_def, hr]

@[simp] theorem typeChangeLocus_bFieldTransform (B : SmoothTwoForm I M)
    (𝓙 : AlmostGeneralizedComplexStructure I M) :
    (bFieldTransform B 𝓙).typeChangeLocus = 𝓙.typeChangeLocus := by ext x; simp

@[simp] theorem hasConstantType_bFieldTransform_iff (B : SmoothTwoForm I M)
    (𝓙 : AlmostGeneralizedComplexStructure I M) (k : ℕ) :
    (bFieldTransform B 𝓙).HasConstantType k ↔ 𝓙.HasConstantType k := by
  simp only [hasConstantType_iff, pointwiseType_bFieldTransform]

@[simp] theorem isConstantType_bFieldTransform_iff (B : SmoothTwoForm I M)
    (𝓙 : AlmostGeneralizedComplexStructure I M) :
    (bFieldTransform B 𝓙).IsConstantType ↔ 𝓙.IsConstantType := by
  simp only [isConstantType_iff, pointwiseType_bFieldTransform]
end Constructions

section Prod
variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

/-- The product almost generalized complex structure on `M × N`, acting at `p = (x, y)` as
`(𝓙₁.atPoint x).directSum (𝓙₂.atPoint y)` under `TangentSpace (I.prod I') p = E × F`. -/
@[expose] def prod (𝓙₁ : AlmostGeneralizedComplexStructure I M)
    (𝓙₂ : AlmostGeneralizedComplexStructure I' N) :
    AlmostGeneralizedComplexStructure (I.prod I') (M × N) where
  atPoint p := (𝓙₁.atPoint p.1).directSum (𝓙₂.atPoint p.2)
  contMDiff_toEndomorphism := by
    rw [TauCeti.contMDiff_hom_bundle_iff]
    intro q
    have hq : ContMDiffAt ((I.prod I').prod 𝓘(ℝ, (E × F) × ((E × F) →L[ℝ] ℝ)))
        ((I.prod I').prod 𝓘(ℝ, E × F)) ∞
        (fun r : TotalSpace ((E × F) × ((E × F) →L[ℝ] ℝ))
            (GeneralizedTangentFiber (I.prod I') (M × N)) ↦
          TotalSpace.mk' (E × F) (E := TangentSpace (I.prod I')) r.proj r.snd.1) q ∧
        ContMDiffAt ((I.prod I').prod 𝓘(ℝ, (E × F) × ((E × F) →L[ℝ] ℝ)))
        ((I.prod I').prod 𝓘(ℝ, (E × F) →L[ℝ] ℝ)) ∞
        (fun r : TotalSpace ((E × F) × ((E × F) →L[ℝ] ℝ))
            (GeneralizedTangentFiber (I.prod I') (M × N)) ↦
          TotalSpace.mk' ((E × F) →L[ℝ] ℝ) (E := CotangentFiber (I.prod I') (M × N))
            r.proj r.snd.2) q :=
      (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace (I.prod I'))
        (E₂ := CotangentFiber (I.prod I') (M × N))).mp contMDiffAt_id
    have ht := (contMDiff_equivTangentBundleProd
      (I := I) (M := M) (I' := I') (M' := N)).contMDiffAt.comp q hq.1
    let cotSplit := CotangentBundle.prodDiffeomorph I I' M N
    have hc := cotSplit.contMDiff.contMDiffAt.comp q hq.2
    have hc1 : ContMDiffAt ((I.prod I').prod 𝓘(ℝ, (E × F) × ((E × F) →L[ℝ] ℝ)))
        (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun r : TotalSpace ((E × F) × ((E × F) →L[ℝ] ℝ))
            (GeneralizedTangentFiber (I.prod I') (M × N)) ↦
          TotalSpace.mk' (E →L[ℝ] ℝ) (E := CotangentFiber I M) r.proj.1
            (r.snd.2 ∘L mfderiv I (I.prod I') (fun x : M ↦ (x, r.proj.2)) r.proj.1)) q :=
      hc.fst.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦
        (CotangentBundle.prodDiffeomorph_fst
          (TotalSpace.mk' ((E × F) →L[ℝ] ℝ) r.proj r.snd.2)).symm)
    have hc2 : ContMDiffAt ((I.prod I').prod 𝓘(ℝ, (E × F) × ((E × F) →L[ℝ] ℝ)))
        (I'.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
        (fun r : TotalSpace ((E × F) × ((E × F) →L[ℝ] ℝ))
            (GeneralizedTangentFiber (I.prod I') (M × N)) ↦
          TotalSpace.mk' (F →L[ℝ] ℝ) (E := CotangentFiber I' N) r.proj.2
            (r.snd.2 ∘L mfderiv I' (I.prod I') (fun y : N ↦ (r.proj.1, y)) r.proj.2)) q :=
      hc.snd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦
        (CotangentBundle.prodDiffeomorph_snd
          (TotalSpace.mk' ((E × F) →L[ℝ] ℝ) r.proj r.snd.2)).symm)
    have hproj1 :
        ContMDiffAt ((I.prod I').prod 𝓘(ℝ, (E × F) × ((E × F) →L[ℝ] ℝ))) I ∞
          (fun r : TotalSpace ((E × F) × ((E × F) →L[ℝ] ℝ))
              (GeneralizedTangentFiber (I.prod I') (M × N)) ↦ r.proj.1) q :=
      contMDiff_fst.contMDiffAt.comp q ((contMDiff_proj _).contMDiffAt)
    have hproj2 :
        ContMDiffAt ((I.prod I').prod 𝓘(ℝ, (E × F) × ((E × F) →L[ℝ] ℝ))) I' ∞
          (fun r : TotalSpace ((E × F) × ((E × F) →L[ℝ] ℝ))
              (GeneralizedTangentFiber (I.prod I') (M × N)) ↦ r.proj.2) q :=
      contMDiff_snd.contMDiffAt.comp q ((contMDiff_proj _).contMDiffAt)
    have hp1 : ContMDiffAt ((I.prod I').prod 𝓘(ℝ, (E × F) × ((E × F) →L[ℝ] ℝ)))
        (I.prod 𝓘(ℝ, E × (E →L[ℝ] ℝ))) ∞
        (fun r : TotalSpace ((E × F) × ((E × F) →L[ℝ] ℝ))
            (GeneralizedTangentFiber (I.prod I') (M × N)) ↦
          TotalSpace.mk' (E × (E →L[ℝ] ℝ)) (E := GeneralizedTangentFiber I M) r.proj.1
            ((𝓙₁.atPoint r.proj.1).toContinuousEndomorphism
              ((equivTangentBundleProd I M I' N (TotalSpace.mk' (E × F) r.proj r.snd.1)).1.snd,
                r.snd.2 ∘L mfderiv I (I.prod I') (fun x : M ↦ (x, r.proj.2)) r.proj.1))) q := by
      have hin1 : ContMDiffAt ((I.prod I').prod 𝓘(ℝ, (E × F) × ((E × F) →L[ℝ] ℝ)))
          (I.prod 𝓘(ℝ, E × (E →L[ℝ] ℝ))) ∞
          (fun r : TotalSpace ((E × F) × ((E × F) →L[ℝ] ℝ))
              (GeneralizedTangentFiber (I.prod I') (M × N)) ↦
            TotalSpace.mk' (E × (E →L[ℝ] ℝ)) (E := GeneralizedTangentFiber I M) r.proj.1
              ((equivTangentBundleProd I M I' N (TotalSpace.mk' (E × F) r.proj r.snd.1)).1.snd,
                r.snd.2 ∘L mfderiv I (I.prod I') (fun x : M ↦ (x, r.proj.2)) r.proj.1)) q :=
        (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I)
          (E₂ := CotangentFiber I M)).mpr ⟨ht.fst, hc1⟩
      exact ((𝓙₁.contMDiff_toEndomorphism q.proj.1).comp q hproj1).clm_bundle_apply hin1
    have hp2 : ContMDiffAt ((I.prod I').prod 𝓘(ℝ, (E × F) × ((E × F) →L[ℝ] ℝ)))
        (I'.prod 𝓘(ℝ, F × (F →L[ℝ] ℝ))) ∞
        (fun r : TotalSpace ((E × F) × ((E × F) →L[ℝ] ℝ))
            (GeneralizedTangentFiber (I.prod I') (M × N)) ↦
          TotalSpace.mk' (F × (F →L[ℝ] ℝ)) (E := GeneralizedTangentFiber I' N) r.proj.2
            ((𝓙₂.atPoint r.proj.2).toContinuousEndomorphism
              ((equivTangentBundleProd I M I' N (TotalSpace.mk' (E × F) r.proj r.snd.1)).2.snd,
                r.snd.2 ∘L mfderiv I' (I.prod I') (fun y : N ↦ (r.proj.1, y)) r.proj.2))) q := by
      have hin2 : ContMDiffAt ((I.prod I').prod 𝓘(ℝ, (E × F) × ((E × F) →L[ℝ] ℝ)))
          (I'.prod 𝓘(ℝ, F × (F →L[ℝ] ℝ))) ∞
          (fun r : TotalSpace ((E × F) × ((E × F) →L[ℝ] ℝ))
              (GeneralizedTangentFiber (I.prod I') (M × N)) ↦
            TotalSpace.mk' (F × (F →L[ℝ] ℝ)) (E := GeneralizedTangentFiber I' N) r.proj.2
              ((equivTangentBundleProd I M I' N (TotalSpace.mk' (E × F) r.proj r.snd.1)).2.snd,
                r.snd.2 ∘L mfderiv I' (I.prod I') (fun y : N ↦ (r.proj.1, y)) r.proj.2)) q :=
        (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I')
          (E₂ := CotangentFiber I' N)).mpr ⟨ht.snd, hc2⟩
      exact ((𝓙₂.contMDiff_toEndomorphism q.proj.2).comp q hproj2).clm_bundle_apply hin2
    have hsplit1 := (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I)
      (E₂ := CotangentFiber I M)).mp hp1
    have hsplit2 := (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I')
      (E₂ := CotangentFiber I' N)).mp hp2
    have houtT := (contMDiff_equivTangentBundleProd_symm (I := I) (M := M) (I' := I')
      (M' := N)).contMDiffAt.comp q (hsplit1.1.prodMk hsplit2.1)
    have houtT' : ContMDiffAt ((I.prod I').prod 𝓘(ℝ, (E × F) × ((E × F) →L[ℝ] ℝ)))
        ((I.prod I').prod 𝓘(ℝ, E × F)) ∞
        (fun r : TotalSpace ((E × F) × ((E × F) →L[ℝ] ℝ))
            (GeneralizedTangentFiber (I.prod I') (M × N)) ↦
          TotalSpace.mk' (E × F) (E := TangentSpace (I.prod I')) r.proj
            (((𝓙₁.atPoint r.proj.1).toContinuousEndomorphism
                ((equivTangentBundleProd I M I' N (TotalSpace.mk' (E × F) r.proj r.snd.1)).1.snd,
                  r.snd.2 ∘L mfderiv I (I.prod I') (fun x : M ↦ (x, r.proj.2)) r.proj.1)).1,
              ((𝓙₂.atPoint r.proj.2).toContinuousEndomorphism
                ((equivTangentBundleProd I M I' N (TotalSpace.mk' (E × F) r.proj r.snd.1)).2.snd,
                  r.snd.2 ∘L
                    mfderiv I' (I.prod I') (fun y : N ↦ (r.proj.1, y)) r.proj.2)).1)) q :=
      houtT.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have houtC_raw := cotSplit.symm.contMDiff.contMDiffAt.comp q (hsplit1.2.prodMk hsplit2.2)
    have houtC : ContMDiffAt ((I.prod I').prod 𝓘(ℝ, (E × F) × ((E × F) →L[ℝ] ℝ)))
        ((I.prod I').prod 𝓘(ℝ, (E × F) →L[ℝ] ℝ)) ∞
        (fun r : TotalSpace ((E × F) × ((E × F) →L[ℝ] ℝ))
            (GeneralizedTangentFiber (I.prod I') (M × N)) ↦
          TotalSpace.mk' ((E × F) →L[ℝ] ℝ) (E := CotangentFiber (I.prod I') (M × N)) r.proj
            (((𝓙₁.atPoint r.proj.1).toContinuousEndomorphism
                ((equivTangentBundleProd I M I' N (TotalSpace.mk' (E × F) r.proj r.snd.1)).1.snd,
                  r.snd.2 ∘L mfderiv I (I.prod I') (fun x : M ↦ (x, r.proj.2)) r.proj.1)).2 ∘L
                mfderiv (I.prod I') I Prod.fst r.proj +
              ((𝓙₂.atPoint r.proj.2).toContinuousEndomorphism
                ((equivTangentBundleProd I M I' N (TotalSpace.mk' (E × F) r.proj r.snd.1)).2.snd,
                  r.snd.2 ∘L mfderiv I' (I.prod I') (fun y : N ↦ (r.proj.1, y)) r.proj.2)).2 ∘L
                mfderiv (I.prod I') I' Prod.snd r.proj)) q := by
      refine houtC_raw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
      let w :=
        (TotalSpace.mk' (E →L[ℝ] ℝ) (E := CotangentFiber I M) r.proj.1
          ((𝓙₁.atPoint r.proj.1).toContinuousEndomorphism
            ((equivTangentBundleProd I M I' N (TotalSpace.mk' (E × F) r.proj r.snd.1)).1.snd,
              r.snd.2 ∘L mfderiv I (I.prod I') (fun x : M ↦ (x, r.proj.2)) r.proj.1)).2,
        TotalSpace.mk' (F →L[ℝ] ℝ) (E := CotangentFiber I' N) r.proj.2
          ((𝓙₂.atPoint r.proj.2).toContinuousEndomorphism
            ((equivTangentBundleProd I M I' N (TotalSpace.mk' (E × F) r.proj r.snd.1)).2.snd,
              r.snd.2 ∘L mfderiv I' (I.prod I') (fun y : N ↦ (r.proj.1, y)) r.proj.2)).2)
      refine TotalSpace.ext (CotangentBundle.proj_prodDiffeomorph_symm w).symm (heq_of_eq ?_)
      ext v
      have h1 := (CotangentBundle.prodDiffeomorph_symm_snd_apply w v).symm
      dsimp only [Function.comp_def]
      refine Eq.trans ?_ h1
      simp only [w, add_apply, ContinuousLinearMap.comp_apply]
    have hout := (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace (I.prod I'))
      (E₂ := CotangentFiber (I.prod I') (M × N))
      (f := fun r : TotalSpace ((E × F) × ((E × F) →L[ℝ] ℝ))
          (GeneralizedTangentFiber (I.prod I') (M × N)) ↦
        TotalSpace.mk' ((E × F) × ((E × F) →L[ℝ] ℝ))
          (E := GeneralizedTangentFiber (I.prod I') (M × N)) r.proj
          ((((𝓙₁.atPoint r.proj.1).toContinuousEndomorphism
              ((equivTangentBundleProd I M I' N (TotalSpace.mk' (E × F) r.proj r.snd.1)).1.snd,
                r.snd.2 ∘L mfderiv I (I.prod I') (fun x : M ↦ (x, r.proj.2)) r.proj.1)).1,
            ((𝓙₂.atPoint r.proj.2).toContinuousEndomorphism
              ((equivTangentBundleProd I M I' N (TotalSpace.mk' (E × F) r.proj r.snd.1)).2.snd,
                r.snd.2 ∘L mfderiv I' (I.prod I') (fun y : N ↦ (r.proj.1, y)) r.proj.2)).1),
          ((𝓙₁.atPoint r.proj.1).toContinuousEndomorphism
              ((equivTangentBundleProd I M I' N (TotalSpace.mk' (E × F) r.proj r.snd.1)).1.snd,
                r.snd.2 ∘L mfderiv I (I.prod I') (fun x : M ↦ (x, r.proj.2)) r.proj.1)).2 ∘L
              mfderiv (I.prod I') I Prod.fst r.proj +
            ((𝓙₂.atPoint r.proj.2).toContinuousEndomorphism
              ((equivTangentBundleProd I M I' N (TotalSpace.mk' (E × F) r.proj r.snd.1)).2.snd,
                r.snd.2 ∘L mfderiv I' (I.prod I') (fun y : N ↦ (r.proj.1, y)) r.proj.2)).2 ∘L
              mfderiv (I.prod I') I' Prod.snd r.proj))).mpr ⟨houtT', houtC⟩
    refine hout.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    refine Prod.ext (Prod.ext ?_ ?_) (ContinuousLinearMap.ext fun v ↦ ?_)
    · change (((𝓙₁.atPoint r.proj.1).directSum
        (𝓙₂.atPoint r.proj.2)).toContinuousEndomorphism r.snd).1.1 = _
      dsimp only
      rw [mfderiv_prod_left]
      rfl
    · change (((𝓙₁.atPoint r.proj.1).directSum
        (𝓙₂.atPoint r.proj.2)).toContinuousEndomorphism r.snd).1.2 = _
      dsimp only
      rw [mfderiv_prod_right]
      rfl
    · change (((𝓙₁.atPoint r.proj.1).directSum
        (𝓙₂.atPoint r.proj.2)).toContinuousEndomorphism r.snd).2 v = _
      dsimp only
      rw [mfderiv_prod_left, mfderiv_prod_right, mfderiv_fst, mfderiv_snd]
      rfl

lemma prod_def (𝓙₁ : AlmostGeneralizedComplexStructure I M)
    (𝓙₂ : AlmostGeneralizedComplexStructure I' N) :
    𝓙₁.prod 𝓙₂ = ⟨fun p ↦ (𝓙₁.atPoint p.1).directSum (𝓙₂.atPoint p.2),
      (𝓙₁.prod 𝓙₂).contMDiff_toEndomorphism⟩ := rfl

@[simp] lemma atPoint_prod (𝓙₁ : AlmostGeneralizedComplexStructure I M)
    (𝓙₂ : AlmostGeneralizedComplexStructure I' N) (p : M × N) :
    (𝓙₁.prod 𝓙₂).atPoint p = (𝓙₁.atPoint p.1).directSum (𝓙₂.atPoint p.2) := rfl

@[simp] theorem pointwiseType_prod
    (𝓙₁ : AlmostGeneralizedComplexStructure I M)
    (𝓙₂ : AlmostGeneralizedComplexStructure I' N) (p : M × N) :
    (𝓙₁.prod 𝓙₂).pointwiseType p =
      𝓙₁.pointwiseType p.1 + 𝓙₂.pointwiseType p.2 :=
  (𝓙₁.atPoint p.1).type_directSum (𝓙₂.atPoint p.2)

/-- If `𝓙₁` has constant type `k₁` and `𝓙₂` has constant type `k₂`, then
`𝓙₁.prod 𝓙₂` has constant type `k₁ + k₂`. -/
theorem hasConstantType_prod
    {𝓙₁ : AlmostGeneralizedComplexStructure I M}
    {𝓙₂ : AlmostGeneralizedComplexStructure I' N}
    {k₁ k₂ : ℕ} (h₁ : 𝓙₁.HasConstantType k₁) (h₂ : 𝓙₂.HasConstantType k₂) :
    (𝓙₁.prod 𝓙₂).HasConstantType (k₁ + k₂) := by
  intro p; rw [pointwiseType_prod, h₁ p.1, h₂ p.2]

/-- If `𝓙₁` and `𝓙₂` have constant type, then `𝓙₁.prod 𝓙₂` has constant type. -/
theorem isConstantType_prod
    {𝓙₁ : AlmostGeneralizedComplexStructure I M}
    {𝓙₂ : AlmostGeneralizedComplexStructure I' N}
    (h₁ : 𝓙₁.IsConstantType) (h₂ : 𝓙₂.IsConstantType) :
    (𝓙₁.prod 𝓙₂).IsConstantType := by
  intro p q; rw [pointwiseType_prod, pointwiseType_prod, h₁ p.1 q.1, h₂ p.2 q.2]

/-- If `𝓙₁` has constant type `k₁` and `𝓙₂` has constant type `k₂`, then
`𝓙₁.prod 𝓙₂` has empty type-change locus. -/
theorem typeChangeLocus_prod_eq_empty_of_hasConstantType
    {𝓙₁ : AlmostGeneralizedComplexStructure I M}
    {𝓙₂ : AlmostGeneralizedComplexStructure I' N}
    {k₁ k₂ : ℕ} (h₁ : 𝓙₁.HasConstantType k₁) (h₂ : 𝓙₂.HasConstantType k₂) :
    (𝓙₁.prod 𝓙₂).typeChangeLocus = ∅ :=
  typeChangeLocus_eq_empty_of_hasConstantType _ (hasConstantType_prod h₁ h₂)
end Prod

end AlmostGeneralizedComplexStructure

section TypeJumpingLinear
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The skew-symmetric bivector anchor
`α ↦ (α v₂) v₁ - (α (J v₂)) J v₁ - (α v₁) v₂ + (α (J v₁)) J v₂` determined by an almost
complex structure `J` and vectors `v₁, v₂ : V`. -/
@[expose] def AlmostGeneralizedComplexStructure.bivectorAnchor
    (J : AlmostComplexStructure V) (v₁ v₂ : V) :
    Module.Dual ℝ V →ₗ[ℝ] V where
  toFun α := α v₂ • v₁ - α (J v₂) • J v₁ - α v₁ • v₂ + α (J v₁) • J v₂
  map_add' α β := by simp only [LinearMap.add_apply, add_smul]; abel
  map_smul' c α := by
    simp only [LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, smul_add, smul_sub]

/-- The linear generalized complex structure associated with an almost complex structure `J` and
a pair of vectors `v₁, v₂ : V`, sending `(X, α) ↦ (π(α) - J X, α ∘ J)` where
`π(α) = α(v₂) • v₁ - α(J v₂) • J v₁ - α(v₁) • v₂ + α(J v₁) • J v₂`. -/
@[expose] def LinearGeneralizedComplexStructure.ofAlmostComplexVecPair
    (J : AlmostComplexStructure V) (v₁ v₂ : V) :
    LinearGeneralizedComplexStructure V where
  toLinearMap :=
    { toFun := fun u ↦
        (AlmostGeneralizedComplexStructure.bivectorAnchor J v₁ v₂ u.2 - J u.1,
          u.2.comp J.toLinearMap)
      map_add' := fun u w ↦ Prod.ext
        (by simp [AlmostGeneralizedComplexStructure.bivectorAnchor, sub_eq_add_neg]; module)
        (LinearMap.ext fun _ ↦ by simp)
      map_smul' := fun c u ↦ Prod.ext
        (by simp [AlmostGeneralizedComplexStructure.bivectorAnchor, J.apply_smul, smul_sub,
          smul_add])
        (by ext _; simp) }
  sq_eq_neg_id := LinearMap.ext fun ⟨X, α⟩ ↦ Prod.ext (by
    have hJπ :
        J (AlmostGeneralizedComplexStructure.bivectorAnchor J v₁ v₂ α) =
          AlmostGeneralizedComplexStructure.bivectorAnchor J v₁ v₂ (α.comp J.toLinearMap) := by
      simp only [AlmostGeneralizedComplexStructure.bivectorAnchor, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.comp_apply, map_add, map_sub, map_neg, J.apply_smul,
        J.apply_apply]
      change
        α v₂ • J v₁ - α (J v₂) • -v₁ - α v₁ • J v₂ + α (J v₁) • -v₂ =
          α (J v₂) • v₁ - (-α v₂) • J v₁ - α (J v₁) • v₂ + (-α v₁) • J v₂
      module
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, map_sub, hJπ,
      J.apply_apply, sub_sub_cancel, LinearMap.neg_apply, Prod.fst_neg]
    abel) (LinearMap.ext fun y ↦ by simp)
  skew_pairing u v := by
    simp only [generalizedPairing_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      AlmostGeneralizedComplexStructure.bivectorAnchor, map_sub, map_add, map_smul, smul_eq_mul]
    ring

end TypeJumpingLinear

namespace AlmostGeneralizedComplexStructure

section TypeJumping
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma anchorCotangent_ofAlmostComplexVecPair
    (J : AlmostComplexStructure V) (v₁ v₂ : V) :
    (LinearGeneralizedComplexStructure.ofAlmostComplexVecPair J v₁ v₂).anchorCotangent =
      bivectorAnchor J v₁ v₂ := by
  ext α; simp [LinearGeneralizedComplexStructure.ofAlmostComplexVecPair, bivectorAnchor]

private theorem type_ofAlmostComplexVecPair_of_eq_zero [FiniteDimensional ℝ V]
    (J : AlmostComplexStructure V) {v₁ : V} (hv₁ : v₁ = 0) (v₂ : V) :
    (LinearGeneralizedComplexStructure.ofAlmostComplexVecPair J v₁ v₂).type =
      Module.finrank ℝ V / 2 := by
  subst hv₁
  have hank :
      (LinearGeneralizedComplexStructure.ofAlmostComplexVecPair J 0 v₂).anchorCotangent = 0 := by
    ext α
    simp [anchorCotangent_ofAlmostComplexVecPair, bivectorAnchor]
  have htwo :=
    (LinearGeneralizedComplexStructure.ofAlmostComplexVecPair J 0 v₂)
      |>.two_mul_type_eq_finrank_iff_anchorCotangent_eq_zero.mpr hank
  omega

private theorem type_ofAlmostComplexVecPair_eq_zero_of_notMem_span [FiniteDimensional ℝ V]
    (hV : Module.finrank ℝ V = 4) (J : AlmostComplexStructure V) {v₁ v₂ : V}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ∉ Submodule.span ℝ ({v₁, J v₁} : Set V)) :
    (LinearGeneralizedComplexStructure.ofAlmostComplexVecPair J v₁ v₂).type = 0 := by
  let vs : Fin 4 → V := ![v₁, J v₁, v₂, J v₂]
  have hli : LinearIndependent ℝ vs := by
    refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
    simp only [Fin.sum_univ_four, vs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hc
    let W := Submodule.span ℝ ({v₁, J v₁} : Set V)
    have hW1 : v₁ ∈ W := Submodule.subset_span (by simp)
    have hW2 : J v₁ ∈ W := Submodule.subset_span (by simp)
    have hcd1 : c 2 • v₂ + c 3 • J v₂ = -(c 0 • v₁ + c 1 • J v₁) :=
      eq_neg_of_add_eq_zero_left (by rw [← hc]; abel)
    have hcd2 : c 2 • J v₂ - c 3 • v₂ = -(c 0 • J v₁ - c 1 • v₁) := by
      have hJ := congrArg J hcd1
      simpa [map_add, map_neg, J.apply_smul, J.apply_apply, smul_neg, sub_eq_add_neg] using hJ
    have hsq : (c 2 ^ 2 + c 3 ^ 2) • v₂ =
        c 2 • (-(c 0 • v₁ + c 1 • J v₁)) -
          c 3 • (-(c 0 • J v₁ - c 1 • v₁)) := by
      rw [← hcd1, ← hcd2]; module
    have hmem : (c 2 ^ 2 + c 3 ^ 2) • v₂ ∈ W := by
      rw [hsq]
      exact W.sub_mem (W.smul_mem _ (W.neg_mem (W.add_mem (W.smul_mem _ hW1) (W.smul_mem _ hW2))))
        (W.smul_mem _ (W.neg_mem (W.sub_mem (W.smul_mem _ hW2) (W.smul_mem _ hW1))))
    have hc23 : c 2 = 0 ∧ c 3 = 0 := by
      by_contra hne
      have hpos : c 2 ^ 2 + c 3 ^ 2 ≠ 0 := fun h0 ↦ hne ⟨by nlinarith, by nlinarith⟩
      have hv2W : v₂ ∈ W := by
        have hmem' := W.smul_mem (c 2 ^ 2 + c 3 ^ 2)⁻¹ hmem
        rwa [inv_smul_smul₀ hpos] at hmem'
      exact hv₂ hv2W
    have hab1 : c 0 • v₁ + c 1 • J v₁ = 0 := by
      simpa [hc23.1, hc23.2] using hc
    have hab2 : c 0 • J v₁ - c 1 • v₁ = 0 := by
      have hJ := congrArg J hab1
      simpa [map_add, J.apply_smul, J.apply_apply, smul_neg, sub_eq_add_neg] using hJ
    have hsq0 : (c 0 ^ 2 + c 1 ^ 2) • v₁ = 0 := by
      calc (c 0 ^ 2 + c 1 ^ 2) • v₁
          = c 0 • (c 0 • v₁ + c 1 • J v₁) -
              c 1 • (c 0 • J v₁ - c 1 • v₁) := by module
        _ = 0 := by rw [hab1, hab2, smul_zero, smul_zero, sub_zero]
    have hc01 : c 0 = 0 ∧ c 1 = 0 := by
      rcases smul_eq_zero.mp hsq0 with h0 | hv0
      · exact ⟨by nlinarith, by nlinarith⟩
      · exact (hv₁ hv0).elim
    intro i; fin_cases i <;> simp [hc01.1, hc01.2, hc23.1, hc23.2]
  have hspan : Submodule.span ℝ (Set.range vs) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hli, Fintype.card_fin, hV]
  have hker :
      LinearMap.ker
        (LinearGeneralizedComplexStructure.ofAlmostComplexVecPair J v₁ v₂).anchorCotangent =
      ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun α hα ↦ ?_
    rw [anchorCotangent_ofAlmostComplexVecPair] at hα
    have hsum :
        α v₂ • vs 0 + (-α (J v₂)) • vs 1 + (-α v₁) • vs 2 +
          α (J v₁) • vs 3 = 0 := by
      simpa [vs, bivectorAnchor, sub_eq_add_neg, neg_smul, add_assoc] using hα
    have hcoeff := Fintype.linearIndependent_iff.mp hli
      ![α v₂, -α (J v₂), -α v₁, α (J v₁)] (by simpa [Fin.sum_univ_four] using hsum)
    have hall : ∀ x ∈ Set.range vs, α x = 0 := by
      rintro x ⟨i, rfl⟩
      fin_cases i
      · simpa [vs] using neg_eq_zero.mp (hcoeff 2)
      · simpa [vs] using hcoeff 3
      · simpa [vs] using hcoeff 0
      · simpa [vs] using neg_eq_zero.mp (hcoeff 1)
    have htop : (⊤ : Submodule ℝ V) ≤ LinearMap.ker α := by
      rw [← hspan]; exact Submodule.span_le.mpr hall
    ext x; exact htop Submodule.mem_top
  rw [LinearGeneralizedComplexStructure.type_def, hker, finrank_bot, Nat.zero_div]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Smooth almost generalized complex structure on `M` constructed from a smooth almost complex
structure `J` and a pair of smooth vector fields `X₁, X₂`, acting fiberwise by
`𝓙(X, α) = (π(α) - J(X), α ∘ J)` where
`π(α) = α(X₂) X₁ - α(J X₂) (J X₁) - α(X₁) X₂ + α(J X₁) (J X₂)`. -/
@[expose] def ofAlmostComplexVecPair (J : SmoothAlmostComplexStructure I M)
    (X₁ X₂ : ∀ x : M, TangentSpace I x)
    (hX₁ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x ↦ Bundle.TotalSpace.mk' E (E := TangentSpace I) x (X₁ x)))
    (hX₂ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x ↦ Bundle.TotalSpace.mk' E (E := TangentSpace I) x (X₂ x))) :
    AlmostGeneralizedComplexStructure I M where
  atPoint x :=
    LinearGeneralizedComplexStructure.ofAlmostComplexVecPair (J.almostComplexStructureAt x)
      (X₁ x) (X₂ x)
  contMDiff_toEndomorphism := by
    let JX₁ : ∀ x : M, TangentSpace I x := fun x ↦ J x (X₁ x)
    let JX₂ : ∀ x : M, TangentSpace I x := fun x ↦ J x (X₂ x)
    have hJX₁ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun x ↦ Bundle.TotalSpace.mk' E (E := TangentSpace I) x (JX₁ x)) :=
      J.contMDiff_apply hX₁
    have hJX₂ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun x ↦ Bundle.TotalSpace.mk' E (E := TangentSpace I) x (JX₂ x)) :=
      J.contMDiff_apply hX₂
    let term (V W : ∀ x : M, TangentSpace I x) (x : M) :
        CotangentFiber I M x →L[ℝ] TangentSpace I x :=
      { toFun := fun α ↦ α (V x) • W x
        map_add' := fun α β ↦ by simp [add_smul]
        map_smul' := fun c α ↦ by simp [mul_smul] }
    have hterm (V W : ∀ x : M, TangentSpace I x)
        (hV : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
          (fun x ↦ Bundle.TotalSpace.mk' E (E := TangentSpace I) x (V x)))
        (hW : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
          (fun x ↦ Bundle.TotalSpace.mk' E (E := TangentSpace I) x (W x))) :
        ContMDiff I (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] E)) ∞
          (fun x ↦ TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] E)
            (E := fun y : M ↦ CotangentFiber I M y →L[ℝ] TangentSpace I y)
            x (term V W x)) := by
      rw [TauCeti.contMDiff_hom_bundle_iff]
      intro q
      have hproj : ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I ∞
          (fun r : TotalSpace (E →L[ℝ] ℝ) (CotangentFiber I M) ↦ r.proj) q :=
        (contMDiff_proj _).contMDiffAt
      have hclm :=
        (contMDiff_id (I := I.prod 𝓘(ℝ, E →L[ℝ] ℝ))).contMDiffAt.clm_bundle_apply
          ((hV q.proj).comp q hproj)
      have hsc : ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun r : TotalSpace (E →L[ℝ] ℝ) (CotangentFiber I M) ↦ r.snd (V r.proj)) q := by
        have hsnd := (Bundle.contMDiffAt_totalSpace_iff.mp hclm).2
        simpa only [Bundle.Trivial.eq_trivialization M ℝ, Bundle.Trivial.trivialization_apply]
          using hsnd
      exact hsc.smul_totalSpace ((hW q.proj).comp q hproj)
    let Q : ∀ x : M, CotangentFiber I M x →L[ℝ] TangentSpace I x := fun x ↦
      term X₂ X₁ x - term JX₂ JX₁ x - term X₁ X₂ x + term JX₁ JX₂ x
    have hQ : ContMDiff I (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] E)) ∞
        (fun x ↦ TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] E)
          (E := fun y : M ↦ CotangentFiber I M y →L[ℝ] TangentSpace I y) x (Q x)) := by
      have h1 := (hterm X₂ X₁ hX₂ hX₁).sub_section (hterm JX₂ JX₁ hJX₂ hJX₁)
      have h2 := h1.sub_section (hterm X₁ X₂ hX₁ hX₂)
      exact h2.add_section (hterm JX₁ JX₂ hJX₁ hJX₂)
    let S : ∀ x : M, CotangentFiber I M x →L[ℝ] CotangentFiber I M x := fun x ↦
      { toFun := fun α ↦ α.comp (J.toEndomorphism x)
        map_add' := fun α β ↦ by ext v; simp
        map_smul' := fun c α ↦ by ext v; simp }
    have hS : ContMDiff I (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))) ∞
        (fun x ↦ TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))
          (E := fun y : M ↦ CotangentFiber I M y →L[ℝ] CotangentFiber I M y) x (S x)) := by
      rw [TauCeti.contMDiff_hom_bundle_iff]
      exact (contMDiff_id :
        ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
          (fun q : TotalSpace (E →L[ℝ] ℝ) (CotangentFiber I M) ↦ q)).clm_bundle_comp
          (J.toEndomorphism.contMDiff.comp (contMDiff_proj _))
    have hblk := contMDiff_blockEndomorphism
      (P := fun x ↦ -J.toEndomorphism x) (Q := Q) (R := fun _ ↦ 0) (S := S)
      J.toEndomorphism.contMDiff.clm_bundle_neg hQ contMDiff_zeroHomBundle hS
    refine hblk.congr fun x ↦ TotalSpace.ext rfl (heq_of_eq ?_)
    refine ContinuousLinearMap.ext fun u ↦ Prod.ext ?_ (ContinuousLinearMap.ext fun v ↦ ?_)
    · simp only [LinearGeneralizedComplexStructure.toContinuousEndomorphism_apply,
        LinearGeneralizedComplexStructure.ofAlmostComplexVecPair, LinearMap.coe_mk,
        AddHom.coe_mk, ContinuousLinearMap.coe_mk', ContinuousLinearMap.coe_coe,
        bivectorAnchor, J.almostComplexStructureAt_apply,
        blockEndomorphism_apply, neg_apply, add_apply, sub_apply, Q, term, JX₁, JX₂]
      module
    · simp only [blockEndomorphism_apply, zero_apply, zero_add]
      exact congrArg u.2 (J.almostComplexStructureAt_apply x v)

@[simp] lemma atPoint_ofAlmostComplexVecPair (J : SmoothAlmostComplexStructure I M)
    (X₁ X₂ : ∀ x : M, TangentSpace I x)
    (hX₁ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x ↦ Bundle.TotalSpace.mk' E (E := TangentSpace I) x (X₁ x)))
    (hX₂ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x ↦ Bundle.TotalSpace.mk' E (E := TangentSpace I) x (X₂ x))) (x : M) :
    (ofAlmostComplexVecPair J X₁ X₂ hX₁ hX₂).atPoint x =
      LinearGeneralizedComplexStructure.ofAlmostComplexVecPair (J.almostComplexStructureAt x)
        (X₁ x) (X₂ x) := rfl

/-- On a smooth four-manifold (`Module.finrank ℝ E = 4`), `ofAlmostComplexVecPair` has pointwise
type `2` wherever `X₁ x = 0`. -/
theorem pointwiseType_ofAlmostComplexVecPair_eq_two (hE : Module.finrank ℝ E = 4)
    (J : SmoothAlmostComplexStructure I M) (X₁ X₂ : ∀ x : M, TangentSpace I x)
    (hX₁ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x ↦ Bundle.TotalSpace.mk' E (E := TangentSpace I) x (X₁ x)))
    (hX₂ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x ↦ Bundle.TotalSpace.mk' E (E := TangentSpace I) x (X₂ x)))
    {x : M} (hx : X₁ x = 0) :
    (ofAlmostComplexVecPair J X₁ X₂ hX₁ hX₂).pointwiseType x = 2 := by
  rw [pointwiseType_def, atPoint_ofAlmostComplexVecPair,
    type_ofAlmostComplexVecPair_of_eq_zero _ hx]
  change Module.finrank ℝ E / 2 = 2
  rw [hE]

/-- On a smooth four-manifold (`Module.finrank ℝ E = 4`), `ofAlmostComplexVecPair` has pointwise
type `0` wherever `X₁ x ≠ 0` and `X₂ x ∉ Submodule.span ℝ {X₁ x, J x (X₁ x)}`. -/
theorem pointwiseType_ofAlmostComplexVecPair_eq_zero (hE : Module.finrank ℝ E = 4)
    (J : SmoothAlmostComplexStructure I M) (X₁ X₂ : ∀ x : M, TangentSpace I x)
    (hX₁ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x ↦ Bundle.TotalSpace.mk' E (E := TangentSpace I) x (X₁ x)))
    (hX₂ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x ↦ Bundle.TotalSpace.mk' E (E := TangentSpace I) x (X₂ x)))
    {x : M} (hx₁ : X₁ x ≠ 0)
    (hx₂ : X₂ x ∉ Submodule.span ℝ ({X₁ x, J x (X₁ x)} : Set (TangentSpace I x))) :
    (ofAlmostComplexVecPair J X₁ X₂ hX₁ hX₂).pointwiseType x = 0 := by
  rw [pointwiseType_def, atPoint_ofAlmostComplexVecPair]
  have hV : Module.finrank ℝ (TangentSpace I x) = 4 := hE
  refine type_ofAlmostComplexVecPair_eq_zero_of_notMem_span hV (J.almostComplexStructureAt x)
    hx₁ ?_
  rwa [J.almostComplexStructureAt_apply x (X₁ x)]

/-- Any Hausdorff smooth four-manifold (`[T2Space M] [Nontrivial M]`, `Module.finrank ℝ E = 4`)
carrying a smooth almost complex structure `J` admits a smooth almost generalized complex
structure `𝓙` whose pointwise type jumps between `0` and `2`, so `¬ 𝓙.IsConstantType`,
`𝓙.typeChangeLocus.Nonempty`, and `𝓙.typeChangeLocus ≠ ∅`. -/
theorem exists_typeChangeLocus_nonempty_of_almostComplex [T2Space M] [Nontrivial M]
    (hE : Module.finrank ℝ E = 4) (J : SmoothAlmostComplexStructure I M) :
    ∃ 𝓙 : AlmostGeneralizedComplexStructure I M,
      ¬ 𝓙.IsConstantType ∧ 𝓙.typeChangeLocus.Nonempty ∧
        𝓙.typeChangeLocus ≠ ∅ := by
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne M
  let e := trivializationAt E (TangentSpace I) x₁
  have hx₁_base : x₁ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₁
  have hnhds : e.baseSet ∩ ({x₀}ᶜ : Set M) ∈ 𝓝 x₁ :=
    (e.open_baseSet.inter isClosed_singleton.isOpen_compl).mem_nhds ⟨hx₁_base, hne.symm⟩
  obtain ⟨f, hfsupp, -⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) hnhds).mem_iff.mp
    Filter.univ_mem
  have htsupp_base : tsupport f ⊆ e.baseSet := hfsupp.trans Set.inter_subset_left
  have hfx₀ : f x₀ = 0 := image_eq_zero_of_notMem_tsupport fun hx₀ ↦ (hfsupp hx₀).2 rfl
  let b : Module.Basis (Fin 4) ℝ E := Module.finBasisOfFinrankEq ℝ E hE
  let bx₁ := e.basisAt b hx₁_base
  let v₀ : TangentSpace I x₁ := bx₁ 0
  have hv₀ : v₀ ≠ 0 := bx₁.ne_zero 0
  have hi₁ : ∃ i : Fin 4,
      bx₁ i ∉ Submodule.span ℝ ({v₀, J x₁ v₀} : Set (TangentSpace I x₁)) := by
    by_contra h
    push Not at h
    let Wspan := Submodule.span ℝ ({v₀, J x₁ v₀} : Set (TangentSpace I x₁))
    have htop : (⊤ : Submodule ℝ (TangentSpace I x₁)) ≤ Wspan := by
      rw [← bx₁.span_eq]
      exact Submodule.span_le.mpr (by rintro v ⟨i, rfl⟩; exact h i)
    let f₀ : Fin 2 → TangentSpace I x₁ := ![v₀, J x₁ v₀]
    have hsub : Wspan ≤ LinearMap.range (Fintype.linearCombination ℝ f₀) := by
      rw [Fintype.range_linearCombination, Submodule.span_le]
      rintro v (rfl | rfl)
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
    have hle1 : Module.finrank ℝ Wspan ≤ 2 :=
      (Submodule.finrank_mono hsub).trans
        ((Fintype.linearCombination ℝ f₀).finrank_range_le.trans (by simp))
    have hle2 : 4 ≤ Module.finrank ℝ Wspan := by
      have : Module.finrank ℝ (TangentSpace I x₁) = 4 := hE
      rw [← this, ← finrank_top]
      exact Submodule.finrank_mono htop
    omega
  obtain ⟨i₁, hi₁⟩ := hi₁
  let X (i : Fin 4) (x : M) : TangentSpace I x := f x • e.localFrame b i x
  have hX (i : Fin 4) : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x ↦ Bundle.TotalSpace.mk' E (E := TangentSpace I) x (X i x)) := by
    intro x
    by_cases hx : x ∈ e.baseSet
    · exact f.contMDiffAt.smul_section
        ((e.contMDiffOn_localFrame_baseSet ∞ b i x hx).contMDiffAt (e.open_baseSet.mem_nhds hx))
    · have hnot : x ∉ tsupport f := fun h ↦ hx (htsupp_base h)
      have hopen : (tsupport f)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hnot
      refine (contMDiff_zeroSection ℝ (TangentSpace I)).contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hopen] with y hy
      have hfy : f y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [X, hfy]
      rfl
  let 𝓙 := ofAlmostComplexVecPair J (X 0) (X i₁) (hX 0) (hX i₁)
  have h0 : 𝓙.pointwiseType x₀ = 2 :=
    pointwiseType_ofAlmostComplexVecPair_eq_two hE J _ _ _ _ (by simp [X, hfx₀])
  have hX0 : X 0 x₁ = v₀ := by
    simp [X, e.localFrame_apply_of_mem_baseSet b hx₁_base, v₀, bx₁]
  have hXi₁ : X i₁ x₁ = bx₁ i₁ := by
    simp [X, e.localFrame_apply_of_mem_baseSet b hx₁_base, bx₁]
  have h1 : 𝓙.pointwiseType x₁ = 0 :=
    pointwiseType_ofAlmostComplexVecPair_eq_zero hE J _ _ _ _ (hX0 ▸ hv₀) (by rwa [hX0, hXi₁])
  have hnot : ¬ 𝓙.IsConstantType := fun hc ↦ by have := hc x₀ x₁; omega
  have hmem : x₀ ∈ 𝓙.typeChangeLocus := by
    rw [mem_typeChangeLocus_iff]
    have := 𝓙.minType_le x₁
    omega
  exact ⟨𝓙, hnot, ⟨x₀, hmem⟩, Set.Nonempty.ne_empty ⟨x₀, hmem⟩⟩

end TypeJumping

section SurfaceProducts
variable {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁]
  [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂]
  [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]

/-- On `M₁ × M₂` (`Module.finrank ℝ E₁ = 2`),
`(ofAlmostComplex J₁).prod (ofSymplectic σ₂ hσ₂)` has constant type `1`, empty type-change
locus, and pointwise type neither `0` nor `2`. -/
theorem hasConstantType_one_prod_ofAlmostComplex_ofSymplectic
    (hE₁ : Module.finrank ℝ E₁ = 2) (J₁ : SmoothAlmostComplexStructure I₁ M₁)
    (σ₂ : SmoothTwoForm I₂ M₂) (hσ₂ : σ₂.IsSymplectic) :
    ((ofAlmostComplex J₁).prod (ofSymplectic σ₂ hσ₂)).HasConstantType 1 ∧
      ((ofAlmostComplex J₁).prod (ofSymplectic σ₂ hσ₂)).typeChangeLocus = ∅ ∧
      ∀ p : M₁ × M₂,
        ((ofAlmostComplex J₁).prod (ofSymplectic σ₂ hσ₂)).pointwiseType p ≠ 0 ∧
        ((ofAlmostComplex J₁).prod (ofSymplectic σ₂ hσ₂)).pointwiseType p ≠ 2 := by
  have hk : ((ofAlmostComplex J₁).prod (ofSymplectic σ₂ hσ₂)).HasConstantType 1 :=
    hasConstantType_prod (hasConstantType_ofAlmostComplex_of_finrank_eq_two hE₁ J₁)
      (hasConstantType_ofSymplectic σ₂ hσ₂)
  exact ⟨hk, typeChangeLocus_eq_empty_of_hasConstantType _ hk, fun p ↦ by have := hk p; omega⟩

/-- On `M₁ × M₂` (`finrank = 2` on both factors),
`(ofAlmostComplex J₁).prod (ofAlmostComplex J₂)` has constant type `2` and empty type-change
locus. -/
theorem hasConstantType_two_prod_ofAlmostComplex
    (hE₁ : Module.finrank ℝ E₁ = 2) (hE₂ : Module.finrank ℝ E₂ = 2)
    (J₁ : SmoothAlmostComplexStructure I₁ M₁)
    (J₂ : SmoothAlmostComplexStructure I₂ M₂) :
    ((ofAlmostComplex J₁).prod (ofAlmostComplex J₂)).HasConstantType 2 ∧
      ((ofAlmostComplex J₁).prod (ofAlmostComplex J₂)).typeChangeLocus = ∅ := by
  have hk : ((ofAlmostComplex J₁).prod (ofAlmostComplex J₂)).HasConstantType 2 :=
    hasConstantType_prod (hasConstantType_ofAlmostComplex_of_finrank_eq_two hE₁ J₁)
      (hasConstantType_ofAlmostComplex_of_finrank_eq_two hE₂ J₂)
  exact ⟨hk, typeChangeLocus_eq_empty_of_hasConstantType _ hk⟩

/-- Given smooth surfaces `M₁` and `M₂` (`Module.finrank ℝ E₁ = 2`,
`Module.finrank ℝ E₂ = 2`) equipped with symplectic forms `σ₁, σ₂` and smooth almost complex
structures `J₁, J₂` (including `S² × Σ`), their smooth four-manifold product `M₁ × M₂` carries
explicit almost generalized complex structures of constant types `0`, `1` (pointwise neither `0`
nor `2`), and `2`, each with empty type-change locus. -/
theorem surface_prod_constant_types
    (hE₁ : Module.finrank ℝ E₁ = 2) (hE₂ : Module.finrank ℝ E₂ = 2)
    (σ₁ : SmoothTwoForm I₁ M₁) (hσ₁ : σ₁.IsSymplectic)
    (σ₂ : SmoothTwoForm I₂ M₂) (hσ₂ : σ₂.IsSymplectic)
    (J₁ : SmoothAlmostComplexStructure I₁ M₁)
    (J₂ : SmoothAlmostComplexStructure I₂ M₂) :
    Module.finrank ℝ (E₁ × E₂) = 4 ∧
      ((ofSymplectic (σ₁.prod σ₂) (hσ₁.prod hσ₂)).HasConstantType 0 ∧
        (ofSymplectic (σ₁.prod σ₂) (hσ₁.prod hσ₂)).typeChangeLocus = ∅) ∧
      (((ofAlmostComplex J₁).prod (ofSymplectic σ₂ hσ₂)).HasConstantType 1 ∧
        ((ofAlmostComplex J₁).prod (ofSymplectic σ₂ hσ₂)).typeChangeLocus = ∅ ∧
        ∀ p : M₁ × M₂,
          ((ofAlmostComplex J₁).prod (ofSymplectic σ₂ hσ₂)).pointwiseType p ≠ 0 ∧
          ((ofAlmostComplex J₁).prod (ofSymplectic σ₂ hσ₂)).pointwiseType p ≠ 2) ∧
      (((ofAlmostComplex J₁).prod (ofAlmostComplex J₂)).HasConstantType 2 ∧
        ((ofAlmostComplex J₁).prod (ofAlmostComplex J₂)).typeChangeLocus = ∅) :=
  ⟨by rw [Module.finrank_prod, hE₁, hE₂],
    ⟨hasConstantType_ofSymplectic (σ₁.prod σ₂) (hσ₁.prod hσ₂),
      typeChangeLocus_ofSymplectic (σ₁.prod σ₂) (hσ₁.prod hσ₂)⟩,
    hasConstantType_one_prod_ofAlmostComplex_ofSymplectic hE₁ J₁ σ₂ hσ₂,
    hasConstantType_two_prod_ofAlmostComplex hE₁ hE₂ J₁ J₂⟩
end SurfaceProducts

end AlmostGeneralizedComplexStructure

section ClosedFourManifoldWitnesses

/-- The canonical area two-form `ds_p ∧ dt_q` on `AddCircle p × AddCircle q`. -/
@[expose] def addCircleProdAreaForm (p q : ℝ) [Fact (0 < p)] [Fact (0 < q)] :
    SmoothTwoForm (𝓘(ℝ).prod 𝓘(ℝ)) (AddCircle p × AddCircle q) :=
  SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm p))
    (SmoothForm.mpullback Prod.snd contMDiff_snd (AddCircle.timeForm q))

lemma addCircleProdAreaForm_def (p q : ℝ) [Fact (0 < p)] [Fact (0 < q)] :
    addCircleProdAreaForm p q =
      SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm p))
        (SmoothForm.mpullback Prod.snd contMDiff_snd (AddCircle.timeForm q)) := rfl

/-- `addCircleProdAreaForm p q` evaluates on tangent vectors as `v.1 * w.2 - w.1 * v.2`. -/
theorem eval₂_addCircleProdAreaForm (p q : ℝ) [Fact (0 < p)] [Fact (0 < q)]
    (x : AddCircle p × AddCircle q) (v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) x) :
    SmoothBundleForm.eval₂ (addCircleProdAreaForm p q) x v w = v.1 * w.2 - w.1 * v.2 :=
  AddCircle.eval₂_wedge_timeForm p q x v w

/-- For positive periods `p` and `q`, `addCircleProdAreaForm p q` is symplectic. -/
theorem isSymplectic_addCircleProdAreaForm (p q : ℝ) [Fact (0 < p)] [Fact (0 < q)] :
    (addCircleProdAreaForm p q).IsSymplectic := by
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
  refine (SmoothTwoForm.isSymplectic_iff_forall_ne_zero_of_finrank_eq_two hdim).mpr fun x hx ↦ ?_
  let e₁ : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) x := ((1 : ℝ), (0 : ℝ))
  let e₂ : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) x := ((0 : ℝ), (1 : ℝ))
  have h1 : (addCircleProdAreaForm p q).val x ![e₁, e₂] = 1 :=
    (SmoothBundleForm.eval₂_apply (addCircleProdAreaForm p q) x e₁ e₂).symm.trans
      ((eval₂_addCircleProdAreaForm p q x e₁ e₂).trans (by norm_num))
  rw [hx] at h1; exact zero_ne_one h1

namespace AlmostGeneralizedComplexStructure

/-- Concrete witness on the closed smooth four-manifold
`OnePoint ℂ × (AddCircle p × AddCircle q)` (`S² × T²`): it is compact, boundaryless,
nontrivial, of real dimension `4`, and admits explicit almost generalized complex structures of
constant types `0`, `1` (pointwise neither `0` nor `2`), and `2`, each with empty type-change
locus. -/
theorem riemannSphere_torus_constant_types (p q : ℝ) [Fact (0 < p)] [Fact (0 < q)] :
    CompactSpace (OnePoint ℂ × (AddCircle p × AddCircle q)) ∧
      BoundarylessManifold (𝓘(ℝ, ℂ).prod (𝓘(ℝ).prod 𝓘(ℝ)))
        (OnePoint ℂ × (AddCircle p × AddCircle q)) ∧
      Nontrivial (OnePoint ℂ × (AddCircle p × AddCircle q)) ∧
      Module.finrank ℝ (ℂ × (ℝ × ℝ)) = 4 ∧
      (∃ 𝓙₀ :
          AlmostGeneralizedComplexStructure (𝓘(ℝ, ℂ).prod (𝓘(ℝ).prod 𝓘(ℝ)))
            (OnePoint ℂ × (AddCircle p × AddCircle q)),
        𝓙₀.HasConstantType 0 ∧ 𝓙₀.typeChangeLocus = ∅) ∧
      (∃ 𝓙₁ :
          AlmostGeneralizedComplexStructure (𝓘(ℝ, ℂ).prod (𝓘(ℝ).prod 𝓘(ℝ)))
            (OnePoint ℂ × (AddCircle p × AddCircle q)),
        𝓙₁.HasConstantType 1 ∧ 𝓙₁.typeChangeLocus = ∅ ∧
          ∀ z, 𝓙₁.pointwiseType z ≠ 0 ∧ 𝓙₁.pointwiseType z ≠ 2) ∧
      (∃ 𝓙₂ :
          AlmostGeneralizedComplexStructure (𝓘(ℝ, ℂ).prod (𝓘(ℝ).prod 𝓘(ℝ)))
            (OnePoint ℂ × (AddCircle p × AddCircle q)),
        𝓙₂.HasConstantType 2 ∧ 𝓙₂.typeChangeLocus = ∅) := by
  have hT : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
  have hmain := surface_prod_constant_types Complex.finrank_real_complex hT
    OnePoint.fubiniStudyForm OnePoint.isSymplectic_fubiniStudyForm
    (addCircleProdAreaForm p q) (isSymplectic_addCircleProdAreaForm p q)
    (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
    (SmoothAlmostComplexStructure.addCircleProd p q)
  exact ⟨inferInstance, inferInstance, inferInstance, hmain.1,
    ⟨_, hmain.2.1⟩, ⟨_, hmain.2.2.1⟩, ⟨_, hmain.2.2.2⟩⟩

/-- Negative (non-constant-type) witness on `OnePoint ℂ × (AddCircle p × AddCircle q)`: there
exists a smooth almost generalized complex structure whose pointwise type jumps from `0` to `2`, so
`¬ 𝓙.IsConstantType` and `𝓙.typeChangeLocus ≠ ∅`. -/
theorem exists_nonConstantType_riemannSphere_torus (p q : ℝ) [Fact (0 < p)] [Fact (0 < q)] :
    ∃ 𝓙 : AlmostGeneralizedComplexStructure (𝓘(ℝ, ℂ).prod (𝓘(ℝ).prod 𝓘(ℝ)))
        (OnePoint ℂ × (AddCircle p × AddCircle q)),
      ¬ 𝓙.IsConstantType ∧ 𝓙.typeChangeLocus ≠ ∅ := by
  have hdim : Module.finrank ℝ (ℂ × (ℝ × ℝ)) = 4 := by
    simp [Module.finrank_prod, Complex.finrank_real_complex]
  obtain ⟨𝓙, hnot, _, hne⟩ := exists_typeChangeLocus_nonempty_of_almostComplex hdim
    (ContMDiffAlmostComplexStructure.prod
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).toContMDiff ⊤)
      ((SmoothAlmostComplexStructure.addCircleProd p q).toContMDiff ⊤)).toSmooth
  exact ⟨𝓙, hnot, hne⟩

end AlmostGeneralizedComplexStructure
end ClosedFourManifoldWitnesses

end PaperLib
