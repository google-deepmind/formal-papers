module

public import TauCeti.Geometry.Manifold.LieAlgebroid.Tangent

import TauCeti.Geometry.Manifold.DerivationBundle
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Lie Algebroid Morphisms, Terminality of `TM`, and Zero-Anchor Characterization

This module develops base-preserving morphisms of Lie algebroids over a real smooth manifold `M`,
the induced Lie–Rinehart algebra homomorphisms, terminality of the tangent Lie algebroid `TM`, the
abelian Lie algebroid, and the three-way characterization of zero-anchor Lie algebra bundles.

## Main declarations

* `TauCeti.LieAlgebroid.Hom`: base-preserving morphisms (`Hom.mapSection`, `Hom.id`, `Hom.comp`,
  `Hom.id_comp`, `Hom.comp_id`, `Hom.comp_assoc`, `Hom.toLieHom`, `Hom.toLieRinehartHom`).
* `TauCeti.LieAlgebroid.anchorHom` and `TauCeti.LieAlgebroid.Hom.eq_anchorHom`: canonical anchor
  morphism `A → TM` and terminality of the tangent Lie algebroid.
* `TauCeti.LieAlgebroid.abelian` and
  `TauCeti.LieAlgebroid.tfae_bracket_smul_eq_anchor_eq_zero`: the abelian Lie algebroid and
  three-way zero-anchor criterion.
-/

public section

noncomputable section

open Bundle Manifold
open scoped ContDiff LieRinehartAlgebra

namespace TauCeti

namespace LieAlgebroid

/-! ### Base-preserving Lie algebroid morphisms and terminality of `TM` -/

section Morphisms

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] {V₁ : M → Type*}
  [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {V₂ : M → Type*}
  [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
  {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] {V₃ : M → Type*}
  [TopologicalSpace (TotalSpace F₃ V₃)] [∀ x, AddCommGroup (V₃ x)] [∀ x, Module ℝ (V₃ x)]
  [∀ x, TopologicalSpace (V₃ x)] [FiberBundle F₃ V₃] [VectorBundle ℝ F₃ V₃]

section HomDef

variable [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]

/-- A base-preserving morphism `Φ : A₁ → A₂` between Lie algebroids over the same smooth manifold
`M`: a smooth bundle homomorphism `V₁ → V₂` over `id_M` that commutes fiberwise with the anchors
and intertwines the section brackets. -/
@[ext]
structure Hom (A₁ : LieAlgebroid I F₁ V₁) (A₂ : LieAlgebroid I F₂ V₂) where
  /-- The underlying smooth vector-bundle homomorphism over the identity of `M`. -/
  toBundleHom : Cₛ^∞⟮I; F₁ →L[ℝ] F₂, fun x ↦ V₁ x →L[ℝ] V₂ x⟯
  /-- Fiberwise compatibility with the anchors: `ρ₂(Φ_x v) = ρ₁(v)`. -/
  anchor_comp (x : M) (v : V₁ x) : A₂.anchor x (toBundleHom x v) = A₁.anchor x v
  /-- Compatibility with the section brackets on smooth global sections. -/
  map_bracket_apply (a b : Cₛ^∞⟮I; F₁, V₁⟯) (x : M) :
    toBundleHom x (A₁.bracket a b x) =
      A₂.bracket ⟨fun y ↦ toBundleHom y (a y), toBundleHom.contMDiff.clm_bundle_apply a.contMDiff⟩
        ⟨fun y ↦ toBundleHom y (b y), toBundleHom.contMDiff.clm_bundle_apply b.contMDiff⟩ x

/-- Two base-preserving Lie algebroid morphisms are equal when their underlying bundle homomorphisms
agree. -/
add_decl_doc Hom.ext

/-- Equality of base-preserving Lie algebroid morphisms is equivalent to equality of their
underlying bundle homomorphisms. -/
add_decl_doc Hom.ext_iff

namespace Hom

variable {A₁ : LieAlgebroid I F₁ V₁} {A₂ : LieAlgebroid I F₂ V₂}

/-- Pushforward of smooth sections along a base-preserving Lie algebroid morphism, linear over
`C^∞(M, ℝ)`. -/
def mapSection (Φ : A₁.Hom A₂) : Cₛ^∞⟮I; F₁, V₁⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F₂, V₂⟯ where
  toFun a := ⟨fun x ↦ Φ.toBundleHom x (a x), Φ.toBundleHom.contMDiff.clm_bundle_apply a.contMDiff⟩
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp

/-- Pointwise evaluation formula `(Φ.mapSection a) x = Φ.toBundleHom x (a x)`. -/
@[simp] theorem mapSection_apply (Φ : A₁.Hom A₂) (a : Cₛ^∞⟮I; F₁, V₁⟯) (x : M) :
    Φ.mapSection a x = Φ.toBundleHom x (a x) := (rfl)

/-- Section pushforward along a Lie algebroid morphism preserves section brackets. -/
@[simp] theorem mapSection_bracket (Φ : A₁.Hom A₂) (a b : Cₛ^∞⟮I; F₁, V₁⟯) :
    Φ.mapSection (A₁.bracket a b) = A₂.bracket (Φ.mapSection a) (Φ.mapSection b) := by
  ext x; exact Φ.map_bracket_apply a b x

/-- Pushforward along a Lie algebroid morphism preserves anchor vector fields. -/
@[simp] theorem anchorField_mapSection (Φ : A₁.Hom A₂) (a : Cₛ^∞⟮I; F₁, V₁⟯) :
    A₂.anchorField (Φ.mapSection a) = A₁.anchorField a := by ext x; simp [Φ.anchor_comp]

/-- Pushforward along a Lie algebroid morphism preserves directional derivatives along the
anchor. -/
@[simp] theorem anchorDeriv_mapSection (Φ : A₁.Hom A₂) (a : Cₛ^∞⟮I; F₁, V₁⟯) (f : C^∞⟮I, M; ℝ⟯) :
    A₂.anchorDeriv (Φ.mapSection a) f = A₁.anchorDeriv a f := by
  ext x; simp only [anchorDeriv_apply, mapSection_apply, Φ.anchor_comp]

/-- The Lie algebra homomorphism `Γ(A₁) →ₗ⁅ℝ⁆ Γ(A₂)` induced by a base-preserving Lie algebroid
morphism. -/
def toLieHom (Φ : A₁.Hom A₂) : A₁.Sections →ₗ⁅ℝ⁆ A₂.Sections where
  toFun s := A₂.sectionsEquiv.symm (Φ.mapSection (A₁.sectionsEquiv s))
  map_add' _ _ := by simp only [map_add]
  map_smul' c s := by
    rw [LinearMapClass.map_smul_of_tower A₁.sectionsEquiv c,
      LinearMapClass.map_smul_of_tower Φ.mapSection c,
      LinearMapClass.map_smul_of_tower A₂.sectionsEquiv.symm c, RingHom.id_apply]
  map_lie' {_ _} := A₂.sectionsEquiv.injective <| by
    rw [A₂.sectionsEquiv.apply_symm_apply, A₂.sectionsEquiv_lie, A₁.sectionsEquiv_lie,
      Φ.mapSection_bracket, A₂.sectionsEquiv.apply_symm_apply, A₂.sectionsEquiv.apply_symm_apply]

/-- Under `sectionsEquiv`, `Φ.toLieHom` corresponds to `Φ.mapSection`. -/
@[simp] theorem sectionsEquiv_toLieHom (Φ : A₁.Hom A₂) (s : A₁.Sections) :
    A₂.sectionsEquiv (Φ.toLieHom s) = Φ.mapSection (A₁.sectionsEquiv s) :=
  A₂.sectionsEquiv.apply_symm_apply _

/-- Every base-preserving morphism between Lie algebroids over smooth vector bundles on a
finite-dimensional Hausdorff manifold induces a morphism of Lie–Rinehart algebras over
`AlgHom.id ℝ C^∞⟮I, M; ℝ⟯`. -/
def toLieRinehartHom [FiniteDimensional ℝ E] [T2Space M] [ContMDiffVectorBundle ∞ F₁ V₁ I]
    [ContMDiffVectorBundle ∞ F₂ V₂ I] (Φ : A₁.Hom A₂) :
    A₁.Sections →ₗ⁅AlgHom.id ℝ C^∞⟮I, M; ℝ⟯⁆ A₂.Sections where
  toLieHom := Φ.toLieHom
  map_smul_apply' _ _ := A₂.sectionsEquiv.injective <| by
    rw [sectionsEquiv_toLieHom, map_smul, map_smul, map_smul, AlgHom.coe_id, id_eq,
      sectionsEquiv_toLieHom]
  apply_lie' _ _ := by
    simp only [AlgHom.coe_id, id_eq, Sections.lie_def, sectionsEquiv_toLieHom,
      anchorDeriv_mapSection]

/-- Evaluation of `Φ.toLieRinehartHom` agrees with `Φ.toLieHom`. -/
@[simp] theorem toLieRinehartHom_apply [FiniteDimensional ℝ E] [T2Space M]
    [ContMDiffVectorBundle ∞ F₁ V₁ I] [ContMDiffVectorBundle ∞ F₂ V₂ I]
    (Φ : A₁.Hom A₂) (s : A₁.Sections) : Φ.toLieRinehartHom s = Φ.toLieHom s := (rfl)

end Hom

end HomDef

section HomId

variable [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul ℝ (V₁ x)]

/-- The identity base-preserving morphism on a Lie algebroid. -/
protected def Hom.id (A : LieAlgebroid I F₁ V₁) : A.Hom A where
  toBundleHom := ⟨fun x ↦ ContinuousLinearMap.id ℝ (V₁ x),
    TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const (c := fun _ ↦ .id ℝ F₁)
      fun _ _ hx _ ↦ by ext; rw [ContinuousLinearMap.inCoordinates_eq hx hx]; simp⟩
  anchor_comp _ _ := rfl
  map_bracket_apply _ _ _ := rfl

/-- The identity Lie algebroid morphism acts as the identity on each fiber. -/
@[simp] theorem Hom.id_toBundleHom_apply (A : LieAlgebroid I F₁ V₁) (x : M) (v : V₁ x) :
    (Hom.id A).toBundleHom x v = v := (rfl)

/-- Pushing forward a smooth section along `Hom.id A` leaves it unchanged. -/
@[simp] theorem Hom.id_mapSection (A : LieAlgebroid I F₁ V₁) (a : Cₛ^∞⟮I; F₁, V₁⟯) :
    (Hom.id A).mapSection a = a := by ext x; simp

end HomId

section HomComp

variable [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
  [∀ x, IsTopologicalAddGroup (V₃ x)] [∀ x, ContinuousSMul ℝ (V₃ x)]
  {A₁ : LieAlgebroid I F₁ V₁} {A₂ : LieAlgebroid I F₂ V₂} {A₃ : LieAlgebroid I F₃ V₃}

/-- Composition of base-preserving Lie algebroid morphisms. -/
protected def Hom.comp (Ψ : A₂.Hom A₃) (Φ : A₁.Hom A₂) : A₁.Hom A₃ where
  toBundleHom := Ψ.toBundleHom.clmComp Φ.toBundleHom
  anchor_comp x v := by simp [Ψ.anchor_comp, Φ.anchor_comp]
  map_bracket_apply a b x := by
    have hmap (s : Cₛ^∞⟮I; F₁, V₁⟯) : Ψ.mapSection (Φ.mapSection s) =
        ⟨fun y ↦ (Ψ.toBundleHom.clmComp Φ.toBundleHom) y (s y),
          (Ψ.toBundleHom.clmComp Φ.toBundleHom).contMDiff.clm_bundle_apply s.contMDiff⟩ := by
      ext y; simp [ContMDiffSection.clmComp_apply]
    calc (Ψ.toBundleHom.clmComp Φ.toBundleHom) x (A₁.bracket a b x)
      _ = Ψ.mapSection (Φ.mapSection (A₁.bracket a b)) x := by
            rw [ContMDiffSection.clmComp_apply]; rfl
      _ = A₃.bracket (Ψ.mapSection (Φ.mapSection a)) (Ψ.mapSection (Φ.mapSection b)) x := by
            rw [Φ.mapSection_bracket, Ψ.mapSection_bracket]
      _ = _ := by rw [hmap a, hmap b]

/-- Fiberwise evaluation formula for the composition `Ψ.comp Φ` of Lie algebroid morphisms. -/
@[simp] theorem Hom.comp_toBundleHom_apply (Ψ : A₂.Hom A₃) (Φ : A₁.Hom A₂) (x : M) (v : V₁ x) :
    (Ψ.comp Φ).toBundleHom x v = Ψ.toBundleHom x (Φ.toBundleHom x v) :=
  congrArg (· v) (ContMDiffSection.clmComp_apply Ψ.toBundleHom Φ.toBundleHom x)

/-- Section pushforward along `Ψ.comp Φ` is the composition of the individual pushforwards. -/
@[simp] theorem Hom.comp_mapSection (Ψ : A₂.Hom A₃) (Φ : A₁.Hom A₂) (a : Cₛ^∞⟮I; F₁, V₁⟯) :
    (Ψ.comp Φ).mapSection a = Ψ.mapSection (Φ.mapSection a) := by ext x; simp

end HomComp

/-- Left identity law for composition of base-preserving Lie algebroid morphisms. -/
@[simp] theorem Hom.id_comp [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
    {A₁ : LieAlgebroid I F₁ V₁} {A₂ : LieAlgebroid I F₂ V₂} (Φ : A₁.Hom A₂) :
    (Hom.id A₂).comp Φ = Φ := by ext x v; simp

/-- Right identity law for composition of base-preserving Lie algebroid morphisms. -/
@[simp] theorem Hom.comp_id [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul ℝ (V₁ x)]
    [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
    {A₁ : LieAlgebroid I F₁ V₁} {A₂ : LieAlgebroid I F₂ V₂} (Φ : A₁.Hom A₂) :
    Φ.comp (Hom.id A₁) = Φ := by ext x v; simp

/-- Associativity of composition of base-preserving Lie algebroid morphisms. -/
theorem Hom.comp_assoc {F₄ : Type*} [NormedAddCommGroup F₄] [NormedSpace ℝ F₄] {V₄ : M → Type*}
    [TopologicalSpace (TotalSpace F₄ V₄)] [∀ x, AddCommGroup (V₄ x)] [∀ x, Module ℝ (V₄ x)]
    [∀ x, TopologicalSpace (V₄ x)] [FiberBundle F₄ V₄] [VectorBundle ℝ F₄ V₄]
    [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
    [∀ x, IsTopologicalAddGroup (V₃ x)] [∀ x, ContinuousSMul ℝ (V₃ x)]
    [∀ x, IsTopologicalAddGroup (V₄ x)] [∀ x, ContinuousSMul ℝ (V₄ x)]
    {A₁ : LieAlgebroid I F₁ V₁} {A₂ : LieAlgebroid I F₂ V₂} {A₃ : LieAlgebroid I F₃ V₃}
    {A₄ : LieAlgebroid I F₄ V₄} (Ξ : A₃.Hom A₄) (Ψ : A₂.Hom A₃) (Φ : A₁.Hom A₂) :
    (Ξ.comp Ψ).comp Φ = Ξ.comp (Ψ.comp Φ) := by ext x v; simp

section Terminality

variable [FiniteDimensional ℝ E] [T2Space M] [ContMDiffVectorBundle ∞ F₁ V₁ I]

/-- On a finite-dimensional Hausdorff manifold, the anchor of any Lie algebroid `A` over a smooth
vector bundle defines a canonical base-preserving Lie algebroid morphism `A → TM`. -/
def anchorHom (A : LieAlgebroid I F₁ V₁) : A.Hom (LieAlgebroid.tangent I M) where
  toBundleHom := A.anchor
  anchor_comp x v := by simp
  map_bracket_apply a b x := by
    rw [tangent_bracket_apply]
    have hsec (s : Cₛ^∞⟮I; F₁, V₁⟯) :
        (⟨fun y ↦ A.anchor y (s y), A.anchor.contMDiff.clm_bundle_apply s.contMDiff⟩ :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) = A.anchorField s := by
      ext y; exact (A.anchorField_apply s y).symm
    rw [hsec a, hsec b]; exact A.anchor_bracket a b x

/-- Fiberwise evaluation of `A.anchorHom` agrees with `A.anchor`. -/
@[simp] theorem anchorHom_toBundleHom_apply (A : LieAlgebroid I F₁ V₁) (x : M) (v : V₁ x) :
    A.anchorHom.toBundleHom x v = A.anchor x v := (rfl)

/-- Pushing forward a smooth section along `A.anchorHom` yields its anchor vector field. -/
@[simp] theorem anchorHom_mapSection (A : LieAlgebroid I F₁ V₁) (a : Cₛ^∞⟮I; F₁, V₁⟯) :
    A.anchorHom.mapSection a = A.anchorField a := by ext x; simp

/-- Terminality of the tangent Lie algebroid `TM`: every base-preserving Lie algebroid morphism
`Φ : A → TM` coincides with `A.anchorHom`. -/
theorem Hom.eq_anchorHom {A : LieAlgebroid I F₁ V₁} (Φ : A.Hom (LieAlgebroid.tangent I M)) :
    Φ = A.anchorHom := by ext x v; simpa using Φ.anchor_comp x v

end Terminality

/-! ### Abelian Lie algebroid and characterization of Lie algebra bundles -/

variable (I F₁ V₁) in
/-- The abelian Lie algebroid on a real vector bundle `V₁ → M`, with zero anchor and zero section
bracket. -/
def abelian : LieAlgebroid I F₁ V₁ where
  anchor := 0
  bracket := 0
  bracket_self _ := rfl
  bracket_bracket _ _ _ := (add_zero 0).symm
  bracket_smul_apply _ _ _ _ := by
    simp only [LinearMap.zero_apply, ContMDiffSection.coe_zero, Pi.zero_apply, smul_zero,
      _root_.zero_apply, map_zero, zero_smul, add_zero]

/-- The anchor of `abelian I F₁ V₁` vanishes pointwise. -/
@[simp] theorem abelian_anchor_apply (x : M) (v : V₁ x) : (abelian I F₁ V₁).anchor x v = 0 := (rfl)

/-- The section bracket of `abelian I F₁ V₁` vanishes pointwise. -/
@[simp] theorem abelian_bracket_apply (a b : Cₛ^∞⟮I; F₁, V₁⟯) (x : M) :
    (abelian I F₁ V₁).bracket a b x = 0 := (rfl)

section ZeroAnchorCriterion

variable [FiniteDimensional ℝ E] [T2Space M] [ContMDiffVectorBundle ∞ F₁ V₁ I]

/-- On a smooth vector bundle over a finite-dimensional Hausdorff manifold, right
`C^∞(M, ℝ)`-linearity of the Lie algebroid bracket holds if and only if every anchor derivation
vanishes. -/
theorem bracket_smul_right_eq_iff_anchorDeriv_eq_zero (A : LieAlgebroid I F₁ V₁) :
    (∀ (a b : Cₛ^∞⟮I; F₁, V₁⟯) (f : C^∞⟮I, M; ℝ⟯), A.bracket a (f • b) = f • A.bracket a b) ↔
      ∀ (a : Cₛ^∞⟮I; F₁, V₁⟯) (f : C^∞⟮I, M; ℝ⟯), A.anchorDeriv a f = 0 := by
  refine ⟨fun hlin a f ↦ ?_,
    fun h0 a b f ↦ by rw [A.bracket_smul_right, h0 a f, zero_smul, add_zero]⟩
  ext x
  rcases subsingleton_or_nontrivial (V₁ x) with hV | hV
  · simp only [anchorDeriv_apply, Subsingleton.elim (a x) 0, map_zero, ContMDiffMap.coe_zero,
      Pi.zero_apply]
  · obtain ⟨v, hv⟩ := exists_ne (0 : V₁ x)
    obtain ⟨b, hb, hbx⟩ := FiberBundle.exists_contMDiff_section_eq I F₁ ∞ v
    have hsec : A.anchorDeriv a f • (⟨b, hb⟩ : Cₛ^∞⟮I; F₁, V₁⟯) = 0 := by
      have h := A.bracket_smul_right a ⟨b, hb⟩ f
      rw [hlin a ⟨b, hb⟩ f] at h
      exact add_eq_left.1 h.symm
    have hzero : A.anchorDeriv a f x • b x = 0 := by simpa using congr($hsec x)
    exact (smul_eq_zero.1 hzero).resolve_right (by simpa [hbx] using hv)

/-- On a smooth vector bundle over a finite-dimensional Hausdorff manifold, every anchor derivation
vanishes if and only if the anchor bundle map itself is zero. -/
theorem anchorDeriv_eq_zero_iff_anchor_eq_zero (A : LieAlgebroid I F₁ V₁) :
    (∀ (a : Cₛ^∞⟮I; F₁, V₁⟯) (f : C^∞⟮I, M; ℝ⟯), A.anchorDeriv a f = 0) ↔ A.anchor = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hρ a f ↦ by
    ext x; simp only [anchorDeriv_apply, hρ, ContMDiffSection.coe_zero, Pi.zero_apply,
      _root_.zero_apply, map_zero, ContMDiffMap.coe_zero]⟩
  ext x v
  obtain ⟨a, ha, hax⟩ := FiberBundle.exists_contMDiff_section_eq I F₁ ∞ v
  refine tangentToPointDerivation_injective x (Derivation.ext fun (f : C^∞⟮I, M; ℝ⟯) ↦ ?_)
  refine (tangentToPointDerivation_apply x _ f).trans <| Eq.trans ?_
    (tangentToPointDerivation_apply x _ f).symm
  have hx : mvfderiv I f x (A.anchor x v) = 0 := by
    rw [← hax]; exact (A.anchorDeriv_apply ⟨a, ha⟩ f x).symm.trans (by rw [h0 ⟨a, ha⟩ f]; rfl)
  rw [hx]; simp only [ContMDiffSection.coe_zero, Pi.zero_apply, _root_.zero_apply, map_zero]

/-- On a smooth vector bundle over a finite-dimensional Hausdorff manifold, right
`C^∞(M, ℝ)`-linearity of the Lie algebroid bracket holds if and only if the anchor bundle map is
zero. -/
theorem bracket_smul_right_eq_iff_anchor_eq_zero (A : LieAlgebroid I F₁ V₁) :
    (∀ (a b : Cₛ^∞⟮I; F₁, V₁⟯) (f : C^∞⟮I, M; ℝ⟯), A.bracket a (f • b) = f • A.bracket a b) ↔
      A.anchor = 0 :=
  (A.bracket_smul_right_eq_iff_anchorDeriv_eq_zero).trans A.anchorDeriv_eq_zero_iff_anchor_eq_zero

/-- Three-way characterization of Lie algebra bundles among Lie algebroids over a smooth vector
bundle on a finite-dimensional Hausdorff manifold: (1) `C^∞(M, ℝ)`-linearity of `[a, f • b]`,
(2) vanishing of all anchor derivations `ρ(a) f`, and (3) vanishing of the anchor `ρ = 0`. -/
theorem tfae_bracket_smul_eq_anchor_eq_zero (A : LieAlgebroid I F₁ V₁) :
    List.TFAE
      [∀ (a b : Cₛ^∞⟮I; F₁, V₁⟯) (f : C^∞⟮I, M; ℝ⟯), A.bracket a (f • b) = f • A.bracket a b,
       ∀ (a : Cₛ^∞⟮I; F₁, V₁⟯) (f : C^∞⟮I, M; ℝ⟯), A.anchorDeriv a f = 0,
       A.anchor = 0] := by
  tfae_have 1 ↔ 2 := A.bracket_smul_right_eq_iff_anchorDeriv_eq_zero
  tfae_have 2 ↔ 3 := A.anchorDeriv_eq_zero_iff_anchor_eq_zero
  tfae_finish

end ZeroAnchorCriterion

end Morphisms

end LieAlgebroid

end TauCeti

end
