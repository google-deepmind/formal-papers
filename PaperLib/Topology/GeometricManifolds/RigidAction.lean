module

public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Geometry.Manifold.Instances.Comap
public import TauCeti.Geometry.Manifold.SMulGroupoid
public import TauCeti.LinearAlgebra.AffineSpace.AffineEquiv

import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Analytical Group Actions, Local Rigidity, and `(G, X)`-Maps

This module develops locally rigid (*analytical*) group actions, unique connected extension in
Thurston's pseudogroup `TauCeti.smulGroupoid G X`, and the functoriality and analytic-continuation
rigidity of `(G, X)`-maps between `(G, X)`-manifolds.

## Main declarations

- `TauCeti.IsAnalyticalSMul`, `TauCeti.IsAnalyticalVAdd`, `TauCeti.isAnalyticalSMul_iff`,
  `TauCeti.eq_of_smul_eventuallyEq_nhds`, `TauCeti.isAnalyticalSMul_iff_eq_one_of_eqOn_isOpen`,
  `TauCeti.IsAnalyticalSMul.toFaithfulSMul`, `TauCeti.piecewiseScaleHomeomorph`,
  `TauCeti.piecewiseScaleZPowersMulEquiv`,
  `TauCeti.not_isAnalyticalSMul_zpowers_piecewiseScaleHomeomorph`,
  `TauCeti.not_isAnalyticalSMul_homeomorph_real`,
  `TauCeti.not_isAnalyticalVAdd_additive_homeomorph_real`
- `ContinuousAffineEquiv.instGroup`, `ContinuousAffineEquiv.applyMulAction`,
  `ContinuousLinearEquiv.applyMulAction`, `LinearIsometryEquiv.applyMulAction`
- `TauCeti.existsUnique_smul_eventuallyEq`, `TauCeti.localSMulElem`,
  `TauCeti.isLocallyConstant_localSMulElem`, `TauCeti.existsUnique_smul_eqOn_of_isConnected`,
  `TauCeti.existsUnique_eventuallyEq_nhds_connectedComponentIn`,
  `TauCeti.existsUnique_smul_eqOn_of_isOpen_connectedComponentIn`,
  `TauCeti.existsUnique_smul_eqOn_connectedComponentIn`,
  `TauCeti.existsUnique_smul_eqOn_source_of_mem_smulGroupoid`
- `IsLocalHomeomorph.compatible_chartAt_chartedSpaceComap`,
  `IsLocalHomeomorph.hasGroupoid_of_mem_atlas_eq_chartAt_chartedSpaceComap`,
  `IsLocalHomeomorph.isSMulChartedMap_chartedSpaceComap`,
  `IsLocalHomeomorph.isSMulChartedMap_of_comp`
- `TauCeti.IsSMulChartedMapAt`, `TauCeti.IsSMulChartedMap`,
  `TauCeti.isSMulChartedMapAt_iff_of_mem_atlas`, `TauCeti.isSMulChartedMapAt_model_iff`,
  `TauCeti.IsSMulChartedMap.isLocalHomeomorph`, `TauCeti.IsSMulChartedMap.eq_of_eventuallyEq`,
  `TauCeti.existsUnique_smul_comp_of_isSMulChartedMap`, `TauCeti.developingHolonomyHom`,
  `TauCeti.developingHolonomyHom_const_smul`, `TauCeti.not_isSMulChartedMapAt_const_zero_real`,
  `TauCeti.not_isSMulChartedMap_const_zero_real`

## References

* Zhengyu Zou, *Vertex-minimal hyperbolic origami 2-torus*, arXiv:2509.18668 (2025) (source
  licensed under CC BY 4.0).
-/

public section
open Set Filter Topology ChartedSpace StructureGroupoid
open scoped Manifold

/-! ### Canonical Evaluation Actions of Affine and Linear Automorphism Groups -/

section EvaluationActions
namespace ContinuousAffineEquiv
variable {k P V : Type*} [Ring k] [AddCommGroup V] [Module k V] [AddTorsor V P]
  [TopologicalSpace P]
/-- Continuous affine self-equivalences `P ≃ᴬ[k] P` form a group under composition, matching
`AffineEquiv.group` (`e * e' = e'.trans e`). -/
instance instGroup : Group (P ≃ᴬ[k] P) where
  one := refl k P; mul e e' := e'.trans e; inv := symm
  mul_assoc e₁ e₂ e₃ := trans_assoc e₃ e₂ e₁
  one_mul := trans_refl; mul_one := refl_trans; inv_mul_cancel := self_trans_symm

/-- The identity continuous affine automorphism coerces to `id`. -/
@[simp, grind =] theorem coe_one : ⇑(1 : P ≃ᴬ[k] P) = id := rfl

/-- Multiplication in `P ≃ᴬ[k] P` coerces to function composition `e ∘ e'`. -/
@[simp, grind =] theorem coe_mul (e e' : P ≃ᴬ[k] P) : ⇑(e * e') = e ∘ e' := rfl

/-- The identity continuous affine automorphism fixes every point. -/
@[simp, grind =] theorem one_apply (x : P) : (1 : P ≃ᴬ[k] P) x = x := rfl

/-- Pointwise evaluation of multiplication in `P ≃ᴬ[k] P`. -/
@[simp, grind =] theorem mul_apply (e e' : P ≃ᴬ[k] P) (x : P) : (e * e') x = e (e' x) := rfl

/-- Pointwise evaluation of the inverse in `P ≃ᴬ[k] P`. -/
@[simp, grind =] theorem inv_apply (e : P ≃ᴬ[k] P) (x : P) : e⁻¹ x = e.symm x := rfl

/-- The group `P ≃ᴬ[k] P` of continuous affine automorphisms acts on `P` by evaluation. -/
instance applyMulAction : MulAction (P ≃ᴬ[k] P) P where
  smul e x := e x; one_smul _ := rfl; mul_smul _ _ _ := rfl

/-- Scalar action of `P ≃ᴬ[k] P` on `P` is function evaluation. -/
@[simp, grind =] theorem smul_def (e : P ≃ᴬ[k] P) (x : P) : e • x = e x := rfl

/-- The evaluation action of `P ≃ᴬ[k] P` on `P` is faithful. -/
instance applyFaithfulSMul : FaithfulSMul (P ≃ᴬ[k] P) P := ⟨fun h ↦ ContinuousAffineEquiv.ext h⟩

/-- Each continuous affine automorphism acts continuously on `P`. -/
instance applyContinuousConstSMul : ContinuousConstSMul (P ≃ᴬ[k] P) P := ⟨fun e ↦ e.continuous⟩
end ContinuousAffineEquiv

namespace ContinuousLinearEquiv
variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [TopologicalSpace M]
/-- The group `M ≃L[R] M` of continuous linear automorphisms acts on `M` by evaluation. -/
instance applyMulAction : MulAction (M ≃L[R] M) M where
  smul e x := e x; one_smul _ := rfl; mul_smul _ _ _ := rfl

/-- Scalar action of `M ≃L[R] M` on `M` is function evaluation. -/
@[simp, grind =] theorem smul_def (e : M ≃L[R] M) (x : M) : e • x = e x := rfl

/-- The evaluation action of `M ≃L[R] M` on `M` is faithful. -/
instance applyFaithfulSMul : FaithfulSMul (M ≃L[R] M) M := ⟨fun h ↦ DFunLike.ext _ _ h⟩

/-- Each continuous linear automorphism acts continuously on `M`. -/
instance applyContinuousConstSMul : ContinuousConstSMul (M ≃L[R] M) M := ⟨fun e ↦ e.continuous⟩
end ContinuousLinearEquiv

namespace LinearIsometryEquiv
variable {R E : Type*} [Semiring R] [SeminormedAddCommGroup E] [Module R E]
/-- The group `E ≃ₗᵢ[R] E` of linear isometric automorphisms acts on `E` by evaluation. -/
instance applyMulAction : MulAction (E ≃ₗᵢ[R] E) E where
  smul e x := e x; one_smul _ := rfl; mul_smul _ _ _ := rfl

/-- Scalar action of `E ≃ₗᵢ[R] E` on `E` is function evaluation. -/
@[simp, grind =] theorem smul_def (e : E ≃ₗᵢ[R] E) (x : E) : e • x = e x := rfl

/-- The evaluation action of `E ≃ₗᵢ[R] E` on `E` is faithful. -/
instance applyFaithfulSMul : FaithfulSMul (E ≃ₗᵢ[R] E) E := ⟨fun h ↦ LinearIsometryEquiv.ext h⟩

/-- Each linear isometric automorphism acts continuously on `E`. -/
instance applyContinuousConstSMul : ContinuousConstSMul (E ≃ₗᵢ[R] E) E := ⟨fun e ↦ e.continuous⟩
end LinearIsometryEquiv
end EvaluationActions

/-! ### Pulled-Back Groupoid Structures Along Local Homeomorphisms -/

namespace IsLocalHomeomorph
variable {H M B : Type*} [TopologicalSpace H] [TopologicalSpace M] [TopologicalSpace B]
  [ChartedSpace H B] {p : M → B} (hp : IsLocalHomeomorph p)
/-- For a local homeomorphism `p : M → B` into a `𝒢`-structured charted space `B` (where `𝒢` is
closed under restriction), the coordinate change between any two preferred charts of
`hp.chartedSpaceComap` lies in `𝒢`, since it is a restriction of a coordinate change of `B` to an
open subset. -/
theorem compatible_chartAt_chartedSpaceComap (𝒢 : StructureGroupoid H) [ClosedUnderRestriction 𝒢]
    [HasGroupoid B 𝒢] (x y : M) :
    let := hp.chartedSpaceComap (H := H)
    (chartAt H x).symm.trans (chartAt H y) ∈ 𝒢 := by
  dsimp only
  rw [hp.chartAt_chartedSpaceComap x, hp.chartAt_chartedSpaceComap y]
  set Lx := hp.localInverseAt x; set Ly := hp.localInverseAt y
  set cx := chartAt H (p x); set cy := chartAt H (p y)
  let V : Set B := Lx.source ∩ Lx ⁻¹' Ly.target
  have hU_open : IsOpen (cx.target ∩ cx.symm ⁻¹' V) :=
    cx.continuousOn_symm.isOpen_inter_preimage cx.open_target
      (Lx.continuousOn.isOpen_inter_preimage Lx.open_source Ly.open_target)
  have hmem : (cx.symm ≫ₕ cy).restr (cx.target ∩ cx.symm ⁻¹' V) ∈ 𝒢 :=
    closedUnderRestriction' (StructureGroupoid.compatible 𝒢 (chart_mem_atlas H (p x))
      (chart_mem_atlas H (p y))) hU_open
  refine 𝒢.mem_of_eqOnSource hmem ⟨?_, ?_⟩
  · ext z
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.restr_source, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.trans_apply, mem_inter_iff,
      mem_preimage, interior_eq_iff_isOpen.mpr hU_open, V, Lx, Ly, cx, cy]
    refine ⟨fun ⟨⟨hz1, hz2⟩, hz3, hz4⟩ ↦ ?_, fun ⟨⟨hz1, hz_cy⟩, _, hz2, hz3⟩ ↦ ?_⟩
    · rw [hp.localInverseAt_symm y, hp.apply_localInverseAt_of_mem hz2] at hz4
      exact ⟨⟨hz1, hz4⟩, hz1, hz2, hz3⟩
    · rw [hp.localInverseAt_symm y, hp.apply_localInverseAt_of_mem hz2]
      exact ⟨⟨hz1, hz2⟩, hz3, hz_cy⟩
  · intro z hz
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm,
      OpenPartialHomeomorph.trans_apply, mem_inter_iff, mem_preimage] at hz
    simp only [OpenPartialHomeomorph.restr_apply, OpenPartialHomeomorph.trans_apply,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm, cx, cy]
    rw [hp.localInverseAt_symm y, hp.apply_localInverseAt_of_mem hz.1.2]

/-- Any charted-space structure on `M` whose atlas consists of preferred charts of
`hp.chartedSpaceComap` inherits any structure groupoid `𝒢` closed under restriction from `B`. -/
theorem hasGroupoid_of_mem_atlas_eq_chartAt_chartedSpaceComap [ChartedSpace H M]
    (𝒢 : StructureGroupoid H) [ClosedUnderRestriction 𝒢] [HasGroupoid B 𝒢]
    (hatlas : ∀ e ∈ atlas H M, ∃ x : M, e = @chartAt H _ M _ hp.chartedSpaceComap x) :
    HasGroupoid M 𝒢 := by
  refine ⟨fun {e e'} he he' ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hatlas e he
  obtain ⟨y, rfl⟩ := hatlas e' he'
  exact hp.compatible_chartAt_chartedSpaceComap 𝒢 x y
end IsLocalHomeomorph

namespace TauCeti
/-! ### Analytical (Locally Rigid) Actions -/

/-- Typeclass for locally rigid (*analytical*) additive actions on a topological space: two elements
whose translations coincide on a nonempty open set are equal. -/
class IsAnalyticalVAdd (G X : Type*) [VAdd G X] [TopologicalSpace X] : Prop where
  /-- Two elements acting identically on a nonempty open subset of `X` are equal. -/
  eq_of_eqOn_isOpen : ∀ {g₁ g₂ : G} {U : Set X}, IsOpen U → U.Nonempty →
    Set.EqOn (g₁ +ᵥ ·) (g₂ +ᵥ ·) U → g₁ = g₂

/-- Typeclass for locally rigid (*analytical*) scalar actions on a topological space: two elements
whose actions coincide on a nonempty open set are equal. -/
@[to_additive]
class IsAnalyticalSMul (G X : Type*) [SMul G X] [TopologicalSpace X] : Prop where
  /-- Two elements acting identically on a nonempty open subset of `X` are equal. -/
  eq_of_eqOn_isOpen : ∀ {g₁ g₂ : G} {U : Set X}, IsOpen U → U.Nonempty →
    Set.EqOn (g₁ • ·) (g₂ • ·) U → g₁ = g₂

section AnalyticalBasic
variable {G X : Type*} [SMul G X] [TopologicalSpace X]
/-- Explicit characterization of `IsAnalyticalSMul G X`. -/
@[to_additive /-- Explicit characterization of `IsAnalyticalVAdd G X`. -/]
theorem isAnalyticalSMul_iff :
    IsAnalyticalSMul G X ↔ ∀ {g₁ g₂ : G} {U : Set X}, IsOpen U → U.Nonempty →
      Set.EqOn (g₁ • ·) (g₂ • ·) U → g₁ = g₂ := ⟨fun h ↦ h.eq_of_eqOn_isOpen, fun h ↦ ⟨h⟩⟩

/-- Two elements of an analytical action whose orbit maps have the same germ at `x : X` are
equal. -/
@[to_additive /-- Two elements of an analytical additive action whose translations have the same
  germ at `x : X` are equal. -/]
theorem eq_of_smul_eventuallyEq_nhds [IsAnalyticalSMul G X] {g₁ g₂ : G} {x : X}
    (h : (g₁ • · : X → X) =ᶠ[𝓝 x] (g₂ • ·)) : g₁ = g₂ :=
  let ⟨_, hU_eq, hU_open, hxU⟩ := eventually_nhds_iff.mp h
  IsAnalyticalSMul.eq_of_eqOn_isOpen hU_open ⟨x, hxU⟩ hU_eq
namespace IsAnalyticalSMul
/-- An analytical action on a nonempty topological space is faithful. -/
@[to_additive /-- An analytical additive action on a nonempty topological space is faithful. -/]
instance toFaithfulSMul [IsAnalyticalSMul G X] [Nonempty X] : FaithfulSMul G X :=
  ⟨fun h ↦ IsAnalyticalSMul.eq_of_eqOn_isOpen isOpen_univ univ_nonempty fun x _ ↦ h x⟩
end IsAnalyticalSMul
/-- Any action of a subsingleton type is vacuously analytical. -/
@[to_additive /-- Any additive action of a subsingleton type is vacuously analytical. -/]
instance (priority := low) instIsAnalyticalSMulOfSubsingleton [Subsingleton G] :
    IsAnalyticalSMul G X := ⟨fun _ _ _ ↦ Subsingleton.elim _ _⟩
end AnalyticalBasic

section AnalyticalGroup
/-- For a group action, local rigidity holds if and only if the only group element fixing a nonempty
open subset pointwise is the identity. -/
@[to_additive /-- For an additive group action, local rigidity holds if and only if the only element
  fixing a nonempty open subset pointwise is zero. -/]
theorem isAnalyticalSMul_iff_eq_one_of_eqOn_isOpen {G X : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] :
    IsAnalyticalSMul G X ↔
      ∀ {g : G} {U : Set X}, IsOpen U → U.Nonempty → (∀ x ∈ U, g • x = x) → g = 1 := by
  refine ⟨fun h {_ _} hU hne hfix ↦
    h.eq_of_eqOn_isOpen hU hne fun x hx ↦ (hfix x hx).trans (one_smul G x).symm,
    fun h ↦ ⟨fun {g₁ g₂ U} hU hne heq ↦ ?_⟩⟩
  refine (inv_mul_eq_one.mp (h hU hne fun x hx ↦ ?_)).symm
  rw [mul_smul, inv_smul_eq_iff]; exact heq hx

/-- Left multiplication of a group on itself is analytical for any topology on `G`. -/
@[to_additive /-- Left translation of an additive group on itself is analytical for any topology on
  `G`. -/]
instance instIsAnalyticalSMulSelf (G : Type*) [Group G] [TopologicalSpace G] :
    IsAnalyticalSMul G G := ⟨fun _ ⟨_, hx⟩ h ↦ mul_right_cancel (h hx)⟩

/-- `Multiplicative G` acts analytically whenever `G` acts additively and analytically. -/
instance instIsAnalyticalSMulMultiplicative {G X : Type*} [VAdd G X] [TopologicalSpace X]
    [IsAnalyticalVAdd G X] : IsAnalyticalSMul (Multiplicative G) X :=
  ⟨fun hU hne h ↦ Multiplicative.toAdd.injective (IsAnalyticalVAdd.eq_of_eqOn_isOpen hU hne h)⟩

/-- `Additive G` acts additively and analytically whenever `G` acts multiplicatively and
analytically. -/
instance instIsAnalyticalVAddAdditive {G X : Type*} [SMul G X] [TopologicalSpace X]
    [IsAnalyticalSMul G X] : IsAnalyticalVAdd (Additive G) X :=
  ⟨fun hU hne h ↦ Additive.toMul.injective (IsAnalyticalSMul.eq_of_eqOn_isOpen hU hne h)⟩
namespace Submonoid
/-- A submonoid inherits local rigidity from an ambient analytical action. -/
@[to_additive /-- An additive submonoid inherits local rigidity from an ambient analytical additive
  action. -/]
instance instIsAnalyticalSMul {M X : Type*} [Monoid M] [MulAction M X]
    [TopologicalSpace X] [IsAnalyticalSMul M X] (S : _root_.Submonoid M) :
    IsAnalyticalSMul S X :=
  ⟨fun hU hne h ↦ Subtype.ext (IsAnalyticalSMul.eq_of_eqOn_isOpen hU hne h)⟩
end Submonoid
namespace Subgroup
/-- A subgroup inherits local rigidity from an ambient analytical action. -/
@[to_additive /-- An additive subgroup inherits local rigidity from an ambient analytical additive
  action. -/]
instance instIsAnalyticalSMul {G X : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [IsAnalyticalSMul G X] (H : _root_.Subgroup G) :
    IsAnalyticalSMul H X :=
  ⟨fun hU hne h ↦ Subtype.ext (IsAnalyticalSMul.eq_of_eqOn_isOpen hU hne h)⟩
end Subgroup
/-- Pullback of local rigidity along an injective action map `φ : H → G` and an open equivariant map
`f : X → Y` (for instance an open embedding). -/
@[to_additive /-- Pullback of additive local rigidity along an injective map `φ : H → G` and an open
  equivariant map `f : X → Y`. -/]
theorem IsAnalyticalSMul.of_equivariant {H G X Y : Type*} [SMul H X] [SMul G Y]
    [TopologicalSpace X] [TopologicalSpace Y] [IsAnalyticalSMul G Y]
    {φ : H → G} (hφ : Function.Injective φ) {f : X → Y} (hf_open : IsOpenMap f)
    (hequiv : ∀ (h : H) (x : X), f (h • x) = φ h • f x) : IsAnalyticalSMul H X where
  eq_of_eqOn_isOpen {h₁ h₂ U} hU hne heq := hφ <|
    IsAnalyticalSMul.eq_of_eqOn_isOpen (hf_open U hU) (hne.image f) fun _ ⟨x, hxU, hy⟩ ↦ by
      subst hy; have hx_eq : h₁ • x = h₂ • x := heq hxU
      dsimp only; rw [← hequiv h₁ x, ← hequiv h₂ x, hx_eq]

/-- Pullback of local rigidity along an injective action homomorphism on the same space. -/
@[to_additive /-- Pullback of additive local rigidity along an injective map on the same space. -/]
theorem IsAnalyticalSMul.of_injective {H G X : Type*} [SMul H X] [SMul G X]
    [TopologicalSpace X] [IsAnalyticalSMul G X] {φ : H → G} (hφ : Function.Injective φ)
    (hsmul : ∀ (h : H) (x : X), h • x = φ h • x) : IsAnalyticalSMul H X :=
  IsAnalyticalSMul.of_equivariant hφ IsOpenMap.id hsmul
end AnalyticalGroup

/-! ### Real Affine, Linear, Isometric, and Dilation Rigidity -/

section NormedRealRigidity
variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]
/-- Real affine automorphisms of a normed affine torsor `P` over `V` act analytically via
`IsOpen.affineSpan_eq_top` and `AffineEquiv.ext_on`. -/
instance instIsAnalyticalSMulAffineEquiv : IsAnalyticalSMul (P ≃ᵃ[ℝ] P) P :=
  ⟨fun hU hne h ↦ AffineEquiv.ext_on (hU.affineSpan_eq_top hne) _ _ h⟩

/-- Continuous real affine automorphisms `P ≃ᴬ[ℝ] P` of a normed affine torsor act analytically. -/
instance instIsAnalyticalSMulContinuousAffineEquiv : IsAnalyticalSMul (P ≃ᴬ[ℝ] P) P :=
  IsAnalyticalSMul.of_injective ContinuousAffineEquiv.toAffineEquiv_injective fun _ _ ↦ rfl

/-- Continuous real linear automorphisms `V ≃L[ℝ] V` of a normed real vector space act
analytically. -/
instance instIsAnalyticalSMulContinuousLinearEquiv : IsAnalyticalSMul (V ≃L[ℝ] V) V :=
  IsAnalyticalSMul.of_injective (φ := fun e : V ≃L[ℝ] V ↦ e.toAffineEquiv)
    (fun _ _ h ↦ DFunLike.ext _ _ fun x ↦ congrArg (fun a : V ≃ᵃ[ℝ] V ↦ a x) h) fun _ _ ↦ rfl

/-- Real linear isometry equivalences `V ≃ₗᵢ[ℝ] V` of a normed real vector space act
analytically. -/
instance instIsAnalyticalSMulLinearIsometryEquiv : IsAnalyticalSMul (V ≃ₗᵢ[ℝ] V) V :=
  IsAnalyticalSMul.of_injective (φ := LinearIsometryEquiv.toContinuousLinearEquiv)
    (fun _ _ h ↦ LinearIsometryEquiv.ext fun x ↦ congrArg (fun a : V ≃L[ℝ] V ↦ a x) h)
    fun _ _ ↦ rfl

/-- Nonzero real scalar dilations `ℝˣ` act analytically on any nontrivial normed `ℝ`-vector space,
by embedding `ℝˣ` into `V ≃L[ℝ] V` via `ContinuousLinearEquiv.smulLeft`. -/
instance instIsAnalyticalSMulUnitsReal [Nontrivial V] : IsAnalyticalSMul ℝˣ V :=
  IsAnalyticalSMul.of_injective
    (φ := ContinuousLinearEquiv.smulLeft (G := ℝˣ) (R₁ := ℝ) (M₁ := V))
    (fun _ _ h ↦
      let ⟨v, hv⟩ := exists_ne (0 : V)
      Units.ext <| smul_left_injective ℝ hv <| congrArg (fun e : V ≃L[ℝ] V ↦ e v) h)
    fun _ _ ↦ rfl
end NormedRealRigidity

/-! ### Non-Vacuity and Non-Tautology Witnesses Separating `IsAnalyticalSMul` from `FaithfulSMul` -/

section Witnesses
private theorem piecewiseScale_eq_min_max (c : ℝ) :
    (fun x : ℝ ↦ if x ≤ 0 then x else c * x) = fun x : ℝ ↦ min x 0 + c • max x 0 :=
  funext fun x ↦ by
    by_cases hx : x ≤ 0
    · simp [hx]
    · have hx' : 0 ≤ x := le_of_not_ge hx; simp [hx, min_eq_right hx', max_eq_left hx']

/-- Explicit piecewise-linear homeomorphism of `ℝ` equal to the identity on `(-∞, 0]` and to
multiplication by `2` on `(0, ∞)`. It fixes `(-2, -1)` pointwise yet sends `1` to `2`. -/
noncomputable def piecewiseScaleHomeomorph : ℝ ≃ₜ ℝ where
  toFun x := if x ≤ 0 then x else 2 * x
  invFun y := if y ≤ 0 then y else 2⁻¹ * y
  left_inv x := by
    by_cases hx : x ≤ 0
    · simp [hx]
    · have hx' : ¬ 2 * x ≤ 0 := by linarith
      simp [hx, hx']
  right_inv y := by
    by_cases hy : y ≤ 0
    · simp [hy]
    · have hy' : ¬ 2⁻¹ * y ≤ 0 := by linarith
      simp only [hy, hy', ↓reduceIte]; ring
  continuous_toFun := by
    rw [piecewiseScale_eq_min_max (2 : ℝ)]
    exact (continuous_id.min continuous_const).add
      ((continuous_id.max continuous_const).const_smul (2 : ℝ))
  continuous_invFun := by
    rw [piecewiseScale_eq_min_max (2⁻¹ : ℝ)]
    exact (continuous_id.min continuous_const).add
      ((continuous_id.max continuous_const).const_smul (2⁻¹ : ℝ))

/-- Definitional unfolding lemma for `piecewiseScaleHomeomorph`. -/
theorem piecewiseScaleHomeomorph_def (x : ℝ) :
    piecewiseScaleHomeomorph x = if x ≤ 0 then x else 2 * x := (rfl)

/-- On `(-∞, 0]`, `piecewiseScaleHomeomorph` acts as the identity. -/
@[simp, grind =] theorem piecewiseScaleHomeomorph_apply_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    piecewiseScaleHomeomorph x = x := by simp [piecewiseScaleHomeomorph_def, hx]

/-- On `(0, ∞)`, `piecewiseScaleHomeomorph` scales by `2`. -/
@[simp, grind =] theorem piecewiseScaleHomeomorph_apply_of_pos {x : ℝ} (hx : 0 < x) :
    piecewiseScaleHomeomorph x = 2 * x := by simp [piecewiseScaleHomeomorph_def, not_le.mpr hx]

/-- On `(-∞, 0]`, `piecewiseScaleHomeomorph.symm` acts as the identity. -/
@[simp, grind =] theorem piecewiseScaleHomeomorph_symm_apply_of_nonpos {y : ℝ} (hy : y ≤ 0) :
    piecewiseScaleHomeomorph.symm y = y := by
  change (if y ≤ 0 then y else 2⁻¹ * y) = y; simp [hy]

/-- On `(0, ∞)`, `piecewiseScaleHomeomorph.symm` scales by `2⁻¹`. -/
@[simp, grind =] theorem piecewiseScaleHomeomorph_symm_apply_of_pos {y : ℝ} (hy : 0 < y) :
    piecewiseScaleHomeomorph.symm y = 2⁻¹ * y := by
  change (if y ≤ 0 then y else 2⁻¹ * y) = 2⁻¹ * y; simp [not_le.mpr hy]

/-- Every integer power of `piecewiseScaleHomeomorph` fixes `(-∞, 0]` pointwise. -/
@[simp, grind =] theorem piecewiseScaleHomeomorph_zpow_apply_of_nonpos {x : ℝ} (hx : x ≤ 0)
    (n : ℤ) : (piecewiseScaleHomeomorph ^ n) x = x := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Homeomorph.mul_def, Homeomorph.trans_apply, ih,
      piecewiseScaleHomeomorph_apply_of_nonpos hx]
  | pred k ih =>
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Homeomorph.mul_def, Homeomorph.trans_apply, ih]
    exact piecewiseScaleHomeomorph_symm_apply_of_nonpos hx

/-- On `[0, ∞)`, `(piecewiseScaleHomeomorph ^ n) x = 2 ^ n * x`. -/
theorem piecewiseScaleHomeomorph_zpow_apply_of_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℤ) :
    (piecewiseScaleHomeomorph ^ n) x = (2 : ℝ) ^ n * x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [mul_zero, piecewiseScaleHomeomorph_zpow_apply_of_nonpos le_rfl]
  · induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Homeomorph.mul_def, Homeomorph.trans_apply, ih,
        piecewiseScaleHomeomorph_apply_of_pos (mul_pos (zpow_pos two_pos k) hx_pos),
        zpow_add₀ two_ne_zero, zpow_one, mul_assoc]
    | pred k ih =>
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Homeomorph.mul_def, Homeomorph.trans_apply, ih]
      change piecewiseScaleHomeomorph.symm _ = _
      rw [piecewiseScaleHomeomorph_symm_apply_of_pos (mul_pos (zpow_pos two_pos (-k)) hx_pos),
        zpow_add₀ two_ne_zero, zpow_neg_one, mul_assoc]

/-- Infinite-cyclic group isomorphism `Multiplicative ℤ ≃* Subgroup.zpowers σ` for
`σ = piecewiseScaleHomeomorph`. -/
noncomputable def piecewiseScaleZPowersMulEquiv :
    Multiplicative ℤ ≃* _root_.Subgroup.zpowers piecewiseScaleHomeomorph :=
  MonoidHom.ofInjective (f := zpowersHom (ℝ ≃ₜ ℝ) piecewiseScaleHomeomorph) fun _ _ hm ↦ by
    have h1 := congrArg (fun e : ℝ ≃ₜ ℝ ↦ e 1) hm
    simp only [zpowersHom_apply, piecewiseScaleHomeomorph_zpow_apply_of_nonneg zero_le_one,
      mul_one] at h1
    exact Multiplicative.toAdd.injective (zpow_right_injective₀ two_pos (by norm_num) h1)

/-- Coercion of `piecewiseScaleZPowersMulEquiv m` to `ℝ ≃ₜ ℝ` is
`piecewiseScaleHomeomorph ^ m.toAdd`. -/
@[simp, grind =] theorem piecewiseScaleZPowersMulEquiv_coe_apply (m : Multiplicative ℤ) :
    (piecewiseScaleZPowersMulEquiv m : ℝ ≃ₜ ℝ) = piecewiseScaleHomeomorph ^ m.toAdd := (rfl)

/-- The infinite cyclic subgroup `H = ⟨piecewiseScaleHomeomorph⟩ ≤ (ℝ ≃ₜ ℝ)` acts continuously and
faithfully on `ℝ`, yet not analytically. -/
theorem not_isAnalyticalSMul_zpowers_piecewiseScaleHomeomorph :
    FaithfulSMul (_root_.Subgroup.zpowers piecewiseScaleHomeomorph) ℝ ∧
      ContinuousConstSMul (_root_.Subgroup.zpowers piecewiseScaleHomeomorph) ℝ ∧
      ¬ IsAnalyticalSMul (_root_.Subgroup.zpowers piecewiseScaleHomeomorph) ℝ := by
  refine ⟨⟨fun hall ↦ Subtype.ext (Homeomorph.ext hall)⟩, ⟨fun h ↦ h.val.continuous⟩, fun h ↦ ?_⟩
  let σ : _root_.Subgroup.zpowers piecewiseScaleHomeomorph :=
    ⟨piecewiseScaleHomeomorph, _root_.Subgroup.mem_zpowers _⟩
  have heq : σ = 1 := (isAnalyticalSMul_iff_eq_one_of_eqOn_isOpen.mp h) isOpen_Ioo
    (Set.nonempty_Ioo.mpr (by norm_num : (-2 : ℝ) < -1)) fun x hx ↦ by
      have hx0 : x ≤ 0 := by linarith [hx.2]
      change piecewiseScaleHomeomorph x = x; simp [hx0]
  have h1 := congrArg (fun g : _root_.Subgroup.zpowers piecewiseScaleHomeomorph ↦
    (g : ℝ ≃ₜ ℝ) 1) heq
  change piecewiseScaleHomeomorph 1 = 1 at h1
  rw [piecewiseScaleHomeomorph_apply_of_pos zero_lt_one, mul_one] at h1; norm_num at h1

/-- Positive non-vacuity witness on a nontrivial normed real space: `ℝ ≃ᵃ[ℝ] ℝ`, `ℝˣ`, and
`Multiplicative ℝ` act faithfully and analytically on `ℝ`. -/
theorem isAnalyticalSMul_affineEquiv_real :
    Nontrivial (ℝ ≃ᵃ[ℝ] ℝ) ∧ IsAnalyticalSMul (ℝ ≃ᵃ[ℝ] ℝ) ℝ ∧ IsAnalyticalSMul ℝˣ ℝ ∧
      IsAnalyticalSMul (Multiplicative ℝ) ℝ := by
  refine ⟨⟨1, AffineEquiv.constVAdd ℝ ℝ (1 : ℝ), fun h ↦ ?_⟩,
    inferInstance, inferInstance, inferInstance⟩
  have h0 := congrArg (fun e : ℝ ≃ᵃ[ℝ] ℝ ↦ e 0) h
  norm_num [AffineEquiv.constVAdd_apply] at h0

/-- Negative non-tautology witness separating `IsAnalyticalSMul` from `FaithfulSMul` on a nontrivial
carrier: `ℝ ≃ₜ ℝ` acts faithfully on `ℝ`, yet its action is not analytical. -/
theorem not_isAnalyticalSMul_homeomorph_real :
    Nontrivial (ℝ ≃ₜ ℝ) ∧ FaithfulSMul (ℝ ≃ₜ ℝ) ℝ ∧ ¬ IsAnalyticalSMul (ℝ ≃ₜ ℝ) ℝ := by
  refine ⟨⟨1, piecewiseScaleHomeomorph, fun h ↦ ?_⟩, inferInstance, fun _ ↦
    not_isAnalyticalSMul_zpowers_piecewiseScaleHomeomorph.2.2
      (Subgroup.instIsAnalyticalSMul (_root_.Subgroup.zpowers piecewiseScaleHomeomorph))⟩
  have h1 := congrArg (fun e : ℝ ≃ₜ ℝ ↦ e 1) h
  have hp1 : piecewiseScaleHomeomorph 1 = 2 := by
    rw [piecewiseScaleHomeomorph_apply_of_pos zero_lt_one, mul_one]
  linarith [show (1 : ℝ ≃ₜ ℝ) (1 : ℝ) = 1 from rfl]

/-- Negative non-tautology witness for `IsAnalyticalVAdd` on a nontrivial carrier:
`Additive (ℝ ≃ₜ ℝ)` acts faithfully by `+ᵥ` on `ℝ`, yet its additive action is not analytical. -/
theorem not_isAnalyticalVAdd_additive_homeomorph_real :
    Nontrivial (Additive (ℝ ≃ₜ ℝ)) ∧ FaithfulVAdd (Additive (ℝ ≃ₜ ℝ)) ℝ ∧
      ¬ IsAnalyticalVAdd (Additive (ℝ ≃ₜ ℝ)) ℝ := by
  refine ⟨⟨Additive.ofMul 1, Additive.ofMul piecewiseScaleHomeomorph, fun h ↦ ?_⟩,
    ⟨fun hall ↦ Additive.toMul.injective (Homeomorph.ext hall)⟩, fun h ↦
      not_isAnalyticalSMul_homeomorph_real.2.2 ⟨fun hU hne heq ↦
        Additive.ofMul.injective (h.eq_of_eqOn_isOpen hU hne heq)⟩⟩
  have h1 := congrArg (fun e : ℝ ≃ₜ ℝ ↦ e 1) (Additive.ofMul.injective h)
  have hp1 : piecewiseScaleHomeomorph 1 = 2 := by
    rw [piecewiseScaleHomeomorph_apply_of_pos zero_lt_one, mul_one]
  linarith [show (1 : ℝ ≃ₜ ℝ) (1 : ℝ) = 1 from rfl]
end Witnesses

/-! ### Unique Local Group Germ and Connected Extension for `smulPregroupoid` -/

section LocalGermAndExtension
variable {G X : Type*} [Monoid G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [IsAnalyticalSMul G X]
/-- If `f : X → X` belongs to `smulPregroupoid G X` on `U` and `G` acts analytically on `X`, then at
each `x : U` there is a *unique* element `g : G` whose action agrees with `f` near `x`. -/
theorem existsUnique_smul_eventuallyEq {f : X → X} {U : Set X}
    (hf : (smulPregroupoid G X).property f U) (x : U) :
    ∃! g : G, f =ᶠ[𝓝 (x : X)] (g • ·) :=
  let ⟨g, hg⟩ := smulPregroupoid_property.mp hf x.val x.property
  ⟨g, hg, fun _ hg' ↦ eq_of_smul_eventuallyEq_nhds (hg'.symm.trans hg)⟩

/-- The unique group element `g : G` representing the germ of `f` at `x : U` when `f` satisfies
`(smulPregroupoid G X).property f U` for an analytical action. -/
noncomputable def localSMulElem {f : X → X} {U : Set X}
    (hf : (smulPregroupoid G X).property f U) (x : U) : G :=
  (existsUnique_smul_eventuallyEq hf x).choose

/-- Near `x : U`, `f` agrees with the scalar action of `localSMulElem hf x`. -/
theorem localSMulElem_spec {f : X → X} {U : Set X}
    (hf : (smulPregroupoid G X).property f U) (x : U) :
    f =ᶠ[𝓝 (x : X)] (localSMulElem hf x • ·) := (existsUnique_smul_eventuallyEq hf x).choose_spec.1

/-- Characterization of `localSMulElem hf x` by neighborhood germ equality. -/
theorem localSMulElem_eq_iff {f : X → X} {U : Set X}
    (hf : (smulPregroupoid G X).property f U) {x : U} {g : G} :
    localSMulElem hf x = g ↔ f =ᶠ[𝓝 (x : X)] (g • ·) :=
  ⟨fun h ↦ h ▸ localSMulElem_spec hf x,
    fun h ↦ ((existsUnique_smul_eventuallyEq hf x).choose_spec.2 g h).symm⟩

/-- The local group germ of `(g • ·)` at any point `x : U` is `g`. -/
@[simp, grind =] theorem localSMulElem_smul (g : G) {U : Set X}
    (hg : (smulPregroupoid G X).property (g • ·) U) (x : U) :
    localSMulElem hg x = g := (localSMulElem_eq_iff hg).mpr EventuallyEq.rfl

/-- The local group germ of `id` at any point `x : U` is `1`. -/
@[simp, grind =] theorem localSMulElem_id {U : Set X}
    (hid : (smulPregroupoid G X).property id U) (x : U) :
    localSMulElem hid x = 1 :=
  (localSMulElem_eq_iff hid).mpr (Eventually.of_forall fun y ↦ (one_smul G y).symm)

/-- The local group germ map `localSMulElem hf : U → G` is locally constant on `U`. -/
theorem isLocallyConstant_localSMulElem {f : X → X} {U : Set X}
    (hf : (smulPregroupoid G X).property f U) : IsLocallyConstant (localSMulElem hf) :=
  (IsLocallyConstant.iff_exists_open _).mpr fun x ↦
    let ⟨V, hV_eq, hV_open, hxV⟩ := eventually_nhds_iff.mp (localSMulElem_spec hf x)
    ⟨Subtype.val ⁻¹' V, hV_open.preimage continuous_subtypeVal, hxV, fun _ hyV ↦
      (localSMulElem_eq_iff hf).mpr (Filter.eventuallyEq_of_mem (hV_open.mem_nhds hyV) hV_eq)⟩

/-- **Connected Extension Uniqueness**: on a connected open set `U ⊆ X`, any map `f : X → X` that is
locally given by the analytical action of `G` agrees on all of `U` with a unique global element `g :
G`. -/
theorem existsUnique_smul_eqOn_of_isConnected {f : X → X} {U : Set X} (hU : IsOpen U)
    (hconn : IsConnected U) (hf : (smulPregroupoid G X).property f U) :
    ∃! g : G, Set.EqOn f (g • ·) U := by
  let : PreconnectedSpace U := Subtype.preconnectedSpace hconn.isPreconnected
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  let g₀ := localSMulElem hf ⟨x₀, hx₀⟩
  have hg₀ : Set.EqOn f (g₀ • ·) U := fun y hy ↦ by
    have hy_eq : localSMulElem hf ⟨y, hy⟩ = g₀ :=
      (isLocallyConstant_localSMulElem hf).apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨x₀, hx₀⟩
    simpa only [hy_eq] using (localSMulElem_spec hf ⟨y, hy⟩).eq_of_nhds
  exact ⟨g₀, hg₀, fun g hg ↦ IsAnalyticalSMul.eq_of_eqOn_isOpen hU hconn.nonempty
    fun _ hy ↦ (hg hy).symm.trans (hg₀ hy)⟩

/-- On *any* topological space `X`, a map `f` locally given by the analytical action of `G` on `U`
agrees in a neighborhood of every `y ∈ connectedComponentIn U x` (`x ∈ U`) with a unique global
element `g : G` (hence `Set.EqOn f (g • ·) (connectedComponentIn U x)`). -/
theorem existsUnique_eventuallyEq_nhds_connectedComponentIn {f : X → X} {U : Set X}
    (hf : (smulPregroupoid G X).property f U) {x : X} (hx : x ∈ U) :
    ∃! g : G, ∀ y ∈ connectedComponentIn U x, f =ᶠ[𝓝 y] (g • ·) := by
  let := Subtype.preconnectedSpace (isPreconnected_connectedComponentIn (F := U) (x := x))
  let g₀ := localSMulElem hf ⟨x, hx⟩
  have hconst := (isLocallyConstant_localSMulElem hf).comp_continuous
    (continuous_inclusion (connectedComponentIn_subset U x))
  refine ⟨g₀, fun y hy ↦ ?_, fun g hg ↦
    (existsUnique_smul_eventuallyEq hf ⟨x, hx⟩).choose_spec.2 g
      (hg x (mem_connectedComponentIn hx))⟩
  have hy_eq : localSMulElem hf ⟨y, connectedComponentIn_subset U x hy⟩ = g₀ :=
    hconst.apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨x, mem_connectedComponentIn hx⟩
  simpa only [hy_eq] using localSMulElem_spec hf ⟨y, connectedComponentIn_subset U x hy⟩

/-- Pointwise agreement `Set.EqOn f (localSMulElem hf ⟨x, hx⟩ • ·) (connectedComponentIn U x)` on
any topological space `X` without local connectedness. -/
theorem eqOn_connectedComponentIn_localSMulElem {f : X → X} {U : Set X}
    (hf : (smulPregroupoid G X).property f U) {x : X} (hx : x ∈ U) :
    Set.EqOn f (localSMulElem hf ⟨x, hx⟩ • ·) (connectedComponentIn U x) :=
  let ⟨_, hg, _⟩ := existsUnique_eventuallyEq_nhds_connectedComponentIn hf hx
  ((localSMulElem_eq_iff hf (x := ⟨x, hx⟩)).mpr (hg x (mem_connectedComponentIn hx))).symm ▸
    fun y hy ↦ (hg y hy).eq_of_nhds

/-- Whenever `connectedComponentIn U x` (`x ∈ U`) is open in `X`, `f` agrees on
`connectedComponentIn U x` with a unique global element of `G`. -/
theorem existsUnique_smul_eqOn_of_isOpen_connectedComponentIn {f : X → X} {U : Set X}
    (hf : (smulPregroupoid G X).property f U) {x : X} (hx : x ∈ U)
    (hopen : IsOpen (connectedComponentIn U x)) :
    ∃! g : G, Set.EqOn f (g • ·) (connectedComponentIn U x) :=
  existsUnique_smul_eqOn_of_isConnected hopen (isConnected_connectedComponentIn_iff.mpr hx)
    (smulPregroupoid_property.mpr fun y hy ↦
      smulPregroupoid_property.mp hf y (connectedComponentIn_subset U x hy))

/-- On a locally connected model space `X`, a map locally given by the analytical action of `G` on
an open set `U` agrees on each connected component `connectedComponentIn U x` (`x ∈ U`) with a
unique global element of `G`. -/
theorem existsUnique_smul_eqOn_connectedComponentIn [LocallyConnectedSpace X] {f : X → X}
    {U : Set X} (hU : IsOpen U) (hf : (smulPregroupoid G X).property f U) {x : X} (hx : x ∈ U) :
    ∃! g : G, Set.EqOn f (g • ·) (connectedComponentIn U x) :=
  existsUnique_smul_eqOn_of_isOpen_connectedComponentIn hf hx hU.connectedComponentIn
end LocalGermAndExtension

section GroupoidExtension
variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [IsAnalyticalSMul G X]
/-- Every open partial homeomorphism in `smulGroupoid G X` with connected source agrees on its
entire source with a unique global element of `G`. -/
theorem existsUnique_smul_eqOn_source_of_mem_smulGroupoid {e : OpenPartialHomeomorph X X}
    (he : e ∈ smulGroupoid G X) (hconn : IsConnected e.source) :
    ∃! g : G, Set.EqOn e (g • ·) e.source :=
  existsUnique_smul_eqOn_of_isConnected e.open_source hconn
    (smulPregroupoid_property.mpr (mem_smulGroupoid_iff.mp he))
end GroupoidExtension

/-! ### `(G, X)`-Maps Between `(G, X)`-Manifolds -/

private def IsSMulWithinAt (G X : Type*) [Monoid G] [TopologicalSpace X] [MulAction G X]
    (f : X → X) (s : Set X) (x : X) : Prop := x ∈ s → ∃ g : G, f =ᶠ[𝓝[s] x] (g • ·)

private theorem isSMulWithinAt_univ {G X : Type*} [Monoid G] [TopologicalSpace X] [MulAction G X]
    {f : X → X} {x : X} :
    IsSMulWithinAt G X f univ x ↔ ∃ g : G, f =ᶠ[𝓝 x] (g • ·) := by simp [IsSMulWithinAt]

private theorem isSMulWithinAt_localInvariantProp (G X : Type*) [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] :
    (smulGroupoid G X).LocalInvariantProp (smulGroupoid G X) (IsSMulWithinAt G X) where
  is_local {s x u f} hu hxu := by
    have hnhds : 𝓝[s ∩ u] x = 𝓝[s] x :=
      inter_comm s u ▸ nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (hu.mem_nhds hxu))
    simp only [IsSMulWithinAt, mem_inter_iff, hnhds]
    exact ⟨fun h hx ↦ h hx.1, fun h hx ↦ h ⟨hx, hxu⟩⟩
  right_invariance' {s x f e} he hxe h hx := by
    obtain ⟨g, hg⟩ := h (by simpa only [e.left_inv hxe, mem_preimage] using hx)
    obtain ⟨ge, hge⟩ := mem_smulGroupoid_iff.mp ((smulGroupoid G X).symm he) (e x) (e.mapsTo hxe)
    refine ⟨g * ge, ?_⟩
    have h_tendsto : Tendsto e.symm (𝓝[e.symm ⁻¹' s] (e x)) (𝓝[s] x) := by
      have hsub : MapsTo e.symm (e.symm ⁻¹' s) s := fun _ hy ↦ hy
      have hc := (e.continuousAt_symm (e.mapsTo hxe)).continuousWithinAt.tendsto_nhdsWithin hsub
      rwa [e.left_inv hxe] at hc
    filter_upwards [h_tendsto.eventually hg, hge.filter_mono nhdsWithin_le_nhds] with y hy1 hy2
    simp only [Function.comp_apply] at hy1 ⊢; rw [hy1, hy2, mul_smul]
  congr_of_forall {s x f f'} hff' _ h hx := by
    obtain ⟨g, hg⟩ := h hx
    exact ⟨g, Filter.eventually_of_mem (Filter.inter_mem self_mem_nhdsWithin hg)
      fun y ⟨hys, hy⟩ ↦ (hff' y hys).symm.trans hy⟩
  left_invariance' {s x f e'} he' _ hxe' h hx := by
    obtain ⟨g, hg⟩ := h hx
    obtain ⟨ge', hge'⟩ := mem_smulGroupoid_iff.mp he' (f x) hxe'
    refine ⟨ge' * g, ?_⟩
    have h_cont : ContinuousWithinAt f s x :=
      (continuous_const_smul g).continuousWithinAt.congr_of_eventuallyEq hg
        (mem_of_mem_nhdsWithin hx hg)
    filter_upwards [h_cont.eventually hge', hg] with y hy1 hy2
    simp only [Function.comp_apply] at hy1 ⊢; rw [hy1, hy2, mul_smul]

section SMulChartedMap
/-- A map `f : M → N` between `X`-charted spaces is a `(G, X)`-map at `p : M` if `f` is continuous
at `p` and, in the preferred charts at `p` and `f p`, agrees near `chartAt X p p` with left scalar
multiplication by some `g : G`. -/
def IsSMulChartedMapAt (G X : Type*) [Monoid G] [TopologicalSpace X] [MulAction G X]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace X M] [TopologicalSpace N] [ChartedSpace X N]
    (f : M → N) (p : M) : Prop :=
  ContinuousAt f p ∧ ∃ g : G,
    chartAt X (f p) ∘ f ∘ (chartAt X p).symm =ᶠ[𝓝 (chartAt X p p)] (g • ·)

/-- A map `f : M → N` between `X`-charted spaces is a `(G, X)`-map (or developing map when `N = X`)
if it is a `(G, X)`-map at every point of `M`. -/
def IsSMulChartedMap (G X : Type*) [Monoid G] [TopologicalSpace X] [MulAction G X]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace X M] [TopologicalSpace N] [ChartedSpace X N]
    (f : M → N) : Prop := ∀ p : M, IsSMulChartedMapAt G X f p

section MonoidAPI
variable {G X : Type*} [Monoid G] [TopologicalSpace X] [MulAction G X]
  {M N P : Type*} [TopologicalSpace M] [ChartedSpace X M]
  [TopologicalSpace N] [ChartedSpace X N] [TopologicalSpace P] [ChartedSpace X P]
/-- Definitional characterization of `IsSMulChartedMapAt`. -/
@[simp, grind =] theorem isSMulChartedMapAt_iff {f : M → N} {p : M} :
    IsSMulChartedMapAt G X f p ↔
      ContinuousAt f p ∧ ∃ g : G,
        chartAt X (f p) ∘ f ∘ (chartAt X p).symm =ᶠ[𝓝 (chartAt X p p)] (g • ·) := Iff.rfl

/-- Definitional characterization of `IsSMulChartedMap`. -/
@[simp, grind =] theorem isSMulChartedMap_iff {f : M → N} :
    IsSMulChartedMap G X f ↔ ∀ p : M, IsSMulChartedMapAt G X f p := Iff.rfl

private theorem isSMulChartedMapAt_eq_liftPropAt (f : M → N) (p : M) :
    IsSMulChartedMapAt G X f p ↔ LiftPropAt (IsSMulWithinAt G X) f p := by
  rw [liftPropAt_iff, isSMulWithinAt_univ, isSMulChartedMapAt_iff]

/-- Pointwise continuity extracted from `IsSMulChartedMapAt`. -/
theorem IsSMulChartedMapAt.continuousAt {f : M → N} {p : M}
    (hf : IsSMulChartedMapAt G X f p) : ContinuousAt f p := hf.1

/-- Global continuity extracted from `IsSMulChartedMap`. -/
theorem IsSMulChartedMap.continuous {f : M → N} (hf : IsSMulChartedMap G X f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun p ↦ (hf p).continuousAt

/-- Pointwise congruence for `IsSMulChartedMapAt` under neighborhood germ equality. -/
theorem IsSMulChartedMapAt.congr_of_eventuallyEq {f₁ f₂ : M → N} {p : M}
    (hf₁ : IsSMulChartedMapAt G X f₁ p) (h : f₂ =ᶠ[𝓝 p] f₁) :
    IsSMulChartedMapAt G X f₂ p := by
  obtain ⟨hcont₁, g, hg⟩ := hf₁
  refine ⟨hcont₁.congr h.symm, g, ?_⟩
  filter_upwards [((chartAt X p).tendsto_symm (mem_chart_source X p)).eventually h, hg]
    with x hx hgx
  simpa only [Function.comp_apply, h.eq_of_nhds, hx] using hgx

/-- The identity map of any `X`-charted space is a `(G, X)`-map. -/
theorem isSMulChartedMap_id : IsSMulChartedMap G X (id : M → M) := fun p ↦
  ⟨continuousAt_id, 1, ((chartAt X p).eventually_right_inverse' (mem_chart_source X p)).mono
    fun _ hxt ↦ by simp [hxt]⟩

/-- The inclusion of an open subspace `U : Opens M` into `M` is a `(G, X)`-map. -/
theorem isSMulChartedMap_subtypeVal (U : TopologicalSpace.Opens M) :
    IsSMulChartedMap G X (Subtype.val : U → M) := fun x ↦ by
  refine ⟨continuous_subtypeVal.continuousAt, 1, ?_⟩
  change _ =ᶠ[𝓝 (chartAt X x.val x.val)] _
  filter_upwards [(U.chartAt_subtypeVal_symm_eventuallyEq (H := X) (x := x)).symm,
    (chartAt X x.val).eventually_right_inverse' (mem_chart_source X x.val)] with z hz hzt
  simp only [Function.comp_apply, one_smul]
  have hz' : Subtype.val ((chartAt X x).symm z) = (chartAt X x.val).symm z := hz
  rw [hz', hzt]

variable (G) in
/-- A local homeomorphism `p : E → M` is a `(G, X)`-map with respect to the charted-space structure
`hp.chartedSpaceComap` pulled back from `M`. -/
theorem _root_.IsLocalHomeomorph.isSMulChartedMap_chartedSpaceComap
    {E : Type*} [TopologicalSpace E] {p : E → M} (hp : IsLocalHomeomorph p) :
    let := hp.chartedSpaceComap (H := X)
    IsSMulChartedMap G X p := by
  let := hp.chartedSpaceComap (H := X)
  refine isSMulChartedMap_iff.mpr fun x ↦
    isSMulChartedMapAt_iff.mpr ⟨hp.continuous.continuousAt, 1, ?_⟩
  set L := hp.localInverseAt x; set c := chartAt X (p x)
  have h1 : ∀ᶠ z in 𝓝 (chartAt X x x), c.symm z ∈ L.source ∧ z ∈ c.target := by
    rw [hp.chartAt_chartedSpaceComap_apply x x]
    have hx_mem : c.symm (c (p x)) ∈ L.source := by
      rw [c.left_inv (mem_chart_source X (p x))]; exact hp.apply_self_mem_localInverseAt_source
    exact ((c.continuousAt_symm (c.map_source (mem_chart_source X (p x)))).eventually_mem
      (L.open_source.mem_nhds hx_mem)).and
      (c.open_target.mem_nhds (c.map_source (mem_chart_source X (p x))))
  filter_upwards [h1] with z ⟨hzL, hzt⟩
  simp only [Function.comp_apply, one_smul]
  rw [hp.chartAt_chartedSpaceComap x]
  simp only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm,
    OpenPartialHomeomorph.trans_apply]
  rw [hp.apply_localInverseAt_of_mem hzL, c.right_inv hzt]

/-- Any continuous map `f : N → E` into the domain of a local homeomorphism `p : E → M` (equipped
with `hp.chartedSpaceComap`) whose composite `p ∘ f` is a `(G, X)`-map is itself a `(G, X)`-map. -/
theorem _root_.IsLocalHomeomorph.isSMulChartedMap_of_comp
    {E : Type*} [TopologicalSpace E] {p : E → M} (hp : IsLocalHomeomorph p)
    {f : N → E} (hf_cont : Continuous f) (hcomp : IsSMulChartedMap G X (p ∘ f)) :
    let := hp.chartedSpaceComap (H := X); IsSMulChartedMap G X f := by
  let := hp.chartedSpaceComap (H := X)
  refine isSMulChartedMap_iff.mpr fun x ↦ ?_
  obtain ⟨_, a, ha⟩ := isSMulChartedMapAt_iff.mp (isSMulChartedMap_iff.mp hcomp x)
  refine isSMulChartedMapAt_iff.mpr ⟨hf_cont.continuousAt, a, ha.mono fun z hz ↦ ?_⟩
  simp only [Function.comp_apply] at hz ⊢
  rwa [hp.chartAt_chartedSpaceComap_apply (f x) (f ((chartAt X x).symm z))]

section ContinuousAction
variable [ContinuousConstSMul G X]
/-- When the target is the model space `X` (`chartAt X y = refl X`), `D : M → X` is a `(G, X)`-map
at `p` if and only if near `p` it equals `chartAt X p` followed by `g • ·` for some `g : G`. -/
theorem isSMulChartedMapAt_model_iff {D : M → X} {p : M} :
    IsSMulChartedMapAt G X D p ↔ ∃ g : G, D =ᶠ[𝓝 p] fun z ↦ g • chartAt X p z := by
  constructor
  · rintro ⟨_, g, hg⟩
    refine ⟨g, ?_⟩
    filter_upwards [((chartAt X p).continuousAt (mem_chart_source X p)).eventually hg,
      (chartAt X p).eventually_left_inverse (mem_chart_source X p)] with z hz hzs
    simpa [hzs] using hz
  · rintro ⟨g, hg⟩
    refine ⟨((continuous_const_smul g).continuousAt.comp
      ((chartAt X p).continuousAt (mem_chart_source X p))).congr hg.symm, g, ?_⟩
    filter_upwards [((chartAt X p).tendsto_symm (mem_chart_source X p)).eventually hg,
      (chartAt X p).eventually_right_inverse' (mem_chart_source X p)] with x hx hxt
    simpa [hxt] using hx

/-- Global model-space characterization of `(G, X)`-maps `D : M → X` (developing maps). -/
theorem isSMulChartedMap_model_iff {D : M → X} :
    IsSMulChartedMap G X D ↔ ∀ p : M, ∃ g : G, D =ᶠ[𝓝 p] fun z ↦ g • chartAt X p z :=
  forall_congr' fun _ ↦ isSMulChartedMapAt_model_iff

/-- Left scalar multiplication by `g : G` on `X` is a `(G, X)`-map `X → X`. -/
theorem isSMulChartedMap_const_smul_self (g : G) : IsSMulChartedMap G X (g • · : X → X) :=
  isSMulChartedMap_model_iff.mpr fun _ ↦ ⟨g, EventuallyEq.rfl⟩

/-- Postcomposing a model-valued `(G, X)`-map `D : M → X` with `g • ·` yields a `(G, X)`-map. -/
theorem IsSMulChartedMap.const_smul {D : M → X} (hD : IsSMulChartedMap G X D) (g : G) :
    IsSMulChartedMap G X (fun p ↦ g • D p) := fun p ↦ by
  obtain ⟨g₀, hg₀⟩ := isSMulChartedMapAt_model_iff.mp (hD p)
  refine isSMulChartedMapAt_model_iff.mpr ⟨g * g₀, hg₀.mono fun _ hz ↦ ?_⟩
  dsimp only; rw [hz, mul_smul]

/-- Pointwise composition of `(G, X)`-maps. -/
theorem IsSMulChartedMapAt.comp {g : N → P} {f : M → N} {p : M}
    (hg : IsSMulChartedMapAt G X g (f p)) (hf : IsSMulChartedMapAt G X f p) :
    IsSMulChartedMapAt G X (g ∘ f) p := by
  obtain ⟨hf_cont, g₁, hg₁⟩ := hf; obtain ⟨hg_cont, g₂, hg₂⟩ := hg
  refine ⟨hg_cont.comp hf_cont, g₂ * g₁, ?_⟩
  set φ := chartAt X p; set ψ := chartAt X (f p)
  have h_tendsto : Tendsto (fun x ↦ g₁ • x) (𝓝 (φ p)) (𝓝 (ψ (f p))) := by
    have hgp : g₁ • φ p = ψ (f p) := by
      simpa [φ, ψ, φ.left_inv (mem_chart_source X p)] using hg₁.eq_of_nhds.symm
    rw [← hgp]; exact (continuous_const_smul g₁).continuousAt
  filter_upwards [hg₁, h_tendsto.eventually hg₂,
    (φ.tendsto_symm (mem_chart_source X p)).eventually (hf_cont.preimage_mem_nhds
      (ψ.open_source.mem_nhds (mem_chart_source X (f p))))] with x hx₁ hx₂ hfx
  simp only [Function.comp_apply] at hx₁ hx₂ ⊢
  have h_symm_ψ : ψ.symm (g₁ • x) = f (φ.symm x) := by rw [← hx₁, ψ.left_inv hfx]
  rw [← h_symm_ψ, hx₂, mul_smul]

/-- Global composition of `(G, X)`-maps. -/
theorem IsSMulChartedMap.comp {g : N → P} {f : M → N}
    (hg : IsSMulChartedMap G X g) (hf : IsSMulChartedMap G X f) :
    IsSMulChartedMap G X (g ∘ f) := fun p ↦ (hg (f p)).comp (hf p)
end ContinuousAction
end MonoidAPI

section GroupAPI
variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace X M] [TopologicalSpace N] [ChartedSpace X N]
/-- Every structomorphism for `smulGroupoid G X` is a `(G, X)`-map. -/
theorem _root_.Structomorph.isSMulChartedMap (e : Structomorph (smulGroupoid G X) M N) :
    IsSMulChartedMap G X e.toHomeomorph := fun p ↦
  ⟨e.continuous.continuousAt, mem_smulGroupoid_iff.mp
    (e.mem_groupoid (chartAt X p) (chartAt X (e.toHomeomorph p))
      (chart_mem_atlas X p) (chart_mem_atlas X (e.toHomeomorph p)))
    (chartAt X p p) (by simp [mem_chart_source])⟩

/-- Chart-independence of `IsSMulChartedMapAt` across arbitrary charts in the maximal `(G, X)`-atlas
around `p` and `f p`. -/
theorem isSMulChartedMapAt_iff_of_mem_maximalAtlas {f : M → N} {p : M}
    {eM : OpenPartialHomeomorph M X} (heM : eM ∈ (smulGroupoid G X).maximalAtlas M)
    (hp : p ∈ eM.source)
    {eN : OpenPartialHomeomorph N X} (heN : eN ∈ (smulGroupoid G X).maximalAtlas N)
    (hfp : f p ∈ eN.source) :
    IsSMulChartedMapAt G X f p ↔
      ContinuousAt f p ∧ ∃ g : G, eN ∘ f ∘ eM.symm =ᶠ[𝓝 (eM p)] (g • ·) := by
  rw [isSMulChartedMapAt_eq_liftPropAt, ← liftPropWithinAt_univ,
    (isSMulWithinAt_localInvariantProp G X).liftPropWithinAt_indep_chart heM hp heN hfp,
    continuousWithinAt_univ, preimage_univ, isSMulWithinAt_univ]

/-- Chart-independence of `IsSMulChartedMapAt` across arbitrary atlas charts of `(G, X)`-manifolds
around `p` and `f p`. -/
theorem isSMulChartedMapAt_iff_of_mem_atlas [HasGroupoid M (smulGroupoid G X)]
    [HasGroupoid N (smulGroupoid G X)] {f : M → N} {p : M}
    {eM : OpenPartialHomeomorph M X} (heM : eM ∈ atlas X M) (hp : p ∈ eM.source)
    {eN : OpenPartialHomeomorph N X} (heN : eN ∈ atlas X N) (hfp : f p ∈ eN.source) :
    IsSMulChartedMapAt G X f p ↔
      ContinuousAt f p ∧ ∃ g : G, eN ∘ f ∘ eM.symm =ᶠ[𝓝 (eM p)] (g • ·) :=
  isSMulChartedMapAt_iff_of_mem_maximalAtlas
    ((smulGroupoid G X).subset_maximalAtlas heM) hp
    ((smulGroupoid G X).subset_maximalAtlas heN) hfp

/-- Every chart in the atlas of a `(G, X)`-manifold is a `(G, X)`-map at each point of its
source. -/
theorem isSMulChartedMapAt_of_mem_atlas [HasGroupoid M (smulGroupoid G X)]
    {e : OpenPartialHomeomorph M X} (he : e ∈ atlas X M) {p : M} (hp : p ∈ e.source) :
    IsSMulChartedMapAt G X e p :=
  isSMulChartedMapAt_model_iff.mpr (exists_smul_eventuallyEq_chartAt he hp)

/-- Restricting a chart `e ∈ atlas X M` of a `(G, X)`-manifold to its open source yields a global
`(G, X)`-map `e.source → X`. -/
theorem isSMulChartedMap_restrict_of_mem_atlas [HasGroupoid M (smulGroupoid G X)]
    {e : OpenPartialHomeomorph M X} (he : e ∈ atlas X M) :
    let U : TopologicalSpace.Opens M := ⟨e.source, e.open_source⟩
    IsSMulChartedMap G X (fun p : U ↦ e p.val) :=
  fun p ↦ (isSMulChartedMapAt_of_mem_atlas he p.property).comp (isSMulChartedMap_subtypeVal _ p)

/-- A homeomorphism `e : M ≃ₜ N` between `(G, X)`-manifolds that is a `(G, X)`-map upgrades to a
`Structomorph (smulGroupoid G X) M N`. -/
def IsSMulChartedMap.toStructomorph [HasGroupoid M (smulGroupoid G X)]
    [HasGroupoid N (smulGroupoid G X)] (e : M ≃ₜ N) (he : IsSMulChartedMap G X e) :
    Structomorph (smulGroupoid G X) M N where
  toHomeomorph := e
  mem_groupoid c c' hc hc' := mem_smulGroupoid_iff.mpr fun x hx ↦ by
    have h_at := (isSMulChartedMapAt_iff_of_mem_atlas hc (c.map_target hx.1) hc' hx.2.2).mp
      (he (c.symm x))
    rw [c.right_inv hx.1] at h_at; exact h_at.2

/-- The underlying homeomorphism of `he.toStructomorph e` is `e`. -/
@[simp, grind =]
theorem IsSMulChartedMap.toStructomorph_toHomeomorph [HasGroupoid M (smulGroupoid G X)]
    [HasGroupoid N (smulGroupoid G X)] (e : M ≃ₜ N) (he : IsSMulChartedMap G X e) :
    (he.toStructomorph e).toHomeomorph = e := (rfl)

/-- Characterization of `(G, X)`-structomorphisms among homeomorphisms. -/
theorem isSMulChartedMap_homeomorph_iff [HasGroupoid M (smulGroupoid G X)]
    [HasGroupoid N (smulGroupoid G X)] {e : M ≃ₜ N} :
    IsSMulChartedMap G X e ↔
      ∀ c ∈ atlas X M, ∀ c' ∈ atlas X N,
        c.symm ≫ₕ e.toOpenPartialHomeomorph ≫ₕ c' ∈ smulGroupoid G X :=
  ⟨fun he c hc c' hc' ↦ (he.toStructomorph e).mem_groupoid c c' hc hc',
    fun h ↦ Structomorph.isSMulChartedMap ⟨e, fun c c' hc hc' ↦ h c hc c' hc'⟩⟩

/-- **Every `(G, X)`-map is a local homeomorphism** when `G` is a group acting continuously on `X`:
around each `p : M`, `f` agrees on an open neighborhood with `chartAt X p ≫ₕ (Homeomorph.smul
g).toOpenPartialHomeomorph ≫ₕ (chartAt X (f p)).symm`. -/
theorem IsSMulChartedMap.isLocalHomeomorph {f : M → N} (hf : IsSMulChartedMap G X f) :
    IsLocalHomeomorph f := IsLocalHomeomorph.mk f fun p ↦ by
  obtain ⟨hcont, g, hg⟩ := hf p
  set φ := chartAt X p; set ψ := chartAt X (f p)
  set e := φ ≫ₕ (Homeomorph.smul g).toOpenPartialHomeomorph ≫ₕ ψ.symm
  have hp_src : p ∈ e.source := by
    have hgp : g • φ p = ψ (f p) := by
      simpa [φ, ψ, (chartAt X p).left_inv (mem_chart_source X p)] using hg.eq_of_nhds.symm
    simp [e, φ, ψ, mem_chart_source, hgp]
  have hfe : f =ᶠ[𝓝 p] e := by
    filter_upwards [(φ.continuousAt (mem_chart_source X p)).eventually hg,
      hcont.preimage_mem_nhds (ψ.open_source.mem_nhds (mem_chart_source X (f p))),
      φ.eventually_left_inverse (mem_chart_source X p)] with z hz1 hz2 hz3
    have hgz : ψ (f z) = g • φ z := by simpa [φ, ψ, hz3] using hz1
    calc f z = ψ.symm (ψ (f z)) := (ψ.left_inv hz2).symm
      _ = e z := by rw [hgz]; rfl
  obtain ⟨U, hU_eq, hU_open, hpU⟩ := eventually_nhds_iff.mp hfe
  refine ⟨e.restr U, ⟨hp_src, by rwa [interior_eq_iff_isOpen.mpr hU_open]⟩, fun z hz ↦ ?_⟩
  rw [OpenPartialHomeomorph.restr_source, interior_eq_iff_isOpen.mpr hU_open] at hz
  rw [OpenPartialHomeomorph.restr_apply]; exact hU_eq z hz.2

/-- Every `(G, X)`-map is an open map. -/
theorem IsSMulChartedMap.isOpenMap {f : M → N} (hf : IsSMulChartedMap G X f) : IsOpenMap f :=
  hf.isLocalHomeomorph.isOpenMap
end GroupAPI

/-! ### Analytic Continuation, Developing-Map Uniqueness, and Holonomy -/

section AnalyticContinuation
variable {G X : Type*} [Monoid G] [TopologicalSpace X] [MulAction G X] [IsAnalyticalSMul G X]
/-- **Analytic Continuation / Identity Theorem for `(G, X)`-Maps**: if `G` acts analytically on `X`,
`M` is preconnected, and `N` is Hausdorff, then any two `(G, X)`-maps `f₁ f₂ : M → N` agreeing in a
neighborhood of a single point `p₀ : M` are equal everywhere on `M`. -/
theorem IsSMulChartedMap.eq_of_eventuallyEq {M N : Type*} [TopologicalSpace M] [ChartedSpace X M]
    [PreconnectedSpace M] [TopologicalSpace N] [ChartedSpace X N] [T2Space N] {f₁ f₂ : M → N}
    (hf₁ : IsSMulChartedMap G X f₁) (hf₂ : IsSMulChartedMap G X f₂) {p₀ : M}
    (hp₀ : f₁ =ᶠ[𝓝 p₀] f₂) : f₁ = f₂ := by
  let S : Set M := {p | f₁ =ᶠ[𝓝 p] f₂}
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun _ hp ↦ eventually_eventuallyEq_nhds.mpr hp
  have hS_closed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]; intro p hp_cl
    have h_eq_sub : S ⊆ {q | f₁ q = f₂ q} := fun _ (hq : f₁ =ᶠ[𝓝 _] f₂) ↦ hq.eq_of_nhds
    have hfp_eq : f₁ p = f₂ p :=
      (isClosed_eq hf₁.continuous hf₂.continuous).closure_subset_iff.mpr h_eq_sub hp_cl
    set φ := chartAt X p; set ψ := chartAt X (f₁ p)
    obtain ⟨_, g₁, hg₁⟩ := hf₁ p; obtain ⟨_, g₂, hg₂⟩ := hf₂ p
    have hg₂' : ψ ∘ f₂ ∘ φ.symm =ᶠ[𝓝 (φ p)] (g₂ • ·) := by simpa only [ψ, hfp_eq] using hg₂
    have h_nhds : ∀ᶠ z in 𝓝 p, z ∈ φ.source ∧ f₁ z ∈ ψ.source ∧ f₂ z ∈ ψ.source ∧
        ψ (f₁ z) = g₁ • φ z ∧ ψ (f₂ z) = g₂ • φ z := by
      have hfp₂_mem : f₂ p ∈ ψ.source := by rw [← hfp_eq]; exact mem_chart_source X (f₁ p)
      filter_upwards [φ.open_source.mem_nhds (mem_chart_source X p),
        hf₁.continuous.continuousAt.preimage_mem_nhds
          (ψ.open_source.mem_nhds (mem_chart_source X (f₁ p))),
        hf₂.continuous.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds hfp₂_mem),
        (φ.continuousAt (mem_chart_source X p)).eventually hg₁,
        (φ.continuousAt (mem_chart_source X p)).eventually hg₂']
        with z hzφ hzψ₁ hzψ₂ hz₁ hz₂
      exact ⟨hzφ, hzψ₁, hzψ₂, by simpa [φ, ψ, φ.left_inv hzφ] using hz₁,
        by simpa [φ, ψ, φ.left_inv hzφ] using hz₂⟩
    obtain ⟨O, hO_prop, hO_open, hpO⟩ := eventually_nhds_iff.mp h_nhds
    obtain ⟨q, hqO, hqS⟩ := mem_closure_iff.mp hp_cl O hO_open hpO
    obtain ⟨O', hO'_eq, hO'_open, hqO'⟩ := eventually_nhds_iff.mp hqS
    have hφW_open : IsOpen (φ '' (O ∩ O')) :=
      φ.isOpen_image_of_subset_source (hO_open.inter hO'_open) fun z hz ↦ (hO_prop z hz.1).1
    have hg_eq : g₁ = g₂ := IsAnalyticalSMul.eq_of_eqOn_isOpen hφW_open ⟨φ q, q, ⟨hqO, hqO'⟩, rfl⟩
      fun _ ⟨z, hzW, hφz⟩ ↦ by
        subst hφz; have hzO := hO_prop z hzW.1; have hfz : f₁ z = f₂ z := hO'_eq z hzW.2
        dsimp only; rw [← hzO.2.2.2.1, ← hzO.2.2.2.2, hfz]
    exact eventually_nhds_iff.mpr ⟨O, fun z hz ↦ ψ.injOn (hO_prop z hz).2.1 (hO_prop z hz).2.2.1
      (by rw [(hO_prop z hz).2.2.2.1, (hO_prop z hz).2.2.2.2, hg_eq]), hO_open, hpO⟩
  have hS_univ : S = univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨p₀, hp₀⟩
  funext p
  have hpS : f₁ =ᶠ[𝓝 p] f₂ := by have : p ∈ S := hS_univ ▸ mem_univ p; exact this
  exact hpS.eq_of_nhds

/-- Open-set version of analytic continuation: two `(G, X)`-maps from a preconnected space `M` into
a Hausdorff space `N` agreeing on a nonempty open subset of `M` are equal everywhere. -/
theorem IsSMulChartedMap.eq_of_eqOn_isOpen {M N : Type*} [TopologicalSpace M] [ChartedSpace X M]
    [PreconnectedSpace M] [TopologicalSpace N] [ChartedSpace X N] [T2Space N] {f₁ f₂ : M → N}
    (hf₁ : IsSMulChartedMap G X f₁) (hf₂ : IsSMulChartedMap G X f₂) {U : Set M}
    (hU : IsOpen U) (hne : U.Nonempty) (heq : Set.EqOn f₁ f₂ U) : f₁ = f₂ :=
  let ⟨_, hp₀⟩ := hne
  hf₁.eq_of_eventuallyEq hf₂ (Filter.eventuallyEq_of_mem (hU.mem_nhds hp₀) heq)
end AnalyticContinuation

section DevelopingAndHolonomy
variable {G X : Type*} [Group G] [TopologicalSpace X] [T2Space X] [MulAction G X]
  [ContinuousConstSMul G X] [IsAnalyticalSMul G X]
  {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [Nonempty M] [PreconnectedSpace M]
/-- **Developing-Map Uniqueness up to `G`**: on a nonempty preconnected `X`-charted space `M` into a
Hausdorff model space `X` with an analytical `G`-action, any two `(G, X)`-maps `D₁ D₂ : M → X`
differ by left multiplication by a unique element `g : G`. -/
theorem existsUnique_smul_comp_of_isSMulChartedMap
    {D₁ D₂ : M → X} (hD₁ : IsSMulChartedMap G X D₁) (hD₂ : IsSMulChartedMap G X D₂) :
    ∃! g : G, ∀ p : M, D₂ p = g • D₁ p := by
  obtain ⟨p₀⟩ := ‹Nonempty M›
  obtain ⟨g₁, hg₁⟩ := isSMulChartedMapAt_model_iff.mp (hD₁ p₀)
  obtain ⟨g₂, hg₂⟩ := isSMulChartedMapAt_model_iff.mp (hD₂ p₀)
  let g₀ : G := g₂ * g₁⁻¹
  have h_ev : D₂ =ᶠ[𝓝 p₀] fun p ↦ g₀ • D₁ p := by
    filter_upwards [hg₁, hg₂] with z hz₁ hz₂
    rw [hz₂, hz₁, ← mul_smul, inv_mul_cancel_right g₂ g₁]
  have h_eq : D₂ = fun p ↦ g₀ • D₁ p := hD₂.eq_of_eventuallyEq (hD₁.const_smul g₀) h_ev
  refine ⟨g₀, congrFun h_eq, fun g hg ↦ ?_⟩
  have h_prod : ((g * g₁) • · : X → X) =ᶠ[𝓝 (chartAt X p₀ p₀)] ((g₀ * g₁) • ·) := by
    filter_upwards [((chartAt X p₀).tendsto_symm (mem_chart_source X p₀)).eventually hg₁,
      (chartAt X p₀).eventually_right_inverse' (mem_chart_source X p₀)] with x hx hxt
    have hx' : D₁ ((chartAt X p₀).symm x) = g₁ • x := by simpa [hxt] using hx
    calc (g * g₁) • x = g • D₁ ((chartAt X p₀).symm x) := by rw [mul_smul, ← hx']
      _ = D₂ ((chartAt X p₀).symm x) := (hg _).symm
      _ = g₀ • D₁ ((chartAt X p₀).symm x) := congrFun h_eq _
      _ = (g₀ * g₁) • x := by rw [hx', ← mul_smul]
  exact mul_right_cancel (eq_of_smul_eventuallyEq_nhds h_prod)

section Holonomy
variable {Γ : Type*} [Group Γ] [MulAction Γ M]
/-- **Holonomy Homomorphism of a Developing Map**: if a group `Γ` acts on a nonempty preconnected
`X`-charted space `M` by `(G, X)`-maps, then any developing map `D : M → X` into a Hausdorff model
space `X` with an analytical `G`-action induces a unique group homomorphism `developingHolonomyHom
hD hΓ : Γ →* G` making `D` `Γ`-equivariant. -/
noncomputable def developingHolonomyHom {D : M → X} (hD : IsSMulChartedMap G X D)
    (hΓ : ∀ γ : Γ, IsSMulChartedMap G X (γ • · : M → M)) : Γ →* G where
  toFun γ := (existsUnique_smul_comp_of_isSMulChartedMap hD (hD.comp (hΓ γ))).choose
  map_one' :=
    ((existsUnique_smul_comp_of_isSMulChartedMap hD (hD.comp (hΓ 1))).choose_spec.2 1
      fun p ↦ by simp).symm
  map_mul' γ₁ γ₂ := by
    have h₁ := (existsUnique_smul_comp_of_isSMulChartedMap hD (hD.comp (hΓ γ₁))).choose_spec.1
    have h₂ := (existsUnique_smul_comp_of_isSMulChartedMap hD (hD.comp (hΓ γ₂))).choose_spec.1
    refine ((existsUnique_smul_comp_of_isSMulChartedMap hD
      (hD.comp (hΓ (γ₁ * γ₂)))).choose_spec.2 _ fun p ↦ ?_).symm
    simp only [Function.comp_apply, mul_smul] at h₁ h₂ ⊢; rw [h₁ (γ₂ • p), h₂ p]

/-- Pointwise equivariance of `D (γ • p)` in terms of `developingHolonomyHom`. -/
theorem apply_smul_eq_developingHolonomyHom_smul {D : M → X} (hD : IsSMulChartedMap G X D)
    (hΓ : ∀ γ : Γ, IsSMulChartedMap G X (γ • · : M → M)) (γ : Γ) (p : M) :
    D (γ • p) = developingHolonomyHom hD hΓ γ • D p :=
  (existsUnique_smul_comp_of_isSMulChartedMap hD (hD.comp (hΓ γ))).choose_spec.1 p

/-- Uniqueness characterization of `developingHolonomyHom hD hΓ γ` by pointwise equivariance. -/
theorem developingHolonomyHom_eq_iff {D : M → X} (hD : IsSMulChartedMap G X D)
    (hΓ : ∀ γ : Γ, IsSMulChartedMap G X (γ • · : M → M)) {γ : Γ} {g : G} :
    developingHolonomyHom hD hΓ γ = g ↔ ∀ p : M, D (γ • p) = g • D p :=
  ⟨fun h p ↦ h ▸ apply_smul_eq_developingHolonomyHom_smul hD hΓ γ p,
    fun h ↦
      ((existsUnique_smul_comp_of_isSMulChartedMap hD (hD.comp (hΓ γ))).choose_spec.2 g h).symm⟩

/-- Unique homomorphism characterization of `developingHolonomyHom`: any homomorphism `ρ : Γ →* G`
for which `D` is `ρ`-equivariant equals `developingHolonomyHom hD hΓ`. -/
theorem eq_developingHolonomyHom_of_forall_smul {D : M → X} (hD : IsSMulChartedMap G X D)
    (hΓ : ∀ γ : Γ, IsSMulChartedMap G X (γ • · : M → M)) {ρ : Γ →* G}
    (hρ : ∀ (γ : Γ) (p : M), D (γ • p) = ρ γ • D p) :
    ρ = developingHolonomyHom hD hΓ :=
  MonoidHom.ext fun γ ↦ ((developingHolonomyHom_eq_iff hD hΓ).mpr (hρ γ)).symm

/-- Postcomposing a developing map `D` with left scalar multiplication by `g : G` conjugates
`developingHolonomyHom` by `g` (`MulAut.conj g`). -/
theorem developingHolonomyHom_const_smul {D : M → X} (hD : IsSMulChartedMap G X D)
    (hΓ : ∀ γ : Γ, IsSMulChartedMap G X (γ • · : M → M)) (g : G) :
    developingHolonomyHom (hD.const_smul g) hΓ =
      (MulAut.conj g).toMonoidHom.comp (developingHolonomyHom hD hΓ) :=
  MonoidHom.ext fun γ ↦ (developingHolonomyHom_eq_iff (hD.const_smul g) hΓ).mpr fun p ↦ by
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      apply_smul_eq_developingHolonomyHom_smul hD hΓ γ p, mul_smul, inv_smul_smul]
end Holonomy
end DevelopingAndHolonomy

section SMulChartedMapWitnesses
/-- Negative `[Nontrivial]` witness for `IsSMulChartedMapAt`: the constant zero map `ℝ → ℝ` is not
a `(ℝ ≃ᴬ[ℝ] ℝ, ℝ)`-map at `0`, since continuous affine automorphisms of `ℝ` are injective whereas
the constant map collapses every neighborhood of `0` to `{0}`. -/
theorem not_isSMulChartedMapAt_const_zero_real :
    ¬ IsSMulChartedMapAt (ℝ ≃ᴬ[ℝ] ℝ) ℝ (fun _ : ℝ ↦ (0 : ℝ)) 0 := by
  intro h
  obtain ⟨g, hg⟩ := isSMulChartedMapAt_model_iff.mp h
  obtain ⟨U, hU_eq, hU_open, h0U⟩ := eventually_nhds_iff.mp hg
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  have hr2 : r / 2 ∈ U := hball <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have h0 : g (0 : ℝ) = 0 := (hU_eq 0 h0U).symm
  have hr2_eq : g (r / 2) = 0 := (hU_eq (r / 2) hr2).symm
  have hzero : (r / 2 : ℝ) = 0 := g.injective (hr2_eq.trans h0.symm)
  linarith

/-- Negative `[Nontrivial]` witness for `IsSMulChartedMap`: the constant zero map `ℝ → ℝ` is not a
`(ℝ ≃ᴬ[ℝ] ℝ, ℝ)`-map. -/
theorem not_isSMulChartedMap_const_zero_real :
    ¬ IsSMulChartedMap (ℝ ≃ᴬ[ℝ] ℝ) ℝ (fun _ : ℝ ↦ (0 : ℝ)) :=
  fun h ↦ not_isSMulChartedMapAt_const_zero_real (h 0)
end SMulChartedMapWitnesses
end SMulChartedMap
end TauCeti
