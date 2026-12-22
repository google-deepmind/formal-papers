module

public import PaperLib.Algebra.AffineMonoid.Normal.GroupAlgebra
public import PaperLib.Algebra.AffineMonoid.Normal.HochsterGilmer
public import PaperLib.Analysis.SeveralComplexVariables.ToroidalCompactification.TubeUniformization
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.Algebra.Module.Torsion.Hom
public import TauCeti.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.Geometry.Toric.Algebraic.Fan.DenseTorus
public import TauCeti.Geometry.Toric.Algebraic.Fan.Over

import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Finiteness
import TauCeti.Geometry.Toric.Algebraic.Examples.AffineRay

/-!
# Normality, Separatedness, and Smoothness of Toric Fan Schemes

Normality, integrality, finite-type presentation, separatedness, and smoothness of affine toric
charts and finite toric fan schemes associated with integral lattices, rational cones, and fans:

1. **Dual semigroup saturation, lineality units, and group generation**: `conePerpSubgroup`,
   saturation and `IsNormalAddMonoid` / `IsNormalMonoid` instances, unit characterization and
   `dualSemigroupAddUnitsEquiv`, `IsToricCone.closure_dualSemigroup_eq_top`, and
   `grothendieckDualSemigroupEquiv`.
2. **Affine toric normality, integrality, and finite type**: `IsDomain` and `IsIntegrallyClosed` on
   monoid coordinate algebras and `affineCoordinateRing`, `IsIntegral` and `IsNormalScheme` on
   `affineToricScheme hi σ`, and `Algebra.FiniteType`, `IsNoetherianRing`, and `LocallyOfFiniteType`
   for lattice-rational cones.
3. **Global fan schemes**: `IsNormalScheme`, `CompactSpace`, `QuasiCompact`, `LocallyOfFiniteType`,
   `IrreducibleSpace`, `IsIntegral`, `DenseRange` of `Fan.denseTorusι`, surjectivity of
   `Fan.overlapCoordinateRingMul`, closed-immersion overlap comparison, and `IsSeparated`.
4. **Regular smoothness vs. singular rational cones**: `Algebra.Smooth` and
   `AlgebraicGeometry.Smooth` for regular cones and regular finite fans, contrasted on `ℤ² ⊆ ℝ²`
   between `positiveQuadrantCone` and `singularQuadricCone`.

## Main declarations

- `TauCeti.Toric.conePerpSubgroup`, `TauCeti.Toric.dualSemigroupAddUnitsEquiv`,
  `TauCeti.Toric.grothendieckDualSemigroupEquiv`, `TauCeti.Toric.nsmulSaturation_dualSemigroup`,
  `TauCeti.Toric.instIsNormalAddMonoidDualSemigroup`,
  `TauCeti.Toric.instIsNormalMonoidMultiplicativeDualSemigroup`,
  `TauCeti.Toric.IsToricCone.closure_dualSemigroup_eq_top`
- `TauCeti.Toric.instIsDomainAffineCoordinateRing`,
  `TauCeti.Toric.instIsIntegrallyClosedAffineCoordinateRing`,
  `TauCeti.Toric.instIsIntegralAffineToricScheme`,
  `TauCeti.Toric.instIsNormalSchemeAffineToricScheme`,
  `TauCeti.Toric.IsLatticeRational.locallyOfFiniteType_specMap_algebraMap`
- `TauCeti.Toric.Fan.instIsNormalSchemeAlgebraicRealization`,
  `TauCeti.Toric.Fan.instQuasiCompactAlgebraicRealizationStructureMap`,
  `TauCeti.Toric.Fan.instLocallyOfFiniteTypeAlgebraicRealizationStructureMap`,
  `TauCeti.Toric.Fan.irreducibleSpace_algebraicRealization`,
  `TauCeti.Toric.Fan.isIntegral_algebraicRealization`,
  `TauCeti.Toric.Fan.denseRange_denseTorusι`, `TauCeti.Toric.Fan.overlapCoordinateRingMul`,
  `TauCeti.Toric.Fan.overlapCoordinateRingMul_surjective`,
  `TauCeti.Toric.Fan.isClosedImmersion_mapDesc_affineToricChartι`,
  `TauCeti.Toric.Fan.instIsSeparatedAlgebraicRealizationStructureMap`,
  `TauCeti.Toric.Fan.instIsSeparatedSchemeAlgebraicRealization`
- `TauCeti.Toric.IsRegularCone.smooth_affineCoordinateRing`,
  `TauCeti.Toric.IsRegularCone.smooth_specMap_algebraMap`,
  `TauCeti.Toric.Fan.IsRegular.smooth_algebraicRealizationStructureMap`,
  `TauCeti.Toric.isRegularCone_positiveQuadrantCone`,
  `TauCeti.Toric.smooth_affineCoordinateRing_positiveQuadrantCone`,
  `TauCeti.Toric.singularQuadricCone`, `TauCeti.Toric.isToricCone_singularQuadricCone`,
  `TauCeti.Toric.isSimplicial_singularQuadricCone`,
  `TauCeti.Toric.not_isRegularCone_singularQuadricCone`,
  `TauCeti.Toric.closure_singularQuadricDualGen_eq_top`

## References

* Ekaterina Nistiuk (Presnova), Yulia Zaitseva, *Root monoids and active algebraic groups*,
  arXiv:2510.16638 (2025) (source licensed under CC BY 4.0).
-/

public section

open Algebra AlgebraicGeometry CategoryTheory Limits Multiplicative
open scoped TensorProduct
open TauCeti.AlgebraicGeometry

namespace TauCeti.Toric

open PaperLib.Toric

/-! ### Orthogonal Character Subgroups, Saturation, Units, and Group Generation -/

section DualSemigroupStructure

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The orthogonal character subgroup `σ^⊥ ∩ M` of characters `m : N →+ ℤ` whose real-linear
extension vanishes identically on the pointed cone `σ`. -/
noncomputable def conePerpSubgroup (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    AddSubgroup (N →+ ℤ) where
  carrier := {m : N →+ ℤ | ∀ x ∈ σ, hi.realCharacter m x = 0}
  zero_mem' _ _ := by simp
  add_mem' {m₁ m₂} hm₁ hm₂ x hx := by
    rw [map_add, LinearMap.add_apply, hm₁ x hx, hm₂ x hx, add_zero]
  neg_mem' {m} hm x hx := by rw [map_neg, LinearMap.neg_apply, hm x hx, neg_zero]

/-- Definitional unfolding of `TauCeti.Toric.conePerpSubgroup`. -/
theorem conePerpSubgroup_def (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    conePerpSubgroup hi σ =
      { carrier := {m : N →+ ℤ | ∀ x ∈ σ, hi.realCharacter m x = 0}
        zero_mem' := fun _ _ ↦ by simp
        add_mem' := fun {m₁ m₂} hm₁ hm₂ x hx ↦ by
          rw [map_add, LinearMap.add_apply, hm₁ x hx, hm₂ x hx, add_zero]
        neg_mem' := fun {m} hm x hx ↦ by
          rw [map_neg, LinearMap.neg_apply, hm x hx, neg_zero] } := (rfl)

/-- Membership in `conePerpSubgroup hi σ` holds iff `hi.realCharacter m` vanishes on `σ`. -/
@[grind =]
theorem mem_conePerpSubgroup_iff {hi : IsIntegralLattice i} {σ : PointedCone ℝ V} {m : N →+ ℤ} :
    m ∈ conePerpSubgroup hi σ ↔ ∀ x ∈ σ, hi.realCharacter m x = 0 := Iff.rfl

/-- Every character vanishes at `0`, so the orthogonal subgroup of `⊥` is `⊤`. -/
@[simp]
theorem conePerpSubgroup_bot (hi : IsIntegralLattice i) :
    conePerpSubgroup hi (⊥ : PointedCone ℝ V) = ⊤ := by
  ext m; simp [mem_conePerpSubgroup_iff]

/-- Only the zero character vanishes on all of `V`, so the orthogonal subgroup of `⊤` is `⊥`. -/
@[simp]
theorem conePerpSubgroup_top (hi : IsIntegralLattice i) :
    conePerpSubgroup hi (⊤ : PointedCone ℝ V) = ⊥ := by
  ext m; rw [mem_conePerpSubgroup_iff, AddSubgroup.mem_bot]
  refine ⟨fun hm ↦ hi.realCharacter_injective ?_, fun hm x _ ↦ by simp [hm]⟩
  ext x; simpa using hm x trivial

/-- The orthogonal subgroup of `σ ⊔ τ` is the intersection of the orthogonal subgroups of `σ` and
`τ`. -/
@[simp]
theorem conePerpSubgroup_sup (hi : IsIntegralLattice i) (σ τ : PointedCone ℝ V) :
    conePerpSubgroup hi (σ ⊔ τ) = conePerpSubgroup hi σ ⊓ conePerpSubgroup hi τ := by
  ext m; simp only [AddSubgroup.mem_inf, mem_conePerpSubgroup_iff]
  refine ⟨fun hm ↦ ⟨fun x hx ↦ hm x (Submodule.mem_sup_left hx),
    fun x hx ↦ hm x (Submodule.mem_sup_right hx)⟩, fun ⟨hσ, hτ⟩ x hx ↦ ?_⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add, hσ y hy, hτ z hz, add_zero]

/-- Enlarging a pointed cone shrinks its orthogonal character subgroup. -/
@[gcongr]
theorem conePerpSubgroup_anti (hi : IsIntegralLattice i) {σ τ : PointedCone ℝ V} (h : σ ≤ τ) :
    conePerpSubgroup hi τ ≤ conePerpSubgroup hi σ := fun _ hm x hx ↦ hm x (h hx)

/-- If `σ` spans `V` over `ℝ`, its orthogonal character subgroup is trivial. -/
theorem conePerpSubgroup_eq_bot_of_span_eq_top (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hspan : Submodule.span ℝ (σ : Set V) = ⊤) : conePerpSubgroup hi σ = ⊥ := by
  rw [_root_.eq_bot_iff]; intro m hm; rw [AddSubgroup.mem_bot]
  apply hi.realCharacter_injective; rw [map_zero]
  have hker : Submodule.span ℝ (σ : Set V) ≤ LinearMap.ker (hi.realCharacter m) :=
    Submodule.span_le.mpr fun x hx ↦ hm x hx
  rw [hspan, top_le_iff] at hker; exact LinearMap.ker_eq_top.mp hker

/-- Every character in `conePerpSubgroup hi σ` belongs to `dualSemigroup hi σ`. -/
theorem conePerpSubgroup_le_dualSemigroup (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    (conePerpSubgroup hi σ).toAddSubmonoid ≤ dualSemigroup hi σ :=
  fun m hm ↦ (mem_dualSemigroup hi m).mpr fun x hx ↦ (hm x hx).ge

/-- For any pointed cone `σ`, `dualSemigroup hi σ` is torsion-free (`HasUniqueDiv`). -/
instance instHasUniqueDivDualSemigroup (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    HasUniqueDiv (dualSemigroup hi σ) :=
  Function.Injective.hasUniqueDiv (dualSemigroup hi σ).subtype
    (dualSemigroup hi σ).subtype_injective

/-- **Saturation of the dual semigroup**: if `0 < k` and `k • m ∈ dualSemigroup hi σ`, then
`m ∈ dualSemigroup hi σ`. -/
theorem mem_dualSemigroup_of_nsmul_mem (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    {m : N →+ ℤ} {k : ℕ} (hk : 0 < k) (hkm : k • m ∈ dualSemigroup hi σ) :
    m ∈ dualSemigroup hi σ :=
  (nsmulSaturated_dualSemigroup hi σ hkm).resolve_left hk.ne'

/-- `dualSemigroup hi σ` is `NSMulSaturated` inside `N →+ ℤ`. -/
theorem nsmulSaturated_dualSemigroup_normal_separated (hi : IsIntegralLattice i)
    (σ : PointedCone ℝ V) :
    (dualSemigroup hi σ).NSMulSaturated :=
  nsmulSaturated_dualSemigroup hi σ

/-- Saturating `dualSemigroup hi σ` by positive natural multiples in `N →+ ℤ` is a no-op. -/
theorem nsmulSaturation_dualSemigroup (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    (dualSemigroup hi σ).nsmulSaturation = dualSemigroup hi σ :=
  AddSubmonoid.nsmulSaturation_eq_self (nsmulSaturated_dualSemigroup hi σ)

/-- Every dual semigroup `dualSemigroup hi σ` is a normal additive commutative monoid. -/
instance instIsNormalAddMonoidDualSemigroup (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    IsNormalAddMonoid (dualSemigroup hi σ) := by
  rw [AddSubmonoid.isNormalAddMonoid_iff, nsmulSaturation_dualSemigroup, inf_eq_left]
  exact fun _ hm ↦ AddSubgroup.subset_closure hm

/-- `Multiplicative (dualSemigroup hi σ)` is a normal commutative monoid. -/
instance instIsNormalMonoidMultiplicativeDualSemigroup (hi : IsIntegralLattice i)
    (σ : PointedCone ℝ V) : IsNormalMonoid (Multiplicative (dualSemigroup hi σ)) :=
  (isNormalMonoid_multiplicative_iff (M := dualSemigroup hi σ)).mpr inferInstance

/-- For a lattice-rational cone `σ`, `dualSemigroup hi σ` is an affine additive monoid. -/
theorem IsLatticeRational.isAffineAddMonoid_dualSemigroup {σ : PointedCone ℝ V}
    (hσ : IsLatticeRational i σ) (hi : IsIntegralLattice i) :
    IsAffineAddMonoid (dualSemigroup hi σ) :=
  let _ := hσ.fg_dualSemigroup hi
  (isAffineAddMonoid_iff _).mpr ⟨inferInstance, inferInstance, inferInstance⟩

/-- An element `m : dualSemigroup hi σ` is an additive unit iff `-m.1 ∈ dualSemigroup hi σ`. -/
theorem isAddUnit_dualSemigroup_iff (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (m : dualSemigroup hi σ) : IsAddUnit m ↔ -(m : N →+ ℤ) ∈ dualSemigroup hi σ := by
  refine ⟨fun ⟨u, hm⟩ ↦ ?_, fun hneg ↦ ⟨⟨m, ⟨-(m : N →+ ℤ), hneg⟩,
    Subtype.ext (add_neg_cancel _), Subtype.ext (neg_add_cancel _)⟩, rfl⟩⟩
  subst hm
  exact (eq_neg_iff_add_eq_zero.mpr (congrArg Subtype.val u.neg_val)).symm ▸ u.neg.property

/-- An element `m : dualSemigroup hi σ` is an additive unit iff `m.1 ∈ conePerpSubgroup hi σ`. -/
@[simp, grind =]
theorem isAddUnit_dualSemigroup_iff_mem_conePerpSubgroup (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (m : dualSemigroup hi σ) :
    IsAddUnit m ↔ (m : N →+ ℤ) ∈ conePerpSubgroup hi σ := by
  rw [isAddUnit_dualSemigroup_iff, mem_dualSemigroup, mem_conePerpSubgroup_iff]
  refine ⟨fun hneg x hx ↦ ?_, fun h0 x hx ↦ by rw [map_neg, LinearMap.neg_apply, h0 x hx, neg_zero]⟩
  have h₁ := (mem_dualSemigroup hi (m : N →+ ℤ)).mp m.property hx
  have h₂ := hneg hx; rw [map_neg, LinearMap.neg_apply, neg_nonneg] at h₂
  exact le_antisymm h₂ h₁

/-- Canonical additive isomorphism between `AddUnits (dualSemigroup hi σ)` and
`conePerpSubgroup hi σ`. -/
noncomputable def dualSemigroupAddUnitsEquiv (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    AddUnits (dualSemigroup hi σ) ≃+ conePerpSubgroup hi σ where
  toFun u := ⟨u.val.val, (isAddUnit_dualSemigroup_iff_mem_conePerpSubgroup hi u.val).mp u.isAddUnit⟩
  invFun m :=
    ⟨⟨m.val, conePerpSubgroup_le_dualSemigroup hi σ m.property⟩,
      ⟨-m.val, conePerpSubgroup_le_dualSemigroup hi σ ((conePerpSubgroup hi σ).neg_mem m.property)⟩,
      Subtype.ext (add_neg_cancel m.val), Subtype.ext (neg_add_cancel m.val)⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl

/-- Underlying character of `dualSemigroupAddUnitsEquiv hi σ u`. -/
@[simp, grind =]
theorem coe_dualSemigroupAddUnitsEquiv_apply (hi : IsIntegralLattice i) (σ : PointedCone ℝ V)
    (u : AddUnits (dualSemigroup hi σ)) :
    (dualSemigroupAddUnitsEquiv hi σ u : N →+ ℤ) = (u.val : N →+ ℤ) := (rfl)

/-- Underlying character of `(dualSemigroupAddUnitsEquiv hi σ).symm m`. -/
@[simp, grind =]
theorem coe_dualSemigroupAddUnitsEquiv_symm_apply (hi : IsIntegralLattice i) (σ : PointedCone ℝ V)
    (m : conePerpSubgroup hi σ) :
    (((dualSemigroupAddUnitsEquiv hi σ).symm m).val : N →+ ℤ) = (m : N →+ ℤ) := (rfl)

/-- When `σ` spans `V` over `ℝ`, the additive unit group of `dualSemigroup hi σ` is trivial. -/
theorem subsingleton_addUnits_dualSemigroup_of_span_eq_top (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hspan : Submodule.span ℝ (σ : Set V) = ⊤) :
    Subsingleton (AddUnits (dualSemigroup hi σ)) := by
  have hbot := conePerpSubgroup_eq_bot_of_span_eq_top hi hspan
  have : Subsingleton (conePerpSubgroup hi σ) :=
    ⟨fun a b ↦ Subtype.ext <|
      (AddSubgroup.mem_bot.mp (hbot ▸ a.property)).trans (AddSubgroup.mem_bot.mp
          (hbot ▸ b.property)).symm⟩
  exact (dualSemigroupAddUnitsEquiv hi σ).injective.subsingleton

/-- **Group generation of dual semigroups**: for any toric cone `σ`, every character `m : N →+ ℤ`
is a difference `m₁ - m₂` of two characters `m₁, m₂ ∈ dualSemigroup hi σ`. -/
theorem IsToricCone.exists_mem_dualSemigroup_sub_eq {σ : PointedCone ℝ V} (hσ : IsToricCone i σ)
    (hi : IsIntegralLattice i) (m : N →+ ℤ) :
    ∃ m₁ ∈ dualSemigroup hi σ, ∃ m₂ ∈ dualSemigroup hi σ, m = m₁ - m₂ := by
  obtain ⟨m₀, hm₀, hker⟩ :=
    hσ.rational.exists_mem_dualSemigroup_inf_ker_eq hi hσ.salient.bot_isFaceOf
  have hm_bot : m ∈ dualSemigroup hi
      (σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter m₀))) := by
    rw [hker, dualSemigroup_bot]; trivial
  obtain ⟨r, hr⟩ := exists_add_nsmul_mem_dualSemigroup hi hσ.fg hm₀ hm_bot
  exact ⟨m + r • m₀, hr, r • m₀, nsmul_mem hm₀ r, (add_sub_cancel_right m (r • m₀)).symm⟩

/-- For any toric cone `σ`, `AddSubgroup.closure (dualSemigroup hi σ : Set (N →+ ℤ)) = ⊤`. -/
theorem IsToricCone.closure_dualSemigroup_eq_top {σ : PointedCone ℝ V} (hσ : IsToricCone i σ)
    (hi : IsIntegralLattice i) :
    AddSubgroup.closure (dualSemigroup hi σ : Set (N →+ ℤ)) = ⊤ := by
  rw [_root_.eq_top_iff]; intro m _
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := hσ.exists_mem_dualSemigroup_sub_eq hi m
  exact sub_mem (AddSubgroup.subset_closure hm₁) (AddSubgroup.subset_closure hm₂)

private lemma lift_subtype_dualSemigroup_of (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (s : dualSemigroup hi σ) :
    GrothendieckAddGroup.lift (dualSemigroup hi σ).subtype (GrothendieckAddGroup.of s) =
      (s : N →+ ℤ) :=
  DFunLike.congr_fun ((GrothendieckAddGroup.lift_symm_apply _).symm.trans
    (GrothendieckAddGroup.lift.symm_apply_apply (dualSemigroup hi σ).subtype)) s

/-- For a toric cone `σ`, `GrothendieckAddGroup (dualSemigroup hi σ) ≃+ (N →+ ℤ)`. -/
noncomputable def grothendieckDualSemigroupEquiv (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : IsToricCone i σ) :
    GrothendieckAddGroup (dualSemigroup hi σ) ≃+ (N →+ ℤ) :=
  AddEquiv.ofBijective (GrothendieckAddGroup.lift (dualSemigroup hi σ).subtype)
    ⟨by
      rw [injective_iff_map_eq_zero]; intro x hx
      obtain ⟨a, b, rfl⟩ := GrothendieckAddGroup.exists_eq_of_sub_of x
      rw [map_sub, lift_subtype_dualSemigroup_of, lift_subtype_dualSemigroup_of, sub_eq_zero] at hx
      rw [Subtype.ext hx, sub_self],
     fun m ↦ by
      obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := hσ.exists_mem_dualSemigroup_sub_eq hi m
      refine ⟨GrothendieckAddGroup.of ⟨m₁, hm₁⟩ - GrothendieckAddGroup.of ⟨m₂, hm₂⟩, ?_⟩
      rw [map_sub, lift_subtype_dualSemigroup_of, lift_subtype_dualSemigroup_of]⟩

/-- Evaluation of `grothendieckDualSemigroupEquiv hi hσ` on a generator `of m`. -/
@[grind =]
theorem grothendieckDualSemigroupEquiv_of (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : IsToricCone i σ) (m : dualSemigroup hi σ) :
    grothendieckDualSemigroupEquiv hi hσ (GrothendieckAddGroup.of m) = (m : N →+ ℤ) :=
  lift_subtype_dualSemigroup_of hi m

/-- Inverse of `grothendieckDualSemigroupEquiv hi hσ` on a character in `dualSemigroup hi σ`. -/
@[simp, grind =]
theorem grothendieckDualSemigroupEquiv_symm_coe (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : IsToricCone i σ) (m : dualSemigroup hi σ) :
    (grothendieckDualSemigroupEquiv hi hσ).symm (m : N →+ ℤ) = GrothendieckAddGroup.of m :=
  (grothendieckDualSemigroupEquiv hi hσ).injective <| by
    rw [AddEquiv.apply_symm_apply, grothendieckDualSemigroupEquiv_of]

end DualSemigroupStructure

/-! ### Normality, Integrality, and Finite-Type Structure of Affine Toric Schemes -/

section AffineNormalFiniteType

section RingLevel

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Over any integral domain `R`, `AddMonoidAlgebra R (dualSemigroup hi σ)` is a domain. -/
instance instIsDomainAddMonoidAlgebraDualSemigroup {R : Type*} [CommRing R] [IsDomain R]
    (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    IsDomain (AddMonoidAlgebra R (dualSemigroup hi σ)) :=
  AddMonoidAlgebra.isDomain_of_hasUniqueDiv R (dualSemigroup hi σ)

/-- Over any integral domain `R`, `MonoidAlgebra R (Multiplicative (dualSemigroup hi σ))` is a
domain. -/
instance instIsDomainMonoidAlgebraDualSemigroup {R : Type*} [CommRing R] [IsDomain R]
    (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    IsDomain (MonoidAlgebra R (Multiplicative (dualSemigroup hi σ))) :=
  MonoidAlgebra.isDomain_of_hasUniqueRoots R (Multiplicative (dualSemigroup hi σ))

/-- Over an integrally closed domain `R`, `AddMonoidAlgebra R (dualSemigroup hi σ)` is integrally
closed. -/
instance instIsIntegrallyClosedAddMonoidAlgebraDualSemigroup {R : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    IsIntegrallyClosed (AddMonoidAlgebra R (dualSemigroup hi σ)) := inferInstance

/-- Over an integrally closed domain `R`, `MonoidAlgebra R (Multiplicative (dualSemigroup hi σ))`
is integrally closed. -/
instance instIsIntegrallyClosedMonoidAlgebraDualSemigroup {R : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    IsIntegrallyClosed (MonoidAlgebra R (Multiplicative (dualSemigroup hi σ))) := inferInstance

/-- The complex coordinate ring `affineCoordinateRing hi σ` is an integral domain. -/
instance instIsDomainAffineCoordinateRing (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    IsDomain (affineCoordinateRing hi σ) :=
  inferInstanceAs (IsDomain (MonoidAlgebra ℂ (Multiplicative (dualSemigroup hi σ))))

/-- The complex coordinate ring `affineCoordinateRing hi σ` is integrally closed. -/
instance instIsIntegrallyClosedAffineCoordinateRing (hi : IsIntegralLattice i)
    (σ : PointedCone ℝ V) : IsIntegrallyClosed (affineCoordinateRing hi σ) :=
  inferInstanceAs (IsIntegrallyClosed (MonoidAlgebra ℂ (Multiplicative (dualSemigroup hi σ))))

/-- For a lattice-rational cone `σ`, `AddMonoidAlgebra R (dualSemigroup hi σ)` is of finite type
over `R`. -/
theorem IsLatticeRational.finiteType_addMonoidAlgebra_dualSemigroup (R : Type*) [CommRing R]
    {σ : PointedCone ℝ V} (hσ : IsLatticeRational i σ) (hi : IsIntegralLattice i) :
    Algebra.FiniteType R (AddMonoidAlgebra R (dualSemigroup hi σ)) :=
  let _ := hσ.fg_dualSemigroup hi; inferInstance

/-- For a lattice-rational cone `σ`, `MonoidAlgebra R (Multiplicative (dualSemigroup hi σ))` is of
finite type over `R`. -/
theorem IsLatticeRational.finiteType_monoidAlgebra_dualSemigroup (R : Type*) [CommRing R]
    {σ : PointedCone ℝ V} (hσ : IsLatticeRational i σ) (hi : IsIntegralLattice i) :
    Algebra.FiniteType R (MonoidAlgebra R (Multiplicative (dualSemigroup hi σ))) :=
  have : Monoid.FG (Multiplicative (dualSemigroup hi σ)) :=
    AddMonoid.fg_iff_mul_fg.mp (hσ.fg_dualSemigroup hi)
  inferInstance

/-- For a lattice-rational cone `σ`, `affineCoordinateRing hi σ` is of finite type over `ℂ`. -/
theorem IsLatticeRational.finiteType_affineCoordinateRing {σ : PointedCone ℝ V}
    (hσ : IsLatticeRational i σ) (hi : IsIntegralLattice i) :
    Algebra.FiniteType ℂ (affineCoordinateRing hi σ) :=
  hσ.finiteType_monoidAlgebra_dualSemigroup ℂ hi

/-- For a lattice-rational cone `σ`, `affineCoordinateRing hi σ` is a Noetherian ring. -/
theorem IsLatticeRational.isNoetherianRing_affineCoordinateRing {σ : PointedCone ℝ V}
    (hσ : IsLatticeRational i σ) (hi : IsIntegralLattice i) :
    IsNoetherianRing (affineCoordinateRing hi σ) :=
  let _ := hσ.finiteType_affineCoordinateRing hi
  Algebra.FiniteType.isNoetherianRing ℂ (affineCoordinateRing hi σ)

end RingLevel

section AffineSchemeLevel

universe u

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Every affine toric scheme `affineToricScheme hi σ` is an integral scheme. -/
instance instIsIntegralAffineToricScheme (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    AlgebraicGeometry.IsIntegral (affineToricScheme hi σ) :=
  inferInstanceAs (AlgebraicGeometry.IsIntegral (Spec (.of (affineCoordinateRing hi σ))))

/-- Every affine toric scheme `affineToricScheme hi σ` has irreducible underlying space. -/
instance instIrreducibleSpaceAffineToricScheme (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    IrreducibleSpace (affineToricScheme hi σ) :=
  inferInstanceAs (IrreducibleSpace (Spec (.of (affineCoordinateRing hi σ))))

/-- Every affine toric scheme `affineToricScheme hi σ` is a normal scheme. -/
instance instIsNormalSchemeAffineToricScheme (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    IsNormalScheme (affineToricScheme hi σ) :=
  inferInstanceAs (IsNormalScheme (Spec (.of (affineCoordinateRing hi σ))))

end AffineSchemeLevel

section AffineOverComplex

variable {N : Type} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- For a lattice-rational cone `σ`, `affineToricScheme hi σ ⟶ Spec ℂ` is locally of finite type. -/
theorem IsLatticeRational.locallyOfFiniteType_specMap_algebraMap {σ : PointedCone ℝ V}
    (hσ : IsLatticeRational i σ) (hi : IsIntegralLattice i) :
    LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℂ (affineCoordinateRing hi σ)))) :=
  HasRingHomProperty.Spec_iff.mpr <|
    RingHom.finiteType_algebraMap.mpr (hσ.finiteType_affineCoordinateRing hi)

end AffineOverComplex

end AffineNormalFiniteType

/-! ### Global Normality, Integrality, Dense Torus, and Separatedness of Toric Fan Schemes -/

namespace Fan

section Polymorphic

universe u

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  (Φ : Fan i)

/-- The index type of `Φ.affineToricOpenCover` is finite. -/
instance instFiniteAffineToricOpenCoverI₀ : Finite Φ.affineToricOpenCover.I₀ :=
  inferInstanceAs (Finite Φ.cones)

/-- The toric scheme `Φ.algebraicRealization` of any finite fan `Φ` is a normal scheme. -/
instance instIsNormalSchemeAlgebraicRealization : IsNormalScheme Φ.algebraicRealization :=
  (isNormalScheme_iff_openCover Φ.affineToricOpenCover).mpr fun σ ↦
    inferInstanceAs (IsNormalScheme (affineToricScheme Φ.lattice σ.val))

/-- The underlying topological space of `Φ.algebraicRealization` is compact (quasi-compact). -/
instance instCompactSpaceAlgebraicRealization : CompactSpace Φ.algebraicRealization := by
  constructor
  have huniv : (Set.univ : Set Φ.algebraicRealization) =
      ⋃ σ : Φ.cones, Set.range (Φ.affineToricChartι σ) := by
    ext x; simpa using Φ.exists_affineToricChartι_apply_eq x
  rw [huniv]; exact isCompact_iUnion fun σ ↦ isCompact_range (Φ.affineToricChartι σ).continuous

/-- When `Φ` is nonempty, `Φ.algebraicRealization` is an irreducible topological space. -/
theorem irreducibleSpace_algebraicRealization (hne : Nonempty Φ.cones) :
    IrreducibleSpace Φ.algebraicRealization := by
  have : PreirreducibleSpace Φ.algebraicRealization := by
    refine PreirreducibleSpace.of_forall_nonempty_inter fun U W hU hW ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_
    obtain ⟨σ, x₀, rfl⟩ := Φ.exists_affineToricChartι_apply_eq x
    obtain ⟨τ, y₀, rfl⟩ := Φ.exists_affineToricChartι_apply_eq y
    let fσ := faceAffineToricSchemeMap Φ.lattice (Φ.isToricCone σ.property).salient.bot_isFaceOf
    let fτ := faceAffineToricSchemeMap Φ.lattice (Φ.isToricCone τ.property).salient.bot_isFaceOf
    have _ : IsOpenImmersion fσ :=
      (Φ.isToricCone σ.property).rational.isOpenImmersion_faceAffineToricSchemeMap Φ.lattice _
    have _ : IsOpenImmersion fτ :=
      (Φ.isToricCone τ.property).rational.isOpenImmersion_faceAffineToricSchemeMap Φ.lattice _
    obtain ⟨_, hpU, q, rfl⟩ := nonempty_preirreducible_inter
      (hU.preimage (Φ.affineToricChartι σ).continuous) fσ.isOpenEmbedding.isOpen_range
      ⟨x₀, hx⟩ (Set.range_nonempty fσ)
    obtain ⟨_, hp'W, q', rfl⟩ := nonempty_preirreducible_inter
      (hW.preimage (Φ.affineToricChartι τ).continuous) fτ.isOpenEmbedding.isOpen_range
      ⟨y₀, hy⟩ (Set.range_nonempty fτ)
    have hqU : Φ.denseTorusι hne q ∈ U := by
      rwa [Φ.denseTorusι_eq hne ⟨σ⟩, Φ.denseTorusι_face σ, Scheme.Hom.comp_apply]
    have hq'W : Φ.denseTorusι hne q' ∈ W := by
      rwa [Φ.denseTorusι_eq hne ⟨τ⟩, Φ.denseTorusι_face τ, Scheme.Hom.comp_apply]
    obtain ⟨z, hzU, hzW⟩ := nonempty_preirreducible_inter
      (hU.preimage (Φ.denseTorusι hne).continuous)
      (hW.preimage (Φ.denseTorusι hne).continuous) ⟨q, hqU⟩ ⟨q', hq'W⟩
    exact ⟨Φ.denseTorusι hne z, hzU, hzW⟩
  exact ⟨Nonempty.map (Φ.denseTorusι hne) inferInstance⟩

/-- Typeclass instance for `IrreducibleSpace Φ.algebraicRealization` when `[Nonempty Φ.cones]`. -/
instance instIrreducibleSpaceAlgebraicRealization [hne : Nonempty Φ.cones] :
    IrreducibleSpace Φ.algebraicRealization := Φ.irreducibleSpace_algebraicRealization hne

/-- When `Φ` is nonempty, `Φ.algebraicRealization` is an integral scheme. -/
theorem isIntegral_algebraicRealization (hne : Nonempty Φ.cones) :
    AlgebraicGeometry.IsIntegral Φ.algebraicRealization :=
  let _ := Φ.irreducibleSpace_algebraicRealization hne
  isIntegral_of_irreducibleSpace_of_isReduced Φ.algebraicRealization

/-- Typeclass instance for `AlgebraicGeometry.IsIntegral Φ.algebraicRealization` when
`[Nonempty Φ.cones]`. -/
instance instIsIntegralAlgebraicRealization [hne : Nonempty Φ.cones] :
    AlgebraicGeometry.IsIntegral Φ.algebraicRealization := Φ.isIntegral_algebraicRealization hne

/-- When `Φ` is nonempty, `Φ.denseTorusι hne` has dense range in `Φ.algebraicRealization`. -/
theorem denseRange_denseTorusι (hne : Nonempty Φ.cones) : DenseRange (Φ.denseTorusι hne) :=
  let _ := Φ.irreducibleSpace_algebraicRealization hne
  (Φ.denseTorusι hne).isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace
    (Φ.denseTorusι hne)

/-- Multiplication of monomials along the face restrictions `σ ⊓ τ ≼ σ` and `σ ⊓ τ ≼ τ`, bundled
as a `ℂ`-algebra homomorphism from `ℂ[S_σ] ⊗[ℂ] ℂ[S_τ]` to `ℂ[S_{σ ⊓ τ}]`. -/
noncomputable def overlapCoordinateRingMul (σ τ : Φ.cones) :
    affineCoordinateRing Φ.lattice σ.val ⊗[ℂ] affineCoordinateRing Φ.lattice τ.val →ₐ[ℂ]
      affineCoordinateRing Φ.lattice (σ.val ⊓ τ.val) :=
  Algebra.TensorProduct.productMap
    (faceAffineCoordinateRingMap Φ.lattice (Φ.inf_isFaceOf_left σ.property τ.property))
    (faceAffineCoordinateRingMap Φ.lattice (Φ.inf_isFaceOf_right σ.property τ.property))

/-- Definitional unfolding of `TauCeti.Toric.Fan.overlapCoordinateRingMul`. -/
theorem overlapCoordinateRingMul_def (σ τ : Φ.cones) :
    Φ.overlapCoordinateRingMul σ τ =
      Algebra.TensorProduct.productMap
        (faceAffineCoordinateRingMap Φ.lattice (Φ.inf_isFaceOf_left σ.property τ.property))
        (faceAffineCoordinateRingMap Φ.lattice (Φ.inf_isFaceOf_right σ.property τ.property)) :=
            (rfl)

/-- Evaluation of `overlapCoordinateRingMul` on a pure tensor of single monomials. -/
@[simp, grind =]
theorem overlapCoordinateRingMul_tmul_single (σ τ : Φ.cones)
    (m₁ : dualSemigroup Φ.lattice σ.val) (m₂ : dualSemigroup Φ.lattice τ.val) (z₁ z₂ : ℂ) :
    Φ.overlapCoordinateRingMul σ τ
        (MonoidAlgebra.single (ofAdd m₁) z₁ ⊗ₜ[ℂ] MonoidAlgebra.single (ofAdd m₂) z₂) =
      MonoidAlgebra.single (ofAdd ⟨(m₁ : N →+ ℤ) + (m₂ : N →+ ℤ),
        add_mem (dualSemigroup_anti Φ.lattice inf_le_left m₁.property)
          (dualSemigroup_anti Φ.lattice inf_le_right m₂.property)⟩) (z₁ * z₂) := by
  rw [overlapCoordinateRingMul_def, Algebra.TensorProduct.productMap_apply_tmul,
    faceAffineCoordinateRingMap_single, faceAffineCoordinateRingMap_single,
    MonoidAlgebra.single_mul_single]
  rfl

/-- **Surjectivity of the overlap multiplication map**: for any two cones `σ, τ` of `Φ`,
`overlapCoordinateRingMul Φ σ τ` is surjective because `S_{σ ⊓ τ} = S_σ + S_τ`. -/
theorem overlapCoordinateRingMul_surjective (σ τ : Φ.cones) :
    Function.Surjective (Φ.overlapCoordinateRingMul σ τ) := by
  intro f
  induction f using MonoidAlgebra.induction_on with
  | of u =>
    obtain ⟨u, rfl⟩ := ofAdd.surjective u
    have hu : (u : N →+ ℤ) ∈ dualSemigroup Φ.lattice σ.val ⊔ dualSemigroup Φ.lattice τ.val := by
      rw [← Φ.dualSemigroup_inf_eq_sup σ.property τ.property]; exact u.property
    obtain ⟨m₁, hm₁, m₂, hm₂, hsum⟩ := AddSubmonoid.mem_sup.mp hu
    refine ⟨MonoidAlgebra.single (ofAdd (⟨m₁, hm₁⟩ : dualSemigroup Φ.lattice σ.val)) 1 ⊗ₜ[ℂ]
      MonoidAlgebra.single (ofAdd (⟨m₂, hm₂⟩ : dualSemigroup Φ.lattice τ.val)) 1, ?_⟩
    rw [overlapCoordinateRingMul_tmul_single, one_mul, MonoidAlgebra.of_apply]
    exact congrArg (fun x ↦ MonoidAlgebra.single x 1) (toAdd.injective (Subtype.ext hsum))
  | add _ _ ihf ihg =>
    obtain ⟨a, rfl⟩ := ihf; obtain ⟨b, rfl⟩ := ihg; exact ⟨a + b, map_add _ a b⟩
  | smul c _ ih =>
    obtain ⟨a, rfl⟩ := ih; exact ⟨c • a, map_smul _ c a⟩

/-- The overlap chart `U_{σ ⊓ τ}` is the scheme-theoretic fiber product `U_σ ×_{X_Φ} U_τ`. -/
theorem isPullback_affineToricOverlap (σ τ : Φ.cones) :
    IsPullback (Φ.affineToricOverlapLeft σ τ) (Φ.affineToricOverlapRight σ τ)
      (Φ.affineToricChartι σ) (Φ.affineToricChartι τ) := by
  have := Φ.isOpenImmersion_affineToricOverlapLeft σ τ
  have := Φ.isOpenImmersion_affineToricOverlapRight σ τ
  refine IsOpenImmersion.isPullback _ _ _ _ (Φ.affineToricOverlap_comp_affineToricChartι σ τ).symm
    ?_
  ext y
  change Φ.affineToricChartι τ y ∈ Set.range (Φ.affineToricChartι σ) ↔
    y ∈ Set.range (Φ.affineToricOverlapRight σ τ)
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨z, -, hzy⟩ := (Φ.affineToricChartι_eq_affineToricChartι_iff x y).mp hx
    exact ⟨z, hzy⟩
  · rintro ⟨z, rfl⟩
    exact ⟨Φ.affineToricOverlapLeft σ τ z, by
      rw [← Scheme.Hom.comp_apply, Φ.affineToricOverlap_comp_affineToricChartι,
        Scheme.Hom.comp_apply]⟩

end Polymorphic

section OverComplex

variable {N : Type} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  (Φ : Fan i)

private lemma quasiCompact_affineToricChartι_comp_structureMap (σ : Φ.cones) :
    QuasiCompact (Φ.affineToricChartι σ ≫ Φ.algebraicRealizationStructureMap) := by
  rw [Φ.affineToricChartι_comp_algebraicRealizationStructureMap]; infer_instance

/-- The structure morphism `Φ.algebraicRealizationStructureMap : X_Φ ⟶ Spec ℂ` is quasi-compact. -/
instance instQuasiCompactAlgebraicRealizationStructureMap :
    QuasiCompact Φ.algebraicRealizationStructureMap :=
  QuasiCompact.of_openCover Φ.algebraicRealizationStructureMap Φ.affineToricOpenCover
    fun σ ↦ Φ.quasiCompact_affineToricChartι_comp_structureMap σ

private lemma locallyOfFiniteType_affineToricChartι_comp_structureMap (σ : Φ.cones) :
    LocallyOfFiniteType (Φ.affineToricChartι σ ≫ Φ.algebraicRealizationStructureMap) := by
  rw [Φ.affineToricChartι_comp_algebraicRealizationStructureMap]
  exact (Φ.isToricCone σ.property).rational.locallyOfFiniteType_specMap_algebraMap Φ.lattice

/-- The structure morphism `Φ.algebraicRealizationStructureMap : X_Φ ⟶ Spec ℂ` is locally of finite
type. -/
instance instLocallyOfFiniteTypeAlgebraicRealizationStructureMap :
    LocallyOfFiniteType Φ.algebraicRealizationStructureMap := by
  let _ : IsZariskiLocalAtSource @LocallyOfFiniteType :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FiniteType)
  exact IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType)
    (f := Φ.algebraicRealizationStructureMap) Φ.affineToricOpenCover
    fun σ ↦ Φ.locallyOfFiniteType_affineToricChartι_comp_structureMap σ

/-- For any pair of cones `σ, τ` in `Φ`, the canonical overlap comparison morphism
`U_σ ×_{X_Φ} U_τ ⟶ U_σ ×_{Spec ℂ} U_τ` is a closed immersion. -/
theorem isClosedImmersion_mapDesc_affineToricChartι (σ τ : Φ.cones) :
    IsClosedImmersion (pullback.mapDesc (Φ.affineToricChartι σ) (Φ.affineToricChartι τ)
      Φ.algebraicRealizationStructureMap) := by
  have hpb := Φ.isPullback_affineToricOverlap σ τ
  let eL := Φ.affineToricChartι_comp_algebraicRealizationStructureMap σ
  let eR := Φ.affineToricChartι_comp_algebraicRealizationStructureMap τ
  let isoS := pullback.congrHom eL eR ≪≫
    pullbackSpecIso ℂ (affineCoordinateRing Φ.lattice σ.val) (affineCoordinateRing Φ.lattice τ.val)
  have hfac : (hpb.isoPullback.hom ≫
      pullback.mapDesc (Φ.affineToricChartι σ) (Φ.affineToricChartι τ)
        Φ.algebraicRealizationStructureMap) ≫ isoS.hom =
      Spec.map (CommRingCat.ofHom (Φ.overlapCoordinateRingMul σ τ).toRingHom) := by
    rw [← Iso.eq_comp_inv]; apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, IsPullback.isoPullback_hom_fst,
        isoS, Iso.trans_inv, pullback.congrHom_inv, Category.comp_id]
      rw [pullbackSpecIso_inv_fst, affineToricOverlapLeft_def, faceAffineToricSchemeMap_def,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ))
        (RingHom.ext fun x ↦ (Algebra.TensorProduct.productMap_left_apply
          (faceAffineCoordinateRingMap Φ.lattice (Φ.inf_isFaceOf_left σ.property τ.property))
          (faceAffineCoordinateRingMap Φ.lattice
              (Φ.inf_isFaceOf_right σ.property τ.property)) x).symm)
    · simp only [Category.assoc, pullback.lift_snd, IsPullback.isoPullback_hom_snd,
        isoS, Iso.trans_inv, pullback.congrHom_inv, Category.comp_id]
      rw [pullbackSpecIso_inv_snd, affineToricOverlapRight_def, faceAffineToricSchemeMap_def,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ))
        (RingHom.ext fun x ↦ (Algebra.TensorProduct.productMap_right_apply
          (faceAffineCoordinateRingMap Φ.lattice (Φ.inf_isFaceOf_left σ.property τ.property))
          (faceAffineCoordinateRingMap Φ.lattice
              (Φ.inf_isFaceOf_right σ.property τ.property)) x).symm)
  have hspec : IsClosedImmersion
      (Spec.map (CommRingCat.ofHom (Φ.overlapCoordinateRingMul σ τ).toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ (Φ.overlapCoordinateRingMul_surjective σ τ)
  rw [← hfac, Category.assoc, MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion,
    MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion] at hspec
  exact hspec

private lemma isSeparated_affineToricChartι_comp_structureMap (σ : Φ.cones) :
    IsSeparated (Φ.affineToricChartι σ ≫ Φ.algebraicRealizationStructureMap) := by
  rw [Φ.affineToricChartι_comp_algebraicRealizationStructureMap]; infer_instance

/-- **Separatedness of toric fan structure morphisms**: `Φ.algebraicRealizationStructureMap` is
separated. -/
instance instIsSeparatedAlgebraicRealizationStructureMap :
    IsSeparated Φ.algebraicRealizationStructureMap := by
  have : ∀ c : Φ.affineToricOpenCover.I₀,
      IsSeparated (Φ.affineToricOpenCover.f c ≫ Φ.algebraicRealizationStructureMap) :=
    fun c ↦ Φ.isSeparated_affineToricChartι_comp_structureMap c
  exact IsSeparated.of_openCover Φ.algebraicRealizationStructureMap Φ.affineToricOpenCover
    fun c d _ ↦ Φ.isClosedImmersion_mapDesc_affineToricChartι c d

/-- **Separatedness of toric fan schemes**: `Φ.algebraicRealization` is a separated scheme. -/
instance instIsSeparatedSchemeAlgebraicRealization : Φ.algebraicRealization.IsSeparated :=
  Scheme.IsSeparated.of_isSeparated Φ.algebraicRealizationStructureMap

end OverComplex

end Fan

/-! ### Smoothness of Regular Cones and Fans vs. Singular Toric Cones -/

section RegularSmoothness

private noncomputable def mixedFinsuppToLaurent (α ι : Type*) :
    ((α ⊕ ι) →₀ ℕ) →+ (α →₀ ℕ) × (ι →₀ ℤ) :=
  ((AddMonoidHom.id (α →₀ ℕ)).prodMap
    (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ))).comp
    Finsupp.sumFinsuppAddEquivProdFinsupp.toAddMonoidHom

private lemma mixedFinsuppToLaurent_injective (α ι : Type*) :
    Function.Injective (mixedFinsuppToLaurent α ι) := fun _ _ huv ↦
  Finsupp.sumFinsuppAddEquivProdFinsupp.injective <| Prod.ext
    (by simpa [mixedFinsuppToLaurent] using congrArg Prod.fst huv)
    (Finsupp.ext fun j ↦ Nat.cast_injective (R := ℤ)
      (by simpa [mixedFinsuppToLaurent] using Finsupp.ext_iff.mp (congrArg Prod.snd huv) j))

/-- Over any commutative ring `R` and finite index types `α, ι`, the mixed polynomial-Laurent
algebra `MonoidAlgebra R (Multiplicative ((α →₀ ℕ) × (ι →₀ ℤ)))` is smooth over `R`. -/
theorem smooth_monoidAlgebra_finsupp_prod (R α ι : Type*) [CommRing R] [Finite α] [Finite ι] :
    Algebra.Smooth R (MonoidAlgebra R (Multiplicative ((α →₀ ℕ) × (ι →₀ ℤ)))) := by
  classical
  cases nonempty_fintype ι
  have _ : Algebra.Smooth R (MvPolynomial (α ⊕ ι) R) := ⟨inferInstance, inferInstance⟩
  let f : Multiplicative ((α ⊕ ι) →₀ ℕ) →* Multiplicative ((α →₀ ℕ) × (ι →₀ ℤ)) :=
    AddMonoidHom.toMultiplicative (mixedFinsuppToLaurent α ι)
  let w₀ : (α ⊕ ι) →₀ ℕ :=
    Finsupp.sumFinsuppAddEquivProdFinsupp.symm (0, ∑ j : ι, Finsupp.single j 1)
  have hw₀ : f (ofAdd w₀) = ofAdd (0, ∑ j : ι, Finsupp.single j (1 : ℤ)) :=
    toAdd.injective (by simp [f, w₀, mixedFinsuppToLaurent, map_sum])
  have hunit : IsUnit (f (ofAdd w₀)) :=
    hw₀ ▸ IsUnit.of_mul_eq_one (ofAdd (0, -∑ j : ι, Finsupp.single j (1 : ℤ)))
      (by rw [← ofAdd_add]; simp)
  have hsurj : ∀ y : Multiplicative ((α →₀ ℕ) × (ι →₀ ℤ)),
      ∃ n : ℕ, y * f (ofAdd w₀) ^ n ∈ Set.range f := by
    intro y; obtain ⟨⟨p, q⟩, rfl⟩ := ofAdd.surjective y
    let n : ℕ := ∑ j : ι, (q j).natAbs
    have hqn : ∀ j : ι, 0 ≤ q j + (n : ℤ) := fun j ↦ by
      have hj : (q j).natAbs ≤ n :=
        Finset.single_le_sum (f := fun k ↦ (q k).natAbs) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j)
      have habs : -((q j).natAbs : ℤ) ≤ q j := neg_le_of_abs_le (Int.abs_eq_natAbs (q j)).le
      omega
    let x : (α ⊕ ι) →₀ ℕ := Finsupp.sumFinsuppAddEquivProdFinsupp.symm
      (p, Finsupp.equivFunOnFinite.symm fun j ↦ (q j + n).toNat)
    refine ⟨n, ofAdd x, toAdd.injective ?_⟩
    rw [hw₀, ← ofAdd_nsmul, ← ofAdd_add, toAdd_ofAdd]
    change mixedFinsuppToLaurent α ι x = (p, q) + n • (0, ∑ j : ι, Finsupp.single j (1 : ℤ))
    refine Prod.ext (by simp [x, mixedFinsuppToLaurent]) (Finsupp.ext fun j ↦ ?_)
    have hsum1 : (∑ k : ι, Finsupp.single k (1 : ℤ)) j = 1 := by simp [Finsupp.single_apply]
    have hxj : (mixedFinsuppToLaurent α ι x).2 j = ((q j + n).toNat : ℤ) := by
      simp [x, mixedFinsuppToLaurent]
    rw [hxj, Int.toNat_of_nonneg (hqn j)]
    change q j + (n : ℤ) = (q + n • ∑ k : ι, Finsupp.single k (1 : ℤ)) j
    rw [add_apply, FunLike.coe_smul, Pi.smul_apply, hsum1, nsmul_one]
  let _ : Algebra (MonoidAlgebra R (Multiplicative ((α ⊕ ι) →₀ ℕ)))
      (MonoidAlgebra R (Multiplicative ((α →₀ ℕ) × (ι →₀ ℤ)))) :=
    (MonoidAlgebra.mapDomainRingHom R f).toAlgebra
  have _ : IsLocalization.Away (MonoidAlgebra.single (ofAdd w₀) (1 : R))
      (MonoidAlgebra R (Multiplicative ((α →₀ ℕ) × (ι →₀ ℤ)))) :=
    TauCeti.MonoidAlgebra.isLocalization_away_mapDomainRingHom R f
      (fun a b hab ↦ toAdd.injective (mixedFinsuppToLaurent_injective α ι (by simpa [f] using hab)))
      (ofAdd w₀) hunit hsurj
  have _ : Algebra.Smooth R (MonoidAlgebra R (Multiplicative ((α ⊕ ι) →₀ ℕ))) :=
    Algebra.Smooth.of_equiv (AddMonoidAlgebra.toMultiplicativeAlgEquiv R R ((α ⊕ ι) →₀ ℕ))
  have _ : Algebra.Smooth (MonoidAlgebra R (Multiplicative ((α ⊕ ι) →₀ ℕ)))
      (MonoidAlgebra R (Multiplicative ((α →₀ ℕ) × (ι →₀ ℤ)))) :=
    Algebra.Smooth.of_isLocalization_Away (MonoidAlgebra.single (ofAdd w₀) (1 : R))
  have _ : IsScalarTower R (MonoidAlgebra R (Multiplicative ((α ⊕ ι) →₀ ℕ)))
      (MonoidAlgebra R (Multiplicative ((α →₀ ℕ) × (ι →₀ ℤ)))) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      change MonoidAlgebra.single 1 r = MonoidAlgebra.mapDomain f (MonoidAlgebra.single 1 r); simp
  exact Algebra.Smooth.comp R (MonoidAlgebra R (Multiplicative ((α ⊕ ι) →₀ ℕ))) _

/-- For a regular cone `σ` in an integral lattice, `MonoidAlgebra R (Multiplicative
(dualSemigroup hi σ))` is smooth over any commutative ring `R`. -/
theorem IsRegularCone.smooth_monoidAlgebra_dualSemigroup (R : Type*) [CommRing R]
    {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
    {σ : PointedCone ℝ V} (hi : IsIntegralLattice i) (hσ : IsRegularCone i σ) :
    Algebra.Smooth R (MonoidAlgebra R (Multiplicative (dualSemigroup hi σ))) := by
  obtain ⟨e⟩ := hσ.nonempty_dualSemigroup_addEquiv hi
  have : Finite (ToricRay σ) := ToricRay.finite_of_fg hσ.fg
  have _ := smooth_monoidAlgebra_finsupp_prod R (ToricRay σ)
    (Fin (Module.finrank ℤ N - Nat.card (ToricRay σ)))
  exact Algebra.Smooth.of_equiv (MonoidAlgebra.domCongr R R e.symm.toMultiplicative)

/-- **Smoothness of regular affine coordinate rings**: `affineCoordinateRing hi σ` is smooth over
`ℂ` whenever `σ` is regular. -/
theorem IsRegularCone.smooth_affineCoordinateRing
    {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
    {σ : PointedCone ℝ V} (hi : IsIntegralLattice i) (hσ : IsRegularCone i σ) :
    Algebra.Smooth ℂ (affineCoordinateRing hi σ) :=
  hσ.smooth_monoidAlgebra_dualSemigroup ℂ hi

/-- **Smoothness of regular affine toric charts**: `affineToricScheme hi σ ⟶ Spec ℂ` is smooth
whenever `σ` is regular. -/
theorem IsRegularCone.smooth_specMap_algebraMap
    {N : Type} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
    {σ : PointedCone ℝ V} (hi : IsIntegralLattice i) (hσ : IsRegularCone i σ) :
    AlgebraicGeometry.Smooth
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ (affineCoordinateRing hi σ)))) :=
  HasRingHomProperty.Spec_iff.mpr <|
    RingHom.smooth_algebraMap.mpr (hσ.smooth_affineCoordinateRing hi)

private lemma smooth_affineToricChartι_comp_structureMap
    {N : Type} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
    {Φ : Fan i} (hΦ : Φ.IsRegular) (σ : Φ.cones) :
    AlgebraicGeometry.Smooth (Φ.affineToricChartι σ ≫ Φ.algebraicRealizationStructureMap) := by
  rw [Φ.affineToricChartι_comp_algebraicRealizationStructureMap]
  exact ((Fan.isRegular_iff.mp hΦ) σ.val σ.property).smooth_specMap_algebraMap Φ.lattice

/-- **Smoothness of regular toric fan schemes**: for a regular finite fan `Φ`,
`Φ.algebraicRealizationStructureMap : X_Φ ⟶ Spec ℂ` is smooth. -/
theorem Fan.IsRegular.smooth_algebraicRealizationStructureMap
    {N : Type} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
    {Φ : Fan i} (hΦ : Φ.IsRegular) :
    AlgebraicGeometry.Smooth Φ.algebraicRealizationStructureMap := by
  let _ : IsZariskiLocalAtSource @AlgebraicGeometry.Smooth :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  exact IsZariskiLocalAtSource.of_openCover (P := @AlgebraicGeometry.Smooth)
    (f := Φ.algebraicRealizationStructureMap) Φ.affineToricOpenCover
    fun σ ↦ smooth_affineToricChartι_comp_structureMap hΦ σ

end RegularSmoothness

/-! ### Rank-2 Regular Positive Quadrant vs. Singular Simplicial Quadric Cone Witnesses -/

section RankTwoWitnesses

/-- Nontriviality of the rank-`2` integer lattice `Fin 2 → ℤ` and ambient space `Fin 2 → ℝ`. -/
theorem nontrivial_fin2_int_and_real : Nontrivial (Fin 2 → ℤ) ∧ Nontrivial (Fin 2 → ℝ) :=
  ⟨inferInstance, inferInstance⟩

/-- Positive regularity witness: `positiveQuadrantCone` in `Fin 2 → ℝ` is a regular cone. -/
theorem isRegularCone_positiveQuadrantCone :
    IsRegularCone ((Int.castAddHom ℝ).compLeft (Fin 2)) positiveQuadrantCone := by
  let f : ((Fin 1 → ℤ) × (Fin 1 → ℤ)) ≃+ (Fin 2 → ℤ) :=
    { toFun := fun p j ↦ if j = 0 then p.1 0 else p.2 0
      invFun := fun v ↦ (fun _ ↦ v 0, fun _ ↦ v 1)
      left_inv := fun p ↦ Prod.ext (funext fun j ↦ by simp [Subsingleton.elim j 0])
        (funext fun j ↦ by simp [Subsingleton.elim j 0])
      right_inv := fun v ↦ funext fun j ↦ by fin_cases j <;> rfl
      map_add' := fun p q ↦ funext fun j ↦ by fin_cases j <;> rfl }
  let e : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun p j ↦ if j = 0 then p.1 0 else p.2 0
      invFun := fun v ↦ (fun _ ↦ v 0, fun _ ↦ v 1)
      left_inv := fun p ↦ Prod.ext (funext fun j ↦ by simp [Subsingleton.elim j 0])
        (funext fun j ↦ by simp [Subsingleton.elim j 0])
      right_inv := fun v ↦ funext fun j ↦ by fin_cases j <;> rfl
      map_add' := fun p q ↦ funext fun j ↦ by fin_cases j <;> rfl
      map_smul' := fun r p ↦ funext fun j ↦ by fin_cases j <;> rfl }
  have hfe : ∀ n : (Fin 1 → ℤ) × (Fin 1 → ℤ),
      e ((((Int.castAddHom ℝ).compLeft (Fin 1)).prodMap
        ((Int.castAddHom ℝ).compLeft (Fin 1))) n) =
        ((Int.castAddHom ℝ).compLeft (Fin 2)) (f n) :=
    fun _ ↦ funext fun j ↦ by fin_cases j <;> rfl
  have hmap : PointedCone.map (e : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) →ₗ[ℝ] (Fin 2 → ℝ))
      (affineRayCone.prod affineRayCone) = positiveQuadrantCone := by
    ext x; rw [PointedCone.mem_map, mem_positiveQuadrantCone_iff]
    refine ⟨fun ⟨y, hy, hx⟩ ↦ ?_, fun ⟨h0, h1⟩ ↦ ⟨e.symm x, ?_, e.apply_symm_apply x⟩⟩
    · subst hx; rwa [Submodule.mem_prod, mem_affineRayCone_iff, mem_affineRayCone_iff] at hy
    · rw [Submodule.mem_prod, mem_affineRayCone_iff, mem_affineRayCone_iff]; exact ⟨h0, h1⟩
  rw [← hmap]
  exact (isRegularCone_affineRayCone.prod isRegularCone_affineRayCone).map_equiv hfe

/-- Smoothness witness: the coordinate ring of `positiveQuadrantCone` is smooth over `ℂ`. -/
theorem smooth_affineCoordinateRing_positiveQuadrantCone :
    Algebra.Smooth ℂ (affineCoordinateRing (isIntegralLattice_intCast 2) positiveQuadrantCone) :=
  isRegularCone_positiveQuadrantCone.smooth_affineCoordinateRing (isIntegralLattice_intCast 2)

/-- First primitive ray generator `v₁ = (2, -1)` of `singularQuadricCone` in `ℤ²`. -/
def singularQuadricVec₁ : Fin 2 → ℤ | 0 => 2 | 1 => -1

/-- Second primitive ray generator `v₂ = (0, 1)` of `singularQuadricCone` in `ℤ²`. -/
def singularQuadricVec₂ : Fin 2 → ℤ | 0 => 0 | 1 => 1

/-- First coordinate of `singularQuadricVec₁`. -/
@[simp, grind =] theorem singularQuadricVec₁_zero : singularQuadricVec₁ 0 = 2 := (rfl)

/-- Second coordinate of `singularQuadricVec₁`. -/
@[simp, grind =] theorem singularQuadricVec₁_one : singularQuadricVec₁ 1 = -1 := (rfl)

/-- First coordinate of `singularQuadricVec₂`. -/
@[simp, grind =] theorem singularQuadricVec₂_zero : singularQuadricVec₂ 0 = 0 := (rfl)

/-- Second coordinate of `singularQuadricVec₂`. -/
@[simp, grind =] theorem singularQuadricVec₂_one : singularQuadricVec₂ 1 = 1 := (rfl)

/-- The singular two-dimensional rational cone `σ₂ = cone{(2, -1), (0, 1)}` in `Fin 2 → ℝ`. -/
def singularQuadricCone : PointedCone ℝ (Fin 2 → ℝ) :=
  PointedCone.hull ℝ (((Int.castAddHom ℝ).compLeft (Fin 2)) ''
    (({singularQuadricVec₁, singularQuadricVec₂} : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ)))

/-- Definitional unfolding of `TauCeti.Toric.singularQuadricCone`. -/
theorem singularQuadricCone_def :
    singularQuadricCone = PointedCone.hull ℝ (((Int.castAddHom ℝ).compLeft (Fin 2)) ''
      (({singularQuadricVec₁, singularQuadricVec₂} : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ))) :=
  (rfl)

/-- Membership in `singularQuadricCone` is cut out by the linear inequalities `0 ≤ x 0` and
`0 ≤ x 0 + 2 * x 1`. -/
@[simp, grind =]
theorem mem_singularQuadricCone_iff (x : Fin 2 → ℝ) :
    x ∈ singularQuadricCone ↔ 0 ≤ x 0 ∧ 0 ≤ x 0 + 2 * x 1 := by
  rw [singularQuadricCone_def, Finset.coe_insert, Finset.coe_singleton, Set.image_pair,
    Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    have ha : (0 : ℝ) ≤ a := a.val_nonneg; have hb : (0 : ℝ) ≤ b := b.val_nonneg
    simp only [← Nonneg.coe_smul, Pi.add_apply, Pi.smul_apply, AddMonoidHom.compLeft_apply,
      Function.comp_apply, Int.coe_castAddHom, singularQuadricVec₁_zero, singularQuadricVec₁_one,
      singularQuadricVec₂_zero, singularQuadricVec₂_one, Int.cast_ofNat, Int.cast_neg,
      Int.cast_one, Int.cast_zero, smul_eq_mul]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx0, hxsum⟩
    refine ⟨⟨x 0 / 2, by linarith⟩, ⟨x 0 / 2 + x 1, by linarith⟩, ?_⟩
    ext j; fin_cases j <;> simp [Nonneg.mk_smul]

/-- `singularQuadricCone` is a toric cone for the standard rank-`2` lattice. -/
theorem isToricCone_singularQuadricCone :
    IsToricCone ((Int.castAddHom ℝ).compLeft (Fin 2)) singularQuadricCone := by
  refine ⟨isLatticeRational_iff.mpr ⟨{singularQuadricVec₁, singularQuadricVec₂}, rfl⟩,
    fun x hx hne hnx ↦ hne ?_⟩
  change x ∈ singularQuadricCone at hx; change -x ∈ singularQuadricCone at hnx
  rw [mem_singularQuadricCone_iff] at hx hnx; simp only [Pi.neg_apply] at hnx
  ext j; fin_cases j <;> [change x 0 = 0; change x 1 = 0] <;> linarith

/-- `singularQuadricCone` is simplicial: `(2, -1)` and `(0, 1)` are `ℝ`-linearly independent. -/
theorem isSimplicial_singularQuadricCone : singularQuadricCone.IsSimplicial := by
  let w : Fin 2 → (Fin 2 → ℝ)
    | 0 => ((Int.castAddHom ℝ).compLeft (Fin 2)) singularQuadricVec₁
    | 1 => ((Int.castAddHom ℝ).compLeft (Fin 2)) singularQuadricVec₂
  have hli : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]; intro c hc j
    have h0 := congrFun hc 0; have h1 := congrFun hc 1
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, w,
      AddMonoidHom.compLeft_apply, Function.comp_apply, Int.coe_castAddHom,
      singularQuadricVec₁_zero, singularQuadricVec₁_one, singularQuadricVec₂_zero,
      singularQuadricVec₂_one, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero,
      smul_eq_mul] at h0 h1
    fin_cases j <;> [change c 0 = 0; change c 1 = 0] <;> linarith
  have hrange : Set.range w = ((Int.castAddHom ℝ).compLeft (Fin 2)) ''
      (({singularQuadricVec₁, singularQuadricVec₂} : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ)) := by
    ext v; simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_pair, Set.mem_range,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨j, hj⟩ ↦ by subst hj; fin_cases j; exacts [Or.inl rfl, Or.inr rfl],
      fun h ↦ h.elim (fun hv ↦ hv ▸ ⟨0, rfl⟩) (fun hv ↦ hv ▸ ⟨1, rfl⟩)⟩
  rw [singularQuadricCone_def, ← hrange]
  exact ⟨Set.range w, Set.finite_range w, (linearIndepOn_id_range_iff hli.injective).mpr hli, rfl⟩

private lemma isPrimitive_singularQuadricVec₁ : IsPrimitive singularQuadricVec₁ :=
  isPrimitive_def.mpr ⟨-(LinearMap.proj (R := ℤ) (1 : Fin 2)), by simp⟩

private lemma isPrimitive_singularQuadricVec₂ : IsPrimitive singularQuadricVec₂ :=
  isPrimitive_def.mpr ⟨LinearMap.proj (R := ℤ) (1 : Fin 2), by simp⟩

private lemma even_primitiveGenerator_zero_singularQuadricCone
    (ρ : ToricRay singularQuadricCone) :
    Even (primitiveGenerator (isIntegralLattice_intCast 2)
      isToricCone_singularQuadricCone ρ 0) := by
  let u := primitiveGenerator (isIntegralLattice_intCast 2) isToricCone_singularQuadricCone ρ
  have hu_mem : ((Int.castAddHom ℝ).compLeft (Fin 2)) u ∈ singularQuadricCone :=
    ρ.val.isFaceOf.le (primitiveGenerator_mem (isIntegralLattice_intCast 2)
      isToricCone_singularQuadricCone ρ)
  rw [singularQuadricCone_def, Finset.coe_insert, Finset.coe_singleton, Set.image_pair] at hu_mem
  by_cases hv₁ : ((Int.castAddHom ℝ).compLeft (Fin 2)) singularQuadricVec₁ ∈ ρ.toPointedCone
  · have hgen : IsPrimitiveGenerator ((Int.castAddHom ℝ).compLeft (Fin 2)) ρ singularQuadricVec₁ :=
      isPrimitiveGenerator_iff.mpr ⟨hv₁, isPrimitive_singularQuadricVec₁⟩
    rw [← hgen.eq_primitiveGenerator (isIntegralLattice_intCast 2) isToricCone_singularQuadricCone]
    exact ⟨1, rfl⟩
  · by_cases hv₂ : ((Int.castAddHom ℝ).compLeft (Fin 2)) singularQuadricVec₂ ∈ ρ.toPointedCone
    · have hgen : IsPrimitiveGenerator ((Int.castAddHom ℝ).compLeft (Fin 2)) ρ
          singularQuadricVec₂ :=
        isPrimitiveGenerator_iff.mpr ⟨hv₂, isPrimitive_singularQuadricVec₂⟩
      rw [← hgen.eq_primitiveGenerator (isIntegralLattice_intCast 2)
        isToricCone_singularQuadricCone]
      exact ⟨0, rfl⟩
    · exfalso
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hu_mem
      have hρu : ((Int.castAddHom ℝ).compLeft (Fin 2)) u ∈ ρ.toPointedCone :=
        primitiveGenerator_mem (isIntegralLattice_intCast 2) isToricCone_singularQuadricCone ρ
      have hv₁_mem : ((Int.castAddHom ℝ).compLeft (Fin 2)) singularQuadricVec₁ ∈
          singularQuadricCone := by rw [mem_singularQuadricCone_iff]; simp
      have hv₂_mem : ((Int.castAddHom ℝ).compLeft (Fin 2)) singularQuadricVec₂ ∈
          singularQuadricCone := by rw [mem_singularQuadricCone_iff]; simp
      have ha0 : (a : ℝ) = 0 := by
        by_contra hane
        exact hv₁ <| ρ.val.isFaceOf.mem_of_smul_add_mem hv₁_mem
            (PointedCone.smul_mem _ b.val_nonneg hv₂_mem)
          (lt_of_le_of_ne a.val_nonneg (Ne.symm hane)) (by simpa only [← Nonneg.coe_smul] using
              (hab ▸ hρu))
      have hb0 : (b : ℝ) = 0 := by
        by_contra hbne
        exact hv₂ <| ρ.val.isFaceOf.mem_of_smul_add_mem hv₂_mem
            (PointedCone.smul_mem _ a.val_nonneg hv₁_mem)
          (lt_of_le_of_ne b.val_nonneg (Ne.symm hbne))
          (by rw [add_comm]; simpa only [← Nonneg.coe_smul] using (hab ▸ hρu))
      have hu0 : ((Int.castAddHom ℝ).compLeft (Fin 2)) u = 0 := by
        rw [← hab, ← Nonneg.coe_smul, ← Nonneg.coe_smul, ha0, hb0, zero_smul, zero_smul, add_zero]
      exact primitiveGenerator_ne_zero (isIntegralLattice_intCast 2)
        isToricCone_singularQuadricCone ρ
        ((isIntegralLattice_intCast 2).injective (by simpa using hu0))

/-- **Non-regularity of the singular quadric cone**: `singularQuadricCone` is *not* regular for the
standard rank-`2` lattice `ℤ² ⊆ ℝ²`. -/
theorem not_isRegularCone_singularQuadricCone :
    ¬ IsRegularCone ((Int.castAddHom ℝ).compLeft (Fin 2)) singularQuadricCone := by
  intro hreg
  obtain ⟨l, b, hb⟩ := hreg.exists_basis_sum
  have _ := ToricRay.finite_of_fg hreg.fg
  let _ := Fintype.ofFinite (ToricRay singularQuadricCone)
  have hspan : Submodule.span ℝ (singularQuadricCone : Set (Fin 2 → ℝ)) = ⊤ := by
    rw [_root_.eq_top_iff]; intro x _
    have hv₁ := Submodule.subset_span (R := ℝ) (s := (singularQuadricCone : Set (Fin 2 → ℝ)))
      (by rw [mem_singularQuadricCone_iff]; simp :
        ((Int.castAddHom ℝ).compLeft (Fin 2)) singularQuadricVec₁ ∈ singularQuadricCone)
    have hv₂ := Submodule.subset_span (R := ℝ) (s := (singularQuadricCone : Set (Fin 2 → ℝ)))
      (by rw [mem_singularQuadricCone_iff]; simp :
        ((Int.castAddHom ℝ).compLeft (Fin 2)) singularQuadricVec₂ ∈ singularQuadricCone)
    have hx : x = (x 0 / 2) • ((Int.castAddHom ℝ).compLeft (Fin 2)) singularQuadricVec₁ +
        (x 0 / 2 + x 1) • ((Int.castAddHom ℝ).compLeft (Fin 2)) singularQuadricVec₂ := by
      ext j; fin_cases j <;> simp
    rw [hx]; exact add_mem (Submodule.smul_mem _ _ hv₁) (Submodule.smul_mem _ _ hv₂)
  have hli := hreg.linearIndependent_primitiveGenerator (isIntegralLattice_intCast 2)
  have hcard_ge : 2 ≤ Fintype.card (ToricRay singularQuadricCone) := by
    have hhull := hreg.toIsToricCone.hull_primitiveGenerator (isIntegralLattice_intCast 2)
    have hsub : (singularQuadricCone : Set (Fin 2 → ℝ)) ⊆
        Submodule.span ℝ (Set.range fun ρ : ToricRay singularQuadricCone ↦
          ((Int.castAddHom ℝ).compLeft (Fin 2))
            (primitiveGenerator (isIntegralLattice_intCast 2) hreg.toIsToricCone ρ)) := by
      intro x hx
      have hx' : x ∈ PointedCone.hull ℝ (((Int.castAddHom ℝ).compLeft (Fin 2)) ''
          Set.range (primitiveGenerator (isIntegralLattice_intCast 2) hreg.toIsToricCone)) :=
        hhull.symm ▸ hx
      rw [← Set.range_comp] at hx'; exact PointedCone.hull_le_span ℝ _ hx'
    have hdim := Submodule.finrank_mono (hspan ▸ Submodule.span_le.mpr hsub)
    rwa [finrank_top, Module.finrank_fin_fun, finrank_span_eq_card hli] at hdim
  have hrank : 2 = Fintype.card (ToricRay singularQuadricCone) + l := by
    have hr := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun] at hr; simpa [Fintype.card_sum] using hr
  obtain rfl : l = 0 := by omega
  let e₀ : Fin 2 → ℤ := Pi.single 0 1
  have he₀ := b.sum_repr e₀
  rw [Fintype.sum_sum_type] at he₀
  have hfin0 : (∑ j : Fin 0, b.repr e₀ (Sum.inr j) • b (Sum.inr j)) = 0 := by simp
  rw [hfin0, add_zero] at he₀
  have heven : Even (e₀ 0) := by
    rw [← he₀, Finset.sum_apply]
    refine Finset.even_sum _ fun ρ _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul,
      (hb ρ).eq_primitiveGenerator (isIntegralLattice_intCast 2) isToricCone_singularQuadricCone]
    exact Even.mul_left (even_primitiveGenerator_zero_singularQuadricCone ρ) _
  exact (by simp [e₀] : ¬ Even (e₀ 0)) heven

/-- The character `(a, b) : (Fin 2 → ℤ) →+ ℤ` sending `n ↦ a * n 0 + b * n 1`. -/
def fin2Char (a b : ℤ) : (Fin 2 → ℤ) →+ ℤ where
  toFun n := a * n 0 + b * n 1
  map_zero' := by simp
  map_add' _ _ := by simp only [Pi.add_apply]; ring

/-- Evaluation of `fin2Char a b` on a vector `n : Fin 2 → ℤ`. -/
@[simp, grind =]
theorem fin2Char_apply (a b : ℤ) (n : Fin 2 → ℤ) : fin2Char a b n = a * n 0 + b * n 1 := (rfl)

/-- Every character on `Fin 2 → ℤ` is determined by its values on `Pi.single 0 1` and
`Pi.single 1 1`. -/
theorem eq_fin2Char (m : (Fin 2 → ℤ) →+ ℤ) :
    m = fin2Char (m (Pi.single 0 1)) (m (Pi.single 1 1)) := by
  refine AddMonoidHom.ext fun n ↦ ?_
  have hn : n = n 0 • Pi.single 0 1 + n 1 • Pi.single 1 1 := by ext j; fin_cases j <;> simp
  conv_lhs => rw [hn]
  rw [map_add, map_zsmul, map_zsmul, fin2Char_apply, zsmul_eq_mul, zsmul_eq_mul]
  simp only [Int.cast_id]; ring

/-- `fin2Char a b` belongs to the dual semigroup of `singularQuadricCone` iff `0 ≤ b ≤ 2 * a`. -/
@[grind =]
theorem fin2Char_mem_dualSemigroup_singularQuadricCone_iff (a b : ℤ) :
    fin2Char a b ∈ dualSemigroup (isIntegralLattice_intCast 2) singularQuadricCone ↔
      0 ≤ b ∧ b ≤ 2 * a := by
  rw [singularQuadricCone_def, mem_dualSemigroup_hull_image]
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    fin2Char_apply, singularQuadricVec₁_zero, singularQuadricVec₁_one,
    singularQuadricVec₂_zero, singularQuadricVec₂_one]
  omega

/-- The three quadratic monomial generators `(1, 2)`, `(1, 1)`, and `(1, 0)` of the dual semigroup
of `singularQuadricCone` (`0 ≤ b ≤ 2 * a`). -/
noncomputable def singularQuadricDualGen :
    Fin 3 → dualSemigroup (isIntegralLattice_intCast 2) singularQuadricCone
  | 0 => ⟨fin2Char 1 2, (fin2Char_mem_dualSemigroup_singularQuadricCone_iff 1 2).mpr (by omega)⟩
  | 1 => ⟨fin2Char 1 1, (fin2Char_mem_dualSemigroup_singularQuadricCone_iff 1 1).mpr (by omega)⟩
  | 2 => ⟨fin2Char 1 0, (fin2Char_mem_dualSemigroup_singularQuadricCone_iff 1 0).mpr (by omega)⟩

/-- Quadric binomial relation `2 • (1, 1) = (1, 2) + (1, 0)` in `dualSemigroup` of `σ₂`. -/
theorem two_nsmul_singularQuadricDualGen_one :
    2 • singularQuadricDualGen 1 = singularQuadricDualGen 0 + singularQuadricDualGen 2 := by
  refine Subtype.ext <| AddMonoidHom.ext fun n ↦ ?_
  change (2 • fin2Char 1 1) n = (fin2Char 1 2 + fin2Char 1 0) n
  simp only [AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, fin2Char_apply, nsmul_eq_mul]; ring

/-- The three characters `(1, 2)`, `(1, 1)`, and `(1, 0)` generate the dual semigroup of
`singularQuadricCone`. -/
theorem closure_singularQuadricDualGen_eq_top :
    AddSubmonoid.closure (Set.range singularQuadricDualGen) = ⊤ := by
  rw [_root_.eq_top_iff]; rintro ⟨m, hm₀⟩ _
  set a := m (Pi.single 0 1); set b := m (Pi.single 1 1)
  have hm_eq : m = fin2Char a b := eq_fin2Char m
  obtain ⟨hb0, hba⟩ := (fin2Char_mem_dualSemigroup_singularQuadricCone_iff a b).mp (hm_eq ▸ hm₀)
  have hmem (k : Fin 3) :
      singularQuadricDualGen k ∈ AddSubmonoid.closure (Set.range singularQuadricDualGen) :=
    AddSubmonoid.subset_closure ⟨k, rfl⟩
  rcases le_total b a with hle | hge
  · have hdecomp : (⟨m, hm₀⟩ :
        dualSemigroup (isIntegralLattice_intCast 2) singularQuadricCone) =
        b.toNat • singularQuadricDualGen 1 + (a - b).toNat • singularQuadricDualGen 2 := by
      refine Subtype.ext <| AddMonoidHom.ext fun n ↦ ?_
      change m n = (b.toNat • fin2Char 1 1 + (a - b).toNat • fin2Char 1 0) n
      rw [hm_eq]; simp only [AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, fin2Char_apply,
        nsmul_eq_mul, Int.toNat_of_nonneg hb0, Int.toNat_of_nonneg (show 0 ≤ a - b by omega)]; ring
    rw [hdecomp]; exact add_mem (nsmul_mem (hmem 1) _) (nsmul_mem (hmem 2) _)
  · have hdecomp : (⟨m, hm₀⟩ :
        dualSemigroup (isIntegralLattice_intCast 2) singularQuadricCone) =
        (b - a).toNat • singularQuadricDualGen 0 +
          (2 * a - b).toNat • singularQuadricDualGen 1 := by
      refine Subtype.ext <| AddMonoidHom.ext fun n ↦ ?_
      change m n = ((b - a).toNat • fin2Char 1 2 + (2 * a - b).toNat • fin2Char 1 1) n
      rw [hm_eq]; simp only [AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, fin2Char_apply,
        nsmul_eq_mul, Int.toNat_of_nonneg (show 0 ≤ b - a by omega),
        Int.toNat_of_nonneg (show 0 ≤ 2 * a - b by omega)]; ring
    rw [hdecomp]; exact add_mem (nsmul_mem (hmem 0) _) (nsmul_mem (hmem 1) _)

end RankTwoWitnesses

end TauCeti.Toric
