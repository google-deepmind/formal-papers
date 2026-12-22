module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.Algebra.Lie.TensorProduct
public import TauCeti.Algebra.Lie.Heisenberg.Basic

import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.InvariantBasisNumber
import TauCeti.Algebra.Lie.Basic

/-!
# Bundled Category of Lie Modules, Universal Adjunctions, and Symmetric Monoidal Structure

This module constructs the concrete `R`-linear category `CategoryTheory.LieModCat.{w} R L` of left
Lie modules over an `R`-Lie algebra `L`, establishes its completeness, universal adjunctions with
`ModuleCat R`, and scalar restriction along Lie algebra homomorphisms, equips `LieModCat.{u} R L`
with its Leibniz derivation symmetric monoidal structure, and proves Heisenberg separation
witnesses over any `[Nontrivial R]`:

1. **Concrete `R`-linear category and small limits**: scoped `LieModule` instances on `PUnit`,
   `∀ i, M i`, and `Shrink.{w} M`, bundled category `CategoryTheory.LieModCat.{w} R L`,
   `forgetToModule`, isomorphism bridges, `Preadditive` and `Linear R` enrichment, isomorphism /
   monomorphism / surjective-epimorphism criteria, zero object, and small limits preserved and
   reflected by `forget` and `forgetToModule`.
2. **Adjoint triple and scalar restriction**: full and faithful `trivialFunctor R L`
   (`trivialFunctor R L ⋙ forgetToModule R L = 𝟭 _`), `coinvariantsTrivialAdj` and
   `trivialInvariantsAdj` (`coinvariantsFunctor ⊣ trivialFunctor ⊣ invariantsFunctor`), `adjoint`,
   diamond-free `LieModule.RestrictScalars f M`, and `restrictLie R f`.
3. **Symmetric monoidal category and monoidal functors**: Leibniz equivalences `assocLie`,
   `lidLie`, `ridLie`, `commLie`, `MonoidalCategory`, `MonoidalPreadditive`, `MonoidalLinear R`,
   `BraidedCategory`, and `SymmetricCategory` on `LieModCat.{u} R L`, and `.Monoidal` / `.Braided`
   upgrades on `forgetToModule`, `trivialFunctor`, and `restrictLie`.
4. **Heisenberg separation witnesses (`[Nontrivial R]`)**: `adjoint R (TauCeti.heisenberg R)` is
   nonzero and non-trivial, neither adjunction counit/unit is an isomorphism at it, and its
   underlying module (rank `3`), invariants (rank `1`), and coinvariants (rank `2`) are pairwise
   non-isomorphic in `ModuleCat R`.

## Main declarations

- `CategoryTheory.LieModCat`, `CategoryTheory.LieModCat.of`, `CategoryTheory.LieModCat.Hom`,
  `CategoryTheory.LieModCat.ofHom`, `CategoryTheory.LieModCat.forgetToModule`,
  `LieModuleEquiv.toLieModCatIso`, `CategoryTheory.Iso.toLieModuleEquiv`.
- `CategoryTheory.LieModCat.isIso_iff_bijective`, `CategoryTheory.LieModCat.mono_iff_injective`,
  `CategoryTheory.LieModCat.epi_of_surjective`, `CategoryTheory.LieModCat.instPreadditive`,
  `CategoryTheory.LieModCat.instLinear`, `CategoryTheory.LieModCat.instHasZeroObject`,
  `CategoryTheory.LieModCat.sectionsLieSubmodule`, `CategoryTheory.LieModCat.limitCone`,
  `CategoryTheory.LieModCat.limitConeIsLimit`, `CategoryTheory.LieModCat.instHasLimitsOfSize`,
  `CategoryTheory.LieModCat.instHasLimits`.
- `CategoryTheory.LieModCat.ofTrivial`, `CategoryTheory.LieModCat.trivialFunctor`,
  `CategoryTheory.LieModCat.invariantsFunctor`, `CategoryTheory.LieModCat.coinvariantsFunctor`,
  `CategoryTheory.LieModCat.coinvariantsTrivialAdj`,
  `CategoryTheory.LieModCat.trivialInvariantsAdj`, `CategoryTheory.LieModCat.adjoint`,
  `LieModule.RestrictScalars`, `CategoryTheory.LieModCat.restrictLie`.
- `CategoryTheory.LieModCat.assocLie`, `CategoryTheory.LieModCat.lidLie`,
  `CategoryTheory.LieModCat.ridLie`, `CategoryTheory.LieModCat.commLie`,
  `CategoryTheory.LieModCat.instMonoidalCategory`,
  `CategoryTheory.LieModCat.instMonoidalPreadditive`,
  `CategoryTheory.LieModCat.instMonoidalLinear`, `CategoryTheory.LieModCat.instBraidedCategory`,
  `CategoryTheory.LieModCat.instSymmetricCategory`,
  `CategoryTheory.LieModCat.instMonoidalTrivialFunctor`,
  `CategoryTheory.LieModCat.instMonoidalRestrictLie`.
- `CategoryTheory.LieModCat.not_isZero_adjoint_heisenberg`,
  `CategoryTheory.LieModCat.not_isTrivial_adjoint_heisenberg`,
  `CategoryTheory.LieModCat.isEmpty_adjoint_heisenberg_iso_trivialFunctor`,
  `CategoryTheory.LieModCat.not_isIso_trivialInvariantsAdj_counit_heisenberg`,
  `CategoryTheory.LieModCat.not_isIso_coinvariantsTrivialAdj_unit_heisenberg`,
  `CategoryTheory.LieModCat.invariantsAdjointHeisenbergLinearEquiv`,
  `CategoryTheory.LieModCat.coinvariantsAdjointHeisenbergLinearEquiv`,
  `CategoryTheory.LieModCat.isEmpty_invariants_iso_coinvariants_heisenberg`.

## References

* Yufeng Pei, Yunhe Sheng, Rong Tang, Kaiming Zhao, *Actions of monoidal categories and
  representations of Cartan type Lie algebras*, arXiv:1908.02549 (2019) (source licensed under
  CC BY 4.0).
-/

public section

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct

universe w r v v₁ v₂ v₃ w₁ w₂ w₃ t u

/-! ### Section 1: Bundled Category `CategoryTheory.LieModCat.{w} R L`, Linearity, and Limits -/

namespace CategoryTheory

/-- Bundled category of left Lie modules over an `R`-Lie algebra `L`, with carriers in `Type w`
independent of the universes of `R : Type r` and `L : Type v`. -/
structure LieModCat (R : Type r) [CommRing R] (L : Type v) [LieRing L] [LieAlgebra R L] :
    Type (max (w + 1) r v) where
  /-- The underlying `Type w` carrier of the Lie module. -/
  carrier : Type w
  [addCommGroup : AddCommGroup carrier]
  [module : Module R carrier]
  [lieRingModule : LieRingModule L carrier]
  [lieModule : LieModule R L carrier]

namespace LieModCat

/-- Scoped trivial `LieRingModule` structure on `PUnit`. -/
scoped instance instLieRingModulePUnit {L : Type v} [LieRing L] :
    LieRingModule L PUnit.{w + 1} where
  bracket _ _ := PUnit.unit
  add_lie _ _ _ := rfl
  lie_add _ _ _ := rfl
  leibniz_lie _ _ _ := rfl

/-- Scoped trivial `LieModule` structure on `PUnit`. -/
scoped instance instLieModulePUnit {R : Type r} {L : Type v} [CommRing R] [LieRing L]
    [LieAlgebra R L] : LieModule R L PUnit.{w + 1} where
  smul_lie _ _ _ := rfl
  lie_smul _ _ _ := rfl

section AuxPiShrink
variable {ι : Type*} {R : Type r} {L : Type v} {M : ι → Type w}
  [CommRing R] [LieRing L] [∀ i, AddCommGroup (M i)] [∀ i, LieRingModule L (M i)]

/-- Scoped coordinatewise `LieRingModule` structure on `∀ i, M i`. -/
scoped instance instLieRingModulePi : LieRingModule L (∀ i, M i) where
  bracket x m i := ⁅x, m i⁆
  add_lie x y m := funext fun i ↦ add_lie x y (m i)
  lie_add x m n := funext fun i ↦ lie_add x (m i) (n i)
  leibniz_lie x y m := funext fun i ↦ leibniz_lie x y (m i)

/-- Scoped coordinatewise `LieModule` structure on `∀ i, M i` over `(R, L)`. -/
scoped instance instLieModulePi [LieAlgebra R L] [∀ i, Module R (M i)] [∀ i, LieModule R L (M i)] :
    LieModule R L (∀ i, M i) where
  smul_lie c x m := funext fun i ↦ smul_lie c x (m i)
  lie_smul c x m := funext fun i ↦ lie_smul c x (m i)
end AuxPiShrink

section AuxShrink
variable {R : Type r} {L : Type v} {M : Type w₁} [Small.{w} M]
  [CommRing R] [LieRing L] [AddCommGroup M] [LieRingModule L M]

/-- Scoped `LieRingModule L` structure transferred across `Shrink.addEquiv` onto `Shrink.{w} M`. -/
noncomputable scoped instance instLieRingModuleShrink : LieRingModule L (Shrink.{w} M) where
  bracket x m := (Shrink.addEquiv (α := M)).symm ⁅x, Shrink.addEquiv (α := M) m⁆
  add_lie x y m := by
    change (Shrink.addEquiv (α := M)).symm ⁅x + y, Shrink.addEquiv (α := M) m⁆ =
      (Shrink.addEquiv (α := M)).symm ⁅x, Shrink.addEquiv (α := M) m⁆ +
        (Shrink.addEquiv (α := M)).symm ⁅y, Shrink.addEquiv (α := M) m⁆
    rw [add_lie, map_add]
  lie_add x m n := by
    change (Shrink.addEquiv (α := M)).symm ⁅x, Shrink.addEquiv (α := M) (m + n)⁆ =
      (Shrink.addEquiv (α := M)).symm ⁅x, Shrink.addEquiv (α := M) m⁆ +
        (Shrink.addEquiv (α := M)).symm ⁅x, Shrink.addEquiv (α := M) n⁆
    rw [map_add, lie_add, map_add]
  leibniz_lie x y m := by
    change (Shrink.addEquiv (α := M)).symm
      ⁅x, Shrink.addEquiv (α := M) ((Shrink.addEquiv (α := M)).symm
        ⁅y, Shrink.addEquiv (α := M) m⁆)⁆ =
      (Shrink.addEquiv (α := M)).symm ⁅⁅x, y⁆, Shrink.addEquiv (α := M) m⁆ +
        (Shrink.addEquiv (α := M)).symm
          ⁅y, Shrink.addEquiv (α := M) ((Shrink.addEquiv (α := M)).symm
            ⁅x, Shrink.addEquiv (α := M) m⁆)⁆
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, leibniz_lie, map_add]

private theorem equivShrink_symm_lie (x : L) (m : Shrink.{w} M) :
    (equivShrink M).symm ⁅x, m⁆ = ⁅x, (equivShrink M).symm m⁆ :=
  (equivShrink M).symm_apply_apply _

variable (R) in
/-- Scoped `LieModule R L` structure transferred onto `Shrink.{w} M`. -/
noncomputable scoped instance instLieModuleShrink [LieAlgebra R L] [Module R M]
    [LieModule R L M] : LieModule R L (Shrink.{w} M) where
  smul_lie c x m := (Shrink.linearEquiv R M).injective <| by
    have h := (Shrink.linearEquiv R M).map_smul c ⁅x, m⁆
    exact ((equivShrink_symm_lie (c • x) m).trans (smul_lie c x _)).trans
      ((congrArg (c • ·) (equivShrink_symm_lie x m).symm).trans h.symm)
  lie_smul c x m := (Shrink.linearEquiv R M).injective <| by
    have h₁ := (Shrink.linearEquiv R M).map_smul c m
    have h₂ := (Shrink.linearEquiv R M).map_smul c ⁅x, m⁆
    exact ((equivShrink_symm_lie x (c • m)).trans (congrArg (⁅x, ·⁆) h₁)).trans
      ((lie_smul c x _).trans ((congrArg (c • ·) (equivShrink_symm_lie x m).symm).trans h₂.symm))

variable (R L M) in
private noncomputable def shrinkLieModuleEquiv [Module R M] :
    Shrink.{w} M ≃ₗ⁅R,L⁆ M :=
  { Shrink.linearEquiv R M with map_lie' := fun {x m} ↦ equivShrink_symm_lie x m }
end AuxShrink

attribute [instance] addCommGroup module lieRingModule lieModule
initialize_simps_projections LieModCat (-addCommGroup, -module, -lieRingModule, -lieModule)

section Basic
variable {R : Type r} [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]

instance instCoeSort : CoeSort (LieModCat.{w} R L) (Type w) := ⟨LieModCat.carrier⟩
attribute [coe] LieModCat.carrier

variable (R L) in
/-- Bundle an unbundled `(R, L)`-Lie module `M : Type w` as an object of `LieModCat.{w} R L`. -/
abbrev of (M : Type w) [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] :
    LieModCat.{w} R L := ⟨M⟩
/-- Underlying type of `LieModCat.of R L M`. -/
theorem coe_of (M : Type w) [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] :
    (of R L M : Type w) = M := rfl
/-- Bundled round-trip `of R L M = M` for `M : LieModCat.{w} R L`. -/
@[simp] theorem of_coe (M : LieModCat.{w} R L) : of R L M = M := rfl

/-- Morphisms in `LieModCat.{w} R L`, wrapping `LieModuleHom R L M N` (`M →ₗ⁅R,L⁆ N`). -/
@[ext] structure Hom (M N : LieModCat.{w} R L) where
  /-- The underlying `(R, L)`-Lie module homomorphism. -/
  hom' : M →ₗ⁅R,L⁆ N

instance instCategory : Category.{w, max (w + 1) r v} (LieModCat.{w} R L) where
  Hom M N := Hom M N
  id _ := ⟨1⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩
instance instConcreteCategory :
    ConcreteCategory.{w} (LieModCat.{w} R L) (fun M N ↦ M →ₗ⁅R,L⁆ N) where
  hom := Hom.hom'
  ofHom := Hom.mk

/-- Extract the underlying `LieModuleHom` `M →ₗ⁅R,L⁆ N` from a morphism in `LieModCat R L`. -/
abbrev Hom.hom {M N : LieModCat.{w} R L} (f : Hom M N) : M →ₗ⁅R,L⁆ N :=
  ConcreteCategory.hom (C := LieModCat.{w} R L) f
/-- View a `LieModuleHom` `f : M →ₗ⁅R,L⁆ N` as a morphism `of R L M ⟶ of R L N` in
`LieModCat.{w} R L`. -/
abbrev ofHom {M N : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
    (f : M →ₗ⁅R,L⁆ N) : of R L M ⟶ of R L N :=
  ConcreteCategory.ofHom (C := LieModCat.{w} R L) f
/-- Simps projection helper for `LieModCat.Hom`. -/
@[expose] def Hom.Simps.hom (M N : LieModCat.{w} R L) (f : Hom M N) : M →ₗ⁅R,L⁆ N := f.hom
initialize_simps_projections Hom (hom' → hom)

section UnbundledAPI
variable {M N P : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
  [AddCommGroup P] [Module R P] [LieRingModule L P] [LieModule R L P]
/-- Underlying `LieModuleHom` of `ofHom f`. -/
@[simp, grind =] theorem hom_ofHom (f : M →ₗ⁅R,L⁆ N) : (ofHom f).hom = f := rfl
/-- `ofHom` sends `1` to the categorical identity morphism. -/
@[simp, grind =] theorem ofHom_id : ofHom (1 : M →ₗ⁅R,L⁆ M) = 𝟙 (of R L M) := rfl
/-- `ofHom` sends `LieModuleHom.id` to the categorical identity morphism. -/
@[simp, grind =] theorem ofHom_lieModuleHom_id :
    ofHom (LieModuleHom.id : M →ₗ⁅R,L⁆ M) = 𝟙 (of R L M) := rfl
/-- `ofHom` reverses algebraic composition into diagrammatic categorical composition. -/
@[simp, grind =] theorem ofHom_comp (f : M →ₗ⁅R,L⁆ N) (g : N →ₗ⁅R,L⁆ P) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl
/-- Pointwise evaluation of `ofHom f`. -/
theorem ofHom_apply (f : M →ₗ⁅R,L⁆ N) (m : M) : (ofHom f).hom m = f m := rfl
end UnbundledAPI

/-- Underlying `LieModuleHom` of the identity morphism in `LieModCat R L`. -/
@[simp, grind =] theorem hom_id {M : LieModCat.{w} R L} : (𝟙 M : M ⟶ M).hom = 1 := rfl
/-- Underlying `LieModuleHom` of a composite morphism in `LieModCat R L`. -/
@[simp, grind =] theorem hom_comp {M N P : LieModCat.{w} R L} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl
/-- Rebundling `f.hom` via `ofHom` recovers `f`. -/
@[simp, grind =] theorem ofHom_hom {M N : LieModCat.{w} R L} (f : M ⟶ N) : ofHom f.hom = f := rfl
/-- Extensionality of morphisms in `LieModCat R L` by their underlying `LieModuleHom`s. -/
@[ext] theorem hom_ext {M N : LieModCat.{w} R L} {f g : M ⟶ N} (h : f.hom = g.hom) : f = g :=
  Hom.ext h
/-- Elementwise extensionality of morphisms in `LieModCat R L`. -/
theorem hom_ext_apply {M N : LieModCat.{w} R L} {f g : M ⟶ N}
    (h : ∀ m : M, f.hom m = g.hom m) : f = g := hom_ext (LieModuleHom.ext h)
/-- `Hom.hom` is injective on `M ⟶ N`. -/
theorem hom_injective {M N : LieModCat.{w} R L} :
    Function.Injective (Hom.hom : (M ⟶ N) → (M →ₗ⁅R,L⁆ N)) := fun _ _ ↦ hom_ext
instance instInhabited : Inhabited (LieModCat.{w} R L) := ⟨of R L PUnit⟩

variable (R L) in
/-- Forgetful functor `LieModCat.{w} R L ⥤ ModuleCat.{w} R` forgetting the `L`-action. -/
@[expose] def forgetToModule : LieModCat.{w} R L ⥤ ModuleCat.{w} R where
  obj M := ModuleCat.of R M
  map f := ModuleCat.ofHom f.hom.toLinearMap
/-- Equational unfolding of `forgetToModule R L`. -/
theorem forgetToModule_def :
    forgetToModule.{w} R L =
      { obj := fun M ↦ ModuleCat.of R M, map := fun f ↦ ModuleCat.ofHom f.hom.toLinearMap } := rfl
/-- Action of `forgetToModule R L` on objects. -/
@[simp, grind =] theorem forgetToModule_obj (M : LieModCat.{w} R L) :
    (forgetToModule R L).obj M = ModuleCat.of R M := rfl
/-- Action of `forgetToModule R L` on morphisms. -/
@[simp, grind =] theorem forgetToModule_map {M N : LieModCat.{w} R L} (f : M ⟶ N) :
    (forgetToModule R L).map f = ModuleCat.ofHom f.hom.toLinearMap := rfl
/-- `HasForget₂` instance from `LieModCat.{w} R L` to `ModuleCat.{w} R`. -/
instance instHasForgetToModule : HasForget₂ (LieModCat.{w} R L) (ModuleCat.{w} R) where
  forget₂ := forgetToModule R L
  forget_comp := rfl
/-- `forget₂ (LieModCat R L) (ModuleCat R)` coincides with `forgetToModule R L`. -/
@[simp, grind =] theorem forget₂_moduleCat_eq :
    forget₂ (LieModCat.{w} R L) (ModuleCat.{w} R) = forgetToModule R L := rfl
/-- `forgetToModule R L` is faithful. -/
instance instFaithfulForgetToModule : (forgetToModule.{w} R L).Faithful where
  map_injective h := hom_ext_apply fun m ↦ congrArg (fun k : ModuleCat.of R _ ⟶ _ ↦ k.hom m) h
end Basic

end LieModCat
end CategoryTheory

/-! ### Categorical / Algebraic Isomorphism Bridges -/

section IsoBridges
variable {R : Type r} [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]
  {M N P : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
  [AddCommGroup P] [Module R P] [LieRingModule L P] [LieModule R L P]

/-- Upgrade a `LieModuleEquiv` `e : M ≃ₗ⁅R,L⁆ N` to an isomorphism in `CategoryTheory.LieModCat`. -/
@[expose, simps]
def LieModuleEquiv.toLieModCatIso (e : M ≃ₗ⁅R,L⁆ N) :
    CategoryTheory.LieModCat.of R L M ≅ CategoryTheory.LieModCat.of R L N where
  hom := CategoryTheory.LieModCat.ofHom e.toLieModuleHom
  inv := CategoryTheory.LieModCat.ofHom e.symm.toLieModuleHom
  hom_inv_id := CategoryTheory.LieModCat.hom_ext_apply e.symm_apply_apply
  inv_hom_id := CategoryTheory.LieModCat.hom_ext_apply e.apply_symm_apply
/-- `toLieModCatIso` sends `LieModuleEquiv.refl` to `Iso.refl`. -/
@[simp, grind =] theorem LieModuleEquiv.toLieModCatIso_refl :
    (LieModuleEquiv.refl : M ≃ₗ⁅R,L⁆ M).toLieModCatIso = Iso.refl _ := rfl
/-- `toLieModCatIso` commutes with `.symm`. -/
@[simp, grind =] theorem LieModuleEquiv.toLieModCatIso_symm (e : M ≃ₗ⁅R,L⁆ N) :
    e.symm.toLieModCatIso = e.toLieModCatIso.symm := rfl
/-- `toLieModCatIso` sends `.trans` to categorical isomorphism composition `≪≫`. -/
@[simp, grind =] theorem LieModuleEquiv.toLieModCatIso_trans (e₁ : M ≃ₗ⁅R,L⁆ N)
    (e₂ : N ≃ₗ⁅R,L⁆ P) :
    (e₁.trans e₂).toLieModCatIso = e₁.toLieModCatIso ≪≫ e₂.toLieModCatIso := rfl

/-- Extract a `LieModuleEquiv` `X ≃ₗ⁅R,L⁆ Y` from an isomorphism in `CategoryTheory.LieModCat`. -/
@[expose] def CategoryTheory.Iso.toLieModuleEquiv {X Y : CategoryTheory.LieModCat.{w} R L}
    (i : X ≅ Y) : X ≃ₗ⁅R,L⁆ Y where
  __ := i.hom.hom
  invFun := i.inv.hom
  left_inv x := congrArg (fun k : X ⟶ X ↦ k.hom x) i.hom_inv_id
  right_inv y := congrArg (fun k : Y ⟶ Y ↦ k.hom y) i.inv_hom_id
/-- Underlying `LieModuleHom` of `i.toLieModuleEquiv`. -/
@[simp, grind =] theorem CategoryTheory.Iso.toLieModuleEquiv_toLieModuleHom
    {X Y : CategoryTheory.LieModCat.{w} R L} (i : X ≅ Y) :
    (i.toLieModuleEquiv : X →ₗ⁅R,L⁆ Y) = i.hom.hom := rfl
/-- Pointwise evaluation of `i.toLieModuleEquiv`. -/
@[simp, grind =] theorem CategoryTheory.Iso.toLieModuleEquiv_apply
    {X Y : CategoryTheory.LieModCat.{w} R L} (i : X ≅ Y) (x : X) :
    i.toLieModuleEquiv x = i.hom.hom x := rfl
/-- Pointwise evaluation of `i.toLieModuleEquiv.symm`. -/
@[simp, grind =] theorem CategoryTheory.Iso.toLieModuleEquiv_symm_apply
    {X Y : CategoryTheory.LieModCat.{w} R L} (i : X ≅ Y) (y : Y) :
    i.toLieModuleEquiv.symm y = i.inv.hom y := rfl
end IsoBridges

namespace CategoryTheory.LieModCat

section MorphismsAndLinearity
variable {R : Type r} [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]

/-- `forget (LieModCat R L)` reflects isomorphisms. -/
instance instReflectsIsomorphismsForget :
    (forget (LieModCat.{w} R L)).ReflectsIsomorphisms where
  reflects {_ _} f _ := by
    have hbij : Function.Bijective f.hom :=
      (isIso_iff_bijective ((forget (LieModCat.{w} R L)).map f)).mp inferInstance
    let e := LieModuleEquiv.ofBijective f.hom hbij
    have hIso : IsIso e.toLieModCatIso.hom := inferInstance
    have heq : e.toLieModCatIso.hom = f :=
      hom_ext_apply fun m ↦ LieModuleEquiv.ofBijective_apply f.hom hbij m
    rwa [heq] at hIso
/-- `forgetToModule R L` reflects isomorphisms. -/
instance instReflectsIsomorphismsForgetToModule :
    (forgetToModule.{w} R L).ReflectsIsomorphisms where
  reflects {_ _} f _ := by
    have : IsIso ((forget (LieModCat.{w} R L)).map f) :=
      inferInstanceAs (IsIso ((forget (ModuleCat.{w} R)).map ((forgetToModule.{w} R L).map f)))
    exact isIso_of_reflects_iso f (forget (LieModCat.{w} R L))
/-- A morphism in `LieModCat R L` is an isomorphism if and only if its underlying map is
bijective. -/
theorem isIso_iff_bijective {M N : LieModCat.{w} R L} (f : M ⟶ N) :
    IsIso f ↔ Function.Bijective f.hom := ConcreteCategory.isIso_iff_bijective f

/-- Zero morphism in `LieModCat R L`. -/
instance instZeroHom (M N : LieModCat.{w} R L) : Zero (M ⟶ N) := ⟨⟨0⟩⟩
/-- Pointwise addition of morphisms in `LieModCat R L`. -/
instance instAddHom (M N : LieModCat.{w} R L) : Add (M ⟶ N) := ⟨fun f g ↦ ⟨f.hom + g.hom⟩⟩
/-- Pointwise negation of morphisms in `LieModCat R L`. -/
instance instNegHom (M N : LieModCat.{w} R L) : Neg (M ⟶ N) := ⟨fun f ↦ ⟨-f.hom⟩⟩
/-- Pointwise subtraction of morphisms in `LieModCat R L`. -/
instance instSubHom (M N : LieModCat.{w} R L) : Sub (M ⟶ N) := ⟨fun f g ↦ ⟨f.hom - g.hom⟩⟩
/-- Scalar action of `S` on morphisms in `LieModCat R L` when `SMul S (M →ₗ⁅R,L⁆ N)`. -/
instance instSMulHom {S : Type*} (M N : LieModCat.{w} R L) [SMul S (M →ₗ⁅R,L⁆ N)] :
    SMul S (M ⟶ N) := ⟨fun c f ↦ ⟨c • f.hom⟩⟩
/-- Underlying `LieModuleHom` of the zero morphism. -/
@[simp, grind =] theorem hom_zero {M N : LieModCat.{w} R L} : (0 : M ⟶ N).hom = 0 := rfl
/-- Underlying `LieModuleHom` of a sum of morphisms. -/
@[simp, grind =] theorem hom_add {M N : LieModCat.{w} R L} (f g : M ⟶ N) :
    (f + g).hom = f.hom + g.hom := rfl
/-- Underlying `LieModuleHom` of a negated morphism. -/
@[simp, grind =] theorem hom_neg {M N : LieModCat.{w} R L} (f : M ⟶ N) : (-f).hom = -f.hom := rfl
/-- Underlying `LieModuleHom` of a difference of morphisms. -/
@[simp, grind =] theorem hom_sub {M N : LieModCat.{w} R L} (f g : M ⟶ N) :
    (f - g).hom = f.hom - g.hom := rfl
/-- Underlying `LieModuleHom` of a scalar multiple of a morphism. -/
@[simp, grind =] theorem hom_smul {S : Type*} {M N : LieModCat.{w} R L} [SMul S (M →ₗ⁅R,L⁆ N)]
    (c : S) (f : M ⟶ N) : (c • f).hom = c • f.hom := rfl

section OfHomLinear
variable {M N : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
/-- `ofHom` preserves `0`. -/
@[simp, grind =] theorem ofHom_zero : ofHom (0 : M →ₗ⁅R,L⁆ N) = 0 := rfl
/-- `ofHom` preserves addition. -/
@[simp, grind =] theorem ofHom_add (f g : M →ₗ⁅R,L⁆ N) : ofHom (f + g) = ofHom f + ofHom g := rfl
/-- `ofHom` preserves `R`-scalar multiplication. -/
@[simp, grind =] theorem ofHom_smul (c : R) (f : M →ₗ⁅R,L⁆ N) : ofHom (c • f) = c • ofHom f := rfl
end OfHomLinear

/-- Pointwise `AddCommGroup` structure on `M ⟶ N` in `LieModCat R L`. -/
instance instAddCommGroupHom (M N : LieModCat.{w} R L) : AddCommGroup (M ⟶ N) :=
  Function.Injective.addCommGroup Hom.hom hom_injective rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Pointwise `Module R` structure on `M ⟶ N` in `LieModCat R L`. -/
instance instModuleHom (M N : LieModCat.{w} R L) : Module R (M ⟶ N) :=
  Function.Injective.module R
    { toFun := Hom.hom, map_zero' := hom_zero, map_add' := hom_add }
    hom_injective (fun _ _ ↦ rfl)
/-- `R`-linear equivalence `(M ⟶ N) ≃ₗ[R] (M →ₗ⁅R,L⁆ N)` in `LieModCat R L`. -/
@[expose, simps!]
def homLinearEquiv {M N : LieModCat.{w} R L} : (M ⟶ N) ≃ₗ[R] (M →ₗ⁅R,L⁆ N) where
  toFun := Hom.hom
  invFun := ofHom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
/-- `LieModCat R L` is a preadditive category. -/
instance instPreadditive : Preadditive (LieModCat.{w} R L) where
  homGroup := instAddCommGroupHom
  add_comp _ _ _ f g h := hom_ext_apply fun m ↦ map_add h.hom (f.hom m) (g.hom m)
  comp_add _ _ _ _ _ _ := rfl
/-- `LieModCat R L` is an `R`-linear category. -/
instance instLinear : Linear R (LieModCat.{w} R L) where
  homModule := instModuleHom
  smul_comp _ _ _ c f g := hom_ext_apply fun m ↦ map_smul g.hom c (f.hom m)
  comp_smul _ _ _ _ _ _ := rfl
/-- `forgetToModule R L` is an additive functor. -/
instance instAdditiveForgetToModule : (forgetToModule.{w} R L).Additive where
  map_add := rfl
/-- `forgetToModule R L` is an `R`-linear functor. -/
instance instLinearForgetToModule : (forgetToModule.{w} R L).Linear R where
  map_smul _ _ := rfl

/-- Every subsingleton object in `LieModCat R L` is a zero object. -/
theorem isZero_of_subsingleton (M : LieModCat.{w} R L) [Subsingleton M] : IsZero M where
  unique_to _ := ⟨⟨(0 : M ⟶ _)⟩, fun f ↦ hom_ext_apply fun m ↦
    Subsingleton.elim m 0 ▸ map_zero f.hom⟩
  unique_from _ := ⟨⟨0⟩, fun _ ↦ hom_ext_apply fun _ ↦ Subsingleton.elim _ _⟩
/-- An object `M : LieModCat R L` is a zero object if and only if `Subsingleton M`. -/
theorem isZero_iff_subsingleton {M : LieModCat.{w} R L} : IsZero M ↔ Subsingleton M where
  mp h := subsingleton_of_forall_eq 0 fun m ↦ by
    have hid : (𝟙 M : M ⟶ M) = 0 := (IsZero.iff_id_eq_zero M).mp h
    simpa using congrArg (fun k : M ⟶ M ↦ k.hom m) hid
  mpr _ := isZero_of_subsingleton M
/-- `IsZero (of R L M)` is equivalent to `Subsingleton M`. -/
@[simp, grind =] theorem isZero_of_iff_subsingleton {M : Type w} [AddCommGroup M] [Module R M]
    [LieRingModule L M] [LieModule R L M] : IsZero (of R L M) ↔ Subsingleton M :=
  isZero_iff_subsingleton
/-- `LieModCat R L` has a zero object (`of R L PUnit`). -/
instance instHasZeroObject : HasZeroObject (LieModCat.{w} R L) :=
  ⟨⟨of R L PUnit.{w + 1}, isZero_of_subsingleton (of R L PUnit.{w + 1})⟩⟩

/-- A morphism `f : M ⟶ N` in `LieModCat R L` is a monomorphism if and only if `f.hom` is
injective, tested via the kernel `LieSubmodule` `f.hom.ker` in the same universe `w`. -/
theorem mono_iff_injective {M N : LieModCat.{w} R L} (f : M ⟶ N) :
    Mono f ↔ Function.Injective f.hom := by
  refine ⟨fun _ ↦ ?_, ConcreteCategory.mono_of_injective f⟩
  rw [← LieModuleHom.ker_eq_bot, eq_bot_iff]
  intro m hm
  have hcomp : ofHom f.hom.ker.incl ≫ f = (0 : of R L f.hom.ker ⟶ M) ≫ f :=
    hom_ext_apply fun _ ↦ by simp
  have hincl : ofHom f.hom.ker.incl = 0 := (cancel_mono f).mp hcomp
  have hm0 : (ofHom f.hom.ker.incl).hom ⟨m, hm⟩ = 0 := by rw [hincl]; rfl
  exact (LieSubmodule.mem_bot _).mpr hm0
/-- `forget (LieModCat R L)` preserves monomorphisms. -/
instance instPreservesMonomorphismsForget :
    (forget (LieModCat.{w} R L)).PreservesMonomorphisms where
  preserves f hf := (CategoryTheory.mono_iff_injective _).mpr ((mono_iff_injective f).mp hf)
/-- Any morphism in `LieModCat R L` with surjective underlying map is an epimorphism. -/
theorem epi_of_surjective {M N : LieModCat.{w} R L} (f : M ⟶ N)
    (hf : Function.Surjective f.hom) : Epi f :=
  ConcreteCategory.epi_of_surjective f hf
end MorphismsAndLinearity

/-! ### Small Limits in `LieModCat.{w} R L` -/

section Limits
variable {R : Type r} [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]
variable {J : Type w₁} [Category.{t} J] (F : J ⥤ LieModCat.{w} R L)

/-- Compatible families of a diagram `F : J ⥤ LieModCat.{w} R L` form a `LieSubmodule` of the
coordinatewise product `∀ j, F.obj j`. -/
@[expose] def sectionsLieSubmodule : LieSubmodule R L (∀ j, F.obj j) where
  carrier := {s : ∀ j, F.obj j | ∀ {j j' : J} (u : j ⟶ j'), (F.map u).hom (s j) = s j'}
  zero_mem' {_ _} u := map_zero (F.map u).hom
  add_mem' {x y} hx hy {_ _} u := by rw [Pi.add_apply, Pi.add_apply, map_add, hx u, hy u]
  smul_mem' c {x} hx {_ _} u := by rw [Pi.smul_apply, Pi.smul_apply, map_smul, hx u]
  lie_mem {x s} hs {j j'} u := by
    change (F.map u).hom ⁅x, s j⁆ = ⁅x, s j'⁆
    rw [LieModuleHom.map_lie, hs u]
/-- Underlying carrier set of `sectionsLieSubmodule F`. -/
theorem sectionsLieSubmodule_def :
    (sectionsLieSubmodule F : Set (∀ j, F.obj j)) =
      {s : ∀ j, F.obj j | ∀ {j j' : J} (u : j ⟶ j'), (F.map u).hom (s j) = s j'} := rfl
/-- Membership in `sectionsLieSubmodule F` is compatibility along all morphisms of `J`. -/
@[simp, grind =] theorem mem_sectionsLieSubmodule_iff {s : ∀ j, F.obj j} :
    s ∈ sectionsLieSubmodule F ↔
      ∀ {j j' : J} (u : j ⟶ j'), (F.map u).hom (s j) = s j' := Iff.rfl

section SmallSections
variable [Small.{w} (F ⋙ forget (LieModCat.{w} R L)).sections]

private def sectionsEquiv :
    sectionsLieSubmodule F ≃ (F ⋙ forget (LieModCat.{w} R L)).sections where
  toFun s := ⟨s.val, fun u ↦ s.prop u⟩
  invFun s := ⟨s.val, fun u ↦ s.prop u⟩
  left_inv _ := rfl
  right_inv _ := rfl
/-- `Small.{w}` instance on `sectionsLieSubmodule F` inherited from `(F ⋙ forget _).sections`. -/
instance instSmallSectionsLieSubmodule : Small.{w} (sectionsLieSubmodule F) :=
  small_map (sectionsEquiv F)
/-- Projection `Shrink.{w} (sectionsLieSubmodule F) →ₗ⁅R,L⁆ F.obj j` at `j : J`. -/
@[expose] noncomputable def limitπLieModuleHom (j : J) :
    Shrink.{w} (sectionsLieSubmodule F) →ₗ⁅R,L⁆ F.obj j where
  toLinearMap := ((LinearMap.proj j).comp (sectionsLieSubmodule F).subtype).comp
    (Shrink.linearEquiv R (sectionsLieSubmodule F)).toLinearMap
  map_lie' {_x _s} :=
    congrArg (fun (u : sectionsLieSubmodule F) ↦ u.val j)
      ((equivShrink (sectionsLieSubmodule F)).symm_apply_apply _)
/-- Pointwise evaluation of `limitπLieModuleHom F j`. -/
@[simp, grind =] theorem limitπLieModuleHom_apply (j : J)
    (s : Shrink.{w} (sectionsLieSubmodule F)) :
    limitπLieModuleHom F j s = ((equivShrink (sectionsLieSubmodule F)).symm s).val j := rfl
/-- Explicit small limit cone for `F : J ⥤ LieModCat.{w} R L` on
`Shrink.{w} (sectionsLieSubmodule F)`. -/
@[expose] noncomputable def limitCone : Cone F where
  pt := of R L (Shrink.{w} (sectionsLieSubmodule F))
  π :=
    { app := fun j ↦ ofHom (limitπLieModuleHom F j)
      naturality := fun _ _ u ↦ hom_ext_apply fun s ↦
        (((equivShrink (sectionsLieSubmodule F)).symm s).property u).symm }
/-- Cone point of `limitCone F`. -/
theorem limitCone_pt_def :
    (limitCone F).pt = of R L (Shrink.{w} (sectionsLieSubmodule F)) := rfl
/-- Projection component of `limitCone F` at `j : J`. -/
@[simp, grind =] theorem limitCone_π_app (j : J) :
    dsimp% (limitCone F).π.app j = ofHom (limitπLieModuleHom F j) := rfl

private def liftToSections (c : Cone F) : c.pt →ₗ⁅R,L⁆ sectionsLieSubmodule F where
  toFun z := ⟨fun j ↦ (c.π.app j).hom z, fun {_ _} u ↦
    DFunLike.congr_fun (congrArg Hom.hom (c.w u)) z⟩
  map_add' z₁ z₂ := Subtype.ext <| funext fun j ↦ map_add (c.π.app j).hom z₁ z₂
  map_smul' c₀ z := Subtype.ext <| funext fun j ↦ map_smul (c.π.app j).hom c₀ z
  map_lie' {x z} := Subtype.ext <| funext fun j ↦ (c.π.app j).hom.map_lie x z
/-- `limitCone F` is a limit cone in `LieModCat.{w} R L`. -/
noncomputable def limitConeIsLimit : IsLimit (limitCone F) where
  lift c := ofHom ((shrinkLieModuleEquiv R L (sectionsLieSubmodule F)).symm.toLieModuleHom.comp
    (liftToSections F c))
  fac c j := hom_ext_apply fun z ↦
    congrArg (fun (u : sectionsLieSubmodule F) ↦ u.val j)
      (Equiv.symm_apply_apply (equivShrink (sectionsLieSubmodule F)) (liftToSections F c z))
  uniq c _ hm := hom_ext_apply fun z ↦
    (equivShrink (sectionsLieSubmodule F)).symm.injective <|
      (Subtype.ext <| funext fun j ↦ DFunLike.congr_fun (congrArg Hom.hom (hm j)) z).trans
        (Equiv.symm_apply_apply (equivShrink (sectionsLieSubmodule F))
          (liftToSections F c z)).symm

private noncomputable def forgetIsLimit :
    IsLimit ((forget (LieModCat.{w} R L)).mapCone (limitCone F)) :=
  Nonempty.some <| (Types.isLimit_iff_bijective_sectionOfCone _).mpr
    ⟨fun _ _ hxy ↦ (equivShrink (sectionsLieSubmodule F)).symm.injective <|
        Subtype.ext <| funext fun j ↦ congrFun (congrArg Subtype.val hxy) j,
      fun s ↦ ⟨equivShrink (sectionsLieSubmodule F) ⟨s.val, s.property⟩,
        Subtype.ext <| funext fun j ↦
        congrArg (fun (u : sectionsLieSubmodule F) ↦ u.val j)
          (Equiv.symm_apply_apply (equivShrink (sectionsLieSubmodule F)) ⟨s.val, s.property⟩)⟩⟩
private def liftSectionsLinearMap (c : Cone (F ⋙ forgetToModule R L)) :
    c.pt →ₗ[R] sectionsLieSubmodule F where
  toFun z := ⟨fun j ↦ (c.π.app j).hom z, fun {_ _} u ↦
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (c.w u)) z⟩
  map_add' z₁ z₂ := Subtype.ext <| funext fun j ↦ map_add (c.π.app j).hom z₁ z₂
  map_smul' c₀ z := Subtype.ext <| funext fun j ↦ map_smul (c.π.app j).hom c₀ z
private noncomputable def forgetToModuleIsLimit :
    IsLimit ((forgetToModule R L).mapCone (limitCone F)) where
  lift c := ModuleCat.ofHom
    ((Shrink.linearEquiv R (sectionsLieSubmodule F)).symm.toLinearMap.comp
      (liftSectionsLinearMap F c))
  fac c j := ModuleCat.hom_ext <| LinearMap.ext fun z ↦
    congrArg (fun (u : sectionsLieSubmodule F) ↦ u.val j)
      (Equiv.symm_apply_apply (equivShrink (sectionsLieSubmodule F)) (liftSectionsLinearMap F c z))
  uniq c _ hm := ModuleCat.hom_ext <| LinearMap.ext fun z ↦
    (equivShrink (sectionsLieSubmodule F)).symm.injective <|
      (Subtype.ext <| funext fun j ↦
        DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (hm j)) z).trans
        (Equiv.symm_apply_apply (equivShrink (sectionsLieSubmodule F))
          (liftSectionsLinearMap F c z)).symm

/-- `F : J ⥤ LieModCat.{w} R L` has a limit whenever its section space is `w`-small. -/
instance instHasLimit : HasLimit F := HasLimit.mk ⟨limitCone F, limitConeIsLimit F⟩
/-- `forget (LieModCat.{w} R L)` preserves the limit of `F`. -/
instance instPreservesLimitForget : PreservesLimit F (forget (LieModCat.{w} R L)) :=
  preservesLimit_of_preserves_limit_cone (limitConeIsLimit F) (forgetIsLimit F)
/-- `forgetToModule R L` preserves the limit of `F`. -/
instance instPreservesLimitForgetToModule : PreservesLimit F (forgetToModule.{w} R L) :=
  preservesLimit_of_preserves_limit_cone (limitConeIsLimit F) (forgetToModuleIsLimit F)
end SmallSections

/-- `LieModCat.{w} R L` has all limits of `w`-small shape `J`. -/
instance instHasLimitsOfShape [Small.{w} J] : HasLimitsOfShape J (LieModCat.{w} R L) where
/-- `LieModCat.{w} R L` has all limits of size `{t, w₁}` whenever `UnivLE.{w₁, w}`. -/
instance instHasLimitsOfSize [UnivLE.{w₁, w}] : HasLimitsOfSize.{t, w₁} (LieModCat.{w} R L) where
  has_limits_of_shape _ := instHasLimitsOfShape
/-- `LieModCat.{w} R L` has all small limits (`HasLimits`). -/
instance instHasLimits : HasLimits (LieModCat.{w} R L) := instHasLimitsOfSize.{w, r, v, w, w}
/-- `forget (LieModCat.{w} R L)` preserves limits of `w`-small shape `J`. -/
instance instPreservesLimitsOfShapeForget [Small.{w} J] :
    PreservesLimitsOfShape J (forget (LieModCat.{w} R L)) where
/-- `forget (LieModCat.{w} R L)` preserves limits of size `{t, w₁}` whenever `UnivLE.{w₁, w}`. -/
instance instPreservesLimitsOfSizeForget [UnivLE.{w₁, w}] :
    PreservesLimitsOfSize.{t, w₁} (forget (LieModCat.{w} R L)) where
  preservesLimitsOfShape := instPreservesLimitsOfShapeForget
/-- `forget (LieModCat.{w} R L)` preserves all small limits. -/
instance instPreservesLimitsForget : PreservesLimits (forget (LieModCat.{w} R L)) :=
  instPreservesLimitsOfSizeForget.{w, r, v, w, w}
/-- `forgetToModule R L` preserves limits of `w`-small shape `J`. -/
instance instPreservesLimitsOfShapeForgetToModule [Small.{w} J] :
    PreservesLimitsOfShape J (forgetToModule.{w} R L) where
/-- `forgetToModule R L` preserves limits of size `{t, w₁}` whenever `UnivLE.{w₁, w}`. -/
instance instPreservesLimitsOfSizeForgetToModule [UnivLE.{w₁, w}] :
    PreservesLimitsOfSize.{t, w₁} (forgetToModule.{w} R L) where
  preservesLimitsOfShape := instPreservesLimitsOfShapeForgetToModule
/-- `forgetToModule R L` preserves all small limits. -/
instance instPreservesLimitsForgetToModule : PreservesLimits (forgetToModule.{w} R L) :=
  instPreservesLimitsOfSizeForgetToModule.{w, r, v, w, w}
/-- `forget (LieModCat.{w} R L)` reflects limits of every diagram `F`. -/
instance instReflectsLimitForget : ReflectsLimit F (forget (LieModCat.{w} R L)) where
  reflects {_} hc := ⟨by
    have hlim : HasLimit (F ⋙ forget (LieModCat.{w} R L)) := ⟨_, hc⟩
    have : Small.{w} (F ⋙ forget (LieModCat.{w} R L)).sections :=
      (Types.hasLimit_iff_small_sections (F ⋙ forget (LieModCat.{w} R L))).mp hlim
    have := reflectsLimit_of_reflectsIsomorphisms F (forget (LieModCat.{w} R L))
    exact isLimitOfReflects (forget (LieModCat.{w} R L)) hc⟩
/-- `forget (LieModCat.{w} R L)` reflects limits of every shape `J`. -/
instance instReflectsLimitsOfShapeForget :
    ReflectsLimitsOfShape J (forget (LieModCat.{w} R L)) where
/-- `forget (LieModCat.{w} R L)` reflects limits of arbitrary size. -/
instance instReflectsLimitsOfSizeForget :
    ReflectsLimitsOfSize.{t, w₁} (forget (LieModCat.{w} R L)) where
/-- `forget (LieModCat.{w} R L)` reflects all small limits. -/
instance instReflectsLimitsForget : ReflectsLimits (forget (LieModCat.{w} R L)) :=
  instReflectsLimitsOfSizeForget.{w, r, v, w, w}
/-- `forgetToModule R L` reflects limits of `w`-small shape `J`. -/
instance instReflectsLimitsOfShapeForgetToModule [Small.{w} J] :
    ReflectsLimitsOfShape J (forgetToModule.{w} R L) :=
  reflectsLimitsOfShape_of_reflectsIsomorphisms
/-- `forgetToModule R L` reflects limits of size `{t, w₁}` whenever `UnivLE.{w₁, w}`. -/
instance instReflectsLimitsOfSizeForgetToModule [UnivLE.{w₁, w}] :
    ReflectsLimitsOfSize.{t, w₁} (forgetToModule.{w} R L) where
  reflectsLimitsOfShape := instReflectsLimitsOfShapeForgetToModule
/-- `forgetToModule R L` reflects all small limits. -/
instance instReflectsLimitsForgetToModule : ReflectsLimits (forgetToModule.{w} R L) :=
  instReflectsLimitsOfSizeForgetToModule.{w, r, v, w, w}
end Limits

end CategoryTheory.LieModCat

/-! ### Section 2: Trivial Modules, Invariants/Coinvariants Adjunctions, Adjoint Object, and
Restriction along Lie Homomorphisms -/

/-- Pullback (restriction of scalars) type synonym equipping an `(R, L₂)`-Lie module `M` with the
induced `(R, L₁)`-Lie module action `⁅x, m⁆ := ⁅f x, m⁆` along a Lie algebra homomorphism
`f : L₁ →ₗ⁅R⁆ L₂`, avoiding typeclass diamonds when `L₁ = L₂`. -/
@[expose, nolint unusedArguments]
def LieModule.RestrictScalars {R : Type r} [CommRing R] {L₁ : Type v₁} {L₂ : Type v₂}
    [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂]
    (_f : L₁ →ₗ⁅R⁆ L₂) (M : Type w) : Type w := M

namespace LieModule.RestrictScalars
variable {R : Type r} [CommRing R] {L₁ : Type v₁} {L₂ : Type v₂}
  [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂]
  (f : L₁ →ₗ⁅R⁆ L₂) (M : Type w) [AddCommGroup M]

instance instAddCommGroup : AddCommGroup (LieModule.RestrictScalars f M) :=
  inferInstanceAs (AddCommGroup M)
instance instModule [Module R M] : Module R (LieModule.RestrictScalars f M) :=
  inferInstanceAs (Module R M)
instance instLieRingModule [LieRingModule L₂ M] :
    LieRingModule L₁ (LieModule.RestrictScalars f M) := LieRingModule.compLieHom M f
instance instLieModule [Module R M] [LieRingModule L₂ M] [LieModule R L₂ M] :
    LieModule R L₁ (LieModule.RestrictScalars f M) := LieModule.compLieHom M f

/-- Canonical `R`-linear equivalence `LieModule.RestrictScalars f M ≃ₗ[R] M`. -/
@[expose] def equiv [Module R M] : LieModule.RestrictScalars f M ≃ₗ[R] M := LinearEquiv.refl R M
/-- Equational unfolding of `LieModule.RestrictScalars.equiv`. -/
theorem equiv_def [Module R M] : equiv f M = LinearEquiv.refl R M := rfl
/-- Evaluation of `LieModule.RestrictScalars.equiv` on the bracket action `⁅x, m⁆ = ⁅f x, m⁆`. -/
@[simp, grind =] theorem equiv_lie [Module R M] [LieRingModule L₂ M] (x : L₁)
    (m : LieModule.RestrictScalars f M) : equiv f M ⁅x, m⁆ = ⁅f x, equiv f M m⁆ := rfl
/-- Evaluation of `(equiv f M).symm` on `⁅f x, m⁆`. -/
@[simp, grind =] theorem equiv_symm_lie [Module R M] [LieRingModule L₂ M] (x : L₁) (m : M) :
    (equiv f M).symm ⁅f x, m⁆ = ⁅x, (equiv f M).symm m⁆ := rfl

variable {M} in
/-- Promote `g : M →ₗ⁅R,L₂⁆ N` to `RestrictScalars f M →ₗ⁅R,L₁⁆ RestrictScalars f N`. -/
@[expose] def map {N : Type w} [Module R M] [LieRingModule L₂ M]
    [AddCommGroup N] [Module R N] [LieRingModule L₂ N]
    (g : M →ₗ⁅R,L₂⁆ N) : LieModule.RestrictScalars f M →ₗ⁅R,L₁⁆ LieModule.RestrictScalars f N where
  toLinearMap := ((equiv f N).symm.toLinearMap.comp g.toLinearMap).comp (equiv f M).toLinearMap
  map_lie' {x m} := g.map_lie (f x) (equiv f M m)
variable {M} in
/-- Pointwise evaluation of `LieModule.RestrictScalars.map`. -/
@[simp, grind =] theorem map_apply {N : Type w} [Module R M]
    [LieRingModule L₂ M] [AddCommGroup N] [Module R N] [LieRingModule L₂ N]
    (g : M →ₗ⁅R,L₂⁆ N) (m : LieModule.RestrictScalars f M) :
    map f g m = (equiv f N).symm (g (equiv f M m)) := rfl
end LieModule.RestrictScalars

namespace CategoryTheory.LieModCat
section AdjunctionsAndRestriction
variable (R : Type r) [CommRing R] (L : Type v) [LieRing L] [LieAlgebra R L]

/-- Equip an `R`-module `M` with the zero `L`-bracket as an object of `LieModCat.{w} R L`. -/
abbrev ofTrivial (M : Type w) [AddCommGroup M] [Module R M] : LieModCat.{w} R L :=
  of R L (TrivialLieModule R L M)
/-- Underlying carrier of `ofTrivial R L M`. -/
theorem coe_ofTrivial (M : Type w) [AddCommGroup M] [Module R M] :
    (ofTrivial R L M : Type w) = TrivialLieModule R L M := rfl

section TrivialHom
variable {M N : Type w} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
omit [LieAlgebra R L] in
/-- Promote `f : M →ₗ[R] N` to `TrivialLieModule R L M →ₗ⁅R,L⁆ TrivialLieModule R L N`. -/
@[expose] def trivialLieModuleHom (f : M →ₗ[R] N) :
    TrivialLieModule R L M →ₗ⁅R,L⁆ TrivialLieModule R L N where
  toLinearMap := ((TrivialLieModule.equiv R L N).symm.toLinearMap.comp f).comp
    (TrivialLieModule.equiv R L M).toLinearMap
  map_lie' := by simp [trivial_lie_zero]
omit [LieAlgebra R L] in
/-- Underlying `LinearMap` of `trivialLieModuleHom R L f`. -/
theorem trivialLieModuleHom_def (f : M →ₗ[R] N) : (trivialLieModuleHom R L f).toLinearMap =
    ((TrivialLieModule.equiv R L N).symm.toLinearMap.comp f).comp
      (TrivialLieModule.equiv R L M).toLinearMap := rfl
omit [LieAlgebra R L] in
/-- Pointwise evaluation of `trivialLieModuleHom R L f`. -/
@[simp, grind =] theorem trivialLieModuleHom_apply (f : M →ₗ[R] N) (m : TrivialLieModule R L M) :
    trivialLieModuleHom R L f m =
      (TrivialLieModule.equiv R L N).symm (f (TrivialLieModule.equiv R L M m)) := rfl
end TrivialHom

/-- Full and faithful functor `ModuleCat.{w} R ⥤ LieModCat.{w} R L` with zero `L`-action. -/
@[expose] def trivialFunctor : ModuleCat.{w} R ⥤ LieModCat.{w} R L where
  obj M := ofTrivial R L M
  map f := ofHom (trivialLieModuleHom R L f.hom)
/-- Equational unfolding of `trivialFunctor R L`. -/
theorem trivialFunctor_def : trivialFunctor.{w} R L =
    { obj := fun M ↦ ofTrivial R L M, map := fun f ↦ ofHom (trivialLieModuleHom R L f.hom) } := rfl
/-- Action of `trivialFunctor R L` on objects. -/
@[simp, grind =] theorem trivialFunctor_obj (M : ModuleCat.{w} R) :
    (trivialFunctor R L).obj M = ofTrivial R L M := rfl
/-- Action of `trivialFunctor R L` on morphisms. -/
@[simp, grind =] theorem trivialFunctor_map {M N : ModuleCat.{w} R} (f : M ⟶ N) :
    (trivialFunctor R L).map f = ofHom (trivialLieModuleHom R L f.hom) := rfl
/-- `trivialFunctor R L` is full. -/
instance instFullTrivialFunctor : (trivialFunctor.{w} R L).Full where
  map_surjective g := ⟨ModuleCat.ofHom g.hom.toLinearMap, rfl⟩
/-- `trivialFunctor R L` is faithful. -/
instance instFaithfulTrivialFunctor : (trivialFunctor.{w} R L).Faithful where
  map_injective h := ModuleCat.hom_ext <| LinearMap.ext fun m ↦
    congrArg (fun k : ofTrivial R L _ ⟶ _ ↦ k.hom ((TrivialLieModule.equiv R L _).symm m)) h
/-- `trivialFunctor R L` is a definitional section of `forgetToModule R L`. -/
@[simp, grind =] theorem trivialFunctor_comp_forgetToModule :
    trivialFunctor.{w} R L ⋙ forgetToModule.{w} R L = 𝟭 (ModuleCat.{w} R) := rfl

/-- `L`-invariants functor `LieModCat.{w} R L ⥤ ModuleCat.{w} R` (`maxTrivSubmodule R L M`). -/
@[expose] def invariantsFunctor : LieModCat.{w} R L ⥤ ModuleCat.{w} R where
  obj M := ModuleCat.of R (LieModule.maxTrivSubmodule R L M)
  map f := ModuleCat.ofHom (LieModule.maxTrivHom f.hom).toLinearMap
/-- Equational unfolding of `invariantsFunctor R L`. -/
theorem invariantsFunctor_def : invariantsFunctor.{w} R L =
    { obj := fun M ↦ ModuleCat.of R (LieModule.maxTrivSubmodule R L M)
      map := fun f ↦ ModuleCat.ofHom (LieModule.maxTrivHom f.hom).toLinearMap } := rfl
/-- Action of `invariantsFunctor R L` on objects. -/
@[simp, grind =] theorem invariantsFunctor_obj (M : LieModCat.{w} R L) :
    (invariantsFunctor R L).obj M = ModuleCat.of R (LieModule.maxTrivSubmodule R L M) := rfl
/-- Action of `invariantsFunctor R L` on morphisms. -/
@[simp, grind =] theorem invariantsFunctor_map_apply {M N : LieModCat.{w} R L} (f : M ⟶ N)
    (m : LieModule.maxTrivSubmodule R L M) :
    (ModuleCat.Hom.hom (A := ModuleCat.of R (LieModule.maxTrivSubmodule R L M))
      (B := ModuleCat.of R (LieModule.maxTrivSubmodule R L N))
      ((invariantsFunctor R L).map f) m).val = f.hom m.val := rfl

/-- Canonical adjunction `trivialFunctor R L ⊣ invariantsFunctor R L`. -/
def trivialInvariantsAdj : trivialFunctor.{w} R L ⊣ invariantsFunctor.{w} R L :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun V M ↦
        { toFun := fun g ↦
            let g' : TrivialLieModule R L V →ₗ⁅R,L⁆ M := g.hom
            ModuleCat.ofHom
              (LinearMap.codRestrict (LieModule.maxTrivSubmodule R L M).toSubmodule
                (g'.toLinearMap.comp (TrivialLieModule.equiv R L V).symm.toLinearMap)
                fun v ↦ (LieModule.mem_maxTrivSubmodule R L M _).mpr fun x ↦ by
                  change ⁅x, g' ((TrivialLieModule.equiv R L V).symm v)⁆ = 0
                  rw [← g'.map_lie, trivial_lie_zero, map_zero])
          invFun := fun h ↦
            let h' : V →ₗ[R] LieModule.maxTrivSubmodule R L M := h.hom
            ofHom
              { toLinearMap := ((LieModule.maxTrivSubmodule R L M).subtype.comp h').comp
                  (TrivialLieModule.equiv R L V).toLinearMap
                map_lie' := fun {x v} ↦ by
                  have hv : ⁅x, (h' (TrivialLieModule.equiv R L V v)).val⁆ = 0 :=
                    (h' (TrivialLieModule.equiv R L V v)).prop x
                  have hx : ((LieModule.maxTrivSubmodule R L M).subtype
                      (h' (TrivialLieModule.equiv R L V ⁅x, v⁆)) : M) = 0 := by
                    rw [trivial_lie_zero, map_zero, map_zero, map_zero]
                  exact hx.trans hv.symm }
          left_inv := fun _ ↦ hom_ext_apply fun _ ↦ rfl
          right_inv := fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ Subtype.ext rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ hom_ext_apply fun _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦
        ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ Subtype.ext rfl }
/-- Counit evaluation of `trivialInvariantsAdj R L` at `M` is `maxTrivSubmodule R L M ↪ M`. -/
@[simp, grind =] theorem trivialInvariantsAdj_counit_app_apply (M : LieModCat.{w} R L)
    (m : TrivialLieModule R L (LieModule.maxTrivSubmodule R L M)) :
    (Hom.hom (M := ofTrivial R L (LieModule.maxTrivSubmodule R L M)) (N := M)
      ((trivialInvariantsAdj R L).counit.app M) m : M) =
      (TrivialLieModule.equiv R L (LieModule.maxTrivSubmodule R L M) m).val := by
  simp [trivialInvariantsAdj, Adjunction.mkOfHomEquiv_counit_app]; rfl

/-- Coinvariant submodule `L M = ⁅⊤, ⊤⁆` of an `(R, L)`-Lie ring module `M`, as an `R`-submodule. -/
abbrev coinvariantSubmodule (M : Type w) [AddCommGroup M] [Module R M]
    [LieRingModule L M] : Submodule R M :=
  (⁅(⊤ : LieIdeal R L), (⊤ : LieSubmodule R L M)⁆ : LieSubmodule R L M).toSubmodule

/-- `L`-coinvariants functor `LieModCat.{w} R L ⥤ ModuleCat.{w} R` (`M ⧸ ⁅⊤, ⊤⁆`). -/
@[expose] def coinvariantsFunctor : LieModCat.{w} R L ⥤ ModuleCat.{w} R where
  obj M := ModuleCat.of R (M ⧸ coinvariantSubmodule R L M)
  map {M N} f := ModuleCat.ofHom <|
    Submodule.mapQ (coinvariantSubmodule R L M) (coinvariantSubmodule R L N) f.hom.toLinearMap <| by
      rw [← Submodule.map_le_iff_le_comap, coinvariantSubmodule,
        LieSubmodule.lieIdeal_oper_eq_linear_span, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩
      change f.hom ⁅(x : L), (m : M)⁆ ∈ coinvariantSubmodule R L N
      rw [f.hom.map_lie]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  map_id _ := ModuleCat.hom_ext <| Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ rfl
  map_comp _ _ := ModuleCat.hom_ext <| Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ rfl
/-- Action of `coinvariantsFunctor R L` on objects. -/
@[simp, grind =] theorem coinvariantsFunctor_obj (M : LieModCat.{w} R L) :
    (coinvariantsFunctor R L).obj M = ModuleCat.of R (M ⧸ coinvariantSubmodule R L M) := rfl
/-- Action of `coinvariantsFunctor R L` on quotient classes. -/
@[simp, grind =] theorem coinvariantsFunctor_map_mk {M N : LieModCat.{w} R L} (f : M ⟶ N)
    (m : M) :
    ModuleCat.Hom.hom (A := ModuleCat.of R (M ⧸ coinvariantSubmodule R L M))
      (B := ModuleCat.of R (N ⧸ coinvariantSubmodule R L N)) ((coinvariantsFunctor R L).map f)
      (Submodule.Quotient.mk (p := coinvariantSubmodule R L M) m) =
      Submodule.Quotient.mk (p := coinvariantSubmodule R L N) (f.hom m) := rfl

/-- Canonical adjunction `coinvariantsFunctor R L ⊣ trivialFunctor R L`: `(R, L)`-Lie module
morphisms `M ⟶ ofTrivial R L V` vanish on `⁅⊤, ⊤⁆` and factor uniquely through `M_L = M ⧸ ⁅⊤, ⊤⁆`,
completing the adjoint triple
`coinvariantsFunctor R L ⊣ trivialFunctor R L ⊣ invariantsFunctor R L`. -/
def coinvariantsTrivialAdj : coinvariantsFunctor.{w} R L ⊣ trivialFunctor.{w} R L :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M V ↦
        { toFun := fun h ↦
            let h' : (M ⧸ coinvariantSubmodule R L M) →ₗ[R] V := h.hom
            ofHom
              { toLinearMap := ((TrivialLieModule.equiv R L V).symm.toLinearMap.comp h').comp
                  (coinvariantSubmodule R L M).mkQ
                map_lie' := fun {x m} ↦ by
                  have hmem : ⁅x, m⁆ ∈ coinvariantSubmodule R L M :=
                    LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top m)
                  have hzero : (coinvariantSubmodule R L M).mkQ ⁅x, m⁆ = 0 :=
                    (Submodule.Quotient.mk_eq_zero _).mpr hmem
                  change (TrivialLieModule.equiv R L V).symm
                      (h' ((coinvariantSubmodule R L M).mkQ ⁅x, m⁆)) =
                    ⁅x, (TrivialLieModule.equiv R L V).symm
                      (h' ((coinvariantSubmodule R L M).mkQ m))⁆
                  rw [hzero, map_zero, map_zero, trivial_lie_zero] }
          invFun := fun g ↦
            let g' : M →ₗ⁅R,L⁆ TrivialLieModule R L V := g.hom
            ModuleCat.ofHom <|
              (coinvariantSubmodule R L M).liftQ
                ((TrivialLieModule.equiv R L V).toLinearMap.comp g'.toLinearMap) <| by
                  rw [coinvariantSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span,
                    Submodule.span_le]
                  rintro _ ⟨x, n, rfl⟩
                  change TrivialLieModule.equiv R L V (g' ⁅(x : L), (n : M)⁆) = 0
                  rw [g'.map_lie, trivial_lie_zero, map_zero]
          left_inv := fun _ ↦
            ModuleCat.hom_ext <| Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ rfl
          right_inv := fun _ ↦ hom_ext_apply fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦
        ModuleCat.hom_ext <| Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ hom_ext_apply fun _ ↦ rfl }
/-- Unit evaluation of `coinvariantsTrivialAdj R L` at `M` is `M → M ⧸ coinvariantSubmodule`. -/
@[simp, grind =] theorem coinvariantsTrivialAdj_unit_app_apply (M : LieModCat.{w} R L) (m : M) :
    TrivialLieModule.equiv R L (M ⧸ coinvariantSubmodule R L M)
      (Hom.hom (M := M) (N := ofTrivial R L (M ⧸ coinvariantSubmodule R L M))
        ((coinvariantsTrivialAdj R L).unit.app M) m) =
      Submodule.Quotient.mk (p := coinvariantSubmodule R L M) m := by
  simp [coinvariantsTrivialAdj, Adjunction.mkOfHomEquiv_unit_app]; rfl

/-- The Lie algebra `L` as an object of `LieModCat.{v} R L` via its adjoint action `⁅x, y⁆`. -/
abbrev adjoint : LieModCat.{v} R L := of R L L
/-- Underlying carrier of `adjoint R L` is `L`. -/
theorem coe_adjoint : (adjoint R L : Type v) = L := rfl

variable {L}

section RestrictFunctor
variable {L₁ : Type v₁} {L₂ : Type v₂} {L₃ : Type v₃}
  [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂] [LieRing L₃] [LieAlgebra R L₃]

/-- Restriction functor `LieModCat.{w} R L₂ ⥤ LieModCat.{w} R L₁` along `f : L₁ →ₗ⁅R⁆ L₂`. -/
@[expose] def restrictLie (f : L₁ →ₗ⁅R⁆ L₂) : LieModCat.{w} R L₂ ⥤ LieModCat.{w} R L₁ where
  obj M := of R L₁ (LieModule.RestrictScalars f M)
  map g := ofHom (LieModule.RestrictScalars.map f g.hom)
/-- Equational unfolding of `restrictLie R f`. -/
theorem restrictLie_def (f : L₁ →ₗ⁅R⁆ L₂) : restrictLie.{w} R f =
    { obj := fun M ↦ of R L₁ (LieModule.RestrictScalars f M)
      map := fun g ↦ ofHom (LieModule.RestrictScalars.map f g.hom) } := rfl
/-- Action of `restrictLie R f` on objects. -/
@[simp, grind =] theorem restrictLie_obj (f : L₁ →ₗ⁅R⁆ L₂) (M : LieModCat.{w} R L₂) :
    (restrictLie R f).obj M = of R L₁ (LieModule.RestrictScalars f M) := rfl
/-- Action of `restrictLie R f` on morphisms. -/
@[simp, grind =] theorem restrictLie_map (f : L₁ →ₗ⁅R⁆ L₂) {M N : LieModCat.{w} R L₂} (g : M ⟶ N) :
    (restrictLie R f).map g = ofHom (LieModule.RestrictScalars.map f g.hom) := rfl
/-- `restrictLie R f` is faithful. -/
instance instFaithfulRestrictLie (f : L₁ →ₗ⁅R⁆ L₂) : (restrictLie.{w} R f).Faithful where
  map_injective h := hom_ext_apply fun m ↦
    congrArg (fun k ↦ k.hom ((LieModule.RestrictScalars.equiv f _).symm m)) h
/-- `restrictLie R f` commutes definitionally (`rfl`) with `forgetToModule`. -/
@[simp, grind =] theorem restrictLie_comp_forgetToModule (f : L₁ →ₗ⁅R⁆ L₂) :
    restrictLie.{w} R f ⋙ forgetToModule.{w} R L₁ = forgetToModule.{w} R L₂ := rfl
/-- `restrictLie` along `g.comp f` agrees with composing `restrictLie R g` and `restrictLie R f`. -/
theorem restrictLie_comp (f : L₁ →ₗ⁅R⁆ L₂) (g : L₂ →ₗ⁅R⁆ L₃) :
    restrictLie.{w} R (g.comp f) = restrictLie.{w} R g ⋙ restrictLie.{w} R f := rfl
end RestrictFunctor
end AdjunctionsAndRestriction

/-! ### Section 3: Symmetric Monoidal Category Structure on `LieModCat.{u} R L` and Monoidal
Functors -/

section TensorEquivs
variable (R : Type r) [CommRing R] (L : Type v) [LieRing L] [LieAlgebra R L]
/-- `L`-equivariance of an `R`-linear map out of `M₁ ⊗[R] M₂` follows from pure tensors. -/
theorem linearMap_map_lie_of_tmul {M₁ : Type w₁} {M₂ : Type w₂} {Q : Type w₃}
    [AddCommGroup M₁] [Module R M₁] [LieRingModule L M₁] [LieModule R L M₁]
    [AddCommGroup M₂] [Module R M₂] [LieRingModule L M₂] [LieModule R L M₂]
    [AddCommGroup Q] [Module R Q] [LieRingModule L Q] [LieModule R L Q] (φ : M₁ ⊗[R] M₂ →ₗ[R] Q)
    (h : ∀ (x : L) (m₁ : M₁) (m₂ : M₂), φ ⁅x, m₁ ⊗ₜ[R] m₂⁆ = ⁅x, φ (m₁ ⊗ₜ[R] m₂)⁆)
    (x : L) (t : M₁ ⊗[R] M₂) : φ ⁅x, t⁆ = ⁅x, φ t⁆ := by
  have heq : φ.comp (LieModule.toEnd R L (M₁ ⊗[R] M₂) x) = (LieModule.toEnd R L Q x).comp φ := by
    ext m₁ m₂; exact h x m₁ m₂
  exact LinearMap.congr_fun heq t
section EquivDefs
variable {M : Type w₁} {N : Type w₂} {P : Type w₃}
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
  [AddCommGroup P] [Module R P] [LieRingModule L P] [LieModule R L P]
variable (M N P) in
/-- Associator `LieModuleEquiv` `(M ⊗[R] N) ⊗[R] P ≃ₗ⁅R,L⁆ M ⊗[R] (N ⊗[R] P)`. -/
@[expose] noncomputable def assocLie : (M ⊗[R] N) ⊗[R] P ≃ₗ⁅R,L⁆ M ⊗[R] (N ⊗[R] P) :=
  { TensorProduct.assoc R M N P with
    map_lie' := fun {x t} ↦ by
      have heq : (TensorProduct.assoc R M N P).toLinearMap.comp
          (LieModule.toEnd R L ((M ⊗[R] N) ⊗[R] P) x) =
          (LieModule.toEnd R L (M ⊗[R] (N ⊗[R] P)) x).comp
            (TensorProduct.assoc R M N P).toLinearMap := by
        ext m n p; simp [TensorProduct.add_tmul, TensorProduct.tmul_add, add_assoc]
      exact LinearMap.congr_fun heq t }
variable (M N P) in
/-- Equational unfolding of `assocLie`. -/
theorem assocLie_def : (assocLie R L M N P).toLinearEquiv = TensorProduct.assoc R M N P := rfl
/-- Evaluation of `assocLie` on a pure threefold tensor `(m ⊗ₜ n) ⊗ₜ p`. -/
@[simp, grind =] theorem assocLie_tmul (m : M) (n : N) (p : P) :
    assocLie R L M N P ((m ⊗ₜ[R] n) ⊗ₜ[R] p) = m ⊗ₜ[R] (n ⊗ₜ[R] p) := rfl
/-- Evaluation of `(assocLie R L M N P).symm` on `m ⊗ₜ (n ⊗ₜ p)`. -/
@[simp, grind =] theorem assocLie_symm_tmul (m : M) (n : N) (p : P) :
    (assocLie R L M N P).symm (m ⊗ₜ[R] (n ⊗ₜ[R] p)) = (m ⊗ₜ[R] n) ⊗ₜ[R] p := rfl
variable (M) in
/-- Left unitor `LieModuleEquiv` `TrivialLieModule R L R ⊗[R] M ≃ₗ⁅R,L⁆ M`. -/
@[expose] noncomputable def lidLie : TrivialLieModule R L R ⊗[R] M ≃ₗ⁅R,L⁆ M :=
  { (TensorProduct.congr (TrivialLieModule.equiv R L R) (LinearEquiv.refl R M)).trans
      (TensorProduct.lid R M) with
    map_lie' := fun {x t} ↦ linearMap_map_lie_of_tmul R L _
      (fun _ _ _ ↦ by simp [trivial_lie_zero]) x t }
variable (M) in
/-- Underlying `LinearEquiv` of `lidLie`. -/
theorem lidLie_def : (lidLie R L M).toLinearEquiv =
    (TensorProduct.congr (TrivialLieModule.equiv R L R) (LinearEquiv.refl R M)).trans
      (TensorProduct.lid R M) := rfl
/-- Evaluation of `lidLie` on a pure tensor `r ⊗ₜ m`. -/
@[simp, grind =] theorem lidLie_tmul (r : TrivialLieModule R L R) (m : M) :
    lidLie R L M (r ⊗ₜ[R] m) = TrivialLieModule.equiv R L R r • m := rfl
/-- Evaluation of `(lidLie R L M).symm` at `m : M`. -/
@[simp, grind =] theorem lidLie_symm_apply (m : M) :
    (lidLie R L M).symm m = (TrivialLieModule.equiv R L R).symm 1 ⊗ₜ[R] m := rfl
variable (M) in
/-- Right unitor `LieModuleEquiv` `M ⊗[R] TrivialLieModule R L R ≃ₗ⁅R,L⁆ M`. -/
@[expose] noncomputable def ridLie : M ⊗[R] TrivialLieModule R L R ≃ₗ⁅R,L⁆ M :=
  { (TensorProduct.congr (LinearEquiv.refl R M) (TrivialLieModule.equiv R L R)).trans
      (TensorProduct.rid R M) with
    map_lie' := fun {x t} ↦ linearMap_map_lie_of_tmul R L _
      (fun _ _ _ ↦ by simp [trivial_lie_zero]) x t }
variable (M) in
/-- Underlying `LinearEquiv` of `ridLie`. -/
theorem ridLie_def : (ridLie R L M).toLinearEquiv =
    (TensorProduct.congr (LinearEquiv.refl R M) (TrivialLieModule.equiv R L R)).trans
      (TensorProduct.rid R M) := rfl
/-- Evaluation of `ridLie` on a pure tensor `m ⊗ₜ r`. -/
@[simp, grind =] theorem ridLie_tmul (m : M) (r : TrivialLieModule R L R) :
    ridLie R L M (m ⊗ₜ[R] r) = TrivialLieModule.equiv R L R r • m := rfl
/-- Evaluation of `(ridLie R L M).symm` at `m : M`. -/
@[simp, grind =] theorem ridLie_symm_apply (m : M) :
    (ridLie R L M).symm m = m ⊗ₜ[R] (TrivialLieModule.equiv R L R).symm 1 := rfl
variable (M N) in
/-- Symmetric swap `LieModuleEquiv` `M ⊗[R] N ≃ₗ⁅R,L⁆ N ⊗[R] M`. -/
@[expose] noncomputable def commLie : M ⊗[R] N ≃ₗ⁅R,L⁆ N ⊗[R] M :=
  { TensorProduct.comm R M N with
    map_lie' := fun {x t} ↦ linearMap_map_lie_of_tmul R L _ (fun _ _ _ ↦ by simp [add_comm]) x t }
variable (M N) in
/-- Underlying `LinearEquiv` of `commLie`. -/
theorem commLie_def : (commLie R L M N).toLinearEquiv = TensorProduct.comm R M N := rfl
/-- Evaluation of `commLie` on a pure tensor `m ⊗ₜ n`. -/
@[simp, grind =] theorem commLie_tmul (m : M) (n : N) :
    commLie R L M N (m ⊗ₜ[R] n) = n ⊗ₜ[R] m := rfl
/-- Evaluation of `(commLie R L M N).symm` on `n ⊗ₜ m`. -/
@[simp, grind =] theorem commLie_symm_tmul (n : N) (m : M) :
    (commLie R L M N).symm (n ⊗ₜ[R] m) = m ⊗ₜ[R] n := rfl
end EquivDefs
end TensorEquivs

section Monoidal
variable {R : Type u} [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]

/-- Monoidal category data on `LieModCat.{u} R L` with Leibniz derivation tensor product
`of R L (M ⊗[R] N)` and trivial monoidal unit `ofTrivial R L R`. -/
@[simps -isSimp] noncomputable instance instMonoidalCategoryStruct :
    MonoidalCategoryStruct (LieModCat.{u} R L) where
  tensorObj M N := of R L (M ⊗[R] N)
  whiskerLeft M _ _ g := ofHom (TensorProduct.LieModule.map (1 : M →ₗ⁅R,L⁆ M) g.hom)
  whiskerRight f N := ofHom (TensorProduct.LieModule.map f.hom (1 : N →ₗ⁅R,L⁆ N))
  tensorHom f g := ofHom (TensorProduct.LieModule.map f.hom g.hom)
  tensorUnit := ofTrivial R L R
  associator M N P := (assocLie R L M N P).toLieModCatIso
  leftUnitor M := (lidLie R L M).toLieModCatIso
  rightUnitor M := (ridLie R L M).toLieModCatIso

variable (R L) in
/-- Inducing functor data witnessing that `forgetToModule R L : LieModCat.{u} R L ⥤ ModuleCat.{u} R`
strictly preserves all monoidal operations. -/
@[expose] noncomputable def inducingFunctorData :
    Monoidal.InducingFunctorData (forgetToModule.{u} R L) where
  μIso _ _ := Iso.refl _
  whiskerLeft_eq _ _ _ _ := ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ rfl
  whiskerRight_eq _ _ := ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ rfl
  tensorHom_eq _ _ := ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ rfl
  εIso := Iso.refl _
  associator_eq _ _ _ := ModuleCat.hom_ext <| TensorProduct.ext <| TensorProduct.ext <| by ext; rfl
  leftUnitor_eq _ := ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ rfl
  rightUnitor_eq _ := ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ rfl

/-- `MonoidalCategory` structure on `LieModCat.{u} R L` induced along `forgetToModule R L`. -/
noncomputable instance instMonoidalCategory : MonoidalCategory (LieModCat.{u} R L) :=
  Monoidal.induced (forgetToModule.{u} R L) (inducingFunctorData R L)
/-- `forgetToModule R L : LieModCat.{u} R L ⥤ ModuleCat.{u} R` is a strong monoidal functor. -/
noncomputable instance instMonoidalForgetToModule : (forgetToModule.{u} R L).Monoidal :=
  Monoidal.fromInducedMonoidal (forgetToModule.{u} R L) (inducingFunctorData R L)

/-- Morphisms out of `M ⊗ N` in `LieModCat.{u} R L` are determined on pure tensors `m ⊗ₜ[R] n`. -/
@[ext] theorem tensor_ext {M N P : LieModCat.{u} R L} {f g : M ⊗ N ⟶ P}
    (h : ∀ (m : M) (n : N), f.hom (m ⊗ₜ[R] n) = g.hom (m ⊗ₜ[R] n)) : f = g :=
  hom_ext <| LieModuleHom.ext <| LinearMap.congr_fun <| TensorProduct.ext' h
/-- Evaluation of `(f ⊗ₘ g).hom` on a pure tensor `m ⊗ₜ[R] n`. -/
@[simp, grind =] theorem tensorHom_tmul {M₁ N₁ M₂ N₂ : LieModCat.{u} R L}
    (f : M₁ ⟶ N₁) (g : M₂ ⟶ N₂) (m : M₁) (n : M₂) :
    (f ⊗ₘ g).hom (m ⊗ₜ[R] n) = f.hom m ⊗ₜ[R] g.hom n := rfl
/-- Evaluation of `(M ◁ g).hom` on a pure tensor `m ⊗ₜ[R] n`. -/
@[simp, grind =] theorem whiskerLeft_tmul (M : LieModCat.{u} R L) {N₁ N₂ : LieModCat.{u} R L}
    (g : N₁ ⟶ N₂) (m : M) (n : N₁) : (M ◁ g).hom (m ⊗ₜ[R] n) = m ⊗ₜ[R] g.hom n := rfl
/-- Evaluation of `(f ▷ N).hom` on a pure tensor `m ⊗ₜ[R] n`. -/
@[simp, grind =] theorem whiskerRight_tmul {M₁ M₂ : LieModCat.{u} R L} (f : M₁ ⟶ M₂)
    (N : LieModCat.{u} R L) (m : M₁) (n : N) : (f ▷ N).hom (m ⊗ₜ[R] n) = f.hom m ⊗ₜ[R] n := rfl
/-- Forward associator `(α_ M N P).hom` on a pure tensor `(m ⊗ₜ n) ⊗ₜ p`. -/
@[simp, grind =] theorem associator_hom_tmul (M N P : LieModCat.{u} R L) (m : M) (n : N) (p : P) :
    (α_ M N P).hom.hom ((m ⊗ₜ[R] n : (M ⊗ N : LieModCat.{u} R L)) ⊗ₜ[R] p) =
      m ⊗ₜ[R] (n ⊗ₜ[R] p : (N ⊗ P : LieModCat.{u} R L)) := rfl
/-- Inverse associator `(α_ M N P).inv` on a pure tensor `m ⊗ₜ (n ⊗ₜ p)`. -/
@[simp, grind =] theorem associator_inv_tmul (M N P : LieModCat.{u} R L) (m : M) (n : N) (p : P) :
    (α_ M N P).inv.hom (m ⊗ₜ[R] (n ⊗ₜ[R] p : (N ⊗ P : LieModCat.{u} R L))) =
      (m ⊗ₜ[R] n : (M ⊗ N : LieModCat.{u} R L)) ⊗ₜ[R] p := rfl
/-- Forward left unitor `(λ_ M).hom` on a pure tensor `r ⊗ₜ m`. -/
@[simp, grind =] theorem leftUnitor_hom_tmul (M : LieModCat.{u} R L)
    (r : (𝟙_ (LieModCat.{u} R L) : LieModCat.{u} R L)) (m : M) :
    (λ_ M).hom.hom (r ⊗ₜ[R] m) = TrivialLieModule.equiv R L R r • m := rfl
/-- Inverse left unitor `(λ_ M).inv` at `m : M`. -/
@[simp, grind =] theorem leftUnitor_inv_apply (M : LieModCat.{u} R L) (m : M) :
    (λ_ M).inv.hom m =
      ((TrivialLieModule.equiv R L R).symm 1 : (𝟙_ (LieModCat.{u} R L) : LieModCat.{u} R L)) ⊗ₜ[R]
        m := rfl
/-- Forward right unitor `(ρ_ M).hom` on a pure tensor `m ⊗ₜ r`. -/
@[simp, grind =] theorem rightUnitor_hom_tmul (M : LieModCat.{u} R L) (m : M)
    (r : (𝟙_ (LieModCat.{u} R L) : LieModCat.{u} R L)) :
    (ρ_ M).hom.hom (m ⊗ₜ[R] r) = TrivialLieModule.equiv R L R r • m := rfl
/-- Inverse right unitor `(ρ_ M).inv` at `m : M`. -/
@[simp, grind =] theorem rightUnitor_inv_apply (M : LieModCat.{u} R L) (m : M) :
    (ρ_ M).inv.hom m =
      m ⊗ₜ[R] ((TrivialLieModule.equiv R L R).symm 1 :
        (𝟙_ (LieModCat.{u} R L) : LieModCat.{u} R L)) := rfl

/-- `LieModCat.{u} R L` is a `MonoidalPreadditive` category. -/
instance instMonoidalPreadditive : MonoidalPreadditive (LieModCat.{u} R L) where
  whiskerLeft_zero := by intros; ext; simp
  zero_whiskerRight := by intros; ext; simp
  whiskerLeft_add := by intros; ext; simp [TensorProduct.tmul_add]
  add_whiskerRight := by intros; ext; simp [TensorProduct.add_tmul]
/-- `LieModCat.{u} R L` is an `R`-linear monoidal category (`MonoidalLinear R`). -/
instance instMonoidalLinear : MonoidalLinear R (LieModCat.{u} R L) where
  whiskerLeft_smul := by intros; ext; simp
  smul_whiskerRight := by
    intros; ext
    simp only [whiskerRight_tmul, hom_smul, smul_apply,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul]

/-- `BraidedCategory` structure on `LieModCat.{u} R L` given by the tensor swap `commLie`. -/
noncomputable instance instBraidedCategory : BraidedCategory (LieModCat.{u} R L) :=
  BraidedCategory.ofFaithful (forgetToModule.{u} R L)
    (fun M N ↦ (commLie R L M N).toLieModCatIso)
    (fun _ _ ↦ ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ rfl)
/-- `forgetToModule R L` is a braided monoidal functor. -/
noncomputable instance instBraidedForgetToModule : (forgetToModule.{u} R L).Braided where
  braided _ _ := ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ rfl
/-- `LieModCat.{u} R L` is a `SymmetricCategory` under the tensor swap braiding. -/
noncomputable instance instSymmetricCategory : SymmetricCategory (LieModCat.{u} R L) :=
  SymmetricCategory.ofFaithful (forgetToModule.{u} R L)
/-- Forward braiding `(β_ M N).hom` on a pure tensor `m ⊗ₜ[R] n`. -/
@[simp, grind =] theorem braiding_hom_tmul (M N : LieModCat.{u} R L) (m : M) (n : N) :
    (β_ M N).hom.hom (m ⊗ₜ[R] n) = n ⊗ₜ[R] m := rfl
/-- Inverse braiding `(β_ M N).inv` on a pure tensor `n ⊗ₜ[R] m`. -/
@[simp, grind =] theorem braiding_inv_tmul (M N : LieModCat.{u} R L) (n : N) (m : M) :
    (β_ M N).inv.hom (n ⊗ₜ[R] m) = m ⊗ₜ[R] n := rfl

variable (R L) in
/-- Canonical `LieModuleEquiv` identifying `TrivialLieModule R L V ⊗[R] TrivialLieModule R L W`
with `TrivialLieModule R L (V ⊗[R] W)` for `R`-modules `V` and `W`. -/
@[expose] noncomputable def trivialTensorEquiv (V W : Type u) [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] :
    TrivialLieModule R L V ⊗[R] TrivialLieModule R L W ≃ₗ⁅R,L⁆ TrivialLieModule R L (V ⊗[R] W) :=
  { (TensorProduct.congr (TrivialLieModule.equiv R L V) (TrivialLieModule.equiv R L W)).trans
      (TrivialLieModule.equiv R L (V ⊗[R] W)).symm with
    map_lie' := fun {x t} ↦ linearMap_map_lie_of_tmul R L _
      (fun _ _ _ ↦ by simp [trivial_lie_zero]) x t }
/-- Evaluation of `trivialTensorEquiv` on a pure tensor `v ⊗ₜ w`. -/
@[simp, grind =] theorem trivialTensorEquiv_tmul {V W : Type u} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (v : TrivialLieModule R L V) (w : TrivialLieModule R L W) :
    trivialTensorEquiv R L V W (v ⊗ₜ[R] w) =
      (TrivialLieModule.equiv R L (V ⊗[R] W)).symm
        (TrivialLieModule.equiv R L V v ⊗ₜ[R] TrivialLieModule.equiv R L W w) := rfl
variable (R L) in
/-- `trivialFunctor R L : ModuleCat.{u} R ⥤ LieModCat.{u} R L` is a strong monoidal functor. -/
noncomputable instance instMonoidalTrivialFunctor : (trivialFunctor.{u} R L).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun V W ↦ (trivialTensorEquiv R L V W).toLieModCatIso
      μIso_hom_natural_left := fun _ _ ↦ (forgetToModule.{u} R L).map_injective <|
        ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ rfl
      μIso_hom_natural_right := fun _ _ ↦ (forgetToModule.{u} R L).map_injective <|
        ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ rfl
      associativity := fun _ _ _ ↦ (forgetToModule.{u} R L).map_injective <|
        ModuleCat.hom_ext <| TensorProduct.ext <| TensorProduct.ext <| by ext; rfl
      left_unitality := fun _ ↦ (forgetToModule.{u} R L).map_injective <|
        ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ rfl
      right_unitality := fun _ ↦ (forgetToModule.{u} R L).map_injective <|
        ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ rfl }
variable (R L) in
/-- `trivialFunctor R L` is a braided (hence symmetric) monoidal functor. -/
noncomputable instance instBraidedTrivialFunctor : (trivialFunctor.{u} R L).Braided where
  braided _ _ := (forgetToModule.{u} R L).map_injective <|
    ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ rfl

section RestrictMonoidal
variable {L₁ : Type v₁} {L₂ : Type v₂} [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂]
  (f : L₁ →ₗ⁅R⁆ L₂)
/-- Canonical `LieModuleEquiv` identifying
`LieModule.RestrictScalars f M ⊗[R] LieModule.RestrictScalars f N` with
`LieModule.RestrictScalars f (M ⊗[R] N)` along `f : L₁ →ₗ⁅R⁆ L₂`. -/
@[expose] noncomputable def restrictLieTensorEquiv (M N : Type u)
    [AddCommGroup M] [Module R M] [LieRingModule L₂ M] [LieModule R L₂ M]
    [AddCommGroup N] [Module R N] [LieRingModule L₂ N] [LieModule R L₂ N] :
    LieModule.RestrictScalars f M ⊗[R] LieModule.RestrictScalars f N ≃ₗ⁅R,L₁⁆
      LieModule.RestrictScalars f (M ⊗[R] N) :=
  { (TensorProduct.congr (LieModule.RestrictScalars.equiv f M)
      (LieModule.RestrictScalars.equiv f N)).trans
      (LieModule.RestrictScalars.equiv f (M ⊗[R] N)).symm with
    map_lie' := fun {x t} ↦ linearMap_map_lie_of_tmul R L₁ _
      (fun _ _ _ ↦ by
        simp only [TensorProduct.LieModule.lie_tmul_right, map_add]
        rfl) x t }
/-- Evaluation of `restrictLieTensorEquiv` on a pure tensor `m ⊗ₜ n`. -/
@[simp, grind =] theorem restrictLieTensorEquiv_tmul {M N : Type u}
    [AddCommGroup M] [Module R M] [LieRingModule L₂ M] [LieModule R L₂ M]
    [AddCommGroup N] [Module R N] [LieRingModule L₂ N] [LieModule R L₂ N]
    (m : LieModule.RestrictScalars f M) (n : LieModule.RestrictScalars f N) :
    restrictLieTensorEquiv f M N (m ⊗ₜ[R] n) =
      (LieModule.RestrictScalars.equiv f (M ⊗[R] N)).symm
        (LieModule.RestrictScalars.equiv f M m ⊗ₜ[R] LieModule.RestrictScalars.equiv f N n) := rfl

/-- Canonical `LieModuleEquiv` identifying `TrivialLieModule R L₁ R` with
`LieModule.RestrictScalars f (TrivialLieModule R L₂ R)` along `f : L₁ →ₗ⁅R⁆ L₂`. -/
@[expose] def restrictLieUnitEquiv :
    TrivialLieModule R L₁ R ≃ₗ⁅R,L₁⁆ LieModule.RestrictScalars f (TrivialLieModule R L₂ R) :=
  { (TrivialLieModule.equiv R L₁ R).trans
      ((TrivialLieModule.equiv R L₂ R).symm.trans
        (LieModule.RestrictScalars.equiv f (TrivialLieModule R L₂ R)).symm) with
    map_lie' := fun {x r} ↦ by
      have h1 : ⁅x, r⁆ = 0 := trivial_lie_zero L₁ (TrivialLieModule R L₁ R) x r
      have h2 : ⁅f x, (TrivialLieModule.equiv R L₂ R).symm
          (TrivialLieModule.equiv R L₁ R r)⁆ = 0 :=
        trivial_lie_zero L₂ (TrivialLieModule R L₂ R) (f x) _
      change (LieModule.RestrictScalars.equiv f (TrivialLieModule R L₂ R)).symm
          ((TrivialLieModule.equiv R L₂ R).symm (TrivialLieModule.equiv R L₁ R ⁅x, r⁆)) =
        (LieModule.RestrictScalars.equiv f (TrivialLieModule R L₂ R)).symm
          ⁅f x, (TrivialLieModule.equiv R L₂ R).symm (TrivialLieModule.equiv R L₁ R r)⁆
      rw [h1, h2, LinearEquiv.map_zero, LinearEquiv.map_zero] }
/-- Evaluation of `restrictLieUnitEquiv` on `r : TrivialLieModule R L₁ R`. -/
@[simp, grind =] theorem restrictLieUnitEquiv_apply (r : TrivialLieModule R L₁ R) :
    restrictLieUnitEquiv f r =
      (LieModule.RestrictScalars.equiv f (TrivialLieModule R L₂ R)).symm
        ((TrivialLieModule.equiv R L₂ R).symm (TrivialLieModule.equiv R L₁ R r)) := rfl

/-- `restrictLie R f : LieModCat.{u} R L₂ ⥤ LieModCat.{u} R L₁` is a strong monoidal functor. -/
noncomputable instance instMonoidalRestrictLie : (restrictLie.{u} R f).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (restrictLieUnitEquiv f).toLieModCatIso
      μIso := fun M N ↦ (restrictLieTensorEquiv f M N).toLieModCatIso
      μIso_hom_natural_left := fun _ _ ↦ (forgetToModule.{u} R L₁).map_injective <|
        ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ rfl
      μIso_hom_natural_right := fun _ _ ↦ (forgetToModule.{u} R L₁).map_injective <|
        ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ rfl
      associativity := fun _ _ _ ↦ (forgetToModule.{u} R L₁).map_injective <|
        ModuleCat.hom_ext <| TensorProduct.ext <| TensorProduct.ext <| by ext; rfl
      left_unitality := fun _ ↦ (forgetToModule.{u} R L₁).map_injective <|
        ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ rfl
      right_unitality := fun _ ↦ (forgetToModule.{u} R L₁).map_injective <|
        ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ rfl }
/-- `restrictLie R f` is a braided (hence symmetric) monoidal functor. -/
noncomputable instance instBraidedRestrictLie : (restrictLie.{u} R f).Braided where
  braided _ _ := (forgetToModule.{u} R L₁).map_injective <|
    ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ rfl
end RestrictMonoidal
end Monoidal

/-! ### Section 4: Nontriviality and Heisenberg Functor-Separation Witnesses (`[Nontrivial R]`) -/

section Witnesses
variable (R : Type u) [CommRing R]

/-- Over a nontrivial commutative ring `R`, `ofTrivial R L R` is nontrivial and satisfies
`LieModule.IsTrivial L (ofTrivial R L R)` (positive witness for trivial Lie modules). -/
theorem nontrivial_ofTrivial_self [Nontrivial R] (L : Type v) [LieRing L] [LieAlgebra R L] :
    Nontrivial (ofTrivial R L R) :=
  (TrivialLieModule.equiv R L R).toEquiv.nontrivial
/-- Over `[Nontrivial R]`, the monoidal unit `𝟙_ (LieModCat.{u} R L)` is not a zero object. -/
theorem not_isZero_tensorUnit [Nontrivial R] (L : Type v) [LieRing L] [LieAlgebra R L] :
    ¬ IsZero (𝟙_ (LieModCat.{u} R L)) := by
  rw [isZero_iff_subsingleton]
  exact not_subsingleton_iff_nontrivial.mpr (nontrivial_ofTrivial_self R L)
/-- Over `[Nontrivial R]`, `adjoint R (TauCeti.heisenberg R)` is nonzero (`¬ IsZero`). -/
theorem not_isZero_adjoint_heisenberg [Nontrivial R] :
    ¬ IsZero (adjoint R (TauCeti.heisenberg R)) := by
  rw [isZero_iff_subsingleton]
  exact fun _ ↦ TauCeti.heisenbergZ_ne_zero (R := R) (Subsingleton.elim _ _)
/-- Over `[Nontrivial R]`, `adjoint R (TauCeti.heisenberg R)` is NOT a trivial Lie module. -/
theorem not_isTrivial_adjoint_heisenberg [Nontrivial R] :
    ¬ LieModule.IsTrivial (TauCeti.heisenberg R) (adjoint R (TauCeti.heisenberg R)) :=
  TauCeti.not_isLieAbelian_heisenberg (R := R)

/-- Over `[Nontrivial R]`, `adjoint R (TauCeti.heisenberg R)` does not lie in the essential image
of `trivialFunctor`. -/
theorem isEmpty_adjoint_heisenberg_iso_trivialFunctor [Nontrivial R] (V : ModuleCat.{u} R) :
    IsEmpty (adjoint R (TauCeti.heisenberg R) ≅
      (trivialFunctor R (TauCeti.heisenberg R)).obj V) :=
  ⟨fun i ↦ not_isTrivial_adjoint_heisenberg R
    { trivial := fun x y ↦ by
        let e : TauCeti.heisenberg R ≃ₗ⁅R,TauCeti.heisenberg R⁆
            TrivialLieModule R (TauCeti.heisenberg R) V := i.toLieModuleEquiv
        exact e.injective ((e.toLieModuleHom.map_lie x y).trans
          ((trivial_lie_zero _ _ x (e y)).trans (map_zero e).symm)) }⟩

/-- Explicit `R`-linear equivalence identifying the `heisenberg R`-invariants of
`adjoint R (TauCeti.heisenberg R)` (its center `R ∙ z`) with `R`. -/
def invariantsAdjointHeisenbergLinearEquiv :
    LieModule.maxTrivSubmodule R (TauCeti.heisenberg R) (TauCeti.heisenberg R) ≃ₗ[R] R :=
  let Zsub := LieModule.maxTrivSubmodule R (TauCeti.heisenberg R) (TauCeti.heisenberg R)
  let πZ : Zsub →ₗ[R] R :=
    (LinearMap.proj 2).comp ((TauCeti.heisenbergEquivFun R).toLinearMap.comp Zsub.subtype)
  let ιZ : R →ₗ[R] Zsub :=
    LinearMap.codRestrict Zsub.toSubmodule
      (LinearMap.toSpanSingleton R (TauCeti.heisenberg R) (TauCeti.heisenbergZ R))
      fun c ↦ (LieModule.mem_maxTrivSubmodule R _ _ _).mpr fun x ↦ by simp
  LinearEquiv.ofLinearMap πZ ιZ
    (LinearMap.ext fun c ↦ by
      have hcz : c • TauCeti.heisenbergZ R = (TauCeti.heisenbergEquivFun R).symm ![0, 0, c] := by
        simp [TauCeti.heisenbergEquivFun_symm_apply]
      change TauCeti.heisenbergEquivFun R (c • TauCeti.heisenbergZ R) 2 = c
      rw [hcz, LinearEquiv.apply_symm_apply]; rfl)
    (LinearMap.ext fun A ↦ Subtype.ext <| by
      have hmem : A.val ∈ R ∙ TauCeti.heisenbergZ R := by
        rw [← TauCeti.center_heisenberg_toSubmodule_eq_span_heisenbergZ]; exact A.prop
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      have hcz : c • TauCeti.heisenbergZ R = (TauCeti.heisenbergEquivFun R).symm ![0, 0, c] := by
        simp [TauCeti.heisenbergEquivFun_symm_apply]
      have hval : (![0, 0, c] : Fin 3 → R) 2 = c := rfl
      change (TauCeti.heisenbergEquivFun R A.val 2) • TauCeti.heisenbergZ R = A.val
      rw [← hc, hcz, LinearEquiv.apply_symm_apply, hval]
      exact hcz)

/-- The coinvariant submodule of `adjoint R (heisenberg R)` equals `R ∙ heisenbergZ R`. -/
theorem coinvariantSubmodule_adjoint_heisenberg :
    coinvariantSubmodule R (TauCeti.heisenberg R) (TauCeti.heisenberg R) =
      R ∙ TauCeti.heisenbergZ R := by
  have h1 : (LieModule.lowerCentralSeries R (TauCeti.heisenberg R)
      (TauCeti.heisenberg R) 1).toSubmodule =
      coinvariantSubmodule R (TauCeti.heisenberg R) (TauCeti.heisenberg R) := by
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
  exact h1.symm.trans (TauCeti.lowerCentralSeries_heisenberg_one_toSubmodule_eq_span_heisenbergZ R)

/-- Explicit `R`-linear equivalence identifying the `heisenberg R`-coinvariants quotient
`heisenberg R ⧸ coinvariantSubmodule R (heisenberg R) (heisenberg R)` with `R × R`. -/
def coinvariantsAdjointHeisenbergLinearEquiv :
    (TauCeti.heisenberg R ⧸
      coinvariantSubmodule R (TauCeti.heisenberg R) (TauCeti.heisenberg R)) ≃ₗ[R] R × R := by
  let πXY : TauCeti.heisenberg R →ₗ[R] R × R :=
    ((LinearMap.proj 0).prod (LinearMap.proj 1)).comp (TauCeti.heisenbergEquivFun R).toLinearMap
  let σXY : R × R →ₗ[R] TauCeti.heisenberg R :=
    (LinearMap.toSpanSingleton R _ (TauCeti.heisenbergX R)).comp (LinearMap.fst R R R) +
      (LinearMap.toSpanSingleton R _ (TauCeti.heisenbergY R)).comp (LinearMap.snd R R R)
  have hP : coinvariantSubmodule R (TauCeti.heisenberg R) (TauCeti.heisenberg R) ≤
      LinearMap.ker πXY := by
    rw [coinvariantSubmodule_adjoint_heisenberg R, Submodule.span_singleton_le_iff_mem,
      LinearMap.mem_ker]
    have hz : TauCeti.heisenbergZ R = (TauCeti.heisenbergEquivFun R).symm ![0, 0, 1] := by
      simp [TauCeti.heisenbergEquivFun_symm_apply]
    change πXY (TauCeti.heisenbergZ R) = 0
    rw [hz]; dsimp [πXY]; rw [LinearEquiv.apply_symm_apply]; rfl
  refine LinearEquiv.ofLinearMap
    ((coinvariantSubmodule R (TauCeti.heisenberg R) (TauCeti.heisenberg R)).liftQ πXY hP)
    ((coinvariantSubmodule R (TauCeti.heisenberg R) (TauCeti.heisenberg R)).mkQ.comp σXY) ?_ ?_
  · refine LinearMap.ext fun ⟨a, b⟩ ↦ ?_
    have hab : a • TauCeti.heisenbergX R + b • TauCeti.heisenbergY R =
        (TauCeti.heisenbergEquivFun R).symm ![a, b, 0] := by
      simp [TauCeti.heisenbergEquivFun_symm_apply]
    change πXY (a • TauCeti.heisenbergX R + b • TauCeti.heisenbergY R) = (a, b)
    rw [hab]; dsimp [πXY]; rw [LinearEquiv.apply_symm_apply]; rfl
  · refine Submodule.linearMap_qext _ <| LinearMap.ext fun A ↦ ?_
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
      LinearMap.id_apply, Submodule.Quotient.eq]
    rw [coinvariantSubmodule_adjoint_heisenberg R, Submodule.mem_span_singleton]
    set v := TauCeti.heisenbergEquivFun R A
    refine ⟨-(v 2), ?_⟩
    have hxy : v 0 • TauCeti.heisenbergX R + v 1 • TauCeti.heisenbergY R =
        (TauCeti.heisenbergEquivFun R).symm ![v 0, v 1, 0] := by
      simp [TauCeti.heisenbergEquivFun_symm_apply]
    have hz : -(v 2) • TauCeti.heisenbergZ R =
        (TauCeti.heisenbergEquivFun R).symm ![0, 0, -(v 2)] := by
      simp [TauCeti.heisenbergEquivFun_symm_apply]
    change -(v 2) • TauCeti.heisenbergZ R =
      (v 0 • TauCeti.heisenbergX R + v 1 • TauCeti.heisenbergY R) - A
    apply (TauCeti.heisenbergEquivFun R).injective
    rw [hz, hxy, map_sub, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    change (![0, 0, -(v 2)] : Fin 3 → R) = ![v 0, v 1, 0] - v
    funext i
    exact Fin.cases (sub_self (v 0)).symm (fun j ↦ Fin.cases (sub_self (v 1)).symm
      (fun k ↦ Fin.cases (zero_sub (v 2)).symm (fun l ↦ l.elim0) k) j) i

/-- Over `[Nontrivial R]`, the invariants of `adjoint R (heisenberg R)` form a nonzero module. -/
theorem not_isZero_invariants_adjoint_heisenberg [Nontrivial R] :
    ¬ IsZero ((invariantsFunctor R (TauCeti.heisenberg R)).obj
      (adjoint R (TauCeti.heisenberg R))) := by
  rw [invariantsFunctor_obj, ModuleCat.isZero_of_iff_subsingleton]
  exact not_subsingleton_iff_nontrivial.mpr
    (invariantsAdjointHeisenbergLinearEquiv R).toEquiv.nontrivial
/-- Over `[Nontrivial R]`, the coinvariants of `adjoint R (heisenberg R)` form a nonzero module. -/
theorem not_isZero_coinvariants_adjoint_heisenberg [Nontrivial R] :
    ¬ IsZero ((coinvariantsFunctor R (TauCeti.heisenberg R)).obj
      (adjoint R (TauCeti.heisenberg R))) := by
  rw [coinvariantsFunctor_obj, ModuleCat.isZero_of_iff_subsingleton]
  exact not_subsingleton_iff_nontrivial.mpr
    (coinvariantsAdjointHeisenbergLinearEquiv R).toEquiv.nontrivial
/-- Over `[Nontrivial R]`, the counit of `trivialInvariantsAdj` at `adjoint R (heisenberg R)` is
NOT an isomorphism. -/
theorem not_isIso_trivialInvariantsAdj_counit_heisenberg [Nontrivial R] :
    ¬ IsIso ((trivialInvariantsAdj R (TauCeti.heisenberg R)).counit.app
      (adjoint R (TauCeti.heisenberg R))) := fun _ ↦
  (isEmpty_adjoint_heisenberg_iso_trivialFunctor R _).false
    (asIso ((trivialInvariantsAdj R (TauCeti.heisenberg R)).counit.app
      (adjoint R (TauCeti.heisenberg R)))).symm
/-- Over `[Nontrivial R]`, the unit of `coinvariantsTrivialAdj` at `adjoint R (heisenberg R)` is
NOT an isomorphism. -/
theorem not_isIso_coinvariantsTrivialAdj_unit_heisenberg [Nontrivial R] :
    ¬ IsIso ((coinvariantsTrivialAdj R (TauCeti.heisenberg R)).unit.app
      (adjoint R (TauCeti.heisenberg R))) := fun _ ↦
  (isEmpty_adjoint_heisenberg_iso_trivialFunctor R _).false
    (asIso ((coinvariantsTrivialAdj R (TauCeti.heisenberg R)).unit.app
      (adjoint R (TauCeti.heisenberg R))))
/-- Over `[Nontrivial R]`, the invariants (rank `1`) and underlying module (rank `3`) of
`adjoint R (TauCeti.heisenberg R)` are not isomorphic in `ModuleCat.{u} R`. -/
theorem isEmpty_invariants_iso_forgetToModule_heisenberg [Nontrivial R] :
    IsEmpty ((invariantsFunctor R (TauCeti.heisenberg R)).obj (adjoint R (TauCeti.heisenberg R)) ≅
      (forgetToModule R (TauCeti.heisenberg R)).obj (adjoint R (TauCeti.heisenberg R))) :=
  ⟨fun e ↦ by
    let e' : R ≃ₗ[R] TauCeti.heisenberg R :=
      (invariantsAdjointHeisenbergLinearEquiv R).symm.trans e.toLinearEquiv
    have h := e'.finrank_eq
    rw [Module.finrank_self, TauCeti.finrank_heisenberg] at h; omega⟩
/-- Over `[Nontrivial R]`, the coinvariants (rank `2`) and underlying module (rank `3`) of
`adjoint R (TauCeti.heisenberg R)` are not isomorphic in `ModuleCat.{u} R`. -/
theorem isEmpty_coinvariants_iso_forgetToModule_heisenberg [Nontrivial R] :
    IsEmpty ((coinvariantsFunctor R (TauCeti.heisenberg R)).obj
      (adjoint R (TauCeti.heisenberg R)) ≅
      (forgetToModule R (TauCeti.heisenberg R)).obj (adjoint R (TauCeti.heisenberg R))) :=
  ⟨fun e ↦ by
    let e' : (R × R) ≃ₗ[R] TauCeti.heisenberg R :=
      (coinvariantsAdjointHeisenbergLinearEquiv R).symm.trans e.toLinearEquiv
    have h := e'.finrank_eq
    rw [Module.finrank_prod, Module.finrank_self, TauCeti.finrank_heisenberg] at h; omega⟩
/-- Over `[Nontrivial R]`, the invariants (rank `1`) and coinvariants (rank `2`) of
`adjoint R (TauCeti.heisenberg R)` are not isomorphic in `ModuleCat.{u} R`. -/
theorem isEmpty_invariants_iso_coinvariants_heisenberg [Nontrivial R] :
    IsEmpty ((invariantsFunctor R (TauCeti.heisenberg R)).obj (adjoint R (TauCeti.heisenberg R)) ≅
      (coinvariantsFunctor R (TauCeti.heisenberg R)).obj (adjoint R (TauCeti.heisenberg R))) :=
  ⟨fun e ↦ by
    let e' : R ≃ₗ[R] (R × R) := (invariantsAdjointHeisenbergLinearEquiv R).symm.trans
      (e.toLinearEquiv.trans (coinvariantsAdjointHeisenbergLinearEquiv R))
    have h := e'.finrank_eq
    rw [Module.finrank_self, Module.finrank_prod, Module.finrank_self] at h; omega⟩
end Witnesses

end CategoryTheory.LieModCat
