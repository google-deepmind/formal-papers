module

public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.CategoryTheory.CodiscreteCategory
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Tactic.TFAE
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Pseudofunctor
public import TauCeti.CategoryTheory.Bicategory.Biequivalence
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# Internal Equivalences, Two-Out-of-Six, and the Classifying Category of a Bicategory

This module develops unit adjointification for internal adjoint equivalences in arbitrary
bicategories, characterizes internal equivalence `1`-morphisms in four equivalent ways (adjoint
equivalence, bi-invertibility, postcomposition equivalences, and precomposition equivalences),
establishes two-out-of-three and two-out-of-six closure, and constructs the classifying (homotopy)
category `HoCat B` together with its pseudofunctoriality, modification invariance, biequivalence
invariance, and nontrivial separation witnesses.

## Main declarations

- `CategoryTheory.Bicategory.adjointifyUnit`,
  `CategoryTheory.Bicategory.Equivalence.mkOfAdjointifyUnit`: unit adjointification of internal
  adjoint equivalences.
- `CategoryTheory.Bicategory.IsEquivalence`,
  `CategoryTheory.Bicategory.IsEquivalence.asEquivalence`,
  `CategoryTheory.Bicategory.IsEquivalence.inv`,
  `CategoryTheory.Bicategory.HasLeftQuasiInverse`, `CategoryTheory.Bicategory.HasRightQuasiInverse`,
  `CategoryTheory.Bicategory.IsBiInvertible`, `CategoryTheory.Bicategory.isEquivalence_tfae`,
  `CategoryTheory.Bicategory.isEquivalence_of_two_out_of_six`: internal equivalences, four-way
  characterization, and two-out-of-six closure.
- `CategoryTheory.Bicategory.HoCat`, `CategoryTheory.Bicategory.isoSetoid`,
  `CategoryTheory.Bicategory.HoCat.quotMk`, `CategoryTheory.Bicategory.HoCat.isIso_quotMk_iff`,
  `CategoryTheory.Pseudofunctor.mapHoCat`, `CategoryTheory.Pseudofunctor.StrongTrans.mapHoCat`,
  `TauCeti.Biequivalence.hoCatEquivalence`: classifying category and biequivalence invariance.
- `CategoryTheory.Bicategory.singleObjNatOne`, `CategoryTheory.Bicategory.singleObjNatTwo`,
  `CategoryTheory.Bicategory.not_isBiInvertible_singleObjNatTwo`,
  `CategoryTheory.Bicategory.discreteBoolConstFalse`,
  `CategoryTheory.Bicategory.discreteBoolConstTrue`,
  `CategoryTheory.Bicategory.codiscreteBoolConstFalse`,
  `CategoryTheory.Bicategory.codiscreteBoolConstTrue`: nontrivial separation witnesses.
-/

@[expose] public section

namespace CategoryTheory

open Category Bicategory

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

/-! ### 1. Unit Adjointification -/

namespace Bicategory

section AdjointifyUnit

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- Upgrade `η : 𝟙 a ≅ f ≫ g` against a fixed counit `ε : g ≫ f ≅ 𝟙 b` so that
`(adjointifyUnit η ε, ε)` satisfies the left zig-zag identity, via counit adjointification of
`(ε.symm, η.symm)`. -/
noncomputable def adjointifyUnit (η : 𝟙 a ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 b) : 𝟙 a ≅ f ≫ g :=
  (adjointifyCounit ε.symm η.symm).symm

/-- Definitional unfolding of `adjointifyUnit η ε` via counit adjointification of
`(ε.symm, η.symm)`. -/
theorem adjointifyUnit_def (η : 𝟙 a ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 b) :
    adjointifyUnit η ε = (adjointifyCounit ε.symm η.symm).symm := rfl

/-- The adjointified unit `adjointifyUnit η ε` and `ε` satisfy the left triangle zig-zag identity
`leftZigzagIso (adjointifyUnit η ε) ε = λ_ f ≪≫ (ρ_ f).symm`. -/
@[simp, grind =] theorem adjointifyUnit_left_triangle (η : 𝟙 a ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 b) :
    leftZigzagIso (adjointifyUnit η ε) ε = λ_ f ≪≫ (ρ_ f).symm := by
  have h1 := adjointifyCounit_left_triangle ε.symm η.symm
  have h2 := right_triangle_of_left_triangle ε.symm (adjointifyCounit ε.symm η.symm)
    (congrArg Iso.hom h1)
  apply Iso.ext
  rw [← Iso.inv_eq_inv]
  simpa [adjointifyUnit] using h2

/-- Unit adjointification fixes `η` whenever `(η, ε)` already satisfies the left zig-zag
identity. -/
theorem adjointifyUnit_eq_of_left_triangle {η : 𝟙 a ≅ f ≫ g} {ε : g ≫ f ≅ 𝟙 b}
    (h : leftZigzagIso η ε = λ_ f ≪≫ (ρ_ f).symm) :
    adjointifyUnit η ε = η := by
  have hr : rightZigzag η.hom ε.hom = (ρ_ g).hom ≫ (λ_ g).inv :=
    right_triangle_of_left_triangle η ε (congrArg Iso.hom h)
  have hl : leftZigzagIso ε.symm η.symm = λ_ g ≪≫ (ρ_ g).symm := by
    apply Iso.ext
    rw [← Iso.inv_eq_inv]
    simpa using hr
  rw [adjointifyUnit, adjointifyCounit_eq_of_left_triangle hl, Iso.symm_symm_eq]

namespace Equivalence

/-- Construct an internal adjoint equivalence `a ≌ b` from `η : 𝟙 a ≅ f ≫ g` and `ε : g ≫ f ≅ 𝟙 b`
by adjointifying the unit `η` while keeping `hom = f`, `inv = g`, and `counit = ε`. -/
noncomputable def mkOfAdjointifyUnit (η : 𝟙 a ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 b) : a ≌ b :=
  (mkOfAdjointifyCounit ε.symm η.symm).symm

/-- Definitional unfolding of `mkOfAdjointifyUnit η ε` via `mkOfAdjointifyCounit`. -/
theorem mkOfAdjointifyUnit_def (η : 𝟙 a ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 b) :
    mkOfAdjointifyUnit η ε = (mkOfAdjointifyCounit ε.symm η.symm).symm := rfl

/-- The forward `1`-morphism of `mkOfAdjointifyUnit η ε` is `f`. -/
@[simp, grind =] theorem mkOfAdjointifyUnit_hom (η : 𝟙 a ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 b) :
    (mkOfAdjointifyUnit η ε).hom = f := rfl

/-- The inverse `1`-morphism of `mkOfAdjointifyUnit η ε` is `g`. -/
@[simp, grind =] theorem mkOfAdjointifyUnit_inv (η : 𝟙 a ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 b) :
    (mkOfAdjointifyUnit η ε).inv = g := rfl

/-- The unit `2`-isomorphism of `mkOfAdjointifyUnit η ε` is `adjointifyUnit η ε`. -/
@[simp, grind =] theorem mkOfAdjointifyUnit_unit (η : 𝟙 a ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 b) :
    (mkOfAdjointifyUnit η ε).unit = adjointifyUnit η ε := rfl

/-- The counit `2`-isomorphism of `mkOfAdjointifyUnit η ε` is `ε`. -/
@[simp, grind =] theorem mkOfAdjointifyUnit_counit (η : 𝟙 a ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 b) :
    (mkOfAdjointifyUnit η ε).counit = ε :=
  (symm_counit (mkOfAdjointifyCounit ε.symm η.symm)).trans (Iso.symm_symm_eq ε)

end Equivalence

end AdjointifyUnit

end Bicategory

/-! ### 2. Internal Equivalence `1`-Morphisms, Four-Way Characterization, and Two-Out-of-Six -/

namespace Bicategory

section InternalEquivalence

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {a b c d : B}

/-- A `1`-morphism `f : a ⟶ b` in a bicategory `B` is an internal equivalence if there exists an
internal adjoint equivalence `e : a ≌ b` whose forward `1`-morphism is `f`. -/
class IsEquivalence (f : a ⟶ b) : Prop where
  /-- Existence of an internal adjoint equivalence `e : a ≌ b` with `e.hom = f`. -/
  exists_equivalence : ∃ e : a ≌ b, e.hom = f

/-- A `1`-morphism `f : a ⟶ b` is an internal equivalence if and only if there exists an internal
adjoint equivalence `e : a ≌ b` with `e.hom = f`. -/
@[grind =] theorem isEquivalence_iff_exists_equivalence (f : a ⟶ b) :
    IsEquivalence f ↔ ∃ e : a ≌ b, e.hom = f :=
  ⟨fun h ↦ h.exists_equivalence, fun h ↦ ⟨h⟩⟩

namespace Equivalence

/-- The forward `1`-morphism of an internal adjoint equivalence `e : a ≌ b` is an internal
equivalence. -/
instance isEquivalence_hom (e : a ≌ b) : IsEquivalence e.hom := ⟨⟨e, rfl⟩⟩

/-- The inverse `1`-morphism of an internal adjoint equivalence `e : a ≌ b` is an internal
equivalence. -/
instance isEquivalence_inv (e : a ≌ b) : IsEquivalence e.inv := ⟨⟨e.symm, rfl⟩⟩

end Equivalence

namespace IsEquivalence

/-- Extract an internal adjoint equivalence `a ≌ b` with forward `1`-morphism definitionally equal
to `f` from `[IsEquivalence f]`. -/
noncomputable def asEquivalence (f : a ⟶ b) [IsEquivalence f] : a ≌ b :=
  let e := Classical.choose (IsEquivalence.exists_equivalence (f := f))
  have he : e.hom = f := Classical.choose_spec (IsEquivalence.exists_equivalence (f := f))
  Equivalence.mkOfAdjointifyCounit
    (e.unit ≪≫ whiskerRightIso (eqToIso he) e.inv)
    (whiskerLeftIso e.inv (eqToIso he.symm) ≪≫ e.counit)

/-- The forward `1`-morphism of `IsEquivalence.asEquivalence f` is `f`. -/
@[simp, grind =] theorem asEquivalence_hom (f : a ⟶ b) [IsEquivalence f] :
    (asEquivalence f).hom = f := rfl

/-- Chosen quasi-inverse `1`-morphism `b ⟶ a` of an internal equivalence `f : a ⟶ b`. -/
noncomputable def inv (f : a ⟶ b) [IsEquivalence f] : b ⟶ a :=
  (asEquivalence f).inv

/-- Definitional unfolding of `IsEquivalence.inv f` as `(IsEquivalence.asEquivalence f).inv`. -/
theorem inv_def (f : a ⟶ b) [IsEquivalence f] :
    inv f = (asEquivalence f).inv := rfl

/-- Every internal equivalence `1`-morphism is a left adjoint in `B`. -/
instance isLeftAdjoint (f : a ⟶ b) [IsEquivalence f] : IsLeftAdjoint f :=
  IsLeftAdjoint.mk (asEquivalence f).adj

/-- Every internal equivalence `1`-morphism is also a right adjoint in `B`. -/
instance isRightAdjoint (f : a ⟶ b) [IsEquivalence f] : IsRightAdjoint f :=
  IsRightAdjoint.mk (asEquivalence f).symm.adj

/-- The chosen quasi-inverse `IsEquivalence.inv f` of an internal equivalence `f` is an internal
equivalence. -/
instance isEquivalence_inv (f : a ⟶ b) [IsEquivalence f] :
    IsEquivalence (inv f) :=
  Equivalence.isEquivalence_inv (asEquivalence f)

end IsEquivalence

/-- Every identity `1`-morphism `𝟙 a` in a bicategory is an internal equivalence. -/
instance isEquivalence_id (a : B) : IsEquivalence (𝟙 a) := ⟨⟨Equivalence.id a, rfl⟩⟩

/-- Horizontal composites of internal equivalences are internal equivalences. -/
instance isEquivalence_comp (f : a ⟶ b) (g : b ⟶ c) [IsEquivalence f] [IsEquivalence g] :
    IsEquivalence (f ≫ g) :=
  ⟨⟨(IsEquivalence.asEquivalence f).trans (IsEquivalence.asEquivalence g), rfl⟩⟩

/-- A `1`-morphism `f : a ⟶ b` has a left quasi-inverse if there exist `g : b ⟶ a` and a
`2`-isomorphism `g ≫ f ≅ 𝟙 b`. -/
class HasLeftQuasiInverse (f : a ⟶ b) : Prop where
  /-- Existence of `g : b ⟶ a` and a `2`-isomorphism `g ≫ f ≅ 𝟙 b`. -/
  exists_leftQuasiInverse : ∃ g : b ⟶ a, Nonempty (g ≫ f ≅ 𝟙 b)

/-- A `1`-morphism `f : a ⟶ b` has a right quasi-inverse if there exist `h : b ⟶ a` and a
`2`-isomorphism `f ≫ h ≅ 𝟙 a`. -/
class HasRightQuasiInverse (f : a ⟶ b) : Prop where
  /-- Existence of `h : b ⟶ a` and a `2`-isomorphism `f ≫ h ≅ 𝟙 a`. -/
  exists_rightQuasiInverse : ∃ h : b ⟶ a, Nonempty (f ≫ h ≅ 𝟙 a)

/-- A `1`-morphism `f : a ⟶ b` is bi-invertible if it admits both a left quasi-inverse and a right
quasi-inverse. -/
class IsBiInvertible (f : a ⟶ b) : Prop extends
  HasLeftQuasiInverse f, HasRightQuasiInverse f

/-- A `1`-morphism `f : a ⟶ b` has a left quasi-inverse if and only if there exist `g : b ⟶ a` and
a `2`-isomorphism `g ≫ f ≅ 𝟙 b`. -/
@[grind =] theorem hasLeftQuasiInverse_iff (f : a ⟶ b) :
    HasLeftQuasiInverse f ↔ ∃ g : b ⟶ a, Nonempty (g ≫ f ≅ 𝟙 b) :=
  ⟨fun h ↦ h.exists_leftQuasiInverse, fun h ↦ ⟨h⟩⟩

/-- A `1`-morphism `f : a ⟶ b` has a right quasi-inverse if and only if there exist `h : b ⟶ a`
and a `2`-isomorphism `f ≫ h ≅ 𝟙 a`. -/
@[grind =] theorem hasRightQuasiInverse_iff (f : a ⟶ b) :
    HasRightQuasiInverse f ↔ ∃ h : b ⟶ a, Nonempty (f ≫ h ≅ 𝟙 a) :=
  ⟨fun h ↦ h.exists_rightQuasiInverse, fun h ↦ ⟨h⟩⟩

/-- A `1`-morphism `f : a ⟶ b` is bi-invertible if and only if it has both a left quasi-inverse
and a right quasi-inverse. -/
@[grind =] theorem isBiInvertible_iff (f : a ⟶ b) :
    IsBiInvertible f ↔ HasLeftQuasiInverse f ∧ HasRightQuasiInverse f :=
  ⟨fun h ↦ ⟨h.toHasLeftQuasiInverse, h.toHasRightQuasiInverse⟩,
   fun ⟨hL, hR⟩ ↦ { toHasLeftQuasiInverse := hL, toHasRightQuasiInverse := hR }⟩

/-- Canonical `2`-isomorphism `g ≅ h` between any left quasi-inverse `(g, σ : g ≫ f ≅ 𝟙 b)` and any
right quasi-inverse `(h, τ : f ≫ h ≅ 𝟙 a)` of `f : a ⟶ b`. -/
def leftRightQuasiInverseIso {f : a ⟶ b} {g h : b ⟶ a}
    (σ : g ≫ f ≅ 𝟙 b) (τ : f ≫ h ≅ 𝟙 a) : g ≅ h :=
  (ρ_ g).symm ≪≫ whiskerLeftIso g τ.symm ≪≫ (α_ g f h).symm ≪≫ whiskerRightIso σ h ≪≫ λ_ h

/-- Definitional unfolding of `leftRightQuasiInverseIso σ τ`. -/
theorem leftRightQuasiInverseIso_def {f : a ⟶ b} {g h : b ⟶ a}
    (σ : g ≫ f ≅ 𝟙 b) (τ : f ≫ h ≅ 𝟙 a) :
    leftRightQuasiInverseIso σ τ =
      (ρ_ g).symm ≪≫ whiskerLeftIso g τ.symm ≪≫ (α_ g f h).symm ≪≫
        whiskerRightIso σ h ≪≫ λ_ h :=
  rfl

/-- Promote `f : a ⟶ b` equipped with `σ : g ≫ f ≅ 𝟙 b` and `τ : f ≫ h ≅ 𝟙 a` to an internal
adjoint equivalence `a ≌ b` with `hom = f` and `inv = g`. -/
noncomputable def equivalenceOfBiInvertible (f : a ⟶ b) {g h : b ⟶ a}
    (σ : g ≫ f ≅ 𝟙 b) (τ : f ≫ h ≅ 𝟙 a) : a ≌ b :=
  Equivalence.mkOfAdjointifyCounit
    (τ.symm ≪≫ whiskerLeftIso f (leftRightQuasiInverseIso σ τ).symm) σ

/-- Definitional unfolding of `equivalenceOfBiInvertible f σ τ`. -/
theorem equivalenceOfBiInvertible_def (f : a ⟶ b) {g h : b ⟶ a}
    (σ : g ≫ f ≅ 𝟙 b) (τ : f ≫ h ≅ 𝟙 a) :
    equivalenceOfBiInvertible f σ τ =
      Equivalence.mkOfAdjointifyCounit
        (τ.symm ≪≫ whiskerLeftIso f (leftRightQuasiInverseIso σ τ).symm) σ :=
  rfl

/-- The forward `1`-morphism of `equivalenceOfBiInvertible f σ τ` is `f`. -/
@[simp, grind =] theorem equivalenceOfBiInvertible_hom (f : a ⟶ b) {g h : b ⟶ a}
    (σ : g ≫ f ≅ 𝟙 b) (τ : f ≫ h ≅ 𝟙 a) :
    (equivalenceOfBiInvertible f σ τ).hom = f := rfl

/-- The inverse `1`-morphism of `equivalenceOfBiInvertible f σ τ` is `g`. -/
@[simp, grind =] theorem equivalenceOfBiInvertible_inv (f : a ⟶ b) {g h : b ⟶ a}
    (σ : g ≫ f ≅ 𝟙 b) (τ : f ≫ h ≅ 𝟙 a) :
    (equivalenceOfBiInvertible f σ τ).inv = g := rfl

/-- Every internal equivalence `1`-morphism is bi-invertible. -/
instance instIsBiInvertibleOfIsEquivalence (f : a ⟶ b) [IsEquivalence f] : IsBiInvertible f where
  exists_leftQuasiInverse := ⟨IsEquivalence.inv f, ⟨(IsEquivalence.asEquivalence f).counit⟩⟩
  exists_rightQuasiInverse := ⟨IsEquivalence.inv f, ⟨(IsEquivalence.asEquivalence f).unit.symm⟩⟩

/-- Every bi-invertible `1`-morphism in a bicategory is an internal equivalence. -/
theorem isEquivalence_of_isBiInvertible {f : a ⟶ b} (h : IsBiInvertible f) : IsEquivalence f := by
  obtain ⟨g, ⟨σ⟩⟩ := h.exists_leftQuasiInverse
  obtain ⟨k, ⟨τ⟩⟩ := h.exists_rightQuasiInverse
  exact ⟨⟨equivalenceOfBiInvertible f σ τ, rfl⟩⟩

/-- A `1`-morphism `f : a ⟶ b` is an internal equivalence if and only if it is bi-invertible. -/
theorem isEquivalence_iff_isBiInvertible (f : a ⟶ b) :
    IsEquivalence f ↔ IsBiInvertible f :=
  ⟨fun _ ↦ inferInstance, isEquivalence_of_isBiInvertible⟩

private lemma postcomp_isEquivalence_of_equivalence (x : B) (e : a ≌ b) :
    (postcomp x e.hom).IsEquivalence :=
  Functor.IsEquivalence.mk' (postcomp x e.inv)
    ((rightUnitorNatIso x a).symm ≪≫ (postcomposing x a a).mapIso e.unit ≪≫
      (associatorNatIsoLeft x e.hom e.inv).symm)
    (associatorNatIsoLeft x e.inv e.hom ≪≫ (postcomposing x b b).mapIso e.counit ≪≫
      rightUnitorNatIso x b)

private lemma precomp_isEquivalence_of_equivalence (y : B) (e : a ≌ b) :
    (precomp y e.hom).IsEquivalence :=
  Functor.IsEquivalence.mk' (precomp y e.inv)
    ((leftUnitorNatIso b y).symm ≪≫ (precomposing b b y).mapIso e.counit.symm ≪≫
      associatorNatIsoRight e.inv e.hom y)
    ((associatorNatIsoRight e.hom e.inv y).symm ≪≫ (precomposing a a y).mapIso e.unit.symm ≪≫
      leftUnitorNatIso a y)

/-- Postcomposition with an internal equivalence `f : a ⟶ b` is an equivalence of hom-categories
`(x ⟶ a) ⥤ (x ⟶ b)` for every `x : B`. -/
instance postcomp_isEquivalence (x : B) (f : a ⟶ b) [IsEquivalence f] :
    (postcomp x f).IsEquivalence :=
  postcomp_isEquivalence_of_equivalence x (IsEquivalence.asEquivalence f)

/-- Precomposition with an internal equivalence `f : a ⟶ b` is an equivalence of hom-categories
`(b ⟶ y) ⥤ (a ⟶ y)` for every `y : B`. -/
instance precomp_isEquivalence (y : B) (f : a ⟶ b) [IsEquivalence f] :
    (precomp y f).IsEquivalence :=
  precomp_isEquivalence_of_equivalence y (IsEquivalence.asEquivalence f)

/-- A `1`-morphism `f : a ⟶ b` is an internal equivalence if and only if postcomposition
`postcomp x f : (x ⟶ a) ⥤ (x ⟶ b)` is an equivalence of categories for every `x : B`. -/
theorem isEquivalence_iff_forall_postcomp (f : a ⟶ b) :
    IsEquivalence f ↔ ∀ x : B, (postcomp x f).IsEquivalence := by
  refine ⟨fun hf x ↦ postcomp_isEquivalence x f, fun h ↦ ?_⟩
  rw [isEquivalence_iff_isBiInvertible, isBiInvertible_iff]
  have hb := h b
  have ha := h a
  let g : b ⟶ a := (postcomp b f).objPreimage (𝟙 b)
  let ε : g ≫ f ≅ 𝟙 b := (postcomp b f).objObjPreimageIso (𝟙 b)
  refine ⟨⟨⟨g, ⟨ε⟩⟩⟩, ⟨⟨g, ⟨?_⟩⟩⟩⟩
  let θ : (postcomp a f).obj (f ≫ g) ≅ (postcomp a f).obj (𝟙 a) :=
    α_ f g f ≪≫ whiskerLeftIso f ε ≪≫ ρ_ f ≪≫ (λ_ f).symm
  exact (postcomp a f).preimageIso θ

/-- A `1`-morphism `f : a ⟶ b` is an internal equivalence if and only if precomposition
`precomp y f : (b ⟶ y) ⥤ (a ⟶ y)` is an equivalence of categories for every `y : B`. -/
theorem isEquivalence_iff_forall_precomp (f : a ⟶ b) :
    IsEquivalence f ↔ ∀ y : B, (precomp y f).IsEquivalence := by
  refine ⟨fun hf y ↦ precomp_isEquivalence y f, fun h ↦ ?_⟩
  rw [isEquivalence_iff_isBiInvertible, isBiInvertible_iff]
  have ha := h a
  have hb := h b
  let k : b ⟶ a := (precomp a f).objPreimage (𝟙 a)
  let η : f ≫ k ≅ 𝟙 a := (precomp a f).objObjPreimageIso (𝟙 a)
  refine ⟨⟨⟨k, ⟨?_⟩⟩⟩, ⟨⟨k, ⟨η⟩⟩⟩⟩
  let θ : (precomp b f).obj (k ≫ f) ≅ (precomp b f).obj (𝟙 b) :=
    (α_ f k f).symm ≪≫ whiskerRightIso η f ≪≫ λ_ f ≪≫ (ρ_ f).symm
  exact (precomp b f).preimageIso θ

/-- Four-way characterization of internal equivalences in a bicategory:
(1) `IsEquivalence f`, (2) `IsBiInvertible f`, (3) `∀ x, (postcomp x f).IsEquivalence`, and
(4) `∀ y, (precomp y f).IsEquivalence`. -/
theorem isEquivalence_tfae (f : a ⟶ b) :
    List.TFAE
      [ IsEquivalence f,
        IsBiInvertible f,
        ∀ x : B, (postcomp x f).IsEquivalence,
        ∀ y : B, (precomp y f).IsEquivalence ] := by
  tfae_have 1 ↔ 2 := isEquivalence_iff_isBiInvertible f
  tfae_have 1 ↔ 3 := isEquivalence_iff_forall_postcomp f
  tfae_have 1 ↔ 4 := isEquivalence_iff_forall_precomp f
  tfae_finish

private lemma hasLeftQuasiInverse_of_iso {f f' : a ⟶ b} (e : f ≅ f')
    (hf : HasLeftQuasiInverse f) : HasLeftQuasiInverse f' := by
  obtain ⟨g, ⟨σ⟩⟩ := hf.exists_leftQuasiInverse
  exact ⟨⟨g, ⟨whiskerLeftIso g e.symm ≪≫ σ⟩⟩⟩

/-- Left quasi-invertibility is invariant under `2`-isomorphism of `1`-morphisms. -/
theorem hasLeftQuasiInverse_congr {f f' : a ⟶ b} (e : f ≅ f') :
    HasLeftQuasiInverse f ↔ HasLeftQuasiInverse f' :=
  ⟨hasLeftQuasiInverse_of_iso e, hasLeftQuasiInverse_of_iso e.symm⟩

private lemma hasRightQuasiInverse_of_iso {f f' : a ⟶ b} (e : f ≅ f')
    (hf : HasRightQuasiInverse f) : HasRightQuasiInverse f' := by
  obtain ⟨h, ⟨τ⟩⟩ := hf.exists_rightQuasiInverse
  exact ⟨⟨h, ⟨whiskerRightIso e.symm h ≪≫ τ⟩⟩⟩

/-- Right quasi-invertibility is invariant under `2`-isomorphism of `1`-morphisms. -/
theorem hasRightQuasiInverse_congr {f f' : a ⟶ b} (e : f ≅ f') :
    HasRightQuasiInverse f ↔ HasRightQuasiInverse f' :=
  ⟨hasRightQuasiInverse_of_iso e, hasRightQuasiInverse_of_iso e.symm⟩

/-- Bi-invertibility is invariant under `2`-isomorphism of `1`-morphisms. -/
theorem isBiInvertible_congr {f f' : a ⟶ b} (e : f ≅ f') :
    IsBiInvertible f ↔ IsBiInvertible f' := by
  rw [isBiInvertible_iff, isBiInvertible_iff, hasLeftQuasiInverse_congr e,
    hasRightQuasiInverse_congr e]

/-- If `f ≅ f'` in `a ⟶ b` and `f` is an internal equivalence, then `f'` is an internal
equivalence. -/
theorem isEquivalence_of_iso {f f' : a ⟶ b} (e : f ≅ f') [IsEquivalence f] :
    IsEquivalence f' := by
  rw [isEquivalence_iff_isBiInvertible, ← isBiInvertible_congr e]
  infer_instance

/-- Internal equivalences are invariant under `2`-isomorphism: if `f ≅ f'`, then
`IsEquivalence f ↔ IsEquivalence f'`. -/
theorem isEquivalence_congr {f f' : a ⟶ b} (e : f ≅ f') :
    IsEquivalence f ↔ IsEquivalence f' :=
  ⟨fun _ ↦ isEquivalence_of_iso e, fun _ ↦ isEquivalence_of_iso e.symm⟩

/-- Right cancellation (two-out-of-three): if `f` and `f ≫ g` are internal equivalences, then `g`
is an internal equivalence. -/
theorem isEquivalence_of_comp_left (f : a ⟶ b) (g : b ⟶ c)
    [IsEquivalence f] [IsEquivalence (f ≫ g)] : IsEquivalence g := by
  have hfg : IsEquivalence (IsEquivalence.inv f ≫ (f ≫ g)) := inferInstance
  have e : IsEquivalence.inv f ≫ (f ≫ g) ≅ g :=
    (α_ (IsEquivalence.inv f) f g).symm ≪≫
      whiskerRightIso (IsEquivalence.asEquivalence f).counit g ≪≫ λ_ g
  exact isEquivalence_of_iso e

/-- Left cancellation (two-out-of-three): if `g` and `f ≫ g` are internal equivalences, then `f`
is an internal equivalence. -/
theorem isEquivalence_of_comp_right (f : a ⟶ b) (g : b ⟶ c)
    [IsEquivalence g] [IsEquivalence (f ≫ g)] : IsEquivalence f := by
  have hfg : IsEquivalence ((f ≫ g) ≫ IsEquivalence.inv g) := inferInstance
  have e : (f ≫ g) ≫ IsEquivalence.inv g ≅ f :=
    α_ f g (IsEquivalence.inv g) ≪≫
      whiskerLeftIso f (IsEquivalence.asEquivalence g).unit.symm ≪≫ ρ_ f
  exact isEquivalence_of_iso e

/-- Two-out-of-six for the middle `1`-morphism: if `f ≫ g` and `g ≫ h` are internal equivalences,
then `g` is an internal equivalence. -/
theorem isEquivalence_middle_of_two_out_of_six {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d}
    (hfg : IsEquivalence (f ≫ g)) (hgh : IsEquivalence (g ≫ h)) :
    IsEquivalence g :=
  isEquivalence_of_isBiInvertible
    { exists_leftQuasiInverse :=
        ⟨IsEquivalence.inv (f ≫ g) ≫ f,
          ⟨α_ (IsEquivalence.inv (f ≫ g)) f g ≪≫ (IsEquivalence.asEquivalence (f ≫ g)).counit⟩⟩
      exists_rightQuasiInverse :=
        ⟨h ≫ IsEquivalence.inv (g ≫ h),
          ⟨(α_ g h (IsEquivalence.inv (g ≫ h))).symm ≪≫
            (IsEquivalence.asEquivalence (g ≫ h)).unit.symm⟩⟩ }

/-- Two-out-of-six for the first `1`-morphism: if `f ≫ g` and `g ≫ h` are internal equivalences,
then `f` is an internal equivalence. -/
theorem isEquivalence_left_of_two_out_of_six {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d}
    (hfg : IsEquivalence (f ≫ g)) (hgh : IsEquivalence (g ≫ h)) :
    IsEquivalence f := by
  have hg : IsEquivalence g := isEquivalence_middle_of_two_out_of_six hfg hgh
  exact isEquivalence_of_comp_right f g

/-- Two-out-of-six for the third `1`-morphism: if `f ≫ g` and `g ≫ h` are internal equivalences,
then `h` is an internal equivalence. -/
theorem isEquivalence_right_of_two_out_of_six {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d}
    (hfg : IsEquivalence (f ≫ g)) (hgh : IsEquivalence (g ≫ h)) :
    IsEquivalence h := by
  have hg : IsEquivalence g := isEquivalence_middle_of_two_out_of_six hfg hgh
  exact isEquivalence_of_comp_left g h

/-- Two-out-of-six for the triple composite: if `f ≫ g` and `g ≫ h` are internal equivalences,
then `(f ≫ g) ≫ h` is an internal equivalence. -/
theorem isEquivalence_triple_of_two_out_of_six {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d}
    (hfg : IsEquivalence (f ≫ g)) (hgh : IsEquivalence (g ≫ h)) :
    IsEquivalence ((f ≫ g) ≫ h) := by
  have hh : IsEquivalence h := isEquivalence_right_of_two_out_of_six hfg hgh
  infer_instance

/-- Full two-out-of-six closure in a bicategory: if `f : a ⟶ b`, `g : b ⟶ c`, and `h : c ⟶ d`
satisfy `IsEquivalence (f ≫ g)` and `IsEquivalence (g ≫ h)`, then `f`, `g`, `h`, and
`(f ≫ g) ≫ h` are all internal equivalences. -/
theorem isEquivalence_of_two_out_of_six {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d}
    (hfg : IsEquivalence (f ≫ g)) (hgh : IsEquivalence (g ≫ h)) :
    IsEquivalence f ∧ IsEquivalence g ∧ IsEquivalence h ∧ IsEquivalence ((f ≫ g) ≫ h) :=
  ⟨isEquivalence_left_of_two_out_of_six hfg hgh,
   isEquivalence_middle_of_two_out_of_six hfg hgh,
   isEquivalence_right_of_two_out_of_six hfg hgh,
   isEquivalence_triple_of_two_out_of_six hfg hgh⟩

end InternalEquivalence

end Bicategory

namespace Pseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- Every pseudofunctor `F : B ⥤ᵖ C` preserves internal equivalence `1`-morphisms. -/
instance map_isEquivalence (F : B ⥤ᵖ C) {a b : B} (f : a ⟶ b) [IsEquivalence f] :
    IsEquivalence (F.map f) :=
  ⟨⟨F.mapEquivalence (IsEquivalence.asEquivalence f), rfl⟩⟩

end Pseudofunctor

/-! ### 3. The Classifying Category `HoCat B` and Biequivalence Invariance -/

namespace Bicategory

/-- Object wrapper for the classifying (or homotopy) category `HoCat B` of a bicategory `B`, whose
morphisms are `2`-isomorphism classes of `1`-morphisms in `B`. -/
@[ext]
structure HoCat (B : Type u₁) where
  /-- The underlying object of `B`. -/
  as : B

namespace HoCat

/-- Re-wrapping `a.as` with `HoCat.mk` recovers `a`. -/
@[simp]
theorem mk_as {B : Type u₁} (a : HoCat B) : HoCat.mk a.as = a := rfl

/-- Canonical bijection `HoCat B ≃ B` between objects of `HoCat B` and objects of `B`. -/
def equiv (B : Type u₁) : HoCat B ≃ B where
  toFun := HoCat.as
  invFun := HoCat.mk
  left_inv a := a.mk_as
  right_inv _ := rfl

/-- Applying `HoCat.equiv B` extracts the underlying object `a.as`. -/
@[simp, grind =] theorem equiv_apply {B : Type u₁} (a : HoCat B) : equiv B a = a.as := rfl

/-- Applying `(HoCat.equiv B).symm` wraps `a` as `HoCat.mk a`. -/
@[simp, grind =]
theorem equiv_symm_apply {B : Type u₁} (a : B) : (equiv B).symm a = HoCat.mk a := rfl

/-- `HoCat B` inherits `[Nontrivial]` from `B`. -/
instance instNontrivial {B : Type u₁} [Nontrivial B] : Nontrivial (HoCat B) :=
  (equiv B).nontrivial

/-- `HoCat B` inherits `[Inhabited]` from `B`. -/
instance instInhabited {B : Type u₁} [Inhabited B] : Inhabited (HoCat B) := ⟨⟨default⟩⟩

end HoCat

/-- The `2`-isomorphism setoid on `1`-morphisms `a ⟶ b` in a bicategory `B`, relating `f` and `g`
if and only if `Nonempty (f ≅ g)`. -/
def isoSetoid {B : Type u₁} [Bicategory.{w₁, v₁} B] (a b : B) : Setoid (a ⟶ b) where
  r f g := Nonempty (f ≅ g)
  iseqv :=
    { refl := fun f ↦ ⟨Iso.refl f⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁ ≪≫ e₂⟩ }

/-- Two `1`-morphisms are related by `isoSetoid a b` if and only if they are `2`-isomorphic. -/
@[simp, grind =]
theorem isoSetoid_rel_iff {B : Type u₁} [Bicategory.{w₁, v₁} B] {a b : B} (f g : a ⟶ b) :
    (isoSetoid a b).r f g ↔ Nonempty (f ≅ g) :=
  Iff.rfl

/-- Category structure on the classifying category `HoCat B` of a bicategory `B`: hom-sets are
quotients by `isoSetoid`, identities are `[𝟙 a]`, and composition `[f] ≫ [g] = [f ≫ g]` is
well-defined by whiskering and associative/unital via `α_`, `λ_`, and `ρ_`. -/
instance instCategoryHoCat {B : Type u₁} [Bicategory.{w₁, v₁} B] : Category.{v₁} (HoCat B) where
  Hom a b := Quotient (isoSetoid a.as b.as)
  id a := Quotient.mk (isoSetoid a.as a.as) (𝟙 a.as)
  comp := Quotient.map₂ (· ≫ ·) fun _ f' ⟨ef⟩ g _ ⟨eg⟩ ↦
    ⟨whiskerRightIso ef g ≪≫ whiskerLeftIso f' eg⟩
  id_comp := Quotient.ind fun f ↦ Quotient.sound ⟨λ_ f⟩
  comp_id := Quotient.ind fun f ↦ Quotient.sound ⟨ρ_ f⟩
  assoc := fun q₁ q₂ q₃ ↦ Quotient.inductionOn₃ q₁ q₂ q₃ fun f g h ↦ Quotient.sound ⟨α_ f g h⟩

namespace HoCat

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- Quotient projection sending a `1`-morphism `f : a ⟶ b` in `B` to its `2`-isomorphism class
`HoCat.mk a ⟶ HoCat.mk b` in `HoCat B`. -/
def quotMk {a b : B} (f : a ⟶ b) : HoCat.mk a ⟶ HoCat.mk b :=
  Quotient.mk (isoSetoid a b) f

/-- Definitional unfolding of `HoCat.quotMk f` as `Quotient.mk (isoSetoid a b) f`. -/
theorem quotMk_def {a b : B} (f : a ⟶ b) : quotMk f = Quotient.mk (isoSetoid a b) f := rfl

/-- The quotient class of `𝟙 a` is the identity morphism `𝟙 (HoCat.mk a)`. -/
@[simp, grind =] theorem quotMk_id (a : B) : quotMk (𝟙 a) = 𝟙 (HoCat.mk a) := rfl

/-- The quotient projection `HoCat.quotMk` preserves horizontal composition strictly. -/
@[simp, grind =] theorem quotMk_comp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    quotMk (f ≫ g) = quotMk f ≫ quotMk g := rfl

/-- Every morphism in `HoCat B` is the class `quotMk f` of a `1`-morphism `f` in `B`. -/
theorem quotMk_surjective {a b : B} : Function.Surjective (quotMk (a := a) (b := b)) :=
  Quotient.mk_surjective

/-- Exactness of `HoCat.quotMk`: two `1`-morphisms have equal classes in `HoCat B` if and only if
they are `2`-isomorphic in `B`. -/
@[simp, grind =]
theorem quotMk_eq_iff {a b : B} (f f' : a ⟶ b) : quotMk f = quotMk f' ↔ Nonempty (f ≅ f') :=
  Quotient.eq

/-- An internal adjoint equivalence `e : a ≌ b` in `B` induces an isomorphism
`HoCat.mk a ≅ HoCat.mk b` in `HoCat B`. -/
def isoOfEquivalence {a b : B} (e : a ≌ b) : HoCat.mk a ≅ HoCat.mk b where
  hom := quotMk e.hom
  inv := quotMk e.inv
  hom_inv_id := by
    rw [← quotMk_comp, ← quotMk_id, quotMk_eq_iff]
    exact ⟨e.unit.symm⟩
  inv_hom_id := by
    rw [← quotMk_comp, ← quotMk_id, quotMk_eq_iff]
    exact ⟨e.counit⟩

/-- The forward morphism of `isoOfEquivalence e` is `quotMk e.hom`. -/
@[simp, grind =]
theorem isoOfEquivalence_hom {a b : B} (e : a ≌ b) : (isoOfEquivalence e).hom = quotMk e.hom := rfl

/-- The inverse morphism of `isoOfEquivalence e` is `quotMk e.inv`. -/
@[simp, grind =]
theorem isoOfEquivalence_inv {a b : B} (e : a ≌ b) : (isoOfEquivalence e).inv = quotMk e.inv := rfl

/-- Isomorphism detection in `HoCat B`: `HoCat.quotMk f` is an isomorphism in `HoCat B` if and only
if `f` is an internal equivalence in `B`. -/
@[simp, grind =]
theorem isIso_quotMk_iff {a b : B} (f : a ⟶ b) : IsIso (quotMk f) ↔ IsEquivalence f := by
  rw [isEquivalence_iff_isBiInvertible]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨q, hqf, hfq⟩ := h.out
    obtain ⟨g, rfl⟩ := quotMk_surjective q
    rw [← quotMk_comp, ← quotMk_id, quotMk_eq_iff] at hqf hfq
    exact { exists_leftQuasiInverse := ⟨g, hfq⟩, exists_rightQuasiInverse := ⟨g, hqf⟩ }
  · have hf : IsEquivalence f := isEquivalence_of_isBiInvertible h
    exact (isoOfEquivalence (IsEquivalence.asEquivalence f)).isIso_hom

/-- Two objects `HoCat.mk a` and `HoCat.mk b` are isomorphic in `HoCat B` if and only if `a` and `b`
are internally equivalent in `B`. -/
@[simp, grind =] theorem nonempty_iso_hoCat_iff (a b : B) :
    Nonempty (HoCat.mk a ≅ HoCat.mk b) ↔ Nonempty (a ≌ b) := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨e⟩ ↦ ⟨isoOfEquivalence e⟩⟩
  obtain ⟨f, hf⟩ := quotMk_surjective e.hom
  have hiso : IsIso (quotMk f) := hf ▸ e.isIso_hom
  have heq : IsEquivalence f := (isIso_quotMk_iff f).mp hiso
  exact ⟨IsEquivalence.asEquivalence f⟩

end HoCat

end Bicategory

namespace Pseudofunctor

open scoped Pseudofunctor.StrongTrans

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {D : Type u₃} [Bicategory.{w₃, v₃} D]

/-- Functor `HoCat B ⥤ HoCat C` induced on classifying categories by a pseudofunctor
`F : B ⥤ᵖ C`. -/
def mapHoCat (F : B ⥤ᵖ C) : HoCat B ⥤ HoCat C where
  obj a := HoCat.mk (F.obj a.as)
  map := Quotient.map F.map fun _ _ ⟨e⟩ ↦ ⟨F.map₂Iso e⟩
  map_id a := Quotient.sound ⟨F.mapId a.as⟩
  map_comp := Quotient.ind₂ fun f g ↦ Quotient.sound ⟨F.mapComp f g⟩

/-- Definitional unfolding of `F.mapHoCat`. -/
theorem mapHoCat_def (F : B ⥤ᵖ C) :
    F.mapHoCat =
      { obj := fun a ↦ HoCat.mk (F.obj a.as)
        map := Quotient.map F.map fun _ _ ⟨e⟩ ↦ ⟨F.map₂Iso e⟩
        map_id := fun a ↦ Quotient.sound ⟨F.mapId a.as⟩
        map_comp := Quotient.ind₂ fun f g ↦ Quotient.sound ⟨F.mapComp f g⟩ } :=
  rfl

/-- On objects, `F.mapHoCat` sends `HoCat.mk a` to `HoCat.mk (F.obj a)`. -/
@[simp, grind =]
theorem mapHoCat_obj (F : B ⥤ᵖ C) (a : B) : F.mapHoCat.obj (HoCat.mk a) = HoCat.mk (F.obj a) := rfl

/-- On morphisms, `F.mapHoCat` sends `HoCat.quotMk f` to `HoCat.quotMk (F.map f)`. -/
@[simp, grind =] theorem mapHoCat_map_quotMk (F : B ⥤ᵖ C) {a b : B} (f : a ⟶ b) :
    F.mapHoCat.map (HoCat.quotMk f) = HoCat.quotMk (F.map f) := rfl

/-- The identity pseudofunctor induces the strict identity functor on `HoCat B`. -/
@[simp, grind =] theorem mapHoCat_id : (Pseudofunctor.id B).mapHoCat = 𝟭 (HoCat B) := by
  refine Functor.ext (fun _ ↦ rfl) (fun {a b} q ↦ ?_)
  cases a
  cases b
  obtain ⟨f, rfl⟩ := HoCat.quotMk_surjective q
  exact Eq.trans rfl
    ((Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm))

/-- Horizontal composition of pseudofunctors induces strict composition of functors on classifying
categories. -/
@[simp, grind =] theorem mapHoCat_comp (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) :
    (F.comp G).mapHoCat = F.mapHoCat ⋙ G.mapHoCat := by
  refine Functor.ext (fun _ ↦ rfl) (fun {a b} q ↦ ?_)
  cases a
  cases b
  obtain ⟨f, rfl⟩ := HoCat.quotMk_surjective q
  exact Eq.trans rfl
    ((Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm))

namespace StrongTrans

/-- Natural transformation `F.mapHoCat ⟶ G.mapHoCat` induced on classifying categories by a strong
transformation `η : F ⟶ G`. -/
def mapHoCat {F G : B ⥤ᵖ C} (η : F ⟶ G) : F.mapHoCat ⟶ G.mapHoCat where
  app a := HoCat.quotMk (η.app a.as)
  naturality := fun {_ _} ↦ Quotient.ind fun f ↦ Quotient.sound ⟨η.naturality f⟩

/-- Definitional unfolding of `StrongTrans.mapHoCat η`. -/
theorem mapHoCat_def {F G : B ⥤ᵖ C} (η : F ⟶ G) :
    mapHoCat η =
      { app := fun a ↦ HoCat.quotMk (η.app a.as)
        naturality := fun {_ _} ↦ Quotient.ind fun f ↦ Quotient.sound ⟨η.naturality f⟩ } :=
  rfl

/-- At `HoCat.mk a`, the component of `StrongTrans.mapHoCat η` is `HoCat.quotMk (η.app a)`. -/
@[simp, grind =] theorem mapHoCat_app {F G : B ⥤ᵖ C} (η : F ⟶ G) (a : B) :
    (mapHoCat η).app (HoCat.mk a) = HoCat.quotMk (η.app a) := rfl

/-- The identity strong transformation induces the identity natural transformation on `HoCat`. -/
@[simp, grind =] theorem mapHoCat_id (F : B ⥤ᵖ C) : mapHoCat (𝟙 F) = 𝟙 F.mapHoCat :=
  NatTrans.ext (funext fun ⟨_⟩ ↦ rfl)

/-- Vertical composition of strong transformations induces composition of natural transformations on
`HoCat`. -/
@[simp, grind =] theorem mapHoCat_comp {F G H : B ⥤ᵖ C} (η : F ⟶ G) (θ : G ⟶ H) :
    mapHoCat (η ≫ θ) = mapHoCat η ≫ mapHoCat θ :=
  NatTrans.ext (funext fun ⟨_⟩ ↦ rfl)

/-- Modification invariance: any invertible modification `e : η ≅ θ` between strong transformations
identifies the induced natural transformations `mapHoCat η = mapHoCat θ`. -/
theorem mapHoCat_eq_of_iso {F G : B ⥤ᵖ C} {η θ : F ⟶ G} (e : η ≅ θ) :
    mapHoCat η = mapHoCat θ :=
  NatTrans.ext (funext fun ⟨a⟩ ↦ Quotient.sound ⟨StrongTrans.isoApp e a⟩)

/-- An internal adjoint equivalence `e : F ≌ G` in the functor bicategory `B ⥤ᵖ C` induces a
natural isomorphism `F.mapHoCat ≅ G.mapHoCat`. -/
def mapHoCatIso {F G : B ⥤ᵖ C} (e : F ≌ G) : F.mapHoCat ≅ G.mapHoCat where
  hom := mapHoCat e.hom
  inv := mapHoCat e.inv
  hom_inv_id := by rw [← mapHoCat_comp, mapHoCat_eq_of_iso e.unit.symm, mapHoCat_id]
  inv_hom_id := by rw [← mapHoCat_comp, mapHoCat_eq_of_iso e.counit, mapHoCat_id]

/-- The forward natural transformation of `mapHoCatIso e` is `mapHoCat e.hom`. -/
@[simp, grind =]
theorem mapHoCatIso_hom {F G : B ⥤ᵖ C} (e : F ≌ G) : (mapHoCatIso e).hom = mapHoCat e.hom := rfl

/-- The inverse natural transformation of `mapHoCatIso e` is `mapHoCat e.inv`. -/
@[simp, grind =]
theorem mapHoCatIso_inv {F G : B ⥤ᵖ C} (e : F ≌ G) : (mapHoCatIso e).inv = mapHoCat e.inv := rfl

end StrongTrans

end Pseudofunctor

end CategoryTheory

namespace TauCeti.Biequivalence

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- Biequivalence invariance of the classifying category: every biequivalence
`E : TauCeti.Biequivalence B C` induces an equivalence of categories `HoCat B ≌ HoCat C` with
forward functor `E.functor.mapHoCat` and inverse functor `E.inverse.mapHoCat`. -/
def hoCatEquivalence (E : TauCeti.Biequivalence B C) : HoCat B ≌ HoCat C :=
  CategoryTheory.Equivalence.mk E.functor.mapHoCat E.inverse.mapHoCat
    (eqToIso Pseudofunctor.mapHoCat_id.symm ≪≫
      Pseudofunctor.StrongTrans.mapHoCatIso E.unitEquiv ≪≫
      eqToIso (Pseudofunctor.mapHoCat_comp E.functor E.inverse))
    (eqToIso (Pseudofunctor.mapHoCat_comp E.inverse E.functor).symm ≪≫
      Pseudofunctor.StrongTrans.mapHoCatIso E.counitEquiv ≪≫
      eqToIso Pseudofunctor.mapHoCat_id)

/-- The forward functor of `E.hoCatEquivalence` is `E.functor.mapHoCat`. -/
@[simp, grind =] theorem hoCatEquivalence_functor (E : TauCeti.Biequivalence B C) :
    E.hoCatEquivalence.functor = E.functor.mapHoCat := rfl

/-- The inverse functor of `E.hoCatEquivalence` is `E.inverse.mapHoCat`. -/
@[simp, grind =] theorem hoCatEquivalence_inverse (E : TauCeti.Biequivalence B C) :
    E.hoCatEquivalence.inverse = E.inverse.mapHoCat := rfl

end TauCeti.Biequivalence

/-! ### 4. Nontrivial Positive and Negative Separation Witnesses -/

namespace CategoryTheory.Bicategory

section SeparationWitnesses

/-- The identity `1`-morphism `1 ∈ ℕ` in `LocallyDiscrete (SingleObj ℕ)`. -/
def singleObjNatOne :
    LocallyDiscrete.mk (SingleObj.star ℕ) ⟶ LocallyDiscrete.mk (SingleObj.star ℕ) :=
  Quiver.Hom.toLoc (a := SingleObj.star ℕ) (b := SingleObj.star ℕ) (1 : ℕ)

/-- Definitional unfolding of `singleObjNatOne`. -/
theorem singleObjNatOne_def :
    singleObjNatOne = Quiver.Hom.toLoc (a := SingleObj.star ℕ) (b := SingleObj.star ℕ) (1 : ℕ) :=
  rfl

/-- The `1`-morphism `2 ∈ ℕ` in `LocallyDiscrete (SingleObj ℕ)`. -/
def singleObjNatTwo :
    LocallyDiscrete.mk (SingleObj.star ℕ) ⟶ LocallyDiscrete.mk (SingleObj.star ℕ) :=
  Quiver.Hom.toLoc (a := SingleObj.star ℕ) (b := SingleObj.star ℕ) (2 : ℕ)

/-- Definitional unfolding of `singleObjNatTwo`. -/
theorem singleObjNatTwo_def :
    singleObjNatTwo = Quiver.Hom.toLoc (a := SingleObj.star ℕ) (b := SingleObj.star ℕ) (2 : ℕ) :=
  rfl

/-- The endomorphism `1`-cell carrier of `LocallyDiscrete (SingleObj ℕ)` is nontrivial. -/
scoped instance instNontrivialSingleObjNatHom :
    Nontrivial (LocallyDiscrete.mk (SingleObj.star ℕ) ⟶ LocallyDiscrete.mk (SingleObj.star ℕ)) := by
  refine ⟨singleObjNatOne, singleObjNatTwo, fun h ↦ ?_⟩
  have hval : (1 : ℕ) = 2 :=
    congrArg (SingleObj.toEnd ℕ).symm (congrArg End.of (congrArg Discrete.as h))
  exact absurd hval (by decide)

/-- Positive witness: `1 ∈ ℕ` is an internal equivalence in `LocallyDiscrete (SingleObj ℕ)`. -/
theorem isEquivalence_singleObjNatOne : IsEquivalence singleObjNatOne :=
  isEquivalence_id (LocallyDiscrete.mk (SingleObj.star ℕ))

/-- Negative witness: `2 ∈ ℕ` has no left quasi-inverse in `LocallyDiscrete (SingleObj ℕ)`. -/
theorem not_hasLeftQuasiInverse_singleObjNatTwo : ¬ HasLeftQuasiInverse singleObjNatTwo := by
  rintro ⟨g, ⟨e⟩⟩
  have heq := congrArg (SingleObj.toEnd ℕ).symm
    (congrArg End.of (congrArg Discrete.as (LocallyDiscrete.eq_of_hom e.hom)))
  simp only [LocallyDiscrete.comp_as, LocallyDiscrete.id_as] at heq
  change (2 : ℕ) * ((SingleObj.toEnd ℕ).symm (End.of g.as)) = 1 at heq
  omega

/-- Negative witness: `2 ∈ ℕ` has no right quasi-inverse in `LocallyDiscrete (SingleObj ℕ)`. -/
theorem not_hasRightQuasiInverse_singleObjNatTwo : ¬ HasRightQuasiInverse singleObjNatTwo := by
  rintro ⟨h, ⟨e⟩⟩
  have heq := congrArg (SingleObj.toEnd ℕ).symm
    (congrArg End.of (congrArg Discrete.as (LocallyDiscrete.eq_of_hom e.hom)))
  simp only [LocallyDiscrete.comp_as, LocallyDiscrete.id_as] at heq
  change ((SingleObj.toEnd ℕ).symm (End.of h.as)) * 2 = 1 at heq
  omega

/-- Negative witness: `2 ∈ ℕ` is not bi-invertible in `LocallyDiscrete (SingleObj ℕ)`. -/
theorem not_isBiInvertible_singleObjNatTwo : ¬ IsBiInvertible singleObjNatTwo := by
  rw [isBiInvertible_iff]
  rintro ⟨hL, -⟩
  exact not_hasLeftQuasiInverse_singleObjNatTwo hL

/-- Negative witness: `2 ∈ ℕ` is not an internal equivalence in
`LocallyDiscrete (SingleObj ℕ)`. -/
theorem not_isEquivalence_singleObjNatTwo : ¬ IsEquivalence singleObjNatTwo := by
  rw [isEquivalence_iff_isBiInvertible]
  exact not_isBiInvertible_singleObjNatTwo

/-- `Cat.{0, 0}` is `[Nontrivial]`, witnessed by `Discrete Bool` and `Codiscrete Bool` (so
`HoCat Cat.{0, 0}` is likewise `[Nontrivial]`). -/
scoped instance instNontrivialCat : Nontrivial Cat.{0, 0} := by
  refine ⟨Cat.of (Discrete Bool), Cat.of (Codiscrete Bool), fun h ↦ ?_⟩
  let e : Discrete Bool ≌ Codiscrete Bool := Cat.equivOfIso (eqToIso h)
  have hf : e.functor.obj ⟨false⟩ ⟶ e.functor.obj ⟨true⟩ := ()
  exact Bool.false_ne_true (Discrete.eq_of_hom (e.functor.preimage hf))

/-- Constant `false` endofunctor as a `1`-morphism on `Cat.of (Discrete Bool)` in `Cat`. -/
def discreteBoolConstFalse : Cat.of (Discrete Bool) ⟶ Cat.of (Discrete Bool) :=
  ((Functor.const (Discrete Bool)).obj (Discrete.mk false)).toCatHom

/-- Definitional unfolding of `discreteBoolConstFalse`. -/
theorem discreteBoolConstFalse_def :
    discreteBoolConstFalse = ((Functor.const (Discrete Bool)).obj (Discrete.mk false)).toCatHom :=
  rfl

/-- Constant `true` endofunctor as a `1`-morphism on `Cat.of (Discrete Bool)` in `Cat`. -/
def discreteBoolConstTrue : Cat.of (Discrete Bool) ⟶ Cat.of (Discrete Bool) :=
  ((Functor.const (Discrete Bool)).obj (Discrete.mk true)).toCatHom

/-- Definitional unfolding of `discreteBoolConstTrue`. -/
theorem discreteBoolConstTrue_def :
    discreteBoolConstTrue = ((Functor.const (Discrete Bool)).obj (Discrete.mk true)).toCatHom :=
  rfl

/-- `discreteBoolConstFalse` and `discreteBoolConstTrue` are distinct `1`-morphisms in `Cat`. -/
theorem discreteBoolConstFalse_ne_discreteBoolConstTrue :
    discreteBoolConstFalse ≠ discreteBoolConstTrue := by
  intro h
  have hobj := Functor.congr_obj (congrArg Cat.Hom.toFunctor h) (Discrete.mk false)
  exact Bool.false_ne_true (congrArg Discrete.as hobj)

/-- On `Discrete Bool`, the constant `false` and constant `true` endofunctors remain distinct in
`HoCat Cat` (`[const false] ≠ [const true]`). -/
theorem quotMk_discreteBoolConstFalse_ne_quotMk_discreteBoolConstTrue :
    HoCat.quotMk discreteBoolConstFalse ≠ HoCat.quotMk discreteBoolConstTrue := by
  rw [Ne, HoCat.quotMk_eq_iff]
  rintro ⟨e⟩
  have hhom : (Discrete.mk false : Discrete Bool) ⟶ Discrete.mk true :=
    (Cat.Hom.toNatIso e).hom.app (Discrete.mk false)
  exact Bool.false_ne_true (Discrete.eq_of_hom hhom)

/-- Constant `false` endofunctor as a `1`-morphism on the indiscrete two-object groupoid
`Cat.of (Codiscrete Bool)` in `Cat`. -/
def codiscreteBoolConstFalse : Cat.of (Codiscrete Bool) ⟶ Cat.of (Codiscrete Bool) :=
  ((Functor.const (Codiscrete Bool)).obj (Codiscrete.mk false)).toCatHom

/-- Definitional unfolding of `codiscreteBoolConstFalse`. -/
theorem codiscreteBoolConstFalse_def :
    codiscreteBoolConstFalse =
      ((Functor.const (Codiscrete Bool)).obj (Codiscrete.mk false)).toCatHom :=
  rfl

/-- Constant `true` endofunctor as a `1`-morphism on the indiscrete two-object groupoid
`Cat.of (Codiscrete Bool)` in `Cat`. -/
def codiscreteBoolConstTrue : Cat.of (Codiscrete Bool) ⟶ Cat.of (Codiscrete Bool) :=
  ((Functor.const (Codiscrete Bool)).obj (Codiscrete.mk true)).toCatHom

/-- Definitional unfolding of `codiscreteBoolConstTrue`. -/
theorem codiscreteBoolConstTrue_def :
    codiscreteBoolConstTrue =
      ((Functor.const (Codiscrete Bool)).obj (Codiscrete.mk true)).toCatHom :=
  rfl

/-- On `Codiscrete Bool`, the constant `false` and constant `true` endofunctors are strictly
distinct `1`-morphisms in `Cat`. -/
theorem codiscreteBoolConstFalse_ne_codiscreteBoolConstTrue :
    codiscreteBoolConstFalse ≠ codiscreteBoolConstTrue := by
  intro h
  have hobj := Functor.congr_obj (congrArg Cat.Hom.toFunctor h) (Codiscrete.mk false)
  exact Bool.false_ne_true (congrArg Codiscrete.as hobj)

/-- On `Codiscrete Bool`, the distinct `1`-morphisms `codiscreteBoolConstFalse` and
`codiscreteBoolConstTrue` become equal in `HoCat Cat`. -/
theorem quotMk_codiscreteBoolConstFalse_eq_quotMk_codiscreteBoolConstTrue :
    HoCat.quotMk codiscreteBoolConstFalse = HoCat.quotMk codiscreteBoolConstTrue := by
  rw [HoCat.quotMk_eq_iff]
  exact ⟨Cat.Hom.isoMk Codiscrete.natIso⟩

end SeparationWitnesses

end CategoryTheory.Bicategory
