module

public import PaperLib.CategoryTheory.Exact.AlmostSplit.MinimalMorphism
public import PaperLib.CategoryTheory.Localization.ObjectProperty.Approximation
public import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Basic

/-!
# Left and Right Minimal Morphisms, Minimal Approximations, and Fitting's Lemma

This module develops the categorical theory of left and right minimal morphisms, left and right
minimal $\mathcal{P}$-approximations (`IsLeftMinimalApproximation`, `IsRightMinimalApproximation`),
uniqueness up to canonical isomorphism under/over the approximated object, single-generator
factorization and full-subcategory transfer for `TauCeti.additiveClosure` approximations, and the
bidirectional Fitting's lemma characterization of indecomposability via locality of endomorphism
rings in idempotent-complete linear categories over commutative Artinian rings. Concrete
$\mathbb{Z}/4\mathbb{Z}$-module models in `ModuleCat.{0} (ZMod 4)` witness both the existence of
non-zero, non-isomorphism minimal approximations and the strict separation between approximations
and minimal approximations.

## Main declarations

- `CategoryTheory.isLeftMinimal_of_epi`, `CategoryTheory.isRightMinimal_of_mono`,
  `CategoryTheory.isLeftMinimal_map_iff`, `CategoryTheory.isRightMinimal_map_iff`:
  epimorphism/monomorphism specializations and preservation/reflection along fully faithful
  functors for `PaperLib.CategoryTheory.IsLeftMinimal` and
  `PaperLib.CategoryTheory.IsRightMinimal`.
- `CategoryTheory.isoOfBiIsIso`: upgrades a pair of morphisms $u : Q_1 \to Q_2$ and
  $v : Q_2 \to Q_1$ whose two composites $u \circ v$ and $v \circ u$ are isomorphisms into an
  isomorphism $Q_1 \cong Q_2$.
- `CategoryTheory.isLocalRing_end_iff_indecomposable`, `CategoryTheory.indecomposable_map_iff`:
  Fitting's lemma equivalence between `IsLocalRing (End X)` and `Indecomposable X` in an
  idempotent-complete linear category over a commutative Artinian ring, together with transfer of
  `Indecomposable` along fully faithful additive functors out of idempotent-complete categories.
- `CategoryTheory.ObjectProperty.IsLeftMinimalApproximation`,
  `CategoryTheory.ObjectProperty.IsRightMinimalApproximation`,
  `CategoryTheory.ObjectProperty.isoOfIsLeftMinimalApproximation`,
  `CategoryTheory.ObjectProperty.isoOfIsRightMinimalApproximation`: left and right minimal
  $\mathcal{P}$-approximations and canonical uniqueness isomorphisms under/over the approximated
  object.
- `CategoryTheory.ObjectProperty.isLeftApproximation_additiveClosure_iff`,
  `CategoryTheory.ObjectProperty.isRightApproximation_additiveClosure_iff`,
  `CategoryTheory.ObjectProperty.isLeftMinimalApproximation_additiveClosure_map_iff`,
  `CategoryTheory.ObjectProperty.isRightMinimalApproximation_additiveClosure_map_iff`:
  single-object factorization criteria and full-subcategory transfer for approximations with
  respect to `TauCeti.additiveClosure Q`.
- `ModuleCat.spanTwoZModFour`, `ModuleCat.inclSpanTwoHom`, `ModuleCat.projSpanTwoHom`,
  `ModuleCat.isLeftMinimalApproximation_inclSpanTwoHom`,
  `ModuleCat.isLeftApproximation_zmod_four_biprod_inl`,
  `ModuleCat.not_isLeftMinimal_zmod_four_biprod_inl`,
  `ModuleCat.isRightMinimalApproximation_projSpanTwoHom`,
  `ModuleCat.isRightApproximation_zmod_four_biprod_fst`,
  `ModuleCat.not_isRightMinimal_zmod_four_biprod_fst`: concrete `ModuleCat (ZMod 4)` minimal and
  non-minimal `TauCeti.additiveClosure` approximations.
-/

@[expose] public section

universe w v v' u u'

namespace CategoryTheory

open CategoryTheory.Category CategoryTheory.Limits Opposite
open PaperLib.CategoryTheory (IsLeftMinimal IsRightMinimal IsLeftMinimal.of_epi
  IsRightMinimal.of_mono isLeftMinimal_iff isRightMinimal_iff isLeftMinimal_id isRightMinimal_id
  isLeftMinimal_op_iff isRightMinimal_op_iff isLeftMinimal_iso_comp_iff isLeftMinimal_comp_iso_iff
  isRightMinimal_iso_comp_iff isRightMinimal_comp_iso_iff)

section MinimalMorphisms
variable {C : Type u} [Category.{v} C]

/-- Every epimorphism `f : X ⟶ Y` is left minimal. -/
lemma isLeftMinimal_of_epi {X Y : C} (f : X ⟶ Y) [Epi f] : IsLeftMinimal f :=
  IsLeftMinimal.of_epi f

/-- Every monomorphism `f : X ⟶ Y` is right minimal. -/
lemma isRightMinimal_of_mono {X Y : C} (f : X ⟶ Y) [Mono f] : IsRightMinimal f :=
  IsRightMinimal.of_mono f

/-- Left minimality is preserved and reflected by any fully faithful functor `ι : D ⥤ C`. -/
theorem isLeftMinimal_map_iff {D : Type u'} [Category.{v'} D] (ι : D ⥤ C)
    [ι.Full] [ι.Faithful] {X Y : D} (f : X ⟶ Y) :
    IsLeftMinimal (ι.map f) ↔ IsLeftMinimal f :=
  PaperLib.CategoryTheory.Functor.isLeftMinimal_map_iff ι f

/-- Right minimality is preserved and reflected by any fully faithful functor `ι : D ⥤ C`. -/
theorem isRightMinimal_map_iff {D : Type u'} [Category.{v'} D] (ι : D ⥤ C)
    [ι.Full] [ι.Faithful] {X Y : D} (f : X ⟶ Y) :
    IsRightMinimal (ι.map f) ↔ IsRightMinimal f :=
  PaperLib.CategoryTheory.Functor.isRightMinimal_map_iff ι f

/-- Construct an isomorphism `Q₁ ≅ Q₂` with forward morphism `u` from morphisms `u : Q₁ ⟶ Q₂` and
`v : Q₂ ⟶ Q₁` whose two composites `u ≫ v` and `v ≫ u` are isomorphisms. -/
noncomputable def isoOfBiIsIso {Q₁ Q₂ : C} (u : Q₁ ⟶ Q₂) (v : Q₂ ⟶ Q₁)
    (huv : IsIso (u ≫ v)) (hvu : IsIso (v ≫ u)) : Q₁ ≅ Q₂ where
  hom := u
  inv := v ≫ @inv _ _ _ _ (u ≫ v) huv
  hom_inv_id := by
    rw [← assoc, @IsIso.hom_inv_id _ _ _ _ (u ≫ v) huv]
  inv_hom_id := by
    have hur : u ≫ (v ≫ @inv _ _ _ _ (u ≫ v) huv) = 𝟙 Q₁ := by
      rw [← assoc, @IsIso.hom_inv_id _ _ _ _ (u ≫ v) huv]
    have hlu : (@inv _ _ _ _ (v ≫ u) hvu ≫ v) ≫ u = 𝟙 Q₂ := by
      rw [assoc, @IsIso.inv_hom_id _ _ _ _ (v ≫ u) hvu]
    have hlr : @inv _ _ _ _ (v ≫ u) hvu ≫ v = v ≫ @inv _ _ _ _ (u ≫ v) huv := by
      rw [← comp_id (@inv _ _ _ _ (v ≫ u) hvu ≫ v), ← hur, ← assoc, hlu, id_comp]
    exact hlr ▸ hlu

/-- The forward morphism of `CategoryTheory.isoOfBiIsIso u v huv hvu` is `u`. -/
@[simp]
lemma isoOfBiIsIso_hom {Q₁ Q₂ : C} (u : Q₁ ⟶ Q₂) (v : Q₂ ⟶ Q₁)
    (huv : IsIso (u ≫ v)) (hvu : IsIso (v ≫ u)) :
    (isoOfBiIsIso u v huv hvu).hom = u := rfl

/-- The inverse morphism of `CategoryTheory.isoOfBiIsIso u v huv hvu` is `v ≫ inv (u ≫ v)`. -/
@[simp]
lemma isoOfBiIsIso_inv {Q₁ Q₂ : C} (u : Q₁ ⟶ Q₂) (v : Q₂ ⟶ Q₁)
    (huv : IsIso (u ≫ v)) (hvu : IsIso (v ≫ u)) :
    (isoOfBiIsIso u v huv hvu).inv = v ≫ @inv _ _ _ _ (u ≫ v) huv := rfl

/-- Definitional characterization of the forward morphism of `isoOfBiIsIso`. -/
lemma isoOfBiIsIso_def {Q₁ Q₂ : C} (u : Q₁ ⟶ Q₂) (v : Q₂ ⟶ Q₁)
    (huv : IsIso (u ≫ v)) (hvu : IsIso (v ≫ u)) :
    (isoOfBiIsIso u v huv hvu).hom = u := rfl

end MinimalMorphisms

section FittingAndIndecomposableTransfer

/-- **Fitting's Lemma Equivalence**: in an idempotent-complete `R`-linear category with binary
biproducts over a commutative Artinian ring `R`, an object `X` whose endomorphism `R`-module
`X ⟶ X` is finitely generated has a local endomorphism ring `End X` if and only if `X` is
indecomposable. -/
theorem isLocalRing_end_iff_indecomposable (R : Type w) [CommRing R] [IsArtinianRing R]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [HasBinaryBiproducts C]
    [IsIdempotentComplete C] (X : C) [Module.Finite R (X ⟶ X)] :
    IsLocalRing (End X) ↔ Indecomposable X :=
  ⟨fun _ ↦ TauCeti.indecomposable_of_isLocalRing_end,
    TauCeti.isLocalRing_end_of_indecomposable (R := R)⟩

/-- Along a fully faithful additive functor `ι : D ⥤ C` between preadditive categories with binary
biproducts where `D` is idempotent-complete, `ι.obj X` is indecomposable in `C` if and only if `X`
is indecomposable in `D`. -/
theorem indecomposable_map_iff {C : Type u} [Category.{v} C] [Preadditive C]
    [HasBinaryBiproducts C] {D : Type u'} [Category.{v'} D] [Preadditive D]
    [HasBinaryBiproducts D] [IsIdempotentComplete D] (ι : D ⥤ C) [ι.Full] [ι.Faithful]
    [ι.Additive] (X : D) :
    Indecomposable (ι.obj X) ↔ Indecomposable X := by
  refine ⟨fun hιX ↦ ⟨fun h0 ↦ hιX.1 (ι.map_isZero h0), fun Y Z e ↦ ?_⟩, fun hX ↦
    ι.indecomposable_obj_of_map_bijective hX ⟨ι.map_injective, ι.map_surjective⟩⟩
  let eBiprod : ι.obj (Y ⊞ Z) ≅ ι.obj Y ⊞ ι.obj Z :=
    { hom := biprod.lift (ι.map biprod.fst) (ι.map biprod.snd)
      inv := biprod.desc (ι.map biprod.inl) (ι.map biprod.inr)
      hom_inv_id := by
        rw [biprod.lift_desc, ← ι.map_comp, ← ι.map_comp, ← ι.map_add, biprod.total, ι.map_id]
      inv_hom_id := by
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp }
  have isZero_of_map : ∀ {W : D}, IsZero (ι.obj W) → IsZero W := fun {W} hW ↦
    (IsZero.iff_id_eq_zero W).mpr <|
      ι.map_injective (by rw [ι.map_id, ι.map_zero, (IsZero.iff_id_eq_zero _).mp hW])
  exact (hιX.2 (ι.obj Y) (ι.obj Z) ((ι.mapIso e).trans eBiprod)).imp
    isZero_of_map isZero_of_map

end FittingAndIndecomposableTransfer

namespace ObjectProperty

open PaperLib.CategoryTheory.ObjectProperty (IsLeftApproximation IsRightApproximation
  isLeftApproximation_id isRightApproximation_id isLeftApproximation_op_iff
  isRightApproximation_op_iff isLeftApproximation_iff_of_iso isRightApproximation_iff_of_iso
  isLeftApproximation_iff isRightApproximation_iff)

section MinimalApproximations
variable {C : Type u} [Category.{v} C]

/-- Given an object property `P` on a category `C`, a morphism `f : X ⟶ B` is a left minimal
`P`-approximation of `X` if `f` is both a left `P`-approximation and left minimal. -/
def IsLeftMinimalApproximation (P : ObjectProperty C) {X B : C} (f : X ⟶ B) : Prop :=
  IsLeftApproximation P f ∧ IsLeftMinimal f

/-- Propositional equality unfolding `P.IsLeftMinimalApproximation f`. -/
lemma isLeftMinimalApproximation_def (P : ObjectProperty C) {X B : C} (f : X ⟶ B) :
    P.IsLeftMinimalApproximation f = (IsLeftApproximation P f ∧ IsLeftMinimal f) := rfl

/-- A morphism `f : X ⟶ B` is a left minimal `P`-approximation if and only if it is both a left
`P`-approximation and left minimal. -/
@[simp, grind =]
lemma isLeftMinimalApproximation_iff (P : ObjectProperty C) {X B : C} (f : X ⟶ B) :
    P.IsLeftMinimalApproximation f ↔ IsLeftApproximation P f ∧ IsLeftMinimal f := Iff.rfl

/-- Every left minimal `P`-approximation is a left `P`-approximation. -/
lemma IsLeftMinimalApproximation.isLeftApproximation {P : ObjectProperty C} {X B : C}
    {f : X ⟶ B} (hf : P.IsLeftMinimalApproximation f) : IsLeftApproximation P f := hf.1

/-- Every left minimal `P`-approximation is left minimal. -/
lemma IsLeftMinimalApproximation.isLeftMinimal {P : ObjectProperty C} {X B : C}
    {f : X ⟶ B} (hf : P.IsLeftMinimalApproximation f) : IsLeftMinimal f := hf.2

/-- The target `B` of a left minimal `P`-approximation `f : X ⟶ B` satisfies `P B`. -/
lemma IsLeftMinimalApproximation.prop {P : ObjectProperty C} {X B : C}
    {f : X ⟶ B} (hf : P.IsLeftMinimalApproximation f) : P B := hf.1.prop

/-- Given an object property `P` on a category `C`, a morphism `f : A ⟶ X` is a right minimal
`P`-approximation of `X` if `f` is both a right `P`-approximation and right minimal. -/
def IsRightMinimalApproximation (P : ObjectProperty C) {A X : C} (f : A ⟶ X) : Prop :=
  IsRightApproximation P f ∧ IsRightMinimal f

/-- Propositional equality unfolding `P.IsRightMinimalApproximation f`. -/
lemma isRightMinimalApproximation_def (P : ObjectProperty C) {A X : C} (f : A ⟶ X) :
    P.IsRightMinimalApproximation f = (IsRightApproximation P f ∧ IsRightMinimal f) := rfl

/-- A morphism `f : A ⟶ X` is a right minimal `P`-approximation if and only if it is both a right
`P`-approximation and right minimal. -/
@[simp, grind =]
lemma isRightMinimalApproximation_iff (P : ObjectProperty C) {A X : C} (f : A ⟶ X) :
    P.IsRightMinimalApproximation f ↔ IsRightApproximation P f ∧ IsRightMinimal f := Iff.rfl

/-- Every right minimal `P`-approximation is a right `P`-approximation. -/
lemma IsRightMinimalApproximation.isRightApproximation {P : ObjectProperty C} {A X : C}
    {f : A ⟶ X} (hf : P.IsRightMinimalApproximation f) : IsRightApproximation P f := hf.1

/-- Every right minimal `P`-approximation is right minimal. -/
lemma IsRightMinimalApproximation.isRightMinimal {P : ObjectProperty C} {A X : C}
    {f : A ⟶ X} (hf : P.IsRightMinimalApproximation f) : IsRightMinimal f := hf.2

/-- The source `A` of a right minimal `P`-approximation `f : A ⟶ X` satisfies `P A`. -/
lemma IsRightMinimalApproximation.prop {P : ObjectProperty C} {A X : C}
    {f : A ⟶ X} (hf : P.IsRightMinimalApproximation f) : P A := hf.1.prop

/-- For any object `X` satisfying `P X`, `𝟙 X` is a left minimal `P`-approximation of `X`. -/
lemma isLeftMinimalApproximation_id {P : ObjectProperty C} {X : C} (hX : P X) :
    P.IsLeftMinimalApproximation (𝟙 X) :=
  ⟨isLeftApproximation_id hX, isLeftMinimal_id X⟩

/-- For any object `X` satisfying `P X`, `𝟙 X` is a right minimal `P`-approximation of `X`. -/
lemma isRightMinimalApproximation_id {P : ObjectProperty C} {X : C} (hX : P X) :
    P.IsRightMinimalApproximation (𝟙 X) :=
  ⟨isRightApproximation_id hX, isRightMinimal_id X⟩

/-- Opposite-category duality: `f.op` in `Cᵒᵖ` is a left minimal `P.op`-approximation if and only
if `f` is a right minimal `P`-approximation in `C`. -/
@[grind =]
lemma isLeftMinimalApproximation_op_iff (P : ObjectProperty C) {A X : C} (f : A ⟶ X) :
    P.op.IsLeftMinimalApproximation f.op ↔ P.IsRightMinimalApproximation f := by
  rw [isLeftMinimalApproximation_iff, isRightMinimalApproximation_iff,
    isLeftApproximation_op_iff, isLeftMinimal_op_iff]

/-- Opposite-category duality: `f.op` in `Cᵒᵖ` is a right minimal `P.op`-approximation if and only
if `f` is a left minimal `P`-approximation in `C`. -/
@[grind =]
lemma isRightMinimalApproximation_op_iff (P : ObjectProperty C) {X B : C} (f : X ⟶ B) :
    P.op.IsRightMinimalApproximation f.op ↔ P.IsLeftMinimalApproximation f := by
  rw [isRightMinimalApproximation_iff, isLeftMinimalApproximation_iff,
    isRightApproximation_op_iff, isRightMinimal_op_iff]

/-- Opposite-category duality: `f.unop` in `C` is a left minimal `P.unop`-approximation if and
only if `f` is a right minimal `P`-approximation in `Cᵒᵖ`. -/
@[grind =]
lemma isLeftMinimalApproximation_unop_iff (P : ObjectProperty Cᵒᵖ) {X B : Cᵒᵖ} (f : X ⟶ B) :
    P.unop.IsLeftMinimalApproximation f.unop ↔ P.IsRightMinimalApproximation f := by
  rw [← isRightMinimalApproximation_op_iff, op_unop, Quiver.Hom.op_unop]

/-- Opposite-category duality: `f.unop` in `C` is a right minimal `P.unop`-approximation if and
only if `f` is a left minimal `P`-approximation in `Cᵒᵖ`. -/
@[grind =]
lemma isRightMinimalApproximation_unop_iff (P : ObjectProperty Cᵒᵖ) {A X : Cᵒᵖ} (f : A ⟶ X) :
    P.unop.IsRightMinimalApproximation f.unop ↔ P.IsLeftMinimalApproximation f := by
  rw [← isLeftMinimalApproximation_op_iff, op_unop, Quiver.Hom.op_unop]

/-- Isomorphism invariance of `IsLeftMinimalApproximation` when `P` is closed under
isomorphisms. -/
lemma isLeftMinimalApproximation_iff_of_iso {P : ObjectProperty C} [P.IsClosedUnderIsomorphisms]
    {X₁ B₁ X₂ B₂ : C} {f₁ : X₁ ⟶ B₁} {f₂ : X₂ ⟶ B₂}
    (eX : X₁ ≅ X₂) (eB : B₁ ≅ B₂) (comm : eX.hom ≫ f₂ = f₁ ≫ eB.hom) :
    P.IsLeftMinimalApproximation f₁ ↔ P.IsLeftMinimalApproximation f₂ := by
  rw [isLeftMinimalApproximation_iff, isLeftMinimalApproximation_iff,
    isLeftApproximation_iff_of_iso eX eB comm,
    ← isLeftMinimal_iso_comp_iff (f := f₂) eX.hom, comm,
    isLeftMinimal_comp_iso_iff (f := f₁) eB.hom]

/-- Stability of left minimal `P`-approximations along commutative isomorphism squares when `P` is
isomorphism-closed. -/
lemma IsLeftMinimalApproximation.of_iso {P : ObjectProperty C} [P.IsClosedUnderIsomorphisms]
    {X₁ B₁ X₂ B₂ : C} {f₁ : X₁ ⟶ B₁} {f₂ : X₂ ⟶ B₂} (hf₁ : P.IsLeftMinimalApproximation f₁)
    (eX : X₁ ≅ X₂) (eB : B₁ ≅ B₂) (comm : eX.hom ≫ f₂ = f₁ ≫ eB.hom) :
    P.IsLeftMinimalApproximation f₂ :=
  (isLeftMinimalApproximation_iff_of_iso eX eB comm).mp hf₁

/-- Isomorphism invariance of `IsRightMinimalApproximation` when `P` is closed under
isomorphisms. -/
lemma isRightMinimalApproximation_iff_of_iso {P : ObjectProperty C} [P.IsClosedUnderIsomorphisms]
    {A₁ X₁ A₂ X₂ : C} {f₁ : A₁ ⟶ X₁} {f₂ : A₂ ⟶ X₂}
    (eA : A₁ ≅ A₂) (eX : X₁ ≅ X₂) (comm : eA.hom ≫ f₂ = f₁ ≫ eX.hom) :
    P.IsRightMinimalApproximation f₁ ↔ P.IsRightMinimalApproximation f₂ := by
  rw [isRightMinimalApproximation_iff, isRightMinimalApproximation_iff,
    isRightApproximation_iff_of_iso eA eX comm,
    ← isRightMinimal_iso_comp_iff (f := f₂) eA.hom, comm,
    isRightMinimal_comp_iso_iff (f := f₁) eX.hom]

/-- Stability of right minimal `P`-approximations along commutative isomorphism squares when `P`
is isomorphism-closed. -/
lemma IsRightMinimalApproximation.of_iso {P : ObjectProperty C} [P.IsClosedUnderIsomorphisms]
    {A₁ X₁ A₂ X₂ : C} {f₁ : A₁ ⟶ X₁} {f₂ : A₂ ⟶ X₂} (hf₁ : P.IsRightMinimalApproximation f₁)
    (eA : A₁ ≅ A₂) (eX : X₁ ≅ X₂) (comm : eA.hom ≫ f₂ = f₁ ≫ eX.hom) :
    P.IsRightMinimalApproximation f₂ :=
  (isRightMinimalApproximation_iff_of_iso eA eX comm).mp hf₁

/-- Any endomorphism `ψB : B ⟶ B` intertwining a left minimal `P`-approximation `f : X ⟶ B` with
an automorphism `ψX : X ⟶ X` (`ψX ≫ f = f ≫ ψB`) is an isomorphism. -/
theorem IsLeftMinimalApproximation.isIso_of_comm {P : ObjectProperty C} {X B : C} {f : X ⟶ B}
    (hf : P.IsLeftMinimalApproximation f) {ψX : X ⟶ X} {ψB : B ⟶ B} [IsIso ψX]
    (hcomm : ψX ≫ f = f ≫ ψB) : IsIso ψB := by
  let χ : B ⟶ B := hf.isLeftApproximation.desc hf.prop (inv ψX ≫ f)
  have hχ : f ≫ χ = inv ψX ≫ f := hf.isLeftApproximation.comp_desc hf.prop (inv ψX ≫ f)
  have : IsIso (ψB ≫ χ) := hf.isLeftMinimal.isIso_of_comp_eq
    (by rw [← assoc, ← hcomm, assoc, hχ, IsIso.hom_inv_id_assoc])
  let ρ : B ⟶ B := χ ≫ inv (ψB ≫ χ)
  have hρR : ψB ≫ ρ = 𝟙 B := by
    change ψB ≫ χ ≫ inv (ψB ≫ χ) = 𝟙 B
    rw [← assoc, IsIso.hom_inv_id]
  have hfρ : f ≫ ρ = inv ψX ≫ f := by
    rw [← cancel_epi ψX, IsIso.hom_inv_id_assoc, ← assoc, hcomm, assoc, hρR, comp_id]
  have : IsIso (ρ ≫ ψB) := hf.isLeftMinimal.isIso_of_comp_eq
    (by rw [← assoc, hfρ, assoc, ← hcomm, IsIso.inv_hom_id_assoc])
  have hidem : (ρ ≫ ψB) ≫ (ρ ≫ ψB) = (ρ ≫ ψB) ≫ 𝟙 B := by
    rw [comp_id, assoc, ← assoc ψB, hρR, id_comp]
  exact ⟨⟨ρ, hρR, (cancel_epi (ρ ≫ ψB)).mp hidem⟩⟩

/-- Any endomorphism `ψA : A ⟶ A` intertwining a right minimal `P`-approximation `f : A ⟶ X` with
an automorphism `ψX : X ⟶ X` (`ψA ≫ f = f ≫ ψX`) is an isomorphism. -/
theorem IsRightMinimalApproximation.isIso_of_comm {P : ObjectProperty C} {A X : C} {f : A ⟶ X}
    (hf : P.IsRightMinimalApproximation f) {ψA : A ⟶ A} {ψX : X ⟶ X} [IsIso ψX]
    (hcomm : ψA ≫ f = f ≫ ψX) : IsIso ψA := by
  have : IsIso ψX.op := inferInstance
  have hIsoOp : IsIso ψA.op :=
    ((isLeftMinimalApproximation_op_iff P f).mpr hf).isIso_of_comm (ψX := ψX.op)
      (by rw [← op_comp, ← op_comp, hcomm])
  exact isIso_of_op ψA

/-- Any two left minimal `P`-approximations `f₁ : X ⟶ B₁` and `f₂ : X ⟶ B₂` of the same object
`X` are canonically isomorphic under `X`. -/
noncomputable def isoOfIsLeftMinimalApproximation {P : ObjectProperty C} {X B₁ B₂ : C}
    {f₁ : X ⟶ B₁} {f₂ : X ⟶ B₂} (h₁ : P.IsLeftMinimalApproximation f₁)
    (h₂ : P.IsLeftMinimalApproximation f₂) : B₁ ≅ B₂ :=
  isoOfBiIsIso
    (h₁.isLeftApproximation.desc h₂.prop f₂)
    (h₂.isLeftApproximation.desc h₁.prop f₁)
    (h₁.isLeftMinimal.isIso_of_comp_eq (by
      rw [← assoc, h₁.isLeftApproximation.comp_desc, h₂.isLeftApproximation.comp_desc]))
    (h₂.isLeftMinimal.isIso_of_comp_eq (by
      rw [← assoc, h₂.isLeftApproximation.comp_desc, h₁.isLeftApproximation.comp_desc]))

/-- Definitional characterization of the forward morphism of `isoOfIsLeftMinimalApproximation` as
the chosen descent of `f₂` along `f₁`. -/
lemma isoOfIsLeftMinimalApproximation_hom_def {P : ObjectProperty C} {X B₁ B₂ : C}
    {f₁ : X ⟶ B₁} {f₂ : X ⟶ B₂} (h₁ : P.IsLeftMinimalApproximation f₁)
    (h₂ : P.IsLeftMinimalApproximation f₂) :
    (isoOfIsLeftMinimalApproximation h₁ h₂).hom = h₁.isLeftApproximation.desc h₂.prop f₂ := rfl

/-- The canonical isomorphism `isoOfIsLeftMinimalApproximation h₁ h₂` commutes with `f₁` and `f₂`
under `X`. -/
@[simp, grind =]
lemma comp_isoOfIsLeftMinimalApproximation_hom {P : ObjectProperty C} {X B₁ B₂ : C}
    {f₁ : X ⟶ B₁} {f₂ : X ⟶ B₂} (h₁ : P.IsLeftMinimalApproximation f₁)
    (h₂ : P.IsLeftMinimalApproximation f₂) :
    f₁ ≫ (isoOfIsLeftMinimalApproximation h₁ h₂).hom = f₂ :=
  h₁.isLeftApproximation.comp_desc h₂.prop f₂

/-- The inverse of `isoOfIsLeftMinimalApproximation h₁ h₂` carries `f₂` back to `f₁`. -/
@[simp, grind =]
lemma comp_isoOfIsLeftMinimalApproximation_inv {P : ObjectProperty C} {X B₁ B₂ : C}
    {f₁ : X ⟶ B₁} {f₂ : X ⟶ B₂} (h₁ : P.IsLeftMinimalApproximation f₁)
    (h₂ : P.IsLeftMinimalApproximation f₂) :
    f₂ ≫ (isoOfIsLeftMinimalApproximation h₁ h₂).inv = f₁ := by
  rw [← cancel_mono (isoOfIsLeftMinimalApproximation h₁ h₂).hom, assoc,
    Iso.inv_hom_id, comp_id, comp_isoOfIsLeftMinimalApproximation_hom]

/-- Any two right minimal `P`-approximations `f₁ : A₁ ⟶ X` and `f₂ : A₂ ⟶ X` of the same object
`X` are canonically isomorphic over `X`. -/
noncomputable def isoOfIsRightMinimalApproximation {P : ObjectProperty C} {A₁ A₂ X : C}
    {f₁ : A₁ ⟶ X} {f₂ : A₂ ⟶ X} (h₁ : P.IsRightMinimalApproximation f₁)
    (h₂ : P.IsRightMinimalApproximation f₂) : A₁ ≅ A₂ :=
  isoOfBiIsIso
    (h₂.isRightApproximation.lift h₁.prop f₁)
    (h₁.isRightApproximation.lift h₂.prop f₂)
    (h₁.isRightMinimal.isIso_of_comp_eq (by
      rw [assoc, h₁.isRightApproximation.lift_comp, h₂.isRightApproximation.lift_comp]))
    (h₂.isRightMinimal.isIso_of_comp_eq (by
      rw [assoc, h₂.isRightApproximation.lift_comp, h₁.isRightApproximation.lift_comp]))

/-- Definitional characterization of the forward morphism of `isoOfIsRightMinimalApproximation` as
the chosen lift of `f₁` along `f₂`. -/
lemma isoOfIsRightMinimalApproximation_hom_def {P : ObjectProperty C} {A₁ A₂ X : C}
    {f₁ : A₁ ⟶ X} {f₂ : A₂ ⟶ X} (h₁ : P.IsRightMinimalApproximation f₁)
    (h₂ : P.IsRightMinimalApproximation f₂) :
    (isoOfIsRightMinimalApproximation h₁ h₂).hom = h₂.isRightApproximation.lift h₁.prop f₁ := rfl

/-- The canonical isomorphism `isoOfIsRightMinimalApproximation h₁ h₂` commutes with `f₁` and `f₂`
over `X`. -/
@[simp, grind =]
lemma isoOfIsRightMinimalApproximation_hom_comp {P : ObjectProperty C} {A₁ A₂ X : C}
    {f₁ : A₁ ⟶ X} {f₂ : A₂ ⟶ X} (h₁ : P.IsRightMinimalApproximation f₁)
    (h₂ : P.IsRightMinimalApproximation f₂) :
    (isoOfIsRightMinimalApproximation h₁ h₂).hom ≫ f₂ = f₁ :=
  h₂.isRightApproximation.lift_comp h₁.prop f₁

/-- The inverse of `isoOfIsRightMinimalApproximation h₁ h₂` carries `f₁` back to `f₂`. -/
@[simp, grind =]
lemma isoOfIsRightMinimalApproximation_inv_comp {P : ObjectProperty C} {A₁ A₂ X : C}
    {f₁ : A₁ ⟶ X} {f₂ : A₂ ⟶ X} (h₁ : P.IsRightMinimalApproximation f₁)
    (h₂ : P.IsRightMinimalApproximation f₂) :
    (isoOfIsRightMinimalApproximation h₁ h₂).inv ≫ f₁ = f₂ := by
  rw [← cancel_epi (isoOfIsRightMinimalApproximation h₁ h₂).hom,
    Iso.hom_inv_id_assoc, isoOfIsRightMinimalApproximation_hom_comp]

end MinimalApproximations

section AdditiveClosureApproximations

/-- In a preadditive category with finite biproducts, a morphism `f : X ⟶ Q'` is a left
`TauCeti.additiveClosure Q`-approximation if and only if `Q'` lies in `TauCeti.additiveClosure Q`
and every morphism `X ⟶ Q` into the single generator `Q` factors through `f`. -/
theorem isLeftApproximation_additiveClosure_iff {C : Type u} [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] (Q : C) {X Q' : C} (f : X ⟶ Q') :
    IsLeftApproximation (TauCeti.additiveClosure Q) f ↔
      TauCeti.additiveClosure Q Q' ∧ ∀ g : X ⟶ Q, ∃ h : Q' ⟶ Q, f ≫ h = g := by
  rw [isLeftApproximation_iff]
  refine ⟨fun ⟨hQ', hf⟩ ↦ ⟨hQ', hf (TauCeti.additiveClosure_self Q)⟩, ?_⟩
  rintro ⟨hQ', hfac⟩
  refine ⟨hQ', fun W hW g ↦ ?_⟩
  obtain ⟨m, ⟨r⟩⟩ := TauCeti.additiveClosure_iff.mp hW
  have hi : ∀ i : Fin m, ∃ h : Q' ⟶ Q, f ≫ h = g ≫ r.i ≫ biproduct.π (fun _ : Fin m ↦ Q) i :=
    fun _ ↦ hfac _
  refine ⟨biproduct.lift (fun i ↦ (hi i).choose) ≫ r.r, ?_⟩
  have hlift : f ≫ biproduct.lift (fun i ↦ (hi i).choose) = g ≫ r.i := by
    apply biproduct.hom_ext
    intro i
    rw [assoc, biproduct.lift_π, (hi i).choose_spec, assoc]
  rw [← assoc, hlift, assoc, r.retract, comp_id]

/-- In a preadditive category with finite biproducts, a morphism `f : Q' ⟶ X` is a right
`TauCeti.additiveClosure Q`-approximation if and only if `Q'` lies in `TauCeti.additiveClosure Q`
and every morphism `Q ⟶ X` out of the single generator `Q` factors through `f`. -/
theorem isRightApproximation_additiveClosure_iff {C : Type u} [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] (Q : C) {Q' X : C} (f : Q' ⟶ X) :
    IsRightApproximation (TauCeti.additiveClosure Q) f ↔
      TauCeti.additiveClosure Q Q' ∧ ∀ g : Q ⟶ X, ∃ h : Q ⟶ Q', h ≫ f = g := by
  rw [isRightApproximation_iff]
  refine ⟨fun ⟨hQ', hf⟩ ↦ ⟨hQ', hf (TauCeti.additiveClosure_self Q)⟩, ?_⟩
  rintro ⟨hQ', hfac⟩
  refine ⟨hQ', fun W hW g ↦ ?_⟩
  obtain ⟨m, ⟨r⟩⟩ := TauCeti.additiveClosure_iff.mp hW
  have hi : ∀ i : Fin m, ∃ h : Q ⟶ Q', h ≫ f = biproduct.ι (fun _ : Fin m ↦ Q) i ≫ r.r ≫ g :=
    fun _ ↦ hfac _
  refine ⟨r.i ≫ biproduct.desc (fun i ↦ (hi i).choose), ?_⟩
  have hdesc : biproduct.desc (fun i ↦ (hi i).choose) ≫ f = r.r ≫ g := by
    apply biproduct.hom_ext'
    intro i
    rw [biproduct.ι_desc_assoc, (hi i).choose_spec]
  rw [assoc, hdesc, ← assoc, r.retract, id_comp]

private lemma additiveClosure_map_iff_aux {C : Type u} [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] {D : Type u'} [Category.{v'} D] [Preadditive D]
    [HasFiniteBiproducts D] (ι : D ⥤ C) [ι.Full] [ι.Faithful] [ι.Additive] (Q X : D) :
    TauCeti.additiveClosure (ι.obj Q) (ι.obj X) ↔ TauCeti.additiveClosure Q X := by
  rw [TauCeti.additiveClosure_iff, TauCeti.additiveClosure_iff]
  constructor
  · rintro ⟨m, ⟨r⟩⟩
    let e : ι.obj (⨁ fun _ : Fin m ↦ Q) ≅ ⨁ fun _ : Fin m ↦ ι.obj Q :=
      ι.mapBiproduct (fun _ : Fin m ↦ Q)
    let r' : Retract (ι.obj X) (ι.obj (⨁ fun _ : Fin m ↦ Q)) := r.trans e.symm.retract
    exact ⟨m, ⟨{
      i := ι.preimage r'.i
      r := ι.preimage r'.r
      retract := ι.map_injective
        (by rw [ι.map_comp, ι.map_preimage, ι.map_preimage, r'.retract, ι.map_id]) }⟩⟩
  · rintro ⟨m, ⟨r⟩⟩
    let e : ι.obj (⨁ fun _ : Fin m ↦ Q) ≅ ⨁ fun _ : Fin m ↦ ι.obj Q :=
      ι.mapBiproduct (fun _ : Fin m ↦ Q)
    exact ⟨m, ⟨(r.map ι).trans e.retract⟩⟩

/-- Left `TauCeti.additiveClosure`-approximations are preserved and reflected by any fully faithful
additive functor between preadditive categories with finite biproducts. -/
theorem isLeftApproximation_additiveClosure_map_iff {C : Type u} [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] {D : Type u'} [Category.{v'} D] [Preadditive D]
    [HasFiniteBiproducts D] (ι : D ⥤ C) [ι.Full] [ι.Faithful] [ι.Additive]
    (Q : D) {X Q' : D} (f : X ⟶ Q') :
    IsLeftApproximation (TauCeti.additiveClosure (ι.obj Q)) (ι.map f) ↔
      IsLeftApproximation (TauCeti.additiveClosure Q) f := by
  rw [isLeftApproximation_additiveClosure_iff, isLeftApproximation_additiveClosure_iff,
    additiveClosure_map_iff_aux ι Q Q']
  refine and_congr_right' ⟨fun h g ↦ ?_, fun h g' ↦ ?_⟩
  · obtain ⟨h', hh'⟩ := h (ι.map g)
    exact ⟨ι.preimage h', ι.map_injective (by rw [ι.map_comp, ι.map_preimage, hh'])⟩
  · obtain ⟨h₀, hh₀⟩ := h (ι.preimage g')
    exact ⟨ι.map h₀, by rw [← ι.map_comp, hh₀, ι.map_preimage]⟩

/-- Left minimal `TauCeti.additiveClosure`-approximations are preserved and reflected by any fully
faithful additive functor between preadditive categories with finite biproducts. -/
theorem isLeftMinimalApproximation_additiveClosure_map_iff {C : Type u} [Category.{v} C]
    [Preadditive C] [HasFiniteBiproducts C] {D : Type u'} [Category.{v'} D] [Preadditive D]
    [HasFiniteBiproducts D] (ι : D ⥤ C) [ι.Full] [ι.Faithful] [ι.Additive]
    (Q : D) {X Q' : D} (f : X ⟶ Q') :
    (TauCeti.additiveClosure (ι.obj Q)).IsLeftMinimalApproximation (ι.map f) ↔
      (TauCeti.additiveClosure Q).IsLeftMinimalApproximation f := by
  rw [isLeftMinimalApproximation_iff, isLeftMinimalApproximation_iff,
    isLeftApproximation_additiveClosure_map_iff ι Q f, isLeftMinimal_map_iff ι f]

/-- Right `TauCeti.additiveClosure`-approximations are preserved and reflected by any fully
faithful additive functor between preadditive categories with finite biproducts. -/
theorem isRightApproximation_additiveClosure_map_iff {C : Type u} [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] {D : Type u'} [Category.{v'} D] [Preadditive D]
    [HasFiniteBiproducts D] (ι : D ⥤ C) [ι.Full] [ι.Faithful] [ι.Additive]
    (Q : D) {Q' X : D} (f : Q' ⟶ X) :
    IsRightApproximation (TauCeti.additiveClosure (ι.obj Q)) (ι.map f) ↔
      IsRightApproximation (TauCeti.additiveClosure Q) f := by
  rw [isRightApproximation_additiveClosure_iff, isRightApproximation_additiveClosure_iff,
    additiveClosure_map_iff_aux ι Q Q']
  refine and_congr_right' ⟨fun h g ↦ ?_, fun h g' ↦ ?_⟩
  · obtain ⟨h', hh'⟩ := h (ι.map g)
    exact ⟨ι.preimage h', ι.map_injective (by rw [ι.map_comp, ι.map_preimage, hh'])⟩
  · obtain ⟨h₀, hh₀⟩ := h (ι.preimage g')
    exact ⟨ι.map h₀, by rw [← ι.map_comp, hh₀, ι.map_preimage]⟩

/-- Right minimal `TauCeti.additiveClosure`-approximations are preserved and reflected by any fully
faithful additive functor between preadditive categories with finite biproducts. -/
theorem isRightMinimalApproximation_additiveClosure_map_iff {C : Type u} [Category.{v} C]
    [Preadditive C] [HasFiniteBiproducts C] {D : Type u'} [Category.{v'} D] [Preadditive D]
    [HasFiniteBiproducts D] (ι : D ⥤ C) [ι.Full] [ι.Faithful] [ι.Additive]
    (Q : D) {Q' X : D} (f : Q' ⟶ X) :
    (TauCeti.additiveClosure (ι.obj Q)).IsRightMinimalApproximation (ι.map f) ↔
      (TauCeti.additiveClosure Q).IsRightMinimalApproximation f := by
  rw [isRightMinimalApproximation_iff, isRightMinimalApproximation_iff,
    isRightApproximation_additiveClosure_map_iff ι Q f, isRightMinimal_map_iff ι f]

end AdditiveClosureApproximations

end ObjectProperty

end CategoryTheory

namespace ModuleCat

open CategoryTheory CategoryTheory.Limits ZeroObject
open PaperLib.CategoryTheory (IsLeftMinimal IsRightMinimal isLeftMinimal_iff isRightMinimal_iff)
open PaperLib.CategoryTheory.ObjectProperty (IsLeftApproximation IsRightApproximation)

/-- The ideal `I = 2(ℤ/4ℤ)` inside `ZMod 4` viewed as a `ZMod 4`-submodule. -/
def spanTwoZModFour : Submodule (ZMod 4) (ZMod 4) := Ideal.span {(2 : ZMod 4)}

/-- Propositional equality unfolding `ModuleCat.spanTwoZModFour`. -/
lemma spanTwoZModFour_def : spanTwoZModFour = Ideal.span {(2 : ZMod 4)} := rfl

/-- Membership in `ModuleCat.spanTwoZModFour` means membership in `Ideal.span {(2 : ZMod 4)}`. -/
@[simp, grind =]
lemma mem_spanTwoZModFour_iff (x : ZMod 4) :
    x ∈ spanTwoZModFour ↔ x ∈ Ideal.span {(2 : ZMod 4)} := Iff.rfl

/-- Canonical inclusion morphism `ι₂ : 2(ℤ/4ℤ) ↪ ℤ/4ℤ` in `ModuleCat.{0} (ZMod 4)`. -/
def inclSpanTwoHom :
    ModuleCat.of (ZMod 4) spanTwoZModFour ⟶ ModuleCat.of (ZMod 4) (ZMod 4) :=
  ModuleCat.ofHom spanTwoZModFour.subtype

/-- Definitional unfolding of `ModuleCat.inclSpanTwoHom`. -/
lemma inclSpanTwoHom_def : inclSpanTwoHom = ModuleCat.ofHom spanTwoZModFour.subtype := rfl

/-- Applying `ModuleCat.inclSpanTwoHom` returns the underlying element of `ZMod 4`. -/
@[simp, grind =]
lemma inclSpanTwoHom_apply (x : spanTwoZModFour) : inclSpanTwoHom.hom x = x.val := rfl

/-- Multiplication-by-`2` morphism `π₂ : ℤ/4ℤ ⟶ 2(ℤ/4ℤ)` (`x ↦ 2x`) in `ModuleCat.{0} (ZMod 4)`. -/
def projSpanTwoHom :
    ModuleCat.of (ZMod 4) (ZMod 4) ⟶ ModuleCat.of (ZMod 4) spanTwoZModFour :=
  ModuleCat.ofHom
    { toFun := fun x ↦ ⟨2 * x, Ideal.mem_span_singleton.mpr ⟨x, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (mul_add 2 x y)
      map_smul' := fun r x ↦ Subtype.ext (by dsimp; ring) }

/-- Definitional unfolding of `ModuleCat.projSpanTwoHom`. -/
lemma projSpanTwoHom_def :
    projSpanTwoHom = ModuleCat.ofHom
      ({ toFun := fun x ↦ ⟨2 * x, Ideal.mem_span_singleton.mpr ⟨x, rfl⟩⟩
         map_add' := fun x y ↦ Subtype.ext (mul_add 2 x y)
         map_smul' := fun r x ↦ Subtype.ext (by dsimp; ring) } :
        ZMod 4 →ₗ[ZMod 4] spanTwoZModFour) := rfl

/-- Applying `ModuleCat.projSpanTwoHom` sends `x` to `2 * x` in `ZMod 4`. -/
@[simp, grind =]
lemma projSpanTwoHom_apply_coe (x : ZMod 4) : (projSpanTwoHom.hom x).val = 2 * x := rfl

private lemma zmod_four_two_mul_ne_one : ∀ r : ZMod 4, 2 * r ≠ 1 := by decide

private lemma zmod_four_exists_two_mul : ∀ y : ZMod 4, 2 * y = 0 → ∃ c : ZMod 4, 2 * c = y := by
  decide

private lemma zmod_four_isUnit_of_two_mul_eq_two :
    ∀ u : ZMod 4, 2 * u = 2 → ∃ v : ZMod 4, u * v = 1 ∧ v * u = 1 := by decide

private lemma isIso_end_zmod4_of_two_mul_apply_one
    {g : ModuleCat.of (ZMod 4) (ZMod 4) ⟶ ModuleCat.of (ZMod 4) (ZMod 4)}
    (hu : 2 * g.hom 1 = 2) : IsIso g := by
  obtain ⟨v, _, hvu⟩ := zmod_four_isUnit_of_two_mul_eq_two (g.hom 1) hu
  refine ⟨⟨v • 𝟙 _, ModuleCat.hom_ext (LinearMap.ext_ring hvu),
    ModuleCat.hom_ext (LinearMap.ext_ring ?_)⟩⟩
  have hg1 := g.hom.map_smul v 1
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_smul, ModuleCat.hom_id,
    LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one] at hg1 ⊢
  exact hg1.trans hvu

/-- The ideal inclusion `inclSpanTwoHom : 2(ℤ/4ℤ) ↪ ℤ/4ℤ` is nonzero. -/
theorem inclSpanTwoHom_ne_zero : inclSpanTwoHom ≠ 0 := fun h0 ↦
  (by decide : (2 : ZMod 4) ≠ 0)
    (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp h0) ⟨2, Ideal.mem_span_singleton_self 2⟩)

/-- The ideal inclusion `inclSpanTwoHom : 2(ℤ/4ℤ) ↪ ℤ/4ℤ` is not an isomorphism. -/
theorem not_isIso_inclSpanTwoHom : ¬ IsIso inclSpanTwoHom := fun hiso ↦ by
  have : IsIso inclSpanTwoHom := hiso
  have h1 := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (IsIso.inv_hom_id inclSpanTwoHom)) 1
  rcases Ideal.mem_span_singleton.mp ((inv inclSpanTwoHom).hom 1).property with ⟨r, hr⟩
  exact zmod_four_two_mul_ne_one r (hr.symm.trans h1)

/-- In `ModuleCat.{0} (ZMod 4)`, `inclSpanTwoHom : 2(ℤ/4ℤ) ↪ ℤ/4ℤ` is a left minimal
`TauCeti.additiveClosure (ℤ/4ℤ)`-approximation. -/
theorem isLeftMinimalApproximation_inclSpanTwoHom :
    (TauCeti.additiveClosure (ModuleCat.of (ZMod 4) (ZMod 4))).IsLeftMinimalApproximation
      inclSpanTwoHom := by
  refine ⟨(ObjectProperty.isLeftApproximation_additiveClosure_iff _ _).mpr
    ⟨TauCeti.additiveClosure_self _, fun g ↦ ?_⟩, isLeftMinimal_iff.mpr fun g hg ↦ ?_⟩
  · let gen : spanTwoZModFour := ⟨2, Ideal.mem_span_singleton_self 2⟩
    have hy : 2 * g.hom gen = 0 := by
      have hm := g.hom.map_smul (2 : ZMod 4) gen
      have h0 : (2 : ZMod 4) • gen = 0 := Subtype.ext (by decide)
      rw [h0, map_zero] at hm; exact hm.symm
    obtain ⟨c, hc⟩ := zmod_four_exists_two_mul (g.hom gen) hy
    refine ⟨c • 𝟙 _, ModuleCat.hom_ext (LinearMap.ext fun ⟨x, hx⟩ ↦ ?_)⟩
    rcases Ideal.mem_span_singleton.mp hx with ⟨r, rfl⟩
    have hrx : (⟨2 * r, hx⟩ : spanTwoZModFour) = r • gen := Subtype.ext (mul_comm 2 r)
    rw [hrx, map_smul, map_smul]
    simp only [inclSpanTwoHom, gen, ModuleCat.hom_comp, ModuleCat.hom_smul, ModuleCat.hom_id,
      ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Submodule.subtype_apply, smul_eq_mul]
    rw [mul_comm c 2, hc]
  · have h2 := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hg)
      ⟨2, Ideal.mem_span_singleton_self 2⟩
    have hsm := g.hom.map_smul (2 : ZMod 4) 1
    dsimp [inclSpanTwoHom] at h2
    exact isIso_end_zmod4_of_two_mul_apply_one (by simpa [smul_eq_mul] using hsm.symm.trans h2)

/-- In `ModuleCat.{0} (ZMod 4)`, `biprod.inl : ℤ/4ℤ ⟶ ℤ/4ℤ ⊞ ℤ/4ℤ` is a left
`TauCeti.additiveClosure (ℤ/4ℤ)`-approximation. -/
theorem isLeftApproximation_zmod_four_biprod_inl :
    IsLeftApproximation (TauCeti.additiveClosure (ModuleCat.of (ZMod 4) (ZMod 4)))
      (biprod.inl : ModuleCat.of (ZMod 4) (ZMod 4) ⟶
        ModuleCat.of (ZMod 4) (ZMod 4) ⊞ ModuleCat.of (ZMod 4) (ZMod 4)) :=
  (ObjectProperty.isLeftApproximation_additiveClosure_iff _ _).mpr
    ⟨(TauCeti.additiveClosure _).prop_biprod_of_isClosedUnderBinaryProducts
      (TauCeti.additiveClosure_self _) (TauCeti.additiveClosure_self _),
      fun g ↦ ⟨biprod.fst ≫ g, by simp⟩⟩

/-- In `ModuleCat.{0} (ZMod 4)`, `biprod.inl : ℤ/4ℤ ⟶ ℤ/4ℤ ⊞ ℤ/4ℤ` is not left minimal. -/
theorem not_isLeftMinimal_zmod_four_biprod_inl :
    ¬ IsLeftMinimal (biprod.inl : ModuleCat.of (ZMod 4) (ZMod 4) ⟶
        ModuleCat.of (ZMod 4) (ZMod 4) ⊞ ModuleCat.of (ZMod 4) (ZMod 4)) := by
  let Q := ModuleCat.of (ZMod 4) (ZMod 4)
  rw [isLeftMinimal_iff]; intro hmin
  let p : Q ⊞ Q ⟶ Q ⊞ Q := biprod.fst ≫ biprod.inl
  have : IsIso p := hmin (by dsimp [p, Q]; simp)
  have hid : (biprod.inr : Q ⟶ Q ⊞ Q) ≫ p = 0 ≫ p := by simp [p]
  rw [cancel_mono p] at hid
  exact (by decide : (0 : ZMod 4) ≠ 1)
    ((ModuleCat.isZero_of_iff_subsingleton.mp
      ((IsZero.iff_id_eq_zero Q).mpr (by simpa using hid =≫ biprod.snd))).elim 0 1)

/-- Multiplication-by-`2` `projSpanTwoHom : ℤ/4ℤ ⟶ 2(ℤ/4ℤ)` is nonzero. -/
theorem projSpanTwoHom_ne_zero : projSpanTwoHom ≠ 0 := fun h0 ↦
  (by decide : (2 : ZMod 4) ≠ 0)
    (congrArg Subtype.val (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp h0) 1))

/-- Multiplication-by-`2` `projSpanTwoHom : ℤ/4ℤ ⟶ 2(ℤ/4ℤ)` is not an isomorphism. -/
theorem not_isIso_projSpanTwoHom : ¬ IsIso projSpanTwoHom := fun hiso ↦ by
  have : IsIso projSpanTwoHom := hiso
  have h2 := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (IsIso.hom_inv_id projSpanTwoHom)) 2
  have h20 : projSpanTwoHom.hom 2 = 0 := Subtype.ext (by decide)
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, h20, map_zero] at h2
  exact (by decide : (0 : ZMod 4) ≠ 2) h2

/-- In `ModuleCat.{0} (ZMod 4)`, `projSpanTwoHom : ℤ/4ℤ ⟶ 2(ℤ/4ℤ)` (`x ↦ 2x`) is a right minimal
`TauCeti.additiveClosure (ℤ/4ℤ)`-approximation. -/
theorem isRightMinimalApproximation_projSpanTwoHom :
    (TauCeti.additiveClosure (ModuleCat.of (ZMod 4) (ZMod 4))).IsRightMinimalApproximation
      projSpanTwoHom := by
  refine ⟨(ObjectProperty.isRightApproximation_additiveClosure_iff _ _).mpr
    ⟨TauCeti.additiveClosure_self _, fun g ↦ ?_⟩, isRightMinimal_iff.mpr fun g hg ↦ ?_⟩
  · rcases Ideal.mem_span_singleton.mp (g.hom 1).property with ⟨c, hc⟩
    refine ⟨c • 𝟙 _, ModuleCat.hom_ext (LinearMap.ext_ring (Subtype.ext ?_))⟩
    simp only [projSpanTwoHom, ModuleCat.hom_comp, ModuleCat.hom_smul, ModuleCat.hom_id,
      ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, mul_one]
    rw [hc, mul_comm]
  · have h1 := congrArg Subtype.val (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hg) 1)
    exact isIso_end_zmod4_of_two_mul_apply_one (by simpa [projSpanTwoHom] using h1)

/-- In `ModuleCat.{0} (ZMod 4)`, `biprod.fst : ℤ/4ℤ ⊞ ℤ/4ℤ ⟶ ℤ/4ℤ` is a right
`TauCeti.additiveClosure (ℤ/4ℤ)`-approximation. -/
theorem isRightApproximation_zmod_four_biprod_fst :
    IsRightApproximation (TauCeti.additiveClosure (ModuleCat.of (ZMod 4) (ZMod 4)))
      (biprod.fst : ModuleCat.of (ZMod 4) (ZMod 4) ⊞ ModuleCat.of (ZMod 4) (ZMod 4) ⟶
        ModuleCat.of (ZMod 4) (ZMod 4)) :=
  (ObjectProperty.isRightApproximation_additiveClosure_iff _ _).mpr
    ⟨(TauCeti.additiveClosure _).prop_biprod_of_isClosedUnderBinaryProducts
      (TauCeti.additiveClosure_self _) (TauCeti.additiveClosure_self _),
      fun g ↦ ⟨g ≫ biprod.inl, by simp⟩⟩

/-- In `ModuleCat.{0} (ZMod 4)`, `biprod.fst : ℤ/4ℤ ⊞ ℤ/4ℤ ⟶ ℤ/4ℤ` is not right minimal. -/
theorem not_isRightMinimal_zmod_four_biprod_fst :
    ¬ IsRightMinimal (biprod.fst :
        ModuleCat.of (ZMod 4) (ZMod 4) ⊞ ModuleCat.of (ZMod 4) (ZMod 4) ⟶
          ModuleCat.of (ZMod 4) (ZMod 4)) := by
  let Q := ModuleCat.of (ZMod 4) (ZMod 4)
  rw [isRightMinimal_iff]; intro hmin
  let p : Q ⊞ Q ⟶ Q ⊞ Q := biprod.fst ≫ biprod.inl
  have : IsIso p := hmin (by dsimp [p, Q]; simp)
  have hid : p ≫ (biprod.snd : Q ⊞ Q ⟶ Q) = p ≫ 0 := by simp [p]
  rw [cancel_epi p] at hid
  exact (by decide : (0 : ZMod 4) ≠ 1)
    ((ModuleCat.isZero_of_iff_subsingleton.mp
      ((IsZero.iff_id_eq_zero Q).mpr (by simpa using biprod.inr ≫= hid))).elim 0 1)

end ModuleCat

namespace CategoryTheory

section MinimalApproximationNonVacuityWitnesses

open CategoryTheory.Limits ZeroObject
open PaperLib.CategoryTheory (IsLeftMinimal IsRightMinimal)
open PaperLib.CategoryTheory.ObjectProperty (IsLeftApproximation IsRightApproximation)

private lemma nontrivial_moduleCat_zmod_four : Nontrivial (ModuleCat.{0} (ZMod 4)) :=
  ⟨⟨0, ModuleCat.of (ZMod 4) (ZMod 4), fun h ↦
    (by decide : (0 : ZMod 4) ≠ 1)
      ((ModuleCat.isZero_of_iff_subsingleton.mp (h ▸ isZero_zero _)).elim 0 1)⟩⟩

/-- Non-vacuity witness: in `ModuleCat.{0} (ZMod 4)`, the ideal inclusion `(2) ↪ ℤ/4ℤ` is a
non-zero, non-isomorphism left minimal `TauCeti.additiveClosure (ℤ/4ℤ)`-approximation. -/
theorem exists_nontrivial_isLeftMinimalApproximation :
    ∃ (C : Type 1) (instCat : LargeCategory C) (instZero : @HasZeroMorphisms C instCat)
      (P : ObjectProperty C) (X B : C) (f : X ⟶ B),
      Nontrivial C ∧ f ≠ (instZero.zero X B).zero ∧ ¬ IsIso f ∧
        P.IsLeftMinimalApproximation f :=
  ⟨ModuleCat.{0} (ZMod 4), inferInstance, inferInstance,
    TauCeti.additiveClosure (ModuleCat.of (ZMod 4) (ZMod 4)), _, _, ModuleCat.inclSpanTwoHom,
    nontrivial_moduleCat_zmod_four, ModuleCat.inclSpanTwoHom_ne_zero,
    ModuleCat.not_isIso_inclSpanTwoHom, ModuleCat.isLeftMinimalApproximation_inclSpanTwoHom⟩

/-- Non-tautology witness: in `ModuleCat.{0} (ZMod 4)`, `biprod.inl : ℤ/4ℤ ⟶ ℤ/4ℤ ⊞ ℤ/4ℤ` is a
left `TauCeti.additiveClosure (ℤ/4ℤ)`-approximation that fails to be left minimal. -/
theorem exists_nontrivial_not_isLeftMinimal_of_isLeftApproximation :
    ∃ (C : Type 1) (instCat : LargeCategory C) (P : @ObjectProperty C instCat.toCategoryStruct)
      (X B : C) (f : X ⟶ B),
      Nontrivial C ∧ IsLeftApproximation P f ∧ ¬ IsLeftMinimal f :=
  ⟨ModuleCat.{0} (ZMod 4), inferInstance,
    TauCeti.additiveClosure (ModuleCat.of (ZMod 4) (ZMod 4)), _, _, biprod.inl,
    nontrivial_moduleCat_zmod_four, ModuleCat.isLeftApproximation_zmod_four_biprod_inl,
    ModuleCat.not_isLeftMinimal_zmod_four_biprod_inl⟩

/-- Non-tautology witness: there exists a left approximation in a nontrivial category that is not
a left minimal approximation. -/
theorem exists_nontrivial_not_isLeftMinimalApproximation :
    ∃ (C : Type 1) (instCat : LargeCategory C) (P : @ObjectProperty C instCat.toCategoryStruct)
      (X B : C) (f : X ⟶ B),
      Nontrivial C ∧ IsLeftApproximation P f ∧ ¬ P.IsLeftMinimalApproximation f := by
  obtain ⟨C, instCat, P, X, B, f, hC, hf, hnmin⟩ :=
    exists_nontrivial_not_isLeftMinimal_of_isLeftApproximation
  exact ⟨C, instCat, P, X, B, f, hC, hf, fun h ↦ hnmin h.isLeftMinimal⟩

/-- Non-vacuity witness: in `ModuleCat.{0} (ZMod 4)`, multiplication by `2` onto `(2) ≤ ℤ/4ℤ` is a
non-zero, non-isomorphism right minimal `TauCeti.additiveClosure (ℤ/4ℤ)`-approximation. -/
theorem exists_nontrivial_isRightMinimalApproximation :
    ∃ (C : Type 1) (instCat : LargeCategory C) (instZero : @HasZeroMorphisms C instCat)
      (P : ObjectProperty C) (A X : C) (f : A ⟶ X),
      Nontrivial C ∧ f ≠ (instZero.zero A X).zero ∧ ¬ IsIso f ∧
        P.IsRightMinimalApproximation f :=
  ⟨ModuleCat.{0} (ZMod 4), inferInstance, inferInstance,
    TauCeti.additiveClosure (ModuleCat.of (ZMod 4) (ZMod 4)), _, _, ModuleCat.projSpanTwoHom,
    nontrivial_moduleCat_zmod_four, ModuleCat.projSpanTwoHom_ne_zero,
    ModuleCat.not_isIso_projSpanTwoHom, ModuleCat.isRightMinimalApproximation_projSpanTwoHom⟩

/-- Non-tautology witness: in `ModuleCat.{0} (ZMod 4)`, `biprod.fst : ℤ/4ℤ ⊞ ℤ/4ℤ ⟶ ℤ/4ℤ` is a
right `TauCeti.additiveClosure (ℤ/4ℤ)`-approximation that fails to be right minimal. -/
theorem exists_nontrivial_not_isRightMinimal_of_isRightApproximation :
    ∃ (C : Type 1) (instCat : LargeCategory C) (P : @ObjectProperty C instCat.toCategoryStruct)
      (A X : C) (f : A ⟶ X),
      Nontrivial C ∧ IsRightApproximation P f ∧ ¬ IsRightMinimal f :=
  ⟨ModuleCat.{0} (ZMod 4), inferInstance,
    TauCeti.additiveClosure (ModuleCat.of (ZMod 4) (ZMod 4)), _, _, biprod.fst,
    nontrivial_moduleCat_zmod_four, ModuleCat.isRightApproximation_zmod_four_biprod_fst,
    ModuleCat.not_isRightMinimal_zmod_four_biprod_fst⟩

/-- Non-tautology witness: there exists a right approximation in a nontrivial category that is not
a right minimal approximation. -/
theorem exists_nontrivial_not_isRightMinimalApproximation :
    ∃ (C : Type 1) (instCat : LargeCategory C) (P : @ObjectProperty C instCat.toCategoryStruct)
      (A X : C) (f : A ⟶ X),
      Nontrivial C ∧ IsRightApproximation P f ∧ ¬ P.IsRightMinimalApproximation f := by
  obtain ⟨C, instCat, P, A, X, f, hC, hf, hnmin⟩ :=
    exists_nontrivial_not_isRightMinimal_of_isRightApproximation
  exact ⟨C, instCat, P, A, X, f, hC, hf, fun h ↦ hnmin h.isRightMinimal⟩

end MinimalApproximationNonVacuityWitnesses

end CategoryTheory
