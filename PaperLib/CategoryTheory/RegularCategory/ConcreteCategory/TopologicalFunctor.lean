module

public import PaperLib.CategoryTheory.RegularCategory.ConcreteCategory.TopologicalOver

import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Topological Functors over Arbitrary Base Categories

General theory of topological functors `U : A ⥤ X` over an arbitrary base category `X`
(Adámek–Herrlich–Strecker, *Abstract and Concrete Categories*, Ch. VI), together with
isomorphism-invariant topological functors for transferring lifting and completeness across
categorical equivalences.

## Main declarations

- `PaperLib.CategoryTheory.IsSourceLifting`, `PaperLib.CategoryTheory.IsInitialSourceLift`,
  `PaperLib.CategoryTheory.IsInitialSourceLift.lift`,
  `PaperLib.CategoryTheory.IsInitialSourceLift.isoOfIsInitialSourceLift`: `U`-structured
  sources, initial source lifts, and canonical uniqueness up to isomorphism.
- `PaperLib.CategoryTheory.IsTopologicalFunctor`,
  `PaperLib.CategoryTheory.IsTopologicalFunctor.initialLiftObj`,
  `PaperLib.CategoryTheory.IsTopologicalFunctor.initialLiftHom`: strict topological functors
  and arbitrary-sort initial source lifts.
- `PaperLib.CategoryTheory.Fibre`, `PaperLib.CategoryTheory.instPartialOrderFibre`,
  `PaperLib.CategoryTheory.instCompleteLatticeFibre`: fibres of `U` and fibre-completeness.
- `PaperLib.CategoryTheory.IsTopologicalFunctor.discreteFunctor`,
  `PaperLib.CategoryTheory.IsTopologicalFunctor.indiscreteFunctor`,
  `PaperLib.CategoryTheory.IsTopologicalFunctor.discreteAdjunction`,
  `PaperLib.CategoryTheory.IsTopologicalFunctor.indiscreteAdjunction`: discrete left adjoint and
  indiscrete right adjoint full embeddings strictly splitting `U`.
- `PaperLib.CategoryTheory.IsSinkLifting`, `PaperLib.CategoryTheory.IsFinalTargetLift`,
  `PaperLib.CategoryTheory.IsTopologicalFunctor.exists_unique_finalTargetLift_sort`,
  `PaperLib.CategoryTheory.IsTopologicalFunctor.op`,
  `PaperLib.CategoryTheory.isTopologicalFunctor_op_iff`: final target lifts of `U`-structured
  sinks and self-duality.
- `PaperLib.CategoryTheory.IsTopologicalFunctor.hasLimitsOfSize`,
  `PaperLib.CategoryTheory.IsTopologicalFunctor.preservesLimitsOfSize`,
  `PaperLib.CategoryTheory.IsTopologicalFunctor.hasColimitsOfSize`,
  `PaperLib.CategoryTheory.IsTopologicalFunctor.preservesColimitsOfSize`:
  lifting and preservation of limits and colimits.
- `PaperLib.CategoryTheory.IsIsoInitialSourceLift`,
  `PaperLib.CategoryTheory.IsIsoTopologicalFunctor`,
  `PaperLib.CategoryTheory.IsIsoTopologicalFunctor.of_equivalence`,
  `PaperLib.CategoryTheory.IsIsoTopologicalFunctor.op`,
  `PaperLib.CategoryTheory.IsIsoTopologicalFunctor.hasLimitsOfSize`,
  `PaperLib.CategoryTheory.IsIsoTopologicalFunctor.hasColimitsOfSize`: isomorphism-invariant
  topological functors, equivalence invariance, duality, and completeness/cocompleteness lifting.
- `PaperLib.CategoryTheory.MarkedSet.instIsTopologicalFunctor`: positive and negative nontrivial
  witnesses.

## References

* Partha Pratim Ghosh, *Internal Neighbourhood Structures III: Finite Sum of Subobjects*,
  arXiv:2012.03125 (2020) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory

namespace PaperLib.CategoryTheory
open Category Limits

section SourceLifts
universe w v₁ u₁ v₂ u₂
variable {A : Type u₁} [Category.{v₁} A] {X : Type u₂} [Category.{v₂} X] (U : A ⥤ X)

section SourcePredicates
variable {ι : Sort w} {x : X} {B : ι → A} (f : ∀ i : ι, x ⟶ U.obj (B i)) (A₀ : A)
  (e : U.obj A₀ = x) (a : ∀ i : ι, A₀ ⟶ B i)

/-- `(A₀, e, a)` is a *source lifting* of `f : ∀ i : ι, x ⟶ U.obj (B i)` if
`U.map (a i) = eqToHom e ≫ f i` for every `i : ι`. -/
def IsSourceLifting : Prop := ∀ i : ι, U.map (a i) = eqToHom e ≫ f i

@[grind =] lemma isSourceLifting_iff :
    IsSourceLifting U f A₀ e a ↔ ∀ i : ι, U.map (a i) = eqToHom e ≫ f i := Iff.rfl

/-- A source lifting `(A₀, e, a)` of `f : ∀ i : ι, x ⟶ U.obj (B i)` is an *initial source lift*
if `g : U.obj C ⟶ U.obj A₀` lifts to `C ⟶ A₀` iff each `g ≫ U.map (a i)` lifts to `C ⟶ B i`. -/
def IsInitialSourceLift : Prop :=
  IsSourceLifting U f A₀ e a ∧
    ∀ ⦃C : A⦄ (g : U.obj C ⟶ U.obj A₀),
      (∃ h : C ⟶ A₀, U.map h = g) ↔ ∀ i : ι, ∃ w : C ⟶ B i, U.map w = g ≫ U.map (a i)

lemma isInitialSourceLift_def :
    IsInitialSourceLift U f A₀ e a =
      (IsSourceLifting U f A₀ e a ∧ ∀ ⦃C : A⦄ (g : U.obj C ⟶ U.obj A₀),
        (∃ h : C ⟶ A₀, U.map h = g) ↔ ∀ i : ι, ∃ w : C ⟶ B i, U.map w = g ≫ U.map (a i)) := by
  rfl

@[grind =] lemma isInitialSourceLift_iff :
    IsInitialSourceLift U f A₀ e a ↔
      IsSourceLifting U f A₀ e a ∧ ∀ ⦃C : A⦄ (g : U.obj C ⟶ U.obj A₀),
        (∃ h : C ⟶ A₀, U.map h = g) ↔ ∀ i : ι, ∃ w : C ⟶ B i, U.map w = g ≫ U.map (a i) := Iff.rfl
end SourcePredicates

namespace IsInitialSourceLift
variable {U} {ι : Sort w} {x : X} {B : ι → A} {f : ∀ i : ι, x ⟶ U.obj (B i)}
  {A₀ : A} {e : U.obj A₀ = x} {a : ∀ i : ι, A₀ ⟶ B i}

section Methods
variable (h : IsInitialSourceLift U f A₀ e a)
include h
lemma isSourceLifting : IsSourceLifting U f A₀ e a := h.1

lemma map_eq (i : ι) : U.map (a i) = eqToHom e ≫ f i := h.1 i
variable {C : A} (g : U.obj C ⟶ U.obj A₀)
lemma exists_lift_iff :
    (∃ k : C ⟶ A₀, U.map k = g) ↔ ∀ i : ι, ∃ w : C ⟶ B i, U.map w = g ≫ U.map (a i) := h.2 g

lemma exists_lift (hg : ∀ i : ι, ∃ w : C ⟶ B i, U.map w = g ≫ U.map (a i)) :
    ∃ k : C ⟶ A₀, U.map k = g := (h.2 g).2 hg

/-- Noncomputably extract the lifted morphism `C ⟶ A₀` for `g : U.obj C ⟶ U.obj A₀`. -/
noncomputable def lift (hg : ∀ i : ι, ∃ w : C ⟶ B i, U.map w = g ≫ U.map (a i)) : C ⟶ A₀ :=
  (h.exists_lift g hg).choose

lemma lift_def (hg : ∀ i : ι, ∃ w : C ⟶ B i, U.map w = g ≫ U.map (a i)) :
    h.lift g hg = (h.exists_lift g hg).choose := by rfl

@[simp, grind =] lemma map_lift (hg : ∀ i : ι, ∃ w : C ⟶ B i, U.map w = g ≫ U.map (a i)) :
    U.map (h.lift g hg) = g := (h.exists_lift g hg).choose_spec

@[reassoc] lemma lift_comp [U.Faithful] (w : ∀ i : ι, C ⟶ B i)
    (hw : ∀ i : ι, U.map (w i) = g ≫ U.map (a i)) (i : ι) :
    h.lift g (fun j ↦ ⟨w j, hw j⟩) ≫ a i = w i :=
  U.map_injective (by rw [Functor.map_comp, map_lift, hw])

lemma lift_unique [U.Faithful] (hg : ∀ i : ι, ∃ w : C ⟶ B i, U.map w = g ≫ U.map (a i))
    {k : C ⟶ A₀} (hk : U.map k = g) : k = h.lift g hg :=
  U.map_injective (hk.trans (h.map_lift g hg).symm)
end Methods

section Iso
variable [U.Faithful] {A₁ A₂ : A} {e₁ : U.obj A₁ = x} {e₂ : U.obj A₂ = x}
  {a₁ : ∀ i : ι, A₁ ⟶ B i} {a₂ : ∀ i : ι, A₂ ⟶ B i}
  (h₁ : IsInitialSourceLift U f A₁ e₁ a₁) (h₂ : IsInitialSourceLift U f A₂ e₂ a₂)
include h₁ h₂

/-- Any two initial source lifts of the same source under faithful `U` are isomorphic over `x`. -/
noncomputable def isoOfIsInitialSourceLift : A₁ ≅ A₂ where
  hom := h₂.lift (eqToHom (e₁.trans e₂.symm)) fun i ↦
    ⟨a₁ i, by rw [h₁.map_eq, h₂.map_eq, eqToHom_trans_assoc]⟩
  inv := h₁.lift (eqToHom (e₂.trans e₁.symm)) fun i ↦
    ⟨a₂ i, by rw [h₂.map_eq, h₁.map_eq, eqToHom_trans_assoc]⟩
  hom_inv_id := U.map_injective (by simp [Functor.map_comp])
  inv_hom_id := U.map_injective (by simp [Functor.map_comp])

@[simp, grind =] lemma map_isoOfIsInitialSourceLift_hom :
    U.map (isoOfIsInitialSourceLift h₁ h₂).hom = eqToHom (e₁.trans e₂.symm) := by
  dsimp [isoOfIsInitialSourceLift]; rw [map_lift]

@[simp, grind =] lemma map_isoOfIsInitialSourceLift_inv :
    U.map (isoOfIsInitialSourceLift h₁ h₂).inv = eqToHom (e₂.trans e₁.symm) := by
  dsimp [isoOfIsInitialSourceLift]; rw [map_lift]

@[reassoc (attr := simp)] lemma isoOfIsInitialSourceLift_hom_comp (i : ι) :
    (isoOfIsInitialSourceLift h₁ h₂).hom ≫ a₂ i = a₁ i :=
  U.map_injective (by rw [Functor.map_comp, map_isoOfIsInitialSourceLift_hom, h₂.map_eq, h₁.map_eq,
    eqToHom_trans_assoc])

@[reassoc (attr := simp)] lemma isoOfIsInitialSourceLift_inv_comp (i : ι) :
    (isoOfIsInitialSourceLift h₁ h₂).inv ≫ a₁ i = a₂ i :=
  U.map_injective (by rw [Functor.map_comp, map_isoOfIsInitialSourceLift_inv, h₁.map_eq, h₂.map_eq,
    eqToHom_trans_assoc])
end Iso
end IsInitialSourceLift

/-- A functor `U : A ⥤ X` is a *(strict) topological functor* if `U` is faithful and every
`U`-structured source indexed by a type in `Type (max u₁ v₂)` admits a unique initial source
lift in `A`. -/
class IsTopologicalFunctor (U : A ⥤ X) : Prop where
  /-- The functor `U : A ⥤ X` is faithful. -/
  toFaithful : U.Faithful := by infer_instance
  /-- Every `U`-structured source admits a unique initial source lift. -/
  exists_unique_initialSourceLift :
    ∀ ⦃ι : Type (max u₁ v₂)⦄ {x : X} {B : ι → A} (f : ∀ i : ι, x ⟶ U.obj (B i)),
      (∃ (A₀ : A) (e : U.obj A₀ = x) (a : ∀ i : ι, A₀ ⟶ B i), IsInitialSourceLift U f A₀ e a) ∧
        ∀ (A₁ A₂ : A) (e₁ : U.obj A₁ = x) (e₂ : U.obj A₂ = x)
          (a₁ : ∀ i, A₁ ⟶ B i) (a₂ : ∀ i, A₂ ⟶ B i),
          IsInitialSourceLift U f A₁ e₁ a₁ → IsInitialSourceLift U f A₂ e₂ a₂ → A₁ = A₂

attribute [scoped instance] IsTopologicalFunctor.toFaithful

@[grind =] lemma isTopologicalFunctor_iff :
    IsTopologicalFunctor U ↔ U.Faithful ∧
      ∀ ⦃ι : Type (max u₁ v₂)⦄ {x : X} {B : ι → A} (f : ∀ i : ι, x ⟶ U.obj (B i)),
        (∃ (A₀ : A) (e : U.obj A₀ = x) (a : ∀ i : ι, A₀ ⟶ B i), IsInitialSourceLift U f A₀ e a) ∧
          ∀ (A₁ A₂ : A) (e₁ : U.obj A₁ = x) (e₂ : U.obj A₂ = x)
            (a₁ : ∀ i, A₁ ⟶ B i) (a₂ : ∀ i, A₂ ⟶ B i),
            IsInitialSourceLift U f A₁ e₁ a₁ → IsInitialSourceLift U f A₂ e₂ a₂ → A₁ = A₂ :=
  ⟨fun h ↦ ⟨h.toFaithful, h.exists_unique_initialSourceLift⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

private lemma sigma_hom_eq {x : X} {C₁ C₂ : A} {φ₁ : x ⟶ U.obj C₁} {φ₂ : x ⟶ U.obj C₂}
    (h : (⟨C₁, φ₁⟩ : Σ C : A, x ⟶ U.obj C) = ⟨C₂, φ₂⟩) :
    φ₁ ≫ eqToHom (congrArg (fun p : Σ C : A, x ⟶ U.obj C ↦ U.obj p.1) h) = φ₂ := by cases h; simp

namespace IsTopologicalFunctor
variable [IsTopologicalFunctor U] {ι : Sort w} {x : X} {B : ι → A}

/-- Arbitrary-sort initial source lift existence for a topological functor `U`. -/
lemma exists_initialSourceLift_sort (f : ∀ i : ι, x ⟶ U.obj (B i)) :
    ∃ (A₀ : A) (e : U.obj A₀ = x) (a : ∀ i : ι, A₀ ⟶ B i), IsInitialSourceLift U f A₀ e a := by
  let J : Type (max u₁ v₂) :=
    { p : Σ C : A, x ⟶ U.obj C // ∃ i : ι, (⟨B i, f i⟩ : Σ C : A, x ⟶ U.obj C) = p }
  obtain ⟨A₀, e, aJ, hJ⟩ := (IsTopologicalFunctor.exists_unique_initialSourceLift (U := U)
    (B := fun p : J ↦ p.val.1) (fun p : J ↦ p.val.2)).1
  refine ⟨A₀, e, fun i ↦ aJ ⟨⟨B i, f i⟩, ⟨i, rfl⟩⟩,
    ⟨fun i ↦ hJ.map_eq ⟨⟨B i, f i⟩, ⟨i, rfl⟩⟩, fun C g ↦
      (hJ.exists_lift_iff g).trans ⟨fun h i ↦ h ⟨⟨B i, f i⟩, ⟨i, rfl⟩⟩, ?_⟩⟩⟩
  rintro h ⟨_, ⟨i, rfl⟩⟩; exact h i

/-- Arbitrary-sort uniqueness of initial source lifts for a topological functor `U`. -/
lemma eq_of_isInitialSourceLift {f : ∀ i : ι, x ⟶ U.obj (B i)} {A₁ A₂ : A}
    {e₁ : U.obj A₁ = x} {e₂ : U.obj A₂ = x} {a₁ : ∀ i : ι, A₁ ⟶ B i} {a₂ : ∀ i : ι, A₂ ⟶ B i}
    (h₁ : IsInitialSourceLift U f A₁ e₁ a₁) (h₂ : IsInitialSourceLift U f A₂ e₂ a₂) : A₁ = A₂ := by
  let J : Type (max u₁ v₂) :=
    { p : Σ C : A, x ⟶ U.obj C // ∃ i : ι, (⟨B i, f i⟩ : Σ C : A, x ⟶ U.obj C) = p }
  have mkInit : ∀ {A₀ : A} {e : U.obj A₀ = x} {a : ∀ i : ι, A₀ ⟶ B i},
      IsInitialSourceLift U f A₀ e a →
      ∃ aJ : ∀ p : J, A₀ ⟶ p.val.1, IsInitialSourceLift U (fun p : J ↦ p.val.2) A₀ e aJ := by
    intro A₀ e a hInit
    let aJ (p : J) : A₀ ⟶ p.val.1 :=
        a p.property.choose ≫ eqToHom (congrArg Sigma.fst p.property.choose_spec)
    have hmap (p : J) : U.map (aJ p) = eqToHom e ≫ p.val.2 := by
      dsimp [aJ]; rw [Functor.map_comp, hInit.map_eq, eqToHom_map, assoc]
      exact congrArg (eqToHom e ≫ ·) (sigma_hom_eq U p.property.choose_spec)
    refine ⟨aJ, hmap, fun C g ↦ ⟨fun ⟨k, hk⟩ p ↦ ⟨k ≫ aJ p, by rw [Functor.map_comp, hk]⟩,
      fun hw ↦ hInit.exists_lift g fun i ↦ ?_⟩⟩
    obtain ⟨w, hwi⟩ := hw ⟨⟨B i, f i⟩, ⟨i, rfl⟩⟩; exact ⟨w, hwi.trans (by rw [hmap, hInit.map_eq])⟩
  obtain ⟨a₁J, h₁J⟩ := mkInit h₁; obtain ⟨a₂J, h₂J⟩ := mkInit h₂
  exact (IsTopologicalFunctor.exists_unique_initialSourceLift (U := U)
    (B := fun p : J ↦ p.val.1) (fun p : J ↦ p.val.2)).2 A₁ A₂ e₁ e₂ a₁J a₂J h₁J h₂J

/-- Chosen lifted object `A₀ : A` of a `U`-structured source `f`. -/
@[expose] noncomputable def initialLiftObj (f : ∀ i : ι, x ⟶ U.obj (B i)) : A :=
  (exists_initialSourceLift_sort U f).choose

lemma initialLiftObj_def (f : ∀ i : ι, x ⟶ U.obj (B i)) :
    initialLiftObj U f = (exists_initialSourceLift_sort U f).choose := by rfl

lemma initialLiftObj_eq (f : ∀ i : ι, x ⟶ U.obj (B i)) :
    U.obj (initialLiftObj U f) = x := (exists_initialSourceLift_sort U f).choose_spec.choose

/-- Chosen lifted morphism `initialLiftObj U f ⟶ B i` for `i : ι`. -/
@[expose] noncomputable def initialLiftHom (f : ∀ i : ι, x ⟶ U.obj (B i)) (i : ι) :
    initialLiftObj U f ⟶ B i := (exists_initialSourceLift_sort U f).choose_spec.choose_spec.choose i

lemma initialLiftHom_def (f : ∀ i : ι, x ⟶ U.obj (B i)) (i : ι) :
    initialLiftHom U f i =
      (exists_initialSourceLift_sort U f).choose_spec.choose_spec.choose i := by rfl

lemma isInitialSourceLift_initialLift (f : ∀ i : ι, x ⟶ U.obj (B i)) :
    IsInitialSourceLift U f (initialLiftObj U f) (initialLiftObj_eq U f) (initialLiftHom U f) :=
  (exists_initialSourceLift_sort U f).choose_spec.choose_spec.choose_spec

@[simp, grind =] lemma map_initialLiftHom (f : ∀ i : ι, x ⟶ U.obj (B i)) (i : ι) :
    U.map (initialLiftHom U f i) = eqToHom (initialLiftObj_eq U f) ≫ f i :=
  (isInitialSourceLift_initialLift U f).map_eq i

end IsTopologicalFunctor
end SourceLifts

section FibresAndAdjoints
universe v₁ u₁ v₂ u₂
variable {A : Type u₁} [Category.{v₁} A] {X : Type u₂} [Category.{v₂} X] (U : A ⥤ X)

/-- The fibre of `U : A ⥤ X` over `x : X`, consisting of objects `B : A` with `U.obj B = x`. -/
@[expose] def Fibre (U : A ⥤ X) (x : X) : Type u₁ := { B : A // U.obj B = x }

@[ext] lemma Fibre.ext {x : X} {B C : Fibre U x} (h : B.val = C.val) : B = C := Subtype.ext h

/-- The canonical preorder on `Fibre U x`. -/
instance instPreorderFibre (x : X) : Preorder (Fibre U x) where
  le B C := ∃ h : B.val ⟶ C.val, U.map h = eqToHom (B.property.trans C.property.symm)
  le_refl B := ⟨𝟙 B.val, by simp⟩
  le_trans _ _ _ := fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ ↦ ⟨h₁ ≫ h₂, by simp [hh₁, hh₂]⟩

@[grind =]
lemma Fibre.le_iff {x : X} {B C : Fibre U x} :
    B ≤ C ↔ ∃ h : B.val ⟶ C.val, U.map h = eqToHom (B.property.trans C.property.symm) := Iff.rfl

/-- When `U` is a topological functor, `Fibre U x` is partially ordered (amnesticity). -/
instance instPartialOrderFibre [IsTopologicalFunctor U] (x : X) : PartialOrder (Fibre U x) where
  __ := instPreorderFibre U x
  le_antisymm B C hBC hCB := by
    obtain ⟨h₁, hh₁⟩ := hBC; obtain ⟨h₂, hh₂⟩ := hCB
    have h₁Init : IsInitialSourceLift U (B := fun _ : PUnit.{1} ↦ B.val)
        (fun _ ↦ eqToHom B.property.symm) B.val B.property (fun _ ↦ 𝟙 B.val) :=
      ⟨fun _ ↦ by simp, fun _ _ ↦ ⟨fun ⟨k, hk⟩ _ ↦ ⟨k, by simpa using hk⟩,
        fun hw ↦ let ⟨w, hw'⟩ := hw PUnit.unit; ⟨w, by simpa using hw'⟩⟩⟩
    have h₂Init : IsInitialSourceLift U (B := fun _ : PUnit.{1} ↦ B.val)
        (fun _ ↦ eqToHom B.property.symm) C.val C.property (fun _ ↦ h₂) :=
      ⟨fun _ ↦ by rw [hh₂, eqToHom_trans], fun _ _ ↦
        ⟨fun ⟨k, hk⟩ _ ↦ ⟨k ≫ h₂, by rw [Functor.map_comp, hk]⟩, fun hw ↦
          let ⟨w, hw'⟩ := hw PUnit.unit
          ⟨w ≫ h₁, by rw [Functor.map_comp, hw', assoc, hh₂, hh₁, eqToHom_trans,
            eqToHom_refl, comp_id]⟩⟩⟩
    exact Fibre.ext U (IsTopologicalFunctor.eq_of_isInitialSourceLift U h₁Init h₂Init)

/-- Infimum operation on `Fibre U x` given by initial source lifting. -/
noncomputable instance instInfSetFibre [IsTopologicalFunctor U] (x : X) : InfSet (Fibre U x) where
  sInf S :=
    ⟨IsTopologicalFunctor.initialLiftObj U (B :=
        fun s : S ↦ s.val.val) (fun s ↦ eqToHom s.val.property.symm),
      IsTopologicalFunctor.initialLiftObj_eq U (B := fun s : S ↦ s.val.val)
        (fun s ↦ eqToHom s.val.property.symm)⟩

/-- **Fibre-completeness**: every fibre `Fibre U x` of a topological functor `U` is a complete
lattice. -/
noncomputable instance instCompleteLatticeFibre [IsTopologicalFunctor U] (x : X) :
    CompleteLattice (Fibre U x) :=
  completeLatticeOfInf (Fibre U x) fun S ↦ by
    let f : ∀ s : S, x ⟶ U.obj s.val.val := fun s ↦ eqToHom s.val.property.symm
    have hInit := IsTopologicalFunctor.isInitialSourceLift_initialLift U f
    refine ⟨fun B hB ↦ ⟨IsTopologicalFunctor.initialLiftHom U f ⟨B, hB⟩, by
        rw [hInit.map_eq, eqToHom_trans]⟩,
      fun C hC ↦ hInit.exists_lift
        (eqToHom (C.property.trans (IsTopologicalFunctor.initialLiftObj_eq U f).symm)) fun s ↦ ?_⟩
    obtain ⟨w, hw⟩ := hC s.property
    exact ⟨w, by rw [hw, hInit.map_eq, eqToHom_trans_assoc, eqToHom_trans]⟩

namespace IsTopologicalFunctor
variable [IsTopologicalFunctor U]

/-- The *indiscrete functor* `X ⥤ A` sending `x : X` to the initial lift of the empty source. -/
noncomputable def indiscreteFunctor : X ⥤ A where
  obj x := initialLiftObj U (B := PEmpty.elim) (fun i : PEmpty.{1} ↦ i.elim) (x := x)
  map {x y} f := (isInitialSourceLift_initialLift U (B := PEmpty.elim) (fun i : PEmpty.{1} ↦ i.elim)
    (x := y)).lift (eqToHom (initialLiftObj_eq U (B := PEmpty.elim) (fun i : PEmpty.{1} ↦ i.elim)
      (x := x)) ≫ f ≫ eqToHom (initialLiftObj_eq U (B := PEmpty.elim)
        (fun i : PEmpty.{1} ↦ i.elim) (x := y)).symm) (fun i ↦ i.elim)
  map_id _ := U.map_injective (by simp)
  map_comp _ _ := U.map_injective (by simp [Functor.map_comp])

lemma indiscreteFunctor_obj_eq (x : X) : U.obj ((indiscreteFunctor U).obj x) = x :=
  initialLiftObj_eq U (B := PEmpty.elim) (fun i : PEmpty.{1} ↦ i.elim) (x := x)

@[simp] lemma map_indiscreteFunctor_map {x y : X} (f : x ⟶ y) :
    U.map ((indiscreteFunctor U).map f) =
      eqToHom (indiscreteFunctor_obj_eq U x) ≫ f ≫ eqToHom (indiscreteFunctor_obj_eq U y).symm := by
  dsimp [indiscreteFunctor]; rw [IsInitialSourceLift.map_lift]

/-- Strict section identity `indiscreteFunctor U ⋙ U = 𝟭 X`. -/
theorem indiscreteFunctor_comp : indiscreteFunctor U ⋙ U = 𝟭 X :=
  CategoryTheory.Functor.ext (indiscreteFunctor_obj_eq U) fun _ _ _ ↦ by simp [Functor.comp_map]

/-- Lifting a morphism `f : U.obj C ⟶ x` into `(indiscreteFunctor U).obj x`. -/
noncomputable def indiscreteLift {C : A} {x : X} (f : U.obj C ⟶ x) :
    C ⟶ (indiscreteFunctor U).obj x :=
  (isInitialSourceLift_initialLift U (B := PEmpty.elim) (fun i : PEmpty.{1} ↦ i.elim)
    (x := x)).lift (f ≫ eqToHom (initialLiftObj_eq U (B := PEmpty.elim)
      (fun i : PEmpty.{1} ↦ i.elim) (x := x)).symm) (fun i ↦ i.elim)

@[simp] lemma map_indiscreteLift {C : A} {x : X} (f : U.obj C ⟶ x) :
    U.map (indiscreteLift U f) = f ≫ eqToHom (indiscreteFunctor_obj_eq U x).symm := by
  dsimp only [indiscreteLift, indiscreteFunctor]; rw [IsInitialSourceLift.map_lift]

/-- **Indiscrete right adjoint**: `U ⊣ indiscreteFunctor U`. -/
noncomputable def indiscreteAdjunction : U ⊣ indiscreteFunctor U :=
  Adjunction.mkOfHomEquiv
    { homEquiv _ x :=
        { toFun := indiscreteLift U, invFun h := U.map h ≫ eqToHom (indiscreteFunctor_obj_eq U x)
          left_inv _ := by simp, right_inv _ := U.map_injective (by simp) }
      homEquiv_naturality_left_symm _ _ := by simp [Functor.map_comp, assoc]
      homEquiv_naturality_right _ _ := U.map_injective (by simp [Functor.map_comp]) }

/-- `indiscreteFunctor U` is faithful. -/
instance instFaithfulIndiscreteFunctor : (indiscreteFunctor U).Faithful :=
  Functor.Faithful.of_comp_iso (G := U) (H := 𝟭 X) (eqToIso (indiscreteFunctor_comp U))

/-- `indiscreteFunctor U` is full. -/
instance instFullIndiscreteFunctor : (indiscreteFunctor U).Full where
  map_surjective {x y} h :=
    ⟨eqToHom (indiscreteFunctor_obj_eq U x).symm ≫ U.map h ≫
        eqToHom (indiscreteFunctor_obj_eq U y), U.map_injective (by simp)⟩

lemma indiscreteFunctor_obj_injective : Function.Injective (indiscreteFunctor U).obj :=
  fun x y h ↦ by rw [← indiscreteFunctor_obj_eq U x, ← indiscreteFunctor_obj_eq U y, h]

/-- The *discrete functor* `X ⥤ A` sending `x : X` to the initial lift of the total source. -/
noncomputable def discreteFunctor : X ⥤ A where
  obj x := initialLiftObj U (B := fun p : Σ B : A, x ⟶ U.obj B ↦ p.1) (fun p ↦ p.2)
  map {x y} f := initialLiftHom U (B := fun p : Σ B : A, x ⟶ U.obj B ↦ p.1) (fun p ↦ p.2)
    ⟨initialLiftObj U (B := fun p : Σ B : A, y ⟶ U.obj B ↦ p.1) (fun p ↦ p.2),
      f ≫ eqToHom (initialLiftObj_eq U (B := fun p : Σ B : A, y ⟶ U.obj B ↦ p.1)
        (fun p ↦ p.2)).symm⟩
  map_id _ := U.map_injective (by simp)
  map_comp _ _ := U.map_injective (by simp [Functor.map_comp])

lemma discreteFunctor_obj_eq (x : X) : U.obj ((discreteFunctor U).obj x) = x :=
  initialLiftObj_eq U (B := fun p : Σ B : A, x ⟶ U.obj B ↦ p.1) (fun p ↦ p.2)

@[simp] lemma map_discreteFunctor_map {x y : X} (f : x ⟶ y) :
    U.map ((discreteFunctor U).map f) =
      eqToHom (discreteFunctor_obj_eq U x) ≫ f ≫ eqToHom (discreteFunctor_obj_eq U y).symm :=
  map_initialLiftHom U (B := fun p : Σ B : A, x ⟶ U.obj B ↦ p.1) (fun p ↦ p.2) _

/-- Strict section identity `discreteFunctor U ⋙ U = 𝟭 X`. -/
theorem discreteFunctor_comp : discreteFunctor U ⋙ U = 𝟭 X :=
  CategoryTheory.Functor.ext (discreteFunctor_obj_eq U) fun _ _ _ ↦ by simp [Functor.comp_map]

/-- Lifting a morphism `f : x ⟶ U.obj B` out of `(discreteFunctor U).obj x`. -/
noncomputable def discreteLift {x : X} {B : A} (f : x ⟶ U.obj B) :
    (discreteFunctor U).obj x ⟶ B :=
  initialLiftHom U (B := fun p : Σ C : A, x ⟶ U.obj C ↦ p.1) (fun p ↦ p.2) ⟨B, f⟩

@[simp] lemma map_discreteLift {x : X} {B : A} (f : x ⟶ U.obj B) :
    U.map (discreteLift U f) = eqToHom (discreteFunctor_obj_eq U x) ≫ f :=
  map_initialLiftHom U (B := fun p : Σ C : A, x ⟶ U.obj C ↦ p.1) (fun p ↦ p.2) ⟨B, f⟩

/-- **Discrete left adjoint**: `discreteFunctor U ⊣ U`. -/
noncomputable def discreteAdjunction : discreteFunctor U ⊣ U :=
  Adjunction.mkOfHomEquiv
    { homEquiv x _ :=
        { toFun h := eqToHom (discreteFunctor_obj_eq U x).symm ≫ U.map h, invFun := discreteLift U
          left_inv _ := U.map_injective (by simp), right_inv _ := by simp }
      homEquiv_naturality_left_symm _ _ := U.map_injective (by simp [Functor.map_comp])
      homEquiv_naturality_right _ _ := by simp [Functor.map_comp, assoc] }

/-- `discreteFunctor U` is faithful. -/
instance instFaithfulDiscreteFunctor : (discreteFunctor U).Faithful :=
  Functor.Faithful.of_comp_iso (G := U) (H := 𝟭 X) (eqToIso (discreteFunctor_comp U))

/-- `discreteFunctor U` is full. -/
instance instFullDiscreteFunctor : (discreteFunctor U).Full where
  map_surjective {x y} h :=
    ⟨eqToHom (discreteFunctor_obj_eq U x).symm ≫ U.map h ≫ eqToHom (discreteFunctor_obj_eq U y),
      U.map_injective (by simp)⟩

lemma discreteFunctor_obj_injective : Function.Injective (discreteFunctor U).obj :=
  fun x y h ↦ by rw [← discreteFunctor_obj_eq U x, ← discreteFunctor_obj_eq U y, h]

end IsTopologicalFunctor
end FibresAndAdjoints

section FinalTargetLiftsAndDuality
universe w v₁ u₁ v₂ u₂
variable {A : Type u₁} [Category.{v₁} A] {X : Type u₂} [Category.{v₂} X] (U : A ⥤ X)

section SinkPredicates
variable {ι : Sort w} {x : X} {B : ι → A} (g : ∀ i : ι, U.obj (B i) ⟶ x) (A₀ : A)
  (e : U.obj A₀ = x) (b : ∀ i : ι, B i ⟶ A₀)

/-- `(A₀, e, b)` is a *sink lifting* of `g : ∀ i : ι, U.obj (B i) ⟶ x` if
`U.map (b i) = g i ≫ eqToHom e.symm` for every `i : ι`. -/
def IsSinkLifting : Prop := ∀ i : ι, U.map (b i) = g i ≫ eqToHom e.symm

@[grind =] lemma isSinkLifting_iff :
    IsSinkLifting U g A₀ e b ↔ ∀ i : ι, U.map (b i) = g i ≫ eqToHom e.symm := Iff.rfl

/-- A sink lifting `(A₀, e, b)` of `g : ∀ i : ι, U.obj (B i) ⟶ x` is a *final target lift* if
`h : U.obj A₀ ⟶ U.obj C` lifts to `A₀ ⟶ C` iff each `U.map (b i) ≫ h` lifts to `B i ⟶ C`. -/
def IsFinalTargetLift : Prop :=
  IsSinkLifting U g A₀ e b ∧
    ∀ ⦃C : A⦄ (h : U.obj A₀ ⟶ U.obj C),
      (∃ k : A₀ ⟶ C, U.map k = h) ↔ ∀ i : ι, ∃ w : B i ⟶ C, U.map w = U.map (b i) ≫ h

lemma isFinalTargetLift_def :
    IsFinalTargetLift U g A₀ e b =
      (IsSinkLifting U g A₀ e b ∧ ∀ ⦃C : A⦄ (h : U.obj A₀ ⟶ U.obj C),
        (∃ k : A₀ ⟶ C, U.map k = h) ↔ ∀ i : ι, ∃ w : B i ⟶ C, U.map w = U.map (b i) ≫ h) := by
  rfl

@[grind =] lemma isFinalTargetLift_iff :
    IsFinalTargetLift U g A₀ e b ↔
      IsSinkLifting U g A₀ e b ∧ ∀ ⦃C : A⦄ (h : U.obj A₀ ⟶ U.obj C),
        (∃ k : A₀ ⟶ C, U.map k = h) ↔ ∀ i : ι, ∃ w : B i ⟶ C, U.map w = U.map (b i) ≫ h := Iff.rfl
end SinkPredicates

namespace IsFinalTargetLift
variable {U} {ι : Sort w} {x : X} {B : ι → A} {g : ∀ i : ι, U.obj (B i) ⟶ x}
  {A₀ : A} {e : U.obj A₀ = x} {b : ∀ i : ι, B i ⟶ A₀}

section Methods
variable (hFinal : IsFinalTargetLift U g A₀ e b)
include hFinal
lemma isSinkLifting : IsSinkLifting U g A₀ e b := hFinal.1

lemma map_eq (i : ι) : U.map (b i) = g i ≫ eqToHom e.symm := hFinal.1 i
variable {C : A} (h : U.obj A₀ ⟶ U.obj C)
lemma exists_lift_iff :
    (∃ k : A₀ ⟶ C, U.map k = h) ↔ ∀ i : ι, ∃ w : B i ⟶ C, U.map w = U.map (b i) ≫ h := hFinal.2 h

lemma exists_lift (hh : ∀ i : ι, ∃ w : B i ⟶ C, U.map w = U.map (b i) ≫ h) :
    ∃ k : A₀ ⟶ C, U.map k = h := (hFinal.2 h).2 hh

/-- Noncomputably extract the lifted morphism `A₀ ⟶ C` for `h : U.obj A₀ ⟶ U.obj C`. -/
noncomputable def lift (hh : ∀ i : ι, ∃ w : B i ⟶ C, U.map w = U.map (b i) ≫ h) : A₀ ⟶ C :=
  (hFinal.exists_lift h hh).choose

lemma lift_def (hh : ∀ i : ι, ∃ w : B i ⟶ C, U.map w = U.map (b i) ≫ h) :
    hFinal.lift h hh = (hFinal.exists_lift h hh).choose := by rfl

@[simp, grind =] lemma map_lift (hh : ∀ i : ι, ∃ w : B i ⟶ C, U.map w = U.map (b i) ≫ h) :
    U.map (hFinal.lift h hh) = h := (hFinal.exists_lift h hh).choose_spec

@[reassoc] lemma lift_comp [U.Faithful] (w : ∀ i : ι, B i ⟶ C)
    (hw : ∀ i : ι, U.map (w i) = U.map (b i) ≫ h) (i : ι) :
    b i ≫ hFinal.lift h (fun j ↦ ⟨w j, hw j⟩) = w i :=
  U.map_injective (by rw [Functor.map_comp, map_lift, hw])

lemma lift_unique [U.Faithful] (hh : ∀ i : ι, ∃ w : B i ⟶ C, U.map w = U.map (b i) ≫ h)
    {k : A₀ ⟶ C} (hk : U.map k = h) : k = hFinal.lift h hh :=
  U.map_injective (hk.trans (hFinal.map_lift h hh).symm)
end Methods
end IsFinalTargetLift

private lemma exists_map_op_iff {C D : Aᵒᵖ} (g : U.op.obj C ⟶ U.op.obj D) :
    (∃ k : C ⟶ D, U.op.map k = g) ↔ ∃ k : D.unop ⟶ C.unop, U.map k = g.unop :=
  ⟨fun ⟨k, hk⟩ ↦ ⟨k.unop, congrArg Quiver.Hom.unop hk⟩,
    fun ⟨k, hk⟩ ↦ ⟨k.op, congrArg Quiver.Hom.op hk⟩⟩

/-- Initial source lifts along `U.op` correspond precisely to final target lifts along `U`. -/
lemma isInitialSourceLift_op_iff {ι : Sort w} {x : Xᵒᵖ} {B : ι → Aᵒᵖ}
    (f : ∀ i : ι, x ⟶ U.op.obj (B i)) (A₀ : Aᵒᵖ) (e : U.op.obj A₀ = x) (a : ∀ i : ι, A₀ ⟶ B i) :
    IsInitialSourceLift U.op f A₀ e a ↔
      IsFinalTargetLift U (B := fun i ↦ (B i).unop) (fun i ↦ (f i).unop)
        A₀.unop (congrArg Opposite.unop e) (fun i ↦ (a i).unop) := by
  refine ⟨fun ⟨hl, hi⟩ ↦ ⟨fun i ↦ by simpa [eqToHom_unop] using congrArg Quiver.Hom.unop (hl i),
      fun C h ↦ ?_⟩,
    fun ⟨hl, hf⟩ ↦ ⟨fun i ↦ Quiver.Hom.unop_inj (by simpa [eqToHom_unop] using hl i),
      fun C g ↦ ?_⟩⟩
  · have h' := hi (C := Opposite.op C) h.op; simp only [exists_map_op_iff] at h'
    simpa only [unop_comp, Functor.op_map, Quiver.Hom.unop_op] using h'
  · simp only [exists_map_op_iff]
    simpa only [unop_comp, Functor.op_map, Quiver.Hom.unop_op] using hf (C := C.unop) g.unop

/-- Final target lifts along `U.op` correspond precisely to initial source lifts along `U`. -/
lemma isFinalTargetLift_op_iff {ι : Sort w} {x : X} {B : ι → A}
    (f : ∀ i : ι, x ⟶ U.obj (B i)) (A₀ : Aᵒᵖ) (e : U.op.obj A₀ = Opposite.op x)
    (b : ∀ i : ι, Opposite.op (B i) ⟶ A₀) :
    IsFinalTargetLift U.op (B := fun i ↦ Opposite.op (B i)) (fun i ↦ (f i).op) A₀ e b ↔
      IsInitialSourceLift U f A₀.unop (congrArg Opposite.unop e) (fun i ↦ (b i).unop) := by
  refine ⟨fun ⟨hl, hf⟩ ↦ ⟨fun i ↦ by simpa [eqToHom_unop] using congrArg Quiver.Hom.unop (hl i),
      fun C g ↦ ?_⟩,
    fun ⟨hl, hi⟩ ↦ ⟨fun i ↦ Quiver.Hom.unop_inj (by simpa [eqToHom_unop] using hl i),
      fun C h ↦ ?_⟩⟩
  · have h' := hf (C := Opposite.op C) g.op; simp only [exists_map_op_iff] at h'
    simpa only [unop_comp, Functor.op_map, Quiver.Hom.unop_op] using h'
  · simp only [exists_map_op_iff]
    simpa only [unop_comp, Functor.op_map, Quiver.Hom.unop_op] using hi (C := C.unop) h.unop

namespace IsTopologicalFunctor
section FinalHelpers
variable [IsTopologicalFunctor U] {ι : Sort w} {x : X} {B : ι → A}

/-- Arbitrary-sort existence and uniqueness of final target lifts for a topological functor `U`. -/
theorem exists_unique_finalTargetLift_sort (g : ∀ i : ι, U.obj (B i) ⟶ x) :
    (∃ (A₀ : A) (e : U.obj A₀ = x) (b : ∀ i : ι, B i ⟶ A₀), IsFinalTargetLift U g A₀ e b) ∧
      ∀ (A₁ A₂ : A) (e₁ : U.obj A₁ = x) (e₂ : U.obj A₂ = x)
        (b₁ : ∀ i, B i ⟶ A₁) (b₂ : ∀ i, B i ⟶ A₂),
        IsFinalTargetLift U g A₁ e₁ b₁ → IsFinalTargetLift U g A₂ e₂ b₂ → A₁ = A₂ := by
  constructor
  · let T : Type (max u₁ v₂) :=
      { p : Σ C : A, x ⟶ U.obj C // ∀ i : ι, ∃ w : B i ⟶ p.1, U.map w = g i ≫ p.2 }
    let src : ∀ p : T, x ⟶ U.obj p.val.1 := fun p ↦ p.val.2
    let A₀ : A := initialLiftObj U src; let e : U.obj A₀ = x := initialLiftObj_eq U src
    let a := initialLiftHom U src; have hInit := isInitialSourceLift_initialLift U src
    have hb_exists (i : ι) : ∃ bi : B i ⟶ A₀, U.map bi = g i ≫ eqToHom e.symm :=
      hInit.exists_lift (g i ≫ eqToHom e.symm) fun p ↦ by
        obtain ⟨w, hw⟩ := p.property i
        exact ⟨w, by rw [hw, hInit.map_eq, assoc, eqToHom_trans_assoc, eqToHom_refl, id_comp]⟩
    choose b hb using hb_exists
    refine ⟨A₀, e, b, hb, fun C h ↦ ⟨fun ⟨k, hk⟩ i ↦ ⟨b i ≫ k, by rw [Functor.map_comp, hk]⟩,
      fun hw ↦ ?_⟩⟩
    let p₀ : T := ⟨⟨C, eqToHom e.symm ≫ h⟩, fun i ↦ by
      obtain ⟨w, hwi⟩ := hw i; exact ⟨w, by rw [hwi, hb i, assoc]⟩⟩
    exact ⟨a p₀, by rw [hInit.map_eq p₀]; dsimp [src, p₀]; simp⟩
  · intro A₁ A₂ e₁ e₂ b₁ b₂ h₁ h₂
    let F₁ : Fibre U x := ⟨A₁, e₁⟩; let F₂ : Fibre U x := ⟨A₂, e₂⟩
    have hle₁₂ : F₁ ≤ F₂ := h₁.exists_lift (eqToHom (e₁.trans e₂.symm)) fun i ↦
      ⟨b₂ i, by rw [h₁.map_eq, h₂.map_eq, assoc, eqToHom_trans]⟩
    have hle₂₁ : F₂ ≤ F₁ := h₂.exists_lift (eqToHom (e₂.trans e₁.symm)) fun i ↦
      ⟨b₁ i, by rw [h₂.map_eq, h₁.map_eq, assoc, eqToHom_trans]⟩
    have hF : F₁ = F₂ := le_antisymm hle₁₂ hle₂₁; exact congrArg Subtype.val hF

/-- Chosen lifted object realizing the final target lift of a `U`-structured sink `g`. -/
@[expose] noncomputable def finalLiftObj (g : ∀ i : ι, U.obj (B i) ⟶ x) : A :=
  (exists_unique_finalTargetLift_sort U g).1.choose

lemma finalLiftObj_def (g : ∀ i : ι, U.obj (B i) ⟶ x) :
    finalLiftObj U g = (exists_unique_finalTargetLift_sort U g).1.choose := by rfl

lemma finalLiftObj_eq (g : ∀ i : ι, U.obj (B i) ⟶ x) : U.obj (finalLiftObj U g) = x :=
  (exists_unique_finalTargetLift_sort U g).1.choose_spec.choose

/-- Chosen lifted morphism `B i ⟶ finalLiftObj U g` for `i : ι`. -/
@[expose] noncomputable def finalLiftHom (g : ∀ i : ι, U.obj (B i) ⟶ x) (i : ι) :
    B i ⟶ finalLiftObj U g :=
  (exists_unique_finalTargetLift_sort U g).1.choose_spec.choose_spec.choose i

lemma finalLiftHom_def (g : ∀ i : ι, U.obj (B i) ⟶ x) (i : ι) :
    finalLiftHom U g i =
      (exists_unique_finalTargetLift_sort U g).1.choose_spec.choose_spec.choose i := by rfl

lemma isFinalTargetLift_finalLift (g : ∀ i : ι, U.obj (B i) ⟶ x) :
    IsFinalTargetLift U g (finalLiftObj U g) (finalLiftObj_eq U g) (finalLiftHom U g) :=
  (exists_unique_finalTargetLift_sort U g).1.choose_spec.choose_spec.choose_spec

@[simp, grind =] lemma map_finalLiftHom (g : ∀ i : ι, U.obj (B i) ⟶ x) (i : ι) :
    U.map (finalLiftHom U g i) = g i ≫ eqToHom (finalLiftObj_eq U g).symm :=
  (isFinalTargetLift_finalLift U g).map_eq i
end FinalHelpers

/-- **Duality Theorem**: if `U : A ⥤ X` is topological, then `U.op : Aᵒᵖ ⥤ Xᵒᵖ` is topological. -/
theorem op (h : IsTopologicalFunctor U) : IsTopologicalFunctor U.op where
  toFaithful := inferInstance
  exists_unique_initialSourceLift _ x B f := by
    have hfin := exists_unique_finalTargetLift_sort U (B := fun i ↦ (B i).unop)
      (fun i ↦ (f i).unop)
    refine ⟨?_, fun A₁ A₂ e₁ e₂ a₁ a₂ h₁ h₂ ↦ ?_⟩
    · obtain ⟨A₀, e, b, hFinal⟩ := hfin.1
      exact ⟨Opposite.op A₀, (congrArg Opposite.op e).trans (Opposite.op_unop x),
        fun i ↦ (b i).op, (isInitialSourceLift_op_iff U f _ _ _).2 hFinal⟩
    · exact Opposite.unop_injective (hfin.2 A₁.unop A₂.unop (congrArg Opposite.unop e₁)
        (congrArg Opposite.unop e₂) (fun i ↦ (a₁ i).unop) (fun i ↦ (a₂ i).unop)
        ((isInitialSourceLift_op_iff U f A₁ e₁ a₁).1 h₁)
        ((isInitialSourceLift_op_iff U f A₂ e₂ a₂).1 h₂))
end IsTopologicalFunctor

/-- **Self-duality of topological functors**: `U.op` is topological iff `U` is topological. -/
theorem isTopologicalFunctor_op_iff : IsTopologicalFunctor U.op ↔ IsTopologicalFunctor U := by
  refine ⟨fun h ↦ ?_, IsTopologicalFunctor.op U⟩
  have hfaith : U.Faithful := ⟨fun hf ↦ Quiver.Hom.op_inj (U.op.map_injective
    (congrArg Quiver.Hom.op hf))⟩
  refine ⟨hfaith, fun _ _ B f ↦ ?_⟩
  have hfin := IsTopologicalFunctor.exists_unique_finalTargetLift_sort U.op
    (B := fun i ↦ Opposite.op (B i)) (fun i ↦ (f i).op)
  refine ⟨?_, fun A₁ A₂ e₁ e₂ a₁ a₂ h₁ h₂ ↦ ?_⟩
  · obtain ⟨A₀, e, b, hFinal⟩ := hfin.1
    exact ⟨A₀.unop, congrArg Opposite.unop e, fun i ↦ (b i).unop,
      (isFinalTargetLift_op_iff U f A₀ e b).1 hFinal⟩
  · exact congrArg Opposite.unop (hfin.2 (Opposite.op A₁) (Opposite.op A₂)
      (congrArg Opposite.op e₁) (congrArg Opposite.op e₂) (fun i ↦ (a₁ i).op) (fun i ↦ (a₂ i).op)
      ((isFinalTargetLift_op_iff U f (Opposite.op A₁) (congrArg Opposite.op e₁)
        (fun i ↦ (a₁ i).op)).2 h₁)
      ((isFinalTargetLift_op_iff U f (Opposite.op A₂) (congrArg Opposite.op e₂)
        (fun i ↦ (a₂ i).op)).2 h₂))
end FinalTargetLiftsAndDuality

section IsoTopologicalFunctors
universe w w' v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄
variable {A : Type u₁} [Category.{v₁} A] {X : Type u₂} [Category.{v₂} X] (U : A ⥤ X)

section IsoPredicates
variable {ι : Sort w} {x : X} {B : ι → A} (f : ∀ i : ι, x ⟶ U.obj (B i)) (A₀ : A)
  (e : U.obj A₀ ≅ x) (a : ∀ i : ι, A₀ ⟶ B i)

/-- An *isomorphism-invariant initial source lift* of `f : ∀ i : ι, x ⟶ U.obj (B i)` consists of
`A₀ : A`, `e : U.obj A₀ ≅ x`, and `a : ∀ i : ι, A₀ ⟶ B i` satisfying `U.map (a i) = e.hom ≫ f i`
and the universal initial lifting equivalence. -/
def IsIsoInitialSourceLift : Prop :=
  (∀ i : ι, U.map (a i) = e.hom ≫ f i) ∧
    ∀ ⦃C : A⦄ (g : U.obj C ⟶ U.obj A₀),
      (∃ h : C ⟶ A₀, U.map h = g) ↔ ∀ i : ι, ∃ w : C ⟶ B i, U.map w = g ≫ U.map (a i)

lemma isIsoInitialSourceLift_def :
    IsIsoInitialSourceLift U f A₀ e a =
      ((∀ i : ι, U.map (a i) = e.hom ≫ f i) ∧ ∀ ⦃C : A⦄ (g : U.obj C ⟶ U.obj A₀),
        (∃ h : C ⟶ A₀, U.map h = g) ↔ ∀ i : ι, ∃ w : C ⟶ B i, U.map w = g ≫ U.map (a i)) := by
  rfl

@[grind =] lemma isIsoInitialSourceLift_iff :
    IsIsoInitialSourceLift U f A₀ e a ↔
      (∀ i : ι, U.map (a i) = e.hom ≫ f i) ∧ ∀ ⦃C : A⦄ (g : U.obj C ⟶ U.obj A₀),
        (∃ h : C ⟶ A₀, U.map h = g) ↔ ∀ i : ι, ∃ w : C ⟶ B i, U.map w = g ≫ U.map (a i) := Iff.rfl
end IsoPredicates

/-- Every strict initial source lift yields an isomorphism-invariant initial source lift. -/
lemma IsInitialSourceLift.toIsIsoInitialSourceLift {U : A ⥤ X} {ι : Sort w} {x : X} {B : ι → A}
    {f : ∀ i : ι, x ⟶ U.obj (B i)} {A₀ : A} {e : U.obj A₀ = x} {a : ∀ i : ι, A₀ ⟶ B i}
    (h : IsInitialSourceLift U f A₀ e a) : IsIsoInitialSourceLift U f A₀ (eqToIso e) a := ⟨h.1, h.2⟩

namespace IsIsoInitialSourceLift
variable {U} {ι : Sort w} {x : X} {B : ι → A} {f : ∀ i : ι, x ⟶ U.obj (B i)}
  {A₀ : A} {e : U.obj A₀ ≅ x} {a : ∀ i : ι, A₀ ⟶ B i}

section Methods
variable (h : IsIsoInitialSourceLift U f A₀ e a)
include h
lemma map_eq (i : ι) : U.map (a i) = e.hom ≫ f i := h.1 i
variable {C : A} (g : U.obj C ⟶ U.obj A₀)
lemma exists_lift_iff :
    (∃ k : C ⟶ A₀, U.map k = g) ↔ ∀ i : ι, ∃ w : C ⟶ B i, U.map w = g ≫ U.map (a i) := h.2 g

lemma exists_lift (hg : ∀ i : ι, ∃ w : C ⟶ B i, U.map w = g ≫ U.map (a i)) :
    ∃ k : C ⟶ A₀, U.map k = g := (h.2 g).2 hg

/-- Noncomputably extract the lifted morphism `C ⟶ A₀`. -/
noncomputable def lift (hg : ∀ i : ι, ∃ w : C ⟶ B i, U.map w = g ≫ U.map (a i)) : C ⟶ A₀ :=
  (h.exists_lift g hg).choose

lemma lift_def (hg : ∀ i : ι, ∃ w : C ⟶ B i, U.map w = g ≫ U.map (a i)) :
    h.lift g hg = (h.exists_lift g hg).choose := by rfl

@[simp, grind =] lemma map_lift (hg : ∀ i : ι, ∃ w : C ⟶ B i, U.map w = g ≫ U.map (a i)) :
    U.map (h.lift g hg) = g := (h.exists_lift g hg).choose_spec

@[reassoc] lemma lift_comp [U.Faithful] (w : ∀ i : ι, C ⟶ B i)
    (hw : ∀ i : ι, U.map (w i) = g ≫ U.map (a i)) (i : ι) :
    h.lift g (fun j ↦ ⟨w j, hw j⟩) ≫ a i = w i :=
  U.map_injective (by rw [Functor.map_comp, map_lift, hw])

lemma lift_unique [U.Faithful] (hg : ∀ i : ι, ∃ w : C ⟶ B i, U.map w = g ≫ U.map (a i))
    {k : C ⟶ A₀} (hk : U.map k = g) : k = h.lift g hg :=
  U.map_injective (hk.trans (h.map_lift g hg).symm)
end Methods

section Iso
variable [U.Faithful] {A₁ A₂ : A} {e₁ : U.obj A₁ ≅ x} {e₂ : U.obj A₂ ≅ x}
  {a₁ : ∀ i : ι, A₁ ⟶ B i} {a₂ : ∀ i : ι, A₂ ⟶ B i}
  (h₁ : IsIsoInitialSourceLift U f A₁ e₁ a₁) (h₂ : IsIsoInitialSourceLift U f A₂ e₂ a₂)
include h₁ h₂

/-- Any two `IsIsoInitialSourceLift`s of the same source under faithful `U` are isomorphic over
`x`. -/
noncomputable def isoOfIsIsoInitialSourceLift : A₁ ≅ A₂ where
  hom := h₂.lift (e₁.hom ≫ e₂.inv) fun i ↦
    ⟨a₁ i, by rw [h₁.map_eq, h₂.map_eq, assoc, Iso.inv_hom_id_assoc]⟩
  inv := h₁.lift (e₂.hom ≫ e₁.inv) fun i ↦
    ⟨a₂ i, by rw [h₂.map_eq, h₁.map_eq, assoc, Iso.inv_hom_id_assoc]⟩
  hom_inv_id := U.map_injective (by simp [Functor.map_comp])
  inv_hom_id := U.map_injective (by simp [Functor.map_comp])

/-- Uniqueness up to unique isomorphism over `x` of `IsIsoInitialSourceLift`. -/
lemma existsUnique_iso : ∃! u : A₁ ⟶ A₂, U.map u ≫ e₂.hom = e₁.hom := by
  refine ⟨(isoOfIsIsoInitialSourceLift h₁ h₂).hom, ?_, fun u hu ↦ ?_⟩
  · dsimp [isoOfIsIsoInitialSourceLift]; rw [map_lift, assoc, Iso.inv_hom_id, comp_id]
  · refine U.map_injective ?_; dsimp [isoOfIsIsoInitialSourceLift]
    rw [map_lift, ← hu, assoc, Iso.hom_inv_id, comp_id]
end Iso
end IsIsoInitialSourceLift

/-- An *isomorphism-invariant topological functor* `U : A ⥤ X` is a faithful functor such that
every `U`-structured source admits an `IsIsoInitialSourceLift` (unique up to unique iso). -/
class IsIsoTopologicalFunctor (U : A ⥤ X) : Prop where
  /-- The functor `U : A ⥤ X` is faithful. -/
  toFaithful : U.Faithful := by infer_instance
  /-- Every `U`-structured source admits an isomorphism-invariant initial source lift. -/
  exists_isoInitialSourceLift :
    ∀ ⦃ι : Type (max u₁ v₂)⦄ {x : X} {B : ι → A} (f : ∀ i : ι, x ⟶ U.obj (B i)),
      ∃ (A₀ : A) (e : U.obj A₀ ≅ x) (a : ∀ i : ι, A₀ ⟶ B i),
        IsIsoInitialSourceLift U f A₀ e a

attribute [scoped instance] IsIsoTopologicalFunctor.toFaithful
@[grind =] lemma isIsoTopologicalFunctor_iff :
    IsIsoTopologicalFunctor U ↔ U.Faithful ∧
      ∀ ⦃ι : Type (max u₁ v₂)⦄ {x : X} {B : ι → A} (f : ∀ i : ι, x ⟶ U.obj (B i)),
        ∃ (A₀ : A) (e : U.obj A₀ ≅ x) (a : ∀ i : ι, A₀ ⟶ B i),
          IsIsoInitialSourceLift U f A₀ e a :=
              ⟨fun h ↦ ⟨h.toFaithful, h.exists_isoInitialSourceLift⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Every strict topological functor is an isomorphism-invariant topological functor. -/
lemma IsTopologicalFunctor.toIsIsoTopologicalFunctor [IsTopologicalFunctor U] :
    IsIsoTopologicalFunctor U where
  toFaithful := inferInstance
  exists_isoInitialSourceLift _ _ _ f :=
    let ⟨A₀, e, a, hInit⟩ := IsTopologicalFunctor.exists_initialSourceLift_sort U f
    ⟨A₀, eqToIso e, a, hInit.toIsIsoInitialSourceLift⟩

/-- An *isomorphism-invariant final target lift* of `g : ∀ i : ι, U.obj (B i) ⟶ x`. -/
def IsIsoFinalTargetLift {ι : Sort w} {x : X} {B : ι → A}
    (g : ∀ i : ι, U.obj (B i) ⟶ x) (A₀ : A) (e : U.obj A₀ ≅ x) (b : ∀ i : ι, B i ⟶ A₀) : Prop :=
  (∀ i : ι, U.map (b i) = g i ≫ e.inv) ∧
    ∀ ⦃C : A⦄ (h : U.obj A₀ ⟶ U.obj C),
      (∃ k : A₀ ⟶ C, U.map k = h) ↔ ∀ i : ι, ∃ w : B i ⟶ C, U.map w = U.map (b i) ≫ h

@[grind =] lemma isIsoFinalTargetLift_iff {ι : Sort w} {x : X} {B : ι → A}
    (g : ∀ i : ι, U.obj (B i) ⟶ x) (A₀ : A) (e : U.obj A₀ ≅ x) (b : ∀ i : ι, B i ⟶ A₀) :
    IsIsoFinalTargetLift U g A₀ e b ↔ (∀ i : ι, U.map (b i) = g i ≫ e.inv) ∧
      ∀ ⦃C : A⦄ (h : U.obj A₀ ⟶ U.obj C),
        (∃ k : A₀ ⟶ C, U.map k = h) ↔ ∀ i : ι, ∃ w : B i ⟶ C, U.map w = U.map (b i) ≫ h := Iff.rfl

private lemma isLimitOfIsoInitialLift [U.Faithful] {J : Type w} [Category.{w'} J]
    (F : J ⥤ A) {c : Cone (F ⋙ U)} (hc : IsLimit c) {A₀ : A} {e : U.obj A₀ ≅ c.pt}
    {a : ∀ j : J, A₀ ⟶ F.obj j} (hInit : IsIsoInitialSourceLift U (fun j ↦ c.π.app j) A₀ e a) :
    ∃ (cA : Cone F), Nonempty (IsLimit cA) ∧ Nonempty (U.mapCone cA ≅ c) := by
  let cA : Cone F := ⟨A₀, ⟨a, fun j j' k ↦ by
    dsimp; rw [id_comp]; refine U.map_injective ?_
    rw [Functor.map_comp, hInit.map_eq, hInit.map_eq, assoc]
    exact congrArg (e.hom ≫ ·) (c.w k).symm⟩⟩
  refine ⟨cA, ⟨{
    lift s := hInit.lift (hc.lift (U.mapCone s) ≫ e.inv) fun j ↦ ⟨s.π.app j, by
      rw [hInit.map_eq, assoc, Iso.inv_hom_id_assoc]; exact (hc.fac (U.mapCone s) j).symm⟩
    fac s j := hInit.lift_comp _ (fun j ↦ s.π.app j) (fun j ↦ by
      rw [hInit.map_eq, assoc, Iso.inv_hom_id_assoc]; exact (hc.fac (U.mapCone s) j).symm) j
    uniq s m hm := by
      refine U.map_injective ?_; rw [hInit.map_lift]
      have hm' : U.map m ≫ e.hom = hc.lift (U.mapCone s) :=
        hc.uniq (U.mapCone s) (U.map m ≫ e.hom) fun j ↦ by
          have hj := congrArg U.map (hm j); rw [Functor.map_comp] at hj
          simpa [cA, hInit.map_eq, assoc] using hj
      rw [← hm', assoc, Iso.hom_inv_id, comp_id] }⟩,
    ⟨Cone.ext e fun j ↦ by simpa [cA] using hInit.map_eq j⟩⟩

private lemma isColimitOfIsoFinalLift [U.Faithful] {J : Type w} [Category.{w'} J]
    (F : J ⥤ A) {c : Cocone (F ⋙ U)} (hc : IsColimit c) {A₀ : A} {e : U.obj A₀ ≅ c.pt}
    {b : ∀ j : J, F.obj j ⟶ A₀} (hFin : IsIsoFinalTargetLift U (fun j ↦ c.ι.app j) A₀ e b) :
    ∃ (cA : Cocone F), Nonempty (IsColimit cA) ∧ Nonempty (U.mapCocone cA ≅ c) := by
  let cA : Cocone F := ⟨A₀, ⟨b, fun j j' k ↦ by
    dsimp; rw [comp_id]; refine U.map_injective ?_
    rw [Functor.map_comp, hFin.1, hFin.1, ← assoc]; exact congrArg (· ≫ e.inv) (c.w k)⟩⟩
  have hex (s : Cocone F) : ∃ k : A₀ ⟶ s.pt, U.map k = e.hom ≫ hc.desc (U.mapCocone s) :=
    (hFin.2 (e.hom ≫ hc.desc (U.mapCocone s))).2 fun j ↦ ⟨s.ι.app j, by
      rw [hFin.1, assoc, Iso.inv_hom_id_assoc]; exact (hc.fac (U.mapCocone s) j).symm⟩
  refine ⟨cA, ⟨{
    desc s := (hex s).choose
    fac s j := U.map_injective (by
      rw [Functor.map_comp, (hex s).choose_spec, hFin.1, assoc, Iso.inv_hom_id_assoc]
      exact hc.fac (U.mapCocone s) j)
    uniq s m hm := by
      refine U.map_injective ?_; rw [(hex s).choose_spec]
      have hm' : e.inv ≫ U.map m = hc.desc (U.mapCocone s) :=
        hc.uniq (U.mapCocone s) (e.inv ≫ U.map m) fun j ↦ by
          have hj := congrArg U.map (hm j); rw [Functor.map_comp] at hj
          simpa [cA, hFin.1, assoc] using hj
      rw [← hm', Iso.hom_inv_id_assoc] }⟩,
    ⟨Cocone.ext e fun j ↦ by simpa [cA, assoc] using congrArg (· ≫ e.hom) (hFin.1 j)⟩⟩

namespace IsIsoTopologicalFunctor

/-- Arbitrary-sort `IsIsoInitialSourceLift` existence for `IsIsoTopologicalFunctor U`. -/
lemma exists_isoInitialSourceLift_sort [IsIsoTopologicalFunctor U] {ι : Sort w} {x : X}
    {B : ι → A} (f : ∀ i : ι, x ⟶ U.obj (B i)) :
    ∃ (A₀ : A) (e : U.obj A₀ ≅ x) (a : ∀ i : ι, A₀ ⟶ B i),
      IsIsoInitialSourceLift U f A₀ e a := by
  let J : Type (max u₁ v₂) :=
    { p : Σ C : A, x ⟶ U.obj C // ∃ i : ι, (⟨B i, f i⟩ : Σ C : A, x ⟶ U.obj C) = p }
  obtain ⟨A₀, e, aJ, hJ⟩ := IsIsoTopologicalFunctor.exists_isoInitialSourceLift (U := U)
    (B := fun p : J ↦ p.val.1) (fun p : J ↦ p.val.2)
  refine ⟨A₀, e, fun i ↦ aJ ⟨⟨B i, f i⟩, ⟨i, rfl⟩⟩,
    ⟨fun i ↦ hJ.map_eq ⟨⟨B i, f i⟩, ⟨i, rfl⟩⟩, fun C g ↦
      (hJ.exists_lift_iff g).trans ⟨fun h i ↦ h ⟨⟨B i, f i⟩, ⟨i, rfl⟩⟩, ?_⟩⟩⟩
  rintro h ⟨_, ⟨i, rfl⟩⟩; exact h i

/-- **Equivalence invariance of `IsIsoTopologicalFunctor`**: transferring across categorical
equivalences `eA : A' ≌ A`, `eX : X ≌ X'`, and `U' ≅ eA.functor ⋙ U ⋙ eX.functor`. -/
theorem of_equivalence {A' : Type u₃} [Category.{v₃} A'] {X' : Type u₄} [Category.{v₄} X']
    (U' : A' ⥤ X') [IsIsoTopologicalFunctor U]
    (eA : A' ≌ A) (eX : X ≌ X') (iso : U' ≅ eA.functor ⋙ U ⋙ eX.functor) :
    IsIsoTopologicalFunctor U' := by
  have hfaith : U'.Faithful := ⟨fun {C₁ _} h₁ h₂ hEq ↦ by
    have hnat₁ := iso.hom.naturality h₁; have hnat₂ := iso.hom.naturality h₂; rw [hEq] at hnat₁
    exact eA.functor.map_injective (U.map_injective (eX.functor.map_injective
      ((cancel_epi (iso.hom.app C₁)).1 (hnat₁.symm.trans hnat₂))))⟩
  let ψ : U' ⋙ eX.inverse ≅ eA.functor ⋙ U :=
    Functor.isoWhiskerRight iso eX.inverse ≪≫
      Functor.associator eA.functor (U ⋙ eX.functor) eX.inverse ≪≫
      Functor.isoWhiskerLeft eA.functor (Functor.associator U eX.functor eX.inverse ≪≫
        Functor.isoWhiskerLeft U eX.unitIso.symm ≪≫ Functor.rightUnitor U)
  refine ⟨hfaith, fun _ x' B' f' ↦ ?_⟩
  let f : ∀ i, eX.inverse.obj x' ⟶ U.obj (eA.functor.obj (B' i)) :=
    fun i ↦ eX.inverse.map (f' i) ≫ ψ.hom.app (B' i)
  obtain ⟨A₀, e, a, hInit⟩ := exists_isoInitialSourceLift_sort U f
  let A₀' : A' := eA.inverse.obj A₀
  let e_inv := ψ.app A₀' ≪≫ U.mapIso (eA.counitIso.app A₀) ≪≫ e
  let e' : U'.obj A₀' ≅ x' := eX.inverse.preimageIso e_inv
  let a' : ∀ i, A₀' ⟶ B' i := fun i ↦ eA.inverse.map (a i) ≫ eA.unitIso.inv.app (B' i)
  have hunit_inv (Y : A') :
      eA.functor.map (eA.unitIso.inv.app Y) = eA.counitIso.hom.app (eA.functor.obj Y) := by
    apply (cancel_epi (eA.functor.map (eA.unitIso.hom.app Y))).1
    rw [← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
    dsimp only [Functor.id_obj]
    exact (eA.functor_unitIso_comp Y).symm
  have ha'_functor (i) : eA.functor.map (a' i) = eA.counitIso.hom.app A₀ ≫ a i := by
    dsimp [a']; rw [Functor.map_comp, hunit_inv]; exact eA.counitIso.hom.naturality (a i)
  have hlift (i) : U'.map (a' i) = e'.hom ≫ f' i := by
    refine eX.inverse.map_injective ((cancel_mono (ψ.hom.app (B' i))).1 ?_)
    have hnat : eX.inverse.map (U'.map (a' i)) ≫ ψ.hom.app (B' i) =
        ψ.hom.app A₀' ≫ U.map (eA.functor.map (a' i)) := ψ.hom.naturality (a' i)
    have hpre : eX.inverse.map e'.hom = e_inv.hom := Functor.map_preimage eX.inverse e_inv.hom
    rw [hnat, ha'_functor, Functor.map_comp, hInit.map_eq, Functor.map_comp, hpre]
    simp only [e_inv, f, Iso.trans_hom, Functor.mapIso_hom, assoc]; rfl
  refine ⟨A₀', e', a', hlift, fun C' g' ↦
    ⟨fun ⟨h', hh'⟩ i ↦ ⟨h' ≫ a' i, by rw [Functor.map_comp, hh']⟩, fun hw' ↦ ?_⟩⟩
  let g : U.obj (eA.functor.obj C') ⟶ U.obj A₀ :=
    ψ.inv.app C' ≫ eX.inverse.map g' ≫ ψ.hom.app A₀' ≫ U.map (eA.counitIso.hom.app A₀)
  obtain ⟨h, hh⟩ := hInit.exists_lift g fun i ↦ by
    obtain ⟨w', hw'i⟩ := hw' i
    have hnat₁ : eX.inverse.map (U'.map w') ≫ ψ.hom.app (B' i) =
        ψ.hom.app C' ≫ U.map (eA.functor.map w') := ψ.hom.naturality w'
    have hnat₂ : eX.inverse.map (U'.map (a' i)) ≫ ψ.hom.app (B' i) =
        ψ.hom.app A₀' ≫ U.map (eA.functor.map (a' i)) := ψ.hom.naturality (a' i)
    refine ⟨eA.functor.map w', ?_⟩
    rw [show U.map (eA.functor.map w') = ψ.inv.app C' ≫ eX.inverse.map (U'.map w') ≫
        ψ.hom.app (B' i) by rw [hnat₁, Iso.inv_hom_id_app_assoc],
      hw'i, Functor.map_comp, assoc, hnat₂, ha'_functor, Functor.map_comp]; simp only [g, assoc]
  let h' : C' ⟶ A₀' := eA.unitIso.hom.app C' ≫ eA.inverse.map h
  have hh'_functor : eA.functor.map h' ≫ eA.counitIso.hom.app A₀ = h := by
    dsimp [h']; rw [Functor.map_comp, assoc]
    have hcn : eA.functor.map (eA.inverse.map h) ≫ eA.counitIso.hom.app A₀ =
        eA.counitIso.hom.app (eA.functor.obj C') ≫ h := eA.counitIso.hom.naturality h
    rw [hcn, ← assoc, eA.functor_unitIso_comp, id_comp]
  refine ⟨h', eX.inverse.map_injective ((cancel_mono (ψ.hom.app A₀')).1 ?_)⟩
  have hU_eq : U.map (eA.functor.map h') = ψ.inv.app C' ≫ eX.inverse.map g' ≫ ψ.hom.app A₀' := by
    apply (cancel_mono (U.map (eA.counitIso.hom.app A₀))).1
    rw [← Functor.map_comp, hh'_functor, hh]; simp only [g, assoc]
  have hnat : eX.inverse.map (U'.map h') ≫ ψ.hom.app A₀' =
      ψ.hom.app C' ≫ U.map (eA.functor.map h') := ψ.hom.naturality h'
  rw [hnat, hU_eq, Iso.hom_inv_id_app_assoc]

/-- Arbitrary-sort `IsIsoFinalTargetLift` existence for `IsIsoTopologicalFunctor U`. -/
lemma exists_isoFinalTargetLift_sort [IsIsoTopologicalFunctor U] {ι : Sort w} {x : X}
    {B : ι → A} (g : ∀ i : ι, U.obj (B i) ⟶ x) :
    ∃ (A₀ : A) (e : U.obj A₀ ≅ x) (b : ∀ i : ι, B i ⟶ A₀), IsIsoFinalTargetLift U g A₀ e b := by
  let T : Type (max u₁ v₂) :=
    { p : Σ C : A, x ⟶ U.obj C // ∀ i : ι, ∃ w : B i ⟶ p.1, U.map w = g i ≫ p.2 }
  obtain ⟨A₀, e, a, hInit⟩ := exists_isoInitialSourceLift_sort U (B := fun p : T ↦ p.val.1)
    (fun p : T ↦ p.val.2)
  have hb_exists (i : ι) : ∃ bi : B i ⟶ A₀, U.map bi = g i ≫ e.inv :=
    hInit.exists_lift (g i ≫ e.inv) fun p ↦ by
      obtain ⟨w, hw⟩ :=
          p.property i; exact ⟨w, by rw [hw, hInit.map_eq, assoc, Iso.inv_hom_id_assoc]⟩
  choose b hb using hb_exists
  refine ⟨A₀, e, b, hb, fun C h ↦ ⟨fun ⟨k, hk⟩ i ↦ ⟨b i ≫ k, by rw [Functor.map_comp, hk]⟩,
    fun hw ↦ ?_⟩⟩
  let p₀ : T := ⟨⟨C, e.inv ≫ h⟩, fun i ↦ by
    obtain ⟨w, hwi⟩ := hw i; exact ⟨w, by rw [hwi, hb i, assoc]⟩⟩
  exact ⟨a p₀, by rw [hInit.map_eq p₀]; dsimp [p₀]; rw [Iso.hom_inv_id_assoc]⟩

/-- **Duality for `IsIsoTopologicalFunctor`**: `U.op` is isomorphism-invariant topological. -/
theorem op (h : IsIsoTopologicalFunctor U) : IsIsoTopologicalFunctor U.op where
  toFaithful := inferInstance
  exists_isoInitialSourceLift _ _ B f := by
    obtain ⟨A₀, e, b, hlift, hfin⟩ := exists_isoFinalTargetLift_sort U (B := fun i ↦ (B i).unop)
      (fun i ↦ (f i).unop)
    refine ⟨Opposite.op A₀, e.symm.op, fun i ↦ (b i).op,
      fun i ↦ Quiver.Hom.unop_inj (by simpa using hlift i), fun C g ↦ ?_⟩
    simp only [exists_map_op_iff]
    simpa only [unop_comp, Functor.op_map, Quiver.Hom.unop_op] using hfin (C := C.unop) g.unop

section IsoLimits
variable [IsIsoTopologicalFunctor U]
include U
/-- If `F ⋙ U` has a limit in `X` and `IsIsoTopologicalFunctor U`, then `F` has a limit in `A`. -/
lemma hasLimit_of_hasLimit_comp {J : Type w} [Category.{w'} J] (F : J ⥤ A) [HasLimit (F ⋙ U)] :
    HasLimit F := by
  obtain ⟨_, _, _, hInit⟩ := exists_isoInitialSourceLift_sort U (fun j : J ↦ limit.π (F ⋙ U) j)
  obtain ⟨cA, ⟨hcA⟩, _⟩ := isLimitOfIsoInitialLift U F (limit.isLimit (F ⋙ U)) hInit
  exact ⟨⟨⟨cA, hcA⟩⟩⟩

/-- Whenever `X` has limits of shape `J` and `IsIsoTopologicalFunctor U`, so does `A`. -/
lemma hasLimitsOfShape (J : Type w) [Category.{w'} J] [HasLimitsOfShape J X] :
    HasLimitsOfShape J A := ⟨fun F ↦ hasLimit_of_hasLimit_comp U F⟩

/-- **Completeness lifting for `IsIsoTopologicalFunctor`**. -/
lemma hasLimitsOfSize [HasLimitsOfSize.{w, w'} X] : HasLimitsOfSize.{w, w'} A :=
  ⟨fun J _ ↦ hasLimitsOfShape U J⟩

/-- If `F ⋙ U` has a colimit in `X` and `IsIsoTopologicalFunctor U`, then `F` has a colimit. -/
lemma hasColimit_of_hasColimit_comp {J : Type w} [Category.{w'} J] (F : J ⥤ A)
    [HasColimit (F ⋙ U)] : HasColimit F := by
  obtain ⟨_, _, _, hFin⟩ := exists_isoFinalTargetLift_sort U (fun j : J ↦ colimit.ι (F ⋙ U) j)
  obtain ⟨cA, ⟨hcA⟩, _⟩ := isColimitOfIsoFinalLift U F (colimit.isColimit (F ⋙ U)) hFin
  exact ⟨⟨⟨cA, hcA⟩⟩⟩

/-- Whenever `X` has colimits of shape `J` and `IsIsoTopologicalFunctor U`, so does `A`. -/
lemma hasColimitsOfShape (J : Type w) [Category.{w'} J] [HasColimitsOfShape J X] :
    HasColimitsOfShape J A := ⟨fun F ↦ hasColimit_of_hasColimit_comp U F⟩

/-- **Cocompleteness lifting for `IsIsoTopologicalFunctor`**. -/
lemma hasColimitsOfSize [HasColimitsOfSize.{w, w'} X] : HasColimitsOfSize.{w, w'} A :=
  ⟨fun J _ ↦ hasColimitsOfShape U J⟩
end IsoLimits
end IsIsoTopologicalFunctor

/-- **Self-duality for `IsIsoTopologicalFunctor`**. -/
theorem isIsoTopologicalFunctor_op_iff :
    IsIsoTopologicalFunctor U.op ↔ IsIsoTopologicalFunctor U := by
  refine ⟨fun h ↦ ?_, IsIsoTopologicalFunctor.op U⟩
  have h_opop : IsIsoTopologicalFunctor U.op.op := IsIsoTopologicalFunctor.op U.op h
  exact IsIsoTopologicalFunctor.of_equivalence U.op.op U (opOpEquivalence A).symm
    (opOpEquivalence X) (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by simp))
end IsoTopologicalFunctors

section LimitsAndColimits
universe w w' v₁ u₁ v₂ u₂
namespace IsTopologicalFunctor
variable {A : Type u₁} [Category.{v₁} A] {X : Type u₂} [Category.{v₂} X] (U : A ⥤ X)
  [IsTopologicalFunctor U]
include U

/-- **Limit lifting**: if `F ⋙ U` has a limit in `X`, then `F` has a limit in `A`. -/
lemma hasLimit_of_hasLimit_comp {J : Type w} [Category.{w'} J] (F : J ⥤ A) [HasLimit (F ⋙ U)] :
    HasLimit F := by
  have := toIsIsoTopologicalFunctor U; exact IsIsoTopologicalFunctor.hasLimit_of_hasLimit_comp U F

/-- If `F ⋙ U` has a limit in `X`, then `U` preserves the limit of `F`. -/
lemma preservesLimit_of_hasLimit_comp {J : Type w} [Category.{w'} J] (F : J ⥤ A)
    [HasLimit (F ⋙ U)] : PreservesLimit F U := by
  obtain ⟨_, ⟨hcA⟩, ⟨hIso⟩⟩ := isLimitOfIsoInitialLift U F (limit.isLimit (F ⋙ U))
    (isInitialSourceLift_initialLift U (fun j : J ↦ limit.π (F ⋙ U) j)).toIsIsoInitialSourceLift
  exact preservesLimit_of_preserves_limit_cone hcA ((limit.isLimit (F ⋙ U)).ofIsoLimit hIso.symm)

/-- Whenever `X` has limits of shape `J`, `A` has limits of shape `J`. -/
lemma hasLimitsOfShape (J : Type w) [Category.{w'} J] [HasLimitsOfShape J X] :
    HasLimitsOfShape J A := ⟨fun F ↦ hasLimit_of_hasLimit_comp U F⟩

/-- Every topological functor preserves all limits of shape `J`. -/
lemma preservesLimitsOfShape (J : Type w) [Category.{w'} J] : PreservesLimitsOfShape J U :=
  let _ := (discreteAdjunction U).rightAdjoint_preservesLimits.{w', w}; inferInstance

/-- Whenever `X` has limits of size `.{w, w'}`, `A` has limits of size `.{w, w'}`. -/
lemma hasLimitsOfSize [HasLimitsOfSize.{w, w'} X] : HasLimitsOfSize.{w, w'} A :=
  ⟨fun J _ ↦ hasLimitsOfShape U J⟩

/-- **Limit preservation**: every topological functor preserves all limits of arbitrary size. -/
lemma preservesLimitsOfSize : PreservesLimitsOfSize.{w, w'} U :=
  (discreteAdjunction U).rightAdjoint_preservesLimits

/-- **Colimit lifting**: if `F ⋙ U` has a colimit in `X`, then `F` has a colimit in `A`. -/
lemma hasColimit_of_hasColimit_comp {J : Type w} [Category.{w'} J] (F : J ⥤ A)
    [HasColimit (F ⋙ U)] : HasColimit F :=
  let _ := toIsIsoTopologicalFunctor U; IsIsoTopologicalFunctor.hasColimit_of_hasColimit_comp U F

/-- If `F ⋙ U` has a colimit in `X`, then `U` preserves the colimit of `F`. -/
lemma preservesColimit_of_hasColimit_comp {J : Type w} [Category.{w'} J] (F : J ⥤ A)
    [HasColimit (F ⋙ U)] : PreservesColimit F U := by
  have hFin := isFinalTargetLift_finalLift U (fun j : J ↦ colimit.ι (F ⋙ U) j)
  obtain ⟨_, ⟨hcA⟩, ⟨hIso⟩⟩ := isColimitOfIsoFinalLift U F (colimit.isColimit (F ⋙ U))
    (e := eqToIso (finalLiftObj_eq U _)) ⟨hFin.1, hFin.2⟩
  exact preservesColimit_of_preserves_colimit_cocone hcA
    ((colimit.isColimit (F ⋙ U)).ofIsoColimit hIso.symm)

/-- Whenever `X` has colimits of shape `J`, `A` has colimits of shape `J`. -/
lemma hasColimitsOfShape (J : Type w) [Category.{w'} J] [HasColimitsOfShape J X] :
    HasColimitsOfShape J A := ⟨fun F ↦ hasColimit_of_hasColimit_comp U F⟩

/-- Every topological functor preserves all colimits of shape `J`. -/
lemma preservesColimitsOfShape (J : Type w) [Category.{w'} J] : PreservesColimitsOfShape J U :=
  let _ := (indiscreteAdjunction U).leftAdjoint_preservesColimits.{w', w}; inferInstance

/-- Whenever `X` has colimits of size `.{w, w'}`, `A` has colimits of size `.{w, w'}`. -/
lemma hasColimitsOfSize [HasColimitsOfSize.{w, w'} X] : HasColimitsOfSize.{w, w'} A :=
  ⟨fun J _ ↦ hasColimitsOfShape U J⟩

/-- **Colimit preservation**: every topological functor preserves all colimits of arbitrary size. -/
lemma preservesColimitsOfSize : PreservesColimitsOfSize.{w, w'} U :=
  (indiscreteAdjunction U).leftAdjoint_preservesColimits
end IsTopologicalFunctor
end LimitsAndColimits

section Witnesses
universe w u

/-- `MarkedSet.forgetFunctor : MarkedSet.{u} ⥤ Type u` is a strict topological functor. -/
instance MarkedSet.instIsTopologicalFunctor :
    IsTopologicalFunctor MarkedSet.forgetFunctor.{u} where
  toFaithful := inferInstance
  exists_unique_initialSourceLift _ X _ f := by
    have hInit := MarkedSet.isInitialLift_source (fun i (x : X) ↦ f i x)
    refine ⟨⟨MarkedSet.sourceLiftObj (fun i (x : X) ↦ f i x), rfl,
        MarkedSet.sourceLiftHom (fun i (x : X) ↦ f i x),
        fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl, fun C g ↦ ?_⟩,
      fun ⟨c₁, m₁⟩ ⟨c₂, m₂⟩ e₁ e₂ a₁ a₂ h₁ h₂ ↦ ?_⟩
    · have hiff := hInit.exists_lift_iff (Z := C) (fun z ↦ g z)
      exact Iff.trans ⟨fun ⟨k, hk⟩ ↦ ⟨k, fun z ↦ ConcreteCategory.congr_hom hk z⟩,
        fun ⟨k, hk⟩ ↦ ⟨k, ConcreteCategory.hom_ext _ _ hk⟩⟩ (hiff.trans
        ⟨fun hw i ↦ let ⟨w, hwi⟩ := hw i; ⟨w, ConcreteCategory.hom_ext _ _ hwi⟩,
          fun hw i ↦ let ⟨w, hwi⟩ := hw i; ⟨w, fun z ↦ ConcreteCategory.congr_hom hwi z⟩⟩)
    · have hc : c₁ = c₂ := e₁.trans e₂.symm; subst hc
      let iso := IsInitialSourceLift.isoOfIsInitialSourceLift h₁ h₂
      refine MarkedSet.ext rfl fun x ↦ le_antisymm ?_ ?_
      · have hh := ConcreteCategory.congr_hom (IsInitialSourceLift.map_isoOfIsInitialSourceLift_hom
          h₁ h₂) x; simp only [MarkedSet.forgetFunctor_map_apply] at hh
        have hle := iso.hom.property x; rwa [hh] at hle
      · have hh := ConcreteCategory.congr_hom (IsInitialSourceLift.map_isoOfIsInitialSourceLift_inv
          h₁ h₂) x; simp only [MarkedSet.forgetFunctor_map_apply] at hh
        have hle := iso.inv.property x; rwa [hh] at hle

private def parityMarkedSet : MarkedSet.{0} := ⟨ℕ, fun n ↦ decide (n % 2 = 0)⟩

private def shiftFun (n : ℕ) : ℕ ⟶ ℕ := ↾(fun x : ℕ ↦ x + n)

/-- Positive nontrivial witness for source lifting and initial source lifts over `ℕ`. -/
lemma exists_initialSourceLift_nontrivial :
    ∃ (A : Type 1) (_ : LargeCategory A) (U : A ⥤ Type) (_ : Nontrivial (Fibre U ℕ))
      (B : ℕ → A) (f : ∀ n : ℕ, ℕ ⟶ U.obj (B n)) (A₀ : A) (e : U.obj A₀ = ℕ)
      (a : ∀ n : ℕ, A₀ ⟶ B n),
      IsSourceLifting U f A₀ e a ∧ IsInitialSourceLift U f A₀ e a ∧
        IsIsoInitialSourceLift U f A₀ (eqToIso e) a :=
  let h := IsTopologicalFunctor.isInitialSourceLift_initialLift MarkedSet.forgetFunctor
    (B := fun _ ↦ parityMarkedSet) shiftFun
  ⟨MarkedSet.{0}, inferInstance, MarkedSet.forgetFunctor, MarkedSet.nontrivial_fiber ℕ,
    fun _ ↦ parityMarkedSet, shiftFun, _, _, _, h.1, h, h.toIsIsoInitialSourceLift⟩

/-- Negative nontrivial witness for `IsSourceLifting`, `IsInitialSourceLift`, and
`IsIsoInitialSourceLift` on `ℕ`. -/
lemma exists_not_initialSourceLift_nontrivial :
    ∃ (B : ℕ → Type) (f : ∀ n : ℕ, ℕ ⟶ B n) (A₀ : Type) (e : (𝟭 Type).obj A₀ = ℕ)
      (a : ∀ n : ℕ, A₀ ⟶ B n),
      ¬ IsSourceLifting (𝟭 Type) f A₀ e a ∧ ¬ IsInitialSourceLift (𝟭 Type) f A₀ e a ∧
        ¬ IsIsoInitialSourceLift (𝟭 Type) f A₀ (eqToIso e) a := by
  refine ⟨fun _ ↦ ℕ, fun _ ↦ 𝟙 ℕ, ℕ, rfl, fun _ ↦ ↾(fun _ : ℕ ↦ 0), ?_, ?_, ?_⟩
  · exact fun h ↦ Nat.one_ne_zero (ConcreteCategory.congr_hom (h 0) (1 : ℕ)).symm
  · exact fun h ↦ Nat.one_ne_zero (ConcreteCategory.congr_hom (h.1 0) (1 : ℕ)).symm
  · exact fun h ↦ Nat.one_ne_zero (ConcreteCategory.congr_hom (h.map_eq 0) (1 : ℕ)).symm

/-- Positive nontrivial witness for `IsSinkLifting`, `IsFinalTargetLift`, and
`IsIsoFinalTargetLift` on `MarkedSet.forgetFunctor` over `ℕ`. -/
lemma exists_finalTargetLift_nontrivial :
    ∃ (A : Type 1) (_ : LargeCategory A) (U : A ⥤ Type) (_ : Nontrivial (Fibre U ℕ))
      (B : ℕ → A) (g : ∀ n : ℕ, U.obj (B n) ⟶ ℕ) (A₀ : A) (e : U.obj A₀ = ℕ)
      (b : ∀ n : ℕ, B n ⟶ A₀),
      IsSinkLifting U g A₀ e b ∧ IsFinalTargetLift U g A₀ e b ∧
        IsIsoFinalTargetLift U g A₀ (eqToIso e) b :=
  let h := IsTopologicalFunctor.isFinalTargetLift_finalLift MarkedSet.forgetFunctor
    (B := fun _ ↦ parityMarkedSet) shiftFun
  ⟨MarkedSet.{0}, inferInstance, MarkedSet.forgetFunctor, MarkedSet.nontrivial_fiber ℕ,
    fun _ ↦ parityMarkedSet, shiftFun, _, _, _, h.1, h, ⟨h.1, h.2⟩⟩

/-- Negative nontrivial witness for `IsSinkLifting`, `IsFinalTargetLift`, and
`IsIsoFinalTargetLift` on `ℕ`. -/
lemma exists_not_finalTargetLift_nontrivial :
    ∃ (B : ℕ → Type) (g : ∀ n : ℕ, B n ⟶ ℕ) (A₀ : Type) (e : (𝟭 Type).obj A₀ = ℕ)
      (b : ∀ n : ℕ, B n ⟶ A₀),
      ¬ IsSinkLifting (𝟭 Type) g A₀ e b ∧ ¬ IsFinalTargetLift (𝟭 Type) g A₀ e b ∧
        ¬ IsIsoFinalTargetLift (𝟭 Type) g A₀ (eqToIso e) b := by
  refine ⟨fun _ ↦ ℕ, fun _ ↦ 𝟙 ℕ, ℕ, rfl, fun _ ↦ ↾(fun _ : ℕ ↦ 0), ?_, ?_, ?_⟩
  · exact fun h ↦ Nat.one_ne_zero (ConcreteCategory.congr_hom (h 0) (1 : ℕ)).symm
  · exact fun h ↦ Nat.one_ne_zero (ConcreteCategory.congr_hom (h.1 0) (1 : ℕ)).symm
  · exact fun h ↦ Nat.one_ne_zero (ConcreteCategory.congr_hom (h.1 0) (1 : ℕ)).symm

/-- Positive witness for `IsTopologicalFunctor` and `IsIsoTopologicalFunctor` with nontrivial
carrier and fibres via `MarkedSet.forgetFunctor`. -/
lemma exists_isTopologicalFunctor_nontrivial :
    ∃ (A : Type 1) (_ : LargeCategory A) (_ : Nontrivial A) (U : A ⥤ Type)
      (_ : Nontrivial (Fibre U ℕ)), IsTopologicalFunctor U ∧ IsIsoTopologicalFunctor U :=
  ⟨MarkedSet.{0}, inferInstance,
    ⟨⟨⟨ℕ, fun _ ↦ false⟩, ⟨ℕ, fun _ ↦ true⟩, fun h ↦ by
      injection h with _ hm; exact Bool.noConfusion (congrFun hm 0)⟩⟩,
    MarkedSet.forgetFunctor, MarkedSet.nontrivial_fiber ℕ, inferInstance,
    IsTopologicalFunctor.toIsIsoTopologicalFunctor _⟩

/-- Negative witness for `IsTopologicalFunctor` and `IsIsoTopologicalFunctor` via the inclusion
of nonempty sets into `Type` (faithful on a nontrivial category, yet admitting no lift over
`PEmpty`). -/
lemma exists_not_isTopologicalFunctor_nontrivial :
    ∃ (A : Type 1) (_ : LargeCategory A) (_ : Nontrivial A) (U : A ⥤ Type),
      U.Faithful ∧ ¬ IsIsoTopologicalFunctor U ∧ ¬ IsTopologicalFunctor U := by
  let P : ObjectProperty Type := fun X ↦ Nonempty X
  have hN : Nontrivial P.FullSubcategory :=
    ⟨⟨⟨Bool, ⟨true⟩⟩, ⟨ℕ, ⟨0⟩⟩, fun h ↦ by
      have hty : Bool = ℕ := congrArg ObjectProperty.FullSubcategory.obj h
      have : Finite ℕ := hty ▸ (inferInstance : Finite Bool); exact not_finite ℕ⟩⟩
  have hNotIso : ¬ IsIsoTopologicalFunctor P.ι := fun _ ↦ by
    obtain ⟨A₀, e, -, -⟩ := IsIsoTopologicalFunctor.exists_isoInitialSourceLift_sort P.ι
      (ι := PEmpty.{1}) (x := PEmpty.{1}) (B := PEmpty.elim) (fun i ↦ i.elim)
    obtain ⟨x₀⟩ := A₀.property; exact (e.hom x₀).elim
  exact ⟨P.FullSubcategory, inferInstance, hN, P.ι, inferInstance, hNotIso,
    fun _ ↦ hNotIso (IsTopologicalFunctor.toIsIsoTopologicalFunctor P.ι)⟩

end Witnesses
end PaperLib.CategoryTheory
