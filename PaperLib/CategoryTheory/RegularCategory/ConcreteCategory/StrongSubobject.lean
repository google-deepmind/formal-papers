module

public import PaperLib.CategoryTheory.RegularCategory.ConcreteCategory.TopologicalOver
public import Mathlib.CategoryTheory.Subobject.Basic

/-!
# Strong Subobjects and Subset Classification in Topological Categories

This module defines the partially ordered type of strong subobjects
`PaperLib.CategoryTheory.StrongSubobject` of an object in an arbitrary category and establishes
Wyler's order isomorphism `StrongSubobject B₀ ≃o Set (U.obj B₀)` in any category `B` topological
over `Type u` via `U : B ⥤ Type u`. As consequences, strong subobjects in a category topological
over `Type u` form a `u`-small type (`Small.{u} (StrongSubobject B₀)`) and a nontrivial poset over
any nonempty carrier, while concrete witnesses on `Type u` and `MarkedSet` show that strong
subobjects form a proper sub-poset of all categorical subobjects in general topological categories.

## Main declarations

- `PaperLib.CategoryTheory.StrongSubobject`,
  `PaperLib.CategoryTheory.StrongSubobject.mkOfStrongMono`: strong subobjects
  `{ S : Subobject B₀ // StrongMono S.arrow }` and canonical construction from a strong
  monomorphism.
- `PaperLib.CategoryTheory.TopologicalOver.strongSubobjectToSet`,
  `PaperLib.CategoryTheory.TopologicalOver.strongSubobjectOrderIso`: underlying-subset map and
  order isomorphism `StrongSubobject B₀ ≃o Set (U.obj B₀)` for categories topological over
  `Type u`.
- `PaperLib.CategoryTheory.TopologicalOver.small_strongSubobject`,
  `PaperLib.CategoryTheory.TopologicalOver.nontrivial_strongSubobject`: `u`-smallness and
  nontriviality of `StrongSubobject B₀`.
- `PaperLib.CategoryTheory.strongSubobjectOrderIsoIdType`,
  `PaperLib.CategoryTheory.exists_strongSubobject_nontrivial`,
  `PaperLib.CategoryTheory.exists_subobject_not_strongMono_arrow_nontrivial`: `Type u`
  specialization and nontrivial positive and negative witnesses on `MarkedSet`.
-/

public section

section StrongSubobjects

open CategoryTheory Category

namespace PaperLib.CategoryTheory

/- Universe variables `v`, `u`, `u'` denote the morphism universe `v` and object universe `u'` of
`B`, and the target universe `u` of `U : B ⥤ Type u`. -/
universe v u u'

variable {B : Type u'} [Category.{v} B]

/-- The type of *strong subobjects* of an object `B₀ : B`, defined as the subtype of subobjects
`S : Subobject B₀` whose underlying representative arrow `S.arrow` is a strong monomorphism
(`StrongMono S.arrow`). -/
abbrev StrongSubobject (B₀ : B) : Type (max u' v) :=
  { S : Subobject B₀ // StrongMono S.arrow }

namespace StrongSubobject

/-- For any strong monomorphism `m : A ⟶ B₀`, the canonical representative arrow
`(Subobject.mk m).arrow` is a strong monomorphism. -/
lemma strongMono_subobjectMk_arrow {A B₀ : B} (m : A ⟶ B₀) [StrongMono m] :
    StrongMono (Subobject.mk m).arrow := by
  rw [← Subobject.underlyingIso_hom_comp_eq_mk m]
  infer_instance

/-- Canonical strong subobject of `B₀` represented by a strong monomorphism `m : A ⟶ B₀`. -/
noncomputable def mkOfStrongMono {A B₀ : B} (m : A ⟶ B₀) [StrongMono m] : StrongSubobject B₀ :=
  ⟨Subobject.mk m, strongMono_subobjectMk_arrow m⟩

/-- Unfolding equation for `PaperLib.CategoryTheory.StrongSubobject.mkOfStrongMono`. -/
lemma mkOfStrongMono_def {A B₀ : B} (m : A ⟶ B₀) [StrongMono m] :
    mkOfStrongMono m = ⟨Subobject.mk m, strongMono_subobjectMk_arrow m⟩ := by
  rfl

/-- Underlying subobject of `PaperLib.CategoryTheory.StrongSubobject.mkOfStrongMono m`. -/
@[simp, grind =]
lemma val_mkOfStrongMono {A B₀ : B} (m : A ⟶ B₀) [StrongMono m] :
    (mkOfStrongMono m).val = Subobject.mk m := by
  rfl

end StrongSubobject

namespace TopologicalOver

variable (U : B ⥤ Type u)

/-- For any functor `U : B ⥤ Type u` and any monomorphism `m : A ⟶ B₀`, the underlying set image of
`(Subobject.mk m).arrow` under `U` coincides with `Set.range (U.map m)`. -/
@[simp, grind =]
lemma range_map_subobjectMk_arrow {A B₀ : B} (m : A ⟶ B₀) [Mono m] :
    Set.range (U.map (Subobject.mk m).arrow) = Set.range (U.map m) := by
  ext y
  simp only [Set.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨U.map (Subobject.underlyingIso m).hom x, ?_⟩
    have heq := ConcreteCategory.congr_hom
      (congrArg U.map (Subobject.underlyingIso_hom_comp_eq_mk m)) x
    rw [Functor.map_comp, types_comp_apply] at heq
    exact heq
  · rintro ⟨x, rfl⟩
    refine ⟨U.map (Subobject.underlyingIso m).inv x, ?_⟩
    have heq := ConcreteCategory.congr_hom (congrArg U.map (Subobject.underlyingIso_arrow m)) x
    rw [Functor.map_comp, types_comp_apply] at heq
    exact heq

/-- Map sending a strong subobject `S : StrongSubobject B₀` to the subset
`Set.range (U.map S.1.arrow) ⊆ U.obj B₀`. -/
noncomputable def strongSubobjectToSet (B₀ : B) (S : StrongSubobject B₀) : Set (U.obj B₀) :=
  Set.range (U.map S.val.arrow)

/-- Unfolding equation for `PaperLib.CategoryTheory.TopologicalOver.strongSubobjectToSet`. -/
lemma strongSubobjectToSet_def (B₀ : B) :
    strongSubobjectToSet U B₀ = fun S ↦ Set.range (U.map S.val.arrow) := by
  rfl

/-- Evaluating `strongSubobjectToSet U B₀` on `S : StrongSubobject B₀` gives the range
`Set.range (U.map S.1.arrow)`. -/
@[simp, grind =]
lemma strongSubobjectToSet_apply (B₀ : B) (S : StrongSubobject B₀) :
    strongSubobjectToSet U B₀ S = Set.range (U.map S.val.arrow) := by
  rfl

/-- Applying `strongSubobjectToSet U B₀` to `StrongSubobject.mkOfStrongMono m` recovers
`Set.range (U.map m)`. -/
lemma strongSubobjectToSet_mkOfStrongMono {A B₀ : B} (m : A ⟶ B₀) [StrongMono m] :
    strongSubobjectToSet U B₀ (StrongSubobject.mkOfStrongMono m) = Set.range (U.map m) := by
  rw [strongSubobjectToSet_apply, StrongSubobject.val_mkOfStrongMono, range_map_subobjectMk_arrow]

end TopologicalOver

end PaperLib.CategoryTheory

end StrongSubobjects

section StrongSubobjectIso

open CategoryTheory Category

namespace PaperLib.CategoryTheory.TopologicalOver

/- Universe variables `v`, `u`, `u'` denote the morphism universe `v` and object universe `u'` of
`B`, and the target universe `u` of `U : B ⥤ Type u`. -/
universe v u u'

variable {B : Type u'} [Category.{v} B] (U : B ⥤ Type u) [TopologicalOver U]

/-- Let `B` be topological over `Type u` via `U`. For any two strong subobjects
`S₁, S₂ : StrongSubobject B₀`, `S₁ ≤ S₂` holds if and only if
`strongSubobjectToSet U B₀ S₁ ⊆ strongSubobjectToSet U B₀ S₂`. -/
lemma strongSubobjectToSet_le_iff {B₀ : B} (S₁ S₂ : StrongSubobject B₀) :
    S₁ ≤ S₂ ↔ strongSubobjectToSet U B₀ S₁ ⊆ strongSubobjectToSet U B₀ S₂ := by
  constructor
  · intro hle
    rintro _ ⟨x, rfl⟩
    refine ⟨U.map (Subobject.ofLE S₁.val S₂.val hle) x, ?_⟩
    have h₁ := ConcreteCategory.congr_hom (congrArg U.map (Subobject.ofLE_arrow hle)) x
    rwa [Functor.map_comp, types_comp_apply] at h₁
  · intro hsub
    have hm₂ : IsInitialInjection U S₂.val.arrow :=
      (strongMono_iff_isInitialInjection U S₂.val.arrow).1 S₂.property
    obtain ⟨f, hf, -⟩ := hm₂.existsUnique_factor S₁.val.arrow hsub
    exact Subobject.le_of_comm f hf

/-- Let `B` be topological over `Type u` via `U`. Then `strongSubobjectToSet U B₀` is injective:
strong subobjects of `B₀` are uniquely determined by their underlying subsets in
`Set (U.obj B₀)`. -/
lemma strongSubobjectToSet_injective (B₀ : B) :
    Function.Injective (strongSubobjectToSet U B₀) := by
  intro S₁ S₂ h
  exact le_antisymm ((strongSubobjectToSet_le_iff U S₁ S₂).2 h.le)
    ((strongSubobjectToSet_le_iff U S₂ S₁).2 h.ge)

/-- Let `B` be topological over `Type u` via `U`. Then `strongSubobjectToSet U B₀` is surjective:
every subset `s : Set (U.obj B₀)` is the image of a strong subobject of `B₀`, obtained as the
initial lift of `Subtype.val : s → U.obj B₀`. -/
lemma strongSubobjectToSet_surjective (B₀ : B) :
    Function.Surjective (strongSubobjectToSet U B₀) := by
  intro s
  let src : Unit → s → U.obj B₀ := fun _ x ↦ x.val
  let A : B := initialLiftObj U (Y := fun _ : Unit ↦ B₀) src
  let e : U.obj A = s := initialLiftMapObj U (Y := fun _ : Unit ↦ B₀) src
  let m : A ⟶ B₀ := initialLiftHom U (Y := fun _ : Unit ↦ B₀) src ()
  have hInit := isInitialLift_initialLift U (Y := fun _ : Unit ↦ B₀) src
  have hm_init : IsInitialMorphism U m := (isInitialMorphism_iff U m).2 fun Z g ↦
    (hInit.exists_lift_iff g).trans ⟨fun h ↦ h (), fun h _ ↦ h⟩
  have hm_inj : Function.Injective (U.map m) := by
    intro x₁ x₂ hx
    have h₁ := hInit.map_apply () x₁
    have h₂ := hInit.map_apply () x₂
    dsimp [src, m] at h₁ h₂ hx
    have hval : (e ▸ x₁ : s) = (e ▸ x₂ : s) := Subtype.ext (h₁.symm.trans (hx.trans h₂))
    have hval' := congrArg (fun u : s ↦ (e.symm ▸ u : U.obj A)) hval
    simpa only [eqRec_eq_cast, cast_cast, cast_eq] using hval'
  have : StrongMono m :=
    IsInitialInjection.strongMono U ((isInitialInjection_iff U m).2 ⟨hm_init, hm_inj⟩)
  refine ⟨StrongSubobject.mkOfStrongMono m, ?_⟩
  rw [strongSubobjectToSet_mkOfStrongMono]
  ext y
  simp only [Set.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    have hm_apply := hInit.map_apply () x
    dsimp [src, m] at hm_apply
    rw [hm_apply]
    exact (e ▸ x : s).property
  · intro hy
    refine ⟨e.symm ▸ (⟨y, hy⟩ : s), ?_⟩
    have hm_apply := hInit.map_apply () (e.symm ▸ (⟨y, hy⟩ : s))
    dsimp [src, m] at hm_apply
    simpa only [eqRec_eq_cast, cast_cast, cast_eq] using hm_apply

/-- Order isomorphism `StrongSubobject B₀ ≃o Set (U.obj B₀)` between strong subobjects of `B₀` and
subsets of `U.obj B₀` in a category `B` topological over `Type u`. -/
noncomputable def strongSubobjectOrderIso (B₀ : B) :
    StrongSubobject B₀ ≃o Set (U.obj B₀) where
  toEquiv := Equiv.ofBijective (strongSubobjectToSet U B₀)
    ⟨strongSubobjectToSet_injective U B₀, strongSubobjectToSet_surjective U B₀⟩
  map_rel_iff' {S₁ S₂} := (strongSubobjectToSet_le_iff U S₁ S₂).symm

/-- Unfolding equation for `PaperLib.CategoryTheory.TopologicalOver.strongSubobjectOrderIso`. -/
lemma strongSubobjectOrderIso_def (B₀ : B) :
    strongSubobjectOrderIso U B₀ =
      { toEquiv := Equiv.ofBijective (strongSubobjectToSet U B₀)
          ⟨strongSubobjectToSet_injective U B₀, strongSubobjectToSet_surjective U B₀⟩
        map_rel_iff' := fun {S₁ S₂} ↦ (strongSubobjectToSet_le_iff U S₁ S₂).symm } := by
  rfl

/-- Evaluating `strongSubobjectOrderIso U B₀` on `S` yields `strongSubobjectToSet U B₀ S`. -/
@[simp, grind =]
lemma strongSubobjectOrderIso_apply (B₀ : B) (S : StrongSubobject B₀) :
    strongSubobjectOrderIso U B₀ S = strongSubobjectToSet U B₀ S := by
  rfl

/-- Applying `strongSubobjectToSet U B₀` to `(strongSubobjectOrderIso U B₀).symm s` recovers `s`. -/
lemma strongSubobjectToSet_strongSubobjectOrderIso_symm_apply (B₀ : B) (s : Set (U.obj B₀)) :
    strongSubobjectToSet U B₀ ((strongSubobjectOrderIso U B₀).symm s) = s :=
  (strongSubobjectOrderIso U B₀).apply_symm_apply s

/-- For every subset `s : Set (U.obj B₀)`, the underlying image of the representative arrow of
`(strongSubobjectOrderIso U B₀).symm s` equals `s`. -/
@[simp, grind =]
lemma range_map_strongSubobjectOrderIso_symm_apply (B₀ : B) (s : Set (U.obj B₀)) :
    Set.range (U.map ((strongSubobjectOrderIso U B₀).symm s).val.arrow) = s :=
  strongSubobjectToSet_strongSubobjectOrderIso_symm_apply U B₀ s

/-- Applying `(strongSubobjectOrderIso U B₀).symm` to `Set.range (U.map S.1.arrow)` recovers `S`. -/
@[simp, grind =]
lemma strongSubobjectOrderIso_symm_range_map_arrow (B₀ : B) (S : StrongSubobject B₀) :
    (strongSubobjectOrderIso U B₀).symm (Set.range (U.map S.val.arrow)) = S :=
  (strongSubobjectOrderIso U B₀).symm_apply_apply S

/-- Left-inverse identity for `strongSubobjectOrderIso` and `strongSubobjectToSet`. -/
lemma strongSubobjectOrderIso_symm_strongSubobjectToSet (B₀ : B) (S : StrongSubobject B₀) :
    (strongSubobjectOrderIso U B₀).symm (strongSubobjectToSet U B₀ S) = S :=
  (strongSubobjectOrderIso U B₀).symm_apply_apply S

/-- In a category `B` topological over `Type u` via `U`, whenever the underlying set `U.obj B₀` is
nonempty, `StrongSubobject B₀` is nontrivial. -/
lemma nontrivial_strongSubobject (B₀ : B) [Nonempty (U.obj B₀)] :
    Nontrivial (StrongSubobject B₀) :=
  (strongSubobjectOrderIso U B₀).symm.injective.nontrivial

end PaperLib.CategoryTheory.TopologicalOver

end StrongSubobjectIso

section StrongSubobjectSmall

open CategoryTheory

namespace PaperLib.CategoryTheory.TopologicalOver

/- Universe variables `v`, `u`, `u'` denote the morphism universe `v` and object universe `u'` of
`B`, and the target universe `u` of `U : B ⥤ Type u`. -/
universe v u u'

variable {B : Type u'} [Category.{v} B]

/-- In a category `B` topological over `Type u` via `U`, the type `StrongSubobject B₀` of strong
subobjects of any object `B₀ : B` is `u`-small (`Small.{u} (StrongSubobject B₀)`). -/
lemma small_strongSubobject (U : B ⥤ Type u) [TopologicalOver U] (B₀ : B) :
    Small.{u} (StrongSubobject B₀) :=
  small_of_injective (strongSubobjectToSet_injective U B₀)

end PaperLib.CategoryTheory.TopologicalOver

end StrongSubobjectSmall

section StrongSubobjectWitnesses

open CategoryTheory Category

namespace PaperLib.CategoryTheory

/- Universe `u` denotes the object universe of `Type u`. -/
universe u

/-- Order isomorphism `StrongSubobject X ≃o Set X` for a set `X : Type u` via `𝟭 (Type u)`. -/
noncomputable def strongSubobjectOrderIsoIdType (X : Type u) : StrongSubobject X ≃o Set X :=
  TopologicalOver.strongSubobjectOrderIso (𝟭 (Type u)) X

/-- Unfolding equation for `PaperLib.CategoryTheory.strongSubobjectOrderIsoIdType`. -/
lemma strongSubobjectOrderIsoIdType_def (X : Type u) :
    strongSubobjectOrderIsoIdType X = TopologicalOver.strongSubobjectOrderIso (𝟭 (Type u)) X := by
  rfl

/-- Evaluating `strongSubobjectOrderIsoIdType X` on `S` yields `Set.range S.1.arrow`. -/
@[simp, grind =]
lemma strongSubobjectOrderIsoIdType_apply (X : Type u) (S : StrongSubobject X) :
    strongSubobjectOrderIsoIdType X S = Set.range S.val.arrow := by
  rfl

/-- Positive non-vacuity witness for `StrongSubobject` in `MarkedSet` over `ℕ` with nontrivial
fibers and nontrivial strong subobject lattice. -/
lemma exists_strongSubobject_nontrivial :
    ∃ (B : Type 1) (_ : LargeCategory B) (U : B ⥤ Type) (_ : TopologicalOver U)
      (_ : Nontrivial { A : B // U.obj A = ℕ }) (B₀ : B) (_ : Nontrivial (U.obj B₀)),
      Nontrivial (StrongSubobject B₀) := by
  let B₀ : MarkedSet.{0} := ⟨ℕ, fun n ↦ decide (n % 2 = 0)⟩
  have hnt : Nontrivial (MarkedSet.forgetFunctor.obj B₀) := ⟨⟨(0 : ℕ), (1 : ℕ), Nat.zero_ne_one⟩⟩
  have : Nonempty (MarkedSet.forgetFunctor.obj B₀) := ⟨(0 : ℕ)⟩
  exact ⟨MarkedSet.{0}, inferInstance, MarkedSet.forgetFunctor, inferInstance,
    MarkedSet.nontrivial_fiber ℕ, B₀, hnt,
    TopologicalOver.nontrivial_strongSubobject MarkedSet.forgetFunctor B₀⟩

/-- Negative non-tautology witness showing that in a category topological over `Type`, a
categorical subobject `S : Subobject B₀` over a nontrivial carrier need not satisfy
`StrongMono S.arrow`. -/
lemma exists_subobject_not_strongMono_arrow_nontrivial :
    ∃ (B : Type 1) (_ : LargeCategory B) (U : B ⥤ Type) (_ : TopologicalOver U)
      (B₀ : B) (_ : Nontrivial (U.obj B₀)) (S : Subobject B₀), ¬ StrongMono S.arrow := by
  let A : MarkedSet.{0} := ⟨ℕ, fun _ ↦ false⟩
  let B₀ : MarkedSet.{0} := ⟨ℕ, fun _ ↦ true⟩
  let m : A ⟶ B₀ := ⟨id, fun _ ↦ Bool.false_le true⟩
  have hnt : Nontrivial (MarkedSet.forgetFunctor.obj B₀) := ⟨⟨(0 : ℕ), (1 : ℕ), Nat.zero_ne_one⟩⟩
  have : Mono m :=
    (TopologicalOver.mono_iff_injective_map MarkedSet.forgetFunctor m).2 Function.injective_id
  refine ⟨MarkedSet.{0}, inferInstance, MarkedSet.forgetFunctor, inferInstance,
    B₀, hnt, Subobject.mk m, fun hstrong ↦ ?_⟩
  have hm_strong : StrongMono m := by
    have : StrongMono ((Subobject.underlyingIso m).inv ≫ (Subobject.mk m).arrow) := inferInstance
    rwa [Subobject.underlyingIso_arrow m] at this
  have hm_init : IsInitialMorphism MarkedSet.forgetFunctor m :=
    ((isInitialInjection_iff MarkedSet.forgetFunctor m).1
      ((TopologicalOver.strongMono_iff_isInitialInjection MarkedSet.forgetFunctor m).1 hm_strong)).1
  obtain ⟨g₀, -⟩ := ((isInitialMorphism_iff MarkedSet.forgetFunctor m).1 hm_init (Z := B₀) id).2
    ⟨𝟙 B₀, fun _ ↦ rfl⟩
  have hle : true ≤ false := g₀.property (0 : ℕ)
  exact absurd hle (by decide)

end PaperLib.CategoryTheory

end StrongSubobjectWitnesses
