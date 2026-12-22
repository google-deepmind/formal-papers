module

public import PaperLib.CategoryTheory.MorphismProperty.UniqueLifting

import Mathlib.CategoryTheory.MorphismProperty.RetractArgument

/-!
# Strong Epimorphism and Strong Monomorphism Properties

This module bridges categorical strong epimorphisms (`CategoryTheory.StrongEpi`) and strong
monomorphisms (`CategoryTheory.StrongMono`) with unique diagonal lifting
(`CategoryTheory.HasUniqueLiftingProperty`) and packages them as canonical morphism properties
`CategoryTheory.MorphismProperty.strongEpimorphisms` and
`CategoryTheory.MorphismProperty.strongMonomorphisms`.

## Main declarations
- `HasUniqueLiftingProperty.of_strongEpi_of_mono`,
  `HasUniqueLiftingProperty.of_epi_of_strongMono`, `CategoryTheory.strongEpi_iff_epi_and_llp`,
  `CategoryTheory.strongEpi_iff_epi_and_ullp`, `CategoryTheory.strongMono_iff_mono_and_rlp`,
  `CategoryTheory.strongMono_iff_mono_and_urlp`: unique diagonal lifting for strong epimorphisms
  against monomorphisms and for epimorphisms against strong monomorphisms, together with exact
  lifting-class characterizations.
- `StrongEpi.op`, `StrongMono.op`, `StrongEpi.unop`, `StrongMono.unop`,
  `CategoryTheory.strongEpi_op_iff`, `CategoryTheory.strongMono_op_iff`,
  `CategoryTheory.strongEpi_unop_iff`, `CategoryTheory.strongMono_unop_iff`,
  `CategoryTheory.RetractArrow.strongEpi`, `CategoryTheory.RetractArrow.strongMono`,
  `CategoryTheory.IsPushout.strongEpi`, `CategoryTheory.IsPullback.strongMono`: opposite-category
  duality between strong epimorphisms and strong monomorphisms and closure under arrow retracts,
  pushouts, and pullbacks.
- `MorphismProperty.strongEpimorphisms`, `MorphismProperty.strongMonomorphisms`,
  `MorphismProperty.ullp_monomorphisms`, `MorphismProperty.urlp_epimorphisms`,
  `MorphismProperty.strongEpimorphisms_eq_inf_ullp`,
  `MorphismProperty.strongMonomorphisms_eq_inf_urlp`,
  `MorphismProperty.strongEpimorphisms_inf_monomorphisms`,
  `MorphismProperty.epimorphisms_inf_strongMonomorphisms`,
  `MorphismProperty.strongEpimorphisms_op`, `MorphismProperty.strongMonomorphisms_op`: morphism
  properties of strong epimorphisms and strong monomorphisms, intersection and opposite-duality
  identities, and multiplicative, retract, cancellation, and (co)limit stability instances.
- `MorphismProperty.mapFactorizationDataStrongEpiMonoEquiv`,
  `MorphismProperty.instHasFactorizationStrongEpimorphismsMonomorphisms`,
  `MorphismProperty.hasStrongEpiMonoFactorisations_iff_hasFactorization`,
  `MorphismProperty.instHasFactorizationEpimorphismsMonomorphismsOfStrongEpiCategory`,
  `MorphismProperty.strongEpimorphisms_eq_ullp_monomorphisms_of_hasFactorization`,
  `MorphismProperty.monomorphisms_eq_urlp_strongEpimorphisms_of_hasFactorization`: bridge between
  `Limits.HasStrongEpiMonoFactorisations` and `MorphismProperty.HasFactorization`, together with
  Galois saturation under factorizability.

## References

* Wieslaw Kubiś, *Universal monoid actions: the power of freedom*, arXiv:2307.15937 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

universe w v v' u u'

namespace CategoryTheory

open Category Limits

section StrongEpiMono

variable {C : Type*} [Category* C]

namespace HasUniqueLiftingProperty

/-- Every strong epimorphism has the unique left lifting property against every monomorphism. -/
instance (priority := 100) of_strongEpi_of_mono {A B X Y : C}
    (e : A ⟶ B) (m : X ⟶ Y) [StrongEpi e] [Mono m] :
    HasUniqueLiftingProperty e m :=
  of_mono e m

/-- Every epimorphism has the unique left lifting property against every strong monomorphism. -/
instance (priority := 100) of_epi_of_strongMono {A B X Y : C}
    (e : A ⟶ B) (m : X ⟶ Y) [Epi e] [StrongMono m] :
    HasUniqueLiftingProperty e m :=
  of_epi e m

end HasUniqueLiftingProperty

/-- A morphism is a strong epimorphism if and only if it is an epimorphism and has the left
lifting property with respect to all monomorphisms. -/
theorem strongEpi_iff_epi_and_llp {A B : C} (f : A ⟶ B) :
    StrongEpi f ↔ Epi f ∧ (MorphismProperty.monomorphisms C).llp f :=
  ⟨fun hf ↦ ⟨hf.epi, fun _ _ z hz ↦ @StrongEpi.llp _ _ _ _ _ hf _ _ z hz⟩,
    fun ⟨hepi, hllp⟩ ↦ { epi := hepi, llp := fun _ _ z hz ↦ hllp z hz }⟩

/-- A morphism is a strong epimorphism if and only if it is an epimorphism and has the unique left
lifting property with respect to all monomorphisms. -/
theorem strongEpi_iff_epi_and_ullp {A B : C} (f : A ⟶ B) :
    StrongEpi f ↔ Epi f ∧ (MorphismProperty.monomorphisms C).ullp f := by
  rw [MorphismProperty.ullp_eq_llp_of_le_monomorphisms le_rfl]
  exact strongEpi_iff_epi_and_llp f

/-- A morphism is a strong monomorphism if and only if it is a monomorphism and has the right
lifting property with respect to all epimorphisms. -/
theorem strongMono_iff_mono_and_rlp {X Y : C} (f : X ⟶ Y) :
    StrongMono f ↔ Mono f ∧ (MorphismProperty.epimorphisms C).rlp f :=
  ⟨fun hf ↦ ⟨hf.mono, fun _ _ z hz ↦ @StrongMono.rlp _ _ _ _ _ hf _ _ z hz⟩,
    fun ⟨hmono, hrlp⟩ ↦ { mono := hmono, rlp := fun _ _ z hz ↦ hrlp z hz }⟩

/-- A morphism is a strong monomorphism if and only if it is a monomorphism and has the unique
right lifting property with respect to all epimorphisms. -/
theorem strongMono_iff_mono_and_urlp {X Y : C} (f : X ⟶ Y) :
    StrongMono f ↔ Mono f ∧ (MorphismProperty.epimorphisms C).urlp f := by
  rw [MorphismProperty.urlp_eq_rlp_of_le_epimorphisms le_rfl]
  exact strongMono_iff_mono_and_rlp f

/-- The opposite of a strong epimorphism in `C` is a strong monomorphism in `Cᵒᵖ`. -/
theorem StrongEpi.op {A B : C} {f : A ⟶ B} (hf : StrongEpi f) : StrongMono f.op := by
  have := hf
  exact
    { mono := inferInstance
      rlp := fun _ _ z _ ↦
        (HasUniqueLiftingProperty.of_strongEpi_of_mono f z.unop).op.toHasLiftingProperty }

/-- The opposite of a strong monomorphism in `C` is a strong epimorphism in `Cᵒᵖ`. -/
theorem StrongMono.op {A B : C} {f : A ⟶ B} (hf : StrongMono f) : StrongEpi f.op := by
  have := hf
  exact
    { epi := inferInstance
      llp := fun _ _ z _ ↦
        (HasUniqueLiftingProperty.of_epi_of_strongMono z.unop f).op.toHasLiftingProperty }

/-- Un-oppositing a strong epimorphism in `Cᵒᵖ` yields a strong monomorphism in `C`. -/
theorem StrongEpi.unop {A B : Cᵒᵖ} {f : A ⟶ B} (hf : StrongEpi f) : StrongMono f.unop := by
  have := hf
  exact
    { mono := inferInstance
      rlp := fun _ _ z _ ↦
        (HasUniqueLiftingProperty.of_strongEpi_of_mono f z.op).unop.toHasLiftingProperty }

/-- Un-oppositing a strong monomorphism in `Cᵒᵖ` yields a strong epimorphism in `C`. -/
theorem StrongMono.unop {A B : Cᵒᵖ} {f : A ⟶ B} (hf : StrongMono f) : StrongEpi f.unop := by
  have := hf
  exact
    { epi := inferInstance
      llp := fun _ _ z _ ↦
        (HasUniqueLiftingProperty.of_epi_of_strongMono z.op f).unop.toHasLiftingProperty }

/-- Typeclass instance transferring `StrongEpi f` to `StrongMono f.op`. -/
instance instStrongMonoOp {A B : C} (f : A ⟶ B) [hf : StrongEpi f] : StrongMono f.op :=
  hf.op

/-- Typeclass instance transferring `StrongMono f` to `StrongEpi f.op`. -/
instance instStrongEpiOp {A B : C} (f : A ⟶ B) [hf : StrongMono f] : StrongEpi f.op :=
  hf.op

/-- Typeclass instance transferring `StrongEpi f` in `Cᵒᵖ` to `StrongMono f.unop` in `C`. -/
instance instStrongMonoUnop {A B : Cᵒᵖ} (f : A ⟶ B) [hf : StrongEpi f] : StrongMono f.unop :=
  hf.unop

/-- Typeclass instance transferring `StrongMono f` in `Cᵒᵖ` to `StrongEpi f.unop` in `C`. -/
instance instStrongEpiUnop {A B : Cᵒᵖ} (f : A ⟶ B) [hf : StrongMono f] : StrongEpi f.unop :=
  hf.unop

/-- `f.op` is a strong epimorphism in `Cᵒᵖ` if and only if `f` is a strong monomorphism in `C`. -/
@[simp, grind =]
theorem strongEpi_op_iff {A B : C} (f : A ⟶ B) : StrongEpi f.op ↔ StrongMono f :=
  ⟨StrongEpi.unop, StrongMono.op⟩

/-- `f.op` is a strong monomorphism in `Cᵒᵖ` if and only if `f` is a strong epimorphism in `C`. -/
@[simp, grind =]
theorem strongMono_op_iff {A B : C} (f : A ⟶ B) : StrongMono f.op ↔ StrongEpi f :=
  ⟨StrongMono.unop, StrongEpi.op⟩

/-- `f.unop` is a strong epimorphism in `C` if and only if `f` is a strong monomorphism in `Cᵒᵖ`. -/
@[simp, grind =]
theorem strongEpi_unop_iff {A B : Cᵒᵖ} (f : A ⟶ B) : StrongEpi f.unop ↔ StrongMono f :=
  ⟨StrongEpi.op, StrongMono.unop⟩

/-- `f.unop` is a strong monomorphism in `C` if and only if `f` is a strong epimorphism in `Cᵒᵖ`. -/
@[simp, grind =]
theorem strongMono_unop_iff {A B : Cᵒᵖ} (f : A ⟶ B) : StrongMono f.unop ↔ StrongEpi f :=
  ⟨StrongMono.op, StrongEpi.unop⟩

/-- If every epimorphism in `C` is strong, then every monomorphism in `Cᵒᵖ` is strong. -/
instance instStrongMonoCategoryOp [StrongEpiCategory C] : StrongMonoCategory Cᵒᵖ where
  strongMono_of_mono f _ := (strongEpi_of_epi f.unop).op

/-- If every monomorphism in `C` is strong, then every epimorphism in `Cᵒᵖ` is strong. -/
instance instStrongEpiCategoryOp [StrongMonoCategory C] : StrongEpiCategory Cᵒᵖ where
  strongEpi_of_epi f _ := (strongMono_of_mono f.unop).op

/-- `Cᵒᵖ` is a strong epimorphism category if and only if `C` is a strong monomorphism category. -/
@[simp, grind =]
theorem strongEpiCategory_op_iff : StrongEpiCategory Cᵒᵖ ↔ StrongMonoCategory C :=
  ⟨fun _ ↦ ⟨fun f _ ↦ (strongEpi_of_epi f.op).unop⟩, fun _ ↦ inferInstance⟩

/-- `Cᵒᵖ` is a strong monomorphism category if and only if `C` is a strong epimorphism category. -/
@[simp, grind =]
theorem strongMonoCategory_op_iff : StrongMonoCategory Cᵒᵖ ↔ StrongEpiCategory C :=
  ⟨fun _ ↦ ⟨fun f _ ↦ (strongMono_of_mono f.op).unop⟩, fun _ ↦ inferInstance⟩

/-- Strong epimorphisms are closed under retracts in the arrow category. -/
theorem RetractArrow.strongEpi {A B C' D' : C} {f : A ⟶ B} {g : C' ⟶ D'}
    (h : RetractArrow f g) [hg : StrongEpi g] : StrongEpi f := by
  obtain ⟨hepi, hullp⟩ := (strongEpi_iff_epi_and_ullp g).mp hg
  exact (strongEpi_iff_epi_and_ullp f).mpr
    ⟨(MorphismProperty.epimorphisms C).of_retract h hepi,
      (MorphismProperty.monomorphisms C).ullp.of_retract h hullp⟩

/-- Strong monomorphisms are closed under retracts in the arrow category. -/
theorem RetractArrow.strongMono {A B C' D' : C} {f : A ⟶ B} {g : C' ⟶ D'}
    (h : RetractArrow f g) [hg : StrongMono g] : StrongMono f := by
  obtain ⟨hmono, hurlp⟩ := (strongMono_iff_mono_and_urlp g).mp hg
  exact (strongMono_iff_mono_and_urlp f).mpr
    ⟨(MorphismProperty.monomorphisms C).of_retract h hmono,
      (MorphismProperty.epimorphisms C).urlp.of_retract h hurlp⟩

/-- Strong epimorphisms are stable under cobase change along pushout squares. -/
theorem IsPushout.strongEpi {X Y Z W : C} {s : X ⟶ Z} {f : X ⟶ Y} {g : Z ⟶ W} {t : Y ⟶ W}
    (h : IsPushout s f g t) [hf : StrongEpi f] : StrongEpi g := by
  obtain ⟨hepi, hullp⟩ := (strongEpi_iff_epi_and_ullp f).mp hf
  exact (strongEpi_iff_epi_and_ullp g).mpr
    ⟨(MorphismProperty.epimorphisms C).of_isPushout h hepi,
      (MorphismProperty.monomorphisms C).ullp.of_isPushout h hullp⟩

/-- Strong monomorphisms are stable under base change along pullback squares. -/
theorem IsPullback.strongMono {X Y Z W : C} {s : X ⟶ Z} {f : X ⟶ Y} {g : Z ⟶ W} {t : Y ⟶ W}
    (h : IsPullback s f g t) [hg : StrongMono g] : StrongMono f := by
  obtain ⟨hmono, hurlp⟩ := (strongMono_iff_mono_and_urlp g).mp hg
  exact (strongMono_iff_mono_and_urlp f).mpr
    ⟨(MorphismProperty.monomorphisms C).of_isPullback h hmono,
      (MorphismProperty.epimorphisms C).urlp.of_isPullback h hurlp⟩

end StrongEpiMono

namespace MorphismProperty

section Definitions

/-- The `MorphismProperty C` satisfied by strong epimorphisms in `C`. -/
def strongEpimorphisms (C : Type*) [Category* C] : MorphismProperty C :=
  fun _ _ f ↦ StrongEpi f

/-- The `MorphismProperty C` satisfied by strong monomorphisms in `C`. -/
def strongMonomorphisms (C : Type*) [Category* C] : MorphismProperty C :=
  fun _ _ f ↦ StrongMono f

/-- Definitional unfolding of `MorphismProperty.strongEpimorphisms`. -/
lemma strongEpimorphisms_def (C : Type*) [Category* C] :
    strongEpimorphisms C = fun _ _ f ↦ StrongEpi f := rfl

/-- Definitional unfolding of `MorphismProperty.strongMonomorphisms`. -/
lemma strongMonomorphisms_def (C : Type*) [Category* C] :
    strongMonomorphisms C = fun _ _ f ↦ StrongMono f := rfl

end Definitions

section BasicAPI

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- Membership in `strongEpimorphisms C` is equivalent to `StrongEpi`. -/
@[simp, grind =]
theorem strongEpimorphisms.iff {X Y : C} (f : X ⟶ Y) :
    strongEpimorphisms C f ↔ StrongEpi f := Iff.rfl

/-- Membership in `strongMonomorphisms C` is equivalent to `StrongMono`. -/
@[simp, grind =]
theorem strongMonomorphisms.iff {X Y : C} (f : X ⟶ Y) :
    strongMonomorphisms C f ↔ StrongMono f := Iff.rfl

/-- Typeclass inference helper for membership in `strongEpimorphisms C`. -/
theorem strongEpimorphisms.infer_property {X Y : C} (f : X ⟶ Y) [hf : StrongEpi f] :
    strongEpimorphisms C f := hf

/-- Typeclass inference helper for membership in `strongMonomorphisms C`. -/
theorem strongMonomorphisms.infer_property {X Y : C} (f : X ⟶ Y) [hf : StrongMono f] :
    strongMonomorphisms C f := hf

/-- Unique left lifting against monomorphisms coincides with ordinary left lifting against
monomorphisms. -/
@[simp, grind =]
theorem ullp_monomorphisms : (monomorphisms C).ullp = (monomorphisms C).llp :=
  ullp_eq_llp_of_le_monomorphisms le_rfl

/-- Unique right lifting against epimorphisms coincides with ordinary right lifting against
epimorphisms. -/
@[simp, grind =]
theorem urlp_epimorphisms : (epimorphisms C).urlp = (epimorphisms C).rlp :=
  urlp_eq_rlp_of_le_epimorphisms le_rfl

/-- The class of strong epimorphisms is the intersection of `epimorphisms C` with
`(monomorphisms C).llp`. -/
theorem strongEpimorphisms_eq_inf_llp :
    strongEpimorphisms C = epimorphisms C ⊓ (monomorphisms C).llp := by
  ext _ _ f
  exact strongEpi_iff_epi_and_llp f

/-- The class of strong epimorphisms is the intersection of `epimorphisms C` with
`(monomorphisms C).ullp`. -/
theorem strongEpimorphisms_eq_inf_ullp :
    strongEpimorphisms C = epimorphisms C ⊓ (monomorphisms C).ullp := by
  rw [ullp_monomorphisms, strongEpimorphisms_eq_inf_llp]

/-- The class of strong monomorphisms is the intersection of `monomorphisms C` with
`(epimorphisms C).rlp`. -/
theorem strongMonomorphisms_eq_inf_rlp :
    strongMonomorphisms C = monomorphisms C ⊓ (epimorphisms C).rlp := by
  ext _ _ f
  exact strongMono_iff_mono_and_rlp f

/-- The class of strong monomorphisms is the intersection of `monomorphisms C` with
`(epimorphisms C).urlp`. -/
theorem strongMonomorphisms_eq_inf_urlp :
    strongMonomorphisms C = monomorphisms C ⊓ (epimorphisms C).urlp := by
  rw [urlp_epimorphisms, strongMonomorphisms_eq_inf_rlp]

/-- Every strong epimorphism is an epimorphism. -/
theorem strongEpimorphisms_le_epimorphisms : strongEpimorphisms C ≤ epimorphisms C := by
  rw [strongEpimorphisms_eq_inf_ullp]
  exact inf_le_left

/-- Every strong epimorphism lies in `(monomorphisms C).ullp`. -/
theorem strongEpimorphisms_le_ullp_monomorphisms :
    strongEpimorphisms C ≤ (monomorphisms C).ullp := by
  rw [strongEpimorphisms_eq_inf_ullp]
  exact inf_le_right

/-- Every strong epimorphism lies in `(monomorphisms C).llp`. -/
theorem strongEpimorphisms_le_llp_monomorphisms :
    strongEpimorphisms C ≤ (monomorphisms C).llp := by
  rw [← ullp_monomorphisms]
  exact strongEpimorphisms_le_ullp_monomorphisms

/-- Every monomorphism has the unique right lifting property against all strong epimorphisms. -/
theorem monomorphisms_le_urlp_strongEpimorphisms :
    monomorphisms C ≤ (strongEpimorphisms C).urlp :=
  le_ullp_iff_le_urlp.mp strongEpimorphisms_le_ullp_monomorphisms

/-- Every strong monomorphism is a monomorphism. -/
theorem strongMonomorphisms_le_monomorphisms : strongMonomorphisms C ≤ monomorphisms C := by
  rw [strongMonomorphisms_eq_inf_urlp]
  exact inf_le_left

/-- Every strong monomorphism lies in `(epimorphisms C).urlp`. -/
theorem strongMonomorphisms_le_urlp_epimorphisms :
    strongMonomorphisms C ≤ (epimorphisms C).urlp := by
  rw [strongMonomorphisms_eq_inf_urlp]
  exact inf_le_right

/-- Every strong monomorphism lies in `(epimorphisms C).rlp`. -/
theorem strongMonomorphisms_le_rlp_epimorphisms :
    strongMonomorphisms C ≤ (epimorphisms C).rlp := by
  rw [← urlp_epimorphisms]
  exact strongMonomorphisms_le_urlp_epimorphisms

/-- Every epimorphism has the unique left lifting property against all strong monomorphisms. -/
theorem epimorphisms_le_ullp_strongMonomorphisms :
    epimorphisms C ≤ (strongMonomorphisms C).ullp :=
  le_ullp_iff_le_urlp.mpr strongMonomorphisms_le_urlp_epimorphisms

/-- Every isomorphism is a strong epimorphism. -/
theorem isomorphisms_le_strongEpimorphisms : isomorphisms C ≤ strongEpimorphisms C :=
  fun _ _ f (_ : IsIso f) ↦ strongEpimorphisms.infer_property f

/-- Every isomorphism is a strong monomorphism. -/
theorem isomorphisms_le_strongMonomorphisms : isomorphisms C ≤ strongMonomorphisms C :=
  fun _ _ f (_ : IsIso f) ↦ strongMonomorphisms.infer_property f

/-- A morphism is both a strong epimorphism and a monomorphism if and only if it is an
isomorphism. -/
@[simp, grind =]
theorem strongEpimorphisms_inf_monomorphisms :
    strongEpimorphisms C ⊓ monomorphisms C = isomorphisms C :=
  le_antisymm
    (fun _ _ f ⟨(_ : StrongEpi f), (_ : Mono f)⟩ ↦ isIso_of_mono_of_strongEpi f)
    (le_inf isomorphisms_le_strongEpimorphisms
      (isomorphisms_le_of_containsIdentities (monomorphisms C)))

/-- Commuted form of `strongEpimorphisms_inf_monomorphisms`. -/
@[simp, grind =]
theorem monomorphisms_inf_strongEpimorphisms :
    monomorphisms C ⊓ strongEpimorphisms C = isomorphisms C := by
  rw [inf_comm, strongEpimorphisms_inf_monomorphisms]

/-- A morphism is both an epimorphism and a strong monomorphism if and only if it is an
isomorphism. -/
@[simp, grind =]
theorem epimorphisms_inf_strongMonomorphisms :
    epimorphisms C ⊓ strongMonomorphisms C = isomorphisms C :=
  le_antisymm
    (fun _ _ f ⟨(_ : Epi f), (_ : StrongMono f)⟩ ↦ isIso_of_epi_of_strongMono f)
    (le_inf (isomorphisms_le_of_containsIdentities (epimorphisms C))
      isomorphisms_le_strongMonomorphisms)

/-- Commuted form of `epimorphisms_inf_strongMonomorphisms`. -/
@[simp, grind =]
theorem strongMonomorphisms_inf_epimorphisms :
    strongMonomorphisms C ⊓ epimorphisms C = isomorphisms C := by
  rw [inf_comm, epimorphisms_inf_strongMonomorphisms]

/-- A morphism is both a strong epimorphism and a strong monomorphism if and only if it is an
isomorphism. -/
@[simp, grind =]
theorem strongEpimorphisms_inf_strongMonomorphisms :
    strongEpimorphisms C ⊓ strongMonomorphisms C = isomorphisms C :=
  le_antisymm
    (inf_le_inf_left (strongEpimorphisms C) strongMonomorphisms_le_monomorphisms |>.trans
      strongEpimorphisms_inf_monomorphisms.le)
    (le_inf isomorphisms_le_strongEpimorphisms isomorphisms_le_strongMonomorphisms)

/-- `C` is a `StrongEpiCategory` if and only if every epimorphism lies in `strongEpimorphisms C`. -/
theorem strongEpiCategory_iff_epimorphisms_le_strongEpimorphisms :
    StrongEpiCategory C ↔ epimorphisms C ≤ strongEpimorphisms C :=
  ⟨fun _ _ _ f (_ : Epi f) ↦ strongEpi_of_epi f, fun h ↦ ⟨fun f (hf : Epi f) ↦ h f hf⟩⟩

/-- `C` is a `StrongEpiCategory` if and only if `strongEpimorphisms C = epimorphisms C`. -/
theorem strongEpiCategory_iff_strongEpimorphisms_eq_epimorphisms :
    StrongEpiCategory C ↔ strongEpimorphisms C = epimorphisms C :=
  strongEpiCategory_iff_epimorphisms_le_strongEpimorphisms.trans
    ⟨le_antisymm strongEpimorphisms_le_epimorphisms, fun h ↦ h.ge⟩

/-- `C` is a `StrongEpiCategory` if and only if every epimorphism has the unique left lifting
property against all monomorphisms. -/
theorem strongEpiCategory_iff_epimorphisms_le_ullp_monomorphisms :
    StrongEpiCategory C ↔ epimorphisms C ≤ (monomorphisms C).ullp := by
  rw [strongEpiCategory_iff_epimorphisms_le_strongEpimorphisms, strongEpimorphisms_eq_inf_ullp,
    le_inf_iff, and_iff_right le_rfl]

/-- `C` is a `StrongMonoCategory` if and only if every monomorphism lies in
`strongMonomorphisms C`. -/
theorem strongMonoCategory_iff_monomorphisms_le_strongMonomorphisms :
    StrongMonoCategory C ↔ monomorphisms C ≤ strongMonomorphisms C :=
  ⟨fun _ _ _ f (_ : Mono f) ↦ strongMono_of_mono f, fun h ↦ ⟨fun f (hf : Mono f) ↦ h f hf⟩⟩

/-- `C` is a `StrongMonoCategory` if and only if `strongMonomorphisms C = monomorphisms C`. -/
theorem strongMonoCategory_iff_strongMonomorphisms_eq_monomorphisms :
    StrongMonoCategory C ↔ strongMonomorphisms C = monomorphisms C :=
  strongMonoCategory_iff_monomorphisms_le_strongMonomorphisms.trans
    ⟨le_antisymm strongMonomorphisms_le_monomorphisms, fun h ↦ h.ge⟩

/-- `C` is a `StrongMonoCategory` if and only if every monomorphism has the unique right lifting
property against all epimorphisms. -/
theorem strongMonoCategory_iff_monomorphisms_le_urlp_epimorphisms :
    StrongMonoCategory C ↔ monomorphisms C ≤ (epimorphisms C).urlp := by
  rw [strongMonoCategory_iff_monomorphisms_le_strongMonomorphisms, strongMonomorphisms_eq_inf_urlp,
    le_inf_iff, and_iff_right le_rfl]

/-- In a `StrongEpiCategory`, strong epimorphisms coincide with epimorphisms. -/
@[simp, grind =]
theorem strongEpimorphisms_eq_epimorphisms [StrongEpiCategory C] :
    strongEpimorphisms C = epimorphisms C :=
  strongEpiCategory_iff_strongEpimorphisms_eq_epimorphisms.mp inferInstance

/-- In a `StrongMonoCategory`, strong monomorphisms coincide with monomorphisms. -/
@[simp, grind =]
theorem strongMonomorphisms_eq_monomorphisms [StrongMonoCategory C] :
    strongMonomorphisms C = monomorphisms C :=
  strongMonoCategory_iff_strongMonomorphisms_eq_monomorphisms.mp inferInstance

/-- The opposite of the class of epimorphisms in `C` is the class of monomorphisms in `Cᵒᵖ`. -/
@[simp, grind =]
theorem epimorphisms_op : (epimorphisms C).op = monomorphisms Cᵒᵖ := by
  ext _ _ f
  exact unop_epi_iff f

/-- The opposite of the class of monomorphisms in `C` is the class of epimorphisms in `Cᵒᵖ`. -/
@[simp, grind =]
theorem monomorphisms_op : (monomorphisms C).op = epimorphisms Cᵒᵖ := by
  ext _ _ f
  exact unop_mono_iff f

/-- Un-oppositing the class of epimorphisms in `Cᵒᵖ` yields the class of monomorphisms in `C`. -/
@[simp, grind =]
theorem epimorphisms_unop : (epimorphisms Cᵒᵖ).unop = monomorphisms C := by
  ext _ _ f
  exact op_epi_iff f

/-- Un-oppositing the class of monomorphisms in `Cᵒᵖ` yields the class of epimorphisms in `C`. -/
@[simp, grind =]
theorem monomorphisms_unop : (monomorphisms Cᵒᵖ).unop = epimorphisms C := by
  ext _ _ f
  exact op_mono_iff f

/-- The opposite of `strongEpimorphisms C` is `strongMonomorphisms Cᵒᵖ`. -/
@[simp, grind =]
theorem strongEpimorphisms_op : (strongEpimorphisms C).op = strongMonomorphisms Cᵒᵖ := by
  ext _ _ f
  exact strongEpi_unop_iff f

/-- The opposite of `strongMonomorphisms C` is `strongEpimorphisms Cᵒᵖ`. -/
@[simp, grind =]
theorem strongMonomorphisms_op : (strongMonomorphisms C).op = strongEpimorphisms Cᵒᵖ := by
  ext _ _ f
  exact strongMono_unop_iff f

/-- Un-oppositing `strongEpimorphisms Cᵒᵖ` yields `strongMonomorphisms C`. -/
@[simp, grind =]
theorem strongEpimorphisms_unop : (strongEpimorphisms Cᵒᵖ).unop = strongMonomorphisms C := by
  ext _ _ f
  exact strongEpi_op_iff f

/-- Un-oppositing `strongMonomorphisms Cᵒᵖ` yields `strongEpimorphisms C`. -/
@[simp, grind =]
theorem strongMonomorphisms_unop : (strongMonomorphisms Cᵒᵖ).unop = strongEpimorphisms C := by
  ext _ _ f
  exact strongMono_op_iff f

/-- `strongEpimorphisms C` contains all identities and is closed under composition. -/
instance instIsMultiplicativeStrongEpimorphisms : (strongEpimorphisms C).IsMultiplicative where
  id_mem X := strongEpimorphisms.infer_property (𝟙 X)
  comp_mem f g (_ : StrongEpi f) (_ : StrongEpi g) := inferInstanceAs (StrongEpi (f ≫ g))

/-- `strongMonomorphisms C` contains all identities and is closed under composition. -/
instance instIsMultiplicativeStrongMonomorphisms : (strongMonomorphisms C).IsMultiplicative where
  id_mem X := strongMonomorphisms.infer_property (𝟙 X)
  comp_mem f g (_ : StrongMono f) (_ : StrongMono g) := inferInstanceAs (StrongMono (f ≫ g))

/-- `strongEpimorphisms C` is stable under retracts in `Arrow C` (and hence respects
isomorphisms). -/
instance instIsStableUnderRetractsStrongEpimorphisms :
    (strongEpimorphisms C).IsStableUnderRetracts where
  of_retract h (_ : StrongEpi _) := h.strongEpi

/-- `strongMonomorphisms C` is stable under retracts in `Arrow C` (and hence respects
isomorphisms). -/
instance instIsStableUnderRetractsStrongMonomorphisms :
    (strongMonomorphisms C).IsStableUnderRetracts where
  of_retract h (_ : StrongMono _) := h.strongMono

/-- Right cancellation for `strongEpimorphisms C` along arbitrary precompositions: if `f ≫ g` is a
strong epimorphism, then `g` is a strong epimorphism. -/
instance instHasOfPrecompPropertyStrongEpimorphismsTop :
    (strongEpimorphisms C).HasOfPrecompProperty ⊤ where
  of_precomp f g _ (_ : StrongEpi (f ≫ g)) := strongEpi_of_strongEpi f g

/-- Self-cancellation instance `HasOfPrecompProperty (strongEpimorphisms C) (strongEpimorphisms C)`
derived from `instHasOfPrecompPropertyStrongEpimorphismsTop`. -/
instance instHasOfPrecompPropertyStrongEpimorphismsSelf :
    (strongEpimorphisms C).HasOfPrecompProperty (strongEpimorphisms C) :=
  .of_le _ ⊤ le_top

/-- Left cancellation for `strongMonomorphisms C` along arbitrary postcompositions: if `f ≫ g` is
a strong monomorphism, then `f` is a strong monomorphism. -/
instance instHasOfPostcompPropertyStrongMonomorphismsTop :
    (strongMonomorphisms C).HasOfPostcompProperty ⊤ where
  of_postcomp f g _ (_ : StrongMono (f ≫ g)) := strongMono_of_strongMono f g

/-- Self-cancellation instance
`HasOfPostcompProperty (strongMonomorphisms C) (strongMonomorphisms C)` derived from
`instHasOfPostcompPropertyStrongMonomorphismsTop`. -/
instance instHasOfPostcompPropertyStrongMonomorphismsSelf :
    (strongMonomorphisms C).HasOfPostcompProperty (strongMonomorphisms C) :=
  .of_le _ ⊤ le_top

/-- `strongEpimorphisms C` is stable under cobase change along pushouts. -/
instance instIsStableUnderCobaseChangeStrongEpimorphisms :
    (strongEpimorphisms C).IsStableUnderCobaseChange where
  of_isPushout h (_ : StrongEpi _) := h.strongEpi

/-- `strongMonomorphisms C` is stable under base change along pullbacks. -/
instance instIsStableUnderBaseChangeStrongMonomorphisms :
    (strongMonomorphisms C).IsStableUnderBaseChange where
  of_isPullback h (_ : StrongMono _) := h.strongMono

/-- `strongEpimorphisms C` is stable under coproducts indexed by `J`. -/
instance instIsStableUnderCoproductsOfShapeStrongEpimorphisms (J : Type*) :
    (strongEpimorphisms C).IsStableUnderCoproductsOfShape J := by
  apply IsStableUnderCoproductsOfShape.mk
  intro A B _ _ f hf
  have : ∀ j, Epi (f j) := fun j ↦ (hf j).epi
  refine (strongEpi_iff_epi_and_ullp _).mpr ⟨inferInstance, ?_⟩
  rw [mem_ullp_iff]
  intro X Y p hp
  have : ∀ j, HasUniqueLiftingProperty (f j) p :=
    fun j ↦ mem_ullp_iff.mp (strongEpimorphisms_le_ullp_monomorphisms _ (hf j)) p hp
  infer_instance

/-- `strongEpimorphisms C` is stable under arbitrary coproducts in universe `w`. -/
instance instIsStableUnderCoproductsStrongEpimorphisms :
    IsStableUnderCoproducts.{w} (strongEpimorphisms C) where

/-- `strongMonomorphisms C` is stable under products indexed by `J`. -/
instance instIsStableUnderProductsOfShapeStrongMonomorphisms (J : Type*) :
    (strongMonomorphisms C).IsStableUnderProductsOfShape J := by
  apply IsStableUnderProductsOfShape.mk
  intro A B _ _ f hf
  have : ∀ j, Mono (f j) := fun j ↦ (hf j).mono
  refine (strongMono_iff_mono_and_urlp _).mpr ⟨inferInstance, ?_⟩
  rw [mem_urlp_iff]
  intro X Y i hi
  have : ∀ j, HasUniqueLiftingProperty i (f j) :=
    fun j ↦ mem_urlp_iff.mp (strongMonomorphisms_le_urlp_epimorphisms _ (hf j)) i hi
  infer_instance

/-- Equivalences of categories preserve and reflect `strongEpimorphisms` under `inverseImage`. -/
@[simp, grind =]
theorem inverseImage_strongEpimorphisms_of_isEquivalence (F : C ⥤ D) [F.IsEquivalence] :
    (strongEpimorphisms D).inverseImage F = strongEpimorphisms C := by
  ext _ _ f
  exact F.strongEpi_map_iff_strongEpi_of_isEquivalence f

/-- Equivalences of categories preserve and reflect `strongMonomorphisms` under `inverseImage`. -/
@[simp, grind =]
theorem inverseImage_strongMonomorphisms_of_isEquivalence (F : C ⥤ D) [F.IsEquivalence] :
    (strongMonomorphisms D).inverseImage F = strongMonomorphisms C := by
  ext _ _ f
  exact F.strongMono_map_iff_strongMono_of_isEquivalence f

/-- Equivalences of categories preserve `strongEpimorphisms` under `MorphismProperty.map`. -/
@[simp, grind =]
theorem map_strongEpimorphisms_of_isEquivalence (F : C ⥤ D) [F.IsEquivalence] :
    (strongEpimorphisms C).map F = strongEpimorphisms D := by
  rw [← inverseImage_strongEpimorphisms_of_isEquivalence F,
    map_inverseImage_eq_of_isEquivalence]

/-- Equivalences of categories preserve `strongMonomorphisms` under `MorphismProperty.map`. -/
@[simp, grind =]
theorem map_strongMonomorphisms_of_isEquivalence (F : C ⥤ D) [F.IsEquivalence] :
    (strongMonomorphisms C).map F = strongMonomorphisms D := by
  rw [← inverseImage_strongMonomorphisms_of_isEquivalence F,
    map_inverseImage_eq_of_isEquivalence]

end BasicAPI

section Factorization

variable {C : Type u} [Category.{v} C]

/-- Equivalence between `Limits.StrongEpiMonoFactorisation f` and
`MapFactorizationData (strongEpimorphisms C) (monomorphisms C) f`. -/
@[simps]
def mapFactorizationDataStrongEpiMonoEquiv {X Y : C} (f : X ⟶ Y) :
    Limits.StrongEpiMonoFactorisation f ≃
      MapFactorizationData (strongEpimorphisms C) (monomorphisms C) f where
  toFun F :=
    { Z := F.I
      i := F.e
      p := F.m
      fac := F.fac
      hi := F.e_strong_epi
      hp := F.m_mono }
  invFun d :=
    { I := d.Z
      m := d.p
      m_mono := d.hp
      e := d.i
      fac := d.fac
      e_strong_epi := d.hi }
  left_inv F := by cases F; rfl
  right_inv d := by cases d; rfl

/-- Any category admitting strong epi-mono factorizations satisfies
`HasFactorization (strongEpimorphisms C) (monomorphisms C)`. -/
instance instHasFactorizationStrongEpimorphismsMonomorphisms
    [Limits.HasStrongEpiMonoFactorisations C] :
    HasFactorization (strongEpimorphisms C) (monomorphisms C) where
  nonempty_mapFactorizationData f :=
    (Limits.HasStrongEpiMonoFactorisations.has_fac f).map
      (mapFactorizationDataStrongEpiMonoEquiv f)

/-- `Limits.HasStrongEpiMonoFactorisations C` is equivalent to
`HasFactorization (strongEpimorphisms C) (monomorphisms C)`. -/
theorem hasStrongEpiMonoFactorisations_iff_hasFactorization :
    Limits.HasStrongEpiMonoFactorisations C ↔
      HasFactorization (strongEpimorphisms C) (monomorphisms C) :=
  ⟨fun _ ↦ inferInstance, fun h ↦
    ⟨fun f ↦ (h.nonempty_mapFactorizationData f).map
      (mapFactorizationDataStrongEpiMonoEquiv f).symm⟩⟩

/-- In a `StrongEpiCategory` with strong epi-mono factorizations, every morphism factors as an
epimorphism followed by a monomorphism. -/
instance instHasFactorizationEpimorphismsMonomorphismsOfStrongEpiCategory
    [Limits.HasStrongEpiMonoFactorisations C] [StrongEpiCategory C] :
    HasFactorization (epimorphisms C) (monomorphisms C) := by
  rw [← strongEpimorphisms_eq_epimorphisms]
  infer_instance

/-- Dual `(epimorphisms C, strongMonomorphisms C)` factorization induced by strong epi-mono
factorizations in `Cᵒᵖ`. -/
theorem hasFactorization_epimorphisms_strongMonomorphisms_of_op
    [Limits.HasStrongEpiMonoFactorisations Cᵒᵖ] :
    HasFactorization (epimorphisms C) (strongMonomorphisms C) := by
  rw [← monomorphisms_unop, ← strongEpimorphisms_unop]
  exact
    { nonempty_mapFactorizationData := fun f ↦
        ⟨(factorizationData (strongEpimorphisms Cᵒᵖ) (monomorphisms Cᵒᵖ) f.op).unop⟩ }

/-- Whenever every morphism factors as a strong epimorphism followed by a monomorphism,
`strongEpimorphisms C` equals `(monomorphisms C).llp`. -/
theorem strongEpimorphisms_eq_llp_monomorphisms_of_hasFactorization
    [HasFactorization (strongEpimorphisms C) (monomorphisms C)] :
    strongEpimorphisms C = (monomorphisms C).llp :=
  (llp_eq_of_le_llp_of_hasFactorization_of_isStableUnderRetracts
    (strongEpimorphisms_le_llp_monomorphisms (C := C))).symm

/-- Whenever every morphism factors as a strong epimorphism followed by a monomorphism,
`strongEpimorphisms C` equals `(monomorphisms C).ullp`. -/
theorem strongEpimorphisms_eq_ullp_monomorphisms_of_hasFactorization
    [HasFactorization (strongEpimorphisms C) (monomorphisms C)] :
    strongEpimorphisms C = (monomorphisms C).ullp := by
  rw [ullp_monomorphisms, strongEpimorphisms_eq_llp_monomorphisms_of_hasFactorization]

/-- Whenever every morphism factors as a strong epimorphism followed by a monomorphism,
`monomorphisms C` equals `(strongEpimorphisms C).rlp`. -/
theorem monomorphisms_eq_rlp_strongEpimorphisms_of_hasFactorization
    [HasFactorization (strongEpimorphisms C) (monomorphisms C)] :
    monomorphisms C = (strongEpimorphisms C).rlp :=
  (rlp_eq_of_le_rlp_of_hasFactorization_of_isStableUnderRetracts
    (le_llp_iff_le_rlp _ _ |>.mp strongEpimorphisms_le_llp_monomorphisms)).symm

/-- Whenever every morphism factors as a strong epimorphism followed by a monomorphism,
`monomorphisms C` equals `(strongEpimorphisms C).urlp`. -/
theorem monomorphisms_eq_urlp_strongEpimorphisms_of_hasFactorization
    [HasFactorization (strongEpimorphisms C) (monomorphisms C)] :
    monomorphisms C = (strongEpimorphisms C).urlp :=
  le_antisymm monomorphisms_le_urlp_strongEpimorphisms
    ((urlp_le_rlp (strongEpimorphisms C)).trans
      monomorphisms_eq_rlp_strongEpimorphisms_of_hasFactorization.ge)

/-- Dually, whenever every morphism factors as an epimorphism followed by a strong monomorphism,
`strongMonomorphisms C` equals `(epimorphisms C).rlp`. -/
theorem strongMonomorphisms_eq_rlp_epimorphisms_of_hasFactorization
    [HasFactorization (epimorphisms C) (strongMonomorphisms C)] :
    strongMonomorphisms C = (epimorphisms C).rlp :=
  (rlp_eq_of_le_rlp_of_hasFactorization_of_isStableUnderRetracts
    (strongMonomorphisms_le_rlp_epimorphisms (C := C))).symm

/-- Dually, whenever every morphism factors as an epimorphism followed by a strong monomorphism,
`strongMonomorphisms C` equals `(epimorphisms C).urlp`. -/
theorem strongMonomorphisms_eq_urlp_epimorphisms_of_hasFactorization
    [HasFactorization (epimorphisms C) (strongMonomorphisms C)] :
    strongMonomorphisms C = (epimorphisms C).urlp := by
  rw [urlp_epimorphisms, strongMonomorphisms_eq_rlp_epimorphisms_of_hasFactorization]

/-- Dually, whenever every morphism factors as an epimorphism followed by a strong monomorphism,
`epimorphisms C` equals `(strongMonomorphisms C).llp`. -/
theorem epimorphisms_eq_llp_strongMonomorphisms_of_hasFactorization
    [HasFactorization (epimorphisms C) (strongMonomorphisms C)] :
    epimorphisms C = (strongMonomorphisms C).llp :=
  (llp_eq_of_le_llp_of_hasFactorization_of_isStableUnderRetracts
    (le_llp_iff_le_rlp _ _ |>.mpr strongMonomorphisms_le_rlp_epimorphisms)).symm

/-- Dually, whenever every morphism factors as an epimorphism followed by a strong monomorphism,
`epimorphisms C` equals `(strongMonomorphisms C).ullp`. -/
theorem epimorphisms_eq_ullp_strongMonomorphisms_of_hasFactorization
    [HasFactorization (epimorphisms C) (strongMonomorphisms C)] :
    epimorphisms C = (strongMonomorphisms C).ullp :=
  le_antisymm epimorphisms_le_ullp_strongMonomorphisms
    ((ullp_le_llp (strongMonomorphisms C)).trans
      epimorphisms_eq_llp_strongMonomorphisms_of_hasFactorization.ge)

end Factorization

end MorphismProperty

section TypeWitnesses

/-- In `Type u`, every epimorphism (surjection) is a strong epimorphism. -/
instance instStrongEpiCategoryType : StrongEpiCategory (Type u) where
  strongEpi_of_epi f _ :=
    { epi := inferInstance
      llp := fun _ _ z _ ↦ (hasUniqueLiftingProperty_of_epi_of_mono_type f z).toHasLiftingProperty }

/-- In `Type u`, every monomorphism (injection) is a strong monomorphism. -/
instance instStrongMonoCategoryType : StrongMonoCategory (Type u) where
  strongMono_of_mono f _ :=
    { mono := inferInstance
      rlp := fun _ _ z _ ↦ (hasUniqueLiftingProperty_of_epi_of_mono_type z f).toHasLiftingProperty }

/-- Every morphism in `Type u` admits a strong epi-mono factorization through `Set.range`. -/
instance instHasStrongEpiMonoFactorisationsType :
    Limits.HasStrongEpiMonoFactorisations (Type u) where
  has_fac {X Y} f := by
    let I : Type u := Set.range f
    let e : X ⟶ I := TypeCat.ofHom (Set.rangeFactorization f)
    let m : I ⟶ Y := TypeCat.ofHom Subtype.val
    have : Epi e := (epi_iff_surjective e).mpr fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
    have : StrongEpi e := strongEpi_of_epi e
    have : Mono m := (mono_iff_injective m).mpr Subtype.val_injective
    exact ⟨{ I := I, e := e, m := m, fac := rfl }⟩

private instance : Nontrivial (ULift.{u} (Fin 3)) :=
  ⟨⟨ULift.up 0, ULift.up 1, fun h ↦ absurd (congrArg Fin.val (ULift.up.inj h)) (by decide)⟩⟩

private instance : Nontrivial (ULift.{u} Bool) :=
  ⟨⟨ULift.up false, ULift.up true, fun h ↦ by cases ULift.up.inj h⟩⟩

private def uliftFin3ToBool : ULift.{u} (Fin 3) ⟶ ULift.{u} Bool :=
  TypeCat.ofHom fun x ↦ ULift.up (x.down.val == 0)

private def uliftBoolToFin3 : ULift.{u} Bool ⟶ ULift.{u} (Fin 3) :=
  TypeCat.ofHom fun x ↦ ULift.up (if x.down then 0 else 1)

private instance : Epi uliftFin3ToBool.{u} :=
  (epi_iff_surjective _).mpr fun ⟨b⟩ ↦ by
    cases b
    · exact ⟨ULift.up 1, rfl⟩
    · exact ⟨ULift.up 0, rfl⟩

private instance : Mono uliftBoolToFin3.{u} :=
  (mono_iff_injective _).mpr fun ⟨x₁⟩ ⟨x₂⟩ hx ↦ by
    have hval : (if x₁ then (0 : Fin 3) else 1) = if x₂ then 0 else 1 := ULift.up.inj hx
    cases x₁ <;> cases x₂
    · rfl
    · exact absurd (congrArg Fin.val hval) (by decide)
    · exact absurd (congrArg Fin.val hval) (by decide)
    · rfl

private lemma not_epi_uliftBoolToFin3 : ¬ Epi uliftBoolToFin3.{u} := fun h ↦ by
  obtain ⟨⟨x⟩, hx⟩ := (epi_iff_surjective _).mp h (ULift.up 2)
  have hval : (if x then (0 : Fin 3) else 1) = 2 := ULift.up.inj hx
  cases x <;> exact absurd (congrArg Fin.val hval) (by decide)

private lemma not_mono_uliftFin3ToBool : ¬ Mono uliftFin3ToBool.{u} := fun h ↦ by
  have hneq : (ULift.up 1 : ULift.{u} (Fin 3)) = ULift.up 2 :=
    (mono_iff_injective _).mp h rfl
  exact absurd (congrArg Fin.val (ULift.up.inj hneq)) (by decide)

/-- Non-isomorphism `[Nontrivial]` positive witness for `MorphismProperty.strongEpimorphisms` in
`Type u`: a non-injective surjection `ULift (Fin 3) ⟶ ULift Bool` is a strong epimorphism. -/
theorem MorphismProperty.exists_nontrivial_mem_strongEpimorphisms :
    ∃ (A B : Type u) (e : A ⟶ B),
      Nontrivial A ∧ Nontrivial B ∧ ¬ IsIso e ∧ strongEpimorphisms (Type u) e :=
  ⟨ULift.{u} (Fin 3), ULift.{u} Bool, uliftFin3ToBool, inferInstance,
    inferInstance, (fun _ ↦ not_mono_uliftFin3ToBool inferInstance), strongEpi_of_epi _⟩

/-- Non-tautology `[Nontrivial]` negative witness for `MorphismProperty.strongEpimorphisms` in
`Type u`: a non-surjective map `ULift Bool ⟶ ULift (Fin 3)` is not a strong epimorphism. -/
theorem MorphismProperty.exists_not_mem_strongEpimorphisms :
    ∃ (A B : Type u) (f : A ⟶ B),
      Nontrivial A ∧ Nontrivial B ∧ ¬ strongEpimorphisms (Type u) f :=
  ⟨ULift.{u} Bool, ULift.{u} (Fin 3), uliftBoolToFin3, inferInstance,
    inferInstance, fun hf ↦ not_epi_uliftBoolToFin3 hf.epi⟩

/-- Non-isomorphism `[Nontrivial]` positive witness for `MorphismProperty.strongMonomorphisms` in
`Type u`: a non-surjective injection `ULift Bool ⟶ ULift (Fin 3)` is a strong monomorphism. -/
theorem MorphismProperty.exists_nontrivial_mem_strongMonomorphisms :
    ∃ (X Y : Type u) (m : X ⟶ Y),
      Nontrivial X ∧ Nontrivial Y ∧ ¬ IsIso m ∧ strongMonomorphisms (Type u) m :=
  ⟨ULift.{u} Bool, ULift.{u} (Fin 3), uliftBoolToFin3, inferInstance,
    inferInstance, (fun _ ↦ not_epi_uliftBoolToFin3 inferInstance), strongMono_of_mono _⟩

/-- Non-tautology `[Nontrivial]` negative witness for `MorphismProperty.strongMonomorphisms` in
`Type u`: a non-injective map `ULift (Fin 3) ⟶ ULift Bool` is not a strong monomorphism. -/
theorem MorphismProperty.exists_not_mem_strongMonomorphisms :
    ∃ (X Y : Type u) (f : X ⟶ Y),
      Nontrivial X ∧ Nontrivial Y ∧ ¬ strongMonomorphisms (Type u) f :=
  ⟨ULift.{u} (Fin 3), ULift.{u} Bool, uliftFin3ToBool, inferInstance,
    inferInstance, fun hf ↦ not_mono_uliftFin3ToBool hf.mono⟩

end TypeWitnesses

end CategoryTheory
