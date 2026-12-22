module

public import PaperLib.RingTheory.DerivedMorita.BoundedFgDerived.Center
public import PaperLib.RingTheory.DerivedMorita.BoundedFgDerived.Witness
public import PaperLib.RingTheory.DerivedMorita.TiltingComplex.Invariants
public import PaperLib.RingTheory.Morita.BoundedFgDerived.Defs

import PaperLib.RingTheory.DerivedMorita.KellerTiltingProof
import PaperLib.RingTheory.DerivedMorita.RickardDescent
import PaperLib.RingTheory.DerivedMorita.RickardTiltingProof
import TauCeti.CategoryTheory.Linear.LinearFunctor

/-!
# Rickard–Keller Derived Morita Pillars, Multi-Level Equivalences, and Center Invariance

Canonical Rickard–Keller derived Morita pillars—comprising the proved theorems in Lean with standard
axioms
`TauCeti.rickardKeller_derivedEquivalence_of_tilting` (Pillar 1) and
`TauCeti.rickard_isDerivedMoritaEquivalent_of_derivedEquivalence` (Pillar 3) together with the
single `megatheorem` pillar `TauCeti.rickardKeller_derivedCategoryEquivalences_of_tilting`
(Pillar 2)—and their consequences uniting `K^b(proj)`, `Perf`,
`D^b(Mod)`, `D(Mod)`, and (in the left Noetherian case) `D^b_{fg}(Mod)`, transfers of projective
`K₀` and central-idempotent connectedness invariants, eight-way division-ring derived rigidity,
Rickard's center invariance theorem (`Z(A) ≃ₐ[R] Z(End T)` and `Z(A) ≃ₐ[R] Z(B)`), commutative
derived Morita rigidity, and unmarked (under standard Lean axioms) center-sharpness witnesses.

## Main declarations

* Proved (under standard Lean axioms) pillars: `TauCeti.rickardKeller_derivedEquivalence_of_tilting`
  (Pillar 1),
  `TauCeti.rickard_isDerivedMoritaEquivalent_of_derivedEquivalence` (Pillar 3).
* Canonical `megatheorem` pillar: `TauCeti.rickardKeller_derivedCategoryEquivalences_of_tilting`
  (Pillar 2).
* Multi-level equivalences & `List.TFAE`: `TauCeti.isDerivedMoritaEquivalent_iff_exists_tilting`,
  `TauCeti.isDerivedMoritaEquivalent_iff_exists_perfect_tilting`,
  `PaperLib.RingTheory.Morita.DerivedMoritaEquivalence.ofTilting`,
  `TauCeti.isUnboundedDerivedEquivalent_iff_isDerivedMoritaEquivalent`,
  `TauCeti.isBoundedDerivedEquivalent_iff_isDerivedMoritaEquivalent`,
  `TauCeti.isBoundedFgDerivedEquivalent_iff_isDerivedMoritaEquivalent`,
  `TauCeti.isBoundedFgDerivedEquivalent_mop_iff_exists_tilting_end`,
  `TauCeti.tfae_rickard_derivedMorita`, `TauCeti.tfae_rickard_derivedMorita_noetherian`.
* Invariants & division-ring rigidity:
  `PaperLib.RingTheory.Morita.IsUnboundedDerivedEquivalent.nonempty_splitK0Equiv`,
  `PaperLib.RingTheory.Morita.IsBoundedDerivedEquivalent.nonempty_splitK0Equiv`,
  `PaperLib.RingTheory.Morita.IsBoundedFgDerivedEquivalent.nonempty_splitK0Equiv`,
  `PaperLib.RingTheory.Morita.IsUnboundedDerivedEquivalent.nonempty_exactK0Equiv`,
  `PaperLib.RingTheory.Morita.IsBoundedDerivedEquivalent.nonempty_exactK0Equiv`,
  `PaperLib.RingTheory.Morita.IsBoundedFgDerivedEquivalent.nonempty_exactK0Equiv`,
  `not_isUnboundedDerivedEquivalent_of_nontrivial_center_idempotent`,
  `not_isBoundedDerivedEquivalent_of_nontrivial_center_idempotent`,
  `not_isBoundedFgDerivedEquivalent_of_nontrivial_center_idempotent`,
  `not_isBoundedFgDerivedEquivalent_prod`,
  `not_isBoundedFgDerivedEquivalent_upperTriangularTwo_prod`,
  `not_isBoundedFgDerivedEquivalent_int_prod_int`, `tfae_divisionRing_allDerivedEquivalences`.
* Center invariance & commutative rigidity: `centerToBoundedProjectiveEndCenterAlgEquiv`,
  `subringCenterToBoundedProjectiveEndCenterRingHom_bijective`,
  `PaperLib.RingTheory.Morita.DerivedMoritaEquivalence.nonempty_subringCenterRingEquiv`,
  `PaperLib.RingTheory.Morita.DerivedMoritaEquivalence.nonempty_centerAlgEquiv`,
  `PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent.nonempty_centerAlgEquiv`,
  `PaperLib.RingTheory.Morita.IsUnboundedDerivedEquivalent.nonempty_centerAlgEquiv`,
  `PaperLib.RingTheory.Morita.IsBoundedDerivedEquivalent.nonempty_centerAlgEquiv`,
  `PaperLib.RingTheory.Morita.IsBoundedFgDerivedEquivalent.nonempty_centerAlgEquiv`,
  `isDerivedMoritaEquivalent_iff_nonempty_algEquiv_of_commRing`,
  `tfae_commRing_derivedMorita`, `tfae_commRing_derivedMorita_noetherian`,
  `not_isDerivedMoritaEquivalent_int_rat`.
* Center sharpness: `not_surjective_centerToBoundedProjectiveEndCenterAlgHom_strictlySilting`,
  `not_injective_centerToBoundedProjectiveEndCenterAlgHom_prodFstProj`.

## References

* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
  CategoryTheory.Pretriangulated ZeroObject
open scoped ModuleCat.Algebra

universe w w₁ w₂ u u'

namespace TauCeti
open PaperLib.RingTheory.Morita

/-! ### Part 1: Canonical Rickard–Keller Derived Morita Pillars -/

/-- **Rickard–Keller Derived Morita Pillar 1 (Tilting-to-Derived-Morita Equivalence)**:
over any commutative ring `R`, if `T ∈ K^b(proj-B)` is a tilting complex equipped with an
`R`-algebra isomorphism `φ : A ≃ₐ[R] (End T)ᵐᵒᵖ`, then `A` and `B` are derived Morita equivalent
over `R` (`K^b(proj-A) ≌ K^b(proj-B)` `R`-linearly and triangulatedly). -/
theorem rickardKeller_derivedEquivalence_of_tilting
    (R : Type w) [CommRing R] {A : Type u} [Ring A] [Algebra R A]
    {B : Type u'} [Ring B] [Algebra R B]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (hT : IsTilting T) (φ : A ≃ₐ[R] (End T)ᵐᵒᵖ) :
    IsDerivedMoritaEquivalent R A B :=
  rickardKeller_derivedEquivalence_of_tilting_proof R T hT φ

/-- **Rickard–Keller Derived Morita Pillar 2 (Tilting-to-Derived-Category Equivalences)**:
over any commutative ring `R`, a tilting complex `T ∈ K^b(proj-B)` with `φ : A ≃ₐ[R] (End T)ᵐᵒᵖ`
induces `R`-linear triangulated equivalences on `D(Mod-A) ≌ D(Mod-B)`, on
`D^b(Mod-A) ≌ D^b(Mod-B)`, and—when `A` and `B` are left Noetherian—on
`D^b_{fg}(Mod-A) ≌ D^b_{fg}(Mod-B)`. -/
theorem rickardKeller_derivedCategoryEquivalences_of_tilting
    (R : Type w) [CommRing R] {A B : Type u} [Ring A] [Ring B]
    [Algebra R A] [Algebra R B]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)]
    [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (hT : IsTilting T) (φ : A ≃ₐ[R] (End T)ᵐᵒᵖ) :
    IsUnboundedDerivedEquivalent R A B ∧
      IsBoundedDerivedEquivalent R A B ∧
      (∀ [IsNoetherianRing A] [IsNoetherianRing B], IsBoundedFgDerivedEquivalent R A B) :=
  RickardTilting.rickardKeller_derivedCategoryEquivalences_of_tilting_proof R T hT φ

/-- **Rickard–Keller Derived Morita Pillar 3 (Restriction to Perfect Complexes)**:
over any commutative ring `R`, an `R`-linear triangulated equivalence between `D(Mod-A)` and
`D(Mod-B)`, between `D^b(Mod-A)` and `D^b(Mod-B)`, or (when `A` and `B` are left Noetherian)
between `D^b_{fg}(Mod-A)` and `D^b_{fg}(Mod-B)` restricts to perfect complexes and hence yields
`IsDerivedMoritaEquivalent R A B`. -/
theorem rickard_isDerivedMoritaEquivalent_of_derivedEquivalence
    (R : Type w) [CommRing R] {A B : Type u} [Ring A] [Ring B]
    [Algebra R A] [Algebra R B]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)]
    [HasDerivedCategory.{w₂} (ModuleCat.{u} B)] :
    (IsUnboundedDerivedEquivalent R A B → IsDerivedMoritaEquivalent R A B) ∧
      (IsBoundedDerivedEquivalent R A B → IsDerivedMoritaEquivalent R A B) ∧
      (∀ [IsNoetherianRing A] [IsNoetherianRing B],
        IsBoundedFgDerivedEquivalent R A B → IsDerivedMoritaEquivalent R A B) :=
  ⟨isDerivedMoritaEquivalent_of_unbounded, isDerivedMoritaEquivalent_of_bounded,
    fun h ↦ isDerivedMoritaEquivalent_of_boundedFg h⟩

/-! ### Part 2: Standard Equivalences, Directional Projections, and `List.TFAE` -/

private theorem isTilting_map_of_isEquivalence
    {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
    (F : C ⥤ D) [F.Full] [F.Faithful] [F.EssSurj] [F.CommShift ℤ] [F.IsTriangulated]
    {G : C} (hG : IsTilting G) : IsTilting (F.obj G) := by
  have : (ObjectProperty.singleton G).Nonempty := ⟨G, (ObjectProperty.singleton_iff _ _).mpr rfl⟩
  have : (ObjectProperty.singleton (F.obj G)).Nonempty :=
    ⟨F.obj G, (ObjectProperty.singleton_iff _ _).mpr rfl⟩
  refine (isTilting_iff _).mpr ⟨(isPretilting_map_iff F G).mpr hG.isPretilting, ?_⟩
  rw [ObjectProperty.isClassicalTriangulatedGenerator_iff, eq_top_iff]
  let P : ObjectProperty C := (ObjectProperty.singleton (F.obj G)).triangEnvelope.inverseImage F
  have : P.IsStableUnderRetracts := ⟨fun r hY ↦
    (ObjectProperty.singleton (F.obj G)).triangEnvelope.prop_of_retract (r.map F) hY⟩
  have hTop : (⊤ : ObjectProperty C) ≤ P := by
    have hGen := hG.generates; rw [ObjectProperty.isClassicalTriangulatedGenerator_iff] at hGen
    rw [← hGen, ObjectProperty.triangEnvelope_le_iff]; intro Z hZ
    obtain rfl := (ObjectProperty.singleton_iff _ Z).mp hZ
    exact (ObjectProperty.singleton (F.obj G)).le_triangEnvelope _
      ((ObjectProperty.singleton_iff _ _).mpr rfl)
  exact fun Y _ ↦ (ObjectProperty.singleton (F.obj G)).triangEnvelope.prop_of_iso
    (F.objObjPreimageIso Y) (hTop (F.objPreimage Y) trivial)

section TiltingChar
variable {R : Type w} [CommRing R] {A : Type u} [Ring A] [Algebra R A]
  {B : Type u'} [Ring B] [Algebra R B]

/-- **Rickard–Keller Tilting Characterization (`K^b(proj)`)**: over any commutative ring `R`,
`A` and `B` (in arbitrary universes) are derived Morita equivalent if and only if `K^b(proj-B)`
admits a tilting complex `T` with `A ≃ₐ[R] (End T)ᵐᵒᵖ`. -/
theorem isDerivedMoritaEquivalent_iff_exists_tilting :
    IsDerivedMoritaEquivalent R A B ↔
      ∃ T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory,
        IsTilting T ∧ Nonempty (A ≃ₐ[R] (End T)ᵐᵒᵖ) :=
  ⟨fun ⟨E⟩ ↦ ⟨E.tiltingObj, E.isTilting_tiltingObj, ⟨E.endOpAlgEquiv⟩⟩,
   fun ⟨T, hT, ⟨φ⟩⟩ ↦ rickardKeller_derivedEquivalence_of_tilting R T hT φ⟩

/-- **Rickard–Keller Tilting Characterization (`Perf`)**: `IsDerivedMoritaEquivalent R A B` iff
`Perf(B)` admits a tilting complex `T` with `A ≃ₐ[R] (End T)ᵐᵒᵖ`. -/
theorem isDerivedMoritaEquivalent_iff_exists_perfect_tilting
    [HasDerivedCategory.{w₁} (ModuleCat.{u'} B)] :
    IsDerivedMoritaEquivalent R A B ↔
      ∃ T : ObjectProperty.FullSubcategory (DerivedDeRham.IsPerfect B),
        IsTilting T ∧ Nonempty (A ≃ₐ[R] (End T)ᵐᵒᵖ) := by
  rw [isDerivedMoritaEquivalent_iff_exists_tilting]
  constructor
  · rintro ⟨T, hT, ⟨φ⟩⟩
    let F := (boundedProjectiveEquivPerfect B).functor
    have hEnd : End T ≃ₐ[R] End (F.obj T) := AlgEquiv.ofBijective (F.mapEndAlgHom R T)
      ((F.mapEndAlgHom_bijective_iff R T).mpr ⟨F.map_injective, F.map_surjective⟩)
    exact ⟨F.obj T, isTilting_map_of_isEquivalence F hT, ⟨φ.trans (AlgEquiv.op hEnd)⟩⟩
  · rintro ⟨T', hT', ⟨φ⟩⟩
    let G := (boundedProjectiveEquivPerfect B).inverse
    have hEnd : End T' ≃ₐ[R] End (G.obj T') := AlgEquiv.ofBijective (G.mapEndAlgHom R T')
      ((G.mapEndAlgHom_bijective_iff R T').mpr ⟨G.map_injective, G.map_surjective⟩)
    exact ⟨G.obj T', isTilting_map_of_isEquivalence G hT', ⟨φ.trans (AlgEquiv.op hEnd)⟩⟩
end TiltingChar
end TauCeti

namespace PaperLib.RingTheory.Morita
open TauCeti
/-- Choice-extracted `DerivedMoritaEquivalence R A B` from tilting `T` and `A ≃ₐ[R] (End T)ᵐᵒᵖ`. -/
noncomputable def DerivedMoritaEquivalence.ofTilting
    (R : Type w) [CommRing R] {A : Type u} [Ring A] [Algebra R A]
    {B : Type u'} [Ring B] [Algebra R B]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (hT : IsTilting T) (φ : A ≃ₐ[R] (End T)ᵐᵒᵖ) : DerivedMoritaEquivalence R A B :=
  Classical.choice (rickardKeller_derivedEquivalence_of_tilting R T hT φ)
end PaperLib.RingTheory.Morita

namespace TauCeti
open PaperLib.RingTheory.Morita
section MultiLevelEquiv
variable {R : Type w} [CommRing R] {A B : Type u} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]

/-- A tilting complex `T ∈ K^b(proj-B)` with `A ≃ₐ[R] (End T)ᵐᵒᵖ` induces `D(Mod-A) ≌ D(Mod-B)`. -/
theorem isUnboundedDerivedEquivalent_of_tilting
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (hT : IsTilting T) (φ : A ≃ₐ[R] (End T)ᵐᵒᵖ) : IsUnboundedDerivedEquivalent R A B :=
  (rickardKeller_derivedCategoryEquivalences_of_tilting R T hT φ).1

/-- A tilting complex `T` with `A ≃ₐ[R] (End T)ᵐᵒᵖ` induces `D^b(Mod-A) ≌ D^b(Mod-B)`. -/
theorem isBoundedDerivedEquivalent_of_tilting
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (hT : IsTilting T) (φ : A ≃ₐ[R] (End T)ᵐᵒᵖ) : IsBoundedDerivedEquivalent R A B :=
  (rickardKeller_derivedCategoryEquivalences_of_tilting R T hT φ).2.1

/-- Over left Noetherian `A, B`, tilting `T` with `A ≃ₐ[R] (End T)ᵐᵒᵖ` gives `D^b_{fg}` equiv. -/
theorem isBoundedFgDerivedEquivalent_of_tilting
    [IsNoetherianRing A] [IsNoetherianRing B]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (hT : IsTilting T) (φ : A ≃ₐ[R] (End T)ᵐᵒᵖ) : IsBoundedFgDerivedEquivalent R A B :=
  (rickardKeller_derivedCategoryEquivalences_of_tilting R T hT φ).2.2

/-- Unbounded derived equivalence implies `IsDerivedMoritaEquivalent R A B`. -/
theorem isDerivedMoritaEquivalent_of_isUnboundedDerivedEquivalent
    (h : IsUnboundedDerivedEquivalent R A B) : IsDerivedMoritaEquivalent R A B :=
  (rickard_isDerivedMoritaEquivalent_of_derivedEquivalence R).1 h

/-- Bounded derived equivalence implies `IsDerivedMoritaEquivalent R A B`. -/
theorem isDerivedMoritaEquivalent_of_isBoundedDerivedEquivalent
    (h : IsBoundedDerivedEquivalent R A B) : IsDerivedMoritaEquivalent R A B :=
  (rickard_isDerivedMoritaEquivalent_of_derivedEquivalence R).2.1 h

/-- Bounded fg derived equivalence over left Noetherian rings implies derived Morita equiv. -/
theorem isDerivedMoritaEquivalent_of_isBoundedFgDerivedEquivalent
    [IsNoetherianRing A] [IsNoetherianRing B]
    (h : IsBoundedFgDerivedEquivalent R A B) : IsDerivedMoritaEquivalent R A B :=
  (rickard_isDerivedMoritaEquivalent_of_derivedEquivalence R).2.2 h

/-- Unbounded derived equivalence yields a tilting complex `T` with `A ≃ₐ[R] (End T)ᵐᵒᵖ`. -/
theorem exists_tilting_of_isUnboundedDerivedEquivalent
    (h : IsUnboundedDerivedEquivalent R A B) :
    ∃ T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory,
      IsTilting T ∧ Nonempty (A ≃ₐ[R] (End T)ᵐᵒᵖ) :=
  isDerivedMoritaEquivalent_iff_exists_tilting.mp
    (isDerivedMoritaEquivalent_of_isUnboundedDerivedEquivalent h)

/-- Bounded derived equivalence yields a tilting complex `T` with `A ≃ₐ[R] (End T)ᵐᵒᵖ`. -/
theorem exists_tilting_of_isBoundedDerivedEquivalent
    (h : IsBoundedDerivedEquivalent R A B) :
    ∃ T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory,
      IsTilting T ∧ Nonempty (A ≃ₐ[R] (End T)ᵐᵒᵖ) :=
  isDerivedMoritaEquivalent_iff_exists_tilting.mp
    (isDerivedMoritaEquivalent_of_isBoundedDerivedEquivalent h)

/-- Bounded fg derived equivalence yields a tilting complex `T` with `A ≃ₐ[R] (End T)ᵐᵒᵖ`. -/
theorem exists_tilting_of_isBoundedFgDerivedEquivalent
    [IsNoetherianRing A] [IsNoetherianRing B] (h : IsBoundedFgDerivedEquivalent R A B) :
    ∃ T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory,
      IsTilting T ∧ Nonempty (A ≃ₐ[R] (End T)ᵐᵒᵖ) :=
  isDerivedMoritaEquivalent_iff_exists_tilting.mp
    (isDerivedMoritaEquivalent_of_isBoundedFgDerivedEquivalent h)

/-- Unbounded derived equivalence is equivalent to `IsDerivedMoritaEquivalent R A B`. -/
theorem isUnboundedDerivedEquivalent_iff_isDerivedMoritaEquivalent :
    IsUnboundedDerivedEquivalent R A B ↔ IsDerivedMoritaEquivalent R A B :=
  ⟨isDerivedMoritaEquivalent_of_isUnboundedDerivedEquivalent, fun h ↦ by
    obtain ⟨T, hT, ⟨φ⟩⟩ := isDerivedMoritaEquivalent_iff_exists_tilting.mp h
    exact isUnboundedDerivedEquivalent_of_tilting T hT φ⟩

/-- Bounded derived equivalence is equivalent to `IsDerivedMoritaEquivalent R A B`. -/
theorem isBoundedDerivedEquivalent_iff_isDerivedMoritaEquivalent :
    IsBoundedDerivedEquivalent R A B ↔ IsDerivedMoritaEquivalent R A B :=
  ⟨isDerivedMoritaEquivalent_of_isBoundedDerivedEquivalent, fun h ↦ by
    obtain ⟨T, hT, ⟨φ⟩⟩ := isDerivedMoritaEquivalent_iff_exists_tilting.mp h
    exact isBoundedDerivedEquivalent_of_tilting T hT φ⟩

/-- Over left Noetherian `A, B`, `IsBoundedFgDerivedEquivalent` iff `IsDerivedMoritaEquivalent`. -/
theorem isBoundedFgDerivedEquivalent_iff_isDerivedMoritaEquivalent
    [IsNoetherianRing A] [IsNoetherianRing B] :
    IsBoundedFgDerivedEquivalent R A B ↔ IsDerivedMoritaEquivalent R A B :=
  ⟨isDerivedMoritaEquivalent_of_isBoundedFgDerivedEquivalent, fun h ↦ by
    obtain ⟨T, hT, ⟨φ⟩⟩ := isDerivedMoritaEquivalent_iff_exists_tilting.mp h
    exact isBoundedFgDerivedEquivalent_of_tilting T hT φ⟩

/-- Unbounded derived equivalence iff tilting `T ∈ K^b(proj-B)` with `A ≃ₐ[R] (End T)ᵐᵒᵖ`. -/
theorem isUnboundedDerivedEquivalent_iff_exists_tilting :
    IsUnboundedDerivedEquivalent R A B ↔
      ∃ T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory,
        IsTilting T ∧ Nonempty (A ≃ₐ[R] (End T)ᵐᵒᵖ) :=
  isUnboundedDerivedEquivalent_iff_isDerivedMoritaEquivalent.trans
    isDerivedMoritaEquivalent_iff_exists_tilting

/-- Bounded derived equivalence iff tilting `T ∈ K^b(proj-B)` with `A ≃ₐ[R] (End T)ᵐᵒᵖ`. -/
theorem isBoundedDerivedEquivalent_iff_exists_tilting :
    IsBoundedDerivedEquivalent R A B ↔
      ∃ T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory,
        IsTilting T ∧ Nonempty (A ≃ₐ[R] (End T)ᵐᵒᵖ) :=
  isBoundedDerivedEquivalent_iff_isDerivedMoritaEquivalent.trans
    isDerivedMoritaEquivalent_iff_exists_tilting

/-- Over left Noetherian `A, B`, `D^b_{fg}` equiv iff tilting `T` with `A ≃ₐ[R] (End T)ᵐᵒᵖ`. -/
theorem isBoundedFgDerivedEquivalent_iff_exists_tilting
    [IsNoetherianRing A] [IsNoetherianRing B] :
    IsBoundedFgDerivedEquivalent R A B ↔
      ∃ T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory,
        IsTilting T ∧ Nonempty (A ≃ₐ[R] (End T)ᵐᵒᵖ) :=
  isBoundedFgDerivedEquivalent_iff_isDerivedMoritaEquivalent.trans
    isDerivedMoritaEquivalent_iff_exists_tilting
end MultiLevelEquiv

/-- **Five-Way Rickard–Keller Derived Morita Characterization (`List.TFAE`)**:
unites `K^b(proj)`, `Perf`, `D^b(Mod)`, `D(Mod)`, and tilting existence for arbitrary `R`-algebras
over a commutative ring `R`. -/
theorem tfae_rickard_derivedMorita (R : Type w) [CommRing R]
    (A B : Type u) [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)] :
    List.TFAE
      [ IsDerivedMoritaEquivalent R A B,
        ∃ (e : ObjectProperty.FullSubcategory (DerivedDeRham.IsPerfect A) ≌
            ObjectProperty.FullSubcategory (DerivedDeRham.IsPerfect B))
          (cs : e.functor.CommShift ℤ),
          (let _ := cs; e.functor.IsTriangulated) ∧ e.functor.Linear R,
        IsBoundedDerivedEquivalent R A B,
        IsUnboundedDerivedEquivalent R A B,
        ∃ T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory,
          IsTilting T ∧ Nonempty (A ≃ₐ[R] (End T)ᵐᵒᵖ) ] := by
  tfae_have 1 ↔ 2 := isDerivedMoritaEquivalent_iff_exists_perfect_equiv
  tfae_have 3 ↔ 1 := isBoundedDerivedEquivalent_iff_isDerivedMoritaEquivalent
  tfae_have 4 ↔ 1 := isUnboundedDerivedEquivalent_iff_isDerivedMoritaEquivalent
  tfae_have 1 ↔ 5 := isDerivedMoritaEquivalent_iff_exists_tilting
  tfae_finish

/-- **Six-Way Rickard–Keller Derived Morita Characterization for Left Noetherian Algebras
(`List.TFAE`)**: adds `IsBoundedFgDerivedEquivalent R A B` to the five-way equivalence. -/
theorem tfae_rickard_derivedMorita_noetherian (R : Type w) [CommRing R]
    (A B : Type u) [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)] :
    List.TFAE
      [ IsDerivedMoritaEquivalent R A B,
        ∃ (e : ObjectProperty.FullSubcategory (DerivedDeRham.IsPerfect A) ≌
            ObjectProperty.FullSubcategory (DerivedDeRham.IsPerfect B))
          (cs : e.functor.CommShift ℤ),
          (let _ := cs; e.functor.IsTriangulated) ∧ e.functor.Linear R,
        IsBoundedDerivedEquivalent R A B,
        IsUnboundedDerivedEquivalent R A B,
        ∃ T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory,
          IsTilting T ∧ Nonempty (A ≃ₐ[R] (End T)ᵐᵒᵖ),
        IsBoundedFgDerivedEquivalent R A B ] := by
  tfae_have 1 ↔ 2 := isDerivedMoritaEquivalent_iff_exists_perfect_equiv
  tfae_have 3 ↔ 1 := isBoundedDerivedEquivalent_iff_isDerivedMoritaEquivalent
  tfae_have 4 ↔ 1 := isUnboundedDerivedEquivalent_iff_isDerivedMoritaEquivalent
  tfae_have 1 ↔ 5 := isDerivedMoritaEquivalent_iff_exists_tilting
  tfae_have 6 ↔ 1 := isBoundedFgDerivedEquivalent_iff_isDerivedMoritaEquivalent
  tfae_finish

/-- **Right-Module Rickard Characterization (`D^b_{fg}`)**: for right Noetherian `R`-algebras `A`
and `B` (`[IsNoetherianRing Aᵐᵒᵖ] [IsNoetherianRing Bᵐᵒᵖ]`),
`D^b_{fg}(Mod-Aᵐᵒᵖ) ≌ D^b_{fg}(Mod-Bᵐᵒᵖ)` holds if and only if there exists a tilting complex
`T ∈ K^b(proj-Aᵐᵒᵖ)` of finitely generated projective right `A`-modules with `End T ≃ₐ[R] B`. -/
theorem isBoundedFgDerivedEquivalent_mop_iff_exists_tilting_end
    {R : Type w} [CommRing R] {A B : Type u} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    [IsNoetherianRing Aᵐᵒᵖ] [IsNoetherianRing Bᵐᵒᵖ]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} Aᵐᵒᵖ)]
    [HasDerivedCategory.{w₂} (ModuleCat.{u} Bᵐᵒᵖ)] :
    IsBoundedFgDerivedEquivalent R Aᵐᵒᵖ Bᵐᵒᵖ ↔
      ∃ T : HomotopyCategory.Bounded (finiteProjectiveModules Aᵐᵒᵖ).FullSubcategory,
        IsTilting T ∧ Nonempty (End T ≃ₐ[R] B) := by
  constructor
  · intro h
    obtain ⟨T, hT, ⟨φ⟩⟩ := isBoundedFgDerivedEquivalent_iff_exists_tilting.mp h.symm
    exact ⟨T, hT, ⟨(AlgEquiv.unop φ).symm⟩⟩
  · rintro ⟨T, hT, ⟨ψ⟩⟩
    exact (isBoundedFgDerivedEquivalent_iff_exists_tilting.mpr ⟨T, hT, ⟨AlgEquiv.op ψ.symm⟩⟩).symm

/-! ### Part 3: Invariant Transfers Across All Derived Levels -/

end TauCeti

namespace PaperLib.RingTheory.Morita
open TauCeti
section InvariantTransfers
variable {R : Type w} [CommRing R] {A B : Type u} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]

/-- Unbounded derived equivalent `R`-algebras have isomorphic split projective `K₀` groups. -/
theorem IsUnboundedDerivedEquivalent.nonempty_splitK0Equiv
    (h : IsUnboundedDerivedEquivalent R A B) :
    Nonempty (SplitK0.{u} (finiteProjectiveModules A).FullSubcategory ≃+
      SplitK0.{u} (finiteProjectiveModules B).FullSubcategory) :=
  (isDerivedMoritaEquivalent_of_isUnboundedDerivedEquivalent h).nonempty_splitK0Equiv

/-- Bounded derived equivalent `R`-algebras have isomorphic split projective `K₀` groups. -/
theorem IsBoundedDerivedEquivalent.nonempty_splitK0Equiv
    (h : IsBoundedDerivedEquivalent R A B) :
    Nonempty (SplitK0.{u} (finiteProjectiveModules A).FullSubcategory ≃+
      SplitK0.{u} (finiteProjectiveModules B).FullSubcategory) :=
  (isDerivedMoritaEquivalent_of_isBoundedDerivedEquivalent h).nonempty_splitK0Equiv

/-- Bounded fg derived equivalent left Noetherian `R`-algebras have isomorphic split `K₀`. -/
theorem IsBoundedFgDerivedEquivalent.nonempty_splitK0Equiv
    [IsNoetherianRing A] [IsNoetherianRing B] (h : IsBoundedFgDerivedEquivalent R A B) :
    Nonempty (SplitK0.{u} (finiteProjectiveModules A).FullSubcategory ≃+
      SplitK0.{u} (finiteProjectiveModules B).FullSubcategory) :=
  (isDerivedMoritaEquivalent_of_isBoundedFgDerivedEquivalent h).nonempty_splitK0Equiv

/-- Unbounded derived equivalent `R`-algebras have isomorphic exact projective `K₀` groups. -/
theorem IsUnboundedDerivedEquivalent.nonempty_exactK0Equiv
    (h : IsUnboundedDerivedEquivalent R A B) :
    Nonempty (ExactK0.{u} (finiteProjectiveModulesExactStructure A) ≃+
      ExactK0.{u} (finiteProjectiveModulesExactStructure B)) :=
  (isDerivedMoritaEquivalent_of_isUnboundedDerivedEquivalent h).nonempty_exactK0Equiv

/-- Bounded derived equivalent `R`-algebras have isomorphic exact projective `K₀` groups. -/
theorem IsBoundedDerivedEquivalent.nonempty_exactK0Equiv
    (h : IsBoundedDerivedEquivalent R A B) :
    Nonempty (ExactK0.{u} (finiteProjectiveModulesExactStructure A) ≃+
      ExactK0.{u} (finiteProjectiveModulesExactStructure B)) :=
  (isDerivedMoritaEquivalent_of_isBoundedDerivedEquivalent h).nonempty_exactK0Equiv

/-- Bounded fg derived equivalent left Noetherian `R`-algebras have isomorphic exact `K₀`. -/
theorem IsBoundedFgDerivedEquivalent.nonempty_exactK0Equiv
    [IsNoetherianRing A] [IsNoetherianRing B] (h : IsBoundedFgDerivedEquivalent R A B) :
    Nonempty (ExactK0.{u} (finiteProjectiveModulesExactStructure A) ≃+
      ExactK0.{u} (finiteProjectiveModulesExactStructure B)) :=
  (isDerivedMoritaEquivalent_of_isBoundedFgDerivedEquivalent h).nonempty_exactK0Equiv
end InvariantTransfers
end PaperLib.RingTheory.Morita

namespace TauCeti
open PaperLib.RingTheory.Morita
section InvariantTransfers
variable {R : Type w} [CommRing R] {A B : Type u} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
/-- Central idempotent connectedness obstructs unbounded derived equivalence. -/
theorem not_isUnboundedDerivedEquivalent_of_nontrivial_center_idempotent
    (hA : ∀ c : Subring.center A, IsIdempotentElem c → c = 0 ∨ c = 1)
    {e : Subring.center B} (he : IsIdempotentElem e) (he0 : e ≠ 0) (he1 : e ≠ 1) :
    ¬ IsUnboundedDerivedEquivalent R A B :=
  fun h ↦ not_isDerivedMoritaEquivalent_of_nontrivial_center_idempotent hA he he0 he1
    (isDerivedMoritaEquivalent_of_isUnboundedDerivedEquivalent h)

/-- Central idempotent connectedness obstructs bounded derived equivalence. -/
theorem not_isBoundedDerivedEquivalent_of_nontrivial_center_idempotent
    (hA : ∀ c : Subring.center A, IsIdempotentElem c → c = 0 ∨ c = 1)
    {e : Subring.center B} (he : IsIdempotentElem e) (he0 : e ≠ 0) (he1 : e ≠ 1) :
    ¬ IsBoundedDerivedEquivalent R A B :=
  fun h ↦ not_isDerivedMoritaEquivalent_of_nontrivial_center_idempotent hA he he0 he1
    (isDerivedMoritaEquivalent_of_isBoundedDerivedEquivalent h)

/-- Central idempotent connectedness obstructs bounded finitely generated derived equivalence. -/
theorem not_isBoundedFgDerivedEquivalent_of_nontrivial_center_idempotent
    [IsNoetherianRing A] [IsNoetherianRing B]
    (hA : ∀ c : Subring.center A, IsIdempotentElem c → c = 0 ∨ c = 1)
    {e : Subring.center B} (he : IsIdempotentElem e) (he0 : e ≠ 0) (he1 : e ≠ 1) :
    ¬ IsBoundedFgDerivedEquivalent R A B :=
  fun h ↦ not_isDerivedMoritaEquivalent_of_nontrivial_center_idempotent hA he he0 he1
    (isDerivedMoritaEquivalent_of_isBoundedFgDerivedEquivalent h)
end InvariantTransfers

/-- Product obstruction at the `D^b_{fg}` level: if `Z(A)` has only trivial idempotents and
`B₁, B₂` are nontrivial left Noetherian `R`-algebras, then
`¬ IsBoundedFgDerivedEquivalent R A (B₁ × B₂)`. -/
theorem not_isBoundedFgDerivedEquivalent_prod
    {R : Type w} [CommRing R] {A : Type u} [Ring A] [Algebra R A] [IsNoetherianRing A]
    {B₁ B₂ : Type u} [Ring B₁] [Algebra R B₁] [Nontrivial B₁] [IsNoetherianRing B₁]
    [Ring B₂] [Algebra R B₂] [Nontrivial B₂] [IsNoetherianRing B₂]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)]
    [HasDerivedCategory.{w₂} (ModuleCat.{u} (B₁ × B₂))]
    (hA : ∀ c : Subring.center A, IsIdempotentElem c → c = 0 ∨ c = 1) :
    ¬ IsBoundedFgDerivedEquivalent R A (B₁ × B₂) :=
  fun h ↦ not_isDerivedMoritaEquivalent_prod hA
    (isDerivedMoritaEquivalent_of_isBoundedFgDerivedEquivalent h)

/-- Over any field `K`, `T₂(K)` and `K × K` are not bounded fg derived equivalent over `K`. -/
theorem not_isBoundedFgDerivedEquivalent_upperTriangularTwo_prod
    (K : Type u) [Field K]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} (UpperTriangularTwo K))]
    [HasDerivedCategory.{w₂} (ModuleCat.{u} (K × K))] :
    ¬ IsBoundedFgDerivedEquivalent K (UpperTriangularTwo K) (K × K) :=
  fun h ↦ not_isDerivedMoritaEquivalent_upperTriangularTwo_prod K
    (isDerivedMoritaEquivalent_of_isBoundedFgDerivedEquivalent h)

/-- `ℤ` and `ℤ × ℤ` are not bounded finitely generated derived equivalent over `ℤ`. -/
theorem not_isBoundedFgDerivedEquivalent_int_prod_int
    [HasDerivedCategory.{w₁} (ModuleCat.{0} ℤ)]
    [HasDerivedCategory.{w₂} (ModuleCat.{0} (ℤ × ℤ))] :
    ¬ IsBoundedFgDerivedEquivalent ℤ ℤ (ℤ × ℤ) :=
  fun h ↦ not_isDerivedMoritaEquivalent_int_prod_int
    (isDerivedMoritaEquivalent_of_isBoundedFgDerivedEquivalent h)

/-- **Eight-Way Division-Ring Derived Rigidity (`List.TFAE`)**:
over any commutative ring `R`, `K^b(proj)`, `Perf`, `D^b(Mod)`, `D(Mod)`, `D^b_{fg}(Mod)`,
classical Morita equivalence, `R`-algebra isomorphism, and tilting existence are equivalent for
division rings `D` and `E`. -/
theorem tfae_divisionRing_allDerivedEquivalences
    (R : Type w) [CommRing R] (D E : Type u) [DivisionRing D] [Algebra R D]
    [DivisionRing E] [Algebra R E]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} D)] [HasDerivedCategory.{w₂} (ModuleCat.{u} E)] :
    List.TFAE
      [ IsDerivedMoritaEquivalent R D E,
        ∃ (e : ObjectProperty.FullSubcategory (DerivedDeRham.IsPerfect D) ≌
            ObjectProperty.FullSubcategory (DerivedDeRham.IsPerfect E))
          (cs : e.functor.CommShift ℤ),
          (let _ := cs; e.functor.IsTriangulated) ∧ e.functor.Linear R,
        IsBoundedDerivedEquivalent R D E,
        IsUnboundedDerivedEquivalent R D E,
        IsBoundedFgDerivedEquivalent R D E,
        IsMoritaEquivalent R D E,
        Nonempty (D ≃ₐ[R] E),
        ∃ T : HomotopyCategory.Bounded (finiteProjectiveModules E).FullSubcategory,
          IsTilting T ∧ Nonempty (D ≃ₐ[R] (End T)ᵐᵒᵖ) ] := by
  tfae_have 1 ↔ 2 := isDerivedMoritaEquivalent_iff_exists_perfect_equiv
  tfae_have 3 ↔ 1 := isBoundedDerivedEquivalent_iff_isDerivedMoritaEquivalent
  tfae_have 4 ↔ 1 := isUnboundedDerivedEquivalent_iff_isDerivedMoritaEquivalent
  tfae_have 5 ↔ 1 := isBoundedFgDerivedEquivalent_iff_isDerivedMoritaEquivalent
  tfae_have 1 ↔ 6 := isDerivedMoritaEquivalent_iff_isMoritaEquivalent_of_divisionRing
  tfae_have 1 ↔ 7 := isDerivedMoritaEquivalent_iff_nonempty_algEquiv_of_divisionRing
  tfae_have 1 ↔ 8 := isDerivedMoritaEquivalent_iff_exists_tilting
  tfae_finish

/-! ### Part 4: Rickard's Center Invariance Theorem & Commutative Derived Morita Rigidity -/

section CenterInvariance

@[instance_reducible]
private def algebraOfSubringCenter (A : Type u) [Ring A] : Algebra (Subring.center A) A where
  algebraMap := (Subring.center A).subtype
  commutes' z a := (Subring.mem_center_iff.mp z.property a).symm
  smul_def' _ _ := rfl

private lemma algebraMap_end_eq_subringCenter_apply
    {Z : Type w} [CommRing Z] {A : Type u} [Ring A] [Algebra Z A]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory) (z : Z) :
    algebraMap Z (End T) z =
      (subringCenterToBoundedProjectiveEndCenterRingHom A T
        ⟨algebraMap Z A z, Subring.mem_center_iff.mpr fun a ↦ (Algebra.commutes z a).symm⟩ :
        End T) := by
  apply End.ext
  rw [subringCenterToBoundedProjectiveEndCenterRingHom_coe_apply_asHom,
    centerToBoundedProjectiveCatCenterRingHom_apply_app, Algebra.algebraMap_eq_smul_one,
    End.smul_asHom, End.one_asHom]
  apply ObjectProperty.hom_ext
  let c : Subring.center A :=
    ⟨algebraMap Z A z, Subring.mem_center_iff.mpr fun a ↦ (Algebra.commutes z a).symm⟩
  change z • (HomotopyCategory.quotient _ _).map (𝟙 T.obj.as) =
    c • (HomotopyCategory.quotient _ _).map (𝟙 T.obj.as)
  have hcm : z • 𝟙 T.obj.as = c • 𝟙 T.obj.as := by
    apply HomologicalComplex.hom_ext; intro n; apply ObjectProperty.hom_ext
    exact ModuleCat.hom_ext <| LinearMap.ext fun x ↦ (algebraMap_smul A z x).symm
  rw [← CategoryTheory.Functor.map_smul, ← CategoryTheory.Functor.map_smul, hcm]

private lemma algebraMap_endOp_eq_op_subringCenter_apply
    {Z : Type w} [CommRing Z] {A : Type u} [Ring A] [Algebra Z A]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory) (z : Z) :
    algebraMap Z (End T)ᵐᵒᵖ z =
      MulOpposite.op (subringCenterToBoundedProjectiveEndCenterRingHom A T
        ⟨algebraMap Z A z, Subring.mem_center_iff.mpr fun a ↦ (Algebra.commutes z a).symm⟩ :
        End T) :=
  MulOpposite.unop_injective (by simpa using algebraMap_end_eq_subringCenter_apply T z)

/-- **Rickard's Center Invariance (Injectivity)**: for any associative unital ring `A` and any
tilting complex `T ∈ K^b(proj-A)`, `Subring.center A →+* Subring.center (End T)` is injective. -/
theorem subringCenterToBoundedProjectiveEndCenterRingHom_injective
    {A : Type u} [Ring A]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory)
    (hT : IsTilting T) :
    Function.Injective (subringCenterToBoundedProjectiveEndCenterRingHom A T) := by
  let Z := Subring.center A; let _ : Algebra Z A := algebraOfSubringCenter A
  obtain ⟨E⟩ := rickardKeller_derivedEquivalence_of_tilting Z T hT
    (AlgEquiv.refl : (End T)ᵐᵒᵖ ≃ₐ[Z] (End T)ᵐᵒᵖ)
  let S := E.symm.tiltingObj; let ψ : A ≃ₐ[Z] (End S)ᵐᵒᵖ := E.symm.endOpAlgEquiv
  intro z₁ z₂ hz
  have hB : algebraMap Z (End T)ᵐᵒᵖ z₁ = algebraMap Z (End T)ᵐᵒᵖ z₂ := by
    rw [algebraMap_endOp_eq_op_subringCenter_apply T z₁,
      algebraMap_endOp_eq_op_subringCenter_apply T z₂]
    exact congrArg (fun u : Subring.center (End T) ↦ MulOpposite.op (u : End T)) hz
  have hS : algebraMap Z (End S)ᵐᵒᵖ z₁ = algebraMap Z (End S)ᵐᵒᵖ z₂ := by
    rw [algebraMap_endOp_eq_op_subringCenter_apply S z₁,
      algebraMap_endOp_eq_op_subringCenter_apply S z₂]
    have hc : (⟨algebraMap Z (End T)ᵐᵒᵖ z₁,
        Subring.mem_center_iff.mpr fun x ↦ (Algebra.commutes z₁ x).symm⟩ :
        Subring.center (End T)ᵐᵒᵖ) =
      ⟨algebraMap Z (End T)ᵐᵒᵖ z₂,
        Subring.mem_center_iff.mpr fun x ↦ (Algebra.commutes z₂ x).symm⟩ := Subtype.ext hB
    rw [hc]
  have hψ : ψ z₁.val = ψ z₂.val := by
    change ψ (algebraMap Z A z₁) = ψ (algebraMap Z A z₂); rw [ψ.commutes, ψ.commutes, hS]
  exact Subtype.ext (ψ.injective hψ)

/-- **Rickard's Center Invariance (Bijectivity)**: for any associative unital ring `A` and any
tilting complex `T ∈ K^b(proj-A)`, `Subring.center A →+* Subring.center (End T)` is bijective. -/
theorem subringCenterToBoundedProjectiveEndCenterRingHom_bijective
    {A : Type u} [Ring A]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory)
    (hT : IsTilting T) :
    Function.Bijective (subringCenterToBoundedProjectiveEndCenterRingHom A T) := by
  refine ⟨subringCenterToBoundedProjectiveEndCenterRingHom_injective T hT, ?_⟩
  let Z := Subring.center A; let _ : Algebra Z A := algebraOfSubringCenter A
  obtain ⟨E⟩ := rickardKeller_derivedEquivalence_of_tilting Z T hT
    (AlgEquiv.refl : (End T)ᵐᵒᵖ ≃ₐ[Z] (End T)ᵐᵒᵖ)
  let S := E.symm.tiltingObj; have hS_tilt : IsTilting S := E.symm.isTilting_tiltingObj
  let ψ : A ≃ₐ[Z] (End S)ᵐᵒᵖ := E.symm.endOpAlgEquiv
  intro w
  let wB : Subring.center (End T)ᵐᵒᵖ := ⟨MulOpposite.op w.val, Subring.mem_center_iff.mpr fun g ↦
    MulOpposite.unop_injective (by
      simpa [MulOpposite.unop_mul] using (Subring.mem_center_iff.mp w.property g.unop).symm)⟩
  let fS : Subring.center (End S) :=
    subringCenterToBoundedProjectiveEndCenterRingHom (End T)ᵐᵒᵖ S wB
  let a : A := ψ.symm (MulOpposite.op fS.val)
  have ha_mem : a ∈ Subring.center A := Subring.mem_center_iff.mpr fun x ↦ by
    apply ψ.injective; apply MulOpposite.unop_injective
    have hψa : (ψ a).unop = fS.val := by simp [a]
    rw [map_mul, map_mul, MulOpposite.unop_mul, MulOpposite.unop_mul, hψa]
    exact (Subring.mem_center_iff.mp fS.property (ψ x).unop).symm
  let z : Z := ⟨a, ha_mem⟩
  let zB : Subring.center (End T)ᵐᵒᵖ :=
    ⟨algebraMap Z (End T)ᵐᵒᵖ z, Subring.mem_center_iff.mpr fun g ↦ (Algebra.commutes z g).symm⟩
  have hφS_eq : subringCenterToBoundedProjectiveEndCenterRingHom (End T)ᵐᵒᵖ S zB = fS := by
    apply Subtype.ext; apply MulOpposite.op_injective
    have h1 : MulOpposite.op
        (subringCenterToBoundedProjectiveEndCenterRingHom (End T)ᵐᵒᵖ S zB : End S) =
        algebraMap Z (End S)ᵐᵒᵖ z := (algebraMap_endOp_eq_op_subringCenter_apply S z).symm
    rw [h1, ← ψ.commutes z]; exact ψ.apply_symm_apply (MulOpposite.op fS.val)
  have hzB : zB = wB :=
    subringCenterToBoundedProjectiveEndCenterRingHom_injective S hS_tilt hφS_eq
  have hval : algebraMap Z (End T)ᵐᵒᵖ z = MulOpposite.op w.val := congrArg Subtype.val hzB
  rw [algebraMap_endOp_eq_op_subringCenter_apply] at hval
  exact ⟨z, Subtype.ext (MulOpposite.op_injective hval)⟩

/-- **Rickard's Center Invariance (`R`-Algebra Version)**: `Z(A) →ₐ[R] Z(End T)` is bijective. -/
theorem centerToBoundedProjectiveEndCenterAlgHom_bijective
    (R : Type w) [CommSemiring R] (A : Type u) [Ring A] [Algebra R A]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory)
    (hT : IsTilting T) : Function.Bijective (centerToBoundedProjectiveEndCenterAlgHom R A T) := by
  have hbij := subringCenterToBoundedProjectiveEndCenterRingHom_bijective T hT
  refine ⟨fun z₁ z₂ h ↦ Subtype.ext (congrArg Subtype.val (hbij.1 (Subtype.ext
    (congrArg Subtype.val h)))), fun w ↦ ?_⟩
  obtain ⟨z, hz⟩ := hbij.2 ⟨w.val, Subring.mem_center_iff.mpr fun g ↦
    Subalgebra.mem_center_iff.mp w.property g⟩
  exact ⟨⟨z.val, Subalgebra.mem_center_iff.mpr fun a ↦ Subring.mem_center_iff.mp z.property a⟩,
    Subtype.ext (congrArg Subtype.val hz)⟩

/-- Canonical `R`-algebra isomorphism `Z(A) ≃ₐ[R] Z(End T)` for any tilting `T ∈ K^b(proj-A)`. -/
noncomputable def centerToBoundedProjectiveEndCenterAlgEquiv
    (R : Type w) [CommSemiring R] (A : Type u) [Ring A] [Algebra R A]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory)
    (hT : IsTilting T) : Subalgebra.center R A ≃ₐ[R] Subalgebra.center R (End T) :=
  AlgEquiv.ofBijective (centerToBoundedProjectiveEndCenterAlgHom R A T)
    (centerToBoundedProjectiveEndCenterAlgHom_bijective R A T hT)

/-- Evaluation formula for `centerToBoundedProjectiveEndCenterAlgEquiv`. -/
theorem centerToBoundedProjectiveEndCenterAlgEquiv_apply
    (R : Type w) [CommSemiring R] (A : Type u) [Ring A] [Algebra R A]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory)
    (hT : IsTilting T) (z : Subalgebra.center R A) :
    centerToBoundedProjectiveEndCenterAlgEquiv R A T hT z =
      centerToBoundedProjectiveEndCenterAlgHom R A T z := rfl

private def algEquivCenterOp {R : Type w} [CommSemiring R] {A : Type u} [Ring A] [Algebra R A]
    {Γ : Type u'} [Ring Γ] [Algebra R Γ] (e : A ≃ₐ[R] Γᵐᵒᵖ) :
    Subalgebra.center R A ≃ₐ[R] Subalgebra.center R Γ where
  toFun z := ⟨(e z.val).unop, Subalgebra.mem_center_iff.mpr fun g ↦ by
    have h := congrArg MulOpposite.unop (congrArg e
      (Subalgebra.mem_center_iff.mp z.property (e.symm (MulOpposite.op g))))
    simpa [map_mul, MulOpposite.unop_mul] using h.symm⟩
  invFun f := ⟨e.symm (MulOpposite.op f.val), Subalgebra.mem_center_iff.mpr fun a ↦ by
    apply e.injective; apply MulOpposite.unop_injective
    simpa [map_mul, MulOpposite.unop_mul] using
      (Subalgebra.mem_center_iff.mp f.property (e a).unop).symm⟩
  left_inv z := Subtype.ext (by simp)
  right_inv f := Subtype.ext (by simp)
  map_mul' z₁ z₂ := Subtype.ext (by
    have h := congrArg MulOpposite.unop (map_mul e z₁.val z₂.val)
    rw [MulOpposite.unop_mul] at h
    have hc : (e z₂.val).unop * (e z₁.val).unop = (e z₁.val).unop * (e z₂.val).unop := by
      simpa [map_mul, MulOpposite.unop_mul] using congrArg MulOpposite.unop
        (congrArg e (Subalgebra.mem_center_iff.mp z₂.property z₁.val))
    exact h.trans hc)
  map_add' z₁ z₂ := Subtype.ext (by simp [map_add])
  map_smul' r z := Subtype.ext (by
    change (e (r • z.val)).unop = r • (e z.val).unop
    rw [map_smul, MulOpposite.unop_smul])

end CenterInvariance
end TauCeti

namespace PaperLib.RingTheory.Morita
open TauCeti
section CenterInvariance
section CenterMorita
variable {R : Type w} [CommSemiring R] {A : Type u} [Ring A] [Algebra R A]
  {B : Type u'} [Ring B] [Algebra R B]

/-- Every derived Morita equivalence `E : DerivedMoritaEquivalence R A B` induces an `R`-algebra
isomorphism of centers `Subalgebra.center R A ≃ₐ[R] Subalgebra.center R B`. -/
theorem DerivedMoritaEquivalence.nonempty_centerAlgEquiv
    (E : DerivedMoritaEquivalence R A B) :
    Nonempty (Subalgebra.center R A ≃ₐ[R] Subalgebra.center R B) :=
  ⟨(algEquivCenterOp E.endOpAlgEquiv).trans
    (centerToBoundedProjectiveEndCenterAlgEquiv R B E.tiltingObj E.isTilting_tiltingObj).symm⟩

/-- Every derived Morita equivalence `E : DerivedMoritaEquivalence R A B` induces a ring
isomorphism `Subring.center A ≃+* Subring.center B`. -/
theorem DerivedMoritaEquivalence.nonempty_subringCenterRingEquiv
    (E : DerivedMoritaEquivalence R A B) :
    Nonempty (Subring.center A ≃+* Subring.center B) := by
  obtain ⟨eC⟩ := E.nonempty_centerAlgEquiv
  exact ⟨{ toFun := fun z ↦ ⟨(eC ⟨z.val, Subalgebra.mem_center_iff.mpr fun a ↦
              Subring.mem_center_iff.mp z.property a⟩).val, Subring.mem_center_iff.mpr fun b ↦
              Subalgebra.mem_center_iff.mp (eC _).property b⟩
           invFun := fun z ↦ ⟨(eC.symm ⟨z.val, Subalgebra.mem_center_iff.mpr fun b ↦
              Subring.mem_center_iff.mp z.property b⟩).val, Subring.mem_center_iff.mpr fun a ↦
              Subalgebra.mem_center_iff.mp (eC.symm _).property a⟩
           left_inv := fun z ↦ Subtype.ext (congrArg Subtype.val (eC.symm_apply_apply _))
           right_inv := fun z ↦ Subtype.ext (congrArg Subtype.val (eC.apply_symm_apply _))
           map_mul' := fun _ _ ↦ Subtype.ext (congrArg Subtype.val (map_mul eC _ _))
           map_add' := fun _ _ ↦ Subtype.ext (congrArg Subtype.val (map_add eC _ _)) }⟩

/-- Derived Morita equivalent `R`-algebras have `R`-isomorphic centers. -/
theorem IsDerivedMoritaEquivalent.nonempty_centerAlgEquiv
    (h : IsDerivedMoritaEquivalent R A B) :
    Nonempty (Subalgebra.center R A ≃ₐ[R] Subalgebra.center R B) :=
  h.elim DerivedMoritaEquivalence.nonempty_centerAlgEquiv
end CenterMorita

section CenterDerivedLevels
variable {R : Type w} [CommRing R] {A B : Type u} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]

/-- Unbounded derived equivalent `R`-algebras have `R`-isomorphic centers. -/
theorem IsUnboundedDerivedEquivalent.nonempty_centerAlgEquiv
    (h : IsUnboundedDerivedEquivalent R A B) :
    Nonempty (Subalgebra.center R A ≃ₐ[R] Subalgebra.center R B) :=
  (isDerivedMoritaEquivalent_of_isUnboundedDerivedEquivalent h).nonempty_centerAlgEquiv

/-- Bounded derived equivalent `R`-algebras have `R`-isomorphic centers. -/
theorem IsBoundedDerivedEquivalent.nonempty_centerAlgEquiv
    (h : IsBoundedDerivedEquivalent R A B) :
    Nonempty (Subalgebra.center R A ≃ₐ[R] Subalgebra.center R B) :=
  (isDerivedMoritaEquivalent_of_isBoundedDerivedEquivalent h).nonempty_centerAlgEquiv

/-- Bounded fg derived equivalent left Noetherian `R`-algebras have `R`-isomorphic centers. -/
theorem IsBoundedFgDerivedEquivalent.nonempty_centerAlgEquiv
    [IsNoetherianRing A] [IsNoetherianRing B] (h : IsBoundedFgDerivedEquivalent R A B) :
    Nonempty (Subalgebra.center R A ≃ₐ[R] Subalgebra.center R B) :=
  (isDerivedMoritaEquivalent_of_isBoundedFgDerivedEquivalent h).nonempty_centerAlgEquiv
end CenterDerivedLevels
end CenterInvariance
end PaperLib.RingTheory.Morita

namespace TauCeti
open PaperLib.RingTheory.Morita
section CenterInvariance

/-- **Commutative Derived Morita Rigidity**:
two commutative `R`-algebras `A` and `B` (in arbitrary universes, over any commutative semiring `R`)
are derived Morita equivalent over `R` if and only if they are isomorphic as `R`-algebras. -/
theorem isDerivedMoritaEquivalent_iff_nonempty_algEquiv_of_commRing
    {R : Type w} [CommSemiring R] {A : Type u} [CommRing A] [Algebra R A]
    {B : Type u'} [CommRing B] [Algebra R B] :
    IsDerivedMoritaEquivalent R A B ↔ Nonempty (A ≃ₐ[R] B) := by
  constructor
  · intro h; obtain ⟨eZ⟩ := h.nonempty_centerAlgEquiv
    let eA : A ≃ₐ[R] Subalgebra.center R A := (AlgEquiv.ofBijective (Subalgebra.center R A).val
      ⟨Subtype.val_injective, fun a ↦ ⟨⟨a, Subalgebra.mem_center_iff.mpr fun x ↦ mul_comm x a⟩,
        rfl⟩⟩).symm
    let eB : Subalgebra.center R B ≃ₐ[R] B := AlgEquiv.ofBijective (Subalgebra.center R B).val
      ⟨Subtype.val_injective, fun b ↦ ⟨⟨b, Subalgebra.mem_center_iff.mpr fun x ↦ mul_comm x b⟩,
        rfl⟩⟩
    exact ⟨(eA.trans eZ).trans eB⟩
  · rintro ⟨f⟩; exact IsDerivedMoritaEquivalent.of_algEquiv f

/-- **Six-Way Commutative Derived Morita Rigidity (`List.TFAE`)**:
unites `K^b(proj)`, `D^b(Mod)`, `D(Mod)`, classical Morita equivalence, `R`-algebra isomorphism,
and tilting existence for commutative `R`-algebras. -/
theorem tfae_commRing_derivedMorita (R : Type w) [CommRing R]
    (A B : Type u) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)] :
    List.TFAE
      [ IsDerivedMoritaEquivalent R A B,
        IsBoundedDerivedEquivalent R A B,
        IsUnboundedDerivedEquivalent R A B,
        IsMoritaEquivalent R A B,
        Nonempty (A ≃ₐ[R] B),
        ∃ T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory,
          IsTilting T ∧ Nonempty (A ≃ₐ[R] (End T)ᵐᵒᵖ) ] := by
  tfae_have 2 ↔ 1 := isBoundedDerivedEquivalent_iff_isDerivedMoritaEquivalent
  tfae_have 3 ↔ 1 := isUnboundedDerivedEquivalent_iff_isDerivedMoritaEquivalent
  tfae_have 4 → 1 := IsMoritaEquivalent.isDerivedMoritaEquivalent
  tfae_have 5 → 4 := fun ⟨f⟩ ↦ ⟨⟨MoritaEquivalence.ofAlgEquiv f⟩⟩
  tfae_have 1 ↔ 5 := isDerivedMoritaEquivalent_iff_nonempty_algEquiv_of_commRing
  tfae_have 1 ↔ 6 := isDerivedMoritaEquivalent_iff_exists_tilting
  tfae_finish

/-- **Seven-Way Commutative Noetherian Derived Morita Rigidity (`List.TFAE`)**:
adds `IsBoundedFgDerivedEquivalent R A B` for commutative Noetherian `R`-algebras. -/
theorem tfae_commRing_derivedMorita_noetherian (R : Type w) [CommRing R]
    (A B : Type u) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)] :
    List.TFAE
      [ IsDerivedMoritaEquivalent R A B,
        IsBoundedDerivedEquivalent R A B,
        IsUnboundedDerivedEquivalent R A B,
        IsBoundedFgDerivedEquivalent R A B,
        IsMoritaEquivalent R A B,
        Nonempty (A ≃ₐ[R] B),
        ∃ T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory,
          IsTilting T ∧ Nonempty (A ≃ₐ[R] (End T)ᵐᵒᵖ) ] := by
  tfae_have 2 ↔ 1 := isBoundedDerivedEquivalent_iff_isDerivedMoritaEquivalent
  tfae_have 3 ↔ 1 := isUnboundedDerivedEquivalent_iff_isDerivedMoritaEquivalent
  tfae_have 4 ↔ 1 := isBoundedFgDerivedEquivalent_iff_isDerivedMoritaEquivalent
  tfae_have 5 → 1 := IsMoritaEquivalent.isDerivedMoritaEquivalent
  tfae_have 6 → 5 := fun ⟨f⟩ ↦ ⟨⟨MoritaEquivalence.ofAlgEquiv f⟩⟩
  tfae_have 1 ↔ 6 := isDerivedMoritaEquivalent_iff_nonempty_algEquiv_of_commRing
  tfae_have 1 ↔ 7 := isDerivedMoritaEquivalent_iff_exists_tilting
  tfae_finish

/-- Concrete separation witness from commutative rigidity: `ℤ` and `ℚ` are not derived Morita
equivalent over `ℤ` (despite sharing isomorphic projective `K₀` groups and connected centers). -/
theorem not_isDerivedMoritaEquivalent_int_rat :
    ¬ IsDerivedMoritaEquivalent ℤ ℤ ℚ := by
  rw [isDerivedMoritaEquivalent_iff_nonempty_algEquiv_of_commRing]; rintro ⟨e⟩
  have h2 : (2 : ℤ) * e.symm (2 : ℚ)⁻¹ = 1 := by
    apply e.injective
    rw [map_mul, map_one, show e 2 = (2 : ℚ) from map_ofNat e 2, e.apply_symm_apply]; norm_num
  omega

end CenterInvariance

/-! ### Part 5: Unmarked Center-Sharpness Counterexamples (under standard Lean axioms) -/

section StandardAxiomsCenterSharpness

/-- **Center-Sharpness Witness 1 (Silting Fails Surjectivity, under standard Lean axioms)**:
over any field `K`, for the strictly silting complex `S = P₁[-1] ⊕ P₂[0] ∈ K^b(proj-T₂(K))`, the
central scalar action `Z(T₂(K)) → Z(End S)` is **not surjective** (`Z(T₂(K)) ≃ₐ[K] K` while
`Z(End S) ≃ₐ[K] K × K` contains a nontrivial central idempotent). -/
theorem not_surjective_centerToBoundedProjectiveEndCenterAlgHom_strictlySilting
    (K : Type u) [Field K] :
    ¬ Function.Surjective
      (centerToBoundedProjectiveEndCenterAlgHom K (UpperTriangularTwo K)
        (strictlySiltingComplex K)) := by
  intro hsurj; let eEnd := strictlySiltingEndOpAlgEquiv K
  let w : Subalgebra.center K (End (strictlySiltingComplex K)) :=
    ⟨(eEnd (1, 0)).unop, Subalgebra.mem_center_iff.mpr fun g ↦ by
      have h := congrArg MulOpposite.unop (congrArg eEnd
        (mul_comm (1, 0) (eEnd.symm (MulOpposite.op g))))
      simpa [map_mul, MulOpposite.unop_mul] using h⟩
  obtain ⟨z, hz⟩ := hsurj w
  let c : K := (upperTriangularTwoCenterAlgEquiv K).symm
    ⟨z.val, Subring.mem_center_iff.mpr fun a ↦ Subalgebra.mem_center_iff.mp z.property a⟩
  have hz_alg : z = algebraMap K (Subalgebra.center K (UpperTriangularTwo K)) c :=
    Subtype.ext (congrArg Subtype.val ((upperTriangularTwoCenterAlgEquiv K).apply_symm_apply
      ⟨z.val, Subring.mem_center_iff.mpr fun a ↦ Subalgebra.mem_center_iff.mp z.property a⟩)).symm
  have hval : (eEnd (c, c)).unop = (eEnd (1, 0)).unop := by
    have hcc : (c, c) = algebraMap K (K × K) c := rfl
    rw [hcc, AlgEquiv.commutes]
    have h1 := congrArg Subtype.val hz; rw [hz_alg, AlgHom.commutes] at h1; exact h1
  have hpair : (c, c) = ((1 : K), (0 : K)) := eEnd.injective (MulOpposite.unop_injective hval)
  exact one_ne_zero ((congrArg Prod.fst hpair).symm.trans (congrArg Prod.snd hpair))

/-- **standard Lean axioms Center-Sharpness Witness 2 (Non-Generating Pretilting Fails
Injectivity)**:
over any field `K`, the degree-zero complex `P := (K × {0})[0] ∈ K^b(proj-(K × K))` is nonzero and
pretilting with `K ≃ₐ[K] (End P)ᵐᵒᵖ`, yet `¬ IsTilting P`,
`¬ IsDerivedMoritaEquivalent K K (K × K)`, and `Z(K × K) → Z(End P)` is **not injective**. -/
theorem not_injective_centerToBoundedProjectiveEndCenterAlgHom_prodFstProj
    (K : Type u) [Field K] :
    ∃ P : HomotopyCategory.Bounded (finiteProjectiveModules (K × K)).FullSubcategory,
      ¬ IsZero P ∧ IsPretilting P ∧ ¬ IsTilting P ∧ Nonempty (K ≃ₐ[K] (End P)ᵐᵒᵖ) ∧
        ¬ IsDerivedMoritaEquivalent K K (K × K) ∧
        ¬ Function.Injective (centerToBoundedProjectiveEndCenterAlgHom K (K × K) P) := by
  let I : Submodule (K × K) (K × K) :=
    { carrier := {p | p.2 = 0}
      add_mem' := fun {a b} ha hb ↦ by change a.2 + b.2 = 0; rw [ha, hb, add_zero]
      zero_mem' := rfl
      smul_mem' := fun c {x} hx ↦ by change c.2 * x.2 = 0; rw [hx, mul_zero] }
  let r : (K × K) →ₗ[K × K] I :=
    { toFun := fun p ↦ ⟨(p.1, 0), rfl⟩
      map_add' := fun _ _ ↦ Subtype.ext (by ext <;> simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext <;> simp) }
  have hri : r.comp I.subtype = LinearMap.id :=
    LinearMap.ext fun x ↦ Subtype.ext (Prod.ext rfl x.property.symm)
  let M : (finiteProjectiveModules (K × K)).FullSubcategory :=
    ⟨ModuleCat.of (K × K) I, finiteProjectiveModules_iff.mpr
      ⟨Module.Finite.of_surjective r fun x ↦ ⟨x.val, Subtype.ext (Prod.ext rfl x.property.symm)⟩,
       Module.Projective.of_split I.subtype r hri⟩⟩
  let S₀ := HomotopyCategory.Bounded.singleFunctor
    (finiteProjectiveModules (K × K)).FullSubcategory 0
  let P := S₀.obj M
  have hM_nz : ¬ IsZero M := fun h0 ↦ one_ne_zero
    (congrArg (fun f : M ⟶ M ↦ (f.hom.hom ⟨(1, 0), rfl⟩).val.1) ((IsZero.iff_id_eq_zero M).mp h0))
  have hP_nz : ¬ IsZero P := fun h0 ↦ hM_nz ((IsZero.iff_id_eq_zero M).mpr (S₀.map_injective (by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero,
      (IsZero.iff_id_eq_zero P).mp h0])))
  have hpre : IsPretilting P := by
    rw [← isPretilting_map_iff (HomotopyCategory.Bounded.ι _)]
    exact (isPretilting_iff_of_iso ((HomotopyCategory.Bounded.singleFunctorCompιIso _ 0).app M)).mpr
      (HomotopyCategory.isPretilting_singleFunctor_obj M 0)
  have endM_ext : ∀ {f g : End M}, (∀ x : I, f.asHom.hom.hom x = g.asHom.hom.hom x) → f = g :=
    fun h ↦ End.ext (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext h)))
  let eEndM : K ≃ₐ[K] End M :=
    { toFun := fun c ↦ End.of (ObjectProperty.homMk (X := M) (Y := M) (ModuleCat.ofHom
        { toFun := fun x ↦ ⟨(c * x.val.1, 0), rfl⟩
          map_add' := fun x y ↦
            Subtype.ext (Prod.ext (mul_add c x.val.1 y.val.1) (add_zero 0).symm)
          map_smul' := fun a x ↦ Subtype.ext (Prod.ext (by
            change c * (a.1 * x.val.1) = a.1 * (c * x.val.1); ring) (mul_zero a.2).symm) }))
      invFun := fun f ↦ (f.asHom.hom.hom ⟨(1, 0), rfl⟩).val.1
      left_inv := fun c ↦ by change c * 1 = c; exact mul_one c
      right_inv := fun f ↦ endM_ext fun x ↦ by
        let u : K × K := (x.val.1, 0)
        have hx : x = u • (⟨(1, 0), rfl⟩ : I) := Subtype.ext (Prod.ext (mul_one x.val.1).symm
          (by change x.val.2 = 0 * 0; rw [x.property, mul_zero]))
        conv_rhs => rw [hx, map_smul]
        exact Subtype.ext (Prod.ext (mul_comm _ _)
          (by change (0 : K) = 0 * (f.asHom.hom.hom ⟨(1, 0), rfl⟩).val.2; rw [zero_mul]))
      map_mul' := fun a b ↦ endM_ext fun x ↦ Subtype.ext (Prod.ext (mul_assoc a b x.val.1) rfl)
      map_add' := fun a b ↦ endM_ext fun x ↦
        Subtype.ext (Prod.ext (add_mul a b x.val.1) (add_zero 0).symm)
      map_smul' := fun c a ↦ endM_ext fun x ↦
        Subtype.ext (Prod.ext (mul_assoc c a x.val.1) (mul_zero c).symm) }
  let eEndS₀ : End M ≃ₐ[K] End P := AlgEquiv.ofBijective (S₀.mapEndAlgHom K M)
    ((S₀.mapEndAlgHom_bijective_iff K M).mpr ⟨S₀.map_injective, S₀.map_surjective⟩)
  let eOpK : K ≃ₐ[K] Kᵐᵒᵖ :=
    { toFun := MulOpposite.op, invFun := MulOpposite.unop, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_mul' := fun a b ↦ by rw [mul_comm, MulOpposite.op_mul],
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let eEnd : K ≃ₐ[K] (End P)ᵐᵒᵖ := eOpK.trans (AlgEquiv.op (eEndM.trans eEndS₀))
  have hnot_tilt : ¬ IsTilting P :=
    fun hT ↦ not_exists_tilting_prod_self_to_field K ⟨P, hT, ⟨eEnd.toRingEquiv⟩⟩
  have hnot_eqv : ¬ IsDerivedMoritaEquivalent K K (K × K) :=
    not_isDerivedMoritaEquivalent_prod fun c hc ↦ by
      have hmul : c.val * c.val = c.val := congrArg Subtype.val hc.eq
      have hzero : c.val * (c.val - 1) = 0 := by rw [mul_sub, mul_one, hmul, sub_self]
      rcases mul_eq_zero.mp hzero with h0 | h1
      · exact Or.inl (Subtype.ext h0)
      · exact Or.inr (Subtype.ext (sub_eq_zero.mp h1))
  have hnot_inj : ¬ Function.Injective (centerToBoundedProjectiveEndCenterAlgHom K (K × K) P) := by
    intro hinj
    let z : Subalgebra.center K (K × K) :=
      ⟨(0, 1), Subalgebra.mem_center_iff.mpr fun p ↦ Prod.ext (mul_comm _ _) (mul_comm _ _)⟩
    have hz0 : centerToBoundedProjectiveEndCenterAlgHom K (K × K) P z = 0 := by
      apply Subtype.ext; apply End.ext
      rw [centerToBoundedProjectiveEndCenterAlgHom_coe_apply_asHom]
      let c : Subring.center (K × K) :=
        ⟨z.val, Subring.mem_center_iff.mpr fun a ↦ Subalgebra.mem_center_iff.mp z.property a⟩
      have happ := congrArg (fun η ↦ η.app M)
        (pullback_singleFunctor_centerToBoundedProjective (A := K × K) c)
      rw [← show S₀.map (((finiteProjectiveCatCenterRingEquiv (K × K)).symm c).app M) =
        (centerToBoundedProjectiveCatCenterRingHom (K × K) c).app P by
          rw [← happ, Functor.map_pullbackCatCenterRingHom_app]]
      have hM0 : ((finiteProjectiveCatCenterRingEquiv (K × K)).symm c).app M = 0 :=
        ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| LinearMap.ext fun x ↦
          Subtype.ext (Prod.ext (zero_mul x.val.1)
            (by change 1 * x.val.2 = 0; rw [x.property, mul_zero]))
      rw [hM0, CategoryTheory.Functor.map_zero]; rfl
    exact one_ne_zero (congrArg (fun u : Subalgebra.center K (K × K) ↦ u.val.2)
      (hinj (hz0.trans (map_zero _).symm)))
  exact ⟨P, hP_nz, hpre, hnot_tilt, ⟨eEnd⟩, hnot_eqv, hnot_inj⟩
end StandardAxiomsCenterSharpness
end TauCeti
