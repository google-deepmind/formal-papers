module

public import PaperLib.CategoryTheory.AInfinity.Transformation
public import TauCeti.CategoryTheory.AInfinity.Functor.QuasiEquivalence

import TauCeti.CategoryTheory.Graded.WordPathCochain

/-!
# Keller--Lyubashenko Homotopies of Parallel A-infinity Functors

Let `ℬ` and `𝒞` be nonunital `A∞` categories over a commutative ring `R`, and let `ℱ 𝒢 : ℬ ⟶ 𝒞`
be parallel `A∞` functors sharing an equality of object maps `hobj : ℱ.obj = 𝒢.obj`. Building on
`PaperLib.CategoryTheory.AInfinity.Transformation`, a **functor homotopy** `H : ℱ ⇒ 𝒢` along
`hobj` (`TauCeti.AInfinityFunctor.Homotopy`) is a Keller--Lyubashenko homotopy between the total
`A∞` morphisms `ℱ.toAInfinityHom` and `ℱ.toTargetHom hobj` whose suspended Taylor map is
word-path-compatible along `InducedQuiver.mk`.

This module develops the cochain correspondence, unary Hom chain-homotopy relation, horizontal
whiskering calculus, and cohomological and homotopy-category invariance of `A∞` functor homotopies:

1. **Cochain correspondence and unary Hom component**:
   `TauCeti.AInfinityFunctor.Homotopy.equivCochains` identifies functor homotopies `H : ℱ ⇒ 𝒢`
   bijectively with degree-`(-1)` path-compatible reduced natural transformations bounding
   `ℱ.barMapSubBarMapCochain hobj`, and `TauCeti.AInfinityFunctor.Homotopy.homComponent` restricts
   `H` on single morphisms to a degree-`(-1)` linear map `Hom_ℬ(X, Y) → Hom_𝒞(ℱ.obj X, ℱ.obj Y)`
   satisfying the chain-homotopy equation `Homotopy.map_sub_transportHom_map`.
2. **Reflexivity and horizontal whiskering**:
   `Homotopy.refl`, `Homotopy.ofEq`, pre-whiskering `Homotopy.compLeft` (via pullback of Taylor
   components along an arbitrary object map `E₀`), and post-whiskering `Homotopy.compRight`
   assemble functor homotopies under horizontal composition with `A∞` functors on both sides.
   We also export `TauCeti.AInfinityFunctor.Homotopy.totalHomMap_inducedHom_taylor`, comparing the
   Taylor map of `ℰ.inducedHom E₀` with `ℰ.toAInfinityHom.taylor` on composable words.
3. **Cohomological and `H⁰` invariance**:
   Homotopic parallel `A∞` functors induce equal maps on Hom cohomology in all degrees
   (`Homotopy.homCohomologyMap_eq_mk`, `Homotopy.homCohomologyMap_heq`) and on degree-zero Hom
   classes (`Homotopy.homClassMap_eq_mk`, `Homotopy.homClassMap_heq`), are simultaneously
   quasi-fully faithful (`Homotopy.isQuasiFullyFaithful_iff`), cohomologically unital
   (`Homotopy.isUnital_iff`), and quasi-equivalences (`Homotopy.isQuasiEquivalence_iff`), and
   induce strictly equal functors `H⁰(ℱ) = H⁰(𝒢)` on homotopy categories
   (`Homotopy.mapHomotopyCategory_eq`, `Homotopy.mapHomotopyCategoryIso`).

## Main declarations

* `TauCeti.AInfinityFunctor.Homotopy`: Keller--Lyubashenko homotopies between parallel `A∞`
  functors along `hobj : ℱ.obj = 𝒢.obj`.
* `TauCeti.AInfinityFunctor.Homotopy.equivCochains`: equivalence between `ℱ.Homotopy hobj` and
  degree-`(-1)` path-compatible reduced natural transformations bounding `barMapSubBarMapCochain`.
* `TauCeti.AInfinityFunctor.Homotopy.homComponent`,
  `TauCeti.AInfinityFunctor.Homotopy.homComponent_mem`,
  `TauCeti.AInfinityFunctor.Homotopy.map_sub_transportHom_map`: unary Hom component of degree `-1`
  and chain-homotopy identity `ℱ₁(f) - 𝒢₁(f) = d(H₁ f) + H₁(d f)`.
* `TauCeti.AInfinityFunctor.Homotopy.refl`, `TauCeti.AInfinityFunctor.Homotopy.ofEq`,
  `TauCeti.AInfinityFunctor.Homotopy.compLeft`, `TauCeti.AInfinityFunctor.Homotopy.compRight`:
  reflexive homotopies and pre- and post-whiskering with `A∞` functors.
* `TauCeti.AInfinityFunctor.Homotopy.homCohomologyMap_heq`,
  `TauCeti.AInfinityFunctor.Homotopy.homClassMap_heq`,
  `TauCeti.AInfinityFunctor.Homotopy.isQuasiFullyFaithful_iff`,
  `TauCeti.AInfinityFunctor.Homotopy.isUnital_iff`,
  `TauCeti.AInfinityFunctor.Homotopy.isQuasiEquivalence_iff`,
  `TauCeti.AInfinityFunctor.Homotopy.mapHomotopyCategory_eq`,
  `TauCeti.AInfinityFunctor.Homotopy.mapHomotopyCategoryIso`: cohomological and `H⁰` invariance.
-/

public section

open CategoryTheory
open scoped BigOperators DirectSum TensorProduct

namespace TauCeti

namespace AInfinityFunctor

section ParallelFunctors

open GradedLinearQuiver GradedLinearQuiver.InducedQuiver ReducedTensorWords

universe u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃ w

variable {R : Type w} [CommRing R]
  {B : Type u₀} [GradedLinearQuiver.{u₀, v₀, w} R B]
  {C : Type u₁} [GradedLinearQuiver.{u₁, v₁, w} R C]
  {D : Type u₂} [GradedLinearQuiver.{u₂, v₂, w} R D]
  {E : Type u₃} [GradedLinearQuiver.{u₃, v₃, w} R E]
  {𝒜 : AInfinityCategory R B} {ℬ : AInfinityCategory R C}
  {𝒞 : AInfinityCategory R D} {𝒟 : AInfinityCategory R E}

/-! ### Homotopies of parallel `A∞` functors, whiskering, and cohomological invariance -/

/-- A **Keller--Lyubashenko homotopy** `H : ℱ ⇒ 𝒢` between parallel `A∞` functors along an equality
of object maps `hobj : ℱ.obj = 𝒢.obj`: a homotopy between the `A∞` morphisms `ℱ.toAInfinityHom` and
`ℱ.toTargetHom hobj` whose suspended Taylor map is word-path-compatible along `InducedQuiver.mk`. -/
@[expose]
def Homotopy {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} (hobj : ℱ.obj = 𝒢.obj) : Type _ :=
  {h : AInfinityHom.Homotopy ℱ.toAInfinityHom (ℱ.toTargetHom hobj) //
    IsWordPathCompatible (InducedQuiver.mk (F := ℱ.obj)) h.taylor}

/-- Defining equality of `TauCeti.AInfinityFunctor.Homotopy`. -/
theorem Homotopy.def {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} (hobj : ℱ.obj = 𝒢.obj) :
    ℱ.Homotopy hobj =
      {h : AInfinityHom.Homotopy ℱ.toAInfinityHom (ℱ.toTargetHom hobj) //
        IsWordPathCompatible (InducedQuiver.mk (F := ℱ.obj)) h.taylor} :=
  (rfl)

namespace Homotopy

/-- The underlying `A∞` algebra morphism homotopy of a functor homotopy. -/
noncomputable def toHomHomotopy {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} {hobj : ℱ.obj = 𝒢.obj}
    (H : ℱ.Homotopy hobj) :
    AInfinityHom.Homotopy ℱ.toAInfinityHom (ℱ.toTargetHom hobj) :=
  H.val

/-- Defining equality of `Homotopy.toHomHomotopy`. -/
theorem toHomHomotopy_def {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} {hobj : ℱ.obj = 𝒢.obj}
    (H : ℱ.Homotopy hobj) : H.toHomHomotopy = H.val :=
  (rfl)

/-- The bar homotopy on reduced tensor words. -/
noncomputable def barHomotopy {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} {hobj : ℱ.obj = 𝒢.obj}
    (H : ℱ.Homotopy hobj) :
    ReducedTensorWords R (TotalHom R C) →ₗ[R]
      ReducedTensorWords R (TotalHom R (InducedQuiver D ℱ.obj)) :=
  H.val.barHomotopy

/-- Defining equality of `Homotopy.barHomotopy`. -/
theorem barHomotopy_def {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} {hobj : ℱ.obj = 𝒢.obj}
    (H : ℱ.Homotopy hobj) : H.barHomotopy = H.val.barHomotopy :=
  (rfl)

/-- The suspended Taylor map of a functor homotopy. -/
noncomputable def taylor {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} {hobj : ℱ.obj = 𝒢.obj}
    (H : ℱ.Homotopy hobj) :
    ReducedTensorWords R (TotalHom R C) →ₗ[R] TotalHom R (InducedQuiver D ℱ.obj) :=
  H.val.taylor

/-- Defining equality of `Homotopy.taylor`. -/
theorem taylor_def {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} {hobj : ℱ.obj = 𝒢.obj}
    (H : ℱ.Homotopy hobj) : H.taylor = H.val.taylor :=
  (rfl)

/-- The Taylor map of a functor homotopy is word-path-compatible along `InducedQuiver.mk`. -/
theorem isWordPathCompatible_taylor {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} {hobj : ℱ.obj = 𝒢.obj}
    (H : ℱ.Homotopy hobj) :
    IsWordPathCompatible (InducedQuiver.mk (F := ℱ.obj)) H.taylor :=
  H.property

/-- The Taylor map of a functor homotopy has suspended degree `-1`. -/
theorem isHomogeneous_taylor {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} {hobj : ℱ.obj = 𝒢.obj}
    (H : ℱ.Homotopy hobj) :
    LinearMap.IsHomogeneous H.taylor (gradedPiece (ℬ.grading.shift 1))
      ((𝒞.induced ℱ.obj).grading.shift 1).piece (-1) :=
  H.val.isHomogeneous_taylor

/-- Functor homotopies between the same parallel functors are determined by their Taylor maps. -/
@[ext]
theorem ext {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} {hobj : ℱ.obj = 𝒢.obj}
    {H₁ H₂ : ℱ.Homotopy hobj} (h : H₁.taylor = H₂.taylor) : H₁ = H₂ :=
  Subtype.ext (AInfinityHom.Homotopy.ext h)

private theorem bounding_diff_iff {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} {hobj : ℱ.obj = 𝒢.obj}
    (T : ℱ.reducedTransformationCochains hobj (-1)) :
    ℱ.reducedTransformationDifferential hobj (-1) T = ℱ.barMapSubBarMapCochain hobj ↔
      (AInfinityHom.reducedTransformationDifferential ℱ.toAInfinityHom (ℱ.toTargetHom hobj) (-1)
          T.val :
          ReducedTensorWords R (TotalHom R C) →ₗ[R]
            ReducedTensorWords R (TotalHom R (InducedQuiver D ℱ.obj))) =
        ℱ.toAInfinityHom.barMap - (ℱ.toTargetHom hobj).barMap := by
  rw [← Subtype.coe_inj, ← Subtype.coe_inj, coe_reducedTransformationDifferential,
    coe_barMapSubBarMapCochain]

/-- Equivalence identifying functor homotopies `H : ℱ ⇒ 𝒢` with degree-`(-1)` path-compatible
reduced natural transformations bounding `ℱ.barMapSubBarMapCochain hobj`. -/
noncomputable def equivCochains {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} (hobj : ℱ.obj = 𝒢.obj) :
    ℱ.Homotopy hobj ≃
      {T : ℱ.reducedTransformationCochains hobj (-1) //
        ℱ.reducedTransformationDifferential hobj (-1) T = ℱ.barMapSubBarMapCochain hobj} :=
  (AInfinityHom.Homotopy.equivCochains.subtypeEquiv
    (q := fun S ↦ S.val ∈ ℱ.reducedTransformationCochains hobj (-1)) fun h ↦ by
      rw [mem_reducedTransformationCochains_iff,
        AInfinityHom.reducedTransformationCochains.taylor_def,
        AInfinityHom.Homotopy.coe_equivCochains, ← AInfinityHom.Homotopy.taylor_def]).trans
    { toFun := fun S ↦ ⟨⟨S.val.val, S.property⟩,
        (bounding_diff_iff ⟨S.val.val, S.property⟩).2 S.val.property⟩
      invFun := fun T ↦ ⟨⟨T.val.val, (bounding_diff_iff T.val).1 T.property⟩, T.val.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The underlying linear map of the reduced transformation cochain `equivCochains hobj H` is
`H.barHomotopy`. -/
@[simp, grind =]
theorem coe_equivCochains {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} {hobj : ℱ.obj = 𝒢.obj}
    (H : ℱ.Homotopy hobj) :
    (((Homotopy.equivCochains hobj H).val :
        AInfinityHom.reducedTransformationCochains ℱ.toAInfinityHom (ℱ.toTargetHom hobj) (-1)) :
      ReducedTensorWords R (TotalHom R C) →ₗ[R]
        ReducedTensorWords R (TotalHom R (InducedQuiver D ℱ.obj))) =
      H.barHomotopy :=
  AInfinityHom.Homotopy.coe_equivCochains H.val

/-- The bar homotopy of `(equivCochains hobj).symm T` is the underlying linear map of `T`. -/
@[simp, grind =]
theorem barHomotopy_equivCochains_symm {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} {hobj : ℱ.obj = 𝒢.obj}
    (T : {T : ℱ.reducedTransformationCochains hobj (-1) //
      ℱ.reducedTransformationDifferential hobj (-1) T = ℱ.barMapSubBarMapCochain hobj}) :
    ((Homotopy.equivCochains hobj).symm T).barHomotopy =
      ((T.val :
          AInfinityHom.reducedTransformationCochains ℱ.toAInfinityHom (ℱ.toTargetHom hobj) (-1)) :
        ReducedTensorWords R (TotalHom R C) →ₗ[R]
          ReducedTensorWords R (TotalHom R (InducedQuiver D ℱ.obj))) := by
  rw [barHomotopy_def]
  exact AInfinityHom.Homotopy.barHomotopy_equivCochains_symm
    ⟨T.val.val, (bounding_diff_iff T.val).1 T.property⟩

/-! #### Unary Hom component and chain-homotopy relation -/

/-- The unary component `H₁ : Hom_ℬ(X, Y) → Hom_𝒞(ℱ.obj X, ℱ.obj Y)` of a functor homotopy. -/
noncomputable def homComponent {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} {hobj : ℱ.obj = 𝒢.obj}
    (H : ℱ.Homotopy hobj) (X Y : C) :
    homModule (R := R) X Y →ₗ[R] homModule (R := R) (ℱ.obj X) (ℱ.obj Y) :=
  homProjection (R := R) (C := InducedQuiver D ℱ.obj) ⟨X⟩ ⟨Y⟩ ∘ₗ
    H.val.linearHomotopy ∘ₗ homInclusion X Y

/-- Evaluation formula for the unary Hom component `H.homComponent X Y`. -/
theorem homComponent_apply {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} {hobj : ℱ.obj = 𝒢.obj}
    (H : ℱ.Homotopy hobj) (X Y : C) (f : homModule (R := R) X Y) :
    H.homComponent X Y f =
      homProjection (R := R) (C := InducedQuiver D ℱ.obj) ⟨X⟩ ⟨Y⟩
        (H.val.linearHomotopy (homInclusion X Y f)) :=
  (rfl)

/-- Including the unary Hom component of `H` into the induced total module recovers the linear
homotopy of the underlying `A∞` algebra homotopy. -/
@[simp, grind =]
theorem homInclusion_homComponent {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} {hobj : ℱ.obj = 𝒢.obj}
    (H : ℱ.Homotopy hobj) (X Y : C) (f : homModule (R := R) X Y) :
    homInclusion (R := R) (C := InducedQuiver D ℱ.obj) ⟨X⟩ ⟨Y⟩ (H.homComponent X Y f) =
      H.val.linearHomotopy (homInclusion X Y f) := by
  rw [homComponent_apply, AInfinityHom.Homotopy.linearHomotopy_apply]
  exact homInclusion_homProjection_of_mem_range
    (H.isWordPathCompatible_taylor.mem_range_of_mem_composableWords
      (ofLetter_mem_composableWords (LinearMap.mem_range_self _ f)))

/-- The unary component `H₁` lowers internal cohomological degree by `1`. -/
theorem homComponent_mem {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} {hobj : ℱ.obj = 𝒢.obj}
    (H : ℱ.Homotopy hobj) (X Y : C) {p : ℤ} {f : homModule (R := R) X Y}
    (hf : f ∈ (grading (R := R) X Y).piece p) :
    H.homComponent X Y f ∈ (grading (R := R) (ℱ.obj X) (ℱ.obj Y)).piece (p - 1) := by
  have ha : homInclusion X Y f ∈ ℬ.grading.piece p := by
    rwa [ℬ.grading_eq, homInclusion_mem_totalGrading_piece_iff]
  have hh := H.val.linearHomotopy_mem ha
  rwa [(𝒞.induced ℱ.obj).grading_eq, ← H.homInclusion_homComponent X Y f,
    homInclusion_mem_totalGrading_piece_iff] at hh

/-- **Arity-one chain-homotopy equation**: on each Hom module `Hom_ℬ(X, Y)`, the unary component
`H₁` is a chain homotopy between `ℱ.map X Y` and `𝒢.map X Y` (transported along `hobj`). -/
theorem map_sub_transportHom_map {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} {hobj : ℱ.obj = 𝒢.obj}
    (H : ℱ.Homotopy hobj) (X Y : C) (f : homModule (R := R) X Y) :
    ℱ.map X Y f - transportHom hobj X Y (𝒢.map X Y f) =
      𝒞.homDifferential (ℱ.obj X) (ℱ.obj Y) (H.homComponent X Y f) +
        H.homComponent X Y (ℬ.homDifferential X Y f) := by
  apply homInclusion_injective (C := InducedQuiver D ℱ.obj) ⟨X⟩ ⟨Y⟩
  rw [map_sub, map_add, ℱ.homInclusion_map, homInclusion_transportHom_map,
    ← AInfinityCategory.homDifferential_induced 𝒞 ℱ.obj ⟨X⟩ ⟨Y⟩,
    AInfinityCategory.homInclusion_homDifferential, AInfinityAlgebra.differential_apply,
    H.homInclusion_homComponent, H.homInclusion_homComponent,
    ℬ.homInclusion_homDifferential, AInfinityAlgebra.differential_apply]
  exact H.val.linearPart_sub_linearPart (homInclusion X Y f)

/-- Specialization of the chain-homotopy equation when `ℱ` and `𝒢` share the exact same object map
`F`. -/
theorem map_sub_map_of_rfl {F : C → D} {f g : AInfinityHom ℬ.toAInfinityAlgebra
    (𝒞.induced F).toAInfinityAlgebra} {hf hg}
    (H : (AInfinityFunctor.mk F f hf).Homotopy (𝒢 := AInfinityFunctor.mk F g hg) rfl)
    (X Y : C) (u : homModule (R := R) X Y) :
    (AInfinityFunctor.mk F f hf).map X Y u - (AInfinityFunctor.mk F g hg).map X Y u =
      𝒞.homDifferential (F X) (F Y) (H.homComponent X Y u) +
        H.homComponent X Y (ℬ.homDifferential X Y u) := by
  simpa using H.map_sub_transportHom_map X Y u

/-! #### Reflexivity, induced homotopies, and horizontal whiskering -/

/-- The reflexive zero homotopy `refl ℱ : ℱ ⇒ ℱ`. -/
@[expose]
noncomputable def refl (ℱ : AInfinityFunctor ℬ 𝒞) : ℱ.Homotopy (𝒢 := ℱ) rfl :=
  ⟨AInfinityHom.Homotopy.refl ℱ.toAInfinityHom, by
    change IsWordPathCompatible (InducedQuiver.mk (F := ℱ.obj))
      (AInfinityHom.Homotopy.taylor (AInfinityHom.Homotopy.refl ℱ.toAInfinityHom))
    rw [AInfinityHom.Homotopy.taylor_refl]
    exact ⟨fun _ ↦ zero_mem _, fun _ ↦ rfl⟩⟩

/-- The bar homotopy of `refl ℱ` is zero. -/
@[simp, grind =]
theorem barHomotopy_refl (ℱ : AInfinityFunctor ℬ 𝒞) :
    (refl ℱ).barHomotopy = 0 :=
  AInfinityHom.Homotopy.barHomotopy_refl ℱ.toAInfinityHom

/-- The Taylor map of `refl ℱ` is zero. -/
@[simp, grind =]
theorem taylor_refl (ℱ : AInfinityFunctor ℬ 𝒞) :
    (refl ℱ).taylor = 0 :=
  AInfinityHom.Homotopy.taylor_refl ℱ.toAInfinityHom

/-- The unary Hom component of `refl ℱ` is zero. -/
@[simp, grind =]
theorem homComponent_refl (ℱ : AInfinityFunctor ℬ 𝒞) (X Y : C) :
    (refl ℱ).homComponent X Y = 0 := by
  ext f
  rw [homComponent_apply, AInfinityHom.Homotopy.linearHomotopy_apply, ← taylor_def, taylor_refl,
    LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

/-- Equal `A∞` functors are connected by the zero homotopy along `congrArg obj`. -/
noncomputable def ofEq {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} (h : ℱ = 𝒢) :
    ℱ.Homotopy (congrArg AInfinityFunctor.obj h) :=
  h ▸ refl ℱ

/-- The homotopy `ofEq rfl` reduces to `refl ℱ`. -/
@[simp, grind =]
theorem ofEq_rfl (ℱ : AInfinityFunctor ℬ 𝒞) :
    ofEq (rfl : ℱ = ℱ) = refl ℱ :=
  (rfl)

private def IsComposablePairsLocal {α : Type*} {n : ℕ} (p : Fin n → α × α) : Prop :=
  ∀ i (h : i + 1 < n), (p ⟨i + 1, h⟩).2 = (p ⟨i, by omega⟩).1

private noncomputable def liftWordMapComponent {F : C → D} (E₀ : B → C)
    (t : ReducedTensorWords R (TotalHom R C) →ₗ[R] TotalHom R (InducedQuiver D F)) :
    (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ TotalHom R (InducedQuiver C E₀))
      (TotalHom R (InducedQuiver D (F ∘ E₀)))
  | 0 => 0
  | n + 1 => by
    classical
    exact MultilinearMap.fromDirectSumEquiv fun p ↦
      if IsComposablePairsLocal p then
        (homInclusion (R := R) (C := InducedQuiver D (F ∘ E₀))
            ⟨(p (Fin.last n)).1.obj⟩ ⟨(p 0).2.obj⟩ ∘ₗ
          homProjection (R := R) (C := InducedQuiver D F)
            ⟨E₀ (p (Fin.last n)).1.obj⟩ ⟨E₀ (p 0).2.obj⟩).compMultilinearMap
          (((t ∘ₗ of R _ ⟨n + 1, n.succ_pos⟩).compMultilinearMap
              (PiTensorProduct.tprod R (s := fun _ : Fin (n + 1) ↦ TotalHom R C))).compLinearMap
            fun i ↦ homInclusion (R := R) (E₀ (p i).1.obj) (E₀ (p i).2.obj))
      else 0

private noncomputable def liftWordMap {F : C → D} (E₀ : B → C)
    (t : ReducedTensorWords R (TotalHom R C) →ₗ[R] TotalHom R (InducedQuiver D F)) :
    ReducedTensorWords R (TotalHom R (InducedQuiver C E₀)) →ₗ[R]
      TotalHom R (InducedQuiver D (F ∘ E₀)) :=
  DirectSum.toModule R _ _ fun n ↦ PiTensorProduct.lift (liftWordMapComponent E₀ t n.val)

omit [GradedLinearQuiver.{u₀, v₀, w} R B] in
private theorem liftWordMap_of_tprod_of_composable {F : C → D} (E₀ : B → C)
    (t : ReducedTensorWords R (TotalHom R C) →ₗ[R] TotalHom R (InducedQuiver D F)) {n : ℕ}
    (s t' : Fin (n + 1) → InducedQuiver C E₀) (x : ∀ i, homModule (R := R) (s i) (t' i))
    (h : IsComposablePairsLocal fun i ↦ (s i, t' i)) :
    liftWordMap E₀ t (of R _ ⟨n + 1, n.succ_pos⟩
        (PiTensorProduct.tprod R fun i ↦ homInclusion (s i) (t' i) (x i))) =
      homInclusion (R := R) (C := InducedQuiver D (F ∘ E₀)) ⟨(s (Fin.last n)).obj⟩ ⟨(t' 0).obj⟩
        (homProjection (R := R) (C := InducedQuiver D F)
          ⟨E₀ (s (Fin.last n)).obj⟩ ⟨E₀ (t' 0).obj⟩
          (t (of R _ ⟨n + 1, n.succ_pos⟩
            (PiTensorProduct.tprod R fun i ↦
              homInclusion (R := R) (E₀ (s i).obj) (E₀ (t' i).obj) (x i))))) := by
  classical
  rw [liftWordMap, toModule_of, PiTensorProduct.lift.tprod]
  simp only [liftWordMapComponent, homInclusion_eq_lof]
  rw [MultilinearMap.fromDirectSumEquiv_lof (p := fun i ↦ (s i, t' i))]
  simp [h]

omit [GradedLinearQuiver.{u₀, v₀, w} R B] in
private theorem liftWordMap_of_tprod_of_not_composable {F : C → D} (E₀ : B → C)
    (t : ReducedTensorWords R (TotalHom R C) →ₗ[R] TotalHom R (InducedQuiver D F)) {n : ℕ}
    (s t' : Fin (n + 1) → InducedQuiver C E₀) (x : ∀ i, homModule (R := R) (s i) (t' i))
    (h : ¬ IsComposablePairsLocal fun i ↦ (s i, t' i)) :
    liftWordMap E₀ t (of R _ ⟨n + 1, n.succ_pos⟩
        (PiTensorProduct.tprod R fun i ↦ homInclusion (s i) (t' i) (x i))) = 0 := by
  classical
  rw [liftWordMap, toModule_of, PiTensorProduct.lift.tprod]
  simp only [liftWordMapComponent, homInclusion_eq_lof]
  rw [MultilinearMap.fromDirectSumEquiv_lof (p := fun i ↦ (s i, t' i))]
  simp [h]

omit [GradedLinearQuiver.{u₀, v₀, w} R B] in
private theorem isWordPathCompatible_liftWordMap {F : C → D} (E₀ : B → C)
    (t : ReducedTensorWords R (TotalHom R C) →ₗ[R] TotalHom R (InducedQuiver D F)) :
    IsWordPathCompatible
      (fun X : InducedQuiver C E₀ ↦ (⟨X.obj⟩ : InducedQuiver D (F ∘ E₀)))
      (liftWordMap E₀ t) where
  mem_range_of_mem_composableWords {X Y} {w} hw := by
    refine composableWords_induction (fun n hn a b z hz hab ha hb ↦ ?_)
      (fun x y hx hy ↦ by rw [map_add]; exact add_mem hx hy)
      (fun r x hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hx) hw
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
    choose g hg using fun i : Fin (m + 1) ↦ hz i i.isLt
    have hzg : (fun i : Fin (m + 1) ↦ z i) =
        fun i : Fin (m + 1) ↦ homInclusion (a i) (b i) (g i) :=
      funext fun i ↦ (hg i).symm
    rw [hzg, liftWordMap_of_tprod_of_composable E₀ t (fun i ↦ a i) (fun i ↦ b i) g
      (fun i hi ↦ hab.eq i hi), ← ha, ← hb]
    exact LinearMap.mem_range_self _ _
  eq_zero_of_mem_nonComposableWords {w} hw := by
    refine nonComposableWords_induction (fun n hn a b z hz hab ↦ ?_) (by simp)
      (fun x y hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun r x hx ↦ by rw [map_smul, hx, smul_zero]) hw
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
    choose g hg using fun i : Fin (m + 1) ↦ hz i i.isLt
    have hzg : (fun i : Fin (m + 1) ↦ z i) =
        fun i : Fin (m + 1) ↦ homInclusion (a i) (b i) (g i) :=
      funext fun i ↦ (hg i).symm
    rw [hzg]
    exact liftWordMap_of_tprod_of_not_composable E₀ t (fun i ↦ a i) (fun i ↦ b i) g
      fun hc ↦ hab ⟨fun i hi ↦ hc i hi⟩

omit [GradedLinearQuiver.{u₀, v₀, w} R B] in
private theorem totalHomMap_liftWordMap {F : C → D} (E₀ : B → C)
    {t : ReducedTensorWords R (TotalHom R C) →ₗ[R] TotalHom R (InducedQuiver D F)}
    (ht : IsWordPathCompatible (InducedQuiver.mk (F := F)) t)
    {X Y : InducedQuiver C E₀}
    {w : ReducedTensorWords R (TotalHom R (InducedQuiver C E₀))}
    (hw : w ∈ composableWords R X Y) :
    totalHomMap R (F ∘ E₀) (liftWordMap E₀ t w) =
      (totalHomMap R F ∘ₗ t) (ReducedTensorWords.map (R := R) (totalHomMap R E₀) w) := by
  refine composableWords_induction (fun n hn a b z hz hab _ _ ↦ ?_)
    (fun x y hx hy ↦ by simp only [map_add, hx, hy])
    (fun r x hx ↦ by simp only [map_smul, hx]) hw
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  choose g hg using fun i : Fin (m + 1) ↦ hz i i.isLt
  have hzg : (fun i : Fin (m + 1) ↦ z i) =
      fun i : Fin (m + 1) ↦ homInclusion (a i) (b i) (g i) :=
    funext fun i ↦ (hg i).symm
  have hmem := ht.mem_range_of_mem_composableWords
    (map_mem_composableWords (φ := fun U : InducedQuiver C E₀ ↦ E₀ U.obj)
      (Θ := totalHomMap R E₀)
      (fun U V u ↦ by rw [totalHomMap_homInclusion]; exact LinearMap.mem_range_self _ _)
      (of_tprod_mem_composableWords m.succ_pos hz hab))
  have e := congrArg (totalHomMap R F) (homInclusion_homProjection_of_mem_range hmem)
  rw [totalHomMap_homInclusion] at e
  rw [hzg, liftWordMap_of_tprod_of_composable E₀ t (fun i ↦ a i) (fun i ↦ b i) g
    (fun i hi ↦ hab.eq i hi), totalHomMap_homInclusion, LinearMap.comp_apply, map_of_tprod]
  rw [hzg, map_of_tprod] at e
  simp only [totalHomMap_homInclusion] at e ⊢
  exact e

omit [GradedLinearQuiver.{u₀, v₀, w} R B] in
private theorem isHomogeneous_liftWordMap {F : C → D} (E₀ : B → C)
    {t : ReducedTensorWords R (TotalHom R C) →ₗ[R] TotalHom R (InducedQuiver D F)} {r : ℤ}
    (ht : LinearMap.IsHomogeneous t (gradedPiece (ℬ.grading.shift 1))
      ((𝒞.induced F).grading.shift 1).piece r) :
    LinearMap.IsHomogeneous (liftWordMap E₀ t)
      (gradedPiece ((ℬ.induced E₀).grading.shift 1))
      ((𝒞.induced (F ∘ E₀)).grading.shift 1).piece r := by
  rw [(ℬ.induced E₀).grading_eq, (𝒞.induced (F ∘ E₀)).grading_eq, LinearMap.isHomogeneous_def]
  intro K w hw
  refine gradedPiece_induction (motive := fun w ↦ liftWordMap E₀ t w ∈ _) hw
    (fun n hn deg x hx hK ↦ ?_)
    (fun u v _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
    (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu)
  subst hK
  refine multilinearMap_apply_mem_of_mem_totalGrading_piece (d := fun i ↦ deg i + 1)
    (f := (liftWordMap E₀ t ∘ₗ of R _ ⟨n, hn⟩).compMultilinearMap
      (PiTensorProduct.tprod R (s := fun _ : Fin n ↦ TotalHom R (InducedQuiver C E₀))))
    (fun s t' y hy ↦ ?_) fun i ↦ by simpa only [InternalGrading.shift_piece] using hx i
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  rw [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply]
  by_cases h : IsComposablePairsLocal fun i ↦ (s i, t' i)
  · rw [liftWordMap_of_tprod_of_composable E₀ t s t' y h, InternalGrading.shift_piece,
      homInclusion_mem_totalGrading_piece_iff]
    have hword := mem_gradedPiece_of_tprod (ℬ.grading.shift 1) m.succ_pos
      (fun i ↦ homInclusion (R := R) (E₀ (s i).obj) (E₀ (t' i).obj) (y i)) deg fun i ↦ by
        rw [InternalGrading.shift_piece, ℬ.grading_eq, homInclusion_mem_totalGrading_piece_iff]
        exact hy i
    have h' := ht.map_mem hword
    rw [InternalGrading.shift_piece, (𝒞.induced F).grading_eq] at h'
    exact homProjection_mem_piece h' _ _
  · rw [liftWordMap_of_tprod_of_not_composable E₀ t s t' y h]
    exact zero_mem _

omit [GradedLinearQuiver.{u₀, v₀, w} R B] in
/-- On composable words in the induced quiver along `E₀`, the Taylor map of `ℰ.inducedHom E₀`
agrees with `ℰ.toAInfinityHom.taylor` after applying the total-module maps. -/
theorem totalHomMap_inducedHom_taylor (ℰ : AInfinityFunctor ℬ 𝒞) (E₀ : B → C)
    {X Y : InducedQuiver C E₀}
    {w : ReducedTensorWords R (TotalHom R (InducedQuiver C E₀))}
    (hw : w ∈ composableWords R X Y) :
    totalHomMap R (ℰ.obj ∘ E₀) ((ℰ.inducedHom E₀).taylor w) =
      (totalHomMap R ℰ.obj ∘ₗ ℰ.toAInfinityHom.taylor)
        (ReducedTensorWords.map (R := R) (totalHomMap R E₀) w) := by
  refine composableWords_induction (fun n hn a b z hz hab _ _ ↦ ?_)
    (fun x y hx hy ↦ by simp only [map_add, hx, hy])
    (fun r x hx ↦ by simp only [map_smul, hx]) hw
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  let X_chain : Fin (m + 2) → InducedQuiver C E₀ := fun k ↦
    if k.val = 0 then a m else b (m + 1 - k.val)
  have hcast (i : Fin (m + 1)) : X_chain i.rev.castSucc = a i.val := by
    simp only [X_chain, Fin.val_castSucc, Fin.val_rev]
    by_cases hi : m + 1 - (i.val + 1) = 0
    · rw [ite_eq_left hi]
      exact congrArg a (by omega)
    · rw [ite_eq_right hi]
      have h1 : m + 1 - (m + 1 - (i.val + 1)) = i.val + 1 := by omega
      simpa only [h1] using hab.eq i.val (by omega)
  have hsucc (i : Fin (m + 1)) : X_chain i.rev.succ = b i.val := by
    simp only [X_chain, Fin.val_succ, Fin.val_rev]
    rw [ite_eq_right (by omega)]
    exact congrArg b (by omega)
  have hz_twist (i : Fin (m + 1)) :
      ((ℬ.induced E₀).grading.koszulTwist (((m + 1 : ℕ) : ℤ) - 1 - i.val) (z i.val)) ∈
        LinearMap.range (homInclusion (R := R) (X_chain i.rev.castSucc) (X_chain i.rev.succ)) := by
    rw [hcast i, hsucc i, (ℬ.induced E₀).grading_eq]
    exact koszulTwist_mem_range_homInclusion _ (hz i.val i.isLt)
  choose g' hg' using hz_twist
  have hword_eq :
      (fun i : Fin (m + 1) ↦ z i) =
        fun i : Fin (m + 1) ↦ (ℬ.induced E₀).grading.koszulTwist (((m + 1 : ℕ) : ℤ) - 1 - i.val)
          (homInclusion (X_chain i.rev.castSucc) (X_chain i.rev.succ) (g' i)) := by
    funext i
    rw [hg' i, InternalGrading.koszulTwist_koszulTwist]
  have hword_map_eq :
      (fun i : Fin (m + 1) ↦ totalHomMap R E₀ (z i)) =
        fun i : Fin (m + 1) ↦ ℬ.grading.koszulTwist (((m + 1 : ℕ) : ℤ) - 1 - i.val)
          (homInclusion (E₀ (X_chain i.rev.castSucc).obj)
            (E₀ (X_chain i.rev.succ).obj) (g' i)) := by
    funext i
    rw [congrFun hword_eq i, (ℬ.induced E₀).grading_eq, ℬ.grading_eq, ← koszulTwist_totalHomMap,
      totalHomMap_homInclusion]
  rw [LinearMap.comp_apply, map_of_tprod, hword_map_eq,
    ← ℰ.toAInfinityHom.component_apply (m + 1) m.succ_pos,
    ← ℰ.homInclusion_component (fun k ↦ E₀ (X_chain k).obj) g', totalHomMap_homInclusion]
  conv_lhs => rw [hword_eq]
  rw [← (ℰ.inducedHom E₀).component_apply (m + 1) m.succ_pos,
    ℰ.component_inducedHom_homInclusion E₀ X_chain g', totalHomMap_homInclusion]
  rfl

private theorem map_comp_gradedCoderivAlong {M N P : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (G : InternalGrading R M ℤ) (q : ℤ)
    (f g t : ReducedTensorWords R M →ₗ[R] N) (φ : N →ₗ[R] P) :
    ReducedTensorWords.map (R := R) φ ∘ₗ gradedCoderivAlong G q f g t =
      gradedCoderivAlong G q (φ ∘ₗ f) (φ ∘ₗ g) (φ ∘ₗ t) := by
  have hcod₁ := (isCoalgHom_map φ).comp_isGradedCoderivationAlong
    (isGradedCoderivationAlong_gradedCoderivAlong G q f g t)
  rw [map_comp_coalgHom, map_comp_coalgHom] at hcod₁
  exact hcod₁.eq_of_letter_comp_eq
    (isGradedCoderivationAlong_gradedCoderivAlong G q (φ ∘ₗ f) (φ ∘ₗ g) (φ ∘ₗ t)) <| by
    rw [← LinearMap.comp_assoc, letter_comp_map, LinearMap.comp_assoc,
      letter_comp_gradedCoderivAlong, letter_comp_gradedCoderivAlong]

/-- Pull back a functor homotopy `H` between `ℱ` and `𝒢` (with equal object map `F`) along an
arbitrary map of objects `E₀ : B → C` to obtain an `A∞` algebra homotopy between `ℱ.inducedHom E₀`
and `𝒢.inducedHom E₀`. -/
private noncomputable def inducedHomotopyMk {F : C → D}
    {f g : AInfinityHom ℬ.toAInfinityAlgebra (𝒞.induced F).toAInfinityAlgebra} {hf hg}
    (H : (AInfinityFunctor.mk F f hf).Homotopy (𝒢 := AInfinityFunctor.mk F g hg) rfl)
    (E₀ : B → C) :
    AInfinityHom.Homotopy
      ((AInfinityFunctor.mk F f hf).inducedHom E₀)
      ((AInfinityFunctor.mk F g hg).inducedHom E₀) := by
  let ℱ' := AInfinityFunctor.mk F f hf
  let 𝒢' := AInfinityFunctor.mk F g hg
  let κ : InducedQuiver C E₀ → InducedQuiver D (F ∘ E₀) := fun X ↦ ⟨X.obj⟩
  have hκ_inj : Function.Injective κ :=
    fun _ _ h ↦ InducedQuiver.ext (congrArg (fun Z : InducedQuiver D (F ∘ E₀) ↦ Z.obj) h)
  let tH := liftWordMap E₀ H.taylor
  let barH := gradedCoderivAlong ((ℬ.induced E₀).grading.shift 1) 1
    (ℱ'.inducedHom E₀).taylor (𝒢'.inducedHom E₀).taylor tH
  have hcod : IsGradedCoderivationAlong ((ℬ.induced E₀).grading.shift 1) 1
      (ℱ'.inducedHom E₀).barMap (𝒢'.inducedHom E₀).barMap barH := by
    rw [(ℱ'.inducedHom E₀).barMap_eq_coalgHom, (𝒢'.inducedHom E₀).barMap_eq_coalgHom]
    exact isGradedCoderivationAlong_gradedCoderivAlong _ 1 _ _ tH
  have hhom : LinearMap.IsHomogeneous barH
      (gradedPiece ((ℬ.induced E₀).grading.shift 1))
      (gradedPiece ((𝒞.induced (F ∘ E₀)).grading.shift 1)) (-1) :=
    isHomogeneous_gradedCoderivAlong (ℱ'.inducedHom E₀).isHomogeneous_taylor
      (𝒢'.inducedHom E₀).isHomogeneous_taylor (isHomogeneous_liftWordMap E₀ H.isHomogeneous_taylor)
  refine AInfinityHom.Homotopy.ofCoderivation barH hcod hhom ?_
  rw [letter_comp_gradedCoderivAlong]
  have hℱ_t : IsWordPathCompatible κ (ℱ'.inducedHom E₀).taylor :=
    (ℱ'.inducedHom E₀).isWordPathCompatible_taylor_iff.2 fun n _ ↦
      ℱ'.isPathCompatible_component_inducedHom E₀ n
  have h𝒢_t : IsWordPathCompatible κ (𝒢'.inducedHom E₀).taylor :=
    (𝒢'.inducedHom E₀).isWordPathCompatible_taylor_iff.2 fun n _ ↦
      𝒢'.isPathCompatible_component_inducedHom E₀ n
  have htH : IsWordPathCompatible κ tH := isWordPathCompatible_liftWordMap E₀ H.taylor
  have hLHS : IsWordPathCompatible κ ((ℱ'.inducedHom E₀).taylor - (𝒢'.inducedHom E₀).taylor) :=
    mem_wordPathCochains.mp (sub_mem (mem_wordPathCochains.mpr hℱ_t)
      (mem_wordPathCochains.mpr h𝒢_t))
  have hRHS₁ : IsWordPathCompatible κ ((𝒞.induced (F ∘ E₀)).taylor ∘ₗ barH) :=
    (𝒞.induced (F ∘ E₀)).isWordPathCompatible_taylor.comp_coderivationAlong
      (ℱ'.inducedHom E₀).isCoalgHom_barMap (𝒢'.inducedHom E₀).isCoalgHom_barMap
      ((ℱ'.inducedHom E₀).taylor_def ▸ hℱ_t) ((𝒢'.inducedHom E₀).taylor_def ▸ h𝒢_t) hκ_inj
      ((ℬ.induced E₀).grading_eq ▸ hcod)
      ((letter_comp_gradedCoderivAlong ((ℬ.induced E₀).grading.shift 1) 1
        (ℱ'.inducedHom E₀).taylor (𝒢'.inducedHom E₀).taylor tH).symm ▸ htH)
  have hRHS₂ : IsWordPathCompatible κ (tH ∘ₗ (ℬ.induced E₀).barDifferential) := by
    rw [AInfinityAlgebra.barDifferential_def, (ℬ.induced E₀).grading_eq]
    exact htH.comp_gradedCoderiv (ℬ.induced E₀).isWordPathCompatible_taylor 1 1
  have hRHS : IsWordPathCompatible κ
      ((𝒞.induced (F ∘ E₀)).taylor ∘ₗ barH + tH ∘ₗ (ℬ.induced E₀).barDifferential) :=
    mem_wordPathCochains.mp (add_mem (mem_wordPathCochains.mpr hRHS₁)
      (mem_wordPathCochains.mpr hRHS₂))
  refine hLHS.eq_of_totalHomMap_eq hRHS fun X Y w hw ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub, map_add]
  have hφw : ReducedTensorWords.map (R := R) (totalHomMap R E₀) w ∈
      composableWords R (E₀ X.obj) (E₀ Y.obj) :=
    map_mem_composableWords
      (fun U V u ↦ by rw [totalHomMap_homInclusion]; exact LinearMap.mem_range_self _ _) hw
  have hbarH_mem : barH w ∈ composableWords R (κ X) (κ Y) := by
    dsimp only [barH]
    rw [(ℬ.induced E₀).grading_eq]
    exact hℱ_t.gradedCoderivAlong_mem_composableWords h𝒢_t htH 1 1 hw
  have hH_mem : H.val.barHomotopy (ReducedTensorWords.map (R := R) (totalHomMap R E₀) w) ∈
      composableWords R (⟨E₀ X.obj⟩ : InducedQuiver D F) ⟨E₀ Y.obj⟩ :=
    coderivationAlong_mem_composableWords ℱ'.toAInfinityHom.isCoalgHom_barMap
      𝒢'.toAInfinityHom.isCoalgHom_barMap
      (ℱ'.toAInfinityHom.taylor_def ▸ ℱ'.isWordPathCompatible_taylor)
      (𝒢'.toAInfinityHom.taylor_def ▸ 𝒢'.isWordPathCompatible_taylor)
      (ℬ.grading_eq ▸ H.val.isGradedCoderivationAlong_barHomotopy)
      (H.val.taylor_def ▸ H.property) hφw
  have hH_eq : H.val.barHomotopy =
      gradedCoderivAlong (ℬ.grading.shift 1) 1 ℱ'.toAInfinityHom.taylor
        𝒢'.toAInfinityHom.taylor H.taylor := by
    have h := H.val.isGradedCoderivationAlong_barHomotopy.eq_gradedCoderivAlong
      ℱ'.toAInfinityHom.isCoalgHom_barMap 𝒢'.toAInfinityHom.isCoalgHom_barMap
    rwa [← AInfinityHom.taylor_def, ← AInfinityHom.taylor_def,
      ← AInfinityHom.Homotopy.taylor_def] at h
  have hmap_barH : ReducedTensorWords.map (R := R) (totalHomMap R (F ∘ E₀)) (barH w) =
      ReducedTensorWords.map (R := R) (totalHomMap R F)
        (H.val.barHomotopy (ReducedTensorWords.map (R := R) (totalHomMap R E₀) w)) := by
    rw [hH_eq]
    have hΘ : LinearMap.IsHomogeneous (totalHomMap R E₀)
        ((ℬ.induced E₀).grading.shift 1).piece (ℬ.grading.shift 1).piece 0 := by
      rw [(ℬ.induced E₀).grading_eq, ℬ.grading_eq]
      exact LinearMap.isHomogeneous_shift_piece_iff.2 isHomogeneous_totalHomMap
    have hτ_mem : ∀ U V : InducedQuiver C E₀, ∀ v ∈ composableWords R U V,
        ReducedTensorWords.map (R := R)
          (((ℬ.induced E₀).grading.shift 1).koszulTwist 1) v ∈ composableWords R U V := by
      intro U V v hv
      rw [(ℬ.induced E₀).grading_eq]
      exact map_mem_composableWords (φ := id)
        (fun _ _ u ↦ koszulTwist_shift_mem_range 1 1 (LinearMap.mem_range_self _ u)) hv
    have hm := map_gradedCoderivAlong_of_mem_composableWords hΘ
      (Θ' := totalHomMap R (F ∘ E₀))
      (f₁ := totalHomMap R F ∘ₗ ℱ'.toAInfinityHom.taylor)
      (g₁ := totalHomMap R F ∘ₗ 𝒢'.toAInfinityHom.taylor)
      (t₁ := totalHomMap R F ∘ₗ H.taylor) 1
      (fun U V v hv ↦ totalHomMap_inducedHom_taylor ℱ' E₀ hv)
      (fun U V v hv ↦ totalHomMap_inducedHom_taylor 𝒢' E₀ hv)
      (fun U V v hv ↦ totalHomMap_liftWordMap E₀ H.property hv)
      hτ_mem hw
    exact hm.trans (LinearMap.congr_fun
      (map_comp_gradedCoderivAlong (ℬ.grading.shift 1) 1 ℱ'.toAInfinityHom.taylor
        𝒢'.toAInfinityHom.taylor H.taylor (totalHomMap R F)) _).symm
  have hbE : (ℬ.induced E₀).barDifferential = gradedCoderiv
      ((totalGrading R (InducedQuiver C E₀)).shift 1) (ℬ.induced E₀).taylor 1 := by
    rw [AInfinityAlgebra.barDifferential_def, (ℬ.induced E₀).grading_eq]
  have hbB : ℬ.barDifferential = gradedCoderiv ((totalGrading R C).shift 1) ℬ.taylor 1 := by
    rw [AInfinityAlgebra.barDifferential_def, ℬ.grading_eq]
  have hcomp_eq := congrArg (totalHomMap R F)
    (LinearMap.congr_fun H.val.taylor_sub_taylor
      (ReducedTensorWords.map (R := R) (totalHomMap R E₀) w))
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub,
    map_add] at hcomp_eq
  have htarget : (ℱ'.toTargetHom (𝒢 := 𝒢') (rfl : ℱ'.obj = 𝒢'.obj)).taylor
      (ReducedTensorWords.map (R := R) (totalHomMap R E₀) w) =
      g.taylor (ReducedTensorWords.map (R := R) (totalHomMap R E₀) w) := rfl
  rw [htarget] at hcomp_eq
  rw [totalHomMap_inducedHom_taylor ℱ' E₀ hw, totalHomMap_inducedHom_taylor 𝒢' E₀ hw,
    LinearMap.comp_apply, LinearMap.comp_apply, hcomp_eq,
    𝒞.totalHomMap_taylor_induced (F ∘ E₀) hbarH_mem, hmap_barH,
    ← 𝒞.totalHomMap_taylor_induced F hH_mem]
  congr 1
  have ht_eq := totalHomMap_liftWordMap E₀ H.isWordPathCompatible_taylor
    ((ℬ.induced E₀).isWordPathCompatible_taylor.gradedCoderiv_mem_composableWords 1 1 hw)
  rw [LinearMap.comp_apply,
    map_gradedCoderiv_of_mem_composableWords
      (LinearMap.isHomogeneous_shift_piece_iff.2 isHomogeneous_totalHomMap)
      (fun U V v hv ↦ ℬ.totalHomMap_taylor_induced E₀ hv) 1 hw,
    taylor_def] at ht_eq
  rw [hbE, hbB]
  exact ht_eq.symm

omit [GradedLinearQuiver.{u₀, v₀, w} R B] in
private theorem taylor_inducedHomotopyMk {F : C → D}
    {f g : AInfinityHom ℬ.toAInfinityAlgebra (𝒞.induced F).toAInfinityAlgebra} {hf hg}
    (H : (AInfinityFunctor.mk F f hf).Homotopy (𝒢 := AInfinityFunctor.mk F g hg) rfl)
    (E₀ : B → C) :
    (inducedHomotopyMk H E₀).taylor = liftWordMap E₀ H.taylor := by
  rw [inducedHomotopyMk, AInfinityHom.Homotopy.taylor_def,
    AInfinityHom.Homotopy.barHomotopy_ofCoderivation, letter_comp_gradedCoderivAlong]

omit [GradedLinearQuiver.{u₀, v₀, w} R B] in
private theorem isWordPathCompatible_taylor_inducedHomotopyMk {F : C → D}
    {f g : AInfinityHom ℬ.toAInfinityAlgebra (𝒞.induced F).toAInfinityAlgebra} {hf hg}
    (H : (AInfinityFunctor.mk F f hf).Homotopy (𝒢 := AInfinityFunctor.mk F g hg) rfl)
    (E₀ : B → C) :
    IsWordPathCompatible
      (fun X : InducedQuiver C E₀ ↦ (⟨X.obj⟩ : InducedQuiver D (F ∘ E₀)))
      (inducedHomotopyMk H E₀).taylor := by
  rw [taylor_inducedHomotopyMk]
  exact isWordPathCompatible_liftWordMap E₀ H.taylor

/-- **Pre-whiskering (`compLeft`)**: precomposing a functor homotopy `H : ℱ ⇒ 𝒢` with an `A∞`
functor `ℰ : 𝒜 ⟶ ℬ` produces a functor homotopy `ℱ ∘ ℰ ⇒ 𝒢 ∘ ℰ`. -/
noncomputable def compLeft {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} {hobj : ℱ.obj = 𝒢.obj}
    (H : ℱ.Homotopy hobj) (ℰ : AInfinityFunctor 𝒜 ℬ) :
    (ℱ.comp ℰ).Homotopy (𝒢 := 𝒢.comp ℰ) (congrArg (· ∘ ℰ.obj) hobj) := by
  rcases ℱ with ⟨F, f, hf⟩
  rcases 𝒢 with ⟨G, g, hg⟩
  dsimp only at hobj
  subst G
  refine ⟨(inducedHomotopyMk H ℰ.obj).compLeft ℰ.toAInfinityHom, ?_⟩
  change IsWordPathCompatible (InducedQuiver.mk (F := F ∘ ℰ.obj))
    ((inducedHomotopyMk H ℰ.obj).compLeft ℰ.toAInfinityHom).taylor
  rw [AInfinityHom.Homotopy.taylor_compLeft, ℰ.toAInfinityHom.barMap_eq_coalgHom]
  exact (isWordPathCompatible_taylor_inducedHomotopyMk H ℰ.obj).comp_coalgHom
    ℰ.isWordPathCompatible_taylor fun _ _ h ↦ congrArg InducedQuiver.obj h

/-- **Post-whiskering (`compRight`)**: postcomposing a functor homotopy `H : ℱ ⇒ 𝒢` with an `A∞`
functor `𝒦 : 𝒞 ⟶ 𝒟` produces a functor homotopy `𝒦 ∘ ℱ ⇒ 𝒦 ∘ 𝒢`. -/
noncomputable def compRight {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} {hobj : ℱ.obj = 𝒢.obj}
    (H : ℱ.Homotopy hobj) (𝒦 : AInfinityFunctor 𝒞 𝒟) :
    (𝒦.comp ℱ).Homotopy (𝒢 := 𝒦.comp 𝒢) (congrArg (𝒦.obj ∘ ·) hobj) := by
  rcases ℱ with ⟨F, f, hf⟩
  rcases 𝒢 with ⟨G, g, hG⟩
  dsimp only at hobj
  subst G
  let ℱ' := AInfinityFunctor.mk F f hf
  let 𝒢' := AInfinityFunctor.mk F g hG
  refine ⟨H.val.compRight (𝒦.inducedHom F), ?_⟩
  change IsWordPathCompatible (InducedQuiver.mk (F := 𝒦.obj ∘ F))
    (AInfinityHom.Homotopy.taylor (H.val.compRight (𝒦.inducedHom F)))
  rw [AInfinityHom.Homotopy.taylor_compRight]
  have h𝒦_t : IsWordPathCompatible
      (fun X : InducedQuiver D F ↦ (⟨X.obj⟩ : InducedQuiver E (𝒦.obj ∘ F)))
      (𝒦.inducedHom F).taylor :=
    (𝒦.inducedHom F).isWordPathCompatible_taylor_iff.2 fun n _ ↦
      𝒦.isPathCompatible_component_inducedHom F n
  exact h𝒦_t.comp_coderivationAlong ℱ'.toAInfinityHom.isCoalgHom_barMap
    𝒢'.toAInfinityHom.isCoalgHom_barMap
    (ℱ'.toAInfinityHom.taylor_def ▸ ℱ'.isWordPathCompatible_taylor)
    (𝒢'.toAInfinityHom.taylor_def ▸ 𝒢'.isWordPathCompatible_taylor)
    (fun _ _ h ↦ congrArg InducedQuiver.obj h)
    (ℬ.grading_eq ▸ H.val.isGradedCoderivationAlong_barHomotopy)
    (H.val.taylor_def ▸ H.property)

/-- When `ℱ` and `𝒢` share the exact same object map `F`, the Taylor map of the post-whiskered
homotopy `H.compRight 𝒦` is `(𝒦.inducedHom F).taylor ∘ₗ H.barHomotopy`. -/
@[simp, grind =]
theorem taylor_compRight_mk {F : C → D} {f g : AInfinityHom ℬ.toAInfinityAlgebra
    (𝒞.induced F).toAInfinityAlgebra} {hf hg}
    (H : (AInfinityFunctor.mk F f hf).Homotopy (𝒢 := AInfinityFunctor.mk F g hg) rfl)
    (𝒦 : AInfinityFunctor 𝒞 𝒟) :
    (H.compRight 𝒦).taylor = (𝒦.inducedHom F).taylor ∘ₗ H.barHomotopy := by
  have h1 : (H.compRight 𝒦).taylor = (H.val.compRight (𝒦.inducedHom F)).taylor := rfl
  exact h1.trans (AInfinityHom.Homotopy.taylor_compRight H.val (𝒦.inducedHom F))

/-! #### Cohomology, unitality, homotopy categories, and quasi-equivalences -/

/-- When two functors share the exact same object map `F`, a homotopy between them forces equality
of induced maps on Hom cohomology in all degrees. -/
theorem homCohomologyMap_eq_mk {F : C → D} {f g : AInfinityHom ℬ.toAInfinityAlgebra
    (𝒞.induced F).toAInfinityAlgebra} {hf hg}
    (H : (AInfinityFunctor.mk F f hf).Homotopy (𝒢 := AInfinityFunctor.mk F g hg) rfl)
    (X Y : C) :
    (AInfinityFunctor.mk F f hf).homCohomologyMap X Y =
      (AInfinityFunctor.mk F g hg).homCohomologyMap X Y := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [homCohomologyMap_mk, homCohomologyMap_mk, Submodule.Quotient.eq]
  have hu0 : ℬ.homDifferential X Y u.val = 0 := LinearMap.mem_ker.1 u.property
  rw [Submodule.mem_comap]
  change ((AInfinityFunctor.mk F f hf).map X Y u.val -
      (AInfinityFunctor.mk F g hg).map X Y u.val) ∈
    LinearMap.range (𝒞.homDifferential (F X) (F Y))
  rw [map_sub_map_of_rfl H X Y u.val, hu0, map_zero, add_zero]
  exact ⟨H.homComponent X Y u.val, rfl⟩

/-- Homotopic parallel `A∞` functors induce heterogeneously equal maps on Hom cohomology in all
degrees. -/
theorem homCohomologyMap_heq {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} {hobj : ℱ.obj = 𝒢.obj}
    (H : ℱ.Homotopy hobj) (X Y : C) :
    HEq (ℱ.homCohomologyMap X Y) (𝒢.homCohomologyMap X Y) := by
  rcases ℱ with ⟨F, f, hf⟩
  rcases 𝒢 with ⟨G, g, hg⟩
  dsimp only at hobj
  subst G
  exact heq_of_eq (homCohomologyMap_eq_mk H X Y)

/-- When two functors share the exact same object map `F`, a homotopy between them forces equality
of induced maps on degree-zero Hom cohomology classes. -/
theorem homClassMap_eq_mk {F : C → D} {f g : AInfinityHom ℬ.toAInfinityAlgebra
    (𝒞.induced F).toAInfinityAlgebra} {hf hg}
    (H : (AInfinityFunctor.mk F f hf).Homotopy (𝒢 := AInfinityFunctor.mk F g hg) rfl)
    (X Y : C) :
    (AInfinityFunctor.mk F f hf).homClassMap X Y =
      (AInfinityFunctor.mk F g hg).homClassMap X Y := by
  refine LinearMap.ext fun a ↦ ?_
  obtain ⟨u, hu, rfl⟩ := ℬ.exists_homClass_eq a
  rw [homClassMap_homClass, homClassMap_homClass, AInfinityCategory.homClass_eq_iff_sub_mem_range,
    map_sub_map_of_rfl H X Y u, (ℬ.mem_homCyclesZero.1 hu).2, map_zero, add_zero]
  exact ⟨H.homComponent X Y u, rfl⟩

/-- Homotopic parallel `A∞` functors induce heterogeneously equal maps on degree-zero Hom
classes. -/
theorem homClassMap_heq {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} {hobj : ℱ.obj = 𝒢.obj}
    (H : ℱ.Homotopy hobj) (X Y : C) :
    HEq (ℱ.homClassMap X Y) (𝒢.homClassMap X Y) := by
  rcases ℱ with ⟨F, f, hf⟩
  rcases 𝒢 with ⟨G, g, hg⟩
  dsimp only at hobj
  subst G
  exact heq_of_eq (homClassMap_eq_mk H X Y)

/-- Homotopic parallel `A∞` functors are quasi-fully faithful together. -/
theorem isQuasiFullyFaithful_iff {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} {hobj : ℱ.obj = 𝒢.obj}
    (H : ℱ.Homotopy hobj) :
    ℱ.IsQuasiFullyFaithful ↔ 𝒢.IsQuasiFullyFaithful := by
  rcases 𝒢 with ⟨G, g, hG⟩
  dsimp only at hobj
  subst G
  rw [isQuasiFullyFaithful_iff_isQuasiIso_toAInfinityHom,
    isQuasiFullyFaithful_iff_isQuasiIso_toAInfinityHom]
  exact H.val.isQuasiIso_iff

/-- Homotopic parallel `A∞` functors are cohomologically unital together. -/
theorem isUnital_iff {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} {hobj : ℱ.obj = 𝒢.obj}
    (H : ℱ.Homotopy hobj) :
    ℱ.IsUnital ↔ 𝒢.IsUnital := by
  rcases ℱ with ⟨F, f, hf⟩
  rcases 𝒢 with ⟨G, g, hg⟩
  dsimp only at hobj
  subst G
  let ℱ' := AInfinityFunctor.mk F f hf
  let 𝒢' := AInfinityFunctor.mk F g hg
  have hsub (X : C) (u : homModule (R := R) X X) (hu : ℬ.homDifferential X X u = 0) :
      ℱ'.map X X u - 𝒢'.map X X u ∈
        LinearMap.range (𝒞.homDifferential (F X) (F X)) := by
    rw [map_sub_map_of_rfl H X X u, hu, map_zero, add_zero]
    exact ⟨H.homComponent X X u, rfl⟩
  rw [isUnital_def, isUnital_def]
  refine ⟨fun h e e' he he' X ↦ ?_, fun h e e' he he' X ↦ ?_⟩
  · have h1 := h he he' X
    have h2 := hsub X (e X) (ℬ.mem_homCyclesZero.1 (he.cycle X)).2
    have heq : 𝒢'.map X X (e X) - e' (F X) =
        (ℱ'.map X X (e X) - e' (F X)) - (ℱ'.map X X (e X) - 𝒢'.map X X (e X)) := by abel
    rw [heq]
    exact sub_mem h1 h2
  · have h1 := h he he' X
    have h2 := hsub X (e X) (ℬ.mem_homCyclesZero.1 (he.cycle X)).2
    have heq : ℱ'.map X X (e X) - e' (F X) =
        (𝒢'.map X X (e X) - e' (F X)) + (ℱ'.map X X (e X) - 𝒢'.map X X (e X)) := by abel
    rw [heq]
    exact add_mem h1 h2

/-- Homotopic parallel `A∞` functors into a cohomologically unital category are quasi-equivalences
together. -/
theorem isQuasiEquivalence_iff {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} {hobj : ℱ.obj = 𝒢.obj}
    (H : ℱ.Homotopy hobj) (h𝒞 : 𝒞.CohomologicallyUnital) :
    ℱ.IsQuasiEquivalence h𝒞 ↔ 𝒢.IsQuasiEquivalence h𝒞 := by
  rw [AInfinityFunctor.isQuasiEquivalence_iff, AInfinityFunctor.isQuasiEquivalence_iff,
    H.isQuasiFullyFaithful_iff, hobj]

/-- Strict equality of induced homotopy-category functors `H⁰(ℱ) = H⁰(𝒢)` for homotopic unital
parallel functors with `hobj : ℱ.obj = 𝒢.obj`. -/
theorem mapHomotopyCategory_eq {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} {hobj : ℱ.obj = 𝒢.obj}
    (H : ℱ.Homotopy hobj)
    (hℬ : ℬ.CohomologicallyUnital) (h𝒞 : 𝒞.CohomologicallyUnital)
    (hℱ : ℱ.IsUnital) (h𝒢 : 𝒢.IsUnital) :
    ℱ.mapHomotopyCategory hℬ h𝒞 hℱ = 𝒢.mapHomotopyCategory hℬ h𝒞 h𝒢 := by
  rcases ℱ with ⟨F, f, hf⟩
  rcases 𝒢 with ⟨G, g, hg⟩
  dsimp only at hobj
  subst G
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun X Y a ↦
    heq_of_eq (LinearMap.congr_fun (homClassMap_eq_mk H X.obj Y.obj) a)

/-- Canonical natural isomorphism `H⁰(ℱ) ≅ H⁰(𝒢)` induced by a functor homotopy `H : ℱ ⇒ 𝒢`. -/
noncomputable def mapHomotopyCategoryIso {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} {hobj : ℱ.obj = 𝒢.obj}
    (H : ℱ.Homotopy hobj)
    (hℬ : ℬ.CohomologicallyUnital) (h𝒞 : 𝒞.CohomologicallyUnital)
    (hℱ : ℱ.IsUnital) (h𝒢 : 𝒢.IsUnital) :
    ℱ.mapHomotopyCategory hℬ h𝒞 hℱ ≅ 𝒢.mapHomotopyCategory hℬ h𝒞 h𝒢 :=
  eqToIso (H.mapHomotopyCategory_eq hℬ h𝒞 hℱ h𝒢)

end Homotopy

end ParallelFunctors

end AInfinityFunctor

end TauCeti
