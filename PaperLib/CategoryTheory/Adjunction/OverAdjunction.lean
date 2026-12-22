module

public import TauCeti.CategoryTheory.Comma.Over

/-!
# Fullness, Faithfulness, and Units of Slice and Coslice Adjunctions

For any morphism `f: X ⟶ Y` in a category `C`, post-composing structure arrows with `f` defines
the covariant slice functor `Over.map f: Over X ⥤ Over Y`, while pre-composing costructure arrows
with `f` defines the contravariant coslice functor `Under.map f: Under Y ⥤ Under X`.

This module establishes their unconditional faithfulness and isomorphism reflection, supplies the
coslice cobase-change pushout square dual to `CategoryTheory.Over.isPullback_pullback_map_left`,
gives pullback-free and pushout-free characterizations of fullness and full faithfulness of
`Over.map f` and `Under.map f` in terms of monomorphisms and epimorphisms, characterizes
monomorphisms and epimorphisms via invertibility of the adjunction unit of `Over.mapPullbackAdj f`
and counit of `Under.mapPushoutAdj f` (including at the single identity slice or coslice object),
and exhibits positive and negative monomorphism witnesses on integer slices in `Type 0`. All
results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.CategoryTheory.Over.fullyFaithfulMapOfMono`,
  `PaperLib.CategoryTheory.Over.fullyFaithfulMapOfMono_preimage`,
  `PaperLib.CategoryTheory.Over.fullyFaithfulMapOfMono_preimage_left`:
  canonical `FullyFaithful` witness for `Over.map f` when `f` is a monomorphism.
* `PaperLib.CategoryTheory.Over.splitMonoMapPullbackAdjUnitAppLeft`,
  `PaperLib.CategoryTheory.Over.splitMonoMapPullbackAdjUnitAppLeft_def`,
  `PaperLib.CategoryTheory.Over.splitMonoMapPullbackAdjUnitAppLeft_retraction`,
  `PaperLib.CategoryTheory.Over.isSplitMono_mapPullbackAdj_unit_app_left`:
  split-monomorphism witness and retraction formula for the underlying morphism of the unit of
  `Over.mapPullbackAdj f`.
* `PaperLib.CategoryTheory.Under.fullyFaithfulMapOfEpi`,
  `PaperLib.CategoryTheory.Under.fullyFaithfulMapOfEpi_preimage`,
  `PaperLib.CategoryTheory.Under.fullyFaithfulMapOfEpi_preimage_right`:
  canonical `FullyFaithful` witness for `Under.map f` when `f` is an epimorphism.
* `PaperLib.CategoryTheory.Under.splitEpiMapPushoutAdjCounitAppRight`,
  `PaperLib.CategoryTheory.Under.splitEpiMapPushoutAdjCounitAppRight_def`,
  `PaperLib.CategoryTheory.Under.splitEpiMapPushoutAdjCounitAppRight_section`,
  `PaperLib.CategoryTheory.Under.isSplitEpi_mapPushoutAdj_counit_app_right`:
  split-epimorphism witness and section formula for the underlying morphism of the counit of
  `Under.mapPushoutAdj f`.

## Main results

* `PaperLib.CategoryTheory.Under.isIso_right`: the underlying morphism of an isomorphism in
  `Under X` is an isomorphism in the ambient category.
* `PaperLib.CategoryTheory.Over.faithful_map`,
  `PaperLib.CategoryTheory.Over.reflectsIsomorphisms_map`,
  `PaperLib.CategoryTheory.Under.faithful_map`,
  `PaperLib.CategoryTheory.Under.reflectsIsomorphisms_map`:
  `Over.map f` and `Under.map f` are always faithful and reflect isomorphisms.
* `PaperLib.CategoryTheory.Under.isPushout_pushout_map_right`: cobase change `Under.pushout f`
  sends any coslice morphism to a pushout square along the first pushout injections.
* `PaperLib.CategoryTheory.Over.full_map_of_mono`,
  `PaperLib.CategoryTheory.Over.mono_of_full_map`,
  `PaperLib.CategoryTheory.Over.full_map_iff_mono`,
  `PaperLib.CategoryTheory.Over.nonempty_full_map_iff_mono`,
  `PaperLib.CategoryTheory.Over.nonempty_fullyFaithful_map_iff_mono`,
  `PaperLib.CategoryTheory.Over.tfae_mono_full_map`: pullback-free equivalence between `Mono f`,
  fullness of `Over.map f`, and full faithfulness of `Over.map f` (and dual `Under`
  characterizations for `Epi f`: `PaperLib.CategoryTheory.Under.full_map_of_epi`,
  `PaperLib.CategoryTheory.Under.epi_of_full_map`,
  `PaperLib.CategoryTheory.Under.full_map_iff_epi`,
  `PaperLib.CategoryTheory.Under.nonempty_full_map_iff_epi`,
  `PaperLib.CategoryTheory.Under.nonempty_fullyFaithful_map_iff_epi`,
  `PaperLib.CategoryTheory.Under.tfae_epi_full_map`).
* `PaperLib.CategoryTheory.Over.mapPullbackAdj_unit_app_left_fst`,
  `PaperLib.CategoryTheory.Over.mapPullbackAdj_unit_app_left_snd`,
  `PaperLib.CategoryTheory.Over.mono_of_isIso_mapPullbackAdj_unit_app_mk_id`,
  `PaperLib.CategoryTheory.Over.isIso_mapPullbackAdj_unit_iff_mono`,
  `PaperLib.CategoryTheory.Over.isIso_mapPullbackAdj_unit_app_mk_id_iff_mono`,
  `PaperLib.CategoryTheory.Over.tfae_mono_mapPullbackAdj_unit`: projection laws and monomorphism
  characterizations for the unit of `Over.mapPullbackAdj f` (and dual `Under` counit
  characterizations for `Under.mapPushoutAdj f`:
  `PaperLib.CategoryTheory.Under.inl_mapPushoutAdj_counit_app_right`,
  `PaperLib.CategoryTheory.Under.inr_mapPushoutAdj_counit_app_right`,
  `PaperLib.CategoryTheory.Under.epi_of_isIso_mapPushoutAdj_counit_app_mk_id`,
  `PaperLib.CategoryTheory.Under.isIso_mapPushoutAdj_counit_iff_epi`,
  `PaperLib.CategoryTheory.Under.isIso_mapPushoutAdj_counit_app_mk_id_iff_epi`,
  `PaperLib.CategoryTheory.Under.tfae_epi_mapPushoutAdj_counit`).
* `PaperLib.CategoryTheory.Over.mono_ofHom_int_mul_two`,
  `PaperLib.CategoryTheory.Over.nonempty_fullyFaithful_map_ofHom_int_mul_two`,
  `PaperLib.CategoryTheory.Over.isIso_mapPullbackAdj_unit_ofHom_int_mul_two`,
  `PaperLib.CategoryTheory.Over.not_mono_ofHom_int_zero`,
  `PaperLib.CategoryTheory.Over.not_full_map_ofHom_int_zero`,
  `PaperLib.CategoryTheory.Over.not_nonempty_full_map_ofHom_int_zero`,
  `PaperLib.CategoryTheory.Over.not_isIso_mapPullbackAdj_unit_ofHom_int_zero`: positive and
  negative monomorphism witnesses on integer slices in `Type 0`.

## Implementation notes

* section overview of slice post-composition and coslice
  pre-composition functors and their base-change adjunctions.
*
  `PaperLib.CategoryTheory.Under.isIso_right`,
  `PaperLib.CategoryTheory.Over.faithful_map`,
  `PaperLib.CategoryTheory.Over.reflectsIsomorphisms_map`,
  `PaperLib.CategoryTheory.Under.faithful_map`,
  `PaperLib.CategoryTheory.Under.reflectsIsomorphisms_map`,
  `PaperLib.CategoryTheory.Under.isPushout_pushout_map_right`.
*
  `PaperLib.CategoryTheory.Over.fullyFaithfulMapOfMono`,
  `PaperLib.CategoryTheory.Over.fullyFaithfulMapOfMono_preimage`,
  `PaperLib.CategoryTheory.Over.fullyFaithfulMapOfMono_preimage_left`,
  `PaperLib.CategoryTheory.Over.full_map_of_mono`,
  `PaperLib.CategoryTheory.Over.mono_of_full_map`,
  `PaperLib.CategoryTheory.Over.full_map_iff_mono`,
  `PaperLib.CategoryTheory.Over.nonempty_full_map_iff_mono`,
  `PaperLib.CategoryTheory.Over.nonempty_fullyFaithful_map_iff_mono`,
  `PaperLib.CategoryTheory.Over.tfae_mono_full_map`,
  `PaperLib.CategoryTheory.Under.fullyFaithfulMapOfEpi`,
  `PaperLib.CategoryTheory.Under.fullyFaithfulMapOfEpi_preimage`,
  `PaperLib.CategoryTheory.Under.fullyFaithfulMapOfEpi_preimage_right`,
  `PaperLib.CategoryTheory.Under.full_map_of_epi`,
  `PaperLib.CategoryTheory.Under.epi_of_full_map`,
  `PaperLib.CategoryTheory.Under.full_map_iff_epi`,
  `PaperLib.CategoryTheory.Under.nonempty_full_map_iff_epi`,
  `PaperLib.CategoryTheory.Under.nonempty_fullyFaithful_map_iff_epi`,
  `PaperLib.CategoryTheory.Under.tfae_epi_full_map`.
*
  `PaperLib.CategoryTheory.Over.mapPullbackAdj_unit_app_left_fst`,
  `PaperLib.CategoryTheory.Over.mapPullbackAdj_unit_app_left_snd`,
  `PaperLib.CategoryTheory.Over.splitMonoMapPullbackAdjUnitAppLeft`,
  `PaperLib.CategoryTheory.Over.splitMonoMapPullbackAdjUnitAppLeft_def`,
  `PaperLib.CategoryTheory.Over.splitMonoMapPullbackAdjUnitAppLeft_retraction`,
  `PaperLib.CategoryTheory.Over.isSplitMono_mapPullbackAdj_unit_app_left`,
  `PaperLib.CategoryTheory.Over.mono_of_isIso_mapPullbackAdj_unit_app_mk_id`,
  `PaperLib.CategoryTheory.Over.isIso_mapPullbackAdj_unit_iff_mono`,
  `PaperLib.CategoryTheory.Over.isIso_mapPullbackAdj_unit_app_mk_id_iff_mono`,
  `PaperLib.CategoryTheory.Over.tfae_mono_mapPullbackAdj_unit`,
  `PaperLib.CategoryTheory.Under.inl_mapPushoutAdj_counit_app_right`,
  `PaperLib.CategoryTheory.Under.inr_mapPushoutAdj_counit_app_right`,
  `PaperLib.CategoryTheory.Under.splitEpiMapPushoutAdjCounitAppRight`,
  `PaperLib.CategoryTheory.Under.splitEpiMapPushoutAdjCounitAppRight_def`,
  `PaperLib.CategoryTheory.Under.splitEpiMapPushoutAdjCounitAppRight_section`,
  `PaperLib.CategoryTheory.Under.isSplitEpi_mapPushoutAdj_counit_app_right`,
  `PaperLib.CategoryTheory.Under.epi_of_isIso_mapPushoutAdj_counit_app_mk_id`,
  `PaperLib.CategoryTheory.Under.isIso_mapPushoutAdj_counit_iff_epi`,
  `PaperLib.CategoryTheory.Under.isIso_mapPushoutAdj_counit_app_mk_id_iff_epi`,
  `PaperLib.CategoryTheory.Under.tfae_epi_mapPushoutAdj_counit`.
*
  `PaperLib.CategoryTheory.Over.mono_ofHom_int_mul_two`,
  `PaperLib.CategoryTheory.Over.nonempty_fullyFaithful_map_ofHom_int_mul_two`,
  `PaperLib.CategoryTheory.Over.isIso_mapPullbackAdj_unit_ofHom_int_mul_two`,
  `PaperLib.CategoryTheory.Over.not_mono_ofHom_int_zero`,
  `PaperLib.CategoryTheory.Over.not_full_map_ofHom_int_zero`,
  `PaperLib.CategoryTheory.Over.not_nonempty_full_map_ofHom_int_zero`,
  `PaperLib.CategoryTheory.Over.not_isIso_mapPullbackAdj_unit_ofHom_int_zero`.

## References

* Francis Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*,
  Encyclopedia of Mathematics and its Applications, Vol. 50, Cambridge University Press, 1994,
  ISBN 0-521-44178-1, doi:10.1017/cbo9780511525858.
* Peter T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*, Vol. 1, Oxford
  University Press, 2002, ISBN 978-0-19-853425-9, doi:10.1093/oso/9780198515982.001.0001.
* Saunders Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics,
  Vol. 5, Springer-Verlag, 1971, doi:10.1007/978-1-4612-9839-7.
* Emily Riehl, *Category Theory in Context*, Dover Publications, 2017, ISBN 048680903X.
* Axel Osmond, *On coslices and commas of locally finitely presentable categories*,
  arXiv:2104.06537 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open Category Limits

universe v u

namespace Over

section General

variable {C : Type u} [Category.{v} C]

/-- For any morphism `f : X ⟶ Y`, the covariant slice post-composition functor
`Over.map f : Over X ⥤ Over Y` is faithful. -/
scoped instance faithful_map {X Y : C} (f : X ⟶ Y) :
    (_root_.CategoryTheory.Over.map f).Faithful where
  map_injective h := by
    have hleft := congrArg _root_.CategoryTheory.Over.Hom.left h
    exact _root_.CategoryTheory.Over.OverMorphism.ext hleft

/-- For any morphism `f : X ⟶ Y`, the covariant slice post-composition functor
`Over.map f : Over X ⥤ Over Y` reflects isomorphisms. -/
scoped instance reflectsIsomorphisms_map {X Y : C} (f : X ⟶ Y) :
    (_root_.CategoryTheory.Over.map f).ReflectsIsomorphisms where
  reflects φ _ := by
    have : IsIso (((_root_.CategoryTheory.Over.map f).map φ).left) := inferInstance
    have : IsIso ((_root_.CategoryTheory.Over.forget X).map φ) := this
    exact isIso_of_reflects_iso φ (_root_.CategoryTheory.Over.forget X)

/-- When `f : X ⟶ Y` is a monomorphism, the slice post-composition functor
`Over.map f : Over X ⥤ Over Y` is canonically fully faithful, lifting any morphism over `Y` by
right-cancelling `f`. -/
@[expose]
def fullyFaithfulMapOfMono {X Y : C} (f : X ⟶ Y) [Mono f] :
    (_root_.CategoryTheory.Over.map f).FullyFaithful where
  preimage ψ := _root_.CategoryTheory.Over.homMk ψ.left <| by
    rw [← cancel_mono f, Category.assoc]
    exact _root_.CategoryTheory.Over.w ψ

/-- Explicit formula for the preimage of a morphism under `fullyFaithfulMapOfMono f`. -/
theorem fullyFaithfulMapOfMono_preimage {X Y : C} (f : X ⟶ Y) [Mono f] {A B : Over X}
    (ψ : (_root_.CategoryTheory.Over.map f).obj A ⟶
      (_root_.CategoryTheory.Over.map f).obj B) :
    (fullyFaithfulMapOfMono f).preimage ψ =
      _root_.CategoryTheory.Over.homMk (U := A) (V := B) ψ.left
        (by rw [← cancel_mono f, Category.assoc]; exact _root_.CategoryTheory.Over.w ψ) :=
  rfl

/-- The underlying morphism of `(fullyFaithfulMapOfMono f).preimage ψ` is `ψ.left`. -/
@[simp, grind =]
theorem fullyFaithfulMapOfMono_preimage_left {X Y : C} (f : X ⟶ Y) [Mono f] {A B : Over X}
    (ψ : (_root_.CategoryTheory.Over.map f).obj A ⟶
      (_root_.CategoryTheory.Over.map f).obj B) :
    ((fullyFaithfulMapOfMono f).preimage ψ).left = ψ.left :=
  rfl

/-- When `f : X ⟶ Y` is a monomorphism, the slice post-composition functor
`Over.map f : Over X ⥤ Over Y` is full, without any pullback assumption on `C`. -/
scoped instance full_map_of_mono {X Y : C} (f : X ⟶ Y) [Mono f] :
    (_root_.CategoryTheory.Over.map f).Full :=
  (fullyFaithfulMapOfMono f).full

/-- If the slice post-composition functor `Over.map f : Over X ⥤ Over Y` is full, then
`f : X ⟶ Y` is a monomorphism in `C`, without any pullback assumption on `C`. -/
theorem mono_of_full_map {X Y : C} (f : X ⟶ Y) [(_root_.CategoryTheory.Over.map f).Full] :
    Mono f where
  right_cancellation {Z} g₁ g₂ hg := by
    let ψ : (_root_.CategoryTheory.Over.map f).obj (_root_.CategoryTheory.Over.mk g₁) ⟶
        (_root_.CategoryTheory.Over.map f).obj (_root_.CategoryTheory.Over.mk g₂) :=
      _root_.CategoryTheory.Over.homMk (𝟙 Z) (by simpa using hg.symm)
    obtain ⟨φ, hφ⟩ := (_root_.CategoryTheory.Over.map f).map_surjective ψ
    have hleft : φ.left = 𝟙 Z := congrArg _root_.CategoryTheory.Over.Hom.left hφ
    have hw : φ.left ≫ g₂ = g₁ := _root_.CategoryTheory.Over.w φ
    simpa [hleft] using hw.symm

/-- For any morphism `f : X ⟶ Y` in an arbitrary category `C`, the slice post-composition functor
`Over.map f : Over X ⥤ Over Y` is full if and only if `f` is a monomorphism. -/
@[grind =]
theorem full_map_iff_mono {X Y : C} (f : X ⟶ Y) :
    (_root_.CategoryTheory.Over.map f).Full ↔ Mono f :=
  ⟨fun _ ↦ mono_of_full_map f, fun _ ↦ inferInstance⟩

/-- `Nonempty` form of `PaperLib.CategoryTheory.Over.full_map_iff_mono`:
`Nonempty (Over.map f).Full` holds if and only if `f : X ⟶ Y` is a monomorphism. -/
theorem nonempty_full_map_iff_mono {X Y : C} (f : X ⟶ Y) :
    Nonempty (_root_.CategoryTheory.Over.map f).Full ↔ Mono f :=
  ⟨fun ⟨_⟩ ↦ mono_of_full_map f, fun _ ↦ ⟨inferInstance⟩⟩

/-- For any morphism `f : X ⟶ Y` in an arbitrary category `C`, `Over.map f : Over X ⥤ Over Y`
admits a `FullyFaithful` structure if and only if `f` is a monomorphism. -/
@[grind =]
theorem nonempty_fullyFaithful_map_iff_mono {X Y : C} (f : X ⟶ Y) :
    Nonempty (_root_.CategoryTheory.Over.map f).FullyFaithful ↔ Mono f :=
  ⟨fun ⟨h⟩ ↦
    have : (_root_.CategoryTheory.Over.map f).Full := h.full
    mono_of_full_map f,
    fun _ ↦ ⟨fullyFaithfulMapOfMono f⟩⟩

/-- Pullback-free three-way equivalence between `Mono f`, fullness of `Over.map f`, and full
faithfulness of `Over.map f`. -/
theorem tfae_mono_full_map {X Y : C} (f : X ⟶ Y) :
    List.TFAE
      [Mono f, (_root_.CategoryTheory.Over.map f).Full,
        Nonempty (_root_.CategoryTheory.Over.map f).FullyFaithful] := by
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    full_map_iff_mono, nonempty_fullyFaithful_map_iff_mono, iff_self, and_self]

end General

section Pullback

variable {C : Type u} [Category.{v} C]

/-- Composing the underlying morphism of `(Over.mapPullbackAdj f).unit.app A` with the first
pullback projection recovers the identity on `A.left`. -/
@[reassoc]
theorem mapPullbackAdj_unit_app_left_fst {X Y : C} (f : X ⟶ Y) [HasPullbacksAlong f]
    (A : Over X) :
    ((_root_.CategoryTheory.Over.mapPullbackAdj f).unit.app A).left ≫
        pullback.fst (A.hom ≫ f) f = 𝟙 A.left := by
  simp

/-- Composing the underlying morphism of `(Over.mapPullbackAdj f).unit.app A` with the second
pullback projection recovers the structure morphism `A.hom`. -/
@[reassoc]
theorem mapPullbackAdj_unit_app_left_snd {X Y : C} (f : X ⟶ Y) [HasPullbacksAlong f]
    (A : Over X) :
    ((_root_.CategoryTheory.Over.mapPullbackAdj f).unit.app A).left ≫
        pullback.snd (A.hom ≫ f) f = A.hom := by
  simp

/-- For every `f : X ⟶ Y` admitting pullbacks and `A : Over X`, the underlying morphism of
`(Over.mapPullbackAdj f).unit.app A` is a split monomorphism with retraction
`pullback.fst (A.hom ≫ f) f`. -/
@[expose]
noncomputable def splitMonoMapPullbackAdjUnitAppLeft {X Y : C} (f : X ⟶ Y)
    [HasPullbacksAlong f] (A : Over X) :
    SplitMono (((_root_.CategoryTheory.Over.mapPullbackAdj f).unit.app A).left) where
  retraction := pullback.fst (A.hom ≫ f) f
  id := mapPullbackAdj_unit_app_left_fst f A

/-- Definitional unfolding of `splitMonoMapPullbackAdjUnitAppLeft f A`. -/
theorem splitMonoMapPullbackAdjUnitAppLeft_def {X Y : C} (f : X ⟶ Y) [HasPullbacksAlong f]
    (A : Over X) :
    splitMonoMapPullbackAdjUnitAppLeft f A =
      ⟨pullback.fst (A.hom ≫ f) f, mapPullbackAdj_unit_app_left_fst f A⟩ :=
  rfl

/-- The retraction of `splitMonoMapPullbackAdjUnitAppLeft f A` is `pullback.fst (A.hom ≫ f) f`. -/
@[simp, grind =]
theorem splitMonoMapPullbackAdjUnitAppLeft_retraction {X Y : C} (f : X ⟶ Y)
    [HasPullbacksAlong f] (A : Over X) :
    (splitMonoMapPullbackAdjUnitAppLeft f A).retraction = pullback.fst (A.hom ≫ f) f :=
  rfl

/-- The underlying morphism of `(Over.mapPullbackAdj f).unit.app A` is a split monomorphism in
`C`. -/
scoped instance isSplitMono_mapPullbackAdj_unit_app_left {X Y : C} (f : X ⟶ Y)
    [HasPullbacksAlong f] (A : Over X) :
    IsSplitMono (((_root_.CategoryTheory.Over.mapPullbackAdj f).unit.app A).left) :=
  ⟨⟨splitMonoMapPullbackAdjUnitAppLeft f A⟩⟩

/-- If the unit component of `Over.mapPullbackAdj f` at the terminal slice object
`Over.mk (𝟙 X)` is an isomorphism in `Over X`, then `f : X ⟶ Y` is a monomorphism. -/
theorem mono_of_isIso_mapPullbackAdj_unit_app_mk_id {X Y : C} (f : X ⟶ Y)
    [HasPullbacksAlong f]
    [IsIso ((_root_.CategoryTheory.Over.mapPullbackAdj f).unit.app
      (_root_.CategoryTheory.Over.mk (𝟙 X)))] : Mono f where
  right_cancellation {Z} g₁ g₂ hg := by
    let η₀ := (_root_.CategoryTheory.Over.mapPullbackAdj f).unit.app
      (_root_.CategoryTheory.Over.mk (𝟙 X))
    have hfst : η₀.left ≫ pullback.fst ((_root_.CategoryTheory.Over.mk (𝟙 X)).hom ≫ f) f = 𝟙 X :=
      mapPullbackAdj_unit_app_left_fst f (_root_.CategoryTheory.Over.mk (𝟙 X))
    have hsnd : η₀.left ≫ pullback.snd ((_root_.CategoryTheory.Over.mk (𝟙 X)).hom ≫ f) f = 𝟙 X :=
      mapPullbackAdj_unit_app_left_snd f (_root_.CategoryTheory.Over.mk (𝟙 X))
    have heq :
        pullback.fst ((_root_.CategoryTheory.Over.mk (𝟙 X)).hom ≫ f) f =
          pullback.snd ((_root_.CategoryTheory.Over.mk (𝟙 X)).hom ≫ f) f :=
      (cancel_epi η₀.left).mp (hfst.trans hsnd.symm)
    let l : Z ⟶ Limits.pullback ((_root_.CategoryTheory.Over.mk (𝟙 X)).hom ≫ f) f :=
      pullback.lift g₁ g₂ (by simpa using hg)
    calc
      g₁ = l ≫ pullback.fst ((_root_.CategoryTheory.Over.mk (𝟙 X)).hom ≫ f) f :=
        (pullback.lift_fst _ _ _).symm
      _ = l ≫ pullback.snd ((_root_.CategoryTheory.Over.mk (𝟙 X)).hom ≫ f) f := by rw [heq]
      _ = g₂ := pullback.lift_snd _ _ _

/-- For a morphism `f : X ⟶ Y` admitting pullbacks, the unit of `Over.mapPullbackAdj f` is a
natural isomorphism if and only if `f` is a monomorphism. -/
@[grind =]
theorem isIso_mapPullbackAdj_unit_iff_mono {X Y : C} (f : X ⟶ Y) [HasPullbacksAlong f] :
    IsIso (_root_.CategoryTheory.Over.mapPullbackAdj f).unit ↔ Mono f :=
  ⟨fun _ ↦ mono_of_isIso_mapPullbackAdj_unit_app_mk_id f, fun _ ↦ inferInstance⟩

/-- For a morphism `f : X ⟶ Y` admitting pullbacks, the unit component of
`Over.mapPullbackAdj f` at the terminal slice object `Over.mk (𝟙 X)` is an isomorphism in
`Over X` if and only if `f` is a monomorphism. -/
theorem isIso_mapPullbackAdj_unit_app_mk_id_iff_mono {X Y : C} (f : X ⟶ Y)
    [HasPullbacksAlong f] :
    IsIso ((_root_.CategoryTheory.Over.mapPullbackAdj f).unit.app
      (_root_.CategoryTheory.Over.mk (𝟙 X))) ↔ Mono f :=
  ⟨fun _ ↦ mono_of_isIso_mapPullbackAdj_unit_app_mk_id f, fun _ ↦ inferInstance⟩

/-- For a morphism `f : X ⟶ Y` admitting pullbacks, `Mono f`, invertibility of the unit of
`Over.mapPullbackAdj f`, and invertibility of its single component at `Over.mk (𝟙 X)` are
equivalent. -/
theorem tfae_mono_mapPullbackAdj_unit {X Y : C} (f : X ⟶ Y) [HasPullbacksAlong f] :
    List.TFAE
      [Mono f,
        IsIso (_root_.CategoryTheory.Over.mapPullbackAdj f).unit,
        IsIso ((_root_.CategoryTheory.Over.mapPullbackAdj f).unit.app
          (_root_.CategoryTheory.Over.mk (𝟙 X)))] := by
  rw [isIso_mapPullbackAdj_unit_iff_mono, isIso_mapPullbackAdj_unit_app_mk_id_iff_mono]
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    iff_self, and_self]

end Pullback

section IntWitnesses

/-- The integer doubling morphism `n ↦ 2 * n` in `Type 0` is a monomorphism. -/
theorem mono_ofHom_int_mul_two : Mono (TypeCat.ofHom (fun n : ℤ ↦ 2 * n)) := by
  rw [mono_iff_injective]
  intro a b hab
  have hab' : 2 * a = 2 * b := hab
  have h2 : (2 : ℤ) ≠ 0 := by decide
  calc
    a = 2 * a / 2 := (Int.mul_ediv_cancel_left a h2).symm
    _ = 2 * b / 2 := congrArg (· / 2) hab'
    _ = b := Int.mul_ediv_cancel_left b h2

/-- Slice post-composition along the integer doubling morphism `n ↦ 2 * n` in `Type 0` is fully
faithful. -/
theorem nonempty_fullyFaithful_map_ofHom_int_mul_two :
    Nonempty (_root_.CategoryTheory.Over.map (TypeCat.ofHom (fun n : ℤ ↦ 2 * n))).FullyFaithful :=
  (nonempty_fullyFaithful_map_iff_mono _).mpr mono_ofHom_int_mul_two

/-- The unit of `Over.mapPullbackAdj` along the integer doubling morphism `n ↦ 2 * n` in `Type 0`
is a natural isomorphism. -/
theorem isIso_mapPullbackAdj_unit_ofHom_int_mul_two :
    IsIso (_root_.CategoryTheory.Over.mapPullbackAdj (TypeCat.ofHom (fun n : ℤ ↦ 2 * n))).unit :=
  (isIso_mapPullbackAdj_unit_iff_mono _).mpr mono_ofHom_int_mul_two

/-- The constant zero morphism `n ↦ 0` on `ℤ` in `Type 0` is not a monomorphism. -/
theorem not_mono_ofHom_int_zero : ¬ Mono (TypeCat.ofHom (Function.const ℤ (0 : ℤ))) := by
  rw [mono_iff_injective]
  intro hinj
  have h01 : (0 : ℤ) = 1 := @hinj 0 1 rfl
  omega

/-- Slice post-composition along the constant zero morphism `n ↦ 0` on `ℤ` in `Type 0` is not
full. -/
theorem not_full_map_ofHom_int_zero :
    ¬ (_root_.CategoryTheory.Over.map (TypeCat.ofHom (Function.const ℤ (0 : ℤ)))).Full :=
  mt (full_map_iff_mono _).mp not_mono_ofHom_int_zero

/-- `Nonempty` form of `PaperLib.CategoryTheory.Over.not_full_map_ofHom_int_zero`: slice
post-composition along the constant zero morphism `n ↦ 0` on `ℤ` in `Type 0` admits no
`Functor.Full` witness. -/
theorem not_nonempty_full_map_ofHom_int_zero :
    ¬ Nonempty (_root_.CategoryTheory.Over.map (TypeCat.ofHom (Function.const ℤ (0 : ℤ)))).Full :=
  mt (nonempty_full_map_iff_mono _).mp not_mono_ofHom_int_zero

/-- The unit of `Over.mapPullbackAdj` along the constant zero morphism `n ↦ 0` on `ℤ` in `Type 0`
is not a natural isomorphism. -/
theorem not_isIso_mapPullbackAdj_unit_ofHom_int_zero :
    ¬ IsIso (_root_.CategoryTheory.Over.mapPullbackAdj
        (TypeCat.ofHom (Function.const ℤ (0 : ℤ)))).unit :=
  mt (isIso_mapPullbackAdj_unit_iff_mono _).mp not_mono_ofHom_int_zero

end IntWitnesses

end Over

namespace Under

section General

/-- The underlying morphism of an isomorphism in `Under X` is an isomorphism. -/
scoped instance isIso_right {T : Type u} [Category.{v} T] {X : T} {f g : Under X} (φ : f ⟶ g)
    [IsIso φ] : IsIso φ.right :=
  (_root_.CategoryTheory.Under.forget X).map_isIso φ

variable {C : Type u} [Category.{v} C]

/-- For any morphism `f : X ⟶ Y`, the contravariant coslice pre-composition functor
`Under.map f : Under Y ⥤ Under X` is faithful. -/
scoped instance faithful_map {X Y : C} (f : X ⟶ Y) :
    (_root_.CategoryTheory.Under.map f).Faithful where
  map_injective h := by
    have hright := congrArg _root_.CategoryTheory.Under.Hom.right h
    exact _root_.CategoryTheory.Under.UnderMorphism.ext hright

/-- For any morphism `f : X ⟶ Y`, the contravariant coslice pre-composition functor
`Under.map f : Under Y ⥤ Under X` reflects isomorphisms. -/
scoped instance reflectsIsomorphisms_map {X Y : C} (f : X ⟶ Y) :
    (_root_.CategoryTheory.Under.map f).ReflectsIsomorphisms where
  reflects φ _ := by
    have : IsIso (((_root_.CategoryTheory.Under.map f).map φ).right) := inferInstance
    have : IsIso ((_root_.CategoryTheory.Under.forget Y).map φ) := this
    exact isIso_of_reflects_iso φ (_root_.CategoryTheory.Under.forget Y)

/-- When `f : X ⟶ Y` is an epimorphism, the coslice pre-composition functor
`Under.map f : Under Y ⥤ Under X` is canonically fully faithful, lifting any morphism under `X` by
left-cancelling `f`. -/
@[expose]
def fullyFaithfulMapOfEpi {X Y : C} (f : X ⟶ Y) [Epi f] :
    (_root_.CategoryTheory.Under.map f).FullyFaithful where
  preimage ψ := _root_.CategoryTheory.Under.homMk ψ.right <| by
    rw [← cancel_epi f, ← Category.assoc]
    exact _root_.CategoryTheory.Under.w ψ

/-- Explicit formula for the preimage of a morphism under `fullyFaithfulMapOfEpi f`. -/
theorem fullyFaithfulMapOfEpi_preimage {X Y : C} (f : X ⟶ Y) [Epi f] {A B : Under Y}
    (ψ : (_root_.CategoryTheory.Under.map f).obj A ⟶
      (_root_.CategoryTheory.Under.map f).obj B) :
    (fullyFaithfulMapOfEpi f).preimage ψ =
      _root_.CategoryTheory.Under.homMk (U := A) (V := B) ψ.right
        (by rw [← cancel_epi f, ← Category.assoc]; exact _root_.CategoryTheory.Under.w ψ) :=
  rfl

/-- The underlying morphism of `(fullyFaithfulMapOfEpi f).preimage ψ` is `ψ.right`. -/
@[simp, grind =]
theorem fullyFaithfulMapOfEpi_preimage_right {X Y : C} (f : X ⟶ Y) [Epi f] {A B : Under Y}
    (ψ : (_root_.CategoryTheory.Under.map f).obj A ⟶
      (_root_.CategoryTheory.Under.map f).obj B) :
    ((fullyFaithfulMapOfEpi f).preimage ψ).right = ψ.right :=
  rfl

/-- When `f : X ⟶ Y` is an epimorphism, the coslice pre-composition functor
`Under.map f : Under Y ⥤ Under X` is full, without any pushout assumption on `C`. -/
scoped instance full_map_of_epi {X Y : C} (f : X ⟶ Y) [Epi f] :
    (_root_.CategoryTheory.Under.map f).Full :=
  (fullyFaithfulMapOfEpi f).full

/-- If the coslice pre-composition functor `Under.map f : Under Y ⥤ Under X` is full, then
`f : X ⟶ Y` is an epimorphism in `C`, without any pushout assumption on `C`. -/
theorem epi_of_full_map {X Y : C} (f : X ⟶ Y) [(_root_.CategoryTheory.Under.map f).Full] :
    Epi f where
  left_cancellation {Z} h₁ h₂ hh := by
    let ψ : (_root_.CategoryTheory.Under.map f).obj (_root_.CategoryTheory.Under.mk h₁) ⟶
        (_root_.CategoryTheory.Under.map f).obj (_root_.CategoryTheory.Under.mk h₂) :=
      _root_.CategoryTheory.Under.homMk (𝟙 Z) (by simpa using hh)
    obtain ⟨φ, hφ⟩ := (_root_.CategoryTheory.Under.map f).map_surjective ψ
    have hright : φ.right = 𝟙 Z := congrArg _root_.CategoryTheory.Under.Hom.right hφ
    have hw : h₁ ≫ φ.right = h₂ := _root_.CategoryTheory.Under.w φ
    simpa [hright] using hw

/-- For any morphism `f : X ⟶ Y` in an arbitrary category `C`, the coslice pre-composition functor
`Under.map f : Under Y ⥤ Under X` is full if and only if `f` is an epimorphism. -/
@[grind =]
theorem full_map_iff_epi {X Y : C} (f : X ⟶ Y) :
    (_root_.CategoryTheory.Under.map f).Full ↔ Epi f :=
  ⟨fun _ ↦ epi_of_full_map f, fun _ ↦ inferInstance⟩

/-- `Nonempty` form of `PaperLib.CategoryTheory.Under.full_map_iff_epi`:
`Nonempty (Under.map f).Full` holds if and only if `f : X ⟶ Y` is an epimorphism. -/
theorem nonempty_full_map_iff_epi {X Y : C} (f : X ⟶ Y) :
    Nonempty (_root_.CategoryTheory.Under.map f).Full ↔ Epi f :=
  ⟨fun ⟨_⟩ ↦ epi_of_full_map f, fun _ ↦ ⟨inferInstance⟩⟩

/-- For any morphism `f : X ⟶ Y` in an arbitrary category `C`, `Under.map f : Under Y ⥤ Under X`
admits a `FullyFaithful` structure if and only if `f` is an epimorphism. -/
@[grind =]
theorem nonempty_fullyFaithful_map_iff_epi {X Y : C} (f : X ⟶ Y) :
    Nonempty (_root_.CategoryTheory.Under.map f).FullyFaithful ↔ Epi f :=
  ⟨fun ⟨h⟩ ↦
    have : (_root_.CategoryTheory.Under.map f).Full := h.full
    epi_of_full_map f,
    fun _ ↦ ⟨fullyFaithfulMapOfEpi f⟩⟩

/-- Pushout-free three-way equivalence between `Epi f`, fullness of `Under.map f`, and full
faithfulness of `Under.map f`. -/
theorem tfae_epi_full_map {X Y : C} (f : X ⟶ Y) :
    List.TFAE
      [Epi f, (_root_.CategoryTheory.Under.map f).Full,
        Nonempty (_root_.CategoryTheory.Under.map f).FullyFaithful] := by
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    full_map_iff_epi, nonempty_fullyFaithful_map_iff_epi, iff_self, and_self]

end General

section Pushout

variable {C : Type u} [Category.{v} C]

/-- Cobase change along `f : S ⟶ T` of a morphism `g : A ⟶ B` under `S` is the pushout of
`g.right` along the injection `A.right ⟶ A ⨿_S T`: the square formed by `g.right`, the two first
pushout injections, and `((Under.pushout f).map g).right` is cocartesian. -/
theorem isPushout_pushout_map_right {S T : C} (f : S ⟶ T) [HasPushoutsAlong f]
    {A B : Under S} (g : A ⟶ B) :
    IsPushout g.right (pushout.inl A.hom f) (pushout.inl B.hom f)
      ((_root_.CategoryTheory.Under.pushout f).map g).right :=
  IsPushout.of_left (by simpa using IsPushout.of_hasPushout B.hom f) (by simp)
    (IsPushout.of_hasPushout A.hom f)

private lemma mapPushoutAdj_counit_app_right {X Y : C} (f : X ⟶ Y) [HasPushoutsAlong f]
    (B : Under Y) :
    ((_root_.CategoryTheory.Under.mapPushoutAdj f).counit.app B).right =
      pushout.desc (𝟙 B.right) B.hom (by simp) :=
  congrArg _root_.CategoryTheory.Under.Hom.right
    (_root_.CategoryTheory.Under.mapPushoutAdj_counit_app f B)

/-- Precomposing the underlying morphism of `(Under.mapPushoutAdj f).counit.app B` with the first
pushout injection recovers the identity on `B.right`. -/
@[reassoc]
theorem inl_mapPushoutAdj_counit_app_right {X Y : C} (f : X ⟶ Y) [HasPushoutsAlong f]
    (B : Under Y) :
    pushout.inl (f ≫ B.hom) f ≫
        ((_root_.CategoryTheory.Under.mapPushoutAdj f).counit.app B).right = 𝟙 B.right := by
  rw [mapPushoutAdj_counit_app_right, pushout.inl_desc]

/-- Precomposing the underlying morphism of `(Under.mapPushoutAdj f).counit.app B` with the second
pushout injection recovers the costructure morphism `B.hom`. -/
@[reassoc]
theorem inr_mapPushoutAdj_counit_app_right {X Y : C} (f : X ⟶ Y) [HasPushoutsAlong f]
    (B : Under Y) :
    pushout.inr (f ≫ B.hom) f ≫
        ((_root_.CategoryTheory.Under.mapPushoutAdj f).counit.app B).right = B.hom := by
  rw [mapPushoutAdj_counit_app_right, pushout.inr_desc]

/-- For every `f : X ⟶ Y` admitting pushouts and `B : Under Y`, the underlying morphism of
`(Under.mapPushoutAdj f).counit.app B` is a split epimorphism with section
`pushout.inl (f ≫ B.hom) f`. -/
@[expose]
noncomputable def splitEpiMapPushoutAdjCounitAppRight {X Y : C} (f : X ⟶ Y)
    [HasPushoutsAlong f] (B : Under Y) :
    SplitEpi (((_root_.CategoryTheory.Under.mapPushoutAdj f).counit.app B).right) where
  section_ := pushout.inl (f ≫ B.hom) f
  id := inl_mapPushoutAdj_counit_app_right f B

/-- Definitional unfolding of `splitEpiMapPushoutAdjCounitAppRight f B`. -/
theorem splitEpiMapPushoutAdjCounitAppRight_def {X Y : C} (f : X ⟶ Y) [HasPushoutsAlong f]
    (B : Under Y) :
    splitEpiMapPushoutAdjCounitAppRight f B =
      ⟨pushout.inl (f ≫ B.hom) f, inl_mapPushoutAdj_counit_app_right f B⟩ :=
  rfl

/-- The section of `splitEpiMapPushoutAdjCounitAppRight f B` is `pushout.inl (f ≫ B.hom) f`. -/
@[simp, grind =]
theorem splitEpiMapPushoutAdjCounitAppRight_section {X Y : C} (f : X ⟶ Y)
    [HasPushoutsAlong f] (B : Under Y) :
    (splitEpiMapPushoutAdjCounitAppRight f B).section_ = pushout.inl (f ≫ B.hom) f :=
  rfl

/-- The underlying morphism of `(Under.mapPushoutAdj f).counit.app B` is a split epimorphism in
`C`. -/
scoped instance isSplitEpi_mapPushoutAdj_counit_app_right {X Y : C} (f : X ⟶ Y)
    [HasPushoutsAlong f] (B : Under Y) :
    IsSplitEpi (((_root_.CategoryTheory.Under.mapPushoutAdj f).counit.app B).right) :=
  ⟨⟨splitEpiMapPushoutAdjCounitAppRight f B⟩⟩

/-- If the counit component of `Under.mapPushoutAdj f` at the initial coslice object
`Under.mk (𝟙 Y)` is an isomorphism in `Under Y`, then `f : X ⟶ Y` is an epimorphism. -/
theorem epi_of_isIso_mapPushoutAdj_counit_app_mk_id {X Y : C} (f : X ⟶ Y)
    [HasPushoutsAlong f]
    [IsIso ((_root_.CategoryTheory.Under.mapPushoutAdj f).counit.app
      (_root_.CategoryTheory.Under.mk (𝟙 Y)))] : Epi f where
  left_cancellation {Z} h₁ h₂ hh := by
    let ε₀ := (_root_.CategoryTheory.Under.mapPushoutAdj f).counit.app
      (_root_.CategoryTheory.Under.mk (𝟙 Y))
    have hinl : pushout.inl (f ≫ (_root_.CategoryTheory.Under.mk (𝟙 Y)).hom) f ≫ ε₀.right = 𝟙 Y :=
      inl_mapPushoutAdj_counit_app_right f (_root_.CategoryTheory.Under.mk (𝟙 Y))
    have hinr : pushout.inr (f ≫ (_root_.CategoryTheory.Under.mk (𝟙 Y)).hom) f ≫ ε₀.right = 𝟙 Y :=
      inr_mapPushoutAdj_counit_app_right f (_root_.CategoryTheory.Under.mk (𝟙 Y))
    have heq :
        pushout.inl (f ≫ (_root_.CategoryTheory.Under.mk (𝟙 Y)).hom) f =
          pushout.inr (f ≫ (_root_.CategoryTheory.Under.mk (𝟙 Y)).hom) f :=
      (cancel_mono ε₀.right).mp (hinl.trans hinr.symm)
    let d : Limits.pushout (f ≫ (_root_.CategoryTheory.Under.mk (𝟙 Y)).hom) f ⟶ Z :=
      pushout.desc h₁ h₂ (by simpa using hh)
    calc
      h₁ = pushout.inl (f ≫ (_root_.CategoryTheory.Under.mk (𝟙 Y)).hom) f ≫ d :=
        (pushout.inl_desc _ _ _).symm
      _ = pushout.inr (f ≫ (_root_.CategoryTheory.Under.mk (𝟙 Y)).hom) f ≫ d := by rw [heq]
      _ = h₂ := pushout.inr_desc _ _ _

/-- For a morphism `f : X ⟶ Y` admitting pushouts, the counit of `Under.mapPushoutAdj f` is a
natural isomorphism if and only if `f` is an epimorphism. -/
@[grind =]
theorem isIso_mapPushoutAdj_counit_iff_epi {X Y : C} (f : X ⟶ Y) [HasPushoutsAlong f] :
    IsIso (_root_.CategoryTheory.Under.mapPushoutAdj f).counit ↔ Epi f :=
  ⟨fun _ ↦ epi_of_isIso_mapPushoutAdj_counit_app_mk_id f, fun _ ↦ inferInstance⟩

/-- For a morphism `f : X ⟶ Y` admitting pushouts, the counit component of
`Under.mapPushoutAdj f` at the initial coslice object `Under.mk (𝟙 Y)` is an isomorphism in
`Under Y` if and only if `f` is an epimorphism. -/
theorem isIso_mapPushoutAdj_counit_app_mk_id_iff_epi {X Y : C} (f : X ⟶ Y)
    [HasPushoutsAlong f] :
    IsIso ((_root_.CategoryTheory.Under.mapPushoutAdj f).counit.app
      (_root_.CategoryTheory.Under.mk (𝟙 Y))) ↔ Epi f :=
  ⟨fun _ ↦ epi_of_isIso_mapPushoutAdj_counit_app_mk_id f, fun _ ↦ inferInstance⟩

/-- For a morphism `f : X ⟶ Y` admitting pushouts, `Epi f`, invertibility of the counit of
`Under.mapPushoutAdj f`, and invertibility of its single component at `Under.mk (𝟙 Y)` are
equivalent. -/
theorem tfae_epi_mapPushoutAdj_counit {X Y : C} (f : X ⟶ Y) [HasPushoutsAlong f] :
    List.TFAE
      [Epi f,
        IsIso (_root_.CategoryTheory.Under.mapPushoutAdj f).counit,
        IsIso ((_root_.CategoryTheory.Under.mapPushoutAdj f).counit.app
          (_root_.CategoryTheory.Under.mk (𝟙 Y)))] := by
  rw [isIso_mapPushoutAdj_counit_iff_epi, isIso_mapPushoutAdj_counit_app_mk_id_iff_epi]
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    iff_self, and_self]

end Pushout

end Under

end PaperLib.CategoryTheory
