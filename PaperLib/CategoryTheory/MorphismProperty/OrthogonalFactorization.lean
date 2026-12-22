module

public import PaperLib.CategoryTheory.MorphismProperty.UniqueLifting
public import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem

/-!
# Orthogonal Factorization Systems on Categories

This module develops orthogonal factorization systems on arbitrary categories in terms of unique
diagonal lifting (`CategoryTheory.HasUniqueLiftingProperty`), unique left and right lifting classes
(`CategoryTheory.MorphismProperty.ullp` and `CategoryTheory.MorphismProperty.urlp`), and weak
factorization systems (`CategoryTheory.MorphismProperty.IsWeakFactorizationSystem`).

## Main declarations
- `CategoryTheory.MorphismProperty.IsOrthogonalFactorization`,
  `CategoryTheory.MorphismProperty.isOrthogonalFactorization_iff`,
  `CategoryTheory.MorphismProperty.isOrthogonalFactorization_iff_ullp_urlp`,
  `CategoryTheory.MorphismProperty.IsOrthogonalFactorization.mk'`,
  `CategoryTheory.MorphismProperty.IsOrthogonalFactorization.mk_of_ullp_urlp`:
  orthogonal factorization systems on arbitrary categories, characterized equivalently via arrow
  retract stability and unique diagonal lifting or via Galois saturation (`W₂.ullp = W₁` and
  `W₁.urlp = W₂`) together with `HasFactorization W₁ W₂`.
- `CategoryTheory.MorphismProperty.ullp_eq_of_isOrthogonalFactorization`,
  `CategoryTheory.MorphismProperty.urlp_eq_of_isOrthogonalFactorization`,
  `CategoryTheory.MorphismProperty.inf_eq_isomorphisms_of_isOrthogonalFactorization`,
  `CategoryTheory.MorphismProperty.IsOrthogonalFactorization.hasOfPrecompProperty_left`,
  `CategoryTheory.MorphismProperty.IsOrthogonalFactorization.hasOfPostcompProperty_right`:
  Galois fixed-point identities, diagonal intersection `W₁ ⊓ W₂ = isomorphisms C`, and stability
  of `W₁` and `W₂` under retracts, composition, isomorphisms, (co)base change, (co)products, and
  one-sided cancellation.
- `CategoryTheory.MorphismProperty.IsOrthogonalFactorization.of_isomorphisms_le`,
  `CategoryTheory.MorphismProperty.IsOrthogonalFactorization.of_isMultiplicative`,
  `CategoryTheory.MorphismProperty.IsOrthogonalFactorization.left_le_iff_right_le`,
  `CategoryTheory.MorphismProperty.IsOrthogonalFactorization.left_eq_iff_right_eq`,
  `CategoryTheory.MorphismProperty.IsOrthogonalFactorization.op`,
  `CategoryTheory.MorphismProperty.IsOrthogonalFactorization.unop`,
  `CategoryTheory.MorphismProperty.isOrthogonalFactorization_op_iff`:
  automatic retract closure from composition closure and isomorphism containment (Freyd–Kelly
  theorem), mutual determination of left and right classes, and opposite-category duality.
- `CategoryTheory.MorphismProperty.factorizationUniqueIso`,
  `CategoryTheory.MorphismProperty.existsUnique_hom_of_mapFactorizationData`,
  `CategoryTheory.MorphismProperty.factorizationUniqueIso_refl`,
  `CategoryTheory.MorphismProperty.factorizationUniqueIso_trans`:
  canonical unique commuting isomorphism between any two `(W₁, W₂)`-factorizations of a morphism,
  together with reflexivity, symmetry, and transitivity coherence laws.
- `CategoryTheory.MorphismProperty.instIsOrthogonalFactorizationIsomorphismsTop`,
  `CategoryTheory.MorphismProperty.instIsOrthogonalFactorizationTopIsomorphisms`,
  `CategoryTheory.MorphismProperty.instIsOrthogonalFactorizationEpimorphismsMonomorphismsType`,
  `CategoryTheory.MorphismProperty.exists_nontrivial_isOrthogonalFactorization`,
  `CategoryTheory.MorphismProperty.exists_not_isOrthogonalFactorization`:
  canonical trivial orthogonal factorization systems on any category and the non-trivial
  epimorphism–monomorphism orthogonal factorization system on `Type u`, together with non-vacuity
  and non-degeneracy witnesses.

## References

* Axel Osmond, *On Diers theory of Spectrum I : Stable functors and right multi-adjoints*,
  arXiv:2012.00853 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe w v u

namespace CategoryTheory.MorphismProperty

open Category Limits

section DefinitionAndCharacterization

variable {C : Type u} [Category.{v} C]

/-- Two morphism classes `W₁` and `W₂` on a category `C` form an orthogonal factorization system
if they form a weak factorization system (`W₁.rlp = W₂`, `W₂.llp = W₁`, and
`HasFactorization W₁ W₂`) and every morphism in `W₁` has the unique left lifting property against
every morphism in `W₂`. -/
class IsOrthogonalFactorization (W₁ W₂ : MorphismProperty C) :
    Prop extends IsWeakFactorizationSystem W₁ W₂ where
  /-- Unique left-against-right diagonal lifting for all `i ∈ W₁` and `p ∈ W₂`. -/
  hasUniqueLiftingProperty {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y) :
    W₁ i → W₂ p → HasUniqueLiftingProperty i p

namespace IsOrthogonalFactorization

/-- Constructs an `IsOrthogonalFactorization` from `HasFactorization W₁ W₂`, arrow retract
stability of `W₁` and `W₂`, and unique diagonal lifting of `W₁` against `W₂`. -/
theorem mk' (W₁ W₂ : MorphismProperty C) [HasFactorization W₁ W₂]
    [W₁.IsStableUnderRetracts] [W₂.IsStableUnderRetracts]
    (h : ∀ {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y),
      W₁ i → W₂ p → HasUniqueLiftingProperty i p) :
    IsOrthogonalFactorization W₁ W₂ where
  toIsWeakFactorizationSystem :=
    IsWeakFactorizationSystem.mk' W₁ W₂ fun i p hi hp ↦ (h i p hi hp).toHasLiftingProperty
  hasUniqueLiftingProperty i p hi hp := h i p hi hp

/-- Constructs an `IsOrthogonalFactorization` from `HasFactorization W₁ W₂` and the Galois
fixed-point identities `W₂.ullp = W₁` and `W₁.urlp = W₂`. -/
theorem mk_of_ullp_urlp (W₁ W₂ : MorphismProperty C) [HasFactorization W₁ W₂]
    (h₁ : W₂.ullp = W₁) (h₂ : W₁.urlp = W₂) :
    IsOrthogonalFactorization W₁ W₂ := by
  have : W₁.IsStableUnderRetracts := h₁ ▸ inferInstance
  have : W₂.IsStableUnderRetracts := h₂ ▸ inferInstance
  exact mk' W₁ W₂ fun i p hi hp ↦ mem_ullp_iff.mp (h₁.symm ▸ hi) p hp

/-- Every morphism in `W₁` has `HasUniqueLiftingProperty` against every morphism in `W₂` when
`IsOrthogonalFactorization W₁ W₂` holds. -/
theorem hasUniqueLiftingProperty_of_mem {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂] {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y)
    (hi : W₁ i) (hp : W₂ p) :
    HasUniqueLiftingProperty i p :=
  IsOrthogonalFactorization.hasUniqueLiftingProperty i p hi hp

/-- The left class `W₁` of an orthogonal factorization system is closed under arrow retracts. -/
theorem isStableUnderRetracts_left (W₁ W₂ : MorphismProperty C)
    [IsOrthogonalFactorization W₁ W₂] : W₁.IsStableUnderRetracts :=
  llp_eq_of_wfs W₁ W₂ ▸ inferInstance

/-- The right class `W₂` of an orthogonal factorization system is closed under arrow retracts. -/
theorem isStableUnderRetracts_right (W₁ W₂ : MorphismProperty C)
    [IsOrthogonalFactorization W₁ W₂] : W₂.IsStableUnderRetracts :=
  rlp_eq_of_wfs W₁ W₂ ▸ inferInstance

/-- The left class `W₁` of an orthogonal factorization system is invariant under arrow
isomorphisms. -/
theorem respectsIso_left (W₁ W₂ : MorphismProperty C) [IsOrthogonalFactorization W₁ W₂] :
    W₁.RespectsIso := by
  have := isStableUnderRetracts_left W₁ W₂
  infer_instance

/-- The right class `W₂` of an orthogonal factorization system is invariant under arrow
isomorphisms. -/
theorem respectsIso_right (W₁ W₂ : MorphismProperty C) [IsOrthogonalFactorization W₁ W₂] :
    W₂.RespectsIso := by
  have := isStableUnderRetracts_right W₁ W₂
  infer_instance

/-- The left class `W₁` of an orthogonal factorization system contains identities and is closed
under composition. -/
theorem isMultiplicative_left (W₁ W₂ : MorphismProperty C) [IsOrthogonalFactorization W₁ W₂] :
    W₁.IsMultiplicative :=
  llp_eq_of_wfs W₁ W₂ ▸ inferInstance

/-- The right class `W₂` of an orthogonal factorization system contains identities and is closed
under composition. -/
theorem isMultiplicative_right (W₁ W₂ : MorphismProperty C) [IsOrthogonalFactorization W₁ W₂] :
    W₂.IsMultiplicative :=
  rlp_eq_of_wfs W₁ W₂ ▸ inferInstance

/-- The left class `W₁` of an orthogonal factorization system contains all isomorphisms in `C`. -/
theorem isomorphisms_le_left (W₁ W₂ : MorphismProperty C) [IsOrthogonalFactorization W₁ W₂] :
    isomorphisms C ≤ W₁ :=
  llp_eq_of_wfs W₁ W₂ ▸ fun _ _ f hf ↦ by
    have : IsIso f := hf
    exact W₂.llp_of_isIso f

/-- The right class `W₂` of an orthogonal factorization system contains all isomorphisms in `C`. -/
theorem isomorphisms_le_right (W₁ W₂ : MorphismProperty C) [IsOrthogonalFactorization W₁ W₂] :
    isomorphisms C ≤ W₂ :=
  rlp_eq_of_wfs W₁ W₂ ▸ fun _ _ f hf ↦ by
    have : IsIso f := hf
    exact W₁.rlp_of_isIso f

end IsOrthogonalFactorization

/-- In an orthogonal factorization system `(W₁, W₂)`, the left class `W₁` coincides with the
unique left lifting class `W₂.ullp`. -/
theorem ullp_eq_of_isOrthogonalFactorization (W₁ W₂ : MorphismProperty C)
    [IsOrthogonalFactorization W₁ W₂] : W₂.ullp = W₁ :=
  le_antisymm (W₂.ullp_le_llp.trans (llp_eq_of_wfs W₁ W₂).le) fun _ _ i hi ↦
    mem_ullp_iff.mpr fun _ _ p hp ↦
      IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem i p hi hp

/-- In an orthogonal factorization system `(W₁, W₂)`, the right class `W₂` coincides with the
unique right lifting class `W₁.urlp`. -/
theorem urlp_eq_of_isOrthogonalFactorization (W₁ W₂ : MorphismProperty C)
    [IsOrthogonalFactorization W₁ W₂] : W₁.urlp = W₂ :=
  le_antisymm (W₁.urlp_le_rlp.trans (rlp_eq_of_wfs W₁ W₂).le) fun _ _ p hp ↦
    mem_urlp_iff.mpr fun _ _ i hi ↦
      IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem i p hi hp

/-- In an orthogonal factorization system `(W₁, W₂)`, unique left lifting against `W₂` coincides
with ordinary left lifting against `W₂`. -/
theorem ullp_eq_llp_of_isOrthogonalFactorization (W₁ W₂ : MorphismProperty C)
    [IsOrthogonalFactorization W₁ W₂] : W₂.ullp = W₂.llp :=
  (ullp_eq_of_isOrthogonalFactorization W₁ W₂).trans (llp_eq_of_wfs W₁ W₂).symm

/-- In an orthogonal factorization system `(W₁, W₂)`, unique right lifting against `W₁` coincides
with ordinary right lifting against `W₁`. -/
theorem urlp_eq_rlp_of_isOrthogonalFactorization (W₁ W₂ : MorphismProperty C)
    [IsOrthogonalFactorization W₁ W₂] : W₁.urlp = W₁.rlp :=
  (urlp_eq_of_isOrthogonalFactorization W₁ W₂).trans (rlp_eq_of_wfs W₁ W₂).symm

/-- The intersection `W₁ ⊓ W₂` of the two morphism classes in an orthogonal factorization system
is precisely `isomorphisms C`. -/
theorem inf_eq_isomorphisms_of_isOrthogonalFactorization (W₁ W₂ : MorphismProperty C)
    [IsOrthogonalFactorization W₁ W₂] : W₁ ⊓ W₂ = isomorphisms C := by
  have h₁ := ullp_eq_of_isOrthogonalFactorization W₁ W₂
  have h₂ := urlp_eq_of_isOrthogonalFactorization W₁ W₂
  rw [← h₂, ← h₁, ullp_inf_urlp_ullp]

/-- Characterization of `IsOrthogonalFactorization W₁ W₂` in terms of arrow retract stability of
`W₁` and `W₂`, `HasFactorization W₁ W₂`, and unique diagonal lifting of `W₁` against `W₂`. -/
@[simp, grind =]
theorem isOrthogonalFactorization_iff (W₁ W₂ : MorphismProperty C) :
    IsOrthogonalFactorization W₁ W₂ ↔
      W₁.IsStableUnderRetracts ∧ W₂.IsStableUnderRetracts ∧ HasFactorization W₁ W₂ ∧
        ∀ {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y),
          W₁ i → W₂ p → HasUniqueLiftingProperty i p :=
  ⟨fun h ↦ ⟨@IsOrthogonalFactorization.isStableUnderRetracts_left _ _ W₁ W₂ h,
    @IsOrthogonalFactorization.isStableUnderRetracts_right _ _ W₁ W₂ h,
    h.toIsWeakFactorizationSystem.hasFactorization,
    fun i p hi hp ↦ h.hasUniqueLiftingProperty i p hi hp⟩,
   fun ⟨h₁, h₂, hfac, hlift⟩ ↦ @IsOrthogonalFactorization.mk' _ _ W₁ W₂ hfac h₁ h₂ hlift⟩

/-- Galois-saturation characterization of `IsOrthogonalFactorization W₁ W₂`: `(W₁, W₂)` is an
orthogonal factorization system if and only if `W₂.ullp = W₁`, `W₁.urlp = W₂`, and
`HasFactorization W₁ W₂`. -/
theorem isOrthogonalFactorization_iff_ullp_urlp (W₁ W₂ : MorphismProperty C) :
    IsOrthogonalFactorization W₁ W₂ ↔
      W₂.ullp = W₁ ∧ W₁.urlp = W₂ ∧ HasFactorization W₁ W₂ :=
  ⟨fun h ↦ ⟨@ullp_eq_of_isOrthogonalFactorization _ _ W₁ W₂ h,
    @urlp_eq_of_isOrthogonalFactorization _ _ W₁ W₂ h,
    h.toIsWeakFactorizationSystem.hasFactorization⟩,
   fun ⟨h₁, h₂, hfac⟩ ↦ @IsOrthogonalFactorization.mk_of_ullp_urlp _ _ W₁ W₂ hfac h₁ h₂⟩

namespace IsOrthogonalFactorization

/-- Any morphism belonging simultaneously to `W₁` and `W₂` in an orthogonal factorization system
is an isomorphism. -/
theorem isIso_of_mem_left_of_mem_right {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂] {X Y : C} {f : X ⟶ Y} (h₁ : W₁ f) (h₂ : W₂ f) :
    IsIso f := by
  have hmem : (W₁ ⊓ W₂) f := ⟨h₁, h₂⟩
  rwa [inf_eq_isomorphisms_of_isOrthogonalFactorization W₁ W₂] at hmem

/-- Pointwise orthogonality criterion for membership in `W₁`: a morphism `i` lies in `W₁` if and
only if `HasUniqueLiftingProperty i p` holds for all `p ∈ W₂`. -/
theorem mem_left_iff_forall {W₁ W₂ : MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    {A B : C} (i : A ⟶ B) :
    W₁ i ↔ ∀ ⦃X Y : C⦄ (p : X ⟶ Y), W₂ p → HasUniqueLiftingProperty i p := by
  rw [← ullp_eq_of_isOrthogonalFactorization W₁ W₂, mem_ullp_iff]

/-- Pointwise orthogonality criterion for membership in `W₂`: a morphism `p` lies in `W₂` if and
only if `HasUniqueLiftingProperty i p` holds for all `i ∈ W₁`. -/
theorem mem_right_iff_forall {W₁ W₂ : MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    {X Y : C} (p : X ⟶ Y) :
    W₂ p ↔ ∀ ⦃A B : C⦄ (i : A ⟶ B), W₁ i → HasUniqueLiftingProperty i p := by
  rw [← urlp_eq_of_isOrthogonalFactorization W₁ W₂, mem_urlp_iff]

/-- The left class `W₁` of an orthogonal factorization system is stable under cobase change along
pushout squares. -/
theorem isStableUnderCobaseChange_left (W₁ W₂ : MorphismProperty C)
    [IsOrthogonalFactorization W₁ W₂] : W₁.IsStableUnderCobaseChange :=
  ullp_eq_of_isOrthogonalFactorization W₁ W₂ ▸ inferInstance

/-- The right class `W₂` of an orthogonal factorization system is stable under base change along
pullback squares. -/
theorem isStableUnderBaseChange_right (W₁ W₂ : MorphismProperty C)
    [IsOrthogonalFactorization W₁ W₂] : W₂.IsStableUnderBaseChange :=
  urlp_eq_of_isOrthogonalFactorization W₁ W₂ ▸ inferInstance

/-- The left class `W₁` of an orthogonal factorization system is stable under coproducts indexed
by `J`. -/
theorem isStableUnderCoproductsOfShape_left (W₁ W₂ : MorphismProperty C)
    [IsOrthogonalFactorization W₁ W₂] (J : Type*) : W₁.IsStableUnderCoproductsOfShape J :=
  ullp_eq_of_isOrthogonalFactorization W₁ W₂ ▸ inferInstance

/-- The left class `W₁` of an orthogonal factorization system is stable under arbitrary coproducts
in universe `w`. -/
theorem isStableUnderCoproducts_left (W₁ W₂ : MorphismProperty C)
    [IsOrthogonalFactorization W₁ W₂] : IsStableUnderCoproducts.{w} W₁ :=
  ullp_eq_of_isOrthogonalFactorization W₁ W₂ ▸ inferInstance

/-- The right class `W₂` of an orthogonal factorization system is stable under products indexed
by `J`. -/
theorem isStableUnderProductsOfShape_right (W₁ W₂ : MorphismProperty C)
    [IsOrthogonalFactorization W₁ W₂] (J : Type*) : W₂.IsStableUnderProductsOfShape J :=
  urlp_eq_of_isOrthogonalFactorization W₁ W₂ ▸ inferInstance

/-- Right cancellation (`HasOfPrecompProperty`) for the left class `W₁` of an orthogonal
factorization system: if `f ∈ W₁` and `f ≫ g ∈ W₁`, then `g ∈ W₁`. -/
theorem hasOfPrecompProperty_left (W₁ W₂ : MorphismProperty C)
    [IsOrthogonalFactorization W₁ W₂] : W₁.HasOfPrecompProperty W₁ :=
  ullp_eq_of_isOrthogonalFactorization W₁ W₂ ▸ inferInstance

/-- Standalone right cancellation for the left class `W₁` of an orthogonal factorization system:
if `W₁ f` and `W₁ (f ≫ g)`, then `W₁ g`. -/
theorem of_precomp_left {W₁ W₂ : MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : W₁ f) (hfg : W₁ (f ≫ g)) : W₁ g := by
  have := hasOfPrecompProperty_left W₁ W₂
  exact W₁.of_precomp f g hf hfg

/-- For `f ∈ W₁` in an orthogonal factorization system, `f ≫ g ∈ W₁` if and only if `g ∈ W₁`. -/
theorem precomp_left_iff {W₁ W₂ : MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    {X Y Z : C} {f : X ⟶ Y} (g : Y ⟶ Z) (hf : W₁ f) :
    W₁ (f ≫ g) ↔ W₁ g := by
  have := isMultiplicative_left W₁ W₂
  exact ⟨of_precomp_left (W₂ := W₂) hf, fun hg ↦ W₁.comp_mem f g hf hg⟩

/-- Left cancellation (`HasOfPostcompProperty`) for the right class `W₂` of an orthogonal
factorization system: if `g ∈ W₂` and `f ≫ g ∈ W₂`, then `f ∈ W₂`. -/
theorem hasOfPostcompProperty_right (W₁ W₂ : MorphismProperty C)
    [IsOrthogonalFactorization W₁ W₂] : W₂.HasOfPostcompProperty W₂ :=
  urlp_eq_of_isOrthogonalFactorization W₁ W₂ ▸ inferInstance

/-- Standalone left cancellation for the right class `W₂` of an orthogonal factorization system:
if `W₂ g` and `W₂ (f ≫ g)`, then `W₂ f`. -/
theorem of_postcomp_right {W₁ W₂ : MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hg : W₂ g) (hfg : W₂ (f ≫ g)) : W₂ f := by
  have := hasOfPostcompProperty_right W₁ W₂
  exact W₂.of_postcomp f g hg hfg

/-- For `g ∈ W₂` in an orthogonal factorization system, `f ≫ g ∈ W₂` if and only if `f ∈ W₂`. -/
theorem postcomp_right_iff {W₁ W₂ : MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    {X Y Z : C} (f : X ⟶ Y) {g : Y ⟶ Z} (hg : W₂ g) :
    W₂ (f ≫ g) ↔ W₂ f := by
  have := isMultiplicative_right W₁ W₂
  exact ⟨of_postcomp_right (W₁ := W₁) hg, fun hf ↦ W₂.comp_mem f g hf hg⟩

end IsOrthogonalFactorization

end DefinitionAndCharacterization

section FreydKellyAndDuality

variable {C : Type u} [Category.{v} C]

namespace IsOrthogonalFactorization

private lemma exists_intermediate_retract_of_retractArrow {W₁ W₂ : MorphismProperty C}
    (h : ∀ {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y),
      W₁ i → W₂ p → HasUniqueLiftingProperty i p)
    {X Y A B : C} {f : X ⟶ Y} {g : A ⟶ B} (hret : RetractArrow f g)
    (df : MapFactorizationData W₁ W₂ f) (dg : MapFactorizationData W₁ W₂ g) :
    ∃ (s : df.Z ⟶ dg.Z) (r : dg.Z ⟶ df.Z),
      df.i ≫ s = hret.i.left ≫ dg.i ∧ s ≫ dg.p = df.p ≫ hret.i.right ∧
        dg.i ≫ r = hret.r.left ≫ df.i ∧ r ≫ df.p = dg.p ≫ hret.r.right ∧
          s ≫ r = 𝟙 df.Z := by
  have : HasUniqueLiftingProperty df.i dg.p := h df.i dg.p df.hi dg.hp
  have : HasUniqueLiftingProperty dg.i df.p := h dg.i df.p dg.hi df.hp
  have : HasUniqueLiftingProperty df.i df.p := h df.i df.p df.hi df.hp
  have sq_s : CommSq (hret.i.left ≫ dg.i) df.i dg.p (df.p ≫ hret.i.right) :=
    ⟨by rw [assoc, dg.fac, hret.i_w, ← assoc, df.fac]⟩
  have sq_r : CommSq (hret.r.left ≫ df.i) dg.i df.p (dg.p ≫ hret.r.right) :=
    ⟨by rw [assoc, df.fac, hret.r_w, ← assoc, dg.fac]⟩
  refine ⟨sq_s.lift, sq_r.lift, sq_s.fac_left, sq_s.fac_right,
    sq_r.fac_left, sq_r.fac_right, ?_⟩
  have sq_f : CommSq df.i df.i df.p df.p := ⟨rfl⟩
  refine HasUniqueLiftingProperty.lift_eq_of_fac sq_f (sq_s.lift ≫ sq_r.lift) (𝟙 df.Z)
    ?_ ?_ (comp_id _) (id_comp _)
  · rw [← assoc, sq_s.fac_left, assoc, sq_r.fac_left, ← assoc, hret.retract_left, id_comp]
  · rw [assoc, sq_r.fac_right, ← assoc, sq_s.fac_right, assoc, hret.retract_right, comp_id]

/-- Automatic retract stability of the left class `W₁` from `HasFactorization W₁ W₂`, unique
diagonal lifting of `W₁` against `W₂`, isomorphism containment `isomorphisms C ≤ W₁`, and
composition closure `[W₁.IsStableUnderComposition]`. -/
theorem isStableUnderRetracts_left_of_le (W₁ W₂ : MorphismProperty C)
    [HasFactorization W₁ W₂] [W₁.IsStableUnderComposition] (hiso₁ : isomorphisms C ≤ W₁)
    (h : ∀ {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y),
      W₁ i → W₂ p → HasUniqueLiftingProperty i p) :
    W₁.IsStableUnderRetracts where
  of_retract {X Y A B f g} hret hg := by
    let df := factorizationData W₁ W₂ f
    let dg := factorizationData W₁ W₂ g
    obtain ⟨s, r, hs_l, _, _, hr_r, hrs⟩ :=
      exists_intermediate_retract_of_retractArrow h hret df dg
    have : HasUniqueLiftingProperty df.i df.p := h df.i df.p df.hi df.hp
    have : HasUniqueLiftingProperty g dg.p := h g dg.p hg dg.hp
    have sq_t : CommSq dg.i g dg.p (𝟙 B) := ⟨by rw [dg.fac, comp_id]⟩
    let e : Y ⟶ df.Z := hret.i.right ≫ sq_t.lift ≫ r
    have hep : e ≫ df.p = 𝟙 Y := by
      dsimp only [e]
      rw [assoc, assoc, hr_r, ← assoc sq_t.lift, sq_t.fac_right, id_comp, hret.retract_right]
    have hpe : df.p ≫ e = 𝟙 df.Z := by
      have sq_f : CommSq df.i df.i df.p df.p := ⟨rfl⟩
      refine HasUniqueLiftingProperty.lift_eq_of_fac sq_f (df.p ≫ e) (𝟙 df.Z)
        ?_ ?_ (comp_id _) (id_comp _)
      · dsimp only [e]
        rw [← assoc df.i, df.fac, ← assoc f, ← hret.i_w, assoc hret.i.left, ← assoc g,
          sq_t.fac_left, ← assoc hret.i.left, ← hs_l, assoc df.i, hrs, comp_id]
      · rw [assoc, hep, comp_id]
    have hiso_pf : IsIso df.p := ⟨e, hpe, hep⟩
    exact df.fac ▸ W₁.comp_mem df.i df.p df.hi (hiso₁ df.p hiso_pf)

/-- Automatic retract stability of the right class `W₂` from `HasFactorization W₁ W₂`, unique
diagonal lifting of `W₁` against `W₂`, isomorphism containment `isomorphisms C ≤ W₂`, and
composition closure `[W₂.IsStableUnderComposition]`. -/
theorem isStableUnderRetracts_right_of_le (W₁ W₂ : MorphismProperty C)
    [HasFactorization W₁ W₂] [W₂.IsStableUnderComposition] (hiso₂ : isomorphisms C ≤ W₂)
    (h : ∀ {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y),
      W₁ i → W₂ p → HasUniqueLiftingProperty i p) :
    W₂.IsStableUnderRetracts where
  of_retract {X Y A B f g} hret hg := by
    let df := factorizationData W₁ W₂ f
    let dg := factorizationData W₁ W₂ g
    obtain ⟨s, r, hs_l, _, _, hr_r, hrs⟩ :=
      exists_intermediate_retract_of_retractArrow h hret df dg
    have : HasUniqueLiftingProperty df.i df.p := h df.i df.p df.hi df.hp
    have : HasUniqueLiftingProperty dg.i g := h dg.i g dg.hi hg
    have sq_k : CommSq (𝟙 A) dg.i g dg.p := ⟨by rw [id_comp, dg.fac]⟩
    let d : df.Z ⟶ X := s ≫ sq_k.lift ≫ hret.r.left
    have hid : df.i ≫ d = 𝟙 X := by
      dsimp only [d]
      rw [← assoc df.i, hs_l, assoc hret.i.left, ← assoc dg.i, sq_k.fac_left, id_comp,
        hret.retract_left]
    have hdi : d ≫ df.i = 𝟙 df.Z := by
      have sq_f : CommSq df.i df.i df.p df.p := ⟨rfl⟩
      refine HasUniqueLiftingProperty.lift_eq_of_fac sq_f (d ≫ df.i) (𝟙 df.Z)
        ?_ ?_ (comp_id _) (id_comp _)
      · rw [← assoc, hid, id_comp]
      · dsimp only [d]
        rw [assoc, assoc, assoc, df.fac, hret.r_w, ← assoc sq_k.lift, sq_k.fac_right, ← hr_r,
          ← assoc, hrs, id_comp]
    have hiso_if : IsIso df.i := ⟨d, hid, hdi⟩
    exact df.fac ▸ W₂.comp_mem df.i df.p (hiso₂ df.i hiso_if) df.hp

/-- Freyd–Kelly theorem: constructs an `IsOrthogonalFactorization` from `HasFactorization W₁ W₂`,
composition closure and isomorphism containment for `W₁` and `W₂`, and unique diagonal lifting of
`W₁` against `W₂`, without assuming arrow retract closure upfront. -/
theorem of_isomorphisms_le (W₁ W₂ : MorphismProperty C) [HasFactorization W₁ W₂]
    [W₁.IsStableUnderComposition] [W₂.IsStableUnderComposition]
    (hiso₁ : isomorphisms C ≤ W₁) (hiso₂ : isomorphisms C ≤ W₂)
    (h : ∀ {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y),
      W₁ i → W₂ p → HasUniqueLiftingProperty i p) :
    IsOrthogonalFactorization W₁ W₂ := by
  have : W₁.IsStableUnderRetracts := isStableUnderRetracts_left_of_le W₁ W₂ hiso₁ h
  have : W₂.IsStableUnderRetracts := isStableUnderRetracts_right_of_le W₁ W₂ hiso₂ h
  exact mk' W₁ W₂ h

/-- Constructs an `IsOrthogonalFactorization` from `HasFactorization W₁ W₂`, multiplicativity and
`RespectsIso` for `W₁` and `W₂`, and unique diagonal lifting of `W₁` against `W₂`. -/
theorem of_isMultiplicative (W₁ W₂ : MorphismProperty C) [HasFactorization W₁ W₂]
    [W₁.IsMultiplicative] [W₂.IsMultiplicative] [W₁.RespectsIso] [W₂.RespectsIso]
    (h : ∀ {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y),
      W₁ i → W₂ p → HasUniqueLiftingProperty i p) :
    IsOrthogonalFactorization W₁ W₂ :=
  of_isomorphisms_le W₁ W₂
    (isomorphisms_le_of_containsIdentities W₁)
    (isomorphisms_le_of_containsIdentities W₂) h

/-- Order reversal between the left and right classes of two orthogonal factorization systems on
`C`: `W₁ ≤ W₁'` holds if and only if `W₂' ≤ W₂`. -/
theorem left_le_iff_right_le {W₁ W₂ W₁' W₂' : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂] [IsOrthogonalFactorization W₁' W₂'] :
    W₁ ≤ W₁' ↔ W₂' ≤ W₂ := by
  rw [← ullp_eq_of_isOrthogonalFactorization W₁' W₂', le_ullp_iff_le_urlp,
    urlp_eq_of_isOrthogonalFactorization W₁ W₂]

/-- Mutual determination of the two classes in an orthogonal factorization system on `C`:
`W₁ = W₁'` holds if and only if `W₂ = W₂'`. -/
theorem left_eq_iff_right_eq {W₁ W₂ W₁' W₂' : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂] [IsOrthogonalFactorization W₁' W₂'] :
    W₁ = W₁' ↔ W₂ = W₂' :=
  ⟨fun h ↦ le_antisymm
    ((left_le_iff_right_le (W₂ := W₂') (W₂' := W₂)).mp h.ge)
    ((left_le_iff_right_le (W₂ := W₂) (W₂' := W₂')).mp h.le),
   fun h ↦ le_antisymm
    ((left_le_iff_right_le (W₁ := W₁) (W₁' := W₁')).mpr h.ge)
    ((left_le_iff_right_le (W₁ := W₁') (W₁' := W₁)).mpr h.le)⟩

end IsOrthogonalFactorization

/-- Dualizes `HasFactorization W₁ W₂` on `Cᵒᵖ` to `HasFactorization W₂.unop W₁.unop` on `C`. -/
instance instHasFactorizationUnop {W₁ W₂ : MorphismProperty Cᵒᵖ} [HasFactorization W₁ W₂] :
    HasFactorization W₂.unop W₁.unop where
  nonempty_mapFactorizationData f := ⟨(factorizationData W₁ W₂ f.op).unop⟩

namespace IsOrthogonalFactorization

/-- Dualizes an orthogonal factorization system `(W₁, W₂)` on `C` to `(W₂.op, W₁.op)` on
`Cᵒᵖ`. -/
instance op {W₁ W₂ : MorphismProperty C} [IsOrthogonalFactorization W₁ W₂] :
    IsOrthogonalFactorization W₂.op W₁.op :=
  mk_of_ullp_urlp W₂.op W₁.op
    (by rw [ullp_op, urlp_eq_of_isOrthogonalFactorization W₁ W₂])
    (by rw [urlp_op, ullp_eq_of_isOrthogonalFactorization W₁ W₂])

/-- Dualizes an orthogonal factorization system `(W₁, W₂)` on `Cᵒᵖ` to `(W₂.unop, W₁.unop)` on
`C`. -/
instance unop {W₁ W₂ : MorphismProperty Cᵒᵖ} [IsOrthogonalFactorization W₁ W₂] :
    IsOrthogonalFactorization W₂.unop W₁.unop :=
  mk_of_ullp_urlp W₂.unop W₁.unop
    (by rw [ullp_unop, urlp_eq_of_isOrthogonalFactorization W₁ W₂])
    (by rw [urlp_unop, ullp_eq_of_isOrthogonalFactorization W₁ W₂])

end IsOrthogonalFactorization

/-- `(W₂.op, W₁.op)` is an orthogonal factorization system on `Cᵒᵖ` if and only if `(W₁, W₂)` is
an orthogonal factorization system on `C`. -/
theorem isOrthogonalFactorization_op_iff {W₁ W₂ : MorphismProperty C} :
    IsOrthogonalFactorization W₂.op W₁.op ↔ IsOrthogonalFactorization W₁ W₂ :=
  ⟨fun _ ↦ inferInstanceAs (IsOrthogonalFactorization W₁.op.unop W₂.op.unop),
   fun _ ↦ inferInstance⟩

/-- `(W₂.unop, W₁.unop)` is an orthogonal factorization system on `C` if and only if `(W₁, W₂)` is
an orthogonal factorization system on `Cᵒᵖ`. -/
theorem isOrthogonalFactorization_unop_iff {W₁ W₂ : MorphismProperty Cᵒᵖ} :
    IsOrthogonalFactorization W₂.unop W₁.unop ↔ IsOrthogonalFactorization W₁ W₂ :=
  ⟨fun _ ↦ inferInstanceAs (IsOrthogonalFactorization W₁.unop.op W₂.unop.op),
   fun _ ↦ inferInstance⟩

/-- For any `(W₁, W₂)`-factorization `f = d.i ≫ d.p` in an orthogonal factorization system, `f`
lies in the left class `W₁` if and only if its right factor `d.p` is an isomorphism. -/
theorem MapFactorizationData.mem_left_iff_isIso_p {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂] {X Y : C} {f : X ⟶ Y}
    (d : MapFactorizationData W₁ W₂ f) :
    W₁ f ↔ IsIso d.p := by
  have := IsOrthogonalFactorization.isMultiplicative_left W₁ W₂
  refine ⟨fun hf ↦ ?_, fun hp_iso ↦ ?_⟩
  · have hp_left : W₁ d.p :=
      IsOrthogonalFactorization.of_precomp_left (W₂ := W₂) d.hi (d.fac.symm ▸ hf)
    exact IsOrthogonalFactorization.isIso_of_mem_left_of_mem_right hp_left d.hp
  · exact d.fac ▸ W₁.comp_mem d.i d.p d.hi
      (IsOrthogonalFactorization.isomorphisms_le_left W₁ W₂ d.p hp_iso)

/-- For any `(W₁, W₂)`-factorization `f = d.i ≫ d.p` in an orthogonal factorization system, `f`
lies in the right class `W₂` if and only if its left factor `d.i` is an isomorphism. -/
theorem MapFactorizationData.mem_right_iff_isIso_i {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂] {X Y : C} {f : X ⟶ Y}
    (d : MapFactorizationData W₁ W₂ f) :
    W₂ f ↔ IsIso d.i := by
  have := IsOrthogonalFactorization.isMultiplicative_right W₁ W₂
  refine ⟨fun hf ↦ ?_, fun hi_iso ↦ ?_⟩
  · have hi_right : W₂ d.i :=
      IsOrthogonalFactorization.of_postcomp_right (W₁ := W₁) d.hp (d.fac.symm ▸ hf)
    exact IsOrthogonalFactorization.isIso_of_mem_left_of_mem_right d.hi hi_right
  · exact d.fac ▸ W₂.comp_mem d.i d.p
      (IsOrthogonalFactorization.isomorphisms_le_right W₁ W₂ d.i hi_iso) d.hp

end FreydKellyAndDuality

section FactorizationUniqueness

variable {C : Type u} [Category.{v} C]

/-- Canonical commuting isomorphism between the intermediate objects of any two
`(W₁, W₂)`-factorizations of the same morphism `f : X ⟶ Y` in an orthogonal factorization
system. -/
noncomputable def factorizationUniqueIso {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂]
    {X Y : C} {f : X ⟶ Y} (d₁ d₂ : MapFactorizationData W₁ W₂ f) : d₁.Z ≅ d₂.Z where
  hom :=
    have : HasUniqueLiftingProperty d₁.i d₂.p :=
      IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem d₁.i d₂.p d₁.hi d₂.hp
    (⟨d₂.fac.trans d₁.fac.symm⟩ : CommSq d₂.i d₁.i d₂.p d₁.p).lift
  inv :=
    have : HasUniqueLiftingProperty d₂.i d₁.p :=
      IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem d₂.i d₁.p d₂.hi d₁.hp
    (⟨d₁.fac.trans d₂.fac.symm⟩ : CommSq d₁.i d₂.i d₁.p d₂.p).lift
  hom_inv_id := by
    have : HasUniqueLiftingProperty d₁.i d₂.p :=
      IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem d₁.i d₂.p d₁.hi d₂.hp
    have : HasUniqueLiftingProperty d₂.i d₁.p :=
      IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem d₂.i d₁.p d₂.hi d₁.hp
    have : HasUniqueLiftingProperty d₁.i d₁.p :=
      IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem d₁.i d₁.p d₁.hi d₁.hp
    exact HasUniqueLiftingProperty.lift_eq_of_fac (⟨rfl⟩ : CommSq d₁.i d₁.i d₁.p d₁.p) _ (𝟙 d₁.Z)
      (by simp) (by simp) (comp_id _) (id_comp _)
  inv_hom_id := by
    have : HasUniqueLiftingProperty d₁.i d₂.p :=
      IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem d₁.i d₂.p d₁.hi d₂.hp
    have : HasUniqueLiftingProperty d₂.i d₁.p :=
      IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem d₂.i d₁.p d₂.hi d₁.hp
    have : HasUniqueLiftingProperty d₂.i d₂.p :=
      IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem d₂.i d₂.p d₂.hi d₂.hp
    exact HasUniqueLiftingProperty.lift_eq_of_fac (⟨rfl⟩ : CommSq d₂.i d₂.i d₂.p d₂.p) _ (𝟙 d₂.Z)
      (by simp) (by simp) (comp_id _) (id_comp _)

/-- Definitional characterization of the forward comparison morphism
`(factorizationUniqueIso d₁ d₂).hom`. -/
lemma factorizationUniqueIso_def {W₁ W₂ : MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    {X Y : C} {f : X ⟶ Y} (d₁ d₂ : MapFactorizationData W₁ W₂ f) :
    (factorizationUniqueIso d₁ d₂).hom =
      (have : HasUniqueLiftingProperty d₁.i d₂.p :=
        IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem d₁.i d₂.p d₁.hi d₂.hp
       (⟨d₂.fac.trans d₁.fac.symm⟩ : CommSq d₂.i d₁.i d₂.p d₁.p).lift) := rfl

/-- The inverse of `factorizationUniqueIso d₁ d₂` is the forward comparison morphism from `d₂` to
`d₁`. -/
lemma factorizationUniqueIso_inv {W₁ W₂ : MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    {X Y : C} {f : X ⟶ Y} (d₁ d₂ : MapFactorizationData W₁ W₂ f) :
    (factorizationUniqueIso d₁ d₂).inv = (factorizationUniqueIso d₂ d₁).hom := rfl

/-- Symmetry of `factorizationUniqueIso` swaps the two `(W₁, W₂)`-factorizations. -/
@[simp, grind =]
theorem factorizationUniqueIso_symm {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂]
    {X Y : C} {f : X ⟶ Y} (d₁ d₂ : MapFactorizationData W₁ W₂ f) :
    (factorizationUniqueIso d₁ d₂).symm = factorizationUniqueIso d₂ d₁ := rfl

/-- Left triangle commutativity for `(factorizationUniqueIso d₁ d₂).hom`. -/
@[reassoc (attr := simp), grind =]
theorem comp_factorizationUniqueIso_hom {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂]
    {X Y : C} {f : X ⟶ Y} (d₁ d₂ : MapFactorizationData W₁ W₂ f) :
    d₁.i ≫ (factorizationUniqueIso d₁ d₂).hom = d₂.i := by
  have : HasUniqueLiftingProperty d₁.i d₂.p :=
    IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem d₁.i d₂.p d₁.hi d₂.hp
  exact CommSq.fac_left ⟨d₂.fac.trans d₁.fac.symm⟩

/-- Right triangle commutativity for `(factorizationUniqueIso d₁ d₂).hom`. -/
@[reassoc (attr := simp), grind =]
theorem factorizationUniqueIso_hom_comp {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂]
    {X Y : C} {f : X ⟶ Y} (d₁ d₂ : MapFactorizationData W₁ W₂ f) :
    (factorizationUniqueIso d₁ d₂).hom ≫ d₂.p = d₁.p := by
  have : HasUniqueLiftingProperty d₁.i d₂.p :=
    IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem d₁.i d₂.p d₁.hi d₂.hp
  exact CommSq.fac_right ⟨d₂.fac.trans d₁.fac.symm⟩

/-- Left triangle commutativity for `(factorizationUniqueIso d₁ d₂).inv`. -/
@[reassoc (attr := simp), grind =]
theorem comp_factorizationUniqueIso_inv {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂]
    {X Y : C} {f : X ⟶ Y} (d₁ d₂ : MapFactorizationData W₁ W₂ f) :
    d₂.i ≫ (factorizationUniqueIso d₁ d₂).inv = d₁.i :=
  comp_factorizationUniqueIso_hom d₂ d₁

/-- Right triangle commutativity for `(factorizationUniqueIso d₁ d₂).inv`. -/
@[reassoc (attr := simp), grind =]
theorem factorizationUniqueIso_inv_comp {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂]
    {X Y : C} {f : X ⟶ Y} (d₁ d₂ : MapFactorizationData W₁ W₂ f) :
    (factorizationUniqueIso d₁ d₂).inv ≫ d₁.p = d₂.p :=
  factorizationUniqueIso_hom_comp d₂ d₁

/-- Uniqueness of the comparison morphism between two `(W₁, W₂)`-factorizations of `f`. -/
theorem factorizationUniqueIso_hom_uniq {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂]
    {X Y : C} {f : X ⟶ Y} (d₁ d₂ : MapFactorizationData W₁ W₂ f) (u : d₁.Z ⟶ d₂.Z)
    (hu₁ : d₁.i ≫ u = d₂.i) (hu₂ : u ≫ d₂.p = d₁.p) :
    u = (factorizationUniqueIso d₁ d₂).hom := by
  have : HasUniqueLiftingProperty d₁.i d₂.p :=
    IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem d₁.i d₂.p d₁.hi d₂.hp
  exact HasUniqueLiftingProperty.lift_eq_of_fac ⟨d₂.fac.trans d₁.fac.symm⟩ u
    (factorizationUniqueIso d₁ d₂).hom hu₁ hu₂
    (comp_factorizationUniqueIso_hom d₁ d₂) (factorizationUniqueIso_hom_comp d₁ d₂)

/-- Any two `(W₁, W₂)`-factorizations `d₁` and `d₂` of a morphism `f` in an orthogonal
factorization system are connected by a unique commuting comparison morphism `θ : d₁.Z ⟶ d₂.Z`. -/
theorem existsUnique_hom_of_mapFactorizationData {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂]
    {X Y : C} {f : X ⟶ Y} (d₁ d₂ : MapFactorizationData W₁ W₂ f) :
    ∃! θ : d₁.Z ⟶ d₂.Z, d₁.i ≫ θ = d₂.i ∧ θ ≫ d₂.p = d₁.p :=
  ⟨(factorizationUniqueIso d₁ d₂).hom,
    ⟨comp_factorizationUniqueIso_hom d₁ d₂, factorizationUniqueIso_hom_comp d₁ d₂⟩,
    fun θ ⟨h₁, h₂⟩ ↦ factorizationUniqueIso_hom_uniq d₁ d₂ θ h₁ h₂⟩

/-- The canonical comparison isomorphism from a `(W₁, W₂)`-factorization to itself is the
identity isomorphism. -/
@[simp, grind =]
theorem factorizationUniqueIso_refl {W₁ W₂ : MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    {X Y : C} {f : X ⟶ Y} (d : MapFactorizationData W₁ W₂ f) :
    factorizationUniqueIso d d = Iso.refl d.Z :=
  Iso.ext (factorizationUniqueIso_hom_uniq d d (𝟙 d.Z) (comp_id d.i) (id_comp d.p)).symm

/-- Transitivity of comparison morphisms across any three `(W₁, W₂)`-factorizations of `f`. -/
@[reassoc (attr := simp), grind =]
theorem factorizationUniqueIso_trans_hom {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂] {X Y : C} {f : X ⟶ Y}
    (d₁ d₂ d₃ : MapFactorizationData W₁ W₂ f) :
    (factorizationUniqueIso d₁ d₂).hom ≫ (factorizationUniqueIso d₂ d₃).hom =
      (factorizationUniqueIso d₁ d₃).hom := by
  apply factorizationUniqueIso_hom_uniq
  · simp
  · simp

/-- Transitivity of canonical comparison isomorphisms across any three `(W₁, W₂)`-factorizations
of `f`. -/
@[simp, grind =]
theorem factorizationUniqueIso_trans {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂] {X Y : C} {f : X ⟶ Y}
    (d₁ d₂ d₃ : MapFactorizationData W₁ W₂ f) :
    factorizationUniqueIso d₁ d₂ ≪≫ factorizationUniqueIso d₂ d₃ =
      factorizationUniqueIso d₁ d₃ :=
  Iso.ext (by simp)

/-- Compatibility of `factorizationUniqueIso` with opposite factorizations in `Cᵒᵖ`. -/
@[simp, grind =]
theorem factorizationUniqueIso_op {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂] {X Y : C} {f : X ⟶ Y}
    (d₁ d₂ : MapFactorizationData W₁ W₂ f) :
    factorizationUniqueIso d₁.op d₂.op = (factorizationUniqueIso d₂ d₁).op := by
  refine Iso.ext (factorizationUniqueIso_hom_uniq d₁.op d₂.op
    (factorizationUniqueIso d₂ d₁).op.hom ?_ ?_).symm
  · exact Quiver.Hom.unop_inj (factorizationUniqueIso_hom_comp d₂ d₁)
  · exact Quiver.Hom.unop_inj (comp_factorizationUniqueIso_hom d₂ d₁)

end FactorizationUniqueness

section TrivialAndTypeExamples

section ArbitraryCategory

variable {C : Type u} [Category.{v} C]

/-- The top morphism property `⊤` is stable under arrow retracts in any category. -/
instance instIsStableUnderRetractsTop : (⊤ : MorphismProperty C).IsStableUnderRetracts where
  of_retract _ _ := trivial

/-- Trivial `(isomorphisms C, ⊤)` factorization existence on any category `C`. -/
instance instHasFactorizationIsomorphismsTop :
    HasFactorization (isomorphisms C) (⊤ : MorphismProperty C) where
  nonempty_mapFactorizationData {X _} f :=
    ⟨{ Z := X
       i := 𝟙 X
       p := f
       hi := isomorphisms.infer_property (𝟙 X)
       hp := trivial
       fac := id_comp f }⟩

/-- Canonical trivial orthogonal factorization system `(isomorphisms C, ⊤)` on any category `C`. -/
instance instIsOrthogonalFactorizationIsomorphismsTop :
    IsOrthogonalFactorization (isomorphisms C) (⊤ : MorphismProperty C) :=
  IsOrthogonalFactorization.mk_of_ullp_urlp (isomorphisms C) (⊤ : MorphismProperty C)
    ullp_top urlp_isomorphisms

/-- Dual trivial `(⊤, isomorphisms C)` factorization existence on any category `C`. -/
instance instHasFactorizationTopIsomorphisms :
    HasFactorization (⊤ : MorphismProperty C) (isomorphisms C) where
  nonempty_mapFactorizationData {_ Y} f :=
    ⟨{ Z := Y
       i := f
       p := 𝟙 Y
       hi := trivial
       hp := isomorphisms.infer_property (𝟙 Y)
       fac := comp_id f }⟩

/-- Dual canonical trivial orthogonal factorization system `(⊤, isomorphisms C)` on any category
`C`. -/
instance instIsOrthogonalFactorizationTopIsomorphisms :
    IsOrthogonalFactorization (⊤ : MorphismProperty C) (isomorphisms C) :=
  IsOrthogonalFactorization.mk_of_ullp_urlp (⊤ : MorphismProperty C) (isomorphisms C)
    ullp_isomorphisms urlp_top

end ArbitraryCategory

section TypeCategory

/-- Every morphism `f` in `Type u` factors as the surjective map onto `Set.range f` followed by
the injective subtype inclusion. -/
instance instHasFactorizationEpimorphismsMonomorphismsType :
    HasFactorization (epimorphisms (Type u)) (monomorphisms (Type u)) where
  nonempty_mapFactorizationData {_ _} f :=
    ⟨{ Z := Set.range f
       i := TypeCat.ofHom (Set.rangeFactorization f)
       p := TypeCat.ofHom Subtype.val
       fac := by ext x; rfl
       hi := (epi_iff_surjective _).mpr Set.rangeFactorization_surjective
       hp := (mono_iff_injective _).mpr Subtype.val_injective }⟩

/-- Epimorphisms (surjections) and monomorphisms (injections) form an orthogonal factorization
system on `Type u`. -/
instance instIsOrthogonalFactorizationEpimorphismsMonomorphismsType :
    IsOrthogonalFactorization (epimorphisms (Type u)) (monomorphisms (Type u)) :=
  IsOrthogonalFactorization.mk' (epimorphisms (Type u)) (monomorphisms (Type u))
    fun i p hi hp ↦ by
      have : Epi i := hi
      have : Mono p := hp
      exact CategoryTheory.hasUniqueLiftingProperty_of_epi_of_mono_type i p

private def surjFin3ToBool : ULift.{u} (Fin 3) ⟶ ULift.{u} Bool :=
  TypeCat.ofHom fun x ↦ ULift.up (x.down.val == 0)

private def injBoolToFin3 : ULift.{u} Bool ⟶ ULift.{u} (Fin 3) :=
  TypeCat.ofHom fun x ↦ ULift.up (if x.down then 0 else 1)

private lemma mem_epimorphisms_surjFin3ToBool :
    epimorphisms (Type u) surjFin3ToBool.{u} :=
  (epi_iff_surjective _).mpr fun ⟨b⟩ ↦ by
    cases b
    · exact ⟨ULift.up 1, rfl⟩
    · exact ⟨ULift.up 0, rfl⟩

private lemma mem_monomorphisms_injBoolToFin3 :
    monomorphisms (Type u) injBoolToFin3.{u} :=
  (mono_iff_injective _).mpr fun ⟨x₁⟩ ⟨x₂⟩ hx ↦ by
    have hval : (if x₁ then (0 : Fin 3) else 1) = if x₂ then 0 else 1 := ULift.up.inj hx
    cases x₁ <;> cases x₂
    · rfl
    · exact absurd (congrArg Fin.val hval) (by decide)
    · exact absurd (congrArg Fin.val hval) (by decide)
    · rfl

private lemma not_isIso_surjFin3ToBool : ¬ IsIso surjFin3ToBool.{u} := fun h ↦ by
  have hneq : (ULift.up 1 : ULift.{u} (Fin 3)) = ULift.up 2 :=
    ((isIso_iff_bijective _).mp h).1 rfl
  exact absurd (congrArg Fin.val (ULift.up.inj hneq)) (by decide)

private lemma not_isIso_injBoolToFin3 : ¬ IsIso injBoolToFin3.{u} := fun h ↦ by
  obtain ⟨⟨x⟩, hx⟩ := ((isIso_iff_bijective _).mp h).2 (ULift.up 2)
  have hval : (if x then (0 : Fin 3) else 1) = 2 := ULift.up.inj hx
  cases x <;> exact absurd (congrArg Fin.val hval) (by decide)

/-- On `Type u`, the class of epimorphisms is strictly larger than `isomorphisms (Type u)`. -/
theorem epimorphisms_type_ne_isomorphisms :
    epimorphisms (Type u) ≠ isomorphisms (Type u) := fun h ↦ by
  have hiso : isomorphisms (Type u) surjFin3ToBool.{u} := h ▸ mem_epimorphisms_surjFin3ToBool
  exact not_isIso_surjFin3ToBool hiso

/-- On `Type u`, the class of monomorphisms is strictly larger than `isomorphisms (Type u)`. -/
theorem monomorphisms_type_ne_isomorphisms :
    monomorphisms (Type u) ≠ isomorphisms (Type u) := fun h ↦ by
  have hiso : isomorphisms (Type u) injBoolToFin3.{u} := h ▸ mem_monomorphisms_injBoolToFin3
  exact not_isIso_injBoolToFin3 hiso

/-- On `Type u`, not every morphism is an epimorphism (`epimorphisms (Type u) ≠ ⊤`). -/
theorem epimorphisms_type_ne_top :
    epimorphisms (Type u) ≠ (⊤ : MorphismProperty (Type u)) := fun h ↦
  monomorphisms_type_ne_isomorphisms
    ((IsOrthogonalFactorization.left_eq_iff_right_eq
      (W₁ := epimorphisms (Type u)) (W₂ := monomorphisms (Type u))
      (W₁' := ⊤) (W₂' := isomorphisms (Type u))).mp h)

/-- On `Type u`, not every morphism is a monomorphism (`monomorphisms (Type u) ≠ ⊤`). -/
theorem monomorphisms_type_ne_top :
    monomorphisms (Type u) ≠ (⊤ : MorphismProperty (Type u)) := fun h ↦
  epimorphisms_type_ne_isomorphisms
    ((IsOrthogonalFactorization.left_eq_iff_right_eq
      (W₁ := epimorphisms (Type u)) (W₂ := monomorphisms (Type u))
      (W₁' := isomorphisms (Type u)) (W₂' := ⊤)).mpr h)

/-- Reversing the order to `(monomorphisms (Type u), epimorphisms (Type u))` fails to form an
orthogonal factorization system on `Type u`. -/
theorem not_isOrthogonalFactorization_monomorphisms_epimorphisms_type :
    ¬ IsOrthogonalFactorization (monomorphisms (Type u)) (epimorphisms (Type u)) := fun h ↦ by
  have : HasUniqueLiftingProperty injBoolToFin3.{u} surjFin3ToBool.{u} :=
    h.hasUniqueLiftingProperty injBoolToFin3 surjFin3ToBool
      mem_monomorphisms_injBoolToFin3 mem_epimorphisms_surjFin3ToBool
  have sq : CommSq injBoolToFin3.{u} injBoolToFin3.{u} surjFin3ToBool.{u} surjFin3ToBool.{u} :=
    ⟨by ext ⟨x⟩; cases x <;> rfl⟩
  let l₁ : ULift.{u} (Fin 3) ⟶ ULift.{u} (Fin 3) := 𝟙 _
  let l₂ : ULift.{u} (Fin 3) ⟶ ULift.{u} (Fin 3) :=
    TypeCat.ofHom fun x ↦ ULift.up (if x.down.val == 2 then 1 else x.down)
  have hl_right : l₂ ≫ surjFin3ToBool.{u} = surjFin3ToBool.{u} := by
    ext ⟨⟨x, hx⟩⟩
    match x, hx with | 0, _ | 1, _ | 2, _ => rfl
  have heq : l₁ = l₂ :=
    HasUniqueLiftingProperty.lift_eq_of_fac sq l₁ l₂ (comp_id _) (id_comp _)
      (by ext ⟨x⟩; cases x <;> rfl) hl_right
  have hval : l₁ (ULift.up 2) = l₂ (ULift.up 2) := congrArg (fun k ↦ k (ULift.up 2)) heq
  exact absurd (congrArg Fin.val (ULift.up.inj hval)) (by decide)

/-- The pair `(isomorphisms (Type u), isomorphisms (Type u))` is not an orthogonal factorization
system on `Type u`. -/
theorem not_isOrthogonalFactorization_isomorphisms_self_type :
    ¬ IsOrthogonalFactorization (isomorphisms (Type u)) (isomorphisms (Type u)) := fun h ↦ by
  have heq : isomorphisms (Type u) = ⊤ :=
    (@IsOrthogonalFactorization.left_eq_iff_right_eq _ _
      (isomorphisms (Type u)) (isomorphisms (Type u)) (isomorphisms (Type u)) ⊤ h inferInstance).mp
      rfl
  have hiso : isomorphisms (Type u) surjFin3ToBool.{u} := by
    rw [heq]
    trivial
  exact not_isIso_surjFin3ToBool hiso

/-- The pair `(⊤, ⊤)` is not an orthogonal factorization system on `Type u`. -/
theorem not_isOrthogonalFactorization_top_self_type :
    ¬ IsOrthogonalFactorization (⊤ : MorphismProperty (Type u)) ⊤ := fun h ↦ by
  have heq : (⊤ : MorphismProperty (Type u)) ⊓ ⊤ = isomorphisms (Type u) :=
    @inf_eq_isomorphisms_of_isOrthogonalFactorization _ _ ⊤ ⊤ h
  have hiso : isomorphisms (Type u) surjFin3ToBool.{u} := by
    rw [← heq]
    exact ⟨trivial, trivial⟩
  exact not_isIso_surjFin3ToBool hiso

/-- Non-trivial satisfiability witness for `IsOrthogonalFactorization` on `Type u`:
`(epimorphisms (Type u), monomorphisms (Type u))` is an orthogonal factorization system strictly
distinct from both `(isomorphisms (Type u), ⊤)` and `(⊤, isomorphisms (Type u))`. -/
theorem exists_nontrivial_isOrthogonalFactorization :
    ∃ W₁ W₂ : MorphismProperty (Type u),
      IsOrthogonalFactorization W₁ W₂ ∧
        W₁ ≠ isomorphisms (Type u) ∧ W₂ ≠ isomorphisms (Type u) ∧
        W₁ ≠ ⊤ ∧ W₂ ≠ ⊤ :=
  ⟨epimorphisms (Type u), monomorphisms (Type u), inferInstance,
    epimorphisms_type_ne_isomorphisms, monomorphisms_type_ne_isomorphisms,
    epimorphisms_type_ne_top, monomorphisms_type_ne_top⟩

/-- Non-degeneracy witness for `IsOrthogonalFactorization` on `Type u`: `(⊥, ⊤)` is not an
orthogonal factorization system. -/
theorem exists_not_isOrthogonalFactorization :
    ∃ W₁ W₂ : MorphismProperty (Type u), ¬ IsOrthogonalFactorization W₁ W₂ := by
  refine ⟨⊥, ⊤, fun h ↦ ?_⟩
  have hmult : (⊥ : MorphismProperty (Type u)).IsMultiplicative :=
    @IsOrthogonalFactorization.isMultiplicative_left _ _ ⊥ ⊤ h
  exact hmult.id_mem (ULift.{u} Bool)

end TypeCategory

end TrivialAndTypeExamples

end CategoryTheory.MorphismProperty
