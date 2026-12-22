module

public import PaperLib.CategoryTheory.RegularCategory.RegularQuotient

/-!
# Internal Binary Relations and Equivalence Relations on Subobjects

This module develops the subobject calculus of internal binary relations `Subobject (X ⨯ Y)` and
bundled internal equivalence relations `EqRel A` in categories with binary products and pullbacks,
together with strong and regular epimorphism descent for `Subobject.Factors` and bridges to
parallel-pair internal equivalence relations (`IsInternalEqRel`), effective equivalence relations
(`IsEffectiveEqRel`, `EffEqRel`), regular quotients (`RegQuot`), and Barr-exact categories
(`IsBarrExact`).

## Main declarations
- `CategoryTheory.Subobject.factors_of_comp_strongEpi`,
  `CategoryTheory.Subobject.factors_comp_iff_of_strongEpi`,
  `CategoryTheory.Subobject.factors_of_comp_isRegularEpi`,
  `CategoryTheory.Subobject.factors_comp_iff_of_isRegularEpi`: strong and regular epimorphism
  descent for `Subobject.Factors`.
- `CategoryTheory.Relates`, `CategoryTheory.rel_le_iff_relates`,
  `CategoryTheory.rel_eq_iff_relates`: generalized-element relation predicate and Yoneda
  extensionality for binary relations in `Subobject (X ⨯ Y)`.
- `CategoryTheory.diagRel`, `CategoryTheory.opRel`, `CategoryTheory.pullbackRel`,
  `CategoryTheory.kerPairRel`: diagonal, opposite, preimage, and kernel-pair binary relations.
- `CategoryTheory.IsReflRel`, `CategoryTheory.IsSymmRel`, `CategoryTheory.IsTransRel`,
  `CategoryTheory.IsEquivRel`: reflexivity, symmetry, transitivity, and equivalence-relation
  predicates on `Subobject (A ⨯ A)` and their closure properties.
- `CategoryTheory.EqRel`, `CategoryTheory.EqRel.toSubobjectOrderEmbedding`,
  `CategoryTheory.EqRel.kerPair`, `CategoryTheory.EqRel.pullback`: bundled internal equivalence
  relations on `A`, their bounded meet-semilattice structure, kernel pairs, and pullbacks.
- `CategoryTheory.isEquivRel_iff_isInternalEqRel`, `CategoryTheory.eqRelOfIsInternalEqRel`,
  `CategoryTheory.isEffectiveEqRel_arrow_iff_exists_kerPair`,
  `CategoryTheory.IsBarrExact.exists_regularEpi_eq_kerPair`,
  `CategoryTheory.effEqRelOrderEmbeddingEqRel`, `CategoryTheory.IsBarrExact.effEqRelOrderIsoEqRel`,
  `CategoryTheory.IsBarrExact.regQuotOrderIsoEqRel`: bridges between subobject equivalence
  relations, parallel-pair equivalence relations, effective equivalence relations, and regular
  quotients.

## References

* Michael Hoefnagel, Diana Rodelo, *Categorical aspects of congruence distributivity*,
  arXiv:2401.05325 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

namespace CategoryTheory
universe v u

section StrongEpiDescent
variable {C : Type u} [Category.{v} C]

namespace Subobject

/-- Diagonal lifting descent for `Subobject.Factors` along a strong epimorphism `e : E ⟶ W`: if
`e ≫ f` factors through `P : Subobject X`, then `f` factors through `P`. -/
lemma factors_of_comp_strongEpi {W E X : C} (P : Subobject X) (e : E ⟶ W) [StrongEpi e]
    {f : W ⟶ X} (h : P.Factors (e ≫ f)) : P.Factors f := by
  have sq : CommSq (P.factorThru (e ≫ f) h) e P.arrow f := ⟨P.factorThru_arrow (e ≫ f) h⟩
  exact (P.factors_iff f).mpr ⟨sq.lift, sq.fac_right⟩

/-- Precomposing with a strong epimorphism `e : E ⟶ W` preserves and reflects `P.Factors`. -/
lemma factors_comp_iff_of_strongEpi {W E X : C} (P : Subobject X) (e : E ⟶ W) [StrongEpi e]
    (f : W ⟶ X) : P.Factors (e ≫ f) ↔ P.Factors f :=
  ⟨P.factors_of_comp_strongEpi e, factors_of_factors_right e⟩

/-- Descent for `Subobject.Factors` along a regular epimorphism `e : E ⟶ W`. -/
lemma factors_of_comp_isRegularEpi {W E X : C} (P : Subobject X) (e : E ⟶ W) [IsRegularEpi e]
    {f : W ⟶ X} (h : P.Factors (e ≫ f)) : P.Factors f := by
  have : RegularEpi e := IsRegularEpi.getStruct e
  exact P.factors_of_comp_strongEpi e h

/-- Precomposing with a regular epimorphism `e : E ⟶ W` preserves and reflects `P.Factors`. -/
lemma factors_comp_iff_of_isRegularEpi {W E X : C} (P : Subobject X) (e : E ⟶ W) [IsRegularEpi e]
    (f : W ⟶ X) : P.Factors (e ≫ f) ↔ P.Factors f := by
  have : RegularEpi e := IsRegularEpi.getStruct e
  exact P.factors_comp_iff_of_strongEpi e f

end Subobject

private lemma subobject_mk_factors_iff_exists {M X W : C} (m : M ⟶ X) [Mono m] (g : W ⟶ X) :
    (Subobject.mk m).Factors g ↔ ∃ u : W ⟶ M, u ≫ m = g := Iff.rfl

end StrongEpiDescent

section InternalBinaryRelations
variable {C : Type u} [Category.{v} C]

/-- Generalized-element membership for an internal binary relation `R : Subobject (X ⨯ Y)`:
morphisms `x : S ⟶ X` and `y : S ⟶ Y` are related by `R` if `prod.lift x y` factors through `R`. -/
def Relates {X Y S : C} [HasBinaryProduct X Y] (R : Subobject (X ⨯ Y)) (x : S ⟶ X) (y : S ⟶ Y) :
    Prop := R.Factors (Limits.prod.lift x y)

/-- Definitional unfolding of `CategoryTheory.Relates`. -/
lemma relates_def {X Y S : C} [HasBinaryProduct X Y] (R : Subobject (X ⨯ Y))
    (x : S ⟶ X) (y : S ⟶ Y) : Relates R x y = R.Factors (Limits.prod.lift x y) := rfl

/-- Characterization of `Relates R x y` via `Subobject.Factors`. -/
@[grind =] lemma relates_iff {X Y S : C} [HasBinaryProduct X Y] (R : Subobject (X ⨯ Y))
    (x : S ⟶ X) (y : S ⟶ Y) : Relates R x y ↔ R.Factors (Limits.prod.lift x y) := Iff.rfl

section RelatesAPI
variable {X Y : C} [HasBinaryProduct X Y]

/-- Morphisms `x : S ⟶ X` and `y : S ⟶ Y` satisfy `Relates R x y` iff some `u : S ⟶ (R : C)`
commutes with both projections of `R.arrow`. -/
lemma relates_iff_exists {S : C} (R : Subobject (X ⨯ Y)) (x : S ⟶ X) (y : S ⟶ Y) :
    Relates R x y ↔
      ∃ u : S ⟶ (R : C), u ≫ R.arrow ≫ Limits.prod.fst = x ∧ u ≫ R.arrow ≫ Limits.prod.snd = y := by
  rw [relates_iff]
  refine ⟨fun h ↦ ⟨R.factorThru (Limits.prod.lift x y) h,
    by rw [← assoc, R.factorThru_arrow, Limits.prod.lift_fst],
    by rw [← assoc, R.factorThru_arrow, Limits.prod.lift_snd]⟩, fun ⟨u, hu₁, hu₂⟩ ↦ ?_⟩
  have hlift : u ≫ R.arrow = Limits.prod.lift x y :=
    Limits.prod.hom_ext (by rw [assoc, hu₁, Limits.prod.lift_fst])
      (by rw [assoc, hu₂, Limits.prod.lift_snd])
  rw [← hlift]; exact Subobject.factors_comp_arrow u

/-- The canonical projection pair `(R.arrow ≫ prod.fst, R.arrow ≫ prod.snd)` is related by `R`. -/
lemma relates_arrow (R : Subobject (X ⨯ Y)) :
    Relates R (R.arrow ≫ Limits.prod.fst) (R.arrow ≫ Limits.prod.snd) :=
  (relates_iff_exists R _ _).mpr ⟨𝟙 (R : C), id_comp _, id_comp _⟩

/-- Monotonicity of `Relates` in the relation argument (dot-notation form). -/
lemma Relates.of_le {S : C} {R T : Subobject (X ⨯ Y)} {x : S ⟶ X} {y : S ⟶ Y}
    (h : Relates R x y) (hle : R ≤ T) : Relates T x y :=
  Subobject.factors_of_le (Limits.prod.lift x y) hle h

/-- Monotonicity of `Relates` along an inclusion `R ≤ T` of binary relations. -/
lemma relates_of_le {S : C} {R T : Subobject (X ⨯ Y)} (hle : R ≤ T) {x : S ⟶ X} {y : S ⟶ Y}
    (h : Relates R x y) : Relates T x y := h.of_le hle

/-- Stability of `Relates` under precomposition of generalized elements by `g : T ⟶ S`. -/
lemma Relates.precomp {S T : C} {R : Subobject (X ⨯ Y)} {x : S ⟶ X} {y : S ⟶ Y}
    (h : Relates R x y) (g : T ⟶ S) : Relates R (g ≫ x) (g ≫ y) := by
  rw [relates_iff, ← Limits.prod.comp_lift]; exact Subobject.factors_of_factors_right g h

/-- Precomposing generalized elements with a strong epimorphism preserves and reflects `Relates`. -/
lemma relates_comp_iff_of_strongEpi {W E : C} (R : Subobject (X ⨯ Y)) (e : E ⟶ W) [StrongEpi e]
    (x : W ⟶ X) (y : W ⟶ Y) : Relates R (e ≫ x) (e ≫ y) ↔ Relates R x y := by
  rw [relates_iff, relates_iff, ← Limits.prod.comp_lift, R.factors_comp_iff_of_strongEpi e]

/-- Precomposing generalized elements with a regular epimorphism preserves and reflects
`Relates`. -/
lemma relates_comp_iff_of_isRegularEpi {W E : C} (R : Subobject (X ⨯ Y)) (e : E ⟶ W)
    [IsRegularEpi e] (x : W ⟶ X) (y : W ⟶ Y) : Relates R (e ≫ x) (e ≫ y) ↔ Relates R x y := by
  have : RegularEpi e := IsRegularEpi.getStruct e
  exact relates_comp_iff_of_strongEpi R e x y

/-- Generalized-element characterization of inclusion `R ≤ S` in `Subobject (X ⨯ Y)`. -/
lemma rel_le_iff_relates (R S : Subobject (X ⨯ Y)) :
    R ≤ S ↔ ∀ ⦃W : C⦄ (x : W ⟶ X) (y : W ⟶ Y), Relates R x y → Relates S x y := by
  refine ⟨fun hle _ _ _ h ↦ h.of_le hle, fun H ↦ Subobject.le_of_factors ?_⟩
  have harrow : Limits.prod.lift (R.arrow ≫ Limits.prod.fst) (R.arrow ≫ Limits.prod.snd) =
      R.arrow := Limits.prod.hom_ext (Limits.prod.lift_fst _ _) (Limits.prod.lift_snd _ _)
  rw [← harrow]; exact H (R.arrow ≫ Limits.prod.fst) (R.arrow ≫ Limits.prod.snd) (relates_arrow R)

/-- Generalized-element extensionality for binary relations in `Subobject (X ⨯ Y)`. -/
lemma rel_eq_iff_relates (R S : Subobject (X ⨯ Y)) :
    R = S ↔ ∀ ⦃W : C⦄ (x : W ⟶ X) (y : W ⟶ Y), Relates R x y ↔ Relates S x y := by
  rw [le_antisymm_iff, rel_le_iff_relates, rel_le_iff_relates]
  exact ⟨fun ⟨h₁, h₂⟩ _ x y ↦ ⟨h₁ x y, h₂ x y⟩,
    fun h ↦ ⟨fun _ x y ↦ (h x y).mp, fun _ x y ↦ (h x y).mpr⟩⟩

/-- The top binary relation `⊤ : Subobject (X ⨯ Y)` relates every pair of generalized elements. -/
@[simp] lemma top_relates {S : C} (x : S ⟶ X) (y : S ⟶ Y) : Relates (⊤ : Subobject (X ⨯ Y)) x y :=
  Subobject.top_factors (Limits.prod.lift x y)

/-- The meet `R ⊓ T` of two binary relations relates `x` and `y` iff both `R` and `T` do. -/
@[simp, grind =] lemma inf_relates {S : C} [HasPullbacks C] (R T : Subobject (X ⨯ Y))
    (x : S ⟶ X) (y : S ⟶ Y) : Relates (R ⊓ T) x y ↔ Relates R x y ∧ Relates T x y :=
  Subobject.inf_factors (Limits.prod.lift x y)

end RelatesAPI

/-- The diagonal relation `Δ_A = Subobject.mk (diag A)` in `Subobject (A ⨯ A)`. -/
noncomputable def diagRel (A : C) [HasBinaryProduct A A] : Subobject (A ⨯ A) :=
  Subobject.mk (Limits.diag A)

/-- Definitional unfolding of `CategoryTheory.diagRel`. -/
lemma diagRel_def (A : C) [HasBinaryProduct A A] : diagRel A = Subobject.mk (Limits.diag A) := rfl

/-- Generalized elements `x, y : S ⟶ A` are related by `diagRel A` if and only if `x = y`. -/
@[simp, grind =] lemma relates_diagRel_iff {A S : C} [HasBinaryProduct A A] (x y : S ⟶ A) :
    Relates (diagRel A) x y ↔ x = y := by
  rw [diagRel_def, relates_iff, subobject_mk_factors_iff_exists]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun h ↦ ⟨x, by rw [h, Limits.prod.comp_diag]⟩⟩
  have hx : u = x := by
    simpa only [Limits.prod.comp_diag, Limits.prod.lift_fst] using hu =≫ Limits.prod.fst
  have hy : u = y := by
    simpa only [Limits.prod.comp_diag, Limits.prod.lift_snd] using hu =≫ Limits.prod.snd
  exact hx.symm.trans hy

section OpRel
variable {X Y : C} [HasBinaryProduct X Y] [HasBinaryProduct Y X] [HasPullbacks C]

/-- The opposite (converse) relation `Rᵒᵖ : Subobject (Y ⨯ X)` of `R : Subobject (X ⨯ Y)`, defined
by pulling `R` back along the braiding isomorphism `Y ⨯ X ⟶ X ⨯ Y`. -/
noncomputable def opRel (R : Subobject (X ⨯ Y)) : Subobject (Y ⨯ X) :=
  (Subobject.pullback (Limits.prod.braiding Y X).hom).obj R

/-- Definitional unfolding of `CategoryTheory.opRel`. -/
lemma opRel_def (R : Subobject (X ⨯ Y)) :
    opRel R = (Subobject.pullback (Limits.prod.braiding Y X).hom).obj R := rfl

/-- The opposite relation `opRel R` relates `y` and `x` if and only if `R` relates `x` and `y`. -/
@[simp, grind =] lemma relates_opRel_iff {S : C} (R : Subobject (X ⨯ Y)) (y : S ⟶ Y) (x : S ⟶ X) :
    Relates (opRel R) y x ↔ Relates R x y := by
  rw [opRel_def, relates_iff, relates_iff, Limits.pullback_factors_iff]
  have hbraid : Limits.prod.lift y x ≫ (Limits.prod.braiding Y X).hom = Limits.prod.lift x y := by
    ext <;> simp
  rw [hbraid]

/-- Taking the opposite relation twice is the identity on `Subobject (X ⨯ Y)`. -/
@[simp, grind =] lemma opRel_opRel (R : Subobject (X ⨯ Y)) : opRel (opRel R) = R := by
  rw [rel_eq_iff_relates]; intro W x y; simp

/-- Monotonicity of `opRel` with respect to subobject inclusion. -/
lemma opRel_mono {R S : Subobject (X ⨯ Y)} (h : R ≤ S) : opRel R ≤ opRel S :=
  (Subobject.pullback (Limits.prod.braiding Y X).hom).monotone h

/-- `opRel` reflects and preserves subobject order. -/
lemma opRel_le_iff {R S : Subobject (X ⨯ Y)} : opRel R ≤ opRel S ↔ R ≤ S :=
  ⟨fun h ↦ by simpa only [opRel_opRel] using opRel_mono h, opRel_mono⟩

/-- `opRel` commutes with binary meets `⊓`. -/
@[simp, grind =] lemma opRel_inf (R S : Subobject (X ⨯ Y)) : opRel (R ⊓ S) = opRel R ⊓ opRel S :=
  Subobject.inf_pullback (Limits.prod.braiding Y X).hom R S

/-- `opRel` preserves the top relation `⊤`. -/
@[simp, grind =] lemma opRel_top : opRel (⊤ : Subobject (X ⨯ Y)) = ⊤ :=
  Subobject.pullback_top (Limits.prod.braiding Y X).hom

end OpRel

/-- The opposite of the diagonal relation `diagRel A` is `diagRel A`. -/
@[simp, grind =] lemma opRel_diagRel (A : C) [HasBinaryProduct A A] [HasPullbacks C] :
    opRel (diagRel A) = diagRel A := by rw [rel_eq_iff_relates]; intro W x y; simp [eq_comm]

section PullbackRel
variable [HasPullbacks C]

section Pair
variable {A B : C} [HasBinaryProduct A A] [HasBinaryProduct B B]

/-- Preimage (pullback) of a binary relation `R : Subobject (A ⨯ A)` along `g : B ⟶ A`, defined as
`(Subobject.pullback (prod.map g g)).obj R`. -/
noncomputable def pullbackRel (g : B ⟶ A) (R : Subobject (A ⨯ A)) : Subobject (B ⨯ B) :=
  (Subobject.pullback (Limits.prod.map g g)).obj R

/-- Definitional unfolding of `CategoryTheory.pullbackRel`. -/
lemma pullbackRel_def (g : B ⟶ A) (R : Subobject (A ⨯ A)) :
    pullbackRel g R = (Subobject.pullback (Limits.prod.map g g)).obj R := rfl

/-- Generalized elements `x, y : S ⟶ B` are related by `pullbackRel g R` iff `x ≫ g` and `y ≫ g`
are related by `R`. -/
@[simp, grind =] lemma relates_pullbackRel_iff {S : C} (g : B ⟶ A) (R : Subobject (A ⨯ A))
    (x y : S ⟶ B) : Relates (pullbackRel g R) x y ↔ Relates R (x ≫ g) (y ≫ g) := by
  rw [pullbackRel_def, relates_iff, relates_iff, Limits.pullback_factors_iff, Limits.prod.lift_map]

/-- Monotonicity of `pullbackRel g` with respect to relation inclusion. -/
lemma pullbackRel_mono (g : B ⟶ A) {R S : Subobject (A ⨯ A)} (h : R ≤ S) :
    pullbackRel g R ≤ pullbackRel g S := (Subobject.pullback (Limits.prod.map g g)).monotone h

/-- `pullbackRel g` preserves binary meets `⊓`. -/
@[simp, grind =] lemma pullbackRel_inf (g : B ⟶ A) (R S : Subobject (A ⨯ A)) :
    pullbackRel g (R ⊓ S) = pullbackRel g R ⊓ pullbackRel g S :=
  Subobject.inf_pullback (Limits.prod.map g g) R S

/-- `pullbackRel g` preserves the top relation `⊤`. -/
@[simp, grind =] lemma pullbackRel_top (g : B ⟶ A) : pullbackRel g (⊤ : Subobject (A ⨯ A)) = ⊤ :=
  Subobject.pullback_top (Limits.prod.map g g)

/-- `opRel` commutes with `pullbackRel`. -/
lemma opRel_pullbackRel (g : B ⟶ A) (R : Subobject (A ⨯ A)) :
    opRel (pullbackRel g R) = pullbackRel g (opRel R) := by
  rw [rel_eq_iff_relates]; intro W x y; simp

end Pair

/-- Pulling back a relation along `𝟙 A` is the identity. -/
@[simp, grind =] lemma pullbackRel_id {A : C} [HasBinaryProduct A A] (R : Subobject (A ⨯ A)) :
    pullbackRel (𝟙 A) R = R := by rw [rel_eq_iff_relates]; intro W x y; simp

/-- Contravariant functoriality of `pullbackRel` under morphism composition. -/
lemma pullbackRel_comp {A B D : C} [HasBinaryProduct A A] [HasBinaryProduct B B]
    [HasBinaryProduct D D] (h : D ⟶ B) (g : B ⟶ A) (R : Subobject (A ⨯ A)) :
    pullbackRel (h ≫ g) R = pullbackRel h (pullbackRel g R) := by
  rw [rel_eq_iff_relates]; intro W x y; simp [assoc]

end PullbackRel

section KerPairRel
variable [HasEqualizers C]

/-- The kernel-pair relation of `f : A ⟶ B` in `Subobject (A ⨯ A)`, defined as the equalizer
subobject of `prod.fst ≫ f` and `prod.snd ≫ f`. -/
noncomputable def kerPairRel {A B : C} [HasBinaryProduct A A] (f : A ⟶ B) : Subobject (A ⨯ A) :=
  Limits.equalizerSubobject (Limits.prod.fst ≫ f) (Limits.prod.snd ≫ f)

/-- Definitional unfolding of `CategoryTheory.kerPairRel`. -/
lemma kerPairRel_def {A B : C} [HasBinaryProduct A A] (f : A ⟶ B) :
    kerPairRel f = Limits.equalizerSubobject (Limits.prod.fst ≫ f) (Limits.prod.snd ≫ f) := rfl

/-- Generalized elements `x, y : S ⟶ A` are related by `kerPairRel f` iff `x ≫ f = y ≫ f`. -/
@[simp, grind =] lemma relates_kerPairRel_iff {A B S : C} [HasBinaryProduct A A]
    (f : A ⟶ B) (x y : S ⟶ A) : Relates (kerPairRel f) x y ↔ x ≫ f = y ≫ f := by
  rw [kerPairRel_def, relates_iff, Limits.equalizerSubobject_factors_iff,
    Limits.prod.lift_fst_assoc, Limits.prod.lift_snd_assoc]

/-- The kernel-pair relation of `𝟙 A` is the diagonal relation `diagRel A`. -/
@[simp, grind =] lemma kerPairRel_id (A : C) [HasBinaryProduct A A] :
    kerPairRel (𝟙 A) = diagRel A := by rw [rel_eq_iff_relates]; intro W x y; simp

/-- The kernel-pair relation of `terminal.from A` is the top relation `⊤`. -/
lemma kerPairRel_terminal_from (A : C) [HasBinaryProduct A A] [HasTerminal C] :
    kerPairRel (terminal.from A) = ⊤ := by
  rw [rel_eq_iff_relates]
  intro W x y
  simp [Limits.terminal.hom_ext (x ≫ terminal.from A) (y ≫ terminal.from A)]

/-- Postcomposing `f : A ⟶ B` with a monomorphism `m : B ⟶ D` leaves `kerPairRel` unchanged. -/
lemma kerPairRel_comp_mono {A B D : C} [HasBinaryProduct A A] (f : A ⟶ B) (m : B ⟶ D) [Mono m] :
    kerPairRel (f ≫ m) = kerPairRel f := by
  rw [rel_eq_iff_relates]; intro W x y; simp [← assoc, cancel_mono m]

/-- Pulling back `kerPairRel f` along `g : B ⟶ A` yields `kerPairRel (g ≫ f)`. -/
lemma pullbackRel_kerPairRel {A B D : C} [HasBinaryProduct A A] [HasBinaryProduct B B]
    [HasPullbacks C] (g : B ⟶ A) (f : A ⟶ D) :
    pullbackRel g (kerPairRel f) = kerPairRel (g ≫ f) := by
  rw [rel_eq_iff_relates]; intro W x y; simp [assoc]

/-- Pulling back the diagonal relation `diagRel A` along `g : B ⟶ A` yields `kerPairRel g`. -/
lemma pullbackRel_diagRel {A B : C} [HasBinaryProduct A A] [HasBinaryProduct B B]
    [HasPullbacks C] (g : B ⟶ A) : pullbackRel g (diagRel A) = kerPairRel g := by
  rw [rel_eq_iff_relates]; intro W x y; simp

/-- The two projections of `(kerPairRel f).arrow` form a categorical kernel pair for `f`. -/
lemma isKernelPair_kerPairRel_arrow {A B : C} [HasBinaryProduct A A] (f : A ⟶ B) :
    IsKernelPair f ((kerPairRel f).arrow ≫ Limits.prod.fst)
      ((kerPairRel f).arrow ≫ Limits.prod.snd) := by
  have hw : ((kerPairRel f).arrow ≫ Limits.prod.fst) ≫ f =
      ((kerPairRel f).arrow ≫ Limits.prod.snd) ≫ f :=
    (relates_kerPairRel_iff f _ _).mp (relates_arrow (kerPairRel f))
  let l (s : PullbackCone f f) : s.pt ⟶ (kerPairRel f : C) :=
    (kerPairRel f).factorThru (Limits.prod.lift s.fst s.snd)
      ((relates_kerPairRel_iff f s.fst s.snd).mpr s.condition)
  have hl (s : PullbackCone f f) : l s ≫ (kerPairRel f).arrow = Limits.prod.lift s.fst s.snd :=
    (kerPairRel f).factorThru_arrow _ _
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw (fun s ↦ l s)
    (fun s ↦ by rw [← assoc, hl s, Limits.prod.lift_fst])
    (fun s ↦ by rw [← assoc, hl s, Limits.prod.lift_snd])
    (fun s m hm₁ hm₂ ↦ (cancel_mono (kerPairRel f).arrow).mp ?_)⟩⟩
  rw [hl s]
  exact Limits.prod.hom_ext (by rw [assoc, hm₁, Limits.prod.lift_fst])
    (by rw [assoc, hm₂, Limits.prod.lift_snd])

/-- When `f : A ⟶ B` admits a pullback with itself, `kerPairRel f` equals the subobject determined
by `prod.lift (pullback.fst f f) (pullback.snd f f) : pullback f f ⟶ A ⨯ A`. -/
lemma kerPairRel_eq_mk_pullback {A B : C} [HasBinaryProduct A A] (f : A ⟶ B) [HasPullback f f] :
    kerPairRel f = Subobject.mk (Limits.prod.lift (pullback.fst f f) (pullback.snd f f)) := by
  rw [rel_eq_iff_relates]
  intro W x y
  rw [relates_kerPairRel_iff, relates_iff, subobject_mk_factors_iff_exists]
  refine ⟨fun h ↦ ⟨pullback.lift x y h, by ext <;> simp⟩, fun ⟨u, hu⟩ ↦ ?_⟩
  have hx : u ≫ pullback.fst f f = x := by
    simpa only [assoc, Limits.prod.lift_fst] using hu =≫ Limits.prod.fst
  have hy : u ≫ pullback.snd f f = y := by
    simpa only [assoc, Limits.prod.lift_snd] using hu =≫ Limits.prod.snd
  rw [← hx, ← hy, assoc, pullback.condition, assoc]

/-- For any limit binary product cone `BinaryFan.mk p₁ p₂` with apex `A`, the intersection of the
kernel-pair relations of `p₁` and `p₂` is the diagonal relation `diagRel A`. -/
lemma kerPairRel_inf_of_isLimit_binaryFan {A X Y : C} [HasBinaryProduct A A] [HasPullbacks C]
    {p₁ : A ⟶ X} {p₂ : A ⟶ Y} (hc : IsLimit (BinaryFan.mk p₁ p₂)) :
    kerPairRel p₁ ⊓ kerPairRel p₂ = diagRel A := by
  rw [rel_eq_iff_relates]
  intro W x y
  rw [inf_relates, relates_kerPairRel_iff, relates_kerPairRel_iff, relates_diagRel_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ BinaryFan.IsLimit.hom_ext hc h₁ h₂, fun h ↦ ⟨h ▸ rfl, h ▸ rfl⟩⟩

/-- For any binary product `X ⨯ Y`, the meet of `kerPairRel prod.fst` and `kerPairRel prod.snd` is
`diagRel (X ⨯ Y)`. -/
@[simp] lemma kerPairRel_fst_inf_kerPairRel_snd (X Y : C) [HasBinaryProduct X Y]
    [HasBinaryProduct (X ⨯ Y) (X ⨯ Y)] [HasPullbacks C] :
    kerPairRel (Limits.prod.fst : X ⨯ Y ⟶ X) ⊓ kerPairRel (Limits.prod.snd : X ⨯ Y ⟶ Y) =
      diagRel (X ⨯ Y) :=
  kerPairRel_inf_of_isLimit_binaryFan (Limits.prodIsProd X Y)

end KerPairRel
end InternalBinaryRelations

section InternalRelationProperties
variable {C : Type u} [Category.{v} C]

section ReflAndTrans
variable {A : C} [HasBinaryProduct A A]

/-- A binary relation `R : Subobject (A ⨯ A)` is reflexive if `Relates R x x` holds for every
generalized element `x : W ⟶ A`. -/
def IsReflRel (R : Subobject (A ⨯ A)) : Prop := ∀ ⦃W : C⦄ (x : W ⟶ A), Relates R x x

/-- Definitional unfolding of `CategoryTheory.IsReflRel`. -/
lemma isReflRel_def (R : Subobject (A ⨯ A)) : IsReflRel R = ∀ ⦃W : C⦄ (x : W ⟶ A), Relates R x x :=
  rfl

/-- Generalized-element characterization of `IsReflRel`. -/
@[grind =] lemma isReflRel_iff (R : Subobject (A ⨯ A)) :
    IsReflRel R ↔ ∀ ⦃W : C⦄ (x : W ⟶ A), Relates R x x := Iff.rfl

/-- Applying `h : IsReflRel R` to a generalized element `x : W ⟶ A`. -/
lemma IsReflRel.relates_self {W : C} {R : Subobject (A ⨯ A)} (h : IsReflRel R) (x : W ⟶ A) :
    Relates R x x := h x

/-- A relation `R : Subobject (A ⨯ A)` is reflexive if and only if `diagRel A ≤ R`. -/
lemma isReflRel_iff_diagRel_le (R : Subobject (A ⨯ A)) : IsReflRel R ↔ diagRel A ≤ R := by
  rw [isReflRel_iff, rel_le_iff_relates]
  refine ⟨fun h W x y hxy ↦ ?_, fun h W x ↦ h x x (by simp)⟩
  rw [relates_diagRel_iff] at hxy; exact hxy ▸ h x

/-- A binary relation `R : Subobject (A ⨯ A)` is transitive if `Relates R x y` and `Relates R y z`
imply `Relates R x z` for all generalized elements `x, y, z : W ⟶ A`. -/
def IsTransRel (R : Subobject (A ⨯ A)) : Prop :=
  ∀ ⦃W : C⦄ {x y z : W ⟶ A}, Relates R x y → Relates R y z → Relates R x z

/-- Definitional unfolding of `CategoryTheory.IsTransRel`. -/
lemma isTransRel_def (R : Subobject (A ⨯ A)) :
    IsTransRel R = ∀ ⦃W : C⦄ {x y z : W ⟶ A}, Relates R x y → Relates R y z → Relates R x z := rfl

/-- Generalized-element characterization of `IsTransRel`. -/
@[grind =] lemma isTransRel_iff (R : Subobject (A ⨯ A)) :
    IsTransRel R ↔ ∀ ⦃W : C⦄ {x y z : W ⟶ A}, Relates R x y → Relates R y z → Relates R x z :=
  Iff.rfl

/-- Transitivity of `Relates R` under `IsTransRel R`. -/
lemma IsTransRel.trans {W : C} {R : Subobject (A ⨯ A)} (h : IsTransRel R) {x y z : W ⟶ A}
    (hxy : Relates R x y) (hyz : Relates R y z) : Relates R x z := h hxy hyz

end ReflAndTrans

section SymmAndEquiv
variable {A : C} [HasBinaryProduct A A] [HasPullbacks C]

/-- A binary relation `R : Subobject (A ⨯ A)` is symmetric if `opRel R ≤ R`. -/
def IsSymmRel (R : Subobject (A ⨯ A)) : Prop := opRel R ≤ R

/-- Definitional unfolding of `CategoryTheory.IsSymmRel`. -/
lemma isSymmRel_def (R : Subobject (A ⨯ A)) : IsSymmRel R = (opRel R ≤ R) := rfl

/-- Definitional characterization of `IsSymmRel`. -/
@[grind =] lemma isSymmRel_iff (R : Subobject (A ⨯ A)) : IsSymmRel R ↔ opRel R ≤ R := Iff.rfl

/-- Generalized-element characterization of `IsSymmRel`. -/
lemma isSymmRel_iff_relates (R : Subobject (A ⨯ A)) :
    IsSymmRel R ↔ ∀ ⦃W : C⦄ {x y : W ⟶ A}, Relates R x y → Relates R y x := by
  rw [isSymmRel_iff, rel_le_iff_relates]
  exact ⟨fun h W x y hxy ↦ h y x ((relates_opRel_iff R y x).mpr hxy),
    fun h W x y hxy ↦ h ((relates_opRel_iff R x y).mp hxy)⟩

/-- Symmetry of `Relates R` under `IsSymmRel R`. -/
lemma IsSymmRel.symm {W : C} {R : Subobject (A ⨯ A)} (h : IsSymmRel R) {x y : W ⟶ A}
    (hxy : Relates R x y) : Relates R y x := (isSymmRel_iff_relates R).mp h hxy

/-- If `R` is symmetric, then `opRel R = R`. -/
lemma IsSymmRel.opRel_eq {R : Subobject (A ⨯ A)} (h : IsSymmRel R) : opRel R = R :=
  le_antisymm h (by simpa only [opRel_opRel] using opRel_mono h)

/-- A binary relation `R : Subobject (A ⨯ A)` is an internal equivalence relation if it is
reflexive, symmetric, and transitive. -/
def IsEquivRel (R : Subobject (A ⨯ A)) : Prop := IsReflRel R ∧ IsSymmRel R ∧ IsTransRel R

/-- Definitional unfolding of `CategoryTheory.IsEquivRel`. -/
lemma isEquivRel_def (R : Subobject (A ⨯ A)) :
    IsEquivRel R = (IsReflRel R ∧ IsSymmRel R ∧ IsTransRel R) := rfl

/-- Characterization of `IsEquivRel` as conjunction of reflexivity, symmetry, and transitivity. -/
@[grind =] lemma isEquivRel_iff (R : Subobject (A ⨯ A)) :
    IsEquivRel R ↔ IsReflRel R ∧ IsSymmRel R ∧ IsTransRel R := Iff.rfl

/-- Every internal equivalence relation is reflexive. -/
lemma IsEquivRel.isRefl {R : Subobject (A ⨯ A)} (h : IsEquivRel R) : IsReflRel R := h.1

/-- Every internal equivalence relation is symmetric. -/
lemma IsEquivRel.isSymm {R : Subobject (A ⨯ A)} (h : IsEquivRel R) : IsSymmRel R := h.2.1

/-- Every internal equivalence relation is transitive. -/
lemma IsEquivRel.isTrans {R : Subobject (A ⨯ A)} (h : IsEquivRel R) : IsTransRel R := h.2.2

/-- For any internal equivalence relation `R`, `opRel R = R`. -/
lemma IsEquivRel.opRel_eq {R : Subobject (A ⨯ A)} (h : IsEquivRel R) : opRel R = R :=
  h.isSymm.opRel_eq

end SymmAndEquiv

section Closure

/-- The diagonal relation `diagRel A` is reflexive. -/
lemma isReflRel_diagRel (A : C) [HasBinaryProduct A A] : IsReflRel (diagRel A) :=
  fun _ _ ↦ by simp

/-- The top relation `⊤ : Subobject (A ⨯ A)` is reflexive. -/
lemma isReflRel_top (A : C) [HasBinaryProduct A A] : IsReflRel (⊤ : Subobject (A ⨯ A)) :=
  fun _ _ ↦ by simp

/-- The diagonal relation `diagRel A` is transitive. -/
lemma isTransRel_diagRel (A : C) [HasBinaryProduct A A] : IsTransRel (diagRel A) := by
  intro W x y z hxy hyz; rw [relates_diagRel_iff] at hxy hyz ⊢; exact hxy.trans hyz

/-- The top relation `⊤ : Subobject (A ⨯ A)` is transitive. -/
lemma isTransRel_top (A : C) [HasBinaryProduct A A] : IsTransRel (⊤ : Subobject (A ⨯ A)) :=
  fun _ _ _ _ _ _ ↦ by simp

section WithPullbacks
variable [HasPullbacks C]

/-- The opposite of a reflexive relation is reflexive. -/
lemma IsReflRel.opRel {A : C} [HasBinaryProduct A A] {R : Subobject (A ⨯ A)} (h : IsReflRel R) :
    IsReflRel (CategoryTheory.opRel R) := fun _ x ↦ by simp [h x]

/-- The meet of two reflexive relations is reflexive. -/
lemma IsReflRel.inf {A : C} [HasBinaryProduct A A] {R S : Subobject (A ⨯ A)}
    (hR : IsReflRel R) (hS : IsReflRel S) : IsReflRel (R ⊓ S) := fun _ x ↦ by simp [hR x, hS x]

/-- Pulling back a reflexive relation along `g : B ⟶ A` yields a reflexive relation. -/
lemma IsReflRel.pullbackRel {A B : C} [HasBinaryProduct A A] [HasBinaryProduct B B]
    {R : Subobject (A ⨯ A)} (h : IsReflRel R) (g : B ⟶ A) :
    IsReflRel (CategoryTheory.pullbackRel g R) := fun _ x ↦ by simp [h (x ≫ g)]

/-- The diagonal relation `diagRel A` is symmetric. -/
lemma isSymmRel_diagRel (A : C) [HasBinaryProduct A A] : IsSymmRel (diagRel A) := by
  rw [isSymmRel_iff, opRel_diagRel]

/-- The top relation `⊤ : Subobject (A ⨯ A)` is symmetric. -/
lemma isSymmRel_top (A : C) [HasBinaryProduct A A] : IsSymmRel (⊤ : Subobject (A ⨯ A)) := by
  rw [isSymmRel_iff, opRel_top]

/-- The opposite of a symmetric relation is symmetric. -/
lemma IsSymmRel.opRel {A : C} [HasBinaryProduct A A] {R : Subobject (A ⨯ A)} (h : IsSymmRel R) :
    IsSymmRel (CategoryTheory.opRel R) := by rw [isSymmRel_iff, opRel_opRel]; exact h.opRel_eq.ge

/-- The meet of two symmetric relations is symmetric. -/
lemma IsSymmRel.inf {A : C} [HasBinaryProduct A A] {R S : Subobject (A ⨯ A)}
    (hR : IsSymmRel R) (hS : IsSymmRel S) : IsSymmRel (R ⊓ S) := by
  rw [isSymmRel_iff, opRel_inf]; exact inf_le_inf hR hS

/-- Pulling back a symmetric relation along `g : B ⟶ A` yields a symmetric relation. -/
lemma IsSymmRel.pullbackRel {A B : C} [HasBinaryProduct A A] [HasBinaryProduct B B]
    {R : Subobject (A ⨯ A)} (h : IsSymmRel R) (g : B ⟶ A) :
    IsSymmRel (CategoryTheory.pullbackRel g R) := by
  rw [isSymmRel_iff, opRel_pullbackRel]; exact pullbackRel_mono g h

/-- The opposite of a transitive relation is transitive. -/
lemma IsTransRel.opRel {A : C} [HasBinaryProduct A A] {R : Subobject (A ⨯ A)} (h : IsTransRel R) :
    IsTransRel (CategoryTheory.opRel R) := by
  intro W x y z hxy hyz; rw [relates_opRel_iff] at hxy hyz ⊢; exact h hyz hxy

/-- The meet of two transitive relations is transitive. -/
lemma IsTransRel.inf {A : C} [HasBinaryProduct A A] {R S : Subobject (A ⨯ A)}
    (hR : IsTransRel R) (hS : IsTransRel S) : IsTransRel (R ⊓ S) := by
  intro W x y z hxy hyz; rw [inf_relates] at hxy hyz ⊢; exact ⟨hR hxy.1 hyz.1, hS hxy.2 hyz.2⟩

/-- Pulling back a transitive relation along `g : B ⟶ A` yields a transitive relation. -/
lemma IsTransRel.pullbackRel {A B : C} [HasBinaryProduct A A] [HasBinaryProduct B B]
    {R : Subobject (A ⨯ A)} (h : IsTransRel R) (g : B ⟶ A) :
    IsTransRel (CategoryTheory.pullbackRel g R) := by
  intro W x y z hxy hyz; rw [relates_pullbackRel_iff] at hxy hyz ⊢; exact h hxy hyz

/-- The diagonal relation `diagRel A` is an internal equivalence relation. -/
lemma isEquivRel_diagRel (A : C) [HasBinaryProduct A A] : IsEquivRel (diagRel A) :=
  ⟨isReflRel_diagRel A, isSymmRel_diagRel A, isTransRel_diagRel A⟩

/-- The top relation `⊤ : Subobject (A ⨯ A)` is an internal equivalence relation. -/
lemma isEquivRel_top (A : C) [HasBinaryProduct A A] : IsEquivRel (⊤ : Subobject (A ⨯ A)) :=
  ⟨isReflRel_top A, isSymmRel_top A, isTransRel_top A⟩

/-- The opposite of an internal equivalence relation is an internal equivalence relation. -/
lemma IsEquivRel.opRel {A : C} [HasBinaryProduct A A] {R : Subobject (A ⨯ A)} (h : IsEquivRel R) :
    IsEquivRel (CategoryTheory.opRel R) := ⟨h.isRefl.opRel, h.isSymm.opRel, h.isTrans.opRel⟩

/-- The meet of two internal equivalence relations is an internal equivalence relation. -/
lemma IsEquivRel.inf {A : C} [HasBinaryProduct A A] {R S : Subobject (A ⨯ A)}
    (hR : IsEquivRel R) (hS : IsEquivRel S) : IsEquivRel (R ⊓ S) :=
  ⟨hR.isRefl.inf hS.isRefl, hR.isSymm.inf hS.isSymm, hR.isTrans.inf hS.isTrans⟩

/-- Pulling back an internal equivalence relation along `g : B ⟶ A` yields an internal equivalence
relation on `B`. -/
lemma IsEquivRel.pullbackRel {A B : C} [HasBinaryProduct A A] [HasBinaryProduct B B]
    {R : Subobject (A ⨯ A)} (h : IsEquivRel R) (g : B ⟶ A) :
    IsEquivRel (CategoryTheory.pullbackRel g R) :=
  ⟨h.isRefl.pullbackRel g, h.isSymm.pullbackRel g, h.isTrans.pullbackRel g⟩

end WithPullbacks

section WithEqualizers
variable {A B : C} [HasBinaryProduct A A] [HasEqualizers C]

/-- Every kernel-pair relation `kerPairRel f` is reflexive. -/
lemma isReflRel_kerPairRel (f : A ⟶ B) : IsReflRel (kerPairRel f) := fun _ _ ↦ by simp

/-- Every kernel-pair relation `kerPairRel f` is symmetric. -/
lemma isSymmRel_kerPairRel [HasPullbacks C] (f : A ⟶ B) : IsSymmRel (kerPairRel f) := by
  rw [isSymmRel_iff_relates]
  intro W x y hxy; simpa only [relates_kerPairRel_iff, eq_comm] using hxy

/-- Every kernel-pair relation `kerPairRel f` is transitive. -/
lemma isTransRel_kerPairRel (f : A ⟶ B) : IsTransRel (kerPairRel f) := by
  intro W x y z hxy hyz; rw [relates_kerPairRel_iff] at hxy hyz ⊢; exact hxy.trans hyz

/-- Every kernel-pair relation `kerPairRel f` is an internal equivalence relation. -/
lemma isEquivRel_kerPairRel [HasPullbacks C] (f : A ⟶ B) : IsEquivRel (kerPairRel f) :=
  ⟨isReflRel_kerPairRel f, isSymmRel_kerPairRel f, isTransRel_kerPairRel f⟩

end WithEqualizers
end Closure
end InternalRelationProperties

section BundledEqRel
variable {C : Type u} [Category.{v} C]

/-- Bundled internal equivalence relation on `A : C`, consisting of a subobject of `A ⨯ A` that is
reflexive, symmetric, and transitive. -/
@[ext]
structure EqRel (A : C) [HasBinaryProduct A A] [HasPullbacks C] where
  /-- Underlying binary relation subobject in `Subobject (A ⨯ A)`. -/
  rel : Subobject (A ⨯ A)
  /-- Proof that `rel` is reflexive, symmetric, and transitive. -/
  isEquiv : IsEquivRel rel

namespace EqRel
section LatticeStructure
variable {A : C} [HasBinaryProduct A A] [HasPullbacks C]

/-- Reflexivity of the underlying relation `R.rel`. -/
lemma isRefl (R : EqRel A) : IsReflRel R.rel := R.isEquiv.isRefl

/-- Symmetry of the underlying relation `R.rel`. -/
lemma isSymm (R : EqRel A) : IsSymmRel R.rel := R.isEquiv.isSymm

/-- Transitivity of the underlying relation `R.rel`. -/
lemma isTrans (R : EqRel A) : IsTransRel R.rel := R.isEquiv.isTrans

/-- The opposite of `R.rel` equals `R.rel`. -/
@[simp] lemma opRel_eq (R : EqRel A) : opRel R.rel = R.rel := R.isSymm.opRel_eq

/-- Partial order on `EqRel A` inherited from `Subobject (A ⨯ A)` via `EqRel.rel`. -/
noncomputable instance instPartialOrder : PartialOrder (EqRel A) :=
  PartialOrder.lift EqRel.rel (fun _ _ ↦ EqRel.ext)

/-- Definitional characterization of `R ≤ S` in `EqRel A`. -/
lemma le_def {R S : EqRel A} : R ≤ S ↔ R.rel ≤ S.rel := Iff.rfl

/-- Order comparison on constructors of `EqRel A`. -/
@[simp, grind =] lemma mk_le_mk {r₁ r₂ : Subobject (A ⨯ A)}
    (h₁ : IsEquivRel r₁) (h₂ : IsEquivRel r₂) :
    (⟨r₁, h₁⟩ : EqRel A) ≤ ⟨r₂, h₂⟩ ↔ r₁ ≤ r₂ := Iff.rfl

/-- `EqRel.rel` reflects and preserves order. -/
lemma rel_le_rel_iff {R S : EqRel A} : R.rel ≤ S.rel ↔ R ≤ S := Iff.rfl

/-- Bounded order on `EqRel A` with bottom `diagRel A` and top `⊤`. -/
noncomputable instance instBoundedOrder : BoundedOrder (EqRel A) where
  bot := ⟨diagRel A, isEquivRel_diagRel A⟩
  bot_le R := (isReflRel_iff_diagRel_le R.rel).mp R.isRefl
  top := ⟨⊤, isEquivRel_top A⟩
  le_top _ := le_def.mpr le_top

/-- `EqRel A` is inhabited by the diagonal equivalence relation `⊥`. -/
noncomputable instance instInhabited : Inhabited (EqRel A) := ⟨⊥⟩

/-- The underlying relation of `⊥ : EqRel A` is `diagRel A`. -/
@[simp, grind =] lemma bot_rel : (⊥ : EqRel A).rel = diagRel A := rfl

/-- The underlying relation of `⊤ : EqRel A` is `⊤ : Subobject (A ⨯ A)`. -/
@[simp, grind =] lemma top_rel : (⊤ : EqRel A).rel = ⊤ := rfl

/-- Meet-semilattice structure on `EqRel A` given by subobject intersection `⊓`. -/
noncomputable instance instSemilatticeInf : SemilatticeInf (EqRel A) where
  inf R S := ⟨R.rel ⊓ S.rel, R.isEquiv.inf S.isEquiv⟩
  inf_le_left _ _ := le_def.mpr inf_le_left
  inf_le_right _ _ := le_def.mpr inf_le_right
  le_inf _ _ _ h₁ h₂ := le_def.mpr (le_inf h₁ h₂)

/-- The underlying relation of `R ⊓ S` in `EqRel A` is `R.rel ⊓ S.rel`. -/
@[simp, grind =] lemma inf_rel (R S : EqRel A) : (R ⊓ S).rel = R.rel ⊓ S.rel := rfl

/-- Canonical order embedding of `EqRel A` into `Subobject (A ⨯ A)`. -/
noncomputable def toSubobjectOrderEmbedding : EqRel A ↪o Subobject (A ⨯ A) where
  toFun := EqRel.rel
  inj' _ _ := EqRel.ext
  map_rel_iff' := Iff.rfl

/-- Definitional unfolding of `CategoryTheory.EqRel.toSubobjectOrderEmbedding`. -/
lemma toSubobjectOrderEmbedding_def :
    (toSubobjectOrderEmbedding : EqRel A ↪o Subobject (A ⨯ A)) =
      ⟨⟨EqRel.rel, fun _ _ ↦ EqRel.ext⟩, Iff.rfl⟩ := rfl

/-- Evaluating `EqRel.toSubobjectOrderEmbedding` returns the underlying relation `R.rel`. -/
@[simp, grind =] lemma toSubobjectOrderEmbedding_apply (R : EqRel A) :
    toSubobjectOrderEmbedding R = R.rel := rfl

end LatticeStructure

section Operations
variable [HasPullbacks C]

/-- Bundled kernel-pair equivalence relation `EqRel.kerPair f` of a morphism `f : A ⟶ B`. -/
noncomputable def kerPair {A B : C} [HasBinaryProduct A A] [HasEqualizers C] (f : A ⟶ B) :
    EqRel A := ⟨kerPairRel f, isEquivRel_kerPairRel f⟩

/-- Definitional unfolding of `CategoryTheory.EqRel.kerPair`. -/
lemma kerPair_def {A B : C} [HasBinaryProduct A A] [HasEqualizers C] (f : A ⟶ B) :
    kerPair f = ⟨kerPairRel f, isEquivRel_kerPairRel f⟩ := rfl

/-- The underlying relation of `EqRel.kerPair f` is `kerPairRel f`. -/
@[simp, grind =] lemma kerPair_rel {A B : C} [HasBinaryProduct A A] [HasEqualizers C] (f : A ⟶ B) :
    (kerPair f).rel = kerPairRel f := rfl

/-- The bundled kernel pair of `𝟙 A` is `⊥ : EqRel A`. -/
@[simp] lemma kerPair_id (A : C) [HasBinaryProduct A A] [HasEqualizers C] :
    kerPair (𝟙 A) = (⊥ : EqRel A) := by ext : 1; simp

/-- The bundled kernel pair of `terminal.from A` is `⊤ : EqRel A`. -/
lemma kerPair_terminal_from (A : C) [HasBinaryProduct A A] [HasEqualizers C] [HasTerminal C] :
    kerPair (terminal.from A) = (⊤ : EqRel A) := by ext : 1; simp [kerPairRel_terminal_from]

/-- Postcomposing `f : A ⟶ B` with a monomorphism `m : B ⟶ D` leaves `EqRel.kerPair` unchanged. -/
lemma kerPair_comp_mono {A B D : C} [HasBinaryProduct A A] [HasEqualizers C]
    (f : A ⟶ B) (m : B ⟶ D) [Mono m] : kerPair (f ≫ m) = kerPair f :=
  EqRel.ext (kerPairRel_comp_mono f m)

section PullbackPair
variable {A B : C} [HasBinaryProduct A A] [HasBinaryProduct B B]

/-- Preimage (pullback) of an internal equivalence relation `R : EqRel A` along `g : B ⟶ A`. -/
noncomputable def pullback (g : B ⟶ A) (R : EqRel A) : EqRel B :=
  ⟨pullbackRel g R.rel, R.isEquiv.pullbackRel g⟩

/-- Definitional unfolding of `CategoryTheory.EqRel.pullback`. -/
lemma pullback_def (g : B ⟶ A) (R : EqRel A) :
    pullback g R = ⟨pullbackRel g R.rel, R.isEquiv.pullbackRel g⟩ := rfl

/-- The underlying relation of `EqRel.pullback g R` is `pullbackRel g R.rel`. -/
@[simp, grind =] lemma pullback_rel (g : B ⟶ A) (R : EqRel A) :
    (pullback g R).rel = pullbackRel g R.rel := rfl

/-- Monotonicity of `EqRel.pullback g` with respect to equivalence-relation inclusion. -/
lemma pullback_mono (g : B ⟶ A) {R S : EqRel A} (h : R ≤ S) : pullback g R ≤ pullback g S :=
  pullbackRel_mono g h

/-- `EqRel.pullback g` preserves binary meets `⊓`. -/
@[simp] lemma pullback_inf (g : B ⟶ A) (R S : EqRel A) :
    pullback g (R ⊓ S) = pullback g R ⊓ pullback g S := by ext : 1; simp

/-- `EqRel.pullback g` preserves `⊤`. -/
@[simp] lemma pullback_top (g : B ⟶ A) : pullback g (⊤ : EqRel A) = ⊤ := by ext : 1; simp

/-- Pulling back `EqRel.kerPair f` along `g : B ⟶ A` gives `EqRel.kerPair (g ≫ f)`. -/
lemma pullback_kerPair {D : C} [HasEqualizers C] (g : B ⟶ A) (f : A ⟶ D) :
    pullback g (kerPair f) = kerPair (g ≫ f) := EqRel.ext (pullbackRel_kerPairRel g f)

/-- Pulling back `⊥ : EqRel A` along `g : B ⟶ A` yields `EqRel.kerPair g`. -/
lemma pullback_bot [HasEqualizers C] (g : B ⟶ A) : pullback g (⊥ : EqRel A) = kerPair g := by
  ext : 1; simp [pullbackRel_diagRel]

end PullbackPair

/-- Pulling back an equivalence relation along `𝟙 A` is the identity on `EqRel A`. -/
@[simp] lemma pullback_id {A : C} [HasBinaryProduct A A] (R : EqRel A) : pullback (𝟙 A) R = R := by
  ext : 1; simp

/-- Contravariant functoriality of `EqRel.pullback` under morphism composition. -/
lemma pullback_comp {A B D : C} [HasBinaryProduct A A] [HasBinaryProduct B B]
    [HasBinaryProduct D D] (h : D ⟶ B) (g : B ⟶ A) (R : EqRel A) :
    pullback (h ≫ g) R = pullback h (pullback g R) := EqRel.ext (pullbackRel_comp h g R.rel)

/-- For any limit binary product cone `BinaryFan.mk p₁ p₂` with apex `A`, the meet of
`EqRel.kerPair p₁` and `EqRel.kerPair p₂` in `EqRel A` is `⊥`. -/
lemma kerPair_inf_of_isLimit_binaryFan {A X Y : C} [HasBinaryProduct A A] [HasEqualizers C]
    {p₁ : A ⟶ X} {p₂ : A ⟶ Y} (hc : IsLimit (BinaryFan.mk p₁ p₂)) :
    kerPair p₁ ⊓ kerPair p₂ = (⊥ : EqRel A) := by
  ext : 1; simp [kerPairRel_inf_of_isLimit_binaryFan hc]

/-- For any binary product `X ⨯ Y`, `EqRel.kerPair prod.fst ⊓ EqRel.kerPair prod.snd = ⊥`. -/
@[simp] lemma kerPair_fst_inf_kerPair_snd (X Y : C) [HasBinaryProduct X Y]
    [HasBinaryProduct (X ⨯ Y) (X ⨯ Y)] [HasEqualizers C] :
    kerPair (Limits.prod.fst : X ⨯ Y ⟶ X) ⊓ kerPair (Limits.prod.snd : X ⨯ Y ⟶ Y) =
      (⊥ : EqRel (X ⨯ Y)) :=
  kerPair_inf_of_isLimit_binaryFan (Limits.prodIsProd X Y)

end Operations
end EqRel
end BundledEqRel

section Bridges
variable {C : Type u} [Category.{v} C]

/-- For any parallel-pair internal equivalence relation `r₁, r₂ : R₀ ⟶ A`, the induced morphism
`prod.lift r₁ r₂ : R₀ ⟶ A ⨯ A` is a monomorphism. -/
lemma IsInternalEqRel.mono_prod_lift {R₀ A : C} [HasBinaryProduct A A] {r₁ r₂ : R₀ ⟶ A}
    (h : IsInternalEqRel r₁ r₂) : Mono (Limits.prod.lift r₁ r₂) :=
  ⟨fun _ _ huv ↦ h.hom_ext
    (by simpa only [assoc, Limits.prod.lift_fst] using huv =≫ Limits.prod.fst)
    (by simpa only [assoc, Limits.prod.lift_snd] using huv =≫ Limits.prod.snd)⟩

/-- A subobject `R : Subobject (A ⨯ A)` satisfies `IsEquivRel R` if and only if its projection pair
`(R.arrow ≫ prod.fst, R.arrow ≫ prod.snd)` satisfies `IsInternalEqRel`. -/
theorem isEquivRel_iff_isInternalEqRel {A : C} [HasBinaryProduct A A] [HasPullbacks C]
    (R : Subobject (A ⨯ A)) :
    IsEquivRel R ↔ IsInternalEqRel (R.arrow ≫ Limits.prod.fst) (R.arrow ≫ Limits.prod.snd) := by
  rw [isEquivRel_iff, isInternalEqRel_iff]
  refine ⟨fun ⟨hrefl, hsymm, htrans⟩ ↦ ?_, fun ⟨_, ⟨δ, hδ₁, hδ₂⟩, ⟨σ, hσ₁, hσ₂⟩, htrans⟩ ↦ ?_⟩
  · refine ⟨fun W u v hu₁ hu₂ ↦ (cancel_mono R.arrow).mp (Limits.prod.hom_ext
      (by simpa only [assoc] using hu₁) (by simpa only [assoc] using hu₂)),
      (relates_iff_exists R (𝟙 A) (𝟙 A)).mp (hrefl (𝟙 A)),
      (relates_iff_exists R _ _).mp (hsymm.symm (relates_arrow R)),
      fun W a b hab ↦ (relates_iff_exists R (a ≫ R.arrow ≫ Limits.prod.fst)
        (b ≫ R.arrow ≫ Limits.prod.snd)).mp (htrans
          ((relates_iff_exists R _ _).mpr ⟨a, rfl, hab⟩)
          ((relates_iff_exists R _ _).mpr ⟨b, rfl, rfl⟩))⟩
  · refine ⟨fun W x ↦ (relates_iff_exists R x x).mpr
      ⟨x ≫ δ, by rw [assoc, hδ₁, comp_id], by rw [assoc, hδ₂, comp_id]⟩,
      (isSymmRel_iff_relates R).mpr fun {W x y} hxy ↦ ?_, fun {W x y z} hxy hyz ↦ ?_⟩
    · obtain ⟨u, hu₁, hu₂⟩ := (relates_iff_exists R x y).mp hxy
      exact (relates_iff_exists R y x).mpr
        ⟨u ≫ σ, by rw [assoc, hσ₁, hu₂], by rw [assoc, hσ₂, hu₁]⟩
    · obtain ⟨a, ha₁, ha₂⟩ := (relates_iff_exists R x y).mp hxy
      obtain ⟨b, hb₁, hb₂⟩ := (relates_iff_exists R y z).mp hyz
      obtain ⟨c, hc₁, hc₂⟩ := htrans a b (ha₂.trans hb₁.symm)
      exact (relates_iff_exists R x z).mpr ⟨c, hc₁.trans ha₁, hc₂.trans hb₂⟩

/-- The projection pair `(R.rel.arrow ≫ prod.fst, R.rel.arrow ≫ prod.snd)` of any `R : EqRel A` is
a parallel-pair internal equivalence relation. -/
lemma EqRel.isInternalEqRel {A : C} [HasBinaryProduct A A] [HasPullbacks C] (R : EqRel A) :
    IsInternalEqRel (R.rel.arrow ≫ Limits.prod.fst) (R.rel.arrow ≫ Limits.prod.snd) :=
  (isEquivRel_iff_isInternalEqRel R.rel).mp R.isEquiv

private lemma relates_mk_prod_lift_iff {R₀ A S : C} [HasBinaryProduct A A]
    {r₁ r₂ : R₀ ⟶ A} [Mono (Limits.prod.lift r₁ r₂)] (x y : S ⟶ A) :
    Relates (Subobject.mk (Limits.prod.lift r₁ r₂)) x y ↔
      ∃ u : S ⟶ R₀, u ≫ r₁ = x ∧ u ≫ r₂ = y := by
  rw [relates_iff, subobject_mk_factors_iff_exists]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨u,
    by simpa only [assoc, Limits.prod.lift_fst] using hu =≫ Limits.prod.fst,
    by simpa only [assoc, Limits.prod.lift_snd] using hu =≫ Limits.prod.snd⟩,
    fun ⟨u, hu₁, hu₂⟩ ↦ ⟨u, Limits.prod.hom_ext
      (by rw [assoc, Limits.prod.lift_fst, hu₁, Limits.prod.lift_fst])
      (by rw [assoc, Limits.prod.lift_snd, hu₂, Limits.prod.lift_snd])⟩⟩

/-- For any parallel-pair internal equivalence relation `r₁, r₂ : R₀ ⟶ A`, the subobject
`Subobject.mk (prod.lift r₁ r₂)` in `Subobject (A ⨯ A)` satisfies `IsEquivRel`. -/
lemma IsInternalEqRel.isEquivRel_mk {R₀ A : C} [HasBinaryProduct A A] [HasPullbacks C]
    {r₁ r₂ : R₀ ⟶ A} (h : IsInternalEqRel r₁ r₂) :
    IsEquivRel (@Subobject.mk _ _ _ _ (Limits.prod.lift r₁ r₂) h.mono_prod_lift) := by
  have : Mono (Limits.prod.lift r₁ r₂) := h.mono_prod_lift
  obtain ⟨δ, hδ₁, hδ₂⟩ := h.refl; obtain ⟨σ, hσ₁, hσ₂⟩ := h.symm
  refine ⟨fun W x ↦ (relates_mk_prod_lift_iff x x).mpr
    ⟨x ≫ δ, by rw [assoc, hδ₁, comp_id], by rw [assoc, hδ₂, comp_id]⟩,
    (isSymmRel_iff_relates _).mpr fun {W x y} hxy ↦ ?_, fun {W x y z} hxy hyz ↦ ?_⟩
  · obtain ⟨u, hu₁, hu₂⟩ := (relates_mk_prod_lift_iff x y).mp hxy
    exact (relates_mk_prod_lift_iff y x).mpr
      ⟨u ≫ σ, by rw [assoc, hσ₁, hu₂], by rw [assoc, hσ₂, hu₁]⟩
  · obtain ⟨a, ha₁, ha₂⟩ := (relates_mk_prod_lift_iff x y).mp hxy
    obtain ⟨b, hb₁, hb₂⟩ := (relates_mk_prod_lift_iff y z).mp hyz
    obtain ⟨c, hc₁, hc₂⟩ := h.trans a b (ha₂.trans hb₁.symm)
    exact (relates_mk_prod_lift_iff x z).mpr ⟨c, hc₁.trans ha₁, hc₂.trans hb₂⟩

/-- Construct a bundled internal equivalence relation `EqRel A` from a parallel-pair internal
equivalence relation `r₁, r₂ : R₀ ⟶ A`. -/
noncomputable def eqRelOfIsInternalEqRel {R₀ A : C} [HasBinaryProduct A A] [HasPullbacks C]
    (r₁ r₂ : R₀ ⟶ A) (h : IsInternalEqRel r₁ r₂) : EqRel A :=
  ⟨@Subobject.mk _ _ _ _ (Limits.prod.lift r₁ r₂) h.mono_prod_lift, h.isEquivRel_mk⟩

/-- Definitional unfolding of `CategoryTheory.eqRelOfIsInternalEqRel`. -/
lemma eqRelOfIsInternalEqRel_def {R₀ A : C} [HasBinaryProduct A A] [HasPullbacks C]
    (r₁ r₂ : R₀ ⟶ A) (h : IsInternalEqRel r₁ r₂) :
    eqRelOfIsInternalEqRel r₁ r₂ h =
      ⟨@Subobject.mk _ _ _ _ (Limits.prod.lift r₁ r₂) h.mono_prod_lift, h.isEquivRel_mk⟩ := rfl

/-- Generalized elements `x, y : S ⟶ A` are related by `eqRelOfIsInternalEqRel r₁ r₂ h` if and only
if there exists `u : S ⟶ R₀` with `u ≫ r₁ = x` and `u ≫ r₂ = y`. -/
@[simp, grind =] lemma relates_eqRelOfIsInternalEqRel_iff {R₀ A S : C} [HasBinaryProduct A A]
    [HasPullbacks C] {r₁ r₂ : R₀ ⟶ A} (h : IsInternalEqRel r₁ r₂) (x y : S ⟶ A) :
    Relates (eqRelOfIsInternalEqRel r₁ r₂ h).rel x y ↔ ∃ u : S ⟶ R₀, u ≫ r₁ = x ∧ u ≫ r₂ = y := by
  have : Mono (Limits.prod.lift r₁ r₂) := h.mono_prod_lift
  exact relates_mk_prod_lift_iff x y

/-- Order comparison of `eqRelOfIsInternalEqRel` via relation factorization morphisms. -/
lemma eqRelOfIsInternalEqRel_le_iff {R₁ R₂ A : C} [HasBinaryProduct A A] [HasPullbacks C]
    {r₁₀ r₁₁ : R₁ ⟶ A} (h₁ : IsInternalEqRel r₁₀ r₁₁)
    {r₂₀ r₂₁ : R₂ ⟶ A} (h₂ : IsInternalEqRel r₂₀ r₂₁) :
    eqRelOfIsInternalEqRel r₁₀ r₁₁ h₁ ≤ eqRelOfIsInternalEqRel r₂₀ r₂₁ h₂ ↔
      ∃ u : R₁ ⟶ R₂, u ≫ r₂₀ = r₁₀ ∧ u ≫ r₂₁ = r₁₁ := by
  rw [EqRel.le_def, rel_le_iff_relates]
  refine ⟨fun H ↦ ?_, fun ⟨u, hu₀, hu₁⟩ W x y hxy ↦ ?_⟩
  · exact (relates_eqRelOfIsInternalEqRel_iff h₂ r₁₀ r₁₁).mp (H r₁₀ r₁₁
      ((relates_eqRelOfIsInternalEqRel_iff h₁ r₁₀ r₁₁).mpr ⟨𝟙 R₁, id_comp _, id_comp _⟩))
  · obtain ⟨v, hv₀, hv₁⟩ := (relates_eqRelOfIsInternalEqRel_iff h₁ x y).mp hxy
    exact (relates_eqRelOfIsInternalEqRel_iff h₂ x y).mpr
      ⟨v ≫ u, by rw [assoc, hu₀, hv₀], by rw [assoc, hu₁, hv₁]⟩

/-- If the projection pair `(R.rel.arrow ≫ prod.fst, R.rel.arrow ≫ prod.snd)` of `R : EqRel A` is a
kernel pair of `f : A ⟶ B`, then `R = EqRel.kerPair f`. -/
lemma EqRel.eq_kerPair_of_isKernelPair {A B : C} [HasBinaryProduct A A] [HasPullbacks C]
    [HasEqualizers C] (R : EqRel A) {f : A ⟶ B}
    (hkp : IsKernelPair f (R.rel.arrow ≫ Limits.prod.fst) (R.rel.arrow ≫ Limits.prod.snd)) :
    R = EqRel.kerPair f := by
  ext : 1; rw [EqRel.kerPair_rel, rel_eq_iff_relates]; intro W x y
  rw [relates_iff_exists, relates_kerPairRel_iff]
  refine ⟨fun ⟨u, hu₁, hu₂⟩ ↦ ?_,
    fun hxy ↦ ⟨hkp.lift x y hxy, hkp.lift_fst x y hxy, hkp.lift_snd x y hxy⟩⟩
  calc x ≫ f
    _ = u ≫ (R.rel.arrow ≫ Limits.prod.fst) ≫ f := by rw [← hu₁, assoc]
    _ = u ≫ (R.rel.arrow ≫ Limits.prod.snd) ≫ f := by rw [hkp.w]
    _ = y ≫ f := by rw [← assoc, hu₂]

/-- In a category with finite limits, the projection pair of `R : EqRel A` is an effective
equivalence relation if and only if `R = EqRel.kerPair f` for some morphism `f : A ⟶ B`. -/
theorem isEffectiveEqRel_arrow_iff_exists_kerPair {A : C} [HasFiniteLimits C] (R : EqRel A) :
    IsEffectiveEqRel (R.rel.arrow ≫ Limits.prod.fst) (R.rel.arrow ≫ Limits.prod.snd) ↔
      ∃ (B : C) (f : A ⟶ B), R = EqRel.kerPair f := by
  rw [isEffectiveEqRel_iff]
  refine ⟨fun ⟨B, f, hkp⟩ ↦ ⟨B, f, R.eq_kerPair_of_isKernelPair hkp⟩, ?_⟩
  rintro ⟨B, f, rfl⟩; exact ⟨B, f, isKernelPair_kerPairRel_arrow f⟩

/-- In any Barr-exact category `C`, every bundled internal equivalence relation `R : EqRel A` is the
kernel pair `EqRel.kerPair q` of some regular epimorphism `q : A ⟶ Q`. -/
theorem IsBarrExact.exists_regularEpi_eq_kerPair (hC : IsBarrExact C) {A : C}
    [HasFiniteLimits C] (R : EqRel A) :
    ∃ (Q : C) (q : A ⟶ Q), IsRegularEpi q ∧ R = EqRel.kerPair q := by
  have : Regular C := hC.regular
  obtain ⟨B, f, hkp⟩ := hC.exists_isKernelPair R.isInternalEqRel
  let F := Regular.strongEpiMonoFactorisation f
  have hreg : IsRegularEpi F.e := by dsimp [F]; infer_instance
  exact ⟨F.I, F.e, hreg, (R.eq_kerPair_of_isKernelPair hkp).trans
    ((congrArg EqRel.kerPair F.fac).symm.trans (EqRel.kerPair_comp_mono F.e F.m))⟩

/-- Canonical order embedding `EffEqRel A ↪o EqRel A` sending an effective equivalence relation
`[r₀, r₁]` on `A` to `eqRelOfIsInternalEqRel r₀ r₁`. -/
noncomputable def effEqRelOrderEmbeddingEqRel (A : C) [HasBinaryProduct A A] [HasPullbacks C] :
    EffEqRel A ↪o EqRel A :=
  OrderEmbedding.ofMapLEIff
    (Quotient.lift
      (fun r : EffEqRelRep A ↦
        eqRelOfIsInternalEqRel r.val.fst r.val.snd r.property.isInternalEqRel)
      (fun _ _ ⟨h₁, h₂⟩ ↦ le_antisymm
        ((eqRelOfIsInternalEqRel_le_iff _ _).mpr h₁)
        ((eqRelOfIsInternalEqRel_le_iff _ _).mpr h₂)))
    (fun x y ↦ by
      induction x using EffEqRel.ind with | h r₁₀ r₁₁ hr₁ =>
      induction y using EffEqRel.ind with | h r₂₀ r₂₁ hr₂ =>
      change eqRelOfIsInternalEqRel r₁₀ r₁₁ hr₁.isInternalEqRel ≤
        eqRelOfIsInternalEqRel r₂₀ r₂₁ hr₂.isInternalEqRel ↔
        EffEqRel.mk r₁₀ r₁₁ hr₁ ≤ EffEqRel.mk r₂₀ r₂₁ hr₂
      rw [eqRelOfIsInternalEqRel_le_iff, EffEqRel.mk_le_mk_iff])

/-- Definitional unfolding of `CategoryTheory.effEqRelOrderEmbeddingEqRel` on `x : EffEqRel A`. -/
lemma effEqRelOrderEmbeddingEqRel_def (A : C) [HasBinaryProduct A A] [HasPullbacks C]
    (x : EffEqRel A) :
    effEqRelOrderEmbeddingEqRel A x =
      @Quotient.lift _ _ (AntisymmRel.setoid (EffEqRelRep A) (· ≤ ·))
        (fun r : EffEqRelRep A ↦
          eqRelOfIsInternalEqRel r.val.fst r.val.snd r.property.isInternalEqRel)
        (fun _ _ ⟨h₁, h₂⟩ ↦ le_antisymm
          ((eqRelOfIsInternalEqRel_le_iff _ _).mpr h₁)
          ((eqRelOfIsInternalEqRel_le_iff _ _).mpr h₂)) x := rfl

/-- Evaluating `effEqRelOrderEmbeddingEqRel A` on `EffEqRel.mk r₀ r₂ hr`. -/
@[simp, grind =] lemma effEqRelOrderEmbeddingEqRel_mk {R₀ A : C} [HasBinaryProduct A A]
    [HasPullbacks C] (r₀ r₂ : R₀ ⟶ A) (hr : IsEffectiveEqRel r₀ r₂) :
    effEqRelOrderEmbeddingEqRel A (EffEqRel.mk r₀ r₂ hr) =
      eqRelOfIsInternalEqRel r₀ r₂ hr.isInternalEqRel := rfl

/-- `effEqRelOrderEmbeddingEqRel A` sends `EffEqRel.ofKernelPair f` to `EqRel.kerPair f`. -/
@[simp] lemma effEqRelOrderEmbeddingEqRel_ofKernelPair {A B : C} [HasBinaryProduct A A]
    [HasPullbacks C] [HasEqualizers C] (f : A ⟶ B) [HasPullback f f] :
    effEqRelOrderEmbeddingEqRel A (EffEqRel.ofKernelPair f) = EqRel.kerPair f := by
  ext : 1
  rw [EffEqRel.ofKernelPair_def, effEqRelOrderEmbeddingEqRel_mk, EqRel.kerPair_rel,
    rel_eq_iff_relates]
  intro W x y
  rw [relates_eqRelOfIsInternalEqRel_iff, relates_kerPairRel_iff]
  refine ⟨fun ⟨u, hu₀, hu₁⟩ ↦ ?_, fun hxy ↦ ⟨pullback.lift x y hxy,
    pullback.lift_fst x y hxy, pullback.lift_snd x y hxy⟩⟩
  rw [← hu₀, ← hu₁, assoc, pullback.condition, assoc]

/-- In a Barr-exact category `C`, effective equivalence relations and all internal equivalence
relations on `A` are canonically order isomorphic (`EffEqRel A ≃o EqRel A`). -/
noncomputable def IsBarrExact.effEqRelOrderIsoEqRel (hC : IsBarrExact C) (A : C)
    [HasFiniteLimits C] : EffEqRel A ≃o EqRel A :=
  { Equiv.ofBijective (effEqRelOrderEmbeddingEqRel A) ⟨(effEqRelOrderEmbeddingEqRel A).injective,
      fun R ↦ by
        obtain ⟨Q, q, _, rfl⟩ := hC.exists_regularEpi_eq_kerPair R
        exact ⟨EffEqRel.ofKernelPair q, effEqRelOrderEmbeddingEqRel_ofKernelPair q⟩⟩ with
    map_rel_iff' := (effEqRelOrderEmbeddingEqRel A).map_rel_iff }

/-- In a Barr-exact category `C`, the poset of regular quotients `RegQuot A` is canonically order
isomorphic to the poset of internal equivalence relations `EqRel A`. -/
noncomputable def IsBarrExact.regQuotOrderIsoEqRel (hC : IsBarrExact C) (A : C)
    [HasFiniteLimits C] : RegQuot A ≃o EqRel A := by
  have : Regular C := hC.regular
  exact (regQuotOrderIsoEffEqRel A).trans (hC.effEqRelOrderIsoEqRel A)

end Bridges

section Witnesses

/-- Positive non-vacuity witness: `EqRel (ModuleCat.of ℤ ℤ)` is nontrivial (`⊥ ≠ ⊤`). -/
lemma EqRel.nontrivial_int : Nontrivial (EqRel (ModuleCat.of ℤ ℤ)) := by
  have := EffEqRel.nontrivial_int
  exact ((isBarrExact_of_abelian (ModuleCat.{0} ℤ)).effEqRelOrderIsoEqRel
    (ModuleCat.of ℤ ℤ)).symm.toEquiv.nontrivial

/-- Negative non-tautology witness: the bottom subobject `⊥` of `ℤ ⨯ ℤ` in `ModuleCat ℤ` is not a
reflexive binary relation. -/
lemma not_isReflRel_bot_int :
    ¬ IsReflRel (⊥ : Subobject (ModuleCat.of ℤ ℤ ⨯ ModuleCat.of ℤ ℤ)) := by
  intro h
  have h0 : Limits.diag (ModuleCat.of ℤ ℤ) = 0 :=
    (Subobject.bot_factors_iff_zero _).mp ((relates_iff _ _ _).mp (h (𝟙 (ModuleCat.of ℤ ℤ))))
  exact not_id_eq_zero_int
    (by simpa only [Limits.prod.comp_diag, id_comp, Limits.prod.lift_fst, zero_comp] using
      h0 =≫ Limits.prod.fst)

/-- Negative non-tautology witness: the bottom subobject `⊥` of `ℤ ⨯ ℤ` in `ModuleCat ℤ` is not an
internal equivalence relation. -/
lemma not_isEquivRel_bot_int :
    ¬ IsEquivRel (⊥ : Subobject (ModuleCat.of ℤ ℤ ⨯ ModuleCat.of ℤ ℤ)) :=
  fun h ↦ not_isReflRel_bot_int h.isRefl

end Witnesses

end CategoryTheory
