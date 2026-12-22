module

public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.MorphismProperty.Factorization
public import Mathlib.CategoryTheory.Types.Basic

/-!
# Inclusion Systems and Inclusive Functors on Categories

This module develops inclusion systems (poset-ordered `(surj, inc)`-factorizations) on arbitrary
categories and inclusive functors between them under standard Lean axioms, formulated directly on
`CategoryTheory.MorphismProperty` and `CategoryTheory.MorphismProperty.HasFactorization`. An
inclusion system `(inc, surj)` (`MorphismProperty.IsInclusionFactorization inc surj`) refines a
factorization structure by requiring the class `inc` of abstract inclusions to induce a partial
order on the objects of the ambient category, so that every `(surj, inc)`-factorization
(`CategoryTheory.MorphismProperty.MapFactorizationData`) is strictly unique up to equality of
intermediate image objects.

## Main declarations

* `CategoryTheory.MorphismProperty.IsInclusionFactorization`: `Prop`-valued typeclass on a pair
  `(inc, surj)` of morphism properties extending `HasFactorization surj inc` with multiplicativity
  of `inc` and `surj`, hom-thinness and object antisymmetry of `inc`, and strict uniqueness of
  `(surj, inc)`-factorizations.
* `CategoryTheory.MorphismProperty.IncLE`, `CategoryTheory.MorphismProperty.incPartialOrder`,
  `CategoryTheory.MorphismProperty.incHom`: the induced inclusion partial order on objects and
  unique canonical inclusion morphisms.
* `CategoryTheory.MorphismProperty.incFactorization`,
  `CategoryTheory.MorphismProperty.incImage`,
  `CategoryTheory.MorphismProperty.epiFactor`,
  `CategoryTheory.MorphismProperty.incFactor`,
  `CategoryTheory.MorphismProperty.mapFactorizationData_subsingleton`: chosen `(surj, inc)`
  factorization projections and strict uniqueness
  (`Subsingleton (MapFactorizationData surj inc f)`).
* `CategoryTheory.MorphismProperty.IsInclusionFactorization.mono_of_inc`,
  `CategoryTheory.MorphismProperty.IsInclusionFactorization.inc_of_comp_inc`,
  `CategoryTheory.MorphismProperty.IsInclusionFactorization.eq_of_inc_of_surj`,
  `CategoryTheory.MorphismProperty.IsInclusionFactorization.diagonal_fill`: monicity and
  right-factor cancellation of abstract inclusions, equality intersection `inc ⊓ surj`, and unique
  diagonal lifting.
* `CategoryTheory.MorphismProperty.IsInclusiveFunctor`: functors mapping abstract inclusions to
  abstract inclusions, closed under identities and composition.
* `CategoryTheory.MorphismProperty.trivialInc` and
  `CategoryTheory.MorphismProperty.instIsInclusionFactorizationTrivialIncTop`: the canonical
  trivial inclusion system `(trivialInc C, ⊤)` on any category `C`.

## References

* Răzvan Diaconescu, *Generic partiality for $\frac{3}{2}$-institutions*, arXiv:1711.04666
  (2017) (source licensed under CC BY 4.0).
-/

namespace CategoryTheory.MorphismProperty

@[expose] public section

universe u v u₁ v₁ u₂ v₂ u₃ v₃

section DefinitionAndBasic

variable {C : Type u} [Category.{v} C]

/-- An inclusion system `(inc, surj)` on a category `C` consists of two multiplicative morphism
properties `inc` (abstract inclusions) and `surj` (abstract surjections) such that `inc` induces a
partial order on the objects of `C`, every morphism admits a `(surj, inc)`-factorization
(`HasFactorization surj inc`), and `(surj, inc)`-factorizations are strictly unique up to equality
of intermediate image objects. -/
class IsInclusionFactorization (inc surj : MorphismProperty C) : Prop
    extends HasFactorization surj inc where
  /-- Abstract inclusions contain identities and are closed under composition. -/
  inc_mul : inc.IsMultiplicative
  /-- Abstract surjections contain identities and are closed under composition. -/
  surj_mul : surj.IsMultiplicative
  /-- There is at most one abstract inclusion between any two objects. -/
  inc_subsingleton : ∀ {X Y : C} {f g : X ⟶ Y}, inc f → inc g → f = g
  /-- Antisymmetry of the inclusion relation on objects. -/
  inc_antisymm : ∀ {X Y : C} {f : X ⟶ Y} {g : Y ⟶ X}, inc f → inc g → X = Y
  /-- `(surj, inc)`-factorizations are strictly unique up to equality of intermediate objects. -/
  factor_unique :
    ∀ {X Y Z₁ Z₂ : C} {e₁ : X ⟶ Z₁} {i₁ : Z₁ ⟶ Y} {e₂ : X ⟶ Z₂} {i₂ : Z₂ ⟶ Y},
      surj e₁ → inc i₁ → surj e₂ → inc i₂ → e₁ ≫ i₁ = e₂ ≫ i₂ →
      ∃ h : Z₁ = Z₂, e₁ ≫ eqToHom h = e₂

namespace IsInclusionFactorization

/-- Every identity morphism belongs to `inc` in an inclusion system `(inc, surj)`. -/
theorem inc_id (inc surj : MorphismProperty C) [IsInclusionFactorization inc surj] (X : C) :
    inc (𝟙 X) :=
  (IsInclusionFactorization.inc_mul (inc := inc) (surj := surj)).id_mem X

/-- Abstract inclusions are closed under composition in an inclusion system `(inc, surj)`. -/
theorem inc_comp {inc surj : MorphismProperty C} [IsInclusionFactorization inc surj]
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : inc f) (hg : inc g) :
    inc (f ≫ g) :=
  (IsInclusionFactorization.inc_mul (inc := inc) (surj := surj)).comp_mem f g hf hg

/-- Every identity morphism belongs to `surj` in an inclusion system `(inc, surj)`. -/
theorem surj_id (inc surj : MorphismProperty C) [IsInclusionFactorization inc surj] (X : C) :
    surj (𝟙 X) :=
  (IsInclusionFactorization.surj_mul (inc := inc) (surj := surj)).id_mem X

/-- Abstract surjections are closed under composition in an inclusion system `(inc, surj)`. -/
theorem surj_comp {inc surj : MorphismProperty C} [IsInclusionFactorization inc surj]
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : surj f) (hg : surj g) :
    surj (f ≫ g) :=
  (IsInclusionFactorization.surj_mul (inc := inc) (surj := surj)).comp_mem f g hf hg

/-- Every `eqToHom` morphism belongs to `inc` in an inclusion system `(inc, surj)`. -/
theorem inc_eqToHom (inc surj : MorphismProperty C) [IsInclusionFactorization inc surj]
    {X Y : C} (h : X = Y) : inc (eqToHom h) := by
  subst h
  simpa using inc_id inc surj X

/-- Every `eqToHom` morphism belongs to `surj` in an inclusion system `(inc, surj)`. -/
theorem surj_eqToHom (inc surj : MorphismProperty C) [IsInclusionFactorization inc surj]
    {X Y : C} (h : X = Y) : surj (eqToHom h) := by
  subst h
  simpa using surj_id inc surj X

end IsInclusionFactorization

/-- The inclusion relation `X ⊆ Y` on objects induced by a morphism property `inc`: there exists a
morphism `f : X ⟶ Y` belonging to `inc`. -/
def IncLE (inc : MorphismProperty C) (X Y : C) : Prop :=
  ∃ f : X ⟶ Y, inc f

/-- Reflexivity of `IncLE inc` for an inclusion system `(inc, surj)`. -/
theorem incLE_refl (inc surj : MorphismProperty C) [IsInclusionFactorization inc surj] (X : C) :
    IncLE inc X X :=
  ⟨𝟙 X, IsInclusionFactorization.inc_id inc surj X⟩

/-- Transitivity of `IncLE inc` for an inclusion system `(inc, surj)`. -/
theorem incLE_trans {inc surj : MorphismProperty C} [IsInclusionFactorization inc surj]
    {X Y Z : C} (h₁ : IncLE inc X Y) (h₂ : IncLE inc Y Z) : IncLE inc X Z :=
  let ⟨f, hf⟩ := h₁
  let ⟨g, hg⟩ := h₂
  ⟨f ≫ g, IsInclusionFactorization.inc_comp (surj := surj) hf hg⟩

/-- Antisymmetry of `IncLE inc` for an inclusion system `(inc, surj)`. -/
theorem incLE_antisymm {inc surj : MorphismProperty C} [IsInclusionFactorization inc surj]
    {X Y : C} (h₁ : IncLE inc X Y) (h₂ : IncLE inc Y X) : X = Y :=
  let ⟨_, hf⟩ := h₁
  let ⟨_, hg⟩ := h₂
  IsInclusionFactorization.inc_antisymm (inc := inc) (surj := surj) hf hg

/-- The partial order on the objects of `C` induced by the abstract inclusions of `(inc, surj)`. -/
@[instance_reducible]
def incPartialOrder (inc surj : MorphismProperty C) [IsInclusionFactorization inc surj] :
    PartialOrder C where
  le := IncLE inc
  le_refl := incLE_refl inc surj
  le_trans _ _ _ := incLE_trans (surj := surj)
  le_antisymm _ _ := incLE_antisymm (surj := surj)

/-- The unique canonical inclusion morphism associated to a proof `h : IncLE inc X Y`. -/
noncomputable def incHom {inc : MorphismProperty C} {X Y : C} (h : IncLE inc X Y) : X ⟶ Y :=
  Classical.choose h

/-- The canonical inclusion `incHom h` belongs to `inc`. -/
theorem incHom_mem {inc : MorphismProperty C} {X Y : C} (h : IncLE inc X Y) :
    inc (incHom h) :=
  Classical.choose_spec h

/-- Any morphism `f : X ⟶ Y` in `inc` equals the canonical inclusion `incHom h`. -/
theorem incHom_eq {inc surj : MorphismProperty C} [IsInclusionFactorization inc surj]
    {X Y : C} {f : X ⟶ Y} (hf : inc f) (h : IncLE inc X Y := ⟨f, hf⟩) :
    incHom h = f :=
  IsInclusionFactorization.inc_subsingleton (inc := inc) (surj := surj) (incHom_mem h) hf

/-- The canonical self-inclusion on an object is the identity morphism. -/
theorem incHom_refl (inc surj : MorphismProperty C) [IsInclusionFactorization inc surj]
    {X : C} (h : IncLE inc X X) : incHom h = 𝟙 X :=
  incHom_eq (surj := surj) (IsInclusionFactorization.inc_id inc surj X) h

/-- Composition of canonical inclusions equals the canonical inclusion for the composite
relation. -/
theorem incHom_comp {inc surj : MorphismProperty C} [IsInclusionFactorization inc surj]
    {X Y Z : C} (h₁ : IncLE inc X Y) (h₂ : IncLE inc Y Z) :
    incHom h₁ ≫ incHom h₂ = incHom (incLE_trans (surj := surj) h₁ h₂) :=
  IsInclusionFactorization.inc_subsingleton (inc := inc) (surj := surj)
    (IsInclusionFactorization.inc_comp (surj := surj) (incHom_mem h₁) (incHom_mem h₂))
    (incHom_mem _)

/-- The canonical inclusion between equal objects is `eqToHom`. -/
theorem incHom_eqToHom (inc surj : MorphismProperty C) [IsInclusionFactorization inc surj]
    {X Y : C} (h : X = Y) (hle : IncLE inc X Y) :
    incHom hle = eqToHom h :=
  incHom_eq (surj := surj) (IsInclusionFactorization.inc_eqToHom inc surj h) hle

/-- The canonical `(surj, inc)`-factorization of `f : X ⟶ Y` from `HasFactorization surj inc`. -/
noncomputable def incFactorization (inc surj : MorphismProperty C)
    [IsInclusionFactorization inc surj] {X Y : C} (f : X ⟶ Y) :
    MapFactorizationData surj inc f :=
  factorizationData surj inc f

/-- The image object of `f : X ⟶ Y` under the inclusion system `(inc, surj)`. -/
noncomputable def incImage (inc surj : MorphismProperty C) [IsInclusionFactorization inc surj]
    {X Y : C} (f : X ⟶ Y) : C :=
  (incFactorization inc surj f).Z

/-- The abstract surjection factor of `f : X ⟶ Y` under `(inc, surj)`. -/
noncomputable def epiFactor (inc surj : MorphismProperty C) [IsInclusionFactorization inc surj]
    {X Y : C} (f : X ⟶ Y) : X ⟶ incImage inc surj f :=
  (incFactorization inc surj f).i

/-- The abstract inclusion factor of `f : X ⟶ Y` under `(inc, surj)`. -/
noncomputable def incFactor (inc surj : MorphismProperty C) [IsInclusionFactorization inc surj]
    {X Y : C} (f : X ⟶ Y) : incImage inc surj f ⟶ Y :=
  (incFactorization inc surj f).p

/-- The abstract surjection factor of `f` belongs to `surj`. -/
theorem epiFactor_mem (inc surj : MorphismProperty C) [IsInclusionFactorization inc surj]
    {X Y : C} (f : X ⟶ Y) : surj (epiFactor inc surj f) :=
  (incFactorization inc surj f).hi

/-- The abstract inclusion factor of `f` belongs to `inc`. -/
theorem incFactor_mem (inc surj : MorphismProperty C) [IsInclusionFactorization inc surj]
    {X Y : C} (f : X ⟶ Y) : inc (incFactor inc surj f) :=
  (incFactorization inc surj f).hp

/-- The surjection and inclusion factors of `f` compose to `f`. -/
@[reassoc (attr := simp)]
theorem epiFactor_comp_incFactor (inc surj : MorphismProperty C)
    [IsInclusionFactorization inc surj] {X Y : C} (f : X ⟶ Y) :
    epiFactor inc surj f ≫ incFactor inc surj f = f :=
  (incFactorization inc surj f).fac

/-- Strict uniqueness of `(surj, inc)`-factorizations: any two `MapFactorizationData surj inc f`
structures for the same morphism `f` are equal. -/
theorem mapFactorizationData_subsingleton (inc surj : MorphismProperty C)
    [IsInclusionFactorization inc surj] {X Y : C} (f : X ⟶ Y) :
    Subsingleton (MapFactorizationData surj inc f) := by
  refine ⟨fun F₁ F₂ ↦ ?_⟩
  obtain ⟨Z₁, e₁, i₁, hfac₁, he₁, hi₁⟩ := F₁
  obtain ⟨Z₂, e₂, i₂, hfac₂, he₂, hi₂⟩ := F₂
  obtain ⟨hZ, he⟩ :=
    IsInclusionFactorization.factor_unique he₁ hi₁ he₂ hi₂ (hfac₁.trans hfac₂.symm)
  subst hZ
  simp only [eqToHom_refl, Category.comp_id] at he
  subst he
  have hi : i₁ = i₂ :=
    IsInclusionFactorization.inc_subsingleton (inc := inc) (surj := surj) hi₁ hi₂
  subst hi
  rfl

namespace IsInclusionFactorization

/-- Every abstract inclusion in an inclusion system `(inc, surj)` is a monomorphism. -/
theorem mono_of_inc (inc surj : MorphismProperty C) [IsInclusionFactorization inc surj]
    {X Y : C} {f : X ⟶ Y} (hf : inc f) : Mono f where
  right_cancellation {Z} g₁ g₂ h := by
    have hcomp :
        epiFactor inc surj g₁ ≫ (incFactor inc surj g₁ ≫ f) =
          epiFactor inc surj g₂ ≫ (incFactor inc surj g₂ ≫ f) := by
      simp only [← Category.assoc, epiFactor_comp_incFactor, h]
    obtain ⟨hZ, he⟩ := IsInclusionFactorization.factor_unique
      (epiFactor_mem inc surj g₁) (inc_comp (surj := surj) (incFactor_mem inc surj g₁) hf)
      (epiFactor_mem inc surj g₂) (inc_comp (surj := surj) (incFactor_mem inc surj g₂) hf) hcomp
    have hgi : incFactor inc surj g₁ = eqToHom hZ ≫ incFactor inc surj g₂ :=
      IsInclusionFactorization.inc_subsingleton (inc := inc) (surj := surj)
        (incFactor_mem inc surj g₁)
        (inc_comp (surj := surj) (inc_eqToHom inc surj hZ) (incFactor_mem inc surj g₂))
    calc
      g₁ = epiFactor inc surj g₁ ≫ incFactor inc surj g₁ :=
        (epiFactor_comp_incFactor inc surj g₁).symm
      _ = epiFactor inc surj g₁ ≫ eqToHom hZ ≫ incFactor inc surj g₂ := by rw [hgi]
      _ = (epiFactor inc surj g₁ ≫ eqToHom hZ) ≫ incFactor inc surj g₂ := by rw [Category.assoc]
      _ = epiFactor inc surj g₂ ≫ incFactor inc surj g₂ := by rw [he]
      _ = g₂ := epiFactor_comp_incFactor inc surj g₂

/-- Right-factor cancellation of abstract inclusions: if `i` and `u ≫ i` belong to `inc`, then `u`
also belongs to `inc`. -/
theorem inc_of_comp_inc (inc surj : MorphismProperty C) [IsInclusionFactorization inc surj]
    {X Y Z : C} {u : X ⟶ Y} {i : Y ⟶ Z} (hi : inc i) (hui : inc (u ≫ i)) : inc u := by
  have hcomp :
      epiFactor inc surj u ≫ (incFactor inc surj u ≫ i) = 𝟙 X ≫ (u ≫ i) := by
    simp only [← Category.assoc, epiFactor_comp_incFactor, Category.id_comp]
  obtain ⟨hZ, he⟩ := IsInclusionFactorization.factor_unique
    (epiFactor_mem inc surj u) (inc_comp (surj := surj) (incFactor_mem inc surj u) hi)
    (surj_id inc surj X) hui hcomp
  have he' : epiFactor inc surj u = eqToHom hZ.symm := by
    calc
      epiFactor inc surj u = (epiFactor inc surj u ≫ eqToHom hZ) ≫ eqToHom hZ.symm := by simp
      _ = 𝟙 X ≫ eqToHom hZ.symm := by rw [he]
      _ = eqToHom hZ.symm := Category.id_comp _
  have hu : u = eqToHom hZ.symm ≫ incFactor inc surj u := by
    calc
      u = epiFactor inc surj u ≫ incFactor inc surj u :=
        (epiFactor_comp_incFactor inc surj u).symm
      _ = eqToHom hZ.symm ≫ incFactor inc surj u := by rw [he']
  exact hu ▸ inc_comp (surj := surj) (inc_eqToHom inc surj hZ.symm) (incFactor_mem inc surj u)

/-- A morphism belonging to both `inc` and `surj` in an inclusion system is an equality morphism
`eqToHom`. -/
theorem eq_of_inc_of_surj (inc surj : MorphismProperty C) [IsInclusionFactorization inc surj]
    {X Y : C} {f : X ⟶ Y} (hi : inc f) (he : surj f) :
    ∃ h : X = Y, f = eqToHom h := by
  have hcomp : 𝟙 X ≫ f = f ≫ 𝟙 Y := by simp
  obtain ⟨h, hf⟩ := IsInclusionFactorization.factor_unique
    (surj_id inc surj X) hi he (inc_id inc surj Y) hcomp
  exact ⟨h, by simpa using hf.symm⟩

/-- Unique diagonal lifting for an inclusion system `(inc, surj)`: every commuting square with an
abstract surjection on the left and an abstract inclusion on the right admits a unique diagonal
filler. -/
theorem diagonal_fill (inc surj : MorphismProperty C) [IsInclusionFactorization inc surj]
    {A B X Y : C} {e : A ⟶ B} {i : X ⟶ Y} {g : B ⟶ Y} {h : A ⟶ X}
    (he : surj e) (hi : inc i) (w : e ≫ g = h ≫ i) :
    ∃! d : B ⟶ X, e ≫ d = h ∧ d ≫ i = g := by
  have : Mono i := mono_of_inc inc surj hi
  have hcomp :
      (e ≫ epiFactor inc surj g) ≫ incFactor inc surj g =
        epiFactor inc surj h ≫ (incFactor inc surj h ≫ i) := by
    simp only [Category.assoc, epiFactor_comp_incFactor, epiFactor_comp_incFactor_assoc, w]
  obtain ⟨hZ, heq⟩ := IsInclusionFactorization.factor_unique
    (surj_comp (inc := inc) he (epiFactor_mem inc surj g)) (incFactor_mem inc surj g)
    (epiFactor_mem inc surj h) (inc_comp (surj := surj) (incFactor_mem inc surj h) hi) hcomp
  have hi' : eqToHom hZ ≫ incFactor inc surj h ≫ i = incFactor inc surj g :=
    IsInclusionFactorization.inc_subsingleton (inc := inc) (surj := surj)
      (inc_comp (surj := surj) (inc_eqToHom inc surj hZ)
        (inc_comp (surj := surj) (incFactor_mem inc surj h) hi))
      (incFactor_mem inc surj g)
  refine ⟨epiFactor inc surj g ≫ eqToHom hZ ≫ incFactor inc surj h, ⟨?_, ?_⟩, ?_⟩
  · calc
      e ≫ epiFactor inc surj g ≫ eqToHom hZ ≫ incFactor inc surj h
          = ((e ≫ epiFactor inc surj g) ≫ eqToHom hZ) ≫ incFactor inc surj h := by
            simp only [Category.assoc]
      _ = epiFactor inc surj h ≫ incFactor inc surj h := by rw [heq]
      _ = h := epiFactor_comp_incFactor inc surj h
  · calc
      (epiFactor inc surj g ≫ eqToHom hZ ≫ incFactor inc surj h) ≫ i
          = epiFactor inc surj g ≫ (eqToHom hZ ≫ incFactor inc surj h ≫ i) := by
            simp only [Category.assoc]
      _ = epiFactor inc surj g ≫ incFactor inc surj g := by rw [hi']
      _ = g := epiFactor_comp_incFactor inc surj g
  · intro d ⟨_, hdi⟩
    apply (cancel_mono i).mp
    calc
      d ≫ i = g := hdi
      _ = epiFactor inc surj g ≫ incFactor inc surj g := (epiFactor_comp_incFactor inc surj g).symm
      _ = epiFactor inc surj g ≫ (eqToHom hZ ≫ incFactor inc surj h ≫ i) := by rw [hi']
      _ = (epiFactor inc surj g ≫ eqToHom hZ ≫ incFactor inc surj h) ≫ i := by
            simp only [Category.assoc]

end IsInclusionFactorization

end DefinitionAndBasic

section InclusiveFunctor

/-- A functor `F : C ⥤ D` is inclusive with respect to abstract-inclusion classes `inc₁` on `C`
and `inc₂` on `D` if it maps every morphism in `inc₁` to a morphism in `inc₂`. -/
def IsInclusiveFunctor {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (inc₁ : MorphismProperty C) (inc₂ : MorphismProperty D) (F : C ⥤ D) : Prop :=
  ∀ ⦃X Y : C⦄ (f : X ⟶ Y), inc₁ f → inc₂ (F.map f)

/-- The identity functor is inclusive for any abstract-inclusion class `inc`. -/
theorem isInclusiveFunctor_id {C : Type u} [Category.{v} C] (inc : MorphismProperty C) :
    IsInclusiveFunctor inc inc (𝟭 C) :=
  fun _ _ _ hf ↦ hf

/-- The composition of two inclusive functors is inclusive. -/
theorem isInclusiveFunctor_comp {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {E : Type u₃} [Category.{v₃} E]
    {inc₁ : MorphismProperty C} {inc₂ : MorphismProperty D} {inc₃ : MorphismProperty E}
    {F : C ⥤ D} {G : D ⥤ E}
    (hF : IsInclusiveFunctor inc₁ inc₂ F) (hG : IsInclusiveFunctor inc₂ inc₃ G) :
    IsInclusiveFunctor inc₁ inc₃ (F ⋙ G) :=
  fun _ _ _ hf ↦ hG _ (hF _ hf)

/-- An inclusive functor preserves the induced inclusion relation `IncLE`. -/
theorem IsInclusiveFunctor.map_incLE {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D]
    {inc₁ : MorphismProperty C} {inc₂ : MorphismProperty D} {F : C ⥤ D}
    (hF : IsInclusiveFunctor inc₁ inc₂ F) {X Y : C} (h : IncLE inc₁ X Y) :
    IncLE inc₂ (F.obj X) (F.obj Y) :=
  let ⟨f, hf⟩ := h
  ⟨F.map f, hF f hf⟩

/-- An inclusive functor into an inclusion system maps canonical inclusions to canonical
inclusions. -/
theorem IsInclusiveFunctor.map_incHom {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D]
    {inc₁ : MorphismProperty C} {inc₂ surj₂ : MorphismProperty D}
    [IsInclusionFactorization inc₂ surj₂] {F : C ⥤ D}
    (hF : IsInclusiveFunctor inc₁ inc₂ F) {X Y : C} (h : IncLE inc₁ X Y) :
    F.map (incHom h) = incHom (hF.map_incLE h) :=
  IsInclusionFactorization.inc_subsingleton (inc := inc₂) (surj := surj₂)
    (hF _ (incHom_mem h)) (incHom_mem _)

end InclusiveFunctor

section Trivial

/-- The morphism property of equality morphisms (`eqToHom`) on a category `C`. -/
def trivialInc (C : Type u) [Category.{v} C] : MorphismProperty C :=
  fun X Y f ↦ ∃ h : X = Y, f = eqToHom h

/-- Characterization of `trivialInc C`. -/
@[simp]
theorem trivialInc_iff {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) :
    trivialInc C f ↔ ∃ h : X = Y, f = eqToHom h :=
  Iff.rfl

/-- Every morphism factors as itself (`∈ ⊤`) followed by the identity (`∈ trivialInc C`). -/
instance instHasFactorizationTopTrivialInc (C : Type u) [Category.{v} C] :
    HasFactorization (⊤ : MorphismProperty C) (trivialInc C) where
  nonempty_mapFactorizationData f := ⟨⟨_, f, 𝟙 _, Category.comp_id f, trivial, ⟨rfl, rfl⟩⟩⟩

/-- The canonical trivial inclusion system `(trivialInc C, ⊤)` on any category `C`. -/
instance instIsInclusionFactorizationTrivialIncTop (C : Type u) [Category.{v} C] :
    IsInclusionFactorization (trivialInc C) (⊤ : MorphismProperty C) where
  inc_mul :=
    { id_mem := fun _ ↦ ⟨rfl, rfl⟩
      comp_mem := by
        rintro X Y Z _ _ ⟨h₁, rfl⟩ ⟨h₂, rfl⟩
        subst h₁
        subst h₂
        exact ⟨rfl, by simp⟩ }
  surj_mul := inferInstance
  inc_subsingleton := by
    rintro X Y _ _ ⟨h₁, rfl⟩ ⟨h₂, rfl⟩
    rfl
  inc_antisymm := by
    rintro X Y _ _ ⟨h₁, _⟩ _
    exact h₁
  factor_unique := by
    rintro X Y Z₁ Z₂ e₁ _ e₂ _ _ ⟨h₁, rfl⟩ _ ⟨h₂, rfl⟩ w
    subst h₁
    subst h₂
    simp only [eqToHom_refl, Category.comp_id] at w
    exact ⟨rfl, by simpa using w⟩

/-- Non-vacuity witness: in `Type u` equipped with the trivial inclusion system, the constant map
`Bool → Bool` sending both elements to `true` is an abstract surjection (`∈ ⊤`) that is not an
abstract inclusion (`∉ trivialInc (Type u)` — indeed not even injective). -/
theorem exists_nontrivial_trivialInc_surj :
    ∃ (X Y : Type u) (f : X ⟶ Y),
      (⊤ : MorphismProperty (Type u)) f ∧ ¬ trivialInc (Type u) f := by
  refine ⟨ULift.{u} Bool, ULift.{u} Bool, TypeCat.ofHom (fun _ ↦ ULift.up true), trivial, ?_⟩
  rintro ⟨hXY, hf⟩
  cases hXY
  have hfalse : (TypeCat.ofHom (fun _ : ULift.{u} Bool ↦ ULift.up true)) (ULift.up false) =
      (𝟙 (ULift.{u} Bool) : ULift.{u} Bool ⟶ ULift.{u} Bool) (ULift.up false) :=
    congrArg (fun k : ULift.{u} Bool ⟶ ULift.{u} Bool ↦ k (ULift.up false)) hf
  cases ULift.up.inj hfalse

end Trivial

end

end CategoryTheory.MorphismProperty
