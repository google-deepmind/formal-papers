module

public import Mathlib.CategoryTheory.Sites.CoverPreserving

/-!
# Covering-Flat Functors and Morphisms of Sites: Core Theory

This module develops Karoubi--Grothendieck covering-flat functors and morphisms of sites directly
on Mathlib's `Sieve`, `GrothendieckTopology`, `StructuredArrow`, `RepresentablyFlat`,
`CoverPreserving`, `CompatiblePreserving`, and `Functor.IsContinuous` infrastructure, using only
standard Lean axioms.

A functor `G : C ⥤ D` between sites `(C, J)` and `(D, K)` induces a geometric morphism of sheaf
topoi `Sh(D, K) ⟶ Sh(C, J)` whose direct image is restriction along `G` precisely when `G` is
`(J, K)`-continuous and its left adjoint preserves finite limits. When `C` lacks finite limits,
global representable flatness (cofilteredness of every comma category `StructuredArrow X G`) is
strictly stronger than left exactness; the sharp site-theoretic condition is `K`-covering-flatness,
demanding that the three cofilteredness axioms on `StructuredArrow X G` hold `K`-locally in `X`.

## Main definitions

* `CategoryTheory.Functor.nonemptyStructuredSieve`,
  `CategoryTheory.Functor.coneObjsStructuredSieve`,
  `CategoryTheory.Functor.coneMapsStructuredSieve`,
  `CategoryTheory.Functor.coneStructuredSieve`: the four local cofiltering sieves on `X : D`
  associated to a functor `G : C ⥤ D` (nonemptiness, common refinements, equalizing refinements,
  and local cones over an arbitrary diagram `D₀ : I ⥤ StructuredArrow X G`).
* `CategoryTheory.Cone.structuredArrowMapComp`, `CategoryTheory.Cone.structuredArrowMapCompInv`:
  canonical base-change cone reindexing between `(D₀ ⋙ StructuredArrow.map f) ⋙
  StructuredArrow.map p` and `D₀ ⋙ StructuredArrow.map (p ≫ f)`.
* `CategoryTheory.Functor.IsCoveringFlat`: typeclass stating that `G : C ⥤ D` is covering-flat
  for a Grothendieck topology `K` on `D`.
* `CategoryTheory.Functor.IsSiteMorphism`: typeclass extending `G.IsContinuous J K` and
  `G.IsCoveringFlat K` for morphisms of sites `(D, K) → (C, J)`.

## Main results

* `CategoryTheory.Functor.coneStructuredSieve_mem`,
  `CategoryTheory.Functor.isCoveringFlat_iff_forall_finCategory_coneStructuredSieve_mem_of_size`,
  `CategoryTheory.Functor.isCoveringFlat_iff_forall_finCategory_coneStructuredSieve_mem`:
  equivalence between `G.IsCoveringFlat K` and `K`-local existence of cones over every finite
  diagram `D₀ : I ⥤ StructuredArrow X G`.
* `CategoryTheory.Functor.IsCoveringFlat.of_representablyFlat`,
  `CategoryTheory.Functor.isCoveringFlat_trivial_iff_representablyFlat`,
  `CategoryTheory.Functor.isCoveringFlat_bot_iff_representablyFlat`,
  `CategoryTheory.Functor.isCoveringFlat_discrete`, `CategoryTheory.Functor.isCoveringFlat_top`,
  `CategoryTheory.Functor.isCoveringFlat_id`, `CategoryTheory.Functor.IsCoveringFlat.mono`,
  `CategoryTheory.Functor.IsCoveringFlat.of_iso`,
  `CategoryTheory.Functor.IsCoveringFlat.iff_of_iso`,
  `CategoryTheory.Functor.IsCoveringFlat.comp`: relation to representable flatness, extreme
  topologies, monotonicity in `K`, invariance under natural isomorphism, and closure under
  cover-preserving composition.
* `CategoryTheory.Functor.compatiblePreserving_of_isCoveringFlat`,
  `CategoryTheory.Functor.isContinuous_of_coverPreserving_of_isCoveringFlat`,
  `CategoryTheory.Functor.isContinuous_iff_coverPreserving_of_isCoveringFlat`: every
  `K`-covering-flat functor satisfies `CompatiblePreserving K G`, reducing `(J, K)`-continuity to
  `CoverPreserving J K G`.
* `CategoryTheory.Functor.isSiteMorphism_iff_coverPreserving_and_isCoveringFlat`,
  `CategoryTheory.Functor.IsSiteMorphism.comp`, `CategoryTheory.Functor.IsSiteMorphism.iff_of_iso`,
  `CategoryTheory.Functor.isSiteMorphism_trivial_iff`: characterization and permanence properties of
  morphisms of sites.

## Notation

This module introduces no custom notation and uses Mathlib's standard category-theory and site
notation (`C ⥤ D`, `F ⋙ G`, `𝟭 D`, `S.pullback p`, `⊤`, `⊥`). Following algebraic geometry
conventions, a functor `G : C ⥤ D` satisfying `G.IsSiteMorphism J K` corresponds to a morphism of
sites `(D, K) → (C, J)` (in the direction opposite to `G`).

## Implementation notes

* All declarations are universe-polymorphic across `C : Type u₁`, `D : Type u₂`, `E : Type u₃`,
  and diagram index universes `w`.
* `Functor.coneStructuredSieve_mem` is proved by two successive list inductions (first over objects
  of a finite category `I`, then over all morphisms of `I`), avoiding any choice of finite limits
  in `C`.
* `Functor.IsCoveringFlat.comp` directly proves the three covering-flatness axioms via
  `GrothendieckTopology.transitive`, `GrothendieckTopology.pullback_stable`, and
  `CoverPreserving.cover_preserve`, keeping dependencies minimal.

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier, *Théorie des topos et cohomologie étale des
  schémas (SGA 4)*, Exposé IV, §4.9.
* P. T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*, Vol. 1, Section C2.3.
* S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to Topos
  Theory*, Chapter VII.
* The Stacks Project Authors, *Stacks Project*, Tag 00XR (Morphisms of sites).
-/

@[expose] public section

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

attribute [local instance] uliftCategory

open Limits Opposite

section Sieves

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

/-- For a functor `G : C ⥤ D` and an object `X : D`, `G.nonemptyStructuredSieve X` is the sieve of
morphisms `f : Y ⟶ X` for which `StructuredArrow Y G` is nonempty. -/
def Functor.nonemptyStructuredSieve (G : C ⥤ D) (X : D) : Sieve X where
  arrows Y _ := Nonempty (StructuredArrow Y G)
  downward_closed := fun ⟨s⟩ g ↦ ⟨(StructuredArrow.map g).obj s⟩

/-- Definitional expansion of `Functor.nonemptyStructuredSieve`. -/
lemma Functor.nonemptyStructuredSieve_def (G : C ⥤ D) (X : D) :
    G.nonemptyStructuredSieve X =
      { arrows := fun Y _ ↦ Nonempty (StructuredArrow Y G)
        downward_closed := fun ⟨s⟩ g ↦ ⟨(StructuredArrow.map g).obj s⟩ } := rfl

/-- Membership in `G.nonemptyStructuredSieve X` on `f : Y ⟶ X` holds iff `StructuredArrow Y G` is
nonempty. -/
@[simp, grind =]
lemma Functor.nonemptyStructuredSieve_apply (G : C ⥤ D) {X Y : D} (f : Y ⟶ X) :
    G.nonemptyStructuredSieve X f ↔ Nonempty (StructuredArrow Y G) := Iff.rfl

/-- Membership in `G.nonemptyStructuredSieve X` holds iff the domain maps to some `G.obj U`. -/
lemma Functor.mem_nonemptyStructuredSieve_iff (G : C ⥤ D) {X Y : D} (f : Y ⟶ X) :
    G.nonemptyStructuredSieve X f ↔ ∃ (U : C), Nonempty (Y ⟶ G.obj U) :=
  ⟨fun ⟨s⟩ ↦ ⟨s.right, ⟨s.hom⟩⟩, fun ⟨_, ⟨h⟩⟩ ↦ ⟨StructuredArrow.mk h⟩⟩

/-- Pullback of `G.nonemptyStructuredSieve X` along `p : Y ⟶ X` is `G.nonemptyStructuredSieve Y`. -/
@[simp]
lemma Functor.pullback_nonemptyStructuredSieve (G : C ⥤ D) {X Y : D} (p : Y ⟶ X) :
    (G.nonemptyStructuredSieve X).pullback p = G.nonemptyStructuredSieve Y := by ext Z f; rfl

/-- If `X` admits a `G`-structured arrow, then `G.nonemptyStructuredSieve X` is `⊤`. -/
lemma Functor.nonemptyStructuredSieve_eq_top_of_structuredArrow (G : C ⥤ D) {X : D}
    (s : StructuredArrow X G) : G.nonemptyStructuredSieve X = ⊤ :=
  (Sieve.id_mem_iff_eq_top).mp ⟨s⟩

/-- On any object `G.obj U` in the image of `G`, `G.nonemptyStructuredSieve (G.obj U)` is `⊤`. -/
@[simp]
lemma Functor.nonemptyStructuredSieve_obj (G : C ⥤ D) (U : C) :
    G.nonemptyStructuredSieve (G.obj U) = ⊤ :=
  G.nonemptyStructuredSieve_eq_top_of_structuredArrow (StructuredArrow.mk (𝟙 (G.obj U)))

/-- For `G : C ⥤ D` and `g₁ : X ⟶ G.obj U₁`, `g₂ : X ⟶ G.obj U₂`, `G.coneObjsStructuredSieve g₁ g₂`
is the sieve of morphisms `f : Y ⟶ X` along which `(U₁, f ≫ g₁)` and `(U₂, f ≫ g₂)` admit a common
structured arrow refinement `(W, h : Y ⟶ G.obj W)`. -/
def Functor.coneObjsStructuredSieve (G : C ⥤ D) {X : D} {U₁ U₂ : C}
    (g₁ : X ⟶ G.obj U₁) (g₂ : X ⟶ G.obj U₂) : Sieve X where
  arrows Y f := ∃ (W : C) (u₁ : W ⟶ U₁) (u₂ : W ⟶ U₂) (h : Y ⟶ G.obj W),
    h ≫ G.map u₁ = f ≫ g₁ ∧ h ≫ G.map u₂ = f ≫ g₂
  downward_closed := fun ⟨W, u₁, u₂, h, h₁, h₂⟩ p ↦
    ⟨W, u₁, u₂, p ≫ h, by rw [Category.assoc, h₁, Category.assoc],
      by rw [Category.assoc, h₂, Category.assoc]⟩

/-- Definitional expansion of `Functor.coneObjsStructuredSieve`. -/
lemma Functor.coneObjsStructuredSieve_def (G : C ⥤ D) {X : D} {U₁ U₂ : C}
    (g₁ : X ⟶ G.obj U₁) (g₂ : X ⟶ G.obj U₂) :
    G.coneObjsStructuredSieve g₁ g₂ =
      { arrows := fun Y f ↦ ∃ (W : C) (u₁ : W ⟶ U₁) (u₂ : W ⟶ U₂) (h : Y ⟶ G.obj W),
          h ≫ G.map u₁ = f ≫ g₁ ∧ h ≫ G.map u₂ = f ≫ g₂
        downward_closed := fun ⟨W, u₁, u₂, h, h₁, h₂⟩ p ↦
          ⟨W, u₁, u₂, p ≫ h, by rw [Category.assoc, h₁, Category.assoc],
            by rw [Category.assoc, h₂, Category.assoc]⟩ } := rfl

/-- Evaluation of `G.coneObjsStructuredSieve g₁ g₂` on a morphism `f : Y ⟶ X`. -/
@[grind =]
lemma Functor.coneObjsStructuredSieve_apply (G : C ⥤ D) {X Y : D} {U₁ U₂ : C}
    (g₁ : X ⟶ G.obj U₁) (g₂ : X ⟶ G.obj U₂) (f : Y ⟶ X) :
    G.coneObjsStructuredSieve g₁ g₂ f ↔
      ∃ (W : C) (u₁ : W ⟶ U₁) (u₂ : W ⟶ U₂) (h : Y ⟶ G.obj W),
        h ≫ G.map u₁ = f ≫ g₁ ∧ h ≫ G.map u₂ = f ≫ g₂ := Iff.rfl

/-- Pullback of `G.coneObjsStructuredSieve g₁ g₂` along `p` precomposes `g₁` and `g₂` with `p`. -/
@[simp]
lemma Functor.pullback_coneObjsStructuredSieve (G : C ⥤ D) {X Y : D} {U₁ U₂ : C}
    (g₁ : X ⟶ G.obj U₁) (g₂ : X ⟶ G.obj U₂) (p : Y ⟶ X) :
    (G.coneObjsStructuredSieve g₁ g₂).pullback p =
      G.coneObjsStructuredSieve (p ≫ g₁) (p ≫ g₂) := by
  ext Z f; simp [Functor.coneObjsStructuredSieve_apply, Category.assoc]

/-- For `G : C ⥤ D`, `g : X ⟶ G.obj U₁`, and parallel `u₁ u₂ : U₁ ⟶ U₂` in `C`,
`G.coneMapsStructuredSieve g u₁ u₂` is the sieve of morphisms `f : Y ⟶ X` along which `f ≫ g`
factors through some `v : W ⟶ U₁` in `C` equalizing `u₁` and `u₂` via `h : Y ⟶ G.obj W`. -/
def Functor.coneMapsStructuredSieve (G : C ⥤ D) {X : D} {U₁ U₂ : C}
    (g : X ⟶ G.obj U₁) (u₁ u₂ : U₁ ⟶ U₂) : Sieve X where
  arrows Y f := ∃ (W : C) (v : W ⟶ U₁) (h : Y ⟶ G.obj W),
    v ≫ u₁ = v ≫ u₂ ∧ h ≫ G.map v = f ≫ g
  downward_closed := fun ⟨W, v, h, hv, hh⟩ p ↦
    ⟨W, v, p ≫ h, hv, by rw [Category.assoc, hh, Category.assoc]⟩

/-- Definitional expansion of `Functor.coneMapsStructuredSieve`. -/
lemma Functor.coneMapsStructuredSieve_def (G : C ⥤ D) {X : D} {U₁ U₂ : C}
    (g : X ⟶ G.obj U₁) (u₁ u₂ : U₁ ⟶ U₂) :
    G.coneMapsStructuredSieve g u₁ u₂ =
      { arrows := fun Y f ↦ ∃ (W : C) (v : W ⟶ U₁) (h : Y ⟶ G.obj W),
          v ≫ u₁ = v ≫ u₂ ∧ h ≫ G.map v = f ≫ g
        downward_closed := fun ⟨W, v, h, hv, hh⟩ p ↦
          ⟨W, v, p ≫ h, hv, by rw [Category.assoc, hh, Category.assoc]⟩ } := rfl

/-- Evaluation of `G.coneMapsStructuredSieve g u₁ u₂` on a morphism `f : Y ⟶ X`. -/
@[grind =]
lemma Functor.coneMapsStructuredSieve_apply (G : C ⥤ D) {X Y : D} {U₁ U₂ : C}
    (g : X ⟶ G.obj U₁) (u₁ u₂ : U₁ ⟶ U₂) (f : Y ⟶ X) :
    G.coneMapsStructuredSieve g u₁ u₂ f ↔
      ∃ (W : C) (v : W ⟶ U₁) (h : Y ⟶ G.obj W),
        v ≫ u₁ = v ≫ u₂ ∧ h ≫ G.map v = f ≫ g := Iff.rfl

/-- Pullback of `G.coneMapsStructuredSieve g u₁ u₂` along `p` precomposes `g` with `p`. -/
@[simp]
lemma Functor.pullback_coneMapsStructuredSieve (G : C ⥤ D) {X Y : D} {U₁ U₂ : C}
    (g : X ⟶ G.obj U₁) (u₁ u₂ : U₁ ⟶ U₂) (p : Y ⟶ X) :
    (G.coneMapsStructuredSieve g u₁ u₂).pullback p =
      G.coneMapsStructuredSieve (p ≫ g) u₁ u₂ := by
  ext Z f; simp [Functor.coneMapsStructuredSieve_apply, Category.assoc]

/-- Given a cone `c` over `(D₀ ⋙ StructuredArrow.map f) ⋙ StructuredArrow.map p`, reindex `c` to a
cone over `D₀ ⋙ StructuredArrow.map (p ≫ f)`. -/
def Cone.structuredArrowMapComp {X Y Z : D} {G : C ⥤ D} {I : Type*} [Category* I]
    (D₀ : I ⥤ StructuredArrow X G) (f : Y ⟶ X) (p : Z ⟶ Y)
    (c : Cone ((D₀ ⋙ StructuredArrow.map f) ⋙ StructuredArrow.map p)) :
    Cone (D₀ ⋙ StructuredArrow.map (p ≫ f)) where
  pt := c.pt
  π :=
    { app := fun i ↦ StructuredArrow.homMk (c.π.app i).right (by
        have hw := (c.π.app i).w; dsimp at hw ⊢; rw [hw, Category.assoc])
      naturality := fun _ _ α ↦ by
        ext; simpa using congrArg CommaMorphism.right (c.π.naturality α) }

/-- Given a cone `c` over `D₀ ⋙ StructuredArrow.map (p ≫ f)`, reindex `c` to a cone over
`(D₀ ⋙ StructuredArrow.map f) ⋙ StructuredArrow.map p`. -/
def Cone.structuredArrowMapCompInv {X Y Z : D} {G : C ⥤ D} {I : Type*} [Category* I]
    (D₀ : I ⥤ StructuredArrow X G) (f : Y ⟶ X) (p : Z ⟶ Y)
    (c : Cone (D₀ ⋙ StructuredArrow.map (p ≫ f))) :
    Cone ((D₀ ⋙ StructuredArrow.map f) ⋙ StructuredArrow.map p) where
  pt := c.pt
  π :=
    { app := fun i ↦ StructuredArrow.homMk (c.π.app i).right (by
        have hw := (c.π.app i).w; dsimp at hw ⊢; rw [hw, ← Category.assoc])
      naturality := fun _ _ α ↦ by
        ext; simpa using congrArg CommaMorphism.right (c.π.naturality α) }

/-- For a functor `G : C ⥤ D` and a diagram `D₀ : I ⥤ StructuredArrow X G`,
`G.coneStructuredSieve D₀` is the sieve of morphisms `f : Y ⟶ X` such that the base-changed
diagram `D₀ ⋙ StructuredArrow.map f : I ⥤ StructuredArrow Y G` admits a cone. -/
def Functor.coneStructuredSieve (G : C ⥤ D) {X : D} {I : Type*} [Category* I]
    (D₀ : I ⥤ StructuredArrow X G) : Sieve X where
  arrows _ f := Nonempty (Cone (D₀ ⋙ StructuredArrow.map f))
  downward_closed := fun ⟨c⟩ p ↦
    ⟨Cone.structuredArrowMapComp D₀ _ p ((StructuredArrow.map p).mapCone c)⟩

/-- Definitional expansion of `Functor.coneStructuredSieve`. -/
lemma Functor.coneStructuredSieve_def (G : C ⥤ D) {X : D} {I : Type*} [Category* I]
    (D₀ : I ⥤ StructuredArrow X G) :
    G.coneStructuredSieve D₀ =
      { arrows := fun _ f ↦ Nonempty (Cone (D₀ ⋙ StructuredArrow.map f))
        downward_closed := fun ⟨c⟩ p ↦
          ⟨Cone.structuredArrowMapComp D₀ _ p ((StructuredArrow.map p).mapCone c)⟩ } := rfl

/-- Evaluation of `G.coneStructuredSieve D₀` on a morphism `f : Y ⟶ X`. -/
@[simp, grind =]
lemma Functor.coneStructuredSieve_apply (G : C ⥤ D) {X Y : D} {I : Type*} [Category* I]
    (D₀ : I ⥤ StructuredArrow X G) (f : Y ⟶ X) :
    G.coneStructuredSieve D₀ f ↔ Nonempty (Cone (D₀ ⋙ StructuredArrow.map f)) := Iff.rfl

/-- Pullback of `G.coneStructuredSieve D₀` along `p` composes `D₀` with `StructuredArrow.map p`. -/
@[simp]
lemma Functor.pullback_coneStructuredSieve (G : C ⥤ D) {X Y : D} {I : Type*} [Category* I]
    (D₀ : I ⥤ StructuredArrow X G) (p : Y ⟶ X) :
    (G.coneStructuredSieve D₀).pullback p =
      G.coneStructuredSieve (D₀ ⋙ StructuredArrow.map p) := by
  ext Z f
  exact ⟨fun ⟨c⟩ ↦ ⟨Cone.structuredArrowMapCompInv D₀ p f c⟩,
    fun ⟨c⟩ ↦ ⟨Cone.structuredArrowMapComp D₀ p f c⟩⟩

/-- A functor `G : C ⥤ D` is *covering-flat* for a Grothendieck topology `K` on `D` if the three
cofiltration conditions on `StructuredArrow X G` hold locally for `K` for every `X : D`:
1. `G.nonemptyStructuredSieve X ∈ K X`;
2. `G.coneObjsStructuredSieve g₁ g₂ ∈ K X` for any `g₁ : X ⟶ G.obj U₁` and `g₂ : X ⟶ G.obj U₂`;
3. `G.coneMapsStructuredSieve g u₁ u₂ ∈ K X` whenever `g ≫ G.map u₁ = g ≫ G.map u₂`. -/
class Functor.IsCoveringFlat (G : C ⥤ D) (K : GrothendieckTopology D) : Prop where
  /-- Every object of `D` is `K`-locally the domain of a `G`-structured arrow. -/
  nonempty_mem : ∀ (X : D), G.nonemptyStructuredSieve X ∈ K X
  /-- Any two `G`-structured arrows with the same domain admit a `K`-covering sieve of common
  structured arrow refinements. -/
  cone_objs_mem : ∀ {X : D} {U₁ U₂ : C} (g₁ : X ⟶ G.obj U₁) (g₂ : X ⟶ G.obj U₂),
    G.coneObjsStructuredSieve g₁ g₂ ∈ K X
  /-- Any pair of parallel morphisms in `C` coequalized by a `G`-structured arrow is `K`-locally
  equalized by a structured arrow refinement. -/
  cone_maps_mem {X : D} {U₁ U₂ : C} (g : X ⟶ G.obj U₁) {u₁ u₂ : U₁ ⟶ U₂}
    (hu : g ≫ G.map u₁ = g ≫ G.map u₂) : G.coneMapsStructuredSieve g u₁ u₂ ∈ K X

/-- Unpacking characterization of `Functor.IsCoveringFlat` in terms of its three local sieves. -/
lemma Functor.isCoveringFlat_iff (G : C ⥤ D) (K : GrothendieckTopology D) :
    G.IsCoveringFlat K ↔
      (∀ (X : D), G.nonemptyStructuredSieve X ∈ K X) ∧
      (∀ {X : D} {U₁ U₂ : C} (g₁ : X ⟶ G.obj U₁) (g₂ : X ⟶ G.obj U₂),
        G.coneObjsStructuredSieve g₁ g₂ ∈ K X) ∧
      (∀ {X : D} {U₁ U₂ : C} (g : X ⟶ G.obj U₁) {u₁ u₂ : U₁ ⟶ U₂},
        g ≫ G.map u₁ = g ≫ G.map u₂ → G.coneMapsStructuredSieve g u₁ u₂ ∈ K X) :=
  ⟨fun h ↦ ⟨h.nonempty_mem, h.cone_objs_mem, h.cone_maps_mem⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

private def coneObjsListSieve (G : C ⥤ D) {X : D} {I : Type*} [Category* I]
    (D₀ : I ⥤ StructuredArrow X G) (L : List I) : Sieve X where
  arrows Y f := ∃ (W : C) (h : Y ⟶ G.obj W) (w : ∀ i ∈ L, W ⟶ (D₀.obj i).right),
    ∀ i (hi : i ∈ L), h ≫ G.map (w i hi) = f ≫ (D₀.obj i).hom
  downward_closed := fun ⟨W, h, w, hw⟩ p ↦
    ⟨W, p ≫ h, w, fun i hi ↦ by rw [Category.assoc, hw i hi, Category.assoc]⟩

private lemma coneObjsListSieve_mem (G : C ⥤ D) (K : GrothendieckTopology D)
    [G.IsCoveringFlat K] {X : D} {I : Type*} [Category* I]
    (D₀ : I ⥤ StructuredArrow X G) (L : List I) : coneObjsListSieve G D₀ L ∈ K X := by
  classical
  induction L generalizing X with
  | nil =>
    refine K.superset_covering ?_ (Functor.IsCoveringFlat.nonempty_mem (G := G) X)
    intro Y f ⟨s⟩
    exact ⟨s.right, s.hom, fun _ hi ↦ False.elim (List.not_mem_nil hi),
      fun _ hi ↦ False.elim (List.not_mem_nil hi)⟩
  | cons i₀ L ih =>
    refine K.transitive (ih D₀) _ fun Y f ⟨W₀, h₀, w₀, hw₀⟩ ↦ ?_
    refine K.superset_covering ?_
      (Functor.IsCoveringFlat.cone_objs_mem (G := G) (f ≫ (D₀.obj i₀).hom) h₀)
    intro Z p ⟨W, u₁, u₂, h, h₁, h₂⟩
    refine ⟨W, h, fun i hi ↦
      if hi₀ : i = i₀ then u₁ ≫ eqToHom (by subst hi₀; rfl)
      else u₂ ≫ w₀ i (List.mem_of_ne_of_mem hi₀ hi), fun i hi ↦ ?_⟩
    by_cases hi₀ : i = i₀
    · subst hi₀; simp [h₁, Category.assoc]
    · simp only [hi₀, ↓reduceDIte, G.map_comp]
      rw [← Category.assoc, h₂, Category.assoc,
        hw₀ i (List.mem_of_ne_of_mem hi₀ hi), Category.assoc]

private def coneMapsListSieve (G : C ⥤ D) {X : D} {I : Type*} [Category* I]
    (D₀ : I ⥤ StructuredArrow X G) {W₀ : C} (h₀ : X ⟶ G.obj W₀)
    (w₀ : ∀ i, W₀ ⟶ (D₀.obj i).right) (M : List (Σ (i j : I), i ⟶ j)) : Sieve X where
  arrows Y f := ∃ (W : C) (v : W ⟶ W₀) (h : Y ⟶ G.obj W),
    h ≫ G.map v = f ≫ h₀ ∧ ∀ e ∈ M, v ≫ w₀ e.1 ≫ (D₀.map e.2.2).right = v ≫ w₀ e.2.1
  downward_closed := fun ⟨W, v, h, hv, he⟩ p ↦
    ⟨W, v, p ≫ h, by rw [Category.assoc, hv, Category.assoc], he⟩

private lemma coneMapsListSieve_mem (G : C ⥤ D) (K : GrothendieckTopology D)
    [G.IsCoveringFlat K] {X : D} {I : Type*} [Category* I]
    (D₀ : I ⥤ StructuredArrow X G) {W₀ : C} (h₀ : X ⟶ G.obj W₀)
    (w₀ : ∀ i, W₀ ⟶ (D₀.obj i).right) (hw₀ : ∀ i, h₀ ≫ G.map (w₀ i) = (D₀.obj i).hom)
    (M : List (Σ (i j : I), i ⟶ j)) : coneMapsListSieve G D₀ h₀ w₀ M ∈ K X := by
  induction M generalizing X W₀ with
  | nil =>
    exact K.covering_of_eq_top (Sieve.id_mem_iff_eq_top.mp ⟨W₀, 𝟙 W₀, h₀, by simp, by simp⟩)
  | cons e₀ M ih =>
    refine K.transitive (ih D₀ h₀ w₀ hw₀) _ fun Y f ⟨W₁, v₁, h₁, hh₁, hM₁⟩ ↦ ?_
    have heq : h₁ ≫ G.map (v₁ ≫ w₀ e₀.1 ≫ (D₀.map e₀.2.2).right) =
        h₁ ≫ G.map (v₁ ≫ w₀ e₀.2.1) := by
      calc
        h₁ ≫ G.map (v₁ ≫ w₀ e₀.1 ≫ (D₀.map e₀.2.2).right)
          = (h₁ ≫ G.map v₁) ≫ G.map (w₀ e₀.1) ≫ G.map (D₀.map e₀.2.2).right := by
            simp only [G.map_comp, Category.assoc]
        _ = f ≫ (h₀ ≫ G.map (w₀ e₀.1)) ≫ G.map (D₀.map e₀.2.2).right := by
            rw [hh₁]; simp only [Category.assoc]
        _ = f ≫ (D₀.obj e₀.2.1).hom := by rw [hw₀ e₀.1, (D₀.map e₀.2.2).w]
        _ = f ≫ h₀ ≫ G.map (w₀ e₀.2.1) := by rw [hw₀ e₀.2.1]
        _ = (h₁ ≫ G.map v₁) ≫ G.map (w₀ e₀.2.1) := by rw [← Category.assoc, hh₁]
        _ = h₁ ≫ G.map (v₁ ≫ w₀ e₀.2.1) := by simp only [G.map_comp, Category.assoc]
    refine K.superset_covering ?_ (Functor.IsCoveringFlat.cone_maps_mem (G := G) h₁ heq)
    intro Z p ⟨W₂, v₂, h₂, hv₂, hh₂⟩
    refine ⟨W₂, v₂ ≫ v₁, h₂,
      by rw [G.map_comp, ← Category.assoc, hh₂, Category.assoc, hh₁, Category.assoc],
      fun e he ↦ ?_⟩
    rcases List.mem_cons.mp he with rfl | heM
    · simpa only [Category.assoc] using hv₂
    · rw [Category.assoc, hM₁ e heM, Category.assoc]

/-- **Local Finite Cone Criterion**:
If `G : C ⥤ D` is covering-flat for `K`, then for every finite category `I`, every object `X : D`,
and every diagram `D₀ : I ⥤ StructuredArrow X G`, the sieve `G.coneStructuredSieve D₀` of
morphisms `f : Y ⟶ X` over which `D₀ ⋙ StructuredArrow.map f` admits a cone belongs to `K X`. -/
theorem Functor.coneStructuredSieve_mem (G : C ⥤ D) (K : GrothendieckTopology D)
    [G.IsCoveringFlat K] {X : D} {I : Type*} [SmallCategory I] [FinCategory I]
    (D₀ : I ⥤ StructuredArrow X G) : G.coneStructuredSieve D₀ ∈ K X := by
  classical
  let L : List I := Finset.univ.toList
  let M : List (Σ (i j : I), i ⟶ j) :=
    (Finset.univ.biUnion fun i : I ↦ Finset.univ.biUnion fun j : I ↦
      Finset.univ.image fun α : i ⟶ j ↦ (⟨i, j, α⟩ : Σ (i j : I), i ⟶ j)).toList
  refine K.transitive (coneObjsListSieve_mem G K D₀ L) _ fun Y f ⟨W₀, h₀, w₀, hw₀⟩ ↦ ?_
  refine K.superset_covering ?_
    (coneMapsListSieve_mem G K (D₀ ⋙ StructuredArrow.map f) h₀
      (fun i ↦ w₀ i (by simp [L])) (fun i ↦ hw₀ i (by simp [L])) M)
  intro Z p ⟨W, v, h, hv, hM⟩
  refine ⟨⟨StructuredArrow.mk h,
    { app := fun i ↦ StructuredArrow.homMk (v ≫ w₀ i (by simp [L])) (by
        dsimp
        rw [G.map_comp, ← Category.assoc, hv, Category.assoc, hw₀ i (by simp [L]),
          Category.assoc])
      naturality := fun i j α ↦ by
        ext; dsimp; rw [Category.id_comp, Category.assoc]
        exact (hM ⟨i, j, α⟩ (by simp [M])).symm }⟩⟩

/-- Universe-polymorphic equivalence between covering-flatness and local finite cone existence:
a functor `G : C ⥤ D` is covering-flat for `K` if and only if for every finite category `I` in a
fixed universe `w`, every object `X : D`, and every diagram `D₀ : I ⥤ StructuredArrow X G`, the
sieve `G.coneStructuredSieve D₀` belongs to `K X`. -/
theorem Functor.isCoveringFlat_iff_forall_finCategory_coneStructuredSieve_mem_of_size
    (G : C ⥤ D) (K : GrothendieckTopology D) :
    G.IsCoveringFlat K ↔
      ∀ (I : Type w) [SmallCategory I] [FinCategory I] (X : D)
        (D₀ : I ⥤ StructuredArrow X G), G.coneStructuredSieve D₀ ∈ K X := by
  refine ⟨fun _ I _ _ X D₀ ↦ G.coneStructuredSieve_mem K D₀, fun h ↦ ?_⟩
  refine ⟨fun X ↦ ?_, fun {X U₁ U₂} g₁ g₂ ↦ ?_, fun {X U₁ U₂} g {u₁ u₂} hu ↦ ?_⟩
  · refine K.superset_covering ?_ (h (Discrete PEmpty.{w + 1}) X (Functor.empty _))
    intro Y f ⟨c⟩; exact ⟨c.pt⟩
  · let D₀ : ULiftHom.{w} (ULift.{w} (Discrete WalkingPair)) ⥤ StructuredArrow X G :=
      ULiftHom.down ⋙ ULift.downFunctor ⋙ pair (StructuredArrow.mk g₁) (StructuredArrow.mk g₂)
    refine K.superset_covering ?_ (h _ X D₀)
    intro Y f ⟨c⟩
    let p₁ := c.π.app ⟨⟨WalkingPair.left⟩⟩
    let p₂ := c.π.app ⟨⟨WalkingPair.right⟩⟩
    exact ⟨c.pt.right, p₁.right, p₂.right, c.pt.hom, p₁.w, p₂.w⟩
  · let e : StructuredArrow.mk g ⟶ StructuredArrow.mk (g ≫ G.map u₂) :=
      StructuredArrow.homMk u₁ hu
    let e' : StructuredArrow.mk g ⟶ StructuredArrow.mk (g ≫ G.map u₂) :=
      StructuredArrow.homMk u₂ rfl
    let D₀ : ULiftHom.{w} (ULift.{w} WalkingParallelPair) ⥤ StructuredArrow X G :=
      ULiftHom.down ⋙ ULift.downFunctor ⋙ parallelPair e e'
    refine K.superset_covering ?_ (h _ X D₀)
    intro Y f ⟨c⟩
    let p₀ := c.π.app ⟨WalkingParallelPair.zero⟩
    have h₁ := congrArg CommaMorphism.right (c.w ⟨WalkingParallelPairHom.left⟩)
    have h₂ := congrArg CommaMorphism.right (c.w ⟨WalkingParallelPairHom.right⟩)
    exact ⟨c.pt.right, p₀.right, c.pt.hom, h₁.trans h₂.symm, p₀.w⟩

/-- A functor `G : C ⥤ D` is covering-flat for `K` if and only if every `Type`-indexed finite
diagram of `G`-structured arrows over any `X : D` admits a cone `K`-locally on `X`. -/
theorem Functor.isCoveringFlat_iff_forall_finCategory_coneStructuredSieve_mem
    (G : C ⥤ D) (K : GrothendieckTopology D) :
    G.IsCoveringFlat K ↔
      ∀ (I : Type) [SmallCategory I] [FinCategory I] (X : D)
        (D₀ : I ⥤ StructuredArrow X G), G.coneStructuredSieve D₀ ∈ K X :=
  G.isCoveringFlat_iff_forall_finCategory_coneStructuredSieve_mem_of_size.{0} K

namespace Functor.IsCoveringFlat

/-- Every representably flat functor `G : C ⥤ D` is covering-flat for every Grothendieck topology
`K` on `D`, since each `StructuredArrow X G` is globally cofiltered so all local cofiltering sieves
equal `⊤`. -/
instance of_representablyFlat (G : C ⥤ D) [RepresentablyFlat G]
    (K : GrothendieckTopology D) : G.IsCoveringFlat K where
  nonempty_mem X :=
    K.covering_of_eq_top (Sieve.id_mem_iff_eq_top.mp IsCofiltered.nonempty)
  cone_objs_mem {X U₁ U₂} g₁ g₂ := by
    obtain ⟨s, p₁, p₂, -⟩ :=
      IsCofilteredOrEmpty.cone_objs (StructuredArrow.mk g₁) (StructuredArrow.mk g₂)
    exact K.covering_of_eq_top
      (Sieve.id_mem_iff_eq_top.mp ⟨s.right, p₁.right, p₂.right, s.hom, by simp, by simp⟩)
  cone_maps_mem {X U₁ U₂} g {u₁ u₂} hu := by
    let e₁ : StructuredArrow.mk g ⟶ StructuredArrow.mk (g ≫ G.map u₂) :=
      StructuredArrow.homMk u₁ hu
    let e₂ : StructuredArrow.mk g ⟶ StructuredArrow.mk (g ≫ G.map u₂) :=
      StructuredArrow.homMk u₂ rfl
    obtain ⟨s, p, hp⟩ := IsCofilteredOrEmpty.cone_maps e₁ e₂
    exact K.covering_of_eq_top
      (Sieve.id_mem_iff_eq_top.mp ⟨s.right, p.right, s.hom, congrArg CommaMorphism.right hp,
        by simp⟩)

end Functor.IsCoveringFlat

/-- A functor `G : C ⥤ D` is covering-flat for the trivial Grothendieck topology
`GrothendieckTopology.trivial D` if and only if `G` is representably flat. -/
theorem Functor.isCoveringFlat_trivial_iff_representablyFlat (G : C ⥤ D) :
    G.IsCoveringFlat (GrothendieckTopology.trivial D) ↔ RepresentablyFlat G := by
  refine ⟨fun h ↦ ⟨fun X ↦ ?_⟩, fun _ ↦ inferInstance⟩
  apply IsCofiltered.of_cone_nonempty.{0}
  intro J _ _ D₀
  have hmem : G.coneStructuredSieve D₀ ∈ GrothendieckTopology.trivial D X :=
    G.coneStructuredSieve_mem (GrothendieckTopology.trivial D) D₀
  rw [GrothendieckTopology.trivial_covering, ← Sieve.id_mem_iff_eq_top,
    Functor.coneStructuredSieve_apply] at hmem
  obtain ⟨c⟩ := hmem
  refine ⟨{ pt := c.pt, π :=
    { app := fun j ↦ StructuredArrow.homMk (c.π.app j).right (by
        have hw := (c.π.app j).w; dsimp at hw ⊢; simp [hw])
      naturality := fun _ _ α ↦ by
        ext; simpa using congrArg CommaMorphism.right (c.π.naturality α) } }⟩

/-- Variant of `Functor.isCoveringFlat_trivial_iff_representablyFlat` for `⊥`. -/
@[simp]
lemma Functor.isCoveringFlat_bot_iff_representablyFlat (G : C ⥤ D) :
    G.IsCoveringFlat (⊥ : GrothendieckTopology D) ↔ RepresentablyFlat G :=
  G.isCoveringFlat_trivial_iff_representablyFlat

namespace Functor

/-- Every functor is covering-flat for the discrete Grothendieck topology. -/
instance isCoveringFlat_discrete (G : C ⥤ D) :
    G.IsCoveringFlat (GrothendieckTopology.discrete D) where
  nonempty_mem _ := trivial
  cone_objs_mem _ _ := trivial
  cone_maps_mem {_ _ _} _ {_ _} _ := trivial

/-- Every functor is covering-flat for `⊤ : GrothendieckTopology D`. -/
instance isCoveringFlat_top (G : C ⥤ D) : G.IsCoveringFlat (⊤ : GrothendieckTopology D) :=
  G.isCoveringFlat_discrete

end Functor

/-- The identity functor on `D` is covering-flat for every Grothendieck topology `K` on `D`. -/
theorem Functor.isCoveringFlat_id (K : GrothendieckTopology D) : (𝟭 D).IsCoveringFlat K :=
  inferInstance

/-- Covering-flatness is monotone in the Grothendieck topology on the target: if `K₁ ≤ K₂` and
`G` is covering-flat for `K₁`, then `G` is covering-flat for `K₂`. -/
theorem Functor.IsCoveringFlat.mono {G : C ⥤ D} {K₁ K₂ : GrothendieckTopology D}
    (h : K₁ ≤ K₂) [G.IsCoveringFlat K₁] : G.IsCoveringFlat K₂ where
  nonempty_mem X := h X (Functor.IsCoveringFlat.nonempty_mem X)
  cone_objs_mem g₁ g₂ := h _ (Functor.IsCoveringFlat.cone_objs_mem g₁ g₂)
  cone_maps_mem {_ _ _} g {_ _} hu := h _ (Functor.IsCoveringFlat.cone_maps_mem g hu)

/-- Covering-flatness is invariant under natural isomorphism of functors. -/
theorem Functor.IsCoveringFlat.of_iso {G₁ G₂ : C ⥤ D} (e : G₁ ≅ G₂)
    {K : GrothendieckTopology D} [G₁.IsCoveringFlat K] : G₂.IsCoveringFlat K where
  nonempty_mem X := by
    refine K.superset_covering ?_ (Functor.IsCoveringFlat.nonempty_mem (G := G₁) X)
    intro Y f ⟨s⟩; exact ⟨StructuredArrow.mk (s.hom ≫ e.hom.app s.right)⟩
  cone_objs_mem {X U₁ U₂} g₁ g₂ := by
    refine K.superset_covering ?_
      (Functor.IsCoveringFlat.cone_objs_mem (G := G₁)
        (g₁ ≫ e.inv.app U₁) (g₂ ≫ e.inv.app U₂))
    rintro Y f ⟨W, u₁, u₂, h, h₁, h₂⟩
    refine ⟨W, u₁, u₂, h ≫ e.hom.app W, ?_, ?_⟩
    · rw [Category.assoc, ← e.hom.naturality u₁, ← Category.assoc, h₁]; simp [Category.assoc]
    · rw [Category.assoc, ← e.hom.naturality u₂, ← Category.assoc, h₂]; simp [Category.assoc]
  cone_maps_mem {X U₁ U₂} g {u₁ u₂} hu := by
    have hu' : (g ≫ e.inv.app U₁) ≫ G₁.map u₁ = (g ≫ e.inv.app U₁) ≫ G₁.map u₂ := by
      calc
        (g ≫ e.inv.app U₁) ≫ G₁.map u₁ = g ≫ G₂.map u₁ ≫ e.inv.app U₂ := by
          rw [Category.assoc, e.inv.naturality u₁]
        _ = (g ≫ G₂.map u₁) ≫ e.inv.app U₂ := by rw [Category.assoc]
        _ = (g ≫ G₂.map u₂) ≫ e.inv.app U₂ := by rw [hu]
        _ = (g ≫ e.inv.app U₁) ≫ G₁.map u₂ := by
          rw [Category.assoc, e.inv.naturality u₂, ← Category.assoc]
    refine K.superset_covering ?_ (Functor.IsCoveringFlat.cone_maps_mem (G := G₁) _ hu')
    rintro Y f ⟨W, v, h, hv, hh⟩
    refine ⟨W, v, h ≫ e.hom.app W, hv, ?_⟩
    rw [Category.assoc, ← e.hom.naturality v, ← Category.assoc, hh]; simp [Category.assoc]

/-- Two naturally isomorphic functors are simultaneously covering-flat for `K`. -/
theorem Functor.IsCoveringFlat.iff_of_iso {G₁ G₂ : C ⥤ D} (e : G₁ ≅ G₂)
    (K : GrothendieckTopology D) : G₁.IsCoveringFlat K ↔ G₂.IsCoveringFlat K :=
  ⟨fun _ ↦ .of_iso e, fun _ ↦ .of_iso e.symm⟩

/-- **Composition of Covering-Flat Functors**:
If `F : C ⥤ D` is covering-flat for `K`, `G : D ⥤ E` is covering-flat for `L`, and `G` is
cover-preserving from `(D, K)` to `(E, L)`, then `F ⋙ G : C ⥤ E` is covering-flat for `L`. -/
theorem Functor.IsCoveringFlat.comp {F : C ⥤ D} {G : D ⥤ E}
    {K : GrothendieckTopology D} {L : GrothendieckTopology E}
    [F.IsCoveringFlat K] [G.IsCoveringFlat L] (hG : CoverPreserving K L G) :
    (F ⋙ G).IsCoveringFlat L where
  nonempty_mem Z := by
    refine L.transitive (Functor.IsCoveringFlat.nonempty_mem (G := G) Z) _ fun Y f ⟨s⟩ ↦ ?_
    rw [Functor.pullback_nonemptyStructuredSieve]
    refine L.superset_covering ?_
      (L.pullback_stable s.hom
        (hG.cover_preserve (Functor.IsCoveringFlat.nonempty_mem (G := F) s.right)))
    rintro T p ⟨V, q, r, ⟨t⟩, hfac⟩
    exact ⟨StructuredArrow.mk (r ≫ G.map t.hom)⟩
  cone_objs_mem {Z U₁ U₂} g₁ g₂ := by
    refine L.transitive (Functor.IsCoveringFlat.cone_objs_mem (G := G) g₁ g₂) _
      fun Y f ⟨V, v₁, v₂, h, h₁, h₂⟩ ↦ ?_
    rw [Functor.pullback_coneObjsStructuredSieve]
    refine L.superset_covering ?_
      (L.pullback_stable h
        (hG.cover_preserve (Functor.IsCoveringFlat.cone_objs_mem (G := F) v₁ v₂)))
    rintro T p ⟨V', q, r, ⟨W, w₁, w₂, k, hk₁, hk₂⟩, hfac⟩
    refine ⟨W, w₁, w₂, r ≫ G.map k, ?_, ?_⟩
    · calc
        (r ≫ G.map k) ≫ (F ⋙ G).map w₁ = r ≫ G.map (k ≫ F.map w₁) := by simp [Category.assoc]
        _ = (r ≫ G.map q) ≫ G.map v₁ := by rw [hk₁]; simp [Category.assoc]
        _ = p ≫ f ≫ g₁ := by rw [← hfac, Category.assoc, h₁]
    · calc
        (r ≫ G.map k) ≫ (F ⋙ G).map w₂ = r ≫ G.map (k ≫ F.map w₂) := by simp [Category.assoc]
        _ = (r ≫ G.map q) ≫ G.map v₂ := by rw [hk₂]; simp [Category.assoc]
        _ = p ≫ f ≫ g₂ := by rw [← hfac, Category.assoc, h₂]
  cone_maps_mem {Z U₁ U₂} g {u₁ u₂} hu := by
    refine L.transitive
      (Functor.IsCoveringFlat.cone_maps_mem (G := G) g
        (u₁ := F.map u₁) (u₂ := F.map u₂) hu) _
      fun Y f ⟨V, v, h, hv, hh⟩ ↦ ?_
    rw [Functor.pullback_coneMapsStructuredSieve]
    refine L.superset_covering ?_
      (L.pullback_stable h
        (hG.cover_preserve (Functor.IsCoveringFlat.cone_maps_mem (G := F) v hv)))
    rintro T p ⟨V', q, r, ⟨W, w, k, hw, hk⟩, hfac⟩
    refine ⟨W, w, r ≫ G.map k, hw, ?_⟩
    calc
      (r ≫ G.map k) ≫ (F ⋙ G).map w = r ≫ G.map (k ≫ F.map w) := by simp [Category.assoc]
      _ = (r ≫ G.map q) ≫ G.map v := by rw [hk]; simp [Category.assoc]
      _ = p ≫ f ≫ g := by rw [← hfac, Category.assoc, hh]

end Sieves

section ContinuityAndSiteMorphisms

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

/-- **Compatible-Preserving Property of Covering-Flat Functors**:
Every covering-flat functor `G : C ⥤ D` for a Grothendieck topology `K` on `D` preserves
compatibility of families of elements valued in `K`-sheaves of sets (`CompatiblePreserving K G`). -/
theorem Functor.compatiblePreserving_of_isCoveringFlat (G : C ⥤ D) (K : GrothendieckTopology D)
    [G.IsCoveringFlat K] : CompatiblePreserving.{w} K G where
  compatible ℱ {Z T x} hx {Y₁ Y₂ X} f₁ f₂ {g₁ g₂} hg₁ hg₂ heq := by
    let R : Sieve X :=
      { arrows := fun Q q ↦
          ∃ (W : C) (v₁ : W ⟶ Y₁) (v₂ : W ⟶ Y₂) (k : Q ⟶ G.obj W),
            v₁ ≫ g₁ = v₂ ≫ g₂ ∧ k ≫ G.map v₁ = q ≫ f₁ ∧ k ≫ G.map v₂ = q ≫ f₂
        downward_closed := fun ⟨W, v₁, v₂, k, hv, hk₁, hk₂⟩ r ↦
          ⟨W, v₁, v₂, r ≫ k, hv, by rw [Category.assoc, hk₁, Category.assoc],
            by rw [Category.assoc, hk₂, Category.assoc]⟩ }
    have hR : R ∈ K X := by
      refine K.transitive (Functor.IsCoveringFlat.cone_objs_mem (G := G) f₁ f₂) R ?_
      rintro Y p ⟨W, u₁, u₂, h, hu₁, hu₂⟩
      have hcomm : h ≫ G.map (u₁ ≫ g₁) = h ≫ G.map (u₂ ≫ g₂) := by
        calc
          h ≫ G.map (u₁ ≫ g₁) = (h ≫ G.map u₁) ≫ G.map g₁ := by simp [Category.assoc]
          _ = p ≫ f₁ ≫ G.map g₁ := by rw [hu₁, Category.assoc]
          _ = (h ≫ G.map u₂) ≫ G.map g₂ := by rw [heq, ← Category.assoc, ← hu₂]
          _ = h ≫ G.map (u₂ ≫ g₂) := by simp [Category.assoc]
      refine K.superset_covering ?_ (Functor.IsCoveringFlat.cone_maps_mem (G := G) h hcomm)
      rintro Q r ⟨W', v, k, hv, hk⟩
      refine ⟨W', v ≫ u₁, v ≫ u₂, k, by simpa only [Category.assoc] using hv, ?_, ?_⟩
      · rw [G.map_comp, ← Category.assoc, hk, Category.assoc, hu₁, Category.assoc]
      · rw [G.map_comp, ← Category.assoc, hk, Category.assoc, hu₂, Category.assoc]
    apply (((isSheaf_iff_isSheaf_of_type K ℱ.obj).1 ℱ.property).isSeparated _ hR).ext
    rintro Q q ⟨W, v₁, v₂, k, hv, hk₁, hk₂⟩
    have hx_eq :
        (G.op ⋙ ℱ.obj).map v₁.op (x g₁ hg₁) = (G.op ⋙ ℱ.obj).map v₂.op (x g₂ hg₂) :=
      hx v₁ v₂ hg₁ hg₂ hv
    calc
      ℱ.obj.map q.op (ℱ.obj.map f₁.op (x g₁ hg₁))
        = ℱ.obj.map (q ≫ f₁).op (x g₁ hg₁) := by rw [op_comp, Functor.map_comp, types_comp_apply]
      _ = ℱ.obj.map (k ≫ G.map v₁).op (x g₁ hg₁) := by rw [← hk₁]
      _ = ℱ.obj.map k.op ((G.op ⋙ ℱ.obj).map v₁.op (x g₁ hg₁)) := by
          rw [op_comp, Functor.map_comp, types_comp_apply]; rfl
      _ = ℱ.obj.map k.op ((G.op ⋙ ℱ.obj).map v₂.op (x g₂ hg₂)) := by rw [hx_eq]
      _ = ℱ.obj.map (k ≫ G.map v₂).op (x g₂ hg₂) := by
          symm; rw [op_comp, Functor.map_comp, types_comp_apply]; rfl
      _ = ℱ.obj.map (q ≫ f₂).op (x g₂ hg₂) := by rw [hk₂]
      _ = ℱ.obj.map q.op (ℱ.obj.map f₂.op (x g₂ hg₂)) := by
          rw [op_comp, Functor.map_comp, types_comp_apply]

/-- If `G : C ⥤ D` is covering-flat for `K` and cover-preserving from `(C, J)` to `(D, K)`, then
`G` is continuous (`G.IsContinuous J K`). -/
theorem Functor.isContinuous_of_coverPreserving_of_isCoveringFlat {G : C ⥤ D}
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [G.IsCoveringFlat K] (hG : CoverPreserving J K G) : G.IsContinuous J K :=
  Functor.isContinuous_of_coverPreserving (G.compatiblePreserving_of_isCoveringFlat K) hG

/-- **Continuity Criterion for Covering-Flat Functors**:
If `G : C ⥤ D` is covering-flat for `K`, then `G` is continuous from `(C, J)` to `(D, K)` if and
only if `G` is cover-preserving (`CoverPreserving J K G`). -/
theorem Functor.isContinuous_iff_coverPreserving_of_isCoveringFlat (G : C ⥤ D)
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) [G.IsCoveringFlat K] :
    G.IsContinuous J K ↔ CoverPreserving J K G :=
  ⟨fun _ ↦ CoverPreserving.of_isContinuous G J K,
    Functor.isContinuous_of_coverPreserving_of_isCoveringFlat⟩

/-- A functor `G : C ⥤ D` is a *morphism of sites* from `(D, K)` to `(C, J)` (in the algebraic
geometry convention where `G` is the underlying functor in the opposite direction to the geometric
morphism of sheaf topoi) if `G` is both continuous (`G.IsContinuous J K`) and covering-flat
(`G.IsCoveringFlat K`). -/
class Functor.IsSiteMorphism (G : C ⥤ D) (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) : Prop extends G.IsContinuous J K, G.IsCoveringFlat K

/-- Unpacking `Functor.IsSiteMorphism` as `IsContinuous` and `IsCoveringFlat`. -/
lemma Functor.isSiteMorphism_iff (G : C ⥤ D) (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) :
    G.IsSiteMorphism J K ↔ G.IsContinuous J K ∧ G.IsCoveringFlat K :=
  ⟨fun h ↦ ⟨h.toIsContinuous, h.toIsCoveringFlat⟩,
    fun ⟨h₁, h₂⟩ ↦ @Functor.IsSiteMorphism.mk _ _ _ _ G J K h₁ h₂⟩

/-- Characterization of morphisms of sites in terms of `CoverPreserving` and `IsCoveringFlat`:
`G : C ⥤ D` satisfies `G.IsSiteMorphism J K` if and only if `G` is cover-preserving from `(C, J)`
to `(D, K)` and covering-flat for `K`. -/
theorem Functor.isSiteMorphism_iff_coverPreserving_and_isCoveringFlat (G : C ⥤ D)
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) :
    G.IsSiteMorphism J K ↔ CoverPreserving J K G ∧ G.IsCoveringFlat K := by
  refine ⟨fun h ↦ ⟨CoverPreserving.of_isContinuous G J K, h.toIsCoveringFlat⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  exact @Functor.IsSiteMorphism.mk _ _ _ _ G J K
    (@Functor.isContinuous_of_coverPreserving_of_isCoveringFlat _ _ _ _ G J K h₂ h₁) h₂

/-- Construct `G.IsSiteMorphism J K` from `CoverPreserving J K G` and `[G.IsCoveringFlat K]`. -/
theorem Functor.IsSiteMorphism.of_coverPreserving {G : C ⥤ D}
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (hG : CoverPreserving J K G) [G.IsCoveringFlat K] : G.IsSiteMorphism J K :=
  (G.isSiteMorphism_iff_coverPreserving_and_isCoveringFlat J K).mpr ⟨hG, inferInstance⟩

/-- Every site morphism is cover-preserving. -/
theorem Functor.IsSiteMorphism.coverPreserving (G : C ⥤ D)
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) [G.IsSiteMorphism J K] :
    CoverPreserving J K G :=
  CoverPreserving.of_isContinuous G J K

namespace Functor

namespace IsSiteMorphism

/-- Every continuous and representably flat functor is a morphism of sites. -/
instance of_representablyFlat (G : C ⥤ D)
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [G.IsContinuous J K] [RepresentablyFlat G] : G.IsSiteMorphism J K where

end IsSiteMorphism

/-- The identity functor on a site `(C, J)` is a morphism of sites. -/
instance isSiteMorphism_id (J : GrothendieckTopology C) : (𝟭 C).IsSiteMorphism J J where

end Functor

/-- Morphisms of sites are closed under composition. -/
theorem Functor.IsSiteMorphism.comp (F : C ⥤ D) (G : D ⥤ E)
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) (L : GrothendieckTopology E)
    [F.IsSiteMorphism J K] [G.IsSiteMorphism K L] : (F ⋙ G).IsSiteMorphism J L :=
  have := Functor.isContinuous_comp F G J K L
  have := Functor.IsCoveringFlat.comp (F := F) (K := K) (CoverPreserving.of_isContinuous G K L)
  ⟨⟩

/-- Morphisms of sites are invariant under natural isomorphism of functors. -/
theorem Functor.IsSiteMorphism.of_iso {G₁ G₂ : C ⥤ D} (e : G₁ ≅ G₂)
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [G₁.IsSiteMorphism J K] : G₂.IsSiteMorphism J K :=
  have := Functor.isContinuous_of_iso e J K
  have := Functor.IsCoveringFlat.of_iso e (K := K)
  ⟨⟩

/-- Two naturally isomorphic functors are simultaneously morphisms of sites. -/
theorem Functor.IsSiteMorphism.iff_of_iso {G₁ G₂ : C ⥤ D} (e : G₁ ≅ G₂)
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) :
    G₁.IsSiteMorphism J K ↔ G₂.IsSiteMorphism J K :=
  ⟨fun _ ↦ .of_iso e, fun _ ↦ .of_iso e.symm⟩

/-- Over the trivial Grothendieck topology on the target, a functor `G : C ⥤ D` is a morphism of
sites `(D, trivial D) → (C, J)` if and only if `G` is cover-preserving into `trivial D` and
representably flat. -/
theorem Functor.isSiteMorphism_trivial_iff (G : C ⥤ D) (J : GrothendieckTopology C) :
    G.IsSiteMorphism J (GrothendieckTopology.trivial D) ↔
      CoverPreserving J (GrothendieckTopology.trivial D) G ∧ RepresentablyFlat G := by
  rw [G.isSiteMorphism_iff_coverPreserving_and_isCoveringFlat,
    G.isCoveringFlat_trivial_iff_representablyFlat]

end ContinuityAndSiteMorphisms

end CategoryTheory
