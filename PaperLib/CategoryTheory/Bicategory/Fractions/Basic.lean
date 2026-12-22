module

public import PaperLib.CategoryTheory.Bicategory.Homotopy
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.MorphismProperty.Basic

import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Bicategories of Fractions and Cofinal Subclasses

This module develops Pronk's bicategorical calculus of fractions (`HasBicategoryOfFractions`),
local essential smallness for bicategories (`LocallyEssentiallySmall`), cofinal and locally small
cofinal subclasses of `1`-morphisms (`IsCofinalIn`, `IsLocallySmallClass`,
`IsLocallySmallCofinalIn`), and the hom-categories `Fraction W x y` of the bicategory of fractions
`B[W⁻¹]`.

## Main declarations

- `CategoryTheory.Bicategory.LocallyEssentiallySmall`: predicate on a bicategory `B` asserting that
  every hom-category `x ⟶ y` is `w'`-essentially small, with `locallyEssentiallySmall_iff` and
  `instEssentiallySmallHom`.
- `CategoryTheory.Bicategory.IsCofinalIn`: cofinality `IsCofinalIn A' A` of a subclass `A'` inside
  `A`, with reflexivity `IsCofinalIn.refl` and transitivity `IsCofinalIn.trans`.
- `CategoryTheory.Bicategory.IsLocallySmallClass`,
  `CategoryTheory.Bicategory.IsLocallySmallCofinalIn`: local smallness of target-fixed slices and
  locally small cofinal subclasses, with `IsLocallySmallCofinalIn.trans_isCofinalIn`.
- `CategoryTheory.Bicategory.HasBicategoryOfFractions`: Pronk's axioms BF1–BF4 for a class
  `W : MorphismProperty B` of `1`-morphisms, with `HasBicategoryOfFractions.id_mem`.
- `CategoryTheory.Bicategory.Fraction`, `CategoryTheory.Bicategory.TwoCellRep`,
  `CategoryTheory.Bicategory.TwoCellRel`, `CategoryTheory.Bicategory.TwoCell`,
  `CategoryTheory.Bicategory.instCategoryFraction`,
  `CategoryTheory.Bicategory.Fraction.isoOfPrecomp`:
  `1`-morphisms, `2`-cell representatives, Pronk's equivalence relation, the hom-category structure
  on `Fraction W x y`, and precomposition isomorphism of fractions.

## References

* David Michael Roberts, *On certain 2-categories admitting localisation by bicategories of
  fractions*, arXiv:1402.7108 (2014) (source licensed under CC-PDDC).
-/

@[expose] public section

namespace CategoryTheory

open Category Bicategory

namespace Bicategory

universe w' w v u

/-! ### 1. Local Essential Smallness and Cofinal Classes -/

section SmallnessAndCofinality

/-- A bicategory `B` is `w'`-locally essentially small if every hom-category `x ⟶ y` is
`w'`-essentially small. -/
@[univ_out_params, pp_with_univ]
class LocallyEssentiallySmall (B : Type u) [Bicategory.{w, v} B] : Prop where
  /-- Every hom-category `x ⟶ y` is `w'`-essentially small. -/
  essentiallySmall_hom : ∀ x y : B, EssentiallySmall.{w'} (x ⟶ y)

/-- A bicategory `B` is `w'`-locally essentially small if and only if each hom-category `x ⟶ y`
is `w'`-essentially small. -/
@[simp, grind =]
theorem locallyEssentiallySmall_iff {B : Type u} [Bicategory.{w, v} B] :
    LocallyEssentiallySmall.{w'} B ↔ ∀ x y : B, EssentiallySmall.{w'} (x ⟶ y) :=
  ⟨fun h ↦ h.essentiallySmall_hom, fun h ↦ ⟨h⟩⟩

/-- Every hom-category `x ⟶ y` of a `w'`-locally essentially small bicategory is
`w'`-essentially small. -/
instance instEssentiallySmallHom {B : Type u} [Bicategory.{w, v} B]
    [LocallyEssentiallySmall.{w'} B] (x y : B) : EssentiallySmall.{w'} (x ⟶ y) :=
  LocallyEssentiallySmall.essentiallySmall_hom x y

/-- Every bicategory `[Bicategory.{w, v} B]` is `(max w' w v)`-locally essentially small. -/
theorem locallyEssentiallySmall_self (B : Type u) [Bicategory.{w, v} B] :
    LocallyEssentiallySmall.{max w' w v} B :=
  ⟨fun x y ↦ essentiallySmallSelf.{w'} (x ⟶ y)⟩

variable {B : Type u} [Bicategory.{w, v} B]

/-- A class `A'` of `1`-morphisms is cofinal in `A` if `A' ≤ A` and every `f : x ⟶ y` in `A`
admits a `g : z ⟶ y` in `A'` and `s : z ⟶ x` with `s ≫ f ≅ g`. -/
def IsCofinalIn (A' A : MorphismProperty B) : Prop :=
  A' ≤ A ∧
    ∀ ⦃x y : B⦄ (f : x ⟶ y), A f →
      ∃ (z : B) (g : z ⟶ y) (s : z ⟶ x), A' g ∧ Nonempty (s ≫ f ≅ g)

/-- Definitional unfolding of `IsCofinalIn A' A`. -/
theorem isCofinalIn_def (A' A : MorphismProperty B) :
    IsCofinalIn A' A =
      (A' ≤ A ∧
        ∀ ⦃x y : B⦄ (f : x ⟶ y), A f →
          ∃ (z : B) (g : z ⟶ y) (s : z ⟶ x), A' g ∧ Nonempty (s ≫ f ≅ g)) :=
  rfl

/-- Characterization of `IsCofinalIn A' A`. -/
@[simp, grind =]
theorem isCofinalIn_iff (A' A : MorphismProperty B) :
    IsCofinalIn A' A ↔
      A' ≤ A ∧
        ∀ ⦃x y : B⦄ (f : x ⟶ y), A f →
          ∃ (z : B) (g : z ⟶ y) (s : z ⟶ x), A' g ∧ Nonempty (s ≫ f ≅ g) :=
  Iff.rfl

/-- Every morphism class `A` is cofinal in itself. -/
theorem IsCofinalIn.refl (A : MorphismProperty B) : IsCofinalIn A A :=
  ⟨le_rfl, fun x _ f hf ↦ ⟨x, f, 𝟙 x, hf, ⟨λ_ f⟩⟩⟩

/-- Cofinality of morphism classes is transitive. -/
theorem IsCofinalIn.trans {A'' A' A : MorphismProperty B}
    (h₁ : IsCofinalIn A'' A') (h₂ : IsCofinalIn A' A) : IsCofinalIn A'' A := by
  refine ⟨h₁.1.trans h₂.1, fun x y f hf ↦ ?_⟩
  obtain ⟨z₁, g₁, s₁, hg₁, ⟨e₁⟩⟩ := h₂.2 f hf
  obtain ⟨z₂, g₂, s₂, hg₂, ⟨e₂⟩⟩ := h₁.2 g₁ hg₁
  exact ⟨z₂, g₂, s₂ ≫ s₁, hg₂, ⟨α_ s₂ s₁ f ≪≫ whiskerLeftIso s₂ e₁ ≪≫ e₂⟩⟩

/-- A morphism class `A' : MorphismProperty B` is `w'`-locally small if for each target `y : B`,
the type of `A'`-morphisms with codomain `y` is `w'`-small. -/
def IsLocallySmallClass (A' : MorphismProperty B) : Prop :=
  ∀ y : B, Small.{w'} (Σ z : B, { g : z ⟶ y // A' g })

/-- A morphism class `A'` is a `w'`-locally small cofinal subclass of `A` if `IsCofinalIn A' A`
and `IsLocallySmallClass.{w'} A'`. -/
def IsLocallySmallCofinalIn (A' A : MorphismProperty B) : Prop :=
  IsCofinalIn A' A ∧ IsLocallySmallClass.{w'} A'

end SmallnessAndCofinality

section LocalSmallnessLemmas

variable {B : Type u} [Bicategory.{w, v} B]

/-- Definitional unfolding of `IsLocallySmallClass.{w'} A'`. -/
theorem isLocallySmallClass_def (A' : MorphismProperty B) :
    IsLocallySmallClass.{w'} A' = ∀ y : B, Small.{w'} (Σ z : B, { g : z ⟶ y // A' g }) :=
  rfl

/-- Characterization of `IsLocallySmallClass.{w'} A'`. -/
@[simp, grind =]
theorem isLocallySmallClass_iff (A' : MorphismProperty B) :
    IsLocallySmallClass.{w'} A' ↔ ∀ y : B, Small.{w'} (Σ z : B, { g : z ⟶ y // A' g }) :=
  Iff.rfl

/-- Local smallness of a morphism class is downward closed under inclusion. -/
theorem IsLocallySmallClass.mono {A'' A' : MorphismProperty B} (hle : A'' ≤ A')
    (h : IsLocallySmallClass.{w'} A') : IsLocallySmallClass.{w'} A'' := by
  intro y
  have : Small.{w'} (Σ z : B, { g : z ⟶ y // A' g }) := h y
  refine small_of_injective (f := fun p : Σ z : B, { g : z ⟶ y // A'' g } ↦
    (⟨p.1, ⟨p.2.val, hle _ p.2.property⟩⟩ : Σ z : B, { g : z ⟶ y // A' g })) ?_
  rintro ⟨z₁, ⟨g₁, hg₁⟩⟩ ⟨z₂, ⟨g₂, hg₂⟩⟩ heq
  cases heq
  rfl

/-- Definitional unfolding of `IsLocallySmallCofinalIn.{w'} A' A`. -/
theorem isLocallySmallCofinalIn_def (A' A : MorphismProperty B) :
    IsLocallySmallCofinalIn.{w'} A' A = (IsCofinalIn A' A ∧ IsLocallySmallClass.{w'} A') :=
  rfl

/-- Characterization of `IsLocallySmallCofinalIn.{w'} A' A`. -/
@[simp, grind =]
theorem isLocallySmallCofinalIn_iff (A' A : MorphismProperty B) :
    IsLocallySmallCofinalIn.{w'} A' A ↔ IsCofinalIn A' A ∧ IsLocallySmallClass.{w'} A' :=
  Iff.rfl

/-- A `w'`-locally small cofinal subclass of `A'` remains `w'`-locally small cofinal in any larger
class `A` in which `A'` is cofinal. -/
theorem IsLocallySmallCofinalIn.trans_isCofinalIn {A'' A' A : MorphismProperty B}
    (h₁ : IsLocallySmallCofinalIn.{w'} A'' A') (h₂ : IsCofinalIn A' A) :
    IsLocallySmallCofinalIn.{w'} A'' A :=
  ⟨h₁.1.trans h₂, h₁.2⟩

end LocalSmallnessLemmas

/-! ### 2. Pronk's Axioms for a Bicategory of Fractions -/

section HasBicategoryOfFractions

variable {B : Type u} [Bicategory.{w, v} B]

/-- Pronk's axioms BF1–BF4 for a class `W : MorphismProperty B` of `1`-morphisms to admit a
bicategory of fractions `B[W⁻¹]`. -/
class HasBicategoryOfFractions (W : MorphismProperty B) : Prop where
  /-- BF1: `W` contains all internal equivalences. -/
  bf1 : ∀ ⦃x y : B⦄ (f : x ⟶ y), IsEquivalence f → W f
  /-- BF2 (composition): `W` is closed under horizontal composition. -/
  bf2_comp : ∀ ⦃x y z : B⦄ {f : x ⟶ y} {g : y ⟶ z}, W f → W g → W (f ≫ g)
  /-- BF2 (isomorphism): `W` is closed under `2`-isomorphism. -/
  bf2_iso : ∀ ⦃x y : B⦄ {f g : x ⟶ y}, W f → Nonempty (f ≅ g) → W g
  /-- BF3: Every cospan with one leg in `W` completes to a `2`-commutative square whose opposite
  leg lies in `W`. -/
  bf3 : ∀ ⦃a' a c : B⦄ (w : a' ⟶ a) (f : c ⟶ a), W w →
    ∃ (p : B) (v : p ⟶ c) (g : p ⟶ a'), W v ∧ Nonempty (g ≫ w ≅ v ≫ f)
  /-- BF4: `2`-morphisms postcomposed with `w ∈ W` lift up to precomposition with `v ∈ W`,
  preserving invertibility and agreeing uniquely up to further precomposition and `2`-isomorphism.
-/
  bf4 : ∀ ⦃x y z : B⦄ (f g : x ⟶ y) (w : y ⟶ z) (_ : W w) (α : f ≫ w ⟶ g ≫ w),
    ∃ (t : B) (v : t ⟶ x) (β : v ≫ f ⟶ v ≫ g),
      W v ∧ (v ◁ α) = (α_ v f w).inv ≫ (β ▷ w) ≫ (α_ v g w).hom ∧
      (IsIso α → IsIso β) ∧
      ∀ ⦃t' : B⦄ (v' : t' ⟶ x) (β' : v' ≫ f ⟶ v' ≫ g), W v' →
        (v' ◁ α) = (α_ v' f w).inv ≫ (β' ▷ w) ≫ (α_ v' g w).hom →
        ∃ (r : B) (u : r ⟶ t) (u' : r ⟶ t') (ε : u ≫ v ≅ u' ≫ v'),
          W (u ≫ v) ∧ W (u' ≫ v') ∧
          (α_ u v f).hom ≫ (u ◁ β) ≫ (α_ u v g).inv ≫ (ε.hom ▷ g) =
            (ε.hom ▷ f) ≫ (α_ u' v' f).hom ≫ (u' ◁ β') ≫ (α_ u' v' g).inv

namespace HasBicategoryOfFractions

/-- Every identity `1`-morphism belongs to a class admitting a bicategory of fractions. -/
theorem id_mem (W : MorphismProperty B) [HasBicategoryOfFractions W] (x : B) : W (𝟙 x) :=
  bf1 (𝟙 x) (isEquivalence_id x)

/-- Membership in `W` is invariant under `2`-isomorphism when `[HasBicategoryOfFractions W]`. -/
theorem iso_iff {W : MorphismProperty B} [HasBicategoryOfFractions W]
    {x y : B} {f g : x ⟶ y} (e : f ≅ g) : W f ↔ W g :=
  ⟨fun hf ↦ bf2_iso hf ⟨e⟩, fun hg ↦ bf2_iso hg ⟨e.symm⟩⟩

/-- Lifting a cospan `(a₁, a₂)` over `w ∈ W` (with `W (a₁ ≫ w)`) to a `2`-commutative span
`(u₁, u₂)` with `W u₂` and `u₁ ≫ a₁ ≅ u₂ ≫ a₂`. -/
theorem exists_cospan_iso {W : MorphismProperty B} [HasBicategoryOfFractions W]
    {a' a x₁ x₂ : B} {w : a' ⟶ a} (hw : W w) (a₁ : x₁ ⟶ a') (a₂ : x₂ ⟶ a')
    (ha₁ : W (a₁ ≫ w)) :
    ∃ (p : B) (u₁ : p ⟶ x₁) (u₂ : p ⟶ x₂), W u₂ ∧ Nonempty (u₁ ≫ a₁ ≅ u₂ ≫ a₂) := by
  obtain ⟨p₀, v₂, v₁, hv₂, ⟨θ⟩⟩ := bf3 (a₁ ≫ w) (a₂ ≫ w) ha₁
  let θ' : (v₁ ≫ a₁) ≫ w ≅ (v₂ ≫ a₂) ≫ w := α_ v₁ a₁ w ≪≫ θ ≪≫ (α_ v₂ a₂ w).symm
  obtain ⟨p, m, β, hm, -, hβiso, -⟩ := bf4 (v₁ ≫ a₁) (v₂ ≫ a₂) w hw θ'.hom
  have : IsIso β := hβiso θ'.isIso_hom
  exact ⟨p, m ≫ v₁, m ≫ v₂, bf2_comp hm hv₂,
    ⟨α_ m v₁ a₁ ≪≫ asIso β ≪≫ (α_ m v₂ a₂).symm⟩⟩

end HasBicategoryOfFractions

end HasBicategoryOfFractions

/-! ### 3. Hom-Categories of the Bicategory of Fractions -/

section HomCategories

variable {B : Type u} [Bicategory.{w, v} B]

/-- A `1`-morphism from `x` to `y` in Pronk's bicategory of fractions `B[W⁻¹]`, represented by a
span `x ←w— u —f→ y` with `W w`. -/
structure Fraction (W : MorphismProperty B) (x y : B) where
  /-- The apex object of the fraction span. -/
  u : B
  /-- The backward leg `u ⟶ x`. -/
  w : u ⟶ x
  /-- The forward leg `u ⟶ y`. -/
  f : u ⟶ y
  /-- Witness that the backward leg belongs to `W`. -/
  hw : W w

/-- A representative diagram for a `2`-cell `F₁ ⟶ F₂` between fractions from `x` to `y`. -/
structure TwoCellRep {W : MorphismProperty B} {x y : B} (F₁ F₂ : Fraction W x y) where
  /-- The apex object of the comparison span. -/
  v : B
  /-- The projection `v ⟶ F₁.u`. -/
  p₁ : v ⟶ F₁.u
  /-- The projection `v ⟶ F₂.u`. -/
  p₂ : v ⟶ F₂.u
  /-- Witness that `p₁ ≫ F₁.w ∈ W`. -/
  hp₁ : W (p₁ ≫ F₁.w)
  /-- Witness that `p₂ ≫ F₂.w ∈ W`. -/
  hp₂ : W (p₂ ≫ F₂.w)
  /-- Invertible `2`-cell witnessing `p₁ ≫ F₁.w ≅ p₂ ≫ F₂.w`. -/
  α : p₁ ≫ F₁.w ≅ p₂ ≫ F₂.w
  /-- Forward `2`-cell `p₁ ≫ F₁.f ⟶ p₂ ≫ F₂.f`. -/
  β : p₁ ≫ F₁.f ⟶ p₂ ≫ F₂.f

/-- Pronk's equivalence relation on `TwoCellRep F₁ F₂`. -/
def TwoCellRel {W : MorphismProperty B} {x y : B} {F₁ F₂ : Fraction W x y}
    (r r' : TwoCellRep F₁ F₂) : Prop :=
  ∃ (t : B) (q : t ⟶ r.v) (q' : t ⟶ r'.v)
    (γ₁ : q' ≫ r'.p₁ ≅ q ≫ r.p₁) (γ₂ : q ≫ r.p₂ ≅ q' ≫ r'.p₂),
    W (q ≫ (r.p₁ ≫ F₁.w)) ∧ W (q' ≫ (r'.p₁ ≫ F₁.w)) ∧
      q' ◁ r'.α.hom =
        (α_ q' r'.p₁ F₁.w).inv ≫ γ₁.hom ▷ F₁.w ≫ (α_ q r.p₁ F₁.w).hom ≫
          q ◁ r.α.hom ≫ (α_ q r.p₂ F₂.w).inv ≫ γ₂.hom ▷ F₂.w ≫ (α_ q' r'.p₂ F₂.w).hom ∧
      q' ◁ r'.β =
        (α_ q' r'.p₁ F₁.f).inv ≫ γ₁.hom ▷ F₁.f ≫ (α_ q r.p₁ F₁.f).hom ≫
          q ◁ r.β ≫ (α_ q r.p₂ F₂.f).inv ≫ γ₂.hom ▷ F₂.f ≫ (α_ q' r'.p₂ F₂.f).hom

/-- Definitional unfolding of `TwoCellRel r r'`. -/
theorem twoCellRel_def {W : MorphismProperty B} {x y : B} {F₁ F₂ : Fraction W x y}
    (r r' : TwoCellRep F₁ F₂) :
    TwoCellRel r r' =
      (∃ (t : B) (q : t ⟶ r.v) (q' : t ⟶ r'.v)
        (γ₁ : q' ≫ r'.p₁ ≅ q ≫ r.p₁) (γ₂ : q ≫ r.p₂ ≅ q' ≫ r'.p₂),
        W (q ≫ (r.p₁ ≫ F₁.w)) ∧ W (q' ≫ (r'.p₁ ≫ F₁.w)) ∧
          q' ◁ r'.α.hom =
            (α_ q' r'.p₁ F₁.w).inv ≫ γ₁.hom ▷ F₁.w ≫ (α_ q r.p₁ F₁.w).hom ≫
              q ◁ r.α.hom ≫ (α_ q r.p₂ F₂.w).inv ≫ γ₂.hom ▷ F₂.w ≫
              (α_ q' r'.p₂ F₂.w).hom ∧
          q' ◁ r'.β =
            (α_ q' r'.p₁ F₁.f).inv ≫ γ₁.hom ▷ F₁.f ≫ (α_ q r.p₁ F₁.f).hom ≫
              q ◁ r.β ≫ (α_ q r.p₂ F₂.f).inv ≫ γ₂.hom ▷ F₂.f ≫
              (α_ q' r'.p₂ F₂.f).hom) :=
  rfl

/-- Characterization of `TwoCellRel r r'`. -/
theorem twoCellRel_iff {W : MorphismProperty B} {x y : B} {F₁ F₂ : Fraction W x y}
    (r r' : TwoCellRep F₁ F₂) :
    TwoCellRel r r' ↔
      ∃ (t : B) (q : t ⟶ r.v) (q' : t ⟶ r'.v)
        (γ₁ : q' ≫ r'.p₁ ≅ q ≫ r.p₁) (γ₂ : q ≫ r.p₂ ≅ q' ≫ r'.p₂),
        W (q ≫ (r.p₁ ≫ F₁.w)) ∧ W (q' ≫ (r'.p₁ ≫ F₁.w)) ∧
          q' ◁ r'.α.hom =
            (α_ q' r'.p₁ F₁.w).inv ≫ γ₁.hom ▷ F₁.w ≫ (α_ q r.p₁ F₁.w).hom ≫
              q ◁ r.α.hom ≫ (α_ q r.p₂ F₂.w).inv ≫ γ₂.hom ▷ F₂.w ≫
              (α_ q' r'.p₂ F₂.w).hom ∧
          q' ◁ r'.β =
            (α_ q' r'.p₁ F₁.f).inv ≫ γ₁.hom ▷ F₁.f ≫ (α_ q r.p₁ F₁.f).hom ≫
              q ◁ r.β ≫ (α_ q r.p₂ F₂.f).inv ≫ γ₂.hom ▷ F₂.f ≫
              (α_ q' r'.p₂ F₂.f).hom :=
  Iff.rfl

private def pasteCell {a₁ a₂ v v' t z : B}
    {p₁ : v ⟶ a₁} {p₂ : v ⟶ a₂} {p'₁ : v' ⟶ a₁} {p'₂ : v' ⟶ a₂}
    {g₁ : a₁ ⟶ z} {g₂ : a₂ ⟶ z}
    (q : t ⟶ v) (q' : t ⟶ v')
    (γ₁ : q' ≫ p'₁ ≅ q ≫ p₁) (γ₂ : q ≫ p₂ ≅ q' ≫ p'₂)
    (φ : p₁ ≫ g₁ ⟶ p₂ ≫ g₂) :
    q' ≫ (p'₁ ≫ g₁) ⟶ q' ≫ (p'₂ ≫ g₂) :=
  (α_ q' p'₁ g₁).inv ≫ γ₁.hom ▷ g₁ ≫ (α_ q p₁ g₁).hom ≫
    q ◁ φ ≫ (α_ q p₂ g₂).inv ≫ γ₂.hom ▷ g₂ ≫ (α_ q' p'₂ g₂).hom

private lemma pasteCell_symm {a₁ a₂ v v' t z : B}
    {p₁ : v ⟶ a₁} {p₂ : v ⟶ a₂} {p'₁ : v' ⟶ a₁} {p'₂ : v' ⟶ a₂}
    {g₁ : a₁ ⟶ z} {g₂ : a₂ ⟶ z}
    {q : t ⟶ v} {q' : t ⟶ v'}
    {γ₁ : q' ≫ p'₁ ≅ q ≫ p₁} {γ₂ : q ≫ p₂ ≅ q' ≫ p'₂}
    {φ : p₁ ≫ g₁ ⟶ p₂ ≫ g₂} {φ' : p'₁ ≫ g₁ ⟶ p'₂ ≫ g₂}
    (h : q' ◁ φ' = pasteCell q q' γ₁ γ₂ φ) :
    q ◁ φ = pasteCell q' q γ₁.symm γ₂.symm φ' := by
  dsimp [pasteCell] at h ⊢
  rw [h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc,
    hom_inv_whiskerRight_assoc, Iso.hom_inv_id_assoc]
  bicategory

private lemma pasteCell_conj {a₁ a₂ v v' t s z : B}
    {p₁ : v ⟶ a₁} {p₂ : v ⟶ a₂} {p'₁ : v' ⟶ a₁} {p'₂ : v' ⟶ a₂}
    {g₁ : a₁ ⟶ z} {g₂ : a₂ ⟶ z}
    {q : t ⟶ v} {q' : t ⟶ v'} {w : s ⟶ t} {a : s ⟶ v} {b : s ⟶ v'}
    (ψ₁ : a ≅ w ≫ q) (ψ₂ : w ≫ q' ≅ b)
    {γ₁ : q' ≫ p'₁ ≅ q ≫ p₁} {γ₂ : q ≫ p₂ ≅ q' ≫ p'₂}
    {φ : p₁ ≫ g₁ ⟶ p₂ ≫ g₂} {φ' : p'₁ ≫ g₁ ⟶ p'₂ ≫ g₂}
    (h : q' ◁ φ' = pasteCell q q' γ₁ γ₂ φ) :
    b ◁ φ' =
      pasteCell a b
        (whiskerRightIso ψ₂.symm p'₁ ≪≫ α_ w q' p'₁ ≪≫ whiskerLeftIso w γ₁ ≪≫
          (α_ w q p₁).symm ≪≫ whiskerRightIso ψ₁.symm p₁)
        (whiskerRightIso ψ₁ p₂ ≪≫ α_ w q p₂ ≪≫ whiskerLeftIso w γ₂ ≪≫
          (α_ w q' p'₂).symm ≪≫ whiskerRightIso ψ₂ p'₂)
        φ := by
  have hx₁ : (ψ₂.inv ▷ (p'₁ ≫ g₁)) ≫ (w ≫ q') ◁ φ' ≫ (ψ₂.hom ▷ (p'₂ ≫ g₂)) = b ◁ φ' := by
    rw [← whisker_exchange_assoc]
    simp
  have hx₂ : (ψ₁.inv ▷ (p₁ ≫ g₁)) ≫ a ◁ φ ≫ (ψ₁.hom ▷ (p₂ ≫ g₂)) = (w ≫ q) ◁ φ := by
    rw [← whisker_exchange_assoc]
    simp
  have hwq : w ◁ q ◁ φ = (α_ w q (p₁ ≫ g₁)).inv ≫ (w ≫ q) ◁ φ ≫ (α_ w q (p₂ ≫ g₂)).hom := by
    simp
  rw [← hx₁, comp_whiskerLeft, h]
  dsimp [pasteCell]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [hwq, ← hx₂]
  simp only [comp_whiskerRight, whiskerRight_comp, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, Category.assoc]
  bicategory

private lemma pasteCell_trans {a₁ a₂ v₁ v₂ v₃ t₁ t₂ p z : B}
    {p₁ : v₁ ⟶ a₁} {p₂ : v₁ ⟶ a₂}
    {r₁ : v₂ ⟶ a₁} {r₂ : v₂ ⟶ a₂}
    {s₁ : v₃ ⟶ a₁} {s₂ : v₃ ⟶ a₂}
    {g₁ : a₁ ⟶ z} {g₂ : a₂ ⟶ z}
    {q₁ : t₁ ⟶ v₁} {q₂ : t₁ ⟶ v₂} {k₂ : t₂ ⟶ v₂} {k₃ : t₂ ⟶ v₃}
    {γ₁ : q₂ ≫ r₁ ≅ q₁ ≫ p₁} {γ₂ : q₁ ≫ p₂ ≅ q₂ ≫ r₂}
    {δ₁ : k₃ ≫ s₁ ≅ k₂ ≫ r₁} {δ₂ : k₂ ≫ r₂ ≅ k₃ ≫ s₂}
    {n₁ : p ⟶ t₁} {n₂ : p ⟶ t₂} (ζ : n₁ ≫ q₂ ≅ n₂ ≫ k₂)
    {φ₁ : p₁ ≫ g₁ ⟶ p₂ ≫ g₂} {φ₂ : r₁ ≫ g₁ ⟶ r₂ ≫ g₂} {φ₃ : s₁ ≫ g₁ ⟶ s₂ ≫ g₂}
    (h₁ : q₂ ◁ φ₂ = pasteCell q₁ q₂ γ₁ γ₂ φ₁)
    (h₂ : k₃ ◁ φ₃ = pasteCell k₂ k₃ δ₁ δ₂ φ₂) :
    (n₂ ≫ k₃) ◁ φ₃ =
      pasteCell (n₁ ≫ q₁) (n₂ ≫ k₃)
        (α_ n₂ k₃ s₁ ≪≫ whiskerLeftIso n₂ δ₁ ≪≫ (α_ n₂ k₂ r₁).symm ≪≫
          whiskerRightIso ζ.symm r₁ ≪≫ α_ n₁ q₂ r₁ ≪≫ whiskerLeftIso n₁ γ₁ ≪≫
          (α_ n₁ q₁ p₁).symm)
        (α_ n₁ q₁ p₂ ≪≫ whiskerLeftIso n₁ γ₂ ≪≫ (α_ n₁ q₂ r₂).symm ≪≫
          whiskerRightIso ζ r₂ ≪≫ α_ n₂ k₂ r₂ ≪≫ whiskerLeftIso n₂ δ₂ ≪≫
          (α_ n₂ k₃ s₂).symm)
        φ₁ := by
  have h2' := pasteCell_conj ζ (Iso.refl (n₂ ≫ k₃)) h₂
  have h1' := pasteCell_conj (Iso.refl (n₁ ≫ q₁)) (Iso.refl (n₁ ≫ q₂)) h₁
  rw [h2']
  dsimp [pasteCell]
  rw [h1']
  dsimp [pasteCell]
  simp only [whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Iso.symm_hom,
    comp_whiskerRight, Category.assoc]
  bicategory

private lemma equalizer_of_whiskerRight {W : MorphismProperty B} [HasBicategoryOfFractions W]
    {x y z : B} {f g : x ⟶ y} {w : y ⟶ z} (hw : W w)
    (α₁ α₂ : f ⟶ g) (h : α₁ ▷ w = α₂ ▷ w) :
    ∃ (r : B) (d₁ d₂ : r ⟶ x) (ε : d₁ ≅ d₂), W d₁ ∧ W d₂ ∧
      (d₁ ◁ α₁) ≫ (ε.hom ▷ g) = (ε.hom ▷ f) ≫ (d₂ ◁ α₂) := by
  obtain ⟨t, v, β, hv, -, -, huniq⟩ :=
    HasBicategoryOfFractions.bf4 f g w hw (α₁ ▷ w)
  have hid : W (𝟙 x) := HasBicategoryOfFractions.id_mem W x
  let β₁ : 𝟙 x ≫ f ⟶ 𝟙 x ≫ g := (λ_ f).hom ≫ α₁ ≫ (λ_ g).inv
  let β₂ : 𝟙 x ≫ f ⟶ 𝟙 x ≫ g := (λ_ f).hom ≫ α₂ ≫ (λ_ g).inv
  have hβ₁ : (𝟙 x ◁ (α₁ ▷ w)) = (α_ (𝟙 x) f w).inv ≫ (β₁ ▷ w) ≫ (α_ (𝟙 x) g w).hom := by
    dsimp [β₁]; simp only [comp_whiskerRight, id_whiskerLeft, Category.assoc]; bicategory
  have hβ₂ : (𝟙 x ◁ (α₁ ▷ w)) = (α_ (𝟙 x) f w).inv ≫ (β₂ ▷ w) ≫ (α_ (𝟙 x) g w).hom := by
    rw [h]; dsimp [β₂]; simp only [comp_whiskerRight, id_whiskerLeft, Category.assoc]; bicategory
  obtain ⟨r₁, u₁, u'₁, ε₁, hu₁v, hu'₁, heq₁⟩ := huniq (𝟙 x) β₁ hid hβ₁
  obtain ⟨r₂, u₂, u'₂, ε₂, hu₂v, hu'₂, heq₂⟩ := huniq (𝟙 x) β₂ hid hβ₂
  obtain ⟨r, k₁, k₂, hk₂, ⟨ζ⟩⟩ := HasBicategoryOfFractions.exists_cospan_iso hv u₁ u₂ hu₁v
  have hu'₁_w : W u'₁ := HasBicategoryOfFractions.bf2_iso hu'₁ ⟨ρ_ u'₁⟩
  have hu'₂_w : W u'₂ := HasBicategoryOfFractions.bf2_iso hu'₂ ⟨ρ_ u'₂⟩
  let δ₁ : u₁ ≫ v ≅ u'₁ := ε₁ ≪≫ ρ_ u'₁
  let δ₂ : u₂ ≫ v ≅ u'₂ := ε₂ ≪≫ ρ_ u'₂
  let d₁ : r ⟶ x := k₁ ≫ u'₁
  let d₂ : r ⟶ x := k₂ ≫ u'₂
  let ε : d₁ ≅ d₂ :=
    whiskerLeftIso k₁ δ₁.symm ≪≫ (α_ k₁ u₁ v).symm ≪≫ whiskerRightIso ζ v ≪≫
      α_ k₂ u₂ v ≪≫ whiskerLeftIso k₂ δ₂
  have hd₂ : W d₂ := HasBicategoryOfFractions.bf2_comp hk₂ hu'₂_w
  have hd₁ : W d₁ := HasBicategoryOfFractions.bf2_iso hd₂ ⟨ε.symm⟩
  refine ⟨r, d₁, d₂, ε, hd₁, hd₂, ?_⟩
  have hα_of {u_r : B} {u : u_r ⟶ t} {u' : u_r ⟶ x} (ε₀ : u ≫ v ≅ u' ≫ 𝟙 x)
      {α₀ : f ⟶ g} {β₀ : 𝟙 x ≫ f ⟶ 𝟙 x ≫ g} (hβ₀ : β₀ = (λ_ f).hom ≫ α₀ ≫ (λ_ g).inv)
      (heq₀ : (α_ u v f).hom ≫ u ◁ β ≫ (α_ u v g).inv ≫ ε₀.hom ▷ g =
        ε₀.hom ▷ f ≫ (α_ u' (𝟙 x) f).hom ≫ u' ◁ β₀ ≫ (α_ u' (𝟙 x) g).inv) :
      u' ◁ α₀ = ((ε₀ ≪≫ ρ_ u').inv ▷ f) ≫ (α_ u v f).hom ≫ (u ◁ β) ≫
        (α_ u v g).inv ≫ ((ε₀ ≪≫ ρ_ u').hom ▷ g) := by
    rw [← cancel_epi ((ρ_ u').hom ▷ f), ← cancel_mono ((ρ_ u').inv ▷ g)]
    have hl : ((ρ_ u').hom ▷ f ≫ u' ◁ α₀) ≫ (ρ_ u').inv ▷ g =
        (α_ u' (𝟙 x) f).hom ≫ u' ◁ β₀ ≫ (α_ u' (𝟙 x) g).inv := by
      subst hβ₀; simp only [whiskerLeft_comp, Category.assoc]; bicategory
    rw [hl]
    have hr := congrArg (· ≫ (ε₀.inv ▷ g)) heq₀
    have hr' : (ε₀.inv ▷ f) ≫ (α_ u v f).hom ≫ (u ◁ β) ≫ (α_ u v g).inv ≫ (ε₀.hom ▷ g) =
        (α_ u' (𝟙 x) f).hom ≫ u' ◁ β₀ ≫ (α_ u' (𝟙 x) g).inv := by
      rw [← cancel_epi (ε₀.hom ▷ f), ← cancel_mono (ε₀.inv ▷ g)]
      simp only [Category.assoc, hom_inv_whiskerRight_assoc]
      simpa [Category.assoc] using hr
    rw [← hr']
    simp only [Iso.trans_hom, Iso.trans_inv, comp_whiskerRight, Category.assoc,
      hom_inv_whiskerRight_assoc]
    bicategory
  have hα₁ := hα_of ε₁ rfl heq₁
  have hα₂ := hα_of ε₂ rfl heq₂
  have hL_δ₁ : k₁ ◁ (δ₁.hom ▷ g) ≫ (α_ k₁ u'₁ g).inv ≫ (k₁ ◁ δ₁.inv) ▷ g =
      (α_ k₁ (u₁ ≫ v) g).inv := by
    rw [← cancel_epi (α_ k₁ (u₁ ≫ v) g).hom]; simp
  have hR_δ₂ : (k₂ ◁ δ₂.hom) ▷ f ≫ (α_ k₂ u'₂ f).hom ≫ k₂ ◁ (δ₂.inv ▷ f) =
      (α_ k₂ (u₂ ≫ v) f).hom := by
    rw [← cancel_mono (α_ k₂ (u₂ ≫ v) f).inv]; simp
  simp only [δ₁, Iso.trans_hom, Iso.trans_inv, whiskerLeft_comp, comp_whiskerRight,
    Category.assoc] at hL_δ₁
  simp only [δ₂, Iso.trans_hom, Iso.trans_inv, whiskerLeft_comp, comp_whiskerRight,
    Category.assoc] at hR_δ₂
  have hex : k₁ ◁ u₁ ◁ β ≫ k₁ ◁ (α_ u₁ v g).inv ≫ (α_ k₁ (u₁ ≫ v) g).inv ≫
      (α_ k₁ u₁ v).inv ▷ g ≫ (ζ.hom ▷ v) ▷ g =
      (α_ k₁ u₁ (v ≫ f)).inv ≫ (α_ (k₁ ≫ u₁) v f).inv ≫ (ζ.hom ▷ v) ▷ f ≫
        (α_ (k₂ ≫ u₂) v f).hom ≫ (α_ k₂ u₂ (v ≫ f)).hom ≫ k₂ ◁ u₂ ◁ β ≫
        k₂ ◁ (α_ u₂ v g).inv ≫ (α_ k₂ (u₂ ≫ v) g).inv ≫ (α_ k₂ u₂ v).inv ▷ g := by
    have hx : (k₁ ≫ u₁) ◁ β ≫ (α_ (k₁ ≫ u₁) v g).inv ≫ (ζ.hom ▷ v) ▷ g ≫
        (α_ (k₂ ≫ u₂) v g).hom =
        (α_ (k₁ ≫ u₁) v f).inv ≫ (ζ.hom ▷ v) ▷ f ≫ (α_ (k₂ ≫ u₂) v f).hom ≫
          (k₂ ≫ u₂) ◁ β := by
      simpa [whiskerRight_comp, Category.assoc] using whisker_exchange ζ.hom β
    have hst1 : (α_ k₁ u₁ (v ≫ g)).hom ≫ k₁ ◁ (α_ u₁ v g).inv ≫
        (α_ k₁ (u₁ ≫ v) g).inv ≫ (α_ k₁ u₁ v).inv ▷ g =
        (α_ (k₁ ≫ u₁) v g).inv := by bicategory
    have hst2 : (α_ k₂ u₂ (v ≫ g)).hom ≫ k₂ ◁ (α_ u₂ v g).inv ≫
        (α_ k₂ (u₂ ≫ v) g).inv ≫ (α_ k₂ u₂ v).inv ▷ g =
        (α_ (k₂ ≫ u₂) v g).inv := by bicategory
    rw [comp_whiskerLeft_symm k₁ u₁ β, comp_whiskerLeft_symm k₂ u₂ β]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    slice_lhs 3 6 => rw [hst1]
    slice_rhs 6 9 => rw [hst2]
    rw [← cancel_mono (α_ (k₂ ≫ u₂) v g).hom]
    simpa [Category.assoc] using congrArg ((α_ k₁ u₁ (v ≫ f)).inv ≫ ·) hx
  dsimp only [d₁, d₂, ε, δ₁, δ₂]
  rw [comp_whiskerLeft, hα₁, comp_whiskerLeft, hα₂]
  simp only [whiskerLeft_comp, comp_whiskerRight, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% hL_δ₁, reassoc_of% hR_δ₂, reassoc_of% hex]
  bicategory

private lemma lift_iso_eq {W : MorphismProperty B} [HasBicategoryOfFractions W]
    {x z v y : B} {w : v ⟶ y} (hw : W w) {p : z ⟶ v} (hpw : W (p ≫ w))
    {a b : x ⟶ z} (Φ : a ≫ p ≅ b ≫ p) :
    ∃ (r : B) (k₁ k₂ : r ⟶ x) (ε : k₁ ≅ k₂) (ψ : k₂ ≫ a ≅ k₂ ≫ b),
      W k₁ ∧ W k₂ ∧
      (α_ k₁ a p).hom ≫ k₁ ◁ Φ.hom ≫ (α_ k₁ b p).inv ≫ (ε.hom ▷ b) ▷ p =
        (ε.hom ▷ a) ▷ p ≫ ψ.hom ▷ p := by
  let α : a ≫ (p ≫ w) ⟶ b ≫ (p ≫ w) := (α_ a p w).inv ≫ Φ.hom ▷ w ≫ (α_ b p w).hom
  have : IsIso α := by dsimp [α]; infer_instance
  obtain ⟨t, u, ψ₀, hu, hcompat, hψiso, -⟩ :=
    HasBicategoryOfFractions.bf4 a b (p ≫ w) hpw α
  have : IsIso ψ₀ := hψiso inferInstance
  let ψ : u ≫ a ≅ u ≫ b := asIso ψ₀
  let α₁ : (u ≫ a) ≫ p ⟶ (u ≫ b) ≫ p := (α_ u a p).hom ≫ u ◁ Φ.hom ≫ (α_ u b p).inv
  let α₂ : (u ≫ a) ≫ p ⟶ (u ≫ b) ≫ p := ψ.hom ▷ p
  have hα : α₁ ▷ w = α₂ ▷ w := by
    have h1 : u ◁ α = (α_ u a (p ≫ w)).inv ≫ ψ₀ ▷ (p ≫ w) ≫ (α_ u b (p ≫ w)).hom := hcompat
    dsimp [α] at h1
    dsimp [α₁, α₂, ψ]
    rw [← cancel_epi (α_ (u ≫ a) p w).inv, ← cancel_mono (α_ (u ≫ b) p w).hom]
    simp only [whiskerLeft_comp, comp_whiskerRight, whiskerRight_comp, Category.assoc] at h1 ⊢
    rw [← cancel_epi (α_ u a (p ≫ w)).hom, ← cancel_mono (α_ u b (p ≫ w)).inv] at h1
    simpa [Category.assoc] using
      calc
        (α_ (u ≫ a) p w).inv ≫ ((α_ u a p).hom ▷ w ≫ (u ◁ Φ.hom) ▷ w ≫
            (α_ u b p).inv ▷ w) ≫ (α_ (u ≫ b) p w).hom
          = (α_ u a (p ≫ w)).hom ≫ u ◁ (α_ a p w).inv ≫ u ◁ (Φ.hom ▷ w) ≫
              u ◁ (α_ b p w).hom ≫ (α_ u b (p ≫ w)).inv := by
            simp only [whisker_assoc, Category.assoc]; bicategory
        _ = ψ₀ ▷ (p ≫ w) := by simpa [Category.assoc] using h1
        _ = (α_ (u ≫ a) p w).inv ≫ (ψ₀ ▷ p) ▷ w ≫ (α_ (u ≫ b) p w).hom := by simp
  obtain ⟨r, d₁, d₂, ε₀, hd₁, hd₂, heq⟩ := equalizer_of_whiskerRight hw α₁ α₂ hα
  let k₁ : r ⟶ x := d₁ ≫ u
  let k₂ : r ⟶ x := d₂ ≫ u
  let ε : k₁ ≅ k₂ := whiskerRightIso ε₀ u
  let ψ' : k₂ ≫ a ≅ k₂ ≫ b := α_ d₂ u a ≪≫ whiskerLeftIso d₂ ψ ≪≫ (α_ d₂ u b).symm
  refine ⟨r, k₁, k₂, ε, ψ', HasBicategoryOfFractions.bf2_comp hd₁ hu,
    HasBicategoryOfFractions.bf2_comp hd₂ hu, ?_⟩
  simp only [k₁, k₂, ε, ψ', α₁, α₂, ψ, whiskerLeft_comp, comp_whiskerLeft,
    whiskerRightIso_hom, whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, asIso_hom,
    Category.assoc] at heq ⊢
  have hε : ε₀.hom ▷ ((u ≫ b) ≫ p) ≫ (α_ d₂ (u ≫ b) p).inv ≫ ((α_ d₂ u b).inv ▷ p) =
      (α_ d₁ (u ≫ b) p).inv ≫ ((α_ d₁ u b).inv ▷ p) ≫ (ε₀.hom ▷ u) ▷ b ▷ p := by
    rw [associator_inv_naturality_left_assoc]
    simp only [whiskerRight_comp, comp_whiskerRight, Category.assoc]
    bicategory
  have hR : (α_ d₁ u a).hom ▷ p ≫ (α_ d₁ (u ≫ a) p).hom ≫
      ε₀.hom ▷ ((u ≫ a) ≫ p) ≫ d₂ ◁ (ψ₀ ▷ p) ≫
      (α_ d₂ (u ≫ b) p).inv ≫ (α_ d₂ u b).inv ▷ p =
      (ε₀.hom ▷ u) ▷ a ▷ p ≫ ((α_ d₂ u a).hom ≫ d₂ ◁ ψ₀ ≫ (α_ d₂ u b).inv) ▷ p := by
    rw [← associator_naturality_left_assoc]
    simp only [whiskerRight_comp, comp_whiskerRight]
    bicategory
  have hL : (α_ (d₁ ≫ u) a p).hom ≫ (α_ d₁ u (a ≫ p)).hom ≫ d₁ ◁ u ◁ Φ.hom ≫
      (α_ d₁ u (b ≫ p)).inv ≫ (α_ (d₁ ≫ u) b p).inv ≫ (ε₀.hom ▷ u) ▷ b ▷ p =
      (α_ d₁ u a).hom ▷ p ≫ (α_ d₁ (u ≫ a) p).hom ≫ d₁ ◁ (α_ u a p).hom ≫
        d₁ ◁ u ◁ Φ.hom ≫ d₁ ◁ (α_ u b p).inv ≫ ε₀.hom ▷ ((u ≫ b) ≫ p) ≫
        (α_ d₂ (u ≫ b) p).inv ≫ (α_ d₂ u b).inv ▷ p := by
    slice_rhs 6 8 => rw [hε]
    bicategory
  rw [hL, reassoc_of% heq, hR]

/-- Reflexivity of `TwoCellRel`. -/
theorem TwoCellRel.refl {W : MorphismProperty B} [HasBicategoryOfFractions W]
    {x y : B} {F₁ F₂ : Fraction W x y} (r : TwoCellRep F₁ F₂) : TwoCellRel r r := by
  have hw : W (𝟙 r.v ≫ (r.p₁ ≫ F₁.w)) :=
    HasBicategoryOfFractions.bf2_iso r.hp₁ ⟨(λ_ (r.p₁ ≫ F₁.w)).symm⟩
  refine ⟨r.v, 𝟙 r.v, 𝟙 r.v, Iso.refl _, Iso.refl _, hw, hw, ?_, ?_⟩ <;> simp

/-- Symmetry of `TwoCellRel`. -/
theorem TwoCellRel.symm {W : MorphismProperty B}
    {x y : B} {F₁ F₂ : Fraction W x y} {r r' : TwoCellRep F₁ F₂}
    (h : TwoCellRel r r') : TwoCellRel r' r := by
  obtain ⟨t, q, q', γ₁, γ₂, hq, hq', hα, hβ⟩ := h
  exact ⟨t, q', q, γ₁.symm, γ₂.symm, hq', hq, pasteCell_symm hα, pasteCell_symm hβ⟩

/-- Transitivity of `TwoCellRel`. -/
theorem TwoCellRel.trans {W : MorphismProperty B} [HasBicategoryOfFractions W]
    {x y : B} {F₁ F₂ : Fraction W x y} {r₁ r₂ r₃ : TwoCellRep F₁ F₂}
    (h₁₂ : TwoCellRel r₁ r₂) (h₂₃ : TwoCellRel r₂ r₃) : TwoCellRel r₁ r₃ := by
  obtain ⟨t₁, q₁, q₂, γ₁, γ₂, hq₁, hq₂, hα₁, hβ₁⟩ := h₁₂
  obtain ⟨t₂, k₂, k₃, δ₁, δ₂, hk₂, hk₃, hα₂, hβ₂⟩ := h₂₃
  obtain ⟨p, n₁, n₂, hn₂, ⟨ζ⟩⟩ := HasBicategoryOfFractions.exists_cospan_iso r₂.hp₁ q₂ k₂ hq₂
  let m₁ : p ⟶ r₁.v := n₁ ≫ q₁
  let m₃ : p ⟶ r₃.v := n₂ ≫ k₃
  let ε₁ : m₃ ≫ r₃.p₁ ≅ m₁ ≫ r₁.p₁ :=
    α_ n₂ k₃ r₃.p₁ ≪≫ whiskerLeftIso n₂ δ₁ ≪≫ (α_ n₂ k₂ r₂.p₁).symm ≪≫
      whiskerRightIso ζ.symm r₂.p₁ ≪≫ α_ n₁ q₂ r₂.p₁ ≪≫ whiskerLeftIso n₁ γ₁ ≪≫
      (α_ n₁ q₁ r₁.p₁).symm
  let ε₂ : m₁ ≫ r₁.p₂ ≅ m₃ ≫ r₃.p₂ :=
    α_ n₁ q₁ r₁.p₂ ≪≫ whiskerLeftIso n₁ γ₂ ≪≫ (α_ n₁ q₂ r₂.p₂).symm ≪≫
      whiskerRightIso ζ r₂.p₂ ≪≫ α_ n₂ k₂ r₂.p₂ ≪≫ whiskerLeftIso n₂ δ₂ ≪≫
      (α_ n₂ k₃ r₃.p₂).symm
  have hm₃ : W (m₃ ≫ (r₃.p₁ ≫ F₁.w)) :=
    HasBicategoryOfFractions.bf2_iso
      (HasBicategoryOfFractions.bf2_comp hn₂ hk₃) ⟨(α_ n₂ k₃ (r₃.p₁ ≫ F₁.w)).symm⟩
  have hm₁ : W (m₁ ≫ (r₁.p₁ ≫ F₁.w)) :=
    HasBicategoryOfFractions.bf2_iso hm₃
      ⟨(α_ m₃ r₃.p₁ F₁.w).symm ≪≫ whiskerRightIso ε₁ F₁.w ≪≫ α_ m₁ r₁.p₁ F₁.w⟩
  exact ⟨p, m₁, m₃, ε₁, ε₂, hm₁, hm₃,
    pasteCell_trans ζ hα₁ hα₂, pasteCell_trans ζ hβ₁ hβ₂⟩

/-- Setoid on `TwoCellRep F₁ F₂` induced by `TwoCellRel`. -/
def TwoCellRep.setoid {W : MorphismProperty B} [HasBicategoryOfFractions W]
    {x y : B} (F₁ F₂ : Fraction W x y) : Setoid (TwoCellRep F₁ F₂) where
  r := TwoCellRel
  iseqv :=
    { refl := TwoCellRel.refl
      symm := TwoCellRel.symm
      trans := TwoCellRel.trans }

/-- A `2`-cell `F₁ ⟶ F₂` in the bicategory of fractions `B[W⁻¹]`, defined as an equivalence class
of `TwoCellRep F₁ F₂` under `TwoCellRel`. -/
def TwoCell {W : MorphismProperty B} [HasBicategoryOfFractions W]
    {x y : B} (F₁ F₂ : Fraction W x y) : Type (max u v w) :=
  Quotient (TwoCellRep.setoid F₁ F₂)

/-- Quotient projection of a `2`-cell representative `r : TwoCellRep F₁ F₂` into `TwoCell F₁ F₂`.
-/
def TwoCell.mk {W : MorphismProperty B} [HasBicategoryOfFractions W]
    {x y : B} {F₁ F₂ : Fraction W x y} (r : TwoCellRep F₁ F₂) : TwoCell F₁ F₂ :=
  Quotient.mk (TwoCellRep.setoid F₁ F₂) r

/-- Two representatives define the same `TwoCell` if and only if they are related by `TwoCellRel`.
-/
@[simp, grind =]
theorem TwoCell.mk_eq_iff {W : MorphismProperty B} [HasBicategoryOfFractions W]
    {x y : B} {F₁ F₂ : Fraction W x y} (r r' : TwoCellRep F₁ F₂) :
    TwoCell.mk r = TwoCell.mk r' ↔ TwoCellRel r r' :=
  Quotient.eq

/-- Identity `2`-cell representative on a fraction `F : Fraction W x y`. -/
def TwoCellRep.id {W : MorphismProperty B} [HasBicategoryOfFractions W]
    {x y : B} (F : Fraction W x y) : TwoCellRep F F where
  v := F.u
  p₁ := 𝟙 F.u
  p₂ := 𝟙 F.u
  hp₁ := HasBicategoryOfFractions.bf2_iso F.hw ⟨(λ_ F.w).symm⟩
  hp₂ := HasBicategoryOfFractions.bf2_iso F.hw ⟨(λ_ F.w).symm⟩
  α := Iso.refl (𝟙 F.u ≫ F.w)
  β := 𝟙 (𝟙 F.u ≫ F.f)

/-- Composite `2`-cell representative built from an explicit middle witness
`(z, h₁, h₂, η : h₁ ≫ r.p₂ ≅ h₂ ≫ s.p₁)` with `W (h₂ ≫ (s.p₁ ≫ F₂.w))`. -/
def TwoCellRep.compOfWitness {W : MorphismProperty B} [HasBicategoryOfFractions W]
    {x y : B} {F₁ F₂ F₃ : Fraction W x y}
    (r : TwoCellRep F₁ F₂) (s : TwoCellRep F₂ F₃)
    {z : B} (h₁ : z ⟶ r.v) (h₂ : z ⟶ s.v)
    (η : h₁ ≫ r.p₂ ≅ h₂ ≫ s.p₁) (hw : W (h₂ ≫ (s.p₁ ≫ F₂.w))) :
    TwoCellRep F₁ F₃ where
  v := z
  p₁ := h₁ ≫ r.p₁
  p₂ := h₂ ≫ s.p₂
  hp₁ := by
    have e : (h₁ ≫ r.p₁) ≫ F₁.w ≅ h₂ ≫ (s.p₁ ≫ F₂.w) :=
      α_ h₁ r.p₁ F₁.w ≪≫ whiskerLeftIso h₁ r.α ≪≫ (α_ h₁ r.p₂ F₂.w).symm ≪≫
        whiskerRightIso η F₂.w ≪≫ α_ h₂ s.p₁ F₂.w
    exact HasBicategoryOfFractions.bf2_iso hw ⟨e.symm⟩
  hp₂ := by
    have e : h₂ ≫ (s.p₁ ≫ F₂.w) ≅ (h₂ ≫ s.p₂) ≫ F₃.w :=
      whiskerLeftIso h₂ s.α ≪≫ (α_ h₂ s.p₂ F₃.w).symm
    exact HasBicategoryOfFractions.bf2_iso hw ⟨e⟩
  α :=
    α_ h₁ r.p₁ F₁.w ≪≫ whiskerLeftIso h₁ r.α ≪≫ (α_ h₁ r.p₂ F₂.w).symm ≪≫
      whiskerRightIso η F₂.w ≪≫ α_ h₂ s.p₁ F₂.w ≪≫ whiskerLeftIso h₂ s.α ≪≫
      (α_ h₂ s.p₂ F₃.w).symm
  β :=
    (α_ h₁ r.p₁ F₁.f).hom ≫ h₁ ◁ r.β ≫ (α_ h₁ r.p₂ F₂.f).inv ≫ η.hom ▷ F₂.f ≫
      (α_ h₂ s.p₁ F₂.f).hom ≫ h₂ ◁ s.β ≫ (α_ h₂ s.p₂ F₃.f).inv

/-- Existence of a middle cospan witness for composing two `2`-cell representatives. -/
theorem TwoCellRep.exists_comp_witness {W : MorphismProperty B} [HasBicategoryOfFractions W]
    {x y : B} {F₁ F₂ F₃ : Fraction W x y}
    (r : TwoCellRep F₁ F₂) (s : TwoCellRep F₂ F₃) :
    ∃ (z : B) (h₁ : z ⟶ r.v) (h₂ : z ⟶ s.v),
      W h₂ ∧ Nonempty (h₁ ≫ r.p₂ ≅ h₂ ≫ s.p₁) :=
  HasBicategoryOfFractions.exists_cospan_iso F₂.hw r.p₂ s.p₁ r.hp₂

/-- Chosen vertical composite of `2`-cell representatives `r : TwoCellRep F₁ F₂` and
`s : TwoCellRep F₂ F₃`. -/
noncomputable def TwoCellRep.comp {W : MorphismProperty B} [HasBicategoryOfFractions W]
    {x y : B} {F₁ F₂ F₃ : Fraction W x y}
    (r : TwoCellRep F₁ F₂) (s : TwoCellRep F₂ F₃) : TwoCellRep F₁ F₃ :=
  let ex := TwoCellRep.exists_comp_witness r s
  let h₁ := ex.choose_spec.choose
  let h₂ := ex.choose_spec.choose_spec.choose
  let spec := ex.choose_spec.choose_spec.choose_spec
  let η := Classical.choice spec.2
  TwoCellRep.compOfWitness r s h₁ h₂ η (HasBicategoryOfFractions.bf2_comp spec.1 s.hp₁)

private def compCell {u₁ u₂ u₃ v₁ v₂ z u : B}
    {p₁ : v₁ ⟶ u₁} {p₂ : v₁ ⟶ u₂} {q₁ : v₂ ⟶ u₂} {q₂ : v₂ ⟶ u₃}
    {k₁ : u₁ ⟶ u} {k₂ : u₂ ⟶ u} {k₃ : u₃ ⟶ u}
    (h₁ : z ⟶ v₁) (h₂ : z ⟶ v₂) (η : h₁ ≫ p₂ ≅ h₂ ≫ q₁)
    (φ₁ : p₁ ≫ k₁ ⟶ p₂ ≫ k₂) (φ₂ : q₁ ≫ k₂ ⟶ q₂ ≫ k₃) :
    (h₁ ≫ p₁) ≫ k₁ ⟶ (h₂ ≫ q₂) ≫ k₃ :=
  (α_ h₁ p₁ k₁).hom ≫ h₁ ◁ φ₁ ≫ (α_ h₁ p₂ k₂).inv ≫ η.hom ▷ k₂ ≫
    (α_ h₂ q₁ k₂).hom ≫ h₂ ◁ φ₂ ≫ (α_ h₂ q₂ k₃).inv

private lemma pasteCell_compCell
    {u₁ u₂ u₃ v₁ v₂ v'₁ v'₂ z z' t_r t_s t u : B}
    {l_p₁ : v₁ ⟶ u₁} {l_p₂ : v₁ ⟶ u₂} {r_p₁ : v'₁ ⟶ u₁} {r_p₂ : v'₁ ⟶ u₂}
    {s_p₁ : v₂ ⟶ u₂} {s_p₂ : v₂ ⟶ u₃} {s'_p₁ : v'₂ ⟶ u₂} {s'_p₂ : v'₂ ⟶ u₃}
    {k₁ : u₁ ⟶ u} {k₂ : u₂ ⟶ u} {k₃ : u₃ ⟶ u}
    {h₁ : z ⟶ v₁} {h₂ : z ⟶ v₂} {η : h₁ ≫ l_p₂ ≅ h₂ ≫ s_p₁}
    {h'₁ : z' ⟶ v'₁} {h'₂ : z' ⟶ v'₂} {η' : h'₁ ≫ r_p₂ ≅ h'₂ ≫ s'_p₁}
    {q_r : t_r ⟶ v₁} {q'_r : t_r ⟶ v'₁} {γ₁ : q'_r ≫ r_p₁ ≅ q_r ≫ l_p₁}
    {γ₂ : q_r ≫ l_p₂ ≅ q'_r ≫ r_p₂}
    {q_s : t_s ⟶ v₂} {q'_s : t_s ⟶ v'₂} {δ₁ : q'_s ≫ s'_p₁ ≅ q_s ≫ s_p₁}
    {δ₂ : q_s ≫ s_p₂ ≅ q'_s ≫ s'_p₂}
    {q : t ⟶ z} {q' : t ⟶ z'} {w_r : t ⟶ t_r} {w_s : t ⟶ t_s}
    (ψ_r : q ≫ h₁ ≅ w_r ≫ q_r) (ψ'_r : w_r ≫ q'_r ≅ q' ≫ h'₁)
    (ψ_s : w_s ≫ q_s ≅ q ≫ h₂) (ψ'_s : q' ≫ h'₂ ≅ w_s ≫ q'_s)
    {φ₁ : l_p₁ ≫ k₁ ⟶ l_p₂ ≫ k₂} {φ'₁ : r_p₁ ≫ k₁ ⟶ r_p₂ ≫ k₂}
    {φ₂ : s_p₁ ≫ k₂ ⟶ s_p₂ ≫ k₃} {φ'₂ : s'_p₁ ≫ k₂ ⟶ s'_p₂ ≫ k₃}
    (h₁₂ : q'_r ◁ φ'₁ = pasteCell q_r q'_r γ₁ γ₂ φ₁)
    (h₂₃ : q'_s ◁ φ'₂ = pasteCell q_s q'_s δ₁ δ₂ φ₂)
    (hloop :
      (α_ q h₁ l_p₂).inv ≫ ψ_r.hom ▷ l_p₂ ≫ (α_ w_r q_r l_p₂).hom ≫
        w_r ◁ γ₂.hom ≫ (α_ w_r q'_r r_p₂).inv ≫ ψ'_r.hom ▷ r_p₂ ≫
        (α_ q' h'₁ r_p₂).hom ≫ q' ◁ η'.hom ≫ (α_ q' h'₂ s'_p₁).inv ≫
        ψ'_s.hom ▷ s'_p₁ =
      q ◁ η.hom ≫ (α_ q h₂ s_p₁).inv ≫ ψ_s.inv ▷ s_p₁ ≫
        (α_ w_s q_s s_p₁).hom ≫ w_s ◁ δ₁.inv ≫ (α_ w_s q'_s s'_p₁).inv) :
    q' ◁ compCell h'₁ h'₂ η' φ'₁ φ'₂ =
      pasteCell q q'
        ((α_ q' h'₁ r_p₁).symm ≪≫ whiskerRightIso ψ'_r.symm r_p₁ ≪≫ α_ w_r q'_r r_p₁ ≪≫
          whiskerLeftIso w_r γ₁ ≪≫ (α_ w_r q_r l_p₁).symm ≪≫ whiskerRightIso ψ_r.symm l_p₁ ≪≫
          α_ q h₁ l_p₁)
        ((α_ q h₂ s_p₂).symm ≪≫ whiskerRightIso ψ_s.symm s_p₂ ≪≫ α_ w_s q_s s_p₂ ≪≫
          whiskerLeftIso w_s δ₂ ≪≫ (α_ w_s q'_s s'_p₂).symm ≪≫ whiskerRightIso ψ'_s.symm s'_p₂ ≪≫
          α_ q' h'₂ s'_p₂)
        (compCell h₁ h₂ η φ₁ φ₂) := by
  have h1 := pasteCell_conj ψ_r ψ'_r h₁₂
  have h2 := pasteCell_conj ψ_s.symm ψ'_s.symm h₂₃
  dsimp [pasteCell, compCell] at h1 h2 ⊢
  have h1' : q' ◁ ((α_ h'₁ r_p₁ k₁).hom ≫ h'₁ ◁ φ'₁) =
      (α_ q' (h'₁ ≫ r_p₁) k₁).inv ≫
        ((α_ q' h'₁ r_p₁).inv ≫ ψ'_r.inv ▷ r_p₁ ≫ (α_ w_r q'_r r_p₁).hom ≫
          w_r ◁ γ₁.hom ≫ (α_ w_r q_r l_p₁).inv ≫ ψ_r.inv ▷ l_p₁ ≫
          (α_ q h₁ l_p₁).hom) ▷ k₁ ≫
        (α_ q (h₁ ≫ l_p₁) k₁).hom ≫
        q ◁ ((α_ h₁ l_p₁ k₁).hom ≫ h₁ ◁ φ₁ ≫ (α_ h₁ l_p₂ k₂).inv) ≫
        (α_ q (h₁ ≫ l_p₂) k₂).inv ≫
        ((α_ q h₁ l_p₂).inv ≫ ψ_r.hom ▷ l_p₂ ≫ (α_ w_r q_r l_p₂).hom ≫
          w_r ◁ γ₂.hom ≫ (α_ w_r q'_r r_p₂).inv ≫ ψ'_r.hom ▷ r_p₂ ≫
          (α_ q' h'₁ r_p₂).hom) ▷ k₂ ≫
        (α_ q' (h'₁ ≫ r_p₂) k₂).hom ≫ q' ◁ (α_ h'₁ r_p₂ k₂).hom := by
    have hq' : q' ◁ h'₁ ◁ φ'₁ =
        (α_ q' h'₁ (r_p₁ ≫ k₁)).inv ≫ (q' ≫ h'₁) ◁ φ'₁ ≫ (α_ q' h'₁ (r_p₂ ≫ k₂)).hom := by simp
    rw [whiskerLeft_comp, hq', h1]
    simp only [whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, comp_whiskerRight,
      whiskerLeft_comp, comp_whiskerLeft, Category.assoc]
    bicategory
  have h2' : q' ◁ (h'₂ ◁ φ'₂ ≫ (α_ h'₂ s'_p₂ k₃).inv) =
      q' ◁ (α_ h'₂ s'_p₁ k₂).inv ≫ (α_ q' (h'₂ ≫ s'_p₁) k₂).inv ≫
        ((α_ q' h'₂ s'_p₁).inv ≫ ψ'_s.hom ▷ s'_p₁ ≫ (α_ w_s q'_s s'_p₁).hom ≫
          w_s ◁ δ₁.hom ≫ (α_ w_s q_s s_p₁).inv ≫ ψ_s.hom ▷ s_p₁ ≫
          (α_ q h₂ s_p₁).hom) ▷ k₂ ≫
        (α_ q (h₂ ≫ s_p₁) k₂).hom ≫
        q ◁ ((α_ h₂ s_p₁ k₂).hom ≫ h₂ ◁ φ₂ ≫ (α_ h₂ s_p₂ k₃).inv) ≫
        (α_ q (h₂ ≫ s_p₂) k₃).inv ≫
        ((α_ q h₂ s_p₂).inv ≫ ψ_s.inv ▷ s_p₂ ≫ (α_ w_s q_s s_p₂).hom ≫
          w_s ◁ δ₂.hom ≫ (α_ w_s q'_s s'_p₂).inv ≫ ψ'_s.inv ▷ s'_p₂ ≫
          (α_ q' h'₂ s'_p₂).hom) ▷ k₃ ≫
        (α_ q' (h'₂ ≫ s'_p₂) k₃).hom := by
    have hq' : q' ◁ h'₂ ◁ φ'₂ =
        (α_ q' h'₂ (s'_p₁ ≫ k₂)).inv ≫ (q' ≫ h'₂) ◁ φ'₂ ≫ (α_ q' h'₂ (s'_p₂ ≫ k₃)).hom := by simp
    rw [whiskerLeft_comp, hq', h2]
    simp only [whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, comp_whiskerRight,
      whiskerLeft_comp, comp_whiskerLeft, Category.assoc]
    bicategory
  have hloopk := congrArg (· ▷ k₂) hloop
  simp only [comp_whiskerRight] at hloopk
  simp only [whiskerLeft_comp, Category.assoc]
  rw [← whiskerLeft_comp_assoc, h1']
  have h2'' : q' ◁ h'₂ ◁ φ'₂ ≫ q' ◁ (α_ h'₂ s'_p₂ k₃).inv =
      q' ◁ (α_ h'₂ s'_p₁ k₂).inv ≫ (α_ q' (h'₂ ≫ s'_p₁) k₂).inv ≫
        ((α_ q' h'₂ s'_p₁).inv ≫ ψ'_s.hom ▷ s'_p₁ ≫ (α_ w_s q'_s s'_p₁).hom ≫
          w_s ◁ δ₁.hom ≫ (α_ w_s q_s s_p₁).inv ≫ ψ_s.hom ▷ s_p₁ ≫
          (α_ q h₂ s_p₁).hom) ▷ k₂ ≫
        (α_ q (h₂ ≫ s_p₁) k₂).hom ≫
        q ◁ ((α_ h₂ s_p₁ k₂).hom ≫ h₂ ◁ φ₂ ≫ (α_ h₂ s_p₂ k₃).inv) ≫
        (α_ q (h₂ ≫ s_p₂) k₃).inv ≫
        ((α_ q h₂ s_p₂).inv ≫ ψ_s.inv ▷ s_p₂ ≫ (α_ w_s q_s s_p₂).hom ≫
          w_s ◁ δ₂.hom ≫ (α_ w_s q'_s s'_p₂).inv ≫ ψ'_s.inv ▷ s'_p₂ ≫
          (α_ q' h'₂ s'_p₂).hom) ▷ k₃ ≫
        (α_ q' (h'₂ ≫ s'_p₂) k₃).hom := by
    rw [← whiskerLeft_comp, h2']
  have hc₁ : ∀ {z₀ : t ⟶ u} {m₀ : q' ≫ (h'₁ ≫ r_p₂) ≫ k₂ ⟶ z₀},
      q' ◁ (α_ h'₁ r_p₂ k₂).hom ≫ q' ◁ (α_ h'₁ r_p₂ k₂).inv ≫ m₀ = m₀ := by
    intro z₀ m₀; rw [← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]
  have hc₂ : ∀ {z₀ : t ⟶ u} {m₀ : q' ≫ (h'₂ ≫ s'_p₁) ≫ k₂ ⟶ z₀},
      q' ◁ (α_ h'₂ s'_p₁ k₂).hom ≫ q' ◁ (α_ h'₂ s'_p₁ k₂).inv ≫ m₀ = m₀ := by
    intro z₀ m₀; rw [← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]
  have hη' : ∀ {z₀ : t ⟶ u} {m₀ : (q' ≫ h'₂ ≫ s'_p₁) ≫ k₂ ⟶ z₀},
      (α_ q' (h'₁ ≫ r_p₂) k₂).hom ≫ q' ◁ (η'.hom ▷ k₂) ≫
        (α_ q' (h'₂ ≫ s'_p₁) k₂).inv ≫ m₀ = (q' ◁ η'.hom) ▷ k₂ ≫ m₀ := by
    intro z₀ m₀; simp
  have hη : (q ◁ η.hom) ▷ k₂ = (α_ q (h₁ ≫ l_p₂) k₂).hom ≫ q ◁ (η.hom ▷ k₂) ≫
      (α_ q (h₂ ≫ s_p₁) k₂).inv := by
    rw [← cancel_epi (α_ q (h₁ ≫ l_p₂) k₂).inv, Iso.inv_hom_id_assoc]
    exact (associator_inv_naturality_middle q η.hom k₂).symm
  have h2''' := congrArg (fun m ↦ q' ◁ (α_ h'₁ r_p₂ k₂).inv ≫ q' ◁ (η'.hom ▷ k₂) ≫
    q' ◁ (α_ h'₂ s'_p₁ k₂).hom ≫ m) h2''
  rw [h2''']
  simp only [Category.assoc, hc₁, hc₂, hη']
  have hloopk' := reassoc_of% hloopk
  simp only [comp_whiskerRight, Category.assoc] at hloopk' ⊢
  rw [hloopk', reassoc_of% hη]
  have hδ₁ : ∀ {z₀ : t ⟶ u} {m₀ : (w_s ≫ q_s ≫ s_p₁) ≫ k₂ ⟶ z₀},
      (w_s ◁ δ₁.inv) ▷ k₂ ≫ (w_s ◁ δ₁.hom) ▷ k₂ ≫ m₀ = m₀ := by
    intro z₀ m₀
    rw [← comp_whiskerRight_assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id,
      id_whiskerRight, Category.id_comp]
  have hψs : ∀ {z₀ : t ⟶ u} {m₀ : ((q ≫ h₂) ≫ s_p₁) ≫ k₂ ⟶ z₀},
      (ψ_s.inv ▷ s_p₁) ▷ k₂ ≫ (ψ_s.hom ▷ s_p₁) ▷ k₂ ≫ m₀ = m₀ := by
    intro z₀ m₀
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
      id_whiskerRight, Category.id_comp]
  simp only [whiskerLeft_comp, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight_assoc,
    inv_hom_whiskerRight_assoc, hδ₁, hψs]

/-- Congruence of `TwoCellRep.compOfWitness` under `TwoCellRel`. -/
theorem TwoCellRel.compOfWitness_congr {W : MorphismProperty B} [HasBicategoryOfFractions W]
    {x y : B} {F₁ F₂ F₃ : Fraction W x y}
    {r r' : TwoCellRep F₁ F₂} {s s' : TwoCellRep F₂ F₃}
    (hr : TwoCellRel r r') (hs : TwoCellRel s s')
    {z : B} (h₁ : z ⟶ r.v) (h₂ : z ⟶ s.v)
    (η : h₁ ≫ r.p₂ ≅ h₂ ≫ s.p₁) (hw : W (h₂ ≫ (s.p₁ ≫ F₂.w)))
    {z' : B} (h'₁ : z' ⟶ r'.v) (h'₂ : z' ⟶ s'.v)
    (η' : h'₁ ≫ r'.p₂ ≅ h'₂ ≫ s'.p₁) (hw' : W (h'₂ ≫ (s'.p₁ ≫ F₂.w))) :
    TwoCellRel (TwoCellRep.compOfWitness r s h₁ h₂ η hw)
      (TwoCellRep.compOfWitness r' s' h'₁ h'₂ η' hw') := by
  let c := TwoCellRep.compOfWitness r s h₁ h₂ η hw
  let c' := TwoCellRep.compOfWitness r' s' h'₁ h'₂ η' hw'
  obtain ⟨t_r, q_r, q'_r, γ₁, γ₂, hqr, hq'r, hαr, hβr⟩ := hr
  obtain ⟨t_s, q_s, q'_s, δ₁, δ₂, hqs, hq's, hαs, hβs⟩ := hs
  have hc_hp₁ : W (h₁ ≫ (r.p₁ ≫ F₁.w)) :=
    HasBicategoryOfFractions.bf2_iso c.hp₁ ⟨α_ h₁ r.p₁ F₁.w⟩
  have hc'_hp₁ : W (h'₁ ≫ (r'.p₁ ≫ F₁.w)) :=
    HasBicategoryOfFractions.bf2_iso c'.hp₁ ⟨α_ h'₁ r'.p₁ F₁.w⟩
  obtain ⟨t₁, x₁, y₁, hy₁, ⟨ψ_r0⟩⟩ :=
    HasBicategoryOfFractions.exists_cospan_iso r.hp₁ h₁ q_r hc_hp₁
  obtain ⟨t₂, x'₂, z₂, hz₂, ⟨ψ'_r0⟩⟩ :=
    HasBicategoryOfFractions.exists_cospan_iso r'.hp₁ h'₁ (y₁ ≫ q'_r) hc'_hp₁
  obtain ⟨t₃, w_s0, z₃, hz₃, ⟨ψ_s0⟩⟩ :=
    HasBicategoryOfFractions.exists_cospan_iso s.hp₁ q_s ((z₂ ≫ x₁) ≫ h₂) hqs
  let x₃ : t₃ ⟶ z := z₃ ≫ (z₂ ≫ x₁)
  let x'₃ : t₃ ⟶ z' := z₃ ≫ x'₂
  let w_r0 : t₃ ⟶ t_r := z₃ ≫ (z₂ ≫ y₁)
  let ψ_r0' : x₃ ≫ h₁ ≅ w_r0 ≫ q_r :=
    α_ z₃ (z₂ ≫ x₁) h₁ ≪≫ whiskerLeftIso z₃ (α_ z₂ x₁ h₁ ≪≫ whiskerLeftIso z₂ ψ_r0 ≪≫
      (α_ z₂ y₁ q_r).symm) ≪≫ (α_ z₃ (z₂ ≫ y₁) q_r).symm
  let ψ'_r0' : w_r0 ≫ q'_r ≅ x'₃ ≫ h'₁ :=
    α_ z₃ (z₂ ≫ y₁) q'_r ≪≫ whiskerLeftIso z₃ (α_ z₂ y₁ q'_r ≪≫ ψ'_r0.symm) ≪≫
      (α_ z₃ x'₂ h'₁).symm
  let A₀ : (w_s0 ≫ q'_s) ≫ s'.p₁ ≅ (x₃ ≫ h₁) ≫ r.p₂ :=
    α_ w_s0 q'_s s'.p₁ ≪≫ whiskerLeftIso w_s0 δ₁ ≪≫ (α_ w_s0 q_s s.p₁).symm ≪≫
      whiskerRightIso ψ_s0 s.p₁ ≪≫ α_ z₃ ((z₂ ≫ x₁) ≫ h₂) s.p₁ ≪≫
      whiskerLeftIso z₃ (α_ (z₂ ≫ x₁) h₂ s.p₁ ≪≫ whiskerLeftIso (z₂ ≫ x₁) η.symm ≪≫
        (α_ (z₂ ≫ x₁) h₁ r.p₂).symm) ≪≫
      (α_ z₃ ((z₂ ≫ x₁) ≫ h₁) r.p₂).symm ≪≫ whiskerRightIso (α_ z₃ (z₂ ≫ x₁) h₁).symm r.p₂
  let B₀ : (x₃ ≫ h₁) ≫ r.p₂ ≅ (x'₃ ≫ h'₂) ≫ s'.p₁ :=
    whiskerRightIso ψ_r0' r.p₂ ≪≫ α_ w_r0 q_r r.p₂ ≪≫ whiskerLeftIso w_r0 γ₂ ≪≫
      (α_ w_r0 q'_r r'.p₂).symm ≪≫ whiskerRightIso ψ'_r0' r'.p₂ ≪≫ α_ x'₃ h'₁ r'.p₂ ≪≫
      whiskerLeftIso x'₃ η' ≪≫ (α_ x'₃ h'₂ s'.p₁).symm
  let Φ₀ : (w_s0 ≫ q'_s) ≫ s'.p₁ ≅ (x'₃ ≫ h'₂) ≫ s'.p₁ := A₀ ≪≫ B₀
  obtain ⟨t, d₁, d₂, ε, ψ'_s0, hd₁, hd₂, heq⟩ := lift_iso_eq F₂.hw s'.hp₁ Φ₀
  let q : t ⟶ z := d₁ ≫ x₃
  let q' : t ⟶ z' := d₂ ≫ x'₃
  let w_r : t ⟶ t_r := d₂ ≫ w_r0
  let w_s : t ⟶ t_s := d₁ ≫ w_s0
  let ψ_r : q ≫ h₁ ≅ w_r ≫ q_r :=
    α_ d₁ x₃ h₁ ≪≫ whiskerLeftIso d₁ ψ_r0' ≪≫ (α_ d₁ w_r0 q_r).symm ≪≫
      whiskerRightIso (whiskerRightIso ε w_r0) q_r
  let ψ'_r : w_r ≫ q'_r ≅ q' ≫ h'₁ :=
    α_ d₂ w_r0 q'_r ≪≫ whiskerLeftIso d₂ ψ'_r0' ≪≫ (α_ d₂ x'₃ h'₁).symm
  let ψ_s : w_s ≫ q_s ≅ q ≫ h₂ :=
    α_ d₁ w_s0 q_s ≪≫ whiskerLeftIso d₁ ψ_s0 ≪≫
      whiskerLeftIso d₁ (α_ z₃ (z₂ ≫ x₁) h₂).symm ≪≫ (α_ d₁ x₃ h₂).symm
  let ψ'_s : q' ≫ h'₂ ≅ w_s ≫ q'_s :=
    α_ d₂ x'₃ h'₂ ≪≫ ψ'_s0.symm ≪≫ whiskerRightIso ε.symm (w_s0 ≫ q'_s) ≪≫
      (α_ d₁ w_s0 q'_s).symm
  have hwr : W w_r :=
    HasBicategoryOfFractions.bf2_comp hd₂
      (HasBicategoryOfFractions.bf2_comp hz₃ (HasBicategoryOfFractions.bf2_comp hz₂ hy₁))
  let Γ₁ : q' ≫ c'.p₁ ≅ q ≫ c.p₁ :=
    (α_ q' h'₁ r'.p₁).symm ≪≫ whiskerRightIso ψ'_r.symm r'.p₁ ≪≫ α_ w_r q'_r r'.p₁ ≪≫
      whiskerLeftIso w_r γ₁ ≪≫ (α_ w_r q_r r.p₁).symm ≪≫ whiskerRightIso ψ_r.symm r.p₁ ≪≫
      α_ q h₁ r.p₁
  let Γ₂ : q ≫ c.p₂ ≅ q' ≫ c'.p₂ :=
    (α_ q h₂ s.p₂).symm ≪≫ whiskerRightIso ψ_s.symm s.p₂ ≪≫ α_ w_s q_s s.p₂ ≪≫
      whiskerLeftIso w_s δ₂ ≪≫ (α_ w_s q'_s s'.p₂).symm ≪≫ whiskerRightIso ψ'_s.symm s'.p₂ ≪≫
      α_ q' h'₂ s'.p₂
  have hq'w : W (q' ≫ (c'.p₁ ≫ F₁.w)) := by
    have hwrq : W (w_r ≫ (q'_r ≫ (r'.p₁ ≫ F₁.w))) :=
      HasBicategoryOfFractions.bf2_comp hwr hq'r
    have e : w_r ≫ (q'_r ≫ (r'.p₁ ≫ F₁.w)) ≅ q' ≫ (c'.p₁ ≫ F₁.w) :=
      (α_ w_r q'_r (r'.p₁ ≫ F₁.w)).symm ≪≫ (α_ (w_r ≫ q'_r) r'.p₁ F₁.w).symm ≪≫
        whiskerRightIso (whiskerRightIso ψ'_r r'.p₁) F₁.w ≪≫ α_ (q' ≫ h'₁) r'.p₁ F₁.w ≪≫
        α_ q' h'₁ (r'.p₁ ≫ F₁.w) ≪≫ whiskerLeftIso q' (α_ h'₁ r'.p₁ F₁.w).symm
    exact HasBicategoryOfFractions.bf2_iso hwrq ⟨e⟩
  have hqw : W (q ≫ (c.p₁ ≫ F₁.w)) :=
    HasBicategoryOfFractions.bf2_iso hq'w
      ⟨(α_ q' c'.p₁ F₁.w).symm ≪≫ whiskerRightIso Γ₁ F₁.w ≪≫ α_ q c.p₁ F₁.w⟩
  have hloop :
      (α_ q h₁ r.p₂).inv ≫ ψ_r.hom ▷ r.p₂ ≫ (α_ w_r q_r r.p₂).hom ≫
        w_r ◁ γ₂.hom ≫ (α_ w_r q'_r r'.p₂).inv ≫ ψ'_r.hom ▷ r'.p₂ ≫
        (α_ q' h'₁ r'.p₂).hom ≫ q' ◁ η'.hom ≫ (α_ q' h'₂ s'.p₁).inv ≫
        ψ'_s.hom ▷ s'.p₁ =
      q ◁ η.hom ≫ (α_ q h₂ s.p₁).inv ≫ ψ_s.inv ▷ s.p₁ ≫
        (α_ w_s q_s s.p₁).hom ≫ w_s ◁ δ₁.inv ≫ (α_ w_s q'_s s'.p₁).inv := by
    have hΦ : d₁ ◁ Φ₀.hom =
        (α_ d₁ (w_s0 ≫ q'_s) s'.p₁).inv ≫ (ε.hom ▷ (w_s0 ≫ q'_s)) ▷ s'.p₁ ≫
          ψ'_s0.hom ▷ s'.p₁ ≫ (ε.inv ▷ (x'₃ ≫ h'₂)) ▷ s'.p₁ ≫
          (α_ d₁ (x'₃ ≫ h'₂) s'.p₁).hom := by
      have h0 := congrArg (fun m ↦ (α_ d₁ (w_s0 ≫ q'_s) s'.p₁).inv ≫ m ≫
        (ε.inv ▷ (x'₃ ≫ h'₂)) ▷ s'.p₁ ≫ (α_ d₁ (x'₃ ≫ h'₂) s'.p₁).hom) heq
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
        hom_inv_whiskerRight_whiskerRight_assoc] at h0
      exact h0
    have hB : d₁ ◁ B₀.hom =
        d₁ ◁ A₀.inv ≫ (α_ d₁ (w_s0 ≫ q'_s) s'.p₁).inv ≫ (ε.hom ▷ (w_s0 ≫ q'_s)) ▷ s'.p₁ ≫
          ψ'_s0.hom ▷ s'.p₁ ≫ (ε.inv ▷ (x'₃ ≫ h'₂)) ▷ s'.p₁ ≫
          (α_ d₁ (x'₃ ≫ h'₂) s'.p₁).hom := by
      rw [← cancel_epi (d₁ ◁ A₀.hom), ← whiskerLeft_comp_assoc]
      simpa [Φ₀, Category.assoc] using hΦ
    have hx₁ : (ε.hom ▷ w_r0) ▷ (q_r ≫ r.p₂) ≫ (d₂ ≫ w_r0) ◁ γ₂.hom =
        (d₁ ≫ w_r0) ◁ γ₂.hom ≫ (ε.hom ▷ w_r0) ▷ (q'_r ≫ r'.p₂) :=
      (whisker_exchange (ε.hom ▷ w_r0) γ₂.hom).symm
    have hx₂ : ((ε.hom ▷ w_r0) ▷ q'_r) ▷ r'.p₂ ≫ (α_ d₂ w_r0 q'_r).hom ▷ r'.p₂ ≫
        (d₂ ◁ ψ'_r0'.hom) ▷ r'.p₂ ≫ (α_ d₂ x'₃ h'₁).inv ▷ r'.p₂ =
        (α_ d₁ w_r0 q'_r).hom ▷ r'.p₂ ≫ (d₁ ◁ ψ'_r0'.hom) ▷ r'.p₂ ≫
          (α_ d₁ x'₃ h'₁).inv ▷ r'.p₂ ≫ ((ε.hom ▷ x'₃) ▷ h'₁) ▷ r'.p₂ := by
      have h1 : (ε.hom ▷ w_r0) ▷ q'_r ≫ (α_ d₂ w_r0 q'_r).hom ≫ d₂ ◁ ψ'_r0'.hom ≫
          (α_ d₂ x'₃ h'₁).inv =
          (α_ d₁ w_r0 q'_r).hom ≫ d₁ ◁ ψ'_r0'.hom ≫ (α_ d₁ x'₃ h'₁).inv ≫
            (ε.hom ▷ x'₃) ▷ h'₁ := by
        rw [← cancel_epi (α_ d₁ w_r0 q'_r).inv, ← cancel_mono (α_ d₂ x'₃ h'₁).hom]
        simpa [Category.assoc] using (whisker_exchange ε.hom ψ'_r0'.hom).symm
      simpa [comp_whiskerRight, Category.assoc] using congrArg (· ▷ r'.p₂) h1
    have hx₃ : (ε.hom ▷ x'₃) ▷ (h'₁ ≫ r'.p₂) ≫ (d₂ ≫ x'₃) ◁ η'.hom =
        (d₁ ≫ x'₃) ◁ η'.hom ≫ (ε.hom ▷ x'₃) ▷ (h'₂ ≫ s'.p₁) :=
      (whisker_exchange (ε.hom ▷ x'₃) η'.hom).symm
    have hB_push :
        (α_ (d₁ ≫ x₃) h₁ r.p₂).inv ≫
          ((α_ d₁ x₃ h₁).hom ≫ d₁ ◁ ψ_r0'.hom ≫ (α_ d₁ w_r0 q_r).inv ≫
            (ε.hom ▷ w_r0) ▷ q_r) ▷ r.p₂ ≫
          (α_ (d₂ ≫ w_r0) q_r r.p₂).hom ≫ (d₂ ≫ w_r0) ◁ γ₂.hom ≫
          (α_ (d₂ ≫ w_r0) q'_r r'.p₂).inv ≫
          ((α_ d₂ w_r0 q'_r).hom ≫ d₂ ◁ ψ'_r0'.hom ≫ (α_ d₂ x'₃ h'₁).inv) ▷ r'.p₂ ≫
          (α_ (d₂ ≫ x'₃) h'₁ r'.p₂).hom ≫ (d₂ ≫ x'₃) ◁ η'.hom ≫
          (α_ (d₂ ≫ x'₃) h'₂ s'.p₁).inv ≫ (α_ d₂ x'₃ h'₂).hom ▷ s'.p₁ =
        (α_ (d₁ ≫ x₃) h₁ r.p₂).inv ≫ (α_ d₁ x₃ h₁).hom ▷ r.p₂ ≫
          (α_ d₁ (x₃ ≫ h₁) r.p₂).hom ≫ d₁ ◁ B₀.hom ≫ (α_ d₁ (x'₃ ≫ h'₂) s'.p₁).inv ≫
          (ε.hom ▷ (x'₃ ≫ h'₂)) ▷ s'.p₁ := by
      have h_rhs :
          (α_ (d₁ ≫ x₃) h₁ r.p₂).inv ≫ (α_ d₁ x₃ h₁).hom ▷ r.p₂ ≫
            (α_ d₁ (x₃ ≫ h₁) r.p₂).hom ≫ d₁ ◁ B₀.hom ≫ (α_ d₁ (x'₃ ≫ h'₂) s'.p₁).inv ≫
            (ε.hom ▷ (x'₃ ≫ h'₂)) ▷ s'.p₁ =
          (α_ (d₁ ≫ x₃) h₁ r.p₂).inv ≫ (α_ d₁ x₃ h₁).hom ▷ r.p₂ ≫
            (d₁ ◁ ψ_r0'.hom) ▷ r.p₂ ≫ (α_ d₁ w_r0 q_r).inv ▷ r.p₂ ≫
            (α_ (d₁ ≫ w_r0) q_r r.p₂).hom ≫ (d₁ ≫ w_r0) ◁ γ₂.hom ≫
            (α_ (d₁ ≫ w_r0) q'_r r'.p₂).inv ≫ (α_ d₁ w_r0 q'_r).hom ▷ r'.p₂ ≫
            (d₁ ◁ ψ'_r0'.hom) ▷ r'.p₂ ≫ (α_ d₁ x'₃ h'₁).inv ▷ r'.p₂ ≫
            (α_ (d₁ ≫ x'₃) h'₁ r'.p₂).hom ≫ (d₁ ≫ x'₃) ◁ η'.hom ≫
            (α_ (d₁ ≫ x'₃) h'₂ s'.p₁).inv ≫ ((ε.hom ▷ x'₃) ▷ h'₂) ▷ s'.p₁ ≫
            (α_ d₂ x'₃ h'₂).hom ▷ s'.p₁ := by
        dsimp [B₀, ψ_r0', ψ'_r0']
        simp only [whiskerLeft_comp, comp_whiskerLeft, whiskerRight_comp, comp_whiskerRight,
          whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc]
        bicategory
      have h_step1 :
          ((ε.hom ▷ w_r0) ▷ q_r) ▷ r.p₂ ≫ (α_ (d₂ ≫ w_r0) q_r r.p₂).hom ≫
            (d₂ ≫ w_r0) ◁ γ₂.hom ≫ (α_ (d₂ ≫ w_r0) q'_r r'.p₂).inv =
          (α_ (d₁ ≫ w_r0) q_r r.p₂).hom ≫ (d₁ ≫ w_r0) ◁ γ₂.hom ≫
            (α_ (d₁ ≫ w_r0) q'_r r'.p₂).inv ≫ ((ε.hom ▷ w_r0) ▷ q'_r) ▷ r'.p₂ := by
        rw [← cancel_epi (α_ (d₁ ≫ w_r0) q_r r.p₂).inv,
          ← cancel_mono (α_ (d₂ ≫ w_r0) q'_r r'.p₂).hom]
        simpa [whiskerRight_comp, Category.assoc] using hx₁
      have h_step3 :
          ((ε.hom ▷ x'₃) ▷ h'₁) ▷ r'.p₂ ≫ (α_ (d₂ ≫ x'₃) h'₁ r'.p₂).hom ≫
            (d₂ ≫ x'₃) ◁ η'.hom ≫ (α_ (d₂ ≫ x'₃) h'₂ s'.p₁).inv =
          (α_ (d₁ ≫ x'₃) h'₁ r'.p₂).hom ≫ (d₁ ≫ x'₃) ◁ η'.hom ≫
            (α_ (d₁ ≫ x'₃) h'₂ s'.p₁).inv ≫ ((ε.hom ▷ x'₃) ▷ h'₂) ▷ s'.p₁ := by
        rw [← cancel_epi (α_ (d₁ ≫ x'₃) h'₁ r'.p₂).inv,
          ← cancel_mono (α_ (d₂ ≫ x'₃) h'₂ s'.p₁).hom]
        simpa [whiskerRight_comp, Category.assoc] using hx₃
      rw [h_rhs]
      simp only [comp_whiskerRight, Category.assoc]
      slice_lhs 5 8 => rw [h_step1]
      slice_lhs 8 11 => rw [hx₂]
      slice_lhs 11 14 => rw [h_step3]
      simp only [Category.assoc]
    dsimp [q, q', w_r, w_s, ψ_r, ψ'_r, ψ_s, ψ'_s]
    simp only [comp_whiskerLeft, comp_whiskerRight, whiskerLeftIso_hom,
      whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
    simp only [comp_whiskerRight, comp_whiskerLeft, Category.assoc] at hB_push
    rw [reassoc_of% hB_push, hB]
    have hε3 : ∀ {z₀ : t ⟶ F₂.u} {m₀ : (((d₂ ≫ x'₃) ≫ h'₂) ≫ s'.p₁) ⟶ z₀},
        ε.inv ▷ x'₃ ▷ h'₂ ▷ s'.p₁ ≫ ε.hom ▷ x'₃ ▷ h'₂ ▷ s'.p₁ ≫ m₀ = m₀ := by
      intro z₀ m₀
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight, ← comp_whiskerRight,
        Iso.inv_hom_id, id_whiskerRight, id_whiskerRight, id_whiskerRight, Category.id_comp]
    have hε3' : ∀ {z₀ : t ⟶ F₂.u} {m₀ : (((d₁ ≫ w_s0) ≫ q'_s) ≫ s'.p₁) ⟶ z₀},
        ε.hom ▷ w_s0 ▷ q'_s ▷ s'.p₁ ≫ ε.inv ▷ w_s0 ▷ q'_s ▷ s'.p₁ ≫ m₀ = m₀ := by
      intro z₀ m₀
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight, ← comp_whiskerRight,
        Iso.hom_inv_id, id_whiskerRight, id_whiskerRight, id_whiskerRight, Category.id_comp]
    dsimp [A₀]
    simp only [whiskerLeft_comp, comp_whiskerRight, whiskerRight_comp,
      whiskerLeftIso_inv, whiskerRightIso_inv, Iso.trans_inv, Iso.symm_inv,
      Category.assoc, Iso.hom_inv_id_assoc,
      hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc, hε3, hε3']
    bicategory
  exact ⟨t, q, q', Γ₁, Γ₂, hqw, hq'w,
    pasteCell_compCell ψ_r ψ'_r ψ_s ψ'_s hαr hαs hloop,
    pasteCell_compCell ψ_r ψ'_r ψ_s ψ'_s hβr hβs hloop⟩

/-- Congruence of `TwoCellRep.comp` under `TwoCellRel`. -/
theorem TwoCellRel.comp_congr {W : MorphismProperty B} [HasBicategoryOfFractions W]
    {x y : B} {F₁ F₂ F₃ : Fraction W x y}
    {r r' : TwoCellRep F₁ F₂} {s s' : TwoCellRep F₂ F₃}
    (hr : TwoCellRel r r') (hs : TwoCellRel s s') :
    TwoCellRel (r.comp s) (r'.comp s') := by
  dsimp [TwoCellRep.comp]
  exact TwoCellRel.compOfWitness_congr hr hs _ _ _ _ _ _ _ _

/-- Left identity law on `TwoCellRep` up to `TwoCellRel`. -/
theorem TwoCellRel.id_comp {W : MorphismProperty B} [HasBicategoryOfFractions W]
    {x y : B} {F₁ F₂ : Fraction W x y} (r : TwoCellRep F₁ F₂) :
    TwoCellRel ((TwoCellRep.id F₁).comp r) r := by
  have hw : W (𝟙 r.v ≫ (r.p₁ ≫ F₁.w)) :=
    HasBicategoryOfFractions.bf2_iso r.hp₁ ⟨(λ_ (r.p₁ ≫ F₁.w)).symm⟩
  let c := TwoCellRep.compOfWitness (TwoCellRep.id F₁) r r.p₁ (𝟙 r.v)
    (ρ_ r.p₁ ≪≫ (λ_ r.p₁).symm) hw
  have h1 : TwoCellRel ((TwoCellRep.id F₁).comp r) c := by
    dsimp [TwoCellRep.comp]
    exact TwoCellRel.compOfWitness_congr (TwoCellRel.refl (TwoCellRep.id F₁)) (TwoCellRel.refl r)
      _ _ _ _ r.p₁ (𝟙 r.v) (ρ_ r.p₁ ≪≫ (λ_ r.p₁).symm) hw
  refine TwoCellRel.trans h1 ⟨r.v, 𝟙 r.v, 𝟙 r.v, ?_, ?_, ?_, hw, ?_, ?_⟩
  · exact λ_ r.p₁ ≪≫ (ρ_ r.p₁).symm ≪≫ (λ_ (r.p₁ ≫ 𝟙 F₁.u)).symm
  · exact λ_ (𝟙 r.v ≫ r.p₂) ≪≫ λ_ r.p₂ ≪≫ (λ_ r.p₂).symm
  · exact HasBicategoryOfFractions.bf2_iso c.hp₁ ⟨(λ_ (c.p₁ ≫ F₁.w)).symm⟩
  · dsimp [c, TwoCellRep.compOfWitness, TwoCellRep.id]
    simp only [whiskerLeft_comp, comp_whiskerRight, whiskerLeftIso_hom, whiskerRightIso_hom,
      Iso.refl_hom, Iso.symm_hom, Iso.trans_hom, Category.assoc]
    bicategory
  · dsimp [c, TwoCellRep.compOfWitness, TwoCellRep.id]
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    bicategory

/-- Right identity law on `TwoCellRep` up to `TwoCellRel`. -/
theorem TwoCellRel.comp_id {W : MorphismProperty B} [HasBicategoryOfFractions W]
    {x y : B} {F₁ F₂ : Fraction W x y} (r : TwoCellRep F₁ F₂) :
    TwoCellRel (r.comp (TwoCellRep.id F₂)) r := by
  have hw : W (r.p₂ ≫ (𝟙 F₂.u ≫ F₂.w)) :=
    HasBicategoryOfFractions.bf2_iso r.hp₂ ⟨whiskerLeftIso r.p₂ (λ_ F₂.w).symm⟩
  let c := TwoCellRep.compOfWitness r (TwoCellRep.id F₂) (𝟙 r.v) r.p₂
    (λ_ r.p₂ ≪≫ (ρ_ r.p₂).symm) hw
  have h1 : TwoCellRel (r.comp (TwoCellRep.id F₂)) c := by
    dsimp [TwoCellRep.comp]
    exact TwoCellRel.compOfWitness_congr (TwoCellRel.refl r) (TwoCellRel.refl (TwoCellRep.id F₂))
      _ _ _ _ (𝟙 r.v) r.p₂ (λ_ r.p₂ ≪≫ (ρ_ r.p₂).symm) hw
  have hcw : W (𝟙 r.v ≫ (c.p₁ ≫ F₁.w)) :=
    HasBicategoryOfFractions.bf2_iso c.hp₁ ⟨(λ_ (c.p₁ ≫ F₁.w)).symm⟩
  have hrw : W (𝟙 r.v ≫ (r.p₁ ≫ F₁.w)) :=
    HasBicategoryOfFractions.bf2_iso r.hp₁ ⟨(λ_ (r.p₁ ≫ F₁.w)).symm⟩
  refine TwoCellRel.trans h1 ⟨r.v, 𝟙 r.v, 𝟙 r.v, ?_, ?_, hcw, hrw, ?_, ?_⟩
  · exact λ_ r.p₁ ≪≫ (λ_ r.p₁).symm ≪≫ (λ_ (𝟙 r.v ≫ r.p₁)).symm
  · exact λ_ (r.p₂ ≫ 𝟙 F₂.u) ≪≫ ρ_ r.p₂ ≪≫ (λ_ r.p₂).symm
  · dsimp [c, TwoCellRep.compOfWitness, TwoCellRep.id]
    simp only [whiskerLeft_comp, comp_whiskerRight, whiskerLeftIso_hom, whiskerRightIso_hom,
      Iso.refl_hom, Iso.symm_hom, Iso.trans_hom, Category.assoc]
    bicategory
  · dsimp [c, TwoCellRep.compOfWitness, TwoCellRep.id]
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    bicategory

private lemma twoCellRel_assoc_core {W : MorphismProperty B} [HasBicategoryOfFractions W]
    {x y : B} {F₁ F₂ F₃ F₄ : Fraction W x y}
    (r : TwoCellRep F₁ F₂) (s : TwoCellRep F₂ F₃) (t : TwoCellRep F₃ F₄)
    {z₁ : B} (h₁ : z₁ ⟶ r.v) (h₂ : z₁ ⟶ s.v) (η_rs : h₁ ≫ r.p₂ ≅ h₂ ≫ s.p₁)
    (hw₁ : W (h₂ ≫ (s.p₁ ≫ F₂.w)))
    {z₂ : B} (k₁ : z₂ ⟶ z₁) (k₂ : z₂ ⟶ t.v)
    (η_l : k₁ ≫ (h₂ ≫ s.p₂) ≅ k₂ ≫ t.p₁) (hw₂ : W (k₂ ≫ (t.p₁ ≫ F₃.w))) :
    let rs := TwoCellRep.compOfWitness r s h₁ h₂ η_rs hw₁
    let st' := TwoCellRep.compOfWitness s t (k₁ ≫ h₂) k₂ (α_ k₁ h₂ s.p₂ ≪≫ η_l) hw₂
    let η_r : (k₁ ≫ h₁) ≫ r.p₂ ≅ 𝟙 z₂ ≫ ((k₁ ≫ h₂) ≫ s.p₁) :=
      α_ k₁ h₁ r.p₂ ≪≫ whiskerLeftIso k₁ η_rs ≪≫ (α_ k₁ h₂ s.p₁).symm ≪≫
        (λ_ ((k₁ ≫ h₂) ≫ s.p₁)).symm
    let hw₄ : W (𝟙 z₂ ≫ (st'.p₁ ≫ F₂.w)) :=
      HasBicategoryOfFractions.bf2_iso st'.hp₁ ⟨(λ_ (st'.p₁ ≫ F₂.w)).symm⟩
    TwoCellRel (TwoCellRep.compOfWitness rs t k₁ k₂ η_l hw₂)
      (TwoCellRep.compOfWitness r st' (k₁ ≫ h₁) (𝟙 z₂) η_r hw₄) := by
  intro rs st' η_r hw₄
  have hq₁ : W (𝟙 z₂ ≫ ((TwoCellRep.compOfWitness rs t k₁ k₂ η_l hw₂).p₁ ≫ F₁.w)) :=
    HasBicategoryOfFractions.bf2_iso (TwoCellRep.compOfWitness rs t k₁ k₂ η_l hw₂).hp₁
      ⟨(λ_ _).symm⟩
  have hq₂ : W (𝟙 z₂ ≫ ((TwoCellRep.compOfWitness r st' (k₁ ≫ h₁) (𝟙 z₂) η_r hw₄).p₁ ≫ F₁.w)) :=
    HasBicategoryOfFractions.bf2_iso
      (TwoCellRep.compOfWitness r st' (k₁ ≫ h₁) (𝟙 z₂) η_r hw₄).hp₁ ⟨(λ_ _).symm⟩
  refine ⟨z₂, 𝟙 z₂, 𝟙 z₂, whiskerLeftIso (𝟙 z₂) (α_ k₁ h₁ r.p₁),
    whiskerLeftIso (𝟙 z₂) (λ_ (k₂ ≫ t.p₂)).symm, hq₁, hq₂, ?_, ?_⟩
  · dsimp [st', rs, η_r, TwoCellRep.compOfWitness]
    simp only [whiskerLeft_comp, whiskerLeftIso_hom, whiskerRightIso_hom,
      Iso.trans_hom, Iso.symm_hom, Category.assoc]
    bicategory
  · dsimp [st', rs, η_r, TwoCellRep.compOfWitness]
    simp only [whiskerLeft_comp, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
    bicategory

/-- Associativity of composition on `TwoCellRep` up to `TwoCellRel`. -/
theorem TwoCellRel.assoc {W : MorphismProperty B} [HasBicategoryOfFractions W]
    {x y : B} {F₁ F₂ F₃ F₄ : Fraction W x y}
    (r : TwoCellRep F₁ F₂) (s : TwoCellRep F₂ F₃) (t : TwoCellRep F₃ F₄) :
    TwoCellRel ((r.comp s).comp t) (r.comp (s.comp t)) := by
  let ex_rs := TwoCellRep.exists_comp_witness r s
  let h₁ := ex_rs.choose_spec.choose
  let h₂ := ex_rs.choose_spec.choose_spec.choose
  let spec_rs := ex_rs.choose_spec.choose_spec.choose_spec
  let η_rs := Classical.choice spec_rs.2
  let hw₁ : W (h₂ ≫ (s.p₁ ≫ F₂.w)) := HasBicategoryOfFractions.bf2_comp spec_rs.1 s.hp₁
  let rs := TwoCellRep.compOfWitness r s h₁ h₂ η_rs hw₁
  let ex_l := TwoCellRep.exists_comp_witness rs t
  let z₂ := ex_l.choose
  let k₁ := ex_l.choose_spec.choose
  let k₂ := ex_l.choose_spec.choose_spec.choose
  let spec_l := ex_l.choose_spec.choose_spec.choose_spec
  let η_l := Classical.choice spec_l.2
  let hw₂ : W (k₂ ≫ (t.p₁ ≫ F₃.w)) := HasBicategoryOfFractions.bf2_comp spec_l.1 t.hp₁
  let st' := TwoCellRep.compOfWitness s t (k₁ ≫ h₂) k₂ (α_ k₁ h₂ s.p₂ ≪≫ η_l) hw₂
  let η_r : (k₁ ≫ h₁) ≫ r.p₂ ≅ 𝟙 z₂ ≫ ((k₁ ≫ h₂) ≫ s.p₁) :=
    α_ k₁ h₁ r.p₂ ≪≫ whiskerLeftIso k₁ η_rs ≪≫ (α_ k₁ h₂ s.p₁).symm ≪≫
      (λ_ ((k₁ ≫ h₂) ≫ s.p₁)).symm
  let hw₄ : W (𝟙 z₂ ≫ (st'.p₁ ≫ F₂.w)) :=
    HasBicategoryOfFractions.bf2_iso st'.hp₁ ⟨(λ_ (st'.p₁ ≫ F₂.w)).symm⟩
  let rst_R := TwoCellRep.compOfWitness r st' (k₁ ≫ h₁) (𝟙 z₂) η_r hw₄
  have hL : TwoCellRel ((r.comp s).comp t) rst_R :=
    twoCellRel_assoc_core r s t h₁ h₂ η_rs hw₁ k₁ k₂ η_l hw₂
  have hst : TwoCellRel st' (s.comp t) := by
    dsimp [TwoCellRep.comp]
    exact TwoCellRel.compOfWitness_congr (TwoCellRel.refl s) (TwoCellRel.refl t)
      _ _ _ _ _ _ _ _
  have hR : TwoCellRel rst_R (r.comp (s.comp t)) := by
    dsimp [TwoCellRep.comp]
    exact TwoCellRel.compOfWitness_congr (TwoCellRel.refl r) hst _ _ _ _ _ _ _ _
  exact TwoCellRel.trans hL hR

/-- Category structure on `Fraction W x y` whose morphisms are `TwoCell F₁ F₂`. -/
noncomputable instance instCategoryFraction {W : MorphismProperty B}
    [HasBicategoryOfFractions W] (x y : B) :
    Category.{max u v w} (Fraction W x y) where
  Hom F₁ F₂ := TwoCell F₁ F₂
  id F := TwoCell.mk (TwoCellRep.id F)
  comp := Quotient.map₂ TwoCellRep.comp fun _ _ hr _ _ hs ↦ TwoCellRel.comp_congr hr hs
  id_comp := Quotient.ind fun r ↦ Quotient.sound (TwoCellRel.id_comp r)
  comp_id := Quotient.ind fun r ↦ Quotient.sound (TwoCellRel.comp_id r)
  assoc := fun a b c ↦ Quotient.inductionOn₃ a b c fun r s t ↦
    Quotient.sound (TwoCellRel.assoc r s t)

namespace Fraction

/-- The identity morphism of `F : Fraction W x y` is `TwoCell.mk (TwoCellRep.id F)`. -/
@[simp, grind =]
theorem id_eq {W : MorphismProperty B} [HasBicategoryOfFractions W]
    {x y : B} (F : Fraction W x y) :
    (𝟙 F : TwoCell F F) = TwoCell.mk (TwoCellRep.id F) :=
  rfl

/-- Composition in `Fraction W x y` sends `TwoCell.mk r` and `TwoCell.mk s` to
`TwoCell.mk (r.comp s)`. -/
@[simp, grind =]
theorem comp_eq {W : MorphismProperty B} [HasBicategoryOfFractions W]
    {x y : B} {F₁ F₂ F₃ : Fraction W x y}
    (r : TwoCellRep F₁ F₂) (s : TwoCellRep F₂ F₃) :
    (TwoCell.mk r ≫ TwoCell.mk s : F₁ ⟶ F₃) = TwoCell.mk (r.comp s) :=
  rfl

/-- Precomposing the span of a fraction `F : Fraction W x y` along `s : t ⟶ F.u` and replacing
`s ≫ F.w` by an isomorphic `v : t ⟶ x` with `W v` produces an isomorphic fraction
`⟨t, v, s ≫ F.f, hv⟩` in `Fraction W x y`. -/
noncomputable def isoOfPrecomp {W : MorphismProperty B} [HasBicategoryOfFractions W]
    {x y t : B} (F : Fraction W x y) (s : t ⟶ F.u) (v : t ⟶ x) (hv : W v)
    (e : s ≫ F.w ≅ v) :
    F ≅ ⟨t, v, s ≫ F.f, hv⟩ where
  hom := TwoCell.mk
    { v := t
      p₁ := s
      p₂ := 𝟙 t
      hp₁ := HasBicategoryOfFractions.bf2_iso hv ⟨e.symm⟩
      hp₂ := HasBicategoryOfFractions.bf2_iso hv ⟨(λ_ v).symm⟩
      α := e ≪≫ (λ_ v).symm
      β := (λ_ (s ≫ F.f)).inv }
  inv := TwoCell.mk
    { v := t
      p₁ := 𝟙 t
      p₂ := s
      hp₁ := HasBicategoryOfFractions.bf2_iso hv ⟨(λ_ v).symm⟩
      hp₂ := HasBicategoryOfFractions.bf2_iso hv ⟨e.symm⟩
      α := λ_ v ≪≫ e.symm
      β := (λ_ (s ≫ F.f)).hom }
  hom_inv_id := by
    rw [comp_eq, id_eq, TwoCell.mk_eq_iff]
    let r : TwoCellRep F ⟨t, v, s ≫ F.f, hv⟩ :=
      { v := t, p₁ := s, p₂ := 𝟙 t
        hp₁ := HasBicategoryOfFractions.bf2_iso hv ⟨e.symm⟩
        hp₂ := HasBicategoryOfFractions.bf2_iso hv ⟨(λ_ v).symm⟩
        α := e ≪≫ (λ_ v).symm, β := (λ_ (s ≫ F.f)).inv }
    let r' : TwoCellRep ⟨t, v, s ≫ F.f, hv⟩ F :=
      { v := t, p₁ := 𝟙 t, p₂ := s
        hp₁ := HasBicategoryOfFractions.bf2_iso hv ⟨(λ_ v).symm⟩
        hp₂ := HasBicategoryOfFractions.bf2_iso hv ⟨e.symm⟩
        α := λ_ v ≪≫ e.symm, β := (λ_ (s ≫ F.f)).hom }
    have hw : W (𝟙 t ≫ (𝟙 t ≫ v)) :=
      HasBicategoryOfFractions.bf2_iso hv ⟨(λ_ v).symm ≪≫ (λ_ (𝟙 t ≫ v)).symm⟩
    let c := TwoCellRep.compOfWitness r r' (𝟙 t) (𝟙 t) (Iso.refl (𝟙 t ≫ 𝟙 t)) hw
    have h1 : TwoCellRel (r.comp r') c := by
      dsimp [TwoCellRep.comp]
      exact TwoCellRel.compOfWitness_congr (TwoCellRel.refl r) (TwoCellRel.refl r')
        _ _ _ _ (𝟙 t) (𝟙 t) (Iso.refl (𝟙 t ≫ 𝟙 t)) hw
    have hc : W (𝟙 t ≫ (c.p₁ ≫ F.w)) :=
      HasBicategoryOfFractions.bf2_iso c.hp₁ ⟨(λ_ (c.p₁ ≫ F.w)).symm⟩
    have hid : W (s ≫ (𝟙 F.u ≫ F.w)) :=
      HasBicategoryOfFractions.bf2_iso hv ⟨e.symm ≪≫ whiskerLeftIso s (λ_ F.w).symm⟩
    have hc_α : c.α.hom = 𝟙 ((𝟙 t ≫ s) ≫ F.w) := by
      dsimp [c, TwoCellRep.compOfWitness, r, r']
      simp only [whiskerLeft_comp, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom,
        Iso.trans_hom, Iso.symm_hom, Category.assoc]
      have h_cancel : 𝟙 t ◁ (λ_ v).inv ≫ (α_ (𝟙 t) (𝟙 t) v).inv ≫
          (𝟙 (𝟙 t ≫ 𝟙 t) ▷ v) ≫ (α_ (𝟙 t) (𝟙 t) v).hom ≫ 𝟙 t ◁ (λ_ v).hom =
          𝟙 (𝟙 t ≫ v) := by bicategory
      have h_e : 𝟙 t ◁ e.hom ≫ 𝟙 t ◁ (λ_ v).inv ≫ (α_ (𝟙 t) (𝟙 t) v).inv ≫
          (𝟙 (𝟙 t ≫ 𝟙 t) ▷ v) ≫ (α_ (𝟙 t) (𝟙 t) v).hom ≫ 𝟙 t ◁ (λ_ v).hom ≫
          𝟙 t ◁ e.inv = 𝟙 (𝟙 t ≫ s ≫ F.w) := by
        rw [reassoc_of% h_cancel]
        simp
      rw [reassoc_of% h_e]
      bicategory
    refine TwoCellRel.trans h1 ⟨t, 𝟙 t, s, ρ_ s ≪≫ (λ_ s).symm ≪≫ (λ_ (𝟙 t ≫ s)).symm,
      λ_ (𝟙 t ≫ s) ≪≫ λ_ s ≪≫ (ρ_ s).symm, hc, hid, ?_, ?_⟩
    · rw [hc_α]
      dsimp [c, TwoCellRep.compOfWitness, TwoCellRep.id, r, r']
      simp only [comp_whiskerRight, Category.assoc]
      bicategory
    · dsimp [c, TwoCellRep.compOfWitness, TwoCellRep.id, r, r']
      simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
      bicategory
  inv_hom_id := by
    rw [comp_eq, id_eq, TwoCell.mk_eq_iff]
    let r : TwoCellRep F ⟨t, v, s ≫ F.f, hv⟩ :=
      { v := t, p₁ := s, p₂ := 𝟙 t
        hp₁ := HasBicategoryOfFractions.bf2_iso hv ⟨e.symm⟩
        hp₂ := HasBicategoryOfFractions.bf2_iso hv ⟨(λ_ v).symm⟩
        α := e ≪≫ (λ_ v).symm, β := (λ_ (s ≫ F.f)).inv }
    let r' : TwoCellRep ⟨t, v, s ≫ F.f, hv⟩ F :=
      { v := t, p₁ := 𝟙 t, p₂ := s
        hp₁ := HasBicategoryOfFractions.bf2_iso hv ⟨(λ_ v).symm⟩
        hp₂ := HasBicategoryOfFractions.bf2_iso hv ⟨e.symm⟩
        α := λ_ v ≪≫ e.symm, β := (λ_ (s ≫ F.f)).hom }
    have hw : W (𝟙 t ≫ (s ≫ F.w)) :=
      HasBicategoryOfFractions.bf2_iso hv ⟨e.symm ≪≫ (λ_ (s ≫ F.w)).symm⟩
    let c := TwoCellRep.compOfWitness r' r (𝟙 t) (𝟙 t) (Iso.refl (𝟙 t ≫ s)) hw
    have h1 : TwoCellRel (r'.comp r) c := by
      dsimp [TwoCellRep.comp]
      exact TwoCellRel.compOfWitness_congr (TwoCellRel.refl r') (TwoCellRel.refl r)
        _ _ _ _ (𝟙 t) (𝟙 t) (Iso.refl (𝟙 t ≫ s)) hw
    have hc : W (𝟙 t ≫ (c.p₁ ≫ v)) :=
      HasBicategoryOfFractions.bf2_iso c.hp₁ ⟨(λ_ (c.p₁ ≫ v)).symm⟩
    have hid : W (𝟙 t ≫ (𝟙 t ≫ v)) :=
      HasBicategoryOfFractions.bf2_iso hv ⟨(λ_ v).symm ≪≫ (λ_ (𝟙 t ≫ v)).symm⟩
    have hc_α : c.α.hom = 𝟙 ((𝟙 t ≫ 𝟙 t) ≫ v) := by
      dsimp [c, TwoCellRep.compOfWitness, r, r']
      simp only [whiskerLeft_comp, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom,
        Iso.trans_hom, Iso.symm_hom, Category.assoc]
      have h_cancel : (α_ (𝟙 t) s F.w).inv ≫ (𝟙 (𝟙 t ≫ s) ▷ F.w) ≫
          (α_ (𝟙 t) s F.w).hom = 𝟙 (𝟙 t ≫ s ≫ F.w) := by bicategory
      have h_e : 𝟙 t ◁ e.inv ≫ (α_ (𝟙 t) s F.w).inv ≫ (𝟙 (𝟙 t ≫ s) ▷ F.w) ≫
          (α_ (𝟙 t) s F.w).hom ≫ 𝟙 t ◁ e.hom = 𝟙 (𝟙 t ≫ v) := by
        rw [reassoc_of% h_cancel]
        simp
      rw [reassoc_of% h_e]
      bicategory
    refine TwoCellRel.trans h1 ⟨t, 𝟙 t, 𝟙 t,
      λ_ (𝟙 t) ≪≫ (λ_ (𝟙 t)).symm ≪≫ (λ_ (𝟙 t ≫ 𝟙 t)).symm,
      λ_ (𝟙 t ≫ 𝟙 t) ≪≫ λ_ (𝟙 t) ≪≫ (λ_ (𝟙 t)).symm, hc, hid, ?_, ?_⟩
    · rw [hc_α]
      dsimp [c, TwoCellRep.compOfWitness, TwoCellRep.id, r, r']
      simp only [comp_whiskerRight, Category.assoc]
      bicategory
    · dsimp [c, TwoCellRep.compOfWitness, TwoCellRep.id, r, r']
      simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
      bicategory

end Fraction

end HomCategories

end Bicategory

end CategoryTheory
