module

public import Mathlib.Basic.Rel
public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Limits.WeakLimits.Basic
public import Mathlib.CategoryTheory.Monad.Basic

/-!
# Relational Spans, Powerset Monad, Weak Pullbacks, and Barr Relation Lifting

This module develops canonical relational span factorizations on `SetRel`, the covariant powerset
monad on `Type u` together with the Kleisli order isomorphism between binary relations and
set-valued functions, categorical weak pullback preservation
`PaperLib.CategoryTheory.Functor.PreservesWeakPullbacks` and its elementwise characterization on
`Type u`, the Barr relation lifting `PaperLib.CategoryTheory.Functor.barrLifting` and its strict
compositionality under weak pullback preservation, and coalgebra bisimulations
(`PaperLib.CategoryTheory.Endofunctor.Coalgebra.IsBarrBisimulation` and
`PaperLib.CategoryTheory.Endofunctor.Coalgebra.IsSpanBisimulation`).

## Main declarations

- `PaperLib.Function.cograph`: the converse graph relation `(Function.graph f).inv : SetRel Y X`
  of a function `f : X → Y`.
- `PaperLib.SetRel.proj₁`, `PaperLib.SetRel.proj₁_def`, `PaperLib.SetRel.proj₂`,
  `PaperLib.SetRel.proj₂_def`, `PaperLib.SetRel.cograph_proj₁_comp_graph_proj₂`: canonical span
  projections from `R : SetRel X Y`, their definitional characterizations, and the canonical span
  factorization of `R`.
- `PaperLib.SetRel.IsTotal`, `PaperLib.SetRel.IsSurjective`: left-totality and right-totality
  (surjectivity) of binary relations in `SetRel X Y`.
- `PaperLib.CategoryTheory.powersetFunctor`, `PaperLib.CategoryTheory.powersetMonad`: the covariant
  powerset endofunctor and monad on `Type u`.
- `PaperLib.SetRel.kleisliComp`, `PaperLib.SetRel.kleisliConv`, `PaperLib.SetRel.toKleisli`,
  `PaperLib.SetRel.ofKleisli`, `PaperLib.SetRel.kleisliOrderIso`, `PaperLib.SetRel.toKleisli_id`:
  Kleisli composition, converse, and the order isomorphism `SetRel X Y ≃o (X → Set Y)` intertwining
  identity, relational composition, and converse.
- `PaperLib.CategoryTheory.Functor.PreservesWeakPullbacks`,
  `PaperLib.CategoryTheory.Functor.preservesWeakPullbacks_types_iff`: preservation of weak
  pullbacks for functors between arbitrary categories, closure under composition over categories
  with pullbacks, and elementwise characterization for `Type u ⥤ Type u`.
- `PaperLib.CategoryTheory.Functor.barrLifting`,
  `PaperLib.CategoryTheory.Functor.barrLifting_comp`: the Barr relation lifting of
  `R : SetRel X Y` along `F : Type u ⥤ Type v`, its monotonicity, converse, graph, cograph,
  identity, and oplax composition laws, and strict compositionality under
  `[PaperLib.CategoryTheory.Functor.PreservesWeakPullbacks F]`.
- `PaperLib.CategoryTheory.Endofunctor.Coalgebra.IsBarrBisimulation`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.IsSpanBisimulation`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.isSpanBisimulation_iff_isBarrBisimulation`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.isBarrBisimulation_graph_iff`: Barr and
  Aczel--Mendler span bisimulations between `F`-coalgebras on `Type u`, their equivalence, and the
  graph characterization of coalgebra morphisms.

## References

* David I. Spivak, *Kleisli Database Instances*, arXiv:1209.1011 (2012) (source licensed under
  CC BY 3.0).
-/

public section

namespace PaperLib.Function

section Cograph

variable {X : Type*} {Y : Type*} {Z : Type*}

/-- The converse graph `(Function.graph f).inv : SetRel Y X` of a function `f : X → Y`, relating
`y : Y` to `x : X` when `f x = y`. -/
@[expose]
def cograph (f : X → Y) : SetRel Y X := (_root_.Function.graph f).inv

/-- Definitional characterization of `PaperLib.Function.cograph` as `(Function.graph f).inv`. -/
lemma cograph_def (f : X → Y) : cograph f = (_root_.Function.graph f).inv := rfl

/-- Membership in `PaperLib.Function.cograph f` characterizes pairs `(f x, x)`. -/
@[simp, grind =]
lemma mem_cograph {f : X → Y} {y : Y} {x : X} : (y, x) ∈ cograph f ↔ f x = y := Iff.rfl

/-- The converse of `Function.graph f` is `PaperLib.Function.cograph f`. -/
@[simp]
lemma inv_graph (f : X → Y) : (_root_.Function.graph f).inv = cograph f := rfl

/-- The converse of `PaperLib.Function.cograph f` is `Function.graph f`. -/
@[simp]
lemma inv_cograph (f : X → Y) : (cograph f).inv = _root_.Function.graph f := rfl

/-- The converse graph of the identity map on `X` is the identity relation `SetRel.id`. -/
@[simp]
theorem cograph_id : cograph (id : X → X) = _root_.SetRel.id := by
  ext ⟨x, y⟩
  simp [eq_comm]

/-- Contravariant functoriality of `PaperLib.Function.cograph` with respect to relational
composition: `cograph (f ∘ g) = (cograph f).comp (cograph g)`. -/
theorem cograph_comp (f : Y → Z) (g : X → Y) :
    cograph (f ∘ g) = (cograph f).comp (cograph g) := by
  rw [cograph_def, _root_.Function.graph_comp, _root_.SetRel.inv_comp, inv_graph, inv_graph]

end Cograph

end PaperLib.Function

namespace PaperLib.SetRel

section SpanAndTotality

variable {X : Type*} {Y : Type*} {Z : Type*}

/-- First canonical span projection `R → X` sending `p : R` to `p.1.1`. -/
@[expose]
def proj₁ (R : SetRel X Y) (p : R) : X := p.val.1

/-- Definitional characterization of the first canonical span projection
`PaperLib.SetRel.proj₁`. -/
lemma proj₁_def (R : SetRel X Y) : proj₁ R = fun p : R ↦ p.val.1 := rfl

/-- Evaluation of `PaperLib.SetRel.proj₁` on a pair `p : R`. -/
@[simp, grind =]
lemma proj₁_apply (R : SetRel X Y) (p : R) : proj₁ R p = p.val.1 := rfl

/-- Second canonical span projection `R → Y` sending `p : R` to `p.1.2`. -/
@[expose]
def proj₂ (R : SetRel X Y) (p : R) : Y := p.val.2

/-- Definitional characterization of the second canonical span projection
`PaperLib.SetRel.proj₂`. -/
lemma proj₂_def (R : SetRel X Y) : proj₂ R = fun p : R ↦ p.val.2 := rfl

/-- Evaluation of `PaperLib.SetRel.proj₂` on a pair `p : R`. -/
@[simp, grind =]
lemma proj₂_apply (R : SetRel X Y) (p : R) : proj₂ R p = p.val.2 := rfl

/-- Canonical span factorization
`(PaperLib.Function.cograph (proj₁ R)).comp (Function.graph (proj₂ R)) = R` of any binary relation
`R : SetRel X Y` through its subtype carrier `R`. -/
theorem cograph_proj₁_comp_graph_proj₂ (R : SetRel X Y) :
    (PaperLib.Function.cograph (proj₁ R)).comp (_root_.Function.graph (proj₂ R)) = R := by
  ext ⟨x, y⟩
  simp only [_root_.SetRel.mem_comp, PaperLib.Function.mem_cograph, _root_.Function.mem_graph,
    Subtype.exists, Prod.exists, proj₁_apply, proj₂_apply]
  exact ⟨fun ⟨a, b, hab, hax, hby⟩ ↦ hax ▸ hby ▸ hab, fun hxy ↦ ⟨x, y, hxy, rfl, rfl⟩⟩

/-- A binary relation `R : SetRel X Y` is total (left-total) if every `x : X` is related to at
least one `y : Y`. -/
@[expose]
def IsTotal (R : SetRel X Y) : Prop := ∀ x : X, ∃ y : Y, (x, y) ∈ R

/-- Elementwise characterization of `PaperLib.SetRel.IsTotal`. -/
@[grind =]
lemma isTotal_iff {R : SetRel X Y} : IsTotal R ↔ ∀ x : X, ∃ y : Y, (x, y) ∈ R := Iff.rfl

/-- A relation `R : SetRel X Y` is total if and only if its domain `R.dom` equals `Set.univ`. -/
theorem isTotal_iff_dom_eq_univ {R : SetRel X Y} : IsTotal R ↔ R.dom = Set.univ := by
  rw [isTotal_iff]
  simp [Set.eq_univ_iff_forall]

/-- A relation `R : SetRel X Y` is total if and only if `SetRel.id ≤ R.comp R.inv`. -/
theorem isTotal_iff_id_le_comp_inv {R : SetRel X Y} :
    IsTotal R ↔ _root_.SetRel.id ≤ R.comp R.inv := by
  constructor
  · intro h ⟨x, x'⟩ (hx : x = x')
    subst hx
    obtain ⟨y, hy⟩ := h x
    exact ⟨y, hy, hy⟩
  · intro h x
    obtain ⟨y, hy, _⟩ := h (show (x, x) ∈ _root_.SetRel.id from rfl)
    exact ⟨y, hy⟩

/-- The identity relation `SetRel.id` on `X` is total. -/
theorem isTotal_id : IsTotal (_root_.SetRel.id : SetRel X X) := fun x ↦ ⟨x, rfl⟩

/-- Relational composition preserves totality. -/
theorem IsTotal.comp {R : SetRel X Y} {S : SetRel Y Z} (hR : IsTotal R) (hS : IsTotal S) :
    IsTotal (R.comp S) :=
  fun x ↦
    let ⟨y, hy⟩ := hR x
    let ⟨z, hz⟩ := hS y
    ⟨z, y, hy, hz⟩

/-- The graph `Function.graph f` of any function `f : X → Y` is total. -/
theorem isTotal_graph (f : X → Y) : IsTotal (_root_.Function.graph f) := fun x ↦ ⟨f x, rfl⟩

/-- Positive non-vacuity witness for `PaperLib.SetRel.IsTotal` on `ULift.{u} Bool`. -/
theorem exists_isTotal.{u} : ∃ R : SetRel (ULift.{u} Bool) (ULift.{u} Bool), IsTotal R :=
  ⟨_root_.SetRel.id, isTotal_id⟩

/-- Negative non-tautology witness for `PaperLib.SetRel.IsTotal` on `ULift.{u} Bool`. -/
theorem exists_not_isTotal.{u} : ∃ R : SetRel (ULift.{u} Bool) (ULift.{u} Bool), ¬ IsTotal R :=
  ⟨∅, fun h ↦ by obtain ⟨_, hy⟩ := h (ULift.up true); exact hy⟩

/-- A binary relation `R : SetRel X Y` is surjective (right-total) if every `y : Y` has at least
one `x : X` with `(x, y) ∈ R`. -/
@[expose]
def IsSurjective (R : SetRel X Y) : Prop := ∀ y : Y, ∃ x : X, (x, y) ∈ R

/-- Elementwise characterization of `PaperLib.SetRel.IsSurjective`. -/
@[grind =]
lemma isSurjective_iff {R : SetRel X Y} : IsSurjective R ↔ ∀ y : Y, ∃ x : X, (x, y) ∈ R := Iff.rfl

/-- A relation `R : SetRel X Y` is surjective if and only if its codomain `R.cod` equals
`Set.univ`. -/
theorem isSurjective_iff_cod_eq_univ {R : SetRel X Y} : IsSurjective R ↔ R.cod = Set.univ := by
  rw [isSurjective_iff]
  simp [Set.eq_univ_iff_forall]

/-- The converse `R.inv` is surjective if and only if `R` is total. -/
@[simp high]
theorem isSurjective_inv_iff {R : SetRel X Y} : IsSurjective R.inv ↔ IsTotal R := Iff.rfl

/-- The converse `R.inv` is total if and only if `R` is surjective. -/
@[simp high]
theorem isTotal_inv_iff {R : SetRel X Y} : IsTotal R.inv ↔ IsSurjective R := Iff.rfl

/-- A relation `R : SetRel X Y` is surjective if and only if `SetRel.id ≤ R.inv.comp R`. -/
theorem isSurjective_iff_id_le_inv_comp {R : SetRel X Y} :
    IsSurjective R ↔ _root_.SetRel.id ≤ R.inv.comp R := by
  rw [← isTotal_inv_iff, isTotal_iff_id_le_comp_inv, _root_.SetRel.inv_inv]

/-- The identity relation `SetRel.id` on `X` is surjective. -/
theorem isSurjective_id : IsSurjective (_root_.SetRel.id : SetRel X X) := fun y ↦ ⟨y, rfl⟩

/-- Relational composition preserves surjectivity. -/
theorem IsSurjective.comp {R : SetRel X Y} {S : SetRel Y Z}
    (hR : IsSurjective R) (hS : IsSurjective S) : IsSurjective (R.comp S) :=
  fun z ↦
    let ⟨y, hy⟩ := hS z
    let ⟨x, hx⟩ := hR y
    ⟨x, y, hx, hy⟩

/-- The graph `Function.graph f` of `f : X → Y` is surjective as a relation if and only if `f` is
surjective as a function. -/
theorem isSurjective_graph_iff {f : X → Y} :
    IsSurjective (_root_.Function.graph f) ↔ _root_.Function.Surjective f :=
  Iff.rfl

/-- Positive non-vacuity witness for `PaperLib.SetRel.IsSurjective` on `ULift.{u} Bool`. -/
theorem exists_isSurjective.{u} :
    ∃ R : SetRel (ULift.{u} Bool) (ULift.{u} Bool), IsSurjective R :=
  ⟨_root_.SetRel.id, isSurjective_id⟩

/-- Negative non-tautology witness for `PaperLib.SetRel.IsSurjective` on `ULift.{u} Bool`. -/
theorem exists_not_isSurjective.{u} :
    ∃ R : SetRel (ULift.{u} Bool) (ULift.{u} Bool), ¬ IsSurjective R :=
  ⟨∅, fun h ↦ by obtain ⟨_, hx⟩ := h (ULift.up true); exact hx⟩

/-- On the two-element carrier `ULift.{u} Bool`, the relation
`{(ULift.up false, ULift.up false), (ULift.up true, ULift.up false)}` is left-total but not
surjective. -/
theorem isTotal_and_not_isSurjective_twoElem.{u} :
    IsTotal ({(ULift.up false, ULift.up false), (ULift.up true, ULift.up false)} :
        SetRel (ULift.{u} Bool) (ULift.{u} Bool)) ∧
      ¬ IsSurjective ({(ULift.up false, ULift.up false), (ULift.up true, ULift.up false)} :
          SetRel (ULift.{u} Bool) (ULift.{u} Bool)) := by
  refine ⟨fun ⟨b⟩ ↦ ?_, fun h ↦ ?_⟩
  · cases b
    · exact ⟨ULift.up false, Or.inl rfl⟩
    · exact ⟨ULift.up false, Or.inr rfl⟩
  · obtain ⟨x, hx⟩ := h (ULift.up true)
    rcases hx with h₀ | h₁
    · exact Bool.noConfusion (ULift.up.inj (Prod.mk.inj h₀).2)
    · exact Bool.noConfusion (ULift.up.inj (Prod.mk.inj (Set.mem_singleton_iff.mp h₁)).2)

/-- Separating witness on `ULift.{u} Bool` of a binary relation that is left-total but not
surjective. -/
theorem exists_isTotal_and_not_isSurjective.{u} :
    ∃ R : SetRel (ULift.{u} Bool) (ULift.{u} Bool), IsTotal R ∧ ¬ IsSurjective R :=
  ⟨_, isTotal_and_not_isSurjective_twoElem⟩

/-- On the two-element carrier `ULift.{u} Bool`, the relation
`{(ULift.up false, ULift.up false), (ULift.up false, ULift.up true)}` is surjective but not
left-total. -/
theorem isSurjective_and_not_isTotal_twoElem.{u} :
    IsSurjective ({(ULift.up false, ULift.up false), (ULift.up false, ULift.up true)} :
        SetRel (ULift.{u} Bool) (ULift.{u} Bool)) ∧
      ¬ IsTotal ({(ULift.up false, ULift.up false), (ULift.up false, ULift.up true)} :
          SetRel (ULift.{u} Bool) (ULift.{u} Bool)) := by
  refine ⟨fun ⟨b⟩ ↦ ?_, fun h ↦ ?_⟩
  · cases b
    · exact ⟨ULift.up false, Or.inl rfl⟩
    · exact ⟨ULift.up false, Or.inr rfl⟩
  · obtain ⟨y, hy⟩ := h (ULift.up true)
    rcases hy with h₀ | h₁
    · exact Bool.noConfusion (ULift.up.inj (Prod.mk.inj h₀).1)
    · exact Bool.noConfusion (ULift.up.inj (Prod.mk.inj (Set.mem_singleton_iff.mp h₁)).1)

/-- Separating witness on `ULift.{u} Bool` of a binary relation that is surjective but not
left-total. -/
theorem exists_isSurjective_and_not_isTotal.{u} :
    ∃ R : SetRel (ULift.{u} Bool) (ULift.{u} Bool), IsSurjective R ∧ ¬ IsTotal R :=
  ⟨_, isSurjective_and_not_isTotal_twoElem⟩

end SpanAndTotality

end PaperLib.SetRel

namespace PaperLib.CategoryTheory

section PowersetMonad

open _root_.CategoryTheory

universe u

/-- The covariant powerset endofunctor `Type u ⥤ Type u` sending `X` to `Set X` and `f : X ⟶ Y`
to direct image `Set.image f`. -/
@[expose]
def powersetFunctor : Type u ⥤ Type u where
  obj X := Set X
  map f := ↾(Set.image f)
  map_id _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun A ↦ Set.image_id A
  map_comp f g := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun A ↦ (Set.image_image g f A).symm

/-- Object action of `PaperLib.CategoryTheory.powersetFunctor` sending `X` to `Set X`. -/
@[simp, grind =]
lemma powersetFunctor_obj (X : Type u) : powersetFunctor.obj X = Set X := rfl

/-- Morphism action of `PaperLib.CategoryTheory.powersetFunctor` sending `f` to `Set.image f`. -/
@[simp, grind =]
lemma powersetFunctor_map_apply {X Y : Type u} (f : X ⟶ Y) (A : Set X) :
    (dsimp% powersetFunctor.map f A) = f '' A :=
  rfl

/-- The covariant powerset monad on `Type u`, with underlying functor `powersetFunctor`, singleton
unit `x ↦ {x}`, and union multiplication `Set.sUnion`. -/
@[expose]
def powersetMonad : Monad (Type u) where
  toFunctor := powersetFunctor
  η :=
    { app X := ↾fun x ↦ ({x} : Set X)
      naturality _ _ _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦
        Set.image_singleton.symm }
  μ :=
    { app X := ↾(Set.sUnion : Set (Set X) → Set X)
      naturality _ _ f := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦
        Set.ext fun _ ↦
          ⟨fun ⟨_, ⟨A, hA, rfl⟩, x, hx, hfx⟩ ↦ ⟨x, ⟨A, hA, hx⟩, hfx⟩,
            fun ⟨x, ⟨A, hA, hx⟩, hfx⟩ ↦ ⟨f '' A, ⟨A, hA, rfl⟩, x, hx, hfx⟩⟩ }
  assoc _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦
    Set.ext fun _ ↦
      ⟨fun ⟨_, ⟨𝒜, h𝒜, rfl⟩, B, hB, hx⟩ ↦ ⟨B, ⟨𝒜, h𝒜, hB⟩, hx⟩,
        fun ⟨B, ⟨𝒜, h𝒜, hB⟩, hx⟩ ↦ ⟨⋃₀ 𝒜, ⟨𝒜, h𝒜, rfl⟩, B, hB, hx⟩⟩
  left_unit _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun A ↦
    Set.ext fun _ ↦
      ⟨fun ⟨_, hBA, hxB⟩ ↦ Set.mem_singleton_iff.mp hBA ▸ hxB, fun hx ↦ ⟨A, rfl, hx⟩⟩
  right_unit _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦
    Set.ext fun _ ↦
      ⟨fun ⟨_, ⟨x', hx', rfl⟩, hxx'⟩ ↦ Set.mem_singleton_iff.mp hxx' ▸ hx',
        fun hx ↦ ⟨{ _ }, ⟨_, hx, rfl⟩, rfl⟩⟩

/-- Underlying functor of `PaperLib.CategoryTheory.powersetMonad` is
`PaperLib.CategoryTheory.powersetFunctor`. -/
@[simp, grind =]
lemma powersetMonad_toFunctor : (powersetMonad.{u} : Type u ⥤ Type u) = powersetFunctor.{u} := rfl

/-- Evaluation of the unit component `powersetMonad.η.app X` at `x : X`. -/
@[simp, grind =]
lemma powersetMonad_η_app_apply (X : Type u) (x : X) :
    (dsimp% powersetMonad.η.app X x) = ({x} : Set X) :=
  rfl

/-- Evaluation of the multiplication component `powersetMonad.μ.app X` at `𝒜 : Set (Set X)`. -/
@[simp, grind =]
lemma powersetMonad_μ_app_apply (X : Type u) (𝒜 : Set (Set X)) :
    (dsimp% powersetMonad.μ.app X 𝒜) = ⋃₀ 𝒜 :=
  rfl

end PowersetMonad

end PaperLib.CategoryTheory

namespace PaperLib.SetRel

section Kleisli

variable {X : Type*} {Y : Type*} {Z : Type*}

/-- Kleisli composition `fun x ↦ ⋃₀ (g '' f x)` of powerset Kleisli maps `f : X → Set Y` and
`g : Y → Set Z`. -/
@[expose]
def kleisliComp (g : Y → Set Z) (f : X → Set Y) : X → Set Z := fun x ↦ ⋃₀ (g '' f x)

/-- Definitional characterization of `PaperLib.SetRel.kleisliComp`. -/
lemma kleisliComp_def (g : Y → Set Z) (f : X → Set Y) :
    kleisliComp g f = fun x ↦ ⋃₀ (g '' f x) :=
  rfl

/-- Membership characterization for Kleisli composition `PaperLib.SetRel.kleisliComp`. -/
@[grind =]
lemma mem_kleisliComp_iff {g : Y → Set Z} {f : X → Set Y} {x : X} {z : Z} :
    z ∈ kleisliComp g f x ↔ ∃ y ∈ f x, z ∈ g y :=
  ⟨fun ⟨_, ⟨y, hy, rfl⟩, hz⟩ ↦ ⟨y, hy, hz⟩, fun ⟨y, hy, hz⟩ ↦ ⟨g y, ⟨y, hy, rfl⟩, hz⟩⟩

/-- Converse (transpose) `fun y ↦ {x : X | y ∈ f x}` of a powerset Kleisli map `f : X → Set Y`. -/
@[expose]
def kleisliConv (f : X → Set Y) : Y → Set X := fun y ↦ {x : X | y ∈ f x}

/-- Definitional characterization of `PaperLib.SetRel.kleisliConv`. -/
lemma kleisliConv_def (f : X → Set Y) : kleisliConv f = fun y ↦ {x : X | y ∈ f x} := rfl

/-- Membership characterization for `PaperLib.SetRel.kleisliConv`. -/
@[simp, grind =]
lemma mem_kleisliConv_iff {f : X → Set Y} {y : Y} {x : X} :
    x ∈ kleisliConv f y ↔ y ∈ f x :=
  Iff.rfl

/-- The powerset Kleisli map `X → Set Y` associated to `R : SetRel X Y`, sending `x` to
`{y : Y | (x, y) ∈ R}`. -/
@[expose]
def toKleisli (R : SetRel X Y) : X → Set Y := fun x ↦ {y : Y | (x, y) ∈ R}

/-- Definitional characterization of `PaperLib.SetRel.toKleisli`. -/
lemma toKleisli_def (R : SetRel X Y) : toKleisli R = fun x ↦ {y : Y | (x, y) ∈ R} := rfl

/-- Membership characterization for `PaperLib.SetRel.toKleisli`. -/
@[simp, grind =]
lemma mem_toKleisli {R : SetRel X Y} {x : X} {y : Y} : y ∈ toKleisli R x ↔ (x, y) ∈ R := Iff.rfl

/-- The binary relation `{p : X × Y | p.2 ∈ f p.1} : SetRel X Y` associated to `f : X → Set Y`. -/
@[expose]
def ofKleisli (f : X → Set Y) : SetRel X Y := {p : X × Y | p.2 ∈ f p.1}

/-- Definitional characterization of `PaperLib.SetRel.ofKleisli`. -/
lemma ofKleisli_def (f : X → Set Y) : ofKleisli f = {p : X × Y | p.2 ∈ f p.1} := rfl

/-- Membership characterization for `PaperLib.SetRel.ofKleisli`. -/
@[simp, grind =]
lemma mem_ofKleisli {f : X → Set Y} {x : X} {y : Y} : (x, y) ∈ ofKleisli f ↔ y ∈ f x := Iff.rfl

/-- Canonical order isomorphism `SetRel X Y ≃o (X → Set Y)` between binary relations and powerset
Kleisli morphisms. -/
@[expose]
def kleisliOrderIso (X : Type*) (Y : Type*) : SetRel X Y ≃o (X → Set Y) where
  toFun := toKleisli
  invFun := ofKleisli
  left_inv _ := Set.ext fun ⟨_, _⟩ ↦ Iff.rfl
  right_inv _ := funext fun _ ↦ Set.ext fun _ ↦ Iff.rfl
  map_rel_iff' := ⟨fun h ⟨x, _⟩ hxy ↦ h x hxy, fun h _ _ hxy ↦ h hxy⟩

/-- Forward application of `PaperLib.SetRel.kleisliOrderIso` returns `toKleisli R`. -/
@[simp]
lemma kleisliOrderIso_apply (R : SetRel X Y) : kleisliOrderIso X Y R = toKleisli R := rfl

/-- Inverse application of `PaperLib.SetRel.kleisliOrderIso` returns
`PaperLib.SetRel.ofKleisli f`. -/
@[simp]
lemma kleisliOrderIso_symm_apply (f : X → Set Y) : (kleisliOrderIso X Y).symm f = ofKleisli f :=
  rfl

/-- `PaperLib.SetRel.toKleisli` maps the identity relation `SetRel.id` on `X` to the singleton
Kleisli unit `fun x ↦ {x}`. -/
@[simp]
theorem toKleisli_id (X : Type*) :
    toKleisli (_root_.SetRel.id : SetRel X X) = fun x ↦ ({x} : Set X) := by
  funext x
  exact Set.ext fun y ↦ eq_comm

/-- `PaperLib.SetRel.ofKleisli` maps the singleton Kleisli unit `fun x ↦ {x}` to the identity
relation `SetRel.id`. -/
@[simp]
theorem ofKleisli_singleton (X : Type*) :
    ofKleisli (fun x : X ↦ ({x} : Set X)) = _root_.SetRel.id := by
  ext ⟨x, y⟩
  exact eq_comm

/-- `PaperLib.SetRel.toKleisli` intertwines relational composition `SetRel.comp` with
`PaperLib.SetRel.kleisliComp`. -/
theorem toKleisli_comp (R : SetRel X Y) (S : SetRel Y Z) :
    toKleisli (R.comp S) = kleisliComp (toKleisli S) (toKleisli R) := by
  funext x
  exact Set.ext fun z ↦ by simp [mem_kleisliComp_iff]

/-- `PaperLib.SetRel.ofKleisli` intertwines `PaperLib.SetRel.kleisliComp` with relational
composition `SetRel.comp`. -/
theorem ofKleisli_kleisliComp (g : Y → Set Z) (f : X → Set Y) :
    ofKleisli (kleisliComp g f) = (ofKleisli f).comp (ofKleisli g) := by
  ext ⟨x, z⟩
  simp [mem_kleisliComp_iff]

/-- `PaperLib.SetRel.toKleisli` intertwines relational converse `SetRel.inv` with
`PaperLib.SetRel.kleisliConv`. -/
theorem toKleisli_inv (R : SetRel X Y) : toKleisli R.inv = kleisliConv (toKleisli R) := rfl

/-- `PaperLib.SetRel.ofKleisli` intertwines `PaperLib.SetRel.kleisliConv` with relational converse
`SetRel.inv`. -/
theorem ofKleisli_kleisliConv (f : X → Set Y) : ofKleisli (kleisliConv f) = (ofKleisli f).inv :=
  rfl

end Kleisli

section KleisliPowersetMonad

open scoped _root_.CategoryTheory

universe u

/-- Pointwise agreement between `toKleisli (SetRel.id : SetRel X X)` and the unit component
`PaperLib.CategoryTheory.powersetMonad.η.app X` on `Type u`. -/
theorem toKleisli_id_eq_powersetMonad_η (X : Type u) (x : X) :
    toKleisli (_root_.SetRel.id : SetRel X X) x =
      PaperLib.CategoryTheory.powersetMonad.η.app X x := by
  simp

/-- Pointwise agreement between `PaperLib.SetRel.kleisliComp g f` and Kleisli composition via
`PaperLib.CategoryTheory.powersetFunctor.map` and `PaperLib.CategoryTheory.powersetMonad.μ` on
`Type u`. -/
theorem kleisliComp_eq_powersetMonad_μ {X Y Z : Type u} (g : Y → Set Z) (f : X → Set Y) (x : X) :
    kleisliComp g f x =
      PaperLib.CategoryTheory.powersetMonad.μ.app Z
        (PaperLib.CategoryTheory.powersetFunctor.map (↾g) (f x)) :=
  rfl

end KleisliPowersetMonad

end PaperLib.SetRel

namespace PaperLib.CategoryTheory.Functor

open _root_.CategoryTheory

section PreservesWeakPullbacks

variable {C : Type*} [Category* C] {D : Type*} [Category* D]

/-- A functor `F : C ⥤ D` preserves weak pullbacks if it maps every limit pullback cone in `C` to
a weak limit cone in `D`. -/
class PreservesWeakPullbacks (F : C ⥤ D) : Prop where
  /-- Image of any limit pullback cone under `F` is a weak limit cone. -/
  preservesWeakPullback :
    ∀ {X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z} (c : Limits.PullbackCone f g),
      Limits.IsLimit c → Nonempty (Limits.IsWeakLimit (F.mapCone c))

/-- Any functor preserving limits of shape `Limits.WalkingCospan` preserves weak pullbacks. -/
instance instPreservesWeakPullbacksOfPreservesLimitsOfShape (F : C ⥤ D)
    [Limits.PreservesLimitsOfShape Limits.WalkingCospan F] :
    PreservesWeakPullbacks F where
  preservesWeakPullback _ hc := ⟨(Limits.isLimitOfPreserves F hc).isWeakLimit⟩

/-- The identity functor `𝟭 C` on any category `C` preserves weak pullbacks. -/
theorem PreservesWeakPullbacks.id (C : Type*) [Category* C] : PreservesWeakPullbacks (𝟭 C) :=
  inferInstance

/-- Composition of weak-pullback-preserving functors `F : C ⥤ D` and `G : D ⥤ E` preserves weak
pullbacks whenever the intermediate category `D` has pullbacks. -/
theorem PreservesWeakPullbacks.comp {E : Type*} [Category* E] [Limits.HasPullbacks D]
    (F : C ⥤ D) (G : D ⥤ E) [PreservesWeakPullbacks F] [PreservesWeakPullbacks G] :
    PreservesWeakPullbacks (F ⋙ G) where
  preservesWeakPullback {X Y Z f g} c hc := by
    obtain ⟨hwF⟩ := PreservesWeakPullbacks.preservesWeakPullback (F := F) c hc
    let d : Limits.PullbackCone (F.map f) (F.map g) := Limits.pullback.cone (F.map f) (F.map g)
    have hd : Limits.IsLimit d := Limits.pullback.isLimit (F.map f) (F.map g)
    obtain ⟨hwG⟩ := PreservesWeakPullbacks.preservesWeakPullback (F := G) d hd
    let dF : Limits.Cone (Limits.cospan f g ⋙ F) :=
      (Limits.Cone.postcompose (Limits.cospanCompIso F f g).inv).obj d
    let s : d.pt ⟶ F.obj c.pt := hwF.lift dF
    have hs_left : s ≫ F.map c.fst = d.fst := by
      simpa [dF] using hwF.fac dF .left
    have hs_right : s ≫ F.map c.snd = d.snd := by
      simpa [dF] using hwF.fac dF .right
    let toConeG (t : Limits.Cone (Limits.cospan f g ⋙ (F ⋙ G))) :
        Limits.Cone (Limits.cospan (F.map f) (F.map g) ⋙ G) :=
      (Limits.Cone.postcompose (Limits.cospanCompIso G (F.map f) (F.map g)).inv).obj
        (Limits.PullbackCone.mk (t.π.app .left) (t.π.app .right)
          ((t.w Limits.WalkingCospan.Hom.inl).trans (t.w Limits.WalkingCospan.Hom.inr).symm))
    refine ⟨{ lift := fun t ↦ hwG.lift (toConeG t) ≫ G.map s, fac := ?_ }⟩
    intro t j
    dsimp only [_root_.CategoryTheory.Functor.comp_obj, _root_.CategoryTheory.Functor.mapCone_pt,
      _root_.CategoryTheory.Functor.mapCone_π_app, _root_.CategoryTheory.Functor.comp_map]
    match j with
    | .left =>
      rw [Category.assoc, ← G.map_comp, hs_left]
      simpa [toConeG] using hwG.fac (toConeG t) .left
    | .right =>
      rw [Category.assoc, ← G.map_comp, hs_right]
      simpa [toConeG] using hwG.fac (toConeG t) .right
    | .one =>
      have hc_inl : c.fst ≫ f = c.π.app .one := c.w Limits.WalkingCospan.Hom.inl
      have hu_left : hwG.lift (toConeG t) ≫ G.map d.fst = t.π.app .left := by
        simpa [toConeG] using hwG.fac (toConeG t) .left
      rw [← hc_inl, F.map_comp, G.map_comp, ← Category.assoc, Category.assoc _ (G.map s) _,
        ← G.map_comp, hs_left, hu_left]
      exact t.w Limits.WalkingCospan.Hom.inl

end PreservesWeakPullbacks

section TypesWeakPullbacks

universe u

/-- Elementwise characterization of `PaperLib.CategoryTheory.Functor.PreservesWeakPullbacks` for an
endofunctor `F : Type u ⥤ Type u`: every pair of elements `a : F.obj X` and `b : F.obj Y` with
`F.map (↾f) a = F.map (↾g) b` lifts to `F.obj (Limits.Types.PullbackObj (↾f) (↾g))`. -/
theorem preservesWeakPullbacks_types_iff (F : Type u ⥤ Type u) :
    PreservesWeakPullbacks F ↔
      ∀ ⦃X Y Z : Type u⦄ (f : X → Z) (g : Y → Z) (a : F.obj X) (b : F.obj Y),
        F.map (↾f) a = F.map (↾g) b →
          ∃ w : F.obj (Limits.Types.PullbackObj (↾f) (↾g)),
            F.map (Limits.Types.pullbackCone (↾f) (↾g)).fst w = a ∧
              F.map (Limits.Types.pullbackCone (↾f) (↾g)).snd w = b := by
  constructor
  · intro hF X Y Z f g a b hab
    obtain ⟨hw⟩ := hF.preservesWeakPullback (Limits.Types.pullbackCone (↾f) (↾g))
      (Limits.Types.pullbackLimitCone (↾f) (↾g)).isLimit
    let s₀ : Limits.PullbackCone (F.map (↾f)) (F.map (↾g)) :=
      Limits.PullbackCone.mk (W := PUnit.{u + 1}) (↾fun _ ↦ a) (↾fun _ ↦ b)
        (TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ hab)
    let s : Limits.Cone (Limits.cospan (↾f) (↾g) ⋙ F) :=
      (Limits.Cone.postcompose (Limits.cospanCompIso F (↾f) (↾g)).inv).obj s₀
    refine ⟨hw.lift s PUnit.unit, ?_, ?_⟩
    · exact types_congr_hom (hw.fac s .left) PUnit.unit
    · exact types_congr_hom (hw.fac s .right) PUnit.unit
  · intro h
    refine ⟨fun {X Y Z f g} c hc ↦ ?_⟩
    let c₀ := Limits.Types.pullbackCone f g
    have hc₀ : Limits.IsLimit c₀ := (Limits.Types.pullbackLimitCone f g).isLimit
    let iso : F.mapCone c₀ ≅ F.mapCone c :=
      (Limits.Cone.functoriality _ F).mapIso (Limits.IsLimit.uniqueUpToIso hc₀ hc)
    suffices h₀ : Nonempty (Limits.IsWeakLimit (F.mapCone c₀)) by
      obtain ⟨hw₀⟩ := h₀
      exact ⟨hw₀.ofIsoWeakLimit iso⟩
    classical
    have lift_exists : ∀ (s : Limits.Cone (Limits.cospan f g ⋙ F)) (x : s.pt),
        ∃ w : F.obj (Limits.Types.PullbackObj (↾(f : X → Z)) (↾(g : Y → Z))),
          F.map (Limits.Types.pullbackCone (↾(f : X → Z)) (↾(g : Y → Z))).fst w =
              s.π.app .left x ∧
            F.map (Limits.Types.pullbackCone (↾(f : X → Z)) (↾(g : Y → Z))).snd w =
              s.π.app .right x := by
      intro s x
      apply h (f : X → Z) (g : Y → Z) (s.π.app .left x) (s.π.app .right x)
      have hl := types_congr_hom (s.w Limits.WalkingCospan.Hom.inl) x
      have hr := types_congr_hom (s.w Limits.WalkingCospan.Hom.inr) x
      exact hl.trans hr.symm
    let liftFn (s : Limits.Cone (Limits.cospan f g ⋙ F)) : s.pt ⟶ F.obj c₀.pt :=
      ↾fun x ↦ Classical.choose (lift_exists s x)
    have hleft (s : Limits.Cone (Limits.cospan f g ⋙ F)) :
        liftFn s ≫ F.map c₀.fst = s.π.app .left :=
      TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦
        (Classical.choose_spec (lift_exists s x)).1
    have hright (s : Limits.Cone (Limits.cospan f g ⋙ F)) :
        liftFn s ≫ F.map c₀.snd = s.π.app .right :=
      TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦
        (Classical.choose_spec (lift_exists s x)).2
    refine ⟨{ lift := liftFn, fac := ?_ }⟩
    intro s j
    dsimp only [_root_.CategoryTheory.Functor.mapCone_π_app]
    match j with
    | .left => exact hleft s
    | .right => exact hright s
    | .one =>
      rw [← c₀.w Limits.WalkingCospan.Hom.inl, F.map_comp, ← Category.assoc, hleft s]
      exact s.w Limits.WalkingCospan.Hom.inl

/-- Positive non-vacuity witness for `PaperLib.CategoryTheory.Functor.PreservesWeakPullbacks` on
`Type u`. -/
theorem exists_preservesWeakPullbacks : ∃ F : Type u ⥤ Type u, PreservesWeakPullbacks F :=
  ⟨𝟭 (Type u), inferInstance⟩

/-- Negative non-tautology witness for `PaperLib.CategoryTheory.Functor.PreservesWeakPullbacks` on
`Type u`, witnessed by the contravariant-preimage neighborhood endofunctor `X ↦ Set (Set X)`. -/
theorem exists_not_preservesWeakPullbacks : ∃ F : Type u ⥤ Type u, ¬ PreservesWeakPullbacks F := by
  let F : Type u ⥤ Type u :=
    { obj X := Set (Set X)
      map f := ↾fun U ↦ {v : Set _ | f ⁻¹' v ∈ U} }
  refine ⟨F, fun hF ↦ ?_⟩
  have hElem := (preservesWeakPullbacks_types_iff F).mp hF
  let f : ULift.{u} Bool → ULift.{u} Bool := fun _ ↦ ULift.up true
  let g : ULift.{u} Bool → ULift.{u} Bool := fun _ ↦ ULift.up false
  let a : Set (Set (ULift.{u} Bool)) := {u | ULift.up true ∈ u ∧ ULift.up false ∉ u}
  let b : Set (Set (ULift.{u} Bool)) := ∅
  have hfg : F.map (↾f) a = F.map (↾g) b :=
    Set.ext fun _ ↦ ⟨fun ⟨h₁, h₂⟩ ↦ (h₂ h₁).elim, False.elim⟩
  obtain ⟨w, hw₁, hw₂⟩ := hElem f g a b hfg
  have hproj : (Limits.Types.pullbackCone (↾f) (↾g)).fst =
      (Limits.Types.pullbackCone (↾f) (↾g)).snd :=
    TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun p ↦ Bool.noConfusion (ULift.up.inj p.property)
  have hab : a = b := hw₁.symm.trans ((congrArg (fun k ↦ F.map k w) hproj).trans hw₂)
  have ha : ({ULift.up true} : Set (ULift.{u} Bool)) ∈ a :=
    ⟨rfl, fun h ↦ Bool.noConfusion (ULift.up.inj h)⟩
  rw [hab] at ha
  exact ha

end TypesWeakPullbacks

section BarrLifting

universe u v

variable (F : Type u ⥤ Type v) {X Y Z : Type u}

private lemma map_ofHom_id_apply (w : F.obj X) : F.map (↾(id : X → X)) w = w := by
  rw [show ↾(id : X → X) = 𝟙 X from rfl, _root_.CategoryTheory.Functor.map_id, types_id_apply]

private lemma map_ofHom_comp_apply (f : X → Y) (g : Y → Z) (w : F.obj X) :
    F.map (↾(g ∘ f)) w = F.map (↾g) (F.map (↾f) w) := by
  rw [show ↾(g ∘ f) = ↾f ≫ ↾g from rfl, _root_.CategoryTheory.Functor.map_comp, types_comp_apply]

/-- The Barr relation lifting `barrLifting F R : SetRel (F.obj X) (F.obj Y)` of a binary relation
`R : SetRel X Y` along a functor `F : Type u ⥤ Type v`, defined via the canonical span of `R` as
`(PaperLib.Function.cograph (F.map (↾PaperLib.SetRel.proj₁ R))).comp
(Function.graph (F.map (↾PaperLib.SetRel.proj₂ R)))`. -/
@[expose]
def barrLifting (R : SetRel X Y) : SetRel (F.obj X) (F.obj Y) :=
  (PaperLib.Function.cograph (F.map (↾PaperLib.SetRel.proj₁ R))).comp
    (_root_.Function.graph (F.map (↾PaperLib.SetRel.proj₂ R)))

/-- Definitional span-factorization formula for `PaperLib.CategoryTheory.Functor.barrLifting`. -/
lemma barrLifting_def (R : SetRel X Y) :
    barrLifting F R =
      (PaperLib.Function.cograph (F.map (↾PaperLib.SetRel.proj₁ R))).comp
        (_root_.Function.graph (F.map (↾PaperLib.SetRel.proj₂ R))) :=
  rfl

/-- Elementwise membership characterization of the Barr relation lifting `barrLifting F R`. -/
@[grind =]
lemma mem_barrLifting {F : Type u ⥤ Type v} {X Y : Type u} {R : SetRel X Y}
    {a : F.obj X} {b : F.obj Y} :
    (a, b) ∈ barrLifting F R ↔
      ∃ w : F.obj R,
        F.map (↾PaperLib.SetRel.proj₁ R) w = a ∧ F.map (↾PaperLib.SetRel.proj₂ R) w = b :=
  Iff.rfl

/-- Monotonicity of the Barr relation lifting: `R ≤ S` implies
`barrLifting F R ≤ barrLifting F S`. -/
theorem barrLifting_mono {R S : SetRel X Y} (h : R ≤ S) :
    barrLifting F R ≤ barrLifting F S := by
  rintro ⟨a, b⟩ hab
  rw [mem_barrLifting] at hab ⊢
  obtain ⟨w, rfl, rfl⟩ := hab
  let incl : R → S := fun p ↦ ⟨p.val, h p.property⟩
  refine ⟨F.map (↾incl) w, ?_, ?_⟩
  · rw [← map_ofHom_comp_apply]; rfl
  · rw [← map_ofHom_comp_apply]; rfl

/-- The Barr relation lifting commutes with relational converse `SetRel.inv`. -/
@[simp]
theorem barrLifting_inv (R : SetRel X Y) : barrLifting F R.inv = (barrLifting F R).inv := by
  have hle : ∀ {A B : Type u} (T : SetRel A B),
      (barrLifting F T).inv ≤ barrLifting F T.inv := by
    rintro A B T ⟨b, a⟩ hab
    rw [_root_.SetRel.mem_inv, mem_barrLifting] at hab
    rw [mem_barrLifting]
    obtain ⟨w, rfl, rfl⟩ := hab
    let sw : T → T.inv := fun p ↦ ⟨p.val.swap, p.property⟩
    refine ⟨F.map (↾sw) w, ?_, ?_⟩
    · rw [← map_ofHom_comp_apply]; rfl
    · rw [← map_ofHom_comp_apply]; rfl
  exact le_antisymm (fun ⟨b, a⟩ hab ↦ @hle Y X R.inv (a, b) hab) (hle R)

/-- The Barr relation lifting of `Function.graph f` is `Function.graph (F.map (↾f))`. -/
@[simp]
theorem barrLifting_graph (f : X → Y) :
    barrLifting F (_root_.Function.graph f) = _root_.Function.graph (F.map (↾f)) := by
  ext ⟨a, b⟩
  simp only [mem_barrLifting, _root_.Function.mem_graph]
  let sec : X → _root_.Function.graph f := fun x ↦ ⟨(x, f x), rfl⟩
  constructor
  · rintro ⟨w, rfl, rfl⟩
    have hsec : sec ∘ PaperLib.SetRel.proj₁ (_root_.Function.graph f) = id := by
      funext ⟨⟨x, y⟩, (h : f x = y)⟩
      subst h
      rfl
    have hcomp := map_ofHom_comp_apply F (PaperLib.SetRel.proj₁ (_root_.Function.graph f)) sec w
    rw [hsec, map_ofHom_id_apply] at hcomp
    have h2 := map_ofHom_comp_apply F sec (PaperLib.SetRel.proj₂ (_root_.Function.graph f))
      (F.map (↾PaperLib.SetRel.proj₁ (_root_.Function.graph f)) w)
    change F.map (↾f) (F.map (↾PaperLib.SetRel.proj₁ (_root_.Function.graph f)) w) =
      F.map (↾PaperLib.SetRel.proj₂ (_root_.Function.graph f))
        (F.map (↾sec) (F.map (↾PaperLib.SetRel.proj₁ (_root_.Function.graph f)) w)) at h2
    rwa [← hcomp] at h2
  · rintro rfl
    refine ⟨F.map (↾sec) a, ?_, ?_⟩
    · rw [← map_ofHom_comp_apply]
      exact map_ofHom_id_apply F a
    · rw [← map_ofHom_comp_apply]; rfl

/-- The Barr relation lifting of `PaperLib.Function.cograph f` is
`PaperLib.Function.cograph (F.map (↾f))`. -/
@[simp]
theorem barrLifting_cograph (f : X → Y) :
    barrLifting F (PaperLib.Function.cograph f) = PaperLib.Function.cograph (F.map (↾f)) := by
  rw [PaperLib.Function.cograph_def, barrLifting_inv, barrLifting_graph,
    PaperLib.Function.inv_graph]

/-- The Barr relation lifting preserves the identity relation `SetRel.id`. -/
@[simp]
theorem barrLifting_id (X : Type u) :
    barrLifting F (_root_.SetRel.id : SetRel X X) = _root_.SetRel.id := by
  rw [← _root_.Function.graph_id, barrLifting_graph]
  ext ⟨a, b⟩
  simp [map_ofHom_id_apply]

/-- Oplax compositionality of the Barr relation lifting for any functor `F : Type u ⥤ Type v`:
`barrLifting F (R.comp S) ≤ (barrLifting F R).comp (barrLifting F S)`. -/
theorem barrLifting_comp_le (R : SetRel X Y) (S : SetRel Y Z) :
    barrLifting F (R.comp S) ≤ (barrLifting F R).comp (barrLifting F S) := by
  rintro ⟨a, c⟩ hac
  rw [mem_barrLifting] at hac
  rw [_root_.SetRel.mem_comp]
  obtain ⟨w, rfl, rfl⟩ := hac
  classical
  let s : ↥(R.comp S) →
      Limits.Types.PullbackObj (↾PaperLib.SetRel.proj₂ R) (↾PaperLib.SetRel.proj₁ S) := fun p ↦
    ⟨(⟨(p.val.1, Classical.choose p.property), (Classical.choose_spec p.property).1⟩,
      ⟨(Classical.choose p.property, p.val.2), (Classical.choose_spec p.property).2⟩), rfl⟩
  let fst :
      Limits.Types.PullbackObj (↾PaperLib.SetRel.proj₂ R) (↾PaperLib.SetRel.proj₁ S) → R :=
    fun q ↦ q.val.1
  let snd :
      Limits.Types.PullbackObj (↾PaperLib.SetRel.proj₂ R) (↾PaperLib.SetRel.proj₁ S) → S :=
    fun q ↦ q.val.2
  refine ⟨F.map (↾(PaperLib.SetRel.proj₂ R ∘ fst ∘ s)) w, ?_, ?_⟩
  · rw [mem_barrLifting]
    refine ⟨F.map (↾(fst ∘ s)) w, ?_, ?_⟩
    · rw [← map_ofHom_comp_apply]; rfl
    · rw [← map_ofHom_comp_apply]
  · rw [mem_barrLifting]
    refine ⟨F.map (↾(snd ∘ s)) w, ?_, ?_⟩
    · rw [← map_ofHom_comp_apply]; rfl
    · rw [← map_ofHom_comp_apply]; rfl

end BarrLifting

section BarrLiftingComp

universe u

/-- Strict functoriality of the Barr relation lifting under weak pullback preservation: when
`F : Type u ⥤ Type u` satisfies `[PreservesWeakPullbacks F]`, `barrLifting F` preserves relational
composition. -/
theorem barrLifting_comp (F : Type u ⥤ Type u) [PreservesWeakPullbacks F] {X Y Z : Type u}
    (R : SetRel X Y) (S : SetRel Y Z) :
    barrLifting F (R.comp S) = (barrLifting F R).comp (barrLifting F S) := by
  refine le_antisymm (barrLifting_comp_le F R S) ?_
  rintro ⟨a, c⟩ hac
  simp only [_root_.SetRel.mem_comp, mem_barrLifting] at hac ⊢
  obtain ⟨b, ⟨w₁, rfl, rfl⟩, ⟨w₂, hb, rfl⟩⟩ := hac
  obtain ⟨w, hw₁, hw₂⟩ :=
    ((preservesWeakPullbacks_types_iff F).mp ‹_›)
      (PaperLib.SetRel.proj₂ R) (PaperLib.SetRel.proj₁ S) w₁ w₂ hb.symm
  let toComp :
      Limits.Types.PullbackObj (↾PaperLib.SetRel.proj₂ R) (↾PaperLib.SetRel.proj₁ S) →
        ↥(R.comp S) := fun p ↦
    ⟨(p.val.1.val.1, p.val.2.val.2), ⟨p.val.1.val.2, p.val.1.property, by
      have hp : p.val.1.val.2 = p.val.2.val.1 := p.property
      exact hp.symm ▸ p.val.2.property⟩⟩
  let fst :
      Limits.Types.PullbackObj (↾PaperLib.SetRel.proj₂ R) (↾PaperLib.SetRel.proj₁ S) → R :=
    fun p ↦ p.val.1
  let snd :
      Limits.Types.PullbackObj (↾PaperLib.SetRel.proj₂ R) (↾PaperLib.SetRel.proj₁ S) → S :=
    fun p ↦ p.val.2
  refine ⟨F.map (↾toComp) w, ?_, ?_⟩
  · rw [← map_ofHom_comp_apply,
      show PaperLib.SetRel.proj₁ (R.comp S) ∘ toComp = PaperLib.SetRel.proj₁ R ∘ fst from rfl,
      map_ofHom_comp_apply]
    exact congrArg (F.map (↾PaperLib.SetRel.proj₁ R)) hw₁
  · rw [← map_ofHom_comp_apply,
      show PaperLib.SetRel.proj₂ (R.comp S) ∘ toComp = PaperLib.SetRel.proj₂ S ∘ snd from rfl,
      map_ofHom_comp_apply]
    exact congrArg (F.map (↾PaperLib.SetRel.proj₂ S)) hw₂

end BarrLiftingComp

end PaperLib.CategoryTheory.Functor

namespace PaperLib.CategoryTheory.Endofunctor.Coalgebra

open _root_.CategoryTheory

section Bisimulation

universe u

variable {F : Type u ⥤ Type u}

/-- A relation `R : SetRel α.V β.V` between `F`-coalgebras `α` and `β` on `Type u` is a Barr
bisimulation if `(x, y) ∈ R` implies
`(α.str x, β.str y) ∈ PaperLib.CategoryTheory.Functor.barrLifting F R`. -/
@[expose]
def IsBarrBisimulation (α β : _root_.CategoryTheory.Endofunctor.Coalgebra F)
    (R : SetRel α.V β.V) : Prop :=
  ∀ ⦃x : α.V⦄ ⦃y : β.V⦄,
    (x, y) ∈ R → (α.str x, β.str y) ∈ PaperLib.CategoryTheory.Functor.barrLifting F R

/-- Explicit characterization of `PaperLib.CategoryTheory.Endofunctor.Coalgebra.IsBarrBisimulation`.
-/
@[grind =]
lemma isBarrBisimulation_iff {α β : _root_.CategoryTheory.Endofunctor.Coalgebra F}
    {R : SetRel α.V β.V} :
    IsBarrBisimulation α β R ↔
      ∀ ⦃x : α.V⦄ ⦃y : β.V⦄,
        (x, y) ∈ R → (α.str x, β.str y) ∈ PaperLib.CategoryTheory.Functor.barrLifting F R :=
  Iff.rfl

/-- A relation `R : SetRel α.V β.V` between `F`-coalgebras `α` and `β` on `Type u` is an
Aczel--Mendler span bisimulation if the subtype carrier `R` admits an `F`-coalgebra structure map
`γ : (R : Type u) ⟶ F.obj R` making both projections `PaperLib.SetRel.proj₁ R` and
`PaperLib.SetRel.proj₂ R` coalgebra morphisms. -/
@[expose]
def IsSpanBisimulation (α β : _root_.CategoryTheory.Endofunctor.Coalgebra F)
    (R : SetRel α.V β.V) : Prop :=
  ∃ γ : (R : Type u) ⟶ F.obj R,
    γ ≫ F.map (↾PaperLib.SetRel.proj₁ R) = ↾PaperLib.SetRel.proj₁ R ≫ α.str ∧
      γ ≫ F.map (↾PaperLib.SetRel.proj₂ R) = ↾PaperLib.SetRel.proj₂ R ≫ β.str

/-- Explicit characterization of `PaperLib.CategoryTheory.Endofunctor.Coalgebra.IsSpanBisimulation`.
-/
@[grind =]
lemma isSpanBisimulation_iff {α β : _root_.CategoryTheory.Endofunctor.Coalgebra F}
    {R : SetRel α.V β.V} :
    IsSpanBisimulation α β R ↔
      ∃ γ : (R : Type u) ⟶ F.obj R,
        γ ≫ F.map (↾PaperLib.SetRel.proj₁ R) = ↾PaperLib.SetRel.proj₁ R ≫ α.str ∧
          γ ≫ F.map (↾PaperLib.SetRel.proj₂ R) = ↾PaperLib.SetRel.proj₂ R ≫ β.str :=
  Iff.rfl

/-- Aczel--Mendler span bisimulations coincide with Barr bisimulations for any endofunctor
`F : Type u ⥤ Type u`. -/
theorem isSpanBisimulation_iff_isBarrBisimulation
    (α β : _root_.CategoryTheory.Endofunctor.Coalgebra F) (R : SetRel α.V β.V) :
    IsSpanBisimulation α β R ↔ IsBarrBisimulation α β R := by
  constructor
  · rintro ⟨γ, h₁, h₂⟩ x y hxy
    let p : R := ⟨(x, y), hxy⟩
    exact ⟨γ p, types_congr_hom h₁ p, types_congr_hom h₂ p⟩
  · intro h
    classical
    have hw : ∀ p : R,
        ∃ w : F.obj R,
          F.map (↾PaperLib.SetRel.proj₁ R) w = α.str p.val.1 ∧
            F.map (↾PaperLib.SetRel.proj₂ R) w = β.str p.val.2 :=
      fun p ↦ PaperLib.CategoryTheory.Functor.mem_barrLifting.mp (h p.property)
    refine ⟨↾fun p ↦ Classical.choose (hw p), ?_, ?_⟩
    · exact TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun p ↦ (Classical.choose_spec (hw p)).1
    · exact TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun p ↦ (Classical.choose_spec (hw p)).2

/-- The graph `Function.graph f` of a map `f : α.V → β.V` is a Barr bisimulation between `α` and
`β` if and only if `↾f` satisfies the coalgebra morphism commutativity condition
`α.str ≫ F.map (↾f) = ↾f ≫ β.str`. -/
theorem isBarrBisimulation_graph_iff (α β : _root_.CategoryTheory.Endofunctor.Coalgebra F)
    (f : α.V → β.V) :
    IsBarrBisimulation α β (_root_.Function.graph f) ↔ α.str ≫ F.map (↾f) = ↾f ≫ β.str := by
  simp only [isBarrBisimulation_iff, PaperLib.CategoryTheory.Functor.barrLifting_graph,
    _root_.Function.mem_graph]
  constructor
  · intro h
    exact TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ h rfl
  · rintro h x _ rfl
    exact types_congr_hom h x

/-- On the two-element carrier `ULift.{u} Bool` with `F = 𝟭 (Type u)` and constant structure map
`fun _ ↦ ULift.up false`, the diagonal relation `SetRel.id` is a Barr bisimulation. -/
theorem isBarrBisimulation_id_constFalse :
    IsBarrBisimulation (F := 𝟭 (Type u))
      ⟨ULift.{u} Bool, ↾fun _ ↦ ULift.up false⟩
      ⟨ULift.{u} Bool, ↾fun _ ↦ ULift.up false⟩
      _root_.SetRel.id := by
  rw [← _root_.Function.graph_id, isBarrBisimulation_graph_iff]
  rfl

/-- On the two-element carrier `ULift.{u} Bool` with `F = 𝟭 (Type u)` and constant structure map
`fun _ ↦ ULift.up false`, the transposition relation
`{(ULift.up false, ULift.up true), (ULift.up true, ULift.up false)}` is not a Barr bisimulation. -/
theorem not_isBarrBisimulation_swap_constFalse :
    ¬ IsBarrBisimulation (F := 𝟭 (Type u))
      ⟨ULift.{u} Bool, ↾fun _ ↦ ULift.up false⟩
      ⟨ULift.{u} Bool, ↾fun _ ↦ ULift.up false⟩
      {(ULift.up false, ULift.up true), (ULift.up true, ULift.up false)} := by
  intro h
  obtain ⟨w, hw₁, hw₂⟩ := h (Or.inl rfl)
  rcases w.property with h₀ | h₁
  · have htrue : w.val.2 = ULift.up true := (Prod.mk.inj h₀).2
    exact Bool.noConfusion (ULift.up.inj (htrue.symm.trans hw₂))
  · have htrue : w.val.1 = ULift.up true := (Prod.mk.inj (Set.mem_singleton_iff.mp h₁)).1
    exact Bool.noConfusion (ULift.up.inj (htrue.symm.trans hw₁))

/-- Positive non-vacuity witness for `IsBarrBisimulation` on `ULift.{u} Bool` coalgebras of
`𝟭 (Type u)`. -/
theorem exists_isBarrBisimulation :
    ∃ R : SetRel (ULift.{u} Bool) (ULift.{u} Bool),
      R.Nonempty ∧
        IsBarrBisimulation (F := 𝟭 (Type u))
          ⟨ULift.{u} Bool, ↾fun _ ↦ ULift.up false⟩
          ⟨ULift.{u} Bool, ↾fun _ ↦ ULift.up false⟩ R :=
  ⟨_root_.SetRel.id, ⟨(ULift.up false, ULift.up false), rfl⟩, isBarrBisimulation_id_constFalse⟩

/-- Negative non-tautology witness for `IsBarrBisimulation` on `ULift.{u} Bool` coalgebras of
`𝟭 (Type u)`. -/
theorem exists_not_isBarrBisimulation :
    ∃ R : SetRel (ULift.{u} Bool) (ULift.{u} Bool),
      ¬ IsBarrBisimulation (F := 𝟭 (Type u))
        ⟨ULift.{u} Bool, ↾fun _ ↦ ULift.up false⟩
        ⟨ULift.{u} Bool, ↾fun _ ↦ ULift.up false⟩ R :=
  ⟨{(ULift.up false, ULift.up true), (ULift.up true, ULift.up false)},
    not_isBarrBisimulation_swap_constFalse⟩

/-- Positive non-vacuity witness for `IsSpanBisimulation` on `ULift.{u} Bool` coalgebras of
`𝟭 (Type u)`. -/
theorem exists_isSpanBisimulation :
    ∃ R : SetRel (ULift.{u} Bool) (ULift.{u} Bool),
      R.Nonempty ∧
        IsSpanBisimulation (F := 𝟭 (Type u))
          ⟨ULift.{u} Bool, ↾fun _ ↦ ULift.up false⟩
          ⟨ULift.{u} Bool, ↾fun _ ↦ ULift.up false⟩ R := by
  obtain ⟨R, hne, hR⟩ := exists_isBarrBisimulation.{u}
  refine ⟨R, hne, ?_⟩
  rwa [isSpanBisimulation_iff_isBarrBisimulation]

/-- Negative non-tautology witness for `IsSpanBisimulation` on `ULift.{u} Bool` coalgebras of
`𝟭 (Type u)`. -/
theorem exists_not_isSpanBisimulation :
    ∃ R : SetRel (ULift.{u} Bool) (ULift.{u} Bool),
      ¬ IsSpanBisimulation (F := 𝟭 (Type u))
        ⟨ULift.{u} Bool, ↾fun _ ↦ ULift.up false⟩
        ⟨ULift.{u} Bool, ↾fun _ ↦ ULift.up false⟩ R := by
  obtain ⟨R, hR⟩ := exists_not_isBarrBisimulation.{u}
  refine ⟨R, ?_⟩
  rwa [isSpanBisimulation_iff_isBarrBisimulation]

/-- Existence witness of a `[Nontrivial]` coalgebra carrier (`ULift.{u} Bool`) admitting both
a non-empty Barr bisimulation and a non-bisimulation relation. -/
theorem exists_nontrivial_isBarrBisimulation_and_not :
    ∃ (X : Type u) (_ : Nontrivial X)
      (α : _root_.CategoryTheory.Endofunctor.Coalgebra (𝟭 (Type u))) (_ : α.V = X)
      (R₁ R₂ : SetRel α.V α.V),
      R₁.Nonempty ∧ IsBarrBisimulation α α R₁ ∧ ¬ IsBarrBisimulation α α R₂ :=
  ⟨ULift.{u} Bool, ⟨⟨ULift.up true, ULift.up false, fun h ↦ Bool.noConfusion (ULift.up.inj h)⟩⟩,
    ⟨ULift.{u} Bool, ↾fun _ ↦ ULift.up false⟩, rfl, _root_.SetRel.id,
    {(ULift.up false, ULift.up true), (ULift.up true, ULift.up false)},
    ⟨(ULift.up false, ULift.up false), rfl⟩, isBarrBisimulation_id_constFalse,
    not_isBarrBisimulation_swap_constFalse⟩

end Bisimulation

end PaperLib.CategoryTheory.Endofunctor.Coalgebra
