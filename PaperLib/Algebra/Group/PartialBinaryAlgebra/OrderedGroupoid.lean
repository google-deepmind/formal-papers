module

public import PaperLib.CategoryTheory.Groupoid.InductiveGroupoid

/-!
# Partial Binary Algebras, Object-Free Categories, and Ordered Groupoids

Single-sorted algebraic and order-theoretic foundations for partial binary algebras, object-free
categories, object-free groupoids, ordered categories with restrictions, and ordered groupoids
under left-to-right composition (`x ∘ y` means "first `x`, then `y`"), formalized in Lean under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Partial binary algebras**: composability `PartialComp`, left/right/two-sided identities
   `IsLeftIdentity`, `IsRightIdentity`, `IsTwoSidedIdentity`, identity sets `leftIdentities`,
   `rightIdentities`, `twoSidedIdentities`, and partial idempotents `IsPartialIdempotent` /
   `partialIdempotents`.
2. **Object-free categories and functors**: `ObjFreeCategory` (`(Cat1)–(Cat3)`), unique domain and
   range identities `dom` and `ran`, coincidence of left, right, and two-sided identities, the
   composability criterion `comp_iff_ran_eq_dom`, `IsObjFreeFunctor` / `ObjFreeFunctor`, and the
   monoid correspondence (`ofMonoid`, `subsingleton_identities_iff_forall_comp`,
   `toMonoidOfSubsingletonIdentities`).
3. **Object-free groupoids and bridge to `CategoryTheory.PartialGroupoid`**: `ObjFreeGroupoid` with
   unique two-sided inverses, cancellation and anti-multiplicativity `inv_comp`, automatic
   preservation of inverses by functors, the group correspondence (`ofGroup`,
   `toGroupOfSubsingletonIdentities`), and the canonical opposite-multiplication equivalence
   `equivPartialGroupoid : ObjFreeGroupoid Q ≃ CategoryTheory.PartialGroupoid Q`.
4. **Ordered categories with restrictions and ordered groupoids**: `OrderedCatWithRestrictions`
   (`(OC2)–(OC4)`, `(OC8(i))`) with unique left restrictions `restrict` and product restriction law
   `restrict_comp`, order-preserving functors `IsOrdCatFunctor` / `OrdCatFunctor`, `OrderedGroupoid`
   (`(OG1)–(OG3)`) with automatic domain/range monotonicity, hom-set triviality, left restrictions
   `restrict` and dual corestrictions `corestrict`, the bridge equivalence
   `equivPartialGroupoidOrdered` to `CategoryTheory.PartialGroupoid.IsOrderedGroupoid`, and
   concrete non-vacuity witnesses (`pairOrderedGroupoid`, `posetOrderedGroupoid`,
   `exists_nontrivial_orderedGroupoid_witnesses`).

## Main declarations
`PartialComp`, `IsRightIdentity`, `IsLeftIdentity`, `IsTwoSidedIdentity`, `rightIdentities`,
`leftIdentities`, `twoSidedIdentities`, `IsPartialIdempotent`, `partialIdempotents`,
`ObjFreeCategory`, `ObjFreeCategory.dom`, `ObjFreeCategory.ran`, `ObjFreeCategory.identities`,
`ObjFreeCategory.rightIdentities_eq_identities`, `IsObjFreeFunctor`, `ObjFreeFunctor`,
`ObjFreeCategory.ofMonoid`, `ObjFreeCategory.toMonoidOfSubsingletonIdentities`, `ObjFreeGroupoid`,
`ObjFreeGroupoid.ofGroup`, `ObjFreeGroupoid.toGroupOfSubsingletonIdentities`,
`ObjFreeGroupoid.equivPartialGroupoid`, `OrderedCatWithRestrictions`,
`OrderedCatWithRestrictions.restrict`, `IsOrdCatFunctor`, `OrdCatFunctor`, `OrderedGroupoid`,
`OrderedGroupoid.toOrderedCatWithRestrictions`, `OrderedGroupoid.corestrict`,
`OrderedGroupoid.isOrderedGroupoid_equivPartialGroupoid_iff`,
`OrderedGroupoid.equivPartialGroupoidOrdered`, `pairOrderedGroupoid`, `posetOrderedGroupoid`,
`exists_nontrivial_orderedGroupoid_witnesses`.

## References

* Victoria Gould, Tim Stokes, *D-inverse constellations*, arXiv:2403.17282 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace PartialBinaryAlgebra

universe u v w

/-! ### 1. Partial Binary Algebras -/

section PartialBinaryAlgebras
variable {C : Type u} (mul? : C → C → Option C)

/-- Composability predicate for a partial binary operation `mul? : C → C → Option C`. -/
def PartialComp (x y : C) : Prop := (mul? x y).isSome

/-- Definitional unfolding of `PartialComp`. -/
lemma partialComp_def (x y : C) : PartialComp mul? x y = ((mul? x y).isSome = true) := rfl

/-- `PartialComp mul? x y` holds iff `(mul? x y).isSome`. -/
@[simp, grind =]
theorem partialComp_iff {x y : C} : PartialComp mul? x y ↔ (mul? x y).isSome := Iff.rfl

/-- `PartialComp mul? x y` holds iff `mul? x y = some z` for some `z`. -/
theorem partialComp_iff_exists {x y : C} : PartialComp mul? x y ↔ ∃ z, mul? x y = some z :=
  Option.isSome_iff_exists

/-- Right identity element for `mul?`: whenever `x · e` is defined, it equals `x`. -/
def IsRightIdentity (e : C) : Prop := ∀ x : C, (mul? x e).isSome → mul? x e = some x

/-- Definitional unfolding of `IsRightIdentity`. -/
lemma isRightIdentity_def (e : C) :
    IsRightIdentity mul? e = (∀ x : C, (mul? x e).isSome → mul? x e = some x) := rfl

/-- Characterization of `IsRightIdentity`. -/
@[simp, grind =]
theorem isRightIdentity_iff {e : C} :
    IsRightIdentity mul? e ↔ ∀ x : C, (mul? x e).isSome → mul? x e = some x := Iff.rfl

/-- Left identity element for `mul?`: whenever `e · x` is defined, it equals `x`. -/
def IsLeftIdentity (e : C) : Prop := ∀ x : C, (mul? e x).isSome → mul? e x = some x

/-- Definitional unfolding of `IsLeftIdentity`. -/
lemma isLeftIdentity_def (e : C) :
    IsLeftIdentity mul? e = (∀ x : C, (mul? e x).isSome → mul? e x = some x) := rfl

/-- Characterization of `IsLeftIdentity`. -/
@[simp, grind =]
theorem isLeftIdentity_iff {e : C} :
    IsLeftIdentity mul? e ↔ ∀ x : C, (mul? e x).isSome → mul? e x = some x := Iff.rfl

/-- Two-sided identity element for `mul?`: both a left identity and a right identity. -/
def IsTwoSidedIdentity (e : C) : Prop := IsLeftIdentity mul? e ∧ IsRightIdentity mul? e

/-- Definitional unfolding of `IsTwoSidedIdentity`. -/
lemma isTwoSidedIdentity_def (e : C) :
    IsTwoSidedIdentity mul? e = (IsLeftIdentity mul? e ∧ IsRightIdentity mul? e) := rfl

/-- Characterization of `IsTwoSidedIdentity`. -/
@[simp, grind =]
theorem isTwoSidedIdentity_iff {e : C} :
    IsTwoSidedIdentity mul? e ↔ IsLeftIdentity mul? e ∧ IsRightIdentity mul? e := Iff.rfl

/-- The set $\mathrm{RI}(\mathcal{C})$ of right identities of `mul?`. -/
def rightIdentities : Set C := {e : C | IsRightIdentity mul? e}

/-- Definitional unfolding of `rightIdentities`. -/
lemma rightIdentities_def : rightIdentities mul? = {e : C | IsRightIdentity mul? e} := rfl

/-- Membership characterization for `rightIdentities`. -/
@[simp, grind =]
theorem mem_rightIdentities_iff {e : C} : e ∈ rightIdentities mul? ↔ IsRightIdentity mul? e :=
  Iff.rfl

/-- The set of left identities of `mul?`. -/
def leftIdentities : Set C := {e : C | IsLeftIdentity mul? e}

/-- Definitional unfolding of `leftIdentities`. -/
lemma leftIdentities_def : leftIdentities mul? = {e : C | IsLeftIdentity mul? e} := rfl

/-- Membership characterization for `leftIdentities`. -/
@[simp, grind =]
theorem mem_leftIdentities_iff {e : C} : e ∈ leftIdentities mul? ↔ IsLeftIdentity mul? e :=
  Iff.rfl

/-- The set of two-sided identities of `mul?`. -/
def twoSidedIdentities : Set C := {e : C | IsTwoSidedIdentity mul? e}

/-- Definitional unfolding of `twoSidedIdentities`. -/
lemma twoSidedIdentities_def : twoSidedIdentities mul? = {e : C | IsTwoSidedIdentity mul? e} := rfl

/-- Membership characterization for `twoSidedIdentities`. -/
@[simp, grind =]
theorem mem_twoSidedIdentities_iff {e : C} :
    e ∈ twoSidedIdentities mul? ↔ IsTwoSidedIdentity mul? e := Iff.rfl

/-- Two-sided identities form the intersection of left and right identities. -/
theorem twoSidedIdentities_eq_inter :
    twoSidedIdentities mul? = leftIdentities mul? ∩ rightIdentities mul? := rfl

/-- Partial idempotent for `mul?`: an element `e` such that `e · e` exists and equals `e`. -/
def IsPartialIdempotent (e : C) : Prop := mul? e e = some e

/-- Definitional unfolding of `IsPartialIdempotent`. -/
lemma isPartialIdempotent_def (e : C) : IsPartialIdempotent mul? e = (mul? e e = some e) := rfl

/-- Characterization of `IsPartialIdempotent`. -/
@[simp, grind =]
theorem isPartialIdempotent_iff {e : C} : IsPartialIdempotent mul? e ↔ mul? e e = some e := Iff.rfl

/-- The set $E(\mathcal{C})$ of idempotent elements for `mul?`. -/
def partialIdempotents : Set C := {e : C | IsPartialIdempotent mul? e}

/-- Definitional unfolding of `partialIdempotents`. -/
lemma partialIdempotents_def : partialIdempotents mul? = {e : C | IsPartialIdempotent mul? e} :=
  rfl

/-- Membership characterization for `partialIdempotents`. -/
@[simp, grind =]
theorem mem_partialIdempotents_iff {e : C} :
    e ∈ partialIdempotents mul? ↔ IsPartialIdempotent mul? e := Iff.rfl

end PartialBinaryAlgebras

/-! ### 2. Object-Free Categories and Groupoids -/

/-- An object-free category on `C`, equipped with a left-to-right partial composition `comp?`
satisfying associativity `(Cat1)`, chain composability `(Cat2)`, and left/right identity existence
`(Cat3)`. -/
@[ext]
structure ObjFreeCategory (C : Type u) where
  /-- Left-to-right partial composition `x ∘ y`, returning `none` when undefined. -/
  comp? : C → C → Option C
  /-- `(Cat1)`: `x ∘ (y ∘ z)` exists iff `(x ∘ y) ∘ z` exists, and then they are equal. -/
  comp?_assoc : ∀ x y z : C, (comp? y z).bind (comp? x ·) = (comp? x y).bind (comp? · z)
  /-- `(Cat2)`: if `x ∘ y` and `y ∘ z` exist, then `x ∘ (y ∘ z)` exists. -/
  comp_assoc :
    ∀ x y z : C, (comp? x y).isSome → (comp? y z).isSome → ((comp? y z).bind (comp? x ·)).isSome
  /-- `(Cat3)`: every `x` admits two-sided identities `e, f` with `e ∘ x` and `x ∘ f` defined. -/
  exists_id :
    ∀ x : C, (∃ e : C, IsTwoSidedIdentity comp? e ∧ (comp? e x).isSome) ∧
      (∃ f : C, IsTwoSidedIdentity comp? f ∧ (comp? x f).isSome)

namespace ObjFreeCategory
section Basic
variable {C : Type u} (𝒞 : ObjFreeCategory C)

/-- Composability predicate `𝒞.Comp x y` asserting that `x ∘ y` is defined. -/
def Comp (x y : C) : Prop := (𝒞.comp? x y).isSome

/-- Definitional unfolding of `ObjFreeCategory.Comp`. -/
lemma comp_def (x y : C) : 𝒞.Comp x y = ((𝒞.comp? x y).isSome = true) := rfl

/-- `𝒞.Comp x y` holds iff `(𝒞.comp? x y).isSome`. -/
@[grind =]
theorem comp_iff_isSome {x y : C} : 𝒞.Comp x y ↔ (𝒞.comp? x y).isSome := Iff.rfl

/-- `𝒞.Comp x y` holds iff `𝒞.comp? x y = some z` for some `z`. -/
theorem comp_iff_exists {x y : C} : 𝒞.Comp x y ↔ ∃ z, 𝒞.comp? x y = some z :=
  Option.isSome_iff_exists

/-- Totalized composition `x ∘ y` on composable pairs in `𝒞`. -/
def comp (x y : C) (h : 𝒞.Comp x y) : C := (𝒞.comp? x y).get h

/-- Definitional unfolding of `ObjFreeCategory.comp`. -/
lemma comp_val_def (x y : C) (h : 𝒞.Comp x y) : 𝒞.comp x y h = (𝒞.comp? x y).get h := rfl

/-- Partial composition on a composable pair returns `some (𝒞.comp x y h)`. -/
theorem comp?_eq_some {x y : C} (h : 𝒞.Comp x y) : 𝒞.comp? x y = some (𝒞.comp x y h) :=
  (Option.some_get h).symm

/-- Characterization of `𝒞.comp? x y = some z` in terms of `𝒞.Comp` and `𝒞.comp`. -/
theorem comp?_eq_some_iff {x y z : C} : 𝒞.comp? x y = some z ↔ ∃ h, 𝒞.comp x y h = z :=
  ⟨fun hz ↦ ⟨by simp [Comp, hz], by simp [comp, hz]⟩,
    fun ⟨h, hz⟩ ↦ (𝒞.comp?_eq_some h).trans (congrArg some hz)⟩

/-- Partial composition returns `none` iff the pair is not composable. -/
theorem comp?_eq_none_iff {x y : C} : 𝒞.comp? x y = none ↔ ¬ 𝒞.Comp x y := by simp [Comp]

/-- Extract `𝒞.comp x y h = z` from `𝒞.comp? x y = some z`. -/
theorem comp_eq_of_comp?_eq_some {x y z : C} (hz : 𝒞.comp? x y = some z)
    (h : 𝒞.Comp x y := by simp [Comp, hz]) : 𝒞.comp x y h = z :=
  Option.some.inj ((𝒞.comp?_eq_some h).symm.trans hz)

/-- Equivalence between `𝒞.comp x y h = z` and `𝒞.comp? x y = some z`. -/
theorem comp_eq_iff {x y z : C} (h : 𝒞.Comp x y) : 𝒞.comp x y h = z ↔ 𝒞.comp? x y = some z :=
  ⟨fun hz ↦ (𝒞.comp?_eq_some h).trans (congrArg some hz), fun hz ↦ 𝒞.comp_eq_of_comp?_eq_some hz h⟩

/-- Right-associated composability `x ∘ (y ∘ z)` from pairwise composability. -/
theorem comp_comp_right {x y z : C} (hxy : 𝒞.Comp x y) (hyz : 𝒞.Comp y z) :
    𝒞.Comp x (𝒞.comp y z hyz) := by
  simpa [Comp, 𝒞.comp?_eq_some hyz] using 𝒞.comp_assoc x y z hxy hyz

/-- Left-associated composability `(x ∘ y) ∘ z` from pairwise composability. -/
theorem comp_comp_left {x y z : C} (hxy : 𝒞.Comp x y) (hyz : 𝒞.Comp y z) :
    𝒞.Comp (𝒞.comp x y hxy) z := by
  have h := 𝒞.comp_assoc x y z hxy hyz
  rw [𝒞.comp?_assoc x y z, 𝒞.comp?_eq_some hxy, Option.bind_some] at h
  exact h

/-- Associativity of totalized composition on composable triples. -/
theorem comp_assoc_val {x y z : C} (hxy : 𝒞.Comp x y) (hyz : 𝒞.Comp y z) :
    𝒞.comp x (𝒞.comp y z hyz) (𝒞.comp_comp_right hxy hyz) =
      𝒞.comp (𝒞.comp x y hxy) z (𝒞.comp_comp_left hxy hyz) := Option.some.inj (by
  simpa [𝒞.comp?_eq_some hxy, 𝒞.comp?_eq_some hyz, 𝒞.comp?_eq_some (𝒞.comp_comp_right hxy hyz),
    𝒞.comp?_eq_some (𝒞.comp_comp_left hxy hyz)] using 𝒞.comp?_assoc x y z)

/-- Identity predicate on `𝒞`: two-sided identity for `𝒞.comp?`. -/
def IsIdentity (e : C) : Prop := IsTwoSidedIdentity 𝒞.comp? e

/-- Definitional unfolding of `ObjFreeCategory.IsIdentity`. -/
lemma isIdentity_def (e : C) : 𝒞.IsIdentity e = IsTwoSidedIdentity 𝒞.comp? e := rfl

/-- Characterization of `ObjFreeCategory.IsIdentity`. -/
@[grind =]
theorem isIdentity_iff {e : C} :
    𝒞.IsIdentity e ↔ IsLeftIdentity 𝒞.comp? e ∧ IsRightIdentity 𝒞.comp? e := Iff.rfl

/-- The set $D(\mathcal{C})$ of identity elements of `𝒞`. -/
def identities : Set C := {e : C | 𝒞.IsIdentity e}

/-- Definitional unfolding of `ObjFreeCategory.identities`. -/
lemma identities_def : 𝒞.identities = {e : C | 𝒞.IsIdentity e} := rfl

/-- Membership characterization for `ObjFreeCategory.identities`. -/
@[simp, grind =]
theorem mem_identities_iff {e : C} : e ∈ 𝒞.identities ↔ 𝒞.IsIdentity e := Iff.rfl

/-- Left unit law `e ∘ x = x` for a composable identity `e`. -/
theorem comp_left_of_isIdentity {e x : C} (he : 𝒞.IsIdentity e) (hex : 𝒞.Comp e x) :
    𝒞.comp e x hex = x := 𝒞.comp_eq_of_comp?_eq_some (he.1 x hex) hex

/-- Right unit law `x ∘ e = x` for a composable identity `e`. -/
theorem comp_right_of_isIdentity {e x : C} (he : 𝒞.IsIdentity e) (hxe : 𝒞.Comp x e) :
    𝒞.comp x e hxe = x := 𝒞.comp_eq_of_comp?_eq_some (he.2 x hxe) hxe

/-- Any composable pair of two-sided identities must be equal. -/
theorem eq_of_isIdentity_comp {e f : C} (he : 𝒞.IsIdentity e) (hf : 𝒞.IsIdentity f)
    (hef : 𝒞.Comp e f) : e = f :=
  Option.some.inj ((hf.2 e hef).symm.trans (he.1 f hef))

/-- Uniqueness of the left identity (domain) of `x`. -/
theorem existsUnique_dom (x : C) : ∃! e : C, 𝒞.IsIdentity e ∧ 𝒞.Comp e x := by
  obtain ⟨e, he, hex⟩ := (𝒞.exists_id x).1
  refine ⟨e, ⟨he, hex⟩, fun e' ⟨he', he'x⟩ ↦ ?_⟩
  have h1 : ((𝒞.comp? e x).bind (𝒞.comp? e' ·)).isSome := by
    rw [he.1 x hex, Option.bind_some]; exact he'x
  rw [𝒞.comp?_assoc e' e x] at h1
  have he'e : 𝒞.Comp e' e := by cases h : 𝒞.comp? e' e <;> simp_all [Comp]
  exact 𝒞.eq_of_isIdentity_comp he' he he'e

/-- Uniqueness of the right identity (range) of `x`. -/
theorem existsUnique_ran (x : C) : ∃! f : C, 𝒞.IsIdentity f ∧ 𝒞.Comp x f := by
  obtain ⟨f, hf, hxf⟩ := (𝒞.exists_id x).2
  refine ⟨f, ⟨hf, hxf⟩, fun f' ⟨hf', hxf'⟩ ↦ ?_⟩
  have h1 : ((𝒞.comp? x f).bind (𝒞.comp? · f')).isSome := by
    rw [hf.2 x hxf, Option.bind_some]; exact hxf'
  rw [← 𝒞.comp?_assoc x f f'] at h1
  have hff' : 𝒞.Comp f f' := by cases h : 𝒞.comp? f f' <;> simp_all [Comp]
  exact (𝒞.eq_of_isIdentity_comp hf hf' hff').symm

/-- Unique domain identity $D(x)$ satisfying $D(x) \circ x = x$. -/
noncomputable def dom (x : C) : C := Classical.choose (𝒞.existsUnique_dom x)

/-- Unique range identity $R(x)$ satisfying $x \circ R(x) = x$. -/
noncomputable def ran (x : C) : C := Classical.choose (𝒞.existsUnique_ran x)

/-- `𝒞.dom x` is an identity element. -/
@[simp] theorem isIdentity_dom (x : C) : 𝒞.IsIdentity (𝒞.dom x) :=
  (Classical.choose_spec (𝒞.existsUnique_dom x)).1.1

/-- `𝒞.ran x` is an identity element. -/
@[simp] theorem isIdentity_ran (x : C) : 𝒞.IsIdentity (𝒞.ran x) :=
  (Classical.choose_spec (𝒞.existsUnique_ran x)).1.1

/-- `𝒞.dom x` is left-composable with `x`. -/
theorem comp_dom_self (x : C) : 𝒞.Comp (𝒞.dom x) x :=
  (Classical.choose_spec (𝒞.existsUnique_dom x)).1.2

/-- `𝒞.ran x` is right-composable with `x`. -/
theorem comp_self_ran (x : C) : 𝒞.Comp x (𝒞.ran x) :=
  (Classical.choose_spec (𝒞.existsUnique_ran x)).1.2

/-- Partial left unit law `𝒞.comp? (𝒞.dom x) x = some x`. -/
@[simp, grind =] theorem comp?_dom_self (x : C) : 𝒞.comp? (𝒞.dom x) x = some x :=
  (𝒞.isIdentity_dom x).1 x (𝒞.comp_dom_self x)

/-- Partial right unit law `𝒞.comp? x (𝒞.ran x) = some x`. -/
@[simp, grind =] theorem comp?_self_ran (x : C) : 𝒞.comp? x (𝒞.ran x) = some x :=
  (𝒞.isIdentity_ran x).2 x (𝒞.comp_self_ran x)

/-- Totalized left unit law `𝒞.comp (𝒞.dom x) x h = x`. -/
@[simp, grind =]
theorem comp_dom_self_val (x : C) (h : 𝒞.Comp (𝒞.dom x) x := 𝒞.comp_dom_self x) :
    𝒞.comp (𝒞.dom x) x h = x := 𝒞.comp_eq_of_comp?_eq_some (𝒞.comp?_dom_self x) h

/-- Totalized right unit law `𝒞.comp x (𝒞.ran x) h = x`. -/
@[simp, grind =]
theorem comp_self_ran_val (x : C) (h : 𝒞.Comp x (𝒞.ran x) := 𝒞.comp_self_ran x) :
    𝒞.comp x (𝒞.ran x) h = x := 𝒞.comp_eq_of_comp?_eq_some (𝒞.comp?_self_ran x) h

/-- Uniqueness of `dom`: any identity `e` with `e ∘ x` defined equals `dom x`. -/
theorem dom_unique {x e : C} (he : 𝒞.IsIdentity e) (hex : 𝒞.Comp e x) : e = 𝒞.dom x :=
  (Classical.choose_spec (𝒞.existsUnique_dom x)).2 e ⟨he, hex⟩

/-- Uniqueness of `ran`: any identity `f` with `x ∘ f` defined equals `ran x`. -/
theorem ran_unique {x f : C} (hf : 𝒞.IsIdentity f) (hxf : 𝒞.Comp x f) : f = 𝒞.ran x :=
  (Classical.choose_spec (𝒞.existsUnique_ran x)).2 f ⟨hf, hxf⟩

/-- Every identity element `e` satisfies `dom e = e`. -/
theorem dom_eq_of_isIdentity {e : C} (he : 𝒞.IsIdentity e) : 𝒞.dom e = e :=
  𝒞.eq_of_isIdentity_comp (𝒞.isIdentity_dom e) he (𝒞.comp_dom_self e)

/-- Every identity element `e` satisfies `ran e = e`. -/
theorem ran_eq_of_isIdentity {e : C} (he : 𝒞.IsIdentity e) : 𝒞.ran e = e :=
  (𝒞.eq_of_isIdentity_comp he (𝒞.isIdentity_ran e) (𝒞.comp_self_ran e)).symm

/-- Every identity element is idempotent (`e ∘ e = e`). -/
theorem comp?_self_of_isIdentity {e : C} (he : 𝒞.IsIdentity e) : 𝒞.comp? e e = some e := by
  simpa [𝒞.dom_eq_of_isIdentity he] using 𝒞.comp?_dom_self e

/-- Every identity element is a partial idempotent for `𝒞.comp?`. -/
theorem isPartialIdempotent_of_isIdentity {e : C} (he : 𝒞.IsIdentity e) :
    IsPartialIdempotent 𝒞.comp? e := 𝒞.comp?_self_of_isIdentity he

/-- Every identity element is composable with itself. -/
theorem comp_self_of_isIdentity {e : C} (he : 𝒞.IsIdentity e) : 𝒞.Comp e e := by
  simp [Comp, 𝒞.comp?_self_of_isIdentity he]

/-- Idempotence of `dom`: `D(D(x)) = D(x)`. -/
@[simp, grind =] theorem dom_dom (x : C) : 𝒞.dom (𝒞.dom x) = 𝒞.dom x :=
  𝒞.dom_eq_of_isIdentity (𝒞.isIdentity_dom x)

/-- Idempotence of `ran`: `R(R(x)) = R(x)`. -/
@[simp, grind =] theorem ran_ran (x : C) : 𝒞.ran (𝒞.ran x) = 𝒞.ran x :=
  𝒞.ran_eq_of_isIdentity (𝒞.isIdentity_ran x)

/-- Compatibility of `dom` and `ran`: `D(R(x)) = R(x)`. -/
@[simp, grind =] theorem dom_ran (x : C) : 𝒞.dom (𝒞.ran x) = 𝒞.ran x :=
  𝒞.dom_eq_of_isIdentity (𝒞.isIdentity_ran x)

/-- Compatibility of `ran` and `dom`: `R(D(x)) = D(x)`. -/
@[simp, grind =] theorem ran_dom (x : C) : 𝒞.ran (𝒞.dom x) = 𝒞.dom x :=
  𝒞.ran_eq_of_isIdentity (𝒞.isIdentity_dom x)

/-- The set of identities equals `Set.range 𝒞.dom`. -/
theorem identities_eq_range_dom : 𝒞.identities = Set.range 𝒞.dom := by
  ext e
  exact ⟨fun he ↦ ⟨e, 𝒞.dom_eq_of_isIdentity he⟩, fun ⟨x, hx⟩ ↦ hx ▸ 𝒞.isIdentity_dom x⟩

/-- The set of identities equals `Set.range 𝒞.ran`. -/
theorem identities_eq_range_ran : 𝒞.identities = Set.range 𝒞.ran := by
  ext e
  exact ⟨fun he ↦ ⟨e, 𝒞.ran_eq_of_isIdentity he⟩, fun ⟨x, hx⟩ ↦ hx ▸ 𝒞.isIdentity_ran x⟩

/-- Every right identity in an object-free category is automatically a two-sided identity. -/
theorem isIdentity_of_isRightIdentity {e : C} (he : IsRightIdentity 𝒞.comp? e) :
    𝒞.IsIdentity e := by
  have hde : 𝒞.comp? (𝒞.dom e) e = some (𝒞.dom e) := he (𝒞.dom e) (𝒞.comp_dom_self e)
  have heq : 𝒞.dom e = e := Option.some.inj (hde.symm.trans (𝒞.comp?_dom_self e))
  exact heq ▸ 𝒞.isIdentity_dom e

/-- Every left identity in an object-free category is automatically a two-sided identity. -/
theorem isIdentity_of_isLeftIdentity {e : C} (he : IsLeftIdentity 𝒞.comp? e) : 𝒞.IsIdentity e := by
  have her : 𝒞.comp? e (𝒞.ran e) = some (𝒞.ran e) := he (𝒞.ran e) (𝒞.comp_self_ran e)
  have heq : 𝒞.ran e = e := Option.some.inj (her.symm.trans (𝒞.comp?_self_ran e))
  exact heq ▸ 𝒞.isIdentity_ran e

/-- In an object-free category, $\mathrm{RI}(\mathcal{C}) = D(\mathcal{C})$. -/
theorem rightIdentities_eq_identities : rightIdentities 𝒞.comp? = 𝒞.identities := by
  ext e; exact ⟨𝒞.isIdentity_of_isRightIdentity, fun he ↦ he.2⟩

/-- In an object-free category, the set of left identities also equals $D(\mathcal{C})$. -/
theorem leftIdentities_eq_identities : leftIdentities 𝒞.comp? = 𝒞.identities := by
  ext e; exact ⟨𝒞.isIdentity_of_isLeftIdentity, fun he ↦ he.1⟩

/-- Composability criterion: `x ∘ y` exists if and only if `R(x) = D(y)`. -/
theorem comp_iff_ran_eq_dom {x y : C} : 𝒞.Comp x y ↔ 𝒞.ran x = 𝒞.dom y := by
  refine ⟨fun hxy ↦ ?_, fun heq ↦ ?_⟩
  · have hxr : ((𝒞.comp? x (𝒞.ran x)).bind (𝒞.comp? · y)).isSome := by
      rw [𝒞.comp?_self_ran x, Option.bind_some]; exact hxy
    rw [← 𝒞.comp?_assoc x (𝒞.ran x) y] at hxr
    have hry : 𝒞.Comp (𝒞.ran x) y := by cases h : 𝒞.comp? (𝒞.ran x) y <;> simp_all [Comp]
    exact 𝒞.dom_unique (𝒞.isIdentity_ran x) hry
  · have h1 := 𝒞.comp_assoc x (𝒞.ran x) y (𝒞.comp_self_ran x) (heq ▸ 𝒞.comp_dom_self y)
    rwa [heq, 𝒞.comp?_dom_self y, Option.bind_some] at h1

/-- Domain of a composite: $D(x \circ y) = D(x)$. -/
@[simp, grind =]
theorem dom_comp {x y : C} (hxy : 𝒞.Comp x y) : 𝒞.dom (𝒞.comp x y hxy) = 𝒞.dom x :=
  (𝒞.dom_unique (𝒞.isIdentity_dom x) (𝒞.comp_comp_right (𝒞.comp_dom_self x) hxy)).symm

/-- Range of a composite: $R(x \circ y) = R(y)$. -/
@[simp, grind =]
theorem ran_comp {x y : C} (hxy : 𝒞.Comp x y) : 𝒞.ran (𝒞.comp x y hxy) = 𝒞.ran y :=
  (𝒞.ran_unique (𝒞.isIdentity_ran y) (𝒞.comp_comp_left hxy (𝒞.comp_self_ran y))).symm

end Basic
end ObjFreeCategory

/-! #### Functors and Monoid Correspondence -/

section ObjFreeFunctors
variable {C : Type u} {D : Type v} {E : Type w}

/-- Predicate for a functor `ρ : C → D` between object-free categories: preserves `dom`, `ran`,
and composable products. -/
def IsObjFreeFunctor (𝒞 : ObjFreeCategory C) (𝒟 : ObjFreeCategory D) (ρ : C → D) : Prop :=
  (∀ x : C, ρ (𝒞.dom x) = 𝒟.dom (ρ x)) ∧
  (∀ x : C, ρ (𝒞.ran x) = 𝒟.ran (ρ x)) ∧
  (∀ ⦃x y : C⦄, 𝒞.Comp x y → 𝒟.comp? (ρ x) (ρ y) = (𝒞.comp? x y).map ρ)

/-- Definitional unfolding of `IsObjFreeFunctor`. -/
lemma isObjFreeFunctor_def (𝒞 : ObjFreeCategory C) (𝒟 : ObjFreeCategory D) (ρ : C → D) :
    IsObjFreeFunctor 𝒞 𝒟 ρ =
      ((∀ x : C, ρ (𝒞.dom x) = 𝒟.dom (ρ x)) ∧
        (∀ x : C, ρ (𝒞.ran x) = 𝒟.ran (ρ x)) ∧
        (∀ ⦃x y : C⦄, 𝒞.Comp x y → 𝒟.comp? (ρ x) (ρ y) = (𝒞.comp? x y).map ρ)) := rfl

/-- Characterization of `IsObjFreeFunctor`. -/
@[simp, grind =]
theorem isObjFreeFunctor_iff {𝒞 : ObjFreeCategory C} {𝒟 : ObjFreeCategory D} {ρ : C → D} :
    IsObjFreeFunctor 𝒞 𝒟 ρ ↔
      (∀ x : C, ρ (𝒞.dom x) = 𝒟.dom (ρ x)) ∧
      (∀ x : C, ρ (𝒞.ran x) = 𝒟.ran (ρ x)) ∧
      (∀ ⦃x y : C⦄, 𝒞.Comp x y → 𝒟.comp? (ρ x) (ρ y) = (𝒞.comp? x y).map ρ) := Iff.rfl

namespace IsObjFreeFunctor
variable {𝒞 : ObjFreeCategory C} {𝒟 : ObjFreeCategory D} {ℰ : ObjFreeCategory E} {ρ : C → D}
/-- An object-free functor preserves `dom`. -/
theorem map_dom (hρ : IsObjFreeFunctor 𝒞 𝒟 ρ) (x : C) : ρ (𝒞.dom x) = 𝒟.dom (ρ x) := hρ.1 x

/-- An object-free functor preserves `ran`. -/
theorem map_ran (hρ : IsObjFreeFunctor 𝒞 𝒟 ρ) (x : C) : ρ (𝒞.ran x) = 𝒟.ran (ρ x) := hρ.2.1 x

/-- An object-free functor preserves partial composition on composable pairs. -/
theorem map_comp? (hρ : IsObjFreeFunctor 𝒞 𝒟 ρ) {x y : C} (hxy : 𝒞.Comp x y) :
    𝒟.comp? (ρ x) (ρ y) = (𝒞.comp? x y).map ρ := hρ.2.2 hxy

/-- An object-free functor preserves composability. -/
theorem comp_map (hρ : IsObjFreeFunctor 𝒞 𝒟 ρ) {x y : C} (hxy : 𝒞.Comp x y) :
    𝒟.Comp (ρ x) (ρ y) := by
  rw [ObjFreeCategory.comp_iff_isSome, hρ.map_comp? hxy, Option.isSome_map]; exact hxy

/-- An object-free functor preserves totalized composition. -/
theorem map_comp (hρ : IsObjFreeFunctor 𝒞 𝒟 ρ) {x y : C} (hxy : 𝒞.Comp x y) :
    ρ (𝒞.comp x y hxy) = 𝒟.comp (ρ x) (ρ y) (hρ.comp_map hxy) := by
  symm
  refine 𝒟.comp_eq_of_comp?_eq_some ?_ (hρ.comp_map hxy)
  have hm := hρ.map_comp? hxy
  rwa [𝒞.comp?_eq_some hxy, Option.map_some] at hm

/-- An object-free functor maps identities to identities. -/
theorem map_isIdentity (hρ : IsObjFreeFunctor 𝒞 𝒟 ρ) {e : C} (he : 𝒞.IsIdentity e) :
    𝒟.IsIdentity (ρ e) := by
  rw [← 𝒞.dom_eq_of_isIdentity he, hρ.map_dom]; exact 𝒟.isIdentity_dom (ρ e)

/-- The identity map is an object-free functor. -/
theorem id (𝒞 : ObjFreeCategory C) : IsObjFreeFunctor 𝒞 𝒞 _root_.id :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ _ ↦ by simp⟩

/-- Composition of object-free functors is an object-free functor. -/
theorem comp {σ : D → E} (hσ : IsObjFreeFunctor 𝒟 ℰ σ) (hρ : IsObjFreeFunctor 𝒞 𝒟 ρ) :
    IsObjFreeFunctor 𝒞 ℰ (σ ∘ ρ) :=
  ⟨fun x ↦ by simp [hρ.map_dom, hσ.map_dom], fun x ↦ by simp [hρ.map_ran, hσ.map_ran],
   fun _ _ hxy ↦ by simp [hσ.map_comp? (hρ.comp_map hxy), hρ.map_comp? hxy, Option.map_map]⟩
end IsObjFreeFunctor

/-- Bundled functor between object-free categories. -/
@[ext]
structure ObjFreeFunctor (𝒞 : ObjFreeCategory C) (𝒟 : ObjFreeCategory D) where
  /-- Underlying map of morphisms. -/
  toFun : C → D
  /-- Proof that `toFun` preserves `dom`, `ran`, and composable products. -/
  isObjFreeFunctor' : IsObjFreeFunctor 𝒞 𝒟 toFun

/-- `FunLike` instance for bundled object-free functors. -/
instance instFunLikeObjFreeFunctor (𝒞 : ObjFreeCategory C) (𝒟 : ObjFreeCategory D) :
    FunLike (ObjFreeFunctor 𝒞 𝒟) C D where
  coe := ObjFreeFunctor.toFun
  coe_injective f g h := by cases f; cases g; congr

namespace ObjFreeFunctor
variable {𝒞 : ObjFreeCategory C} {𝒟 : ObjFreeCategory D} {ℰ : ObjFreeCategory E}
/-- Coercion of a constructed `ObjFreeFunctor` evaluates to its underlying function. -/
@[simp] theorem coe_mk (f : C → D) (hf : IsObjFreeFunctor 𝒞 𝒟 f) :
    ((⟨f, hf⟩ : ObjFreeFunctor 𝒞 𝒟) : C → D) = f := rfl

/-- Extract `IsObjFreeFunctor` from a bundled `ObjFreeFunctor`. -/
theorem isObjFreeFunctor (F : ObjFreeFunctor 𝒞 𝒟) : IsObjFreeFunctor 𝒞 𝒟 F := F.isObjFreeFunctor'

/-- Bundled object-free functors preserve `dom`. -/
@[simp, grind =] theorem map_dom (F : ObjFreeFunctor 𝒞 𝒟) (x : C) :
    F (𝒞.dom x) = 𝒟.dom (F x) := F.isObjFreeFunctor.map_dom x

/-- Bundled object-free functors preserve `ran`. -/
@[simp, grind =] theorem map_ran (F : ObjFreeFunctor 𝒞 𝒟) (x : C) :
    F (𝒞.ran x) = 𝒟.ran (F x) := F.isObjFreeFunctor.map_ran x

/-- Identity functor on an object-free category. -/
def id (𝒞 : ObjFreeCategory C) : ObjFreeFunctor 𝒞 𝒞 := ⟨_root_.id, IsObjFreeFunctor.id 𝒞⟩

/-- Composition of bundled object-free functors. -/
def comp (G : ObjFreeFunctor 𝒟 ℰ) (F : ObjFreeFunctor 𝒞 𝒟) : ObjFreeFunctor 𝒞 ℰ :=
  ⟨G ∘ F, G.isObjFreeFunctor.comp F.isObjFreeFunctor⟩

/-- Application of the identity `ObjFreeFunctor`. -/
@[simp, grind =] theorem id_apply (𝒞 : ObjFreeCategory C) (x : C) :
    ObjFreeFunctor.id 𝒞 x = x := rfl

/-- Application of a composed `ObjFreeFunctor`. -/
@[simp, grind =] theorem comp_apply (G : ObjFreeFunctor 𝒟 ℰ) (F : ObjFreeFunctor 𝒞 𝒟) (x : C) :
    G.comp F x = G (F x) := rfl
end ObjFreeFunctor
end ObjFreeFunctors

namespace ObjFreeCategory
section MonoidCorrespondence

/-- Every monoid `M` forms an object-free category in which all products are defined and `1` is the
single identity. -/
def ofMonoid (M : Type u) [Monoid M] : ObjFreeCategory M where
  comp? x y := some (x * y)
  comp?_assoc x y z := by simp [mul_assoc]
  comp_assoc _ _ _ _ _ := by simp
  exists_id x :=
    have h1 : IsTwoSidedIdentity (fun a b : M ↦ some (a * b)) 1 :=
      ⟨fun a _ ↦ by simp, fun a _ ↦ by simp⟩
    ⟨⟨1, h1, by simp⟩, ⟨1, h1, by simp⟩⟩

/-- Partial composition in `ofMonoid M` is `some (x * y)`. -/
@[simp, grind =] theorem ofMonoid_comp? (M : Type u) [Monoid M] (x y : M) :
    (ofMonoid M).comp? x y = some (x * y) := rfl

/-- Every pair is composable in `ofMonoid M`. -/
@[simp] theorem ofMonoid_comp (M : Type u) [Monoid M] (x y : M) : (ofMonoid M).Comp x y := by
  simp [Comp, ofMonoid]

/-- The domain of every element in `ofMonoid M` is `1`. -/
@[simp, grind =] theorem ofMonoid_dom (M : Type u) [Monoid M] (x : M) : (ofMonoid M).dom x = 1 :=
  ((ofMonoid M).dom_unique ⟨fun a _ ↦ by simp [ofMonoid], fun a _ ↦ by simp [ofMonoid]⟩
    (by simp)).symm

/-- The range of every element in `ofMonoid M` is `1`. -/
@[simp, grind =] theorem ofMonoid_ran (M : Type u) [Monoid M] (x : M) : (ofMonoid M).ran x = 1 :=
  ((ofMonoid M).ran_unique ⟨fun a _ ↦ by simp [ofMonoid], fun a _ ↦ by simp [ofMonoid]⟩
    (by simp)).symm

/-- The identity set of `ofMonoid M` is `{1}`. -/
@[simp, grind =] theorem ofMonoid_identities (M : Type u) [Monoid M] :
    (ofMonoid M).identities = ({1} : Set M) := by
  rw [(ofMonoid M).identities_eq_range_dom]; ext x; simp [eq_comm]

/-- An object-free category has at most one identity iff all products are defined. -/
theorem subsingleton_identities_iff_forall_comp {C : Type u} (𝒞 : ObjFreeCategory C) :
    𝒞.identities.Subsingleton ↔ ∀ x y : C, 𝒞.Comp x y := by
  refine ⟨fun hsub x y ↦ 𝒞.comp_iff_ran_eq_dom.mpr
    (hsub (𝒞.isIdentity_ran x) (𝒞.isIdentity_dom y)), fun hall e he f hf ↦ ?_⟩
  exact 𝒞.eq_of_isIdentity_comp he hf (hall e f)

/-- A nonempty object-free category with at most one identity carries a canonical `Monoid`
structure whose multiplication is totalized category composition. -/
@[instance_reducible]
noncomputable def toMonoidOfSubsingletonIdentities {C : Type u} (𝒞 : ObjFreeCategory C)
    [Nonempty C] (hsub : 𝒞.identities.Subsingleton) : Monoid C where
  mul x y := 𝒞.comp x y ((𝒞.subsingleton_identities_iff_forall_comp.mp hsub) x y)
  one := 𝒞.dom (Classical.arbitrary C)
  mul_assoc x y z := (𝒞.comp_assoc_val _ _).symm
  one_mul x := 𝒞.comp_left_of_isIdentity (𝒞.isIdentity_dom _) _
  mul_one x := 𝒞.comp_right_of_isIdentity (𝒞.isIdentity_dom _) _

end MonoidCorrespondence
end ObjFreeCategory

/-! #### Object-Free Groupoids and Equivalence with `CategoryTheory.PartialGroupoid` -/

/-- An object-free groupoid on `Q`: an object-free category equipped with an inversion unary
operation `inv` (`s'`) satisfying $s \circ s' = D(s)$ and $s' \circ s = R(s)$. -/
@[ext]
structure ObjFreeGroupoid (Q : Type u) extends ObjFreeCategory Q where
  /-- Unary inversion operation $s \mapsto s'$. -/
  inv : Q → Q
  /-- Right inverse law: $s \circ s' = D(s)$. -/
  comp?_self_inv : ∀ s : Q, toObjFreeCategory.comp? s (inv s) = some (toObjFreeCategory.dom s)
  /-- Left inverse law: $s' \circ s = R(s)$. -/
  comp?_inv_self : ∀ s : Q, toObjFreeCategory.comp? (inv s) s = some (toObjFreeCategory.ran s)

namespace ObjFreeGroupoid
section Basic
variable {Q : Type u} (𝒬 : ObjFreeGroupoid Q)

/-- Every element `s` is composable with `𝒬.inv s`. -/
theorem comp_self_inv (s : Q) : 𝒬.Comp s (𝒬.inv s) := by
  simp [ObjFreeCategory.Comp, 𝒬.comp?_self_inv s]

/-- `𝒬.inv s` is composable with `s`. -/
theorem comp_inv_self (s : Q) : 𝒬.Comp (𝒬.inv s) s := by
  simp [ObjFreeCategory.Comp, 𝒬.comp?_inv_self s]

/-- Totalized right inverse law `s ∘ s' = D(s)`. -/
@[simp, grind =]
theorem comp_self_inv_val (s : Q) (h : 𝒬.Comp s (𝒬.inv s) := 𝒬.comp_self_inv s) :
    𝒬.comp s (𝒬.inv s) h = 𝒬.dom s :=
  𝒬.comp_eq_of_comp?_eq_some (𝒬.comp?_self_inv s) h

/-- Totalized left inverse law `s' ∘ s = R(s)`. -/
@[simp, grind =]
theorem comp_inv_self_val (s : Q) (h : 𝒬.Comp (𝒬.inv s) s := 𝒬.comp_inv_self s) :
    𝒬.comp (𝒬.inv s) s h = 𝒬.ran s :=
  𝒬.comp_eq_of_comp?_eq_some (𝒬.comp?_inv_self s) h

/-- Left inverse cancellation: `s' ∘ (s ∘ t) = t` whenever `s ∘ t` is defined. -/
theorem comp?_inv_comp_left {s t : Q} (hst : 𝒬.Comp s t) :
    𝒬.comp? (𝒬.inv s) (𝒬.comp s t hst) = some t := by
  have hr : 𝒬.ran s = 𝒬.dom t := 𝒬.comp_iff_ran_eq_dom.mp hst
  have ha := 𝒬.comp?_assoc (𝒬.inv s) s t
  rw [𝒬.comp?_eq_some hst, 𝒬.comp?_inv_self s, Option.bind_some, Option.bind_some, hr,
    𝒬.comp?_dom_self t] at ha
  exact ha

/-- Right inverse cancellation: `(s ∘ t) ∘ t' = s` whenever `s ∘ t` is defined. -/
theorem comp?_comp_inv_right {s t : Q} (hst : 𝒬.Comp s t) :
    𝒬.comp? (𝒬.comp s t hst) (𝒬.inv t) = some s := by
  have hr : 𝒬.ran s = 𝒬.dom t := 𝒬.comp_iff_ran_eq_dom.mp hst
  have ha := (𝒬.comp?_assoc s t (𝒬.inv t)).symm
  rw [𝒬.comp?_eq_some hst, 𝒬.comp?_self_inv t, Option.bind_some, Option.bind_some, ← hr,
    𝒬.comp?_self_ran s] at ha
  exact ha

/-- Left cancellation in an object-free groupoid. -/
theorem comp_left_cancel {s t₁ t₂ : Q} (h₁ : 𝒬.Comp s t₁) (h₂ : 𝒬.Comp s t₂)
    (heq : 𝒬.comp s t₁ h₁ = 𝒬.comp s t₂ h₂) : t₁ = t₂ :=
  Option.some.inj ((heq ▸ 𝒬.comp?_inv_comp_left h₁).symm.trans (𝒬.comp?_inv_comp_left h₂))

/-- Right cancellation in an object-free groupoid. -/
theorem comp_right_cancel {s₁ s₂ t : Q} (h₁ : 𝒬.Comp s₁ t) (h₂ : 𝒬.Comp s₂ t)
    (heq : 𝒬.comp s₁ t h₁ = 𝒬.comp s₂ t h₂) : s₁ = s₂ :=
  Option.some.inj ((heq ▸ 𝒬.comp?_comp_inv_right h₁).symm.trans (𝒬.comp?_comp_inv_right h₂))

/-- Uniqueness of inverse from right inverse equation `s ∘ t = D(s)`. -/
theorem inv_eq_of_comp?_eq_dom {s t : Q} (h : 𝒬.comp? s t = some (𝒬.dom s)) : t = 𝒬.inv s :=
  𝒬.comp_left_cancel (by simp [ObjFreeCategory.Comp, h]) (𝒬.comp_self_inv s)
    ((𝒬.comp_eq_of_comp?_eq_some h _).trans (𝒬.comp_self_inv_val s).symm)

/-- Uniqueness of inverse from left inverse equation `t ∘ s = R(s)`. -/
theorem inv_eq_of_comp?_eq_ran {s t : Q} (h : 𝒬.comp? t s = some (𝒬.ran s)) : t = 𝒬.inv s :=
  𝒬.comp_right_cancel (by simp [ObjFreeCategory.Comp, h]) (𝒬.comp_inv_self s)
    ((𝒬.comp_eq_of_comp?_eq_some h _).trans (𝒬.comp_inv_self_val s).symm)

/-- Every element in an object-free groupoid has a unique inverse. -/
theorem existsUnique_inv (s : Q) :
    ∃! t : Q, 𝒬.comp? s t = some (𝒬.dom s) ∧ 𝒬.comp? t s = some (𝒬.ran s) :=
  ⟨𝒬.inv s, ⟨𝒬.comp?_self_inv s, 𝒬.comp?_inv_self s⟩, fun _ ht ↦ 𝒬.inv_eq_of_comp?_eq_dom ht.1⟩

/-- Two object-free groupoids with the same underlying partial composition are equal. -/
theorem ext_comp? {𝒬₁ 𝒬₂ : ObjFreeGroupoid Q} (h : 𝒬₁.comp? = 𝒬₂.comp?) : 𝒬₁ = 𝒬₂ := by
  have hc : 𝒬₁.toObjFreeCategory = 𝒬₂.toObjFreeCategory := ObjFreeCategory.ext h
  rcases 𝒬₁ with ⟨𝒞₁, i₁, hs₁, hi₁⟩
  rcases 𝒬₂ with ⟨𝒞₂, i₂, hs₂, hi₂⟩
  dsimp only at hc
  subst hc
  have hinv : i₁ = i₂ := funext fun s ↦ by
    let 𝒬₂ : ObjFreeGroupoid Q := ⟨𝒞₁, i₂, hs₂, hi₂⟩
    have heq : i₁ s = 𝒬₂.inv s := 𝒬₂.inv_eq_of_comp?_eq_dom (hs₁ s)
    exact heq
  subst hinv
  rfl

/-- Inversion is involutive: $(s')' = s$. -/
@[simp, grind =]
theorem inv_inv (s : Q) : 𝒬.inv (𝒬.inv s) = s :=
  (𝒬.inv_eq_of_comp?_eq_dom (by
    have h1 : 𝒬.ran s = 𝒬.dom (𝒬.inv s) := 𝒬.comp_iff_ran_eq_dom.mp (𝒬.comp_self_inv s)
    rw [← h1]; exact 𝒬.comp?_inv_self s)).symm

/-- Domain of an inverse: $D(s') = R(s)$. -/
@[simp, grind =]
theorem dom_inv (s : Q) : 𝒬.dom (𝒬.inv s) = 𝒬.ran s :=
  (𝒬.comp_iff_ran_eq_dom.mp (𝒬.comp_self_inv s)).symm

/-- Range of an inverse: $R(s') = D(s)$. -/
@[simp, grind =]
theorem ran_inv (s : Q) : 𝒬.ran (𝒬.inv s) = 𝒬.dom s :=
  𝒬.comp_iff_ran_eq_dom.mp (𝒬.comp_inv_self s)

/-- Every identity element is its own inverse. -/
theorem inv_eq_of_isIdentity {e : Q} (he : 𝒬.IsIdentity e) : 𝒬.inv e = e :=
  (𝒬.inv_eq_of_comp?_eq_dom (by
    rw [𝒬.dom_eq_of_isIdentity he]; exact 𝒬.comp?_self_of_isIdentity he)).symm

/-- Inverses `t'` and `s'` are composable iff `s` and `t` are composable. -/
theorem comp_inv_iff {s t : Q} : 𝒬.Comp (𝒬.inv t) (𝒬.inv s) ↔ 𝒬.Comp s t := by
  simp only [ObjFreeCategory.comp_iff_ran_eq_dom, ran_inv, dom_inv, eq_comm]

/-- Anti-multiplicativity of inversion: $(s \circ t)' = t' \circ s'$. -/
theorem inv_comp {s t : Q} (hst : 𝒬.Comp s t) :
    𝒬.inv (𝒬.comp s t hst) = 𝒬.comp (𝒬.inv t) (𝒬.inv s) (𝒬.comp_inv_iff.mpr hst) := by
  symm
  apply 𝒬.inv_eq_of_comp?_eq_dom
  rw [𝒬.dom_comp hst]
  have ha := 𝒬.comp?_assoc (𝒬.comp s t hst) (𝒬.inv t) (𝒬.inv s)
  rw [𝒬.comp?_eq_some (𝒬.comp_inv_iff.mpr hst), 𝒬.comp?_comp_inv_right hst, Option.bind_some,
    Option.bind_some, 𝒬.comp?_self_inv s] at ha
  exact ha

/-- Any functor between object-free groupoids automatically preserves inverses. -/
theorem map_inv_of_isObjFreeFunctor {Q' : Type v} {𝒬' : ObjFreeGroupoid Q'} {ρ : Q → Q'}
    (hρ : IsObjFreeFunctor 𝒬.toObjFreeCategory 𝒬'.toObjFreeCategory ρ) (s : Q) :
    ρ (𝒬.inv s) = 𝒬'.inv (ρ s) := by
  apply 𝒬'.inv_eq_of_comp?_eq_dom
  have hm := hρ.map_comp? (𝒬.comp_self_inv s)
  rwa [𝒬.comp?_self_inv s, Option.map_some, hρ.map_dom s] at hm

/-- Every group `G` forms an object-free groupoid with single identity `1`. -/
def ofGroup (G : Type u) [Group G] : ObjFreeGroupoid G where
  toObjFreeCategory := ObjFreeCategory.ofMonoid G
  inv g := g⁻¹
  comp?_self_inv g := by simp
  comp?_inv_self g := by simp

/-- Partial composition in `ofGroup G` is `some (g * h)`. -/
@[simp, grind =] theorem ofGroup_comp? (G : Type u) [Group G] (g h : G) :
    (ofGroup G).comp? g h = some (g * h) := rfl

/-- Inversion in `ofGroup G` is `g⁻¹`. -/
@[simp, grind =] theorem ofGroup_inv (G : Type u) [Group G] (g : G) :
    (ofGroup G).inv g = g⁻¹ := rfl

/-- A nonempty object-free groupoid with at most one identity carries a canonical `Group`
structure. -/
@[instance_reducible]
noncomputable def toGroupOfSubsingletonIdentities (𝒬 : ObjFreeGroupoid Q) [Nonempty Q]
    (hsub : 𝒬.identities.Subsingleton) : Group Q :=
  let hall := 𝒬.subsingleton_identities_iff_forall_comp.mp hsub
  { 𝒬.toMonoidOfSubsingletonIdentities hsub with
    inv := 𝒬.inv
    inv_mul_cancel := fun s ↦ by
      change 𝒬.comp (𝒬.inv s) s (hall (𝒬.inv s) s) = 𝒬.dom (Classical.arbitrary Q)
      rw [𝒬.comp_inv_self_val s]
      exact hsub (𝒬.isIdentity_ran s) (𝒬.isIdentity_dom _) }

/-- Convert an `ObjFreeGroupoid` (left-to-right composition) to a Lawson
`CategoryTheory.PartialGroupoid` (right-to-left composition `mul? x y = comp? y x`). -/
def toPartialGroupoid (𝒬 : ObjFreeGroupoid Q) : CategoryTheory.PartialGroupoid Q where
  mul? x y := 𝒬.comp? y x
  mul?_assoc g h l := (𝒬.comp?_assoc l h g).symm
  comp_assoc_iff g h l := by
    refine ⟨fun hdef ↦ ?_, fun ⟨hgh, hhl⟩ ↦ ?_⟩
    · rcases h1 : 𝒬.comp? l h with _ | lh
      · simp [h1] at hdef
      · rw [h1, Option.bind_some] at hdef
        have hhl' : 𝒬.Comp l h := by simp [ObjFreeCategory.Comp, h1]
        have hlg : 𝒬.Comp lh g := hdef
        have hr := 𝒬.comp_iff_ran_eq_dom.mp hlg
        rw [← 𝒬.comp_eq_of_comp?_eq_some h1 hhl', 𝒬.ran_comp hhl'] at hr
        exact ⟨𝒬.comp_iff_ran_eq_dom.mpr hr, by simp⟩
    · rw [← 𝒬.comp?_assoc l h g]
      exact 𝒬.comp_assoc l h g hhl hgh
  exists_left_right_id g :=
    have hid : ∀ e, 𝒬.IsIdentity e → CategoryTheory.IsPartialIdentity (fun x y ↦ 𝒬.comp? y x) e :=
      fun e he ↦ ⟨fun x hx ↦ he.2 x hx, fun x hx ↦ he.1 x hx⟩
    ⟨⟨𝒬.ran g, hid _ (𝒬.isIdentity_ran g), 𝒬.comp?_self_ran g⟩,
     ⟨𝒬.dom g, hid _ (𝒬.isIdentity_dom g), 𝒬.comp?_dom_self g⟩⟩
  exists_inv g :=
    have hid : ∀ e, 𝒬.IsIdentity e → CategoryTheory.IsPartialIdentity (fun x y ↦ 𝒬.comp? y x) e :=
      fun e he ↦ ⟨fun x hx ↦ he.2 x hx, fun x hx ↦ he.1 x hx⟩
    ⟨𝒬.inv g,
      ⟨𝒬.dom g, hid _ (𝒬.isIdentity_dom g), 𝒬.comp?_self_inv g⟩,
      ⟨𝒬.ran g, hid _ (𝒬.isIdentity_ran g), 𝒬.comp?_inv_self g⟩⟩

/-- Convert a `CategoryTheory.PartialGroupoid` to an `ObjFreeGroupoid` via opposite
multiplication `comp? x y = mul? y x`. -/
noncomputable def ofPartialGroupoid (𝒢 : CategoryTheory.PartialGroupoid Q) : ObjFreeGroupoid Q :=
  let 𝒞 : ObjFreeCategory Q :=
    { comp? := fun x y ↦ 𝒢.mul? y x
      comp?_assoc := fun x y z ↦ (𝒢.mul?_assoc z y x).symm
      comp_assoc := fun x y z hxy hyz ↦ by
        rw [← 𝒢.mul?_assoc z y x]
        exact (𝒢.comp_assoc_iff z y x).mpr ⟨hyz, hxy⟩
      exists_id := fun x ↦
        have hid : ∀ e, 𝒢.IsIdentity e → IsTwoSidedIdentity (fun a b ↦ 𝒢.mul? b a) e :=
          fun e he ↦ ⟨fun a ha ↦ he.2 a ha, fun a ha ↦ he.1 a ha⟩
        ⟨⟨𝒢.dom x, hid _ (𝒢.isIdentity_dom x), 𝒢.comp_dom x⟩,
         ⟨𝒢.ran x, hid _ (𝒢.isIdentity_ran x), 𝒢.comp_ran x⟩⟩ }
  { toObjFreeCategory := 𝒞
    inv := 𝒢.inv
    comp?_self_inv := fun s ↦ by
      have hd : 𝒞.dom s = 𝒢.dom s :=
        (𝒞.dom_unique ⟨fun a ha ↦ (𝒢.isIdentity_dom s).2 a ha,
          fun a ha ↦ (𝒢.isIdentity_dom s).1 a ha⟩ (𝒢.comp_dom s)).symm
      rw [hd]; exact 𝒢.mul?_inv_self s
    comp?_inv_self := fun s ↦ by
      have hr : 𝒞.ran s = 𝒢.ran s :=
        (𝒞.ran_unique ⟨fun a ha ↦ (𝒢.isIdentity_ran s).2 a ha,
          fun a ha ↦ (𝒢.isIdentity_ran s).1 a ha⟩ (𝒢.comp_ran s)).symm
      rw [hr]; exact 𝒢.mul?_self_inv s }

/-- Canonical equivalence between left-to-right `ObjFreeGroupoid Q` and right-to-left
`CategoryTheory.PartialGroupoid Q`. -/
noncomputable def equivPartialGroupoid : ObjFreeGroupoid Q ≃ CategoryTheory.PartialGroupoid Q where
  toFun := toPartialGroupoid
  invFun := ofPartialGroupoid
  left_inv _ := ext_comp? rfl
  right_inv _ := CategoryTheory.PartialGroupoid.ext rfl

/-- Partial multiplication in `equivPartialGroupoid 𝒬` is opposite partial composition. -/
@[simp, grind =] theorem equivPartialGroupoid_mul? (𝒬 : ObjFreeGroupoid Q) (x y : Q) :
    (equivPartialGroupoid 𝒬).mul? x y = 𝒬.comp? y x := rfl

/-- Partial composition in `equivPartialGroupoid.symm 𝒢` is opposite partial multiplication. -/
@[simp, grind =] theorem equivPartialGroupoid_symm_comp? (𝒢 : CategoryTheory.PartialGroupoid Q)
    (x y : Q) : (equivPartialGroupoid.symm 𝒢).comp? x y = 𝒢.mul? y x := rfl

/-- Composability in `equivPartialGroupoid 𝒬` reverses argument order. -/
@[simp, grind =] theorem equivPartialGroupoid_comp_iff (𝒬 : ObjFreeGroupoid Q) (x y : Q) :
    (equivPartialGroupoid 𝒬).Comp x y ↔ 𝒬.Comp y x := Iff.rfl

/-- Totalized multiplication in `equivPartialGroupoid 𝒬` is opposite totalized composition. -/
@[simp, grind =] theorem equivPartialGroupoid_mul (𝒬 : ObjFreeGroupoid Q) {x y : Q}
    (h : (equivPartialGroupoid 𝒬).Comp x y) :
    (equivPartialGroupoid 𝒬).mul x y h = 𝒬.comp y x h := rfl

/-- Identity elements coincide across `equivPartialGroupoid`. -/
@[simp, grind =] theorem equivPartialGroupoid_isIdentity_iff (𝒬 : ObjFreeGroupoid Q) (e : Q) :
    (equivPartialGroupoid 𝒬).IsIdentity e ↔ 𝒬.IsIdentity e :=
  ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩

/-- `dom` is preserved by `equivPartialGroupoid`. -/
@[simp, grind =] theorem equivPartialGroupoid_dom (𝒬 : ObjFreeGroupoid Q) (s : Q) :
    (equivPartialGroupoid 𝒬).dom s = 𝒬.dom s :=
  ((equivPartialGroupoid 𝒬).dom_unique
    ((equivPartialGroupoid_isIdentity_iff 𝒬 _).mpr (𝒬.isIdentity_dom s))
    (𝒬.comp_dom_self s)).symm

/-- `ran` is preserved by `equivPartialGroupoid`. -/
@[simp, grind =] theorem equivPartialGroupoid_ran (𝒬 : ObjFreeGroupoid Q) (s : Q) :
    (equivPartialGroupoid 𝒬).ran s = 𝒬.ran s :=
  ((equivPartialGroupoid 𝒬).ran_unique
    ((equivPartialGroupoid_isIdentity_iff 𝒬 _).mpr (𝒬.isIdentity_ran s))
    (𝒬.comp_self_ran s)).symm

/-- Inversion is preserved by `equivPartialGroupoid`. -/
@[simp, grind =] theorem equivPartialGroupoid_inv (𝒬 : ObjFreeGroupoid Q) (s : Q) :
    (equivPartialGroupoid 𝒬).inv s = 𝒬.inv s := by
  symm
  apply (equivPartialGroupoid 𝒬).inv_eq_of_mul?_eq_some_dom
  rw [equivPartialGroupoid_dom]
  exact 𝒬.comp?_self_inv s

end Basic
end ObjFreeGroupoid

/-! ### 3. Ordered Categories with Restrictions and Ordered Groupoids -/

/-- An ordered category with restrictions on `C`, extending `ObjFreeCategory C` and `PartialOrder C`
with monotonicity of `dom`/`ran` `(OC2)`, monotonicity of composition `(OC3)`, triviality of `≤` on
hom-sets `(OC4)`, and unique left restrictions `(OC8(i))`. -/
@[ext]
structure OrderedCatWithRestrictions (C : Type u) extends ObjFreeCategory C, PartialOrder C where
  /-- `(OC2)` Domain monotonicity: `x ≤ y → D(x) ≤ D(y)`. -/
  dom_mono : ∀ ⦃x y : C⦄, le x y → le (toObjFreeCategory.dom x) (toObjFreeCategory.dom y)
  /-- `(OC2)` Range monotonicity: `x ≤ y → R(x) ≤ R(y)`. -/
  ran_mono : ∀ ⦃x y : C⦄, le x y → le (toObjFreeCategory.ran x) (toObjFreeCategory.ran y)
  /-- `(OC3)` Composition monotonicity on composable pairs. -/
  comp_mono :
    ∀ ⦃x₁ x₂ y₁ y₂ : C⦄ (h₁ : toObjFreeCategory.Comp x₁ y₁) (h₂ : toObjFreeCategory.Comp x₂ y₂),
      le x₁ x₂ → le y₁ y₂ →
      le (toObjFreeCategory.comp x₁ y₁ h₁) (toObjFreeCategory.comp x₂ y₂ h₂)
  /-- `(OC4)` Triviality of `≤` on hom-sets: `D(x) = D(y) → R(x) = R(y) → x ≤ y → x = y`. -/
  eq_of_dom_ran_le :
    ∀ ⦃x y : C⦄, toObjFreeCategory.dom x = toObjFreeCategory.dom y →
      toObjFreeCategory.ran x = toObjFreeCategory.ran y → le x y → x = y
  /-- `(OC8(i))` Unique left restriction `e | x` for `e ∈ D(C)` with `e ≤ D(x)`. -/
  existsUnique_restrict :
    ∀ (e x : C), toObjFreeCategory.IsIdentity e → le e (toObjFreeCategory.dom x) →
      ∃! y : C, le y x ∧ toObjFreeCategory.dom y = e

namespace OrderedCatWithRestrictions
section Basic
variable {C : Type u} (𝒞 : OrderedCatWithRestrictions C)

/-- Unique left restriction $e \mid x$ of `x` to an identity `e ≤ D(x)`. -/
noncomputable def restrict (e x : C) (he : 𝒞.IsIdentity e) (hle : 𝒞.le e (𝒞.dom x)) : C :=
  Classical.choose (𝒞.existsUnique_restrict e x he hle)

/-- `e | x ≤ x`. -/
theorem restrict_le (e x : C) (he : 𝒞.IsIdentity e) (hle : 𝒞.le e (𝒞.dom x)) :
    𝒞.le (𝒞.restrict e x he hle) x :=
  (Classical.choose_spec (𝒞.existsUnique_restrict e x he hle)).1.1

/-- `D(e | x) = e`. -/
@[simp, grind =]
theorem dom_restrict (e x : C) (he : 𝒞.IsIdentity e) (hle : 𝒞.le e (𝒞.dom x)) :
    𝒞.dom (𝒞.restrict e x he hle) = e :=
  (Classical.choose_spec (𝒞.existsUnique_restrict e x he hle)).1.2

/-- Uniqueness of left restriction: if `y ≤ x` and `D(y) = e`, then `y = e | x`. -/
theorem restrict_unique {e x y : C} (he : 𝒞.IsIdentity e) (hle : 𝒞.le e (𝒞.dom x))
    (hyx : 𝒞.le y x) (hyd : 𝒞.dom y = e) : y = 𝒞.restrict e x he hle :=
  (Classical.choose_spec (𝒞.existsUnique_restrict e x he hle)).2 y ⟨hyx, hyd⟩

/-- Every `x ≤ y` is the restriction of `y` to `D(x)`: $x = D(x) \mid y$. -/
theorem eq_restrict_of_le {x y : C} (hxy : 𝒞.le x y) :
    x = 𝒞.restrict (𝒞.dom x) y (𝒞.isIdentity_dom x) (𝒞.dom_mono hxy) :=
  𝒞.restrict_unique (𝒞.isIdentity_dom x) (𝒞.dom_mono hxy) hxy rfl

/-- Restricting an identity `f` to `e ≤ D(f)` yields `e`. -/
theorem restrict_of_isIdentity {e f : C} (he : 𝒞.IsIdentity e) (hf : 𝒞.IsIdentity f)
    (hle : 𝒞.le e (𝒞.dom f)) : 𝒞.restrict e f he hle = e :=
  (𝒞.restrict_unique he hle ((𝒞.dom_eq_of_isIdentity hf) ▸ hle)
    (𝒞.dom_eq_of_isIdentity he)).symm

/-- Restricting `x` to its own domain yields `x`: $D(x) \mid x = x$. -/
@[simp, grind =]
theorem restrict_dom (x : C) :
    𝒞.restrict (𝒞.dom x) x (𝒞.isIdentity_dom x) (𝒞.le_refl _) = x :=
  (𝒞.restrict_unique (𝒞.isIdentity_dom x) (𝒞.le_refl _) (𝒞.le_refl _) rfl).symm

/-- Iterated restriction collapses: $e \mid (f \mid x) = e \mid x$. -/
theorem restrict_restrict {e f x : C} (he : 𝒞.IsIdentity e) (hf : 𝒞.IsIdentity f)
    (hfx : 𝒞.le f (𝒞.dom x)) (hef : 𝒞.le e f) :
    𝒞.restrict e (𝒞.restrict f x hf hfx) he (by rw [𝒞.dom_restrict]; exact hef) =
      𝒞.restrict e x he (𝒞.le_trans _ _ _ hef hfx) :=
  𝒞.restrict_unique he (𝒞.le_trans _ _ _ hef hfx)
    (𝒞.le_trans _ _ _ (𝒞.restrict_le e _ he _) (𝒞.restrict_le f x hf hfx))
    (𝒞.dom_restrict e _ he _)

/-- Restriction is monotone in both arguments. -/
theorem restrict_mono {e₁ e₂ x₁ x₂ : C} (he₁ : 𝒞.IsIdentity e₁) (he₂ : 𝒞.IsIdentity e₂)
    (h₁ : 𝒞.le e₁ (𝒞.dom x₁)) (h₂ : 𝒞.le e₂ (𝒞.dom x₂)) (he : 𝒞.le e₁ e₂) (hx : 𝒞.le x₁ x₂) :
    𝒞.le (𝒞.restrict e₁ x₁ he₁ h₁) (𝒞.restrict e₂ x₂ he₂ h₂) := by
  have heq : 𝒞.restrict e₁ x₁ he₁ h₁ = 𝒞.restrict e₁ x₂ he₁ (𝒞.le_trans _ _ _ he h₂) :=
    𝒞.restrict_unique he₁ (𝒞.le_trans _ _ _ he h₂)
      (𝒞.le_trans _ _ _ (𝒞.restrict_le e₁ x₁ he₁ h₁) hx) (𝒞.dom_restrict e₁ x₁ he₁ h₁)
  rw [heq, ← 𝒞.restrict_restrict he₁ he₂ h₂ he]
  exact 𝒞.restrict_le _ _ he₁ _

/-- Restriction of a composite: $e \mid (x \circ y) = (e \mid x) \circ (R(e \mid x) \mid y)$. -/
theorem restrict_comp {e x y : C} (hxy : 𝒞.Comp x y) (he : 𝒞.IsIdentity e)
    (hle : 𝒞.le e (𝒞.dom (𝒞.comp x y hxy))) :
    let x' := 𝒞.restrict e x he (by simpa only [𝒞.dom_comp hxy] using hle)
    let y' := 𝒞.restrict (𝒞.ran x') y (𝒞.isIdentity_ran x')
      (𝒞.le_trans _ _ _ (𝒞.ran_mono (𝒞.restrict_le e x he _))
        (by rw [𝒞.comp_iff_ran_eq_dom.mp hxy]; exact 𝒞.le_refl _))
    𝒞.restrict e (𝒞.comp x y hxy) he hle =
      𝒞.comp x' y' (𝒞.comp_iff_ran_eq_dom.mpr (𝒞.dom_restrict (𝒞.ran x') y _ _).symm) := by
  intro x' y'
  symm
  exact 𝒞.restrict_unique he hle
    (𝒞.comp_mono _ hxy (𝒞.restrict_le e x _ _) (𝒞.restrict_le _ y _ _))
    (by rw [𝒞.dom_comp]; exact 𝒞.dom_restrict e x he _)

end Basic
end OrderedCatWithRestrictions

/-! #### Order-Preserving Functors -/

section OrdCatFunctors
variable {C : Type u} {D : Type v} {E : Type w}

/-- Predicate for an order-preserving functor between ordered categories with restrictions. -/
def IsOrdCatFunctor (𝒞 : OrderedCatWithRestrictions C) (𝒟 : OrderedCatWithRestrictions D)
    (ρ : C → D) : Prop :=
  IsObjFreeFunctor 𝒞.toObjFreeCategory 𝒟.toObjFreeCategory ρ ∧
    ∀ ⦃x y : C⦄, 𝒞.le x y → 𝒟.le (ρ x) (ρ y)

/-- Definitional unfolding of `IsOrdCatFunctor`. -/
lemma isOrdCatFunctor_def (𝒞 : OrderedCatWithRestrictions C) (𝒟 : OrderedCatWithRestrictions D)
    (ρ : C → D) :
    IsOrdCatFunctor 𝒞 𝒟 ρ =
      (IsObjFreeFunctor 𝒞.toObjFreeCategory 𝒟.toObjFreeCategory ρ ∧
        ∀ ⦃x y : C⦄, 𝒞.le x y → 𝒟.le (ρ x) (ρ y)) := rfl

/-- Characterization of `IsOrdCatFunctor`. -/
@[simp, grind =]
theorem isOrdCatFunctor_iff {𝒞 : OrderedCatWithRestrictions C} {𝒟 : OrderedCatWithRestrictions D}
    {ρ : C → D} :
    IsOrdCatFunctor 𝒞 𝒟 ρ ↔
      IsObjFreeFunctor 𝒞.toObjFreeCategory 𝒟.toObjFreeCategory ρ ∧
      ∀ ⦃x y : C⦄, 𝒞.le x y → 𝒟.le (ρ x) (ρ y) := Iff.rfl

/-- An order-preserving functor commutes with left restrictions. -/
theorem IsOrdCatFunctor.map_restrict {𝒞 : OrderedCatWithRestrictions C}
    {𝒟 : OrderedCatWithRestrictions D} {ρ : C → D} (hρ : IsOrdCatFunctor 𝒞 𝒟 ρ)
    (e x : C) (he : 𝒞.IsIdentity e) (hle : 𝒞.le e (𝒞.dom x)) :
    ρ (𝒞.restrict e x he hle) =
      𝒟.restrict (ρ e) (ρ x) (hρ.1.map_isIdentity he) (hρ.1.map_dom x ▸ hρ.2 hle) :=
  𝒟.restrict_unique (hρ.1.map_isIdentity he) (hρ.1.map_dom x ▸ hρ.2 hle)
    (hρ.2 (𝒞.restrict_le e x he hle)) (by rw [← hρ.1.map_dom, 𝒞.dom_restrict])

/-- Bundled order-preserving functor between ordered categories with restrictions. -/
@[ext]
structure OrdCatFunctor (𝒞 : OrderedCatWithRestrictions C) (𝒟 : OrderedCatWithRestrictions D) where
  /-- Underlying map. -/
  toFun : C → D
  /-- Order-preserving functor property. -/
  isOrdCatFunctor' : IsOrdCatFunctor 𝒞 𝒟 toFun

/-- `FunLike` instance for bundled order-preserving functors. -/
instance instFunLikeOrdCatFunctor (𝒞 : OrderedCatWithRestrictions C)
    (𝒟 : OrderedCatWithRestrictions D) : FunLike (OrdCatFunctor 𝒞 𝒟) C D where
  coe := OrdCatFunctor.toFun
  coe_injective f g h := by cases f; cases g; congr

namespace OrdCatFunctor
variable {𝒞 : OrderedCatWithRestrictions C} {𝒟 : OrderedCatWithRestrictions D}
variable {ℰ : OrderedCatWithRestrictions E}
/-- Extract `IsOrdCatFunctor` from a bundled `OrdCatFunctor`. -/
theorem isOrdCatFunctor (F : OrdCatFunctor 𝒞 𝒟) : IsOrdCatFunctor 𝒞 𝒟 F := F.isOrdCatFunctor'

/-- Identity order-preserving functor. -/
def id (𝒞 : OrderedCatWithRestrictions C) : OrdCatFunctor 𝒞 𝒞 :=
  ⟨_root_.id, IsObjFreeFunctor.id _, fun _ _ h ↦ h⟩

/-- Composition of bundled order-preserving functors. -/
def comp (G : OrdCatFunctor 𝒟 ℰ) (F : OrdCatFunctor 𝒞 𝒟) : OrdCatFunctor 𝒞 ℰ :=
  ⟨G ∘ F, G.isOrdCatFunctor.1.comp F.isOrdCatFunctor.1,
    fun _ _ h ↦ G.isOrdCatFunctor.2 (F.isOrdCatFunctor.2 h)⟩

/-- Application of the identity `OrdCatFunctor`. -/
@[simp, grind =] theorem id_apply (𝒞 : OrderedCatWithRestrictions C) (x : C) :
    (OrdCatFunctor.id 𝒞 : C → C) x = x := rfl

/-- Application of a composed `OrdCatFunctor`. -/
@[simp, grind =] theorem comp_apply (G : OrdCatFunctor 𝒟 ℰ) (F : OrdCatFunctor 𝒞 𝒟) (x : C) :
    G.comp F x = G (F x) := rfl
end OrdCatFunctor
end OrdCatFunctors

/-! #### Ordered Groupoids and Bridge to `CategoryTheory.PartialGroupoid.IsOrderedGroupoid` -/

/-- An ordered groupoid on `Q` (axioms `(OG1)–(OG3)`), extending `ObjFreeGroupoid Q` and
`PartialOrder Q` with monotone inversion, monotone composition, and unique left restrictions. -/
@[ext]
structure OrderedGroupoid (Q : Type u) extends ObjFreeGroupoid Q, PartialOrder Q where
  /-- `(OG1)`: `x ≤ y → x' ≤ y'`. -/
  inv_mono : ∀ ⦃x y : Q⦄, le x y → le (toObjFreeGroupoid.inv x) (toObjFreeGroupoid.inv y)
  /-- `(OG2)`: monotonicity of partial composition on composable pairs. -/
  comp_mono :
    ∀ ⦃x₁ x₂ y₁ y₂ : Q⦄ (h₁ : toObjFreeGroupoid.Comp x₁ y₁) (h₂ : toObjFreeGroupoid.Comp x₂ y₂),
      le x₁ x₂ → le y₁ y₂ →
      le (toObjFreeGroupoid.comp x₁ y₁ h₁) (toObjFreeGroupoid.comp x₂ y₂ h₂)
  /-- `(OG3)`: unique left restriction `e | x` for `e ∈ D(Q)` with `e ≤ D(x)`. -/
  existsUnique_restrict :
    ∀ (e x : Q), toObjFreeGroupoid.IsIdentity e → le e (toObjFreeGroupoid.dom x) →
      ∃! y : Q, le y x ∧ toObjFreeGroupoid.dom y = e

namespace OrderedGroupoid
section Basic
variable {Q : Type u} (𝒢 : OrderedGroupoid Q)

/-- Automatic domain monotonicity `(OC2)` in an ordered groupoid: `x ≤ y → D(x) ≤ D(y)`. -/
theorem dom_mono {x y : Q} (h : 𝒢.le x y) : 𝒢.le (𝒢.dom x) (𝒢.dom y) := by
  simpa only [𝒢.comp_self_inv_val] using
    𝒢.comp_mono (𝒢.comp_self_inv x) (𝒢.comp_self_inv y) h (𝒢.inv_mono h)

/-- Automatic range monotonicity `(OC2)` in an ordered groupoid: `x ≤ y → R(x) ≤ R(y)`. -/
theorem ran_mono {x y : Q} (h : 𝒢.le x y) : 𝒢.le (𝒢.ran x) (𝒢.ran y) := by
  simpa only [𝒢.comp_inv_self_val] using
    𝒢.comp_mono (𝒢.comp_inv_self x) (𝒢.comp_inv_self y) (𝒢.inv_mono h) h

/-- Automatic hom-set triviality `(OC4)` in an ordered groupoid: if `D(x) = D(y)` and `x ≤ y`,
then `x = y`. -/
theorem eq_of_dom_le {x y : Q} (hd : 𝒢.dom x = 𝒢.dom y) (hxy : 𝒢.le x y) : x = y := by
  obtain ⟨u, _, hu⟩ := 𝒢.existsUnique_restrict (𝒢.dom y) y (𝒢.isIdentity_dom y) (𝒢.le_refl _)
  exact (hu x ⟨hxy, hd⟩).trans (hu y ⟨𝒢.le_refl _, rfl⟩).symm

/-- Every ordered groupoid is canonically an ordered category with restrictions. -/
def toOrderedCatWithRestrictions (𝒢 : OrderedGroupoid Q) : OrderedCatWithRestrictions Q where
  toObjFreeCategory := 𝒢.toObjFreeCategory
  toPartialOrder := 𝒢.toPartialOrder
  dom_mono _ _ h := 𝒢.dom_mono h
  ran_mono _ _ h := 𝒢.ran_mono h
  comp_mono _ _ _ _ h₁ h₂ hx hy := 𝒢.comp_mono h₁ h₂ hx hy
  eq_of_dom_ran_le _ _ hd _ hxy := 𝒢.eq_of_dom_le hd hxy
  existsUnique_restrict := 𝒢.existsUnique_restrict

/-- Left restriction $e \mid s$ in an ordered groupoid. -/
noncomputable def restrict (e s : Q) (he : 𝒢.IsIdentity e) (hle : 𝒢.le e (𝒢.dom s)) : Q :=
  𝒢.toOrderedCatWithRestrictions.restrict e s he hle

/-- Definitional unfolding of `OrderedGroupoid.restrict`. -/
lemma restrict_def (e s : Q) (he : 𝒢.IsIdentity e) (hle : 𝒢.le e (𝒢.dom s)) :
    𝒢.restrict e s he hle = 𝒢.toOrderedCatWithRestrictions.restrict e s he hle := rfl

/-- `𝒢.restrict e s he hle ≤ s`. -/
theorem restrict_le (e s : Q) (he : 𝒢.IsIdentity e) (hle : 𝒢.le e (𝒢.dom s)) :
    𝒢.le (𝒢.restrict e s he hle) s :=
  𝒢.toOrderedCatWithRestrictions.restrict_le e s he hle

/-- Domain of left restriction: `D(e | s) = e`. -/
@[simp, grind =] theorem dom_restrict (e s : Q) (he : 𝒢.IsIdentity e) (hle : 𝒢.le e (𝒢.dom s)) :
    𝒢.dom (𝒢.restrict e s he hle) = e :=
  𝒢.toOrderedCatWithRestrictions.dom_restrict e s he hle

/-- Uniqueness of left restriction in an ordered groupoid. -/
theorem restrict_unique {e s y : Q} (he : 𝒢.IsIdentity e) (hle : 𝒢.le e (𝒢.dom s))
    (hys : 𝒢.le y s) (hyd : 𝒢.dom y = e) : y = 𝒢.restrict e s he hle :=
  𝒢.toOrderedCatWithRestrictions.restrict_unique he hle hys hyd

/-- Corestriction $s \mid e := (e \mid s')'$ in an ordered groupoid for `e ∈ D(Q)` with
`e ≤ R(s)`. -/
noncomputable def corestrict (s e : Q) (he : 𝒢.IsIdentity e) (hle : 𝒢.le e (𝒢.ran s)) : Q :=
  𝒢.inv (𝒢.restrict e (𝒢.inv s) he (by rw [𝒢.dom_inv]; exact hle))

/-- Definitional unfolding of `OrderedGroupoid.corestrict`. -/
lemma corestrict_def (s e : Q) (he : 𝒢.IsIdentity e) (hle : 𝒢.le e (𝒢.ran s)) :
    𝒢.corestrict s e he hle =
      𝒢.inv (𝒢.restrict e (𝒢.inv s) he (by rw [𝒢.dom_inv]; exact hle)) := rfl

/-- `𝒢.corestrict s e he hle ≤ s`. -/
theorem corestrict_le (s e : Q) (he : 𝒢.IsIdentity e) (hle : 𝒢.le e (𝒢.ran s)) :
    𝒢.le (𝒢.corestrict s e he hle) s := by
  simpa only [corestrict, 𝒢.inv_inv] using
    𝒢.inv_mono (𝒢.restrict_le e (𝒢.inv s) he (by rw [𝒢.dom_inv]; exact hle))

/-- Range of corestriction: `R(s | e) = e`. -/
@[simp, grind =] theorem ran_corestrict (s e : Q) (he : 𝒢.IsIdentity e)
    (hle : 𝒢.le e (𝒢.ran s)) : 𝒢.ran (𝒢.corestrict s e he hle) = e := by
  simp [corestrict, 𝒢.ran_inv]

/-- Uniqueness of corestriction in an ordered groupoid. -/
theorem corestrict_unique {s e y : Q} (he : 𝒢.IsIdentity e) (hle : 𝒢.le e (𝒢.ran s))
    (hys : 𝒢.le y s) (hyr : 𝒢.ran y = e) : y = 𝒢.corestrict s e he hle := by
  have hinv := 𝒢.restrict_unique he (by rw [𝒢.dom_inv]; exact hle) (𝒢.inv_mono hys)
    (by rw [𝒢.dom_inv, hyr])
  simpa only [corestrict, 𝒢.inv_inv] using congrArg 𝒢.inv hinv

/-- Unique corestriction characterization dual to `(OG3)`: for `e ∈ D(Q)` with `e ≤ R(s)`,
`corestrict s e` is the unique element `y ≤ s` with `R(y) = e`. -/
theorem existsUnique_corestrict (s e : Q) (he : 𝒢.IsIdentity e) (hle : 𝒢.le e (𝒢.ran s)) :
    ∃! y : Q, 𝒢.le y s ∧ 𝒢.ran y = e :=
  ⟨𝒢.corestrict s e he hle, ⟨𝒢.corestrict_le s e he hle, 𝒢.ran_corestrict s e he hle⟩,
    fun _ ⟨hys, hyr⟩ ↦ 𝒢.corestrict_unique he hle hys hyr⟩

/-- Bridge theorem: an `ObjFreeGroupoid Q` with `[PartialOrder Q]` satisfies `(OG1)–(OG3)` if and
only if its opposite `CategoryTheory.PartialGroupoid Q` satisfies
`CategoryTheory.PartialGroupoid.IsOrderedGroupoid`. -/
theorem isOrderedGroupoid_equivPartialGroupoid_iff (𝒬 : ObjFreeGroupoid Q) [PartialOrder Q] :
    (ObjFreeGroupoid.equivPartialGroupoid 𝒬).IsOrderedGroupoid ↔
      (∀ ⦃x y : Q⦄, x ≤ y → 𝒬.inv x ≤ 𝒬.inv y) ∧
      (∀ ⦃x₁ x₂ y₁ y₂ : Q⦄ (h₁ : 𝒬.Comp x₁ y₁) (h₂ : 𝒬.Comp x₂ y₂),
        x₁ ≤ x₂ → y₁ ≤ y₂ → 𝒬.comp x₁ y₁ h₁ ≤ 𝒬.comp x₂ y₂ h₂) ∧
      (∀ (e x : Q), 𝒬.IsIdentity e → e ≤ 𝒬.dom x → ∃! y : Q, y ≤ x ∧ 𝒬.dom y = e) := by
  rw [CategoryTheory.PartialGroupoid.isOrderedGroupoid_iff]
  simp only [ObjFreeGroupoid.equivPartialGroupoid_inv,
    ObjFreeGroupoid.equivPartialGroupoid_comp_iff, ObjFreeGroupoid.equivPartialGroupoid_mul,
    ObjFreeGroupoid.equivPartialGroupoid_isIdentity_iff, ObjFreeGroupoid.equivPartialGroupoid_dom]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun x₁ x₂ y₁ y₂ h₁ h₂ hx hy ↦ h2 h₁ h₂ hy hx,
      fun e x he hle ↦ h3 x e he hle⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun x y u v hxy huv hx hy ↦ h2 hxy huv hy hx,
      fun x e he hle ↦ h3 e x he hle⟩⟩

/-- Every `OrderedGroupoid Q` induces `CategoryTheory.PartialGroupoid.IsOrderedGroupoid` on
`ObjFreeGroupoid.equivPartialGroupoid 𝒢.toObjFreeGroupoid`. -/
theorem isOrderedGroupoid_equivPartialGroupoid :
    @CategoryTheory.PartialGroupoid.IsOrderedGroupoid Q
      (ObjFreeGroupoid.equivPartialGroupoid 𝒢.toObjFreeGroupoid) 𝒢.toPartialOrder := by
  let _ : PartialOrder Q := 𝒢.toPartialOrder
  exact (isOrderedGroupoid_equivPartialGroupoid_iff 𝒢.toObjFreeGroupoid).mpr
    ⟨𝒢.inv_mono, 𝒢.comp_mono, 𝒢.existsUnique_restrict⟩

/-- Construct an `OrderedGroupoid Q` from a `CategoryTheory.PartialGroupoid Q` satisfying
`IsOrderedGroupoid`. -/
noncomputable def ofPartialGroupoidIsOrdered {𝒢 : CategoryTheory.PartialGroupoid Q}
    [PartialOrder Q] (hOG : 𝒢.IsOrderedGroupoid) : OrderedGroupoid Q :=
  let 𝒬 := ObjFreeGroupoid.equivPartialGroupoid.symm 𝒢
  have h𝒬 : (ObjFreeGroupoid.equivPartialGroupoid 𝒬).IsOrderedGroupoid := by
    simpa [𝒬] using hOG
  let ⟨h1, h2, h3⟩ := (isOrderedGroupoid_equivPartialGroupoid_iff 𝒬).mp h𝒬
  { toObjFreeGroupoid := 𝒬
    toPartialOrder := inferInstance
    inv_mono := h1
    comp_mono := h2
    existsUnique_restrict := h3 }

/-- Canonical equivalence between bundled `OrderedGroupoid Q` and pairs of a `[PartialOrder Q]`
with a `CategoryTheory.PartialGroupoid Q` satisfying `IsOrderedGroupoid`. -/
noncomputable def equivPartialGroupoidOrdered :
    OrderedGroupoid Q ≃
      Σ (po : PartialOrder Q),
        {𝒢 : CategoryTheory.PartialGroupoid Q //
          @CategoryTheory.PartialGroupoid.IsOrderedGroupoid Q 𝒢 po} where
  toFun 𝒢 := ⟨𝒢.toPartialOrder, ⟨ObjFreeGroupoid.equivPartialGroupoid 𝒢.toObjFreeGroupoid,
    𝒢.isOrderedGroupoid_equivPartialGroupoid⟩⟩
  invFun p :=
    let _ : PartialOrder Q := p.1
    ofPartialGroupoidIsOrdered p.2.property
  left_inv 𝒢 := by
    rcases 𝒢 with ⟨𝒬, po, h1, h2, h3⟩
    have h𝒬 : ObjFreeGroupoid.equivPartialGroupoid.symm
        (ObjFreeGroupoid.equivPartialGroupoid 𝒬) = 𝒬 :=
      ObjFreeGroupoid.equivPartialGroupoid.symm_apply_apply 𝒬
    have eq_of : ∀ {𝒢₁ 𝒢₂ : OrderedGroupoid Q},
        𝒢₁.toObjFreeGroupoid = 𝒢₂.toObjFreeGroupoid →
        𝒢₁.toPartialOrder = 𝒢₂.toPartialOrder → 𝒢₁ = 𝒢₂ := by
      rintro ⟨𝒬₁, po₁, _, _, _⟩ ⟨𝒬₂, po₂, _, _, _⟩ hq hp
      dsimp only at hq hp; subst hq; subst hp; rfl
    exact eq_of h𝒬 rfl
  right_inv p := by
    rcases p with ⟨po, ⟨𝒢, hOG⟩⟩
    let _ : PartialOrder Q := po
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
    exact ObjFreeGroupoid.equivPartialGroupoid.apply_symm_apply 𝒢

end Basic
end OrderedGroupoid

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma pair_isTwoSidedIdentity {X : Type u} [DecidableEq X] (a : X) :
    IsTwoSidedIdentity (fun p q : X × X ↦ if p.2 = q.1 then some (p.1, q.2) else none) (a, a) := by
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · by_cases h : a = p.1
    · simp only [h, ↓reduceIte, Prod.mk.eta]
    · simp [h] at hp
  · by_cases h : p.2 = a
    · simp only [h, ↓reduceIte]
      exact congrArg some (Prod.ext rfl h.symm)
    · simp [h] at hp

/-- The pair ordered groupoid on `X × X` equipped with the discrete partial order `Eq`, partial
composition `(x₁, x₂) ∘ (y₁, y₂) = some (x₁, y₂)` when `x₂ = y₁`, and inversion
`(x₁, x₂)' = (x₂, x₁)`. -/
def pairOrderedGroupoid (X : Type u) [DecidableEq X] : OrderedGroupoid (X × X) :=
  let hid : ∀ a : X, IsTwoSidedIdentity
      (fun p q : X × X ↦ if p.2 = q.1 then some (p.1, q.2) else none) (a, a) := fun a ↦
    ⟨fun p hp ↦ by
      by_cases h : a = p.1
      · simp only [h, ↓reduceIte, Prod.mk.eta]
      · simp [h] at hp,
     fun p hp ↦ by
      by_cases h : p.2 = a
      · simp only [h, ↓reduceIte]
        exact congrArg some (Prod.ext rfl h.symm)
      · simp [h] at hp⟩
  let 𝒞 : ObjFreeCategory (X × X) :=
    { comp? := fun p q ↦ if p.2 = q.1 then some (p.1, q.2) else none
      comp?_assoc := fun x y z ↦ by
        by_cases hyz : y.2 = z.1 <;> by_cases hxy : x.2 = y.1 <;> simp [hyz, hxy]
      comp_assoc := fun x y z hxy hyz ↦ by
        by_cases h1 : y.2 = z.1 <;> by_cases h2 : x.2 = y.1 <;> simp_all
      exists_id := fun x ↦
        ⟨⟨(x.1, x.1), hid x.1, by simp⟩,
         ⟨(x.2, x.2), hid x.2, by simp⟩⟩ }
  { toObjFreeCategory := 𝒞
    inv := fun p ↦ (p.2, p.1)
    comp?_self_inv := fun s ↦ by
      have hd : 𝒞.dom s = (s.1, s.1) :=
        (𝒞.dom_unique (hid s.1) (by simp [ObjFreeCategory.Comp, 𝒞])).symm
      change (if s.2 = s.2 then some (s.1, s.1) else none) = some (𝒞.dom s)
      simp [hd]
    comp?_inv_self := fun s ↦ by
      have hr : 𝒞.ran s = (s.2, s.2) :=
        (𝒞.ran_unique (hid s.2) (by simp [ObjFreeCategory.Comp, 𝒞])).symm
      change (if s.1 = s.1 then some (s.2, s.2) else none) = some (𝒞.ran s)
      simp [hr]
    le := fun a b ↦ a = b
    lt := fun _ _ ↦ False
    le_refl := fun _ ↦ rfl
    le_trans := fun _ _ _ h1 h2 ↦ h1.trans h2
    lt_iff_le_not_ge := fun _ _ ↦ ⟨False.elim, fun ⟨h1, h2⟩ ↦ h2 h1.symm⟩
    le_antisymm := fun _ _ h1 _ ↦ h1
    inv_mono := by
      rintro x y rfl
      rfl
    comp_mono := by
      rintro x₁ _ y₁ _ _ _ rfl rfl
      rfl
    existsUnique_restrict := fun e x _ hle ↦
      ⟨x, ⟨rfl, hle.symm⟩, fun _ hy ↦ hy.1⟩ }

/-- The poset ordered groupoid on a partial order `P` with partial composition
`a ∘ b = some a` when `a = b` (and `none` otherwise), trivial inversion `a' = a`, and the
given partial order on `P`. -/
def posetOrderedGroupoid (P : Type u) [PartialOrder P] [DecidableEq P] : OrderedGroupoid P :=
  let hid : ∀ e : P, IsTwoSidedIdentity (fun a b : P ↦ if a = b then some a else none) e :=
    fun e ↦
      ⟨fun x hx ↦ by
        by_cases h : e = x
        · simp [h]
        · simp [h] at hx,
       fun x hx ↦ by
        by_cases h : x = e
        · simp [h]
        · simp [h] at hx⟩
  let 𝒞 : ObjFreeCategory P :=
    { comp? := fun a b ↦ if a = b then some a else none
      comp?_assoc := fun x y z ↦ by
        by_cases hyz : y = z <;> by_cases hxy : x = y <;> simp_all
      comp_assoc := fun x y z hxy hyz ↦ by
        by_cases h1 : y = z <;> by_cases h2 : x = y <;> simp_all
      exists_id := fun x ↦
        ⟨⟨x, hid x, by simp⟩,
         ⟨x, hid x, by simp⟩⟩ }
  have hd : ∀ y : P, 𝒞.dom y = y := fun y ↦
    (𝒞.dom_unique (hid y) (by simp [ObjFreeCategory.Comp, 𝒞])).symm
  have hr : ∀ y : P, 𝒞.ran y = y := fun y ↦
    (𝒞.ran_unique (hid y) (by simp [ObjFreeCategory.Comp, 𝒞])).symm
  { toObjFreeCategory := 𝒞
    inv := fun a ↦ a
    comp?_self_inv := fun s ↦ by
      change (if s = s then some s else none) = some (𝒞.dom s)
      simp [hd s]
    comp?_inv_self := fun s ↦ by
      change (if s = s then some s else none) = some (𝒞.ran s)
      simp [hr s]
    toPartialOrder := inferInstance
    inv_mono := fun _ _ h ↦ h
    comp_mono := fun {x₁ x₂ y₁ y₂} h₁ h₂ hx _ ↦ by
      have heq1 : x₁ = y₁ := by
        by_cases h : x₁ = y₁
        · exact h
        · change (if x₁ = y₁ then some x₁ else none).isSome = true at h₁
          simp [h] at h₁
      have heq2 : x₂ = y₂ := by
        by_cases h : x₂ = y₂
        · exact h
        · change (if x₂ = y₂ then some x₂ else none).isSome = true at h₂
          simp [h] at h₂
      have hc1 : 𝒞.comp x₁ y₁ h₁ = x₁ :=
        𝒞.comp_eq_of_comp?_eq_some
          (by change (if x₁ = y₁ then some x₁ else none) = some x₁; simp [heq1]) h₁
      have hc2 : 𝒞.comp x₂ y₂ h₂ = x₂ :=
        𝒞.comp_eq_of_comp?_eq_some
          (by change (if x₂ = y₂ then some x₂ else none) = some x₂; simp [heq2]) h₂
      change 𝒞.comp x₁ y₁ h₁ ≤ 𝒞.comp x₂ y₂ h₂
      rw [hc1, hc2]
      exact hx
    existsUnique_restrict := fun e x _ hle ↦ by
      change e ≤ 𝒞.dom x at hle
      refine ⟨e, ⟨by rwa [hd x] at hle, hd e⟩, fun y hy ↦ ?_⟩
      rw [← hd y, hy.2] }

/-- Non-vacuity witness theorem establishing that `OrderedGroupoid` admits both a nontrivial
multi-identity groupoid (`pairOrderedGroupoid Bool`) with non-identity morphisms and a
nontrivial non-discrete ordered groupoid (`posetOrderedGroupoid Bool`). -/
theorem exists_nontrivial_orderedGroupoid_witnesses :
    (∃ (G : Type) (𝒢 : OrderedGroupoid G), ∃ e₁ e₂ s : G,
      𝒢.IsIdentity e₁ ∧ 𝒢.IsIdentity e₂ ∧ e₁ ≠ e₂ ∧ ¬ 𝒢.IsIdentity s) ∧
    (∃ (P : Type) (𝒬 : OrderedGroupoid P), ∃ x y : P, 𝒬.le x y ∧ x ≠ y) := by
  refine ⟨⟨Bool × Bool, pairOrderedGroupoid Bool, (false, false), (true, true), (false, true),
    pair_isTwoSidedIdentity false, pair_isTwoSidedIdentity true, by decide, fun hs ↦ ?_⟩,
    ⟨Bool, posetOrderedGroupoid Bool, false, true, (by decide : false ≤ true), by decide⟩⟩
  have h := hs.1 (true, true) (by decide)
  change (if (false, true).2 = (true, true).1
    then some ((false, true).1, (true, true).2) else none) = some (true, true) at h
  simp at h

end NonVacuityWitnesses

end PartialBinaryAlgebra
