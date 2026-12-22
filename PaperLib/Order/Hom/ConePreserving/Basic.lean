module

public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Directed
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Order.Bounds.Basic

/-!
# Cone-Preserving Maps on Preorders and Posets

This module develops the foundational theory of upper-cone-preserving maps and their strict and
strong variants between types equipped with `≤`, preorders, and partial orders, proved under
standard Lean axioms:

1. **Core predicates and hierarchy (`PaperLib.Order.IsUpperConePreserving`,
   `PaperLib.Order.IsStrictlyUpperConePreserving`,
   `PaperLib.Order.IsStronglyUpperConePreserving`)**: a map `f : P → Q` is *upper cone preserving*
   if `f '' upperBounds {x, y} = upperBounds {f x, f y}` for all `x, y : P`; *strictly upper cone
   preserving* if this holds whenever `x ≠ y`; and *strongly upper cone preserving* if this holds
   whenever `f x ≠ f y`. We establish the implication hierarchy, identity, composition, and order
   isomorphism invariance.
2. **Order-theoretic characterizations and rigidity**: monotone maps map cones into cones
   (`PaperLib.Order.Monotone.image_upperBounds_subset`,
   `PaperLib.Order.Monotone.image_lowerBounds_subset`,
   `PaperLib.Order.Monotone.image_upperBounds_pair_subset`,
   `PaperLib.Order.Monotone.image_lowerBounds_pair_subset`,
   `PaperLib.Order.monotone_iff_image_Ici_subset`,
   `PaperLib.Order.monotone_iff_image_Iic_subset`); every strongly, strictly, or full upper
   cone preserving map is monotone (`PaperLib.Order.IsStronglyUpperConePreserving.monotone`,
   `PaperLib.Order.IsStrictlyUpperConePreserving.monotone`,
   `PaperLib.Order.IsUpperConePreserving.monotone`), and upper cone preserving maps preserve
   upper sets (`PaperLib.Order.IsUpperConePreserving.image_isUpperSet`). A constant map
   `Function.const P a` from a nonempty preorder `P` to a partial order `Q` is upper cone
   preserving iff `P` is upward directed and `a` is maximal in `Q`
   (`PaperLib.Order.isUpperConePreserving_const_iff_of_nonempty`, specialized to self-maps in
   `PaperLib.Order.isUpperConePreserving_const_iff`), forcing any preorder in which every monotone
   self-map preserves upper cones to be a subsingleton
   (`PaperLib.Order.Subsingleton.of_forall_monotone_isUpperConePreserving`) and, when nonempty, of
   cardinality `1` (`PaperLib.Order.Nat.card_eq_one_of_forall_monotone_isUpperConePreserving`).
   Conversely, injective maps preserving principal upper cones are upper cone preserving
   (`PaperLib.Order.isUpperConePreserving_of_injective_image_Ici`).
3. **Concrete separation witnesses**: witnesses on `Bool`, `ℕ`, and `Fin 3` separating `Monotone`,
   `StrictMono`, `PaperLib.Order.IsStronglyUpperConePreserving`,
   `PaperLib.Order.IsStrictlyUpperConePreserving`, and `PaperLib.Order.IsUpperConePreserving`.

## Main definitions

- `PaperLib.Order.IsUpperConePreserving`: maps preserving all binary upper cones
  `upperBounds {x, y}`.
- `PaperLib.Order.IsStrictlyUpperConePreserving`: maps preserving binary upper cones of distinct
  pairs `x ≠ y`.
- `PaperLib.Order.IsStronglyUpperConePreserving`: maps preserving binary upper cones of pairs with
  `f x ≠ f y`.

## Main results

- `PaperLib.Order.isUpperConePreserving_def`, `PaperLib.Order.isUpperConePreserving_iff`,
  `PaperLib.Order.isStrictlyUpperConePreserving_def`,
  `PaperLib.Order.isStrictlyUpperConePreserving_iff`,
  `PaperLib.Order.isStronglyUpperConePreserving_def`,
  `PaperLib.Order.isStronglyUpperConePreserving_iff`: definitional and characterization lemmas.
- `PaperLib.Order.IsUpperConePreserving.image_upperBounds_pair`,
  `PaperLib.Order.IsStrictlyUpperConePreserving.image_upperBounds_pair`,
  `PaperLib.Order.IsStronglyUpperConePreserving.image_upperBounds_pair`,
  `PaperLib.Order.IsUpperConePreserving.image_Ici`,
  `PaperLib.Order.IsUpperConePreserving.isStrictlyUpperConePreserving`,
  `PaperLib.Order.IsStrictlyUpperConePreserving.isStronglyUpperConePreserving`,
  `PaperLib.Order.IsUpperConePreserving.isStronglyUpperConePreserving`,
  `PaperLib.Order.isStronglyUpperConePreserving_const`,
  `PaperLib.Order.isUpperConePreserving_id`, `PaperLib.Order.IsUpperConePreserving.comp`,
  `PaperLib.Order.IsStronglyUpperConePreserving.comp`,
  `PaperLib.Order.OrderIso.isUpperConePreserving`: structural API and hierarchy.
- `PaperLib.Order.Monotone.image_upperBounds_subset`,
  `PaperLib.Order.Monotone.image_lowerBounds_subset`,
  `PaperLib.Order.Monotone.image_upperBounds_pair_subset`,
  `PaperLib.Order.Monotone.image_lowerBounds_pair_subset`,
  `PaperLib.Order.monotone_iff_image_Ici_subset`,
  `PaperLib.Order.monotone_iff_image_Iic_subset`,
  `PaperLib.Order.IsStronglyUpperConePreserving.monotone`,
  `PaperLib.Order.IsStrictlyUpperConePreserving.monotone`,
  `PaperLib.Order.IsUpperConePreserving.monotone`,
  `PaperLib.Order.IsUpperConePreserving.image_isUpperSet`,
  `PaperLib.Order.isUpperConePreserving_const_iff_of_nonempty`,
  `PaperLib.Order.isUpperConePreserving_const_iff`,
  `PaperLib.Order.Subsingleton.of_forall_monotone_isUpperConePreserving`,
  `PaperLib.Order.Nat.card_eq_one_of_forall_monotone_isUpperConePreserving`,
  `PaperLib.Order.isUpperConePreserving_of_injective_image_Ici`: preorder and partial-order
  characterizations.
- `PaperLib.Order.isUpperConePreserving_const_bool_true`,
  `PaperLib.Order.not_isUpperConePreserving_const_bool_false`,
  `PaperLib.Order.exists_monotone_not_isUpperConePreserving_bool`,
  `PaperLib.Order.strictMono_two_mul_nat`,
  `PaperLib.Order.not_isStronglyUpperConePreserving_two_mul_nat`,
  `PaperLib.Order.exists_strictMono_not_isStronglyUpperConePreserving_nat`,
  `PaperLib.Order.isStronglyUpperConePreserving_const_bool_false`,
  `PaperLib.Order.not_isStrictlyUpperConePreserving_const_bool_false`,
  `PaperLib.Order.isStrictlyUpperConePreserving_fin3_collapse`,
  `PaperLib.Order.not_isUpperConePreserving_fin3_collapse`: non-vacuity and separation witnesses.

## References

- I. Chajda and H. Länger, *Monotone and cone preserving mappings on posets*,
  Math. Bohem. **147** (2022), no. 4, 495–506. DOI: `10.21136/mb.2022.0026-21`.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed.,
  Cambridge University Press, 2002. ISBN: `0-521-78451-4`.
- B. S. W. Schröder, *Ordered Sets: An Introduction*, Birkhäuser, 2003.
  DOI: `10.1007/978-1-4612-0053-6`.
-/

public section

namespace PaperLib.Order

/-! ### Definitions and basic hierarchy -/

section Definitions

variable {P Q : Type*} [LE P] [LE Q]

/-- A map `f : P → Q` between types equipped with `≤` is *upper cone preserving* if for every
`x, y : P`, the image of the joint upper cone `upperBounds {x, y}` equals
`upperBounds {f x, f y}`. -/
@[expose]
def IsUpperConePreserving (f : P → Q) : Prop :=
  ∀ x y : P, f '' upperBounds {x, y} = upperBounds {f x, f y}

/-- Definitional equality for `IsUpperConePreserving`. -/
lemma isUpperConePreserving_def (f : P → Q) :
    IsUpperConePreserving f = (∀ x y : P, f '' upperBounds {x, y} = upperBounds {f x, f y}) :=
  rfl

/-- Characterization of `IsUpperConePreserving`. -/
@[grind =]
lemma isUpperConePreserving_iff {f : P → Q} :
    IsUpperConePreserving f ↔ ∀ x y : P, f '' upperBounds {x, y} = upperBounds {f x, f y} :=
  Iff.rfl

/-- A map `f : P → Q` between types equipped with `≤` is *strictly upper cone preserving* if
`f '' upperBounds {x, y} = upperBounds {f x, f y}` for all distinct `x ≠ y` in `P`. -/
@[expose]
def IsStrictlyUpperConePreserving (f : P → Q) : Prop :=
  ∀ x y : P, x ≠ y → f '' upperBounds {x, y} = upperBounds {f x, f y}

/-- Definitional equality for `IsStrictlyUpperConePreserving`. -/
lemma isStrictlyUpperConePreserving_def (f : P → Q) :
    IsStrictlyUpperConePreserving f =
      (∀ x y : P, x ≠ y → f '' upperBounds {x, y} = upperBounds {f x, f y}) :=
  rfl

/-- Characterization of `IsStrictlyUpperConePreserving`. -/
@[grind =]
lemma isStrictlyUpperConePreserving_iff {f : P → Q} :
    IsStrictlyUpperConePreserving f ↔
      ∀ x y : P, x ≠ y → f '' upperBounds {x, y} = upperBounds {f x, f y} :=
  Iff.rfl

/-- A map `f : P → Q` between types equipped with `≤` is *strongly upper cone preserving* if
`f '' upperBounds {x, y} = upperBounds {f x, f y}` whenever `f x ≠ f y`. -/
@[expose]
def IsStronglyUpperConePreserving (f : P → Q) : Prop :=
  ∀ x y : P, f x ≠ f y → f '' upperBounds {x, y} = upperBounds {f x, f y}

/-- Definitional equality for `IsStronglyUpperConePreserving`. -/
lemma isStronglyUpperConePreserving_def (f : P → Q) :
    IsStronglyUpperConePreserving f =
      (∀ x y : P, f x ≠ f y → f '' upperBounds {x, y} = upperBounds {f x, f y}) :=
  rfl

/-- Characterization of `IsStronglyUpperConePreserving`. -/
@[grind =]
lemma isStronglyUpperConePreserving_iff {f : P → Q} :
    IsStronglyUpperConePreserving f ↔
      ∀ x y : P, f x ≠ f y → f '' upperBounds {x, y} = upperBounds {f x, f y} :=
  Iff.rfl

/-- An upper cone preserving map preserves binary upper cones `upperBounds {x, y}`. -/
lemma IsUpperConePreserving.image_upperBounds_pair {f : P → Q} (hf : IsUpperConePreserving f)
    (x y : P) :
    f '' upperBounds {x, y} = upperBounds {f x, f y} :=
  hf x y

/-- A strictly upper cone preserving map preserves binary upper cones of distinct elements. -/
lemma IsStrictlyUpperConePreserving.image_upperBounds_pair {f : P → Q}
    (hf : IsStrictlyUpperConePreserving f) {x y : P} (hxy : x ≠ y) :
    f '' upperBounds {x, y} = upperBounds {f x, f y} :=
  hf x y hxy

/-- A strongly upper cone preserving map preserves binary upper cones of pairs with distinct
images. -/
lemma IsStronglyUpperConePreserving.image_upperBounds_pair {f : P → Q}
    (hf : IsStronglyUpperConePreserving f) {x y : P} (hfxy : f x ≠ f y) :
    f '' upperBounds {x, y} = upperBounds {f x, f y} :=
  hf x y hfxy

/-- Every upper cone preserving map is strictly upper cone preserving. -/
theorem IsUpperConePreserving.isStrictlyUpperConePreserving {f : P → Q}
    (hf : IsUpperConePreserving f) : IsStrictlyUpperConePreserving f :=
  fun x y _ ↦ hf x y

/-- Every strictly upper cone preserving map is strongly upper cone preserving. -/
theorem IsStrictlyUpperConePreserving.isStronglyUpperConePreserving {f : P → Q}
    (hf : IsStrictlyUpperConePreserving f) : IsStronglyUpperConePreserving f :=
  fun x y hne ↦ hf x y fun h ↦ hne (congrArg f h)

/-- Every upper cone preserving map is strongly upper cone preserving. -/
theorem IsUpperConePreserving.isStronglyUpperConePreserving {f : P → Q}
    (hf : IsUpperConePreserving f) : IsStronglyUpperConePreserving f :=
  hf.isStrictlyUpperConePreserving.isStronglyUpperConePreserving

/-- Every constant map is vacuously strongly upper cone preserving. -/
theorem isStronglyUpperConePreserving_const (a : Q) :
    IsStronglyUpperConePreserving (Function.const P a) :=
  fun _ _ hne ↦ (hne rfl).elim

/-- Upper cone preservation propagates forward to upper sets: the image of an upper set under an
upper cone preserving map is an upper set. -/
theorem IsUpperConePreserving.image_isUpperSet {f : P → Q} (hf : IsUpperConePreserving f)
    {F : Set P} (hF : IsUpperSet F) : IsUpperSet (f '' F) := by
  rintro q₁ q₂ hq ⟨x, hx, rfl⟩
  have hmem : q₂ ∈ f '' upperBounds {x, x} := by
    rw [hf x x]
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl <;> exact hq
  obtain ⟨y, hy, rfl⟩ := hmem
  exact ⟨y, hF (hy (Set.mem_insert x {x})) hx, rfl⟩

/-- Every order isomorphism is upper cone preserving. -/
theorem OrderIso.isUpperConePreserving (e : P ≃o Q) : IsUpperConePreserving e := by
  intro x y
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩ w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact e.map_rel_iff.mpr (hz (Set.mem_insert _ _))
    · exact e.map_rel_iff.mpr (hz (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · intro hq
    refine ⟨e.symm q, fun z hz ↦ ?_, e.apply_symm_apply q⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact e.map_rel_iff.mp
        (by simpa only [e.apply_symm_apply] using hq (Set.mem_insert _ _))
    · exact e.map_rel_iff.mp (by
        simpa only [e.apply_symm_apply] using hq (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

end Definitions

section IdentityAndComposition

/-- The identity map on any type equipped with `≤` is upper cone preserving. -/
theorem isUpperConePreserving_id {P : Type*} [LE P] : IsUpperConePreserving (id : P → P) :=
  fun _ _ ↦ Set.image_id _

/-- Composition of upper cone preserving maps is upper cone preserving. -/
theorem IsUpperConePreserving.comp {P Q R : Type*} [LE P] [LE Q] [LE R] {g : Q → R} {f : P → Q}
    (hg : IsUpperConePreserving g) (hf : IsUpperConePreserving f) :
    IsUpperConePreserving (g ∘ f) := fun x y ↦ by
  rw [Set.image_comp, hf x y]
  exact hg (f x) (f y)

/-- Composition of strongly upper cone preserving maps is strongly upper cone preserving. -/
theorem IsStronglyUpperConePreserving.comp {P Q R : Type*} [LE P] [LE Q] [LE R]
    {g : Q → R} {f : P → Q} (hg : IsStronglyUpperConePreserving g)
    (hf : IsStronglyUpperConePreserving f) : IsStronglyUpperConePreserving (g ∘ f) :=
  fun x y hne ↦ by
    rw [Set.image_comp, hf x y fun h ↦ hne (congrArg g h)]
    exact hg (f x) (f y) hne

end IdentityAndComposition

/-! ### General preorder and partial-order properties -/

section PreorderProperties

variable {P Q : Type*} [Preorder P] [Preorder Q]

private lemma upperBounds_pair_eq_inter_Ici {α : Type*} [Preorder α] (a b : α) :
    upperBounds ({a, b} : Set α) = Set.Ici a ∩ Set.Ici b := by
  ext z
  simp [upperBounds]

/-- An upper cone preserving map between preorders preserves principal upper cones `Set.Ici x`. -/
theorem IsUpperConePreserving.image_Ici {f : P → Q} (hf : IsUpperConePreserving f) (x : P) :
    f '' Set.Ici x = Set.Ici (f x) := by
  simpa only [Set.pair_eq_singleton, upperBounds_singleton] using hf x x

/-- Any injective map between preorders preserving all principal upper cones `Set.Ici x` is
upper cone preserving. -/
theorem isUpperConePreserving_of_injective_image_Ici {f : P → Q} (hf : Function.Injective f)
    (hIci : ∀ x : P, f '' Set.Ici x = Set.Ici (f x)) : IsUpperConePreserving f := by
  intro x y
  rw [upperBounds_pair_eq_inter_Ici, upperBounds_pair_eq_inter_Ici, Set.image_inter hf, hIci x,
    hIci y]

/-- A monotone map sends `upperBounds s` into `upperBounds (f '' s)`. -/
theorem Monotone.image_upperBounds_subset {f : P → Q} (hf : Monotone f) (s : Set P) :
    f '' upperBounds s ⊆ upperBounds (f '' s) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  exact hf (ha hb)

/-- A monotone map sends `lowerBounds s` into `lowerBounds (f '' s)`. -/
theorem Monotone.image_lowerBounds_subset {f : P → Q} (hf : Monotone f) (s : Set P) :
    f '' lowerBounds s ⊆ lowerBounds (f '' s) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  exact hf (ha hb)

/-- A monotone map sends `upperBounds {x, y}` into `upperBounds {f x, f y}`. -/
theorem Monotone.image_upperBounds_pair_subset {f : P → Q} (hf : Monotone f) (x y : P) :
    f '' upperBounds {x, y} ⊆ upperBounds {f x, f y} := by
  simpa only [Set.image_pair] using Monotone.image_upperBounds_subset hf {x, y}

/-- A monotone map sends `lowerBounds {x, y}` into `lowerBounds {f x, f y}`. -/
theorem Monotone.image_lowerBounds_pair_subset {f : P → Q} (hf : Monotone f) (x y : P) :
    f '' lowerBounds {x, y} ⊆ lowerBounds {f x, f y} := by
  simpa only [Set.image_pair] using Monotone.image_lowerBounds_subset hf {x, y}

/-- A map between preorders is monotone if and only if it maps every principal upper cone
`Set.Ici x` into `Set.Ici (f x)`. -/
theorem monotone_iff_image_Ici_subset {f : P → Q} :
    Monotone f ↔ ∀ x : P, f '' Set.Ici x ⊆ Set.Ici (f x) :=
  ⟨fun hf _ _ ⟨_, hy, h⟩ ↦ h ▸ hf hy, fun h x _ hxy ↦ h x ⟨_, hxy, rfl⟩⟩

/-- A map between preorders is monotone if and only if it maps every principal lower cone
`Set.Iic x` into `Set.Iic (f x)`. -/
theorem monotone_iff_image_Iic_subset {f : P → Q} :
    Monotone f ↔ ∀ x : P, f '' Set.Iic x ⊆ Set.Iic (f x) :=
  ⟨fun hf _ _ ⟨_, hy, h⟩ ↦ h ▸ hf hy, fun h _ y hxy ↦ h y ⟨_, hxy, rfl⟩⟩

/-- Every strongly upper cone preserving map between preorders is monotone. -/
theorem IsStronglyUpperConePreserving.monotone {f : P → Q}
    (hf : IsStronglyUpperConePreserving f) : Monotone f := by
  intro x y hxy
  by_cases h : f x = f y
  · exact h.le
  · have hy : y ∈ upperBounds ({x, y} : Set P) := by
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact hxy
      · exact le_rfl
    have hfy : f y ∈ upperBounds ({f x, f y} : Set Q) := by
      rw [← hf x y h]
      exact Set.mem_image_of_mem f hy
    exact hfy (Set.mem_insert _ _)

/-- Every strictly upper cone preserving map between preorders is monotone. -/
theorem IsStrictlyUpperConePreserving.monotone {f : P → Q}
    (hf : IsStrictlyUpperConePreserving f) : Monotone f :=
  hf.isStronglyUpperConePreserving.monotone

/-- Every upper cone preserving map between preorders is monotone. -/
theorem IsUpperConePreserving.monotone {f : P → Q} (hf : IsUpperConePreserving f) : Monotone f :=
  hf.isStronglyUpperConePreserving.monotone

end PreorderProperties

section PartialOrderProperties

/-- A constant map `Function.const P a` from a nonempty preorder `P` to a partial order `Q` is
upper cone preserving if and only if `P` is upward directed and `a` is maximal in `Q`. -/
theorem isUpperConePreserving_const_iff_of_nonempty {P Q : Type*} [Preorder P] [Nonempty P]
    [PartialOrder Q] {a : Q} :
    IsDirectedOrder P ∧ IsMax a ↔ IsUpperConePreserving (Function.const P a) := by
  constructor
  · rintro ⟨hdir, hmax⟩ x y
    obtain ⟨z, hxz, hyz⟩ := exists_ge_ge x y
    ext q
    simp only [Set.mem_image, Function.const_apply]
    constructor
    · rintro ⟨_, _, rfl⟩ w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl <;> exact le_rfl
    · intro haq
      have haq' : a ≤ q := haq (Set.mem_insert a {a})
      refine ⟨z, ?_, ?_⟩
      · intro w hw
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl <;> assumption
      · exact le_antisymm haq' (hmax haq')
  · intro hf
    refine ⟨⟨fun x y ↦ ?_⟩, fun b hab ↦ ?_⟩
    · have ha : a ∈ upperBounds ({Function.const P a x, Function.const P a y} : Set Q) := by
        simp [upperBounds]
      rw [← hf x y] at ha
      obtain ⟨z, hz, -⟩ := ha
      exact ⟨z, hz (Set.mem_insert _ _), hz (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
    · obtain ⟨x₀⟩ := ‹Nonempty P›
      have hb : b ∈ Set.Ici (Function.const P a x₀) := hab
      rw [← hf.image_Ici x₀] at hb
      obtain ⟨_, _, hba⟩ := hb
      exact hba ▸ le_rfl

/-- A constant self-map `Function.const P a` on a partial order `P` is upper cone preserving if
and only if `P` is upward directed and `a` is maximal in `P`. -/
theorem isUpperConePreserving_const_iff {P : Type*} [PartialOrder P] {a : P} :
    IsDirectedOrder P ∧ IsMax a ↔ IsUpperConePreserving (Function.const P a) :=
  let : Nonempty P := ⟨a⟩
  isUpperConePreserving_const_iff_of_nonempty

/-- If every monotone self-map on a preorder `P` is upper cone preserving, then `P` is a
subsingleton. -/
theorem Subsingleton.of_forall_monotone_isUpperConePreserving {P : Type*} [Preorder P]
    (h : ∀ f : P → P, Monotone f → IsUpperConePreserving f) : Subsingleton P := by
  refine ⟨fun x y ↦ ?_⟩
  have hx : IsUpperConePreserving (Function.const P x) := h (Function.const P x) monotone_const
  have hy : IsUpperConePreserving (Function.const P y) := h (Function.const P y) monotone_const
  have hmem : x ∈ Function.const P x '' upperBounds {x, y} := by
    rw [hx.image_upperBounds_pair x y]
    simp [upperBounds]
  obtain ⟨z, hz, -⟩ := hmem
  have hzIci : z ∈ Set.Ici (Function.const P x x) := hz (Set.mem_insert _ _)
  rw [← hx.image_Ici x] at hzIci
  obtain ⟨_, _, hxz⟩ := hzIci
  dsimp only [Function.const_apply] at hxz
  have hyx : y ≤ x := hxz ▸ hz (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hxIci : x ∈ Set.Ici (Function.const P y y) := hyx
  rw [← hy.image_Ici y] at hxIci
  obtain ⟨_, _, hyx_eq⟩ := hxIci
  exact hyx_eq.symm

/-- If every monotone self-map on a nonempty preorder `P` is upper cone preserving, then
`Nat.card P = 1`. -/
theorem Nat.card_eq_one_of_forall_monotone_isUpperConePreserving {P : Type*} [Preorder P]
    [Nonempty P] (h : ∀ f : P → P, Monotone f → IsUpperConePreserving f) : Nat.card P = 1 := by
  have : Subsingleton P := Subsingleton.of_forall_monotone_isUpperConePreserving h
  exact _root_.Nat.card_unique

end PartialOrderProperties

/-! ### Concrete non-vacuity and separation witnesses -/

section SeparationWitnesses

/-- Positive witness on `Bool`: the constant map `true` is upper cone preserving. -/
theorem isUpperConePreserving_const_bool_true :
    IsUpperConePreserving (Function.const Bool true) :=
  isUpperConePreserving_const_iff.mp ⟨inferInstance, isMax_top⟩

/-- Negative witness on `Bool`: the constant map `false` is not upper cone preserving. -/
theorem not_isUpperConePreserving_const_bool_false :
    ¬ IsUpperConePreserving (Function.const Bool false) := by
  intro h
  have hmax : IsMax (false : Bool) := (isUpperConePreserving_const_iff.mpr h).2
  have hle : (true : Bool) ≤ false := hmax bot_le
  exact (by decide : ¬ (true : Bool) ≤ false) hle

/-- There exists a monotone map on `Bool` that is not upper cone preserving. -/
theorem exists_monotone_not_isUpperConePreserving_bool :
    ∃ f : Bool → Bool, Monotone f ∧ ¬ IsUpperConePreserving f :=
  ⟨Function.const Bool false, monotone_const, not_isUpperConePreserving_const_bool_false⟩

/-- Doubling on `ℕ` is strictly monotone. -/
theorem strictMono_two_mul_nat : StrictMono (fun n : ℕ ↦ 2 * n) :=
  fun _ _ h ↦ by dsimp only; omega

/-- Doubling on `ℕ` is not strongly upper cone preserving, showing that `StrictMono` does not
imply `IsStronglyUpperConePreserving`. -/
theorem not_isStronglyUpperConePreserving_two_mul_nat :
    ¬ IsStronglyUpperConePreserving (fun n : ℕ ↦ 2 * n) := by
  intro h
  have hmem : (3 : ℕ) ∈ upperBounds {(fun n : ℕ ↦ 2 * n) 0, (fun n : ℕ ↦ 2 * n) 1} := by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl <;> decide
  rw [← h 0 1 (by decide)] at hmem
  obtain ⟨k, _, hk⟩ := hmem
  dsimp only at hk
  omega

/-- There exists a strictly monotone map on `ℕ` that is not strongly upper cone preserving. -/
theorem exists_strictMono_not_isStronglyUpperConePreserving_nat :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ¬ IsStronglyUpperConePreserving f :=
  ⟨fun n : ℕ ↦ 2 * n, strictMono_two_mul_nat, not_isStronglyUpperConePreserving_two_mul_nat⟩

/-- The constant map `false` on `Bool` is strongly upper cone preserving. -/
theorem isStronglyUpperConePreserving_const_bool_false :
    IsStronglyUpperConePreserving (Function.const Bool false) :=
  isStronglyUpperConePreserving_const false

/-- The constant map `false` on `Bool` is not strictly upper cone preserving, separating
`IsStronglyUpperConePreserving` from `IsStrictlyUpperConePreserving`. -/
theorem not_isStrictlyUpperConePreserving_const_bool_false :
    ¬ IsStrictlyUpperConePreserving (Function.const Bool false) := by
  intro h
  have hmem : (true : Bool) ∈
      upperBounds {Function.const Bool false false, Function.const Bool false true} := by
    intro w hw
    simp only [Function.const_apply, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl <;> exact bot_le
  rw [← h false true Bool.false_ne_true] at hmem
  obtain ⟨_, _, hfalse⟩ := hmem
  cases hfalse

/-- The collapse map `1 ↦ 2` on `Fin 3` is strictly upper cone preserving. -/
theorem isStrictlyUpperConePreserving_fin3_collapse :
    IsStrictlyUpperConePreserving (fun x : Fin 3 ↦ if x = 1 then 2 else x) := by
  intro x y hne
  ext z
  have hmax : (x = 1 ∨ x = 2) ∨ (y = 1 ∨ y = 2) := by
    have hxy : x.val ≠ y.val := fun h ↦ hne (Fin.ext h)
    omega
  constructor
  · rintro ⟨w, hw, rfl⟩ v hv
    have hw12 : w = 1 ∨ w = 2 := by
      rcases hmax with (rfl | rfl) | (rfl | rfl)
      · have hle : (1 : Fin 3) ≤ w := hw (Set.mem_insert _ _)
        have : 1 ≤ w.val := hle
        omega
      · have hle : (2 : Fin 3) ≤ w := hw (Set.mem_insert _ _)
        exact Or.inr (le_antisymm (Fin.le_last w) hle)
      · have hle : (1 : Fin 3) ≤ w := hw (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        have : 1 ≤ w.val := hle
        omega
      · have hle : (2 : Fin 3) ≤ w := hw (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        exact Or.inr (le_antisymm (Fin.le_last w) hle)
    have hfw : (fun x : Fin 3 ↦ if x = 1 then 2 else x) w = 2 := by
      rcases hw12 with rfl | rfl <;> rfl
    rw [hfw]
    exact Fin.le_last v
  · intro hz
    have hz2 : z = 2 := by
      refine le_antisymm (Fin.le_last z) ?_
      rcases hmax with (rfl | rfl) | (rfl | rfl)
      · exact hz (Set.mem_insert _ _)
      · exact hz (Set.mem_insert _ _)
      · exact hz (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      · exact hz (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    refine ⟨2, fun w _ ↦ Fin.le_last w, ?_⟩
    simp [hz2]

/-- The collapse map `1 ↦ 2` on `Fin 3` is not upper cone preserving, separating
`IsStrictlyUpperConePreserving` from `IsUpperConePreserving`. -/
theorem not_isUpperConePreserving_fin3_collapse :
    ¬ IsUpperConePreserving (fun x : Fin 3 ↦ if x = 1 then 2 else x) := by
  intro h
  have hmem : (1 : Fin 3) ∈
      upperBounds {(fun x : Fin 3 ↦ if x = 1 then 2 else x) 0,
        (fun x : Fin 3 ↦ if x = 1 then 2 else x) 0} := by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl <;> decide
  rw [← h 0 0] at hmem
  obtain ⟨k, _, hk⟩ := hmem
  by_cases hk1 : k = 1
  · simp [hk1] at hk
  · simp only [hk1, ↓reduceIte] at hk

end SeparationWitnesses

end PaperLib.Order
