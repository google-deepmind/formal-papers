module

public import Mathlib.Topology.UnitInterval

import Mathlib.Tactic.Basic

/-!
# Fuzzy Maps, Composition, Equivalence, and Bijections

This module develops fuzzy maps $f : X \cdots \to Y$ between types, following Mordeson–Bhutani–
Rosenfeld and Yao Bingxue's formulation over the unit interval $[0, 1]$ (`unitInterval`):

- **Fuzzy map relations and composition** (`PaperLib.FuzzyMap.compRel`, `PaperLib.IsFuzzyMap`,
  `PaperLib.FuzzyMap`): a fuzzy relation `X → Y → unitInterval` assigning a unique fuzzy image
  `f.image x : Y` with grade `1` to each `x : X`, together with supremum-based relational
  composition `PaperLib.FuzzyMap.compRel` and `PaperLib.FuzzyMap.comp`, crisp indicator maps
  `PaperLib.FuzzyMap.crisp`, and identity `PaperLib.FuzzyMap.id`.
- **Fuzzy-image equivalence** (`PaperLib.FuzzyMap.Equiv`, `PaperLib.FuzzyMap.setoid`):
  identification of fuzzy maps having identical $1$-level images (`f ≡ g`), congruence of
  composition, and monoidal laws (`PaperLib.FuzzyMap.comp_assoc`,
  `PaperLib.FuzzyMap.comp_id_equiv`, `PaperLib.FuzzyMap.id_comp_equiv`).
- **Injectivity, surjectivity, bijectivity, and inverses** (`PaperLib.FuzzyMap.IsInjective`,
  `PaperLib.FuzzyMap.IsSurjective`, `PaperLib.FuzzyMap.IsBijective`, `PaperLib.FuzzyMap.invRel`,
  `PaperLib.FuzzyMap.inv`): exact equivalences with the corresponding properties of
  `PaperLib.FuzzyMap.image`, construction of the inverse fuzzy map `g(y, x) = f(x, y)` for
  bijective fuzzy maps, and inverse laws modulo `PaperLib.FuzzyMap.Equiv`.

## Main declarations

- `PaperLib.FuzzyMap.compRel`, `PaperLib.IsFuzzyMap`, `PaperLib.FuzzyMap`,
  `PaperLib.FuzzyMap.image`, `PaperLib.FuzzyMap.crisp`, `PaperLib.FuzzyMap.id`,
  `PaperLib.FuzzyMap.comp`, `PaperLib.FuzzyMap.comp_assoc`.
- `PaperLib.FuzzyMap.Equiv`, `PaperLib.FuzzyMap.setoid`, `PaperLib.FuzzyMap.comp_congr`,
  `PaperLib.FuzzyMap.comp_id_equiv`, `PaperLib.FuzzyMap.id_comp_equiv`.
- `PaperLib.FuzzyMap.IsInjective`, `PaperLib.FuzzyMap.IsSurjective`,
  `PaperLib.FuzzyMap.IsBijective`, `PaperLib.FuzzyMap.invRel`, `PaperLib.FuzzyMap.inv`,
  `PaperLib.FuzzyMap.inv_comp_equiv`, `PaperLib.FuzzyMap.comp_inv_equiv`.

## References

* Shiv Narain, Sunil Kumar, Sandeep Kumar, Gaurav Mittal, *Fuzzy Generalizations Of Automorphism
  and Inner Automorphism of Groups*, arXiv:1909.11184 (2019) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open unitInterval

section FuzzyRelations

variable {X Y Z : Type*}

/-- Composition of two fuzzy relations `f : X → Y → unitInterval` and
`g : Z → X → unitInterval`, defined by `(f ∘ g)(z, y) = sSup {f a y | g z a = 1}` (which equals
`0` when no `a : X` satisfies `g z a = 1`). -/
@[expose] noncomputable def FuzzyMap.compRel (f : X → Y → unitInterval) (g : Z → X → unitInterval)
    (z : Z) (y : Y) : unitInterval :=
  sSup ((fun a : X ↦ f a y) '' {a : X | g z a = 1})

/-- Definitional unfolding of `FuzzyMap.compRel`. -/
lemma FuzzyMap.compRel_def (f : X → Y → unitInterval) (g : Z → X → unitInterval) :
    FuzzyMap.compRel f g = fun z y ↦ sSup ((fun a : X ↦ f a y) '' {a : X | g z a = 1}) := rfl

/-- When no `a : X` satisfies `g z a = 1`, the composed fuzzy relation `FuzzyMap.compRel f g`
evaluates to `0` at `(z, y)`. -/
theorem FuzzyMap.compRel_eq_zero_of_forall_ne_one {f : X → Y → unitInterval}
    {g : Z → X → unitInterval} {z : Z} (hz : ∀ a : X, g z a ≠ 1) (y : Y) :
    FuzzyMap.compRel f g z y = 0 := by
  have hempty : {a : X | g z a = 1} = ∅ := Set.eq_empty_of_forall_notMem hz
  simp only [FuzzyMap.compRel_def, hempty, Set.image_empty, sSup_empty, bot_eq_zero]

/-- A fuzzy relation `f : X → Y → unitInterval` is a fuzzy map if every `x : X` admits a unique
fuzzy image `y : Y` with `f x y = 1`. -/
@[expose] def IsFuzzyMap (f : X → Y → unitInterval) : Prop :=
  ∀ x : X, ∃! y : Y, f x y = 1

/-- Definitional unfolding of `IsFuzzyMap`. -/
@[grind =] lemma isFuzzyMap_iff {f : X → Y → unitInterval} :
    IsFuzzyMap f ↔ ∀ x : X, ∃! y : Y, f x y = 1 := Iff.rfl

/-- If `g : Z → X → unitInterval` is a fuzzy map and `g z a = 1`, then
`FuzzyMap.compRel f g z y = f a y`. -/
theorem FuzzyMap.compRel_apply_of_isFuzzyMap {f : X → Y → unitInterval}
    {g : Z → X → unitInterval} (hg : IsFuzzyMap g) {z : Z} {a : X} (hga : g z a = 1) (y : Y) :
    FuzzyMap.compRel f g z y = f a y := by
  have hset : {b : X | g z b = 1} = {a} := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hgb ↦ ?_, fun hba ↦ hba ▸ hga⟩
    obtain ⟨u, _, hu_uniq⟩ := hg z
    exact (hu_uniq b hgb).trans (hu_uniq a hga).symm
  simp [FuzzyMap.compRel_def, hset]

end FuzzyRelations

/-- A bundled fuzzy map `f : X ⋯→ Y` is a fuzzy relation `X → Y → unitInterval` assigning a
unique fuzzy image `y : Y` with degree `1` to every `x : X`. -/
@[ext]
structure FuzzyMap (X Y : Type*) where
  /-- The underlying membership relation `X → Y → unitInterval`. -/
  memRel : X → Y → unitInterval
  /-- Every `x : X` has a unique `y : Y` with membership degree `1`. -/
  existsUnique_one : ∀ x : X, ∃! y : Y, memRel x y = 1

namespace FuzzyMap

section Core

variable {W X Y Z : Type*}

/-- Coercion of a `FuzzyMap X Y` to its underlying membership function `X → Y → unitInterval`. -/
instance instCoeFun : CoeFun (FuzzyMap X Y) (fun _ ↦ X → Y → unitInterval) where
  coe f := f.memRel

/-- Pointwise evaluation of a constructed `FuzzyMap.mk`. -/
@[simp] lemma coe_mk (f : X → Y → unitInterval) (hf : ∀ x : X, ∃! y : Y, f x y = 1)
    (x : X) (y : Y) : (FuzzyMap.mk f hf : FuzzyMap X Y) x y = f x y := rfl

/-- Two fuzzy maps are equal iff their membership values agree everywhere. -/
lemma ext_iff' {f g : FuzzyMap X Y} : f = g ↔ ∀ x y, f x y = g x y := by
  rw [FuzzyMap.ext_iff, funext_iff]
  simp [funext_iff]

/-- The unique fuzzy image `y : Y` associated to `x : X` by a fuzzy map `f : FuzzyMap X Y`. -/
@[expose] noncomputable def image (f : FuzzyMap X Y) (x : X) : Y :=
  Classical.choose (f.existsUnique_one x)

/-- Defining uniqueness property of `FuzzyMap.image`. -/
lemma image_spec (f : FuzzyMap X Y) (x : X) :
    f x (f.image x) = 1 ∧ ∀ y : Y, f x y = 1 → y = f.image x :=
  Classical.choose_spec (f.existsUnique_one x)

/-- Every fuzzy map evaluates to `1` at `(x, f.image x)`. -/
@[simp, grind =] lemma apply_image (f : FuzzyMap X Y) (x : X) : f x (f.image x) = 1 :=
  (f.image_spec x).1

/-- Any `y : Y` with `f x y = 1` equals `f.image x`. -/
lemma eq_image_of_apply_eq_one {f : FuzzyMap X Y} {x : X} {y : Y} (h : f x y = 1) :
    y = f.image x :=
  (f.image_spec x).2 y h

/-- Characterization of `f x y = 1` in terms of `f.image x`. -/
@[simp, grind =] lemma apply_eq_one_iff {f : FuzzyMap X Y} {x : X} {y : Y} :
    f x y = 1 ↔ y = f.image x :=
  ⟨eq_image_of_apply_eq_one, fun h ↦ h ▸ f.apply_image x⟩

/-- Every bundled `FuzzyMap` satisfies `IsFuzzyMap`. -/
lemma isFuzzyMap (f : FuzzyMap X Y) : IsFuzzyMap f := f.existsUnique_one

/-- Constructs a `FuzzyMap` from a predicate proof `IsFuzzyMap f`. -/
@[expose] def ofIsFuzzyMap (f : X → Y → unitInterval) (hf : IsFuzzyMap f) : FuzzyMap X Y :=
  ⟨f, hf⟩

/-- Pointwise evaluation of `FuzzyMap.ofIsFuzzyMap`. -/
@[simp, grind =] lemma ofIsFuzzyMap_apply (f : X → Y → unitInterval) (hf : IsFuzzyMap f)
    (x : X) (y : Y) : ofIsFuzzyMap f hf x y = f x y := rfl

/-- The crisp fuzzy map induced by an ordinary function `φ : X → Y`, taking value `1` when
`y = φ x` and `0` otherwise. -/
@[expose] noncomputable def crisp (φ : X → Y) : FuzzyMap X Y where
  memRel x y := by classical exact if y = φ x then 1 else 0
  existsUnique_one x := by
    classical
    refine ⟨φ x, by simp, fun y hy ↦ ?_⟩
    by_cases h : y = φ x
    · exact h
    · simp [h] at hy

/-- Definitional unfolding of `FuzzyMap.crisp`. -/
lemma crisp_def (φ : X → Y) (x : X) (y : Y) :
    crisp φ x y = by classical exact if y = φ x then 1 else 0 := rfl

/-- Pointwise evaluation of `FuzzyMap.crisp` when `y = φ x`. -/
@[simp, grind =] lemma crisp_apply_self (φ : X → Y) (x : X) : crisp φ x (φ x) = 1 := by
  classical simp [crisp_def]

/-- Pointwise evaluation of `FuzzyMap.crisp` when `y ≠ φ x`. -/
lemma crisp_apply_of_ne (φ : X → Y) {x : X} {y : Y} (h : y ≠ φ x) : crisp φ x y = 0 := by
  classical simp [crisp_def, h]

/-- The fuzzy image of `x` under `FuzzyMap.crisp φ` is `φ x`. -/
@[simp, grind =] lemma image_crisp (φ : X → Y) (x : X) : (crisp φ).image x = φ x :=
  (eq_image_of_apply_eq_one (crisp_apply_self φ x)).symm

/-- The crisp identity fuzzy map on `X`. -/
@[expose] noncomputable def id (X : Type*) : FuzzyMap X X := crisp _root_.id

/-- Definitional unfolding of `FuzzyMap.id`. -/
lemma id_def (X : Type*) : id X = crisp _root_.id := rfl

/-- Characterization of `FuzzyMap.id X x y = 1`. -/
lemma id_apply_eq_one_iff (x y : X) : id X x y = 1 ↔ y = x := by
  classical simp [id_def, crisp_def]

/-- The fuzzy image of `x` under `FuzzyMap.id X` is `x`. -/
@[simp, grind =] lemma image_id (x : X) : (id X).image x = x := by
  simp [id_def]

/-- Composition `f ∘ g` of fuzzy maps `f : FuzzyMap Y Z` and `g : FuzzyMap X Y`. -/
@[expose] noncomputable def comp (f : FuzzyMap Y Z) (g : FuzzyMap X Y) : FuzzyMap X Z where
  memRel := compRel f g
  existsUnique_one x := by
    refine ⟨f.image (g.image x), ?_, ?_⟩
    · change compRel f g x (f.image (g.image x)) = 1
      rw [compRel_apply_of_isFuzzyMap g.isFuzzyMap (g.apply_image x)]
      exact f.apply_image _
    · intro z hz
      change compRel f g x z = 1 at hz
      rw [compRel_apply_of_isFuzzyMap g.isFuzzyMap (g.apply_image x)] at hz
      exact eq_image_of_apply_eq_one hz

/-- Definitional unfolding of `FuzzyMap.comp`. -/
lemma comp_def (f : FuzzyMap Y Z) (g : FuzzyMap X Y) :
    (f.comp g : X → Z → unitInterval) = compRel f g := rfl

/-- Evaluation formula for `FuzzyMap.comp`: `(f.comp g) x z = f (g.image x) z`. -/
@[simp, grind =] lemma comp_apply (f : FuzzyMap Y Z) (g : FuzzyMap X Y) (x : X) (z : Z) :
    f.comp g x z = f (g.image x) z :=
  compRel_apply_of_isFuzzyMap g.isFuzzyMap (g.apply_image x) z

/-- Fuzzy image under composition: `(f.comp g).image x = f.image (g.image x)`. -/
@[simp, grind =] lemma image_comp (f : FuzzyMap Y Z) (g : FuzzyMap X Y) (x : X) :
    (f.comp g).image x = f.image (g.image x) :=
  (eq_image_of_apply_eq_one (by simp)).symm

/-- Associativity of fuzzy map composition: `(f ∘ g) ∘ h = f ∘ (g ∘ h)` pointwise. -/
theorem comp_assoc (f : FuzzyMap Y Z) (g : FuzzyMap X Y) (h : FuzzyMap W X) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  ext w z
  simp [comp_apply, image_comp]

end Core

section Equivalence

variable {W X Y Z : Type*}

/-- Two fuzzy maps `f, g : FuzzyMap X Y` are image-equivalent (`f ≡ g`) iff they assign the same
fuzzy image to every `x : X`. -/
@[expose] def Equiv (f g : FuzzyMap X Y) : Prop :=
  ∀ x : X, f.image x = g.image x

/-- Definitional unfolding of `FuzzyMap.Equiv`. -/
lemma equiv_def {f g : FuzzyMap X Y} : f.Equiv g ↔ ∀ x : X, f.image x = g.image x := Iff.rfl

/-- Characterization of `FuzzyMap.Equiv` via `1`-level membership. -/
theorem equiv_iff_apply_eq_one {f g : FuzzyMap X Y} :
    f.Equiv g ↔ ∀ x : X, ∀ y : Y, f x y = 1 ↔ g x y = 1 := by
  refine ⟨fun h x y ↦ ?_, fun h x ↦ ?_⟩
  · simp only [apply_eq_one_iff, h x]
  · exact (eq_image_of_apply_eq_one ((h x (g.image x)).mpr (g.apply_image x))).symm

/-- Reflexivity of `FuzzyMap.Equiv`. -/
@[refl] lemma equiv_refl (f : FuzzyMap X Y) : f.Equiv f := fun _ ↦ rfl

/-- Symmetry of `FuzzyMap.Equiv`. -/
@[symm] lemma equiv_symm {f g : FuzzyMap X Y} (h : f.Equiv g) : g.Equiv f := fun x ↦ (h x).symm

/-- Transitivity of `FuzzyMap.Equiv`. -/
@[trans] lemma equiv_trans {f g h : FuzzyMap X Y} (h₁ : f.Equiv g) (h₂ : g.Equiv h) :
    f.Equiv h := fun x ↦ (h₁ x).trans (h₂ x)

/-- Canonical `Setoid` on `FuzzyMap X Y` induced by `FuzzyMap.Equiv`. -/
@[expose] def setoid (X Y : Type*) : Setoid (FuzzyMap X Y) where
  r := Equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

/-- Composition respects `FuzzyMap.Equiv` in both arguments. -/
theorem comp_congr {f₁ f₂ : FuzzyMap Y Z} {g₁ g₂ : FuzzyMap X Y}
    (hf : f₁.Equiv f₂) (hg : g₁.Equiv g₂) : (f₁.comp g₁).Equiv (f₂.comp g₂) := by
  intro x
  simp [image_comp, hg x, hf (g₂.image x)]

/-- Right identity modulo `FuzzyMap.Equiv`: `(f.comp idMap).Equiv f` for any fuzzy map `idMap`
whose fuzzy image map is the identity. -/
theorem comp_id_equiv_of_forall {f idMap : FuzzyMap X X}
    (hId : ∀ x y : X, idMap x y = 1 ↔ x = y) : (f.comp idMap).Equiv f := by
  intro x
  have hIx : idMap.image x = x := (eq_image_of_apply_eq_one ((hId x x).mpr rfl)).symm
  simp [image_comp, hIx]

/-- Left identity modulo `FuzzyMap.Equiv`: `(idMap.comp f).Equiv f` for any fuzzy map `idMap`
whose fuzzy image map is the identity. -/
theorem id_comp_equiv_of_forall {f idMap : FuzzyMap X X}
    (hId : ∀ x y : X, idMap x y = 1 ↔ x = y) : (idMap.comp f).Equiv f := by
  intro x
  have hIf : idMap.image (f.image x) = f.image x :=
    (eq_image_of_apply_eq_one ((hId (f.image x) (f.image x)).mpr rfl)).symm
  simp [image_comp, hIf]

/-- Right identity modulo `FuzzyMap.Equiv` for `FuzzyMap.id`. -/
theorem comp_id_equiv (f : FuzzyMap X Y) : (f.comp (id X)).Equiv f := by
  intro x; simp

/-- Left identity modulo `FuzzyMap.Equiv` for `FuzzyMap.id`. -/
theorem id_comp_equiv (f : FuzzyMap X Y) : ((id Y).comp f).Equiv f := by
  intro x; simp

/-- Associativity of composition modulo `FuzzyMap.Equiv`. -/
theorem comp_assoc_equiv (f : FuzzyMap Y Z) (g : FuzzyMap X Y) (h : FuzzyMap W X) :
    ((f.comp g).comp h).Equiv (f.comp (g.comp h)) := by
  rw [comp_assoc]

end Equivalence

section BijectionAndInverse

variable {X Y : Type*}

/-- A fuzzy map `f : FuzzyMap X Y` is one-one (`IsInjective`) if `f x₁ y = 1` and `f x₂ y = 1`
imply `x₁ = x₂`. -/
@[expose] def IsInjective (f : FuzzyMap X Y) : Prop :=
  ∀ ⦃x₁ x₂ : X⦄ ⦃y : Y⦄, f x₁ y = 1 → f x₂ y = 1 → x₁ = x₂

/-- Definitional unfolding of `FuzzyMap.IsInjective`. -/
lemma isInjective_iff {f : FuzzyMap X Y} :
    f.IsInjective ↔ ∀ ⦃x₁ x₂ : X⦄ ⦃y : Y⦄, f x₁ y = 1 → f x₂ y = 1 → x₁ = x₂ := Iff.rfl

/-- `f.IsInjective` holds iff its crisp image function `f.image : X → Y` is injective. -/
@[simp, grind =] theorem isInjective_iff_injective_image {f : FuzzyMap X Y} :
    f.IsInjective ↔ Function.Injective f.image := by
  refine ⟨fun h x₁ x₂ himg ↦ h (f.apply_image x₁) (himg ▸ f.apply_image x₂),
    fun h x₁ x₂ y h₁ h₂ ↦ h ((eq_image_of_apply_eq_one h₁).symm.trans
      (eq_image_of_apply_eq_one h₂))⟩

/-- A fuzzy map `f : FuzzyMap X Y` is onto (`IsSurjective`) if every `y : Y` is the fuzzy image of
some `x : X`. -/
@[expose] def IsSurjective (f : FuzzyMap X Y) : Prop :=
  ∀ y : Y, ∃ x : X, f x y = 1

/-- Definitional unfolding of `FuzzyMap.IsSurjective`. -/
lemma isSurjective_iff {f : FuzzyMap X Y} :
    f.IsSurjective ↔ ∀ y : Y, ∃ x : X, f x y = 1 := Iff.rfl

/-- `f.IsSurjective` holds iff its crisp image function `f.image : X → Y` is surjective. -/
@[simp, grind =] theorem isSurjective_iff_surjective_image {f : FuzzyMap X Y} :
    f.IsSurjective ↔ Function.Surjective f.image := by
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h y
    exact ⟨x, (eq_image_of_apply_eq_one hx).symm⟩
  · obtain ⟨x, rfl⟩ := h y
    exact ⟨x, f.apply_image x⟩

/-- A fuzzy map `f : FuzzyMap X Y` is bijective (`IsBijective`) iff it is both one-one and onto. -/
@[expose] def IsBijective (f : FuzzyMap X Y) : Prop :=
  f.IsInjective ∧ f.IsSurjective

/-- Definitional unfolding of `FuzzyMap.IsBijective`. -/
lemma isBijective_iff {f : FuzzyMap X Y} :
    f.IsBijective ↔ f.IsInjective ∧ f.IsSurjective := Iff.rfl

/-- `f.IsBijective` holds iff `f.image : X → Y` is bijective. -/
@[simp, grind =] theorem isBijective_iff_bijective_image {f : FuzzyMap X Y} :
    f.IsBijective ↔ Function.Bijective f.image := by
  rw [isBijective_iff, Function.Bijective, isInjective_iff_injective_image,
    isSurjective_iff_surjective_image]

/-- Composition of bijective fuzzy maps is bijective. -/
theorem IsBijective.comp {Z : Type*} {f : FuzzyMap Y Z} {g : FuzzyMap X Y}
    (hf : f.IsBijective) (hg : g.IsBijective) : (f.comp g).IsBijective := by
  rw [isBijective_iff_bijective_image] at hf hg ⊢
  have himg : (f.comp g).image = f.image ∘ g.image := funext fun x ↦ image_comp f g x
  rw [himg]
  exact hf.comp hg

/-- The reversed fuzzy relation `invRel f y x = f x y` used to define the inverse of a bijective
fuzzy map. -/
@[expose] def invRel (f : X → Y → unitInterval) (y : Y) (x : X) : unitInterval :=
  f x y

/-- Definitional unfolding of `FuzzyMap.invRel`. -/
lemma invRel_def (f : X → Y → unitInterval) : invRel f = fun y x ↦ f x y := rfl

/-- Pointwise evaluation of `FuzzyMap.invRel`. -/
@[simp, grind =] lemma invRel_apply (f : X → Y → unitInterval) (y : Y) (x : X) :
    invRel f y x = f x y := rfl

/-- The inverse fuzzy map `f⁻¹ : FuzzyMap Y X` of a bijective fuzzy map `f : FuzzyMap X Y`,
defined by `f⁻¹ y x = f x y`. -/
@[expose] def inv (f : FuzzyMap X Y) (hf : f.IsBijective) : FuzzyMap Y X where
  memRel := invRel f
  existsUnique_one y := by
    obtain ⟨x, hx⟩ := hf.2 y
    refine ⟨x, hx, fun x' hx' ↦ hf.1 hx' hx⟩

/-- Pointwise evaluation of `FuzzyMap.inv`. -/
@[simp, grind =] lemma inv_apply (f : FuzzyMap X Y) (hf : f.IsBijective) (y : Y) (x : X) :
    f.inv hf y x = f x y := rfl

/-- The inverse fuzzy map `f.inv hf` is bijective. -/
theorem inv_isBijective (f : FuzzyMap X Y) (hf : f.IsBijective) :
    (f.inv hf).IsBijective := by
  refine ⟨fun y₁ y₂ x h₁ h₂ ↦ ?_, fun x ↦ ⟨f.image x, f.apply_image x⟩⟩
  rw [inv_apply] at h₁ h₂
  exact (eq_image_of_apply_eq_one h₁).trans (eq_image_of_apply_eq_one h₂).symm

/-- Cancellation of `f.image` on the left by `(f.inv hf).image`. -/
@[simp, grind =] lemma image_inv_image (f : FuzzyMap X Y) (hf : f.IsBijective) (x : X) :
    (f.inv hf).image (f.image x) = x :=
  (eq_image_of_apply_eq_one (by rw [inv_apply, apply_image])).symm

/-- Cancellation of `(f.inv hf).image` on the left by `f.image`. -/
@[simp, grind =] lemma image_image_inv (f : FuzzyMap X Y) (hf : f.IsBijective) (y : Y) :
    f.image ((f.inv hf).image y) = y :=
  (eq_image_of_apply_eq_one (by rw [← inv_apply f hf y ((f.inv hf).image y), apply_image])).symm

/-- Left inverse modulo `FuzzyMap.Equiv`: `((f.inv hf).comp f).Equiv idMap` whenever
`idMap(x, y) = 1 ↔ x = y`. -/
theorem inv_comp_equiv (f : FuzzyMap X Y) (hf : f.IsBijective) (idMap : FuzzyMap X X)
    (hId : ∀ x₁ x₂ : X, idMap x₁ x₂ = 1 ↔ x₁ = x₂) : ((f.inv hf).comp f).Equiv idMap := by
  intro x
  have hIx : idMap.image x = x := (eq_image_of_apply_eq_one ((hId x x).mpr rfl)).symm
  simp [image_comp, hIx]

/-- Right inverse modulo `FuzzyMap.Equiv`: `(f.comp (f.inv hf)).Equiv idMap` whenever
`idMap(y₁, y₂) = 1 ↔ y₁ = y₂`. -/
theorem comp_inv_equiv (f : FuzzyMap X Y) (hf : f.IsBijective) (idMap : FuzzyMap Y Y)
    (hId : ∀ y₁ y₂ : Y, idMap y₁ y₂ = 1 ↔ y₁ = y₂) : (f.comp (f.inv hf)).Equiv idMap := by
  intro y
  have hIy : idMap.image y = y := (eq_image_of_apply_eq_one ((hId y y).mpr rfl)).symm
  simp [image_comp, hIy]

end BijectionAndInverse

section Witnesses

private noncomputable def halfConst : unitInterval :=
  ⟨1 / 2, by norm_num, by norm_num⟩

private lemma halfConst_ne_zero : halfConst ≠ 0 := by
  intro h
  have hval : (1 / 2 : ℝ) = 0 := congrArg Subtype.val h
  norm_num at hval

private lemma halfConst_ne_one : halfConst ≠ 1 := by
  intro h
  have hval : (1 / 2 : ℝ) = 1 := congrArg Subtype.val h
  norm_num at hval

private noncomputable def halfConstOffDiag (b₁ b₂ : Bool) : unitInterval :=
  if b₁ = b₂ then 1 else halfConst

private lemma isFuzzyMap_halfConstOffDiag : IsFuzzyMap halfConstOffDiag := fun b ↦
  ⟨b, by simp [halfConstOffDiag], fun y hy ↦ by
    by_cases h : b = y
    · exact h.symm
    · simp only [halfConstOffDiag, h, ↓reduceIte] at hy
      exact False.elim (halfConst_ne_one hy)⟩

/-- Positive non-crisp witness: `halfConstOffDiag` defines a bijective fuzzy map on `Bool`
taking the non-crisp value `1 / 2` off the diagonal. -/
theorem exists_noncrisp_bijective_fuzzyMap :
    ∃ f : FuzzyMap Bool Bool, f.IsBijective ∧ f false true ≠ 0 ∧ f false true ≠ 1 := by
  let f : FuzzyMap Bool Bool := ofIsFuzzyMap halfConstOffDiag isFuzzyMap_halfConstOffDiag
  refine ⟨f, ⟨?_, fun y ↦ ⟨y, by simp [f, halfConstOffDiag]⟩⟩, ?_, ?_⟩
  · intro x₁ x₂ y h₁ h₂
    have h1 : y = x₁ := by
      by_contra hne
      have hne' : x₁ ≠ y := fun h ↦ hne h.symm
      change halfConstOffDiag x₁ y = 1 at h₁
      simp only [halfConstOffDiag, hne', ↓reduceIte] at h₁
      exact halfConst_ne_one h₁
    have h2 : y = x₂ := by
      by_contra hne
      have hne' : x₂ ≠ y := fun h ↦ hne h.symm
      change halfConstOffDiag x₂ y = 1 at h₂
      simp only [halfConstOffDiag, hne', ↓reduceIte] at h₂
      exact halfConst_ne_one h₂
    exact h1.symm.trans h2
  · simpa [f, halfConstOffDiag] using halfConst_ne_zero
  · simpa [f, halfConstOffDiag] using halfConst_ne_one

/-- Sharpness witness showing that left composition with `FuzzyMap.id` holds modulo
`FuzzyMap.Equiv` (`id_comp_equiv`), whereas pointwise function equality `(id Bool).comp f = f`
fails for non-crisp fuzzy maps. -/
private theorem not_id_comp_eq_self_witness :
    ∃ f : FuzzyMap Bool Bool, ((id Bool).comp f).Equiv f ∧ (id Bool).comp f ≠ f := by
  let f : FuzzyMap Bool Bool := ofIsFuzzyMap halfConstOffDiag isFuzzyMap_halfConstOffDiag
  refine ⟨f, id_comp_equiv f, fun heq ↦ ?_⟩
  have hval := congrArg (fun g : FuzzyMap Bool Bool ↦ g false true) heq
  have himg : f.image false = false :=
    (eq_image_of_apply_eq_one (by simp [f, halfConstOffDiag])).symm
  have hzero : (id Bool).comp f false true = 0 := by
    rw [comp_apply, himg, id_def]
    exact crisp_apply_of_ne _root_.id (by decide)
  rw [hzero] at hval
  exact halfConst_ne_zero (by simpa [f, halfConstOffDiag] using hval.symm)

end Witnesses

end FuzzyMap

end PaperLib
