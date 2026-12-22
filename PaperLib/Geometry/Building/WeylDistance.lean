module

public import PaperLib.Combinatorics.CoxeterPoset.WeakOrder
public import TauCeti.GroupTheory.Coxeter.DemazureProduct

/-!
# Weyl-Distance Buildings, Galleries, Parabolic Residues, and Thin-Thick Classification

Let `cs : CoxeterSystem M W` be a Coxeter system on a group `W` with simple reflections indexed by
`B`. A chamber set `C` equipped with a `W`-valued Weyl-distance function `δ : C → C → W` is a
building of type `(W, S)` when `δ` satisfies identity separation `(WD1)`, the rank-one right step
dichotomy tracking right descents `(WD2)`, and right panel extension `(WD3)`. Building on
`TauCeti.GroupTheory.Coxeter.DemazureProduct` (`CoxeterSystem.demazureProd`) and
`PaperLib.Combinatorics.CoxeterPoset.WeakOrder` (`CoxeterSystem.parabolicSystem`), this module
develops the metric, gallery, residue, and thinness theory of Weyl-distance buildings without
finiteness assumptions on `B`, `W`, or `C`.

## Main declarations

* `CoxeterSystem.IsWeylBuilding`, `CoxeterSystem.SimpleAdj`, `CoxeterSystem.PanelEquiv`,
  `CoxeterSystem.panel`, `CoxeterSystem.IsFirmBuilding`, `CoxeterSystem.IsThinBuilding`,
  `CoxeterSystem.IsThickBuilding`, `CoxeterSystem.chamberDist`, `CoxeterSystem.IsGalleryChain`,
  `CoxeterSystem.IsStrictGalleryChain`, `CoxeterSystem.ResidueEquiv`,
  `CoxeterSystem.buildingResidue`: Weyl-distance buildings, panels, `Set.encard` thickness,
  typed galleries, and parabolic `J`-residues.
* `CoxeterSystem.dist_symm`, `CoxeterSystem.dist_step_left`,
  `CoxeterSystem.dist_step_left_of_not_isLeftDescent`, `CoxeterSystem.exists_step_left`,
  `CoxeterSystem.isFirmBuilding`, `CoxeterSystem.residueDist`,
  `CoxeterSystem.isWeylBuilding_residueDist`: inversion symmetry, left-step laws, unconditional
  firmness, and restricted `cs.parabolicSystem J` residue buildings.
* `CoxeterSystem.bruhatLE_demazureProd_of_isGalleryChain`,
  `CoxeterSystem.existsUnique_galleryChain_of_isReduced`,
  `CoxeterSystem.existsUnique_strictGalleryChain_of_isReduced`, `CoxeterSystem.thinDist`,
  `CoxeterSystem.IsThinBuilding.equivGroup`, `CoxeterSystem.rankOneThickDist`: 0-Hecke Bruhat
  bound, unique minimal galleries, thin Coxeter classification, and `[Nontrivial]` witnesses.
-/

public section

namespace CoxeterSystem

/-! ### 1. Weyl-distance buildings, panels, thickness, galleries, and parabolic residues -/

/-- `(C, δ)` is a **Weyl-distance building** of Coxeter type `cs` when `(WD1)` `δ x y = 1 ↔ x = y`,
`(WD2)` right-stepping by `sᵢ` lands in `{δ x y * sᵢ, δ x y}` with equality `δ x y * sᵢ` whenever
`i` is not a right descent of `δ x y`, and `(WD3)` right `sᵢ`-extensions always exist. -/
class IsWeylBuilding {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {C : Type*} (δ : C → C → W) : Prop where
  /-- `(WD1)` Identity Weyl distance characterizes equal chambers. -/
  dist_eq_one_iff (x y : C) : δ x y = 1 ↔ x = y
  /-- `(WD2)` First clause: right-stepping by `sᵢ` lands in `{δ x y * sᵢ, δ x y}`. -/
  dist_step_right {x y z : C} {i : B} :
    δ y z = cs.simple i → δ x z = δ x y * cs.simple i ∨ δ x z = δ x y
  /-- `(WD2)` Second clause: if `i` is not a right descent of `δ x y`, an `i`-adjacent right step
  multiplies `δ x y` by `sᵢ`. -/
  dist_step_right_of_not_isRightDescent {x y z : C} {i : B} :
    ¬ cs.IsRightDescent (δ x y) i → δ y z = cs.simple i → δ x z = δ x y * cs.simple i
  /-- `(WD3)` Panel extension: every `x, y : C` and `i : B` admits `z : C` with `δ y z = sᵢ` and
  `δ x z = δ x y * sᵢ`. -/
  exists_step_right (x y : C) (i : B) :
    ∃ z : C, δ y z = cs.simple i ∧ δ x z = δ x y * cs.simple i

section Definitions

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {C : Type*}

/-- Logical characterization of `CoxeterSystem.IsWeylBuilding` unpacking `(WD1)`–`(WD3)`. -/
theorem isWeylBuilding_iff {δ : C → C → W} :
    cs.IsWeylBuilding δ ↔
      (∀ x y : C, δ x y = 1 ↔ x = y) ∧
      (∀ {x y z : C} {i : B},
        δ y z = cs.simple i → δ x z = δ x y * cs.simple i ∨ δ x z = δ x y) ∧
      (∀ {x y z : C} {i : B},
        ¬ cs.IsRightDescent (δ x y) i → δ y z = cs.simple i → δ x z = δ x y * cs.simple i) ∧
      (∀ (x y : C) (i : B), ∃ z : C, δ y z = cs.simple i ∧ δ x z = δ x y * cs.simple i) :=
  ⟨fun h ↦ ⟨h.dist_eq_one_iff, h.dist_step_right, h.dist_step_right_of_not_isRightDescent,
      h.exists_step_right⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- In any Weyl-distance building, the Weyl distance from a chamber to itself is `1`. -/
theorem dist_self (δ : C → C → W) [cs.IsWeylBuilding δ] (x : C) : δ x x = 1 :=
  (IsWeylBuilding.dist_eq_one_iff (cs := cs) x x).mpr rfl

/-- Dot-notation form of `CoxeterSystem.dist_self` on an explicit `IsWeylBuilding` proof. -/
theorem IsWeylBuilding.dist_self {cs : CoxeterSystem M W} {δ : C → C → W}
    (hδ : cs.IsWeylBuilding δ) (x : C) : δ x x = 1 := (hδ.dist_eq_one_iff x x).mpr rfl

/-- Distinct chambers have non-identity Weyl distance. -/
theorem dist_ne_one_iff (δ : C → C → W) [cs.IsWeylBuilding δ] {x y : C} :
    δ x y ≠ 1 ↔ x ≠ y := (IsWeylBuilding.dist_eq_one_iff (cs := cs) x y).not

/-- Two chambers `x, y : C` are **strictly `i`-adjacent** (`x ∼ᵢ y`) when `δ x y = sᵢ`. -/
def SimpleAdj (δ : C → C → W) (i : B) (x y : C) : Prop := δ x y = cs.simple i

/-- Definitional unfolding of `cs.SimpleAdj δ i x y`. -/
theorem simpleAdj_def (δ : C → C → W) (i : B) (x y : C) :
    cs.SimpleAdj δ i x y = (δ x y = cs.simple i) := (rfl)

/-- Strict `i`-adjacency `cs.SimpleAdj δ i x y` holds iff `δ x y = cs.simple i`. -/
@[simp, grind =] theorem simpleAdj_iff {δ : C → C → W} {i : B} {x y : C} :
    cs.SimpleAdj δ i x y ↔ δ x y = cs.simple i := Iff.rfl

/-- Two chambers `x, y : C` are **panel `i`-equivalent** (`x ≈ᵢ y`) when `δ x y ∈ {1, sᵢ}`. -/
def PanelEquiv (δ : C → C → W) (i : B) (x y : C) : Prop := δ x y = 1 ∨ δ x y = cs.simple i

/-- Definitional unfolding of `cs.PanelEquiv δ i x y`. -/
theorem panelEquiv_def (δ : C → C → W) (i : B) (x y : C) :
    cs.PanelEquiv δ i x y = (δ x y = 1 ∨ δ x y = cs.simple i) := (rfl)

/-- Panel `i`-equivalence `cs.PanelEquiv δ i x y` holds iff `δ x y = 1` or `δ x y = cs.simple i`. -/
@[simp, grind =] theorem panelEquiv_iff {δ : C → C → W} {i : B} {x y : C} :
    cs.PanelEquiv δ i x y ↔ δ x y = 1 ∨ δ x y = cs.simple i := Iff.rfl

/-- Strictly `i`-adjacent chambers are panel `i`-equivalent. -/
theorem SimpleAdj.panelEquiv {cs : CoxeterSystem M W} {δ : C → C → W} {i : B} {x y : C}
    (h : cs.SimpleAdj δ i x y) : cs.PanelEquiv δ i x y := Or.inr h

/-- The **`i`-panel** containing `x : C`, consisting of all chambers panel `i`-equivalent to `x`. -/
def panel (δ : C → C → W) (i : B) (x : C) : Set C := {y : C | cs.PanelEquiv δ i x y}

/-- Definitional unfolding of `cs.panel δ i x`. -/
theorem panel_def (δ : C → C → W) (i : B) (x : C) :
    cs.panel δ i x = {y : C | cs.PanelEquiv δ i x y} := (rfl)

/-- Membership in the `i`-panel of `x` holds iff `δ x y = 1` or `δ x y = cs.simple i`. -/
@[simp, grind =] theorem mem_panel_iff {δ : C → C → W} {i : B} {x y : C} :
    y ∈ cs.panel δ i x ↔ δ x y = 1 ∨ δ x y = cs.simple i := Iff.rfl

/-- Every chamber `x` belongs to its own `i`-panel in a Weyl-distance building. -/
theorem self_mem_panel (δ : C → C → W) [cs.IsWeylBuilding δ] (i : B) (x : C) :
    x ∈ cs.panel δ i x := Or.inl (cs.dist_self δ x)

/-- `(C, δ)` is **firm** if every `i`-panel has `Set.encard` at least `2`. -/
def IsFirmBuilding (δ : C → C → W) : Prop := ∀ (i : B) (x : C), 2 ≤ (cs.panel δ i x).encard

/-- Definitional unfolding of `cs.IsFirmBuilding δ`. -/
theorem isFirmBuilding_def (δ : C → C → W) :
    cs.IsFirmBuilding δ = ∀ (i : B) (x : C), 2 ≤ (cs.panel δ i x).encard := (rfl)

/-- Firmness characterization: every `i`-panel has `Set.encard` at least `2`. -/
@[simp, grind =] theorem isFirmBuilding_iff {δ : C → C → W} :
    cs.IsFirmBuilding δ ↔ ∀ (i : B) (x : C), 2 ≤ (cs.panel δ i x).encard := Iff.rfl

/-- `(C, δ)` is **thin** if every `i`-panel has `Set.encard` equal to `2`. -/
def IsThinBuilding (δ : C → C → W) : Prop := ∀ (i : B) (x : C), (cs.panel δ i x).encard = 2

/-- Definitional unfolding of `cs.IsThinBuilding δ`. -/
theorem isThinBuilding_def (δ : C → C → W) :
    cs.IsThinBuilding δ = ∀ (i : B) (x : C), (cs.panel δ i x).encard = 2 := (rfl)

/-- Thinness characterization: every `i`-panel has `Set.encard` equal to `2`. -/
@[simp, grind =] theorem isThinBuilding_iff {δ : C → C → W} :
    cs.IsThinBuilding δ ↔ ∀ (i : B) (x : C), (cs.panel δ i x).encard = 2 := Iff.rfl

/-- `(C, δ)` is **thick** if every `i`-panel has `Set.encard` at least `3`. -/
def IsThickBuilding (δ : C → C → W) : Prop := ∀ (i : B) (x : C), 3 ≤ (cs.panel δ i x).encard

/-- Definitional unfolding of `cs.IsThickBuilding δ`. -/
theorem isThickBuilding_def (δ : C → C → W) :
    cs.IsThickBuilding δ = ∀ (i : B) (x : C), 3 ≤ (cs.panel δ i x).encard := (rfl)

/-- Thickness characterization: every `i`-panel has `Set.encard` at least `3`. -/
@[simp, grind =] theorem isThickBuilding_iff {δ : C → C → W} :
    cs.IsThickBuilding δ ↔ ∀ (i : B) (x : C), 3 ≤ (cs.panel δ i x).encard := Iff.rfl

/-- Every thin building is firm. -/
theorem IsThinBuilding.isFirmBuilding {cs : CoxeterSystem M W} {δ : C → C → W}
    (h : cs.IsThinBuilding δ) : cs.IsFirmBuilding δ := fun i x ↦ (h i x).ge

/-- Every thick building is firm. -/
theorem IsThickBuilding.isFirmBuilding {cs : CoxeterSystem M W} {δ : C → C → W}
    (h : cs.IsThickBuilding δ) : cs.IsFirmBuilding δ := fun i x ↦ le_trans (by norm_num) (h i x)

/-- On a nonempty chamber set over a nonempty index set, thinness and thickness exclude each
other. -/
theorem IsThinBuilding.not_isThickBuilding {cs : CoxeterSystem M W} {δ : C → C → W}
    [Nonempty B] [Nonempty C] (h : cs.IsThinBuilding δ) : ¬ cs.IsThickBuilding δ := by
  obtain ⟨i⟩ := ‹Nonempty B›; obtain ⟨x⟩ := ‹Nonempty C›
  exact fun hthick ↦ absurd ((hthick i x).trans_eq (h i x)) (by norm_num)

/-- The **numerical chamber distance** `d(x, y) = ℓ(δ(x, y))` induced by `δ`. -/
noncomputable def chamberDist (δ : C → C → W) (x y : C) : ℕ := cs.length (δ x y)

/-- Definitional unfolding of `cs.chamberDist δ x y`. -/
theorem chamberDist_def (δ : C → C → W) (x y : C) :
    cs.chamberDist δ x y = cs.length (δ x y) := (rfl)

/-- The numerical chamber distance from a chamber to itself is `0`. -/
@[simp, grind =] theorem chamberDist_self {δ : C → C → W} [cs.IsWeylBuilding δ] (x : C) :
    cs.chamberDist δ x x = 0 := by rw [chamberDist_def, cs.dist_self δ x, length_one]

/-- Numerical chamber distance vanishes iff the two chambers are equal. -/
@[simp, grind =] theorem chamberDist_eq_zero_iff {δ : C → C → W} [cs.IsWeylBuilding δ] {x y : C} :
    cs.chamberDist δ x y = 0 ↔ x = y := by
  rw [chamberDist_def, length_eq_zero_iff, IsWeylBuilding.dist_eq_one_iff (cs := cs)]

/-- `cs.IsGalleryChain δ ω x y γ` asserts that `γ : List C` is a gallery `[c₀, …, cᵣ]` of word type
`ω = [i₁, …, iᵣ]` from `x` to `y` with `cs.PanelEquiv δ iₖ cₖ₋₁ cₖ` at each step. -/
def IsGalleryChain (δ : C → C → W) : List B → C → C → List C → Prop
  | [], x, y, γ => γ = [x] ∧ x = y
  | i :: ω, x, y, γ =>
      ∃ z γ', γ = x :: γ' ∧ PanelEquiv cs δ i x z ∧ IsGalleryChain δ ω z y γ'

/-- `cs.IsStrictGalleryChain δ ω x y γ` asserts that `γ : List C` is a **strict** gallery
`[c₀, …, cᵣ]` of word type `ω = [i₁, …, iᵣ]` from `x` to `y` with `cs.SimpleAdj δ iₖ cₖ₋₁ cₖ`. -/
def IsStrictGalleryChain (δ : C → C → W) : List B → C → C → List C → Prop
  | [], x, y, γ => γ = [x] ∧ x = y
  | i :: ω, x, y, γ =>
      ∃ z γ', γ = x :: γ' ∧ SimpleAdj cs δ i x z ∧ IsStrictGalleryChain δ ω z y γ'

/-- Empty-word characterization of `cs.IsGalleryChain`. -/
@[simp, grind =] theorem isGalleryChain_nil (δ : C → C → W) (x y : C) (γ : List C) :
    cs.IsGalleryChain δ [] x y γ ↔ γ = [x] ∧ x = y := Iff.rfl

/-- Step-unfolding characterization of `cs.IsGalleryChain` on a nonempty word `i :: ω`. -/
@[simp, grind =] theorem isGalleryChain_cons (δ : C → C → W) (i : B) (ω : List B)
    (x y : C) (γ : List C) :
    cs.IsGalleryChain δ (i :: ω) x y γ ↔
      ∃ z γ', γ = x :: γ' ∧ cs.PanelEquiv δ i x z ∧ cs.IsGalleryChain δ ω z y γ' := Iff.rfl

/-- Empty-word characterization of `cs.IsStrictGalleryChain`. -/
@[simp, grind =] theorem isStrictGalleryChain_nil (δ : C → C → W) (x y : C) (γ : List C) :
    cs.IsStrictGalleryChain δ [] x y γ ↔ γ = [x] ∧ x = y := Iff.rfl

/-- Step-unfolding characterization of `cs.IsStrictGalleryChain` on a nonempty word `i :: ω`. -/
@[simp, grind =] theorem isStrictGalleryChain_cons (δ : C → C → W) (i : B) (ω : List B)
    (x y : C) (γ : List C) :
    cs.IsStrictGalleryChain δ (i :: ω) x y γ ↔
      ∃ z γ', γ = x :: γ' ∧ cs.SimpleAdj δ i x z ∧ cs.IsStrictGalleryChain δ ω z y γ' := Iff.rfl

/-- Every strict gallery chain of type `ω` is a gallery chain of type `ω`. -/
theorem IsStrictGalleryChain.isGalleryChain {cs : CoxeterSystem M W} {δ : C → C → W}
    {ω : List B} {x y : C} {γ : List C} (h : cs.IsStrictGalleryChain δ ω x y γ) :
    cs.IsGalleryChain δ ω x y γ := by
  induction ω generalizing x γ with
  | nil => exact h
  | cons i ω ih => rcases h with ⟨z, γ', rfl, hxz, hγ'⟩; exact ⟨z, γ', rfl, hxz.panelEquiv, ih hγ'⟩

/-- The chamber list `γ` of any gallery of type `ω` has length `ω.length + 1`. -/
theorem IsGalleryChain.length_eq {cs : CoxeterSystem M W} {δ : C → C → W}
    {ω : List B} {x y : C} {γ : List C} (h : cs.IsGalleryChain δ ω x y γ) :
    γ.length = ω.length + 1 := by
  induction ω generalizing x γ with
  | nil => rcases h with ⟨rfl, -⟩; simp
  | cons i ω ih => rcases h with ⟨_, _, rfl, -, hγ'⟩; simp [ih hγ']

/-- The chamber list `γ` of any strict gallery of type `ω` has length `ω.length + 1`. -/
theorem IsStrictGalleryChain.length_eq {cs : CoxeterSystem M W} {δ : C → C → W}
    {ω : List B} {x y : C} {γ : List C} (h : cs.IsStrictGalleryChain δ ω x y γ) :
    γ.length = ω.length + 1 := h.isGalleryChain.length_eq

/-- Concatenating `(ω₁, x, y, γ₁)` with `(ω₂, y, z, y :: tail₂)` yields a gallery of type
`ω₁ ++ ω₂`. -/
theorem IsGalleryChain.append {cs : CoxeterSystem M W} {δ : C → C → W}
    {ω₁ ω₂ : List B} {x y z : C} {γ₁ tail₂ : List C}
    (h₁ : cs.IsGalleryChain δ ω₁ x y γ₁) (h₂ : cs.IsGalleryChain δ ω₂ y z (y :: tail₂)) :
    cs.IsGalleryChain δ (ω₁ ++ ω₂) x z (γ₁ ++ tail₂) := by
  induction ω₁ generalizing x γ₁ with
  | nil => rcases h₁ with ⟨rfl, rfl⟩; exact h₂
  | cons i ω₁ ih =>
    rcases h₁ with ⟨u, γ₁', rfl, hxu, hγ₁'⟩; exact ⟨u, γ₁' ++ tail₂, rfl, hxu, ih hγ₁'⟩

/-- Concatenating strict galleries `(ω₁, x, y, γ₁)` and `(ω₂, y, z, y :: tail₂)` yields a strict
gallery of type `ω₁ ++ ω₂`. -/
theorem IsStrictGalleryChain.append {cs : CoxeterSystem M W} {δ : C → C → W}
    {ω₁ ω₂ : List B} {x y z : C} {γ₁ tail₂ : List C}
    (h₁ : cs.IsStrictGalleryChain δ ω₁ x y γ₁)
    (h₂ : cs.IsStrictGalleryChain δ ω₂ y z (y :: tail₂)) :
    cs.IsStrictGalleryChain δ (ω₁ ++ ω₂) x z (γ₁ ++ tail₂) := by
  induction ω₁ generalizing x γ₁ with
  | nil => rcases h₁ with ⟨rfl, rfl⟩; exact h₂
  | cons i ω₁ ih =>
    rcases h₁ with ⟨u, γ₁', rfl, hxu, hγ₁'⟩; exact ⟨u, γ₁' ++ tail₂, rfl, hxu, ih hγ₁'⟩

private lemma split_chain_rel {R : B → C → C → Prop}
    {P : List B → C → C → List C → Prop}
    (hnil : ∀ x y γ, P [] x y γ ↔ γ = [x] ∧ x = y)
    (hcons : ∀ i ω x y γ, P (i :: ω) x y γ ↔ ∃ z γ', γ = x :: γ' ∧ R i x z ∧ P ω z y γ')
    (hlen : ∀ {ω x y γ}, P ω x y γ → γ.length = ω.length + 1)
    {ω₁ ω₂ : List B} {x z : C} {γ : List C} (h : P (ω₁ ++ ω₂) x z γ) :
    ∃ y γ₁ tail₂, γ = γ₁ ++ tail₂ ∧ P ω₁ x y γ₁ ∧ P ω₂ y z (y :: tail₂) := by
  induction ω₁ generalizing x γ with
  | nil =>
    cases γ with
    | nil => exfalso; have hl := hlen h; simp at hl
    | cons c tail₂ =>
      have hcx : c = x := by
        cases ω₂ with
        | nil => exact (List.cons.inj ((hnil x z _).mp h).1).1
        | cons j ω₂' =>
          rcases (hcons j ω₂' x z _).mp h with ⟨_, _, hc, -, -⟩; exact (List.cons.inj hc).1
      subst hcx; exact ⟨c, [c], tail₂, rfl, (hnil c c [c]).mpr ⟨rfl, rfl⟩, h⟩
  | cons i ω₁ ih =>
    rcases (hcons i (ω₁ ++ ω₂) x z γ).mp h with ⟨u, γ', rfl, hxu, hγ'⟩
    obtain ⟨y, γ₁, tail₂, rfl, h₁, h₂⟩ := ih hγ'
    exact ⟨y, x :: γ₁, tail₂, rfl, (hcons i ω₁ x y (x :: γ₁)).mpr ⟨u, γ₁, rfl, hxu, h₁⟩, h₂⟩

/-- Right-splitting a gallery along `ω₁ ++ ω₂`. -/
theorem isGalleryChain_append_iff {δ : C → C → W} {ω₁ ω₂ : List B} {x z : C} {γ : List C} :
    cs.IsGalleryChain δ (ω₁ ++ ω₂) x z γ ↔
      ∃ y γ₁ tail₂, γ = γ₁ ++ tail₂ ∧ cs.IsGalleryChain δ ω₁ x y γ₁ ∧
        cs.IsGalleryChain δ ω₂ y z (y :: tail₂) :=
  ⟨split_chain_rel (cs.isGalleryChain_nil δ) (cs.isGalleryChain_cons δ) fun h ↦ h.length_eq,
   fun ⟨_, _, _, hγ, h₁, h₂⟩ ↦ hγ ▸ h₁.append h₂⟩

/-- Right-splitting a strict gallery along `ω₁ ++ ω₂`. -/
theorem isStrictGalleryChain_append_iff {δ : C → C → W} {ω₁ ω₂ : List B} {x z : C} {γ : List C} :
    cs.IsStrictGalleryChain δ (ω₁ ++ ω₂) x z γ ↔
      ∃ y γ₁ tail₂, γ = γ₁ ++ tail₂ ∧ cs.IsStrictGalleryChain δ ω₁ x y γ₁ ∧
        cs.IsStrictGalleryChain δ ω₂ y z (y :: tail₂) :=
  ⟨split_chain_rel (cs.isStrictGalleryChain_nil δ) (cs.isStrictGalleryChain_cons δ)
      fun h ↦ h.length_eq,
   fun ⟨_, _, _, hγ, h₁, h₂⟩ ↦ hγ ▸ h₁.append h₂⟩

/-- Two chambers `x, y : C` are **`J`-residue equivalent** (`x ≡_J y`) when
`δ x y ∈ cs.parabolic J`. -/
def ResidueEquiv (δ : C → C → W) (J : Set B) (x y : C) : Prop := δ x y ∈ cs.parabolic J

/-- Definitional unfolding of `cs.ResidueEquiv δ J x y`. -/
theorem residueEquiv_def (δ : C → C → W) (J : Set B) (x y : C) :
    cs.ResidueEquiv δ J x y = (δ x y ∈ cs.parabolic J) := (rfl)

/-- `J`-residue equivalence `cs.ResidueEquiv δ J x y` holds iff `δ x y ∈ cs.parabolic J`. -/
@[simp, grind =] theorem residueEquiv_iff {δ : C → C → W} {J : Set B} {x y : C} :
    cs.ResidueEquiv δ J x y ↔ δ x y ∈ cs.parabolic J := Iff.rfl

/-- The **parabolic `J`-residue** of `x : C`, `{y : C | δ x y ∈ cs.parabolic J}`. -/
def buildingResidue (δ : C → C → W) (J : Set B) (x : C) : Set C :=
  {y : C | cs.ResidueEquiv δ J x y}

/-- Definitional unfolding of `cs.buildingResidue δ J x`. -/
theorem buildingResidue_def (δ : C → C → W) (J : Set B) (x : C) :
    cs.buildingResidue δ J x = {y : C | cs.ResidueEquiv δ J x y} := (rfl)

/-- Membership in the `J`-residue of `x` holds iff `δ x y ∈ cs.parabolic J`. -/
@[simp, grind =] theorem mem_buildingResidue_iff {δ : C → C → W} {J : Set B} {x y : C} :
    y ∈ cs.buildingResidue δ J x ↔ δ x y ∈ cs.parabolic J := Iff.rfl

/-- Every chamber `x` belongs to its own `J`-residue in a Weyl-distance building. -/
theorem self_mem_buildingResidue (δ : C → C → W) [cs.IsWeylBuilding δ] (J : Set B) (x : C) :
    x ∈ cs.buildingResidue δ J x := by
  rw [mem_buildingResidue_iff, cs.dist_self δ x]; exact one_mem _

end Definitions

/-! ### 2. Inversion symmetry, left-step laws, panels, firmness, and restricted residues -/

section SymmetryPanelsResidues

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {C : Type*}

/-- Strict `i`-adjacency is irreflexive: `δ x x = 1 ≠ sᵢ`. -/
theorem not_simpleAdj_self (δ : C → C → W) [cs.IsWeylBuilding δ] (i : B) (x : C) :
    ¬ cs.SimpleAdj δ i x x := by
  rw [simpleAdj_iff, cs.dist_self δ x]; exact (cs.simple_ne_one i).symm

/-- Strict `i`-adjacency is symmetric, proved directly from `(WD1)` and `(WD2)`. -/
theorem simpleAdj_symm {δ : C → C → W} [cs.IsWeylBuilding δ] {i : B} {x y : C}
    (h : δ x y = cs.simple i) : δ y x = cs.simple i := by
  rcases IsWeylBuilding.dist_step_right (cs := cs) (x := y) h with hmul | heq
  · rw [cs.dist_self δ y] at hmul
    exact (mul_eq_one_iff_eq_inv.mp hmul.symm).trans (cs.inv_simple i)
  · rw [cs.dist_self δ y] at heq
    have hyx : y = x := (IsWeylBuilding.dist_eq_one_iff (cs := cs) y x).mp heq.symm
    subst hyx; rw [cs.dist_self δ y] at h; exact False.elim (cs.simple_ne_one i h.symm)

/-- Dot-notation symmetry of strict `i`-adjacency in a Weyl-distance building. -/
theorem SimpleAdj.symm {cs : CoxeterSystem M W} {δ : C → C → W} [cs.IsWeylBuilding δ]
    {i : B} {x y : C} (h : cs.SimpleAdj δ i x y) : cs.SimpleAdj δ i y x := cs.simpleAdj_symm h

/-- Reversing a gallery `(ω, x, y, γ)` produces a gallery `(ω.reverse, y, x, γ.reverse)`. -/
theorem IsGalleryChain.reverse {cs : CoxeterSystem M W} {δ : C → C → W} [cs.IsWeylBuilding δ]
    {ω : List B} {x y : C} {γ : List C} (h : cs.IsGalleryChain δ ω x y γ) :
    cs.IsGalleryChain δ ω.reverse y x γ.reverse := by
  induction ω generalizing x γ with
  | nil => rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | cons i ω ih =>
    rcases h with ⟨z, γ', rfl, hxz, hγ'⟩
    have hzx : cs.PanelEquiv δ i z x :=
      hxz.elim (fun h1 ↦ ((IsWeylBuilding.dist_eq_one_iff (cs := cs) x z).mp h1) ▸
        Or.inl (cs.dist_self δ x)) fun hs ↦ Or.inr (cs.simpleAdj_symm hs)
    have hstep : cs.IsGalleryChain δ [i] z x [z, x] := ⟨x, [x], rfl, hzx, rfl, rfl⟩
    simpa only [List.reverse_cons] using (ih hγ').append hstep

/-- Reversing a strict gallery `(ω, x, y, γ)` produces a strict gallery
`(ω.reverse, y, x, γ.reverse)`. -/
theorem IsStrictGalleryChain.reverse {cs : CoxeterSystem M W} {δ : C → C → W}
    [cs.IsWeylBuilding δ] {ω : List B} {x y : C} {γ : List C}
    (h : cs.IsStrictGalleryChain δ ω x y γ) :
    cs.IsStrictGalleryChain δ ω.reverse y x γ.reverse := by
  induction ω generalizing x γ with
  | nil => rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | cons i ω ih =>
    rcases h with ⟨z, γ', rfl, hxz, hγ'⟩
    have hstep : cs.IsStrictGalleryChain δ [i] z x [z, x] :=
      ⟨x, [x], rfl, cs.simpleAdj_symm hxz, rfl, rfl⟩
    simpa only [List.reverse_cons] using (ih hγ').append hstep

/-- Along any strict gallery of reduced word type `ω` from `x` to `y`, `δ x y = cs.wordProd ω`. -/
theorem dist_eq_wordProd_of_isStrictGalleryChain_of_isReduced {δ : C → C → W}
    [cs.IsWeylBuilding δ] {ω : List B} {x y : C} {γ : List C}
    (hω : cs.IsReduced ω) (hγ : cs.IsStrictGalleryChain δ ω x y γ) :
    δ x y = cs.wordProd ω := by
  induction ω using List.reverseRecOn generalizing y γ with
  | nil => rcases hγ with ⟨-, rfl⟩; simp [cs.dist_self δ x]
  | append_singleton ω i ih =>
    obtain ⟨z, γ₁, tail₂, rfl, h₁, h₂⟩ := cs.isStrictGalleryChain_append_iff.mp hγ
    rcases h₂ with ⟨u, γ₂', -, hzu, rfl, rfl⟩
    have hω' : cs.IsReduced ω := by simpa [List.length_append] using hω.take ω.length
    have hxz : δ x z = cs.wordProd ω := ih hω' h₁
    have hnd : ¬ cs.IsRightDescent (δ x z) i := by
      rw [hxz, cs.not_isRightDescent_iff, ← cs.wordProd_concat, List.concat_eq_append,
        hω.eq, hω'.eq, List.length_append, List.length_singleton]
    rw [IsWeylBuilding.dist_step_right_of_not_isRightDescent (cs := cs) hnd hzu,
      hxz, cs.wordProd_append, cs.wordProd_singleton]

/-- Along any strict gallery of reduced word type `ω` from `x` to `y`,
`cs.chamberDist δ x y = ω.length`. -/
theorem chamberDist_eq_length_of_isStrictGalleryChain_of_isReduced {δ : C → C → W}
    [cs.IsWeylBuilding δ] {ω : List B} {x y : C} {γ : List C}
    (hω : cs.IsReduced ω) (hγ : cs.IsStrictGalleryChain δ ω x y γ) :
    cs.chamberDist δ x y = ω.length := by
  rw [chamberDist_def, cs.dist_eq_wordProd_of_isStrictGalleryChain_of_isReduced hω hγ, hω.eq]

/-- For any `x, y : C` and any reduced word `ω` spelling `δ x y`, there exists a strict gallery of
type `ω` from `x` to `y`. -/
theorem exists_strictGalleryChain_of_isReduced {δ : C → C → W} [cs.IsWeylBuilding δ]
    {ω : List B} {x y : C} (hω : cs.IsReduced ω) (hprod : cs.wordProd ω = δ x y) :
    ∃ γ : List C, cs.IsStrictGalleryChain δ ω x y γ := by
  induction ω using List.reverseRecOn generalizing y with
  | nil =>
    have hyx : x = y :=
      (IsWeylBuilding.dist_eq_one_iff (cs := cs) x y).mp (by simpa using hprod.symm)
    subst hyx; exact ⟨[x], rfl, rfl⟩
  | append_singleton ω i ih =>
    have hω' : cs.IsReduced ω := by simpa [List.length_append] using hω.take ω.length
    obtain ⟨z, hyz, hxz⟩ := IsWeylBuilding.exists_step_right (cs := cs) (δ := δ) x y i
    have hprod' : cs.wordProd ω = δ x z := by
      rw [hxz, ← hprod, cs.wordProd_append, cs.wordProd_singleton,
        cs.simple_mul_simple_cancel_right]
    obtain ⟨γ₁, hγ₁⟩ := ih hω' hprod'
    exact ⟨γ₁ ++ [y], hγ₁.append ⟨y, [y], rfl, cs.simpleAdj_symm hyz, rfl, rfl⟩⟩

/-- **Inversion symmetry of Weyl distance**: `δ y x = (δ x y)⁻¹` in any building of type `cs`. -/
theorem dist_symm (δ : C → C → W) [cs.IsWeylBuilding δ] (x y : C) :
    δ y x = (δ x y)⁻¹ := by
  obtain ⟨ω, hω, hprod⟩ := cs.exists_isReduced (δ x y)
  obtain ⟨γ, hγ⟩ := cs.exists_strictGalleryChain_of_isReduced hω hprod.symm
  rw [cs.dist_eq_wordProd_of_isStrictGalleryChain_of_isReduced hω.reverse hγ.reverse,
    cs.wordProd_reverse, ← hprod]

/-- Left-handed `(WD2)`, first clause: if `δ x y = sᵢ`, then `δ x z ∈ {sᵢ * δ y z, δ y z}`. -/
theorem dist_step_left {δ : C → C → W} [cs.IsWeylBuilding δ] {x y z : C} {i : B}
    (hxy : δ x y = cs.simple i) :
    δ x z = cs.simple i * δ y z ∨ δ x z = δ y z := by
  rcases IsWeylBuilding.dist_step_right (cs := cs) (x := z) (cs.simpleAdj_symm hxy) with hmul | heq
  · left; rw [cs.dist_symm δ z x, cs.dist_symm δ z y, hmul, mul_inv_rev, cs.inv_simple]
  · right; rw [cs.dist_symm δ z x, cs.dist_symm δ z y, heq]

/-- Left-handed `(WD2)`, second clause: if `i` is not a left descent of `δ y z` and `δ x y = sᵢ`,
then `δ x z = sᵢ * δ y z`. -/
theorem dist_step_left_of_not_isLeftDescent {δ : C → C → W} [cs.IsWeylBuilding δ]
    {x y z : C} {i : B} (hnd : ¬ cs.IsLeftDescent (δ y z) i) (hxy : δ x y = cs.simple i) :
    δ x z = cs.simple i * δ y z := by
  have hnd' : ¬ cs.IsRightDescent (δ z y) i := by
    rwa [cs.dist_symm δ y z, cs.isRightDescent_inv_iff]
  have hmul :=
    IsWeylBuilding.dist_step_right_of_not_isRightDescent (cs := cs) hnd' (cs.simpleAdj_symm hxy)
  rw [cs.dist_symm δ z x, cs.dist_symm δ z y, hmul, mul_inv_rev, cs.inv_simple]

/-- Left-handed `(WD3)`: for any `y, z : C` and `i : B`, there exists `x : C` with `δ x y = sᵢ` and
`δ x z = sᵢ * δ y z`. -/
theorem exists_step_left (δ : C → C → W) [cs.IsWeylBuilding δ] (y z : C) (i : B) :
    ∃ x : C, δ x y = cs.simple i ∧ δ x z = cs.simple i * δ y z := by
  obtain ⟨x, hyx, hzx⟩ := IsWeylBuilding.exists_step_right (cs := cs) (δ := δ) z y i
  refine ⟨x, cs.simpleAdj_symm hyx, ?_⟩
  rw [cs.dist_symm δ z x, cs.dist_symm δ z y, hzx, mul_inv_rev, cs.inv_simple]

/-- Numerical chamber distance is symmetric. -/
theorem chamberDist_comm (δ : C → C → W) [cs.IsWeylBuilding δ] (x y : C) :
    cs.chamberDist δ x y = cs.chamberDist δ y x := by
  rw [chamberDist_def, chamberDist_def, cs.dist_symm δ x y, cs.length_inv]

/-- Panel `i`-equivalence is an equivalence relation on `C`. -/
theorem equivalence_panelEquiv (δ : C → C → W) [cs.IsWeylBuilding δ] (i : B) :
    Equivalence (cs.PanelEquiv δ i) where
  refl x := Or.inl (cs.dist_self δ x)
  symm {x y} h :=
    h.elim (fun h1 ↦ ((IsWeylBuilding.dist_eq_one_iff (cs := cs) x y).mp h1) ▸
      Or.inl (cs.dist_self δ x)) fun hs ↦ Or.inr (cs.simpleAdj_symm hs)
  trans {x y z} hxy hyz := by
    rcases hyz with h1 | hs
    · exact ((IsWeylBuilding.dist_eq_one_iff (cs := cs) y z).mp h1) ▸ hxy
    · rcases hxy with h1 | hs'
      · exact ((IsWeylBuilding.dist_eq_one_iff (cs := cs) x y).mp h1) ▸ Or.inr hs
      · rcases IsWeylBuilding.dist_step_right (cs := cs) (x := x) hs with hmul | heq
        · rw [hs', cs.simple_mul_simple_self] at hmul; exact Or.inl hmul
        · rw [hs'] at heq; exact Or.inr heq

/-- Two `i`-panels coincide if and only if their centers are panel `i`-equivalent. -/
theorem panel_eq_panel_iff (δ : C → C → W) [cs.IsWeylBuilding δ] {i : B} {x y : C} :
    cs.panel δ i x = cs.panel δ i y ↔ cs.PanelEquiv δ i x y := by
  have heq := cs.equivalence_panelEquiv δ i
  refine ⟨fun h ↦ ?_, fun hxy ↦ Set.ext fun _ ↦
    ⟨fun hxz ↦ heq.trans (heq.symm hxy) hxz, fun hyz ↦ heq.trans hxy hyz⟩⟩
  change y ∈ cs.panel δ i x; rw [h]; exact cs.self_mem_panel δ i y

private lemma pair_subset_panel {δ : C → C → W} [cs.IsWeylBuilding δ] {i : B} {x z : C}
    (hxz : δ x z = cs.simple i) : x ≠ z ∧ ({x, z} : Set C) ⊆ cs.panel δ i x := by
  refine ⟨fun h ↦ cs.simple_ne_one i (by subst h; rw [cs.dist_self δ x] at hxz; exact hxz.symm),
    fun u hu ↦ ?_⟩
  rcases Set.mem_insert_iff.mp hu with rfl | hu'
  · exact cs.self_mem_panel δ i u
  · rw [Set.mem_singleton_iff.mp hu']; exact Or.inr hxz

/-- **Unconditional firmness**: every Weyl-distance building satisfies
`2 ≤ (cs.panel δ i x).encard`. -/
theorem isFirmBuilding (δ : C → C → W) [cs.IsWeylBuilding δ] : cs.IsFirmBuilding δ := by
  intro i x
  obtain ⟨z, hxz, -⟩ := IsWeylBuilding.exists_step_right (cs := cs) (δ := δ) x x i
  obtain ⟨hne, hsub⟩ := cs.pair_subset_panel hxz
  exact (Set.encard_pair hne).symm.le.trans (Set.encard_mono hsub)

/-- Parabolic `J`-residue equivalence `δ x y ∈ cs.parabolic J` is an equivalence relation on `C`. -/
theorem equivalence_residueEquiv (δ : C → C → W) [cs.IsWeylBuilding δ] (J : Set B) :
    Equivalence (cs.ResidueEquiv δ J) where
  refl x := cs.self_mem_buildingResidue δ J x
  symm {x y} h := by rw [residueEquiv_iff] at h ⊢; rw [cs.dist_symm δ x y]; exact inv_mem h
  trans {x y z} hxy hyz := by
    rw [residueEquiv_iff] at hxy hyz ⊢
    obtain ⟨ω, hωred, hωJ, hωprod⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic hyz
    obtain ⟨γ, hγ⟩ := cs.exists_strictGalleryChain_of_isReduced hωred hωprod
    clear hyz hωred hωprod
    induction ω generalizing y γ with
    | nil => rcases hγ with ⟨-, rfl⟩; exact hxy
    | cons i ω ih =>
      rcases hγ with ⟨u, γ', rfl, hyu, hγ'⟩
      have hxu : δ x u ∈ cs.parabolic J := by
        rcases IsWeylBuilding.dist_step_right (cs := cs) (x := x) hyu with hmul | heq
        · rw [hmul]; exact mul_mem hxy (cs.simple_mem_parabolic (hωJ i List.mem_cons_self))
        · rwa [heq]
      exact ih hxu (fun j hj ↦ hωJ j (List.mem_cons_of_mem i hj)) γ' hγ'

/-- Two `J`-residues coincide if and only if their base chambers are `J`-residue equivalent. -/
theorem buildingResidue_eq_iff (δ : C → C → W) [cs.IsWeylBuilding δ] {J : Set B} {x y : C} :
    cs.buildingResidue δ J x = cs.buildingResidue δ J y ↔ cs.ResidueEquiv δ J x y := by
  have heq := cs.equivalence_residueEquiv δ J
  refine ⟨fun h ↦ ?_, fun hxy ↦ Set.ext fun _ ↦
    ⟨fun hxz ↦ heq.trans (heq.symm hxy) hxz, fun hyz ↦ heq.trans hxy hyz⟩⟩
  change y ∈ cs.buildingResidue δ J x; rw [h]; exact cs.self_mem_buildingResidue δ J y

/-- The `∅`-residue of `x` is the singleton `{x}`. -/
@[simp] theorem buildingResidue_empty (δ : C → C → W) [cs.IsWeylBuilding δ] (x : C) :
    cs.buildingResidue δ ∅ x = {x} := by
  ext y
  rw [mem_buildingResidue_iff, cs.parabolic_empty, Subgroup.mem_bot,
    IsWeylBuilding.dist_eq_one_iff (cs := cs), Set.mem_singleton_iff, eq_comm]

/-- The `{i}`-residue of `x` coincides with the `i`-panel `cs.panel δ i x`. -/
@[simp] theorem buildingResidue_singleton (δ : C → C → W) (i : B) (x : C) :
    cs.buildingResidue δ {i} x = cs.panel δ i x := by
  ext y; rw [mem_buildingResidue_iff, mem_panel_iff]
  refine ⟨fun hy ↦ ?_, fun h ↦ h.elim (fun h1 ↦ h1 ▸ one_mem _)
    fun hs ↦ hs ▸ cs.simple_mem_parabolic (Set.mem_singleton i)⟩
  obtain ⟨ω, hred, hω, hprod⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic hy
  cases ω with
  | nil => left; simpa using hprod.symm
  | cons a ω' =>
    have ha : a = i := Set.mem_singleton_iff.mp (hω a List.mem_cons_self); subst ha
    cases ω' with
    | nil => right; simpa using hprod.symm
    | cons b ω'' =>
      have hb : b = a :=
        Set.mem_singleton_iff.mp (hω b (List.mem_cons_of_mem a List.mem_cons_self))
      subst hb; exact False.elim ((List.isChain_cons_cons.mp hred.isChain_ne).1 rfl)

/-- The `Set.univ`-residue of `x` is the entire chamber set `Set.univ`. -/
@[simp] theorem buildingResidue_univ (δ : C → C → W) (x : C) :
    cs.buildingResidue δ Set.univ x = Set.univ := by ext y; simp [cs.parabolic_univ]

/-- The restricted Weyl-distance function on a `J`-residue `cs.buildingResidue δ J c`, valued in
`cs.parabolic J`. -/
def residueDist (δ : C → C → W) [cs.IsWeylBuilding δ] (J : Set B) (c : C)
    (x y : cs.buildingResidue δ J c) : cs.parabolic J :=
  ⟨δ x.val y.val,
    (cs.equivalence_residueEquiv δ J).trans
        ((cs.equivalence_residueEquiv δ J).symm x.property) y.property⟩

/-- Coercion of `cs.residueDist δ J c x y` to `W` equals the ambient Weyl distance `δ x.1 y.1`. -/
@[simp, grind =] theorem coe_residueDist (δ : C → C → W) [cs.IsWeylBuilding δ] (J : Set B) (c : C)
    (x y : cs.buildingResidue δ J c) :
    (cs.residueDist δ J c x y : W) = δ x.val y.val := (rfl)

/-- **Parabolic restriction**: restricting `δ` to any `J`-residue `cs.buildingResidue δ J c` defines
a Weyl-distance building of restricted Coxeter type `cs.parabolicSystem J`. -/
theorem isWeylBuilding_residueDist (δ : C → C → W) [cs.IsWeylBuilding δ] (J : Set B) (c : C) :
    (cs.parabolicSystem J).IsWeylBuilding (cs.residueDist δ J c) where
  dist_eq_one_iff x y := by
    rw [Subtype.ext_iff, Subgroup.coe_one, coe_residueDist,
      IsWeylBuilding.dist_eq_one_iff (cs := cs), Subtype.ext_iff]
  dist_step_right {x y z} {i} hyz := by
    have hyz' : δ y.val z.val = cs.simple i.val := by simpa [Subtype.ext_iff] using hyz
    rcases IsWeylBuilding.dist_step_right (cs := cs) (x := x.val) hyz' with hmul | heq
    · left; ext; simp [hmul]
    · right; ext; simp [heq]
  dist_step_right_of_not_isRightDescent {x y z} {i} hnd hyz := by
    have hyz' : δ y.val z.val = cs.simple i.val := by simpa [Subtype.ext_iff] using hyz
    have hnd' : ¬ cs.IsRightDescent (δ x.val y.val) i.val := by simpa [IsRightDescent] using hnd
    ext; simp [IsWeylBuilding.dist_step_right_of_not_isRightDescent (cs := cs) hnd' hyz']
  exists_step_right x y i := by
    obtain ⟨z, hyz, hxz⟩ := IsWeylBuilding.exists_step_right (cs := cs) (δ := δ) x.val y.val i.val
    have hz_mem : z ∈ cs.buildingResidue δ J c :=
      (cs.equivalence_residueEquiv δ J).trans y.property
        (by rw [residueEquiv_iff, hyz]; exact cs.simple_mem_parabolic i.property)
    exact ⟨⟨z, hz_mem⟩, Subtype.ext (by simpa using hyz), Subtype.ext (by simpa using hxz)⟩

/-- Instance equipping any `J`-residue with its restricted `cs.parabolicSystem J` Weyl-building
structure. -/
instance instIsWeylBuildingResidueDist (δ : C → C → W) [cs.IsWeylBuilding δ]
    (J : Set B) (c : C) :
    (cs.parabolicSystem J).IsWeylBuilding (cs.residueDist δ J c) :=
  cs.isWeylBuilding_residueDist δ J c

/-- For any `i : J` and `x : cs.buildingResidue δ J c`, the `i`-panel of `x` in the restricted
building coincides under `Subtype.val` with the ambient `i.1`-panel `cs.panel δ i.1 x.1`. -/
theorem image_panel_residueDist (δ : C → C → W) [cs.IsWeylBuilding δ]
    (J : Set B) (c : C) (i : J) (x : cs.buildingResidue δ J c) :
    Subtype.val '' (cs.parabolicSystem J).panel (cs.residueDist δ J c) i x =
      cs.panel δ i.val x.val := by
  ext y
  simp only [Set.mem_image, mem_panel_iff, Subtype.ext_iff, Subgroup.coe_one,
    coe_residueDist, parabolicSystem_simple]
  refine ⟨fun ⟨⟨_, _⟩, hpanel, rfl⟩ ↦ hpanel, fun hpanel ↦ ?_⟩
  have hy_mem : y ∈ cs.buildingResidue δ J c :=
    hpanel.elim (fun h1 ↦ ((IsWeylBuilding.dist_eq_one_iff (cs := cs) x.val y).mp h1) ▸ x.property)
      fun hs ↦ (cs.equivalence_residueEquiv δ J).trans x.property
        (by rw [residueEquiv_iff, hs]; exact cs.simple_mem_parabolic i.property)
  exact ⟨⟨y, hy_mem⟩, hpanel, rfl⟩

end SymmetryPanelsResidues

/-! ### 3. Gallery Bruhat bound, unique minimal galleries, gallery metric, and thin buildings -/

section BruhatAndThin

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {C : Type*}

/-- **Gallery Bruhat bound**: for every gallery of word type `ω` from `x` to `y`, `δ x y` is
bounded above in the Bruhat order by `cs.demazureProd ω`. -/
theorem bruhatLE_demazureProd_of_isGalleryChain {δ : C → C → W} [cs.IsWeylBuilding δ]
    {ω : List B} {x y : C} {γ : List C} (h : cs.IsGalleryChain δ ω x y γ) :
    cs.BruhatLE (δ x y) (cs.demazureProd ω) := by
  induction ω generalizing x γ with
  | nil => rcases h with ⟨-, rfl⟩; rw [cs.dist_self δ x, cs.demazureProd_nil]
  | cons i ω ih =>
    rcases h with ⟨z, γ', rfl, hxz, hγ'⟩
    have hzy : cs.BruhatLE (δ z y) (cs.demazureProd ω) := ih hγ'
    have hxy_cases : δ x y = δ z y ∨ δ x y = cs.simple i * δ z y :=
      hxz.elim (fun h1 ↦ ((IsWeylBuilding.dist_eq_one_iff (cs := cs) x z).mp h1) ▸ Or.inl rfl)
        fun hs ↦ (cs.dist_step_left hs).symm
    by_cases hd : cs.IsLeftDescent (cs.demazureProd ω) i
    · rw [cs.demazureProd_cons_of_isLeftDescent hd]
      exact hxy_cases.elim (· ▸ hzy) (· ▸ hzy.simple_mul_of_isLeftDescent i hd)
    · refine hxy_cases.elim (· ▸ hzy.trans (cs.bruhatLE_demazureProd_cons i ω)) fun hmul ↦ ?_
      rw [cs.demazureProd_cons_of_not_isLeftDescent hd, hmul]
      exact hzy.simple_mul_of_not_isLeftDescent i hd

/-- Along any gallery of type `ω` from `x` to `y`, `cs.chamberDist δ x y ≤ ℓ(cs.demazureProd ω)`. -/
theorem chamberDist_le_length_demazureProd_of_isGalleryChain {δ : C → C → W}
    [cs.IsWeylBuilding δ] {ω : List B} {x y : C} {γ : List C}
    (h : cs.IsGalleryChain δ ω x y γ) :
    cs.chamberDist δ x y ≤ cs.length (cs.demazureProd ω) :=
  (cs.bruhatLE_demazureProd_of_isGalleryChain h).length_le

/-- Along any gallery of type `ω` from `x` to `y`, `cs.chamberDist δ x y ≤ ω.length`. -/
theorem chamberDist_le_length_of_isGalleryChain {δ : C → C → W} [cs.IsWeylBuilding δ]
    {ω : List B} {x y : C} {γ : List C} (h : cs.IsGalleryChain δ ω x y γ) :
    cs.chamberDist δ x y ≤ ω.length :=
  (cs.chamberDist_le_length_demazureProd_of_isGalleryChain h).trans (cs.length_demazureProd_le ω)

/-- Triangle inequality for `cs.chamberDist δ`. -/
theorem chamberDist_triangle (δ : C → C → W) [cs.IsWeylBuilding δ] (x y z : C) :
    cs.chamberDist δ x z ≤ cs.chamberDist δ x y + cs.chamberDist δ y z := by
  obtain ⟨ω₁, hω₁, hprod₁⟩ := cs.exists_isReduced (δ x y)
  obtain ⟨ω₂, hω₂, hprod₂⟩ := cs.exists_isReduced (δ y z)
  obtain ⟨γ₁, hγ₁⟩ := cs.exists_strictGalleryChain_of_isReduced hω₁ hprod₁.symm
  obtain ⟨γ₂, hγ₂⟩ := cs.exists_strictGalleryChain_of_isReduced hω₂ hprod₂.symm
  have hγ₂_head : ∃ tail₂, γ₂ = y :: tail₂ := by
    cases ω₂ with
    | nil => rcases hγ₂ with ⟨rfl, -⟩; exact ⟨[], rfl⟩
    | cons i ω₂' => rcases hγ₂ with ⟨_, tail₂, rfl, -, -⟩; exact ⟨tail₂, rfl⟩
  obtain ⟨tail₂, rfl⟩ := hγ₂_head
  calc
    cs.chamberDist δ x z ≤ (ω₁ ++ ω₂).length :=
      cs.chamberDist_le_length_of_isGalleryChain (hγ₁.isGalleryChain.append hγ₂.isGalleryChain)
    _ = ω₁.length + ω₂.length := List.length_append
    _ = cs.chamberDist δ x y + cs.chamberDist δ y z := by
      rw [chamberDist_def, chamberDist_def, hprod₁, hprod₂, hω₁.eq, hω₂.eq]

private lemma eq_and_strict_of_isGalleryChain_of_isReduced {δ : C → C → W} [cs.IsWeylBuilding δ]
    {ω : List B} {x y : C} (hω : cs.IsReduced ω) (hprod : cs.wordProd ω = δ x y) :
    (∀ {γ : List C}, cs.IsGalleryChain δ ω x y γ → cs.IsStrictGalleryChain δ ω x y γ) ∧
    (∀ {γ₁ γ₂ : List C},
      cs.IsGalleryChain δ ω x y γ₁ → cs.IsGalleryChain δ ω x y γ₂ → γ₁ = γ₂) := by
  induction ω using List.reverseRecOn generalizing y with
  | nil => refine ⟨fun h ↦ h, fun h₁ h₂ ↦ h₁.1.trans h₂.1.symm⟩
  | append_singleton ω i ih =>
    have hω' : cs.IsReduced ω := by simpa [List.length_append] using hω.take ω.length
    have step_inv : ∀ {γ : List C}, cs.IsGalleryChain δ (ω ++ [i]) x y γ →
        ∃ z γ₁, γ = γ₁ ++ [y] ∧ cs.IsGalleryChain δ ω x z γ₁ ∧
          δ z y = cs.simple i ∧ δ x z = cs.wordProd ω := by
      intro γ hγ
      obtain ⟨z, γ₁, tail₂, rfl, h₁, h₂⟩ := cs.isGalleryChain_append_iff.mp hγ
      rcases h₂ with ⟨u, γ₂', hcons, hzu, rfl, rfl⟩
      have htail : tail₂ = [u] := (List.cons.inj hcons).2; subst htail
      have hbruhat : cs.BruhatLE (δ x z) (cs.wordProd ω) := by
        simpa [cs.demazureProd_eq_wordProd_of_isReduced hω'] using
          cs.bruhatLE_demazureProd_of_isGalleryChain h₁
      have hlen_xz : cs.length (δ x z) ≤ ω.length := hbruhat.length_le.trans_eq hω'.eq
      have hlen_xy : cs.length (δ x u) = ω.length + 1 := by
        rw [← hprod, hω.eq, List.length_append, List.length_singleton]
      have hzy_s : δ z u = cs.simple i :=
        hzu.elim (fun h1 ↦ False.elim (by
          have hzu_eq : z = u := (IsWeylBuilding.dist_eq_one_iff (cs := cs) z u).mp h1
          subst hzu_eq; omega)) id
      have hxz_eq : δ x z = cs.wordProd ω := by
        rcases IsWeylBuilding.dist_step_right (cs := cs) (x := x) hzy_s with hmul | heq
        · rw [← hprod, cs.wordProd_append, cs.wordProd_singleton] at hmul
          exact mul_right_cancel hmul.symm
        · exfalso; rw [heq] at hlen_xy; omega
      exact ⟨z, γ₁, rfl, h₁, hzy_s, hxz_eq⟩
    have center_unique : ∀ {z₁ z₂ : C},
        δ z₁ y = cs.simple i → δ x z₁ = cs.wordProd ω →
        δ z₂ y = cs.simple i → δ x z₂ = cs.wordProd ω → z₁ = z₂ := by
      intro z₁ z₂ hz₁y hxz₁ hz₂y hxz₂
      have heq_p := cs.equivalence_panelEquiv δ i
      rcases heq_p.trans (Or.inr hz₁y) (heq_p.symm (Or.inr hz₂y)) with h1 | hs
      · exact (IsWeylBuilding.dist_eq_one_iff (cs := cs) z₁ z₂).mp h1
      · exfalso
        have hnd : ¬ cs.IsRightDescent (δ x z₁) i := by
          rw [hxz₁, cs.not_isRightDescent_iff, ← cs.wordProd_concat, List.concat_eq_append,
            hω.eq, hω'.eq, List.length_append, List.length_singleton]
        have hmul := IsWeylBuilding.dist_step_right_of_not_isRightDescent (cs := cs) hnd hs
        rw [hxz₁, hxz₂] at hmul
        exact cs.simple_ne_one i (mul_left_cancel (a := cs.wordProd ω) (by simpa using hmul.symm))
    refine ⟨fun {γ} hγ ↦ ?_, fun {γ₁ γ₂} hγ₁ hγ₂ ↦ ?_⟩
    · obtain ⟨z, γ₁, rfl, h₁, hzy, hxz⟩ := step_inv hγ
      exact ((ih hω' hxz.symm).1 h₁).append ⟨y, [y], rfl, hzy, rfl, rfl⟩
    · obtain ⟨z₁, γ₁', rfl, h₁', hz₁y, hxz₁⟩ := step_inv hγ₁
      obtain ⟨z₂, γ₂', rfl, h₂', hz₂y, hxz₂⟩ := step_inv hγ₂
      have hz : z₁ = z₂ := center_unique hz₁y hxz₁ hz₂y hxz₂
      subst hz; rw [(ih hω' hxz₁.symm).2 h₁' h₂']

/-- Every gallery of reduced type `ω` spelling `δ x y` is automatically strict. -/
theorem isStrictGalleryChain_of_isGalleryChain_of_isReduced {δ : C → C → W}
    [cs.IsWeylBuilding δ] {ω : List B} {x y : C} {γ : List C}
    (hω : cs.IsReduced ω) (hprod : cs.wordProd ω = δ x y)
    (hγ : cs.IsGalleryChain δ ω x y γ) :
    cs.IsStrictGalleryChain δ ω x y γ :=
  (cs.eq_and_strict_of_isGalleryChain_of_isReduced hω hprod).1 hγ

/-- **Existence and uniqueness of galleries of reduced type**: for every `x, y : C` and every
reduced word `ω` spelling `δ x y`, there exists a unique gallery of type `ω` from `x` to `y`. -/
theorem existsUnique_galleryChain_of_isReduced {δ : C → C → W} [cs.IsWeylBuilding δ]
    {ω : List B} {x y : C} (hω : cs.IsReduced ω) (hprod : cs.wordProd ω = δ x y) :
    ∃! γ : List C, cs.IsGalleryChain δ ω x y γ := by
  obtain ⟨γ, hγ⟩ := cs.exists_strictGalleryChain_of_isReduced hω hprod
  exact ⟨γ, hγ.isGalleryChain, fun γ' hγ' ↦
    (cs.eq_and_strict_of_isGalleryChain_of_isReduced hω hprod).2 hγ' hγ.isGalleryChain⟩

/-- **Existence and uniqueness of strict minimal galleries**: for every `x, y : C` and every
reduced word `ω` spelling `δ x y`, there exists a unique strict gallery of type `ω` from `x` to
`y`. -/
theorem existsUnique_strictGalleryChain_of_isReduced {δ : C → C → W} [cs.IsWeylBuilding δ]
    {ω : List B} {x y : C} (hω : cs.IsReduced ω) (hprod : cs.wordProd ω = δ x y) :
    ∃! γ : List C, cs.IsStrictGalleryChain δ ω x y γ := by
  obtain ⟨γ, hγ⟩ := cs.exists_strictGalleryChain_of_isReduced hω hprod
  exact ⟨γ, hγ, fun γ' hγ' ↦
    (cs.eq_and_strict_of_isGalleryChain_of_isReduced hω hprod).2 hγ'.isGalleryChain
      hγ.isGalleryChain⟩

/-- `cs.chamberDist δ x y` is the minimum length among all galleries in `(C, δ)` from `x` to `y`. -/
theorem isLeast_chamberDist_galleryLength (δ : C → C → W) [cs.IsWeylBuilding δ] (x y : C) :
    IsLeast {n : ℕ | ∃ (ω : List B) (γ : List C), cs.IsGalleryChain δ ω x y γ ∧ ω.length = n}
      (cs.chamberDist δ x y) := by
  refine ⟨?_, fun n ⟨ω, γ, hγ, hlen⟩ ↦ hlen ▸ cs.chamberDist_le_length_of_isGalleryChain hγ⟩
  obtain ⟨ω, hω, hprod⟩ := cs.exists_isReduced (δ x y)
  obtain ⟨γ, hγ⟩ := cs.exists_strictGalleryChain_of_isReduced hω hprod.symm
  exact ⟨ω, γ, hγ.isGalleryChain, by rw [← hω.eq, ← hprod, ← cs.chamberDist_def]⟩

/-! ### Standard thin Coxeter building on `W` and thinness rigidity -/

/-- The canonical Weyl-distance function `δ_W(u, v) = u⁻¹ * v` on the Coxeter group `W` itself. -/
def thinDist (_cs : CoxeterSystem M W) (u v : W) : W := u⁻¹ * v

/-- Evaluation of the standard thin Weyl distance: `cs.thinDist u v = u⁻¹ * v`. -/
@[simp, grind =] theorem thinDist_apply (u v : W) : cs.thinDist u v = u⁻¹ * v := (rfl)

/-- `(W, cs.thinDist)` is a Weyl-distance building of type `cs`. -/
instance instIsWeylBuildingThinDist : cs.IsWeylBuilding cs.thinDist where
  dist_eq_one_iff u v := by simp [thinDist_apply, inv_mul_eq_one]
  dist_step_right {x y z} {i} hyz := by
    left; rw [thinDist_apply] at hyz ⊢; rw [thinDist_apply, ← hyz, mul_assoc, mul_inv_cancel_left]
  dist_step_right_of_not_isRightDescent {x y z} {i} := imp_intro fun hyz ↦ by
    rw [thinDist_apply] at hyz ⊢; rw [thinDist_apply, ← hyz, mul_assoc, mul_inv_cancel_left]
  exists_step_right u v i := ⟨v * cs.simple i, by simp, by simp [mul_assoc]⟩

/-- Every `i`-panel in `(W, cs.thinDist)` at `u : W` is `{u, u * sᵢ}`. -/
@[simp] theorem panel_thinDist (i : B) (u : W) :
    cs.panel cs.thinDist i u = {u, u * cs.simple i} := by
  ext v
  simp only [mem_panel_iff, thinDist_apply, inv_mul_eq_iff_eq_mul, mul_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]

/-- The standard Coxeter building `(W, cs.thinDist)` is thin. -/
theorem isThinBuilding_thinDist : cs.IsThinBuilding cs.thinDist := fun i u ↦ by
  rw [cs.panel_thinDist i u]
  exact Set.encard_pair fun h ↦
    cs.simple_ne_one i (mul_left_cancel (a := u) (by simpa using h.symm))

/-- **Panel rigidity of thin buildings**: in a thin building `(C, δ)`, every chamber `x : C` and
index `i : B` admits a unique strictly `i`-adjacent chamber `z : C` (`δ x z = sᵢ`). -/
theorem IsThinBuilding.existsUnique_simpleAdj {cs : CoxeterSystem M W} {δ : C → C → W}
    [cs.IsWeylBuilding δ] (hthin : cs.IsThinBuilding δ) (x : C) (i : B) :
    ∃! z : C, δ x z = cs.simple i := by
  obtain ⟨z, hxz, -⟩ := IsWeylBuilding.exists_step_right (cs := cs) (δ := δ) x x i
  obtain ⟨hne, hsub⟩ := cs.pair_subset_panel hxz
  refine ⟨z, hxz, fun z' hxz' ↦ ?_⟩
  have hfin : (cs.panel δ i x).Finite := Set.finite_of_encard_le_coe (hthin i x).le
  have heq_set : ({x, z} : Set C) = cs.panel δ i x :=
    hfin.eq_of_subset_of_encard_le' hsub ((hthin i x).trans (Set.encard_pair hne).symm).le
  have hz'_mem : z' ∈ ({x, z} : Set C) := heq_set.symm ▸ (Or.inr hxz' : z' ∈ cs.panel δ i x)
  rcases Set.mem_insert_iff.mp hz'_mem with rfl | hz'z
  · exfalso; rw [cs.dist_self δ z'] at hxz'; exact cs.simple_ne_one i hxz'.symm
  · exact Set.mem_singleton_iff.mp hz'z

/-- **Multiplicative cocycle law on thin buildings**: `δ x z = δ x y * δ y z` for all `x, y, z`. -/
theorem IsThinBuilding.dist_mul {cs : CoxeterSystem M W} {δ : C → C → W}
    [cs.IsWeylBuilding δ] (hthin : cs.IsThinBuilding δ) (x y z : C) :
    δ x z = δ x y * δ y z := by
  obtain ⟨ω, hω, hprod⟩ := cs.exists_isReduced (δ y z)
  obtain ⟨γ, hγ⟩ := cs.exists_strictGalleryChain_of_isReduced hω hprod.symm
  rw [hprod]; clear hω hprod
  induction ω generalizing y γ with
  | nil => rcases hγ with ⟨-, rfl⟩; simp
  | cons i ω ih =>
    rcases hγ with ⟨u, γ', rfl, hyu, hγ'⟩
    obtain ⟨u', hyu', hxu'⟩ := IsWeylBuilding.exists_step_right (cs := cs) (δ := δ) x y i
    have hu_eq : u = u' := (hthin.existsUnique_simpleAdj y i).unique hyu hyu'
    subst hu_eq; rw [ih u γ' hγ', hxu', cs.wordProd_cons, mul_assoc]

/-- In a thin building `(C, δ)`, `δ x y = cs.thinDist (δ c₀ x) (δ c₀ y)` for any `c₀ : C`. -/
theorem IsThinBuilding.dist_eq_thinDist {cs : CoxeterSystem M W} {δ : C → C → W}
    [cs.IsWeylBuilding δ] (hthin : cs.IsThinBuilding δ) (c₀ x y : C) :
    δ x y = cs.thinDist (δ c₀ x) (δ c₀ y) := by
  rw [thinDist_apply, hthin.dist_mul c₀ x y, inv_mul_cancel_left]

/-- In a thin building `(C, δ)`, `δ c₀ : C → W` is bijective for every base chamber `c₀ : C`. -/
theorem IsThinBuilding.bijective_dist {cs : CoxeterSystem M W} {δ : C → C → W}
    [cs.IsWeylBuilding δ] (hthin : cs.IsThinBuilding δ) (c₀ : C) :
    Function.Bijective (δ c₀) := by
  refine ⟨fun x y hxy ↦ ?_, fun w ↦ ?_⟩
  · have h1 : δ x y = 1 := by
      rw [hthin.dist_eq_thinDist c₀ x y, thinDist_apply, hxy, inv_mul_cancel]
    exact (IsWeylBuilding.dist_eq_one_iff (cs := cs) x y).mp h1
  · obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
    have hex : ∀ τ : List B, ∃ z : C, ∃ γ : List C, cs.IsStrictGalleryChain δ τ c₀ z γ := by
      intro τ; induction τ generalizing c₀ with
      | nil => exact ⟨c₀, [c₀], rfl, rfl⟩
      | cons i τ ih =>
        obtain ⟨u, hc₀u, -⟩ := IsWeylBuilding.exists_step_right (cs := cs) (δ := δ) c₀ c₀ i
        obtain ⟨z, γ', hγ'⟩ := ih u
        exact ⟨z, c₀ :: γ', u, γ', rfl, hc₀u, hγ'⟩
    obtain ⟨x, γ, hγ⟩ := hex ω
    exact ⟨x, cs.dist_eq_wordProd_of_isStrictGalleryChain_of_isReduced hω hγ⟩

/-- **Classification of thin Weyl-distance buildings**: for any thin building `(C, δ)` and any base
chamber `c₀ : C`, `x ↦ δ c₀ x` is a canonical equivalence `C ≃ W` transporting `δ` to
`cs.thinDist`. -/
noncomputable def IsThinBuilding.equivGroup {cs : CoxeterSystem M W} {δ : C → C → W}
    [cs.IsWeylBuilding δ] (hthin : cs.IsThinBuilding δ) (c₀ : C) : C ≃ W :=
  Equiv.ofBijective (δ c₀) (hthin.bijective_dist c₀)

/-- Evaluation of `hthin.equivGroup c₀` at `x : C` is `δ c₀ x`. -/
@[simp, grind =] theorem IsThinBuilding.equivGroup_apply {cs : CoxeterSystem M W} {δ : C → C → W}
    [cs.IsWeylBuilding δ] (hthin : cs.IsThinBuilding δ) (c₀ x : C) :
    hthin.equivGroup c₀ x = δ c₀ x := (rfl)

/-- The Weyl distance from `c₀` to `(hthin.equivGroup c₀).symm w` is `w`. -/
theorem IsThinBuilding.dist_equivGroup_symm {cs : CoxeterSystem M W} {δ : C → C → W}
    [cs.IsWeylBuilding δ] (hthin : cs.IsThinBuilding δ) (c₀ : C) (w : W) :
    δ c₀ ((hthin.equivGroup c₀).symm w) = w := (hthin.equivGroup c₀).apply_symm_apply w

/-- Characterization of `(hthin.equivGroup c₀).symm w = x` via `δ c₀ x = w`. -/
@[simp] theorem IsThinBuilding.equivGroup_symm_apply_iff {cs : CoxeterSystem M W} {δ : C → C → W}
    [cs.IsWeylBuilding δ] (hthin : cs.IsThinBuilding δ) (c₀ x : C) (w : W) :
    (hthin.equivGroup c₀).symm w = x ↔ δ c₀ x = w :=
  (hthin.equivGroup c₀).symm_apply_eq.trans eq_comm

/-- `hthin.equivGroup c₀` transports `δ` to `cs.thinDist`. -/
theorem IsThinBuilding.thinDist_equivGroup {cs : CoxeterSystem M W} {δ : C → C → W}
    [cs.IsWeylBuilding δ] (hthin : cs.IsThinBuilding δ) (c₀ x y : C) :
    cs.thinDist (hthin.equivGroup c₀ x) (hthin.equivGroup c₀ y) = δ x y :=
  (hthin.dist_eq_thinDist c₀ x y).symm

/-- `(hthin.equivGroup c₀).symm` is a global Weyl isometry from `(W, cs.thinDist)` to `(C, δ)`. -/
theorem IsThinBuilding.dist_equivGroup_symm_apply {cs : CoxeterSystem M W} {δ : C → C → W}
    [cs.IsWeylBuilding δ] (hthin : cs.IsThinBuilding δ) (c₀ : C) (u v : W) :
    δ ((hthin.equivGroup c₀).symm u) ((hthin.equivGroup c₀).symm v) = cs.thinDist u v := by
  rw [← hthin.thinDist_equivGroup c₀, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end BruhatAndThin

/-! ### 4. `[Nontrivial]` non-vacuity and thin-thick separation witnesses -/

section NonVacuity

/-- Complete-graph rank-one Weyl-distance function on `Fin 3` over `TauCeti.permCoxeterSystem 2`:
`δ(x, x) = 1` and `δ(x, y) = s₀` for `x ≠ y`. -/
noncomputable def rankOneThickDist (x y : Fin 3) : Equiv.Perm (Fin 2) :=
  if x = y then 1 else (TauCeti.permCoxeterSystem 2).simple 0

/-- Definitional unfolding of `rankOneThickDist x y`. -/
theorem rankOneThickDist_def (x y : Fin 3) :
    rankOneThickDist x y = if x = y then 1 else (TauCeti.permCoxeterSystem 2).simple 0 := (rfl)

/-- Diagonal evaluation of `rankOneThickDist`: `rankOneThickDist x x = 1`. -/
@[simp] theorem rankOneThickDist_self (x : Fin 3) : rankOneThickDist x x = 1 := by
  simp [rankOneThickDist_def]

/-- Off-diagonal evaluation of `rankOneThickDist`: distinct `x ≠ y` have distance `s₀`. -/
@[simp] theorem rankOneThickDist_of_ne {x y : Fin 3} (h : x ≠ y) :
    rankOneThickDist x y = (TauCeti.permCoxeterSystem 2).simple 0 := by
  simp [rankOneThickDist_def, h]

private lemma ne_of_rankOneThickDist_eq_simple {y z : Fin 3}
    (hyz : rankOneThickDist y z = (TauCeti.permCoxeterSystem 2).simple 0) : y ≠ z := fun h ↦ by
  subst h; rw [rankOneThickDist_self] at hyz
  exact (TauCeti.permCoxeterSystem 2).simple_ne_one 0 hyz.symm

/-- `(Fin 3, rankOneThickDist)` is a Weyl-distance building over `TauCeti.permCoxeterSystem 2`. -/
instance instIsWeylBuildingRankOneThickDist :
    (TauCeti.permCoxeterSystem 2).IsWeylBuilding rankOneThickDist where
  dist_eq_one_iff x y := by
    by_cases h : x = y
    · subst h; simp
    · simp [(TauCeti.permCoxeterSystem 2).simple_ne_one 0, h]
  dist_step_right {x y z} {i} hyz := by
    have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt); subst hi
    have hyz_ne := ne_of_rankOneThickDist_eq_simple hyz
    by_cases hxy : x = y
    · subst hxy; left; simp [rankOneThickDist_of_ne hyz_ne]
    · by_cases hxz : x = z
      · subst hxz; left; simp [rankOneThickDist_of_ne hxy]
      · right; simp [rankOneThickDist_of_ne hxy, rankOneThickDist_of_ne hxz]
  dist_step_right_of_not_isRightDescent {x y z} {i} hnd hyz := by
    have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt); subst hi
    have hyz_ne := ne_of_rankOneThickDist_eq_simple hyz
    by_cases hxy : x = y
    · subst hxy; simp [rankOneThickDist_of_ne hyz_ne]
    · exfalso; apply hnd
      rw [rankOneThickDist_of_ne hxy, IsRightDescent,
        (TauCeti.permCoxeterSystem 2).simple_mul_simple_self,
        (TauCeti.permCoxeterSystem 2).length_one,
        (TauCeti.permCoxeterSystem 2).length_simple]
      exact Nat.zero_lt_one
  exists_step_right x y i := by
    have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt); subst hi
    by_cases hxy : x = y
    · subst hxy
      have hne : x ≠ x + 1 := by fin_cases x <;> decide
      exact ⟨x + 1, rankOneThickDist_of_ne hne, by simp [hne]⟩
    · exact ⟨x, rankOneThickDist_of_ne (Ne.symm hxy), by simp [rankOneThickDist_of_ne hxy]⟩

/-- Positive `[Nontrivial]` witness on `Equiv.Perm (Fin 3)` (`A₂`): `thinDist` forms a Weyl-distance
building that is thin, firm, and not thick. -/
theorem exists_nontrivial_thin_and_not_thick_permThree :
    let cs := TauCeti.permCoxeterSystem 3
    ∃ δ : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3),
      Nontrivial (Equiv.Perm (Fin 3)) ∧
      cs.IsWeylBuilding δ ∧ cs.IsThinBuilding δ ∧ ¬ cs.IsThickBuilding δ := by
  let cs := TauCeti.permCoxeterSystem 3
  exact ⟨cs.thinDist, ⟨cs.simple 0, 1, cs.simple_ne_one 0⟩, cs.instIsWeylBuildingThinDist,
    cs.isThinBuilding_thinDist, cs.isThinBuilding_thinDist.not_isThickBuilding⟩

/-- Negative `[Nontrivial]` witness on `Equiv.Perm (Fin 3)` (`A₂`): the constant-`1` function fails
the Weyl-distance building axioms. -/
theorem exists_nontrivial_not_isWeylBuilding_permThree :
    let cs := TauCeti.permCoxeterSystem 3
    ∃ δ : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3),
      Nontrivial (Equiv.Perm (Fin 3)) ∧ ¬ cs.IsWeylBuilding δ := by
  let cs := TauCeti.permCoxeterSystem 3
  exact ⟨fun _ _ ↦ 1, ⟨cs.simple 0, 1, cs.simple_ne_one 0⟩,
    fun h ↦ cs.simple_ne_one 0 ((h.dist_eq_one_iff (cs.simple 0) 1).mp rfl)⟩

/-- Positive `[Nontrivial]` thick-building witness on `Fin 3` over `Equiv.Perm (Fin 2)` (`A₁`):
`rankOneThickDist` forms a thick Weyl-distance building that is not thin. -/
theorem exists_nontrivial_thick_and_not_thin_finThree :
    let cs := TauCeti.permCoxeterSystem 2
    ∃ δ : Fin 3 → Fin 3 → Equiv.Perm (Fin 2),
      Nontrivial (Fin 3) ∧ Nontrivial (Equiv.Perm (Fin 2)) ∧
      cs.IsWeylBuilding δ ∧ cs.IsThickBuilding δ ∧ ¬ cs.IsThinBuilding δ := by
  let cs := TauCeti.permCoxeterSystem 2
  have hencard : ∀ (i : Fin (2 - 1)) (x : Fin 3),
      (cs.panel rankOneThickDist i x).encard = 3 := by
    intro i x
    have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt); subst hi
    have hpanel : cs.panel rankOneThickDist 0 x = {0, 1, 2} := by
      ext y; simp only [mem_panel_iff]
      constructor
      · intro _; fin_cases y <;> simp
      · intro _
        by_cases hxy : x = y
        · subst hxy; exact Or.inl (rankOneThickDist_self x)
        · exact Or.inr (rankOneThickDist_of_ne hxy)
    rw [hpanel, Set.encard_eq_three]
    exact ⟨0, 1, 2, by decide, by decide, by decide, rfl⟩
  exact ⟨rankOneThickDist, inferInstance, ⟨cs.simple 0, 1, cs.simple_ne_one 0⟩,
    instIsWeylBuildingRankOneThickDist, fun i x ↦ (hencard i x).ge,
    fun hthin ↦ absurd ((hencard 0 0).symm.trans (hthin 0 0)) (by norm_num)⟩

end NonVacuity

end CoxeterSystem
end
