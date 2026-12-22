module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.SetTheory.Ordinal.Basic

/-!
# Ordinal Norms, Prewellorderings, and Minimum-Code Measurable Selection

This module formalizes ordinal norms, their induced weak and strict prewellordering relations,
$\Gamma$-norms, the prewellordering and boundedness theorem for ordinal norms, and canonical
minimum-code measurable selection for nonempty-valued multifunctions into encodable and countable
codomains.

## Main declarations

- `Descriptive.OrdinalNorm`: an ordinal norm `φ : P → Ordinal` on a subset `P : Set X`.
- `Descriptive.OrdinalNorm.LeStar`, `Descriptive.OrdinalNorm.LtStar`: the weak ($\le^*_\varphi$)
  and strict ($<^*_\varphi$) prewellordering relations on `X` induced by an ordinal norm `φ`,
  extended across `X \ P` by treating elements outside `P` as $\infty$.
- `Descriptive.IsGammaNorm`: predicate that an ordinal norm `φ` on `P` is a `Γ`-norm for a
  pointclass `Γ : Set (Set (X × X))`.
- `Descriptive.OrdinalNorm.mem_iff_leStar_self`, `Descriptive.OrdinalNorm.refl_le`,
  `Descriptive.OrdinalNorm.isTrans_le`, `Descriptive.OrdinalNorm.total_le`,
  `Descriptive.OrdinalNorm.wellFounded_lt`, `Descriptive.OrdinalNorm.wellFounded_ltStar`:
  diagonal membership equivalence, prewellordering axioms on `P`, and transitivity and
  well-foundedness on `X`.
- `Descriptive.OrdinalNorm.ssubset_of_forall_lt_of_exists_le`,
  `Descriptive.OrdinalNorm.ssubset_of_forall_lt_of_surjOn_Iio`,
  `Descriptive.OrdinalNorm.ssubset_of_forall_lt_of_not_bddAbove_range`: boundedness criteria for
  ordinal norms.
- `Descriptive.encodableSelector`, `Descriptive.canonicalMeasurableSelector`: canonical
  minimum-code selectors for nonempty-valued multifunctions into encodable and countable codomains.
- `Descriptive.measurable_encodableSelector`,
  `Descriptive.measurable_canonicalMeasurableSelector`,
  `Descriptive.exists_measurable_selector_of_countable`: measurability of minimum-code selectors on
  encodable and countable codomains.
-/

@[expose] public section

namespace Descriptive

section OrdinalNormsAndPrewellorderings

/- `Ordinal.{v}` lives in `Type (v + 1)`, so explicit universe variables `u` and `v` keep the
carrier type `X : Type u` and the ordinal universe `v` completely independent. -/
universe u v

variable {X : Type u}

/-- An ordinal norm on a subset `P : Set X` is a function `P → Ordinal.{v}` assigning an ordinal
rank to each element of `P`. -/
abbrev OrdinalNorm (P : Set X) : Type (max u (v + 1)) :=
  P → Ordinal.{v}

namespace OrdinalNorm

/-- Given a subset `P : Set X` and an ordinal norm `φ : OrdinalNorm P`, `OrdinalNorm.LeStar φ` is
the induced weak prewellordering relation $\le^*_\varphi$ on `X`, extended across `X \ P` by
treating elements outside `P` as $\infty$: `OrdinalNorm.LeStar φ x y` holds if and only if
`x ∈ P` and for every `hy : y ∈ P`, `φ ⟨x, hx⟩ ≤ φ ⟨y, hy⟩`. -/
def LeStar {P : Set X} (φ : OrdinalNorm.{u, v} P) (x y : X) : Prop :=
  ∃ hx : x ∈ P, ∀ hy : y ∈ P, φ ⟨x, hx⟩ ≤ φ ⟨y, hy⟩

/-- Definitional equality unfolding `leStar`. -/
lemma leStar_def {P : Set X} (φ : OrdinalNorm.{u, v} P) (x y : X) :
    LeStar φ x y = (∃ hx : x ∈ P, ∀ hy : y ∈ P, φ ⟨x, hx⟩ ≤ φ ⟨y, hy⟩) := rfl

/-- Unfolding equivalence for `leStar`. -/
@[simp, grind =] lemma leStar_iff {P : Set X} (φ : OrdinalNorm.{u, v} P) (x y : X) :
    LeStar φ x y ↔ ∃ hx : x ∈ P, ∀ hy : y ∈ P, φ ⟨x, hx⟩ ≤ φ ⟨y, hy⟩ := Iff.rfl

/-- Given a subset `P : Set X` and an ordinal norm `φ : OrdinalNorm P`, `OrdinalNorm.LtStar φ` is
the induced strict prewellordering relation $<^*_\varphi$ on `X`, extended across `X \ P` by
treating elements outside `P` as $\infty$: `OrdinalNorm.LtStar φ x y` holds if and only if
`x ∈ P` and for every `hy : y ∈ P`, `φ ⟨x, hx⟩ < φ ⟨y, hy⟩`. -/
def LtStar {P : Set X} (φ : OrdinalNorm.{u, v} P) (x y : X) : Prop :=
  ∃ hx : x ∈ P, ∀ hy : y ∈ P, φ ⟨x, hx⟩ < φ ⟨y, hy⟩

/-- Definitional equality unfolding `ltStar`. -/
lemma ltStar_def {P : Set X} (φ : OrdinalNorm.{u, v} P) (x y : X) :
    LtStar φ x y = (∃ hx : x ∈ P, ∀ hy : y ∈ P, φ ⟨x, hx⟩ < φ ⟨y, hy⟩) := rfl

/-- Unfolding equivalence for `ltStar`. -/
@[simp, grind =] lemma ltStar_iff {P : Set X} (φ : OrdinalNorm.{u, v} P) (x y : X) :
    LtStar φ x y ↔ ∃ hx : x ∈ P, ∀ hy : y ∈ P, φ ⟨x, hx⟩ < φ ⟨y, hy⟩ := Iff.rfl

/-- If `OrdinalNorm.LeStar φ x y` holds, then `x ∈ P`. -/
lemma mem_of_leStar {P : Set X} {φ : OrdinalNorm.{u, v} P} {x y : X} (h : LeStar φ x y) :
    x ∈ P := h.1

/-- If `OrdinalNorm.LtStar φ x y` holds, then `x ∈ P`. -/
lemma mem_of_ltStar {P : Set X} {φ : OrdinalNorm.{u, v} P} {x y : X} (h : LtStar φ x y) :
    x ∈ P := h.1

/-- On elements `x, y ∈ P`, `OrdinalNorm.LeStar φ x y` is equivalent to `φ ⟨x, hx⟩ ≤ φ ⟨y, hy⟩`. -/
lemma leStar_iff_of_mem {P : Set X} (φ : OrdinalNorm.{u, v} P) {x y : X}
    (hx : x ∈ P) (hy : y ∈ P) :
    LeStar φ x y ↔ φ ⟨x, hx⟩ ≤ φ ⟨y, hy⟩ :=
  ⟨fun ⟨_, h⟩ ↦ h hy, fun h ↦ ⟨hx, fun _ ↦ h⟩⟩

/-- On elements `x, y ∈ P`, `OrdinalNorm.LtStar φ x y` is equivalent to `φ ⟨x, hx⟩ < φ ⟨y, hy⟩`. -/
lemma ltStar_iff_of_mem {P : Set X} (φ : OrdinalNorm.{u, v} P) {x y : X}
    (hx : x ∈ P) (hy : y ∈ P) :
    LtStar φ x y ↔ φ ⟨x, hx⟩ < φ ⟨y, hy⟩ :=
  ⟨fun ⟨_, h⟩ ↦ h hy, fun h ↦ ⟨hx, fun _ ↦ h⟩⟩

/-- If `x ∈ P` and `y ∉ P`, then `OrdinalNorm.LeStar φ x y` holds. -/
lemma leStar_of_mem_of_notMem {P : Set X} (φ : OrdinalNorm.{u, v} P) {x y : X}
    (hx : x ∈ P) (hy : y ∉ P) :
    LeStar φ x y :=
  ⟨hx, fun hyP ↦ False.elim (hy hyP)⟩

/-- If `x ∈ P` and `y ∉ P`, then `OrdinalNorm.LtStar φ x y` holds. -/
lemma ltStar_of_mem_of_notMem {P : Set X} (φ : OrdinalNorm.{u, v} P) {x y : X}
    (hx : x ∈ P) (hy : y ∉ P) :
    LtStar φ x y :=
  ⟨hx, fun hyP ↦ False.elim (hy hyP)⟩

/-- If `x ∉ P`, then `OrdinalNorm.LeStar φ x y` does not hold for any `y : X`. -/
lemma not_leStar_of_notMem {P : Set X} (φ : OrdinalNorm.{u, v} P) {x : X}
    (hx : x ∉ P) (y : X) :
    ¬ LeStar φ x y :=
  fun ⟨hxP, _⟩ ↦ hx hxP

/-- If `x ∉ P`, then `OrdinalNorm.LtStar φ x y` does not hold for any `y : X`. -/
lemma not_ltStar_of_notMem {P : Set X} (φ : OrdinalNorm.{u, v} P) {x : X}
    (hx : x ∉ P) (y : X) :
    ¬ LtStar φ x y :=
  fun ⟨hxP, _⟩ ↦ hx hxP

/-- The strict norm relation `OrdinalNorm.LtStar φ x y` implies the weak norm relation
`OrdinalNorm.LeStar φ x y`. -/
lemma leStar_of_ltStar {P : Set X} {φ : OrdinalNorm.{u, v} P} {x y : X} (h : LtStar φ x y) :
    LeStar φ x y := by
  rcases h with ⟨hx, hlt⟩
  exact ⟨hx, fun hy ↦ (hlt hy).le⟩

/-- Stage comparison equivalence between `OrdinalNorm.LeStar` and `OrdinalNorm.LtStar`:
`OrdinalNorm.LeStar φ x y` holds if and only if `x ∈ P` and `¬ OrdinalNorm.LtStar φ y x`. -/
lemma leStar_iff_mem_and_not_ltStar {P : Set X} (φ : OrdinalNorm.{u, v} P) (x y : X) :
    LeStar φ x y ↔ x ∈ P ∧ ¬ LtStar φ y x := by
  constructor
  · rintro ⟨hx, hle⟩
    refine ⟨hx, ?_⟩
    rintro ⟨hy, hlt⟩
    exact not_lt_of_ge (hle hy) (hlt hx)
  · rintro ⟨hx, hnot⟩
    refine ⟨hx, fun hy ↦ ?_⟩
    exact le_of_not_gt fun hlt ↦ hnot ⟨hy, fun _ ↦ hlt⟩

/-- Stage comparison equivalence for `OrdinalNorm.LtStar`: `OrdinalNorm.LtStar φ x y` holds if and
only if `x ∈ P` and `¬ OrdinalNorm.LeStar φ y x`. -/
lemma ltStar_iff_mem_and_not_leStar {P : Set X} (φ : OrdinalNorm.{u, v} P) (x y : X) :
    LtStar φ x y ↔ x ∈ P ∧ ¬ LeStar φ y x := by
  constructor
  · rintro ⟨hx, hlt⟩
    refine ⟨hx, ?_⟩
    rintro ⟨hy, hle⟩
    exact not_le_of_gt (hlt hy) (hle hx)
  · rintro ⟨hx, hnot⟩
    refine ⟨hx, fun hy ↦ ?_⟩
    exact lt_of_not_ge fun hle ↦ hnot ⟨hy, fun _ ↦ hle⟩

/-- For any ordinal norm `φ` on `P : Set X` and `x : X`, `OrdinalNorm.LeStar φ x x` holds if and
only if `x ∈ P`. -/
theorem leStar_self_iff {P : Set X} (φ : OrdinalNorm.{u, v} P) (x : X) :
    LeStar φ x x ↔ x ∈ P :=
  ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, fun _ ↦ le_rfl⟩⟩

/-- An element `x : X` belongs to `P` if and only if $x \le^*_\varphi x$
(`OrdinalNorm.LeStar φ x x`). -/
theorem mem_iff_leStar_self {P : Set X} (φ : OrdinalNorm.{u, v} P) (x : X) :
    x ∈ P ↔ LeStar φ x x :=
  (leStar_self_iff φ x).symm

/-- The strict relation `OrdinalNorm.LtStar φ` is irreflexive on `X`. -/
lemma not_ltStar_self {P : Set X} (φ : OrdinalNorm.{u, v} P) (x : X) :
    ¬ LtStar φ x x := by
  rintro ⟨hx, h⟩
  exact lt_irrefl (φ ⟨x, hx⟩) (h hx)

/-- On `P`, the relation `fun x y : P ↦ φ x ≤ φ y` induced by an ordinal norm `φ` is reflexive. -/
theorem refl_le {P : Set X} (φ : OrdinalNorm.{u, v} P) :
    Std.Refl (fun x y : P ↦ φ x ≤ φ y) :=
  ⟨fun x ↦ le_refl (φ x)⟩

/-- On `P`, the relation `fun x y : P ↦ φ x ≤ φ y` induced by an ordinal norm `φ` is transitive. -/
theorem isTrans_le {P : Set X} (φ : OrdinalNorm.{u, v} P) :
    IsTrans P (fun x y : P ↦ φ x ≤ φ y) :=
  ⟨fun _ _ _ hxy hyz ↦ le_trans hxy hyz⟩

/-- On `P`, the relation `fun x y : P ↦ φ x ≤ φ y` induced by an ordinal norm `φ` is total. -/
theorem total_le {P : Set X} (φ : OrdinalNorm.{u, v} P) :
    Std.Total (fun x y : P ↦ φ x ≤ φ y) :=
  ⟨fun x y ↦ le_total (φ x) (φ y)⟩

/-- On `P`, the strict relation `fun x y : P ↦ φ x < φ y` induced by an ordinal norm `φ` is
well-founded. -/
theorem wellFounded_lt {P : Set X} (φ : OrdinalNorm.{u, v} P) :
    WellFounded (fun x y : P ↦ φ x < φ y) :=
  InvImage.wf φ Ordinal.lt_wf

/-- The extended strict prewellordering `OrdinalNorm.LtStar φ` is well-founded on all of `X`. -/
theorem wellFounded_ltStar {P : Set X} (φ : OrdinalNorm.{u, v} P) :
    WellFounded (LtStar φ) := by
  refine ⟨fun x ↦ ?_⟩
  have haccP : ∀ p : P, Acc (LtStar φ) p.val := by
    intro p
    induction p using (wellFounded_lt φ).induction with
    | h p ih =>
      refine Acc.intro p.val fun y hy ↦ ?_
      rcases hy with ⟨hyP, hlt⟩
      exact ih ⟨y, hyP⟩ (hlt p.property)
  refine Acc.intro x fun y hy ↦ ?_
  exact haccP ⟨y, hy.1⟩

/-- Weak prewellordering `OrdinalNorm.LeStar` is transitive on `X`. -/
theorem leStar_trans {P : Set X} {φ : OrdinalNorm.{u, v} P} {x y z : X}
    (hxy : LeStar φ x y) (hyz : LeStar φ y z) :
    LeStar φ x z := by
  rcases hxy with ⟨hx, hxy'⟩
  rcases hyz with ⟨hy, hyz'⟩
  exact ⟨hx, fun hz ↦ (hxy' hy).trans (hyz' hz)⟩

/-- Strict prewellordering `OrdinalNorm.LtStar` is transitive on `X`. -/
theorem ltStar_trans {P : Set X} {φ : OrdinalNorm.{u, v} P} {x y z : X}
    (hxy : LtStar φ x y) (hyz : LtStar φ y z) :
    LtStar φ x z := by
  rcases hxy with ⟨hx, hxy'⟩
  rcases hyz with ⟨hy, hyz'⟩
  exact ⟨hx, fun hz ↦ (hxy' hy).trans (hyz' hz)⟩

/-- Core boundedness criterion for ordinal norms: if `A ⊆ P` has all norm values strictly below
`α`, and there exists `y : P` with `α ≤ φ y`, then `A` is a proper subset of `P` (`A ⊂ P`). -/
theorem ssubset_of_forall_lt_of_exists_le {P A : Set X} (φ : OrdinalNorm.{u, v} P)
    (hAP : A ⊆ P) {α : Ordinal.{v}}
    (hA : ∀ x (hx : x ∈ P), x ∈ A → φ ⟨x, hx⟩ < α)
    (hφ : ∃ y : P, α ≤ φ y) :
    A ⊂ P := by
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨hAP, ?_⟩
  rintro rfl
  rcases hφ with ⟨⟨y, hyP⟩, hle⟩
  exact not_lt_of_ge hle (hA y hyP hyP)

/-- Boundedness criterion for ordinal norms (initial-segment surjectivity form): if `A ⊆ P` has all
norm values strictly below $\alpha$, $\alpha < l$, and $\varphi$ is surjective onto all ordinals
below $l$ ($\mathrm{Iio}(l) \subseteq \mathrm{range}(\varphi)$), then `A` is a proper subset of
`P` (`A ⊂ P`). -/
theorem ssubset_of_forall_lt_of_surjOn_Iio {P A : Set X} (φ : OrdinalNorm.{u, v} P)
    (hAP : A ⊆ P) {α l : Ordinal.{v}}
    (hA : ∀ x (hx : x ∈ P), x ∈ A → φ ⟨x, hx⟩ < α)
    (hα : α < l) (hsurj : Set.Iio l ⊆ Set.range φ) :
    A ⊂ P := by
  obtain ⟨y, hy⟩ := hsurj hα
  exact ssubset_of_forall_lt_of_exists_le φ hAP hA ⟨y, hy.ge⟩

/-- Boundedness criterion for ordinal norms (unbounded-range form): if `A ⊆ P` has all norm values
strictly below $\alpha$, and the range of $\varphi$ is not bounded above in `Ordinal`, then `A` is
a proper subset of `P` (`A ⊂ P`). -/
theorem ssubset_of_forall_lt_of_not_bddAbove_range {P A : Set X} (φ : OrdinalNorm.{u, v} P)
    (hAP : A ⊆ P) {α : Ordinal.{v}}
    (hA : ∀ x (hx : x ∈ P), x ∈ A → φ ⟨x, hx⟩ < α)
    (hunb : ¬ BddAbove (Set.range φ)) :
    A ⊂ P := by
  rw [not_bddAbove_iff] at hunb
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hunb α
  exact ssubset_of_forall_lt_of_exists_le φ hAP hA ⟨y, hy.le⟩

/-- Subtype form of the boundedness criterion for ordinal norms (initial-segment surjectivity): if
`A : Set P` has `φ x < α` for all `x ∈ A`, $\alpha < l$, and
$\mathrm{Iio}(l) \subseteq \mathrm{range}(\varphi)$, then `A ⊂ Set.univ`. -/
theorem ssubset_univ_of_forall_lt_of_surjOn_Iio {P : Set X} (φ : OrdinalNorm.{u, v} P)
    {A : Set P} {α l : Ordinal.{v}} (hA : ∀ x ∈ A, φ x < α)
    (hα : α < l) (hsurj : Set.Iio l ⊆ Set.range φ) :
    A ⊂ Set.univ := by
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨Set.subset_univ A, ?_⟩
  rintro rfl
  obtain ⟨y, hy⟩ := hsurj hα
  exact (hA y (Set.mem_univ y)).ne hy

/-- Subtype form of the boundedness criterion for ordinal norms (unbounded range): if `A : Set P`
has `φ x < α` for all `x ∈ A` and `¬ BddAbove (Set.range φ)`, then `A ⊂ Set.univ`. -/
theorem ssubset_univ_of_forall_lt_of_not_bddAbove_range {P : Set X} (φ : OrdinalNorm.{u, v} P)
    {A : Set P} {α : Ordinal.{v}} (hA : ∀ x ∈ A, φ x < α)
    (hunb : ¬ BddAbove (Set.range φ)) :
    A ⊂ Set.univ := by
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨Set.subset_univ A, ?_⟩
  rintro rfl
  rw [not_bddAbove_iff] at hunb
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hunb α
  exact not_lt_of_gt hy (hA y (Set.mem_univ y))

/-- Non-constant ordinal norm on the infinite subset `{n : ℕ | n % 2 = 0}` assigning to each even
natural number its ordinal value `(x.1 : Ordinal.{0})`. -/
def evenNatNorm : OrdinalNorm.{0, 0} {n : ℕ | n % 2 = 0} :=
  fun x ↦ (x.val : Ordinal.{0})

/-- Definitional equality unfolding `evenNatNorm`. -/
lemma evenNatNorm_def :
    evenNatNorm = fun x : {n : ℕ | n % 2 = 0} ↦ (x.val : Ordinal.{0}) := rfl

/-- Evaluation formula for `evenNatNorm`. -/
@[simp, grind =] lemma evenNatNorm_apply (x : {n : ℕ | n % 2 = 0}) :
    evenNatNorm x = (x.val : Ordinal.{0}) := rfl

/-- Concrete infinite-carrier witness for `OrdinalNorm.LtStar` on distinct even natural numbers
`0 ≠ 2` in `ℕ`. -/
lemma ltStar_zero_two_evenNatNorm :
    LtStar evenNatNorm 0 2 := by
  have h0 : (0 : ℕ) ∈ {n : ℕ | n % 2 = 0} := rfl
  refine ⟨h0, fun _ ↦ ?_⟩
  simp

/-- Concrete infinite-carrier witness for `OrdinalNorm.LeStar` on distinct even natural numbers
`0 ≠ 2` in `ℕ`. -/
lemma leStar_zero_two_evenNatNorm :
    LeStar evenNatNorm 0 2 :=
  leStar_of_ltStar ltStar_zero_two_evenNatNorm

/-- Concrete infinite-carrier non-tautology witness for `OrdinalNorm.LeStar` on `ℕ`: `2` is not
$\le^*$-below `0` under `OrdinalNorm.evenNatNorm`. -/
lemma not_leStar_two_zero_evenNatNorm :
    ¬ LeStar evenNatNorm 2 0 := by
  rw [leStar_iff_mem_and_not_ltStar]
  exact fun h ↦ h.2 ltStar_zero_two_evenNatNorm

/-- Odd natural numbers do not stand in `OrdinalNorm.LeStar evenNatNorm` to any `y : ℕ`. -/
lemma not_leStar_one_evenNatNorm (y : ℕ) :
    ¬ LeStar evenNatNorm 1 y :=
  not_leStar_of_notMem evenNatNorm (by simp) y

/-- Concrete infinite-carrier non-tautology witness for `OrdinalNorm.LtStar` on `ℕ`: `2` is not
$<^*$-below `0` under `OrdinalNorm.evenNatNorm`. -/
lemma not_ltStar_two_zero_evenNatNorm :
    ¬ LtStar evenNatNorm 2 0 :=
  fun h ↦ not_leStar_two_zero_evenNatNorm (leStar_of_ltStar h)

end OrdinalNorm

/-- Given a pointclass `Γ : Set (Set (X × X))` of binary relations on `X` and a subset `P : Set X`,
an ordinal norm `φ : OrdinalNorm P` is a `Γ`-norm on `P` (`IsGammaNorm Γ P φ`) if both induced
relations `{p : X × X | OrdinalNorm.LeStar φ p.1 p.2}` and
`{p : X × X | OrdinalNorm.LtStar φ p.1 p.2}` belong to `Γ`. -/
def IsGammaNorm (Γ : Set (Set (X × X))) (P : Set X) (φ : OrdinalNorm.{u, v} P) : Prop :=
  {p : X × X | OrdinalNorm.LeStar φ p.1 p.2} ∈ Γ ∧
    {p : X × X | OrdinalNorm.LtStar φ p.1 p.2} ∈ Γ

/-- Definitional equality unfolding `isGammaNorm`. -/
lemma isGammaNorm_def (Γ : Set (Set (X × X))) (P : Set X) (φ : OrdinalNorm.{u, v} P) :
    IsGammaNorm Γ P φ =
      ({p : X × X | OrdinalNorm.LeStar φ p.1 p.2} ∈ Γ ∧
        {p : X × X | OrdinalNorm.LtStar φ p.1 p.2} ∈ Γ) := rfl

/-- Unfolding equivalence for `isGammaNorm`. -/
@[simp, grind =]
lemma isGammaNorm_iff (Γ : Set (Set (X × X))) (P : Set X) (φ : OrdinalNorm.{u, v} P) :
    IsGammaNorm Γ P φ ↔
      {p : X × X | OrdinalNorm.LeStar φ p.1 p.2} ∈ Γ ∧
        {p : X × X | OrdinalNorm.LtStar φ p.1 p.2} ∈ Γ := Iff.rfl

/-- If `φ` is a `Γ`-norm on `P`, then the weak relation `{p | OrdinalNorm.LeStar φ p.1 p.2}`
belongs to `Γ`. -/
lemma IsGammaNorm.leStar_mem {Γ : Set (Set (X × X))} {P : Set X} {φ : OrdinalNorm.{u, v} P}
    (h : IsGammaNorm Γ P φ) :
    {p : X × X | OrdinalNorm.LeStar φ p.1 p.2} ∈ Γ := h.1

/-- If `φ` is a `Γ`-norm on `P`, then the strict relation `{p | OrdinalNorm.LtStar φ p.1 p.2}`
belongs to `Γ`. -/
lemma IsGammaNorm.ltStar_mem {Γ : Set (Set (X × X))} {P : Set X} {φ : OrdinalNorm.{u, v} P}
    (h : IsGammaNorm Γ P φ) :
    {p : X × X | OrdinalNorm.LtStar φ p.1 p.2} ∈ Γ := h.2

/-- Monotonicity of `IsGammaNorm` in the pointclass `Γ`: if `Γ₁ ⊆ Γ₂`, every `Γ₁`-norm on `P` is a
`Γ₂`-norm on `P`. -/
lemma IsGammaNorm.mono {Γ₁ Γ₂ : Set (Set (X × X))} (hΓ : Γ₁ ⊆ Γ₂)
    {P : Set X} {φ : OrdinalNorm.{u, v} P} (h : IsGammaNorm Γ₁ P φ) :
    IsGammaNorm Γ₂ P φ :=
  ⟨hΓ h.1, hΓ h.2⟩

/-- Concrete infinite-carrier witness for `IsGammaNorm` on `ℕ`: `OrdinalNorm.evenNatNorm` on the
set `{n : ℕ | n % 2 = 0}` of even natural numbers is a `Γ`-norm for the nonempty proper pointclass
`{R : Set (ℕ × ℕ) | (0, 2) ∈ R}`. -/
lemma isGammaNorm_evenNatNorm :
    IsGammaNorm {R : Set (ℕ × ℕ) | (0, 2) ∈ R} {n : ℕ | n % 2 = 0} OrdinalNorm.evenNatNorm :=
  ⟨OrdinalNorm.leStar_zero_two_evenNatNorm, OrdinalNorm.ltStar_zero_two_evenNatNorm⟩

/-- Concrete infinite-carrier non-tautology witness for `IsGammaNorm` on `ℕ`: for the nonempty
proper pointclass `{R : Set (ℕ × ℕ) | (1, 1) ∈ R}`, `OrdinalNorm.evenNatNorm` on the nonempty
subset `{n : ℕ | n % 2 = 0}` is not a `Γ`-norm because `1` is odd. -/
lemma not_isGammaNorm_evenNatNorm :
    ¬ IsGammaNorm {R : Set (ℕ × ℕ) | (1, 1) ∈ R} {n : ℕ | n % 2 = 0} OrdinalNorm.evenNatNorm := by
  intro h
  have h1 : (1 : ℕ) % 2 = 0 := h.1.1
  omega

end OrdinalNormsAndPrewellorderings

section MeasurableSelection

variable {X Y : Type*}

/-- For a nonempty-valued multifunction `F : X → Set Y` into an encodable codomain `Y`, every
fiber `F x` contains an element whose code under `Encodable.encode` is a natural number. -/
lemma exists_encode_mem [Encodable Y] (F : X → Set Y)
    (hF : ∀ x : X, (F x).Nonempty) (x : X) :
    ∃ n : ℕ, ∃ y ∈ F x, Encodable.encode y = n :=
  let ⟨y, hy⟩ := hF x
  ⟨Encodable.encode y, y, hy, rfl⟩

/-- Given an encodable codomain `Y` and a nonempty-valued multifunction `F : X → Set Y`,
`encodableSelector F hF x` selects the unique element `y ∈ F x` minimizing `Encodable.encode y`. -/
noncomputable def encodableSelector [Encodable Y] (F : X → Set Y)
    (hF : ∀ x : X, (F x).Nonempty) (x : X) : Y := by
  classical
  exact Classical.choose (Nat.find_spec (exists_encode_mem F hF x))

/-- Definitional equality unfolding `encodableSelector`. -/
lemma encodableSelector_def [Encodable Y] (F : X → Set Y)
    (hF : ∀ x : X, (F x).Nonempty) (x : X) :
    encodableSelector F hF x = by
      classical
      exact Classical.choose (Nat.find_spec (exists_encode_mem F hF x)) := rfl

/-- For every `x : X`, `encodableSelector F hF x` belongs to `F x`. -/
@[simp] lemma encodableSelector_mem [Encodable Y] (F : X → Set Y) (hF : ∀ x : X, (F x).Nonempty)
    (x : X) :
    encodableSelector F hF x ∈ F x := by
  classical
  exact (Classical.choose_spec (Nat.find_spec (exists_encode_mem F hF x))).1

/-- For every `x : X` and `y ∈ F x`,
`Encodable.encode (encodableSelector F hF x) ≤ Encodable.encode y`. -/
lemma encode_encodableSelector_le [Encodable Y] (F : X → Set Y) (hF : ∀ x : X, (F x).Nonempty)
    {x : X} {y : Y} (hy : y ∈ F x) :
    Encodable.encode (encodableSelector F hF x) ≤ Encodable.encode y := by
  classical
  rw [encodableSelector_def, (Classical.choose_spec (Nat.find_spec (exists_encode_mem F hF x))).2]
  exact Nat.find_min' (exists_encode_mem F hF x) ⟨y, hy, rfl⟩

/-- Characterization of `encodableSelector`: `encodableSelector F hF x = y` if and only if
`y ∈ F x` and no `z ∈ F x` has a strictly smaller code than `y`. -/
lemma encodableSelector_eq_iff [Encodable Y] (F : X → Set Y) (hF : ∀ x : X, (F x).Nonempty)
    (x : X) (y : Y) :
    encodableSelector F hF x = y ↔
      y ∈ F x ∧ ∀ z : Y, Encodable.encode z < Encodable.encode y → z ∉ F x := by
  constructor
  · rintro rfl
    refine ⟨encodableSelector_mem F hF x, fun z hlt hzF ↦ ?_⟩
    exact not_le_of_gt hlt (encode_encodableSelector_le F hF hzF)
  · rintro ⟨hyF, hmin⟩
    apply Encodable.encode_injective
    apply le_antisymm
    · exact encode_encodableSelector_le F hF hyF
    · by_contra! hlt
      exact hmin (encodableSelector F hF x) hlt (encodableSelector_mem F hF x)

/-- Explicit formula for the singleton preimage `(encodableSelector F hF) ⁻¹' {y}` as the
intersection of `{x | y ∈ F x}` with the complements `{x | z ∉ F x}` for `encode z < encode y`. -/
lemma preimage_encodableSelector_singleton [Encodable Y] (F : X → Set Y)
    (hF : ∀ x : X, (F x).Nonempty) (y : Y) :
    encodableSelector F hF ⁻¹' {y} =
      {x : X | y ∈ F x} ∩ ⋂ (z : Y) (_ : Encodable.encode z < Encodable.encode y),
        {x : X | z ∉ F x} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, encodableSelector_eq_iff, Set.mem_inter_iff,
    Set.mem_ofPred_eq, Set.mem_iInter]

/-- Concrete witness on `ℕ`: for the upward-closed multifunction `m ↦ {n : ℕ | m ≤ n}`, the
minimum-code selector evaluates to `k` at every `k : ℕ`. -/
@[simp, grind =] lemma encodableSelector_atLeast_nat
    (hF : ∀ m : ℕ, ({n : ℕ | m ≤ n} : Set ℕ).Nonempty) (k : ℕ) :
    encodableSelector (fun m : ℕ ↦ {n : ℕ | m ≤ n}) hF k = k := by
  rw [encodableSelector_eq_iff]
  refine ⟨le_refl k, fun z hlt hkz ↦ ?_⟩
  simp only [Encodable.encode_nat] at hlt
  exact not_le_of_gt hlt hkz

/-- Given a countable codomain `Y` and a nonempty-valued multifunction `F : X → Set Y`,
`canonicalMeasurableSelector F hF` is the canonical selector obtained by choosing the minimum-code
element of `F x` under `Encodable.ofCountable Y`. -/
noncomputable def canonicalMeasurableSelector [Countable Y] (F : X → Set Y)
    (hF : ∀ x : X, (F x).Nonempty) (x : X) : Y :=
  let : Encodable Y := Encodable.ofCountable Y
  encodableSelector F hF x

/-- Definitional equality unfolding `canonicalMeasurableSelector`. -/
lemma canonicalMeasurableSelector_def [Countable Y] (F : X → Set Y)
    (hF : ∀ x : X, (F x).Nonempty) (x : X) :
    canonicalMeasurableSelector F hF x =
      (let : Encodable Y := Encodable.ofCountable Y; encodableSelector F hF x) := rfl

/-- For every `x : X`, `canonicalMeasurableSelector F hF x ∈ F x`. -/
@[simp] lemma canonicalMeasurableSelector_mem [Countable Y] (F : X → Set Y)
    (hF : ∀ x : X, (F x).Nonempty) (x : X) :
    canonicalMeasurableSelector F hF x ∈ F x :=
  let : Encodable Y := Encodable.ofCountable Y
  encodableSelector_mem F hF x

section MeasurableDomain

variable [MeasurableSpace X]

/-- If `{x : X | y ∈ F x}` is measurable for every `y : Y`, then every singleton preimage of
`encodableSelector F hF` is measurable in `X`. -/
lemma measurableSet_preimage_encodableSelector_singleton [Encodable Y] {F : X → Set Y}
    (hF : ∀ x : X, (F x).Nonempty) (hm : ∀ y : Y, MeasurableSet {x : X | y ∈ F x}) (y : Y) :
    MeasurableSet (encodableSelector F hF ⁻¹' {y}) := by
  rw [preimage_encodableSelector_singleton]
  have : Countable Y := Encodable.countable
  refine (hm y).inter (MeasurableSet.iInter fun z ↦ MeasurableSet.iInter fun _ ↦ ?_)
  exact (hm z).compl

section MeasurableCodomain

variable [MeasurableSpace Y]

/-- If `Y` is encodable and `{x : X | y ∈ F x}` is measurable for every `y : Y`, then
`encodableSelector F hF` is measurable. -/
theorem measurable_encodableSelector [Encodable Y] {F : X → Set Y}
    (hF : ∀ x : X, (F x).Nonempty) (hm : ∀ y : Y, MeasurableSet {x : X | y ∈ F x}) :
    Measurable (encodableSelector F hF) := by
  have : Countable Y := Encodable.countable
  intro B _
  have hB : encodableSelector F hF ⁻¹' B = ⋃ y : B, encodableSelector F hF ⁻¹' {y.val} := by
    ext x
    simp
  rw [hB]
  exact MeasurableSet.iUnion fun y ↦
    measurableSet_preimage_encodableSelector_singleton hF hm y.val

/-- If `{x : X | y ∈ F x}` is measurable for every `y : Y`, then
`canonicalMeasurableSelector F hF` is measurable. -/
theorem measurable_canonicalMeasurableSelector [Countable Y] {F : X → Set Y}
    (hF : ∀ x : X, (F x).Nonempty) (hm : ∀ y : Y, MeasurableSet {x : X | y ∈ F x}) :
    Measurable (canonicalMeasurableSelector F hF) :=
  let : Encodable Y := Encodable.ofCountable Y
  measurable_encodableSelector hF hm

/-- Measurable selection for countable codomains via minimum-code minimization: if `Y` is
countable, `F : X → Set Y` is nonempty-valued, and `{x : X | y ∈ F x}` is measurable in `X` for
every `y : Y`, then `F` admits a measurable selector `s : X → Y` with `s x ∈ F x` for all `x`. -/
theorem exists_measurable_selector_of_countable [Countable Y] {F : X → Set Y}
    (hF : ∀ x : X, (F x).Nonempty) (hm : ∀ y : Y, MeasurableSet {x : X | y ∈ F x}) :
    ∃ s : X → Y, Measurable s ∧ ∀ x : X, s x ∈ F x :=
  ⟨canonicalMeasurableSelector F hF,
    measurable_canonicalMeasurableSelector hF hm,
    canonicalMeasurableSelector_mem F hF⟩

end MeasurableCodomain

end MeasurableDomain

end MeasurableSelection

end Descriptive
