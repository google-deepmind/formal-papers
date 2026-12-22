module

public import PaperLib.Logic.Constructive.Omniscience.Conat
public import Mathlib.Basic.IsEmpty.Defs
public import Mathlib.Data.Nat.Notation
public import Mathlib.Logic.Function.Basic

import PaperLib.Meta.Linter.ForbidAxioms

/-!
# Omniscient Types, Searchability, and Constructive Reversals

This module abstracts the constructive searchability of `PaperLib.Conat`
(`PaperLib.Logic.Constructive.Omniscience.Conat`) to general omniscient (`PaperLib.IsOmniscient`)
and searchable (`PaperLib.IsSearchable`, `PaperLib.Searcher`) types, establishes their closure
under surjections, finite types, empty/unit/Boolean types, disjoint unions, `Option`, and finite
products (for searchable types), proves sum-component decidability from omniscient surjections,
and derives the constructive reversals of the injection-surjection principle
(`PaperLib.InjSurjType`), the Cantor-Bernstein-Banaschewski-Brümmer theorem
(`PaperLib.CantorBernsteinBBType`), and the Cantor-Bernstein theorem
(`PaperLib.CantorBernsteinType`) to the law of excluded middle (`PaperLib.ExcludedMiddleProp`).

All theorems and lemmas in this module are proved constructively without `Classical.choice` and
tagged `@[constructive_zf]`.

## Main definitions

* `PaperLib.IsOmniscient`, `PaperLib.Searcher`, `PaperLib.IsSearchable`: constructive omniscience,
  explicit selection functionals, and existential searchability for Boolean predicates.
* `PaperLib.Searcher.ofSurjective`, `PaperLib.Searcher.ofSubsingleton`, `PaperLib.Searcher.punit`,
  `PaperLib.Searcher.bool`, `PaperLib.Searcher.finSucc`, `PaperLib.Searcher.sum`,
  `PaperLib.Searcher.option`, `PaperLib.Searcher.prod`, `PaperLib.Searcher.conat`: canonical
  selection functionals and closure combinators.
* `PaperLib.ExcludedMiddleProp`, `PaperLib.InjSurjType`, `PaperLib.CantorBernsteinBBType`,
  `PaperLib.CantorBernsteinType`: constructive cardinality principles and excluded middle.

## Main results

* `PaperLib.Searcher.isOmniscient`, `PaperLib.IsSearchable.isOmniscient`,
  `PaperLib.isSearchable_iff_nonempty_searcher`, `PaperLib.not_isSearchable_of_isEmpty`:
  structural API linking `Searcher`, `IsSearchable`, and `IsOmniscient`.
* `PaperLib.isOmniscient_of_surjective`, `PaperLib.isOmniscient_fin`,
  `PaperLib.isOmniscient_sum_iff`, `PaperLib.isOmniscient_option_iff`,
  `PaperLib.IsSearchable.prod`, `PaperLib.isSearchable_conat`, `PaperLib.isOmniscient_conat`:
  closure properties of searchability and omniscience.
* `PaperLib.nonempty_or_isEmpty_of_surjective_sum`,
  `PaperLib.nonempty_or_isEmpty_of_surjective_sum_right`: sum-component decidability from
  surjections out of omniscient types.
* `PaperLib.excludedMiddle_of_injSurjType`, `PaperLib.excludedMiddle_of_cantorBernsteinBBType`,
  `PaperLib.excludedMiddle_of_cantorBernsteinType`: constructive reversals to excluded middle.

## References

* M. H. Escardó, *Synthetic topology: of data types and classical spaces*, Electronic Notes in
  Theoretical Computer Science 87 (2004), 21–156. DOI: 10.1016/j.entcs.2004.09.017.
* M. H. Escardó, *Exhaustible sets in higher-type computation*, Logical Methods in Computer
  Science 4(3:3) (2008). DOI: 10.2168/lmcs-4(3:3)2008.
* B. Banaschewski and G. C. L. Brümmer, *Thoughts on the Cantor-Bernstein theorem*, Quaestiones
  Mathematicae 9 (1986), 55–66. DOI: 10.1080/16073606.1986.9632106.
* C. Pradic and C. E. Brown, *Cantor-Bernstein implies Excluded Middle*, arXiv:1904.09193, 2019.
* A. S. Troelstra and D. van Dalen, *Constructivism in Mathematics: An Introduction*, Vol. I,
  North-Holland, 1988. DOI: 10.1016/s0049-237x(09)x7019-9.
-/

public section

namespace PaperLib

section OmniscientDefs

universe u v

/-- A type `α` is *omniscient* if every Boolean predicate `p : α → Bool` either admits a
counterexample `x : α` with `p x = false` or satisfies `p x = true` for all `x : α`. -/
@[expose]
def IsOmniscient (α : Type u) : Prop :=
  ∀ p : α → Bool, (∃ x : α, p x = false) ∨ (∀ x : α, p x = true)

/-- Definitional unfolding of `IsOmniscient`. -/
@[constructive_zf]
theorem isOmniscient_def (α : Type u) :
    IsOmniscient α = ∀ p : α → Bool, (∃ x : α, p x = false) ∨ (∀ x : α, p x = true) :=
  rfl

/-- Logical equivalence unfolding `IsOmniscient`. -/
@[constructive_zf]
theorem isOmniscient_iff {α : Type u} :
    IsOmniscient α ↔ ∀ p : α → Bool, (∃ x : α, p x = false) ∨ (∀ x : α, p x = true) :=
  Iff.rfl

/- Defined as a `Subtype` rather than a `structure` because `linter.structurePropField` forbids
`Prop`-valued structure fields. -/
/-- A *selection functional* (searcher) on `α` is a functional `ε : (α → Bool) → α` such that
whenever `p (ε p) = true`, `p` holds identically on `α`. -/
@[expose]
def Searcher (α : Type u) : Type u :=
  { ε : (α → Bool) → α // ∀ p : α → Bool, p (ε p) = true → ∀ x : α, p x = true }

/-- Definitional unfolding of `Searcher`. -/
@[constructive_zf]
theorem searcher_def (α : Type u) :
    Searcher α =
      { ε : (α → Bool) → α // ∀ p : α → Bool, p (ε p) = true → ∀ x : α, p x = true } :=
  rfl

namespace Searcher

/-- Underlying functional `(α → Bool) → α` of a `Searcher α`. -/
@[expose]
def toFun {α : Type u} (ε : Searcher α) : (α → Bool) → α :=
  ε.val

/-- Definitional unfolding of `Searcher.toFun`. -/
@[constructive_zf]
theorem toFun_def {α : Type u} (ε : Searcher α) : ε.toFun = ε.val :=
  rfl

/-- Function coercion viewing a `Searcher α` as a selection functional `(α → Bool) → α`. -/
instance instCoeFun {α : Type u} : CoeFun (Searcher α) (fun _ ↦ (α → Bool) → α) :=
  ⟨Searcher.toFun⟩

/-- Constructor for `Searcher α` from a functional `ε : (α → Bool) → α` and its selection
specification. -/
@[expose]
def mk {α : Type u} (ε : (α → Bool) → α)
    (hε : ∀ p : α → Bool, p (ε p) = true → ∀ x : α, p x = true) : Searcher α :=
  ⟨ε, hε⟩

/-- Definitional unfolding of `Searcher.mk`. -/
@[constructive_zf]
theorem mk_def {α : Type u} (ε : (α → Bool) → α)
    (hε : ∀ p : α → Bool, p (ε p) = true → ∀ x : α, p x = true) :
    mk ε hε = ⟨ε, hε⟩ :=
  rfl

/-- Function coercion of `Searcher.mk ε hε` reduces to `ε`. -/
@[simp, grind =, constructive_zf]
theorem coe_mk {α : Type u} (ε : (α → Bool) → α)
    (hε : ∀ p : α → Bool, p (ε p) = true → ∀ x : α, p x = true) :
    (mk ε hε : (α → Bool) → α) = ε :=
  rfl

/-- Underlying functional of `Searcher.mk ε hε` reduces to `ε`. -/
@[simp, constructive_zf]
theorem toFun_mk {α : Type u} (ε : (α → Bool) → α)
    (hε : ∀ p : α → Bool, p (ε p) = true → ∀ x : α, p x = true) :
    (mk ε hε).toFun = ε :=
  rfl

/-- Selection specification of a `Searcher α`: if `p (ε p) = true`, then `p x = true` for all
`x : α`. -/
@[constructive_zf]
theorem spec {α : Type u} (ε : Searcher α) (p : α → Bool) (hp : p (ε p) = true) :
    ∀ x : α, p x = true :=
  ε.property p hp

/-- Universal quantification over `α` for `p : α → Bool` reduces to evaluating at `ε p`. -/
@[constructive_zf]
theorem forall_eq_true_iff {α : Type u} (ε : Searcher α) (p : α → Bool) :
    (∀ x : α, p x = true) ↔ p (ε p) = true :=
  ⟨fun h ↦ h (ε p), ε.spec p⟩

/-- Existential falsification over `α` for `p : α → Bool` reduces to evaluating at `ε p`. -/
@[constructive_zf]
theorem exists_eq_false_iff {α : Type u} (ε : Searcher α) (p : α → Bool) :
    (∃ x : α, p x = false) ↔ p (ε p) = false := by
  constructor
  · rintro ⟨x, hx⟩
    cases hs : p (ε p) with
    | false => rfl
    | true =>
      have hcontra : p x = true := ε.spec p hs x
      rw [hx] at hcontra
      cases hcontra
  · intro h
    exact ⟨ε p, h⟩

/-- Function extensionality for `Searcher α`. -/
@[ext, constructive_zf]
theorem ext {α : Type u} {ε₁ ε₂ : Searcher α} (h : ∀ p : α → Bool, ε₁ p = ε₂ p) :
    ε₁ = ε₂ :=
  Subtype.ext (funext h)

attribute [constructive_zf] Searcher.ext_iff

/-- Any type admitting a selection functional is inhabited. -/
@[constructive_zf]
theorem nonempty {α : Type u} (ε : Searcher α) : Nonempty α :=
  ⟨ε (fun _ ↦ true)⟩

/-- Any type admitting a selection functional is omniscient. -/
@[constructive_zf]
theorem isOmniscient {α : Type u} (ε : Searcher α) : IsOmniscient α := by
  intro p
  cases hp : p (ε p) with
  | false => exact Or.inl ⟨ε p, hp⟩
  | true => exact Or.inr (ε.spec p hp)

end Searcher

/-- A type `α` is *searchable* if it admits a selection functional `ε : (α → Bool) → α` such
that `p (ε p) = true` implies `∀ x : α, p x = true` for every `p : α → Bool`. -/
@[expose]
def IsSearchable (α : Type u) : Prop :=
  ∃ ε : (α → Bool) → α, ∀ p : α → Bool, p (ε p) = true → ∀ x : α, p x = true

/-- Definitional unfolding of `IsSearchable`. -/
@[constructive_zf]
theorem isSearchable_def (α : Type u) :
    IsSearchable α =
      ∃ ε : (α → Bool) → α, ∀ p : α → Bool, p (ε p) = true → ∀ x : α, p x = true :=
  rfl

/-- Logical equivalence unfolding `IsSearchable`. -/
@[constructive_zf]
theorem isSearchable_iff {α : Type u} :
    IsSearchable α ↔
      ∃ ε : (α → Bool) → α, ∀ p : α → Bool, p (ε p) = true → ∀ x : α, p x = true :=
  Iff.rfl

/-- A type is searchable iff `Searcher α` is nonempty. -/
@[constructive_zf]
theorem isSearchable_iff_nonempty_searcher (α : Type u) :
    IsSearchable α ↔ Nonempty (Searcher α) :=
  ⟨fun ⟨ε, hε⟩ ↦ ⟨Searcher.mk ε hε⟩, fun ⟨ε⟩ ↦ ⟨ε.toFun, ε.spec⟩⟩

/-- Every searchable type is inhabited. -/
@[constructive_zf]
theorem IsSearchable.nonempty {α : Type u} (h : IsSearchable α) : Nonempty α := by
  rcases h with ⟨ε, _⟩
  exact ⟨ε (fun _ ↦ true)⟩

/-- Every searchable type is omniscient. -/
@[constructive_zf]
theorem IsSearchable.isOmniscient {α : Type u} (h : IsSearchable α) : IsOmniscient α := by
  rcases h with ⟨ε, hε⟩
  exact (Searcher.mk ε hε).isOmniscient

/-- No empty type is searchable. -/
@[constructive_zf]
theorem not_isSearchable_of_isEmpty {α : Type u} [IsEmpty α] : ¬ IsSearchable α := by
  intro h
  rcases h.nonempty with ⟨x⟩
  exact IsEmpty.false x

end OmniscientDefs

section Closure

universe u v

/-- Pushforward of a `Searcher α` along a surjection `f : α → β`. -/
@[expose]
def Searcher.ofSurjective {α : Type u} {β : Type v} (ε : Searcher α) (f : α → β)
    (hf : Function.Surjective f) : Searcher β :=
  Searcher.mk (fun q ↦ f (ε (q ∘ f))) fun q hq y ↦ by
    obtain ⟨x, rfl⟩ := hf y
    exact ε.spec (q ∘ f) hq x

/-- Evaluation of `Searcher.ofSurjective`. -/
@[simp, grind =, constructive_zf]
theorem Searcher.ofSurjective_apply {α : Type u} {β : Type v} (ε : Searcher α) (f : α → β)
    (hf : Function.Surjective f) (q : β → Bool) :
    ε.ofSurjective f hf q = f (ε (q ∘ f)) :=
  rfl

/-- Searchability is preserved under surjections. -/
@[constructive_zf]
theorem IsSearchable.of_surjective {α : Type u} {β : Type v} {f : α → β}
    (hf : Function.Surjective f) (hα : IsSearchable α) : IsSearchable β := by
  rcases hα with ⟨ε, hε⟩
  exact ⟨(Searcher.mk ε hε).ofSurjective f hf, ((Searcher.mk ε hε).ofSurjective f hf).spec⟩

/-- Omniscience is preserved under surjections. -/
@[constructive_zf]
theorem isOmniscient_of_surjective {α : Type u} {β : Type v} {f : α → β}
    (hf : Function.Surjective f) (hα : IsOmniscient α) : IsOmniscient β := by
  intro q
  cases hα (q ∘ f) with
  | inl hex =>
    rcases hex with ⟨x, hx⟩
    exact Or.inl ⟨f x, hx⟩
  | inr hall =>
    refine Or.inr fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hf y
    exact hall x

/-- Dot-notation alias for `isOmniscient_of_surjective`. -/
@[constructive_zf]
theorem IsOmniscient.of_surjective {α : Type u} {β : Type v} {f : α → β}
    (hα : IsOmniscient α) (hf : Function.Surjective f) : IsOmniscient β :=
  isOmniscient_of_surjective hf hα

/-- Any empty type is vacuously omniscient. -/
@[constructive_zf]
theorem isOmniscient_of_isEmpty {α : Type u} [IsEmpty α] : IsOmniscient α :=
  fun _ ↦ Or.inr fun x ↦ False.elim (IsEmpty.false x)

/-- Universe-polymorphic empty type `PEmpty` is omniscient. -/
@[constructive_zf]
theorem isOmniscient_pempty : IsOmniscient PEmpty.{u + 1} :=
  isOmniscient_of_isEmpty

/-- A subsingleton type with a distinguished inhabitant admits a constant `Searcher`. -/
@[expose]
def Searcher.ofSubsingleton {α : Type u} [Subsingleton α] (x₀ : α) : Searcher α :=
  Searcher.mk (fun _ ↦ x₀) fun _ hp x ↦ by
    rw [Subsingleton.elim x x₀, hp]

/-- Evaluation of `Searcher.ofSubsingleton`. -/
@[simp, grind =, constructive_zf]
theorem Searcher.ofSubsingleton_apply {α : Type u} [Subsingleton α] (x₀ : α) (p : α → Bool) :
    Searcher.ofSubsingleton x₀ p = x₀ :=
  rfl

/-- Any inhabited subsingleton type is omniscient. -/
@[constructive_zf]
theorem isOmniscient_of_subsingleton {α : Type u} [Subsingleton α] [h : Nonempty α] :
    IsOmniscient α := by
  rcases h with ⟨x₀⟩
  exact (Searcher.ofSubsingleton x₀).isOmniscient

/-- Canonical selection functional on `PUnit`. -/
@[expose]
def Searcher.punit : Searcher PUnit.{u + 1} :=
  Searcher.ofSubsingleton PUnit.unit

/-- `PUnit` is searchable. -/
@[constructive_zf]
theorem isSearchable_punit : IsSearchable PUnit.{u + 1} :=
  ⟨Searcher.punit.toFun, Searcher.punit.spec⟩

/-- `PUnit` is omniscient. -/
@[constructive_zf]
theorem isOmniscient_punit : IsOmniscient PUnit.{u + 1} :=
  isSearchable_punit.isOmniscient

/-- Canonical selection functional on `Bool`: tests `false` first and otherwise selects `true`. -/
@[expose]
def Searcher.bool : Searcher Bool :=
  Searcher.mk (fun p ↦ match p false with | false => false | true => true) fun p hp x ↦ by
    cases hf : p false with
    | false => simp [hf] at hp
    | true =>
      have ht : p true = true := by
        simpa [hf] using hp
      cases x with
      | false => exact hf
      | true => exact ht

/-- Evaluation of `Searcher.bool`. -/
@[simp, grind =, constructive_zf]
theorem Searcher.bool_apply (p : Bool → Bool) :
    Searcher.bool p = match p false with | false => false | true => true :=
  rfl

/-- `Bool` is searchable. -/
@[constructive_zf]
theorem isSearchable_bool : IsSearchable Bool :=
  ⟨Searcher.bool.toFun, Searcher.bool.spec⟩

/-- `Bool` is omniscient. -/
@[constructive_zf]
theorem isOmniscient_bool : IsOmniscient Bool :=
  isSearchable_bool.isOmniscient

/-- Inductive selection functional on every nonempty standard finite type `Fin (n + 1)`. -/
@[expose]
def Searcher.finSucc : (n : ℕ) → Searcher (Fin (n + 1))
  | 0 =>
    Searcher.mk (fun _ ↦ ⟨0, Nat.zero_lt_one⟩) fun _ hp x ↦ by
      cases x with
      | mk v hv =>
        obtain rfl : v = 0 := Nat.lt_one_iff.mp hv
        exact hp
  | k + 1 =>
    let ih := Searcher.finSucc k
    let last : Fin (k + 2) := ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
    let cast : Fin (k + 1) → Fin (k + 2) := fun i ↦ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    Searcher.mk
      (fun p ↦ match p last with | false => last | true => cast (ih (p ∘ cast)))
      fun p hp j ↦ by
        cases hlast : p last with
        | false => simp [hlast] at hp
        | true =>
          have hprev : p (cast (ih (p ∘ cast))) = true := by
            simpa [hlast] using hp
          have hall : ∀ i : Fin (k + 1), p (cast i) = true := ih.spec (p ∘ cast) hprev
          cases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp j.isLt) with
          | inl heq =>
            have hj : j = last := Fin.ext heq
            rw [hj, hlast]
          | inr hlt =>
            have hj : j = cast ⟨j.val, hlt⟩ := Fin.ext rfl
            rw [hj]
            exact hall ⟨j.val, hlt⟩

/-- Every nonempty standard finite type `Fin (n + 1)` is searchable. -/
@[constructive_zf]
theorem isSearchable_fin_succ (n : ℕ) : IsSearchable (Fin (n + 1)) :=
  ⟨(Searcher.finSucc n).toFun, (Searcher.finSucc n).spec⟩

/-- Every standard finite type `Fin n` is omniscient. -/
@[constructive_zf]
theorem isOmniscient_fin (n : ℕ) : IsOmniscient (Fin n) := by
  cases n with
  | zero => exact isOmniscient_of_isEmpty
  | succ k => exact (isSearchable_fin_succ k).isOmniscient

/-- Any type admitting a surjection from some `Fin n` (for `n : ℕ`) is omniscient. -/
@[constructive_zf]
theorem isOmniscient_of_exists_surjective_fin {α : Type u}
    (h : ∃ (n : ℕ) (f : Fin n → α), Function.Surjective f) : IsOmniscient α := by
  rcases h with ⟨n, _, hf⟩
  exact isOmniscient_of_surjective hf (isOmniscient_fin n)

/-- Disjoint union of two selection functionals on `α` and `β`. -/
@[expose]
def Searcher.sum {α : Type u} {β : Type v} (εα : Searcher α) (εβ : Searcher β) :
    Searcher (α ⊕ β) :=
  Searcher.mk
    (fun p ↦ match p (Sum.inl (εα (p ∘ Sum.inl))) with
      | false => Sum.inl (εα (p ∘ Sum.inl))
      | true => Sum.inr (εβ (p ∘ Sum.inr)))
    fun p hp z ↦ by
      cases ha : p (Sum.inl (εα (p ∘ Sum.inl))) with
      | false => simp [ha] at hp
      | true =>
        have hb : p (Sum.inr (εβ (p ∘ Sum.inr))) = true := by
          simpa [ha] using hp
        cases z with
        | inl a => exact εα.spec (p ∘ Sum.inl) ha a
        | inr b => exact εβ.spec (p ∘ Sum.inr) hb b

/-- Disjoint unions of searchable types are searchable. -/
@[constructive_zf]
theorem IsSearchable.sum {α : Type u} {β : Type v} (hα : IsSearchable α) (hβ : IsSearchable β) :
    IsSearchable (α ⊕ β) := by
  rcases hα with ⟨εα, hεα⟩
  rcases hβ with ⟨εβ, hεβ⟩
  exact ⟨((Searcher.mk εα hεα).sum (Searcher.mk εβ hεβ)).toFun,
    ((Searcher.mk εα hεα).sum (Searcher.mk εβ hεβ)).spec⟩

/-- Omniscience of `α ⊕ β` characterizes joint omniscience of `α` and `β`. -/
@[simp, constructive_zf]
theorem isOmniscient_sum_iff {α : Type u} {β : Type v} :
    IsOmniscient (α ⊕ β) ↔ IsOmniscient α ∧ IsOmniscient β := by
  constructor
  · intro hsum
    refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
    · cases hsum (Sum.elim p (fun _ ↦ true)) with
      | inl hex =>
        rcases hex with ⟨z, hz⟩
        cases z with
        | inl a => exact Or.inl ⟨a, hz⟩
        | inr b =>
          change true = false at hz
          cases hz
      | inr hall => exact Or.inr fun a ↦ hall (Sum.inl a)
    · cases hsum (Sum.elim (fun _ ↦ true) p) with
      | inl hex =>
        rcases hex with ⟨z, hz⟩
        cases z with
        | inl a =>
          change true = false at hz
          cases hz
        | inr b => exact Or.inl ⟨b, hz⟩
      | inr hall => exact Or.inr fun b ↦ hall (Sum.inr b)
  · rintro ⟨hα, hβ⟩ p
    cases hα (p ∘ Sum.inl) with
    | inl hex =>
      rcases hex with ⟨a, ha⟩
      exact Or.inl ⟨Sum.inl a, ha⟩
    | inr hallA =>
      cases hβ (p ∘ Sum.inr) with
      | inl hex =>
        rcases hex with ⟨b, hb⟩
        exact Or.inl ⟨Sum.inr b, hb⟩
      | inr hallB =>
        refine Or.inr fun z ↦ ?_
        cases z with
        | inl a => exact hallA a
        | inr b => exact hallB b

/-- Disjoint unions of omniscient types are omniscient. -/
@[constructive_zf]
theorem IsOmniscient.sum {α : Type u} {β : Type v} (hα : IsOmniscient α) (hβ : IsOmniscient β) :
    IsOmniscient (α ⊕ β) :=
  isOmniscient_sum_iff.mpr ⟨hα, hβ⟩

/-- Selection functional on `Option α` lifted from a `Searcher α`. -/
@[expose]
def Searcher.option {α : Type u} (ε : Searcher α) : Searcher (Option α) :=
  Searcher.mk
    (fun p ↦ match p none with
      | false => none
      | true => some (ε (p ∘ some)))
    fun p hp x ↦ by
      cases h0 : p none with
      | false => simp [h0] at hp
      | true =>
        have h1 : p (some (ε (p ∘ some))) = true := by
          simpa [h0] using hp
        cases x with
        | none => exact h0
        | some a => exact ε.spec (p ∘ some) h1 a

/-- `Option α` is searchable whenever `α` is searchable. -/
@[constructive_zf]
theorem IsSearchable.option {α : Type u} (hα : IsSearchable α) : IsSearchable (Option α) := by
  rcases hα with ⟨ε, hε⟩
  exact ⟨(Searcher.mk ε hε).option.toFun, (Searcher.mk ε hε).option.spec⟩

/-- Omniscience of `Option α` is constructively equivalent to omniscience of `α`. -/
@[simp, constructive_zf]
theorem isOmniscient_option_iff {α : Type u} :
    IsOmniscient (Option α) ↔ IsOmniscient α := by
  constructor
  · intro hopt p
    cases hopt (Option.elim · true p) with
    | inl hex =>
      rcases hex with ⟨x, hx⟩
      cases x with
      | none =>
        change true = false at hx
        cases hx
      | some a => exact Or.inl ⟨a, hx⟩
    | inr hall => exact Or.inr fun a ↦ hall (some a)
  · intro hα p
    cases h0 : p none with
    | false => exact Or.inl ⟨none, h0⟩
    | true =>
      cases hα (p ∘ some) with
      | inl hex =>
        rcases hex with ⟨a, ha⟩
        exact Or.inl ⟨some a, ha⟩
      | inr hall =>
        refine Or.inr fun x ↦ ?_
        cases x with
        | none => exact h0
        | some a => exact hall a

/-- `Option α` is omniscient whenever `α` is omniscient. -/
@[constructive_zf]
theorem IsOmniscient.option {α : Type u} (hα : IsOmniscient α) : IsOmniscient (Option α) :=
  isOmniscient_option_iff.mpr hα

/-- Escardó's binary product of selection functionals on `α × β`. -/
@[expose]
def Searcher.prod {α : Type u} {β : Type v} (εα : Searcher α) (εβ : Searcher β) :
    Searcher (α × β) :=
  Searcher.mk
    (fun p ↦
      let a₀ := εα (fun a ↦ p (a, εβ (fun b ↦ p (a, b))))
      (a₀, εβ (fun b ↦ p (a₀, b))))
    fun p hp z ↦ by
      have hallA : ∀ a : α, p (a, εβ (fun b ↦ p (a, b))) = true :=
        εα.spec (fun a ↦ p (a, εβ (fun b ↦ p (a, b)))) hp
      exact εβ.spec (fun b ↦ p (z.1, b)) (hallA z.1) z.2

/-- Binary products of searchable types are searchable. -/
@[constructive_zf]
theorem IsSearchable.prod {α : Type u} {β : Type v} (hα : IsSearchable α) (hβ : IsSearchable β) :
    IsSearchable (α × β) := by
  rcases hα with ⟨εα, hεα⟩
  rcases hβ with ⟨εβ, hεβ⟩
  exact ⟨((Searcher.mk εα hεα).prod (Searcher.mk εβ hεβ)).toFun,
    ((Searcher.mk εα hεα).prod (Searcher.mk εβ hεβ)).spec⟩

/-- Canonical selection functional on `Conat` via `Conat.select`. -/
@[expose]
def Searcher.conat : Searcher Conat :=
  Searcher.mk Conat.select Conat.select_spec

/-- Evaluation of `Searcher.conat` reduces to `Conat.select`. -/
@[simp, grind =, constructive_zf]
theorem Searcher.conat_apply (Q : Conat → Bool) : Searcher.conat Q = Conat.select Q :=
  rfl

/-- `Conat` is constructively searchable. -/
@[constructive_zf]
theorem isSearchable_conat : IsSearchable Conat :=
  ⟨Searcher.conat.toFun, Searcher.conat.spec⟩

/-- `Conat` is constructively omniscient. -/
@[constructive_zf]
theorem isOmniscient_conat : IsOmniscient Conat :=
  Conat.isOmniscient

end Closure

section SumDecidability

universe u v w

/-- If `O` is omniscient and surjects onto `A ⊕ B`, then the left summand `A` is constructively
either inhabited (`Nonempty A`) or empty (`IsEmpty A`). -/
@[constructive_zf]
theorem nonempty_or_isEmpty_of_surjective_sum {O : Type u} {A : Type v} {B : Type w}
    (hO : IsOmniscient O) {f : O → A ⊕ B} (hf : Function.Surjective f) :
    Nonempty A ∨ IsEmpty A := by
  let p : O → Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true) ∘ f
  cases hO p with
  | inl hex =>
    rcases hex with ⟨x, hx⟩
    cases hfx : f x with
    | inl a => exact Or.inl ⟨a⟩
    | inr b =>
      have htrue : p x = true := congrArg (Sum.elim (fun _ ↦ false) (fun _ ↦ true)) hfx
      rw [hx] at htrue
      cases htrue
  | inr hall =>
    refine Or.inr ⟨fun a ↦ ?_⟩
    obtain ⟨x, hx⟩ := hf (Sum.inl a)
    have h1 : p x = true := hall x
    have h2 : p x = false := congrArg (Sum.elim (fun _ ↦ false) (fun _ ↦ true)) hx
    rw [h2] at h1
    cases h1

/-- Symmetric sum-component decidability: if `O` is omniscient and surjects onto `A ⊕ B`, then
the right summand `B` is constructively either inhabited (`Nonempty B`) or empty (`IsEmpty B`). -/
@[constructive_zf]
theorem nonempty_or_isEmpty_of_surjective_sum_right {O : Type u} {A : Type v} {B : Type w}
    (hO : IsOmniscient O) {f : O → A ⊕ B} (hf : Function.Surjective f) :
    Nonempty B ∨ IsEmpty B := by
  refine nonempty_or_isEmpty_of_surjective_sum (B := A) hO (f := Sum.swap ∘ f) ?_
  intro z
  cases z with
  | inl b =>
    obtain ⟨x, hx⟩ := hf (Sum.inr b)
    exact ⟨x, by simp [hx]⟩
  | inr a =>
    obtain ⟨x, hx⟩ := hf (Sum.inl a)
    exact ⟨x, by simp [hx]⟩

end SumDecidability

section Reversals

/-- The propositional law of excluded middle (`EM`): every proposition `P` satisfies `P ∨ ¬ P`. -/
@[expose]
def ExcludedMiddleProp : Prop :=
  ∀ P : Prop, P ∨ ¬ P

/-- Definitional unfolding of `ExcludedMiddleProp`. -/
@[constructive_zf]
theorem excludedMiddleProp_def :
    ExcludedMiddleProp = ∀ P : Prop, P ∨ ¬ P :=
  rfl

/-- Logical equivalence unfolding `ExcludedMiddleProp`. -/
@[constructive_zf]
theorem excludedMiddleProp_iff :
    ExcludedMiddleProp ↔ ∀ P : Prop, P ∨ ¬ P :=
  Iff.rfl

/-- The injection-surjection principle at universes `u` and `v`: every injection from a nonempty
type `A : Type u` into `B : Type v` admits a surjection `B → A`. -/
@[expose]
def InjSurjType.{u, v} : Prop :=
  ∀ (A : Type u) (B : Type v),
    Nonempty A → (∃ f : A → B, Function.Injective f) → ∃ g : B → A, Function.Surjective g

/-- Definitional unfolding of `InjSurjType`. -/
@[constructive_zf]
theorem injSurjType_def.{u, v} :
    InjSurjType.{u, v} =
      ∀ (A : Type u) (B : Type v),
        Nonempty A → (∃ f : A → B, Function.Injective f) → ∃ g : B → A, Function.Surjective g :=
  rfl

/-- Logical equivalence unfolding `InjSurjType`. -/
@[constructive_zf]
theorem injSurjType_iff.{u, v} :
    InjSurjType.{u, v} ↔
      ∀ (A : Type u) (B : Type v),
        Nonempty A → (∃ f : A → B, Function.Injective f) → ∃ g : B → A, Function.Surjective g :=
  Iff.rfl

/-- The Cantor-Bernstein-Banaschewski-Brümmer (`CBBB`) principle at universes `u` and `v`:
given injections `f : A → B` and `g : B → A`, there exists a bijection `h : A → B` whose graph
is piecewise induced by `f` and `g⁻¹` (`h x = f x ∨ g (h x) = x` for all `x : A`). -/
@[expose]
def CantorBernsteinBBType.{u, v} : Prop :=
  ∀ (A : Type u) (B : Type v) (f : A → B) (g : B → A),
    Function.Injective f → Function.Injective g →
      ∃ h : A → B, Function.Bijective h ∧ ∀ x : A, h x = f x ∨ g (h x) = x

/-- Definitional unfolding of `CantorBernsteinBBType`. -/
@[constructive_zf]
theorem cantorBernsteinBBType_def.{u, v} :
    CantorBernsteinBBType.{u, v} =
      ∀ (A : Type u) (B : Type v) (f : A → B) (g : B → A),
        Function.Injective f → Function.Injective g →
          ∃ h : A → B, Function.Bijective h ∧ ∀ x : A, h x = f x ∨ g (h x) = x :=
  rfl

/-- Logical equivalence unfolding `CantorBernsteinBBType`. -/
@[constructive_zf]
theorem cantorBernsteinBBType_iff.{u, v} :
    CantorBernsteinBBType.{u, v} ↔
      ∀ (A : Type u) (B : Type v) (f : A → B) (g : B → A),
        Function.Injective f → Function.Injective g →
          ∃ h : A → B, Function.Bijective h ∧ ∀ x : A, h x = f x ∨ g (h x) = x :=
  Iff.rfl

/-- The Cantor-Bernstein (`CB`) theorem at universes `u` and `v`: given injections `f : A → B`
and `g : B → A`, there exists a bijection `h : A → B`. -/
@[expose]
def CantorBernsteinType.{u, v} : Prop :=
  ∀ (A : Type u) (B : Type v) (f : A → B) (g : B → A),
    Function.Injective f → Function.Injective g → ∃ h : A → B, Function.Bijective h

/-- Definitional unfolding of `CantorBernsteinType`. -/
@[constructive_zf]
theorem cantorBernsteinType_def.{u, v} :
    CantorBernsteinType.{u, v} =
      ∀ (A : Type u) (B : Type v) (f : A → B) (g : B → A),
        Function.Injective f → Function.Injective g → ∃ h : A → B, Function.Bijective h :=
  rfl

/-- Logical equivalence unfolding `CantorBernsteinType`. -/
@[constructive_zf]
theorem cantorBernsteinType_iff.{u, v} :
    CantorBernsteinType.{u, v} ↔
      ∀ (A : Type u) (B : Type v) (f : A → B) (g : B → A),
        Function.Injective f → Function.Injective g → ∃ h : A → B, Function.Bijective h :=
  Iff.rfl

@[constructive_zf]
private theorem subtypePUnit_eq.{u} {P : Prop}
    (a b : Subtype (Function.const PUnit.{u + 1} P)) : a = b := by
  cases a with
  | mk u₁ _ =>
    cases b with
    | mk u₂ _ =>
      cases u₁
      cases u₂
      rfl

/-- Constructive equivalence between `Nonempty` vs `IsEmpty` of
`Subtype (Function.const PUnit P)` and `P ∨ ¬ P`. -/
@[constructive_zf]
private theorem excludedMiddle_of_subsingleton_decidable.{u} {P : Prop} :
    (Nonempty (Subtype (Function.const PUnit.{u + 1} P)) ∨
        IsEmpty (Subtype (Function.const PUnit.{u + 1} P))) →
      P ∨ ¬ P := by
  intro h
  cases h with
  | inl hne =>
    rcases hne with ⟨⟨_, hp⟩⟩
    exact Or.inl hp
  | inr hem =>
    exact Or.inr fun hp ↦ hem.false ⟨PUnit.unit, hp⟩

/-- The injection-surjection principle at any universe pair `(u, v)` constructively implies the
law of excluded middle. -/
@[constructive_zf]
theorem excludedMiddle_of_injSurjType.{u, v} (h : InjSurjType.{u, v}) : ExcludedMiddleProp := by
  intro P
  let A : Type u := Subtype (Function.const PUnit.{u + 1} P)
  let X : Type u := A ⊕ PUnit.{u + 1}
  let Y : Type v := ULift.{v} Bool
  let f : X → Y := Sum.elim (fun _ ↦ ULift.up false) (fun _ ↦ ULift.up true)
  have hf : Function.Injective f := by
    intro x₁ x₂ hx
    cases x₁ with
    | inl a₁ =>
      cases x₂ with
      | inl a₂ => exact congrArg Sum.inl (subtypePUnit_eq a₁ a₂)
      | inr u₂ =>
        have hbf : false = true := congrArg ULift.down hx
        cases hbf
    | inr u₁ =>
      cases x₂ with
      | inl a₂ =>
        have hbt : true = false := congrArg ULift.down hx
        cases hbt
      | inr u₂ =>
        cases u₁
        cases u₂
        rfl
  obtain ⟨g, hg⟩ := h X Y ⟨Sum.inr PUnit.unit⟩ ⟨f, hf⟩
  have hY : IsOmniscient Y :=
    isOmniscient_of_surjective (f := ULift.up) (fun ⟨b⟩ ↦ ⟨b, rfl⟩) isOmniscient_bool
  exact excludedMiddle_of_subsingleton_decidable (nonempty_or_isEmpty_of_surjective_sum hY hg)

/-- Cantor-Bernstein-Banaschewski-Brümmer (`CBBB`) at any universe pair `(u, v)` constructively
implies the law of excluded middle. -/
@[constructive_zf]
theorem excludedMiddle_of_cantorBernsteinBBType.{u, v} (h : CantorBernsteinBBType.{u, v}) :
    ExcludedMiddleProp := by
  intro P
  let A : Type v := Subtype (Function.const PUnit.{v + 1} P)
  let X : Type u := ULift.{u} ℕ
  let Y : Type v := A ⊕ ULift.{v} ℕ
  let f : X → Y := fun ⟨n⟩ ↦ Sum.inr (ULift.up n)
  let g : Y → X := Sum.elim (fun _ ↦ ULift.up 0) (fun ⟨n⟩ ↦ ULift.up (n + 1))
  have hf : Function.Injective f := by
    intro ⟨m⟩ ⟨n⟩ hmn
    have hup : ULift.up.{v} m = ULift.up.{v} n := Sum.inr.inj hmn
    exact congrArg (ULift.up ∘ ULift.down) hup
  have hg : Function.Injective g := by
    intro y₁ y₂ hy
    cases y₁ with
    | inl a₁ =>
      cases y₂ with
      | inl a₂ => exact congrArg Sum.inl (subtypePUnit_eq a₁ a₂)
      | inr n₂ =>
        cases n₂ with
        | up k =>
          have h0 : (0 : ℕ) = k + 1 := congrArg ULift.down hy
          cases h0
    | inr n₁ =>
      cases n₁ with
      | up k₁ =>
        cases y₂ with
        | inl a₂ =>
          have h0 : k₁ + 1 = 0 := congrArg ULift.down hy
          cases h0
        | inr n₂ =>
          cases n₂ with
          | up k₂ =>
            have hk : k₁ + 1 = k₂ + 1 := congrArg ULift.down hy
            exact congrArg (Sum.inr ∘ ULift.up) (Nat.succ.inj hk)
  obtain ⟨k, hkbij, hkgraph⟩ := h X Y f g hf hg
  cases hk0 : k (ULift.up 0) with
  | inl a => exact Or.inl a.property
  | inr n =>
    refine Or.inr fun hp ↦ ?_
    let a₀ : A := ⟨PUnit.unit, hp⟩
    obtain ⟨m, hm⟩ := hkbij.2 (Sum.inl a₀)
    cases hkgraph m with
    | inl hmf =>
      rw [hm] at hmf
      cases m with
      | up m' => cases hmf
    | inr hmg =>
      rw [hm] at hmg
      have hm0 : m = ULift.up 0 := hmg.symm
      rw [hm0, hk0] at hm
      cases hm

/-- The Cantor-Bernstein theorem (`CB`) at any universe pair `(u, v)` constructively implies
the law of excluded middle via `Conat`. -/
@[constructive_zf]
theorem excludedMiddle_of_cantorBernsteinType.{u, v} (h : CantorBernsteinType.{u, v}) :
    ExcludedMiddleProp := by
  intro P
  let A : Type v := Subtype (Function.const PUnit.{v + 1} P)
  let X : Type u := ULift.{u} Conat
  let Y : Type v := A ⊕ ULift.{v} Conat
  let f : X → Y := fun ⟨p⟩ ↦ Sum.inr (ULift.up p)
  let g : Y → X := Sum.elim (fun _ ↦ ULift.up Conat.zero) (fun ⟨p⟩ ↦ ULift.up (Conat.succ p))
  have hf : Function.Injective f := by
    intro ⟨p⟩ ⟨q⟩ hpq
    have hup : ULift.up.{v} p = ULift.up.{v} q := Sum.inr.inj hpq
    exact congrArg (ULift.up ∘ ULift.down) hup
  have hg : Function.Injective g := by
    intro y₁ y₂ hy
    cases y₁ with
    | inl a₁ =>
      cases y₂ with
      | inl a₂ => exact congrArg Sum.inl (subtypePUnit_eq a₁ a₂)
      | inr q₂ =>
        cases q₂ with
        | up q =>
          have h0 : Conat.zero = Conat.succ q := congrArg ULift.down hy
          exact False.elim (Conat.succ_ne_zero q h0.symm)
    | inr p₁ =>
      cases p₁ with
      | up p =>
        cases y₂ with
        | inl a₂ =>
          have h0 : Conat.succ p = Conat.zero := congrArg ULift.down hy
          exact False.elim (Conat.succ_ne_zero p h0)
        | inr q₂ =>
          cases q₂ with
          | up q =>
            have hs : Conat.succ p = Conat.succ q := congrArg ULift.down hy
            exact congrArg (Sum.inr ∘ ULift.up) (Conat.succ_injective hs)
  obtain ⟨k, hkbij⟩ := h X Y f g hf hg
  have hX : IsOmniscient X :=
    isOmniscient_of_surjective (f := ULift.up) (fun ⟨p⟩ ↦ ⟨p, rfl⟩) isOmniscient_conat
  exact excludedMiddle_of_subsingleton_decidable
    (nonempty_or_isEmpty_of_surjective_sum hX hkbij.2)

end Reversals

section Witnesses

/-- Positive finite omniscience witness: `Fin 2` is omniscient. -/
@[constructive_zf]
theorem isOmniscient_fin_two : IsOmniscient (Fin 2) :=
  isOmniscient_fin 2

/-- Separation witness between omniscience and searchability: `PEmpty` is omniscient yet not
searchable. -/
@[constructive_zf]
theorem not_isSearchable_pempty : IsOmniscient PEmpty ∧ ¬ IsSearchable PEmpty :=
  ⟨isOmniscient_pempty, not_isSearchable_of_isEmpty⟩

/-- Constructive transfer witness: `Conat` surjects onto `Bool` via evaluation at `0`, yielding an
alternative proof that `Bool` is omniscient. -/
@[constructive_zf]
theorem isOmniscient_bool_of_conat :
    let e : Conat → Bool := fun p ↦ p 0
    Function.Surjective e ∧ IsOmniscient Bool := by
  intro e
  have he : Function.Surjective e := by
    intro b
    cases b with
    | false => exact ⟨Conat.zero, Conat.zero_apply 0⟩
    | true => exact ⟨Conat.omega, Conat.omega_apply 0⟩
  exact ⟨he, isOmniscient_of_surjective he isOmniscient_conat⟩

/-- Concrete sum-component decidability witness on `Conat`: a constructive surjection
`Conat → Bool ⊕ PUnit` decides `Nonempty Bool ∨ IsEmpty Bool` via
`nonempty_or_isEmpty_of_surjective_sum`. -/
@[constructive_zf]
private theorem conat_sum_decidable_witness :
    let e : Conat → Bool ⊕ PUnit := fun p ↦
      match p 0, p 1 with
      | false, _ => Sum.inl false
      | true, false => Sum.inl true
      | true, true => Sum.inr PUnit.unit
    Function.Surjective e ∧ (Nonempty Bool ∨ IsEmpty Bool) := by
  intro e
  have he : Function.Surjective e := by
    intro z
    cases z with
    | inl b =>
      cases b with
      | false => exact ⟨Conat.ofNat 0, rfl⟩
      | true => exact ⟨Conat.ofNat 1, rfl⟩
    | inr u =>
      cases u
      exact ⟨Conat.omega, rfl⟩
  exact ⟨he, nonempty_or_isEmpty_of_surjective_sum isOmniscient_conat he⟩

end Witnesses

end PaperLib
