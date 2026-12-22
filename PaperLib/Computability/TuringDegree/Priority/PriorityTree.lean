module

public import Mathlib.Computability.Partrec
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.UpperLower.Basic

/-!
# Priority Trees, Strict Left-of Ordering, and the True Path

Infinite-injury ($\mathbf{0}''$) and higher-level priority constructions organize strategy guesses
along the tree of finite outcome words `List Λ` over an ordered outcome alphabet `Λ`: proper prefix
extension (`α <+: β ∧ α ≠ β`) preserves `α`'s work, whereas visiting a stage path strictly to the
left of `α` (`StrictLeftOf`) initializes `α`.

## Main declarations

- `PaperLib.Priority.PrefixComparable`, `PaperLib.Priority.StrictLeftOf`: prefix comparability
  and strict left-of ordering on `List Λ`, strict partial order laws, lexicographic decomposition,
  and five-way node trichotomy.
- `PaperLib.Priority.accessiblePrefix`, `PaperLib.Priority.accessiblePath`,
  `PaperLib.Priority.visitStages`, `PaperLib.Priority.leftInjuryStages`,
  `PaperLib.Priority.pathPrefix`: stage-`s` accessible prefixes/paths, visit and left-injury stage
  sets, infinite path prefixes, coherence, left-injury union decomposition, and effectivity.
- `PaperLib.Priority.existsUnique_trueOutcome_of_isLowerSet`, `PaperLib.Priority.IsTruePath`,
  `PaperLib.Priority.existsUnique_isTruePath_of_locallyBounded`,
  `PaperLib.Priority.existsUnique_isTruePath`, `PaperLib.Priority.truePath`,
  `PaperLib.Priority.existsUnique_isTruePath_nat`: local leftmost infinitely visited outcomes and
  global true-path existence, uniqueness, and characterizations.
- `PaperLib.Priority.finite_and_ncard_le_succ_of_separated`,
  `PaperLib.Priority.IsTruePath.finite_and_ncard_le_succ_leftInjuryStages`,
  `PaperLib.Priority.IsTruePath.exists_stabilization_stage`: standalone separation counting and
  true-path finite left-injury epoch and stabilization bounds.

## References

* Ryosuke Sugiura, Yutaka Kamamoto, Takehiro Moriya, *General Form of Almost Instantaneous
  Fixed-to-Variable-Length Codes*, arXiv:2203.08437 (2023) (source licensed under CC BY 4.0).
-/

public section

open Set

namespace PaperLib.Priority

/-! ### Prefix comparability -/

section PrefixComparable
variable {Λ : Type*}

/-- Two finite outcome words `α, β : List Λ` are *prefix-comparable* if one is a prefix of the
other (`α <+: β ∨ β <+: α`). -/
@[expose] def PrefixComparable (α β : List Λ) : Prop := α <+: β ∨ β <+: α

/-- Definitional equality for `PrefixComparable`. -/
theorem prefixComparable_def (α β : List Λ) : PrefixComparable α β = (α <+: β ∨ β <+: α) := rfl

/-- Logical characterization of `PrefixComparable`. -/
@[grind =] theorem prefixComparable_iff {α β : List Λ} :
    PrefixComparable α β ↔ α <+: β ∨ β <+: α := Iff.rfl

/-- Prefix comparability is reflexive. -/
@[simp] theorem PrefixComparable.refl (α : List Λ) : PrefixComparable α α :=
  Or.inl (List.prefix_refl α)

/-- Prefix comparability is symmetric. -/
theorem PrefixComparable.symm {α β : List Λ} (h : PrefixComparable α β) : PrefixComparable β α :=
  Or.symm h

/-- Commutativity of `PrefixComparable`. -/
theorem prefixComparable_comm {α β : List Λ} : PrefixComparable α β ↔ PrefixComparable β α :=
  ⟨PrefixComparable.symm, PrefixComparable.symm⟩

/-- The empty word `[]` is prefix-comparable with every word. -/
@[simp] theorem nil_prefixComparable (α : List Λ) : PrefixComparable [] α := Or.inl List.nil_prefix

/-- Every word is prefix-comparable with the empty word `[]`. -/
@[simp] theorem prefixComparable_nil (α : List Λ) : PrefixComparable α [] := Or.inr List.nil_prefix

/-- Two nonempty words `a :: α` and `b :: β` are prefix-comparable iff `a = b` and their tails are
prefix-comparable. -/
@[simp, grind =] theorem cons_prefixComparable_cons_iff {a b : Λ} {α β : List Λ} :
    PrefixComparable (a :: α) (b :: β) ↔ a = b ∧ PrefixComparable α β := by
  simp only [prefixComparable_iff, List.cons_prefix_cons]
  tauto

/-- Left-canceling a common prefix preserves `PrefixComparable`. -/
@[simp, grind =] theorem append_prefixComparable_append_iff {γ α β : List Λ} :
    PrefixComparable (γ ++ α) (γ ++ β) ↔ PrefixComparable α β := by simp [prefixComparable_iff]

/-- Any two prefixes of a common word are prefix-comparable. -/
theorem prefixComparable_of_isPrefix {α β δ : List Λ} (hα : α <+: δ) (hβ : β <+: δ) :
    PrefixComparable α β := by
  induction α generalizing β δ with
  | nil => exact nil_prefixComparable β
  | cons a α ih =>
    cases β with
    | nil => exact prefixComparable_nil _
    | cons b β =>
      rcases δ with _ | ⟨c, δ⟩
      · simp at hα
      · rw [List.cons_prefix_cons] at hα hβ
        exact cons_prefixComparable_cons_iff.mpr ⟨hα.1.trans hβ.1.symm, ih hα.2 hβ.2⟩

/-- Decidability of `PrefixComparable` over an outcome alphabet with decidable equality. -/
instance instDecidableRelPrefixComparable [DecidableEq Λ] :
    DecidableRel (PrefixComparable (Λ := Λ)) :=
  fun α β ↦ decidable_of_iff (α <+: β ∨ β <+: α) prefixComparable_iff.symm

/-- Non-vacuity witness: over any nontrivial outcome alphabet, there exist distinct nonempty finite
words that are prefix-comparable. -/
theorem exists_ne_prefixComparable (Λ : Type*) [Nontrivial Λ] :
    ∃ α β : List Λ, α ≠ [] ∧ β ≠ [] ∧ α ≠ β ∧ PrefixComparable α β := by
  obtain ⟨a, b, _⟩ := exists_pair_ne Λ
  exact ⟨[a], [a, b], by simp, by simp, by simp, Or.inl ⟨[b], rfl⟩⟩

/-- Non-tautology witness: over any nontrivial outcome alphabet, there exist finite words that are
not prefix-comparable. -/
theorem exists_not_prefixComparable (Λ : Type*) [Nontrivial Λ] :
    ∃ α β : List Λ, ¬ PrefixComparable α β := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne Λ
  exact ⟨[a], [b], by simp [hab]⟩
end PrefixComparable

/-! ### Strict left-of relation and node trichotomy -/

section StrictLeftOfLT
variable {Λ : Type*} [LT Λ]

/-- Word `α` lies *strictly to the left of* `β` (`α <_L β`) if `α` and `β` share a common prefix
`γ` followed immediately by outcomes `a < b`, so `α = γ ++ a :: α'` and `β = γ ++ b :: β'`. -/
@[expose] def StrictLeftOf (α β : List Λ) : Prop :=
  ∃ (γ : List Λ) (a b : Λ) (α' β' : List Λ),
    a < b ∧ α = γ ++ a :: α' ∧ β = γ ++ b :: β'

/-- Definitional equality for `StrictLeftOf`. -/
theorem strictLeftOf_def (α β : List Λ) : StrictLeftOf α β =
      ∃ (γ : List Λ) (a b : Λ) (α' β' : List Λ),
        a < b ∧ α = γ ++ a :: α' ∧ β = γ ++ b :: β' := rfl

/-- Logical characterization of `StrictLeftOf`. -/
@[grind =] theorem strictLeftOf_iff {α β : List Λ} : StrictLeftOf α β ↔
      ∃ (γ : List Λ) (a b : Λ) (α' β' : List Λ),
        a < b ∧ α = γ ++ a :: α' ∧ β = γ ++ b :: β' := Iff.rfl

/-- The empty word `[]` never lies strictly to the left of any word. -/
@[simp] theorem not_nil_strictLeftOf (β : List Λ) : ¬ StrictLeftOf [] β := by
  rintro ⟨γ, _, _, _, _, _, hα, -⟩
  cases γ <;> simp at hα

/-- No word lies strictly to the left of the empty word `[]`. -/
@[simp] theorem not_strictLeftOf_nil (α : List Λ) : ¬ StrictLeftOf α [] := by
  rintro ⟨γ, _, _, _, _, _, -, hβ⟩
  cases γ <;> simp at hβ

/-- `a :: α` lies strictly to the left of `b :: β` iff `a < b`, or `a = b` and
`StrictLeftOf α β`. -/
@[simp, grind =] theorem cons_strictLeftOf_cons_iff {a b : Λ} {α β : List Λ} :
    StrictLeftOf (a :: α) (b :: β) ↔ a < b ∨ (a = b ∧ StrictLeftOf α β) := by
  constructor
  · rintro ⟨γ, x, y, α', β', hxy, hα, hβ⟩
    cases γ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hα hβ
      exact Or.inl (hα.1 ▸ hβ.1 ▸ hxy)
    | cons c γ =>
      simp only [List.cons_append, List.cons.injEq] at hα hβ
      exact Or.inr ⟨hα.1.trans hβ.1.symm, γ, x, y, α', β', hxy, hα.2, hβ.2⟩
  · rintro (hab | ⟨rfl, γ, x, y, α', β', hxy, rfl, rfl⟩)
    · exact ⟨[], a, b, α, β, hab, rfl, rfl⟩
    · exact ⟨a :: γ, x, y, α', β', hxy, rfl, rfl⟩

/-- Singletons `[a]` and `[b]` satisfy `StrictLeftOf [a] [b]` if and only if `a < b`. -/
@[grind =] theorem singleton_strictLeftOf_singleton_iff {a b : Λ} :
    StrictLeftOf [a] [b] ↔ a < b := by simp

/-- Decidability of `StrictLeftOf` when equality and `<` on `Λ` are decidable. -/
instance instDecidableRelStrictLeftOf [DecidableEq Λ]
    [DecidableRel (· < · : Λ → Λ → Prop)] : DecidableRel (StrictLeftOf (Λ := Λ))
  | [], _ => isFalse (not_nil_strictLeftOf _)
  | _ :: _, [] => isFalse (not_strictLeftOf_nil _)
  | a :: α, b :: β =>
    let _ := instDecidableRelStrictLeftOf α β
    decidable_of_iff (a < b ∨ (a = b ∧ StrictLeftOf α β)) cons_strictLeftOf_cons_iff.symm

/-- **Extension persistence.** Extending either word on the right preserves `StrictLeftOf`. -/
theorem StrictLeftOf.of_isPrefix {α β α' β' : List Λ} (h : StrictLeftOf α β)
    (hα : α <+: α') (hβ : β <+: β') : StrictLeftOf α' β' := by
  rcases h with ⟨γ, a, b, α₁, β₁, hab, rfl, rfl⟩
  rcases hα with ⟨ξ, rfl⟩
  rcases hβ with ⟨ζ, rfl⟩
  exact ⟨γ, a, b, α₁ ++ ξ, β₁ ++ ζ, hab,
    by simp [List.append_assoc], by simp [List.append_assoc]⟩

/-- **Lexicographic decomposition (`List.Lex`).** For any relation `<` on `Λ`, `List.Lex (· < ·)`
splits into proper prefix extension or `StrictLeftOf`. -/
theorem lex_lt_iff_isPrefix_or_strictLeftOf {α β : List Λ} :
    List.Lex (· < ·) α β ↔ (α <+: β ∧ α ≠ β) ∨ StrictLeftOf α β := by
  induction α generalizing β with
  | nil =>
    cases β <;> simp
  | cons a α ih =>
    cases β with
    | nil => simp
    | cons b β =>
      constructor
      · intro h
        cases h with
        | rel hab => exact Or.inr (cons_strictLeftOf_cons_iff.mpr (Or.inl hab))
        | cons hlex =>
          rcases ih.mp hlex with ⟨hpref, hne⟩ | hleft
          · exact Or.inl ⟨List.cons_prefix_cons.mpr ⟨rfl, hpref⟩, by simp [hne]⟩
          · exact Or.inr (cons_strictLeftOf_cons_iff.mpr (Or.inr ⟨rfl, hleft⟩))
      · rintro (⟨hpref, hne⟩ | hleft)
        · rw [List.cons_prefix_cons] at hpref
          rcases hpref with ⟨rfl, hpref⟩
          exact List.Lex.cons (ih.mpr (Or.inl ⟨hpref, fun h ↦ hne (by simp [h])⟩))
        · rcases cons_strictLeftOf_cons_iff.mp hleft with hab | ⟨hab, hleft'⟩
          · exact List.Lex.rel hab
          · subst hab
            exact List.Lex.cons (ih.mpr (Or.inr hleft'))

/-- `StrictLeftOf` implies `List.Lex (· < ·)`. -/
theorem StrictLeftOf.lex_lt {α β : List Λ} (h : StrictLeftOf α β) : List.Lex (· < ·) α β :=
  lex_lt_iff_isPrefix_or_strictLeftOf.mpr (Or.inr h)

/-- When `α` is not a prefix of `β`, `StrictLeftOf α β` coincides with `List.Lex (· < ·) α β`. -/
theorem strictLeftOf_iff_lex_lt_of_not_isPrefix {α β : List Λ} (h : ¬ α <+: β) :
    StrictLeftOf α β ↔ List.Lex (· < ·) α β := by
  rw [lex_lt_iff_isPrefix_or_strictLeftOf]
  exact ⟨Or.inr, fun h' ↦ h'.resolve_left fun hp ↦ h hp.1⟩

/-- When `β.length ≤ α.length`, `StrictLeftOf α β` coincides with `List.Lex (· < ·) α β`. -/
theorem strictLeftOf_iff_lex_lt_of_length_le {α β : List Λ} (h : β.length ≤ α.length) :
    StrictLeftOf α β ↔ List.Lex (· < ·) α β := by
  rw [lex_lt_iff_isPrefix_or_strictLeftOf]
  refine ⟨Or.inr, fun h' ↦ h'.resolve_left ?_⟩
  rintro ⟨hpref, hne⟩
  exact hne (List.IsPrefix.eq_of_length hpref (le_antisymm hpref.length_le h))
end StrictLeftOfLT

section StrictLeftOfPreorder
variable {Λ : Type*} [Preorder Λ]

/-- Left-canceling a common prefix preserves `StrictLeftOf` over a preorder. -/
@[simp, grind =] theorem append_strictLeftOf_append_iff {γ α β : List Λ} :
    StrictLeftOf (γ ++ α) (γ ++ β) ↔ StrictLeftOf α β := by
  induction γ <;> simp [*]

/-- **Prefix incompatibility (left).** If `StrictLeftOf α β`, then `α` is not a prefix of `β`. -/
theorem StrictLeftOf.not_isPrefix {α β : List Λ} (h : StrictLeftOf α β) : ¬ α <+: β := by
  rintro ⟨ξ, rfl⟩
  exact not_nil_strictLeftOf ξ (append_strictLeftOf_append_iff.mp (by simpa using h))

/-- **Prefix incompatibility (right).** If `StrictLeftOf α β`, then `β` is not a prefix of `α`. -/
theorem StrictLeftOf.not_isPrefix_symm {α β : List Λ} (h : StrictLeftOf α β) : ¬ β <+: α := by
  rintro ⟨ξ, rfl⟩
  exact not_strictLeftOf_nil ξ (append_strictLeftOf_append_iff.mp (by simpa using h))

/-- Words related by `StrictLeftOf` are not prefix-comparable. -/
theorem StrictLeftOf.not_prefixComparable {α β : List Λ} (h : StrictLeftOf α β) :
    ¬ PrefixComparable α β := fun hp ↦ hp.elim h.not_isPrefix h.not_isPrefix_symm

/-- `StrictLeftOf` is irreflexive. -/
@[simp] theorem StrictLeftOf.irrefl (α : List Λ) : ¬ StrictLeftOf α α :=
  fun h ↦ h.not_isPrefix (List.prefix_refl α)

/-- Words related by `StrictLeftOf` are distinct. -/
theorem StrictLeftOf.ne {α β : List Λ} (h : StrictLeftOf α β) : α ≠ β := by
  rintro rfl
  exact h.irrefl

/-- `StrictLeftOf` is asymmetric. -/
theorem StrictLeftOf.asymm {α β : List Λ} (h₁ : StrictLeftOf α β) : ¬ StrictLeftOf β α := by
  induction α generalizing β with
  | nil => exact absurd h₁ (not_nil_strictLeftOf _)
  | cons a α ih =>
    cases β with
    | nil => exact absurd h₁ (not_strictLeftOf_nil _)
    | cons b β =>
      intro h₂
      rcases cons_strictLeftOf_cons_iff.mp h₁ with hab | ⟨rfl, h₁'⟩ <;>
        rcases cons_strictLeftOf_cons_iff.mp h₂ with hba | ⟨heq, h₂'⟩
      exacts [lt_asymm hab hba, hab.ne heq.symm, hba.ne rfl, ih h₁' h₂']

/-- `StrictLeftOf` is transitive. -/
theorem StrictLeftOf.trans {α β η : List Λ}
    (h₁ : StrictLeftOf α β) (h₂ : StrictLeftOf β η) : StrictLeftOf α η := by
  induction α generalizing β η with
  | nil => exact absurd h₁ (not_nil_strictLeftOf _)
  | cons a α ih =>
    cases β with
    | nil => exact absurd h₁ (not_strictLeftOf_nil _)
    | cons b β =>
      cases η with
      | nil => exact absurd h₂ (not_strictLeftOf_nil _)
      | cons c η =>
        rw [cons_strictLeftOf_cons_iff]
        rcases cons_strictLeftOf_cons_iff.mp h₁ with hab | ⟨rfl, h₁'⟩ <;>
          rcases cons_strictLeftOf_cons_iff.mp h₂ with hbc | ⟨rfl, h₂'⟩
        exacts [.inl (lt_trans hab hbc), .inl hab, .inl hbc, .inr ⟨rfl, ih h₁' h₂'⟩]

/-- Irreflexivity instance for `StrictLeftOf` over a preorder. -/
instance instIrreflStrictLeftOf : Std.Irrefl (StrictLeftOf (Λ := Λ)) := ⟨StrictLeftOf.irrefl⟩

/-- Asymmetry instance for `StrictLeftOf` over a preorder. -/
instance instAsymmStrictLeftOf : Std.Asymm (StrictLeftOf (Λ := Λ)) := ⟨fun _ _ ↦ StrictLeftOf.asymm⟩

/-- Transitivity instance for `StrictLeftOf` over a preorder. -/
instance instIsTransStrictLeftOf : IsTrans (List Λ) StrictLeftOf := ⟨fun _ _ _ ↦ StrictLeftOf.trans⟩

/-- `StrictLeftOf` is a strict partial order on `List Λ` whenever `Λ` is a preorder. -/
instance instIsStrictOrderStrictLeftOf : IsStrictOrder (List Λ) StrictLeftOf where

/-- **Pairwise mutual exclusivity of the five node relations.** At most one of equality, proper
prefix, proper extension, `StrictLeftOf α β`, and `StrictLeftOf β α` can hold. -/
theorem pairwise_disjoint_node_relations (α β : List Λ) :
    List.Pairwise (fun p q : Prop ↦ ¬ (p ∧ q))
      [α = β, α <+: β ∧ α ≠ β, β <+: α ∧ β ≠ α, StrictLeftOf α β, StrictLeftOf β α] := by
  have hanti : ¬ ((α <+: β ∧ α ≠ β) ∧ (β <+: α ∧ β ≠ α)) := fun h ↦
    h.1.2 (List.IsPrefix.eq_of_length h.1.1 (le_antisymm h.1.1.length_le h.2.1.length_le))
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, forall_eq_or_imp,
    forall_false, implies_true, and_true, List.Pairwise.nil]
  exact ⟨⟨fun h ↦ h.2.2 h.1, fun h ↦ h.2.2 h.1.symm, fun h ↦ (h.1 ▸ h.2).irrefl,
    fun h ↦ (h.1 ▸ h.2).irrefl⟩, ⟨hanti, fun h ↦ h.2.not_isPrefix h.1.1,
    fun h ↦ h.2.not_isPrefix_symm h.1.1⟩, ⟨fun h ↦ h.2.not_isPrefix_symm h.1.1,
    fun h ↦ h.2.not_isPrefix h.1.1⟩, fun h ↦ h.1.asymm h.2⟩
end StrictLeftOfPreorder

section StrictLeftOfLinearOrder
variable {Λ : Type*} [LinearOrder Λ]

/-- **Lexicographic decomposition (`<` on `List Λ`).** Over a linearly ordered outcome alphabet,
`α < β` holds if and only if `α` is a proper prefix of `β` or `StrictLeftOf α β`. -/
theorem lt_iff_isPrefix_or_strictLeftOf {α β : List Λ} :
    α < β ↔ (α <+: β ∧ α ≠ β) ∨ StrictLeftOf α β := lex_lt_iff_isPrefix_or_strictLeftOf

/-- When `¬ α <+: β`, `StrictLeftOf α β` is equivalent to lexicographic `<` on `List Λ`. -/
theorem strictLeftOf_iff_lt_of_not_isPrefix {α β : List Λ} (h : ¬ α <+: β) :
    StrictLeftOf α β ↔ α < β := strictLeftOf_iff_lex_lt_of_not_isPrefix h

/-- When `β.length ≤ α.length`, `StrictLeftOf α β` is equivalent to lexicographic `<` on
`List Λ`. -/
theorem strictLeftOf_iff_lt_of_length_le {α β : List Λ} (h : β.length ≤ α.length) :
    StrictLeftOf α β ↔ α < β := strictLeftOf_iff_lex_lt_of_length_le h

/-- **Five-way node disjunction.** Over a linearly ordered outcome alphabet, any two words are
equal, strictly prefix-related in one direction, or `StrictLeftOf`-related in one direction. -/
theorem eq_or_isPrefix_or_strictLeftOf (α β : List Λ) :
    α = β ∨ (α <+: β ∧ α ≠ β) ∨ (β <+: α ∧ β ≠ α) ∨ StrictLeftOf α β ∨ StrictLeftOf β α := by
  rcases lt_trichotomy α β with hlt | rfl | hgt
  · exact (lt_iff_isPrefix_or_strictLeftOf.mp hlt).elim (.inr ∘ .inl) (.inr ∘ .inr ∘ .inr ∘ .inl)
  · exact .inl rfl
  · exact (lt_iff_isPrefix_or_strictLeftOf.mp hgt).elim (.inr ∘ .inr ∘ .inl)
      (.inr ∘ .inr ∘ .inr ∘ .inr)

/-- **Five-way node trichotomy.** Over a linearly ordered outcome alphabet, one and only one of
`α = β`, `α <+: β ∧ α ≠ β`, `β <+: α ∧ β ≠ α`, `StrictLeftOf α β`, or `StrictLeftOf β α` holds. -/
theorem strictLeftOf_trichotomy (α β : List Λ) :
    (α = β ∨ (α <+: β ∧ α ≠ β) ∨ (β <+: α ∧ β ≠ α) ∨ StrictLeftOf α β ∨ StrictLeftOf β α) ∧
      List.Pairwise (fun p q : Prop ↦ ¬ (p ∧ q))
        [α = β, α <+: β ∧ α ≠ β, β <+: α ∧ β ≠ α, StrictLeftOf α β, StrictLeftOf β α] :=
  ⟨eq_or_isPrefix_or_strictLeftOf α β, pairwise_disjoint_node_relations α β⟩

/-- Two prefix-incomparable words over a linearly ordered alphabet are related by `StrictLeftOf` in
one direction. -/
theorem strictLeftOf_or_strictLeftOf_of_not_prefixComparable {α β : List Λ}
    (h : ¬ PrefixComparable α β) : StrictLeftOf α β ∨ StrictLeftOf β α := by
  rcases eq_or_isPrefix_or_strictLeftOf α β with rfl | ⟨hp, -⟩ | ⟨hp, -⟩ | hl | hr
  exacts [absurd (.refl α) h, absurd (.inl hp) h, absurd (.inr hp) h, .inl hl, .inr hr]

/-- Prefix incomparability over a linearly ordered alphabet is equivalent to `StrictLeftOf` in
either direction. -/
theorem not_prefixComparable_iff_strictLeftOf_or_strictLeftOf {α β : List Λ} :
    ¬ PrefixComparable α β ↔ StrictLeftOf α β ∨ StrictLeftOf β α :=
  ⟨strictLeftOf_or_strictLeftOf_of_not_prefixComparable,
    fun h ↦ h.elim StrictLeftOf.not_prefixComparable
      fun hba hp ↦ hba.not_prefixComparable hp.symm⟩
end StrictLeftOfLinearOrder

section StrictLeftOfNontrivial
variable (Λ : Type*) [LinearOrder Λ] [Nontrivial Λ]

/-- Non-vacuity witness: over any nontrivial linearly ordered outcome alphabet, there exist finite
words `α, β` with `StrictLeftOf α β`. -/
theorem exists_strictLeftOf : ∃ α β : List Λ, StrictLeftOf α β := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne Λ
  rcases lt_or_gt_of_ne hab with h | h <;> [exact ⟨[a], [b], by simpa using h⟩;
    exact ⟨[b], [a], by simpa using h⟩]

/-- Non-tautology witness: over any nontrivial linearly ordered outcome alphabet, there exist
distinct finite words `α ≠ β` that do not satisfy `StrictLeftOf α β`. -/
theorem exists_ne_not_strictLeftOf : ∃ α β : List Λ, α ≠ β ∧ ¬ StrictLeftOf α β := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne Λ
  rcases lt_or_gt_of_ne hab with h | h
  exacts [⟨[b], [a], by simp [h.ne'], by simpa using h.not_gt⟩,
    ⟨[a], [b], by simp [h.ne'], by simpa using h.not_gt⟩]
end StrictLeftOfNontrivial

/-! ### Accessible stage paths, visit sets, and path prefixes -/

section AccessiblePath
variable {Λ : Type*}

/-- The depth-`n` accessible prefix `δ_g(s, n)` computed by stage outcome rule `g` at stage `s`,
defined recursively by `δ_g(s, 0) = []` and `δ_g(s, n + 1) = δ_g(s, n) ++ [g s (δ_g(s, n))]`. -/
@[expose] def accessiblePrefix (g : ℕ → List Λ → Λ) (s : ℕ) : ℕ → List Λ
  | 0 => []
  | n + 1 => accessiblePrefix g s n ++ [g s (accessiblePrefix g s n)]

/-- Definitional recursion formula for `accessiblePrefix`. -/
theorem accessiblePrefix_def (g : ℕ → List Λ → Λ) (s n : ℕ) : accessiblePrefix g s n = match n with
      | 0 => []
      | m + 1 => accessiblePrefix g s m ++ [g s (accessiblePrefix g s m)] := by cases n <;> rfl

/-- The depth-`0` accessible prefix is the empty word `[]`. -/
@[simp, grind =] theorem accessiblePrefix_zero (g : ℕ → List Λ → Λ) (s : ℕ) :
    accessiblePrefix g s 0 = [] := (rfl)

/-- Stepping from depth `n` to `n + 1` appends `g s (accessiblePrefix g s n)`. -/
@[simp, grind =] theorem accessiblePrefix_succ (g : ℕ → List Λ → Λ) (s n : ℕ) :
    accessiblePrefix g s (n + 1) = accessiblePrefix g s n ++ [g s (accessiblePrefix g s n)] := (rfl)

/-- The stage-`s` accessible path `δ_g(s) := δ_g(s, s)` of length `s`. -/
@[expose] def accessiblePath (g : ℕ → List Λ → Λ) (s : ℕ) : List Λ := accessiblePrefix g s s

/-- Definitional equality for `accessiblePath`. -/
theorem accessiblePath_def (g : ℕ → List Λ → Λ) (s : ℕ) :
    accessiblePath g s = accessiblePrefix g s s := (rfl)

/-- At stage `0`, the accessible path is the empty word `[]`. -/
@[simp, grind =] theorem accessiblePath_zero (g : ℕ → List Λ → Λ) : accessiblePath g 0 = [] := (rfl)

/-- The set of stages `V_g(α) = {s | α <+: δ_g(s)}` at which node `α` is visited. -/
@[expose] def visitStages (g : ℕ → List Λ → Λ) (α : List Λ) : Set ℕ :=
  {s | α <+: accessiblePath g s}

/-- Definitional equality for `visitStages`. -/
theorem visitStages_def (g : ℕ → List Λ → Λ) (α : List Λ) :
    visitStages g α = {s | α <+: accessiblePath g s} := (rfl)

/-- Membership characterization for `visitStages`. -/
@[simp, grind =] theorem mem_visitStages_iff {g : ℕ → List Λ → Λ} {α : List Λ} {s : ℕ} :
    s ∈ visitStages g α ↔ α <+: accessiblePath g s := Iff.rfl

/-- The length-`n` prefix `f ↾ n = [f 0, …, f (n - 1)]` of an infinite outcome path `f : ℕ → Λ`. -/
def pathPrefix (f : ℕ → Λ) (n : ℕ) : List Λ := (List.range n).map f

/-- Definitional equality for `pathPrefix`. -/
theorem pathPrefix_def (f : ℕ → Λ) (n : ℕ) : pathPrefix f n = (List.range n).map f := (rfl)

/-- The length-`0` prefix of an infinite path is `[]`. -/
@[simp, grind =] theorem pathPrefix_zero (f : ℕ → Λ) : pathPrefix f 0 = [] := (rfl)

/-- Extending `pathPrefix f n` by one step appends `[f n]`. -/
@[grind =] theorem pathPrefix_succ (f : ℕ → Λ) (n : ℕ) :
    pathPrefix f (n + 1) = pathPrefix f n ++ [f n] := by simp [pathPrefix, List.range_succ]

/-- `pathPrefix f n` has length `n`. -/
@[simp, grind =] theorem length_pathPrefix (f : ℕ → Λ) (n : ℕ) : (pathPrefix f n).length = n := by
  simp [pathPrefix]

/-- Coordinate lookup in `pathPrefix f n`. -/
theorem getElem?_pathPrefix (f : ℕ → Λ) (n k : ℕ) :
    (pathPrefix f n)[k]? = if k < n then some (f k) else none := by
  by_cases hk : k < n
  · simp [pathPrefix, hk]
  · rw [ite_eq_right hk, List.getElem?_eq_none]
    simp [Nat.not_lt.mp hk]

/-- Truncating `pathPrefix f n` to length `m` yields `pathPrefix f (min m n)`. -/
@[simp] theorem take_pathPrefix (f : ℕ → Λ) (n m : ℕ) :
    (pathPrefix f n).take m = pathPrefix f (min m n) := by simp [pathPrefix, ← List.map_take]

/-- Monotonicity of `pathPrefix` with respect to prefix ordering `<+:`. -/
theorem pathPrefix_isPrefix_of_le (f : ℕ → Λ) {m n : ℕ} (h : m ≤ n) :
    pathPrefix f m <+: pathPrefix f n := by
  have htake := List.take_prefix m (pathPrefix f n)
  rwa [take_pathPrefix, Nat.min_eq_left h] at htake

/-- Two infinite paths have equal length-`n` prefixes iff they agree below `n`. -/
theorem pathPrefix_eq_iff {f₁ f₂ : ℕ → Λ} {n : ℕ} :
    pathPrefix f₁ n = pathPrefix f₂ n ↔ ∀ k < n, f₁ k = f₂ k := by
  simp [pathPrefix, List.map_inj_left]

/-- The depth-`n` accessible prefix has length `n`. -/
@[simp, grind =] theorem length_accessiblePrefix (g : ℕ → List Λ → Λ) (s n : ℕ) :
    (accessiblePrefix g s n).length = n := by
  induction n <;> simp [*]

/-- The stage-`s` accessible path has length `s`. -/
@[simp, grind =] theorem length_accessiblePath (g : ℕ → List Λ → Λ) (s : ℕ) :
    (accessiblePath g s).length = s := length_accessiblePrefix g s s

/-- Monotonicity of `accessiblePrefix g s` in the depth parameter. -/
theorem accessiblePrefix_isPrefix_of_le (g : ℕ → List Λ → Λ) (s : ℕ)
    {m n : ℕ} (h : m ≤ n) : accessiblePrefix g s m <+: accessiblePrefix g s n := by
  induction h with
  | refl => exact List.prefix_refl _
  | @step k _ ih => exact ih.trans (List.prefix_append _ _)

/-- Truncating `accessiblePrefix g s n` at depth `m` gives `accessiblePrefix g s (min m n)`. -/
@[simp] theorem take_accessiblePrefix (g : ℕ → List Λ → Λ) (s n m : ℕ) :
    (accessiblePrefix g s n).take m = accessiblePrefix g s (min m n) := by
  rcases le_total m n with hmn | hnm
  · obtain ⟨ξ, hξ⟩ := accessiblePrefix_isPrefix_of_le g s hmn
    rw [Nat.min_eq_left hmn, ← hξ, List.take_left' (length_accessiblePrefix g s m)]
  · rw [Nat.min_eq_right hnm, List.take_of_length_le]
    simpa using hnm

/-- Node `α` is visited at stage `s` iff `α.length ≤ s` and `α = δ_g(s, α.length)`. -/
theorem mem_visitStages_iff_eq_accessiblePrefix {g : ℕ → List Λ → Λ} {α : List Λ} {s : ℕ} :
    s ∈ visitStages g α ↔ α.length ≤ s ∧ α = accessiblePrefix g s α.length := by
  constructor
  · intro hs
    have hlen : α.length ≤ s := by
      simpa [length_accessiblePath] using hs.length_le
    rcases hs with ⟨ξ, hξ⟩
    have htake := congrArg (List.take α.length) hξ
    rw [List.take_left, accessiblePath_def, take_accessiblePrefix, Nat.min_eq_left hlen] at htake
    exact ⟨hlen, htake⟩
  · rintro ⟨hlen, hα⟩
    rw [mem_visitStages_iff, accessiblePath_def, hα]
    exact accessiblePrefix_isPrefix_of_le g s hlen

/-- Visiting an immediate successor `α ++ [a]` at stage `s` means visiting `α` at stage `s > |α|`
with outcome `g s α = a`. -/
theorem mem_visitStages_append_singleton_iff {g : ℕ → List Λ → Λ} {α : List Λ} {a : Λ} {s : ℕ} :
    s ∈ visitStages g (α ++ [a]) ↔
      s ∈ visitStages g α ∧ α.length < s ∧ g s α = a := by
  rw [mem_visitStages_iff_eq_accessiblePrefix, mem_visitStages_iff_eq_accessiblePrefix]
  simp only [List.length_append, List.length_singleton, accessiblePrefix_succ]
  constructor
  · rintro ⟨hlen, hEq⟩
    have hα : α = accessiblePrefix g s α.length := by
      have htake := congrArg (List.take α.length) hEq
      simpa [length_accessiblePrefix] using htake
    rw [← hα, List.append_right_inj] at hEq
    exact ⟨⟨by omega, hα⟩, by omega, (List.singleton_inj.mp hEq).symm⟩
  · rintro ⟨⟨_, hα⟩, hlt, hga⟩
    refine ⟨by omega, ?_⟩
    rw [← hα, hga]

/-- The root node `[]` is visited at every stage. -/
@[simp, grind =] theorem visitStages_nil (g : ℕ → List Λ → Λ) : visitStages g [] = univ := by
  ext s; simp

/-- Visiting a longer node visits every prefix of that node. -/
theorem visitStages_anti_isPrefix {g : ℕ → List Λ → Λ} {α β : List Λ} (h : α <+: β) :
    visitStages g β ⊆ visitStages g α := fun _ hs ↦ h.trans hs

/-- Prefix-incomparable nodes have disjoint visit stage sets. -/
theorem disjoint_visitStages_of_not_prefixComparable {g : ℕ → List Λ → Λ} {α β : List Λ}
    (h : ¬ PrefixComparable α β) : Disjoint (visitStages g α) (visitStages g β) :=
  disjoint_left.mpr fun _ hα hβ ↦ h (prefixComparable_of_isPrefix hα hβ)

/-- Every visit stage of `α` either satisfies `s ≤ α.length`, produces an outcome outside `F`, or
visits `α ++ [a]` for some `a ∈ F`. -/
theorem visitStages_subset_Iic_union_biUnion (g : ℕ → List Λ → Λ) (α : List Λ) (F : Set Λ) :
    visitStages g α ⊆
      Iic α.length ∪ {s : ℕ | s ∈ visitStages g α ∧ g s α ∉ F} ∪
        ⋃ a ∈ F, visitStages g (α ++ [a]) := by
  intro s hs
  rcases le_or_gt s α.length with hle | hgt
  · exact Or.inl (Or.inl hle)
  · by_cases hmem : g s α ∈ F
    · exact Or.inr (mem_iUnion₂.mpr ⟨g s α, hmem,
        mem_visitStages_append_singleton_iff.mpr ⟨hs, hgt, rfl⟩⟩)
    · exact Or.inl (Or.inr ⟨hs, hmem⟩)

/-- If `α ++ [a]` is visited infinitely often while only finitely many visits to `α` emit outcomes
outside `F`, then `a ∈ F`. -/
theorem mem_of_infinite_visitStages_append_singleton
    {g : ℕ → List Λ → Λ} {α : List Λ} {F : Set Λ} {a : Λ}
    (ha : (visitStages g (α ++ [a])).Infinite)
    (hout : {s : ℕ | s ∈ visitStages g α ∧ g s α ∉ F}.Finite) : a ∈ F := by
  by_contra haF
  refine ha (hout.subset fun s hs ↦ ?_)
  obtain ⟨hsα, -, hga⟩ := mem_visitStages_append_singleton_iff.mp hs
  exact ⟨hsα, hga ▸ haF⟩

private theorem accessiblePrefix_ite_one_eq_replicate {a b : Λ} {s n : ℕ} (hs : s ≠ 1) :
    accessiblePrefix (fun t _ ↦ if t = 1 then a else b) s n = List.replicate n b := by
  induction n <;> simp [List.replicate_succ', *]

private theorem pathPrefix_const (b : Λ) (n : ℕ) :
    pathPrefix (fun _ ↦ b) n = List.replicate n b := by
  induction n <;> simp [pathPrefix_succ, List.replicate_succ', *]
end AccessiblePath

/-! ### Effectivity of accessible prefixes and paths -/

section Effectivity
variable {Λ : Type*} [Primcodable Λ]

/-- If the stage outcome rule `g` is primitive recursive, then `accessiblePrefix g` is primitive
recursive. -/
theorem primrec₂_accessiblePrefix {g : ℕ → List Λ → Λ} (hg : Primrec₂ g) :
    Primrec₂ (accessiblePrefix g) := by
  have hstep : Primrec₂ (fun (p : ℕ × ℕ) (q : ℕ × List Λ) ↦ q.2 ++ [g p.1 q.2]) :=
    (Primrec.list_concat.comp (Primrec.snd.comp Primrec.snd)
      (hg.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))).to₂
  refine (Primrec.nat_rec' Primrec.snd (Primrec.const []) hstep).of_eq ?_
  rintro ⟨s, n⟩; induction n <;> simp [accessiblePrefix, *]

/-- If the stage outcome rule `g` is primitive recursive, then `accessiblePath g` is primitive
recursive. -/
theorem primrec_accessiblePath {g : ℕ → List Λ → Λ} (hg : Primrec₂ g) :
    Primrec (accessiblePath g) := (primrec₂_accessiblePrefix hg).comp Primrec.id Primrec.id

/-- If the stage outcome rule `g` is computable, then `accessiblePrefix g` is computable. -/
theorem computable₂_accessiblePrefix {g : ℕ → List Λ → Λ} (hg : Computable₂ g) :
    Computable₂ (accessiblePrefix g) := by
  have hstep : Computable₂ (fun (p : ℕ × ℕ) (q : ℕ × List Λ) ↦ q.2 ++ [g p.1 q.2]) :=
    (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
      (hg.comp (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.snd))).to₂
  refine (Computable.nat_rec Computable.snd (Computable.const []) hstep).of_eq ?_
  rintro ⟨s, n⟩; induction n <;> simp [accessiblePrefix, *]

/-- If the stage outcome rule `g` is computable, then `accessiblePath g` is computable. -/
theorem computable_accessiblePath {g : ℕ → List Λ → Λ} (hg : Computable₂ g) :
    Computable (accessiblePath g) :=
  (computable₂_accessiblePrefix hg).comp Computable.id Computable.id
end Effectivity

/-! ### Left-injury stages and the true-path predicate -/

section LeftInjuryAndTruePathLT
variable {Λ : Type*} [LT Λ]

/-- The set of stages `L_g(α) = {s | StrictLeftOf (δ_g(s)) α}` at which the accessible path lies
strictly to the left of `α` (initializing `α`). -/
@[expose] def leftInjuryStages (g : ℕ → List Λ → Λ) (α : List Λ) : Set ℕ :=
  {s | StrictLeftOf (accessiblePath g s) α}

/-- Definitional equality for `leftInjuryStages`. -/
theorem leftInjuryStages_def (g : ℕ → List Λ → Λ) (α : List Λ) :
    leftInjuryStages g α = {s | StrictLeftOf (accessiblePath g s) α} := (rfl)

/-- Membership characterization for `leftInjuryStages`. -/
@[simp, grind =] theorem mem_leftInjuryStages_iff {g : ℕ → List Λ → Λ} {α : List Λ} {s : ℕ} :
    s ∈ leftInjuryStages g α ↔ StrictLeftOf (accessiblePath g s) α := Iff.rfl

/-- The root node `[]` has no left-injury stages. -/
@[simp, grind =] theorem leftInjuryStages_nil (g : ℕ → List Λ → Λ) :
    leftInjuryStages g [] = ∅ := by ext s; simp

/-- Extending a node `α <+: β` can only enlarge its left-injury stage set. -/
theorem leftInjuryStages_mono_isPrefix {g : ℕ → List Λ → Λ} {α β : List Λ} (h : α <+: β) :
    leftInjuryStages g α ⊆ leftInjuryStages g β := fun _ hs ↦ hs.of_isPrefix (List.prefix_refl _) h

/-- **Exact left-injury union decomposition.** Along any infinite path `f : ℕ → Λ`, the left-injury
stages of `pathPrefix f n` decompose into visits to left siblings `(pathPrefix f k) ++ [a]` with
`k < n` and `a < f k`. -/
theorem leftInjuryStages_pathPrefix (g : ℕ → List Λ → Λ) (f : ℕ → Λ) (n : ℕ) :
    leftInjuryStages g (pathPrefix f n) =
      ⋃ k < n, ⋃ a < f k, visitStages g (pathPrefix f k ++ [a]) := by
  ext s
  simp only [mem_leftInjuryStages_iff, mem_iUnion, mem_visitStages_iff]
  constructor
  · rintro ⟨γ, a, b, α', β', hab, hδ, hf⟩
    let k := γ.length
    have hkn : k < n := by
      have hlen := congrArg List.length hf
      simp only [length_pathPrefix, List.length_append, List.length_cons] at hlen
      omega
    have hγ : γ = pathPrefix f k := by
      have htake := congrArg (List.take k) hf
      rw [take_pathPrefix, Nat.min_eq_left hkn.le, List.take_left' rfl] at htake
      exact htake.symm
    have hbf : b = f k := by
      have hget := congrArg (fun l : List Λ ↦ l[k]?) hf
      rw [getElem?_pathPrefix, ite_eq_left hkn, List.getElem?_append_right (le_refl k)] at hget
      simpa [k] using hget.symm
    refine ⟨k, hkn, a, hbf ▸ hab, α', ?_⟩
    simpa [hγ, List.append_assoc] using hδ.symm
  · rintro ⟨k, hkn, a, ha, hpref⟩
    have hleft : StrictLeftOf (pathPrefix f k ++ [a]) (pathPrefix f k ++ [f k]) :=
      ⟨pathPrefix f k, a, f k, [], [], ha, rfl, rfl⟩
    have hfk : pathPrefix f k ++ [f k] <+: pathPrefix f n := by
      rw [← pathPrefix_succ]
      exact pathPrefix_isPrefix_of_le f hkn
    exact hleft.of_isPrefix hpref hfk

/-- An infinite path `f : ℕ → Λ` is a *true path* for stage outcome rule `g` if every finite prefix
`pathPrefix f n` is visited infinitely often and injured from the left only finitely often. -/
def IsTruePath (g : ℕ → List Λ → Λ) (f : ℕ → Λ) : Prop :=
  ∀ n, (visitStages g (pathPrefix f n)).Infinite ∧ (leftInjuryStages g (pathPrefix f n)).Finite

/-- Definitional equality for `IsTruePath`. -/
theorem isTruePath_def (g : ℕ → List Λ → Λ) (f : ℕ → Λ) : IsTruePath g f =
      ∀ n, (visitStages g (pathPrefix f n)).Infinite ∧
        (leftInjuryStages g (pathPrefix f n)).Finite := (rfl)

/-- Logical characterization of `IsTruePath`. -/
@[grind =] theorem isTruePath_iff {g : ℕ → List Λ → Λ} {f : ℕ → Λ} : IsTruePath g f ↔
      ∀ n, (visitStages g (pathPrefix f n)).Infinite ∧
        (leftInjuryStages g (pathPrefix f n)).Finite := Iff.rfl

/-- Every prefix along a true path is visited infinitely often. -/
theorem IsTruePath.infinite_visitStages {g : ℕ → List Λ → Λ} {f : ℕ → Λ}
    (hf : IsTruePath g f) (n : ℕ) : (visitStages g (pathPrefix f n)).Infinite := (hf n).1

/-- Every prefix along a true path is injured from the left only finitely often. -/
theorem IsTruePath.finite_leftInjuryStages {g : ℕ → List Λ → Λ} {f : ℕ → Λ}
    (hf : IsTruePath g f) (n : ℕ) : (leftInjuryStages g (pathPrefix f n)).Finite := (hf n).2

/-- **Stepwise characterization of the true path.** A path `f` is a true path for `g` iff at every
depth `k`, `pathPrefix f k ++ [f k]` is visited infinitely often while the union of visits to all
left siblings `a < f k` is finite. -/
theorem isTruePath_iff_forall_succ {g : ℕ → List Λ → Λ} {f : ℕ → Λ} : IsTruePath g f ↔
      ∀ k, (visitStages g (pathPrefix f k ++ [f k])).Infinite ∧
        (⋃ a < f k, visitStages g (pathPrefix f k ++ [a])).Finite := by
  constructor
  · intro hf k
    refine ⟨by simpa [← pathPrefix_succ] using (hf (k + 1)).1, ?_⟩
    refine (hf (k + 1)).2.subset ?_
    rw [leftInjuryStages_pathPrefix]
    exact subset_iUnion₂ (s := fun j (_ : j < k + 1) ↦
      ⋃ a < f j, visitStages g (pathPrefix f j ++ [a])) k (Nat.lt_succ_self k)
  · intro h n
    refine ⟨?_, ?_⟩
    · cases n with
      | zero => simp [infinite_univ]
      | succ k => simpa [pathPrefix_succ] using (h k).1
    · rw [leftInjuryStages_pathPrefix]
      exact (finite_Iio n).biUnion fun k _ ↦ (h k).2
end LeftInjuryAndTruePathLT

section LeftInjuryPreorder
variable {Λ : Type*} [Preorder Λ]

/-- No stage both visits `α` and lies strictly to the left of `α`. -/
theorem disjoint_visitStages_leftInjuryStages (g : ℕ → List Λ → Λ) (α : List Λ) :
    Disjoint (visitStages g α) (leftInjuryStages g α) :=
  disjoint_left.mpr fun _ hv hl ↦ hl.not_isPrefix_symm hv
end LeftInjuryPreorder

/-! ### Local true outcome and global true-path existence and uniqueness -/

section TruePathLinearOrder
variable {Λ : Type*} [LinearOrder Λ]

/-- **Local leftmost infinitely visited successor (bound & union finiteness).** Under a finite
downward-closed outcome bound `F`, any outcome `a` whose extension `α ++ [a]` is visited infinitely
often while all `b < a` are visited finitely often belongs to `F` and has finite left-sibling visit
union `⋃ b < a, visitStages g (α ++ [b])`. -/
theorem mem_and_finite_biUnion_of_trueOutcome {g : ℕ → List Λ → Λ} {α : List Λ} {F : Set Λ} {a : Λ}
    (hF_fin : F.Finite) (hF_low : IsLowerSet F)
    (hout : {s : ℕ | s ∈ visitStages g α ∧ g s α ∉ F}.Finite)
    (ha_inf : (visitStages g (α ++ [a])).Infinite)
    (ha_lt : ∀ b < a, (visitStages g (α ++ [b])).Finite) :
    a ∈ F ∧ (⋃ b < a, visitStages g (α ++ [b])).Finite := by
  have haF : a ∈ F := mem_of_infinite_visitStages_append_singleton ha_inf hout
  have hltF : {b : Λ | b < a}.Finite := hF_fin.subset fun b hb ↦ hF_low hb.le haF
  exact ⟨haF, hltF.biUnion fun b hb ↦ ha_lt b hb⟩

/-- **Local leftmost infinitely visited successor.** If `visitStages g α` is infinite and outcomes
outside a finite downward-closed set `F` occur at only finitely many visit stages of `α`, then
there exists a unique outcome `a` such that `visitStages g (α ++ [a])` is infinite and
`visitStages g (α ++ [b])` is finite for all `b < a`. -/
theorem existsUnique_trueOutcome_of_isLowerSet {g : ℕ → List Λ → Λ} {α : List Λ} {F : Set Λ}
    (hV : (visitStages g α).Infinite) (hF_fin : F.Finite) (hF_low : IsLowerSet F)
    (hout : {s : ℕ | s ∈ visitStages g α ∧ g s α ∉ F}.Finite) :
    ∃! a, (visitStages g (α ++ [a])).Infinite ∧
      ∀ b < a, (visitStages g (α ++ [b])).Finite := by
  classical
  let I : Set Λ := {a ∈ F | (visitStages g (α ++ [a])).Infinite}
  have hI_fin : I.Finite := hF_fin.subset fun _ h ↦ h.1
  have hI_ne : I.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro hemp
    have hbi : (⋃ a ∈ F, visitStages g (α ++ [a])).Finite :=
      hF_fin.biUnion fun a haF ↦ not_infinite.mp fun hinf ↦
        (eq_empty_iff_forall_notMem.mp hemp a) ⟨haF, hinf⟩
    exact hV (((finite_Iic α.length).union hout |>.union hbi).subset
      (visitStages_subset_Iic_union_biUnion g α F))
  let S : Finset Λ := hI_fin.toFinset
  have hS_ne : S.Nonempty := hI_fin.toFinset_nonempty.mpr hI_ne
  let a₀ : Λ := S.min' hS_ne
  have ha₀_mem : a₀ ∈ I := hI_fin.mem_toFinset.mp (Finset.min'_mem S hS_ne)
  refine ⟨a₀, ⟨ha₀_mem.2, fun b hb ↦ ?_⟩, ?_⟩
  · have hbF : b ∈ F := hF_low hb.le ha₀_mem.1
    exact not_infinite.mp fun hbinf ↦
      not_le_of_gt hb (Finset.min'_le S b (hI_fin.mem_toFinset.mpr ⟨hbF, hbinf⟩))
  · rintro a' ⟨ha'_inf, ha'_min⟩
    rcases lt_trichotomy a' a₀ with hlt | rfl | hgt
    · exact (ha'_inf (not_infinite.mp fun hinf ↦
        not_le_of_gt hlt (Finset.min'_le S a'
          (hI_fin.mem_toFinset.mpr ⟨hF_low hlt.le ha₀_mem.1, hinf⟩)))).elim
    · rfl
    · exact (ha₀_mem.2 (ha'_min a₀ hgt)).elim

/-- **Uniqueness of the true path.** At most one true path exists for any stage outcome rule `g`
over a linearly ordered outcome alphabet. -/
theorem IsTruePath.eq_of_isTruePath {g : ℕ → List Λ → Λ} {f₁ f₂ : ℕ → Λ}
    (hf₁ : IsTruePath g f₁) (hf₂ : IsTruePath g f₂) : f₁ = f₂ := by
  classical
  by_contra hne
  have hex : ∃ n, f₁ n ≠ f₂ n := Function.ne_iff.mp hne
  let k := Nat.find hex
  have hk_ne : f₁ k ≠ f₂ k := Nat.find_spec hex
  have hpref : pathPrefix f₁ k = pathPrefix f₂ k :=
    pathPrefix_eq_iff.mpr fun j hj ↦ not_ne_iff.mp (Nat.find_min hex hj)
  have hcontra : ∀ {p q : ℕ → Λ}, IsTruePath g p → IsTruePath g q →
      pathPrefix p k = pathPrefix q k → p k < q k → False := by
    intro p q hp hq hpq hlt
    have hsub :
        visitStages g (pathPrefix p (k + 1)) ⊆
          leftInjuryStages g (pathPrefix q (k + 1)) := by
      intro s hs
      rw [pathPrefix_succ, hpq] at hs
      rw [leftInjuryStages_pathPrefix]
      exact mem_iUnion₂.mpr ⟨k, Nat.lt_succ_self k, mem_iUnion₂.mpr ⟨p k, hlt, hs⟩⟩
    exact (hp (k + 1)).1 ((hq (k + 1)).2.subset hsub)
  exact (lt_or_gt_of_ne hk_ne).elim (hcontra hf₁ hf₂ hpref) (hcontra hf₂ hf₁ hpref.symm)

/-- **True-path existence and uniqueness under locally bounded branching.** If every infinitely
visited node `α` admits a finite downward-closed outcome set `F` outside which `g · α` lands only
finitely often on `visitStages g α`, then `g` admits a unique true path. -/
theorem existsUnique_isTruePath_of_locallyBounded {g : ℕ → List Λ → Λ}
    (hloc : ∀ α : List Λ, (visitStages g α).Infinite →
      ∃ F : Set Λ, F.Finite ∧ IsLowerSet F ∧
        {s : ℕ | s ∈ visitStages g α ∧ g s α ∉ F}.Finite) :
    ∃! f : ℕ → Λ, IsTruePath g f := by
  classical
  have hex_step : ∀ α : List Λ, (visitStages g α).Infinite →
      ∃ a : Λ, (visitStages g (α ++ [a])).Infinite ∧
        (⋃ b < a, visitStages g (α ++ [b])).Finite := by
    intro α hinf
    obtain ⟨F, hF_fin, hF_low, hout⟩ := hloc α hinf
    obtain ⟨a, ⟨ha_inf, ha_lt⟩, -⟩ :=
      existsUnique_trueOutcome_of_isLowerSet hinf hF_fin hF_low hout
    exact ⟨a, ha_inf, (mem_and_finite_biUnion_of_trueOutcome hF_fin hF_low hout ha_inf ha_lt).2⟩
  let seq : ℕ → { α : List Λ // (visitStages g α).Infinite } :=
    Nat.rec ⟨[], by simp [infinite_univ]⟩ fun _ ih ↦
      let a := (hex_step ih.val ih.property).choose
      ⟨ih.val ++ [a], (hex_step ih.val ih.property).choose_spec.1⟩
  let f : ℕ → Λ := fun k ↦ (hex_step (seq k).val (seq k).property).choose
  have hseq_eq : ∀ n, (seq n).val = pathPrefix f n := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      change (seq k).val ++ [f k] = pathPrefix f (k + 1)
      rw [ih, pathPrefix_succ]
  have hf : IsTruePath g f := by
    rw [isTruePath_iff_forall_succ]
    intro k
    have hspec := (hex_step (seq k).val (seq k).property).choose_spec
    change (visitStages g ((seq k).val ++ [f k])).Infinite ∧
      (⋃ b < f k, visitStages g ((seq k).val ++ [b])).Finite at hspec
    rwa [hseq_eq k] at hspec
  exact ⟨f, hf, fun f' hf' ↦ hf'.eq_of_isTruePath hf⟩

private theorem isTruePath_ite_one {a b : Λ} (hab : a < b) :
    IsTruePath (fun s _ ↦ if s = 1 then a else b) (fun _ ↦ b) ∧
      1 ∈ leftInjuryStages (fun s _ ↦ if s = 1 then a else b) (pathPrefix (fun _ ↦ b) 1) := by
  let g : ℕ → List Λ → Λ := fun s _ ↦ if s = 1 then a else b
  have h1 : 1 ∈ leftInjuryStages g (pathPrefix (fun _ ↦ b) 1) := by
    simp [g, accessiblePath, pathPrefix_const, hab]
  refine ⟨fun n ↦ ⟨?_, ?_⟩, h1⟩
  · refine (infinite_univ.sdiff (finite_Iio (max n 2))).mono fun s hs ↦ ?_
    have hsge : max n 2 ≤ s := Nat.not_lt.mp hs.2
    rw [mem_visitStages_iff_eq_accessiblePrefix, pathPrefix_const, List.length_replicate,
      accessiblePrefix_ite_one_eq_replicate (by omega)]
    exact ⟨by omega, rfl⟩
  · refine ({0, 1} : Set ℕ).toFinite.subset fun s hs ↦ ?_
    by_contra hs01
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hs01
    rw [mem_leftInjuryStages_iff, accessiblePath_def,
      accessiblePrefix_ite_one_eq_replicate hs01.2, ← pathPrefix_const] at hs
    rcases le_total s n with hsn | hns
    · exact hs.not_isPrefix (pathPrefix_isPrefix_of_le _ hsn)
    · exact hs.not_isPrefix_symm (pathPrefix_isPrefix_of_le _ hns)
end TruePathLinearOrder

section FiniteOutcome
variable {Λ : Type*} [LinearOrder Λ] [Finite Λ]

/-- **True-path existence and uniqueness for finite outcome alphabets.** Over any finite linearly
ordered outcome alphabet `Λ`, every stage outcome rule `g : ℕ → List Λ → Λ` (whose existence
already witnesses nonemptiness of `Λ` via `g 0 []`) admits a unique true path. -/
theorem existsUnique_isTruePath (g : ℕ → List Λ → Λ) : ∃! f : ℕ → Λ, IsTruePath g f :=
  existsUnique_isTruePath_of_locallyBounded fun _ _ ↦
    ⟨univ, finite_univ, isLowerSet_univ, by simp⟩

/-- The unique true path `f_g : ℕ → Λ` of a stage outcome rule `g` over a finite linearly ordered
outcome alphabet `Λ`. -/
noncomputable def truePath (g : ℕ → List Λ → Λ) : ℕ → Λ := (existsUnique_isTruePath g).choose

/-- `truePath g` satisfies `IsTruePath g`. -/
@[simp] theorem isTruePath_truePath (g : ℕ → List Λ → Λ) : IsTruePath g (truePath g) :=
  (existsUnique_isTruePath g).choose_spec.1

/-- An infinite path equals `truePath g` if and only if it is a true path for `g`. -/
theorem truePath_eq_iff {g : ℕ → List Λ → Λ} {f : ℕ → Λ} : truePath g = f ↔ IsTruePath g f :=
  ⟨fun h ↦ h ▸ isTruePath_truePath g,
    fun hf ↦ (isTruePath_truePath g).eq_of_isTruePath hf⟩

/-- Every prefix along `truePath g` is visited infinitely often. -/
theorem infinite_visitStages_truePath (g : ℕ → List Λ → Λ) (n : ℕ) :
    (visitStages g (pathPrefix (truePath g) n)).Infinite :=
  (isTruePath_truePath g).infinite_visitStages n

/-- Every prefix along `truePath g` is injured from the left only finitely often. -/
theorem finite_leftInjuryStages_truePath (g : ℕ → List Λ → Λ) (n : ℕ) :
    (leftInjuryStages g (pathPrefix (truePath g) n)).Finite :=
  (isTruePath_truePath g).finite_leftInjuryStages n
end FiniteOutcome

section NatOutcome

/-- **True-path existence and uniqueness over `ℕ`.** When outcomes along every infinitely visited
node `α : List ℕ` are eventually bounded on `visitStages g α`, `g` admits a unique true path. -/
theorem existsUnique_isTruePath_nat {g : ℕ → List ℕ → ℕ}
    (hbdd : ∀ α : List ℕ, (visitStages g α).Infinite →
      ∃ B : ℕ, ∀ᶠ s in Filter.atTop, s ∈ visitStages g α → g s α ≤ B) :
    ∃! f : ℕ → ℕ, IsTruePath g f := by
  refine existsUnique_isTruePath_of_locallyBounded fun α hinf ↦ ?_
  obtain ⟨B, hB⟩ := hbdd α hinf
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hB
  refine ⟨Iic B, finite_Iic B, IsLowerSet.Iic B, (finite_Iio N).subset ?_⟩
  rintro s ⟨hsV, hsB⟩
  rw [mem_Iio]
  by_contra hge
  exact hsB (hN s (Nat.not_lt.mp hge) hsV)
end NatOutcome

section IsTruePathNontrivial
variable (Λ : Type*) [LinearOrder Λ] [Nontrivial Λ]

/-- Non-vacuity witness for `IsTruePath`: over any nontrivial linearly ordered outcome alphabet,
there exists a stage outcome rule `g` and a true path `f` experiencing a genuine left-injury stage
(`(leftInjuryStages g (pathPrefix f 1)).Nonempty`). -/
theorem exists_isTruePath : ∃ (g : ℕ → List Λ → Λ) (f : ℕ → Λ),
      IsTruePath g f ∧ (leftInjuryStages g (pathPrefix f 1)).Nonempty := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Λ
  rcases lt_or_gt_of_ne hxy with h | h <;>
    exact ⟨_, _, (isTruePath_ite_one h).1, ⟨1, (isTruePath_ite_one h).2⟩⟩

/-- Non-tautology witness for `IsTruePath`: over any nontrivial linearly ordered outcome alphabet,
there exists a stage outcome rule `g` admitting both a true path `f₁` and a path `f₂` failing
`IsTruePath g f₂`. -/
theorem exists_not_isTruePath : ∃ (g : ℕ → List Λ → Λ) (f₁ f₂ : ℕ → Λ),
      IsTruePath g f₁ ∧ ¬ IsTruePath g f₂ := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Λ
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨_, _, fun _ ↦ x, (isTruePath_ite_one h).1,
      fun hx ↦ h.ne (congrFun (hx.eq_of_isTruePath (isTruePath_ite_one h).1) 0)⟩
  · exact ⟨_, _, fun _ ↦ y, (isTruePath_ite_one h).1,
      fun hy ↦ h.ne (congrFun (hy.eq_of_isTruePath (isTruePath_ite_one h).1) 0)⟩
end IsTruePathNontrivial

/-! ### Finite left-injury tree-epoch counting and stabilization -/

section EpochBound

/-- **Separation counting bound.** If `L : Set ℕ` is finite and any two stages `s₁ < s₂` in
`A : Set ℕ` are strictly separated by an element of `L`, then `A` is finite with
`A.ncard ≤ L.ncard + 1`. -/
theorem finite_and_ncard_le_succ_of_separated {L A : Set ℕ} (hL : L.Finite)
    (hsep : ∀ s₁ ∈ A, ∀ s₂ ∈ A, s₁ < s₂ → ∃ t ∈ L, s₁ < t ∧ t < s₂) :
    A.Finite ∧ A.ncard ≤ L.ncard + 1 := by
  classical
  by_cases hA : A.Nonempty
  · let s₀ := Nat.find hA
    have hs₀ : s₀ ∈ A := Nat.find_spec hA
    have hs₀_min : ∀ s ∈ A, s₀ ≤ s := fun _ hs ↦ Nat.find_min' hA hs
    let F : ℕ → Finset ℕ := fun u ↦ (Finset.range u).filter (· ∈ L)
    let prev : ℕ → ℕ := fun u ↦ (F u).sup id
    have hprev : ∀ {s : ℕ}, s ∈ A → s₀ < s → prev s ∈ L ∧ prev s < s := by
      intro s hs hlt
      obtain ⟨t, htL, -, hts⟩ := hsep s₀ hs₀ s hs hlt
      have htF : t ∈ F s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hts, htL⟩
      obtain ⟨w, hw, hsup⟩ := Finset.exists_mem_eq_sup _ ⟨t, htF⟩ id
      have hpw : prev s = w := by simpa [prev] using hsup
      rw [hpw]
      exact ⟨(Finset.mem_filter.mp hw).2, Finset.mem_range.mp (Finset.mem_filter.mp hw).1⟩
    have hmaps : MapsTo prev (A \ {s₀}) L := fun s ⟨hsA, hne⟩ ↦
      (hprev hsA (lt_of_le_of_ne (hs₀_min s hsA) (Ne.symm hne))).1
    have hstrict :
        ∀ {s₁ s₂ : ℕ}, s₁ ∈ A → s₂ ∈ A → s₀ < s₁ → s₁ < s₂ →
          prev s₁ < prev s₂ := by
      intro s₁ s₂ hs₁ hs₂ h₀₁ h₁₂
      have hp₁ := (hprev hs₁ h₀₁).2
      obtain ⟨t, htL, hs₁t, hts₂⟩ := hsep s₁ hs₁ s₂ hs₂ h₁₂
      have htle : t ≤ prev s₂ :=
        Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hts₂, htL⟩)
      omega
    have hinj : InjOn prev (A \ {s₀}) := by
      rintro s₁ ⟨hs₁A, h₁⟩ s₂ ⟨hs₂A, h₂⟩ heq
      have h₀₁ : s₀ < s₁ := lt_of_le_of_ne (hs₀_min s₁ hs₁A) (Ne.symm h₁)
      have h₀₂ : s₀ < s₂ := lt_of_le_of_ne (hs₀_min s₂ hs₂A) (Ne.symm h₂)
      rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
      exacts [absurd heq (hstrict hs₁A hs₂A h₀₁ hlt).ne, rfl,
        absurd heq.symm (hstrict hs₂A hs₁A h₀₂ hgt).ne]
    have hdiff_fin : (A \ {s₀}).Finite :=
      Finite.of_finite_image (hL.subset hmaps.image_subset) hinj
    have hins : insert s₀ (A \ {s₀}) = A := insert_sdiff_self_of_mem hs₀
    refine ⟨hins ▸ hdiff_fin.insert s₀, ?_⟩
    rw [← hins, ncard_insert_of_notMem (by simp) hdiff_fin, ← hinj.ncard_image]
    exact Nat.add_le_add_right (ncard_le_ncard hmaps.image_subset hL) 1
  · rw [not_nonempty_iff_eq_empty.mp hA]
    simp
variable {Λ : Type*} [LT Λ]

/-- **Finite left-injury tree-epoch bound.** Along a true path `f`, if any two action stages
`s₁ < s₂` in `A_act` are strictly separated by a left-injury stage of `pathPrefix f n`, then
`A_act` is finite with `A_act.ncard ≤ (leftInjuryStages g (pathPrefix f n)).ncard + 1`. -/
theorem IsTruePath.finite_and_ncard_le_succ_leftInjuryStages
    {g : ℕ → List Λ → Λ} {f : ℕ → Λ} (hf : IsTruePath g f) (n : ℕ) {A_act : Set ℕ}
    (hepoch : ∀ s₁ ∈ A_act, ∀ s₂ ∈ A_act, s₁ < s₂ →
      ∃ t ∈ leftInjuryStages g (pathPrefix f n), s₁ < t ∧ t < s₂) :
    A_act.Finite ∧ A_act.ncard ≤ (leftInjuryStages g (pathPrefix f n)).ncard + 1 :=
  finite_and_ncard_le_succ_of_separated (hf.finite_leftInjuryStages n) hepoch

/-- **True-path stabilization stage.** Under the tree-epoch separation hypothesis along a true path
`f`, there exists a stage `s_star` after which neither left-injuries nor actions in `A_act` occur,
while infinitely many visit stages of `pathPrefix f n` occur at or after `s_star`. -/
theorem IsTruePath.exists_stabilization_stage {g : ℕ → List Λ → Λ} {f : ℕ → Λ}
    (hf : IsTruePath g f) (n : ℕ) {A_act : Set ℕ}
    (hepoch : ∀ s₁ ∈ A_act, ∀ s₂ ∈ A_act, s₁ < s₂ →
      ∃ t ∈ leftInjuryStages g (pathPrefix f n), s₁ < t ∧ t < s₂) :
    ∃ s_star, (∀ s ≥ s_star, s ∉ leftInjuryStages g (pathPrefix f n) ∧ s ∉ A_act) ∧
      {s | s_star ≤ s ∧ s ∈ visitStages g (pathPrefix f n)}.Infinite := by
  classical
  have hL_fin : (leftInjuryStages g (pathPrefix f n)).Finite := hf.finite_leftInjuryStages n
  have hA_fin : A_act.Finite := (hf.finite_and_ncard_le_succ_leftInjuryStages n hepoch).1
  have hU_fin : (leftInjuryStages g (pathPrefix f n) ∪ A_act).Finite := hL_fin.union hA_fin
  let s_star : ℕ := hU_fin.toFinset.sup id + 1
  refine ⟨s_star, fun s hs ↦ ⟨?_, ?_⟩, ?_⟩
  · intro hsL
    have hle : s ≤ hU_fin.toFinset.sup id :=
      Finset.le_sup (f := id) (hU_fin.mem_toFinset.mpr (Or.inl hsL))
    omega
  · intro hsA
    have hle : s ≤ hU_fin.toFinset.sup id :=
      Finset.le_sup (f := id) (hU_fin.mem_toFinset.mpr (Or.inr hsA))
    omega
  · refine ((hf.infinite_visitStages n).sdiff (finite_Iio s_star)).mono ?_
    rintro s ⟨hsV, hsIio⟩
    exact ⟨Nat.not_lt.mp hsIio, hsV⟩
end EpochBound
end PaperLib.Priority
