module

public import PaperLib.Computability.ContextFree.Closure
public import PaperLib.GroupTheory.Semigroup.InversePresentation

import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Word and Co-Word Problems of Monoids, Inverse Monoids, and Groups

This module formalizes word and co-word problems of monoids, inverse monoids, and groups on top of
`PaperLib.Computability.ContextFree.Closure` and
`PaperLib.GroupTheory.Semigroup.InversePresentation`: delimiter regular languages over `Option α`
(`Language.singleNoneLanguage`, `Language.notSingleNoneLanguage`, `Language.endNoneLanguage`),
monoid/inverse-monoid/group word and co-word problems (`Monoid.wordProblem`,
`Monoid.coWordProblemRev`, `Monoid.IsCoContextFreeMonoid`, `InverseMonoid.symmWordProblem`,
`InverseMonoid.coWordProblem`, `Group.wordProblemOne`, `Group.coWordProblemOne`,
`Group.symmWordProblem`, `Group.coWordProblem`, `Group.IsCoContextFreeGroup`), mutual equivalences
via `List.mapAfterFirstNone` and Bar-Hillel intersection, Holt–Rees–Röver–Thomas generating-set
invariance, and explicit Dyck and reduced-spine grammars proving context-freeness of the co-word
problem of finitely generated free groups (`FreeGroup.isCoContextFreeGroup`,
`FreeGroup.isCoContextFreeMonoid`).

## Main declarations

* `Language.singleNoneLanguage`, `Language.notSingleNoneLanguage`, `Language.endNoneLanguage`,
  `Language.isRegular_singleNoneLanguage`, `Language.isRegular_notSingleNoneLanguage`,
  `Language.isRegular_endNoneLanguage`, `Language.mem_singleNoneLanguage_iff`,
  `Language.append_none_append_inj`.
* `Monoid.wordProblem`, `Monoid.coWordProblemRev`, `Monoid.IsCoContextFreeMonoid`,
  `Monoid.isContextFree_coWordProblemRev_iff_of_generating`,
  `Monoid.isCoContextFree_wordProblem_iff_of_generating`.
* `InverseMonoid.signedGen`, `InverseMonoid.symmWordProblem`, `InverseMonoid.coWordProblem`,
  `FreeInverseMonoid.evalSignedWord_of`,
  `InverseMonoid.isContextFree_coWordProblem_iff_of_generating`,
  `InverseMonoid.isCoContextFree_symmWordProblem_iff_of_generating`,
  `InverseMonoid.isContextFree_coWordProblem_iff_isCoContextFreeMonoid`.
* `Group.wordProblemOne`, `Group.coWordProblemOne`, `Group.symmWordProblem`, `Group.coWordProblem`,
  `Group.IsCoContextFreeGroup`, `Group.isContextFree_coWordProblemOne_iff_coWordProblem`,
  `Group.isContextFree_coWordProblemOne_iff_of_generating`,
  `Group.isCoContextFreeGroup_iff_isCoContextFreeMonoid`.
* `FreeGroup.wordProblemOneCFG`, `FreeGroup.language_wordProblemOneCFG`,
  `FreeGroup.isContextFree_wordProblemOne`, `FreeGroup.coWordProblemOneCFG`,
  `FreeGroup.language_coWordProblemOneCFG`, `FreeGroup.isContextFree_coWordProblemOne`,
  `FreeGroup.isContextFree_coWordProblem`, `FreeGroup.isCoContextFree_symmWordProblem`,
  `FreeGroup.isCoContextFreeGroup`, `FreeGroup.isCoContextFreeMonoid`.

## References

* Tara Macalister Brough, Marianne Johnson, Mark Kambites, Carl-Fredrik Nyberg-Brodda, *Free
  inverse monoids are co-context-free*, arXiv:2511.00566 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped Computability

/-! ### Delimiter regular languages and unique splitting -/

namespace Language

section Delimiter
/-- Language over `Option α` of words containing the delimiter `none` exactly once. -/
def singleNoneLanguage (α : Type*) : Language (Option α) := {w | w.countP Option.isNone = 1}

theorem singleNoneLanguage_def (α : Type*) :
    singleNoneLanguage α = {w | w.countP Option.isNone = 1} := rfl

@[simp, grind =] theorem mem_singleNoneLanguage_iff_countP {α : Type*} {w : List (Option α)} :
    w ∈ singleNoneLanguage α ↔ w.countP Option.isNone = 1 := Iff.rfl

/-- Language over `Option α` of words not containing `none` exactly once. -/
def notSingleNoneLanguage (α : Type*) : Language (Option α) := {w | w.countP Option.isNone ≠ 1}

theorem notSingleNoneLanguage_def (α : Type*) :
    notSingleNoneLanguage α = {w | w.countP Option.isNone ≠ 1} := rfl

@[simp, grind =] theorem mem_notSingleNoneLanguage_iff {α : Type*} {w : List (Option α)} :
    w ∈ notSingleNoneLanguage α ↔ w.countP Option.isNone ≠ 1 := Iff.rfl

@[simp, grind =] theorem compl_singleNoneLanguage (α : Type*) :
    (singleNoneLanguage α)ᶜ = notSingleNoneLanguage α := rfl

/-- Language over `Option α` of words ending in a single trailing `none` delimiter. -/
def endNoneLanguage (α : Type*) : Language (Option α) :=
  {w | ∃ u : List α, w = u.map some ++ [none]}

theorem endNoneLanguage_def (α : Type*) :
    endNoneLanguage α = {w | ∃ u : List α, w = u.map some ++ [none]} := rfl

@[simp, grind =] theorem mem_endNoneLanguage_iff {α : Type*} {w : List (Option α)} :
    w ∈ endNoneLanguage α ↔ ∃ u : List α, w = u.map some ++ [none] := Iff.rfl

/-- Uniqueness of the single-delimiter decomposition `u.map some ++ [none] ++ v.map some`. -/
theorem append_none_append_inj {α : Type*} {u₁ u₂ v₁ v₂ : List α} :
    u₁.map some ++ [none] ++ v₁.map some = u₂.map some ++ [none] ++ v₂.map some ↔
      u₁ = u₂ ∧ v₁ = v₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  induction u₁ generalizing u₂ with
  | nil => cases u₂ with
    | nil =>
      simp only [List.map_nil, List.nil_append, List.singleton_append, List.cons.injEq,
        true_and] at h
      exact ⟨rfl, List.map_injective_iff.mpr (Option.some_injective α) h⟩
    | cons _ _ => simp at h
  | cons a u₁ ih => cases u₂ with
    | nil => simp at h
    | cons b u₂ =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Option.some.injEq] at h
      obtain ⟨rfl, hr⟩ := h; obtain ⟨rfl, rfl⟩ := ih hr; exact ⟨rfl, rfl⟩

/-- Decomposition characterization of `singleNoneLanguage α`. -/
theorem mem_singleNoneLanguage_iff {α : Type*} {w : List (Option α)} :
    w ∈ singleNoneLanguage α ↔ ∃ u v : List α, w = u.map some ++ [none] ++ v.map some := by
  rw [mem_singleNoneLanguage_iff_countP]
  refine ⟨fun h ↦ ?_, fun ⟨u, v, hw⟩ ↦ by
    subst hw; simp [List.countP_append, List.countP_map, Function.comp_def]⟩
  induction w with
  | nil => simp at h
  | cons x w ih => cases x with
    | none =>
      have hs := List.countP_eq_zero.mp (by simpa [List.countP_cons] using h :
        w.countP Option.isNone = 0)
      have hv : ∃ v : List α, w = v.map some := by
        clear h ih; induction w with
        | nil => exact ⟨[], rfl⟩
        | cons z _ ihw =>
          obtain ⟨v, hv⟩ := ihw fun y hy ↦ hs y (List.mem_cons_of_mem _ hy)
          cases z with
          | none => exact False.elim (hs none List.mem_cons_self rfl)
          | some a => exact ⟨a :: v, by simp [hv]⟩
      obtain ⟨v, rfl⟩ := hv; exact ⟨[], v, rfl⟩
    | some a =>
      obtain ⟨u, v, rfl⟩ := ih (by simpa [List.countP_cons] using h)
      exact ⟨a :: u, v, rfl⟩

/-- Over an arbitrary alphabet `α`, `singleNoneLanguage α` is regular. -/
theorem isRegular_singleNoneLanguage (α : Type*) : (singleNoneLanguage α).IsRegular := by
  let M : DFA (Option α) (Fin 3) :=
    { start := 0, accept := {1}
      step := fun q x ↦ match x with | some _ => q | none => if q = 0 then 1 else 2 }
  have h2 : ∀ w : List (Option α), M.evalFrom 2 w = 2 := by
    intro w; induction w with | nil => rfl | cons x _ ih => cases x <;> simpa [M] using ih
  have h1 : ∀ w : List (Option α), M.evalFrom 1 w = 1 ↔ w.countP Option.isNone = 0 := by
    intro w; induction w with
    | nil => simp [M]
    | cons x w ih => cases x with
      | none =>
        have hst : M.step 1 none = 2 := rfl; rw [DFA.evalFrom_cons, hst, h2]; simp
      | some a =>
        have hst : M.step 1 (some a) = 1 := rfl
        rw [DFA.evalFrom_cons, hst, ih, List.countP_cons_of_neg (by simp)]
  refine ⟨Fin 3, inferInstance, M, ext fun w ↦ ?_⟩
  rw [DFA.mem_accepts, DFA.eval, Set.mem_singleton_iff, mem_singleNoneLanguage_iff_countP]
  induction w with
  | nil => simp [M]
  | cons x _ ih => cases x with
    | none =>
      have hst : M.step 0 none = 1 := rfl
      rw [DFA.evalFrom_cons, hst, h1, List.countP_cons_of_pos (by simp)]; omega
    | some a =>
      have hst : M.step 0 (some a) = 0 := rfl
      rw [DFA.evalFrom_cons, hst, ih, List.countP_cons_of_neg (by simp)]

/-- Over an arbitrary alphabet `α`, `notSingleNoneLanguage α` is regular. -/
theorem isRegular_notSingleNoneLanguage (α : Type*) : (notSingleNoneLanguage α).IsRegular :=
  compl_singleNoneLanguage α ▸ (isRegular_singleNoneLanguage α).compl

/-- Over an arbitrary alphabet `α`, `endNoneLanguage α` is regular. -/
theorem isRegular_endNoneLanguage (α : Type*) : (endNoneLanguage α).IsRegular := by
  let M : DFA (Option α) (Fin 3) :=
    { start := 0, accept := {1}
      step := fun q x ↦ if q = 0 then match x with | some _ => 0 | none => 1 else 2 }
  have h2 : ∀ w : List (Option α), M.evalFrom 2 w = 2 := by
    intro w; induction w with | nil => rfl | cons x _ ih =>
      have hst : M.step 2 x = 2 := by simp [M]
      rw [DFA.evalFrom_cons, hst, ih]
  have h1 : ∀ w : List (Option α), M.evalFrom 1 w = 1 ↔ w = [] := by
    intro w; cases w with | nil => simp | cons x _ =>
      have hst : M.step 1 x = 2 := by simp [M]
      rw [DFA.evalFrom_cons, hst, h2]; simp
  refine ⟨Fin 3, inferInstance, M, ext fun w ↦ ?_⟩
  rw [DFA.mem_accepts, DFA.eval, Set.mem_singleton_iff, mem_endNoneLanguage_iff]
  induction w with
  | nil => simp [M]
  | cons x _ ih => cases x with
    | none =>
      have hst : M.step 0 none = 1 := by simp [M]
      rw [DFA.evalFrom_cons, hst, h1]
      exact ⟨fun h ↦ ⟨[], by simp [h]⟩, fun ⟨u, hu⟩ ↦ by cases u <;> simp_all⟩
    | some a =>
      have hst : M.step 0 (some a) = 0 := by simp [M]
      rw [DFA.evalFrom_cons, hst, ih]
      refine ⟨fun ⟨u, hu⟩ ↦ ⟨a :: u, by simp [hu]⟩, fun ⟨u, hu⟩ ↦ ?_⟩
      cases u with | nil => simp at hu | cons _ u =>
        simp only [List.map_cons, List.cons_append, List.cons.injEq, Option.some.injEq] at hu
        exact ⟨u, hu.2⟩
end Delimiter
end Language
/-! ### Word and co-word problems of monoids, inverse monoids, and groups -/

namespace Monoid

section Definitions
variable {M : Type*} [Monoid M] {A : Type*} (gen : A → M)

/-- Reversal-form **monoid word problem** of `(M, A)`: `{u # vʳᵉᵛ | lift gen u = lift gen v}`. -/
def wordProblem : Language (Option A) :=
  {w | ∃ u v : List A, FreeMonoid.lift gen (.ofList u) = FreeMonoid.lift gen (.ofList v) ∧
    w = u.map some ++ [none] ++ (v.map some).reverse}

theorem wordProblem_def : wordProblem gen = {w | ∃ u v : List A,
    FreeMonoid.lift gen (.ofList u) = FreeMonoid.lift gen (.ofList v) ∧
      w = u.map some ++ [none] ++ (v.map some).reverse} := rfl

@[simp, grind =] theorem mem_wordProblem_iff {w : List (Option A)} :
    w ∈ wordProblem gen ↔ ∃ u v : List A,
      FreeMonoid.lift gen (.ofList u) = FreeMonoid.lift gen (.ofList v) ∧
        w = u.map some ++ [none] ++ (v.map some).reverse := Iff.rfl

/-- Reversal-form **monoid co-word problem** of `(M, A)`: `{u # vʳᵉᵛ | lift gen u ≠ lift gen v}`.
-/
def coWordProblemRev : Language (Option A) :=
  {w | ∃ u v : List A, FreeMonoid.lift gen (.ofList u) ≠ FreeMonoid.lift gen (.ofList v) ∧
    w = u.map some ++ [none] ++ (v.map some).reverse}

theorem coWordProblemRev_def : coWordProblemRev gen = {w | ∃ u v : List A,
    FreeMonoid.lift gen (.ofList u) ≠ FreeMonoid.lift gen (.ofList v) ∧
      w = u.map some ++ [none] ++ (v.map some).reverse} := rfl

@[simp, grind =] theorem mem_coWordProblemRev_iff {w : List (Option A)} :
    w ∈ coWordProblemRev gen ↔ ∃ u v : List A,
      FreeMonoid.lift gen (.ofList u) ≠ FreeMonoid.lift gen (.ofList v) ∧
        w = u.map some ++ [none] ++ (v.map some).reverse := Iff.rfl
end Definitions
/-- A monoid `M` is **co-context-free** (`IsCoContextFreeMonoid M`) if it admits a finite
generating alphabet `A : Type` whose reversal-form word problem is co-context-free. -/
def IsCoContextFreeMonoid (M : Type*) [Monoid M] : Prop :=
  ∃ (A : Type) (_ : Finite A) (gen : A → M),
    Function.Surjective (FreeMonoid.lift gen) ∧ (wordProblem gen).IsCoContextFree

theorem isCoContextFreeMonoid_def (M : Type*) [Monoid M] :
    IsCoContextFreeMonoid M = ∃ (A : Type) (_ : Finite A) (gen : A → M),
      Function.Surjective (FreeMonoid.lift gen) ∧ (wordProblem gen).IsCoContextFree := rfl

@[simp, grind =] theorem isCoContextFreeMonoid_iff {M : Type*} [Monoid M] :
    IsCoContextFreeMonoid M ↔ ∃ (A : Type) (_ : Finite A) (gen : A → M),
      Function.Surjective (FreeMonoid.lift gen) ∧ (wordProblem gen).IsCoContextFree := Iff.rfl
section Equivalences
variable {M : Type*} [Monoid M] {A : Type*} (gen : A → M)
private lemma mem_wp_or_cowp_iff {w : List (Option A)} :
    (w ∈ wordProblem gen ∨ w ∈ coWordProblemRev gen) ↔ w ∈ Language.singleNoneLanguage A := by
  rw [Language.mem_singleNoneLanguage_iff]
  refine ⟨fun h ↦ ?_, fun ⟨u, y, hw⟩ ↦ ?_⟩
  · rcases h with ⟨u, v, -, rfl⟩ | ⟨u, v, -, rfl⟩ <;> exact ⟨u, v.reverse, by simp⟩
  · by_cases h : FreeMonoid.lift gen (.ofList u) = FreeMonoid.lift gen (.ofList y.reverse)
    · exact Or.inl ⟨u, y.reverse, h, by simp [hw]⟩
    · exact Or.inr ⟨u, y.reverse, h, by simp [hw]⟩

/-- The complement of `Monoid.wordProblem gen + Monoid.coWordProblemRev gen` is
`Language.notSingleNoneLanguage A`. -/
theorem compl_wordProblem_add_coWordProblemRev :
    (wordProblem gen + coWordProblemRev gen)ᶜ = Language.notSingleNoneLanguage A := by
  ext w; change ¬(w ∈ wordProblem gen ∨ w ∈ coWordProblemRev gen) ↔ _
  rw [mem_wp_or_cowp_iff, Language.mem_notSingleNoneLanguage_iff,
    Language.mem_singleNoneLanguage_iff_countP]

/-- Over any alphabet `A`, `(Monoid.wordProblem gen + Monoid.coWordProblemRev gen)ᶜ` is regular. -/
theorem isRegular_compl_wordProblem_add_coWordProblemRev :
    (wordProblem gen + coWordProblemRev gen)ᶜ.IsRegular :=
  compl_wordProblem_add_coWordProblemRev gen ▸ Language.isRegular_notSingleNoneLanguage A

/-- `Monoid.coWordProblemRev gen` equals
`(Monoid.wordProblem gen)ᶜ ⊓ Language.singleNoneLanguage A`. -/
theorem coWordProblemRev_eq_compl_wordProblem_inf_singleNoneLanguage :
    coWordProblemRev gen = (wordProblem gen)ᶜ ⊓ Language.singleNoneLanguage A := by
  ext w; change w ∈ coWordProblemRev gen ↔ w ∉ wordProblem gen ∧ w ∈ Language.singleNoneLanguage A
  rw [mem_coWordProblemRev_iff, mem_wordProblem_iff, Language.mem_singleNoneLanguage_iff]
  refine ⟨?_, fun ⟨hnw, u, y, hw⟩ ↦
    ⟨u, y.reverse, fun heq ↦ hnw ⟨u, y.reverse, heq, by simp [hw]⟩, by simp [hw]⟩⟩
  rintro ⟨u, v, hne, rfl⟩
  refine ⟨fun ⟨u', v', heq, hword⟩ ↦ ?_, u, v.reverse, by simp⟩
  rw [← List.map_reverse, ← List.map_reverse, Language.append_none_append_inj,
    List.reverse_inj] at hword
  obtain ⟨rfl, rfl⟩ := hword; exact hne heq

/-- The complement `(Monoid.wordProblem gen)ᶜ` equals
`Monoid.coWordProblemRev gen + Language.notSingleNoneLanguage A`. -/
theorem compl_wordProblem_eq_coWordProblemRev_add_notSingleNoneLanguage :
    (wordProblem gen)ᶜ = coWordProblemRev gen + Language.notSingleNoneLanguage A := by
  ext w; rw [Language.mem_add, coWordProblemRev_eq_compl_wordProblem_inf_singleNoneLanguage,
    Language.mem_inf, ← Language.compl_singleNoneLanguage]
  change w ∉ wordProblem gen ↔
    (w ∉ wordProblem gen ∧ w ∈ Language.singleNoneLanguage A) ∨ w ∉ Language.singleNoneLanguage A
  have hsub : w ∈ wordProblem gen → w ∈ Language.singleNoneLanguage A := fun h ↦
    (mem_wp_or_cowp_iff gen).mp (Or.inl h)
  refine ⟨fun hw ↦ ?_, fun h ↦ ?_⟩
  · by_cases hs : w ∈ Language.singleNoneLanguage A
    · exact Or.inl ⟨hw, hs⟩
    · exact Or.inr hs
  · rcases h with ⟨hw, -⟩ | hns
    · exact hw
    · exact fun hw ↦ hns (hsub hw)

/-- For any `A`, if `Monoid.wordProblem gen` is co-context-free, then `Monoid.coWordProblemRev gen`
is context-free. -/
theorem isContextFree_coWordProblemRev_of_isCoContextFree_wordProblem
    (h : (wordProblem gen).IsCoContextFree) : (coWordProblemRev gen).IsContextFree :=
  coWordProblemRev_eq_compl_wordProblem_inf_singleNoneLanguage gen ▸
    h.inf_isRegular (Language.isRegular_singleNoneLanguage A)

/-- For finite `A`, `Monoid.wordProblem gen` is co-context-free if and only if
`Monoid.coWordProblemRev gen` is context-free. -/
theorem isCoContextFree_wordProblem_iff_isContextFree_coWordProblemRev [Finite A] :
    (wordProblem gen).IsCoContextFree ↔ (coWordProblemRev gen).IsContextFree := by
  refine ⟨isContextFree_coWordProblemRev_of_isCoContextFree_wordProblem gen, fun h ↦ ?_⟩
  rw [Language.isCoContextFree_iff, compl_wordProblem_eq_coWordProblemRev_add_notSingleNoneLanguage]
  exact h.add (Language.isRegular_notSingleNoneLanguage A).isContextFree
end Equivalences
section Invariance
private lemma lift_flatMap_eq {M A B : Type*} [Monoid M] {genA : A → M} {genB : B → M}
    {φ : B → List A} (hφ : ∀ b : B, FreeMonoid.lift genA (.ofList (φ b)) = genB b)
    (w : List B) :
    FreeMonoid.lift genA (.ofList (w.flatMap φ)) = FreeMonoid.lift genB (.ofList w) := by
  induction w with
  | nil => simp
  | cons b _ ih =>
    rw [List.flatMap_cons, FreeMonoid.ofList_append, map_mul, hφ b, ih, FreeMonoid.ofList_cons,
      map_mul, FreeMonoid.lift_eval_of]

private lemma reverse_flatMap_eq {A B : Type*} (φ : B → List A) (v : List B) :
    v.reverse.flatMap (fun b ↦ (φ b).reverse) = (v.flatMap φ).reverse := by
  induction v with | nil => simp | cons _ _ ih => simp [List.flatMap_append, ih]

private lemma countP_isNone_flatMap_opt {α β : Type*} (g : α → List β) (w : List (Option α)) :
    (w.flatMap (Option.elim' [none] fun a ↦ (g a).map some)).countP Option.isNone =
      w.countP Option.isNone := by
  induction w with
  | nil => simp
  | cons x _ ih => cases x <;> simp [List.countP_append, List.countP_map, ih]

/-- **Generating-set invariance for monoids (one direction)**: if `genA : A → M` generates `M`,
`B` is finite, and `Monoid.coWordProblemRev genA` is context-free, then
`Monoid.coWordProblemRev genB` is context-free for any `genB : B → M`. -/
theorem isContextFree_coWordProblemRev_of_surjective {M : Type*} [Monoid M] {A B : Type*}
    [Finite B] {genA : A → M} (genB : B → M) (hsurjA : Function.Surjective (FreeMonoid.lift genA))
    (hcf : (coWordProblemRev genA).IsContextFree) : (coWordProblemRev genB).IsContextFree := by
  classical
  have hlift : ∀ b : B, ∃ u : List A, FreeMonoid.lift genA (.ofList u) = genB b := fun b ↦
    let ⟨u, hu⟩ := hsurjA (genB b); ⟨u.toList, hu⟩
  let φ : B → List A := fun b ↦ Classical.choose (hlift b)
  have hφ : ∀ b : B, FreeMonoid.lift genA (.ofList (φ b)) = genB b :=
    fun b ↦ Classical.choose_spec (hlift b)
  let flip : B × Bool → B × Bool := fun p ↦ (p.1, !p.2)
  have hflip : Function.Involutive flip := by rintro ⟨_, c⟩; cases c <;> rfl
  let embed : Option B → List (Option (B × Bool)) :=
    Option.elim' [none] fun b ↦ [some (b, false)]
  let subst : Option (B × Bool) → List (Option A) :=
    Option.elim' [none] fun p ↦ (cond p.2 (φ p.1).reverse (φ p.1)).map some
  let L₁ : Language (Option (B × Bool)) := {z | z.flatMap subst ∈ coWordProblemRev genA}
  let L₃ : Language (Option B) := {w | w.flatMap embed ∈ List.mapAfterFirstNone flip '' L₁}
  have hL₃ : L₃.IsContextFree :=
    ((hcf.preimage_flatMap subst).image_mapAfterFirstNone flip).preimage_flatMap embed
  have heval : ∀ u v : List B,
      (List.mapAfterFirstNone flip
        ((u.map some ++ [none] ++ (v.map some).reverse).flatMap embed)).flatMap subst =
      (u.flatMap φ).map some ++ [none] ++ ((v.flatMap φ).map some).reverse := by
    intro u v
    have ha : ∀ xs : List B, (xs.map some).flatMap embed =
        (xs.map fun b ↦ (b, false)).map some := fun xs ↦ by
      induction xs with | nil => rfl | cons _ _ ih => rw [List.map_cons, List.flatMap_cons, ih]; rfl
    have h1 : (u.map some ++ [none] ++ (v.map some).reverse).flatMap embed =
        (u.map fun b ↦ (b, false)).map some ++ none ::
          (v.reverse.map fun b ↦ (b, false)).map some := by
      rw [List.flatMap_append, List.flatMap_append, ha u, ← List.map_reverse, ha v.reverse]
      simp [embed]
    rw [h1, List.mapAfterFirstNone_map_some_append_none_append]
    have hsub : ∀ ys : List (B × Bool), (ys.map some).flatMap subst =
        (ys.flatMap fun p ↦ cond p.2 (φ p.1).reverse (φ p.1)).map some := fun ys ↦ by
      induction ys with
      | nil => rfl
      | cons _ _ ih =>
        rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.map_append, ih]; rfl
    have hpre : (u.map fun b ↦ (b, false)).flatMap (fun p ↦ cond p.2 (φ p.1).reverse (φ p.1)) =
        u.flatMap φ := by
      clear h1; induction u with
      | nil => rfl
      | cons _ _ ih => rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, ih]; rfl
    have hpost : ((v.reverse.map fun b ↦ (b, false)).map flip).flatMap
        (fun p ↦ cond p.2 (φ p.1).reverse (φ p.1)) = (v.flatMap φ).reverse := by
      rw [← reverse_flatMap_eq φ v]
      induction v.reverse with
      | nil => rfl
      | cons _ _ ih =>
        rw [List.map_cons, List.map_cons, List.flatMap_cons, List.flatMap_cons, ih]; rfl
    rw [List.flatMap_append, List.flatMap_cons, hsub, List.map_map,
      show Option.map flip ∘ some = some ∘ flip from rfl, ← List.map_map, hsub,
      hpre, hpost, List.map_reverse, ← List.append_assoc]
    rfl
  have heq : L₃ = coWordProblemRev genB := by
    ext w
    change (∃ z, z.flatMap subst ∈ coWordProblemRev genA ∧
      List.mapAfterFirstNone flip z = w.flatMap embed) ↔ w ∈ coWordProblemRev genB
    have hL₂ : ∀ u₀ : List (Option (B × Bool)),
        (∃ z, z.flatMap subst ∈ coWordProblemRev genA ∧ List.mapAfterFirstNone flip z = u₀) ↔
          (List.mapAfterFirstNone flip u₀).flatMap subst ∈ coWordProblemRev genA := fun u₀ ↦
      ⟨fun ⟨z, hz, h⟩ ↦ h ▸ (List.mapAfterFirstNone_involutive hflip z).symm ▸ hz,
        fun hu ↦ ⟨List.mapAfterFirstNone flip u₀, hu, List.mapAfterFirstNone_involutive hflip u₀⟩⟩
    rw [hL₂]
    refine ⟨fun hw ↦ ?_, fun ⟨u, v, hne, hw⟩ ↦ by
      rw [hw, heval u v]; exact ⟨u.flatMap φ, v.flatMap φ,
        by rwa [lift_flatMap_eq hφ, lift_flatMap_eq hφ], rfl⟩⟩
    have hcnt : ((List.mapAfterFirstNone flip (w.flatMap embed)).flatMap subst).countP
        Option.isNone = 1 :=
      Language.mem_singleNoneLanguage_iff_countP.mp ((mem_wp_or_cowp_iff genA).mp (Or.inr hw))
    have hc1 := countP_isNone_flatMap_opt (fun p ↦ cond p.2 (φ p.1).reverse (φ p.1))
      (List.mapAfterFirstNone flip (w.flatMap embed))
    have hc2 : (List.mapAfterFirstNone flip (w.flatMap embed)).countP Option.isNone =
        (w.flatMap embed).countP Option.isNone := by
      clear hw hcnt hc1; induction w.flatMap embed with
      | nil => rfl
      | cons x _ ih => cases x <;> simp [List.countP_map, Function.comp_def, ih]
    have hc3 := countP_isNone_flatMap_opt (fun b ↦ [(b, false)]) w
    have hcntW : w.countP Option.isNone = 1 := by
      change (w.flatMap embed).countP Option.isNone = w.countP Option.isNone at hc3
      change ((List.mapAfterFirstNone flip (w.flatMap embed)).flatMap subst).countP
        Option.isNone = _ at hc1
      omega
    obtain ⟨u, y, rfl⟩ := Language.mem_singleNoneLanguage_iff.mp hcntW
    have hy : u.map some ++ [none] ++ y.map some =
        u.map some ++ [none] ++ (y.reverse.map some).reverse := by simp
    rw [hy, heval u y.reverse] at hw
    obtain ⟨u', v', hne, heq'⟩ := hw
    rw [← List.map_reverse, ← List.map_reverse, Language.append_none_append_inj] at heq'
    obtain ⟨rfl, hv'⟩ := heq'
    have hv : v' = y.reverse.flatMap φ := List.reverse_injective hv'.symm
    subst hv; rw [lift_flatMap_eq hφ, lift_flatMap_eq hφ] at hne
    exact ⟨u, y.reverse, hne, by simp⟩
  exact heq ▸ hL₃

/-- **Generating-set invariance for monoids (context-free co-word problem)**. -/
theorem isContextFree_coWordProblemRev_iff_of_generating {M : Type*} [Monoid M] {A B : Type*}
    [Finite A] [Finite B] {genA : A → M} {genB : B → M}
    (hsurjA : Function.Surjective (FreeMonoid.lift genA))
    (hsurjB : Function.Surjective (FreeMonoid.lift genB)) :
    (coWordProblemRev genA).IsContextFree ↔ (coWordProblemRev genB).IsContextFree :=
  ⟨isContextFree_coWordProblemRev_of_surjective genB hsurjA,
    isContextFree_coWordProblemRev_of_surjective genA hsurjB⟩

/-- **Generating-set invariance for monoids (co-context-free word problem)**. -/
theorem isCoContextFree_wordProblem_iff_of_generating {M : Type*} [Monoid M] {A B : Type*}
    [Finite A] [Finite B] {genA : A → M} {genB : B → M}
    (hsurjA : Function.Surjective (FreeMonoid.lift genA))
    (hsurjB : Function.Surjective (FreeMonoid.lift genB)) :
    (wordProblem genA).IsCoContextFree ↔ (wordProblem genB).IsCoContextFree := by
  rw [isCoContextFree_wordProblem_iff_isContextFree_coWordProblemRev,
    isCoContextFree_wordProblem_iff_isContextFree_coWordProblemRev]
  exact isContextFree_coWordProblemRev_iff_of_generating hsurjA hsurjB

/-- Any finite generating family `gen : A → M` with co-context-free `Monoid.wordProblem gen`
witnesses `Monoid.IsCoContextFreeMonoid M`. -/
theorem isCoContextFreeMonoid_of_surjective {M : Type*} [Monoid M] {A : Type*} [Finite A]
    {gen : A → M} (hsurj : Function.Surjective (FreeMonoid.lift gen))
    (hcf : (wordProblem gen).IsCoContextFree) : IsCoContextFreeMonoid M := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  have hsurj' : Function.Surjective (FreeMonoid.lift (gen ∘ e.symm)) := by
    intro m; obtain ⟨u, rfl⟩ := hsurj m; refine ⟨FreeMonoid.ofList (u.toList.map e), ?_⟩
    clear hcf hsurj
    suffices ∀ xs : List A, FreeMonoid.lift (gen ∘ e.symm) (.ofList (xs.map e)) =
        FreeMonoid.lift gen (.ofList xs) from this u.toList
    intro xs; induction xs with
    | nil => simp
    | cons _ _ ih =>
      simp only [List.map_cons, FreeMonoid.ofList_cons, map_mul, FreeMonoid.lift_eval_of,
        Function.comp_apply, Equiv.symm_apply_apply, ih]
  exact ⟨Fin n, inferInstance, gen ∘ e.symm, hsurj',
    (isCoContextFree_wordProblem_iff_of_generating hsurj hsurj').mp hcf⟩

/-- For any finite generating family `gen : A → M`, `Monoid.coWordProblemRev gen` is context-free
if and only if `Monoid.IsCoContextFreeMonoid M`. -/
theorem isContextFree_coWordProblemRev_iff_isCoContextFreeMonoid {M : Type*} [Monoid M]
    {A : Type*} [Finite A] {gen : A → M} (hsurj : Function.Surjective (FreeMonoid.lift gen)) :
    (coWordProblemRev gen).IsContextFree ↔ IsCoContextFreeMonoid M := by
  refine ⟨fun h ↦ isCoContextFreeMonoid_of_surjective hsurj
    ((isCoContextFree_wordProblem_iff_isContextFree_coWordProblemRev gen).mpr h), ?_⟩
  rintro ⟨B, _, genB, hsurjB, hcfB⟩
  exact isContextFree_coWordProblemRev_of_surjective gen hsurjB
    (isContextFree_coWordProblemRev_of_isCoContextFree_wordProblem genB hcfB)

/-- For any finite generating family `gen : A → M`, `Monoid.wordProblem gen` is co-context-free
if and only if `Monoid.IsCoContextFreeMonoid M`. -/
theorem isCoContextFree_wordProblem_iff_isCoContextFreeMonoid {M : Type*} [Monoid M]
    {A : Type*} [Finite A] {gen : A → M} (hsurj : Function.Surjective (FreeMonoid.lift gen)) :
    (wordProblem gen).IsCoContextFree ↔ IsCoContextFreeMonoid M :=
  (isCoContextFree_wordProblem_iff_isContextFree_coWordProblemRev gen).trans
    (isContextFree_coWordProblemRev_iff_isCoContextFreeMonoid hsurj)
end Invariance
end Monoid
/-! ### Inverse monoid word and co-word problems -/

namespace FreeInverseMonoid

/-- Evaluating `FreeInverseMonoid.of` as a signed word recovers `FreeInverseMonoid.mk`. -/
@[simp, grind =]
theorem evalSignedWord_of {X : Type*} (w : FreeMonoid (X × Bool)) :
    evalSignedWord (FreeInverseMonoid.of : X → FreeInverseMonoid X) w = mk w := by
  change evalSignedWordHom (FreeInverseMonoid.of : X → FreeInverseMonoid X) w = mk w
  refine DFunLike.congr_fun ?_ w
  ext ⟨x, b⟩
  change evalSignedWord (FreeInverseMonoid.of : X → FreeInverseMonoid X) (FreeMonoid.of (x, b)) =
    mk (FreeMonoid.of (x, b))
  cases b <;> simp
end FreeInverseMonoid
namespace InverseMonoid

section Definitions
variable {M : Type*} [InverseMonoid M] {X : Type*} (gen : X → M)

/-- Signed generator map `X × Bool → M` sending `(x, true) ↦ gen x` and `(x, false) ↦ star (gen x)`.
-/
def signedGen : X × Bool → M := fun p ↦ cond p.2 (gen p.1) (star (gen p.1))

theorem signedGen_def (p : X × Bool) :
    signedGen gen p = cond p.2 (gen p.1) (star (gen p.1)) := rfl

@[simp, grind =] theorem signedGen_true (x : X) : signedGen gen (x, true) = gen x := rfl

@[simp, grind =] theorem signedGen_false (x : X) : signedGen gen (x, false) = star (gen x) := rfl

@[simp, grind =] theorem lift_signedGen (w : FreeMonoid (X × Bool)) :
    FreeMonoid.lift (signedGen gen) w = FreeInverseMonoid.evalSignedWord gen w := rfl

/-- `FreeInverseMonoid.lift gen` is surjective iff `FreeMonoid.lift (signedGen gen)` is. -/
theorem surjective_lift_iff_surjective_signedGen :
    Function.Surjective (FreeInverseMonoid.lift gen) ↔
      Function.Surjective (FreeMonoid.lift (signedGen gen)) := by
  have hcomp : FreeMonoid.lift (signedGen gen) =
      (FreeInverseMonoid.lift gen).comp FreeInverseMonoid.mk := by
    ext ⟨x, b⟩; cases b <;> simp
  rw [hcomp, MonoidHom.coe_comp]
  exact ⟨fun h ↦ h.comp FreeInverseMonoid.surjective_mk, fun h ↦ h.of_comp⟩

/-- The symmetric inverse-form **inverse-monoid word problem** of `(M, X±)`. -/
def symmWordProblem : Language (Option (X × Bool)) :=
  {w | ∃ u v : List (X × Bool), FreeInverseMonoid.evalSignedWord gen (.ofList u) =
    FreeInverseMonoid.evalSignedWord gen (.ofList v) ∧
      w = u.map some ++ [none] ++ (FreeGroup.invRev v).map some}

theorem symmWordProblem_def : symmWordProblem gen = {w | ∃ u v : List (X × Bool),
    FreeInverseMonoid.evalSignedWord gen (.ofList u) =
      FreeInverseMonoid.evalSignedWord gen (.ofList v) ∧
      w = u.map some ++ [none] ++ (FreeGroup.invRev v).map some} := rfl

@[simp, grind =] theorem mem_symmWordProblem_iff {w : List (Option (X × Bool))} :
    w ∈ symmWordProblem gen ↔ ∃ u v : List (X × Bool),
      FreeInverseMonoid.evalSignedWord gen (.ofList u) =
        FreeInverseMonoid.evalSignedWord gen (.ofList v) ∧
        w = u.map some ++ [none] ++ (FreeGroup.invRev v).map some := Iff.rfl

/-- The symmetric **inverse-monoid co-word problem** of `(M, X±)`. -/
def coWordProblem : Language (Option (X × Bool)) :=
  {w | ∃ u v : List (X × Bool), FreeInverseMonoid.evalSignedWord gen (.ofList u) ≠
    FreeInverseMonoid.evalSignedWord gen (.ofList v) ∧
      w = u.map some ++ [none] ++ (FreeGroup.invRev v).map some}

theorem coWordProblem_def : coWordProblem gen = {w | ∃ u v : List (X × Bool),
    FreeInverseMonoid.evalSignedWord gen (.ofList u) ≠
      FreeInverseMonoid.evalSignedWord gen (.ofList v) ∧
      w = u.map some ++ [none] ++ (FreeGroup.invRev v).map some} := rfl

@[simp, grind =] theorem mem_coWordProblem_iff {w : List (Option (X × Bool))} :
    w ∈ coWordProblem gen ↔ ∃ u v : List (X × Bool),
      FreeInverseMonoid.evalSignedWord gen (.ofList u) ≠
        FreeInverseMonoid.evalSignedWord gen (.ofList v) ∧
        w = u.map some ++ [none] ++ (FreeGroup.invRev v).map some := Iff.rfl
end Definitions
section Equivalences
variable {M : Type*} [InverseMonoid M] {X : Type*} (gen : X → M)
private lemma flipSign_involutive : Function.Involutive (fun p : X × Bool ↦ (p.1, !p.2)) := by
  rintro ⟨_, b⟩; cases b <;> rfl

private lemma mapAfterFirstNone_flipSign_append (u v : List (X × Bool)) :
    List.mapAfterFirstNone (fun p : X × Bool ↦ (p.1, !p.2))
        (u.map some ++ [none] ++ (v.map some).reverse) =
      u.map some ++ [none] ++ (FreeGroup.invRev v).map some := by
  rw [List.append_assoc, List.singleton_append, List.mapAfterFirstNone_map_some_append_none_append]
  simp [FreeGroup.invRev, List.map_reverse, Function.comp_def]

private lemma mapAfterFirstNone_flipSign_image_aux (P : List (X × Bool) → List (X × Bool) → Prop) :
    List.mapAfterFirstNone (fun p : X × Bool ↦ (p.1, !p.2)) ''
        {w | ∃ u v : List (X × Bool), P u v ∧ w = u.map some ++ [none] ++ (v.map some).reverse} =
      {w | ∃ u v : List (X × Bool), P u v ∧
        w = u.map some ++ [none] ++ (FreeGroup.invRev v).map some} := by
  ext w; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨u, v, huv, rfl⟩, rfl⟩
    exact ⟨u, v, huv, mapAfterFirstNone_flipSign_append u v⟩
  · rintro ⟨u, v, huv, rfl⟩
    exact ⟨_, ⟨u, v, huv, rfl⟩, mapAfterFirstNone_flipSign_append u v⟩

/-- Post-first-delimiter sign inversion maps `Monoid.wordProblem (signedGen gen)` onto
`InverseMonoid.symmWordProblem gen`. -/
theorem image_mapAfterFirstNone_wordProblem_signedGen :
    List.mapAfterFirstNone (fun p : X × Bool ↦ (p.1, !p.2)) '' Monoid.wordProblem (signedGen gen) =
      symmWordProblem gen :=
  mapAfterFirstNone_flipSign_image_aux _

/-- Post-first-delimiter sign inversion maps `Monoid.coWordProblemRev (signedGen gen)` onto
`InverseMonoid.coWordProblem gen`. -/
theorem image_mapAfterFirstNone_coWordProblemRev_signedGen :
    List.mapAfterFirstNone (fun p : X × Bool ↦ (p.1, !p.2)) ''
        Monoid.coWordProblemRev (signedGen gen) =
      coWordProblem gen :=
  mapAfterFirstNone_flipSign_image_aux _

/-- `InverseMonoid.symmWordProblem gen` is context-free iff `Monoid.wordProblem (signedGen gen)`
is context-free. -/
theorem isContextFree_symmWordProblem_iff :
    (symmWordProblem gen).IsContextFree ↔ (Monoid.wordProblem (signedGen gen)).IsContextFree := by
  rw [← image_mapAfterFirstNone_wordProblem_signedGen gen]
  exact Language.isContextFree_image_mapAfterFirstNone_iff flipSign_involutive _

/-- `InverseMonoid.symmWordProblem gen` is co-context-free iff
`Monoid.wordProblem (signedGen gen)` is co-context-free. -/
theorem isCoContextFree_symmWordProblem_iff :
    (symmWordProblem gen).IsCoContextFree ↔
      (Monoid.wordProblem (signedGen gen)).IsCoContextFree := by
  rw [← image_mapAfterFirstNone_wordProblem_signedGen gen]
  exact Language.isCoContextFree_image_mapAfterFirstNone_iff flipSign_involutive _

/-- `InverseMonoid.coWordProblem gen` is context-free iff
`Monoid.coWordProblemRev (signedGen gen)` is context-free. -/
theorem isContextFree_coWordProblem_iff :
    (coWordProblem gen).IsContextFree ↔
      (Monoid.coWordProblemRev (signedGen gen)).IsContextFree := by
  rw [← image_mapAfterFirstNone_coWordProblemRev_signedGen gen]
  exact Language.isContextFree_image_mapAfterFirstNone_iff flipSign_involutive _

/-- The complement of `InverseMonoid.symmWordProblem gen + InverseMonoid.coWordProblem gen` is
`Language.notSingleNoneLanguage (X × Bool)`. -/
theorem compl_symmWordProblem_add_coWordProblem :
    (symmWordProblem gen + coWordProblem gen)ᶜ = Language.notSingleNoneLanguage (X × Bool) := by
  ext w
  have himg_mem : w ∈ symmWordProblem gen + coWordProblem gen ↔
      ∃ z ∈ Monoid.wordProblem (signedGen gen) + Monoid.coWordProblemRev (signedGen gen),
        List.mapAfterFirstNone (fun p : X × Bool ↦ (p.1, !p.2)) z = w := by
    rw [Language.mem_add, ← image_mapAfterFirstNone_wordProblem_signedGen gen,
      ← image_mapAfterFirstNone_coWordProblemRev_signedGen gen]
    refine ⟨?_, ?_⟩
    · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact ⟨z, Or.inl hz, rfl⟩
      · exact ⟨z, Or.inr hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      rcases (Language.mem_add _ _ _).mp hz with hz | hz
      · exact Or.inl ⟨z, hz, rfl⟩
      · exact Or.inr ⟨z, hz, rfl⟩
  change ¬(w ∈ symmWordProblem gen + coWordProblem gen) ↔ _
  rw [himg_mem, Language.mem_notSingleNoneLanguage_iff]
  have hnot := Language.ext_iff.mp (Monoid.compl_wordProblem_add_coWordProblemRev (signedGen gen))
  have hcnt : ∀ z : List (Option (X × Bool)),
      (List.mapAfterFirstNone (fun p : X × Bool ↦ (p.1, !p.2)) z).countP Option.isNone =
        z.countP Option.isNone := fun z ↦ by
    induction z with | nil => rfl | cons x _ ih =>
      cases x <;> simp [List.countP_map, Function.comp_def, ih]
  refine ⟨fun hw heq ↦ hw ⟨List.mapAfterFirstNone (fun p ↦ (p.1, !p.2)) w, ?_,
      List.mapAfterFirstNone_involutive flipSign_involutive w⟩, fun hne ⟨z, hz, hw⟩ ↦ ?_⟩
  · by_contra hmem
    have h1 := (hnot _).mp hmem
    rw [Language.mem_notSingleNoneLanguage_iff, hcnt] at h1; exact h1 heq
  · rw [← hw, hcnt] at hne
    exact (hnot z).mpr (by simpa [Language.mem_notSingleNoneLanguage_iff] using hne) hz

/-- Over any `X`, `(InverseMonoid.symmWordProblem gen + InverseMonoid.coWordProblem gen)ᶜ` is
regular. -/
theorem isRegular_compl_symmWordProblem_add_coWordProblem :
    (symmWordProblem gen + coWordProblem gen)ᶜ.IsRegular :=
  compl_symmWordProblem_add_coWordProblem gen ▸ Language.isRegular_notSingleNoneLanguage (X × Bool)

/-- For any `X`, if `InverseMonoid.symmWordProblem gen` is co-context-free, then
`InverseMonoid.coWordProblem gen` is context-free. -/
theorem isContextFree_coWordProblem_of_isCoContextFree_symmWordProblem
    (h : (symmWordProblem gen).IsCoContextFree) : (coWordProblem gen).IsContextFree :=
  (isContextFree_coWordProblem_iff gen).mpr
    (Monoid.isContextFree_coWordProblemRev_of_isCoContextFree_wordProblem (signedGen gen)
      ((isCoContextFree_symmWordProblem_iff gen).mp h))

/-- For finite `X`, `InverseMonoid.symmWordProblem gen` is co-context-free if and only if
`InverseMonoid.coWordProblem gen` is context-free. -/
theorem isCoContextFree_symmWordProblem_iff_isContextFree_coWordProblem [Finite X] :
    (symmWordProblem gen).IsCoContextFree ↔ (coWordProblem gen).IsContextFree :=
  (isCoContextFree_symmWordProblem_iff gen).trans
    ((Monoid.isCoContextFree_wordProblem_iff_isContextFree_coWordProblemRev (signedGen gen)).trans
      (isContextFree_coWordProblem_iff gen).symm)

/-- For finite `X`, `Monoid.wordProblem (signedGen gen)` is co-context-free if and only if
`InverseMonoid.coWordProblem gen` is context-free. -/
theorem isCoContextFree_wordProblem_signedGen_iff [Finite X] :
    (Monoid.wordProblem (signedGen gen)).IsCoContextFree ↔ (coWordProblem gen).IsContextFree :=
  (isCoContextFree_symmWordProblem_iff gen).symm.trans
    (isCoContextFree_symmWordProblem_iff_isContextFree_coWordProblem gen)
end Equivalences
section Invariance
/-- **Generating-set invariance for inverse monoids (one direction)**. -/
theorem isContextFree_coWordProblem_of_surjective {M : Type*} [InverseMonoid M] {X Y : Type*}
    [Finite Y] {genX : X → M} (genY : Y → M)
    (hsurjX : Function.Surjective (FreeInverseMonoid.lift genX))
    (hcf : (coWordProblem genX).IsContextFree) : (coWordProblem genY).IsContextFree :=
  (isContextFree_coWordProblem_iff genY).mpr
    (Monoid.isContextFree_coWordProblemRev_of_surjective (signedGen genY)
      ((surjective_lift_iff_surjective_signedGen genX).mp hsurjX)
      ((isContextFree_coWordProblem_iff genX).mp hcf))

/-- **Generating-set invariance for inverse monoids (context-free co-word problem)**. -/
theorem isContextFree_coWordProblem_iff_of_generating {M : Type*} [InverseMonoid M] {X Y : Type*}
    [Finite X] [Finite Y] {genX : X → M} {genY : Y → M}
    (hsurjX : Function.Surjective (FreeInverseMonoid.lift genX))
    (hsurjY : Function.Surjective (FreeInverseMonoid.lift genY)) :
    (coWordProblem genX).IsContextFree ↔ (coWordProblem genY).IsContextFree :=
  ⟨isContextFree_coWordProblem_of_surjective genY hsurjX,
    isContextFree_coWordProblem_of_surjective genX hsurjY⟩

/-- **Generating-set invariance for inverse monoids (co-context-free word problem)**. -/
theorem isCoContextFree_symmWordProblem_iff_of_generating {M : Type*} [InverseMonoid M]
    {X Y : Type*} [Finite X] [Finite Y] {genX : X → M} {genY : Y → M}
    (hsurjX : Function.Surjective (FreeInverseMonoid.lift genX))
    (hsurjY : Function.Surjective (FreeInverseMonoid.lift genY)) :
    (symmWordProblem genX).IsCoContextFree ↔ (symmWordProblem genY).IsCoContextFree := by
  rw [isCoContextFree_symmWordProblem_iff_isContextFree_coWordProblem,
    isCoContextFree_symmWordProblem_iff_isContextFree_coWordProblem]
  exact isContextFree_coWordProblem_iff_of_generating hsurjX hsurjY

/-- For any finite inverse-monoid generating family `gen : X → M`, `InverseMonoid.coWordProblem gen`
is context-free if and only if `Monoid.IsCoContextFreeMonoid M`. -/
theorem isContextFree_coWordProblem_iff_isCoContextFreeMonoid {M : Type*} [InverseMonoid M]
    {X : Type*} [Finite X] {gen : X → M}
    (hsurj : Function.Surjective (FreeInverseMonoid.lift gen)) :
    (coWordProblem gen).IsContextFree ↔ Monoid.IsCoContextFreeMonoid M :=
  (isContextFree_coWordProblem_iff gen).trans
    (Monoid.isContextFree_coWordProblemRev_iff_isCoContextFreeMonoid
      ((surjective_lift_iff_surjective_signedGen gen).mp hsurj))
end Invariance
end InverseMonoid
/-! ### Group word and co-word problems and single-word equivalences -/

namespace Group

section Definitions
variable {G : Type*} [Group G] {X : Type*} (gen : X → G)

/-- Single-word **group word problem** of `(G, X±)`: `{w | FreeGroup.lift gen (mk w) = 1}`. -/
def wordProblemOne : Language (X × Bool) := {w | FreeGroup.lift gen (FreeGroup.mk w) = 1}

theorem wordProblemOne_def :
    wordProblemOne gen = {w | FreeGroup.lift gen (FreeGroup.mk w) = 1} := rfl

@[simp, grind =] theorem mem_wordProblemOne_iff {w : List (X × Bool)} :
    w ∈ wordProblemOne gen ↔ FreeGroup.lift gen (FreeGroup.mk w) = 1 := Iff.rfl

/-- Single-word **group co-word problem** of `(G, X±)`: `{w | FreeGroup.lift gen (mk w) ≠ 1}`. -/
def coWordProblemOne : Language (X × Bool) := {w | FreeGroup.lift gen (FreeGroup.mk w) ≠ 1}

theorem coWordProblemOne_def :
    coWordProblemOne gen = {w | FreeGroup.lift gen (FreeGroup.mk w) ≠ 1} := rfl

@[simp, grind =] theorem mem_coWordProblemOne_iff {w : List (X × Bool)} :
    w ∈ coWordProblemOne gen ↔ FreeGroup.lift gen (FreeGroup.mk w) ≠ 1 := Iff.rfl

@[simp, grind =] theorem compl_wordProblemOne : (wordProblemOne gen)ᶜ = coWordProblemOne gen :=
  rfl

/-- `Group.wordProblemOne gen` is co-context-free iff `Group.coWordProblemOne gen` is context-free.
-/
theorem isCoContextFree_wordProblemOne_iff_isContextFree_coWordProblemOne :
    (wordProblemOne gen).IsCoContextFree ↔ (coWordProblemOne gen).IsContextFree := Iff.rfl

/-- Two-word inverse-form **group word problem** of `(G, X±)`. -/
def symmWordProblem : Language (Option (X × Bool)) :=
  {w | ∃ u v : List (X × Bool), FreeGroup.lift gen (FreeGroup.mk u) = FreeGroup.lift gen
    (FreeGroup.mk v) ∧ w = u.map some ++ [none] ++ (FreeGroup.invRev v).map some}

theorem symmWordProblem_def : symmWordProblem gen = {w | ∃ u v : List (X × Bool),
    FreeGroup.lift gen (FreeGroup.mk u) = FreeGroup.lift gen (FreeGroup.mk v) ∧
      w = u.map some ++ [none] ++ (FreeGroup.invRev v).map some} := rfl

@[simp, grind =] theorem mem_symmWordProblem_iff {w : List (Option (X × Bool))} :
    w ∈ symmWordProblem gen ↔ ∃ u v : List (X × Bool),
      FreeGroup.lift gen (FreeGroup.mk u) = FreeGroup.lift gen (FreeGroup.mk v) ∧
        w = u.map some ++ [none] ++ (FreeGroup.invRev v).map some := Iff.rfl

/-- Two-word **group co-word problem** of `(G, X±)`. -/
def coWordProblem : Language (Option (X × Bool)) :=
  {w | ∃ u v : List (X × Bool), FreeGroup.lift gen (FreeGroup.mk u) ≠ FreeGroup.lift gen
    (FreeGroup.mk v) ∧ w = u.map some ++ [none] ++ (FreeGroup.invRev v).map some}

theorem coWordProblem_def : coWordProblem gen = {w | ∃ u v : List (X × Bool),
    FreeGroup.lift gen (FreeGroup.mk u) ≠ FreeGroup.lift gen (FreeGroup.mk v) ∧
      w = u.map some ++ [none] ++ (FreeGroup.invRev v).map some} := rfl

@[simp, grind =] theorem mem_coWordProblem_iff {w : List (Option (X × Bool))} :
    w ∈ coWordProblem gen ↔ ∃ u v : List (X × Bool),
      FreeGroup.lift gen (FreeGroup.mk u) ≠ FreeGroup.lift gen (FreeGroup.mk v) ∧
        w = u.map some ++ [none] ++ (FreeGroup.invRev v).map some := Iff.rfl
end Definitions
/-- A group `G` is **co-context-free** (`IsCoContextFreeGroup G`) if it admits a finite generating
alphabet `X : Type` whose single-word co-word problem is context-free. -/
def IsCoContextFreeGroup (G : Type*) [Group G] : Prop :=
  ∃ (X : Type) (_ : Finite X) (gen : X → G),
    Function.Surjective (FreeGroup.lift gen) ∧ (coWordProblemOne gen).IsContextFree

theorem isCoContextFreeGroup_def (G : Type*) [Group G] :
    IsCoContextFreeGroup G = ∃ (X : Type) (_ : Finite X) (gen : X → G),
      Function.Surjective (FreeGroup.lift gen) ∧ (coWordProblemOne gen).IsContextFree := rfl

@[simp, grind =] theorem isCoContextFreeGroup_iff {G : Type*} [Group G] :
    IsCoContextFreeGroup G ↔ ∃ (X : Type) (_ : Finite X) (gen : X → G),
      Function.Surjective (FreeGroup.lift gen) ∧ (coWordProblemOne gen).IsContextFree := Iff.rfl
section Equivalences
private lemma evalSignedWord_ofGroup_eq_lift {G X : Type*} [Group G] (gen : X → G)
    (w : List (X × Bool)) :
    let _ : InverseSemigroup G := InverseSemigroup.ofGroup G
    FreeInverseMonoid.evalSignedWord gen (.ofList w) = FreeGroup.lift gen (FreeGroup.mk w) := by
  let _ : InverseSemigroup G := InverseSemigroup.ofGroup G
  change FreeMonoid.lift (fun p : X × Bool ↦ cond p.2 (gen p.1) (gen p.1)⁻¹) (.ofList w) = _
  rw [FreeMonoid.lift_ofList, FreeGroup.lift_mk]

private lemma symmWordProblem_eq_inverseMonoid {G X : Type*} [Group G] (gen : X → G) :
    let _ : InverseSemigroup G := InverseSemigroup.ofGroup G
    let _ : InverseMonoid G := {}
    symmWordProblem gen = InverseMonoid.symmWordProblem gen := by
  let _ : InverseSemigroup G := InverseSemigroup.ofGroup G; let _ : InverseMonoid G := {}
  ext w; simp [evalSignedWord_ofGroup_eq_lift]

private lemma coWordProblem_eq_inverseMonoid {G X : Type*} [Group G] (gen : X → G) :
    let _ : InverseSemigroup G := InverseSemigroup.ofGroup G
    let _ : InverseMonoid G := {}
    coWordProblem gen = InverseMonoid.coWordProblem gen := by
  let _ : InverseSemigroup G := InverseSemigroup.ofGroup G; let _ : InverseMonoid G := {}
  ext w; simp [evalSignedWord_ofGroup_eq_lift]

private lemma surjective_freeInverseMonoid_lift_ofGroup {G X : Type*} [Group G] (gen : X → G) :
    let _ : InverseSemigroup G := InverseSemigroup.ofGroup G
    let _ : InverseMonoid G := {}
    Function.Surjective (FreeInverseMonoid.lift gen) ↔ Function.Surjective (FreeGroup.lift gen) :=
  by
  let _ : InverseSemigroup G := InverseSemigroup.ofGroup G; let _ : InverseMonoid G := {}
  refine ⟨fun h g ↦ ?_, fun h g ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := h g; obtain ⟨w, rfl⟩ := FreeInverseMonoid.surjective_mk x
    exact ⟨FreeGroup.mk w.toList, (evalSignedWord_ofGroup_eq_lift gen w.toList).symm⟩
  · obtain ⟨x, rfl⟩ := h g
    refine Quot.inductionOn x (fun l ↦ ⟨FreeInverseMonoid.mk (.ofList l), ?_⟩)
    exact evalSignedWord_ofGroup_eq_lift gen l

/-- For any `X`, if `Group.coWordProblem gen` is context-free, then `Group.coWordProblemOne gen` is
context-free. -/
theorem isContextFree_coWordProblemOne_of_coWordProblem {G : Type*} [Group G] {X : Type*}
    (gen : X → G) (h : (coWordProblem gen).IsContextFree) :
    (coWordProblemOne gen).IsContextFree := by
  let eraseNone : Option (X × Bool) → List (X × Bool) := Option.elim' [] fun a ↦ [a]
  have himg := (h.inf_isRegular (Language.isRegular_endNoneLanguage (X × Bool))).image_flatMap
    eraseNone
  have herase : ∀ w : List (X × Bool), (w.map some ++ [none]).flatMap eraseNone = w := fun w ↦ by
    induction w <;> simp_all [eraseNone]
  have heq : (List.flatMap eraseNone '' (coWordProblem gen ⊓ Language.endNoneLanguage (X × Bool)) :
      Language (X × Bool)) = coWordProblemOne gen := by
    ext w; change (∃ z, (z ∈ coWordProblem gen ∧ z ∈ Language.endNoneLanguage (X × Bool)) ∧
      z.flatMap eraseNone = w) ↔ w ∈ coWordProblemOne gen
    refine ⟨?_, fun hw ↦ ⟨w.map some ++ [none], ⟨⟨w, [], by simpa using hw, by simp⟩, w, rfl⟩,
      herase w⟩⟩
    rintro ⟨z, ⟨⟨u, v, hne, hz⟩, ⟨w', rfl⟩⟩, rfl⟩
    have hz' : w'.map some ++ [none] ++ ([] : List (X × Bool)).map some =
        u.map some ++ [none] ++ (FreeGroup.invRev v).map some := by simpa using hz
    rw [Language.append_none_append_inj] at hz'
    obtain ⟨rfl, hinv⟩ := hz'
    have hv : v = [] := by simpa using congrArg FreeGroup.invRev hinv.symm
    subst hv; rw [herase w']; simpa using hne
  exact heq ▸ himg

/-- For finite `X`, `Group.coWordProblemOne gen` is context-free iff `Group.coWordProblem gen` is.
-/
theorem isContextFree_coWordProblemOne_iff_coWordProblem {G : Type*} [Group G] {X : Type*}
    [Finite X] (gen : X → G) :
    (coWordProblemOne gen).IsContextFree ↔ (coWordProblem gen).IsContextFree := by
  refine ⟨fun h ↦ ?_, isContextFree_coWordProblemOne_of_coWordProblem gen⟩
  let eraseNone : Option (X × Bool) → List (X × Bool) := Option.elim' [] fun a ↦ [a]
  have hinter := (h.preimage_flatMap eraseNone).inf_isRegular
    (Language.isRegular_singleNoneLanguage (X × Bool))
  have herase2 : ∀ u y : List (X × Bool),
      (u.map some ++ [none] ++ y.map some).flatMap eraseNone = u ++ y := fun u y ↦ by
    have hu : (u.map (some (α := X × Bool))).flatMap eraseNone = u := by
      induction u <;> simp_all [eraseNone]
    have hy : (y.map (some (α := X × Bool))).flatMap eraseNone = y := by
      induction y <;> simp_all [eraseNone]
    simp [List.flatMap_append, hu, hy, eraseNone]
  have heq : (({z : List (Option (X × Bool)) | z.flatMap eraseNone ∈ coWordProblemOne gen} :
      Language (Option (X × Bool))) ⊓ Language.singleNoneLanguage (X × Bool)) =
      coWordProblem gen := by
    ext z
    change (z.flatMap eraseNone ∈ coWordProblemOne gen ∧
      z ∈ Language.singleNoneLanguage (X × Bool)) ↔ z ∈ coWordProblem gen
    rw [Language.mem_singleNoneLanguage_iff, mem_coWordProblem_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hz, u, y, rfl⟩
      rw [herase2, mem_coWordProblemOne_iff] at hz
      refine ⟨u, FreeGroup.invRev y, fun heq' ↦ hz ?_, by simp⟩
      rw [← FreeGroup.mul_mk, map_mul, heq', ← FreeGroup.inv_mk, map_inv, inv_mul_cancel]
    · rintro ⟨u, v, hne, rfl⟩
      refine ⟨?_, u, FreeGroup.invRev v, rfl⟩
      rw [herase2, mem_coWordProblemOne_iff, ← FreeGroup.mul_mk, map_mul, ← FreeGroup.inv_mk,
        map_inv]
      exact fun h1 ↦ hne (mul_inv_eq_one.mp h1)
  exact heq ▸ hinter

/-- For finite `X`, `Group.symmWordProblem gen` is co-context-free iff `Group.coWordProblem gen` is
context-free. -/
theorem isCoContextFree_symmWordProblem_iff_isContextFree_coWordProblem {G : Type*} [Group G]
    {X : Type*} [Finite X] (gen : X → G) :
    (symmWordProblem gen).IsCoContextFree ↔ (coWordProblem gen).IsContextFree := by
  let _ : InverseSemigroup G := InverseSemigroup.ofGroup G; let _ : InverseMonoid G := {}
  rw [symmWordProblem_eq_inverseMonoid, coWordProblem_eq_inverseMonoid]
  exact InverseMonoid.isCoContextFree_symmWordProblem_iff_isContextFree_coWordProblem gen

/-- **Generating-set invariance for groups (one direction)**. -/
theorem isContextFree_coWordProblemOne_of_surjective {G : Type*} [Group G] {X Y : Type*}
    [Finite X] [Finite Y] {genX : X → G} (genY : Y → G)
    (hsurjX : Function.Surjective (FreeGroup.lift genX))
    (hcf : (coWordProblemOne genX).IsContextFree) : (coWordProblemOne genY).IsContextFree := by
  let _ : InverseSemigroup G := InverseSemigroup.ofGroup G; let _ : InverseMonoid G := {}
  have hcoX : (InverseMonoid.coWordProblem genX).IsContextFree := by
    rw [← coWordProblem_eq_inverseMonoid]
    exact (isContextFree_coWordProblemOne_iff_coWordProblem genX).mp hcf
  have hcoY : (coWordProblem genY).IsContextFree := by
    rw [coWordProblem_eq_inverseMonoid]
    exact InverseMonoid.isContextFree_coWordProblem_of_surjective genY
      ((surjective_freeInverseMonoid_lift_ofGroup genX).mpr hsurjX) hcoX
  exact isContextFree_coWordProblemOne_of_coWordProblem genY hcoY

/-- **Generating-set invariance for groups**. -/
theorem isContextFree_coWordProblemOne_iff_of_generating {G : Type*} [Group G] {X Y : Type*}
    [Finite X] [Finite Y] {genX : X → G} {genY : Y → G}
    (hsurjX : Function.Surjective (FreeGroup.lift genX))
    (hsurjY : Function.Surjective (FreeGroup.lift genY)) :
    (coWordProblemOne genX).IsContextFree ↔ (coWordProblemOne genY).IsContextFree :=
  ⟨isContextFree_coWordProblemOne_of_surjective genY hsurjX,
    isContextFree_coWordProblemOne_of_surjective genX hsurjY⟩

/-- Any finite group-generating family `gen : X → G` with context-free `Group.coWordProblemOne gen`
witnesses `Group.IsCoContextFreeGroup G`. -/
theorem isCoContextFreeGroup_of_surjective {G : Type*} [Group G] {X : Type*} [Finite X]
    {gen : X → G} (hsurj : Function.Surjective (FreeGroup.lift gen))
    (hcf : (coWordProblemOne gen).IsContextFree) : IsCoContextFreeGroup G := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin X
  have hsurj' : Function.Surjective (FreeGroup.lift (gen ∘ e.symm)) := by
    intro g; obtain ⟨x, rfl⟩ := hsurj g; refine ⟨FreeGroup.map e x, ?_⟩
    rw [FreeGroup.lift_eq_prod_map, FreeGroup.lift_eq_prod_map, FreeGroup.map.comp,
      show (gen ∘ e.symm) ∘ e = gen by ext y; simp]
  exact ⟨Fin n, inferInstance, gen ∘ e.symm, hsurj',
    (isContextFree_coWordProblemOne_iff_of_generating hsurj hsurj').mp hcf⟩

/-- A group `G` is co-context-free as a group iff it is co-context-free as a monoid. -/
theorem isCoContextFreeGroup_iff_isCoContextFreeMonoid {G : Type*} [Group G] :
    IsCoContextFreeGroup G ↔ Monoid.IsCoContextFreeMonoid G := by
  let _ : InverseSemigroup G := InverseSemigroup.ofGroup G; let _ : InverseMonoid G := {}
  refine ⟨?_, ?_⟩
  · rintro ⟨X, _, gen, hsurj, hcf⟩
    have hco : (InverseMonoid.coWordProblem gen).IsContextFree := by
      rw [← coWordProblem_eq_inverseMonoid]
      exact (isContextFree_coWordProblemOne_iff_coWordProblem gen).mp hcf
    exact (InverseMonoid.isContextFree_coWordProblem_iff_isCoContextFreeMonoid
      ((surjective_freeInverseMonoid_lift_ofGroup gen).mpr hsurj)).mp hco
  · rintro ⟨A, _, gen, hsurj, hcf⟩
    have hsurjG : Function.Surjective (FreeGroup.lift gen) := by
      intro g; obtain ⟨u, rfl⟩ := hsurj g
      refine ⟨FreeGroup.mk (u.toList.map (·, true)), ?_⟩
      clear hcf hsurj
      suffices ∀ xs : List A, FreeGroup.lift gen (FreeGroup.mk (xs.map (·, true))) =
          FreeMonoid.lift gen (.ofList xs) from this u.toList
      intro xs; induction xs with
      | nil => simp
      | cons a xs ih =>
        rw [List.map_cons, ← List.singleton_append, ← FreeGroup.mul_mk, map_mul, FreeGroup.lift_mk,
          List.map_singleton, List.prod_singleton, FreeMonoid.ofList_cons, map_mul,
          FreeMonoid.lift_eval_of, ih]; rfl
    have hcoRev : (Monoid.coWordProblemRev (InverseMonoid.signedGen gen)).IsContextFree :=
      Monoid.isContextFree_coWordProblemRev_of_surjective _ hsurj
        (Monoid.isContextFree_coWordProblemRev_of_isCoContextFree_wordProblem gen hcf)
    have hco : (coWordProblem gen).IsContextFree := by
      rw [coWordProblem_eq_inverseMonoid]
      exact (InverseMonoid.isContextFree_coWordProblem_iff gen).mpr hcoRev
    exact ⟨A, inferInstance, gen, hsurjG, isContextFree_coWordProblemOne_of_coWordProblem gen hco⟩
end Equivalences
end Group
/-! ### Free groups have context-free co-word problem -/

namespace FreeGroup

section Helpers
private lemma f2_app {α β : Type*} {R : α → β → Prop} {xs₁ xs₂ : List α} {ys : List β} :
    List.Forall₂ R (xs₁ ++ xs₂) ys ↔
      ∃ ys₁ ys₂, ys = ys₁ ++ ys₂ ∧ List.Forall₂ R xs₁ ys₁ ∧ List.Forall₂ R xs₂ ys₂ := by
  induction xs₁ generalizing ys with
  | nil => simp
  | cons _ _ ih =>
    refine ⟨fun h ↦ ?_, fun ⟨_, _, heq, h₁, h₂⟩ ↦ ?_⟩
    · cases h with | @cons _ y _ _ hxy hr =>
        obtain ⟨ys₁, ys₂, rfl, h₁, h₂⟩ := ih.mp hr; exact ⟨y :: ys₁, ys₂, rfl, .cons hxy h₁, h₂⟩
    · subst heq; cases h₁ with
      | @cons _ _ _ _ hxy hr => exact .cons hxy (ih.mpr ⟨_, _, rfl, hr, h₂⟩)

private lemma f2_one {α β : Type*} {R : α → β → Prop} {x : α} {ys : List β}
    (h : List.Forall₂ R [x] ys) : ∃ y, ys = [y] ∧ R x y := by
  cases h with | @cons _ y _ _ h₁ h₀ => cases h₀; exact ⟨y, rfl, h₁⟩

private lemma f2_two {α β : Type*} {R : α → β → Prop} {x₁ x₂ : α} {ys : List β}
    (h : List.Forall₂ R [x₁, x₂] ys) : ∃ y₁ y₂, ys = [y₁, y₂] ∧ R x₁ y₁ ∧ R x₂ y₂ := by
  cases h with
  | @cons _ y₁ _ _ h₁ hr => obtain ⟨y₂, rfl, h₂⟩ := f2_one hr; exact ⟨y₁, y₂, rfl, h₁, h₂⟩

private lemma f2_three {α β : Type*} {R : α → β → Prop} {x₁ x₂ x₃ : α} {ys : List β}
    (h : List.Forall₂ R [x₁, x₂, x₃] ys) :
    ∃ y₁ y₂ y₃, ys = [y₁, y₂, y₃] ∧ R x₁ y₁ ∧ R x₂ y₂ ∧ R x₃ y₃ := by
  cases h with
  | @cons _ y₁ _ _ h₁ hr =>
    obtain ⟨y₂, y₃, rfl, h₂, h₃⟩ := f2_two hr; exact ⟨y₁, y₂, y₃, rfl, h₁, h₂, h₃⟩

@[reducible]
private def SymMatch {T N : Type*} (P : N → List T → Prop) : Symbol T N → List T → Prop
  | .terminal a, part => part = [a]
  | .nonterminal B, part => P B part

private lemma derives_nt_ind {T : Type*} {g : ContextFreeGrammar T} {P : g.NT → List T → Prop}
    (hstep : ∀ r ∈ g.rules, ∀ ps : List (List T),
      List.Forall₂ (SymMatch P) r.output ps → P r.input ps.flatten)
    {A : g.NT} {w : List T} (h : g.Derives [.nonterminal A] (w.map Symbol.terminal)) : P A w := by
  suffices hchain : ∀ {u : List (Symbol T g.NT)} {w : List T},
      g.Derives u (w.map Symbol.terminal) →
      ∃ ps : List (List T), List.Forall₂ (SymMatch P) u ps ∧ ps.flatten = w by
    obtain ⟨ps, hps, rfl⟩ := hchain h; obtain ⟨_, rfl, hp⟩ := f2_one hps; simpa using hp
  intro u w hu; refine Relation.ReflTransGen.head_induction_on hu ?_ ?_
  · clear hu; refine ⟨w.map (· :: []), ?_, by induction w <;> simp_all⟩
    induction w with | nil => exact .nil | cons _ _ ih => exact .cons rfl ih
  · rintro _ _ ⟨r, hr, hrew⟩ - ⟨ps, hps, rfl⟩
    obtain ⟨_, _, rfl, rfl⟩ := ContextFreeRule.rewrites_iff.mp hrew
    rw [List.append_assoc] at hps ⊢
    obtain ⟨ps₁, ps₂₃, rfl, h₁, h₂₃⟩ := f2_app.mp hps
    obtain ⟨ps₂, ps₃, rfl, h₂, h₃⟩ := f2_app.mp h₂₃
    refine ⟨ps₁ ++ [ps₂.flatten] ++ ps₃, ?_, by simp [List.flatten_append, List.append_assoc]⟩
    rw [List.append_assoc]
    exact f2_app.mpr ⟨ps₁, [ps₂.flatten] ++ ps₃, rfl, h₁, .cons (hstep r hr ps₂ h₂) h₃⟩

private lemma derives_rule_output {T : Type*} (g : ContextFreeGrammar T) {A : g.NT}
    {out : List (Symbol T g.NT)} (hr : ⟨A, out⟩ ∈ g.rules) {w : List T}
    (h : g.Derives out (w.map Symbol.terminal)) :
    g.Derives [.nonterminal A] (w.map Symbol.terminal) :=
  ContextFreeGrammar.Produces.trans_derives ⟨⟨A, out⟩, hr, ContextFreeRule.Rewrites.input_output⟩ h

private lemma right_split_of_toWord_ne_nil {X : Type*} {w : List (X × Bool)}
    (hw : FreeGroup.mk w ≠ 1) :
    ∃ (u : List (X × Bool)) (c : X × Bool) (e : List (X × Bool)),
      w = u ++ [c] ++ e ∧
        let _ := Classical.decEq X
        (FreeGroup.mk w).toWord = (FreeGroup.mk u).toWord ++ [c] ∧ FreeGroup.mk e = 1 := by
  classical
  let r := (FreeGroup.mk w).toWord
  have hr_ne : r ≠ [] := by rw [ne_eq, FreeGroup.toWord_eq_nil_iff]; exact hw
  have hprefix_n : r <+: (FreeGroup.mk (w.take w.length)).toWord := by rw [List.take_length]
  have hnot0 : ¬(r <+: (FreeGroup.mk (w.take 0)).toWord) := by
    simp only [List.take_zero, FreeGroup.toWord_mk, FreeGroup.reduce_nil, List.prefix_nil]
    exact hr_ne
  let S := (Finset.range (w.length + 1)).filter fun j ↦ ¬(r <+: (FreeGroup.mk (w.take j)).toWord)
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnot0⟩
  let j := S.max' ⟨0, h0S⟩
  have hjS : j ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  have hj_not : ¬(r <+: (FreeGroup.mk (w.take j)).toWord) := (Finset.mem_filter.mp hjS).2
  have hj_lt : j < w.length := by
    have hj_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hjS).1)
    by_contra hge; exact hj_not ((by omega : j = w.length) ▸ hprefix_n)
  have hj1_pref : r <+: (FreeGroup.mk (w.take (j + 1))).toWord := by
    by_contra hnot1
    have hle1 := Finset.le_max' S (j + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnot1⟩)
    omega
  have htake1 : w.take (j + 1) = w.take j ++ [w[j]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj_lt]; rfl
  rw [htake1, ← FreeGroup.mul_mk, FreeGroup.toWord_mul_mk_eq] at hj1_pref
  split_ifs at hj1_pref
  · exact False.elim (hj_not (hj1_pref.trans (List.dropLast_prefix _)))
  · rw [List.concat_eq_append] at hj1_pref
    obtain ⟨t, ht⟩ := hj1_pref
    have hlen_not : ¬(r.length ≤ (FreeGroup.mk (w.take j)).toWord.length) := by
      intro hle; apply hj_not
      have htk := congrArg (List.take r.length) ht
      rw [List.take_left' rfl, List.take_append_of_le_length hle] at htk
      have hdrop := List.take_append_drop r.length (FreeGroup.mk (w.take j)).toWord
      rw [← htk] at hdrop
      exact ⟨(FreeGroup.mk (w.take j)).toWord.drop r.length, hdrop⟩
    have hlen_eq := congrArg List.length ht
    simp only [List.length_append, List.length_singleton] at hlen_eq
    obtain rfl : t = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [List.append_nil] at ht; simp only [Prod.mk.eta] at ht
    refine ⟨w.take j, w[j], w.drop (j + 1), ?_, ht, ?_⟩
    · rw [← htake1, List.take_append_drop]
    · have hmk : FreeGroup.mk (w.take j ++ [w[j]] ++ w.drop (j + 1)) = FreeGroup.mk r := by
        rw [← htake1, List.take_append_drop, FreeGroup.mk_toWord]
      rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk,
        ← FreeGroup.mk_toWord (x := FreeGroup.mk (w.take j)), FreeGroup.mul_mk, ← ht] at hmk
      exact mul_left_cancel (a := FreeGroup.mk r) (by simpa [FreeGroup.mul_mk] using hmk)

private lemma left_split_of_isReduced {X : Type*} {w : List (X × Bool)} {a : X × Bool}
    {rs : List (X × Bool)} (hred : FreeGroup.IsReduced (a :: rs))
    (hm : FreeGroup.mk w = FreeGroup.mk (a :: rs)) :
    ∃ e₀ w' : List (X × Bool),
      w = e₀ ++ a :: w' ∧ FreeGroup.mk e₀ = 1 ∧ FreeGroup.mk w' = FreeGroup.mk rs := by
  classical
  let w₀ := FreeGroup.invRev w
  have hw₀ : FreeGroup.mk w₀ ≠ 1 := by
    intro h1
    have h2 : FreeGroup.mk w = 1 := by simpa [w₀, FreeGroup.inv_mk] using congrArg Inv.inv h1
    exact absurd (hred.eq_of_mk_eq FreeGroup.IsReduced.nil (hm.symm.trans h2)) (by simp)
  obtain ⟨u₀, c₀, e₀', hw₀_eq, hr₀_eq, he₀'⟩ := right_split_of_toWord_ne_nil hw₀
  have hmk_w₀ : FreeGroup.mk w₀ = FreeGroup.mk (FreeGroup.invRev (a :: rs)) := by
    rw [← FreeGroup.inv_mk, hm, FreeGroup.inv_mk]
  rw [hmk_w₀, FreeGroup.toWord_mk, hred.invRev.reduce_eq] at hr₀_eq
  have hw_eq : w = FreeGroup.invRev e₀' ++ (c₀.1, !c₀.2) :: FreeGroup.invRev u₀ := by
    have h1 := congrArg FreeGroup.invRev hw₀_eq
    rw [FreeGroup.invRev_invRev, FreeGroup.invRev_append, FreeGroup.invRev_append,
      show FreeGroup.invRev [c₀] = [(c₀.1, !c₀.2)] from rfl, List.singleton_append] at h1
    simpa [List.append_assoc] using h1
  have hr_eq : a :: rs = (c₀.1, !c₀.2) :: FreeGroup.invRev (FreeGroup.mk u₀).toWord := by
    have h1 := congrArg FreeGroup.invRev hr₀_eq
    rw [FreeGroup.invRev_invRev, FreeGroup.invRev_append,
      show FreeGroup.invRev [c₀] = [(c₀.1, !c₀.2)] from rfl, List.singleton_append] at h1
    exact h1
  cases hr_eq
  refine ⟨FreeGroup.invRev e₀', FreeGroup.invRev u₀, hw_eq, ?_, ?_⟩
  · rw [← FreeGroup.inv_mk, he₀', inv_one]
  · simp only [← FreeGroup.inv_mk, FreeGroup.mk_toWord]

private lemma mk_eq_one_split {X : Type*} {w : List (X × Bool)} (hneq : w ≠ [])
    (hm : FreeGroup.mk w = 1) :
    (∃ u v : List (X × Bool), u.length < w.length ∧ v.length < w.length ∧
      w = u ++ v ∧ FreeGroup.mk u = 1 ∧ FreeGroup.mk v = 1) ∨
    (∃ (a : X × Bool) (mid : List (X × Bool)),
      mid.length < w.length ∧ w = [a] ++ mid ++ [(a.1, !a.2)] ∧ FreeGroup.mk mid = 1) := by
  classical
  cases w with
  | nil => exact False.elim (hneq rfl)
  | cons a w' =>
    by_cases hsplit : ∃ k : ℕ, 0 < k ∧ k < (a :: w').length ∧ FreeGroup.mk ((a :: w').take k) = 1
    · obtain ⟨k, _, hklt, hku⟩ := hsplit
      refine Or.inl ⟨(a :: w').take k, (a :: w').drop k,
        by rw [List.length_take_of_le hklt.le]; exact hklt,
        by simp only [List.length_drop]; omega, (List.take_append_drop k (a :: w')).symm, hku, ?_⟩
      have hmul : FreeGroup.mk ((a :: w').take k) * FreeGroup.mk ((a :: w').drop k) = 1 := by
        rw [FreeGroup.mul_mk, List.take_append_drop, hm]
      simpa [hku] using hmul
    · push Not at hsplit
      rcases List.eq_nil_or_concat w' with rfl | ⟨mid', c, hw'_eq⟩
      · exfalso; have := congrArg FreeGroup.toWord hm; simp at this
      · rw [List.concat_eq_append] at hw'_eq; subst hw'_eq
        have hmk_init : FreeGroup.mk (a :: mid') = FreeGroup.mk [(c.1, !c.2)] := by
          have h1 : FreeGroup.mk (a :: mid') * FreeGroup.mk [c] = 1 := by
            rw [FreeGroup.mul_mk]; exact hm
          rw [mul_eq_one_iff_eq_inv.mp h1, FreeGroup.inv_mk, FreeGroup.invRev]; simp
        obtain ⟨e₀, mid, hinit, he₀, hmid⟩ :=
          left_split_of_isReduced (FreeGroup.IsReduced.singleton (a := (c.1, !c.2))) hmk_init
        have he₀_nil : e₀ = [] := by
          by_contra hne0
          have hlt0 : e₀.length < (a :: (mid' ++ [c])).length := by
            have hlen_init := congrArg List.length hinit
            simp only [List.length_cons, List.length_append] at hlen_init ⊢; omega
          have htake0 : (a :: (mid' ++ [c])).take e₀.length = e₀ := by
            rw [show a :: (mid' ++ [c]) = (a :: mid') ++ [c] from rfl, hinit, List.append_assoc,
              List.take_left]
          exact hsplit e₀.length (List.length_pos_of_ne_nil hne0) hlt0 (by rw [htake0]; exact he₀)
        subst he₀_nil; simp only [List.nil_append, List.cons.injEq] at hinit
        obtain ⟨rfl, rfl⟩ := hinit
        exact Or.inr ⟨(c.1, !c.2), mid', by simp, by simp, hmid⟩
end Helpers
section WordProblemCFG
/-- Explicit Dyck context-free grammar `FreeGroup.wordProblemOneCFG X` over `X × Bool` generating
`Group.wordProblemOne (FreeGroup.of : X → FreeGroup X)` for any finite type `X`. -/
noncomputable def wordProblemOneCFG (X : Type*) [Finite X] : ContextFreeGrammar (X × Bool) where
  NT := Unit
  initial := ()
  rules := @List.toFinset _ (Classical.typeDecidableEq _)
    (⟨(), []⟩ :: ⟨(), [.nonterminal (), .nonterminal ()]⟩ ::
      ((List.finRange (Nat.card X)).flatMap fun i ↦ [true, false].map fun b ↦
        ⟨(), [.terminal ((Finite.equivFin X).symm i, b), .nonterminal (),
          .terminal ((Finite.equivFin X).symm i, !b)]⟩))

private lemma derives_wordProblemOneCFG {X : Type*} {g : ContextFreeGrammar (X × Bool)}
    {E : g.NT} (hNil : ⟨E, []⟩ ∈ g.rules)
    (hMul : ⟨E, [.nonterminal E, .nonterminal E]⟩ ∈ g.rules)
    (hWrap : ∀ a : X × Bool,
      ⟨E, [.terminal a, .nonterminal E, .terminal (a.1, !a.2)]⟩ ∈ g.rules)
    {w : List (X × Bool)} (hm : FreeGroup.mk w = 1) :
    g.Derives [.nonterminal E] (w.map Symbol.terminal) := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | ind m ih =>
    subst hlen; cases w with
    | nil =>
      exact ContextFreeGrammar.Produces.single
        ⟨⟨E, []⟩, hNil, ContextFreeRule.Rewrites.input_output⟩
    | cons _ _ =>
      rcases mk_eq_one_split (by simp) hm with
        ⟨u, v, hu_lt, hv_lt, heq, hu, hv⟩ | ⟨a, mid, hmid_lt, heq, hmid⟩
      · rw [heq]
        exact derives_rule_output g hMul (ContextFreeGrammar.derives_append_iff_map_terminal.mpr
          ⟨u, v, rfl, ih u.length hu_lt hu rfl, ih v.length hv_lt hv rfl⟩)
      · rw [heq]
        refine derives_rule_output g (hWrap a) ?_
        change g.Derives (Symbol.terminal a :: ([Symbol.nonterminal E] ++
            [(a.1, !a.2)].map Symbol.terminal))
          (([a] ++ (mid ++ [(a.1, !a.2)])).map Symbol.terminal)
        exact ContextFreeGrammar.derives_cons_iff_map_terminal.mpr
          ⟨[a], mid ++ [(a.1, !a.2)], rfl, .refl _,
            ContextFreeGrammar.derives_append_iff_map_terminal.mpr
              ⟨mid, [(a.1, !a.2)], rfl, ih mid.length hmid_lt hmid rfl, .refl _⟩⟩

/-- `FreeGroup.wordProblemOneCFG X` generates
`Group.wordProblemOne (FreeGroup.of : X → FreeGroup X)` for every finite type `X`. -/
theorem language_wordProblemOneCFG (X : Type*) [Finite X] :
    (wordProblemOneCFG X).language = Group.wordProblemOne (FreeGroup.of : X → FreeGroup X) := by
  let e := Finite.equivFin X
  have hmem : ∀ r : ContextFreeRule (X × Bool) Unit,
      r ∈ (wordProblemOneCFG X).rules ↔
      r = ⟨(), []⟩ ∨ r = ⟨(), [.nonterminal (), .nonterminal ()]⟩ ∨
        ∃ i : Fin (Nat.card X), ∃ b : Bool,
          r = ⟨(), [.terminal (e.symm i, b), .nonterminal (), .terminal (e.symm i, !b)]⟩ := by
    intro r; dsimp only [wordProblemOneCFG]
    refine (@List.mem_toFinset _ (Classical.typeDecidableEq _) (a := r) _).trans ?_
    simp only [List.mem_cons, List.mem_flatMap, List.mem_finRange, List.mem_map,
      true_and, List.not_mem_nil, or_false]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl | ⟨i, b, _, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨i, b, rfl⟩)
    · rintro (rfl | rfl | ⟨i, b, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨i, b, Bool.eq_false_or_eq_true b, rfl⟩)
  ext w
  rw [ContextFreeGrammar.mem_language_iff, Group.mem_wordProblemOne_iff, FreeGroup.lift_of_apply]
  refine ⟨derives_nt_ind (g := wordProblemOneCFG X) (P := fun _ u ↦ FreeGroup.mk u = 1)
      fun r hr _ hps ↦ ?_,
    fun hm ↦ derives_wordProblemOneCFG (g := wordProblemOneCFG X) (E := ())
      ((hmem _).mpr (Or.inl rfl)) ((hmem _).mpr (Or.inr (Or.inl rfl)))
      (fun ⟨x, b⟩ ↦ (hmem _).mpr (Or.inr (Or.inr ⟨e x, b, by simp [e]; rfl⟩))) hm⟩
  rcases (hmem r).mp hr with rfl | rfl | ⟨i, b, rfl⟩
  · cases hps; rfl
  · obtain ⟨w₁, w₂, rfl, hw₁, hw₂⟩ := f2_two hps
    simpa [← FreeGroup.mul_mk] using congrArg₂ (· * ·) hw₁ hw₂
  · obtain ⟨_, p₂, _, rfl, hp₁, hp₂, hp₃⟩ := f2_three hps; subst hp₁ hp₃
    have hp2 : FreeGroup.mk p₂ = 1 := hp₂
    change FreeGroup.mk ([(e.symm i, b)] ++ p₂ ++ [(e.symm i, !b)]) = 1
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, hp2, mul_one, FreeGroup.mul_mk, FreeGroup.one_eq_mk]
    exact Quot.sound FreeGroup.Red.Step.cons_not

/-- For every finite type `X`, `Group.wordProblemOne (FreeGroup.of : X → FreeGroup X)` is
context-free. -/
theorem isContextFree_wordProblemOne (X : Type*) [Finite X] :
    (Group.wordProblemOne (FreeGroup.of : X → FreeGroup X)).IsContextFree :=
  ⟨wordProblemOneCFG X, language_wordProblemOneCFG X⟩
end WordProblemCFG
section CoWordProblemCFG
/-- Explicit context-free grammar `FreeGroup.coWordProblemOneCFG X` over `X × Bool` generating
`Group.coWordProblemOne (FreeGroup.of : X → FreeGroup X)` for any finite type `X`. -/
noncomputable def coWordProblemOneCFG (X : Type*) [Finite X] : ContextFreeGrammar (X × Bool) where
  NT := Option (Option (Fin (Nat.card X) × Bool))
  initial := none
  rules :=
    let e := Finite.equivFin X
    let NT := Option (Option (Fin (Nat.card X) × Bool))
    let symE : NT := some none
    let symP : Fin (Nat.card X) → Bool → NT := fun i b ↦ some (some (i, b))
    @List.toFinset _ (Classical.typeDecidableEq _)
      (([⟨symE, []⟩, ⟨symE, [.nonterminal symE, .nonterminal symE]⟩] ++
        ((List.finRange (Nat.card X)).flatMap fun i ↦ [true, false].map fun b ↦
          ⟨symE, [.terminal (e.symm i, b), .nonterminal symE, .terminal (e.symm i, !b)]⟩)) ++
        ((List.finRange (Nat.card X)).flatMap fun i ↦ [true, false].map fun b ↦
          ⟨none, [.nonterminal symE, .nonterminal (symP i b)]⟩) ++
        ((List.finRange (Nat.card X)).flatMap fun i ↦ [true, false].map fun b ↦
          ⟨symP i b, [.terminal (e.symm i, b), .nonterminal symE]⟩) ++
        ((List.finRange (Nat.card X)).flatMap fun i ↦ [true, false].flatMap fun b₁ ↦
          (List.finRange (Nat.card X)).flatMap fun j ↦ ([true, false].filter fun b₂ ↦
            decide (j ≠ i ∨ b₂ = b₁)).map fun b₂ ↦
              ⟨symP i b₁,
                [.terminal (e.symm i, b₁), .nonterminal symE, .nonterminal (symP j b₂)]⟩))

/-- `FreeGroup.coWordProblemOneCFG X` generates
`Group.coWordProblemOne (FreeGroup.of : X → FreeGroup X)` for every finite type `X`. -/
theorem language_coWordProblemOneCFG (X : Type*) [Finite X] :
    (coWordProblemOneCFG X).language = Group.coWordProblemOne (FreeGroup.of : X → FreeGroup X) := by
  let e := Finite.equivFin X
  let NT := Option (Option (Fin (Nat.card X) × Bool))
  let symE : NT := some none
  let symP : Fin (Nat.card X) → Bool → NT := fun i b ↦ some (some (i, b))
  have hmem : ∀ r : ContextFreeRule (X × Bool) NT, r ∈ (coWordProblemOneCFG X).rules ↔
      r = ⟨symE, []⟩ ∨ r = ⟨symE, [.nonterminal symE, .nonterminal symE]⟩ ∨
      (∃ i : Fin (Nat.card X), ∃ b : Bool,
        r = ⟨symE, [.terminal (e.symm i, b), .nonterminal symE, .terminal (e.symm i, !b)]⟩) ∨
      (∃ i : Fin (Nat.card X), ∃ b : Bool,
        r = ⟨none, [.nonterminal symE, .nonterminal (symP i b)]⟩) ∨
      (∃ i : Fin (Nat.card X), ∃ b : Bool,
        r = ⟨symP i b, [.terminal (e.symm i, b), .nonterminal symE]⟩) ∨
      (∃ i j : Fin (Nat.card X), ∃ b₁ b₂ : Bool, (j ≠ i ∨ b₂ = b₁) ∧
        r = ⟨symP i b₁,
          [.terminal (e.symm i, b₁), .nonterminal symE, .nonterminal (symP j b₂)]⟩) := by
    intro r; dsimp only [coWordProblemOneCFG]
    refine (@List.mem_toFinset _ (Classical.typeDecidableEq _) (a := r) _).trans ?_
    simp only [List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_finRange, List.mem_map,
      List.mem_filter, decide_eq_true_eq, true_and, List.not_mem_nil, or_false]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with (((h | ⟨i, b, _, rfl⟩) | ⟨i, b, _, rfl⟩) | ⟨i, b, _, rfl⟩) |
          ⟨i, b₁, _, j, b₂, h₂, rfl⟩
      · rcases h with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl ⟨i, b, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, b, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, b, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, b₁, b₂, h₂.2, rfl⟩))))
    · rcases h with rfl | rfl | ⟨i, b, rfl⟩ | ⟨i, b, rfl⟩ | ⟨i, b, rfl⟩ |
          ⟨i, j, b₁, b₂, hc, rfl⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, b, Bool.eq_false_or_eq_true b, rfl⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨i, b, Bool.eq_false_or_eq_true b, rfl⟩))
      · exact Or.inl (Or.inr ⟨i, b, Bool.eq_false_or_eq_true b, rfl⟩)
      · exact Or.inr ⟨i, b₁, Bool.eq_false_or_eq_true b₁, j, b₂,
          ⟨Bool.eq_false_or_eq_true b₂, hc⟩, rfl⟩
  ext w
  rw [ContextFreeGrammar.mem_language_iff, Group.mem_coWordProblemOne_iff, FreeGroup.lift_of_apply]
  refine ⟨fun hw ↦ ?_, fun hne ↦ ?_⟩
  · let P : (coWordProblemOneCFG X).NT → List (X × Bool) → Prop
      | none, u => FreeGroup.mk u ≠ 1
      | some none, u => FreeGroup.mk u = 1
      | some (some (i, b)), u => ∃ r : List (X × Bool),
          FreeGroup.IsReduced r ∧ r.head? = some (e.symm i, b) ∧ FreeGroup.mk u = FreeGroup.mk r
    exact derives_nt_ind (g := coWordProblemOneCFG X) (P := P) (fun r hr _ hps ↦ by
      rcases (hmem r).mp hr with rfl | rfl | ⟨i, b, rfl⟩ | ⟨i, b, rfl⟩ | ⟨i, b, rfl⟩ |
          ⟨i, j, b₁, b₂, hne', rfl⟩
      · cases hps; rfl
      · obtain ⟨w₁, w₂, rfl, hw₁, hw₂⟩ := f2_two hps
        have h1 : FreeGroup.mk w₁ = 1 := hw₁; have h2 : FreeGroup.mk w₂ = 1 := hw₂
        dsimp only [P, symE]; simp [← FreeGroup.mul_mk, h1, h2]
      · obtain ⟨_, p₂, _, rfl, hp₁, hp₂, hp₃⟩ := f2_three hps; subst hp₁ hp₃
        have hp2 : FreeGroup.mk p₂ = 1 := hp₂
        dsimp only [P, symE]
        rw [List.flatten_cons, List.flatten_cons, List.flatten_cons, List.flatten_nil,
          List.append_nil, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, hp2, one_mul, FreeGroup.mul_mk,
          FreeGroup.one_eq_mk]
        exact Quot.sound FreeGroup.Red.Step.cons_not
      · obtain ⟨w₁, w₂, rfl, hw₁, r, hred, hhd, hmk⟩ := f2_two hps
        have hw1' : FreeGroup.mk w₁ = 1 := hw₁
        dsimp only [P]; simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
          ← FreeGroup.mul_mk, hw1', hmk, FreeGroup.one_eq_mk]
        intro h1; rw [hred.eq_of_mk_eq FreeGroup.IsReduced.nil h1] at hhd; cases hhd
      · obtain ⟨_, p₂, rfl, hp₁, hp₂⟩ := f2_two hps; subst hp₁
        have hp2 : FreeGroup.mk p₂ = 1 := hp₂
        refine ⟨[(e.symm i, b)], FreeGroup.IsReduced.singleton, rfl, ?_⟩
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
        rw [← FreeGroup.mul_mk, hp2, mul_one]
      · obtain ⟨_, p₂, p₃, rfl, hp₁, hp₂, r', hred', hhd', hmk'⟩ := f2_three hps; subst hp₁
        have hp2 : FreeGroup.mk p₂ = 1 := hp₂
        cases r' with
        | nil => simp at hhd'
        | cons _ r'' =>
          rw [List.head?_cons, Option.some.injEq] at hhd'; subst hhd'
          refine ⟨(e.symm i, b₁) :: (e.symm j, b₂) :: r'',
            FreeGroup.isReduced_cons_cons.mpr ⟨fun heq ↦
              (hne'.resolve_left (fun h ↦ h (e.symm.injective heq.symm))).symm, hred'⟩, rfl, ?_⟩
          simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.singleton_append]
          rw [← List.singleton_append (l := p₂ ++ p₃), ← FreeGroup.mul_mk, ← FreeGroup.mul_mk,
            hp2, one_mul, hmk', FreeGroup.mul_mk, List.singleton_append]) hw
  · have hE : ∀ {e₀ : List (X × Bool)}, FreeGroup.mk e₀ = 1 →
        (coWordProblemOneCFG X).Derives [.nonterminal symE] (e₀.map Symbol.terminal) := fun he₀ ↦
      derives_wordProblemOneCFG (g := coWordProblemOneCFG X) (E := symE)
        ((hmem _).mpr (Or.inl rfl)) ((hmem _).mpr (Or.inr (Or.inl rfl)))
        (fun ⟨x, b⟩ ↦ (hmem _).mpr (Or.inr (Or.inr (Or.inl
          ⟨e x, b, by simp [e, symE]; rfl⟩)))) he₀
    have hP : ∀ (k : ℕ) (a : X × Bool) (rs w' : List (X × Bool)),
        rs.length = k → FreeGroup.IsReduced (a :: rs) → FreeGroup.mk w' = FreeGroup.mk rs →
        (coWordProblemOneCFG X).Derives [.nonterminal (symP (e a.1) a.2)]
          ((a :: w').map Symbol.terminal) := by
      intro k; induction k with
      | zero =>
        intro ⟨x, b⟩ rs w' hrs _ hmk; obtain rfl : rs = [] := List.eq_nil_of_length_eq_zero hrs
        rw [← FreeGroup.one_eq_mk] at hmk
        have hrP : ⟨symP (e x) b, [.terminal (x, b), .nonterminal symE]⟩ ∈
            (coWordProblemOneCFG X).rules :=
          (hmem _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨e x, b, by simp [e, symP]; rfl⟩)))))
        refine derives_rule_output (coWordProblemOneCFG X) hrP ?_
        rw [List.map_cons]
        exact ContextFreeGrammar.derives_cons_iff_map_terminal.mpr
          ⟨[(x, b)], w', rfl, .refl _, hE hmk⟩
      | succ k ih =>
        intro ⟨x, b₁⟩ rs w' hrs hred hmk; cases rs with
        | nil => simp at hrs
        | cons b rs' =>
          have hred_b := hred.infix (List.suffix_cons (x, b₁) (b :: rs')).isInfix
          obtain ⟨e₁, w'', rfl, he₁, hmk''⟩ := left_split_of_isReduced hred_b hmk
          have hne_ab := FreeGroup.ne_inv_of_isReduced_cons_cons hred
          have hcond : e b.1 ≠ e x ∨ b.2 = b₁ := by
            by_cases h1 : e b.1 = e x
            · refine Or.inr ?_; have hx := e.injective h1
              cases hb : b.2 <;> cases hb₁ : b₁ <;>
                simp_all [Prod.ext_iff]
            · exact Or.inl h1
          have hrP : ⟨symP (e x) b₁,
              [.terminal (x, b₁), .nonterminal symE, .nonterminal (symP (e b.1) b.2)]⟩ ∈
              (coWordProblemOneCFG X).rules :=
            (hmem _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨e x, e b.1, b₁, b.2, hcond, by simp [e, symP]; rfl⟩)))))
          refine derives_rule_output (coWordProblemOneCFG X) hrP ?_
          rw [List.map_cons]
          exact ContextFreeGrammar.derives_cons_iff_map_terminal.mpr
            ⟨[(x, b₁)], e₁ ++ b :: w'', rfl, .refl _,
              ContextFreeGrammar.derives_append_iff_map_terminal.mpr
                ⟨e₁, b :: w'', rfl, hE he₁, ih b rs' w'' (by simpa using hrs) hred_b hmk''⟩⟩
    classical
    let r := (FreeGroup.mk w).toWord
    have hr_ne : r ≠ [] := by rw [ne_eq, FreeGroup.toWord_eq_nil_iff]; exact hne
    have hred_r : FreeGroup.IsReduced r := FreeGroup.isReduced_toWord
    cases hr_eq : r with
    | nil => exact False.elim (hr_ne hr_eq)
    | cons a rs =>
      have hred' : FreeGroup.IsReduced (a :: rs) := hr_eq ▸ hred_r
      have hmk' : FreeGroup.mk w = FreeGroup.mk (a :: rs) := by
        rw [← hr_eq]; exact (FreeGroup.mk_toWord (x := FreeGroup.mk w)).symm
      obtain ⟨e₀, w', rfl, he₀, hmk''⟩ := left_split_of_isReduced hred' hmk'
      have hrS : ⟨none, [.nonterminal symE, .nonterminal (symP (e a.1) a.2)]⟩ ∈
          (coWordProblemOneCFG X).rules :=
        (hmem _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e a.1, a.2, rfl⟩))))
      exact derives_rule_output (coWordProblemOneCFG X) hrS
        (ContextFreeGrammar.derives_append_iff_map_terminal.mpr
          ⟨e₀, a :: w', rfl, hE he₀, hP rs.length a rs w' rfl hred' hmk''⟩)

/-- **Holt–Rees–Röver–Thomas / Muller–Schupp Theorem**: for every finite type `X`,
`Group.coWordProblemOne (FreeGroup.of : X → FreeGroup X)` is context-free. -/
theorem isContextFree_coWordProblemOne (X : Type*) [Finite X] :
    (Group.coWordProblemOne (FreeGroup.of : X → FreeGroup X)).IsContextFree :=
  ⟨coWordProblemOneCFG X, language_coWordProblemOneCFG X⟩

/-- For every finite type `X`, `Group.coWordProblem (FreeGroup.of : X → FreeGroup X)` is
context-free. -/
theorem isContextFree_coWordProblem (X : Type*) [Finite X] :
    (Group.coWordProblem (FreeGroup.of : X → FreeGroup X)).IsContextFree :=
  (Group.isContextFree_coWordProblemOne_iff_coWordProblem _).mp (isContextFree_coWordProblemOne X)

/-- For every finite type `X`, `Group.symmWordProblem (FreeGroup.of : X → FreeGroup X)` is
co-context-free. -/
theorem isCoContextFree_symmWordProblem (X : Type*) [Finite X] :
    (Group.symmWordProblem (FreeGroup.of : X → FreeGroup X)).IsCoContextFree :=
  (Group.isCoContextFree_symmWordProblem_iff_isContextFree_coWordProblem _).mpr
    (isContextFree_coWordProblem X)

/-- Every finitely generated free group `FreeGroup X` (`[Finite X]`) is a co-context-free group. -/
theorem isCoContextFreeGroup (X : Type*) [Finite X] : Group.IsCoContextFreeGroup (FreeGroup X) :=
  Group.isCoContextFreeGroup_of_surjective
    (FreeGroup.lift_of_eq_id X ▸ Function.surjective_id) (isContextFree_coWordProblemOne X)

/-- Every finitely generated free group `FreeGroup X` (`[Finite X]`) is a co-context-free monoid.
-/
theorem isCoContextFreeMonoid (X : Type*) [Finite X] :
    Monoid.IsCoContextFreeMonoid (FreeGroup X) :=
  Group.isCoContextFreeGroup_iff_isCoContextFreeMonoid.mp (isCoContextFreeGroup X)
end CoWordProblemCFG
/-! ### Concrete non-vacuity checks on `FreeGroup (Fin 2)` -/

section Witness
/-- Concrete witness: `FreeGroup (Fin 2)` is co-context-free as both a group and a monoid, and
`[(0, true), (1, true), (0, false), (1, false)]` belongs to its single-word co-word problem while
`[(0, true), (0, false)]` does not. -/
theorem freeGroup_finTwo_coWordProblem_witness :
    Group.IsCoContextFreeGroup (FreeGroup (Fin 2)) ∧
      Monoid.IsCoContextFreeMonoid (FreeGroup (Fin 2)) ∧
      ([(0, true), (1, true), (0, false), (1, false)] : List (Fin 2 × Bool)) ∈
        Group.coWordProblemOne (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)) ∧
      ([(0, true), (0, false)] : List (Fin 2 × Bool)) ∉
        Group.coWordProblemOne (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)) := by
  refine ⟨isCoContextFreeGroup (Fin 2), isCoContextFreeMonoid (Fin 2), ?_, ?_⟩
  · rw [Group.mem_coWordProblemOne_iff, FreeGroup.lift_of_apply]
    intro h; have htw := congrArg FreeGroup.toWord h
    simp [FreeGroup.toWord_mk, FreeGroup.reduce] at htw
  · rw [Group.mem_coWordProblemOne_iff, FreeGroup.lift_of_apply]
    simp only [not_not]
    exact Quot.sound (@FreeGroup.Red.Step.cons_not (Fin 2) [] 0 true)
end Witness
end FreeGroup
